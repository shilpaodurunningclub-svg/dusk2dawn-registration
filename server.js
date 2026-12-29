const express = require('express');
const crypto = require('crypto');
const path = require('path');
const { Pool } = require('pg');
const nodemailer = require('nodemailer');
const { Country, State, City } = require('country-state-city');
const event = require('./event');

const env = process.env;
const KEY_ID = env.RAZORPAY_KEY_ID || '';
const KEY_SECRET = env.RAZORPAY_KEY_SECRET || '';
const RZP_API = env.RAZORPAY_API_BASE || 'https://api.razorpay.com/v1';
const isOpen = () => env.REGISTRATION_OPEN === 'true';

if (!env.DATABASE_URL) { console.error('DATABASE_URL is not set'); process.exit(1); }
const pool = new Pool({
  connectionString: env.DATABASE_URL,
  ssl: env.PGSSL === 'off' ? false : { rejectUnauthorized: false }
});

const app = express();
app.set('trust proxy', 1);
app.use(express.json({ limit: '6mb', verify: (req, res, buf) => { req.rawBody = buf; } }));
app.use(express.static(path.join(__dirname, 'public')));

const safeEqual = (a, b) => {
  const h = s => crypto.createHash('sha256').update(String(s)).digest();
  return crypto.timingSafeEqual(h(a), h(b));
};
const hmac = (body, secret) => crypto.createHmac('sha256', secret).update(body).digest('hex');
const wrap = fn => (req, res) => fn(req, res).catch(err => {
  console.error(err);
  if (!res.headersSent) res.status(500).json({ error: 'Something went wrong on our side. Please try again.' });
});

async function ensureSchema() {
  await pool.query(`CREATE TABLE IF NOT EXISTS d2d_registrations (
    id TEXT PRIMARY KEY,
    created_at TIMESTAMPTZ NOT NULL DEFAULT now(),
    status TEXT NOT NULL DEFAULT 'pending',
    category TEXT NOT NULL,
    entry_type TEXT NOT NULL,
    team_name TEXT,
    runners JSONB NOT NULL,
    contact_email TEXT NOT NULL,
    base_amount INT NOT NULL,
    gst_amount INT NOT NULL,
    total_amount INT NOT NULL,
    waiver_accepted_at TIMESTAMPTZ NOT NULL,
    cert_name TEXT, cert_type TEXT, cert_data BYTEA,
    razorpay_order_id TEXT UNIQUE,
    razorpay_payment_id TEXT,
    paid_at TIMESTAMPTZ
  )`);
  await pool.query(`ALTER TABLE d2d_registrations
    ADD COLUMN IF NOT EXISTS coupon_code TEXT,
    ADD COLUMN IF NOT EXISTS discount_amount INT NOT NULL DEFAULT 0`);
  await pool.query(`CREATE TABLE IF NOT EXISTS d2d_coupons (
    code TEXT PRIMARY KEY,
    kind TEXT NOT NULL CHECK (kind IN ('percent', 'amount')),
    value INT NOT NULL CHECK (value > 0),
    categories TEXT[] NOT NULL DEFAULT '{}',
    max_uses INT NOT NULL CHECK (max_uses > 0),
    active BOOLEAN NOT NULL DEFAULT true,
    created_at TIMESTAMPTZ NOT NULL DEFAULT now()
  )`);
}

// base is the listed fee. The coupon comes off before any GST, once per entry (a group counts as one entry).
function price(cat, entryType, coupon) {
  const base = entryType === 'group' ? cat.groupFee : cat.fee;
  const discount = !coupon ? 0 : coupon.kind === 'percent' ? Math.round(base * coupon.value / 100) : Math.min(coupon.value, base);
  const gst = Math.round((base - discount) * event.gstPercent / 100);
  return { base, discount, gst, total: base - discount + gst };
}

class CouponError extends Error {}
const cleanCode = c => String(c || '').trim().toUpperCase().slice(0, 40);

// Returns the coupon, or throws a CouponError the runner can read. Paid entries use up a coupon.
// Someone else's unpaid entry holds a place for 30 minutes, so a limited code can't be oversold.
async function useCoupon(db, code, cat, email, lock) {
  const { rows: [c] } = await db.query(`SELECT * FROM d2d_coupons WHERE code = $1${lock ? ' FOR UPDATE' : ''}`, [code]);
  if (!c || !c.active) throw new CouponError("This coupon code isn't valid.");
  if (c.categories.length && !c.categories.includes(cat.id)) throw new CouponError(`This coupon can't be used for the ${cat.name}.`);
  const { rows: [u] } = await db.query(`SELECT count(*)::int AS n FROM d2d_registrations WHERE coupon_code = $1
    AND (status = 'paid' OR (created_at > now() - interval '30 minutes' AND lower(contact_email) <> lower($2)))`, [code, email || '']);
  if (u.n >= c.max_uses) throw new CouponError('This coupon has already been fully used.');
  return c;
}

async function transaction(fn) {
  const db = await pool.connect();
  try {
    await db.query('BEGIN');
    const out = await fn(db);
    await db.query('COMMIT');
    return out;
  } catch (e) { await db.query('ROLLBACK').catch(() => {}); throw e; } finally { db.release(); }
}

function ageOn(dob, dateStr) {
  const d = new Date(dob + 'T00:00:00Z');
  const on = dateStr ? new Date(dateStr + 'T00:00:00Z') : new Date();
  let age = on.getUTCFullYear() - d.getUTCFullYear();
  if (on.getUTCMonth() < d.getUTCMonth() || (on.getUTCMonth() === d.getUTCMonth() && on.getUTCDate() < d.getUTCDate())) age--;
  return age;
}

const FIELDS = {
  firstName: 'first name', lastName: 'last name', email: 'email address', phone: 'phone number', gender: 'gender',
  dob: 'date of birth', tshirt: 'T-shirt size', bloodGroup: 'blood group', emName: 'emergency contact name', emPhone: 'emergency contact number', medical: 'medical answer'
};
const LEAD_FIELDS = { address: 'address', city: 'city', state: 'state', pincode: 'pincode', country: 'country', nationality: 'nationality' };
const OPTIONAL = ['medicalDetails', 'club', 'instagram'];
const phoneOk = p => /^\+?\d{10,15}$/.test(p.replace(/[\s-]/g, ''));

function cleanRunner(raw, i, cat, total) {
  const who = total > 1 ? `Runner ${i + 1}: ` : '';
  const need = i === 0 ? { ...FIELDS, ...LEAD_FIELDS } : { ...FIELDS };
  let optional = OPTIONAL;
  if (i === 0) {
    const country = COUNTRIES.find(c => c.name === String((raw && raw.country) || '').trim());
    if (!country) throw new Error(`${who}please choose a country from the list.`);
    // Not every country has states or postal codes.
    if (!State.getStatesOfCountry(country.code).length) { delete need.state; optional = [...optional, 'state']; }
    if (country.code !== 'IN') { delete need.pincode; optional = [...optional, 'pincode']; }
  }
  const r = {};
  for (const k of [...Object.keys(need), ...optional]) r[k] = String((raw && raw[k]) || '').trim().slice(0, 300);
  for (const [k, label] of Object.entries(need)) if (!r[k]) throw new Error(`${who}please enter the ${label}.`);
  if (!/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(r.email)) throw new Error(`${who}the email address doesn't look right.`);
  if (!phoneOk(r.phone)) throw new Error(`${who}the phone number needs at least 10 digits.`);
  if (!phoneOk(r.emPhone)) throw new Error(`${who}the emergency contact number needs at least 10 digits.`);
  if (!/^\d{4}-\d{2}-\d{2}$/.test(r.dob) || isNaN(new Date(r.dob))) throw new Error(`${who}the date of birth isn't valid.`);
  const age = ageOn(r.dob, event.date);
  if (age < cat.minAge || age > 99) throw new Error(`${who}runners must be ${cat.minAge} to 99 years old for the ${cat.name}.`);
  if (!event.tshirtSizes.includes(r.tshirt)) throw new Error(`${who}please choose a T-shirt size.`);
  if (r.medical === 'Yes' && !r.medicalDetails) throw new Error(`${who}please describe the medical condition.`);
  return r;
}

app.get('/health', (req, res) => res.json({ ok: true }));
const COUNTRIES = Country.getAllCountries().map(c => ({ code: c.isoCode, name: c.name }));
const names = list => [...new Set(list.map(x => x.name))].sort((a, b) => a.localeCompare(b));
app.get('/api/event', (req, res) => res.json({ ...event, open: isOpen(), countries: COUNTRIES }));
app.get('/api/geo/states', (req, res) => {
  res.set('Cache-Control', 'public, max-age=86400').json(names(State.getStatesOfCountry(String(req.query.country || ''))));
});
app.get('/api/geo/cities', (req, res) => {
  const country = String(req.query.country || ''), state = String(req.query.state || '');
  const s = State.getStatesOfCountry(country).find(x => x.name === state);
  const list = s ? City.getCitiesOfState(country, s.isoCode) : state ? [] : City.getCitiesOfCountry(country) || [];
  res.set('Cache-Control', 'public, max-age=86400').json(names(list));
});

// Slows down anyone trying to guess codes: 30 checks per 10 minutes from one address.
const tries = new Map();
setInterval(() => tries.clear(), 10 * 60 * 1000).unref();
app.post('/api/coupon', wrap(async (req, res) => {
  const n = (tries.get(req.ip) || 0) + 1;
  tries.set(req.ip, n);
  if (n > 30) return res.status(429).json({ error: 'Too many tries. Please wait 10 minutes.' });
  const b = req.body || {}, cat = event.categories.find(c => c.id === b.category), code = cleanCode(b.code);
  if (!cat) return res.status(400).json({ error: 'Please choose a run first.' });
  if (!code) return res.status(400).json({ error: 'Please enter a coupon code.' });
  try {
    const c = await useCoupon(pool, code, cat, b.email);
    res.json({ code: c.code, kind: c.kind, value: c.value });
  } catch (e) {
    if (!(e instanceof CouponError)) throw e;
    res.status(400).json({ error: e.message });
  }
}));

app.post('/api/register', wrap(async (req, res) => {
  if (!isOpen()) return res.status(403).json({ error: 'Registration is not open yet.' });
  const b = req.body || {};
  const cat = event.categories.find(c => c.id === b.category);
  const entryType = b.entryType === 'group' ? 'group' : 'solo';
  let runners, cert = null;
  try {
    if (!cat) throw new Error('Please choose a category.');
    if (entryType === 'group' && !cat.groupFee) throw new Error(`Group entry isn't available for the ${cat.name}.`);
    if (b.waiver !== true) throw new Error('Please accept the waiver.');
    const count = entryType === 'group' ? event.groupSize : 1;
    if (!Array.isArray(b.runners) || b.runners.length !== count) throw new Error(`This entry needs ${count} runner${count > 1 ? 's' : ''}.`);
    runners = b.runners.map((r, i) => cleanRunner(r, i, cat, count));
    if (cat.certificate) {
      const c = b.certificate || {};
      const data = Buffer.from(String(c.data || ''), 'base64');
      const head = data.subarray(0, 4).toString('hex');
      const type = head === '25504446' ? 'application/pdf' : head.startsWith('ffd8ff') ? 'image/jpeg' : head === '89504e47' ? 'image/png' : null;
      if (!data.length) throw new Error('Please upload your finisher certificate.');
      if (!type) throw new Error('The certificate must be a PDF, JPG or PNG file.');
      if (data.length > 3 * 1024 * 1024) throw new Error('The certificate must be smaller than 3 MB.');
      cert = { name: String(c.name || 'certificate').replace(/[^\w. -]/g, '_').slice(0, 120), type, data };
    }
  } catch (e) { return res.status(400).json({ error: e.message }); }

  const code = cleanCode(b.couponCode);
  const id = 'D2D-' + crypto.randomBytes(5).toString('hex').toUpperCase();
  let p;
  try {
    await transaction(async db => {
      p = price(cat, entryType, code ? await useCoupon(db, code, cat, runners[0].email, true) : null);
      await db.query(
    `INSERT INTO d2d_registrations (id, category, entry_type, team_name, runners, contact_email, base_amount, gst_amount, total_amount, waiver_accepted_at, cert_name, cert_type, cert_data, coupon_code, discount_amount)
     VALUES ($1,$2,$3,$4,$5,$6,$7,$8,$9,now(),$10,$11,$12,$13,$14)`,
    [id, cat.id, entryType, entryType === 'group' ? String(b.teamName || '').trim().slice(0, 100) : null, JSON.stringify(runners), runners[0].email,
      p.base, p.gst, p.total, cert && cert.name, cert && cert.type, cert && cert.data, code || null, p.discount]);
    });
  } catch (e) {
    if (e instanceof CouponError) return res.status(400).json({ error: e.message, coupon: true });
    throw e;
  }
  res.json({ ok: true, id, total: p.total });
}));

app.post('/api/order', wrap(async (req, res) => {
  if (!isOpen()) return res.status(403).json({ error: 'Registration is not open yet.' });
  const { rows: [r] } = await pool.query('SELECT id, status, category, contact_email, coupon_code, total_amount, razorpay_order_id FROM d2d_registrations WHERE id = $1', [String((req.body || {}).id || '')]);
  if (!r) return res.status(404).json({ error: 'Registration not found.' });
  if (r.status === 'paid') return res.json({ ok: true, paid: true });
  if (r.coupon_code) {
    // Check again: the code may have been used up or switched off since the entry was saved.
    try {
      const free = await transaction(async db => {
        await useCoupon(db, r.coupon_code, event.categories.find(c => c.id === r.category) || {}, r.contact_email, true);
        if (r.total_amount > 0) return null;
        return (await db.query(`UPDATE d2d_registrations SET status = 'paid', paid_at = now() WHERE id = $1 AND status <> 'paid' AND total_amount = 0 RETURNING *`, [r.id])).rows[0];
      });
      if (free) sendEmail(free).catch(e => console.error('Email failed for', free.id, e.message));
      if (r.total_amount === 0) return res.json({ ok: true, paid: true });
    } catch (e) {
      if (e instanceof CouponError) return res.status(400).json({ error: e.message, coupon: true });
      throw e;
    }
  }
  if (!KEY_ID || !KEY_SECRET) return res.status(500).json({ error: 'Online payment is not set up yet.' });
  let orderId = r.razorpay_order_id;
  if (!orderId) {
    const rz = await fetch(RZP_API + '/orders', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json', Authorization: 'Basic ' + Buffer.from(KEY_ID + ':' + KEY_SECRET).toString('base64') },
      body: JSON.stringify({ amount: r.total_amount * 100, currency: 'INR', receipt: r.id, notes: { registrationId: r.id, event: 'Dusk to Dawn' } })
    });
    const order = await rz.json();
    if (!rz.ok) { console.error('Razorpay order error', order); return res.status(502).json({ error: 'Could not start the payment. Please try again.' }); }
    orderId = order.id;
    await pool.query('UPDATE d2d_registrations SET razorpay_order_id = $1 WHERE id = $2', [orderId, r.id]);
  }
  res.json({ ok: true, keyId: KEY_ID, orderId, amount: r.total_amount * 100 });
}));

// Marks an order paid once. Returns the id, or null if the order isn't ours.
async function markPaid(orderId, paymentId) {
  const { rows: [r] } = await pool.query(
    `UPDATE d2d_registrations SET status = 'paid', razorpay_payment_id = $2, paid_at = now()
     WHERE razorpay_order_id = $1 AND status <> 'paid' RETURNING *`, [orderId, paymentId]);
  if (r) { sendEmail(r).catch(e => console.error('Email failed for', r.id, e.message)); return r.id; }
  const { rows: [old] } = await pool.query('SELECT id FROM d2d_registrations WHERE razorpay_order_id = $1', [orderId]);
  return old ? old.id : null;
}

app.post('/api/verify', wrap(async (req, res) => {
  const b = req.body || {};
  const expected = KEY_SECRET && hmac(`${b.razorpay_order_id}|${b.razorpay_payment_id}`, KEY_SECRET);
  if (!expected || !safeEqual(expected, b.razorpay_signature || '')) return res.status(400).json({ error: 'The payment could not be verified.' });
  const id = await markPaid(b.razorpay_order_id, b.razorpay_payment_id);
  if (!id) return res.status(404).json({ error: 'Registration not found.' });
  res.json({ ok: true, id });
}));

// Catches payments where the runner closed the page before returning to the form.
app.post('/api/razorpay-webhook', wrap(async (req, res) => {
  const secret = env.RAZORPAY_WEBHOOK_SECRET;
  if (!secret || !req.rawBody || !safeEqual(hmac(req.rawBody, secret), req.get('x-razorpay-signature') || '')) return res.status(400).json({ error: 'Bad signature' });
  const pay = req.body.payload && req.body.payload.payment && req.body.payload.payment.entity;
  if (pay && pay.order_id && ['payment.captured', 'order.paid'].includes(req.body.event)) await markPaid(pay.order_id, pay.id);
  res.json({ ok: true });
}));

const mailer = env.EMAIL_USER && env.EMAIL_PASS
  ? nodemailer.createTransport({ host: 'smtp.gmail.com', port: 587, requireTLS: true, family: 4, connectionTimeout: 10000, auth: { user: env.EMAIL_USER, pass: env.EMAIL_PASS } })
  : null;

async function sendEmail(r) {
  if (!mailer) return console.warn('Email not set up; no confirmation sent for', r.id);
  const cat = event.categories.find(c => c.id === r.category) || { name: r.category };
  const names = r.runners.map(x => `  ${x.firstName} ${x.lastName} (T-shirt ${x.tshirt})`).join('\n');
  await mailer.sendMail({
    from: `"${event.name}" <${env.EMAIL_FROM || env.EMAIL_USER}>`,
    to: r.contact_email,
    subject: `You're registered for ${event.name} (${r.id})`,
    text: `Hi ${r.runners[0].firstName},

Your entry for ${event.name} is confirmed.

Registration ID: ${r.id}
Category: ${cat.name}${r.entry_type === 'group' ? ` (group of ${event.groupSize}${r.team_name ? ', ' + r.team_name : ''})` : ''}
Date: ${event.dateText || event.date || 'To be announced'}
Venue: ${event.venue}
Reporting time: ${cat.report || ''}
${r.coupon_code ? `Coupon: ${r.coupon_code} (Rs ${r.discount_amount.toLocaleString('en-IN')} off)\n` : ''}Amount paid: Rs ${r.total_amount.toLocaleString('en-IN')}
Payment ID: ${r.razorpay_payment_id || 'Not needed'}

Runners:
${names}

Questions? Call ${event.contactPhone}.

See you at the beach!
Team ${event.name}`
  });
}

// ---------- Organiser report ----------
function admin(req, res, next) {
  if (!env.ADMIN_KEY) return res.status(500).json({ error: 'ADMIN_KEY is not set on the server.' });
  if (!safeEqual(req.get('x-admin-key') || '', env.ADMIN_KEY)) return res.status(403).json({ error: 'Wrong admin key.' });
  next();
}
const LIST = `SELECT id, created_at, status, category, entry_type, team_name, runners, base_amount, coupon_code, discount_amount, gst_amount, total_amount,
  cert_name, razorpay_order_id, razorpay_payment_id, paid_at FROM d2d_registrations ORDER BY created_at DESC`;
app.get('/api/admin/registrations', admin, wrap(async (req, res) => res.json((await pool.query(LIST)).rows)));
app.get('/api/admin/coupons', admin, wrap(async (req, res) => res.json((await pool.query(`SELECT c.*,
  (SELECT count(*)::int FROM d2d_registrations r WHERE r.coupon_code = c.code AND r.status = 'paid') AS used
  FROM d2d_coupons c ORDER BY created_at DESC`)).rows)));
app.post('/api/admin/coupons', admin, wrap(async (req, res) => {
  const b = req.body || {}, code = cleanCode(b.code), value = Number(b.value), max = Number(b.maxUses);
  const cats = Array.isArray(b.categories) ? b.categories.filter(id => event.categories.some(c => c.id === id)) : [];
  const bad = !/^[A-Z0-9_-]{3,40}$/.test(code) ? 'The code needs 3 to 40 letters, numbers or dashes, with no spaces.'
    : !['percent', 'amount'].includes(b.kind) ? 'Please choose the discount type.'
    : !Number.isInteger(value) || value < 1 || value > (b.kind === 'percent' ? 100 : 100000) ? (b.kind === 'percent' ? 'The percentage must be a whole number from 1 to 100.' : 'The amount must be a whole number of rupees.')
    : !Number.isInteger(max) || max < 1 || max > 100000 ? 'Please enter how many times the code can be used.' : null;
  if (bad) return res.status(400).json({ error: bad });
  const { rowCount } = await pool.query('INSERT INTO d2d_coupons (code, kind, value, categories, max_uses) VALUES ($1,$2,$3,$4,$5) ON CONFLICT (code) DO NOTHING', [code, b.kind, value, cats, max]);
  if (!rowCount) return res.status(409).json({ error: 'That code already exists.' });
  res.json({ ok: true, code });
}));
app.post('/api/admin/coupons/active', admin, wrap(async (req, res) => {
  const b = req.body || {};
  const { rowCount } = await pool.query('UPDATE d2d_coupons SET active = $2 WHERE code = $1', [cleanCode(b.code), b.active === true]);
  res.status(rowCount ? 200 : 404).json(rowCount ? { ok: true } : { error: 'Code not found.' });
}));
app.get('/api/admin/certificate/:id', admin, wrap(async (req, res) => {
  const { rows: [r] } = await pool.query('SELECT cert_name, cert_type, cert_data FROM d2d_registrations WHERE id = $1', [req.params.id]);
  if (!r || !r.cert_data) return res.status(404).json({ error: 'No certificate' });
  res.set({ 'Content-Type': r.cert_type, 'Content-Disposition': `attachment; filename="${r.cert_name}"`, 'X-Content-Type-Options': 'nosniff' }).send(r.cert_data);
}));
app.get('/api/admin/export.csv', admin, wrap(async (req, res) => {
  const { rows } = await pool.query(LIST);
  const cell = v => {
    let s = v == null ? '' : v instanceof Date ? v.toISOString() : String(v);
    if (/^[=@\t\r]|^[+-](?!\d+$)/.test(s)) s = "'" + s; // stop spreadsheet formulas
    return '"' + s.replace(/"/g, '""') + '"';
  };
  const rf = [...Object.keys(FIELDS), 'medicalDetails', ...Object.keys(LEAD_FIELDS), 'club', 'instagram'];
  const out = [['registration_id', 'registered_at', 'status', 'category', 'entry_type', 'team_name', 'runner_no', ...rf, 'listed_fee', 'coupon', 'discount', 'entry_total', 'payment_id', 'paid_at'].map(cell).join(',')];
  // The entry total is on runner 1 only, so the column adds up correctly for groups.
  for (const r of rows) r.runners.forEach((x, i) => out.push([r.id, r.created_at, r.status, r.category, r.entry_type, r.team_name, i + 1,
    ...rf.map(k => x[k]), i === 0 ? r.base_amount : '', r.coupon_code, i === 0 ? r.discount_amount : '', i === 0 ? r.total_amount : '', r.razorpay_payment_id, r.paid_at].map(cell).join(',')));
  res.set({ 'Content-Type': 'text/csv; charset=utf-8', 'Content-Disposition': 'attachment; filename="dusk2dawn-registrations.csv"' }).send('\ufeff' + out.join('\r\n'));
}));

app.use((err, req, res, next) => res.status(err.status || 500).json({ error: err.status === 413 ? 'The uploaded file is too large.' : 'Bad request.' }));

ensureSchema().then(() => {
  const port = env.PORT || 4000;
  app.listen(port, () => console.log(`Dusk to Dawn registration on ${port}; open=${isOpen()}`));
}).catch(e => { console.error('Database setup failed', e); process.exit(1); });
