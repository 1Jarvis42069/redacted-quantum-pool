// Hand-built SIMD-0385 v1 transactions (no library builds them today: web3.js 1.98 has legacy + v0 only).
// Copied from feas-nocache/feas/v1tx.mjs for Freeze 2 P1b (capped seals and queries exceed the 1,232 B legacy limit).
// Wire format from solana-message 5.1.0 src/versions/v1/message.rs and solana-transaction 5.1.0 versioned/mod.rs:
// 0x81 | header(3) | config mask u32 | blockhash(32) | nIx u8 | nAddr u8 | addrs | config values | ix headers(4 each) | ix payloads | signatures(64 x nSig)
import crypto from 'node:crypto';
import { createRequire } from 'node:module';
const require = createRequire(process.cwd() + '/package.json');
const { PublicKey } = require('@solana/web3.js');
const bs58 = require('bs58').default || require('bs58');
export const V1_MAX = 4096;
function pkcs8(seed) { return crypto.createPrivateKey({ key: Buffer.concat([Buffer.from('302e020100300506032b657004220420', 'hex'), seed]), format: 'der', type: 'pkcs8' }); }
// ixs: [{programId, keys:[{pubkey,isSigner,isWritable}], data}] (web3.js TransactionInstruction shape)
export function buildV1({ payer, signers, blockhash, ixs, cuLimit, heap, priorityFee, loadedData = 64 * 1024 * 1024 }) {
  const metas = new Map();
  const add = (pk, s, w) => { const k = pk.toBase58(); const m = metas.get(k) || { pk, s: false, w: false }; m.s ||= s; m.w ||= w; metas.set(k, m); };
  add(payer, true, true);
  for (const ix of ixs) { for (const k of ix.keys) add(k.pubkey, k.isSigner, k.isWritable); add(ix.programId, false, false); }
  const all = [...metas.values()];
  const payerK = payer.toBase58();
  const rank = (m) => (m.pk.toBase58() === payerK ? -1 : 0) + (m.s ? (m.w ? 0 : 1) : (m.w ? 2 : 3));
  all.sort((a, b) => rank(a) - rank(b));
  const nSig = all.filter((m) => m.s).length, roS = all.filter((m) => m.s && !m.w).length, roU = all.filter((m) => !m.s && !m.w).length;
  const idx = new Map(all.map((m, i) => [m.pk.toBase58(), i]));
  let mask = 0; const cfg = [];
  if (priorityFee != null) { mask |= 3; const b = Buffer.alloc(8); b.writeBigUInt64LE(BigInt(priorityFee)); cfg.push(b); }
  if (cuLimit != null) { mask |= 4; const b = Buffer.alloc(4); b.writeUInt32LE(cuLimit); cfg.push(b); }
  if (loadedData != null) { mask |= 8; const b = Buffer.alloc(4); b.writeUInt32LE(loadedData); cfg.push(b); }
  if (heap != null) { mask |= 16; const b = Buffer.alloc(4); b.writeUInt32LE(heap); cfg.push(b); }
  const m = Buffer.alloc(4); m.writeUInt32LE(mask);
  const hdrs = [], pay = [];
  for (const ix of ixs) {
    const h = Buffer.alloc(4); h[0] = idx.get(ix.programId.toBase58()); h[1] = ix.keys.length; h.writeUInt16LE(ix.data.length, 2); hdrs.push(h);
    pay.push(Buffer.from(ix.keys.map((k) => idx.get(k.pubkey.toBase58()))), Buffer.from(ix.data));
  }
  const msg = Buffer.concat([Buffer.from([0x81, nSig, roS, roU]), m, bs58.decode(blockhash), Buffer.from([ixs.length, all.length]),
    ...all.map((x) => x.pk.toBuffer()), ...cfg, ...hdrs, ...pay]);
  const sigs = all.slice(0, nSig).map((x) => {
    const kp = signers.find((s) => s.publicKey.equals(x.pk)); if (!kp) throw new Error('missing signer ' + x.pk.toBase58());
    return crypto.sign(null, msg, pkcs8(Buffer.from(kp.secretKey.subarray(0, 32))));
  });
  const tx = Buffer.concat([msg, ...sigs]);
  return { tx, size: tx.length, sig: bs58.encode(sigs[0]) };
}
export async function sendV1(rpc, tx, { skipPreflight = false } = {}) {
  const r = await fetch(rpc, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'sendTransaction', params: [tx.toString('base64'), { encoding: 'base64', skipPreflight, maxRetries: 5 }] }) });
  const j = await r.json(); if (j.error) { const e = new Error(JSON.stringify(j.error)); e.rpc = j.error; throw e; } return j.result;
}
export async function rpc(url, method, params) {
  const r = await fetch(url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) });
  const j = await r.json(); if (j.error) throw new Error(JSON.stringify(j.error)); return j.result;
}
// v1-aware getTransaction (web3.js 1.98 rejects version 1 responses).
export const getTxRaw = (url, sig) => rpc(url, 'getTransaction', [sig, { commitment: 'confirmed', encoding: 'base64', maxSupportedTransactionVersion: 1 }]);
