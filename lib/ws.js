// Minimal WebSocket server (RFC 6455), enough for CC:Tweaked's http.websocket.
// No dependencies: hooks the http server's "upgrade" event.
"use strict";
const crypto = require("crypto");
const { EventEmitter } = require("events");

const GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11";
const MAX = 1 << 20; // longest message, in bytes (a turtle's are a few thousand)

class Socket extends EventEmitter {
  constructor(sock, req) {
    super();
    this.sock = sock;
    this.req = req;
    this.open = true;
    this.buf = Buffer.alloc(0);
    this.frags = [];
    sock.setNoDelay(true);
    sock.on("data", (d) => this._data(d));
    sock.on("close", () => this._closed());
    sock.on("error", () => this._closed());
    this.alive = true;
    this.pinger = setInterval(() => {
      if (!this.alive) return this.close();
      this.alive = false;
      this._frame(0x9, Buffer.alloc(0));
    }, 20000);
  }
  _closed() {
    if (!this.open) return;
    this.open = false;
    clearInterval(this.pinger);
    this.emit("close");
  }
  _data(d) {
    this.buf = this.buf.length ? Buffer.concat([this.buf, d]) : d;
    for (;;) {
      const b = this.buf;
      if (b.length < 2) return;
      const fin = (b[0] & 0x80) !== 0, op = b[0] & 0x0f, masked = (b[1] & 0x80) !== 0;
      let len = b[1] & 0x7f, off = 2;
      if (len === 126) { if (b.length < 4) return; len = b.readUInt16BE(2); off = 4; }
      else if (len === 127) { if (b.length < 10) return; len = Number(b.readBigUInt64BE(2)); off = 10; }
      const mOff = off;
      if (masked) off += 4;
      if (len > MAX || (this.frags.length && len + this.frags.reduce((n, f) => n + f.length, 0) > MAX)) { this.buf = Buffer.alloc(0); this.frags = []; this.close(); this.sock.destroy(); return; }
      if (b.length < off + len) return;
      let payload = b.subarray(off, off + len);
      if (masked) {
        const a = b[mOff], c = b[mOff + 1], d = b[mOff + 2], e = b[mOff + 3], n = payload.length & ~3; // (in place: it's read once)
        let i = 0;
        for (; i < n; i += 4) { payload[i] ^= a; payload[i + 1] ^= c; payload[i + 2] ^= d; payload[i + 3] ^= e; }
        for (; i < payload.length; i++) payload[i] ^= b[mOff + (i & 3)];
      }
      this.buf = b.subarray(off + len);
      this.alive = true;
      if (op === 0x8) { this._frame(0x8, Buffer.alloc(0)); this.sock.end(); this._closed(); return; }
      if (op === 0x9) { this._frame(0xA, payload); continue; }
      if (op === 0xA) continue;
      if (op === 0x1 || op === 0x2 || op === 0x0) {
        this.frags.push(payload);
        if (fin) {
          const msg = this.frags.length === 1 ? this.frags[0] : Buffer.concat(this.frags);
          this.frags = [];
          this.emit("message", msg.toString("utf8"));
        }
      }
    }
  }
  _frame(op, payload) {
    if (!this.open) return false;
    const len = payload.length;
    let head;
    if (len < 126) head = Buffer.from([0x80 | op, len]);
    else if (len < 65536) { head = Buffer.alloc(4); head[0] = 0x80 | op; head[1] = 126; head.writeUInt16BE(len, 2); }
    else { head = Buffer.alloc(10); head[0] = 0x80 | op; head[1] = 127; head.writeBigUInt64BE(BigInt(len), 2); }
    try { this.sock.write(Buffer.concat([head, payload])); } catch { return false; }
    return true;
  }
  send(text) { return this._frame(0x1, Buffer.from(String(text), "utf8")); }
  close() {
    if (!this.open) return;
    this._frame(0x8, Buffer.alloc(0));
    try { this.sock.end(); } catch {}
    setTimeout(() => { try { this.sock.destroy(); } catch {} }, 1000);
    this._closed();
  }
}

// attach(server, "/turtle", (socket, req) => ...)
function attach(server, pathname, onConnect) {
  server.on("upgrade", (req, sock) => {
    let u;
    try { u = new URL(req.url, "http://localhost"); } catch { sock.destroy(); return; }
    const keyH = req.headers["sec-websocket-key"];
    if (u.pathname !== pathname || !keyH) { sock.destroy(); return; }
    const accept = crypto.createHash("sha1").update(keyH + GUID).digest("base64");
    sock.write("HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n" +
      `Sec-WebSocket-Accept: ${accept}\r\n\r\n`);
    onConnect(new Socket(sock, req), req);
  });
}

module.exports = { attach };
