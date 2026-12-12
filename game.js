'use strict';
/* ==========================================================================
   DINO TETRIS — Jurassic Blocks
   Guideline-style Tetris: 10x20, SRS rotation + wall kicks, 7-bag, hold,
   ghost piece, lock delay, DAS/ARR, line-clear scoring, levels.
   Every tetromino is a different dinosaur drawn procedurally on <canvas>.
   Line clears are wiped out by meteors. Music + roars are synthesized.
   ========================================================================== */
(() => {
  const COLS = 10, ROWS = 22, HIDDEN = 2, VIS = ROWS - HIDDEN;
  const LOCK_DELAY = 0.5, MAX_RESETS = 15, DAS = 0.14, ARR = 0.03;
  const METEOR_FLY = 0.34, METEOR_GAP = 0.08, METEOR_LINGER = 0.36;
  const MUSIC_VOL = 0.5;

  /* ---------- Dinosaurs (spawn-orientation minos: [x, y, role]) ---------- */
  const PIECES = {
    I: { name: 'Brachiosaurus',  color: '#3f8f86', accent: '#aef5e6', N: 4, s0: 0, m: [[0,1,'tail'],[1,1,'body'],[2,1,'neck'],[3,1,'head']] },
    O: { name: 'Triceratops',    color: '#c4724c', accent: '#f4e6b0', N: 2, s0: 0, m: [[0,0,'frill'],[1,0,'horn'],[0,1,'leg'],[1,1,'leg']] },
    T: { name: 'Tyrannosaurus',  color: '#8a4829', accent: '#f3d9a8', N: 3, s0: 2,   // spawns in SRS state 2 (leg down)
         m: [[0,1,'tail'],[1,1,'body'],[2,1,'head'],[1,2,'leg']] },
    S: { name: 'Velociraptor',   color: '#cf6d1f', accent: '#2b1608', N: 3, s0: 0, m: [[0,1,'tail'],[1,1,'leg'],[1,0,'body'],[2,0,'head']] },
    Z: { name: 'Stegosaurus',    color: '#5d7d38', accent: '#ff9d3c', N: 3, s0: 0, m: [[0,0,'tail'],[1,0,'plate'],[1,1,'body'],[2,1,'head']] },
    J: { name: 'Ankylosaurus',   color: '#617789', accent: '#d3def2', N: 3, s0: 0, m: [[0,0,'armor'],[0,1,'club'],[1,1,'armor'],[2,1,'head']] },
    L: { name: 'Dilophosaurus',  color: '#6d5a8a', accent: '#ff6d4d', N: 3, s0: 0, m: [[2,0,'head'],[0,1,'tail'],[1,1,'body'],[2,1,'body']] },
  };
  const KINDS = Object.keys(PIECES);
  /* bounding box of each dinosaur in its spawn orientation (= size of its sprite in cells) */
  const BB = {};
  for (const k of KINDS) {
    let x0 = 9, y0 = 9, x1 = -9, y1 = -9;
    for (const [x, y] of PIECES[k].m) { x0 = Math.min(x0, x); y0 = Math.min(y0, y); x1 = Math.max(x1, x); y1 = Math.max(y1, y); }
    BB[k] = { x0, y0, w: x1 - x0 + 1, h: y1 - y0 + 1 };
  }

  /* SRS wall kicks, written with y pointing UP (as in the guideline); flipped on use. */
  const KICKS_JLSTZ = {
    '0>1': [[0,0],[-1,0],[-1,1],[0,-2],[-1,-2]], '1>0': [[0,0],[1,0],[1,-1],[0,2],[1,2]],
    '1>2': [[0,0],[1,0],[1,-1],[0,2],[1,2]],     '2>1': [[0,0],[-1,0],[-1,1],[0,-2],[-1,-2]],
    '2>3': [[0,0],[1,0],[1,1],[0,-2],[1,-2]],    '3>2': [[0,0],[-1,0],[-1,-1],[0,2],[-1,2]],
    '3>0': [[0,0],[-1,0],[-1,-1],[0,2],[-1,2]],  '0>3': [[0,0],[1,0],[1,1],[0,-2],[1,-2]],
  };
  const KICKS_I = {
    '0>1': [[0,0],[-2,0],[1,0],[-2,-1],[1,2]],   '1>0': [[0,0],[2,0],[-1,0],[2,1],[-1,-2]],
    '1>2': [[0,0],[-1,0],[2,0],[-1,2],[2,-1]],   '2>1': [[0,0],[1,0],[-2,0],[1,-2],[-2,1]],
    '2>3': [[0,0],[2,0],[-1,0],[2,1],[-1,-2]],   '3>2': [[0,0],[-2,0],[1,0],[-2,-1],[1,2]],
    '3>0': [[0,0],[1,0],[-2,0],[1,-2],[-2,1]],   '0>3': [[0,0],[-1,0],[2,0],[-1,2],[2,-1]],
  };

  /* ---------- DOM ---------- */
  const $ = (id) => document.getElementById(id);
  const boardCv = $('board'), holdCv = $('hold'), nextCv = $('next'), bgCv = $('bg');
  const bctx = boardCv.getContext('2d'), hctx = holdCv.getContext('2d'), nctx = nextCv.getContext('2d');
  const overlay = $('overlay'), ovTitle = $('ovTitle'), ovText = $('ovText'), ovBtn = $('ovBtn');
  const gfxBtn = $('gfxBtn');
  const elScore = $('score'), elLevel = $('level'), elLines = $('lines'), elBest = $('best'), elCur = $('curName');

  /* ---------- State ---------- */
  let cs = 30, dpr = 1, boardBg = null;
  let board, cur, queue, holdKind, canHold, pieceSeq = 0;
  let score, level, lines, combo, b2b, best = 0;
  let state = 'menu';            // menu | playing | paused | over
  let clearing = null;           // meteor strike in progress
  let acc = 0, lockTimer = 0, resets = 0, lowest = 0;
  let heldL = false, heldR = false, heldDown = false, hDir = 0, dasT = 0, arrT = 0;
  let particles = [], floaters = [], shake = 0;
  let muted = false;
  let gfx = 'realistic';          // 'realistic' | 'classic'

  try { best = parseInt(localStorage.getItem('dinotetris.best') || '0', 10) || 0; } catch (e) { /* storage unavailable */ }

  /* ---------- Helpers ---------- */
  const newBoard = () => Array.from({ length: ROWS }, () => Array(COLS).fill(null));
  const shuffle = (a) => { for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; };
  function nextKind() { while (queue.length < 8) queue.push(...shuffle(KINDS.slice())); return queue.shift(); }
  const gravity = () => Math.max(0.001, Math.pow(0.8 - (level - 1) * 0.007, level - 1));
  const clamp01 = (v) => Math.max(0, Math.min(1, v));
  function mulberry(seed) { return () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let t = Math.imul(seed ^ seed >>> 15, 1 | seed); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }

  function makePiece(k) {
    const d = PIECES[k];
    return { k, id: ++pieceSeq, rot: 0, x: Math.floor((COLS - d.N) / 2), y: 0, minos: d.m.map(([x, y, role]) => ({ x, y, role, mx: x - BB[k].x0, my: y - BB[k].y0 })) };
  }
  function collides(minos, px, py) {
    for (const m of minos) {
      const bx = px + m.x, by = py + m.y;
      if (bx < 0 || bx >= COLS || by >= ROWS) return true;
      if (by >= 0 && board[by][bx]) return true;
    }
    return false;
  }
  const grounded = () => collides(cur.minos, cur.x, cur.y + 1);

  /* ==========================================================================
     AUDIO — everything is synthesized with WebAudio, no files
     ========================================================================== */
  let actx = null, master = null, musicBus = null, noiseBuffer = null;
  function audio() {
    if (!actx) {
      try {
        actx = new (window.AudioContext || window.webkitAudioContext)();
        master = actx.createGain(); master.gain.value = 0.9; master.connect(actx.destination);
        // music bus with a little cave reverb
        musicBus = actx.createGain(); musicBus.gain.value = muted ? 0 : MUSIC_VOL;
        const dry = actx.createGain(); dry.gain.value = 0.8; musicBus.connect(dry); dry.connect(master);
        const conv = actx.createConvolver(), len = Math.floor(actx.sampleRate * 2.2), buf = actx.createBuffer(2, len, actx.sampleRate);
        for (let ch = 0; ch < 2; ch++) { const d = buf.getChannelData(ch); for (let i = 0; i < len; i++) d[i] = (Math.random() * 2 - 1) * Math.pow(1 - i / len, 2.6); }
        conv.buffer = buf; const wet = actx.createGain(); wet.gain.value = 0.3; musicBus.connect(conv); conv.connect(wet); wet.connect(master);
        // shared noise
        const nl = actx.sampleRate, nb = actx.createBuffer(1, nl, actx.sampleRate), nd = nb.getChannelData(0);
        for (let i = 0; i < nl; i++) nd[i] = Math.random() * 2 - 1;
        noiseBuffer = nb;
      } catch (e) { actx = null; return null; }
    }
    if (actx.state === 'suspended') actx.resume();
    return actx;
  }
  /** one synth voice routed to a bus */
  function voice(bus, t, o) {
    const osc = actx.createOscillator(), g = actx.createGain(), a = o.a || 0.01;
    osc.type = o.type || 'sawtooth';
    osc.frequency.setValueAtTime(o.f, t);
    if (o.f2) osc.frequency.exponentialRampToValueAtTime(Math.max(20, o.f2), t + o.d);
    if (o.det) osc.detune.value = o.det;
    let node = osc;
    if (o.lp) { const f = actx.createBiquadFilter(); f.type = 'lowpass'; f.frequency.value = o.lp; osc.connect(f); node = f; }
    g.gain.setValueAtTime(0.0001, t); g.gain.linearRampToValueAtTime(o.v, t + Math.min(a, o.d * 0.5));
    g.gain.exponentialRampToValueAtTime(0.0001, t + o.d);
    node.connect(g); g.connect(bus); osc.start(t); osc.stop(t + o.d + 0.05);
  }
  function hit(bus, t, d, v, freq, ftype, sweepTo) {
    const src = actx.createBufferSource(), f = actx.createBiquadFilter(), g = actx.createGain();
    src.buffer = noiseBuffer; f.type = ftype || 'lowpass'; f.frequency.setValueAtTime(freq, t);
    if (sweepTo) f.frequency.exponentialRampToValueAtTime(sweepTo, t + d);
    g.gain.setValueAtTime(v, t); g.gain.exponentialRampToValueAtTime(0.0001, t + d);
    src.connect(f); f.connect(g); g.connect(bus); src.start(t, Math.random() * 0.5); src.stop(t + d + 0.02);
  }
  function tone(f, d, type = 'square', v = 0.05, slide = 0, delay = 0) {
    if (muted) return; const a = audio(); if (!a) return;
    voice(master, a.currentTime + delay, { type, f, f2: slide ? f + slide : 0, d, v });
  }
  function noise(d, v = 0.1, cutoff = 800, delay = 0) {
    if (muted) return; const a = audio(); if (!a) return;
    hit(master, a.currentTime + delay, d, v, cutoff, 'lowpass');
  }

  /* Each dinosaur has its own voice: wave, pitch contour, vibrato, filter sweep */
  const ROARS = {
    T: { w: 'sawtooth', f: [180, 125, 58],   d: 0.85, lfo: 24, lp: [1600, 240], v: 0.2,  n: 0.12, nc: 800 },   // deep tyrant roar
    Z: { w: 'square',   f: [230, 165, 100],  d: 0.5,  lfo: 11, lp: [1000, 300], v: 0.1,  n: 0.05, nc: 500 },   // grunt
    I: { w: 'triangle', f: [80, 160, 72],    d: 1.0,  lfo: 5,  lp: [800, 280],  v: 0.26, n: 0.03, nc: 300 },   // low horn-like bellow
    O: { w: 'sawtooth', f: [135, 98, 62],    d: 0.65, lfo: 16, lp: [1000, 300], v: 0.2,  n: 0.08, nc: 500 },   // bull-like bellow
    S: { w: 'sawtooth', f: [650, 1500, 850], d: 0.45, lfo: 52, lp: [3600, 1400], v: 0.1, n: 0.08, nc: 3200 },  // shrill screech
    J: { w: 'sawtooth', f: [105, 78, 50],    d: 0.6,  lfo: 9,  lp: [520, 190],  v: 0.22, n: 0.08, nc: 360 },   // heavy rumble
    L: { w: 'sawtooth', f: [620, 330, 430],  d: 0.55, lfo: 64, lp: [3200, 900], v: 0.09, n: 0.14, nc: 4200 },  // hissing frill-rattle
  };
  function roarKind(k, big) {
    if (muted) return; const a = audio(); if (!a) return;
    const p = ROARS[k], t = a.currentTime, d = p.d * (big ? 1.5 : 1), v = p.v * (big ? 1.35 : 1);
    const osc = a.createOscillator(), lfo = a.createOscillator(), lg = a.createGain(), f = a.createBiquadFilter(), g = a.createGain();
    osc.type = p.w;
    osc.frequency.setValueAtTime(p.f[0], t);
    osc.frequency.exponentialRampToValueAtTime(p.f[1], t + d * 0.4);
    osc.frequency.exponentialRampToValueAtTime(p.f[2], t + d);
    lfo.frequency.value = p.lfo; lg.gain.value = p.f[0] * 0.07; lfo.connect(lg); lg.connect(osc.frequency);
    f.type = 'lowpass'; f.Q.value = 3; f.frequency.setValueAtTime(p.lp[0], t); f.frequency.exponentialRampToValueAtTime(p.lp[1], t + d);
    g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(v, t + 0.05); g.gain.exponentialRampToValueAtTime(0.0001, t + d);
    osc.connect(f); f.connect(g); g.connect(master);
    lfo.start(t); osc.start(t); osc.stop(t + d + 0.05); lfo.stop(t + d + 0.05);
    hit(master, t, d * 0.8, p.n * (big ? 1.4 : 1), p.nc, 'lowpass');
  }
  function whoosh(delay, d) {
    if (muted) return; const a = audio(); if (!a) return;
    hit(master, a.currentTime + delay, d, 0.12, 300, 'bandpass', 3200);
    voice(master, a.currentTime + delay, { type: 'sawtooth', f: 900, f2: 120, d, v: 0.025, lp: 1800 });
  }
  function boom(delay) {
    if (muted) return; const a = audio(); if (!a) return; const t = a.currentTime + delay;
    voice(master, t, { type: 'sine', f: 110, f2: 32, d: 0.55, v: 0.5 });
    hit(master, t, 0.5, 0.35, 900, 'lowpass', 120);
    hit(master, t + 0.04, 0.3, 0.12, 5000, 'highpass');
  }
  const sfx = {
    move()   { tone(200, 0.035, 'square', 0.015); },
    rotate() { tone(320, 0.06, 'triangle', 0.05, 200); },
    hold()   { tone(520, 0.09, 'triangle', 0.05, -200); },
    drop()   { tone(130, 0.14, 'sine', 0.2, -90); noise(0.1, 0.1, 500); },
    clear(n) { for (let i = 0; i <= n; i++) tone(330 * Math.pow(1.25, i * 1.6), 0.18, 'triangle', 0.06, 0, 0.3 + i * 0.07); },
    level()  { [440, 554, 660, 880].forEach((f, i) => tone(f, 0.18, 'square', 0.04, 0, i * 0.08)); },
    over()   { [330, 262, 196, 131].forEach((f, i) => tone(f, 0.35, 'sawtooth', 0.07, -20, i * 0.22)); setTimeout(() => roarKind('T', true), 500); },
  };

  /* ---------- Music: original adventurous D-minor loop (8 bars) ---------- */
  const PROG = ['Dm', 'Bb', 'Gm', 'A', 'Dm', 'F', 'Gm', 'A'];
  const CH = {
    Dm: { b: 38, p: [57, 62, 65] }, Bb: { b: 34, p: [58, 62, 65] }, Gm: { b: 43, p: [58, 62, 67] },
    A:  { b: 33, p: [57, 61, 64] }, F:  { b: 41, p: [57, 60, 65] },
  };
  // melody per bar: [step(0..15), midi note, length in steps]
  const MEL = {
    1: [[0, 65, 6], [8, 69, 8]],
    3: [[0, 76, 6], [8, 73, 8]],
    4: [[0, 74, 4], [4, 77, 2], [6, 76, 2], [8, 74, 4], [12, 69, 4]],
    5: [[0, 72, 4], [4, 69, 2], [6, 72, 2], [8, 77, 8]],
    6: [[0, 79, 4], [4, 77, 2], [6, 74, 2], [8, 70, 4], [12, 74, 4]],
    7: [[0, 73, 2], [2, 76, 2], [4, 81, 6], [10, 76, 2], [12, 73, 4]],
  };
  const mus = { timer: null, next: 0, step: 0, on: false };
  const mtof = (m) => 440 * Math.pow(2, (m - 69) / 12);
  const stepDur = () => 60 / (100 + Math.min(level - 1, 12) * 3) / 4;

  function playStep(step, t) {
    const bar = Math.floor(step / 16) % 8, s = step % 16, ch = CH[PROG[bar]], sd = stepDur(), hi = bar >= 4, B = musicBus;
    // bass
    if (s % 2 === 0) voice(B, t, { type: 'sawtooth', f: mtof(ch.b), d: sd * 1.7, v: s % 8 === 0 ? 0.2 : 0.12, lp: 380, a: 0.005 });
    // pad (two detuned layers)
    if (s === 0) for (const n of ch.p) {
      voice(B, t, { type: 'sawtooth', f: mtof(n), d: sd * 16, v: 0.026, lp: 1100, a: sd * 5, det: -8 });
      voice(B, t, { type: 'triangle', f: mtof(n), d: sd * 16, v: 0.04, a: sd * 5, det: 8 });
    }
    // arpeggio
    if (hi ? s % 2 === 0 : s % 4 === 0) {
      const n = ch.p[(s / (hi ? 2 : 4)) % 3] + 12;
      voice(B, t, { type: 'triangle', f: mtof(n), d: sd * 2.4, v: hi ? 0.07 : 0.05, a: 0.004 });
    }
    // lead
    const mel = MEL[bar];
    if (mel) for (const [ms, mn, ml] of mel) if (ms === s) {
      voice(B, t, { type: 'sawtooth', f: mtof(mn), d: sd * ml * 0.95, v: 0.07, lp: 2400, a: 0.04 });
      voice(B, t, { type: 'square', f: mtof(mn - 12), d: sd * ml * 0.95, v: 0.025, lp: 900, a: 0.04 });
    }
    // tribal drums
    if (s === 0 || s === 8 || (hi && s === 10)) voice(B, t, { type: 'sine', f: 125, f2: 42, d: 0.26, v: 0.5, a: 0.003 });
    if (s === 4 || s === 12) { voice(B, t, { type: 'sine', f: 210, f2: 120, d: 0.2, v: 0.22, a: 0.003 }); hit(B, t, 0.1, 0.07, 1800, 'bandpass'); }
    if (hi && (s === 14 || s === 15)) voice(B, t, { type: 'sine', f: 270, f2: 170, d: 0.13, v: 0.14, a: 0.003 });
    if (s % 2 === 0) hit(B, t, 0.05, 0.03, 6500, 'highpass');
    else if (hi) hit(B, t, 0.04, 0.018, 6500, 'highpass');
  }
  function musicTick() { while (mus.next < actx.currentTime + 0.18) { playStep(mus.step, mus.next); mus.next += stepDur(); mus.step++; } }
  function startMusic(reset) {
    if (!audio()) return;
    if (reset) mus.step = 0;
    mus.next = actx.currentTime + 0.08; mus.on = true;
    musicBus.gain.setTargetAtTime(muted ? 0 : MUSIC_VOL, actx.currentTime, 0.05);
    clearInterval(mus.timer); mus.timer = setInterval(musicTick, 30);
  }
  function stopMusic() {
    mus.on = false; clearInterval(mus.timer);
    if (actx && musicBus) musicBus.gain.setTargetAtTime(0, actx.currentTime, 0.08);
  }

  /* classic tiles were drawn for the original animal/shape pairing, so S and Z borrow each other's decorations */
  const SWAP = { S: 'Z', Z: 'S' };
  const classic = (() => {
  /* ==========================================================================
     CLASSIC style — bright scaly tiles that merge into one creature
     ========================================================================== */
  const shadeCache = new Map();
  function shade(hex, a) {
    const key = hex + a; let v = shadeCache.get(key); if (v) return v;
    const n = parseInt(hex.slice(1), 16), r = n >> 16 & 255, g = n >> 8 & 255, b = n & 255, t = a < 0 ? 0 : 255, p = Math.abs(a);
    v = `rgb(${Math.round(r + (t - r) * p)},${Math.round(g + (t - g) * p)},${Math.round(b + (t - b) * p)})`;
    shadeCache.set(key, v); return v;
  }
  function rgba(hex, a) { const n = parseInt(hex.slice(1), 16); return `rgba(${n >> 16 & 255},${n >> 8 & 255},${n & 255},${a})`; }
  function rrect(c, x, y, w, h, [tl, tr, br, bl]) {
    c.moveTo(x + tl, y); c.lineTo(x + w - tr, y); c.arcTo(x + w, y, x + w, y + tr, tr);
    c.lineTo(x + w, y + h - br); c.arcTo(x + w, y + h, x + w - br, y + h, br);
    c.lineTo(x + bl, y + h); c.arcTo(x, y + h, x, y + h - bl, bl);
    c.lineTo(x, y + tl); c.arcTo(x, y, x + tl, y, tl); c.closePath();
  }
  function disc(c, x, y, r) { c.beginPath(); c.arc(x, y, r, 0, Math.PI * 2); }
  function poly(c, pts) { c.beginPath(); c.moveTo(pts[0][0], pts[0][1]); for (let i = 1; i < pts.length; i++) c.lineTo(pts[i][0], pts[i][1]); c.closePath(); }

  /** Local-frame geometry. lj = [up,right,down,left] joined to a neighbour cell of the SAME dinosaur. */
  function bodyGeom(k, role, lj) {
    const I = 0.025;
    let x0 = lj[3] ? -0.5 : -0.5 + I, x1 = lj[1] ? 0.5 : 0.5 - I, y0 = lj[0] ? -0.5 : -0.5 + I, y1 = lj[2] ? 0.5 : 0.5 - I;
    const R = [0.13, 0.13, 0.13, 0.13];     // tl, tr, br, bl
    let taper = null;
    if (role === 'neck') { y0 = -0.3; y1 = 0.3; }
    if (k === 'I' && role === 'head') { y0 = -0.32; y1 = 0.32; }
    if (role === 'head' || role === 'horn') { R[1] = 0.34; R[2] = 0.28; }
    if (role === 'tail' || role === 'club') { R[0] = 0.2; R[3] = 0.2; if (!lj[0] && !lj[2]) taper = role === 'club' ? 0.22 : 0.16; }
    if (lj[0]) { R[0] = 0; R[1] = 0; } if (lj[1]) { R[1] = 0; R[2] = 0; }
    if (lj[2]) { R[2] = 0; R[3] = 0; } if (lj[3]) { R[3] = 0; R[0] = 0; }
    return { x0, x1, y0, y1, R, taper };
  }
  function bodyPath(c, g) {
    c.beginPath();
    if (g.taper != null) {
      const t = g.taper, lx = g.x0 + 0.07;
      c.moveTo(lx, -t); c.lineTo(g.x1, g.y0); c.lineTo(g.x1, g.y1); c.lineTo(lx, t); c.quadraticCurveTo(g.x0 - 0.02, 0, lx, -t); c.closePath();
    } else rrect(c, g.x0, g.y0, g.x1 - g.x0, g.y1 - g.y0, g.R);
  }
  /** outline only on edges that are NOT glued to the same dinosaur */
  function bodyStroke(c, g, lj) {
    c.beginPath();
    if (g.taper != null) {
      const t = g.taper, lx = g.x0 + 0.07;
      c.moveTo(lx, -t); c.lineTo(g.x1, g.y0);
      c.moveTo(g.x1, g.y1); c.lineTo(lx, t);
      c.quadraticCurveTo(g.x0 - 0.02, 0, lx, -t);
      if (!lj[1]) { c.moveTo(g.x1, g.y0); c.lineTo(g.x1, g.y1); }
      return;
    }
    const { x0, x1, y0, y1 } = g, [tl, tr, br, bl] = g.R, P = Math.PI;
    if (!lj[0]) { c.moveTo(x0 + tl, y0); c.lineTo(x1 - tr, y0); }
    if (!lj[1]) { c.moveTo(x1, y0 + tr); c.lineTo(x1, y1 - br); }
    if (!lj[2]) { c.moveTo(x1 - br, y1); c.lineTo(x0 + bl, y1); }
    if (!lj[3]) { c.moveTo(x0, y1 - bl); c.lineTo(x0, y0 + tl); }
    if (tr > 0) { c.moveTo(x1 - tr, y0); c.arc(x1 - tr, y0 + tr, tr, -P / 2, 0); }
    if (br > 0) { c.moveTo(x1, y1 - br); c.arc(x1 - br, y1 - br, br, 0, P / 2); }
    if (bl > 0) { c.moveTo(x0 + bl, y1); c.arc(x0 + bl, y1 - bl, bl, P / 2, P); }
    if (tl > 0) { c.moveTo(x0, y0 + tl); c.arc(x0 + tl, y0 + tl, tl, P, P * 1.5); }
  }

  function eye(c, x, y, r, iris) {
    c.fillStyle = 'rgba(0,0,0,.7)'; disc(c, x, y, r * 1.3); c.fill();
    const eg = c.createRadialGradient(x - r * 0.3, y - r * 0.3, r * 0.1, x, y, r);
    eg.addColorStop(0, '#fffbd0'); eg.addColorStop(0.35, iris); eg.addColorStop(1, shade(iris.startsWith('#') ? iris : '#aa6600', -0.45));
    c.fillStyle = eg; disc(c, x, y, r); c.fill();
    c.fillStyle = '#080400'; c.beginPath(); c.ellipse(x, y, r * 0.28, r * 0.86, 0, 0, Math.PI * 2); c.fill();
    c.fillStyle = 'rgba(255,255,255,.95)'; disc(c, x - r * 0.38, y - r * 0.4, r * 0.2); c.fill();
  }
  function teeth(c, x0, x1, y, n, h) {
    c.fillStyle = '#fff8e2'; c.strokeStyle = 'rgba(0,0,0,.5)'; c.lineWidth = 0.015;
    const step = (x1 - x0) / n;
    for (let i = 0; i < n; i++) { const x = x0 + i * step; poly(c, [[x, y], [x + step * 0.85, y], [x + step * 0.42, y + h]]); c.fill(); c.stroke(); }
  }

  /** anatomical skin texture, drawn in the cell's local frame; periods fit the cell so neighbours tile seamlessly */
  function texture(c, k, role, d, lj) {
    c.strokeStyle = 'rgba(0,0,0,.17)'; c.lineWidth = 0.022;
    for (let j = -2; j <= 2; j++) for (let i = -2; i <= 2; i++) {
      c.beginPath(); c.arc(i * 0.5 + (j & 1 ? 0.25 : 0), j * 0.25 + 0.1, 0.17, 0.25, Math.PI - 0.25); c.stroke();
    }
    c.strokeStyle = 'rgba(255,255,255,.07)';
    for (let j = -2; j <= 2; j++) for (let i = -2; i <= 2; i++) {
      c.beginPath(); c.arc(i * 0.5 + (j & 1 ? 0.25 : 0), j * 0.25 + 0.085, 0.17, Math.PI + 0.4, Math.PI * 2 - 0.4); c.stroke();
    }
    if (!lj[2]) { const bg = c.createLinearGradient(0, 0.2, 0, 0.5); bg.addColorStop(0, 'rgba(255,238,190,0)'); bg.addColorStop(1, 'rgba(255,238,190,.34)'); c.fillStyle = bg; c.fillRect(-0.6, 0.2, 1.2, 0.35); }
    if (!lj[0]) { c.fillStyle = 'rgba(0,0,0,.2)'; c.fillRect(-0.6, -0.55, 1.2, 0.17); }
    if (k === 'Z') {
      c.fillStyle = 'rgba(35,14,0,.42)';
      for (let i = -2; i <= 3; i++) { const x = i * 0.5 - 0.2; poly(c, [[x - 0.1, -0.5], [x + 0.03, -0.5], [x + 0.25, 0.5], [x + 0.12, 0.5]]); c.fill(); }
    } else if (k === 'I') {
      c.fillStyle = 'rgba(255,255,255,.2)'; disc(c, -0.2, -0.12, 0.09); c.fill(); disc(c, 0.26, 0.08, 0.07); c.fill(); disc(c, 0.0, 0.24, 0.06); c.fill();
      c.fillStyle = 'rgba(0,50,60,.25)'; disc(c, 0.12, -0.2, 0.06); c.fill(); disc(c, -0.3, 0.2, 0.05); c.fill();
    } else if (k === 'T') {
      c.fillStyle = 'rgba(0,0,0,.15)'; for (let i = -2; i <= 2; i++) c.fillRect(i * 0.25 - 0.03, -0.5, 0.06, 0.55);
    } else if (k === 'L') {
      c.fillStyle = 'rgba(255,255,255,.1)'; for (let i = -2; i <= 2; i++) c.fillRect(-0.5, i * 0.25 - 0.02, 1, 0.04);
    } else if (k === 'O') {
      c.fillStyle = 'rgba(80,50,0,.16)'; for (let i = -2; i <= 2; i++) disc(c, i * 0.25, 0.05, 0.05), c.fill();
    }
  }

  function decorate(c, k, role, d) {
    const A = d.accent;
    c.lineJoin = 'round';
    switch (role) {
      case 'head': case 'horn': {
        if (k === 'T') {
          eye(c, 0.1, -0.14, 0.1, '#ffc21a');
          c.strokeStyle = 'rgba(0,0,0,.7)'; c.lineWidth = 0.045; c.beginPath(); c.moveTo(0.46, 0.1); c.lineTo(-0.15, 0.13); c.stroke();
          teeth(c, -0.02, 0.44, 0.1, 4, 0.13);
          c.fillStyle = '#000'; disc(c, 0.38, -0.2, 0.028); c.fill();
          c.strokeStyle = 'rgba(0,0,0,.6)'; c.lineWidth = 0.045; c.beginPath(); c.moveTo(-0.05, -0.3); c.lineTo(0.28, -0.24); c.stroke();
        } else if (k === 'Z') {
          eye(c, 0.12, -0.12, 0.09, '#ff3b2f');
          c.strokeStyle = 'rgba(0,0,0,.7)'; c.lineWidth = 0.04; c.beginPath(); c.moveTo(0.46, 0.12); c.lineTo(-0.1, 0.16); c.stroke();
          teeth(c, 0.0, 0.44, 0.12, 5, 0.14);
          c.fillStyle = '#000'; disc(c, 0.4, -0.18, 0.025); c.fill();
        } else if (k === 'L') {
          c.fillStyle = A; c.strokeStyle = 'rgba(0,0,0,.65)'; c.lineWidth = 0.035;
          c.beginPath(); c.ellipse(-0.08, -0.34, 0.34, 0.12, -0.12, 0, Math.PI * 2); c.fill(); c.stroke();
          c.fillStyle = shade(A, -0.3); c.beginPath(); c.ellipse(-0.05, -0.18, 0.26, 0.06, -0.12, 0, Math.PI * 2); c.fill();
          eye(c, 0.16, 0.0, 0.09, '#ffe14d');
          c.strokeStyle = 'rgba(0,0,0,.7)'; c.lineWidth = 0.04; c.beginPath(); c.moveTo(0.46, 0.22); c.lineTo(0.0, 0.24); c.stroke();
          teeth(c, 0.12, 0.44, 0.22, 3, 0.1);
          c.fillStyle = '#000'; disc(c, 0.4, -0.04, 0.025); c.fill();
        } else if (k === 'I') {
          eye(c, 0.14, -0.06, 0.085, '#fff2a0');
          c.fillStyle = '#000'; disc(c, 0.4, -0.1, 0.022); c.fill();
          c.strokeStyle = 'rgba(0,0,0,.65)'; c.lineWidth = 0.035; c.beginPath(); c.arc(0.28, 0.02, 0.14, 0.2, 1.2); c.stroke();
        } else if (k === 'S') {
          eye(c, 0.08, -0.12, 0.09, '#ffd34d');
          c.fillStyle = shade(d.color, -0.5); poly(c, [[0.3, 0.02], [0.5, 0.12], [0.3, 0.32]]); c.fill();
          c.strokeStyle = 'rgba(0,0,0,.55)'; c.lineWidth = 0.03; c.beginPath(); c.moveTo(0.46, 0.14); c.lineTo(-0.1, 0.16); c.stroke();
        } else if (k === 'J') {
          eye(c, 0.1, -0.1, 0.09, '#ffd34d');
          c.fillStyle = A; c.strokeStyle = 'rgba(0,0,0,.65)'; c.lineWidth = 0.03;
          for (const [x, y] of [[-0.2, -0.33], [0.05, -0.36], [0.28, -0.3]]) { disc(c, x, y, 0.075); c.fill(); c.stroke(); }
          c.fillStyle = shade(d.color, -0.5); poly(c, [[0.28, 0.06], [0.5, 0.16], [0.3, 0.32]]); c.fill();
        } else { // Triceratops
          c.fillStyle = '#f6ecd0'; c.strokeStyle = 'rgba(0,0,0,.7)'; c.lineWidth = 0.035;
          poly(c, [[-0.02, -0.12], [0.2, -0.5], [0.34, -0.1]]); c.fill(); c.stroke();
          poly(c, [[0.32, -0.02], [0.5, -0.3], [0.5, 0.02]]); c.fill(); c.stroke();
          eye(c, 0.0, 0.1, 0.09, '#ffc21a');
          c.fillStyle = '#e9c46a'; poly(c, [[0.3, 0.15], [0.5, 0.2], [0.44, 0.46], [0.26, 0.4]]); c.fill(); c.stroke();
        }
        break;
      }
      case 'frill': {
        c.fillStyle = A; c.strokeStyle = 'rgba(0,0,0,.65)'; c.lineWidth = 0.03;
        for (let i = 0; i < 4; i++) { disc(c, -0.375 + i * 0.25, -0.37, 0.115); c.fill(); c.stroke(); }
        const fg = c.createRadialGradient(0.05, -0.1, 0.02, 0.05, -0.1, 0.34); fg.addColorStop(0, 'rgba(200,50,35,.7)'); fg.addColorStop(1, 'rgba(200,50,35,0)');
        c.fillStyle = fg; c.fillRect(-0.5, -0.5, 1, 0.9);
        break;
      }
      case 'plate': {
        const pg = c.createLinearGradient(0, -0.5, 0, -0.1); pg.addColorStop(0, shade(A, 0.35)); pg.addColorStop(1, shade(A, -0.15));
        c.fillStyle = pg; c.strokeStyle = 'rgba(0,0,0,.75)'; c.lineWidth = 0.04;
        poly(c, [[-0.38, -0.08], [-0.08, -0.5], [0.38, -0.08]]); c.fill(); c.stroke();
        c.strokeStyle = 'rgba(120,40,0,.6)'; c.lineWidth = 0.025; c.beginPath(); c.moveTo(-0.06, -0.42); c.lineTo(-0.02, -0.1); c.moveTo(-0.2, -0.22); c.lineTo(-0.04, -0.3); c.stroke();
        break;
      }
      case 'tail': {
        if (k === 'S') {
          c.fillStyle = A; c.strokeStyle = 'rgba(0,0,0,.75)'; c.lineWidth = 0.035;
          poly(c, [[-0.1, -0.12], [0.12, -0.5], [0.34, -0.12]]); c.fill(); c.stroke();
          c.fillStyle = '#f6ecd0'; poly(c, [[-0.42, -0.1], [-0.3, -0.44], [-0.16, -0.1]]); c.fill(); c.stroke();
          poly(c, [[-0.46, 0.08], [-0.52, 0.0], [-0.2, 0.0]]); c.fill();
        }
        break;
      }
      case 'leg': {
        const lg = c.createLinearGradient(-0.2, 0, 0.2, 0); lg.addColorStop(0, shade(d.color, -0.2)); lg.addColorStop(1, shade(d.color, -0.55));
        c.fillStyle = lg; c.strokeStyle = 'rgba(0,0,0,.7)'; c.lineWidth = 0.04;
        c.beginPath(); rrect(c, -0.2, 0.0, 0.4, 0.42, [0.09, 0.09, 0.09, 0.09]); c.fill(); c.stroke();
        c.fillStyle = '#f3ead0'; c.lineWidth = 0.02;
        for (const x of [-0.13, 0, 0.13]) { poly(c, [[x - 0.05, 0.4], [x + 0.05, 0.4], [x, 0.5]]); c.fill(); }
        break;
      }
      case 'club': {
        const cg = c.createRadialGradient(-0.27, -0.1, 0.03, -0.2, 0, 0.32); cg.addColorStop(0, shade(d.color, 0.3)); cg.addColorStop(1, shade(d.color, -0.45));
        c.fillStyle = cg; c.strokeStyle = 'rgba(0,0,0,.75)'; c.lineWidth = 0.04;
        disc(c, -0.2, 0, 0.3); c.fill(); c.stroke();
        c.fillStyle = A;
        poly(c, [[-0.33, -0.25], [-0.2, -0.5], [-0.07, -0.25]]); c.fill(); c.stroke();
        poly(c, [[-0.33, 0.25], [-0.2, 0.5], [-0.07, 0.25]]); c.fill(); c.stroke();
        break;
      }
      case 'armor': {
        c.strokeStyle = 'rgba(0,0,0,.65)'; c.lineWidth = 0.03;
        for (const [x, y] of [[-0.27, -0.2], [0.13, -0.26], [-0.07, 0.1], [0.3, 0.12], [-0.32, 0.3]]) {
          const sg = c.createRadialGradient(x - 0.03, y - 0.03, 0.01, x, y, 0.11); sg.addColorStop(0, '#ffffff'); sg.addColorStop(1, shade(A, -0.4));
          c.fillStyle = sg; disc(c, x, y, 0.1); c.fill(); c.stroke();
        }
        break;
      }
      default: break;
    }
  }

  const NO_OPT = { ghost: false, white: 0, heat: 0, alpha: 1 };
  /**
   * c, x,y = top-left px, s = size, k = dino kind, role, r = quarter-turns,
   * join = [up,right,down,left] in WORLD space: neighbour belongs to same dinosaur
   */
  function drawTile(c, x, y, s, k0, role, r, join, o) {
    o = o || NO_OPT;
    const d = PIECES[k0], k = SWAP[k0] || k0, lj = [join ? join[r % 4] : false, join ? join[(1 + r) % 4] : false, join ? join[(2 + r) % 4] : false, join ? join[(3 + r) % 4] : false];
    const g = bodyGeom(k, role, lj);
    c.save();
    c.translate(x + s / 2, y + s / 2); c.rotate(r * Math.PI / 2); c.scale(s, s);
    if (o.alpha < 1) c.globalAlpha = o.alpha;
    if (o.ghost) {
      bodyPath(c, g); c.fillStyle = rgba(d.color, 0.13); c.fill();
      bodyStroke(c, g, lj); c.strokeStyle = rgba(d.color, 0.85); c.lineWidth = 0.07; c.lineCap = 'round'; c.stroke();
      c.restore(); return;
    }
    // world-space light direction expressed in the local frame
    const ux = -Math.sin(r * Math.PI / 2), uy = -Math.cos(r * Math.PI / 2);
    const wTop = join && join[0], wBot = join && join[2];
    bodyPath(c, g);
    const gr = c.createLinearGradient(ux * 0.6, uy * 0.6, -ux * 0.6, -uy * 0.6);
    gr.addColorStop(0, wTop ? d.color : shade(d.color, 0.32)); gr.addColorStop(0.45, d.color); gr.addColorStop(1, wBot ? d.color : shade(d.color, -0.45));
    c.fillStyle = gr; c.fill();
    c.save(); c.clip();
    texture(c, k, role, d, lj);
    c.rotate(-r * Math.PI / 2);                       // world-space sheen & shadow
    if (!wTop) { const sg = c.createLinearGradient(0, -0.5, 0, -0.05); sg.addColorStop(0, 'rgba(255,255,255,.3)'); sg.addColorStop(1, 'rgba(255,255,255,0)'); c.fillStyle = sg; c.fillRect(-0.7, -0.7, 1.4, 0.7); }
    if (!wBot) { const sg = c.createLinearGradient(0, 0.1, 0, 0.5); sg.addColorStop(0, 'rgba(0,0,0,0)'); sg.addColorStop(1, 'rgba(0,0,0,.3)'); c.fillStyle = sg; c.fillRect(-0.7, 0.1, 1.4, 0.7); }
    c.restore();
    bodyStroke(c, g, lj); c.lineWidth = 0.05; c.strokeStyle = 'rgba(8,6,2,.78)'; c.lineCap = 'round'; c.stroke();
    decorate(c, k, role, d);
    if (o.heat > 0) { bodyPath(c, g); c.fillStyle = `rgba(255,${Math.round(150 - 80 * o.heat)},20,${0.7 * o.heat})`; c.fill(); }
    if (o.white > 0) { bodyPath(c, g); c.fillStyle = `rgba(255,255,255,${o.white})`; c.fill(); }
    c.restore();
  }

    return { drawTile };
  })();

  /* ==========================================================================
     REALISTIC style — every dinosaur is one hand-built illustration (a "sprite") that
     covers its whole tetromino. Each board cell shows its own slice of it, so
     cut-up dinosaurs after a line clear still look like pieces of one animal.
     ========================================================================== */
  const SPR = 128;                       // sprite pixels per cell
  const sprites = {};
  const IVORY = '#f1e8cf';

  function rgba(hex, a) { const n = parseInt(hex.slice(1), 16); return `rgba(${n >> 16 & 255},${n >> 8 & 255},${n & 255},${a})`; }
  function disc(c, x, y, r) { c.beginPath(); c.arc(x, y, r, 0, Math.PI * 2); }
  function poly(c, pts) { c.beginPath(); c.moveTo(pts[0][0], pts[0][1]); for (let i = 1; i < pts.length; i++) c.lineTo(pts[i][0], pts[i][1]); c.closePath(); }

  /** smooth closed/open curve through points (Catmull-Rom converted to Beziers) */
  function sp(c, pts, closed = true) {
    const n = pts.length, P = (i) => (closed ? pts[(i + n) % n] : pts[Math.max(0, Math.min(n - 1, i))]), m = closed ? n : n - 1;
    c.beginPath(); c.moveTo(pts[0][0], pts[0][1]);
    for (let i = 0; i < m; i++) {
      const p0 = P(i - 1), p1 = P(i), p2 = P(i + 1), p3 = P(i + 2);
      c.bezierCurveTo(p1[0] + (p2[0] - p0[0]) / 6, p1[1] + (p2[1] - p0[1]) / 6, p2[0] - (p3[0] - p1[0]) / 6, p2[1] - (p3[1] - p1[1]) / 6, p2[0], p2[1]);
    }
    if (closed) c.closePath();
  }

  /* skin textures (drawn inside a clip) */
  function scales(size, col, seed) {
    return (c, x0, y0, x1, y1) => {
      const r = mulberry(seed); c.strokeStyle = col; c.lineWidth = size * 0.14; let row = 0;
      for (let y = y0; y < y1 + size; y += size * 0.78, row++) for (let x = x0 - size; x < x1 + size; x += size) {
        c.beginPath(); c.arc(x + (row & 1 ? size / 2 : 0) + (r() - 0.5) * size * 0.25, y, size * 0.52, 0.2, Math.PI - 0.2); c.stroke();
      }
    };
  }
  function speckles(n, seed, cols, rmin, rmax) {
    return (c, x0, y0, x1, y1) => {
      const r = mulberry(seed);
      for (let i = 0; i < n; i++) { c.fillStyle = cols[Math.floor(r() * cols.length)]; disc(c, x0 + r() * (x1 - x0), y0 + r() * (y1 - y0), rmin + r() * (rmax - rmin)); c.fill(); }
    };
  }
  function bands(step, w, slant, col, from, to) {
    return (c, x0, y0, x1, y1) => {
      c.fillStyle = col;
      for (let x = Math.max(x0, from) - 1; x < Math.min(x1, to) + 1; x += step) { poly(c, [[x, y0 - 0.1], [x + w, y0 - 0.1], [x + w + slant, y1 + 0.1], [x + slant, y1 + 0.1]]); c.fill(); }
    };
  }
  const mix = (...fns) => (c, x0, y0, x1, y1) => fns.forEach((f) => f(c, x0, y0, x1, y1));

  /** one anatomical part: gradient skin + texture + soft inner shadow + sheen + outline */
  function part(c, pts, o) {
    let x0 = 1e9, y0 = 1e9, x1 = -1e9, y1 = -1e9;
    for (const p of pts) { x0 = Math.min(x0, p[0]); y0 = Math.min(y0, p[1]); x1 = Math.max(x1, p[0]); y1 = Math.max(y1, p[1]); }
    const h = y1 - y0;
    sp(c, pts);
    const g = c.createLinearGradient(0, y0, 0, y1);
    g.addColorStop(0, o.top); g.addColorStop(0.5, o.mid); g.addColorStop(1, o.bot);
    c.fillStyle = g; c.fill();
    c.save(); c.clip();
    if (o.belly) {
      const bg = c.createLinearGradient(0, y0 + h * 0.5, 0, y1); bg.addColorStop(0, 'rgba(0,0,0,0)'); bg.addColorStop(1, o.belly);
      c.fillStyle = bg; c.fillRect(x0, y0, x1 - x0, h);
    }
    if (o.tex) o.tex(c, x0, y0, x1, y1);
    c.lineJoin = 'round'; sp(c, pts);
    const k = Math.min(1, h / 0.7);                      // thin parts get a lighter inner shadow
    c.strokeStyle = `rgba(0,0,0,${0.13 * k})`; c.lineWidth = 0.3 * k; c.stroke();
    c.strokeStyle = `rgba(0,0,0,${0.2 * k})`; c.lineWidth = 0.15 * k; c.stroke();
    c.strokeStyle = `rgba(0,0,0,${0.24 * k})`; c.lineWidth = 0.05; c.stroke();
    const hg = c.createLinearGradient(0, y0, 0, y0 + h * 0.42); hg.addColorStop(0, 'rgba(255,255,255,.3)'); hg.addColorStop(1, 'rgba(255,255,255,0)');
    c.fillStyle = hg; c.fillRect(x0, y0, x1 - x0, h * 0.42);
    if (o.after) o.after(c, x0, y0, x1, y1);
    c.restore();
    sp(c, pts); c.lineJoin = 'round'; c.lineWidth = 0.016; c.strokeStyle = 'rgba(14,9,4,.85)'; c.stroke();
  }
  function eye(c, x, y, r, iris) {
    c.fillStyle = 'rgba(0,0,0,.8)'; c.beginPath(); c.ellipse(x, y, r * 1.35, r * 1.15, 0, 0, Math.PI * 2); c.fill();
    const g = c.createRadialGradient(x - r * 0.25, y - r * 0.25, r * 0.05, x, y, r); g.addColorStop(0, '#fffbe0'); g.addColorStop(0.3, iris); g.addColorStop(1, '#4a2a00');
    c.fillStyle = g; disc(c, x, y, r); c.fill();
    c.fillStyle = '#050200'; c.beginPath(); c.ellipse(x, y, r * 0.26, r * 0.85, 0, 0, Math.PI * 2); c.fill();
    c.fillStyle = 'rgba(255,255,255,.95)'; disc(c, x - r * 0.35, y - r * 0.4, r * 0.2); c.fill();
  }
  function teethRow(c, pts, h, flip) {
    c.fillStyle = IVORY; c.strokeStyle = 'rgba(60,40,20,.8)'; c.lineWidth = 0.008;
    for (let i = 0; i < pts.length; i++) {
      const [x, y, w] = pts[i], d = flip ? -h : h; poly(c, [[x, y], [x + w, y], [x + w * 0.45, y + d]]); c.fill(); c.stroke();
    }
  }
  function claw(c, x, y, dx, dy, w) {
    const nx = -dy, ny = dx, l = Math.hypot(nx, ny) || 1, ux = nx / l * w, uy = ny / l * w;
    const g = c.createLinearGradient(x, y, x + dx, y + dy); g.addColorStop(0, '#d8cdb2'); g.addColorStop(1, '#6b5c40');
    c.fillStyle = g; c.strokeStyle = 'rgba(30,20,10,.85)'; c.lineWidth = 0.012;
    c.beginPath(); c.moveTo(x - ux, y - uy); c.quadraticCurveTo(x + dx * 0.55 + ux * 0.4, y + dy * 0.55 + uy * 0.4, x + dx, y + dy); c.quadraticCurveTo(x + dx * 0.4 - ux * 0.2, y + dy * 0.4 - uy * 0.2, x + ux, y + uy); c.closePath(); c.fill(); c.stroke();
  }
  function brow(c, pts) { c.strokeStyle = 'rgba(15,8,2,.75)'; c.lineWidth = 0.035; c.lineCap = 'round'; sp(c, pts, false); c.stroke(); }
  function line(c, pts, col, w) { c.strokeStyle = col; c.lineWidth = w; c.lineCap = 'round'; sp(c, pts, false); c.stroke(); }

  const ART = {
    /* ---------- Tyrannosaurus (3x2): torso across the top, one big leg below ---------- */
    T(c) {
      const skin = { top: '#4e2615', mid: '#8a4829', bot: '#b98a5c', belly: 'rgba(235,205,150,.55)',
        tex: mix(scales(0.075, 'rgba(0,0,0,.12)', 11), bands(0.2, 0.07, 0.06, 'rgba(25,8,0,.3)', 0.25, 2.3), speckles(70, 5, ['rgba(255,220,170,.1)', 'rgba(0,0,0,.14)'], 0.006, 0.014)) };
      const legPts = [[1.0, 0.55], [1.35, 0.45], [1.8, 0.6], [1.96, 0.95], [1.86, 1.3], [1.68, 1.55], [1.72, 1.78], [1.94, 1.9], [2.0, 1.98], [1.1, 1.98], [1.2, 1.88], [1.42, 1.8], [1.38, 1.5], [1.15, 1.15], [0.98, 0.85]];
      c.save(); c.translate(-0.32, -0.02); part(c, legPts, { ...skin, top: '#331a0e', mid: '#5c3019', bot: '#7a5436', belly: null }); c.restore();   // far leg
      part(c, [[0.02, 0.42], [0.35, 0.34], [0.7, 0.26], [1.05, 0.2], [1.45, 0.17], [1.85, 0.2], [2.1, 0.13], [2.3, 0.08], [2.6, 0.05], [2.85, 0.12], [2.97, 0.26], [2.97, 0.4], [2.9, 0.5], [2.95, 0.6], [2.85, 0.72], [2.6, 0.76], [2.35, 0.72], [2.2, 0.85], [2.05, 1.0], [1.7, 1.08], [1.3, 1.1], [1.0, 1.05], [0.8, 0.85], [0.5, 0.62], [0.2, 0.52]], skin);
      part(c, legPts, { ...skin, tex: mix(scales(0.075, 'rgba(0,0,0,.12)', 12), speckles(40, 8, ['rgba(0,0,0,.15)'], 0.006, 0.014)) });
      for (const [x, y, dx, dy] of [[1.85, 1.93, 0.14, 0.05], [1.6, 1.95, 0.1, 0.05], [1.4, 1.95, 0.08, 0.05]]) claw(c, x, y, dx, dy, 0.035);
      // tiny arm
      part(c, [[1.95, 0.9], [2.15, 0.92], [2.3, 1.05], [2.4, 1.14], [2.3, 1.18], [2.2, 1.1], [2.05, 1.08]], { ...skin, bot: '#8a6a45', belly: null });
      claw(c, 2.38, 1.13, 0.1, 0.05, 0.02); claw(c, 2.34, 1.17, 0.09, 0.07, 0.02);
      // head details
      brow(c, [[2.38, 0.17], [2.5, 0.12], [2.65, 0.15]]); eye(c, 2.52, 0.22, 0.055, '#ffbd1f');
      c.fillStyle = '#120804'; disc(c, 2.9, 0.24, 0.016); c.fill();
      line(c, [[2.95, 0.5], [2.8, 0.55], [2.6, 0.56], [2.42, 0.53]], 'rgba(10,3,0,.9)', 0.03);
      teethRow(c, [[2.5, 0.54, 0.05], [2.57, 0.56, 0.05], [2.64, 0.56, 0.05], [2.71, 0.55, 0.05], [2.78, 0.54, 0.05], [2.85, 0.51, 0.05]], 0.07, false);
      teethRow(c, [[2.6, 0.6, 0.04], [2.7, 0.6, 0.04], [2.8, 0.58, 0.04]], -0.04, false);
    },

    /* ---------- Triceratops (2x2) ---------- */
    O(c) {
      const hide = { top: '#5d5a3c', mid: '#85835a', bot: '#b9b085', belly: 'rgba(225,215,170,.45)',
        tex: mix(scales(0.08, 'rgba(0,0,0,.12)', 21), speckles(80, 3, ['rgba(0,0,0,.12)', 'rgba(255,255,230,.08)'], 0.006, 0.016)) };
      const leg = (x, top) => [[x, top], [x + 0.38, top], [x + 0.4, top + 0.35], [x + 0.46, top + 0.5], [x - 0.02, top + 0.53], [x + 0.02, top + 0.35]];
      const dark = { ...hide, top: '#3b3a26', mid: '#57553a', bot: '#706d4d', belly: null };
      part(c, leg(0.4, 1.45), dark); part(c, leg(1.18, 1.45), dark);                                // far legs
      part(c, [[0.02, 1.08], [0.3, 0.95], [0.55, 0.78], [0.9, 0.7], [1.25, 0.74], [1.45, 0.9], [1.5, 1.2], [1.45, 1.5], [1.2, 1.62], [0.8, 1.64], [0.45, 1.58], [0.28, 1.35], [0.12, 1.18]], hide);
      // frill
      const frill = [[1.0, 0.95], [0.94, 0.55], [1.04, 0.25], [1.3, 0.07], [1.6, 0.09], [1.82, 0.28], [1.85, 0.6], [1.74, 0.92], [1.5, 1.05]];
      part(c, frill, { top: '#9c4a34', mid: '#c4724c', bot: '#e3b98a', tex: mix(scales(0.1, 'rgba(60,10,0,.18)', 4), (cc, x0, y0, x1, y1) => {
        cc.strokeStyle = 'rgba(70,15,5,.35)'; cc.lineWidth = 0.02;
        for (let a = -0.9; a <= 0.9; a += 0.3) { cc.beginPath(); cc.moveTo(1.4, 0.95); cc.lineTo(1.4 + Math.sin(a) * 0.6, 0.95 - Math.cos(a) * 0.9); cc.stroke(); }
      }) });
      for (const [x, y] of [[0.96, 0.58], [1.03, 0.3], [1.2, 0.13], [1.45, 0.07], [1.68, 0.14], [1.82, 0.32], [1.85, 0.58]]) { const g = c.createRadialGradient(x - 0.01, y - 0.01, 0.005, x, y, 0.06); g.addColorStop(0, '#fff6dc'); g.addColorStop(1, '#b7a070'); c.fillStyle = g; disc(c, x, y, 0.055); c.fill(); c.strokeStyle = 'rgba(40,20,5,.8)'; c.lineWidth = 0.012; c.stroke(); }
      // head
      part(c, [[1.45, 0.95], [1.6, 0.85], [1.8, 0.92], [1.95, 1.08], [2.0, 1.25], [1.96, 1.45], [1.78, 1.54], [1.55, 1.47], [1.42, 1.3]], { ...hide, top: '#6e6a47', mid: '#8f8c60', bot: '#c4b98e' });
      part(c, [[1.88, 1.12], [1.99, 1.2], [2.0, 1.4], [1.9, 1.5], [1.82, 1.4], [1.84, 1.22]], { top: '#e8d9a0', mid: '#cdb77a', bot: '#8e7a45' });  // beak
      const horn = (pts) => part(c, pts, { top: '#fff4d6', mid: '#e3d3a4', bot: '#8d7a50' });
      horn([[1.6, 0.92], [1.7, 0.6], [1.86, 0.34], [1.93, 0.28], [1.86, 0.55], [1.8, 0.9]]);
      horn([[1.9, 1.1], [1.97, 0.97], [2.0, 0.94], [1.99, 1.12]]);
      brow(c, [[1.6, 1.0], [1.7, 0.96], [1.8, 1.0]]); eye(c, 1.7, 1.08, 0.048, '#f2b21c');
      // near legs
      part(c, leg(0.52, 1.4), { ...hide, belly: null }); part(c, leg(1.1, 1.4), { ...hide, belly: null });
      for (const x of [0.56, 0.72, 0.88, 1.14, 1.3, 1.46]) claw(c, x, 1.94, 0.01, 0.045, 0.03);
    },

    /* ---------- Stegosaurus (3x2): tail high at the left, head low at the right ---------- */
    Z(c) {
      const skin = { top: '#334c22', mid: '#5d7d38', bot: '#9aa862', belly: 'rgba(215,210,150,.5)',
        tex: mix(scales(0.085, 'rgba(0,0,0,.12)', 31), speckles(90, 9, ['rgba(0,0,0,.14)', 'rgba(220,230,150,.1)'], 0.007, 0.018)) };
      const dark = { ...skin, top: '#223317', mid: '#3b5226', bot: '#566a38', belly: null };
      const hind = [[0.95, 1.15], [1.4, 1.1], [1.52, 1.4], [1.42, 1.75], [1.48, 1.95], [0.95, 1.97], [1.0, 1.75], [0.9, 1.4]];
      const front = [[1.85, 1.3], [2.2, 1.3], [2.26, 1.6], [2.22, 1.95], [1.8, 1.97], [1.85, 1.7]];
      c.save(); c.translate(-0.28, 0); part(c, hind, dark); c.restore(); c.save(); c.translate(-0.25, 0); part(c, front, dark); c.restore();
      // tail with thagomizer
      part(c, [[0.72, 0.68], [0.5, 0.62], [0.28, 0.6], [0.04, 0.66], [0.03, 0.78], [0.26, 0.8], [0.5, 0.9], [0.78, 1.05]], skin);
      for (const [x, y, dx, dy] of [[0.1, 0.62, -0.06, -0.3], [0.22, 0.6, -0.02, -0.34], [0.12, 0.78, -0.1, 0.22], [0.26, 0.78, -0.02, 0.28]]) {
        const g = c.createLinearGradient(x, y, x + dx, y + dy); g.addColorStop(0, '#e8dcc0'); g.addColorStop(1, '#5b4a2a'); c.fillStyle = g;
        poly(c, [[x - 0.045, y], [x + dx, y + dy], [x + 0.05, y]]); c.fill(); c.strokeStyle = 'rgba(20,10,0,.85)'; c.lineWidth = 0.014; c.stroke();
      }
      // plates behind the body
      const plates = [[0.9, 0.7, 0.3], [1.15, 0.57, 0.42], [1.4, 0.52, 0.5], [1.65, 0.52, 0.46], [1.88, 0.62, 0.37], [2.08, 0.77, 0.28]];
      for (const [x, y, h] of plates) {
        const pts = [[x - 0.13, y + 0.06], [x - 0.09, y - h * 0.6], [x - 0.01, y - h], [x + 0.1, y - h * 0.55], [x + 0.15, y + 0.06]];
        part(c, pts, { top: '#f08a3c', mid: '#cf5a22', bot: '#8a2c10', tex: (cc, x0, y0, x1, y1) => { cc.strokeStyle = 'rgba(70,10,0,.45)'; cc.lineWidth = 0.014; for (let i = -2; i <= 2; i++) { cc.beginPath(); cc.moveTo(x + i * 0.025, y0 + (y1 - y0) * 0.95); cc.lineTo(x + i * 0.045, y0 + (y1 - y0) * 0.15); cc.stroke(); } } });
      }
      part(c, [[0.7, 0.8], [0.95, 0.62], [1.3, 0.5], [1.7, 0.52], [2.0, 0.68], [2.2, 0.9], [2.3, 1.15], [2.15, 1.45], [1.8, 1.55], [1.4, 1.55], [1.05, 1.42], [0.8, 1.15], [0.68, 0.95]], skin);
      part(c, [[2.05, 0.8], [2.35, 0.92], [2.55, 1.2], [2.75, 1.3], [2.95, 1.45], [2.98, 1.6], [2.76, 1.72], [2.5, 1.7], [2.28, 1.48], [2.08, 1.2]], skin);
      part(c, front, { ...skin, belly: null }); part(c, hind, { ...skin, belly: null });
      for (const [x, y] of [[1.0, 1.95], [1.17, 1.96], [1.34, 1.95], [1.9, 1.95], [2.05, 1.96], [2.2, 1.95]]) claw(c, x, y, 0.0, 0.04, 0.03);
      eye(c, 2.78, 1.45, 0.036, '#e9c04a');
      line(c, [[2.97, 1.58], [2.82, 1.62], [2.66, 1.6]], 'rgba(10,3,0,.85)', 0.022);
      c.fillStyle = '#e4d8b0'; poly(c, [[2.88, 1.5], [2.98, 1.56], [2.9, 1.63]]); c.fill();
    },

    /* ---------- Velociraptor (3x2): head high at the right, tail low at the left ---------- */
    S(c) {
      const skin = { top: '#7a3208', mid: '#cf6d1f', bot: '#f0b160', belly: 'rgba(250,230,185,.6)',
        tex: mix(scales(0.06, 'rgba(0,0,0,.12)', 41), bands(0.16, 0.06, 0.22, 'rgba(35,12,0,.45)', 0.2, 2.6)) };
      const leg = [[1.0, 1.05], [1.45, 1.0], [1.65, 1.3], [1.45, 1.6], [1.6, 1.75], [1.8, 1.9], [1.86, 1.97], [1.2, 1.97], [1.3, 1.9], [1.3, 1.75], [1.18, 1.55], [0.98, 1.3]];
      c.save(); c.translate(-0.25, -0.03); part(c, leg, { ...skin, top: '#4a1d04', mid: '#8a430f', bot: '#a8703a', belly: null }); c.restore();
      part(c, [[0.02, 1.42], [0.3, 1.3], [0.65, 1.2], [0.95, 1.0], [1.25, 0.72], [1.55, 0.55], [1.85, 0.4], [2.05, 0.25], [2.3, 0.12], [2.6, 0.1], [2.85, 0.2], [2.98, 0.3], [2.95, 0.42], [2.7, 0.48], [2.45, 0.5], [2.25, 0.48], [2.0, 0.62], [1.9, 0.85], [1.75, 1.15], [1.4, 1.32], [1.1, 1.3], [0.85, 1.3], [0.55, 1.42], [0.25, 1.5]], skin);
      part(c, leg, { ...skin, belly: null, tex: mix(scales(0.06, 'rgba(0,0,0,.12)', 42), bands(0.16, 0.06, 0.1, 'rgba(35,12,0,.4)', 0.9, 1.9)) });
      claw(c, 1.62, 1.82, 0.22, 0.1, 0.035);                                          // the sickle claw
      for (const [x, y, dx, dy] of [[1.75, 1.96, 0.12, 0.03], [1.55, 1.97, 0.1, 0.03], [1.38, 1.97, 0.1, 0.03]]) claw(c, x, y, dx, dy, 0.03);
      part(c, [[1.9, 0.85], [2.15, 0.95], [2.35, 1.05], [2.46, 1.12], [2.38, 1.18], [2.2, 1.13], [1.98, 1.08]], { ...skin, belly: null });
      claw(c, 2.44, 1.12, 0.1, 0.04, 0.02); claw(c, 2.4, 1.17, 0.09, 0.07, 0.02);
      brow(c, [[2.38, 0.17], [2.5, 0.12], [2.65, 0.15]]); eye(c, 2.52, 0.22, 0.05, '#ff6a1a');
      c.fillStyle = '#120804'; disc(c, 2.9, 0.26, 0.013); c.fill();
      line(c, [[2.95, 0.43], [2.8, 0.47], [2.6, 0.48], [2.44, 0.46]], 'rgba(10,3,0,.9)', 0.026);
      teethRow(c, [[2.5, 0.47, 0.045], [2.57, 0.48, 0.045], [2.64, 0.48, 0.045], [2.71, 0.47, 0.045], [2.78, 0.46, 0.045], [2.85, 0.44, 0.045]], 0.065, false);
    },

    /* ---------- Ankylosaurus (3x2): armoured body, club tail raised at the left ---------- */
    J(c) {
      const hide = { top: '#37495a', mid: '#617789', bot: '#9aa8b2', belly: 'rgba(210,215,200,.35)',
        tex: mix(scales(0.08, 'rgba(0,0,0,.12)', 51), speckles(70, 6, ['rgba(0,0,0,.14)', 'rgba(255,255,255,.07)'], 0.006, 0.014)) };
      const dark = { ...hide, top: '#222d38', mid: '#3a4958', bot: '#566472', belly: null };
      const leg = (x) => [[x, 1.62], [x + 0.38, 1.62], [x + 0.4, 1.85], [x + 0.46, 1.97], [x - 0.04, 1.98], [x, 1.85]];
      part(c, leg(0.78), dark); part(c, leg(1.9), dark);
      // tail stalk rising to the club
      part(c, [[0.88, 1.4], [0.62, 1.4], [0.44, 1.22], [0.34, 0.95], [0.31, 0.78], [0.44, 0.76], [0.5, 0.95], [0.6, 1.17], [0.78, 1.3], [0.92, 1.33]], hide);
      const club = [[0.12, 0.56], [0.2, 0.34], [0.4, 0.26], [0.6, 0.34], [0.66, 0.56], [0.55, 0.78], [0.36, 0.84], [0.18, 0.76]];
      part(c, club, { top: '#6d7e8c', mid: '#46586a', bot: '#26323d', tex: scales(0.09, 'rgba(0,0,0,.12)', 7) });
      for (const [x, y, dx, dy] of [[0.12, 0.5, -0.08, -0.08], [0.2, 0.34, -0.05, -0.12], [0.4, 0.26, 0.0, -0.12], [0.6, 0.34, 0.07, -0.1], [0.66, 0.56, 0.12, 0.0], [0.55, 0.78, 0.1, 0.1], [0.18, 0.76, -0.1, 0.08]]) {
        const g = c.createLinearGradient(x, y, x + dx, y + dy); g.addColorStop(0, '#d9cfb4'); g.addColorStop(1, '#6a5a3a'); c.fillStyle = g;
        const nx = -dy, ny = dx; poly(c, [[x - nx * 0.4, y - ny * 0.4], [x + dx, y + dy], [x + nx * 0.4, y + ny * 0.4]]); c.fill(); c.strokeStyle = 'rgba(20,10,0,.85)'; c.lineWidth = 0.012; c.stroke();
      }
      // flank spikes
      for (let x = 0.95; x < 2.5; x += 0.19) { const g = c.createLinearGradient(x, 1.62, x - 0.02, 1.8); g.addColorStop(0, '#6a5a3a'); g.addColorStop(1, '#e0d6bc'); c.fillStyle = g; poly(c, [[x - 0.05, 1.67], [x + 0.05, 1.67], [x - 0.02, 1.82]]); c.fill(); }
      const body = [[0.7, 1.45], [0.85, 1.2], [1.2, 1.05], [1.7, 1.0], [2.1, 1.06], [2.4, 1.2], [2.55, 1.4], [2.45, 1.65], [2.1, 1.78], [1.5, 1.8], [0.95, 1.75], [0.72, 1.62]];
      part(c, body, { ...hide, after: (cc, x0, y0, x1, y1) => {
        // bony plates (osteoderms) in rows
        const r = mulberry(77);
        for (let row = 0; row < 3; row++) for (let x = 0.8 + (row & 1) * 0.12; x < 2.55; x += 0.24) {
          const y = 1.1 + row * 0.2 + (r() - 0.5) * 0.02, w = 0.19, h = 0.15;
          const g = cc.createLinearGradient(0, y - h / 2, 0, y + h / 2); g.addColorStop(0, '#d8c79a'); g.addColorStop(1, '#8a7650');
          cc.fillStyle = g; cc.strokeStyle = 'rgba(25,15,5,.85)'; cc.lineWidth = 0.014;
          cc.beginPath(); cc.ellipse(x, y, w / 2, h / 2, 0, 0, Math.PI * 2); cc.fill(); cc.stroke();
          cc.fillStyle = 'rgba(255,255,255,.35)'; cc.beginPath(); cc.ellipse(x - 0.02, y - 0.03, 0.035, 0.02, 0, 0, Math.PI * 2); cc.fill();
        }
      } });
      for (let x = 0.95; x < 2.4; x += 0.2) { const y = 1.02 + 0.1 * Math.pow((x - 1.6) / 0.9, 2); const g = c.createLinearGradient(x, y - 0.14, x, y); g.addColorStop(0, '#efe5c8'); g.addColorStop(1, '#8a7650'); c.fillStyle = g; poly(c, [[x - 0.06, y + 0.01], [x + 0.01, y - 0.13], [x + 0.07, y + 0.01]]); c.fill(); c.strokeStyle = 'rgba(25,15,5,.8)'; c.lineWidth = 0.012; c.stroke(); }
      part(c, [[2.4, 1.35], [2.65, 1.3], [2.85, 1.38], [2.97, 1.52], [2.92, 1.66], [2.7, 1.72], [2.45, 1.68]], { ...hide, top: '#4a5c6d' });
      for (const [x, y] of [[2.46, 1.32], [2.58, 1.28]]) { disc(c, x, y, 0.05); c.fillStyle = '#e0d4b0'; c.fill(); c.strokeStyle = 'rgba(25,15,5,.85)'; c.lineWidth = 0.014; c.stroke(); }
      eye(c, 2.72, 1.44, 0.036, '#e9c04a'); line(c, [[2.95, 1.6], [2.8, 1.64], [2.62, 1.62]], 'rgba(10,3,0,.85)', 0.02);
      part(c, leg(1.05), { ...hide, belly: null }); part(c, leg(2.15), { ...hide, belly: null });
      for (const x of [1.12, 1.27, 1.42, 2.22, 2.37, 2.52]) claw(c, x, 1.95, 0.0, 0.04, 0.025);
    },

    /* ---------- Dilophosaurus (3x2): body low, neck and crested head raised at the right ---------- */
    L(c) {
      const skin = { top: '#3d2e52', mid: '#6d5a8a', bot: '#a897bd', belly: 'rgba(225,215,170,.5)',
        tex: mix(scales(0.07, 'rgba(0,0,0,.12)', 61), speckles(110, 13, ['rgba(20,10,35,.28)', 'rgba(255,255,255,.08)'], 0.008, 0.02)) };
      const leg = [[1.1, 1.3], [1.6, 1.25], [1.8, 1.5], [1.6, 1.75], [1.75, 1.9], [1.95, 1.97], [1.2, 1.97], [1.35, 1.9], [1.38, 1.7], [1.2, 1.5]];
      c.save(); c.translate(-0.25, -0.03); part(c, leg, { ...skin, top: '#231a33', mid: '#43365a', bot: '#5e5074', belly: null }); c.restore();
      part(c, [[0.02, 1.45], [0.4, 1.32], [0.8, 1.2], [1.1, 1.08], [1.5, 1.0], [1.9, 1.0], [2.1, 0.85], [2.2, 0.6], [2.3, 0.35], [2.4, 0.18], [2.65, 0.12], [2.9, 0.2], [2.98, 0.32], [2.95, 0.42], [2.75, 0.5], [2.55, 0.52], [2.5, 0.7], [2.55, 0.95], [2.5, 1.2], [2.3, 1.55], [1.9, 1.68], [1.4, 1.68], [1.1, 1.6], [0.8, 1.55], [0.4, 1.55], [0.1, 1.55]], skin);
      part(c, leg, { ...skin, belly: null });
      for (const [x, y, dx, dy] of [[1.88, 1.96, 0.12, 0.03], [1.68, 1.97, 0.1, 0.03], [1.5, 1.97, 0.1, 0.03]]) claw(c, x, y, dx, dy, 0.03);
      part(c, [[2.25, 1.15], [2.45, 1.2], [2.58, 1.3], [2.66, 1.38], [2.58, 1.42], [2.48, 1.34], [2.3, 1.3]], { ...skin, belly: null });
      claw(c, 2.64, 1.37, 0.09, 0.04, 0.018);
      // twin crests
      part(c, [[2.42, 0.2], [2.45, 0.06], [2.62, 0.0], [2.84, 0.04], [2.88, 0.14], [2.7, 0.13], [2.55, 0.2]], { top: '#ffb35c', mid: '#e0562a', bot: '#8e1f0e', tex: (cc, x0, y0, x1, y1) => { cc.strokeStyle = 'rgba(70,5,0,.5)'; cc.lineWidth = 0.012; for (let x = 2.5; x < 2.85; x += 0.06) { cc.beginPath(); cc.moveTo(x, y1); cc.lineTo(x + 0.02, y0); cc.stroke(); } } });
      brow(c, [[2.42, 0.25], [2.52, 0.2], [2.64, 0.23]]); eye(c, 2.55, 0.3, 0.05, '#ffe14d');
      c.fillStyle = '#120804'; disc(c, 2.92, 0.28, 0.013); c.fill();
      line(c, [[2.95, 0.42], [2.8, 0.47], [2.62, 0.48], [2.5, 0.46]], 'rgba(10,3,0,.9)', 0.025);
      teethRow(c, [[2.56, 0.47, 0.04], [2.63, 0.48, 0.04], [2.7, 0.48, 0.04], [2.77, 0.47, 0.04], [2.84, 0.45, 0.04]], 0.06, false);
    },

    /* ---------- Brachiosaurus (4x1): long neck to the right ---------- */
    I(c) {
      const skin = { top: '#1f5a54', mid: '#3f8f86', bot: '#8cc3b2', belly: 'rgba(225,235,190,.45)',
        tex: mix(scales(0.07, 'rgba(0,0,0,.12)', 71), speckles(100, 17, ['rgba(0,40,35,.3)', 'rgba(255,255,255,.1)'], 0.008, 0.02)) };
      const dark = { ...skin, top: '#123632', mid: '#245c55', bot: '#3d7a70', belly: null };
      const leg = (x) => [[x, 0.62], [x + 0.36, 0.62], [x + 0.38, 0.85], [x + 0.44, 0.97], [x - 0.04, 0.98], [x, 0.85]];
      part(c, leg(1.18), dark); part(c, leg(1.98), dark);
      part(c, [[1.05, 0.45], [0.7, 0.5], [0.35, 0.58], [0.03, 0.72], [0.03, 0.78], [0.4, 0.7], [0.75, 0.66], [1.05, 0.62]], skin);
      part(c, [[1.0, 0.42], [1.2, 0.28], [1.55, 0.25], [1.95, 0.27], [2.25, 0.38], [2.32, 0.55], [2.1, 0.7], [1.7, 0.74], [1.3, 0.74], [1.05, 0.62]], skin);
      part(c, [[2.15, 0.34], [2.5, 0.26], [2.85, 0.2], [3.2, 0.14], [3.45, 0.1], [3.6, 0.07], [3.85, 0.1], [3.97, 0.17], [3.95, 0.26], [3.75, 0.28], [3.55, 0.26], [3.3, 0.3], [2.95, 0.38], [2.6, 0.48], [2.3, 0.6]], skin);
      part(c, leg(1.05), { ...skin, belly: null }); part(c, leg(1.85), { ...skin, belly: null });
      for (const x of [1.12, 1.26, 1.4, 1.92, 2.06, 2.2]) claw(c, x, 0.965, 0, 0.03, 0.025);
      eye(c, 3.8, 0.16, 0.028, '#f4d86a'); c.fillStyle = '#071410'; disc(c, 3.93, 0.12, 0.01); c.fill();
      line(c, [[3.96, 0.23], [3.85, 0.25], [3.75, 0.24]], 'rgba(10,3,0,.8)', 0.014);
    },
  };

  function buildSprites() {
    for (const k of KINDS) {
      const bb = BB[k], cv = document.createElement('canvas');
      cv.width = bb.w * SPR; cv.height = bb.h * SPR;
      const c = cv.getContext('2d'); c.scale(SPR, SPR); c.lineCap = 'round'; c.lineJoin = 'round';
      ART[k](c);
      sprites[k] = cv;
    }
    window.DINO_SPRITES = sprites;      // exposed for debugging
  }

  const fx = document.createElement('canvas'); fx.width = fx.height = SPR;
  const fxc = fx.getContext('2d');
  const NO_OPT = { ghost: false, white: 0, heat: 0, alpha: 1 };
  /**
   * Draw one cell = one slice of the dinosaur sprite.
   * mx,my = slice position inside the sprite, r = quarter turns,
   * join = [up,right,down,left] in WORLD space (neighbour is the same dinosaur; used for the ghost outline).
   */
  function drawSprite(c, x, y, s, k, mx, my, r, join, o) {
    o = o || NO_OPT;
    const spr = sprites[k]; if (!spr) return;
    c.save();
    c.translate(x + s / 2, y + s / 2); c.rotate(r * Math.PI / 2);
    if (o.alpha < 1) c.globalAlpha = o.alpha;
    c.imageSmoothingEnabled = true; c.imageSmoothingQuality = 'high';
    if (o.ghost) {
      c.globalAlpha = 0.3 * o.alpha; c.drawImage(spr, mx * SPR, my * SPR, SPR, SPR, -s / 2, -s / 2, s, s); c.globalAlpha = o.alpha;
      c.strokeStyle = rgba(PIECES[k].color, 0.8); c.lineWidth = Math.max(1.5, s * 0.06); c.lineCap = 'round'; c.beginPath();
      const h = s / 2 - c.lineWidth / 2;
      for (let i = 0; i < 4; i++) {
        if (join && join[(i + r) % 4]) continue;
        if (i === 0) { c.moveTo(-h, -h); c.lineTo(h, -h); } else if (i === 1) { c.moveTo(h, -h); c.lineTo(h, h); } else if (i === 2) { c.moveTo(h, h); c.lineTo(-h, h); } else { c.moveTo(-h, h); c.lineTo(-h, -h); }
      }
      c.stroke();
    } else if (o.white > 0 || o.heat > 0) {
      c.fillStyle = rgba(PIECES[k].color, 0.16); c.fillRect(-s / 2, -s / 2, s, s);
      fxc.globalCompositeOperation = 'source-over'; fxc.clearRect(0, 0, SPR, SPR);
      fxc.drawImage(spr, mx * SPR, my * SPR, SPR, SPR, 0, 0, SPR, SPR);
      fxc.globalCompositeOperation = 'source-atop';
      if (o.heat > 0) { fxc.fillStyle = `rgba(255,${Math.round(150 - 80 * o.heat)},20,${0.75 * o.heat})`; fxc.fillRect(0, 0, SPR, SPR); }
      if (o.white > 0) { fxc.fillStyle = `rgba(255,255,255,${o.white})`; fxc.fillRect(0, 0, SPR, SPR); }
      fxc.globalCompositeOperation = 'source-over';
      c.drawImage(fx, -s / 2, -s / 2, s, s);
    } else {
      c.fillStyle = rgba(PIECES[k].color, 0.16); c.fillRect(-s / 2, -s / 2, s, s);
      const e = 0.4, f = e / s * SPR;          // tiny overlap hides hairline seams between neighbouring slices
      c.drawImage(spr, mx * SPR - f, my * SPR - f, SPR + 2 * f, SPR + 2 * f, -s / 2 - e, -s / 2 - e, s + 2 * e, s + 2 * e);
    }
    c.restore();
  }


  /* ---------- graphics style switch ---------- */
  function drawCell(c, x, y, s, k, mx, my, r, join, o, role) {
    if (gfx === 'classic') classic.drawTile(c, x, y, s, k, role, r, join, o);
    else drawSprite(c, x, y, s, k, mx, my, r, join, o);
  }

  /* ---------- Particles & floating text ---------- */
  function emit(t, x, y, vx, vy, max, size, color) {
    if (particles.length > 1100) return;
    particles.push({ t, x, y, vx, vy, life: 0, max, size, color, rot: Math.random() * 6, vr: (Math.random() - 0.5) * 12 });
  }
  function burst(x, y, color, n, power, spread = 1) {
    for (let i = 0; i < n; i++) {
      const a = Math.random() * Math.PI * 2, sp = (0.3 + Math.random()) * power;
      emit('debris', x, y, Math.cos(a) * sp * spread, Math.sin(a) * sp - power * 0.25, 0.5 + Math.random() * 0.6, cs * (0.08 + Math.random() * 0.12), color);
    }
  }
  function dust(x, y, n) {
    for (let i = 0; i < n; i++) emit('smoke', x + (Math.random() - 0.5) * cs, y, (Math.random() - 0.5) * cs * 3, -Math.random() * cs * 0.8, 0.5 + Math.random() * 0.4, cs * (0.15 + Math.random() * 0.2), '#a89a82');
  }
  function floatText(text, color = '#ffd35a', size = 1) { floaters.push({ text, color, size, t: 0, max: 1.6 }); }

  /* ---------- Game flow ---------- */
  function hud() { elScore.textContent = score; elLevel.textContent = level; elLines.textContent = lines; elBest.textContent = best; }
  function showOverlay(title, text, btn) { ovTitle.textContent = title; ovText.textContent = text; ovBtn.textContent = btn; overlay.classList.remove('hidden'); }
  function hideOverlay() { overlay.classList.add('hidden'); }

  function resetGame() {
    board = newBoard(); queue = []; holdKind = null; canHold = true;
    score = 0; level = 1; lines = 0; combo = -1; b2b = false; clearing = null;
    particles = []; floaters = []; shake = 0; acc = 0;
    state = 'playing'; hideOverlay(); hud();
    spawn(nextKind()); startMusic(true);
  }

  function spawn(k) {
    cur = makePiece(k);
    elCur.textContent = PIECES[k].name;
    acc = 0; lockTimer = 0; resets = 0;
    if (collides(cur.minos, cur.x, cur.y)) { cur.y--; return gameOver(); }
    if (!collides(cur.minos, cur.x, cur.y + 1)) cur.y++;
    lowest = cur.y;
    drawPreviews();
  }

  function gameOver() {
    state = 'over'; stopMusic();
    if (score > best) { best = score; try { localStorage.setItem('dinotetris.best', String(best)); } catch (e) { /* ignore */ } }
    hud(); sfx.over();
    showOverlay('THE DINOSAURS ESCAPED!', `Score: ${score}\nLines: ${lines} · Level: ${level}${score && score >= best ? '\nNew record!' : ''}`, 'Play again');
  }

  function afterMove() {
    if (cur.y > lowest) { lowest = cur.y; resets = 0; lockTimer = 0; }
    else if (grounded() && resets < MAX_RESETS) { lockTimer = 0; resets++; }
  }
  function tryMove(dx, dy) {
    if (!cur || collides(cur.minos, cur.x + dx, cur.y + dy)) return false;
    cur.x += dx; cur.y += dy; afterMove(); return true;
  }

  function rotate(dir) {
    if (!cur || cur.k === 'O') return;
    const d = PIECES[cur.k], N = d.N;
    const rotated = cur.minos.map((m) => (dir > 0 ? { x: N - 1 - m.y, y: m.x, role: m.role, mx: m.mx, my: m.my } : { x: m.y, y: N - 1 - m.x, role: m.role, mx: m.mx, my: m.my }));
    const from = (d.s0 + cur.rot) % 4, to = (d.s0 + cur.rot + dir + 4) % 4;
    const table = cur.k === 'I' ? KICKS_I : KICKS_JLSTZ;
    for (const [kx, ky] of table[from + '>' + to]) {
      const nx = cur.x + kx, ny = cur.y - ky;
      if (!collides(rotated, nx, ny)) {
        cur.minos = rotated; cur.x = nx; cur.y = ny; cur.rot = (cur.rot + dir + 4) % 4;
        afterMove(); sfx.rotate(); return;
      }
    }
  }

  function ghostY() { let y = cur.y; while (!collides(cur.minos, cur.x, y + 1)) y++; return y; }

  function hardDrop() {
    if (!cur) return;
    const gy = ghostY(), dist = gy - cur.y;
    for (const m of cur.minos) burst((cur.x + m.x + 0.5) * cs, (cur.y + m.y - HIDDEN + 0.5) * cs, PIECES[cur.k].accent, 2, cs * 3, 0.4);
    cur.y = gy; score += dist * 2; shake = Math.min(1, 0.3 + dist * 0.04);
    sfx.drop(); lockPiece(true);
  }

  function hold() {
    if (!cur || !canHold) return;
    const k = cur.k; canHold = false; sfx.hold();
    if (holdKind) { const h = holdKind; holdKind = k; spawn(h); } else { holdKind = k; spawn(nextKind()); }
    drawPreviews();
  }

  function lockPiece(fromHard) {
    const c = cur, now = performance.now();
    let allHidden = true;
    for (const m of c.minos) {
      const bx = c.x + m.x, by = c.y + m.y;
      if (by >= HIDDEN) allHidden = false;
      if (by >= 0) board[by][bx] = { k: c.k, role: m.role, mx: m.mx, my: m.my, r: c.rot, id: c.id, f: now };
      const px = (bx + 0.5) * cs, py = (by - HIDDEN + 1) * cs;
      burst(px, py - cs * 0.5, PIECES[c.k].color, 2, cs * 2.4);
      if (!c.minos.some((o) => o.x === m.x && o.y === m.y + 1)) dust(px, py, fromHard ? 3 : 2);   // dust only under the feet
    }
    if (!fromHard) shake = Math.max(shake, 0.2);
    cur = null; canHold = true;
    const full = [];
    for (let r = 0; r < ROWS; r++) if (board[r].every(Boolean)) full.push(r);
    roarKind(c.k, full.length === 4);          // the dinosaur roars as it lands

    if (full.length) {
      const n = full.length;
      combo++;
      let pts = [0, 100, 300, 500, 800][n] * level;
      if (n === 4) { if (b2b) pts = Math.floor(pts * 1.5); b2b = true; } else b2b = false;
      pts += combo > 0 ? 50 * combo * level : 0;
      score += pts; lines += n;
      if (n === 4) floatText('TETRIS! METEOR SHOWER!', '#ff9d3c', 1.0);
      else floatText(['', 'SINGLE', 'DOUBLE', 'TRIPLE'][n], '#ffd35a');
      if (n === 4 && b2b && pts > 0) floatText('BACK-TO-BACK ×1.5', '#9ff0b0', 0.8);
      if (combo > 0) floatText(`COMBO ×${combo}`, '#8fd3ff', 0.8);
      sfx.clear(n);
      const newLevel = Math.floor(lines / 10) + 1;
      if (newLevel > level) { level = newLevel; floatText(`LEVEL ${level}`, '#ffffff', 0.9); setTimeout(sfx.level, 700); }
      startMeteors(full);
    } else combo = -1;
    if (score > best) best = score;
    hud();
    if (!full.length) {
      if (allHidden) return gameOver();   // lock-out above the skyline
      spawn(nextKind());
    }
  }

  /* ---------- Meteor strike (line clear animation) ---------- */
  function startMeteors(rows) {
    const meteors = rows.map((row, i) => {
      const col = 1 + Math.floor(Math.random() * (COLS - 2)), tx = (col + 0.5) * cs, ty = (row - HIDDEN + 0.5) * cs;
      const dy = ty + cs * 4;
      whoosh(i * METEOR_GAP, METEOR_FLY); boom(i * METEOR_GAP + METEOR_FLY);
      return { row, delay: i * METEOR_GAP, tx, ty, sx: tx + dy * 0.3, sy: -cs * 4, hit: false, seed: Math.random() * 20 };
    });
    clearing = { rows, t: 0, dur: (rows.length - 1) * METEOR_GAP + METEOR_FLY + METEOR_LINGER, meteors, hitAt: {} };
  }
  function meteorPos(m, u) {
    const e = Math.pow(u, 1.45);
    return { x: m.sx + (m.tx - m.sx) * e, y: m.sy + (m.ty - m.sy) * e };
  }
  function impact(m) {
    m.hit = true; clearing.hitAt[m.row] = clearing.t;
    const fire = ['#fff1a8', '#ffc23a', '#ff8a1c', '#ff4a0a'];
    for (let col = 0; col < COLS; col++) {
      const cx = (col + 0.5) * cs, cy = (m.row - HIDDEN + 0.5) * cs, cell = board[m.row][col];
      const dist = Math.abs(cx - m.tx) / cs;
      for (let i = 0; i < 5; i++) emit('fire', cx, cy, (cx - m.tx) * 1.2 + (Math.random() - 0.5) * cs * 4, -cs * (2 + Math.random() * 6), 0.5 + Math.random() * 0.5, cs * (0.25 + Math.random() * 0.3), fire[Math.floor(Math.random() * 4)]);
      if (cell) burst(cx, cy, PIECES[cell.k].color, 3, cs * (4 + Math.max(0, 5 - dist)));
      emit('smoke', cx, cy, (Math.random() - 0.5) * cs * 2, -cs * (1 + Math.random() * 2), 0.9, cs * 0.4, '#6b5d4c');
    }
    shake = 1;
  }
  function updateMeteors() {
    for (const m of clearing.meteors) {
      const u = (clearing.t - m.delay) / METEOR_FLY;
      if (u > 0 && u < 1) {
        const p = meteorPos(m, u);
        for (let i = 0; i < 3; i++) emit('fire', p.x + (Math.random() - 0.5) * cs * 0.4, p.y + (Math.random() - 0.5) * cs * 0.4, (Math.random() - 0.5) * cs, -cs * Math.random(), 0.3 + Math.random() * 0.3, cs * (0.2 + Math.random() * 0.25), Math.random() < 0.5 ? '#ffb02e' : '#ff5a12');
        if (Math.random() < 0.5) emit('smoke', p.x, p.y, (Math.random() - 0.5) * cs, 0, 0.7, cs * 0.3, '#5a4a3a');
      } else if (u >= 1 && !m.hit) impact(m);
    }
  }
  function drawMeteor(c, m, u) {
    const p = meteorPos(m, u), dx = m.sx - m.tx, dy = m.sy - m.ty, dl = Math.hypot(dx, dy), ux = dx / dl, uy = dy / dl;
    const L = cs * (4 + 6 * u), tx = p.x + ux * L, ty = p.y + uy * L, R = cs * (0.5 + 0.12 * u);
    c.save(); c.globalCompositeOperation = 'lighter'; c.lineCap = 'round';
    let g = c.createLinearGradient(p.x, p.y, tx, ty);
    g.addColorStop(0, 'rgba(255,235,160,.95)'); g.addColorStop(0.3, 'rgba(255,140,30,.6)'); g.addColorStop(1, 'rgba(255,60,0,0)');
    c.strokeStyle = g; c.lineWidth = R * 1.5; c.beginPath(); c.moveTo(p.x, p.y); c.lineTo(tx, ty); c.stroke();
    g = c.createLinearGradient(p.x, p.y, tx, ty);
    g.addColorStop(0, 'rgba(255,255,230,.9)'); g.addColorStop(0.5, 'rgba(255,200,90,.3)'); g.addColorStop(1, 'rgba(255,200,90,0)');
    c.strokeStyle = g; c.lineWidth = R * 0.6; c.beginPath(); c.moveTo(p.x, p.y); c.lineTo(tx * 0.5 + p.x * 0.5, ty * 0.5 + p.y * 0.5); c.stroke();
    const glow = c.createRadialGradient(p.x, p.y, 0, p.x, p.y, R * 3.4);
    glow.addColorStop(0, 'rgba(255,230,160,.85)'); glow.addColorStop(0.35, 'rgba(255,120,30,.4)'); glow.addColorStop(1, 'rgba(255,60,0,0)');
    c.fillStyle = glow; c.fillRect(p.x - R * 3.4, p.y - R * 3.4, R * 6.8, R * 6.8);
    c.restore();
    // the rock itself
    c.save(); c.translate(p.x, p.y); c.rotate(m.seed + u * 6);
    c.beginPath();
    for (let i = 0; i < 9; i++) { const a = i / 9 * Math.PI * 2, rr = R * (0.82 + 0.28 * Math.sin(m.seed * 7 + i * 2.3)); i ? c.lineTo(Math.cos(a) * rr, Math.sin(a) * rr) : c.moveTo(Math.cos(a) * rr, Math.sin(a) * rr); }
    c.closePath();
    const rg = c.createRadialGradient(-R * 0.3, -R * 0.3, R * 0.1, 0, 0, R * 1.1); rg.addColorStop(0, '#6b4a30'); rg.addColorStop(1, '#1d0f06');
    c.fillStyle = rg; c.fill(); c.strokeStyle = '#ff9a2a'; c.lineWidth = Math.max(1.5, cs * 0.06); c.stroke();
    c.strokeStyle = '#ffb347'; c.lineWidth = Math.max(1, cs * 0.045); c.beginPath();
    c.moveTo(-R * 0.5, -R * 0.1); c.lineTo(-R * 0.1, R * 0.15); c.lineTo(R * 0.25, -R * 0.2); c.moveTo(-R * 0.1, R * 0.15); c.lineTo(R * 0.05, R * 0.6); c.stroke();
    c.restore();
  }

  function finishClear() {
    const rows = clearing.rows;
    board = board.filter((_, i) => !rows.includes(i));
    while (board.length < ROWS) board.unshift(Array(COLS).fill(null));
    clearing = null;
    spawn(nextKind());
  }

  function togglePause() {
    if (state === 'playing') { state = 'paused'; stopMusic(); showOverlay('PAUSED', 'The dinosaurs are resting…', 'Resume'); }
    else if (state === 'paused') { state = 'playing'; hideOverlay(); startMusic(false); }
  }

  /* ---------- Update ---------- */
  function update(dt) {
    for (const p of particles) {
      p.life += dt;
      if (p.t === 'fire') { p.vy -= cs * 5 * dt; p.vx *= 1 - 1.6 * dt; }
      else if (p.t === 'smoke') { p.vy -= cs * 1.4 * dt; p.vx *= 1 - 2 * dt; }
      else p.vy += cs * 22 * dt;
      p.x += p.vx * dt; p.y += p.vy * dt; p.rot += p.vr * dt;
    }
    particles = particles.filter((p) => p.life < p.max);
    for (const f of floaters) f.t += dt;
    floaters = floaters.filter((f) => f.t < f.max);
    shake = Math.max(0, shake - dt * 3);
    if (state !== 'playing') return;

    if (clearing) { clearing.t += dt; updateMeteors(); if (clearing.t >= clearing.dur) finishClear(); return; }
    if (!cur) return;

    if (hDir !== 0) {
      dasT += dt;
      if (dasT >= DAS) {
        arrT += dt;
        while (arrT >= ARR) { arrT -= ARR; if (tryMove(hDir, 0)) sfx.move(); else { arrT = 0; break; } }
      }
    }
    const gi = heldDown ? Math.max(gravity() / 20, 0.001) : gravity();
    acc += dt;
    let n = 0;
    while (acc >= gi && n++ < 30) {
      if (!tryMove(0, 1)) { acc = 0; break; }
      if (heldDown) score += 1;
      acc -= gi;
    }
    if (n) hud();
    if (grounded()) {
      acc = 0; lockTimer += dt;
      if (lockTimer >= LOCK_DELAY) lockPiece(false);
    } else lockTimer = 0;
  }

  /* ---------- Rendering ---------- */
  function sizeCanvas(cv, ctx, w, h) {
    cv.width = Math.round(w * dpr); cv.height = Math.round(h * dpr);
    cv.style.width = w + 'px'; cv.style.height = h + 'px';
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
  }

  let compact = false;
  function layout() {
    dpr = Math.min(window.devicePixelRatio || 1, 2.5);
    if (innerWidth < 1 || innerHeight < 1) { setTimeout(layout, 200); return; }   // some in-app browsers report 0 at start
    const root = document.documentElement, app = document.querySelector('.app');
    const touch = matchMedia('(pointer: coarse)').matches, landscape = innerWidth > innerHeight;
    const grid = !landscape && innerWidth <= 900;              // portrait phone / small tablet
    const short = innerHeight <= 520;                          // phone held sideways
    compact = grid || (touch && short);
    const tiny = grid && innerWidth < 380;
    const flags = { touch, grid, compact, short, tiny, float: touch && short && landscape };
    for (const k in flags) root.classList.toggle('is-' + k, !!flags[k]);

    // preview canvases first: their size changes the height of the panels we measure below
    const pvW = tiny ? 62 : compact ? 84 : 130;
    sizeCanvas(holdCv, hctx, pvW, compact ? 44 : 70);
    sizeCanvas(nextCv, nctx, pvW, compact ? 80 : 5 * 62);

    // measure what is really left for the board
    const cstyle = getComputedStyle(app), padV = parseFloat(cstyle.paddingTop) + parseFloat(cstyle.paddingBottom), padH = parseFloat(cstyle.paddingLeft) + parseFloat(cstyle.paddingRight);
    const gap = parseFloat(cstyle.rowGap) || 0;
    const title = document.querySelector('.title'), bar = document.querySelector('.touch'), bs = getComputedStyle(bar);
    const barInFlow = bs.display !== 'none' && bs.position === 'static';
    const q = (s) => document.querySelector(s);
    let used = padV + 12;                                      // + board border & safety margin
    let blocks = 1;                                            // the .game block
    if (title.offsetHeight) { used += title.offsetHeight; blocks++; }
    if (barInFlow) { used += bar.offsetHeight; blocks++; }
    used += gap * (blocks - 1);
    let availW;
    if (grid) {
      used += Math.max(q('.p-hold').offsetHeight, q('.stats').offsetHeight, q('.p-next').offsetHeight) + 6;
      availW = app.clientWidth - padH - 8;
    } else {
      availW = app.clientWidth - padH - 2 * q('.side').offsetWidth - 32 - 8;
    }
    const availH = app.clientHeight - used;
    cs = Math.max(10, Math.min(38, Math.floor(Math.min(availH / VIS, availW / COLS))));
    sizeCanvas(boardCv, bctx, COLS * cs, VIS * cs);
    buildBoardBg(); drawPreviews(); drawBgStatic();
  }

  function joinFor(set, x, y) { return [set.has(x + ',' + (y - 1)), set.has((x + 1) + ',' + y), set.has(x + ',' + (y + 1)), set.has((x - 1) + ',' + y)]; }
  function drawPiecePreview(c, k, cxm, cym, s, dim) {
    const bb = BB[k], w = bb.w * s, h = bb.h * s;
    c.save(); if (dim) c.globalAlpha = 0.35;
    if (gfx === 'classic') {
      const set = new Set(PIECES[k].m.map(([x, y]) => x + ',' + y));
      for (const [x, y, role] of PIECES[k].m) classic.drawTile(c, cxm - w / 2 + (x - bb.x0) * s, cym - h / 2 + (y - bb.y0) * s, s, k, role, 0, joinFor(set, x, y));
    } else {
      c.imageSmoothingEnabled = true; c.imageSmoothingQuality = 'high';
      c.drawImage(sprites[k], cxm - w / 2, cym - h / 2, w, h);
    }
    c.restore();
  }
  function drawPreviews() {
    if (!board) return;
    const narrow = compact;
    const hw = parseFloat(holdCv.style.width), hh = parseFloat(holdCv.style.height);
    hctx.clearRect(0, 0, hw, hh);
    if (holdKind) {
      drawPiecePreview(hctx, holdKind, hw / 2, hh / 2 - (narrow ? 0 : 6), narrow ? 12 : 19, !canHold);
      if (!narrow) { hctx.fillStyle = '#c9d8c4'; hctx.font = '10px sans-serif'; hctx.textAlign = 'center'; hctx.fillText(PIECES[holdKind].name, hw / 2, hh - 3); }
    }
    const nw = parseFloat(nextCv.style.width), nh = parseFloat(nextCv.style.height);
    nctx.clearRect(0, 0, nw, nh);
    const slots = narrow ? 2 : 5, slotH = narrow ? 40 : 62;
    for (let i = 0; i < slots; i++) {
      const k = queue[i]; if (!k) continue;
      drawPiecePreview(nctx, k, nw / 2, i * slotH + (narrow ? slotH / 2 : 28), narrow ? 12 : (i === 0 ? 20 : 17), false);
      if (!narrow) { nctx.fillStyle = '#c9d8c4'; nctx.font = '10px sans-serif'; nctx.textAlign = 'center'; nctx.fillText(PIECES[k].name, nw / 2, i * slotH + slotH - 3); }
    }
  }

  /** pre-rendered cave/jungle floor behind the grid */
  function buildBoardBg() {
    const W = COLS * cs, H = VIS * cs;
    boardBg = document.createElement('canvas'); boardBg.width = Math.round(W * dpr); boardBg.height = Math.round(H * dpr);
    const c = boardBg.getContext('2d'); c.scale(dpr, dpr);
    const rnd = mulberry(77);
    const bg = c.createLinearGradient(0, 0, 0, H); bg.addColorStop(0, '#06130e'); bg.addColorStop(0.6, '#0a1d14'); bg.addColorStop(1, '#14301d');
    c.fillStyle = bg; c.fillRect(0, 0, W, H);
    for (let i = 0; i < W * H / 140; i++) { c.fillStyle = rnd() < 0.5 ? `rgba(255,255,255,${0.012 + rnd() * 0.03})` : `rgba(0,0,0,${0.1 + rnd() * 0.15})`; c.fillRect(rnd() * W, rnd() * H, 1 + rnd() * 2.5, 1 + rnd() * 2.5); }
    // sun shafts through the canopy
    for (let i = 0; i < 4; i++) {
      const a = (0.1 + i * 0.26 + rnd() * 0.08) * W, w = cs * (0.8 + rnd() * 1.2), g = c.createLinearGradient(a, 0, a - cs * 4, H);
      g.addColorStop(0, 'rgba(200,255,190,.07)'); g.addColorStop(1, 'rgba(200,255,190,0)'); c.fillStyle = g;
      c.beginPath(); c.moveTo(a, 0); c.lineTo(a + w, 0); c.lineTo(a + w - cs * 4, H); c.lineTo(a - cs * 4, H); c.fill();
    }
    // dinosaur footprints pressed into the mud
    const print = (x, y, ang, sz) => {
      c.save(); c.translate(x, y); c.rotate(ang); c.fillStyle = 'rgba(0,0,0,.28)';
      c.beginPath(); c.ellipse(0, sz * 0.5, sz * 0.5, sz * 0.45, 0, 0, Math.PI * 2); c.fill();
      for (const a of [-0.6, 0, 0.6]) { c.save(); c.translate(Math.sin(a) * sz * 1.05, -Math.cos(a) * sz * 0.8); c.rotate(a); c.beginPath(); c.ellipse(0, 0, sz * 0.2, sz * 0.42, 0, 0, Math.PI * 2); c.fill(); c.restore(); }
      c.restore();
    };
    print(W * 0.25, H * 0.82, 0.3, cs * 0.55); print(W * 0.62, H * 0.62, -0.2, cs * 0.5); print(W * 0.38, H * 0.34, 0.15, cs * 0.45); print(W * 0.78, H * 0.15, -0.35, cs * 0.4);
    // ferns at the very bottom
    c.strokeStyle = 'rgba(2,10,6,.7)'; c.lineCap = 'round';
    for (let i = 0; i < 9; i++) { const x = rnd() * W, h = cs * (1 + rnd() * 1.4); c.lineWidth = 2; c.beginPath(); c.moveTo(x, H); c.quadraticCurveTo(x + (rnd() - 0.5) * cs, H - h * 0.6, x + (rnd() - 0.5) * cs * 1.6, H - h); c.stroke(); }
    // grid
    c.strokeStyle = 'rgba(170,230,180,.06)'; c.lineWidth = 1; c.beginPath();
    for (let i = 1; i < COLS; i++) { c.moveTo(i * cs + 0.5, 0); c.lineTo(i * cs + 0.5, H); }
    for (let j = 1; j < VIS; j++) { c.moveTo(0, j * cs + 0.5); c.lineTo(W, j * cs + 0.5); }
    c.stroke();
    const vg = c.createRadialGradient(W / 2, H / 2, H * 0.25, W / 2, H / 2, H * 0.8); vg.addColorStop(0, 'rgba(0,0,0,0)'); vg.addColorStop(1, 'rgba(0,0,0,.5)');
    c.fillStyle = vg; c.fillRect(0, 0, W, H);
  }

  const OPT = { ghost: false, white: 0, heat: 0, alpha: 1 };
  function setOpt(g, w, h, a) { OPT.ghost = g; OPT.white = w; OPT.heat = h; OPT.alpha = a; return OPT; }

  function render() {
    const W = COLS * cs, H = VIS * cs, c = bctx, now = performance.now();
    c.clearRect(0, 0, W, H);
    c.save();
    if (shake > 0) c.translate((Math.random() - 0.5) * shake * cs * 0.4, (Math.random() - 0.5) * shake * cs * 0.4);
    if (boardBg && boardBg.width && boardBg.height) c.drawImage(boardBg, 0, 0, W, H);

    if (board) {
      // locked dinosaurs (cells glued to their own kind)
      for (let r = HIDDEN; r < ROWS; r++) for (let col = 0; col < COLS; col++) {
        const cell = board[r][col]; if (!cell) continue;
        let heat = 0, alpha = 1;
        if (clearing && clearing.rows.includes(r)) {
          const hitT = clearing.hitAt[r];
          if (hitT != null) { const age = clearing.t - hitT; if (age > METEOR_LINGER) continue; heat = Math.min(1, age * 7); alpha = Math.max(0, 1 - age / METEOR_LINGER); }
          else { const m = clearing.meteors.find((q) => q.row === r), u = (clearing.t - m.delay) / METEOR_FLY; heat = u > 0.45 ? (u - 0.45) * 0.7 : 0; }
        }
        const id = cell.id, up = board[r - 1] && board[r - 1][col], dn = board[r + 1] && board[r + 1][col];
        const join = [!!up && up.id === id, !!board[r][col + 1] && board[r][col + 1].id === id, !!dn && dn.id === id, !!board[r][col - 1] && board[r][col - 1].id === id];
        drawCell(c, col * cs, (r - HIDDEN) * cs, cs, cell.k, cell.mx, cell.my, cell.r, join, setOpt(false, Math.max(0, 1 - (now - cell.f) / 240) * 0.65, heat, alpha), cell.role);
      }
      // ghost + active piece
      if (cur) {
        const set = new Set(cur.minos.map((m) => m.x + ',' + m.y)), gy = ghostY();
        for (const m of cur.minos) {
          const by = gy + m.y - HIDDEN; if (by < 0) continue;
          drawCell(c, (cur.x + m.x) * cs, by * cs, cs, cur.k, m.mx, m.my, cur.rot, joinFor(set, m.x, m.y), setOpt(true, 0, 0, 1), m.role);
        }
        for (const m of cur.minos) {
          const by = cur.y + m.y - HIDDEN; if (by < -1) continue;
          drawCell(c, (cur.x + m.x) * cs, by * cs, cs, cur.k, m.mx, m.my, cur.rot, joinFor(set, m.x, m.y), setOpt(false, 0, 0, 1), m.role);
        }
      }
    }
    // meteors, impact flashes and shockwaves
    if (clearing) {
      for (const m of clearing.meteors) {
        const u = (clearing.t - m.delay) / METEOR_FLY;
        if (u > 0 && u < 1) drawMeteor(c, m, u);
        const hitT = clearing.hitAt[m.row];
        if (hitT != null) {
          const age = clearing.t - hitT, y = (m.row - HIDDEN + 0.5) * cs;
          if (age < 0.55) {
            const a = 1 - age / 0.55;
            c.save(); c.globalCompositeOperation = 'lighter';
            const lg = c.createLinearGradient(0, y - cs, 0, y + cs); lg.addColorStop(0, 'rgba(255,160,40,0)'); lg.addColorStop(0.5, `rgba(255,220,140,${0.75 * a})`); lg.addColorStop(1, 'rgba(255,160,40,0)');
            c.fillStyle = lg; c.fillRect(0, y - cs, W, cs * 2);
            const rg = c.createRadialGradient(m.tx, y, 0, m.tx, y, cs * (1 + age * 9)); rg.addColorStop(0, `rgba(255,240,200,${0.7 * a})`); rg.addColorStop(0.5, `rgba(255,140,40,${0.3 * a})`); rg.addColorStop(1, 'rgba(255,100,20,0)');
            c.fillStyle = rg; c.fillRect(0, y - cs * 6, W, cs * 12);
            c.strokeStyle = `rgba(255,210,130,${0.8 * a})`; c.lineWidth = cs * 0.22 * a + 1;
            c.beginPath(); c.ellipse(m.tx, y, cs * (0.5 + age * 16), cs * (0.2 + age * 4), 0, 0, Math.PI * 2); c.stroke();
            c.restore();
          }
        }
      }
    }
    // particles
    for (const p of particles) {
      const u = p.life / p.max;
      c.save();
      if (p.t === 'fire') {
        c.globalCompositeOperation = 'lighter'; c.globalAlpha = Math.max(0, 1 - u);
        const r = p.size * (1.3 - 0.9 * u), g = c.createRadialGradient(p.x, p.y, 0, p.x, p.y, r * 1.6);
        g.addColorStop(0, p.color); g.addColorStop(1, 'rgba(255,60,0,0)'); c.fillStyle = g; c.fillRect(p.x - r * 1.6, p.y - r * 1.6, r * 3.2, r * 3.2);
      } else if (p.t === 'smoke') {
        c.globalAlpha = Math.max(0, (1 - u) * 0.38); c.fillStyle = p.color; disc(c, p.x, p.y, p.size * (1 + u * 2.4)); c.fill();
      } else {
        c.globalAlpha = Math.max(0, 1 - u); c.translate(p.x, p.y); c.rotate(p.rot); c.fillStyle = p.color; c.fillRect(-p.size / 2, -p.size / 2, p.size, p.size);
      }
      c.restore();
    }
    // floating text
    floaters.forEach((f, i) => {
      const u = f.t / f.max, y = H * 0.36 - u * cs * 2 + i * cs * 1.5;
      c.save(); c.globalAlpha = u < 0.15 ? u / 0.15 : Math.max(0, 1 - (u - 0.6) / 0.4);
      const sc = (1 + (u < 0.15 ? (0.15 - u) * 3 : 0)) * f.size;
      c.font = `900 ${Math.round(cs * 0.8 * sc)}px Impact, "Arial Black", sans-serif`; c.textAlign = 'center';
      c.lineWidth = Math.max(3, cs * 0.14); c.strokeStyle = '#000'; c.strokeText(f.text, W / 2, y);
      c.fillStyle = f.color; c.fillText(f.text, W / 2, y); c.restore();
    });
    c.restore();
    // danger vignette when stack is high
    if (board && state === 'playing') {
      let top = ROWS; for (let r = 0; r < ROWS && top === ROWS; r++) if (board[r].some(Boolean)) top = r;
      const dangerRows = Math.max(0, (HIDDEN + 6) - top);
      if (dangerRows > 0) {
        const a = Math.min(0.35, dangerRows * 0.06) * (0.6 + 0.4 * Math.sin(now / 180));
        const g = c.createLinearGradient(0, 0, 0, H * 0.4); g.addColorStop(0, `rgba(255,40,20,${a})`); g.addColorStop(1, 'rgba(255,40,20,0)');
        c.fillStyle = g; c.fillRect(0, 0, W, H * 0.4);
      }
    }
  }

  /* ---------- Background scene (night jungle) ---------- */
  let bgStatic = null, fireflies = [], bgDpr = 1;
  function frond(c, x, y, ang, len, rnd) {
    const cx = x + Math.cos(ang) * len * 0.55, cy = y + Math.sin(ang) * len * 0.55 - len * 0.35;
    const ex = x + Math.cos(ang) * len, ey = y + Math.sin(ang) * len + len * 0.25;
    c.strokeStyle = '#020a06'; c.lineWidth = Math.max(2, len * 0.025);
    c.beginPath(); c.moveTo(x, y); c.quadraticCurveTo(cx, cy, ex, ey); c.stroke();
    c.lineWidth = Math.max(1.5, len * 0.014);
    for (let t = 0.12; t < 1; t += 0.035) {
      const u = 1 - t, px = u * u * x + 2 * u * t * cx + t * t * ex, py = u * u * y + 2 * u * t * cy + t * t * ey;
      const tx = 2 * u * (cx - x) + 2 * t * (ex - cx), ty = 2 * u * (cy - y) + 2 * t * (ey - cy), tl = Math.hypot(tx, ty) || 1;
      const nx = -ty / tl, ny = tx / tl, l = len * 0.2 * (1 - t * 0.7) * (0.8 + rnd() * 0.4);
      c.beginPath(); c.moveTo(px, py); c.lineTo(px + nx * l + tx / tl * l * 0.5, py + ny * l + ty / tl * l * 0.5 + l * 0.35); c.stroke();
      c.beginPath(); c.moveTo(px, py); c.lineTo(px - nx * l + tx / tl * l * 0.5, py - ny * l + ty / tl * l * 0.5 + l * 0.35); c.stroke();
    }
  }
  function brachio(c, x, y, s) {
    c.save(); c.translate(x, y); c.scale(s, s); c.fillStyle = '#041009'; c.strokeStyle = '#041009'; c.lineCap = 'round';
    c.beginPath(); c.ellipse(0, 0, 70, 34, 0, 0, Math.PI * 2); c.fill();
    c.lineWidth = 17; c.beginPath(); c.moveTo(50, -14); c.bezierCurveTo(100, -40, 96, -110, 118, -150); c.stroke();
    c.beginPath(); c.ellipse(126, -156, 15, 8, -0.3, 0, Math.PI * 2); c.fill();
    c.lineWidth = 22; c.beginPath(); c.moveTo(-55, 8); c.bezierCurveTo(-110, 20, -140, 0, -175, 34); c.stroke();
    c.lineWidth = 15; for (const lx of [-42, -14, 26, 52]) { c.beginPath(); c.moveTo(lx, 20); c.lineTo(lx + 2, 78); c.stroke(); }
    c.restore();
  }
  function drawBgStatic() {
    const w = innerWidth, h = innerHeight; bgDpr = Math.min(window.devicePixelRatio || 1, matchMedia('(pointer: coarse)').matches ? 1.5 : 2);
    if (w < 1 || h < 1) { bgStatic = null; return; }
    bgCv.width = Math.round(w * bgDpr); bgCv.height = Math.round(h * bgDpr);
    const off = document.createElement('canvas'); off.width = bgCv.width; off.height = bgCv.height;
    const c = off.getContext('2d'); c.scale(bgDpr, bgDpr);
    const rnd = mulberry(1993);
    const sky = c.createLinearGradient(0, 0, 0, h);
    sky.addColorStop(0, '#020a0a'); sky.addColorStop(0.55, '#0a2418'); sky.addColorStop(1, '#17361d');
    c.fillStyle = sky; c.fillRect(0, 0, w, h);
    const glow = c.createRadialGradient(w * 0.5, h * 1.02, 0, w * 0.5, h * 1.02, h * 0.75);
    glow.addColorStop(0, 'rgba(255,150,40,.22)'); glow.addColorStop(1, 'rgba(255,150,40,0)'); c.fillStyle = glow; c.fillRect(0, 0, w, h);
    for (let i = 0; i < 110; i++) { c.fillStyle = `rgba(255,250,225,${0.15 + rnd() * 0.5})`; c.fillRect(rnd() * w, rnd() * h * 0.5, 1.3, 1.3); }
    const mx = w * 0.8, my = h * 0.16, mr = Math.min(w, h) * 0.055;
    const mg = c.createRadialGradient(mx, my, mr * 0.5, mx, my, mr * 5); mg.addColorStop(0, 'rgba(255,240,200,.28)'); mg.addColorStop(1, 'rgba(255,240,200,0)');
    c.fillStyle = mg; c.fillRect(mx - mr * 5, my - mr * 5, mr * 10, mr * 10);
    c.fillStyle = '#fff1cf'; disc(c, mx, my, mr); c.fill();
    c.fillStyle = 'rgba(200,170,120,.35)'; disc(c, mx - mr * 0.3, my - mr * 0.2, mr * 0.22); c.fill(); disc(c, mx + mr * 0.3, my + mr * 0.3, mr * 0.15); c.fill();
    const ridge = (base, amp, color, seed) => {
      const r2 = mulberry(seed); c.fillStyle = color; c.beginPath(); c.moveTo(0, h);
      for (let x = 0; x <= w + 40; x += 40) c.lineTo(x, base + Math.sin(x * 0.004 + seed) * amp + (r2() - 0.5) * amp * 0.7);
      c.lineTo(w, h); c.closePath(); c.fill();
    };
    ridge(h * 0.62, h * 0.07, '#0b2217', 3); brachio(c, w * 0.18, h * 0.6, Math.max(0.5, h / 1100));
    ridge(h * 0.74, h * 0.05, '#071810', 7); ridge(h * 0.86, h * 0.03, '#040f09', 11);
    const palm = (x, y, len, flip) => {
      c.strokeStyle = '#020a06'; c.lineWidth = len * 0.05; c.beginPath(); c.moveTo(x, h + 10); c.quadraticCurveTo(x + flip * len * 0.12, (h + y) / 2, x, y); c.stroke();
      for (let i = 0; i < 9; i++) frond(c, x, y, -Math.PI + (i / 8) * Math.PI + (rnd() - 0.5) * 0.3, len * (0.75 + rnd() * 0.35), rnd);
    };
    palm(w * 0.04, h * 0.45, h * 0.3, 1); palm(w * 0.11, h * 0.62, h * 0.22, -1); palm(w * 0.96, h * 0.4, h * 0.32, -1); palm(w * 0.89, h * 0.6, h * 0.23, 1);
    for (let i = 0; i < 7; i++) frond(c, i % 2 ? w * 0.02 : w * 0.98, h * 0.98, i % 2 ? -0.5 - i * 0.1 : -Math.PI + 0.5 + i * 0.1, h * 0.2, rnd);
    bgStatic = off;
    fireflies = Array.from({ length: 34 }, () => ({ x: rnd() * w, y: h * (0.35 + rnd() * 0.6), ph: rnd() * 6, sp: 0.2 + rnd() * 0.5, r: 0.8 + rnd() * 1.4 }));
  }
  function drawBgFrame(ts) {
    const c = bgCv.getContext('2d'); if (!bgStatic || !bgStatic.width) return;
    c.setTransform(1, 0, 0, 1, 0, 0); c.drawImage(bgStatic, 0, 0);
    c.setTransform(bgDpr, 0, 0, bgDpr, 0, 0);
    const t = ts / 1000;
    for (const f of fireflies) {
      const x = f.x + Math.sin(t * f.sp + f.ph) * 26, y = f.y + Math.cos(t * f.sp * 0.8 + f.ph) * 18, a = 0.35 + 0.65 * Math.max(0, Math.sin(t * 1.4 * f.sp + f.ph * 3));
      const g = c.createRadialGradient(x, y, 0, x, y, f.r * 7); g.addColorStop(0, `rgba(255,220,110,${a})`); g.addColorStop(1, 'rgba(255,200,80,0)');
      c.fillStyle = g; c.fillRect(x - f.r * 7, y - f.r * 7, f.r * 14, f.r * 14);
    }
    // meteor glow also lights the whole scene
    if (clearing) { c.fillStyle = `rgba(255,120,30,${0.07 + 0.05 * Math.sin(t * 30)})`; c.fillRect(0, 0, innerWidth, innerHeight); }
  }


  function setGfx(v, announce) {
    gfx = v === 'classic' ? 'classic' : 'realistic';
    try { localStorage.setItem('dinotetris.gfx', gfx); } catch (e) { /* ignore */ }
    if (gfxBtn) gfxBtn.title = 'Graphics: ' + (gfx === 'classic' ? 'Classic' : 'Realistic') + ' (G)';
    if (board) drawPreviews();
    if (announce) floatText(gfx === 'classic' ? 'GRAPHICS: CLASSIC' : 'GRAPHICS: REALISTIC', '#9ff0b0', 0.8);
  }
  const toggleGfx = () => setGfx(gfx === 'classic' ? 'realistic' : 'classic', true);

  /* ---------- Input ---------- */
  function pressH(dir) {
    if (dir < 0) heldL = true; else heldR = true;
    hDir = dir; dasT = 0; arrT = 0;
    if (state === 'playing' && cur && tryMove(dir, 0)) sfx.move();
  }
  function releaseH(dir) {
    if (dir < 0) heldL = false; else heldR = false;
    if (hDir === dir) { hDir = (dir < 0 ? heldR : heldL) ? -dir : 0; dasT = 0; arrT = 0; }
  }
  function startOrResume() { audio(); if (state === 'paused') togglePause(); else resetGame(); }
  function setMuted(v) {
    muted = v;
    if (actx && musicBus) musicBus.gain.setTargetAtTime(muted || !mus.on ? 0 : MUSIC_VOL, actx.currentTime, 0.05);
  }

  const KEYMAP = {
    ArrowLeft: 'left', ArrowRight: 'right', ArrowDown: 'down', ArrowUp: 'rot', KeyX: 'rot', KeyZ: 'rotccw', ControlLeft: 'rotccw',
    Space: 'drop', KeyG: 'gfx', KeyC: 'hold', ShiftLeft: 'hold', ShiftRight: 'hold', KeyP: 'pause', Escape: 'pause', KeyR: 'restart', KeyM: 'mute', Enter: 'enter',
  };
  function actDown(a) {
    if (a === 'gfx') return toggleGfx();
    if (a === 'mute') { setMuted(!muted); if (!muted) tone(440, 0.08, 'triangle', 0.05); return; }
    if (a === 'restart') { audio(); return resetGame(); }
    if (a === 'enter') { if (state !== 'playing') startOrResume(); return; }
    if (a === 'pause') return (state === 'playing' || state === 'paused') ? togglePause() : undefined;
    if (state === 'menu' || state === 'over') { if (a === 'drop') startOrResume(); return; }
    if (state !== 'playing') return;
    switch (a) {
      case 'left': pressH(-1); break;
      case 'right': pressH(1); break;
      case 'down': heldDown = true; break;
      case 'rot': rotate(1); break;
      case 'rotccw': rotate(-1); break;
      case 'drop': if (cur) hardDrop(); break;
      case 'hold': hold(); break;
      default: break;
    }
  }
  function actUp(a) {
    if (a === 'left') releaseH(-1); else if (a === 'right') releaseH(1); else if (a === 'down') heldDown = false;
  }
  addEventListener('keydown', (e) => {
    const a = KEYMAP[e.code]; if (!a) return;
    if (e.ctrlKey && e.code !== 'ControlLeft') return;
    e.preventDefault(); if (e.repeat) return; actDown(a);
  });
  addEventListener('keyup', (e) => { const a = KEYMAP[e.code]; if (a) { e.preventDefault(); actUp(a); } });
  addEventListener('blur', () => { heldL = heldR = heldDown = false; hDir = 0; if (state === 'playing') togglePause(); });
  document.addEventListener('visibilitychange', () => { if (document.hidden && state === 'playing') togglePause(); });
  ovBtn.addEventListener('click', startOrResume);
  if (gfxBtn) gfxBtn.addEventListener('click', () => { toggleGfx(); gfxBtn.blur(); });

  document.querySelectorAll('.touch button').forEach((b) => {
    const a = b.dataset.act, holdable = a === 'left' || a === 'right' || a === 'down';
    b.addEventListener('pointerdown', (e) => { e.preventDefault(); b.setPointerCapture(e.pointerId); audio(); actDown(a); });
    if (holdable) { const up = () => actUp(a); b.addEventListener('pointerup', up); b.addEventListener('pointercancel', up); b.addEventListener('lostpointercapture', up); }
  });
  boardCv.addEventListener('pointerdown', (e) => { if (e.pointerType === 'touch' && state === 'playing') rotate(1); });

  /* ---------- Main loop ---------- */
  let last = 0;
  function frame(ts) {
    const dt = Math.min(0.05, (ts - last) / 1000 || 0); last = ts;
    update(dt); render(); drawBgFrame(ts);
    requestAnimationFrame(frame);
  }

  let layoutTimer = null;
  const relayout = () => { clearTimeout(layoutTimer); layoutTimer = setTimeout(layout, 80); };
  addEventListener('resize', relayout); addEventListener('orientationchange', relayout);
  if (window.visualViewport) window.visualViewport.addEventListener('resize', relayout);
  board = newBoard(); queue = []; score = 0; level = 1; lines = 0; hud();
  let startGfx = 'realistic';
  try { startGfx = new URLSearchParams(location.search).get('gfx') || localStorage.getItem('dinotetris.gfx') || 'realistic'; } catch (e) { /* ignore */ }
  setGfx(startGfx, false);
  buildSprites();
  layout();
  showOverlay('DINO TETRIS', 'Seven dinosaurs fall from the sky.\nClear rows — meteors will wipe them out!', 'Start game');
  requestAnimationFrame(frame);
  const boot = document.getElementById('boot'); if (boot) boot.remove();
})();
