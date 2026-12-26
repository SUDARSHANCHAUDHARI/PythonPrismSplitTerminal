#!/usr/bin/env node
// Twin check: runs the three.js page's own code (cut out of ThreeJSPrismSplit/index.html by name and by its marker
// comments, the way that repo's checks/optics-check.mjs and aim-check.mjs do) and prismsplit.py --dump side by side,
// and compares them number by number.
//   1. The constants: WAVES, WAVE_RGB and rgbSum, built by the page's own lines.
//   2. The seeded input script: both sides write it with mulberry32(SEED) (installed as the page's Math.random too).
//   3. Every frame of that script on the page's own resize(), pointer handlers (aim:start .. aim:end, pointerdown,
//      endDrag), Spread input, putSeg(), putGlow(), lightUp() and animation-loop body, on real three.js r170 (the
//      page repo's checks/vendor): loop state, camera position and quaternion, sizes, the bench and wash set-up, the
//      prism pose, every beam and glow instance (matrix elements and colour, as handed to setMatrixAt/setColorAt)
//      and the readout text.
// Usage: node checks/js-twin.mjs [FRAMES] [--control]
// Exit 0 match, 1 differ, 2 cannot run. --control starts the page's Spread at 4 + 1e-6, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, resolve } from 'node:path';
import { fileURLToPath } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });   // a crash is 'cannot run' (2), not 'differs' (1)

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const FRAMES = Number(process.argv.slice(2).find((a) => !a.startsWith('--')) || 900);
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const twin = resolve(repo, '../../ThreeJS/ThreeJSPrismSplit');
const page = resolve(twin, 'index.html');
const vendor = resolve(twin, 'checks/vendor/three.module.js');

function fail2(msg) {
  console.error(msg);
  process.exit(2);
}
if (!existsSync(page)) fail2(`Twin page not found: ${page}\nCheck out ThreeJSPrismSplit at ../../ThreeJS/ThreeJSPrismSplit, relative to this repository.`);
if (!existsSync(vendor)) fail2(`three.js r170 not found: ${vendor}\nFetch it as ThreeJSPrismSplit/AGENTS.md says (checks/vendor/ is gitignored there).`);
const THREE = await import(vendor);
const html = readFileSync(page, 'utf8');

// Cut a whole function out of the page by name, matching braces.
function grab(name) {
  const i = html.indexOf(`function ${name}(`);
  if (i < 0) fail2(`function ${name}() is not in the page`);
  let depth = 0, j = html.indexOf('{', i);
  for (; j < html.length; j++) { if (html[j] === '{') depth++; else if (html[j] === '}' && --depth === 0) break; }
  return html.slice(i, j + 1);
}
// Cut one whole line that starts with `start` (after indentation); it must be there exactly once.
function line(start) {
  const lines = html.split('\n').filter((l) => l.trimStart().startsWith(start));
  if (lines.length !== 1) fail2(`expected one line starting "${start}" in the page, found ${lines.length}`);
  return lines[0].trim();
}
// Cut the text from the line holding `from` up to (not including) the line holding `to`.
function between(from, to) {
  const i = html.indexOf(from);
  if (i < 0) fail2(`"${from}" is not in the page`);
  const j = html.indexOf(to, i + from.length);
  if (j < 0) fail2(`"${to}" is not in the page after "${from}"`);
  return html.slice(html.lastIndexOf('\n', i) + 1, html.lastIndexOf('\n', j) + 1);
}
// The animation loop's body: renderer.setAnimationLoop(() => { ... });
function loopBody() {
  const head = 'renderer.setAnimationLoop(() => {';
  const i = html.indexOf(head);
  if (i < 0) fail2('renderer.setAnimationLoop(() => { is not in the page');
  let depth = 0, j = i + head.length - 1;
  for (; j < html.length; j++) { if (html[j] === '{') depth++; else if (html[j] === '}' && --depth === 0) break; }
  return html.slice(i + head.length, j);
}

function mulberry32(a) {
  return function () {
    a |= 0; a = a + 0x6D2B79F5 | 0;
    let t = Math.imul(a ^ a >>> 15, 1 | a);
    t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
    return ((t ^ t >>> 14) >>> 0) / 4294967296;
  };
}

const SEED = 20261220;                       // prismsplit.py SEED
const SCRIPT_W = 1280, SCRIPT_H = 720;       // prismsplit.py SCRIPT_W, SCRIPT_H
const QUIET = [300, 640];                    // prismsplit.py QUIET
const CLOCK0 = 1000;                         // prismsplit.py CLOCK0

// The scripted session: the same rng calls in the same order as prismsplit.py make_script().
function makeScript(seed, frames) {
  const rnd = mulberry32(seed);
  const out = [];
  for (let n = 1; n <= frames; n++) {
    let delta = 1 / 60 + rnd() * (1 / 60);
    if (n % 97 === 0) delta = 0.09;
    const evs = [];
    if (!(QUIET[0] <= n && n < QUIET[1])) {
      const r = rnd();
      if (r < 0.3) {
        const x = Math.floor(rnd() * SCRIPT_W);
        const y = Math.floor(rnd() * SCRIPT_H);
        evs.push(['move', x, y, rnd() < 0.8 ? 'mouse' : 'touch']);
      } else if (r < 0.36) evs.push(['down', Math.floor(rnd() * SCRIPT_W)]);
      else if (r < 0.42) evs.push(['up']);
      else if (r < 0.46) evs.push(['spread', 1 + Math.floor(rnd() * 19) * 0.5]);
      else if (r < 0.47) {
        const w = 400 + Math.floor(rnd() * 1600);
        const h = 300 + Math.floor(rnd() * 900);
        evs.push(['resize', w, h]);
      } else if (r < 0.48) evs.push(['still', rnd() < 0.5]);
    }
    out.push([delta, evs]);
  }
  return out;
}

// The page's module, built from its own lines and functions. Everything outside the page is a stub: no DOM, no WebGL.
function buildPage() {
  const optics = between('/* optics:start', '/* optics:end */');
  const handlers = between('/* aim:start', 'const spreadInput = ');
  const body = `
    ${optics}
    ${line('const reduceMotion = ')}
    ${line('const CAM_Z = ')}
    ${line('const cam = new THREE.PerspectiveCamera(')}
    ${line('cam.position.set(0, 0, CAM_Z);')}
    ${line('const BENCH_TILE = ')}
    ${line('const RAYS = ')}
    ${line('const MAX_SEGS = ')}
    ${line('const beams = new THREE.InstancedMesh(')}
    ${line('beams.instanceMatrix.setUsage(')}
    ${line('beams.instanceColor = ')}
    ${line('const wash = new THREE.InstancedMesh(')}
    ${line('wash.instanceMatrix = ')}
    ${line('wash.instanceColor = ')}
    ${line('const glows = new THREE.InstancedMesh(')}
    ${line('glows.instanceMatrix.setUsage(')}
    ${line('glows.instanceColor = ')}
    ${line('const WAVES = ')}
    ${line('const WAVE_RGB = ')}
    ${line('const rgbSum = ')}
    ${line('let view = ')}
    ${line('let side = 1, beamW = ')}
    ${line('const box = ')}
    ${grab('resize')}
    resize();
    ${line('let aimY = 0, aimTarget = 0;')}
    ${line('let angle = 0, angleTarget = 0;')}
    ${line('let dragging = false, lastX = 0, lastTouch = ')}
    ${handlers}
    ${line('const spreadInput = ')}
    ${line('const spreadOut = ')}
    ${line('let spread = ')}
    ${line("spreadInput.addEventListener('input'")}
    ${line('const readout = ')}
    ${line('const m4 = new THREE.Matrix4()')}
    ${line('const pos = new THREE.Vector3()')}
    ${line('let segCount = 0, glowCount = 0;')}
    ${grab('putSeg')}
    ${grab('putGlow')}
    ${grab('lightUp')}
    ${line('let t = 0;')}
    // Record what lightUp hands to the GPU, in doubles, before the Float32Array rounds it.
    const rec = { segs: [], glows: [] };
    for (const [mesh, list] of [[beams, rec.segs], [glows, rec.glows]]) {
      const setM = mesh.setMatrixAt.bind(mesh), setC = mesh.setColorAt.bind(mesh);
      mesh.setMatrixAt = (i, m) => { list[i] = m.elements.slice(); setM(i, m); };
      mesh.setColorAt = (i, c) => { list[i].push(c.r, c.g, c.b); setC(i, c); };
    }
    const frame = () => {${loopBody()}};
    return {
      frame, resize, window, reduceMotion, listeners, spreadInput, rec, cam, beams, glows, wash, bench, prism, concreteMaps,
      readout, built, WAVES, WAVE_RGB, rgbSum,
      get t() { return t; }, get angle() { return angle; }, get angleTarget() { return angleTarget; },
      get aimY() { return aimY; }, get aimTarget() { return aimTarget; }, get dragging() { return dragging; },
      get lastX() { return lastX; }, get lastTouch() { return lastTouch; }, get spread() { return spread; },
      get segCount() { return segCount; }, get glowCount() { return glowCount; }, get view() { return view; },
      get side() { return side; }, get beamW() { return beamW; }, box, beamMat,
    };`;
  const M = Object.create(Math);
  M.random = mulberry32(SEED);                 // the page draws no random numbers; seeded anyway, as the brief asks
  const listeners = {};
  const spreadInput = { value: CONTROL ? String(4 + 1e-6) : '4', addEventListener(type, fn) { spreadInput.on = fn; } };
  const elements = {
    spread: spreadInput, 'spread-v': { textContent: '' }, readout: { textContent: '' },
  };
  const clockState = { dt: 0, now: CLOCK0 };
  const built = [];
  const env = {
    THREE, Math: M,
    window: { innerWidth: SCRIPT_W, innerHeight: SCRIPT_H, matchMedia: () => ({ matches: false }) },
    document: { getElementById: (id) => elements[id] },
    canvas: {
      addEventListener(type, fn) { listeners[type] = fn; },
      setPointerCapture() {}, classList: { add() {}, remove() {} },
    },
    listeners, built,
    renderer: { setSize() {} },
    composer: { setSize() {}, render() {} },
    performance: { now: () => clockState.now },
    clock: { getDelta: () => clockState.dt },
    beamMat: Object.assign(new THREE.MeshBasicMaterial(), { uniforms: { uTime: { value: 0 } } }),
    washMat: new THREE.MeshBasicMaterial(),
    glowMat: new THREE.MeshBasicMaterial(),
    bench: new THREE.Mesh(new THREE.PlaneGeometry(1, 1), new THREE.MeshBasicMaterial()),
    concreteMaps: [new THREE.Texture(), new THREE.Texture(), new THREE.Texture()],
    prism: new THREE.Group(),
    buildPrism: (s) => { built.push(s); },     // the solid itself (ExtrudeGeometry, EdgesGeometry) is drawn by the renderer
  };
  const names = Object.keys(env);
  const pg = new Function(...names, body)(...names.map((n) => env[n]));
  pg.clockState = clockState;
  pg.readoutEl = elements.readout;
  return pg;
}

function header(pg) {
  return { waves: pg.WAVES, waveRGB: pg.WAVE_RGB, rgbSum: pg.rgbSum };
}

function run(script) {
  const pg = buildPage();
  const out = [];
  script.forEach(([delta, evs], k) => {
    pg.clockState.now += delta * 1000;
    for (const ev of evs) {
      const [kind, a, b, c] = ev;
      if (kind === 'move') pg.listeners.pointermove({ clientX: a, clientY: b, pointerType: c });
      else if (kind === 'down') pg.listeners.pointerdown({ clientX: a, pointerId: 1, pointerType: 'mouse' });
      else if (kind === 'up') pg.listeners.pointerup({ pointerId: 1 });
      else if (kind === 'spread') { pg.spreadInput.value = String(a); pg.spreadInput.on(); }
      else if (kind === 'resize') { pg.window.innerWidth = a; pg.window.innerHeight = b; pg.resize(); }
      else if (kind === 'still') pg.reduceMotion.matches = a;
    }
    pg.clockState.dt = delta;
    pg.frame();
    if (pg.beams.count !== pg.segCount || pg.glows.count !== pg.glowCount) fail2('beams.count or glows.count is not what lightUp drew');
    const q = pg.cam.quaternion;
    const tex = pg.concreteMaps[0];
    out.push({
      n: k + 1, t: pg.t, uTime: pg.beamMat.uniforms.uTime.value, angle: pg.angle, angleTarget: pg.angleTarget,
      aimY: pg.aimY, aimTarget: pg.aimTarget, dragging: pg.dragging, lastX: pg.lastX, lastTouch: pg.lastTouch,
      spread: pg.spread, cam: [pg.cam.position.x, pg.cam.position.y, pg.cam.position.z], quat: [q.x, q.y, q.z, q.w],
      view: [pg.view.w, pg.view.h], side: pg.side, beamW: pg.beamW, box: [pg.box.x0, pg.box.x1, pg.box.y0, pg.box.y1],
      bench: [pg.bench.position.z, pg.bench.scale.x, pg.bench.scale.y, pg.bench.scale.z],
      rep: [tex.repeat.x, tex.repeat.y, tex.offset.x, tex.offset.y], washZ: pg.wash.position.z,
      prismSide: pg.built[pg.built.length - 1],
      prism: [pg.prism.position.x, pg.prism.position.y, pg.prism.position.z, pg.prism.rotation.z],
      segs: pg.rec.segs.slice(0, pg.segCount), glows: pg.rec.glows.slice(0, pg.glowCount),
      readout: pg.readoutEl.textContent,
    });
  });
  return { pg, out };
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', resolve(repo, 'prismsplit.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 30 });
  } catch (err) {
    fail2(`prismsplit.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((l) => JSON.parse(l));
}

function compare(name, js, py) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path) => {
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      if (rel > s.maxRel) s.maxRel = rel;
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`);
    } else {
      s.values++;
      if (x !== y && !s.bad++) s.first = `${path}: js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
    }
  };
  if (js.length !== py.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${py.length}`;
  } else {
    js.forEach((row, i) => walk(row, py[i], `line ${i + 1}`));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
if (CONTROL) console.log("control run: the page's Spread starts at 4 + 1e-6, the comparison must fail");
const py = python(['--dump', String(FRAMES), '--seed', String(SEED)]);
const script = makeScript(SEED, FRAMES);
const { pg, out } = run(script);
const ok1 = compare('constants: WAVES, WAVE_RGB, rgbSum', [header(pg)], [py[0]]);
const ok2 = compare(`seeded input script (mulberry32(${SEED}), ${FRAMES} frames)`, [{ script }], [py[1]]);
const frames = py.slice(2);
const segs = frames.reduce((n, f) => n + f.segs.length, 0), glows = frames.reduce((n, f) => n + f.glows.length, 0);
const ok3 = compare(`${FRAMES} frames of resize, pointer, Spread, putSeg, putGlow, lightUp, loop (${segs} beams, ${glows} glows)`, out, frames);
process.exit(ok1 && ok2 && ok3 ? 0 : 1);
