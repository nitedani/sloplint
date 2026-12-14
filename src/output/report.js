'use strict';

function byId(id) {
  const node = document.getElementById(id);
  if (!node) throw new Error('Missing report element ' + id);
  return node;
}
const compactOps = {
  snapshotBody() {
    const parts = [];
    for (const child of document.body.children) {
      if (child.tagName !== 'SCRIPT') parts.push(child.outerHTML);
    }
    return parts.join('\n');
  },
  modScript: document.querySelector('script[type="module"]'),
  bytesToBase64(bytes) {
    const chunks = [];
    for (let i = 0; i < bytes.length; i += 0x8000) {
      chunks.push(String.fromCharCode(...bytes.subarray(i, i + 0x8000)));
    }
    return btoa(chunks.join(''));
  },
  base64ToBytes(b64) {
    const bin = atob(b64.trim());
    const bytes = new Uint8Array(bin.length);
    for (let i = 0; i < bin.length; i++) bytes[i] = bin.charCodeAt(i);
    return bytes;
  },
  async gzipBase64(text) {
    if (typeof CompressionStream !== 'function') {
      throw new Error('CompressionStream is unavailable in this browser');
    }
    const stream = new Blob([text]).stream().pipeThrough(new CompressionStream('gzip'));
    return compactOps.bytesToBase64(new Uint8Array(await new Response(stream).arrayBuffer()));
  },
  async gunzipBase64(b64) {
    if (typeof DecompressionStream !== 'function') {
      throw new Error('DecompressionStream("gzip") is unavailable in this browser');
    }
    const bytes = compactOps.base64ToBytes(b64);
    const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
    return new Response(stream).text();
  },
  showBootError(message) {
    const main = document.getElementById('results') ?? document.body;
    const banner = document.createElement('div');
    banner.className = 'boot-error';
    banner.setAttribute('role', 'alert');
    const heading = document.createElement('h2');
    heading.textContent = 'Could not decode compact report';
    const detail = document.createElement('p');
    detail.textContent = message + ' Open the full HTML report or use a modern browser with DecompressionStream support.';
    banner.append(heading, detail);
    main.prepend(banner);
  },
  async readScriptJson(id) {
    const plain = document.getElementById(id);
    if (plain) return JSON.parse(plain.textContent);
    const gz = document.getElementById(id + '-gz');
    if (gz) return JSON.parse(await compactOps.gunzipBase64(gz.textContent));
    throw new Error('Missing report element ' + id);
  },
  async loadPayloads() {
    try {
      const [loadedData, loadedView] = await Promise.all([
        compactOps.readScriptJson('slopzero-data'),
        compactOps.readScriptJson('slopzero-view'),
      ]);
      return {data: loadedData, view: loadedView};
    } catch (error) {
      const msg = error instanceof Error ? error.message : String(error);
      compactOps.showBootError(msg);
      throw error;
    }
  },
  async encodedBlock(id) {
    const gz = document.getElementById(id + '-gz');
    if (gz) return gz.textContent.trim();
    return compactOps.gzipBase64(byId(id).textContent);
  },
  async buildHtml() {
    const [dataGz, viewGz] = await Promise.all([
      compactOps.encodedBlock('slopzero-data'),
      compactOps.encodedBlock('slopzero-view'),
    ]);
    const openGz = '<' + 'script type="application/gzip+base64" id="';
    const closeScript = '<' + '/script>';
    const closeDoc = '<' + '/body>\n<' + '/html>';
    const scriptTag = compactOps.modScript ? compactOps.modScript.outerHTML : '';
    return [
      '<!doctype html>',
      '<html lang="en">',
      document.head.outerHTML,
      '<body>',
      initialBody,
      openGz + 'slopzero-data-gz">' + dataGz + closeScript,
      openGz + 'slopzero-view-gz">' + viewGz + closeScript,
      scriptTag,
      closeDoc,
    ].join('\n');
  },
  mountTheme(panel) {
    const modes = [['system', 'System'], ['light', 'Light'], ['dark', 'Dark']];
    const row = el('div', 'theme-row');
    row.setAttribute('role', 'group');
    row.setAttribute(ariaLabel, 'Appearance');
    let current = 'system';
    const btns = modes.map(([mode, text]) => {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'theme-opt';
      btn.textContent = text;
      btn.dataset.themeMode = mode;
      btn.onclick = () => {
        current = mode;
        document.documentElement.style.colorScheme = mode === 'system' ? '' : mode;
        for (const [m, b] of btns) pressed(b, m === current);
      };
      pressed(btn, mode === current);
      row.append(btn);
      return [mode, btn];
    });
    panel.append(el('div', 'summary-theme', el('span', 'summary-label', 'Theme'), row));
  },
  mountCheckedStatus() {
    if (embedded || isStudyReport) return;
    const budget = plan.budget;
    const found = budget?.fixes?.found ?? 0;
    if (!budget || budget.complete || found <= 0) return;
    const checked = (budget.fixes.checked ?? 0) + (budget.fixes.rejected ?? 0);
    const pill = el('span', 'checked-status', checked.toLocaleString() + ' / ' + found.toLocaleString() + ' checked');
    named(pill, 'Fix candidates checked');
    byId('utilities').prepend(pill);
  },
  pushUnique(map, k, id) {
    const list = map.get(k);
    if (list) { if (!list.includes(id)) list.push(id); }
    else map.set(k, [id]);
  },
  indexMoveLinks(move, byKey, byIdx) {
    const m = moves[move];
    if (!m) return;
    for (const idx of m.clearsIndices ?? []) compactOps.pushUnique(byIdx, idx, move);
    for (const key of new Set([...(m.aims ?? []), ...(m.clears ?? [])])) compactOps.pushUnique(byKey, key, move);
  },
  mountButton() {
    compactOps.mountCheckedStatus();
    if (embedded) return;
    const panel = byId('summary').querySelector('.panel');
    if (!panel) return;
    const actions = el('div', 'summary-actions');
    if (typeof CompressionStream === 'function') {
      const btn = document.createElement('button');
      const label = el('span', 'btn-label', 'Download compact HTML');
      btn.type = 'button';
      btn.className = 'menu-action';
      btn.dataset.action = 'download-compact-html';
      btn.append(icon('download'), label);
      btn.onclick = async () => {
        btn.disabled = true;
        label.textContent = 'Compressing…';
        try {
          const html = await compactOps.buildHtml();
          const save = document.createElement('a');
          save.download = 'slopzero-report-compact.html';
          save.href = URL.createObjectURL(new Blob([html], {type: 'text/html;charset=utf-8'}));
          save.click();
          setTimeout(() => URL.revokeObjectURL(save.href), 1000);
          feedback.textContent = 'Downloaded compact HTML';
        } catch (error) {
          console.error(error);
          feedback.textContent = error instanceof Error ? error.message : String(error);
        } finally {
          label.textContent = 'Download compact HTML';
          btn.disabled = false;
        }
      };
      named(btn, 'Download compact HTML');
      actions.append(btn);
    }
    compactOps.mountTheme(actions);
    panel.append(actions);
  },
};
const initialBody = compactOps.snapshotBody();
const feedback = byId('feedback');
const {data, view} = await compactOps.loadPayloads();
const isStudyReport = Boolean(data && typeof data.study === 'string');
const findings = data.findings ?? [];
const moves = data.moves ?? [];
const plan = data.plan ?? {
  patches: [],
  dag: {nodes: []},
  constraints: [],
  endstate: {included: [], patchId: null},
  groups: [],
  advice: [],
};
const paths = view?.paths ?? {};
function planIndex(plan) {
  const patches = new Map(plan.patches.map(p => [p.id,p.files]));
  const nodes = new Map(plan.dag.nodes.map(n => [n.move,n.id]));
  const constraints = new Map(plan.constraints.map(n => [n.node,n]));
  const moveOf = id => plan.dag.nodes[id].move;
  const included = new Set(plan.endstate.included.map(moveOf));
  return {patches,nodes,constraints,moveOf,included};
}
const {patches,nodes,constraints,moveOf,included} = planIndex(plan);
// Sandboxed frames and agent canvases own navigation and size themselves to the report.
const hostStyle = getComputedStyle(document.documentElement);
const embedded = window.self !== window.top || Boolean(hostStyle.getPropertyValue('--foreground') && hostStyle.getPropertyValue('--background'));
document.documentElement.classList.toggle('embedded',embedded);
const pageSize = embedded ? 5 : 10;
const mainSection = 'problems';
const ariaLabel = 'aria-label';
const expanded = 'aria-expanded';

function el(tag, className, ...children) {
  const node = document.createElement(tag);
  if (className) node.className = className;
  node.append(...children);
  return node;
}

function button(label, run) {
  const node = el('button', '', label);
  node.onclick = run;
  return node;
}

function iconButton(glyph,label,action) {
  return named(button(icon(glyph),action),label);
}

function expand(label, content, open) {
  const box = el('details', '', el('summary', '', label));
  function mount() {
    if (box.open && box.childElementCount === 1) box.append(content());
  }
  box.ontoggle = mount;
  box.open = open;
  mount();
  return box;
}

function pressed(node, value) {
  node.setAttribute('aria-pressed', String(value));
}

// Local line icons use the wordmark's SVG namespace. No fonts or external sprites.
const strokes = {
  search: 'M16.5 16.5 21 21M18 10.5a7.5 7.5 0 1 1-15 0a7.5 7.5 0 1 1 15 0',
  problems: 'M12 7V13M12 16V16.2M21 12a9 9 0 1 1-18 0a9 9 0 1 1 18 0',
  plan: 'M5 18V6M19 18V15Q19 11 15 11H9Q5 11 5 7M15 5H21M18 2V8M2 21H8V16H2ZM16 21H22V16H16Z',
  diffs: 'M3 4H21V20H3ZM12 4V20M5.5 12H9.5M14.5 12H18.5M16.5 10V14',
  targets: 'M21 12a9 9 0 1 1-18 0a9 9 0 1 1 18 0M16 12a4 4 0 1 1-8 0a4 4 0 1 1 8 0',
  local: 'M8 6 2 12 8 18M16 6 22 12 16 18',
  clusters: 'M9 3H15V8H9ZM3 16H9V21H3ZM15 16H21V21H15ZM12 8V12M6 16V12H18V16',
  advice: 'M9 21H15M9 17V16C9 14 5 13 5 9A7 7 0 0 1 19 9C19 13 15 14 15 16V17Z',
  audit: 'M3 4H21V20H3ZM8 12L11 15L17 9',
  copy: 'M8 8H20V21H8ZM4 15V3H15',
  clipboard: 'M9 5H5V21H19V5H15M9 3H15V7H9ZM9 12H15M9 16H13',
  link: 'M9 15 15 9M10 7 13 4A5 5 0 0 1 20 11L17 14M14 17 11 20A5 5 0 0 1 4 13L7 10',
  check: 'M4 13 9 18 20 6',
  arrow: 'M4 12H20M14 6L20 12L14 18',
  list: 'M8 6h13M8 12h13M8 18h13M3 6h.25M3 12h.25M3 18h.25',
  left: 'M15 6 9 12 15 18',
  right: 'M9 6 15 12 9 18',
  menu: 'M4 12h1m6.5 0h1m6.5 0h1',
  info: 'M12 11v5m0-9v.25M22 12a10 10 0 1 1-20 0 10 10 0 1 1 20 0',
  filter: 'M3 7h3m4 0h11M3 17h11m4 0h3M10 7a2 2 0 1 1-4 0 2 2 0 1 1 4 0M18 17a2 2 0 1 1-4 0 2 2 0 1 1 4 0',
  unified: 'M4 3h16v18H4zM8 9h8m-8 6h8m-4-3v6',
  context: 'M4 12h16M8 7l4-4 4 4M8 17l4 4 4-4',
  file: 'M14 2H5v20h14V7l-5-5v5h5M9 12h6m-6 4h6',
  download: 'M12 3v12m0 0-4-4m4 4 4-4M4 17v2a2 2 0 0 0 2 2h12a2 2 0 0 0 2-2v-2',
};
function icon(name) {
  const svg = byId('symbol').cloneNode(false);
  svg.removeAttribute('id');
  svg.setAttribute('viewBox','0 0 24 24');
  svg.setAttribute('class','icon');
  const path = document.createElementNS(svg.namespaceURI,'path');
  path.setAttribute('d',strokes[name]);
  svg.append(path);
  return svg;
}

function named(node, name) {
  node.title = name;
  node.setAttribute(ariaLabel, name);
  return node;
}

const svgNS = byId('symbol').namespaceURI;
byId('search').prepend(icon('search'));
byId('options').firstElementChild.append(icon('filter'));
const summarySection = byId('summary');
const summaryTrigger = summarySection.querySelector('summary');
summaryTrigger.append(icon('menu'));
if (!embedded) named(summaryTrigger, 'More options and run details');
byId('utilities').prepend(summarySection);
compactOps.mountButton();

function closeMenu(menu) {
  menu.open = false;
  menu.firstElementChild.focus({preventScroll:true});
}
document.addEventListener('click', event => {
  for (const menu of document.querySelectorAll('.menu[open]')) {
    if (!menu.contains(event.target) || (event.target instanceof Element && event.target.closest('a'))) menu.open = false;
  }
});
document.addEventListener('focusin',event => {
  for (const menu of document.querySelectorAll('.menu[open]')) {
    if (!menu.contains(event.target)) menu.open = false;
  }
});
document.addEventListener('keydown', event => {
  if (event.defaultPrevented || !(event.target instanceof Element) || event.target.closest('dialog')) return;
  const menu = document.querySelector('.menu[open]');
  if (event.key === 'Escape' && menu) {
    event.preventDefault();
    closeMenu(menu);
    return;
  }
  if (event.key === 'Escape' && compactFilters && !aside.hidden && !filters.hidden) {
    event.preventDefault();
    toggleSearch(false);
    searchToggle.focus({preventScroll:true});
    return;
  }
  if (event.key !== '/' || event.target.closest('input,textarea,select,dialog') || menu) return;
  if (compactFilters || !filters.hidden) {
    if (reader.reading >= 0) showIndex();
    event.preventDefault();
    if (compactFilters) toggleSearch(true);
    else q.focus();
  }
});
const identity = byId('identity');
identity.classList.toggle('long', identity.textContent.length > 10);

function shortPath(path) {
  const label = Object.hasOwn(paths,path) ? paths[path] : path;
  return label.length <= 60 ? label : label.slice(0,16)+'…'+label.slice(-36);
}

function pathLabel(path) {
  const short = shortPath(path);
  const label = document.createElement('bdi');
  label.className = 'path';
  label.textContent = short;
  if (short !== path) {
    const toggle = button(short, () => {
      const show = toggle.textContent === short;
      toggle.textContent = show ? path : short;
      toggle.setAttribute(expanded, String(show));
    });
    named(toggle, 'Full path ' + path);
    toggle.setAttribute(expanded, 'false');
    label.replaceChildren(toggle);
  }
  return label;
}

// A generated regular expression over every path can exceed the browser's pattern limit.
const lengths = Array.from(new Set(Object.keys(paths).map(p => p.length))).sort((a,b) => b - a);
function appendPaths(host, word) {
  let start = 0;
  if (word.includes('/')) {
    for (const match of word.matchAll(/(?:^|[\s(\`'",])(?=\S)/g)) {
      const i = match.index + match[0].length;
      if (i < start) continue;
      for (const n of lengths) {
        if (i + n > word.length) continue;
        const path = word.slice(i,i+n);
        if (!Object.hasOwn(paths,path)) continue;
        host.append(word.slice(start,i),pathLabel(path));
        start = i+n;
        break;
      }
    }
  }
  host.append(word.slice(start));
}

function prose(text) {
  const label = el('span');
  for (const [i, word] of text.split('`').entries()) {
    const part = el(i % 2 ? 'code' : 'span');
    appendPaths(part,word);
    label.append(part);
  }
  return label;
}

function unpack() {
  const strings = [];
  function source(value) {
    if (typeof value === 'number') return strings[value];
    strings.push(value);
    return value;
  }
  for (const [i, [line, mark, traceLines, traceMarks]] of (view?.rows ?? []).entries()) {
    const item = findings[i];
    const steps = (item.trace ?? []).concat(item.evidence?.safe?.trace ?? []);
    for (const [j, step] of steps.entries()) {
      step.source = source(traceLines[j]);
      step.mark = traceMarks[j];
    }
    item.source = source(line);
    item.mark = mark;
  }
}
unpack();

function count(n, noun) {
  return n + ' ' + noun + (n === 1 ? '' : 's');
}

function link(id, ...children) {
  const anchor = el('a', '', ...children);
  anchor.href = '#' + id;
  return anchor;
}

const trailingPunct = /[,:;—-]+$/;
const danglingWords = new Set([
  'the', 'a', 'an', 'to', 'of', 'in', 'for', 'with', 'and', 'or', 'but', 'if', 'so', 'that', 'at', 'by', 'on', 'as', 'from',
]);
function clipped(text, limit = 110) {
  if (text.length <= limit) return text;
  const head = text.slice(0, limit);
  const boundary = head.lastIndexOf(' ');
  const cut = boundary > limit * .6 ? head.slice(0, boundary) : head;
  const words = cut.replace(trailingPunct, '').trimEnd().split(' ');
  while (words.length > 2) {
    const tail = words.at(-1);
    if (!tail || !danglingWords.has(tail.toLowerCase())) break;
    words.pop();
  }
  const clean = words.join(' ').replace(trailingPunct, '').trimEnd();
  return (clean.length >= limit * .4 ? clean : cut) + '…';
}

// Keep long type signatures, path inventories and rule explanations available verbatim.
const clauseEnd = /: |; |, so | — /;
function headline(f) {
  const title = f.message;
  if (f.rule === 'module-cycle') return clipped(title.split(': ')[0]);
  if (f.trace?.length && title.includes(': ')) {
    const prefix = title.split(': ')[0];
    if (prefix.length > 24) return clipped(prefix);
  }
  if (title.length <= 120) return title;
  const sentence = title.split('. ')[0];
  if (sentence.length >= 20 && sentence.length <= 130) return sentence;
  const clause = title.split(clauseEnd)[0];
  return clause.length >= 20 && clause.length <= 120 ? clause : clipped(title, 110);
}

function excerpt(item) {
  const indent = Math.min(item.mark[0],item.source.length-item.source.trimStart().length);
  const [start,end] = item.mark.map(i => i-indent);
  const text = item.source.slice(indent);
  if (!text) return el('span');
  const snippet = (a,b) => el('pre','excerpt',el('span','number',item.span.line),
    el('code','',a ? '…' : '',text.slice(a,start), el('mark','',text.slice(start,Math.min(end,b))),
      text.slice(end,b), b < text.length ? '…' : ''));
  if (text.length <= 220) return snippet(0,text.length);
  const a = Math.max(0,start-48);
  return el('div','excerpt-window',snippet(a,a+160),expand('Full line',() => snippet(0,text.length),false));
}

function locationLine(item) {
  const pos = ':' + item.span.line + ':' + item.span.column;
  const row = el('div', 'location', icon('file'),el('span', '', pathLabel(item.path), pos));
  if (item.function && item.function !== 'an anonymous function') row.append(el('code', 'function', item.function));
  row.append(copyButton('Copy location',item.path + pos));
  return row;
}

function sourceBlock(item) {
  return el('div','source',locationLine(item),excerpt(item));
}

function observation(step, name, input, shared) {
  const box = el('div', 'observation');
  if (name) box.append(el('strong', '', name));
  if (input != null) box.append(el('code', 'input', clipped(input)));
  if (!step) {
    box.append(el('p','','No corresponding step'));
    return box;
  }
  if (!shared) box.append(sourceBlock(step));
  // The shared source and two labeled calls already show which input fails.
  // Keep the exact observation and variable values together in Evidence.
  if (step.note !== 'read through here' && !(shared && input && step.changes?.receiver != null)) {
    box.append(el('p', '', prose(clipped(step.note))));
  }
  return box;
}

const traceOps = {
  cleanLabel(text, limit) {
    return clipped(text.replaceAll('`', ''), limit);
  },
  stepSummary(step, index, length, item) {
    const token = step.source ? step.source.slice(...step.mark).trim() : '';
    if (index === 0 && item.traceInput) return traceOps.cleanLabel(item.traceInput, 36);
    if (step.note && step.note !== 'read through here') return traceOps.cleanLabel(step.note, 44);
    if (index === length - 1 && token && step.changes?.receiver != null) {
      return traceOps.cleanLabel(token + ' (' + step.changes.receiver + ')', 44);
    }
    if (token) return traceOps.cleanLabel(token, 40);
    if (step.note) return traceOps.cleanLabel(step.note, 40);
    return 'step ' + (index + 1);
  },
  buildStrip(length, getStep, item, onSelect) {
    const strip = el('div', 'trace-strip');
    strip.setAttribute('role', 'group');
    strip.setAttribute(ariaLabel, 'Causal trace steps');
    const crumbs = [];
    for (let i = 0; i < length; i++) {
      const t = getStep(i);
      if (!t) continue;
      if (crumbs.length) {
        const arrow = el('span', 'trace-arrow', '→');
        arrow.setAttribute('aria-hidden', 'true');
        strip.append(arrow);
      }
      const loc = el('span', 'trace-crumb-loc', el('bdi', '', shortPath(t.path)), ':' + t.span.line);
      const summaryText = traceOps.stepSummary(t, i, length, item);
      const crumb = button(loc, () => onSelect(i));
      crumb.type = 'button';
      crumb.className = 'trace-crumb';
      crumb.dataset.step = String(i);
      crumb.append(el('code', 'trace-crumb-detail', summaryText));
      crumb.title = t.path + ':' + t.span.line + ' — ' + t.note;
      strip.append(crumb);
      crumbs.push({index: i, node: crumb});
    }
    return {strip, crumbs};
  },
  syncStrip(crumbs, activeIndex) {
    for (const c of crumbs) {
      if (c.index === activeIndex) c.node.setAttribute('aria-current', 'step');
      else c.node.removeAttribute('aria-current');
    }
  },
};

function trace(item) {
  const safe = item.evidence?.safe;
  const length = Math.max(item.trace.length, safe?.trace.length ?? 0);
  let index = length - 1;
  let crumbs = [];
  const step = el('div','paired');
  step.setAttribute('aria-live', 'polite');
  const ordinal = el('span');
  const {prev,next} = directions('step',() => show(index - 1),() => show(index + 1));
  const header = el('div', 'tools', ordinal, prev, next);
  const box = el('div', 'trace', step, header);
  box.tabIndex = 0;
  box.setAttribute('role','group');
  box.setAttribute(ariaLabel,'Trace');
  // Align the decisive observations when the two paths take different numbers of steps.
  function at(path, n) {
    if (path.length === length || n < safe.commonPrefix) return path[n];
    const aligned = n - (length - path.length);
    return aligned >= safe.commonPrefix ? path[aligned] : null;
  }
  function show(n) {
    index = n;
    ordinal.textContent = 'Step ' + (index + 1) + ' of ' + length;
    prev.disabled = index === 0;
    next.disabled = index === length - 1;
    traceOps.syncStrip(crumbs, index);
    const pair = safe && index >= safe.commonPrefix;
    const a = at(item.trace,index);
    const b = pair && at(safe.trace,index);
    const shared = a && b && a.path === b.path && a.span.line === b.span.line &&
      a.span.column === b.span.column && a.mark.join() === b.mark.join();
    step.replaceChildren();
    if (shared) step.append(sourceBlock(a));
    const redundant = !pair && a?.note === 'read through here' && headline(item).includes('`' + item.traceInput + '`');
    step.append(observation(a, pair ? 'Failure' : '', redundant ? null : item.traceInput, shared));
    if (pair) step.append(observation(b, 'Safe case', safe.traceInput, shared));
  }
  box.onkeydown = event => {
    if (event.key === 'ArrowLeft') prev.click();
    if (event.key === 'ArrowRight') next.click();
  };
  if (length > 1) {
    const built = traceOps.buildStrip(length, i => at(item.trace, i) ?? at(safe.trace, i), item, i => show(i));
    crumbs = built.crumbs;
    header.after(built.strip);
    header.prepend(expand('All steps', () => {
      const list = el('ol');
      for (let i = 0; i < length; i++) {
        const t = at(item.trace,i) ?? at(safe.trace,i);
        list.append(el('li', '', button(shortPath(t.path) + ':' + t.span.line + '  ' + t.note, () => {
          show(i);
          header.querySelector('details').open = false;
          box.focus();
        })));
      }
      return list;
    }, false));
  } else header.remove();
  show(index);
  return box;
}

function badge(priority) {
  return el('span', 'badge ' + priority, priority);
}

function evidence(f) {
  const box = el('div','evidence');
  for (const other of f.also ?? []) {
    box.append(el('p','witness',badge(other.priority),' ',el('code','',other.rule),' ',pathLabel(other.path), ':' + other.span.line + ':' + other.span.column));
    if (other.help && other.help !== f.help) box.append(el('p','',prose(other.help)));
    for (const w of other.witness) box.append(el('p','witness',pathLabel(w.path), ':' + w.span.line + '  ', prose(w.note)));
  }
  if (headline(f) !== f.message) box.append(el('p','',prose(f.message)));
  if (f.evidence?.reason) box.append(el('p','',prose(f.evidence.reason)));
  for (const input of [f.traceInput,f.evidence?.safe?.traceInput]) {
    if (input?.length > 110) box.append(el('code','input',input));
  }
  for (const w of f.witness) box.append(el('p','witness',pathLabel(w.path), ':' + w.span.line + '  ', prose(w.note)));
  for (const step of [...(f.trace ?? []),...(f.evidence?.safe?.trace ?? [])]) {
    const values = Object.entries(step.changes ?? {});
    if (values.length || clipped(step.note) !== step.note) {
      const row = el('p','witness',pathLabel(step.path),':'+step.span.line+' ',prose(step.note));
      for (const [key,value] of values) row.append(el('code','value',key + ' = ' + JSON.stringify(value)));
      box.append(row);
    }
  }
  for (const {relation,root} of f.links) {
    box.append(el('p','witness',relation.replaceAll('-',' '), ' ', pathLabel(root.path), ' ',el('code','',root.name ?? '')));
  }
  return box;
}

// A preview replaces its own source excerpt only when the patch actually covers that line.
function coversLine(file,f) {
  return file.oldPath === f.path && file.path === f.path && file.hunks.some(text => {
    const start = text.match(hunkAddress);
    if (!start) return false;
    let n = Number(start[1]);
    for (const line of text.split('\n').slice(1)) {
      if (line.startsWith('-') && n === f.span.line) return true;
      if (line.startsWith(' ') || line.startsWith('-')) n++;
    }
    return false;
  });
}

function reviewAction(f,id,inline) {
  const group = groups.find(g => g.some(e => e.move === id));
  const entry = group.find(e => e.move === id);
  const label = included.has(id) ? 'Review change' : 'Review alternative';
  const review = expand(el('span','',label),() => moveBody(entry,group,f,inline),false);
  review.className = 'action';
  review.dataset.move = id;
  review.tabIndex = -1;
  if (solo) review.id = 'm-'+id;
  const mount = review.ontoggle;
  const line = inline ? excerpt(f) : null;
  review.ontoggle = () => {
    if (review.open) {
      for (const previous of document.querySelectorAll('.action[open][data-move="'+id+'"]')) {
        if (previous !== review) previous.open = false;
      }
      line?.remove();
      mount();
    } else {
      for (const slot of review.querySelectorAll('.file')) {
        lazy.unobserve(slot);
        pending.delete(slot);
      }
      review.querySelector('.move')?.remove();
      if (line) review.before(line);
    }
    review.firstElementChild.firstChild.textContent = review.open ? 'Close change' : label;
  };
  return inline ? el('div','source editable',line,review) : review;
}

function hasEvidence(f) {
  const observations = [...(f.trace ?? []),...(f.evidence?.safe?.trace ?? [])];
  const longInput = f.traceInput?.length > 110 || f.evidence?.safe?.traceInput?.length > 110;
  const values = observations.some(t => Object.keys(t.changes ?? {}).length > 0 || t.note.length > 110);
  const related = f.also?.length > 0 || f.witness.length > 0 || f.links.some(l => l.relation !== 'on');
  if (related || longInput || values) return true;
  return Boolean(f.evidence?.reason) || headline(f) !== f.message;
}

function detail(f) {
  const box = el('div', 'detail');
  const actions = el('div','actions');
  const edits = movesForFinding(f);
  const id = edits.find(i => included.has(i)) ?? edits[0];
  const files = patches.get(moves[id]?.patchId);
  const inline = !f.trace?.length && files?.length === 1 && coversLine(files[0],f);
  if (f.trace?.length) box.append(trace(f));
  else if (inline) box.append(reviewAction(f,id,true));
  else box.append(el('div','source',excerpt(f)));
  if (!f.trace?.length && f.traceInput != null) box.append(el('code','input','Input  ' + clipped(f.traceInput)));
  const proof = [archMapOps.buildFindingCycle(f), dialOps.build(f), reproOps.build(f)].filter(Boolean);
  if (proof.length) box.append(el('div', 'detail-proof', ...proof));
  if (edits.length && !inline) actions.append(reviewAction(f,id,false));
  else if (!edits.length && f.help && f.help !== f.message) actions.append(el('p','help',prose(f.help)));
  if (hasEvidence(f)) actions.append(expand('Evidence', () => evidence(f), false));
  if (actions.childElementCount) box.append(actions);
  return box;
}

// Copy repository-relative paths and the complete diagnostic, including offscreen evidence.
// Source and diagnostic strings remain data, never shell commands or agent instructions.
function findingText(f) {
  const at = item => item.path + ':' + item.span.line + ':' + item.span.column;
  const lines = [at(f) + '  ' + f.priority + ' ' + f.rule, f.message];
  for (const other of f.also ?? []) lines.push(at(other) + '  ' + other.priority + ' ' + other.rule);
  if (f.source) lines.push(f.source.trimStart());
  const trace = (label, steps, input) => {
    if (!steps?.length && input == null) return;
    lines.push('',input == null ? label : label + '  ' + input);
    for (const step of steps ?? []) {
      const values = step.changes && Object.keys(step.changes).length ? [JSON.stringify(step.changes)] : [];
      lines.push([at(step),step.note,...values].join('  '));
    }
  };
  trace('Failure',f.trace,f.traceInput);
  const safe = f.evidence?.safe;
  if (safe) trace('Safe case',safe.trace,safe.traceInput);
  if (f.evidence?.reason) lines.push(f.evidence.reason);
  for (const item of [f,...(f.also ?? [])]) {
    for (const witness of item.witness) lines.push(at(witness)+'  '+witness.note);
  }
  return lines.join('\n');
}

function finding(f, first) {
  const loc = el('span', 'finding-loc', pathLabel(f.path), ':' + f.span.line);
  const meta = el('div', 'meta', badge(f.priority), loc, el('code', 'rule-id', f.rule));
  if (!embedded) meta.append(named(link('f-' + f.index, icon('link')), 'Link to finding'));
  meta.append(copyButton('Copy finding for agent', () => findingText(f), 'clipboard'));
  const heading = el('h2', '', prose(headline(f)));
  const box = el('article', 'finding', meta);
  if (first) box.append(heading, detail(f));
  else {
    const label = el('span', 'finding-title', heading);
    box.append(expand(label, () => detail(f), f.priority <= 'P2'));
  }
  return box;
}

function relatedFindings(items) {
  const list = el('div','related');
  for (const f of items) {
    list.append(link('f-'+f.index,el('span','',badge(f.priority), ' ',headline(f))));
  }
  return list;
}

function target(t) {
  const heading = el('span','',badge(t.priority), ' ', t.subject === '<module>' ? shortPath(t.path) : clipped(t.subject));
  const body = () => {
    const content = el('div');
    if (t.subject.length > 110) content.append(el('code','',t.subject));
    const meta = el('div','meta',count(t.lines,'line'));
    if (t.subject !== '<module>') meta.prepend(pathLabel(t.path));
    else meta.append(copyButton('Copy path',t.path));
    content.append(meta);
    if (Number.isInteger(t.move) && routes.has('m-'+t.move)) content.append(link('m-'+t.move,'Review edit'));
    if (t.move?.blocked_by) content.append(el('p','',prose(t.move.blocked_by.reason)));
    for (const hint of t.help) content.append(el('p','help',prose(hint)));
    if (t.members.length) content.append(expand(count(t.members.length,'finding'),() => relatedFindings(t.members),false));
    return content;
  };
  return el('article','',expand(heading, body, t.priority <= 'P2'));
}

function savePatch(bytes, name = 'slopzero-fixes.patch') {
  const save = document.createElement('a');
  save.download = name;
  save.href = URL.createObjectURL(new Blob([bytes], {type: 'text/x-diff;charset=utf-8'}));
  save.click();
  setTimeout(() => URL.revokeObjectURL(save.href),1000);
}

function copyButton(label, bytes, glyph = 'copy', textLabel = '') {
  const textNode = textLabel ? el('span', 'btn-label', textLabel) : null;
  const copy = iconButton(glyph,label,async () => {
    const text = typeof bytes === 'function' ? bytes() : bytes;
    try {
      await navigator.clipboard.writeText(text);
      copy.firstChild.replaceWith(icon('check'));
      if (textNode) textNode.textContent = 'Copied!';
      copy.classList.add('copied');
      feedback.textContent = 'Copied';
      setTimeout(() => {
        copy.firstChild.replaceWith(icon(glyph));
        if (textNode) textNode.textContent = textLabel;
        copy.classList.remove('copied');
        feedback.textContent = '';
      },1800);
    } catch (error) {
      const currentLabel = copy.getAttribute(ariaLabel) ?? label;
      const field = el('textarea');
      field.readOnly = true;
      field.value = text;
      field.setAttribute(ariaLabel, currentLabel);
      const title = error.name === 'NotAllowedError' ? 'Clipboard permission denied' : currentLabel;
      const dialog = el('dialog','',el('h3','',title),el('p','','Press Ctrl+C or ⌘C, or choose Copy.'),field);
      dialog.setAttribute(ariaLabel,currentLabel);
      if (field.value !== text) {
        dialog.append(button('Save patch with original line endings', () => savePatch(text)));
      }
      dialog.append(button('Close', () => dialog.close()));
      dialog.onclose = () => dialog.remove();
      document.body.append(dialog);
      dialog.showModal();
      field.focus();
      field.select();
    }
  });
  if (textNode) copy.append(textNode);
  copy.className = 'quiet';
  return copy;
}

const TS_KEYWORDS = new Set([
  'const','let','var','function','async','await','return','if','else','for','while','do',
  'switch','case','break','continue','try','catch','finally','throw','new','class','extends',
  'implements','interface','type','enum','import','export','from','as','default','typeof',
  'keyof','readonly','private','public','protected','void','null','undefined','true','false',
  'in','of','instanceof','this','super','static','yield','delete','satisfies','declare',
  'abstract','override','namespace','infer','is','asserts'
]);
const TS_PRIMITIVE_TYPES = new Set(['string','number','boolean','bigint','symbol','unknown','never','any','object']);
const PASCAL_TYPE = /^[A-Z][A-Za-z0-9_$]*[a-z][A-Za-z0-9_$]*$/;
const TYPE_CONTEXT_CHAR = /[:<|&]/;
const TYPE_CONTEXT_WORD = new Set(['as','extends','is','type','interface','implements','keyof','readonly']);
const HIGHLIGHT_LINE_LIMIT = 400;
const TS_JS_FILE = /\.[cm]?[jt]sx?$/i;
const TS_TOKEN_RE = /(\/\/[^\n]*|\/\*[\s\S]*?(?:\*\/|$))|('(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`)|(0[xXbBoO][0-9a-fA-F_]+n?|\b\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d[\d_]*)?n?|\.\d[\d_]*)|([A-Za-z_$][\w$]*)|(\S)/g;
const CALL_LOOKAHEAD = /^\s*\(/;

const TOKEN_GROUPS = ['', 'cmt', 'str', 'num'];
function tokenizeTs(line) {
  if (!line.length || line.length > HIGHLIGHT_LINE_LIMIT) return null;
  const out = [];
  let prevCh = '', prevWord = '';
  const identKind = (w, end) => {
    if (TS_KEYWORDS.has(w)) return 'kw';
    if (PASCAL_TYPE.test(w)) return 'type';
    if (TS_PRIMITIVE_TYPES.has(w) && (TYPE_CONTEXT_CHAR.test(prevCh) || TYPE_CONTEXT_WORD.has(prevWord))) return 'type';
    return CALL_LOOKAHEAD.test(line.slice(end)) ? 'fn' : null;
  };
  for (const m of line.matchAll(TS_TOKEN_RE)) {
    const start = m.index;
    const end = start + m[0].length;
    let kind = TOKEN_GROUPS.find((k, idx) => idx > 0 && m[idx]) ?? null;
    if (!kind && m[4]) kind = identKind(m[4], end);
    if (kind) out.push({start, end, kind});
    prevCh = m[0][m[0].length - 1];
    prevWord = m[4] ?? '';
  }
  return out.length ? out : null;
}

const tokens = /[\p{L}\p{M}\p{N}_$]+|\s+|./gu;
const hunkAddress = /^@@ -(\d+)(?:,\d+)? \+(\d+)/;
const identifierPart = /[\p{L}\p{N}_$]/u;
function changedRanges(text, other) {
  if (!other || text === other) return [];
  const words = text.match(tokens) ?? [];
  const pair = other.match(tokens) ?? [];
  const positions = seq => {
    const index = new Map();
    seq.forEach((value,i) => index.set(value,index.has(value) ? -1 : i));
    return index;
  };
  const here = positions(words), there = positions(pair);
  const ranges = [];
  let start = 0, offset = 0, pos = 0;
  function advance(from, to) {
    for (let k = from; k < to; k++) pos += words[k].length;
  }
  function segment(end, limit) {
    let a = start, b = offset;
    while (a < end && b < limit && words[a] === pair[b]) { a++; b++; }
    let right = end, tail = limit;
    while (a < right && b < tail && words[right-1] === pair[tail-1]) { right--; tail--; }
    advance(start, a);
    if (right > a) {
      const mStart = pos;
      advance(a, right);
      ranges.push([mStart, pos]);
    }
    advance(right, Math.min(end + 1, words.length));
    start = end + 1;
    offset = limit + 1;
  }
  for (const [word,i] of here) {
    const j = there.get(word);
    if (i >= start && j >= offset && identifierPart.test(word)) segment(i,j);
  }
  segment(words.length,pair.length);
  return ranges;
}

function appendHighlighted(target, slice) {
  const {text, from, to, toks} = slice;
  if (from >= to) return;
  if (!toks) { target.append(text.slice(from, to)); return; }
  let pos = from;
  for (const tok of toks) {
    if (tok.end <= pos) continue;
    if (tok.start >= to) break;
    const s = Math.max(pos, tok.start);
    const e = Math.min(to, tok.end);
    if (s > pos) target.append(text.slice(pos, s));
    target.append(el('span', 'tok-' + tok.kind, text.slice(s, e)));
    pos = e;
  }
  if (pos < to) target.append(text.slice(pos, to));
}

function renderCodeLine(text, other, highlight) {
  const marks = changedRanges(text, other);
  const toks = highlight ? tokenizeTs(text) : null;
  if (!marks.length && !toks) return text;
  const out = document.createDocumentFragment();
  let pos = 0;
  for (const [mStart, mEnd] of marks) {
    if (mStart > pos) appendHighlighted(out, {text, from: pos, to: mStart, toks});
    const m = el('mark');
    appendHighlighted(m, {text, from: mStart, to: mEnd, toks});
    out.append(m);
    pos = mEnd;
  }
  if (pos < text.length) appendHighlighted(out, {text, from: pos, to: text.length, toks});
  return out;
}

const reproOps = {
  NON_IMPORTABLE: new Set([
    'require', 'constructor', 'fetch', 'setTimeout', 'setInterval', 'clearTimeout', 'clearInterval',
    'Promise', 'Error', 'TypeError', 'RangeError', 'SyntaxError', 'ReferenceError', 'Object', 'Array',
    'JSON', 'Math', 'Number', 'String', 'Boolean', 'Symbol', 'BigInt', 'RegExp', 'Date', 'Map', 'Set',
    'WeakMap', 'WeakSet', 'URL', 'URLSearchParams', 'Response', 'Request', 'Headers', 'FormData',
    'Blob', 'File', 'console', 'parseInt', 'parseFloat', 'isNaN', 'isFinite', 'encodeURI', 'decodeURI',
    'encodeURIComponent', 'decodeURIComponent', 'structuredClone', 'atob', 'btoa',
  ]),
  CALL_HEAD: /^([A-Za-z_$][\w$]*)\s*\(/,
  CALL_NOTE: /^calls `([^`]+)`$/,
  WHITESPACE: /\s+/g,
  NEWLINE_WS: /\s*\n\s*/g,
  skipQuoted(expr, start) {
    const quote = expr[start];
    for (let i = start + 1; i < expr.length; i++) {
      if (expr[i] === '\\') { i++; continue; }
      if (expr[i] === quote) return i;
    }
    return -1;
  },
  hasBalancedCall(expr, openIdx) {
    let depth = 0;
    for (let i = openIdx; i < expr.length; i++) {
      const ch = expr[i];
      if (ch === "'" || ch === '"' || ch === '`') {
        i = reproOps.skipQuoted(expr, i);
        if (i < 0) return false;
        continue;
      }
      if (ch === '(') depth++;
      else if (ch === ')' && --depth === 0) return i === expr.length - 1;
    }
    return false;
  },
  parseCall(raw) {
    if (typeof raw !== 'string') return null;
    const trimmed = raw.trim();
    if (!trimmed || trimmed.length > 300 || trimmed.includes('…')) return null;
    const isAsync = trimmed.startsWith('await ');
    const expr = isAsync ? trimmed.slice(6).trim() : trimmed;
    const match = expr.match(reproOps.CALL_HEAD);
    if (!match) return null;
    const symbol = match[1];
    if (TS_KEYWORDS.has(symbol) || reproOps.NON_IMPORTABLE.has(symbol)) return null;
    if (!reproOps.hasBalancedCall(expr, match[0].length - 1)) return null;
    return {symbol, call: expr.replace(reproOps.NEWLINE_WS, ' '), isAsync};
  },
  rawCallFromFinding(f) {
    if (f.traceInput) return f.traceInput;
    if (f.evidence?.input) return f.evidence.input;
    const note = f.trace?.[0]?.note;
    return note?.match(reproOps.CALL_NOTE)?.[1] ?? null;
  },
  targetPath(f, symbol) {
    const steps = f.trace ?? [];
    const byFn = steps.find(step => step.function === symbol && TS_JS_FILE.test(step.path));
    if (byFn) return byFn.path;
    if (f.function === symbol && TS_JS_FILE.test(f.path)) return f.path;
    const callerPath = steps[0]?.path;
    const callee = steps.slice(1).find(step => step.path !== callerPath && TS_JS_FILE.test(step.path));
    if (callee) return callee.path;
    return TS_JS_FILE.test(f.path) ? f.path : null;
  },
  moduleSpecifier(path) {
    const trimmed = path.startsWith('./') ? path.slice(2) : path;
    const clean = trimmed.replace(TS_JS_FILE, '');
    const withoutIndex = clean.endsWith('/index') ? clean.slice(0, -6) : clean;
    return './' + withoutIndex;
  },
  testFileName(path) {
    const base = (path.split('/').pop() ?? 'repro').replace(TS_JS_FILE, '');
    return (base.length ? base : 'repro') + '.test.ts';
  },
  escapeSingle(text) {
    return text.replaceAll('\\', '\\\\').replaceAll("'", "\\'").replace(reproOps.WHITESPACE, ' ').trim();
  },
  testTitle(f, failCall) {
    const cleanMsg = headline(f).replaceAll('`', '').replace(reproOps.WHITESPACE, ' ').trim();
    const trimmed = cleanMsg.startsWith(failCall.call + ' ')
      ? cleanMsg.slice(failCall.call.length + 1)
      : cleanMsg;
    const summary = trimmed ? ': ' + clipped(trimmed, 64) : '';
    return reproOps.escapeSingle('handles ' + f.rule + summary);
  },
  extract(f) {
    const fail = reproOps.parseCall(reproOps.rawCallFromFinding(f));
    if (!fail) return null;
    const filePath = reproOps.targetPath(f, fail.symbol);
    if (!filePath) return null;
    const rawSafe = f.evidence?.safe?.traceInput ?? f.evidence?.safe_input;
    const parsedSafe = reproOps.parseCall(rawSafe);
    const safe = parsedSafe && parsedSafe.symbol === fail.symbol ? parsedSafe : null;
    const reason = clipped((f.message ?? f.rule).replaceAll('`', '').replace(reproOps.WHITESPACE, ' ').trim(), 120);
    return {
      symbol: fail.symbol,
      modulePath: reproOps.escapeSingle(reproOps.moduleSpecifier(filePath)),
      testFile: reproOps.testFileName(filePath),
      title: reproOps.testTitle(f, fail),
      reason,
      fail,
      safe,
    };
  },
  assertion(entry, runner) {
    if (runner === 'node') {
      return entry.isAsync
        ? 'await assert.doesNotReject(async () => { await ' + entry.call + '; });'
        : 'assert.doesNotThrow(() => ' + entry.call + ');';
    }
    return entry.isAsync
      ? 'await ' + entry.call + ';'
      : 'expect(() => ' + entry.call + ').not.toThrow();';
  },
  renderCode(spec, runner) {
    const isAsync = spec.fail.isAsync ? true : Boolean(spec.safe?.isAsync);
    const fnHead = isAsync ? 'async () => {' : '() => {';
    const lines = runner === 'node'
      ? [
        "import { describe, it } from 'node:test';",
        "import assert from 'node:assert/strict';",
      ]
      : ["import { describe, it, expect } from 'vitest';"];
    lines.push(
      'import { ' + spec.symbol + " } from '" + spec.modulePath + "';",
      '',
      "describe('" + spec.symbol + "', () => {",
      "  it('" + spec.title + "', " + fnHead,
    );
    if (spec.safe) {
      lines.push(
        '    // Safe baseline',
        '    ' + reproOps.assertion(spec.safe, runner),
        '',
      );
    }
    lines.push(
      '    // Fails before fix: ' + spec.reason,
      '    ' + reproOps.assertion(spec.fail, runner),
      '  });',
      '});',
    );
    return lines.join('\n') + '\n';
  },
  renderPreview(container, code) {
    const rawLines = code.endsWith('\n') ? code.slice(0, -1).split('\n') : code.split('\n');
    const frag = document.createDocumentFragment();
    for (const [i, line] of rawLines.entries()) {
      const content = line ? renderCodeLine(line, null, true) : ' ';
      frag.append(el('div', 'repro-line', el('span', 'number', i + 1), el('code', '', content)));
    }
    container.replaceChildren(frag);
  },
  buildRunnerSwitch(onSelect) {
    const vitestBtn = button('Vitest', () => pick('vitest'));
    const nodeBtn = button('node:test', () => pick('node'));
    vitestBtn.type = 'button';
    nodeBtn.type = 'button';
    vitestBtn.dataset.runner = 'vitest';
    nodeBtn.dataset.runner = 'node';
    pressed(vitestBtn, true);
    pressed(nodeBtn, false);
    function pick(next) {
      pressed(vitestBtn, next === 'vitest');
      pressed(nodeBtn, next === 'node');
      onSelect(next);
    }
    const group = el('div', 'switch repro-runner', vitestBtn, nodeBtn);
    group.setAttribute('role', 'group');
    group.setAttribute(ariaLabel, 'Test runner');
    return group;
  },
  build(f) {
    const spec = reproOps.extract(f);
    if (!spec) return null;
    let runner = 'vitest';
    let rendered = false;
    const codeBox = el('div', 'repro-code');
    codeBox.setAttribute('role', 'region');
    codeBox.setAttribute(ariaLabel, 'Generated regression test');
    const copyBtn = copyButton('Copy regression test', () => reproOps.renderCode(spec, runner), 'copy', 'Copy regression test');
    copyBtn.type = 'button';
    copyBtn.className = 'repro-copy';
    copyBtn.dataset.action = 'copy-repro';
    const toggleBtn = button(icon('local'), () => {
      const open = preview.hidden;
      preview.hidden = !open;
      toggleBtn.setAttribute(expanded, String(open));
      previewLabel.textContent = open ? 'Hide test' : 'Preview test';
      if (open && !rendered) {
        reproOps.renderPreview(codeBox, reproOps.renderCode(spec, runner));
        rendered = true;
      }
    });
    toggleBtn.type = 'button';
    toggleBtn.className = 'repro-toggle';
    toggleBtn.dataset.action = 'preview-repro';
    toggleBtn.setAttribute(expanded, 'false');
    const previewLabel = el('span', 'btn-label', 'Preview test');
    toggleBtn.append(previewLabel);
    const runnerSwitch = reproOps.buildRunnerSwitch(next => {
      if (runner === next) return;
      runner = next;
      reproOps.renderPreview(codeBox, reproOps.renderCode(spec, runner));
      rendered = true;
    });
    const head = el('div', 'repro-preview-head',
      el('span', 'repro-meta', 'Regression test · ', el('code', '', spec.testFile)),
      runnerSwitch,
    );
    const preview = el('div', 'repro-preview', head, codeBox);
    preview.hidden = true;
    return el('div', 'repro', el('div', 'repro-controls', copyBtn, toggleBtn), preview);
  },
};

const dialOps = {
  MSG_PATTERN: /^`([A-Za-z_$][\w$]*)\s*=\s*(-?\d+)`\s+can move across\s+`(-?\d+)\.\.=(-?\d+)`\s+and all\s+(\d+)\s+tests? still pass\s+\(e\.g\.,\s+`([^`]+)`\s+changes from\s+`([^`]+)`\s+to\s+`([^`]+)`\s+at\s+`[A-Za-z_$][\w$]*\s*=\s*(-?\d+)`;\s+pin with\s+(.+)\)$/,
  PIN_PATTERN: /`([^`]+)`/g,
  parse(f) {
    if (f?.rule !== 'under-tested-threshold-constant' || typeof f.message !== 'string') return null;
    const m = f.message.match(dialOps.MSG_PATTERN);
    if (!m) return null;
    const value = Number.parseInt(m[2], 10);
    const lo = Number.parseInt(m[3], 10);
    const hi = Number.parseInt(m[4], 10);
    const testCount = Number.parseInt(m[5], 10);
    const altValue = Number.parseInt(m[9], 10);
    if (![value, lo, hi, testCount, altValue].every(Number.isFinite) || hi < lo) return null;
    const pins = [];
    for (const hit of m[10].matchAll(dialOps.PIN_PATTERN)) {
      const code = hit[1].trim();
      if (code) pins.push(code.endsWith(';') ? code : code + ';');
    }
    if (!pins.length) return null;
    return {
      name: m[1],
      value,
      lo,
      hi,
      testCount,
      sampleCall: m[6],
      expected: m[7],
      actual: m[8],
      altValue,
      pinCode: pins.join('\n'),
    };
  },
  readoutText(spec, current) {
    const inside = current >= spec.lo && current <= spec.hi;
    if (!inside) {
      return `At ${spec.name} = ${current}, an existing test fails (outside proved safe band ${spec.lo}..=${spec.hi}).`;
    }
    if (current === spec.value) {
      return `Declared ${spec.name} = ${spec.value}: ${spec.sampleCall} returns ${spec.expected}; all ${spec.testCount} tests pass across ${spec.lo}..=${spec.hi}.`;
    }
    const crossed = spec.altValue < spec.value ? current <= spec.altValue : current >= spec.altValue;
    if (crossed) {
      return `Untested drift at ${spec.name} = ${current}: ${spec.sampleCall} flips from ${spec.expected} → ${spec.actual} while all ${spec.testCount} tests still pass.`;
    }
    return `Untested slack at ${spec.name} = ${current}: all ${spec.testCount} tests still pass (${spec.sampleCall} flips ${spec.expected} → ${spec.actual} at ${spec.name} = ${spec.altValue}).`;
  },
  syncView(spec, current, nodes) {
    const inside = current >= spec.lo && current <= spec.hi;
    nodes.headingValue.textContent = `${spec.name} = ${current}`;
    nodes.badge.textContent = inside ? `All ${spec.testCount} tests pass` : 'Test fails';
    nodes.badge.className = inside ? 'dial-badge dial-safe' : 'dial-badge dial-fail';
    nodes.badge.dataset.dialState = inside ? 'safe' : 'fail';
    nodes.currentTick.textContent = `current: ${current}`;
    nodes.readout.textContent = dialOps.readoutText(spec, current);
  },
  build(f) {
    const spec = dialOps.parse(f);
    if (!spec) return null;
    const min = spec.lo - 2;
    const max = spec.hi + 2;
    const span = Math.max(1, max - min);
    const leftPct = (((spec.lo - min) / span) * 100).toFixed(2) + '%';
    const widthPct = (((spec.hi - spec.lo) / span) * 100).toFixed(2) + '%';
    const declaredPct = (((spec.value - min) / span) * 100).toFixed(2) + '%';

    const headingValue = el('code', 'dial-value', `${spec.name} = ${spec.value}`);
    const title = el('span', 'dial-title', 'Constant sensitivity dial — ', headingValue);
    const badge = el('span', 'dial-badge dial-safe', `All ${spec.testCount} tests pass`);
    const head = el('div', 'dial-head', title, badge);

    const safeBar = el('div', 'dial-safe-band');
    safeBar.style.left = leftPct;
    safeBar.style.width = widthPct;
    const declaredMark = el('div', 'dial-declared-mark');
    declaredMark.style.left = declaredPct;
    const track = el('div', 'dial-track', safeBar, declaredMark);

    const slider = document.createElement('input');
    slider.type = 'range';
    slider.className = 'dial-range';
    slider.min = String(min);
    slider.max = String(max);
    slider.step = '1';
    slider.value = String(spec.value);
    slider.setAttribute(ariaLabel, `Drag ${spec.name} value`);
    const control = el('div', 'dial-slider-wrap', track, slider);

    const loTick = el('span', 'dial-tick', `lo: ${spec.lo}`);
    const currentTick = el('span', 'dial-tick dial-tick-current', `current: ${spec.value}`);
    const hiTick = el('span', 'dial-tick', `hi: ${spec.hi}`);
    const ticks = el('div', 'dial-ticks', loTick, currentTick, hiTick);

    const readout = el('p', 'dial-readout');
    const nodes = {headingValue, badge, currentTick, readout};
    dialOps.syncView(spec, spec.value, nodes);

    slider.addEventListener('input', () => {
      const next = Number.parseInt(slider.value, 10);
      if (Number.isFinite(next)) dialOps.syncView(spec, next, nodes);
    });

    const copyBtn = copyButton('Copy pinning test', () => spec.pinCode, 'copy', 'Copy pinning test');
    copyBtn.type = 'button';
    copyBtn.className = 'repro-copy dial-copy';
    copyBtn.dataset.action = 'copy-dial-pin';
    const pinPreview = el('code', 'dial-pin-code', spec.pinCode.replaceAll('\n', '  '));
    const foot = el('div', 'dial-foot', copyBtn, pinPreview);

    const card = el('section', 'dial-card', head, control, ticks, readout, foot);
    card.dataset.dialName = spec.name;
    card.dataset.dialLo = String(spec.lo);
    card.dataset.dialHi = String(spec.hi);
    return card;
  },
};

function appendChange(view, unified, removed, added) {
  if (unified) {
    removed.forEach(row => view.append(row));
    added.forEach(row => view.append(row));
    return;
  }
  for (let j = 0; j < Math.max(added.length,removed.length); j++) {
    view.append(removed[j] ?? el('div'),added[j] ?? el('div'));
  }
}

function diffLine(n, sign, line) {
  const r = el('div', sign, el('span', 'number', n), el('code','',line));
  if (sign !== 'same') r.setAttribute(ariaLabel,sign + ' line ' + n);
  return r;
}

const indentPattern = /^[+ -](\s*)\S/;
function dedent(lines) {
  // Remove common indentation for display only. Clipboard data stays byte-for-byte intact.
  let indent = Infinity;
  for (const line of lines) {
    const match = line.match(indentPattern);
    if (match) indent = Math.min(indent,match[1].length);
  }
  if (!Number.isFinite(indent) || !indent) return lines;
  return lines.map(line => line.startsWith('\\') ? line : line.slice(0,1)+line.slice(indent+1));
}

function hunk(text, unified, highlight = false) {
  const [header, ...raw] = (text.endsWith('\n') ? text.slice(0,-1) : text).split('\n');
  const address = header.match(hunkAddress);
  if (!address) return el('pre', 'excerpt', text);
  const lines = dedent(raw);
  let a = Number(address[1]);
  let b = Number(address[2]);
  const view = el('div', unified ? 'unified' : 'split');
  for (let i = 0; i < lines.length;) {
    const line = lines[i];
    if (line.startsWith(' ')) {
      const content = renderCodeLine(line.slice(1), null, highlight);
      const copy = !unified && content instanceof Node ? content.cloneNode(true) : content;
      view.append(diffLine(a++, 'same', content));
      if (!unified) {
        const duplicate = diffLine(b, 'same', copy);
        duplicate.setAttribute('aria-hidden','true');
        view.append(duplicate);
      }
      b++;
      i++;
      continue;
    }
    const minus = [], plus = [];
    while (lines[i]?.startsWith('-')) {
      minus.push(lines[i].slice(1));
      i++;
    }
    while (lines[i]?.startsWith('+')) {
      plus.push(lines[i].slice(1));
      i++;
    }
    if (!minus.length && !plus.length) {
      view.append(el('div', 'marker', lines[i++]));
      continue;
    }
    const removed = minus.map((s,j) => diffLine(a++, 'removed', renderCodeLine(s, plus[j], highlight)));
    const added = plus.map((s,j) => diffLine(b++, 'added', renderCodeLine(s, minus[j], highlight)));
    appendChange(view, unified, removed, added);
  }
  return view;
}

function filePatch(file) {
  return file.header + file.hunks.join('');
}

const combined = patches.get(plan.endstate.patchId) ?? [];
const groups = plan.groups;
function indexMoves() {
  const byKey = new Map();
  const byIdx = new Map();
  const inPatchIdx = new Set();
  const inPatchFallback = new Set();
  for (const group of groups) for (const {move} of group) compactOps.indexMoveLinks(move, byKey, byIdx);
  for (const id of included) {
    const m = moves[id];
    if (!m) continue;
    const target = Array.isArray(m.clearsIndices) ? inPatchIdx : inPatchFallback;
    for (const item of Array.isArray(m.clearsIndices) ? m.clearsIndices : (m.clears ?? [])) target.add(item);
  }
  return {forFinding: byKey, forFindingIndex: byIdx, inPatchIdx, inPatchFallback};
}
const {forFinding, forFindingIndex, inPatchIdx, inPatchFallback} = indexMoves();
function movesForFinding(f) {
  const byIdx = forFindingIndex.get(f.index) ?? [];
  const byKey = forFinding.get(f.key) ?? [];
  if (!byIdx.length) return byKey;
  if (!byKey.length) return byIdx;
  const merged = [...byIdx];
  for (const id of byKey) if (!merged.includes(id)) merged.push(id);
  return merged;
}

function fileName(file) {
  return file.path ?? file.oldPath;
}

function hunkCounts(file) {
  const hunks = file.hunks.join('');
  return {plus: hunks.match(/^\+/gm)?.length ?? 0, minus: hunks.match(/^-/gm)?.length ?? 0};
}

function stats(file) {
  const {plus,minus} = hunkCounts(file);
  return el('span','stats',el('span','plus','+'+plus),el('span','minus','−'+minus));
}

function diff(file, {single, original, inline, multiple, collapsible = false}) {
  const title = el('figcaption','tools file-head',icon('file'),pathLabel(fileName(file)));
  const renamed = file.path && file.path !== file.oldPath;
  const from = file.renamedFrom ?? (renamed && file.oldPath);
  if (from) title.append('From ',pathLabel(from));
  else if (!file.path) title.append('Removed');
  else if (!file.oldPath) title.append('New file');
  title.append(stats(file));
  if (multiple) title.append(copyButton('Copy file',() => filePatch(original)));
  const body = el('div','changes');
  if (!single) body.append(el('div','split labels',el('b','','Before'),el('b','','After')));
  const highlight = TS_JS_FILE.test(fileName(file));
  for (const text of file.hunks) {
    if (file.hunks.length > 1) {
      body.append(el('div','tools hunk',el('code','',text.split('\n',1)[0]),copyButton('Copy hunk',() => file.header+text)));
    }
    body.append(hunk(text,single,highlight));
  }
  if (inline) return body;
  if (collapsible) {
    const fold = button('Collapse',() => {
      const hidden = body.hidden = !body.hidden;
      fold.textContent = hidden ? 'Expand' : 'Collapse';
      fold.setAttribute(expanded,String(!hidden));
    });
    fold.className = 'file-fold quiet';
    fold.setAttribute(expanded,'true');
    title.append(fold);
  }
  return el('figure','',title,body);
}

function differentFiles(files,parent) {
  if (!parent.length) return files;
  const shared = new Map(parent.map(f => [f.header,new Set(f.hunks)]));
  return files.flatMap(file => {
    const same = shared.get(file.header);
    if (!same) return [file];
    const hunks = file.hunks.filter(h => !same.has(h));
    return hunks.length ? [{...file,hunks}] : [];
  });
}

const contextLine = /^ /m;
function patchView(files, {parent = [], original = files, inline = false, collapsible = false}) {
  const list = el('div','files');
  const split = iconButton('diffs','Before / After',() => render(false));
  const unified = iconButton('unified','Unified',() => render(true));
  const modes = el('div','switch',unified,split);
  modes.setAttribute('role','group');
  modes.setAttribute(ariaLabel,'Diff layout');
  const copy = copyButton('Copy full patch',() => original.map(filePatch).join(''));
  copy.append('Copy patch');
  copy.className = 'copy';
  const tools = el('div','tools review',modes,copy);
  const patch = inline ? el('div','patch',list,tools) : el('div','patch',tools,list);
  const sources = new Map(files.map(f => [f.header,f]));
  if (inline && files[0].hunks.length === 1 && contextLine.test(files[0].hunks[0])) {
    const context = iconButton('context','Show context',() => {
      const shown = !patch.classList.toggle('compact');
      pressed(context,shown);
      named(context,shown ? 'Hide context' : 'Show context');
    });
    pressed(context,false);
    patch.classList.add('compact');
    modes.after(context);
    context.className = 'quiet';
  }
  let shown = differentFiles(files,parent);
  if (parent.length) {
    const toggle = button('Show full edit', () => {
      const delta = toggle.getAttribute('aria-pressed') === 'true';
      shown = delta ? differentFiles(files,parent) : files;
      pressed(toggle,!delta);
      toggle.textContent = delta ? 'Show full edit' : 'Only different hunks';
      render(single);
    });
    pressed(toggle,false);
    tools.prepend(toggle);
  }
  let single = true;
  function render(mode) {
    single = mode;
    pressed(split, !single);
    pressed(unified, single);
    for (const slot of list.children) {
      lazy.unobserve(slot);
      pending.delete(slot);
    }
    list.replaceChildren();
    if (!shown.length) list.append(el('p','muted','No additional hunks.'));
    for (const [idx,file] of shown.entries()) {
      const slot = el('div','file');
      slot.dataset.fileIndex = String(idx);
      const drawFile = () => slot.append(diff(file,{single:mode,original:sources.get(file.header),inline,multiple:original.length > 1,collapsible}));
      list.append(slot);
      if (shown.length > 6) {
        const lines = file.hunks.reduce((n,h) => n + (h.match(/\n/g)?.length ?? 0),0);
        defer(slot,80+lines*23,drawFile);
      } else drawFile();
    }
  }
  render(single);
  return patch;
}

const directCall = /^call (`[^`]+`) directly/;
function moveTitle(m) {
  const edits = m.edits;
  const moved = edits.filter(e => e.kind === 'move');
  const first = moved[0];
  if (first) {
    const names = moved.flatMap(e => e.decls.map(d => d.name));
    const subject = names.length === 1 ? '`' + clipped(names[0],56) + '`' : count(names.length,'declaration');
    const destinations = new Set(moved.map(e => JSON.stringify(e.to)));
    const into = destinations.size > 1 ? count(destinations.size,'module') :
      typeof first.to === 'string' ? shortPath(first.to) : 'a new module';
    return 'Move ' + subject + ' into ' + into;
  }
  const remove = edits.find(e => e.kind === 'delete');
  if (m.kind === 'delete' && remove?.decls.length === 1) return 'Remove `'+clipped(remove.decls[0].name,72)+'`';
  const step = m.steps[0]?.text ?? m.steps[0] ?? '';
  const call = step.match(directCall);
  if (call) return 'Call ' + call[1] + ' directly';
  if (m.kind === 'replace-chunk' && edits.length === 1 && edits[0].text?.length) {
    return 'Use `' + clipped(edits[0].text,68) + '`';
  }
  const labels = {'break-cycle':'Break the import cycle', 'split-module':'Split the module',
    'synthesize-union':'Represent the reachable states as a union', 'replace-chunk':'Simplify the expression',
    delete:'Remove unused code',inline:'Inline the call',
    'repair-async':'Fix async handling','repair-safety':'Fix safety bug','repair-resource':'Fix resource cleanup',
    'tighten-types':'Tighten types','refactor-signature':'Refactor signature','clean-architecture':'Clean up module structure',
    'protect-mutation':'Prevent unwanted mutation','flatten-control-flow':'Flatten control flow','prune-local':'Remove dead code'};
  if (step && m.kind in labels && !['break-cycle','split-module','synthesize-union','delete','inline'].includes(m.kind)) {
    return clipped(step[0].toUpperCase() + step.slice(1), 76);
  }
  return labels[m.kind] ?? m.kind.replaceAll('-',' ');
}

function moveLink(id) {
  const move = moveOf(id);
  const label = '#' + (move+1);
  return routes.has('m-'+move) ? named(link('m-'+move,label),label+' '+moveTitle(moves[move])) : label;
}

function relation(label,terms,separator) {
  const row = el('div','relation',el('strong','',label));
  terms.forEach((ids,i) => {
    if (i) row.append(separator);
    const group = el('span');
    const brackets = terms.length > 1 && ids.length > 1;
    if (brackets) group.append('(');
    ids.forEach((id,j) => {
      if (j) group.append(' and ');
      group.append(moveLink(id));
    });
    if (brackets) group.append(')');
    row.append(group);
  });
  return row;
}

function requirements(id) {
  const node = constraints.get(nodes.get(id));
  const box = el('div','requirements');
  if (node.requiresAny.length) box.append(relation('Requires',node.requiresAny,' or '));
  if (node.conflicts.length) box.append(relation('Conflicts with',node.conflicts.map(i => [i]),', '));
  if (node.benefitsAfter.length) box.append(relation('Also benefits after',node.benefitsAfter.map(i => [i]),', '));
  for (const clause of plan.forbidden) {
    if (!clause.all.includes(node.node)) continue;
    const constraint = relation('Cannot combine',[clause.all],'');
    if (clause.absent.length) constraint.append(relation('without',clause.absent.map(i => [i]),' or '));
    box.append(constraint);
  }
  return box;
}

function stepsFor(item,steps) {
  const box = el('div','evidence');
  for (const step of steps) box.append(el('p','',prose(step)));
  if (item.text) box.append(el('pre','excerpt',item.text));
  return box;
}

function moveBody(entry, group, finding, inline = false) {
  const id = entry.move;
  const m = moves[id];
  const files = patches.get(m.patchId);
  const parent = entry.relation === 'orinstead' && !included.has(id) ? moves[group[entry.parent].move] : null;
  const other = patches.get(parent?.patchId) ?? [];
  const status = included.has(id) ? 'In combined patch' : 'Outside combined patch';
  const ref = embedded ? el('span','','#'+(id+1)) : named(link('m-'+id,'#'+(id+1)),'Link to move '+(id+1));
  const meta = el('div','meta',ref,status);
  const view = el('div','move',requirements(id));
  if (!finding) view.prepend(meta);
  if (entry.parent != null && entry.relation !== 'orinstead') {
    const parentId = group[entry.parent].move;
    const label = entry.relation === 'then' ? 'Unlocked by' : 'Before';
    view.append(relation(label,[[nodes.get(parentId)]],''));
  }
  if (files) {
    view.append(patchView(files,{parent:other,inline}));
  }
  const simple = m.kind === 'replace-chunk' && m.clears.length === 1 && included.has(id);
  if (inline && solo && !parent && simple) return view;
  view.append(expand(parent ? 'Different steps' : 'Details', () => {
    const steps = entry.steps ?? m.steps.map(s => s.text);
    const more = stepsFor(files ? {} : m,files && m.kind === 'replace-chunk' ? [] : steps);
    if (parent) more.prepend(el('p','',entry.delta));
    if (!parent) {
      more.prepend(el('p','',prose(m.outcome)));
      if (m.explanation) more.append(el('p','',prose(m.explanation)));
      if (m.postcondition) more.append(el('p','',prose(m.postcondition)));
    }
    if (finding) more.prepend(meta);
    const excluded = plan.endstate.excluded.find(e => e.node === nodes.get(id));
    if (excluded) more.append(el('p','',prose(excluded.reason)));
    return more;
  },false));
  return view;
}

function advice(items) {
  const title = el('span','advice-title',el('bdi','where',shortPath(items[0].path ?? '.')),
    count(items.length,'unverified suggestion'));
  return el('article','',expand(title,() => {
    const list = el('div','suggestions');
    for (const item of items) {
      list.append(expand(clipped(moveTitle(item)),() => {
        const body = stepsFor(item,item.steps);
        body.prepend(el('p','',prose(item.reason)));
        if (item.path) body.prepend(pathLabel(item.path));
        return body;
      },false));
    }
    return list;
  },false));
}

const targets = data.targets ?? [];
const visible = findings;
const PRIORITY_ORDER = {P1:0,P2:1,P3:2,P4:3};
function compareReadings(a,b) {
  return (PRIORITY_ORDER[a.priority] - PRIORITY_ORDER[b.priority]) || (b.impact - a.impact);
}
function proofSignature(f) {
  return JSON.stringify([f.path,f.status,f.lane,f.target,f.message,f.traceInput,f.trace,f.evidence,forFinding.get(f.key)]);
}
// A type diagnostic can point to the argument while the flow proof points to
// the call. Share a reading only for the same complete path, outcome, and move.
function readings() {
  const aliases = new Map();
  const proofs = new Map();
  const items = [];
  for (const f of visible.slice().sort(compareReadings)) {
    if (f.trace?.length) {
      const signature = proofSignature(f);
      const prior = proofs.get(signature);
      if (prior && prior.rule !== f.rule && !prior.also?.some(other => other.rule === f.rule)) {
        (prior.also ??= []).push(f);
        aliases.set('f-'+f.index,'f-'+prior.index);
        continue;
      }
      proofs.set(signature,f);
    }
    items.push(f);
  }
  const members = Map.groupBy(visible,f => f.target);
  for (const t of targets) t.members = members.get(t.id) ?? [];
  const byIndex = new Map(visible.map(f => [f.index,f]));
  const byKey = new Map(visible.map(f => [f.key,f]));
  return {problems:items,aliases,byIndex,byKey};
}
const {problems,aliases,byIndex,byKey} = readings();
function cluster(c) {
  const members = c.indices.map(i => byIndex.get(i)).filter(Boolean);
  return el('article','',expand(clipped(c.root.name) + ' (' + members.length + ')',
    () => el('div','',pathLabel(c.root.path),relatedFindings(members)),false));
}

const suggestions = plan.advice;
const goals = Map.groupBy(suggestions, a => a.aims[0] ?? a.path ?? a.kind);
const sections = [
  [mainSection,'Findings',problems,finding],
  ['diffs','Patch',combined],
  ['targets','Affected code',targets,target],
  ['clusters','Related findings',data.clusters ?? [],cluster],
  ['advice','Suggestions',[...goals.values()],advice],
  ['audit','Closure audit',data.closures ?? [],c => el('article','',c.verdict,' ',pathLabel(c.path),el('code','',c.key))]
];
byId('plan').hidden = true;

function indexFiles() {
  const filesToFindings = new Map();
  for (const i of included) {
    const m = moves[i];
    for (const file of patches.get(m.patchId) ?? []) {
      const path = fileName(file);
      if (!filesToFindings.has(path)) filesToFindings.set(path,[]);
      filesToFindings.get(path).push(...m.aims,...m.clears);
    }
  }
  return filesToFindings;
}
const filesToFindings = indexFiles();

function searchEntry(item, section, index) {
  const row = {item, id:section+'-'+index, findings:[]};
  let text;
  if (item.rule) {
    row.id = 'f-' + item.index;
    text = [item.rule,item.message,item.path,item.source,item.traceInput,item.help,JSON.stringify(item.trace),
      JSON.stringify(item.evidence),JSON.stringify(item.witness)];
    row.findings = [item,...(item.also ?? [])];
    for (const other of item.also ?? []) text.push(other.rule,other.help,JSON.stringify(other.witness));
  } else if (item.members) {
    row.findings = item.members;
    text = [item.path,item.subject,...item.help,...item.members.map(f => f.rule+' '+f.message)];
  } else if (section === 'diffs') {
    text = [fileName(item),filePatch(item)];
    row.findings = (filesToFindings.get(fileName(item)) ?? []).map(key => byKey.get(key)).filter(Boolean);
  } else {
    text = [JSON.stringify(item)];
    if (section === 'advice') row.findings = item.flatMap(a => a.aims).map(key => byKey.get(key)).filter(Boolean);
    if (item.indices) row.findings = item.indices.map(i => byIndex.get(i)).filter(Boolean);
  }
  row.text = text.join(' ').toLowerCase();
  return row;
}

const nav = byId('sections');
const extra = el('div','panel');
const related = el('details','secondary menu',named(el('summary','',icon('menu')),'More views'),extra);
const q = byId('q');
const rule = byId('rule');
const lane = byId('lane');
const fix = byId('fix');
const fields = [q,rule,lane,fix];
const onlyMove = groups[0]?.[0]?.move;
const solo = problems.length === 1 && groups.length === 1 && groups[0].length === 1 &&
  movesForFinding(problems[0]).includes(onlyMove) && moves[onlyMove].patchId === plan.endstate.patchId;

function addTab(section, tab, size) {
  if (section === mainSection) nav.append(tab);
  else if (section === 'diffs') {
    if (!solo && (size > 0 || groups.length > 0)) nav.append(tab);
  } else if (size) extra.append(tab);
}

function catalog() {
  const entries = new Map();
  const routes = new Map();
  for (const [section,title,items,render] of sections) {
    const host = byId(section);
    host.replaceChildren();
    host.tabIndex = -1;
    host.setAttribute(ariaLabel,title);
    const number = el('span','total',items.length);
    const tab = link(section,el('span','',title),number);
    addTab(section,tab,items.length);
    const rows = items.map((item,i) => searchEntry(item,section,i));
    const view = {section,title,rows,render,host,tab,number};
    for (const row of rows) routes.set(row.id,{view,row});
    entries.set(section,view);
  }
  const diffsView = entries.get('diffs');
  for (const group of groups) for (const e of group) routes.set('m-'+e.move,{view:diffsView,row:null});
  return {entries,routes};
}
const {entries,routes} = catalog();

if (embedded) {
  const summary = byId('summary');
  const sectionsMenu = summary.querySelector('.panel');
  if (extra.childElementCount) {
    extra.className = 'view-links';
    sectionsMenu.prepend(extra);
    named(summary.querySelector('summary'),'More views and run details');
  }
  byId('utilities').before(nav);
} else if (extra.childElementCount) nav.append(related);
nav.hidden = nav.childElementCount === 1 && (!embedded || problems.length <= 1);
const rules = Array.from(new Set(visible.map(f => f.rule))).sort((a,b) => a.localeCompare(b));
for (const id of rules) rule.append(el('option','',id));
lane.hidden = new Set(visible.map(f => f.lane)).size < 2;
rule.hidden = rules.length < 2;
const aside = document.querySelector('aside');
const filters = byId('filters');
filters.hidden = problems.length < 2 && groups.length < 2 && combined.length < 2 && targets.length < 2;
aside.hidden = (embedded || nav.hidden) && filters.hidden;
document.body.classList.toggle('focused',problems.length <= 1 && aside.hidden);

// The frame shares the conversation's scroll. Keep a short index and one
// reading in the DOM at a time, with a stable place to return to.
const compactFilters = embedded && !filters.hidden;
const searchToggle = iconButton('search','Search and filter',() => toggleSearch(filters.hidden));
if (compactFilters) {
  searchToggle.setAttribute('aria-controls','filters');
  byId('utilities').prepend(searchToggle);
  toggleSearch(false);
}

function toggleSearch(open) {
  filters.hidden = !open;
  searchToggle.setAttribute(expanded,String(open));
  aside.hidden = (embedded || nav.hidden) && filters.hidden;
  if (open) q.focus({preventScroll:true});
}

const reader = entries.get(mainSection);
reader.current = location.hash.slice(1);
reader.reading = -1;
reader.listStart = 0;
reader.returnTo = '';
reader.all = false;

function directions(subject,previous,next) {
  function arrow(glyph,label,action) {
    const node = iconButton(glyph,label+' '+subject,action);
    node.disabled = !action;
    return node;
  }
  return {prev:arrow('left','Previous',previous), next:arrow('right','Next',next)};
}

function pager(label,previous,next) {
  const subject = reader.reading < 0 ? 'page' : 'finding';
  const position = el('span','position',label);
  position.setAttribute('aria-live','polite');
  const {prev,next:forward} = directions(subject,previous,next);
  const controls = el('div','pager',prev,position,forward);
  controls.setAttribute('role','group');
  controls.setAttribute(ariaLabel,reader.reading < 0 ? 'Pages' : 'Findings');
  return controls;
}

// Keep the exact expression that distinguishes two diagnostics on one line.
// Longer explanations and all proof data remain in the reading.
const trailingPeriod = /\.$/;
function issueText(f) {
  const subject = f.source.slice(...f.mark).trim();
  const names = {
    'unused-export':'Unused export',
    'unused-file':'Unused file',
    'non-null-assertion':'Non-null assertion',
    'type-assertion':'Unchecked cast',
    'unsafe-type-assertion':'Unsafe cast',
    'unsafe-any-leak':'Unchecked any',
    'unnecessary-condition':'Redundant check',
    'floating-promise':'Unhandled promise',
  };
  if (Object.hasOwn(names,f.rule) && subject) return [names[f.rule],subject];
  if (f.rule === 'redundant-array-pass') return [f.message,subject];
  const message = headline(f).split('; ')[0].replace(trailingPeriod,'');
  const title = message.charAt(0).toUpperCase()+message.slice(1);
  if (f.rule === 'cognitive-complexity') {
    const name = f.links.find(l => l.relation === 'on')?.root.name;
    return [title.replace('Cognitive complexity ','Complexity ').replace(' is over ',' · limit '),name];
  }
  return [title];
}

function groupTitle(label,priority) {
  const title = el('span','issue-title');
  for (const [i,part] of label.split('`').entries()) title.append(i%2 ? el('code','',part) : part);
  return el('div','issue-heading',badge(priority),title);
}

function overviewRow(entry, sharedFile) {
  const {f,row,code} = entry;
  const line = String(f.span.line);
  const snippet = el('code','sample',code);
  const where = el('span','issue-location');
  if (sharedFile) where.append(line);
  else where.append(el('bdi','issue-path',shortPath(f.path)),':'+line);
  const item = link(row.id,sharedFile ? where : snippet);
  item.className = sharedFile ? 'issue numbered' : 'issue';
  item.append(sharedFile ? snippet : where,icon('right'));
  const position = f.path+':'+line+':'+f.span.column;
  item.title = f.message+'\n'+position;
  item.setAttribute(ariaLabel,[f.priority,entry.label,code,position].join(' '));
  if (row.id === reader.returnTo) item.setAttribute('aria-current','true');
  return item;
}

// A page retains impact order. Only consecutive, matching labels share a heading.
function overviewGroups(rows) {
  const groups = [];
  let current = [];
  let previous;
  for (const row of rows) {
    const f = selectedReading(row);
    const [label,code] = issueText(f);
    const key = JSON.stringify([f.priority,f.rule,label]);
    if (previous !== key) {
      current = [];
      groups.push(current);
    }
    current.push({row,f,code,label});
    previous = code ? key : null;
  }
  return groups;
}

function overviewGroup(group) {
  const [{f,label,code}] = group;
  const title = groupTitle(label,f.priority);
  const shared = group.length > 1 && group.every(e => e.f.path === f.path);
  if (shared) title.append(el('bdi','issue-path',shortPath(f.path)));
  const block = el('div','issue-group',title);
  for (const entry of group) {
    const item = overviewRow(entry,shared);
    if (!code) {
      item.querySelector('.sample').replaceWith(title);
      item.classList.add('direct');
    }
    block.append(item);
  }
  return block;
}

function overview(start) {
  const {host,filtered} = reader;
  reader.listStart = start;
  const first = reader.all ? 0 : start;
  const end = reader.all ? filtered.length : Math.min(start+pageSize,filtered.length);
  const list = el('div',reader.all ? 'overview expanded' : 'overview');
  for (const group of overviewGroups(filtered.slice(first,end))) list.append(overviewGroup(group));
  host.replaceChildren(filterStrip(), list);
  if (filtered.length <= pageSize) return;
  const toggle = button(reader.all ? 'Use pages' : 'Show all',() => {
    reader.all = !reader.all;
    changePage(start);
  });
  const tools = el('div','browse',toggle);
  if (reader.all) list.before(tools);
  else {
    tools.append(pager((start+1)+'–'+end+' / '+filtered.length,
      start ? () => changePage(start-pageSize) : null,
      end < filtered.length ? () => changePage(end) : null));
    host.append(tools);
  }
}

function changePage(start) {
  overview(start);
  const first = reader.host.querySelector('.issue');
  first.focus({preventScroll:true});
  feedback.textContent = reader.all ? 'All findings' : 'Page '+(start/pageSize+1)+' of '+Math.ceil(reader.filtered.length/pageSize);
  window.scrollTo(0,0);
}

function showIndex() {
  reader.current = mainSection;
  draw(reader.current);
  const last = reader.host.querySelector('.issue[aria-current]');
  (last ?? reader.host).focus({preventScroll:true});
  if (reader.all && last) last.scrollIntoView({block:'nearest'});
  else window.scrollTo(0,0);
}

function readFinding(index) {
  const {host,filtered} = reader;
  const row = filtered[index];
  const f = selectedReading(row);
  reader.reading = index;
  reader.listStart = Math.floor(index/pageSize)*pageSize;
  reader.returnTo = row.id;
  reader.current = row.id;
  const back = button(el('span','',fields.some(field => field.value) || reader.priority ? 'Results' : 'All findings'),showIndex);
  back.prepend(icon('list'));
  back.className = 'back';
  const bar = el('div','reader-bar',back);
  if (filtered.length>1) bar.append(pager((index+1)+' / '+filtered.length,
    index ? () => stepFinding(index-1) : null,
    index+1<filtered.length ? () => stepFinding(index+1) : null));
  const card = finding(f,true);
  card.id = row.id;
  card.tabIndex = -1;
  aside.hidden = true;
  nav.hidden = true;
  searchToggle.hidden = true;
  byId('utilities').before(bar);
  host.replaceChildren(card);
}

function stepFinding(index) {
  const forward = index > reader.reading;
  lazy.disconnect();
  pending.clear();
  document.querySelector('.reader-bar')?.remove();
  readFinding(index);
  const f = selectedReading(reader.filtered[index]);
  feedback.textContent = 'Finding '+(index+1)+' of '+reader.filtered.length+'. '+headline(f);
  const action = document.querySelector(forward ? '.pager button:last-child' : '.pager button:first-child');
  const selected = action?.disabled ? document.querySelector('.pager button:enabled') : action;
  selected?.focus({preventScroll:true});
  window.scrollTo(0,0);
}

document.addEventListener('keydown', event => {
  if (!embedded || reader.host.hidden || event.defaultPrevented) return;
  if (event.altKey || event.metaKey || event.ctrlKey || event.shiftKey) return;
  if (!(event.target instanceof Element) || event.target.closest('input,textarea,select,dialog,.trace,.menu,.switch')) return;
  if (document.querySelector('.menu[open],dialog[open]')) return;
  if (event.key === 'Escape' && reader.reading>=0) {
    event.preventDefault();
    showIndex();
    return;
  }
  const action = event.key === 'ArrowLeft' ? 'first-child' : event.key === 'ArrowRight' ? 'last-child' : null;
  if (!action) return;
  const target = document.querySelector('.pager button:'+action);
  if (!target || target.disabled) return;
  event.preventDefault();
  target.click();
});

reader.priority = '';
const presentPriorities = new Set(reader.rows.flatMap(row => row.findings.map(f => f.priority)));
function isInPatch(f) {
  return inPatchIdx.has(f.index) || inPatchFallback.has(f.key);
}
function hasProposedChange(f) {
  return isInPatch(f) || (forFindingIndex.get(f.index)?.length ?? 0) > 0 || (forFinding.get(f.key)?.length ?? 0) > 0;
}
const inPatchRowCount = reader.rows.filter(row => row.findings.some(isInPatch)).length;
const proposedRowCount = reader.rows.filter(row => row.findings.some(hasProposedChange)).length;
const inPatchOpt = fix.querySelector('option[value="in-patch"]');
const proposedOpt = fix.querySelector('option[value="proposed"]');
if (inPatchOpt) {
  inPatchOpt.textContent = 'In patch (' + inPatchRowCount + ')';
  inPatchOpt.hidden = inPatchRowCount === 0;
}
if (proposedOpt) proposedOpt.textContent = 'Has proposed change (' + proposedRowCount + ')';
fix.hidden = proposedRowCount === 0;
byId('options').hidden = lane.hidden && rule.hidden && fix.hidden;

function matching(row, term) {
  if (term && !row.text.includes(term)) return false;
  if (!reader.priority && !rule.value && !lane.value && !fix.value) return true;
  return row.findings.some(inScope);
}

function inScope(f) {
  return (!reader.priority || reader.priority === f.priority) &&
    (!rule.value || rule.value === f.rule) &&
    (!lane.value || lane.value === f.lane) &&
    (!fix.value || (fix.value === 'in-patch' ? isInPatch(f) : hasProposedChange(f)));
}

function filterStrip() {
  const strip = el('div', 'filter-strip');
  strip.setAttribute('role', 'group');
  strip.setAttribute(ariaLabel, 'Filter findings by priority');
  const term = q.value.trim().toLowerCase();
  const baseRows = reader.rows.filter(row => {
    if (term && !row.text.includes(term)) return false;
    return row.findings.some(f => (!rule.value || rule.value === f.rule) &&
      (!lane.value || lane.value === f.lane) &&
      (!fix.value || (fix.value === 'in-patch' ? isInPatch(f) : hasProposedChange(f))));
  });
  function addPill(label, value, n, extraClass = '') {
    const pill = button(el('span', '', label), () => {
      reader.priority = value && reader.priority === value ? '' : value;
      filter();
    });
    pill.type = 'button';
    pill.className = 'pill' + (extraClass ? ' ' + extraClass : '') + (n === 0 ? ' pill-empty' : '');
    pill.dataset.priority = value.length ? value : 'all';
    if (n != null) pill.append(el('span', 'pill-count', n));
    pressed(pill, reader.priority === value);
    strip.append(pill);
  }
  addPill('All', '', null);
  for (const p of ['P1', 'P2', 'P3', 'P4']) {
    if (!presentPriorities.has(p)) continue;
    const n = baseRows.filter(row => row.findings.some(f => f.priority === p &&
      (!rule.value || rule.value === f.rule) &&
      (!lane.value || lane.value === f.lane) &&
      (!fix.value || (fix.value === 'in-patch' ? isInPatch(f) : hasProposedChange(f))))).length;
    addPill(p, p, n, p);
  }
  return strip;
}

function selectedReading(row) {
  if (!row.item.also || inScope(row.item)) return row.item;
  const selected = row.findings.find(inScope);
  return {...selected, also:row.findings.filter(f => f !== selected)};
}

function emptyState() {
  const files = data.files;
  const partial = files.unparsed > 0 || files.skipped.length > 0;
  let title = 'No files analyzed';
  if (data.summary.total) title = 'No findings in this view';
  else if (files.analyzed) title = partial ? 'No findings in the files checked' : 'No findings';
  const box = el('article','',el('h2','',title));
  if (files.analyzed) box.append(el('p','',count(files.analyzed,'file')+' analyzed'));
  if (files.unparsed) box.append(el('p','',count(files.unparsed,'file')+' could not be parsed'));
  if (files.skipped.length) {
    box.append(el('p','',count(files.skipped.length,'file')+' skipped'));
    box.append(expand('Skipped paths (' + files.skipped.length + ')', () => {
      const list = el('div', 'evidence');
      for (const p of files.skipped) list.append(el('p', '', el('code', '', p)));
      return list;
    }, false));
  }
  return box;
}

function deferredFiles() {
  const pending = new Map();
  const lazy = new IntersectionObserver(records => {
    for (const entry of records) {
      if (entry.isIntersecting) mount(entry.target);
    }
  },{rootMargin:'360px 0px'});
  function defer(slot,height,render) {
    slot.style.minHeight = height+'px';
    pending.set(slot,render);
    lazy.observe(slot);
  }
  function mount(slot) {
    const render = pending.get(slot);
    if (!render) return;
    lazy.unobserve(slot);
    pending.delete(slot);
    slot.style.minHeight = '';
    if (slot.isConnected) render();
  }

  return {lazy,pending,defer,mount};
}
const {lazy,pending,defer,mount} = deferredFiles();

function fileIndexRow(file, idx, patch) {
  const name = fileName(file);
  const tag = !file.path ? 'D' : !file.oldPath ? 'A' : file.renamedFrom ? 'R' : 'M';
  const jump = el(
    'button',
    'file-index-item',
    el('span','file-status file-status-'+tag.toLowerCase(),tag),
    el('bdi','file-index-path',shortPath(name)),
    stats(file),
  );
  jump.type = 'button';
  jump.title = name;
  jump.onclick = () => {
    const slot = patch.querySelector('.file[data-file-index="'+idx+'"]');
    if (!slot) return;
    mount(slot);
    const body = slot.querySelector('.changes');
    if (body?.hidden) slot.querySelector('.file-fold')?.click();
    slot.scrollIntoView({behavior:'smooth',block:'start'});
  };
  return jump;
}

const includedMoves = (() => {
  const order = [];
  const seen = new Set();
  for (const group of groups) {
    for (const e of group) {
      if (included.has(e.move) && !seen.has(e.move)) {
        seen.add(e.move);
        order.push(e.move);
      }
    }
  }
  for (const id of included) {
    if (!seen.has(id)) order.push(id);
  }
  return order;
})();
reader.selectedMoves = new Set(includedMoves);

const fullHunkHeader = /^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@(.*)$/;

const hunkOps = {
  range(start, n) {
    return n === 1 ? String(start) : start + ',' + n;
  },
  append(map, key, items) {
    const list = map.get(key) ?? [];
    list.push(...items);
    map.set(key, list);
  },
  parse(text) {
    const lines = (text.endsWith('\n') ? text.slice(0, -1) : text).split('\n');
    const match = lines[0]?.match(fullHunkHeader);
    if (!match) return null;
    const oldStart = Number(match[1]);
    const orig = new Map(), deleted = new Set(), insertBefore = new Map(), replaceAfter = new Map();
    let oldLine = oldStart, lastDeleted = null, lastEntry = null;
    for (const raw of lines.slice(1)) {
      if (raw.startsWith('\\')) { if (lastEntry) lastEntry.noNl = raw; continue; }
      const entry = {text: raw.slice(1), noNl: ''};
      lastEntry = entry;
      if (raw[0] === '+') {
        hunkOps.append(lastDeleted == null ? insertBefore : replaceAfter, lastDeleted ?? oldLine, [entry]);
        continue;
      }
      orig.set(oldLine, entry);
      lastDeleted = raw[0] === '-' ? oldLine : null;
      if (raw[0] === '-') deleted.add(oldLine);
      oldLine++;
    }
    return {
      text, oldStart, oldCount: match[2] == null ? 1 : Number(match[2]),
      newStart: Number(match[3]), newCount: match[4] == null ? 1 : Number(match[4]),
      suffix: match[5] ?? '', body: lines.slice(1).join('\n'), orig, deleted, insertBefore, replaceAfter,
    };
  },
  mergeInto(target, seenMap, entries) {
    for (const [k, v] of entries) {
      const sig = JSON.stringify(v);
      const seen = seenMap.get(k) ?? new Set();
      seenMap.set(k, seen);
      if (seen.has(sig)) continue;
      seen.add(sig);
      hunkOps.append(target, k, v);
    }
  },
  collect(cluster) {
    const orig = new Map(), deleted = new Set(), insertBefore = new Map(), replaceAfter = new Map();
    const seenIns = new Map(), seenRep = new Map();
    let minOld = Infinity, maxOld = 0;
    for (const h of cluster) {
      if (h.oldCount > 0) { minOld = Math.min(minOld, h.oldStart); maxOld = Math.max(maxOld, h.oldStart + h.oldCount - 1); }
      for (const [k, v] of h.orig) if (!orig.has(k)) orig.set(k, v);
      for (const k of h.deleted) deleted.add(k);
      hunkOps.mergeInto(insertBefore, seenIns, h.insertBefore);
      hunkOps.mergeInto(replaceAfter, seenRep, h.replaceAfter);
    }
    return {minOld, maxOld, orig, deleted, insertBefore, replaceAfter};
  },
  emit(s, delta) {
    const out = [];
    let oldCount = 0, newCount = 0;
    const push = (sign, entry) => { out.push(sign + entry.text); if (entry.noNl) out.push(entry.noNl); };
    for (let line = s.minOld; line <= s.maxOld + 1; line++) {
      for (const ins of s.insertBefore.get(line) ?? []) { push('+', ins); newCount++; }
      const baseLine = line <= s.maxOld ? s.orig.get(line) : null;
      if (!baseLine) continue;
      oldCount++;
      if (!s.deleted.has(line)) { push(' ', baseLine); newCount++; continue; }
      push('-', baseLine);
      for (const rep of s.replaceAfter.get(line) ?? []) { push('+', rep); newCount++; }
    }
    const newStart = newCount === 0 ? Math.max(0, s.minOld + delta - 1) : s.minOld + delta;
    return {
      text: '@@ -' + hunkOps.range(s.minOld, oldCount) + ' +' + hunkOps.range(newStart, newCount) + ' @@\n' + out.join('\n') + '\n',
      delta: delta + (newCount - oldCount),
    };
  },
  mergeCluster(cluster, delta) {
    if (cluster.length === 1) {
      const h = cluster[0];
      const baseStart = h.oldCount === 0 ? h.newStart : h.oldStart;
      const newStart = h.newCount === 0 ? Math.max(0, h.oldStart + delta - 1) : baseStart + delta;
      return {
        text: '@@ -' + hunkOps.range(h.oldStart, h.oldCount) + ' +' + hunkOps.range(newStart, h.newCount) + ' @@' + h.suffix + '\n' + h.body + '\n',
        delta: delta + h.newCount - h.oldCount,
      };
    }
    const s = hunkOps.collect(cluster);
    return Number.isFinite(s.minOld) ? hunkOps.emit(s, delta) : {text: cluster[0].text, delta};
  },
};

function mergeFileDiffs(fileEntries) {
  if (fileEntries.length === 1) return fileEntries[0];
  const base = fileEntries[0];
  if (!base.oldPath || !base.path || fileEntries.some(f => f.header !== base.header)) return base;
  const parsed = [];
  for (const h of new Set(fileEntries.flatMap(e => e.hunks))) {
    const p = hunkOps.parse(h);
    if (p) parsed.push(p);
  }
  if (!parsed.length) return base;
  parsed.sort((a, b) => a.oldStart - b.oldStart || a.oldCount - b.oldCount);
  const clusters = [];
  for (const h of parsed) {
    const prev = clusters.at(-1);
    const overlaps = prev && h.oldStart < Math.max(...prev.map(x => x.oldStart + Math.max(x.oldCount, 1)));
    if (overlaps) prev.push(h); else clusters.push([h]);
  }
  let delta = 0;
  const hunks = clusters.map(cluster => {
    const merged = hunkOps.mergeCluster(cluster, delta);
    delta = merged.delta;
    return merged.text;
  });
  return {...base, hunks};
}

function composeSelectedFiles(selectedSet) {
  if (!includedMoves.length || selectedSet.size === includedMoves.length) return combined;
  if (!selectedSet.size) return [];
  const byFile = new Map();
  for (const id of includedMoves) {
    if (!selectedSet.has(id)) continue;
    for (const file of patches.get(moves[id]?.patchId) ?? []) {
      const key = fileName(file);
      const list = byFile.get(key);
      if (list) list.push(file);
      else byFile.set(key, [file]);
    }
  }
  return [...byFile.values()].map(mergeFileDiffs);
}

function filesTotals(files) {
  return files.reduce((acc, f) => {
    const c = hunkCounts(f);
    return {plus: acc.plus + c.plus, minus: acc.minus + c.minus};
  }, {plus: 0, minus: 0});
}

function renderDiffSlots(shown, opts) {
  const {list, indexSlot, patch, single, setAllSelected} = opts;
  for (const slot of list.children) {
    lazy.unobserve(slot);
    pending.delete(slot);
  }
  list.replaceChildren();
  indexSlot.replaceChildren();
  if (!shown.length) {
    if (includedMoves.length && reader.selectedMoves.size === 0) {
      const reselect = button('Restore verified patch', () => setAllSelected(true));
      reselect.type = 'button';
      reselect.className = 'picker-action';
      list.append(el('div', 'picker-empty', el('p', 'muted', 'No refactors selected.'), reselect));
    } else if (includedMoves.length === 0 && groups.length > 0) {
      list.append(el('p', 'muted', 'No verified patch selected. Inspect alternatives below.'));
    } else {
      list.append(el('p', 'muted', 'No matching file diffs.'));
    }
    return;
  }
  if (shown.length > 6) {
    indexSlot.append(el('div', 'file-index', ...shown.map((file, idx) => fileIndexRow(file, idx, patch))));
  }
  for (const [idx, file] of shown.entries()) {
    const slot = el('div', 'file');
    slot.dataset.fileIndex = String(idx);
    const drawFile = () => slot.append(diff(file, {
      single,
      original: file,
      inline: false,
      multiple: shown.length > 1,
      collapsible: shown.length > 1,
    }));
    list.append(slot);
    if (shown.length > 6) {
      const lines = file.hunks.reduce((n, h) => n + (h.match(/\n/g)?.length ?? 0), 0);
      defer(slot, 80 + lines * 23, drawFile);
    } else drawFile();
  }
}

function combinedReview(rows) {
  const box = el('div', 'combined');
  const filtering = Boolean(reader.priority) || fields.some(field => field.value.trim());
  const allowedNames = filtering ? new Set(rows.map(r => fileName(r.item))) : null;
  let single = true;
  let allCollapsed = false;
  let currentExport = [];

  const patchBytes = () => currentExport.map(filePatch).join('');
  const list = el('div', 'files');
  const indexSlot = el('div', 'file-index-slot');
  const split = iconButton('diffs', 'Before / After', () => { single = false; refreshDiffs(); });
  const unified = iconButton('unified', 'Unified', () => { single = true; refreshDiffs(); });
  const modes = el('div', 'switch', unified, split);
  modes.setAttribute('role', 'group');
  modes.setAttribute(ariaLabel, 'Diff layout');

  const toggleAll = button('Collapse all', () => {
    allCollapsed = !allCollapsed;
    toggleAll.textContent = allCollapsed ? 'Expand all' : 'Collapse all';
    for (const slot of patch.querySelectorAll('.file')) {
      if (!allCollapsed) mount(slot);
      const body = slot.querySelector('.changes');
      const fold = slot.querySelector('.file-fold');
      if (body && fold) {
        body.hidden = allCollapsed;
        fold.textContent = allCollapsed ? 'Expand' : 'Collapse';
        fold.setAttribute(expanded, String(!allCollapsed));
      }
    }
  });
  toggleAll.className = 'quiet';

  const copy = copyButton('Copy full patch', patchBytes, 'copy', 'Copy patch');
  copy.className = 'copy';
  copy.dataset.action = 'copy-patch';

  const downloadLabel = el('span', 'btn-label', 'Download patch');
  const download = button(icon('download'), () => savePatch(patchBytes(), 'slopzero-fixes.patch'));
  download.append(downloadLabel);
  named(download, 'Download patch');
  download.className = 'patch-primary';
  download.dataset.action = 'download-patch';

  const summaryLine = el('div', 'patch-summary');
  summaryLine.setAttribute('role', 'status');
  summaryLine.setAttribute('aria-live', 'polite');

  const restoreBtn = button('Restore verified patch', () => setAllSelected(true));
  restoreBtn.type = 'button';
  restoreBtn.className = 'picker-action patch-restore-btn';
  restoreBtn.dataset.action = 'restore-verified';

  const previewBar = el('div', 'patch-preview-bar',
    el('span', 'patch-preview-badge', 'Preview · selection changed'),
    restoreBtn,
  );
  previewBar.hidden = true;

  const barInfo = el('div', 'patch-bar-info', summaryLine, previewBar);
  const barActions = el('div', 'patch-bar-actions', download, copy, modes, toggleAll);
  const patchBar = el('div', 'patch-bar', barInfo, barActions);
  const cycleSlot = el('div', 'diffs-cycle-slot');
  cycleSlot.hidden = true;
  const patch = el('div', 'patch', indexSlot, list);
  const checkboxes = new Map();

  function setAllSelected(on) {
    reader.selectedMoves.clear();
    if (on) for (const id of includedMoves) reader.selectedMoves.add(id);
    for (const [id, cb] of checkboxes) cb.checked = reader.selectedMoves.has(id);
    refreshDiffs();
    feedback.textContent = on ? 'Restored verified patch' : 'No refactors selected';
  }

  const editSel = includedMoves.length > 0
    ? archMapOps.buildEditSelection(checkboxes, setAllSelected, () => refreshDiffs())
    : null;
  const alternatives = archMapOps.buildAlternatives();

  function refreshDiffs() {
    const verified = !includedMoves.length || archMapOps.isVerifiedSelection(reader.selectedMoves);
    const baseFiles = includedMoves.length ? composeSelectedFiles(reader.selectedMoves) : combined;
    const shown = allowedNames ? baseFiles.filter(f => allowedNames.has(fileName(f))) : baseFiles;
    currentExport = verified ? combined : baseFiles;

    const sim = archMapOps.syncPatchHeader({
      summaryLine, previewBar, cycleSlot, download, downloadLabel, copy,
      shown, currentExport, editCountNode: editSel?.editCountNode,
    });
    const diffsEntry = entries.get('diffs');
    if (diffsEntry) {
      diffsEntry.number.textContent = combined.length || shown.length
        ? count(shown.length, 'file')
        : count(archMapOps.alternativeEntries().length, 'alternative');
    }

    pressed(split, !single);
    pressed(unified, single);
    copy.disabled = currentExport.length === 0;
    download.disabled = currentExport.length === 0;
    toggleAll.hidden = shown.length <= 1;
    allCollapsed = false;
    toggleAll.textContent = 'Collapse all';
    renderDiffSlots(shown, {list, indexSlot, patch, single, setAllSelected});
    return sim;
  }

  if (!plan.endstate.zero_regressions) box.append(el('p', 'muted', 'Regressions remain'));
  box.append(patchBar);
  if (editSel) box.append(editSel.disclosure);
  box.append(cycleSlot, patch);
  if (alternatives) box.append(alternatives);
  refreshDiffs();
  return box;
}

function appendRows(view,from,to) {
  const list = document.createDocumentFragment();
  for (let i=from; i<to; i++) {
    const row = view.filtered[i];
    const arg = i === 0 && view.section === mainSection;
    const card = view.render(view.section === mainSection ? selectedReading(row) : row.item,arg);
    card.id = row.id;
    card.tabIndex = -1;
    list.append(card);
  }
  return list;
}

// Direct links and history restore only need the matching slice of the selected list.
const paging = new IntersectionObserver(records => {
  for (const {target,isIntersecting,boundingClientRect} of records) {
    if (isIntersecting && boundingClientRect.top >= 0 && target.isConnected) target.loadMore();
  }
},{rootMargin:'0px 0px 160px'});
function page(view,first,last) {
  const {list:host,filtered} = view;
  view.first = first;
  view.last = last;
  if (first) {
    const previous = button('Show earlier',() => {
      const start = Math.max(0,view.first-pageSize);
      previous.after(appendRows(view,start,view.first));
      view.first = start;
      if (!start) previous.remove();
      jump(byId(filtered[start].id));
    });
    host.append(previous);
  }
  host.append(appendRows(view,first,last));
  if (last === filtered.length) return;
  const more = button('Show more',() => {
    const start = view.last;
    more.loadMore();
    jump(byId(filtered[start].id));
  });
  more.className = 'more';
  more.loadMore = () => {
    const end = Math.min(filtered.length,view.last+pageSize);
    more.before(appendRows(view,view.last,end));
    view.last = end;
    if (view.last === filtered.length) {
      paging.unobserve(more);
      more.remove();
    }
  };
  host.append(more);
  if (!embedded) paging.observe(more);
}

function render(view,id,range) {
  const {section,filtered,host} = view;
  host.replaceChildren();
  if (section === 'diffs' && (combined.length > 0 || groups.length > 0)) {
    host.append(combinedReview(filtered));
    return;
  }
  if (!view.rows.length) {
    host.append(emptyState());
    return;
  }
  if (!filtered.length) {
    if (view === reader && problems.length > 1) host.append(filterStrip());
    host.append(el('p','muted','No matches.'),button('Clear filters',reset));
    return;
  }
  archMapOps.renderViewBody(view,id,range);
}

// Combined-patch links resolve to the single move when there is only one representation.
function destination() {
  const id = embedded ? reader.current : location.hash.slice(1);
  if (solo && (id === 'plan' || id === 'diffs')) return 'm-'+onlyMove;
  if (!solo && id === 'plan') return 'diffs';
  return aliases.get(id) ?? id;
}
function viewFor(id) {
  if (solo && id === 'm-'+onlyMove) return entries.get(mainSection);
  if (!solo && id === 'plan') return entries.get('diffs');
  return routes.get(id)?.view ?? entries.get(id) ?? entries.get(mainSection);
}

function updateViewEntry(view, opts) {
  const {host,section,rows,tab} = view;
  const {filtering, term, active} = opts;
  view.filtered = filtering ? rows.filter(row => matching(row,term)) : rows;
  const total = view.filtered.reduce((sum,row) => sum + (Array.isArray(row.item) ? row.item.length : 1),0);
  if (section === 'diffs') {
    if (includedMoves.length && !archMapOps.isVerifiedSelection(reader.selectedMoves)) {
      const selectedFiles = composeSelectedFiles(reader.selectedMoves);
      const shownCount = filtering ? selectedFiles.filter(f => view.filtered.some(r => fileName(r.item) === fileName(f))).length : selectedFiles.length;
      view.number.textContent = count(shownCount,'file');
    } else if (combined.length > 0) {
      view.number.textContent = count(total,'file');
    } else {
      view.number.textContent = count(archMapOps.alternativeEntries().length,'alternative');
    }
  } else {
    view.number.textContent = total;
  }
  tab.setAttribute('aria-current',view === active ? 'page' : 'false');
  host.hidden = view !== active;
  host.replaceChildren();
}

function draw(id,saved) {
  reader.reading = -1;
  document.querySelector('.reader-bar')?.remove();
  nav.hidden = nav.childElementCount === 1 && (!embedded || problems.length <= 1);
  aside.hidden = (embedded || nav.hidden) && filters.hidden;
  searchToggle.hidden = false;
  lazy.disconnect();
  pending.clear();
  paging.disconnect();
  const term = q.value.trim().toLowerCase();
  const active = viewFor(id);
  document.body.dataset.view = active.section;
  const filtering = Boolean(reader.priority) || fields.some(field => field.value.trim());
  byId('reset').hidden = !filtering;
  searchToggle.classList.toggle('applied',filtering);
  byId('options').classList.toggle('applied',fields.slice(1).some(field => field.value));
  for (const view of entries.values()) updateViewEntry(view, {filtering, term, active});
  if (extra.contains(active.tab)) {
    related.firstElementChild.replaceChildren(el('span','',active.title),icon('menu'));
  } else related.firstElementChild.replaceChildren(icon('menu'));
  render(active,id,saved?.range);
}

function jump(node) {
  if (node.matches('.editable .action')) node = node.firstElementChild;
  node.focus({preventScroll:true});
  if (embedded || node.matches('section,main') || solo) window.scrollTo(0,0);
  else node.scrollIntoView({block:'start'});
}

function reveal(id) {
  const view = viewFor(id);
  if (!routes.has(id)) return view.host;
  if (!document.getElementById(id)) render(view,id);
  const row = document.getElementById(id);
  if (!row) return view.host;
  let ancestor = row.parentElement?.closest('details');
  while (ancestor) {
    ancestor.open = true;
    ancestor = ancestor.parentElement?.closest('details');
  }
  const details = row.matches('details') ? row : row.querySelector(':scope > details');
  if (details) {
    details.open = true;
    if (details.ontoggle) details.ontoggle();
  }
  return row;
}

function state() {
  const {first,last} = viewFor(destination());
  return {values:fields.map(field => field.value),priority:reader.priority,range:last == null ? null : [first,last],
    scroll:window.scrollY,focus:document.activeElement?.closest('main [id], input, select')?.id,
    open:[...document.querySelectorAll('main details')].filter(n => n.open).map(n => n.id || n.closest('article')?.id).filter(Boolean)};
}

function navigate(id) {
  if (embedded) reader.current = id;
  else {
    history.replaceState(state(),'');
    history.pushState(null,'','#'+id);
  }
  id = destination();
  const route = routes.get(id);
  if (route?.row && !route.view.filtered.includes(route.row)) {
    for (const field of fields) field.value = '';
    reader.priority = '';
    reader.listStart = 0;
  }
  draw(id);
  jump(reveal(id));
}

function filter() {
  reader.listStart = 0;
  reader.returnTo = '';
  const active = viewFor(destination());
  if (embedded) reader.current = active.section;
  else if (routes.has(destination())) history.pushState(null,'','#'+active.section);
  draw(active.section);
  window.scrollTo(0,0);
  if (!embedded) history.replaceState(state(),'');
  feedback.textContent = active.filtered.length+' results';
}

function reset() {
  for (const field of fields) field.value = '';
  reader.priority = '';
  filter();
  if (!filters.hidden) q.focus();
}

function restore() {
  const saved = embedded ? null : history.state;
  const id = destination();
  fields.forEach((field,i) => { field.value = saved?.values?.[i] ?? ''; });
  reader.priority = typeof saved?.priority === 'string' ? saved.priority : '';
  draw(id,saved);
  const row = reveal(id);
  if (saved) {
    for (const open of saved.open) if (routes.has(open)) reveal(open);
    (document.getElementById(saved.focus) ?? row).focus({preventScroll:true});
    window.scrollTo(0,saved.scroll);
  } else if (id) jump(row);
}

for (const field of fields) field.oninput = filter;
byId('reset').onclick = reset;
document.addEventListener('click',event => {
  if (isStudyReport) return;
  const anchor = event.target instanceof Element && event.target.closest('a');
  const modified = event.ctrlKey || event.metaKey || event.shiftKey;
  if (anchor && anchor.hash && !modified) {
    event.preventDefault();
    navigate(anchor.hash.slice(1));
  }
});
window.addEventListener('beforeprint',() => {
  for (const slot of pending.keys()) mount(slot);
});
if (!embedded && !isStudyReport) {
  history.scrollRestoration = 'manual';
  window.addEventListener('popstate',restore);
}

const archMapOps = {
  CYCLE_RULES: new Set(['module-cycle', 'circular-dependency']),
  HOTSPOT_RULES: new Set(['god-module', 'hub-module', 'low-cohesion-module', 'layer-inversion', 'tangle']),
  ROLE_RANK: {cycle: 4, hotspot: 3, cluster: 2, target: 1, more: 0},
  ROLE_LABELS: {cycle: 'Cycle', hotspot: 'Hotspot', cluster: 'Cluster', target: 'Target'},
  IMPORT_NOTE: /(?:^|:\s*)imports\s+(\S+)$/,
  BYPASS_NOTE: /\bto `([^`]+)`/,
  MAX_NODES: 16,
  NODE_H: 30,
  svgEl(tag, attrs) {
    const node = document.createElementNS(svgNS, tag);
    for (const [k, v] of Object.entries(attrs)) node.setAttribute(k, String(v));
    return node;
  },
  nodeLabel(path) {
    const label = shortPath(path);
    return label.length <= 20 ? label : label.slice(0, 8) + '…' + label.slice(-11);
  },
  nodeWidth(label) {
    return Math.max(84, Math.min(188, Math.round(label.length * 7.6 + 24)));
  },
  routeForPath(path, excludeId) {
    const own = problems.find(f => f.path === path && routes.has('f-' + f.index) && 'f-' + f.index !== excludeId);
    if (own) return 'f-' + own.index;
    const anyFinding = problems.find(f => f.path === path && routes.has('f-' + f.index));
    if (anyFinding) return 'f-' + anyFinding.index;
    const targetRow = entries.get('targets')?.rows.find(row => row.item.path === path);
    if (targetRow && routes.has(targetRow.id)) return targetRow.id;
    return excludeId && routes.has(excludeId) ? excludeId : null;
  },
  witnessEdges(f) {
    const edges = [];
    for (const w of f.witness ?? []) {
      const m = w.note?.match(archMapOps.IMPORT_NOTE);
      if (!w.path || !m) continue;
      edges.push({
        from: w.path,
        to: m[1],
        kind: 'cycle',
        label: shortPath(w.path) + ':' + w.span.line + ' → ' + shortPath(m[1]),
      });
    }
    return edges;
  },
  cyclePathsFromMessage(f) {
    if (!archMapOps.CYCLE_RULES.has(f.rule)) return [];
    const sep = f.message.indexOf(': ');
    if (sep < 0) return [];
    return f.message.slice(sep + 2).split(', ').map(s => s.trim()).filter(Boolean);
  },
  capNodes(rawNodes, rawEdges) {
    if (rawNodes.length <= archMapOps.MAX_NODES) {
      return {nodes: rawNodes, edges: rawEdges, overflow: []};
    }
    const kept = rawNodes.slice(0, archMapOps.MAX_NODES - 1);
    const overflow = rawNodes.slice(archMapOps.MAX_NODES - 1);
    const keptIds = new Set(kept.map(n => n.id));
    kept.push({
      id: '__more__',
      label: '+' + overflow.length + ' more',
      role: 'more',
      routeId: null,
      fullTitle: overflow.map(n => n.id).join(', '),
    });
    const edges = rawEdges.filter(e => keptIds.has(e.from) && keptIds.has(e.to));
    return {nodes: kept, edges, overflow};
  },
  parseCycleFinding(f) {
    const isCycle = archMapOps.CYCLE_RULES.has(f.rule) || f.rule === 'tangle';
    if (!isCycle) return null;
    const edges = archMapOps.witnessEdges(f);
    const seen = new Set();
    const order = [];
    const push = p => { if (p && !seen.has(p)) { seen.add(p); order.push(p); } };
    for (const e of edges) { push(e.from); push(e.to); }
    for (const p of archMapOps.cyclePathsFromMessage(f)) push(p);
    push(f.path);
    if (order.length < 2 && !edges.some(e => e.from === e.to)) return null;
    const excludeId = 'f-' + f.index;
    const rawNodes = order.map(path => ({
      id: path,
      label: archMapOps.nodeLabel(path),
      role: 'cycle',
      routeId: archMapOps.routeForPath(path, excludeId),
      fullTitle: path,
    }));
    const capped = archMapOps.capNodes(rawNodes, edges);
    return {...capped, totalModules: order.length};
  },
  recordRoleNode(map, path, role) {
    if (!path) return;
    const prev = map.get(path);
    if (prev) {
      if (archMapOps.ROLE_RANK[role] > archMapOps.ROLE_RANK[prev.role]) prev.role = role;
      return;
    }
    map.set(path, {
      id: path,
      label: archMapOps.nodeLabel(path),
      role,
      routeId: archMapOps.routeForPath(path, null),
      fullTitle: path,
    });
  },
  recordUniqueEdge(edges, edgeKeys, edge) {
    const key = edge.from + '\0' + edge.to + '\0' + edge.kind;
    if (edgeKeys.has(key)) return;
    edgeKeys.add(key);
    edges.push(edge);
  },
  collectFindingIntoMap(f, nodeMap, edges, edgeKeys) {
    if (archMapOps.CYCLE_RULES.has(f.rule) || f.rule === 'tangle') {
      for (const e of archMapOps.witnessEdges(f)) {
        archMapOps.recordRoleNode(nodeMap, e.from, 'cycle');
        archMapOps.recordRoleNode(nodeMap, e.to, 'cycle');
        archMapOps.recordUniqueEdge(edges, edgeKeys, e);
      }
      for (const p of archMapOps.cyclePathsFromMessage(f)) archMapOps.recordRoleNode(nodeMap, p, 'cycle');
      archMapOps.recordRoleNode(nodeMap, f.path, 'cycle');
      return;
    }
    if (!archMapOps.HOTSPOT_RULES.has(f.rule)) return;
    archMapOps.recordRoleNode(nodeMap, f.path, 'hotspot');
    const target = f.message.match(archMapOps.BYPASS_NOTE)?.[1];
    if (!target) return;
    archMapOps.recordRoleNode(nodeMap, target, 'target');
    archMapOps.recordUniqueEdge(edges, edgeKeys, {
      from: f.path, to: target, kind: 'inversion',
      label: shortPath(f.path) + ' → ' + shortPath(target),
    });
  },
  collectOverviewData() {
    const nodeMap = new Map();
    const edges = [];
    const edgeKeys = new Set();
    for (const f of visible) archMapOps.collectFindingIntoMap(f, nodeMap, edges, edgeKeys);
    for (const c of data.clusters ?? []) {
      const rootPath = c.root?.path;
      if (!rootPath) continue;
      archMapOps.recordRoleNode(nodeMap, rootPath, 'cluster');
      for (const idx of c.indices ?? []) {
        const member = byIndex.get(idx);
        if (!member || member.path === rootPath) continue;
        archMapOps.recordRoleNode(nodeMap, member.path, 'target');
        archMapOps.recordUniqueEdge(edges, edgeKeys, {
          from: rootPath, to: member.path, kind: 'cluster',
          label: shortPath(rootPath) + ' → ' + shortPath(member.path),
        });
      }
    }
    for (const t of targets) archMapOps.recordRoleNode(nodeMap, t.path, 'target');
    const ranked = [...nodeMap.values()].sort((a, b) => archMapOps.ROLE_RANK[b.role] - archMapOps.ROLE_RANK[a.role]);
    const capped = archMapOps.capNodes(ranked, edges);
    return {...capped, totalModules: ranked.length};
  },
  hasMapData() {
    if ((data.clusters ?? []).length > 0) return true;
    return visible.some(f => archMapOps.CYCLE_RULES.has(f.rule) || archMapOps.HOTSPOT_RULES.has(f.rule));
  },
  hasOverlap(nodes) {
    for (let i = 0; i < nodes.length; i++) {
      const a = nodes[i];
      for (let j = i + 1; j < nodes.length; j++) {
        const b = nodes[j];
        if (Math.abs(a.x - b.x) < (a.w + b.w) / 2 + 8 && Math.abs(a.y - b.y) < (a.h + b.h) / 2 + 8) return true;
      }
    }
    return false;
  },
  placeEllipse(nodes, geom) {
    const {rx, ry, cx, cy} = geom;
    const step = (2 * Math.PI) / nodes.length;
    for (const [i, node] of nodes.entries()) {
      const angle = -Math.PI / 2 + i * step;
      node.x = cx + rx * Math.cos(angle);
      node.y = cy + ry * Math.sin(angle);
    }
  },
  layoutGraph(nodes) {
    const nodeH = archMapOps.NODE_H;
    for (const node of nodes) {
      node.w = archMapOps.nodeWidth(node.label);
      node.h = nodeH;
    }
    const maxW = Math.max(...nodes.map(n => n.w), 96);
    if (nodes.length === 1) {
      nodes[0].x = Math.round(maxW / 2 + 44);
      nodes[0].y = 76;
      return {width: Math.round(maxW + 88), height: 120};
    }
    if (nodes.length === 2) {
      const dx = Math.max(116, Math.round(maxW * 0.62 + 44));
      const width = Math.round(2 * dx + maxW + 48);
      nodes[0].x = width / 2 - dx;
      nodes[1].x = width / 2 + dx;
      nodes[0].y = 62;
      nodes[1].y = 62;
      return {width, height: 124};
    }
    const sinStep = Math.max(0.25, Math.sin((2 * Math.PI) / nodes.length));
    let rx = Math.max(150, Math.ceil((maxW + 20) / sinStep));
    let ry = Math.max(76, Math.ceil((archMapOps.NODE_H + 16) / sinStep));
    archMapOps.placeEllipse(nodes, {rx, ry, cx: 0, cy: 0});
    for (let k = 0; k < 6 && archMapOps.hasOverlap(nodes); k++) {
      rx = Math.ceil(rx * 1.12);
      ry = Math.ceil(ry * 1.12);
      archMapOps.placeEllipse(nodes, {rx, ry, cx: 0, cy: 0});
    }
    const width = Math.ceil(2 * rx + maxW + 48);
    const height = Math.ceil(2 * ry + archMapOps.NODE_H + 52);
    archMapOps.placeEllipse(nodes, {rx, ry, cx: width / 2, cy: height / 2});
    return {width, height};
  },
  borderPoint(node, dx, dy, pad) {
    const hw = node.w / 2 + pad;
    const hh = node.h / 2 + pad;
    const tx = Math.abs(dx) > 1e-4 ? hw / Math.abs(dx) : Infinity;
    const ty = Math.abs(dy) > 1e-4 ? hh / Math.abs(dy) : Infinity;
    const t = Math.min(tx, ty);
    return {x: node.x + dx * t, y: node.y + dy * t};
  },
  arrowPath(ex, ey, ang) {
    const len = 8;
    const spread = 0.42;
    const x1 = ex - len * Math.cos(ang - spread);
    const y1 = ey - len * Math.sin(ang - spread);
    const x2 = ex - len * Math.cos(ang + spread);
    const y2 = ey - len * Math.sin(ang + spread);
    return 'M ' + ex.toFixed(1) + ' ' + ey.toFixed(1) +
      ' L ' + x1.toFixed(1) + ' ' + y1.toFixed(1) +
      ' L ' + x2.toFixed(1) + ' ' + y2.toFixed(1) + ' Z';
  },
  edgeGeometry(a, b, hasPair) {
    if (a === b) {
      const topY = a.y - a.h / 2 - 4;
      const sx = a.x - 12, ex = a.x + 12;
      const lineD = 'M ' + sx.toFixed(1) + ' ' + topY.toFixed(1) +
        ' C ' + (a.x - 28).toFixed(1) + ' ' + (topY - 34).toFixed(1) +
        ' ' + (a.x + 28).toFixed(1) + ' ' + (topY - 34).toFixed(1) +
        ' ' + ex.toFixed(1) + ' ' + (topY - 2).toFixed(1);
      return {lineD, headD: archMapOps.arrowPath(ex, topY, Math.PI * 0.62)};
    }
    const dx = b.x - a.x, dy = b.y - a.y;
    const dist = Math.hypot(dx, dy) || 1;
    const curve = hasPair ? Math.min(44, Math.max(26, dist * 0.18)) : Math.min(22, dist * 0.08);
    const qx = (a.x + b.x) / 2 + (-dy / dist) * curve;
    const qy = (a.y + b.y) / 2 + (dx / dist) * curve;
    const start = archMapOps.borderPoint(a, qx - a.x, qy - a.y, 4);
    const end = archMapOps.borderPoint(b, qx - b.x, qy - b.y, 5);
    const ang = Math.atan2(end.y - qy, end.x - qx);
    const lx = end.x - 3 * Math.cos(ang);
    const ly = end.y - 3 * Math.sin(ang);
    const lineD = 'M ' + start.x.toFixed(1) + ' ' + start.y.toFixed(1) +
      ' Q ' + qx.toFixed(1) + ' ' + qy.toFixed(1) +
      ' ' + lx.toFixed(1) + ' ' + ly.toFixed(1);
    return {lineD, headD: archMapOps.arrowPath(end.x, end.y, ang)};
  },
  highlight(svg, activeId) {
    svg.classList.toggle('arch-map-hovering', Boolean(activeId));
    const neighbors = new Set(activeId ? [activeId] : []);
    for (const edgeEl of svg.querySelectorAll('.arch-edge')) {
      const hit = Boolean(activeId) && (edgeEl.dataset.from === activeId || edgeEl.dataset.to === activeId);
      edgeEl.classList.toggle('arch-active', hit);
      if (hit) { neighbors.add(edgeEl.dataset.from); neighbors.add(edgeEl.dataset.to); }
    }
    for (const nodeEl of svg.querySelectorAll('.arch-node')) {
      nodeEl.classList.toggle('arch-active', neighbors.has(nodeEl.dataset.nodeId));
    }
  },
  renderEdgeGroup(edge, nodeById, pairSet) {
    const a = nodeById.get(edge.from), b = nodeById.get(edge.to);
    if (!a || !b) return null;
    const hasPair = edge.from !== edge.to && pairSet.has(edge.to + '\0' + edge.from);
    const {lineD, headD} = archMapOps.edgeGeometry(a, b, hasPair);
    const g = archMapOps.svgEl('g', {class: 'arch-edge arch-edge-' + edge.kind});
    g.dataset.from = edge.from;
    g.dataset.to = edge.to;
    const title = archMapOps.svgEl('title', {});
    title.textContent = edge.label;
    g.append(
      title,
      archMapOps.svgEl('path', {class: 'arch-edge-line', d: lineD}),
      archMapOps.svgEl('path', {class: 'arch-edge-head', d: headD}),
    );
    return g;
  },
  renderNodeGroup(node, svg, onMore) {
    const g = archMapOps.svgEl('g', {
      class: 'arch-node arch-node-' + node.role,
      tabindex: '0',
      role: 'button',
      'aria-label': node.role === 'more' ? 'Show ' + node.label + ' modules' : 'Jump to ' + node.fullTitle,
    });
    g.dataset.nodeId = node.id;
    if (node.role === 'more') g.setAttribute(expanded, 'false');
    const title = archMapOps.svgEl('title', {});
    title.textContent = node.fullTitle;
    const rect = archMapOps.svgEl('rect', {
      class: 'arch-node-box',
      x: (node.x - node.w / 2).toFixed(1),
      y: (node.y - node.h / 2).toFixed(1),
      width: node.w,
      height: node.h,
      rx: 8,
      ry: 8,
    });
    const label = archMapOps.svgEl('text', {
      class: 'arch-node-label',
      x: node.x.toFixed(1),
      y: node.y.toFixed(1),
      'text-anchor': 'middle',
      'dominant-baseline': 'central',
    });
    label.textContent = node.label;
    g.append(title, rect, label);
    g.addEventListener('mouseenter', () => archMapOps.highlight(svg, node.id));
    g.addEventListener('mouseleave', () => archMapOps.highlight(svg, null));
    g.addEventListener('focus', () => archMapOps.highlight(svg, node.id));
    g.addEventListener('blur', () => archMapOps.highlight(svg, null));
    const activate = () => {
      if (node.role === 'more' && onMore) g.setAttribute(expanded, String(onMore()));
      else if (node.routeId) navigate(node.routeId);
    };
    g.addEventListener('click', activate);
    g.addEventListener('keydown', event => {
      if (event.key === 'Enter' || event.key === ' ') { event.preventDefault(); activate(); }
    });
    return g;
  },
  buildOverflowDrawer(overflow) {
    const drawer = document.createElement('div');
    drawer.className = 'arch-overflow';
    drawer.hidden = true;
    for (const node of overflow) {
      const label = shortPath(node.id);
      if (node.routeId) {
        const chip = el('a', 'arch-overflow-chip', label);
        chip.href = '#' + node.routeId;
        drawer.append(chip);
      } else {
        drawer.append(el('span', 'arch-overflow-chip', label));
      }
    }
    return drawer;
  },
  renderSvg(graph, label) {
    const nodes = graph.nodes.map(n => ({...n}));
    const {width, height} = archMapOps.layoutGraph(nodes);
    const svg = archMapOps.svgEl('svg', {
      class: 'arch-map-svg',
      viewBox: '0 0 ' + width + ' ' + height,
      role: 'img',
      'aria-label': label,
    });
    svg.style.maxWidth = Math.max(width, 460) + 'px';
    const edgeLayer = archMapOps.svgEl('g', {class: 'arch-edges'});
    const nodeLayer = archMapOps.svgEl('g', {class: 'arch-nodes'});
    const nodeById = new Map(nodes.map(n => [n.id, n]));
    const pairSet = new Set(graph.edges.map(e => e.from + '\0' + e.to));
    for (const edge of graph.edges) {
      const g = archMapOps.renderEdgeGroup(edge, nodeById, pairSet);
      if (g) edgeLayer.append(g);
    }
    const drawer = graph.overflow.length ? archMapOps.buildOverflowDrawer(graph.overflow) : null;
    const toggleMore = drawer ? () => !(drawer.hidden = !drawer.hidden) : null;
    for (const node of nodes) nodeLayer.append(archMapOps.renderNodeGroup(node, svg, toggleMore));
    svg.append(edgeLayer, nodeLayer);
    const wrap = el('div', 'arch-map-canvas', svg);
    if (drawer) wrap.append(drawer);
    return wrap;
  },
  buildLegend(nodes) {
    const present = new Set(nodes.map(n => n.role));
    const legend = el('div', 'arch-legend');
    for (const role of ['cycle', 'hotspot', 'cluster', 'target']) {
      if (!present.has(role)) continue;
      legend.append(el('span', 'arch-legend-item arch-legend-' + role, el('span', 'arch-legend-dot'), archMapOps.ROLE_LABELS[role]));
    }
    return legend;
  },
  buildFindingCycle(f) {
    const graph = archMapOps.parseCycleFinding(f);
    if (!graph) return null;
    const label = 'Import cycle map for ' + count(graph.totalModules, 'module');
    const head = el('div', 'arch-map-head',
      el('span', 'arch-map-title', 'Cycle map · ' + count(graph.totalModules, 'module')),
      el('span', 'arch-map-hint', 'Click a module to inspect'),
    );
    const card = el('div', 'arch-map arch-map-compact', head, archMapOps.renderSvg(graph, label));
    card.dataset.cycleKey = f.key;
    return card;
  },
  buildSectionPanel(section) {
    if (section !== 'targets' && section !== 'clusters') return null;
    if (!archMapOps.hasMapData()) return null;
    const graph = archMapOps.collectOverviewData();
    if (!graph.nodes.length) return null;
    const label = 'Cycle and architecture map with ' + count(graph.totalModules, 'module');
    const meta = count(graph.totalModules, 'module') + (graph.edges.length ? ' · ' + count(graph.edges.length, 'edge') : '');
    const head = el('div', 'arch-map-head',
      el('div', 'arch-map-heading', el('span', 'arch-map-title', 'Cycle & Architecture Map'), el('span', 'arch-map-meta', meta)),
      archMapOps.buildLegend(graph.nodes),
    );
    return el('div', 'arch-map arch-map-overview', head, archMapOps.renderSvg(graph, label));
  },
  renderViewBody(view, id, range) {
    const {section, filtered, host} = view;
    if (embedded && view === reader && problems.length > 1) {
      const index = filtered.indexOf(routes.get(id)?.row);
      if (index >= 0) readFinding(index);
      else overview(reader.listStart);
      return;
    }
    if (view === reader && problems.length > 1) host.append(filterStrip());
    const archPanel = archMapOps.buildSectionPanel(section);
    if (archPanel) host.append(archPanel);
    const index = filtered.indexOf(routes.get(id)?.row);
    const start = range?.[0] ?? Math.floor(Math.max(0, index) / pageSize) * pageSize;
    view.list = el('div', 'rows');
    page(view, start, range?.[1] ?? Math.min(start + pageSize, filtered.length));
    host.append(view.list);
  },
  isVerifiedSelection(selectedSet) {
    if (selectedSet.size !== includedMoves.length) return false;
    for (const id of includedMoves) if (!selectedSet.has(id)) return false;
    return true;
  },
  alternativeEntries() {
    const out = [];
    const seen = new Set();
    for (const group of groups) {
      for (const e of group) {
        if (included.has(e.move) || seen.has(e.move)) continue;
        seen.add(e.move);
        out.push({entry: e, group});
      }
    }
    return out;
  },
  buildEditSelection(checkboxes, setAllSelected, onChange) {
    const editCountNode = el('span', 'patch-disclosure-meta', reader.selectedMoves.size + ' of ' + includedMoves.length + ' refactors');
    const summary = el('summary', '', el('span', 'patch-disclosure-title', 'Edit selection'), editCountNode);
    const selectAllBtn = button('All', () => setAllSelected(true));
    selectAllBtn.type = 'button';
    selectAllBtn.className = 'picker-action';
    named(selectAllBtn, 'Select all refactors');
    const selectNoneBtn = button('None', () => setAllSelected(false));
    selectNoneBtn.type = 'button';
    selectNoneBtn.className = 'picker-action';
    named(selectNoneBtn, 'Deselect all refactors');
    const pickerList = el('div', 'patch-picker-list');
    for (const id of includedMoves) {
      const m = moves[id];
      const cb = document.createElement('input');
      cb.type = 'checkbox';
      cb.checked = reader.selectedMoves.has(id);
      cb.dataset.move = String(id);
      cb.onchange = () => {
        if (cb.checked) reader.selectedMoves.add(id);
        else reader.selectedMoves.delete(id);
        onChange();
      };
      checkboxes.set(id, cb);
      const t = filesTotals(patches.get(m.patchId) ?? []);
      const rowLabel = el(
        'label',
        'picker-item',
        cb,
        el('span', 'picker-title', prose(clipped(moveTitle(m), 64))),
        el('bdi', 'picker-path', shortPath(m.path)),
        el('span', 'stats', el('span', 'plus', '+' + t.plus), el('span', 'minus', '−' + t.minus)),
      );
      const row = el('div', 'picker-row', rowLabel);
      const group = groups.find(g => g.some(e => e.move === id));
      const entry = group?.find(e => e.move === id);
      if (entry && group) {
        const inspect = expand(el('span', '', 'Inspect'), () => moveBody(entry, group), false);
        inspect.id = 'm-' + id;
        inspect.className = 'move-inspect';
        inspect.tabIndex = -1;
        row.append(inspect);
      }
      pickerList.append(row);
    }
    const body = el('div', 'patch-disclosure-body',
      el('div', 'picker-actions', selectAllBtn, selectNoneBtn),
      pickerList,
    );
    const disclosure = el('details', 'patch-disclosure patch-edit-selection', summary, body);
    return {disclosure, editCountNode};
  },
  buildAlternatives() {
    const alts = archMapOps.alternativeEntries();
    if (!alts.length) return null;
    const summary = el('summary', '',
      el('span', 'patch-disclosure-title', 'Alternatives (' + alts.length + ')'),
      el('span', 'patch-disclosure-meta', 'Verified candidates outside the selected patch'),
    );
    const list = el('div', 'alt-list');
    for (const {entry, group} of alts) {
      const m = moves[entry.move];
      const files = patches.get(m.patchId);
      const excluded = plan.endstate.excluded?.find(x => x.node === nodes.get(entry.move));
      const reason = excluded?.reason ?? entry.delta ?? '';
      const title = el('span', 'outcome',
        prose(clipped(moveTitle(m))),
        el('small', 'alternative', entry.relation === 'orinstead' ? 'Alternative' : 'Outside patch'),
      );
      const meta = el('span', 'meta', el('bdi', 'where', shortPath(m.path)));
      if (files?.length > 1) meta.append(count(files.length, 'file'));
      if (reason) meta.append(el('span', 'alt-reason', prose(clipped(reason, 90))));
      const section = expand(el('span', 'move-title', title, meta), () => moveBody(entry, group), false);
      section.id = 'm-' + entry.move;
      section.className = 'alt-move';
      section.tabIndex = -1;
      list.append(section);
    }
    return el('details', 'patch-disclosure patch-alternatives', summary, el('div', 'patch-disclosure-body', list));
  },
  targetLineTotals(clearedIndices, clearedKeys) {
    const byFile = new Map();
    for (const t of targets) {
      const list = byFile.get(t.path) ?? [];
      list.push(t);
      byFile.set(t.path, list);
    }
    let total = 0, remaining = 0;
    const fileLines = list => {
      const mod = list.find(t => t.subject === '<module>');
      return mod ? mod.lines : list.reduce((sum, t) => sum + t.lines, 0);
    };
    const isTargetCleared = t => {
      if (Array.isArray(t.causeIndices) && t.causeIndices.length) {
        return t.causeIndices.every(idx => clearedIndices.has(idx));
      }
      return Boolean(t.causes?.length && t.causes.every(k => clearedKeys.has(k)));
    };
    for (const list of byFile.values()) {
      total += fileLines(list);
      remaining += fileLines(list.filter(t => !isTargetCleared(t)));
    }
    return {total, remaining};
  },
  projectedCycles(selectedSet, cyclesBefore) {
    if (cyclesBefore <= 0) return 0;
    if (includedMoves.length > 0 && archMapOps.isVerifiedSelection(selectedSet)) {
      return plan.endstate?.cyclic_files_after ?? cyclesBefore;
    }
    let delta = 0;
    for (const id of selectedSet) delta += moves[id]?.payoff?.cyclic_files ?? 0;
    return Math.max(0, cyclesBefore + delta);
  },
  collectCleared(selectedSet) {
    const clearedIndices = new Set();
    const fallbackKeys = new Set();
    const clearedKeys = new Set();
    let affectsCycle = false;
    for (const id of selectedSet) {
      const m = moves[id];
      if (!m) continue;
      if ((m.payoff?.cyclic_files ?? 0) < 0) affectsCycle = true;
      if (Array.isArray(m.clearsIndices)) {
        for (const idx of m.clearsIndices) {
          clearedIndices.add(idx);
          const f = byIndex.get(idx);
          if (f) clearedKeys.add(f.key);
        }
      } else {
        for (const k of m.clears ?? []) {
          fallbackKeys.add(k);
          clearedKeys.add(k);
        }
      }
    }
    return {clearedIndices, fallbackKeys, clearedKeys, affectsCycle};
  },
  countPriorities(clearedIndices, fallbackKeys) {
    const byPriority = {P1: 0, P2: 0, P3: 0, P4: 0};
    for (const idx of clearedIndices) {
      const p = byIndex.get(idx)?.priority;
      if (p && Object.hasOwn(byPriority, p)) byPriority[p]++;
    }
    let fallbackCount = 0;
    for (const k of fallbackKeys) {
      const f = byKey.get(k);
      if (f && clearedIndices.has(f.index)) continue;
      fallbackCount++;
      if (f && Object.hasOwn(byPriority, f.priority)) byPriority[f.priority]++;
    }
    return {byPriority, exactCleared: clearedIndices.size + fallbackCount};
  },
  brokenCycles(clearedIndices, fallbackKeys) {
    const broken = new Set();
    for (const f of visible) {
      if (archMapOps.CYCLE_RULES.has(f.rule) && (clearedIndices.has(f.index) || fallbackKeys.has(f.key))) {
        broken.add(f.key);
      }
    }
    return broken;
  },
  simulate(selectedSet) {
    const {clearedIndices, fallbackKeys, clearedKeys, affectsCycle} = archMapOps.collectCleared(selectedSet);
    const {byPriority, exactCleared} = archMapOps.countPriorities(clearedIndices, fallbackKeys);
    const verified = archMapOps.isVerifiedSelection(selectedSet);
    const clearedCount = verified && includedMoves.length > 0 && Number.isInteger(plan.endstate?.findings_cured)
      ? plan.endstate.findings_cured
      : exactCleared;
    const cyclesBefore = plan.endstate?.cyclic_files_before ?? 0;
    const cyclesAfter = archMapOps.projectedCycles(selectedSet, cyclesBefore);
    const origHealth = data.summary?.health ?? null;
    const {total, remaining} = archMapOps.targetLineTotals(clearedIndices, clearedKeys);
    const projectedHealth = origHealth != null && origHealth < 100 && total > 0
      ? Math.min(100, Math.max(origHealth, Math.round(100 - (100 - origHealth) * (remaining / total))))
      : origHealth;
    const brokenCycleKeys = archMapOps.brokenCycles(clearedIndices, fallbackKeys);
    const touchesCycle = brokenCycleKeys.size > 0 || affectsCycle;
    return {
      clearedCount, byPriority, cyclesBefore, cyclesAfter,
      origHealth, projectedHealth, brokenCycleKeys, touchesCycle, verified,
    };
  },
  downloadLabelText(verified, narrowed, fileCount) {
    if (verified) return narrowed ? 'Download ' + count(fileCount, 'file') : 'Download patch';
    return narrowed ? 'Download preview (' + count(fileCount, 'file') + ')' : 'Download preview patch';
  },
  affectedCycleFindings(selectedSet, sim) {
    if (!sim.touchesCycle) return [];
    const selectedPaths = new Set();
    for (const id of selectedSet) {
      const m = moves[id];
      if (!m || (m.payoff?.cyclic_files ?? 0) >= 0) continue;
      if (m.path) selectedPaths.add(m.path);
    }
    return visible.filter(f => {
      if (!archMapOps.CYCLE_RULES.has(f.rule)) return false;
      if (sim.brokenCycleKeys.has(f.key)) return true;
      return selectedPaths.has(f.path) || archMapOps.cyclePathsFromMessage(f).some(p => selectedPaths.has(p));
    });
  },
  syncPatchHeader(ctx) {
    const {summaryLine, previewBar, cycleSlot, download, downloadLabel, copy, shown, currentExport, editCountNode} = ctx;
    const sim = archMapOps.simulate(reader.selectedMoves);
    const verified = !includedMoves.length || sim.verified;
    const totals = filesTotals(shown);
    const statNode = el('span', 'stats', el('span', 'plus', '+' + totals.plus), el('span', 'minus', '−' + totals.minus));
    const narrowed = shown.length < currentExport.length;
    const filesText = narrowed
      ? 'Showing ' + shown.length + ' of ' + count(currentExport.length, 'file')
      : count(shown.length, 'file');
    summaryLine.dataset.simFindings = String(sim.clearedCount);
    summaryLine.dataset.simCyclesBefore = String(sim.cyclesBefore);
    summaryLine.dataset.simCyclesAfter = String(sim.cyclesAfter);
    summaryLine.dataset.verified = String(verified);
    if (sim.projectedHealth != null) summaryLine.dataset.simHealth = String(sim.projectedHealth);

    const parts = [
      el('span', 'patch-files-count', filesText),
      el('span', 'patch-sep', '·'),
      statNode,
    ];
    if (includedMoves.length > 0) {
      parts.push(el('span', 'patch-sep', '·'), el('span', 'patch-resolved', count(sim.clearedCount, 'finding') + ' resolved'));
    }
    if (sim.cyclesBefore > 0 && sim.cyclesAfter < sim.cyclesBefore) {
      parts.push(el('span', 'sim-pill sim-cycles sim-good', 'cycles: ' + sim.cyclesBefore + ' → ' + sim.cyclesAfter));
    }
    if (sim.origHealth != null && sim.projectedHealth > sim.origHealth) {
      parts.push(el('span', 'sim-pill sim-health sim-good', 'Health ' + sim.origHealth + ' → ' + sim.projectedHealth));
    }
    summaryLine.replaceChildren(...parts);

    previewBar.hidden = verified || !includedMoves.length;
    if (editCountNode) editCountNode.textContent = reader.selectedMoves.size + ' of ' + includedMoves.length + ' refactors';

    const dlText = archMapOps.downloadLabelText(verified, narrowed, currentExport.length);
    downloadLabel.textContent = dlText;
    named(download, dlText);
    named(copy, verified ? 'Copy full patch' : 'Copy preview patch');

    const cycleFindings = archMapOps.affectedCycleFindings(reader.selectedMoves, sim);
    if (!cycleFindings.length) {
      cycleSlot.hidden = true;
      cycleSlot.replaceChildren();
      return sim;
    }
    cycleSlot.hidden = false;
    const previews = [];
    for (const f of cycleFindings) {
      const graph = archMapOps.parseCycleFinding(f);
      if (!graph) continue;
      const head = el('div', 'arch-map-head',
        el('span', 'arch-map-title', 'Cycle preview · ' + count(graph.totalModules, 'module')),
        el('span', 'sim-pill sim-good', 'Cycle broken'),
      );
      const card = el('div', 'arch-map arch-map-compact', head, archMapOps.renderSvg(graph, 'Affected cycle preview for ' + count(graph.totalModules, 'module')));
      card.dataset.cycleState = 'broken';
      previews.push(card);
    }
    cycleSlot.replaceChildren(...previews);
    return sim;
  },
};

const studyOps = {
  STATUS_LABELS: {
    witness: 'witness',
    exhaustive_within_scope: 'exhaustive within scope',
    unknown: 'unknown',
  },
  statusLabel(status) {
    return studyOps.STATUS_LABELS[status] ?? String(status ?? 'unknown');
  },
  shortRev(rev) {
    return typeof rev === 'string' ? rev.slice(0, 7) : '';
  },
  stripNl(text) {
    return text.endsWith('\n') ? text.slice(0, -1) : text;
  },
  label(text) {
    return el('span', 'study-label', text);
  },
  note(text) {
    return el('span', 'study-ci-note', text);
  },
  pillClass(tone) {
    return tone ? ['study-pill', tone].join(' ') : 'study-pill';
  },
  pill(tone, text) {
    return el('span', studyOps.pillClass(tone), text ?? '');
  },
  chunkBox(title, ...kids) {
    return el('div', 'study-chunk-box', studyOps.label(title), ...kids);
  },
  compareGrid(...kids) {
    return el('div', 'study-chunk-compare', ...kids);
  },
  cmdBox(...kids) {
    return el('div', 'study-ci-cmd', ...kids);
  },
  codePath(text) {
    return el('code', 'study-ci-path', text);
  },
  listBox() {
    return el('div', 'study-ci-list');
  },
  listPane(title, list) {
    return el('div', 'study-ci-pane', studyOps.label(title), list);
  },
  toneClass(ok) {
    return ok ? 'study-pill-ok' : 'study-pill-bad';
  },
  neutralClass() {
    return 'study-pill-neutral';
  },
  diagLabel(prefix, status, ok) {
    if (status) return prefix + ': ' + status;
    return prefix + ': ' + (ok ? 'OK' : 'Error');
  },
  makeBtn(content, cls, onClick) {
    const node = document.createElement('button');
    node.type = 'button';
    node.className = cls;
    node.onclick = onClick;
    if (typeof content === 'string') node.textContent = content;
    else node.append(content);
    return node;
  },
  toggleBtn(text, onClick) {
    return studyOps.makeBtn(text, 'study-toggle-btn', onClick);
  },
  switchRow(labelText) {
    const row = el('div', 'study-switch-row');
    row.setAttribute('role', 'group');
    row.setAttribute(ariaLabel, labelText);
    return row;
  },
  widgetHead(title, ...rest) {
    return el('div', 'study-widget-head', el('span', 'study-widget-title', title), ...rest);
  },
  restartRow(title, body) {
    return el('div', 'study-restart-row', studyOps.label(title), body);
  },
  renderCode(code) {
    const box = el('div', 'study-code');
    const rawLines = studyOps.stripNl(code).split('\n');
    for (const [i, line] of rawLines.entries()) {
      const content = line ? renderCodeLine(line, null, true) : ' ';
      box.append(el('div', 'study-code-line', el('span', 'number', i + 1), el('code', '', content)));
    }
    return box;
  },
  hexByte(n) {
    return (n & 0xff).toString(16).padStart(2, '0');
  },
  parseJsonStatus(text) {
    try {
      JSON.parse(text);
      return {valid: true, error: ''};
    } catch (error) {
      return {valid: false, error: error instanceof Error ? error.message : String(error)};
    }
  },
  sliceChunks(bytes, cuts) {
    const sorted = [...cuts].filter(n => n > 0 && n < bytes.length).sort((a, b) => a - b);
    const parts = [];
    let start = 0;
    for (const cut of sorted) {
      parts.push(bytes.slice(start, cut));
      start = cut;
    }
    parts.push(bytes.slice(start));
    return {sorted, parts};
  },
  decodeChunks(bytes, cuts, keepDecoder, spec) {
    const dec = new TextDecoder('utf-8');
    const singleRaw = typeof spec.single_read === 'string'
      ? spec.single_read
      : dec.decode(new Uint8Array(bytes));
    const {sorted, parts} = studyOps.sliceChunks(bytes, cuts);
    const key = sorted.join(',');
    const pre = !keepDecoder && spec.splits && Object.hasOwn(spec.splits, key) ? spec.splits[key] : null;
    if (pre && typeof pre.decoded === 'string') {
      return {
        sorted,
        single: studyOps.stripNl(singleRaw),
        decoded: studyOps.stripNl(pre.decoded),
        changed: Boolean(pre.changed ?? (pre.decoded !== singleRaw)),
        json: spec.expect_json === false ? null : {valid: Boolean(pre.json_valid), error: pre.json_error ?? ''},
      };
    }
    let decodedRaw = '';
    if (keepDecoder) {
      for (const part of parts) decodedRaw += dec.decode(new Uint8Array(part), {stream: true});
      decodedRaw += dec.decode();
    } else {
      for (const part of parts) decodedRaw += dec.decode(new Uint8Array(part));
    }
    const json = spec.expect_json === false ? null : studyOps.parseJsonStatus(decodedRaw.trim());
    return {
      sorted,
      single: studyOps.stripNl(singleRaw),
      decoded: studyOps.stripNl(decodedRaw),
      changed: decodedRaw !== singleRaw,
      json,
    };
  },
  buildChunksLab(spec) {
    const bytes = Array.isArray(spec.bytes) ? spec.bytes : [];
    const badSet = new Set(Array.isArray(spec.bad_cuts) ? spec.bad_cuts : []);
    const initial = Array.isArray(spec.default_cuts)
      ? spec.default_cuts
      : (badSet.size ? [[...badSet][0]] : []);
    const activeCuts = new Set(initial);
    let keepDecoder = false;

    const jsonBadge = el('span', 'study-pill study-chunk-json');
    const diffBadge = el('span', 'study-pill study-chunk-diff');
    const cutsNote = el('span', 'study-muted');
    const singleOut = el('code', 'study-chunk-single-out');
    const splitOut = el('code', 'study-chunk-split-out');
    const gapButtons = new Map();

    const streamBtn = studyOps.makeBtn('Keep decoder (stream: true)', 'study-toggle-btn study-chunks-stream', () => {
      keepDecoder = !keepDecoder;
      sync();
    });
    const clearBtn = studyOps.makeBtn('Clear cuts', 'study-toggle-btn', () => {
      activeCuts.clear();
      sync();
    });

    const byteBar = el('div', 'study-byte-bar');
    byteBar.setAttribute('role', 'group');
    byteBar.setAttribute(ariaLabel, 'Byte stream split points');
    for (let i = 0; i < bytes.length; i++) {
      const tok = el('span', 'study-byte', studyOps.hexByte(bytes[i]));
      tok.dataset.byteIndex = String(i);
      byteBar.append(tok);
      if (i + 1 < bytes.length) {
        const cut = i + 1;
        const cls = 'study-gap' + (badSet.has(cut) ? ' study-gap-risk' : '');
        const gap = studyOps.makeBtn('·', cls, () => {
          if (activeCuts.has(cut)) activeCuts.delete(cut);
          else activeCuts.add(cut);
          sync();
        });
        gap.dataset.cut = String(cut);
        gap.title = 'Split after byte ' + cut;
        gap.setAttribute(ariaLabel, 'Split after byte ' + cut);
        gapButtons.set(cut, gap);
        byteBar.append(gap);
      }
    }

    function sync() {
      pressed(streamBtn, keepDecoder);
      for (const [cut, gap] of gapButtons) {
        const on = activeCuts.has(cut);
        gap.textContent = on ? '|' : '·';
        gap.classList.toggle('study-gap-active', on);
        pressed(gap, on);
      }
      const res = studyOps.decodeChunks(bytes, activeCuts, keepDecoder, spec);
      singleOut.textContent = res.single;
      splitOut.textContent = res.decoded;
      diffBadge.textContent = res.changed ? 'Output changed' : 'Identical';
      diffBadge.dataset.changed = String(res.changed);
      diffBadge.className = 'study-pill study-chunk-diff ' + studyOps.toneClass(!res.changed);
      cutsNote.textContent = res.sorted.length ? 'Cuts after bytes: ' + res.sorted.join(', ') : 'Single read (no cuts)';
      if (res.json) {
        jsonBadge.hidden = false;
        jsonBadge.textContent = res.json.valid ? 'JSON valid' : 'JSON invalid';
        jsonBadge.dataset.jsonValid = String(res.json.valid);
        jsonBadge.className = 'study-pill study-chunk-json ' + studyOps.toneClass(res.json.valid);
        jsonBadge.title = res.json.error;
      } else {
        jsonBadge.hidden = true;
      }
    }

    const head = studyOps.widgetHead('Split here', el('div', 'study-widget-actions', streamBtn, clearBtn));
    const compare = el('div', 'study-chunk-compare',
      studyOps.chunkBox('Single read', singleOut),
      studyOps.chunkBox('Split read', splitOut),
    );
    const badges = el('div', 'study-badge-row', jsonBadge, diffBadge, cutsNote);
    sync();
    return el('div', 'study-widget study-chunks-lab', head, byteBar, badges, compare);
  },
  normalizeRestartModes(spec) {
    if (Array.isArray(spec.modes) && spec.modes.length) return spec.modes;
    const cuts = Array.isArray(spec.cuts) ? spec.cuts : [];
    return [{id: 'direct', label: 'Direct write', default: true, cuts}];
  },
  buildRestartLab(spec) {
    const modes = studyOps.normalizeRestartModes(spec);
    let modeIdx = Math.max(0, modes.findIndex(m => m.default));
    let cutIdx = 0;

    const modeBar = studyOps.switchRow('Write strategy');
    const modeBtns = modes.map((mode, idx) => {
      const btn = studyOps.makeBtn(mode.label, 'study-toggle-btn study-mode-btn', () => selectMode(idx));
      btn.dataset.modeId = mode.id;
      modeBar.append(btn);
      return btn;
    });

    const slider = document.createElement('input');
    slider.type = 'range';
    slider.className = 'study-restart-slider';
    slider.min = '0';
    slider.setAttribute(ariaLabel, 'Kill after byte K');
    slider.oninput = () => {
      cutIdx = Number(slider.value);
      syncCut();
    };

    const cutLabel = el('span', 'study-restart-label');
    const stepsRow = el('div', 'study-step-row');
    const diskCode = el('code', 'study-restart-disk');
    const tempCode = el('code', 'study-restart-temp');
    const tempWrap = studyOps.restartRow('Temp file', tempCode);
    const reopenCode = el('code', 'study-restart-reopen');
    const nextCode = el('code', 'study-restart-next');
    const lostBox = el('div', 'study-restart-lost');

    function selectMode(idx) {
      modeIdx = idx;
      const cuts = modes[modeIdx]?.cuts ?? [];
      const firstLoss = cuts.findIndex(c => Array.isArray(c.lost) && c.lost.length > 0);
      cutIdx = firstLoss >= 0 ? firstLoss : 0;
      for (const [i, btn] of modeBtns.entries()) pressed(btn, i === modeIdx);
      slider.max = String(Math.max(0, cuts.length - 1));
      stepsRow.replaceChildren(...cuts.map((cut, i) => {
        const step = studyOps.makeBtn(cut.bytes + ' B', 'study-cut-btn', () => {
          cutIdx = i;
          syncCut();
        });
        step.dataset.cutIndex = String(i);
        return step;
      }));
      syncCut();
    }

    function syncCut() {
      const cuts = modes[modeIdx]?.cuts ?? [];
      const cut = cuts[cutIdx];
      if (!cut) return;
      slider.value = String(cutIdx);
      cutLabel.textContent = 'Kill after byte ' + cut.bytes + (cut.label ? ' · ' + cut.label : '');
      for (const [i, btn] of [...stepsRow.children].entries()) pressed(btn, i === cutIdx);
      diskCode.textContent = cut.disk === '' ? '(empty — 0 bytes)' : String(cut.disk ?? '');
      tempWrap.hidden = cut.temp_disk == null;
      if (cut.temp_disk != null) tempCode.textContent = cut.temp_disk === '' ? '(empty)' : String(cut.temp_disk);
      reopenCode.textContent = String(cut.reopen ?? '');
      nextCode.textContent = String(cut.after_next_save ?? '');
      const lost = Array.isArray(cut.lost) ? cut.lost : [];
      if (lost.length) {
        lostBox.replaceChildren(...lost.map(item => studyOps.pill(studyOps.toneClass(false) + ' study-lost-pill', 'Lost: ' + item)));
      } else {
        lostBox.replaceChildren(studyOps.pill(studyOps.toneClass(true) + ' study-preserved-pill', 'No records lost'));
      }
    }

    const head = studyOps.widgetHead('Kill after byte K', modeBar);
    const grid = el('div', 'study-restart-grid',
      studyOps.restartRow('Disk bytes', diskCode),
      tempWrap,
      studyOps.restartRow('Reopen', reopenCode),
      studyOps.restartRow('After next Save', nextCode),
      studyOps.restartRow('Permanently lost', lostBox),
    );
    selectMode(modeIdx);
    return el('div', 'study-widget study-restart-lab', head, cutLabel, slider, stepsRow, grid);
  },
  buildConsumersLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    let selected = Math.max(0, scenarios.findIndex(s => s.default));

    const toggleRow = studyOps.switchRow('Consumer scenario');
    const scenarioBtns = scenarios.map((sc, idx) => {
      const btn = studyOps.makeBtn(sc.label, 'study-toggle-btn study-scenario-btn', () => pick(idx));
      btn.dataset.scenarioId = sc.id;
      toggleRow.append(btn);
      return btn;
    });

    const baseBadge = el('span', 'study-pill study-diag-base');
    const headBadge = el('span', 'study-pill study-diag-head');
    const diagText = el('p', 'study-diag-msg');
    const noteText = el('p', 'study-muted');
    const consumerSlot = el('div', 'study-consumer-code');

    function pick(idx) {
      selected = idx;
      const sc = scenarios[selected];
      if (!sc) return;
      for (const [i, btn] of scenarioBtns.entries()) pressed(btn, i === selected);
      const baseOk = sc.base_ok !== false;
      const headOk = sc.head_ok !== false;
      baseBadge.textContent = studyOps.diagLabel('Base', sc.base_status, baseOk);
      baseBadge.className = 'study-pill study-diag-base ' + studyOps.toneClass(baseOk);
      headBadge.textContent = studyOps.diagLabel('Head', sc.head_status, headOk);
      headBadge.className = 'study-pill study-diag-head ' + studyOps.toneClass(headOk);
      diagText.textContent = sc.diagnostic ?? '';
      diagText.hidden = !sc.diagnostic;
      noteText.textContent = sc.note ?? '';
      noteText.hidden = !sc.note;
      consumerSlot.replaceChildren(studyOps.renderCode(String(sc.consumer_code ?? '')));
    }

    const head = studyOps.widgetHead('Consumer compatibility', toggleRow);
    const decls = el('div', 'study-decl-grid');
    if (spec.base_code) {
      decls.append(el('div', 'study-decl-pane', studyOps.label(spec.base_label ?? 'Base'), studyOps.renderCode(spec.base_code)));
    }
    if (spec.head_code) {
      decls.append(el('div', 'study-decl-pane', studyOps.label(spec.head_label ?? 'Head'), studyOps.renderCode(spec.head_code)));
    }
    const consumerBox = el('div', 'study-decl-pane',
      studyOps.label('Generated consumer'),
      el('div', 'study-badge-row', baseBadge, headBadge),
      consumerSlot,
      diagText,
      noteText,
    );
    pick(selected);
    return el('div', 'study-widget study-consumers-lab', head, decls, consumerBox);
  },
  ciProgramRow(prog, withCover) {
    const active = prog.effective === true || (withCover && prog.in_cover === true);
    const tag = prog.effective ? 'CI'
      : withCover && prog.in_cover ? 'Cover'
      : prog.bypass_reason ? 'Bypassed' : 'Unselected';
    const cls = active ? studyOps.toneClass(true)
      : prog.bypass_reason ? studyOps.toneClass(false) : studyOps.neutralClass();
    const detail = prog.bypass_reason ?? (prog.included_count + ' file' + (prog.included_count === 1 ? '' : 's'));
    return el('div', 'study-ci-row',
      studyOps.codePath(prog.tsconfig),
      studyOps.pill(cls, tag),
      el('span', 'study-ci-note', detail),
    );
  },
  ciFileRow(file, withCover) {
    const covered = file.covered_by_ci === true || (withCover && file.covered_by_cover === true);
    const tag = covered ? 'Covered' : file.regression ? 'Regression' : 'Blind';
    const row = el('div', 'study-ci-row',
      studyOps.codePath(file.path),
      studyOps.pill(studyOps.toneClass(covered), tag),
    );
    if (!covered && file.mutant?.diagnostic) {
      row.append(el('span', 'study-diag-msg', file.mutant.diagnostic));
    }
    return row;
  },
  buildCiLab(spec) {
    const programs = Array.isArray(spec.programs) ? spec.programs : [];
    const files = Array.isArray(spec.files) ? spec.files : [];
    const cover = Array.isArray(spec.cover) ? spec.cover : [];
    let withCover = false;

    const toggleRow = studyOps.switchRow('CI command view');
    const curBtn = studyOps.toggleBtn('Current CI', () => render(false));
    const covBtn = studyOps.toggleBtn('With minimal cover', () => render(true));
    toggleRow.append(curBtn);
    if (cover.length) toggleRow.append(covBtn);

    const cmdSlot = el('div', 'study-ci-cmd');
    const progList = studyOps.listBox();
    const fileList = studyOps.listBox();

    function render(nextCover) {
      withCover = nextCover && cover.length > 0;
      pressed(curBtn, !withCover);
      pressed(covBtn, withCover);
      const cmd = withCover ? (spec.cover_command ?? '') : (spec.current_command ?? '');
      cmdSlot.replaceChildren(cmd ? studyOps.renderCode(cmd) : el('span', 'study-ci-note', 'No command'));
      progList.replaceChildren(...programs.map(p => studyOps.ciProgramRow(p, withCover)));
      fileList.replaceChildren(...files.slice(0, 12).map(f => studyOps.ciFileRow(f, withCover)));
    }

    const head = studyOps.widgetHead('CI tsconfig coverage', toggleRow);
    const grid = el('div', 'study-decl-grid',
      studyOps.listPane('Projects', progList),
      studyOps.listPane('Files', fileList),
    );
    render(false);
    return el('div', 'study-widget study-ci-lab', head, cmdSlot, grid);
  },
  parityTranscriptText(writes) {
    return writes.map((w, idx) => 'write ' + (idx + 1) + ': ' + JSON.stringify(w)).join('\n');
  },
  buildParityLab(spec) {
    const codes = Array.isArray(spec.exit_codes) && spec.exit_codes.length ? spec.exit_codes : [1, 2];
    const transcripts = Array.isArray(spec.transcripts) ? spec.transcripts : [];
    let activeCode = spec.default_exit_code ?? codes[0];
    let activeIdx = Math.min(spec.default_transcript_index ?? 0, Math.max(0, transcripts.length - 1));

    const codeRow = studyOps.switchRow('Exit code');
    const codeBtns = codes.map(code => {
      const btn = studyOps.toggleBtn('Exit ' + code, () => { activeCode = code; render(); });
      codeRow.append(btn);
      return [code, btn];
    });

    const txRow = studyOps.switchRow('Shared transcript');
    const txBtns = transcripts.map((item, idx) => {
      const btn = studyOps.toggleBtn(item.label ?? ('Case ' + (idx + 1)), () => { activeIdx = idx; render(); });
      txRow.append(btn);
      return btn;
    });

    const badge = studyOps.pill('', '');
    const txSlot = el('div', 'study-ci-cmd');
    const fbOut = el('code', '');
    const fastOut = el('code', '');
    const fbLabel = 'Fallback (' + (spec.fallback_name ?? 'fallback') + ')';
    const fastLabel = 'Fast path (' + (spec.fast_name ?? 'fast') + ')';

    function render() {
      for (const [code, btn] of codeBtns) pressed(btn, code === activeCode);
      for (const [idx, btn] of txBtns.entries()) pressed(btn, idx === activeIdx);
      const entry = transcripts[activeIdx];
      if (!entry) return;
      const writes = Array.isArray(entry.writes) ? entry.writes : [];
      txSlot.replaceChildren(studyOps.renderCode(studyOps.parityTranscriptText(writes)));
      const res = entry.results?.[String(activeCode)];
      const agrees = res?.agrees === true;
      badge.textContent = agrees ? 'Agrees' : 'Disagrees';
      badge.className = studyOps.pillClass(studyOps.toneClass(agrees));
      fbOut.textContent = String(res?.fallback ?? '');
      fastOut.textContent = String(res?.fast ?? '');
    }

    const head = studyOps.widgetHead('Shared stderr transcript', badge, codeRow);
    const compare = el('div', 'study-chunk-compare',
      studyOps.chunkBox(fbLabel, fbOut),
      studyOps.chunkBox(fastLabel, fastOut),
    );
    render();
    return el('div', 'study-widget study-parity-lab', head, txRow, txSlot, compare);
  },
  wakeEventRow(ev) {
    let tag = 'Idle';
    let cls = studyOps.neutralClass();
    if (ev.fired === true) {
      tag = 'Fired';
      cls = studyOps.toneClass(true);
    } else if (ev.in_cycle === true) {
      tag = 'Stalled';
      cls = studyOps.toneClass(false);
    }
    return el('div', 'study-ci-row',
      studyOps.codePath(ev.id),
      studyOps.pill(cls, tag),
      studyOps.note(ev.label ?? ''),
    );
  },
  buildWakeLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    if (!scenarios.length) return null;
    const toggleRow = studyOps.switchRow('Cancellation scenario');
    const summarySlot = el('div', 'study-ci-row');
    const eventList = studyOps.listBox();
    const detailSlot = el('div', 'study-ci-cmd');
    const buttons = scenarios.map((sc, idx) =>
      studyOps.toggleBtn(sc.label ?? sc.id, () => pick(idx)),
    );
    toggleRow.append(...buttons);

    function pick(idx) {
      const sc = scenarios[idx] ?? scenarios[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      const ok = sc.reaches_closed === true;
      summarySlot.replaceChildren(
        studyOps.pill(studyOps.toneClass(ok), ok ? 'Reaches closed' : 'Stalls before release'),
        studyOps.note(sc.summary ?? ''),
      );
      const events = Array.isArray(sc.events) ? sc.events : [];
      eventList.replaceChildren(...events.map(ev => studyOps.wakeEventRow(ev)));
      const extras = [];
      if (!ok && Array.isArray(spec.cycle) && spec.cycle.length) {
        extras.push(el('div', 'study-diag-msg', 'Closed wait cycle: ' + spec.cycle.join(' <- ')));
      }
      if (sc.id === 'repaired' && spec.repair_code) {
        extras.push(studyOps.renderCode(spec.repair_code));
      }
      detailSlot.replaceChildren(...extras);
    }

    const head = studyOps.widgetHead('Cancellation wake graph', toggleRow);
    const note = studyOps.note(spec.assumption ?? '');
    const pane = studyOps.listPane('Events', eventList);
    pick(0);
    return el('div', 'study-widget study-wake-lab', head, note, summarySlot, pane, detailSlot);
  },
  fieldsFormatEntries(entries) {
    if (!Array.isArray(entries) || !entries.length) return '(empty)';
    return entries.map(pair => pair[0] + '=' + pair[1]).join(', ');
  },
  fieldsFormatGetAll(map) {
    const keys = map && typeof map === 'object' ? Object.keys(map) : [];
    if (!keys.length) return '(none)';
    return keys.map(k => "getAll('" + k + "') = " + JSON.stringify(map[k])).join(' · ');
  },
  fieldsPill(cls, text) {
    return el('span', 'study-pill study-fields-pill ' + cls, text);
  },
  fieldsCodecBox(codec) {
    const getAllOk = codec.get_all_ok === true;
    const orderOk = codec.order_ok === true;
    let orderCls = studyOps.toneClass(false);
    if (orderOk) orderCls = studyOps.toneClass(true);
    else if (getAllOk) orderCls = studyOps.neutralClass();
    const header = el('div', 'study-ci-row study-fields-head',
      studyOps.label(codec.label ?? codec.id),
      studyOps.fieldsPill(studyOps.toneClass(getAllOk), getAllOk ? 'getAll OK' : 'getAll lost'),
      studyOps.fieldsPill(orderCls, orderOk ? 'Exact order' : 'Reordered'),
    );
    return el('div', 'study-chunk-box study-fields-box',
      header,
      studyOps.restartRow('Serialized JSON', el('code', '', String(codec.serialized ?? ''))),
      studyOps.restartRow('Decoded getAll', el('code', '', studyOps.fieldsFormatGetAll(codec.decoded_get_all))),
      studyOps.restartRow('Exact sequence', el('code', '', studyOps.fieldsFormatEntries(codec.decoded_entries))),
    );
  },
  buildFieldsLab(spec) {
    const sequences = Array.isArray(spec.sequences) ? spec.sequences : [];
    if (!sequences.length) return null;
    const seqRow = studyOps.switchRow('Input sequence');
    const inputSlot = studyOps.cmdBox();
    const compareSlot = studyOps.compareGrid();
    const buttons = sequences.map((seq, idx) =>
      studyOps.toggleBtn(seq.label ?? seq.id, () => pick(idx)),
    );
    seqRow.append(...buttons);

    function pick(idx) {
      const seq = sequences[idx] ?? sequences[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      inputSlot.replaceChildren(
        studyOps.restartRow('Input entries', el('code', '', studyOps.fieldsFormatEntries(seq.input_entries))),
        studyOps.restartRow('Expected getAll', el('code', '', studyOps.fieldsFormatGetAll(seq.input_get_all))),
      );
      const codecs = Array.isArray(seq.codecs) ? seq.codecs : [];
      compareSlot.replaceChildren(...codecs.map(c => studyOps.fieldsCodecBox(c)));
    }

    const head = studyOps.widgetHead((spec.container ?? 'FormData') + ' round-trip explorer', seqRow);
    pick(0);
    return el('div', 'study-widget study-fields-lab', head, inputSlot, compareSlot);
  },
  memoScenarioState(sc, withFix) {
    if (withFix) {
      return {
        stale: sc.stale_fixed === true,
        keyA: sc.key_a_fixed ?? '',
        keyB: sc.key_b_fixed ?? '',
        warm: sc.warm_b_fixed ?? '',
      };
    }
    return {
      stale: sc.stale_raw === true,
      keyA: sc.key_a_raw ?? '',
      keyB: sc.key_b_raw ?? '',
      warm: sc.warm_b_raw ?? '',
    };
  },
  memoKeyBox(label, callText, keyText) {
    return studyOps.chunkBox(label, el('code', '', callText), studyOps.note('Key: ' + keyText));
  },
  buildMemoLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    if (!scenarios.length) return null;
    let activeIdx = 0;
    let withFix = false;

    const orderRow = studyOps.switchRow('Call order');
    const orderBtns = scenarios.map((sc, idx) => {
      const btn = studyOps.toggleBtn(sc.label ?? sc.id, () => { activeIdx = idx; render(); });
      orderRow.append(btn);
      return btn;
    });

    const fixBtn = studyOps.toggleBtn('With key fix', () => { withFix = !withFix; render(); });
    if (spec.refined_key_expr) orderRow.append(fixBtn);

    const badgeSlot = el('span', '');
    const callsGrid = studyOps.compareGrid();
    const coldOut = el('code', '');
    const warmOut = el('code', '');
    const fixSlot = studyOps.cmdBox();

    function render() {
      orderBtns.forEach((btn, i) => pressed(btn, i === activeIdx));
      pressed(fixBtn, withFix);
      const sc = scenarios[activeIdx] ?? scenarios[0];
      const st = studyOps.memoScenarioState(sc, withFix);
      badgeSlot.replaceChildren(studyOps.pill(studyOps.toneClass(!st.stale), st.stale ? 'Stale warm hit' : 'Exact match'));
      callsGrid.replaceChildren(
        studyOps.memoKeyBox('Call A (populates cache)', sc.call_a ?? '', st.keyA),
        studyOps.memoKeyBox('Call B (probes cache)', sc.call_b ?? '', st.keyB),
      );
      coldOut.textContent = String(sc.cold_b ?? '');
      warmOut.textContent = String(st.warm);
      const extras = withFix && spec.repair_code ? [studyOps.renderCode(spec.repair_code)] : [];
      fixSlot.replaceChildren(...extras);
    }

    const head = studyOps.widgetHead('Cache-key equivalence · ' + (spec.cache_name ?? 'cache'), badgeSlot, orderRow);
    const compare = studyOps.compareGrid(
      studyOps.chunkBox('Cold Call B (expected)', coldOut),
      studyOps.chunkBox('Warm Call B (after Call A)', warmOut),
    );
    render();
    return el('div', 'study-widget study-memo-lab', head, callsGrid, compare, fixSlot);
  },
  replayFindEntry(entries, base, isRelative) {
    return entries.find(e => e.base === base && e.relative === isRelative) ?? entries[0];
  },
  replayMount2Source(entry, m1, withFix, isRelative) {
    if (withFix) return 'render snapshot (' + entry.base + ')';
    if (isRelative) return 'mutated location (' + m1 + ')';
    return 'absolute path';
  },
  replayOutcomeBox(title, path, sourceText, suffix) {
    return studyOps.chunkBox(title, el('code', '', path), studyOps.note('Resolved from ' + sourceText + suffix));
  },
  buildReplayLab(spec) {
    const entries = Array.isArray(spec.entries) ? spec.entries : [];
    if (!entries.length) return null;
    const bases = Array.isArray(spec.bases) && spec.bases.length ? spec.bases : ['/a'];
    let activeBase = bases.includes('/a') ? '/a' : bases[0];
    let isRelative = true;
    let withFix = false;

    const baseRow = studyOps.switchRow('Base prefix');
    const baseBtns = bases.map(b => {
      const btn = studyOps.toggleBtn(b, () => { activeBase = b; render(); });
      baseRow.append(btn);
      return [b, btn];
    });
    const relBtn = studyOps.toggleBtn('Relative', () => { isRelative = true; render(); });
    const absBtn = studyOps.toggleBtn('Absolute', () => { isRelative = false; render(); });
    const fixBtn = studyOps.toggleBtn('Render-time resolve', () => { withFix = !withFix; render(); });
    const modeRow = studyOps.switchRow('Target', relBtn, absBtn);
    if (spec.repair_code) modeRow.append(fixBtn);

    const badgeSlot = el('span', '');
    const compare = studyOps.compareGrid();
    const fixSlot = studyOps.cmdBox();

    function render() {
      baseBtns.forEach(([b, btn]) => pressed(btn, b === activeBase));
      pressed(relBtn, isRelative);
      pressed(absBtn, !isRelative);
      pressed(fixBtn, withFix);
      const entry = studyOps.replayFindEntry(entries, activeBase, isRelative);
      const m1 = withFix ? (entry.mount1_fixed ?? entry.mount1) : entry.mount1;
      const m2 = withFix ? (entry.mount2_fixed ?? entry.mount2) : entry.mount2;
      const drifted = m1 !== m2;
      badgeSlot.replaceChildren(studyOps.pill(studyOps.toneClass(!drifted), drifted ? 'Strict Mode drift' : 'Destination stable'));
      const m2Src = studyOps.replayMount2Source(entry, m1, withFix, isRelative);
      compare.replaceChildren(
        studyOps.replayOutcomeBox('Mount 1 (setup)', m1, entry.base, ' · target ' + entry.target),
        studyOps.replayOutcomeBox('Mount 2 (Strict Mode replay)', m2, m2Src, drifted ? ' · drifted' : ' · unchanged'),
      );
      const extras = withFix && spec.repair_code ? [studyOps.renderCode(spec.repair_code)] : [];
      fixSlot.replaceChildren(...extras);
    }

    const head = studyOps.widgetHead('Strict Mode replay · ' + (spec.component ?? 'component'), badgeSlot, baseRow, modeRow);
    render();
    return el('div', 'study-widget study-replay-lab', head, compare, fixSlot);
  },
  buffersFormatBytes(n) {
    return Number(n ?? 0).toLocaleString('en-US') + ' B';
  },
  buffersScheduleBadge(sc) {
    if (sc.dominated === true) return studyOps.pill(studyOps.toneClass(false), 'Dominated (+' + studyOps.buffersFormatBytes(sc.delta_bytes) + ')');
    if (sc.breaks === true) return studyOps.pill(studyOps.toneClass(false), 'Pins ' + String(sc.original_chunks_pinned ?? 0) + ' chunks');
    return studyOps.pill(studyOps.toneClass(true), 'Owned / Released');
  },
  buildBuffersLab(spec) {
    const schedules = Array.isArray(spec.schedules) ? spec.schedules : [];
    if (!schedules.length) return null;
    const row = studyOps.switchRow('Copy schedule');
    const badgeSlot = el('span', '');
    const payloadOut = el('code', '');
    const reachableOut = el('code', '');
    const storesOut = el('code', '');
    const detailSlot = studyOps.cmdBox();
    const buttons = schedules.map((sc, idx) =>
      studyOps.toggleBtn(sc.label ?? sc.id, () => pick(idx)),
    );
    row.append(...buttons);

    function pick(idx) {
      const sc = schedules[idx] ?? schedules[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      badgeSlot.replaceChildren(studyOps.buffersScheduleBadge(sc));
      payloadOut.textContent = studyOps.buffersFormatBytes(sc.payload_bytes);
      reachableOut.textContent = studyOps.buffersFormatBytes(sc.reachable_bytes);
      storesOut.textContent = String(sc.backing_stores ?? 0) + ' stores (' + String(sc.original_chunks_pinned ?? 0) + ' x 64 KiB pinned)';
      const items = [
        studyOps.restartRow('Copied at enqueue', el('code', '', studyOps.buffersFormatBytes(sc.copied_bytes))),
        studyOps.restartRow('Backing stores', storesOut),
      ];
      if (sc.note) items.push(studyOps.note(sc.note));
      detailSlot.replaceChildren(...items);
    }

    const head = studyOps.widgetHead('Backing-buffer retention', badgeSlot, row);
    const compare = studyOps.compareGrid(
      studyOps.chunkBox('Queued payload', payloadOut),
      studyOps.chunkBox('Reachable backing bytes', reachableOut),
    );
    pick(0);
    return el('div', 'study-widget study-buffers-lab', head, compare, detailSlot);
  },
  bindingsSlotRow(row) {
    const misbound = row.status === 'misbound';
    const ok = row.status === 'ok';
    const cls = misbound ? studyOps.toneClass(false) : ok ? studyOps.toneClass(true) : studyOps.neutralClass();
    const tag = misbound ? 'Shifted' : ok ? 'Preserved' : String(row.status ?? 'removed');
    return el('div', 'study-ci-row study-bindings-row',
      studyOps.pill(cls, tag),
      studyOps.codePath(String(row.name ?? '')),
      studyOps.note(String(row.original ?? '') + ' → ' + String(row.after ?? '')),
    );
  },
  buildBindingsLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    if (!scenarios.length) return null;
    const defaultIdx = Math.max(0, scenarios.findIndex(s => s.id === spec.default_scenario));
    const toggleRow = studyOps.switchRow('Transform view');
    const badgeSlot = el('span', '');
    const summarySlot = studyOps.note('');
    const codeSlot = studyOps.cmdBox();
    const tableSlot = studyOps.listBox();
    const buttons = scenarios.map((sc, idx) =>
      studyOps.toggleBtn(sc.label ?? sc.id, () => pick(idx)),
    );
    toggleRow.append(...buttons);

    function pick(idx) {
      const sc = scenarios[idx] ?? scenarios[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      const breaks = sc.breaks === true;
      badgeSlot.replaceChildren(studyOps.pill(studyOps.toneClass(!breaks), breaks ? 'Misbound' : 'Preserved'));
      summarySlot.textContent = String(sc.summary ?? '');
      codeSlot.replaceChildren(studyOps.renderCode(String(sc.code ?? '')));
      const slots = Array.isArray(sc.slots) ? sc.slots : [];
      tableSlot.replaceChildren(...slots.map(r => studyOps.bindingsSlotRow(r)));
    }

    const head = studyOps.widgetHead('Array-destructuring elision · ' + (spec.function_name ?? 'transform'), badgeSlot, toggleRow);
    const tableWrap = studyOps.listPane('Slot mapping', tableSlot);
    pick(defaultIdx);
    return el('div', 'study-widget study-bindings-lab', head, summarySlot, codeSlot, tableWrap);
  },
  leaseFormatMs(ms) {
    if (ms === null || ms === undefined) return '∞';
    const n = Number(ms);
    if (n >= 1000 && n % 1000 === 0) return String(n / 1000) + 's';
    return n.toLocaleString('en-US') + 'ms';
  },
  leaseEvalState(spec, controls) {
    const expireMs = Number(spec.expire_ms ?? 60000);
    if (controls.stall) {
      return {applyMs: null, expireMs, verdict: 'stall', gapMs: expireMs, marginMs: 0};
    }
    const renewMs = Number(spec.renew_ms ?? 20000);
    const k = Number(controls.failedAttempts ?? 0);
    const waits = k + 1;
    const applyMs = spec.blocking_reply_wait
      ? controls.replyMs + waits * renewMs + waits * controls.jitterMs + k * controls.failedMs + controls.outboundMs
      : waits * renewMs + controls.jitterMs + controls.outboundMs;
    let verdict = 'safe';
    if (applyMs > expireMs) verdict = 'gap';
    else if (applyMs === expireMs) verdict = 'tie';
    return {
      applyMs,
      expireMs,
      verdict,
      gapMs: Math.max(0, applyMs - expireMs),
      marginMs: Math.max(0, expireMs - applyMs),
    };
  },
  leaseVerdictPill(state, tieOrder) {
    if (state.verdict === 'stall') return studyOps.pill(studyOps.toneClass(false), 'Unanswered reply stall');
    if (state.verdict === 'gap') return studyOps.pill(studyOps.toneClass(false), 'Gap +' + studyOps.leaseFormatMs(state.gapMs));
    if (state.verdict === 'tie') {
      const ok = tieOrder === 'apply';
      return studyOps.pill(studyOps.toneClass(ok), ok ? 'Tie · Apply wins' : 'Tie · Expiry wins');
    }
    return studyOps.pill(studyOps.toneClass(true), 'Safe (−' + studyOps.leaseFormatMs(state.marginMs) + ')');
  },
  leaseTimelineBar(state, tieOrder) {
    const scale = Math.max(state.expireMs, state.applyMs ?? state.expireMs, 1) * 1.08;
    const expirePct = Math.min(100, Math.round((state.expireMs / scale) * 100));
    const fillPct = state.applyMs === null ? 100 : Math.min(100, Math.round((state.applyMs / scale) * 100));
    const ok = state.verdict === 'safe' || (state.verdict === 'tie' && tieOrder === 'apply');
    const fill = el('div', 'study-lease-fill ' + (ok ? 'study-lease-ok' : 'study-lease-bad'));
    fill.style.width = fillPct + '%';
    const marker = el('div', 'study-lease-deadline');
    marker.style.left = expirePct + '%';
    marker.title = 'Server expiry: ' + studyOps.leaseFormatMs(state.expireMs);
    return el('div', 'study-lease-track', fill, marker);
  },
  leaseSlider(opts) {
    const valSpan = el('code', 'study-lease-val', studyOps.leaseFormatMs(opts.value));
    const input = document.createElement('input');
    input.type = 'range';
    input.className = 'study-restart-slider';
    input.min = String(opts.min);
    input.max = String(opts.max);
    input.step = String(opts.step);
    input.value = String(opts.value);
    input.setAttribute(ariaLabel, opts.label);
    input.oninput = () => {
      const next = Number(input.value);
      valSpan.textContent = studyOps.leaseFormatMs(next);
      opts.onChange(next);
    };
    const wrap = el('label', 'study-lease-slider',
      el('span', 'study-lease-slider-head', studyOps.label(opts.label), valSpan),
      input,
    );
    const set = (v) => {
      input.value = String(v);
      valSpan.textContent = studyOps.leaseFormatMs(v);
    };
    return {wrap, set};
  },
  leaseOutcomeText(state, tieOrder, sc, guarded) {
    if (sc && !sc.custom) {
      return tieOrder === 'apply' ? String(sc.apply_wins_outcome ?? sc.summary ?? '') : String(sc.expire_wins_outcome ?? sc.summary ?? '');
    }
    if (state.verdict === 'stall') return 'Renewal stalled (R = ∞); server expires ' + guarded + ' at ' + studyOps.leaseFormatMs(state.expireMs) + '.';
    if (state.verdict === 'gap') {
      return 'Server expires ' + guarded + ' at ' + studyOps.leaseFormatMs(state.expireMs) + ' before renewal applies at ' + studyOps.leaseFormatMs(state.applyMs) + '.';
    }
    if (state.verdict === 'tie') {
      return tieOrder === 'apply'
        ? 'At ' + studyOps.leaseFormatMs(state.expireMs) + ', apply cancels expiry timer and keeps ' + guarded + ' held.'
        : 'At ' + studyOps.leaseFormatMs(state.expireMs) + ', expiry fires first and releases ' + guarded + '.';
    }
    return 'Renewal completes at ' + studyOps.leaseFormatMs(state.applyMs) + ' with ' + studyOps.leaseFormatMs(state.marginMs) + ' margin.';
  },
  buildLeaseLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    if (!scenarios.length) return null;
    const defaultIdx = Math.max(0, scenarios.findIndex(s => s.id === spec.default_scenario));
    const guarded = String(spec.guarded_state ?? 'lease state');
    const expireMax = Math.max(Number(spec.expire_ms ?? 60000), 10000);
    let activeIdx = defaultIdx;
    let tieOrder = 'expire';
    let controls = {stall: false, replyMs: 5000, jitterMs: 2000, failedAttempts: 1, failedMs: 6000, outboundMs: 6000};

    const scRow = studyOps.switchRow('Lease scenario');
    const scBtns = scenarios.map((sc, idx) => studyOps.toggleBtn(sc.label ?? sc.id, () => loadScenario(idx)));
    scRow.append(...scBtns);

    const applyBtn = studyOps.toggleBtn('Apply wins', () => { tieOrder = 'apply'; render(); });
    const expireBtn = studyOps.toggleBtn('Expiry wins', () => { tieOrder = 'expire'; render(); });
    const tieRow = studyOps.switchRow('Tie-breaker order');
    tieRow.append(applyBtn, expireBtn);

    const onAdjust = () => {
      activeIdx = -1;
      controls.stall = false;
      render();
    };
    const rSlider = studyOps.leaseSlider({label: 'Reply R', min: 0, max: expireMax, step: 500, value: 5000, onChange: v => { controls.replyMs = v; onAdjust(); }});
    const jSlider = studyOps.leaseSlider({label: 'Wake jitter J', min: 0, max: 10000, step: 250, value: 2000, onChange: v => { controls.jitterMs = v; onAdjust(); }});
    const fSlider = studyOps.leaseSlider({label: 'Failed attempt F', min: 0, max: 20000, step: 1, value: 6000, onChange: v => { controls.failedMs = v; onAdjust(); }});
    const uSlider = studyOps.leaseSlider({label: 'Outbound U', min: 0, max: 20000, step: 500, value: 6000, onChange: v => { controls.outboundMs = v; onAdjust(); }});
    const sliderGrid = el('div', 'study-restart-grid', rSlider.wrap, jSlider.wrap, fSlider.wrap, uSlider.wrap);

    const badgeSlot = el('span', '');
    const barSlot = el('div', 'study-lease-bar-wrap');
    const applyOut = el('code', '');
    const expireOut = el('code', '');
    const detailSlot = studyOps.cmdBox();

    function loadScenario(idx) {
      const sc = scenarios[idx] ?? scenarios[0];
      activeIdx = idx;
      controls = {
        stall: sc.stall === true,
        replyMs: Number(sc.reply_ms ?? 0),
        jitterMs: Number(sc.jitter_ms ?? 0),
        failedAttempts: Number(sc.failed_attempts ?? 0),
        failedMs: Number(sc.failed_ms ?? 0),
        outboundMs: Number(sc.outbound_ms ?? 0),
      };
      rSlider.set(controls.replyMs);
      jSlider.set(controls.jitterMs);
      fSlider.set(controls.failedMs);
      uSlider.set(controls.outboundMs);
      render();
    }

    function render() {
      scBtns.forEach((btn, i) => pressed(btn, i === activeIdx));
      pressed(applyBtn, tieOrder === 'apply');
      pressed(expireBtn, tieOrder === 'expire');
      const sc = activeIdx >= 0 ? scenarios[activeIdx] : {custom: true};
      const state = studyOps.leaseEvalState(spec, controls);
      badgeSlot.replaceChildren(studyOps.leaseVerdictPill(state, tieOrder));
      barSlot.replaceChildren(studyOps.leaseTimelineBar(state, tieOrder));
      applyOut.textContent = studyOps.leaseFormatMs(state.applyMs) + ' (k = ' + String(controls.failedAttempts) + ')';
      expireOut.textContent = studyOps.leaseFormatMs(state.expireMs);
      const outcome = studyOps.leaseOutcomeText(state, tieOrder, sc, guarded);
      const rows = [studyOps.note(outcome)];
      const timeline = activeIdx >= 0 && Array.isArray(sc.timeline) ? sc.timeline : [];
      for (const evt of timeline) {
        rows.push(el('div', 'study-lease-event',
          el('code', 'study-lease-val', studyOps.leaseFormatMs(evt.time_ms)),
          studyOps.note(String(evt.label ?? '')),
        ));
      }
      detailSlot.replaceChildren(...rows);
    }

    const title = 'Lease deadline race · ' + String(spec.renewer_name ?? 'renewer') + ' → ' + String(spec.holder_name ?? 'holder');
    const head = studyOps.widgetHead(title, badgeSlot, scRow, tieRow);
    const compare = studyOps.compareGrid(
      studyOps.chunkBox('Renewal completion G', applyOut),
      studyOps.chunkBox('Server expiry deadline', expireOut),
    );
    loadScenario(defaultIdx);
    return el('div', 'study-widget study-leases-lab', head, barSlot, compare, sliderGrid, detailSlot);
  },
  bodiesRespRow(row) {
    const abandoned = row.abandoned === true;
    const rejected = row.state === 'cancel_rejected';
    const cls = abandoned ? studyOps.toneClass(false) : rejected ? studyOps.neutralClass() : studyOps.toneClass(true);
    const tag = abandoned ? 'Abandoned' : String(row.state ?? 'unknown');
    const events = Array.isArray(row.events) ? row.events.join(' → ') : '';
    const site = row.abandoned_site ? ' @ ' + String(row.abandoned_site) : '';
    return el('div', 'study-ci-row study-bodies-row',
      studyOps.pill(cls, tag),
      studyOps.codePath(String(row.id ?? '')),
      studyOps.note(events + site),
    );
  },
  bodiesTraceBadge(tr) {
    if (tr.abandoned_count > 0) return studyOps.pill(studyOps.toneClass(false), String(tr.abandoned_count) + ' abandoned');
    if (tr.primary_error_masked === true) return studyOps.pill(studyOps.toneClass(false), 'Primary error masked');
    if (tr.opaque) return studyOps.pill(studyOps.neutralClass(), 'Opaque');
    return studyOps.pill(studyOps.toneClass(true), 'Clean');
  },
  buildBodiesLab(spec) {
    const traces = Array.isArray(spec.traces) ? spec.traces : [];
    if (!traces.length) return null;
    const redirects = Array.isArray(spec.redirects) && spec.redirects.length ? spec.redirects : [0];
    const endings = Array.isArray(spec.endings) && spec.endings.length ? spec.endings : [{id: 'drained_ok', label: '200 OK drained'}];
    const outcomes = Array.isArray(spec.cancel_outcomes) && spec.cancel_outcomes.length
      ? spec.cancel_outcomes
      : [{id: 'cancel_succeeds', label: 'Cancel fulfills'}];
    let activeRedir = spec.default_redirects ?? redirects[0];
    let activeEnding = spec.default_ending ?? endings[0].id;
    let activeOutcome = spec.default_cancel_outcome ?? outcomes[0].id;

    const redirRow = studyOps.switchRow('Redirects');
    const redirBtns = redirects.map(n => {
      const btn = studyOps.toggleBtn(String(n), () => { activeRedir = n; render(); });
      redirRow.append(btn);
      return [n, btn];
    });
    const endRow = studyOps.switchRow('Final response');
    const endBtns = endings.map(e => {
      const btn = studyOps.toggleBtn(e.label, () => { activeEnding = e.id; render(); });
      endRow.append(btn);
      return [e.id, btn];
    });
    const outRow = studyOps.switchRow('Cancel outcome');
    const outBtns = outcomes.map(o => {
      const btn = studyOps.toggleBtn(o.label, () => { activeOutcome = o.id; render(); });
      outRow.append(btn);
      return [o.id, btn];
    });

    const badgeSlot = el('span', '');
    const listSlot = studyOps.listBox();

    function render() {
      redirBtns.forEach(([n, btn]) => pressed(btn, n === activeRedir));
      endBtns.forEach(([id, btn]) => pressed(btn, id === activeEnding));
      outBtns.forEach(([id, btn]) => pressed(btn, id === activeOutcome));
      const tr = traces.find(t => t.redirects === activeRedir && t.ending === activeEnding && t.cancel_outcome === activeOutcome) ?? traces[0];
      badgeSlot.replaceChildren(studyOps.bodiesTraceBadge(tr));
      const rows = Array.isArray(tr.responses) ? tr.responses : [];
      listSlot.replaceChildren(...rows.map(r => studyOps.bodiesRespRow(r)));
    }

    const controls = redirects.length > 1 ? [redirRow, endRow, outRow] : [endRow, outRow];
    const head = studyOps.widgetHead('Response-body ownership · ' + String(spec.entry_name ?? 'fetch'), badgeSlot, ...controls);
    const listWrap = studyOps.listPane('Response identities', listSlot);
    render();
    return el('div', 'study-widget study-bodies-lab', head, listWrap);
  },
  redactionPairRows(a, b) {
    return studyOps.cmdBox(
      studyOps.restartRow('MARK_A', el('code', '', String(a ?? ''))),
      studyOps.restartRow('MARK_B', el('code', '', String(b ?? ''))),
    );
  },
  buildRedactionLab(spec) {
    const paths = Array.isArray(spec.paths) ? spec.paths : [];
    if (!paths.length) return null;
    const defaultIdx = Math.max(0, paths.findIndex(p => p.id === spec.default_path));
    const row = studyOps.switchRow('Property path');
    const badgeSlot = el('span', '');
    const inspectSlot = el('div', '');
    const jsonSlot = el('div', '');
    const detailSlot = studyOps.cmdBox();
    const buttons = paths.map((p, idx) => studyOps.toggleBtn(p.label ?? p.id, () => pick(idx)));
    row.append(...buttons);

    function pick(idx) {
      const p = paths[idx] ?? paths[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      const sinkExposed = p.inspect_exposed === true && spec.sink_prints_symbols !== false;
      badgeSlot.replaceChildren(studyOps.pill(studyOps.toneClass(!sinkExposed), sinkExposed ? 'Exposed' : 'Masked'));
      inspectSlot.replaceChildren(studyOps.redactionPairRows(p.inspect_a, p.inspect_b));
      jsonSlot.replaceChildren(studyOps.redactionPairRows(p.json_a, p.json_b));
      detailSlot.replaceChildren(studyOps.note(String(p.summary ?? '')));
    }

    const head = studyOps.widgetHead('Log redaction traversal · ' + String(spec.redactor_name ?? 'redactor'), badgeSlot, row);
    const compare = studyOps.compareGrid(
      studyOps.chunkBox('util.inspect / console.log', inspectSlot),
      studyOps.chunkBox('JSON.stringify', jsonSlot),
    );
    pick(defaultIdx);
    return el('div', 'study-widget study-redaction-lab', head, compare, detailSlot);
  },
  schemaVerdictRow(label, accepted, expected) {
    if (accepted === null || accepted === undefined) {
      return studyOps.restartRow(label, studyOps.pill(studyOps.neutralClass(), 'n/a'));
    }
    const ok = expected === null ? accepted === true : accepted === expected;
    return studyOps.restartRow(label, studyOps.pill(studyOps.toneClass(ok), accepted ? 'Accept' : 'Reject'));
  },
  buildSchemaLab(spec) {
    const inputs = Array.isArray(spec.inputs) ? spec.inputs : [];
    const orders = Array.isArray(spec.orders) ? spec.orders : [];
    const cells = Array.isArray(spec.cells) ? spec.cells : [];
    if (!inputs.length || !orders.length || !cells.length) return null;
    let activeInput = spec.default_input ?? inputs[0].id;
    let activeOrder = spec.default_order ?? orders[0].id;

    const inputRow = studyOps.switchRow('Input object');
    const inputBtns = inputs.map(inp => {
      const btn = studyOps.toggleBtn(inp.label ?? inp.id, () => { activeInput = inp.id; render(); });
      inputRow.append(btn);
      return [inp.id, btn];
    });
    const orderRow = studyOps.switchRow('Operand order');
    const orderBtns = orders.map(ord => {
      const btn = studyOps.toggleBtn(ord.label ?? ord.id, () => { activeOrder = ord.id; render(); });
      orderRow.append(btn);
      return [ord.id, btn];
    });

    const badgeSlot = el('span', '');
    const membersSlot = el('div', '');
    const composeSlot = el('div', '');
    const detailSlot = studyOps.cmdBox();

    function render() {
      inputBtns.forEach(([id, btn]) => pressed(btn, id === activeInput));
      orderBtns.forEach(([id, btn]) => pressed(btn, id === activeOrder));
      const ord = orders.find(o => o.id === activeOrder) ?? orders[0];
      const cell = cells.find(c => c.input === activeInput && c.order === activeOrder) ?? cells[0];
      const bad = cell.false_accept === true;
      badgeSlot.replaceChildren(studyOps.pill(studyOps.toneClass(!bad), bad ? 'False accept' : 'Agrees'));
      membersSlot.replaceChildren(studyOps.cmdBox(
        studyOps.schemaVerdictRow('Member 1 · ' + String(ord.left_desc ?? 'left'), cell.member1, null),
        studyOps.schemaVerdictRow('Member 2 · ' + String(ord.right_desc ?? 'right'), cell.member2, null),
      ));
      composeSlot.replaceChildren(studyOps.cmdBox(
        studyOps.schemaVerdictRow('Conjunction (imported)', cell.conjunction, cell.expected),
        studyOps.schemaVerdictRow('Exported schema', cell.exported, cell.expected),
      ));
      detailSlot.replaceChildren(studyOps.note(String(cell.summary ?? '')));
    }

    const head = studyOps.widgetHead('Schema composition boundary · ' + String(spec.importer_name ?? 'allOf'), badgeSlot, inputRow, orderRow);
    const compare = studyOps.compareGrid(
      studyOps.chunkBox('Isolated members', membersSlot),
      studyOps.chunkBox('Composed & exported', composeSlot),
    );
    render();
    return el('div', 'study-widget study-schema-lab', head, compare, detailSlot);
  },
  scopesStepRow(step) {
    const mismatch = step.mismatch === true;
    const tag = mismatch
      ? 'Wrong (' + String(step.actual_active ?? '') + ' ≠ ' + String(step.expected_active ?? '') + ')'
      : 'OK (' + String(step.actual_active ?? '') + ')';
    const detail = 'chain: ' + String(step.chain ?? '') + ' · ' + String(step.cleanup ?? '');
    return el('div', 'study-ci-row study-scopes-row',
      studyOps.pill(studyOps.toneClass(!mismatch), tag),
      studyOps.codePath(String(step.op ?? '')),
      studyOps.note(detail),
    );
  },
  scopesBadge(sc) {
    if (sc.quiescence_hidden === true) return studyOps.pill(studyOps.toneClass(false), 'Quiescence-hidden leak');
    if (sc.breaks === true) return studyOps.pill(studyOps.toneClass(false), 'Wrong owner');
    return studyOps.pill(studyOps.toneClass(true), 'Clean');
  },
  buildScopesLab(spec) {
    const scenarios = Array.isArray(spec.scenarios) ? spec.scenarios : [];
    if (!scenarios.length) return null;
    const defaultIdx = Math.max(0, scenarios.findIndex(s => s.id === spec.default_scenario));
    const row = studyOps.switchRow('Schedule');
    const badgeSlot = el('span', '');
    const listSlot = studyOps.listBox();
    const detailSlot = studyOps.cmdBox();
    const buttons = scenarios.map((sc, idx) => studyOps.toggleBtn(sc.label ?? sc.id, () => pick(idx)));
    row.append(...buttons);

    function pick(idx) {
      const sc = scenarios[idx] ?? scenarios[0];
      buttons.forEach((btn, i) => pressed(btn, i === idx));
      badgeSlot.replaceChildren(studyOps.scopesBadge(sc));
      const steps = Array.isArray(sc.steps) ? sc.steps : [];
      listSlot.replaceChildren(...steps.map(st => studyOps.scopesStepRow(st)));
      detailSlot.replaceChildren(studyOps.note(String(sc.summary ?? '')));
    }

    const head = studyOps.widgetHead('Scope ownership · ' + String(spec.scope_name ?? 'scope'), badgeSlot, row);
    const listWrap = studyOps.listPane('Predecessor chain & cleanup attachment', listSlot);
    pick(defaultIdx);
    return el('div', 'study-widget study-scopes-lab', head, listWrap, detailSlot);
  },
  buildInteractive(spec) {
    if (!spec || typeof spec.kind !== 'string') return null;
    if (spec.kind === 'chunks') return studyOps.buildChunksLab(spec);
    if (spec.kind === 'restart') return studyOps.buildRestartLab(spec);
    if (spec.kind === 'consumers') return studyOps.buildConsumersLab(spec);
    if (spec.kind === 'ci') return studyOps.buildCiLab(spec);
    if (spec.kind === 'parity') return studyOps.buildParityLab(spec);
    if (spec.kind === 'wake') return studyOps.buildWakeLab(spec);
    if (spec.kind === 'memo') return studyOps.buildMemoLab(spec);
    if (spec.kind === 'fields') return studyOps.buildFieldsLab(spec);
    if (spec.kind === 'replay') return studyOps.buildReplayLab(spec);
    if (spec.kind === 'buffers') return studyOps.buildBuffersLab(spec);
    if (spec.kind === 'bindings') return studyOps.buildBindingsLab(spec);
    if (spec.kind === 'leases') return studyOps.buildLeaseLab(spec);
    if (spec.kind === 'bodies') return studyOps.buildBodiesLab(spec);
    if (spec.kind === 'redaction') return studyOps.buildRedactionLab(spec);
    if (spec.kind === 'schema') return studyOps.buildSchemaLab(spec);
    if (spec.kind === 'scopes') return studyOps.buildScopesLab(spec);
    return null;
  },
  buildAlternatives(alts) {
    if (!Array.isArray(alts) || !alts.length) return null;
    const bar = studyOps.switchRow('Scenario alternatives');
    const panel = el('div', 'study-alt-panel');
    const buttons = alts.map((alt, idx) => {
      const dot = el('span', 'study-alt-dot ' + (alt.breaks ? 'study-dot-bad' : 'study-dot-ok'));
      const btn = studyOps.makeBtn(dot, 'study-toggle-btn study-alt-btn', () => select(idx));
      btn.dataset.altId = alt.id;
      btn.append(el('span', '', alt.label));
      bar.append(btn);
      return btn;
    });

    function select(idx) {
      const alt = alts[idx];
      if (!alt) return;
      for (const [i, btn] of buttons.entries()) pressed(btn, i === idx);
      const kids = [
        el('div', 'study-alt-head',
          studyOps.pill(studyOps.toneClass(!alt.breaks), alt.breaks ? 'Breaks' : 'Safe'),
          el('span', 'study-alt-summary', alt.summary),
        ),
      ];
      if (alt.highlight) kids.push(el('p', 'study-highlight', alt.highlight));
      if (Array.isArray(alt.outcome) && alt.outcome.length) {
        const list = el('ul', 'study-list');
        for (const line of alt.outcome) list.append(el('li', '', line));
        kids.push(list);
      }
      if (alt.code) kids.push(studyOps.renderCode(alt.code));
      panel.replaceChildren(...kids);
    }

    select(0);
    return el('div', 'study-alts', studyOps.label('Scenarios'), bar, panel);
  },
  buildSites(sites) {
    if (!Array.isArray(sites) || !sites.length) return null;
    const box = el('div', 'study-sites', studyOps.label('Sites'));
    for (const s of sites) {
      const row = el('div', 'study-site',
        el('code', 'study-site-loc', s.path + ':' + s.line + ':' + s.column),
        el('span', 'study-site-label', s.label),
      );
      if (s.excerpt) row.append(studyOps.renderCode(s.excerpt));
      box.append(row);
    }
    return box;
  },
  buildMetadataList(item) {
    const rows = [];
    if (item.scope) rows.push(['Scope', item.scope]);
    if (item.coverage) rows.push(['Coverage', item.coverage]);
    if (Array.isArray(item.assumptions) && item.assumptions.length) {
      rows.push(['Assumptions', item.assumptions.join('; ')]);
    }
    if (item.unknown_reason) rows.push(['Unknown reason', item.unknown_reason]);
    if (!rows.length) return null;
    const dl = el('dl', 'study-meta-dl');
    for (const [k, v] of rows) dl.append(el('dt', '', k), el('dd', '', v));
    return dl;
  },
  buildMetadata(item) {
    const dl = studyOps.buildMetadataList(item);
    return dl ? expand('Scope & assumptions', () => dl, false) : null;
  },
  buildMetrics(item) {
    if (!Array.isArray(item.summary_metrics) || !item.summary_metrics.length) return null;
    const strip = el('div', 'study-metrics');
    for (const [label, value] of item.summary_metrics) {
      strip.append(el('div', 'study-metric', el('span', 'study-metric-key', label), el('span', 'study-metric-val', value)));
    }
    return strip;
  },
  buildCardBody(item, inlineMeta) {
    const parts = [];
    const alts = studyOps.buildAlternatives(item.alternatives);
    if (alts) parts.push(alts);
    if (item.input) {
      parts.push(el('div', 'study-input-row', studyOps.label('Input'), el('code', 'input', item.input)));
    }
    const sites = studyOps.buildSites(item.sites);
    if (sites) parts.push(sites);
    if (Array.isArray(item.observations) && item.observations.length) {
      const obsList = el('ul', 'study-list');
      for (const line of item.observations) obsList.append(el('li', '', line));
      parts.push(el('div', 'study-observations', studyOps.label('Observations'), obsList));
    }
    const meta = inlineMeta ? studyOps.buildMetadataList(item) : studyOps.buildMetadata(item);
    if (meta) parts.push(meta);
    return parts;
  },
  buildCard(item) {
    const card = el('article', 'study-card');
    card.dataset.studyId = item.id;
    card.dataset.studyKind = item.study;
    card.dataset.studyStatus = item.status;
    const statusCls = item.status === 'witness' ? studyOps.toneClass(false)
      : item.status === 'exhaustive_within_scope' ? studyOps.toneClass(true) : studyOps.neutralClass();
    const top = el('div', 'study-card-head',
      el('div', 'study-card-tags',
        el('span', 'study-pill study-kind-pill', item.study),
        studyOps.pill(statusCls, studyOps.statusLabel(item.status)),
      ),
      el('h2', '', item.title),
    );
    card.append(top);
    if (item.headline) card.append(el('p', 'study-headline', item.headline));
    const metrics = studyOps.buildMetrics(item);
    const widget = studyOps.buildInteractive(item.interactive);
    if (widget) {
      if (metrics) card.append(metrics);
      card.append(widget, ...studyOps.buildCardBody(item, false));
      return card;
    }
    const evidence = studyOps.buildCardBody(item, true);
    if (metrics) evidence.unshift(metrics);
    if (evidence.length) {
      card.append(expand('Evidence', () => el('div', 'study-evidence', ...evidence), false));
    }
    return card;
  },
  formatDuration(ms) {
    if (ms < 1000) return Math.round(ms) + ' ms';
    return (ms / 1000).toFixed(ms < 10000 ? 1 : 0) + ' s';
  },
  buildHeader(cases) {
    const timing = 'analysis ' + studyOps.formatDuration(data.analysis_ms ?? 0) +
      ' · study ' + studyOps.formatDuration(data.study_ms ?? 0);
    const rev = data.base && data.head
      ? studyOps.shortRev(data.base) + ' → ' + studyOps.shortRev(data.head)
      : studyOps.shortRev(data.head);
    const pills = [
      el('span', 'study-pill study-kind-pill', data.study),
      el('span', 'study-pill study-pill-neutral', count(cases.length, 'case')),
      el('span', 'study-muted', timing),
    ];
    if (rev) pills.push(el('code', 'study-rev', rev));
    return el('section', 'study-header',
      el('div', 'study-header-top',
        el('h2', '', (data.repo ?? 'Repository') + ' · Study Laboratory'),
        el('div', 'study-badge-row', ...pills),
      ),
    );
  },
  mount() {
    aside.hidden = true;
    document.body.classList.remove('focused');
    document.body.classList.add('study-mode');
    const cases = Array.isArray(data.cases) ? data.cases : [];
    const lab = el('div', 'study-lab', studyOps.buildHeader(cases));
    if (!cases.length) {
      lab.append(el('div', 'study-empty',
        el('h3', '', '0 cases found'),
        el('p', 'study-muted', 'No witness or study case matched for --study ' + data.study + '.'),
      ));
    } else {
      for (const item of cases) lab.append(studyOps.buildCard(item));
    }
    byId('results').replaceChildren(lab);
  },
};

if (data && typeof data.study === 'string') {
  studyOps.mount();
} else {
  restore();
}
