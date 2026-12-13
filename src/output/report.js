'use strict';

function byId(id) {
  const node = document.getElementById(id);
  if (!node) throw new Error('Missing report element ' + id);
  return node;
}
const data = JSON.parse(byId('slopzero-data').textContent);
const { findings, moves, plan, paths } = data;
const patches = new Map(plan.patches.map(p => [p.id, p.files]));
const pageSize = 10;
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
  System: 'M3 4H21V16H3ZM12 16V20M8 20H16',
  Light: 'M12 2V4M12 20V22M2 12H4M20 12H22M5 5L6.5 6.5M17.5 17.5L19 19M5 19L6.5 17.5M17.5 6.5L19 5M17 12a5 5 0 1 1-10 0a5 5 0 1 1 10 0',
  Dark: 'M21 13A9 9 0 0 1 11 3a9 9 0 1 0 10 10Z',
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
  link: 'M9 15 15 9M10 7 13 4A5 5 0 0 1 20 11L17 14M14 17 11 20A5 5 0 0 1 4 13L7 10',
  check: 'M4 13 9 18 20 6',
  arrow: 'M4 12H20M14 6L20 12L14 18',
  left: 'M15 6 9 12 15 18',
  right: 'M9 6 15 12 9 18',
  menu: 'M4 7H20M4 12H20M4 17H20',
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

const appearances = Array.from(byId('theme').children);
function appearance(mode) {
  document.documentElement.dataset.theme = mode;
  for (const item of appearances) pressed(item, item.textContent === mode);
}
function preferences() {
  try {
    const saved = window.localStorage.getItem('slopzero.theme');
    return appearances.some(item => item.textContent === saved) ? saved : 'System';
  } catch {
    // File origins can deny persistent storage.
    return 'System';
  }
}
function selectTheme(event) {
  const item = event.currentTarget;
  if (!(item instanceof HTMLButtonElement)) return;
  const mode = item.textContent;
  appearance(mode);
  try {
    localStorage.setItem('slopzero.theme', mode);
  } catch {
    // A private window can reject writes.
    document.documentElement.dataset.preference = 'temporary';
  }
}
for (const item of appearances) {
  item.prepend(icon(item.textContent));
  item.onclick = selectTheme;
}
byId('search').prepend(icon('search'));
byId('options').prepend(icon('menu'));
appearance(preferences());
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
  for (const [i, row] of data.rows.entries()) {
    const item = findings[i];
    const steps = (item.trace ?? []).concat(item.evidence?.safe?.trace ?? []);
    for (const [j, step] of steps.entries()) {
      step.source = source(row[3][j][3]);
      step.mark = row[5][j];
    }
    item.source = source(row[4]);
    item.mark = row[6];
  }
}
unpack();

function count(n, noun) {
  return n + ' ' + noun + (n === 1 ? '' : 's');
}

function link(id, label) {
  const anchor = el('a', '', label);
  anchor.href = '#' + id;
  return anchor;
}

function clipped(text, limit = 110) {
  if (text.length <= limit) return text;
  const head = text.slice(0,limit);
  const boundary = head.lastIndexOf(' ');
  return (boundary > limit * .6 ? head.slice(0,boundary) : head) + '…';
}

// Keep long type signatures, path inventories and rule explanations available verbatim.
const clauseEnd = /: |; |\. /;
function headline(f) {
  const title = f.message;
  if (f.rule === 'module-cycle') return clipped(title.split(': ')[0]);
  if (f.trace?.length && title.includes(': ')) {
    const prefix = title.split(': ')[0];
    if (prefix.length > 24) return clipped(prefix);
  }
  if (title.length <= 110) return title;
  const clause = title.split(clauseEnd)[0];
  return clause.length >= 24 && clause.length < 110 ? clause : clipped(title);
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
  const row = el('div', 'location', el('span', '', pathLabel(item.path), pos));
  if (item.function && item.function !== 'an anonymous function') row.append(el('code', 'function', item.function));
  row.append(copyButton('Copy location',item.path + pos,true));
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

function trace(item) {
  const safe = item.evidence?.safe;
  const length = Math.max(item.trace.length, safe?.trace.length ?? 0);
  let index = length - 1;
  const step = el('div','paired');
  step.setAttribute('aria-live', 'polite');
  const ordinal = el('span');
  const prev = named(button(icon('left'), () => show(index - 1)), 'Previous step');
  const next = named(button(icon('right'), () => show(index + 1)), 'Next step');
  const header = el('div', 'tools', ordinal, prev, next);
  const box = el('div', 'trace', header, step);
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

function detail(f) {
  const box = el('div', 'detail');
  if (f.trace?.length) box.append(trace(f));
  else {
    box.append(sourceBlock(f));
    if (f.traceInput != null) box.append(el('code', 'input', 'Input  ' + clipped(f.traceInput)));
  }
  const edits = forFinding.get(f.key) ?? [];
  const move = edits.find(i => included.has(i));
  if (f.help && move == null) box.append(el('p','help',icon('arrow'),prose(f.help)));
  const actions = el('div','actions');
  if (edits.length) {
    const id = move ?? edits[0];
    const group = groups.find(g => g.some(e => e.move === id));
    const label = prose(clipped(moveTitle(moves[id])));
    if (move == null) label.prepend('Alternative · ');
    const review = expand(label,() => moveBody(group.find(e => e.move === id),group,f.help),false);
    review.className = 'action';
    actions.append(review);
  }
  const observations = [...(f.trace ?? []),...(f.evidence?.safe?.trace ?? [])];
  const longInput = f.traceInput?.length > 110 || f.evidence?.safe?.traceInput?.length > 110;
  const values = longInput || observations.some(t => Object.keys(t.changes ?? {}).length > 0 || t.note.length > 110);
  const related = f.witness.length > 0 || f.links.some(l => l.relation !== 'on');
  if (related || values || f.evidence?.reason || headline(f) !== f.message) {
    actions.append(expand('Evidence', () => evidence(f), false));
  }
  if (actions.childElementCount) box.append(actions);
  return box;
}

function finding(f, first) {
  const meta = el('div','meta',badge(f.priority),el('code','',f.rule));
  meta.append(named(link('f-' + f.index,icon('link')), 'Link to finding'));
  const heading = el(first ? 'h2' : 'h3','',prose(headline(f)));
  const box = el('article','finding',meta);
  if (first) box.append(heading, detail(f));
  else {
    const label = el('span','finding-title',heading,el('bdi','where',shortPath(f.path) + ':' + f.span.line));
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
    else meta.append(copyButton('Copy path',t.path,true));
    content.append(meta);
    if (Number.isInteger(t.move) && routes.has('m-'+t.move)) content.append(link('m-'+t.move,'Review edit'));
    if (t.move?.blocked_by) content.append(el('p','',prose(t.move.blocked_by.reason)));
    for (const hint of t.help) content.append(el('p','help',prose(hint)));
    if (t.members.length) content.append(expand(count(t.members.length,'finding'),() => relatedFindings(t.members),false));
    return content;
  };
  return el('article','',expand(heading, body, t.priority <= 'P2'));
}

function savePatch(bytes) {
  const save = document.createElement('a');
  save.download = 'slopzero.patch';
  save.href = URL.createObjectURL(new Blob([bytes]));
  save.click();
  setTimeout(() => URL.revokeObjectURL(save.href),1000);
}

function copyButton(label, bytes, compact = false) {
  const copy = named(button(icon('copy'), async () => {
    const text = typeof bytes === 'function' ? bytes() : bytes;
    try {
      await navigator.clipboard.writeText(text);
      copy.firstChild.replaceWith(icon('check'));
      copy.classList.add('copied');
      byId('feedback').textContent = 'Copied';
      setTimeout(() => {
        copy.firstChild.replaceWith(icon('copy'));
        copy.classList.remove('copied');
        byId('feedback').textContent = '';
      },1800);
    } catch (error) {
      const field = el('textarea');
      field.readOnly = true;
      field.value = text;
      field.setAttribute(ariaLabel, label);
      const title = error.name === 'NotAllowedError' ? 'Clipboard permission denied' : label;
      const dialog = el('dialog','',el('h3','',title),el('p','','Press Ctrl+C or ⌘C, or choose Copy.'),field);
      dialog.setAttribute(ariaLabel,label);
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
  }),label);
  if (!compact) copy.append(label);
  copy.className = compact ? 'quiet' : 'copy';
  return copy;
}

const wordBoundary = /(\s+|\b)/;
const hunkAddress = /^@@ -(\d+)(?:,\d+)? \+(\d+)/;
function changed(text, other) {
  if (!other) return text;
  const words = text.split(wordBoundary);
  const pair = other.split(wordBoundary);
  let left = 0;
  while (left < words.length && words[left] === pair[left]) left++;
  let right = 0;
  while (right < Math.min(words.length, pair.length) - left && words.at(-right-1) === pair.at(-right-1)) right++;
  const end = words.length - right;
  return el('span', '', words.slice(0,left).join(''), el('mark', '', words.slice(left,end).join('')), words.slice(end).join(''));
}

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

function hunk(text, unified) {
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
      if (unified) view.append(diffLine(a++ + '  ' + b++, 'same', line.slice(1)));
      else view.append(diffLine(a++, 'same', line.slice(1)), diffLine(b++, 'same', line.slice(1)));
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
    const removed = minus.map((s,j) => diffLine(a++, 'removed', changed(s,plus[j])));
    const added = plus.map((s,j) => diffLine(b++, 'added', changed(s,minus[j])));
    appendChange(view, unified, removed, added);
  }
  return view;
}

function filePatch(file) {
  return file.header + file.hunks.join('');
}

const combined = patches.get(plan.endstate.patchId) ?? [];
const nodes = new Map(plan.dag.nodes.map(n => [n.move,n.id]));
const constraints = new Map(plan.constraints.map(n => [n.node,n]));
const moveOf = id => plan.dag.nodes[id].move;
const included = new Set(plan.endstate.included.map(moveOf));
const groups = plan.groups.slice(0,data.scope.top ?? plan.groups.length);
function indexMoves() {
  const forFinding = new Map();
  for (const group of groups) for (const {move} of group) {
    for (const key of new Set([...moves[move].aims,...moves[move].clears])) {
      if (!forFinding.has(key)) forFinding.set(key,[]);
      forFinding.get(key).push(move);
    }
  }

  return forFinding;
}
const forFinding = indexMoves();

function fileName(file) {
  return file.path ?? file.oldPath;
}

function stats(file) {
  const hunks = file.hunks.join('');
  const plus = hunks.match(/^\+/gm)?.length ?? 0;
  const minus = hunks.match(/^-/gm)?.length ?? 0;
  return el('span','stats',el('span','plus','+'+plus),el('span','minus','−'+minus));
}

function diff(file, single, original) {
  const title = el('figcaption','tools',pathLabel(fileName(file)));
  const renamed = file.path && file.path !== file.oldPath;
  const from = file.renamedFrom ?? (renamed && file.oldPath);
  if (from) title.append('From ',pathLabel(from));
  else if (!file.path) title.append('Removed');
  else if (!file.oldPath) title.append('New file');
  title.append(stats(file),copyButton('Copy file',() => filePatch(original),true));
  const body = el('div','changes');
  if (!single) body.append(el('div','split labels',el('b','','Before'),el('b','','After')));
  for (const text of file.hunks) {
    if (file.hunks.length > 1) {
      body.append(el('div','tools hunk',el('code','',text.split('\n',1)[0]),copyButton('Copy hunk',() => file.header+text,true)));
    }
    body.append(hunk(text,single));
  }
  if (file.hunks.length === 1) title.lastChild.setAttribute('aria-description','Copies this hunk and its file header');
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

function patchView(files, parent = [], original = files) {
  const list = el('div','files');
  const split = button('Before / After', () => render(false));
  const unified = button('Unified', () => render(true));
  const modes = el('div','switch',split,unified);
  const tools = el('div','tools review',modes,copyButton('Copy full patch',() => original.map(filePatch).join('')));
  const patch = el('div','patch',tools,list);
  const sources = new Map(files.map(f => [f.header,f]));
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
  let single = matchMedia('(max-width: 720px)').matches;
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
    for (const file of shown) {
      const slot = el('div','file');
      const drawFile = () => slot.append(diff(file,mode,sources.get(file.header)));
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
    delete:'Remove unused code',inline:'Inline the call'};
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

function moveBody(entry, group, hint) {
  const id = entry.move;
  const m = moves[id];
  const files = patches.get(m.patchId);
  const parent = entry.relation === 'orinstead' && !included.has(id) ? moves[group[entry.parent].move] : null;
  const other = patches.get(parent?.patchId) ?? [];
  const status = included.has(id) ? 'In combined patch' : 'Outside combined patch';
  const ref = named(link('m-'+id,'#'+(id+1)),'Link to move '+(id+1));
  const meta = el('div','meta',ref,status);
  const view = el('div','move',requirements(id));
  if (!hint) view.prepend(meta);
  if (entry.parent != null && entry.relation !== 'orinstead') {
    const parentId = group[entry.parent].move;
    const label = entry.relation === 'then' ? 'Unlocked by' : 'Before';
    view.append(relation(label,[[nodes.get(parentId)]],''));
  }
  if (files) {
    view.append(patchView(files,other));
  }
  view.append(expand(parent ? 'Different steps' : 'Details', () => {
    const steps = entry.steps ?? m.steps.map(s => s.text);
    const more = stepsFor(m,steps);
    if (parent) more.prepend(el('p','',entry.delta.replace(/(\d+) (more|fewer) (\w+)\(s\)/g,
      (_,n,how,noun) => n+' '+how+' '+noun+(n==='1'?'':'s'))));
    if (!parent) {
      more.prepend(el('p','',prose(m.outcome)));
      if (m.explanation) more.append(el('p','',prose(m.explanation)));
      if (m.postcondition) more.append(el('p','',prose(m.postcondition)));
    }
    if (hint) {
      more.prepend(meta);
      more.append(el('p','',prose(hint)));
    }
    const excluded = plan.endstate.excluded.find(e => e.node === nodes.get(id));
    if (excluded) more.append(el('p','',prose(excluded.reason)));
    return more;
  },false));
  return view;
}

function groupView(group,selected) {
  const box = el('article','group');
  for (const e of group) {
    const m = moves[e.move];
    const anchor = 'm-'+e.move;
    const label = el('span','move-title');
    const meta = el('span','meta');
    const files = patches.get(m.patchId);
    const alternative = !included.has(e.move);
    const title = el('span','outcome',prose(clipped(moveTitle(m))));
    if (alternative) title.append(el('small','alternative',e.relation === 'orinstead' ? 'Alternative' : 'Outside patch'));
    meta.append(el('bdi','where',shortPath(m.path)));
    if (files?.length > 1) meta.append(count(files.length,'file'));
    label.append(title,meta);
    const section = expand(label,() => moveBody(e,group),selected === anchor);
    section.id = anchor;
    section.classList.toggle('other',alternative);
    section.tabIndex = -1;
    box.append(section);
  }
  return box;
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

const scope = data.scope;
const targets = data.targets.slice(0,scope.targets);
const local = new Set(scope.local);
const targetIds = new Set(targets.map(t => t.id));
const visible = scope.top == null ? findings : findings.filter(f => local.has(f.index) || targetIds.has(f.target));
const problems = visible.slice().sort((a,b) => b.impact - a.impact);
const members = new Map(targets.map(t => [t.id,[]]));
for (const f of visible) members.get(f.target)?.push(f);
for (const t of targets) t.members = members.get(t.id);
const byIndex = new Map(visible.map(f => [f.index,f]));
function cluster(c) {
  const members = c.indices.map(i => byIndex.get(i)).filter(Boolean);
  return el('article','',expand(clipped(c.root.name) + ' (' + members.length + ')',
    () => el('div','',pathLabel(c.root.path),relatedFindings(members)),false));
}

const suggestions = plan.advice.slice(0,scope.top ?? plan.advice.length);
const goals = Map.groupBy(suggestions, a => a.aims[0] ?? a.path ?? a.kind);
const sections = [
  [mainSection,'Findings',problems,finding],
  ['plan','Refactors',groups,groupView],
  ['diffs','All diffs',combined],
  ['targets','Affected code',targets,target],
  ['local','Local findings',visible.filter(f => f.lane === 'local'),finding],
  ['clusters','Related findings',scope.shape ? data.clusters : [],cluster],
  ['advice','Suggestions',[...goals.values()],advice],
  ['audit','Closure audit',data.closures,c => el('article','',c.verdict,' ',pathLabel(c.path),el('code','',c.key))]
];

const byKey = new Map(visible.map(f => [f.key,f]));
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
    row.id = (section === 'local' ? 'l-' : 'f-') + item.index;
    text = [item.rule,item.message,item.path,item.source,item.traceInput,item.help,JSON.stringify(item.trace),
      JSON.stringify(item.evidence),JSON.stringify(item.witness)];
    row.findings = [item];
  } else if (item.members) {
    row.findings = item.members;
    text = [item.path,item.subject,...item.help,...item.members.map(f => f.rule+' '+f.message)];
  } else if (section === 'plan') {
    text = item.map(e => JSON.stringify(moves[e.move]));
    row.findings = item.flatMap(e => moves[e.move].aims.concat(moves[e.move].clears)).map(key => byKey.get(key)).filter(Boolean);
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
const options = byId('options');
const related = el('details','secondary',el('summary','','More views'));
const q = byId('q');
const priority = byId('priority');
const rule = byId('rule');

function catalog() {
  const entries = new Map();
  const routes = new Map();
  for (const [section,title,items,render] of sections) {
    const host = byId(section);
    host.replaceChildren();
    host.tabIndex = -1;
    host.setAttribute(ariaLabel,title);
    const number = el('span','total',items.length);
    const tab = link(section,icon(section));
    tab.append(title,number);
    if (items.length || section === mainSection) {
      ([mainSection,'plan','diffs'].includes(section) ? nav : related).append(tab);
    }
    const rows = items.map((item,i) => searchEntry(item,section,i));
    const view = {section,title,rows,render,host,tab,number};
    for (const row of rows) {
      routes.set(row.id,{view,row});
      if (section === 'plan') for (const e of row.item) routes.set('m-'+e.move,{view,row});
    }
    entries.set(section,view);
  }
  return {entries,routes};
}
const {entries,routes} = catalog();

if (related.childElementCount > 1) nav.append(related);
if (combined.length) {
  const jump = link('diffs',icon('diffs'));
  jump.id = 'all-diffs';
  jump.append('All diffs');
  options.after(jump);
}
if (groups.length) {
  const refactors = link('plan','Refactors');
  refactors.id = 'refactors';
  options.after(refactors);
}
const rules = Array.from(new Set(visible.map(f => f.rule))).sort((a,b) => a.localeCompare(b));
for (const id of rules) rule.append(el('option','',id));

function matching(row, term) {
  if (term && !row.text.includes(term)) return false;
  if (!priority.value && !rule.value) return true;
  return (!rule.value && row.item.priority === priority.value) ||
    row.findings.some(f => (!priority.value || priority.value === f.priority) && (!rule.value || rule.value === f.rule));
}

function emptyState() {
  const files = data.files;
  const title = data.summary.total ? 'No findings in this view' : files.analyzed ? 'No findings' : 'No files analyzed';
  const box = el('article','',el('h2','',title));
  if (files.analyzed) box.append(el('p','',count(files.analyzed,'file')+' analyzed'));
  if (files.unparsed) box.append(el('p','',count(files.unparsed,'file')+' could not be parsed'));
  if (files.skipped.length) box.append(el('p','',count(files.skipped.length,'file')+' skipped'));
  if (data.history.state === 'not_git') box.append(el('p','','Git history unavailable.'));
  if (data.libraries.exports_demanded > data.libraries.exports_summarized) box.append(el('p','','Some dependency implementations were unavailable.'));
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

function combinedReview(rows) {
  const files = rows.map(r => r.item);
  const end = plan.endstate;
  const box = el('div','combined');
  const facts = el('p','muted',count(included.size,'selected move'));
  if (end.zero_regressions) facts.append(' · No regressions');
  else facts.append(' · Regressions remain');
  box.append(facts);
  if (files.length !== combined.length) box.append(el('p','',count(files.length,'matching file')));
  box.append(patchView(files,[],combined));
  return box;
}

function appendRows(view,from,to,id) {
  const list = document.createDocumentFragment();
  for (let i=from; i<to; i++) {
    const row = view.filtered[i];
    const arg = view.section === 'plan' ? id : i === 0 && view.section === mainSection;
    const card = view.render(row.item,arg);
    card.id = row.id;
    card.tabIndex = -1;
    list.append(card);
  }
  return list;
}

// A direct link mounts just its page. Scrolling on from there keeps every visited row.
// A jump to a later section can put the previous page button on screen.
function beforeDestination(node) {
  const id = location.hash.slice(1);
  const target = document.getElementById(id);
  if (!target || target.getBoundingClientRect().top > innerHeight) return false;
  return Boolean(node.compareDocumentPosition(target) & Node.DOCUMENT_POSITION_FOLLOWING);
}
const paging = new IntersectionObserver(records => {
  for (const {target,isIntersecting,boundingClientRect} of records) {
    if (isIntersecting && boundingClientRect.top >= 0 && target.isConnected && !beforeDestination(target)) target.loadMore();
  }
},{rootMargin:'0px 0px 160px'});
function page(view,first,last,id) {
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
  host.append(appendRows(view,first,last,id));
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
  paging.observe(more);
}

function render(view,id,range) {
  const {section,title,filtered,host} = view;
  host.replaceChildren();
  if (section === 'plan') host.append(el('h2','sectionTitle',title));
  if (!view.rows.length) host.append(emptyState());
  else if (!filtered.length) host.append(el('p','muted','No matches.'),button('Clear filters', reset));
  else if (section === 'diffs') {
    const summary = el('span','review-title','All diffs',el('small','',count(filtered.length,'file')));
    host.append(expand(summary,() => combinedReview(filtered),id === 'diffs'));
  } else {
    const index = filtered.indexOf(routes.get(id)?.row);
    const start = range?.[0] ?? Math.floor(Math.max(0,index)/pageSize)*pageSize;
    const rows = () => {
      view.list = el('div','rows');
      page(view,start,range?.[1] ?? Math.min(start+pageSize,filtered.length),id);
      return view.list;
    };
    if (section === mainSection || section === 'plan' || section === 'advice') host.append(rows());
    else {
      const summary = el('span','review-title',title,el('small','',view.number.textContent));
      const open = id === section || index >= 0 || Boolean(range);
      const disclosure = expand(summary,rows,open);
      disclosure.className = 'supplement';
      host.append(disclosure);
    }
  }
}

function draw(id,saved) {
  lazy.disconnect();
  pending.clear();
  paging.disconnect();
  const term = q.value.trim().toLowerCase();
  const active = routes.get(id)?.view ?? entries.get(id);
  const filtering = [term,priority.value,rule.value].some(Boolean);
  byId('reset').hidden = !filtering;
  for (const view of entries.values()) {
    const {host,section,rows} = view;
    view.filtered = filtering ? rows.filter(row => matching(row,term)) : rows;
    const total = view.filtered.reduce((sum,row) => sum + (Array.isArray(row.item) ? row.item.length : 1),0);
    view.number.textContent = section === 'diffs' ? count(total,'file') : total;
    view.first = view.last = null;
    host.hidden = section !== mainSection && view !== active && !view.filtered.length;
    if (host.hidden) {
      host.replaceChildren();
      continue;
    }
    render(view,id,saved?.ranges[section]);
  }
  syncNavigation();
}

function jump(node) {
  node.focus({preventScroll:true});
  node.scrollIntoView({block:'start'});
  syncNavigation();
}

function openDisclosure(details) {
  details.open = true;
  // Populate synchronously before focusing. Native toggle events run after navigation.
  details.ontoggle();
}

function reveal(id) {
  const route = routes.get(id);
  const view = route?.view ?? entries.get(id);
  if (!view) return byId('results');
  const child = view.host.querySelector(':scope > details');
  if (child) openDisclosure(child);
  if (!route) return view.host;
  if (!document.getElementById(id)) render(view,id);
  const row = byId(id);
  const details = row.matches('details') ? row : row.querySelector(':scope > details');
  if (details) openDisclosure(details);
  return row;
}

function state() {
  const ranges = {};
  for (const {first,last,section} of entries.values()) {
    if (last != null) ranges[section] = [first,last];
  }
  return {q:q.value,priority:priority.value,rule:rule.value,ranges,scroll:window.scrollY,
    focus:document.activeElement?.closest('main [id],input,select,button[id]')?.id, menu:options.getAttribute(expanded),
    open:[...document.querySelectorAll('#plan details[id][open]')].map(n => n.id)};
}

function navigate(id) {
  history.replaceState(state(),'');
  history.pushState(null,'','#'+id);
  const route = routes.get(id);
  if ((route && !route.view.filtered.includes(route.row)) || entries.get(id)?.host.hidden) {
    q.value = priority.value = rule.value = '';
    draw(id);
  }
  options.setAttribute(expanded,'false');
  jump(reveal(id));
}

function filter() {
  const id = location.hash.slice(1);
  if (routes.has(id)) history.pushState(null,'','#'+routes.get(id).view.section);
  const section = location.hash.slice(1);
  draw(section);
  if (!options.offsetHeight) {
    const active = entries.get(section) ?? entries.get(mainSection);
    active.host.scrollIntoView({block:'start'});
  }
  history.replaceState(state(),'');
  byId('feedback').textContent = count(entries.get(mainSection).filtered.length,'matching finding');
}

function reset() {
  q.value = priority.value = rule.value = '';
  filter();
  q.focus();
}

function restore() {
  const saved = history.state;
  const id = location.hash.slice(1);
  q.value = saved?.q ?? '';
  priority.value = saved?.priority ?? '';
  rule.value = saved?.rule ?? '';
  options.setAttribute(expanded,saved?.menu ?? 'false');
  draw(id,saved);
  const row = reveal(id);
  if (saved) {
    for (const move of saved.open) reveal(move);
    (document.getElementById(saved.focus) ?? row).focus({preventScroll:true});
    window.scrollTo(0,saved.scroll);
  } else if (id) jump(row);
}

function syncNavigation() {
  let active;
  for (const view of entries.values()) {
    if (!view.host.hidden && (!active || view.host.getBoundingClientRect().top <= 60)) active = view;
  }
  const id = location.hash.slice(1);
  const dest = routes.get(id)?.view ?? entries.get(id);
  if (dest && window.scrollY + innerHeight >= document.documentElement.scrollHeight-1 && dest.host.getBoundingClientRect().top < innerHeight) {
    active = dest;
  }
  for (const view of entries.values()) view.tab.setAttribute('aria-current',view === active ? 'location' : 'false');
}

options.onclick = () => options.setAttribute(expanded,String(options.getAttribute(expanded) !== 'true'));
for (const field of [q,priority,rule]) field.oninput = filter;
byId('reset').onclick = reset;
document.addEventListener('click',event => {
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
window.addEventListener('scroll',syncNavigation,{passive:true});
history.scrollRestoration = 'manual';
window.addEventListener('popstate',restore);
restore();
