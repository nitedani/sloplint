'use strict';

const byId = id => document.getElementById(id);
const data = JSON.parse(byId('slopzero-data').textContent);
const { findings, moves, plan, paths } = data;
const patches = new Map(plan.patches.map(p => [p.id, p.files]));
const pageSize = 10;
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

const appearances = Array.from(byId('theme').children);
function appearance(mode) {
  document.documentElement.dataset.theme = mode;
  for (const item of appearances) pressed(item, item.textContent === mode);
}
function preferences() {
  try {
    return localStorage.getItem('slopzero.theme') ?? 'System';
  } catch {
    // File origins can deny persistent storage.
    return 'System';
  }
}
function selectTheme(event) {
  const mode = event.currentTarget.textContent;
  appearance(mode);
  try {
    localStorage.setItem('slopzero.theme', mode);
  } catch {
    // A private window can reject writes.
    document.documentElement.dataset.preference = 'temporary';
  }
}
for (const item of appearances) item.onclick = selectTheme;
appearance(preferences());

function pathLabel(path) {
  const short = paths[path] ?? path;
  const label = document.createElement('bdi');
  label.className = 'path';
  label.textContent = short;
  if (short !== path) {
    const toggle = button(short, () => {
      const show = toggle.textContent === short;
      toggle.textContent = show ? path : short;
      toggle.setAttribute(expanded, String(show));
    });
    toggle.setAttribute('aria-label', 'Full path ' + path);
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

function excerpt(item) {
  const [start, end] = item.mark;
  const text = item.source;
  return el('pre', 'excerpt', el('span', 'number', item.span.line), text.slice(0, start),
    el('mark', '', text.slice(start, end)), text.slice(end));
}

function locationLine(item) {
  return el('div', 'location', pathLabel(item.path), ':' + item.span.line + ':' + item.span.column,
    el('span', 'function', item.function ?? ''));
}

function observation(step, name) {
  const box = el('div', 'observation');
  if (name) box.append(el('strong', '', name));
  if (!step) {
    box.append('Path ends here');
    return box;
  }
  box.append(locationLine(step), excerpt(step), el('p', '', prose(step.note)));
  for (const [key, value] of Object.entries(step.changes ?? {})) {
    box.append(el('code', 'value', key + ' = ' + JSON.stringify(value)));
  }
  return box;
}

function trace(item) {
  const safe = item.evidence?.safe;
  const length = Math.max(item.trace.length, safe?.trace.length ?? 0);
  let index = item.trace.length - 1;
  const step = document.createElement('div');
  step.className = 'paired';
  step.setAttribute('aria-live', 'polite');
  const ordinal = document.createElement('strong');
  const prev = button('Previous', () => show(index - 1));
  const next = button('Next', () => show(index + 1));
  function show(n) {
    index = n;
    ordinal.textContent = 'Step ' + (index + 1) + ' of ' + length;
    prev.disabled = index === 0;
    next.disabled = index === length - 1;
    const pair = safe && index >= safe.commonPrefix;
    step.replaceChildren(observation(item.trace[index], pair ? 'Failure' : ''));
    if (pair) step.append(observation(safe.trace[index], 'Safe case'));
  }
  const header = el('div', 'tools', ordinal, prev, next);
  const box = el('div', 'trace', header, step);
  box.tabIndex = 0;
  box.onkeydown = event => {
    if (event.key === 'ArrowLeft') prev.click();
    if (event.key === 'ArrowRight') next.click();
  };
  box.append(expand('All steps', () => {
    const list = el('ol');
    for (let i = 0; i < length; i++) {
      const at = item.trace[i] ?? safe.trace[i];
      list.append(el('li', '', button((paths[at.path] ?? at.path) + ':' + at.span.line + '  ' + at.note, () => {
        show(i);
        box.focus();
      })));
    }
    return list;
  }, false));
  show(index);
  return box;
}

function detail(f) {
  const box = el('div', 'detail');
  if (f.traceInput != null) box.append(el('code', 'input', 'Input   ' + f.traceInput));
  const safe = f.evidence?.safe;
  if (safe?.traceInput != null && safe.traceInput !== f.traceInput) box.append(el('code', 'input', 'Safe input   ' + safe.traceInput));
  if (f.evidence?.reason) box.append(el('p', '', prose(f.evidence.reason)));
  if (f.trace?.length) box.append(trace(f));
  else box.append(locationLine(f), excerpt(f));
  for (const w of f.witness) box.append(el('p', 'witness', pathLabel(w.path), ':' + w.span.line + '  ', prose(w.note)));
  box.append(el('p', 'help', prose(f.help)));
  return box;
}

function badge(priority) {
  return el('span', 'badge ' + priority, priority);
}

function link(id, label) {
  const anchor = el('a', '', label);
  anchor.href = '#' + id;
  return anchor;
}

function finding(f, first) {
  const meta = el('div', 'meta', badge(f.priority), f.rule, link('f-' + f.index, (paths[f.path] ?? f.path) + ':' + f.span.line));
  const box = el('article', '', meta);
  if (first) box.append(el('h2', '', prose(f.message)), detail(f));
  else box.append(expand(prose(f.message), () => detail(f), f.priority <= 'P2'));
  return box;
}

function target(t) {
  const heading = el('span', '', badge(t.priority), ' ', t.subject);
  const summary = el('div', 'meta', pathLabel(t.path), t.lines + ' lines');
  const body = () => {
    const content = el('div');
    for (const f of t.members) content.append(link('f-' + f.index, f.rule + '  ' + f.message));
    if (Number.isInteger(t.move)) content.append(link('m-' + t.move, moves[t.move].kind));
    if (t.move?.blocked_by) content.append(el('p', '', t.move.blocked_by.reason));
    for (const hint of t.help) content.append(el('p', 'help', prose(hint)));
    return content;
  };
  return el('article', '', summary, expand(heading, body, t.priority <= 'P2'));
}

function savePatch(bytes) {
  const save = document.createElement('a');
  save.download = 'slopzero.patch';
  save.href = URL.createObjectURL(new Blob([bytes]));
  save.click();
  setTimeout(() => URL.revokeObjectURL(save.href),1000);
}

function copyButton(label, bytes) {
  const status = document.createElement('span');
  status.className = 'status';
  status.setAttribute('role', 'status');
  const copy = button(label, async () => {
    try {
      await navigator.clipboard.writeText(bytes);
      status.replaceChildren('Copied');
    } catch {
      // Local files may lack clipboard permission.
      const field = el('textarea');
      field.readOnly = true;
      field.value = bytes;
      field.setAttribute('aria-label', label);
      status.replaceChildren('Select Copy or press Ctrl+C / ⌘C', field);
      if (field.value !== bytes) {
        // Text controls normalize CRLF, so also offer the original bytes.
        status.append(button('Save patch with original line endings', () => savePatch(bytes)));
      }
      field.focus();
      field.select();
    }
  });
  return el('span', 'copy', copy, status);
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
  if (unified) view.append(...removed, ...added);
  else for (let j = 0; j < Math.max(added.length,removed.length); j++) {
    view.append(removed[j] ?? el('div'),added[j] ?? el('div'));
  }
}

function diffLine(n, sign, line) {
  const r = el('div', sign, el('span', 'number', n), line);
  if (sign !== 'same') r.setAttribute('aria-label',sign + ' line ' + n);
  return r;
}

function hunk(text, unified) {
  const [header, ...lines] = (text.endsWith('\n') ? text.slice(0,-1) : text).split('\n');
  const address = header.match(hunkAddress);
  if (!address) return el('pre', 'excerpt', text);
  let a = Number(address[1]);
  let b = Number(address[2]);
  const view = el('div', unified ? 'unified' : 'split');
  for (let i = 0; i < lines.length;) {
    const line = lines[i];
    if (line.startsWith(' ')) {
      if (unified) view.append(diffLine(a++ + '  ' + b++, 'same', line));
      else view.append(diffLine(a++, 'same', line), diffLine(b++, 'same', line));
      i++;
      continue;
    }
    const minus = [], plus = [];
    while (lines[i]?.startsWith('-')) minus.push(lines[i++].slice(1));
    while (lines[i]?.startsWith('+')) plus.push(lines[i++].slice(1));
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

function diff(file, hunks = file.hunks) {
  const path = file.path ?? file.oldPath;
  const label = el('div', 'tools', pathLabel(path));
  if (!file.path) label.append('Removed');
  if (file.renamedFrom) label.append('Renamed from ',pathLabel(file.renamedFrom));
  else if (!file.oldPath) label.append('New file');
  if (file.oldPath && file.path && file.path !== file.oldPath) label.append('Renamed from ',pathLabel(file.oldPath));
  const container = el('div', 'changes');
  const split = button('Before / After', () => render(false));
  const unified = button('Unified', () => render(true));
  function render(single) {
    pressed(split, !single);
    pressed(unified, single);
    container.replaceChildren();
    if (!single) container.append(el('div','split labels',el('b','','Before'),el('b','','After')));
    for (const patch of hunks) {
      container.append(el('div','tools',el('code','',patch.split('\n',1)[0]),copyButton('Copy hunk',file.header+patch)),hunk(patch,single));
    }
  }
  render(matchMedia('(max-width: 720px)').matches);
  return el('figure','',label,el('div','tools',split,unified,copyButton('Copy file',filePatch(file))),container);
}

function patchView(files, parent) {
  const patch = el('div','patch',copyButton('Copy full patch',files.map(filePatch).join('')));
  const shared = new Map(parent.map(f => [f.header,new Set(f.hunks)]));
  let collapsed = false;
  for (const file of files) {
    const common = shared.get(file.header);
    const hunks = file.hunks.filter(h => !common?.has(h));
    if (hunks.length || !common) patch.append(diff(file,hunks));
    if (common && (!hunks.length || hunks.length < file.hunks.length)) collapsed = true;
  }
  if (collapsed) {
    patch.append(expand('Full independent patch', () => el('div','',...files.map(f => diff(f))),false));
  }
  return patch;
}

function move(entry, group) {
  const m = moves[entry.move];
  const files = patches.get(m.patchId);
  const view = el('div','move',el('p','proof','#' + (entry.move+1) + '  ' + (m.explanation || m.postcondition)));
  const node = plan.constraints[entry.move];
  function related(label, groups, separator) {
    if (!groups.length) return;
    const row = el('p','',label + ' ');
    groups.forEach((ids,i) => {
      if (i) row.append(separator);
      ids.forEach((id,j) => {
        if (j) row.append(' and ');
        row.append(link('m-'+id,'#'+(id+1)));
      });
    });
    view.append(row);
  }
  related('Requires',node.requiresAny,' or ');
  related('Also benefits after',node.benefitsAfter.map(id => [id]),', ');
  if (entry.relation !== 'root') view.append(pathLabel(m.path));
  const steps = entry.steps ?? m.steps.map(s => s.text);
  for (const step of steps) view.append(el('p','',prose(step)));
  if (files) {
    const parent = entry.delta && moves[group[entry.parent].move];
    view.append(expand('Review edits in ' + files.length + (files.length === 1 ? ' file' : ' files'), () => patchView(files,patches.get(parent?.patchId) ?? []),false));
  } else if (m.text) view.append(el('pre','excerpt',m.text));
  return view;
}

function groupView(group) {
  const root = moves[group[0].move];
  const box = el('article','',el('div','meta',root.kind,pathLabel(root.path)),el('h3','',root.outcome));
  const labels = {then:'Unlocks',first:'Do first',orinstead:'Or instead'};
  for (const e of group) {
    const m = moves[e.move];
    if (e.relation === 'root') box.append(move(e,group));
    else {
      const label = el('span','',el('b','',labels[e.relation] + ': '),m.kind + '  ',paths[m.path] ?? m.path,'  ',e.delta ?? m.outcome);
      const choice = expand(label,() => move(e,group),location.hash === '#m-'+e.move);
      choice.id = 'm-'+e.move;
      box.append(choice);
    }
  }
  return box;
}

function advice(item) {
  const box = el('article','',el('div','meta',item.kind,pathLabel(item.path ?? '.')));
  for (const step of item.steps) box.append(el('p','',prose(step)));
  if (item.text) box.append(el('pre','excerpt',item.text));
  box.append(el('p','help',item.classification.replaceAll('_',' ')+' · '+item.reason));
  return box;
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
  const box = el('article','',pathLabel(c.root.path),el('h3','',c.root.name));
  for (const index of c.indices) {
    const f = byIndex.get(index);
    if (f) box.append(link('f-' + index, f.message));
  }
  return box;
}

const sections = [
  ['problems','Problems',problems,finding],
  ['plan','Refactors',plan.groups.slice(0,scope.top ?? plan.groups.length),groupView],
  ['targets','Refactor targets',targets,target],
  ['local','Local findings',visible.filter(f => f.lane === 'local'),finding],
  ['clusters','Clusters',scope.shape ? data.clusters : [],cluster],
  ['advice','Advice',plan.advice.slice(0,scope.top ?? plan.advice.length),advice],
  ['audit','Closure audit',data.closures,c => el('article','',c.verdict,' ',pathLabel(c.path),el('code','',c.key))]
];

function searchEntry(item, section, index) {
  const row = {item, id:section+'-'+index, rules:[], priorities:[]};
  let text;
  if (item.rule) {
    row.id = (section === 'local' ? 'l-' : 'f-') + item.index;
    text = [item.rule,item.message,item.path,item.source,item.traceInput,item.help,JSON.stringify(item.trace),JSON.stringify(item.evidence)];
    row.rules.push(item.rule);
    row.priorities.push(item.priority);
  } else if (item.members) {
    row.rules = item.members.map(f => f.rule);
    row.priorities = [item.priority,...item.members.map(f => f.priority)];
    text = [item.path,item.subject,...row.rules,...item.members.map(f => f.message)];
  } else if (section === 'plan') {
    text = item.map(e => JSON.stringify(moves[e.move]));
  } else text = [JSON.stringify(item)];
  row.text = text.join(' ').toLowerCase();
  return row;
}

const nav = document.querySelector('nav');
function catalog() {
  const entries = new Map();
  const routes = new Map();
  for (const [section,title,items,render] of sections) {
    const count = el('span','',items.length);
    const tab = link(section,el('span','',title));
    tab.append(count);
    if (items.length || section === 'problems') nav.append(tab);
    const rows = items.map((item,i) => searchEntry(item,section,i));
    for (const row of rows) {
      routes.set(row.id, section);
      if (section === 'plan') for (const e of row.item) routes.set('m-'+e.move, section);
    }
    entries.set(section,{section,title,rows,render,tab,count});
  }
  return { entries, routes };
}
const {entries,routes} = catalog();
const q = byId('q');
const priority = byId('priority');
const rule = byId('rule');
const rules = Array.from(new Set(visible.map(f => f.rule))).sort((a,b) => a.localeCompare(b));
for (const id of rules) rule.append(el('option','',id));

function matching(row, term) {
  return (!term || row.text.includes(term)) && (!priority.value || row.priorities.includes(priority.value))
    && (!rule.value || row.rules.includes(rule.value));
}

function pager(page, total, section) {
  const box = el('div','tools pager');
  const back = button('Previous page',() => navigate(section,page-1));
  const next = button('Next page',() => navigate(section,page+1));
  back.disabled = page === 0;
  next.disabled = (page+1)*pageSize >= total;
  box.append(back,el('span','', 'Page ' + (page+1) + ' of ' + Math.ceil(total/pageSize)),next);
  return box;
}

function emptyState() {
  const scopeText = data.files.analyzed + ' files analyzed, ' + data.files.unparsed + ' unparsed, ' + data.files.skipped.length + ' skipped.';
  const box = el('article','',el('h2','',data.summary.total ? 'No findings in this view' : 'No findings'),el('p','',scopeText));
  if (data.history.state === 'not_git') box.append(el('p','','Git history unavailable.'));
  if (data.libraries.exports_demanded > data.libraries.exports_summarized) box.append(el('p','','Some dependency implementations were unavailable.'));
  return box;
}

function renderPage(view, page, selected) {
  const host = byId(view.section);
  const rows = view.filtered;
  const title = el('h2','sectionTitle',view.title + ' (' + rows.length + ')');
  host.replaceChildren();
  if (view.section !== 'problems') host.append(title);
  if (view.section === 'plan' && plan.endstateSummary) {
    host.append(el('p','lede',plan.endstateSummary));
    const files = patches.get(plan.endstate.patchId);
    if (files) host.append(expand('Review the combined patch',() => patchView(files,[]),false));
  }
  if (!view.rows.length) host.append(emptyState());
  else if (!rows.length) host.append(el('p','lede','No matches.'),button('Clear filters',reset));
  const start = page * pageSize;
  for (const [i,row] of rows.slice(start,start+pageSize).entries()) {
    const card = view.render(row.item, i === 0 && view.section === 'problems');
    card.id = row.id;
    card.tabIndex = -1;
    if (selected === row && view.section !== 'plan') {
      const first = card.querySelector('details');
      if (first) first.open = true;
    }
    host.append(card);
  }
  if (rows.length > pageSize) host.append(pager(page,rows.length,view.section));
  host.tabIndex = -1;
  return selected ? byId(location.hash.slice(1)) ?? byId(selected.id) : host;
}

function current() {
  const id = location.hash.slice(1).split('/')[0];
  return entries.get(routes.get(id) ?? id) ?? entries.get('problems');
}

function draw() {
  const term = q.value.trim().toLowerCase();
  const active = current();
  for (const view of entries.values()) {
    view.filtered = view.rows.filter(row => matching(row,term));
    view.count.textContent = view.filtered.length;
    view.tab.setAttribute('aria-current', view === active ? 'page' : 'false');
    byId(view.section).hidden = view !== active;
    if (view !== active) byId(view.section).replaceChildren();
  }
  const [id,number] = location.hash.slice(1).split('/',2);
  const selected = active.filtered.find(row => row.id === id || (active.section === 'plan' && row.item.some(e => 'm-'+e.move === id)));
  const last = Math.max(0,Math.ceil(active.filtered.length/pageSize)-1);
  const page = selected ? Math.floor(active.filtered.indexOf(selected)/pageSize) : Math.min(last,Math.max(0,Math.floor(Number(number) || 0)));
  return renderPage(active,page,selected);
}

function state() {
  return {q:q.value,priority:priority.value,rule:rule.value,scroll:window.scrollY,focus:document.activeElement.closest('[id]')?.id};
}

function navigate(hash,page) {
  history.replaceState(state(),'');
  const route = page ? hash + '/' + page : hash;
  history.pushState(null,'','#'+route);
  if (routes.has(hash)) q.value = priority.value = rule.value = '';
  byId('options').setAttribute(expanded,'false');
  const row = draw();
  row.focus({preventScroll:true});
  row.scrollIntoView({block:'start'});
}

function filter() {
  const hash = '#'+current().section;
  if (routes.has(location.hash.slice(1))) history.pushState(state(),'',hash);
  else history.replaceState(state(),'',hash);
  draw();
}
function reset() {
  q.value = priority.value = rule.value = '';
  filter();
  q.focus();
}

function restore() {
  const saved = history.state;
  q.value = saved?.q ?? '';
  priority.value = saved?.priority ?? '';
  rule.value = saved?.rule ?? '';
  const row = draw();
  if (saved) {
    (byId(saved.focus) ?? row).focus({preventScroll:true});
    window.scrollTo(0,saved.scroll);
  } else if (location.hash) {
    row.focus();
    row.scrollIntoView({block:'start'});
  }
}

byId('options').onclick = event => {
  const toggle = event.currentTarget;
  toggle.setAttribute(expanded,String(toggle.getAttribute(expanded) !== 'true'));
};
for (const field of [q,priority,rule]) field.oninput = filter;
byId('reset').onclick = reset;
document.addEventListener('click',event => {
  const anchor = event.target.closest('a');
  if (anchor && !event.ctrlKey && !event.metaKey && !event.shiftKey) {
    event.preventDefault();
    navigate(anchor.hash.slice(1));
  }
});
history.scrollRestoration = 'manual';
window.addEventListener('popstate',restore);
restore();
