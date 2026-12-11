# AI-assisted (Claude), human review required.
"""bench/flamegraph.py: folded stacks ("a;b;c count", Brendan Gregg's format) -> a self-contained SVG flame
graph: width is the count, the root at the bottom, a tooltip on every frame, click a frame to zoom into it
(click the root to zoom out). No dependencies.

    python3 bench/flamegraph.py IN.folded OUT.svg --title "Day 7, part 2" --unit "instructions per call"
"""
import hashlib, html, sys

def main():
    a = sys.argv[1:]
    src, dst = a[0], a[1]
    title = a[a.index('--title') + 1] if '--title' in a else 'Flame graph'
    unit = a[a.index('--unit') + 1] if '--unit' in a else 'samples'
    root = {'name': 'all', 'value': 0.0, 'kids': {}}
    for line in open(src):
        line = line.rstrip('\n')
        if not line.strip():
            continue
        stack, _, v = line.rpartition(' ')
        v = float(v)
        node = root
        root['value'] += v
        for fr in stack.split(';'):
            node = node['kids'].setdefault(fr, {'name': fr, 'value': 0.0, 'kids': {}})
            node['value'] += v
    W, FH, PAD = 1200, 17, 10
    def depth(n):
        return 1 + max((depth(k) for k in n['kids'].values()), default=0)
    D = depth(root)
    H = D * FH + 70
    total = root['value'] or 1
    rects = []
    def fit(sname, w):             # the label that fits (also filled in without JavaScript, e.g. on GitHub)
        n = int((w - 6) // 6.5)
        return '' if n < 3 else (sname if len(sname) <= n else sname[:n - 2] + '..')
    def color(name):
        h = int(hashlib.md5(name.encode()).hexdigest()[:6], 16)
        if name.startswith('(') or name.startswith('self') or ('.s:' in name or '.S:' in name):
            r, g, b = 200 + h % 55, 120 + (h >> 8) % 80, 40 + (h >> 16) % 50          # lines: orange
        else:
            r, g, b = 220 + h % 35, 60 + (h >> 8) % 100, 40 + (h >> 16) % 40           # functions: red
        return f'rgb({r},{g},{b})'
    def lay(n, x, d):
        w = n['value'] / total * (W - 2 * PAD)
        y = H - 40 - (d + 1) * FH
        rects.append((x, y, w, n, d))
        cx = x
        for k in sorted(n['kids'].values(), key=lambda k: k['name']):
            lay(k, cx, d + 1)
            cx += k['value'] / total * (W - 2 * PAD)
    lay(root, PAD, 0)
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}" font-family="Verdana, sans-serif" font-size="11">',
         '<style>.f:hover rect{stroke:#000;stroke-width:0.5} text{pointer-events:none}</style>',
         f'<rect width="{W}" height="{H}" fill="#fafafa"/>',
         f'<text x="{W / 2}" y="22" font-size="16" text-anchor="middle">{html.escape(title)}</text>',
         f'<text x="{PAD}" y="{H - 12}" font-size="11" fill="#555">width: {html.escape(unit)} (total {total:,.0f}). Click a frame to zoom, the bottom bar to reset.</text>',
         '<g id="frames">']
    for i, (x, y, w, n, d) in enumerate(rects):
        name = n['name']
        pct = 100 * n['value'] / total
        tip = f'{name}\n{n["value"]:,.0f} {unit} ({pct:.2f}%)'
        o.append(f'<g class="f" data-x="{x:.3f}" data-w="{w:.3f}" data-d="{d}" onclick="zoom(this)">'
                 f'<title>{html.escape(tip)}</title>'
                 f'<rect x="{x:.3f}" y="{y}" width="{max(w, 0.0):.3f}" height="{FH - 1}" rx="2" fill="{color(name)}"/>'
                 f'<text x="{x + 3:.3f}" y="{y + FH - 5}" data-t="{html.escape(name)}">{html.escape(fit(name, w))}</text></g>')
    o.append('</g>')
    o.append('''<script><![CDATA[
var W = %d, PAD = %d;
function fit(g, x, w) {
  var t = g.querySelector('text'), s = t.getAttribute('data-t');
  var n = Math.floor((w - 6) / 6.5);
  t.textContent = n < 3 ? '' : (s.length > n ? s.slice(0, n - 2) + '..' : s);
  t.setAttribute('x', x + 3);
}
function draw(x0, w0, d0) {
  var gs = document.querySelectorAll('#frames g');
  for (var i = 0; i < gs.length; i++) {
    var g = gs[i], x = +g.dataset.x, w = +g.dataset.w, d = +g.dataset.d, r = g.querySelector('rect');
    var inside = x >= x0 - 1e-6 && x + w <= x0 + w0 + 1e-6;
    if (d >= d0 && !inside) { g.style.display = 'none'; continue; }
    g.style.display = '';
    var k = (W - 2 * PAD) / w0, nx = d < d0 ? PAD : PAD + (x - x0) * k, nw = d < d0 ? W - 2 * PAD : w * k;
    r.setAttribute('x', nx); r.setAttribute('width', Math.max(nw, 0));
    r.style.opacity = d < d0 ? 0.5 : 1;
    fit(g, nx, nw);
  }
}
function zoom(g) { draw(+g.dataset.x, +g.dataset.w, +g.dataset.d); }
draw(PAD, W - 2 * PAD, 0);
]]></script>''' % (W, PAD))
    o.append('</svg>')
    open(dst, 'w').write('\n'.join(o) + '\n')
    print(f'flame graph: {dst} ({len(rects)} frames)')

if __name__ == '__main__':
    main()
