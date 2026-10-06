#!/usr/bin/env python3
"""Render comparison.json as a static site (docs/index.html) and as COMPARISON.md.

Usage: python3 scripts/comparison_site.py [--fragment OUT]
comparison.json is the source of truth; both outputs are generated and committed.
`--fragment OUT` also writes the page without the <html>/<head>/<body> skeleton.

Data model (comparison.json):
  statuses[key]      = {glyph, label}
  ecosystems[]       = {id, name, url, fn_url?, doc_url?}   fn_url/doc_url are templates for entries
  packages[name]     = documentation url (Julia packages, numpy)
  areas[]            = {id, title, note?}
  rows[]             = {id, area, functionality, status, bench, <ecosystem id>: [entry]}
  entry              = {fn?, pkg?, url?, doc?, note?}
     fn   function or type name;  pkg  package (looked up in packages);  url  explicit link;
     doc  GSL manual section (expanded with doc_url);  note  free text shown after the name.
"""
import html, json, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
SRC = ROOT / "comparison.json"
OUT_HTML = ROOT / "docs" / "index.html"
OUT_MD = ROOT / "COMPARISON.md"

data = json.loads(SRC.read_text(encoding="utf-8"))
ECOS = data["ecosystems"]
ECO_BY = {e["id"]: e for e in ECOS}
STATUS = data["statuses"]

def entry_url(e, eco):
    if e.get("url"): return e["url"]
    if e.get("doc") and eco.get("doc_url"): return eco["doc_url"].format(doc=e["doc"])
    if e.get("fn") and eco.get("fn_url") and not e.get("pkg"): return eco["fn_url"].format(fn=e["fn"])
    if e.get("pkg"): return data["packages"].get(e["pkg"])
    return None

# ---------- markdown ----------
def entry_md(e, eco):
    url = entry_url(e, eco)
    parts = []
    linked_pkg = False
    if e.get("pkg") and eco["id"] != "scipy":
        linked_pkg = e["pkg"] in data["packages"]
        parts.append(f"[{e['pkg']}]({data['packages'][e['pkg']]})" if linked_pkg else e["pkg"])
    if e.get("fn"):
        code = f"`{e['fn']}`"
        parts.append(f"[{code}]({url})" if url and not linked_pkg else code)
    if e.get("note"):
        parts.append(f"({e['note']})" if parts else e["note"])
    return " ".join(parts)

def cell_md(row, eco):
    es = row.get(eco["id"], [])
    if not es: return "—"
    return "; ".join(entry_md(e, eco) for e in es)

def render_md():
    L = [f"# {data['title']}", "", "Generated from `comparison.json` by `scripts/comparison_site.py`; edit the JSON, not this file.", "",
         data["intro"], "",
         "Status: " + " · ".join(f"{s['glyph']} {s['label']}" for s in STATUS.values()), ""]
    for a in data["areas"]:
        rows = [r for r in data["rows"] if r["area"] == a["id"]]
        L += [f"## {a['title']}", ""]
        if a.get("note"): L += [a["note"], ""]
        L.append("| Functionality | " + " | ".join(e["name"] for e in ECOS) + " | Status | Bench |")
        L.append("|---|" + "---|" * len(ECOS) + "---|---|")
        for r in rows:
            cells = [r["functionality"]] + [cell_md(r, e) for e in ECOS] + [STATUS[r["status"]]["glyph"], f"`{r['id']}`" if r["bench"] else ""]
            L.append("| " + " | ".join(cells) + " |")
        L.append("")
    b = data["benchmarks"]
    L += ["## Benchmarks", "", b["intro"], ""] + [f"- {x}" for x in b["items"]] + ["", b["rules"], "", b["scope"], ""]
    L += ["## Updating this table", ""] + [f"- {x}" for x in data["updating"]] + [""]
    return "\n".join(L)

# ---------- html ----------
def esc(s): return html.escape(s, quote=True)

def entry_html(e, eco):
    url = entry_url(e, eco)
    out, linked_pkg = [], False
    if e.get("pkg") and eco["id"] != "scipy":
        purl = data["packages"].get(e["pkg"]); linked_pkg = bool(purl)
        out.append(f'<a class="pkg" href="{esc(purl)}" target="_blank" rel="noopener">{esc(e["pkg"])}</a>' if purl else f'<span class="pkg">{esc(e["pkg"])}</span>')
    if e.get("fn"):
        code = f"<code>{esc(e['fn'])}</code>"
        out.append(f'<a href="{esc(url)}" target="_blank" rel="noopener">{code}</a>' if url and not linked_pkg else code)
    if e.get("note"):
        out.append(f'<span class="note">{esc(e["note"])}</span>')
    return '<span class="entry">' + " ".join(out) + "</span>"

def cell_html(row, eco):
    es = row.get(eco["id"], [])
    if not es: return '<td class="c-eco"><span class="dash">—</span></td>'
    return '<td class="c-eco">' + "".join(entry_html(e, eco) for e in es) + "</td>"

def row_text(r):
    t = [r["functionality"], r["id"]]
    for e in ECOS:
        for x in r.get(e["id"], []):
            t += [x.get("fn", ""), x.get("pkg", ""), x.get("note", "")]
    return esc(" ".join(filter(None, t)).lower())

CSS = """
/* Layout: sticky filter bar over one wide, horizontally scrollable table per area; the legend doubles as the status filter. */
:root{
  --bg:#f6f7f5; --surface:#ffffff; --fg:#1c231f; --muted:#5b685f; --line:#d8ded9; --accent:#0d6a5b; --accent-ink:#ffffff;
  --code-bg:#edf1ee; --row-alt:#f1f4f2;
  --done:#1d7a45; --done-bg:#e2f3e9; --api:#9a5f05; --api-bg:#fdf2d4; --planned:#1f5ea6; --planned-bg:#e1ecf9;
  --considered:#683ea0; --considered-bg:#eee5f9; --none:#67706b; --none-bg:#ebedec;
  --font-body:"IBM Plex Sans",system-ui,-apple-system,"Segoe UI",sans-serif; --font-mono:"IBM Plex Mono",ui-monospace,SFMono-Regular,Menlo,monospace;
}
@media (prefers-color-scheme: dark){ :root:not([data-theme="light"]){
  --bg:#131816; --surface:#1a201d; --fg:#e5eae7; --muted:#98a49d; --line:#2c352f; --accent:#4fc3ad; --accent-ink:#0f1512;
  --code-bg:#232b27; --row-alt:#1e2522;
  --done:#6fd39a; --done-bg:#163a26; --api:#f0c75e; --api-bg:#3b3012; --planned:#86b8f0; --planned-bg:#172c45;
  --considered:#c4a3ee; --considered-bg:#2d1f45; --none:#98a49d; --none-bg:#262d29; color-scheme:dark }}
:root[data-theme="dark"]{
  --bg:#131816; --surface:#1a201d; --fg:#e5eae7; --muted:#98a49d; --line:#2c352f; --accent:#4fc3ad; --accent-ink:#0f1512;
  --code-bg:#232b27; --row-alt:#1e2522;
  --done:#6fd39a; --done-bg:#163a26; --api:#f0c75e; --api-bg:#3b3012; --planned:#86b8f0; --planned-bg:#172c45;
  --considered:#c4a3ee; --considered-bg:#2d1f45; --none:#98a49d; --none-bg:#262d29; color-scheme:dark }
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--fg);font-family:var(--font-body);font-size:15px;line-height:1.5}
.wrap{max-width:1440px;margin:0 auto;padding-block:24px 64px;padding-inline:16px}
header h1{font-size:clamp(24px,3vw,34px);margin:0 0 6px;letter-spacing:-.01em;text-wrap:balance}
header p.lead{max-width:72ch;color:var(--muted);margin:0 0 14px}
.counts{display:flex;flex-wrap:wrap;gap:8px 18px;margin:0 0 14px;font-variant-numeric:tabular-nums;color:var(--muted);font-size:14px}
.counts b{color:var(--fg)}
.bar{position:sticky;top:env(safe-area-inset-top,0px);z-index:5;background:var(--bg);padding-block:10px;border-bottom:1px solid var(--line);display:flex;flex-wrap:wrap;gap:10px 14px;align-items:center}
.filters{display:flex;flex-wrap:wrap;gap:6px}
.chip{border:1px solid var(--line);background:var(--surface);color:var(--fg);border-radius:999px;padding:4px 10px;font:inherit;font-size:13px;cursor:pointer;display:inline-flex;gap:6px;align-items:center}
.chip[aria-pressed="true"]{border-color:var(--accent);box-shadow:inset 0 0 0 1px var(--accent)}
.chip[aria-pressed="false"]{opacity:.5}
.chip:focus-visible,.navlink:focus-visible,input:focus-visible,a:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.bar input{font:inherit;font-size:14px;padding:6px 10px;border:1px solid var(--line);border-radius:8px;background:var(--surface);color:var(--fg);min-width:0;width:min(300px,100%)}
nav.areas{display:flex;flex-wrap:wrap;gap:4px 14px;margin-left:auto}
.navlink{color:var(--accent);text-decoration:none;font-size:14px}
.navlink:hover{text-decoration:underline}
section.area{margin-top:34px}
section.area h2{font-size:21px;margin:0 0 4px;display:flex;align-items:baseline;gap:10px;flex-wrap:wrap}
section.area h2 small{font-size:13px;color:var(--muted);font-weight:400;font-variant-numeric:tabular-nums}
section.area p.note{max-width:75ch;color:var(--muted);margin:0 0 10px}
.tablewrap{overflow-x:auto;border:1px solid var(--line);border-radius:10px;background:var(--surface)}
table{border-collapse:collapse;width:100%;min-width:1120px;font-size:13.5px}
th{position:sticky;top:0;background:var(--surface);text-align:left;font-weight:600;font-size:12px;letter-spacing:.04em;text-transform:uppercase;color:var(--muted);padding:10px;border-bottom:1px solid var(--line);white-space:nowrap}
th a{color:inherit;text-decoration:none}
td{padding:9px 10px;border-bottom:1px solid var(--line);vertical-align:top}
tbody tr:nth-child(even) td{background:var(--row-alt)}
tbody tr:last-child td{border-bottom:0}
td.c-fn{font-weight:600;min-width:190px;max-width:260px}
td.c-eco{min-width:180px}
td.c-status,td.c-bench{white-space:nowrap}
.entry{display:block}
.entry+.entry{margin-top:3px}
.pkg{color:var(--muted);font-size:12.5px;margin-right:2px}
a.pkg{color:var(--accent)}
.note{color:var(--muted);font-size:12.5px}
.dash{color:var(--muted)}
code{font-family:var(--font-mono);font-size:12.5px;background:var(--code-bg);padding:1px 5px;border-radius:5px}
a{color:var(--accent)}
a code{color:var(--accent)}
.pill{display:inline-flex;align-items:center;gap:5px;border-radius:999px;padding:2px 8px;font-size:12px;font-weight:600;white-space:nowrap}
.pill-done{color:var(--done);background:var(--done-bg)} .pill-api{color:var(--api);background:var(--api-bg)}
.pill-planned{color:var(--planned);background:var(--planned-bg)} .pill-considered{color:var(--considered);background:var(--considered-bg)}
.pill-none{color:var(--none);background:var(--none-bg)}
.empty{color:var(--muted);font-size:14px;padding:10px 0}
section.notes{margin-top:40px;max-width:80ch}
section.notes h2{font-size:21px;margin:0 0 8px}
section.notes ul{padding-left:22px}
footer{margin-top:40px;color:var(--muted);font-size:13px}
@media (max-width:600px){ table{min-width:960px} .pill-text{display:none} }
"""

JS = """
(function(){
  const chips=[...document.querySelectorAll('.chip[data-status]')];
  const all=chips.map(c=>c.dataset.status);
  const q=document.getElementById('q');
  const rows=[...document.querySelectorAll('tbody tr')];
  let active=new Set(all);
  try{const s=JSON.parse(localStorage.getItem('cmp.filters')||'null'); if(Array.isArray(s)&&s.length) active=new Set(s.filter(k=>all.includes(k)));}catch(e){}
  function apply(){
    const text=(q.value||'').trim().toLowerCase();
    chips.forEach(c=>c.setAttribute('aria-pressed',active.has(c.dataset.status)?'true':'false'));
    rows.forEach(r=>{ r.hidden=!(active.has(r.dataset.status)&&(!text||r.dataset.text.includes(text))); });
    document.querySelectorAll('section.area').forEach(s=>{
      const total=s.querySelectorAll('tbody tr').length, vis=[...s.querySelectorAll('tbody tr')].filter(r=>!r.hidden).length;
      s.querySelector('h2 small').textContent=vis+' of '+total+' rows';
      s.querySelector('.empty').hidden=vis>0; s.querySelector('.tablewrap').hidden=vis===0;
    });
    try{localStorage.setItem('cmp.filters',JSON.stringify([...active]));}catch(e){}
  }
  chips.forEach(c=>c.addEventListener('click',()=>{ const k=c.dataset.status;
    if(active.has(k)&&active.size===1) active=new Set(all); else if(active.has(k)) active.delete(k); else active.add(k); apply(); }));
  document.getElementById('only').addEventListener('click',()=>{ active=new Set(['done','api']); apply(); });
  document.getElementById('all').addEventListener('click',()=>{ active=new Set(all); q.value=''; apply(); });
  q.addEventListener('input',apply);
  apply();
})();
"""

def render_html(fragment: bool) -> str:
    rows = data["rows"]
    counts = {k: sum(1 for r in rows if r["status"] == k) for k in STATUS}
    head = ('<title>SciLeanReborn Equivalents</title>\n'
            '<link rel="stylesheet" href="https://fonts.googleapis.com/css2?family=IBM+Plex+Sans:wght@400;600&family=IBM+Plex+Mono:wght@400;500&display=swap">\n'
            f'<style>{CSS}</style>\n')
    legend = "".join(f'<button class="chip" data-status="{k}" aria-pressed="true" type="button">{s["glyph"]} <span class="pill-text">{esc(s["label"])}</span> <b>{counts[k]}</b></button>'
                     for k, s in STATUS.items())
    nav = "".join(f'<a class="navlink" href="#{a["id"]}">{esc(a["title"])}</a>' for a in data["areas"])
    P = [head, '<div class="wrap">', "<header>", f"<h1>{esc(data['title'])}</h1>", f'<p class="lead">{esc(data["intro"])}</p>',
         f'<div class="counts"><span><b>{len(rows)}</b> rows</span><span><b>{len(data["areas"])}</b> areas</span>'
         f'<span><b>{sum(1 for r in rows if r["bench"])}</b> with a benchmark</span><span>Source: <code>comparison.json</code></span></div>',
         "</header>",
         f'<div class="bar"><div class="filters">{legend}<button class="chip" id="only" type="button">SciLeanReborn has it</button><button class="chip" id="all" type="button">reset</button></div>'
         f'<input id="q" type="search" placeholder="Search (e.g. spline, brent, qag)" aria-label="Search rows"><nav class="areas">{nav}</nav></div>']
    thead = "<tr><th>Functionality</th>" + "".join(f'<th><a href="{esc(e["url"])}" target="_blank" rel="noopener">{esc(e["name"])}</a></th>' for e in ECOS) + "<th>Status</th><th>Bench</th></tr>"
    for a in data["areas"]:
        ar = [r for r in rows if r["area"] == a["id"]]
        P.append(f'<section class="area" id="{a["id"]}"><h2>{esc(a["title"])} <small>{len(ar)} of {len(ar)} rows</small></h2>')
        if a.get("note"): P.append(f'<p class="note">{esc(a["note"])}</p>')
        P.append(f'<div class="tablewrap"><table><thead>{thead}</thead><tbody>')
        for r in ar:
            s = STATUS[r["status"]]
            pill = f'<span class="pill pill-{r["status"]}" title="{esc(s["label"])}">{s["glyph"]} <span class="pill-text">{esc(s["label"])}</span></span>'
            bench = f'<code>{esc(r["id"])}</code>' if r["bench"] else ""
            P.append(f'<tr data-status="{r["status"]}" data-text="{row_text(r)}" id="row-{esc(r["id"])}"><td class="c-fn">{esc(r["functionality"])}</td>'
                     + "".join(cell_html(r, e) for e in ECOS) + f'<td class="c-status">{pill}</td><td class="c-bench">{bench}</td></tr>')
        P.append('</tbody></table></div><p class="empty" hidden>No rows match the current filter.</p></section>')
    b = data["benchmarks"]
    P.append('<section class="notes" id="benchmarks"><h2>Benchmarks</h2>' + f"<p>{esc(b['intro'])}</p><ul>" + "".join(f"<li>{esc(x)}</li>" for x in b["items"]) + f"</ul><p>{esc(b['rules'])}</p><p>{esc(b['scope'])}</p></section>")
    P.append('<section class="notes" id="updating"><h2>Updating this table</h2><ul>' + "".join(f"<li>{esc(x)}</li>" for x in data["updating"]) + "</ul></section>")
    P.append('<footer>Generated from <code>comparison.json</code> in the SciLeanReborn repository by <code>scripts/comparison_site.py</code>.</footer></div>')
    P.append(f"<script>{JS}</script>")
    body = "\n".join(P)
    if fragment: return body
    return ('<!doctype html>\n<html lang="en">\n<head>\n<meta charset="utf-8">\n<meta name="viewport" content="width=device-width, initial-scale=1">\n'
            + head + "</head>\n<body>\n" + body[len(head):] + "\n</body>\n</html>\n")

if __name__ == "__main__":
    OUT_HTML.parent.mkdir(exist_ok=True)
    OUT_HTML.write_text(render_html(False), encoding="utf-8")
    OUT_MD.write_text(render_md(), encoding="utf-8")
    print(OUT_HTML); print(OUT_MD)
    if "--fragment" in sys.argv:
        out = pathlib.Path(sys.argv[sys.argv.index("--fragment") + 1])
        out.write_text(render_html(True), encoding="utf-8"); print(out)
