import re, json
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
text = (BASE / "references" / "OPENAI_CONTENTS.md").read_text(encoding="utf-8")
blocks = text.split("<tbody><tr>")
families = []
cur = None
for b in blocks[1:]:
    m = re.search(r"\*\*(\d{3})\.\s+([^*]+)\*\*", b)
    if m:
        if cur: families.append(cur)
        cur = {"num": m.group(1), "title": m.group(2).strip(), "text": b.strip()}
    elif cur:
        cur["text"] += "\n" + b.strip()
if cur: families.append(cur)

kws = [
    "cyclotom", "class group", "class number", "ideal class", "picard", "cl(",
    "bernoulli", "kummer", "vandiver", "iwasawa", "leopoldt", "gross", "kuz",
    "stickelberger", "herbrand", "ribet", "mazur", "wiles", "weber",
    "arithmetic intersection", "arithmetic degree", "arakelov", "faltings", "vojta",
    "adelic", "frobenius", "regulator", "selmer", "tate-shafarevich", "tate–shafarevich", "shafarevich–tate",
    "cohen-lenstra", "cohen–lenstra", "malle", "bhargava", "discriminant",
    "milnor k", "quillen", "lichtenbaum", "algebraic k-theory", "k-theory",
    "zeta", "l-function", "riemann", "dirichlet", "hecke", "dedekind",
    "schanuel", "transcendence", "beal", "catalan", "fermat", "<i>abc</i>",
    "powerful", "totient", "prime-factor", "prime factor", "siegel", "mordell", "height"
]

out_lines = []
for f in families:
    t = f["text"].lower()
    exact_hits = [k for k in kws if k in t]
    if exact_hits:
        out_lines.append(f"{f['num']}: {f['title']}  --> {exact_hits}")

(BASE / "references" / "nt_broad_scan.txt").write_text("\n".join(out_lines), encoding="utf-8")
print(f"Found {len(out_lines)} families with broad NT/AG hits.")
