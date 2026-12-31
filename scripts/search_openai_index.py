import json
import re
from pathlib import Path

BASE = Path(__file__).resolve().parent.parent
CONTENTS_PATH = BASE / "references" / "OPENAI_CONTENTS.md"
TREE_PATH = BASE / "references" / "openai_math_tree.json"
OUT_PATH = BASE / "references" / "search_results.txt"

text = CONTENTS_PATH.read_text(encoding="utf-8")

# Split into blocks by <tbody><tr> or Family headers
# Notice each family starts with **NNN. Title.** or <a name="family-NNN"></a>**NNN.
blocks = text.split("<tbody><tr>")

families = []
current_family = None

for b in blocks[1:]:
    m = re.search(r'\*\*(\d{3})\.\s+([^*]+)\*\*', b)
    if m:
        if current_family:
            families.append(current_family)
        current_family = {
            "num": m.group(1),
            "title": m.group(2).strip(),
            "text": b.strip()
        }
    else:
        if current_family:
            current_family["text"] += "\n---\n" + b.strip()
if current_family:
    families.append(current_family)

keywords = [
    r"cyclotomic",
    r"class group",
    r"class number",
    r"ideal class",
    r"bernoulli",
    r"regular prime",
    r"irregular prime",
    r"vandiver",
    r"kummer",
    r"iwasawa",
    r"stickelberger",
    r"leopoldt",
    r"wolstenholme",
    r"wieferich",
    r"arithmetic intersection",
    r"arithmetic degree",
    r"arakelov",
    r"vojta",
    r"adelic",
    r"arithmetic tensor",
    r"spectral height",
    r"p-adic l-function",
    r"p-adic l",
    r"zeta value",
    r"dedekind zeta",
]

out_lines = []
out_lines.append(f"Total parsed families: {len(families)}\n")

matched_nums = set()
for fam in families:
    full = fam["text"]
    hits = []
    for kw in keywords:
        if re.search(kw, full, re.IGNORECASE):
            hits.append(kw)
    if hits or fam["num"] in {"379", "382", "383", "384", "385", "386"}:
        matched_nums.add(fam["num"])
        out_lines.append("=" * 80)
        out_lines.append(f"FAMILY {fam['num']}: {fam['title']}  [Hits: {', '.join(hits)}]")
        # Clean HTML tags slightly for readability
        cleaned = re.sub(r"</?(td|tr|tbody|table)>", "", full)
        cleaned = re.sub(r"\n{3,}", "\n\n", cleaned).strip()
        out_lines.append(cleaned)
        out_lines.append("")

# Now inspect openai_math_tree.json
tree_data = json.loads(TREE_PATH.read_text(encoding="utf-8"))
tree_items = tree_data.get("tree", tree_data) if isinstance(tree_data, dict) else tree_data

out_lines.append("\n" + "#" * 80)
out_lines.append("TREE INSPECTION")
out_lines.append(f"Total tree items: {len(tree_items)}")

# Check lean/docs
docs = [it["path"] for it in tree_items if it["path"].startswith("lean/docs/")]
out_lines.append(f"lean/docs count: {len(docs)}")
target_docs = [p for p in docs if any(num in p for num in ["379", "382", "383", "384", "385", "386"] + sorted(matched_nums))]
out_lines.append("Matched lean/docs: " + ", ".join(target_docs))

# Check preprints for 382, 383, 384, 385, 386 and matched keywords
preprint_keywords = [
    "Arithmetic-tensor-geometry",
    "Adelic-comparison",
    "Simultaneous-adelic-comparison",
    "Absolute-spectral-height",
    "The-abc-conjecture",
    "Vojtas-conjecture",
    "Effective-Zilber-Pink",
    "The-extended-Riemann-hypothesis",
    "Beals-conjecture",
    "Erdos-Mollin-Walsh",
    "Leopoldt",
    "Schanuel",
    "odd-zeta",
    "Euclidean-geometry-in-the-asymptotic-spectrum",
    "cyclotomic",
    "Bernoulli",
    "class-group",
    "class-number",
    "Riemann-hypothesis-for-elliptic-curves",
]

out_lines.append("\nRelevant preprints in tree:")
for it in tree_items:
    p = it["path"]
    if p.startswith("preprints/"):
        if any(kw.lower() in p.lower() for kw in preprint_keywords):
            size = it.get("size", 0)
            out_lines.append(f"  {p}  (size={size})")

# Check top-level directories under lean/
lean_top = sorted({"/".join(it["path"].split("/")[:3]) for it in tree_items if it["path"].startswith("lean/")})
out_lines.append("\nTop-level lean paths (up to depth 3, first 100):")
for p in lean_top[:100]:
    out_lines.append("  " + p)
out_lines.append(f"Total depth-3 lean paths: {len(lean_top)}")

OUT_PATH.write_text("\n".join(out_lines), encoding="utf-8")
print(f"Done! Matched {len(matched_nums)} families. Saved to {OUT_PATH}")
