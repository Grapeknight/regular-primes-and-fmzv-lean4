import subprocess
from pathlib import Path

BASE = (Path(__file__).resolve().parent.parent / "references" / "openai_math")
OAI_LEAN = BASE / "lean" / "OAI.lean"

# 1. Parse OAI.lean
lines = OAI_LEAN.read_text(encoding="utf-8").splitlines()
imports = [ln.replace("import ", "").strip() for ln in lines if ln.startswith("import ")]
nt_imports = [imp for imp in imports if any(k in imp for k in [
    "NumberTheory", "Tensor", "Adelic", "Vojta", "ABC", "Beal", "Transcendence",
    "Riemann", "BSD", "Height", "Euclidean", "Spectrum", "Period"
])]

(BASE / "nt_lean_modules.txt").write_text("\n".join(nt_imports), encoding="utf-8")
print(f"Total imports in OAI.lean: {len(imports)}, NT/Tensor related: {len(nt_imports)}")

# Group by top 3 segments
groups = {}
for imp in nt_imports:
    key = ".".join(imp.split(".")[:3])
    groups.setdefault(key, []).append(imp)
for k, v in sorted(groups.items()):
    print(f"  {k}: {len(v)} files (e.g. {v[0]} .. {v[-1]})")

# 2. Download key preprints and run pdftotext
pdfs = [
    ("385_simultaneous_adelic_atg", "preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf"),
    ("385_spectral_height_P1", "preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf"),
    ("385_beal", "preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf"),
    ("385_erdos_mollin_walsh", "preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/paper.pdf"),
    ("382_atg", "preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf"),
    ("382_adelic_hodge", "preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf"),
    ("382_leopoldt_gross_kuzmin", "preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf"),
    ("383_abc", "preprints/The-abc-conjecture-December-11-2026/paper.pdf"),
    ("383_vojta", "preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf"),
    ("384_erh_dedekind", "preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf"),
    ("386_elliptic_rh_intersection", "preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf"),
]

prep_dir = BASE / "preprints"
prep_dir.mkdir(parents=True, exist_ok=True)
pdftotext = r"C:\texlive\2018\bin\win32\pdftotext.exe"

for tag, rel_url in pdfs:
    url = f"https://raw.githubusercontent.com/openai/math/HEAD/{rel_url}"
    pdf_path = prep_dir / f"{tag}.pdf"
    txt_path = prep_dir / f"{tag}.txt"
    if not pdf_path.exists() or pdf_path.stat().st_size < 1000:
        subprocess.run(["curl.exe", "-sL", url, "-o", str(pdf_path)], check=True)
    sz = pdf_path.stat().st_size
    subprocess.run([pdftotext, "-layout", str(pdf_path), str(txt_path)], check=False)
    tsz = txt_path.stat().st_size if txt_path.exists() else 0
    lines_cnt = len(txt_path.read_text(encoding="utf-8", errors="ignore").splitlines()) if tsz > 0 else 0
    print(f"Downloaded {tag}: pdf={sz} bytes, txt={tsz} bytes ({lines_cnt} lines)")
