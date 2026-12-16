from pathlib import Path
import re
files = list(Path('Renyi').rglob('*.lean')) + [Path('Renyi.lean')]
for p in files:
    t = p.read_text()
    if re.search(r'\b(sorry|admit|axiom)\b', t):
        raise SystemExit(f'Proof placeholder or custom axiom found in {p}')
print(f'Checked {len(files)} Lean source files for placeholders.')
