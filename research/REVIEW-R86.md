# R86 — mathematical and release status

**OPEN.** No proof or counterexample of the full Rényi conjecture. Do not announce the conjecture solved.

- Run 29, commit 54104dc9ea27dbd5a36f72d0001d86eef3d110d9, compiled 62 distinct theorems with only standard axiom dependencies (124 audit lines). https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49815859910
- F1 regular collision, F2 uniform escape, F4 exact limit transfer and global limit symmetry, and the affine part of F7 are kernel-verified. F3 normalized factor compactness, F5 slow variation and F6 common-factor analytic theory are not fully formalized. F7 nonaffine self-map rigidity is also not fully formalized.
- R83: rational derivative-shift quotient implies classification, with common-factor and normality dependencies. The rationality hypothesis is not proved in general.
- R84: finite critical points and lower hyperorder below one imply classification; no general growth bound.
- R85: rational derivative quotient in the inner value implies classification; the potential logarithmic residue at an omitted value is treated separately. No proof this quotient has the required form generally.
- DerivativeDescent.lean: two new conditional analytic declarations, CI pending.
- AS: OPEN. General primitive transcendental g and bi-essential ends remain unresolved. No general manuscript or kernel theorem asserting Renyi.Conjecture.
- Independent expert review and priority not established. No external submission.

Review the new R83–R85 human-readable arguments as restricted theorems. In particular verify the analytic-germ tail propagation in R83, the lower-order half-disk argument in R84, and the Hadamard/exponential-polynomial residue elimination in R85. Do not confuse verified conditional Lean implications with proof of their missing hypotheses.
