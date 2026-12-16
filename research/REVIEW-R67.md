# R67 — release readiness and proof dependencies

**OPEN. No full proof.** This is a technical review dossier. Do not present it as a completed or formally verified solution.

| Obligation | Evidence at R67 |
|---|---|
| Original nonconstant entire target | Defined in Renyi/Basic.lean; Eremenko 2025 checked |
| Regular collisions | Kernel verified in run 19 |
| Regular orbit escape | Kernel verified in run 21, 44 distinct declarations total |
| Compact-uniform escape | Human-readable proof; new UniformEscape.lean submitted to CI, status not yet established |
| Normalized factor compactness, exact Rouché transfer, slow variation | Human-readable arguments R02/R03; Eremenko–Rubel dependency; not kernel-certified |
| Tail common-factor stability | Human-readable R27/R57; no complete formalization of analytic equivalence relations |
| Algebraic shift in each listed alternative | Human-readable R58; explicit quadratic identity in AlgebraicShift.lean, CI pending |
| General AS or counterexample | OPEN; no proof |
| Primitive transcendental / both-essential ends | OPEN; R64 only excludes a rotational-polynomial finite-Fourier subclass |
| Complete general manuscript and Lean theorem | Not available |
| Independent specialist review and priority | Not established |

Review order: validate foundations R02/R27/R57; check R63–R64 as a self-contained restricted theorem; then attack AS for nonalgebraic shift curves without assuming finite shift span or a sparse difference. The conjecture cannot be announced as solved unless a general argument (or a counterexample) is obtained and checked. No external submission was made.
