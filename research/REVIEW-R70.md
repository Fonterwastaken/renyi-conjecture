# R70 — release readiness and proof dependencies

**OPEN. No full proof.** This is a technical review dossier. Do not present it as a completed or formally verified solution.

| Obligation | Evidence at R67 |
|---|---|
| Original nonconstant entire target | Defined in Renyi/Basic.lean; Eremenko 2025 checked |
| Regular collisions | Kernel verified in run 19 |
| Regular orbit escape | Kernel verified in run 21, 44 distinct declarations total |
| Compact-uniform escape | Run 22 accepted the full positive-tail theorem and its two analytic prerequisites with standard axioms; negative direction failed due to missing import, now fixed, complete CI pending |
| Normalized factor compactness, exact Rouché transfer, slow variation | Human-readable arguments R02/R03; Eremenko–Rubel dependency; not kernel-certified |
| Tail common-factor stability | Human-readable R27/R57; no complete formalization of analytic equivalence relations |
| Algebraic shift in each listed alternative | Human-readable R58; both explicit quadratic identities accepted with standard axioms in run 22; full CI pending |
| General AS or counterexample | OPEN; no proof |
| Primitive transcendental / both-essential ends | OPEN; R64/R68 exclude specified polynomial-Fourier subclasses; R69 excludes C* normalization for finite-lower-order nonperiodic g |
| Complete general manuscript and Lean theorem | Not available |
| Independent specialist review and priority | Not established |

Review order: validate foundations R02/R27/R57; check R63–R64 and R68 as self-contained restricted theorems, and verify R69–R70 growth hypotheses; then attack AS for nonalgebraic shift curves without assuming finite shift span or a sparse difference. The conjecture cannot be announced as solved unless a general argument (or a counterexample) is obtained and checked. No external submission was made.
