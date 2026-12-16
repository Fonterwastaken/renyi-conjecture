# Rényi periodic composition research — R32

**OPEN.** Research, not a proof of the conjecture. The target proposition is defined, not asserted. Lean verifies elementary implications only if CI succeeds; analytic notes are not kernel-verified or independently reviewed. No external submission.

- [R01–R06](research/R01-R06.md): foundational reductions, proof sketches, source dependencies.
- [R07–R11](research/R07-R11.md): earlier proof ledger.
- [R12–R16](research/R12-R16.md): recurrence counterexample, one-sided descent, local degree stabilization and polynomial orbits.
- [R17–R18](research/R17-R18.md): finite-dimensional shift span under finite critical fibers, and a monodromy obstruction for locally finite singular values.
- [R19–R20](research/R19-R20.md): unconditional linear-growth finite-dimensional shifts via compact torus recurrence, and reduction for higher-degree finite-dimensional shifts.
- [R21–R26](research/R21-R26.md): periodic outer factors, two-critical-value covering classification, sparse critical-point counting and further restricted theorems.
- [R27–R32](research/R27-R32.md): tail-factor stability, finite-critical-fiber theorem without growth assumptions, arithmetic recurrence and primitive reduction.
- `Renyi/Tail.lean`: abstract tail-membership and descent implications; analytic dependencies are not formalized.
- `Renyi/Basic.lean`, `Renyi/Descent.lean`, `Renyi/Orbit.lean`: elementary lemmas and target definition.
- CI: Lean/Mathlib v4.19.0. [Run 5](https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49739803936) compiled all 15 earlier elementary theorems and passed their axiom audit after the Lake manifest bootstrap fix. R27–R32 remain human-readable analytic arguments, not kernel-certified; the new abstract lemmas await their own CI.

Primary reference: https://www.math.purdue.edu/~eremenko/dvi/periodic.pdf
