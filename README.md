# Rényi periodic composition research — R41

**OPEN.** Research, not a proof of the conjecture. The target proposition is defined, not asserted. Lean verifies elementary implications only if CI succeeds; analytic notes are not kernel-verified or independently reviewed. No external submission.

- [R01–R06](research/R01-R06.md): foundational reductions, proof sketches, source dependencies.
- [R07–R11](research/R07-R11.md): earlier proof ledger.
- [R12–R16](research/R12-R16.md): recurrence counterexample, one-sided descent, local degree stabilization and polynomial orbits.
- [R17–R18](research/R17-R18.md): finite-dimensional shift span under finite critical fibers, and a monodromy obstruction for locally finite singular values.
- [R19–R20](research/R19-R20.md): unconditional linear-growth finite-dimensional shifts via compact torus recurrence, and reduction for higher-degree finite-dimensional shifts.
- [R21–R26](research/R21-R26.md): periodic outer factors, two-critical-value covering classification, sparse critical-point counting and further restricted theorems.
- [R27–R32](research/R27-R32.md): tail-factor stability, finite-critical-fiber theorem without growth assumptions, arithmetic recurrence and primitive reduction.
- [R33–R36](research/R33-R36.md): critical fibers modulo a period, shrinking transverse scale, ramification divisibility, and a full classification for eventually uniform infinite critical fibers.
- [R37](research/R37.md): polynomial-bridge theorem and closure under arbitrary composition of classified outer functions; mixed-fiber adversarial example.
- [R38–R41](research/R38-R41.md): bounded-degree ramification strata, indecomposable inner factors, globalization of reversing correspondences and a real-tail application.
- `Renyi/Reverse.lean`: five elementary bounded-degree, coprimality and reflection implications (CI pending for the new module).
- `Renyi/Ramification.lean`: elementary divisibility and scalar-period lemmas; no analytic proof asserted.
- `Renyi/Tail.lean`: abstract tail-membership and descent implications; analytic dependencies are not formalized.
- `Renyi/Basic.lean`, `Renyi/Descent.lean`, `Renyi/Orbit.lean`: elementary lemmas and target definition.
- CI: Lean/Mathlib v4.19.0. [Run 5](https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49739803936) compiled all 15 earlier elementary theorems and passed their axiom audit after the Lake manifest bootstrap fix. [Run 6](https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49741563610) also compiled the tail module and passed the axiom audit. [Run 12](https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49746103193) successfully compiled all existing elementary modules including Ramification and audited their dependencies. R27–R41 remain human-readable analytic arguments, not kernel-certified.

Primary reference: https://www.math.purdue.edu/~eremenko/dvi/periodic.pdf
