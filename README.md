# Rényi periodic composition research — R26

**OPEN.** Research, not a proof of the conjecture. The target proposition is defined, not asserted. Lean verifies elementary implications only if CI succeeds; analytic notes are not kernel-verified or independently reviewed. No external submission.

- [R01–R06](research/R01-R06.md): foundational reductions, proof sketches, source dependencies.
- [R07–R11](research/R07-R11.md): earlier proof ledger.
- [R12–R16](research/R12-R16.md): recurrence counterexample, one-sided descent, local degree stabilization and polynomial orbits.
- [R17–R18](research/R17-R18.md): finite-dimensional shift span under finite critical fibers, and a monodromy obstruction for locally finite singular values.
- [R19–R20](research/R19-R20.md): unconditional linear-growth finite-dimensional shifts via compact torus recurrence, and reduction for higher-degree finite-dimensional shifts.
- [R21–R26](research/R21-R26.md): periodic outer factors, two-critical-value covering classification, sparse critical-point counting and further restricted theorems.
- `Renyi/Basic.lean`, `Renyi/Descent.lean`, `Renyi/Orbit.lean`: elementary lemmas and target definition.
- CI: Lean/Mathlib v4.19.0. Run `lake update`, `lake exe cache get`, `lake build`. [Initial run](https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49737338642) failed twice; job log endpoint returned 404 BlobNotFound, so kernel compilation is not established and the precise cause is unknown. Subsequent runs also failed before logs became available; a rerun after the repository became public is pending at this checkpoint.

Primary reference: https://www.math.purdue.edu/~eremenko/dvi/periodic.pdf
