# Review checkpoint R49 — partial results, NOT a proof of Rényi's conjecture

## Scope and reproducibility

This is a research dossier for critical feedback on individual lemmas. Do not describe it as a solution, breakthrough announcement, accepted preprint, or independently validated theorem. The main analytic results remain human-readable; Lean has verified elementary consequences and the new local analytic collision module is awaiting CI. No external submission has been made. The primary problem statement is Eremenko, Composite periodic entire functions (21 July 2025): https://www.math.purdue.edu/~eremenko/dvi/periodic.pdf . The classical polynomial cases are background. The lost Gleizer argument and Gaida announcement have not been reconstructed.

Known partial literature includes Bado, Descending periods in compositions of entire functions (2026), https://doi.org/10.14419/fqvz8389 . Eremenko still lists the problem in his open-problem directory at the December 16, 2026 check: https://www.math.purdue.edu/~eremenko/uns1.html . This is not exhaustive priority verification. There is no claim of novelty until the specialist literature and independent reviewers have been consulted.

## Recommended review order

1. R27 (research/R27-R32.md): verify the exact Eremenko–Rubel strong common right factor theorem, the analytic perfect-part construction for infinite families, the image surface, and the passage from one-sided inclusion to an automorphism. This is the most consequential dependency. Review the proof for C* as well as C. Check that the argument only propagates analytic germs, not isolated equalities.
2. R28/R38/R42 (same file, R38-R41.md, R42-R45.md): audit the ramification arithmetic, local-degree subgroup argument, escape and finite exceptional strata. R42's lcm argument depends on R29 and the identity d=r_n s_n. R36 uses truncated Nevanlinna and global root/cosine lifting. Its hypotheses must not be dropped.
3. R37 (research/R37.md): verify Urabe's theorem for J(T), its exact hypotheses, and the common-factor degree bound in the polynomial bridge; check the treatment of the omitted-value image.
4. R44 (research/R42-R45.md): audit R20's finite Jordan expansion, the Borel lemma with polynomial coefficients, surjective descent through H and the limit of the derivatives. The sparse-fiber assumption is explicit.
5. R45 (same file): verify MacLane–Vinberg's marked uniqueness, especially the extension across finite ramification vertices; the unmarked bijection alone is insufficient. Real monotonicity of g is an explicit hypothesis.

## Independent falsification targets

- Universal recurrence of all E_F components is false, already for F=cos z (R12).
- Uniform multiplicity of infinite critical fibers is false even in genuine quadratic solutions (R37-D).
- Slow variation, affine normalized limits and bounded increments do not imply an exact finite recurrence. The finite-dimensional hypothesis in R19–R20 and R44 is not known in general.
- Mixed recurring degrees S_a may include 1 and several critical degrees. R42 does not rule this out. A proposed proof must handle it without assuming singleton spectra.
- Primitive does not mean E-prime. R39 and R41 cannot be applied automatically to every primitive factor. R45's real monotonicity cannot be inferred merely from eventual monotonicity.

## Release gate

- [x] Exact target defined, not asserted, in Lean.
- [x] Existing 31 elementary theorems compiled successfully in run 15 (commit 57808b2d7d5b3682e73b1a9ac5160d16f678bdba); audited standard axiom dependencies. https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49751535579
- [x] New elementary spectrum module CI confirmed in run 15.
- [ ] R49 analytic collision module CI confirmed.
- [ ] Independent review of R46–R48 (Laurent estimates, lower-order minimum modulus, and degree strata).
- [ ] Independent expert verification of the foundational analytic lemmas and their cited dependencies.
- [ ] General mixed-spectrum / transcendental primitive case closed, or a genuine counterexample constructed.
- [ ] Complete analytic proof, with quantified hypotheses matching Eremenko's formulation.
- [ ] Full formalization (if presented as a Lean-verified proof).
- [ ] Priority search and independent external review.

Current verdict: suitable as a transparent partial-results dossier for technical feedback, NOT ready for announcement of the full conjecture or a claim of a verified breakthrough. No automatic external submission. Priorities not established.

## R46 dependency simplification
The revised R46 proof uses a regular value avoiding the removable end limits, a continuous curve on the cylinder, one barrier circle per nonconstant end, compact-annulus discreteness, and the analytic collision lemma. It does not depend on R02 or R21–R22. Check Laurent coefficient estimates and the precise Kjellberg hypothesis. R47–R48 still use escape.
