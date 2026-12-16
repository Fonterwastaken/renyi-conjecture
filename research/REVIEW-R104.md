# R104 — release gate (OPEN)

The general Rényi conjecture is NOT proved.

- R103 gives a candidate restricted algebraic-shift theorem assuming finite splitting at two attained values or one suitable regular value. No proof of the required finite splitting in general.
- R104 supplies an explicit countermodel to deriving AS merely from compact-uniform escape, affine normalized limits, slow variation and proper shift parametrization. The example is not claimed to satisfy the periodic composite equation.
- Run 40 accepted five new F3/approximate-period declarations and two finite-order declarations individually, but failed at the unavailable division lemma in InvariantLimit. Corrected at 3ee8dcd72125e3a5e31270a6f004f9f1914079bf; confirm the next full run.
- F1/F2/F4, conditional F5, affine F7 and periodic-point rigidity: verified in earlier full builds.
- F3 full normality (especially inner factors and Picard), F6 analytic common-factor existence, general F7, R91 residue elimination: incomplete kernel formalization.
- AS/DA is a mathematical gap, not just a missing Lean script. No unconditional theorem Renyi.Conjecture.
- No independent review, priority determination, full proof, or external submission.

Do not announce a breakthrough. The research priority is a proof or counterexample for the exact functional equation, not an increased count of auxiliary lemmas.
