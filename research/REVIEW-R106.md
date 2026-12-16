# R106 release audit — OPEN

- Run 42 verified all 85 existing Lean declarations with standard dependencies. Previous errors in InvariantLimit are resolved. https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49885635475
- F1/F2/F4, conditional F5, affine F7, invariant periodic-point rigidity, invariant linear family limit injectivity, and outer compact bounds with explicit omitted-value hypothesis: verified.
- F3 inner normality, Picard and diagonal compactness remain unformalized; F6 common-factor existence and general F7 not fully kernel-certified.
- R105 candidate two-declaration CollisionPower.lean module: CI pending. R106 excludes the explicit R104 example from being a Rényi counterexample, human proof only; verify the asymptotics independently.
- R91 residue elimination and R58 general algebraic reduction: human proofs, not fully formalized.
- General AS/DA: unproved. No complete theorem asserting Renyi.Conjecture. No independent review or priority determination. No external submission.

The exclusion of one candidate does not prove that no counterexample exists. Do not announce a complete solution.
