# R93 — review and release gate (OPEN)

The general Rényi conjecture is not proved and no counterexample is known in this project. Do not announce a completed solution.

R91 eliminates the residual logarithmic term of R87 using the bounded-argument ray and bounded increments forced by periodicity of the outer factor. The algebraic derivative criterion is now an exact equivalent reformulation of AS, not a general proof. Review R87's normalization, R21's outer normality argument, and the continuous argument/lower-end case of R91 carefully. R92 proves a separate conditional criterion for periodic derivative quotients or algebraicity over C(F).

- Run 30 at bbff02742e89588d1d242d15a1a68733226725c2 passed 64 distinct Lean declarations, standard axioms only: https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49841161674 .
- F1, F2, F4, limit symmetries, affine and scalar derivative descent: kernel verified.
- F3, F5, F6, general F7: not fully formalized.
- R87–R93 global analytic arguments are human-readable, not kernel-certified. QuadraticDifferential.lean is a conditional module pending verified CI.
- AS/DA (existence of an algebraic shift or algebraic derivative quotient for every pair): OPEN.
- Full general manuscript, theorem asserting Renyi.Conjecture, independent specialist review and priority verification: absent.

No external submission was made. The appropriate output remains an explicitly partial research dossier. The mathematical priority is AS/DA itself, not adding further equivalent formulations.
