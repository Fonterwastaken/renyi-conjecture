# R101 release audit — OPEN

- Run 36 verified 77 distinct declarations; run 37 failed parsing an identifier (fixed at 2f88c0246171547bb12c3a17365f4dd557617917). The new CI results must be checked.
- F1/F2/F4, affine F7 and invariant periodic-point finite-order theorem: verified.
- F3: local outer-factor bound verified; compact attained-set extension candidate in CompactOuterBound.lean. Initial inner normality and omitted-point maximum-principle bridge not fully formalized.
- F5: verified under explicit bounds, requires F3.
- F6: analytic common-factor existence remains unformalized.
- General F7: R99 human proof; fixed-point/periodic-point component Lean verified; remaining Picard/limit-injection route not fully verified.
- R91 residue elimination human proof; R101 supplies a direct classical polynomial-inner proof, only its approximate-period implication submitted to Lean.
- AS/DA: OPEN. No general theorem Renyi.Conjecture, no independent specialist review or priority confirmation. No external submission or breakthrough announcement.

Reference: https://github.com/Fonterwastaken/renyi-conjecture/actions/runs/49880453712
