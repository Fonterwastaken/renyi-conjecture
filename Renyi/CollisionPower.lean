import Renyi.ExactLimitTransfer

open Filter Set
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Local multiplicity of a common outer function forces equality of
positive powers of the derivatives of colliding inner factors. -/

theorem colliding_factor_derivatives_same_power
    (f a b : ℂ → ℂ) (z : ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hcomp : ∀ x, f (a x) = f (b x))
    (h0 : a z = b z) :
    ∃ m : ℕ, 0 < m ∧ (deriv a z)^m = (deriv b z)^m := by
  let F : ℂ → ℂ := fun u => f u - f (a z)
  have hF : AnalyticAt ℂ F (a z) :=
    (hf.sub_const (f (a z))).analyticAt (a z)
  have hnot : ¬ ∀ᶠ u in 𝓝 (a z), F u = 0 := by
    intro he
    apply entire_not_locally_constant f (a z) hf hnf
    filter_upwards [he] with u hu
    exact fun hne => hne (sub_eq_zero.mp hu)
  obtain ⟨m,Q,hQ,hQ0,hfac⟩ :=
    (hF.exists_eventuallyEq_pow_smul_nonzero_iff).2 hnot
  have hm : 0 < m := by
    by_contra hn
    have hm0 : m = 0 := by omega
    have he := hfac.self_of_nhds
    have hzero : F (a z) = 0 := by simp [F]
    rw [hzero,hm0,pow_zero,one_smul] at he
    exact hQ0 he.symm
  have hat : Tendsto a (𝓝[≠] z) (𝓝 (a z)) :=
    (ha z).continuousAt.mono_left nhdsWithin_le_nhds
  have hbt : Tendsto b (𝓝[≠] z) (𝓝 (a z)) := by
    rw [h0]
    exact (hb z).continuousAt.mono_left nhdsWithin_le_nhds
  have hQt : Tendsto Q (𝓝 (a z)) (𝓝 (Q (a z))) := hQ.continuousAt
  have hlimA : Tendsto (fun x => (slope a z x)^m * Q (a x))
      (𝓝[≠] z) (𝓝 ((deriv a z)^m * Q (a z))) :=
    ((hasDerivAt_iff_tendsto_slope.mp (ha z).hasDerivAt).pow m).mul
      (hQt.comp hat)
  have hlimB : Tendsto (fun x => (slope b z x)^m * Q (b x))
      (𝓝[≠] z) (𝓝 ((deriv b z)^m * Q (a z))) :=
    ((hasDerivAt_iff_tendsto_slope.mp (hb z).hasDerivAt).pow m).mul
      (hQt.comp hbt)
  have hne : ∀ᶠ x in 𝓝[≠] z, x ≠ z := by
    exact self_mem_nhdsWithin
  have heq : (fun x => (slope a z x)^m * Q (a x)) =ᶠ[𝓝[≠] z]
      (fun x => (slope b z x)^m * Q (b x)) := by
    filter_upwards [hat.eventually hfac,hbt.eventually hfac,hne] with x hx hy hxz
    change f (a x) - f (a z) = (a x - a z)^m • Q (a x) at hx
    change f (b x) - f (a z) = (b x - a z)^m • Q (b x) at hy
    simp only [smul_eq_mul] at hx hy
    have hp : (a x - a z)^m * Q (a x) =
        (b x - a z)^m * Q (b x) := by
      rw [← hx, ← hy, hcomp x]
    rw [slope_def_field,slope_def_field,← h0,div_pow,div_pow]
    calc
      (a x - a z)^m / (x-z)^m * Q (a x) =
          ((a x - a z)^m * Q (a x)) / (x-z)^m := by ring
      _ = ((b x - a z)^m * Q (b x)) / (x-z)^m := by rw [hp]
      _ = (b x - a z)^m / (x-z)^m * Q (b x) := by ring
  have hlimB' := (tendsto_congr' heq).mpr hlimB
  have hpow := tendsto_nhds_unique hlimA hlimB'
  exact ⟨m,hm,mul_right_cancel₀ hQ0 hpow⟩

theorem shift_collision_derivatives_same_power
    (f g : ℂ → ℂ) (S z : ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hg : Differentiable ℂ g)
    (hp : HasPeriod (f ∘ g) S)
    (hcol : g (z+S) = g z) :
    ∃ m : ℕ, 0 < m ∧ (deriv g (z+S))^m = (deriv g z)^m := by
  let a : ℂ → ℂ := fun x => g (x+S)
  have ha : Differentiable ℂ a := hg.comp (differentiable_id.add_const S)
  obtain ⟨m,hm,he⟩ := colliding_factor_derivatives_same_power f a g z hf hnf
    ha hg hp hcol
  have hd : HasDerivAt a (deriv g (z+S)) z := by
    simpa [a,Function.comp_def] using
      ((hg (z+S)).hasDerivAt.comp z ((hasDerivAt_id z).add_const S))
  rw [hd.deriv] at he
  exact ⟨m,hm,he⟩

#print axioms colliding_factor_derivatives_same_power
#print axioms shift_collision_derivatives_same_power
end Renyi
