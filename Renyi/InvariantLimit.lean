import Renyi.InvariantMap

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Rigidity of affine-in-parameter families preserving the same entire fibers.
This supplies the limit step in the fixed-point-free self-map argument. -/

theorem invariant_linear_family_limit_injective
    (f D : ℂ → ℂ) (c : ℕ → ℂ)
    (hf : Differentiable ℂ f) (hnf : Nonconstant f)
    (hD : Differentiable ℂ D) (hnD : Nonconstant D)
    (hc : ∀ n, c n ≠ 0)
    (hc_escape : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, R < ‖c n‖)
    (h : ∀ n z, f (z + c n * D z) = f z) :
    Function.Injective D := by
  let A : ℕ → ℂ → ℂ := fun n z => (z + c n * D z) / c n
  have hA : ∀ n, Differentiable ℂ (A n) := by
    intro n
    exact (differentiable_id.add (hD.const_mul (c n))).div_const (c n)
  have hfib : ∀ n z w, A n z = A n w → f z = f w := by
    intro n z w he
    have hh : z + c n * D z = w + c n * D w := by
      have hh' : (z + c n * D z) / c n = (w + c n * D w) / c n := he
      have hmul := congrArg (fun u : ℂ => u * c n) hh'
      simpa only [div_mul_cancel₀ _ (hc n)] using hmul
    calc
      f z = f (z + c n * D z) := (h n z).symm
      _ = f (w + c n * D w) := congrArg f hh
      _ = f w := h n w
  have hconv : CompactUniformLimit A D := by
    intro K hK ε hε
    by_cases hne : K.Nonempty
    · obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
      filter_upwards [hc_escape (‖v‖ / ε)] with n hn
      intro z hz
      have hce : 0 < ‖c n‖ := norm_pos_iff.mpr (hc n)
      have he : A n z - D z = z / c n := by
        dsimp [A]
        field_simp [hc n] <;> ring
      rw [dist_eq_norm, he, norm_div]
      apply (div_lt_iff₀ hce).2
      have hh : ‖z‖ ≤ ‖v‖ := hmax hz
      have hh' := (div_lt_iff₀ hε).mp hn
      exact hh.trans_lt (by simpa [mul_comm] using hh')
    · exact Eventually.of_forall (fun n z hz => False.elim (hne ⟨z,hz⟩))
  intro z w he
  obtain ⟨n,hn⟩ := (exact_limit_fiber_transfer f D A hf hnf hD hnD
    hA hfib hconv z w he).exists
  have hh : z + c n * D z = w + c n * D w := by
    have hh' : (z + c n * D z) / c n = (w + c n * D w) / c n := hn
    have hmul := congrArg (fun u : ℂ => u * c n) hh'
    simpa only [div_mul_cancel₀ _ (hc n)] using hmul
  rw [he] at hh
  exact add_right_cancel hh

theorem finite_order_map_injective (A : ℂ → ℂ) (k : ℕ)
    (hk : 0 < k) (h : A^[k] = id) : Function.Injective A := by
  intro z w he
  have hk' : k = (k-1).succ := by omega
  have hzw := congrArg (A^[k-1]) he
  rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, ← hk', h] at hzw
  exact hzw

theorem invariant_finite_order_descent_reverse
    (f A h : ℂ → ℂ) (T : ℂ) (k : ℕ)
    (hk : 0 < k) (horder : A^[k] = id)
    (hdesc : ∀ z, h (z+T) = A (h z)) :
    ∀ z w, h (z+T) = h (w+T) → h z = h w := by
  intro z w he
  apply finite_order_map_injective A k hk horder
  rw [← hdesc z, ← hdesc w]
  exact he

#print axioms invariant_linear_family_limit_injective
#print axioms finite_order_map_injective
#print axioms invariant_finite_order_descent_reverse
end Renyi
