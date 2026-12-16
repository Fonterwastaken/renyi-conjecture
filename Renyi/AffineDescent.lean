import Renyi.ExactLimitTransfer
import Renyi.Ramification

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! The affine-descent case of the classification, using verified orbit escape.
The existence of a descending affine map is an explicit hypothesis. -/

theorem centered_scalar_step_norm_gt_one
    (f g : ℂ → ℂ) (T c a : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : T ≠ 0) (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hstep : ∀ z, g (z + T) - c = a * (g z - c)) :
    1 < ‖a‖ := by
  by_contra hn
  have hnorm : ‖a‖ ≤ 1 := le_of_not_gt hn
  have hF : Differentiable ℂ (f ∘ g) := hf.comp hg
  have hnF : Nonconstant (f ∘ g) := entire_comp_nonconstant f g hf hg hnf hng
  obtain ⟨z, _, hreg⟩ := entire_regular_point_in_ball (f ∘ g) 0 1 hF hnF
    (by norm_num)
  have hpow : ∀ n : ℕ, ‖a‖^n ≤ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc
        ‖a‖^n * ‖a‖ ≤ 1 * ‖a‖ :=
          mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ ≤ 1 := by simpa using hnorm
  have hbounded : ∀ n : ℕ, g (z + (n : ℂ) * T) ∈ closedBall c ‖g z - c‖ := by
    intro n
    have he : g (z + (n : ℂ) * T) - c = a^n * (g z - c) :=
      scalar_step_nat (fun x => g x - c) T a hstep z n
    rw [mem_closedBall, dist_eq_norm, he, norm_mul, norm_pow]
    calc
      ‖a‖^n * ‖g z - c‖ ≤ 1 * ‖g z - c‖ :=
        mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg _)
      _ = ‖g z - c‖ := one_mul _
  have hesc := regular_shift_orbit_avoids_compact f g T z
    (closedBall c ‖g z - c‖) hf hg hnf hT hp hnp hreg (isCompact_closedBall _ _)
  obtain ⟨n, hn'⟩ := hesc.exists
  exact hn' (hbounded n)

theorem outer_period_of_inner_translation
    (f g : ℂ → ℂ) (T K : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hng : Nonconstant g)
    (hp : HasPeriod (f ∘ g) T)
    (hstep : TranslationStep g T K) :
    HasPeriod f K := by
  have ha : AnalyticOnNhd ℂ g univ := fun x _ => hg.analyticAt x
  rcases ha.is_constant_or_isOpen isPreconnected_univ with hc | ho
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨x, y, hxy⟩ := hng
    exact False.elim (hxy ((hc x (mem_univ x)).trans (hc y (mem_univ y)).symm))
  · have hopen : IsOpen (g '' univ) := ho univ (Subset.rfl) isOpen_univ
    have hm : g 0 ∈ g '' univ := ⟨0, mem_univ _, rfl⟩
    have he : ∀ᶠ u in 𝓝 (g 0), f (u + K) = f u := by
      filter_upwards [hopen.mem_nhds hm] with u hu
      obtain ⟨x, _, rfl⟩ := hu
      have hh : f (g (x + T)) = f (g x) := hp x
      rw [hstep x] at hh
      exact hh
    have hfd : Differentiable ℂ (fun u : ℂ => f (u + K)) :=
      hf.comp (differentiable_id.add_const K)
    have hfa : AnalyticOnNhd ℂ (fun u : ℂ => f (u + K)) univ :=
      fun x _ => hfd.analyticAt x
    have hfb : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
    have hh : (fun u : ℂ => f (u + K)) = f := hfa.eq_of_eventuallyEq hfb he
    intro u
    exact congrFun hh u

theorem affine_descent_nonperiodic_translation
    (f g : ℂ → ℂ) (T a b : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hT : T ≠ 0) (ha : a ≠ 0)
    (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hstep : ∀ z, g (z + T) = a * g z + b) :
    a = 1 ∧ b ≠ 0 ∧ TranslationStep g T b ∧ HasPeriod f b := by
  have ha1 : a = 1 := by
    by_contra hne
    let c : ℂ := b / (1 - a)
    have hfix : a * c + b = c := by
      dsimp [c]
      field_simp [sub_ne_zero.mpr (show (1 : ℂ) ≠ a from fun he => hne he.symm)] <;> ring
    have hcent : ∀ z, g (z + T) - c = a * (g z - c) := by
      intro z
      rw [hstep z]
      calc
        a * g z + b - c = a * g z - a * c := by linear_combination hfix
        _ = a * (g z - c) := by ring
    have hpos : 1 < ‖a‖ := centered_scalar_step_norm_gt_one f g T c a
      hf hg hnf hng hT hp hnp hcent
    have hcentneg : ∀ z, g (z + (-T)) - c = a⁻¹ * (g z - c) := by
      intro z
      have hh := hcent (z + (-T))
      have ht : z + (-T) + T = z := by ring
      rw [ht] at hh
      calc
        g (z + (-T)) - c = a⁻¹ * (a * (g (z + (-T)) - c)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ * (g z - c) := by rw [← hh]
    have hneg : 1 < ‖a⁻¹‖ := centered_scalar_step_norm_gt_one f g (-T) c a⁻¹
      hf hg hnf hng (neg_ne_zero.mpr hT) (period_neg (f ∘ g) T hp) hnp hcentneg
    rw [norm_inv] at hneg
    exact (not_lt_of_ge (le_of_lt (inv_lt_one_of_one_lt₀ hpos))) hneg
  have htrans : TranslationStep g T b := by
    intro z
    simpa [ha1] using hstep z
  have hb : b ≠ 0 := by
    intro he
    apply hnp T hT
    intro z
    simpa [he] using htrans z
  exact ⟨ha1, hb, htrans, outer_period_of_inner_translation f g T b hf hg hng hp htrans⟩

#print axioms centered_scalar_step_norm_gt_one
#print axioms outer_period_of_inner_translation
#print axioms affine_descent_nonperiodic_translation
end Renyi
