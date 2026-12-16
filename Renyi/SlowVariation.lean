import Renyi.LimitSymmetry

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! The quantitative F5 implication. Normality of the outer factors is
represented by an explicit equicontinuity hypothesis, rather than an unproved assertion. -/

def LocallyEquicontinuousFamily (A : ℕ → ℂ → ℂ) : Prop :=
  ∀ R ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      dist x y < δ → dist (A n x) (A n y) < ε

theorem affine_scale_small_relative_to_center
    (f : ℂ → ℂ) (a b : ℕ → ℂ)
    (hnf : Nonconstant f)
    (ha : ∀ n, a n ≠ 0)
    (hb : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, R < ‖b n‖)
    (heq : LocallyEquicontinuousFamily (fun n u => f (a n * u + b n))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ‖a n‖ < ε * ‖b n‖ := by
  intro ε hε
  obtain ⟨v,w,hvw⟩ := hnf
  let R : ℝ := ‖v‖ + ‖w‖ + 1 / ε
  have hd : 0 < dist (f v) (f w) := dist_pos.mpr hvw
  obtain ⟨δ,hδ,huniform⟩ := heq R (dist (f v) (f w)) hd
  filter_upwards [hb (max 1 (dist v w / δ) / ε)] with n hn
  by_contra hbad
  have hbad' : ε * ‖b n‖ ≤ ‖a n‖ := le_of_not_gt hbad
  have hlarge : max 1 (dist v w / δ) < ‖a n‖ := by
    have hh := (div_lt_iff₀ hε).mp hn
    exact hh.trans_le (by simpa [mul_comm] using hbad')
  have ha1 : 1 < ‖a n‖ := (le_max_left _ _).trans_lt hlarge
  have haδ : dist v w / δ < ‖a n‖ := (le_max_right _ _).trans_lt hlarge
  have ha0 : 0 < ‖a n‖ := norm_pos_iff.mpr (ha n)
  have hbnd : ‖b n‖ ≤ ‖a n‖ / ε :=
    (le_div_iff₀ hε).2 (by simpa [mul_comm] using hbad')
  have hbprod : ‖b n‖ ≤ (1 / ε) * ‖a n‖ := by
    simpa [div_eq_mul_inv, mul_comm] using hbnd
  let x : ℂ := (v - b n) / a n
  let y : ℂ := (w - b n) / a n
  have hx : ‖x‖ ≤ R := by
    change ‖(v - b n) / a n‖ ≤ R
    rw [norm_div]
    apply (div_le_iff₀ ha0).2
    have hvprod : ‖v‖ ≤ ‖v‖ * ‖a n‖ := by
      calc
        ‖v‖ = ‖v‖ * 1 := (mul_one _).symm
        _ ≤ ‖v‖ * ‖a n‖ := mul_le_mul_of_nonneg_left ha1.le (norm_nonneg _)
    calc
      ‖v - b n‖ ≤ ‖v‖ + ‖b n‖ := norm_sub_le _ _
      _ ≤ R * ‖a n‖ := by
        dsimp [R]
        nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg (a n))]
  have hy : ‖y‖ ≤ R := by
    change ‖(w - b n) / a n‖ ≤ R
    rw [norm_div]
    apply (div_le_iff₀ ha0).2
    have hwprod : ‖w‖ ≤ ‖w‖ * ‖a n‖ := by
      calc
        ‖w‖ = ‖w‖ * 1 := (mul_one _).symm
        _ ≤ ‖w‖ * ‖a n‖ := mul_le_mul_of_nonneg_left ha1.le (norm_nonneg _)
    calc
      ‖w - b n‖ ≤ ‖w‖ + ‖b n‖ := norm_sub_le _ _
      _ ≤ R * ‖a n‖ := by
        dsimp [R]
        nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg (a n))]
  have hxy : dist x y < δ := by
    have hs : x - y = (v - w) / a n := by
      dsimp [x,y]
      rw [← sub_div]
      congr 1
      ring
    rw [dist_eq_norm, hs, norm_div, ← dist_eq_norm]
    exact (div_lt_iff₀ ha0).2 (by
      have hh := (div_lt_iff₀ hδ).mp haδ
      simpa [mul_comm] using hh)
  have hax : a n * x + b n = v := by
    dsimp [x]
    field_simp [ha n] <;> ring
  have hay : a n * y + b n = w := by
    dsimp [y]
    field_simp [ha n] <;> ring
  have hcontr := huniform n x y hx hy hxy
  change dist (f (a n * x + b n)) (f (a n * y + b n)) <
    dist (f v) (f w) at hcontr
  rw [hax, hay] at hcontr
  exact (lt_irrefl _ hcontr)

theorem normalized_local_bound_implies_slow_variation
    (G H : ℕ → ℂ → ℂ) (a b : ℕ → ℂ)
    (hrep : ∀ n z, G n z = a n * H n z + b n)
    (hsmall : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ‖a n‖ < ε * ‖b n‖)
    (hbound : ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ n z, z ∈ K → ‖H n z‖ ≤ C) :
    ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖G n z - b n‖ < ε * ‖b n‖ := by
  intro K hK ε hε
  obtain ⟨C,hC,hKC⟩ := hbound K hK
  filter_upwards [hsmall (ε / C) (div_pos hε hC)] with n hn
  intro z hz
  rw [hrep n z, add_sub_cancel_right, norm_mul]
  calc
    ‖a n‖ * ‖H n z‖ ≤ ‖a n‖ * C :=
      mul_le_mul_of_nonneg_left (hKC n z hz) (norm_nonneg _)
    _ < (ε / C * ‖b n‖) * C := mul_lt_mul_of_pos_right hn hC
    _ = ε * ‖b n‖ := by field_simp [ne_of_gt hC] <;> ring

theorem slow_variation_from_normalized_factor_bounds
    (f : ℂ → ℂ) (G H : ℕ → ℂ → ℂ) (a b : ℕ → ℂ)
    (hnf : Nonconstant f) (ha : ∀ n, a n ≠ 0)
    (hb : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, R < ‖b n‖)
    (hrep : ∀ n z, G n z = a n * H n z + b n)
    (heq : LocallyEquicontinuousFamily (fun n u => f (a n * u + b n)))
    (hbound : ∀ K : Set ℂ, IsCompact K →
      ∃ C : ℝ, 0 < C ∧ ∀ n z, z ∈ K → ‖H n z‖ ≤ C) :
    ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, ‖G n z - b n‖ < ε * ‖b n‖ :=
  normalized_local_bound_implies_slow_variation G H a b hrep
    (affine_scale_small_relative_to_center f a b hnf ha hb heq) hbound

#print axioms affine_scale_small_relative_to_center
#print axioms normalized_local_bound_implies_slow_variation
#print axioms slow_variation_from_normalized_factor_bounds
end Renyi
