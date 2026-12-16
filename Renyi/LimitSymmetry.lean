import Renyi.ExactLimitTransfer

open Filter
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Exact global symmetry transfer from compact-uniform limits.
The convergence hypothesis is explicit; this module does not assert normality. -/

def CompactUniformLimit (A : ℕ → ℂ → ℂ) (H : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, dist (A n v) (H v) < ε

theorem limit_fiber_refines (F H : ℂ → ℂ) (A : ℕ → ℂ → ℂ)
    (hF : Differentiable ℂ F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hfib : ∀ n z w, A n z = A n w → F z = F w)
    (hconv : CompactUniformLimit A H) (z w : ℂ)
    (he : H z = H w) : F z = F w := by
  obtain ⟨n, hn⟩ := (exact_limit_fiber_transfer F H A hF hnF hH hnH
    hA hfib hconv z w he).exists
  exact hfib n z w hn

theorem affine_scale_fiber_cancel (g : ℂ → ℂ) (a b s z w : ℂ)
    (ha : a ≠ 0)
    (he : a * g (z + s) + b = a * g (w + s) + b) :
    g (z + s) = g (w + s) := by
  exact mul_left_cancel₀ ha (add_right_cancel he)

theorem affine_symmetry_from_normalized_shift_limit
    (f g H : ℂ → ℂ) (a b s : ℕ → ℂ) (α β : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (ha : ∀ n, a n ≠ 0)
    (hs : ∀ n, HasPeriod (f ∘ g) (s n))
    (hconv : CompactUniformLimit (fun n z => a n * g (z + s n) + b n) H)
    (hSym : ∀ z, H (α * z + β) = H z) :
    ∀ᶠ n : ℕ in atTop, ∀ z, g (α * z + β + (1 - α) * s n) = g z := by
  let F : ℂ → ℂ := f ∘ g
  let A : ℕ → ℂ → ℂ := fun n z => a n * g (z + s n) + b n
  have hF : Differentiable ℂ F := hf.comp hg
  have hnF : Nonconstant F := entire_comp_nonconstant f g hf hg hnf hng
  have hA : ∀ n, Differentiable ℂ (A n) := by
    intro n
    exact ((hg.comp (differentiable_id.add_const (s n))).const_mul (a n)).add_const (b n)
  have hFib : ∀ n z w, A n z = A n w → F z = F w := by
    intro n z w he
    have he' := affine_scale_fiber_cancel g (a n) (b n) (s n) z w (ha n) he
    calc
      F z = f (g (z + s n)) := (hs n z).symm
      _ = f (g (w + s n)) := congrArg f he'
      _ = F w := hs n w
  have hFSym : ∀ z, F (α * z + β) = F z := fun z =>
    limit_fiber_refines F H A hF hnF hH hnH hA hFib hconv
      (α * z + β) z (hSym z)
  obtain ⟨z₀, _, hz₀⟩ := entire_regular_point_in_ball F 0 1 hF hnF (by norm_num)
  have hEq := exact_limit_fiber_transfer F H A hF hnF hH hnH hA hFib hconv
    z₀ (α * z₀ + β) (hSym z₀).symm
  filter_upwards [hEq] with n hn
  let U : ℂ → ℂ := fun z => g (z + s n)
  let V : ℂ → ℂ := fun z => g (α * z + β + s n)
  have hU : Differentiable ℂ U := hg.comp (differentiable_id.add_const (s n))
  have hV : Differentiable ℂ V :=
    hg.comp (((differentiable_id.const_mul α).add_const β).add_const (s n))
  have hUF : f ∘ U = F := funext (hs n)
  have hreg : deriv f (U z₀) ≠ 0 :=
    regular_outer_of_regular_composite f U z₀ hf hU (by rw [hUF]; exact hz₀)
  have h0 : U z₀ = V z₀ :=
    affine_scale_fiber_cancel g (a n) (b n) (s n) z₀ (α * z₀ + β) (ha n) hn
  have hcomp : ∀ x, f (U x) = f (V x) := by
    intro x
    calc
      f (U x) = F x := hs n x
      _ = F (α * x + β) := (hFSym x).symm
      _ = f (V x) := (hs n (α * x + β)).symm
  have he : U = V := entire_regular_collision f U V z₀ hf hU hV hcomp h0 hreg
  intro z
  have hh : g (z - s n + s n) = g (α * (z - s n) + β + s n) :=
    congrFun he (z - s n)
  have hl : z - s n + s n = z := by ring
  have hr : α * (z - s n) + β + s n = α * z + β + (1 - α) * s n := by ring
  rw [hl, hr] at hh
  exact hh.symm

theorem period_of_normalized_shift_limit
    (f g H : ℂ → ℂ) (a b s : ℕ → ℂ) (L : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (ha : ∀ n, a n ≠ 0)
    (hs : ∀ n, HasPeriod (f ∘ g) (s n))
    (hconv : CompactUniformLimit (fun n z => a n * g (z + s n) + b n) H)
    (hL : HasPeriod H L) : HasPeriod g L := by
  have hSym : ∀ z : ℂ, H (1 * z + L) = H z := by
    intro z
    simpa using hL z
  obtain ⟨n, hn⟩ := (affine_symmetry_from_normalized_shift_limit
    f g H a b s 1 L hf hg hnf hng hH hnH ha hs hconv hSym).exists
  intro z
  simpa using hn z

theorem normalized_shift_limit_affine_symmetry_trivial
    (f g H : ℂ → ℂ) (a b s : ℕ → ℂ) (α β : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (ha : ∀ n, a n ≠ 0) (hα : α ≠ 0)
    (hs : ∀ n, HasPeriod (f ∘ g) (s n))
    (hi : Function.Injective s)
    (hnp : ∀ L : ℂ, L ≠ 0 → ¬ HasPeriod g L)
    (hconv : CompactUniformLimit (fun n z => a n * g (z + s n) + b n) H)
    (hSym : ∀ z, H (α * z + β) = H z) :
    α = 1 ∧ β = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (affine_symmetry_from_normalized_shift_limit f g H a b s α β
      hf hg hnf hng hH hnH ha hs hconv hSym)
  by_cases h1 : α = 1
  · subst α
    refine ⟨rfl, ?_⟩
    by_contra hb
    apply hnp β hb
    intro z
    simpa using hN N (le_refl N) z
  · exfalso
    let B : ℂ := β + (1 - α) * s N
    let C : ℂ := β + (1 - α) * s (N + 1)
    have hB : ∀ z, g (α * z + B) = g z := by
      intro z
      simpa only [B, ← add_assoc] using hN N (le_refl N) z
    have hC : ∀ z, g (α * z + C) = g z := by
      intro z
      simpa only [C, ← add_assoc] using hN (N + 1) (by omega) z
    have hper := period_from_two_affine_symmetries g α B C hα hB hC
    have hsn : s (N + 1) ≠ s N := by
      intro he
      have hh := hi he
      omega
    have hd : C - B = (1 - α) * (s (N + 1) - s N) := by
      dsimp [B, C]
      ring
    have hne : C - B ≠ 0 := by
      rw [hd]
      exact mul_ne_zero (sub_ne_zero.mpr (fun he => h1 he.symm)) (sub_ne_zero.mpr hsn)
    exact hnp (C - B) hne hper

#print axioms limit_fiber_refines
#print axioms affine_scale_fiber_cancel
#print axioms affine_symmetry_from_normalized_shift_limit
#print axioms period_of_normalized_shift_limit
#print axioms normalized_shift_limit_affine_symmetry_trivial
end Renyi
