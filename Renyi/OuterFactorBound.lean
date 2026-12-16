import Renyi.SlowVariation

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Local boundedness of outer factors near an attained value of the
nonconstant inner limit. Uses the quantitative open mapping theorem. -/

theorem outer_factor_bound_near_limit_value
    (F H : ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (w : ℂ)
    (hF : Continuous F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hcomp : ∀ n z, B n (A n z) = F z)
    (hconv : CompactUniformLimit A H) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ ball (H w) r, ‖B n u‖ ≤ C := by
  obtain ⟨r, hr, hbar⟩ := entire_fiber_sphere_barrier H w hH hnH
  obtain ⟨v₀,hv₀,hmin⟩ := (isCompact_sphere w r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hH.continuous.dist continuous_const).continuousOn :
      ContinuousOn (fun v => dist (H v) (H w)) (sphere w r))
  let δ : ℝ := dist (H v₀) (H w)
  have hδ : 0 < δ := dist_pos.mpr (hbar v₀ (mem_sphere.mp hv₀))
  obtain ⟨v₁,hv₁,hmax⟩ := (isCompact_closedBall w r).exists_isMaxOn
    ⟨w, mem_closedBall_self hr.le⟩ (continuous_norm.comp hF).continuousOn
  refine ⟨δ / 8, ‖F v₁‖ + 1, by positivity, by positivity, ?_⟩
  have hsmall := hconv (closedBall w r) (isCompact_closedBall w r)
    (δ / 8) (by positivity)
  filter_upwards [hsmall] with n hn
  have hAw := hn w (mem_closedBall_self hr.le)
  have hAn : Nonconstant (A n) := by
    obtain ⟨x,y,hxy⟩ := hnF
    exact ⟨x,y,fun he => hxy (by rw [← hcomp n x, ← hcomp n y, he])⟩
  have hbound : ∀ v ∈ sphere w r, δ / 2 ≤ ‖A n v - A n w‖ := by
    intro v hv
    have hAv := hn v (sphere_subset_closedBall hv)
    have hAv' : dist (H v) (A n v) < δ / 8 := by
      simpa only [dist_comm] using hAv
    have hm : δ ≤ dist (H v) (H w) := hmin hv
    have h1 := dist_triangle (H v) (A n v) (H w)
    have h2 := dist_triangle (A n v) (A n w) (H w)
    rw [← dist_eq_norm]
    linarith
  have hdiff : DiffContOnCl ℂ (A n) (ball w r) :=
    ⟨(hA n).differentiableOn, (hA n).continuous.continuousOn⟩
  intro u hu
  have htarget : u ∈ ball (A n w) ((δ / 2) / 2) := by
    have hw' : dist (H w) (A n w) < δ / 8 := by
      simpa only [dist_comm] using hAw
    have ht := dist_triangle u (H w) (A n w)
    have hu' := mem_ball.mp hu
    exact mem_ball.mpr (by linarith)
  obtain ⟨v,hv,he⟩ := hdiff.ball_subset_image_closedBall hr hbound
    (entire_not_locally_constant (A n) w (hA n) hAn) htarget
  rw [← he, hcomp n v]
  have hh : ‖F v‖ ≤ ‖F v₁‖ := hmax hv
  linarith

#print axioms outer_factor_bound_near_limit_value
end Renyi
