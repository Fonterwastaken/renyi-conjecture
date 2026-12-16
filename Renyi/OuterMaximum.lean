import Renyi.CompactOuterBound

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

theorem entire_bound_inside_sphere
    (B : ℂ → ℂ) (w : ℂ) (r C : ℝ)
    (hB : Differentiable ℂ B)
    (hbound : ∀ u ∈ sphere w r, ‖B u‖ ≤ C)
    (z : ℂ) (hz : z ∈ ball w r) :
    ‖B z‖ ≤ C := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball w r) Metric.isBounded_ball
    ⟨hB.differentiableOn,hB.continuous.continuousOn⟩
  · intro u hu
    have hu' : u ∈ closure (ball w r) \ ball w r := by
      simpa only [frontier, isOpen_ball.interior_eq] using hu
    have hcl : u ∈ closedBall w r :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall) hu'.1
    have hdist : dist u w = r :=
      le_antisymm (mem_closedBall.mp hcl)
        (le_of_not_gt (fun h => hu'.2 (mem_ball.mpr h)))
    exact hbound u (mem_sphere.mpr hdist)
  · exact subset_closure hz

theorem outer_factor_bound_from_attained_circle
    (F H : ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (w : ℂ) (r : ℝ)
    (hF : Continuous F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hB : ∀ n, Differentiable ℂ (B n))
    (hcomp : ∀ n z, B n (A n z) = F z)
    (hconv : CompactUniformLimit A H)
    (hsub : sphere w r ⊆ range H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ ball w r, ‖B n u‖ ≤ C := by
  obtain ⟨C,hC,hbound⟩ := outer_factor_bound_on_attained_compact
    F H A B (sphere w r) hF hnF hH hnH hA hcomp hconv
    (isCompact_sphere _ _) hsub
  exact ⟨C,hC,hbound.mono (fun n hn u hu =>
    entire_bound_inside_sphere (B n) w r C (hB n) hn u hu)⟩

theorem outer_factor_eventually_bounded_on_compact
    (F H : ℂ → ℂ) (A B : ℕ → ℂ → ℂ)
    (hF : Continuous F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hB : ∀ n, Differentiable ℂ (B n))
    (hcomp : ∀ n z, B n (A n z) = F z)
    (hconv : CompactUniformLimit A H)
    (homit : ∃ c : ℂ, ∀ u : ℂ, u ≠ c → u ∈ range H)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ K, ‖B n u‖ ≤ C := by
  obtain ⟨c,hc⟩ := homit
  by_cases hne : K.Nonempty
  · obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
    let r : ℝ := ‖v‖ + ‖c‖ + 1
    have hs : sphere (0 : ℂ) r ⊆ range H := by
      intro u hu
      apply hc
      intro he
      have hh := mem_sphere.mp hu
      rw [he, dist_zero_right] at hh
      dsimp [r] at hh
      linarith [norm_nonneg v]
    obtain ⟨C,hC,hbound⟩ := outer_factor_bound_from_attained_circle
      F H A B 0 r hF hnF hH hnH hA hB hcomp hconv hs
    refine ⟨C,hC,hbound.mono ?_⟩
    intro n hn u hu
    apply hn u
    rw [mem_ball, dist_zero_right]
    have hh : ‖u‖ ≤ ‖v‖ := hmax hu
    dsimp [r]
    linarith [norm_nonneg c]
  · exact ⟨1,by norm_num,Eventually.of_forall
      (fun n u hu => False.elim (hne ⟨u,hu⟩))⟩

#print axioms entire_bound_inside_sphere
#print axioms outer_factor_bound_from_attained_circle
#print axioms outer_factor_eventually_bounded_on_compact
end Renyi
