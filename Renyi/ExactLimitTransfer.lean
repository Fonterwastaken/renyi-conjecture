import Renyi.UniformEscape

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Exact transfer of fibers via a quantitative open mapping theorem.
The compact-uniform convergence assumption is explicit. No normal-family
theorem or additional axioms are asserted in this file. -/

theorem entire_not_locally_constant (h : ℂ → ℂ) (w : ℂ)
    (hd : Differentiable ℂ h) (hn : Nonconstant h) :
    ∃ᶠ v in 𝓝 w, h v ≠ h w := by
  intro he
  have he' : ∀ᶠ v in 𝓝 w, h v = h w := by simpa using he
  have ha : AnalyticOnNhd ℂ h univ := fun x _ => hd.analyticAt x
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => h w) univ :=
    fun _ _ => analyticAt_const
  have hh : h = (fun _ : ℂ => h w) := ha.eq_of_eventuallyEq hc he'
  obtain ⟨x, y, hxy⟩ := hn
  exact hxy ((congrFun hh x).trans (congrFun hh y).symm)

theorem entire_fiber_unique_near (h : ℂ → ℂ) (w a : ℂ)
    (hd : Differentiable ℂ h) (hn : Nonconstant h) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ closedBall w r, h v = a → v = w := by
  have ha : AnalyticOnNhd ℂ h univ := fun x _ => hd.analyticAt x
  have hc : AnalyticOnNhd ℂ (fun _ : ℂ => a) univ :=
    fun _ _ => analyticAt_const
  rcases (hd.analyticAt w).eventually_eq_or_eventually_ne
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => a) w) with he | he
  · have hh : h = (fun _ : ℂ => a) := ha.eq_of_eventuallyEq hc he
    obtain ⟨x, y, hxy⟩ := hn
    exact False.elim (hxy ((congrFun hh x).trans (congrFun hh y).symm))
  · have hm : {v : ℂ | h v ≠ a} ∈ 𝓝[({w} : Set ℂ)ᶜ] w := he
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hm
    refine ⟨ε / 2, by positivity, ?_⟩
    intro v hv hval
    by_contra hvw
    have hb : v ∈ ball w ε := by
      have hh := mem_closedBall.mp hv
      exact mem_ball.mpr (by linarith)
    have hs : v ∈ ({w} : Set ℂ)ᶜ := by simpa using hvw
    exact hsub ⟨hb, hs⟩ hval

theorem entire_comp_nonconstant (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnf : Nonconstant f) (hng : Nonconstant g) :
    Nonconstant (f ∘ g) := by
  by_contra hn
  unfold Nonconstant at hn
  push_neg at hn
  have ha : AnalyticOnNhd ℂ g univ := fun x _ => hg.analyticAt x
  rcases ha.is_constant_or_isOpen isPreconnected_univ with hc | ho
  · obtain ⟨c, hc⟩ := hc
    obtain ⟨x,y,hxy⟩ := hng
    exact hxy ((hc x (mem_univ x)).trans (hc y (mem_univ y)).symm)
  · have hopen : IsOpen (g '' univ) := ho univ (Subset.rfl) isOpen_univ
    have hm : g 0 ∈ g '' univ := ⟨0, mem_univ _, rfl⟩
    have he : ∀ᶠ u in 𝓝 (g 0), f u = f (g 0) := by
      filter_upwards [hopen.mem_nhds hm] with u hu
      obtain ⟨x, _, rfl⟩ := hu
      exact hn x 0
    exact (entire_not_locally_constant f (g 0) hf hnf) (by simpa using he)

/-- A limit fiber forces eventual exact membership in the approximating fibers,
provided all approximating fibers refine one fixed nonconstant entire fiber relation. -/
theorem exact_limit_fiber_transfer (F H : ℂ → ℂ) (A : ℕ → ℂ → ℂ)
    (hF : Differentiable ℂ F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hfib : ∀ n z w, A n z = A n w → F z = F w)
    (hconv : ∀ K : Set ℂ, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ v ∈ K, dist (A n v) (H v) < ε)
    (z w : ℂ) (hzw : H z = H w) :
    ∀ᶠ n : ℕ in atTop, A n z = A n w := by
  obtain ⟨rF, hrF, hFu⟩ := entire_fiber_unique_near F w (F z) hF hnF
  obtain ⟨rH, hrH, hHu⟩ := entire_fiber_unique_near H w (H w) hH hnH
  let r : ℝ := min rF rH
  have hr : 0 < r := lt_min hrF hrH
  have hs : ∀ v ∈ sphere w r, H v ≠ H w := by
    intro v hv he
    have hv' : v ∈ closedBall w rH :=
      closedBall_subset_closedBall (min_le_right rF rH) (sphere_subset_closedBall hv)
    have hvw := hHu v hv' he
    have hd := mem_sphere.mp hv
    rw [hvw, dist_self] at hd
    exact hr.ne hd.symm
  obtain ⟨v₀,hv₀,hmin⟩ := (isCompact_sphere w r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr.le)
    ((hH.continuous.dist continuous_const).continuousOn :
      ContinuousOn (fun v => dist (H v) (H w)) (sphere w r))
  let δ : ℝ := dist (H v₀) (H w)
  have hδ : 0 < δ := dist_pos.mpr (hs v₀ hv₀)
  have hsmall := hconv (closedBall w r ∪ {z})
    ((isCompact_closedBall w r).union isCompact_singleton) (δ / 8) (by positivity)
  filter_upwards [hsmall] with n hn
  have hAw := hn w (Or.inl (mem_closedBall_self hr.le))
  have hAz := hn z (Or.inr (mem_singleton z))
  have hAn : Nonconstant (A n) := by
    obtain ⟨x,y,hxy⟩ := hnF
    exact ⟨x,y,fun he => hxy (hfib n x y he)⟩
  have hbound : ∀ v ∈ sphere w r, δ / 2 ≤ ‖A n v - A n w‖ := by
    intro v hv
    have hAv := hn v (Or.inl (sphere_subset_closedBall hv))
    have hAv' : dist (H v) (A n v) < δ / 8 := by
      simpa only [dist_comm] using hAv
    have hm : δ ≤ dist (H v) (H w) := hmin hv
    have h1 := dist_triangle (H v) (A n v) (H w)
    have h2 := dist_triangle (A n v) (A n w) (H w)
    rw [← dist_eq_norm]
    linarith
  have htarget : A n z ∈ ball (A n w) ((δ / 2) / 2) := by
    have hw' : dist (H w) (A n w) < δ / 8 := by
      simpa only [dist_comm] using hAw
    have ht := dist_triangle (A n z) (H w) (A n w)
    rw [hzw] at hAz
    exact mem_ball.mpr (by linarith)
  have hdiff : DiffContOnCl ℂ (A n) (ball w r) :=
    ⟨(hA n).differentiableOn, (hA n).continuous.continuousOn⟩
  obtain ⟨v,hv,he⟩ := hdiff.ball_subset_image_closedBall hr hbound
    (entire_not_locally_constant (A n) w (hA n) hAn) htarget
  have hvw := hFu v
    (closedBall_subset_closedBall (min_le_left rF rH) hv) (hfib n v z he)
  rw [hvw] at he
  exact he.symm

#print axioms entire_not_locally_constant
#print axioms entire_fiber_unique_near
#print axioms entire_comp_nonconstant
#print axioms exact_limit_fiber_transfer
end Renyi
