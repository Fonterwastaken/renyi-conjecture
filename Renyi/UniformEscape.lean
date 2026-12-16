import Renyi.Escape
import Renyi.Orbit

open Filter
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Locally uniform escape: isolated fiber, regular point density, sphere barrier,
and sequential compactness. No added axioms. -/

theorem entire_fiber_sphere_barrier (f : ℂ → ℂ) (w : ℂ)
    (hf : Differentiable ℂ f) (hnc : Nonconstant f) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : ℂ, dist v w = r → f v ≠ f w := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have hca : AnalyticOnNhd ℂ (fun _ : ℂ => f w) Set.univ :=
    fun _ _ => analyticAt_const
  rcases (hf.analyticAt w).eventually_eq_or_eventually_ne
      (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => f w) w) with he | hn
  · have hh : f = (fun _ : ℂ => f w) := hfa.eq_of_eventuallyEq hca he
    obtain ⟨x, y, hxy⟩ := hnc
    exact False.elim (hxy ((congrFun hh x).trans (congrFun hh y).symm))
  · have hm : {v : ℂ | f v ≠ f w} ∈ 𝓝[({w} : Set ℂ)ᶜ] w := hn
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hm
    refine ⟨ε / 2, by positivity, ?_⟩
    intro v hv
    have hvne : v ≠ w := by
      intro h
      rw [h, dist_self] at hv
      linarith
    have hb : v ∈ Metric.ball w ε := by
      change dist v w < ε
      rw [hv]
      linarith
    have hs : v ∈ ({w} : Set ℂ)ᶜ := by simpa using hvne
    exact hsub ⟨hb, hs⟩

theorem entire_regular_point_in_ball (F : ℂ → ℂ) (z : ℂ) (r : ℝ)
    (hf : Differentiable ℂ F) (hnc : Nonconstant F) (hr : 0 < r) :
    ∃ x ∈ Metric.ball z r, deriv F x ≠ 0 := by
  by_contra hn
  push_neg at hn
  have hzero : (Metric.ball z r).EqOn (deriv F) 0 :=
    fun x hx => hn x hx
  have he : ∀ᶠ x in 𝓝 z, F x = F z := by
    filter_upwards [Metric.ball_mem_nhds z hr] with x hx
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball z r).isPreconnected hf.differentiableOn hzero hx
      (Metric.mem_ball_self hr)
  have hfa : AnalyticOnNhd ℂ F Set.univ := fun x _ => hf.analyticAt x
  have hca : AnalyticOnNhd ℂ (fun _ : ℂ => F z) Set.univ :=
    fun _ _ => analyticAt_const
  have hh : F = (fun _ : ℂ => F z) := hfa.eq_of_eventuallyEq hca he
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy ((congrFun hh x).trans (congrFun hh y).symm)

theorem uniform_positive_shift_avoids_compacts
    (f g : ℂ → ℂ) (T : ℂ) (K L : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnc : Nonconstant f) (hnF : Nonconstant (f ∘ g))
    (hT : T ≠ 0) (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, g (z + (n : ℂ) * T) ∉ L := by
  classical
  by_contra hnot
  have hbad : ∃ᶠ n : ℕ in atTop, ∃ z ∈ K, g (z + (n : ℂ) * T) ∈ L := by
    simpa [Filter.Frequently] using hnot
  obtain ⟨ns, hns, hs⟩ := extraction_of_frequently_atTop hbad
  choose x hxK hxL using hs
  let u : ℕ → ℂ × ℂ := fun n => (x n, g (x n + (ns n : ℂ) * T))
  have hu : ∀ n, u n ∈ K ×ˢ L := fun n => ⟨hxK n, hxL n⟩
  obtain ⟨a, _, phi, hphi, ht⟩ := (hK.prod hL).tendsto_subseq hu
  have hxt : Tendsto (fun n => x (phi n)) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp ht
  have hyt : Tendsto (fun n => g (x (phi n) + (ns (phi n) : ℂ) * T))
      atTop (𝓝 a.2) := (continuous_snd.tendsto a).comp ht
  let F : ℂ → ℂ := f ∘ g
  have hFd : Differentiable ℂ F := hf.comp hg
  have hFt : Tendsto (fun n => F (x (phi n))) atTop (𝓝 (F a.1)) :=
    (hFd.continuous.tendsto a.1).comp hxt
  have hft : Tendsto (fun n => f (g (x (phi n) + (ns (phi n) : ℂ) * T)))
      atTop (𝓝 (f a.2)) := (hf.continuous.tendsto a.2).comp hyt
  have he : (fun n => f (g (x (phi n) + (ns (phi n) : ℂ) * T))) =
      (fun n => F (x (phi n))) := by
    funext n
    exact fiber_orbit f g T hp (x (phi n)) (ns (phi n))
  rw [he] at hft
  have hva : F a.1 = f a.2 := tendsto_nhds_unique hFt hft
  obtain ⟨r, hr, hbar⟩ := entire_fiber_sphere_barrier f a.2 hf hnc
  let B : Set ℂ := f '' Metric.sphere a.2 r
  have hB : IsCompact B := (isCompact_sphere _ _).image hf.continuous
  have hnotB : F a.1 ∉ B := by
    rintro ⟨v, hv, heq⟩
    exact hbar v (Metric.mem_sphere.mp hv) (heq.trans hva)
  have hU : F ⁻¹' Bᶜ ∈ 𝓝 a.1 :=
    (hB.isClosed.isOpen_compl.preimage hFd.continuous).mem_nhds hnotB
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨z, hz, hzreg⟩ := entire_regular_point_in_ball F a.1 ε hFd hnF hε
  have hloc : ∀ᶠ n : ℕ in atTop, x (phi n) ∈ Metric.ball a.1 ε :=
    hxt.eventually (Metric.ball_mem_nhds _ hε)
  have hloc' : ∀ᶠ n : ℕ in atTop,
      g (x (phi n) + (ns (phi n) : ℂ) * T) ∈ Metric.ball a.2 r :=
    hyt.eventually (Metric.ball_mem_nhds _ hr)
  have hesc0 := regular_shift_orbit_avoids_compact f g T z
    (Metric.closedBall a.2 r) hf hg hnc hT hp hnp hzreg (isCompact_closedBall _ _)
  have hesc : ∀ᶠ n : ℕ in atTop,
      g (z + (ns (phi n) : ℂ) * T) ∉ Metric.closedBall a.2 r :=
    (hns.comp hphi).tendsto_atTop.eventually hesc0
  obtain ⟨n, hn1, hn2, hn3⟩ := (hloc.and (hloc'.and hesc)).exists
  let d : ℂ := (ns (phi n) : ℂ) * T
  have hdist : Continuous (fun v : ℂ => dist (g (v + d)) a.2) :=
    (hg.continuous.comp (continuous_id.add continuous_const)).dist continuous_const
  have hl : dist (g (x (phi n) + d)) a.2 ≤ r :=
    le_of_lt (Metric.mem_ball.mp hn2)
  have hh : r ≤ dist (g (z + d)) a.2 := by
    have hh' : ¬ dist (g (z + d)) a.2 ≤ r := hn3
    exact le_of_lt (lt_of_not_ge hh')
  obtain ⟨v, hv, hvd⟩ := (convex_ball a.1 ε).isPreconnected.intermediate_value₂
    hn1 hz hdist.continuousOn continuousOn_const hl hh
  have hfv : F v ∉ B := hsub hv
  apply hfv
  exact ⟨g (v + d), Metric.mem_sphere.mpr hvd,
    fiber_orbit f g T hp v (ns (phi n))⟩

theorem uniform_negative_shift_avoids_compacts
    (f g : ℂ → ℂ) (T : ℂ) (K L : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnc : Nonconstant f) (hnF : Nonconstant (f ∘ g))
    (hT : T ≠ 0) (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hK : IsCompact K) (hL : IsCompact L) :
    ∀ᶠ n : ℕ in atTop, ∀ z ∈ K, g (z + (n : ℂ) * (-T)) ∉ L :=
  uniform_positive_shift_avoids_compacts f g (-T) K L hf hg hnc hnF
    (neg_ne_zero.mpr hT) (period_neg (f ∘ g) T hp) hnp hK hL

#print axioms entire_fiber_sphere_barrier
#print axioms entire_regular_point_in_ball
#print axioms uniform_positive_shift_avoids_compacts
#print axioms uniform_negative_shift_avoids_compacts
end Renyi
