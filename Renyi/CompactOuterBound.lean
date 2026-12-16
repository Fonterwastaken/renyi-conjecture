import Renyi.OuterFactorBound

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

theorem outer_factor_bound_on_attained_compact
    (F H : ℂ → ℂ) (A B : ℕ → ℂ → ℂ) (K : Set ℂ)
    (hF : Continuous F) (hnF : Nonconstant F)
    (hH : Differentiable ℂ H) (hnH : Nonconstant H)
    (hA : ∀ n, Differentiable ℂ (A n))
    (hcomp : ∀ n z, B n (A n z) = F z)
    (hconv : CompactUniformLimit A H)
    (hK : IsCompact K) (hsub : K ⊆ range H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ K, ‖B n u‖ ≤ C := by
  classical
  have hlocal : ∀ u : K, ∃ r C : ℝ, 0 < r ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop, ∀ v ∈ ball (u : ℂ) r, ‖B n v‖ ≤ C := by
    intro u
    obtain ⟨w, hw⟩ := hsub u.property
    obtain ⟨r,C,hr,hC,he⟩ :=
      outer_factor_bound_near_limit_value F H A B w hF hnF hH hnH hA hcomp hconv
    exact ⟨r,C,hr,hC,by simpa only [hw] using he⟩
  choose r C hr hC he using hlocal
  let U : K → Set ℂ := fun u => ball (u : ℂ) (r u)
  have hc : K ⊆ ⋃ u : K, U u := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover U (fun _ => isOpen_ball) hc
  have hfinite : ∀ s : Finset K,
      ∃ M : ℝ, 0 < M ∧ ∀ᶠ n : ℕ in atTop,
        ∀ v ∈ ⋃ u ∈ s, U u, ‖B n v‖ ≤ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,by norm_num,Eventually.of_forall ?_⟩
      simp
    | @insert u s hus ih =>
      obtain ⟨M,hM,hbound⟩ := ih
      refine ⟨max M (C u),lt_of_lt_of_le hM (le_max_left _ _),?_⟩
      filter_upwards [hbound, he u] with n hn hnu
      intro v hv
      obtain ⟨j,hj,hvj⟩ := mem_iUnion₂.mp hv
      rcases Finset.mem_insert.mp hj with hju | hjs
      · subst j
        exact (hnu v hvj).trans (le_max_right _ _)
      · exact (hn v (mem_iUnion₂.mpr ⟨j,hjs,hvj⟩)).trans (le_max_left _ _)
  obtain ⟨M,hM,hbound⟩ := hfinite t
  exact ⟨M,hM,hbound.mono (fun n hn v hv => hn v (ht hv))⟩

theorem period_from_pointwise_approximate_symmetries
    (F : ℂ → ℂ) (S : ℂ) (A : ℕ → ℂ → ℂ)
    (hF : Continuous F)
    (hlim : ∀ z, Tendsto (fun n => A n z) atTop (𝓝 (z+S)))
    (hsym : ∀ z, ∀ᶠ n : ℕ in atTop, F (A n z) = F z) :
    HasPeriod F S := by
  intro z
  have ht : Tendsto (fun n => F (A n z)) atTop (𝓝 (F (z+S))) :=
    (hF.tendsto (z+S)).comp (hlim z)
  have ht' : Tendsto (fun n => F (A n z)) atTop (𝓝 (F z)) := by
    exact (tendsto_congr' (hsym z)).mpr tendsto_const_nhds
  exact tendsto_nhds_unique ht ht'

#print axioms outer_factor_bound_on_attained_compact
#print axioms period_from_pointwise_approximate_symmetries
end Renyi
