import Renyi.ShiftCollision

open Filter
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Compact avoidance in an entire-function fiber. The full uniform escape
theorem also needs the disk-boundary trapping argument. -/

theorem injective_entire_fiber_avoids_compact
    (f : ℂ → ℂ) (u : ℕ → ℂ) (c : ℂ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hnc : Nonconstant f)
    (hu : Function.Injective u) (hv : ∀ n, f (u n) = c)
    (hK : IsCompact K) : ∀ᶠ n in atTop, u n ∉ K := by
  classical
  by_contra hn
  have hfreq : ∃ᶠ n in atTop, u n ∈ K := by
    simpa [Filter.Frequently] using hn
  obtain ⟨a, _, phi, hphi, ht⟩ := hK.tendsto_subseq' hfreq
  have hi : Function.Injective (u ∘ phi) := hu.comp hphi.injective
  have hev : ∀ᶠ n in atTop, (u ∘ phi) n ≠ a := by
    by_cases hex : ∃ n, (u ∘ phi) n = a
    · obtain ⟨n, hn'⟩ := hex
      filter_upwards [eventually_gt_atTop n] with m hm
      intro hm'
      have he := hi (hm'.trans hn'.symm)
      omega
    · exact Eventually.of_forall (fun n h => hex ⟨n, h⟩)
  have ht' : Tendsto (u ∘ phi) atTop (𝓝[({a} : Set ℂ)ᶜ] a) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, by simpa using hev⟩
  have hfr : ∃ᶠ x in 𝓝[({a} : Set ℂ)ᶜ] a, f x = c := by
    intro he
    obtain ⟨n, hn'⟩ := (ht'.eventually he).exists
    exact hn' (hv (phi n))
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun x _ => hf.analyticAt x
  have hca : AnalyticOnNhd ℂ (fun _ : ℂ => c) Set.univ :=
    fun _ _ => analyticAt_const
  have heq : f = (fun _ : ℂ => c) := hfa.eq_of_frequently_eq hca hfr
  obtain ⟨x, y, hxy⟩ := hnc
  exact hxy ((congrFun heq x).trans (congrFun heq y).symm)

theorem regular_shift_orbit_injective
    (f g : ℂ → ℂ) (T z : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hT : T ≠ 0) (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hreg : deriv (f ∘ g) z ≠ 0) :
    Function.Injective (fun n : ℕ => g (z + (n : ℂ) * T)) := by
  intro n m he
  have hn : HasPeriod (f ∘ g) ((n : ℂ) * T) :=
    fun x => period_nat (f ∘ g) T hp x n
  have hm : HasPeriod (f ∘ g) ((m : ℂ) * T) :=
    fun x => period_nat (f ∘ g) T hp x m
  let gn : ℂ → ℂ := fun x => g (x + (n : ℂ) * T)
  have hgn : Differentiable ℂ gn :=
    hg.comp (differentiable_id.add_const ((n : ℂ) * T))
  have hcomp : f ∘ gn = f ∘ g := funext (fun x => hn x)
  have hregn : deriv f (g (z + (n : ℂ) * T)) ≠ 0 :=
    regular_outer_of_regular_composite f gn z hf hgn (by rw [hcomp]; exact hreg)
  have hperiod : HasPeriod g ((n : ℂ) * T - (m : ℂ) * T) :=
    period_of_two_regular_shift_collision f g ((n : ℂ) * T)
      ((m : ℂ) * T) z hf hg hn hm he hregn
  by_contra hne
  have hc : (n : ℂ) ≠ (m : ℂ) := by exact_mod_cast hne
  have hdiff : (n : ℂ) * T - (m : ℂ) * T ≠ 0 := by
    rw [← sub_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hc) hT
  exact hnp _ hdiff hperiod

theorem regular_shift_orbit_avoids_compact
    (f g : ℂ → ℂ) (T z : ℂ) (K : Set ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hnc : Nonconstant f) (hT : T ≠ 0)
    (hp : HasPeriod (f ∘ g) T)
    (hnp : ∀ S : ℂ, S ≠ 0 → ¬ HasPeriod g S)
    (hreg : deriv (f ∘ g) z ≠ 0) (hK : IsCompact K) :
    ∀ᶠ n : ℕ in atTop, g (z + (n : ℂ) * T) ∉ K := by
  exact injective_entire_fiber_avoids_compact f
    (fun n : ℕ => g (z + (n : ℂ) * T)) (f (g z)) K hf hnc
    (regular_shift_orbit_injective f g T z hf hg hT hp hnp hreg)
    (fun n => fiber_orbit f g T hp z n) hK

#print axioms injective_entire_fiber_avoids_compact
#print axioms regular_shift_orbit_injective
#print axioms regular_shift_orbit_avoids_compact
end Renyi
