import Renyi.LimitSymmetry

open Filter Set Metric
open scoped Topology

namespace Renyi
set_option autoImplicit false

/-! Quadratic discrete orbits and exact descent through their first difference.
The final holomorphic descent and polynomial-difference classification are
classical analytic steps, not included in this module. -/

theorem constant_second_difference_orbit
    (g D : ℂ → ℂ) (T c z : ℂ)
    (hg : ∀ x, g (x+T) = g x + D x)
    (hD : TranslationStep D T c) (n : ℕ) :
    g (z+(n:ℂ)*T) =
      g z + (n:ℂ)*D z + c*(n:ℂ)*((n:ℂ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, hg, ih,
      translation_nat D T c hD z n]
    ring

theorem constant_second_difference_fiber_descent
    (f g D : ℂ → ℂ) (T c : ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hD : Differentiable ℂ D)
    (hnf : Nonconstant f) (hng : Nonconstant g)
    (hc : c ≠ 0) (hp : HasPeriod (f ∘ g) T)
    (hstep : ∀ z, g (z+T) = g z + D z)
    (htrans : TranslationStep D T c) :
    ∀ z w, D z = D w → g z = g w := by
  let A : ℕ → ℂ → ℂ := fun n z => D z + g z / ((n+1:ℕ):ℂ)
  have hnD : Nonconstant D := by
    refine ⟨0+T,0,?_⟩
    rw [htrans]
    intro he
    exact hc (add_left_cancel (show D 0+c = D 0+0 by simpa using he))
  have hA : ∀ n, Differentiable ℂ (A n) :=
    fun n => hD.add (hg.div_const ((n+1:ℕ):ℂ))
  have hcast : ∀ n : ℕ, ((n+1:ℕ):ℂ) ≠ 0 := by
    intro n
    exact_mod_cast (show n+1 ≠ 0 by omega)
  have hrepr : ∀ n z, g (z+((n+1:ℕ):ℂ)*T) =
      ((n+1:ℕ):ℂ)*A n z + c*((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)-1)/2 := by
    intro n z
    rw [constant_second_difference_orbit g D T c z hstep htrans (n+1)]
    dsimp only [A]
    have hmul : ((n+1:ℕ):ℂ) * (g z / ((n+1:ℕ):ℂ)) = g z := by
      calc
        _ = (g z / ((n+1:ℕ):ℂ)) * ((n+1:ℕ):ℂ) := mul_comm _ _
        _ = g z := div_mul_cancel₀ _ (hcast n)
    rw [mul_add, hmul]
    ring
  have hfib : ∀ n z w, A n z = A n w → (f ∘ g) z = (f ∘ g) w := by
    intro n z w he
    have hh : g (z+((n+1:ℕ):ℂ)*T) = g (w+((n+1:ℕ):ℂ)*T) := by
      rw [hrepr n z,hrepr n w,he]
    exact invariant_fiber_transfer f g T z w hp (n+1) hh
  have hconv : CompactUniformLimit A D := by
    intro K hK ε hε
    by_cases hne : K.Nonempty
    · obtain ⟨v,hv,hmax⟩ := hK.exists_isMaxOn hne
        (continuous_norm.comp hg.continuous).continuousOn
      obtain ⟨N,hN⟩ := exists_nat_gt (‖g v‖ / ε)
      filter_upwards [eventually_ge_atTop N] with n hn
      intro z hz
      have hh : A n z - D z = g z / ((n+1:ℕ):ℂ) := by
        dsimp [A]
        ring
      rw [dist_eq_norm,hh,norm_div]
      have hnorm : ‖((n+1:ℕ):ℂ)‖ = (n:ℝ)+1 := by
        simpa only [Nat.cast_add, Nat.cast_one] using (Complex.norm_natCast (n+1))
      rw [hnorm]
      have hpos : 0 < (n:ℝ)+1 := by positivity
      apply (div_lt_iff₀ hpos).2
      have hvz : ‖g z‖ ≤ ‖g v‖ := hmax hz
      have hNn : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
      have hbound := (div_lt_iff₀ hε).mp hN
      nlinarith
    · exact Eventually.of_forall (fun n z hz => False.elim (hne ⟨z,hz⟩))
  intro z w he
  obtain ⟨n,hn⟩ := (exact_limit_fiber_transfer (f ∘ g) D A (hf.comp hg)
    (entire_comp_nonconstant f g hf hg hnf hng) hD hnD hA hfib hconv z w he).exists
  have hq : g z / ((n+1:ℕ):ℂ) = g w / ((n+1:ℕ):ℂ) := by
    change D z + g z / ((n+1:ℕ):ℂ) = D w + g w / ((n+1:ℕ):ℂ) at hn
    rw [he] at hn
    exact add_left_cancel hn
  have hm := congrArg (fun u : ℂ => u*((n+1:ℕ):ℂ)) hq
  simpa only [div_mul_cancel₀ _ (hcast n)] using hm

#print axioms constant_second_difference_orbit
#print axioms constant_second_difference_fiber_descent
end Renyi
