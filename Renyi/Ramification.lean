import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-! Arithmetic and algebraic consequences of the ramification reduction.
The analytic assertions of R33–R36 are not formalized here. -/

theorem eventual_degree_dvd_total (r s : ℕ → ℕ) (d m N : ℕ)
    (hprod : ∀ n, r n * s n = d)
    (htail : ∀ n, N ≤ n → m ∣ s n) : m ∣ d := by
  obtain ⟨k, hk⟩ := htail N (Nat.le_refl N)
  refine ⟨r N * k, ?_⟩
  calc
    d = r N * s N := (hprod N).symm
    _ = m * (r N * k) := by rw [hk]; ac_rfl

theorem prime_degree_transfer (p e r : ℕ) (hp : Nat.Prime p)
    (hne : ¬ p ∣ e) (hm : p ∣ e * r) : p ∣ r := by
  exact (hp.dvd_mul.mp hm).resolve_left hne

theorem scalar_step_nat (u : ℂ → ℂ) (T l : ℂ)
    (h : ∀ z, u (z + T) = l * u z) (z : ℂ) (n : ℕ) :
    u (z + (n : ℂ) * T) = l^n * u z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, h, ih, pow_succ]
    ring

theorem period_of_scalar_root (u : ℂ → ℂ) (T l : ℂ) (m : ℕ)
    (h : ∀ z, u (z + T) = l * u z) (hm : l^m = 1) :
    HasPeriod u ((m : ℂ) * T) := by
  intro z
  rw [scalar_step_nat u T l h z m, hm, one_mul]

#print axioms eventual_degree_dvd_total
#print axioms prime_degree_transfer
#print axioms scalar_step_nat
#print axioms period_of_scalar_root
end Renyi
