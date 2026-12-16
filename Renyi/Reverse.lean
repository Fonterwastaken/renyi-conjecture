import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-! Elementary consequences of the R38–R41 arguments.
Local analytic degrees and analytic continuation are not formalized here. -/

theorem bounded_degree_of_product (r s d : ℕ) (hr : 0 < r)
    (h : r * s = d) : s ≤ d := by
  calc
    s = 1 * s := by simp
    _ ≤ r * s := Nat.mul_le_mul_right s (by omega)
    _ = d := h

theorem eventual_degree_one_of_avoidance {α : Type*} (w : ℕ → α)
    (r s : ℕ → ℕ) (d : ℕ) (C : Set α)
    (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (hprod : ∀ n, r n * s n = d)
    (hcritical : ∀ n, 2 ≤ s n → s n ≤ d → w n ∈ C)
    (havoid : ∃ N, ∀ n, N ≤ n → w n ∉ C) :
    ∃ N, ∀ n, N ≤ n → s n = 1 := by
  obtain ⟨N, hN⟩ := havoid
  refine ⟨N, ?_⟩
  intro n hn
  have hp := hs n
  by_contra hne
  have ht : 2 ≤ s n := by omega
  exact hN n hn (hcritical n ht
    (bounded_degree_of_product (r n) (s n) d (hr n) (hprod n)))

theorem coprime_of_no_common_large_divisor (r s : ℕ) (hr : 0 < r)
    (h : ∀ q : ℕ, 1 < q → q ∣ r → q ∣ s → False) :
    Nat.Coprime r s := by
  change Nat.gcd r s = 1
  have hn : ¬ 1 < Nat.gcd r s := by
    intro ht
    exact h _ ht (Nat.gcd_dvd_left r s) (Nat.gcd_dvd_right r s)
  have hz : Nat.gcd r s ≠ 0 := by
    intro he
    have hd := Nat.gcd_dvd_left r s
    rw [he] at hd
    have hzero : r = 0 := by simpa using hd
    omega
  omega

theorem reflection_from_shift (g : ℂ → ℂ) (c T : ℂ) (n : ℕ)
    (h : ∀ z, g (z + (n : ℂ) * T) = g (c - z - (n : ℂ) * T)) :
    ∀ z, g z = g (c - z) := by
  intro z
  have hh := h (z - (n : ℂ) * T)
  have h1 : z - (n : ℂ) * T + (n : ℂ) * T = z := by ring
  have h2 : c - (z - (n : ℂ) * T) - (n : ℂ) * T = c - z := by ring
  rw [h1, h2] at hh
  exact hh

theorem centered_even_of_reflection (g : ℂ → ℂ) (c : ℂ)
    (h : ∀ z, g z = g (c - z)) :
    ∀ z, g (c / 2 + z) = g (c / 2 - z) := by
  intro z
  have hh := h (c / 2 + z)
  have he : c - (c / 2 + z) = c / 2 - z := by ring
  rw [he] at hh
  exact hh

#print axioms bounded_degree_of_product
#print axioms eventual_degree_one_of_avoidance
#print axioms coprime_of_no_common_large_divisor
#print axioms reflection_from_shift
#print axioms centered_even_of_reflection
end Renyi
