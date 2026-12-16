import Renyi.Basic

namespace Renyi
set_option autoImplicit false

/-! Arithmetic of local-degree spectra. Tail stability is an explicit hypothesis,
not an asserted analytic theorem. -/

theorem recurring_degree_witness (r s : ℕ → ℕ) (d N : ℕ)
    (S : Set ℕ) (hprod : ∀ n, r n * s n = d)
    (htail : ∀ n, N ≤ n → s n ∈ S) :
    ∃ m ∈ S, m ∣ d := by
  refine ⟨s N, htail N (le_refl N), r N, ?_⟩
  calc
    d = r N * s N := (hprod N).symm
    _ = s N * r N := Nat.mul_comm _ _

theorem eventual_constant_degree_transfer (r s : ℕ → ℕ) (d m N : ℕ)
    (hr : ∀ n, 0 < r n) (hm : 0 < m)
    (hprod : ∀ n, r n * s n = d)
    (htail : ∀ n, N ≤ n → s n = m)
    (hstable : ∀ q : ℕ, (∀ n, N ≤ n → q ∣ r n) → q ∣ r 0) :
    s 0 ∣ m := by
  have heq : ∀ n, N ≤ n → r n = r N := by
    intro n hn
    have h1 := hprod n
    have h2 := hprod N
    rw [htail n hn] at h1
    rw [htail N (le_refl N)] at h2
    apply Nat.eq_of_mul_eq_mul_left hm
    simpa only [Nat.mul_comm m] using h1.trans h2.symm
  have hd : r N ∣ r 0 := by
    apply hstable
    intro n hn
    rw [heq n hn]
  obtain ⟨k, hk⟩ := hd
  have h1 := hprod 0
  rw [hk] at h1
  have h2 := hprod N
  rw [htail N (le_refl N)] at h2
  have hc : r N * (k * s 0) = r N * m := by
    rw [← Nat.mul_assoc, h1, h2]
  have he : k * s 0 = m := Nat.eq_of_mul_eq_mul_left (hr N) hc
  refine ⟨k, ?_⟩
  calc
    m = k * s 0 := he.symm
    _ = s 0 * k := Nat.mul_comm _ _

#print axioms recurring_degree_witness
#print axioms eventual_constant_degree_transfer
end Renyi
