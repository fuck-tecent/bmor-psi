import Mathlib

namespace AnchorSieve

/-- A number in `[2, B]` that no prime `d ≤ √B` strikes out as `d * m` with `d ≤ m ≤ B / d`
is prime: its least prime factor `d` satisfies `d² ≤ m ≤ B` and `d ≤ m / d ≤ B / d`. -/
theorem prime_of_not_struck (B m : ℕ) (hm2 : 2 ≤ m) (hmB : m ≤ B)
    (hm : m ∉ ((Finset.Icc 2 (Nat.sqrt B)).filter Nat.Prime).biUnion
      (fun d => (Finset.Icc d (B / d)).image (fun m => d * m))) : m.Prime := by
  by_contra hnp
  apply hm
  have hm1 : m ≠ 1 := by omega
  have hdp : m.minFac.Prime := Nat.minFac_prime hm1
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hd2 : 2 ≤ m.minFac := hdp.two_le
  have hsq' : m.minFac * m.minFac ≤ m := by rw [← sq]; exact hsq
  have hdd : m.minFac * m.minFac ≤ B := le_trans hsq' hmB
  rw [Finset.mem_biUnion]
  refine ⟨m.minFac, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hd2, Nat.le_sqrt.mpr hdd⟩, hdp⟩
  · rw [Finset.mem_image]
    refine ⟨m / m.minFac, ?_, Nat.mul_div_cancel' hdvd⟩
    rw [Finset.mem_Icc]
    constructor
    · rw [Nat.le_div_iff_mul_le (by omega)]
      exact hsq'
    · exact Nat.div_le_div_right hmB

end AnchorSieve

theorem Conjectures.Goldbach.FiniteStandardAnchorSieveCertificate : (∀ A k : ℕ, Even A → 4 ≤ A → 0 < k → A + 2 * (k - 1) ≤ 4 * 10^18 →
  ∀ S : Finset ℕ, (∀ s ∈ S, s ≤ A ∧ Nat.Prime (A - s)) →
    let B := S.sup id + 2 * (k - 1)
    let struck := ((Finset.Icc 2 (Nat.sqrt B)).filter Nat.Prime).biUnion
      (fun d => (Finset.Icc d (B / d)).image (fun m => d * m))
    (∀ j : ℕ, j < k → ∃ s ∈ S, 2 ≤ s + 2*j ∧ s + 2*j ∉ struck) →
    ∀ n : ℕ, A ≤ n → n ≤ A + 2 * (k - 1) → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := by
  intro A k hA hA4 hk hAk S hS B struck hcov n hAn hnA hn
  obtain ⟨j, rfl⟩ : ∃ j, n = A + 2 * j := ⟨(n - A) / 2, by
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hn
    omega⟩
  have hj : j < k := by omega
  obtain ⟨s, hsS, hs2, hsnot⟩ := hcov j hj
  have hsup : s ≤ S.sup id := Finset.le_sup (f := id) hsS
  have hsB : s + 2 * j ≤ B := by
    show s + 2 * j ≤ S.sup id + 2 * (k - 1)
    omega
  have hsA := (hS s hsS).1
  refine ⟨A - s, s + 2 * j, (hS s hsS).2,
    AnchorSieve.prime_of_not_struck B (s + 2 * j) hs2 hsB hsnot, ?_⟩
  omega
