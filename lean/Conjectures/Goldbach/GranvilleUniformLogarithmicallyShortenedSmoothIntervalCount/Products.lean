import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Fibre

open Finset Filter
noncomputable section

namespace Slim

def hits (N c α : ℝ) : Finset ℕ :=
  (Finset.Icc (⌊N^2⌋₊ + 1) ⌊N^2 + c * N⌋₊).filter
    (fun n : ℕ => n ∈ Nat.smoothNumbers (⌊(N^2) ^ α⌋₊ + 1))

private theorem maps_hits {N c α : ℝ} {H : ℕ} {P : Finset (ℕ × ℕ)}
    (hp : Matching N c α H P) (z : ℕ × ℕ) (hz : z ∈ P) :
    z.1 * z.2 ∈ hits N c α := by
  obtain ⟨_, _, _, hu, hv, hl, hr⟩ := hp.mem z hz
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, Nat.mul_mem_smoothNumbers hu hv⟩
  · apply Nat.succ_le_of_lt
    apply (Nat.floor_lt (sq_nonneg _)).mpr
    rw [Nat.cast_mul]
    exact hl
  · apply Nat.le_floor
    rw [Nat.cast_mul]
    exact hr

theorem product_count (N c α K D : ℝ) (H : ℕ) (P Q : Finset (ℕ × ℕ))
    (hN : 3 ≤ N) (hc : 0 < c) (hH : 5 ≤ H) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hp : Matching N c α H P) (hq : Q ⊆ P)
    (hgood : ∀ z ∈ Q, Good K D z.1 ∧ Good K D z.2) :
    (Q.card : ℝ) ≤ ((hits N c α).card : ℝ) * (2 * K^2 * D) := by
  classical
  let M := c * N / (3 * (H:ℝ))
  have hHp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hNp : 0 < N := by linarith
  have hM : 0 < M := by unfold M; positivity
  have hR : 3*M/2 = c * N / (2 * (H:ℝ)) := by unfold M; field_simp
  let g : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hg : ∀ z ∈ Q, g z ∈ hits N c α := fun z hz => maps_hits hp z (hq hz)
  have hcard : ∀ n ∈ hits N c α, ((Q.filter fun z => g z = n).card : ℝ) ≤ 2 * K^2 * D := by
    intro n hn
    have hn0 : n ≠ 0 := (Nat.mem_smoothNumbers.mp (mem_filter.mp hn).2).1
    by_cases hex : (Q.filter fun z => g z = n).Nonempty
    · obtain ⟨v, hv⟩ := hex
      obtain ⟨hvQ, hvn⟩ := mem_filter.mp hv
      obtain ⟨hv1, hv2⟩ := hgood v hvQ
      have hf := fibre M K D hM hK hD v.1 v.2 hv1 hv2
      change v.1 * v.2 = n at hvn
      rw [hvn] at hf
      apply le_trans _ hf
      norm_cast
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro z hz
        obtain ⟨hzQ, hzn⟩ := mem_filter.mp hz
        obtain ⟨hl, hu, _⟩ := hp.mem z (hq hzQ)
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨z.2, hzn.symm⟩, hn0⟩,
          hl, hR.symm ▸ hu⟩
      · exact hp.fst.mono (fun _ h => hq (mem_filter.mp h).1)
    · rw [not_nonempty_iff_eq_empty.mp hex, card_empty, Nat.cast_zero]
      positivity
  simpa only [sum_const, nsmul_eq_mul, mul_one] using
    (sum_fiberwise_of_maps_to hg (fun _ => (1:ℝ))).symm.le.trans
      (sum_le_sum (fun n hn => show (∑ _z ∈ Q.filter (fun z => g z = n), (1:ℝ)) ≤
          2 * K^2 * D by simpa using hcard n hn))

end Slim
