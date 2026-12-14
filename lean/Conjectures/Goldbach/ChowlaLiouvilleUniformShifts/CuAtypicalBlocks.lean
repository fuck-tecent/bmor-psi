import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuAtypicalVariance

/-!
Any integer with fewer than K hits misses an entire block of J consecutive
pools among the first K*J pools. Count the union of these exceptional sets.
-/
noncomputable section
namespace CU.Atypical
open Finset
open scoped Classical

private def block (J b : ℕ) : Finset ℕ := Ico (b*J) ((b+1)*J)

private lemma block_lt {J b j K B : ℕ} (hb : b ∈ range K)
    (hB : K*J ≤ B) (hj : j ∈ block J b) : j < B :=
  ((mem_Ico.mp hj).2.trans_le (Nat.mul_le_mul_right J (mem_range.mp hb))).trans_le hB

private lemma miss_block {J K B : ℕ} (hJ : 0 < J) (hB : K*J ≤ B)
    {hit : ℕ → Prop} [DecidablePred hit] (h : ¬ K ≤ ((range B).filter hit).card) :
    ∃ b ∈ range K, ∀ j ∈ block J b, ¬ hit j := by
  by_contra! hn
  apply h
  rw [← card_range K]
  apply card_le_card_of_surjOn (fun j => j / J)
  intro b hb
  obtain ⟨j, hj, hh⟩ := hn b hb
  refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (block_lt hb hB hj), hh⟩, ?_⟩
  have hlo : b ≤ j / J := (Nat.le_div_iff_mul_le hJ).mpr (mem_Ico.mp hj).1
  have hhi : j / J < b+1 := (Nat.div_lt_iff_lt_mul hJ).mpr (mem_Ico.mp hj).2
  exact Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo

theorem by_blocks {H J K B : ℕ} (hJ : 0 < J) (hB : K*J ≤ B)
    (P : ℕ → Finset ℕ) (hit : ℕ → ℕ → Prop)
    (hh : ∀ j n, hit j n ↔ ∃ p ∈ P j, p ∣ n)
    (hp : ∀ j < B, ∀ p ∈ P j, p.Prime ∧ p ≤ H)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hm : ∀ j, (1:ℝ)/8 ≤ ∑ p ∈ P j, (1:ℝ) / p) :
    (J:ℝ) * (((Ioo 0 H).filter (fun n => ¬ K ≤ ((range B).filter
      (fun j => hit j n)).card)).card:ℝ) ≤ K * (24 * (H:ℝ)) := by
  let U (b : ℕ) := (block J b).biUnion P
  let E (b : ℕ) := (Ioo 0 H).filter (fun n => ∀ p ∈ U b, ¬ p ∣ n)
  have bound (b : ℕ) (hb : b ∈ range K) : (J:ℝ) * (E b).card ≤ 24 * H := by
    refine miss_bound (P := U b) hJ ?_ ?_
    · intro p h
      obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp h
      exact hp j (block_lt hb hB hj) p hpj
    · have hcard : (block J b).card = J := by simp [block, Nat.card_Ico, add_mul]
      have hd' : (↑(block J b) : Set ℕ).PairwiseDisjoint P :=
        fun i _ j _ h => hd i j h
      unfold U
      rw [sum_biUnion hd']
      refine le_trans ?_ (sum_le_sum (s := block J b) fun j _ => hm j)
      rw [sum_const, nsmul_eq_mul, hcard, mul_one_div]
  have sub : (Ioo 0 H).filter (fun n => ¬ K ≤ ((range B).filter
      (fun j => hit j n)).card) ⊆ (range K).biUnion E := by
    intro n hn
    obtain ⟨hN, h⟩ := mem_filter.mp hn
    obtain ⟨b, hb, he⟩ := miss_block hJ hB h
    refine mem_biUnion.mpr ⟨b, hb, mem_filter.mpr ⟨hN, ?_⟩⟩
    intro p hpn hdiv
    obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpn
    exact he j hj ((hh j n).mpr ⟨p, hpj, hdiv⟩)
  have hcount := (card_le_card sub).trans card_biUnion_le
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcount) (Nat.cast_nonneg (α := ℝ) J)).trans ?_
  rw [Nat.cast_sum, mul_sum]
  exact (sum_le_sum bound).trans_eq (by rw [sum_const, nsmul_eq_mul, card_range])

end CU.Atypical
end
