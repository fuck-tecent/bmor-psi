import Mathlib

namespace LC3
open Finset

namespace SumErrAux

lemma indic (A S : Finset ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ A, if n ∈ S then c else 0) ≤ (S.card:ℝ)*c := by
  have hs : A.filter (fun n => n ∈ S) ⊆ S := fun _ h => (mem_filter.mp h).2
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hc

end SumErrAux

theorem sum_err (N : ℕ) (Y : ℝ) (U W : Finset ℕ) (b : ℕ → ℝ)
    (L F : ℝ) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hb : ∀ n ∈ (Finset.Icc 2 (N^43)).filter (fun n => Y < (n.minFac:ℝ)),
      (((N:ℝ)/4 ≤ n ∧ n ≤ 2*N) → b n ≤ 3 ∧ (n ∉ U → n ∉ W → b n ≤ L)) ∧
      ((¬ ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)) → b n ≤ F)) :
    (∑ n ∈ (Finset.Icc 2 (N^43)).filter (fun n => Y < (n.minFac:ℝ)), b n) ≤
      3 * ((U.card:ℝ)+W.card) + (2*(N:ℝ))*L + (N:ℝ)^43*F := by
  let A := (Finset.Icc 2 (N^43)).filter (fun n => Y < (n.minFac:ℝ))
  let I := Icc 1 (2*N)
  have hsize : A.card ≤ N^43 := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Icc]
    omega
  have h₁ : (∑ n ∈ A, if n ∈ U ∪ W then (3:ℝ) else 0) ≤ 3 * ((U.card:ℝ)+W.card) := by
    apply (SumErrAux.indic _ _ _ (by norm_num)).trans
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le U W) (by norm_num)
  have h₂ : (∑ n ∈ A, if n ∈ I then L else 0) ≤ (2*(N:ℝ))*L := by
    have hc : I.card = 2*N := by simp [I, Nat.card_Icc]
    simpa only [hc, Nat.cast_mul, Nat.cast_ofNat] using SumErrAux.indic A I L hL
  have h₃ : (∑ _n ∈ A, F) ≤ (N:ℝ)^43*F := by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) hF
  apply le_trans _ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun n hn => ?_)
  have hnon : 0 ≤ (if n ∈ I then L else 0) := by split <;> first | exact hL | exact le_rfl
  have hnon' : 0 ≤ (if n ∈ U ∪ W then (3:ℝ) else 0) := by split <;> norm_num
  by_cases hd : ((N:ℝ)/4 ≤ n ∧ n ≤ 2*N)
  · apply le_add_of_le_of_nonneg _ hF
    obtain ⟨h3,hgood⟩ := (hb n hn).1 hd
    by_cases hbad : n ∈ U ∪ W
    · rw [ite_eq_left hbad]
      exact le_add_of_le_of_nonneg h3 hnon
    · have hin : n ∈ I := mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2)
        (mem_Icc.mp (mem_filter.mp hn).1).1, hd.2⟩
      rw [ite_eq_right hbad,ite_eq_left hin,zero_add]
      exact hgood (fun h => hbad (mem_union.mpr (.inl h)))
        (fun h => hbad (mem_union.mpr (.inr h)))
  · exact le_add_of_nonneg_of_le (add_nonneg hnon' hnon) ((hb n hn).2 hd)

end LC3
