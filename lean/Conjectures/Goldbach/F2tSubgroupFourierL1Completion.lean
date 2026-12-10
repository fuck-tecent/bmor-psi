import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

private def sg (v : ZMod 2) : ℤ := if v = 0 then 1 else -1

private theorem sg_add : ∀ a b : ZMod 2, sg (a+b) = sg a * sg b := by decide

private theorem sg_sum {ι : Type} (s : Finset ι) (v : ι → ZMod 2) :
    sg (∑ i ∈ s, v i) = ∏ i ∈ s, sg (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih => simp [hi, sg_add, ih]

private theorem sg_sum_bit : ∀ v : ZMod 2, (∑ b : ZMod 2, sg (b*v)) =
    (if v=0 then (2:ℤ) else 0) := by decide

theorem Conjectures.Goldbach.F2tSubgroupFourierL1Completion : (∀ (n k : ℕ) (x : Fin n → ZMod 2), k ≤ n →
      (∑ w ∈ @Finset.filter (Fin n → ZMod 2)
          (fun w : Fin n → ZMod 2 => ∀ i : Fin n, i.val < k → w i = 0)
          (Classical.decPred _) Finset.univ,
        (if (∑ i : Fin n, w i * x i) = 0 then (1 : ℤ) else -1))
        = (if (∀ i : Fin n, k ≤ i.val → x i = 0) then (2 : ℤ) ^ (n - k) else 0) ∧
      (∀ (f : (Fin n → ZMod 2) → ℝ),
        (∑ y ∈ @Finset.filter (Fin n → ZMod 2)
            (fun y : Fin n → ZMod 2 => ∀ i : Fin n, k ≤ i.val → y i = 0)
            (Classical.decPred _) Finset.univ, f y)
          = (1 / (2 : ℝ) ^ (n - k)) *
              ∑ w ∈ @Finset.filter (Fin n → ZMod 2)
                  (fun w : Fin n → ZMod 2 => ∀ i : Fin n, i.val < k → w i = 0)
                  (Classical.decPred _) Finset.univ,
                ∑ y : Fin n → ZMod 2,
                  (if (∀ i : Fin n, k ≤ i.val → y i = 0) then f y else 0) *
                    (if (∑ i : Fin n, w i * y i) = 0 then (1 : ℝ) else -1))) := by
  classical
  intro n k x hk
  let W := @Finset.filter (Fin n → ZMod 2) (fun w => ∀ i : Fin n, i.val < k → w i = 0) (Classical.decPred _) Finset.univ
  let H := fun y : Fin n → ZMod 2 => ∀ i : Fin n, k ≤ i.val → y i = 0
  let T := fun i : Fin n => if i.val < k then ({0} : Finset (ZMod 2)) else Finset.univ
  have hW : W = Fintype.piFinset T := by
    ext w
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i.val < k <;> simp [T, hi, h i]
    · intro h i hi
      simpa [T, hi] using h i
  have hcount : (Finset.univ.filter (fun i : Fin n => ¬ i.val < k)).card = n-k := by
    have hh := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun i => i.val < k)
    rw [Fin.card_filter_val_lt, min_eq_right hk] at hh
    simp only [Finset.card_univ, Fintype.card_fin] at hh
    omega
  have cardW : W.card = 2^(n-k) := by
    rw [hW, Fintype.card_piFinset]
    have h : ∀ i, (T i).card = (if i.val < k then 1 else 2) := by
      intro i
      by_cases h : i.val < k <;> simp [T, h, ZMod.card]
    simp only [h, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcount]
  have zeroDot {w y : Fin n → ZMod 2} (hw : w ∈ W) (hy : H y) : ∑ i, w i*y i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i.val < k
    · have hall : ∀ j : Fin n, j.val < k → w j = 0 := by
        simpa only [W, Finset.mem_filter, Finset.mem_univ, true_and] using hw
      simp [hall i h]
    · simp [hy i (by omega)]
  constructor
  · change (∑ w ∈ W, sg (∑ i, w i*x i)) = (if H x then (2 : ℤ)^(n-k) else 0)
    by_cases hx : H x
    · simp only [if_pos hx]
      calc
        _ = ∑ _ ∈ W, (1:ℤ) := Finset.sum_congr rfl (fun w hw => by simp [zeroDot hw hx, sg])
        _ = _ := by simp [cardW]
    · rw [if_neg hx, hW]
      simp_rw [sg_sum]
      rw [← Finset.prod_univ_sum T (fun i b => sg (b*x i))]
      change ¬∀ i : Fin n, k ≤ i.val → x i = 0 at hx
      push Not at hx
      obtain ⟨i, hi, hx⟩ := hx
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [T, Nat.not_lt.mpr hi, sg_sum_bit, hx]
  · intro f
    change (∑ y ∈ @Finset.filter (Fin n → ZMod 2) H (Classical.decPred _) Finset.univ, f y) = 1/(2:ℝ)^(n-k) *
      ∑ w ∈ W, ∑ y : Fin n → ZMod 2, (if H y then f y else 0) *
        (if (∑ i, w i*y i) = 0 then (1:ℝ) else -1)
    let S := ∑ y ∈ @Finset.filter (Fin n → ZMod 2) H (Classical.decPred _) Finset.univ, f y
    have oneRow (w) (hw : w ∈ W) : (∑ y : Fin n → ZMod 2, (if H y then f y else 0) *
        (if (∑ i, w i*y i) = 0 then (1:ℝ) else -1)) = S := by
      unfold S
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : H y
      · have hz := zeroDot hw hy
        dsimp only [H] at hy ⊢
        simp only [if_pos hy, if_pos hz, mul_one]
      · dsimp only [H] at hy ⊢
        simp only [if_neg hy, zero_mul]
    rw [Finset.sum_congr rfl oneRow, Finset.sum_const, nsmul_eq_mul, cardW]
    push_cast
    change S = 1/(2:ℝ)^(n-k)*((2:ℝ)^(n-k)*S)
    field_simp
