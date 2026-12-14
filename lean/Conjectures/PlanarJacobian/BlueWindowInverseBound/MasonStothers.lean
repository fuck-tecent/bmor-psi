import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace BlueWindowClass

open Polynomial

section MasonStothers

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

private theorem rootMultiplicity_neg_eq (p : k[X]) (x : k) :
    (-p).rootMultiplicity x = p.rootMultiplicity x := by
  have h : -p = C (-1 : k) * p := by simp
  rw [h, rootMultiplicity_C_mul (by norm_num : (-1 : k) ≠ 0)]

private theorem rootMultiplicity_le_derivative_succ (p : k[X]) (hp : p ≠ 0) (x : k) :
    p.rootMultiplicity x - 1 ≤ p.derivative.rootMultiplicity x := by
  by_cases h0 : p.rootMultiplicity x ≤ 1
  · omega
  obtain ⟨q, hq, _⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp x
  have hder : p.derivative =
      (X - C x) ^ (p.rootMultiplicity x - 1) *
        (C (p.rootMultiplicity x : k) * q + (X - C x) * q.derivative) := by
    have hm : p.rootMultiplicity x = (p.rootMultiplicity x - 1) + 1 := by omega
    conv_lhs => rw [hq, hm]
    rw [derivative_mul, derivative_pow_succ, derivative_X_sub_C, mul_one, pow_succ]
    have hm' : ((p.rootMultiplicity x - 1 : ℕ) : k) + 1 = (p.rootMultiplicity x : k) := by
      exact_mod_cast hm.symm
    rw [← hm', map_add, map_one]
    ring
  have hdz : p.derivative ≠ 0 := by
    intro hzero
    have hdeg0 : p.natDegree = 0 := Polynomial.derivative_eq_zero.mp hzero
    have hle : p.rootMultiplicity x ≤ p.natDegree := by
      have hdvd := pow_rootMultiplicity_dvd p x
      have hdeg := natDegree_le_of_dvd hdvd hp
      rw [natDegree_pow, natDegree_X_sub_C, mul_one] at hdeg
      exact hdeg
    omega
  exact (le_rootMultiplicity_iff hdz).mpr ⟨_, hder⟩

private theorem rootMultiplicity_sub_one_le_wronskian {p q W : k[X]}
    (hp : p ≠ 0) (hW : W ≠ 0) (hWeq : W = p.derivative * q - p * q.derivative) (x : k) :
    p.rootMultiplicity x - 1 ≤ W.rootMultiplicity x := by
  rw [le_rootMultiplicity_iff hW, hWeq]
  have hd1 : (X - C x) ^ (p.rootMultiplicity x - 1) ∣ p :=
    (pow_dvd_pow _ (Nat.sub_le _ 1)).trans (pow_rootMultiplicity_dvd p x)
  have hd2 : (X - C x) ^ (p.rootMultiplicity x - 1) ∣ p.derivative := by
    by_cases hdz : p.derivative = 0
    · simp [hdz]
    · exact (le_rootMultiplicity_iff hdz).mp (rootMultiplicity_le_derivative_succ p hp x)
  exact dvd_sub (dvd_mul_of_dvd_left hd2 q) (dvd_mul_of_dvd_left hd1 q.derivative)

private theorem natDegree_wronskian_le {p q : k[X]}
    (hpos : 0 < p.natDegree + q.natDegree) :
    (p.derivative * q - p * q.derivative).natDegree ≤ p.natDegree + q.natDegree - 1 := by
  have h1 : (p.derivative * q).natDegree ≤ p.natDegree + q.natDegree - 1 := by
    by_cases hdp : p.derivative = 0
    · simp [hdp]
    · have hp1 : 0 < p.natDegree := by
        by_contra! h
        have hc := eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
        apply hdp; rw [hc, derivative_C]
      have hle := natDegree_mul_le (p := p.derivative) (q := q)
      have hd := natDegree_derivative_lt hp1.ne'
      omega
  have h2 : (p * q.derivative).natDegree ≤ p.natDegree + q.natDegree - 1 := by
    by_cases hdq : q.derivative = 0
    · simp [hdq]
    · have hq1 : 0 < q.natDegree := by
        by_contra! h
        have hc := eq_C_of_natDegree_eq_zero (by omega : q.natDegree = 0)
        apply hdq; rw [hc, derivative_C]
      have hle := natDegree_mul_le (p := p) (q := q.derivative)
      have hd := natDegree_derivative_lt hq1.ne'
      omega
  exact (natDegree_sub_le _ _).trans (max_le h1 h2)

private theorem wronskian_ne_zero_of_coprime {A B : k[X]}
    (hcop : IsCoprime A B) (hnc : 0 < A.natDegree ∨ 0 < B.natDegree) :
    A.derivative * B - A * B.derivative ≠ 0 := by
  intro hz
  have heq : A.derivative * B = A * B.derivative := sub_eq_zero.mp hz
  have hAd : A ∣ A.derivative := hcop.dvd_of_dvd_mul_right ⟨B.derivative, heq⟩
  have hBd : B ∣ B.derivative :=
    hcop.symm.dvd_of_dvd_mul_right ⟨A.derivative, by rw [mul_comm, ← heq, mul_comm]⟩
  rcases hnc with h | h
  · have hda : A.derivative ≠ 0 := by
      intro h0
      have := natDegree_eq_zero_of_derivative_eq_zero h0
      omega
    exact (natDegree_derivative_lt h.ne').not_ge (natDegree_le_of_dvd hAd hda)
  · have hdb : B.derivative ≠ 0 := by
      intro h0
      have := natDegree_eq_zero_of_derivative_eq_zero h0
      omega
    exact (natDegree_derivative_lt h.ne').not_ge (natDegree_le_of_dvd hBd hdb)

private theorem rootMultiplicity_disjoint_add {A B C : k[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0) (hsum : A + B = C) (hcop : IsCoprime A B) (x : k) :
    (A.rootMultiplicity x = 0 ∨ B.rootMultiplicity x = 0) ∧
    (A.rootMultiplicity x = 0 ∨ C.rootMultiplicity x = 0) ∧
    (B.rootMultiplicity x = 0 ∨ C.rootMultiplicity x = 0) := by
  have not_both : ∀ {P Q : k[X]}, P ≠ 0 → Q ≠ 0 → IsCoprime P Q →
      P.rootMultiplicity x = 0 ∨ Q.rootMultiplicity x = 0 := by
    intro P Q hP hQ hPQ
    by_contra! h
    have rP : P.IsRoot x := (rootMultiplicity_pos hP).mp (Nat.pos_of_ne_zero h.1)
    have rQ : Q.IsRoot x := (rootMultiplicity_pos hQ).mp (Nat.pos_of_ne_zero h.2)
    obtain ⟨u, v, huv⟩ := hPQ
    have ev := congrArg (Polynomial.eval x) huv
    simp [IsRoot.def.mp rP, IsRoot.def.mp rQ] at ev
  have hAC : IsCoprime A C := by
    rw [← hsum]
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨u - v, v, by linear_combination huv⟩
  have hBC : IsCoprime B C := by
    rw [← hsum]
    obtain ⟨u, v, huv⟩ := hcop
    exact ⟨v - u, u, by linear_combination huv⟩
  exact ⟨not_both hA hB hcop, not_both hA hC hAC, not_both hB hC hBC⟩

theorem mason_stothers [DecidableEq k] {A B C : k[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hC : C ≠ 0)
    (hsum : A + B = C) (hcop : IsCoprime A B)
    (hnc : 0 < A.natDegree ∨ 0 < B.natDegree) :
    max A.natDegree (max B.natDegree C.natDegree) < (A * B * C).roots.toFinset.card := by
  let W := A.derivative * B - A * B.derivative
  have hW : W ≠ 0 := wronskian_ne_zero_of_coprime hcop hnc
  have hW_AC : W = A.derivative * C - A * C.derivative := by
    dsimp only [W]; rw [← hsum, derivative_add]; ring
  have hW_CB : W = C.derivative * B - C * B.derivative := by
    dsimp only [W]; rw [← hsum, derivative_add]; ring
  have hW_BC : -W = B.derivative * C - B * C.derivative := by
    dsimp only [W]; rw [← hsum, derivative_add]; ring
  let S := (A * B * C).roots.toFinset
  have hABC : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have hpoint : ∀ x ∈ S, (A * B * C).rootMultiplicity x - 1 ≤ W.rootMultiplicity x := by
    intro x _
    rw [rootMultiplicity_mul hABC, rootMultiplicity_mul (mul_ne_zero hA hB)]
    have ⟨hAB, hAC, hBC⟩ := rootMultiplicity_disjoint_add hA hB hC hsum hcop x
    have wA := rootMultiplicity_sub_one_le_wronskian hA hW rfl x
    have wB := rootMultiplicity_sub_one_le_wronskian hB (neg_ne_zero.mpr hW) hW_BC x
    rw [rootMultiplicity_neg_eq] at wB
    have wC := rootMultiplicity_sub_one_le_wronskian hC hW hW_CB x
    rcases hAB with h1 | h1 <;> rcases hAC with h2 | h2 <;> rcases hBC with h3 | h3 <;> omega
  have hsum_le : ∑ x ∈ S, ((A * B * C).rootMultiplicity x - 1) ≤ ∑ x ∈ S, W.rootMultiplicity x :=
    Finset.sum_le_sum hpoint
  have hW_sum : ∑ x ∈ S, W.rootMultiplicity x ≤ W.natDegree := by
    have hcard : W.roots.card = W.natDegree := (IsAlgClosed.splits W).natDegree_eq_card_roots.symm
    rw [← hcard]
    have hle : ∑ x ∈ S, W.roots.count x ≤ ∑ x ∈ W.roots.toFinset, W.roots.count x := by
      have h1 : ∑ x ∈ S, W.roots.count x = ∑ x ∈ S ∩ W.roots.toFinset, W.roots.count x := by
        symm
        apply Finset.sum_subset Finset.inter_subset_left
        intro x hxS hnot
        have : x ∉ W.roots := fun hx => hnot (Finset.mem_inter.mpr ⟨hxS, Multiset.mem_toFinset.mpr hx⟩)
        exact Multiset.count_eq_zero.mpr this
      rw [h1]
      exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
    have htot : ∑ x ∈ W.roots.toFinset, W.roots.count x = W.roots.card := by
      simpa using (Multiset.toFinset_sum_count_eq W.roots)
    simpa only [count_roots] using hle.trans htot.le
  have hABC_sum : ∑ x ∈ S, (A * B * C).rootMultiplicity x = A.natDegree + B.natDegree + C.natDegree := by
    have hcard : (A * B * C).roots.card = (A * B * C).natDegree :=
      (IsAlgClosed.splits (A * B * C)).natDegree_eq_card_roots.symm
    have htot : ∑ x ∈ S, (A * B * C).roots.count x = (A * B * C).roots.card := by
      simpa [S] using (Multiset.toFinset_sum_count_eq (A * B * C).roots)
    rw [natDegree_mul (mul_ne_zero hA hB) hC, natDegree_mul hA hB] at hcard
    simpa only [count_roots] using htot.trans hcard
  have hpos_mem : ∀ x ∈ S, 1 ≤ (A * B * C).rootMultiplicity x := by
    intro x hx
    have hmem : x ∈ (A * B * C).roots := Multiset.mem_toFinset.mp hx
    exact (rootMultiplicity_pos hABC).mpr ((mem_roots hABC).mp hmem)
  have hsub_sum :
      ∑ x ∈ S, ((A * B * C).rootMultiplicity x - 1) + S.card =
        ∑ x ∈ S, (A * B * C).rootMultiplicity x := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have := hpos_mem x hx
    omega
  have hlower : A.natDegree + B.natDegree + C.natDegree ≤ W.natDegree + S.card := by omega
  have hposAB : 0 < A.natDegree + B.natDegree := by omega
  have hWAB : W.natDegree ≤ A.natDegree + B.natDegree - 1 := natDegree_wronskian_le hposAB
  have hC_lt : C.natDegree < S.card := by omega
  have hA_lt : A.natDegree < S.card := by
    by_cases hBCpos : 0 < B.natDegree + C.natDegree
    · have hWBC : W.natDegree ≤ B.natDegree + C.natDegree - 1 := by
        have := natDegree_wronskian_le hBCpos
        rw [← hW_BC, natDegree_neg] at this
        exact this
      omega
    · have hA_le : A.natDegree ≤ max B.natDegree C.natDegree := by
        have : A = C - B := by linear_combination hsum
        rw [this]
        exact (natDegree_sub_le C B).trans (by rw [max_comm])
      omega
  have hB_lt : B.natDegree < S.card := by
    by_cases hACpos : 0 < A.natDegree + C.natDegree
    · have hWAC : W.natDegree ≤ A.natDegree + C.natDegree - 1 := by
        have := natDegree_wronskian_le hACpos
        rw [← hW_AC] at this
        exact this
      omega
    · have hB_le : B.natDegree ≤ max A.natDegree C.natDegree := by
        have : B = C - A := by linear_combination hsum
        rw [this]
        exact (natDegree_sub_le C A).trans (by rw [max_comm])
      omega
  exact max_lt hA_lt (max_lt hB_lt hC_lt)

theorem rad_card_le_natDegree [DecidableEq k] (f : k[X]) :
    f.roots.toFinset.card ≤ f.natDegree := by
  have h1 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le f.roots
  exact h1.trans (card_roots' f)

theorem rad_card_mul_le [DecidableEq k] (f g : k[X]) (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).roots.toFinset.card ≤ f.roots.toFinset.card + g.roots.toFinset.card := by
  rw [roots_mul (mul_ne_zero hf hg), Multiset.toFinset_add]
  exact Finset.card_union_le _ _

theorem rad_card_pow_le [DecidableEq k] (f : k[X]) (n : ℕ) :
    (f ^ n).roots.toFinset.card ≤ f.roots.toFinset.card := by
  rw [roots_pow]
  exact Finset.card_le_card (fun x hx => by
    have h1 := Multiset.mem_toFinset.mp hx
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_mem_nsmul h1))

theorem rad_card_C_mul [DecidableEq k] (c : k) (hc : c ≠ 0) (f : k[X]) :
    (C c * f).roots.toFinset.card = f.roots.toFinset.card := by
  rw [roots_C_mul f hc]

end MasonStothers

end BlueWindowClass
