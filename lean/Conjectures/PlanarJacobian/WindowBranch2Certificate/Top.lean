import Conjectures.PlanarJacobian.WindowBranch2Certificate.Frontend
import Conjectures.PlanarJacobian.WindowBranch2Certificate.TopAlgebra
import Conjectures.PlanarJacobian.WindowBranch2Certificate.ModelDataA

noncomputable section

open W2BranchRows
private def w2TopF {K : Type*} [Field K] (p : ℕ → ℕ → K) (i : ℕ) : K :=
  if i ≤ 7 then p 2 (8-i) else 0
private def w2TopG {K : Type*} [Field K] (q : ℕ → ℕ → K) (j : ℕ) : K :=
  if j ≤ 10 then q 3 (12-j) else 0
theorem w2_top_from_rows {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (rows0 : rows p q) : W2QTopRows (w2TopF p) (w2TopG q) := by
  classical
  constructor
  · have cert : quick 4 18 = {((2,8),(3,11)),((2,7),(3,12))} := by decide
    have h := rows0 4 18
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 17 = {((2,8),(3,10)),((2,7),(3,11)),((2,6),(3,12))} := by decide
    have h := rows0 4 17
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 16 = {((2,8),(3,9)),((2,7),(3,10)),((2,6),(3,11)),((2,5),(3,12))} := by decide
    have h := rows0 4 16
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 15 = {((2,8),(3,8)),((2,7),(3,9)),((2,6),(3,10)),((2,5),(3,11)),((2,4),(3,12))} := by decide
    have h := rows0 4 15
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 14 = {((2,8),(3,7)),((2,7),(3,8)),((2,5),(3,10)),((2,4),(3,11)),((2,3),(3,12))} := by decide
    have h := rows0 4 14
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 13 = {((2,8),(3,6)),((2,7),(3,7)),((2,6),(3,8)),((2,5),(3,9)),((2,4),(3,10)),((2,3),(3,11)),((2,2),(3,12))} := by decide
    have h := rows0 4 13
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 12 = {((2,8),(3,5)),((2,7),(3,6)),((2,6),(3,7)),((2,5),(3,8)),((2,4),(3,9)),((2,3),(3,10)),((2,2),(3,11)),((2,1),(3,12))} := by decide
    have h := rows0 4 12
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 11 = {((2,8),(3,4)),((2,7),(3,5)),((2,6),(3,6)),((2,5),(3,7)),((2,4),(3,8)),((2,3),(3,9)),((2,2),(3,10)),((2,1),(3,11))} := by decide
    have h := rows0 4 11
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 10 = {((2,8),(3,3)),((2,7),(3,4)),((2,6),(3,5)),((2,5),(3,6)),((2,4),(3,7)),((2,3),(3,8)),((2,2),(3,9)),((2,1),(3,10))} := by decide
    have h := rows0 4 10
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 9 = {((2,8),(3,2)),((2,7),(3,3)),((2,6),(3,4)),((2,5),(3,5)),((2,3),(3,7)),((2,2),(3,8)),((2,1),(3,9))} := by decide
    have h := rows0 4 9
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 8 = {((2,7),(3,2)),((2,6),(3,3)),((2,5),(3,4)),((2,4),(3,5)),((2,3),(3,6)),((2,2),(3,7)),((2,1),(3,8))} := by decide
    have h := rows0 4 8
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 7 = {((2,6),(3,2)),((2,5),(3,3)),((2,4),(3,4)),((2,3),(3,5)),((2,2),(3,6)),((2,1),(3,7))} := by decide
    have h := rows0 4 7
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 6 = {((2,5),(3,2)),((2,4),(3,3)),((2,3),(3,4)),((2,2),(3,5)),((2,1),(3,6))} := by decide
    have h := rows0 4 6
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 5 = {((2,4),(3,2)),((2,3),(3,3)),((2,2),(3,4)),((2,1),(3,5))} := by decide
    have h := rows0 4 5
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 4 = {((2,3),(3,2)),((2,1),(3,4))} := by decide
    have h := rows0 4 4
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h
  · have cert : quick 4 3 = {((2,2),(3,2)),((2,1),(3,3))} := by decide
    have h := rows0 4 3
    rw [row_eq_sparse,terms_eq_quick,cert] at h
    norm_num [val,w2TopF,w2TopG,Finset.sum_insert] at h ⊢
    linear_combination h

theorem w2NormalizedTopToPublished {K : Type*} [Field K] [CharZero K]
    (p q : ℕ → ℕ → K) (h : W2BranchRows.rows p q)
    (h1 : p 2 1 = 1) (h8 : p 2 8 = 1) (hd : q 3 12 ≠ 0) :
    w2qPublished0 ((p 2 7)^7) = 0 ∧ p 2 6 = (p 2 7)^2 * w2qPublished2 ((p 2 7)^7) ∧ p 2 5 = (p 2 7)^3 * w2qPublished3 ((p 2 7)^7) ∧ p 2 4 = (p 2 7)^4 * w2qPublished4 ((p 2 7)^7) ∧ p 2 3 = (p 2 7)^5 * w2qPublished5 ((p 2 7)^7) ∧ p 2 2 = (p 2 7)^6 * w2qPublished6 ((p 2 7)^7) := by
  have t := w2qTopPublished (w2TopF p) (w2TopG q) (w2_top_from_rows p q h)
    (by norm_num [w2TopF]; exact h8)
    (by norm_num [w2TopF]; exact h1)
    (by norm_num [w2TopG]; exact hd)
  norm_num [w2TopF] at t
  exact t
open W2BranchRows in
theorem w2CompareTopD {K : Type*} [Field K] [CharZero K]
    (p q a d : ℕ → ℕ → K) (hrow : W2BranchRows.rows p q)
    (hp : ∀ i ∈ Finset.Icc 1 8, p 2 i = a 2 i) (one : p 2 1=1)
    (hc : ∀ j ∈ Finset.Icc 2 12, row a d 4 j = (if j=2 then 1 else 0)) :
    ∀ j ∈ Finset.Icc 2 12, q 3 j = d 3 j := by
  classical
  have aone : a 2 1 = 1 := (hp 1 (by decide)).symm.trans one
  have e2 : q 3 2 = d 3 2 := by
    have c : quick 4 2 = {((2,1),(3,2))} := by decide
    have r := hrow 4 2
    have s := hc 2 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide)] at r
    rw [aone] at r s
    linear_combination (r-s)/1
  have e3 : q 3 3 = d 3 3 := by
    have c : quick 4 3 = {((2,1),(3,3)),((2,2),(3,2))} := by decide
    have r := hrow 4 3
    have s := hc 3 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), e2] at r
    rw [aone] at r s
    linear_combination (r-s)/3
  have e4 : q 3 4 = d 3 4 := by
    have c : quick 4 4 = {((2,1),(3,4)),((2,3),(3,2))} := by decide
    have r := hrow 4 4
    have s := hc 4 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 3 (by decide), e2] at r
    rw [aone] at r s
    linear_combination (r-s)/5
  have e5 : q 3 5 = d 3 5 := by
    have c : quick 4 5 = {((2,1),(3,5)),((2,2),(3,4)),((2,3),(3,3)),((2,4),(3,2))} := by decide
    have r := hrow 4 5
    have s := hc 5 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), e4, e3, e2] at r
    rw [aone] at r s
    linear_combination (r-s)/7
  have e6 : q 3 6 = d 3 6 := by
    have c : quick 4 6 = {((2,1),(3,6)),((2,2),(3,5)),((2,3),(3,4)),((2,4),(3,3)),((2,5),(3,2))} := by decide
    have r := hrow 4 6
    have s := hc 6 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), e5, e4, e3, e2] at r
    rw [aone] at r s
    linear_combination (r-s)/9
  have e7 : q 3 7 = d 3 7 := by
    have c : quick 4 7 = {((2,1),(3,7)),((2,2),(3,6)),((2,3),(3,5)),((2,4),(3,4)),((2,5),(3,3)),((2,6),(3,2))} := by decide
    have r := hrow 4 7
    have s := hc 7 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide), e6, e5, e4, e3, e2] at r
    rw [aone] at r s
    linear_combination (r-s)/11
  have e8 : q 3 8 = d 3 8 := by
    have c : quick 4 8 = {((2,1),(3,8)),((2,2),(3,7)),((2,3),(3,6)),((2,4),(3,5)),((2,5),(3,4)),((2,6),(3,3)),((2,7),(3,2))} := by decide
    have r := hrow 4 8
    have s := hc 8 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), e7, e6, e5, e4, e3, e2] at r
    rw [aone] at r s
    linear_combination (r-s)/13
  have e9 : q 3 9 = d 3 9 := by
    have c : quick 4 9 = {((2,1),(3,9)),((2,2),(3,8)),((2,3),(3,7)),((2,5),(3,5)),((2,6),(3,4)),((2,7),(3,3)),((2,8),(3,2))} := by decide
    have r := hrow 4 9
    have s := hc 9 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide), e8, e7, e5, e4, e3, e2] at r
    rw [aone] at r s
    linear_combination (r-s)/15
  have e10 : q 3 10 = d 3 10 := by
    have c : quick 4 10 = {((2,1),(3,10)),((2,2),(3,9)),((2,3),(3,8)),((2,4),(3,7)),((2,5),(3,6)),((2,6),(3,5)),((2,7),(3,4)),((2,8),(3,3))} := by decide
    have r := hrow 4 10
    have s := hc 10 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide), e9, e8, e7, e6, e5, e4, e3] at r
    rw [aone] at r s
    linear_combination (r-s)/17
  have e11 : q 3 11 = d 3 11 := by
    have c : quick 4 11 = {((2,1),(3,11)),((2,2),(3,10)),((2,3),(3,9)),((2,4),(3,8)),((2,5),(3,7)),((2,6),(3,6)),((2,7),(3,5)),((2,8),(3,4))} := by decide
    have r := hrow 4 11
    have s := hc 11 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide), e10, e9, e8, e7, e6, e5, e4] at r
    rw [aone] at r s
    linear_combination (r-s)/19
  have e12 : q 3 12 = d 3 12 := by
    have c : quick 4 12 = {((2,1),(3,12)),((2,2),(3,11)),((2,3),(3,10)),((2,4),(3,9)),((2,5),(3,8)),((2,6),(3,7)),((2,7),(3,6)),((2,8),(3,5))} := by decide
    have r := hrow 4 12
    have s := hc 12 (by decide)
    rw [row_eq_sparse,terms_eq_quick,c] at r s
    norm_num [val,Finset.sum_insert] at r s
    rw [hp 1 (by decide), hp 2 (by decide), hp 3 (by decide), hp 4 (by decide), hp 5 (by decide), hp 6 (by decide), hp 7 (by decide), hp 8 (by decide), e11, e10, e9, e8, e7, e6, e5] at r
    rw [aone] at r s
    linear_combination (r-s)/21
  intro j hj
  obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
  interval_cases j <;> assumption
