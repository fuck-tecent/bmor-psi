import Conjectures.PlanarJacobian.WindowBranch2Certificate.Wronskian
import Conjectures.PlanarJacobian.WindowBranch2Certificate.LowDegree
import Conjectures.PlanarJacobian.WindowBranch2Certificate.SliceRows

namespace W2LayerPoly
open Polynomial W2BranchRows
variable {K : Type*} [Field K] [CharZero K]

private theorem cap (P : K[X]) (n : ℕ) (hd : P.natDegree ≤ n+1)
    (hc : P.coeff (n+1) = 0) : P.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases e : i = n+1
  · rw [e]; exact hc
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Exactly the necessary candidate zero rows, with no compatibility assumption on the four terminal rows. -/
structure CheckedLower (p q : ℕ → ℕ → K) : Prop where
  j4 : ∀ m, 2 ≤ m → m ≤ 12 → row p q 4 m = if m = 2 then 1 else 0
  j3 : ∀ m, 2 ≤ m → m ≤ 19 → row p q 3 m = 0
  j2 : ∀ m, 1 ≤ m → m ≤ 19 → row p q 2 m = 0
  j1 : ∀ m, 1 ≤ m → m ≤ 12 → row p q 1 m = 0


private theorem recoverThree
    (p q pp qq : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (chk : CheckedLower pp qq)
    (Aeq : slice ps p 2 = slice ps pp 2)
    (ha1 : (slice ps p 2).coeff 1 = 1)
    : slice qs q 3 = slice qs qq 3 := by
  let P := slice ps p
  let Q := slice qs q
  let Pt := slice ps pp
  let Qt := slice qs qq
  change P 2 = Pt 2 at Aeq
  have pc0 (b : ℕ) : (P b).coeff 0 = 0 := by simp [P,slice_coeff]
  have qd0 (b : ℕ) : (Q b-Qt b).coeff 0 = 0 := by simp [Q,Qt,slice_coeff]
  have qm (b : ℕ) : (Q b-Qt b).natDegree ≤ 12 :=
    (natDegree_sub_le ..).trans (max_le (qs_degree _ _) (qs_degree _ _))
  exact sub_eq_zero.mp (W2Wronskian.layer4 (P 2) (Q 3-Qt 3)
    (pc0 2) ha1 (qm 3) (qd0 3) (by
      intro i lo hi
      have same : row p q 4 i = row pp qq 4 i := by
        by_cases small : 2 ≤ i
        · exact (source 4 i).trans (by simpa using (chk.j4 i small hi).symm)
        · have bad : 3 ≤ 4 ∧ i = 1 := by omega
          rw [all_far p q 4 i (Or.inr (Or.inr bad)),all_far pp qq 4 i (Or.inr (Or.inr bad))]
      have h := (row4 p q i).trans (same.trans (row4 pp qq i).symm)
      change (bracket 2 3 (P 2) (Q 3)).coeff i = (bracket 2 3 (Pt 2) (Qt 3)).coeff i at h
      rw [← Aeq] at h
      have e : 2*P 2*(Q 3-Qt 3).derivative-3*(P 2).derivative*(Q 3-Qt 3) = 
          bracket 2 3 (P 2) (Q 3)-bracket 2 3 (P 2) (Qt 3) := by
        simp only [bracket,derivative_sub,Nat.cast_ofNat,C_ofNat]; ring
      rw [e,coeff_sub,h,sub_self]))

private theorem recoverThirdPair
    (p q pp qq : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (chk : CheckedLower pp qq)
    (Aeq : slice ps p 2 = slice ps pp 2)
    (q3 : slice qs q 3 = slice qs qq 3)
    (ha1 : (slice ps p 2).coeff 1 = 1)
    (ad : (slice ps p 2).natDegree = 8)
    (dd : (slice qs q 3).natDegree = 12)
    (ht : 2*(slice ps p 2)*(slice qs q 3).derivative-3*(slice ps p 2).derivative*(slice qs q 3) = X^2)
    (q211 : q 2 11 = qq 2 11) (q212 : q 2 12 = qq 2 12)
    : (slice ps p 1 = slice ps pp 1) ∧ (slice qs q 2 = slice qs qq 2) := by
  let P := slice ps p
  let Q := slice qs q
  let Pt := slice ps pp
  let Qt := slice qs qq
  change P 2 = Pt 2 at Aeq
  change Q 3 = Qt 3 at q3
  have pc0 (b : ℕ) : (P b).coeff 0 = 0 := by simp [P,slice_coeff]
  have qc0 (b : ℕ) : (Q b).coeff 0 = 0 := by simp [Q,slice_coeff]
  have pd0 (b : ℕ) : (P b-Pt b).coeff 0 = 0 := by simp [P,Pt,slice_coeff]
  have qd0 (b : ℕ) : (Q b-Qt b).coeff 0 = 0 := by simp [Q,Qt,slice_coeff]
  have pm (b : ℕ) : (P b-Pt b).natDegree ≤ 8 :=
    (natDegree_sub_le ..).trans (max_le (ps_degree _ _) (ps_degree _ _))
  have qm (b : ℕ) : (Q b-Qt b).natDegree ≤ 12 :=
    (natDegree_sub_le ..).trans (max_le (qs_degree _ _) (qs_degree _ _))
  have r3 : bracket 2 2 (P 2) (Q 2)+bracket 1 3 (P 1) (Q 3) = 
      bracket 2 2 (Pt 2) (Qt 2)+bracket 1 3 (Pt 1) (Qt 3) := by
    ext i
    change (bracket 2 2 (slice ps p 2) (slice qs q 2)+bracket 1 3 (slice ps p 1) (slice qs q 3)).coeff i = _
    rw [row3 p q i,row3 pp qq i]
    by_cases ok : 2 ≤ i ∧ i ≤ 19
    · rw [source,chk.j3 i ok.1 ok.2]; simp
    · have bad : i = 0 ∨ 19 < i ∨ (3 ≤ 3 ∧ i = 1) := by omega
      rw [all_far p q 3 i bad,all_far pp qq 3 i bad]
  rw [←Aeq,←q3] at r3
  have ed3 := cap (Q 2-Qt 2) 10 (cap _ 11 (qm 2) (by
    simp [Q,Qt,coeff_sub,slice_coeff,show (2,12)∈qs by decide,q212])) (by
    simp [Q,Qt,coeff_sub,slice_coeff,show (2,11)∈qs by decide,q211])
  have ⟨p1z,q2z⟩ := W2Wronskian.layer3 (P 2) (Q 3) (P 1-Pt 1) (Q 2-Qt 2) ht (by
    simp only [bracket,Nat.cast_ofNat,Nat.cast_one,C_ofNat,C_1,one_mul] at r3
    simp only [derivative_sub]; linear_combination r3)
    ad dd (pm 1) ed3 (pc0 2) ha1 (qc0 3) (pd0 1) (qd0 2) (by
      simp [Q,Qt,slice_coeff,show (2,1)∉qs by decide])
  exact ⟨sub_eq_zero.mp p1z,sub_eq_zero.mp q2z⟩

private theorem recoverSecondPair
    (p q pp qq : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (chk : CheckedLower pp qq)
    (Aeq : slice ps p 2 = slice ps pp 2)
    (q3 : slice qs q 3 = slice qs qq 3)
    (p1 : slice ps p 1 = slice ps pp 1)
    (q2 : slice qs q 2 = slice qs qq 2)
    (ad : (slice ps p 2).natDegree = 8)
    (dd : (slice qs q 3).natDegree = 12)
    (ht : 2*(slice ps p 2)*(slice qs q 3).derivative-3*(slice ps p 2).derivative*(slice qs q 3) = X^2)
    (p08 : p 0 8 = pp 0 8)
    (q111 : q 1 11 = qq 1 11)
    : (slice ps p 0 = slice ps pp 0) ∧ (slice qs q 1 = slice qs qq 1) := by
  let P := slice ps p
  let Q := slice qs q
  let Pt := slice ps pp
  let Qt := slice qs qq
  change P 2 = Pt 2 at Aeq
  change Q 3 = Qt 3 at q3
  change P 1 = Pt 1 at p1
  change Q 2 = Qt 2 at q2
  have pc0 (b : ℕ) : (P b).coeff 0 = 0 := by simp [P,slice_coeff]
  have qc0 (b : ℕ) : (Q b).coeff 0 = 0 := by simp [Q,slice_coeff]
  have pd0 (b : ℕ) : (P b-Pt b).coeff 0 = 0 := by simp [P,Pt,slice_coeff]
  have qd0 (b : ℕ) : (Q b-Qt b).coeff 0 = 0 := by simp [Q,Qt,slice_coeff]
  have pm (b : ℕ) : (P b-Pt b).natDegree ≤ 8 :=
    (natDegree_sub_le ..).trans (max_le (ps_degree _ _) (ps_degree _ _))
  have qm (b : ℕ) : (Q b-Qt b).natDegree ≤ 12 :=
    (natDegree_sub_le ..).trans (max_le (qs_degree _ _) (qs_degree _ _))
  have r2 : bracket 2 1 (P 2) (Q 1)+bracket 1 2 (P 1) (Q 2)+bracket 0 3 (P 0) (Q 3) = 
      bracket 2 1 (Pt 2) (Qt 1)+bracket 1 2 (Pt 1) (Qt 2)+bracket 0 3 (Pt 0) (Qt 3) := by
    ext i
    change (bracket 2 1 (slice ps p 2) (slice qs q 1)+bracket 1 2 (slice ps p 1) (slice qs q 2)+bracket 0 3 (slice ps p 0) (slice qs q 3)).coeff i = _
    rw [row2 p q i,row2 pp qq i]
    by_cases ok : 1 ≤ i ∧ i ≤ 19
    · rw [source,chk.j2 i ok.1 ok.2]; simp
    · have bad : i = 0 ∨ 19 < i ∨ (3 ≤ 2 ∧ i = 1) := by omega
      rw [all_far p q 2 i bad,all_far pp qq 2 i bad]
  rw [←Aeq,←q3,←q2,←p1] at r2
  have ⟨p0z,q1z⟩ := W2Wronskian.layer2 (P 2) (Q 3) (P 0-Pt 0) (Q 1-Qt 1) ht (by
    simp only [bracket,Nat.cast_ofNat,C_ofNat,Nat.cast_one,Nat.cast_zero,C_1,C_0,zero_mul,one_mul,zero_sub] at r2
    simp only [derivative_sub]; linear_combination r2)
    ad dd (cap _ 7 (pm 0) (by simp [P,Pt,slice_coeff,show (0,8)∈ps by decide,p08]))
    (qm 1) (pc0 2) (qc0 3) (by simp [Q,slice_coeff,show (3,1)∉qs by decide])
    (pd0 0) (qd0 1) (by simp [Q,Qt,slice_coeff,show (1,11)∈qs by decide,q111])
  exact ⟨sub_eq_zero.mp p0z,sub_eq_zero.mp q1z⟩

private theorem recoverZero
    (p q pp qq : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (chk : CheckedLower pp qq)
    (Aeq : slice ps p 2 = slice ps pp 2)
    (p1 : slice ps p 1 = slice ps pp 1)
    (q1 : slice qs q 1 = slice qs qq 1)
    (p0 : slice ps p 0 = slice ps pp 0)
    (q2 : slice qs q 2 = slice qs qq 2)
    (ha1 : (slice ps p 2).coeff 1 = 1)
    : slice qs q 0 = slice qs qq 0 := by
  let P := slice ps p
  let Q := slice qs q
  let Pt := slice ps pp
  let Qt := slice qs qq
  change P 2 = Pt 2 at Aeq
  change P 1 = Pt 1 at p1
  change Q 1 = Qt 1 at q1
  change P 0 = Pt 0 at p0
  change Q 2 = Qt 2 at q2
  have pc0 (b : ℕ) : (P b).coeff 0 = 0 := by simp [P,slice_coeff]
  have qd0 (b : ℕ) : (Q b-Qt b).coeff 0 = 0 := by simp [Q,Qt,slice_coeff]
  have qm (b : ℕ) : (Q b-Qt b).natDegree ≤ 12 :=
    (natDegree_sub_le ..).trans (max_le (qs_degree _ _) (qs_degree _ _))
  exact sub_eq_zero.mp (W2Wronskian.layer1 (P 2) (Q 0-Qt 0)
    (pc0 2) ha1 (qm 0) (qd0 0) (by
      intro i lo hi
      have same : row p q 1 i = row pp qq 1 i := by rw [source,chk.j1 i lo hi]; simp
      have h := (row1 p q i).trans (same.trans (row1 pp qq i).symm)
      change (bracket 2 0 (P 2) (Q 0)+bracket 1 1 (P 1) (Q 1)+bracket 0 2 (P 0) (Q 2)).coeff i = 
        (bracket 2 0 (Pt 2) (Qt 0)+bracket 1 1 (Pt 1) (Qt 1)+bracket 0 2 (Pt 0) (Qt 2)).coeff i at h
      rw [←Aeq,←p1,←q1,←p0,←q2] at h
      simp only [coeff_add,add_left_inj] at h
      have ef : 2*P 2*(Q 0-Qt 0).derivative = bracket 2 0 (P 2) (Q 0)-bracket 2 0 (P 2) (Qt 0) := by
        simp only [bracket,Nat.cast_ofNat,C_ofNat,Nat.cast_zero,C_0,derivative_sub,zero_mul,sub_zero]; ring
      rw [ef,coeff_sub,h,sub_self]))

theorem uniqueCoordinates
    (p q pp qq : ℕ → ℕ → K) (source : W2BranchRows.rows p q) (chk : CheckedLower pp qq)
    (a1 : p 2 1 = 1) (a8 : p 2 8 = 1) (d12 : q 3 12 ≠ 0)
    (top : ∀ i : ℕ, 1 ≤ i → i ≤ 8 → p 2 i = pp 2 i) (p08 : p 0 8 = pp 0 8)
    (q211 : q 2 11 = qq 2 11) (q212 : q 2 12 = qq 2 12) (q111 : q 1 11 = qq 1 11) :
    (∀ e ∈ ps, 0 < e.2 → p e.1 e.2 = pp e.1 e.2) ∧
    (∀ e ∈ qs, 0 < e.2 → q e.1 e.2 = qq e.1 e.2) := by
  let P := slice ps p
  let Q := slice qs q
  let Pt := slice ps pp
  let Qt := slice qs qq
  have Aeq : P 2 = Pt 2 := slice_respects _ _ _ _ (by
    intro i hi hn
    have hlt : i < 9 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hi).1).2
    exact top i hn (by omega))
  have ha1 : (P 2).coeff 1 = 1 := by simpa [P,slice_coeff,show (2,1)∈ps by decide] using a1
  have ha8 : (P 2).coeff 8 = 1 := by simpa [P,slice_coeff,show (2,8)∈ps by decide] using a8
  have ad := natDegree_eq_of_le_of_coeff_ne_zero (ps_degree p 2) (show (P 2).coeff 8 ≠ 0 by rw [ha8]; exact one_ne_zero)
  have hd : (Q 3).coeff 12 ≠ 0 := by simpa [Q,slice_coeff,show (3,12)∈qs by decide] using d12
  have dd := natDegree_eq_of_le_of_coeff_ne_zero (qs_degree q 3) hd
  have ht : 2*P 2*(Q 3).derivative - 3*(P 2).derivative*Q 3 = X^2 := by
    ext m
    have h := (row4 p q m).trans (source 4 m)
    simpa [bracket,P,Q,C_ofNat,coeff_X_pow,eq_comm] using h
  have q3 := recoverThree p q pp qq source chk Aeq ha1
  obtain ⟨p1,q2⟩ := recoverThirdPair p q pp qq source chk Aeq q3 ha1 ad dd ht q211 q212
  obtain ⟨p0,q1⟩ := recoverSecondPair p q pp qq source chk Aeq q3 p1 q2 ad dd ht p08 q111
  have q0 := recoverZero p q pp qq source chk Aeq p1 q1 p0 q2 ha1
  constructor
  · rintro ⟨b,i⟩ he hi
    have eb : b < 3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    apply from_slice ps p pp b i _ he hi
    interval_cases b
    · exact p0
    · exact p1
    · exact Aeq
  · rintro ⟨b,i⟩ he hi
    have eb : b < 4 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    apply from_slice qs q qq b i _ he hi
    interval_cases b
    · exact q0
    · exact q1
    · exact q2
    · exact q3
end W2LayerPoly
