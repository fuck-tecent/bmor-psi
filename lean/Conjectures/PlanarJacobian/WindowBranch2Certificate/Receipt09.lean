import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r2_4input := discrepancy 2 4 []
private def r2_4m000 := bucket (0,0,0) r2_4input
private theorem r2_4m000shape : ∀ t∈r2_4m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_4m000z0 : projection projectTab 5 r2_4m000=0 := by decide +kernel
private theorem r2_4m000z1 : projection projectTab 12 r2_4m000=0 := by decide +kernel
private theorem r2_4m000z2 : projection projectTab 19 r2_4m000=0 := by decide +kernel
private theorem r2_4m000z3 : projection projectTab 26 r2_4m000=0 := by decide +kernel
private theorem r2_4m000z4 : projection projectTab 33 r2_4m000=0 := by decide +kernel
private theorem r2_4m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_4m000=0 := by
  apply bucket_cert u h 5 r2_4m000 r2_4m000shape
  intro j
  fin_cases j
  · exact r2_4m000z0
  · exact r2_4m000z1
  · exact r2_4m000z2
  · exact r2_4m000z3
  · exact r2_4m000z4
private def r2_4m001 := bucket (0,0,1) r2_4input
private theorem r2_4m001shape : ∀ t∈r2_4m001, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_4m001z0 : projection projectTab 0 r2_4m001=0 := by decide +kernel
private theorem r2_4m001z1 : projection projectTab 7 r2_4m001=0 := by decide +kernel
private theorem r2_4m001z2 : projection projectTab 14 r2_4m001=0 := by decide +kernel
private theorem r2_4m001z3 : projection projectTab 21 r2_4m001=0 := by decide +kernel
private theorem r2_4m001z4 : projection projectTab 28 r2_4m001=0 := by decide +kernel
private theorem r2_4m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_4m001=0 := by
  apply bucket_cert u h 0 r2_4m001 r2_4m001shape
  intro j
  fin_cases j
  · exact r2_4m001z0
  · exact r2_4m001z1
  · exact r2_4m001z2
  · exact r2_4m001z3
  · exact r2_4m001z4
private def r2_4m020 := bucket (0,2,0) r2_4input
private theorem r2_4m020shape : ∀ t∈r2_4m020, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_4m020z0 : projection projectTab 4 r2_4m020=0 := by decide +kernel
private theorem r2_4m020z1 : projection projectTab 11 r2_4m020=0 := by decide +kernel
private theorem r2_4m020z2 : projection projectTab 18 r2_4m020=0 := by decide +kernel
private theorem r2_4m020z3 : projection projectTab 25 r2_4m020=0 := by decide +kernel
private theorem r2_4m020z4 : projection projectTab 32 r2_4m020=0 := by decide +kernel
private theorem r2_4m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_4m020=0 := by
  apply bucket_cert u h 4 r2_4m020 r2_4m020shape
  intro j
  fin_cases j
  · exact r2_4m020z0
  · exact r2_4m020z1
  · exact r2_4m020z2
  · exact r2_4m020z3
  · exact r2_4m020z4
private def r2_4m110 := bucket (1,1,0) r2_4input
private theorem r2_4m110shape : ∀ t∈r2_4m110, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_4m110z0 : projection projectTab 3 r2_4m110=0 := by decide +kernel
private theorem r2_4m110z1 : projection projectTab 10 r2_4m110=0 := by decide +kernel
private theorem r2_4m110z2 : projection projectTab 17 r2_4m110=0 := by decide +kernel
private theorem r2_4m110z3 : projection projectTab 24 r2_4m110=0 := by decide +kernel
private theorem r2_4m110z4 : projection projectTab 31 r2_4m110=0 := by decide +kernel
private theorem r2_4m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_4m110=0 := by
  apply bucket_cert u h 3 r2_4m110 r2_4m110shape
  intro j
  fin_cases j
  · exact r2_4m110z0
  · exact r2_4m110z1
  · exact r2_4m110z2
  · exact r2_4m110z3
  · exact r2_4m110z4
private def r2_4m200 := bucket (2,0,0) r2_4input
private theorem r2_4m200shape : ∀ t∈r2_4m200, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_4m200z0 : projection projectTab 2 r2_4m200=0 := by decide +kernel
private theorem r2_4m200z1 : projection projectTab 9 r2_4m200=0 := by decide +kernel
private theorem r2_4m200z2 : projection projectTab 16 r2_4m200=0 := by decide +kernel
private theorem r2_4m200z3 : projection projectTab 23 r2_4m200=0 := by decide +kernel
private theorem r2_4m200z4 : projection projectTab 30 r2_4m200=0 := by decide +kernel
private theorem r2_4m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_4m200=0 := by
  apply bucket_cert u h 2 r2_4m200 r2_4m200shape
  intro j
  fin_cases j
  · exact r2_4m200z0
  · exact r2_4m200z1
  · exact r2_4m200z2
  · exact r2_4m200z3
  · exact r2_4m200z4
private def r2_4set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_4covers : ∀ t∈r2_4input, t.1∈r2_4set := by decide +kernel
theorem r2_4scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 4=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_4set r2_4covers
  intro t ht
  simp only [r2_4set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_4m000value u (published_root u H)
  · exact r2_4m001value u (published_root u H)
  · exact r2_4m020value u (published_root u H)
  · exact r2_4m110value u (published_root u H)
  · exact r2_4m200value u (published_root u H)
theorem candRow2_4 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 4=0 := by
  have e:=r2_4scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_5input := discrepancy 2 5 []
private def r2_5m000 := bucket (0,0,0) r2_5input
private theorem r2_5m000shape : ∀ t∈r2_5m000, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_5m000z0 : projection projectTab 4 r2_5m000=0 := by decide +kernel
private theorem r2_5m000z1 : projection projectTab 11 r2_5m000=0 := by decide +kernel
private theorem r2_5m000z2 : projection projectTab 18 r2_5m000=0 := by decide +kernel
private theorem r2_5m000z3 : projection projectTab 25 r2_5m000=0 := by decide +kernel
private theorem r2_5m000z4 : projection projectTab 32 r2_5m000=0 := by decide +kernel
private theorem r2_5m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_5m000=0 := by
  apply bucket_cert u h 4 r2_5m000 r2_5m000shape
  intro j
  fin_cases j
  · exact r2_5m000z0
  · exact r2_5m000z1
  · exact r2_5m000z2
  · exact r2_5m000z3
  · exact r2_5m000z4
private def r2_5m001 := bucket (0,0,1) r2_5input
private theorem r2_5m001shape : ∀ t∈r2_5m001, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_5m001z0 : projection projectTab 6 r2_5m001=0 := by decide +kernel
private theorem r2_5m001z1 : projection projectTab 13 r2_5m001=0 := by decide +kernel
private theorem r2_5m001z2 : projection projectTab 20 r2_5m001=0 := by decide +kernel
private theorem r2_5m001z3 : projection projectTab 27 r2_5m001=0 := by decide +kernel
private theorem r2_5m001z4 : projection projectTab 34 r2_5m001=0 := by decide +kernel
private theorem r2_5m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_5m001=0 := by
  apply bucket_cert u h 6 r2_5m001 r2_5m001shape
  intro j
  fin_cases j
  · exact r2_5m001z0
  · exact r2_5m001z1
  · exact r2_5m001z2
  · exact r2_5m001z3
  · exact r2_5m001z4
private def r2_5m020 := bucket (0,2,0) r2_5input
private theorem r2_5m020shape : ∀ t∈r2_5m020, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_5m020z0 : projection projectTab 3 r2_5m020=0 := by decide +kernel
private theorem r2_5m020z1 : projection projectTab 10 r2_5m020=0 := by decide +kernel
private theorem r2_5m020z2 : projection projectTab 17 r2_5m020=0 := by decide +kernel
private theorem r2_5m020z3 : projection projectTab 24 r2_5m020=0 := by decide +kernel
private theorem r2_5m020z4 : projection projectTab 31 r2_5m020=0 := by decide +kernel
private theorem r2_5m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_5m020=0 := by
  apply bucket_cert u h 3 r2_5m020 r2_5m020shape
  intro j
  fin_cases j
  · exact r2_5m020z0
  · exact r2_5m020z1
  · exact r2_5m020z2
  · exact r2_5m020z3
  · exact r2_5m020z4
private def r2_5m110 := bucket (1,1,0) r2_5input
private theorem r2_5m110shape : ∀ t∈r2_5m110, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_5m110z0 : projection projectTab 2 r2_5m110=0 := by decide +kernel
private theorem r2_5m110z1 : projection projectTab 9 r2_5m110=0 := by decide +kernel
private theorem r2_5m110z2 : projection projectTab 16 r2_5m110=0 := by decide +kernel
private theorem r2_5m110z3 : projection projectTab 23 r2_5m110=0 := by decide +kernel
private theorem r2_5m110z4 : projection projectTab 30 r2_5m110=0 := by decide +kernel
private theorem r2_5m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_5m110=0 := by
  apply bucket_cert u h 2 r2_5m110 r2_5m110shape
  intro j
  fin_cases j
  · exact r2_5m110z0
  · exact r2_5m110z1
  · exact r2_5m110z2
  · exact r2_5m110z3
  · exact r2_5m110z4
private def r2_5m200 := bucket (2,0,0) r2_5input
private theorem r2_5m200shape : ∀ t∈r2_5m200, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_5m200z0 : projection projectTab 1 r2_5m200=0 := by decide +kernel
private theorem r2_5m200z1 : projection projectTab 8 r2_5m200=0 := by decide +kernel
private theorem r2_5m200z2 : projection projectTab 15 r2_5m200=0 := by decide +kernel
private theorem r2_5m200z3 : projection projectTab 22 r2_5m200=0 := by decide +kernel
private theorem r2_5m200z4 : projection projectTab 29 r2_5m200=0 := by decide +kernel
private theorem r2_5m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_5m200=0 := by
  apply bucket_cert u h 1 r2_5m200 r2_5m200shape
  intro j
  fin_cases j
  · exact r2_5m200z0
  · exact r2_5m200z1
  · exact r2_5m200z2
  · exact r2_5m200z3
  · exact r2_5m200z4
private def r2_5set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_5covers : ∀ t∈r2_5input, t.1∈r2_5set := by decide +kernel
theorem r2_5scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 5=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_5set r2_5covers
  intro t ht
  simp only [r2_5set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_5m000value u (published_root u H)
  · exact r2_5m001value u (published_root u H)
  · exact r2_5m020value u (published_root u H)
  · exact r2_5m110value u (published_root u H)
  · exact r2_5m200value u (published_root u H)
theorem candRow2_5 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 5=0 := by
  have e:=r2_5scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_6input := discrepancy 2 6 []
private def r2_6m000 := bucket (0,0,0) r2_6input
private theorem r2_6m000shape : ∀ t∈r2_6m000, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_6m000z0 : projection projectTab 3 r2_6m000=0 := by decide +kernel
private theorem r2_6m000z1 : projection projectTab 10 r2_6m000=0 := by decide +kernel
private theorem r2_6m000z2 : projection projectTab 17 r2_6m000=0 := by decide +kernel
private theorem r2_6m000z3 : projection projectTab 24 r2_6m000=0 := by decide +kernel
private theorem r2_6m000z4 : projection projectTab 31 r2_6m000=0 := by decide +kernel
private theorem r2_6m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_6m000=0 := by
  apply bucket_cert u h 3 r2_6m000 r2_6m000shape
  intro j
  fin_cases j
  · exact r2_6m000z0
  · exact r2_6m000z1
  · exact r2_6m000z2
  · exact r2_6m000z3
  · exact r2_6m000z4
private def r2_6m001 := bucket (0,0,1) r2_6input
private theorem r2_6m001shape : ∀ t∈r2_6m001, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_6m001z0 : projection projectTab 5 r2_6m001=0 := by decide +kernel
private theorem r2_6m001z1 : projection projectTab 12 r2_6m001=0 := by decide +kernel
private theorem r2_6m001z2 : projection projectTab 19 r2_6m001=0 := by decide +kernel
private theorem r2_6m001z3 : projection projectTab 26 r2_6m001=0 := by decide +kernel
private theorem r2_6m001z4 : projection projectTab 33 r2_6m001=0 := by decide +kernel
private theorem r2_6m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_6m001=0 := by
  apply bucket_cert u h 5 r2_6m001 r2_6m001shape
  intro j
  fin_cases j
  · exact r2_6m001z0
  · exact r2_6m001z1
  · exact r2_6m001z2
  · exact r2_6m001z3
  · exact r2_6m001z4
private def r2_6m020 := bucket (0,2,0) r2_6input
private theorem r2_6m020shape : ∀ t∈r2_6m020, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_6m020z0 : projection projectTab 2 r2_6m020=0 := by decide +kernel
private theorem r2_6m020z1 : projection projectTab 9 r2_6m020=0 := by decide +kernel
private theorem r2_6m020z2 : projection projectTab 16 r2_6m020=0 := by decide +kernel
private theorem r2_6m020z3 : projection projectTab 23 r2_6m020=0 := by decide +kernel
private theorem r2_6m020z4 : projection projectTab 30 r2_6m020=0 := by decide +kernel
private theorem r2_6m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_6m020=0 := by
  apply bucket_cert u h 2 r2_6m020 r2_6m020shape
  intro j
  fin_cases j
  · exact r2_6m020z0
  · exact r2_6m020z1
  · exact r2_6m020z2
  · exact r2_6m020z3
  · exact r2_6m020z4
private def r2_6m110 := bucket (1,1,0) r2_6input
private theorem r2_6m110shape : ∀ t∈r2_6m110, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_6m110z0 : projection projectTab 1 r2_6m110=0 := by decide +kernel
private theorem r2_6m110z1 : projection projectTab 8 r2_6m110=0 := by decide +kernel
private theorem r2_6m110z2 : projection projectTab 15 r2_6m110=0 := by decide +kernel
private theorem r2_6m110z3 : projection projectTab 22 r2_6m110=0 := by decide +kernel
private theorem r2_6m110z4 : projection projectTab 29 r2_6m110=0 := by decide +kernel
private theorem r2_6m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_6m110=0 := by
  apply bucket_cert u h 1 r2_6m110 r2_6m110shape
  intro j
  fin_cases j
  · exact r2_6m110z0
  · exact r2_6m110z1
  · exact r2_6m110z2
  · exact r2_6m110z3
  · exact r2_6m110z4
private def r2_6m200 := bucket (2,0,0) r2_6input
private theorem r2_6m200shape : ∀ t∈r2_6m200, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_6m200z0 : projection projectTab 0 r2_6m200=0 := by decide +kernel
private theorem r2_6m200z1 : projection projectTab 7 r2_6m200=0 := by decide +kernel
private theorem r2_6m200z2 : projection projectTab 14 r2_6m200=0 := by decide +kernel
private theorem r2_6m200z3 : projection projectTab 21 r2_6m200=0 := by decide +kernel
private theorem r2_6m200z4 : projection projectTab 28 r2_6m200=0 := by decide +kernel
private theorem r2_6m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_6m200=0 := by
  apply bucket_cert u h 0 r2_6m200 r2_6m200shape
  intro j
  fin_cases j
  · exact r2_6m200z0
  · exact r2_6m200z1
  · exact r2_6m200z2
  · exact r2_6m200z3
  · exact r2_6m200z4
private def r2_6set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_6covers : ∀ t∈r2_6input, t.1∈r2_6set := by decide +kernel
theorem r2_6scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 6=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_6set r2_6covers
  intro t ht
  simp only [r2_6set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_6m000value u (published_root u H)
  · exact r2_6m001value u (published_root u H)
  · exact r2_6m020value u (published_root u H)
  · exact r2_6m110value u (published_root u H)
  · exact r2_6m200value u (published_root u H)
theorem candRow2_6 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 6=0 := by
  have e:=r2_6scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_7input := discrepancy 2 7 []
private def r2_7m000 := bucket (0,0,0) r2_7input
private theorem r2_7m000shape : ∀ t∈r2_7m000, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_7m000z0 : projection projectTab 2 r2_7m000=0 := by decide +kernel
private theorem r2_7m000z1 : projection projectTab 9 r2_7m000=0 := by decide +kernel
private theorem r2_7m000z2 : projection projectTab 16 r2_7m000=0 := by decide +kernel
private theorem r2_7m000z3 : projection projectTab 23 r2_7m000=0 := by decide +kernel
private theorem r2_7m000z4 : projection projectTab 30 r2_7m000=0 := by decide +kernel
private theorem r2_7m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_7m000=0 := by
  apply bucket_cert u h 2 r2_7m000 r2_7m000shape
  intro j
  fin_cases j
  · exact r2_7m000z0
  · exact r2_7m000z1
  · exact r2_7m000z2
  · exact r2_7m000z3
  · exact r2_7m000z4
private def r2_7m001 := bucket (0,0,1) r2_7input
private theorem r2_7m001shape : ∀ t∈r2_7m001, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_7m001z0 : projection projectTab 4 r2_7m001=0 := by decide +kernel
private theorem r2_7m001z1 : projection projectTab 11 r2_7m001=0 := by decide +kernel
private theorem r2_7m001z2 : projection projectTab 18 r2_7m001=0 := by decide +kernel
private theorem r2_7m001z3 : projection projectTab 25 r2_7m001=0 := by decide +kernel
private theorem r2_7m001z4 : projection projectTab 32 r2_7m001=0 := by decide +kernel
private theorem r2_7m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_7m001=0 := by
  apply bucket_cert u h 4 r2_7m001 r2_7m001shape
  intro j
  fin_cases j
  · exact r2_7m001z0
  · exact r2_7m001z1
  · exact r2_7m001z2
  · exact r2_7m001z3
  · exact r2_7m001z4
private def r2_7m020 := bucket (0,2,0) r2_7input
private theorem r2_7m020shape : ∀ t∈r2_7m020, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_7m020z0 : projection projectTab 1 r2_7m020=0 := by decide +kernel
private theorem r2_7m020z1 : projection projectTab 8 r2_7m020=0 := by decide +kernel
private theorem r2_7m020z2 : projection projectTab 15 r2_7m020=0 := by decide +kernel
private theorem r2_7m020z3 : projection projectTab 22 r2_7m020=0 := by decide +kernel
private theorem r2_7m020z4 : projection projectTab 29 r2_7m020=0 := by decide +kernel
private theorem r2_7m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_7m020=0 := by
  apply bucket_cert u h 1 r2_7m020 r2_7m020shape
  intro j
  fin_cases j
  · exact r2_7m020z0
  · exact r2_7m020z1
  · exact r2_7m020z2
  · exact r2_7m020z3
  · exact r2_7m020z4
private def r2_7m110 := bucket (1,1,0) r2_7input
private theorem r2_7m110shape : ∀ t∈r2_7m110, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_7m110z0 : projection projectTab 0 r2_7m110=0 := by decide +kernel
private theorem r2_7m110z1 : projection projectTab 7 r2_7m110=0 := by decide +kernel
private theorem r2_7m110z2 : projection projectTab 14 r2_7m110=0 := by decide +kernel
private theorem r2_7m110z3 : projection projectTab 21 r2_7m110=0 := by decide +kernel
private theorem r2_7m110z4 : projection projectTab 28 r2_7m110=0 := by decide +kernel
private theorem r2_7m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_7m110=0 := by
  apply bucket_cert u h 0 r2_7m110 r2_7m110shape
  intro j
  fin_cases j
  · exact r2_7m110z0
  · exact r2_7m110z1
  · exact r2_7m110z2
  · exact r2_7m110z3
  · exact r2_7m110z4
private def r2_7m200 := bucket (2,0,0) r2_7input
private theorem r2_7m200shape : ∀ t∈r2_7m200, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_7m200z0 : projection projectTab 6 r2_7m200=0 := by decide +kernel
private theorem r2_7m200z1 : projection projectTab 13 r2_7m200=0 := by decide +kernel
private theorem r2_7m200z2 : projection projectTab 20 r2_7m200=0 := by decide +kernel
private theorem r2_7m200z3 : projection projectTab 27 r2_7m200=0 := by decide +kernel
private theorem r2_7m200z4 : projection projectTab 34 r2_7m200=0 := by decide +kernel
private theorem r2_7m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_7m200=0 := by
  apply bucket_cert u h 6 r2_7m200 r2_7m200shape
  intro j
  fin_cases j
  · exact r2_7m200z0
  · exact r2_7m200z1
  · exact r2_7m200z2
  · exact r2_7m200z3
  · exact r2_7m200z4
private def r2_7set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_7covers : ∀ t∈r2_7input, t.1∈r2_7set := by decide +kernel
theorem r2_7scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 7=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_7set r2_7covers
  intro t ht
  simp only [r2_7set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_7m000value u (published_root u H)
  · exact r2_7m001value u (published_root u H)
  · exact r2_7m020value u (published_root u H)
  · exact r2_7m110value u (published_root u H)
  · exact r2_7m200value u (published_root u H)
theorem candRow2_7 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 7=0 := by
  have e:=r2_7scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
