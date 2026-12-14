import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r2_12input := discrepancy 2 12 []
private def r2_12m000 := bucket (0,0,0) r2_12input
private theorem r2_12m000shape : ∀ t∈r2_12m000, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_12m000z0 : projection projectTab 4 r2_12m000=0 := by decide +kernel
private theorem r2_12m000z1 : projection projectTab 11 r2_12m000=0 := by decide +kernel
private theorem r2_12m000z2 : projection projectTab 18 r2_12m000=0 := by decide +kernel
private theorem r2_12m000z3 : projection projectTab 25 r2_12m000=0 := by decide +kernel
private theorem r2_12m000z4 : projection projectTab 32 r2_12m000=0 := by decide +kernel
private theorem r2_12m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_12m000=0 := by
  apply bucket_cert u h 4 r2_12m000 r2_12m000shape
  intro j
  fin_cases j
  · exact r2_12m000z0
  · exact r2_12m000z1
  · exact r2_12m000z2
  · exact r2_12m000z3
  · exact r2_12m000z4
private def r2_12m001 := bucket (0,0,1) r2_12input
private theorem r2_12m001shape : ∀ t∈r2_12m001, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_12m001z0 : projection projectTab 6 r2_12m001=0 := by decide +kernel
private theorem r2_12m001z1 : projection projectTab 13 r2_12m001=0 := by decide +kernel
private theorem r2_12m001z2 : projection projectTab 20 r2_12m001=0 := by decide +kernel
private theorem r2_12m001z3 : projection projectTab 27 r2_12m001=0 := by decide +kernel
private theorem r2_12m001z4 : projection projectTab 34 r2_12m001=0 := by decide +kernel
private theorem r2_12m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_12m001=0 := by
  apply bucket_cert u h 6 r2_12m001 r2_12m001shape
  intro j
  fin_cases j
  · exact r2_12m001z0
  · exact r2_12m001z1
  · exact r2_12m001z2
  · exact r2_12m001z3
  · exact r2_12m001z4
private def r2_12m020 := bucket (0,2,0) r2_12input
private theorem r2_12m020shape : ∀ t∈r2_12m020, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_12m020z0 : projection projectTab 3 r2_12m020=0 := by decide +kernel
private theorem r2_12m020z1 : projection projectTab 10 r2_12m020=0 := by decide +kernel
private theorem r2_12m020z2 : projection projectTab 17 r2_12m020=0 := by decide +kernel
private theorem r2_12m020z3 : projection projectTab 24 r2_12m020=0 := by decide +kernel
private theorem r2_12m020z4 : projection projectTab 31 r2_12m020=0 := by decide +kernel
private theorem r2_12m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_12m020=0 := by
  apply bucket_cert u h 3 r2_12m020 r2_12m020shape
  intro j
  fin_cases j
  · exact r2_12m020z0
  · exact r2_12m020z1
  · exact r2_12m020z2
  · exact r2_12m020z3
  · exact r2_12m020z4
private def r2_12m110 := bucket (1,1,0) r2_12input
private theorem r2_12m110shape : ∀ t∈r2_12m110, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_12m110z0 : projection projectTab 2 r2_12m110=0 := by decide +kernel
private theorem r2_12m110z1 : projection projectTab 9 r2_12m110=0 := by decide +kernel
private theorem r2_12m110z2 : projection projectTab 16 r2_12m110=0 := by decide +kernel
private theorem r2_12m110z3 : projection projectTab 23 r2_12m110=0 := by decide +kernel
private theorem r2_12m110z4 : projection projectTab 30 r2_12m110=0 := by decide +kernel
private theorem r2_12m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_12m110=0 := by
  apply bucket_cert u h 2 r2_12m110 r2_12m110shape
  intro j
  fin_cases j
  · exact r2_12m110z0
  · exact r2_12m110z1
  · exact r2_12m110z2
  · exact r2_12m110z3
  · exact r2_12m110z4
private def r2_12m200 := bucket (2,0,0) r2_12input
private theorem r2_12m200shape : ∀ t∈r2_12m200, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_12m200z0 : projection projectTab 1 r2_12m200=0 := by decide +kernel
private theorem r2_12m200z1 : projection projectTab 8 r2_12m200=0 := by decide +kernel
private theorem r2_12m200z2 : projection projectTab 15 r2_12m200=0 := by decide +kernel
private theorem r2_12m200z3 : projection projectTab 22 r2_12m200=0 := by decide +kernel
private theorem r2_12m200z4 : projection projectTab 29 r2_12m200=0 := by decide +kernel
private theorem r2_12m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_12m200=0 := by
  apply bucket_cert u h 1 r2_12m200 r2_12m200shape
  intro j
  fin_cases j
  · exact r2_12m200z0
  · exact r2_12m200z1
  · exact r2_12m200z2
  · exact r2_12m200z3
  · exact r2_12m200z4
private def r2_12set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_12covers : ∀ t∈r2_12input, t.1∈r2_12set := by decide +kernel
theorem r2_12scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 12=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_12set r2_12covers
  intro t ht
  simp only [r2_12set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_12m000value u (published_root u H)
  · exact r2_12m001value u (published_root u H)
  · exact r2_12m020value u (published_root u H)
  · exact r2_12m110value u (published_root u H)
  · exact r2_12m200value u (published_root u H)
theorem candRow2_12 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 12=0 := by
  have e:=r2_12scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_13input := discrepancy 2 13 []
private def r2_13m000 := bucket (0,0,0) r2_13input
private theorem r2_13m000shape : ∀ t∈r2_13m000, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_13m000z0 : projection projectTab 3 r2_13m000=0 := by decide +kernel
private theorem r2_13m000z1 : projection projectTab 10 r2_13m000=0 := by decide +kernel
private theorem r2_13m000z2 : projection projectTab 17 r2_13m000=0 := by decide +kernel
private theorem r2_13m000z3 : projection projectTab 24 r2_13m000=0 := by decide +kernel
private theorem r2_13m000z4 : projection projectTab 31 r2_13m000=0 := by decide +kernel
private theorem r2_13m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_13m000=0 := by
  apply bucket_cert u h 3 r2_13m000 r2_13m000shape
  intro j
  fin_cases j
  · exact r2_13m000z0
  · exact r2_13m000z1
  · exact r2_13m000z2
  · exact r2_13m000z3
  · exact r2_13m000z4
private def r2_13m001 := bucket (0,0,1) r2_13input
private theorem r2_13m001shape : ∀ t∈r2_13m001, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_13m001z0 : projection projectTab 5 r2_13m001=0 := by decide +kernel
private theorem r2_13m001z1 : projection projectTab 12 r2_13m001=0 := by decide +kernel
private theorem r2_13m001z2 : projection projectTab 19 r2_13m001=0 := by decide +kernel
private theorem r2_13m001z3 : projection projectTab 26 r2_13m001=0 := by decide +kernel
private theorem r2_13m001z4 : projection projectTab 33 r2_13m001=0 := by decide +kernel
private theorem r2_13m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_13m001=0 := by
  apply bucket_cert u h 5 r2_13m001 r2_13m001shape
  intro j
  fin_cases j
  · exact r2_13m001z0
  · exact r2_13m001z1
  · exact r2_13m001z2
  · exact r2_13m001z3
  · exact r2_13m001z4
private def r2_13m020 := bucket (0,2,0) r2_13input
private theorem r2_13m020shape : ∀ t∈r2_13m020, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_13m020z0 : projection projectTab 2 r2_13m020=0 := by decide +kernel
private theorem r2_13m020z1 : projection projectTab 9 r2_13m020=0 := by decide +kernel
private theorem r2_13m020z2 : projection projectTab 16 r2_13m020=0 := by decide +kernel
private theorem r2_13m020z3 : projection projectTab 23 r2_13m020=0 := by decide +kernel
private theorem r2_13m020z4 : projection projectTab 30 r2_13m020=0 := by decide +kernel
private theorem r2_13m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_13m020=0 := by
  apply bucket_cert u h 2 r2_13m020 r2_13m020shape
  intro j
  fin_cases j
  · exact r2_13m020z0
  · exact r2_13m020z1
  · exact r2_13m020z2
  · exact r2_13m020z3
  · exact r2_13m020z4
private def r2_13m110 := bucket (1,1,0) r2_13input
private theorem r2_13m110shape : ∀ t∈r2_13m110, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_13m110z0 : projection projectTab 1 r2_13m110=0 := by decide +kernel
private theorem r2_13m110z1 : projection projectTab 8 r2_13m110=0 := by decide +kernel
private theorem r2_13m110z2 : projection projectTab 15 r2_13m110=0 := by decide +kernel
private theorem r2_13m110z3 : projection projectTab 22 r2_13m110=0 := by decide +kernel
private theorem r2_13m110z4 : projection projectTab 29 r2_13m110=0 := by decide +kernel
private theorem r2_13m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_13m110=0 := by
  apply bucket_cert u h 1 r2_13m110 r2_13m110shape
  intro j
  fin_cases j
  · exact r2_13m110z0
  · exact r2_13m110z1
  · exact r2_13m110z2
  · exact r2_13m110z3
  · exact r2_13m110z4
private def r2_13m200 := bucket (2,0,0) r2_13input
private theorem r2_13m200shape : ∀ t∈r2_13m200, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_13m200z0 : projection projectTab 0 r2_13m200=0 := by decide +kernel
private theorem r2_13m200z1 : projection projectTab 7 r2_13m200=0 := by decide +kernel
private theorem r2_13m200z2 : projection projectTab 14 r2_13m200=0 := by decide +kernel
private theorem r2_13m200z3 : projection projectTab 21 r2_13m200=0 := by decide +kernel
private theorem r2_13m200z4 : projection projectTab 28 r2_13m200=0 := by decide +kernel
private theorem r2_13m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_13m200=0 := by
  apply bucket_cert u h 0 r2_13m200 r2_13m200shape
  intro j
  fin_cases j
  · exact r2_13m200z0
  · exact r2_13m200z1
  · exact r2_13m200z2
  · exact r2_13m200z3
  · exact r2_13m200z4
private def r2_13set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_13covers : ∀ t∈r2_13input, t.1∈r2_13set := by decide +kernel
theorem r2_13scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 13=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_13set r2_13covers
  intro t ht
  simp only [r2_13set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_13m000value u (published_root u H)
  · exact r2_13m001value u (published_root u H)
  · exact r2_13m020value u (published_root u H)
  · exact r2_13m110value u (published_root u H)
  · exact r2_13m200value u (published_root u H)
theorem candRow2_13 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 13=0 := by
  have e:=r2_13scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_14input := discrepancy 2 14 []
private def r2_14m000 := bucket (0,0,0) r2_14input
private theorem r2_14m000shape : ∀ t∈r2_14m000, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_14m000z0 : projection projectTab 2 r2_14m000=0 := by decide +kernel
private theorem r2_14m000z1 : projection projectTab 9 r2_14m000=0 := by decide +kernel
private theorem r2_14m000z2 : projection projectTab 16 r2_14m000=0 := by decide +kernel
private theorem r2_14m000z3 : projection projectTab 23 r2_14m000=0 := by decide +kernel
private theorem r2_14m000z4 : projection projectTab 30 r2_14m000=0 := by decide +kernel
private theorem r2_14m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_14m000=0 := by
  apply bucket_cert u h 2 r2_14m000 r2_14m000shape
  intro j
  fin_cases j
  · exact r2_14m000z0
  · exact r2_14m000z1
  · exact r2_14m000z2
  · exact r2_14m000z3
  · exact r2_14m000z4
private def r2_14m001 := bucket (0,0,1) r2_14input
private theorem r2_14m001shape : ∀ t∈r2_14m001, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_14m001z0 : projection projectTab 4 r2_14m001=0 := by decide +kernel
private theorem r2_14m001z1 : projection projectTab 11 r2_14m001=0 := by decide +kernel
private theorem r2_14m001z2 : projection projectTab 18 r2_14m001=0 := by decide +kernel
private theorem r2_14m001z3 : projection projectTab 25 r2_14m001=0 := by decide +kernel
private theorem r2_14m001z4 : projection projectTab 32 r2_14m001=0 := by decide +kernel
private theorem r2_14m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_14m001=0 := by
  apply bucket_cert u h 4 r2_14m001 r2_14m001shape
  intro j
  fin_cases j
  · exact r2_14m001z0
  · exact r2_14m001z1
  · exact r2_14m001z2
  · exact r2_14m001z3
  · exact r2_14m001z4
private def r2_14m020 := bucket (0,2,0) r2_14input
private theorem r2_14m020shape : ∀ t∈r2_14m020, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_14m020z0 : projection projectTab 1 r2_14m020=0 := by decide +kernel
private theorem r2_14m020z1 : projection projectTab 8 r2_14m020=0 := by decide +kernel
private theorem r2_14m020z2 : projection projectTab 15 r2_14m020=0 := by decide +kernel
private theorem r2_14m020z3 : projection projectTab 22 r2_14m020=0 := by decide +kernel
private theorem r2_14m020z4 : projection projectTab 29 r2_14m020=0 := by decide +kernel
private theorem r2_14m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_14m020=0 := by
  apply bucket_cert u h 1 r2_14m020 r2_14m020shape
  intro j
  fin_cases j
  · exact r2_14m020z0
  · exact r2_14m020z1
  · exact r2_14m020z2
  · exact r2_14m020z3
  · exact r2_14m020z4
private def r2_14m110 := bucket (1,1,0) r2_14input
private theorem r2_14m110shape : ∀ t∈r2_14m110, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_14m110z0 : projection projectTab 0 r2_14m110=0 := by decide +kernel
private theorem r2_14m110z1 : projection projectTab 7 r2_14m110=0 := by decide +kernel
private theorem r2_14m110z2 : projection projectTab 14 r2_14m110=0 := by decide +kernel
private theorem r2_14m110z3 : projection projectTab 21 r2_14m110=0 := by decide +kernel
private theorem r2_14m110z4 : projection projectTab 28 r2_14m110=0 := by decide +kernel
private theorem r2_14m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_14m110=0 := by
  apply bucket_cert u h 0 r2_14m110 r2_14m110shape
  intro j
  fin_cases j
  · exact r2_14m110z0
  · exact r2_14m110z1
  · exact r2_14m110z2
  · exact r2_14m110z3
  · exact r2_14m110z4
private def r2_14m200 := bucket (2,0,0) r2_14input
private theorem r2_14m200shape : ∀ t∈r2_14m200, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_14m200z0 : projection projectTab 6 r2_14m200=0 := by decide +kernel
private theorem r2_14m200z1 : projection projectTab 13 r2_14m200=0 := by decide +kernel
private theorem r2_14m200z2 : projection projectTab 20 r2_14m200=0 := by decide +kernel
private theorem r2_14m200z3 : projection projectTab 27 r2_14m200=0 := by decide +kernel
private theorem r2_14m200z4 : projection projectTab 34 r2_14m200=0 := by decide +kernel
private theorem r2_14m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_14m200=0 := by
  apply bucket_cert u h 6 r2_14m200 r2_14m200shape
  intro j
  fin_cases j
  · exact r2_14m200z0
  · exact r2_14m200z1
  · exact r2_14m200z2
  · exact r2_14m200z3
  · exact r2_14m200z4
private def r2_14set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_14covers : ∀ t∈r2_14input, t.1∈r2_14set := by decide +kernel
theorem r2_14scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 14=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_14set r2_14covers
  intro t ht
  simp only [r2_14set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_14m000value u (published_root u H)
  · exact r2_14m001value u (published_root u H)
  · exact r2_14m020value u (published_root u H)
  · exact r2_14m110value u (published_root u H)
  · exact r2_14m200value u (published_root u H)
theorem candRow2_14 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 14=0 := by
  have e:=r2_14scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_15input := discrepancy 2 15 []
private def r2_15m000 := bucket (0,0,0) r2_15input
private theorem r2_15m000shape : ∀ t∈r2_15m000, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_15m000z0 : projection projectTab 1 r2_15m000=0 := by decide +kernel
private theorem r2_15m000z1 : projection projectTab 8 r2_15m000=0 := by decide +kernel
private theorem r2_15m000z2 : projection projectTab 15 r2_15m000=0 := by decide +kernel
private theorem r2_15m000z3 : projection projectTab 22 r2_15m000=0 := by decide +kernel
private theorem r2_15m000z4 : projection projectTab 29 r2_15m000=0 := by decide +kernel
private theorem r2_15m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_15m000=0 := by
  apply bucket_cert u h 1 r2_15m000 r2_15m000shape
  intro j
  fin_cases j
  · exact r2_15m000z0
  · exact r2_15m000z1
  · exact r2_15m000z2
  · exact r2_15m000z3
  · exact r2_15m000z4
private def r2_15m001 := bucket (0,0,1) r2_15input
private theorem r2_15m001shape : ∀ t∈r2_15m001, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_15m001z0 : projection projectTab 3 r2_15m001=0 := by decide +kernel
private theorem r2_15m001z1 : projection projectTab 10 r2_15m001=0 := by decide +kernel
private theorem r2_15m001z2 : projection projectTab 17 r2_15m001=0 := by decide +kernel
private theorem r2_15m001z3 : projection projectTab 24 r2_15m001=0 := by decide +kernel
private theorem r2_15m001z4 : projection projectTab 31 r2_15m001=0 := by decide +kernel
private theorem r2_15m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_15m001=0 := by
  apply bucket_cert u h 3 r2_15m001 r2_15m001shape
  intro j
  fin_cases j
  · exact r2_15m001z0
  · exact r2_15m001z1
  · exact r2_15m001z2
  · exact r2_15m001z3
  · exact r2_15m001z4
private def r2_15m020 := bucket (0,2,0) r2_15input
private theorem r2_15m020shape : ∀ t∈r2_15m020, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_15m020z0 : projection projectTab 0 r2_15m020=0 := by decide +kernel
private theorem r2_15m020z1 : projection projectTab 7 r2_15m020=0 := by decide +kernel
private theorem r2_15m020z2 : projection projectTab 14 r2_15m020=0 := by decide +kernel
private theorem r2_15m020z3 : projection projectTab 21 r2_15m020=0 := by decide +kernel
private theorem r2_15m020z4 : projection projectTab 28 r2_15m020=0 := by decide +kernel
private theorem r2_15m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_15m020=0 := by
  apply bucket_cert u h 0 r2_15m020 r2_15m020shape
  intro j
  fin_cases j
  · exact r2_15m020z0
  · exact r2_15m020z1
  · exact r2_15m020z2
  · exact r2_15m020z3
  · exact r2_15m020z4
private def r2_15m110 := bucket (1,1,0) r2_15input
private theorem r2_15m110shape : ∀ t∈r2_15m110, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_15m110z0 : projection projectTab 6 r2_15m110=0 := by decide +kernel
private theorem r2_15m110z1 : projection projectTab 13 r2_15m110=0 := by decide +kernel
private theorem r2_15m110z2 : projection projectTab 20 r2_15m110=0 := by decide +kernel
private theorem r2_15m110z3 : projection projectTab 27 r2_15m110=0 := by decide +kernel
private theorem r2_15m110z4 : projection projectTab 34 r2_15m110=0 := by decide +kernel
private theorem r2_15m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_15m110=0 := by
  apply bucket_cert u h 6 r2_15m110 r2_15m110shape
  intro j
  fin_cases j
  · exact r2_15m110z0
  · exact r2_15m110z1
  · exact r2_15m110z2
  · exact r2_15m110z3
  · exact r2_15m110z4
private def r2_15m200 := bucket (2,0,0) r2_15input
private theorem r2_15m200shape : ∀ t∈r2_15m200, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_15m200z0 : projection projectTab 5 r2_15m200=0 := by decide +kernel
private theorem r2_15m200z1 : projection projectTab 12 r2_15m200=0 := by decide +kernel
private theorem r2_15m200z2 : projection projectTab 19 r2_15m200=0 := by decide +kernel
private theorem r2_15m200z3 : projection projectTab 26 r2_15m200=0 := by decide +kernel
private theorem r2_15m200z4 : projection projectTab 33 r2_15m200=0 := by decide +kernel
private theorem r2_15m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_15m200=0 := by
  apply bucket_cert u h 5 r2_15m200 r2_15m200shape
  intro j
  fin_cases j
  · exact r2_15m200z0
  · exact r2_15m200z1
  · exact r2_15m200z2
  · exact r2_15m200z3
  · exact r2_15m200z4
private def r2_15set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_15covers : ∀ t∈r2_15input, t.1∈r2_15set := by decide +kernel
theorem r2_15scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 15=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_15set r2_15covers
  intro t ht
  simp only [r2_15set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_15m000value u (published_root u H)
  · exact r2_15m001value u (published_root u H)
  · exact r2_15m020value u (published_root u H)
  · exact r2_15m110value u (published_root u H)
  · exact r2_15m200value u (published_root u H)
theorem candRow2_15 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 15=0 := by
  have e:=r2_15scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
