import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r2_16input := discrepancy 2 16 []
private def r2_16m000 := bucket (0,0,0) r2_16input
private theorem r2_16m000shape : ∀ t∈r2_16m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_16m000z0 : projection projectTab 0 r2_16m000=0 := by decide +kernel
private theorem r2_16m000z1 : projection projectTab 7 r2_16m000=0 := by decide +kernel
private theorem r2_16m000z2 : projection projectTab 14 r2_16m000=0 := by decide +kernel
private theorem r2_16m000z3 : projection projectTab 21 r2_16m000=0 := by decide +kernel
private theorem r2_16m000z4 : projection projectTab 28 r2_16m000=0 := by decide +kernel
private theorem r2_16m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_16m000=0 := by
  apply bucket_cert u h 0 r2_16m000 r2_16m000shape
  intro j
  fin_cases j
  · exact r2_16m000z0
  · exact r2_16m000z1
  · exact r2_16m000z2
  · exact r2_16m000z3
  · exact r2_16m000z4
private def r2_16m001 := bucket (0,0,1) r2_16input
private theorem r2_16m001shape : ∀ t∈r2_16m001, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_16m001z0 : projection projectTab 2 r2_16m001=0 := by decide +kernel
private theorem r2_16m001z1 : projection projectTab 9 r2_16m001=0 := by decide +kernel
private theorem r2_16m001z2 : projection projectTab 16 r2_16m001=0 := by decide +kernel
private theorem r2_16m001z3 : projection projectTab 23 r2_16m001=0 := by decide +kernel
private theorem r2_16m001z4 : projection projectTab 30 r2_16m001=0 := by decide +kernel
private theorem r2_16m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_16m001=0 := by
  apply bucket_cert u h 2 r2_16m001 r2_16m001shape
  intro j
  fin_cases j
  · exact r2_16m001z0
  · exact r2_16m001z1
  · exact r2_16m001z2
  · exact r2_16m001z3
  · exact r2_16m001z4
private def r2_16m020 := bucket (0,2,0) r2_16input
private theorem r2_16m020shape : ∀ t∈r2_16m020, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_16m020z0 : projection projectTab 6 r2_16m020=0 := by decide +kernel
private theorem r2_16m020z1 : projection projectTab 13 r2_16m020=0 := by decide +kernel
private theorem r2_16m020z2 : projection projectTab 20 r2_16m020=0 := by decide +kernel
private theorem r2_16m020z3 : projection projectTab 27 r2_16m020=0 := by decide +kernel
private theorem r2_16m020z4 : projection projectTab 34 r2_16m020=0 := by decide +kernel
private theorem r2_16m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_16m020=0 := by
  apply bucket_cert u h 6 r2_16m020 r2_16m020shape
  intro j
  fin_cases j
  · exact r2_16m020z0
  · exact r2_16m020z1
  · exact r2_16m020z2
  · exact r2_16m020z3
  · exact r2_16m020z4
private def r2_16m110 := bucket (1,1,0) r2_16input
private theorem r2_16m110shape : ∀ t∈r2_16m110, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_16m110z0 : projection projectTab 5 r2_16m110=0 := by decide +kernel
private theorem r2_16m110z1 : projection projectTab 12 r2_16m110=0 := by decide +kernel
private theorem r2_16m110z2 : projection projectTab 19 r2_16m110=0 := by decide +kernel
private theorem r2_16m110z3 : projection projectTab 26 r2_16m110=0 := by decide +kernel
private theorem r2_16m110z4 : projection projectTab 33 r2_16m110=0 := by decide +kernel
private theorem r2_16m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_16m110=0 := by
  apply bucket_cert u h 5 r2_16m110 r2_16m110shape
  intro j
  fin_cases j
  · exact r2_16m110z0
  · exact r2_16m110z1
  · exact r2_16m110z2
  · exact r2_16m110z3
  · exact r2_16m110z4
private def r2_16m200 := bucket (2,0,0) r2_16input
private theorem r2_16m200shape : ∀ t∈r2_16m200, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_16m200z0 : projection projectTab 4 r2_16m200=0 := by decide +kernel
private theorem r2_16m200z1 : projection projectTab 11 r2_16m200=0 := by decide +kernel
private theorem r2_16m200z2 : projection projectTab 18 r2_16m200=0 := by decide +kernel
private theorem r2_16m200z3 : projection projectTab 25 r2_16m200=0 := by decide +kernel
private theorem r2_16m200z4 : projection projectTab 32 r2_16m200=0 := by decide +kernel
private theorem r2_16m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_16m200=0 := by
  apply bucket_cert u h 4 r2_16m200 r2_16m200shape
  intro j
  fin_cases j
  · exact r2_16m200z0
  · exact r2_16m200z1
  · exact r2_16m200z2
  · exact r2_16m200z3
  · exact r2_16m200z4
private def r2_16set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_16covers : ∀ t∈r2_16input, t.1∈r2_16set := by decide +kernel
theorem r2_16scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 16=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_16set r2_16covers
  intro t ht
  simp only [r2_16set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_16m000value u (published_root u H)
  · exact r2_16m001value u (published_root u H)
  · exact r2_16m020value u (published_root u H)
  · exact r2_16m110value u (published_root u H)
  · exact r2_16m200value u (published_root u H)
theorem candRow2_16 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 16=0 := by
  have e:=r2_16scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_17input := discrepancy 2 17 []
private def r2_17m000 := bucket (0,0,0) r2_17input
private theorem r2_17m000shape : ∀ t∈r2_17m000, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_17m000z0 : projection projectTab 6 r2_17m000=0 := by decide +kernel
private theorem r2_17m000z1 : projection projectTab 13 r2_17m000=0 := by decide +kernel
private theorem r2_17m000z2 : projection projectTab 20 r2_17m000=0 := by decide +kernel
private theorem r2_17m000z3 : projection projectTab 27 r2_17m000=0 := by decide +kernel
private theorem r2_17m000z4 : projection projectTab 34 r2_17m000=0 := by decide +kernel
private theorem r2_17m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_17m000=0 := by
  apply bucket_cert u h 6 r2_17m000 r2_17m000shape
  intro j
  fin_cases j
  · exact r2_17m000z0
  · exact r2_17m000z1
  · exact r2_17m000z2
  · exact r2_17m000z3
  · exact r2_17m000z4
private def r2_17m001 := bucket (0,0,1) r2_17input
private theorem r2_17m001shape : ∀ t∈r2_17m001, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_17m001z0 : projection projectTab 1 r2_17m001=0 := by decide +kernel
private theorem r2_17m001z1 : projection projectTab 8 r2_17m001=0 := by decide +kernel
private theorem r2_17m001z2 : projection projectTab 15 r2_17m001=0 := by decide +kernel
private theorem r2_17m001z3 : projection projectTab 22 r2_17m001=0 := by decide +kernel
private theorem r2_17m001z4 : projection projectTab 29 r2_17m001=0 := by decide +kernel
private theorem r2_17m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_17m001=0 := by
  apply bucket_cert u h 1 r2_17m001 r2_17m001shape
  intro j
  fin_cases j
  · exact r2_17m001z0
  · exact r2_17m001z1
  · exact r2_17m001z2
  · exact r2_17m001z3
  · exact r2_17m001z4
private def r2_17m020 := bucket (0,2,0) r2_17input
private theorem r2_17m020shape : ∀ t∈r2_17m020, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_17m020z0 : projection projectTab 5 r2_17m020=0 := by decide +kernel
private theorem r2_17m020z1 : projection projectTab 12 r2_17m020=0 := by decide +kernel
private theorem r2_17m020z2 : projection projectTab 19 r2_17m020=0 := by decide +kernel
private theorem r2_17m020z3 : projection projectTab 26 r2_17m020=0 := by decide +kernel
private theorem r2_17m020z4 : projection projectTab 33 r2_17m020=0 := by decide +kernel
private theorem r2_17m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_17m020=0 := by
  apply bucket_cert u h 5 r2_17m020 r2_17m020shape
  intro j
  fin_cases j
  · exact r2_17m020z0
  · exact r2_17m020z1
  · exact r2_17m020z2
  · exact r2_17m020z3
  · exact r2_17m020z4
private def r2_17m110 := bucket (1,1,0) r2_17input
private theorem r2_17m110shape : ∀ t∈r2_17m110, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_17m110z0 : projection projectTab 4 r2_17m110=0 := by decide +kernel
private theorem r2_17m110z1 : projection projectTab 11 r2_17m110=0 := by decide +kernel
private theorem r2_17m110z2 : projection projectTab 18 r2_17m110=0 := by decide +kernel
private theorem r2_17m110z3 : projection projectTab 25 r2_17m110=0 := by decide +kernel
private theorem r2_17m110z4 : projection projectTab 32 r2_17m110=0 := by decide +kernel
private theorem r2_17m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_17m110=0 := by
  apply bucket_cert u h 4 r2_17m110 r2_17m110shape
  intro j
  fin_cases j
  · exact r2_17m110z0
  · exact r2_17m110z1
  · exact r2_17m110z2
  · exact r2_17m110z3
  · exact r2_17m110z4
private def r2_17m200 := bucket (2,0,0) r2_17input
private theorem r2_17m200shape : ∀ t∈r2_17m200, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_17m200z0 : projection projectTab 3 r2_17m200=0 := by decide +kernel
private theorem r2_17m200z1 : projection projectTab 10 r2_17m200=0 := by decide +kernel
private theorem r2_17m200z2 : projection projectTab 17 r2_17m200=0 := by decide +kernel
private theorem r2_17m200z3 : projection projectTab 24 r2_17m200=0 := by decide +kernel
private theorem r2_17m200z4 : projection projectTab 31 r2_17m200=0 := by decide +kernel
private theorem r2_17m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_17m200=0 := by
  apply bucket_cert u h 3 r2_17m200 r2_17m200shape
  intro j
  fin_cases j
  · exact r2_17m200z0
  · exact r2_17m200z1
  · exact r2_17m200z2
  · exact r2_17m200z3
  · exact r2_17m200z4
private def r2_17set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_17covers : ∀ t∈r2_17input, t.1∈r2_17set := by decide +kernel
theorem r2_17scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 17=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_17set r2_17covers
  intro t ht
  simp only [r2_17set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_17m000value u (published_root u H)
  · exact r2_17m001value u (published_root u H)
  · exact r2_17m020value u (published_root u H)
  · exact r2_17m110value u (published_root u H)
  · exact r2_17m200value u (published_root u H)
theorem candRow2_17 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 17=0 := by
  have e:=r2_17scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_18input := discrepancy 2 18 []
private def r2_18m000 := bucket (0,0,0) r2_18input
private theorem r2_18m000shape : ∀ t∈r2_18m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_18m000z0 : projection projectTab 5 r2_18m000=0 := by decide +kernel
private theorem r2_18m000z1 : projection projectTab 12 r2_18m000=0 := by decide +kernel
private theorem r2_18m000z2 : projection projectTab 19 r2_18m000=0 := by decide +kernel
private theorem r2_18m000z3 : projection projectTab 26 r2_18m000=0 := by decide +kernel
private theorem r2_18m000z4 : projection projectTab 33 r2_18m000=0 := by decide +kernel
private theorem r2_18m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_18m000=0 := by
  apply bucket_cert u h 5 r2_18m000 r2_18m000shape
  intro j
  fin_cases j
  · exact r2_18m000z0
  · exact r2_18m000z1
  · exact r2_18m000z2
  · exact r2_18m000z3
  · exact r2_18m000z4
private def r2_18m001 := bucket (0,0,1) r2_18input
private theorem r2_18m001shape : ∀ t∈r2_18m001, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_18m001z0 : projection projectTab 0 r2_18m001=0 := by decide +kernel
private theorem r2_18m001z1 : projection projectTab 7 r2_18m001=0 := by decide +kernel
private theorem r2_18m001z2 : projection projectTab 14 r2_18m001=0 := by decide +kernel
private theorem r2_18m001z3 : projection projectTab 21 r2_18m001=0 := by decide +kernel
private theorem r2_18m001z4 : projection projectTab 28 r2_18m001=0 := by decide +kernel
private theorem r2_18m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_18m001=0 := by
  apply bucket_cert u h 0 r2_18m001 r2_18m001shape
  intro j
  fin_cases j
  · exact r2_18m001z0
  · exact r2_18m001z1
  · exact r2_18m001z2
  · exact r2_18m001z3
  · exact r2_18m001z4
private def r2_18m020 := bucket (0,2,0) r2_18input
private theorem r2_18m020shape : ∀ t∈r2_18m020, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_18m020z0 : projection projectTab 4 r2_18m020=0 := by decide +kernel
private theorem r2_18m020z1 : projection projectTab 11 r2_18m020=0 := by decide +kernel
private theorem r2_18m020z2 : projection projectTab 18 r2_18m020=0 := by decide +kernel
private theorem r2_18m020z3 : projection projectTab 25 r2_18m020=0 := by decide +kernel
private theorem r2_18m020z4 : projection projectTab 32 r2_18m020=0 := by decide +kernel
private theorem r2_18m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_18m020=0 := by
  apply bucket_cert u h 4 r2_18m020 r2_18m020shape
  intro j
  fin_cases j
  · exact r2_18m020z0
  · exact r2_18m020z1
  · exact r2_18m020z2
  · exact r2_18m020z3
  · exact r2_18m020z4
private def r2_18m110 := bucket (1,1,0) r2_18input
private theorem r2_18m110shape : ∀ t∈r2_18m110, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_18m110z0 : projection projectTab 3 r2_18m110=0 := by decide +kernel
private theorem r2_18m110z1 : projection projectTab 10 r2_18m110=0 := by decide +kernel
private theorem r2_18m110z2 : projection projectTab 17 r2_18m110=0 := by decide +kernel
private theorem r2_18m110z3 : projection projectTab 24 r2_18m110=0 := by decide +kernel
private theorem r2_18m110z4 : projection projectTab 31 r2_18m110=0 := by decide +kernel
private theorem r2_18m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_18m110=0 := by
  apply bucket_cert u h 3 r2_18m110 r2_18m110shape
  intro j
  fin_cases j
  · exact r2_18m110z0
  · exact r2_18m110z1
  · exact r2_18m110z2
  · exact r2_18m110z3
  · exact r2_18m110z4
private def r2_18set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0)}
private theorem r2_18covers : ∀ t∈r2_18input, t.1∈r2_18set := by decide +kernel
theorem r2_18scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 18=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_18set r2_18covers
  intro t ht
  simp only [r2_18set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact r2_18m000value u (published_root u H)
  · exact r2_18m001value u (published_root u H)
  · exact r2_18m020value u (published_root u H)
  · exact r2_18m110value u (published_root u H)
theorem candRow2_18 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 18=0 := by
  have e:=r2_18scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_19input := discrepancy 2 19 []
private def r2_19m000 := bucket (0,0,0) r2_19input
private theorem r2_19m000shape : ∀ t∈r2_19m000, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_19m000z0 : projection projectTab 4 r2_19m000=0 := by decide +kernel
private theorem r2_19m000z1 : projection projectTab 11 r2_19m000=0 := by decide +kernel
private theorem r2_19m000z2 : projection projectTab 18 r2_19m000=0 := by decide +kernel
private theorem r2_19m000z3 : projection projectTab 25 r2_19m000=0 := by decide +kernel
private theorem r2_19m000z4 : projection projectTab 32 r2_19m000=0 := by decide +kernel
private theorem r2_19m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_19m000=0 := by
  apply bucket_cert u h 4 r2_19m000 r2_19m000shape
  intro j
  fin_cases j
  · exact r2_19m000z0
  · exact r2_19m000z1
  · exact r2_19m000z2
  · exact r2_19m000z3
  · exact r2_19m000z4
private def r2_19m020 := bucket (0,2,0) r2_19input
private theorem r2_19m020shape : ∀ t∈r2_19m020, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_19m020z0 : projection projectTab 3 r2_19m020=0 := by decide +kernel
private theorem r2_19m020z1 : projection projectTab 10 r2_19m020=0 := by decide +kernel
private theorem r2_19m020z2 : projection projectTab 17 r2_19m020=0 := by decide +kernel
private theorem r2_19m020z3 : projection projectTab 24 r2_19m020=0 := by decide +kernel
private theorem r2_19m020z4 : projection projectTab 31 r2_19m020=0 := by decide +kernel
private theorem r2_19m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_19m020=0 := by
  apply bucket_cert u h 3 r2_19m020 r2_19m020shape
  intro j
  fin_cases j
  · exact r2_19m020z0
  · exact r2_19m020z1
  · exact r2_19m020z2
  · exact r2_19m020z3
  · exact r2_19m020z4
private def r2_19set : Finset PM := {(0,0,0),(0,2,0)}
private theorem r2_19covers : ∀ t∈r2_19input, t.1∈r2_19set := by decide +kernel
theorem r2_19scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 19=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_19set r2_19covers
  intro t ht
  simp only [r2_19set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r2_19m000value u (published_root u H)
  · exact r2_19m020value u (published_root u H)
theorem candRow2_19 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 19=0 := by
  have e:=r2_19scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
