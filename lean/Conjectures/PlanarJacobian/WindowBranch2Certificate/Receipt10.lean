import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r2_8input := discrepancy 2 8 []
private def r2_8m000 := bucket (0,0,0) r2_8input
private theorem r2_8m000shape : ∀ t∈r2_8m000, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_8m000z0 : projection projectTab 1 r2_8m000=0 := by decide +kernel
private theorem r2_8m000z1 : projection projectTab 8 r2_8m000=0 := by decide +kernel
private theorem r2_8m000z2 : projection projectTab 15 r2_8m000=0 := by decide +kernel
private theorem r2_8m000z3 : projection projectTab 22 r2_8m000=0 := by decide +kernel
private theorem r2_8m000z4 : projection projectTab 29 r2_8m000=0 := by decide +kernel
private theorem r2_8m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_8m000=0 := by
  apply bucket_cert u h 1 r2_8m000 r2_8m000shape
  intro j
  fin_cases j
  · exact r2_8m000z0
  · exact r2_8m000z1
  · exact r2_8m000z2
  · exact r2_8m000z3
  · exact r2_8m000z4
private def r2_8m001 := bucket (0,0,1) r2_8input
private theorem r2_8m001shape : ∀ t∈r2_8m001, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_8m001z0 : projection projectTab 3 r2_8m001=0 := by decide +kernel
private theorem r2_8m001z1 : projection projectTab 10 r2_8m001=0 := by decide +kernel
private theorem r2_8m001z2 : projection projectTab 17 r2_8m001=0 := by decide +kernel
private theorem r2_8m001z3 : projection projectTab 24 r2_8m001=0 := by decide +kernel
private theorem r2_8m001z4 : projection projectTab 31 r2_8m001=0 := by decide +kernel
private theorem r2_8m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_8m001=0 := by
  apply bucket_cert u h 3 r2_8m001 r2_8m001shape
  intro j
  fin_cases j
  · exact r2_8m001z0
  · exact r2_8m001z1
  · exact r2_8m001z2
  · exact r2_8m001z3
  · exact r2_8m001z4
private def r2_8m020 := bucket (0,2,0) r2_8input
private theorem r2_8m020shape : ∀ t∈r2_8m020, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_8m020z0 : projection projectTab 0 r2_8m020=0 := by decide +kernel
private theorem r2_8m020z1 : projection projectTab 7 r2_8m020=0 := by decide +kernel
private theorem r2_8m020z2 : projection projectTab 14 r2_8m020=0 := by decide +kernel
private theorem r2_8m020z3 : projection projectTab 21 r2_8m020=0 := by decide +kernel
private theorem r2_8m020z4 : projection projectTab 28 r2_8m020=0 := by decide +kernel
private theorem r2_8m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_8m020=0 := by
  apply bucket_cert u h 0 r2_8m020 r2_8m020shape
  intro j
  fin_cases j
  · exact r2_8m020z0
  · exact r2_8m020z1
  · exact r2_8m020z2
  · exact r2_8m020z3
  · exact r2_8m020z4
private def r2_8m110 := bucket (1,1,0) r2_8input
private theorem r2_8m110shape : ∀ t∈r2_8m110, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_8m110z0 : projection projectTab 6 r2_8m110=0 := by decide +kernel
private theorem r2_8m110z1 : projection projectTab 13 r2_8m110=0 := by decide +kernel
private theorem r2_8m110z2 : projection projectTab 20 r2_8m110=0 := by decide +kernel
private theorem r2_8m110z3 : projection projectTab 27 r2_8m110=0 := by decide +kernel
private theorem r2_8m110z4 : projection projectTab 34 r2_8m110=0 := by decide +kernel
private theorem r2_8m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_8m110=0 := by
  apply bucket_cert u h 6 r2_8m110 r2_8m110shape
  intro j
  fin_cases j
  · exact r2_8m110z0
  · exact r2_8m110z1
  · exact r2_8m110z2
  · exact r2_8m110z3
  · exact r2_8m110z4
private def r2_8m200 := bucket (2,0,0) r2_8input
private theorem r2_8m200shape : ∀ t∈r2_8m200, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_8m200z0 : projection projectTab 5 r2_8m200=0 := by decide +kernel
private theorem r2_8m200z1 : projection projectTab 12 r2_8m200=0 := by decide +kernel
private theorem r2_8m200z2 : projection projectTab 19 r2_8m200=0 := by decide +kernel
private theorem r2_8m200z3 : projection projectTab 26 r2_8m200=0 := by decide +kernel
private theorem r2_8m200z4 : projection projectTab 33 r2_8m200=0 := by decide +kernel
private theorem r2_8m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_8m200=0 := by
  apply bucket_cert u h 5 r2_8m200 r2_8m200shape
  intro j
  fin_cases j
  · exact r2_8m200z0
  · exact r2_8m200z1
  · exact r2_8m200z2
  · exact r2_8m200z3
  · exact r2_8m200z4
private def r2_8set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_8covers : ∀ t∈r2_8input, t.1∈r2_8set := by decide +kernel
theorem r2_8scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 8=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_8set r2_8covers
  intro t ht
  simp only [r2_8set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_8m000value u (published_root u H)
  · exact r2_8m001value u (published_root u H)
  · exact r2_8m020value u (published_root u H)
  · exact r2_8m110value u (published_root u H)
  · exact r2_8m200value u (published_root u H)
theorem candRow2_8 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 8=0 := by
  have e:=r2_8scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_9input := discrepancy 2 9 []
private def r2_9m000 := bucket (0,0,0) r2_9input
private theorem r2_9m000shape : ∀ t∈r2_9m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_9m000z0 : projection projectTab 0 r2_9m000=0 := by decide +kernel
private theorem r2_9m000z1 : projection projectTab 7 r2_9m000=0 := by decide +kernel
private theorem r2_9m000z2 : projection projectTab 14 r2_9m000=0 := by decide +kernel
private theorem r2_9m000z3 : projection projectTab 21 r2_9m000=0 := by decide +kernel
private theorem r2_9m000z4 : projection projectTab 28 r2_9m000=0 := by decide +kernel
private theorem r2_9m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_9m000=0 := by
  apply bucket_cert u h 0 r2_9m000 r2_9m000shape
  intro j
  fin_cases j
  · exact r2_9m000z0
  · exact r2_9m000z1
  · exact r2_9m000z2
  · exact r2_9m000z3
  · exact r2_9m000z4
private def r2_9m001 := bucket (0,0,1) r2_9input
private theorem r2_9m001shape : ∀ t∈r2_9m001, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_9m001z0 : projection projectTab 2 r2_9m001=0 := by decide +kernel
private theorem r2_9m001z1 : projection projectTab 9 r2_9m001=0 := by decide +kernel
private theorem r2_9m001z2 : projection projectTab 16 r2_9m001=0 := by decide +kernel
private theorem r2_9m001z3 : projection projectTab 23 r2_9m001=0 := by decide +kernel
private theorem r2_9m001z4 : projection projectTab 30 r2_9m001=0 := by decide +kernel
private theorem r2_9m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_9m001=0 := by
  apply bucket_cert u h 2 r2_9m001 r2_9m001shape
  intro j
  fin_cases j
  · exact r2_9m001z0
  · exact r2_9m001z1
  · exact r2_9m001z2
  · exact r2_9m001z3
  · exact r2_9m001z4
private def r2_9m020 := bucket (0,2,0) r2_9input
private theorem r2_9m020shape : ∀ t∈r2_9m020, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_9m020z0 : projection projectTab 6 r2_9m020=0 := by decide +kernel
private theorem r2_9m020z1 : projection projectTab 13 r2_9m020=0 := by decide +kernel
private theorem r2_9m020z2 : projection projectTab 20 r2_9m020=0 := by decide +kernel
private theorem r2_9m020z3 : projection projectTab 27 r2_9m020=0 := by decide +kernel
private theorem r2_9m020z4 : projection projectTab 34 r2_9m020=0 := by decide +kernel
private theorem r2_9m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_9m020=0 := by
  apply bucket_cert u h 6 r2_9m020 r2_9m020shape
  intro j
  fin_cases j
  · exact r2_9m020z0
  · exact r2_9m020z1
  · exact r2_9m020z2
  · exact r2_9m020z3
  · exact r2_9m020z4
private def r2_9m110 := bucket (1,1,0) r2_9input
private theorem r2_9m110shape : ∀ t∈r2_9m110, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_9m110z0 : projection projectTab 5 r2_9m110=0 := by decide +kernel
private theorem r2_9m110z1 : projection projectTab 12 r2_9m110=0 := by decide +kernel
private theorem r2_9m110z2 : projection projectTab 19 r2_9m110=0 := by decide +kernel
private theorem r2_9m110z3 : projection projectTab 26 r2_9m110=0 := by decide +kernel
private theorem r2_9m110z4 : projection projectTab 33 r2_9m110=0 := by decide +kernel
private theorem r2_9m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_9m110=0 := by
  apply bucket_cert u h 5 r2_9m110 r2_9m110shape
  intro j
  fin_cases j
  · exact r2_9m110z0
  · exact r2_9m110z1
  · exact r2_9m110z2
  · exact r2_9m110z3
  · exact r2_9m110z4
private def r2_9m200 := bucket (2,0,0) r2_9input
private theorem r2_9m200shape : ∀ t∈r2_9m200, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_9m200z0 : projection projectTab 4 r2_9m200=0 := by decide +kernel
private theorem r2_9m200z1 : projection projectTab 11 r2_9m200=0 := by decide +kernel
private theorem r2_9m200z2 : projection projectTab 18 r2_9m200=0 := by decide +kernel
private theorem r2_9m200z3 : projection projectTab 25 r2_9m200=0 := by decide +kernel
private theorem r2_9m200z4 : projection projectTab 32 r2_9m200=0 := by decide +kernel
private theorem r2_9m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_9m200=0 := by
  apply bucket_cert u h 4 r2_9m200 r2_9m200shape
  intro j
  fin_cases j
  · exact r2_9m200z0
  · exact r2_9m200z1
  · exact r2_9m200z2
  · exact r2_9m200z3
  · exact r2_9m200z4
private def r2_9set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_9covers : ∀ t∈r2_9input, t.1∈r2_9set := by decide +kernel
theorem r2_9scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 9=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_9set r2_9covers
  intro t ht
  simp only [r2_9set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_9m000value u (published_root u H)
  · exact r2_9m001value u (published_root u H)
  · exact r2_9m020value u (published_root u H)
  · exact r2_9m110value u (published_root u H)
  · exact r2_9m200value u (published_root u H)
theorem candRow2_9 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 9=0 := by
  have e:=r2_9scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_10input := discrepancy 2 10 []
private def r2_10m000 := bucket (0,0,0) r2_10input
private theorem r2_10m000shape : ∀ t∈r2_10m000, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_10m000z0 : projection projectTab 6 r2_10m000=0 := by decide +kernel
private theorem r2_10m000z1 : projection projectTab 13 r2_10m000=0 := by decide +kernel
private theorem r2_10m000z2 : projection projectTab 20 r2_10m000=0 := by decide +kernel
private theorem r2_10m000z3 : projection projectTab 27 r2_10m000=0 := by decide +kernel
private theorem r2_10m000z4 : projection projectTab 34 r2_10m000=0 := by decide +kernel
private theorem r2_10m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_10m000=0 := by
  apply bucket_cert u h 6 r2_10m000 r2_10m000shape
  intro j
  fin_cases j
  · exact r2_10m000z0
  · exact r2_10m000z1
  · exact r2_10m000z2
  · exact r2_10m000z3
  · exact r2_10m000z4
private def r2_10m001 := bucket (0,0,1) r2_10input
private theorem r2_10m001shape : ∀ t∈r2_10m001, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_10m001z0 : projection projectTab 1 r2_10m001=0 := by decide +kernel
private theorem r2_10m001z1 : projection projectTab 8 r2_10m001=0 := by decide +kernel
private theorem r2_10m001z2 : projection projectTab 15 r2_10m001=0 := by decide +kernel
private theorem r2_10m001z3 : projection projectTab 22 r2_10m001=0 := by decide +kernel
private theorem r2_10m001z4 : projection projectTab 29 r2_10m001=0 := by decide +kernel
private theorem r2_10m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_10m001=0 := by
  apply bucket_cert u h 1 r2_10m001 r2_10m001shape
  intro j
  fin_cases j
  · exact r2_10m001z0
  · exact r2_10m001z1
  · exact r2_10m001z2
  · exact r2_10m001z3
  · exact r2_10m001z4
private def r2_10m020 := bucket (0,2,0) r2_10input
private theorem r2_10m020shape : ∀ t∈r2_10m020, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_10m020z0 : projection projectTab 5 r2_10m020=0 := by decide +kernel
private theorem r2_10m020z1 : projection projectTab 12 r2_10m020=0 := by decide +kernel
private theorem r2_10m020z2 : projection projectTab 19 r2_10m020=0 := by decide +kernel
private theorem r2_10m020z3 : projection projectTab 26 r2_10m020=0 := by decide +kernel
private theorem r2_10m020z4 : projection projectTab 33 r2_10m020=0 := by decide +kernel
private theorem r2_10m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_10m020=0 := by
  apply bucket_cert u h 5 r2_10m020 r2_10m020shape
  intro j
  fin_cases j
  · exact r2_10m020z0
  · exact r2_10m020z1
  · exact r2_10m020z2
  · exact r2_10m020z3
  · exact r2_10m020z4
private def r2_10m110 := bucket (1,1,0) r2_10input
private theorem r2_10m110shape : ∀ t∈r2_10m110, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_10m110z0 : projection projectTab 4 r2_10m110=0 := by decide +kernel
private theorem r2_10m110z1 : projection projectTab 11 r2_10m110=0 := by decide +kernel
private theorem r2_10m110z2 : projection projectTab 18 r2_10m110=0 := by decide +kernel
private theorem r2_10m110z3 : projection projectTab 25 r2_10m110=0 := by decide +kernel
private theorem r2_10m110z4 : projection projectTab 32 r2_10m110=0 := by decide +kernel
private theorem r2_10m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_10m110=0 := by
  apply bucket_cert u h 4 r2_10m110 r2_10m110shape
  intro j
  fin_cases j
  · exact r2_10m110z0
  · exact r2_10m110z1
  · exact r2_10m110z2
  · exact r2_10m110z3
  · exact r2_10m110z4
private def r2_10m200 := bucket (2,0,0) r2_10input
private theorem r2_10m200shape : ∀ t∈r2_10m200, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_10m200z0 : projection projectTab 3 r2_10m200=0 := by decide +kernel
private theorem r2_10m200z1 : projection projectTab 10 r2_10m200=0 := by decide +kernel
private theorem r2_10m200z2 : projection projectTab 17 r2_10m200=0 := by decide +kernel
private theorem r2_10m200z3 : projection projectTab 24 r2_10m200=0 := by decide +kernel
private theorem r2_10m200z4 : projection projectTab 31 r2_10m200=0 := by decide +kernel
private theorem r2_10m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_10m200=0 := by
  apply bucket_cert u h 3 r2_10m200 r2_10m200shape
  intro j
  fin_cases j
  · exact r2_10m200z0
  · exact r2_10m200z1
  · exact r2_10m200z2
  · exact r2_10m200z3
  · exact r2_10m200z4
private def r2_10set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_10covers : ∀ t∈r2_10input, t.1∈r2_10set := by decide +kernel
theorem r2_10scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 10=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_10set r2_10covers
  intro t ht
  simp only [r2_10set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_10m000value u (published_root u H)
  · exact r2_10m001value u (published_root u H)
  · exact r2_10m020value u (published_root u H)
  · exact r2_10m110value u (published_root u H)
  · exact r2_10m200value u (published_root u H)
theorem candRow2_10 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 10=0 := by
  have e:=r2_10scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_11input := discrepancy 2 11 []
private def r2_11m000 := bucket (0,0,0) r2_11input
private theorem r2_11m000shape : ∀ t∈r2_11m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_11m000z0 : projection projectTab 5 r2_11m000=0 := by decide +kernel
private theorem r2_11m000z1 : projection projectTab 12 r2_11m000=0 := by decide +kernel
private theorem r2_11m000z2 : projection projectTab 19 r2_11m000=0 := by decide +kernel
private theorem r2_11m000z3 : projection projectTab 26 r2_11m000=0 := by decide +kernel
private theorem r2_11m000z4 : projection projectTab 33 r2_11m000=0 := by decide +kernel
private theorem r2_11m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_11m000=0 := by
  apply bucket_cert u h 5 r2_11m000 r2_11m000shape
  intro j
  fin_cases j
  · exact r2_11m000z0
  · exact r2_11m000z1
  · exact r2_11m000z2
  · exact r2_11m000z3
  · exact r2_11m000z4
private def r2_11m001 := bucket (0,0,1) r2_11input
private theorem r2_11m001shape : ∀ t∈r2_11m001, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_11m001z0 : projection projectTab 0 r2_11m001=0 := by decide +kernel
private theorem r2_11m001z1 : projection projectTab 7 r2_11m001=0 := by decide +kernel
private theorem r2_11m001z2 : projection projectTab 14 r2_11m001=0 := by decide +kernel
private theorem r2_11m001z3 : projection projectTab 21 r2_11m001=0 := by decide +kernel
private theorem r2_11m001z4 : projection projectTab 28 r2_11m001=0 := by decide +kernel
private theorem r2_11m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_11m001=0 := by
  apply bucket_cert u h 0 r2_11m001 r2_11m001shape
  intro j
  fin_cases j
  · exact r2_11m001z0
  · exact r2_11m001z1
  · exact r2_11m001z2
  · exact r2_11m001z3
  · exact r2_11m001z4
private def r2_11m020 := bucket (0,2,0) r2_11input
private theorem r2_11m020shape : ∀ t∈r2_11m020, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_11m020z0 : projection projectTab 4 r2_11m020=0 := by decide +kernel
private theorem r2_11m020z1 : projection projectTab 11 r2_11m020=0 := by decide +kernel
private theorem r2_11m020z2 : projection projectTab 18 r2_11m020=0 := by decide +kernel
private theorem r2_11m020z3 : projection projectTab 25 r2_11m020=0 := by decide +kernel
private theorem r2_11m020z4 : projection projectTab 32 r2_11m020=0 := by decide +kernel
private theorem r2_11m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_11m020=0 := by
  apply bucket_cert u h 4 r2_11m020 r2_11m020shape
  intro j
  fin_cases j
  · exact r2_11m020z0
  · exact r2_11m020z1
  · exact r2_11m020z2
  · exact r2_11m020z3
  · exact r2_11m020z4
private def r2_11m110 := bucket (1,1,0) r2_11input
private theorem r2_11m110shape : ∀ t∈r2_11m110, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_11m110z0 : projection projectTab 3 r2_11m110=0 := by decide +kernel
private theorem r2_11m110z1 : projection projectTab 10 r2_11m110=0 := by decide +kernel
private theorem r2_11m110z2 : projection projectTab 17 r2_11m110=0 := by decide +kernel
private theorem r2_11m110z3 : projection projectTab 24 r2_11m110=0 := by decide +kernel
private theorem r2_11m110z4 : projection projectTab 31 r2_11m110=0 := by decide +kernel
private theorem r2_11m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_11m110=0 := by
  apply bucket_cert u h 3 r2_11m110 r2_11m110shape
  intro j
  fin_cases j
  · exact r2_11m110z0
  · exact r2_11m110z1
  · exact r2_11m110z2
  · exact r2_11m110z3
  · exact r2_11m110z4
private def r2_11m200 := bucket (2,0,0) r2_11input
private theorem r2_11m200shape : ∀ t∈r2_11m200, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_11m200z0 : projection projectTab 2 r2_11m200=0 := by decide +kernel
private theorem r2_11m200z1 : projection projectTab 9 r2_11m200=0 := by decide +kernel
private theorem r2_11m200z2 : projection projectTab 16 r2_11m200=0 := by decide +kernel
private theorem r2_11m200z3 : projection projectTab 23 r2_11m200=0 := by decide +kernel
private theorem r2_11m200z4 : projection projectTab 30 r2_11m200=0 := by decide +kernel
private theorem r2_11m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_11m200=0 := by
  apply bucket_cert u h 2 r2_11m200 r2_11m200shape
  intro j
  fin_cases j
  · exact r2_11m200z0
  · exact r2_11m200z1
  · exact r2_11m200z2
  · exact r2_11m200z3
  · exact r2_11m200z4
private def r2_11set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_11covers : ∀ t∈r2_11input, t.1∈r2_11set := by decide +kernel
theorem r2_11scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 11=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_11set r2_11covers
  intro t ht
  simp only [r2_11set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_11m000value u (published_root u H)
  · exact r2_11m001value u (published_root u H)
  · exact r2_11m020value u (published_root u H)
  · exact r2_11m110value u (published_root u H)
  · exact r2_11m200value u (published_root u H)
theorem candRow2_11 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 11=0 := by
  have e:=r2_11scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
