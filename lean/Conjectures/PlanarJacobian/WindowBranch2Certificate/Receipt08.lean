import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r3_19input := discrepancy 3 19 []
private def r3_19m010 := bucket (0,1,0) r3_19input
private theorem r3_19m010shape : ∀ t∈r3_19m010, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_19m010z0 : projection projectTab 0 r3_19m010=0 := by decide +kernel
private theorem r3_19m010z1 : projection projectTab 7 r3_19m010=0 := by decide +kernel
private theorem r3_19m010z2 : projection projectTab 14 r3_19m010=0 := by decide +kernel
private theorem r3_19m010z3 : projection projectTab 21 r3_19m010=0 := by decide +kernel
private theorem r3_19m010z4 : projection projectTab 28 r3_19m010=0 := by decide +kernel
private theorem r3_19m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_19m010=0 := by
  apply bucket_cert u h 0 r3_19m010 r3_19m010shape
  intro j
  fin_cases j
  · exact r3_19m010z0
  · exact r3_19m010z1
  · exact r3_19m010z2
  · exact r3_19m010z3
  · exact r3_19m010z4
private def r3_19set : Finset PM := {(0,1,0)}
private theorem r3_19covers : ∀ t∈r3_19input, t.1∈r3_19set := by decide +kernel
theorem r3_19scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 19=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_19set r3_19covers
  intro t ht
  simp only [r3_19set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r3_19m010value u (published_root u H)
theorem candRow3_19 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 19=0 := by
  have e:=r3_19scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_1input := discrepancy 2 1 []
private def r2_1set : Finset PM := {}
private theorem r2_1covers : ∀ t∈r2_1input, t.1∈r2_1set := by decide +kernel
theorem r2_1scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 1=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_1set r2_1covers
  intro t ht
  exact (Finset.notMem_empty t ht).elim
theorem candRow2_1 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 1=0 := by
  have e:=r2_1scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_2input := discrepancy 2 2 []
private def r2_2m000 := bucket (0,0,0) r2_2input
private theorem r2_2m000shape : ∀ t∈r2_2m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r2_2m000z0 : projection projectTab 0 r2_2m000=0 := by decide +kernel
private theorem r2_2m000z1 : projection projectTab 7 r2_2m000=0 := by decide +kernel
private theorem r2_2m000z2 : projection projectTab 14 r2_2m000=0 := by decide +kernel
private theorem r2_2m000z3 : projection projectTab 21 r2_2m000=0 := by decide +kernel
private theorem r2_2m000z4 : projection projectTab 28 r2_2m000=0 := by decide +kernel
private theorem r2_2m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_2m000=0 := by
  apply bucket_cert u h 0 r2_2m000 r2_2m000shape
  intro j
  fin_cases j
  · exact r2_2m000z0
  · exact r2_2m000z1
  · exact r2_2m000z2
  · exact r2_2m000z3
  · exact r2_2m000z4
private def r2_2m001 := bucket (0,0,1) r2_2input
private theorem r2_2m001shape : ∀ t∈r2_2m001, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r2_2m001z0 : projection projectTab 2 r2_2m001=0 := by decide +kernel
private theorem r2_2m001z1 : projection projectTab 9 r2_2m001=0 := by decide +kernel
private theorem r2_2m001z2 : projection projectTab 16 r2_2m001=0 := by decide +kernel
private theorem r2_2m001z3 : projection projectTab 23 r2_2m001=0 := by decide +kernel
private theorem r2_2m001z4 : projection projectTab 30 r2_2m001=0 := by decide +kernel
private theorem r2_2m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_2m001=0 := by
  apply bucket_cert u h 2 r2_2m001 r2_2m001shape
  intro j
  fin_cases j
  · exact r2_2m001z0
  · exact r2_2m001z1
  · exact r2_2m001z2
  · exact r2_2m001z3
  · exact r2_2m001z4
private def r2_2m020 := bucket (0,2,0) r2_2input
private theorem r2_2m020shape : ∀ t∈r2_2m020, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_2m020z0 : projection projectTab 6 r2_2m020=0 := by decide +kernel
private theorem r2_2m020z1 : projection projectTab 13 r2_2m020=0 := by decide +kernel
private theorem r2_2m020z2 : projection projectTab 20 r2_2m020=0 := by decide +kernel
private theorem r2_2m020z3 : projection projectTab 27 r2_2m020=0 := by decide +kernel
private theorem r2_2m020z4 : projection projectTab 34 r2_2m020=0 := by decide +kernel
private theorem r2_2m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_2m020=0 := by
  apply bucket_cert u h 6 r2_2m020 r2_2m020shape
  intro j
  fin_cases j
  · exact r2_2m020z0
  · exact r2_2m020z1
  · exact r2_2m020z2
  · exact r2_2m020z3
  · exact r2_2m020z4
private def r2_2m110 := bucket (1,1,0) r2_2input
private theorem r2_2m110shape : ∀ t∈r2_2m110, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_2m110z0 : projection projectTab 5 r2_2m110=0 := by decide +kernel
private theorem r2_2m110z1 : projection projectTab 12 r2_2m110=0 := by decide +kernel
private theorem r2_2m110z2 : projection projectTab 19 r2_2m110=0 := by decide +kernel
private theorem r2_2m110z3 : projection projectTab 26 r2_2m110=0 := by decide +kernel
private theorem r2_2m110z4 : projection projectTab 33 r2_2m110=0 := by decide +kernel
private theorem r2_2m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_2m110=0 := by
  apply bucket_cert u h 5 r2_2m110 r2_2m110shape
  intro j
  fin_cases j
  · exact r2_2m110z0
  · exact r2_2m110z1
  · exact r2_2m110z2
  · exact r2_2m110z3
  · exact r2_2m110z4
private def r2_2m200 := bucket (2,0,0) r2_2input
private theorem r2_2m200shape : ∀ t∈r2_2m200, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_2m200z0 : projection projectTab 4 r2_2m200=0 := by decide +kernel
private theorem r2_2m200z1 : projection projectTab 11 r2_2m200=0 := by decide +kernel
private theorem r2_2m200z2 : projection projectTab 18 r2_2m200=0 := by decide +kernel
private theorem r2_2m200z3 : projection projectTab 25 r2_2m200=0 := by decide +kernel
private theorem r2_2m200z4 : projection projectTab 32 r2_2m200=0 := by decide +kernel
private theorem r2_2m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_2m200=0 := by
  apply bucket_cert u h 4 r2_2m200 r2_2m200shape
  intro j
  fin_cases j
  · exact r2_2m200z0
  · exact r2_2m200z1
  · exact r2_2m200z2
  · exact r2_2m200z3
  · exact r2_2m200z4
private def r2_2set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_2covers : ∀ t∈r2_2input, t.1∈r2_2set := by decide +kernel
theorem r2_2scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 2=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_2set r2_2covers
  intro t ht
  simp only [r2_2set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_2m000value u (published_root u H)
  · exact r2_2m001value u (published_root u H)
  · exact r2_2m020value u (published_root u H)
  · exact r2_2m110value u (published_root u H)
  · exact r2_2m200value u (published_root u H)
theorem candRow2_2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 2=0 := by
  have e:=r2_2scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r2_3input := discrepancy 2 3 []
private def r2_3m000 := bucket (0,0,0) r2_3input
private theorem r2_3m000shape : ∀ t∈r2_3m000, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r2_3m000z0 : projection projectTab 6 r2_3m000=0 := by decide +kernel
private theorem r2_3m000z1 : projection projectTab 13 r2_3m000=0 := by decide +kernel
private theorem r2_3m000z2 : projection projectTab 20 r2_3m000=0 := by decide +kernel
private theorem r2_3m000z3 : projection projectTab 27 r2_3m000=0 := by decide +kernel
private theorem r2_3m000z4 : projection projectTab 34 r2_3m000=0 := by decide +kernel
private theorem r2_3m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_3m000=0 := by
  apply bucket_cert u h 6 r2_3m000 r2_3m000shape
  intro j
  fin_cases j
  · exact r2_3m000z0
  · exact r2_3m000z1
  · exact r2_3m000z2
  · exact r2_3m000z3
  · exact r2_3m000z4
private def r2_3m001 := bucket (0,0,1) r2_3input
private theorem r2_3m001shape : ∀ t∈r2_3m001, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r2_3m001z0 : projection projectTab 1 r2_3m001=0 := by decide +kernel
private theorem r2_3m001z1 : projection projectTab 8 r2_3m001=0 := by decide +kernel
private theorem r2_3m001z2 : projection projectTab 15 r2_3m001=0 := by decide +kernel
private theorem r2_3m001z3 : projection projectTab 22 r2_3m001=0 := by decide +kernel
private theorem r2_3m001z4 : projection projectTab 29 r2_3m001=0 := by decide +kernel
private theorem r2_3m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_3m001=0 := by
  apply bucket_cert u h 1 r2_3m001 r2_3m001shape
  intro j
  fin_cases j
  · exact r2_3m001z0
  · exact r2_3m001z1
  · exact r2_3m001z2
  · exact r2_3m001z3
  · exact r2_3m001z4
private def r2_3m020 := bucket (0,2,0) r2_3input
private theorem r2_3m020shape : ∀ t∈r2_3m020, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r2_3m020z0 : projection projectTab 5 r2_3m020=0 := by decide +kernel
private theorem r2_3m020z1 : projection projectTab 12 r2_3m020=0 := by decide +kernel
private theorem r2_3m020z2 : projection projectTab 19 r2_3m020=0 := by decide +kernel
private theorem r2_3m020z3 : projection projectTab 26 r2_3m020=0 := by decide +kernel
private theorem r2_3m020z4 : projection projectTab 33 r2_3m020=0 := by decide +kernel
private theorem r2_3m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_3m020=0 := by
  apply bucket_cert u h 5 r2_3m020 r2_3m020shape
  intro j
  fin_cases j
  · exact r2_3m020z0
  · exact r2_3m020z1
  · exact r2_3m020z2
  · exact r2_3m020z3
  · exact r2_3m020z4
private def r2_3m110 := bucket (1,1,0) r2_3input
private theorem r2_3m110shape : ∀ t∈r2_3m110, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r2_3m110z0 : projection projectTab 4 r2_3m110=0 := by decide +kernel
private theorem r2_3m110z1 : projection projectTab 11 r2_3m110=0 := by decide +kernel
private theorem r2_3m110z2 : projection projectTab 18 r2_3m110=0 := by decide +kernel
private theorem r2_3m110z3 : projection projectTab 25 r2_3m110=0 := by decide +kernel
private theorem r2_3m110z4 : projection projectTab 32 r2_3m110=0 := by decide +kernel
private theorem r2_3m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_3m110=0 := by
  apply bucket_cert u h 4 r2_3m110 r2_3m110shape
  intro j
  fin_cases j
  · exact r2_3m110z0
  · exact r2_3m110z1
  · exact r2_3m110z2
  · exact r2_3m110z3
  · exact r2_3m110z4
private def r2_3m200 := bucket (2,0,0) r2_3input
private theorem r2_3m200shape : ∀ t∈r2_3m200, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r2_3m200z0 : projection projectTab 3 r2_3m200=0 := by decide +kernel
private theorem r2_3m200z1 : projection projectTab 10 r2_3m200=0 := by decide +kernel
private theorem r2_3m200z2 : projection projectTab 17 r2_3m200=0 := by decide +kernel
private theorem r2_3m200z3 : projection projectTab 24 r2_3m200=0 := by decide +kernel
private theorem r2_3m200z4 : projection projectTab 31 r2_3m200=0 := by decide +kernel
private theorem r2_3m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r2_3m200=0 := by
  apply bucket_cert u h 3 r2_3m200 r2_3m200shape
  intro j
  fin_cases j
  · exact r2_3m200z0
  · exact r2_3m200z1
  · exact r2_3m200z2
  · exact r2_3m200z3
  · exact r2_3m200z4
private def r2_3set : Finset PM := {(0,0,0),(0,0,1),(0,2,0),(1,1,0),(2,0,0)}
private theorem r2_3covers : ∀ t∈r2_3input, t.1∈r2_3set := by decide +kernel
theorem r2_3scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 3=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r2_3set r2_3covers
  intro t ht
  simp only [r2_3set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact r2_3m000value u (published_root u H)
  · exact r2_3m001value u (published_root u H)
  · exact r2_3m020value u (published_root u H)
  · exact r2_3m110value u (published_root u H)
  · exact r2_3m200value u (published_root u H)
theorem candRow2_3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 2 3=0 := by
  have e:=r2_3scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
