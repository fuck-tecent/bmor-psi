import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r4_10input := discrepancy 4 10 []
private def r4_10m000 := bucket (0,0,0) r4_10input
private theorem r4_10m000shape : ∀ t∈r4_10m000, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r4_10m000z0 : projection projectTab 6 r4_10m000=0 := by decide +kernel
private theorem r4_10m000z1 : projection projectTab 13 r4_10m000=0 := by decide +kernel
private theorem r4_10m000z2 : projection projectTab 20 r4_10m000=0 := by decide +kernel
private theorem r4_10m000z3 : projection projectTab 27 r4_10m000=0 := by decide +kernel
private theorem r4_10m000z4 : projection projectTab 34 r4_10m000=0 := by decide +kernel
private theorem r4_10m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_10m000=0 := by
  apply bucket_cert u h 6 r4_10m000 r4_10m000shape
  intro j
  fin_cases j
  · exact r4_10m000z0
  · exact r4_10m000z1
  · exact r4_10m000z2
  · exact r4_10m000z3
  · exact r4_10m000z4
private def r4_10set : Finset PM := {(0,0,0)}
private theorem r4_10covers : ∀ t∈r4_10input, t.1∈r4_10set := by decide +kernel
theorem r4_10scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 10=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_10set r4_10covers
  intro t ht
  simp only [r4_10set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_10m000value u (published_root u H)
theorem candRow4_10 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 10=0 := by
  have e:=r4_10scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_11input := discrepancy 4 11 []
private def r4_11m000 := bucket (0,0,0) r4_11input
private theorem r4_11m000shape : ∀ t∈r4_11m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r4_11m000z0 : projection projectTab 5 r4_11m000=0 := by decide +kernel
private theorem r4_11m000z1 : projection projectTab 12 r4_11m000=0 := by decide +kernel
private theorem r4_11m000z2 : projection projectTab 19 r4_11m000=0 := by decide +kernel
private theorem r4_11m000z3 : projection projectTab 26 r4_11m000=0 := by decide +kernel
private theorem r4_11m000z4 : projection projectTab 33 r4_11m000=0 := by decide +kernel
private theorem r4_11m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_11m000=0 := by
  apply bucket_cert u h 5 r4_11m000 r4_11m000shape
  intro j
  fin_cases j
  · exact r4_11m000z0
  · exact r4_11m000z1
  · exact r4_11m000z2
  · exact r4_11m000z3
  · exact r4_11m000z4
private def r4_11set : Finset PM := {(0,0,0)}
private theorem r4_11covers : ∀ t∈r4_11input, t.1∈r4_11set := by decide +kernel
theorem r4_11scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 11=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_11set r4_11covers
  intro t ht
  simp only [r4_11set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_11m000value u (published_root u H)
theorem candRow4_11 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 11=0 := by
  have e:=r4_11scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_12input := discrepancy 4 12 []
private def r4_12m000 := bucket (0,0,0) r4_12input
private theorem r4_12m000shape : ∀ t∈r4_12m000, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r4_12m000z0 : projection projectTab 4 r4_12m000=0 := by decide +kernel
private theorem r4_12m000z1 : projection projectTab 11 r4_12m000=0 := by decide +kernel
private theorem r4_12m000z2 : projection projectTab 18 r4_12m000=0 := by decide +kernel
private theorem r4_12m000z3 : projection projectTab 25 r4_12m000=0 := by decide +kernel
private theorem r4_12m000z4 : projection projectTab 32 r4_12m000=0 := by decide +kernel
private theorem r4_12m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_12m000=0 := by
  apply bucket_cert u h 4 r4_12m000 r4_12m000shape
  intro j
  fin_cases j
  · exact r4_12m000z0
  · exact r4_12m000z1
  · exact r4_12m000z2
  · exact r4_12m000z3
  · exact r4_12m000z4
private def r4_12set : Finset PM := {(0,0,0)}
private theorem r4_12covers : ∀ t∈r4_12input, t.1∈r4_12set := by decide +kernel
theorem r4_12scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 12=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_12set r4_12covers
  intro t ht
  simp only [r4_12set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_12m000value u (published_root u H)
theorem candRow4_12 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 12=0 := by
  have e:=r4_12scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_2input := discrepancy 3 2 []
private def r3_2m010 := bucket (0,1,0) r3_2input
private theorem r3_2m010shape : ∀ t∈r3_2m010, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r3_2m010z0 : projection projectTab 3 r3_2m010=0 := by decide +kernel
private theorem r3_2m010z1 : projection projectTab 10 r3_2m010=0 := by decide +kernel
private theorem r3_2m010z2 : projection projectTab 17 r3_2m010=0 := by decide +kernel
private theorem r3_2m010z3 : projection projectTab 24 r3_2m010=0 := by decide +kernel
private theorem r3_2m010z4 : projection projectTab 31 r3_2m010=0 := by decide +kernel
private theorem r3_2m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_2m010=0 := by
  apply bucket_cert u h 3 r3_2m010 r3_2m010shape
  intro j
  fin_cases j
  · exact r3_2m010z0
  · exact r3_2m010z1
  · exact r3_2m010z2
  · exact r3_2m010z3
  · exact r3_2m010z4
private def r3_2m100 := bucket (1,0,0) r3_2input
private theorem r3_2m100shape : ∀ t∈r3_2m100, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_2m100z0 : projection projectTab 2 r3_2m100=0 := by decide +kernel
private theorem r3_2m100z1 : projection projectTab 9 r3_2m100=0 := by decide +kernel
private theorem r3_2m100z2 : projection projectTab 16 r3_2m100=0 := by decide +kernel
private theorem r3_2m100z3 : projection projectTab 23 r3_2m100=0 := by decide +kernel
private theorem r3_2m100z4 : projection projectTab 30 r3_2m100=0 := by decide +kernel
private theorem r3_2m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_2m100=0 := by
  apply bucket_cert u h 2 r3_2m100 r3_2m100shape
  intro j
  fin_cases j
  · exact r3_2m100z0
  · exact r3_2m100z1
  · exact r3_2m100z2
  · exact r3_2m100z3
  · exact r3_2m100z4
private def r3_2set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_2covers : ∀ t∈r3_2input, t.1∈r3_2set := by decide +kernel
theorem r3_2scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 2=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_2set r3_2covers
  intro t ht
  simp only [r3_2set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_2m010value u (published_root u H)
  · exact r3_2m100value u (published_root u H)
theorem candRow3_2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 2=0 := by
  have e:=r3_2scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
