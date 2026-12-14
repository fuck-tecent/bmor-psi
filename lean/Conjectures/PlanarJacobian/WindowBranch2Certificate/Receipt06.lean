import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r3_11input := discrepancy 3 11 []
private def r3_11m010 := bucket (0,1,0) r3_11input
private theorem r3_11m010shape : ∀ t∈r3_11m010, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_11m010z0 : projection projectTab 1 r3_11m010=0 := by decide +kernel
private theorem r3_11m010z1 : projection projectTab 8 r3_11m010=0 := by decide +kernel
private theorem r3_11m010z2 : projection projectTab 15 r3_11m010=0 := by decide +kernel
private theorem r3_11m010z3 : projection projectTab 22 r3_11m010=0 := by decide +kernel
private theorem r3_11m010z4 : projection projectTab 29 r3_11m010=0 := by decide +kernel
private theorem r3_11m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_11m010=0 := by
  apply bucket_cert u h 1 r3_11m010 r3_11m010shape
  intro j
  fin_cases j
  · exact r3_11m010z0
  · exact r3_11m010z1
  · exact r3_11m010z2
  · exact r3_11m010z3
  · exact r3_11m010z4
private def r3_11m100 := bucket (1,0,0) r3_11input
private theorem r3_11m100shape : ∀ t∈r3_11m100, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_11m100z0 : projection projectTab 0 r3_11m100=0 := by decide +kernel
private theorem r3_11m100z1 : projection projectTab 7 r3_11m100=0 := by decide +kernel
private theorem r3_11m100z2 : projection projectTab 14 r3_11m100=0 := by decide +kernel
private theorem r3_11m100z3 : projection projectTab 21 r3_11m100=0 := by decide +kernel
private theorem r3_11m100z4 : projection projectTab 28 r3_11m100=0 := by decide +kernel
private theorem r3_11m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_11m100=0 := by
  apply bucket_cert u h 0 r3_11m100 r3_11m100shape
  intro j
  fin_cases j
  · exact r3_11m100z0
  · exact r3_11m100z1
  · exact r3_11m100z2
  · exact r3_11m100z3
  · exact r3_11m100z4
private def r3_11set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_11covers : ∀ t∈r3_11input, t.1∈r3_11set := by decide +kernel
theorem r3_11scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 11=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_11set r3_11covers
  intro t ht
  simp only [r3_11set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_11m010value u (published_root u H)
  · exact r3_11m100value u (published_root u H)
theorem candRow3_11 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 11=0 := by
  have e:=r3_11scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_12input := discrepancy 3 12 []
private def r3_12m010 := bucket (0,1,0) r3_12input
private theorem r3_12m010shape : ∀ t∈r3_12m010, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_12m010z0 : projection projectTab 0 r3_12m010=0 := by decide +kernel
private theorem r3_12m010z1 : projection projectTab 7 r3_12m010=0 := by decide +kernel
private theorem r3_12m010z2 : projection projectTab 14 r3_12m010=0 := by decide +kernel
private theorem r3_12m010z3 : projection projectTab 21 r3_12m010=0 := by decide +kernel
private theorem r3_12m010z4 : projection projectTab 28 r3_12m010=0 := by decide +kernel
private theorem r3_12m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_12m010=0 := by
  apply bucket_cert u h 0 r3_12m010 r3_12m010shape
  intro j
  fin_cases j
  · exact r3_12m010z0
  · exact r3_12m010z1
  · exact r3_12m010z2
  · exact r3_12m010z3
  · exact r3_12m010z4
private def r3_12m100 := bucket (1,0,0) r3_12input
private theorem r3_12m100shape : ∀ t∈r3_12m100, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r3_12m100z0 : projection projectTab 6 r3_12m100=0 := by decide +kernel
private theorem r3_12m100z1 : projection projectTab 13 r3_12m100=0 := by decide +kernel
private theorem r3_12m100z2 : projection projectTab 20 r3_12m100=0 := by decide +kernel
private theorem r3_12m100z3 : projection projectTab 27 r3_12m100=0 := by decide +kernel
private theorem r3_12m100z4 : projection projectTab 34 r3_12m100=0 := by decide +kernel
private theorem r3_12m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_12m100=0 := by
  apply bucket_cert u h 6 r3_12m100 r3_12m100shape
  intro j
  fin_cases j
  · exact r3_12m100z0
  · exact r3_12m100z1
  · exact r3_12m100z2
  · exact r3_12m100z3
  · exact r3_12m100z4
private def r3_12set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_12covers : ∀ t∈r3_12input, t.1∈r3_12set := by decide +kernel
theorem r3_12scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 12=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_12set r3_12covers
  intro t ht
  simp only [r3_12set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_12m010value u (published_root u H)
  · exact r3_12m100value u (published_root u H)
theorem candRow3_12 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 12=0 := by
  have e:=r3_12scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_13input := discrepancy 3 13 []
private def r3_13m010 := bucket (0,1,0) r3_13input
private theorem r3_13m010shape : ∀ t∈r3_13m010, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r3_13m010z0 : projection projectTab 6 r3_13m010=0 := by decide +kernel
private theorem r3_13m010z1 : projection projectTab 13 r3_13m010=0 := by decide +kernel
private theorem r3_13m010z2 : projection projectTab 20 r3_13m010=0 := by decide +kernel
private theorem r3_13m010z3 : projection projectTab 27 r3_13m010=0 := by decide +kernel
private theorem r3_13m010z4 : projection projectTab 34 r3_13m010=0 := by decide +kernel
private theorem r3_13m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_13m010=0 := by
  apply bucket_cert u h 6 r3_13m010 r3_13m010shape
  intro j
  fin_cases j
  · exact r3_13m010z0
  · exact r3_13m010z1
  · exact r3_13m010z2
  · exact r3_13m010z3
  · exact r3_13m010z4
private def r3_13m100 := bucket (1,0,0) r3_13input
private theorem r3_13m100shape : ∀ t∈r3_13m100, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r3_13m100z0 : projection projectTab 5 r3_13m100=0 := by decide +kernel
private theorem r3_13m100z1 : projection projectTab 12 r3_13m100=0 := by decide +kernel
private theorem r3_13m100z2 : projection projectTab 19 r3_13m100=0 := by decide +kernel
private theorem r3_13m100z3 : projection projectTab 26 r3_13m100=0 := by decide +kernel
private theorem r3_13m100z4 : projection projectTab 33 r3_13m100=0 := by decide +kernel
private theorem r3_13m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_13m100=0 := by
  apply bucket_cert u h 5 r3_13m100 r3_13m100shape
  intro j
  fin_cases j
  · exact r3_13m100z0
  · exact r3_13m100z1
  · exact r3_13m100z2
  · exact r3_13m100z3
  · exact r3_13m100z4
private def r3_13set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_13covers : ∀ t∈r3_13input, t.1∈r3_13set := by decide +kernel
theorem r3_13scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 13=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_13set r3_13covers
  intro t ht
  simp only [r3_13set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_13m010value u (published_root u H)
  · exact r3_13m100value u (published_root u H)
theorem candRow3_13 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 13=0 := by
  have e:=r3_13scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_14input := discrepancy 3 14 []
private def r3_14m010 := bucket (0,1,0) r3_14input
private theorem r3_14m010shape : ∀ t∈r3_14m010, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r3_14m010z0 : projection projectTab 5 r3_14m010=0 := by decide +kernel
private theorem r3_14m010z1 : projection projectTab 12 r3_14m010=0 := by decide +kernel
private theorem r3_14m010z2 : projection projectTab 19 r3_14m010=0 := by decide +kernel
private theorem r3_14m010z3 : projection projectTab 26 r3_14m010=0 := by decide +kernel
private theorem r3_14m010z4 : projection projectTab 33 r3_14m010=0 := by decide +kernel
private theorem r3_14m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_14m010=0 := by
  apply bucket_cert u h 5 r3_14m010 r3_14m010shape
  intro j
  fin_cases j
  · exact r3_14m010z0
  · exact r3_14m010z1
  · exact r3_14m010z2
  · exact r3_14m010z3
  · exact r3_14m010z4
private def r3_14m100 := bucket (1,0,0) r3_14input
private theorem r3_14m100shape : ∀ t∈r3_14m100, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r3_14m100z0 : projection projectTab 4 r3_14m100=0 := by decide +kernel
private theorem r3_14m100z1 : projection projectTab 11 r3_14m100=0 := by decide +kernel
private theorem r3_14m100z2 : projection projectTab 18 r3_14m100=0 := by decide +kernel
private theorem r3_14m100z3 : projection projectTab 25 r3_14m100=0 := by decide +kernel
private theorem r3_14m100z4 : projection projectTab 32 r3_14m100=0 := by decide +kernel
private theorem r3_14m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_14m100=0 := by
  apply bucket_cert u h 4 r3_14m100 r3_14m100shape
  intro j
  fin_cases j
  · exact r3_14m100z0
  · exact r3_14m100z1
  · exact r3_14m100z2
  · exact r3_14m100z3
  · exact r3_14m100z4
private def r3_14set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_14covers : ∀ t∈r3_14input, t.1∈r3_14set := by decide +kernel
theorem r3_14scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 14=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_14set r3_14covers
  intro t ht
  simp only [r3_14set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_14m010value u (published_root u H)
  · exact r3_14m100value u (published_root u H)
theorem candRow3_14 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 14=0 := by
  have e:=r3_14scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
