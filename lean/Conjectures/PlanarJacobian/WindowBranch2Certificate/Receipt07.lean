import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r3_15input := discrepancy 3 15 []
private def r3_15m010 := bucket (0,1,0) r3_15input
private theorem r3_15m010shape : ∀ t∈r3_15m010, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r3_15m010z0 : projection projectTab 4 r3_15m010=0 := by decide +kernel
private theorem r3_15m010z1 : projection projectTab 11 r3_15m010=0 := by decide +kernel
private theorem r3_15m010z2 : projection projectTab 18 r3_15m010=0 := by decide +kernel
private theorem r3_15m010z3 : projection projectTab 25 r3_15m010=0 := by decide +kernel
private theorem r3_15m010z4 : projection projectTab 32 r3_15m010=0 := by decide +kernel
private theorem r3_15m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_15m010=0 := by
  apply bucket_cert u h 4 r3_15m010 r3_15m010shape
  intro j
  fin_cases j
  · exact r3_15m010z0
  · exact r3_15m010z1
  · exact r3_15m010z2
  · exact r3_15m010z3
  · exact r3_15m010z4
private def r3_15m100 := bucket (1,0,0) r3_15input
private theorem r3_15m100shape : ∀ t∈r3_15m100, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r3_15m100z0 : projection projectTab 3 r3_15m100=0 := by decide +kernel
private theorem r3_15m100z1 : projection projectTab 10 r3_15m100=0 := by decide +kernel
private theorem r3_15m100z2 : projection projectTab 17 r3_15m100=0 := by decide +kernel
private theorem r3_15m100z3 : projection projectTab 24 r3_15m100=0 := by decide +kernel
private theorem r3_15m100z4 : projection projectTab 31 r3_15m100=0 := by decide +kernel
private theorem r3_15m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_15m100=0 := by
  apply bucket_cert u h 3 r3_15m100 r3_15m100shape
  intro j
  fin_cases j
  · exact r3_15m100z0
  · exact r3_15m100z1
  · exact r3_15m100z2
  · exact r3_15m100z3
  · exact r3_15m100z4
private def r3_15set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_15covers : ∀ t∈r3_15input, t.1∈r3_15set := by decide +kernel
theorem r3_15scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 15=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_15set r3_15covers
  intro t ht
  simp only [r3_15set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_15m010value u (published_root u H)
  · exact r3_15m100value u (published_root u H)
theorem candRow3_15 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 15=0 := by
  have e:=r3_15scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_16input := discrepancy 3 16 []
private def r3_16m010 := bucket (0,1,0) r3_16input
private theorem r3_16m010shape : ∀ t∈r3_16m010, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r3_16m010z0 : projection projectTab 3 r3_16m010=0 := by decide +kernel
private theorem r3_16m010z1 : projection projectTab 10 r3_16m010=0 := by decide +kernel
private theorem r3_16m010z2 : projection projectTab 17 r3_16m010=0 := by decide +kernel
private theorem r3_16m010z3 : projection projectTab 24 r3_16m010=0 := by decide +kernel
private theorem r3_16m010z4 : projection projectTab 31 r3_16m010=0 := by decide +kernel
private theorem r3_16m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_16m010=0 := by
  apply bucket_cert u h 3 r3_16m010 r3_16m010shape
  intro j
  fin_cases j
  · exact r3_16m010z0
  · exact r3_16m010z1
  · exact r3_16m010z2
  · exact r3_16m010z3
  · exact r3_16m010z4
private def r3_16m100 := bucket (1,0,0) r3_16input
private theorem r3_16m100shape : ∀ t∈r3_16m100, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_16m100z0 : projection projectTab 2 r3_16m100=0 := by decide +kernel
private theorem r3_16m100z1 : projection projectTab 9 r3_16m100=0 := by decide +kernel
private theorem r3_16m100z2 : projection projectTab 16 r3_16m100=0 := by decide +kernel
private theorem r3_16m100z3 : projection projectTab 23 r3_16m100=0 := by decide +kernel
private theorem r3_16m100z4 : projection projectTab 30 r3_16m100=0 := by decide +kernel
private theorem r3_16m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_16m100=0 := by
  apply bucket_cert u h 2 r3_16m100 r3_16m100shape
  intro j
  fin_cases j
  · exact r3_16m100z0
  · exact r3_16m100z1
  · exact r3_16m100z2
  · exact r3_16m100z3
  · exact r3_16m100z4
private def r3_16set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_16covers : ∀ t∈r3_16input, t.1∈r3_16set := by decide +kernel
theorem r3_16scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 16=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_16set r3_16covers
  intro t ht
  simp only [r3_16set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_16m010value u (published_root u H)
  · exact r3_16m100value u (published_root u H)
theorem candRow3_16 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 16=0 := by
  have e:=r3_16scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_17input := discrepancy 3 17 []
private def r3_17m010 := bucket (0,1,0) r3_17input
private theorem r3_17m010shape : ∀ t∈r3_17m010, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_17m010z0 : projection projectTab 2 r3_17m010=0 := by decide +kernel
private theorem r3_17m010z1 : projection projectTab 9 r3_17m010=0 := by decide +kernel
private theorem r3_17m010z2 : projection projectTab 16 r3_17m010=0 := by decide +kernel
private theorem r3_17m010z3 : projection projectTab 23 r3_17m010=0 := by decide +kernel
private theorem r3_17m010z4 : projection projectTab 30 r3_17m010=0 := by decide +kernel
private theorem r3_17m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_17m010=0 := by
  apply bucket_cert u h 2 r3_17m010 r3_17m010shape
  intro j
  fin_cases j
  · exact r3_17m010z0
  · exact r3_17m010z1
  · exact r3_17m010z2
  · exact r3_17m010z3
  · exact r3_17m010z4
private def r3_17m100 := bucket (1,0,0) r3_17input
private theorem r3_17m100shape : ∀ t∈r3_17m100, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_17m100z0 : projection projectTab 1 r3_17m100=0 := by decide +kernel
private theorem r3_17m100z1 : projection projectTab 8 r3_17m100=0 := by decide +kernel
private theorem r3_17m100z2 : projection projectTab 15 r3_17m100=0 := by decide +kernel
private theorem r3_17m100z3 : projection projectTab 22 r3_17m100=0 := by decide +kernel
private theorem r3_17m100z4 : projection projectTab 29 r3_17m100=0 := by decide +kernel
private theorem r3_17m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_17m100=0 := by
  apply bucket_cert u h 1 r3_17m100 r3_17m100shape
  intro j
  fin_cases j
  · exact r3_17m100z0
  · exact r3_17m100z1
  · exact r3_17m100z2
  · exact r3_17m100z3
  · exact r3_17m100z4
private def r3_17set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_17covers : ∀ t∈r3_17input, t.1∈r3_17set := by decide +kernel
theorem r3_17scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 17=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_17set r3_17covers
  intro t ht
  simp only [r3_17set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_17m010value u (published_root u H)
  · exact r3_17m100value u (published_root u H)
theorem candRow3_17 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 17=0 := by
  have e:=r3_17scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_18input := discrepancy 3 18 []
private def r3_18m010 := bucket (0,1,0) r3_18input
private theorem r3_18m010shape : ∀ t∈r3_18m010, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_18m010z0 : projection projectTab 1 r3_18m010=0 := by decide +kernel
private theorem r3_18m010z1 : projection projectTab 8 r3_18m010=0 := by decide +kernel
private theorem r3_18m010z2 : projection projectTab 15 r3_18m010=0 := by decide +kernel
private theorem r3_18m010z3 : projection projectTab 22 r3_18m010=0 := by decide +kernel
private theorem r3_18m010z4 : projection projectTab 29 r3_18m010=0 := by decide +kernel
private theorem r3_18m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_18m010=0 := by
  apply bucket_cert u h 1 r3_18m010 r3_18m010shape
  intro j
  fin_cases j
  · exact r3_18m010z0
  · exact r3_18m010z1
  · exact r3_18m010z2
  · exact r3_18m010z3
  · exact r3_18m010z4
private def r3_18m100 := bucket (1,0,0) r3_18input
private theorem r3_18m100shape : ∀ t∈r3_18m100, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_18m100z0 : projection projectTab 0 r3_18m100=0 := by decide +kernel
private theorem r3_18m100z1 : projection projectTab 7 r3_18m100=0 := by decide +kernel
private theorem r3_18m100z2 : projection projectTab 14 r3_18m100=0 := by decide +kernel
private theorem r3_18m100z3 : projection projectTab 21 r3_18m100=0 := by decide +kernel
private theorem r3_18m100z4 : projection projectTab 28 r3_18m100=0 := by decide +kernel
private theorem r3_18m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_18m100=0 := by
  apply bucket_cert u h 0 r3_18m100 r3_18m100shape
  intro j
  fin_cases j
  · exact r3_18m100z0
  · exact r3_18m100z1
  · exact r3_18m100z2
  · exact r3_18m100z3
  · exact r3_18m100z4
private def r3_18set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_18covers : ∀ t∈r3_18input, t.1∈r3_18set := by decide +kernel
theorem r3_18scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 18=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_18set r3_18covers
  intro t ht
  simp only [r3_18set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_18m010value u (published_root u H)
  · exact r3_18m100value u (published_root u H)
theorem candRow3_18 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 18=0 := by
  have e:=r3_18scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
