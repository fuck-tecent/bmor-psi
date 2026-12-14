import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r3_3input := discrepancy 3 3 []
private def r3_3m010 := bucket (0,1,0) r3_3input
private theorem r3_3m010shape : ∀ t∈r3_3m010, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_3m010z0 : projection projectTab 2 r3_3m010=0 := by decide +kernel
private theorem r3_3m010z1 : projection projectTab 9 r3_3m010=0 := by decide +kernel
private theorem r3_3m010z2 : projection projectTab 16 r3_3m010=0 := by decide +kernel
private theorem r3_3m010z3 : projection projectTab 23 r3_3m010=0 := by decide +kernel
private theorem r3_3m010z4 : projection projectTab 30 r3_3m010=0 := by decide +kernel
private theorem r3_3m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_3m010=0 := by
  apply bucket_cert u h 2 r3_3m010 r3_3m010shape
  intro j
  fin_cases j
  · exact r3_3m010z0
  · exact r3_3m010z1
  · exact r3_3m010z2
  · exact r3_3m010z3
  · exact r3_3m010z4
private def r3_3m100 := bucket (1,0,0) r3_3input
private theorem r3_3m100shape : ∀ t∈r3_3m100, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_3m100z0 : projection projectTab 1 r3_3m100=0 := by decide +kernel
private theorem r3_3m100z1 : projection projectTab 8 r3_3m100=0 := by decide +kernel
private theorem r3_3m100z2 : projection projectTab 15 r3_3m100=0 := by decide +kernel
private theorem r3_3m100z3 : projection projectTab 22 r3_3m100=0 := by decide +kernel
private theorem r3_3m100z4 : projection projectTab 29 r3_3m100=0 := by decide +kernel
private theorem r3_3m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_3m100=0 := by
  apply bucket_cert u h 1 r3_3m100 r3_3m100shape
  intro j
  fin_cases j
  · exact r3_3m100z0
  · exact r3_3m100z1
  · exact r3_3m100z2
  · exact r3_3m100z3
  · exact r3_3m100z4
private def r3_3set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_3covers : ∀ t∈r3_3input, t.1∈r3_3set := by decide +kernel
theorem r3_3scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 3=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_3set r3_3covers
  intro t ht
  simp only [r3_3set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_3m010value u (published_root u H)
  · exact r3_3m100value u (published_root u H)
theorem candRow3_3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 3=0 := by
  have e:=r3_3scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_4input := discrepancy 3 4 []
private def r3_4m010 := bucket (0,1,0) r3_4input
private theorem r3_4m010shape : ∀ t∈r3_4m010, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_4m010z0 : projection projectTab 1 r3_4m010=0 := by decide +kernel
private theorem r3_4m010z1 : projection projectTab 8 r3_4m010=0 := by decide +kernel
private theorem r3_4m010z2 : projection projectTab 15 r3_4m010=0 := by decide +kernel
private theorem r3_4m010z3 : projection projectTab 22 r3_4m010=0 := by decide +kernel
private theorem r3_4m010z4 : projection projectTab 29 r3_4m010=0 := by decide +kernel
private theorem r3_4m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_4m010=0 := by
  apply bucket_cert u h 1 r3_4m010 r3_4m010shape
  intro j
  fin_cases j
  · exact r3_4m010z0
  · exact r3_4m010z1
  · exact r3_4m010z2
  · exact r3_4m010z3
  · exact r3_4m010z4
private def r3_4m100 := bucket (1,0,0) r3_4input
private theorem r3_4m100shape : ∀ t∈r3_4m100, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_4m100z0 : projection projectTab 0 r3_4m100=0 := by decide +kernel
private theorem r3_4m100z1 : projection projectTab 7 r3_4m100=0 := by decide +kernel
private theorem r3_4m100z2 : projection projectTab 14 r3_4m100=0 := by decide +kernel
private theorem r3_4m100z3 : projection projectTab 21 r3_4m100=0 := by decide +kernel
private theorem r3_4m100z4 : projection projectTab 28 r3_4m100=0 := by decide +kernel
private theorem r3_4m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_4m100=0 := by
  apply bucket_cert u h 0 r3_4m100 r3_4m100shape
  intro j
  fin_cases j
  · exact r3_4m100z0
  · exact r3_4m100z1
  · exact r3_4m100z2
  · exact r3_4m100z3
  · exact r3_4m100z4
private def r3_4set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_4covers : ∀ t∈r3_4input, t.1∈r3_4set := by decide +kernel
theorem r3_4scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 4=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_4set r3_4covers
  intro t ht
  simp only [r3_4set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_4m010value u (published_root u H)
  · exact r3_4m100value u (published_root u H)
theorem candRow3_4 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 4=0 := by
  have e:=r3_4scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_5input := discrepancy 3 5 []
private def r3_5m010 := bucket (0,1,0) r3_5input
private theorem r3_5m010shape : ∀ t∈r3_5m010, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r3_5m010z0 : projection projectTab 0 r3_5m010=0 := by decide +kernel
private theorem r3_5m010z1 : projection projectTab 7 r3_5m010=0 := by decide +kernel
private theorem r3_5m010z2 : projection projectTab 14 r3_5m010=0 := by decide +kernel
private theorem r3_5m010z3 : projection projectTab 21 r3_5m010=0 := by decide +kernel
private theorem r3_5m010z4 : projection projectTab 28 r3_5m010=0 := by decide +kernel
private theorem r3_5m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_5m010=0 := by
  apply bucket_cert u h 0 r3_5m010 r3_5m010shape
  intro j
  fin_cases j
  · exact r3_5m010z0
  · exact r3_5m010z1
  · exact r3_5m010z2
  · exact r3_5m010z3
  · exact r3_5m010z4
private def r3_5m100 := bucket (1,0,0) r3_5input
private theorem r3_5m100shape : ∀ t∈r3_5m100, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r3_5m100z0 : projection projectTab 6 r3_5m100=0 := by decide +kernel
private theorem r3_5m100z1 : projection projectTab 13 r3_5m100=0 := by decide +kernel
private theorem r3_5m100z2 : projection projectTab 20 r3_5m100=0 := by decide +kernel
private theorem r3_5m100z3 : projection projectTab 27 r3_5m100=0 := by decide +kernel
private theorem r3_5m100z4 : projection projectTab 34 r3_5m100=0 := by decide +kernel
private theorem r3_5m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_5m100=0 := by
  apply bucket_cert u h 6 r3_5m100 r3_5m100shape
  intro j
  fin_cases j
  · exact r3_5m100z0
  · exact r3_5m100z1
  · exact r3_5m100z2
  · exact r3_5m100z3
  · exact r3_5m100z4
private def r3_5set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_5covers : ∀ t∈r3_5input, t.1∈r3_5set := by decide +kernel
theorem r3_5scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 5=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_5set r3_5covers
  intro t ht
  simp only [r3_5set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_5m010value u (published_root u H)
  · exact r3_5m100value u (published_root u H)
theorem candRow3_5 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 5=0 := by
  have e:=r3_5scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_6input := discrepancy 3 6 []
private def r3_6m010 := bucket (0,1,0) r3_6input
private theorem r3_6m010shape : ∀ t∈r3_6m010, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r3_6m010z0 : projection projectTab 6 r3_6m010=0 := by decide +kernel
private theorem r3_6m010z1 : projection projectTab 13 r3_6m010=0 := by decide +kernel
private theorem r3_6m010z2 : projection projectTab 20 r3_6m010=0 := by decide +kernel
private theorem r3_6m010z3 : projection projectTab 27 r3_6m010=0 := by decide +kernel
private theorem r3_6m010z4 : projection projectTab 34 r3_6m010=0 := by decide +kernel
private theorem r3_6m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_6m010=0 := by
  apply bucket_cert u h 6 r3_6m010 r3_6m010shape
  intro j
  fin_cases j
  · exact r3_6m010z0
  · exact r3_6m010z1
  · exact r3_6m010z2
  · exact r3_6m010z3
  · exact r3_6m010z4
private def r3_6m100 := bucket (1,0,0) r3_6input
private theorem r3_6m100shape : ∀ t∈r3_6m100, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r3_6m100z0 : projection projectTab 5 r3_6m100=0 := by decide +kernel
private theorem r3_6m100z1 : projection projectTab 12 r3_6m100=0 := by decide +kernel
private theorem r3_6m100z2 : projection projectTab 19 r3_6m100=0 := by decide +kernel
private theorem r3_6m100z3 : projection projectTab 26 r3_6m100=0 := by decide +kernel
private theorem r3_6m100z4 : projection projectTab 33 r3_6m100=0 := by decide +kernel
private theorem r3_6m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_6m100=0 := by
  apply bucket_cert u h 5 r3_6m100 r3_6m100shape
  intro j
  fin_cases j
  · exact r3_6m100z0
  · exact r3_6m100z1
  · exact r3_6m100z2
  · exact r3_6m100z3
  · exact r3_6m100z4
private def r3_6set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_6covers : ∀ t∈r3_6input, t.1∈r3_6set := by decide +kernel
theorem r3_6scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 6=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_6set r3_6covers
  intro t ht
  simp only [r3_6set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_6m010value u (published_root u H)
  · exact r3_6m100value u (published_root u H)
theorem candRow3_6 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 6=0 := by
  have e:=r3_6scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
