import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r3_7input := discrepancy 3 7 []
private def r3_7m010 := bucket (0,1,0) r3_7input
private theorem r3_7m010shape : ∀ t∈r3_7m010, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r3_7m010z0 : projection projectTab 5 r3_7m010=0 := by decide +kernel
private theorem r3_7m010z1 : projection projectTab 12 r3_7m010=0 := by decide +kernel
private theorem r3_7m010z2 : projection projectTab 19 r3_7m010=0 := by decide +kernel
private theorem r3_7m010z3 : projection projectTab 26 r3_7m010=0 := by decide +kernel
private theorem r3_7m010z4 : projection projectTab 33 r3_7m010=0 := by decide +kernel
private theorem r3_7m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_7m010=0 := by
  apply bucket_cert u h 5 r3_7m010 r3_7m010shape
  intro j
  fin_cases j
  · exact r3_7m010z0
  · exact r3_7m010z1
  · exact r3_7m010z2
  · exact r3_7m010z3
  · exact r3_7m010z4
private def r3_7m100 := bucket (1,0,0) r3_7input
private theorem r3_7m100shape : ∀ t∈r3_7m100, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r3_7m100z0 : projection projectTab 4 r3_7m100=0 := by decide +kernel
private theorem r3_7m100z1 : projection projectTab 11 r3_7m100=0 := by decide +kernel
private theorem r3_7m100z2 : projection projectTab 18 r3_7m100=0 := by decide +kernel
private theorem r3_7m100z3 : projection projectTab 25 r3_7m100=0 := by decide +kernel
private theorem r3_7m100z4 : projection projectTab 32 r3_7m100=0 := by decide +kernel
private theorem r3_7m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_7m100=0 := by
  apply bucket_cert u h 4 r3_7m100 r3_7m100shape
  intro j
  fin_cases j
  · exact r3_7m100z0
  · exact r3_7m100z1
  · exact r3_7m100z2
  · exact r3_7m100z3
  · exact r3_7m100z4
private def r3_7set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_7covers : ∀ t∈r3_7input, t.1∈r3_7set := by decide +kernel
theorem r3_7scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 7=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_7set r3_7covers
  intro t ht
  simp only [r3_7set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_7m010value u (published_root u H)
  · exact r3_7m100value u (published_root u H)
theorem candRow3_7 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 7=0 := by
  have e:=r3_7scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_8input := discrepancy 3 8 []
private def r3_8m010 := bucket (0,1,0) r3_8input
private theorem r3_8m010shape : ∀ t∈r3_8m010, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r3_8m010z0 : projection projectTab 4 r3_8m010=0 := by decide +kernel
private theorem r3_8m010z1 : projection projectTab 11 r3_8m010=0 := by decide +kernel
private theorem r3_8m010z2 : projection projectTab 18 r3_8m010=0 := by decide +kernel
private theorem r3_8m010z3 : projection projectTab 25 r3_8m010=0 := by decide +kernel
private theorem r3_8m010z4 : projection projectTab 32 r3_8m010=0 := by decide +kernel
private theorem r3_8m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_8m010=0 := by
  apply bucket_cert u h 4 r3_8m010 r3_8m010shape
  intro j
  fin_cases j
  · exact r3_8m010z0
  · exact r3_8m010z1
  · exact r3_8m010z2
  · exact r3_8m010z3
  · exact r3_8m010z4
private def r3_8m100 := bucket (1,0,0) r3_8input
private theorem r3_8m100shape : ∀ t∈r3_8m100, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r3_8m100z0 : projection projectTab 3 r3_8m100=0 := by decide +kernel
private theorem r3_8m100z1 : projection projectTab 10 r3_8m100=0 := by decide +kernel
private theorem r3_8m100z2 : projection projectTab 17 r3_8m100=0 := by decide +kernel
private theorem r3_8m100z3 : projection projectTab 24 r3_8m100=0 := by decide +kernel
private theorem r3_8m100z4 : projection projectTab 31 r3_8m100=0 := by decide +kernel
private theorem r3_8m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_8m100=0 := by
  apply bucket_cert u h 3 r3_8m100 r3_8m100shape
  intro j
  fin_cases j
  · exact r3_8m100z0
  · exact r3_8m100z1
  · exact r3_8m100z2
  · exact r3_8m100z3
  · exact r3_8m100z4
private def r3_8set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_8covers : ∀ t∈r3_8input, t.1∈r3_8set := by decide +kernel
theorem r3_8scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 8=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_8set r3_8covers
  intro t ht
  simp only [r3_8set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_8m010value u (published_root u H)
  · exact r3_8m100value u (published_root u H)
theorem candRow3_8 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 8=0 := by
  have e:=r3_8scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_9input := discrepancy 3 9 []
private def r3_9m010 := bucket (0,1,0) r3_9input
private theorem r3_9m010shape : ∀ t∈r3_9m010, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r3_9m010z0 : projection projectTab 3 r3_9m010=0 := by decide +kernel
private theorem r3_9m010z1 : projection projectTab 10 r3_9m010=0 := by decide +kernel
private theorem r3_9m010z2 : projection projectTab 17 r3_9m010=0 := by decide +kernel
private theorem r3_9m010z3 : projection projectTab 24 r3_9m010=0 := by decide +kernel
private theorem r3_9m010z4 : projection projectTab 31 r3_9m010=0 := by decide +kernel
private theorem r3_9m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_9m010=0 := by
  apply bucket_cert u h 3 r3_9m010 r3_9m010shape
  intro j
  fin_cases j
  · exact r3_9m010z0
  · exact r3_9m010z1
  · exact r3_9m010z2
  · exact r3_9m010z3
  · exact r3_9m010z4
private def r3_9m100 := bucket (1,0,0) r3_9input
private theorem r3_9m100shape : ∀ t∈r3_9m100, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_9m100z0 : projection projectTab 2 r3_9m100=0 := by decide +kernel
private theorem r3_9m100z1 : projection projectTab 9 r3_9m100=0 := by decide +kernel
private theorem r3_9m100z2 : projection projectTab 16 r3_9m100=0 := by decide +kernel
private theorem r3_9m100z3 : projection projectTab 23 r3_9m100=0 := by decide +kernel
private theorem r3_9m100z4 : projection projectTab 30 r3_9m100=0 := by decide +kernel
private theorem r3_9m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_9m100=0 := by
  apply bucket_cert u h 2 r3_9m100 r3_9m100shape
  intro j
  fin_cases j
  · exact r3_9m100z0
  · exact r3_9m100z1
  · exact r3_9m100z2
  · exact r3_9m100z3
  · exact r3_9m100z4
private def r3_9set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_9covers : ∀ t∈r3_9input, t.1∈r3_9set := by decide +kernel
theorem r3_9scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 9=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_9set r3_9covers
  intro t ht
  simp only [r3_9set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_9m010value u (published_root u H)
  · exact r3_9m100value u (published_root u H)
theorem candRow3_9 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 9=0 := by
  have e:=r3_9scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r3_10input := discrepancy 3 10 []
private def r3_10m010 := bucket (0,1,0) r3_10input
private theorem r3_10m010shape : ∀ t∈r3_10m010, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r3_10m010z0 : projection projectTab 2 r3_10m010=0 := by decide +kernel
private theorem r3_10m010z1 : projection projectTab 9 r3_10m010=0 := by decide +kernel
private theorem r3_10m010z2 : projection projectTab 16 r3_10m010=0 := by decide +kernel
private theorem r3_10m010z3 : projection projectTab 23 r3_10m010=0 := by decide +kernel
private theorem r3_10m010z4 : projection projectTab 30 r3_10m010=0 := by decide +kernel
private theorem r3_10m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_10m010=0 := by
  apply bucket_cert u h 2 r3_10m010 r3_10m010shape
  intro j
  fin_cases j
  · exact r3_10m010z0
  · exact r3_10m010z1
  · exact r3_10m010z2
  · exact r3_10m010z3
  · exact r3_10m010z4
private def r3_10m100 := bucket (1,0,0) r3_10input
private theorem r3_10m100shape : ∀ t∈r3_10m100, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r3_10m100z0 : projection projectTab 1 r3_10m100=0 := by decide +kernel
private theorem r3_10m100z1 : projection projectTab 8 r3_10m100=0 := by decide +kernel
private theorem r3_10m100z2 : projection projectTab 15 r3_10m100=0 := by decide +kernel
private theorem r3_10m100z3 : projection projectTab 22 r3_10m100=0 := by decide +kernel
private theorem r3_10m100z4 : projection projectTab 29 r3_10m100=0 := by decide +kernel
private theorem r3_10m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r3_10m100=0 := by
  apply bucket_cert u h 1 r3_10m100 r3_10m100shape
  intro j
  fin_cases j
  · exact r3_10m100z0
  · exact r3_10m100z1
  · exact r3_10m100z2
  · exact r3_10m100z3
  · exact r3_10m100z4
private def r3_10set : Finset PM := {(0,1,0),(1,0,0)}
private theorem r3_10covers : ∀ t∈r3_10input, t.1∈r3_10set := by decide +kernel
theorem r3_10scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 10=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r3_10set r3_10covers
  intro t ht
  simp only [r3_10set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact r3_10m010value u (published_root u H)
  · exact r3_10m100value u (published_root u H)
theorem candRow3_10 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 3 10=0 := by
  have e:=r3_10scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
