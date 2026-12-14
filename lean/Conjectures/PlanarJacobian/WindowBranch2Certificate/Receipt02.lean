import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r4_6input := discrepancy 4 6 []
private def r4_6m000 := bucket (0,0,0) r4_6input
private theorem r4_6m000shape : ∀ t∈r4_6m000, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r4_6m000z0 : projection projectTab 3 r4_6m000=0 := by decide +kernel
private theorem r4_6m000z1 : projection projectTab 10 r4_6m000=0 := by decide +kernel
private theorem r4_6m000z2 : projection projectTab 17 r4_6m000=0 := by decide +kernel
private theorem r4_6m000z3 : projection projectTab 24 r4_6m000=0 := by decide +kernel
private theorem r4_6m000z4 : projection projectTab 31 r4_6m000=0 := by decide +kernel
private theorem r4_6m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_6m000=0 := by
  apply bucket_cert u h 3 r4_6m000 r4_6m000shape
  intro j
  fin_cases j
  · exact r4_6m000z0
  · exact r4_6m000z1
  · exact r4_6m000z2
  · exact r4_6m000z3
  · exact r4_6m000z4
private def r4_6set : Finset PM := {(0,0,0)}
private theorem r4_6covers : ∀ t∈r4_6input, t.1∈r4_6set := by decide +kernel
theorem r4_6scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 6=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_6set r4_6covers
  intro t ht
  simp only [r4_6set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_6m000value u (published_root u H)
theorem candRow4_6 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 6=0 := by
  have e:=r4_6scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_7input := discrepancy 4 7 []
private def r4_7m000 := bucket (0,0,0) r4_7input
private theorem r4_7m000shape : ∀ t∈r4_7m000, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r4_7m000z0 : projection projectTab 2 r4_7m000=0 := by decide +kernel
private theorem r4_7m000z1 : projection projectTab 9 r4_7m000=0 := by decide +kernel
private theorem r4_7m000z2 : projection projectTab 16 r4_7m000=0 := by decide +kernel
private theorem r4_7m000z3 : projection projectTab 23 r4_7m000=0 := by decide +kernel
private theorem r4_7m000z4 : projection projectTab 30 r4_7m000=0 := by decide +kernel
private theorem r4_7m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_7m000=0 := by
  apply bucket_cert u h 2 r4_7m000 r4_7m000shape
  intro j
  fin_cases j
  · exact r4_7m000z0
  · exact r4_7m000z1
  · exact r4_7m000z2
  · exact r4_7m000z3
  · exact r4_7m000z4
private def r4_7set : Finset PM := {(0,0,0)}
private theorem r4_7covers : ∀ t∈r4_7input, t.1∈r4_7set := by decide +kernel
theorem r4_7scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 7=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_7set r4_7covers
  intro t ht
  simp only [r4_7set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_7m000value u (published_root u H)
theorem candRow4_7 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 7=0 := by
  have e:=r4_7scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_8input := discrepancy 4 8 []
private def r4_8m000 := bucket (0,0,0) r4_8input
private theorem r4_8m000shape : ∀ t∈r4_8m000, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r4_8m000z0 : projection projectTab 1 r4_8m000=0 := by decide +kernel
private theorem r4_8m000z1 : projection projectTab 8 r4_8m000=0 := by decide +kernel
private theorem r4_8m000z2 : projection projectTab 15 r4_8m000=0 := by decide +kernel
private theorem r4_8m000z3 : projection projectTab 22 r4_8m000=0 := by decide +kernel
private theorem r4_8m000z4 : projection projectTab 29 r4_8m000=0 := by decide +kernel
private theorem r4_8m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_8m000=0 := by
  apply bucket_cert u h 1 r4_8m000 r4_8m000shape
  intro j
  fin_cases j
  · exact r4_8m000z0
  · exact r4_8m000z1
  · exact r4_8m000z2
  · exact r4_8m000z3
  · exact r4_8m000z4
private def r4_8set : Finset PM := {(0,0,0)}
private theorem r4_8covers : ∀ t∈r4_8input, t.1∈r4_8set := by decide +kernel
theorem r4_8scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 8=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_8set r4_8covers
  intro t ht
  simp only [r4_8set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_8m000value u (published_root u H)
theorem candRow4_8 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 8=0 := by
  have e:=r4_8scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_9input := discrepancy 4 9 []
private def r4_9m000 := bucket (0,0,0) r4_9input
private theorem r4_9m000shape : ∀ t∈r4_9m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r4_9m000z0 : projection projectTab 0 r4_9m000=0 := by decide +kernel
private theorem r4_9m000z1 : projection projectTab 7 r4_9m000=0 := by decide +kernel
private theorem r4_9m000z2 : projection projectTab 14 r4_9m000=0 := by decide +kernel
private theorem r4_9m000z3 : projection projectTab 21 r4_9m000=0 := by decide +kernel
private theorem r4_9m000z4 : projection projectTab 28 r4_9m000=0 := by decide +kernel
private theorem r4_9m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_9m000=0 := by
  apply bucket_cert u h 0 r4_9m000 r4_9m000shape
  intro j
  fin_cases j
  · exact r4_9m000z0
  · exact r4_9m000z1
  · exact r4_9m000z2
  · exact r4_9m000z3
  · exact r4_9m000z4
private def r4_9set : Finset PM := {(0,0,0)}
private theorem r4_9covers : ∀ t∈r4_9input, t.1∈r4_9set := by decide +kernel
theorem r4_9scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 9=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_9set r4_9covers
  intro t ht
  simp only [r4_9set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_9m000value u (published_root u H)
theorem candRow4_9 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 9=0 := by
  have e:=r4_9scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
