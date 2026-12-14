import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r4_2input := discrepancy 4 2 oneTarget
private def r4_2m000 := bucket (0,0,0) r4_2input
private theorem r4_2m000shape : ∀ t∈r4_2m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r4_2m000z0 : projection projectTab 0 r4_2m000=0 := by decide +kernel
private theorem r4_2m000z1 : projection projectTab 7 r4_2m000=0 := by decide +kernel
private theorem r4_2m000z2 : projection projectTab 14 r4_2m000=0 := by decide +kernel
private theorem r4_2m000z3 : projection projectTab 21 r4_2m000=0 := by decide +kernel
private theorem r4_2m000z4 : projection projectTab 28 r4_2m000=0 := by decide +kernel
private theorem r4_2m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_2m000=0 := by
  apply bucket_cert u h 0 r4_2m000 r4_2m000shape
  intro j
  fin_cases j
  · exact r4_2m000z0
  · exact r4_2m000z1
  · exact r4_2m000z2
  · exact r4_2m000z3
  · exact r4_2m000z4
private def r4_2set : Finset PM := {(0,0,0)}
private theorem r4_2covers : ∀ t∈r4_2input, t.1∈r4_2set := by decide +kernel
theorem r4_2scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 2=groupedValue u (W2Check.parMon r s h) oneTarget := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_2set r4_2covers
  intro t ht
  simp only [r4_2set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_2m000value u (published_root u H)
theorem candRow4_2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 2=1 := by
  have e:=r4_2scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  simpa [oneTarget,groupedValue,value,W2Check.parMon] using e
end W2Projection

namespace W2Projection
private def r4_3input := discrepancy 4 3 []
private def r4_3m000 := bucket (0,0,0) r4_3input
private theorem r4_3m000shape : ∀ t∈r4_3m000, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r4_3m000z0 : projection projectTab 6 r4_3m000=0 := by decide +kernel
private theorem r4_3m000z1 : projection projectTab 13 r4_3m000=0 := by decide +kernel
private theorem r4_3m000z2 : projection projectTab 20 r4_3m000=0 := by decide +kernel
private theorem r4_3m000z3 : projection projectTab 27 r4_3m000=0 := by decide +kernel
private theorem r4_3m000z4 : projection projectTab 34 r4_3m000=0 := by decide +kernel
private theorem r4_3m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_3m000=0 := by
  apply bucket_cert u h 6 r4_3m000 r4_3m000shape
  intro j
  fin_cases j
  · exact r4_3m000z0
  · exact r4_3m000z1
  · exact r4_3m000z2
  · exact r4_3m000z3
  · exact r4_3m000z4
private def r4_3set : Finset PM := {(0,0,0)}
private theorem r4_3covers : ∀ t∈r4_3input, t.1∈r4_3set := by decide +kernel
theorem r4_3scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 3=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_3set r4_3covers
  intro t ht
  simp only [r4_3set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_3m000value u (published_root u H)
theorem candRow4_3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 3=0 := by
  have e:=r4_3scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_4input := discrepancy 4 4 []
private def r4_4m000 := bucket (0,0,0) r4_4input
private theorem r4_4m000shape : ∀ t∈r4_4m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r4_4m000z0 : projection projectTab 5 r4_4m000=0 := by decide +kernel
private theorem r4_4m000z1 : projection projectTab 12 r4_4m000=0 := by decide +kernel
private theorem r4_4m000z2 : projection projectTab 19 r4_4m000=0 := by decide +kernel
private theorem r4_4m000z3 : projection projectTab 26 r4_4m000=0 := by decide +kernel
private theorem r4_4m000z4 : projection projectTab 33 r4_4m000=0 := by decide +kernel
private theorem r4_4m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_4m000=0 := by
  apply bucket_cert u h 5 r4_4m000 r4_4m000shape
  intro j
  fin_cases j
  · exact r4_4m000z0
  · exact r4_4m000z1
  · exact r4_4m000z2
  · exact r4_4m000z3
  · exact r4_4m000z4
private def r4_4set : Finset PM := {(0,0,0)}
private theorem r4_4covers : ∀ t∈r4_4input, t.1∈r4_4set := by decide +kernel
theorem r4_4scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 4=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_4set r4_4covers
  intro t ht
  simp only [r4_4set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_4m000value u (published_root u H)
theorem candRow4_4 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 4=0 := by
  have e:=r4_4scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r4_5input := discrepancy 4 5 []
private def r4_5m000 := bucket (0,0,0) r4_5input
private theorem r4_5m000shape : ∀ t∈r4_5m000, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r4_5m000z0 : projection projectTab 4 r4_5m000=0 := by decide +kernel
private theorem r4_5m000z1 : projection projectTab 11 r4_5m000=0 := by decide +kernel
private theorem r4_5m000z2 : projection projectTab 18 r4_5m000=0 := by decide +kernel
private theorem r4_5m000z3 : projection projectTab 25 r4_5m000=0 := by decide +kernel
private theorem r4_5m000z4 : projection projectTab 32 r4_5m000=0 := by decide +kernel
private theorem r4_5m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r4_5m000=0 := by
  apply bucket_cert u h 4 r4_5m000 r4_5m000shape
  intro j
  fin_cases j
  · exact r4_5m000z0
  · exact r4_5m000z1
  · exact r4_5m000z2
  · exact r4_5m000z3
  · exact r4_5m000z4
private def r4_5set : Finset PM := {(0,0,0)}
private theorem r4_5covers : ∀ t∈r4_5input, t.1∈r4_5set := by decide +kernel
theorem r4_5scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 5=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r4_5set r4_5covers
  intro t ht
  simp only [r4_5set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl
  · exact r4_5m000value u (published_root u H)
theorem candRow4_5 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 4 5=0 := by
  have e:=r4_5scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
