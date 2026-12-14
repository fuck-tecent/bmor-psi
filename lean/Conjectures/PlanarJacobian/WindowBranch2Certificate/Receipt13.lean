import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r1_1input := discrepancy 1 1 []
private def r1_1set : Finset PM := {}
private theorem r1_1covers : ∀ t∈r1_1input, t.1∈r1_1set := by decide +kernel
theorem r1_1scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 1=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_1set r1_1covers
  intro t ht
  exact (Finset.notMem_empty t ht).elim
theorem candRow1_1 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 1=0 := by
  have e:=r1_1scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_2input := discrepancy 1 2 []
private def r1_2m010 := bucket (0,1,0) r1_2input
private theorem r1_2m010shape : ∀ t∈r1_2m010, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_2m010z0 : projection projectTab 3 r1_2m010=0 := by decide +kernel
private theorem r1_2m010z1 : projection projectTab 10 r1_2m010=0 := by decide +kernel
private theorem r1_2m010z2 : projection projectTab 17 r1_2m010=0 := by decide +kernel
private theorem r1_2m010z3 : projection projectTab 24 r1_2m010=0 := by decide +kernel
private theorem r1_2m010z4 : projection projectTab 31 r1_2m010=0 := by decide +kernel
private theorem r1_2m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m010=0 := by
  apply bucket_cert u h 3 r1_2m010 r1_2m010shape
  intro j
  fin_cases j
  · exact r1_2m010z0
  · exact r1_2m010z1
  · exact r1_2m010z2
  · exact r1_2m010z3
  · exact r1_2m010z4
private def r1_2m011 := bucket (0,1,1) r1_2input
private theorem r1_2m011shape : ∀ t∈r1_2m011, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_2m011z0 : projection projectTab 5 r1_2m011=0 := by decide +kernel
private theorem r1_2m011z1 : projection projectTab 12 r1_2m011=0 := by decide +kernel
private theorem r1_2m011z2 : projection projectTab 19 r1_2m011=0 := by decide +kernel
private theorem r1_2m011z3 : projection projectTab 26 r1_2m011=0 := by decide +kernel
private theorem r1_2m011z4 : projection projectTab 33 r1_2m011=0 := by decide +kernel
private theorem r1_2m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m011=0 := by
  apply bucket_cert u h 5 r1_2m011 r1_2m011shape
  intro j
  fin_cases j
  · exact r1_2m011z0
  · exact r1_2m011z1
  · exact r1_2m011z2
  · exact r1_2m011z3
  · exact r1_2m011z4
private def r1_2m030 := bucket (0,3,0) r1_2input
private theorem r1_2m030shape : ∀ t∈r1_2m030, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_2m030z0 : projection projectTab 2 r1_2m030=0 := by decide +kernel
private theorem r1_2m030z1 : projection projectTab 9 r1_2m030=0 := by decide +kernel
private theorem r1_2m030z2 : projection projectTab 16 r1_2m030=0 := by decide +kernel
private theorem r1_2m030z3 : projection projectTab 23 r1_2m030=0 := by decide +kernel
private theorem r1_2m030z4 : projection projectTab 30 r1_2m030=0 := by decide +kernel
private theorem r1_2m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m030=0 := by
  apply bucket_cert u h 2 r1_2m030 r1_2m030shape
  intro j
  fin_cases j
  · exact r1_2m030z0
  · exact r1_2m030z1
  · exact r1_2m030z2
  · exact r1_2m030z3
  · exact r1_2m030z4
private def r1_2m100 := bucket (1,0,0) r1_2input
private theorem r1_2m100shape : ∀ t∈r1_2m100, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_2m100z0 : projection projectTab 2 r1_2m100=0 := by decide +kernel
private theorem r1_2m100z1 : projection projectTab 9 r1_2m100=0 := by decide +kernel
private theorem r1_2m100z2 : projection projectTab 16 r1_2m100=0 := by decide +kernel
private theorem r1_2m100z3 : projection projectTab 23 r1_2m100=0 := by decide +kernel
private theorem r1_2m100z4 : projection projectTab 30 r1_2m100=0 := by decide +kernel
private theorem r1_2m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m100=0 := by
  apply bucket_cert u h 2 r1_2m100 r1_2m100shape
  intro j
  fin_cases j
  · exact r1_2m100z0
  · exact r1_2m100z1
  · exact r1_2m100z2
  · exact r1_2m100z3
  · exact r1_2m100z4
private def r1_2m101 := bucket (1,0,1) r1_2input
private theorem r1_2m101shape : ∀ t∈r1_2m101, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_2m101z0 : projection projectTab 4 r1_2m101=0 := by decide +kernel
private theorem r1_2m101z1 : projection projectTab 11 r1_2m101=0 := by decide +kernel
private theorem r1_2m101z2 : projection projectTab 18 r1_2m101=0 := by decide +kernel
private theorem r1_2m101z3 : projection projectTab 25 r1_2m101=0 := by decide +kernel
private theorem r1_2m101z4 : projection projectTab 32 r1_2m101=0 := by decide +kernel
private theorem r1_2m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m101=0 := by
  apply bucket_cert u h 4 r1_2m101 r1_2m101shape
  intro j
  fin_cases j
  · exact r1_2m101z0
  · exact r1_2m101z1
  · exact r1_2m101z2
  · exact r1_2m101z3
  · exact r1_2m101z4
private def r1_2m120 := bucket (1,2,0) r1_2input
private theorem r1_2m120shape : ∀ t∈r1_2m120, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_2m120z0 : projection projectTab 1 r1_2m120=0 := by decide +kernel
private theorem r1_2m120z1 : projection projectTab 8 r1_2m120=0 := by decide +kernel
private theorem r1_2m120z2 : projection projectTab 15 r1_2m120=0 := by decide +kernel
private theorem r1_2m120z3 : projection projectTab 22 r1_2m120=0 := by decide +kernel
private theorem r1_2m120z4 : projection projectTab 29 r1_2m120=0 := by decide +kernel
private theorem r1_2m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m120=0 := by
  apply bucket_cert u h 1 r1_2m120 r1_2m120shape
  intro j
  fin_cases j
  · exact r1_2m120z0
  · exact r1_2m120z1
  · exact r1_2m120z2
  · exact r1_2m120z3
  · exact r1_2m120z4
private def r1_2m210 := bucket (2,1,0) r1_2input
private theorem r1_2m210shape : ∀ t∈r1_2m210, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_2m210z0 : projection projectTab 0 r1_2m210=0 := by decide +kernel
private theorem r1_2m210z1 : projection projectTab 7 r1_2m210=0 := by decide +kernel
private theorem r1_2m210z2 : projection projectTab 14 r1_2m210=0 := by decide +kernel
private theorem r1_2m210z3 : projection projectTab 21 r1_2m210=0 := by decide +kernel
private theorem r1_2m210z4 : projection projectTab 28 r1_2m210=0 := by decide +kernel
private theorem r1_2m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m210=0 := by
  apply bucket_cert u h 0 r1_2m210 r1_2m210shape
  intro j
  fin_cases j
  · exact r1_2m210z0
  · exact r1_2m210z1
  · exact r1_2m210z2
  · exact r1_2m210z3
  · exact r1_2m210z4
private def r1_2m300 := bucket (3,0,0) r1_2input
private theorem r1_2m300shape : ∀ t∈r1_2m300, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_2m300z0 : projection projectTab 6 r1_2m300=0 := by decide +kernel
private theorem r1_2m300z1 : projection projectTab 13 r1_2m300=0 := by decide +kernel
private theorem r1_2m300z2 : projection projectTab 20 r1_2m300=0 := by decide +kernel
private theorem r1_2m300z3 : projection projectTab 27 r1_2m300=0 := by decide +kernel
private theorem r1_2m300z4 : projection projectTab 34 r1_2m300=0 := by decide +kernel
private theorem r1_2m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_2m300=0 := by
  apply bucket_cert u h 6 r1_2m300 r1_2m300shape
  intro j
  fin_cases j
  · exact r1_2m300z0
  · exact r1_2m300z1
  · exact r1_2m300z2
  · exact r1_2m300z3
  · exact r1_2m300z4
private def r1_2set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_2covers : ∀ t∈r1_2input, t.1∈r1_2set := by decide +kernel
theorem r1_2scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 2=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_2set r1_2covers
  intro t ht
  simp only [r1_2set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_2m010value u (published_root u H)
  · exact r1_2m011value u (published_root u H)
  · exact r1_2m030value u (published_root u H)
  · exact r1_2m100value u (published_root u H)
  · exact r1_2m101value u (published_root u H)
  · exact r1_2m120value u (published_root u H)
  · exact r1_2m210value u (published_root u H)
  · exact r1_2m300value u (published_root u H)
theorem candRow1_2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 2=0 := by
  have e:=r1_2scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_3input := discrepancy 1 3 []
private def r1_3m010 := bucket (0,1,0) r1_3input
private theorem r1_3m010shape : ∀ t∈r1_3m010, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_3m010z0 : projection projectTab 2 r1_3m010=0 := by decide +kernel
private theorem r1_3m010z1 : projection projectTab 9 r1_3m010=0 := by decide +kernel
private theorem r1_3m010z2 : projection projectTab 16 r1_3m010=0 := by decide +kernel
private theorem r1_3m010z3 : projection projectTab 23 r1_3m010=0 := by decide +kernel
private theorem r1_3m010z4 : projection projectTab 30 r1_3m010=0 := by decide +kernel
private theorem r1_3m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m010=0 := by
  apply bucket_cert u h 2 r1_3m010 r1_3m010shape
  intro j
  fin_cases j
  · exact r1_3m010z0
  · exact r1_3m010z1
  · exact r1_3m010z2
  · exact r1_3m010z3
  · exact r1_3m010z4
private def r1_3m011 := bucket (0,1,1) r1_3input
private theorem r1_3m011shape : ∀ t∈r1_3m011, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_3m011z0 : projection projectTab 4 r1_3m011=0 := by decide +kernel
private theorem r1_3m011z1 : projection projectTab 11 r1_3m011=0 := by decide +kernel
private theorem r1_3m011z2 : projection projectTab 18 r1_3m011=0 := by decide +kernel
private theorem r1_3m011z3 : projection projectTab 25 r1_3m011=0 := by decide +kernel
private theorem r1_3m011z4 : projection projectTab 32 r1_3m011=0 := by decide +kernel
private theorem r1_3m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m011=0 := by
  apply bucket_cert u h 4 r1_3m011 r1_3m011shape
  intro j
  fin_cases j
  · exact r1_3m011z0
  · exact r1_3m011z1
  · exact r1_3m011z2
  · exact r1_3m011z3
  · exact r1_3m011z4
private def r1_3m030 := bucket (0,3,0) r1_3input
private theorem r1_3m030shape : ∀ t∈r1_3m030, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_3m030z0 : projection projectTab 1 r1_3m030=0 := by decide +kernel
private theorem r1_3m030z1 : projection projectTab 8 r1_3m030=0 := by decide +kernel
private theorem r1_3m030z2 : projection projectTab 15 r1_3m030=0 := by decide +kernel
private theorem r1_3m030z3 : projection projectTab 22 r1_3m030=0 := by decide +kernel
private theorem r1_3m030z4 : projection projectTab 29 r1_3m030=0 := by decide +kernel
private theorem r1_3m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m030=0 := by
  apply bucket_cert u h 1 r1_3m030 r1_3m030shape
  intro j
  fin_cases j
  · exact r1_3m030z0
  · exact r1_3m030z1
  · exact r1_3m030z2
  · exact r1_3m030z3
  · exact r1_3m030z4
private def r1_3m100 := bucket (1,0,0) r1_3input
private theorem r1_3m100shape : ∀ t∈r1_3m100, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_3m100z0 : projection projectTab 1 r1_3m100=0 := by decide +kernel
private theorem r1_3m100z1 : projection projectTab 8 r1_3m100=0 := by decide +kernel
private theorem r1_3m100z2 : projection projectTab 15 r1_3m100=0 := by decide +kernel
private theorem r1_3m100z3 : projection projectTab 22 r1_3m100=0 := by decide +kernel
private theorem r1_3m100z4 : projection projectTab 29 r1_3m100=0 := by decide +kernel
private theorem r1_3m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m100=0 := by
  apply bucket_cert u h 1 r1_3m100 r1_3m100shape
  intro j
  fin_cases j
  · exact r1_3m100z0
  · exact r1_3m100z1
  · exact r1_3m100z2
  · exact r1_3m100z3
  · exact r1_3m100z4
private def r1_3m101 := bucket (1,0,1) r1_3input
private theorem r1_3m101shape : ∀ t∈r1_3m101, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_3m101z0 : projection projectTab 3 r1_3m101=0 := by decide +kernel
private theorem r1_3m101z1 : projection projectTab 10 r1_3m101=0 := by decide +kernel
private theorem r1_3m101z2 : projection projectTab 17 r1_3m101=0 := by decide +kernel
private theorem r1_3m101z3 : projection projectTab 24 r1_3m101=0 := by decide +kernel
private theorem r1_3m101z4 : projection projectTab 31 r1_3m101=0 := by decide +kernel
private theorem r1_3m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m101=0 := by
  apply bucket_cert u h 3 r1_3m101 r1_3m101shape
  intro j
  fin_cases j
  · exact r1_3m101z0
  · exact r1_3m101z1
  · exact r1_3m101z2
  · exact r1_3m101z3
  · exact r1_3m101z4
private def r1_3m120 := bucket (1,2,0) r1_3input
private theorem r1_3m120shape : ∀ t∈r1_3m120, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_3m120z0 : projection projectTab 0 r1_3m120=0 := by decide +kernel
private theorem r1_3m120z1 : projection projectTab 7 r1_3m120=0 := by decide +kernel
private theorem r1_3m120z2 : projection projectTab 14 r1_3m120=0 := by decide +kernel
private theorem r1_3m120z3 : projection projectTab 21 r1_3m120=0 := by decide +kernel
private theorem r1_3m120z4 : projection projectTab 28 r1_3m120=0 := by decide +kernel
private theorem r1_3m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m120=0 := by
  apply bucket_cert u h 0 r1_3m120 r1_3m120shape
  intro j
  fin_cases j
  · exact r1_3m120z0
  · exact r1_3m120z1
  · exact r1_3m120z2
  · exact r1_3m120z3
  · exact r1_3m120z4
private def r1_3m210 := bucket (2,1,0) r1_3input
private theorem r1_3m210shape : ∀ t∈r1_3m210, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_3m210z0 : projection projectTab 6 r1_3m210=0 := by decide +kernel
private theorem r1_3m210z1 : projection projectTab 13 r1_3m210=0 := by decide +kernel
private theorem r1_3m210z2 : projection projectTab 20 r1_3m210=0 := by decide +kernel
private theorem r1_3m210z3 : projection projectTab 27 r1_3m210=0 := by decide +kernel
private theorem r1_3m210z4 : projection projectTab 34 r1_3m210=0 := by decide +kernel
private theorem r1_3m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m210=0 := by
  apply bucket_cert u h 6 r1_3m210 r1_3m210shape
  intro j
  fin_cases j
  · exact r1_3m210z0
  · exact r1_3m210z1
  · exact r1_3m210z2
  · exact r1_3m210z3
  · exact r1_3m210z4
private def r1_3m300 := bucket (3,0,0) r1_3input
private theorem r1_3m300shape : ∀ t∈r1_3m300, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_3m300z0 : projection projectTab 5 r1_3m300=0 := by decide +kernel
private theorem r1_3m300z1 : projection projectTab 12 r1_3m300=0 := by decide +kernel
private theorem r1_3m300z2 : projection projectTab 19 r1_3m300=0 := by decide +kernel
private theorem r1_3m300z3 : projection projectTab 26 r1_3m300=0 := by decide +kernel
private theorem r1_3m300z4 : projection projectTab 33 r1_3m300=0 := by decide +kernel
private theorem r1_3m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_3m300=0 := by
  apply bucket_cert u h 5 r1_3m300 r1_3m300shape
  intro j
  fin_cases j
  · exact r1_3m300z0
  · exact r1_3m300z1
  · exact r1_3m300z2
  · exact r1_3m300z3
  · exact r1_3m300z4
private def r1_3set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_3covers : ∀ t∈r1_3input, t.1∈r1_3set := by decide +kernel
theorem r1_3scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 3=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_3set r1_3covers
  intro t ht
  simp only [r1_3set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_3m010value u (published_root u H)
  · exact r1_3m011value u (published_root u H)
  · exact r1_3m030value u (published_root u H)
  · exact r1_3m100value u (published_root u H)
  · exact r1_3m101value u (published_root u H)
  · exact r1_3m120value u (published_root u H)
  · exact r1_3m210value u (published_root u H)
  · exact r1_3m300value u (published_root u H)
theorem candRow1_3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 3=0 := by
  have e:=r1_3scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_4input := discrepancy 1 4 []
private def r1_4m010 := bucket (0,1,0) r1_4input
private theorem r1_4m010shape : ∀ t∈r1_4m010, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_4m010z0 : projection projectTab 1 r1_4m010=0 := by decide +kernel
private theorem r1_4m010z1 : projection projectTab 8 r1_4m010=0 := by decide +kernel
private theorem r1_4m010z2 : projection projectTab 15 r1_4m010=0 := by decide +kernel
private theorem r1_4m010z3 : projection projectTab 22 r1_4m010=0 := by decide +kernel
private theorem r1_4m010z4 : projection projectTab 29 r1_4m010=0 := by decide +kernel
private theorem r1_4m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m010=0 := by
  apply bucket_cert u h 1 r1_4m010 r1_4m010shape
  intro j
  fin_cases j
  · exact r1_4m010z0
  · exact r1_4m010z1
  · exact r1_4m010z2
  · exact r1_4m010z3
  · exact r1_4m010z4
private def r1_4m011 := bucket (0,1,1) r1_4input
private theorem r1_4m011shape : ∀ t∈r1_4m011, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_4m011z0 : projection projectTab 3 r1_4m011=0 := by decide +kernel
private theorem r1_4m011z1 : projection projectTab 10 r1_4m011=0 := by decide +kernel
private theorem r1_4m011z2 : projection projectTab 17 r1_4m011=0 := by decide +kernel
private theorem r1_4m011z3 : projection projectTab 24 r1_4m011=0 := by decide +kernel
private theorem r1_4m011z4 : projection projectTab 31 r1_4m011=0 := by decide +kernel
private theorem r1_4m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m011=0 := by
  apply bucket_cert u h 3 r1_4m011 r1_4m011shape
  intro j
  fin_cases j
  · exact r1_4m011z0
  · exact r1_4m011z1
  · exact r1_4m011z2
  · exact r1_4m011z3
  · exact r1_4m011z4
private def r1_4m030 := bucket (0,3,0) r1_4input
private theorem r1_4m030shape : ∀ t∈r1_4m030, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_4m030z0 : projection projectTab 0 r1_4m030=0 := by decide +kernel
private theorem r1_4m030z1 : projection projectTab 7 r1_4m030=0 := by decide +kernel
private theorem r1_4m030z2 : projection projectTab 14 r1_4m030=0 := by decide +kernel
private theorem r1_4m030z3 : projection projectTab 21 r1_4m030=0 := by decide +kernel
private theorem r1_4m030z4 : projection projectTab 28 r1_4m030=0 := by decide +kernel
private theorem r1_4m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m030=0 := by
  apply bucket_cert u h 0 r1_4m030 r1_4m030shape
  intro j
  fin_cases j
  · exact r1_4m030z0
  · exact r1_4m030z1
  · exact r1_4m030z2
  · exact r1_4m030z3
  · exact r1_4m030z4
private def r1_4m100 := bucket (1,0,0) r1_4input
private theorem r1_4m100shape : ∀ t∈r1_4m100, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_4m100z0 : projection projectTab 0 r1_4m100=0 := by decide +kernel
private theorem r1_4m100z1 : projection projectTab 7 r1_4m100=0 := by decide +kernel
private theorem r1_4m100z2 : projection projectTab 14 r1_4m100=0 := by decide +kernel
private theorem r1_4m100z3 : projection projectTab 21 r1_4m100=0 := by decide +kernel
private theorem r1_4m100z4 : projection projectTab 28 r1_4m100=0 := by decide +kernel
private theorem r1_4m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m100=0 := by
  apply bucket_cert u h 0 r1_4m100 r1_4m100shape
  intro j
  fin_cases j
  · exact r1_4m100z0
  · exact r1_4m100z1
  · exact r1_4m100z2
  · exact r1_4m100z3
  · exact r1_4m100z4
private def r1_4m101 := bucket (1,0,1) r1_4input
private theorem r1_4m101shape : ∀ t∈r1_4m101, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_4m101z0 : projection projectTab 2 r1_4m101=0 := by decide +kernel
private theorem r1_4m101z1 : projection projectTab 9 r1_4m101=0 := by decide +kernel
private theorem r1_4m101z2 : projection projectTab 16 r1_4m101=0 := by decide +kernel
private theorem r1_4m101z3 : projection projectTab 23 r1_4m101=0 := by decide +kernel
private theorem r1_4m101z4 : projection projectTab 30 r1_4m101=0 := by decide +kernel
private theorem r1_4m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m101=0 := by
  apply bucket_cert u h 2 r1_4m101 r1_4m101shape
  intro j
  fin_cases j
  · exact r1_4m101z0
  · exact r1_4m101z1
  · exact r1_4m101z2
  · exact r1_4m101z3
  · exact r1_4m101z4
private def r1_4m120 := bucket (1,2,0) r1_4input
private theorem r1_4m120shape : ∀ t∈r1_4m120, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_4m120z0 : projection projectTab 6 r1_4m120=0 := by decide +kernel
private theorem r1_4m120z1 : projection projectTab 13 r1_4m120=0 := by decide +kernel
private theorem r1_4m120z2 : projection projectTab 20 r1_4m120=0 := by decide +kernel
private theorem r1_4m120z3 : projection projectTab 27 r1_4m120=0 := by decide +kernel
private theorem r1_4m120z4 : projection projectTab 34 r1_4m120=0 := by decide +kernel
private theorem r1_4m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m120=0 := by
  apply bucket_cert u h 6 r1_4m120 r1_4m120shape
  intro j
  fin_cases j
  · exact r1_4m120z0
  · exact r1_4m120z1
  · exact r1_4m120z2
  · exact r1_4m120z3
  · exact r1_4m120z4
private def r1_4m210 := bucket (2,1,0) r1_4input
private theorem r1_4m210shape : ∀ t∈r1_4m210, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_4m210z0 : projection projectTab 5 r1_4m210=0 := by decide +kernel
private theorem r1_4m210z1 : projection projectTab 12 r1_4m210=0 := by decide +kernel
private theorem r1_4m210z2 : projection projectTab 19 r1_4m210=0 := by decide +kernel
private theorem r1_4m210z3 : projection projectTab 26 r1_4m210=0 := by decide +kernel
private theorem r1_4m210z4 : projection projectTab 33 r1_4m210=0 := by decide +kernel
private theorem r1_4m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m210=0 := by
  apply bucket_cert u h 5 r1_4m210 r1_4m210shape
  intro j
  fin_cases j
  · exact r1_4m210z0
  · exact r1_4m210z1
  · exact r1_4m210z2
  · exact r1_4m210z3
  · exact r1_4m210z4
private def r1_4m300 := bucket (3,0,0) r1_4input
private theorem r1_4m300shape : ∀ t∈r1_4m300, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_4m300z0 : projection projectTab 4 r1_4m300=0 := by decide +kernel
private theorem r1_4m300z1 : projection projectTab 11 r1_4m300=0 := by decide +kernel
private theorem r1_4m300z2 : projection projectTab 18 r1_4m300=0 := by decide +kernel
private theorem r1_4m300z3 : projection projectTab 25 r1_4m300=0 := by decide +kernel
private theorem r1_4m300z4 : projection projectTab 32 r1_4m300=0 := by decide +kernel
private theorem r1_4m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_4m300=0 := by
  apply bucket_cert u h 4 r1_4m300 r1_4m300shape
  intro j
  fin_cases j
  · exact r1_4m300z0
  · exact r1_4m300z1
  · exact r1_4m300z2
  · exact r1_4m300z3
  · exact r1_4m300z4
private def r1_4set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_4covers : ∀ t∈r1_4input, t.1∈r1_4set := by decide +kernel
theorem r1_4scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 4=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_4set r1_4covers
  intro t ht
  simp only [r1_4set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_4m010value u (published_root u H)
  · exact r1_4m011value u (published_root u H)
  · exact r1_4m030value u (published_root u H)
  · exact r1_4m100value u (published_root u H)
  · exact r1_4m101value u (published_root u H)
  · exact r1_4m120value u (published_root u H)
  · exact r1_4m210value u (published_root u H)
  · exact r1_4m300value u (published_root u H)
theorem candRow1_4 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 4=0 := by
  have e:=r1_4scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
