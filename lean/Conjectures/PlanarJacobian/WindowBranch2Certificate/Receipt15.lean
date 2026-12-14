import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r1_9input := discrepancy 1 9 []
private def r1_9m010 := bucket (0,1,0) r1_9input
private theorem r1_9m010shape : ∀ t∈r1_9m010, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_9m010z0 : projection projectTab 3 r1_9m010=0 := by decide +kernel
private theorem r1_9m010z1 : projection projectTab 10 r1_9m010=0 := by decide +kernel
private theorem r1_9m010z2 : projection projectTab 17 r1_9m010=0 := by decide +kernel
private theorem r1_9m010z3 : projection projectTab 24 r1_9m010=0 := by decide +kernel
private theorem r1_9m010z4 : projection projectTab 31 r1_9m010=0 := by decide +kernel
private theorem r1_9m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m010=0 := by
  apply bucket_cert u h 3 r1_9m010 r1_9m010shape
  intro j
  fin_cases j
  · exact r1_9m010z0
  · exact r1_9m010z1
  · exact r1_9m010z2
  · exact r1_9m010z3
  · exact r1_9m010z4
private def r1_9m011 := bucket (0,1,1) r1_9input
private theorem r1_9m011shape : ∀ t∈r1_9m011, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_9m011z0 : projection projectTab 5 r1_9m011=0 := by decide +kernel
private theorem r1_9m011z1 : projection projectTab 12 r1_9m011=0 := by decide +kernel
private theorem r1_9m011z2 : projection projectTab 19 r1_9m011=0 := by decide +kernel
private theorem r1_9m011z3 : projection projectTab 26 r1_9m011=0 := by decide +kernel
private theorem r1_9m011z4 : projection projectTab 33 r1_9m011=0 := by decide +kernel
private theorem r1_9m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m011=0 := by
  apply bucket_cert u h 5 r1_9m011 r1_9m011shape
  intro j
  fin_cases j
  · exact r1_9m011z0
  · exact r1_9m011z1
  · exact r1_9m011z2
  · exact r1_9m011z3
  · exact r1_9m011z4
private def r1_9m030 := bucket (0,3,0) r1_9input
private theorem r1_9m030shape : ∀ t∈r1_9m030, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_9m030z0 : projection projectTab 2 r1_9m030=0 := by decide +kernel
private theorem r1_9m030z1 : projection projectTab 9 r1_9m030=0 := by decide +kernel
private theorem r1_9m030z2 : projection projectTab 16 r1_9m030=0 := by decide +kernel
private theorem r1_9m030z3 : projection projectTab 23 r1_9m030=0 := by decide +kernel
private theorem r1_9m030z4 : projection projectTab 30 r1_9m030=0 := by decide +kernel
private theorem r1_9m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m030=0 := by
  apply bucket_cert u h 2 r1_9m030 r1_9m030shape
  intro j
  fin_cases j
  · exact r1_9m030z0
  · exact r1_9m030z1
  · exact r1_9m030z2
  · exact r1_9m030z3
  · exact r1_9m030z4
private def r1_9m100 := bucket (1,0,0) r1_9input
private theorem r1_9m100shape : ∀ t∈r1_9m100, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_9m100z0 : projection projectTab 2 r1_9m100=0 := by decide +kernel
private theorem r1_9m100z1 : projection projectTab 9 r1_9m100=0 := by decide +kernel
private theorem r1_9m100z2 : projection projectTab 16 r1_9m100=0 := by decide +kernel
private theorem r1_9m100z3 : projection projectTab 23 r1_9m100=0 := by decide +kernel
private theorem r1_9m100z4 : projection projectTab 30 r1_9m100=0 := by decide +kernel
private theorem r1_9m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m100=0 := by
  apply bucket_cert u h 2 r1_9m100 r1_9m100shape
  intro j
  fin_cases j
  · exact r1_9m100z0
  · exact r1_9m100z1
  · exact r1_9m100z2
  · exact r1_9m100z3
  · exact r1_9m100z4
private def r1_9m101 := bucket (1,0,1) r1_9input
private theorem r1_9m101shape : ∀ t∈r1_9m101, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_9m101z0 : projection projectTab 4 r1_9m101=0 := by decide +kernel
private theorem r1_9m101z1 : projection projectTab 11 r1_9m101=0 := by decide +kernel
private theorem r1_9m101z2 : projection projectTab 18 r1_9m101=0 := by decide +kernel
private theorem r1_9m101z3 : projection projectTab 25 r1_9m101=0 := by decide +kernel
private theorem r1_9m101z4 : projection projectTab 32 r1_9m101=0 := by decide +kernel
private theorem r1_9m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m101=0 := by
  apply bucket_cert u h 4 r1_9m101 r1_9m101shape
  intro j
  fin_cases j
  · exact r1_9m101z0
  · exact r1_9m101z1
  · exact r1_9m101z2
  · exact r1_9m101z3
  · exact r1_9m101z4
private def r1_9m120 := bucket (1,2,0) r1_9input
private theorem r1_9m120shape : ∀ t∈r1_9m120, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_9m120z0 : projection projectTab 1 r1_9m120=0 := by decide +kernel
private theorem r1_9m120z1 : projection projectTab 8 r1_9m120=0 := by decide +kernel
private theorem r1_9m120z2 : projection projectTab 15 r1_9m120=0 := by decide +kernel
private theorem r1_9m120z3 : projection projectTab 22 r1_9m120=0 := by decide +kernel
private theorem r1_9m120z4 : projection projectTab 29 r1_9m120=0 := by decide +kernel
private theorem r1_9m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m120=0 := by
  apply bucket_cert u h 1 r1_9m120 r1_9m120shape
  intro j
  fin_cases j
  · exact r1_9m120z0
  · exact r1_9m120z1
  · exact r1_9m120z2
  · exact r1_9m120z3
  · exact r1_9m120z4
private def r1_9m210 := bucket (2,1,0) r1_9input
private theorem r1_9m210shape : ∀ t∈r1_9m210, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_9m210z0 : projection projectTab 0 r1_9m210=0 := by decide +kernel
private theorem r1_9m210z1 : projection projectTab 7 r1_9m210=0 := by decide +kernel
private theorem r1_9m210z2 : projection projectTab 14 r1_9m210=0 := by decide +kernel
private theorem r1_9m210z3 : projection projectTab 21 r1_9m210=0 := by decide +kernel
private theorem r1_9m210z4 : projection projectTab 28 r1_9m210=0 := by decide +kernel
private theorem r1_9m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m210=0 := by
  apply bucket_cert u h 0 r1_9m210 r1_9m210shape
  intro j
  fin_cases j
  · exact r1_9m210z0
  · exact r1_9m210z1
  · exact r1_9m210z2
  · exact r1_9m210z3
  · exact r1_9m210z4
private def r1_9m300 := bucket (3,0,0) r1_9input
private theorem r1_9m300shape : ∀ t∈r1_9m300, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_9m300z0 : projection projectTab 6 r1_9m300=0 := by decide +kernel
private theorem r1_9m300z1 : projection projectTab 13 r1_9m300=0 := by decide +kernel
private theorem r1_9m300z2 : projection projectTab 20 r1_9m300=0 := by decide +kernel
private theorem r1_9m300z3 : projection projectTab 27 r1_9m300=0 := by decide +kernel
private theorem r1_9m300z4 : projection projectTab 34 r1_9m300=0 := by decide +kernel
private theorem r1_9m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_9m300=0 := by
  apply bucket_cert u h 6 r1_9m300 r1_9m300shape
  intro j
  fin_cases j
  · exact r1_9m300z0
  · exact r1_9m300z1
  · exact r1_9m300z2
  · exact r1_9m300z3
  · exact r1_9m300z4
private def r1_9set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_9covers : ∀ t∈r1_9input, t.1∈r1_9set := by decide +kernel
theorem r1_9scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 9=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_9set r1_9covers
  intro t ht
  simp only [r1_9set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_9m010value u (published_root u H)
  · exact r1_9m011value u (published_root u H)
  · exact r1_9m030value u (published_root u H)
  · exact r1_9m100value u (published_root u H)
  · exact r1_9m101value u (published_root u H)
  · exact r1_9m120value u (published_root u H)
  · exact r1_9m210value u (published_root u H)
  · exact r1_9m300value u (published_root u H)
theorem candRow1_9 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 9=0 := by
  have e:=r1_9scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_10input := discrepancy 1 10 []
private def r1_10m010 := bucket (0,1,0) r1_10input
private theorem r1_10m010shape : ∀ t∈r1_10m010, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_10m010z0 : projection projectTab 2 r1_10m010=0 := by decide +kernel
private theorem r1_10m010z1 : projection projectTab 9 r1_10m010=0 := by decide +kernel
private theorem r1_10m010z2 : projection projectTab 16 r1_10m010=0 := by decide +kernel
private theorem r1_10m010z3 : projection projectTab 23 r1_10m010=0 := by decide +kernel
private theorem r1_10m010z4 : projection projectTab 30 r1_10m010=0 := by decide +kernel
private theorem r1_10m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m010=0 := by
  apply bucket_cert u h 2 r1_10m010 r1_10m010shape
  intro j
  fin_cases j
  · exact r1_10m010z0
  · exact r1_10m010z1
  · exact r1_10m010z2
  · exact r1_10m010z3
  · exact r1_10m010z4
private def r1_10m011 := bucket (0,1,1) r1_10input
private theorem r1_10m011shape : ∀ t∈r1_10m011, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_10m011z0 : projection projectTab 4 r1_10m011=0 := by decide +kernel
private theorem r1_10m011z1 : projection projectTab 11 r1_10m011=0 := by decide +kernel
private theorem r1_10m011z2 : projection projectTab 18 r1_10m011=0 := by decide +kernel
private theorem r1_10m011z3 : projection projectTab 25 r1_10m011=0 := by decide +kernel
private theorem r1_10m011z4 : projection projectTab 32 r1_10m011=0 := by decide +kernel
private theorem r1_10m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m011=0 := by
  apply bucket_cert u h 4 r1_10m011 r1_10m011shape
  intro j
  fin_cases j
  · exact r1_10m011z0
  · exact r1_10m011z1
  · exact r1_10m011z2
  · exact r1_10m011z3
  · exact r1_10m011z4
private def r1_10m030 := bucket (0,3,0) r1_10input
private theorem r1_10m030shape : ∀ t∈r1_10m030, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_10m030z0 : projection projectTab 1 r1_10m030=0 := by decide +kernel
private theorem r1_10m030z1 : projection projectTab 8 r1_10m030=0 := by decide +kernel
private theorem r1_10m030z2 : projection projectTab 15 r1_10m030=0 := by decide +kernel
private theorem r1_10m030z3 : projection projectTab 22 r1_10m030=0 := by decide +kernel
private theorem r1_10m030z4 : projection projectTab 29 r1_10m030=0 := by decide +kernel
private theorem r1_10m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m030=0 := by
  apply bucket_cert u h 1 r1_10m030 r1_10m030shape
  intro j
  fin_cases j
  · exact r1_10m030z0
  · exact r1_10m030z1
  · exact r1_10m030z2
  · exact r1_10m030z3
  · exact r1_10m030z4
private def r1_10m100 := bucket (1,0,0) r1_10input
private theorem r1_10m100shape : ∀ t∈r1_10m100, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_10m100z0 : projection projectTab 1 r1_10m100=0 := by decide +kernel
private theorem r1_10m100z1 : projection projectTab 8 r1_10m100=0 := by decide +kernel
private theorem r1_10m100z2 : projection projectTab 15 r1_10m100=0 := by decide +kernel
private theorem r1_10m100z3 : projection projectTab 22 r1_10m100=0 := by decide +kernel
private theorem r1_10m100z4 : projection projectTab 29 r1_10m100=0 := by decide +kernel
private theorem r1_10m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m100=0 := by
  apply bucket_cert u h 1 r1_10m100 r1_10m100shape
  intro j
  fin_cases j
  · exact r1_10m100z0
  · exact r1_10m100z1
  · exact r1_10m100z2
  · exact r1_10m100z3
  · exact r1_10m100z4
private def r1_10m101 := bucket (1,0,1) r1_10input
private theorem r1_10m101shape : ∀ t∈r1_10m101, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_10m101z0 : projection projectTab 3 r1_10m101=0 := by decide +kernel
private theorem r1_10m101z1 : projection projectTab 10 r1_10m101=0 := by decide +kernel
private theorem r1_10m101z2 : projection projectTab 17 r1_10m101=0 := by decide +kernel
private theorem r1_10m101z3 : projection projectTab 24 r1_10m101=0 := by decide +kernel
private theorem r1_10m101z4 : projection projectTab 31 r1_10m101=0 := by decide +kernel
private theorem r1_10m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m101=0 := by
  apply bucket_cert u h 3 r1_10m101 r1_10m101shape
  intro j
  fin_cases j
  · exact r1_10m101z0
  · exact r1_10m101z1
  · exact r1_10m101z2
  · exact r1_10m101z3
  · exact r1_10m101z4
private def r1_10m120 := bucket (1,2,0) r1_10input
private theorem r1_10m120shape : ∀ t∈r1_10m120, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_10m120z0 : projection projectTab 0 r1_10m120=0 := by decide +kernel
private theorem r1_10m120z1 : projection projectTab 7 r1_10m120=0 := by decide +kernel
private theorem r1_10m120z2 : projection projectTab 14 r1_10m120=0 := by decide +kernel
private theorem r1_10m120z3 : projection projectTab 21 r1_10m120=0 := by decide +kernel
private theorem r1_10m120z4 : projection projectTab 28 r1_10m120=0 := by decide +kernel
private theorem r1_10m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m120=0 := by
  apply bucket_cert u h 0 r1_10m120 r1_10m120shape
  intro j
  fin_cases j
  · exact r1_10m120z0
  · exact r1_10m120z1
  · exact r1_10m120z2
  · exact r1_10m120z3
  · exact r1_10m120z4
private def r1_10m210 := bucket (2,1,0) r1_10input
private theorem r1_10m210shape : ∀ t∈r1_10m210, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_10m210z0 : projection projectTab 6 r1_10m210=0 := by decide +kernel
private theorem r1_10m210z1 : projection projectTab 13 r1_10m210=0 := by decide +kernel
private theorem r1_10m210z2 : projection projectTab 20 r1_10m210=0 := by decide +kernel
private theorem r1_10m210z3 : projection projectTab 27 r1_10m210=0 := by decide +kernel
private theorem r1_10m210z4 : projection projectTab 34 r1_10m210=0 := by decide +kernel
private theorem r1_10m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m210=0 := by
  apply bucket_cert u h 6 r1_10m210 r1_10m210shape
  intro j
  fin_cases j
  · exact r1_10m210z0
  · exact r1_10m210z1
  · exact r1_10m210z2
  · exact r1_10m210z3
  · exact r1_10m210z4
private def r1_10m300 := bucket (3,0,0) r1_10input
private theorem r1_10m300shape : ∀ t∈r1_10m300, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_10m300z0 : projection projectTab 5 r1_10m300=0 := by decide +kernel
private theorem r1_10m300z1 : projection projectTab 12 r1_10m300=0 := by decide +kernel
private theorem r1_10m300z2 : projection projectTab 19 r1_10m300=0 := by decide +kernel
private theorem r1_10m300z3 : projection projectTab 26 r1_10m300=0 := by decide +kernel
private theorem r1_10m300z4 : projection projectTab 33 r1_10m300=0 := by decide +kernel
private theorem r1_10m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_10m300=0 := by
  apply bucket_cert u h 5 r1_10m300 r1_10m300shape
  intro j
  fin_cases j
  · exact r1_10m300z0
  · exact r1_10m300z1
  · exact r1_10m300z2
  · exact r1_10m300z3
  · exact r1_10m300z4
private def r1_10set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_10covers : ∀ t∈r1_10input, t.1∈r1_10set := by decide +kernel
theorem r1_10scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 10=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_10set r1_10covers
  intro t ht
  simp only [r1_10set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_10m010value u (published_root u H)
  · exact r1_10m011value u (published_root u H)
  · exact r1_10m030value u (published_root u H)
  · exact r1_10m100value u (published_root u H)
  · exact r1_10m101value u (published_root u H)
  · exact r1_10m120value u (published_root u H)
  · exact r1_10m210value u (published_root u H)
  · exact r1_10m300value u (published_root u H)
theorem candRow1_10 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 10=0 := by
  have e:=r1_10scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_11input := discrepancy 1 11 []
private def r1_11m010 := bucket (0,1,0) r1_11input
private theorem r1_11m010shape : ∀ t∈r1_11m010, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_11m010z0 : projection projectTab 1 r1_11m010=0 := by decide +kernel
private theorem r1_11m010z1 : projection projectTab 8 r1_11m010=0 := by decide +kernel
private theorem r1_11m010z2 : projection projectTab 15 r1_11m010=0 := by decide +kernel
private theorem r1_11m010z3 : projection projectTab 22 r1_11m010=0 := by decide +kernel
private theorem r1_11m010z4 : projection projectTab 29 r1_11m010=0 := by decide +kernel
private theorem r1_11m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m010=0 := by
  apply bucket_cert u h 1 r1_11m010 r1_11m010shape
  intro j
  fin_cases j
  · exact r1_11m010z0
  · exact r1_11m010z1
  · exact r1_11m010z2
  · exact r1_11m010z3
  · exact r1_11m010z4
private def r1_11m011 := bucket (0,1,1) r1_11input
private theorem r1_11m011shape : ∀ t∈r1_11m011, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_11m011z0 : projection projectTab 3 r1_11m011=0 := by decide +kernel
private theorem r1_11m011z1 : projection projectTab 10 r1_11m011=0 := by decide +kernel
private theorem r1_11m011z2 : projection projectTab 17 r1_11m011=0 := by decide +kernel
private theorem r1_11m011z3 : projection projectTab 24 r1_11m011=0 := by decide +kernel
private theorem r1_11m011z4 : projection projectTab 31 r1_11m011=0 := by decide +kernel
private theorem r1_11m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m011=0 := by
  apply bucket_cert u h 3 r1_11m011 r1_11m011shape
  intro j
  fin_cases j
  · exact r1_11m011z0
  · exact r1_11m011z1
  · exact r1_11m011z2
  · exact r1_11m011z3
  · exact r1_11m011z4
private def r1_11m030 := bucket (0,3,0) r1_11input
private theorem r1_11m030shape : ∀ t∈r1_11m030, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_11m030z0 : projection projectTab 0 r1_11m030=0 := by decide +kernel
private theorem r1_11m030z1 : projection projectTab 7 r1_11m030=0 := by decide +kernel
private theorem r1_11m030z2 : projection projectTab 14 r1_11m030=0 := by decide +kernel
private theorem r1_11m030z3 : projection projectTab 21 r1_11m030=0 := by decide +kernel
private theorem r1_11m030z4 : projection projectTab 28 r1_11m030=0 := by decide +kernel
private theorem r1_11m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m030=0 := by
  apply bucket_cert u h 0 r1_11m030 r1_11m030shape
  intro j
  fin_cases j
  · exact r1_11m030z0
  · exact r1_11m030z1
  · exact r1_11m030z2
  · exact r1_11m030z3
  · exact r1_11m030z4
private def r1_11m100 := bucket (1,0,0) r1_11input
private theorem r1_11m100shape : ∀ t∈r1_11m100, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_11m100z0 : projection projectTab 0 r1_11m100=0 := by decide +kernel
private theorem r1_11m100z1 : projection projectTab 7 r1_11m100=0 := by decide +kernel
private theorem r1_11m100z2 : projection projectTab 14 r1_11m100=0 := by decide +kernel
private theorem r1_11m100z3 : projection projectTab 21 r1_11m100=0 := by decide +kernel
private theorem r1_11m100z4 : projection projectTab 28 r1_11m100=0 := by decide +kernel
private theorem r1_11m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m100=0 := by
  apply bucket_cert u h 0 r1_11m100 r1_11m100shape
  intro j
  fin_cases j
  · exact r1_11m100z0
  · exact r1_11m100z1
  · exact r1_11m100z2
  · exact r1_11m100z3
  · exact r1_11m100z4
private def r1_11m101 := bucket (1,0,1) r1_11input
private theorem r1_11m101shape : ∀ t∈r1_11m101, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_11m101z0 : projection projectTab 2 r1_11m101=0 := by decide +kernel
private theorem r1_11m101z1 : projection projectTab 9 r1_11m101=0 := by decide +kernel
private theorem r1_11m101z2 : projection projectTab 16 r1_11m101=0 := by decide +kernel
private theorem r1_11m101z3 : projection projectTab 23 r1_11m101=0 := by decide +kernel
private theorem r1_11m101z4 : projection projectTab 30 r1_11m101=0 := by decide +kernel
private theorem r1_11m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m101=0 := by
  apply bucket_cert u h 2 r1_11m101 r1_11m101shape
  intro j
  fin_cases j
  · exact r1_11m101z0
  · exact r1_11m101z1
  · exact r1_11m101z2
  · exact r1_11m101z3
  · exact r1_11m101z4
private def r1_11m120 := bucket (1,2,0) r1_11input
private theorem r1_11m120shape : ∀ t∈r1_11m120, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_11m120z0 : projection projectTab 6 r1_11m120=0 := by decide +kernel
private theorem r1_11m120z1 : projection projectTab 13 r1_11m120=0 := by decide +kernel
private theorem r1_11m120z2 : projection projectTab 20 r1_11m120=0 := by decide +kernel
private theorem r1_11m120z3 : projection projectTab 27 r1_11m120=0 := by decide +kernel
private theorem r1_11m120z4 : projection projectTab 34 r1_11m120=0 := by decide +kernel
private theorem r1_11m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m120=0 := by
  apply bucket_cert u h 6 r1_11m120 r1_11m120shape
  intro j
  fin_cases j
  · exact r1_11m120z0
  · exact r1_11m120z1
  · exact r1_11m120z2
  · exact r1_11m120z3
  · exact r1_11m120z4
private def r1_11m210 := bucket (2,1,0) r1_11input
private theorem r1_11m210shape : ∀ t∈r1_11m210, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_11m210z0 : projection projectTab 5 r1_11m210=0 := by decide +kernel
private theorem r1_11m210z1 : projection projectTab 12 r1_11m210=0 := by decide +kernel
private theorem r1_11m210z2 : projection projectTab 19 r1_11m210=0 := by decide +kernel
private theorem r1_11m210z3 : projection projectTab 26 r1_11m210=0 := by decide +kernel
private theorem r1_11m210z4 : projection projectTab 33 r1_11m210=0 := by decide +kernel
private theorem r1_11m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m210=0 := by
  apply bucket_cert u h 5 r1_11m210 r1_11m210shape
  intro j
  fin_cases j
  · exact r1_11m210z0
  · exact r1_11m210z1
  · exact r1_11m210z2
  · exact r1_11m210z3
  · exact r1_11m210z4
private def r1_11m300 := bucket (3,0,0) r1_11input
private theorem r1_11m300shape : ∀ t∈r1_11m300, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_11m300z0 : projection projectTab 4 r1_11m300=0 := by decide +kernel
private theorem r1_11m300z1 : projection projectTab 11 r1_11m300=0 := by decide +kernel
private theorem r1_11m300z2 : projection projectTab 18 r1_11m300=0 := by decide +kernel
private theorem r1_11m300z3 : projection projectTab 25 r1_11m300=0 := by decide +kernel
private theorem r1_11m300z4 : projection projectTab 32 r1_11m300=0 := by decide +kernel
private theorem r1_11m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_11m300=0 := by
  apply bucket_cert u h 4 r1_11m300 r1_11m300shape
  intro j
  fin_cases j
  · exact r1_11m300z0
  · exact r1_11m300z1
  · exact r1_11m300z2
  · exact r1_11m300z3
  · exact r1_11m300z4
private def r1_11set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_11covers : ∀ t∈r1_11input, t.1∈r1_11set := by decide +kernel
theorem r1_11scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 11=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_11set r1_11covers
  intro t ht
  simp only [r1_11set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_11m010value u (published_root u H)
  · exact r1_11m011value u (published_root u H)
  · exact r1_11m030value u (published_root u H)
  · exact r1_11m100value u (published_root u H)
  · exact r1_11m101value u (published_root u H)
  · exact r1_11m120value u (published_root u H)
  · exact r1_11m210value u (published_root u H)
  · exact r1_11m300value u (published_root u H)
theorem candRow1_11 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 11=0 := by
  have e:=r1_11scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_12input := discrepancy 1 12 []
private def r1_12m010 := bucket (0,1,0) r1_12input
private theorem r1_12m010shape : ∀ t∈r1_12m010, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_12m010z0 : projection projectTab 0 r1_12m010=0 := by decide +kernel
private theorem r1_12m010z1 : projection projectTab 7 r1_12m010=0 := by decide +kernel
private theorem r1_12m010z2 : projection projectTab 14 r1_12m010=0 := by decide +kernel
private theorem r1_12m010z3 : projection projectTab 21 r1_12m010=0 := by decide +kernel
private theorem r1_12m010z4 : projection projectTab 28 r1_12m010=0 := by decide +kernel
private theorem r1_12m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m010=0 := by
  apply bucket_cert u h 0 r1_12m010 r1_12m010shape
  intro j
  fin_cases j
  · exact r1_12m010z0
  · exact r1_12m010z1
  · exact r1_12m010z2
  · exact r1_12m010z3
  · exact r1_12m010z4
private def r1_12m011 := bucket (0,1,1) r1_12input
private theorem r1_12m011shape : ∀ t∈r1_12m011, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_12m011z0 : projection projectTab 2 r1_12m011=0 := by decide +kernel
private theorem r1_12m011z1 : projection projectTab 9 r1_12m011=0 := by decide +kernel
private theorem r1_12m011z2 : projection projectTab 16 r1_12m011=0 := by decide +kernel
private theorem r1_12m011z3 : projection projectTab 23 r1_12m011=0 := by decide +kernel
private theorem r1_12m011z4 : projection projectTab 30 r1_12m011=0 := by decide +kernel
private theorem r1_12m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m011=0 := by
  apply bucket_cert u h 2 r1_12m011 r1_12m011shape
  intro j
  fin_cases j
  · exact r1_12m011z0
  · exact r1_12m011z1
  · exact r1_12m011z2
  · exact r1_12m011z3
  · exact r1_12m011z4
private def r1_12m030 := bucket (0,3,0) r1_12input
private theorem r1_12m030shape : ∀ t∈r1_12m030, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_12m030z0 : projection projectTab 6 r1_12m030=0 := by decide +kernel
private theorem r1_12m030z1 : projection projectTab 13 r1_12m030=0 := by decide +kernel
private theorem r1_12m030z2 : projection projectTab 20 r1_12m030=0 := by decide +kernel
private theorem r1_12m030z3 : projection projectTab 27 r1_12m030=0 := by decide +kernel
private theorem r1_12m030z4 : projection projectTab 34 r1_12m030=0 := by decide +kernel
private theorem r1_12m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m030=0 := by
  apply bucket_cert u h 6 r1_12m030 r1_12m030shape
  intro j
  fin_cases j
  · exact r1_12m030z0
  · exact r1_12m030z1
  · exact r1_12m030z2
  · exact r1_12m030z3
  · exact r1_12m030z4
private def r1_12m100 := bucket (1,0,0) r1_12input
private theorem r1_12m100shape : ∀ t∈r1_12m100, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_12m100z0 : projection projectTab 6 r1_12m100=0 := by decide +kernel
private theorem r1_12m100z1 : projection projectTab 13 r1_12m100=0 := by decide +kernel
private theorem r1_12m100z2 : projection projectTab 20 r1_12m100=0 := by decide +kernel
private theorem r1_12m100z3 : projection projectTab 27 r1_12m100=0 := by decide +kernel
private theorem r1_12m100z4 : projection projectTab 34 r1_12m100=0 := by decide +kernel
private theorem r1_12m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m100=0 := by
  apply bucket_cert u h 6 r1_12m100 r1_12m100shape
  intro j
  fin_cases j
  · exact r1_12m100z0
  · exact r1_12m100z1
  · exact r1_12m100z2
  · exact r1_12m100z3
  · exact r1_12m100z4
private def r1_12m101 := bucket (1,0,1) r1_12input
private theorem r1_12m101shape : ∀ t∈r1_12m101, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_12m101z0 : projection projectTab 1 r1_12m101=0 := by decide +kernel
private theorem r1_12m101z1 : projection projectTab 8 r1_12m101=0 := by decide +kernel
private theorem r1_12m101z2 : projection projectTab 15 r1_12m101=0 := by decide +kernel
private theorem r1_12m101z3 : projection projectTab 22 r1_12m101=0 := by decide +kernel
private theorem r1_12m101z4 : projection projectTab 29 r1_12m101=0 := by decide +kernel
private theorem r1_12m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m101=0 := by
  apply bucket_cert u h 1 r1_12m101 r1_12m101shape
  intro j
  fin_cases j
  · exact r1_12m101z0
  · exact r1_12m101z1
  · exact r1_12m101z2
  · exact r1_12m101z3
  · exact r1_12m101z4
private def r1_12m120 := bucket (1,2,0) r1_12input
private theorem r1_12m120shape : ∀ t∈r1_12m120, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_12m120z0 : projection projectTab 5 r1_12m120=0 := by decide +kernel
private theorem r1_12m120z1 : projection projectTab 12 r1_12m120=0 := by decide +kernel
private theorem r1_12m120z2 : projection projectTab 19 r1_12m120=0 := by decide +kernel
private theorem r1_12m120z3 : projection projectTab 26 r1_12m120=0 := by decide +kernel
private theorem r1_12m120z4 : projection projectTab 33 r1_12m120=0 := by decide +kernel
private theorem r1_12m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m120=0 := by
  apply bucket_cert u h 5 r1_12m120 r1_12m120shape
  intro j
  fin_cases j
  · exact r1_12m120z0
  · exact r1_12m120z1
  · exact r1_12m120z2
  · exact r1_12m120z3
  · exact r1_12m120z4
private def r1_12m210 := bucket (2,1,0) r1_12input
private theorem r1_12m210shape : ∀ t∈r1_12m210, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_12m210z0 : projection projectTab 4 r1_12m210=0 := by decide +kernel
private theorem r1_12m210z1 : projection projectTab 11 r1_12m210=0 := by decide +kernel
private theorem r1_12m210z2 : projection projectTab 18 r1_12m210=0 := by decide +kernel
private theorem r1_12m210z3 : projection projectTab 25 r1_12m210=0 := by decide +kernel
private theorem r1_12m210z4 : projection projectTab 32 r1_12m210=0 := by decide +kernel
private theorem r1_12m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m210=0 := by
  apply bucket_cert u h 4 r1_12m210 r1_12m210shape
  intro j
  fin_cases j
  · exact r1_12m210z0
  · exact r1_12m210z1
  · exact r1_12m210z2
  · exact r1_12m210z3
  · exact r1_12m210z4
private def r1_12m300 := bucket (3,0,0) r1_12input
private theorem r1_12m300shape : ∀ t∈r1_12m300, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_12m300z0 : projection projectTab 3 r1_12m300=0 := by decide +kernel
private theorem r1_12m300z1 : projection projectTab 10 r1_12m300=0 := by decide +kernel
private theorem r1_12m300z2 : projection projectTab 17 r1_12m300=0 := by decide +kernel
private theorem r1_12m300z3 : projection projectTab 24 r1_12m300=0 := by decide +kernel
private theorem r1_12m300z4 : projection projectTab 31 r1_12m300=0 := by decide +kernel
private theorem r1_12m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_12m300=0 := by
  apply bucket_cert u h 3 r1_12m300 r1_12m300shape
  intro j
  fin_cases j
  · exact r1_12m300z0
  · exact r1_12m300z1
  · exact r1_12m300z2
  · exact r1_12m300z3
  · exact r1_12m300z4
private def r1_12set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_12covers : ∀ t∈r1_12input, t.1∈r1_12set := by decide +kernel
theorem r1_12scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 12=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_12set r1_12covers
  intro t ht
  simp only [r1_12set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_12m010value u (published_root u H)
  · exact r1_12m011value u (published_root u H)
  · exact r1_12m030value u (published_root u H)
  · exact r1_12m100value u (published_root u H)
  · exact r1_12m101value u (published_root u H)
  · exact r1_12m120value u (published_root u H)
  · exact r1_12m210value u (published_root u H)
  · exact r1_12m300value u (published_root u H)
theorem candRow1_12 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 12=0 := by
  have e:=r1_12scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
