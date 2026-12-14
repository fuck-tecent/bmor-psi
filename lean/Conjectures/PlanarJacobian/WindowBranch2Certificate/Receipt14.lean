import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r1_5input := discrepancy 1 5 []
private def r1_5m010 := bucket (0,1,0) r1_5input
private theorem r1_5m010shape : ∀ t∈r1_5m010, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_5m010z0 : projection projectTab 0 r1_5m010=0 := by decide +kernel
private theorem r1_5m010z1 : projection projectTab 7 r1_5m010=0 := by decide +kernel
private theorem r1_5m010z2 : projection projectTab 14 r1_5m010=0 := by decide +kernel
private theorem r1_5m010z3 : projection projectTab 21 r1_5m010=0 := by decide +kernel
private theorem r1_5m010z4 : projection projectTab 28 r1_5m010=0 := by decide +kernel
private theorem r1_5m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m010=0 := by
  apply bucket_cert u h 0 r1_5m010 r1_5m010shape
  intro j
  fin_cases j
  · exact r1_5m010z0
  · exact r1_5m010z1
  · exact r1_5m010z2
  · exact r1_5m010z3
  · exact r1_5m010z4
private def r1_5m011 := bucket (0,1,1) r1_5input
private theorem r1_5m011shape : ∀ t∈r1_5m011, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_5m011z0 : projection projectTab 2 r1_5m011=0 := by decide +kernel
private theorem r1_5m011z1 : projection projectTab 9 r1_5m011=0 := by decide +kernel
private theorem r1_5m011z2 : projection projectTab 16 r1_5m011=0 := by decide +kernel
private theorem r1_5m011z3 : projection projectTab 23 r1_5m011=0 := by decide +kernel
private theorem r1_5m011z4 : projection projectTab 30 r1_5m011=0 := by decide +kernel
private theorem r1_5m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m011=0 := by
  apply bucket_cert u h 2 r1_5m011 r1_5m011shape
  intro j
  fin_cases j
  · exact r1_5m011z0
  · exact r1_5m011z1
  · exact r1_5m011z2
  · exact r1_5m011z3
  · exact r1_5m011z4
private def r1_5m030 := bucket (0,3,0) r1_5input
private theorem r1_5m030shape : ∀ t∈r1_5m030, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_5m030z0 : projection projectTab 6 r1_5m030=0 := by decide +kernel
private theorem r1_5m030z1 : projection projectTab 13 r1_5m030=0 := by decide +kernel
private theorem r1_5m030z2 : projection projectTab 20 r1_5m030=0 := by decide +kernel
private theorem r1_5m030z3 : projection projectTab 27 r1_5m030=0 := by decide +kernel
private theorem r1_5m030z4 : projection projectTab 34 r1_5m030=0 := by decide +kernel
private theorem r1_5m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m030=0 := by
  apply bucket_cert u h 6 r1_5m030 r1_5m030shape
  intro j
  fin_cases j
  · exact r1_5m030z0
  · exact r1_5m030z1
  · exact r1_5m030z2
  · exact r1_5m030z3
  · exact r1_5m030z4
private def r1_5m100 := bucket (1,0,0) r1_5input
private theorem r1_5m100shape : ∀ t∈r1_5m100, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_5m100z0 : projection projectTab 6 r1_5m100=0 := by decide +kernel
private theorem r1_5m100z1 : projection projectTab 13 r1_5m100=0 := by decide +kernel
private theorem r1_5m100z2 : projection projectTab 20 r1_5m100=0 := by decide +kernel
private theorem r1_5m100z3 : projection projectTab 27 r1_5m100=0 := by decide +kernel
private theorem r1_5m100z4 : projection projectTab 34 r1_5m100=0 := by decide +kernel
private theorem r1_5m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m100=0 := by
  apply bucket_cert u h 6 r1_5m100 r1_5m100shape
  intro j
  fin_cases j
  · exact r1_5m100z0
  · exact r1_5m100z1
  · exact r1_5m100z2
  · exact r1_5m100z3
  · exact r1_5m100z4
private def r1_5m101 := bucket (1,0,1) r1_5input
private theorem r1_5m101shape : ∀ t∈r1_5m101, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_5m101z0 : projection projectTab 1 r1_5m101=0 := by decide +kernel
private theorem r1_5m101z1 : projection projectTab 8 r1_5m101=0 := by decide +kernel
private theorem r1_5m101z2 : projection projectTab 15 r1_5m101=0 := by decide +kernel
private theorem r1_5m101z3 : projection projectTab 22 r1_5m101=0 := by decide +kernel
private theorem r1_5m101z4 : projection projectTab 29 r1_5m101=0 := by decide +kernel
private theorem r1_5m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m101=0 := by
  apply bucket_cert u h 1 r1_5m101 r1_5m101shape
  intro j
  fin_cases j
  · exact r1_5m101z0
  · exact r1_5m101z1
  · exact r1_5m101z2
  · exact r1_5m101z3
  · exact r1_5m101z4
private def r1_5m120 := bucket (1,2,0) r1_5input
private theorem r1_5m120shape : ∀ t∈r1_5m120, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_5m120z0 : projection projectTab 5 r1_5m120=0 := by decide +kernel
private theorem r1_5m120z1 : projection projectTab 12 r1_5m120=0 := by decide +kernel
private theorem r1_5m120z2 : projection projectTab 19 r1_5m120=0 := by decide +kernel
private theorem r1_5m120z3 : projection projectTab 26 r1_5m120=0 := by decide +kernel
private theorem r1_5m120z4 : projection projectTab 33 r1_5m120=0 := by decide +kernel
private theorem r1_5m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m120=0 := by
  apply bucket_cert u h 5 r1_5m120 r1_5m120shape
  intro j
  fin_cases j
  · exact r1_5m120z0
  · exact r1_5m120z1
  · exact r1_5m120z2
  · exact r1_5m120z3
  · exact r1_5m120z4
private def r1_5m210 := bucket (2,1,0) r1_5input
private theorem r1_5m210shape : ∀ t∈r1_5m210, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_5m210z0 : projection projectTab 4 r1_5m210=0 := by decide +kernel
private theorem r1_5m210z1 : projection projectTab 11 r1_5m210=0 := by decide +kernel
private theorem r1_5m210z2 : projection projectTab 18 r1_5m210=0 := by decide +kernel
private theorem r1_5m210z3 : projection projectTab 25 r1_5m210=0 := by decide +kernel
private theorem r1_5m210z4 : projection projectTab 32 r1_5m210=0 := by decide +kernel
private theorem r1_5m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m210=0 := by
  apply bucket_cert u h 4 r1_5m210 r1_5m210shape
  intro j
  fin_cases j
  · exact r1_5m210z0
  · exact r1_5m210z1
  · exact r1_5m210z2
  · exact r1_5m210z3
  · exact r1_5m210z4
private def r1_5m300 := bucket (3,0,0) r1_5input
private theorem r1_5m300shape : ∀ t∈r1_5m300, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_5m300z0 : projection projectTab 3 r1_5m300=0 := by decide +kernel
private theorem r1_5m300z1 : projection projectTab 10 r1_5m300=0 := by decide +kernel
private theorem r1_5m300z2 : projection projectTab 17 r1_5m300=0 := by decide +kernel
private theorem r1_5m300z3 : projection projectTab 24 r1_5m300=0 := by decide +kernel
private theorem r1_5m300z4 : projection projectTab 31 r1_5m300=0 := by decide +kernel
private theorem r1_5m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_5m300=0 := by
  apply bucket_cert u h 3 r1_5m300 r1_5m300shape
  intro j
  fin_cases j
  · exact r1_5m300z0
  · exact r1_5m300z1
  · exact r1_5m300z2
  · exact r1_5m300z3
  · exact r1_5m300z4
private def r1_5set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_5covers : ∀ t∈r1_5input, t.1∈r1_5set := by decide +kernel
theorem r1_5scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 5=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_5set r1_5covers
  intro t ht
  simp only [r1_5set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_5m010value u (published_root u H)
  · exact r1_5m011value u (published_root u H)
  · exact r1_5m030value u (published_root u H)
  · exact r1_5m100value u (published_root u H)
  · exact r1_5m101value u (published_root u H)
  · exact r1_5m120value u (published_root u H)
  · exact r1_5m210value u (published_root u H)
  · exact r1_5m300value u (published_root u H)
theorem candRow1_5 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 5=0 := by
  have e:=r1_5scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_6input := discrepancy 1 6 []
private def r1_6m010 := bucket (0,1,0) r1_6input
private theorem r1_6m010shape : ∀ t∈r1_6m010, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_6m010z0 : projection projectTab 6 r1_6m010=0 := by decide +kernel
private theorem r1_6m010z1 : projection projectTab 13 r1_6m010=0 := by decide +kernel
private theorem r1_6m010z2 : projection projectTab 20 r1_6m010=0 := by decide +kernel
private theorem r1_6m010z3 : projection projectTab 27 r1_6m010=0 := by decide +kernel
private theorem r1_6m010z4 : projection projectTab 34 r1_6m010=0 := by decide +kernel
private theorem r1_6m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m010=0 := by
  apply bucket_cert u h 6 r1_6m010 r1_6m010shape
  intro j
  fin_cases j
  · exact r1_6m010z0
  · exact r1_6m010z1
  · exact r1_6m010z2
  · exact r1_6m010z3
  · exact r1_6m010z4
private def r1_6m011 := bucket (0,1,1) r1_6input
private theorem r1_6m011shape : ∀ t∈r1_6m011, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_6m011z0 : projection projectTab 1 r1_6m011=0 := by decide +kernel
private theorem r1_6m011z1 : projection projectTab 8 r1_6m011=0 := by decide +kernel
private theorem r1_6m011z2 : projection projectTab 15 r1_6m011=0 := by decide +kernel
private theorem r1_6m011z3 : projection projectTab 22 r1_6m011=0 := by decide +kernel
private theorem r1_6m011z4 : projection projectTab 29 r1_6m011=0 := by decide +kernel
private theorem r1_6m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m011=0 := by
  apply bucket_cert u h 1 r1_6m011 r1_6m011shape
  intro j
  fin_cases j
  · exact r1_6m011z0
  · exact r1_6m011z1
  · exact r1_6m011z2
  · exact r1_6m011z3
  · exact r1_6m011z4
private def r1_6m030 := bucket (0,3,0) r1_6input
private theorem r1_6m030shape : ∀ t∈r1_6m030, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_6m030z0 : projection projectTab 5 r1_6m030=0 := by decide +kernel
private theorem r1_6m030z1 : projection projectTab 12 r1_6m030=0 := by decide +kernel
private theorem r1_6m030z2 : projection projectTab 19 r1_6m030=0 := by decide +kernel
private theorem r1_6m030z3 : projection projectTab 26 r1_6m030=0 := by decide +kernel
private theorem r1_6m030z4 : projection projectTab 33 r1_6m030=0 := by decide +kernel
private theorem r1_6m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m030=0 := by
  apply bucket_cert u h 5 r1_6m030 r1_6m030shape
  intro j
  fin_cases j
  · exact r1_6m030z0
  · exact r1_6m030z1
  · exact r1_6m030z2
  · exact r1_6m030z3
  · exact r1_6m030z4
private def r1_6m100 := bucket (1,0,0) r1_6input
private theorem r1_6m100shape : ∀ t∈r1_6m100, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_6m100z0 : projection projectTab 5 r1_6m100=0 := by decide +kernel
private theorem r1_6m100z1 : projection projectTab 12 r1_6m100=0 := by decide +kernel
private theorem r1_6m100z2 : projection projectTab 19 r1_6m100=0 := by decide +kernel
private theorem r1_6m100z3 : projection projectTab 26 r1_6m100=0 := by decide +kernel
private theorem r1_6m100z4 : projection projectTab 33 r1_6m100=0 := by decide +kernel
private theorem r1_6m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m100=0 := by
  apply bucket_cert u h 5 r1_6m100 r1_6m100shape
  intro j
  fin_cases j
  · exact r1_6m100z0
  · exact r1_6m100z1
  · exact r1_6m100z2
  · exact r1_6m100z3
  · exact r1_6m100z4
private def r1_6m101 := bucket (1,0,1) r1_6input
private theorem r1_6m101shape : ∀ t∈r1_6m101, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_6m101z0 : projection projectTab 0 r1_6m101=0 := by decide +kernel
private theorem r1_6m101z1 : projection projectTab 7 r1_6m101=0 := by decide +kernel
private theorem r1_6m101z2 : projection projectTab 14 r1_6m101=0 := by decide +kernel
private theorem r1_6m101z3 : projection projectTab 21 r1_6m101=0 := by decide +kernel
private theorem r1_6m101z4 : projection projectTab 28 r1_6m101=0 := by decide +kernel
private theorem r1_6m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m101=0 := by
  apply bucket_cert u h 0 r1_6m101 r1_6m101shape
  intro j
  fin_cases j
  · exact r1_6m101z0
  · exact r1_6m101z1
  · exact r1_6m101z2
  · exact r1_6m101z3
  · exact r1_6m101z4
private def r1_6m120 := bucket (1,2,0) r1_6input
private theorem r1_6m120shape : ∀ t∈r1_6m120, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_6m120z0 : projection projectTab 4 r1_6m120=0 := by decide +kernel
private theorem r1_6m120z1 : projection projectTab 11 r1_6m120=0 := by decide +kernel
private theorem r1_6m120z2 : projection projectTab 18 r1_6m120=0 := by decide +kernel
private theorem r1_6m120z3 : projection projectTab 25 r1_6m120=0 := by decide +kernel
private theorem r1_6m120z4 : projection projectTab 32 r1_6m120=0 := by decide +kernel
private theorem r1_6m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m120=0 := by
  apply bucket_cert u h 4 r1_6m120 r1_6m120shape
  intro j
  fin_cases j
  · exact r1_6m120z0
  · exact r1_6m120z1
  · exact r1_6m120z2
  · exact r1_6m120z3
  · exact r1_6m120z4
private def r1_6m210 := bucket (2,1,0) r1_6input
private theorem r1_6m210shape : ∀ t∈r1_6m210, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_6m210z0 : projection projectTab 3 r1_6m210=0 := by decide +kernel
private theorem r1_6m210z1 : projection projectTab 10 r1_6m210=0 := by decide +kernel
private theorem r1_6m210z2 : projection projectTab 17 r1_6m210=0 := by decide +kernel
private theorem r1_6m210z3 : projection projectTab 24 r1_6m210=0 := by decide +kernel
private theorem r1_6m210z4 : projection projectTab 31 r1_6m210=0 := by decide +kernel
private theorem r1_6m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m210=0 := by
  apply bucket_cert u h 3 r1_6m210 r1_6m210shape
  intro j
  fin_cases j
  · exact r1_6m210z0
  · exact r1_6m210z1
  · exact r1_6m210z2
  · exact r1_6m210z3
  · exact r1_6m210z4
private def r1_6m300 := bucket (3,0,0) r1_6input
private theorem r1_6m300shape : ∀ t∈r1_6m300, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_6m300z0 : projection projectTab 2 r1_6m300=0 := by decide +kernel
private theorem r1_6m300z1 : projection projectTab 9 r1_6m300=0 := by decide +kernel
private theorem r1_6m300z2 : projection projectTab 16 r1_6m300=0 := by decide +kernel
private theorem r1_6m300z3 : projection projectTab 23 r1_6m300=0 := by decide +kernel
private theorem r1_6m300z4 : projection projectTab 30 r1_6m300=0 := by decide +kernel
private theorem r1_6m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_6m300=0 := by
  apply bucket_cert u h 2 r1_6m300 r1_6m300shape
  intro j
  fin_cases j
  · exact r1_6m300z0
  · exact r1_6m300z1
  · exact r1_6m300z2
  · exact r1_6m300z3
  · exact r1_6m300z4
private def r1_6set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_6covers : ∀ t∈r1_6input, t.1∈r1_6set := by decide +kernel
theorem r1_6scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 6=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_6set r1_6covers
  intro t ht
  simp only [r1_6set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_6m010value u (published_root u H)
  · exact r1_6m011value u (published_root u H)
  · exact r1_6m030value u (published_root u H)
  · exact r1_6m100value u (published_root u H)
  · exact r1_6m101value u (published_root u H)
  · exact r1_6m120value u (published_root u H)
  · exact r1_6m210value u (published_root u H)
  · exact r1_6m300value u (published_root u H)
theorem candRow1_6 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 6=0 := by
  have e:=r1_6scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_7input := discrepancy 1 7 []
private def r1_7m010 := bucket (0,1,0) r1_7input
private theorem r1_7m010shape : ∀ t∈r1_7m010, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_7m010z0 : projection projectTab 5 r1_7m010=0 := by decide +kernel
private theorem r1_7m010z1 : projection projectTab 12 r1_7m010=0 := by decide +kernel
private theorem r1_7m010z2 : projection projectTab 19 r1_7m010=0 := by decide +kernel
private theorem r1_7m010z3 : projection projectTab 26 r1_7m010=0 := by decide +kernel
private theorem r1_7m010z4 : projection projectTab 33 r1_7m010=0 := by decide +kernel
private theorem r1_7m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m010=0 := by
  apply bucket_cert u h 5 r1_7m010 r1_7m010shape
  intro j
  fin_cases j
  · exact r1_7m010z0
  · exact r1_7m010z1
  · exact r1_7m010z2
  · exact r1_7m010z3
  · exact r1_7m010z4
private def r1_7m011 := bucket (0,1,1) r1_7input
private theorem r1_7m011shape : ∀ t∈r1_7m011, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_7m011z0 : projection projectTab 0 r1_7m011=0 := by decide +kernel
private theorem r1_7m011z1 : projection projectTab 7 r1_7m011=0 := by decide +kernel
private theorem r1_7m011z2 : projection projectTab 14 r1_7m011=0 := by decide +kernel
private theorem r1_7m011z3 : projection projectTab 21 r1_7m011=0 := by decide +kernel
private theorem r1_7m011z4 : projection projectTab 28 r1_7m011=0 := by decide +kernel
private theorem r1_7m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m011=0 := by
  apply bucket_cert u h 0 r1_7m011 r1_7m011shape
  intro j
  fin_cases j
  · exact r1_7m011z0
  · exact r1_7m011z1
  · exact r1_7m011z2
  · exact r1_7m011z3
  · exact r1_7m011z4
private def r1_7m030 := bucket (0,3,0) r1_7input
private theorem r1_7m030shape : ∀ t∈r1_7m030, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_7m030z0 : projection projectTab 4 r1_7m030=0 := by decide +kernel
private theorem r1_7m030z1 : projection projectTab 11 r1_7m030=0 := by decide +kernel
private theorem r1_7m030z2 : projection projectTab 18 r1_7m030=0 := by decide +kernel
private theorem r1_7m030z3 : projection projectTab 25 r1_7m030=0 := by decide +kernel
private theorem r1_7m030z4 : projection projectTab 32 r1_7m030=0 := by decide +kernel
private theorem r1_7m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m030=0 := by
  apply bucket_cert u h 4 r1_7m030 r1_7m030shape
  intro j
  fin_cases j
  · exact r1_7m030z0
  · exact r1_7m030z1
  · exact r1_7m030z2
  · exact r1_7m030z3
  · exact r1_7m030z4
private def r1_7m100 := bucket (1,0,0) r1_7input
private theorem r1_7m100shape : ∀ t∈r1_7m100, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_7m100z0 : projection projectTab 4 r1_7m100=0 := by decide +kernel
private theorem r1_7m100z1 : projection projectTab 11 r1_7m100=0 := by decide +kernel
private theorem r1_7m100z2 : projection projectTab 18 r1_7m100=0 := by decide +kernel
private theorem r1_7m100z3 : projection projectTab 25 r1_7m100=0 := by decide +kernel
private theorem r1_7m100z4 : projection projectTab 32 r1_7m100=0 := by decide +kernel
private theorem r1_7m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m100=0 := by
  apply bucket_cert u h 4 r1_7m100 r1_7m100shape
  intro j
  fin_cases j
  · exact r1_7m100z0
  · exact r1_7m100z1
  · exact r1_7m100z2
  · exact r1_7m100z3
  · exact r1_7m100z4
private def r1_7m101 := bucket (1,0,1) r1_7input
private theorem r1_7m101shape : ∀ t∈r1_7m101, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_7m101z0 : projection projectTab 6 r1_7m101=0 := by decide +kernel
private theorem r1_7m101z1 : projection projectTab 13 r1_7m101=0 := by decide +kernel
private theorem r1_7m101z2 : projection projectTab 20 r1_7m101=0 := by decide +kernel
private theorem r1_7m101z3 : projection projectTab 27 r1_7m101=0 := by decide +kernel
private theorem r1_7m101z4 : projection projectTab 34 r1_7m101=0 := by decide +kernel
private theorem r1_7m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m101=0 := by
  apply bucket_cert u h 6 r1_7m101 r1_7m101shape
  intro j
  fin_cases j
  · exact r1_7m101z0
  · exact r1_7m101z1
  · exact r1_7m101z2
  · exact r1_7m101z3
  · exact r1_7m101z4
private def r1_7m120 := bucket (1,2,0) r1_7input
private theorem r1_7m120shape : ∀ t∈r1_7m120, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_7m120z0 : projection projectTab 3 r1_7m120=0 := by decide +kernel
private theorem r1_7m120z1 : projection projectTab 10 r1_7m120=0 := by decide +kernel
private theorem r1_7m120z2 : projection projectTab 17 r1_7m120=0 := by decide +kernel
private theorem r1_7m120z3 : projection projectTab 24 r1_7m120=0 := by decide +kernel
private theorem r1_7m120z4 : projection projectTab 31 r1_7m120=0 := by decide +kernel
private theorem r1_7m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m120=0 := by
  apply bucket_cert u h 3 r1_7m120 r1_7m120shape
  intro j
  fin_cases j
  · exact r1_7m120z0
  · exact r1_7m120z1
  · exact r1_7m120z2
  · exact r1_7m120z3
  · exact r1_7m120z4
private def r1_7m210 := bucket (2,1,0) r1_7input
private theorem r1_7m210shape : ∀ t∈r1_7m210, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_7m210z0 : projection projectTab 2 r1_7m210=0 := by decide +kernel
private theorem r1_7m210z1 : projection projectTab 9 r1_7m210=0 := by decide +kernel
private theorem r1_7m210z2 : projection projectTab 16 r1_7m210=0 := by decide +kernel
private theorem r1_7m210z3 : projection projectTab 23 r1_7m210=0 := by decide +kernel
private theorem r1_7m210z4 : projection projectTab 30 r1_7m210=0 := by decide +kernel
private theorem r1_7m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m210=0 := by
  apply bucket_cert u h 2 r1_7m210 r1_7m210shape
  intro j
  fin_cases j
  · exact r1_7m210z0
  · exact r1_7m210z1
  · exact r1_7m210z2
  · exact r1_7m210z3
  · exact r1_7m210z4
private def r1_7m300 := bucket (3,0,0) r1_7input
private theorem r1_7m300shape : ∀ t∈r1_7m300, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_7m300z0 : projection projectTab 1 r1_7m300=0 := by decide +kernel
private theorem r1_7m300z1 : projection projectTab 8 r1_7m300=0 := by decide +kernel
private theorem r1_7m300z2 : projection projectTab 15 r1_7m300=0 := by decide +kernel
private theorem r1_7m300z3 : projection projectTab 22 r1_7m300=0 := by decide +kernel
private theorem r1_7m300z4 : projection projectTab 29 r1_7m300=0 := by decide +kernel
private theorem r1_7m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_7m300=0 := by
  apply bucket_cert u h 1 r1_7m300 r1_7m300shape
  intro j
  fin_cases j
  · exact r1_7m300z0
  · exact r1_7m300z1
  · exact r1_7m300z2
  · exact r1_7m300z3
  · exact r1_7m300z4
private def r1_7set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_7covers : ∀ t∈r1_7input, t.1∈r1_7set := by decide +kernel
theorem r1_7scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 7=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_7set r1_7covers
  intro t ht
  simp only [r1_7set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_7m010value u (published_root u H)
  · exact r1_7m011value u (published_root u H)
  · exact r1_7m030value u (published_root u H)
  · exact r1_7m100value u (published_root u H)
  · exact r1_7m101value u (published_root u H)
  · exact r1_7m120value u (published_root u H)
  · exact r1_7m210value u (published_root u H)
  · exact r1_7m300value u (published_root u H)
theorem candRow1_7 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 7=0 := by
  have e:=r1_7scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection

namespace W2Projection
private def r1_8input := discrepancy 1 8 []
private def r1_8m010 := bucket (0,1,0) r1_8input
private theorem r1_8m010shape : ∀ t∈r1_8m010, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_8m010z0 : projection projectTab 4 r1_8m010=0 := by decide +kernel
private theorem r1_8m010z1 : projection projectTab 11 r1_8m010=0 := by decide +kernel
private theorem r1_8m010z2 : projection projectTab 18 r1_8m010=0 := by decide +kernel
private theorem r1_8m010z3 : projection projectTab 25 r1_8m010=0 := by decide +kernel
private theorem r1_8m010z4 : projection projectTab 32 r1_8m010=0 := by decide +kernel
private theorem r1_8m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m010=0 := by
  apply bucket_cert u h 4 r1_8m010 r1_8m010shape
  intro j
  fin_cases j
  · exact r1_8m010z0
  · exact r1_8m010z1
  · exact r1_8m010z2
  · exact r1_8m010z3
  · exact r1_8m010z4
private def r1_8m011 := bucket (0,1,1) r1_8input
private theorem r1_8m011shape : ∀ t∈r1_8m011, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_8m011z0 : projection projectTab 6 r1_8m011=0 := by decide +kernel
private theorem r1_8m011z1 : projection projectTab 13 r1_8m011=0 := by decide +kernel
private theorem r1_8m011z2 : projection projectTab 20 r1_8m011=0 := by decide +kernel
private theorem r1_8m011z3 : projection projectTab 27 r1_8m011=0 := by decide +kernel
private theorem r1_8m011z4 : projection projectTab 34 r1_8m011=0 := by decide +kernel
private theorem r1_8m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m011=0 := by
  apply bucket_cert u h 6 r1_8m011 r1_8m011shape
  intro j
  fin_cases j
  · exact r1_8m011z0
  · exact r1_8m011z1
  · exact r1_8m011z2
  · exact r1_8m011z3
  · exact r1_8m011z4
private def r1_8m030 := bucket (0,3,0) r1_8input
private theorem r1_8m030shape : ∀ t∈r1_8m030, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_8m030z0 : projection projectTab 3 r1_8m030=0 := by decide +kernel
private theorem r1_8m030z1 : projection projectTab 10 r1_8m030=0 := by decide +kernel
private theorem r1_8m030z2 : projection projectTab 17 r1_8m030=0 := by decide +kernel
private theorem r1_8m030z3 : projection projectTab 24 r1_8m030=0 := by decide +kernel
private theorem r1_8m030z4 : projection projectTab 31 r1_8m030=0 := by decide +kernel
private theorem r1_8m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m030=0 := by
  apply bucket_cert u h 3 r1_8m030 r1_8m030shape
  intro j
  fin_cases j
  · exact r1_8m030z0
  · exact r1_8m030z1
  · exact r1_8m030z2
  · exact r1_8m030z3
  · exact r1_8m030z4
private def r1_8m100 := bucket (1,0,0) r1_8input
private theorem r1_8m100shape : ∀ t∈r1_8m100, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_8m100z0 : projection projectTab 3 r1_8m100=0 := by decide +kernel
private theorem r1_8m100z1 : projection projectTab 10 r1_8m100=0 := by decide +kernel
private theorem r1_8m100z2 : projection projectTab 17 r1_8m100=0 := by decide +kernel
private theorem r1_8m100z3 : projection projectTab 24 r1_8m100=0 := by decide +kernel
private theorem r1_8m100z4 : projection projectTab 31 r1_8m100=0 := by decide +kernel
private theorem r1_8m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m100=0 := by
  apply bucket_cert u h 3 r1_8m100 r1_8m100shape
  intro j
  fin_cases j
  · exact r1_8m100z0
  · exact r1_8m100z1
  · exact r1_8m100z2
  · exact r1_8m100z3
  · exact r1_8m100z4
private def r1_8m101 := bucket (1,0,1) r1_8input
private theorem r1_8m101shape : ∀ t∈r1_8m101, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_8m101z0 : projection projectTab 5 r1_8m101=0 := by decide +kernel
private theorem r1_8m101z1 : projection projectTab 12 r1_8m101=0 := by decide +kernel
private theorem r1_8m101z2 : projection projectTab 19 r1_8m101=0 := by decide +kernel
private theorem r1_8m101z3 : projection projectTab 26 r1_8m101=0 := by decide +kernel
private theorem r1_8m101z4 : projection projectTab 33 r1_8m101=0 := by decide +kernel
private theorem r1_8m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m101=0 := by
  apply bucket_cert u h 5 r1_8m101 r1_8m101shape
  intro j
  fin_cases j
  · exact r1_8m101z0
  · exact r1_8m101z1
  · exact r1_8m101z2
  · exact r1_8m101z3
  · exact r1_8m101z4
private def r1_8m120 := bucket (1,2,0) r1_8input
private theorem r1_8m120shape : ∀ t∈r1_8m120, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_8m120z0 : projection projectTab 2 r1_8m120=0 := by decide +kernel
private theorem r1_8m120z1 : projection projectTab 9 r1_8m120=0 := by decide +kernel
private theorem r1_8m120z2 : projection projectTab 16 r1_8m120=0 := by decide +kernel
private theorem r1_8m120z3 : projection projectTab 23 r1_8m120=0 := by decide +kernel
private theorem r1_8m120z4 : projection projectTab 30 r1_8m120=0 := by decide +kernel
private theorem r1_8m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m120=0 := by
  apply bucket_cert u h 2 r1_8m120 r1_8m120shape
  intro j
  fin_cases j
  · exact r1_8m120z0
  · exact r1_8m120z1
  · exact r1_8m120z2
  · exact r1_8m120z3
  · exact r1_8m120z4
private def r1_8m210 := bucket (2,1,0) r1_8input
private theorem r1_8m210shape : ∀ t∈r1_8m210, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_8m210z0 : projection projectTab 1 r1_8m210=0 := by decide +kernel
private theorem r1_8m210z1 : projection projectTab 8 r1_8m210=0 := by decide +kernel
private theorem r1_8m210z2 : projection projectTab 15 r1_8m210=0 := by decide +kernel
private theorem r1_8m210z3 : projection projectTab 22 r1_8m210=0 := by decide +kernel
private theorem r1_8m210z4 : projection projectTab 29 r1_8m210=0 := by decide +kernel
private theorem r1_8m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m210=0 := by
  apply bucket_cert u h 1 r1_8m210 r1_8m210shape
  intro j
  fin_cases j
  · exact r1_8m210z0
  · exact r1_8m210z1
  · exact r1_8m210z2
  · exact r1_8m210z3
  · exact r1_8m210z4
private def r1_8m300 := bucket (3,0,0) r1_8input
private theorem r1_8m300shape : ∀ t∈r1_8m300, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_8m300z0 : projection projectTab 0 r1_8m300=0 := by decide +kernel
private theorem r1_8m300z1 : projection projectTab 7 r1_8m300=0 := by decide +kernel
private theorem r1_8m300z2 : projection projectTab 14 r1_8m300=0 := by decide +kernel
private theorem r1_8m300z3 : projection projectTab 21 r1_8m300=0 := by decide +kernel
private theorem r1_8m300z4 : projection projectTab 28 r1_8m300=0 := by decide +kernel
private theorem r1_8m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_8m300=0 := by
  apply bucket_cert u h 0 r1_8m300 r1_8m300shape
  intro j
  fin_cases j
  · exact r1_8m300z0
  · exact r1_8m300z1
  · exact r1_8m300z2
  · exact r1_8m300z3
  · exact r1_8m300z4
private def r1_8set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_8covers : ∀ t∈r1_8input, t.1∈r1_8set := by decide +kernel
theorem r1_8scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 8=groupedValue u (W2Check.parMon r s h) [] := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_8set r1_8covers
  intro t ht
  simp only [r1_8set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_8m010value u (published_root u H)
  · exact r1_8m011value u (published_root u H)
  · exact r1_8m030value u (published_root u H)
  · exact r1_8m100value u (published_root u H)
  · exact r1_8m101value u (published_root u H)
  · exact r1_8m120value u (published_root u H)
  · exact r1_8m210value u (published_root u H)
  · exact r1_8m300value u (published_root u H)
theorem candRow1_8 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 8=0 := by
  have e:=r1_8scaled u r s h H
  have hd : (scaleD:K)≠0 := by norm_num [scaleD]
  simpa [groupedValue,hd] using e
end W2Projection
