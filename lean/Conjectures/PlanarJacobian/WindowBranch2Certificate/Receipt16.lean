import Conjectures.PlanarJacobian.WindowBranch2Certificate.Expected
import Mathlib.Tactic.FinCases

namespace W2Projection
private def r1_13input := discrepancy 1 13 wanted0
private def r1_13m010 := bucket (0,1,0) r1_13input
private theorem r1_13m010shape : ∀ t∈r1_13m010, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_13m010z0 : projection projectTab 6 r1_13m010=0 := by decide +kernel
private theorem r1_13m010z1 : projection projectTab 13 r1_13m010=0 := by decide +kernel
private theorem r1_13m010z2 : projection projectTab 20 r1_13m010=0 := by decide +kernel
private theorem r1_13m010z3 : projection projectTab 27 r1_13m010=0 := by decide +kernel
private theorem r1_13m010z4 : projection projectTab 34 r1_13m010=0 := by decide +kernel
private theorem r1_13m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m010=0 := by
  apply bucket_cert u h 6 r1_13m010 r1_13m010shape
  intro j
  fin_cases j
  · exact r1_13m010z0
  · exact r1_13m010z1
  · exact r1_13m010z2
  · exact r1_13m010z3
  · exact r1_13m010z4
private def r1_13m011 := bucket (0,1,1) r1_13input
private theorem r1_13m011shape : ∀ t∈r1_13m011, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_13m011z0 : projection projectTab 1 r1_13m011=0 := by decide +kernel
private theorem r1_13m011z1 : projection projectTab 8 r1_13m011=0 := by decide +kernel
private theorem r1_13m011z2 : projection projectTab 15 r1_13m011=0 := by decide +kernel
private theorem r1_13m011z3 : projection projectTab 22 r1_13m011=0 := by decide +kernel
private theorem r1_13m011z4 : projection projectTab 29 r1_13m011=0 := by decide +kernel
private theorem r1_13m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m011=0 := by
  apply bucket_cert u h 1 r1_13m011 r1_13m011shape
  intro j
  fin_cases j
  · exact r1_13m011z0
  · exact r1_13m011z1
  · exact r1_13m011z2
  · exact r1_13m011z3
  · exact r1_13m011z4
private def r1_13m030 := bucket (0,3,0) r1_13input
private theorem r1_13m030shape : ∀ t∈r1_13m030, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_13m030z0 : projection projectTab 5 r1_13m030=0 := by decide +kernel
private theorem r1_13m030z1 : projection projectTab 12 r1_13m030=0 := by decide +kernel
private theorem r1_13m030z2 : projection projectTab 19 r1_13m030=0 := by decide +kernel
private theorem r1_13m030z3 : projection projectTab 26 r1_13m030=0 := by decide +kernel
private theorem r1_13m030z4 : projection projectTab 33 r1_13m030=0 := by decide +kernel
private theorem r1_13m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m030=0 := by
  apply bucket_cert u h 5 r1_13m030 r1_13m030shape
  intro j
  fin_cases j
  · exact r1_13m030z0
  · exact r1_13m030z1
  · exact r1_13m030z2
  · exact r1_13m030z3
  · exact r1_13m030z4
private def r1_13m100 := bucket (1,0,0) r1_13input
private theorem r1_13m100shape : ∀ t∈r1_13m100, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_13m100z0 : projection projectTab 5 r1_13m100=0 := by decide +kernel
private theorem r1_13m100z1 : projection projectTab 12 r1_13m100=0 := by decide +kernel
private theorem r1_13m100z2 : projection projectTab 19 r1_13m100=0 := by decide +kernel
private theorem r1_13m100z3 : projection projectTab 26 r1_13m100=0 := by decide +kernel
private theorem r1_13m100z4 : projection projectTab 33 r1_13m100=0 := by decide +kernel
private theorem r1_13m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m100=0 := by
  apply bucket_cert u h 5 r1_13m100 r1_13m100shape
  intro j
  fin_cases j
  · exact r1_13m100z0
  · exact r1_13m100z1
  · exact r1_13m100z2
  · exact r1_13m100z3
  · exact r1_13m100z4
private def r1_13m101 := bucket (1,0,1) r1_13input
private theorem r1_13m101shape : ∀ t∈r1_13m101, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_13m101z0 : projection projectTab 0 r1_13m101=0 := by decide +kernel
private theorem r1_13m101z1 : projection projectTab 7 r1_13m101=0 := by decide +kernel
private theorem r1_13m101z2 : projection projectTab 14 r1_13m101=0 := by decide +kernel
private theorem r1_13m101z3 : projection projectTab 21 r1_13m101=0 := by decide +kernel
private theorem r1_13m101z4 : projection projectTab 28 r1_13m101=0 := by decide +kernel
private theorem r1_13m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m101=0 := by
  apply bucket_cert u h 0 r1_13m101 r1_13m101shape
  intro j
  fin_cases j
  · exact r1_13m101z0
  · exact r1_13m101z1
  · exact r1_13m101z2
  · exact r1_13m101z3
  · exact r1_13m101z4
private def r1_13m120 := bucket (1,2,0) r1_13input
private theorem r1_13m120shape : ∀ t∈r1_13m120, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_13m120z0 : projection projectTab 4 r1_13m120=0 := by decide +kernel
private theorem r1_13m120z1 : projection projectTab 11 r1_13m120=0 := by decide +kernel
private theorem r1_13m120z2 : projection projectTab 18 r1_13m120=0 := by decide +kernel
private theorem r1_13m120z3 : projection projectTab 25 r1_13m120=0 := by decide +kernel
private theorem r1_13m120z4 : projection projectTab 32 r1_13m120=0 := by decide +kernel
private theorem r1_13m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m120=0 := by
  apply bucket_cert u h 4 r1_13m120 r1_13m120shape
  intro j
  fin_cases j
  · exact r1_13m120z0
  · exact r1_13m120z1
  · exact r1_13m120z2
  · exact r1_13m120z3
  · exact r1_13m120z4
private def r1_13m210 := bucket (2,1,0) r1_13input
private theorem r1_13m210shape : ∀ t∈r1_13m210, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_13m210z0 : projection projectTab 3 r1_13m210=0 := by decide +kernel
private theorem r1_13m210z1 : projection projectTab 10 r1_13m210=0 := by decide +kernel
private theorem r1_13m210z2 : projection projectTab 17 r1_13m210=0 := by decide +kernel
private theorem r1_13m210z3 : projection projectTab 24 r1_13m210=0 := by decide +kernel
private theorem r1_13m210z4 : projection projectTab 31 r1_13m210=0 := by decide +kernel
private theorem r1_13m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m210=0 := by
  apply bucket_cert u h 3 r1_13m210 r1_13m210shape
  intro j
  fin_cases j
  · exact r1_13m210z0
  · exact r1_13m210z1
  · exact r1_13m210z2
  · exact r1_13m210z3
  · exact r1_13m210z4
private def r1_13m300 := bucket (3,0,0) r1_13input
private theorem r1_13m300shape : ∀ t∈r1_13m300, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_13m300z0 : projection projectTab 2 r1_13m300=0 := by decide +kernel
private theorem r1_13m300z1 : projection projectTab 9 r1_13m300=0 := by decide +kernel
private theorem r1_13m300z2 : projection projectTab 16 r1_13m300=0 := by decide +kernel
private theorem r1_13m300z3 : projection projectTab 23 r1_13m300=0 := by decide +kernel
private theorem r1_13m300z4 : projection projectTab 30 r1_13m300=0 := by decide +kernel
private theorem r1_13m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_13m300=0 := by
  apply bucket_cert u h 2 r1_13m300 r1_13m300shape
  intro j
  fin_cases j
  · exact r1_13m300z0
  · exact r1_13m300z1
  · exact r1_13m300z2
  · exact r1_13m300z3
  · exact r1_13m300z4
private def r1_13set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_13covers : ∀ t∈r1_13input, t.1∈r1_13set := by decide +kernel
theorem r1_13scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 13=groupedValue u (W2Check.parMon r s h) wanted0 := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_13set r1_13covers
  intro t ht
  simp only [r1_13set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_13m010value u (published_root u H)
  · exact r1_13m011value u (published_root u H)
  · exact r1_13m030value u (published_root u H)
  · exact r1_13m100value u (published_root u H)
  · exact r1_13m101value u (published_root u H)
  · exact r1_13m120value u (published_root u H)
  · exact r1_13m210value u (published_root u H)
  · exact r1_13m300value u (published_root u H)
theorem endZero0 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (hz:W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 13=0) :
    W2Terminal.w2Eqn 0 u r s h=0 := by
  have e:=r1_13scaled u r s h H
  rw [hz,mul_zero,wanted_value0] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num [weight0])
end W2Projection

namespace W2Projection
private def r1_14input := discrepancy 1 14 wanted1
private def r1_14m010 := bucket (0,1,0) r1_14input
private theorem r1_14m010shape : ∀ t∈r1_14m010, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r1_14m010z0 : projection projectTab 5 r1_14m010=0 := by decide +kernel
private theorem r1_14m010z1 : projection projectTab 12 r1_14m010=0 := by decide +kernel
private theorem r1_14m010z2 : projection projectTab 19 r1_14m010=0 := by decide +kernel
private theorem r1_14m010z3 : projection projectTab 26 r1_14m010=0 := by decide +kernel
private theorem r1_14m010z4 : projection projectTab 33 r1_14m010=0 := by decide +kernel
private theorem r1_14m010value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m010=0 := by
  apply bucket_cert u h 5 r1_14m010 r1_14m010shape
  intro j
  fin_cases j
  · exact r1_14m010z0
  · exact r1_14m010z1
  · exact r1_14m010z2
  · exact r1_14m010z3
  · exact r1_14m010z4
private def r1_14m011 := bucket (0,1,1) r1_14input
private theorem r1_14m011shape : ∀ t∈r1_14m011, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r1_14m011z0 : projection projectTab 0 r1_14m011=0 := by decide +kernel
private theorem r1_14m011z1 : projection projectTab 7 r1_14m011=0 := by decide +kernel
private theorem r1_14m011z2 : projection projectTab 14 r1_14m011=0 := by decide +kernel
private theorem r1_14m011z3 : projection projectTab 21 r1_14m011=0 := by decide +kernel
private theorem r1_14m011z4 : projection projectTab 28 r1_14m011=0 := by decide +kernel
private theorem r1_14m011value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m011=0 := by
  apply bucket_cert u h 0 r1_14m011 r1_14m011shape
  intro j
  fin_cases j
  · exact r1_14m011z0
  · exact r1_14m011z1
  · exact r1_14m011z2
  · exact r1_14m011z3
  · exact r1_14m011z4
private def r1_14m030 := bucket (0,3,0) r1_14input
private theorem r1_14m030shape : ∀ t∈r1_14m030, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_14m030z0 : projection projectTab 4 r1_14m030=0 := by decide +kernel
private theorem r1_14m030z1 : projection projectTab 11 r1_14m030=0 := by decide +kernel
private theorem r1_14m030z2 : projection projectTab 18 r1_14m030=0 := by decide +kernel
private theorem r1_14m030z3 : projection projectTab 25 r1_14m030=0 := by decide +kernel
private theorem r1_14m030z4 : projection projectTab 32 r1_14m030=0 := by decide +kernel
private theorem r1_14m030value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m030=0 := by
  apply bucket_cert u h 4 r1_14m030 r1_14m030shape
  intro j
  fin_cases j
  · exact r1_14m030z0
  · exact r1_14m030z1
  · exact r1_14m030z2
  · exact r1_14m030z3
  · exact r1_14m030z4
private def r1_14m100 := bucket (1,0,0) r1_14input
private theorem r1_14m100shape : ∀ t∈r1_14m100, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r1_14m100z0 : projection projectTab 4 r1_14m100=0 := by decide +kernel
private theorem r1_14m100z1 : projection projectTab 11 r1_14m100=0 := by decide +kernel
private theorem r1_14m100z2 : projection projectTab 18 r1_14m100=0 := by decide +kernel
private theorem r1_14m100z3 : projection projectTab 25 r1_14m100=0 := by decide +kernel
private theorem r1_14m100z4 : projection projectTab 32 r1_14m100=0 := by decide +kernel
private theorem r1_14m100value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m100=0 := by
  apply bucket_cert u h 4 r1_14m100 r1_14m100shape
  intro j
  fin_cases j
  · exact r1_14m100z0
  · exact r1_14m100z1
  · exact r1_14m100z2
  · exact r1_14m100z3
  · exact r1_14m100z4
private def r1_14m101 := bucket (1,0,1) r1_14input
private theorem r1_14m101shape : ∀ t∈r1_14m101, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r1_14m101z0 : projection projectTab 6 r1_14m101=0 := by decide +kernel
private theorem r1_14m101z1 : projection projectTab 13 r1_14m101=0 := by decide +kernel
private theorem r1_14m101z2 : projection projectTab 20 r1_14m101=0 := by decide +kernel
private theorem r1_14m101z3 : projection projectTab 27 r1_14m101=0 := by decide +kernel
private theorem r1_14m101z4 : projection projectTab 34 r1_14m101=0 := by decide +kernel
private theorem r1_14m101value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m101=0 := by
  apply bucket_cert u h 6 r1_14m101 r1_14m101shape
  intro j
  fin_cases j
  · exact r1_14m101z0
  · exact r1_14m101z1
  · exact r1_14m101z2
  · exact r1_14m101z3
  · exact r1_14m101z4
private def r1_14m120 := bucket (1,2,0) r1_14input
private theorem r1_14m120shape : ∀ t∈r1_14m120, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r1_14m120z0 : projection projectTab 3 r1_14m120=0 := by decide +kernel
private theorem r1_14m120z1 : projection projectTab 10 r1_14m120=0 := by decide +kernel
private theorem r1_14m120z2 : projection projectTab 17 r1_14m120=0 := by decide +kernel
private theorem r1_14m120z3 : projection projectTab 24 r1_14m120=0 := by decide +kernel
private theorem r1_14m120z4 : projection projectTab 31 r1_14m120=0 := by decide +kernel
private theorem r1_14m120value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m120=0 := by
  apply bucket_cert u h 3 r1_14m120 r1_14m120shape
  intro j
  fin_cases j
  · exact r1_14m120z0
  · exact r1_14m120z1
  · exact r1_14m120z2
  · exact r1_14m120z3
  · exact r1_14m120z4
private def r1_14m210 := bucket (2,1,0) r1_14input
private theorem r1_14m210shape : ∀ t∈r1_14m210, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r1_14m210z0 : projection projectTab 2 r1_14m210=0 := by decide +kernel
private theorem r1_14m210z1 : projection projectTab 9 r1_14m210=0 := by decide +kernel
private theorem r1_14m210z2 : projection projectTab 16 r1_14m210=0 := by decide +kernel
private theorem r1_14m210z3 : projection projectTab 23 r1_14m210=0 := by decide +kernel
private theorem r1_14m210z4 : projection projectTab 30 r1_14m210=0 := by decide +kernel
private theorem r1_14m210value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m210=0 := by
  apply bucket_cert u h 2 r1_14m210 r1_14m210shape
  intro j
  fin_cases j
  · exact r1_14m210z0
  · exact r1_14m210z1
  · exact r1_14m210z2
  · exact r1_14m210z3
  · exact r1_14m210z4
private def r1_14m300 := bucket (3,0,0) r1_14input
private theorem r1_14m300shape : ∀ t∈r1_14m300, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r1_14m300z0 : projection projectTab 1 r1_14m300=0 := by decide +kernel
private theorem r1_14m300z1 : projection projectTab 8 r1_14m300=0 := by decide +kernel
private theorem r1_14m300z2 : projection projectTab 15 r1_14m300=0 := by decide +kernel
private theorem r1_14m300z3 : projection projectTab 22 r1_14m300=0 := by decide +kernel
private theorem r1_14m300z4 : projection projectTab 29 r1_14m300=0 := by decide +kernel
private theorem r1_14m300value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r1_14m300=0 := by
  apply bucket_cert u h 1 r1_14m300 r1_14m300shape
  intro j
  fin_cases j
  · exact r1_14m300z0
  · exact r1_14m300z1
  · exact r1_14m300z2
  · exact r1_14m300z3
  · exact r1_14m300z4
private def r1_14set : Finset PM := {(0,1,0),(0,1,1),(0,3,0),(1,0,0),(1,0,1),(1,2,0),(2,1,0),(3,0,0)}
private theorem r1_14covers : ∀ t∈r1_14input, t.1∈r1_14set := by decide +kernel
theorem r1_14scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 14=groupedValue u (W2Check.parMon r s h) wanted1 := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r1_14set r1_14covers
  intro t ht
  simp only [r1_14set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r1_14m010value u (published_root u H)
  · exact r1_14m011value u (published_root u H)
  · exact r1_14m030value u (published_root u H)
  · exact r1_14m100value u (published_root u H)
  · exact r1_14m101value u (published_root u H)
  · exact r1_14m120value u (published_root u H)
  · exact r1_14m210value u (published_root u H)
  · exact r1_14m300value u (published_root u H)
theorem endZero1 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (hz:W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 1 14=0) :
    W2Terminal.w2Eqn 1 u r s h=0 := by
  have e:=r1_14scaled u r s h H
  rw [hz,mul_zero,wanted_value1] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num [weight1])
end W2Projection

namespace W2Projection
private def r0_2input := discrepancy 0 2 wanted2
private def r0_2m000 := bucket (0,0,0) r0_2input
private theorem r0_2m000shape : ∀ t∈r0_2m000, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r0_2m000z0 : projection projectTab 0 r0_2m000=0 := by decide +kernel
private theorem r0_2m000z1 : projection projectTab 7 r0_2m000=0 := by decide +kernel
private theorem r0_2m000z2 : projection projectTab 14 r0_2m000=0 := by decide +kernel
private theorem r0_2m000z3 : projection projectTab 21 r0_2m000=0 := by decide +kernel
private theorem r0_2m000z4 : projection projectTab 28 r0_2m000=0 := by decide +kernel
private theorem r0_2m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m000=0 := by
  apply bucket_cert u h 0 r0_2m000 r0_2m000shape
  intro j
  fin_cases j
  · exact r0_2m000z0
  · exact r0_2m000z1
  · exact r0_2m000z2
  · exact r0_2m000z3
  · exact r0_2m000z4
private def r0_2m001 := bucket (0,0,1) r0_2input
private theorem r0_2m001shape : ∀ t∈r0_2m001, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r0_2m001z0 : projection projectTab 2 r0_2m001=0 := by decide +kernel
private theorem r0_2m001z1 : projection projectTab 9 r0_2m001=0 := by decide +kernel
private theorem r0_2m001z2 : projection projectTab 16 r0_2m001=0 := by decide +kernel
private theorem r0_2m001z3 : projection projectTab 23 r0_2m001=0 := by decide +kernel
private theorem r0_2m001z4 : projection projectTab 30 r0_2m001=0 := by decide +kernel
private theorem r0_2m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m001=0 := by
  apply bucket_cert u h 2 r0_2m001 r0_2m001shape
  intro j
  fin_cases j
  · exact r0_2m001z0
  · exact r0_2m001z1
  · exact r0_2m001z2
  · exact r0_2m001z3
  · exact r0_2m001z4
private def r0_2m002 := bucket (0,0,2) r0_2input
private theorem r0_2m002shape : ∀ t∈r0_2m002, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r0_2m002z0 : projection projectTab 4 r0_2m002=0 := by decide +kernel
private theorem r0_2m002z1 : projection projectTab 11 r0_2m002=0 := by decide +kernel
private theorem r0_2m002z2 : projection projectTab 18 r0_2m002=0 := by decide +kernel
private theorem r0_2m002z3 : projection projectTab 25 r0_2m002=0 := by decide +kernel
private theorem r0_2m002z4 : projection projectTab 32 r0_2m002=0 := by decide +kernel
private theorem r0_2m002value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m002=0 := by
  apply bucket_cert u h 4 r0_2m002 r0_2m002shape
  intro j
  fin_cases j
  · exact r0_2m002z0
  · exact r0_2m002z1
  · exact r0_2m002z2
  · exact r0_2m002z3
  · exact r0_2m002z4
private def r0_2m020 := bucket (0,2,0) r0_2input
private theorem r0_2m020shape : ∀ t∈r0_2m020, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r0_2m020z0 : projection projectTab 6 r0_2m020=0 := by decide +kernel
private theorem r0_2m020z1 : projection projectTab 13 r0_2m020=0 := by decide +kernel
private theorem r0_2m020z2 : projection projectTab 20 r0_2m020=0 := by decide +kernel
private theorem r0_2m020z3 : projection projectTab 27 r0_2m020=0 := by decide +kernel
private theorem r0_2m020z4 : projection projectTab 34 r0_2m020=0 := by decide +kernel
private theorem r0_2m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m020=0 := by
  apply bucket_cert u h 6 r0_2m020 r0_2m020shape
  intro j
  fin_cases j
  · exact r0_2m020z0
  · exact r0_2m020z1
  · exact r0_2m020z2
  · exact r0_2m020z3
  · exact r0_2m020z4
private def r0_2m021 := bucket (0,2,1) r0_2input
private theorem r0_2m021shape : ∀ t∈r0_2m021, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r0_2m021z0 : projection projectTab 1 r0_2m021=0 := by decide +kernel
private theorem r0_2m021z1 : projection projectTab 8 r0_2m021=0 := by decide +kernel
private theorem r0_2m021z2 : projection projectTab 15 r0_2m021=0 := by decide +kernel
private theorem r0_2m021z3 : projection projectTab 22 r0_2m021=0 := by decide +kernel
private theorem r0_2m021z4 : projection projectTab 29 r0_2m021=0 := by decide +kernel
private theorem r0_2m021value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m021=0 := by
  apply bucket_cert u h 1 r0_2m021 r0_2m021shape
  intro j
  fin_cases j
  · exact r0_2m021z0
  · exact r0_2m021z1
  · exact r0_2m021z2
  · exact r0_2m021z3
  · exact r0_2m021z4
private def r0_2m040 := bucket (0,4,0) r0_2input
private theorem r0_2m040shape : ∀ t∈r0_2m040, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r0_2m040z0 : projection projectTab 5 r0_2m040=0 := by decide +kernel
private theorem r0_2m040z1 : projection projectTab 12 r0_2m040=0 := by decide +kernel
private theorem r0_2m040z2 : projection projectTab 19 r0_2m040=0 := by decide +kernel
private theorem r0_2m040z3 : projection projectTab 26 r0_2m040=0 := by decide +kernel
private theorem r0_2m040z4 : projection projectTab 33 r0_2m040=0 := by decide +kernel
private theorem r0_2m040value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m040=0 := by
  apply bucket_cert u h 5 r0_2m040 r0_2m040shape
  intro j
  fin_cases j
  · exact r0_2m040z0
  · exact r0_2m040z1
  · exact r0_2m040z2
  · exact r0_2m040z3
  · exact r0_2m040z4
private def r0_2m110 := bucket (1,1,0) r0_2input
private theorem r0_2m110shape : ∀ t∈r0_2m110, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r0_2m110z0 : projection projectTab 5 r0_2m110=0 := by decide +kernel
private theorem r0_2m110z1 : projection projectTab 12 r0_2m110=0 := by decide +kernel
private theorem r0_2m110z2 : projection projectTab 19 r0_2m110=0 := by decide +kernel
private theorem r0_2m110z3 : projection projectTab 26 r0_2m110=0 := by decide +kernel
private theorem r0_2m110z4 : projection projectTab 33 r0_2m110=0 := by decide +kernel
private theorem r0_2m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m110=0 := by
  apply bucket_cert u h 5 r0_2m110 r0_2m110shape
  intro j
  fin_cases j
  · exact r0_2m110z0
  · exact r0_2m110z1
  · exact r0_2m110z2
  · exact r0_2m110z3
  · exact r0_2m110z4
private def r0_2m111 := bucket (1,1,1) r0_2input
private theorem r0_2m111shape : ∀ t∈r0_2m111, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r0_2m111z0 : projection projectTab 0 r0_2m111=0 := by decide +kernel
private theorem r0_2m111z1 : projection projectTab 7 r0_2m111=0 := by decide +kernel
private theorem r0_2m111z2 : projection projectTab 14 r0_2m111=0 := by decide +kernel
private theorem r0_2m111z3 : projection projectTab 21 r0_2m111=0 := by decide +kernel
private theorem r0_2m111z4 : projection projectTab 28 r0_2m111=0 := by decide +kernel
private theorem r0_2m111value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m111=0 := by
  apply bucket_cert u h 0 r0_2m111 r0_2m111shape
  intro j
  fin_cases j
  · exact r0_2m111z0
  · exact r0_2m111z1
  · exact r0_2m111z2
  · exact r0_2m111z3
  · exact r0_2m111z4
private def r0_2m130 := bucket (1,3,0) r0_2input
private theorem r0_2m130shape : ∀ t∈r0_2m130, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r0_2m130z0 : projection projectTab 4 r0_2m130=0 := by decide +kernel
private theorem r0_2m130z1 : projection projectTab 11 r0_2m130=0 := by decide +kernel
private theorem r0_2m130z2 : projection projectTab 18 r0_2m130=0 := by decide +kernel
private theorem r0_2m130z3 : projection projectTab 25 r0_2m130=0 := by decide +kernel
private theorem r0_2m130z4 : projection projectTab 32 r0_2m130=0 := by decide +kernel
private theorem r0_2m130value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m130=0 := by
  apply bucket_cert u h 4 r0_2m130 r0_2m130shape
  intro j
  fin_cases j
  · exact r0_2m130z0
  · exact r0_2m130z1
  · exact r0_2m130z2
  · exact r0_2m130z3
  · exact r0_2m130z4
private def r0_2m200 := bucket (2,0,0) r0_2input
private theorem r0_2m200shape : ∀ t∈r0_2m200, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r0_2m200z0 : projection projectTab 4 r0_2m200=0 := by decide +kernel
private theorem r0_2m200z1 : projection projectTab 11 r0_2m200=0 := by decide +kernel
private theorem r0_2m200z2 : projection projectTab 18 r0_2m200=0 := by decide +kernel
private theorem r0_2m200z3 : projection projectTab 25 r0_2m200=0 := by decide +kernel
private theorem r0_2m200z4 : projection projectTab 32 r0_2m200=0 := by decide +kernel
private theorem r0_2m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m200=0 := by
  apply bucket_cert u h 4 r0_2m200 r0_2m200shape
  intro j
  fin_cases j
  · exact r0_2m200z0
  · exact r0_2m200z1
  · exact r0_2m200z2
  · exact r0_2m200z3
  · exact r0_2m200z4
private def r0_2m201 := bucket (2,0,1) r0_2input
private theorem r0_2m201shape : ∀ t∈r0_2m201, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r0_2m201z0 : projection projectTab 6 r0_2m201=0 := by decide +kernel
private theorem r0_2m201z1 : projection projectTab 13 r0_2m201=0 := by decide +kernel
private theorem r0_2m201z2 : projection projectTab 20 r0_2m201=0 := by decide +kernel
private theorem r0_2m201z3 : projection projectTab 27 r0_2m201=0 := by decide +kernel
private theorem r0_2m201z4 : projection projectTab 34 r0_2m201=0 := by decide +kernel
private theorem r0_2m201value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m201=0 := by
  apply bucket_cert u h 6 r0_2m201 r0_2m201shape
  intro j
  fin_cases j
  · exact r0_2m201z0
  · exact r0_2m201z1
  · exact r0_2m201z2
  · exact r0_2m201z3
  · exact r0_2m201z4
private def r0_2m220 := bucket (2,2,0) r0_2input
private theorem r0_2m220shape : ∀ t∈r0_2m220, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r0_2m220z0 : projection projectTab 3 r0_2m220=0 := by decide +kernel
private theorem r0_2m220z1 : projection projectTab 10 r0_2m220=0 := by decide +kernel
private theorem r0_2m220z2 : projection projectTab 17 r0_2m220=0 := by decide +kernel
private theorem r0_2m220z3 : projection projectTab 24 r0_2m220=0 := by decide +kernel
private theorem r0_2m220z4 : projection projectTab 31 r0_2m220=0 := by decide +kernel
private theorem r0_2m220value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m220=0 := by
  apply bucket_cert u h 3 r0_2m220 r0_2m220shape
  intro j
  fin_cases j
  · exact r0_2m220z0
  · exact r0_2m220z1
  · exact r0_2m220z2
  · exact r0_2m220z3
  · exact r0_2m220z4
private def r0_2m310 := bucket (3,1,0) r0_2input
private theorem r0_2m310shape : ∀ t∈r0_2m310, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r0_2m310z0 : projection projectTab 2 r0_2m310=0 := by decide +kernel
private theorem r0_2m310z1 : projection projectTab 9 r0_2m310=0 := by decide +kernel
private theorem r0_2m310z2 : projection projectTab 16 r0_2m310=0 := by decide +kernel
private theorem r0_2m310z3 : projection projectTab 23 r0_2m310=0 := by decide +kernel
private theorem r0_2m310z4 : projection projectTab 30 r0_2m310=0 := by decide +kernel
private theorem r0_2m310value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m310=0 := by
  apply bucket_cert u h 2 r0_2m310 r0_2m310shape
  intro j
  fin_cases j
  · exact r0_2m310z0
  · exact r0_2m310z1
  · exact r0_2m310z2
  · exact r0_2m310z3
  · exact r0_2m310z4
private def r0_2m400 := bucket (4,0,0) r0_2input
private theorem r0_2m400shape : ∀ t∈r0_2m400, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r0_2m400z0 : projection projectTab 1 r0_2m400=0 := by decide +kernel
private theorem r0_2m400z1 : projection projectTab 8 r0_2m400=0 := by decide +kernel
private theorem r0_2m400z2 : projection projectTab 15 r0_2m400=0 := by decide +kernel
private theorem r0_2m400z3 : projection projectTab 22 r0_2m400=0 := by decide +kernel
private theorem r0_2m400z4 : projection projectTab 29 r0_2m400=0 := by decide +kernel
private theorem r0_2m400value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_2m400=0 := by
  apply bucket_cert u h 1 r0_2m400 r0_2m400shape
  intro j
  fin_cases j
  · exact r0_2m400z0
  · exact r0_2m400z1
  · exact r0_2m400z2
  · exact r0_2m400z3
  · exact r0_2m400z4
private def r0_2set : Finset PM := {(0,0,0),(0,0,1),(0,0,2),(0,2,0),(0,2,1),(0,4,0),(1,1,0),(1,1,1),(1,3,0),(2,0,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0)}
private theorem r0_2covers : ∀ t∈r0_2input, t.1∈r0_2set := by decide +kernel
theorem r0_2scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 2=groupedValue u (W2Check.parMon r s h) wanted2 := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r0_2set r0_2covers
  intro t ht
  simp only [r0_2set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r0_2m000value u (published_root u H)
  · exact r0_2m001value u (published_root u H)
  · exact r0_2m002value u (published_root u H)
  · exact r0_2m020value u (published_root u H)
  · exact r0_2m021value u (published_root u H)
  · exact r0_2m040value u (published_root u H)
  · exact r0_2m110value u (published_root u H)
  · exact r0_2m111value u (published_root u H)
  · exact r0_2m130value u (published_root u H)
  · exact r0_2m200value u (published_root u H)
  · exact r0_2m201value u (published_root u H)
  · exact r0_2m220value u (published_root u H)
  · exact r0_2m310value u (published_root u H)
  · exact r0_2m400value u (published_root u H)
theorem endZero2 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (hz:W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 2=0) :
    W2Terminal.w2Eqn 2 u r s h=0 := by
  have e:=r0_2scaled u r s h H
  rw [hz,mul_zero,wanted_value2] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num [weight2])
end W2Projection

namespace W2Projection
private def r0_4input := discrepancy 0 4 wanted3
private def r0_4m000 := bucket (0,0,0) r0_4input
private theorem r0_4m000shape : ∀ t∈r0_4m000, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r0_4m000z0 : projection projectTab 5 r0_4m000=0 := by decide +kernel
private theorem r0_4m000z1 : projection projectTab 12 r0_4m000=0 := by decide +kernel
private theorem r0_4m000z2 : projection projectTab 19 r0_4m000=0 := by decide +kernel
private theorem r0_4m000z3 : projection projectTab 26 r0_4m000=0 := by decide +kernel
private theorem r0_4m000z4 : projection projectTab 33 r0_4m000=0 := by decide +kernel
private theorem r0_4m000value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m000=0 := by
  apply bucket_cert u h 5 r0_4m000 r0_4m000shape
  intro j
  fin_cases j
  · exact r0_4m000z0
  · exact r0_4m000z1
  · exact r0_4m000z2
  · exact r0_4m000z3
  · exact r0_4m000z4
private def r0_4m001 := bucket (0,0,1) r0_4input
private theorem r0_4m001shape : ∀ t∈r0_4m001, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r0_4m001z0 : projection projectTab 0 r0_4m001=0 := by decide +kernel
private theorem r0_4m001z1 : projection projectTab 7 r0_4m001=0 := by decide +kernel
private theorem r0_4m001z2 : projection projectTab 14 r0_4m001=0 := by decide +kernel
private theorem r0_4m001z3 : projection projectTab 21 r0_4m001=0 := by decide +kernel
private theorem r0_4m001z4 : projection projectTab 28 r0_4m001=0 := by decide +kernel
private theorem r0_4m001value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m001=0 := by
  apply bucket_cert u h 0 r0_4m001 r0_4m001shape
  intro j
  fin_cases j
  · exact r0_4m001z0
  · exact r0_4m001z1
  · exact r0_4m001z2
  · exact r0_4m001z3
  · exact r0_4m001z4
private def r0_4m002 := bucket (0,0,2) r0_4input
private theorem r0_4m002shape : ∀ t∈r0_4m002, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r0_4m002z0 : projection projectTab 2 r0_4m002=0 := by decide +kernel
private theorem r0_4m002z1 : projection projectTab 9 r0_4m002=0 := by decide +kernel
private theorem r0_4m002z2 : projection projectTab 16 r0_4m002=0 := by decide +kernel
private theorem r0_4m002z3 : projection projectTab 23 r0_4m002=0 := by decide +kernel
private theorem r0_4m002z4 : projection projectTab 30 r0_4m002=0 := by decide +kernel
private theorem r0_4m002value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m002=0 := by
  apply bucket_cert u h 2 r0_4m002 r0_4m002shape
  intro j
  fin_cases j
  · exact r0_4m002z0
  · exact r0_4m002z1
  · exact r0_4m002z2
  · exact r0_4m002z3
  · exact r0_4m002z4
private def r0_4m020 := bucket (0,2,0) r0_4input
private theorem r0_4m020shape : ∀ t∈r0_4m020, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r0_4m020z0 : projection projectTab 4 r0_4m020=0 := by decide +kernel
private theorem r0_4m020z1 : projection projectTab 11 r0_4m020=0 := by decide +kernel
private theorem r0_4m020z2 : projection projectTab 18 r0_4m020=0 := by decide +kernel
private theorem r0_4m020z3 : projection projectTab 25 r0_4m020=0 := by decide +kernel
private theorem r0_4m020z4 : projection projectTab 32 r0_4m020=0 := by decide +kernel
private theorem r0_4m020value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m020=0 := by
  apply bucket_cert u h 4 r0_4m020 r0_4m020shape
  intro j
  fin_cases j
  · exact r0_4m020z0
  · exact r0_4m020z1
  · exact r0_4m020z2
  · exact r0_4m020z3
  · exact r0_4m020z4
private def r0_4m021 := bucket (0,2,1) r0_4input
private theorem r0_4m021shape : ∀ t∈r0_4m021, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r0_4m021z0 : projection projectTab 6 r0_4m021=0 := by decide +kernel
private theorem r0_4m021z1 : projection projectTab 13 r0_4m021=0 := by decide +kernel
private theorem r0_4m021z2 : projection projectTab 20 r0_4m021=0 := by decide +kernel
private theorem r0_4m021z3 : projection projectTab 27 r0_4m021=0 := by decide +kernel
private theorem r0_4m021z4 : projection projectTab 34 r0_4m021=0 := by decide +kernel
private theorem r0_4m021value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m021=0 := by
  apply bucket_cert u h 6 r0_4m021 r0_4m021shape
  intro j
  fin_cases j
  · exact r0_4m021z0
  · exact r0_4m021z1
  · exact r0_4m021z2
  · exact r0_4m021z3
  · exact r0_4m021z4
private def r0_4m040 := bucket (0,4,0) r0_4input
private theorem r0_4m040shape : ∀ t∈r0_4m040, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r0_4m040z0 : projection projectTab 3 r0_4m040=0 := by decide +kernel
private theorem r0_4m040z1 : projection projectTab 10 r0_4m040=0 := by decide +kernel
private theorem r0_4m040z2 : projection projectTab 17 r0_4m040=0 := by decide +kernel
private theorem r0_4m040z3 : projection projectTab 24 r0_4m040=0 := by decide +kernel
private theorem r0_4m040z4 : projection projectTab 31 r0_4m040=0 := by decide +kernel
private theorem r0_4m040value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m040=0 := by
  apply bucket_cert u h 3 r0_4m040 r0_4m040shape
  intro j
  fin_cases j
  · exact r0_4m040z0
  · exact r0_4m040z1
  · exact r0_4m040z2
  · exact r0_4m040z3
  · exact r0_4m040z4
private def r0_4m110 := bucket (1,1,0) r0_4input
private theorem r0_4m110shape : ∀ t∈r0_4m110, t.1<69 ∧ Nat.mod t.1 7=3 := by decide +kernel
private theorem r0_4m110z0 : projection projectTab 3 r0_4m110=0 := by decide +kernel
private theorem r0_4m110z1 : projection projectTab 10 r0_4m110=0 := by decide +kernel
private theorem r0_4m110z2 : projection projectTab 17 r0_4m110=0 := by decide +kernel
private theorem r0_4m110z3 : projection projectTab 24 r0_4m110=0 := by decide +kernel
private theorem r0_4m110z4 : projection projectTab 31 r0_4m110=0 := by decide +kernel
private theorem r0_4m110value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m110=0 := by
  apply bucket_cert u h 3 r0_4m110 r0_4m110shape
  intro j
  fin_cases j
  · exact r0_4m110z0
  · exact r0_4m110z1
  · exact r0_4m110z2
  · exact r0_4m110z3
  · exact r0_4m110z4
private def r0_4m111 := bucket (1,1,1) r0_4input
private theorem r0_4m111shape : ∀ t∈r0_4m111, t.1<69 ∧ Nat.mod t.1 7=5 := by decide +kernel
private theorem r0_4m111z0 : projection projectTab 5 r0_4m111=0 := by decide +kernel
private theorem r0_4m111z1 : projection projectTab 12 r0_4m111=0 := by decide +kernel
private theorem r0_4m111z2 : projection projectTab 19 r0_4m111=0 := by decide +kernel
private theorem r0_4m111z3 : projection projectTab 26 r0_4m111=0 := by decide +kernel
private theorem r0_4m111z4 : projection projectTab 33 r0_4m111=0 := by decide +kernel
private theorem r0_4m111value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m111=0 := by
  apply bucket_cert u h 5 r0_4m111 r0_4m111shape
  intro j
  fin_cases j
  · exact r0_4m111z0
  · exact r0_4m111z1
  · exact r0_4m111z2
  · exact r0_4m111z3
  · exact r0_4m111z4
private def r0_4m130 := bucket (1,3,0) r0_4input
private theorem r0_4m130shape : ∀ t∈r0_4m130, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r0_4m130z0 : projection projectTab 2 r0_4m130=0 := by decide +kernel
private theorem r0_4m130z1 : projection projectTab 9 r0_4m130=0 := by decide +kernel
private theorem r0_4m130z2 : projection projectTab 16 r0_4m130=0 := by decide +kernel
private theorem r0_4m130z3 : projection projectTab 23 r0_4m130=0 := by decide +kernel
private theorem r0_4m130z4 : projection projectTab 30 r0_4m130=0 := by decide +kernel
private theorem r0_4m130value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m130=0 := by
  apply bucket_cert u h 2 r0_4m130 r0_4m130shape
  intro j
  fin_cases j
  · exact r0_4m130z0
  · exact r0_4m130z1
  · exact r0_4m130z2
  · exact r0_4m130z3
  · exact r0_4m130z4
private def r0_4m200 := bucket (2,0,0) r0_4input
private theorem r0_4m200shape : ∀ t∈r0_4m200, t.1<69 ∧ Nat.mod t.1 7=2 := by decide +kernel
private theorem r0_4m200z0 : projection projectTab 2 r0_4m200=0 := by decide +kernel
private theorem r0_4m200z1 : projection projectTab 9 r0_4m200=0 := by decide +kernel
private theorem r0_4m200z2 : projection projectTab 16 r0_4m200=0 := by decide +kernel
private theorem r0_4m200z3 : projection projectTab 23 r0_4m200=0 := by decide +kernel
private theorem r0_4m200z4 : projection projectTab 30 r0_4m200=0 := by decide +kernel
private theorem r0_4m200value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m200=0 := by
  apply bucket_cert u h 2 r0_4m200 r0_4m200shape
  intro j
  fin_cases j
  · exact r0_4m200z0
  · exact r0_4m200z1
  · exact r0_4m200z2
  · exact r0_4m200z3
  · exact r0_4m200z4
private def r0_4m201 := bucket (2,0,1) r0_4input
private theorem r0_4m201shape : ∀ t∈r0_4m201, t.1<69 ∧ Nat.mod t.1 7=4 := by decide +kernel
private theorem r0_4m201z0 : projection projectTab 4 r0_4m201=0 := by decide +kernel
private theorem r0_4m201z1 : projection projectTab 11 r0_4m201=0 := by decide +kernel
private theorem r0_4m201z2 : projection projectTab 18 r0_4m201=0 := by decide +kernel
private theorem r0_4m201z3 : projection projectTab 25 r0_4m201=0 := by decide +kernel
private theorem r0_4m201z4 : projection projectTab 32 r0_4m201=0 := by decide +kernel
private theorem r0_4m201value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m201=0 := by
  apply bucket_cert u h 4 r0_4m201 r0_4m201shape
  intro j
  fin_cases j
  · exact r0_4m201z0
  · exact r0_4m201z1
  · exact r0_4m201z2
  · exact r0_4m201z3
  · exact r0_4m201z4
private def r0_4m220 := bucket (2,2,0) r0_4input
private theorem r0_4m220shape : ∀ t∈r0_4m220, t.1<69 ∧ Nat.mod t.1 7=1 := by decide +kernel
private theorem r0_4m220z0 : projection projectTab 1 r0_4m220=0 := by decide +kernel
private theorem r0_4m220z1 : projection projectTab 8 r0_4m220=0 := by decide +kernel
private theorem r0_4m220z2 : projection projectTab 15 r0_4m220=0 := by decide +kernel
private theorem r0_4m220z3 : projection projectTab 22 r0_4m220=0 := by decide +kernel
private theorem r0_4m220z4 : projection projectTab 29 r0_4m220=0 := by decide +kernel
private theorem r0_4m220value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m220=0 := by
  apply bucket_cert u h 1 r0_4m220 r0_4m220shape
  intro j
  fin_cases j
  · exact r0_4m220z0
  · exact r0_4m220z1
  · exact r0_4m220z2
  · exact r0_4m220z3
  · exact r0_4m220z4
private def r0_4m310 := bucket (3,1,0) r0_4input
private theorem r0_4m310shape : ∀ t∈r0_4m310, t.1<69 ∧ Nat.mod t.1 7=0 := by decide +kernel
private theorem r0_4m310z0 : projection projectTab 0 r0_4m310=0 := by decide +kernel
private theorem r0_4m310z1 : projection projectTab 7 r0_4m310=0 := by decide +kernel
private theorem r0_4m310z2 : projection projectTab 14 r0_4m310=0 := by decide +kernel
private theorem r0_4m310z3 : projection projectTab 21 r0_4m310=0 := by decide +kernel
private theorem r0_4m310z4 : projection projectTab 28 r0_4m310=0 := by decide +kernel
private theorem r0_4m310value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m310=0 := by
  apply bucket_cert u h 0 r0_4m310 r0_4m310shape
  intro j
  fin_cases j
  · exact r0_4m310z0
  · exact r0_4m310z1
  · exact r0_4m310z2
  · exact r0_4m310z3
  · exact r0_4m310z4
private def r0_4m400 := bucket (4,0,0) r0_4input
private theorem r0_4m400shape : ∀ t∈r0_4m400, t.1<69 ∧ Nat.mod t.1 7=6 := by decide +kernel
private theorem r0_4m400z0 : projection projectTab 6 r0_4m400=0 := by decide +kernel
private theorem r0_4m400z1 : projection projectTab 13 r0_4m400=0 := by decide +kernel
private theorem r0_4m400z2 : projection projectTab 20 r0_4m400=0 := by decide +kernel
private theorem r0_4m400z3 : projection projectTab 27 r0_4m400=0 := by decide +kernel
private theorem r0_4m400z4 : projection projectTab 34 r0_4m400=0 := by decide +kernel
private theorem r0_4m400value {K : Type*} [Field K] [CharZero K] (u : K) (h : polynomialG (u^7)=0) : value u r0_4m400=0 := by
  apply bucket_cert u h 6 r0_4m400 r0_4m400shape
  intro j
  fin_cases j
  · exact r0_4m400z0
  · exact r0_4m400z1
  · exact r0_4m400z2
  · exact r0_4m400z3
  · exact r0_4m400z4
private def r0_4set : Finset PM := {(0,0,0),(0,0,1),(0,0,2),(0,2,0),(0,2,1),(0,4,0),(1,1,0),(1,1,1),(1,3,0),(2,0,0),(2,0,1),(2,2,0),(3,1,0),(4,0,0)}
private theorem r0_4covers : ∀ t∈r0_4input, t.1∈r0_4set := by decide +kernel
theorem r0_4scaled {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0) :
    (scaleD:K)^2*W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 4=groupedValue u (W2Check.parMon r s h) wanted3 := by
  apply from_buckets _ _ _ _ pEntries_good qEntries_good _ _ _ r0_4set r0_4covers
  intro t ht
  simp only [r0_4set,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact r0_4m000value u (published_root u H)
  · exact r0_4m001value u (published_root u H)
  · exact r0_4m002value u (published_root u H)
  · exact r0_4m020value u (published_root u H)
  · exact r0_4m021value u (published_root u H)
  · exact r0_4m040value u (published_root u H)
  · exact r0_4m110value u (published_root u H)
  · exact r0_4m111value u (published_root u H)
  · exact r0_4m130value u (published_root u H)
  · exact r0_4m200value u (published_root u H)
  · exact r0_4m201value u (published_root u H)
  · exact r0_4m220value u (published_root u H)
  · exact r0_4m310value u (published_root u H)
  · exact r0_4m400value u (published_root u H)
theorem endZero3 {K : Type*} [Field K] [CharZero K] (u r s h : K) (H : w2qPublished0 (u^7)=0)
    (hz:W2BranchRows.row (W2Check.candP u r s h) (W2Check.candQ u r s h) 0 4=0) :
    W2Terminal.w2Eqn 3 u r s h=0 := by
  have e:=r0_4scaled u r s h H
  rw [hz,mul_zero,wanted_value3] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num [weight3])
end W2Projection
