import Conjectures.PlanarJacobian.WindowBranch2Certificate.Frontend
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF

noncomputable section
namespace W2BranchRows
theorem maskCongruence {K : Type*} [Field K] (p q p' q' : Nat → Nat → K) (k m : Nat)
    (hp : ∀ e ∈ ps, 0<e.2 → p e.1 e.2=p' e.1 e.2)
    (hq : ∀ e ∈ qs, 0<e.2 → q e.1 e.2=q' e.1 e.2) :
    row p q k m = row p' q' k m := by
  rw [row_eq_sparse,row_eq_sparse]
  apply Finset.sum_congr rfl
  rintro ⟨e,f⟩ hf
  obtain ⟨hef,_,_,hne⟩ := Finset.mem_filter.mp hf
  change e.1*f.2 ≠ e.2*f.1 at hne
  have he := (Finset.mem_product.mp hef).1
  have hqf := (Finset.mem_product.mp hef).2
  have hpe : 0<e.2 := by
    have bound : e.1 ≤ 2*e.2 := (Finset.mem_filter.mp he).2
    apply Nat.lt_of_not_ge
    intro h
    have a : e.2=0 := by omega
    have b : e.1=0 := by omega
    simp [a,b] at hne
  have hqe : 0<f.2 := by
    have bound : 2*f.1 ≤ 3*f.2 := (Finset.mem_filter.mp hqf).2
    apply Nat.lt_of_not_ge
    intro h
    have a : f.2=0 := by omega
    have b : f.1=0 := by omega
    simp [a,b] at hne
  simp only [val,hp e he hpe,hq f hqf hqe]
end W2BranchRows

namespace W2LayerPoly
open Polynomial W2BranchRows
variable {K : Type*} [Field K]

def v (a : ℕ → ℕ → K) (b : ℕ) (e : ℕ × ℕ) :=
  if e.1=b then a e.1 e.2 else 0
def band (s : Finset (ℕ×ℕ)) (a : ℕ → ℕ → K) (b : ℕ) : K[X] :=
  ∑ e ∈ s, monomial e.2 (v a b e)
def masked (a : ℕ → ℕ → K) (b i : ℕ) := if i=0 then 0 else a b i
def slice (s : Finset (ℕ×ℕ)) (a : ℕ → ℕ → K) (b : ℕ) := band s (masked a) b
def bracket (n m : ℕ) (P Q : K[X]) : K[X] :=
  C (n:K)*P*Q.derivative-C (m:K)*P.derivative*Q

private theorem monEuler (n : ℕ) (c : K) :
    X*(monomial n c).derivative = monomial n (c*n) := by
  cases n with
  | zero => simp
  | succ n => simp [X_mul_monomial]

private theorem euler (t : Finset (ℕ×ℕ)) (a : ℕ → ℕ → K) (b : ℕ) :
    X*(band t a b).derivative =
      ∑ e ∈ t, monomial e.2 (v a b e*e.2) := by
  simp only [band,map_sum,Finset.mul_sum,monEuler]

private theorem coeff_pair (s t : Finset (ℕ×ℕ)) (a b : (ℕ×ℕ) → K) (m : ℕ) :
    ((∑ e ∈ s, monomial e.2 (a e))*(∑ f ∈ t, monomial f.2 (b f))).coeff m =
      ∑ e ∈ s, ∑ f ∈ t, if e.2+f.2=m then a e*b f else 0 := by
  classical
  rw [Finset.sum_mul,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.mul_sum,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : e.2+f.2=m
  · simp [monomial_mul_monomial,coeff_monomial,h]
  · simp [monomial_mul_monomial,coeff_monomial,h,Ne.symm h]

theorem bicoeff (p q : ℕ → ℕ → K) (b c m : ℕ) :
    (bracket b c (band ps p b) (band qs q c)).coeff m =
    ∑ e ∈ ps, ∑ f ∈ qs, if e.1=b ∧ f.1=c ∧ e.2+f.2=m+1 then
      (((e.1:K)*f.2-(e.2:K)*f.1)*p e.1 e.2*q f.1 f.2) else 0 := by
  rw [← coeff_X_mul]
  have rel (P Q : K[X]) : X*bracket b c P Q =
      C (b:K)*(P*(X*Q.derivative))-C (c:K)*((X*P.derivative)*Q) := by
    unfold bracket; ring
  rw [rel,euler,euler]
  simp only [band,coeff_sub,coeff_C_mul,coeff_pair]
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro f _
  by_cases hb : e.1=b <;> by_cases hc : f.1=c <;> by_cases hm : e.2+f.2=m+1 <;>
    simp [v,hb,hc,hm] <;> ring

theorem slice_coeff (S : Finset (ℕ×ℕ)) (p : ℕ → ℕ → K) (b i : ℕ) :
    (slice S p b).coeff i = if (b,i)∈S ∧ i≠0 then p b i else 0 := by
  classical
  unfold slice band
  rw [finsetSum_coeff]
  have outside (e : ℕ×ℕ) (hne : e≠(b,i)) : (monomial e.2 (v (masked p) b e)).coeff i = 0 := by
    by_cases he : e.1=b
    · have hd : e.2≠i := fun hh => hne (Prod.ext he hh)
      simp [coeff_monomial,Finsupp.single_apply,hd,Ne.symm hd]
    · simp [v,he]
  by_cases hs : (b,i)∈S
  · rw [Finset.sum_eq_single_of_mem (b,i) hs (fun e _ hn => outside e hn)]
    by_cases hi : i=0 <;> simp [v,masked,hs,hi]
  · rw [Finset.sum_eq_zero (fun e he => outside e (fun hh => hs (hh ▸ he)))]
    simp [hs]
end W2LayerPoly
namespace W2LayerPoly
open Polynomial W2BranchRows
variable {K : Type*} [Field K]


theorem row1 (p q : ℕ → ℕ → K) (m : ℕ) :
    (bracket 2 0 (slice ps p 2) (slice qs q 0) + bracket 1 1 (slice ps p 1) (slice qs q 1) + bracket 0 2 (slice ps p 0) (slice qs q 2)).coeff m = row p q 1 m := by
  classical
  have same := maskCongruence (masked p) (masked q) p q 1 m
    (fun e _ hi => by simp [masked,hi.ne']) (fun e _ hi => by simp [masked,hi.ne'])
  rw [← same]
  simp only [slice,coeff_add,bicoeff,row,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ hb
  have eb : b<3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  apply Finset.sum_congr rfl
  rintro ⟨c,j⟩ hc
  have ec : c<4 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  by_cases hm : i+j=m+1 <;> interval_cases b <;> interval_cases c <;> simp [hm]

theorem row2 (p q : ℕ → ℕ → K) (m : ℕ) :
    (bracket 2 1 (slice ps p 2) (slice qs q 1) + bracket 1 2 (slice ps p 1) (slice qs q 2) + bracket 0 3 (slice ps p 0) (slice qs q 3)).coeff m = row p q 2 m := by
  classical
  have same := maskCongruence (masked p) (masked q) p q 2 m
    (fun e _ hi => by simp [masked,hi.ne']) (fun e _ hi => by simp [masked,hi.ne'])
  rw [← same]
  simp only [slice,coeff_add,bicoeff,row,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ hb
  have eb : b<3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  apply Finset.sum_congr rfl
  rintro ⟨c,j⟩ hc
  have ec : c<4 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  by_cases hm : i+j=m+1 <;> interval_cases b <;> interval_cases c <;> simp [hm]

theorem row3 (p q : ℕ → ℕ → K) (m : ℕ) :
    (bracket 2 2 (slice ps p 2) (slice qs q 2) + bracket 1 3 (slice ps p 1) (slice qs q 3)).coeff m = row p q 3 m := by
  classical
  have same := maskCongruence (masked p) (masked q) p q 3 m
    (fun e _ hi => by simp [masked,hi.ne']) (fun e _ hi => by simp [masked,hi.ne'])
  rw [← same]
  simp only [slice,coeff_add,bicoeff,row,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ hb
  have eb : b<3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  apply Finset.sum_congr rfl
  rintro ⟨c,j⟩ hc
  have ec : c<4 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  by_cases hm : i+j=m+1 <;> interval_cases b <;> interval_cases c <;> simp [hm]

theorem row4 (p q : ℕ → ℕ → K) (m : ℕ) :
    (bracket 2 3 (slice ps p 2) (slice qs q 3)).coeff m = row p q 4 m := by
  classical
  have same := maskCongruence (masked p) (masked q) p q 4 m
    (fun e _ hi => by simp [masked,hi.ne']) (fun e _ hi => by simp [masked,hi.ne'])
  rw [← same]
  simp only [slice,coeff_add,bicoeff,row,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨b,i⟩ hb
  have eb : b<3 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
  apply Finset.sum_congr rfl
  rintro ⟨c,j⟩ hc
  have ec : c<4 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).1
  by_cases hm : i+j=m+1 <;> interval_cases b <;> interval_cases c <;> simp [hm]

theorem all_far (p q : ℕ → ℕ → K) (k m : ℕ)
    (hbad : m=0 ∨ 19<m ∨ (3≤k ∧ m=1)) : row p q k m=0 := by
  rw [row_eq_sparse]
  apply Finset.sum_eq_zero
  rintro ⟨⟨b,i⟩,⟨c,j⟩⟩ h
  obtain ⟨he,hij,hbc,hne⟩ := Finset.mem_filter.mp h
  have hp := Finset.mem_filter.mp (Finset.mem_product.mp he).1
  have hq := Finset.mem_filter.mp (Finset.mem_product.mp he).2
  have hi : i<9 := Finset.mem_range.mp (Finset.mem_product.mp hp.1).2
  have hj : j<13 := Finset.mem_range.mp (Finset.mem_product.mp hq.1).2
  have hb : b≤2*i := hp.2
  have hc : 2*c≤3*j := hq.2
  change i+j=m+1 at hij
  change b+c=k+1 at hbc
  change b*j ≠ i*c at hne
  exfalso
  by_cases zi : i=0
  · have zb : b=0 := by omega
    exact hne (by simp [zi,zb])
  by_cases zj : j=0
  · have zc : c=0 := by omega
    exact hne (by simp [zj,zc])
  omega

theorem ps_degree (p : ℕ → ℕ → K) (b : ℕ) : (slice ps p b).natDegree≤8 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have he : (b,i)∉ps := by intro h; have : i<9 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2; omega
  simp [slice_coeff,he]

theorem qs_degree (q : ℕ → ℕ → K) (b : ℕ) : (slice qs q b).natDegree≤12 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have he : (b,i)∉qs := by intro h; have : i<13 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2; omega
  simp [slice_coeff,he]

theorem slice_respects (S : Finset (ℕ×ℕ)) (p q : ℕ → ℕ → K) (b : ℕ)
    (h : ∀ i : ℕ, (b, i) ∈ S → 0 < i → p b i = q b i) : slice S p b = slice S q b := by
  ext i
  by_cases he : (b,i)∈S ∧ i≠0
  · simp only [slice_coeff,if_pos he]; exact h _ he.1 (Nat.pos_of_ne_zero he.2)
  · simp only [slice_coeff,if_neg he]

theorem from_slice (S : Finset (ℕ×ℕ)) (p q : ℕ → ℕ → K) (b i : ℕ)
    (h : slice S p b = slice S q b) (he : (b, i) ∈ S) (hi : 0 < i) : p b i = q b i := by
  simpa [slice_coeff,he,hi.ne'] using congrArg (fun v : K[X] => v.coeff i) h
end W2LayerPoly
