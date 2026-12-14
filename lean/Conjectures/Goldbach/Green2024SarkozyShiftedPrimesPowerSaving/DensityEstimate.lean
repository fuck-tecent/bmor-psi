import Conjectures.Goldbach.Green2024SarkozyShiftedPrimesPowerSaving.ZeroDetection
-- Portions adapted from the Left to Solve proof by @harvitronix, revision bae1992357332e9d0a67ea089a110732d6fdc330.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
-- Ported to version 4.36.0. The repository LICENSE provides the full license.

open DirichletCharacter Filter Finset MeasureTheory Metric Topology
noncomputable section

namespace GreenPrimeModel
open Complex
open scoped ComplexConjugate
/-- Frequency coefficient after restricting the correcting divisor to size at most D.
S contains the prime factors of the reduced frequency denominator. -/
def coefficient (S : Finset ℕ) (D : ℕ) (L H : ℕ → ℂ) : ℂ :=
  ∑ t ∈ S.powerset.filter (fun t => ∏ p ∈ t, p ≤ D),
    (∏ p ∈ t, H p) * ∏ p ∈ S \ t, L p
theorem coefficient_small {S : Finset ℕ} {D : ℕ} (hp : ∀ p ∈ S, 1 ≤ p)
    (hq : ∏ p ∈ S, p ≤ D) (L H : ℕ → ℂ) :
    coefficient S D L H = ∏ p ∈ S, (H p + L p) := by
  unfold coefficient
  rw [filter_eq_self.mpr, prod_add]
  intro t ht
  apply le_trans _ hq
  first | apply prod_le_prod_of_subset_of_one_le₀ (mem_powerset.mp ht) (fun _ _ => Nat.zero_le _) | apply prod_le_prod_of_subset_of_one_le (mem_powerset.mp ht) (fun _ _ => Nat.zero_le _)
  exact fun _ h _ => hp _ h
theorem coefficient_norm (S : Finset ℕ) (D : ℕ) (L H : ℕ → ℂ) :
    ‖coefficient S D L H‖ ≤ ∏ p ∈ S, (‖H p‖ + ‖L p‖) := by
  unfold coefficient
  rw [prod_add]
  apply (norm_sum_le ..).trans
  simp only [norm_mul, norm_prod]
  apply sum_le_sum_of_subset_of_nonneg (filter_subset ..)
  intros; positivity
theorem sqrt_loss (S : Finset ℕ) (hp : ∀ p ∈ S, 1 ≤ p) :
    ∏ p ∈ S, ((8:ℝ) / p) ≤ 8^64 / Real.sqrt (∏ p ∈ S, (p:ℝ)) := by
  have hs (p : ℕ) (h : p ∈ S) : 0 < (p:ℝ) := by exact_mod_cast (hp p h)
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (prod_pos hs)), Real.sqrt_prod _ (fun _ _ => Nat.cast_nonneg _),
      ← prod_mul_distrib]
  calc
    _ ≤ ∏ p ∈ S, (if p < 64 then (8:ℝ) else 1) := by
      first | apply prod_le_prod₀ (fun _ _ => by positivity) | apply prod_le_prod (fun _ _ => by positivity)
      intro p h
      have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp p h
      have ht := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
      have h2 := Real.sqrt_nonneg (p:ℝ)
      split_ifs with small
      · rw [div_mul_eq_mul_div, div_le_iff₀ (hs p h)]
        nlinarith [sq_nonneg (Real.sqrt (p:ℝ)-1)]
      · have h64 : 64 ≤ (p:ℝ) := by exact_mod_cast le_of_not_gt small
        rw [div_mul_eq_mul_div, div_le_iff₀ (hs p h)]
        nlinarith [sq_nonneg (Real.sqrt (p:ℝ)-8)]
    _ = (8:ℝ)^(S.filter (· < 64)).card := by simp [prod_ite]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      exact (card_le_card (show S.filter (· < 64) ⊆ range 64 from fun p h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range 64)
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open scoped ComplexConjugate
variable {p : ℕ} [Fact p.Prime]
private def delta (a x : ZMod p) : ℂ := if a = x then 1 else 0
private def scale (p : ℕ) : ℝ := if (1:ZMod p) = -1 then 1/2 else 1
/-- The symmetric model has zero weight on both forbidden residues. -/
def symmetricDensity (x : ZMod p) : ℂ :=
  1 + (scale p:ℂ) * (2*delta 0 x - delta 1 x - delta (-1) x)
def localCorrection (x : ZMod p) : ℂ := ((p:ℂ)-1)/p * symmetricDensity x - 1
def fourier (f : ZMod p → ℂ) (k : ZMod p) : ℂ :=
  (∑ x, f x * ZMod.stdAddChar (k*x)) / p
private lemma hp' : 2 ≤ p := (Fact.out : p.Prime).two_le
private lemma pnz : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
theorem symmetric_forbidden : symmetricDensity (-1 : ZMod p) = 0 := by
  have hn : (0:ZMod p) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
  simp only [symmetricDensity,scale,delta,ite_true,hn,if_false,mul_zero]
  split_ifs <;> norm_num
private lemma delta_sum (a k : ZMod p) :
    ∑ x, delta a x * ZMod.stdAddChar (k*x) = ZMod.stdAddChar (k*a) := by
  simp [delta, ite_mul]
section
variable (k : ZMod p)
lemma char_sum : ∑ x, ZMod.stdAddChar (k*x) = if k = 0 then (p:ℂ) else 0 := by
  split_ifs with h
  · simp [h]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)
theorem symmetric_fourier : fourier symmetricDensity k =
    if k = 0 then 1 else ((scale p * (2 - 2*(ZMod.stdAddChar k).re) / p : ℝ) : ℂ) := by
  unfold fourier symmetricDensity
  simp_rw [add_mul, one_mul, mul_assoc, sub_mul, mul_assoc, sum_add_distrib,
    ← mul_sum, sum_sub_distrib, ← mul_sum]
  simp only [delta_sum, mul_zero, mul_one, mul_neg, AddChar.map_zero_eq_one, char_sum]
  have hconj : ZMod.stdAddChar (-k) = conj (ZMod.stdAddChar k) := by
    rw [ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, ZMod.stdAddChar_apply]
  by_cases h : k=0
  · norm_num [h, pnz (p:=p)]
  · simp only [if_neg h, zero_add, hconj]
    push_cast
    rw [show (2:ℂ) - ZMod.stdAddChar k - conj (ZMod.stdAddChar k) =
      2-2*((ZMod.stdAddChar k).re:ℂ) by
        have hh := add_conj (ZMod.stdAddChar k); push_cast at hh; linear_combination -hh]
theorem symmetric_range (hk : k ≠ 0) :
    ∃ b : ℝ, 0≤b ∧ b≤4/(p:ℝ) ∧ fourier symmetricDensity k=b := by
  have h := abs_re_le_norm (ZMod.stdAddChar k)
  rw [AddChar.norm_apply,abs_le] at h
  have hs : 0 ≤ scale p ∧ scale p ≤ 1 := by unfold scale; split_ifs <;> norm_num
  have hc : 0 ≤ 2-2*(ZMod.stdAddChar k).re := by linarith
  rw [symmetric_fourier,if_neg hk]
  refine ⟨_,div_nonneg (mul_nonneg hs.1 hc) (Nat.cast_nonneg _),?_,rfl⟩
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hc]
theorem symmetric_bound (hk : k ≠ 0) : ‖fourier symmetricDensity k‖ ≤ 4/(p:ℝ) := by
  obtain ⟨b,hb,hu,e⟩ := symmetric_range k hk
  simpa [e,Real.norm_eq_abs,abs_of_nonneg hb] using hu
end
open scoped ComplexOrder in
theorem local_nonneg (k : ZMod p) : 0 ≤ fourier symmetricDensity k := by
  by_cases hk : k=0
  · simp [symmetric_fourier,hk]
  · obtain ⟨b,hb,_,e⟩ := symmetric_range k hk
    simpa only [e,zero_le_real] using hb
theorem correction_norm (x : ZMod p) : ‖localCorrection x‖ ≤ 4 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp' (p:=p)
  have hr : ‖((p:ℂ)-1)/p‖ ≤ 1 := by
    rw [norm_div,norm_natCast,←ofReal_one,←ofReal_natCast,
      ←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith),
      div_le_one (by positivity)]
    linarith
  have hs : ‖symmetricDensity x‖ ≤ 3 := by
    unfold symmetricDensity scale delta
    split_ifs <;> norm_num [norm_def,normSq_apply]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_one]
  linarith [mul_le_mul hr hs (norm_nonneg _) zero_le_one]
end GreenPrimeModel

namespace GreenPrimeModel

def divisorWeight (d n : ℕ) : ℂ := ∏ p ∈ d.primeFactors,
  if h : p.Prime then @localCorrection p ⟨h⟩ (n : ZMod p) else 0
def correctingWeight (D n : ℕ) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter Squarefree, divisorWeight d n
theorem divisor_period {n m d : ℕ} (h : n ≡ m [MOD d]) : divisorWeight d n = divisorWeight d m := by
  unfold divisorWeight
  apply prod_congr rfl
  intro p hp
  simp only [dif_pos (Nat.prime_of_mem_primeFactors hp)]
  congr 1
  exact (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd (Nat.dvd_of_mem_primeFactors hp))
theorem divisor_norm (d n : ℕ) (hd : Squarefree d) : ‖divisorWeight d n‖ ≤ (d:ℝ)^2 := by
  unfold divisorWeight
  rw [norm_prod]
  conv_rhs => rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.cast_prod, ← prod_pow]
  first | apply prod_le_prod₀ (fun _ _ => norm_nonneg _) | apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have : Fact p.Prime := ⟨h⟩
  simp only [dif_pos h]
  apply (correction_norm _).trans
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  nlinarith
def unitMean (m : ℕ) [NeZero m] (F : ZMod m → ℂ) :=
  (∑ u : (ZMod m)ˣ, F u) / (m.totient:ℂ)
def mainCoeff (d q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  if hd : d = 0 then 0 else
    letI : NeZero (d.lcm q) := ⟨Nat.lcm_ne_zero hd (NeZero.ne _)⟩
    unitMean (d.lcm q) fun u =>
      divisorWeight d (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (u-1)).val *
      ZMod.stdAddChar (a * ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (u-1))
def totalCoeff (D q : ℕ) [NeZero q] (a : ZMod q) : ℂ :=
  ∑ d ∈ (Icc 1 D).filter Squarefree, mainCoeff d q a
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
variable {p : ℕ} [Fact p.Prime]
private theorem shift_mean (f : ZMod p → ℂ) :
    unitMean p (fun u => f (u-1)) = ((∑ x, f x) - f (-1)) / (p-1) := by
  have hp : p.Prime := Fact.out
  rw [unitMean,GreenUnitAverage.sum_units_ring (fun u : ZMod p => f (u-1)),
    ← Equiv.sum_comp (Equiv.addRight (1:ZMod p)),Nat.totient_prime hp,Nat.cast_sub hp.one_le,Nat.cast_one]
  congr 1
  rw [←sum_erase_add univ f (mem_univ (-1)),add_sub_cancel_right]
  rw [←sum_filter]
  refine sum_congr ?_ (fun x hx => by simp)
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_erase, and_true,isUnit_iff_ne_zero]
  change x+1 ≠ 0 ↔ x ≠ -1
  simp [eq_neg_iff_add_eq_zero]
section
variable (k : ZMod p)
def primeTerm (c : Bool) := unitMean p fun u =>
  (if c then localCorrection (u-1) else 1) * ZMod.stdAddChar (k*(u-1))
theorem base_term : primeTerm k false =
    if k=0 then 1 else -ZMod.stdAddChar (-k)/(p-1) := by
  have h1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_one)
  simp only [primeTerm,Bool.false_eq_true,if_false,one_mul]
  rw [shift_mean (fun x => ZMod.stdAddChar (k*x)),char_sum]
  by_cases h : k=0 <;> simp [h,h1]
theorem both_terms : primeTerm k true + primeTerm k false = fourier symmetricDensity k := by
  have hp : p.Prime := Fact.out
  have hz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h1 : (p:ℂ)-1≠0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have add (f g : ZMod p → ℂ) : unitMean p f + unitMean p g = unitMean p (fun u => f u + g u) := by
    simp [unitMean,add_div,sum_add_distrib]
  simp only [primeTerm,if_true,Bool.false_eq_true,if_false,one_mul,add]
  have h (x : ZMod p) : localCorrection x * ZMod.stdAddChar (k*x) + ZMod.stdAddChar (k*x) =
      ((p:ℂ)-1)/p * (symmetricDensity x * ZMod.stdAddChar (k*x)) := by unfold localCorrection; ring
  simp_rw [h]
  rw [shift_mean (fun x => _ * (symmetricDensity x * ZMod.stdAddChar (k*x))),←mul_sum,symmetric_forbidden]
  unfold fourier
  field
theorem term_size (hk : k ≠ 0) : ‖primeTerm k true‖ + ‖primeTerm k false‖ ≤ 8/(p:ℝ) := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h0 : 0 < (p:ℝ) := by linarith
  have hb : ‖primeTerm k false‖ ≤ 2/(p:ℝ) := by
    rw [base_term,if_neg hk,norm_div,norm_neg,AddChar.norm_apply,←ofReal_one,
      ←ofReal_natCast,←ofReal_sub,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    exact (div_le_div_iff₀ (by linarith) h0).mpr (by linarith)
  have hsum := both_terms k
  have hp := norm_sub_le (fourier symmetricDensity k) (primeTerm k false)
  rw [←hsum,add_sub_cancel_right] at hp
  rw [hsum] at hp
  calc _ ≤ 4/(p:ℝ) + 2/p + 2/p := by linarith only [hp,symmetric_bound k hk,hb]
       _ = _ := by ring
end
end GreenPrimeModel

namespace GreenPrimeModel
open Complex
open UniqueFactorizationMonoid (radical)
open scoped BigOperators ComplexOrder
def primeCoordinates {q : ℕ} (hq : Squarefree q) : ZMod q ≃+* ((p : q.primeFactors) → ZMod p.1) :=
    (ZMod.ringEquivCongr (show q = ∏ p : q.primeFactors, p.1 by
      exact (Nat.prod_primeFactors_of_squarefree hq).symm.trans (prod_coe_sort _ id).symm)).trans
    (ZMod.prodEquivPi _ (by
      intro i j hij
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors i.2)
        (Nat.prime_of_mem_primeFactors j.2)).mpr (fun h => hij (Subtype.ext h))))
theorem coordinate_val {q : ℕ} [NeZero q] (hq : Squarefree q) (x : ZMod q) (i : q.primeFactors) :
    primeCoordinates hq x i = (x.val:ZMod i.val) := by
  calc _ = primeCoordinates hq (x.val:ZMod q) i := by rw [ZMod.natCast_zmod_val]
       _ = _ := by rw [map_natCast]; rfl
private def phaseAt (p : ℕ) (k x : ZMod p) : ℂ :=
  if h : p.Prime then @ZMod.stdAddChar p ⟨h.ne_zero⟩ (k*x) else 1
private theorem factors_for_unit {q : ℕ} [NeZero q] (hq : Squarefree q) (a : (ZMod q)ˣ) :
    ∃ k : (p : ℕ) → ZMod p, (∀ p ∈ q.primeFactors, k p ≠ 0) ∧
      (∀ p ∉ q.primeFactors, k p = 0) ∧
      ∀ n : ℕ, ZMod.stdAddChar (a.val*(n:ZMod q)) = ∏ p ∈ q.primeFactors, phaseAt p (k p) n := by
  classical
  let (p : q.primeFactors) : NeZero p.1 := ⟨(Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let E := primeCoordinates hq
  let χ := (ZMod.stdAddChar.mulShift a.val).compAddMonoidHom E.symm.toAddMonoidHom
  let χp (p : q.primeFactors) : AddChar (ZMod p.1) ℂ :=
    χ.compAddMonoidHom (AddMonoidHom.single (fun i : q.primeFactors => ZMod i.1) p)
  let k (p : q.primeFactors) := (AddChar.zmodAddEquiv (n:=p.1)).symm (χp p)
  have hloc (p : q.primeFactors) (x : ZMod p.1) :
      ZMod.stdAddChar (k p*x) = χ (Pi.single p x) := by
    exact DFunLike.congr_fun ((AddChar.zmodAddEquiv (n:=p.1)).apply_symm_apply (χp p)) x
  let K (p : ℕ) : ZMod p := if h : p∈q.primeFactors then k ⟨p,h⟩ else 0
  refine ⟨K,?_,fun p h => by simp only [K,dif_neg h],?_⟩
  · intro j hj
    let p : q.primeFactors := ⟨j,hj⟩
    simp only [K,dif_pos hj]
    intro h
    change k p=0 at h
    let : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors hj⟩
    have inj : Function.Injective χ :=
      ZMod.injective_stdAddChar.comp (a.isUnit.mul_right_injective.comp E.symm.injective)
    have hz : Pi.single p (1:ZMod p.1) = 0 := inj (by simpa [h] using (hloc p 1).symm)
    simpa using congrFun hz p
  · intro n
    let v (p : q.primeFactors) : (i:q.primeFactors) → ZMod i.1 := Pi.single p (n: ZMod p.1)
    have hh : χ (∑ i, v i) = ∏ i, χ (v i) := by
      change χ.toMonoidHom (Multiplicative.ofAdd (∑ i, v i)) = _
      rw [ofAdd_sum,map_prod]
      rfl
    dsimp only [v] at hh
    rw [univ_sum_single] at hh
    simp_rw [← hloc] at hh
    rw [←prod_coe_sort q.primeFactors]
    simp only [K,phaseAt,dif_pos (Subtype.property _),dif_pos (Nat.prime_of_mem_primeFactors (Subtype.property _))]
    convert hh using 1
    change ZMod.stdAddChar (a.val*(n:ZMod q)) = ZMod.stdAddChar (a.val * E.symm (fun p => (n:ZMod p.1)))
    have hn : (fun p : q.primeFactors => (n:ZMod p.1)) = (n : (p:q.primeFactors) → ZMod p.1) := rfl
    rw [hn,map_natCast]
private def correctionAt (p : ℕ) (x : ZMod p) : ℂ :=
  if h : p.Prime then @localCorrection p ⟨h⟩ x else 0
theorem unit_tensor (m : ℕ) [NeZero m] (hm : Squarefree m) (f : (p : ℕ) → ZMod p → ℂ) :
    unitMean m (fun u => ∏ p ∈ m.primeFactors, f p (u-1).val) =
      ∏ i : m.primeFactors, @unitMean i.1 ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
        (fun u => f i.1 (u-1)) := by
  classical
  letI (i : m.primeFactors) : NeZero i.1 := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
  let E := primeCoordinates hm
  let e := (Units.mapEquiv E.toMulEquiv).trans MulEquiv.piUnits
  have co (u : (ZMod m)ˣ) (i : m.primeFactors) :
      (↑(e u i) : ZMod i.1)-1 = ((((u:ZMod m)-1).val:ℕ):ZMod i.1) := by
    change E (u:ZMod m) i - 1 = _
    calc _ = E ((u:ZMod m)-1) i := by rw [map_sub,map_one]; rfl
         _ = _ := coordinate_val hm _ i
  have card := Fintype.card_congr e.toEquiv
  simp only [ZMod.card_units_eq_totient,Fintype.card_pi] at card
  simp only [unitMean,prod_div_distrib,← Nat.cast_prod,← card]
  congr 1
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e.toEquiv
  intro u
  rw [←prod_coe_sort m.primeFactors (fun p => f p (((u:ZMod m)-1).val:ZMod p))]
  exact prod_congr rfl fun i _ => congrArg (f i.val) (co u i).symm
private lemma primeFactors_union {d q : ℕ} (hd : d ≠ 0) (hq : q ≠ 0) :
    (d.lcm q).primeFactors = d.primeFactors ∪ q.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors_of_ne_zero (Nat.lcm_ne_zero hd hq),
    Nat.mem_primeFactors_of_ne_zero hd, Nat.mem_primeFactors_of_ne_zero hq, mem_union]
  by_cases hp : p.Prime <;> simp [hp]
  exact hp.dvd_lcm
theorem lcm_squarefree {d q : ℕ} (hd : Squarefree d) (hq : Squarefree q) :
    Squarefree (d.lcm q) := by
  apply Nat.squarefree_of_factorization_le_one (Nat.lcm_ne_zero hd.ne_zero hq.ne_zero)
  intro p
  rw [Nat.factorization_lcm hd.ne_zero hq.ne_zero]
  exact sup_le (hd.natFactorization_le_one p) (hq.natFactorization_le_one p)
/-- Plain and corrected factors at a prime coordinate. -/
def primeFactorFourier (p : ℕ) (k : ZMod p) (c : Bool) : ℂ :=
  if hp : p.Prime then @primeTerm p ⟨hp⟩ k c else 0
theorem extended_prod {R : Type*} [CommMonoid R] {S T : Finset ℕ} (h : S ⊆ T) (f : ℕ → R) :
    (∏ i ∈ T, if i ∈ S then f i else 1) = ∏ i ∈ S, f i := by
  rw [← prod_filter]
  congr 1
  ext; simp only [mem_filter]; exact ⟨And.right,fun hi => ⟨h hi,hi⟩⟩
private theorem factor_zero (p : ℕ) (hp : p.Prime) : primeFactorFourier p 0 true = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h := both_terms (p:=p) 0
  simpa [primeFactorFourier,hp,base_term,symmetric_fourier] using h
/-- All correcting divisors combine to the truncated product at a squarefree denominator. -/
theorem totalCoeff_eq_coefficient {q : ℕ} [NeZero q] (hq : Squarefree q) (a : (ZMod q)ˣ) :
    ∃ k : (p : ℕ) → ZMod p, (∀ p ∈ q.primeFactors, k p ≠ 0) ∧ ∀ D,
      totalCoeff D q a.val = coefficient q.primeFactors D
        (fun p => primeFactorFourier p (k p) false) (fun p => primeFactorFourier p (k p) true) := by
  classical
  obtain ⟨k,hk,h0,hphase⟩ := factors_for_unit hq a
  have factors (d : ℕ) (hd : Squarefree d) :
      mainCoeff d q a.val =
        ∏ p ∈ (d.lcm q).primeFactors, primeFactorFourier p (k p) (decide (p ∈ d.primeFactors)) := by
    let m := d.lcm q
    have hm := lcm_squarefree hd hq
    have h1 := Nat.primeFactors_mono (Nat.dvd_lcm_left d q) hm.ne_zero
    have h2 := Nat.primeFactors_mono (Nat.dvd_lcm_right d q) hm.ne_zero
    letI : NeZero m := ⟨hm.ne_zero⟩
    let f (p : ℕ) (x : ZMod p) := (if p ∈ d.primeFactors then correctionAt p x else 1) * phaseAt p (k p) x
    have cast {v : ℕ} (h : v∣m) (z : ZMod m) : ZMod.castHom h (ZMod v) z = (z.val:ZMod v) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z, map_natCast]
    have he (z : ZMod m) :
        divisorWeight d (ZMod.castHom (Nat.dvd_lcm_left d q) (ZMod d) (z-1)).val *
          ZMod.stdAddChar (a.val*ZMod.castHom (Nat.dvd_lcm_right d q) (ZMod q) (z-1)) =
        ∏ p∈m.primeFactors, f p (z-1).val := by
      rw [cast,cast,hphase]
      have per := divisor_period (d:=d) (Nat.mod_modEq (z-1).val d)
      rw [ZMod.val_natCast,per]
      change (∏ p∈d.primeFactors, correctionAt p (z-1).val) * _ = _
      rw [←extended_prod h1,←extended_prod h2,←prod_mul_distrib]
      apply prod_congr rfl; intro p hp
      by_cases h : p∈q.primeFactors
      · simp only [f,if_pos h]
      · simp [h,h0 p h,f,phaseAt,Nat.prime_of_mem_primeFactors hp]
    rw [mainCoeff,dif_neg hd.ne_zero,congrArg (unitMean m) (funext he),unit_tensor m hm]
    rw [← prod_coe_sort m.primeFactors]
    apply prod_congr rfl
    intro i _
    letI : Fact i.val.Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩
    have hp : i.val.Prime := Fact.out
    by_cases h : i.val ∣ d <;>
      simp [f,primeFactorFourier,primeTerm,correctionAt,phaseAt,h,hp,hd.ne_zero,Nat.mem_primeFactors]
  have selected (d : ℕ) (hd : Squarefree d) :
      mainCoeff d q a.val = if d.primeFactors ⊆ q.primeFactors then
        (∏ p ∈ d.primeFactors, primeFactorFourier p (k p) true) *
        ∏ p ∈ q.primeFactors \ d.primeFactors, primeFactorFourier p (k p) false else 0 := by
    rw [factors d hd, primeFactors_union hd.ne_zero hq.ne_zero]
    split_ifs with h
    · rw [union_eq_right.mpr h, ← prod_sdiff h]
      rw [prod_congr rfl (fun p (hp : p ∈ d.primeFactors) => by
          rw [decide_eq_true hp]),
        prod_congr rfl (fun p (hp : p ∈ q.primeFactors \ d.primeFactors) => by
          rw [decide_eq_false (mem_sdiff.mp hp).2])]
      exact mul_comm ..
    · obtain ⟨p,hdp,hqp⟩ := not_subset.mp h
      apply prod_eq_zero (mem_union_left _ hdp)
      rw [h0 p hqp, decide_eq_true hdp]
      exact factor_zero _ (Nat.prime_of_mem_primeFactors hdp)
  refine ⟨k,hk,?_⟩
  intro D
  unfold totalCoeff coefficient
  rw [sum_congr rfl fun d hd => selected d (mem_filter.mp hd).2, ← sum_filter]
  have supports : (((Icc 1 D).filter Squarefree).filter fun d => d.primeFactors ⊆ q.primeFactors) =
      (q.divisors.filter Squarefree).filter (· ≤ D) := by
    ext d
    by_cases hs : Squarefree d
    · have he : d.primeFactors ⊆ q.primeFactors ↔ d∣q := by
        rw [← Nat.prod_primeFactors_dvd_iff hq.ne_zero,Nat.prod_primeFactors_of_squarefree hs]
      simp [hs,he,Nat.mem_divisors,hq.ne_zero,show 1≤d from Nat.one_le_iff_ne_zero.mpr hs.ne_zero,and_comm]
    · simp [hs]
  rw [supports,sum_filter,Nat.sum_divisors_filter_squarefree hq.ne_zero,Nat.factors_eq,sum_filter]
  apply sum_congr rfl
  intro t ht
  have hp := Nat.primeFactors_prod (fun p (h : p ∈ t) => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h))
  simp only [prod_val,id_eq,hp]
private theorem unitMean_zero {m : ℕ} [NeZero m] (f : ZMod m → ℂ) (r : ZMod m)
    (hr : IsNilpotent r) {c : ℂ} (hc : c ≠ 1) (h : ∀ x, f (x+r) = f x*c) : unitMean m f = 0 := by
  let F (x : ZMod m) := if IsUnit x then f x else 0
  have shift (x) : F (x+r) = F x*c := by
    have iff : IsUnit (x+r) ↔ IsUnit x :=
      ⟨fun h => by simpa using hr.neg.isUnit_add_left_of_commute h (Commute.all ..),
        fun h => hr.isUnit_add_left_of_commute h (Commute.all ..)⟩
    simp only [F,iff,h,ite_mul,zero_mul]
  have hsum := Equiv.sum_comp (Equiv.addRight r) F
  change ∑ x, F (x+r) = ∑ x, F x at hsum
  simp_rw [shift,←sum_mul] at hsum
  rw [unitMean,GreenUnitAverage.sum_units_ring]
  change (∑ x, F x) / _ = 0
  simp [eq_zero_of_mul_eq_self_right hc hsum]
theorem mainCoeff_nonsquarefree {q d : ℕ} [NeZero q] (hd : Squarefree d) (hq : ¬ Squarefree q)
    (a : (ZMod q)ˣ) : mainCoeff d q a.val = 0 := by
  classical
  let m := d.lcm q
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero (NeZero.ne _)⟩
  let R := radical m
  have hdR : d ∣ R := (UniqueFactorizationMonoid.dvd_radical_iff hd.isRadical (NeZero.ne m)).mpr (Nat.dvd_lcm_left ..)
  have hn : IsNilpotent (R : ZMod m) := ⟨m,by
    rw [←Nat.cast_pow,ZMod.natCast_eq_zero_iff]; exact Nat.dvd_radical_pow_self (NeZero.ne m)⟩
  rw [mainCoeff,dif_neg hd.ne_zero]
  apply unitMean_zero _ (R:ZMod m) hn (c:=ZMod.stdAddChar (a.val*(R:ZMod q)))
  · intro h
    have hz := ZMod.injective_stdAddChar (h.trans ZMod.stdAddChar.map_zero_eq_one.symm)
    have h0 : (R:ZMod q) = 0 := a.isUnit.mul_right_inj.mp (by simpa using hz)
    exact hq (UniqueFactorizationMonoid.squarefree_radical.squarefree_of_dvd ((ZMod.natCast_eq_zero_iff ..).mp h0))
  · intro x
    have h0 := (ZMod.natCast_eq_zero_iff ..).2 hdR
    simp only [show x+R-1 = x-1+R by ring,map_add,map_natCast,h0,add_zero,mul_add,AddChar.map_add_eq_mul]
    ring
theorem totalCoeff_nonsquarefree {q : ℕ} [NeZero q] (hq : ¬Squarefree q)
    (a : (ZMod q)ˣ) (D : ℕ) : totalCoeff D q a.val = 0 := by
  unfold totalCoeff
  apply sum_eq_zero
  intro d hd
  exact mainCoeff_nonsquarefree (mem_filter.mp hd).2 hq a
/-- For denominator at most D the complete arithmetic main coefficient is nonnegative and real. -/
theorem totalCoeff_small {q D : ℕ} [NeZero q] (a : (ZMod q)ˣ) (h : q ≤ D) :
    ∃ b : ℝ, 0 ≤ b ∧ totalCoeff D q a.val = b := by
  by_cases hq : Squarefree q
  · obtain ⟨k,_,H⟩ := totalCoeff_eq_coefficient hq a
    have pos : 0 ≤ totalCoeff D q a.val := by
      rw [H,coefficient_small (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
        ((Nat.prod_primeFactors_of_squarefree hq).trans_le h)]
      apply prod_nonneg
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hp'⟩
      simpa [primeFactorFourier,hp',both_terms] using local_nonneg (k p)
    exact ⟨_,(Complex.nonneg_iff.mp pos).1,eq_re_of_ofReal_le (r:=0) (by simpa using pos)⟩
  · exact ⟨0,le_rfl,by simp [totalCoeff_nonsquarefree hq a]⟩
theorem totalCoeff_one {D : ℕ} (hD : 1 ≤ D) (a : (ZMod 1)ˣ) : totalCoeff D 1 a.val = 1 := by
  obtain ⟨k,hk,H⟩ := totalCoeff_eq_coefficient (q:=1) squarefree_one a
  rw [H, coefficient_small] <;> simp_all
section
variable {q : ℕ} [NeZero q] (a : (ZMod q)ˣ) (D : ℕ)
/-- At larger conductors the entire complex coefficient has power-saving size. -/
theorem totalCoeff_decay :
    ‖totalCoeff D q a.val‖ ≤ 8^64 / Real.sqrt q := by
  by_cases hq : Squarefree q
  · obtain ⟨k,hk,H⟩ := totalCoeff_eq_coefficient hq a
    rw [H]
    apply (coefficient_norm ..).trans
    have hb (p : ℕ) (hp : p ∈ q.primeFactors) : ‖primeFactorFourier p (k p) true‖ +
        ‖primeFactorFourier p (k p) false‖ ≤ 8/(p:ℝ) := by
      have hp' := Nat.prime_of_mem_primeFactors hp
      let : Fact p.Prime := ⟨hp'⟩
      simpa only [primeFactorFourier,dif_pos hp', Bool.false_eq_true,if_false,if_true] using term_size (k p) (hk p hp)
    trans ∏ p ∈ q.primeFactors, ((8:ℝ)/p)
    · gcongr with p hp
      exact hb p hp
    have e : (∏ p ∈ q.primeFactors, (p:ℝ)) = q := by
      exact (Nat.cast_prod (R:=ℝ) (fun p : ℕ => p) q.primeFactors).symm.trans
        (congrArg (fun n : ℕ => (n:ℝ)) (Nat.prod_primeFactors_of_squarefree hq))
    rw [← e]; exact sqrt_loss q.primeFactors (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le)
  · rw [totalCoeff_nonsquarefree hq a, norm_zero]; positivity
theorem totalCoeff_norm :
    ‖totalCoeff D q a.val‖ ≤ 8^64 := by
  apply (totalCoeff_decay a D).trans
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsq : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq
  exact div_le_self (by positivity) hsq
end
theorem totalCoeff_large {q D : ℕ} [NeZero q] (a : (ZMod q)ˣ) (hD : 0 < D) (h : D < q) :
    ‖totalCoeff D q a.val‖ ≤ 8^64 / Real.sqrt D :=
  (totalCoeff_decay a D).trans (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (by exact_mod_cast hD)) (Real.sqrt_le_sqrt (by exact_mod_cast h.le)))
end GreenPrimeModel

namespace GreenAmplifier
open Real Nat
def conductors (D : ℕ) := (Icc 1 D).filter Squarefree
def mass (D : ℕ) := ∑ d ∈ conductors D, (d:ℝ)⁻¹
theorem mass_lower (x : ℝ) (hx : 0 ≤ x) :
    log x ≤ (π^2/6)*mass ⌊x⌋₊ := by
  let D := ⌊x⌋₊
  have hh := log_le_harmonic_floor x hx
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  apply hh.trans
  choose r s h using Nat.sq_mul_squarefree
  let f (n : ℕ) := (r n,s n)
  have inj : Function.Injective f := by
    intro i j he
    exact (h i).1.symm.trans ((congrArg (fun z : ℕ×ℕ => z.2^2*z.1) he).trans (h j).1)
  have subset : (Icc 1 D).image f ⊆ conductors D ×ˢ Icc 1 D := by
    rintro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    obtain ⟨eq,hs⟩ := h n
    obtain ⟨hn0,hN⟩ := mem_Icc.mp hn
    have hpos : 0 < s n := by by_contra! hn; simp [show s n=0 by omega] at eq; omega
    have hr := le_of_dvd hn0 (show r n ∣ n from ⟨s n^2, by simpa [mul_comm] using eq.symm⟩)
    have hle := le_of_dvd hn0 (show s n ∣ n by exact ⟨s n*r n, by simpa [sq,mul_assoc] using eq.symm⟩)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hs.ne_zero.bot_lt,hr.trans hN⟩,hs⟩,
      mem_Icc.mpr ⟨hpos,hle.trans hN⟩⟩
  let F (z : ℕ × ℕ) := (z.1:ℝ)⁻¹*(1/(z.2:ℝ)^2)
  have add := sum_le_sum_of_subset_of_nonneg (f:=F) subset (by intro _ _ _; dsimp [F]; positivity)
  rw [sum_image inj.injOn, sum_product] at add
  calc _ = ∑ n ∈ Icc 1 D, F (f n) := by
          apply sum_congr rfl; intro n _
          dsimp [F,f]
          have hn := congrArg (fun j : ℕ => (j:ℝ)) (h n).1
          push_cast at hn
          rw [←hn,mul_inv_rev,one_div]
       _ ≤ _ := add
       _ = mass D * (∑ k ∈ Icc 1 D, 1/(k:ℝ)^2) := by
          simp only [F,mass,←mul_sum,←sum_mul]
       _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (sum_le_hasSum _ (by intros; positivity) hasSum_zeta_two)
            (sum_nonneg fun _ _ => by positivity)
end GreenAmplifier

namespace GreenRamanujan
open GreenPrimeModel
open scoped Classical
def kernel (p : ℕ) (x : ZMod p) : ℝ := (p:ℝ)⁻¹ - if x=0 then 1 else 0
def row (d n : ℕ) : ℝ := ∏ p ∈ d.primeFactors, kernel p n
theorem kernel_norm {p : ℕ} (hp : p.Prime) (x : ZMod p) : |kernel p x| ≤ 1 := by
  have h0 := inv_pos.mpr (Nat.cast_pos (α:=ℝ).mpr hp.pos)
  have h1 := inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hp.one_le : 1≤(p:ℝ))
  simp only [kernel,abs_le]; split_ifs <;> constructor <;> linarith
theorem row_norm (d n : ℕ) : |row d n| ≤ 1 := by
  rw [row,abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun p hp => kernel_norm (Nat.prime_of_mem_primeFactors hp) _
theorem row_rough {D d n : ℕ} (hd : d ∈ GreenAmplifier.conductors D)
    (rough : ∀ r ∈ Icc 1 D, r∣n → r=1) : row d n = (d:ℝ)⁻¹ := by
  obtain ⟨hD,hs⟩ := mem_filter.mp hd
  unfold row
  calc _ = ∏ p∈d.primeFactors, (p:ℝ)⁻¹ := by
          apply prod_congr rfl; intro p hp
          have h := Nat.mem_primeFactors.mp hp
          have hn : ¬p∣n := fun he => h.1.ne_one (rough p
            (mem_Icc.mpr ⟨h.1.one_le,(Nat.le_of_dvd (mem_Icc.mp hD).1 h.2.1).trans (mem_Icc.mp hD).2⟩) he)
          simp [kernel,ZMod.natCast_eq_zero_iff,hn]
       _ = _ := by rw [prod_inv_distrib,←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
theorem prime_tensor {m : ℕ} [NeZero m] (hm : Squarefree m) (f : (p : ℕ) → ZMod p → ℝ) :
    (∑ x : ZMod m, ∏ p ∈ m.primeFactors, f p x.val) =
      ∏ i : m.primeFactors, (letI : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩;
        ∑ x : ZMod i.val, f i.val x) := by
  letI (i : m.primeFactors) : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
  let E := primeCoordinates hm
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv E.toEquiv
  intro x
  rw [←prod_coe_sort m.primeFactors (fun p => f p x.val)]
  exact prod_congr rfl fun i _ => congrArg (f i.val) (coordinate_val hm x i).symm
private theorem kernel_mean {p : ℕ} [NeZero p] : ∑ x : ZMod p, kernel p x = 0 := by
  simp [kernel,sum_sub_distrib,(Nat.cast_ne_zero.mpr (NeZero.ne p) : (p:ℝ)≠0)]
private theorem kernel_square {p : ℕ} [NeZero p] :
    ∑ x : ZMod p, (kernel p x)^2 = 1 - (p:ℝ)⁻¹ := by
  have h (x : ZMod p) : (kernel p x)^2 = (p:ℝ)⁻¹ ^2 + if x=0 then 1-2*(p:ℝ)⁻¹ else 0 := by
    unfold kernel; split_ifs <;> ring
  simp only [h,sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,if_true]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne p)]; ring
theorem row_period {d m n : ℕ} (hd : d∣m) : row d (n:ZMod m).val = row d n := by
  apply prod_congr rfl; intro p hp
  apply congrArg (kernel p)
  rw [ZMod.val_natCast]
  exact (ZMod.natCast_eq_natCast_iff ..).mpr ((Nat.mod_modEq n m).of_dvd ((Nat.dvd_of_mem_primeFactors hp).trans hd))
theorem total {d r : ℕ} (hd : Squarefree d) (hr : Squarefree r) :
    letI : NeZero (d.lcm r) := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
    (∑ x : ZMod (d.lcm r), row d x.val * row r x.val) ≤ if d=r then 1 else 0 := by
  let m := d.lcm r
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
  have hm : Squarefree m := lcm_squarefree hd hr
  have hd' := Nat.primeFactors_mono (Nat.dvd_lcm_left d r) hm.ne_zero
  have hr' := Nat.primeFactors_mono (Nat.dvd_lcm_right d r) hm.ne_zero
  let f (p : ℕ) (x : ZMod p) := (if p∈d.primeFactors then kernel p x else 1) *
    (if p∈r.primeFactors then kernel p x else 1)
  have e (n : ℕ) : row d n * row r n = ∏ p∈m.primeFactors, f p n := by
    simp only [f,prod_mul_distrib,row]
    rw [extended_prod (T:=m.primeFactors) hd' (fun p => kernel p n),extended_prod (T:=m.primeFactors) hr' (fun p => kernel p n)]
  simp_rw [e]
  rw [prime_tensor hm f]
  by_cases h : d=r
  · subst r; rw [if_pos rfl]
    have hs (i : m.primeFactors) : i.val ∈ d.primeFactors := by simpa [m] using i.2
    letI (i : m.primeFactors) : NeZero i.val := ⟨(Nat.prime_of_mem_primeFactors i.2).ne_zero⟩
    simp_rw [f,if_pos (hs _),←sq,kernel_square]
    apply prod_le_one₀
    · intro i _; exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.prime_of_mem_primeFactors i.2).one_le))
    · intros; simp
  · have hdif : ¬ ∀ p, p∈d.primeFactors ↔ p∈r.primeFactors := fun e => h <|
      (Nat.prod_primeFactors_of_squarefree hd).symm.trans ((congrArg (fun t : Finset ℕ => ∏ p∈t,p)
        (ext e)).trans (Nat.prod_primeFactors_of_squarefree hr))
    obtain ⟨p,hp⟩ := not_forall.mp hdif
    have hm' : p∈m.primeFactors := by
      by_cases hp' : p∈d.primeFactors
      · exact hd' hp'
      · exact hr' (by tauto)
    let i : m.primeFactors := ⟨p,hm'⟩
    rw [if_neg h, prod_eq_zero (mem_univ i)]
    letI : NeZero p := ⟨(Nat.prime_of_mem_primeFactors hm').ne_zero⟩
    change (∑ x : ZMod p, f p x)=0
    by_cases h1 : p∈d.primeFactors <;> by_cases h2 : p∈r.primeFactors <;> simp_all [f,kernel_mean]
end GreenRamanujan

namespace GreenAmplifier
open Nat
section
variable {P : ℕ} [NeZero P]
theorem periodic_blocks {R : Type*} [AddCommMonoid R]
    (F : ZMod P → R) (M U : ℕ) :
    ∑ n ∈ Ioc M U, F n = ((U-M)/P) • (∑ x, F x) +
      ∑ j ∈ range ((U-M) % P), F ((M+1+P*((U-M)/P)+j:ℕ):ZMod P) := by
  have cycle (a : ℕ) : ∑ n ∈ range P, F ((a+n:ℕ):ZMod P) = ∑ x,F x := by
    simp only [cast_add]
    have e (f : ZMod P → R) : ∑ j∈range P, f j = ∑ j, f j := by
      cases P with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ P =>
        calc _ = ∑ j : ZMod (P+1), f (j.val:ZMod (P+1)) := (Fin.sum_univ_eq_sum_range ..).symm
             _ = _ := by simp
    rw [e (fun j => F (a+j))]
    exact Equiv.sum_comp (Equiv.addLeft (a:ZMod P)) F
  have blocks (a b : ℕ) : ∑ n ∈ range (P*b), F ((a+n:ℕ):ZMod P) = b • ∑ x, F x := by
    induction b with
    | zero => simp
    | succ b hb =>
      rw [mul_succ,sum_range_add,hb,succ_nsmul]
      simpa only [add_assoc] using congrArg (fun t => b • (∑ x,F x) + t) (cycle (a+P*b))
  rw [show Ioc M U=Ico (M+1) (U+1) by ext; simp,sum_Ico_eq_sum_range,Nat.add_sub_add_right]
  conv_lhs => rw [←div_add_mod (U-M) P,sum_range_add,blocks]
  simp only [add_assoc]
theorem periodic_Ioc (F : ZMod P → ℂ) (hn : ∀ a, ‖F a‖ ≤ 1)
    (hc : ∑ a, F a = 0) (M U : ℕ) : ‖∑ n ∈ Ioc M U, F n‖ ≤ P := by
  rw [periodic_blocks,hc,nsmul_zero,zero_add]
  exact (norm_sum_le ..).trans ((sum_le_sum fun j _ => hn _).trans <| by
    simpa using (cast_le (α:=ℝ)).mpr (mod_lt (U-M) (NeZero.pos P)).le)
theorem periodic_major (F : ZMod P → ℝ) (hn : ∀ a, F a ≤ 1)
    {C : ℝ} (hC : 0≤C) (hc : ∑ a, F a ≤ C) {M U : ℕ} (hm : M≤U) :
    ∑ n ∈ Ioc M U, F n ≤ ((U:ℝ)-M)/P*C+P := by
  rw [periodic_blocks,nsmul_eq_mul]
  refine (show ∀ {a b c d : ℝ}, a ≤ b → c ≤ d → a+c ≤ b+d from
    fun h₁ h₂ => by linarith only [h₁,h₂]) ?_ ?_
  · rw [←cast_sub hm]
    exact (mul_le_mul_of_nonneg_left hc (cast_nonneg _)).trans (mul_le_mul_of_nonneg_right cast_div_le hC)
  · exact (sum_le_sum fun j _ => hn _).trans <| by
      simpa using (cast_le (α:=ℝ)).mpr (mod_lt (U-M) (NeZero.pos P)).le
end
end GreenAmplifier

namespace GreenAmplifier
open Nat
open scoped Classical
def Family (Q : ℕ) := (q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}
noncomputable instance (Q : ℕ) : Fintype (Family Q) :=
  letI (q : Icc 1 Q) : NeZero (q:ℕ) := ⟨(show 0<(q:ℕ) from (mem_Icc.mp q.property).1).ne'⟩
  inferInstanceAs (Fintype ((q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}))
instance (Q : ℕ) : DecidableEq (Family Q) := Classical.decEq _
section
variable {Q : ℕ} (u : Family Q) (n : ℕ)
def Family.val : ℂ := u.2.val (n:ZMod u.1.val)
theorem Family.bound : ‖u.val n‖ ≤ 1 := by
  letI : NeZero u.1.val := ⟨(show 0<u.1.val from (mem_Icc.mp u.1.property).1).ne'⟩
  exact u.2.val.norm_le_one _
end
theorem family_card (Q : ℕ) : Fintype.card (Family Q) ≤ Q^2 := by
  letI (q : Icc 1 Q) : NeZero (q:ℕ) := ⟨(show 0<(q:ℕ) from (mem_Icc.mp q.property).1).ne'⟩
  change Fintype.card ((q : Icc 1 Q) × {χ : DirichletCharacter ℂ q.val // χ.IsPrimitive}) ≤ _
  rw [Fintype.card_sigma]
  calc _ ≤ ∑ _q : Icc 1 Q, Q := by
          apply sum_le_sum; intro q _
          exact (Fintype.card_subtype_le _).trans (by
            rw [←card_eq_fintype_card,card_eq_totient_of_hasEnoughRootsOfUnity ℂ]
            exact (totient_le _).trans (mem_Icc.mp q.property).2)
       _ = _ := by simp [sq]
theorem separating_unit {Q m : ℕ} [NeZero m] (u v : Family Q) (hne : u≠v)
    (hu : u.1.val∣m) (hv : v.1.val∣m) :
    ∃ z : (ZMod m)ˣ, u.2.val (ZMod.castHom hu _ z) * star (v.2.val (ZMod.castHom hv _ z)) ≠ 1 := by
  obtain ⟨⟨q,hq⟩,χ,hχ⟩ := u
  obtain ⟨⟨r,hr⟩,ψ,hψ⟩ := v
  letI : NeZero q := ⟨(show 0<q from (mem_Icc.mp hq).1).ne'⟩
  letI : NeZero r := ⟨(show 0<r from (mem_Icc.mp hr).1).ne'⟩
  let Z := changeLevel hu χ*(changeLevel hv ψ)⁻¹
  have hn : Z≠1 := by
    intro e
    have he := mul_inv_eq_one.mp e
    have hc := congrArg conductor he
    simp only [conductor_changeLevel] at hc
    change χ.conductor=q at hχ
    change ψ.conductor=r at hψ
    rw [hχ,hψ] at hc
    subst r
    have hh := changeLevel_injective hu he
    subst ψ; exact hne rfl
  obtain ⟨z,hz⟩ := MulChar.ne_one_iff.mp hn
  exact ⟨z,by simpa only [Z,MulChar.mul_apply,←MulChar.star_apply',changeLevel_eq_cast_of_dvd,ZMod.castHom_apply] using hz⟩
end GreenAmplifier

namespace GreenRamanujan
open GreenAmplifier
open scoped Classical
private theorem cast_val {p m : ℕ} [NeZero m] (h : p∣m) (x : ZMod m) :
    (x.val:ZMod p) = ZMod.castHom h (ZMod p) x := by
  conv_rhs => rw [←ZMod.natCast_zmod_val x,map_natCast]
theorem row_invariant {d m : ℕ} [NeZero m] (hd : d∣m) (u : (ZMod m)ˣ) (x : ZMod m) :
    row d ((u:ZMod m)*x).val = row d x.val := by
  apply prod_congr rfl; intro p hp
  have h := (Nat.dvd_of_mem_primeFactors hp).trans hd
  rw [cast_val h,cast_val h,map_mul]
  have hu := u.isUnit.map (ZMod.castHom h (ZMod p))
  simp only [kernel,hu.mul_right_eq_zero]
theorem offdiag {Q d r M U : ℕ} (u v : Family Q) (hne : u≠v)
    (hd : 0<d) (hr : 0<r) :
    ‖∑ n ∈ Ioc M U, (row d n:ℂ)*row r n*(u.val n*star (v.val n))‖ ≤ (Q:ℝ)^2*(d*r) := by
  let q := u.1.val*v.1.val
  let m := q*(d*r)
  have hq : q∣m := dvd_mul_right ..
  have hdm : d∣m := (dvd_mul_right d r).trans (dvd_mul_left ..)
  have hrm : r∣m := (dvd_mul_left r d).trans (dvd_mul_left ..)
  letI : NeZero m := ⟨(Nat.mul_pos (Nat.mul_pos (mem_Icc.mp u.1.2).1 (mem_Icc.mp v.1.2).1) (Nat.mul_pos hd hr)).ne'⟩
  have hu : u.1.val∣m := (dvd_mul_right ..).trans hq
  have hv : v.1.val∣m := (dvd_mul_left ..).trans hq
  letI : NeZero u.1.val := ⟨(show 0<u.1.val from (mem_Icc.mp u.1.2).1).ne'⟩
  letI : NeZero v.1.val := ⟨(show 0<v.1.val from (mem_Icc.mp v.1.2).1).ne'⟩
  let X (x : ZMod m) := u.2.val (ZMod.castHom hu _ x)*star (v.2.val (ZMod.castHom hv _ x))
  let g (x : ZMod m) : ℂ := (row d x.val:ℂ)*row r x.val*X x
  obtain ⟨z,hz⟩ := separating_unit u v hne hu hv
  have map (x : ZMod m) : g ((z:ZMod m)*x) = X z*g x := by
    simp only [g,X,row_invariant hdm,row_invariant hrm,map_mul,star_mul]; ring
  have zero : ∑ x, g x = 0 := by
    apply eq_zero_of_mul_eq_self_left hz
    simpa only [mul_sum,map] using z.mulLeft_bijective.sum_comp g
  have H := periodic_Ioc g (fun x => by
    simp only [g,X,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_one₀ (mul_le_one₀ (row_norm ..) (abs_nonneg _) (row_norm ..)) (by positivity)
      (mul_le_one₀ (u.2.val.norm_le_one _) (norm_nonneg _) (v.2.val.norm_le_one _))) zero M U
  have nat (n : ℕ) : g n = (row d n:ℂ)*row r n*(u.val n*star (v.val n)) := by
    simp only [g,X,row_period hdm,row_period hrm,map_natCast,Family.val]
  simp_rw [nat] at H
  apply H.trans
  change ((u.1.val*v.1.val*(d*r):ℕ):ℝ) ≤ _
  push_cast
  rw [sq]
  gcongr
  · exact_mod_cast (mem_Icc.mp u.1.2).2
  · exact_mod_cast (mem_Icc.mp v.1.2).2
theorem diagonal {d r M U : ℕ} (hd : Squarefree d) (hr : Squarefree r) (hm : M≤U) :
    ∑ n∈Ioc M U,row d n*row r n ≤ (if d=r then ((U:ℝ)-M)/d else 0)+(d:ℝ)*r := by
  let m := d.lcm r
  letI : NeZero m := ⟨Nat.lcm_ne_zero hd.ne_zero hr.ne_zero⟩
  let f (x : ZMod m) := row d x.val * row r x.val
  have hbound (x : ZMod m) : f x ≤ 1 := by
    apply (le_abs_self _).trans
    dsimp only [f]
    rw [abs_mul]
    exact mul_le_one₀ (row_norm ..) (abs_nonneg _) (row_norm ..)
  have h := periodic_major f hbound
    (show (0:ℝ) ≤ if d=r then 1 else 0 by split <;> norm_num) (total hd hr) hm
  simp only [f,row_period (Nat.dvd_lcm_left d r),row_period (Nat.dvd_lcm_right d r)] at h
  apply h.trans
  apply add_le_add
  · by_cases he : d=r <;> simp [m,he]
  · exact_mod_cast Nat.lcm_le_mul hd.ne_zero.bot_lt hr.ne_zero.bot_lt
end GreenRamanujan

namespace GreenRamanujan
open GreenAmplifier
open scoped Classical
def amp (D n : ℕ) := ∑ d∈conductors D,row d n
theorem rough {D n : ℕ} (h : ∀ r ∈ Icc 1 D, r∣n → r=1) : amp D n = mass D :=
  sum_congr rfl fun _ hd => row_rough hd h
private theorem expand {R : Type*} [CommSemiring R] (I S : Finset ℕ)
    (f : ℕ → ℕ → R) (g : ℕ → R) :
    ∑ n∈I,(∑ d∈S,f d n)^2*g n = ∑ d∈S,∑ r∈S,∑ n∈I,f d n*f r n*g n := by
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  rw [sum_comm]
  simp_rw [mul_comm (f i _)]
private theorem cost (D : ℕ) : ∑ d∈conductors D,(d:ℝ) ≤ (D:ℝ)^2 := by
  calc _ ≤ ∑ d∈Icc 1 D,(d:ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
       _ ≤ ∑ _d∈Icc 1 D,(D:ℝ) := sum_le_sum fun _ hd => Nat.cast_le.mpr (mem_Icc.mp hd).2
       _ = _ := by simp [sq]
theorem energy {M U : ℕ} (hm : M≤U) (D : ℕ) :
    ∑ n∈Ioc M U, (amp D n)^2 ≤ ((U:ℝ)-M)*mass D+((D:ℝ)^2)^2 := by
  have e := expand (Ioc M U) (conductors D) row (fun _ => (1:ℝ))
  simp only [mul_one] at e
  unfold amp
  rw [e]
  calc _ ≤ ∑ d∈conductors D, ∑ r∈conductors D,
              ((if d=r then ((U:ℝ)-M)/d else 0)+(d:ℝ)*r) :=
            sum_le_sum fun d hd => sum_le_sum fun r hr => diagonal (mem_filter.mp hd).2 (mem_filter.mp hr).2 hm
       _ = ((U:ℝ)-M)*(mass D) + (∑ d∈conductors D,(d:ℝ))^2 := by
           simp only [sum_add_distrib,sum_ite_eq',sum_ite_eq,sq,←mul_sum,←sum_mul]
           simp [mass,div_eq_mul_inv,mul_sum]
       _ ≤ _ := by gcongr; exact cost D
theorem pair_sum {Q M U : ℕ} (u v : Family Q) (hne : u≠v) (D : ℕ) :
    ‖∑ n∈Ioc M U, (amp D n:ℂ)^2*(u.val n*star (v.val n))‖ ≤ ((D:ℝ)^2)^2*(Q:ℝ)^2 := by
  unfold amp
  simp only [Complex.ofReal_sum]
  rw [expand]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ d∈conductors D, ∑ r∈conductors D, (Q:ℝ)^2*(d*r) := by
          apply sum_le_sum; intro d hd
          apply (norm_sum_le ..).trans
          exact sum_le_sum fun r hr => offdiag u v hne (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_Icc.mp (mem_filter.mp hr).1).1
       _ = (Q:ℝ)^2*(∑ d∈conductors D,(d:ℝ))^2 := by
          simp_rw [←mul_sum,sq,←sum_mul]
       _ ≤ _ := by rw [mul_comm]; gcongr; exact cost D
end GreenRamanujan

namespace GreenAmplifier
open Nat Real Matrix GreenRamanujan
open scoped Classical
theorem interval_sieve {M U Q D : ℕ} (hm : M≤U) (S : Finset ℕ) (hs : S⊆Ioc M U) (a : ℕ → ℂ)
    (support : ∀ n ∈ S, amp D n=mass D) :
    (mass D)^2*(∑ u : Family Q, ‖∑ n ∈ S, a n*u.val n‖^2) ≤
      (((U:ℝ)-M)*mass D + ((D:ℝ)^2)^2*(1+(Q:ℝ)^4))*(∑ n ∈ S, ‖a n‖^2) := by
  let I := Ioc M U
  have inter : I ∩ S = S := inter_eq_right.mpr hs
  let F : Matrix (Family Q) I ℂ := fun u n => (amp D n:ℂ)*u.val n
  let L := (U:ℝ)-M
  let B := ((D:ℝ)^2)^2
  have hB : 0 ≤ B := sq_nonneg _
  have hmass : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity
  have hL : 0≤L := sub_nonneg.mpr (Nat.cast_le.mpr hm)
  have gram (u v : Family Q) : (F*Fᴴ) u v =
      ∑ n ∈ I, (amp D n:ℂ)^2*(u.val n*star (v.val n)) := by
    rw [Matrix.mul_apply]
    change (∑ n : I, ((amp D n:ℂ)*u.val n)*star ((amp D n:ℂ)*v.val n)) = _
    rw [←sum_coe_sort I (fun n => (amp D n:ℂ)^2*(u.val n*star (v.val n)))]
    apply sum_congr rfl; intro n _
    simp only [star_mul',Complex.star_def,Complex.conj_ofReal]; ring
  have diag (u : Family Q) : ‖(F*Fᴴ) u u‖ ≤ L*mass D+B := by
    rw [gram]; apply (norm_sum_le ..).trans
    apply le_trans _ (energy hm D)
    apply sum_le_sum; intro n _
    rw [norm_mul,norm_pow,norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have h := u.bound n
    simpa using mul_le_mul_of_nonneg_left (mul_le_mul h h (norm_nonneg _) zero_le_one) (sq_nonneg (amp D n))
  have off (u v : Family Q) (hne : u≠v) : ‖(F*Fᴴ) u v‖ ≤ B*(Q:ℝ)^2 := by
    rw [gram]
    exact pair_sum u v hne D
  let b (n : ℕ) := if n∈S then a n else 0
  have h := GreenWeakSieve.gram_bound F (fun n => b n) (add_nonneg (mul_nonneg hL hmass) hB)
    (mul_nonneg hB (sq_nonneg (Q:ℝ))) diag off
  have row (u : Family Q) : ∑ n : I, F u n*b n = (mass D:ℂ)*∑ n ∈ S, a n*u.val n := by
    rw [sum_coe_sort I (fun n => (amp D n:ℂ)*u.val n*b n),mul_sum]
    simp only [b,mul_ite,mul_zero,sum_ite_mem,inter]
    exact sum_congr rfl fun n hn => by rw [support n hn]; ring
  simp_rw [row,norm_mul,mul_pow] at h
  rw [←mul_sum,Complex.norm_real,Real.norm_eq_abs,sq_abs,sum_coe_sort I (fun n => ‖b n‖^2)] at h
  have norms : ∑ n∈I, ‖b n‖^2 = ∑ n∈S, ‖a n‖^2 := by
    simp [b,apply_ite (fun z : ℂ => ‖z‖^2),inter]
  rw [norms] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hn : (Fintype.card (Family Q):ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast family_card Q
  dsimp only [L,B] at *
  nlinarith only [mul_le_mul_of_nonneg_right hn (mul_nonneg hB (sq_nonneg (Q:ℝ)))]
end GreenAmplifier

namespace GreenAmplifier
open Nat Real
open scoped Classical
theorem prime_interval_sieve (Q : ℝ) (hQ : 1≤Q) (M U : ℕ) (hm : M≤U)
    (S : Finset ℕ) (hs : S ⊆ Ioc M U) (hp : ∀ n∈S, n.Prime ∧ Q<n) (a : ℕ → ℂ) :
    Real.log Q * (∑ u : Family ⌊Q⌋₊, ‖∑ n ∈ S, a n*u.val n‖^2) ≤
      2*(((U:ℝ)-M)+2*Q^8)*(∑ n ∈ S, ‖a n‖^2) := by
  let K := ⌊Q⌋₊
  have hK' : (K:ℝ)≤Q := floor_le (by linarith)
  have main := interval_sieve (Q:=K) (D:=K) hm S hs a (fun n hn => GreenRamanujan.rough (by
    intro r hr h
    rcases (dvd_prime (hp n hn).1).mp h with h|rfl
    · exact h
    · exact ((hp _ hn).2.not_ge ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans hK')).elim))
  have hK : 1≤K := (one_le_floor_iff _).mpr hQ
  let Y := ∑ u : Family K, ‖∑ n∈S, a n*u.val n‖^2
  let A := ∑ n ∈ S, ‖a n‖^2
  let L : ℝ := U-M
  let c := π^2/6
  change mass K ^ 2*Y ≤ (L*mass K+((K:ℝ)^2)^2*(1+(K:ℝ)^4))*A at main
  have hmass : 1≤ mass K := by
    have hmem : 1 ∈ conductors K := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hK⟩,squarefree_one⟩
    simpa [mass] using (single_le_sum (f:=fun n:ℕ => (n:ℝ)⁻¹) (fun _ _ => by positivity) hmem)
  have hl := mass_lower Q (by linarith)
  have hπ : c < 5/3 := by dsimp [c]; nlinarith [pi_lt_d4,pi_pos]
  have hA : 0≤A := sum_nonneg (fun _ _ => sq_nonneg _)
  have hY : 0≤Y := sum_nonneg (fun _ _ => sq_nonneg _)
  have hE : ((K:ℝ)^2)^2*(1+(K:ℝ)^4) ≤ 2*Q^8 := by
    calc _ ≤ (Q^2)^2*(1+Q^4) := by gcongr
         _ ≤ _ := by nlinarith only [pow_le_pow_right₀ hQ (by decide : 4≤8)]
  have hl' : log Q ≤ 2*mass K := hl.trans (mul_le_mul_of_nonneg_right (by linarith : c≤2) (by linarith))
  have he := mul_le_mul_of_nonneg_right hE hA
  have hmQ : 0≤2*Q^8*A := by positivity
  have HB : mass K*Y ≤ (L+2*Q^8)*A := by
    apply le_of_mul_le_mul_left (a:=mass K) _ (by linarith)
    nlinarith only [main,he,mul_le_mul_of_nonneg_right hmass hmQ]
  change log Q*Y ≤ 2*(L+2*Q^8)*A
  nlinarith only [HB,mul_le_mul_of_nonneg_right hl' hY]
end GreenAmplifier

namespace GreenHybrid
open FourierTransform Real Set
open scoped SchwartzMap Classical ContDiff
section
variable {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2)
include f h1 h2
private theorem fourier_ae :
    𝓕 f =ᵐ[volume] ⇑(𝓕 h2.toLp : Lp ℂ 2 volume) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (show Continuous (𝓕 f) by rw [← fourierTransform_toLp (memLp_one_iff_integrable.mpr h1)]; exact BoundedContinuousFunction.continuous _).locallyIntegrable
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  intro g hg hc
  let H := (show HasCompactSupport (Complex.ofRealCLM ∘ g) from hc.comp_left rfl).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have hf := congrArg (fun d : 𝓢'(ℝ,ℂ) => d H) (Lp.fourier_toTemperedDistribution_eq h2.toLp)
  simp only [TemperedDistribution.fourier_apply,Lp.toTemperedDistribution_apply,smul_eq_mul] at hf
  have swap : (∫ t, 𝓕 H t * f t) = ∫ x, H x * 𝓕 f x := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℝ) continuous_fourierChar continuous_inner H.integrable h1
  have hh : (∫ t, 𝓕 H t * (h2.toLp) t) = ∫ t, 𝓕 H t * f t := by
    apply integral_congr_ae; filter_upwards [h2.coeFn_toLp] with t ht; rw [ht]
  simpa [H] using swap.symm.trans (hh.symm.trans hf)
private theorem integral_sq_fourier :
    (∫ t, ‖𝓕 f t‖^2) = ∫ t, ‖f t‖^2 := by
  have eqn (g : Lp ℂ 2 (volume : Measure ℝ)) : (∫ t, ‖g t‖^2) = ‖g‖^2 := by
    have h := congrArg (RCLike.re (K := ℂ)) (L2.inner_def g g)
    rw [← integral_re] at h
    · simpa only [← norm_sq_eq_re_inner] using h.symm
    · exact L2.integrable_inner g g
  calc _ = ∫ t, ‖(𝓕 h2.toLp : Lp ℂ 2 volume) t‖^2 := by
          apply integral_congr_ae; filter_upwards [fourier_ae h1 h2] with t ht; rw [ht]
       _ = ∫ t, ‖(h2.toLp) t‖^2 := by rw [eqn,eqn,Lp.norm_fourier_eq]
       _ = _ := by apply integral_congr_ae; filter_upwards [h2.coeFn_toLp] with t ht; rw [ht]
end
private def wave (t x : ℝ) : ℂ := Complex.exp (((-t*x : ℝ):ℂ)*Complex.I)
private lemma wave_add (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp [wave,mul_add,add_mul,Complex.exp_add]
private def box (h x : ℝ) := Ico (x-h/2) (x+h/2)
section
variable (s : Finset ℕ) (b : ℕ → ℂ)
private def windows (h u : ℝ) :=
  ∑ n ∈ s, (box h (log n)).indicator (fun _ => b n) u
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private lemma windows_lp (h : ℝ) (p : ENNReal) :
    MemLp (windows s b h) p volume := by
  apply memLp_finsetSum; intro n _
  exact memLp_indicator_const _ (measurableSet_Ico (α:=ℝ)).nullMeasurableSet _ (.inr measure_Ico_lt_top.ne)
private lemma window_transform {h : ℝ} (hh : 0 ≤ h) (t : ℝ) :
    𝓕 (windows s b h) (t/(2*π)) =
    (∫ y in -(h/2)..h/2, wave t y) * ∑ n ∈ s, b n * wave t (log n) := by
  rw [fourier_real_eq_integral_exp_smul]
  have he (u : ℝ) : Complex.exp (↑(-2 * π * u * (t / (2*π))) * Complex.I) = wave t u := by
    unfold wave; congr 2; congr 1; field_simp
  simp_rw [he,smul_eq_mul,windows,mul_sum]
  have hi (n : ℕ) (u : ℝ) := @indicator_mul_right ℝ ℂ _ u (box h (log n))
    (wave t) (fun _ => b n)
  simp_rw [← hi]; rw [integral_finsetSum]
  · apply sum_congr rfl; intro n _
    rw [box,integral_indicator measurableSet_Ico,integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : log n-h/2 ≤ log n+h/2)]
    rw [sub_eq_add_neg,← intervalIntegral.integral_comp_add_left]
    simp_rw [wave_add]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul]; ring
  · intro n _
    apply (integrable_indicator_iff measurableSet_Ico).mpr
    apply IntegrableOn.mono_set _ Set.Ico_subset_Icc_self
    apply Continuous.integrableOn_Icc; unfold wave; fun_prop
private lemma kernel_lower {t h : ℝ} (hh : 0 ≤ h) (ht : |t| * h≤1) :
    3*h/4 ≤ ‖∫ y in -(h/2)..h/2, wave t y‖ := by
  have hw : Continuous (wave t) := by unfold wave; fun_prop
  apply le_trans _ (Complex.re_le_norm _)
  change _ ≤ RCLike.re (∫ y in -(h/2)..h/2, wave t y)
  rw [← intervalIntegral.intervalIntegral_re (hw.intervalIntegrable _ _)]
  have c := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : -(h/2) ≤ h/2)
    (f:=fun _ : ℝ => 3/4) intervalIntegrable_const ((Complex.continuous_re.comp hw).intervalIntegrable ..) (fun y hy => by
      have hy' : |y|≤h/2 := abs_le.mpr hy
      have hty : |t*y|≤1/2 := by rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left hy' (abs_nonneg t)]
      change 3/4 ≤ (wave t y).re
      rw [show (wave t y).re=cos (t*y) by simp [wave,Complex.exp_re,neg_mul]]
      nlinarith [one_sub_sq_div_two_le_cos (x:=t*y),sq_abs (t*y),sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/2) |>.mpr hty])
  rw [intervalIntegral.integral_const,smul_eq_mul] at c
  change 3*h/4 ≤ ∫ x in -(h/2)..h/2, (Complex.re ∘ wave t) x
  linarith only [c]
private theorem gallagher {T h : ℝ}
    (hh : 0 < h) (hTh : T*h ≤ 1) :
    (3*h/4)^2 * (∫ t in Set.Ioc (-T) T, ‖∑ n ∈ s, b n * wave t (log n)‖^2) ≤
      2*π * ∫ u, ‖windows s b h u‖^2 := by
  let f := windows s b h
  have h1 := memLp_one_iff_integrable.mp (windows_lp s b h 1)
  have h2 := windows_lp s b h 2
  have hi : Integrable (fun t => ‖𝓕 f t‖^2) := by
    apply ((Lp.memLp (𝓕 h2.toLp : Lp ℂ 2 volume)).integrable_norm_pow (p := 2) (by decide)).congr
    filter_upwards [fourier_ae h1 h2] with t ht; rw [← ht]
  have hs := hi.comp_div (by positivity : 2*π ≠ 0)
  rw [← integral_sq_fourier h1 h2, ← smul_eq_mul (2*π),
    ← abs_of_pos (by positivity : 0 < 2*π), ← Measure.integral_comp_div]
  apply le_trans _ (setIntegral_le_integral (s := Set.Ioc (-T) T) hs (Filter.Eventually.of_forall fun _ => sq_nonneg _))
  rw [← integral_const_mul]
  refine setIntegral_mono_on ?_ hs.integrableOn measurableSet_Ioc ?_
  · apply Continuous.integrableOn_Icc _ |>.mono_set Set.Ioc_subset_Icc_self
    unfold wave; fun_prop
  · intro t ht
    change _ ≤ ‖𝓕 (windows s b h) (t/(2*π))‖^2
    rw [window_transform _ _ hh.le,norm_mul,mul_pow (‖_‖ : ℝ) ‖_‖]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_left₀ (by positivity)
    exact kernel_lower hh.le ((mul_le_mul_of_nonneg_right (abs_le.mpr ⟨ht.1.le,ht.2⟩) hh.le).trans hTh)
end
theorem prime_family {U : ℝ} (hU : 3 ≤ U) (s : Finset ℕ)
    (hs : ∀ n∈s, n.Prime ∧ 4*U^10≤(n:ℝ)) (a : ℕ→ℂ) :
    (∑ q∈Finset.Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in Set.Ioc (-U) U, ‖∑ n∈s, a n*χ.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)‖^2) ≤
      100/log U * ∑ n∈s, (n:ℝ)*‖a n‖^2 := by
  let h := U⁻¹
  have hU0 : 0<U := by linarith
  have hh : 0<h := inv_pos.mpr hU0
  have hsmall : h≤1 := inv_le_one_of_one_le₀ (by linarith)
  have hlu : 0<log U := log_pos (by linarith)
  have hpow : U≤U^10 := by simpa using pow_le_pow_right₀ (by linarith : 1≤U) (show 1≤10 by decide)
  let Row := GreenAmplifier.Family ⌊U⌋₊
  let W (i : Row) := windows s (fun n ↦ a n*i.val n) h
  let R (n : ℕ) := (box h (log n)).indicator (fun _ : ℝ ↦ 6*(n:ℝ)*h*‖a n‖^2)
  have hi (n : ℕ) : Integrable (R n) := (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp [box]))
  have Ws (u : ℝ) : log U * ∑ i : Row, ‖W i u‖^2 ≤ ∑ n∈s, R n u := by
    let M := ⌊exp (u-h/2)⌋₊
    let N := ⌊exp (u+h/2)⌋₊
    let A := s.filter (fun n : ℕ ↦ u∈box h (log n))
    have hM : M≤N := Nat.floor_mono (exp_le_exp.mpr (by linarith))
    have hsub : A⊆Finset.Ioc M N := by
      intro n hn
      obtain ⟨hn,hb⟩ := mem_filter.mp hn
      have hn0 : (0:ℝ)<n := by exact_mod_cast (hs n hn).1.pos
      exact mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr ((lt_log_iff_exp_lt hn0).mp (by linarith [hb.2])),
        Nat.le_floor ((log_le_iff_le_exp hn0).mp (by linarith [hb.1]))⟩
    have prime (n : ℕ) (hn : n∈A) : n.Prime ∧ U<(n:ℝ) := by
      have hp := hs n (mem_filter.mp hn).1
      exact ⟨hp.1,by nlinarith [hp.2,pow_pos hU0 10]⟩
    have H := GreenAmplifier.prime_interval_sieve U (by linarith) M N hM A hsub prime a
    have coef (i : Row) : W i u = ∑ n∈A,a n*i.val n := by simp [W,windows,A,sum_filter,indicator_apply]
    simp_rw [coef]
    apply H.trans
    change _ ≤ ∑ n∈s, (box h (log n)).indicator (fun _ ↦ 6*(n:ℝ)*h*‖a n‖^2) u
    simp only [indicator_apply,←sum_filter,mul_sum]
    apply sum_le_sum; intro n hn
    obtain ⟨hn,hb⟩ := mem_filter.mp hn
    have hw : (N:ℝ)-M ≤ n*(2*h)+1 := by
      have hbase := Real.exp_le_exp.mpr (show u-h/2≤log n by linarith [hb.2])
      rw [exp_log (by exact_mod_cast (hs n hn).1.pos)] at hbase
      have he : exp h -1 ≤ 2*h := (le_abs_self _).trans (by simpa [abs_of_pos hh] using abs_exp_sub_one_le (x:=h) (by simpa [abs_of_pos hh] using hsmall))
      have hlen := mul_le_mul hbase he (sub_nonneg.mpr (one_le_exp hh.le)) (Nat.cast_nonneg n)
      rw [mul_sub_one,←exp_add,show u-h/2+h=u+h/2 by ring] at hlen
      dsimp only [M,N]; linarith [Nat.floor_le (exp_pos (u+h/2)).le,Nat.lt_floor_add_one (exp (u-h/2))]
    have had : 1+2*U^8≤n*h := by
      rw [show (n:ℝ)*h=n/U by rfl,le_div_iff₀ hU0]
      nlinarith only [hpow,(hs n hn).2,pow_le_pow_right₀ (by linarith : 1≤U) (by decide : 9≤10)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  let P (i : Row) (t : ℝ) := ∑ n∈s, a n*i.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)
  have offset (i : Row) : (3*h/4)^2*(∫ t in Set.Ioc (-U) U, ‖P i t‖^2) ≤ 2*π*(∫ u,‖W i u‖^2) := by
    have e (t : ℝ) : P i t = ∑ n∈s, a n*i.val n*wave t (log n) := by
      apply sum_congr rfl; intro n hn
      congr 1
      have hn0 := (hs n hn).1.pos
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn0.ne'),←Complex.ofReal_natCast,←Complex.ofReal_log (by positivity)]
      unfold wave; push_cast; congr 1; ring
    simp_rw [e]
    exact gallagher s _ hh (by dsimp [h]; simp [hU0.ne'])
  have hF := sum_le_sum (s:=univ (α:=Row)) (fun i _ ↦ offset i)
  rw [←mul_sum,←mul_sum] at hF
  have hI (i : Row) : Integrable (fun u ↦ ‖W i u‖^2) := (windows_lp s _ h 2).integrable_norm_pow (p:=2) (by decide)
  have Wint := integral_mono_of_nonneg (g:=fun u ↦ ∑ n∈s, R n u)
    (Filter.Eventually.of_forall (fun u ↦ mul_nonneg hlu.le (sum_nonneg fun _ _ ↦ sq_nonneg _)))
    (integrable_finsetSum _ fun n _ ↦ hi n) (Filter.Eventually.of_forall Ws)
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hI i),integral_finsetSum _ (fun n _ ↦ hi n)] at Wint
  have hvol (n : ℕ) : ∫ u,R n u = 6*h^2*((n:ℝ)*‖a n‖^2) := by
    dsimp only [R,box]
    rw [integral_indicator_const _ measurableSet_Ico]
    simp only [volume_real_Ico_of_le (by linarith : log n-h/2≤log n+h/2),smul_eq_mul]
    ring
  simp_rw [hvol] at Wint
  rw [←mul_sum] at Wint
  let H (q : ℕ) := ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
    ∫ t in Set.Ioc (-U) U, ‖∑ n∈s, a n*χ.val n*(n:ℂ)^(-(t:ℂ)*Complex.I)‖^2
  have index : (∑ i : Row, ∫ t in Set.Ioc (-U) U, ‖P i t‖^2) = ∑ q∈Finset.Icc 1 ⌊U⌋₊, H q := by
    rw [←sum_coe_sort _ H]; exact Fintype.sum_sigma _
  change (∑ q∈_, H q) ≤ _
  rw [←index]
  rw [div_mul_eq_mul_div,le_div_iff₀ hlu]
  have H := mul_le_mul_of_nonneg_left hF hlu.le
  have H' := mul_le_mul_of_nonneg_left Wint (show 0≤2*π by positivity)
  have hS : 0≤∑ n∈s, (n:ℝ)*‖a n‖^2 := sum_nonneg fun _ _ => by positivity
  have hπ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le (mul_nonneg (sq_nonneg h) hS)
  apply le_of_mul_le_mul_left (a:=h^2) _ (sq_pos_of_pos hh)
  nlinarith only [H,H',hπ,mul_nonneg (sq_nonneg h) hS]
end GreenHybrid

namespace GreenHybrid
open Real ArithmeticFunction
theorem prime_weight_bound (s : Finset ℕ) {M : ℝ} (hM : 1≤Real.log M)
    (hs : ∀ n∈s, n.Prime ∧ (n:ℝ)≤M) :
    ∑ p∈s, (Real.log p)^2/p ≤ 36*(Real.log M)^2 := by
  let l := Real.log M
  have hl : 1≤l := hM
  have hl0 : 0<l := by linarith
  let c := 1+1/l
  have hc : 1<c := lt_add_of_pos_right _ (by positivity)
  have hc2 : c≤2 := by dsimp [c]; linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hl]
  obtain ⟨hA,hB⟩ := GreenMean.mangoldt_mass hc
  have htail := Summable.sum_le_tsum s (fun n _ ↦ mul_nonneg (vonMangoldt_nonneg (n:=n)) (rpow_nonneg (Nat.cast_nonneg n) (-c))) hA
  have hpoint (n : ℕ) (hn : n∈s) : (Real.log n)^2/n ≤ (3*l)*(Λ n*(n:ℝ)^(-c)) := by
    obtain ⟨hp,hnM⟩ := hs n hn
    have hn0 : (0:ℝ)<n := by exact_mod_cast hp.pos
    have hnL := log_le_log hn0 hnM
    have H : (n:ℝ)^(1/l)≤3 := by
      rw [rpow_def_of_pos hn0]
      have he := exp_le_exp.mpr (show Real.log n*(1/l)≤1 by rw [mul_one_div,div_le_one hl0]; exact hnL)
      linarith [exp_one_lt_d9]
    have hpow : (n:ℝ)^c=n*(n:ℝ)^(1/l) := by dsimp only [c]; rw [rpow_add hn0,rpow_one]
    rw [vonMangoldt_apply_prime hp,rpow_neg hn0.le,←div_eq_mul_inv,←mul_div_assoc,hpow,div_le_div_iff₀ hn0 (mul_pos hn0 (rpow_pos_of_pos hn0 _))]
    have hh := mul_le_mul hnL H (rpow_nonneg hn0.le _) (by linarith : 0≤l)
    nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg (log_natCast_nonneg n) hn0.le)]
  calc _ ≤ ∑ n∈s,(3*l)*(Λ n*(n:ℝ)^(-c)) := sum_le_sum hpoint
       _ = (3*l)*∑ n∈s, Λ n*(n:ℝ)^(-c) := by rw [mul_sum]
       _ ≤ (3*l)*(c*6/(c-1)) := mul_le_mul_of_nonneg_left (htail.trans hB) (by positivity)
       _ ≤ _ := by rw [show c-1=1/l by dsimp [c]; ring,div_div_eq_mul_div,div_one]
                   change _ ≤ 36*l^2
                   nlinarith only [mul_le_mul_of_nonneg_right hc2 (sq_nonneg l)]
end GreenHybrid

namespace GreenPolynomialDetector
open Real GreenMean
open scoped Classical
section
variable {q : ℕ} (χ : DirichletCharacter ℂ q) (H r : ℝ)
theorem poly_cont (K k : ℕ) :
    Continuous (polynomial χ H r K k) := by
  unfold polynomial
  apply continuous_finsetSum
  intro p hp
  have h : (p:ℂ)≠0 := by exact_mod_cast (mem_filter.mp hp).2.ne_zero
  exact continuous_const.mul ((show Continuous (fun t:ℝ => -(t:ℂ)*Complex.I) by fun_prop).const_cpow (Or.inl h))
theorem energy_cont (K : ℕ) :
    Continuous (energy χ H r K) :=
  continuous_finsetSum _ fun k _=> (poly_cont χ H r K k).norm.pow 2
end
theorem sieve {U H r : ℝ} {K : ℕ} (hU : 3≤U) (hH : 1≤H) (hr : 0<r) (hK : 1≤K)
    (hn : 4*U^10≤exp ((K:ℝ)/(4*H)/r)) (hm : 1≤16*H*K/r) :
    (∑ q∈Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in (-U)..U, energy χ.val H r K t) ≤
      10800/log U*K*(16*H*K/r)^2 := by
  let N := exp ((K:ℝ)/(4*H)/r)
  let M := exp (16*H*K/r)
  let S := span H K r
  have hU0 : 0<U := by linarith
  have hlog : 0<log U := log_pos (by linarith)
  have hH0 : 0<H := by linarith
  have k0 := Nat.cast_nonneg (α:=ℝ) K
  have hp (p) (hs : p∈S) : p.Prime ∧ N<(p:ℝ) := ⟨(mem_filter.mp hs).2,(Nat.floor_lt (exp_pos _).le).mp (mem_Ioc.mp (mem_filter.mp hs).1).1⟩
  have E := GreenHybrid.prime_weight_bound S (M:=M) (by simpa [M] using hm) fun p hs =>
    ⟨(hp p hs).1, (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hs).1).2).trans (Nat.floor_le (exp_pos _).le)⟩
  have sqsum : ∑ p∈S, (log p)^2/p ≤ 36*(16*H*K/r)^2 := by simpa [M] using E
  have oneK (k : ℕ) : (∑ q∈Icc 1 ⌊U⌋₊,∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive},
      ∫ t in Set.Ioc (-U) U, ‖polynomial χ.val H r K k t‖^2) ≤
      3600/log U*(16*H*K/r)^2 := by
    apply (GreenHybrid.prime_family hU S (fun p hp' => ⟨(hp p hp').1,hn.trans (hp p hp').2.le⟩) (coeff H r K k)).trans
    have hterms : ∑ p∈S, (p:ℝ)*‖coeff H r K k p‖^2 ≤ ∑ p∈S,(log p)^2/p := by
      apply sum_le_sum; intro p hp'
      have hp0 : (0:ℝ)<p := by exact_mod_cast (hp p hp').1.pos
      calc _ ≤ (p:ℝ)*(log p/p)^2 := by gcongr; exact coeff_bound hH0.le hr.le K k p
           _ = _ := by field_simp
    apply (mul_le_mul_of_nonneg_left (hterms.trans sqsum) (by positivity : 0≤100/log U)).trans
    apply le_of_eq; ring
  have hC : 0≤3600/log U*(16*H*K/r)^2 := by positivity
  have intE {q : ℕ} (χ : DirichletCharacter ℂ q) : (∫ t in (-U)..U, energy χ H r K t) =
      ∑ k∈range (2*K+1), ∫ t in Set.Ioc (-U) U, ‖polynomial χ H r K k t‖^2 := by
    rw [intervalIntegral.integral_of_le (by linarith : -U≤U)]
    exact integral_finsetSum _ fun k _ => ((poly_cont χ H r K k).norm.pow 2).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  simp_rw [intE]
  simp_rw [sum_comm (s:=univ) (t:=range (2*K+1))]
  rw [sum_comm (s:=Icc 1 ⌊U⌋₊) (t:=range (2*K+1))]
  apply (sum_le_sum fun k _ => oneK k).trans
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  have k1 : 1≤(K:ℝ) := by exact_mod_cast hK
  calc _ ≤ (3*K:ℝ)*(3600/log U*(16*H*K/r)^2) := by gcongr; linarith
       _ = _ := by ring
end GreenPolynomialDetector

namespace GreenFamilyDetector
open Real GlobalTheory.Lin
open scoped Classical
def zeroWeight {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) : ℝ :=
  if h : q = 0 then 0 else
    haveI : NeZero q := ⟨h⟩
    ∑ᶠ ρ ∈ zerosBox χ σ T, (ord χ ρ : ℝ)
def total (U σ T : ℝ) : ℝ :=
  ∑ q ∈ Icc 1 ⌊U⌋₊, ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, zeroWeight χ.val σ T
end GreenFamilyDetector

namespace GreenDisk
open Complex Set GlobalTheory.Lin
section
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
theorem rect_mem {z : ℂ} (t : ℝ)
    {a b : ℝ} (hr : a^2+b^2≤(27/16:ℝ)^2) (hx : |z.re-2|≤a) (hy : |z.im-t|≤b)
    (hr' : z.re<1) (hz' : χ.LFunction z=0) : z∈zerosDisc χ (2+t*I) (27/16) := by
  refine ⟨?_,.inr (fun e=>by simp [e] at hr'),hz'⟩
  have hn := Complex.sq_norm (z-(2+t*I))
  simp [normSq_apply] at hn
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hx' hy'
  nlinarith
theorem rect_count (t : ℝ)
    (S : Finset ℂ) {a b : ℝ} (hr : a^2+b^2≤(27/16:ℝ)^2)
    (hS : ∀ z∈S, |z.re-2|≤a ∧ |z.im-t|≤b ∧ z.re<1 ∧ χ.LFunction z=0) :
    (∑ z∈S,(ord χ z:ℝ))≤diskConstant*Real.log (q*(|t|+2)) := by
  obtain ⟨hf,h,_⟩ := detector_expansion χ 2 t 0 (by norm_num) le_rfl
  rw [finsum_mem_eq_finite_toFinset_sum _ hf] at h
  refine (sum_le_sum_of_subset_of_nonneg (s:=S) (t:=hf.toFinset) ?_ (by intros; positivity)).trans h
  intro z hz
  obtain ⟨hx,hy,hr',hz'⟩ := hS z hz
  exact hf.mem_toFinset.mpr (rect_mem χ t hr hx hy hr' hz')
theorem precise_count : ∃ C : ℝ, 0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T : ℝ),
    2≤T → ∃ h : (zerosBox χ (1/2) T).Finite, ∑ w ∈ h.toFinset, (ord χ w:ℝ) ≤ C*T*Real.log (3*q*T) := by
  classical
  refine ⟨4*diskConstant, mul_pos (by norm_num) diskConstant_pos, ?_⟩
  intro q hq χ T hT
  let M : ℤ := ⌈T+1/2⌉
  let V := Finset.Icc (-M) M
  have hM : T+1/2 ≤ (M:ℝ) := Int.le_ceil _
  have hM' : (M:ℝ) < T+1/2+1 := Int.ceil_lt_add_one _
  have hM0 : 0 ≤ M := by exact_mod_cast (show 0 ≤ (M:ℝ) by linarith)
  have hcard : (V.card:ℝ) ≤ 4*T := by
    have hh : (V.card:ℤ) = M+1-(-M) := Int.card_Icc_of_le (-M) M (by omega)
    have hh' : (V.card:ℝ) = (M:ℝ)+1-(-(M:ℝ)) := by exact_mod_cast hh
    linarith
  let f := fun w : ℂ ↦ round w.im
  have hV (w : ℂ) (hw : w∈zerosBox χ (1/2) T) : f w∈V := by
    obtain ⟨_, _, hwi, _⟩ := hw
    have hround := abs_le.mp (abs_sub_round w.im)
    have hi := abs_le.mp hwi
    apply Finset.mem_Icc.mpr
    have hl : -(M:ℝ) ≤ (round w.im : ℝ) := by linarith [hi.1, hround.2]
    have hr : (round w.im : ℝ) ≤ (M:ℝ) := by linarith [hi.2, hround.1]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  have hf := box_finite (T:=T) χ (by norm_num : 0<(1/2:ℝ))
  refine ⟨hf,?_⟩
  rw [← sum_fiberwise_of_maps_to (fun w hw => hV w (hf.mem_toFinset.mp hw))]
  have hbound (j : ℤ) (hj : j ∈ V) :
      ∑ w ∈ hf.toFinset with f w = j, (ord χ w : ℝ) ≤ diskConstant*Real.log (3*q*T) := by
    have hc := rect_count χ (j:ℝ) (hf.toFinset.filter (fun w => f w=j)) (a:=3/2) (b:=1/2) (by norm_num) (by
      intro w hw
      obtain ⟨hs,hj⟩ := mem_filter.mp hw
      obtain ⟨hl,hr,_,h0⟩ := hf.mem_toFinset.mp hs
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hj ▸ abs_sub_round w.im,hr,h0⟩)
    apply hc.trans
    apply mul_le_mul_of_nonneg_left _ diskConstant_pos.le
    have hbj := Finset.mem_Icc.mp hj
    have hj' : |(j:ℝ)|≤M := abs_le.mpr ⟨by exact_mod_cast hbj.1, by exact_mod_cast hbj.2⟩
    apply Real.log_le_log (mul_pos (by exact_mod_cast NeZero.pos q) (by linarith [abs_nonneg (j:ℝ)]))
    calc _ ≤ (q:ℝ)*(3*T) := by gcongr; linarith
         _ = _ := by ring
  calc
    _ ≤ ∑ _ ∈ V, diskConstant*Real.log (3*q*T) := sum_le_sum hbound
    _ = V.card*(diskConstant*Real.log (3*q*T)) := by simp
    _ ≤ (4*T)*(diskConstant*Real.log (3*q*T)) := by
      have hq : 1≤(q:ℝ) := by exact_mod_cast NeZero.one_le
      apply mul_le_mul_of_nonneg_right hcard
      exact mul_nonneg diskConstant_pos.le (Real.log_nonneg (by nlinarith [mul_le_mul_of_nonneg_right hq (by linarith : 0≤T)]))
    _ = _ := by ring
theorem finite_box (T : ℝ)
    {σ : ℝ} (hσ : 1/2≤σ) : (zerosBox χ σ T).Finite := box_finite χ (by linarith)
end
end GreenDisk

namespace GreenPolynomialDetector
open Real GlobalTheory.Lin GreenFamilyDetector
open scoped Classical
theorem per_character : ∃ A H C₂ C₃ r₀ η : ℝ,
    1≤A ∧ 1≤H ∧ 0<C₂ ∧ 0<C₃ ∧ 0<r₀ ∧ 0<η ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (T σ r L : ℝ) (K : ℕ),
      2≤T → 1-η≤σ → 2*(1-σ)≤r → 0<r → r≤r₀ → 1/L≤r →
      Real.log (q*(T+3))≤L → C₃*r*L≤K → 1≤K →
      ((1/A)^(2*K)/(2*A*r))^2*(2*(r/2))*(∑ᶠ ρ ∈ zerosBox χ σ T, (ord χ ρ : ℝ)) ≤
        C₂*(1+r*L)*∫ τ in (-(T+1))..(T+1), energy χ H r K τ := by
  obtain ⟨η,hη,H1⟩ := principal_height
  obtain ⟨C2,hC2,H2⟩ := GreenSharedDisk.few
  obtain ⟨A,H,C3,r0,hA,hH,hC3,hr0,H3⟩ := polynomial_lower
  refine ⟨A,H,C2,C3,min (1/2) r0,min η (1/2),hA,hH,hC2,hC3,by positivity,by positivity,?_⟩
  intro q _ χ T σ r L K hT hσ hσr hr hrr hL hqL hK3 hK0
  have hr2 : r ≤ 1/2 := hrr.trans (min_le_left _ _)
  have hσp : 0 < σ := by linarith [min_le_right η (1/2)]
  have hση : 1-η ≤ σ := by linarith [min_le_left η (1/2)]
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hL0 : 0 ≤ L := (log_nonneg (by nlinarith : 1 ≤ (q:ℝ)*(T+3))).trans hqL
  have hfin := GreenDisk.finite_box χ T (σ:=σ) (by linarith [min_le_right η (1/2)])
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  refine count_le _ _ _ _ _ _ _ (by positivity) (by linarith) (by positivity) (by positivity)
    (fun ρ hρ => ?_) ?_ (fun τ => ?_) (fun ρ hρ τ hτ => ?_)
  · have := (hfin.mem_toFinset.1 hρ).2.2.1
    linarith
  · exact (energy_cont χ H r K).intervalIntegrable _ _
  · exact sum_nonneg fun _ _=>sq_nonneg _
  · obtain ⟨z1, z2, z3, z4⟩ := hfin.mem_toFinset.1 hρ
    have t1 := abs_sub_abs_le_abs_sub τ ρ.im
    have t2 := abs_sub_abs_le_abs_sub ρ.im τ
    rw [abs_sub_comm] at t2
    have hc : χ ≠ 1 ∨ 2 ≤ |τ| := by
      by_cases h : χ = 1
      · subst h
        have := H1 q ρ (hση.trans z1) z2 z4
        right; linarith
      · exact Or.inl h
    have hlog : Real.log (q * (|τ| + 2)) ≤ L :=
      (log_le_log (by positivity) (by gcongr ?_ * ?_; linarith)).trans hqL
    refine ⟨H3 q χ τ r L K ρ hc hlog hr hL (hrr.trans (min_le_right _ _)) hK3 hK0 z4
      (near z1 z2 hσr hτ), ?_⟩
    obtain ⟨f1, f2⟩ := H2 q χ τ r hc hr hr2
    rw [finsum_mem_eq_finite_toFinset_sum _ f1] at f2
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _)
      (f2.trans (by gcongr))
    intro z hz
    obtain ⟨y0, y5⟩ := mem_filter.1 hz
    obtain ⟨y1, y2, -, y4⟩ := hfin.mem_toFinset.1 y0
    refine f1.mem_toFinset.2 ⟨near y1 y2 hσr y5, Or.inr ?_, y4⟩
    rintro rfl
    simp at y2
theorem family_param :
    ∃ a b C D C₃ r₀ K₀ η : ℝ,
    0 < a ∧ a < b ∧ 0 < C ∧ 0 < D ∧ 0 < C₃ ∧ 0 < r₀ ∧ 0 < η ∧
    ∀ (U σ r : ℝ) (K : ℕ), 3 ≤ U → 1-η ≤ σ → 2*(1-σ) ≤ r → 0 < r → r ≤ r₀ →
      1/(4*log U) ≤ r → C₃*r*(4*log U) ≤ K → K₀ ≤ K →
      4*U^10 ≤ exp (a*K/r) → 1 ≤ b*K/r →
      total U σ (U-1) ≤ D * exp (C*K) * (K:ℝ)^3 := by
  obtain ⟨A,H,C₂,C₃,r₀,η,hA,hH,hC₂,hC₃,hr₀,hη,hper⟩ := per_character
  have hA0 : 0<A := by linarith
  have hH0 : 0<H := by linarith
  let a := 1/(4*H)
  let b := 16*H
  let C := 4*log A+1
  have ha : 0<a := by dsimp [a]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hab : a<b := by dsimp [a,b]; rw [div_lt_iff₀ (by positivity)]; nlinarith [sq_nonneg (H-1)]
  have hC : 0<C := by dsimp [C]; linarith [log_nonneg hA]
  refine ⟨a,b,C,345600*A^2*C₂*b^2,C₃,r₀,1,η,ha,hab,hC,by positivity,hC₃,hr₀,hη,?_⟩
  intro U σ r K hU hσ hσr hr hrr hrL hKC hK₀ hN hM
  have hK : 1≤K := by exact_mod_cast hK₀
  have hu : 0<U := by linarith
  have hl : 0<log U := log_pos (by linarith)
  have hL : 0<4*log U := by positivity
  have hrlog : 1≤r*(4*log U) := (div_le_iff₀ hL).mp hrL
  let V (q : ℕ) (χ : DirichletCharacter ℂ q) := ∫ t in (-U)..U, energy χ H r K t
  let v := ((1/A)^(2*K)/(2*A*r))^2*(2*(r/2))
  let w := C₂*(1+r*(4*log U))
  have hw : 0≤w := by dsimp [w]; positivity
  have hchar (q : ℕ) (hq : q ∈ Icc 1 ⌊U⌋₊) (χ : DirichletCharacter ℂ q) :
      v * zeroWeight χ σ (U-1) ≤ w * V q χ := by
    have hq0 := (mem_Icc.mp hq).1
    haveI : NeZero q := ⟨by omega⟩
    have hq' := (Nat.cast_le.mpr (mem_Icc.mp hq).2).trans (Nat.floor_le hu.le)
    have hlog : log (q*((U-1)+3)) ≤ 4*log U := by
      have hp : 4*log U = log (U^4) := by rw [log_pow]; norm_num
      rw [hp]
      have hqR : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      apply log_le_log (mul_pos hqR (by linarith))
      have h₂ : U + 2 ≤ U^3 := by nlinarith [sq_nonneg U,mul_nonneg (by linarith : 0 ≤ U-1) (sq_nonneg U)]
      calc _ = (q:ℝ)*(U+2) := by ring
           _ ≤ U*(U+2) := mul_le_mul_of_nonneg_right hq' (by linarith)
           _ ≤ U*U^3 := by gcongr
           _ = _ := by ring
    have hχ := hper q χ (U-1) σ r (4*log U) K (by linarith) hσ hσr hr hrr hrL hlog hKC hK
    simpa [v,w,V,zeroWeight,NeZero.ne q] using hχ
  have bound : v * total U σ (U-1) ≤ w * (∑ q ∈ Icc 1 ⌊U⌋₊,
      ∑ χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, V q χ.val) := by
    simp only [total,mul_sum]
    exact sum_le_sum fun q hq => sum_le_sum fun χ _ => hchar q hq χ.val
  have hn' : 4*U^10≤exp ((K:ℝ)/(4*H)/r) := by simpa only [a,one_div_mul_eq_div,mul_comm (4*H)⁻¹ (K:ℝ)] using hN
  have hh := sieve hU hH hr hK hn' hM
  have small : 1+r*(4*log U) ≤ 8*(r*log U) := by linarith
  have hv : 0<v := by dsimp [v]; positivity
  apply (mul_le_mul_iff_right₀ hv).mp
  apply (bound.trans (mul_le_mul_of_nonneg_left hh hw)).trans
  have hc : A^(4*K) ≤ exp (C*K) := by
    calc _ = exp (((4*K:ℕ):ℝ)*log A) := by rw [exp_nat_mul,exp_log hA0]
         _ ≤ _ := by apply exp_le_exp.mpr; dsimp [C]; push_cast; nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  have inv : ((1/A)^(2*K))^2 * A^(4*K) = 1 := by
    rw [div_pow,one_pow,div_pow,one_pow,←pow_mul,show 2*K*2=4*K by omega]; field_simp
  dsimp only [w]
  calc C₂*(1+r*(4*log U)) * (10800/log U*K*(16*H*K/r)^2)
      ≤ C₂*(8*(r*log U)) * (10800/log U*K*(16*H*K/r)^2) := by gcongr
    _ = v*(345600*A^2*C₂*b^2*A^(4*K)*(K:ℝ)^3) := by
        calc _ = (86400*C₂*b^2*K^3/r)*1 := by dsimp [b]; field_simp; ring
             _ = _ := by rw [←inv]; dsimp [v]; field_simp; ring
    _ ≤ _ := by gcongr
end GreenPolynomialDetector

namespace GreenFamilyDetector
open Real
open scoped Classical Topology
theorem growing_box :
    ∃ A C η : ℝ, 0 < A ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ᶠ U : ℝ in atTop, ∀ σ : ℝ, 1-η ≤ σ → σ ≤ 1 →
        total U σ (U-1) ≤ C * U^(A*(1-σ)) := by
  obtain ⟨a,b,C,D,C₃,r₀,K₀,η,ha,hab,hC,hD,hC₃,hr₀,hη,H⟩ := GreenPolynomialDetector.family_param
  let E := C₃+|K₀|+4/a+1
  let B := C*(E+1)+3
  have habs := abs_nonneg K₀
  have hdiv : 0 < 4/a := by positivity
  have hE : 0 < E := by dsimp [E]; linarith
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨8*B,D*(E+1)^3*exp B,min 1 (min η (r₀/2)),by positivity,by positivity,
    by positivity,min_le_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop (max 4000 (exp (1/r₀)))] with U hU σ hσ hσ1
  have hu : 4000 ≤ U := (le_max_left _ _).trans hU
  have hU0 : 0 < U := by linarith
  have hU1 : 1 ≤ U := by linarith
  have hlog := log_le_log (exp_pos _) ((le_max_right _ _).trans hU)
  rw [log_exp] at hlog
  have hlog0 : 0 < log U := log_pos (by linarith)
  let L := 4*log U
  have hl : 0 < L := by dsimp [L]; positivity
  let r := max (2*(1-σ)) (1/L)
  have h₁ : 2*(1-σ) ≤ r := le_max_left _ _
  have h₂ : 1/L ≤ r := le_max_right _ _
  have hr : 0 < r := lt_of_lt_of_le (by positivity) h₂
  have hmin := (min_le_right 1 (min η (r₀/2))).trans (min_le_right _ _)
  have hηmin := (min_le_right 1 (min η (r₀/2))).trans (min_le_left _ _)
  have hrr : r ≤ r₀ := by
    apply max_le (by linarith)
    rw [div_le_comm₀ hl hr₀]
    dsimp [L]; linarith
  let x := r*L
  have hx : 1 ≤ x := (div_le_iff₀ hl).mp h₂
  have hx0 : 0 < x := by linarith
  have hxU : x ≤ 1+8*(1-σ)*log U := by
    rcases max_choice (2*(1-σ)) (1/L) with H | H
    · dsimp [x,r]; rw [H]; dsimp [L]; linarith
    · dsimp [x,r]; rw [H,one_div_mul_cancel hl.ne']
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-σ) hlog0.le]
  let K := ⌈E*x⌉₊
  have hk : E*x ≤ K := Nat.le_ceil _
  have hk' : (K:ℝ) ≤ (E+1)*x := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ E*x)
    dsimp [K]; nlinarith
  have hk₀ : K₀ ≤ K := by
    have he₀ : K₀ ≤ E := by dsimp [E]; linarith [le_abs_self K₀]
    exact he₀.trans ((le_mul_of_one_le_right hE.le hx).trans hk)
  have hCK : C₃*r*L ≤ K := by
    calc _ = C₃*x := by dsimp [x]; ring
         _ ≤ E*x := by gcongr; dsimp [E]; linarith
         _ ≤ _ := hk
  have hnt : 12*log U ≤ a*K/r := by
    apply (le_div_iff₀ hr).mpr
    have hh : (4/a)*x ≤ K := (mul_le_mul_of_nonneg_right
      (show 4/a ≤ E by dsimp [E]; linarith) hx0.le).trans hk
    have hhh := mul_le_mul_of_nonneg_left hh ha.le
    have eqn : a*((4/a)*x) = 16*log U*r := by dsimp [x,L]; field_simp; ring
    rw [eqn] at hhh
    nlinarith [mul_nonneg hlog0.le hr.le]
  have hn : 4*U^10 ≤ exp (a*K/r) := by
    calc _ ≤ U^2*U^10 := by gcongr; nlinarith
         _ = exp (12*log U) := by rw [show (12:ℝ)=(12:ℕ) by norm_num,exp_nat_mul,exp_log hU0]; ring
         _ ≤ _ := exp_le_exp.mpr hnt
  have hm : 1 ≤ b*K/r := by
    have e1 : a*K/r ≤ b*K/r := by gcongr
    have hh : 1 ≤ log U := by
      have hh := log_le_log (by norm_num : (0:ℝ) < 4) (by linarith : (4:ℝ) ≤ U)
      have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
      rw [h4] at hh
      linarith [log_two_gt_d9]
    linarith
  have z := H U σ r K (by linarith) (by linarith) h₁ hr hrr h₂ hCK hk₀ hn hm
  apply z.trans
  have hh : x ≤ exp x := by linarith [add_one_le_exp x]
  calc D*exp (C*K)*(K:ℝ)^3 ≤ D*exp (C*((E+1)*x))*((E+1)*exp x)^3 := by
           gcongr
           exact hk'.trans (by gcongr)
       _ = D*(E+1)^3*exp (B*x) := by
           rw [show B*x = C*((E+1)*x)+x+x+x by dsimp [B]; ring]
           simp only [Real.exp_add]; ring
       _ ≤ D*(E+1)^3*exp (B*(1+8*(1-σ)*log U)) := by gcongr
       _ = _ := by
           rw [rpow_def_of_pos hU0,← mul_assoc, mul_assoc _ (Real.exp B),← Real.exp_add]
           congr 2; ring
theorem grand_log_free :
    ∃ A C η : ℝ, 0 < A ∧ 0 < C ∧ 0 < η ∧
      ∀ᶠ T : ℝ in atTop, ∀ σ : ℝ, 1-η ≤ σ → σ ≤ 1 →
        total T σ T ≤ C * T^(A*(1-σ)) := by
  obtain ⟨A,C,η,hA,hC,hη,hη1,H⟩ := growing_box
  refine ⟨A,C*2^A,η,hA,by positivity,hη,?_⟩
  have ht : Tendsto (fun T : ℝ => T+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [ht.eventually H,eventually_ge_atTop (1:ℝ)] with T hT hT1 σ hσ hσ1
  have h := hT σ hσ hσ1
  rw [add_sub_cancel_right] at h
  have hinj : total T σ T ≤ total (T+1) σ T := by
    apply sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono (by linarith)))
    intro q _ _
    apply sum_nonneg
    intro χ _
    dsimp [zeroWeight]
    split_ifs
    · rfl
    · exact finsum_nonneg fun z => finsum_nonneg fun _ => Nat.cast_nonneg _
  have hs : 0 ≤ A*(1-σ) := by positivity
  calc _ ≤ _ := hinj.trans h
       _ ≤ C*(2*T)^(A*(1-σ)) := by gcongr <;> linarith
       _ ≤ _ := by
           rw [mul_rpow (by norm_num) (by linarith)]
           have : (2:ℝ)^(A*(1-σ)) ≤ 2^A := by
             apply rpow_le_rpow_of_exponent_le (by norm_num)
             nlinarith [mul_nonneg hA.le (by linarith : 0 ≤ σ)]
           rw [← mul_assoc]; gcongr
end GreenFamilyDetector

namespace GreenDensity
open Real
theorem weighted_zero_mass {A C lam c ε : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ {ι : Type*} (s : Finset ι) (m : ι → ℕ) (v : ι → ℝ) (y : ℝ), 0 < y →
      (∀ t, (∑ i ∈ s.filter (fun i => v i ≤ t), (m i:ℝ)) ≤ C * exp (A*t)) →
      (∀ i ∈ s, lam ≤ v i ∧ c * log (c/y) ≤ v i) →
      (∑ i ∈ s, m i * exp (-B*v i)) ≤ ε*y := by
  classical
  let K := |A|+1
  let D := max 0 (log (C*K/(ε*c))/lam)
  have hK : 0<K := by dsimp [K]; positivity
  have hD : 0≤D := le_max_left .. 
  have hDL : log (C*K/(ε*c))≤D*lam := (div_le_iff₀ hlam).mp (le_max_right ..)
  refine ⟨K+(1/c+D),?_⟩
  intro ι s m v y hy hn hv
  have V := layer s (fun i ↦ (m i:ℝ)) v (a:=0) (fun t ↦ exp (-K*t)) (fun t ↦ C*exp (-t))
    (fun i hi ↦ hlam.le.trans (hv i hi).1) (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hK) _)
    ((integrableOn_exp_neg_Ioi _).const_mul C) (by
      intro t ht
      have sub : s.filter (fun i ↦ v i<t) ⊆ s.filter (fun i ↦ v i≤t) :=
        fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩
      apply (mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ ↦ by positivity)).trans (hn t)) (exp_pos _).le).trans
      rw [mul_assoc,←exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
        dsimp [K]; nlinarith [mul_le_mul_of_nonneg_right (le_abs_self A) ht.le])) hC.le)
  simp_rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hK),neg_div_neg_eq,←mul_div_assoc,←sum_div] at V
  rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one] at V
  have total := (div_le_iff₀ hK).mp V
  have point (i) (hi : i∈s) : exp (-(K+(1/c+D))*v i) ≤ exp (-K*v i)/(C*K/(ε*y)) := by
    rw [show -(K+(1/c+D))*v i= -K*v i-(1/c+D)*v i by ring,exp_sub]
    apply div_le_div_of_nonneg_left (exp_pos _).le (by positivity)
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [show C*K/(ε*y)=(c/y)*(C*K/(ε*c)) by field_simp, log_mul (by positivity : c/y≠0) (by positivity : C*K/(ε*c)≠0)]
    have hm := (le_div_iff₀ hc).mpr (by simpa [mul_comm] using (hv i hi).2)
    rw [add_mul,one_div_mul_eq_div]
    exact add_le_add hm (hDL.trans (mul_le_mul_of_nonneg_left (hv i hi).1 hD))
  calc _ ≤ ∑ i∈s, (m i:ℝ)* (exp (-K*v i)/(C*K/(ε*y))) :=
        sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (point i hi) (Nat.cast_nonneg _)
       _ ≤ _ := by simp_rw [←mul_div_assoc,←sum_div]; rw [div_le_iff₀ (by positivity),show ε*y*(C*K/(ε*y))=C*K by field_simp]; exact total
end GreenDensity

namespace GreenFamilyDetector
open Real GlobalTheory.Lin
open scoped Classical
abbrev ZeroLabel := Σ q : ℕ, Σ _ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive}, ℂ
private def roots {q : ℕ} (χ : DirichletCharacter ℂ q) (σ T : ℝ) (hσ : 0 < σ) : Finset ℂ :=
  if h : q=0 then ∅ else
    have : NeZero q := ⟨h⟩
    (finite_zerosBox χ T hσ).toFinset
def zeroLabels (Q σ T : ℝ) (hσ : 0 < σ) : Finset ZeroLabel :=
  (Icc 1 ⌊Q⌋₊).sigma (fun q => univ.sigma (fun χ : {χ : DirichletCharacter ℂ q // χ.IsPrimitive} =>
    roots χ.val σ T hσ))
def multiplicity (a : ZeroLabel) : ℕ :=
  if h : a.1=0 then 0 else
    have : NeZero a.1 := ⟨h⟩
    ord a.2.1.val a.2.2
def realPart (a : ZeroLabel) : ℝ := a.2.2.re
theorem total_as_sum (Q σ T : ℝ) (hσ : 0 < σ) :
    total Q σ T = ∑ a ∈ zeroLabels Q σ T hσ, (multiplicity a:ℝ) := by
  simp only [total, zeroLabels, sum_sigma]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro χ _
  have hn : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
  have : NeZero q := ⟨hn⟩
  simp only [zeroWeight, roots, multiplicity, dif_neg hn]
  exact finsum_mem_eq_finite_toFinset_sum _ (finite_zerosBox χ.val T hσ)
theorem label_filter {Q σ s T : ℝ} (hσ : 0 < σ) (hs : σ ≤ s) :
    (zeroLabels Q σ T hσ).filter (fun a => s ≤ realPart a) = zeroLabels Q s T (hσ.trans_le hs) := by
  apply ext
  rintro ⟨q,χ,ρ⟩
  rw [mem_filter]
  by_cases hq : q=0
  · simp [zeroLabels,roots,hq]
  have : NeZero q := ⟨hq⟩
  simp only [zeroLabels, mem_sigma, mem_univ, true_and, roots, dif_neg hq,
    Set.Finite.mem_toFinset, zerosBox, Set.mem_ofPred_eq, realPart]
  constructor
  · rintro ⟨⟨hq,_,hr⟩,hsr⟩
    exact ⟨hq,hsr,hr⟩
  · rintro ⟨hq,hsr,hr⟩
    exact ⟨⟨hq,hs.trans hsr,hr⟩,hsr⟩
theorem label_range {Q σ T : ℝ} {hσ : 0 < σ} {a : ZeroLabel} (ha : a ∈ zeroLabels Q σ T hσ) :
    σ ≤ realPart a ∧ realPart a < 1 := by
  obtain ⟨q,χ,ρ⟩ := a
  have hn : 1 ≤ q := (mem_Icc.mp (mem_sigma.mp ha).1).1
  have hq : q ≠ 0 := by omega
  have : NeZero q := ⟨hq⟩
  have h := (mem_sigma.mp (mem_sigma.mp ha).2).2
  simp only [roots,dif_neg hq,Set.Finite.mem_toFinset] at h
  exact ⟨h.1,h.2.1⟩
theorem labels_mono {T U σ : ℝ} (h : U≤T) (hσ : 0<σ) :
    zeroLabels U σ U hσ ⊆ zeroLabels T σ T hσ := by
  rintro ⟨q,χ,ρ⟩ ha
  have hq : 1≤q ∧ q≤⌊U⌋₊ := mem_Icc.mp (mem_sigma.mp ha).1
  have hn : q≠0 := by omega
  let : NeZero q := ⟨hn⟩
  simp only [zeroLabels,mem_sigma,mem_univ,true_and,roots,dif_neg hn,Set.Finite.mem_toFinset,
    zerosBox,Set.mem_ofPred_eq] at ha ⊢
  exact ⟨mem_Icc.mpr ⟨hq.1,hq.2.trans (Nat.floor_le_floor h)⟩,ha.2.1,ha.2.2.1,
    ha.2.2.2.1.trans h,ha.2.2.2.2⟩
section
variable {T σ : ℝ} {hσ : 0 < σ} {a : ZeroLabel}
include T σ hσ a
theorem label_level (ha : a ∈ zeroLabels T σ T hσ) :
    1 ≤ a.1 ∧ a.1 ≤ ⌊T⌋₊ := mem_Icc.mp (mem_sigma.mp ha).1
theorem label_zero [NeZero a.1]
    (ha : a ∈ zeroLabels T σ T hσ) :
    |a.2.2.im| ≤ T ∧ LFunction a.2.1.val a.2.2 = 0 := by
  have h := (mem_sigma.mp (mem_sigma.mp ha).2).2
  simp only [roots,dif_neg (NeZero.ne a.1),Set.Finite.mem_toFinset] at h
  exact h.2.2
end
def defect (T : ℝ) (a : ZeroLabel) := (1-realPart a)*log T
theorem count_defects {T σ A C : ℝ} (hT : 1 < T) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hn : ∀ s, σ ≤ s → s ≤ 1 → total T s T ≤ C*T^(A*(1-s)))
    (S : Finset ZeroLabel) (hS : S ⊆ zeroLabels T σ T hσ) (t : ℝ) :
    ∑ a ∈ S.filter (fun a => defect T a ≤ t), (multiplicity a:ℝ) ≤ C*exp (A*t) := by
  have hL := log_pos hT
  by_cases ht : 0 ≤ t
  · let s := max σ (1-t/log T)
    have hs : σ ≤ s := le_max_left .. 
    have hs1 : s ≤ 1 := max_le hσ1 (sub_le_self _ (div_nonneg ht hL.le))
    have subset : S.filter (fun a => defect T a ≤ t) ⊆ zeroLabels T s T (hσ.trans_le hs) := by
      rw [← label_filter hσ hs]
      intro a ha
      obtain ⟨hm,hv⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hS hm, max_le (label_range (hS hm)).1 ?_⟩
      have he := (le_div_iff₀ hL).mpr hv
      linarith
    apply (sum_le_sum_of_subset_of_nonneg subset (fun a _ _ => Nat.cast_nonneg _)).trans
    rw [← total_as_sum]
    apply (hn s hs hs1).trans
    rw [rpow_def_of_pos (by linarith : 0 < T)]
    apply mul_le_mul_of_nonneg_left _ hC
    apply exp_le_exp.mpr
    have he : (1-s)*log T ≤ t := by
      apply (le_div_iff₀ hL).mp
      have : 1-t/log T ≤ s := le_max_right .. 
      linarith
    nlinarith [mul_le_mul_of_nonneg_left he hA]
  · have he : S.filter (fun a => defect T a ≤ t) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨hm,hv⟩ := mem_filter.mp ha
      exact ht ((mul_pos (sub_pos.mpr (label_range (hS hm)).2) hL).le.trans hv)
    rw [he,sum_empty]
    positivity
theorem spectral_mass {lam c ε : ℝ} (hlam : 0 < lam) (hc : 0 < c) (hε : 0 < ε) :
    ∃ σ B : ℝ, ∃ hσ : 0 < σ, 1/2 ≤ σ ∧ σ < 1 ∧
      ∀ᶠ T : ℝ in atTop, ∀ S ⊆ zeroLabels T σ T hσ, ∀ y : ℝ, 0 < y →
      (∀ a ∈ S, lam ≤ defect T a ∧ c * log (c/y) ≤ defect T a) →
      ∑ a ∈ S, (multiplicity a:ℝ)*exp (-B * defect T a) ≤ ε*y := by
  obtain ⟨A,C,η,hA,hC,hη,H⟩ := grand_log_free
  let σ := max (1/2:ℝ) (1-η)
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (le_max_left ..)
  have hσ1 : σ < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨B,hB⟩ := GreenDensity.weighted_zero_mass (A:=A) hC hlam hc hε
  refine ⟨σ,B,hσ,le_max_left ..,hσ1,?_⟩
  filter_upwards [H, eventually_gt_atTop (1:ℝ)] with T hT hT1
  intro S hS y hy hrep
  exact hB S multiplicity (defect T) y hy (count_defects hT1 hσ hσ1.le hA.le hC.le
    (fun s hs => hT s ((le_max_right ..).trans hs)) S hS) hrep
end GreenFamilyDetector

namespace GreenProjectedInverse
open Set Complex GreenFamilyDetector
theorem root_phase (z : ℂ) {x : ℝ} (hx : 0 < x) :
    (decay (1-z.re) x:ℂ)*GreenMellin.oscillation z.im 0 x = (x:ℂ)^(z-1) := by
  rw [decay,Real.rpow_def_of_pos hx,ofReal_exp,GreenMellin.oscillation,←Complex.exp_add,
    cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),←ofReal_log hx.le]
  congr 1
  conv_rhs => rw [←re_add_im z]
  push_cast
  ring
def lifted {M : ℕ} (a : ZeroLabel) (hd : a.1∣M) : DirichletCharacter ℂ M :=
  changeLevel hd a.2.1.val
def rootWeight (T : ℝ) (a : ZeroLabel) : ℂ := (multiplicity a:ℂ)*GreenRamp.zeroMultiplier T a.2.2
section
variable (T : ℝ) {M : ℕ} {X : ℝ}
section
variable (hX : 1<X) (a : ZeroLabel) (hd : a.1∣M) (ha : realPart a ≤ 1)
include hX a hd ha
def rootAtom :
    ℂ × Atom M X :=
  (-rootWeight T a*(decay (1-realPart a) X:ℂ),
   ⟨(lifted a hd)⁻¹,a.2.2.im,zeroEnvelope hX (sub_nonneg.mpr ha)⟩)
theorem root_mass :
    ‖(rootAtom T hX a hd ha).1‖ = ‖rootWeight T a‖*decay (1-realPart a) X := by
  have hp : 0 < decay (1-realPart a) X := Real.rpow_pos_of_pos (zero_lt_one.trans hX) _
  simp [rootAtom,norm_mul,Real.norm_of_nonneg hp.le]
theorem root_value
    {x : ℝ} (hx : 0<x) (u : (ZMod M)ˣ) :
    (rootAtom T hX a hd ha).1 * Atom.value x u (rootAtom T hX a hd ha).2 =
      -rootWeight T a*(lifted a hd) ((u:ZMod M)⁻¹)*(x:ℂ)^(a.2.2-1) := by
  have hp : (decay (1-realPart a) X:ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos (zero_lt_one.trans hX) (-(1-realPart a))).ne'
  rw [←root_phase _ hx]
  simp only [rootAtom,Atom.value,zeroEnvelope_val hX _ hx,Complex.ofReal_div,GreenFamilyDetector.realPart,MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
  change (decay (1-a.2.2.re) X:ℂ) ≠ 0 at hp
  field_simp
end
section
variable (hX : 1<X) (S : Finset ZeroLabel) (hd : ∀ a∈S, a.1∣M) (hr : ∀ a∈S, realPart a ≤ 1)
include hX S hd hr
def rootSeries : Series (Atom M X) :=
  S.attach.toList.map fun (a : ↥S) => rootAtom T hX a.val (hd a a.property) (hr a a.property)
theorem rootSeries_mass :
    mass (rootSeries T hX S hd hr) = ∑ a∈S,‖rootWeight T a‖*decay (1-realPart a) X := by
  simp only [mass,rootSeries,List.map_map,Function.comp_def,sum_map_toList,root_mass]
  exact sum_attach S (fun a => ‖rootWeight T a‖*decay (1-realPart a) X)
theorem rootSeries_value {x : ℝ} (hx : 0<x) (u : (ZMod M)ˣ) :
    eval (Atom.value x u) (rootSeries T hX S hd hr) = ∑ a∈S.attach,
      -rootWeight T a.val*(lifted a.val (hd a a.property)) ((u:ZMod M)⁻¹)*(x:ℂ)^(a.val.2.2-1) := by
  simp only [eval,rootSeries,List.map_map,Function.comp_def,sum_map_toList,root_value _ _ _ _ _ hx]
end
end
theorem rootSeries_budget {M : ℕ} {X T B : ℝ} (hX : 1<X) (hT : 0<T) (hx : T^B ≤ X)
    (S : Finset ZeroLabel) (hd : ∀ a∈S, a.1∣M) (hr : ∀ a∈S, realPart a ≤ 1) (hl : ∀ a∈S, 0≤realPart a) :
    mass (rootSeries T hX S hd hr) ≤ ∑ a∈S,(multiplicity a:ℝ)*Real.exp (-B * defect T a) := by
  rw [rootSeries_mass]
  apply sum_le_sum; intro a ha
  apply mul_le_mul ?_ ?_ (Real.rpow_nonneg (zero_lt_one.trans hX).le _) (Nat.cast_nonneg _)
  · simpa [rootWeight,norm_mul] using mul_le_mul_of_nonneg_left
      (GreenRamp.zeroMultiplier_norm (T:=T) (hl a ha)) (Nat.cast_nonneg (α:=ℝ) (multiplicity a))
  calc decay (1-realPart a) X ≤ (T^B)^(-(1-realPart a)) :=
         Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT B) hx (by linarith [hr a ha])
       _ = _ := by rw [←Real.rpow_mul hT.le,Real.rpow_def_of_pos hT]; unfold defect; congr 1; ring
end GreenProjectedInverse
