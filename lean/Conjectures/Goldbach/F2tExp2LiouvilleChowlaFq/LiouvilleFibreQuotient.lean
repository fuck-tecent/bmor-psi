import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleMaskedPeriod

/-
The squarefull-divisor monotonicity argument below generalises the argument for tdualModK
in Char2Chowla.Part29bTDualSubBoxAndCRT, released under the Apache 2.0 license.
-/

namespace LiouvilleFibreQuotient

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C
open LiouvilleDilatedGauge LiouvilleMaskedPeriod
open scoped Classical

variable {K : Type*} [Field K]

theorem mult_le_of_dvd {m M P : K[X]} (hM : M ≠ 0) (hmM : m ∣ M)
    (hPm : P.Monic) (hPr : Prime P) : multK m P ≤ multK M P :=
  (pow_dvd_iff_multK_le hPm hPr hM _).mp
    (((pow_dvd_iff_multK_le hPm hPr (ne_zero_of_dvd_ne_zero hM hmM) _).mpr le_rfl).trans hmM)

theorem mult_eq_of_not_dvd {m d P : K[X]} (hM : d*m ≠ 0) (hPd : ¬P ∣ d)
    (hPm : P.Monic) (hPr : Prime P) : multK m P = multK (d*m) P := by
  have hm := right_ne_zero_of_mul hM
  apply le_antisymm (mult_le_of_dvd hM (dvd_mul_left _ _) hPm hPr)
  have hc := (hPr.irreducible.coprime_iff_not_dvd.mpr hPd).pow_left (m := multK (d*m) P)
  exact (pow_dvd_iff_multK_le hPm hPr hm _).mp
    (hc.dvd_of_dvd_mul_left ((pow_dvd_iff_multK_le hPm hPr hM _).mpr le_rfl))

/-- Division can remove squarefull contributions but cannot introduce new ones. -/
theorem sqfullPart_dvd_of_dvd {m M : K[X]} (hM : M ≠ 0) (hmM : m ∣ M) :
    sqfullPartK m ∣ sqfullPartK M := by
  let S (a : K[X]) := (irredSuppK a).filter (fun P => 2 ≤ multK a P)
  have hsub : S m ⊆ S M := by
    intro P hP
    obtain ⟨hmem, h2⟩ := mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hmem
    have hPr := prime_of_mem_irredSuppK hmem
    have hle := mult_le_of_dvd hM hmM hPm hPr
    exact mem_filter.mpr ⟨(mem_irredSuppK_iff hM).mpr
      ⟨hPm,hPr.irreducible, (dvd_iff_multK_pos hPm hPr hM).mpr (by omega)⟩, by omega⟩
  calc
    ∏ P ∈ S m, P ^ multK m P ∣ ∏ P ∈ S m, P ^ multK M P :=
      prod_dvd_prod_of_dvd _ _ (fun P hP => pow_dvd_pow P (mult_le_of_dvd hM hmM
        (monic_of_mem_irredSuppK (mem_filter.mp hP).1) (prime_of_mem_irredSuppK (mem_filter.mp hP).1)))
    _ ∣ ∏ P ∈ S M, P ^ multK M P := prod_dvd_prod_of_subset _ _ _ hsub

theorem mem_good_support_iff {m d P : K[X]} (hM : d*m ≠ 0) (hPd : ¬P ∣ d) :
    P ∈ irredSuppK (sqfreePartK m) ↔ P ∈ irredSuppK (sqfreePartK (d*m)) := by
  have hm := right_ne_zero_of_mul hM
  rw [mem_irredSuppK_sqfreePartK, mem_irredSuppK_sqfreePartK]
  constructor
  · rintro ⟨h,hmul⟩
    have hPm := monic_of_mem_irredSuppK h
    have hPr := prime_of_mem_irredSuppK h
    have heq := mult_eq_of_not_dvd hM hPd hPm hPr
    exact ⟨(mem_irredSuppK_iff hM).mpr ⟨hPm, hPr.irreducible,
      (dvd_iff_multK_pos hPm hPr hM).mpr (by omega)⟩, by omega⟩
  · rintro ⟨h,hmul⟩
    have hPm := monic_of_mem_irredSuppK h
    have hPr := prime_of_mem_irredSuppK h
    have heq := mult_eq_of_not_dvd hM hPd hPm hPr
    exact ⟨(mem_irredSuppK_iff hm).mpr ⟨hPm, hPr.irreducible,
      (dvd_iff_multK_pos hPm hPr hm).mpr (by omega)⟩, by omega⟩

noncomputable def good (M R : K[X]) : Finset K[X] := (irredSuppK (sqfreePartK M)).filter (fun P => ¬P ∣ R)
noncomputable def bad (M R : K[X]) : Finset K[X] := (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R)

theorem good_eq (m d R : K[X]) (hM : d*m ≠ 0) (hdR : d ∣ R) : good m R = good (d*m) R := by
  ext P
  simp only [good, mem_filter]
  by_cases hPR : P ∣ R
  · simp [hPR]
  · simpa [hPR] using mem_good_support_iff hM (fun hPd => hPR (hPd.trans hdR))

variable [Fintype K] [CharP K 2]

noncomputable def badFactors (M R : K[X]) (x : K[X] × K[X]) : ℤ :=
  chiSingleHcanK M 0 x * ∏ P ∈ bad M R, chiMultiPK M {0} P x

theorem badFactors_periodic {M R : K[X]} (hH : sqfullPartK M ∣ R) :
    periodic R (badFactors M R) := by
  intro x a b
  unfold badFactors
  rw [chiSingleHcan_periodic hH (0 : K[X]) x a b]
  congr 1
  apply prod_congr rfl
  intro P hP
  exact chiMultiP_periodic (monic_of_mem_irredSuppK (mem_filter.mp hP).1)
    (mem_filter.mp hP).2 _ _ x a b

theorem abs_badFactors (M R : K[X]) (x : K[X] × K[X]) : |badFactors M R x| ≤ 1 := by
  unfold badFactors
  rw [abs_mul, Finset.abs_prod]
  have hprod := Finset.prod_le_prod₀ (s := bad M R) (fun P _ => abs_nonneg (chiMultiPK M {0} P x))
    (fun P _ => abs_chiMultiPK_le_one M {0} P x)
  simpa using mul_le_mul (abs_chiSingleHcanK_le_one M 0 x) hprod (by positivity) zero_le_one

noncomputable def maskedMu (M d u : K[X]) (x : K[X] × K[X]) : ℤ :=
  if d ∣ frobNormMapK x + u then muK (((frobNormMapK x + u) /ₘ d)^2 + X*M^2) else 0

theorem maskedMu_eq_factors {M d R u : K[X]} (hM : M.Monic) (hd : d.Monic) (hdR : d ∣ R)
    (x : K[X] × K[X]) (ε : ℤ)
    (hinf : let A := (frobNormMapK x + u) /ₘ d
      d ∣ frobNormMapK x + u → ∀ W, IsCoprime A M → M^2 ∣ A*W-1 →
      muK (A^2 + X*M^2) = ε * signZ2 (trK (phiDFK M A W))) :
    maskedMu M d u x =
      ε * quotientMask d u (badFactors M R) x *
      (∏ P ∈ good (d*M) R, chiMultiPK (d*M) {u} P x) *
      ∏ P ∈ good (d*M) R, dilQuadSign P (d*M) d u x := by
  let A := (frobNormMapK x + u) /ₘ d
  have hg := good_eq M d R (mul_ne_zero hd.ne_zero hM.ne_zero) hdR
  unfold maskedMu quotientMask
  by_cases hx : d ∣ frobNormMapK x + u
  · rw [ite_eq_left hx, ite_eq_left hx, ← hg]
    have hcrt := single_crt_split_of_sign_K (u := (0 : K[X])) hM (splitPairK A) ε (by
      simp only [frobNormMapK_splitPairK, add_zero]
      exact hinf hx)
    simp only [frobNormMapK_splitPairK, add_zero] at hcrt
    change muK (A^2+X*M^2) = _
    rw [hcrt, ← prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK M)) (fun P => P ∣ R)]
    change _ * (_ * ∏ P ∈ good M R, chiDilSingleP M d u P x) = _
    have hloc : (∏ P ∈ good M R, chiDilSingleP M d u P x) =
        (∏ P ∈ good M R, chiMultiPK (d*M) {u} P x) * ∏ P ∈ good M R, dilQuadSign P (d*M) d u x := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro P hP
      have hS := (mem_filter.mp hP).1
      have hi := irreducible_of_mem_irredSuppK hS
      have hpM := (mem_irredSuppK_iff hM.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hS).1
      exact chiDilSingleP_eq_undilated_mul_quad hi hd (fun h => (mem_filter.mp hP).2 (h.trans hdR)) hpM.2.2 hx
    rw [hloc]
    unfold badFactors bad good
    ring
  · rw [ite_eq_right hx, ite_eq_right hx]
    ring

/-- Without a coprimality or squarefree hypothesis on the varying argument. -/
theorem maskedMu_odd_eq_factors {M d R u : K[X]} (hM : M.Monic) (hd : d.Monic) (hdR : d ∣ R)
    (hm : 1 ≤ M.natDegree) (x : K[X] × K[X])
    (hA : ((frobNormMapK x + u) /ₘ d).natDegree ≤ M.natDegree) :
    maskedMu M d u x =
      oddInfSignK K M.natDegree * quotientMask d u (badFactors M R) x *
      (∏ P ∈ good (d*M) R, chiMultiPK (d*M) {u} P x) *
      ∏ P ∈ good (d*M) R, dilQuadSign P (d*M) d u x :=
  maskedMu_eq_factors hM hd hdR x _ (fun _ _ hcop hW => muK_frob_single_odd hm hA hM rfl hcop hW)

/-- The even fibre has the same product, with its sign at infinity fixed throughout
any subbox whose perturbation satisfies the usual Stickelberger degree inequality. -/
theorem maskedMu_even_eq_factors {M d R u Fbase δ : K[X]} {c : K}
    (hM : M.Monic) (hd : d.Monic) (hdR : d ∣ R) (hF : Fbase.Monic) (hc : c ≠ 0)
    (hm : M.natDegree < Fbase.natDegree) (hδ : Fbase.natDegree + δ.natDegree ≤ 2 * M.natDegree)
    (x : K[X] × K[X]) (hA : C c⁻¹ * (Fbase + δ) = (frobNormMapK x + u) /ₘ d) :
    maskedMu M d u x =
      evenInfSignK Fbase (C c * M) * quotientMask d u (badFactors M R) x *
      (∏ P ∈ good (d*M) R, chiMultiPK (d*M) {u} P x) *
      ∏ P ∈ good (d*M) R, dilQuadSign P (d*M) d u x := by
  apply maskedMu_eq_factors hM hd hdR
  dsimp only
  intro _ W hcop hW
  let A := (frobNormMapK x + u) /ₘ d
  have hCG : C c * A = Fbase+δ := by
    rw [show A = C c⁻¹ * (Fbase + δ) from hA.symm, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hcC : IsCoprime (C c) M := ⟨C c⁻¹, 0, by simp [← map_mul, inv_mul_cancel₀ hc]⟩
  have hcop' : IsCoprime (Fbase+δ) M := hCG ▸ hcC.mul_left hcop
  have hscale : (Fbase+δ)^2 + X*(C c * M)^2 = C (c^2) * (A^2+X*M^2) := by
    rw [← hCG, map_pow]; ring
  have hW' : M^2 ∣ C c⁻¹ * (Fbase+δ)*W-1 := by rw [hA]; exact hW
  have hmu := muK_frob_single_even hF rfl hc hM rfl rfl hm hδ hcop' hW'
  rw [hA, hscale, muK_C_mul (pow_ne_zero 2 hc)] at hmu
  exact hmu

end LiouvilleFibreQuotient
