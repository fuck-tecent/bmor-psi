import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part001
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.FourierKloostermanA
import Conjectures.Goldbach.HeathBrown1979AdditiveDivisor5over6.Completion
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

section
/- Adapted from the signed lattice expansion and orthogonality proof in
   SpectralLargeSieveAndDeshouillersIwaniec.FourierKloostermanA at 053b45c8b. -/
namespace DiAdditiveResearch.Signed
open DISoft.SR MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Conjectures.QuadraticPrimes.LpfBaselineMatrices
theorem signed_orthogonal (k : ℤ) (n : ℤ) :
    ∫ x in (0 : ℝ)..1, cuspHorizontalPhase ((k : ℝ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) = if k = n then 1 else 0 := by
  have hpt : ∀ x : ℝ, cuspHorizontalPhase ((k : ℝ) * x) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) =
      Complex.exp ((2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ)) * x) := by
    intro x
    unfold cuspHorizontalPhase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  split_ifs with h
  · rw [h, sub_self]
    simp
  · have hj : ((k - n : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr h
    have hc : 2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) hj
      exact_mod_cast Real.pi_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * ((k - n : ℤ) : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one, ← Complex.exp_int_mul_two_pi_mul_I (k - n)]
      congr 1
      ring
    simp only [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

theorem signed_norm (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * n * x))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

noncomputable def signedTerm (m : ℕ) (n : ℤ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) (x : ℝ) : ℂ :=
  fkCoef m s y i * (cuspHorizontalPhase ((i.2 : ℝ) * x / ((1 : ℕ) : ℝ)) *
    Complex.exp (-(2 * Real.pi * Complex.I * n * x)))

theorem continuous_signedTerm (m : ℕ) (n : ℤ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) :
    Continuous (signedTerm m n s y i) := by
  unfold signedTerm cuspHorizontalPhase
  fun_prop

theorem norm_signedTerm (m : ℕ) (n : ℤ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) (x : ℝ) :
    ‖signedTerm m n s y i x‖ = ‖fkCoef m s y i‖ := by
  unfold signedTerm
  rw [norm_mul, norm_mul, cusp_horizontal_phase_norm, signed_norm, mul_one, mul_one]

theorem integral_signedTerm (m : ℕ) (n : ℤ) (s : ℂ) (y : ℝ) (i : ℕ × ℤ) :
    ∫ x in (0 : ℝ)..1, signedTerm m n s y i x = fkCoef m s y i * if i.2 = (n : ℤ) then 1 else 0 := by
  unfold signedTerm
  rw [intervalIntegral.integral_const_mul]
  congr 1
  simp only [Nat.cast_one, div_one]
  exact signed_orthogonal i.2 n

theorem negative_frequency_rows {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : n < 0)
    {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, poinc m s (upperHalfPlaneAt (x,y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x))) =
        ∑' c : ℕ, fkCoef m s y (c,n) := by
  obtain ⟨a, ha, ha1, hay⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ y :=
    ⟨min y 1, lt_min hy one_pos, min_le_right _ _, min_le_left _ _⟩
  have hκ : 0 < 2 * Real.pi * (m : ℝ) := two_pi_m_pos hm
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hsumK := fk_summable_norm_kcoef hm hs hy
  -- the library expansion on the line of height y
  have hexp : ∀ x : ℝ, poinc m s (upperHalfPlaneAt (x, y)) =
      ((1 : ℕ) : ℂ)⁻¹ * (∑' i : ℕ × ℤ, fkCoef m s y i *
          cuspHorizontalPhase ((i.2 : ℝ) * x / ((1 : ℕ) : ℝ))) +
        1 * (((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
          cuspHorizontalPhase (((m : ℤ) : ℝ) * x)) := by
    intro x
    have hz : a ≤ (upperHalfPlaneAt (x, y)).im := by
      rw [upperHalfPlaneAt_im (p := (x, y)) hy]; exact hay
    have h := gamma0_poincare_seed_fourier_eq 1 1 (m : ℤ) hm0 hκ ha hs (upperHalfPlaneAt (x, y)) hz
    have e11 : (1 : SL2Z) 1 1 = 1 := by simp
    have e10 : (1 : SL2Z) 1 0 = 0 := by simp
    simp only [one_smul] at h
    rw [e11, e10, if_pos (dvd_zero _), xy_upperHalfPlaneAt (p := (x, y)) hy] at h
    have hp : poinc m s (upperHalfPlaneAt (x, y)) = ∑' r : CosetIdx,
        dampedPoincareSeed (m : ℤ) (2 * Real.pi * m) s (r.out⁻¹ • upperHalfPlaneAt (x, y)) := rfl
    rw [hp, h]
    unfold expandedCuspWeight dampedCuspZeroRow
    dsimp only
    rw [max_eq_right hay]
    simp only [fk_summand_eq]
  have hpt : ∀ x : ℝ, poinc m s (upperHalfPlaneAt (x, y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x)) =
      (∑' i : ℕ × ℤ, signedTerm m n s y i x) +
        ((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
          (cuspHorizontalPhase (((m : ℤ) : ℝ) * x) *
            Complex.exp (-(2 * Real.pi * Complex.I * n * x))) := by
    intro x
    rw [hexp x]
    unfold signedTerm
    simp only [Nat.cast_one, inv_one, one_mul, div_one, add_mul]
    rw [← tsum_mul_right]
    refine congrArg₂ (· + ·) (tsum_congr fun i => ?_) ?_
    · ring
    · ring
  have hInt1 : IntervalIntegrable (fun x => ∑' i : ℕ × ℤ, signedTerm m n s y i x) volume 0 1 :=
    (continuous_tsum (fun i => continuous_signedTerm m n s y i) hsumK
      (fun i x => (norm_signedTerm m n s y i x).le)).intervalIntegrable 0 1
  have hInt2 : IntervalIntegrable (fun x : ℝ =>
      ((y : ℂ) ^ s * ((Real.exp (-(2 * Real.pi * (m : ℝ)) * y) : ℝ) : ℂ)) *
        (cuspHorizontalPhase (((m : ℤ) : ℝ) * x) *
          Complex.exp (-(2 * Real.pi * Complex.I * n * x)))) volume 0 1 :=
    (continuous_const.mul ((fk_continuous_phase _).mul (by fun_prop))).intervalIntegrable 0 1
  have hex : ∫ x in (0 : ℝ)..1, ∑' i : ℕ × ℤ, signedTerm m n s y i x =
      ∑' i : ℕ × ℤ, ∫ x in (0 : ℝ)..1, signedTerm m n s y i x := by
    simp only [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_tsum_of_summable_integral_norm (fun i => ?_) ?_).symm
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        ((continuous_signedTerm m n s y i).intervalIntegrable 0 1)
    · have hn1 : ∀ i : ℕ × ℤ, ∫ x in Set.Ioc (0 : ℝ) 1, ‖signedTerm m n s y i x‖ = ‖fkCoef m s y i‖ := by
        intro i
        simp_rw [norm_signedTerm]
        simp
      simp_rw [hn1]
      exact hsumK
  have hinj : Function.Injective (fun c : ℕ => ((c, n) : ℕ × ℤ)) :=
    fun a b h => (Prod.mk.inj h).1
  have hsupp : Function.support (fun i : ℕ × ℤ => fkCoef m s y i * if i.2 = n then 1 else 0)
      ⊆ Set.range (fun c : ℕ => ((c, n) : ℕ × ℤ)) := by
    intro i hi
    by_cases h2 : i.2 = n
    · exact ⟨i.1, Prod.ext rfl h2.symm⟩
    · exact (hi (by simp [h2])).elim
  have hre : ∑' i : ℕ × ℤ, fkCoef m s y i * (if i.2 = n then 1 else 0) =
      ∑' c : ℕ, fkCoef m s y (c, n) := by
    rw [← hinj.tsum_eq hsupp]
    simp
  rw [intervalIntegral.integral_congr (fun x _ => hpt x), intervalIntegral.integral_add hInt1 hInt2,
    intervalIntegral.integral_const_mul, signed_orthogonal, hex]
  simp_rw [integral_signedTerm]
  rw [hre]
  have hz : (m : ℤ) ≠ n := by omega
  simp [hz]


theorem signed_cusp (c : ℕ) [NeZero c] (m n : ℤ) :
    cusp_primitive_coefficient c 1 1 0 m n = signedKl c m n := by
  have hsub : ∀ a b : ZMod 1, a = b := fun a b => @Subsingleton.elim _ (ZMod.subsingleton_iff.mpr rfl) a b
  unfold cusp_primitive_coefficient signedKl
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_eq_single (0 : ZMod 1) (fun j _ hj => absurd (hsub j 0) hj)
    (fun h => absurd (Finset.mem_univ _) h)]
  dsimp only
  rw [if_pos (hsub _ _), one_mul]
  unfold cuspHorizontalPhase DISoft.klPsi
  congr 1
  simp only [ZMod.val_zero]
  push_cast
  ring
theorem signed_kcoef_eq (m : ℕ) (n : ℤ) (s : ℂ) (y : ℝ) (c : ℕ) :
    fkCoef m s y (c, (n : ℤ)) = signedKl (c+1) (m:ℤ) n * ((c + 1 : ℕ) : ℂ) ^ (-2 * s) * (y : ℂ) ^ (1 - s) *
      𝓕 (fkProf s (m / (((c + 1 : ℕ) : ℝ) ^ 2 * y))) (n * y) := by
  unfold fkCoef
  dsimp only
  rw [signed_cusp]
  have e1 : 2 * Real.pi * (m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y) =
      2 * Real.pi * ((m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y)) := by ring
  have e2 : 2 * Real.pi * (((m : ℤ)) : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y) =
      2 * Real.pi * ((m : ℝ) / (((c + 1 : ℕ) : ℝ) ^ 2 * y)) := by push_cast; ring
  have e3 : (((n : ℤ)) : ℝ) * y / ((1 : ℕ) : ℝ) = (n : ℝ) * y := by push_cast; ring
  rw [e1, e2, e3, show dampedHorocycleProfile _ _ s = fkProf s _ from
    funext (fk_dampedHorocycleProfile_eq _ s)]

/-- The negative Fourier coefficient has only the Kloosterman series contribution. -/
theorem negative_frequency_kloosterman {m : ℕ} (hm : 1 ≤ m) {n : ℤ} (hn : n < 0)
    {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..1, poinc m s (upperHalfPlaneAt (x,y)) *
      Complex.exp (-(2 * Real.pi * Complex.I * n * x))) =
      ∑' c : ℕ, signedKl (c+1) (m:ℤ) n * ((c+1:ℕ):ℂ)^(-2*s) * (y:ℂ)^(1-s) *
        𝓕 (fkProf s (m / (((c+1:ℕ):ℝ)^2*y))) (n*y) := by
  rw [negative_frequency_rows hm hn hs hy]
  simp only [signed_kcoef_eq]

end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open DISoft.SR MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal FourierTransform
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-- Conjugation of the test function extracts the negative Fourier mode. -/
theorem conj_fcoef_conj (n : ℕ) (u : ℍ → ℂ) (y : ℝ) :
    conj (fcoef n (fun z => conj (u z)) y) =
      ∫ x in (0 : ℝ)..1, u (upperHalfPlaneAt (x,y)) *
        Complex.exp (-(2 * Real.pi * Complex.I * (-(n:ℤ)) * x)) := by
  unfold fcoef
  simp only [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul,
    ← Complex.exp_conj, map_neg, map_natCast, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
    Int.cast_neg, Int.cast_natCast, conj_conj]
  congr 2 <;> ring

/-- Pairing a conjugated Poincare series against the ordinary positive series
unfolds to the negative-frequency Kloosterman expansion. -/
theorem opposite_pairing_rows {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ⟪toL2 (fun z => conj (poinc m s z)), PL2 n (s+2)⟫_ℂ =
      ∫ y in Set.Ioi (0 : ℝ), (y:ℂ)^s * (Real.exp (-2*Real.pi*n*y) : ℂ) *
        ∑' c : ℕ, fkCoef m s y (c, -(n:ℤ)) := by
  have hs2 : 1 < (s+2).re := by simp; linarith
  obtain ⟨B, hB⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re) hs
  have h := inner_toL2_PL2 hn hs2
    (Complex.continuous_conj.comp_stronglyMeasurable (stronglyMeasurable_poinc hm hs))
    (show IsModInv (fun z => conj (poinc m s z)) from
      fun g z => congrArg conj (poinc_isModInv m s g z))
    (fun z => (Complex.norm_conj _).le.trans (hB s le_rfl le_rfl z).1)
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
  rw [add_sub_cancel_right, conj_fcoef_conj]
  apply congrArg ((y:ℂ)^s * (Real.exp (-2*Real.pi*n*y):ℂ) * ·)
  simpa only [Int.cast_neg, Int.cast_natCast] using
    (negative_frequency_rows hm (by omega : -(n:ℤ) < 0) hs hy)

end DiAdditiveResearch.Signed
end

section
namespace DiAdditiveResearch.Signed
open Conjectures.SieveParity.KloostermanGeneralWeilBound_aux

/-- The inverse slot carries m; the linear slot can have either sign. -/
theorem signedKl_eq_complete (q : ℕ) [NeZero q] (m n : ℤ) :
    signedKl q m n = completeKloosterman q (n : ZMod q) m := by
  classical
  rw [completeKloosterman_eq_sum_units]
  unfold signedKl
  refine Finset.sum_congr rfl fun u _ => ?_
  let j : ℤ := m * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) + n * ((u : ZMod q).val : ℤ)
  have hj : (n : ZMod q) * (u : ZMod q) + (m : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q)
      = (j : ZMod q) := by
    dsimp only [j]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  change DISoft.klPsi q j = _
  rw [hj, ZMod.stdAddChar_coe]
  unfold DISoft.klPsi
  congr 1
  ring

/-- A uniform bound in the linear frequency, including negative frequencies. -/
theorem signed_weil (q : ℕ) [NeZero q] {m : ℕ} (hm : 0 < m) (n : ℤ) :
    ‖signedKl q m n‖ ≤ (q.divisors.card : ℝ) * (Real.sqrt m * Real.sqrt q) := by
  rw [signedKl_eq_complete]
  refine (HeathBrown1979.norm_complete_reciprocal_le q (m : ℤ) (n : ZMod q)).trans ?_
  unfold HeathBrown1979.weilEnvelope
  have hg : (q.gcd m : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm (Nat.gcd_dvd_right q m)
  simp only [Int.natAbs_natCast]
  rw [Real.sqrt_mul (by positivity)]
  gcongr

/-- Absolute convergence past the line Re(s) = 3/4, with either sign of n.
The Poincare integral itself has so far only been identified for Re(s) > 1. -/
theorem signed_zeta_absolutely_summable {m : ℕ} (hm : 0 < m) (n : ℤ) {s : ℂ} (hs : 3/4 < s.re) :
    Summable (fun c : ℕ => ‖signedKl (c+1) m n * ((c+1:ℕ):ℂ)^(-2*s)‖) := by
  let δ : ℝ := s.re - 3/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨B,hB,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow δ hδ
  have hp : δ + 1/2 - 2*s.re < -1 := by dsimp [δ]; linarith
  have hshift : Summable (fun c : ℕ => ((c + 1 : ℕ) : ℝ) ^ (δ+1/2-2*s.re)) :=
    (summable_nat_add_iff (f := fun c : ℕ => (c:ℝ)^(δ+1/2-2*s.re)) 1).mpr (Real.summable_nat_rpow.mpr hp)
  refine Summable.of_nonneg_of_le (fun c => norm_nonneg _) ?_ (hshift.mul_left (B * Real.sqrt m))
  intro c
  let q := c+1
  have hq : 0 < (q:ℝ) := by dsimp [q]; positivity
  have hw := signed_weil q hm n
  have hτq := hτ q (Nat.succ_le_succ (Nat.zero_le c))
  change ‖signedKl q m n * (q:ℂ)^(-2*s)‖ ≤ B * Real.sqrt m * (q:ℝ)^(δ+1/2-2*s.re)
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos c), show (-2*s).re = -2*s.re by simp]
  calc
    _ ≤ (B*(q:ℝ)^δ * (Real.sqrt m * Real.sqrt q)) * (q:ℝ)^(-2*s.re) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq.le _)
      exact hw.trans (mul_le_mul_of_nonneg_right hτq (by positivity))
    _ = _ := by
      rw [show δ+1/2-2*s.re = (δ+1/2)+(-2*s.re) by ring, Real.rpow_add hq, Real.rpow_add hq, Real.sqrt_eq_rpow (q:ℝ)]
      ring

end DiAdditiveResearch.Signed
end
