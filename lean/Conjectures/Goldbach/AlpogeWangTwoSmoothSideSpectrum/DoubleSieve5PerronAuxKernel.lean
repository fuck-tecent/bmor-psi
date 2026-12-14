import Conjectures.Goldbach.GrhProgressionError
import Statements

private alias wangPackAddLeAdd := add_le_add
private alias wangPackNormMul := norm_mul

/- DoubleSieve5PerronAuxKernel -/
section SourceDoubleSieve5PerronAuxKernel

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5PerronAuxKernel and DoubleSieve5PerronAuxBounds to compiler version 4.36.0 in namespace WangDS. -/

open Complex DirichletCharacter Filter Finset MeasureTheory Set Topology

namespace WangDS.DS5Perron

/-- The Euler density of the units at level `q`. -/
noncomputable def density (q : ℕ) : ℂ := (((q.totient : ℝ) / q : ℝ) : ℂ)

theorem density_eq_prod (q : ℕ) [NeZero q] :
    density q = ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) := by
  have h := congrArg (fun r : ℚ => (r : ℂ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  unfold density
  push_cast
  apply (div_eq_iff (Nat.cast_ne_zero.mpr (NeZero.ne q))).mpr
  rw [mul_comm]
  exact h

/-- The power in the Mellin twist, with the sign convention `n^(it)`. -/
noncomputable def powerTwist (t u : ℝ) : ℂ := (u : ℂ) ^ ((t : ℂ) * I)

theorem norm_powerTwist {t u : ℝ} (hu : 0 < u) : ‖powerTwist t u‖ = 1 := by
  rw [powerTwist, norm_cpow_eq_rpow_re_of_pos hu, mul_I_re, ofReal_im, neg_zero, Real.rpow_zero]

noncomputable def prefixSum {q : ℕ} (χ : DirichletCharacter ℂ q) (t u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, χ (n : ZMod q) * powerTwist t n

noncomputable def densityPrimitive (t u : ℝ) : ℂ :=
  (u : ℂ) ^ (1 + (t : ℂ) * I) / (1 + (t : ℂ) * I)
open scoped Classical

noncomputable def centerCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ = 1 then density q else 0

theorem norm_centerCoeff_le_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖centerCoeff χ‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  by_cases h : χ = 1
  · rw [centerCoeff, ite_eq_left h, density, Complex.norm_of_nonneg (by positivity), div_le_one hq]
    exact_mod_cast Nat.totient_le q
  · simp [centerCoeff, h]

end WangDS.DS5Perron

end SourceDoubleSieve5PerronAuxKernel

/- DoubleSieve5PerronAuxWeights -/
section SourceDoubleSieve5PerronAuxWeights

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5PerronAuxWeights to compiler version 4.36.0 in namespace WangDS. -/

/-! Abel summation for sharp real endpoints, including both smooth weights
and the continuous centering term. -/

open Complex DirichletCharacter Finset MeasureTheory Set

namespace WangDS.DS5Perron

noncomputable def smooth (useLog : Bool) (u : ℝ) : ℂ :=
  if useLog then (Real.log u : ℂ) else 1

private noncomputable def smoothSlope (useLog : Bool) (u : ℝ) : ℂ :=
  if useLog then ((1 / u : ℝ) : ℂ) else 0

private theorem hasDerivAt_smooth (useLog : Bool) {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => smooth useLog (d * y)) (smoothSlope useLog u) u := by
  cases useLog
  · simpa [smooth, smoothSlope] using (hasDerivAt_const u (1 : ℂ))
  · have harg : HasDerivAt (fun y : ℝ => d * y) d u := by
      simpa using (hasDerivAt_id u).const_mul d
    have hlog := ((Real.hasDerivAt_log (mul_pos hd hu).ne').comp u harg).ofReal_comp
    have he : (d * u)⁻¹ * d = 1 / u := by field_simp [hd.ne', hu.ne']
    simpa only [smooth, smoothSlope, ite_true, Bool.true_eq, he, Function.comp_def] using! hlog

theorem hasDerivAt_densityPrimitive {t u : ℝ} (hu : 0 < u) :
    HasDerivAt (densityPrimitive t) (powerTwist t u) u := by
  let a : ℂ := 1 + (t : ℂ) * I
  have ha : a ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp [a] at this
  have h := (hasDerivAt_ofReal_cpow_const hu.ne' ha).div_const a
  have he : a - 1 = (t : ℂ) * I := by dsimp [a]; ring
  simpa only [densityPrimitive, powerTwist, he, mul_div_cancel_left₀ _ ha, a] using! h

theorem interval_finset_eq {l h : ℝ} (hl : 0 ≤ l) :
    (Finset.Icc 1 ⌊h⌋₊).filter (fun n : ℕ => l < (n : ℝ)) =
      Finset.Ioc ⌊l⌋₊ ⌊h⌋₊ := by
  ext n
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, ← Nat.floor_lt hl]
  omega

private theorem norm_smooth_bound (useLog : Bool) {M d u : ℝ}
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hdM : d ≤ M) (hu : 1 / 2 ≤ u) (huM : u ≤ M) :
    ‖smooth useLog (d * u)‖ ≤ 1 + 2 * Real.log M := by
  have hpos : 0 < d * u := by positivity
  have hmin : 1 / 2 ≤ d * u := by nlinarith
  have hmax : d * u ≤ M * M := by gcongr
  have hLogM := Real.log_nonneg hM
  cases useLog
  · simp [smooth]
    linarith
  · rw [show smooth true (d * u) = (Real.log (d * u) : ℂ) by rfl, norm_real, Real.norm_eq_abs, abs_le]
    have hlo := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hmin
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at hlo
    have hhi := Real.log_le_log hpos hmax
    have hM0 : M ≠ 0 := by linarith
    rw [Real.log_mul hM0 hM0] at hhi
    exact ⟨by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)], by linarith⟩

/-- A uniform discrepancy for the unweighted prefixes gives the discrepancy
for either smooth coefficient on all subintervals of a dyad. -/
theorem weighted_interval_of_prefix {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (useLog : Bool) {t D d l h M K : ℝ} {γ : ℂ}
    (hM : 1 ≤ M) (hd : 1 ≤ d) (hdM : d ≤ M) (hD : 1 / 2 ≤ D)
    (hDl : D ≤ l) (hlh : l ≤ h) (hhD : h ≤ 2 * D) (hhM : h ≤ M) (hK : 0 ≤ K)
    (hpref : ∀ u ∈ Set.Icc l h, ‖prefixSum χ t u - γ * densityPrimitive t u‖ ≤ K) :
    ‖(∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊,
        smooth useLog (d * n) * χ (n : ZMod q) * powerTwist t n) -
      γ * (∫ u in l..h, smooth useLog (d * u) * powerTwist t u)‖ ≤
      (3 + 4 * Real.log M) * K := by
  let f (u : ℝ) := smooth useLog (d * u)
  let f' (u : ℝ) := smoothSlope useLog u
  let G (u : ℝ) := γ * densityPrimitive t u
  let a (n : ℕ) := if n = 0 then 0 else χ (n : ZMod q) * powerTwist t n
  have hD0 : 0 < D := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hpos (u : ℝ) (hu : u ∈ Set.Icc l h) : 0 < u := hD0.trans_le (hDl.trans hu.1)
  have hf (u : ℝ) (hu : u ∈ Set.Icc l h) : HasDerivAt f (f' u) u :=
    hasDerivAt_smooth useLog (by linarith) (hpos u hu)
  have hG (u : ℝ) (hu : u ∈ Set.Icc l h) : HasDerivAt G (γ * powerTwist t u) u :=
    (hasDerivAt_densityPrimitive (hpos u hu)).const_mul γ
  have hfc : ContinuousOn f (Set.Icc l h) := fun u hu => (hf u hu).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc l h) := fun u hu => (hG u hu).continuousAt.continuousWithinAt
  have hf'c : ContinuousOn f' (Set.Icc l h) := by
    intro u hu
    have huc : ContinuousAt (fun v : ℝ => (1 / v : ℝ)) u :=
      continuousAt_const.div continuousAt_id (hpos u hu).ne'
    cases useLog
    · exact continuousWithinAt_const
    · exact (continuous_ofReal.continuousAt.comp huc).continuousWithinAt
  have hγc : ContinuousOn (fun u : ℝ => γ * powerTwist t u) (Set.Icc l h) := by
    intro u hu
    have hpow : ContinuousAt (powerTwist t) u := by
      by_cases ht : (t : ℂ) * I = 0
      · have heq : powerTwist t = fun _ => 1 := funext fun v => by simp [powerTwist, ht]
        rw [heq]
        exact continuousAt_const
      · exact (hasDerivAt_ofReal_cpow_const (hpos u hu).ne' ht).continuousAt
    exact (continuousAt_const.mul hpow).continuousWithinAt
  have hf'I : IntervalIntegrable f' volume l h := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
    exact hf'c.integrableOn_Icc
  have hγI : IntervalIntegrable (fun u : ℝ => γ * powerTwist t u) volume l h := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
    exact hγc.integrableOn_Icc
  have hsum0 (u : ℝ) : (∑ n ∈ Finset.Icc 0 ⌊u⌋₊, a n) = prefixSum χ t u := by
    have he : Finset.Icc 0 ⌊u⌋₊ = insert 0 (Finset.Icc 1 ⌊u⌋₊) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add, prefixSum]
    refine Finset.sum_congr rfl fun n hn => ?_
    exact ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
  have hDisc :
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) =
        f h * prefixSum χ t h - f l * prefixSum χ t l -
          ∫ u in l..h, f' u * prefixSum χ t u := by
    have hf'd : Set.EqOn (deriv f) f' (Set.Icc l h) := fun u hu => (hf u hu).deriv
    have hf'int : IntegrableOn (deriv f) (Set.Icc l h) :=
      hf'c.integrableOn_Icc.congr_fun (fun u hu => (hf'd hu).symm) measurableSet_Icc
    have hAbel := sum_mul_eq_sub_sub_integral_mul (f := f) a hl0 hlh
      (fun u hu => (hf u hu).differentiableAt) hf'int
    simp_rw [hsum0, ← intervalIntegral.integral_of_le hlh] at hAbel
    calc
      _ = ∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * a n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have han : a n = χ (n : ZMod q) * powerTwist t n :=
          ite_eq_right (by have := (Finset.mem_Ioc.mp hn).1; omega)
        rw [han]
        ring
      _ = _ := by
        rw [hAbel]
        congr 1
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hlh] at hu
        dsimp only
        rw [hf'd hu]
  have hCont : γ * (∫ u in l..h, f u * powerTwist t u) =
      f h * G h - f l * G l - ∫ u in l..h, f' u * G u := by
    have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      (u := f) (v := G) (u' := f') (v' := fun u => γ * powerTwist t u)
      (fun u hu => (hf u (by simpa only [Set.uIcc_of_le hlh] using hu)).hasDerivWithinAt)
      (fun u hu => (hG u (by simpa only [Set.uIcc_of_le hlh] using hu)).hasDerivWithinAt)
      hf'I hγI
    rw [← hParts, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    ring
  have hDiff :
      (∫ u in l..h, f' u * (prefixSum χ t u - G u)) =
        (∫ u in l..h, f' u * prefixSum χ t u) - (∫ u in l..h, f' u * G u) := by
    have hIP : IntervalIntegrable (fun u => f' u * prefixSum χ t u) volume l h := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
      simp_rw [← hsum0]
      exact integrableOn_mul_sum_Icc a hl0 hf'c.integrableOn_Icc
    have hIG : IntervalIntegrable (fun u => f' u * G u) volume l h := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hlh]
      exact (hf'c.mul hGc).integrableOn_Icc
    simp_rw [mul_sub]
    exact intervalIntegral.integral_sub hIP hIG
  have hEnds (u : ℝ) (hu : u ∈ Set.Icc l h) :
      ‖f u * (prefixSum χ t u - G u)‖ ≤ (1 + 2 * Real.log M) * K := by
    rw [wangPackNormMul]
    exact mul_le_mul (norm_smooth_bound useLog hM hd hdM (hD.trans (hDl.trans hu.1)) (hu.2.trans hhM))
      (hpref u hu) (norm_nonneg _) (by linarith [Real.log_nonneg hM])
  have hIntegral : ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ ≤ K := by
    have hInt : ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ ≤ (K / D) * |h - l| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [Set.uIoc_of_le hlh] at hu
      have hu' : u ∈ Set.Icc l h := ⟨hu.1.le, hu.2⟩
      have he : ‖f' u‖ ≤ 1 / D := by
        cases useLog
        · simpa [f', smoothSlope] using (show 0 ≤ 1 / D by positivity)
        · change ‖((1 / u : ℝ) : ℂ)‖ ≤ 1 / D
          rw [Complex.norm_of_nonneg (one_div_nonneg.mpr (hpos u hu').le)]
          exact one_div_le_one_div_of_le hD0 (hDl.trans hu'.1)
      rw [wangPackNormMul]
      exact (mul_le_mul he (hpref u hu') (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hlen : |h - l| ≤ D := by rw [abs_of_nonneg (sub_nonneg.mpr hlh)]; linarith
    calc
      _ ≤ (K / D) * |h - l| := hInt
      _ ≤ (K / D) * D := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = K := div_mul_cancel₀ _ hD0.ne'
  change ‖(∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) -
    γ * (∫ u in l..h, f u * powerTwist t u)‖ ≤ _
  have heq :
      (∑ n ∈ Finset.Ioc ⌊l⌋₊ ⌊h⌋₊, f n * χ (n : ZMod q) * powerTwist t n) -
        γ * (∫ u in l..h, f u * powerTwist t u) =
      f h * (prefixSum χ t h - G h) - f l * (prefixSum χ t l - G l) -
        ∫ u in l..h, f' u * (prefixSum χ t u - G u) := by
    rw [hDisc, hCont, hDiff]
    ring
  rw [heq]
  calc
    _ ≤ ‖f h * (prefixSum χ t h - G h)‖ + ‖f l * (prefixSum χ t l - G l)‖ +
        ‖∫ u in l..h, f' u * (prefixSum χ t u - G u)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (1 + 2 * Real.log M) * K + (1 + 2 * Real.log M) * K + K :=
      wangPackAddLeAdd (add_le_add (hEnds h ⟨hlh, le_rfl⟩) (hEnds l ⟨le_rfl, hlh⟩)) hIntegral
    _ = _ := by ring

end WangDS.DS5Perron

end SourceDoubleSieve5PerronAuxWeights

/- DSPerronStart -/
section SourceDSPerronStart

/- The averaged Perron weight has transition width one. On integral samples the
   transition has no interior point. The main term uses the same width-one
   average and differs from the requested primitive by at most one. -/

namespace WangDS.DS5Perron

open Complex DirichletCharacter Finset MeasureTheory GoldbachSmoothing
open scoped Classical

noncomputable section

def weightedCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else χ (n : ZMod q) * powerTwist t n

def shifted {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x : ℝ) (z : ℂ) : ℂ :=
  LFunction χ (z - (t : ℂ) * I) * kernel x 1 z

def vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x σ v : ℝ) : ℂ :=
  shifted χ t x ((σ : ℂ) + (v : ℂ) * I)

theorem coeff_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (weightedCoeff χ t) s = LFunction χ (s - (t:ℂ)*I) := by
  have hs' : 1 < (s - (t:ℂ)*I).re := by simpa using hs
  rw [LFunction_eq_LSeries χ hs', LSeries, LSeries]
  apply tsum_congr
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, weightedCoeff,
    ite_eq_right hn, powerTwist, ofReal_natCast, cpow_sub _ _ hn']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem coeff_abs {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Summable (fun n => ‖LSeries.term (weightedCoeff χ t) ((2:ℝ):ℂ) n‖) := by
  have hnorm (n : ℕ) : ‖weightedCoeff χ t n‖ ≤ 1 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [weightedCoeff]
    rw [weightedCoeff,ite_eq_right hn,wangPackNormMul,norm_powerTwist (by positivity),mul_one]
    exact χ.norm_le_one _
  have h : LSeriesSummable (weightedCoeff χ t) ((2:ℝ):ℂ) :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => hnorm n) (by norm_num)
  exact h.norm

theorem right_vertical_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) {x : ℝ} (hx : 0 < x) : Integrable (vertical χ t x 2) := by
  have h := integrable_LSeries_mul_kernel (weightedCoeff χ t) hx zero_lt_one
    (by norm_num : (0:ℝ)<2) (coeff_abs χ t)
  have hh (v : ℝ) := coeff_series χ t (s := ((2:ℝ):ℂ)+(v:ℂ)*I) (by norm_num)
  simp_rw [hh] at h
  exact h

theorem prefix_vertical {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (t : ℝ) (u : ℝ) (hu : 4 ≤ u) :
    prefixSum χ t u =
      (1/(2*Real.pi):ℂ) * (∫ v, vertical χ t ⌊u⌋₊ 2 v) := by
  have hx : 0 < (⌊u⌋₊:ℝ) := Nat.cast_pos.mpr (Nat.floor_pos.mpr (by linarith))
  have h := cutoff_tsum_eq_vertical (weightedCoeff χ t) (by simp [weightedCoeff]) hx
    zero_lt_one (by norm_num : (0:ℝ)<2) (coeff_abs χ t)
  have hh (v : ℝ) := coeff_series χ t (s := ((2:ℝ):ℂ)+(v:ℂ)*I) (by norm_num)
  simp_rw [hh] at h
  rw [Complex.real_smul] at h
  push_cast at h
  have hsum : (∑' n, weightedCoeff χ t n * cutoff (⌊u⌋₊:ℝ) 1 n) = prefixSum χ t u := by
    rw [tsum_eq_sum (s:=Icc 1 ⌊u⌋₊) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hn1,hnu⟩ := mem_Icc.mp hn
      rw [weightedCoeff,ite_eq_right (by omega : n ≠ 0),
        cutoff_eq_one zero_lt_one (Nat.cast_le.mpr hnu), mul_one]
    · intro n hn
      rcases eq_or_ne n 0 with rfl|hn0
      · simp [weightedCoeff]
      have hgt : ⌊u⌋₊ + 1 ≤ n := by rw [mem_Icc] at hn; omega
      rw [cutoff_eq_zero zero_le_one (by exact_mod_cast hgt : (⌊u⌋₊:ℝ)+1 ≤ n), mul_zero]
  exact hsum.symm.trans h

theorem pole_value_error (t : ℝ) {u x : ℝ} (hx : 0 < x)
    (hu : u ∈ Set.Icc x (x+1)) :
    ‖kernel x 1 (1 + (t:ℂ)*I) - densityPrimitive t u‖ ≤ 1 := by
  have hk : kernel x 1 (1+(t:ℂ)*I) = ∫ y in x..x+1, densityPrimitive t y := by
    rw [kernel_eq_interval (by simp : 0 < (1 + (t:ℂ)*I).re),ofReal_one,one_mul,
      ← intervalIntegral.integral_div]
    rfl
  have hder (y : ℝ) (hy : y ∈ Set.Icc x (x+1)) :
      HasDerivWithinAt (densityPrimitive t) (powerTwist t y) (Set.Icc x (x+1)) y :=
    (hasDerivAt_densityPrimitive (hx.trans_le hy.1)).hasDerivWithinAt
  have hbound (y : ℝ) (hy : y ∈ Set.Icc x (x+1)) : ‖powerTwist t y‖ ≤ 1 :=
    (norm_powerTwist (hx.trans_le hy.1)).le
  have hi : IntervalIntegrable (densityPrimitive t) volume x (x+1) :=
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le (by linarith : x ≤ x+1)]
      exact fun y hy => (hder y hy).continuousWithinAt)
  have hu' : (∫ _y in x..x+1, densityPrimitive t u) = densityPrimitive t u := by
    rw [intervalIntegral.integral_const, show x + 1 - x = 1 by ring, one_smul]
  rw [hk, ← hu', ← intervalIntegral.integral_sub hi intervalIntegrable_const]
  have hle (y : ℝ) (hy : y ∈ Set.uIoc x (x+1)) : ‖densityPrimitive t y - densityPrimitive t u‖ ≤ 1 := by
    rw [Set.uIoc_of_le (by linarith : x ≤ x+1)] at hy
    refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      (convex_Icc _ _) hu ⟨hy.1.le,hy.2⟩).trans ?_
    rw [one_mul,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hy.1,hu.2],by linarith [hy.2,hu.1]⟩
  simpa only [show x + 1 - x = 1 by ring, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hle

end

end WangDS.DS5Perron

end SourceDSPerronStart

/- DSPerronRect -/
section SourceDSPerronRect

/- Converting the translated L-function to a single residue. The same rectangle
   identity treats the principal and non-principal cases, with zero residue in
   the latter. The regular remainder is obtained with the divided difference. -/

namespace WangDS.DS5Perron

open Complex DirichletCharacter MeasureTheory Set GoldbachSmoothing
open scoped Classical Interval
noncomputable section

def horizontal {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t x a v : ℝ) : ℂ :=
  ∫ u in a..2, shifted χ t x ((u:ℂ)+(v:ℂ)*I)

theorem residue_rect {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x a t V : ℝ} (hx : 0 < x) (ha : 0 < a) (ha' : a < 1) (hV : |t| < V) :
    Goldbach.rectBoundaryIntegral (shifted χ t x) a 2 (-V) V =
      2 * Real.pi * I * (centerCoeff χ * kernel x 1 (1+(t:ℂ)*I)) := by
  let p := 1+(t:ℂ)*I
  let A (z : ℂ) := Goldbach.regularizedL χ (z-(t:ℂ)*I) * kernel x 1 z
  let g : ℂ → ℂ := if χ = 1 then dslope A p else A
  let R := centerCoeff χ * kernel x 1 p
  have hA (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ A z := by
    have hshift : AnalyticAt ℂ (fun w : ℂ => w - (t:ℂ)*I) z := analyticAt_id.sub analyticAt_const
    have hg : AnalyticAt ℂ (Goldbach.regularizedL χ) (z-(t:ℂ)*I) := by
      by_cases hχ : χ = 1
      · simpa only [Goldbach.regularizedL,hχ,ite_true] using
          (differentiable_LFunctionTrivChar₁ q).analyticAt (z-(t:ℂ)*I)
      · simpa only [Goldbach.regularizedL,ite_eq_right hχ] using
          (differentiable_LFunction hχ).analyticAt (z-(t:ℂ)*I)
    exact (hg.comp (f:=fun w : ℂ => w - (t:ℂ)*I) hshift).mul (kernel_analytic hx zero_lt_one z hz)
  have hg (z : ℂ) (hz : 0 < z.re) : AnalyticAt ℂ g z := by
    unfold g
    split
    · exact (hA z hz).dslope p
    · exact hA z hz
  have H := Goldbach.rectBoundaryIntegral_eq_sum_residues
    (by linarith : a ≤ 2) (by linarith [abs_nonneg t] : -V ≤ V)
    (shifted χ t x) g ({p} : Finset ℂ) (fun _ => R)
  have H₁ : ∀ z ∈ ({p} : Finset ℂ), a < z.re ∧ z.re < 2 ∧ -V < z.im ∧ z.im < V := by
    intro z hz
    rw [Finset.mem_singleton] at hz
    rw [hz]
    simpa only [p,add_re,one_re,mul_I_re,ofReal_im,neg_zero, add_zero,add_im,one_im,
      mul_I_im,ofReal_re,zero_add] using
      And.intro ha' (And.intro (by norm_num : (1:ℝ)<2) (abs_lt.mp hV))
  refine (H H₁ ?_ ?_ ?_).trans (by rw [Finset.sum_singleton])
  · intro z hz
    exact (hg z (ha.trans_le (mem_reProdIm.mp hz).1.1)).continuousAt.continuousWithinAt
  · intro z hz
    exact (hg z (ha.trans (mem_reProdIm.mp hz.1).1.1)).differentiableAt
  · intro z hz
    have hzp : z ≠ p := fun h => hz.2 (Finset.mem_singleton.mpr h)
    change shifted χ t x z = g z + ∑ w ∈ ({p} : Finset ℂ), R / (z - w)
    rw [Finset.sum_singleton]
    by_cases hχ : χ = 1
    · have hp : p-(t:ℂ)*I = 1 := add_sub_cancel_right _ _
      have hR : A p = R := by
        simp [A,R,hp,Goldbach.regularizedL,hχ,LFunctionTrivChar₁,centerCoeff,density_eq_prod]
      have hne : z-(t:ℂ)*I ≠ 1 := fun h => hzp ((sub_eq_iff_eq_add).mp h)
      have hds : dslope A p z = (A z - A p) / (z - p) := by
        apply (eq_div_iff (sub_ne_zero.mpr hzp)).mpr
        simpa only [smul_eq_mul, mul_comm] using sub_smul_dslope A p z
      rw [show g = dslope A p from ite_eq_left hχ, hds, hR, ← add_div, sub_add_cancel]
      apply (eq_div_iff (sub_ne_zero.mpr hzp)).mpr
      simp only [shifted,A,Goldbach.regularizedL,hχ,ite_true,LFunctionTrivChar₁,
        Function.update_of_ne hne,p]
      ring
    · simp only [g,R,centerCoeff,ite_eq_right hχ,zero_mul,zero_div,add_zero,A,
        Goldbach.regularizedL,shifted]

theorem rectangle_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {x a t V : ℝ} (hx : 0 < x) (ha : 0 < a) (ha' : a < 1) (hV : |t| < V) :
    (∫ v in (-V)..V, vertical χ t x 2 v) =
      (∫ v in (-V)..V, vertical χ t x a v) +
        2 * Real.pi * (centerCoeff χ * kernel x 1 (1+(t:ℂ)*I)) +
        I * (horizontal χ t x a (-V) - horizontal χ t x a V) :=
  Goldbach.right_vertical_integral_of_rect (residue_rect χ hx ha ha' hV)

end

end WangDS.DS5Perron

end SourceDSPerronRect
