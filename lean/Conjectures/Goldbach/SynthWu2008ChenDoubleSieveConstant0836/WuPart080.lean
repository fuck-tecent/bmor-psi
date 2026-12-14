import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart077
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart079

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitRelative

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

theorem actual_source_relative {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (j : Fin 4)
    (hW : ∀ a q, q ∈ convolutionWuWindows N Δ V a →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (q : ℝ))
    {x : Gamma16Profile}
    (hx : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j) :
    ∀ r, r.Prime → r ∣ gamma16Cofactor x → r.Coprime N →
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (r : ℝ) := by
  obtain ⟨hd,h3,h2,h1,_,_,hs,_⟩ := profile_data hx
  have hp3 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h3
  have hp2 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h2
  have hp1 := HighNonunit.mother_window_lower hN hδ hδhi hb p hp hd h1
  have hs' : Sifted (x.1 * [x.2.2.2.1,x.2.2.1].prod * N) x.2.2.2.2 x.2.1 := by
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hs
  have hpre := RelativeRoughness.masked_prefix [x.2.2.2.1,x.2.2.1] hs' hp3.2
    (fun r hr hrd => omega3_support_prime_lower _ hW hd hr hrd)
    (by
      intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hp1
      · exact hp2)
  have hlast : ∀ r : ℕ, r.Prime → r ∣ x.2.1 → r.Coprime N →
      (N : ℝ)^(wuLocalExponent k δ / 10) ≤ (r : ℝ) := by
    intro r hr hrd _
    have heq : r = x.2.1 := ((Nat.dvd_prime hp3.1).mp hrd).resolve_left hr.ne_one
    simpa only [heq] using hp3.2
  have hfull := RelativeRoughness.mul hpre hlast
  simpa only [gamma16Cofactor, List.prod_cons, List.prod_nil, mul_one,
    mul_assoc, mul_left_comm, mul_comm] using hfull

theorem actual_family_uniform (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      let L := sourceFamily N δ Δ V p j
      L.primeMass = actualEnvelope N δ p (convolutionWuWindows N Δ V) j ∧
      L.mass = actualRawMass N δ p (convolutionWuWindows N Δ V) j ∧
      ∀ x ∈ L.labels, PhysicalGeometry N (wuLocalExponent k δ/10) L x ∧
        Sifted (x.1*x.2.2.2.1*x.2.2.1*N) x.2.2.2.2 x.2.1 ∧
        ∀ r, r.Prime → r ∣ L.cofactor x → r.Coprime N →
          (N : ℝ)^(wuLocalExponent k δ/10) ≤ (r : ℝ) := by
  obtain ⟨T,hT,hw⟩ := omega3_source_window_lower k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  have hW : ∀ a q, q ∈ convolutionWuWindows N Δ V a →
      q.Prime ∧ (N : ℝ)^(wuLocalExponent k δ/10) ≤ (q : ℝ) :=
    fun a q hq => ⟨(hw N hN i Δ V hb a q hq).1, (hw N hN i Δ V hb a q hq).2.2⟩
  refine ⟨(sourceFamily_dictionary N δ Δ V p j).1,
    (sourceFamily_dictionary N δ Δ V p j).2, ?_⟩
  intro x hx
  have hprof : x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j :=
    (mem_filter.mp hx).1
  exact ⟨actual_source_geometry (by omega) hδ hδhi hb p hp j hx,
    (sourceFamily_mask N δ Δ V p j hx).2,
    actual_source_relative (by omega) hδ hδhi hb p hp j hW hprof⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: Phase10LogBounds

namespace Wu2008DoubleSieve.Phase10

open Real Set MeasureTheory

noncomputable section

theorem window_denominator_upper {u : ℝ} (hu : u ∈ Icc (8/13 : ℝ) (129/179)) :
    u*(1-u) ≤ (40/169 : ℝ) := by
  have hp : 0 ≤ (u-8/13)*(u-5/13) := mul_nonneg
    (by linarith [hu.1]) (by linarith [hu.1])
  nlinarith only [hp]

theorem L_lower : (169/160 : ℝ)*(76979/393263) ≤ L := by
  have hf := HighSixPhase9.affine_integral (169/160 : ℝ)
  have hg := literal_affine_integral (1 : ℝ)
  norm_num only [one_mul] at hg
  rw [← hf, ← hg]
  have hi : IntervalIntegrable
      (fun u : ℝ => ((5/13)*(18/5-(179/50)*u))/(u*(1-u))) volume (8/13) (129/179) := by
    have he : (fun u : ℝ => ((5/13)*(18/5-(179/50)*u))/(u*(1-u))) =
        (fun u : ℝ => ((18/13)-(179/130)*u)/(u*(1-u))) := by
      funext u
      congr 1
      ring
    rw [he]
    exact weighted_affine_integrable (by norm_num) (by norm_num) (by norm_num) _ _
  apply intervalIntegral.integral_mono_on (by norm_num)
    (by apply Continuous.intervalIntegrable; fun_prop) hi
  intro u hu
  have hd := window_denominator_upper hu
  have hp : 0 ≤ (5/13 : ℝ)*(18/5-(179/50)*u) :=
    mul_nonneg (by norm_num) (by linarith [hu.2])
  have hh := mul_le_mul_of_nonneg_left hd hp
  apply (le_div_iff₀ (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))).2
  nlinarith only [hh]

def rhoLog : ℝ := (289/5200)+L/2

theorem rhoLog_upper : rhoLog ≤ (424659/2420080 : ℝ) := by
  have h1 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1677/1432)
  have h2 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 179/130)
  unfold rhoLog L
  linarith only [h1,h2]

theorem rhoLog_bounds : 0 < rhoLog ∧ rhoLog < 1 := by
  constructor
  · unfold rhoLog
    linarith only [L_lower]
  · linarith only [rhoLog_upper]

end

end Wu2008DoubleSieve.Phase10

end

section

-- Source: OriginalBoundaryIntegral

open MeasureTheory Set

open scoped BigOperators Interval

noncomputable section

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

namespace OriginalU8.Weighted

variable {a : ℝ}

private def wu1826_weightedUnitBox : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

private theorem wu1826_volume_weightedUnitBox :
    volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
  norm_num [Real.volume_Icc]

private theorem wu1826_weightedIndicator_nonneg {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (h : ∀ x ∈ s, 0 ≤ f x) (x : ℝ × ℝ) : 0 ≤ s.indicator f x := by
  classical
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact h x hx
  · rw [indicator_of_notMem hx]

private theorem wu1826_weightedUpperIntegrand_majorized (ha : 1/20 ≤ a) {n : ℕ} (hn : 0 < n) (h : ℝ) (x : ℝ × ℝ) :
    upperIntegrand a n h x ≤
      (source a).indicator (fun x => (9/5 : ℝ)*fouvryG9WeightedIntegrand x) x +
        wu1826_weightedUnitBox.indicator (fun _ => 20000 / (n : ℝ)) x +
        (leftStrip a n).indicator (fun _ => (1500 : ℝ)) x +
        (bottomStrip a n).indicator (fun _ => (1500 : ℝ)) x +
        (obliqueStrip a n h).indicator (fun _ => (1500 : ℝ)) x +
        (fouvryG9WeightedRightStrip n).indicator (fun _ => (1500 : ℝ)) x := by
  have hS := wu1826_weightedIndicator_nonneg (f := fun x => (9/5 : ℝ)*fouvryG9WeightedIntegrand x) (fun x hx =>
    mul_nonneg (by norm_num) (fouvryG9WeightedIntegrand_bounds (source_subset_ambient ha hx)).1) x
  have hU := wu1826_weightedIndicator_nonneg
    (s := wu1826_weightedUnitBox) (f := fun _ => 20000 / (n : ℝ)) (by intros; positivity) x
  have hL := wu1826_weightedIndicator_nonneg
    (s := leftStrip a n) (f := fun _ => (1500 : ℝ)) (by intros; norm_num) x
  have hB := wu1826_weightedIndicator_nonneg
    (s := bottomStrip a n) (f := fun _ => (1500 : ℝ)) (by intros; norm_num) x
  have hO := wu1826_weightedIndicator_nonneg
    (s := obliqueStrip a n h) (f := fun _ => (1500 : ℝ)) (by intros; norm_num) x
  have hR := wu1826_weightedIndicator_nonneg
    (s := fouvryG9WeightedRightStrip n) (f := fun _ => (1500 : ℝ)) (by intros; norm_num) x
  by_cases hg : x ∈ region a n h
  · by_cases hs : x ∈ source a
    · have hb := region_subset_ambient hn h hg
      have hu : x ∈ wu1826_weightedUnitBox :=
        ⟨⟨by linarith [hb.1.1], by linarith [hb.1.2]⟩,
          ⟨by linarith [hb.2.1], by linarith [hb.2.2]⟩⟩
      rw [indicator_of_mem hs, indicator_of_mem hu]
      linarith [upperIntegrand_le_integrand_add hn hg]
    · rw [indicator_of_notMem hs]
      have hb := upperIntegrand_le hn hg
      rcases region_excess_subset hn h ⟨hg, hs⟩ with ((hl | hd) | ho) | hr
      · rw [indicator_of_mem hl]
        linarith
      · rw [indicator_of_mem hd]
        linarith
      · rw [indicator_of_mem ho]
        linarith
      · rw [indicator_of_mem hr]
        linarith
  · rw [upperIntegrand_eq_zero hg]
    linarith

theorem integrable_scaledSource (ha : 1/20 ≤ a) :
    Integrable ((source a).indicator
      (fun x => (9/5 : ℝ)*fouvryG9WeightedIntegrand x)) :=
  integrable_indicator_of_integrableOn measurableSet_source
    ((integrableOn_fouvryG9WeightedIntegrand measurableSet_source
      (source_subset_ambient ha)).const_mul _)

theorem upperSum_le_low_add_error (ha : 1/20 ≤ a) (hab : a ≤ 1/10) (n : ℕ) (hn : 0 < n) (h : ℝ) (hh : 0 ≤ h) :
    upperSum a n h 0 ≤ (9/5 : ℝ)*low a + 30000*(h+1/(n : ℝ)) := by
  let fSource := (source a).indicator (fun x => (9/5 : ℝ)*fouvryG9WeightedIntegrand x)
  let fUnit := wu1826_weightedUnitBox.indicator (fun _ => 20000 / (n : ℝ))
  let fLeft := (leftStrip a n).indicator (fun _ => (1500 : ℝ))
  let fBottom := (bottomStrip a n).indicator (fun _ => (1500 : ℝ))
  let fOblique := (obliqueStrip a n h).indicator (fun _ => (1500 : ℝ))
  have hSource : Integrable fSource := integrable_scaledSource ha
  have hUnit : Integrable fUnit := by
    apply integrable_indicator_of_integrableOn (measurableSet_Icc.prod measurableSet_Icc)
    apply integrableOn_const
    · rw [wu1826_volume_weightedUnitBox]
      norm_num
    · finiteness
  have hLeft : Integrable fLeft := by
    apply integrable_indicator_of_integrableOn (measurableSet_leftStrip n)
    apply integrableOn_const
    · rw [volume_leftStrip]
      exact ENNReal.ofReal_ne_top
    · finiteness
  have hBottom : Integrable fBottom := by
    apply integrable_indicator_of_integrableOn (measurableSet_bottomStrip n)
    apply integrableOn_const
    · rw [volume_bottomStrip hab]
      exact ENNReal.ofReal_ne_top
    · finiteness
  have hOblique : Integrable fOblique := by
    apply integrable_indicator_of_integrableOn (measurableSet_obliqueStrip n h)
    apply integrableOn_const
    · rw [volume_obliqueStrip n h hh]
      exact ENNReal.ofReal_ne_top
    · finiteness
  let fRight := (fouvryG9WeightedRightStrip n).indicator (fun _ => (1500 : ℝ))
  have hRight : Integrable fRight := by
    apply integrable_indicator_of_integrableOn (measurableSet_fouvryG9WeightedRightStrip n)
    apply integrableOn_const
    · rw [volume_fouvryG9WeightedRightStrip]
      exact ENNReal.ofReal_ne_top
    · finiteness
  have hmono : (∫ x, upperIntegrand a n h x) ≤
      ∫ x, (((fSource x + fUnit x) + fLeft x) + fBottom x) + fOblique x + fRight x :=
    integral_mono (integrable_upperIntegrand n hn h)
      (((((hSource.add hUnit).add hLeft).add hBottom).add hOblique).add hRight)
      (wu1826_weightedUpperIntegrand_majorized ha hn h)
  rw [← upperSum_eq_integral n hn h] at hmono
  have hLast := integral_add ((((hSource.add hUnit).add hLeft).add hBottom).add hOblique) hRight
  simp only [Pi.add_apply] at hLast
  rw [hLast] at hmono
  have hOuter := integral_add (((hSource.add hUnit).add hLeft).add hBottom) hOblique
  have hMid := integral_add ((hSource.add hUnit).add hLeft) hBottom
  have hInner := integral_add (hSource.add hUnit) hLeft
  have hFirst := integral_add hSource hUnit
  simp only [Pi.add_apply] at hOuter hMid hInner hFirst
  rw [hOuter, hMid, hInner, hFirst] at hmono
  dsimp [fSource, fUnit, fLeft, fBottom, fOblique, fRight, wu1826_weightedUnitBox] at hmono
  rw [integral_indicator measurableSet_source,
    integral_const_mul, ← low_eq_setIntegral ha hab,
    integral_indicator_const (20000 / (n : ℝ)) (measurableSet_Icc.prod measurableSet_Icc),
    integral_indicator_const (1500 : ℝ) (measurableSet_leftStrip n),
    integral_indicator_const (1500 : ℝ) (measurableSet_bottomStrip n),
    integral_indicator_const (1500 : ℝ) (measurableSet_obliqueStrip n h),
    integral_indicator_const (1500 : ℝ) (measurableSet_fouvryG9WeightedRightStrip n),
    Measure.real_def, wu1826_volume_weightedUnitBox,
    Measure.real_def, volume_leftStrip,
    Measure.real_def, volume_bottomStrip hab,
    Measure.real_def, volume_obliqueStrip n h hh,
    Measure.real_def, volume_fouvryG9WeightedRightStrip] at hmono
  simp only [ENNReal.toReal_one, smul_eq_mul] at hmono
  have hAlpha := (goldbachB9AlphaGridStep_pos hn).le
  have hBeta := (goldbachB9BetaGridStep_pos hn).le
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (17 / 240 : ℝ) / n),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith : 0 ≤ (1/3 : ℝ)-a)
      (goldbachB9BetaGridStep_pos hn).le),
    ENNReal.toReal_ofReal (mul_nonneg (by linarith : 0 ≤ (1/3 : ℝ)-a)
      (by positivity : 0 ≤ (h+goldbachB9AlphaGridStep n+2*goldbachB9BetaGridStep n)/2))] at hmono
  have herr : 20000 / (n : ℝ) + (17 / 240 : ℝ) / n * 1500 +
      ((1/3-a)*goldbachB9BetaGridStep n)*1500 +
      ((1/3-a)*((h+goldbachB9AlphaGridStep n+2*goldbachB9BetaGridStep n)/2))*1500 +
      (17/240 : ℝ)/n*1500 ≤ 30000*(h+1/(n : ℝ)) := by
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have hbn := (goldbachB9BetaGridStep_pos hn).le
    have hm : 0 ≤ (h+goldbachB9AlphaGridStep n+2*goldbachB9BetaGridStep n)/2 := by positivity
    have hB := mul_le_mul_of_nonneg_right (by linarith : 1/3-a ≤ (1 : ℝ)) hbn
    have hO := mul_le_mul_of_nonneg_right (by linarith : 1/3-a ≤ (1 : ℝ)) hm
    have hs : 20000/(n : ℝ)+(17/240 : ℝ)/n*1500+
        goldbachB9BetaGridStep n*1500+
        ((h+goldbachB9AlphaGridStep n+2*goldbachB9BetaGridStep n)/2)*1500+
        (17/240 : ℝ)/n*1500 ≤ 30000*(h+1/(n : ℝ)) := by
      unfold goldbachB9AlphaGridStep goldbachB9BetaGridStep goldbachB9AlphaGridWidth goldbachB9BetaGridWidth
      have hpos := mul_nonneg hh hnr.le
      field_simp
      nlinarith
    linarith
  linarith

theorem exists_upperSum_le_low_add (ha : 1/20 ≤ a) (hab : a ≤ 1/10)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ n : ℕ, 0 < n ∧ ∃ h : ℝ, 0 < h ∧ h ≤ 1/20 ∧
      upperSum a n h 0 ≤ (9/5 : ℝ)*low a + τ := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((60000 : ℝ)/τ)
  have hnr : (0 : ℝ) < n := (div_pos (by norm_num) hτ).trans hn
  have hnNat : 0 < n := by exact_mod_cast hnr
  let h : ℝ := min (1/20) (τ/60000)
  have hh : 0 < h := lt_min (by norm_num) (by positivity)
  have hhsmall : h ≤ 1/20 := min_le_left _ _
  have hherr : 30000*h ≤ τ/2 := by
    have ht : h ≤ τ/60000 := min_le_right _ _
    linarith
  have hnerr : 30000/(n : ℝ) ≤ τ/2 := by
    apply (div_le_iff₀ hnr).mpr
    have ht := (div_lt_iff₀ hτ).mp hn
    nlinarith
  refine ⟨n, hnNat, h, hh, hhsmall, ?_⟩
  have hb := upperSum_le_low_add_error ha hab n hnNat h hh.le
  have he : 30000*(h+1/(n : ℝ)) = 30000*h+30000/(n : ℝ) := by ring
  rw [he] at hb
  linarith

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryPrime

noncomputable section

open scoped BigOperators Topology

open Filter Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

open MathlibNt.SieveTheory.PrimeReciprocalLogScale

namespace OriginalU8.Weighted

local instance originalBoundaryDecidable (p : Prop) : Decidable p := Classical.propDecidable p

theorem original_log_geometry {N : ℕ} {ρ : ℝ}
    (hN : 2 ≤ N) (hρ : 1 < ρ) {rs : ℕ × ℕ}
    (hrs : rs ∈ relaxedPairs N ρ) :
    (100/1327 : ℝ) ≤ primeLogExponent N rs.1 ∧
    primeLogExponent N rs.1 < (1/10 : ℝ) ∧
    (1/3 : ℝ) ≤ primeLogExponent N rs.2 ∧
    primeLogExponent N rs.1 + 2*primeLogExponent N rs.2 ≤
      1+3*Real.log ρ/Real.log (N : ℝ) := by
  obtain ⟨_, hr, hs, hcut, hrupper, hslower, hprod⟩ := Finset.mem_filter.mp hrs
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hln : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hrp : (0 : ℝ) < rs.1 := by exact_mod_cast hr.pos
  have hsp : (0 : ℝ) < rs.2 := by exact_mod_cast hs.pos
  have hρp : 0 < ρ := by linarith
  have hcutlog := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hcut
  have hrlog := Real.log_lt_log hrp hrupper
  have hslog := Real.log_le_log (Real.rpow_pos_of_pos hNp _) hslower
  rw [Real.log_rpow hNp] at hcutlog hrlog hslog
  have hprodlog := Real.log_le_log (mul_pos hrp (pow_pos hsp 2)) hprod
  rw [Real.log_mul hrp.ne' (pow_ne_zero 2 hsp.ne'), Real.log_pow,
    Real.log_mul (pow_ne_zero 3 hρp.ne') hNp.ne', Real.log_pow] at hprodlog
  refine ⟨(le_div_iff₀ hln).mpr hcutlog, (div_lt_iff₀ hln).mpr hrlog,
    (le_div_iff₀ hln).mpr hslog, ?_⟩
  unfold primeLogExponent
  apply (le_of_mul_le_mul_right ?_ hln)
  field_simp
  norm_num at hprodlog
  linarith

theorem original_cover (n N : ℕ) (hn : 0 < n) (hN : 2 ≤ N)
    {ρ h : ℝ} (hρ : 1 < ρ) (hh : h ≤ 1/20)
    (hw : 1+3*Real.log ρ/Real.log (N : ℝ) ≤ 1+h)
    {rs : ℕ × ℕ} (hrs : rs ∈ relaxedPairs N ρ) :
    ∃ q ∈ cells (100/1327) n h,
      LiuPairInLogRectangle N
        (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
        (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1)) rs := by
  obtain ⟨hlow, hfirst, hsecond, htriangle⟩ := original_log_geometry hN hρ hrs
  have halow : (1/20 : ℝ) < primeLogExponent N rs.1 := by linarith
  have hblow : (1/4 : ℝ) < primeLogExponent N rs.2 := by linarith
  have haup : primeLogExponent N rs.1 ≤ 1/20+(n : ℝ)*goldbachB9AlphaGridStep n := by
    rw [← goldbachB9AlphaGridPoint_eq_step, goldbachB9AlphaGridPoint_end hn]
    linarith
  have hbup : primeLogExponent N rs.2 ≤ 1/4+(n : ℝ)*goldbachB9BetaGridStep n := by
    rw [← goldbachB9BetaGridPoint_eq_step, goldbachB9BetaGridPoint_end hn]
    linarith
  obtain ⟨i, hi, hail, haiu⟩ := exists_nat_cell n (goldbachB9AlphaGridStep_pos hn) halow haup
  obtain ⟨j, hj, hbjl, hbju⟩ := exists_nat_cell n (goldbachB9BetaGridStep_pos hn) hblow hbup
  have hal : goldbachB9AlphaGridPoint n i < primeLogExponent N rs.1 := by
    simpa only [goldbachB9AlphaGridPoint_eq_step] using hail
  have hau : primeLogExponent N rs.1 ≤ goldbachB9AlphaGridPoint n (i+1) := by
    simpa only [goldbachB9AlphaGridPoint_eq_step] using haiu
  have hbl : goldbachB9BetaGridPoint n j < primeLogExponent N rs.2 := by
    simpa only [goldbachB9BetaGridPoint_eq_step] using hbjl
  have hbu : primeLogExponent N rs.2 ≤ goldbachB9BetaGridPoint n (j+1) := by
    simpa only [goldbachB9BetaGridPoint_eq_step] using hbju
  refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_, ⟨hal, hau, hbl, hbu⟩⟩
  classical
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_univ _, hlow.trans hau, hal.trans hfirst, hsecond.trans hbu, by dsimp; linarith⟩

theorem original_rectangle_subset {N : ℕ} (hN : 2 ≤ N)
    (ρ a₀ a₁ b₀ b₁ : ℝ) :
    (relaxedPairs N ρ).filter (LiuPairInLogRectangle N a₀ a₁ b₀ b₁) ⊆
      primeLogRectanglePairs N a₀ a₁ b₀ b₁ := by
  intro rs hrs
  obtain ⟨hsource, hrect⟩ := Finset.mem_filter.mp hrs
  have hp := (Finset.mem_filter.mp hsource).2
  have hrBounds := (primeLogExponent_mem_interval_iff
    (show 1 < N by omega) hp.1.pos a₀ a₁).mp ⟨hrect.1, hrect.2.1⟩
  have hsBounds := (primeLogExponent_mem_interval_iff
    (show 1 < N by omega) hp.2.1.pos b₀ b₁).mp ⟨hrect.2.2.1, hrect.2.2.2⟩
  rw [primeLogRectanglePairs, Finset.mem_product]
  constructor
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by
        simpa [rpowFloor] using Nat.le_floor hrBounds.2)), hp.1, hrBounds⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by
        simpa [rpowFloor] using Nat.le_floor hsBounds.2)), hp.2.1, hsBounds⟩

theorem original_kernel_le_grid (n N : ℕ) (hn : 0 < n) (hN : 2 ≤ N)
    {ρ h δ : ℝ} (hρ : 1 < ρ) (hδ : δ ≤ 1/4) (hh : h ≤ 1/20)
    (hw : 1+3*Real.log ρ/Real.log (N : ℝ) ≤ 1+h) :
    relaxedPairKernel N ρ δ ≤ grid (100/1327) n N h δ := by
  classical
  let rect := fun (q : Fin n × Fin n) => LiuPairInLogRectangle N
    (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
    (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1))
  have hfirst : relaxedPairKernel N ρ δ ≤
      ∑ rs ∈ relaxedPairs N ρ, ∑ q ∈ cells (100/1327) n h,
        if rect q rs then fouvryG9RelaxedIntegralCorner n δ q * (1/((rs.1 : ℝ)*rs.2)) else 0 := by
    apply Finset.sum_le_sum
    intro rs hrs
    obtain ⟨q, hq, hrect⟩ := original_cover n N hn hN hρ hh hw hrs
    have hp := (Finset.mem_filter.mp hrs).2
    have hc := fouvryG9RelaxedIntegral_term_le_corner hn hN hρ hδ q rs hrect hp.1 hp.2.1
    have hsingle := Finset.single_le_sum (s := cells (100/1327) n h)
      (f := fun q => if rect q rs then fouvryG9RelaxedIntegralCorner n δ q *
        (1/((rs.1 : ℝ)*rs.2)) else 0) (fun q _ => by
          split_ifs
          · exact mul_nonneg (fouvryG9RelaxedIntegral_corner_pos hn hδ q).le (by positivity)
          · exact le_rfl) hq
    rw [ite_eq_left hrect] at hsingle
    exact hc.trans hsingle
  apply hfirst.trans
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q _
  change (∑ rs ∈ relaxedPairs N ρ, if rect q rs then _ else 0) ≤ _
  rw [← Finset.sum_filter]
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left _ (fouvryG9RelaxedIntegral_corner_pos hn hδ q).le)
  rw [← sum_primeLogRectanglePairs_eq_primeReciprocalLogRectangle]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (original_rectangle_subset hN ρ _ _ _ _) (fun _ _ _ => by positivity)

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryEventual

noncomputable section

open scoped BigOperators Topology

open Filter Finset

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

open MathlibNt.SieveTheory.PrimeReciprocalLogRectangle

open MathlibNt.SieveTheory.PrimeReciprocalLogScale

namespace OriginalU8.Weighted

theorem original_kernel_le_upperSum_eventually
    (n : ℕ) (hn : 0 < n) (ρ h δ η : ℝ) (hρ : 1 < ρ)
    (hh : 0 < h) (hhsmall : h ≤ 1/20) (hδ : δ ≤ 1/4) (hη : 0 < η) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      relaxedPairKernel N ρ δ ≤ upperSum (100/1327) n h δ + η := by
  have hc := (Metric.tendsto_nhds.1
    (fixed_grid_tendsto (100/1327) n hn h δ)) η hη
  have he : ∀ᶠ N : ℕ in atTop,
      relaxedPairKernel N ρ δ ≤ upperSum (100/1327) n h δ + η := by
    filter_upwards [hc, fouvryG9RelaxedIntegral_curve_eventually ρ h hρ hh,
      eventually_ge_atTop (2 : ℕ)] with N hconv hw hN
    have habs : |grid (100/1327) n N h δ -
        upperSum (100/1327) n h δ| < η := by simpa only [Real.dist_eq] using hconv
    exact (original_kernel_le_grid n N hn hN hρ hδ hhsmall hw).trans
      (by have := (abs_lt.mp habs).2; linarith)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp he
  exact ⟨max 4 N₁, le_max_left _ _, fun N hN => hN₁ N ((le_max_right _ _).trans hN)⟩

theorem upperSum_delta {n : ℕ} (hn : 0 < n)
    (h : ℝ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1/8) :
    upperSum (100/1327) n h δ ≤
      (1+6*δ)*upperSum (100/1327) n h 0 := by
  unfold upperSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  have ha := goldbachB9AlphaGridPoint_pos n q.1
  have hb := goldbachB9BetaGridPoint_pos n q.2
  have ha' := (goldbachB9AlphaGridPoint_lt_succ (i := q.1) hn).le
  have hb' := (goldbachB9BetaGridPoint_lt_succ (i := q.2) hn).le
  have hm : 0 ≤ logarithmicRectangleMass
      (goldbachB9AlphaGridPoint n q.1) (goldbachB9AlphaGridPoint n (q.1+1))
      (goldbachB9BetaGridPoint n q.2) (goldbachB9BetaGridPoint n (q.2+1)) := by
    exact mul_nonneg (Real.log_nonneg ((one_le_div ha).mpr ha'))
      (Real.log_nonneg ((one_le_div hb).mpr hb'))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (fouvryG9RelaxedIntegral_corner_delta hn hδ0 hδ q) hm

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryLimit

noncomputable section

open MeasureTheory Set Filter

open scoped Interval Topology

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8.Weighted

theorem low_nonneg {a : ℝ} (ha : 1/20 ≤ a) (hab : a ≤ 1/10) : 0 ≤ low a := by
  rw [low_eq_setIntegral ha hab]
  apply setIntegral_nonneg measurableSet_source
  intro x hx
  exact (fouvryG9WeightedIntegrand_bounds (source_subset_ambient ha hx)).1

theorem original_kernel_final (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1/4 ∧
      ∃ ρ₀ : ℝ, 1 < ρ₀ ∧ ρ₀ ≤ 5/4 ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ →
          ∀ ρ : ℝ, 1 < ρ → ρ ≤ ρ₀ →
            ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
              ρ^3 * relaxedPairKernel N ρ δ ≤
                (9/5 : ℝ)*low (100/1327) + τ := by
  let B : ℝ := (9/5 : ℝ)*low (100/1327)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (low_nonneg (by norm_num) (by norm_num))
  let s : ℝ := min (1/4) (τ/(100*(B+1)))
  have hs : 0 < s := lt_min (by norm_num) (div_pos hτ (by positivity))
  have hsquarter : s ≤ 1/4 := min_le_left _ _
  have hs1 : s ≤ 1 := by linarith
  have hpay : 6*s*(B+1) ≤ τ := by
    have he := (le_div_iff₀ (show 0 < 100*(B+1) by positivity)).mp
      (min_le_right (1/4 : ℝ) (τ/(100*(B+1))))
    change s*(100*(B+1)) ≤ τ at he
    nlinarith [mul_nonneg hs.le (show 0 ≤ B+1 by positivity)]
  obtain ⟨n, hn, h, hh, hhsmall, hU⟩ :=
    exists_upperSum_le_low_add (a := (100/1327 : ℝ)) (by norm_num) (by norm_num) s hs
  change upperSum (100/1327) n h 0 ≤ B+s at hU
  refine ⟨s/6, by positivity, by linarith, 1+s/10, by linarith, by linarith, ?_⟩
  intro δ hδ0 hδ ρ hρ hρu
  have hδsmall : δ ≤ 1/8 := by linarith
  have hd : 1+6*δ ≤ 1+s := by linarith
  have hρ0 : 0 ≤ ρ := by linarith
  have hcube : ρ^3 ≤ 1+s := by
    have hc := fouvryG9MainScalar_cube
      (show 0 ≤ s/10 by positivity) (show s/10 ≤ 1 by linarith)
    have hm : ρ^3 ≤ (1+s/10)^3 := pow_le_pow_left₀ hρ0 hρu 3
    linarith
  have hUδ : upperSum (100/1327) n h δ ≤ (1+s)*(B+s) := by
    calc
      _ ≤ (1+6*δ)*upperSum (100/1327) n h 0 :=
        upperSum_delta hn h hδ0 hδsmall
      _ ≤ (1+6*δ)*(B+s) := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ (1+s)*(B+s) := mul_le_mul_of_nonneg_right hd (by positivity)
  obtain ⟨N₀, _, hN₀⟩ := original_kernel_le_upperSum_eventually
    n hn ρ h δ s hρ hh hhsmall (by linarith) hs
  refine ⟨N₀, ?_⟩
  intro N hN
  have hK : relaxedPairKernel N ρ δ ≤ (1+s)*(B+s)+s :=
    (hN₀ N hN).trans (by linarith)
  have hs2 : s^2 ≤ s := by nlinarith
  have hinner : (1+s)*(B+s)+s ≤ (1+s)*B+3*s := by nlinarith
  have hBs2 : s^2*B ≤ s*B := mul_le_mul_of_nonneg_right hs2 hB
  have hbudget : (1+s)*((1+s)*(B+s)+s) ≤ B+6*s*(B+1) := by
    have hm := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 1+s by positivity)
    nlinarith [mul_nonneg hs.le hB]
  calc
    _ ≤ ρ^3*((1+s)*(B+s)+s) := mul_le_mul_of_nonneg_left hK (pow_nonneg hρ0 3)
    _ ≤ (1+s)*((1+s)*(B+s)+s) :=
      mul_le_mul_of_nonneg_right hcube (by positivity)
    _ ≤ B+6*s*(B+1) := hbudget
    _ ≤ B+τ := by linarith

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryFTC

noncomputable section

open MeasureTheory Set Filter

open scoped Interval Topology

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8.Weighted

private theorem wu1830_inner_domain_pos {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (1/3)) (hv : v ∈ Icc (1/3 : ℝ) ((1-u)/2)) :
    0 < v ∧ 0 < 1-u-v := by
  constructor <;> linarith [hu.2, hv.1, hv.2]

theorem inner_eq {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (1 / 3 : ℝ)) :
    (∫ v in (1 / 3 : ℝ)..((1 - u) / 2),
      1 / (u * v * (1 - u - v))) =
      Real.log ((1 - u - (1 / 3 : ℝ)) / (1 / 3 : ℝ)) /
        (u * (1 - u)) := by
  have hle : (1 / 3 : ℝ) ≤ (1 - u) / 2 :=
    by linarith [hu.2]
  have hu_pos : 0 < u := by
    exact hu.1
  have hu_one_pos : 0 < 1 - u := by
    linarith [hu.2]
  have hleft : IntervalIntegrable (fun v : ℝ => v⁻¹) volume
      (1 / 3 : ℝ) ((1 - u) / 2) := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro v hv
      rw [uIcc_of_le hle] at hv
      exact (wu1830_inner_domain_pos hu hv).1.ne'
    · exact continuousOn_id
  have hright : IntervalIntegrable (fun v : ℝ => (1 - u - v)⁻¹) volume
      (1 / 3 : ℝ) ((1 - u) / 2) := by
    apply intervalIntegral.intervalIntegrable_inv
    · intro v hv
      rw [uIcc_of_le hle] at hv
      exact (wu1830_inner_domain_pos hu hv).2.ne'
    · exact continuousOn_const.sub continuousOn_id
  have hreflect :
      (∫ v in (1 / 3 : ℝ)..((1 - u) / 2), (1 - u - v)⁻¹) =
        ∫ v in (1 - u) - ((1 - u) / 2)..(1 - u) - (1 / 3 : ℝ), v⁻¹ := by
    simpa only using
      (intervalIntegral.integral_comp_sub_left
        (f := fun v : ℝ => v⁻¹) (a := (1 / 3 : ℝ))
        (b := (1 - u) / 2) (1 - u))
  have hhalf_pos : 0 < (1 - u) / 2 := by
    positivity
  have htail_pos : 0 < 1 - u - (1 / 3 : ℝ) := by
    linarith [hu.2]
  have hratio_left_pos : 0 < ((1 - u) / 2) / (1 / 3 : ℝ) := by
    exact div_pos hhalf_pos (by norm_num : (0 : ℝ) < 1/3)
  have hratio_right_pos :
      0 < (1 - u - (1 / 3 : ℝ)) / ((1 - u) / 2) := by
    exact div_pos htail_pos hhalf_pos
  have hmul :
      (((1 - u) / 2) / (1 / 3 : ℝ)) *
          ((1 - u - (1 / 3 : ℝ)) / ((1 - u) / 2)) =
        (1 - u - (1 / 3 : ℝ)) / (1 / 3 : ℝ) := by
    field_simp [(by norm_num : (0 : ℝ) < 1/3).ne', hhalf_pos.ne']
  calc
    (∫ v in (1 / 3 : ℝ)..((1 - u) / 2), 1 / (u * v * (1 - u - v))) =
        ∫ v in (1 / 3 : ℝ)..((1 - u) / 2),
          (1 / (u * (1 - u))) * (v⁻¹ + (1 - u - v)⁻¹) := by
            apply intervalIntegral.integral_congr
            intro v hv
            rw [uIcc_of_le hle] at hv
            have hpos := wu1830_inner_domain_pos hu hv
            field_simp [hu_pos.ne', hu_one_pos.ne', hpos.1.ne', hpos.2.ne']
            ring
    _ = (1 / (u * (1 - u))) *
        (∫ v in (1 / 3 : ℝ)..((1 - u) / 2),
          (v⁻¹ + (1 - u - v)⁻¹)) := by
            rw [intervalIntegral.integral_const_mul]
    _ = (1 / (u * (1 - u))) *
        ((∫ v in (1 / 3 : ℝ)..((1 - u) / 2), v⁻¹) +
          ∫ v in (1 / 3 : ℝ)..((1 - u) / 2), (1 - u - v)⁻¹) := by
            rw [intervalIntegral.integral_add hleft hright]
    _ = (1 / (u * (1 - u))) *
        (Real.log (((1 - u) / 2) / (1 / 3 : ℝ)) +
          Real.log ((1 - u - (1 / 3 : ℝ)) / ((1 - u) / 2))) := by
            rw [integral_inv_of_pos (by norm_num : (0 : ℝ) < 1/3) hhalf_pos]
            rw [hreflect]
            rw [show (1 - u) - ((1 - u) / 2) = (1 - u) / 2 by ring]
            rw [integral_inv_of_pos hhalf_pos htail_pos]
    _ = (1 / (u * (1 - u))) *
        Real.log
          ((((1 - u) / 2) / (1 / 3 : ℝ)) *
            ((1 - u - (1 / 3 : ℝ)) / ((1 - u) / 2))) := by
            rw [← Real.log_mul hratio_left_pos.ne' hratio_right_pos.ne']
    _ = (1 / (u * (1 - u))) *
        Real.log ((1 - u - (1 / 3 : ℝ)) / (1 / 3 : ℝ)) := by
            rw [hmul]
    _ = Real.log ((1 - u - (1 / 3 : ℝ)) / (1 / 3 : ℝ)) /
        (u * (1 - u)) := by
            simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]

theorem inner_eq_log {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (1 / 3)) :
    (∫ v in (1 / 3 : ℝ)..((1 - u) / 2), 1 / (u * v * (1 - u - v))) =
      Real.log (2 - 3 * u) / (u * (1 - u)) := by
  rw [inner_eq hu]
  congr 2
  ring

theorem inner_weighted_eq {u : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) (1 / 3)) :
    (∫ v in (1 / 3 : ℝ)..((1 - u) / 2),
      1 / (u * v * (1 - u - v) * (1 - u))) =
      Real.log (2 - 3 * u) / (u * (1 - u)^2) := by
  have heq (v : ℝ) : 1 / (u * v * (1 - u - v) * (1 - u)) =
      (1 / (u * v * (1 - u - v))) * (1 / (1 - u)) := by
    simp only [one_div, mul_inv]
  simp_rw [heq]
  rw [intervalIntegral.integral_mul_const, inner_eq_log hu]
  have hu0 : u ≠ 0 := by linarith [hu.1]
  have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
  field_simp [hu0, hu1]

theorem low_eq_single {a : ℝ} (ha : 0 < a) (hab : a ≤ 1/10) :
    low a = ∫ u in a..(1/10 : ℝ), Real.log (2-3*u)/(u*(1-u)^2) := by
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  exact inner_weighted_eq ⟨ha.trans_le hu.1, by linarith [hu.2]⟩

theorem original_low_eq_single :
    low (100/1327) = ∫ u in (100/1327 : ℝ)..(1/10),
      Real.log (2-3*u)/(u*(1-u)^2) := low_eq_single (by norm_num) (by norm_num)

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryConsumer

noncomputable section

open Finset

open MathlibNt.SieveTheory

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace OriginalU8.Weighted

theorem original_mass_integral (τ ζ : ℝ) (hτ : 0 < τ) (hζ : 0 < ζ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1/4 ∧
      ∃ ρ₀ : ℝ, 1 < ρ₀ ∧ ρ₀ ≤ 5/4 ∧
        ∀ δ : ℝ, 0 ≤ δ → δ ≤ δ₀ → ∀ ρ : ℝ, 1 < ρ → ρ ≤ ρ₀ →
          ∀ e : ℝ, 0 < e → ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) →
            (∑ k ∈ U8Literal.occupied N e ρ,
              rectangleMass N ρ k / Real.log (level N ρ δ k)) ≤
              (1+ζ)*((9/5 : ℝ)*low (100/1327)+τ)*((N : ℝ)/Real.log (N : ℝ)^2) := by
  obtain ⟨δ₀,hδ₀,hδ₀u,ρ₀,hρ₀,hρ₀u,hK⟩ := original_kernel_final τ hτ
  refine ⟨δ₀,hδ₀,hδ₀u,ρ₀,hρ₀,hρ₀u,?_⟩
  intro δ hδ0 hδ ρ hρ hρu e he
  obtain ⟨Nk,hNk⟩ := hK δ hδ0 hδ ρ hρ hρu
  obtain ⟨Nm,hNm⟩ := original_rectangleMass_le_kernel he hρ (hρu.trans hρ₀u)
    (hδ.trans_lt hδ₀u) hζ
  refine ⟨max Nm (Nk : ℝ), fun N hN => ?_⟩
  have hk := hNk N (by exact_mod_cast (le_max_right _ _).trans hN)
  have hm := hNm N ((le_max_left _ _).trans hN)
  have hc : 0 ≤ (1+ζ)*((N : ℝ)/Real.log (N : ℝ)^2) := by positivity
  calc
    _ ≤ _ := hm
    _ = ((1+ζ)*((N : ℝ)/Real.log (N : ℝ)^2))*(ρ^3*relaxedPairKernel N ρ δ) := by ring
    _ ≤ ((1+ζ)*((N : ℝ)/Real.log (N : ℝ)^2))*((9/5 : ℝ)*low (100/1327)+τ) :=
      mul_le_mul_of_nonneg_left hk hc
    _ = _ := by ring

theorem physicalSmall_integral (τ ζ θ : ℝ) (hτ : 0 < τ) (hζ : 0 < ζ) (hθ : 0 < θ) :
    ∃ η : ℝ, 0 < η ∧ η < 1/8 ∧
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1/4 ∧
        ∃ ρ₀ : ℝ, 1 < ρ₀ ∧ ρ₀ ≤ 5/4 ∧
          ∀ (A : ℕ) (δ ε e ρ σ : ℝ),
            0 < ε → ε < 100/1327 → ε < δ → δ ≤ δ₀ →
            0 < e → e ≤ 1 → 1 < ρ → ρ ≤ ρ₀ → 0 < σ →
            ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
              ((U8Literal.physicalSmall N).card : ℝ) ≤
                4*(1+θ)*(1+ζ)*SingularSeries.liuSingularSeries N *
                  ((9/5 : ℝ)*low (100/1327)+τ)*((N : ℝ)/Real.log (N : ℝ)^2) +
                  σ*(N : ℝ)/Real.log (N : ℝ)^A + (U8Literal.smallPrefix N e).card := by
  obtain ⟨η,hη,hηu,hP⟩ := physicalSmall_normalized θ hθ
  obtain ⟨δ₀,hδ₀,hδ₀u,ρ₀,hρ₀,hρ₀u,hM⟩ := original_mass_integral τ ζ hτ hζ
  refine ⟨η,hη,hηu,δ₀,hδ₀,hδ₀u,ρ₀,hρ₀,hρ₀u,?_⟩
  intro A δ ε e ρ σ hε hεa hεδ hδ he he1 hρ hρu hσ
  have hδ0 : 0 ≤ δ := hε.le.trans hεδ.le
  obtain ⟨Np,hNp⟩ := hP A δ ε e ρ σ hε hεa hεδ (hδ.trans_lt hδ₀u)
    he he1 hρ (hρu.trans hρ₀u) hσ
  obtain ⟨Nm,hNm⟩ := hM δ hδ0 hδ ρ hρ hρu e he
  refine ⟨max Np Nm, fun N hN hEven => ?_⟩
  have hp := hNp N ((le_max_left _ _).trans hN) hEven
  have hm := hNm N ((le_max_right _ _).trans hN)
  have hS := (SingularSeries.liuSingularSeries_pos N).le
  have hc : 0 ≤ 4*(1+θ)*SingularSeries.liuSingularSeries N := by positivity
  apply hp.trans
  apply add_le_add _ le_rfl
  apply add_le_add _ le_rfl
  calc
    _ ≤ (4*(1+θ)*SingularSeries.liuSingularSeries N)*
        ((1+ζ)*((9/5 : ℝ)*low (100/1327)+τ)*((N : ℝ)/Real.log (N : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hm hc
    _ = _ := by ring

end OriginalU8.Weighted

end

end

section

-- Source: OriginalBoundaryClosed

noncomputable section

open MeasureTheory Set Filter Finset

open scoped Interval Topology

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

open MathlibNt.SieveTheory.LiuWeight

namespace OriginalU8.Weighted

theorem outer_integrable {a : ℝ} (ha : 0 < a) (hab : a ≤ 1/10) :
    IntervalIntegrable (fun u => ∫ v in (1/3 : ℝ)..((1-u)/2),
      1/(u*v*(1-u-v)*(1-u))) volume a (1/10) := by
  have hc : ContinuousOn (fun u : ℝ => Real.log (2-3*u)/(u*(1-u)^2)) (Icc a (1/10)) := by
    apply ContinuousOn.div
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
        (fun u hu => by change 2-3*u ≠ 0; linarith [hu.2]))
      (continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).pow 2))
    intro u hu
    change u*(1-u)^2 ≠ 0
    exact mul_ne_zero (by linarith [hu.1]) (pow_ne_zero 2 (by linarith [hu.2]))
  have hi : IntervalIntegrable (fun u : ℝ => Real.log (2-3*u)/(u*(1-u)^2))
      volume a (1/10) := hc.intervalIntegrable_of_Icc hab
  apply hi.congr
  intro u hu
  rw [uIoc_of_le hab] at hu
  exact (inner_weighted_eq ⟨ha.trans hu.1, by linarith [hu.2]⟩).symm

end OriginalU8.Weighted

end

end

section

-- Source: U8OriginalSmallIntegral

noncomputable section

open scoped Interval

namespace OriginalU8.Weighted

open MathlibNt.SieveTheory

def originalSmallIntegral : ℝ := (9/10) *
  ∫ x in (100/1327 : ℝ)..(1/10), Real.log (2-3*x)/(x*(1-x)^2)

private theorem wu1833_small_slack_bound {B s : ℝ} (hB : 0 ≤ B) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    (1+s)^2*(B+s) ≤ B+4*s*(B+1) := by
  have hs2 : s^2 ≤ s := by nlinarith
  have hs3 : s^3 ≤ s^2 := by nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs1)]
  have hBs := mul_le_mul_of_nonneg_left hs2 hB
  nlinarith

theorem physicalSmall_original_integral (σ : ℝ) (hσ : 0 < σ) :
    ∃ N0 : ℕ, ∀ N ≥ N0, Even N →
      ((U8Literal.physicalSmall N).card : ℝ) ≤
        (8*originalSmallIntegral+σ)*SingularSeries.liuSingularSeries N*
          (N : ℝ)/(Real.log N)^2 := by
  let B : ℝ := (9/5)*low (100/1327)
  have hB : 0 ≤ B := mul_nonneg (by norm_num) (low_nonneg (by norm_num) (by norm_num))
  let s : ℝ := min 1 (σ/(32*(B+1)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hcoeff : 4*(1+s)^2*(B+s) ≤ 4*B+σ/2 := by
    have hb := wu1833_small_slack_bound hB hs.le hs1
    have hp := (le_div_iff₀ (show 0 < 32*(B+1) by positivity)).mp
      (min_le_right (1 : ℝ) (σ/(32*(B+1))))
    change s*(32*(B+1)) ≤ σ at hp
    nlinarith
  obtain ⟨e,he,hehalf,Np,hprefix⟩ :=
    U8Literal.SmallProduct.smallPrefix_sigma_payment (σ/4) (by positivity)
  obtain ⟨η,hη,hηu,δ0,hδ0,hδ0u,ρ0,hρ0,hρ0u,hphysical⟩ :=
    physicalSmall_integral s s s hs hs hs
  let δ : ℝ := δ0/2
  let ε : ℝ := min ((100/1327 : ℝ)/2) (δ/2)
  let ρ : ℝ := (1+ρ0)/2
  have hε : 0 < ε := lt_min (by norm_num) (by dsimp [δ]; positivity)
  have hεa : ε < (100/1327 : ℝ) := (min_le_left _ _).trans_lt (by norm_num)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (by dsimp [δ]; linarith)
  have hδ : δ ≤ δ0 := by dsimp [δ]; linarith
  have hρ : 1 < ρ := by dsimp [ρ]; linarith
  have hρu : ρ ≤ ρ0 := by dsimp [ρ]; linarith
  have hS0 := SingularSeries.liuUniversalProduct_pos
  obtain ⟨Nm,hmass⟩ := hphysical 2 δ ε e ρ ((σ/4)*SingularSeries.liuUniversalProduct)
    hε hεa hεδ hδ he (by linarith) hρ hρu (by positivity)
  refine ⟨max Np ⌈Nm⌉₊, ?_⟩
  intro N hN hEven
  have hNp : Np ≤ N := (le_max_left _ _).trans hN
  have hNm : Nm ≤ (N : ℝ) := (Nat.le_ceil Nm).trans
    (by exact_mod_cast ((le_max_right Np ⌈Nm⌉₊).trans hN))
  have hP := hprefix N hNp hEven
  have hM := hmass N hNm hEven
  let scale : ℝ := SingularSeries.liuSingularSeries N*(N : ℝ)/(Real.log N)^2
  have hS := SingularSeries.liuSingularSeries_pos N
  have hscale : 0 ≤ scale := by dsimp [scale]; positivity
  have hmain : 4*(1+s)*(1+s)*SingularSeries.liuSingularSeries N*(B+s)*
      ((N : ℝ)/(Real.log N)^2) ≤ (4*B+σ/2)*scale := by
    calc
      _ = (4*(1+s)^2*(B+s))*scale := by dsimp [scale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff hscale
  have herr : ((σ/4)*SingularSeries.liuUniversalProduct)*(N : ℝ)/(Real.log N)^2 ≤
      (σ/4)*scale := by
    calc
      _ = ((σ/4)*SingularSeries.liuUniversalProduct)*((N : ℝ)/(Real.log N)^2) := by ring
      _ ≤ ((σ/4)*SingularSeries.liuSingularSeries N)*((N : ℝ)/(Real.log N)^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (SingularSeries.liuUniversalProduct_le_liuSingularSeries N) (by positivity)) (by positivity)
      _ = _ := by dsimp [scale]; ring
  have hpref : ((U8Literal.smallPrefix N e).card : ℝ) ≤ (σ/4)*scale := by
    calc
      _ ≤ _ := hP
      _ = _ := by dsimp [scale]; ring
  calc
    _ ≤ _ := hM
    _ ≤ (4*B+σ/2)*scale+(σ/4)*scale+(σ/4)*scale := by
      exact add_le_add (add_le_add hmain herr) hpref
    _ = _ := by
      dsimp [B,scale,originalSmallIntegral]
      rw [original_low_eq_single]
      ring

end OriginalU8.Weighted

end

end

section

-- Source: U8SymbolicSmallGain

noncomputable section

open MeasureTheory Set

open scoped Interval

namespace OriginalU8.SymbolicSmallGain

def a : ℝ := 100/1327

def b : ℝ := 1/10

def L : ℝ := ∫ t in a..b, Real.log (2-3*t)/(t*(1-t))

theorem I_literal : Weighted.originalSmallIntegral =
    (9/10 : ℝ) * ∫ t in a..b, Real.log (2-3*t)/(t*(1-t)^2) := rfl

theorem a_lt_b : a < b := by norm_num [a,b]

private theorem wu1834_domain {t : ℝ} (ht : t ∈ Icc a b) :
    0 < t ∧ 0 < 1-t ∧ (17/10 : ℝ) ≤ 2-3*t := by
  dsimp [a,b] at ht
  constructor
  · linarith [ht.1]
  constructor <;> linarith [ht.2]

theorem integrand_identity {t : ℝ} (ht : t ∈ Icc a b) :
    Real.log (2-3*t)/(t*(1-t)) -
      (9/10 : ℝ)*(Real.log (2-3*t)/(t*(1-t)^2)) =
      (b-t)*Real.log (2-3*t)/(t*(1-t)^2) := by
  obtain ⟨ht0,ht1,_⟩ := wu1834_domain ht
  dsimp [b]
  field_simp [ht0.ne',ht1.ne']
  ring

theorem weighted_integrable :
    IntervalIntegrable (fun t => Real.log (2-3*t)/(t*(1-t)^2)) volume a b := by
  have hi : IntervalIntegrable (fun u => ∫ v in (1/3 : ℝ)..((1-u)/2),
      1/(u*v*(1-u-v)*(1-u))) volume a b :=
    Weighted.outer_integrable (a := a) (by norm_num [a]) a_lt_b.le
  apply hi.congr
  intro t ht
  rw [uIoc_of_le a_lt_b.le] at ht
  exact Weighted.inner_weighted_eq ⟨(by norm_num [a] : (0 : ℝ) < a).trans ht.1,
    by dsimp [b] at ht; linarith [ht.2]⟩

theorem old_integrable :
    IntervalIntegrable (fun t => Real.log (2-3*t)/(t*(1-t))) volume a b := by
  have hi := weighted_integrable.mul_continuousOn
    (show ContinuousOn (fun t : ℝ => 1-t) (uIcc a b) by fun_prop)
  apply hi.congr
  intro t ht
  rw [uIoc_of_le a_lt_b.le] at ht
  obtain ⟨ht0,ht1,_⟩ := wu1834_domain ⟨ht.1.le,ht.2⟩
  dsimp only
  field_simp [ht0.ne',ht1.ne']

theorem gain_integrable :
    IntervalIntegrable (fun t => (b-t)*Real.log (2-3*t)/(t*(1-t)^2)) volume a b := by
  have hi := weighted_integrable.mul_continuousOn
    (show ContinuousOn (fun t : ℝ => b-t) (uIcc a b) by fun_prop)
  apply hi.congr
  intro t _
  dsimp only
  ring

theorem gain_identity : 2*(L-Weighted.originalSmallIntegral) =
    2 * ∫ t in a..b, (b-t)*Real.log (2-3*t)/(t*(1-t)^2) := by
  rw [I_literal,L,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub old_integrable (weighted_integrable.const_mul (9/10))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le a_lt_b.le] at ht
  exact integrand_identity ht

theorem log_lower {t : ℝ} (ht : t ∈ Icc a b) :
    (7/17 : ℝ) ≤ Real.log (2-3*t) := by
  have hu := (wu1834_domain ht).2.2
  have hu0 : 0 < 2-3*t := by linarith
  have hinv : (2-3*t)⁻¹ ≤ (10/17 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hu0).mpr
    linarith
  have hlog := Real.one_sub_inv_le_log_of_pos hu0
  linarith

end OriginalU8.SymbolicSmallGain

end

end

section

-- Source: StaircaseActualKernel

open Set MeasureTheory QuarterTrim Wu2008DoubleSieve

open scoped Classical

namespace StaircaseActual

noncomputable section

def NodeCertificate (δ : ℝ) : Prop :=
  ∀ r ∈ Wu08Staircase.table, r.2.2 ≤ wuImprovementLimit false δ r.2.1

theorem domain_eq {t : ℝ} (ht : 0 ≤ t) : StaircaseShrink.domain t =
    {v : ℝ × ℝ | truncatedSixthLowerAdmissibleRegion t v.1 v.2} := by
  ext v
  rcases v with ⟨x,y⟩
  rw [StaircaseShrink.domain_iff]
  change (alpha ≤ x ∧ x ≤ beta ∧ beta ≤ y ∧ y ≤ (1/2-t)/2 ∧
    x+y ≤ 1/2-t-2*alpha) ↔
    (alpha ≤ x ∧ x ≤ beta ∧ beta ≤ y ∧ y ≤ 1/2-3*alpha ∧
      x+y ≤ 1/2-t-2*alpha) ∧ y ≤ (1/2-t)/2
  constructor
  · rintro ⟨ha,hb,hc,hd,he⟩
    exact ⟨⟨ha,hb,hc,by linarith,he⟩,hd⟩
  · rintro ⟨⟨ha,hb,hc,_,he⟩,hd⟩
    exact ⟨ha,hb,hc,hd,he⟩

theorem region_mono {δ t x y : ℝ} (h : δ ≤ t)
    (hv : truncatedSixthLowerAdmissibleRegion t x y) :
    truncatedSixthLowerAdmissibleRegion δ x y := by
  rcases hv with ⟨⟨ha,hb,hc,he,hf⟩,hg⟩
  refine ⟨⟨ha,hb,hc,he,?_⟩,?_⟩ <;>
    unfold truncatedSixthLowerC at * <;> linarith

theorem denominator_pos {δ x y : ℝ} (hδ : 0 ≤ δ)
    (hv : truncatedSixthLowerAdmissibleRegion δ x y) :
    0 < x*y*(truncatedSixthLowerC δ-x-y) := by
  have hb := truncatedSixthLower_region_bounds hδ hv.1
  have ha := truncatedSixthLower_parameters.1
  exact mul_pos (mul_pos hb.1 hb.2.1) (by linarith [hb.2.2.1])

def uniformKernel (t : ℝ) (v : ℝ × ℝ) : ℝ :=
  if v ∈ StaircaseShrink.domain t then kernel Wu08Staircase.profile v.1 v.2 else 0

theorem uniform_nonneg {t : ℝ} (ht : 0 ≤ t) (v : ℝ × ℝ) :
    0 ≤ uniformKernel t v := by
  unfold uniformKernel
  split_ifs with hv
  · exact (StaircaseShrink.kernel_bounds (StaircaseShrink.domain_subset ht hv)).1
  · exact le_rfl

theorem profile_lower {δ t x y : ℝ} (ht : 0 < t) (ht' : t ≤ 1/1000)
    (hδ : 0 < δ) (hδt : δ ≤ t/2) (hn : NodeCertificate δ)
    (hv : (x,y) ∈ StaircaseShrink.domain t) :
    Wu08Staircase.profile (u x y) ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ x y) := by
  have hm : AntitoneOn (wuImprovementLimit false δ) (Icc 2 (41/10)) := by
    apply (wuImprovementLimit_lower_antitone hδ (by linarith)).mono
    intro s hs
    exact ⟨hs.1,by linarith [hs.2]⟩
  exact StaircaseShrink.profile_le_shifted_h (wuImprovementLimit false δ) hm
    (fun s hs => wuImprovementLimit_nonneg false hδ (by linarith)
      (by linarith [hs.1]) (by linarith [hs.2])) hn ht hδ hδt hv

theorem uniform_integrable {t : ℝ} (ht : 0 ≤ t) :
    Integrable (uniformKernel t) := by
  have hs : MeasurableSet (StaircaseShrink.domain t) := by
    rw [domain_eq ht]
    exact (truncatedSixthMass_regions_measurable t).2
  have hsub : StaircaseShrink.domain t ⊆ (Icc alpha beta) ×ˢ (Icc beta (1/4)) := by
    intro v hv
    have hh := (StaircaseShrink.domain_iff t v.1 v.2).1 hv
    exact ⟨hv.1,hh.2.2.1,by linarith [hh.2.2.2.1]⟩
  have hi : IntegrableOn (fun v : ℝ × ℝ => kernel Wu08Staircase.profile v.1 v.2)
      (StaircaseShrink.domain t) volume := by
    apply Measure.integrableOn_of_bounded (M := StaircaseShrink.bound)
      (ne_of_lt (lt_of_le_of_lt (measure_mono hsub)
        (isCompact_Icc.prod isCompact_Icc).measure_lt_top))
      Wu08Staircase.measurable_kernel.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hs] with v hv
    have hb := StaircaseShrink.kernel_bounds (StaircaseShrink.domain_subset ht hv)
    rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
    exact hb.2
  exact (integrable_indicator_iff hs).2 hi

end

end StaircaseActual

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeNonunitRoughPurification

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset

open scoped Classical

def profileRough (x : Gamma16Profile) : Prop :=
  LiLiuPrereqBuchstab.Rough (x.2.1 : ℝ) x.2.2.2.2

noncomputable def roughFamily {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) :
    LabelledPhysical.Family Gamma16Profile N :=
  (sourceFamily N δ Δ V p j).restrictLabels profileRough

theorem roughFamily_test_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (test : Gamma16Profile → ℕ → ℝ) :
    (∑ x ∈ (roughFamily N δ Δ V p j).labels,
      ∑ q ∈ (roughFamily N δ Δ V p j).primes x, test x q) =
      ∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) j).filter profileRough,
        ∑ q ∈ actualRawFibre N δ p j x, test x q := by
  have h := sourceFamily_test_dictionary N δ Δ V p j
    (fun x q => if profileRough x then test x q else 0)
  simpa only [roughFamily, LabelledPhysical.Family.restrictLabels,
    LabelledPhysical.Family.primes, sum_filter, sum_ite_irrel, sum_const_zero] using h

theorem roughFamily_mass_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) :
    (roughFamily N δ Δ V p j).mass =
      ∑ x ∈ (actualProfiles N δ p (convolutionWuWindows N Δ V) j).filter profileRough,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          (actualRawFibre N δ p j x).card := by
  simpa only [LabelledPhysical.Family.mass, roughFamily,
    LabelledPhysical.Family.restrictLabels, sourceFamily, actualFamily, physicalFamily,
    sum_const, nsmul_eq_mul, mul_comm] using
    roughFamily_test_dictionary N δ Δ V p j
      (fun x _ => (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ))

def squareProfile (x : Gamma16Profile) : HighNonunit.Profile :=
  ⟨x.1,[x.2.2.2.1,x.2.2.1],x.2.1,x.2.2.2.2⟩

theorem squareProfile_cofactor (x : Gamma16Profile) :
    HighNonunit.cofactor (squareProfile x) = gamma16Cofactor x := by
  simp only [squareProfile, HighNonunit.cofactor, gamma16Cofactor,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem squareProfile_mask (N : ℕ) (x : Gamma16Profile) :
    (squareProfile x).1 * (squareProfile x).2.1.prod * N =
      x.1*x.2.2.2.1*x.2.2.1*N := by
  simp only [squareProfile, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem squareProfile_rough (x : Gamma16Profile) :
    HighNonunit.profileRough (squareProfile x) ↔ profileRough x := Iff.rfl

theorem masked_good_nonrough_square {N : ℕ} {Y : ℝ} {x : Gamma16Profile}
    (hs : Sifted (x.1*x.2.2.2.1*x.2.2.1*N) x.2.2.2.2 x.2.1)
    (hc : (gamma16Cofactor x).Coprime N) (hn : ¬ profileRough x)
    (hrel : ∀ r, r.Prime → r ∣ gamma16Cofactor x → r.Coprime N → Y ≤ (r : ℝ)) :
    LabelledPhysical.Sq (gamma16Cofactor x) Y := by
  have hs' : Sifted ((squareProfile x).1*(squareProfile x).2.1.prod*N)
      (squareProfile x).2.2.2 (squareProfile x).2.2.1 := by
    rw [squareProfile_mask]
    exact hs
  have h := HighNonunit.masked_good_nonrough_square hs'
    (by simpa only [squareProfile_cofactor] using hc)
    (fun h => hn ((squareProfile_rough x).mp h))
    (by simpa only [squareProfile_cofactor] using hrel)
  simpa only [squareProfile_cofactor] using h

theorem source_primeMass_rough_square_bad (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        (sourceFamily N δ Δ V p j).squareRawMass ((N : ℝ)^(wuLocalExponent k δ/10)) +
        (sourceFamily N δ Δ V p j).noncoprimePart.primeMass := by
  obtain ⟨T,hT,hu⟩ := actual_family_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  apply LabelledPhysical.Family.primeMass_le_restrict_add_square_add_bad
  intro x hx hc hn
  have hi := (hu N hN i Δ V hb p hp j).2.2 x hx
  exact masked_good_nonrough_square hi.2.1 hc hn hi.2.2

theorem source_prime_four_le_rough_square_bad (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 4, (roughFamily N δ Δ V p j).primeMass) +
        (∑ j : Fin 4, (sourceFamily N δ Δ V p j).squareRawMass
          ((N : ℝ)^(wuLocalExponent k δ/10))) +
        ∑ j : Fin 4, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass := by
  obtain ⟨T,hT,hu⟩ := source_primeMass_rough_square_bad k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  simpa only [sum_add_distrib] using
    sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => hu N hN i Δ V hb p hp j)

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeRoughMassFinite

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset LiLiuPrereqBuchstab

open scoped Classical

abbrev PrimeTuple := ℕ × ℕ × ℕ × ℕ

def tupleList (t : PrimeTuple) : List ℕ := [t.2.2.1,t.2.1,t.1,t.2.2.2]

def tupleProduct (d : ℕ) (t : PrimeTuple) : ℕ := d*t.2.2.1*t.2.1*t.1*t.2.2.2

def prefixOK (b c e : ℝ) (cs : List ℕ) (t : PrimeTuple) : Prop :=
  t.2.2.1 < t.2.1 ∧ t.2.1 < t.1 ∧
    [t.2.2.1,t.2.1,t.1].map (secondFunctionalMotherColour b c e) = cs.take 3

def lastOK (lo hi : ℝ) (t : PrimeTuple) : Prop :=
  t.2.2.2.Prime ∧ t.1 < t.2.2.2 ∧ lo ≤ (t.2.2.2 : ℝ) ∧ (t.2.2.2 : ℝ) ≤ hi

noncomputable def primeTuples (N : ℕ) (a b c e f lo hi : ℝ) (cs : List ℕ) :
    Finset PrimeTuple :=
  ((primeWindow N a f).product ((primeWindow N a f).product
    ((primeWindow N a f).product (range (N+1))))).filter fun t =>
      prefixOK b c e cs t ∧ lastOK lo hi t

theorem mem_primeTuples {N : ℕ} {a b c e f lo hi : ℝ} {cs : List ℕ} {t : PrimeTuple} :
    t ∈ primeTuples N a b c e f lo hi cs ↔
      t.1 ∈ primeWindow N a f ∧ t.2.1 ∈ primeWindow N a f ∧
      t.2.2.1 ∈ primeWindow N a f ∧ t.2.2.2 ≤ N ∧
      prefixOK b c e cs t ∧ lastOK lo hi t := by
  simp only [primeTuples, mem_filter, Finset.product_eq_sprod, mem_product,
    mem_range, Nat.lt_succ_iff]
  tauto

theorem tupleProduct_pos {N d : ℕ} {a b c e f lo hi : ℝ} {cs : List ℕ}
    (hd : 0 < d) {t : PrimeTuple} (ht : t ∈ primeTuples N a b c e f lo hi cs) :
    0 < tupleProduct d t := by
  obtain ⟨h3,h2,h1,_,_,hq⟩ := mem_primeTuples.mp ht
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd
    (mem_primeWindow.mp h1).1.pos) (mem_primeWindow.mp h2).1.pos)
    (mem_primeWindow.mp h3).1.pos) hq.1.pos

theorem cofactor_tuple (d n : ℕ) (t : PrimeTuple) :
    gamma16Cofactor ⟨d,t.1,t.2.1,t.2.2.1,n⟩ * t.2.2.2 = n*tupleProduct d t := by
  simp only [gamma16Cofactor, tupleProduct]
  ring

theorem residual_dictionary (N D p3 : ℕ) (hD : 0 < D) :
    ((range (N+1)).filter fun n => 2 ≤ n ∧ Rough (p3 : ℝ) n ∧ n*D ≤ N) =
      (roughNumbers ((N : ℝ)/D) p3).erase 1 :=
  HighNonunit.residual_dictionary N D p3 hD

theorem rough_atom_iff (N d n : ℕ) (t : PrimeTuple) (cs : List ℕ) (b c e lo hi : ℝ) :
    (2 ≤ n ∧ Sifted (d*t.2.2.1*t.2.1*N) n t.1 ∧
      prefixOK b c e cs t ∧ gamma16Cofactor ⟨d,t.1,t.2.1,t.2.2.1,n⟩*t.1 ≤ N) ∧
      lastOK lo hi t ∧ gamma16Cofactor ⟨d,t.1,t.2.1,t.2.2.1,n⟩*t.2.2.2 ≤ N ∧
      Rough (t.1 : ℝ) n ↔
    (prefixOK b c e cs t ∧ lastOK lo hi t) ∧
      2 ≤ n ∧ Rough (t.1 : ℝ) n ∧ n*tupleProduct d t ≤ N := by
  rw [← cofactor_tuple]
  constructor
  · rintro ⟨⟨hn,_,hp,_⟩,hq,hcap,hr⟩
    exact ⟨⟨hp,hq⟩,hn,hr,hcap⟩
  · rintro ⟨⟨hp,hq⟩,hn,hr,hcap⟩
    exact ⟨⟨hn,HighNonunit.rough_sifted _ _ _ hr,hp,
      (Nat.mul_le_mul_left _ hq.2.1.le).trans hcap⟩,hq,hcap,hr⟩

theorem tupleList_length (t : PrimeTuple) : (tupleList t).length = 4 := rfl

theorem tupleProduct_literal (d : ℕ) (t : PrimeTuple) :
    tupleProduct d t = d * (tupleList t).prod := by
  simp only [tupleProduct, tupleList, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

theorem rough_profiles_dictionary {i : ℕ} (N : ℕ) (W : Fin i → Finset ℕ)
    (a b c e f : ℕ → ℝ) (cs : List ℕ)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) :
    (∑ x ∈ profiles N W a b c e f cs, ∑ _q ∈ rawFibre N c e f cs x,
      if profileRough x then (convolutionCoeff W x.1 : ℝ) else 0) =
    ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
      ∑ t ∈ primeTuples N (a d) (b d) (c d) (e d) (f d)
        (lastLower c e cs d) (lastUpper e f cs d) cs,
        (((roughNumbers ((N : ℝ)/tupleProduct d t) t.1).erase 1).card : ℝ) := by
  have hres : ∀ d ∈ boxConvolutionSupport W,
      ∀ t ∈ primeTuples N (a d) (b d) (c d) (e d) (f d)
        (lastLower c e cs d) (lastUpper e f cs d) cs,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.1).erase 1).card : ℝ) =
        ∑ n ∈ range (N+1),
          if 2 ≤ n ∧ Rough (t.1 : ℝ) n ∧ n*tupleProduct d t ≤ N then 1 else 0 := by
    intro d hd' t ht
    rw [← residual_dictionary N _ _ (tupleProduct_pos (hd d hd') ht), sum_boole]
  simp only [profiles, sum_sigma, sum_filter]
  apply sum_congr rfl
  intro d hd'
  rw [sum_congr rfl (hres d hd'), mul_sum]
  simp only [mul_sum, primeTuples, sum_filter, Finset.product_eq_sprod, Finset.sum_product]
  apply sum_congr rfl
  intro p3 _
  apply sum_congr rfl
  intro p2 _
  apply sum_congr rfl
  intro p1 _
  simp only [rawFibre, sum_filter]
  simp_rw [HighNonunit.ite_sum_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro n _
  have ha := rough_atom_iff N d n (p3,p2,p1,q) cs (b d) (c d) (e d)
    (lastLower c e cs d) (lastUpper e f cs d)
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  apply if_congr
  · simpa only [and_assoc, prefixOK, lastOK, profileRough] using ha
  · rfl
  · rfl

noncomputable def actualPrimeTuples (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 4) (d : ℕ) : Finset PrimeTuple :=
  primeTuples N (wuLocalCutoff N δ d p.S) (wuLocalCutoff N δ d p.kappa1)
    (wuLocalCutoff N δ d p.kappa2) (wuLocalCutoff N δ d p.kappa3)
    (wuLocalCutoff N δ d p.s)
    (lastLower (fun d => wuLocalCutoff N δ d p.kappa2)
      (fun d => wuLocalCutoff N δ d p.kappa3) (FourPrimeUnit.word j) d)
    (lastUpper (fun d => wuLocalCutoff N δ d p.kappa3)
      (fun d => wuLocalCutoff N δ d p.s) (FourPrimeUnit.word j) d) (FourPrimeUnit.word j)

theorem rough_mass_tuple_dictionary {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) :
    (roughFamily N δ Δ V p j).mass =
    ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      ∑ t ∈ actualPrimeTuples N δ p j d,
        (((roughNumbers ((N : ℝ)/tupleProduct d t) t.1).erase 1).card : ℝ) := by
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ h => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) h
  rw [roughFamily_mass_dictionary]
  have hh := rough_profiles_dictionary N W
    (fun d => wuLocalCutoff N δ d p.S) (fun d => wuLocalCutoff N δ d p.kappa1)
    (fun d => wuLocalCutoff N δ d p.kappa2) (fun d => wuLocalCutoff N δ d p.kappa3)
    (fun d => wuLocalCutoff N δ d p.s) (FourPrimeUnit.word j) hd
  simpa only [actualProfiles, actualRawFibre, actualPrimeTuples, sum_filter,
    sum_ite_irrel, sum_const_zero, sum_const, nsmul_eq_mul, mul_comm, W] using hh

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeRoughMassScalar

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

noncomputable def legalPrimeTuples (N : ℕ) (δ : ℝ) (p : SecondFunctionalParameters)
    (j : Fin 4) (d : ℕ) : Finset PrimeTuple :=
  (actualPrimeTuples N δ p j d).filter fun t => tupleProduct d t * t.1 ≤ N

noncomputable def finiteBuchstabMain {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTuples N δ p j d,
      buchstab (log ((N : ℝ)/tupleProduct d t) / log t.1) *
        ((N : ℝ)/tupleProduct d t) / log t.1

noncomputable def finiteErrorMass {i : ℕ} (N : ℕ) (δ Δ : ℝ) (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) : ℝ :=
  ∑ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
    (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
    ∑ t ∈ legalPrimeTuples N δ p j d,
      ((N : ℝ)/tupleProduct d t) / log t.1

theorem legal_gate_iff (N d : ℕ) (t : PrimeTuple) (hD : 0 < tupleProduct d t) :
    tupleProduct d t * t.1 ≤ N ↔ (t.1 : ℝ) ≤ (N : ℝ)/tupleProduct d t := by
  rw [le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < tupleProduct d t)]
  simpa only [mul_comm] using
    (show tupleProduct d t * t.1 ≤ N ↔ (tupleProduct d t : ℝ) * t.1 ≤ N by
      exact_mod_cast Iff.rfl)

theorem rough_mass_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
        (roughFamily N δ Δ V p j).mass ≤
          finiteBuchstabMain N δ Δ V p j + τ * finiteErrorMass N δ Δ V p j := by
  have hη : 0 < wuLocalExponent k δ / 10 := by
    exact div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  obtain ⟨T,hT,hscalar⟩ := NonunitRoughUniform.uniform_upper hη hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  let W := convolutionWuWindows N Δ V
  have hd : ∀ d ∈ boxConvolutionSupport W, 0 < d :=
    fun _ h => boxConvolutionSupport_pos
      (fun _ _ hq => (mem_convolutionWuWindows.mp hq).1.pos) h
  have hterm : ∀ d ∈ boxConvolutionSupport W,
      ∀ t ∈ actualPrimeTuples N δ p j d,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.1).erase 1).card : ℝ) ≤
      if tupleProduct d t * t.1 ≤ N then
        (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.1)+τ) *
          ((N : ℝ)/tupleProduct d t)/log t.1 else 0 := by
    intro d hd' t ht
    have hD := tupleProduct_pos (hd d hd') ht
    have hD1 : (1 : ℝ) ≤ tupleProduct d t := by exact_mod_cast hD
    have hx : (N : ℝ)/tupleProduct d t ≤ N :=
      div_le_self (Nat.cast_nonneg N) hD1
    have hy := (HighNonunit.mother_window_lower (by omega : 2 ≤ N) hδ hδhi hb p hp hd'
      (mem_primeTuples.mp ht).1).2
    obtain ⟨hz,hu⟩ := hscalar N hN _ _ hx hy
    by_cases hg : tupleProduct d t * t.1 ≤ N
    · rw [ite_eq_left hg]
      exact hu ((legal_gate_iff N d t hD).mp hg)
    · rw [ite_eq_right hg, hz (lt_of_not_ge (fun h => hg ((legal_gate_iff N d t hD).mpr h)))]
      norm_num
  rw [rough_mass_tuple_dictionary]
  change (∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
    ∑ t ∈ actualPrimeTuples N δ p j d,
      (((roughNumbers ((N : ℝ)/tupleProduct d t) t.1).erase 1).card : ℝ)) ≤ _
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W, (convolutionCoeff W d : ℝ) *
        ∑ t ∈ actualPrimeTuples N δ p j d,
          if tupleProduct d t * t.1 ≤ N then
            (buchstab (log ((N : ℝ)/tupleProduct d t)/log t.1)+τ) *
              ((N : ℝ)/tupleProduct d t)/log t.1 else 0 := by
      apply sum_le_sum
      intro d hd'
      exact mul_le_mul_of_nonneg_left (sum_le_sum (hterm d hd')) (Nat.cast_nonneg _)
    _ = _ := by
      unfold finiteBuchstabMain finiteErrorMass legalPrimeTuples
      simp only [sum_filter, mul_sum, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro t _
      split_ifs <;> ring

theorem rough_mass_four_finite_buchstab (k : ℕ) {δ τ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hτ : 0 < τ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (∑ j : Fin 4, (roughFamily N δ Δ V p j).mass) ≤
          (∑ j : Fin 4, finiteBuchstabMain N δ Δ V p j) +
            τ * ∑ j : Fin 4, finiteErrorMass N δ Δ V p j := by
  obtain ⟨T,hT,h⟩ := rough_mass_finite_buchstab k hδ hδhi hτ
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  simpa only [sum_add_distrib, ← mul_sum] using
    sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => h N hN i Δ V hb p hp j)

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeErrorInputs

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real

open scoped Classical

theorem source_error_inputs (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let η := wuLocalExponent k δ / 10
      let H := max 1 (1/η)
      (∀ j : Fin 4,
        let L := sourceFamily N δ Δ V p j
        (∀ x ∈ L.labels, ∀ q, q.Prime → q ∣ L.cofactor x → q.Coprime N →
          (N : ℝ)^η ≤ (q : ℝ)) ∧
        (∀ e, (∑ x ∈ L.labels.filter (fun x => L.cofactor x = e), L.weight x) ≤ H^(k+3))) ∧
      (∀ Z : ℝ, 0 ≤ Z →
        (∑ j : Fin 4, closedSmall N δ p (convolutionWuWindows N Δ V) j Z) ≤
          4*H^(k+4)*Z) := by
  obtain ⟨T0,hT0,hm⟩ := source_all_multiplicities k hδ hδhi
  obtain ⟨T1,_,hu⟩ := actual_family_uniform k hδ hδhi
  refine ⟨max T0 T1, hT0.trans (le_max_left _ _), ?_⟩
  intro N hN i Δ V hb p hp
  have hm' := hm N ((le_max_left _ _).trans hN) i Δ V hb p hp
  have hu' := hu N ((le_max_right _ _).trans hN) i Δ V hb p hp
  refine ⟨?_, hm'.2.1⟩
  intro j
  exact ⟨fun x hx => ((hu' j).2.2 x hx).2.2, (hm'.1 j).2.2.1⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeExceptionBounds

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real Filter

open scoped Classical

theorem actualFamily_weightAt_prime {i N ell : ℕ} {δ : ℝ}
    (p : SecondFunctionalParameters) (W : Fin i → Finset ℕ) (j : Fin 4)
    (hd : ∀ d ∈ boxConvolutionSupport W, 0 < d) (hell : ell.Prime) :
    (actualFamily N δ p W j hd).weightAt ell =
      ∑ x ∈ actualProfiles N δ p W j, (convolutionCoeff W x.1 : ℝ) *
        ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card := by
  have ht := actualFamily_test_dictionary (N := N) (δ := δ) p W j hd
    (fun x q => if N-gamma16Cofactor x*q = ell then (convolutionCoeff W x.1 : ℝ) else 0)
  have hf (x : Gamma16Profile) (hx : x ∈ actualProfiles N δ p W j) :
      (actualRawFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell) =
        (actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell) := by
    rw [← (actualFamily_fibres p W j hd hx).2,
      (actualFamily_fibres p W j hd hx).1]
    ext q
    simp only [mem_filter]
    constructor
    · rintro ⟨hq, he⟩
      exact ⟨⟨hq, he ▸ hell⟩, he⟩
    · rintro ⟨⟨hq, _⟩, he⟩
      exact ⟨hq, he⟩
  change (∑ x ∈ (actualFamily N δ p W j hd).labels,
    (convolutionCoeff W x.1 : ℝ) *
      (((actualFamily N δ p W j hd).primes x).filter
        (fun q => N-gamma16Cofactor x*q = ell)).card) = _
  simp only [← sum_filter, sum_const, nsmul_eq_mul] at ht
  simp only [show ∀ a b : ℝ, a*b=b*a from mul_comm] at ht
  rw [ht]
  exact sum_congr rfl (fun x hx => by rw [hf x hx])

theorem sourceFamily_weightAt_prime {i N ell : ℕ} {δ Δ : ℝ} (V : Fin i → ℝ)
    (p : SecondFunctionalParameters) (j : Fin 4) (hell : ell.Prime) :
    (sourceFamily N δ Δ V p j).weightAt ell =
      ∑ x ∈ actualProfiles N δ p (convolutionWuWindows N Δ V) j,
        (convolutionCoeff (convolutionWuWindows N Δ V) x.1 : ℝ) *
          ((actualFibre N δ p j x).filter (fun q => N-gamma16Cofactor x*q = ell)).card :=
  actualFamily_weightAt_prime p _ j _ hell

theorem source_prime_weightAt_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      ∀ ell : ℕ, ell.Prime →
        (sourceFamily N δ Δ V p j).weightAt ell ≤
          (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) := by
  obtain ⟨T,hT,hm⟩ := source_multiplicities k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j ell hell
  rw [sourceFamily_weightAt_prime V p j hell]
  exact (hm N hN i Δ V hb p hp j).2 ell

theorem source_bad_primeMass_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
        (sourceFamily N δ Δ V p j).noncoprimePart.primeMass ≤
          (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_prime_weightAt_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j
  apply LabelledPhysical.Family.noncoprimePart_primeMass_le_log
    (sourceFamily N δ Δ V p j) (by have := hT.trans hN; omega) (by positivity)
  intro ell hell
  exact hm N hN i Δ V hb p hp j ell (Nat.prime_of_mem_primeFactors hell)

theorem source_bad_primeMass_four_log_uniform (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
        (∑ j : Fin 4, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass) ≤
          4 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) * log N / log 2 := by
  obtain ⟨T,hT,hm⟩ := source_bad_primeMass_log_uniform k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  calc
    _ ≤ ∑ _j : Fin 4, (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) *
        log N / log 2 := sum_le_sum (fun j _ => hm N hN i Δ V hb p hp j)
    _ = _ := by simp; ring

theorem source_squareRawMass_bound (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      ∀ Y : ℝ, 2 ≤ Y →
        (sourceFamily N δ Δ V p j).squareRawMass Y ≤
          (max 1 (1/(wuLocalExponent k δ / 10)))^(k+3) * N * (1+log N)/(Y-1) := by
  obtain ⟨T,hT,hm⟩ := source_all_multiplicities k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp j Y hY
  exact (sourceFamily N δ Δ V p j).squareRawMass_le hY (by positivity)
    ((hm N hN i Δ V hb p hp).1 j).2.2.1

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeExceptionPayment

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real Filter

open scoped Classical

theorem source_squareRawMass_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      (sourceFamily N δ Δ V p j).squareRawMass ((N : ℝ)^(wuLocalExponent k δ/10)) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+3)
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  obtain ⟨T0,hT04,hT0⟩ := source_squareRawMass_bound k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε
    (show 0 < 4*F by positivity) hη
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 0 (show (0 : ℝ) < 2 by norm_num) hη)
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  refine ⟨T,hT04.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2 : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  let Y := (N : ℝ)^η
  have hY : 2 ≤ Y := by simpa only [pow_zero, mul_one] using hT2 N hN2
  have hY0 : 0 < Y := by linarith
  have hYm : 0 < Y-1 := by linarith
  have hlog1 := hT3 N hN3
  have h0 := hT0 N hN0 i Δ V hb p hp j Y hY
  have hd : 1/(Y-1) ≤ 2/Y := by
    apply (div_le_div_iff₀ hYm hY0).mpr
    linarith
  change (sourceFamily N δ Δ V p j).squareRawMass Y ≤ _
  calc
    _ ≤ F*N*(1+log N)/(Y-1) := h0
    _ = (F*N*(1+log N))*(1/(Y-1)) := by ring
    _ ≤ (F*N*(1+log N))*(2/Y) := by
      apply mul_le_mul_of_nonneg_left hd
      have : 0 ≤ log (N : ℝ) := by linarith
      positivity
    _ ≤ (F*N*(2*log N))*(2/Y) := by
      gcongr
      linarith
    _ = (4*F)*N*log N^1/(N : ℝ)^η := by dsimp only [Y]; ring
    _ ≤ _ := hT1 N hN1 i Δ V hb

theorem source_squareRawMass_four_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).squareRawMass
        ((N : ℝ)^(wuLocalExponent k δ/10))) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := source_squareRawMass_payment k hδ hδhi
    (show 0 < ε/4 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp
  calc
    _ ≤ ∑ _j : Fin 4, ε/4 * boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ V) := sum_le_sum (fun j _ => hm N hN i Δ V hb p hp j)
    _ = _ := by simp; ring

theorem source_bad_primeMass_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      (sourceFamily N δ Δ V p j).noncoprimePart.primeMass ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) / log 2
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT1,hm⟩ := source_bad_primeMass_log_uniform k hδ hδhi
  obtain ⟨T2,_,ha⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε hC
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNpos : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by have := hT1.trans hN1; omega)
  apply (hm N hN1 i Δ V hb p hp j).trans
  have hpay := ha N hN2 i Δ V hb
  have hid : C * N * log N ^ 1 / (N : ℝ) ^ (1 : ℝ) =
      (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) * log N / log 2 := by
    rw [rpow_one, pow_one]
    dsimp [C]
    field_simp
  rw [hid] at hpay
  exact hpay

theorem source_bad_primeMass_four_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).noncoprimePart.primeMass) ≤
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  let C := 4 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) / log 2
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT1,hm⟩ := source_bad_primeMass_four_log_uniform k hδ hδhi
  obtain ⟨T2,_,ha⟩ := omega3_absolute_power_log_relative k 1 hδ hδhi hε hC
    (show (0 : ℝ) < 1 by norm_num)
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN1 := (le_max_left T1 T2).trans hN
  have hN2 := (le_max_right T1 T2).trans hN
  have hNpos : (N : ℝ) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by have := hT1.trans hN1; omega)
  apply (hm N hN1 i Δ V hb p hp).trans
  have hpay := ha N hN2 i Δ V hb
  have hid : C * N * log N ^ 1 / (N : ℝ) ^ (1 : ℝ) =
      4 * (max 1 (1/(wuLocalExponent k δ / 10)))^(k+4) * log N / log 2 := by
    rw [rpow_one, pow_one]
    dsimp [C]
    field_simp
  rw [hid] at hpay
  exact hpay

theorem source_primeMass_le_rough_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := source_primeMass_rough_square_bad k hδ hδhi
  obtain ⟨T1,_,h1⟩ := source_squareRawMass_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  obtain ⟨T2,_,h2⟩ := source_bad_primeMass_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp j
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN12 := (le_max_right T0 (max T1 T2)).trans hN
  have ha := h0 N hN0 i Δ V hb p hp j
  have hs := h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp j
  have hb' := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp j
  linarith

theorem source_primeMass_four_le_rough_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 4, (roughFamily N δ Δ V p j).primeMass) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,h0⟩ := source_prime_four_le_rough_square_bad k hδ hδhi
  obtain ⟨T1,_,h1⟩ := source_squareRawMass_four_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  obtain ⟨T2,_,h2⟩ := source_bad_primeMass_four_payment k hδ hδhi
    (show 0 < ε/2 by positivity)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  have hN0 := (le_max_left T0 (max T1 T2)).trans hN
  have hN12 := (le_max_right T0 (max T1 T2)).trans hN
  have ha := h0 N hN0 i Δ V hb p hp
  have hs := h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp
  have hb' := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp
  linarith

theorem source_prime_purification (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      (∀ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).primeMass +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 4, (roughFamily N δ Δ V p j).primeMass) +
        ε * boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T1,hT1,h1⟩ := source_primeMass_le_rough_payment k hδ hδhi hε
  obtain ⟨T2,_,h2⟩ := source_primeMass_four_le_rough_payment k hδ hδhi hε
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp
  exact ⟨h1 N ((le_max_left _ _).trans hN) i Δ V hb p hp,
    h2 N ((le_max_right _ _).trans hN) i Δ V hb p hp⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeErrorPayment

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real Filter

open scoped Classical

theorem source_R2_small_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊+1
      let Z := sqrt Q
      let L := sourceFamily N δ Δ V p
      let E := ∑ j : Fin 4, (L j).R2 D Z
      let S := ∑ j : Fin 4, closedSmall N δ p W j Z
      1 < D ∧ Z ≤ (D : ℝ) ∧ Z ≤ N ∧
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) ∧
      E ≤ (ε/2)*boxTheta N Q W ∧ S ≤ (ε/2)*boxTheta N Q W ∧
      E + S ≤ ε*boxTheta N Q W ∧
      E + (∑ j : Fin 4, (L j).small Z) ≤ ε*boxTheta N Q W ∧
      ∀ P : Fin 4 → Gamma16Profile → Prop,
        let LP := fun j => (L j).restrictLabels (P j)
        (∑ j : Fin 4, (LP j).R2 D Z) ≤ (ε/2)*boxTheta N Q W ∧
        (∑ j : Fin 4, (LP j).small Z) ≤ (ε/2)*boxTheta N Q W ∧
        (∑ j : Fin 4, (LP j).R2 D Z) + (∑ j : Fin 4, (LP j).small Z) ≤
          ε*boxTheta N Q W := by
  let η := wuLocalExponent k δ / 10
  let H := max 1 (1/η)
  let F := H^(k+3)
  let G := H^(k+4)
  let β := (1/2-δ)/2
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hH : 1 ≤ H := le_max_left _ _
  have hF : 0 < F := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hG : 0 < G := pow_pos (lt_of_lt_of_le zero_lt_one hH) _
  have hρ : 0 < 1-β := by dsimp [β]; linarith
  have heps : 0 < ε/2 := by positivity
  obtain ⟨C,hC,hEuler⟩ := LabelledPhysical.Family.R2_euler_relative.{0}
  obtain ⟨T0,hT04,hT0⟩ := source_error_inputs k hδ hδhi
  obtain ⟨T1,_,hT1⟩ := omega3_absolute_power_log_relative k 5 hδ hδhi heps
    (show 0 < 8*C*F/log 2 by positivity) hη
  obtain ⟨T2,_,hT2⟩ := omega3_absolute_power_log_relative k 0 hδ hδhi heps
    (show 0 < 4*G by positivity) hρ
  have hlogTop : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T3,hT3⟩ := eventually_atTop.mp
    (hlogTop.eventually (eventually_ge_atTop (1 : ℝ)))
  let T := max T0 (max T1 (max T2 T3))
  have hT4 : 4 ≤ T := hT04.trans (le_max_left _ _)
  refine ⟨T,hT4,?_⟩
  intro N hN i Δ V hb p hp
  have hN0 : T0 ≤ N := (le_max_left _ _).trans hN
  have hN1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN2' : T2 ≤ N := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ N := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hN))
  have hN4 : 4 ≤ N := hT4.trans hN
  have hN2 : 2 ≤ N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog1 := hT3 N hN3
  have hgeom := omega3_source_sieve_geometry hN2 hδ hδhi
  have hpow := HighUnitSieve.source_small_power hN2 hδ hδhi
  have hin := hT0 N hN0 i Δ V hb p hp
  let W := convolutionWuWindows N Δ V
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let L := sourceFamily N δ Δ V p
  have hmod : ∀ q ∈ omega3SieveModuli N D Z, q ≤ N := by
    intro q hq
    have hqd := (omega3SieveModuli_properties hq).2.2.2
    have hDN := hgeom.2.2.2.2.2.2.1
    dsimp only [D,Q] at hqd
    omega
  have hrj (j : Fin 4) := hEuler N (by omega) _ (L j) D Z ((N : ℝ)^η) F
    hgeom.2.2.2.1 (rpow_pos_of_pos hNr _) hF.le hmod
    (hin.1 j).1 (hin.1 j).2
  have hr : (∑ j : Fin 4, (L j).R2 D Z) ≤ (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ ∑ _j : Fin 4, C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) :=
        sum_le_sum (fun j _ => hrj j)
      _ = 4*C*F*N*((1+log N)*log N^4/((N : ℝ)^η*log 2)) := by simp; ring
      _ ≤ 4*C*F*N*((2*log N)*log N^4/((N : ℝ)^η*log 2)) := by
        gcongr
        linarith
      _ = (8*C*F/log 2)*N*log N^5/(N : ℝ)^η := by ring
      _ ≤ _ := hT1 N hN1 i Δ V hb
  have hs : (∑ j : Fin 4, closedSmall N δ p W j Z) ≤
      (ε/2)*boxTheta N Q W := by
    calc
      _ ≤ 4*G*Z := hin.2 Z hpow.2.2.2.1
      _ = (4*G)*N*log N^(0 : ℕ)/(N : ℝ)^(1-β) := hpow.2.2.2.2.2 (4*G)
      _ ≤ _ := hT2 N hN2' i Δ V hb
  have hsc : (∑ j : Fin 4, (L j).small Z) ≤
      ∑ j : Fin 4, closedSmall N δ p W j Z :=
    sum_le_sum (fun j _ => source_small_le_closed N δ Δ V p j Z)
  refine ⟨hgeom.2.2.2.2.1, hgeom.2.2.2.2.2.1, hgeom.2.2.2.1, hmod,
    hr, hs, by linarith, by linarith, ?_⟩
  intro P
  have hrP : (∑ j : Fin 4, ((L j).restrictLabels (P j)).R2 D Z) ≤
      ∑ j : Fin 4, (L j).R2 D Z :=
    sum_le_sum (fun j _ => (L j).restrictLabels_R2_le (P j) D Z)
  have hsP : (∑ j : Fin 4, ((L j).restrictLabels (P j)).small Z) ≤
      ∑ j : Fin 4, (L j).small Z :=
    sum_le_sum (fun j _ => (L j).restrictLabels_small_le (P j) Z)
  exact ⟨hrP.trans hr, (hsP.trans hsc).trans hs, by dsimp only; linarith⟩

theorem source_restricted_R2_small_payment (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 4 → Gamma16Profile → Prop,
      let W := convolutionWuWindows N Δ V
      let Q := (N : ℝ)^(1/2-δ)
      let D := ⌊Q⌋₊+1
      let Z := sqrt Q
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      1 < D ∧ Z ≤ (D : ℝ) ∧ Z ≤ N ∧
      (∀ q ∈ omega3SieveModuli N D Z, q ≤ N) ∧
      (∑ j : Fin 4, (L j).R2 D Z) ≤ (ε/2)*boxTheta N Q W ∧
      (∑ j : Fin 4, (L j).small Z) ≤ (ε/2)*boxTheta N Q W ∧
      (∑ j : Fin 4, (L j).R2 D Z) + (∑ j : Fin 4, (L j).small Z) ≤
        ε*boxTheta N Q W := by
  obtain ⟨T,hT,h⟩ := source_R2_small_payment k hδ hδhi hε
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp P
  have h' := h N hN i Δ V hb p hp
  exact ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1,h'.2.2.2.2.2.2.2.2 P⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeFiniteErrorPayment

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

def tupleCoordinates (t : PrimeTuple) : Fin 4 → ℕ :=
  fun j => (tupleList t).getD j 0

theorem tupleCoordinates_injective {t u : PrimeTuple}
    (h : tupleCoordinates t = tupleCoordinates u) : t = u := by
  have hl := HighNonunit.list_eq_of_getD (tupleList_length t) (tupleList_length u) h
  simpa only [tupleList, List.cons.injEq, and_true, true_and, Prod.ext_iff, and_assoc,
    and_left_comm, and_comm] using hl

theorem tupleCoordinates_ofFn (t : PrimeTuple) :
    List.ofFn (tupleCoordinates t) = tupleList t := by
  change List.ofFn (fun j : Fin (tupleList t).length => (tupleList t).getD j 0) = _
  simp only [List.getD_eq_getElem _ _ (Fin.isLt _)]
  exact List.ofFn_getElem

theorem tupleCoordinates_product (t : PrimeTuple) :
    (∏ j, (tupleCoordinates t j : ℝ)) = ((tupleList t).prod : ℝ) := by
  rw [← tupleCoordinates_ofFn t, Nat.cast_list_prod, List.map_ofFn, List.prod_ofFn]
  rfl

theorem actual_tuple_cube {k i N d : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 2 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s)
    (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V))
    {j : Fin 4} {t : PrimeTuple} (ht : t ∈ actualPrimeTuples N δ p j d) :
    ∀ r ∈ tupleList t, r ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d) := by
  let R := (N:ℝ)^(1/2-δ)/d
  have hR := (omega3XPhi_source_bounds hN hδ hδhi hb hd).2.1
  have hS : 0 < p.S := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1)
    (hp.one_le_s.trans (hp.s_le_kappa3.trans (hp.kappa3_lt_kappa2.le.trans
      (hp.kappa2_lt_kappa1.le.trans hp.kappa1_le_S))))
  have hlo : R^(1/10:ℝ) ≤ wuLocalCutoff N δ d p.S :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le hS hp.S_le_ten)
  have hhi : wuLocalCutoff N δ d p.s ≤ R^(1/2:ℝ) :=
    rpow_le_rpow_of_exponent_le hR.le (one_div_le_one_div_of_le (by norm_num) hs)
  obtain ⟨h3,h2,h1,_,_,hq⟩ := mem_primeTuples.mp ht
  have hw (r : ℕ) (hr : r ∈ primeWindow N (wuLocalCutoff N δ d p.S)
      (wuLocalCutoff N δ d p.s)) : r ∈ primeSlabPrimes R := by
    have hh := mem_primeWindow.mp hr
    exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hh.1,hlo.trans hh.2.2.1,hh.2.2.2.le.trans hhi⟩
  have hupper : lastUpper (fun d => wuLocalCutoff N δ d p.kappa3)
      (fun d => wuLocalCutoff N δ d p.s) (FourPrimeUnit.word j) d ≤ R^(1/2:ℝ) := by
    unfold lastUpper
    split_ifs
    · exact rpow_le_rpow_of_exponent_le hR.le
        (one_div_le_one_div_of_le (by norm_num) (hs.trans hp.s_le_kappa3))
    · exact hhi
  intro r hr
  simp only [tupleList, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact hw _ h1
  · exact hw _ h2
  · exact hw _ h3
  · exact (mem_primesIcc (rpow_nonneg (le_of_lt (lt_trans zero_lt_one hR)) _)).mpr
      ⟨hq.1,hlo.trans ((mem_primeWindow.mp h3).2.2.1.trans
        (by exact_mod_cast hq.2.1.le)),hq.2.2.2.trans hupper⟩

noncomputable def tupleCubeEmbedding {R : ℝ} (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) :
    S ↪ (Fin 4 → primeSlabPrimes R) where
  toFun t j := ⟨tupleCoordinates t.val j, hmem t.val t.property _ (by
    have hj : j.val < (tupleList t.val).length := by rw [tupleList_length]; exact j.isLt
    simp only [tupleCoordinates, List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem hj)⟩
  inj' := by
    intro t u h
    apply Subtype.ext
    apply tupleCoordinates_injective
    funext j
    exact congrArg Subtype.val (congr_fun h j)

theorem tupleCubeEmbedding_weight {R : ℝ} (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R) (t : S) :
    primeSlabWeight R (tupleCubeEmbedding S hmem t) =
      1 / ((tupleList t.val).prod : ℝ) := by
  change (∏ j, 1 / (tupleCoordinates t.val j : ℝ)) = _
  rw [prod_div_distrib, prod_const_one, tupleCoordinates_product t.val]

theorem tuple_reciprocal_le {R : ℝ} (S : Finset PrimeTuple)
    (hmem : ∀ t ∈ S, ∀ r ∈ tupleList t, r ∈ primeSlabPrimes R)
    (hmass : (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ)) ≤ 5) :
    (∑ t ∈ S, 1/((tupleList t).prod : ℝ)) ≤ 5^4 := by
  let E := tupleCubeEmbedding S hmem
  have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image E))
    (fun t _ _ => show 0 ≤ primeSlabWeight R t by unfold primeSlabWeight; positivity)
  have he : (∑ t ∈ univ.image E, primeSlabWeight R t) =
      ∑ t ∈ S, 1/((tupleList t).prod : ℝ) := by
    rw [sum_image (fun a _ b _ h => E.injective h)]
    dsimp only [E]
    simp_rw [tupleCubeEmbedding_weight S hmem]
    exact sum_coe_sort S (fun t : PrimeTuple => 1/((tupleList t).prod : ℝ))
  rw [he] at hsub
  exact hsub.trans (by
    rw [show (∑ t : Fin 4 → primeSlabPrimes R, primeSlabWeight R t) =
      (∑ q ∈ primeSlabPrimes R, 1/(q:ℝ))^4 from by
        simpa only [primeSlabWeight, Fintype.card_fin] using primeSlab_product_mass (α := Fin 4) R]
    exact pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hmass _)

theorem finiteErrorMass_le {k i N : ℕ} {δ Δ : ℝ} {V : Fin i → ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hb : wuSourceBox k δ N i Δ V) (p : SecondFunctionalParameters)
    (hp : p.MotherAdmissible) (hs : 2 ≤ p.s) (j : Fin 4)
    (hmass : ∀ d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V),
      (∑ q ∈ primeSlabPrimes ((N:ℝ)^(1/2-δ)/d), 1/(q:ℝ)) ≤ 5) :
    finiteErrorMass N δ Δ V p j ≤
      5^4 / (wuLocalExponent k δ / 10) *
        ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let η := wuLocalExponent k δ / 10
  have hη : 0 < η := div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)
  have hlogN : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hinner (d : ℕ) (hd : d ∈ boxConvolutionSupport (convolutionWuWindows N Δ V)) :
      (∑ t ∈ legalPrimeTuples N δ p j d, ((N:ℝ)/tupleProduct d t)/log t.1) ≤
      ((N:ℝ)/d)/(η*log N) * 5^4 := by
    have hrec := tuple_reciprocal_le (legalPrimeTuples N δ p j d)
      (fun t ht => actual_tuple_cube (by omega) hδ hδhi hb p hp hs hd (mem_filter.mp ht).1)
      (hmass d hd)
    calc
      _ ≤ ∑ t ∈ legalPrimeTuples N δ p j d,
          (((N:ℝ)/d)/(η*log N)) * (1/((tupleList t).prod : ℝ)) := by
        apply sum_le_sum
        intro t ht
        have hp' := HighNonunit.mother_window_lower (by omega) hδ hδhi hb p hp hd
          (mem_primeTuples.mp (mem_filter.mp ht).1).1
        have hy := log_le_log (rpow_pos_of_pos (by positivity : (0:ℝ) < N) η) hp'.2
        rw [log_rpow (by positivity : (0:ℝ) < N)] at hy
        have heq : ((N:ℝ)/tupleProduct d t)/log t.1 =
            ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / log t.1 := by
          simp only [tupleProduct_literal, Nat.cast_mul]
          ring
        rw [heq]
        calc
          _ ≤ ((N:ℝ)/d) * (1/((tupleList t).prod : ℝ)) / (η*log N) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hη hlogN) hy
          _ = _ := by ring
      _ = (((N:ℝ)/d)/(η*log N)) *
          (∑ t ∈ legalPrimeTuples N δ p j d, 1/((tupleList t).prod : ℝ)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hrec (by positivity)
  unfold finiteErrorMass boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  calc
    _ ≤ (convolutionCoeff (convolutionWuWindows N Δ V) d : ℝ) *
      (((N:ℝ)/d)/(η*log N) * 5^4) :=
      mul_le_mul_of_nonneg_left (hinner d hd) (Nat.cast_nonneg _)
    _ = _ := by dsimp only [η]; ring

theorem finiteErrorMass_four_payment (k : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 4, finiteErrorMass N δ Δ V p j ≤
        5^4/(wuLocalExponent k δ/10) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 4, finiteErrorMass N δ Δ V p j) ≤
        (4*5^4)/(wuLocalExponent k δ/10) * ((N:ℝ)/log N) *
          boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hm⟩ := HighNonunit.source_cube_mass k hδ hδhi
  refine ⟨T,hT,?_⟩
  intro N hN i Δ V hb p hp hs
  have hj := fun j => finiteErrorMass_le (hT.trans hN) hδ hδhi hb p hp hs j
    (hm N hN i Δ V hb)
  refine ⟨hj,?_⟩
  have hh := sum_le_sum (s := (univ : Finset (Fin 4))) (fun j _ => hj j)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_div_assoc, mul_assoc] using hh

theorem rough_mass_four_finite_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      (∀ j : Fin 4, (roughFamily N δ Δ V p j).mass ≤
        finiteBuchstabMain N δ Δ V p j +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) ∧
      (∑ j : Fin 4, (roughFamily N δ Δ V p j).mass) ≤
        (∑ j : Fin 4, finiteBuchstabMain N δ Δ V p j) +
          ε * ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) := by
  let C : ℝ := (4*5^4)/(wuLocalExponent k δ/10)
  have hC : 0 < C := div_pos (by positivity)
    (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num))
  obtain ⟨T0,hT0,h0⟩ := rough_mass_finite_buchstab k hδ hδhi (div_pos hε hC)
  obtain ⟨T1,_,h1⟩ := rough_mass_four_finite_buchstab k hδ hδhi (div_pos hε hC)
  obtain ⟨T2,_,h2⟩ := finiteErrorMass_four_payment k hδ hδhi
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN i Δ V hb p hp hs
  have hN0 := (le_max_left T0 _).trans hN
  have hN12 := (le_max_right T0 _).trans hN
  have he := h2 N ((le_max_right T1 T2).trans hN12) i Δ V hb p hp hs
  let X := ((N:ℝ)/log N) * boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)
  have hX : 0 ≤ X := by
    dsimp only [X, boxConvolutionReciprocalMass]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (log_pos (by exact_mod_cast (show 1 < N by have := hT0.trans hN0; omega))).le)
      (sum_nonneg (fun _ _ => by positivity))
  have hsingle : ∀ j : Fin 4, finiteErrorMass N δ Δ V p j ≤ C * X := by
    intro j
    refine (he.1 j).trans ?_
    change (5^4/(wuLocalExponent k δ/10))*((N:ℝ)/log N)*_ ≤ _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hX
    dsimp only [C]
    exact div_le_div_of_nonneg_right (by norm_num)
      (div_pos (wuLocalExponent_pos k hδ hδhi) (by norm_num)).le
  have cancel : (ε/C) * (C*X) = ε*X := by field_simp
  have pay (E : ℝ) (hE : E ≤ C*X) : (ε/C)*E ≤ ε*X := by
    simpa only [cancel] using mul_le_mul_of_nonneg_left hE (div_pos hε hC).le
  constructor
  · intro j
    apply (h0 N hN0 i Δ V hb p hp j).trans
    apply add_le_add le_rfl
    simpa only [X, mul_assoc] using pay _ (hsingle j)
  · apply (h1 N ((le_max_left T1 T2).trans hN12) i Δ V hb p hp).trans
    apply add_le_add le_rfl
    simpa only [X, mul_assoc] using
      (pay _ (by simpa only [C, X, mul_assoc] using he.2))

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeDensity

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real

open scoped Classical

theorem source_restricted_prime_four_paid (k : ℕ) {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 4 → Gamma16Profile → Prop,
      let Q := (N : ℝ)^(1/2-δ)
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      (∑ j : Fin 4, (L j).primeMass) ≤
        (∑ j : Fin 4, (L j).mass) * ordinaryRosserMainSum true N 1 (⌊Q⌋₊+1) (sqrt Q) +
          ε * boxTheta N Q (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hr⟩ := source_restricted_R1_four_theta k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,he⟩ := source_restricted_R2_small_payment k hδ hδhi (half_pos hε)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P
  have hN0 := (le_max_left T0 T1).trans hN
  have hN1 := (le_max_right T0 T1).trans hN
  let Q := (N : ℝ)^(1/2-δ)
  let D := ⌊Q⌋₊+1
  let Z := sqrt Q
  let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
  obtain ⟨hD,hZD,_,_,_,_,herr⟩ := he N hN1 i Δ V hb p hp P
  have hR1 := hr N hN0 i Δ V hb p hp P Z
  have hf := sum_le_sum (s := (univ : Finset (Fin 4)))
    (fun j _ => (L j).prime_upper_finite hn D Z hD hZD)
  simp only [sum_add_distrib, ← sum_mul] at hf
  change (∑ j : Fin 4, (L j).R1 D Z) ≤
    (ε/2)*boxTheta N Q (convolutionWuWindows N Δ V) at hR1
  change (∑ j : Fin 4, (L j).R2 D Z) + (∑ j : Fin 4, (L j).small Z) ≤
    (ε/2)*boxTheta N Q (convolutionWuWindows N Δ V) at herr
  dsimp only at hf ⊢
  linarith only [hf,hR1,herr]

theorem source_restricted_prime_four_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      ∀ P : Fin 4 → Gamma16Profile → Prop,
      let L := fun j => (sourceFamily N δ Δ V p j).restrictLabels (P j)
      (∑ j : Fin 4, (L j).primeMass) ≤ (∑ j : Fin 4, (L j).mass) *
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T0,hT0,hf⟩ := source_restricted_prime_four_paid k hδ hδhi hε
  obtain ⟨T1,_,hd⟩ := omega3_source_rosser_density hδ hδhi hρ
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp P
  have hf' := hf N ((le_max_left _ _).trans hN) hn i Δ V hb p hp P
  have hd' := hd N ((le_max_right _ _).trans hN) hn
  have hm : 0 ≤ ∑ j : Fin 4, ((sourceFamily N δ Δ V p j).restrictLabels (P j)).mass := by
    apply sum_nonneg
    intro j _
    exact sum_nonneg (fun x hx => mul_nonneg
      (((sourceFamily N δ Δ V p j).restrictLabels (P j)).weight_nonneg x hx) (Nat.cast_nonneg _))
  exact hf'.trans (add_le_add (mul_le_mul_of_nonneg_left hd' hm) le_rfl)

theorem sum_single_label_filter {N : ℕ} (L : Fin 4 → LabelledPhysical.Family Gamma16Profile N)
    (j : Fin 4) (P : Gamma16Profile → Prop) (F : LabelledPhysical.Family Gamma16Profile N → ℝ)
    (hz : ∀ M : LabelledPhysical.Family Gamma16Profile N,
      F (M.restrictLabels (fun _ => False)) = 0) :
    (∑ a : Fin 4, F ((L a).restrictLabels (fun x => a=j ∧ P x))) = F ((L j).restrictLabels P) := by
  rw [sum_eq_single j]
  · simp
  · intro a _ ha
    have he : (fun x => a=j ∧ P x) = (fun _ => False) := by funext x; simp [ha]
    rw [he]
    exact hz (L a)
  · simp

theorem source_restricted_prime_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → ∀ j : Fin 4,
      ∀ P : Gamma16Profile → Prop,
      let L := (sourceFamily N δ Δ V p j).restrictLabels P
      L.primeMass ≤ L.mass *
        ((1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N) +
        ε * boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  obtain ⟨T,hT,hd⟩ := source_restricted_prime_four_density k hδ hδhi hρ hε
  refine ⟨T,hT,?_⟩
  intro N hN hn i Δ V hb p hp j P
  have h := hd N hN hn i Δ V hb p hp (fun a x => a=j ∧ P x)
  have he := sum_single_label_filter (sourceFamily N δ Δ V p) j P (fun M => M.primeMass)
    (by intro M; simp [LabelledPhysical.Family.primeMass,LabelledPhysical.Family.restrictLabels])
  have hm := sum_single_label_filter (sourceFamily N δ Δ V p) j P (fun M => M.mass)
    (by intro M; simp [LabelledPhysical.Family.mass,LabelledPhysical.Family.restrictLabels])
  dsimp only at h
  rw [he,hm] at h
  exact h

theorem source_rough_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass ≤
        (roughFamily N δ Δ V p j).mass * A + ε*Θ) ∧
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 4, (roughFamily N δ Δ V p j).mass) * A + ε*Θ := by
  obtain ⟨T0,hT0,hpuri⟩ := source_prime_purification k hδ hδhi (half_pos hε)
  obtain ⟨T1,_,hsingle⟩ := source_restricted_prime_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T2,_,hfour⟩ := source_restricted_prime_four_density k hδ hδhi hρ (half_pos hε)
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp
  have hN0 := (le_max_left T0 _).trans hN
  have hN12 := (le_max_right T0 _).trans hN
  have hu := hpuri N hN0 i Δ V hb p hp
  constructor
  · intro j
    have hd := hsingle N ((le_max_left T1 T2).trans hN12) hn i Δ V hb p hp j profileRough
    have hj := hu.1 j
    change (roughFamily N δ Δ V p j).primeMass ≤ _ at hd
    simp only [roughFamily] at hj hd ⊢
    linarith
  · have hd := hfour N ((le_max_right T1 T2).trans hN12) hn i Δ V hb p hp (fun _ => profileRough)
    have hj := hu.2
    change (∑ j : Fin 4, (roughFamily N δ Δ V p j).primeMass) ≤ _ at hd
    simp only [roughFamily] at hj hd ⊢
    linarith

end Wu2008DoubleSieve.FourPrimeNonunit

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalFourPrimeFiniteDensity

namespace Wu2008DoubleSieve.FourPrimeNonunit

open Finset Real

open scoped Classical

theorem source_four_finite_density (k : ℕ) {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (Δ : ℝ) (V : Fin i → ℝ), wuSourceBox k δ N i Δ V →
      ∀ p : SecondFunctionalParameters, p.MotherAdmissible → 2 ≤ p.s →
      let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))*wuSingularSeries N/log N
      let Θ := boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V)
      (∀ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass ≤
        finiteBuchstabMain N δ Δ V p j * A + ε*Θ) ∧
      (∑ j : Fin 4, (sourceFamily N δ Δ V p j).primeMass) ≤
        (∑ j : Fin 4, finiteBuchstabMain N δ Δ V p j) * A + ε*Θ := by
  let A := (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))
  have hA : 0 < A := mul_pos (mul_pos (by linarith)
    (by positivity)) (div_pos (by norm_num) (by linarith))
  obtain ⟨T0,hT0,h0⟩ := source_rough_density k hδ hδhi hρ (half_pos hε)
  obtain ⟨T1,_,h1⟩ := rough_mass_four_finite_paid k hδ hδhi (div_pos hε hA)
  refine ⟨max T0 T1,hT0.trans (le_max_left _ _),?_⟩
  intro N hN hn i Δ V hb p hp hs
  have hN4 := hT0.trans ((le_max_left T0 T1).trans hN)
  have hC : 0 ≤ wuSingularSeries N / log N := div_nonneg
    (wuSingularSeries_pos N (by omega)).le
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have ha := h0 N ((le_max_left _ _).trans hN) hn i Δ V hb p hp
  have hraw := h1 N ((le_max_right _ _).trans hN) i Δ V hb p hp hs
  have hc := mul_le_mul_of_nonneg_left
    (HighUnitSource.reciprocalMass_theta_payment hN4 hδ hδhi hb) hε.le
  have hcancel : (ε/A) * ((N:ℝ)/log N) *
      boxConvolutionReciprocalMass (convolutionWuWindows N Δ V) *
      (A * (wuSingularSeries N/log N)) =
      ε * (wuSingularSeries N/log N * ((N:ℝ)/log N) *
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) := by
    field_simp
  have join (x r b : ℝ)
      (hx : x ≤ r * (A * wuSingularSeries N/log N) +
        (ε/2)*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V))
      (hr : r ≤ b + (ε/A)*((N:ℝ)/log N)*
        boxConvolutionReciprocalMass (convolutionWuWindows N Δ V)) :
      x ≤ b * (A * wuSingularSeries N/log N) +
        ε*boxTheta N ((N:ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have hh := mul_le_mul_of_nonneg_right hr (mul_nonneg hA.le hC)
    simp only [add_mul] at hh
    rw [hcancel] at hh
    rw [mul_div_assoc] at hx ⊢
    linarith
  exact ⟨fun j => join _ _ _ (ha.1 j) (hraw.1 j), join _ _ _ ha.2 hraw.2⟩

end Wu2008DoubleSieve.FourPrimeNonunit

end
