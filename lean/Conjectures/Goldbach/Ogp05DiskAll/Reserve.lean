import Conjectures.Goldbach.GaussianChenRepresentation.GaussianPNT
import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Collision

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def primaryTo (x : ℝ) := gPrimaryPrimes ⌊x⌋₊
def band (a b : ℝ) := (primaryTo (exp b)).filter fun p => exp a < N p
def gaussianCoeff (n : ℕ) :=
  ∑ p ∈ (gPrimaryPrimes n).filter (fun p => gnorm p = n), log (gnorm p : ℝ)

lemma mem_to {x : ℝ} (hx : 0 ≤ x) {p : G} :
    p ∈ primaryTo x ↔ IsPrimaryPrime p ∧ N p ≤ x := by
  rw [primaryTo,mem_gPrimaryPrimes, Nat.le_floor_iff hx, N_nat]

lemma mem_band {a b : ℝ} {p : G} :
    p ∈ band a b ↔ IsPrimaryPrime p ∧ a < log (N p) ∧ log (N p) ≤ b := by
  rw [band,mem_filter,mem_to (exp_pos _).le]
  constructor
  · rintro ⟨⟨hp,hb⟩,ha⟩
    exact ⟨hp,(lt_log_iff_exp_lt (N_pos hp.ne_zero)).mpr ha,
      (log_le_iff_le_exp (N_pos hp.ne_zero)).mpr hb⟩
  · rintro ⟨hp,ha,hb⟩
    exact ⟨⟨hp,(log_le_iff_le_exp (N_pos hp.ne_zero)).mp hb⟩,
      (lt_log_iff_exp_lt (N_pos hp.ne_zero)).mp ha⟩

lemma primary_sum (x : ℝ) :
    partialCoefficientSum gaussianCoeff x = gTheta ⌊x⌋₊ := by
  let P := primaryTo x
  have hm : ∀ p ∈ P, gnorm p ∈ Icc 0 ⌊x⌋₊ :=
    fun p hp => mem_Icc.mpr ⟨Nat.zero_le _,(mem_gPrimaryPrimes.mp hp).2⟩
  change (∑ n ∈ Icc 0 ⌊x⌋₊, gaussianCoeff n) = ∑ p ∈ P, log (gnorm p : ℝ)
  rw [← sum_fiberwise_of_maps_to hm (fun p => log (gnorm p : ℝ))]
  apply sum_congr rfl
  intro n hn
  have he : P.filter (fun p => gnorm p = n) =
      (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
    ext p
    simp only [P, primaryTo,mem_filter,mem_gPrimaryPrimes]
    have := (mem_Icc.mp hn).2
    grind
  rw [he]
  rfl

lemma theta_error :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
      |partialCoefficientSum gaussianCoeff x - 1 * x| ≤ K * x / log x ^ 2 := by
  obtain ⟨C,hC,h⟩ := gTheta_error 2 (by norm_num)
  refine ⟨4*C+2,by positivity,fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by norm_num; assumption)
  have hn2 : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hnx : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have hxn : x < n+1 := Nat.lt_floor_add_one _
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  have hlx : 0 < log x := log_pos (by linarith)
  have hr : log x ≤ 2*log n := by
    have hp := log_le_log hx0 (show x ≤ (n:ℝ)^2 by nlinarith)
    simpa only [log_pow,Nat.cast_ofNat] using hp
  have h0 := h n hn
  rw [Real.rpow_ofNat] at h0
  have hm : |gTheta n - n| ≤ 4*C*x/log x^2 := by
    apply h0.trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ C*x*(2*log n)^2 := by gcongr
      _ = _ := by ring
  have he : |(n:ℝ)-x| ≤ 2*x/log x^2 :=
    le_trans (by rw [abs_of_nonpos (sub_nonpos.mpr hnx)]; linarith : |(n:ℝ)-x| ≤ 1)
      ((one_le_div (by positivity : 0 < log x^2)).mpr (log_sq_le_two_mul x (by linarith)))
  rw [primary_sum, one_mul, add_mul,add_div]
  exact (abs_sub_le _ (n:ℝ) _).trans (add_le_add hm he)

lemma band_weight (a b : ℝ) (f : ℝ → ℝ) :
    ∑ p ∈ band a b, f (N p) * log (N p) =
      ∑ n ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊, f n * gaussianCoeff n := by
  have hm : ∀ p ∈ band a b, gnorm p ∈ Ioc ⌊exp a⌋₊ ⌊exp b⌋₊ := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    rw [N_nat] at ha
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr ha,(mem_gPrimaryPrimes.mp hp).2⟩
  rw [← sum_fiberwise_of_maps_to hm (fun p => f (N p) * log (N p))]
  apply sum_congr rfl
  intro n hn
  have he : (band a b).filter (fun p => gnorm p = n) =
      (gPrimaryPrimes n).filter (fun p => gnorm p = n) := by
    ext p
    simp only [band,primaryTo,mem_filter,mem_gPrimaryPrimes,N_nat, ← Nat.floor_lt (exp_pos a).le]
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hn
    grind
  rw [he,gaussianCoeff,mul_sum]
  refine sum_congr rfl ?_
  intro p hp
  rw [N_nat,(mem_filter.mp hp).2]

lemma harmonic_eq (S : Finset G) : primeHarmonicMass S = ∑ p ∈ S, (N p)⁻¹ := by
  simp only [ShiftGraph.mass_eq,N_nat]

theorem band_error :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |primeHarmonicMass (band a b) - (log b - log a)| ≤ K / a := by
  obtain ⟨C,hC,h⟩ := theta_error
  refine ⟨4*C+1, by positivity,fun a b ha hab => ?_⟩
  have hh := reciprocal_band_error gaussianCoeff 1 C (exp a) (exp b)
    hC (exp_le_exp.mpr ha) (exp_le_exp.mpr hab)
    (fun x hx => h x (by linarith [hx.1,Real.add_one_le_exp a]))
  have he : primeHarmonicMass (band a b) =
      ∑ p ∈ band a b, reciprocalLog (N p) * log (N p) := by
    rw [harmonic_eq]
    apply sum_congr rfl
    intro p hp
    have hn := (mem_band.mp hp).1.ne_zero
    have hl := ha.trans_lt (mem_band.mp hp).2.1
    have := N_pos hn
    unfold reciprocalLog
    field_simp
  rw [he,band_weight]
  rw [one_mul,log_exp,log_exp] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

def logMass (S : Finset G) : ℝ := ∑ p ∈ S, log (N p) / N p

lemma logMass_mono {S T : Finset G} (hs : S ⊆ T) (ht : ∀ p ∈ T, IsPrimaryPrime p) :
    logMass S ≤ logMass T := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro p hp _
  exact div_nonneg (log_nonneg (N_ge (ht p hp).ne_zero)) (N_nn _)

theorem logMass_full :
    ∀ᶠ L : ℝ in atTop, logMass (band 1 L) ≤ 2 * L := by
  obtain ⟨K,hK,h⟩ := theta_error
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (3*K)] with L hl hkl
  have hp (x : ℝ) (hx : x ∈ Set.Icc (exp 1) (exp L)) : 0 < x := (exp_pos _).trans_le hx.1
  have hE := weighted_theta_error gaussianCoeff 1 K 1 1 (exp 1) (exp L)
    hK zero_le_one zero_le_one le_rfl (exp_le_exp.mpr hl) (fun x => x⁻¹)
    (fun x hx => (hasDerivAt_inv (hp x hx).ne').differentiableAt)
    (by
      rw [deriv_inv']
      exact ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hp x hx).ne')).neg)
    (fun x hx => by rw [abs_of_pos (inv_pos.mpr (hp x hx)),one_div])
    (fun x hx => by rw [deriv_inv,abs_neg,abs_of_nonneg (by positivity),one_div])
    (fun x hx => h x (by linarith [hx.1,Real.add_one_le_exp 1]))
  rw [← band_weight,integral_inv_of_pos (exp_pos _) (exp_pos _), log_div (exp_pos _).ne'
    (exp_pos _).ne',log_exp,log_exp] at hE
  have he : logMass (band 1 L) = ∑ p ∈ band 1 L, (N p)⁻¹ * log (N p) :=
    sum_congr rfl (fun p _ => div_eq_inv_mul _ _)
  rw [he]
  linarith [(abs_le.mp hE).2]

lemma osc_eq (S : Finset G) (t : ℝ) :
    paddingOscillation S t = ∑ p ∈ S, (1 - cos (t * log (N p))) / N p := by
  simp only [paddingOscillation,N_nat]

lemma osc_sdiff {S T : Finset G} (hs : S ⊆ T) (t : ℝ) :
    paddingOscillation (T \ S) t = paddingOscillation T t - paddingOscillation S t :=
  sum_sdiff_eq_sub hs

lemma osc_mass (S : Finset G) (t : ℝ) :
    paddingOscillation S t ≤ 2 * primeHarmonicMass S := by
  rw [osc_eq,harmonic_eq,mul_sum]
  refine sum_le_sum ?_
  intro p _
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (one_sub_cos_bounds _).2 (N_nn _)

lemma osc_logMass {S : Finset G} (h : ∀ p ∈ S, IsPrimaryPrime p) (t : ℝ) :
    paddingOscillation S t ≤ |t| * logMass S := by
  rw [osc_eq,logMass,mul_sum]
  refine sum_le_sum ?_
  intro p hp
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (N_nn _)
  have h1 := abs_cos_sub_cos_le 0 (t * log (N p))
  rw [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_nonneg (log_nonneg (N_ge (h p hp).ne_zero))] at h1
  exact (le_abs_self _).trans h1

theorem oscillation_full :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L t : ℝ, 1 ≤ L → |t| ≤ 2 →
      log (1 + L * |t|) - C ≤ paddingOscillation (band 1 L) t := by
  obtain ⟨K,hK,h⟩ := theta_error
  refine ⟨10*K+5,by positivity,fun L t hl ht => ?_⟩
  have he : paddingOscillation (band 1 L) t =
      ∑ p ∈ band 1 L, oscillatoryReciprocalLog t (N p) * log (N p) := by
    rw [osc_eq]
    refine sum_congr rfl ?_
    intro p hp
    have hl := (mem_band.mp hp).2.1
    have := N_pos (mem_band.mp hp).1.ne_zero
    unfold oscillatoryReciprocalLog reciprocalLog
    field_simp
  have hE := oscillatory_theta_error gaussianCoeff 1 K (exp 1) (exp L) t
    hK le_rfl (exp_le_exp.mpr hl) ht (fun x hx => h x (by linarith [hx.1,Real.add_one_le_exp 1]))
  rw [he, band_weight]
  rw [oscillatory_log_substitution t L hl,log_exp] at hE
  linarith only [(abs_le.mp hE).1,logarithmic_oscillation_lower t L ht hl]

def reserveTop (L : ℝ) := L ^ (249 / 250 : ℝ)
def padLow (L : ℝ) := L ^ (1 / 100000 : ℝ)

theorem reserve_le {L : ℝ} (hl : 1 ≤ L) : reserveTop L ≤ L :=
  Real.rpow_le_self_of_one_le hl (by norm_num)

theorem low_reserve {L : ℝ} (hl : 1 ≤ L) : padLow L ≤ reserveTop L :=
  Real.rpow_le_rpow_of_exponent_le hl (by norm_num)

theorem low_one {L : ℝ} (hl : 1 ≤ L) : 1 ≤ padLow L :=
  Real.one_le_rpow hl (by norm_num)

theorem reserve_one {L : ℝ} (hl : 1 ≤ L) : 1 ≤ reserveTop L :=
  (low_one hl).trans (low_reserve hl)

theorem large_reserve : Tendsto reserveTop atTop atTop := tendsto_rpow_atTop (by norm_num)
theorem large_padLow : Tendsto padLow atTop atTop := tendsto_rpow_atTop (by norm_num)

theorem loss_reserve {L : ℝ} (hl : 1 ≤ L)
    (hm : logMass (band 1 (reserveTop L)) ≤ 2 * reserveTop L)
    {S : Finset G} (hs : S ⊆ band 1 (reserveTop L))
    (hc : primeHarmonicMass S ≤ (1/2000)*log L) (t : ℝ) :
    paddingOscillation S t ≤ 1/4 * log (1+L*|t|) + 2 := by
  have hL := zero_lt_one.trans_le hl
  have ht0 := log_nonneg (le_add_of_nonneg_right (mul_nonneg hL.le (abs_nonneg t)))
  have hp := zero_lt_one.trans_le (reserve_one hl)
  by_cases ht : |t| * reserveTop L ≤ 1
  · have h := (logMass_mono hs (fun _ h => (mem_band.mp h).1)).trans hm
    exact (osc_logMass (S:=S) (fun _ h => (mem_band.mp (hs h)).1) t).trans
      ((mul_le_mul_of_nonneg_left h (abs_nonneg t)).trans (by linarith))
  · have he : L / reserveTop L ≤ 1 + L * |t| := by
      rw [div_le_iff₀ hp]
      linarith [mul_le_mul_of_nonneg_left (le_of_not_ge ht) hL.le]
    have hn := log_le_log (div_pos hL hp) he
    rw [log_div hL.ne' hp.ne',reserveTop,Real.log_rpow hL] at hn
    exact (osc_mass S t).trans (by linarith)

end
end GaussTrace

namespace GaussTrace
open GaussianChen Finset Filter DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations AllScalesEPSElliott.DirectedSpectral Real GaussDisk
open scoped Classical
noncomputable section

lemma band_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) : band a b ⊆ band c d := by
  intro p hp
  obtain ⟨hp,hi,hj⟩ := mem_band.mp hp
  exact mem_band.mpr ⟨hp,ha.trans_lt hi,hj.trans hb⟩

lemma harmonic_union (T S : Finset G) : primeHarmonicMass (T ∪ S) ≤
    primeHarmonicMass T + primeHarmonicMass S := by
  simp only [harmonic_eq]
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => inv_nonneg.mpr (N_nn _))

def reserve (L : ℝ) (P : Finset G) := P ∪ band 1 (padLow L)
def supply (L : ℝ) (P : Finset G) := band 1 L \ reserve L P

lemma mem_supply {L : ℝ} (hl : 1 ≤ L) {P : Finset G} {p : G} :
    p ∈ supply L P ↔ p ∈ band (padLow L) L ∧ p ∉ P := by
  rw [supply,reserve,Finset.mem_sdiff,mem_union,mem_band,mem_band,mem_band]
  have := low_one hl
  grind

lemma supply_le {L : ℝ} {P : Finset G} : supply L P ⊆ band 1 L := sdiff_subset

lemma supply_prime {L : ℝ} {P : Finset G} {p : G} (hp : p ∈ supply L P) :
    IsPrimaryPrime p := (mem_band.mp (supply_le hp)).1

lemma supply_two (L : ℝ) (P : Finset G) : ∀ p ∈ supply L P, 2 ≤ gnorm p :=
  fun _ hp => (supply_prime hp).one_lt

lemma harmonic_full : ∀ᶠ L : ℝ in atTop, primeHarmonicMass (band 1 L) ≤ 2*log L := by
  obtain ⟨K,_,hK⟩ := band_error
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop K)]
    with L hl hk
  have h := (abs_le.mp (hK 1 L le_rfl hl)).2
  rw [log_one,sub_zero,div_one] at h
  linarith

lemma reserve_mass : ∀ᶠ L : ℝ in atTop, ∀ P : Finset G,
    primeHarmonicMass P ≤ 9/20000 * log L →
    primeHarmonicMass (reserve L P) ≤ 1/2000 * log L := by
  filter_upwards [large_padLow.eventually harmonic_full,eventually_ge_atTop (1:ℝ)]
    with L hl hL
  intro P hp
  apply (harmonic_union _ _).trans
  rw [padLow,Real.log_rpow (zero_lt_one.trans_le hL)] at hl
  unfold padLow
  linarith [log_nonneg hL]

theorem log_tiny {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, c * log L ≤ L ^ r := by
  have h := (isLittleO_log_rpow_atTop hr).bound (inv_pos.mpr hc)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with L hl hL
  rw [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hL),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _),← div_eq_inv_mul,
    le_div_iff₀' hc] at hl
  exact hl

lemma supply_square :
    ∀ᶠ L : ℝ in atTop, ∀ P : Finset G, ∑ p ∈ supply L P, 1 / (gnorm p:ℝ)^2 ≤ 1 := by
  filter_upwards [harmonic_full,log_tiny (by norm_num : (0:ℝ)<2)
    (by norm_num : (0:ℝ) < 1/100000),eventually_ge_atTop (1:ℝ)] with L hm ht hl
  intro P
  have hh := (ShiftGraph.mass_le (supply_le (L:=L) (P:=P))).trans (hm.trans ht)
  have hpos := zero_lt_one.trans_le (low_one hl)
  refine le_trans ?_ ((div_le_one hpos).mpr hh)
  rw [ShiftGraph.mass_eq,sum_div]
  apply sum_le_sum
  intro p hp
  have he := (mem_band.mp ((mem_supply hl).mp hp).1).2.1
  have hr : padLow L ≤ (gnorm p : ℝ) := by
    rw [← N_nat]
    exact he.le.trans (log_le_self (N_nn _))
  rw [sq,← one_div,div_div]
  exact one_div_le_one_div_of_le (by have := hpos.trans_le hr; positivity)
    (mul_le_mul_of_nonneg_left hr (by positivity))

theorem collision_supply :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ P : Finset G,
      P ⊆ band 1 (reserveTop L) → primeHarmonicMass P ≤ 9/20000 * log L →
      ∀ η c : ℝ, 0 < η → η ≤ 1 → ∀ B : Finset ℤ,
      (paddingAvailableLaw (supply L P) (supply_two L P)).average (fun a =>
        ∑ j ∈ B, (paddingBinMass (supply L P) a η c j)^2) ≤ C/L := by
  obtain ⟨C,hC,ht⟩ := oscillation_full
  refine ⟨20 * exp ((8/5)*(C+2)+64/5), by positivity, ?_⟩
  filter_upwards [supply_square,reserve_mass,large_reserve.eventually logMass_full,
    eventually_ge_atTop (1:ℝ)] with L hsq hm hlog hl
  intro P hp hpm η c hη hη1 B
  refine (padding_bin_square_small_ball _ _ _ _ hη hη1 _).trans
    (paddingDifference_small_ball _ _ (hsq P) _ _ (zero_lt_one.trans_le hl) ?_)
  intro t htt
  have he : reserve L P ⊆ band 1 (reserveTop L) :=
    union_subset hp (band_mono le_rfl (low_reserve hl))
  rw [supply,osc_sdiff (he.trans (band_mono le_rfl (reserve_le hl)))]
  have h1 := ht L t hl (by rw [abs_of_nonneg htt.1]; linarith [htt.2])
  have h2 := loss_reserve hl hlog he (hm P hpm) t
  linarith only [h1,h2]
