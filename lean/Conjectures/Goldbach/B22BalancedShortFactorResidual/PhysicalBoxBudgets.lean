import Conjectures.Goldbach.B22BalancedShortFactorResidual.ActualBoxBudgets

section

open Filter Finset MeasureTheory
open scoped Interval Topology

namespace Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

noncomputable section
open scoped Classical

abbrev ArcIndex := ℕ × ℕ

def arcIndices (n : ℕ) : Finset ArcIndex :=
  ((Icc 1 (shortUpper n)).product (range (shortUpper n + 1))).filter
    (fun i => i.2 ≤ i.1 ∧ i.2.Coprime i.1)

def arcCenter (i : ArcIndex) : ℝ := (i.2 : ℝ) / (i.1 : ℝ)

def arcRadius (n : ℕ) (i : ArcIndex) : ℝ := (height n : ℝ) / ((i.1 : ℝ) * (n : ℝ))

def rationalArc (n : ℕ) (i : ArcIndex) : Set ℝ :=
  Set.Icc (arcCenter i - arcRadius n i) (arcCenter i + arcRadius n i)

theorem mem_arcIndices {n : ℕ} {i : ArcIndex} :
    i ∈ arcIndices n ↔ 1 ≤ i.1 ∧ i.1 ≤ shortUpper n ∧ i.2 ≤ i.1 ∧ i.2.Coprime i.1 := by
  simp only [arcIndices, mem_filter, product_eq_sprod, mem_product, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨⟨hi, hq⟩, _⟩, ha, hc⟩
    exact ⟨hi, hq, ha, hc⟩
  · rintro ⟨hi, hq, ha, hc⟩
    exact ⟨⟨⟨hi, hq⟩, Nat.lt_succ_of_le (ha.trans hq)⟩, ha, hc⟩

theorem mem_rationalArc {n : ℕ} {i : ArcIndex} {t : ℝ} :
    t ∈ rationalArc n i ↔ |t - arcCenter i| ≤ arcRadius n i := by
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linarith, by linarith⟩

theorem mem_wide_iff_rationalArc {n : ℕ} {t : ℝ} :
    t ∈ wide n ↔ ∃ i ∈ arcIndices n, t ∈ rationalArc n i := by
  constructor
  · rintro ⟨q, a, hq₁, hq₂, ha, hcop, ht⟩
    exact ⟨(q, a), mem_arcIndices.mpr ⟨hq₁, hq₂, ha, hcop⟩, mem_rationalArc.mpr ht⟩
  · rintro ⟨i, hi, ht⟩
    obtain ⟨hq₁, hq₂, ha, hcop⟩ := mem_arcIndices.mp hi
    exact ⟨i.1, i.2, hq₁, hq₂, ha, hcop, mem_rationalArc.mp ht⟩

private theorem crossProduct_ne {i j : ArcIndex} (hi : 1 ≤ i.1)
    (hci : i.2.Coprime i.1) (hcj : j.2.Coprime j.1) (hne : i ≠ j) :
    i.2 * j.1 ≠ j.2 * i.1 := by
  intro he
  have hdi : i.1 ∣ j.1 := hci.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have hdj : j.1 ∣ i.1 := hcj.symm.dvd_of_dvd_mul_left (he ▸ dvd_mul_left _ _)
  have hd : i.1 = j.1 := Nat.dvd_antisymm hdi hdj
  apply hne
  apply Prod.ext hd
  rw [← hd] at he
  exact Nat.eq_of_mul_eq_mul_right (by omega) he

theorem rationalArc_disjoint {n : ℕ} {i j : ArcIndex} (hsep : 2 * shortUpper n * height n < n)
    (hi : i ∈ arcIndices n) (hj : j ∈ arcIndices n) (hne : i ≠ j) :
    Disjoint (rationalArc n i) (rationalArc n j) := by
  obtain ⟨hi₁, hi₂, _, hci⟩ := mem_arcIndices.mp hi
  obtain ⟨hj₁, hj₂, _, hcj⟩ := mem_arcIndices.mp hj
  have hi₀ : (0 : ℝ) < (i.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj₀ : (0 : ℝ) < (j.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀ : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hne' := crossProduct_ne hi₁ hci hcj hne
  have hGap : (1 : ℝ) ≤ |(i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1| := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hh : (i.2 : ℝ) * j.1 + 1 ≤ (j.2 : ℝ) * i.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_nonpos (by linarith only [hh])]
      linarith only [hh]
    · have hh : (j.2 : ℝ) * i.1 + 1 ≤ (i.2 : ℝ) * j.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_nonneg (by linarith only [hh])]
      linarith only [hh]
  have hcross : (arcCenter i - arcCenter j) * ((i.1 : ℝ) * j.1) =
      (i.2 : ℝ) * j.1 - (j.2 : ℝ) * i.1 := by
    unfold arcCenter
    field_simp
  have hradii : (arcRadius n i + arcRadius n j) * ((i.1 : ℝ) * j.1) =
      (height n : ℝ) * ((i.1 : ℝ) + j.1) / (n : ℝ) := by
    unfold arcRadius
    field_simp
    ring
  have hsmall : (height n : ℝ) * ((i.1 : ℝ) + j.1) / (n : ℝ) < 1 := by
    apply (div_lt_one hn₀).mpr
    have hi' : (i.1 : ℝ) ≤ (shortUpper n : ℝ) := by exact_mod_cast hi₂
    have hj' : (j.1 : ℝ) ≤ (shortUpper n : ℝ) := by exact_mod_cast hj₂
    have hq : (i.1 : ℝ) + j.1 ≤ 2 * (shortUpper n : ℝ) := by linarith only [hi', hj']
    have hH : (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < (n : ℝ) := by exact_mod_cast hsep
    exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans_lt
      (by simpa only [mul_comm (height n : ℝ) (2 * (shortUpper n : ℝ))] using hH)
  rw [← hcross, abs_mul, abs_of_pos (mul_pos hi₀ hj₀)] at hGap
  refine Set.disjoint_left.mpr fun x hxi hxj => ?_
  have hd : |arcCenter i - arcCenter j| ≤ arcRadius n i + arcRadius n j := calc
    _ = |(arcCenter i - x) + (x - arcCenter j)| := by ring_nf
    _ ≤ |arcCenter i - x| + |x - arcCenter j| := abs_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [abs_sub_comm] using mem_rationalArc.mp hxi)
      (mem_rationalArc.mp hxj)
  have hle := hGap.trans (mul_le_mul_of_nonneg_right hd (mul_pos hi₀ hj₀).le)
  rw [hradii] at hle
  exact (not_lt_of_ge hle) hsmall

theorem wide_indicator_eq_sum {n : ℕ} (hsep : 2 * shortUpper n * height n < n) (f : ℝ → ℂ) (t : ℝ) :
    (wide n).indicator f t = ∑ i ∈ arcIndices n, (rationalArc n i).indicator f t := by
  by_cases ht : t ∈ wide n
  · obtain ⟨i, hi, hti⟩ := mem_wide_iff_rationalArc.mp ht
    rw [Set.indicator_of_mem ht, sum_eq_single i]
    · rw [Set.indicator_of_mem hti]
    · intro j hj hji
      apply Set.indicator_of_notMem
      intro htj
      exact (Set.disjoint_left.mp (rationalArc_disjoint hsep hj hi hji)) htj hti
    · exact fun h => (h hi).elim
  · rw [Set.indicator_of_notMem ht]
    symm
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    exact fun hti => ht (mem_wide_iff_rationalArc.mpr ⟨i, hi, hti⟩)

theorem wide_kernel_eq_sum {n : ℕ} (hsep : 2 * shortUpper n * height n < n) (h : ℤ) :
    kernel (wide n) h = ∑ i ∈ arcIndices n, kernel (rationalArc n i) h := by
  unfold kernel
  simp_rw [wide_indicator_eq_sum hsep (phase h)]
  refine intervalIntegral.integral_finsetSum fun i _ => ?_
  have hcont : Continuous (phase h) := by unfold phase; fun_prop
  exact ⟨(hcont.intervalIntegrable _ _).1.indicator measurableSet_Icc,
    (hcont.intervalIntegrable _ _).2.indicator measurableSet_Icc⟩

theorem wideValue_eq_arc_sum {n : ℕ} (hsep : 2 * shortUpper n * height n < n) :
    wideValue n = ∑ i ∈ arcIndices n, sumKernel n (kernel (rationalArc n i)) := by
  unfold wideValue sumKernel
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : comparable n r.2.1 s.2.1
  · simp only [h, ite_true, wide_kernel_eq_sum hsep, mul_sum]
  · simp [h]

theorem wide_arcs_eventually_disjoint :
    ∀ᶠ n : ℕ in atTop, 2 * shortUpper n * height n < n := by
  let K : ℝ := 24 / Real.log 2
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  have hlimit : Tendsto (fun n : ℕ => (512 * K ^ 2) * (n : ℝ) ^ (-(1 / 6 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := 512 * K ^ 2)).mul h
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlimit.eventually_lt_const one_pos] with n hn hlim
  let x : ℝ := n
  have hx : (2 : ℝ) ≤ x := by
    change (2 : ℝ) ≤ (n : ℝ)
    exact_mod_cast hn
  have hx₀ : 0 < x := zero_lt_two.trans_le hx
  have hpower : (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ x + 2 := by
    change (2 : ℝ) ^ Nat.log 2 (n + 2) ≤ (n : ℝ) + 2
    exact_mod_cast Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
  have hlinear := (Real.log_le_log_iff (by positivity) (show 0 < x + 2 by linarith)).mpr hpower
  rw [Real.log_pow] at hlinear
  have hrpow : (x + 2) ^ (1 / 12 : ℝ) ≤ 2 * x ^ (1 / 12 : ℝ) := calc
    _ ≤ (2 * x) ^ (1 / 12 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [hx]) (by norm_num)
    _ = (2 : ℝ) ^ (1 / 12 : ℝ) * x ^ (1 / 12 : ℝ) :=
      Real.mul_rpow (by norm_num) hx₀.le
    _ ≤ _ := by
      gcongr
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (1 / 12 : ℝ) ≤ 1)
  have hL : (Nat.log 2 (n + 2) : ℝ) ≤ K * x ^ (1 / 12 : ℝ) := by
    have hlog := Real.log_le_rpow_div (show 0 ≤ x + 2 by positivity)
      (by norm_num : (0 : ℝ) < 1 / 12)
    have hh : (Nat.log 2 (n + 2) : ℝ) * Real.log 2 ≤ 24 * x ^ (1 / 12 : ℝ) := by
      linarith only [hlinear, hlog, hrpow]
    calc
      _ ≤ (24 * x ^ (1 / 12 : ℝ)) / Real.log 2 := (le_div_iff₀ hlog₂).2 hh
      _ = _ := by dsimp [K]; ring
  have hQ : (shortUpper n : ℝ) ≤ x ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hfactor : x ^ (5 / 6 : ℝ) = x ^ (-(1 / 6 : ℝ)) * x := by
    rw [show (5 / 6 : ℝ) = -(1 / 6) + 1 by norm_num, Real.rpow_add hx₀, Real.rpow_one]
  have hsep : (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < x := calc
    _ = 512 * (shortUpper n : ℝ) ^ 2 * (Nat.log 2 (n + 2) : ℝ) ^ 2 := by
      unfold height
      push_cast
      ring
    _ ≤ 512 * (x ^ (1 / 3 : ℝ)) ^ 2 * (K * x ^ (1 / 12 : ℝ)) ^ 2 := by
      gcongr
    _ = (512 * K ^ 2) * ((x ^ (1 / 3 : ℝ)) ^ 2 * (x ^ (1 / 12 : ℝ)) ^ 2) := by ring
    _ = (512 * K ^ 2) * x ^ (5 / 6 : ℝ) := by
      rw [← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_mul_natCast hx₀.le, ← Real.rpow_add hx₀]
      norm_num
    _ < x := by
      rw [hfactor, ← mul_assoc]
      simpa only [one_mul] using mul_lt_mul_of_pos_right hlim hx₀
  change (2 : ℝ) * (shortUpper n : ℝ) * (height n : ℝ) < (n : ℝ) at hsep
  exact_mod_cast hsep

theorem wideValue_eventually_eq_arc_sum :
    ∀ᶠ n : ℕ in atTop, wideValue n = ∑ i ∈ arcIndices n, sumKernel n (kernel (rationalArc n i)) :=
  wide_arcs_eventually_disjoint.mono fun _ hn => wideValue_eq_arc_sum hn

end

end Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

end

section

open Finset MeasureTheory Set
open scoped Classical Interval

namespace B22BalancedArcEnergy

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem integral_symmetric_neg_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r Z : ℝ} (hr : 0 ≤ r) (hZ : 0 < Z) (f : ℝ → E) :
    (∫ β in Icc (-r) r, f (-Z*β)) =
      Z⁻¹ • ∫ B in Icc (-(Z*r)) (Z*r), f B := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hr]),
    intervalIntegral.integral_comp_mul_left _ (neg_ne_zero.mpr hZ.ne')]
  rw [show -Z*(-r)=Z*r by ring, show -Z*r=-(Z*r) by ring,
    intervalIntegral.integral_symm (f := f) (-(Z*r)) (Z*r),
    inv_neg,neg_smul,smul_neg,neg_neg]
  rw [intervalIntegral.integral_of_le (by linarith only [mul_nonneg hZ.le hr]),
    integral_Icc_eq_integral_Ioc]

theorem integral_centered_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r c : ℝ} (hr : 0 ≤ r) (hlo : 0 ≤ c-r) (hhi : c+r ≤ 1) (f : ℝ → E) :
    (∫ t in Ioc (0 : ℝ) 1 ∩ Icc (c-r) (c+r), f t) =
      ∫ β in Icc (-r) r, f (c+β) := by
  have hSet : Ioc (0 : ℝ) 1 ∩ Ioc (c-r) (c+r) = Ioc (c-r) (c+r) := by
    exact inter_eq_right.mpr (Ioc_subset_Ioc hlo hhi)
  calc
    _ = ∫ t in Ioc (0 : ℝ) 1 ∩ Ioc (c-r) (c+r), f t := by
      apply setIntegral_congr_set
      filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := c-r) (b := c+r)] with x hx
      exact and_congr_right fun _ => hx.symm
    _ = ∫ t in c-r..c+r, f t := by rw [hSet,intervalIntegral.integral_of_le (by linarith only [hr])]
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith only [hr]),
        intervalIntegral.integral_comp_add_left]
      simp only [sub_eq_add_neg]

theorem integral_wrapped_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1) {f : ℝ → E} (hf : Continuous f)
    (hp : Function.Periodic f 1) :
    (∫ t in Ioc (0 : ℝ) 1 ∩ Icc (-r) r, f t) +
      (∫ t in Ioc (0 : ℝ) 1 ∩ Icc (1-r) (1+r), f t) =
      ∫ β in Icc (-r) r, f β := by
  have hleft : Ioc (0 : ℝ) 1 ∩ Icc (-r) r = Ioc 0 r := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Icc]
    constructor
    · exact fun h => ⟨h.1.1,h.2.2⟩
    · intro h
      exact ⟨⟨h.1,h.2.trans hr₁⟩,⟨by linarith only [h.1,hr],h.2⟩⟩
  have hright : Ioc (0 : ℝ) 1 ∩ Ioc (1-r) (1+r) = Ioc (1-r) 1 := by
    ext x
    simp only [Set.mem_inter_iff,Set.mem_Ioc]
    constructor
    · exact fun h => ⟨h.2.1,h.1.2⟩
    · intro h
      exact ⟨⟨by linarith only [h.1,hr₁],h.2⟩,⟨h.1,by linarith only [h.2,hr]⟩⟩
  have hrightAE : (Ioc (0 : ℝ) 1 ∩ Icc (1-r) (1+r)) =ᵐ[volume] Ioc (1-r) 1 := by
    rw [← hright]
    filter_upwards [Ioc_ae_eq_Icc (μ := volume) (a := 1-r) (b := 1+r)] with x hx
    exact and_congr_right fun _ => hx.symm
  rw [hleft,setIntegral_congr_set hrightAE, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : -r ≤ r),
    ← intervalIntegral.integral_of_le hr,
    ← intervalIntegral.integral_of_le (by linarith only [hr] : 1-r ≤ 1)]
  have hTranslate : (∫ t in 1-r..1, f t) = ∫ t in -r..0, f t := by
    have h := intervalIntegral.integral_comp_add_right (a := -r) (b := 0) f 1
    simp only [show (fun x : ℝ => f (x+1)) = f from funext hp,zero_add] at h
    simpa only [neg_add_eq_sub] using h.symm
  rw [hTranslate,add_comm]
  exact intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

theorem arcRadius_inside {n q c : ℕ} (hn : 0 < n) (hq : 1 < q)
    (hH : height n ≤ n) (hc : c ≤ q) (hco : c.Coprime q) :
    0 ≤ (c : ℝ)/q-arcRadius n (q,c) ∧ (c : ℝ)/q+arcRadius n (q,c) ≤ 1 := by
  have hc₁ : 0 < c := by
    by_contra! h
    have h' : c=0 := by omega
    simp [h'] at hco
    omega
  have hc₂ : c < q := by
    by_contra! h
    have h' : c=q := by omega
    simp [h'] at hco
    omega
  have hq' : 0 < (q : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have hr : arcRadius n (q,c) ≤ 1/(q : ℝ) := by
    unfold arcRadius
    change (height n : ℝ)/((q : ℝ)*n) ≤ _
    rw [div_mul_eq_div_div_swap]
    apply div_le_div_of_nonneg_right _ hq'.le
    exact (div_le_one hn').mpr (by exact_mod_cast hH)
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc₁
  have hc'' : (c : ℝ)+1 ≤ q := by exact_mod_cast hc₂
  constructor
  · exact sub_nonneg.mpr (hr.trans (div_le_div_of_nonneg_right hc' hq'.le))
  · calc
      _ ≤ (c : ℝ)/q+1/q := add_le_add_right hr _
      _ = ((c : ℝ)+1)/q := by rw [add_div]
      _ ≤ 1 := (div_le_one hq').mpr hc''

end
end B22BalancedArcEnergy

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedActualBoxEnergy

noncomputable section

open B22BalancedBoxPhysicalAtoms B22BalancedBoxMellinBudget B22BalancedBoxContinuousPole
open B22BalancedGaussLogRow B22BalancedMellinRows B22BalancedMellinFactors B22BalancedGaussEnergy
open B22BalancedLowMellin B22BalancedLongBoxSpectrum B22BalancedMarked B22BalancedLogEnergy
open B22BalancedWidePhysicalCutoff B22BalancedArcEnergy B22BalancedBoxRowIdentity B22BalancedMellinTail
open B13BilateralVaughanReductionProof

def physicalBoxDiscrete (q c : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (δ P n β : ℝ) : ℂ :=
  let S := longBox longLogBump P (Real.log 4)
  ∑ z ∈ s ×ˢ S, w z.1*logPrimeWeight longLogBump P z.2*
      (physicalCutoff δ ((z.1 : ℝ)*(z.2 : ℝ)/n) : ℂ)*
      DyadicMixedB4Geometric.phase ((z.1 : ℝ)*(z.2 : ℝ)*((c : ℝ)/q+β))

def physicalBoxMain (r : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (δ P n β : ℝ) : ℂ :=
  (DyadicMixedB4MoebiusGauss.moebiusComplex r/(r.totient : ℂ)) *
    ∑ a ∈ s, w a * ∫ x, continuousPhysicalAtom δ P n (a : ℝ) β x

set_option maxHeartbeats 3000000 in
/-- The Mellin square estimate for the signed physical remainder, integrated
exactly in the original angular coordinate and summed over original numerators. -/
theorem physicalBox_layer_energy {r g q M : ℕ} [NeZero r]
    (hg : 0 < g) (hq : q=g*r) (s : Finset ℕ)
    (aUnit : ℕ → (ZMod r)ˣ) (w : ℕ → ℂ)
    (u : ℕ → (ZMod r)ˣ)
    (hu : ∀ c ∈ (range q).filter (fun c => c.Coprime q), (u c : ZMod r) = (c : ZMod r))
    (hM : ∀ a ∈ s, a≤M) (hg' : ∀ a ∈ s, g∣a)
    (haU : ∀ a ∈ s, (aUnit a : ZMod r) = ((a/g : ℕ) : ZMod r))
    {δ A P n : ℝ} (hδ : 0 < δ) (hA : 0 < A) (hP : 0 < P) (hn : 0 < n)
    (ha : ∀ a ∈ s, 1 ≤ (a : ℝ)/A ∧ (a : ℝ)/A ≤ 2)
    (hp : ∀ p ∈ longBox longLogBump P (Real.log 4), 1 ≤ (p : ℝ)/P ∧ (p : ℝ)/P ≤ 4)
    (hPr : (r : ℝ) < P)
    {T b D V J : ℝ} (hT : 0 < T) (hb : 0 ≤ b) (hD : 0 ≤ D) (hV : 0 ≤ V) (hJ : 0 ≤ J)
    {j : ℕ} (hj : 1 < j)
    (hbudget : ∀ B ∈ Set.Icc (-(A*P*b)) (A*P*b),
      fourierDerivativeBudget (logTest (boxCutoff δ (A*P/n)) B) j ≤ D)
    (hE : ∀ t ∈ Set.Icc (-2*T) (2*T), ∀ χ,
      ‖longError (longBox longLogBump P (Real.log 4)) (longBoxUnit r)
        (logPrimeWeight longLogBump P) (fun p => Real.log (p : ℝ)-Real.log P)
        (longBoxPole longLogBump_support longLogBump_smooth P) t χ‖^2 ≤ V)
    (hMass : ∀ c ∈ (range q).filter (fun c => c.Coprime q),
      spectrumMass (s ×ˢ longBox longLogBump P (Real.log 4))
        (gaussAtoms aUnit (longBoxUnit r) w (logPrimeWeight longLogBump P) (u c))
        (gaussPole (r := r) s w (fun a => Real.log (a : ℝ)-Real.log A)
          (longBoxPole longLogBump_support longLogBump_smooth P)) ≤ J) :
    (∑ c ∈ (range q).filter (fun c => c.Coprime q), ∫ β in Set.Icc (-b) b,
      ‖physicalBoxDiscrete q c s w δ P n β-physicalBoxMain r s w δ P n β‖^2) ≤
      (A*P)⁻¹*((2*(Real.exp (-5))⁻¹)*(4*T)*((q : ℝ)*V*(↑(M/q+1)*(∑ a ∈ s, ‖w a‖^2)))+
        (q : ℝ)*(4*(A*P*b)*(2*(D*J)*(T^(1-(j : ℝ))/((j : ℝ)-1)))^2)) := by
  let α := Real.exp (-5)
  let hα : 0 < α := Real.exp_pos _
  let hαβ : α ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  let S := longBox longLogBump P (Real.log 4)
  let ρ := longBoxPole longLogBump_support longLogBump_smooth P
  let x (a : ℕ) := Real.log (a : ℝ)-Real.log A
  let y (p : ℕ) := Real.log (p : ℝ)-Real.log P
  let R := A*P*b
  let F (c : ℕ) (B : ℝ) := logRow (s ×ˢ S)
    (gaussAtoms aUnit (longBoxUnit r) w (logPrimeWeight longLogBump P) (u c))
    (fun z => x z.1+y z.2) (gaussPole (r := r) s w x ρ)
    (logTestSchwartz hα hαβ (boxCutoff_support δ (A*P/n)) (boxCutoff_smooth hδ (A*P/n)) B)
  have hpU : ∀ p ∈ S, (longBoxUnit r p : ZMod r) = (p : ZMod r) := by
    apply longBoxUnit_cast longLogBump_support hP
    simpa only [Real.exp_zero,mul_one] using hPr
  have hF (c : ℕ) (hc : c ∈ (range q).filter (fun c => c.Coprime q)) (β : ℝ) :
      F c (-(A*P)*β) = physicalBoxDiscrete q c s w δ P n β-physicalBoxMain r s w δ P n β := by
    exact gauss_logRow_eq_physical hg hq c (u c) (hu c hc) s S aUnit (longBoxUnit r) w
      (logPrimeWeight longLogBump P) (fun a ha' => ⟨hg' a ha',haU a ha'⟩) hpU hδ hA hP hn ha hp β
  have hscale :
      (∑ c ∈ (range q).filter (fun c => c.Coprime q), ∫ β in Set.Icc (-b) b,
        ‖physicalBoxDiscrete q c s w δ P n β-physicalBoxMain r s w δ P n β‖^2) =
        (A*P)⁻¹*∑ c ∈ (range q).filter (fun c => c.Coprime q),
          ∫ B in Set.Icc (-R) R, ‖F c B‖^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun c hc => ?_
    simp_rw [← hF c hc]
    exact integral_symmetric_neg_mul hb (mul_pos hA hP) (fun B => ‖F c B‖^2)
  rw [hscale]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu' : ∀ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)), (u c : ZMod r) = (c : ZMod r) := by
    rw [← hq]
    exact hu
  have hMass' : ∀ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      spectrumMass (s ×ˢ S) (gaussAtoms aUnit (longBoxUnit r) w (logPrimeWeight longLogBump P) (u c))
        (gaussPole (r := r) s w x ρ) ≤ J := by rw [← hq]; exact hMass
  have h := gaussBox_energy s S aUnit (longBoxUnit r) w (logPrimeWeight longLogBump P) x y ρ u hu'
    hM hg' haU hα hαβ (boxCutoff_support δ (A*P/n)) (boxCutoff_smooth hδ (A*P/n))
    (boxCutoff_unit δ (A*P/n)) hT (show 0 ≤ R by dsimp only [R]; positivity) hD hV hJ hj hbudget hE hMass'
  change (∑ c ∈ (range (g*r)).filter (fun c => c.Coprime (g*r)),
      ∫ B in Set.Icc (-R) R, ‖F c B‖^2) ≤ _ at h
  simpa only [← Nat.cast_mul,← hq,R,α] using h

end
end B22BalancedActualBoxEnergy

end

section

open Filter Finset
open scoped Classical

namespace B22BalancedPrincipalAssembly

noncomputable section

open B22BalancedPrincipalBox B22BalancedPrincipalMass B22BalancedContinuousPairing B22BalancedPrincipalProgressions
open B22BalancedLargeRamanujan
open B13BilateralVaughanReductionProof.DyadicMixedB4ArcCenters
open B13BilateralVaughanReductionProof.DyadicMixedB4Ramanujan
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def principalArcCoefficient (q n : ℕ) : ℂ :=
  if q=1 then 1 else ramanujan q (-(n : ℤ))

private theorem principalArcCoefficient_tail :
    ∃ C > (0 : ℝ), ∀ n T Q : ℕ, n ≠ 0 → 1 ≤ T →
      (∑ q ∈ Ioc T Q, ‖principalArcCoefficient q n‖/(q : ℝ)^2) ≤
        C*(T : ℝ)^(-1/2 : ℝ)*(n.divisors.card : ℝ) := by
  obtain ⟨C,hC,h⟩ := fixed_target_large_ramanujan
  refine ⟨C,hC,fun n T Q hn hT => ?_⟩
  refine le_trans ?_ (h n T Q hn hT)
  refine le_of_eq (sum_congr rfl fun q hq => ?_)
  have hq' := hT.trans_lt (mem_Ioc.mp hq).1
  have hne : q ≠ 1 := by omega
  rw [principalArcCoefficient,ite_eq_right hne,norm_ramanujan_neg]

private theorem principalArcCoefficient_total :
    ∃ C > (0 : ℝ), ∀ n Q : ℕ, n ≠ 0 →
      (∑ q ∈ Ioc 0 Q, ‖principalArcCoefficient q n‖/(q : ℝ)^2) ≤
        C*(n.divisors.card : ℝ) := by
  obtain ⟨C,hC,h⟩ := principalArcCoefficient_tail
  refine ⟨C+1,by positivity,fun n Q hn => ?_⟩
  let w (q : ℕ) := ‖principalArcCoefficient q n‖/(q : ℝ)^2
  have hD : (1 : ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn⟩⟩
  have hw₁ : w 1 = 1 := by norm_num [w,principalArcCoefficient]
  change (∑ q ∈ Ioc 0 Q, w q) ≤ _
  by_cases hQ : 1 ≤ Q
  · have hI : Ioc 0 Q = insert 1 (Ioc 1 Q) := by
      ext q
      simp only [mem_Ioc,mem_insert]
      omega
    rw [hI,sum_insert (by simp),hw₁]
    have H := h n 1 Q hn le_rfl
    norm_num at H
    nlinarith
  · have hQ₀ : Q=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (not_le.mp hQ))
    rw [hQ₀,Ioc_eq_empty_of_le le_rfl,sum_empty]
    positivity

set_option maxHeartbeats 1000000 in
private theorem all_principal_arc_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ n q lo hi : ℕ, 0 < q → q ≤ n → hi ≤ n →
      ∀ B₁ B₂ : PrincipalWindow n, ∀ R ⊆ Ioc 0 n, ∀ S : Set ℝ, ∀ target : ℝ → ℂ,
        (∀ β, ‖target β‖ = 1) →
        ‖principalArcPair q lo hi B₁ B₂ R S target‖ ≤
          C * B₁.K*B₂.K*(n : ℝ)*(n : ℝ)^(6*ε)*(logScale n)^2/(q : ℝ)^2 := by
  obtain ⟨C,hC,hM⟩ := principal_absolute_mass hε
  refine ⟨C^2,by positivity,fun n q lo hi hq hqn hin B₁ B₂ R hR S target ht => ?_⟩
  let X := C*(n : ℝ)^(3*ε)*logScale n/(q : ℝ)
  let U := Real.sqrt (n : ℝ)*B₁.K*X
  have hK₁ := (abs_nonneg _).trans (B₁.primeBound 0)
  have hK₂ := (abs_nonneg _).trans (B₂.primeBound 0)
  have hL := zero_le_one.trans (one_le_logScale n)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hqR : (q : ℝ) ≠ 0 := by positivity
  have hn : (0 : ℝ) < n := by exact_mod_cast hq.trans_le hqn
  have hs (b : ℕ) :
      (Ioc lo hi).filter (fun a => comparable n a b) ⊆ Ioc 0 n := by
    intro a ha
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_filter.mp ha).1
    exact mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt hlo,hhi.trans hin⟩
  have hLeft (b : ℕ) (_ : b ∈ R) :
      eNorm (principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) B₁) ≤ U :=
    (principal_frequency_l2_abs _ B₁ (hs b)).trans
      (mul_le_mul_of_nonneg_left (hM n q hq hqn _ (hs b)) (by positivity))
  calc
    _ ≤ U*(Real.sqrt (n : ℝ)*B₂.K)*
        ∑ b ∈ R, ‖shortWeight n b‖*|principalFactor q b|/(b : ℝ) :=
      principalArcPair_per_bound B₁ B₂ R hR S target ht hU hLeft
    _ ≤ U*(Real.sqrt (n : ℝ)*B₂.K)*X :=
      mul_le_mul_of_nonneg_left (hM n q hq hqn R hR) (by positivity)
    _ = _ := by
      dsimp [U,X]
      rw [show (Real.sqrt (n : ℝ)*B₁.K*(C*(n : ℝ)^(3*ε)*logScale n/q))*
          (Real.sqrt (n : ℝ)*B₂.K)*(C*(n : ℝ)^(3*ε)*logScale n/q) =
          C^2*B₁.K*B₂.K*(Real.sqrt (n : ℝ))^2*((n : ℝ)^(3*ε)*(n : ℝ)^(3*ε))*(logScale n)^2/(q : ℝ)^2
        by ring, Real.sq_sqrt hn.le,← Real.rpow_add hn,show 3*ε+3*ε=6*ε by ring]

set_option maxHeartbeats 1000000 in
private theorem small_principal_arc_pair {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ q lo hi : ℕ, ∀ A : ℝ,
        0 < q → q ≤ n → (q : ℝ) ≤ (n : ℝ)^(1/10000 : ℝ) →
        lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
        (n : ℝ)^(1/4 : ℝ) ≤ A →
        ∀ B₁ B₂ : PrincipalWindow n, ∀ R ⊆ Ioc 0 n, ∀ S : Set ℝ, ∀ target : ℝ → ℂ,
          (∀ β, ‖target β‖ = 1) →
          ‖principalArcPair q lo hi B₁ B₂ R S target‖ ≤
            C*B₁.K*B₂.K*(n : ℝ)*(n : ℝ)^(3*ε-1/200)*logScale n/(q : ℝ)^2 := by
  obtain ⟨C,hC,hU⟩ := small_principal_frequency_l2
  obtain ⟨D,hD,hM⟩ := principal_absolute_mass hε
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [hU] with n hn q lo hi A hq hqn hcut hI hlen hlo hA B₁ B₂ R hR S target ht
  let U := Real.sqrt (n : ℝ)*(C*B₁.K/(q : ℝ)*(n : ℝ)^(-1/200 : ℝ))
  have hK₁ := (abs_nonneg _).trans (B₁.primeBound 0)
  have hK₂ := (abs_nonneg _).trans (B₂.primeBound 0)
  have hU₀ : 0 ≤ U := by dsimp [U]; positivity
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hq.trans_le hqn
  calc
    _ ≤ U*(Real.sqrt (n : ℝ)*B₂.K)*
        ∑ b ∈ R, ‖shortWeight n b‖*|principalFactor q b|/(b : ℝ) :=
      principalArcPair_per_bound B₁ B₂ R hR S target ht hU₀
        (fun b _ => hn q lo hi b A hq hcut hI hlen hlo hA B₁)
    _ ≤ U*(Real.sqrt (n : ℝ)*B₂.K)*(D*(n : ℝ)^(3*ε)*logScale n/(q : ℝ)) :=
      mul_le_mul_of_nonneg_left (hM n q hq hqn R hR) (by positivity)
    _ = _ := by
      dsimp [U]
      rw [show (Real.sqrt (n : ℝ)*(C*B₁.K/q*(n : ℝ)^(-1/200 : ℝ)))*
          (Real.sqrt (n : ℝ)*B₂.K)*(D*(n : ℝ)^(3*ε)*logScale n/(q : ℝ)) =
          (C*D)*B₁.K*B₂.K*(Real.sqrt (n : ℝ))^2*((n : ℝ)^(3*ε)*(n : ℝ)^(-1/200 : ℝ))*logScale n/(q : ℝ)^2
        by ring, Real.sq_sqrt hn₀.le,← Real.rpow_add hn₀]
      congr 2
      ring

private def smallDenominator (n : ℕ) : ℕ := ⌊(n : ℝ)^(1/10000 : ℝ)⌋₊

/-- Sum both principal rows over the original numerator coefficient and the
complete denominator range, with the exact comparable windows preserved. -/
theorem fixed_target_principal_sum_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ Q lo hi : ℕ, ∀ A : ℝ,
      Q ≤ n → hi ≤ n → lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
      (n : ℝ)^(1/4 : ℝ) ≤ A →
      ∀ B₁ B₂ : PrincipalWindow n, ∀ R ⊆ Ioc 0 n, ∀ S : ℕ → Set ℝ, ∀ target : ℝ → ℂ,
        (∀ β, ‖target β‖ = 1) →
        ‖∑ q ∈ Ioc 0 Q, principalArcCoefficient q n * principalArcPair q lo hi B₁ B₂ R (S q) target‖ ≤
          C*B₁.K*B₂.K*(n : ℝ)*(n : ℝ)^(6*ε)*(logScale n)^2*(n.divisors.card : ℝ)*
            ((n : ℝ)^(-1/200 : ℝ) + (smallDenominator n : ℝ)^(-1/2 : ℝ)) := by
  obtain ⟨C,hC,hLarge⟩ := all_principal_arc_pair hε
  obtain ⟨D,hD,hSmall⟩ := small_principal_arc_pair hε
  obtain ⟨E,hE,hRam⟩ := principalArcCoefficient_tail
  obtain ⟨F,hF,hAllRam⟩ := principalArcCoefficient_total
  let U := max C D
  let V := max E F
  have hU : 0 < U := hC.trans_le (le_max_left _ _)
  have hV : 0 < V := hE.trans_le (le_max_left _ _)
  refine ⟨U*V,by positivity,?_⟩
  filter_upwards [hSmall,eventually_ge_atTop (1 : ℕ)] with n hn hn₁ Q lo hi A hQ hhi hI hl hlo hA B₁ B₂ R hR S target ht
  let T := smallDenominator n
  let x : ℝ := n
  let L := logScale n
  let M := U*B₁.K*B₂.K*x*x^(6*ε)*L^2
  let s := x^(-1/200 : ℝ)
  let w (q : ℕ) := ‖principalArcCoefficient q n‖/(q : ℝ)^2
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn₁
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hL : 1 ≤ L := one_le_logScale n
  have hK₁ := (abs_nonneg _).trans (B₁.primeBound 0)
  have hK₂ := (abs_nonneg _).trans (B₂.primeBound 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hs : 0 ≤ s := Real.rpow_nonneg hx₀.le _
  have hw (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have hT : 1 ≤ T := Nat.le_floor (Real.one_le_rpow hx (by norm_num))
  have hTupper : (T : ℝ) ≤ x^(1/10000 : ℝ) := Nat.floor_le (by positivity)
  have hh (q : ℕ) (hq : q ∈ Ioc 0 Q) :
      ‖principalArcCoefficient q n * principalArcPair q lo hi B₁ B₂ R (S q) target‖ ≤
        M*s*w q + if T < q then M*w q else 0 := by
    obtain ⟨hq₀,hqQ⟩ := mem_Ioc.mp hq
    have hqn : q ≤ n := hqQ.trans hQ
    have hqR : 0 < (q : ℝ) := by positivity
    by_cases H : T < q
    · rw [ite_eq_left H,norm_mul]
      have hp := hLarge n q lo hi hq₀ hqn hhi B₁ B₂ R hR (S q) target ht
      have hp' : ‖principalArcPair q lo hi B₁ B₂ R (S q) target‖ ≤ M/(q : ℝ)^2 := hp.trans
        (by dsimp [M,x,L]; gcongr; exact le_max_left _ _)
      exact ((mul_le_mul_of_nonneg_left hp' (norm_nonneg _)).trans_eq (by dsimp [w]; ring)).trans
        (le_add_of_nonneg_left (by positivity))
    · rw [ite_eq_right H,add_zero,norm_mul]
      have hQR : (q : ℝ) ≤ T := by exact_mod_cast le_of_not_gt H
      have hp := hn q lo hi A hq₀ hqn (hQR.trans hTupper) hI hl hlo hA B₁ B₂ R hR (S q) target ht
      have hp' : ‖principalArcPair q lo hi B₁ B₂ R (S q) target‖ ≤ M*s/(q : ℝ)^2 := by
        refine hp.trans ?_
        have hXX : x^(3*ε) ≤ x^(6*ε) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
        have hLL : L ≤ L^2 := by nlinarith
        have hD' : D ≤ U := le_max_right _ _
        calc
          _ = D*B₁.K*B₂.K*x*x^(3*ε)*L*s/(q : ℝ)^2 := by
            dsimp only [s,x,L]
            have he : (n : ℝ)^(3*ε-1/200) = (n : ℝ)^(3*ε)*(n : ℝ)^(-1/200 : ℝ) := by
              rw [← Real.rpow_add hx₀]
              congr 1
              ring
            rw [he]
            ring
          _ ≤ _ := by dsimp only [M]; gcongr
      exact (mul_le_mul_of_nonneg_left hp' (norm_nonneg _)).trans_eq (by dsimp [w]; ring)
  have hcut : (Ioc 0 Q).filter (fun q => T < q) = Ioc T Q := by
    ext q
    simp only [mem_filter,mem_Ioc]
    omega
  have hsum₁ := hAllRam n Q (by omega)
  have hsum₂ := hRam n T Q (by omega) hT
  refine (norm_sum_le _ _).trans ((sum_le_sum hh).trans ?_)
  change (∑ q ∈ Ioc 0 Q, (M*s*w q + (if T < q then M*w q else 0))) ≤ _
  rw [sum_add_distrib,← sum_filter,hcut,← mul_sum,← mul_sum]
  have hsum₁' := hsum₁.trans (mul_le_mul_of_nonneg_right (le_max_right E F) (Nat.cast_nonneg _))
  have hsum₂' := hsum₂.trans (by
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_right (le_max_left E F) (by positivity)
    · positivity)
  calc
    _ ≤ M*s*(V*(n.divisors.card : ℝ)) +
          M*(V*(T : ℝ)^(-1/2 : ℝ)*(n.divisors.card : ℝ)) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hsum₁' (by positivity))
        (mul_le_mul_of_nonneg_left hsum₂' hM)
    _ = _ := by dsimp [M,s,T,x,L]; ring

/-- The full continuous principal contribution of one pair of smooth boxes
has a uniform power saving at the individual target. -/
theorem fixed_target_principal_sum_power_saving :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ Q lo hi : ℕ, ∀ A : ℝ,
      Q ≤ n → hi ≤ n → lo ≤ hi → (hi : ℝ)-lo ≤ A → A ≤ (lo+1 : ℕ) →
      (n : ℝ)^(1/4 : ℝ) ≤ A →
      ∀ B₁ B₂ : PrincipalWindow n, ∀ R ⊆ Ioc 0 n, ∀ S : ℕ → Set ℝ, ∀ target : ℝ → ℂ,
        (∀ β, ‖target β‖ = 1) →
        ‖∑ q ∈ Ioc 0 Q, principalArcCoefficient q n * principalArcPair q lo hi B₁ B₂ R (S q) target‖ ≤
          C*B₁.K*B₂.K*(n : ℝ)^(1-1/50000 : ℝ) := by
  let ε : ℝ := 1/2000000
  have hε : 0 < ε := by norm_num
  obtain ⟨C,hC,hMain⟩ := fixed_target_principal_sum_bound hε
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow hε
  have hCut := ((tendsto_rpow_atTop (show (0 : ℝ) < 1/10000 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop (2 : ℝ))
  refine ⟨3*C*D*(200001 : ℝ)^2,by positivity,?_⟩
  filter_upwards [hMain,hCut,eventually_ge_atTop (1 : ℕ)] with n hn hCut hn₁ Q lo hi A hQ hhi hI hlen hlo hA B₁ B₂ R hR S target ht
  let x : ℝ := n
  have hx : 1 ≤ x := by dsimp [x]; exact_mod_cast hn₁
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  change 2 ≤ x^(1/10000 : ℝ) at hCut
  have hL : logScale n ≤ 200001*x^(1/200000 : ℝ) := by
    have h := Real.log_le_rpow_div hx₀.le (by norm_num : (0 : ℝ) < 1/200000)
    have h1 := Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/200000)
    change 1+Real.log x ≤ _
    linarith
  have hL2 : (logScale n)^2 ≤ (200001 : ℝ)^2*x^(1/100000 : ℝ) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_logScale n)) hL _).trans_eq ?_
    rw [mul_pow,← Real.rpow_mul_natCast hx₀.le]
    norm_num
  have hT₀ : x^(1/10000 : ℝ)/2 ≤ (smallDenominator n : ℝ) := by
    have h := Nat.lt_floor_add_one (x^(1/10000 : ℝ))
    change x^(1/10000 : ℝ) < (smallDenominator n : ℝ)+1 at h
    linarith
  have hT : (smallDenominator n : ℝ)^(-1/2 : ℝ) ≤ 2*x^(-1/20000 : ℝ) := by
    calc
      _ ≤ (x^(1/10000 : ℝ)/2)^(-1/2 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hT₀ (by norm_num)
      _ = x^(-1/20000 : ℝ)*(2 : ℝ)^(1/2 : ℝ) := by
        rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_mul hx₀.le,
          show (-1/2 : ℝ) = -(1/2) by ring,Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),div_inv_eq_mul]
        norm_num
      _ ≤ _ := by
        rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  have hsmall : x^(-1/200 : ℝ) ≤ x^(-1/20000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hpow : x^(-1/200 : ℝ) + (smallDenominator n : ℝ)^(-1/2 : ℝ) ≤ 3*x^(-1/20000 : ℝ) :=
    (add_le_add hsmall hT).trans_eq (by ring)
  have hK₁ := (abs_nonneg _).trans (B₁.primeBound 0)
  have hK₂ := (abs_nonneg _).trans (B₂.primeBound 0)
  have hτ' := hτ n (by omega)
  calc
    _ ≤ C*B₁.K*B₂.K*x*x^(6*ε)*(logScale n)^2*(n.divisors.card : ℝ)*
        (x^(-1/200 : ℝ)+(smallDenominator n : ℝ)^(-1/2 : ℝ)) := hn Q lo hi A hQ hhi hI hlen hlo hA B₁ B₂ R hR S target ht
    _ ≤ C*B₁.K*B₂.K*x*x^(6*ε)*((200001 : ℝ)^2*x^(1/100000 : ℝ))*
          (D*x^ε)*(3*x^(-1/20000 : ℝ)) := by gcongr
    _ = (3*C*D*(200001 : ℝ)^2)*B₁.K*B₂.K*x^(1+6*ε+1/100000+ε-1/20000 : ℝ) := by
      rw [show C*B₁.K*B₂.K*x*x^(6*ε)*((200001 : ℝ)^2*x^(1/100000 : ℝ))*
          (D*x^ε)*(3*x^(-1/20000 : ℝ)) =
        (3*C*D*(200001 : ℝ)^2)*B₁.K*B₂.K*
          (x*x^(6*ε)*x^(1/100000 : ℝ)*x^ε*x^(-1/20000 : ℝ)) by ring]
      nth_rw 1 [← Real.rpow_one x]
      rw [← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀,← Real.rpow_add hx₀]
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [ε])) (by positivity)

end
end B22BalancedPrincipalAssembly

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedBoxMainIdentity

noncomputable section

open B22BalancedBoxContinuousPole B22BalancedWidePhysicalCutoff B22BalancedMarked
open B22BalancedPrincipalBox B22BalancedActualBoxEnergy B22BalancedPrincipalProgressions
open B13BilateralVaughanReductionProof
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

def physicalScaleWindow {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y| ≤ K)
    (hKD : ∀ y, |markBump y + y*deriv markBump y| ≤ K) : PrincipalWindow n where
  P := P
  primeWeight := markBump
  physicalWeight x := physicalCutoff δ (x/(n : ℝ))
  K := K
  smoothPrime := markBump_smooth
  smoothPhysical := (physicalCutoff_smooth hδ).comp (by fun_prop)
  physicalSupport := by
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hw := physicalCutoff_support hδ hδ' (subset_closure (show x/(n : ℝ) ∈ Function.support (physicalCutoff δ) from hx))
    have hxl := (le_div_iff₀ hn').mp hw.1
    have hxu := (div_le_iff₀ hn').mp hw.2
    exact ⟨by nlinarith [mul_nonneg hδ.le hn'.le],by nlinarith [mul_nonneg hδ.le hn'.le]⟩
  primeBound := hK
  primeDerivBound := hKD
  physicalBound x := by
    obtain ⟨ha,hb⟩ := physicalCutoff_bounds δ (x/(n : ℝ))
    rwa [abs_of_nonneg ha]

theorem physicalAtom_integral_eq_fourier {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y| ≤ K)
    (hKD : ∀ y, |markBump y + y*deriv markBump y| ≤ K) (a : ℕ) (β : ℝ) :
    (∫ x, continuousPhysicalAtom δ P (n : ℝ) (a : ℝ) β x) =
      (𝓕 (individualSchwartz (physicalScaleWindow hn hδ hδ' P K hK hKD) a) : 𝓢(ℝ,ℂ)) (-β) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  let F := physicalScaleWindow hn hδ hδ' P K hK hKD
  have h : individualSchwartz F a x = ((((physicalCutoff δ (x/(n : ℝ)))*
     ((a : ℝ)⁻¹*markBump ((x/P)*(a : ℝ)⁻¹))) : ℝ) : ℂ) := rfl
  change continuousPhysicalAtom δ P (n : ℝ) (a : ℝ) β x =
    Complex.exp (((-2*Real.pi*x*(-β) : ℝ) : ℂ)*Complex.I) * individualSchwartz F a x
  rw [h,continuousPhysicalAtom,show (x/P)*(a : ℝ)⁻¹ = x/((a : ℝ)*P) by rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev]; ring]
  unfold DyadicMixedB4Geometric.phase
  have he : (((2*Real.pi*(x*β) : ℝ) : ℂ)*Complex.I) =
      (((-2*Real.pi*x*(-β) : ℝ) : ℂ)*Complex.I) := by push_cast; ring
  rw [he,mul_comm]

def physicalBoxPrincipal (q : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) (δ P n β : ℝ) : ℂ :=
  ∑ a ∈ s, (DyadicMixedB4MoebiusGauss.moebiusComplex (q/a.gcd q)/
    ((q/a.gcd q).totient : ℂ)) * w a * ∫ x, continuousPhysicalAtom δ P n (a : ℝ) β x

theorem physicalBoxPrincipal_eq_frequency {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y| ≤ K)
    (hKD : ∀ y, |markBump y + y*deriv markBump y| ≤ K)
    (q : ℕ) (s : Finset ℕ) (β : ℝ) :
    physicalBoxPrincipal q s (fun a => (shortWeight n a : ℂ)) δ P n β =
      principalFrequency q s (physicalScaleWindow hn hδ hδ' P K hK hKD) (-β) := by
  rw [physicalBoxPrincipal,principalFrequency]
  simp only [SchwartzMap.sum_apply,smul_apply,smul_eq_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [physicalAtom_integral_eq_fourier hn hδ hδ' P K hK hKD,
    principalCoeff,principalFactor,DyadicMixedB4MoebiusGauss.moebiusComplex,
    Complex.ofReal_mul,Complex.ofReal_div]
  let r := q/a.gcd q
  let f := (𝓕 (individualSchwartz (physicalScaleWindow hn hδ hδ' P K hK hKD) a) : 𝓢(ℝ,ℂ)) (-β)
  change (ArithmeticFunction.moebius r : ℂ)/(r.totient : ℂ)*(shortWeight n a : ℂ)*f =
    ((shortWeight n a : ℂ)*(((ArithmeticFunction.moebius r : ℝ) : ℂ)/
      ((r.totient : ℝ) : ℂ)))*f
  push_cast
  ring

theorem physicalBoxMain_continuous {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y| ≤ K)
    (hKD : ∀ y, |markBump y + y*deriv markBump y| ≤ K)
    (r : ℕ) (s : Finset ℕ) (w : ℕ → ℂ) :
    Continuous (physicalBoxMain r s w δ P n) := by
  let F := physicalScaleWindow hn hδ hδ' P K hK hKD
  unfold physicalBoxMain
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_const.mul ?_)
  simp_rw [physicalAtom_integral_eq_fourier hn hδ hδ' P K hK hKD]
  exact ((𝓕 (individualSchwartz F a) : 𝓢(ℝ,ℂ))).continuous.comp continuous_neg

end
end B22BalancedBoxMainIdentity

end

section

open Finset MeasureTheory
open scoped Classical Interval

namespace B22BalancedArcCharts

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedArcEnergy B22BalancedWidePairing B22BalancedPhysicalEnergy

def chartRadius (n q : ℕ) : ℝ := (height n : ℝ)/((q : ℝ)*(n : ℝ))
def chartNumerators (q : ℕ) : Finset ℕ := (range q).filter (fun c => c.Coprime q)

theorem phase_periodic (h : ℤ) : Function.Periodic (phase h) 1 := by
  intro t
  unfold phase
  have hE : (((2 * Real.pi * ((h : ℝ) * (t+1)) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.pi * ((h : ℝ) * t) : ℝ) : ℂ) * Complex.I) +
        (h : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [hE,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem polynomial_periodic (s : Finset ProductRow) (w : ProductRow → ℂ) :
    Function.Periodic (polynomial s w) 1 := by
  intro t
  unfold polynomial
  exact sum_congr rfl fun i _ => congrArg (w i * ·) (phase_periodic _ t)

private theorem wide_indicator_old_charts {E : Type*} [AddCommMonoid E]
    {n : ℕ} (hsep : 2*shortUpper n*height n<n) (f : ℝ → E) (t : ℝ) :
    (wide n).indicator f t = ∑ i ∈ arcIndices n, (rationalArc n i).indicator f t := by
  by_cases ht : t ∈ wide n
  · obtain ⟨i,hi,hti⟩ := mem_wide_iff_rationalArc.mp ht
    rw [Set.indicator_of_mem ht,sum_eq_single_of_mem i hi,Set.indicator_of_mem hti]
    intro j hj hji
    apply Set.indicator_of_notMem
    intro htj
    exact (Set.disjoint_left.mp (rationalArc_disjoint hsep hj hi hji)) htj hti
  · rw [Set.indicator_of_notMem ht]
    symm
    refine sum_eq_zero fun i hi => Set.indicator_of_notMem ?_ _
    exact fun hti => ht (mem_wide_iff_rationalArc.mpr ⟨i,hi,hti⟩)

private theorem arc_old_fibre (n q : ℕ) (hq : q ∈ Ioc 0 (shortUpper n)) :
    (arcIndices n).filter (fun i => i.1=q) =
      ((Icc 0 q).filter (fun c => c.Coprime q)).map
        ⟨fun c => (q,c),fun _ _ h => congrArg Prod.snd h⟩ := by
  ext i
  obtain ⟨x,c⟩ := i
  simp only [mem_filter,mem_arcIndices,mem_map,mem_Icc,zero_le,true_and]
  constructor
  · rintro ⟨⟨h₀,h₁,hc,hcop⟩,rfl⟩
    exact ⟨c,⟨hc,hcop⟩,rfl⟩
  · rintro ⟨d,⟨hd,hd'⟩,he⟩
    change (q,d)=(x,c) at he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    exact ⟨⟨(mem_Ioc.mp hq).1,(mem_Ioc.mp hq).2,hd,hd'⟩,rfl⟩

private theorem old_to_new_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n q : ℕ) (hn : 0 < n) (hH : height n ≤ n) (hq : 0 < q)
    {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∑ c ∈ (Icc 0 q).filter (fun c => c.Coprime q),
      ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n (q,c), f t) =
      ∑ c ∈ chartNumerators q,
        ∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q), f ((c : ℝ)/q+β) := by
  have hr : 0 ≤ chartRadius n q := by unfold chartRadius; positivity
  by_cases hOne : q=1
  · subst q
    have hR : chartRadius n 1 ≤ 1 := by
      unfold chartRadius
      rw [Nat.cast_one,one_mul]
      exact (div_le_one (by positivity)).mpr (by exact_mod_cast hH)
    have h1 : (Icc 0 1).filter (fun c : ℕ => c.Coprime 1) = {0,1} := by decide
    have h0 : chartNumerators 1 = {0} := by decide
    rw [h1,h0,sum_insert (by decide),sum_singleton,sum_singleton]
    have hArc0 : rationalArc n (1,0) = Set.Icc (-(chartRadius n 1)) (chartRadius n 1) := by
      simp [rationalArc,arcCenter,arcRadius,chartRadius]
    have hArc1 : rationalArc n (1,1) = Set.Icc (1-chartRadius n 1) (1+chartRadius n 1) := by
      simp [rationalArc,arcCenter,arcRadius,chartRadius]
    rw [hArc0,hArc1]
    simpa only [Nat.cast_zero,zero_div,zero_add] using integral_wrapped_arc hr hR hf hp
  · have hq' : 1<q := lt_of_le_of_ne hq (Ne.symm hOne)
    have hkeys : (Icc 0 q).filter (fun c => c.Coprime q) = chartNumerators q := by
      ext c
      simp only [chartNumerators,mem_filter,mem_Icc,zero_le,true_and,mem_range]
      constructor
      · intro h
        have hc : c ≠ q := by
          intro hh
          subst c
          simp at h
          omega
        exact ⟨lt_of_le_of_ne h.1 hc,h.2⟩
      · exact fun h => ⟨h.1.le,h.2⟩
    rw [hkeys]
    refine sum_congr rfl fun c hc => ?_
    obtain ⟨hc',hco⟩ := mem_filter.mp hc
    have hBounds := arcRadius_inside hn hq' hH (mem_range.mp hc').le hco
    exact integral_centered_arc hr hBounds.1 hBounds.2 f

/-- The entire original wide arc is the sum of centered charts over the
actual reduced fractions, including the joined modulus-one chart. -/
theorem integral_original_arc_charts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (hH : height n ≤ n)
    (hsep : 2*shortUpper n*height n<n)
    {f : ℝ → E} (hf : Continuous f) (hp : Function.Periodic f 1) :
    (∫ t in arcDomain n, f t) =
      ∑ q ∈ Ioc 0 (shortUpper n), ∑ c ∈ chartNumerators q,
        ∫ β in Set.Icc (-(chartRadius n q)) (chartRadius n q), f ((c : ℝ)/q+β) := by
  have hw : ∫ t in arcDomain n, f t = ∫ t in Set.Ioc (0 : ℝ) 1, (wide n).indicator f t := by
    rw [setIntegral_indicator (measurableSet_wide n),arcDomain,Set.inter_comm]
  have hi (i : ArcIndex) (_ : i ∈ arcIndices n) :
      IntegrableOn ((rationalArc n i).indicator f) (Set.Ioc (0 : ℝ) 1) :=
    ((hf.intervalIntegrable 0 1).1).indicator measurableSet_Icc
  rw [hw]
  simp_rw [wide_indicator_old_charts hsep f]
  rw [integral_finsetSum _ hi]
  have hRewrite (i : ArcIndex) :
      (∫ t in Set.Ioc (0 : ℝ) 1, (rationalArc n i).indicator f t) =
        ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n i, f t := by
    rw [setIntegral_indicator (show MeasurableSet (rationalArc n i) from measurableSet_Icc),Set.inter_comm]
  simp_rw [hRewrite]
  have hq (i : ArcIndex) (hi : i ∈ arcIndices n) : i.1 ∈ Ioc 0 (shortUpper n) :=
    mem_Ioc.mpr ⟨(mem_arcIndices.mp hi).1,(mem_arcIndices.mp hi).2.1⟩
  rw [← sum_fiberwise_of_maps_to hq (fun i => ∫ t in Set.Ioc (0 : ℝ) 1 ∩ rationalArc n i, f t)]
  refine sum_congr rfl fun q hq' => ?_
  rw [arc_old_fibre n q hq',sum_map]
  exact old_to_new_charts n q hn hH (mem_Ioc.mp hq').1 hf hp

end
end B22BalancedArcCharts

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22BalancedBoxGcdSplit

noncomputable section

open B22BalancedActualBoxEnergy B22BalancedBoxMainIdentity B22BalancedBoxContinuousPole
open B22BalancedMarked B22BalancedArcCharts B22BalancedRoughMoment
open B13BilateralVaughanReductionProof

def gcdShortBox (s : Finset ℕ) (q g : ℕ) : Finset ℕ :=
  s.filter (fun a => a.gcd q = g)

theorem gcdShortBox_measure {q g M : ℕ} (s : Finset ℕ)
    (hS : ∀ a ∈ s, 0<a ∧ a≤M) :
    (gcdShortBox s q g).card ≤ M/g := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card
  intro a ha
  obtain ⟨ha,hEq⟩ := mem_filter.mp ha
  refine mem_filter.mpr ⟨mem_Ioc.mpr (hS a ha),?_⟩
  rw [← hEq]
  exact Nat.gcd_dvd_left _ _

theorem gcdShortBox_coprime {s : Finset ℕ} {q g a : ℕ}
    (hq : 0 < q) (ha : a ∈ gcdShortBox s q g) :
    g ∣ a ∧ (a/g).Coprime (q/g) := by
  have hEq := (mem_filter.mp ha).2
  rw [← hEq]
  exact ⟨Nat.gcd_dvd_left _ _,Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right _ hq)⟩

theorem physicalBox_error_gcdSum {q : ℕ} (hq : q ≠ 0) (c : ℕ) (s : Finset ℕ)
    (w : ℕ → ℂ) (δ P n β : ℝ) :
    physicalBoxDiscrete q c s w δ P n β-physicalBoxPrincipal q s w δ P n β =
      ∑ g ∈ q.divisors,
        (physicalBoxDiscrete q c (gcdShortBox s q g) w δ P n β -
          physicalBoxMain (q/g) (gcdShortBox s q g) w δ P n β) := by
  have hv (a : ℕ) (_ : a ∈ s) : a.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,hq⟩
  rw [sum_sub_distrib]
  congr 1
  · unfold physicalBoxDiscrete
    simp only [sum_product]
    exact (sum_fiberwise_of_maps_to hv _).symm
  · unfold physicalBoxPrincipal
    rw [← sum_fiberwise_of_maps_to hv (fun a =>
      (DyadicMixedB4MoebiusGauss.moebiusComplex (q/a.gcd q)/((q/a.gcd q).totient : ℂ))*
        w a * ∫ y, continuousPhysicalAtom δ P n (a : ℝ) β y)]
    refine sum_congr rfl fun g _ => ?_
    unfold physicalBoxMain gcdShortBox
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [(mem_filter.mp ha).2,mul_assoc]

private theorem norm_sum_sq_le_card {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ)*∑ i ∈ s, ‖f i‖^2 := by
  have h := abs_sum_sq_le_weighted s (fun i => ‖f i‖) (fun _ => 1) (fun _ _ => zero_lt_one)
  simp only [abs_of_nonneg (norm_nonneg _), one_mul,inv_one,sum_const,nsmul_eq_mul,mul_one] at h
  rw [mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans h

private theorem boxDiscrete_continuous (q c : ℕ) (s : Finset ℕ)
    (w : ℕ → ℂ) (δ P n : ℝ) :
    Continuous (physicalBoxDiscrete q c s w δ P n) := by
  unfold physicalBoxDiscrete
  refine continuous_finsetSum _ fun _ _ => continuous_const.mul ?_
  unfold DyadicMixedB4Geometric.phase
  fun_prop

/-- The original box's angular energy can be summed after discharging each
true greatest-common-divisor layer individually. -/
theorem physicalBox_gcdEnergy {n q : ℕ} (hn : 0<n) (hq : q ≠0)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y| ≤ K)
    (hKD : ∀ y, |markBump y + y*deriv markBump y| ≤ K)
    (s : Finset ℕ) (w : ℕ → ℂ) (b : ℝ) (E : ℕ → ℝ)
    (hE : ∀ g ∈ q.divisors,
      (∑ c ∈ chartNumerators q, ∫ β in Set.Icc (-b) b,
        ‖physicalBoxDiscrete q c (gcdShortBox s q g) w δ P n β-
          physicalBoxMain (q/g) (gcdShortBox s q g) w δ P n β‖^2) ≤ E g) :
    (∑ c ∈ chartNumerators q, ∫ β in Set.Icc (-b) b,
      ‖physicalBoxDiscrete q c s w δ P n β-physicalBoxPrincipal q s w δ P n β‖^2) ≤
      (q.divisors.card : ℝ)*∑ g ∈ q.divisors, E g := by
  let D := q.divisors
  let J := Set.Icc (-b) b
  let F (g c : ℕ) (β : ℝ) := physicalBoxDiscrete q c (gcdShortBox s q g) w δ P n β -
    physicalBoxMain (q/g) (gcdShortBox s q g) w δ P n β
  have hF (g c : ℕ) : Continuous (F g c) :=
    (boxDiscrete_continuous q c _ w δ P n).sub (physicalBoxMain_continuous hn hδ hδ' P K hK hKD _ _ w)
  have hI (g c : ℕ) : IntegrableOn (fun β => ‖F g c β‖^2) J :=
    ((hF g c).norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hPoint (c : ℕ) :
      (∫ β in J, ‖physicalBoxDiscrete q c s w δ P n β-physicalBoxPrincipal q s w δ P n β‖^2) ≤
        (D.card : ℝ)*∑ g ∈ D, ∫ β in J, ‖F g c β‖^2 := by
    simp_rw [physicalBox_error_gcdSum hq]
    rw [← integral_finsetSum D (fun g _ => hI g c),← integral_const_mul]
    have hSum : Continuous (fun β => ‖∑ g ∈ D, F g c β‖^2) :=
      (continuous_finsetSum _ (fun g _ => hF g c)).norm.pow _
    refine setIntegral_mono_on (hSum.continuousOn.integrableOn_compact isCompact_Icc)
      ((integrable_finsetSum D (fun g _ => hI g c)).const_mul _) measurableSet_Icc (fun β _ => ?_)
    exact norm_sum_sq_le_card D (fun g => F g c β)
  calc
    _ ≤ ∑ c ∈ chartNumerators q, (D.card : ℝ)*∑ g ∈ D, ∫ β in J, ‖F g c β‖^2 :=
      sum_le_sum fun c _ => hPoint c
    _ = (D.card : ℝ)*∑ g ∈ D, ∑ c ∈ chartNumerators q, ∫ β in J, ‖F g c β‖^2 := by
      rw [← mul_sum,sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum (fun g hg => hE g hg)) (Nat.cast_nonneg _)

end
end B22BalancedBoxGcdSplit

end

section

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace B22BalancedUniformBoxMass

noncomputable section

open B22BalancedBoxAtomMass B22BalancedBoxGcdSplit
open B22BalancedBoxContinuousPole B22BalancedLongBoxSpectrum B22BalancedGaussLogRow
open B22BalancedLogEnergy
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

theorem fixed_box_mass_bound :
    ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ) [NeZero r] (A : ℕ) (P : ℝ),
      1≤A → 1≤P → (A:ℝ)*P≤n →
      ∀ (s : Finset ℕ), (∀ a ∈ s, 0<a ∧ a≤2*A ∧ a≤n) →
      ∀ (w : ℕ → ℂ), (∀ a ∈ s, ‖w a‖ ≤ ‖shortWeight n a‖) →
      ∀ (aUnit : ℕ → (ZMod r)ˣ) (u : (ZMod r)ˣ),
        spectrumMass (s ×ˢ longBox longLogBump P (Real.log 4))
          (gaussAtoms aUnit (longBoxUnit r) w (logPrimeWeight longLogBump P) u)
          (gaussPole (r := r) s w (fun a => Real.log (a:ℝ)-Real.log (A:ℝ))
            (longBoxPole longLogBump_support longLogBump_smooth P)) ≤ (n:ℝ)^2 := by
  obtain ⟨C,hC,hDiv⟩ := card_divisors_le_rpow (show (0:ℝ)<1/1000 by norm_num)
  let D := (8*C)*(10+2*Real.log 4)
  have hD : 0≤D := by dsimp only [D]; positivity [Real.log_nonneg (by norm_num : (1:ℝ)≤4)]
  have hTend : Tendsto (fun n : ℕ => (n:ℝ)^(1/10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hCut := hTend.eventually (eventually_ge_atTop D)
  filter_upwards [eventually_ge_atTop (1:ℕ),hCut] with n hn hCut
  intro r hnr A P hA hP hAP s hs w hw aUnit u
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hA' : (1:ℝ)≤A := by exact_mod_cast hA
  have hP' := zero_lt_one.trans_le hP
  have hPn : P≤n := (le_mul_of_one_le_left hP'.le hA').trans hAP
  have hCard: (s.card:ℝ)≤2*(A:ℝ) := by
    have h := card_le_card (show s⊆Ioc 0 (2*A) from fun a ha => mem_Ioc.mpr ⟨(hs a ha).1,(hs a ha).2.1⟩)
    rw [Nat.card_Ioc,Nat.sub_zero] at h
    exact_mod_cast h
  have hsum : (∑ a ∈ s, ‖w a‖) ≤ 2*(A:ℝ)*(C*(n:ℝ)^(1/1000 : ℝ)) := by
    calc
      _ ≤ ∑ _a ∈ s, C*(n:ℝ)^(1/1000 : ℝ) := sum_le_sum fun a ha =>
        ((hw a ha).trans (norm_shortWeight_le_divisors n a)).trans
          ((hDiv a (hs a ha).1.ne').trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hs a ha).2.2) (by norm_num)) hC.le))
      _ = (s.card:ℝ)*(C*(n:ℝ)^(1/1000 : ℝ)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (by positivity)
  have hLg : Real.log (4*P)+Real.log 4 ≤ (10+2*Real.log 4)*(n:ℝ)^(1/10 : ℝ) := by
    have hlog := Real.log_le_log hP' hPn
    have hlogn := Real.log_le_rpow_div hn₀.le (by norm_num : (0:ℝ)<1/10)
    have hpow := Real.one_le_rpow hn' (by norm_num : (0:ℝ)≤1/10)
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    rw [Real.log_mul (by norm_num) hP'.ne']
    nlinarith only [hlog,hlogn,mul_nonneg h4 (sub_nonneg.mpr hpow)]
  calc
    _ ≤ (∑ a ∈ s, ‖w a‖)*((∑ p ∈ longBox longLogBump P (Real.log 4), ‖logPrimeWeight longLogBump P p‖)+
      ∫ y, ‖longBoxPole longLogBump_support longLogBump_smooth P y‖) :=
      gaussBox_mass_le _ _ _ _ _ _ _ _ _
    _ ≤ (2*(A:ℝ)*(C*(n:ℝ)^(1/1000 : ℝ)))*(4*P*Real.log (4*P)+4*P*Real.log 4) :=
      mul_le_mul hsum (add_le_add (longLogBumpPrime_mass hP) (longLogBumpPole_mass hP'.le))
        (add_nonneg (sum_nonneg fun _ _ => norm_nonneg _)
          (integral_nonneg fun _ => norm_nonneg _)) (by positivity)
    _ = (8*C)*((A:ℝ)*P)*(n:ℝ)^(1/1000 : ℝ)*(Real.log (4*P)+Real.log 4) := by ring
    _ ≤ (8*C)*(n:ℝ)*(n:ℝ)^(1/1000 : ℝ)*((10+2*Real.log 4)*(n:ℝ)^(1/10 : ℝ)) := by
      have hh : 0≤Real.log (4*P)+Real.log 4 := add_nonneg
        (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
      gcongr
    _ = D*(n:ℝ)^(1101/1000 : ℝ) := by
      rw [show (8*C)*(n:ℝ)*(n:ℝ)^(1/1000 : ℝ)*((10+2*Real.log 4)*(n:ℝ)^(1/10 : ℝ)) =
        D*((n:ℝ)*(n:ℝ)^(1/1000 : ℝ)*(n:ℝ)^(1/10 : ℝ)) by dsimp only [D]; ring]
      congr 1
      nth_rw 1 [← Real.rpow_one (n:ℝ)]
      rw [← Real.rpow_add hn₀,← Real.rpow_add hn₀]
      congr 1
      ring
    _ ≤ (n:ℝ)^(1/10 : ℝ)*(n:ℝ)^(1101/1000 : ℝ) := mul_le_mul_of_nonneg_right hCut (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add hn₀,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)

end
end B22BalancedUniformBoxMass

end

section

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace B22BalancedFixedBoxLayer

noncomputable section

open B22BalancedActualBoxBudgets B22BalancedActualBoxEnergy B22BalancedBoxGcdSplit
open B22BalancedBoxAtomMass B22BalancedBoxContinuousPole B22BalancedUniformBoxMass
open B22BalancedWideTailBudget B22BalancedGaussLogRow B22BalancedLogEnergy B22BalancedLongBoxSpectrum
open B22BalancedArcCharts B22BalancedMarked
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

private theorem natDiv_le_realDiv (m g : ℕ) (hg : 0<g) :
    ((m/g : ℕ):ℝ) ≤ (m:ℝ)/(g:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hg)).mpr
  exact_mod_cast Nat.div_mul_le_self m g

theorem fixed_box_layer_bound :
    ∃ C > (0:ℝ), ∃ E > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ q g A : ℕ, ∀ P B : ℝ,
      0<q → q≤n → height n≤n → g∈q.divisors → 0<A → 1≤P → 1≤Real.log P →
      (q:ℝ)<P → 1≤(A:ℝ)*P → (A:ℝ)*P≤n → 0≤B →
      ∀ (s : Finset ℕ) (w : ℕ → ℂ),
        (∀ a ∈ s, A≤a ∧ a≤2*A ∧ a≤n) →
        (∀ a ∈ s, ‖w a‖ ≤ ‖shortWeight n a‖) → (∀ a ∈ s, ‖w a‖ ≤ B) →
    let δ := (n:ℝ)^(-1/1000 : ℝ)
    let b := chartRadius n q
    let S := gcdShortBox s q g
    (∑ c ∈ chartNumerators q, ∫ β in Set.Icc (-b) b,
      ‖physicalBoxDiscrete q c S w δ P n β-physicalBoxMain (q/g) S w δ P n β‖^2) ≤
      C*(n:ℝ)^(1/40 : ℝ)*B^2*(logScale n)^2*((q:ℝ)+height n)*(1+(A:ℝ)/q)+
        E*(q:ℝ)*(n:ℝ)^(-2 : ℝ) := by
  obtain ⟨D₀,hD₀,hBudget⟩ := fixed_wide_derivative_budget
  obtain ⟨V₀,hV₀,hPrime⟩ := fixed_wide_long_row_bound
  let C := 32*(Real.exp (-5))⁻¹*V₀
  let E := 64*D₀^2/199^2
  refine ⟨C,by dsimp only [C]; positivity,E,by dsimp only [E]; positivity,?_⟩
  filter_upwards [fixed_box_mass_bound,eventually_ge_atTop (1:ℕ)] with n hMass hn
  intro q g A P B hq hqn hH hg hA hP hPlog hqP hZ₁ hZ hB s w hs hws hwb
  intro δ b S
  let x : ℝ := n
  let Z := (A:ℝ)*P
  let R := Z*b
  let T := x^(1/40 : ℝ)*(1+R)
  let D := D₀*x^(1/5 : ℝ)*(1+R)^200
  let V := V₀*P*(logScale n)^2
  let r := q/g
  have hg₀ := Nat.pos_of_mem_divisors hg
  have hgd := Nat.dvd_of_mem_divisors hg
  have hq_eq : q = g*r := (Nat.mul_div_cancel' hgd).symm
  have hrd : r ∣ q := ⟨g,by rw [hq_eq,mul_comm]⟩
  have hrq := Nat.le_of_dvd hq hrd
  have hr₀ : 0<r := Nat.div_pos (Nat.le_of_dvd hq hgd) hg₀
  letI : NeZero r := ⟨hr₀.ne'⟩
  have hx : 1≤x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  have hA' : (0:ℝ)<A := by exact_mod_cast hA
  have hP' := zero_lt_one.trans_le hP
  have hZ₀ : 0<Z := mul_pos hA' hP'
  have hb : 0≤b := by dsimp only [b,chartRadius]; positivity
  have hR : 0≤R := mul_nonneg hZ₀.le hb
  have hT : 0<T := by dsimp only [T]; positivity
  have hRq : R≤(height n:ℝ)/(q:ℝ) := by
    have h := mul_le_mul_of_nonneg_right hZ hb
    refine h.trans_eq ?_
    dsimp only [b,chartRadius]
    field_simp
  have hRn : R≤x := hRq.trans ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq : (1:ℝ)≤q)).trans
    (by dsimp only [x]; exact_mod_cast hH))
  have hTq : T*(q:ℝ) ≤ x^(1/40 : ℝ)*((q:ℝ)+height n) := by
    dsimp only [T]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := (le_div_iff₀ hq').mp hRq
    linarith only [h]
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hP_r : (r:ℝ)<P := (show (r:ℝ)≤q by exact_mod_cast hrq).trans_lt hqP
  have hs' (a : ℕ) (ha : a∈S) := hs a (mem_filter.mp ha).1
  let aUnit (a : ℕ) := longBoxUnit r (a/g)
  have hrep (a : ℕ) (ha : a∈S) : (aUnit a : ZMod r) = ((a/g:ℕ):ZMod r) := by
    dsimp only [aUnit]
    rw [longBoxUnit,dite_eq_left (gcdShortBox_coprime hq ha).2,ZMod.coe_unitOfCoprime]
  let u := longBoxUnit r
  have hu (c : ℕ) (hc : c ∈ chartNumerators q) : (u c : ZMod r) = (c : ZMod r) := by
    dsimp only [u]
    rw [longBoxUnit,dite_eq_left ((mem_filter.mp hc).2.of_dvd_right hrd),ZMod.coe_unitOfCoprime]
  have hShort (a : ℕ) (ha : a∈S) : 1≤(a:ℝ)/A ∧ (a:ℝ)/A≤2 :=
    ⟨(le_div_iff₀ hA').mpr (by simpa only [one_mul] using (show (A:ℝ)≤a by exact_mod_cast (hs' a ha).1)),
      (div_le_iff₀ hA').mpr (by exact_mod_cast (hs' a ha).2.1)⟩
  have hLong (p : ℕ) (hp : p ∈ longBox longLogBump P (Real.log 4)) :=
    (longLogBumpPrime_range hP' hp).2
  have hLow := hPrime n hn r P T (hrq.trans hqn) hP hPlog hP_r (wide_mellin_height_le hx hRn)
  have hMb (c : ℕ) (_ : c∈chartNumerators q) := hMass r A P hA hP hZ S
    (fun a ha => ⟨hA.trans_le (hs' a ha).1,(hs' a ha).2⟩)
    w (fun a ha => hws a (mem_filter.mp ha).1) aUnit (u c)
  have h := physicalBox_layer_energy hg₀ hq_eq S aUnit w u hu (fun a ha => (hs' a ha).2.1)
    (fun a ha => (gcdShortBox_coprime hq ha).1) hrep hδ hA' hP' hx₀ hShort hLong hP_r
    hT hb (show 0≤D by dsimp only [D]; positivity) (show 0≤V by dsimp only [V]; positivity)
    (sq_nonneg x) (show 1<(200:ℕ) by decide) (hBudget x R (Z/x) hx hR (by positivity)) hLow hMb
  have hSq : (∑ a ∈ S, ‖w a‖^2) ≤ (2*(A:ℝ))*B^2 := by
    have hg' : (1:ℝ)≤g := by exact_mod_cast hg₀
    have hCard₀ := gcdShortBox_measure (q := q) (g := g) s (fun a ha => ⟨hA.trans_le (hs a ha).1,(hs a ha).2.1⟩)
    have hCard : (S.card:ℝ)≤2*(A:ℝ) := (show (S.card:ℝ)≤((2*A)/g:ℕ) by exact_mod_cast hCard₀).trans
      (((natDiv_le_realDiv (2*A) g hg₀).trans (div_le_self (by positivity) hg')).trans_eq (by push_cast; ring))
    calc
      _ ≤ ∑ _a ∈ S, B^2 := sum_le_sum fun a ha =>
        pow_le_pow_left₀ (norm_nonneg _) (hwb a (mem_filter.mp ha).1) _
      _ = (S.card:ℝ)*B^2 := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCard (sq_nonneg _)
  have hlen : (((2*A)/q+1:ℕ):ℝ)≤2*(1+(A:ℝ)/q) := by
    have hh : (((2*A)/q:ℕ):ℝ)≤2*((A:ℝ)/q) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using natDiv_le_realDiv (2*A) q hq
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hh]
  have hTail : 4*R*(2*(D*x^2)*(T^(1-(200:ℝ))/((200:ℝ)-1)))^2 ≤ E*x^(-2 : ℝ) := by
    norm_num only [show (1-(200:ℝ))=-199 by norm_num,show (200:ℝ)-1=199 by norm_num]
    exact wide_mellin_tail_power hx hR hRn hD₀.le
  refine h.trans ?_
  change Z⁻¹*((2*(Real.exp (-5))⁻¹)*(4*T)*((q:ℝ)*V*
    (↑((2*A)/q+1)*(∑ a ∈ S, ‖w a‖^2)))+(q:ℝ)*(4*R*(2*(D*x^2)*
      (T^(1-(200:ℝ))/((200:ℝ)-1)))^2)) ≤ _
  rw [mul_add]
  apply add_le_add
  · calc
      _ ≤ Z⁻¹*((2*(Real.exp (-5))⁻¹)*(4*T)*((q:ℝ)*V*
          ((2*(1+(A:ℝ)/q))*(2*(A:ℝ)*B^2)))) := by gcongr
      _ = C*(T*(q:ℝ))*B^2*(logScale n)^2*(1+(A:ℝ)/q) := by
        dsimp only [Z,V,C]
        field_simp
        ring
      _ ≤ C*(x^(1/40 : ℝ)*((q:ℝ)+height n))*B^2*(logScale n)^2*(1+(A:ℝ)/q) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTq (by dsimp only [C]; positivity))
            (sq_nonneg _)) (sq_nonneg _)) (by positivity)
      _ = _ := by dsimp only [x]; ring
  · calc
      _ ≤ Z⁻¹*((q:ℝ)*(E*x^(-2 : ℝ))) := by gcongr
      _ ≤ 1*((q:ℝ)*(E*x^(-2 : ℝ))) := mul_le_mul_of_nonneg_right
        ((inv_le_one₀ hZ₀).mpr hZ₁) (by positivity)
      _ = _ := by ring

end
end B22BalancedFixedBoxLayer

end

section

open Finset MeasureTheory
open scoped Classical Interval

namespace B22BalancedChartPairing

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedArcCharts B22BalancedArcEnergy B22BalancedWidePairing B22BalancedPhysicalEnergy

def chartInterval (n q : ℕ) : Set ℝ := Set.Icc (-(chartRadius n q)) (chartRadius n q)

def chartTarget (n q c : ℕ) (β : ℝ) : ℂ := phase (-(n:ℤ)) ((c:ℝ)/q+β)

def chartEnergy (n : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : ℝ :=
  ∑ q ∈ Ioc 0 (shortUpper n), ∑ c ∈ chartNumerators q,
    ∫ β in chartInterval n q, ‖F q c β‖^2

def chartPair (n : ℕ) (F G : ℕ → ℕ → ℝ → ℂ) : ℂ :=
  ∑ q ∈ Ioc 0 (shortUpper n), ∑ c ∈ chartNumerators q,
    ∫ β in chartInterval n q, chartTarget n q c β * F q c β * G q c β

theorem chartEnergy_nonneg (n : ℕ) (F : ℕ → ℕ → ℝ → ℂ) : 0≤chartEnergy n F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

private theorem int_square (n q : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    IntegrableOn (fun β => ‖f β‖^2) (chartInterval n q) :=
  (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc

theorem chartEnergy_from_unit_interval {n : ℕ} (hn : 0<n) (hH : height n≤n)
    (hsep : 2*shortUpper n*height n<n) {f : ℝ → ℂ} (hf : Continuous f)
    (hper : Function.Periodic f 1) :
    chartEnergy n (fun q c β => f ((c:ℝ)/q+β)) ≤ ∫ β in (0:ℝ)..1, ‖f β‖^2 := by
  unfold chartEnergy chartInterval
  have hcont : Continuous (fun β => ‖f β‖^2) := hf.norm.pow 2
  have hphase : Function.Periodic (fun β => ‖f β‖^2) 1 :=
    fun β => congrArg (fun z : ℂ => ‖z‖^2) (hper β)
  have he := integral_original_arc_charts hn hH hsep hcont hphase
  rw [← he, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_mono_set (hcont.intervalIntegrable 0 1).1
    (.of_forall fun _ => sq_nonneg _) (.of_forall Set.inter_subset_left)

theorem chartEnergy_sub_le (n : ℕ) {F G : ℕ → ℕ → ℝ → ℂ}
    (hF : ∀ q c, Continuous (F q c)) (hG : ∀ q c, Continuous (G q c)) :
    chartEnergy n (fun q c β => F q c β-G q c β) ≤ 2*(chartEnergy n F+chartEnergy n G) := by
  unfold chartEnergy
  simp_rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun q hq => sum_le_sum fun c hc => ?_
  rw [← integral_add (int_square n q (hF q c)) (int_square n q (hG q c)),← integral_const_mul]
  apply setIntegral_mono_on (int_square n q ((hF q c).sub (hG q c)))
    (((int_square n q (hF q c)).add (int_square n q (hG q c))).const_mul _) measurableSet_Icc
  intro β _
  calc
    _ ≤ (‖F q c β‖+‖G q c β‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) _
    _ ≤ _ := by
      change _ ≤ 2*(‖F q c β‖^2+‖G q c β‖^2)
      nlinarith only [sq_nonneg (‖F q c β‖-‖G q c β‖)]

private theorem chartIntegral_pair_norm (n q c : ℕ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ β in chartInterval n q, chartTarget n q c β*f β*g β‖ ≤
      Real.sqrt (∫ β in chartInterval n q, ‖f β‖^2)*Real.sqrt (∫ β in chartInterval n q, ‖g β‖^2) := by
  let μ := volume.restrict (chartInterval n q)
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top⟩
  have h1 : IntegrableOn (fun β => ‖f β‖^2) (chartInterval n q) := int_square n q hf
  have h2 : IntegrableOn (fun β => ‖g β‖^2) (chartInterval n q) := int_square n q hg
  have hf' : MemLp f 2 μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr h1
  have hg' : MemLp g 2 μ := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr h2
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf')
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg')
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul,chartTarget,phase_unit,one_mul]
  simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

theorem chartPair_norm_le (n : ℕ) {F G : ℕ → ℕ → ℝ → ℂ}
    (hF : ∀ q c, Continuous (F q c)) (hG : ∀ q c, Continuous (G q c)) :
    ‖chartPair n F G‖ ≤ Real.sqrt (chartEnergy n F)*Real.sqrt (chartEnergy n G) := by
  let J := (Ioc 0 (shortUpper n)).sigma chartNumerators
  let eF (i : Σ _ : ℕ, ℕ) := ∫ β in chartInterval n i.1, ‖F i.1 i.2 β‖^2
  let eG (i : Σ _ : ℕ, ℕ) := ∫ β in chartInterval n i.1, ‖G i.1 i.2 β‖^2
  unfold chartPair chartEnergy
  simp_rw [sum_sigma']
  refine (norm_sum_le J _).trans ((sum_le_sum fun i _ =>
    chartIntegral_pair_norm n i.1 i.2 (hF i.1 i.2) (hG i.1 i.2)).trans ?_)
  exact Real.sum_sqrt_mul_sqrt_le J (f := eF) (g := eG)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun _ => integral_nonneg fun _ => sq_nonneg _)

private theorem chartTarget_continuous (n q c : ℕ) : Continuous (chartTarget n q c) :=
  (phase_continuous _).comp (continuous_const.add continuous_id)

theorem chartPair_sub (n : ℕ) {D₁ D₂ M₁ M₂ : ℕ → ℕ → ℝ → ℂ}
    (hD₁ : ∀ q c, Continuous (D₁ q c)) (hD₂ : ∀ q c, Continuous (D₂ q c))
    (hM₁ : ∀ q c, Continuous (M₁ q c)) (hM₂ : ∀ q c, Continuous (M₂ q c)) :
    chartPair n D₁ D₂-chartPair n M₁ M₂ =
      chartPair n (fun q c β => D₁ q c β-M₁ q c β) D₂+
        chartPair n M₁ (fun q c β => D₂ q c β-M₂ q c β) := by
  unfold chartPair
  simp_rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun q hq => sum_congr rfl fun c hc => ?_
  let I := chartInterval n q
  let T := chartTarget n q c
  have hI {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
      IntegrableOn (fun β => T β*f β*g β) I :=
    (((chartTarget_continuous n q c).mul hf).mul hg).continuousOn.integrableOn_compact isCompact_Icc
  have h₁ := hI (hD₁ q c) (hD₂ q c)
  have h₂ := hI (hM₁ q c) (hM₂ q c)
  have h₃ : IntegrableOn (fun β => T β*(D₁ q c β-M₁ q c β)*D₂ q c β) I :=
    hI ((hD₁ q c).sub (hM₁ q c)) (hD₂ q c)
  have h₄ : IntegrableOn (fun β => T β*M₁ q c β*(D₂ q c β-M₂ q c β)) I :=
    hI (hM₁ q c) ((hD₂ q c).sub (hM₂ q c))
  rw [← integral_sub h₁ h₂,← integral_add h₃ h₄]
  exact integral_congr_ae (.of_forall fun β => by ring)

end
end B22BalancedChartPairing

end

/-! ## The wide arcs and the summation over the original scales -/

section

open Finset Filter
open scoped Classical Topology

namespace B22BalancedWideSumScales

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedWideTailBudget

theorem shortUpper_le_power (n : ℕ) : (shortUpper n:ℝ)≤(n:ℝ)^(1/3 : ℝ) :=
  Nat.floor_le (by positivity)

theorem shortUpper_le_target {n : ℕ} (hn : 1≤ n) : shortUpper n≤ n := by
  exact_mod_cast (shortUpper_le_power n).trans
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num))

theorem shortUpper_pos {n : ℕ} (hn : 1≤ n) : 0<shortUpper n :=
  Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num))

theorem height_ge_shortUpper (n : ℕ) : shortUpper n≤ height n := by
  have h : 1≤ Nat.log 2 (n+2) := Nat.log_pos (by decide) (by omega)
  unfold height
  nlinarith only [one_le_pow₀ (n := 2) h]

theorem height_eventually_le_target :
    ∀ᶠ n : ℕ in atTop, height n≤ n :=
  (wide_arcs_eventually_disjoint.and (eventually_ge_atTop (1:ℕ))).mono fun n ⟨h,hn⟩ =>
    (show height n≤2*shortUpper n*height n from
      Nat.le_mul_of_pos_left _ (by have _ := shortUpper_pos hn; positivity)).trans h.le

theorem fixed_arc_height_bound :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1≤ n →
      (height n : ℝ)≤ C*(n:ℝ)^(1/3 : ℝ)*(logScale n)^2 := by
  let K := 3/Real.log 2
  have h2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0<K := by dsimp only [K]; positivity
  refine ⟨256*K^2,by positivity,fun n hn => ?_⟩
  have hn' : (1:ℝ)≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn'
  have hLogPow : (2:ℝ)^Nat.log 2 (n+2)≤(n:ℝ)+2 := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n+2≠0)
  have h := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 (n+2)) hLogPow
  rw [Real.log_pow] at h
  have h3 := Real.log_le_log (by positivity : 0<(n:ℝ)+2) (by linarith : (n:ℝ)+2≤3*n)
  rw [Real.log_mul (by norm_num) hn₀.ne'] at h3
  have hLog3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have hl : (Nat.log 2 (n+2):ℝ)≤ K*logScale n := by
    dsimp only [K,logScale]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h2).mpr
    linarith only [h,h3,hLog3,Real.log_nonneg hn']
  unfold height
  push_cast
  calc
    _ ≤ 256*((n:ℝ)^(1/3 : ℝ))*(K*logScale n)^2 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (shortUpper_le_power n) (by norm_num))
        (pow_le_pow_left₀ (by positivity) hl _) (sq_nonneg _) (by positivity)
    _ = _ := by ring

theorem logScale_one_thousandth {n : ℕ} (hn : 1≤ n) :
    logScale n ≤ 1001*(n:ℝ)^(1/1000 : ℝ) := by
  have hn' : (1:ℝ)≤ n := by exact_mod_cast hn
  have h := Real.log_le_rpow_div (show (0:ℝ)≤ n by positivity) (by norm_num : (0:ℝ)<1/1000)
  have h₁ := Real.one_le_rpow hn' (by norm_num : (0:ℝ)≤1/1000)
  change 1+Real.log (n:ℝ)≤_
  linarith only [h,h₁]

theorem basic_arc_denominator_total {n A : ℕ} (hn : 1≤ n) (hA : A≤ shortUpper n) :
    (∑ q ∈ Ioc 0 (shortUpper n), ((q:ℝ)+height n)*(1+(A:ℝ)/q)) ≤
      4*(height n:ℝ)*(n:ℝ)^(1/3 : ℝ)*logScale n := by
  let Q := shortUpper n
  have hQ := shortUpper_pos hn
  have hH : (Q:ℝ)≤ height n := by exact_mod_cast height_ge_shortUpper n
  have hL : (∑ q ∈ Ioc 0 Q, 1/(q:ℝ)) ≤ logScale n := by
    have h := harmonic_le_one_add_log Q
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at h
    have hSets : Icc 1 Q = Ioc 0 Q := by ext q; simp only [mem_Icc,mem_Ioc]; omega
    rw [hSets] at h
    simp_rw [one_div]
    exact h.trans (by
      change 1+Real.log (Q:ℝ) ≤ 1+Real.log (n:ℝ)
      apply add_le_add_right
      exact Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast shortUpper_le_target hn))
  have hQn := shortUpper_le_power n
  have hAm : (A:ℝ)≤(n:ℝ)^(1/3 : ℝ) := (by exact_mod_cast hA : (A:ℝ)≤ Q).trans hQn
  calc
    _ ≤ 2*(height n:ℝ)*((Q:ℝ)+(A:ℝ)*∑ q ∈ Ioc 0 Q, 1/(q:ℝ)) :=
      wide_low_denominator_sum Q hH (Nat.cast_nonneg A)
    _ ≤ 2*(height n:ℝ)*((n:ℝ)^(1/3 : ℝ)+(n:ℝ)^(1/3 : ℝ)*logScale n) := by
      gcongr
    _ ≤ 2*(height n:ℝ)*((n:ℝ)^(1/3 : ℝ)*logScale n + (n:ℝ)^(1/3 : ℝ)*logScale n) :=
      mul_le_mul_of_nonneg_left (add_le_add_left (le_mul_of_one_le_right (by positivity) (one_le_logScale n)) _)
        (by positivity)
    _ = _ := by ring

theorem tail_arc_denominator_total (n : ℕ) :
    (∑ q ∈ Ioc 0 (shortUpper n), (q:ℝ))≤(n:ℝ)^(2/3 : ℝ) := by
  let Q := shortUpper n
  calc
    _ ≤ ∑ _q ∈ Ioc 0 Q, (Q:ℝ) := sum_le_sum fun q hq => by exact_mod_cast (mem_Ioc.mp hq).2
    _ = (Q:ℝ)^2 := by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,pow_two]
    _ ≤ ((n:ℝ)^(1/3 : ℝ))^2 := pow_le_pow_left₀ (by positivity) (shortUpper_le_power n) _
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ)≤ n)]; norm_num

end
end B22BalancedWideSumScales

end

section

open Finset Filter MeasureTheory
open scoped Classical Topology

namespace B22BalancedTotalBoxEnergy

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedActualBoxEnergy B22BalancedBoxMainIdentity B22BalancedBoxGcdSplit
open B22BalancedArcCharts B22BalancedChartPairing B22BalancedWideSumScales B22BalancedFixedBoxLayer
open B22BalancedWideBoxes

private theorem normalize_box_energy_exponents {x C E D J L : ℝ} (hx : 1 ≤ x)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hD : 0 ≤ D) (hJ : 0 ≤ J) (hL : 0 ≤ L)
    (hL' : L ≤ 1001*x^(1/1000 : ℝ)) :
    let B := D*x^(1/1000 : ℝ)
    B^2*(C*x^(1/40 : ℝ)*B^2*L^2*(4*J*x^(1/3 : ℝ)*L^2*x^(1/3 : ℝ)*L) +
      E*x^(-2 : ℝ)*x^(2/3 : ℝ)) ≤ (4*C*J*D^4*(1001:ℝ)^5+E*D^2)*x^(3/4 : ℝ) := by
  intro B
  have h := zero_lt_one.trans_le hx
  have h₁ : x^(1/40 : ℝ)*(x^(1/1000 : ℝ))^4*(x^(1/1000 : ℝ))^5*
      x^(1/3 : ℝ)*x^(1/3 : ℝ) ≤ x^(3/4 : ℝ) := by
    rw [← Real.rpow_mul_natCast h.le,← Real.rpow_mul_natCast h.le,
      ← Real.rpow_add h,← Real.rpow_add h,← Real.rpow_add h,← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have h₂ : (x^(1/1000 : ℝ))^2*x^(-2 : ℝ)*x^(2/3 : ℝ) ≤ x^(3/4 : ℝ) := by
    rw [← Real.rpow_mul_natCast h.le,← Real.rpow_add h,← Real.rpow_add h]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  calc
    _ = (4*C*J*D^4)*(x^(1/40 : ℝ)*(x^(1/1000 : ℝ))^4*L^5*x^(1/3 : ℝ)*x^(1/3 : ℝ))+
        (E*D^2)*((x^(1/1000 : ℝ))^2*x^(-2 : ℝ)*x^(2/3 : ℝ)) := by dsimp only [B]; ring
    _ ≤ (4*C*J*D^4)*(x^(1/40 : ℝ)*(x^(1/1000 : ℝ))^4*(1001*x^(1/1000 : ℝ))^5*
        x^(1/3 : ℝ)*x^(1/3 : ℝ))+(E*D^2)*((x^(1/1000 : ℝ))^2*x^(-2 : ℝ)*x^(2/3 : ℝ)) := by
      gcongr
    _ = (4*C*J*D^4*(1001:ℝ)^5)*(x^(1/40 : ℝ)*(x^(1/1000 : ℝ))^4*(x^(1/1000 : ℝ))^5*
        x^(1/3 : ℝ)*x^(1/3 : ℝ))+(E*D^2)*((x^(1/1000 : ℝ))^2*x^(-2 : ℝ)*x^(2/3 : ℝ)) := by ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
        (mul_le_mul_of_nonneg_left h₂ (by positivity))

set_option maxHeartbeats 3600000 in
/-- The signed error of one genuine box has power-saving energy after
summing every original denominator and numerator. The estimate holds for
arbitrary unit modulation of the original short weights. -/
theorem total_box_error_energy_bound :
    ∃ U > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (A : ℕ) (P : ℝ), 0 < A → A ≤ shortUpper n → 1 ≤ P → 1 ≤ Real.log P →
        (shortUpper n:ℝ)<P → 1≤(A:ℝ)*P → (A:ℝ)*P≤ n →
      ∀ (s : Finset ℕ) (w : ℕ → ℂ),
        (∀ a ∈ s, A≤ a ∧ a≤2*A ∧ a≤ n) →
        (∀ a ∈ s, ‖w a‖≤‖shortWeight n a‖) →
      let δ := (n:ℝ)^(-1/1000 : ℝ)
      chartEnergy n (fun q c β =>
        physicalBoxDiscrete q c s w δ P n β-physicalBoxPrincipal q s w δ P n β) ≤
        U*(n:ℝ)^(3/4 : ℝ) := by
  obtain ⟨C,hC,E,hE,hLayer⟩ := fixed_box_layer_bound
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow (show (0:ℝ)<1/1000 by norm_num)
  obtain ⟨J,hJ,hH⟩ := fixed_arc_height_bound
  obtain ⟨K,_,hK,hKD⟩ := markBump_principal_bound
  refine ⟨4*C*J*D^4*(1001:ℝ)^5+E*D^2,by positivity,?_⟩
  filter_upwards [hLayer,eventually_ge_atTop (2:ℕ),height_eventually_le_target] with n hLayer hn hHn
  intro A P hA hAQ hP hPlog hQP hZ₁ hZ s w hs hw
  intro δ
  let x : ℝ := n
  let Q := shortUpper n
  let L := logScale n
  let B := D*x^(1/1000 : ℝ)
  have hn₁ : 1≤ n := by omega
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn₁
  have hδ : 0<δ := by dsimp only [δ]; positivity
  have hδ' : δ<1 := Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (show 1<n by omega)) (by norm_num)
  have hB : 0≤ B := by dsimp only [B]; positivity
  have hL : 0≤ L := zero_le_one.trans (one_le_logScale n)
  have hdiv (a : ℕ) (ha : a≤ n) (h₁ : 0<a) : (a.divisors.card:ℝ)≤ B :=
    (hτ a (Nat.ne_of_gt h₁)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (a:ℝ)≤x by dsimp only [x]; exact_mod_cast ha) (by norm_num)) hD.le)
  have hwB (a : ℕ) (ha : a∈s) : ‖w a‖≤ B := ((hw a ha).trans (norm_shortWeight_le_divisors n a)).trans
    (hdiv a (hs a ha).2.2 (hA.trans_le (hs a ha).1))
  let v (q : ℕ) := (q:ℝ)+height n
  let e (q : ℕ) := C*x^(1/40 : ℝ)*B^2*L^2*v q*(1+(A:ℝ)/q)+E*(q:ℝ)*x^(-2 : ℝ)
  have hqE (q : ℕ) (hq : q∈Ioc 0 Q) :
      (∑ c ∈ chartNumerators q, ∫ β in chartInterval n q,
        ‖physicalBoxDiscrete q c s w δ P n β-physicalBoxPrincipal q s w δ P n β‖^2) ≤ B^2*e q := by
    have hq₀ := (mem_Ioc.mp hq).1
    have hqQ := (mem_Ioc.mp hq).2
    have hqn := hqQ.trans (shortUpper_le_target hn₁)
    have hPq := (show (q:ℝ)≤ Q by exact_mod_cast hqQ).trans_lt hQP
    have hδn : 0<n := by omega
    have he : 0≤ e q := by dsimp only [e,v]; positivity
    have h := physicalBox_gcdEnergy hδn hq₀.ne' hδ hδ' P K hK hKD s w (chartRadius n q)
      (fun _ => e q) (fun g hg => hLayer q g A P B hq₀ hqn hHn hg hA hP hPlog hPq hZ₁ hZ hB s w hs hw hwB)
    refine h.trans ?_
    rw [sum_const,nsmul_eq_mul,← mul_assoc,← pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hdiv q hqn hq₀) _) he
  have hsV := basic_arc_denominator_total hn₁ hAQ
  have hsE := tail_arc_denominator_total n
  calc
    _ ≤ ∑ q ∈ Ioc 0 Q, B^2*e q := sum_le_sum hqE
    _ = B^2*(C*x^(1/40 : ℝ)*B^2*L^2*(∑ q ∈ Ioc 0 Q, v q*(1+(A:ℝ)/q))+
        E*x^(-2 : ℝ)*(∑ q ∈ Ioc 0 Q, (q:ℝ))) := by
      rw [← mul_sum]
      dsimp only [e]
      rw [sum_add_distrib]
      congr 2
      · rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
      · rw [mul_sum]
        exact sum_congr rfl fun q _ => by ring
    _ ≤ B^2*(C*x^(1/40 : ℝ)*B^2*L^2*(4*(height n:ℝ)*x^(1/3 : ℝ)*L)+
        E*x^(-2 : ℝ)*x^(2/3 : ℝ)) := by gcongr
    _ ≤ B^2*(C*x^(1/40 : ℝ)*B^2*L^2*(4*J*x^(1/3 : ℝ)*L^2*x^(1/3 : ℝ)*L)+
        E*x^(-2 : ℝ)*x^(2/3 : ℝ)) := by
      have hHH : (height n:ℝ) ≤ J*x^(1/3 : ℝ)*L^2 := hH n hn₁
      have hZ : 4*(height n:ℝ)*x^(1/3 : ℝ)*L ≤
          4*(J*x^(1/3 : ℝ)*L^2)*x^(1/3 : ℝ)*L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hHH (by norm_num)) (by positivity)) hL
      rw [show 4*J*x^(1/3 : ℝ)*L^2*x^(1/3 : ℝ)*L =
        4*(J*x^(1/3 : ℝ)*L^2)*x^(1/3 : ℝ)*L by ring]
      exact mul_le_mul_of_nonneg_left
        (add_le_add_left (mul_le_mul_of_nonneg_left hZ (by positivity)) _) (by positivity)
    _ ≤ _ := normalize_box_energy_exponents hx hC.le hE.le hD.le hJ.le hL (logScale_one_thousandth hn₁)

end
end B22BalancedTotalBoxEnergy

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22BalancedChartShortKernel

noncomputable section

open B22BalancedChartPairing B22BalancedArcCharts B22BalancedWidePairing B22BalancedRatioPairing
open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux

abbrev ChartRow := ℕ → ℕ → ℝ → ℂ

def chartShortRow {ι : Type*} (s : Finset ι) (F : ι → ChartRow) (w : ι → ℂ) : ChartRow :=
  fun q c β => ∑ a ∈ s, w a * F a q c β

theorem chartShortRow_continuous {ι : Type*} (s : Finset ι) {F : ι → ChartRow} (w : ι → ℂ)
    (hF : ∀ a ∈ s, ∀ q c, Continuous (F a q c)) (q c : ℕ) :
    Continuous (chartShortRow s F w q c) :=
  continuous_finsetSum _ fun a ha => continuous_const.mul (hF a ha q c)

theorem chartPair_comm (n : ℕ) (F G : ChartRow) :
    chartPair n F G = chartPair n G F := by
  unfold chartPair
  refine sum_congr rfl fun q _ => sum_congr rfl fun c _ => integral_congr_ae (.of_forall fun β => ?_)
  ring

theorem chartPair_left_sum {ι : Type*} (n : ℕ) (s : Finset ι) (F : ι → ChartRow)
    (G : ChartRow) (w : ι → ℂ) (hF : ∀ a ∈ s, ∀ q c, Continuous (F a q c))
    (hG : ∀ q c, Continuous (G q c)) :
    chartPair n (chartShortRow s F w) G = ∑ a ∈ s, w a * chartPair n (F a) G := by
  let Q := Ioc 0 (shortUpper n)
  let I := Q.sigma chartNumerators
  let K (a : ι) (i : Σ _ : ℕ, ℕ) :=
    ∫ β in chartInterval n i.1, chartTarget n i.1 i.2 β * F a i.1 i.2 β * G i.1 i.2 β
  have hI (a : ι) (ha : a∈s) (q c : ℕ) : IntegrableOn
      (fun β => w a * (chartTarget n q c β * F a q c β * G q c β)) (chartInterval n q) := by
    have hT : Continuous (chartTarget n q c) :=
      (phase_continuous _).comp (continuous_const.add continuous_id)
    exact (continuous_const.mul ((hT.mul (hF a ha q c)).mul (hG q c))).continuousOn.integrableOn_compact isCompact_Icc
  have hInner (q c : ℕ) :
      (∫ β in chartInterval n q, chartTarget n q c β * chartShortRow s F w q c β * G q c β) =
        ∑ a ∈ s, w a * K a ⟨q,c⟩ := by
    dsimp only [K]
    simp_rw [← integral_const_mul, ← integral_finsetSum s (fun a ha => hI a ha q c)]
    refine integral_congr_ae (.of_forall fun β => ?_)
    change chartTarget n q c β * (∑ a ∈ s, w a * F a q c β) * G q c β = _
    rw [mul_sum,sum_mul]
    exact sum_congr rfl fun a _ => by ring
  unfold chartPair
  calc
    _ = ∑ q ∈ Q, ∑ c ∈ chartNumerators q, ∑ a ∈ s, w a * K a ⟨q,c⟩ :=
      sum_congr rfl fun q _ => sum_congr rfl fun c _ => hInner q c
    _ = ∑ i ∈ I, ∑ a ∈ s, w a * K a i := sum_sigma' _ _ _
    _ = ∑ a ∈ s, ∑ i ∈ I, w a * K a i := sum_comm
    _ = _ := by
      refine sum_congr rfl fun a _ => ?_
      rw [← mul_sum,sum_sigma]

theorem chart_transform_eq_pair {ι κ : Type*} (n : ℕ) (s : Finset ι) (t : Finset κ)
    (F : ι → ChartRow) (G : κ → ChartRow) (u : ι → ℂ) (v : κ → ℂ)
    (hF : ∀ a ∈ s, ∀ q c, Continuous (F a q c)) (hG : ∀ b ∈ t, ∀ q c, Continuous (G b q c)) :
    pairTransform (s ×ˢ t) (fun p => chartPair n (F p.1) (G p.2)) u v =
      chartPair n (chartShortRow s F u) (chartShortRow t G v) := by
  rw [chartPair_left_sum n s F _ u hF (chartShortRow_continuous t v hG)]
  unfold pairTransform
  rw [sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [chartPair_comm n (F a), chartPair_left_sum n t G (F a) v hG (hF a ha), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [chartPair_comm n (G b),mul_assoc]

def sharpChartKernel {ι κ : Type*} (n : ℕ) (s : Finset ι) (t : Finset κ)
    (a : ι → ℕ) (b : κ → ℕ) (F : ι → ChartRow) (G : κ → ChartRow) : ℂ :=
  ∑ p ∈ s ×ˢ t, if comparable n (a p.1) (b p.2) then chartPair n (F p.1) (G p.2) else 0

theorem sharp_chart_error_bound {ι κ : Type*} (n : ℕ) (s : Finset ι) (t : Finset κ)
    (a : ι → ℕ) (b : κ → ℕ)
    (D₁ M₁ : ι → ChartRow) (D₂ M₂ : κ → ChartRow)
    (ha : ∀ i ∈ s, a i ≤ shortUpper n) (hb : ∀ j ∈ t, b j ≤ shortUpper n)
    (hD₁ : ∀ i ∈ s, ∀ q c, Continuous (D₁ i q c)) (hD₂ : ∀ j ∈ t, ∀ q c, Continuous (D₂ j q c))
    (hM₁ : ∀ i ∈ s, ∀ q c, Continuous (M₁ i q c)) (hM₂ : ∀ j ∈ t, ∀ q c, Continuous (M₂ j q c))
    {U V : ℝ} (hU : 0≤U) (hV : 0≤V)
    (hLeft : ∀ u : ι → ℂ, (∀ i, ‖u i‖=1) → let D := chartShortRow s D₁ u; let M := chartShortRow s M₁ u
      chartEnergy n D ≤ V ∧ chartEnergy n (fun q c β => D q c β-M q c β) ≤ U)
    (hRight : ∀ v : κ → ℂ, (∀ j, ‖v j‖=1) → let D := chartShortRow t D₂ v; let M := chartShortRow t M₂ v
      chartEnergy n D ≤ V ∧ chartEnergy n (fun q c β => D q c β-M q c β) ≤ U) :
    ‖sharpChartKernel n s t a b D₁ D₂-sharpChartKernel n s t a b M₁ M₂‖ ≤
      (5+2*Real.log (B22BalancedSharpRatio.ratioModulus (shortUpper n):ℝ))*
        (Real.sqrt U*Real.sqrt V + Real.sqrt (2*(V+U))*Real.sqrt U) := by
  let K (p : ι × κ) := chartPair n (D₁ p.1) (D₂ p.2)-chartPair n (M₁ p.1) (M₂ p.2)
  have hr : 1≤Real.exp ((1+Real.log (n:ℝ))^(3/50 : ℝ)) :=
    Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  have he :
      sharpChartKernel n s t a b D₁ D₂-sharpChartKernel n s t a b M₁ M₂ =
        ∑ p ∈ s ×ˢ t, if comparable n (a p.1) (b p.2) then K p else 0 := by
    unfold sharpChartKernel
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by split_ifs <;> simp [K]
  rw [he]
  simp only [comparable,← Nat.cast_max,← Nat.cast_min]
  apply norm_sharp_pairing_le (shortUpper n) hr (s ×ˢ t) a b K
    (fun p hp => ha p.1 (mem_product.mp hp).1) (fun p hp => hb p.2 (mem_product.mp hp).2) (by positivity)
  intro u v hu hv
  let L := chartShortRow s D₁ u
  let R := chartShortRow t D₂ v
  let L₀ := chartShortRow s M₁ u
  let R₀ := chartShortRow t M₂ v
  let dL (q c : ℕ) (β : ℝ) := L q c β-L₀ q c β
  let dR (q c : ℕ) (β : ℝ) := R q c β-R₀ q c β
  have hL := chartShortRow_continuous s u hD₁
  have hR := chartShortRow_continuous t v hD₂
  have hL₀ := chartShortRow_continuous s u hM₁
  have hR₀ := chartShortRow_continuous t v hM₂
  obtain ⟨hbL,hbL'⟩ := hLeft u hu
  obtain ⟨hbR,hbR'⟩ := hRight v hv
  have hbM : chartEnergy n L₀ ≤ 2*(V+U) := by
    have h := chartEnergy_sub_le n hL (fun q c => (hL q c).sub (hL₀ q c))
    have he' : (fun q c β => L q c β-dL q c β) = L₀ := by funext q c β; dsimp only [dL]; ring
    change chartEnergy n (fun q c β => L q c β-dL q c β) ≤ 2*(chartEnergy n L+chartEnergy n dL) at h
    rw [he'] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hbL hbL') (by norm_num))
  have hTrans : pairTransform (s ×ˢ t) K u v = chartPair n L R - chartPair n L₀ R₀ := by
    unfold pairTransform K
    simp_rw [mul_sub,sum_sub_distrib]
    exact congrArg₂ (·-·) (chart_transform_eq_pair n s t D₁ D₂ u v hD₁ hD₂)
      (chart_transform_eq_pair n s t M₁ M₂ u v hM₁ hM₂)
  rw [hTrans,chartPair_sub n hL hR hL₀ hR₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (chartPair_norm_le n (fun q c => (hL q c).sub (hL₀ q c)) hR).trans
      (mul_le_mul (Real.sqrt_le_sqrt hbL') (Real.sqrt_le_sqrt hbR) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  · exact (chartPair_norm_le n hL₀ (fun q c => (hR q c).sub (hR₀ q c))).trans
      (mul_le_mul (Real.sqrt_le_sqrt hbM) (Real.sqrt_le_sqrt hbR') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end
end B22BalancedChartShortKernel

end

section

open Finset
open scoped Classical

namespace B22BalancedPhysicalBoxPolynomial

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedActualBoxEnergy B22BalancedPhysicalEnergy B22BalancedWideBoxes B22BalancedWideEndpoint
open B22BalancedWidePhysicalCutoff B22BalancedMarked B22BalancedBoxContinuousPole B22BalancedBoxAtomMass
open B22BalancedLongBoxSpectrum
open B13BilateralVaughanReductionProof

def wideBoxLo (n i : ℕ) : ℕ := max (shortLower n) (2^i)
def wideBoxHi (n i : ℕ) : ℕ := min (shortUpper n) (2^(i+1))
def wideShortBox (n i : ℕ) : Finset ℕ := Ioc (wideBoxLo n i) (wideBoxHi n i)

theorem wideShortBox_spec {n i a : ℕ} (ha : 2≤ a) :
    a∈wideShortBox n i ↔ a∈Ioc (shortLower n) (shortUpper n) ∧ shortScale a=i := by
  rw [wideShortBox,mem_Ioc,shortScale_spec ha,wideBoxLo,wideBoxHi,max_lt_iff,le_min_iff,mem_Ioc]
  tauto

theorem wideShortBox_range {n i a : ℕ} (ha : a∈wideShortBox n i) :
    (2:ℕ)^i<a ∧ a≤2*(2:ℕ)^i ∧ a≤ shortUpper n := by
  have h := mem_Ioc.mp ha
  refine ⟨(le_max_right _ _).trans_lt h.1,?_,h.2.trans (min_le_left _ _)⟩
  simpa only [pow_succ,mul_comm (2:ℕ)] using h.2.trans (min_le_right _ _)

theorem longLogBump_at_prime {P : ℝ} (hP : 0<P) {p : ℕ} (hp : p.Prime) :
    longLogBump (Real.log (p:ℝ)-Real.log P) = markBump ((p:ℝ)/P) := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp.pos
  rw [longLogBump,← Real.log_div hp'.ne' hP.ne',Real.exp_log (div_pos hp' hP)]

theorem longBox_mem_iff {P : ℝ} (hP : 0<P) {p : ℕ} :
    p∈longBox longLogBump P (Real.log 4) ↔ p.Prime ∧ markBump ((p:ℝ)/P)≠0 := by
  constructor
  · intro h
    obtain ⟨_,hp,hB⟩ := mem_filter.mp h
    exact ⟨hp,by simpa only [longLogBump_at_prime hP hp] using hB⟩
  · rintro ⟨hp,hB⟩
    have h : (p:ℝ)/P≤4 := by
      by_contra! h
      exact hB (markBump_support _ (Or.inr h.le))
    have hpB : (p:ℝ)≤ P*Real.exp (Real.log 4) := by
      rw [Real.exp_log (by norm_num),mul_comm]
      exact (div_le_iff₀ hP).mp h
    have hCeil : p ≤ ⌈P*Real.exp (Real.log 4)⌉₊ := by
      exact_mod_cast hpB.trans (Nat.le_ceil _)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hCeil⟩,hp,
      by simpa only [longLogBump_at_prime hP hp] using hB⟩

theorem cutoff_le_shortUpper {n : ℕ} (hn : 1≤ n) : cutoff n≤ shortUpper n :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num))

private theorem phase_geometric_eq (a p : ℕ) (t : ℝ) :
    DyadicMixedB4Geometric.phase ((a:ℝ)*(p:ℝ)*t) = phase ((a*p:ℕ):ℤ) t := by
  unfold phase DyadicMixedB4Geometric.phase
  push_cast
  congr 1 <;> ring

set_option maxHeartbeats 3000000 in
/-- A physical wide-box row is exactly the original true-prime polynomial
with the given short scale and long bump. The physical cutoff removes the
extra values above the actual target. -/
theorem physicalBox_eq_polynomial {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (i j q c : ℕ) (u : ℕ → ℂ) (hqP : (cutoff n:ℝ)<(2:ℝ)^j) (β : ℝ) :
    physicalBoxDiscrete q c (wideShortBox n i) (fun a => u a*(shortWeight n a:ℂ)) δ ((2:ℝ)^j) n β =
      polynomial (primeProducts n) (fun p => u p.1*weightedBoxRow n δ (i,j) p) ((c:ℝ)/q+β) := by
  let P : ℝ := (2:ℝ)^j
  let τ : ℝ := (c:ℝ)/q+β
  let S := wideShortBox n i
  let U := longBox longLogBump P (Real.log 4)
  let short := Ioc (shortLower n) (shortUpper n)
  let row (a p : ℕ) : ℂ := u a*(shortWeight n a:ℂ)*logPrimeWeight longLogBump P p*
    (physicalCutoff δ ((a:ℝ)*(p:ℝ)/n) : ℂ)*DyadicMixedB4Geometric.phase ((a:ℝ)*(p:ℝ)*τ)
  have hP : 0<P := by dsimp only [P]; positivity
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hS : S⊆short := fun a ha => mem_Ioc.mpr
    ⟨(le_max_left _ _).trans_lt (mem_Ioc.mp ha).1,(mem_Ioc.mp ha).2.trans (min_le_left _ _)⟩
  let primes (a : ℕ) := (Ioc (cutoff n) (n/a)).filter Nat.Prime
  have hpSet : primeProducts n = short.sigma primes := by
    ext x
    simp only [primeProducts,products,mem_filter,mem_sigma,short,primes,and_assoc]
  have hsmall (a : ℕ) (ha : a∈short) : 2≤ a := by
    have hb : 1≤ shortLower n := Nat.le_floor (Real.one_le_rpow
      (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num : (0:ℝ)≤ 1/4))
    exact Nat.succ_le_of_lt (hb.trans_lt (mem_Ioc.mp ha).1)
  have hz (a : ℕ) (ha : a∈S) (p : ℕ) (hp : p∈U) (hp' : p∉primes a) : row a p=0 := by
    obtain ⟨hPrime,hlo,_⟩ := longLogBumpPrime_range hP hp
    have hpGt : cutoff n<p := by
      have hpP : P≤ p := by simpa only [one_mul] using (le_div_iff₀ hP).mp hlo
      exact_mod_cast hqP.trans_le hpP
    have hpBig : n/a<p := lt_of_not_ge fun h => hp' (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpGt,h⟩,hPrime⟩)
    have ha₀ : 0<a := zero_lt_two.trans_le (hsmall a (hS ha))
    have hBig : n<a*p := by
      by_contra! h
      exact not_le_of_gt hpBig ((Nat.le_div_iff_mul_le ha₀).mpr (by rwa [mul_comm]))
    have hw : 1-δ≤(a:ℝ)*(p:ℝ)/n := by
      have h' : (n:ℝ)≤(a:ℝ)*(p:ℝ) := by exact_mod_cast hBig.le
      have ho : (1:ℝ)≤ (a:ℝ)*(p:ℝ)/n := (le_div_iff₀ hn').mpr (by simpa only [one_mul] using h')
      linarith only [ho,hδ]
    simp only [row,physicalCutoff_zero_high hδ hδ' hw,Complex.ofReal_zero,mul_zero,zero_mul]
  have hAtom (a p : ℕ) (hp : p.Prime) :
      u a*weightedBoxRow n δ (i,j) ⟨a,p⟩*phase ((physical ⟨a,p⟩:ℕ):ℤ) τ =
        if shortScale a=i then row a p else 0 := by
    rw [weightedBoxRow]
    split_ifs with h
    · unfold row cutoffRow rowWeight productWeight logPrimeWeight physical
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp,longLogBump_at_prime hP hp,
        phase_geometric_eq]
      push_cast
      ring
    · simp
  let T (a : ℕ) := U ∪ primes a
  have hf (a : ℕ) (ha : a∈S) :
      (∑ p ∈ U, row a p) = ∑ p ∈ primes a, row a p := by
    calc
      _ = ∑ p ∈ T a, row a p := sum_subset subset_union_left fun p hp hp' =>
        have hPr := mem_union.mp hp
        have hPu : p∈primes a := hPr.resolve_left hp'
        have hPrime := (mem_filter.mp hPu).2
        have hB : markBump ((p:ℝ)/P)=0 := by
          by_contra h
          exact hp' ((longBox_mem_iff hP).mpr ⟨hPrime,h⟩)
        by simp [row,logPrimeWeight,longLogBump_at_prime hP hPrime,hB]
      _ = _ := (sum_subset subset_union_right fun p hp hp' =>
        hz a ha p ((mem_union.mp hp).resolve_right hp') hp').symm
  have hsc (a : ℕ) (ha : a∈short) : shortScale a=i ↔ a∈S := by
    rw [wideShortBox_spec (hsmall a ha)]
    exact ⟨fun h => ⟨ha,h⟩,And.right⟩
  unfold physicalBoxDiscrete polynomial
  rw [sum_product,hpSet,sum_sigma]
  change (∑ a ∈ S, ∑ p ∈ U, row a p) =
    ∑ a ∈ short, ∑ p ∈ primes a, u a*weightedBoxRow n δ (i,j) ⟨a,p⟩*phase ((physical ⟨a,p⟩:ℕ):ℤ) τ
  have hSubEq : short.filter (fun a => shortScale a=i) = S := by
    ext a
    constructor
    · exact fun h => (hsc a (mem_filter.mp h).1).mp (mem_filter.mp h).2
    · exact fun h => mem_filter.mpr ⟨hS h,(hsc a (hS h)).mpr h⟩
  calc
    _ = ∑ a ∈ short.filter (fun a => shortScale a=i), ∑ p ∈ primes a, row a p := by
      rw [hSubEq]
      exact sum_congr rfl hf
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : shortScale a=i
      · rw [ite_eq_left h]
        exact sum_congr rfl fun p hp => by rw [hAtom a p (mem_filter.mp hp).2,ite_eq_left h]
      · rw [ite_eq_right h]
        symm
        exact sum_eq_zero fun p hp => by rw [hAtom a p (mem_filter.mp hp).2,ite_eq_right h]

end
end B22BalancedPhysicalBoxPolynomial

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedMainSharpCharts

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedArcCharts B22BalancedArcEnergy B22BalancedChartPairing B22BalancedWidePairing
open B22BalancedPrincipalAssembly B22BalancedPrincipalBox B22BalancedContinuousPairing
open B22BalancedBoxMainIdentity B22BalancedMarked
open B13BilateralVaughanReductionProof
open DyadicMixedB4ArcCenters DyadicMixedB4Ramanujan DyadicMixedB4ArcGeometry

private theorem phase_add_arg (k : ℤ) (x y : ℝ) :
    phase k (x+y) = phase k x*phase k y := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem chart_numerator_coefficient {q n : ℕ} (hq : 0<q) :
    (∑ c ∈ chartNumerators q, phase (-(n:ℤ)) ((c:ℝ)/q)) = principalArcCoefficient q n := by
  by_cases h : q=1
  · subst q
    have hset : chartNumerators 1 = {0} := by decide
    rw [hset,sum_singleton,principalArcCoefficient,ite_eq_left rfl]
    simp [phase]
  · have hSet : chartNumerators q = numSet q := by
      ext c
      simp only [chartNumerators,numSet,mem_filter,mem_range]
      constructor
      · rintro ⟨hc,hc'⟩
        exact ⟨hc.trans (Nat.lt_succ_self _),hc'⟩
      · rintro ⟨hc,hc'⟩
        refine ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) ?_,hc'⟩
        intro he
        subst c
        simp [h] at hc'
    rw [principalArcCoefficient,ite_eq_right h,ramanujan,← hSet]
    refine sum_congr rfl fun c _ => ?_
    unfold phase DyadicMixedB4Geometric.phase
    push_cast
    congr 1 <;> ring

theorem integral_reflect_chart (n q : ℕ) (f : ℝ → ℂ) :
    (∫ β in chartInterval n q, f (-β)) = ∫ β in chartInterval n q, f β := by
  have hr : 0≤chartRadius n q := by unfold chartRadius; positivity
  simpa only [chartInterval,neg_mul,one_mul,inv_one,one_smul] using
    (integral_symmetric_neg_mul (Z := 1) hr one_pos f)

def mainSharpCharts (n lo hi : ℕ) (s : Finset ℕ) (F G : PrincipalWindow n) : ℂ :=
  ∑ q ∈ Ioc 0 (shortUpper n), ∑ c ∈ chartNumerators q,
    ∑ b ∈ s, principalCoeff n q b *
      ∫ β in chartInterval n q, chartTarget n q c β *
        principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) F (-β) *
        (𝓕 (individualSchwartz G b) : 𝓢(ℝ,ℂ)) (-β)

/-- The full main term over the original arc charts is exactly the fixed
target principal sum with the sharp interval retained on the other side. -/
theorem mainSharpCharts_eq_principalSum (n lo hi : ℕ) (s : Finset ℕ) (F G : PrincipalWindow n) :
    mainSharpCharts n lo hi s F G =
      ∑ q ∈ Ioc 0 (shortUpper n), principalArcCoefficient q n *
        principalArcPair q lo hi F G s (chartInterval n q) (fun β => phase (-(n:ℤ)) (-β)) := by
  unfold mainSharpCharts
  refine sum_congr rfl fun q hq => ?_
  let K (c : ℕ) := phase (-(n:ℤ)) ((c:ℝ)/q)
  let U (b : ℕ) := principalFrequency q ((Ioc lo hi).filter (fun a => comparable n a b)) F
  let V (b : ℕ) := (𝓕 (individualSchwartz G b) : 𝓢(ℝ,ℂ))
  have hT (c : ℕ) (β : ℝ) : chartTarget n q c β = K c*phase (-(n:ℤ)) β :=
    phase_add_arg _ _ _
  have hEach (c b : ℕ) :
    principalCoeff n q b *
      (∫ β in chartInterval n q, chartTarget n q c β * U b (-β) * V b (-β)) =
      K c * (principalCoeff n q b *
        continuousPair (chartInterval n q) (fun β => phase (-(n:ℤ)) (-β)) (U b) (V b)) := by
    have he (β : ℝ) :
        chartTarget n q c β * U b (-β) * V b (-β) =
        K c*(phase (-(n:ℤ)) β * U b (-β) * V b (-β)) := by rw [hT]; ring
    simp_rw [he,integral_const_mul]
    have hr := integral_reflect_chart n q (fun β => phase (-(n:ℤ)) (-β)*U b β*V b β)
    simp only [neg_neg] at hr
    rw [hr,continuousPair]
    ring
  let P := principalArcPair q lo hi F G s (chartInterval n q) (fun β => phase (-(n:ℤ)) (-β))
  calc
    _ = ∑ c ∈ chartNumerators q, K c*P := by
      refine sum_congr rfl fun c _ => ?_
      change (∑ b ∈ s, principalCoeff n q b *
        ∫ β in chartInterval n q, chartTarget n q c β * U b (-β) * V b (-β)) = _
      unfold P principalArcPair
      rw [mul_sum]
      exact sum_congr rfl fun b _ => hEach c b
    _ = (∑ c ∈ chartNumerators q, K c)*P := (sum_mul ..).symm
    _ = _ := by
      dsimp only [K]
      rw [chart_numerator_coefficient (mem_Ioc.mp hq).1]

end
end B22BalancedMainSharpCharts

end

section

open Finset MeasureTheory
open scoped Classical FourierTransform SchwartzMap

namespace B22BalancedExactChartBoxes

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedActualBoxEnergy B22BalancedBoxMainIdentity B22BalancedBoxGcdSplit
open B22BalancedArcCharts B22BalancedChartPairing B22BalancedWidePairing B22BalancedRatioPairing
open B22BalancedChartShortKernel B22BalancedPhysicalEnergy B22BalancedPhysicalBoxPolynomial
open B22BalancedWideEndpoint B22BalancedWideBoxes B22BalancedMainSharpCharts B22BalancedPrincipalBox
open B22BalancedBoxContinuousPole B22BalancedMarked
open B13BilateralVaughanReductionProof

def shortDiscreteAtom (n : ℕ) (δ P : ℝ) (a : ℕ) : ChartRow :=
  fun q c β => physicalBoxDiscrete q c {a} (fun b => (shortWeight n b:ℂ)) δ P n β

def shortPrincipalAtom (n : ℕ) (δ P : ℝ) (a : ℕ) : ChartRow :=
  fun q _ β => physicalBoxPrincipal q {a} (fun b => (shortWeight n b:ℂ)) δ P n β

theorem shortDiscreteAtom_sum (n : ℕ) (δ P : ℝ) (s : Finset ℕ) (u : ℕ → ℂ)
    (q c : ℕ) (β : ℝ) :
    chartShortRow s (shortDiscreteAtom n δ P) u q c β =
      physicalBoxDiscrete q c s (fun a => u a*(shortWeight n a:ℂ)) δ P n β := by
  unfold chartShortRow shortDiscreteAtom physicalBoxDiscrete
  simp only [sum_product,sum_singleton]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by ring

theorem shortPrincipalAtom_sum (n : ℕ) (δ P : ℝ) (s : Finset ℕ) (u : ℕ → ℂ)
    (q c : ℕ) (β : ℝ) :
    chartShortRow s (shortPrincipalAtom n δ P) u q c β =
      physicalBoxPrincipal q s (fun a => u a*(shortWeight n a:ℂ)) δ P n β := by
  unfold chartShortRow shortPrincipalAtom physicalBoxPrincipal
  simp only [sum_singleton]
  exact sum_congr rfl fun a _ => by ring

theorem shortDiscreteAtom_continuous (n : ℕ) (δ P : ℝ) (a q c : ℕ) :
    Continuous (shortDiscreteAtom n δ P a q c) := by
  unfold shortDiscreteAtom physicalBoxDiscrete
  refine continuous_finsetSum _ fun _ _ => continuous_const.mul ?_
  unfold DyadicMixedB4Geometric.phase
  fun_prop

theorem shortPrincipalAtom_continuous {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (P K : ℝ) (hK : ∀ y, |markBump y|≤K) (hKD : ∀ y, |markBump y+y*deriv markBump y|≤K)
    (a q c : ℕ) : Continuous (shortPrincipalAtom n δ P a q c) := by
  have h : shortPrincipalAtom n δ P a q c = (fun β =>
      principalFrequency q {a} (physicalScaleWindow hn hδ hδ' P K hK hKD) (-β)) :=
    funext fun β => physicalBoxPrincipal_eq_frequency hn hδ hδ' P K hK hKD q {a} β
  rw [h]
  exact (principalFrequency q {a} (physicalScaleWindow hn hδ hδ' P K hK hKD)).continuous.comp continuous_neg

private theorem box_original_projected_transform {n : ℕ} (hn : 0<n) (hH : height n≤n)
    (hsep : 2*shortUpper n*height n<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (ij kl : ℕ × ℕ) (hP : (cutoff n:ℝ)<(2:ℝ)^ij.2) (hP' : (cutoff n:ℝ)<(2:ℝ)^kl.2)
    (u v : ℕ → ℂ) :
    pairTransform (primeProducts n ×ˢ primeProducts n)
        (weightedWidePair n (weightedBoxRow n δ ij) (weightedBoxRow n δ kl))
        (fun z => u z.1) (fun z => v z.1) =
      pairTransform (wideShortBox n ij.1 ×ˢ wideShortBox n kl.1)
        (fun p => chartPair n (shortDiscreteAtom n δ ((2:ℝ)^ij.2) p.1)
          (shortDiscreteAtom n δ ((2:ℝ)^kl.2) p.2)) u v := by
  let L := polynomial (primeProducts n) (fun z => u z.1*weightedBoxRow n δ ij z)
  let R := polynomial (primeProducts n) (fun z => v z.1*weightedBoxRow n δ kl z)
  have hL : Continuous L := polynomial_continuous _ _
  have hR : Continuous R := polynomial_continuous _ _
  have hpL : Function.Periodic L 1 := polynomial_periodic _ _
  have hpR : Function.Periodic R 1 := polynomial_periodic _ _
  have hC : Continuous (fun β => phase (-(n:ℤ)) β * L β * R β) :=
    ((phase_continuous _).mul hL).mul hR
  have hper : Function.Periodic (fun β => phase (-(n:ℤ)) β * L β * R β) 1 := by
    intro β
    change phase (-(n:ℤ)) (β+1)*L (β+1)*R (β+1) = phase (-(n:ℤ)) β*L β*R β
    rw [phase_periodic,hpL,hpR]
  unfold weightedWidePair
  rw [pairTransform_kernel,integral_original_arc_charts hn hH hsep hC hper,
    chart_transform_eq_pair n _ _ _ _ u v
      (fun a _ => shortDiscreteAtom_continuous n δ _ a) (fun a _ => shortDiscreteAtom_continuous n δ _ a)]
  unfold chartPair
  refine sum_congr rfl fun q _ => sum_congr rfl fun c _ => integral_congr_ae (.of_forall fun β => ?_)
  change phase (-(n:ℤ)) ((c:ℝ)/q+β)*L ((c:ℝ)/q+β)*R ((c:ℝ)/q+β) =
    chartTarget n q c β *
      chartShortRow (wideShortBox n ij.1) (shortDiscreteAtom n δ ((2:ℝ)^ij.2)) u q c β *
      chartShortRow (wideShortBox n kl.1) (shortDiscreteAtom n δ ((2:ℝ)^kl.2)) v q c β
  rw [shortDiscreteAtom_sum,shortDiscreteAtom_sum,physicalBox_eq_polynomial hn hδ hδ' ij.1 ij.2 q c u hP,
    physicalBox_eq_polynomial hn hδ hδ' kl.1 kl.2 q c v hP'] <;> rfl

/-- The sharp original box pair equals the sharp pair of its discrete
physical atoms. The same finite ratio expansion is used on both index sets. -/
theorem weightedBoxPair_eq_sharpChart {n : ℕ} (hn : 0<n) (hH : height n≤n)
    (hsep : 2*shortUpper n*height n<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (ij kl : ℕ × ℕ) (hP : (cutoff n:ℝ)<(2:ℝ)^ij.2) (hP' : (cutoff n:ℝ)<(2:ℝ)^kl.2) :
    weightedWideRows n (primeProducts n) (primeProducts n) (weightedBoxRow n δ ij) (weightedBoxRow n δ kl) =
      sharpChartKernel n (wideShortBox n ij.1) (wideShortBox n kl.1) id id
        (shortDiscreteAtom n δ ((2:ℝ)^ij.2)) (shortDiscreteAtom n δ ((2:ℝ)^kl.2)) := by
  let Q := shortUpper n
  let ρ := Real.exp ((1+Real.log (n:ℝ))^(3/50 : ℝ))
  have hρ : 1≤ρ := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans (one_le_logScale n)) _)
  let S := primeProducts n ×ˢ primeProducts n
  let U := wideShortBox n ij.1 ×ˢ wideShortBox n kl.1
  let W := weightedWidePair n (weightedBoxRow n δ ij) (weightedBoxRow n δ kl)
  let K (p : ℕ × ℕ) := chartPair n (shortDiscreteAtom n δ ((2:ℝ)^ij.2) p.1)
    (shortDiscreteAtom n δ ((2:ℝ)^kl.2) p.2)
  have hSo (p : ProductRow) (hp : p ∈ primeProducts n) : p.1 ≤ Q :=
    (products_info (mem_filter.mp hp).1).2.2.2.1
  have hl (p : ℕ × ℕ) (hp : p∈U) : p.1≤Q :=
    (wideShortBox_range (mem_product.mp hp).1).2.2
  have hr (p : ℕ × ℕ) (hp : p∈U) : p.2≤Q :=
    (wideShortBox_range (mem_product.mp hp).2).2.2
  have hEq := box_original_projected_transform hn hH hsep hδ hδ' ij kl hP hP'
  unfold weightedWideRows sharpChartKernel
  simp only [comparable,← Nat.cast_max,← Nat.cast_min]
  rw [pairTransform_expansion Q hρ S (fun x : ProductRow => x.1) (fun x : ProductRow => x.1) W
      (fun p hp => hSo p.1 (mem_product.mp hp).1) (fun p hp => hSo p.2 (mem_product.mp hp).2),
    pairTransform_expansion Q hρ U id id K hl hr]
  have hW₁ (k : ZMod (B22BalancedSharpRatio.ratioModulus Q)) :
      pairTransform S W (leftWave Q ρ (fun x : ProductRow => x.1) k)
          (rightWave Q (fun x : ProductRow => x.1) k) =
        pairTransform U K (leftWave Q ρ id k) (rightWave Q id k) :=
    hEq (leftWave Q ρ id k) (rightWave Q id k)
  have hW₂ (k : ZMod (B22BalancedSharpRatio.ratioModulus Q)) :
      pairTransform S W (rightWave Q (fun x : ProductRow => x.1) k)
          (leftWave Q ρ (fun x : ProductRow => x.1) k) =
        pairTransform U K (rightWave Q id k) (leftWave Q ρ id k) :=
    hEq (rightWave Q id k) (leftWave Q ρ id k)
  have hOne : (∑ p ∈ S, W p) = ∑ p ∈ U, K p := by
    simpa only [pairTransform,mul_one,one_mul] using hEq (fun _ => 1) (fun _ => 1)
  simp_rw [hW₁,hW₂,hOne]

theorem principalAtoms_eq_mainSharp {n : ℕ} (hn : 0<n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    (i k : ℕ) (P R K : ℝ) (hK : ∀ y, |markBump y|≤K)
    (hKD : ∀ y, |markBump y+y*deriv markBump y|≤K) :
    sharpChartKernel n (wideShortBox n i) (wideShortBox n k) id id
        (shortPrincipalAtom n δ P) (shortPrincipalAtom n δ R) =
      mainSharpCharts n (wideBoxLo n i) (wideBoxHi n i) (wideShortBox n k)
        (physicalScaleWindow hn hδ hδ' P K hK hKD) (physicalScaleWindow hn hδ hδ' R K hK hKD) := by
  let s := wideShortBox n i
  let t := wideShortBox n k
  let F := shortPrincipalAtom n δ P
  let G := shortPrincipalAtom n δ R
  let mask (b : ℕ) := s.filter (fun a => comparable n a b)
  let U (b : ℕ) := chartShortRow (mask b) F (fun _ => 1)
  let M := physicalScaleWindow hn hδ hδ' P K hK hKD
  let N := physicalScaleWindow hn hδ hδ' R K hK hKD
  have hFG (P' : ℝ) (a q c : ℕ) := shortPrincipalAtom_continuous hn hδ hδ' P' K hK hKD a q c
  have hL (b q c : ℕ) (β : ℝ) :
      U b q c β = principalFrequency q (mask b) M (-β) := by
    unfold U F
    rw [shortPrincipalAtom_sum]
    simp only [one_mul]
    exact physicalBoxPrincipal_eq_frequency hn hδ hδ' P K hK hKD q (mask b) β
  have hR (b q c : ℕ) (β : ℝ) : G b q c β =
      principalCoeff n q b*(𝓕 (individualSchwartz N b) : 𝓢(ℝ,ℂ)) (-β) := by
    unfold G shortPrincipalAtom
    rw [physicalBoxPrincipal_eq_frequency hn hδ hδ' R K hK hKD,principalFrequency,sum_singleton]
    simp only [smul_apply,smul_eq_mul]
    rfl
  unfold sharpChartKernel
  rw [sum_product,sum_comm]
  calc
    _ = ∑ b ∈ t, ∑ a ∈ mask b, chartPair n (F a) (G b) := by
      refine sum_congr rfl fun b _ => ?_
      dsimp only [mask]
      rw [sum_filter]
      rfl
    _ = ∑ b ∈ t, chartPair n (U b) (G b) := by
      refine sum_congr rfl fun b _ => ?_
      dsimp only [U]
      rw [chartPair_left_sum n _ F (G b) (fun _ => 1)
        (fun a _ => hFG P a) (hFG R b)]
      simp only [one_mul]
    _ = _ := by
      unfold chartPair mainSharpCharts
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => ?_
      simp_rw [hL,hR,← integral_const_mul]
      exact integral_congr_ae (.of_forall fun β => by dsimp only [M,N,mask,s,wideShortBox]; ring)

end
end B22BalancedExactChartBoxes

end

section

open Finset Filter MeasureTheory
open scoped Classical Interval Topology

namespace B22BalancedPhysicalBoxBudgets

noncomputable section

open Conjectures.Goldbach.B22BalancedShortFactorResidual_aux
open B22BalancedArcCharts B22BalancedArcEnergy B22BalancedChartPairing B22BalancedWidePairing
open B22BalancedPhysicalEnergy B22BalancedWideBoxes B22BalancedWideEndpoint B22BalancedMarked
open B22BalancedPhysicalBoxPolynomial B22BalancedLongBoxSpectrum B22BalancedBoxContinuousPole
open B22BalancedBoxAtomMass B22BalancedWidePhysicalCutoff B22BalancedWideSumScales

theorem weightedBoxRow_norm_le (n : ℕ) (δ : ℝ) (ij : ℕ × ℕ) (z : ProductRow) :
    ‖weightedBoxRow n δ ij z‖ ≤ ‖rowWeight n z‖ := by
  unfold weightedBoxRow
  split_ifs
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (markBump_bounds _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (markBump_bounds _).2).trans (cutoffRow_dom n δ z).1
  · simp

theorem wide_box_unit_energy :
    ∃ C > (0:ℝ), ∀ n : ℕ, 1≤ n → ∀ δ : ℝ, ∀ ij : ℕ × ℕ,
      ∀ u : ℕ → ℂ, (∀ a, ‖u a‖=1) →
      (∫ β in (0:ℝ)..1, ‖polynomial (primeProducts n) (fun z => u z.1*weightedBoxRow n δ ij z) β‖^2) ≤
        C*(n:ℝ)^(1+1/100 : ℝ) := by
  obtain ⟨D,hD,hτ⟩ := card_divisors_le_rpow (show (0:ℝ)<1/1000 by norm_num)
  refine ⟨2*D^4*(1001:ℝ)^2,by positivity,fun n hn δ ij u hu => ?_⟩
  let x : ℝ := n
  let B := D*x^(1/1000 : ℝ)
  let w (z : ProductRow) := u z.1*weightedBoxRow n δ ij z
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx' := zero_lt_one.trans_le hx
  have hB : 0≤ B := by dsimp only [B]; positivity
  have hsub : primeProducts n⊆products n := filter_subset _ _
  have hwb (z : ProductRow) (_ : z ∈ primeProducts n) : ‖w z‖≤‖rowWeight n z‖ := by
    dsimp only [w]
    rw [norm_mul,hu,one_mul]
    exact weightedBoxRow_norm_le n δ ij z
  have hDb (a : ℕ) (ha : a≤ n) (ha' : 0<a) : (a.divisors.card:ℝ)≤ B :=
    (hτ a ha'.ne').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (show (a:ℝ)≤ x by dsimp only [x]; exact_mod_cast ha) (by norm_num)) hD.le)
  rw [polynomial_energy_eq hsub]
  have hN : (↑(range (n+1)).card : ℝ)≤2*x := by rw [card_range,Nat.cast_add,Nat.cast_one]; dsimp only [x] at hx ⊢; linarith
  have hL : Real.log x≤1001*x^(1/1000 : ℝ) := by
    have h := logScale_one_thousandth hn
    change 1+Real.log x≤_ at h
    linarith only [h]
  calc
    _ ≤ ∑ _m ∈ range (n+1), (B^2*Real.log x)^2 := sum_le_sum fun m hm =>
      pow_le_pow_left₀ (norm_nonneg _)
        (physical_coefficient_norm_le hsub hn w hwb hB hDb m (Nat.lt_succ_iff.mp (mem_range.mp hm))) _
    _ = ((range (n+1)).card:ℝ)*(B^2*Real.log x)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (2*x)*(B^2*(1001*x^(1/1000 : ℝ)))^2 := by gcongr
    _ = (2*D^4*(1001:ℝ)^2)*x^(503/500 : ℝ) := by
      have hPow : x*(x^(1/1000 : ℝ))^6=x^(503/500 : ℝ) := by
        rw [← Real.rpow_mul_natCast hx'.le]
        nth_rw 1 [← Real.rpow_one x]
        rw [← Real.rpow_add hx']
        congr 1
        norm_num
      rw [← hPow]
      dsimp only [B]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by positivity)

def activeWideBox (n : ℕ) (δ : ℝ) (ij : ℕ × ℕ) : Prop :=
  ∃ z ∈ primeProducts n, weightedBoxRow n δ ij z≠0

theorem activeWideBox_info {n : ℕ} (hn : 1≤ n) {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1)
    {ij : ℕ × ℕ} (h : activeWideBox n δ ij) :
    let A : ℕ := 2^ij.1
    let P : ℝ := 2^ij.2
    A≤ shortUpper n ∧ δ*(n:ℝ)≤8*((A:ℝ)*P) ∧ (A:ℝ)*P≤ n ∧
      (wideShortBox n ij.1).Nonempty := by
  intro A P
  obtain ⟨z,hz,hne⟩ := h
  obtain ⟨hzprd,hzp⟩ := mem_filter.mp hz
  have hscale : shortScale z.1=ij.1 := by
    by_contra h'
    exact hne (by simp [weightedBoxRow,h'])
  have hzB : markBump ((z.2:ℝ)/P)≠0 := by
    intro h'
    exact hne (by simp [weightedBoxRow,hscale,P,h'])
  have hzW : physicalCutoff δ ((physical z:ℝ)/n)≠0 := by
    intro h'
    exact hne (by simp [weightedBoxRow,hscale,cutoffRow,h'])
  have hzshort := (mem_sigma.mp hzprd).1
  have ha' : 2≤ z.1 := Nat.succ_le_of_lt
    ((Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ)≤ n) (by norm_num : (0:ℝ)≤1/4))).trans_lt
      (mem_Ioc.mp hzshort).1)
  have hzS := (wideShortBox_spec ha').mpr ⟨hzshort,hscale⟩
  obtain ⟨hA,hA₂,hQ⟩ := wideShortBox_range hzS
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hP : 0<P := by dsimp only [P]; positivity
  have hzL := longLogBumpPrime_range hP ((longBox_mem_iff hP).mpr ⟨hzp,hzB⟩)
  have hp₁ : P≤ z.2 := by simpa only [one_mul] using (le_div_iff₀ hP).mp hzL.2.1
  have hp₂ : (z.2:ℝ)≤4*P := (div_le_iff₀ hP).mp hzL.2.2
  have hZ : (A:ℝ)*P≤(physical z:ℝ) := by
    rw [physical,Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hA.le) hp₁ hP.le (by positivity)
  have hProd := products_info hzprd
  have hPhys : δ<(physical z:ℝ)/n := by
    by_contra! h'
    exact hzW (physicalCutoff_zero_low hδ h')
  have hPPhys : (physical z:ℝ)≤8*((A:ℝ)*P) := by
    rw [physical,Nat.cast_mul]
    refine (mul_le_mul (show (z.1:ℝ)≤2*(A:ℝ) by exact_mod_cast hA₂) hp₂
      (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
    ring
  exact ⟨hA.le.trans hQ,((lt_div_iff₀ hn').mp hPhys).le.trans hPPhys,
    hZ.trans (by exact_mod_cast hProd.2.2.1),⟨z.1,hzS⟩⟩

theorem active_long_scale_eventually :
    ∀ᶠ n : ℕ in atTop,
      ∀ (A : ℕ) (P : ℝ), 0<A → A≤ shortUpper n →
      (n:ℝ)^(-1/1000 : ℝ)*(n:ℝ)≤8*((A:ℝ)*P) →
      1≤ P ∧ 1≤ Real.log P ∧ (shortUpper n:ℝ)<P ∧ 1≤(A:ℝ)*P := by
  have hTend : Tendsto (fun n : ℕ => (n:ℝ)^(1/3-1/1000 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3-1/1000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hTend.eventually (eventually_gt_atTop (8*Real.exp 1)),eventually_ge_atTop (1:ℕ)] with n hlarge hn
  intro A P hA hAQ hAP
  let x : ℝ := n
  have hx : 1≤ x := by dsimp only [x]; exact_mod_cast hn
  have hx₀ := zero_lt_one.trans_le hx
  have hmul : 0≤ (8:ℝ)*((A:ℝ)*P) := (show 0≤ (n:ℝ)^(-1/1000 : ℝ)*(n:ℝ) by positivity).trans hAP
  have hA₀ : (0:ℝ)<A := by exact_mod_cast hA
  have hP : 0≤ P := by
    by_contra! h
    exact not_lt_of_ge hmul (mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hA₀ h))
  have hA' : (A:ℝ)≤ x^(1/3 : ℝ) := (show (A:ℝ)≤ shortUpper n by exact_mod_cast hAQ).trans (shortUpper_le_power n)
  have hXlarge : Real.exp 1*x^(1/3 : ℝ) < P := by
    have hm := mul_lt_mul_of_pos_right hlarge (show 0<(x^(1/3 : ℝ))^2 by positivity)
    have hR : x^(1/3-1/1000 : ℝ)*(x^(1/3 : ℝ))^2=x^(-1/1000 : ℝ)*x := by
      calc
        _ = x^(1-1/1000 : ℝ) := by
          rw [← Real.rpow_mul_natCast hx₀.le,← Real.rpow_add hx₀]
          congr 1
          push_cast
          ring
        _ = _ := by
          rw [show (1-1/1000 : ℝ) = -1/1000+1 by ring,Real.rpow_add hx₀,Real.rpow_one]
    change 8*Real.exp 1*(x^(1/3 : ℝ))^2 <
      x^(1/3-1/1000 : ℝ)*(x^(1/3 : ℝ))^2 at hm
    rw [hR] at hm
    have hb := hm.trans_le (hAP.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA' hP) (by norm_num)))
    apply (mul_lt_mul_iff_of_pos_left (show 0<8*x^(1/3 : ℝ) by positivity)).mp
    convert hb using 1 <;> ring
  have hxpow : 1≤ x^(1/3 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hE : 1≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hEP : Real.exp 1<P := (le_mul_of_one_le_right (Real.exp_nonneg _) hxpow).trans_lt hXlarge
  have hXP : x^(1/3 : ℝ)<P := (le_mul_of_one_le_left (by positivity) hE).trans_lt hXlarge
  exact ⟨hE.trans hEP.le,(by simpa only [Real.log_exp] using (Real.log_le_log (Real.exp_pos 1) hEP.le)),
    (shortUpper_le_power n).trans_lt hXP,
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hA) (hE.trans hEP.le)⟩

end
end B22BalancedPhysicalBoxBudgets

end
