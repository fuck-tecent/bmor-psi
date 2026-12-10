import Conjectures.QuadraticPrimes.LpfNext.CompositeWindow

/-! Sum the recovered composite mass over the second early prime window. -/

namespace Conjectures.QuadraticPrimes.LpfNext

open LpfBaselineAux LpfBaselineRootPhases LpfBaselineDensity
open Filter MeasureTheory Set
open scoped Classical SchwartzMap Topology

noncomputable section

private def compositeBlockCoefficient (ν α : ℝ) : ℝ :=
  if α ≤ 17 / 16 then earlyProfileFirst ν α else
  if α ≤ (8 - 18 * ν) / 7 then earlyProfileSecond ν α - 7 / 100 else
  if α ≤ 8 / 7 then 6 else
  if α ≤ 7 / 6 - 3 * ν then earlyProfileThird ν α else 6

private theorem composite_coefficient_sum {r ν η : ℝ}
    (hr : 1 < r) (hν : 0 ≤ ν) (hν' : ν ≤ 1 / 1000) (hη : 0 < η) :
    ∀ᶠ x : ℝ in atTop,
      let δ := Real.log r / Real.log x
      (∑ j ∈ logarithmicBlockIndices 1 (7 / 6) δ, compositeBlockCoefficient ν ((j : ℝ) * δ) * δ) ≤
      1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 - 1 / 200 + 46 * ν + η := by
  have hOld := early_full_coefficient_log_sum_eventually hr hν hν' hη
  have hMesh := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  filter_upwards [eventually_gt_atTop (1 : ℝ),hOld,
    hMesh.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 1000)] with x hx hOld hTiny
  intro δ
  have hd : 0 < δ := div_pos (Real.log_pos hr) (Real.log_pos hx)
  change δ < 1 / 1000 at hTiny
  let a : ℝ := 17 / 16
  let b := (8 - 18 * ν) / 7
  let J := logarithmicBlockIndices 1 (7 / 6) δ
  let S := logarithmicBlockIndices a b δ
  have ha : (0 : ℝ) ≤ a := by norm_num [a]
  have hab : a ≤ b := by dsimp [a,b]; linarith only [hν']
  have hb : b ≤ 7 / 6 := by dsimp [b]; linarith only [hν]
  have hFilter : J.filter (fun (j : ℕ) => a < (j : ℝ) * δ ∧ (j : ℝ) * δ ≤ b) = S := by
    ext j
    simp only [J,S,Finset.mem_filter,mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 7 / 6) hd,mem_logarithmic_block_indices ha hab hd]
    exact ⟨And.right, fun h => ⟨⟨(by norm_num [a] : (1 : ℝ) ≤ a).trans_lt h.1,h.2.trans hb⟩,h⟩⟩
  have heq (t : ℝ) : compositeBlockCoefficient ν t * δ =
      earlyFullBlockCoefficient ν t * δ - (if a < t ∧ t ≤ b then (7 / 100) * δ else 0) := by
    unfold compositeBlockCoefficient earlyFullBlockCoefficient
    change (if t ≤ a then _ else if t ≤ b then _ else _) * δ = (if t ≤ a then _ else if t ≤ b then _ else _) * δ - _
    by_cases h₁ : t ≤ a
    · simp [h₁,not_lt_of_ge h₁]
    · have h₁' := lt_of_not_ge h₁
      by_cases h₂ : t ≤ b
      · simp only [h₁,h₂,h₁',ite_false,ite_true,and_self]
        ring
      · simp [h₁,h₂]
  have hSum : (∑ j ∈ J, compositeBlockCoefficient ν ((j : ℝ) * δ) * δ) =
      (∑ j ∈ J, earlyFullBlockCoefficient ν ((j : ℝ) * δ) * δ) - (S.card : ℝ) * ((7 / 100) * δ) := by
    simp_rw [heq]
    rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hFilter, Finset.sum_const, nsmul_eq_mul]
  have hCount := (abs_le.mp (logarithmic_block_count_error ha hab hd)).1
  change -δ ≤ (S.card : ℝ) * δ - (b - a) at hCount
  have hSave : 1 / 200 ≤ (S.card : ℝ) * ((7 / 100) * δ) := by
    dsimp only [a,b] at hCount
    linarith only [hCount, hTiny, hν']
  change (∑ j ∈ J, compositeBlockCoefficient ν ((j : ℝ) * δ) * δ) ≤ _
  rw [hSum]
  change (∑ j ∈ J, earlyFullBlockCoefficient ν ((j : ℝ) * δ) * δ) ≤ _ at hOld
  linarith only [hOld, hSave]

set_option maxHeartbeats 2900000 in
theorem early_prime_band_with_composites (w : 𝓢(ℝ, ℂ))
    (hw : ∀ t, (w t).im = 0 ∧ (w t).re ∈ Icc (0 : ℝ) 1)
    (hSupport : Function.support (w : ℝ → ℂ) ⊆ Ioc 1 2)
    {r ν d η : ℝ} (hr : 1 < r) (hr₂ : r ^ 2 ≤ 2)
    (hν : 0 < ν) (hν' : ν ≤ 1 / (5 * 10 ^ 12)) (hd : 0 < d) (hη : 0 < η)
    (hI : 0 < ∫ t, (w t).re)
    (hTypeI : ∀ᶠ x : ℝ in atTop, ∀ α ∈ Icc (1 : ℝ) (5 / 4),
      smoothRootTypeIDiscrepancy w x r (x ^ α) ((∫ t, (w t).re) * x) ⌊x ^ (1 / 2 - ν)⌋₊ ≤ x ^ (1 - d))
    (hTypeII : ∀ᶠ x : ℝ in atTop,
      FundamentalSourceTypeII (fun k => (realRootWindowError w x ((∫ t, (w t).re) * x) k : ℂ)) x ν 1 (x ^ (1 - d))) :
    ∀ᶠ x : ℕ in atTop,
      let W (n : ℕ) := (w ((n : ℝ) / (x : ℝ))).re
      let M := (∫ t, (w t).re) * (x : ℝ) * Real.log (x : ℝ)
      LpfBaselineAux.primeMass x W (fun p => (p : ℝ) ≤ (x : ℝ) ^ (7 / 6 : ℝ)) ≤
        (1 / 6 + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 - 1 / 200 + 46 * ν + η) * M := by
  let I := ∫ t, (w t).re
  let ε := η * Real.log r / 192
  let δ (x : ℝ) := Real.log r / Real.log x
  have hLogR := Real.log_pos hr
  have hε : 0 < ε := div_pos (mul_pos hη hLogR) (by norm_num)
  have hν₀ : ν ≤ 1 / 1000 := hν'.trans (by norm_num)
  have hW := early_first_two_observed_windows_of_power w (fun t => (hw t).2.1) hr hr₂ hν hν₀ hd hε hI hTypeI hTypeII
  have hComp := composite_observed_window w (fun t => (hw t).2.1) hr hr₂ hν hν' hd hε hI hTypeI hTypeII
  have hC := early_third_observed_window_of_power w (fun t => (hw t).2.1) hr hr₂ hν hν' hd hε hI hTypeI hTypeII
  have hGap := early_observed_window_linear_of_typei w (fun t => (hw t).2.1) hr hr₂ hν hν₀ hd hI hTypeI
  have hS := composite_coefficient_sum hr hν.le hν₀ (show 0 < η / 3 by positivity)
  have hMesh := Real.tendsto_log_atTop.const_div_atTop (Real.log r)
  have hInitial := initial_prime_strip_mass_eventually_le (B := 1) 8
    (fun x n => (w ((n : ℝ) / (x : ℝ))).re) zero_le_one
    (show 0 < η * I / 3 by positivity) (fun _ n _ => (hw _).2.2)
  let hc := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop (1 : ℕ),hc.eventually (hMesh.eventually_lt_const zero_lt_one),
    hInitial,hc.eventually hW,hc.eventually hComp,hc.eventually hC,hc.eventually hGap,hc.eventually hS]
    with x hx hMesh hInitial hW hComp hC hGap hS
  intro W M
  let X : ℝ := x
  let Xb := I * X
  let L := Real.log X
  let J := logarithmicBlockIndices 1 (7 / 6) (δ X)
  let T := J.filter (fun j => 4 * X ≤ r ^ j)
  have hxR : (1 : ℝ) < X := by change (1 : ℝ) < (x : ℝ); exact_mod_cast hx
  have hx₀ := zero_lt_one.trans hxR
  have hL : 0 < L := Real.log_pos hxR
  have hXb : 0 < Xb := mul_pos hI hx₀
  have hM : 0 ≤ M := mul_nonneg hXb.le hL.le
  have hδ : 0 < δ X := div_pos hLogR hL
  let F (j : ℕ) := ∑ p ∈ (Finset.Ioc 0 ⌊2 * r ^ j⌋₊).filter Nat.Prime,
    observedTailPrimeWeight w X r (r ^ j) p / Xb
  let G (j : ℕ) := compositeBlockCoefficient ν ((j : ℝ) * δ X)
  have hF (j : ℕ) : 0 ≤ F j := Finset.sum_nonneg fun p _ =>
    div_nonneg (fsix_observed_weight_nonneg w (fun t => (hw t).2.1) hx₀ hr _ _) hXb.le
  have hPoint (j : ℕ) (hj : j ∈ T) : F j ≤ G j * Real.log r + 7 * ε := by
    let α := (j : ℝ) * δ X
    have hJ := (mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hδ j).mp
      (Finset.mem_filter.mp hj).1
    have hα : α ∈ Icc (1 : ℝ) (5 / 4) := ⟨hJ.1.le,hJ.2.trans (by norm_num)⟩
    have hP : X ^ α = r ^ j := fsix_geometric_scale hxR hr j
    have hp : 4 * X ≤ X ^ α := hP.symm ▸ (Finset.mem_filter.mp hj).2
    have hRewrite : F j = ∑ p ∈ (Finset.Ioc 0 ⌊2 * X ^ α⌋₊).filter Nat.Prime,
        observedTailPrimeWeight w X r (X ^ α) p / Xb := by rw [hP]
    unfold G compositeBlockCoefficient
    rw [hRewrite]
    change _ ≤ (if α ≤ 17 / 16 then _ else _) * _ + _
    split_ifs with ha₁ ha₂ ha₃ ha₄
    · have hB₂ : α ≤ (8 - 18 * ν) / 7 := ha₁.trans (by linarith only [hν₀])
      have h := (hW α ⟨hα.1,hB₂⟩ hp).1 ha₁
      unfold earlyProfileFirst
      linarith only [h,hε,show (1 + earlyDeficiencyFirst α + 120 * ν) * Real.log r =
        ((1 + 120 * ν) + earlyDeficiencyFirst α) * Real.log r by ring]
    · have h := hComp α ⟨(not_le.mp ha₁).le,ha₂⟩ hp
      linarith only [h,hε]
    · exact (hGap α hα).trans (le_add_of_nonneg_right (by positivity))
    · have h := hC α ⟨(not_le.mp ha₃).le,ha₄⟩ hp
      unfold earlyProfileThird
      convert h using 1; ring
    · exact (hGap α hα).trans (le_add_of_nonneg_right (by positivity))
  have hG (j : ℕ) (hj : j ∈ J) : 0 ≤ G j := by
    let α := (j : ℝ) * δ X
    have h := (mem_logarithmic_block_indices (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hδ j).mp hj
    unfold G compositeBlockCoefficient
    change 0 ≤ (if α ≤ 17 / 16 then _ else _)
    split_ifs with ha₁ ha₂ ha₃ ha₄
    · unfold earlyProfileFirst
      have hF := early_deficiency_first_properties.2 α ⟨h.1.le,ha₁⟩
      linarith only [hF,hν]
    · unfold earlyProfileSecond
      have hN := early_deficiency_second_nonnegative ⟨h.1.le,h.2⟩
      linarith only [hN,hν]
    · norm_num
    · unfold earlyProfileThird
      have hN := early_deficiency_third_properties.2 α ⟨(not_le.mp ha₃).le,h.2⟩
      linarith only [hN,hν]
    · norm_num
  have hSum := Finset.sum_le_sum (fun j hj => hPoint j hj)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at hSum
  have hNormalize : (∑ j ∈ T, F j) / L ≤
      (∑ j ∈ J, G j * δ X) + ((T.card : ℝ) * (7 * ε)) / L := by
    apply (div_le_iff₀ hL).mpr
    have hC' : (∑ j ∈ T, G j) ≤ ∑ j ∈ J, G j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j hj _ => hG j hj)
    have h := mul_le_mul_of_nonneg_right hC' hLogR.le
    have hδL : δ X * L = Real.log r := div_mul_cancel₀ _ hL.ne'
    rw [← Finset.sum_mul, add_mul, mul_assoc, hδL, div_mul_cancel₀ _ hL.ne']
    exact hSum.trans (add_le_add h le_rfl)
  have hCard : (T.card : ℝ) * δ X ≤ 7 / 6 := by
    have hT : T.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h := mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ J.card by exact_mod_cast hT) hδ.le
    have h' := (abs_le.mp (logarithmic_block_count_error (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) ≤ 7 / 6) hδ)).2
    change δ X < 1 at hMesh
    change (J.card : ℝ) * δ X - (7 / 6 - 1) ≤ δ X at h'
    linarith only [h,h',hMesh]
  have hE : ((T.card : ℝ) * (7 * ε)) / L ≤ η / 3 := by
    have h := mul_le_mul_of_nonneg_left hCard (show 0 ≤ 7 * η / 192 by positivity)
    have he : ((T.card : ℝ) * (7 * ε)) / L = (7 * η / 192) * ((T.card : ℝ) * δ X) := by
      unfold ε δ L
      ring
    rw [he]
    linarith only [h,hη]
  let upper := (1 / 6 : ℝ) + 2862 / 100000 + 8608 / 100000 + 3102 / 100000 + 35 / 100000 - 1 / 200 + 46 * ν
  have hObs : (∑ j ∈ T, F j) / L ≤ upper + 2 * η / 3 := by
    change (∑ j ∈ J, G j * δ X) ≤ upper + η / 3 at hS
    linarith only [hNormalize,hS,hE]
  have hTail := early_prime_mass_le_smooth_windows w (fun t => ⟨(hw t).1,(hw t).2.1⟩) hx hSupport
    hr hr₂ (by norm_num : (1 : ℝ) ≤ 7 / 6) hMesh.le
  let p := fun p : ℕ => (p : ℝ) ≤ X ^ (7 / 6 : ℝ)
  let q := fun p : ℕ => p ≤ 8 * x
  have hTail' : LpfBaselineAux.primeMass x W (fun p' => p p' ∧ ¬q p') ≤ (upper + 2 * η / 3) * M := by
    have hT : LpfBaselineAux.primeMass x W (fun p' => p p' ∧ ¬q p') ≤
        ∑ j ∈ T, ∑ a ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
          observedTailPrimeWeight w X r (r ^ j) a := by
      refine (prime_mass_predicate_mono x W (fun _ => (hw _).2.1) ?_).trans hTail
      rintro a ⟨ha,hq⟩
      have hh : 8 * x < a := lt_of_not_ge hq
      exact ⟨by exact_mod_cast hh,ha⟩
    have hTall : (∑ j ∈ T, ∑ a ∈ (Finset.Ioc ⌊r ^ j⌋₊ ⌊2 * r ^ j⌋₊).filter Nat.Prime,
        observedTailPrimeWeight w X r (r ^ j) a) ≤ Xb * ∑ j ∈ T, F j := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j hj
      unfold F
      rw [← Finset.sum_div, mul_div_cancel₀ _ hXb.ne']
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        obtain ⟨ha₀,ha₁⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
          ⟨(Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp ha₀).1,(Finset.mem_Ioc.mp ha₀).2⟩,ha₁⟩
      · exact fun a _ _ => fsix_observed_weight_nonneg w (fun t => (hw t).2.1) hx₀ hr _ _
    exact hT.trans (hTall.trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ hL).mp hObs) hXb.le).trans_eq (by
      change _ = (upper + 2 * η / 3) * (I * X * L)
      unfold Xb
      ring)))
  have hInit : LpfBaselineAux.primeMass x W (fun p' => p p' ∧ q p') ≤ (η / 3) * M := by
    refine (prime_mass_predicate_mono x W (fun _ => (hw _).2.1) (fun _ h => h.2)).trans ?_
    exact hInitial.trans_eq (by change _ = (η / 3) * (I * X * L); ring)
  change LpfBaselineAux.primeMass x W p ≤ (upper + η) * M
  rw [primeMass_partition_boundary x W p q]
  exact (add_le_add hInit hTail').trans_eq (by ring)

end

end Conjectures.QuadraticPrimes.LpfNext
