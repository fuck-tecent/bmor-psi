import Conjectures.Erdos.EpsMrtL2ShortVariance.NearCenter

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def nearFrequencyRadius (X : ℝ) : ℝ := Real.log (4 * X) ^ 8 + 1

def awayFrequencySet (X : ℝ) (f : ℕ → ℂ) (t : ℝ) : Set ℝ :=
  {u | nearFrequencyRadius X ≤ |u - t| ∨
    Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t}

theorem measurable_awayFrequencySet (X : ℝ) (f : ℕ → ℂ) (t : ℝ) :
    MeasurableSet (awayFrequencySet X f t) := by
  by_cases h : Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t
  · simp [awayFrequencySet, h]
  · simpa only [awayFrequencySet, h, or_false] using
      (isClosed_le continuous_const ((continuous_id.sub continuous_const).abs) :
        IsClosed {u : ℝ | nearFrequencyRadius X ≤ |u - t|}).measurableSet

def FarAffineCore : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 10 ≤ R ∧
  ∀ X H : ℝ, R ≤ H → H ≤ Real.sqrt X →
  ∀ (f : ℕ → ℂ), f 1 = 1 → OneBounded f → Multiplicative f →
  ∃ t : ℝ, |t| ≤ X ∧
    let c := shortMean (fun n => f n * halaszPowerPhase t n) X X
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A + B * X / H ≤ C * errorRate X H ∧
      ∀ T : ℝ, 1 ≤ T → T ≤ X / 2 →
      (∫ u in Set.Ioc (-T) T ∩ awayFrequencySet X f t,
        ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) (centeredCoefficient f t c) u‖ ^ 2) ≤
        A + B * T

theorem full_frequency_energy (a : ℕ → ℂ) (ha : OneBounded a)
    {X T : ℝ} (hX : 0 < X) (hT : 0 < T) :
    (∫ u in -T..T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a u‖ ^ 2) ≤
      32 * Real.exp 1 * (T / X + 4) := by
  let S := Ioc ⌊X⌋₊ ⌊4 * X⌋₊
  have hS : S ⊆ Ioc 0 ⌊4 * X⌋₊ := Ioc_subset_Ioc_left (Nat.zero_le _)
  have hs := mrt_dirichlet_mean_square_subset S hS (fun n => a n / (n : ℂ)) hT
  have hmass : (∑ n ∈ S, ‖a n / (n : ℂ)‖ ^ 2) ≤ 4 / X := by
    calc
      _ ≤ ∑ _n ∈ S, (1 / X) ^ 2 := by
        apply sum_le_sum
        intro n hn
        have hn' := mem_Ioc.mp hn
        have hnX : X < (n : ℝ) := (Nat.floor_lt (by positivity : 0 ≤ X)).mp hn'.1
        rw [norm_div, Complex.norm_natCast]
        exact pow_le_pow_left₀ (by positivity)
          ((div_le_div_of_nonneg_right (ha n ((Nat.zero_le _).trans_lt hn'.1))
            (Nat.cast_nonneg _)).trans (one_div_le_one_div_of_le hX hnX.le)) 2
      _ ≤ 4 * X * (1 / X) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, S, Nat.card_Ioc]
        have hh : (↑(⌊4 * X⌋₊ - ⌊X⌋₊) : ℝ) ≤ (⌊4 * X⌋₊ : ℝ) := by
          exact_mod_cast Nat.sub_le ⌊4 * X⌋₊ ⌊X⌋₊
        exact mul_le_mul_of_nonneg_right (hh.trans (Nat.floor_le (by positivity))) (sq_nonneg _)
      _ = _ := by field_simp
  have hbound : T + (⌊4 * X⌋₊ : ℝ) ≤ T + 4 * X := by
    exact add_le_add le_rfl (Nat.floor_le (show 0 ≤ 4 * X by positivity))
  change (∫ u in -T..T, ‖angularMellinPolynomial S a u‖ ^ 2) ≤ _ at hs
  calc
    _ ≤ 8 * Real.exp 1 * (T + 4 * X) * (4 / X) :=
      hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left hbound (by positivity)) hmass
        (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    _ = _ := by field_simp; ring

private theorem large_frequency_energy (a : ℕ → ℂ) (ha : OneBounded a)
    {X T : ℝ} (hX : 0 < X) (hT : X / 2 ≤ T) :
    (∫ u in -T..T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a u‖ ^ 2) ≤
      288 * Real.exp 1 * T / X := by
  apply (full_frequency_energy a ha hX (by linarith)).trans
  have hh : 1 / 2 ≤ T / X := (le_div_iff₀ hX).mpr (by linarith)
  have he := mul_le_mul_of_nonneg_left (show T / X + 4 ≤ 9 * (T / X) by linarith)
    (show 0 ≤ 32 * Real.exp 1 by positivity)
  exact he.trans_eq (by ring)

private theorem inverse_length_cost :
    ∀ᶠ H : ℝ in atTop, 1 / H ≤ (Real.log (Real.log H) / Real.log H) ^ 2 := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with H h hH hll hl
  have hb : Real.log H ^ 2 ≤ H := by
    simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg (Real.log H)),
      Real.norm_of_nonneg hH.le, one_mul] using h
  rw [div_pow]
  exact (one_div_le_one_div_of_le (sq_pos_of_pos hl) hb).trans
    (div_le_div_of_nonneg_right (one_le_pow₀ hll) (sq_nonneg _))

theorem centeredAffine_of_far (hfar : FarAffineCore) : CenteredAffineCore := by
  obtain ⟨C, R, hC, hR, hfar⟩ := hfar
  obtain ⟨D, hD, hnear⟩ := centered_mellin_near
  obtain ⟨X₀, hnear⟩ := eventually_atTop.mp hnear
  obtain ⟨H₀, hcost⟩ := eventually_atTop.mp inverse_length_cost
  refine ⟨C + D + 288 * Real.exp 1, max R (max X₀ H₀), by positivity,
    hR.trans (le_max_left _ _), ?_⟩
  intro X H hH hHX f hf₁ hf hfm
  have hRH := (le_max_left R (max X₀ H₀)).trans hH
  have hH₁ : 1 ≤ H := (by norm_num : (1 : ℝ) ≤ 10).trans (hR.trans hRH)
  have hH₀ : 0 < H := by linarith
  have hX₀ : 0 < X := Real.sqrt_pos.mp (hH₀.trans_le hHX)
  have hHX' : H ≤ X := by
    have hs := (Real.le_sqrt hH₀.le hX₀.le).mp hHX
    nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hH₁) hH₀.le]
  have hXlarge : X₀ ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans (hH.trans hHX'))
  have hHlarge : H₀ ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  obtain ⟨t, ht, A, B, hA, hB, hbudget, hfar'⟩ := hfar X H hRH hHX f hf₁ hf hfm
  let L := (Real.log X) ^ (1 / 50 : ℝ)
  let c := shortMean (fun n => f n * halaszPowerPhase t n) X X
  let a := centeredCoefficient f t c
  let P := angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊) a
  let Y := nearFrequencyRadius X
  have h10 : 10 ≤ X := hR.trans (hRH.trans hHX')
  have hL : 0 < L := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hY : 0 < Y := by unfold Y nearFrequencyRadius; positivity
  have herr : 1 / L ≤ errorRate X H := le_add_of_nonneg_left (sq_nonneg _)
  have hcost' : 1 / H ≤ errorRate X H :=
    (hcost H hHlarge).trans (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / L))
  refine ⟨t, A + D / L, B + 288 * Real.exp 1 / X, ht, by positivity, by positivity, ?_, ?_⟩
  · have h₁ := mul_le_mul_of_nonneg_left herr hD.le
    have h₂ := mul_le_mul_of_nonneg_left hcost' (show 0 ≤ 288 * Real.exp 1 by positivity)
    have he : (288 * Real.exp 1 / X) * X / H = (288 * Real.exp 1) * (1 / H) := by field_simp
    linear_combination hbudget + h₁ + h₂ + he
  intro T hT
  change (∫ u in -T..T, ‖P u‖ ^ 2) ≤ _
  by_cases hTX : T ≤ X / 2
  · let E := awayFrequencySet X f t
    let S := Set.Ioc (-T) T
    have hcP : Continuous P := angularMellinPolynomial_continuous _ a
    have hni := mrt_continuous_square_integrable hcP (by linarith : 0 ≤ T) (Set.Subset.refl S)
    have hsplit := integral_inter_add_sdiff (measurable_awayFrequencySet X f t) hni (s := S) (t := E)
    have hrest : (∫ u in S \ E, ‖P u‖ ^ 2) ≤ D / L := by
      by_cases hl : Real.log (Real.log (4 * X)) / 8 ≤ distanceSquared f ⌊4 * X⌋₊ t
      · have he : E = Set.univ := by simp [E, awayFrequencySet, hl]
        simp only [he, Set.sdiff_univ, Measure.restrict_empty, integral_zero_measure]
        positivity
      have hsub : S \ E ⊆ Set.Ioc (t - Y) (t + Y) := by
        intro u hu
        have hb : |u - t| < Y := lt_of_not_ge (fun h => hu.2 (Or.inl h))
        obtain ⟨hlo, hhi⟩ := abs_lt.mp hb
        exact ⟨by linarith, by linarith⟩
      have hP := hcP.norm.pow 2
      have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le (μ := volume)
        (by linarith : t - Y ≤ t + Y)).mp
        (hP.intervalIntegrable (t - Y) (t + Y))
      have hh := hnear X hXlarge f hf₁ hf hfm t (le_of_not_ge hl)
      change (∫ u in t - Y..t + Y, ‖P u‖ ^ 2) ≤ D / L at hh
      apply le_trans _ hh
      rw [intervalIntegral.integral_of_le (by linarith : t - Y ≤ t + Y)]
      exact setIntegral_mono_set hI (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (Filter.Eventually.of_forall hsub)
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← hsplit]
    have hmain := hfar' T hT hTX
    change (∫ u in S ∩ E, ‖P u‖ ^ 2) ≤ A + B * T at hmain
    have hle := add_le_add hmain hrest
    have hpos : 0 ≤ (288 * Real.exp 1 / X) * T := by positivity
    linarith only [hle, hpos]
  · have hf' : OneBounded (fun n => f n * halaszPowerPhase t n) := by
      intro n hn
      simpa only [norm_mul, halasz_power_phase_norm, mul_one] using hf n hn
    have hc : ‖c‖ ≤ 2 := (norm_shortMean_le _ hf' hX₀.le hX₀).trans
      ((div_le_iff₀ hX₀).mpr (by linarith))
    have he := large_frequency_energy a (centeredCoefficient_oneBounded f hf t hc) hX₀
      (le_of_lt (lt_of_not_ge hTX))
    apply he.trans
    have hpos : 0 ≤ A + D / L + B * T := by positivity
    linarith only [hpos, show 288 * Real.exp 1 * T / X = 288 * Real.exp 1 / X * T by ring]

end

end MrtShortVariance
