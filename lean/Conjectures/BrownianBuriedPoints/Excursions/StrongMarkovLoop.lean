import Conjectures.BrownianBuriedPoints.Excursions.PosLoop

namespace Conjectures.BrownianBuriedPoints.ExcursionsStrongMarkov

open MeasureTheory ProbabilityTheory Set Topology
open Conjectures.BrownianBuriedPoints.ExcursionsBrownianBase
open Conjectures.BrownianBuriedPoints.ExcursionsPosLoop
open scoped ENNReal NNReal

noncomputable section

/-! ### Small-start probability bound and multi-scale corridor failure estimate -/

private lemma prob_smallStart_compl {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {ρ : ℝ} (hρ : 0 < ρ) {K : ℕ} (hK : 1 ≤ K) :
    let u : ℝ≥0 := (ρ ^ 2 / ((K : ℝ) ^ 2)).toNNReal
    (P.prod P) {g : Ω | (1 / 16) * ρ ≤ ‖X g (u : ℝ)‖} ≤
      64 * (∫⁻ ω, dyadicSum ω ∂P) / (K : ℝ≥0∞) := by
  intro u
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hu_pos : (0 : ℝ) < ρ ^ 2 / ((K : ℝ) ^ 2) := by positivity
  have hu_coe : (u : ℝ) = ρ ^ 2 / ((K : ℝ) ^ 2) := Real.coe_toNNReal _ hu_pos.le
  have hu_ne : u ≠ 0 := by
    intro h0
    have : (u : ℝ) = 0 := by simp [h0]
    linarith
  have hmp : MeasurePreserving (scaleMap2 u) (P.prod P) (P.prod P) :=
    measurePreserving_scaleMap2 hB hu_ne
  set S : Set Ω := {g : Ω | (K : ℝ) / 16 ≤ ‖X g 1‖}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const (measurable_X_eval 1).norm
  have hpre : {g : Ω | (1 / 16) * ρ ≤ ‖X g (u : ℝ)‖} = scaleMap2 u ⁻¹' S := by
    ext g
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [X_scaleMap2 u g (by norm_num : (0 : ℝ) ≤ 1), mul_one, norm_mul,
      ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hsqrt : Real.sqrt (u : ℝ) = ρ / (K : ℝ) := by
      rw [hu_coe, Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ.le, Real.sqrt_sq hKpos.le]
    rw [hsqrt, inv_div]
    constructor
    · intro h
      calc (K : ℝ) / 16 = (K : ℝ) / ρ * ((1 / 16) * ρ) := by field_simp
        _ ≤ (K : ℝ) / ρ * ‖X g (u : ℝ)‖ := mul_le_mul_of_nonneg_left h (by positivity)
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ ρ / (K : ℝ) by positivity)
      have h1 : ρ / (K : ℝ) * ((K : ℝ) / 16) = (1 / 16) * ρ := by field_simp
      have h2 : ρ / (K : ℝ) * ((K : ℝ) / ρ * ‖X g (u : ℝ)‖) = ‖X g (u : ℝ)‖ := by field_simp
      linarith
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet]
  set t : ℝ≥0∞ := (K : ℝ≥0∞) / 32
  have hae_sub : ∀ᵐ g ∂(P.prod P), g ∈ S →
      g ∈ ({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω}) := by
    have h0 := hB.eval_zero_ae_eq_zero
    have hf1 : ∀ᵐ g ∂(P.prod P), g.1 0 = 0 := Measure.quasiMeasurePreserving_fst.ae h0
    have hf2 : ∀ᵐ g ∂(P.prod P), g.2 0 = 0 := Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [hf1, hf2] with g hg1 hg2 hgS
    have hnorm := complex_norm_le_abs_re_add_abs_im (X g 1)
    have hre : (X g 1).re = g.1 1 := by simp [X]
    have him : (X g 1).im = g.2 1 := by simp [X]
    rw [hre, him] at hnorm
    have hor : (K : ℝ) / 32 ≤ |g.1 1| ∨ (K : ℝ) / 32 ≤ |g.2 1| := by
      by_contra hboth; push Not at hboth; linarith [show (K : ℝ) / 16 ≤ ‖X g 1‖ from hgS]
    have ht_coe : t = ENNReal.ofReal ((K : ℝ) / 32) := by
      dsimp only [t]
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    rcases hor with h1 | h2
    · left
      refine ⟨?_, trivial⟩
      show t ≤ dyadicSum g.1
      rw [ht_coe]
      calc ENNReal.ofReal ((K : ℝ) / 32)
          ≤ ENNReal.ofReal |g.1 1| := ENNReal.ofReal_le_ofReal h1
        _ = ‖g.1 (1 : ℝ).toNNReal‖ₑ := by rw [Real.eNorm_eq_ofReal_abs]; simp
        _ ≤ dyadicSum g.1 := enorm_le_dyadicSum g.1 hg1 1 ⟨by norm_num, le_rfl⟩
    · right
      refine ⟨trivial, ?_⟩
      show t ≤ dyadicSum g.2
      rw [ht_coe]
      calc ENNReal.ofReal ((K : ℝ) / 32)
          ≤ ENNReal.ofReal |g.2 1| := ENNReal.ofReal_le_ofReal h2
        _ = ‖g.2 (1 : ℝ).toNNReal‖ₑ := by rw [Real.eNorm_eq_ofReal_abs]; simp
        _ ≤ dyadicSum g.2 := enorm_le_dyadicSum g.2 hg2 1 ⟨by norm_num, le_rfl⟩
  have h1d : P {ω : F | t ≤ dyadicSum ω} ≤ 32 * (∫⁻ ω, dyadicSum ω ∂P) / (K : ℝ≥0∞) := by
    have hmark := mul_meas_ge_le_lintegral₀ (μ := P) measurable_dyadicSum.aemeasurable t
    have ht_ne0 : t ≠ 0 := ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by norm_num⟩
    have ht_ne_top : t ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top K) (by norm_num)
    have hdiv : P {ω : F | t ≤ dyadicSum ω} ≤ (∫⁻ ω, dyadicSum ω ∂P) / t := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl ht_ne0) (Or.inl ht_ne_top), mul_comm]
      exact hmark
    refine hdiv.trans_eq ?_
    dsimp only [t]
    rw [ENNReal.div_eq_inv_mul, ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    ring
  calc (P.prod P) S
      ≤ (P.prod P) (({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω})) := measure_mono_ae hae_sub
    _ ≤ (P.prod P) ({ω : F | t ≤ dyadicSum ω} ×ˢ Set.univ) +
          (P.prod P) (Set.univ ×ˢ {ω : F | t ≤ dyadicSum ω}) := measure_union_le _ _
    _ = P {ω : F | t ≤ dyadicSum ω} + P {ω : F | t ≤ dyadicSum ω} := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    _ ≤ 32 * (∫⁻ ω, dyadicSum ω ∂P) / (K : ℝ≥0∞) + 32 * (∫⁻ ω, dyadicSum ω ∂P) / (K : ℝ≥0∞) := by
        exact add_le_add h1d h1d
    _ = 64 * (∫⁻ ω, dyadicSum ω ∂P) / (K : ℝ≥0∞) := by
        rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
        ring

private lemma exists_scales_small_fail {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {ε δ η : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ (N K : ℕ) (ρ : Fin N → ℚ),
      2 ≤ K ∧ 0 < N ∧
      (∀ j : Fin N, (0 : ℝ) < (ρ j : ℝ) ∧ 15 * (ρ j : ℝ) < δ ∧
        (ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2) + (ρ j : ℝ) ^ 2 ≤ ε / 2) ∧
      (∀ (j : Fin N) (h0 : 0 < N), (ρ ⟨0, h0⟩ : ℝ) ≤ (ρ j : ℝ)) ∧
      (P.prod P) (⋂ j : Fin N,
        ({g : Ω | ‖X g ((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2))‖ < (1 / 16) * (ρ j : ℝ)} ∩
         {g : Ω | scaleMap2 (((ρ j : ℝ) ^ 2).toNNReal)
           (shiftMap2 (((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal) g) ∈ GoodLoop})ᶜ)
        < ENNReal.ofReal η := by
  have hp_pos_enn : 0 < (P.prod P) GoodLoop := pos_prob_goodLoop hB
  have hp_le1 : (P.prod P) GoodLoop ≤ 1 := prob_le_one
  have hp_ne_top : (P.prod P) GoodLoop ≠ ⊤ := (hp_le1.trans_lt ENNReal.one_lt_top).ne
  set p₀ : ℝ := ((P.prod P) GoodLoop).toReal
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hp_pos_enn.ne' hp_ne_top
  have hp₀_le1 : p₀ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp_le1)
  have hcompl_eq : (P.prod P) GoodLoopᶜ = ENNReal.ofReal (1 - p₀) := by
    rw [prob_compl_eq_one_sub measurableSet_GoodLoop,
      ENNReal.ofReal_sub _ hp₀_pos.le, ENNReal.ofReal_one, ENNReal.ofReal_toReal hp_ne_top]
  set C_ss : ℝ := (64 * ∫⁻ ω, dyadicSum ω ∂P).toReal
  have hCss_ne_top : 64 * ∫⁻ ω, dyadicSum ω ∂P ≠ ⊤ :=
    (ENNReal.mul_lt_top (by norm_num) (lintegral_dyadicSum_lt_top hB)).ne
  have hCss_nonneg : 0 ≤ C_ss := ENNReal.toReal_nonneg
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * C_ss / (p₀ * η))
  set K : ℕ := max 2 K₀
  have hK2 : 2 ≤ K := le_max_left 2 K₀
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_bound : C_ss / (K : ℝ) / p₀ < η / 2 := by
    have hgt : 2 * C_ss / (p₀ * η) < (K : ℝ) := hK₀.trans_le (by exact_mod_cast le_max_right 2 K₀)
    rw [div_lt_iff₀ (mul_pos hp₀_pos hη)] at hgt
    rw [div_lt_iff₀ hp₀_pos, div_lt_iff₀ hKpos]
    nlinarith only [hgt, hp₀_pos, hη, hKpos]
  have h1mp_lt : 1 - p₀ < 1 := by linarith
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - p₀) h1mp_lt
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N₀, hN₀⟩ := htend (η / 2) (half_pos hη)
  set N : ℕ := max 1 N₀
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀)
  have hN_bound : (1 - p₀) ^ N < η / 2 := by
    have h := hN₀ N (le_max_right 1 N₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) N)] at h
    exact h
  have hmin_pos : 0 < min (δ / 15) (Real.sqrt (ε / 4)) := lt_min (by positivity) (by positivity)
  obtain ⟨ρ_top, hρ_top_pos, hρ_top_lt⟩ := exists_rat_btwn hmin_pos
  let ρ_nat : ℕ → ℚ := fun j => ρ_top / ((2 * (K : ℚ)) ^ (N - 1 - j))
  let ρ : Fin N → ℚ := fun j => ρ_nat j.1
  have hρ_pos : ∀ j : ℕ, (0 : ℝ) < (ρ_nat j : ℝ) := fun j => by
    dsimp only [ρ_nat]; push_cast; positivity
  have hρ_le_top : ∀ j : ℕ, (ρ_nat j : ℝ) ≤ (ρ_top : ℝ) := fun j => by
    dsimp only [ρ_nat]; push_cast
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hpow : (1 : ℝ) ≤ (2 * (K : ℝ)) ^ (N - 1 - j) := one_le_pow₀ (by linarith)
    exact div_le_self hρ_top_pos.le hpow
  have hρ_mono : ∀ i j : ℕ, i ≤ j → j < N → (ρ_nat i : ℝ) ≤ (ρ_nat j : ℝ) := fun i j hij _ => by
    dsimp only [ρ_nat]; push_cast
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hbase : (1 : ℝ) ≤ 2 * (K : ℝ) := by linarith
    have hexp : N - 1 - j ≤ N - 1 - i := by omega
    exact div_le_div_of_nonneg_left hρ_top_pos.le (by positivity) (pow_le_pow_right₀ hbase hexp)
  let s_nn : ℕ → ℝ≥0 := fun j => ((ρ_nat j : ℝ) ^ 2).toNNReal
  let u_nn : ℕ → ℝ≥0 := fun j => ((ρ_nat j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal
  have hs_coe : ∀ j, (s_nn j : ℝ) = (ρ_nat j : ℝ) ^ 2 := fun j =>
    Real.coe_toNNReal _ (sq_nonneg _)
  have hu_coe : ∀ j, (u_nn j : ℝ) = (ρ_nat j : ℝ) ^ 2 / ((K : ℝ) ^ 2) := fun j =>
    Real.coe_toNNReal _ (by positivity)
  have hs_ne0 : ∀ j, s_nn j ≠ 0 := fun j h0 => by
    have : (s_nn j : ℝ) = 0 := by simp [h0]
    rw [hs_coe] at this
    exact (pow_pos (hρ_pos j) 2).ne' this
  let SS : ℕ → Set Ω := fun j =>
    {g : Ω | ‖X g (u_nn j : ℝ)‖ < (1 / 16) * (ρ_nat j : ℝ)}
  let II : ℕ → Set Ω := fun j =>
    shiftMap2 (u_nn j) ⁻¹' (scaleMap2 (s_nn j) ⁻¹' GoodLoop)
  let FF : ℕ → Set Ω := fun k => ⋂ j ∈ Finset.range k, (SS j ∩ II j)ᶜ
  have hSS_meas : ∀ j, MeasurableSet (SS j) := fun j =>
    measurableSet_lt (measurable_X_eval _).norm measurable_const
  have hII_meas : ∀ j, MeasurableSet (II j) := fun j =>
    (measurableSet_GoodLoop.preimage (measurable_scaleMap2 _)).preimage (measurable_shiftMap2 _)
  have hFF_meas : ∀ k, MeasurableSet (FF k) := fun k =>
    MeasurableSet.biInter (Set.to_countable _) fun j _ => ((hSS_meas j).inter (hII_meas j)).compl
  have hII_prob : ∀ j, (P.prod P) (II j)ᶜ = ENNReal.ofReal (1 - p₀) := fun j => by
    have hpre : (II j)ᶜ = shiftMap2 (u_nn j) ⁻¹' (scaleMap2 (s_nn j) ⁻¹' GoodLoopᶜ) := rfl
    rw [hpre, (measurePreserving_shiftMap2 hB (u_nn j)).measure_preimage
        ((measurableSet_GoodLoop.compl.preimage (measurable_scaleMap2 _)).nullMeasurableSet),
      (measurePreserving_scaleMap2 hB (hs_ne0 j)).measure_preimage
        measurableSet_GoodLoop.compl.nullMeasurableSet,
      hcompl_eq]
  have hSS_compl : ∀ j, (P.prod P) (SS j)ᶜ ≤ ENNReal.ofReal (C_ss / (K : ℝ)) := fun j => by
    have hcompl : (SS j)ᶜ = {g : Ω | (1 / 16) * (ρ_nat j : ℝ) ≤ ‖X g (u_nn j : ℝ)‖} := by
      ext g; simp [SS]
    rw [hcompl]
    refine (prob_smallStart_compl hB (hρ_pos j) (by omega)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos hKpos, ENNReal.ofReal_toReal hCss_ne_top, ENNReal.ofReal_natCast]
  have hspacing : ∀ i k : ℕ, i < k → k < N → (u_nn i : ℝ) + (s_nn i : ℝ) ≤ (u_nn k : ℝ) := by
    intro i k hik hkN
    rw [hu_coe, hs_coe, hu_coe]
    have hstep : (ρ_nat i : ℝ) * (2 * (K : ℝ)) ≤ (ρ_nat k : ℝ) := by
      have h1 : (ρ_nat i : ℝ) ≤ (ρ_nat (k - 1) : ℝ) := hρ_mono i (k - 1) (by omega) (by omega)
      have h2 : (ρ_nat (k - 1) : ℝ) * (2 * (K : ℝ)) = (ρ_nat k : ℝ) := by
        dsimp only [ρ_nat]; push_cast
        have hexp : N - 1 - (k - 1) = (N - 1 - k) + 1 := by omega
        rw [hexp, pow_succ]
        have hne : (2 * (K : ℝ)) ≠ 0 := by positivity
        field_simp
      nlinarith only [h1, h2, hKpos]
    have hsq : (ρ_nat i : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2) ≤ (ρ_nat k : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (hρ_pos i).le (by positivity)) hstep 2
      linarith [show ((ρ_nat i : ℝ) * (2 * (K : ℝ))) ^ 2 = (ρ_nat i : ℝ) ^ 2 * (4 * (K : ℝ) ^ 2) by ring]
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have h1 : (ρ_nat i : ℝ) ^ 2 / (K : ℝ) ^ 2 + (ρ_nat i : ℝ) ^ 2 ≤ 2 * (ρ_nat i : ℝ) ^ 2 := by
      have : (ρ_nat i : ℝ) ^ 2 / (K : ℝ) ^ 2 ≤ (ρ_nat i : ℝ) ^ 2 :=
        div_le_self (sq_nonneg _) (by nlinarith only [hK2r])
      linarith
    have h2 : 2 * (ρ_nat i : ℝ) ^ 2 ≤ (ρ_nat k : ℝ) ^ 2 / (K : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hKpos)]
      nlinarith only [hsq, sq_nonneg (ρ_nat i : ℝ), sq_nonneg (K : ℝ)]
    linarith
  have hFF_stop : ∀ k < N, stopMap2 (u_nn k) ⁻¹' (FF k ∩ SS k) = FF k ∩ SS k := by
    intro k hkN
    ext g
    simp only [FF, SS, II, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range,
      Set.mem_compl_iff, Set.mem_ofPred_eq]
    rw [X_stopMap2_of_le (u_nn k) g le_rfl]
    refine and_congr_left fun _ => forall_congr' fun j => imp_congr_right fun hjk => ?_
    have hsp := hspacing j k hjk hkN
    have hu_le : (u_nn j : ℝ) ≤ (u_nn k : ℝ) := by linarith [NNReal.coe_nonneg (s_nn j)]
    rw [X_stopMap2_of_le (u_nn k) g hu_le]
    refine not_congr (and_congr_right fun _ => ?_)
    have hgood : scaleMap2 (s_nn j) (shiftMap2 (u_nn j) (stopMap2 (u_nn k) g)) ∈ GoodLoop ↔
        scaleMap2 (s_nn j) (shiftMap2 (u_nn j) g) ∈ GoodLoop := by
      simp only [GoodLoop, Set.mem_ofPred_eq]
      refine forall_congr' fun t => imp_congr_right fun ht => ?_
      have hst0 : 0 ≤ (s_nn j : ℝ) * t := mul_nonneg (NNReal.coe_nonneg _) ht.1
      rw [X_scaleMap2 (s_nn j) (shiftMap2 (u_nn j) (stopMap2 (u_nn k) g)) ht.1,
        X_scaleMap2 (s_nn j) (shiftMap2 (u_nn j) g) ht.1,
        X_shiftMap2 (u_nn j) (stopMap2 (u_nn k) g) hst0,
        X_shiftMap2 (u_nn j) g hst0,
        X_stopMap2_of_le (u_nn k) g hu_le]
      have hts : (u_nn j : ℝ) + (s_nn j : ℝ) * t ≤ (u_nn k : ℝ) := by
        have hmul : (s_nn j : ℝ) * t ≤ (s_nn j : ℝ) :=
          mul_le_of_le_one_right (NNReal.coe_nonneg (s_nn j)) ht.2
        linarith only [hsp, hmul]
      rw [X_stopMap2_of_le (u_nn k) g hts]
    exact hgood
  have hrec : ∀ k ≤ N, ((P.prod P) (FF k)).toReal ≤ (1 - p₀) ^ k + C_ss / (K : ℝ) / p₀ := by
    intro k hk
    induction k with
    | zero =>
      have h0 : FF 0 = Set.univ := by simp [FF]
      rw [h0, measure_univ, ENNReal.toReal_one, pow_zero]
      have : 0 ≤ C_ss / (K : ℝ) / p₀ := by positivity
      linarith
    | succ k ih =>
      have hkN : k < N := Nat.lt_of_succ_le hk
      have ih' := ih hkN.le
      have hsub : FF (k + 1) ⊆ ((FF k ∩ SS k) ∩ (II k)ᶜ) ∪ (SS k)ᶜ := by
        intro g hg
        have h1 : g ∈ FF k := by
          simp only [FF, Set.mem_iInter, Finset.mem_range] at hg ⊢
          exact fun j hj => hg j (Nat.lt_succ_of_lt hj)
        have h2 : g ∉ SS k ∩ II k := by
          simp only [FF, Set.mem_iInter, Finset.mem_range, Set.mem_compl_iff] at hg
          exact hg k (Nat.lt_succ_self k)
        by_cases hs : g ∈ SS k
        · exact Or.inl ⟨⟨h1, hs⟩, fun hi => h2 ⟨hs, hi⟩⟩
        · exact Or.inr hs
      have hmeas_inter : (P.prod P) ((FF k ∩ SS k) ∩ (II k)ᶜ) ≤
          (P.prod P) (FF k) * ENNReal.ofReal (1 - p₀) := by
        have hpre : (II k)ᶜ = shiftMap2 (u_nn k) ⁻¹' (scaleMap2 (s_nn k) ⁻¹' GoodLoopᶜ) := rfl
        rw [hpre, ← hFF_stop k hkN,
          measure_stop_inter_shift hB (u_nn k) ((hFF_meas k).inter (hSS_meas k))
            (measurableSet_GoodLoop.compl.preimage (measurable_scaleMap2 _)),
          hFF_stop k hkN,
          (measurePreserving_scaleMap2 hB (hs_ne0 k)).measure_preimage
            measurableSet_GoodLoop.compl.nullMeasurableSet,
          hcompl_eq]
        exact mul_le_mul_left (measure_mono Set.inter_subset_left) _
      have hstep_enn : (P.prod P) (FF (k + 1)) ≤
          (P.prod P) (FF k) * ENNReal.ofReal (1 - p₀) + ENNReal.ofReal (C_ss / (K : ℝ)) := by
        calc (P.prod P) (FF (k + 1))
            ≤ (P.prod P) (((FF k ∩ SS k) ∩ (II k)ᶜ) ∪ (SS k)ᶜ) := measure_mono hsub
          _ ≤ (P.prod P) ((FF k ∩ SS k) ∩ (II k)ᶜ) + (P.prod P) (SS k)ᶜ := measure_union_le _ _
          _ ≤ (P.prod P) (FF k) * ENNReal.ofReal (1 - p₀) + ENNReal.ofReal (C_ss / (K : ℝ)) := by
              exact add_le_add hmeas_inter (hSS_compl k)
      have hrhs_ne_top : (P.prod P) (FF k) * ENNReal.ofReal (1 - p₀) +
          ENNReal.ofReal (C_ss / (K : ℝ)) ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top,
          ENNReal.ofReal_ne_top⟩
      have hstep_real : ((P.prod P) (FF (k + 1))).toReal ≤
          ((P.prod P) (FF k)).toReal * (1 - p₀) + C_ss / (K : ℝ) := by
        have := ENNReal.toReal_mono hrhs_ne_top hstep_enn
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
            ENNReal.ofReal_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by positivity)] at this
        exact this
      have hcalc : ((1 - p₀) ^ k + C_ss / (K : ℝ) / p₀) * (1 - p₀) + C_ss / (K : ℝ) =
          (1 - p₀) ^ (k + 1) + C_ss / (K : ℝ) / p₀ := by
        rw [pow_succ]; field_simp [hp₀_pos.ne']; ring
      nlinarith only [hstep_real, ih', hcalc, hp₀_le1]
  refine ⟨N, K, ρ, hK2, hNpos, ?_, ?_, ?_⟩
  · intro j
    have hpos := hρ_pos j.1
    have hle := hρ_le_top j.1
    have h1 : (ρ j : ℝ) < δ / 15 := hle.trans_lt (hρ_top_lt.trans_le (min_le_left _ _))
    have h2 : (ρ j : ℝ) < Real.sqrt (ε / 4) := hle.trans_lt (hρ_top_lt.trans_le (min_le_right _ _))
    have hsq : (ρ j : ℝ) ^ 2 ≤ ε / 4 := by
      have := pow_le_pow_left₀ hpos.le h2.le 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hK2r : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    have hdiv : (ρ j : ℝ) ^ 2 / (K : ℝ) ^ 2 ≤ (ρ j : ℝ) ^ 2 :=
      div_le_self (sq_nonneg _) (by nlinarith only [hK2r])
    exact ⟨hpos, by linarith, by linarith⟩
  · intro j _
    exact hρ_mono 0 j.1 (Nat.zero_le _) j.2
  · have hEq : (⋂ j : Fin N,
        ({g : Ω | ‖X g ((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2))‖ < (1 / 16) * (ρ j : ℝ)} ∩
         {g : Ω | scaleMap2 (((ρ j : ℝ) ^ 2).toNNReal)
           (shiftMap2 (((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal) g) ∈ GoodLoop})ᶜ) = FF N := by
      ext g
      simp only [FF, SS, II, s_nn, u_nn, ρ, Set.mem_iInter, Finset.mem_range,
        Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro h j hj
        have h' := h ⟨j, hj⟩
        rwa [Real.coe_toNNReal _ (by positivity)]
      · intro h ⟨j, hj⟩
        have h' := h j hj
        rwa [Real.coe_toNNReal _ (by positivity)] at h'
    rw [hEq]
    have hlt : ((P.prod P) (FF N)).toReal < η := by linarith [hrec N le_rfl, hN_bound, hK_bound]
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.prod P) (FF N))]
    exact (ENNReal.ofReal_lt_ofReal_iff hη).mpr hlt

/-! ### Deterministic closed set `B`: a.s. corridor loop at first hit `τ` -/

def FirstHitBad (B : Set ℂ) (q b : ℚ) (ε δ : ℝ) : Set Ω :=
  {f : Ω | X f (q : ℝ) ∉ B ∧
    (∃ t ∈ Set.Icc (q : ℝ) ((b : ℝ) - ε), X f t ∈ B) ∧
    ¬ HasRationalCorridor f
        (sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ B}) (b : ℝ)
        (X f (sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ B})) δ}

private lemma measurableSet_hitIcc_closed {B : Set ℂ} (hB_closed : IsClosed B)
    (hB_ne : B.Nonempty) {u v : ℝ} (huv : u ≤ v) :
    MeasurableSet {f : Ω | ∃ t ∈ Set.Icc u v, X f t ∈ B} := by
  let clamp : ℚ → ℝ := fun r => min v (max u (r : ℝ))
  have hclamp_mem : ∀ r : ℚ, clamp r ∈ Set.Icc u v := fun r =>
    ⟨le_min huv (le_max_left u _), min_le_left v _⟩
  have heq : {f : Ω | ∃ t ∈ Set.Icc u v, X f t ∈ B} =
      ⋂ k : ℕ, ⋃ r : ℚ, {f : Ω | Metric.infDist (X f (clamp r)) B < (1 : ℝ) / (k + 1)} := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, htB⟩ k
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hcont : Continuous (fun s : ℝ => Metric.infDist (X f s) B) :=
        (Metric.continuous_infDist_pt B).comp (continuous_X f)
      have h0 : Metric.infDist (X f t) B = 0 := Metric.infDist_zero_of_mem htB
      have hca := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) _ hpos
      rcases hca with ⟨δ, hδ, hball⟩
      rcases exists_rat_btwn (sub_lt_self t hδ) with ⟨r, hr1, hr2⟩
      refine ⟨r, ?_⟩
      have hdist : dist (clamp r) t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ < clamp r := lt_min (by linarith [ht.2]) (lt_max_of_lt_right hr1)
        have h2 : clamp r ≤ t := (min_le_right _ _).trans (max_le ht.1 hr2.le)
        constructor <;> linarith
      have hd := hball hdist
      rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hd
      exact hd
    · intro h
      have hcomp : IsCompact (Set.Icc u v) := isCompact_Icc
      have hcont : Continuous (fun s : ℝ => Metric.infDist (X f s) B) :=
        (Metric.continuous_infDist_pt B).comp (continuous_X f)
      obtain ⟨t₀, ht₀, ht₀_min⟩ := hcomp.exists_isMinOn ⟨u, le_rfl, huv⟩ hcont.continuousOn
      refine ⟨t₀, ht₀, (hB_closed.mem_iff_infDist_zero hB_ne).mpr ?_⟩
      apply le_antisymm _ Metric.infDist_nonneg
      by_contra hpos
      push Not at hpos
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      obtain ⟨r, hr⟩ := h k
      have hle : Metric.infDist (X f t₀) B ≤ Metric.infDist (X f (clamp r)) B :=
        ht₀_min (hclamp_mem r)
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun r => ?_
  have hm : Measurable (fun f : Ω => Metric.infDist (X f (clamp r)) B) :=
    (Metric.continuous_infDist_pt B).measurable.comp (measurable_X_eval (clamp r))
  exact measurableSet_lt hm measurable_const

private def OscBadRat (q b : ℚ) (γ₀ : ℝ) (n : ℕ) : Set Ω :=
  ⋃ r₁ : ℚ, ⋃ r₂ : ℚ,
    ⋃ (_ : (q : ℝ) ≤ (r₁ : ℝ) ∧ (r₁ : ℝ) ≤ (b : ℝ) ∧
      (q : ℝ) ≤ (r₂ : ℝ) ∧ (r₂ : ℝ) ≤ (b : ℝ) ∧
      |(r₁ : ℝ) - (r₂ : ℝ)| ≤ (2 : ℝ) / (2 : ℝ) ^ n),
    {f : Ω | γ₀ / 2 < ‖X f (r₁ : ℝ) - X f (r₂ : ℝ)‖}

private def FailScales (N K : ℕ) (ρ : Fin N → ℚ) : Set Ω :=
  ⋂ j : Fin N,
    ({g : Ω | ‖X g ((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2))‖ < (1 / 16) * (ρ j : ℝ)} ∩
     {g : Ω | scaleMap2 (((ρ j : ℝ) ^ 2).toNNReal)
       (shiftMap2 (((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal) g) ∈ GoodLoop})ᶜ

private lemma measurableSet_failScales (N K : ℕ) (ρ : Fin N → ℚ) :
    MeasurableSet (FailScales N K ρ) := by
  unfold FailScales
  refine MeasurableSet.iInter fun j => ?_
  have h1 : MeasurableSet {g : Ω | ‖X g ((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2))‖ < (1 / 16) * (ρ j : ℝ)} :=
    measurableSet_lt (measurable_X_eval ((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2))).norm measurable_const
  have h2 : MeasurableSet {g : Ω | scaleMap2 (((ρ j : ℝ) ^ 2).toNNReal)
      (shiftMap2 (((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal) g) ∈ GoodLoop} :=
    measurableSet_GoodLoop.preimage
      ((measurable_scaleMap2 (((ρ j : ℝ) ^ 2).toNNReal)).comp
        (measurable_shiftMap2 (((ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal)))
  exact (h1.inter h2).compl

private lemma oscBadRat_tendsto_zero {P : Measure F} [IsProbabilityMeasure P]
    {q b : ℚ} {γ₀ : ℝ} (hγ₀ : 0 < γ₀) :
    Filter.Tendsto (fun n => (P.prod P) (OscBadRat q b γ₀ n)) Filter.atTop (𝓝 0) := by
  have hmeas : ∀ n, MeasurableSet (OscBadRat q b γ₀ n) := fun n =>
    MeasurableSet.iUnion fun r₁ => MeasurableSet.iUnion fun r₂ =>
      MeasurableSet.iUnion fun _ =>
        measurableSet_lt measurable_const ((measurable_X_eval _).sub (measurable_X_eval _)).norm
  have hanti : Antitone (OscBadRat q b γ₀) := by
    intro n₁ n₂ hle f hf
    simp only [OscBadRat, Set.mem_iUnion, Set.mem_ofPred_eq] at hf ⊢
    rcases hf with ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist⟩, hnorm⟩
    have hpow : (2 : ℝ) ^ n₁ ≤ (2 : ℝ) ^ n₂ := pow_le_pow_right₀ (by norm_num) hle
    have hdiv : (2 : ℝ) / (2 : ℝ) ^ n₂ ≤ (2 : ℝ) / (2 : ℝ) ^ n₁ :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    exact ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist.trans hdiv⟩, hnorm⟩
  have hinter : (⋂ n : ℕ, OscBadRat q b γ₀ n) = ∅ := by
    ext f
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro hall
    have huc := (isCompact_Icc (a := (q : ℝ)) (b := (b : ℝ))).uniformContinuousOn_of_continuous
      (continuous_X f).continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ_uc, hδ_uc_pos, huc_bound⟩ := huc (γ₀ / 2) (half_pos hγ₀)
    have htend : Filter.Tendsto (fun n : ℕ => (2 : ℝ) * ((1 : ℝ) / 2) ^ n) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).const_mul 2
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨n, hn⟩ := htend δ_uc hδ_uc_pos
    have h2n : (2 : ℝ) / (2 : ℝ) ^ n < δ_uc := by
      have h := hn n le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv, inv_pow] using h
    have hf_n := hall n
    simp only [OscBadRat, Set.mem_iUnion, Set.mem_ofPred_eq] at hf_n
    rcases hf_n with ⟨r₁, r₂, ⟨h1, h2, h3, h4, hdist⟩, hnorm⟩
    have hlt := huc_bound (r₁ : ℝ) ⟨h1, h2⟩ (r₂ : ℝ) ⟨h3, h4⟩ (by rw [Real.dist_eq]; exact hdist.trans_lt h2n)
    rw [dist_eq_norm] at hlt
    linarith
  have h := tendsto_measure_iInter_atTop (μ := P.prod P)
    (fun n => (hmeas n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rwa [hinter, measure_empty] at h

private lemma oscBadRat_norm_lt {q b : ℚ} (hqb : (q : ℝ) < (b : ℝ))
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) {n : ℕ} {f : Ω} (hf : f ∉ OscBadRat q b γ₀ n)
    {u v : ℝ} (hu : u ∈ Set.Icc (q : ℝ) (b : ℝ)) (hv : v ∈ Set.Icc (q : ℝ) (b : ℝ))
    (huv : |u - v| ≤ (1 : ℝ) / (2 : ℝ) ^ n) :
    ‖X f u - X f v‖ < γ₀ := by
  by_contra hge
  push Not at hge
  apply hf
  have hcont := continuous_X f
  have hc1 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := u)) (γ₀ / 4) (by linarith)
  have hc2 := Metric.continuousAt_iff.mp (hcont.continuousAt (x := v)) (γ₀ / 4) (by linarith)
  rcases hc1 with ⟨δ₁, hδ₁, hb₁⟩
  rcases hc2 with ⟨δ₂, hδ₂, hb₂⟩
  set δ_r := min (min δ₁ δ₂) ((1 : ℝ) / (2 * (2 : ℝ) ^ n))
  have hδ_r_pos : 0 < δ_r := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  have hpick : ∀ x ∈ Set.Icc (q : ℝ) (b : ℝ),
      ∃ r : ℚ, (q : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ (b : ℝ) ∧ |(r : ℝ) - x| < δ_r := by
    intro x ⟨hxq, hxb⟩
    by_cases hlt : x < (b : ℝ)
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min (lt_add_of_pos_right x hδ_r_pos) hlt)
      refine ⟨r, hxq.trans hr1.le, (hr2.trans_le (min_le_right _ _)).le, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hr1)]
      linarith [lt_of_lt_of_le hr2 (min_le_left _ _)]
    · have hxb' : x = (b : ℝ) := le_antisymm hxb (le_of_not_gt hlt)
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (max_lt (sub_lt_self (b : ℝ) hδ_r_pos) hqb)
      refine ⟨r, (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hr1)), hr2.le, ?_⟩
      rw [hxb', abs_of_nonpos (sub_nonpos.mpr hr2.le)]
      linarith [lt_of_le_of_lt (le_max_left _ _) hr1]
  obtain ⟨r₁, hr₁q, hr₁b, hr₁d⟩ := hpick u hu
  obtain ⟨r₂, hr₂q, hr₂b, hr₂d⟩ := hpick v hv
  have h1 : ‖X f (r₁ : ℝ) - X f u‖ < γ₀ / 4 := by
    have := hb₁ (by rw [Real.dist_eq]; exact hr₁d.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rwa [dist_eq_norm] at this
  have h2 : ‖X f (r₂ : ℝ) - X f v‖ < γ₀ / 4 := by
    have := hb₂ (by rw [Real.dist_eq]; exact hr₂d.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [dist_eq_norm] at this
  have hdist_r : |(r₁ : ℝ) - (r₂ : ℝ)| ≤ (2 : ℝ) / (2 : ℝ) ^ n := by
    have hd1 : |(r₁ : ℝ) - u| ≤ (1 : ℝ) / (2 * (2 : ℝ) ^ n) := hr₁d.le.trans (min_le_right _ _)
    have hd2 : |(r₂ : ℝ) - v| ≤ (1 : ℝ) / (2 * (2 : ℝ) ^ n) := hr₂d.le.trans (min_le_right _ _)
    rw [abs_le] at hd1 hd2 huv ⊢
    have hstep : (1 : ℝ) / (2 * (2 : ℝ) ^ n) + (1 : ℝ) / (2 : ℝ) ^ n + (1 : ℝ) / (2 * (2 : ℝ) ^ n) =
        (2 : ℝ) / (2 : ℝ) ^ n := by ring
    constructor <;> linarith
  have hnorm_r : γ₀ / 2 < ‖X f (r₁ : ℝ) - X f (r₂ : ℝ)‖ := by
    have htri : X f u - X f v =
        (X f u - X f (r₁ : ℝ)) + ((X f (r₁ : ℝ) - X f (r₂ : ℝ)) + (X f (r₂ : ℝ) - X f v)) := by ring
    have hle := calc γ₀ ≤ ‖X f u - X f v‖ := hge
      _ ≤ ‖X f u - X f (r₁ : ℝ)‖ + (‖X f (r₁ : ℝ) - X f (r₂ : ℝ)‖ + ‖X f (r₂ : ℝ) - X f v‖) := by
          rw [htri]; exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ = ‖X f (r₁ : ℝ) - X f u‖ + (‖X f (r₁ : ℝ) - X f (r₂ : ℝ)‖ + ‖X f (r₂ : ℝ) - X f v‖) := by
          rw [norm_sub_rev]
    linarith
  simp only [OscBadRat, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨r₁, r₂, ⟨hr₁q, hr₁b, hr₂q, hr₂b, hdist_r⟩, hnorm_r⟩

private lemma hasRationalCorridor_of_good_step {f : Ω} {t_grid ρ : ℚ} {K : ℕ} {τ b ε δ : ℝ}
    (ht_nonneg : 0 ≤ (t_grid : ℝ)) (hτ_le_tg : τ ≤ (t_grid : ℝ))
    (htg_sub : (t_grid : ℝ) - τ ≤ ε / 2) (hτ_le_be : τ ≤ b - ε)
    (hρ_pos : (0 : ℝ) < (ρ : ℝ)) (hρ_15 : 15 * (ρ : ℝ) < δ)
    (hρ_eps : (ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2) + (ρ : ℝ) ^ 2 ≤ ε / 2)
    (hclose_τ : ‖X f (t_grid : ℝ) - X f τ‖ < (1 / 16) * (ρ : ℝ))
    (hss : ‖X (shiftMap2 (t_grid : ℝ).toNNReal f) ((ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2))‖ < (1 / 16) * (ρ : ℝ))
    (hgl : scaleMap2 (((ρ : ℝ) ^ 2).toNNReal)
      (shiftMap2 (((ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal) (shiftMap2 (t_grid : ℝ).toNNReal f)) ∈ GoodLoop) :
    HasRationalCorridor f τ b (X f τ) δ := by
  set t₀ : ℚ := t_grid + ρ ^ 2 / ((K : ℚ) ^ 2)
  have ht₀_coe : (t₀ : ℝ) = (t_grid : ℝ) + (ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2) := by
    dsimp only [t₀]; push_cast; rfl
  refine ⟨t₀, ρ, hρ_pos, hρ_15, ?_, ?_, ?_⟩
  · rw [ht₀_coe]; linarith [show (0 : ℝ) ≤ (ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2) by positivity]
  · rw [ht₀_coe]; linarith
  · intro r hr0 hr1
    have hgl_r := hgl (r : ℝ) ⟨hr0, hr1⟩
    set t_nn : ℝ≥0 := (t_grid : ℝ).toNNReal
    set u_nn : ℝ≥0 := ((ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2)).toNNReal
    set s_nn : ℝ≥0 := ((ρ : ℝ) ^ 2).toNNReal
    have ht_nn_coe : (t_nn : ℝ) = (t_grid : ℝ) := Real.coe_toNNReal _ ht_nonneg
    have hu_nn_coe : (u_nn : ℝ) = (ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2) := Real.coe_toNNReal _ (by positivity)
    have hs_nn_coe : (s_nn : ℝ) = (ρ : ℝ) ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
    have hgl_eq : X (scaleMap2 s_nn (shiftMap2 u_nn (shiftMap2 t_nn f))) (r : ℝ) =
        (X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X f (t₀ : ℝ)) / (ρ : ℂ) := by
      have hsr : 0 ≤ (s_nn : ℝ) * (r : ℝ) := mul_nonneg (NNReal.coe_nonneg _) hr0
      rw [X_scaleMap2 s_nn _ hr0, X_shiftMap2 u_nn _ hsr,
        X_shiftMap2 t_nn f (add_nonneg (NNReal.coe_nonneg _) hsr),
        X_shiftMap2 t_nn f (NNReal.coe_nonneg _), ht_nn_coe, hu_nn_coe, hs_nn_coe,
        Real.sqrt_sq hρ_pos.le, ← ht₀_coe]
      have h1 : (t_grid : ℝ) + ((ρ : ℝ) ^ 2 / (K : ℝ) ^ 2 + (ρ : ℝ) ^ 2 * (r : ℝ)) =
          (t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2 := by rw [ht₀_coe]; ring
      rw [h1, div_eq_inv_mul]
      have h2 : (((ρ : ℝ) : ℂ)⁻¹) = (ρ : ℂ)⁻¹ := by push_cast; rfl
      rw [h2]; ring
    rw [hgl_eq] at hgl_r
    have hss_eq : X (shiftMap2 t_nn f) ((ρ : ℝ) ^ 2 / ((K : ℝ) ^ 2)) =
        X f (t₀ : ℝ) - X f (t_grid : ℝ) := by
      rw [X_shiftMap2 t_nn f (by positivity), ht_nn_coe, ← ht₀_coe]
    rw [hss_eq] at hss
    have hsplit : (X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X f τ) / (ρ : ℂ) - targetLoop (r : ℝ) =
        ((X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X f (t₀ : ℝ)) / (ρ : ℂ) - targetLoop (r : ℝ)) +
        ((X f (t₀ : ℝ) - X f (t_grid : ℝ)) / (ρ : ℂ) +
          (X f (t_grid : ℝ) - X f τ) / (ρ : ℂ)) := by ring
    rw [hsplit]
    have hnorm_ρ : ‖(ρ : ℂ)‖ = (ρ : ℝ) := by
      rw [show (ρ : ℂ) = ((ρ : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
    have hterm2 : ‖(X f (t₀ : ℝ) - X f (t_grid : ℝ)) / (ρ : ℂ)‖ < 1 / 16 := by
      rw [norm_div, hnorm_ρ, div_lt_iff₀ hρ_pos]; linarith
    have hterm3 : ‖(X f (t_grid : ℝ) - X f τ) / (ρ : ℂ)‖ < 1 / 16 := by
      rw [norm_div, hnorm_ρ, div_lt_iff₀ hρ_pos]; linarith
    calc ‖((X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X f (t₀ : ℝ)) / (ρ : ℂ) - targetLoop (r : ℝ)) +
          ((X f (t₀ : ℝ) - X f (t_grid : ℝ)) / (ρ : ℂ) +
            (X f (t_grid : ℝ) - X f τ) / (ρ : ℂ))‖
        ≤ ‖(X f ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X f (t₀ : ℝ)) / (ρ : ℂ) - targetLoop (r : ℝ)‖ +
          (‖(X f (t₀ : ℝ) - X f (t_grid : ℝ)) / (ρ : ℂ)‖ +
            ‖(X f (t_grid : ℝ) - X f τ) / (ρ : ℂ)‖) :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ 1 / 4 + (1 / 16 + 1 / 16) := by linarith
      _ = 3 / 8 := by norm_num

private def HitAtGrid (B : Set ℂ) (q : ℚ) (n m : ℕ) : Set Ω :=
  let tq : ℕ → ℚ := fun k => q + (k : ℚ) / (2 : ℚ) ^ n
  ({f : Ω | ∃ t ∈ Set.Icc (q : ℝ) (tq m : ℝ), X f t ∈ B})ᶜ ∩
  {f : Ω | ∃ t ∈ Set.Icc (tq m : ℝ) (tq (m + 1) : ℝ), X f t ∈ B}

private lemma firstHitBad_subset_cover {B : Set ℂ} (hB_closed : IsClosed B)
    {q b : ℚ} (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hqb : (q : ℝ) < (b : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) {N K n : ℕ} {ρ : Fin N → ℚ}
    (hNpos : 0 < N)
    (hρ_spec : ∀ j : Fin N, (0 : ℝ) < (ρ j : ℝ) ∧ 15 * (ρ j : ℝ) < δ ∧
      (ρ j : ℝ) ^ 2 / ((K : ℝ) ^ 2) + (ρ j : ℝ) ^ 2 ≤ ε / 2)
    (hρ_min : ∀ (j : Fin N) (h0 : 0 < N), (ρ ⟨0, h0⟩ : ℝ) ≤ (ρ j : ℝ))
    (h2n_le : (1 : ℝ) / (2 : ℝ) ^ n ≤ ε / 2) :
    let γ₀ : ℝ := (1 / 16) * (ρ ⟨0, hNpos⟩ : ℝ)
    let tq : ℕ → ℚ := fun m => q + (m : ℚ) / (2 : ℚ) ^ n
    let M_n : ℕ := Nat.ceil (((b : ℝ) - (q : ℝ)) * (2 : ℝ) ^ n) + 1
    FirstHitBad B q b ε δ ⊆
      OscBadRat q b γ₀ n ∪
        ⋃ m ∈ Finset.range M_n,
          (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ) := by
  intro γ₀ tq M_n f hf
  by_cases hosc : f ∈ OscBadRat q b γ₀ n
  · exact Or.inl hosc
  right
  have htq_coe : ∀ m : ℕ, (tq m : ℝ) = (q : ℝ) + (m : ℝ) / (2 : ℝ) ^ n := fun m => by
    dsimp only [tq]; push_cast; rfl
  have htq_nonneg : ∀ m : ℕ, 0 ≤ (tq m : ℝ) := fun m => by
    rw [htq_coe]; linarith [show (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ n by positivity]
  have hγ₀_pos : 0 < γ₀ := mul_pos (by norm_num) (hρ_spec ⟨0, hNpos⟩).1
  rcases hf with ⟨hq_notB, ⟨t_wit, ht_wit, ht_wit_B⟩, hno_corr⟩
  set S_hit : Set ℝ := {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ B}
  set τ : ℝ := sInf S_hit
  have hS_ne : S_hit.Nonempty := ⟨t_wit, ⟨ht_wit.1, by linarith [ht_wit.2]⟩, ht_wit_B⟩
  have hS_bdd : BddBelow S_hit := ⟨(q : ℝ), fun t ht => ht.1.1⟩
  have hS_closed : IsClosed S_hit := isClosed_Icc.inter (hB_closed.preimage (continuous_X f))
  have hτ_mem : τ ∈ S_hit := hS_closed.csInf_mem hS_ne hS_bdd
  have hτ_gt : (q : ℝ) < τ := lt_of_le_of_ne hτ_mem.1.1 (fun h => hq_notB (h ▸ hτ_mem.2))
  have hτ_le_be : τ ≤ (b : ℝ) - ε :=
    (csInf_le hS_bdd ⟨⟨ht_wit.1, by linarith [ht_wit.2]⟩, ht_wit_B⟩).trans ht_wit.2
  set k : ℕ := Nat.ceil ((τ - (q : ℝ)) * (2 : ℝ) ^ n)
  have hk_pos : 1 ≤ k := by
    have hpos : (0 : ℝ) < (τ - (q : ℝ)) * (2 : ℝ) ^ n := mul_pos (sub_pos.mpr hτ_gt) (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  set m : ℕ := k - 1
  have hkm : m + 1 = k := Nat.sub_add_cancel hk_pos
  have hm_lt : m < M_n := by
    have hk_le : k ≤ Nat.ceil (((b : ℝ) - (q : ℝ)) * (2 : ℝ) ^ n) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith [hτ_mem.1.2]) (by positivity))
    dsimp only [M_n]; omega
  have htqm_lt : (tq m : ℝ) < τ := by
    rw [htq_coe]
    have hm_lt_ceil : (m : ℝ) < (τ - (q : ℝ)) * (2 : ℝ) ^ n := by
      have hlt : m < Nat.ceil ((τ - (q : ℝ)) * (2 : ℝ) ^ n) := by omega
      exact Nat.lt_ceil.mp hlt
    have hdiv : (m : ℝ) / (2 : ℝ) ^ n < τ - (q : ℝ) := (div_lt_iff₀ (by positivity)).mpr hm_lt_ceil
    linarith
  have hτ_le_tqm1 : τ ≤ (tq (m + 1) : ℝ) := by
    rw [htq_coe, hkm]
    have hle : (τ - (q : ℝ)) * (2 : ℝ) ^ n ≤ (k : ℝ) := Nat.le_ceil _
    have hdiv : τ - (q : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := (le_div_iff₀ (by positivity)).mpr hle
    linarith
  have htqm1_sub : (tq (m + 1) : ℝ) - τ ≤ (1 : ℝ) / (2 : ℝ) ^ n := by
    have hdiff : (tq (m + 1) : ℝ) - (tq m : ℝ) = (1 : ℝ) / (2 : ℝ) ^ n := by
      rw [htq_coe, htq_coe]; push_cast; ring
    linarith
  have htqm1_mem : (tq (m + 1) : ℝ) ∈ Set.Icc (q : ℝ) (b : ℝ) :=
    ⟨hτ_mem.1.1.trans hτ_le_tqm1, by linarith⟩
  have hf_hit : f ∈ HitAtGrid B q n m := by
    refine ⟨?_, ⟨τ, ⟨htqm_lt.le, hτ_le_tqm1⟩, hτ_mem.2⟩⟩
    rintro ⟨t, ⟨ht1, ht2⟩, htB⟩
    have hle : τ ≤ t := csInf_le hS_bdd ⟨⟨ht1, ht2.trans (htqm_lt.le.trans hτ_mem.1.2)⟩, htB⟩
    linarith
  have hclose_τ : ‖X f (tq (m + 1) : ℝ) - X f τ‖ < γ₀ :=
    oscBadRat_norm_lt hqb hγ₀_pos hosc htqm1_mem hτ_mem.1
      (by rw [abs_of_nonneg (sub_nonneg.mpr hτ_le_tqm1)]; exact htqm1_sub)
  have hf_FN : shiftMap2 ((tq (m + 1) : ℝ).toNNReal) f ∈ FailScales N K ρ := by
    by_contra hnotFN
    simp only [FailScales, Set.mem_iInter, Set.mem_compl_iff, not_forall, not_not, Set.mem_inter_iff,
      Set.mem_ofPred_eq] at hnotFN
    rcases hnotFN with ⟨j, hss, hgl⟩
    have hγ_le : γ₀ ≤ (1 / 16) * (ρ j : ℝ) :=
      mul_le_mul_of_nonneg_left (hρ_min j hNpos) (by norm_num)
    exact hno_corr (hasRationalCorridor_of_good_step (htq_nonneg (m + 1)) hτ_le_tqm1
      (htqm1_sub.trans h2n_le) hτ_le_be (hρ_spec j).1 (hρ_spec j).2.1 (hρ_spec j).2.2
      (hclose_τ.trans_le hγ_le) hss hgl)
  simp only [Set.mem_iUnion, Finset.mem_range]
  exact ⟨m, hm_lt, hf_hit, hf_FN⟩

lemma measure_firstHitBad_eq_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {B : Set ℂ} (hB_closed : IsClosed B)
    {q b : ℚ} (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hqb : (q : ℝ) < (b : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    (P.prod P) (FirstHitBad B q b ε δ) = 0 := by
  by_cases hB_ne : B.Nonempty
  swap
  · have hemp : FirstHitBad B q b ε δ = ∅ := by
      ext f
      simp only [FirstHitBad, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, ⟨t, _, htB⟩, _⟩
      exact hB_ne ⟨X f t, htB⟩
    rw [hemp, measure_empty]
  suffices hall : ∀ η : ℝ, 0 < η → (P.prod P) (FirstHitBad B q b ε δ) ≤ ENNReal.ofReal (2 * η) by
    apply le_antisymm _ zero_le
    by_contra hpos
    push Not at hpos
    have hlt_top : (P.prod P) (FirstHitBad B q b ε δ) ≠ ⊤ := measure_ne_top _ _
    set v := ((P.prod P) (FirstHitBad B q b ε δ)).toReal
    have hv_pos : 0 < v := ENNReal.toReal_pos hpos.ne' hlt_top
    have hle := hall (v / 4) (by linarith)
    rw [← ENNReal.ofReal_toReal hlt_top] at hle
    have hle' := (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle
    linarith
  intro η hη
  obtain ⟨N, K, ρ, _, hNpos, hρ_spec, hρ_min, hFN_lt⟩ :=
    exists_scales_small_fail hB hε hδ hη
  change (P.prod P) (FailScales N K ρ) < ENNReal.ofReal η at hFN_lt
  set γ₀ : ℝ := (1 / 16) * (ρ ⟨0, hNpos⟩ : ℝ)
  have hγ₀_pos : 0 < γ₀ := mul_pos (by norm_num) (hρ_spec ⟨0, hNpos⟩).1
  have hOsc_ev : ∀ᶠ n in Filter.atTop, (P.prod P) (OscBadRat q b γ₀ n) < ENNReal.ofReal η :=
    (oscBadRat_tendsto_zero (P := P) hγ₀_pos).eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  have h2n_ev : ∀ᶠ n in Filter.atTop, (1 : ℝ) / (2 : ℝ) ^ n ≤ ε / 2 := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)
    filter_upwards [ht.eventually (Iic_mem_nhds (half_pos hε))] with n hn
    simpa [one_div, inv_pow] using hn
  obtain ⟨n, hOsc_n_lt, h2n_le⟩ := (hOsc_ev.and h2n_ev).exists
  let tq : ℕ → ℚ := fun m => q + (m : ℚ) / (2 : ℚ) ^ n
  have htq_coe : ∀ m : ℕ, (tq m : ℝ) = (q : ℝ) + (m : ℝ) / (2 : ℝ) ^ n := fun m => by
    dsimp only [tq]; push_cast; rfl
  have htq_mono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → (tq m₁ : ℝ) ≤ (tq m₂ : ℝ) := fun m₁ m₂ hm => by
    rw [htq_coe, htq_coe]; gcongr
  have htq_nonneg : ∀ m : ℕ, 0 ≤ (tq m : ℝ) := fun m => by
    rw [htq_coe]; linarith [show (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ n by positivity]
  have hHitAt_meas : ∀ m : ℕ, MeasurableSet (HitAtGrid B q n m) := fun m =>
    (measurableSet_hitIcc_closed hB_closed hB_ne (by rw [htq_coe]; linarith [show (0 : ℝ) ≤ (m : ℝ) / (2 : ℝ) ^ n by positivity])).compl.inter
      (measurableSet_hitIcc_closed hB_closed hB_ne (htq_mono m (m + 1) (Nat.le_succ m)))
  have hHitAt_stop : ∀ m : ℕ,
      stopMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' HitAtGrid B q n m = HitAtGrid B q n m := fun m => by
    ext f
    have hcoe : (((tq (m + 1) : ℝ).toNNReal : ℝ≥0) : ℝ) = (tq (m + 1) : ℝ) :=
      Real.coe_toNNReal _ (htq_nonneg (m + 1))
    simp only [HitAtGrid, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    refine and_congr (not_congr (exists_congr fun t => and_congr_right fun ht => ?_))
      (exists_congr fun t => and_congr_right fun ht => ?_)
    · rw [X_stopMap2_of_le _ f (by rw [hcoe]; exact ht.2.trans (htq_mono m (m + 1) (Nat.le_succ m)))]
    · rw [X_stopMap2_of_le _ f (by rw [hcoe]; exact ht.2)]
  have hHitAt_disj : ∀ m₁ m₂ : ℕ, m₁ ≠ m₂ → Disjoint (HitAtGrid B q n m₁) (HitAtGrid B q n m₂) := by
    intro m₁ m₂ hne
    wlog hlt : m₁ < m₂ generalizing m₁ m₂
    · exact (this m₂ m₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
    rw [Set.disjoint_left]
    rintro f ⟨_, ⟨t, ⟨ht1, ht2⟩, htB⟩⟩ ⟨hno, _⟩
    apply hno
    exact ⟨t, ⟨(by rw [htq_coe]; linarith [show (0 : ℝ) ≤ (m₁ : ℝ) / (2 : ℝ) ^ n by positivity] : (q : ℝ) ≤ (tq m₁ : ℝ)).trans ht1,
      ht2.trans (htq_mono (m₁ + 1) m₂ hlt)⟩, htB⟩
  set M_n : ℕ := Nat.ceil (((b : ℝ) - (q : ℝ)) * (2 : ℝ) ^ n) + 1
  have hcov := firstHitBad_subset_cover hB_closed hq0 hqb hε hNpos hρ_spec hρ_min h2n_le
  have hsum_disj : ∑ m ∈ Finset.range M_n, (P.prod P) (HitAtGrid B q n m) ≤ 1 := by
    rw [← measure_biUnion_finset (fun i _ j _ hij => hHitAt_disj i j hij) (fun m _ => hHitAt_meas m)]
    exact prob_le_one
  have hsum_union : (P.prod P) (⋃ m ∈ Finset.range M_n,
      (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ)) ≤
      (P.prod P) (FailScales N K ρ) := by
    calc (P.prod P) (⋃ m ∈ Finset.range M_n,
          (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ))
        ≤ ∑ m ∈ Finset.range M_n,
            (P.prod P) (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ) :=
          measure_biUnion_finset_le _ _
      _ = ∑ m ∈ Finset.range M_n, (P.prod P) (HitAtGrid B q n m) * (P.prod P) (FailScales N K ρ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← hHitAt_stop m,
            measure_stop_inter_shift hB ((tq (m + 1) : ℝ).toNNReal) (hHitAt_meas m)
              (measurableSet_failScales N K ρ),
            hHitAt_stop m]
      _ = (∑ m ∈ Finset.range M_n, (P.prod P) (HitAtGrid B q n m)) * (P.prod P) (FailScales N K ρ) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (P.prod P) (FailScales N K ρ) := mul_le_mul_left hsum_disj _
      _ = (P.prod P) (FailScales N K ρ) := one_mul _
  calc (P.prod P) (FirstHitBad B q b ε δ)
      ≤ (P.prod P) (OscBadRat q b γ₀ n ∪ ⋃ m ∈ Finset.range M_n,
          (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ)) :=
        measure_mono hcov
    _ ≤ (P.prod P) (OscBadRat q b γ₀ n) + (P.prod P) (⋃ m ∈ Finset.range M_n,
          (HitAtGrid B q n m ∩ shiftMap2 ((tq (m + 1) : ℝ).toNNReal) ⁻¹' FailScales N K ρ)) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := by exact add_le_add hOsc_n_lt.le (hsum_union.trans hFN_lt.le)
    _ = ENNReal.ofReal (2 * η) := by
        rw [← ENNReal.ofReal_add hη.le hη.le, two_mul]

/-! ### Joint measurability and Fubini decoupling for both forward and backward hits -/

private def B_of_sign (s : ℝ) (w : ℂ) (g₂ : Ω) (L : ℝ) : Set ℂ :=
  (fun v : ℂ => w + (s : ℂ) * v) '' T g₂ L

private lemma isClosed_B_of_sign (s : ℝ) (w : ℂ) (g₂ : Ω) (L : ℝ) :
    IsClosed (B_of_sign s w g₂ L) :=
  ((isCompact_Icc.image (continuous_X g₂)).image
    (continuous_const.add (continuous_const.mul continuous_id))).isClosed

private lemma measurable_X_uncurry : Measurable (fun p : Ω × ℝ => X p.1 p.2) := by
  let approx : ℕ → Ω × ℝ → ℂ := fun n p =>
    X p.1 ((Int.floor (p.2 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
  have hm_approx : ∀ n : ℕ, Measurable (approx n) := fun n => by
    intro U hU
    have heq : approx n ⁻¹' U = ⋃ k : ℤ,
        ({p : Ω × ℝ | Int.floor (p.2 * (2 : ℝ) ^ n) = k} ∩
          (fun p : Ω × ℝ => X p.1 ((k : ℝ) / (2 : ℝ) ^ n)) ⁻¹' U) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, approx]
      constructor
      · intro hp; exact ⟨Int.floor (p.2 * (2 : ℝ) ^ n), rfl, hp⟩
      · rintro ⟨k, rfl, hp⟩; exact hp
    rw [heq]
    refine MeasurableSet.iUnion fun k => ?_
    have hk_eq : {p : Ω × ℝ | Int.floor (p.2 * (2 : ℝ) ^ n) = k} =
        (fun p : Ω × ℝ => p.2 * (2 : ℝ) ^ n) ⁻¹' Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ico, Int.floor_eq_iff]
    rw [hk_eq]
    exact (measurableSet_Ico.preimage (measurable_snd.mul measurable_const)).inter
      (hU.preimage ((measurable_X_eval _).comp measurable_fst))
  have htend : ∀ p : Ω × ℝ, Filter.Tendsto (fun n => approx n p) Filter.atTop (𝓝 (X p.1 p.2)) := by
    intro ⟨f, t⟩
    have hseq : Filter.Tendsto (fun n : ℕ => (Int.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)
        Filter.atTop (𝓝 t) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun n : ℕ => ((1 : ℝ) / 2) ^ n) ?_ ?_
      · intro n
        have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        have h1 : (Int.floor (t * (2 : ℝ) ^ n) : ℝ) ≤ t * (2 : ℝ) ^ n := Int.floor_le _
        have h2 : t * (2 : ℝ) ^ n - 1 < (Int.floor (t * (2 : ℝ) ^ n) : ℝ) := by
          linarith [Int.lt_floor_add_one (t * (2 : ℝ) ^ n)]
        have h3 : (Int.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n ≤ t :=
          (div_le_iff₀ hpos).mpr h1
        have h4 : t - ((2 : ℝ) ^ n)⁻¹ < (Int.floor (t * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n := by
          rw [lt_div_iff₀ hpos, sub_mul, inv_mul_cancel₀ hpos.ne']; exact h2
        rw [Real.norm_eq_abs, one_div, inv_pow, abs_le]
        constructor <;> linarith
      · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact (continuous_X f).continuousAt.tendsto.comp hseq
  exact measurable_of_tendsto_metrizable hm_approx (tendsto_pi_nhds.mpr htend)

private lemma measurableSet_hitTriple (s : ℝ) {u v L : ℝ} (huv : u ≤ v) (hL : 0 ≤ L) :
    MeasurableSet {p : Ω × (ℂ × Ω) | ∃ t ∈ Set.Icc u v, X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L} := by
  let clamp₁ : ℚ → ℝ := fun r => min v (max u (r : ℝ))
  let clamp₂ : ℚ → ℝ := fun r => min L (max 0 (r : ℝ))
  have hc₁ : ∀ r : ℚ, clamp₁ r ∈ Set.Icc u v := fun r =>
    ⟨le_min huv (le_max_left u _), min_le_left v _⟩
  have hc₂ : ∀ r : ℚ, clamp₂ r ∈ Set.Icc 0 L := fun r =>
    ⟨le_min hL (le_max_left 0 _), min_le_left L _⟩
  have heq : {p : Ω × (ℂ × Ω) | ∃ t ∈ Set.Icc u v, X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L} =
      ⋂ n : ℕ, ⋃ r₁ : ℚ, ⋃ r₂ : ℚ,
        {p : Ω × (ℂ × Ω) |
          dist (X p.1 (clamp₁ r₁)) (p.2.1 + (s : ℂ) * X p.2.2 (clamp₂ r₂)) < (1 : ℝ) / (n + 1)} := by
    ext ⟨f₁, w, f₂⟩
    simp only [B_of_sign, T, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht, _, ⟨u₂, hu₂, rfl⟩, heq_x⟩ n
      have hpos : (0 : ℝ) < 1 / (2 * (n + 1 : ℝ)) := by positivity
      have hc_f1 := Metric.continuousAt_iff.mp ((continuous_X f₁).continuousAt (x := t)) _ hpos
      have hc_f2 := Metric.continuousAt_iff.mp
        (((continuous_const.add (continuous_const.mul (continuous_X f₂))) : Continuous (fun y : ℝ => w + (s : ℂ) * X f₂ y)).continuousAt (x := u₂))
        _ hpos
      rcases hc_f1 with ⟨δ₁, hδ₁, hb₁⟩
      rcases hc_f2 with ⟨δ₂, hδ₂, hb₂⟩
      rcases exists_rat_btwn (sub_lt_self t hδ₁) with ⟨r₁, hr1a, hr1b⟩
      rcases exists_rat_btwn (sub_lt_self u₂ hδ₂) with ⟨r₂, hr2a, hr2b⟩
      refine ⟨r₁, r₂, ?_⟩
      have hd1 : dist (X f₁ (clamp₁ r₁)) (X f₁ t) < 1 / (2 * (n + 1 : ℝ)) := by
        apply hb₁
        rw [Real.dist_eq, abs_lt]
        have ha : t - δ₁ < clamp₁ r₁ := lt_min (by linarith [ht.2]) (lt_max_of_lt_right hr1a)
        have hb : clamp₁ r₁ ≤ t := (min_le_right _ _).trans (max_le ht.1 hr1b.le)
        constructor <;> linarith
      have hd2 : dist (w + (s : ℂ) * X f₂ (clamp₂ r₂)) (w + (s : ℂ) * X f₂ u₂) < 1 / (2 * (n + 1 : ℝ)) := by
        apply hb₂
        rw [Real.dist_eq, abs_lt]
        have ha : u₂ - δ₂ < clamp₂ r₂ := lt_min (by linarith [hu₂.2]) (lt_max_of_lt_right hr2a)
        have hb : clamp₂ r₂ ≤ u₂ := (min_le_right _ _).trans (max_le hu₂.1 hr2b.le)
        constructor <;> linarith
      rw [heq_x] at hd2
      have htri := dist_triangle (X f₁ (clamp₁ r₁)) (X f₁ t) (w + (s : ℂ) * X f₂ (clamp₂ r₂))
      rw [dist_comm (X f₁ t)] at htri
      have hsum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
        field_simp; ring
      linarith
    · intro h
      have hcomp : IsCompact (Set.Icc u v ×ˢ Set.Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
      let φ : ℝ × ℝ → ℝ := fun q => dist (X f₁ q.1) (w + (s : ℂ) * X f₂ q.2)
      have hφ_cont : Continuous φ :=
        ((continuous_X f₁).comp continuous_fst).dist
          (continuous_const.add (continuous_const.mul ((continuous_X f₂).comp continuous_snd)))
      obtain ⟨⟨t₀, u₀⟩, ⟨ht₀, hu₀⟩, hmin⟩ :=
        hcomp.exists_isMinOn ⟨(u, 0), ⟨le_rfl, huv⟩, ⟨le_rfl, hL⟩⟩ hφ_cont.continuousOn
      have h0 : φ (t₀, u₀) = 0 := by
        apply le_antisymm _ dist_nonneg
        by_contra hpos; push Not at hpos
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        obtain ⟨r₁, r₂, hr⟩ := h n
        have hle : φ (t₀, u₀) ≤ φ (clamp₁ r₁, clamp₂ r₂) :=
          hmin (show (clamp₁ r₁, clamp₂ r₂) ∈ Set.Icc u v ×ˢ Set.Icc 0 L from ⟨hc₁ r₁, hc₂ r₂⟩)
        dsimp only [φ] at hle
        linarith
      exact ⟨t₀, ht₀, X f₂ u₀, ⟨u₀, hu₀, rfl⟩, (dist_eq_zero.mp h0).symm⟩
  rw [heq]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun r₁ => MeasurableSet.iUnion fun r₂ => ?_
  have hm : Measurable (fun p : Ω × (ℂ × Ω) =>
      dist (X p.1 (clamp₁ r₁)) (p.2.1 + (s : ℂ) * X p.2.2 (clamp₂ r₂))) :=
    ((measurable_X_eval _).comp measurable_fst).dist
      ((measurable_fst.comp measurable_snd).add
        (measurable_const.mul ((measurable_X_eval _).comp (measurable_snd.comp measurable_snd))))
  exact measurableSet_lt hm measurable_const

private def BadTriple (s : ℝ) (q' b' : ℚ) (L ε δ : ℝ) : Set (Ω × (ℂ × Ω)) :=
  {p | X p.1 (q' : ℝ) ∉ B_of_sign s p.2.1 p.2.2 L ∧
    (∃ t ∈ Set.Icc (q' : ℝ) ((b' : ℝ) - ε), X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L) ∧
    ¬ HasRationalCorridor p.1
        (sInf {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L}) (b' : ℝ)
        (X p.1 (sInf {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L})) δ}

private lemma measurableSet_BadTriple (s : ℝ) {q' b' : ℚ} {L ε δ : ℝ}
    (hq'b' : (q' : ℝ) + ε ≤ (b' : ℝ)) (hε : 0 < ε) (hL : 0 ≤ L) :
    MeasurableSet (BadTriple s q' b' L ε δ) := by
  classical
  have hqb : (q' : ℝ) ≤ (b' : ℝ) := by linarith
  set HitFull : Set (Ω × (ℂ × Ω)) :=
    {p | ∃ t ∈ Set.Icc (q' : ℝ) (b' : ℝ), X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L}
  have hmHitFull : MeasurableSet HitFull := measurableSet_hitTriple s hqb hL
  set HitEps : Set (Ω × (ℂ × Ω)) :=
    {p | ∃ t ∈ Set.Icc (q' : ℝ) ((b' : ℝ) - ε), X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L}
  have hmHitEps : MeasurableSet HitEps := measurableSet_hitTriple s (by linarith) hL
  have hmNotQ : MeasurableSet {p : Ω × (ℂ × Ω) | X p.1 (q' : ℝ) ∉ B_of_sign s p.2.1 p.2.2 L} := by
    have heq : {p : Ω × (ℂ × Ω) | X p.1 (q' : ℝ) ∈ B_of_sign s p.2.1 p.2.2 L} =
        {p : Ω × (ℂ × Ω) | ∃ t ∈ Set.Icc (q' : ℝ) (q' : ℝ), X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L} := by
      ext p; simp
    have hcomp : {p : Ω × (ℂ × Ω) | X p.1 (q' : ℝ) ∉ B_of_sign s p.2.1 p.2.2 L} =
        {p : Ω × (ℂ × Ω) | X p.1 (q' : ℝ) ∈ B_of_sign s p.2.1 p.2.2 L}ᶜ := rfl
    rw [hcomp, heq]
    exact (measurableSet_hitTriple s le_rfl hL).compl
  let τ' : Ω × (ℂ × Ω) → ℝ := fun p =>
    if p ∈ HitFull then sInf {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L}
    else (b' : ℝ) + 1
  have hm_τ' : Measurable τ' := by
    refine measurable_of_Iic fun y => ?_
    have hpre : τ' ⁻¹' Set.Iic y =
        (if y < (q' : ℝ) then ∅
         else if y < (b' : ℝ) then {p | ∃ t ∈ Set.Icc (q' : ℝ) y, X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L}
         else if y < (b' : ℝ) + 1 then HitFull
         else Set.univ) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_Iic, τ']
      by_cases h1 : y < (q' : ℝ)
      · rw [ite_eq_left h1]
        simp only [Set.mem_empty_iff_false, iff_false, not_le]
        by_cases hp : p ∈ HitFull
        · rw [ite_eq_left hp]
          exact lt_of_lt_of_le h1 (le_csInf hp fun t ht => ht.1.1)
        · rw [ite_eq_right hp]; linarith
      · rw [ite_eq_right h1]
        have hyq : (q' : ℝ) ≤ y := le_of_not_gt h1
        by_cases h2 : y < (b' : ℝ)
        · rw [ite_eq_left h2]
          constructor
          · intro hle
            by_cases hp : p ∈ HitFull
            · rw [ite_eq_left hp] at hle
              have hcl : IsClosed {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 t ∈ B_of_sign s p.2.1 p.2.2 L} :=
                isClosed_Icc.inter ((isClosed_B_of_sign s p.2.1 p.2.2 L).preimage (continuous_X p.1))
              have hmem := hcl.csInf_mem hp ⟨(q' : ℝ), fun t ht => ht.1.1⟩
              exact ⟨_, ⟨hmem.1.1, hle⟩, hmem.2⟩
            · rw [ite_eq_right hp] at hle; linarith
          · rintro ⟨t, ⟨ht1, ht2⟩, htB⟩
            have hp : p ∈ HitFull := ⟨t, ⟨ht1, ht2.trans h2.le⟩, htB⟩
            rw [ite_eq_left hp]
            exact (csInf_le (s := {u ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 u ∈ B_of_sign s p.2.1 p.2.2 L})
              ⟨(q' : ℝ), fun u hu => hu.1.1⟩ ⟨⟨ht1, ht2.trans h2.le⟩, htB⟩).trans ht2
        · rw [ite_eq_right h2]
          have hby : (b' : ℝ) ≤ y := le_of_not_gt h2
          by_cases h3 : y < (b' : ℝ) + 1
          · rw [ite_eq_left h3]
            constructor
            · intro hle
              by_cases hp : p ∈ HitFull
              · exact hp
              · rw [ite_eq_right hp] at hle; linarith
            · intro hp
              rw [ite_eq_left hp]
              rcases hp with ⟨t, ⟨ht1, ht2⟩, htB⟩
              exact (csInf_le (s := {u ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 u ∈ B_of_sign s p.2.1 p.2.2 L})
                ⟨(q' : ℝ), fun u hu => hu.1.1⟩ ⟨⟨ht1, ht2⟩, htB⟩).trans (ht2.trans hby)
          · rw [ite_eq_right h3]
            simp only [Set.mem_univ, iff_true]
            have hby1 : (b' : ℝ) + 1 ≤ y := le_of_not_gt h3
            by_cases hp : p ∈ HitFull
            · rw [ite_eq_left hp]
              rcases hp with ⟨t, ⟨ht1, ht2⟩, htB⟩
              exact (csInf_le (s := {u ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X p.1 u ∈ B_of_sign s p.2.1 p.2.2 L})
                ⟨(q' : ℝ), fun u hu => hu.1.1⟩ ⟨⟨ht1, ht2⟩, htB⟩).trans (ht2.trans (by linarith))
            · rw [ite_eq_right hp]; exact hby1
    rw [hpre]
    split_ifs with h1 h2 h3
    · exact MeasurableSet.empty
    · exact measurableSet_hitTriple s (le_of_not_gt h1) hL
    · exact hmHitFull
    · exact MeasurableSet.univ
  have hm_Xτ' : Measurable (fun p : Ω × (ℂ × Ω) => X p.1 (τ' p)) :=
    measurable_X_uncurry.comp (measurable_fst.prodMk hm_τ')
  have hm_corr : MeasurableSet {p : Ω × (ℂ × Ω) |
      HasRationalCorridor p.1 (τ' p) (b' : ℝ) (X p.1 (τ' p)) δ} := by
    have heq : {p : Ω × (ℂ × Ω) | HasRationalCorridor p.1 (τ' p) (b' : ℝ) (X p.1 (τ' p)) δ} =
        ⋃ t₀ : ℚ, ⋃ ρ : ℚ,
          ⋃ (_ : (0 : ℝ) < (ρ : ℝ) ∧ 15 * (ρ : ℝ) < δ ∧ (t₀ : ℝ) + (ρ : ℝ) ^ 2 ≤ (b' : ℝ)),
          ({p | τ' p ≤ (t₀ : ℝ)} ∩
            ⋂ r : ℚ, ⋂ (_ : (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1),
              {p | ‖(X p.1 ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X p.1 (τ' p)) / (ρ : ℂ) -
                targetLoop (r : ℝ)‖ ≤ 3 / 8}) := by
      ext p
      simp only [HasRationalCorridor, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨t₀, ρ, h1, h2, h3, h4, h5⟩
        exact ⟨t₀, ρ, ⟨h1, h2, h4⟩, h3, fun r ⟨hr0, hr1⟩ => h5 r hr0 hr1⟩
      · rintro ⟨t₀, ρ, ⟨h1, h2, h4⟩, h3, h5⟩
        exact ⟨t₀, ρ, h1, h2, h3, h4, fun r hr0 hr1 => h5 r ⟨hr0, hr1⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun t₀ => MeasurableSet.iUnion fun ρ =>
      MeasurableSet.iUnion fun _ => (measurableSet_le hm_τ' measurable_const).inter
        (MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ => ?_)
    have hm : Measurable (fun p : Ω × (ℂ × Ω) =>
        ‖(X p.1 ((t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2) - X p.1 (τ' p)) / (ρ : ℂ) -
          targetLoop (r : ℝ)‖) :=
      (((((measurable_X_eval _).comp measurable_fst).sub hm_Xτ').div_const _).sub measurable_const).norm
    exact measurableSet_le hm measurable_const
  have hBad_eq : BadTriple s q' b' L ε δ =
      {p | X p.1 (q' : ℝ) ∉ B_of_sign s p.2.1 p.2.2 L} ∩ HitEps ∩
        {p | HasRationalCorridor p.1 (τ' p) (b' : ℝ) (X p.1 (τ' p)) δ}ᶜ := by
    ext p
    simp only [BadTriple, HitEps, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have hp : p ∈ HitFull := by
        rcases h2 with ⟨t, ⟨ht1, ht2⟩, htB⟩
        exact ⟨t, ⟨ht1, by linarith⟩, htB⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      simpa [τ', ite_eq_left hp] using h3
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hp : p ∈ HitFull := by
        rcases h2 with ⟨t, ⟨ht1, ht2⟩, htB⟩
        exact ⟨t, ⟨ht1, by linarith⟩, htB⟩
      refine ⟨h1, h2, ?_⟩
      simpa [τ', ite_eq_left hp] using h3
  rw [hBad_eq]
  exact (hmNotQ.inter hmHitEps).inter hm_corr.compl

private lemma measure_prod_BadTriple_eq_zero {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (s : ℝ) {tb : ℝ≥0} {q' b' : ℚ} {L ε δ : ℝ}
    (hq'0 : (0 : ℝ) ≤ (q' : ℝ)) (hq'b' : (q' : ℝ) + ε ≤ (b' : ℝ))
    (hb'tb : (b' : ℝ) ≤ (tb : ℝ)) (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 ≤ L) :
    (((P.prod P).map (stopMap2 tb)).prod ((volume : Measure ℂ).prod (P.prod P)))
      (BadTriple s q' b' L ε δ) = 0 := by
  let μ := P.prod P
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 tb)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 tb)
      (measurable_stopMap2 tb).aemeasurable).mpr inferInstance
  have hmBad : MeasurableSet (BadTriple s q' b' L ε δ) :=
    measurableSet_BadTriple s hq'b' hε hL
  rw [Measure.prod_apply_symm hmBad]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hmBad)).mpr ?_
  refine Filter.Eventually.of_forall fun ⟨w, g₂⟩ => ?_
  dsimp only [Pi.zero_apply]
  have hslice_meas : MeasurableSet ((fun g₁ : Ω => (g₁, (w, g₂))) ⁻¹' BadTriple s q' b' L ε δ) :=
    hmBad.preimage (measurable_id.prodMk measurable_const)
  rw [Measure.map_apply (measurable_stopMap2 tb) hslice_meas]
  have hsub : stopMap2 tb ⁻¹' ((fun g₁ : Ω => (g₁, (w, g₂))) ⁻¹' BadTriple s q' b' L ε δ) ⊆
      FirstHitBad (B_of_sign s w g₂ L) q' b' ε δ := by
    intro f hf
    simp only [Set.mem_preimage, BadTriple, Set.mem_ofPred_eq] at hf
    rcases hf with ⟨h1, ⟨t_wit, ht_wit, ht_witB⟩, hno⟩
    have hEqX : ∀ t : ℝ, t ≤ (b' : ℝ) → X (stopMap2 tb f) t = X f t := fun t ht =>
      X_stopMap2_of_le tb f (ht.trans hb'tb)
    have hSet_eq : {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X (stopMap2 tb f) t ∈ B_of_sign s w g₂ L} =
        {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X f t ∈ B_of_sign s w g₂ L} := by
      ext t; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun ht => by rw [hEqX t ht.2]
    refine ⟨?_, ⟨t_wit, ht_wit, ?_⟩, ?_⟩
    · rwa [hEqX (q' : ℝ) (by linarith)] at h1
    · rwa [hEqX t_wit (by linarith [ht_wit.2])] at ht_witB
    · intro hcorr
      apply hno
      rw [hSet_eq]
      have hτ_le : sInf {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X f t ∈ B_of_sign s w g₂ L} ≤ (b' : ℝ) := by
        set S0 : Set ℝ := {t ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X f t ∈ B_of_sign s w g₂ L}
        have hne : S0.Nonempty :=
          ⟨t_wit, ⟨ht_wit.1, by linarith [ht_wit.2]⟩, by rwa [hEqX t_wit (by linarith [ht_wit.2])] at ht_witB⟩
        exact (csInf_le (s := S0) ⟨(q' : ℝ), fun u hu => hu.1.1⟩ hne.some_mem).trans hne.some_mem.1.2
      rw [hEqX _ hτ_le]
      rcases hcorr with ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, hrat⟩
      refine ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, fun r hr0 hr1 => ?_⟩
      have htr_le : (t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (b' : ℝ) := by
        have : (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith only [hr1, sq_nonneg (ρ : ℝ)]
        linarith
      rw [hEqX _ htr_le]
      exact hrat r hr0 hr1
  exact measure_mono_null hsub
    (measure_firstHitBad_eq_zero hB (isClosed_B_of_sign s w g₂ L) hq'0 (by linarith) hε hδ)

private lemma stop_revFull_stop (tb : ℝ≥0) (f : Ω) :
    stopMap2 tb (revFull2 tb (stopMap2 tb f)) = stopMap2 tb (revFull2 tb f) := by
  have h1d : ∀ x : F, stopMap tb (revFull tb (stopMap tb x)) = stopMap tb (revFull tb x) := fun x => by
    ext t
    simp only [stopMap, revFull, ContinuousMap.coe_mk]
    have h1 : max (min t tb) tb = tb := max_eq_right (min_le_right t tb)
    have h2 : min (tb - min t tb) tb = tb - min t tb := min_eq_left tsub_le_self
    rw [h1, min_self, h2]
  exact Prod.ext (h1d f.1) (h1d f.2)

private lemma ae_forward_hit_corridor {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {q b c d : ℚ} (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hqb : (q : ℝ) < (b : ℝ))
    (hbc : (b : ℝ) < (c : ℝ)) (hcd : (c : ℝ) ≤ (d : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hqε : (q : ℝ) + ε ≤ (b : ℝ)) :
    ∀ᵐ f ∂(P.prod P), f ∉ FirstHitBad (X f '' Set.Icc (c : ℝ) (d : ℝ)) q b ε δ := by
  let μ := P.prod P
  set tb : ℝ≥0 := (b : ℝ).toNNReal
  set tc : ℝ≥0 := (c : ℝ).toNNReal
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := hq0.trans hqb.le
  have htb_coe : (tb : ℝ) = (b : ℝ) := Real.coe_toNNReal _ hb0
  have htc_coe : (tc : ℝ) = (c : ℝ) := Real.coe_toNNReal _ (hb0.trans hbc.le)
  have htb_lt_tc : tb < tc := by rw [← NNReal.coe_lt_coe, htb_coe, htc_coe]; exact hbc
  have hne : tc - tb ≠ 0 := ne_of_gt (tsub_pos_of_lt htb_lt_tc)
  let ShiftBad : Set (Ω × (ℂ × Ω)) :=
    (fun p : Ω × (ℂ × Ω) => (p.1, (X p.1 (b : ℝ) + p.2.1, p.2.2))) ⁻¹'
      BadTriple 1 q b ((d : ℝ) - (c : ℝ)) ε δ
  have hmShift : MeasurableSet ShiftBad :=
    (measurableSet_BadTriple 1 hqε hε (sub_nonneg.mpr hcd)).preimage
      (measurable_fst.prodMk ((((measurable_X_eval (b : ℝ)).comp measurable_fst).add
        (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 tb)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 tb)
      (measurable_stopMap2 tb).aemeasurable).mpr inferInstance
  have hvol_zero : ((μ.map (stopMap2 tb)).prod ((volume : Measure ℂ).prod μ)) ShiftBad = 0 := by
    have h0 := measure_prod_BadTriple_eq_zero hB 1 (tb := tb) hq0 hqε (by rw [htb_coe]) hε hδ
      (sub_nonneg.mpr hcd)
    have hmeas_bad := measurableSet_BadTriple 1 (δ := δ) hqε hε (sub_nonneg.mpr hcd)
    rw [Measure.prod_apply hmShift]
    rw [Measure.prod_apply hmeas_bad] at h0
    have hsec_eq : ∀ g₁ : Ω,
        ((volume : Measure ℂ).prod μ) (Prod.mk g₁ ⁻¹' ShiftBad) =
        ((volume : Measure ℂ).prod μ) (Prod.mk g₁ ⁻¹' BadTriple 1 q b ((d : ℝ) - (c : ℝ)) ε δ) := by
      intro g₁
      let T_shift : ℂ × Ω → ℂ × Ω := Prod.map (fun z : ℂ => X g₁ (b : ℝ) + z) id
      have hmp : MeasurePreserving T_shift ((volume : Measure ℂ).prod μ) ((volume : Measure ℂ).prod μ) :=
        (measurePreserving_add_left (volume : Measure ℂ) (X g₁ (b : ℝ))).prod (MeasurePreserving.id μ)
      have hsec_meas : MeasurableSet (Prod.mk g₁ ⁻¹' BadTriple 1 q b ((d : ℝ) - (c : ℝ)) ε δ) :=
        hmeas_bad.preimage (measurable_const.prodMk measurable_id)
      have hpre : Prod.mk g₁ ⁻¹' ShiftBad =
          T_shift ⁻¹' (Prod.mk g₁ ⁻¹' BadTriple 1 q b ((d : ℝ) - (c : ℝ)) ε δ) := rfl
      rw [hpre, hmp.measure_preimage hsec_meas.nullMeasurableSet]
    simp_rw [hsec_eq]
    exact h0
  have hac : ((μ.map (stopMap2 tb)).prod ((gauss2D (tc - tb)).prod μ)) ≪
      ((μ.map (stopMap2 tb)).prod ((volume : Measure ℂ).prod μ)) :=
    Measure.AbsolutelyContinuous.rfl.prod
      ((gauss2D_ac_volume hne).prod Measure.AbsolutelyContinuous.rfl)
  have hgauss_zero : ((μ.map (stopMap2 tb)).prod ((gauss2D (tc - tb)).prod μ)) ShiftBad = 0 :=
    hac hvol_zero
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 tb f, (X f (tc : ℝ) - X f (tb : ℝ), shiftMap2 tc f))
  have hmΦ : Measurable Φ :=
    (measurable_stopMap2 tb).prodMk
      (((measurable_X_eval _).sub (measurable_X_eval _)).prodMk (measurable_shiftMap2 tc))
  have hΦ_zero : μ (Φ ⁻¹' ShiftBad) = 0 := by
    rw [← Measure.map_apply hmΦ hmShift, map_triple_2d_general hB htb_lt_tc.le]
    exact hgauss_zero
  have hsub : {f : Ω | f ∈ FirstHitBad (X f '' Set.Icc (c : ℝ) (d : ℝ)) q b ε δ} ⊆ Φ ⁻¹' ShiftBad := by
    intro f hf
    have hB_eq : B_of_sign 1 (X (stopMap2 tb f) (b : ℝ) + (X f (tc : ℝ) - X f (tb : ℝ)))
        (shiftMap2 tc f) ((d : ℝ) - (c : ℝ)) = X f '' Set.Icc (c : ℝ) (d : ℝ) := by
      rw [X_stopMap2_of_le tb f (by rw [htb_coe]), htb_coe, htc_coe]
      ext z
      simp only [B_of_sign, T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨_, ⟨u, ⟨hu0, hud⟩, rfl⟩, rfl⟩
        refine ⟨(c : ℝ) + u, ⟨by linarith, by linarith⟩, ?_⟩
        rw [X_shiftMap2 tc f hu0, htc_coe]
        push_cast; ring
      · rintro ⟨u, ⟨huc, hud⟩, rfl⟩
        refine ⟨X (shiftMap2 tc f) (u - (c : ℝ)),
          ⟨u - (c : ℝ), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [X_shiftMap2 tc f (by linarith), htc_coe, show (c : ℝ) + (u - (c : ℝ)) = u by ring]
        push_cast; ring
    show (stopMap2 tb f, (X (stopMap2 tb f) (b : ℝ) + (X f (tc : ℝ) - X f (tb : ℝ)), shiftMap2 tc f)) ∈
      BadTriple 1 q b ((d : ℝ) - (c : ℝ)) ε δ
    simp only [BadTriple, Set.mem_ofPred_eq, hB_eq]
    rcases hf with ⟨h1, ⟨t_wit, ht_wit, ht_witB⟩, hno⟩
    have hEqX : ∀ t : ℝ, t ≤ (b : ℝ) → X (stopMap2 tb f) t = X f t := fun t ht =>
      X_stopMap2_of_le tb f (by rw [htb_coe]; exact ht)
    have hSet_eq : {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X (stopMap2 tb f) t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)} =
        {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)} := by
      ext t; simp only [Set.mem_ofPred_eq]
      exact and_congr_right fun ht => by rw [hEqX t ht.2]
    refine ⟨by rwa [hEqX (q : ℝ) hqb.le], ⟨t_wit, ht_wit, by rwa [hEqX t_wit (by linarith [ht_wit.2])]⟩, ?_⟩
    rw [hSet_eq]
    have hτ_le : sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)} ≤ (b : ℝ) :=
      (csInf_le (s := {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)})
        ⟨(q : ℝ), fun u hu => hu.1.1⟩ ⟨⟨ht_wit.1, by linarith [ht_wit.2]⟩, ht_witB⟩).trans
        (by linarith [ht_wit.2])
    rw [hEqX _ hτ_le]
    intro hcorr
    apply hno
    rcases hcorr with ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, hrat⟩
    refine ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, fun r hr0 hr1 => ?_⟩
    have htr_le : (t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (b : ℝ) := by
      have : (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith only [hr1, sq_nonneg (ρ : ℝ)]
      linarith
    have hr := hrat r hr0 hr1
    rwa [hEqX _ htr_le] at hr
  rw [ae_iff]
  have hcompl : {f : Ω | ¬ f ∉ FirstHitBad (X f '' Set.Icc (c : ℝ) (d : ℝ)) q b ε δ} =
      {f : Ω | f ∈ FirstHitBad (X f '' Set.Icc (c : ℝ) (d : ℝ)) q b ε δ} := by
    ext f; simp only [Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact measure_mono_null hsub hΦ_zero

private lemma ae_backward_hit_corridor {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a q b c d : ℚ} (ha0 : (0 : ℝ) ≤ (a : ℝ)) (haq : (a : ℝ) < (q : ℝ))
    (hqb : (q : ℝ) < (b : ℝ)) (hbc : (b : ℝ) < (c : ℝ)) (hcd : (c : ℝ) ≤ (d : ℝ))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (haε : (a : ℝ) + ε ≤ (q : ℝ)) :
    ∀ᵐ f ∂(P.prod P),
      let B := X f '' Set.Icc (c : ℝ) (d : ℝ)
      ¬ (X f (q : ℝ) ∉ B ∧
        (∃ t ∈ Set.Icc ((a : ℝ) + ε) (q : ℝ), X f t ∈ B) ∧
        ¬ HasRationalCorridor (revFull2 (b : ℝ).toNNReal f)
            ((b : ℝ) - sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B}) ((b : ℝ) - (a : ℝ))
            (X f (b : ℝ) - X f (sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B})) δ) := by
  let μ := P.prod P
  set tb : ℝ≥0 := (b : ℝ).toNNReal
  set tc : ℝ≥0 := (c : ℝ).toNNReal
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := ha0.trans (haq.trans hqb).le
  have htb_coe : (tb : ℝ) = (b : ℝ) := Real.coe_toNNReal _ hb0
  have htc_coe : (tc : ℝ) = (c : ℝ) := Real.coe_toNNReal _ (hb0.trans hbc.le)
  have htb_lt_tc : tb < tc := by rw [← NNReal.coe_lt_coe, htb_coe, htc_coe]; exact hbc
  have hne : tc - tb ≠ 0 := ne_of_gt (tsub_pos_of_lt htb_lt_tc)
  set q' : ℚ := b - q
  set b' : ℚ := b - a
  have hq'0 : (0 : ℝ) ≤ (q' : ℝ) := by dsimp only [q']; push_cast; linarith
  have hq'b' : (q' : ℝ) + ε ≤ (b' : ℝ) := by dsimp only [q', b']; push_cast; linarith
  have hb'tb : (b' : ℝ) ≤ (tb : ℝ) := by dsimp only [b']; push_cast; rw [htb_coe]; linarith
  have hP1 : IsProbabilityMeasure (μ.map (stopMap2 tb)) :=
    (Measure.isProbabilityMeasure_map_iff (f := stopMap2 tb)
      (measurable_stopMap2 tb).aemeasurable).mpr inferInstance
  have hvol_zero := measure_prod_BadTriple_eq_zero hB (-1) (tb := tb) hq'0 hq'b' hb'tb hε hδ
    (sub_nonneg.mpr hcd)
  let ν_neg : Measure ℂ := (gauss2D (tc - tb)).map (fun z : ℂ => -z)
  have hν_ac : ν_neg ≪ (volume : Measure ℂ) := by
    have h1 := (gauss2D_ac_volume hne).map measurable_neg
    rwa [(Measure.measurePreserving_neg (volume : Measure ℂ)).map_eq] at h1
  have hac : ((μ.map (stopMap2 tb)).prod (ν_neg.prod μ)) ≪
      ((μ.map (stopMap2 tb)).prod ((volume : Measure ℂ).prod μ)) :=
    Measure.AbsolutelyContinuous.rfl.prod (hν_ac.prod Measure.AbsolutelyContinuous.rfl)
  have hneg_zero : ((μ.map (stopMap2 tb)).prod (ν_neg.prod μ))
      (BadTriple (-1) q' b' ((d : ℝ) - (c : ℝ)) ε δ) = 0 := hac hvol_zero
  let Φ : Ω → Ω × (ℂ × Ω) := fun f => (stopMap2 tb f, (X f (tc : ℝ) - X f (tb : ℝ), shiftMap2 tc f))
  have hmΦ : Measurable Φ :=
    (measurable_stopMap2 tb).prodMk
      (((measurable_X_eval _).sub (measurable_X_eval _)).prodMk (measurable_shiftMap2 tc))
  let G : Ω × (ℂ × Ω) → Ω × (ℂ × Ω) :=
    Prod.map (stopMap2 tb ∘ revFull2 tb) (Prod.map (fun z : ℂ => -z) id)
  have hmG : Measurable G :=
    ((measurable_stopMap2 tb).comp (measurable_revFull2 tb)).prodMap
      (measurable_neg.prodMap measurable_id)
  have hmap_G : μ.map (G ∘ Φ) = (μ.map (stopMap2 tb)).prod (ν_neg.prod μ) := by
    rw [← Measure.map_map hmG hmΦ, map_triple_2d_general hB htb_lt_tc.le]
    have h1 : ((μ.map (stopMap2 tb)).prod ((gauss2D (tc - tb)).prod μ)).map G =
        ((μ.map (stopMap2 tb)).map (stopMap2 tb ∘ revFull2 tb)).prod
          (((gauss2D (tc - tb)).prod μ).map (Prod.map (fun z : ℂ => -z) id)) :=
      (Measure.map_prod_map _ _ ((measurable_stopMap2 tb).comp (measurable_revFull2 tb))
        (measurable_neg.prodMap measurable_id)).symm
    rw [h1]
    have h2 : (μ.map (stopMap2 tb)).map (stopMap2 tb ∘ revFull2 tb) = μ.map (stopMap2 tb) := by
      rw [Measure.map_map ((measurable_stopMap2 tb).comp (measurable_revFull2 tb)) (measurable_stopMap2 tb)]
      have hcomp : (stopMap2 tb ∘ revFull2 tb) ∘ stopMap2 tb = stopMap2 tb ∘ revFull2 tb := by
        ext f : 1; exact stop_revFull_stop tb f
      rw [hcomp, ← Measure.map_map (measurable_stopMap2 tb) (measurable_revFull2 tb),
        (measurePreserving_revFull2 hB tb).map_eq]
    have h3 : ((gauss2D (tc - tb)).prod μ).map (Prod.map (fun z : ℂ => -z) id) = ν_neg.prod μ := by
      rw [← Measure.map_prod_map _ _ measurable_neg measurable_id, Measure.map_id]
    rw [h2, h3]
  have hmBad := measurableSet_BadTriple (-1) (δ := δ) hq'b' hε (sub_nonneg.mpr hcd)
  have hGΦ_zero : μ ((G ∘ Φ) ⁻¹' BadTriple (-1) q' b' ((d : ℝ) - (c : ℝ)) ε δ) = 0 := by
    rw [← Measure.map_apply (hmG.comp hmΦ) hmBad, hmap_G]
    exact hneg_zero
  set BackBad : Set Ω := {f : Ω |
    let B := X f '' Set.Icc (c : ℝ) (d : ℝ)
    X f (q : ℝ) ∉ B ∧
    (∃ t ∈ Set.Icc ((a : ℝ) + ε) (q : ℝ), X f t ∈ B) ∧
    ¬ HasRationalCorridor (revFull2 tb f)
        ((b : ℝ) - sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B}) ((b : ℝ) - (a : ℝ))
        (X f (b : ℝ) - X f (sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B})) δ}
  have hsub : BackBad ⊆ (G ∘ Φ) ⁻¹' BadTriple (-1) q' b' ((d : ℝ) - (c : ℝ)) ε δ := by
    intro f ⟨hq_notB, ⟨t_wit, ht_wit, ht_witB⟩, hno⟩
    have hGF : (G ∘ Φ) f = (stopMap2 tb (revFull2 tb f), (-(X f (tc : ℝ) - X f (tb : ℝ)), shiftMap2 tc f)) := by
      simp only [Function.comp_apply, G, Φ, Prod.map_apply, id_eq]
      exact Prod.ext (stop_revFull_stop tb f) rfl
    rw [Set.mem_preimage, hGF]
    set B' := B_of_sign (-1) (-(X f (tc : ℝ) - X f (tb : ℝ))) (shiftMap2 tc f) ((d : ℝ) - (c : ℝ))
    have hmem_iff : ∀ t : ℝ, 0 ≤ t → t ≤ (b : ℝ) →
        (X (stopMap2 tb (revFull2 tb f)) t ∈ B' ↔ X f ((b : ℝ) - t) ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)) := by
      intro t ht0 htb_le
      rw [X_stopMap2_of_le tb _ (by rw [htb_coe]; exact htb_le),
        X_revFull2_of_le tb f ht0 (by rw [htb_coe]; exact htb_le), htb_coe]
      simp only [B', B_of_sign, T, Set.mem_image, Set.mem_Icc]
      constructor
      · rintro ⟨_, ⟨u, ⟨hu0, hud⟩, rfl⟩, heq⟩
        refine ⟨(c : ℝ) + u, ⟨by linarith, by linarith⟩, ?_⟩
        rw [X_shiftMap2 tc f hu0, htc_coe, htb_coe] at heq
        push_cast at heq; linear_combination -heq
      · rintro ⟨u, ⟨huc, hud⟩, heq⟩
        refine ⟨X (shiftMap2 tc f) (u - (c : ℝ)), ⟨u - (c : ℝ), ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
        rw [X_shiftMap2 tc f (by linarith), htc_coe, htb_coe, show (c : ℝ) + (u - (c : ℝ)) = u by ring]
        push_cast; linear_combination -heq
    set S_back : Set ℝ := {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)}
    set S_fwd : Set ℝ := {u ∈ Set.Icc (q' : ℝ) (b' : ℝ) | X (stopMap2 tb (revFull2 tb f)) u ∈ B'}
    have hS_iff : ∀ u : ℝ, u ∈ S_fwd ↔ (b : ℝ) - u ∈ S_back := fun u => by
      simp only [S_fwd, S_back, Set.mem_ofPred_eq, Set.mem_Icc]
      have hq'_coe : (q' : ℝ) = (b : ℝ) - (q : ℝ) := by dsimp [q']; push_cast; ring
      have hb'_coe : (b' : ℝ) = (b : ℝ) - (a : ℝ) := by dsimp [b']; push_cast; ring
      rw [hq'_coe, hb'_coe]
      constructor
      · rintro ⟨⟨h1, h2⟩, hB'⟩
        have hmem := (hmem_iff u (by linarith) (by linarith)).mp hB'
        exact ⟨⟨by linarith, by linarith⟩, hmem⟩
      · rintro ⟨⟨h1, h2⟩, hB_in⟩
        have hmem := (hmem_iff u (by linarith) (by linarith)).mpr hB_in
        exact ⟨⟨by linarith, by linarith⟩, hmem⟩
    have hSback_ne : S_back.Nonempty := ⟨t_wit, ⟨by linarith [ht_wit.1], ht_wit.2⟩, ht_witB⟩
    have hSfwd_ne : S_fwd.Nonempty := ⟨(b : ℝ) - t_wit, (hS_iff _).mpr ⟨⟨by linarith [ht_wit.1], by linarith [ht_wit.2]⟩, by simpa using ht_witB⟩⟩
    have hSback_bdd : BddAbove S_back := ⟨(q : ℝ), fun t ht => ht.1.2⟩
    have hSfwd_bdd : BddBelow S_fwd := ⟨(q' : ℝ), fun u hu => hu.1.1⟩
    have hinf_eq : sInf S_fwd = (b : ℝ) - sSup S_back := by
      apply le_antisymm
      · have hle : ∀ t ∈ S_back, sInf S_fwd ≤ (b : ℝ) - t := fun t ht =>
          csInf_le hSfwd_bdd ((hS_iff ((b : ℝ) - t)).mpr (by simpa using ht))
        have hle' : ∀ t ∈ S_back, t ≤ (b : ℝ) - sInf S_fwd := fun t ht => by linarith [hle t ht]
        linarith [csSup_le hSback_ne hle']
      · refine le_csInf hSfwd_ne fun u hu => ?_
        have hle := le_csSup hSback_bdd ((hS_iff u).mp hu)
        linarith
    have hq'_coe : (q' : ℝ) = (b : ℝ) - (q : ℝ) := by dsimp [q']; push_cast; ring
    have hb'_coe : (b' : ℝ) = (b : ℝ) - (a : ℝ) := by dsimp [b']; push_cast; ring
    refine ⟨?_, ⟨(b : ℝ) - t_wit, ⟨by rw [hq'_coe]; linarith [ht_wit.2], by rw [hb'_coe]; linarith [ht_wit.1]⟩, ?_⟩, ?_⟩
    · intro hmem
      have := (hmem_iff (q' : ℝ) hq'0 (by rw [hq'_coe]; linarith)).mp hmem
      rw [hq'_coe, show (b : ℝ) - ((b : ℝ) - (q : ℝ)) = (q : ℝ) by ring] at this
      exact hq_notB this
    · exact (hmem_iff ((b : ℝ) - t_wit) (by linarith [ht_wit.2]) (by linarith [ht_wit.1])).mpr
        (by simpa using ht_witB)
    · intro hcorr
      apply hno
      have hXinf : X (stopMap2 tb (revFull2 tb f)) (sInf S_fwd) = X f (b : ℝ) - X f (sSup S_back) := by
        have hle1 : 0 ≤ (b : ℝ) - sSup S_back := by
          have : sSup S_back ≤ (q : ℝ) := csSup_le hSback_ne fun t ht => ht.1.2
          linarith
        have hle2 : (b : ℝ) - sSup S_back ≤ (b : ℝ) := by
          have : (a : ℝ) ≤ sSup S_back := le_trans (by linarith [ht_wit.1])
            (le_csSup hSback_bdd ⟨⟨by linarith [ht_wit.1], ht_wit.2⟩, ht_witB⟩)
          linarith
        rw [hinf_eq, X_stopMap2_of_le tb _ (by rw [htb_coe]; exact hle2),
          X_revFull2_of_le tb f hle1 (by rw [htb_coe]; exact hle2), htb_coe,
          show (b : ℝ) - ((b : ℝ) - sSup S_back) = sSup S_back by ring]
      rcases hcorr with ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, hrat⟩
      dsimp only at hu0 hv0 hrat
      rw [hinf_eq] at hu0
      rw [hb'_coe] at hv0
      rw [hXinf] at hrat
      refine ⟨t₀, ρ, hρ_pos, h15, hu0, hv0, fun r hr0 hr1 => ?_⟩
      have htr_le : (t₀ : ℝ) + (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (tb : ℝ) := by
        have : (r : ℝ) * (ρ : ℝ) ^ 2 ≤ (ρ : ℝ) ^ 2 := by nlinarith only [hr1, sq_nonneg (ρ : ℝ)]
        rw [htb_coe]; linarith
      have hr := hrat r hr0 hr1
      rwa [X_stopMap2_of_le tb _ htr_le] at hr
  rw [ae_iff]
  have hcompl : {f : Ω | ¬ (¬ (X f (q : ℝ) ∉ X f '' Set.Icc (c : ℝ) (d : ℝ) ∧
        (∃ t ∈ Set.Icc ((a : ℝ) + ε) (q : ℝ), X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)) ∧
        ¬ HasRationalCorridor (revFull2 tb f)
            ((b : ℝ) - sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)})
            ((b : ℝ) - (a : ℝ))
            (X f (b : ℝ) - X f (sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)})) δ))} =
      BackBad := by
    ext f; simp only [BackBad, Set.mem_ofPred_eq, not_not]
  rw [hcompl]
  exact measure_mono_null hsub hGΦ_zero

/-- Master probabilistic theorem for `Excursions`: almost surely, endpoints of `J = [a, b]` and
`Q = [c, d]` avoid the opposite trace, and every forward/backward excursion endpoint of `J`
relative to `B = X '' Q` has rational corridor loops at arbitrarily small scales. -/
lemma ae_corridor_at_all_excursion_endpoints {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    {a b c d : ℚ} (ha : (0 : ℝ) ≤ (a : ℝ)) (hab : (a : ℝ) < (b : ℝ))
    (hbc : (b : ℝ) < (c : ℝ)) (hcd : (c : ℝ) < (d : ℝ)) :
    ∀ᵐ f ∂(P.prod P),
      let A := X f '' Set.Icc (a : ℝ) (b : ℝ)
      let B := X f '' Set.Icc (c : ℝ) (d : ℝ)
      (X f (a : ℝ) ∉ B ∧ X f (b : ℝ) ∉ B ∧ X f (c : ℝ) ∉ A ∧ X f (d : ℝ) ∉ A) ∧
      (∀ q : ℚ, (a : ℝ) < (q : ℝ) → (q : ℝ) < (b : ℝ) → X f (q : ℝ) ∉ B →
        (∃ t ∈ Set.Icc (q : ℝ) (b : ℝ), X f t ∈ B) →
        ∀ m : ℕ, HasRationalCorridor f
          (sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ B}) (b : ℝ)
          (X f (sInf {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ B})) (1 / ((m : ℝ) + 1))) ∧
      (∀ q : ℚ, (a : ℝ) < (q : ℝ) → (q : ℝ) < (b : ℝ) → X f (q : ℝ) ∉ B →
        (∃ t ∈ Set.Icc (a : ℝ) (q : ℝ), X f t ∈ B) →
        ∀ m : ℕ, HasRationalCorridor (revFull2 (b : ℝ).toNNReal f)
          ((b : ℝ) - sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B}) ((b : ℝ) - (a : ℝ))
          (X f (b : ℝ) - X f (sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ B}))
          (1 / ((m : ℝ) + 1))) := by
  have h1 := ae_endpoints_avoid_other hB ha hab hbc hcd
  have h2 : ∀ᵐ f ∂(P.prod P), ∀ (q : ℚ) (r m : ℕ),
      (a : ℝ) < (q : ℝ) → (q : ℝ) + 1 / ((r : ℝ) + 1) ≤ (b : ℝ) →
      f ∉ FirstHitBad (X f '' Set.Icc (c : ℝ) (d : ℝ)) q b (1 / ((r : ℝ) + 1)) (1 / ((m : ℝ) + 1)) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro m
    by_cases hcond : (a : ℝ) < (q : ℝ) ∧ (q : ℝ) + 1 / ((r : ℝ) + 1) ≤ (b : ℝ)
    · filter_upwards [ae_forward_hit_corridor hB (ha.trans hcond.1.le)
        (by linarith [show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity, hcond.2]) hbc hcd.le
        (ε := 1 / ((r : ℝ) + 1)) (δ := 1 / ((m : ℝ) + 1))
        (by positivity) (by positivity) hcond.2] with f hf _ _
      exact hf
    · exact Filter.Eventually.of_forall fun f h1 h2 => absurd ⟨h1, h2⟩ hcond
  have h3 : ∀ᵐ f ∂(P.prod P), ∀ (q : ℚ) (r m : ℕ),
      (q : ℝ) < (b : ℝ) → (a : ℝ) + 1 / ((r : ℝ) + 1) ≤ (q : ℝ) →
      ¬ (X f (q : ℝ) ∉ X f '' Set.Icc (c : ℝ) (d : ℝ) ∧
        (∃ t ∈ Set.Icc ((a : ℝ) + 1 / ((r : ℝ) + 1)) (q : ℝ), X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)) ∧
        ¬ HasRationalCorridor (revFull2 (b : ℝ).toNNReal f)
            ((b : ℝ) - sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)})
            ((b : ℝ) - (a : ℝ))
            (X f (b : ℝ) - X f (sSup {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)}))
            (1 / ((m : ℝ) + 1))) := by
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro r
    rw [ae_all_iff]; intro m
    by_cases hcond : (q : ℝ) < (b : ℝ) ∧ (a : ℝ) + 1 / ((r : ℝ) + 1) ≤ (q : ℝ)
    · filter_upwards [ae_backward_hit_corridor hB ha
        (by linarith [show (0 : ℝ) < 1 / ((r : ℝ) + 1) by positivity, hcond.2]) hcond.1 hbc hcd.le
        (ε := 1 / ((r : ℝ) + 1)) (δ := 1 / ((m : ℝ) + 1))
        (by positivity) (by positivity) hcond.2] with f hf _ _
      exact hf
    · exact Filter.Eventually.of_forall fun f h1 h2 => absurd ⟨h1, h2⟩ hcond
  filter_upwards [h1, h2, h3] with f hf1 hf2 hf3
  refine ⟨hf1, ?_, ?_⟩
  · intro q hqa hqb hqB hne m
    set S := {t ∈ Set.Icc (q : ℝ) (b : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)}
    have hcl : IsClosed S := isClosed_Icc.inter
      (((isCompact_Icc.image (continuous_X f)).isClosed).preimage (continuous_X f))
    have hτ_mem : sInf S ∈ S := hcl.csInf_mem hne ⟨(q : ℝ), fun t ht => ht.1.1⟩
    have hτ_lt_b : sInf S < (b : ℝ) := lt_of_le_of_ne hτ_mem.1.2 (fun h => hf1.2.1 (h ▸ hτ_mem.2))
    have hgap : 0 < min ((b : ℝ) - (q : ℝ)) ((b : ℝ) - sInf S) := lt_min (by linarith) (by linarith)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hgap
    have hr1 : (q : ℝ) + 1 / ((r : ℝ) + 1) ≤ (b : ℝ) := by
      have := hr.trans_le (min_le_left _ _); linarith
    have hr2 : sInf S ≤ (b : ℝ) - 1 / ((r : ℝ) + 1) := by
      have := hr.trans_le (min_le_right _ _); linarith
    have hnot := hf2 q r m hqa hr1
    by_contra hnc
    exact hnot ⟨hqB, ⟨sInf S, ⟨hτ_mem.1.1, hr2⟩, hτ_mem.2⟩, hnc⟩
  · intro q hqa hqb hqB hne m
    set S := {t ∈ Set.Icc (a : ℝ) (q : ℝ) | X f t ∈ X f '' Set.Icc (c : ℝ) (d : ℝ)}
    have hcl : IsClosed S := isClosed_Icc.inter
      (((isCompact_Icc.image (continuous_X f)).isClosed).preimage (continuous_X f))
    have hσ_mem : sSup S ∈ S := hcl.csSup_mem hne ⟨(q : ℝ), fun t ht => ht.1.2⟩
    have hσ_gt_a : (a : ℝ) < sSup S := lt_of_le_of_ne hσ_mem.1.1 (fun h => hf1.1 (h.symm ▸ hσ_mem.2))
    have hgap : 0 < min ((q : ℝ) - (a : ℝ)) (sSup S - (a : ℝ)) := lt_min (by linarith) (by linarith)
    obtain ⟨r, hr⟩ := exists_nat_one_div_lt hgap
    have hr1 : (a : ℝ) + 1 / ((r : ℝ) + 1) ≤ (q : ℝ) := by
      have := hr.trans_le (min_le_left _ _); linarith
    have hr2 : (a : ℝ) + 1 / ((r : ℝ) + 1) ≤ sSup S := by
      have := hr.trans_le (min_le_right _ _); linarith
    have hnot := hf3 q r m hqb hr1
    by_contra hnc
    exact hnot ⟨hqB, ⟨sSup S, ⟨hr2, hσ_mem.1.2⟩, hσ_mem.2⟩, hnc⟩

end

end Conjectures.BrownianBuriedPoints.ExcursionsStrongMarkov
