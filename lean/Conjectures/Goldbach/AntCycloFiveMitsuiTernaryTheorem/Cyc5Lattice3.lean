import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5Lattice2

/-!
# 4D Lattice Point Counting in Residue Classes for `ℚ(ζ₅)` (Part 3)

Completes the 4D weighted sector lattice-point count in residue classes modulo `(q)`
with `O((1 + |λ| + |k₁| + |k₂|) (X^(3/4)/q³ + 1))` error, sharp sector counting
with exact density `cyc5Rho`, linear ball upper bound, and divergence of `∑ N(x)⁻¹`.
-/

namespace Cyc5Mitsui

open MeasureTheory

set_option maxHeartbeats 800000 in
private lemma hecke_badSet_volume_le
    {q : ℕ} (hq : 1 ≤ q) {N1 N2 v1 v2 th1a th1b th2a th2b : ℝ}
    (hN1 : 0 ≤ N1) (hN2 : 1 ≤ N2)
    (hsmall : 100 * (q : ℝ) < N2 ^ (1 / 4 : ℝ)) :
    volume (heckeBadSet q N1 N2 v1 v2 th1a th1b th2a th2b) ≤
      ENNReal.ofReal (10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hN2pos : (0 : ℝ) < N2 := by linarith
  set R0 : ℝ := N2 ^ (1 / 4 : ℝ)
  have hR0_pos : 0 < R0 := Real.rpow_pos_of_pos hN2pos _
  have hR0_pow3 : R0 ^ 3 = N2 ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN2pos.le]; norm_num
  set Core1 := heckeBadCore1 q N2
  set Core2 := heckeBadCore2 q N2
  set U_slab1 := heckeBadUSlab q N1 N2
  set U_slab2 := heckeBadUSlab q N2 N2
  let mkVSlab := heckeBadVSlab q N2
  let mkTh1Slab := heckeBadTh1Slab q N2
  let mkTh2Slab := heckeBadTh2Slab q N2
  set BadSet := heckeBadSet q N1 N2 v1 v2 th1a th1b th2a th2b
  have hcore_vol : volume Core1 ≤ ENNReal.ofReal (10 ^ 5 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) ∧
      volume Core2 ≤ ENNReal.ofReal (10 ^ 5 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    have hbox : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        volume (heckeLinEquiv ⁻¹' (Set.univ.pi ![Set.Icc (-a) a, Set.Icc (-a) a, Set.Icc (-b) b, Set.Icc (-b) b])) =
          ENNReal.ofReal ((4 / (5 * Real.sqrt 5)) * (2 * a) ^ 2 * (2 * b) ^ 2) := by
      intro a b ha hb
      rw [volume_preimage_heckeLinEquiv, MeasureTheory.volume_pi_pi, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Real.volume_Icc, sub_neg_eq_add]
      rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by nlinarith),
          ← ENNReal.ofReal_mul (by nlinarith), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    have hsqrt5 : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hcoeff : 4 / (5 * Real.sqrt 5) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hqR0 : (q : ℝ) ^ 2 * R0 ^ 2 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by
      rw [← hR0_pow3]
      have hnn := mul_nonneg (show 0 ≤ (q : ℝ) * R0 ^ 2 by positivity) (show 0 ≤ R0 - (q : ℝ) by linarith only [hsmall, hqpos])
      nlinarith only [hnn]
    have hqNnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
    have h100 : (q : ℝ) ^ 2 * R0 ^ 2 ≤ (1 / 100 : ℝ) * ((q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
      rw [← hR0_pow3]
      have hnn := mul_nonneg (show 0 ≤ (q : ℝ) * R0 ^ 2 by positivity) (show 0 ≤ R0 - 100 * (q : ℝ) by linarith only [hsmall])
      nlinarith only [hnn]
    constructor
    · change volume (heckeLinEquiv ⁻¹' (Set.univ.pi ![Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)),
          Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)), Set.Icc (-(3 * R0)) (3 * R0), Set.Icc (-(3 * R0)) (3 * R0)])) ≤ _
      rw [hbox (44 * (q : ℝ)) (3 * R0) (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have heq : (2 * (44 * (q : ℝ))) ^ 2 * (2 * (3 * R0)) ^ 2 = 278784 * ((q : ℝ) ^ 2 * R0 ^ 2) := by ring
      rw [mul_assoc, heq]
      have h2 : 4 / (5 * Real.sqrt 5) * (278784 * ((q : ℝ) ^ 2 * R0 ^ 2)) ≤
          1 * (278784 * ((q : ℝ) ^ 2 * R0 ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith only [h2, h100, hqNnn]
    · change volume (heckeLinEquiv ⁻¹' (Set.univ.pi ![Set.Icc (-(3 * R0)) (3 * R0), Set.Icc (-(3 * R0)) (3 * R0),
          Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ)), Set.Icc (-(44 * (q : ℝ))) (44 * (q : ℝ))])) ≤ _
      rw [hbox (3 * R0) (44 * (q : ℝ)) (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have heq : (2 * (3 * R0)) ^ 2 * (2 * (44 * (q : ℝ))) ^ 2 = 278784 * ((q : ℝ) ^ 2 * R0 ^ 2) := by ring
      rw [mul_assoc, heq]
      have h2 : 4 / (5 * Real.sqrt 5) * (278784 * ((q : ℝ) ^ 2 * R0 ^ 2)) ≤
          1 * (278784 * ((q : ℝ) ^ 2 * R0 ^ 2)) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
      linarith only [h2, h100, hqNnn]
  have hU_vol : volume U_slab1 ≤ ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) ∧
      volume U_slab2 ≤ ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    have hU : ∀ N0 : ℝ, 0 ≤ N0 →
        volume (heckeSectorSet (max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)))
          (N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) (-2) (2 * Real.log phi + 3) 0 (2 * Real.pi) 0 (2 * Real.pi)) ≤
          ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
      intro N0 hN0
      have hlo : max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) ≤ N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by
        rw [max_le_iff]
        have hnn : 0 ≤ 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by positivity
        exact ⟨by linarith only [hN0, hnn], by linarith only [hnn]⟩
      rw [volume_heckeSectorSet (le_max_left _ _) hlo (by linarith [Real.log_pos phi_gt_one])
        le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl, heckeSectorVol_eq_formula]
      apply ENNReal.ofReal_le_ofReal
      have hdiff : N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) - max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) ≤
          4096 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by
        have := le_max_right 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)); linarith
      have h5 : (1 / (5 * Real.sqrt 5)) ≤ 1 := by
        have : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        rw [div_le_one (by positivity)]; linarith
      have hlog1 : Real.log phi ≤ 1 := by
        have h1 : phi ≤ Real.exp 1 := by linarith [phi_bounds.2, Real.add_one_le_exp (1 : ℝ)]
        calc Real.log phi ≤ Real.log (Real.exp 1) := Real.log_le_log phi_pos h1
          _ = 1 := Real.log_exp 1
      have hpi4 : Real.pi ≤ 4 := by linarith [Real.pi_lt_four]
      calc (1 / (5 * Real.sqrt 5)) *
            (N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) - max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ))) *
            (2 * Real.log phi + 3 - -2) * (2 * Real.pi - 0) * (2 * Real.pi - 0)
          ≤ 1 * (4096 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) * 7 * 8 * 8 := by
            have hdiff_nn : 0 ≤ N0 + 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) -
                max 0 (N0 - 2048 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := sub_nonneg.mpr hlo
            have hlog_nn : 0 ≤ 2 * Real.log phi + 3 - -2 := by linarith only [Real.log_pos phi_gt_one]
            have hpi_nn : 0 ≤ 2 * Real.pi - 0 := by linarith [Real.pi_pos]
            gcongr <;> linarith only [h5, hdiff, hlog1, hpi4]
        _ ≤ 2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := by
            have hnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
            linarith only [hnn]
    exact ⟨hU N1 hN1, hU N2 hN2pos.le⟩
  have hV_vol : ∀ c : ℝ, volume (mkVSlab c) ≤ ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    intro c
    set E := {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ |p 1 - c| ≤ 256 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ)) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2)} :=
        measurableSet_Ioc.preimage (measurable_pi_apply 0)
      have h2 : MeasurableSet {p : Fin 4 → ℝ | |p 1 - c| ≤ 256 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      have h3 : MeasurableSet {p : Fin 4 → ℝ | p 2 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 2)
      have h4 : MeasurableSet {p : Fin 4 → ℝ | p 3 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 3)
      exact h1.inter (h2.inter (h3.inter h4))
    have hEs : E ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} :=
      fun p hp => ⟨hp.1.1, hp.2.2.1.1, hp.2.2.1.2, hp.2.2.2.1, hp.2.2.2.2⟩
    change volume (heckeLinEquiv ⁻¹' (heckePolar '' E)) ≤ _
    rw [volume_heckeLinEquiv_preimage_polar_image_le hEm hEs]
    refine (mul_le_mul_of_nonneg_left (volume_param_slab1 (by positivity) (by positivity)) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 : (1 / (5 * Real.sqrt 5)) ≤ 1 := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_one (by positivity)]; linarith only [hsq]
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h16 : (16 * N2) ^ (3 / 4 : ℝ) = 8 * N2 ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN2pos.le]
      have : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
        have h1 : ((16 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (8 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0)).mp h1
      rw [this]
    rw [h16]
    have hstep1 : 1 / (5 * Real.sqrt 5) * ((8 / 3 : ℝ) * (2 * Real.pi) ^ 2 * (256 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) ≤
        1 * ((8 / 3 : ℝ) * 8 ^ 2 * (256 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) := by
      gcongr; linarith only [hpi4]
    have hnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
    linarith only [hstep1, hnn]
  have hT1_vol : ∀ c : ℝ, volume (mkTh1Slab c) ≤ ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    intro c
    set E := {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ |p 2 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ)) ∧
      p 3 ∈ Set.Ico 0 (2 * Real.pi)}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2)} :=
        measurableSet_Ioc.preimage (measurable_pi_apply 0)
      have h2 : MeasurableSet {p : Fin 4 → ℝ | p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2)} :=
        measurableSet_Icc.preimage (measurable_pi_apply 1)
      have h3 : MeasurableSet {p : Fin 4 → ℝ | p 2 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 2)
      have h4 : MeasurableSet {p : Fin 4 → ℝ | |p 2 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      have h5 : MeasurableSet {p : Fin 4 → ℝ | p 3 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 3)
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    have hEs : E ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} :=
      fun p hp => ⟨hp.1.1, hp.2.2.1.1, hp.2.2.1.2, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
    change volume (heckeLinEquiv ⁻¹' (heckePolar '' E)) ≤ _
    rw [volume_heckeLinEquiv_preimage_polar_image_le hEm hEs]
    have hsubE : E ⊆ {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
        |p 2 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ)) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi)} :=
      fun p hp => ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
    refine (mul_le_mul_of_nonneg_left ((measure_mono hsubE).trans
      (volume_param_slab2 (by positivity) (by positivity) (by linarith only [Real.log_pos phi_gt_one]))) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 : (1 / (5 * Real.sqrt 5)) ≤ 1 := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_one (by positivity)]; linarith only [hsq]
    have hlog1 : Real.log phi ≤ 1 := by
      have h1 : phi ≤ Real.exp 1 := by linarith only [phi_bounds.2, Real.add_one_le_exp (1 : ℝ)]
      calc Real.log phi ≤ Real.log (Real.exp 1) := Real.log_le_log phi_pos h1
        _ = 1 := Real.log_exp 1
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h16 : (16 * N2) ^ (3 / 4 : ℝ) = 8 * N2 ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN2pos.le]
      have : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
        have h1 : ((16 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (8 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0)).mp h1
      rw [this]
    rw [h16]
    have hstep1 : 1 / (5 * Real.sqrt 5) *
        ((8 / 3 : ℝ) * (2 * Real.log phi + 2 - -2) * (2 * Real.pi) * (512 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) ≤
        1 * ((8 / 3 : ℝ) * 6 * 8 * (512 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) := by
      have hlognn : 0 ≤ 2 * Real.log phi + 2 - -2 := by linarith only [Real.log_pos phi_gt_one]
      gcongr <;> linarith only [h5, hlog1, hpi4]
    have hnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
    linarith only [hstep1, hnn]
  have hT2_vol : ∀ c : ℝ, volume (mkTh2Slab c) ≤ ENNReal.ofReal (2 * 10 ^ 6 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    intro c
    set E := {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
      p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ p 3 ∈ Set.Ico 0 (2 * Real.pi) ∧
      |p 3 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))}
    have hEm : MeasurableSet E := by
      have h1 : MeasurableSet {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2)} :=
        measurableSet_Ioc.preimage (measurable_pi_apply 0)
      have h2 : MeasurableSet {p : Fin 4 → ℝ | p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2)} :=
        measurableSet_Icc.preimage (measurable_pi_apply 1)
      have h3 : MeasurableSet {p : Fin 4 → ℝ | p 2 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 2)
      have h4 : MeasurableSet {p : Fin 4 → ℝ | p 3 ∈ Set.Ico 0 (2 * Real.pi)} :=
        measurableSet_Ico.preimage (measurable_pi_apply 3)
      have h5 : MeasurableSet {p : Fin 4 → ℝ | |p 3 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
    have hEs : E ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} :=
      fun p hp => ⟨hp.1.1, hp.2.2.1.1, hp.2.2.1.2, hp.2.2.2.1.1, hp.2.2.2.1.2⟩
    change volume (heckeLinEquiv ⁻¹' (heckePolar '' E)) ≤ _
    rw [volume_heckeLinEquiv_preimage_polar_image_le hEm hEs]
    have hsubE : E ⊆ {p : Fin 4 → ℝ | p 0 ∈ Set.Ioc 0 (16 * N2) ∧ p 1 ∈ Set.Icc (-2) (2 * Real.log phi + 2) ∧
        p 2 ∈ Set.Ico 0 (2 * Real.pi) ∧ |p 3 - c| ≤ 512 * (q : ℝ) * (p 0) ^ (-(1 / 4 : ℝ))} :=
      fun p hp => ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.2⟩
    refine (mul_le_mul_of_nonneg_left ((measure_mono hsubE).trans
      (volume_param_slab3 (by positivity) (by positivity) (by linarith only [Real.log_pos phi_gt_one]))) zero_le).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 : (1 / (5 * Real.sqrt 5)) ≤ 1 := by
      have hsq : (1 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      rw [div_le_one (by positivity)]; linarith only [hsq]
    have hlog1 : Real.log phi ≤ 1 := by
      have h1 : phi ≤ Real.exp 1 := by linarith only [phi_bounds.2, Real.add_one_le_exp (1 : ℝ)]
      calc Real.log phi ≤ Real.log (Real.exp 1) := Real.log_le_log phi_pos h1
        _ = 1 := Real.log_exp 1
    have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
    have h16 : (16 * N2) ^ (3 / 4 : ℝ) = 8 * N2 ^ (3 / 4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hN2pos.le]
      have : (16 : ℝ) ^ (3 / 4 : ℝ) = 8 := by
        have h1 : ((16 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (8 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        exact (pow_left_inj₀ (by positivity) (by norm_num) (by decide : 4 ≠ 0)).mp h1
      rw [this]
    rw [h16]
    have hstep1 : 1 / (5 * Real.sqrt 5) *
        ((8 / 3 : ℝ) * (2 * Real.log phi + 2 - -2) * (2 * Real.pi) * (512 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) ≤
        1 * ((8 / 3 : ℝ) * 6 * 8 * (512 * (q : ℝ)) * (8 * N2 ^ (3 / 4 : ℝ))) := by
      have hlognn : 0 ≤ 2 * Real.log phi + 2 - -2 := by linarith only [Real.log_pos phi_gt_one]
      gcongr <;> linarith only [h5, hlog1, hpi4]
    have hnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
    linarith only [hstep1, hnn]
  have hBad_vol : volume BadSet ≤ ENNReal.ofReal (10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
    have h14 : volume BadSet ≤
        volume Core1 + volume Core2 + volume U_slab1 + volume U_slab2 +
        volume (mkVSlab v1) + volume (mkVSlab v2) +
        volume (mkTh1Slab th1a) + volume (mkTh1Slab th1b) + volume (mkTh1Slab 0) + volume (mkTh1Slab (2 * Real.pi)) +
        volume (mkTh2Slab th2a) + volume (mkTh2Slab th2b) + volume (mkTh2Slab 0) + volume (mkTh2Slab (2 * Real.pi)) := by
      repeat' (first | refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl) | exact le_rfl)
    refine h14.trans ?_
    set V := (2 * 10 ^ 6 : ℝ) * (q : ℝ) * N2 ^ (3 / 4 : ℝ)
    have hVnn : 0 ≤ V := by positivity
    have hqNnn : 0 ≤ (q : ℝ) * N2 ^ (3 / 4 : ℝ) := mul_nonneg (Nat.cast_nonneg q) (Real.rpow_nonneg hN2pos.le _)
    have hc1 : volume Core1 ≤ ENNReal.ofReal V :=
      hcore_vol.1.trans (ENNReal.ofReal_le_ofReal (by dsimp [V]; linarith only [hqNnn]))
    have hc2 : volume Core2 ≤ ENNReal.ofReal V :=
      hcore_vol.2.trans (ENNReal.ofReal_le_ofReal (by dsimp [V]; linarith only [hqNnn]))
    calc _ ≤ ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V +
            ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V +
            ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V + ENNReal.ofReal V +
            ENNReal.ofReal V + ENNReal.ofReal V := by
              refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
                (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
                (add_le_add hc1 hc2) hU_vol.1) hU_vol.2) (hV_vol v1)) (hV_vol v2))
                (hT1_vol th1a)) (hT1_vol th1b)) (hT1_vol 0)) (hT1_vol (2 * Real.pi)))
                (hT2_vol th2a)) (hT2_vol th2b)) (hT2_vol 0)) (hT2_vol (2 * Real.pi))
      _ = ENNReal.ofReal (14 * V) := by
            have hadd : ∀ n : ℕ, ENNReal.ofReal ((n : ℝ) * V) + ENNReal.ofReal V = ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * V) := by
              intro n
              rw [← ENNReal.ofReal_add (by positivity) hVnn]
              congr 1; push_cast; ring
            have h2 : ENNReal.ofReal V + ENNReal.ofReal V = ENNReal.ofReal (2 * V) := by
              rw [← ENNReal.ofReal_add hVnn hVnn]; congr 1; ring
            rw [h2]
            iterate 12 rw [← ENNReal.ofReal_add (by positivity) hVnn]
            congr 1; ring
      _ ≤ ENNReal.ofReal (10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
            apply ENNReal.ofReal_le_ofReal; dsimp [V]; linarith only [hqNnn]
  -- Disjoint union of boundary cubes has volume #(A_bdy) * q^4 ≤ volume BadSet!
  exact hBad_vol

set_option maxHeartbeats 800000 in
open Classical in
/-- Unified 4D weighted sector lattice-point count in a residue class modulo `(q)`. -/
theorem hecke_weighted_sector_count :
    ∃ C_lat : ℝ, 0 < C_lat ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (r : Cyc5) (lam : ℝ) (k1 k2 : ℤ)
        (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
        0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
        0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
        0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
        0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
        ‖(∑ x ∈ (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter
            (fun x => (q : Cyc5) ∣ (x - r)), heckePsi lam k1 k2 x) -
          (1 / ((q : ℝ) ^ 4 : ℂ)) *
            (∫ y in heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b,
              heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤
          C_lat * (1 + |lam| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
            (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
  classical
  -- Large explicit constant absorbing both the small-X case and the 8-slab + oscillation bounds
  let C_small : ℝ := (602 : ℝ) ^ 4 + cyc5Rho * (100 : ℝ) ^ 4 + 1
  let C_big : ℝ := 10 ^ 9
  refine ⟨max C_small C_big, by positivity, ?_⟩
  intro q hq r lam k1 k2 N1 N2 v1 v2 th1a th1b th2a th2b
    hN1 hN12 hN2 hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b
  set S := heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b
  set P := (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter (fun x => (q : Cyc5) ∣ (x - r))
  set M_param : ℝ := 1 + |lam| + |(k1 : ℝ)| + |(k2 : ℝ)|
  have hM_ge1 : 1 ≤ M_param := by dsimp [M_param]; linarith [abs_nonneg lam, abs_nonneg (k1 : ℝ), abs_nonneg (k2 : ℝ)]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hN2pos : 0 < N2 := by linarith
  have hR0_pos : 0 < N2 ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hN2pos _
  have hR0_pow4 : (N2 ^ (1 / 4 : ℝ)) ^ 4 = N2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN2pos.le]; norm_num
  have hR0_pow3 : (N2 ^ (1 / 4 : ℝ)) ^ 3 = N2 ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN2pos.le]; norm_num
  have hvolS : volume S = ENNReal.ofReal (heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b) :=
    volume_heckeSectorSet hN1 hN12 hv12 h1a h1ab (le_trans h1b (by linarith [Real.pi_pos])) h2a h2ab h2b
  have hvolS_le : heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b ≤ cyc5Rho * N2 := by
    unfold heckeSectorVol
    have hlogp : 0 < 2 * Real.log phi := by linarith [Real.log_pos phi_gt_one]
    have hpi10p : 0 < 2 * Real.pi / 10 := by positivity
    have hpip : 0 < 2 * Real.pi := by positivity
    have h1 : (v2 - v1) / (2 * Real.log phi) ≤ 1 := (div_le_one hlogp).mpr (by linarith)
    have h2 : (th1b - th1a) / (2 * Real.pi / 10) ≤ 1 := (div_le_one hpi10p).mpr (by linarith)
    have h3 : (th2b - th2a) / (2 * Real.pi) ≤ 1 := (div_le_one hpip).mpr (by linarith)
    have h0 : 0 ≤ cyc5Rho * (N2 - N1) := mul_nonneg cyc5Rho_pos.le (sub_nonneg.mpr hN12)
    have h1nn : 0 ≤ (v2 - v1) / (2 * Real.log phi) := div_nonneg (sub_nonneg.mpr hv12) hlogp.le
    have h2nn : 0 ≤ (th1b - th1a) / (2 * Real.pi / 10) := div_nonneg (sub_nonneg.mpr h1ab) hpi10p.le
    have h3nn : 0 ≤ (th2b - th2a) / (2 * Real.pi) := div_nonneg (sub_nonneg.mpr h2ab) hpip.le
    calc cyc5Rho * (N2 - N1) * ((v2 - v1) / (2 * Real.log phi)) *
          ((th1b - th1a) / (2 * Real.pi / 10)) * ((th2b - th2a) / (2 * Real.pi))
        ≤ cyc5Rho * (N2 - N1) * 1 * 1 * 1 := by gcongr
      _ = cyc5Rho * (N2 - N1) := by ring
      _ ≤ cyc5Rho * N2 := mul_le_mul_of_nonneg_left (by linarith) cyc5Rho_pos.le
  -- Bound the integral trivially in Case A (N2^(1/4) ≤ 100 q)
  by_cases hsmall : N2 ^ (1 / 4 : ℝ) ≤ 100 * (q : ℝ)
  · have hP_card : (P.card : ℝ) ≤ (602 : ℝ) ^ 4 := by
      let B : ℕ := 300 * q
      have hsub : P ⊆
          (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
            Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).image
            (fun p => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5)) |>.filter
            (fun x => (q : Cyc5) ∣ (x - r))) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨?_, hx.2⟩
        have hmem := (Finset.mem_filter.mp hx.1).1
        rw [mem_cPrimaryBall] at hmem
        have hcb := coord_bound_of_isPrimary hmem.1
        have hNx : (cyc5Norm x : ℝ) ≤ N2 := by
          have h1 := hmem.2
          rw [max_eq_left hN2pos.le] at h1
          exact (Nat.le_floor_iff hN2pos.le).mp h1
        have hrad : (cyc5Norm x : ℝ) ^ (1 / 4 : ℝ) ≤ N2 ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hNx (by norm_num)
        have hleB : ∀ c : ℤ, |(c : ℝ)| ≤ 3 * (cyc5Norm x : ℝ) ^ (1 / 4 : ℝ) → -(B : ℤ) ≤ c ∧ c ≤ (B : ℤ) := by
          intro c hc
          have h1 : |(c : ℝ)| ≤ (B : ℝ) := by
            have : (B : ℝ) = 300 * (q : ℝ) := by push_cast [B]; ring
            linarith
          exact ⟨by exact_mod_cast (show ((-(B : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) by push_cast; linarith [(abs_le.mp h1).1]),
                 by exact_mod_cast (abs_le.mp h1).2⟩
        have hc0 := hleB x.c0 hcb.1
        have hc1 := hleB x.c1 hcb.2.1
        have hc2 := hleB x.c2 hcb.2.2.1
        have hc3 := hleB x.c3 hcb.2.2.2
        refine Finset.mem_image.mpr ⟨((x.c0, x.c1), (x.c2, x.c3)), ?_, rfl⟩
        simp only [Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨hc0, hc1⟩, ⟨hc2, hc3⟩⟩
      have hcard_le := (Finset.card_le_card hsub).trans (card_residue_box_le q hq r B)
      have hdiv : 2 * B / q + 2 = 602 := by
        have hq0 : q ≠ 0 := by omega
        dsimp [B]; rw [show 2 * (300 * q) = 600 * q by ring, Nat.mul_div_cancel _ (by omega)]
      rw [hdiv] at hcard_le
      exact_mod_cast hcard_le
    have hsum_norm : ‖∑ x ∈ P, heckePsi lam k1 k2 x‖ ≤ (602 : ℝ) ^ 4 := by
      calc ‖∑ x ∈ P, heckePsi lam k1 k2 x‖
          ≤ ∑ x ∈ P, ‖heckePsi lam k1 k2 x‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ P, (1 : ℝ) := Finset.sum_le_sum fun x _ => heckePsi_norm_le_one lam k1 k2 x
        _ = (P.card : ℝ) := by simp
        _ ≤ (602 : ℝ) ^ 4 := hP_card
    have hint_norm : ‖(1 / ((q : ℝ) ^ 4 : ℂ)) *
        (∫ y in S, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤ cyc5Rho * (100 : ℝ) ^ 4 := by
      have hvol_fin : volume S ≠ ⊤ := by rw [hvolS]; exact ENNReal.ofReal_ne_top
      have hmeas_int : ‖∫ y in S, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖ ≤
          heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b := by
        have hb : ∀ y ∈ S, ‖heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖ ≤ 1 :=
          fun y _ => heckePsiC_norm_le_one lam k1 k2 _ _
        have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [hvolS]; exact ENNReal.ofReal_lt_top) hb
        rw [Measure.real, hvolS, ENNReal.toReal_ofReal (heckeSectorVol_nonneg hN12 hv12 h1ab h2ab), one_mul] at hle
        exact hle
      rw [norm_mul, norm_div, norm_one, show ‖((q : ℝ) ^ 4 : ℂ)‖ = (q : ℝ) ^ 4 by
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      have hN2_le : N2 ≤ (100 : ℝ) ^ 4 * (q : ℝ) ^ 4 := by
        have h4 := pow_le_pow_left₀ hR0_pos.le hsmall 4
        rw [hR0_pow4, mul_pow] at h4; exact h4
      calc (1 / (q : ℝ) ^ 4) * ‖∫ y in S, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖
          ≤ (1 / (q : ℝ) ^ 4) * (cyc5Rho * N2) :=
            mul_le_mul_of_nonneg_left (hmeas_int.trans hvolS_le) (by positivity)
        _ ≤ (1 / (q : ℝ) ^ 4) * (cyc5Rho * ((100 : ℝ) ^ 4 * (q : ℝ) ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN2_le cyc5Rho_pos.le) (by positivity)
        _ = cyc5Rho * (100 : ℝ) ^ 4 := by field_simp
    have htri := norm_sub_le (∑ x ∈ P, heckePsi lam k1 k2 x)
      ((1 / ((q : ℝ) ^ 4 : ℂ)) * ∫ y in S, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))
    have hRHS_ge : C_small ≤ max C_small C_big * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
      have h1 : (1 : ℝ) ≤ M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
        have : (0 : ℝ) ≤ N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 := by positivity
        nlinarith
      calc C_small ≤ max C_small C_big := le_max_left _ _
        _ = max C_small C_big * 1 := (mul_one _).symm
        _ ≤ max C_small C_big * (M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = max C_small C_big * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by ring
    linarith only [htri, hsum_norm, hint_norm, hRHS_ge]
  · -- Case B: 100 * q < N2^(1/4)
    push_neg at hsmall
    set R0 : ℝ := N2 ^ (1 / 4 : ℝ)
    -- Bounding coordinate box containing all x whose q-cube intersects S
    let B : ℕ := Nat.ceil (10 * R0) + 1
    let F_all : Finset Cyc5 :=
      (((Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)) ×ˢ
        Finset.Icc (-(B : ℤ)) (B : ℤ) ×ˢ Finset.Icc (-(B : ℤ)) (B : ℤ)).image
        (fun p => (⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ : Cyc5))).filter
        (fun x => (q : Cyc5) ∣ (x - r))
    -- Every x with (heckeCube q x ∩ S).Nonempty and q ∣ (x - r) lies in F_all
    have hmem_Fall : ∀ x : Cyc5, (q : Cyc5) ∣ (x - r) → (heckeCube q x ∩ S).Nonempty → x ∈ F_all := by
      intro x hxr ⟨y, hyc, hyS⟩
      rw [Finset.mem_filter]
      refine ⟨?_, hxr⟩
      have hS_cond := (mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b y).mp hyS
      have h1p : 0 < ‖heckeEmb1 y‖ := norm_pos_iff.mpr hS_cond.1
      have h2p : 0 < ‖heckeEmb2 y‖ := norm_pos_iff.mpr hS_cond.2.1
      have hge1 : 1 ≤ ‖heckeEmb1 y‖ / ‖heckeEmb2 y‖ := by
        have : 0 ≤ Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) := le_trans hv1 hS_cond.2.2.2.2.1
        rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log (div_pos h1p h2p)] at this
      have hlt2 : ‖heckeEmb1 y‖ / ‖heckeEmb2 y‖ < phi ^ 2 := by
        have : Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) < 2 * Real.log phi :=
          lt_of_lt_of_le hS_cond.2.2.2.2.2.1 hv2
        have hex := Real.exp_lt_exp.mpr this
        rw [Real.exp_log (div_pos h1p h2p)] at hex
        have hp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
          rw [show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
            ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
        rwa [hp2] at hex
      have hy_u : ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 ≤ N2 := hS_cond.2.2.2.1
      have hy2_le : ‖heckeEmb2 y‖ ≤ R0 := by
        have h4 : ‖heckeEmb2 y‖ ^ 4 ≤ R0 ^ 4 := by
          rw [hR0_pow4]
          have h2le1 : ‖heckeEmb2 y‖ ≤ ‖heckeEmb1 y‖ := (one_le_div h2p).mp hge1
          have hsq : ‖heckeEmb2 y‖ ^ 2 ≤ ‖heckeEmb1 y‖ ^ 2 := by nlinarith only [h2le1, h2p]
          calc ‖heckeEmb2 y‖ ^ 4 = ‖heckeEmb2 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 := by ring
            _ ≤ ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
            _ ≤ N2 := hy_u
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) hR0_pos.le h4
      have hy1_le : ‖heckeEmb1 y‖ ≤ phi * R0 := by
        have h4 : ‖heckeEmb1 y‖ ^ 4 ≤ (phi * R0) ^ 4 := by
          rw [mul_pow, hR0_pow4]
          have h1lt : ‖heckeEmb1 y‖ < phi ^ 2 * ‖heckeEmb2 y‖ := (div_lt_iff₀ h2p).mp hlt2
          have hsq : ‖heckeEmb1 y‖ ^ 2 ≤ phi ^ 4 * ‖heckeEmb2 y‖ ^ 2 := by
            have := sq_le_sq' (by nlinarith only [h1p, h2p, sq_pos_of_pos phi_pos]) h1lt.le
            simpa [mul_pow, ← pow_mul] using this
          calc ‖heckeEmb1 y‖ ^ 4 = ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb1 y‖ ^ 2 := by ring
            _ ≤ ‖heckeEmb1 y‖ ^ 2 * (phi ^ 4 * ‖heckeEmb2 y‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
            _ = phi ^ 4 * (‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2) := by ring
            _ ≤ phi ^ 4 * N2 := mul_le_mul_of_nonneg_left hy_u (by positivity)
        exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (mul_pos phi_pos hR0_pos).le h4
      have hdiff := heckeEmb_sub_le_of_mem_heckeCube hyc
      have hx1 : ‖emb1 x‖ ≤ 2 * R0 := by
        have hsub := norm_sub_norm_le (emb1 x) (heckeEmb1 y)
        rw [norm_sub_rev] at hsub
        nlinarith only [hsub, hdiff.1, hy1_le, phi_bounds.2, hR0_pos, hsmall]
      have hx2 : ‖emb2 x‖ ≤ 2 * R0 := by
        have := norm_sub_norm_le (emb2 x) (heckeEmb2 y)
        rw [norm_sub_rev] at this
        linarith [hdiff.2]
      have hcsq := coord_sq_sum_le_two_normSq_sum x
      have hsum_le : (x.c0 : ℝ) ^ 2 + (x.c1 : ℝ) ^ 2 + (x.c2 : ℝ) ^ 2 + (x.c3 : ℝ) ^ 2 ≤ (5 * R0) ^ 2 := by
        nlinarith [norm_nonneg (emb1 x), norm_nonneg (emb2 x)]
      have hleB : ∀ c : ℤ, (c : ℝ) ^ 2 ≤ (5 * R0) ^ 2 → -(B : ℤ) ≤ c ∧ c ≤ (B : ℤ) := by
        intro c hc
        have habs : |(c : ℝ)| ≤ 5 * R0 := abs_le_of_sq_le_sq hc (by positivity)
        have hBge : 5 * R0 ≤ (B : ℝ) := by
          have := Nat.le_ceil (10 * R0)
          push_cast [B]; linarith
        have hle : |(c : ℝ)| ≤ (B : ℝ) := habs.trans hBge
        exact ⟨by exact_mod_cast (show ((-(B : ℤ) : ℤ) : ℝ) ≤ (c : ℝ) by push_cast; linarith [(abs_le.mp hle).1]),
               by exact_mod_cast (abs_le.mp hle).2⟩
      have hc0 := hleB x.c0 (by nlinarith [sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)])
      have hc1 := hleB x.c1 (by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c2 : ℝ), sq_nonneg (x.c3 : ℝ)])
      have hc2 := hleB x.c2 (by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c3 : ℝ)])
      have hc3 := hleB x.c3 (by nlinarith [sq_nonneg (x.c0 : ℝ), sq_nonneg (x.c1 : ℝ), sq_nonneg (x.c2 : ℝ)])
      refine Finset.mem_image.mpr ⟨((x.c0, x.c1), (x.c2, x.c3)), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hc0, hc1⟩, ⟨hc2, hc3⟩⟩
    -- Partition the cubes intersecting S into Interior and Boundary
    let A : Finset Cyc5 := F_all.filter (fun x => (heckeCube q x ∩ S).Nonempty)
    let A_int : Finset Cyc5 := A.filter (fun x =>
      heckeCube q x ⊆ S ∧ 40 * (q : ℝ) ≤ ‖emb1 x‖ ∧ 40 * (q : ℝ) ≤ ‖emb2 x‖)
    let A_bdy : Finset Cyc5 := A \ A_int
    have hP_sub_A : P ⊆ A := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hcoord : heckeCoord x ∈ S := (mem_cPrimarySector_iff hN1 hN12 hv1 hv2 h1a h1b h2a h2b x).mp hx.1
      have hne : (heckeCube q x ∩ S).Nonempty := ⟨heckeCoord x, mem_heckeCube_self hq x, hcoord⟩
      exact Finset.mem_filter.mpr ⟨hmem_Fall x hx.2 hne, hne⟩
    have hA_int_sub_P : A_int ⊆ P := by
      intro x hx
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      exact ⟨(mem_cPrimarySector_iff hN1 hN12 hv1 hv2 h1a h1b h2a h2b x).mpr (hx.2.1 (mem_heckeCube_self hq x)), hx.1.1.2⟩
    -- Every point of S lies in some shifted q-cube of a point x ∈ A
    have hS_cover : S ⊆ ⋃ x ∈ A, heckeCube q x := by
      intro y hyS
      let x : Cyc5 := ⟨r.c0 + (q : ℤ) * ⌊(y 0 - (r.c0 : ℝ)) / (q : ℝ)⌋,
                       r.c1 + (q : ℤ) * ⌊(y 1 - (r.c1 : ℝ)) / (q : ℝ)⌋,
                       r.c2 + (q : ℤ) * ⌊(y 2 - (r.c2 : ℝ)) / (q : ℝ)⌋,
                       r.c3 + (q : ℤ) * ⌊(y 3 - (r.c3 : ℝ)) / (q : ℝ)⌋⟩
      have hxr : (q : Cyc5) ∣ (x - r) := by
        rw [natCast_dvd_iff]
        refine ⟨⟨⌊(y 0 - (r.c0 : ℝ)) / (q : ℝ)⌋, by simp [x, Cyc5.sub_c0]⟩,
                ⟨⌊(y 1 - (r.c1 : ℝ)) / (q : ℝ)⌋, by simp [x, Cyc5.sub_c1]⟩,
                ⟨⌊(y 2 - (r.c2 : ℝ)) / (q : ℝ)⌋, by simp [x, Cyc5.sub_c2]⟩,
                ⟨⌊(y 3 - (r.c3 : ℝ)) / (q : ℝ)⌋, by simp [x, Cyc5.sub_c3]⟩⟩
      have hy_cube : y ∈ heckeCube q x := by
        have hstep : ∀ (t : ℝ) (c : ℤ),
            ((c + (q : ℤ) * ⌊(t - (c : ℝ)) / (q : ℝ)⌋ : ℤ) : ℝ) ≤ t ∧
            t < ((c + (q : ℤ) * ⌊(t - (c : ℝ)) / (q : ℝ)⌋ : ℤ) : ℝ) + (q : ℝ) := by
          intro t c
          push_cast
          have h1 := (le_div_iff₀ hqpos).mp (Int.floor_le ((t - (c : ℝ)) / (q : ℝ)))
          have h2 := (div_lt_iff₀ hqpos).mp (Int.lt_floor_add_one ((t - (c : ℝ)) / (q : ℝ)))
          constructor <;> nlinarith
        intro i _
        fin_cases i
        · exact hstep (y 0) r.c0
        · exact hstep (y 1) r.c1
        · exact hstep (y 2) r.c2
        · exact hstep (y 3) r.c3
      have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hmem_Fall x hxr ⟨y, hy_cube, hyS⟩, ⟨y, hy_cube, hyS⟩⟩
      exact Set.mem_biUnion hxA hy_cube
    -- Key Step 1: Bound the number of boundary cubes #(A_bdy) ≤ 10^8 * (N2^(3/4) / q^3)
    have hAbdy_card : (A_bdy.card : ℝ) ≤ 10 ^ 8 * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by
      -- Cover ⋃_{x ∈ A_bdy} heckeCube q x by 2 small-core Cartesian boxes + 2 u-slabs + 2 v-slabs + 8 angle slabs!
      have hcover_bdy : (⋃ x ∈ A_bdy, heckeCube q x) ⊆ heckeBadSet q N1 N2 v1 v2 th1a th1b th2a th2b := by
        intro z hz
        rcases Set.mem_iUnion₂.mp hz with ⟨x, hx_bdy, hz_cube⟩
        have hxA : x ∈ A := (Finset.mem_sdiff.mp hx_bdy).1
        have hx_not_int : ¬(heckeCube q x ⊆ S ∧ 40 * (q : ℝ) ≤ ‖emb1 x‖ ∧ 40 * (q : ℝ) ≤ ‖emb2 x‖) := by
          intro hcond
          exact (Finset.mem_sdiff.mp hx_bdy).2 (Finset.mem_filter.mpr ⟨hxA, hcond⟩)
        rcases (Finset.mem_filter.mp hxA).2 with ⟨y1, hy1_cube, hy1_S⟩
        exact hecke_bdy_point_mem_badSet hq hN1 hN2 hv1 hv2 h1a h1b h2a h2b hsmall
          hy1_cube hy1_S hx_not_int hz_cube
      have hBad_vol := hecke_badSet_volume_le (v1 := v1) (v2 := v2) (th1a := th1a) (th1b := th1b)
        (th2a := th2a) (th2b := th2b) hq hN1 hN2 hsmall
      have hdisj_bdy : (A_bdy : Set Cyc5).PairwiseDisjoint (heckeCube q) := by
        intro x hx y hy hne
        have hxr : (q : Cyc5) ∣ (x - r) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).2
        have hyr : (q : Cyc5) ∣ (y - r) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1).2
        exact heckeCube_disjoint hxr hyr hne
      have hvol_union : volume (⋃ x ∈ A_bdy, heckeCube q x) =
          ENNReal.ofReal ((A_bdy.card : ℝ) * (q : ℝ) ^ 4) := by
        rw [MeasureTheory.measure_biUnion_finset hdisj_bdy (fun x _ => measurableSet_heckeCube q x)]
        simp only [volume_heckeCube, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hle_enn : ENNReal.ofReal ((A_bdy.card : ℝ) * (q : ℝ) ^ 4) ≤
          ENNReal.ofReal (10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ)) := by
        rw [← hvol_union]
        exact (measure_mono hcover_bdy).trans hBad_vol
      have hle_real : (A_bdy.card : ℝ) * (q : ℝ) ^ 4 ≤ 10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < (q : ℝ) ^ 3)]
      have hdiv : (A_bdy.card : ℝ) * (q : ℝ) ^ 3 * (q : ℝ) ≤ (10 ^ 8 * N2 ^ (3 / 4 : ℝ)) * (q : ℝ) := by
        calc (A_bdy.card : ℝ) * (q : ℝ) ^ 3 * (q : ℝ) = (A_bdy.card : ℝ) * (q : ℝ) ^ 4 := by ring
          _ ≤ 10 ^ 8 * (q : ℝ) * N2 ^ (3 / 4 : ℝ) := hle_real
          _ = (10 ^ 8 * N2 ^ (3 / 4 : ℝ)) * (q : ℝ) := by ring
      exact le_of_mul_le_mul_right hdiv hqpos
    -- Key Step 2: Compare sum over P with (1/q^4) * ∫_S ψ by splitting into A_int and A_bdy!
    let U_int : Set (Fin 4 → ℝ) := ⋃ x ∈ A_int, heckeCube q x
    have hdisj_int : (A_int : Set Cyc5).PairwiseDisjoint (heckeCube q) := by
      intro x hx y hy hne
      have hxr : (q : Cyc5) ∣ (x - r) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).2
      have hyr : (q : Cyc5) ∣ (y - r) :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1).2
      exact heckeCube_disjoint hxr hyr hne
    have hUint_sub : U_int ⊆ S := by
      intro y hy
      rcases Set.mem_iUnion₂.mp hy with ⟨x, hx, hyx⟩
      exact (Finset.mem_filter.mp hx).2.1 hyx
    have hS_diff_sub : S \ U_int ⊆ ⋃ x ∈ A_bdy, heckeCube q x := by
      intro y ⟨hyS, hy_not⟩
      rcases Set.mem_iUnion₂.mp (hS_cover hyS) with ⟨x, hxA, hyx⟩
      have hx_not_int : x ∉ A_int := fun hxI => hy_not (Set.mem_biUnion hxI hyx)
      exact Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hxA, hx_not_int⟩) hyx
    have hmeas_S : MeasurableSet S := by
      set Box := heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b
      have hBox_sub : Box ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
        intro p hp
        have h0 := hp 0 (Set.mem_univ 0)
        have h2 := hp 2 (Set.mem_univ 2)
        have h3 := hp 3 (Set.mem_univ 3)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h2 h3
        exact ⟨lt_of_le_of_lt hN1 h0.1, le_trans h1a h2.1,
          lt_of_lt_of_le h2.2 (le_trans h1b (by linarith [Real.pi_pos])),
          le_trans h2a h3.1, lt_of_lt_of_le h3.2 h2b⟩
      exact heckeLinEquiv.toContinuousLinearMap.continuous.measurable
        (MeasureTheory.measurable_image_of_fderivWithin
          (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
          (fun p hp => (hasFDerivAt_heckePolar (hBox_sub hp).1).hasFDerivWithinAt)
          (injOn_heckePolar.mono hBox_sub))
    have hmeas_Uint : MeasurableSet U_int :=
      MeasurableSet.biUnion A_int.countable_toSet (fun x _ => measurableSet_heckeCube q x)
    have hpsi_meas : Measurable (fun y : Fin 4 → ℝ => heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) := by
      have h1 : Measurable heckeEmb1 := by
        unfold heckeEmb1; fun_prop
      have h2 : Measurable heckeEmb2 := by
        unfold heckeEmb2; fun_prop
      have hpsi : Measurable (fun p : ℂ × ℂ => heckePsiC lam k1 k2 p.1 p.2) := by
        unfold heckePsiC
        refine Measurable.ite ?_ measurable_const ?_
        · exact (measurableSet_singleton (0 : ℂ)).preimage measurable_fst |>.union
            ((measurableSet_singleton (0 : ℂ)).preimage measurable_snd)
        · fun_prop
      exact hpsi.comp (h1.prodMk h2)
    have hpsi_int_S : IntegrableOn (fun y : Fin 4 → ℝ => heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) S volume := by
      refine IntegrableOn.of_bound (by rw [hvolS]; exact ENNReal.ofReal_lt_top)
        hpsi_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun y => heckePsiC_norm_le_one lam k1 k2 _ _)
    -- Split ∫_S = ∫_{U_int} + ∫_{S \ U_int}
    have hint_split :
        (∫ y in S, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) =
        (∑ x ∈ A_int, ∫ y in heckeCube q x, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) +
        (∫ y in S \ U_int, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) := by
      have hS_eq : S = U_int ∪ (S \ U_int) := (Set.union_diff_cancel hUint_sub).symm
      conv_lhs => rw [hS_eq]
      rw [MeasureTheory.setIntegral_union disjoint_sdiff_self_right (hmeas_S.diff hmeas_Uint)
        (hpsi_int_S.mono_set hUint_sub) (hpsi_int_S.mono_set Set.diff_subset)]
      congr 1
      exact MeasureTheory.integral_biUnion_finset A_int (fun x _ => measurableSet_heckeCube q x)
        hdisj_int (fun x hx => hpsi_int_S.mono_set ((Set.subset_biUnion_of_mem hx).trans hUint_sub))
    -- Bound the oscillation on each interior cube x ∈ A_int
    have hosc_sum :
        ‖(∑ x ∈ A_int, heckePsi lam k1 k2 x) -
          (1 / ((q : ℝ) ^ 4 : ℂ)) *
            (∑ x ∈ A_int, ∫ y in heckeCube q x, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤
          10 ^ 5 * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by
      have hq4_ne : ((q : ℝ) ^ 4 : ℂ) ≠ 0 := by exact_mod_cast (pow_ne_zero 4 hqpos.ne')
      have hrew : (∑ x ∈ A_int, heckePsi lam k1 k2 x) -
          (1 / ((q : ℝ) ^ 4 : ℂ)) *
            (∑ x ∈ A_int, ∫ y in heckeCube q x, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) =
          (1 / ((q : ℝ) ^ 4 : ℂ)) * ∑ x ∈ A_int,
            ∫ y in heckeCube q x, (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hvol_c : volume (heckeCube q x) = ENNReal.ofReal ((q : ℝ) ^ 4) := volume_heckeCube q x
        have hconst : (∫ _y in heckeCube q x, heckePsi lam k1 k2 x) =
            ((q : ℝ) ^ 4 : ℂ) * heckePsi lam k1 k2 x := by
          rw [MeasureTheory.setIntegral_const, Measure.real, hvol_c,
            ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
          push_cast; rfl
        have hint_c : IntegrableOn (fun y : Fin 4 → ℝ => heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))
            (heckeCube q x) volume :=
          hpsi_int_S.mono_set ((Set.subset_biUnion_of_mem hx).trans hUint_sub)
        rw [MeasureTheory.integral_sub (integrableOn_const (by rw [hvol_c]; exact ENNReal.ofReal_ne_top)) hint_c,
          hconst, mul_sub, ← mul_assoc, one_div_mul_cancel hq4_ne, one_mul]
      rw [hrew, norm_mul, norm_div, norm_one, show ‖((q : ℝ) ^ 4 : ℂ)‖ = (q : ℝ) ^ 4 by
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      -- Pointwise Lipschitz bound on each y ∈ heckeCube q x for x ∈ A_int
      have hpt : ∀ x ∈ A_int, ∀ y ∈ heckeCube q x,
          ‖heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖ ≤
            64 * M_param * (q : ℝ) * (‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2) ^ (-(1 / 4 : ℝ)) := by
        intro x hx y hy
        have hxI := Finset.mem_filter.mp hx
        have hyS := hxI.2.1 hy
        have hSy := (mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b y).mp hyS
        have h1p : 0 < ‖heckeEmb1 y‖ := norm_pos_iff.mpr hSy.1
        have h2p : 0 < ‖heckeEmb2 y‖ := norm_pos_iff.mpr hSy.2.1
        set uy := ‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2
        have huy_pos : 0 < uy := mul_pos (sq_pos_of_pos h1p) (sq_pos_of_pos h2p)
        have huy4_pos : 0 < uy ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos huy_pos _
        have huy4_pow4 : (uy ^ (1 / 4 : ℝ)) ^ 4 = uy := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul huy_pos.le]; norm_num
        have hge1 : 1 ≤ ‖heckeEmb1 y‖ / ‖heckeEmb2 y‖ := by
          have : 0 ≤ Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) := le_trans hv1 hSy.2.2.2.2.1
          rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log (div_pos h1p h2p)] at this
        have hlt2 : ‖heckeEmb1 y‖ / ‖heckeEmb2 y‖ < phi ^ 2 := by
          have : Real.log (‖heckeEmb1 y‖ / ‖heckeEmb2 y‖) < 2 * Real.log phi :=
            lt_of_lt_of_le hSy.2.2.2.2.2.1 hv2
          have hex := Real.exp_lt_exp.mpr this
          rw [Real.exp_log (div_pos h1p h2p)] at hex
          have hp2 : Real.exp (2 * Real.log phi) = phi ^ 2 := by
            rw [show 2 * Real.log phi = ((2 : ℕ) : ℝ) * Real.log phi by norm_num,
              ← Real.log_pow, Real.exp_log (sq_pos_of_pos phi_pos)]
          rwa [hp2] at hex
        have hy1_ge : uy ^ (1 / 4 : ℝ) ≤ ‖heckeEmb1 y‖ := by
          have h4 : (uy ^ (1 / 4 : ℝ)) ^ 4 ≤ ‖heckeEmb1 y‖ ^ 4 := by
            rw [huy4_pow4]
            have hle : ‖heckeEmb2 y‖ ≤ ‖heckeEmb1 y‖ := (one_le_div h2p).mp hge1
            have hsq : ‖heckeEmb2 y‖ ^ 2 ≤ ‖heckeEmb1 y‖ ^ 2 := by nlinarith only [hle, h2p]
            dsimp [uy]
            have := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖heckeEmb1 y‖)
            linarith only [this]
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) h1p.le h4
        have hy2_ge : (1 / 2 : ℝ) * uy ^ (1 / 4 : ℝ) ≤ ‖heckeEmb2 y‖ := by
          have h4 : ((1 / 2 : ℝ) * uy ^ (1 / 4 : ℝ)) ^ 4 ≤ ‖heckeEmb2 y‖ ^ 4 := by
            rw [mul_pow, huy4_pow4]
            have hphi2 : phi ^ 2 < 4 := by rw [phi_sq]; linarith only [phi_bounds.2]
            have h1lt : ‖heckeEmb1 y‖ < 4 * ‖heckeEmb2 y‖ := by
              have h := (div_lt_iff₀ h2p).mp hlt2; nlinarith only [h, hphi2, h2p]
            have hsq : ‖heckeEmb1 y‖ ^ 2 ≤ 16 * ‖heckeEmb2 y‖ ^ 2 := by nlinarith only [h1lt, h1p, h2p]
            dsimp [uy]
            have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖heckeEmb2 y‖)
            linarith only [this]
          exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) h2p.le h4
        have hdy := heckeEmb_sub_le_of_mem_heckeCube hy
        have hx1_ge : (1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ) ≤ ‖emb1 x‖ := by
          have htri := norm_sub_norm_le (heckeEmb1 y) (emb1 x)
          linarith [hdy.1, hxI.2.2.1, hy1_ge]
        have hx2_ge : (1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ) ≤ ‖emb2 x‖ := by
          have htri := norm_sub_norm_le (heckeEmb2 y) (emb2 x)
          linarith [hdy.2, hxI.2.2.2, hy2_ge]
        have hlip := heckePsiC_lipschitz lam k1 k2 (by positivity : 0 < (1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ))
          (w1 := emb1 x) (w1' := heckeEmb1 y) (w2 := emb2 x) (w2' := heckeEmb2 y)
          hx1_ge (by linarith only [hy1_ge, huy4_pos]) hx2_ge (by linarith only [hy2_ge, huy4_pos])
        have hinv : ((1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ))⁻¹ = 4 * uy ^ (-(1 / 4 : ℝ)) := by
          rw [mul_inv, Real.rpow_neg huy_pos.le]; norm_num
        calc ‖heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖
            ≤ 2 * (|lam| + |(k1 : ℝ)| + |(k2 : ℝ)|) *
                (‖emb1 x - heckeEmb1 y‖ + ‖emb2 x - heckeEmb2 y‖) / ((1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ)) := hlip
          _ ≤ 2 * M_param * (4 * (q : ℝ) + 4 * (q : ℝ)) / ((1 / 4 : ℝ) * uy ^ (1 / 4 : ℝ)) := by
              have h1 : ‖emb1 x - heckeEmb1 y‖ ≤ 4 * (q : ℝ) := by rw [norm_sub_rev]; exact hdy.1
              have h2 : ‖emb2 x - heckeEmb2 y‖ ≤ 4 * (q : ℝ) := by rw [norm_sub_rev]; exact hdy.2
              have h3 : |lam| + |(k1 : ℝ)| + |(k2 : ℝ)| ≤ M_param := by dsimp [M_param]; linarith
              gcongr
          _ = 64 * M_param * (q : ℝ) * uy ^ (-(1 / 4 : ℝ)) := by rw [div_eq_mul_inv, hinv]; ring
      -- Integrate pointwise bound over U_int ⊆ S ⊆ heckePrimarySet N2
      have hS_sub_prim : S ⊆ heckePrimarySet N2 := by
        intro y hy
        have hSy := (mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b y).mp hy
        rw [heckePrimarySet, mem_heckeSectorSet_iff le_rfl le_rfl (by linarith [Real.pi_pos]) le_rfl le_rfl]
        exact ⟨hSy.1, hSy.2.1, lt_of_le_of_lt hN1 hSy.2.2.1, hSy.2.2.2.1,
          le_trans hv1 hSy.2.2.2.2.1, lt_of_lt_of_le hSy.2.2.2.2.2.1 hv2,
          le_trans h1a hSy.2.2.2.2.2.2.1, lt_of_lt_of_le hSy.2.2.2.2.2.2.2.1 h1b,
          le_trans h2a hSy.2.2.2.2.2.2.2.2.1, lt_of_lt_of_le hSy.2.2.2.2.2.2.2.2.2 h2b⟩
      have hsum_int_le :
          ‖∑ x ∈ A_int, ∫ y in heckeCube q x, (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤
            64 * M_param * (q : ℝ) * ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ)) := by
        have hstep_enn :
            ENNReal.ofReal ‖∑ x ∈ A_int, ∫ y in heckeCube q x,
              (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤
            ENNReal.ofReal (64 * M_param * (q : ℝ) * ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ))) := by
          calc ENNReal.ofReal ‖∑ x ∈ A_int, ∫ y in heckeCube q x,
                  (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖
              ≤ ENNReal.ofReal (∑ x ∈ A_int, ‖∫ y in heckeCube q x,
                  (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖) :=
                ENNReal.ofReal_le_ofReal (norm_sum_le _ _)
            _ = ∑ x ∈ A_int, ENNReal.ofReal ‖∫ y in heckeCube q x,
                  (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ :=
                ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)
            _ ≤ ∑ x ∈ A_int, ∫⁻ y in heckeCube q x,
                  ENNReal.ofReal ‖heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖ := by
                refine Finset.sum_le_sum fun x _ => ?_
                simp_rw [ofReal_norm_eq_enorm]
                exact MeasureTheory.enorm_integral_le_lintegral_enorm _
            _ ≤ ∑ x ∈ A_int, ∫⁻ y in heckeCube q x,
                  ENNReal.ofReal (64 * M_param * (q : ℝ)) *
                    ENNReal.ofReal ((‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2) ^ (-(1 / 4 : ℝ))) := by
                refine Finset.sum_le_sum fun x hx => ?_
                refine MeasureTheory.setLIntegral_mono' (measurableSet_heckeCube q x) fun y hy => ?_
                rw [← ENNReal.ofReal_mul (by positivity)]
                exact ENNReal.ofReal_le_ofReal (hpt x hx y hy)
            _ = ∫⁻ y in U_int, ENNReal.ofReal (64 * M_param * (q : ℝ)) *
                  ENNReal.ofReal ((‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2) ^ (-(1 / 4 : ℝ))) :=
                (MeasureTheory.lintegral_biUnion_finset hdisj_int (fun x _ => measurableSet_heckeCube q x) _).symm
            _ ≤ ∫⁻ y in heckePrimarySet N2, ENNReal.ofReal (64 * M_param * (q : ℝ)) *
                  ENNReal.ofReal ((‖heckeEmb1 y‖ ^ 2 * ‖heckeEmb2 y‖ ^ 2) ^ (-(1 / 4 : ℝ))) :=
                MeasureTheory.lintegral_mono_set (hUint_sub.trans hS_sub_prim)
            _ = ENNReal.ofReal (64 * M_param * (q : ℝ)) *
                  ENNReal.ofReal ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ)) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_u_neg_quarter_primarySet hN2pos.le]
            _ = ENNReal.ofReal (64 * M_param * (q : ℝ) * ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ))) :=
                (ENNReal.ofReal_mul (by positivity)).symm
        have hrhs_nn : 0 ≤ 64 * M_param * (q : ℝ) * ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ)) :=
          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) cyc5Rho_pos.le) (by positivity))
        exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hstep_enn
      have hrho_le : cyc5Rho ≤ 2 := by
        unfold cyc5Rho
        have hpi4 : Real.pi ≤ 4 := Real.pi_lt_four.le
        have hlog1 : Real.log phi ≤ 1 := by
          have h1 : phi ≤ Real.exp 1 := by linarith only [phi_bounds.2, Real.add_one_le_exp (1 : ℝ)]
          calc Real.log phi ≤ Real.log (Real.exp 1) := Real.log_le_log phi_pos h1
            _ = 1 := Real.log_exp 1
        have h5 : (2 : ℝ) ≤ Real.sqrt 5 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        rw [div_le_iff₀ (by positivity)]
        nlinarith only [hpi4, hlog1, h5, Real.pi_pos, Real.log_pos phi_gt_one]
      calc (1 / (q : ℝ) ^ 4) * ‖∑ x ∈ A_int, ∫ y in heckeCube q x,
              (heckePsi lam k1 k2 x - heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖
          ≤ (1 / (q : ℝ) ^ 4) * (64 * M_param * (q : ℝ) * ((4 / 3 : ℝ) * cyc5Rho * N2 ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_int_le (by positivity)
        _ = ((256 / 3 : ℝ) * cyc5Rho) * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by field_simp; ring
        _ ≤ 10 ^ 5 * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by
            have hnn : 0 ≤ M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by positivity
            nlinarith only [hrho_le, hnn]
    -- Key Step 3: Combine interior oscillation + boundary points (P \ A_int ⊆ A_bdy) + boundary integral (S \ U_int ⊆ ⋃ A_bdy)
    have hP_diff_sub : P \ A_int ⊆ A_bdy := Finset.sdiff_subset_sdiff hP_sub_A le_rfl
    have hsum_P_split : (∑ x ∈ P, heckePsi lam k1 k2 x) =
        (∑ x ∈ A_int, heckePsi lam k1 k2 x) + (∑ x ∈ P \ A_int, heckePsi lam k1 k2 x) := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hA_int_sub_P]
    have hPbdy_norm : ‖∑ x ∈ P \ A_int, heckePsi lam k1 k2 x‖ ≤ 10 ^ 8 * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by
      calc ‖∑ x ∈ P \ A_int, heckePsi lam k1 k2 x‖
          ≤ ∑ x ∈ P \ A_int, ‖heckePsi lam k1 k2 x‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ P \ A_int, (1 : ℝ) := Finset.sum_le_sum fun x _ => heckePsi_norm_le_one lam k1 k2 x
        _ = ((P \ A_int).card : ℝ) := by simp
        _ ≤ (A_bdy.card : ℝ) := by exact_mod_cast Finset.card_le_card hP_diff_sub
        _ ≤ 10 ^ 8 * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := hAbdy_card
    have hint_bdy_norm : ‖(1 / ((q : ℝ) ^ 4 : ℂ)) *
        (∫ y in S \ U_int, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))‖ ≤
          10 ^ 8 * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := by
      have hdisj_bdy : (A_bdy : Set Cyc5).PairwiseDisjoint (heckeCube q) := by
        intro x hx y hy hne
        have hxr : (q : Cyc5) ∣ (x - r) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1).2
        have hyr : (q : Cyc5) ∣ (y - r) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).1).2
        exact heckeCube_disjoint hxr hyr hne
      have hvol_diff : volume (S \ U_int) ≤ ENNReal.ofReal ((A_bdy.card : ℝ) * (q : ℝ) ^ 4) := by
        refine (measure_mono hS_diff_sub).trans_eq ?_
        rw [MeasureTheory.measure_biUnion_finset hdisj_bdy (fun x _ => measurableSet_heckeCube q x)]
        simp only [volume_heckeCube, Finset.sum_const, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hle_int := MeasureTheory.norm_setIntegral_le_of_norm_le_const
        (lt_of_le_of_lt hvol_diff ENNReal.ofReal_lt_top)
        (fun y _ => heckePsiC_norm_le_one lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))
      have hreal_vol : volume.real (S \ U_int) ≤ (A_bdy.card : ℝ) * (q : ℝ) ^ 4 := by
        rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (A_bdy.card : ℝ) * (q : ℝ) ^ 4)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_diff
      rw [norm_mul, norm_div, norm_one, show ‖((q : ℝ) ^ 4 : ℂ)‖ = (q : ℝ) ^ 4 by
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]]
      calc (1 / (q : ℝ) ^ 4) * ‖∫ y in S \ U_int, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)‖
          ≤ (1 / (q : ℝ) ^ 4) * ((A_bdy.card : ℝ) * (q : ℝ) ^ 4) := by
            rw [one_mul] at hle_int
            exact mul_le_mul_of_nonneg_left (hle_int.trans hreal_vol) (by positivity)
        _ = (A_bdy.card : ℝ) := by field_simp
        _ ≤ 10 ^ 8 * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) := hAbdy_card
    -- Final triangle inequality
    rw [hsum_P_split, hint_split, mul_add]
    have hsplit_eq :
        ((∑ x ∈ A_int, heckePsi lam k1 k2 x) + ∑ x ∈ P \ A_int, heckePsi lam k1 k2 x) -
        ((1 / ((q : ℝ) ^ 4 : ℂ)) * (∑ x ∈ A_int, ∫ y in heckeCube q x, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) +
         (1 / ((q : ℝ) ^ 4 : ℂ)) * ∫ y in S \ U_int, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y)) =
        ((∑ x ∈ A_int, heckePsi lam k1 k2 x) -
          (1 / ((q : ℝ) ^ 4 : ℂ)) * (∑ x ∈ A_int, ∫ y in heckeCube q x, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y))) +
        (∑ x ∈ P \ A_int, heckePsi lam k1 k2 x) -
        (1 / ((q : ℝ) ^ 4 : ℂ)) * ∫ y in S \ U_int, heckePsiC lam k1 k2 (heckeEmb1 y) (heckeEmb2 y) := by ring
    rw [hsplit_eq]
    have hbig_le : (10 ^ 5 * M_param + 10 ^ 8 + 10 ^ 8) * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) ≤
        max C_small C_big * M_param * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
      have hC : C_big ≤ max C_small C_big := le_max_right _ _
      have hnn : 0 ≤ N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 := by positivity
      have h1 : 10 ^ 5 * M_param + 10 ^ 8 + 10 ^ 8 ≤ C_big * M_param := by dsimp [C_big]; linarith only [hM_ge1]
      have h2 : C_big * M_param ≤ max C_small C_big * M_param :=
        mul_le_mul_of_nonneg_right hC (by linarith only [hM_ge1])
      have h3 : (10 ^ 5 * M_param + 10 ^ 8 + 10 ^ 8) * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) ≤
          (max C_small C_big * M_param) * (N2 ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) hnn
      have h4 : 0 ≤ max C_small C_big * M_param := by positivity
      exact h3.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h4)
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hosc_sum, hPbdy_norm, hint_bdy_norm, hbig_le]

/-! ### Section 5: Exported Lattice-Point Counting Theorems -/

open Classical in
/-- Weighted residue-class primary ball count with `O((1 + |λ| + |k₁| + |k₂|) (X^(3/4)/q³ + 1))` error. -/
theorem hecke_weighted_primaryBall_count :
    ∃ C_lat : ℝ, 0 < C_lat ∧
      ∀ (q : ℕ), 1 ≤ q → ∀ (r : Cyc5) (lam : ℝ) (k1 k2 : ℤ) (X : ℝ), 1 ≤ X →
        ‖(∑ x ∈ (cPrimaryBall ⌊X⌋₊).filter (fun x => (q : Cyc5) ∣ (x - r)), heckePsi lam k1 k2 x) -
          (1 / ((q : ℝ) ^ 4 : ℂ)) * heckePrimaryIntegral X lam k1 k2‖ ≤
          C_lat * (1 + |lam| + |(k1 : ℝ)| + |(k2 : ℝ)|) * (X ^ (3 / 4 : ℝ) / (q : ℝ) ^ 3 + 1) := by
  obtain ⟨C, hC, h⟩ := hecke_weighted_sector_count
  refine ⟨C, hC, fun q hq r lam k1 k2 X hX => ?_⟩
  have hsec_eq : cPrimarySector 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
      cPrimaryBall ⌊X⌋₊ := by
    ext x
    rw [mem_cPrimarySector_iff le_rfl (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl,
        show heckeSectorSet 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) = heckePrimarySet X from rfl,
        mem_heckePrimarySet_coord_iff (by linarith), mem_cPrimaryBall, Nat.le_floor_iff (by linarith)]
  have h1 := h q hq r lam k1 k2 0 X 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)
    le_rfl (by linarith) hX le_rfl (by linarith [Real.log_pos phi_gt_one]) le_rfl
    le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl
  rw [hsec_eq] at h1
  change ‖_ - (1 / ((q : ℝ) ^ 4 : ℂ)) * ∫ y in heckePrimarySet X, _‖ ≤ _ at h1
  rwa [integral_heckePsiC_primarySet (by linarith) lam k1 k2] at h1

/-- Sharp 4D sector lattice-point count `|#(sector ∩ Cyc5) - Vol(sector)| ≤ C_sec * N₂^(3/4)`. -/
theorem hecke_sector_lattice_count :
    ∃ C_sec : ℝ, 0 < C_sec ∧
      ∀ (N1 N2 v1 v2 th1a th1b th2a th2b : ℝ),
        0 ≤ N1 → N1 ≤ N2 → 1 ≤ N2 →
        0 ≤ v1 → v1 ≤ v2 → v2 ≤ 2 * Real.log phi →
        0 ≤ th1a → th1a ≤ th1b → th1b ≤ 2 * Real.pi / 10 →
        0 ≤ th2a → th2a ≤ th2b → th2b ≤ 2 * Real.pi →
        |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
          heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| ≤
          C_sec * N2 ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, h⟩ := hecke_weighted_sector_count
  refine ⟨2 * C, by positivity, fun N1 N2 v1 v2 th1a th1b th2a th2b hN1 hN12 hN2 hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b => ?_⟩
  have h1 := h 1 le_rfl 0 0 0 0 N1 N2 v1 v2 th1a th1b th2a th2b hN1 hN12 hN2 hv1 hv12 hv2 h1a h1ab h1b h2a h2ab h2b
  classical
  have hfilt : (cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).filter (fun x => ((1 : ℕ) : Cyc5) ∣ (x - 0)) =
      cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b := by
    ext x; simp
  have hsum : (∑ x ∈ cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b, heckePsi 0 0 0 x) =
      ((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℂ) := by
    have : ∀ x ∈ cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b, heckePsi 0 0 0 x = 1 := fun x hx => by
      have hp := (mem_cPrimaryBall.mp (Finset.mem_filter.mp hx).1).1
      exact heckePsi_zero_params hp.1
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hint : (∫ y in heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b,
      heckePsiC 0 0 0 (heckeEmb1 y) (heckeEmb2 y)) =
      (heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b : ℂ) := by
    have hcongr : ∀ y ∈ heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b,
        heckePsiC 0 0 0 (heckeEmb1 y) (heckeEmb2 y) = 1 := by
      intro y hy
      have hSy := (mem_heckeSectorSet_iff hN1 h1a (le_trans h1b (by linarith [Real.pi_pos])) h2a h2b y).mp hy
      exact heckePsiC_zero_params hSy.1 hSy.2.1
    have hmeas : MeasurableSet (heckeSectorSet N1 N2 v1 v2 th1a th1b th2a th2b) := by
      set Box := heckeParamBox N1 N2 v1 v2 th1a th1b th2a th2b
      have hBox_sub : Box ⊆ {p : Fin 4 → ℝ | 0 < p 0 ∧ 0 ≤ p 2 ∧ p 2 < 2 * Real.pi ∧ 0 ≤ p 3 ∧ p 3 < 2 * Real.pi} := by
        intro p hp
        have h0 := hp 0 (Set.mem_univ 0)
        have h2 := hp 2 (Set.mem_univ 2)
        have h3 := hp 3 (Set.mem_univ 3)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Set.mem_Ioc, Set.mem_Ico] at h0 h2 h3
        exact ⟨lt_of_le_of_lt hN1 h0.1, le_trans h1a h2.1,
          lt_of_lt_of_le h2.2 (le_trans h1b (by linarith [Real.pi_pos])),
          le_trans h2a h3.1, lt_of_lt_of_le h3.2 h2b⟩
      exact heckeLinEquiv.toContinuousLinearMap.continuous.measurable
        (MeasureTheory.measurable_image_of_fderivWithin
          (measurableSet_heckeParamBox _ _ _ _ _ _ _ _)
          (fun p hp => (hasFDerivAt_heckePolar (hBox_sub hp).1).hasFDerivWithinAt)
          (injOn_heckePolar.mono hBox_sub))
    rw [MeasureTheory.setIntegral_congr_fun hmeas hcongr, MeasureTheory.setIntegral_const,
      Measure.real, volume_heckeSectorSet hN1 hN12 hv12 h1a h1ab (le_trans h1b (by linarith [Real.pi_pos])) h2a h2ab h2b,
      ENNReal.toReal_ofReal (heckeSectorVol_nonneg hN12 hv12 h1ab h2ab), Complex.real_smul, mul_one]
  rw [hfilt, hsum, hint] at h1
  simp only [Nat.cast_one, Complex.ofReal_one, one_pow, div_one, one_mul, abs_zero, Int.cast_zero, add_zero] at h1
  have hnorm : ‖(((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) : ℂ) -
      (heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b : ℂ)‖ =
      |((cPrimarySector N1 N2 v1 v2 th1a th1b th2a th2b).card : ℝ) -
        heckeSectorVol N1 N2 v1 v2 th1a th1b th2a th2b| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [← Complex.ofReal_natCast, hnorm] at h1
  have h1le : (1 : ℝ) ≤ N2 ^ (3 / 4 : ℝ) := Real.one_le_rpow hN2 (by norm_num)
  nlinarith only [h1, h1le, hC]

/-- Linear upper bound on the number of primary elements of norm `≤ N`. -/
theorem card_cPrimaryBall_le :
    ∃ C_ball : ℝ, 0 < C_ball ∧ ∀ N : ℕ, ((cPrimaryBall N).card : ℝ) ≤ C_ball * (N : ℝ) := by
  obtain ⟨C, hC, h⟩ := hecke_sector_lattice_count
  refine ⟨cyc5Rho + C, by linarith [cyc5Rho_pos], fun N => ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hemp : cPrimaryBall 0 = ∅ := by
      ext x; simp only [mem_cPrimaryBall, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hle⟩
      have hpos := cyc5Norm_pos hp.1
      omega
    simp [hemp]
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsec_eq : cPrimarySector 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
        cPrimaryBall N := by
      ext x
      rw [mem_cPrimarySector_iff le_rfl (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl,
          show heckeSectorSet 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
            heckePrimarySet (N : ℝ) from rfl,
          mem_heckePrimarySet_coord_iff (by linarith), mem_cPrimaryBall]
      simp
    have h1 := h 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)
      le_rfl (by linarith) hN1 le_rfl (by linarith [Real.log_pos phi_gt_one]) le_rfl
      le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl
    rw [hsec_eq] at h1
    have hvol : heckeSectorVol 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
        cyc5Rho * (N : ℝ) := by
      unfold heckeSectorVol
      have hlog : 2 * Real.log phi ≠ 0 := by linarith [Real.log_pos phi_gt_one]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hpi10 : 2 * Real.pi / 10 ≠ 0 := by positivity
      simp only [sub_zero, div_self hlog, div_self hpi10, div_self hpi, mul_one]
    rw [hvol] at h1
    have hpow : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (3 / 4 : ℝ) ≤ 1)
    have h2 := (abs_le.mp h1).2
    nlinarith

/-- Divergence of `∑_{x primary} N(x)⁻¹` (used in Landau's proof that `L_K(1, χ) ≠ 0`). -/
theorem sum_inv_cyc5Norm_unbounded :
    ∀ M : ℝ, ∃ N : ℕ, M < ∑ x ∈ cPrimaryBall N, ((cyc5Norm x : ℝ)⁻¹) := by
  obtain ⟨C, hC, h⟩ := hecke_sector_lattice_count
  -- For sufficiently large k, each dyadic shell (2^k, 2^(k+1)] has ≥ (cyc5Rho/4) * 2^k primary elements!
  have hball_asymp : ∀ N : ℕ, 1 ≤ N →
      |((cPrimaryBall N).card : ℝ) - cyc5Rho * (N : ℝ)| ≤ C * (N : ℝ) ^ (3 / 4 : ℝ) := by
    intro N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hsec_eq : cPrimarySector 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
        cPrimaryBall N := by
      ext x
      rw [mem_cPrimarySector_iff le_rfl (by linarith) le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl,
          show heckeSectorSet 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
            heckePrimarySet (N : ℝ) from rfl,
          mem_heckePrimarySet_coord_iff (by linarith), mem_cPrimaryBall]
      simp
    have h1 := h 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi)
      le_rfl (by linarith) hN1 le_rfl (by linarith [Real.log_pos phi_gt_one]) le_rfl
      le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl
    rw [hsec_eq] at h1
    have hvol : heckeSectorVol 0 (N : ℝ) 0 (2 * Real.log phi) 0 (2 * Real.pi / 10) 0 (2 * Real.pi) =
        cyc5Rho * (N : ℝ) := by
      unfold heckeSectorVol
      have hlog : 2 * Real.log phi ≠ 0 := by linarith [Real.log_pos phi_gt_one]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      have hpi10 : 2 * Real.pi / 10 ≠ 0 := by positivity
      simp only [sub_zero, div_self hlog, div_self hpi10, div_self hpi, mul_one]
    rwa [hvol] at h1
  -- Pick k0 so large that 4 * C / (2^k0)^(1/4) ≤ cyc5Rho / 2
  have hrho : 0 < cyc5Rho := cyc5Rho_pos
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, (16 * C / cyc5Rho) ^ 4 ≤ (2 : ℝ) ^ k0 := by
    obtain ⟨k0, hk0⟩ := exists_nat_gt ((16 * C / cyc5Rho) ^ 4)
    refine ⟨k0, hk0.le.trans ?_⟩
    have hlt : k0 < 2 ^ k0 := Nat.lt_two_pow_self
    exact_mod_cast hlt.le
  -- Each shell (2^k, 2^(k+1)] for k ≥ k0 contributes ≥ cyc5Rho / 4 to ∑ N(x)⁻¹!
  have hshell : ∀ k : ℕ, k0 ≤ k →
      cyc5Rho / 4 ≤ ∑ x ∈ cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k), ((cyc5Norm x : ℝ)⁻¹) := by
    intro k hk
    have hpow_ge : (16 * C / cyc5Rho) ^ 4 ≤ (2 : ℝ) ^ k :=
      hk0.trans (pow_le_pow_right₀ (by norm_num) hk)
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k_rpow : ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) ≥ 16 * C / cyc5Rho := by
      have h4 : (16 * C / cyc5Rho) ^ 4 ≤ (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ 4 := by
        have hpow4 : (((2 : ℝ) ^ k) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (2 : ℝ) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h2k_pos.le]; norm_num
        rw [hpow4]; exact hpow_ge
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) h4
    have h1 := hball_asymp (2 ^ k) (Nat.one_le_pow k 2 (by norm_num))
    have h2 := hball_asymp (2 ^ (k + 1)) (Nat.one_le_pow (k + 1) 2 (by norm_num))
    have hsub : cPrimaryBall (2 ^ k) ⊆ cPrimaryBall (2 ^ (k + 1)) := by
      intro x hx; rw [mem_cPrimaryBall] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))⟩
    have hcard_diff : ((cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k)).card : ℝ) =
        ((cPrimaryBall (2 ^ (k + 1))).card : ℝ) - ((cPrimaryBall (2 ^ k)).card : ℝ) := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h2k1_rpow : (((2 ^ (k + 1) : ℕ) : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ, mul_comm _ (2 : ℝ),
        Real.mul_rpow (by norm_num) h2k_pos.le]
      have h2le : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
      nlinarith [Real.rpow_nonneg h2k_pos.le (3 / 4 : ℝ)]
    have hC_small : 3 * C * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) ≤ (cyc5Rho / 2) * (2 : ℝ) ^ k := by
      have hmul : ((2 : ℝ) ^ k) ^ (1 / 4 : ℝ) * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) = (2 : ℝ) ^ k := by
        rw [← Real.rpow_add h2k_pos]; norm_num
      have hstep : 16 * C * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) ≤ cyc5Rho * (2 : ℝ) ^ k := by
        have := mul_le_mul_of_nonneg_right h2k_rpow (Real.rpow_nonneg h2k_pos.le (3 / 4 : ℝ))
        rw [div_mul_eq_mul_div, div_le_iff₀ hrho] at this
        rw [hmul] at this; linarith
      nlinarith [Real.rpow_nonneg h2k_pos.le (3 / 4 : ℝ)]
    have hcard_lo : (cyc5Rho / 2) * (2 : ℝ) ^ k ≤ ((cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k)).card : ℝ) := by
      rw [hcard_diff]
      have ha1 := (abs_le.mp h1).2
      have ha2 := (abs_le.mp h2).1
      have hcast1 : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
      have hcast2 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ k := by push_cast; ring
      rw [hcast1] at ha1
      rw [hcast2] at ha2 h2k1_rpow
      have hC2 : C * (2 * (2 : ℝ) ^ k) ^ (3 / 4 : ℝ) ≤ 2 * C * ((2 : ℝ) ^ k) ^ (3 / 4 : ℝ) := by
        nlinarith only [hC, h2k1_rpow]
      linarith only [ha1, ha2, hC2, hC_small]
    calc cyc5Rho / 4 = ((cyc5Rho / 2) * (2 : ℝ) ^ k) * ((2 * (2 : ℝ) ^ k)⁻¹) := by field_simp; ring
      _ ≤ ((cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k)).card : ℝ) * ((2 * (2 : ℝ) ^ k)⁻¹) := by gcongr
      _ = ∑ _x ∈ cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k), ((2 * (2 : ℝ) ^ k)⁻¹) := by simp
      _ ≤ ∑ x ∈ cPrimaryBall (2 ^ (k + 1)) \ cPrimaryBall (2 ^ k), ((cyc5Norm x : ℝ)⁻¹) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hmem := mem_cPrimaryBall.mp (Finset.mem_sdiff.mp hx).1
          have hpos : (0 : ℝ) < (cyc5Norm x : ℝ) := by exact_mod_cast cyc5Norm_pos hmem.1.1
          have hle : (cyc5Norm x : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
            have : (cyc5Norm x : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hmem.2
            simpa [pow_succ, mul_comm] using this
          exact inv_anti₀ hpos hle
  -- Sum over n shells to exceed any M
  intro M
  let n : ℕ := Nat.ceil (max M 0 / (cyc5Rho / 4)) + 1
  refine ⟨2 ^ (k0 + n), ?_⟩
  have htel : ∀ m : ℕ, (m : ℝ) * (cyc5Rho / 4) ≤ ∑ x ∈ cPrimaryBall (2 ^ (k0 + m)), ((cyc5Norm x : ℝ)⁻¹) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      exact Finset.sum_nonneg fun x _ => inv_nonneg.mpr (Nat.cast_nonneg _)
    | succ m ih =>
      have hsub : cPrimaryBall (2 ^ (k0 + m)) ⊆ cPrimaryBall (2 ^ (k0 + (m + 1))) := by
        intro x hx; rw [mem_cPrimaryBall] at hx ⊢
        exact ⟨hx.1, hx.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
      rw [← Finset.union_sdiff_of_subset hsub, Finset.sum_union disjoint_sdiff_self_right,
          show k0 + (m + 1) = (k0 + m) + 1 by omega]
      have hs := hshell (k0 + m) (Nat.le_add_right k0 m)
      push_cast; linarith
  have hgt : M < (n : ℝ) * (cyc5Rho / 4) := by
    have hc := Nat.le_ceil (max M 0 / (cyc5Rho / 4))
    have h1 : max M 0 ≤ (Nat.ceil (max M 0 / (cyc5Rho / 4)) : ℝ) * (cyc5Rho / 4) :=
      (div_le_iff₀ (by positivity)).mp hc
    have h2 : M ≤ max M 0 := le_max_left M 0
    have hn : (n : ℝ) = (Nat.ceil (max M 0 / (cyc5Rho / 4)) : ℝ) + 1 := by push_cast [n]; rfl
    rw [hn]; nlinarith
  exact lt_of_lt_of_le hgt (htel n)

end Cyc5Mitsui
