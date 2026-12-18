import Conjectures.TriangleLogSaving.Q13.SmoothLSI

namespace TriangleLogSavingQ13

open MeasureTheory Filter
open scoped Topology

noncomputable section

def kern1Raw (m : ℕ) (t : ℝ) : ℝ := (Real.cos (Real.pi * t)) ^ (2 * m)

def kern1Norm (m : ℕ) : ℝ := ∫ t, kern1Raw m t ∂μUnit

def kern1 (m : ℕ) (t : ℝ) : ℝ := kern1Raw m t / kern1Norm m

def kern (n m : ℕ) (x : Fin n → ℝ) : ℝ := ∏ p : Fin n, kern1 m (x p)

def PeriodicCoord {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x q, F (Function.update x q (x q + 1)) = F x

def fractVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun p => Int.fract (x p)

def periodicExt (n : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ := g (fractVec x)

def conv (n m : ℕ) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ z, kern n m (x - z) * g z ∂(μCube n)

lemma kern1Raw_nonneg (m : ℕ) (t : ℝ) : 0 ≤ kern1Raw m t := by
  dsimp only [kern1Raw]
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) m

lemma kern1Raw_contDiff (m : ℕ) : ContDiff ℝ 1 (kern1Raw m) :=
  (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).pow (2 * m)

lemma kern1Raw_periodic (m : ℕ) : Function.Periodic (kern1Raw m) 1 := fun t => by
  dsimp only [kern1Raw]
  rw [mul_add, mul_one, Real.cos_add_pi, pow_mul, neg_sq, ← pow_mul]

lemma kern1Norm_pos (m : ℕ) : 0 < kern1Norm m := by
  have hcont : Continuous (kern1Raw m) := (kern1Raw_contDiff m).continuous
  have hcos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 3), (1 / 2 : ℝ) ^ (2 * m) ≤ kern1Raw m t := fun t ht => by
    have hpi : Real.pi * t ≤ Real.pi / 3 := by nlinarith [Real.pi_pos, ht.2]
    have hcos_ge : 1 / 2 ≤ Real.cos (Real.pi * t) := by
      have h1 : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (by linarith [Real.pi_pos]) hpi
      simpa [Real.cos_pi_div_three] using h1
    dsimp only [kern1Raw]
    exact pow_le_pow_left₀ (by norm_num) hcos_ge (2 * m)
  let c₀ := (1 / 2 : ℝ) ^ (2 * m)
  have hc₀_p : 0 < c₀ := by positivity
  have hmono : (1 / 3 : ℝ) * c₀ ≤ ∫ t in (0 : ℝ)..(1 / 3), kern1Raw m t := by
    have hi : IntervalIntegrable (kern1Raw m) volume 0 (1 / 3) := hcont.intervalIntegrable 0 (1 / 3)
    have hle := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 3)
      intervalIntegrable_const hi fun t ht => hcos t ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact hle
  have h01 : ∫ t in (0 : ℝ)..1, kern1Raw m t =
      (∫ t in (0 : ℝ)..(1 / 3), kern1Raw m t) + ∫ t in (1 / 3 : ℝ)..1, kern1Raw m t :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1 / 3))
      (hcont.intervalIntegrable (1 / 3) 1)).symm
  have h2_nn : 0 ≤ ∫ t in (1 / 3 : ℝ)..1, kern1Raw m t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => kern1Raw_nonneg m t
  have hfull : (1 / 3 : ℝ) * c₀ ≤ kern1Norm m := by
    dsimp only [kern1Norm]
    rw [integral_μUnit_eq_interval, h01]
    linarith
  exact lt_of_lt_of_le (by positivity) hfull

lemma kern1_nonneg (m : ℕ) (t : ℝ) : 0 ≤ kern1 m t :=
  div_nonneg (kern1Raw_nonneg m t) (kern1Norm_pos m).le

lemma kern1_contDiff (m : ℕ) : ContDiff ℝ 1 (kern1 m) :=
  (kern1Raw_contDiff m).div_const _

lemma kern1_periodic (m : ℕ) : Function.Periodic (kern1 m) 1 := fun t => by
  dsimp only [kern1]; rw [kern1Raw_periodic m t]

lemma kern1_integral_eq_one (m : ℕ) : ∫ t, kern1 m t ∂μUnit = 1 := by
  dsimp only [kern1]
  rw [integral_div]
  exact div_self (kern1Norm_pos m).ne'

lemma kern1_concentrate {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    Tendsto (fun m : ℕ => ∫ t in Set.Icc r (1 - r), kern1 m t) atTop (𝓝 0) := by
  have hr2 : r / 2 < r := by linarith
  have hpi_r : Real.pi * r < Real.pi / 2 := by nlinarith [Real.pi_pos, hr1]
  have hpi_r2 : Real.pi * (r / 2) < Real.pi * r := mul_lt_mul_of_pos_left hr2 Real.pi_pos
  let c1 := Real.cos (Real.pi * r)
  let c2 := Real.cos (Real.pi * (r / 2))
  have hc1_nn : 0 ≤ c1 := Real.cos_nonneg_of_mem_Icc
    ⟨by nlinarith [Real.pi_pos, hr0], hpi_r.le⟩
  have hc2_pos : 0 < c2 := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos, hr0], by linarith [Real.pi_pos]⟩
  have hc1_lt_c2 : c1 < c2 :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (by positivity))
      (by linarith [Real.pi_pos, hpi_r]) hpi_r2
  have hraw_bd : ∀ (m : ℕ) (t : ℝ), t ∈ Set.Icc r (1 - r) →
      kern1Raw m t ≤ c1 ^ (2 * m) := fun m t ht => by
    dsimp only [kern1Raw]
    have habs : |Real.cos (Real.pi * t)| ≤ c1 := by
      rcases le_total t (1 / 2) with ht12 | ht12
      · have hnonneg : 0 ≤ Real.cos (Real.pi * t) := Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos, hr0, ht.1], by nlinarith [Real.pi_pos, ht12]⟩
        rw [abs_of_nonneg hnonneg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr0.le)
          (by nlinarith [Real.pi_pos, ht12]) (mul_le_mul_of_nonneg_left ht.1 Real.pi_pos.le)
      · have heq : Real.cos (Real.pi * t) = -Real.cos (Real.pi * (1 - t)) := by
          have h : Real.pi * t = Real.pi - Real.pi * (1 - t) := by ring
          rw [h, Real.cos_pi_sub]
        rw [heq, abs_neg]
        have hnonneg : 0 ≤ Real.cos (Real.pi * (1 - t)) := Real.cos_nonneg_of_mem_Icc
          ⟨by nlinarith [Real.pi_pos, hr0, ht.2], by nlinarith [Real.pi_pos, ht12]⟩
        rw [abs_of_nonneg hnonneg]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr0.le)
          (by nlinarith [Real.pi_pos, ht12])
          (mul_le_mul_of_nonneg_left (by linarith [ht.2]) Real.pi_pos.le)
    have hsq : (Real.cos (Real.pi * t)) ^ 2 ≤ c1 ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hsq m
  have hnorm_lo : ∀ m : ℕ, (r / 2) * c2 ^ (2 * m) ≤ kern1Norm m := fun m => by
    have hcont := (kern1Raw_contDiff m).continuous
    have hlo : ∀ t ∈ Set.Icc (0 : ℝ) (r / 2), c2 ^ (2 * m) ≤ kern1Raw m t := fun t ht => by
      have hc : c2 ≤ Real.cos (Real.pi * t) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht.1)
          (by linarith [hpi_r2, hpi_r]) (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le)
      exact pow_le_pow_left₀ hc2_pos.le hc (2 * m)
    have hmono : (r / 2) * c2 ^ (2 * m) ≤ ∫ t in (0 : ℝ)..(r / 2), kern1Raw m t := by
      have hi0 : IntervalIntegrable (fun _ : ℝ => c2 ^ (2 * m)) volume 0 (r / 2) :=
        intervalIntegrable_const
      have hle := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ r / 2)
        hi0 (hcont.intervalIntegrable 0 (r / 2)) hlo
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact hle
    have h01 : ∫ t in (0 : ℝ)..1, kern1Raw m t =
        (∫ t in (0 : ℝ)..(r / 2), kern1Raw m t) + ∫ t in (r / 2)..1, kern1Raw m t :=
      (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (r / 2))
        (hcont.intervalIntegrable (r / 2) 1)).symm
    have h2_nn : 0 ≤ ∫ t in (r / 2)..1, kern1Raw m t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => kern1Raw_nonneg m t
    dsimp only [kern1Norm]
    rw [integral_μUnit_eq_interval, h01]
    linarith
  have hub : ∀ m : ℕ, ∫ t in Set.Icc r (1 - r), kern1 m t ≤
      (2 / r) * (c1 / c2) ^ (2 * m) := fun m => by
    have hcont : ContinuousOn (kern1 m) (Set.Icc r (1 - r)) :=
      (kern1_contDiff m).continuous.continuousOn
    have hint : IntegrableOn (kern1 m) (Set.Icc r (1 - r)) := hcont.integrableOn_Icc
    have hpt : ∀ t ∈ Set.Icc r (1 - r), kern1 m t ≤ (2 / r) * (c1 / c2) ^ (2 * m) := fun t ht => by
      dsimp only [kern1]
      have hraw := hraw_bd m t ht
      have hnorm := hnorm_lo m
      have hdiv : c1 ^ (2 * m) / ((r / 2) * c2 ^ (2 * m)) = (2 / r) * (c1 / c2) ^ (2 * m) := by
        rw [div_pow]; field_simp [hr0.ne', (pow_pos hc2_pos _).ne']
      calc kern1Raw m t / kern1Norm m
          ≤ c1 ^ (2 * m) / kern1Norm m := div_le_div_of_nonneg_right hraw (kern1Norm_pos m).le
        _ ≤ c1 ^ (2 * m) / ((r / 2) * c2 ^ (2 * m)) :=
            div_le_div_of_nonneg_left (pow_nonneg hc1_nn _) (by positivity) hnorm
        _ = (2 / r) * (c1 / c2) ^ (2 * m) := hdiv
    have hle := setIntegral_mono_on hint (integrableOn_const (C := (2 / r) * (c1 / c2) ^ (2 * m))
      (hs := isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc hpt
    have hmeas : (volume (Set.Icc r (1 - r))).toReal ≤ 1 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      linarith
    have hconst : ∫ _ in Set.Icc r (1 - r), ((2 / r) * (c1 / c2) ^ (2 * m)) =
        (volume (Set.Icc r (1 - r))).toReal * ((2 / r) * (c1 / c2) ^ (2 * m)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [hconst] at hle
    exact hle.trans (mul_le_of_le_one_left (by positivity) hmeas)
  have hnonneg : ∀ m : ℕ, 0 ≤ ∫ t in Set.Icc r (1 - r), kern1 m t := fun m =>
    setIntegral_nonneg measurableSet_Icc fun t _ => kern1_nonneg m t
  have hratio_lt1 : (c1 / c2) ^ 2 < 1 := by
    have h1 : c1 / c2 < 1 := (div_lt_one hc2_pos).mpr hc1_lt_c2
    have h2 : 0 ≤ c1 / c2 := div_nonneg hc1_nn hc2_pos.le
    nlinarith
  have htend : Tendsto (fun m : ℕ => (2 / r) * (c1 / c2) ^ (2 * m)) atTop (𝓝 0) := by
    have hp : Tendsto (fun m : ℕ => ((c1 / c2) ^ 2) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hratio_lt1
    have hp2 : Tendsto (fun m : ℕ => (2 / r) * ((c1 / c2) ^ 2) ^ m) atTop (𝓝 ((2 / r) * 0)) :=
      tendsto_const_nhds.mul hp
    simpa only [mul_zero, ← pow_mul] using hp2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend hnonneg hub

lemma kern_nonneg (n m : ℕ) (x : Fin n → ℝ) : 0 ≤ kern n m x :=
  Finset.prod_nonneg fun p _ => kern1_nonneg m (x p)

lemma kern_contDiff (n m : ℕ) : ContDiff ℝ 1 (kern n m) :=
  contDiff_prod fun p _ => (kern1_contDiff m).comp (contDiff_pi.mp contDiff_id p)

lemma kern_periodic (n m : ℕ) : PeriodicCoord (kern n m) := fun x q => by
  dsimp only [kern]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hpq : p = q
  · subst hpq; simp [Function.update_self, kern1_periodic m (x p)]
  · simp [Function.update_of_ne hpq]

lemma kern_integral_eq_one : ∀ (n m : ℕ), ∫ x, kern n m x ∂(μCube n) = 1
  | 0, m => by
      have huniq : ∀ x : Fin 0 → ℝ, x = 0 := fun x => Subsingleton.elim x 0
      simp [kern, integral_const, probReal_univ]
  | n + 1, m => by
      have hcont : Continuous (kern (n + 1) m) := (kern_contDiff (n + 1) m).continuous
      rw [integral_cube_succ_eq 0 (integrable_cube_of_continuousOn hcont.continuousOn)]
      have hslice : ∀ t : ℝ,
          ∫ y, kern (n + 1) m ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y) ∂(μCube n) =
            kern1 m t := fun t => by
        have hpt : ∀ y : Fin n → ℝ,
            kern (n + 1) m ((0 : Fin (n + 1)).insertNth (α := fun _ => ℝ) t y) =
              kern1 m t * kern n m y := fun y => by
          dsimp only [kern]
          rw [Fin.prod_univ_succ]
          rfl
        simp_rw [hpt, integral_const_mul, kern_integral_eq_one n m, mul_one]
      simp_rw [hslice, kern1_integral_eq_one m]

lemma kern_pos_on_near {n m : ℕ} {u : Fin n → ℝ} (hu : ∀ p, |u p| ≤ 1 / 4) :
    (kern1 m (1 / 4)) ^ n ≤ kern n m u := by
  have h1 : ∀ t : ℝ, |t| ≤ 1 / 4 → kern1 m (1 / 4) ≤ kern1 m t := fun t ht => by
    dsimp only [kern1, kern1Raw]
    refine div_le_div_of_nonneg_right ?_ (kern1Norm_pos m).le
    have hc : Real.cos (Real.pi * (1 / 4)) ≤ Real.cos (Real.pi * t) := by
      rw [← Real.cos_abs (Real.pi * t)]
      refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by nlinarith [Real.pi_pos]) ?_
      rw [abs_mul, abs_of_pos Real.pi_pos]
      exact mul_le_mul_of_nonneg_left ht Real.pi_pos.le
    have hcos_nn : 0 ≤ Real.cos (Real.pi * (1 / 4)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact pow_le_pow_left₀ hcos_nn hc (2 * m)
  dsimp only [kern]
  have hprod : ∏ _ : Fin n, kern1 m (1 / 4) ≤ ∏ p : Fin n, kern1 m (u p) :=
    Finset.prod_le_prod₀ (fun _ _ => kern1_nonneg m _) fun p _ => h1 (u p) (hu p)
  simpa using hprod

lemma kern1_one_fourth_pos (m : ℕ) : 0 < kern1 m (1 / 4) := by
  dsimp only [kern1, kern1Raw]
  refine div_pos (pow_pos ?_ _) (kern1Norm_pos m)
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma kern_sub_fract {n m : ℕ} (x z : Fin n → ℝ) :
    kern n m (x - z) = kern n m (fractVec x - z) := by
  dsimp only [kern]
  refine Finset.prod_congr rfl fun p _ => ?_
  dsimp only [Pi.sub_apply, fractVec]
  have hf : Int.fract (x p) = x p - (⌊x p⌋ : ℝ) := rfl
  rw [hf, sub_right_comm]
  have hper := (kern1_periodic m).sub_zsmul_eq (x := x p - z p) ⌊x p⌋
  simpa only [zsmul_eq_mul, mul_one] using hper.symm

lemma periodicExt_periodic (n : ℕ) (g : (Fin n → ℝ) → ℝ) :
    PeriodicCoord (periodicExt n g) := fun x q => by
  dsimp only [periodicExt]
  congr 1
  ext p
  dsimp only [fractVec]
  by_cases hpq : p = q
  · subst hpq; rw [Function.update_self, Int.fract_add_one]
  · simp [Function.update_of_ne hpq]

private lemma periodicCoord_zsmul {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : PeriodicCoord F) :
    ∀ (x : Fin n → ℝ) (q : Fin n) (k : ℤ),
      F (Function.update x q (x q + k)) = F x := fun x q k => by
  induction k using Int.induction_on with
  | zero => simp [Function.update_eq_self]
  | succ i ih =>
      have h1 := hF (Function.update x q (x q + i)) q
      simpa [Function.update_idem, add_assoc, Int.cast_add, Int.cast_one] using h1.trans ih
  | pred i ih =>
      have h1 := hF (Function.update x q (x q - (i + 1 : ℤ))) q
      have h2 : Function.update (Function.update x q (x q - (i + 1 : ℤ))) q
          (Function.update x q (x q - (i + 1 : ℤ)) q + 1) =
          Function.update x q (x q + (-i : ℤ)) := by
        ext p
        by_cases hpq : p = q
        · subst hpq; simp; ring
        · simp [hpq]
      rw [h2] at h1
      have h3 : Function.update x q (x q + (-i - 1 : ℤ)) =
          Function.update x q (x q - (i + 1 : ℤ)) := by
        congr 1; push_cast; ring
      rw [h3]
      exact h1.symm.trans ih

lemma periodicCoord_fractVec {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : PeriodicCoord F) (x : Fin n → ℝ) :
    F (fractVec x) = F x := by
  have hstep : ∀ k : ℕ, k ≤ n →
      F (fun p : Fin n => if (p : ℕ) < k then Int.fract (x p) else x p) = F x := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        let q : Fin n := ⟨k, hk⟩
        have hrec := ih (Nat.le_of_lt hk)
        have hupd : Function.update (fun p : Fin n => if (p : ℕ) < k then Int.fract (x p) else x p) q
            ((fun p : Fin n => if (p : ℕ) < k then Int.fract (x p) else x p) q + ((-⌊x q⌋ : ℤ) : ℝ)) =
            (fun p : Fin n => if (p : ℕ) < k + 1 then Int.fract (x p) else x p) := by
          ext p
          by_cases hpq : p = q
          · subst hpq
            simp only [Function.update_self, q, lt_self_iff_false, ↓reduceIte, Int.cast_neg,
              lt_add_iff_pos_right, zero_lt_one, Int.fract]
            ring
          · have hp_ne : (p : ℕ) ≠ k := fun h => hpq (Fin.ext h)
            rw [Function.update_of_ne hpq]
            have : (p : ℕ) < k + 1 ↔ (p : ℕ) < k := by omega
            simp [this]
        rw [← hupd, periodicCoord_zsmul hF]
        exact hrec
  convert hstep n le_rfl using 2
  ext p
  simp [fractVec, p.isLt]

lemma periodicExt_ae_eq {n : ℕ} (g : (Fin n → ℝ) → ℝ) :
    (fun x => periodicExt n g x) =ᵐ[μCube n] g := by
  let B := Set.univ.pi (fun _ : Fin n => Set.Ico (0 : ℝ) 1)
  have hsub : cube n \ B ⊆ ⋃ p : Fin n, (fun x : Fin n → ℝ => x p) ⁻¹' {1} := by
    intro x hx
    rw [Set.mem_sdiff, cube_eq_pi] at hx
    by_contra hnot
    apply hx.2
    intro p _
    have hxp := hx.1 p (Set.mem_univ p)
    refine ⟨hxp.1, lt_of_le_of_ne hxp.2 ?_⟩
    intro h1
    exact hnot (Set.mem_iUnion.mpr ⟨p, h1⟩)
  have hnull : volume (cube n \ B) = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
    cases n with
    | zero => exact p.elim0
    | succ k =>
        let ep := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p
        have hpre : ep ⁻¹' (({1} : Set ℝ) ×ˢ Set.univ) = (fun x : Fin (k + 1) → ℝ => x p) ⁻¹' {1} := by
          ext x; simp [ep]
        rw [← hpre, hmp.measure_preimage (MeasurableSet.singleton 1 |>.prod MeasurableSet.univ).nullMeasurableSet]
        change (volume.prod volume) (({1} : Set ℝ) ×ˢ Set.univ) = 0
        rw [Measure.prod_prod]
        simp
  have hae : ∀ᵐ x ∂(μCube n), x ∈ B := by
    change ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : Fin n → ℝ) 1)), x ∈ B
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    rw [Set.mem_ofPred_eq, not_imp] at hx
    exact hx
  filter_upwards [hae] with x hx
  dsimp only [periodicExt, fractVec]
  congr 1
  ext p
  exact Int.fract_eq_self.mpr (hx p (Set.mem_univ p))

private lemma measurePreserving_fract_add_one (a : ℝ) :
    MeasurePreserving (fun t : ℝ => Int.fract (t + a)) μUnit μUnit := by
  have hm : Measurable (fun t : ℝ => Int.fract (t + a)) := (measurable_id.add_const a).fract
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  let f : ℝ → ℝ := (s ∩ Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) ∘ Int.fract
  have hf_per : Function.Periodic f 1 := fun t => by
    dsimp only [f, Function.comp_apply]; rw [Int.fract_add_one]
  have hlhs_eq : ∫ t, f (t + a) ∂μUnit =
      (μUnit ((fun t : ℝ => Int.fract (t + a)) ⁻¹' s)).toReal := by
    have hpt : ∀ t : ℝ, f (t + a) =
        ((fun u : ℝ => Int.fract (u + a)) ⁻¹' s).indicator (fun _ => (1 : ℝ)) t := fun t => by
      dsimp only [f, Function.comp_apply]
      have hmem : Int.fract (t + a) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      by_cases h : Int.fract (t + a) ∈ s <;> simp [h, hmem]
    simp_rw [hpt, integral_indicator (hm hs)]
    simp [integral_const, Measure.real_def]
  have hrhs_eq : ∫ t, f t ∂μUnit = (μUnit s).toReal := by
    have hae : ∀ᵐ t ∂μUnit, f t = (s.indicator (fun _ => (1 : ℝ))) t := by
      rw [μUnit, ae_restrict_iff' measurableSet_Icc]
      have hnull : volume ({1} : Set ℝ) = 0 := by simp
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬(t ≠ 1)} = 0)] with t ht1 htIcc
      have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨htIcc.1, lt_of_le_of_ne htIcc.2 ht1⟩
      dsimp only [f, Function.comp_apply]
      rw [Int.fract_eq_self.mpr ht_ico]
      by_cases hts : t ∈ s <;> simp [hts, ht_ico]
    rw [integral_congr_ae hae, integral_indicator hs]
    simp [integral_const, Measure.real_def]
  have hint_eq : ∫ t, f (t + a) ∂μUnit = ∫ t, f t ∂μUnit := by
    rw [integral_μUnit_eq_interval, integral_μUnit_eq_interval,
      intervalIntegral.integral_comp_add_right f a, zero_add, add_comm 1 a]
    simpa only [zero_add] using hf_per.intervalIntegral_add_eq a 0
  have htoReal : (μUnit ((fun t : ℝ => Int.fract (t + a)) ⁻¹' s)).toReal = (μUnit s).toReal := by
    rw [← hlhs_eq, ← hrhs_eq, hint_eq]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μUnit _) (measure_ne_top μUnit _)).mp htoReal

private lemma measurePreserving_fract_sub_one (a : ℝ) :
    MeasurePreserving (fun t : ℝ => Int.fract (a - t)) μUnit μUnit := by
  have hm : Measurable (fun t : ℝ => Int.fract (a - t)) := (measurable_const.sub measurable_id).fract
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs]
  let f : ℝ → ℝ := (s ∩ Set.Ico 0 1).indicator (fun _ => (1 : ℝ)) ∘ Int.fract
  have hf_per : Function.Periodic f 1 := fun t => by
    dsimp only [f, Function.comp_apply]; rw [Int.fract_add_one]
  have hlhs_eq : ∫ t, f (a - t) ∂μUnit =
      (μUnit ((fun t : ℝ => Int.fract (a - t)) ⁻¹' s)).toReal := by
    have hpt : ∀ t : ℝ, f (a - t) =
        ((fun u : ℝ => Int.fract (a - u)) ⁻¹' s).indicator (fun _ => (1 : ℝ)) t := fun t => by
      dsimp only [f, Function.comp_apply]
      have hmem : Int.fract (a - t) ∈ Set.Ico (0 : ℝ) 1 :=
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      by_cases h : Int.fract (a - t) ∈ s <;> simp [h, hmem]
    simp_rw [hpt, integral_indicator (hm hs)]
    simp [integral_const, Measure.real_def]
  have hrhs_eq : ∫ t, f t ∂μUnit = (μUnit s).toReal := by
    have hae : ∀ᵐ t ∂μUnit, f t = (s.indicator (fun _ => (1 : ℝ))) t := by
      rw [μUnit, ae_restrict_iff' measurableSet_Icc]
      have hnull : volume ({1} : Set ℝ) = 0 := by simp
      filter_upwards [ae_iff.mpr (by simp : volume {t : ℝ | ¬(t ≠ 1)} = 0)] with t ht1 htIcc
      have ht_ico : t ∈ Set.Ico (0 : ℝ) 1 := ⟨htIcc.1, lt_of_le_of_ne htIcc.2 ht1⟩
      dsimp only [f, Function.comp_apply]
      rw [Int.fract_eq_self.mpr ht_ico]
      by_cases hts : t ∈ s <;> simp [hts, ht_ico]
    rw [integral_congr_ae hae, integral_indicator hs]
    simp [integral_const, Measure.real_def]
  have hint_eq : ∫ t, f (a - t) ∂μUnit = ∫ t, f t ∂μUnit := by
    rw [integral_μUnit_eq_interval, integral_μUnit_eq_interval,
      intervalIntegral.integral_comp_sub_left f a, sub_zero, show a = (a - 1) + 1 by ring]
    simpa only [add_sub_cancel_right, zero_add] using hf_per.intervalIntegral_add_eq (a - 1) 0
  have htoReal : (μUnit ((fun t : ℝ => Int.fract (a - t)) ⁻¹' s)).toReal = (μUnit s).toReal := by
    rw [← hlhs_eq, ← hrhs_eq, hint_eq]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μUnit _) (measure_ne_top μUnit _)).mp htoReal

private lemma measurePreserving_cube_coord {n : ℕ} {T : Fin n → ℝ → ℝ}
    (hT : ∀ p, MeasurePreserving (T p) μUnit μUnit) :
    MeasurePreserving (fun (x : Fin n → ℝ) (p : Fin n) => T p (x p)) (μCube n) (μCube n) := by
  let Φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x p => T p (x p)
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun p => (hT p).measurable.comp (measurable_pi_apply p)
  refine ⟨hΦ_meas, ?_⟩
  rw [μCube_eq_pi n]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
  have hpre : Φ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun p => T p ⁻¹' s p) := by
    ext x; simp [Φ]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun p _ => ?_
  exact (hT p).measure_preimage (hs p).nullMeasurableSet

lemma measurePreserving_fractVec_add {n : ℕ} (y : Fin n → ℝ) :
    MeasurePreserving (fun x : Fin n → ℝ => fractVec (x + y)) (μCube n) (μCube n) :=
  measurePreserving_cube_coord fun p => measurePreserving_fract_add_one (y p)

lemma measurePreserving_fractVec_sub {n : ℕ} (y : Fin n → ℝ) :
    MeasurePreserving (fun x : Fin n → ℝ => fractVec (y - x)) (μCube n) (μCube n) :=
  measurePreserving_cube_coord fun p => measurePreserving_fract_sub_one (y p)

lemma integrable_cube_periodic_add {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord F) (hF : Integrable F (μCube n)) (y : Fin n → ℝ) :
    Integrable (fun x => F (x + y)) (μCube n) ∧
    ∫ x, F (x + y) ∂(μCube n) = ∫ x, F x ∂(μCube n) := by
  have hmp := measurePreserving_fractVec_add y
  have hpt : ∀ x, F (x + y) = F (fractVec (x + y)) := fun x => (periodicCoord_fractVec hper (x + y)).symm
  simp_rw [hpt]
  have hmeas_map : AEStronglyMeasurable F (Measure.map (fun x : Fin n → ℝ => fractVec (x + y)) (μCube n)) := by
    rw [hmp.map_eq]; exact hF.aestronglyMeasurable
  refine ⟨(integrable_map_measure hmeas_map hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq]), ?_⟩
  rw [← integral_map hmp.measurable.aemeasurable hmeas_map, hmp.map_eq]

lemma integrable_cube_periodic_sub_left {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord F) (hF : Integrable F (μCube n)) (y : Fin n → ℝ) :
    Integrable (fun x => F (y - x)) (μCube n) ∧
    ∫ x, F (y - x) ∂(μCube n) = ∫ x, F x ∂(μCube n) := by
  have hmp := measurePreserving_fractVec_sub y
  have hpt : ∀ x, F (y - x) = F (fractVec (y - x)) := fun x => (periodicCoord_fractVec hper (y - x)).symm
  simp_rw [hpt]
  have hmeas_map : AEStronglyMeasurable F (Measure.map (fun x : Fin n → ℝ => fractVec (y - x)) (μCube n)) := by
    rw [hmp.map_eq]; exact hF.aestronglyMeasurable
  refine ⟨(integrable_map_measure hmeas_map hmp.measurable.aemeasurable).mp (by rwa [hmp.map_eq]), ?_⟩
  rw [← integral_map hmp.measurable.aemeasurable hmeas_map, hmp.map_eq]

lemma conv_periodic (n m : ℕ) (g : (Fin n → ℝ) → ℝ) :
    PeriodicCoord (conv n m g) := fun x q => by
  dsimp only [conv]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hupd : Function.update x q (x q + 1) - z = Function.update (x - z) q ((x - z) q + 1) := by
    ext p
    by_cases hpq : p = q
    · subst hpq; simp; ring
    · simp [hpq]
  dsimp only
  rw [hupd, kern_periodic n m]

lemma conv_pos {n m : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (μCube n)) (hg_pos : ∀ z ∈ cube n, 0 < g z) (x : Fin n → ℝ) :
    0 < conv n m g x := by
  dsimp only [conv]
  have hcont_k : Continuous (fun z => kern n m (x - z)) :=
    (kern_contDiff n m).continuous.comp (continuous_const.sub continuous_id)
  have hint_prod : Integrable (fun z => kern n m (x - z) * g z) (μCube n) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_k.continuousOn
    refine hg.bdd_mul (c := M) hcont_k.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)] using hM z hz
  have hnn : 0 ≤ᵐ[μCube n] fun z => kern n m (x - z) * g z := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    exact mul_nonneg (kern_nonneg n m _) (hg_pos z hz).le
  rw [integral_pos_iff_support_of_nonneg_ae hnn hint_prod]
  let x' := fractVec x
  let box := Set.univ.pi fun p : Fin n =>
    Set.Icc (max (0 : ℝ) (x' p - 1 / 4)) (min (1 : ℝ) (x' p + 1 / 4))
  have hsub : box ∩ cube n ⊆ Function.support (fun z => kern n m (x - z) * g z) := by
    intro z ⟨hz_box, hz_cube⟩
    have hnear : ∀ p, |x' p - z p| ≤ 1 / 4 := fun p => by
      have hp : max (0 : ℝ) (x' p - 1 / 4) ≤ z p ∧ z p ≤ min (1 : ℝ) (x' p + 1 / 4) :=
        hz_box p (Set.mem_univ p)
      have hlo : x' p - 1 / 4 ≤ z p := (le_max_right (0 : ℝ) _).trans hp.1
      have hhi : z p ≤ x' p + 1 / 4 := hp.2.trans (min_le_right (1 : ℝ) _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hk_pos : 0 < kern n m (x - z) := by
      rw [kern_sub_fract]
      exact lt_of_lt_of_le (pow_pos (kern1_one_fourth_pos m) n) (kern_pos_on_near hnear)
    exact (mul_pos hk_pos (hg_pos z hz_cube)).ne'
  have hbox_sub : box ⊆ cube n := fun z hz => by
    rw [cube_eq_pi]
    intro p _
    have hp := hz p (Set.mem_univ p)
    exact ⟨(le_max_left (0 : ℝ) _).trans hp.1, hp.2.trans (min_le_left (1 : ℝ) _)⟩
  have hmeas_box : 0 < μCube n box := by
    rw [μCube_eq_pi, Measure.pi_pi]
    refine CanonicallyOrderedAdd.prod_pos.mpr fun p _ => ?_
    have hxp0 : 0 ≤ x' p := Int.fract_nonneg _
    have hxp1 : x' p < 1 := Int.fract_lt_one _
    have hlen : 1 / 4 ≤ min (1 : ℝ) (x' p + 1 / 4) - max (0 : ℝ) (x' p - 1 / 4) := by
      rcases le_total (x' p) (1 / 4) with h14 | h14
      · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
        linarith
      · rcases le_total (x' p) (3 / 4) with h34 | h34
        · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
          linarith
        · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
          linarith
    have hsub1 : Set.Icc (max (0 : ℝ) (x' p - 1 / 4)) (min (1 : ℝ) (x' p + 1 / 4)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨(le_max_left (0 : ℝ) _).trans ht.1, ht.2.trans (min_le_left (1 : ℝ) _)⟩
    rw [μUnit, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub1, Real.volume_Icc]
    simp only [ENNReal.ofReal_pos]
    linarith
  have hinter : box ∩ cube n = box := Set.inter_eq_left.mpr hbox_sub
  rw [← hinter] at hmeas_box
  exact lt_of_lt_of_le hmeas_box (measure_mono hsub)

private lemma kern_global_bound (n m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin n → ℝ, kern n m u ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (kern_contDiff n m).continuous.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u => ?_⟩
  rw [← periodicCoord_fractVec (kern_periodic n m) u]
  have hmem : fractVec u ∈ cube n := ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have h1 := hM (fractVec u) hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)] at h1
  exact h1.trans (le_max_left _ _)

private lemma memLp_cube_sub_periodic {n : ℕ} {gtilde : (Fin n → ℝ) → ℝ}
    (hgt_per : PeriodicCoord gtilde) (hgt_meas : Measurable gtilde)
    (hgt2_int : Integrable (fun z => (gtilde z) ^ 2) (μCube n)) (x : Fin n → ℝ) :
    MemLp (fun y => gtilde (x - y)) 2 (μCube n) := by
  have hm : AEStronglyMeasurable (fun y => gtilde (x - y)) (μCube n) :=
    (hgt_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  have hgt2_per : PeriodicCoord (fun z => (gtilde z) ^ 2) := fun z q => by
    dsimp only; rw [hgt_per z q]
  exact (integrable_cube_periodic_sub_left hgt2_per hgt2_int x).1

private lemma prod_kern_gtilde_sq_integrable {n m : ℕ} {gtilde : (Fin n → ℝ) → ℝ}
    (hgt_per : PeriodicCoord gtilde) (hgt_meas : Measurable gtilde)
    (hgt2_int : Integrable (fun z => (gtilde z) ^ 2) (μCube n)) :
    Integrable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => kern n m q.2 * (gtilde (q.1 - q.2)) ^ 2)
      ((μCube n).prod (μCube n)) := by
  let F : (Fin n → ℝ) × (Fin n → ℝ) → ℝ := fun q => kern n m q.2 * (gtilde (q.1 - q.2)) ^ 2
  have hF_meas : AEStronglyMeasurable F ((μCube n).prod (μCube n)) := by
    have hm1 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => kern n m q.2) :=
      (kern_contDiff n m).continuous.measurable.comp measurable_snd
    have hm2 : Measurable (fun q : (Fin n → ℝ) × (Fin n → ℝ) => (gtilde (q.1 - q.2)) ^ 2) :=
      (hgt_meas.comp (measurable_fst.sub measurable_snd)).pow_const 2
    exact (hm1.mul hm2).aestronglyMeasurable
  rw [integrable_prod_iff' hF_meas]
  have hgt2_per : PeriodicCoord (fun z => (gtilde z) ^ 2) := fun z q => by
    dsimp only; rw [hgt_per z q]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · have hadd : Integrable (fun x => (gtilde (x + (-y))) ^ 2) (μCube n) :=
      (integrable_cube_periodic_add hgt2_per hgt2_int (-y)).1
    have hpt : (fun x => kern n m y * (gtilde (x - y)) ^ 2) = fun x => kern n m y * (gtilde (x + (-y))) ^ 2 := by
      ext x; simp [sub_eq_add_neg]
    rw [hpt]
    exact hadd.const_mul (kern n m y)
  · have hnorm_eq : (fun y : Fin n → ℝ => ∫ x, ‖kern n m y * (gtilde (x - y)) ^ 2‖ ∂(μCube n)) =
        fun y => kern n m y * ∫ x, (gtilde x) ^ 2 ∂(μCube n) := by
      ext y
      have hpos : ∀ x, ‖kern n m y * (gtilde (x - y)) ^ 2‖ = kern n m y * (gtilde (x + (-y))) ^ 2 := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (kern_nonneg n m y) (sq_nonneg _)), sub_eq_add_neg]
      simp_rw [hpos, integral_const_mul, (integrable_cube_periodic_add hgt2_per hgt2_int (-y)).2]
    rw [hnorm_eq]
    exact (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn).mul_const _

lemma conv_continuous {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (μCube n)) :
    Continuous (conv n m g) := by
  obtain ⟨M, _, hM⟩ := kern_global_bound n m
  refine continuous_iff_seqContinuous.mpr fun x_seq x_lim hx => ?_
  refine tendsto_integral_of_dominated_convergence (fun z => M * |g z|) ?_ (hg.abs.const_mul M) ?_ ?_
  · intro k
    have hc : Continuous (fun z => kern n m (x_seq k - z)) :=
      (kern_contDiff n m).continuous.comp (continuous_const.sub continuous_id)
    exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · intro k
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kern_nonneg n m _)]
    exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
  · filter_upwards with z
    have hc : Continuous (fun x => kern n m (x - z) * g z) :=
      ((kern_contDiff n m).continuous.comp (continuous_id.sub continuous_const)).mul continuous_const
    exact (hc.tendsto x_lim).comp hx

lemma conv_memLp_two {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : MemLp g 2 (μCube n)) :
    MemLp (conv n m g) 2 (μCube n) ∧
    ∫ x, (conv n m g x) ^ 2 ∂(μCube n) ≤ ∫ x, (g x) ^ 2 ∂(μCube n) := by
  let g_rep := hg.aestronglyMeasurable.mk g
  have hrep_ae : g_rep =ᵐ[μCube n] g := hg.aestronglyMeasurable.ae_eq_mk.symm
  have hrep_meas : StronglyMeasurable g_rep := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_int : Integrable g (μCube n) := hg.integrable one_le_two
  let gtilde := periodicExt n g_rep
  have hgt_per : PeriodicCoord gtilde := periodicExt_periodic n g_rep
  have hgt_meas : Measurable gtilde :=
    hrep_meas.measurable.comp (measurable_pi_iff.mpr fun p => (measurable_pi_apply p).fract)
  have hgt_ae : gtilde =ᵐ[μCube n] g := (periodicExt_ae_eq g_rep).trans hrep_ae
  have hgt_mem : MemLp gtilde 2 (μCube n) := hg.ae_eq hgt_ae.symm
  have hgt2_int : Integrable (fun z => (gtilde z) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq hgt_mem.aestronglyMeasurable).mp hgt_mem
  have hgt2_per : PeriodicCoord (fun z => (gtilde z) ^ 2) := fun z q => by
    dsimp only; rw [hgt_per z q]
  have hconv_eq : ∀ x : Fin n → ℝ, conv n m g x = ∫ y, kern n m y * gtilde (x - y) ∂(μCube n) := by
    intro x
    let F : (Fin n → ℝ) → ℝ := fun z => kern n m z * gtilde (x - z)
    have hper_sub : PeriodicCoord F := fun z q => by
      dsimp only [F]
      have hupd : x - Function.update z q (z q + 1) =
          Function.update (x - z) q ((x - z) q + (-1 : ℤ)) := by
        ext p; by_cases hpq : p = q
        · subst hpq; simp; ring
        · simp [hpq]
      rw [kern_periodic n m z q, hupd, periodicCoord_zsmul hgt_per]
    have hk_mem : MemLp (kern n m) 2 (μCube n) :=
      memLp_cube_of_continuousOn 2 (kern_contDiff n m).continuous.continuousOn
    have hgt_sub_mem := memLp_cube_sub_periodic hgt_per hgt_meas hgt2_int x
    have hF_int : Integrable F (μCube n) := hk_mem.integrable_mul hgt_sub_mem
    have hsub := (integrable_cube_periodic_sub_left hper_sub hF_int x).2
    have hF_sub : ∀ z, F (x - z) = kern n m (x - z) * gtilde z := fun z => by
      dsimp only [F]; simp [sub_sub_cancel]
    simp_rw [hF_sub] at hsub
    have hae : (fun z => kern n m (x - z) * g z) =ᵐ[μCube n] (fun z => kern n m (x - z) * gtilde z) := by
      filter_upwards [hgt_ae] with z hz; rw [hz]
    rw [conv, integral_congr_ae hae, ← hsub]
  have hpoint_sq : ∀ x : Fin n → ℝ,
      (conv n m g x) ^ 2 ≤ ∫ y, kern n m y * (gtilde (x - y)) ^ 2 ∂(μCube n) := fun x => by
    rw [hconv_eq x]
    have hrt_meas : AEStronglyMeasurable (fun y => Real.sqrt (kern n m y)) (μCube n) :=
      ((kern_contDiff n m).continuous.sqrt).aestronglyMeasurable
    have hrt_mem : MemLp (fun y => Real.sqrt (kern n m y)) 2 (μCube n) :=
      memLp_cube_of_continuousOn 2 ((kern_contDiff n m).continuous.sqrt).continuousOn
    have hgt_sub_mem := memLp_cube_sub_periodic hgt_per hgt_meas hgt2_int x
    have hprod_mem : MemLp (fun y => Real.sqrt (kern n m y) * gtilde (x - y)) 2 (μCube n) := by
      have hm : AEStronglyMeasurable (fun y => Real.sqrt (kern n m y) * gtilde (x - y)) (μCube n) :=
        hrt_meas.mul hgt_sub_mem.aestronglyMeasurable
      rw [memLp_two_iff_integrable_sq hm]
      have hsq_eq : (fun y => (Real.sqrt (kern n m y) * gtilde (x - y)) ^ 2) =
          fun y => kern n m y * (gtilde (x - y)) ^ 2 := funext fun y => by
        rw [mul_pow, Real.sq_sqrt (kern_nonneg n m y)]
      rw [hsq_eq]
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (kern_contDiff n m).continuous.continuousOn
      refine ((integrable_cube_periodic_sub_left hgt2_per hgt2_int x).1).bdd_mul (c := M)
        (kern_contDiff n m).continuous.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      simpa [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m y)] using hM y hy
    have hcs := cauchy_schwarz_sq (ν := μCube n) hrt_mem hprod_mem
    have h1 : (fun y => Real.sqrt (kern n m y) * (Real.sqrt (kern n m y) * gtilde (x - y))) =
        fun y => kern n m y * gtilde (x - y) := funext fun y => by
      rw [← mul_assoc, Real.mul_self_sqrt (kern_nonneg n m y)]
    have h2 : (fun y => (Real.sqrt (kern n m y)) ^ 2) = kern n m := funext fun y =>
      Real.sq_sqrt (kern_nonneg n m y)
    have h3 : (fun y => (Real.sqrt (kern n m y) * gtilde (x - y)) ^ 2) =
        fun y => kern n m y * (gtilde (x - y)) ^ 2 := funext fun y => by
      rw [mul_pow, Real.sq_sqrt (kern_nonneg n m y)]
    rw [h1, h2, h3, kern_integral_eq_one n m, one_mul] at hcs
    exact hcs
  have hconv_cont := conv_continuous (m := m) hg_int
  have hconv_mem := memLp_cube_of_continuousOn 2 hconv_cont.continuousOn
  refine ⟨hconv_mem, ?_⟩
  have hconv2_int : Integrable (fun x => (conv n m g x) ^ 2) (μCube n) := by
    simpa only [sq, Pi.mul_def] using hconv_mem.integrable_mul hconv_mem
  have hprod_int := prod_kern_gtilde_sq_integrable (m := m) hgt_per hgt_meas hgt2_int
  have hle := integral_mono_ae hconv2_int hprod_int.integral_prod_left (Eventually.of_forall hpoint_sq)
  have hfubini : ∫ x, (∫ y, kern n m y * (gtilde (x - y)) ^ 2 ∂(μCube n)) ∂(μCube n) =
      ∫ y, (∫ x, kern n m y * (gtilde (x - y)) ^ 2 ∂(μCube n)) ∂(μCube n) :=
    integral_integral_swap hprod_int
  have hinner : (fun y => ∫ x, kern n m y * (gtilde (x - y)) ^ 2 ∂(μCube n)) =
      fun y => kern n m y * ∫ x, (gtilde x) ^ 2 ∂(μCube n) := funext fun y => by
    have hpt : (fun x => kern n m y * (gtilde (x - y)) ^ 2) =
        fun x => kern n m y * (gtilde (x + (-y))) ^ 2 := funext fun x => by simp [sub_eq_add_neg]
    rw [hpt, integral_const_mul, (integrable_cube_periodic_add hgt2_per hgt2_int (-y)).2]
  have hgt_eq_g : ∫ x, (gtilde x) ^ 2 ∂(μCube n) = ∫ x, (g x) ^ 2 ∂(μCube n) := by
    refine integral_congr_ae ?_
    filter_upwards [hgt_ae] with x hx; rw [hx]
  rw [hfubini, hinner, integral_mul_const, kern_integral_eq_one n m, one_mul, hgt_eq_g] at hle
  exact hle

lemma conv_sub {n m : ℕ} {g h : (Fin n → ℝ) → ℝ}
    (hg : Integrable g (μCube n)) (hh : Integrable h (μCube n)) (x : Fin n → ℝ) :
    conv n m (fun z => g z - h z) x = conv n m g x - conv n m h x := by
  dsimp only [conv]
  obtain ⟨M, _, hM⟩ := kern_global_bound n m
  have hk_meas : AEStronglyMeasurable (fun z => kern n m (x - z)) (μCube n) :=
    ((kern_contDiff n m).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hg_p : Integrable (fun z => kern n m (x - z) * g z) (μCube n) :=
    hg.bdd_mul (c := M) hk_meas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)]; exact hM _)
  have hh_p : Integrable (fun z => kern n m (x - z) * h z) (μCube n) :=
    hh.bdd_mul (c := M) hk_meas (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)]; exact hM _)
  have hpt : (fun z => kern n m (x - z) * (g z - h z)) =
      fun z => kern n m (x - z) * g z - kern n m (x - z) * h z := funext fun z => by ring
  rw [hpt, integral_sub hg_p hh_p]

lemma conv_congr_ae {n m : ℕ} {g h : (Fin n → ℝ) → ℝ} (hgh : g =ᵐ[μCube n] h) (x : Fin n → ℝ) :
    conv n m g x = conv n m h x := by
  dsimp only [conv]
  refine integral_congr_ae ?_
  filter_upwards [hgh] with z hz; rw [hz]

private def cut1 (δ u : ℝ) : ℝ :=
  max 0 (min 1 (min (u - δ / 2) (1 - δ / 2 - u) / (δ / 2)))

private lemma cut1_bounds (δ u : ℝ) : 0 ≤ cut1 δ u ∧ cut1 δ u ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma cut1_continuous (δ : ℝ) : Continuous (cut1 δ) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).min (continuous_const.sub continuous_id)).div_const _))

private lemma cut1_zero_near_int {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (k : ℤ)
    {u : ℝ} (hu : |u - k| < δ / 4) : cut1 δ (Int.fract u) = 0 := by
  have hk_lt : (k : ℝ) - δ / 4 < u ∧ u < (k : ℝ) + δ / 4 := by
    have := abs_lt.mp hu; exact ⟨by linarith, by linarith⟩
  dsimp only [cut1]
  rw [max_eq_left_iff, min_le_iff]
  right
  rw [div_le_iff₀ (by positivity)]
  simp only [zero_mul, min_le_iff, sub_nonpos]
  rcases le_or_gt (k : ℝ) u with hku | hku
  · left
    have hfl : ⌊u⌋ = k := by
      rw [Int.floor_eq_iff]; exact ⟨hku, by linarith⟩
    have hfr : Int.fract u = u - k := by rw [Int.fract, hfl]
    linarith
  · right
    have hfl : ⌊u⌋ = k - 1 := by
      rw [Int.floor_eq_iff]
      have hk1 : ((k - 1 : ℤ) : ℝ) = (k : ℝ) - 1 := by push_cast; ring
      exact ⟨by linarith, by linarith⟩
    have hfr : Int.fract u = u - ((k - 1 : ℤ) : ℝ) := by rw [Int.fract, hfl]
    push_cast at hfr
    linarith

private lemma cut1_tendsto_one_Ioo (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun k : ℕ => cut1 (1 / ((k : ℝ) + 5)) u) atTop (𝓝 1) := by
  have hev : ∀ᶠ k : ℕ in atTop, cut1 (1 / ((k : ℝ) + 5)) u = 1 := by
    have hpos : 0 < min u (1 - u) := lt_min hu.1 (by linarith [hu.2])
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / min u (1 - u))
    rw [eventually_atTop]
    refine ⟨N, fun k hk => ?_⟩
    let δ : ℝ := 1 / ((k : ℝ) + 5)
    have h2δ_le : 2 * δ ≤ min u (1 - u) := by
      have hkN : (N : ℝ) ≤ k := Nat.cast_le.mpr hk
      have hk2 : 2 / min u (1 - u) < (k : ℝ) + 5 := by linarith
      have hmul : 2 < ((k : ℝ) + 5) * min u (1 - u) := (div_lt_iff₀ hpos).mp hk2
      rw [show 2 * δ = 2 / ((k : ℝ) + 5) by dsimp [δ]; ring, div_le_iff₀ (by positivity)]
      nlinarith
    dsimp only [cut1]
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have h1 : δ ≤ u - δ / 2 := by
      have : 2 * δ ≤ u := h2δ_le.trans (min_le_left _ _)
      linarith
    have h2 : δ ≤ 1 - δ / 2 - u := by
      have : 2 * δ ≤ 1 - u := h2δ_le.trans (min_le_right _ _)
      linarith
    have hmin_ge : 1 ≤ min (u - δ / 2) (1 - δ / 2 - u) / (δ / 2) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact le_min (by linarith) (by linarith)
    rw [min_eq_left hmin_ge, max_eq_right (by norm_num)]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

private lemma kern_complement_integral_le {n m : ℕ} {r : ℝ} (hr0 : 0 < r) (_hr1 : r < 1 / 2) :
    (∫ y : Fin n → ℝ, (if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) ∂(μCube n)) ≤
      (n : ℝ) * ∫ t in Set.Icc r (1 - r), kern1 m t := by
  let ind : Fin n → (Fin n → ℝ) → ℝ := fun p y => if y p ∈ Set.Icc r (1 - r) then kern n m y else 0
  have hind_int : ∀ p : Fin n, Integrable (ind p) (μCube n) := fun p => by
    have hind_eq : ind p = ({y : Fin n → ℝ | y p ∈ Set.Icc r (1 - r)}).indicator (kern n m) := by
      ext y; simp [ind, Set.indicator]
    rw [hind_eq]
    exact Integrable.indicator (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn)
      (measurableSet_Icc.preimage (measurable_pi_apply p))
  have hfull_int : Integrable (fun y : Fin n → ℝ =>
      if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) (μCube n) := by
    have hmeas_set : MeasurableSet {y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)} := by
      rw [show {y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)} =
          ⋃ p : Fin n, (fun y : Fin n → ℝ => y p) ⁻¹' Set.Icc r (1 - r) by ext; simp]
      exact MeasurableSet.iUnion fun p => measurableSet_Icc.preimage (measurable_pi_apply p)
    have hfull_eq : (fun y : Fin n → ℝ =>
        if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) =
        ({y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)}).indicator (kern n m) := by
      ext y; simp [Set.indicator]
    rw [hfull_eq]
    exact Integrable.indicator (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn)
      hmeas_set
  have hpt : ∀ y : Fin n → ℝ,
      (if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) ≤ ∑ p : Fin n, ind p y := fun y => by
    by_cases hex : ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)
    · obtain ⟨p₀, hp₀⟩ := hex
      have h_ex : ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) := ⟨p₀, hp₀⟩
      have hlhs : (if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) = ind p₀ y := by
        dsimp only [ind]
        simp only [h_ex, hp₀, ↓reduceIte]
      have hind_nn : ∀ p : Fin n, 0 ≤ ind p y := fun p => by
        dsimp only [ind]
        by_cases hp : y p ∈ Set.Icc r (1 - r)
        · simp [hp, kern_nonneg n m y]
        · simp [hp]
      rw [hlhs]
      exact Finset.single_le_sum (fun p _ => hind_nn p) (Finset.mem_univ p₀)
    · have hlhs : (if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0) = 0 := by
        simp only [hex, ↓reduceIte]
      rw [hlhs]
      exact Finset.sum_nonneg fun p _ => by
        dsimp only [ind]
        by_cases hp : y p ∈ Set.Icc r (1 - r)
        · simp [hp, kern_nonneg n m y]
        · simp [hp]
  have hmono := integral_mono hfull_int (integrable_finsetSum Finset.univ fun p _ => hind_int p) hpt
  rw [integral_finsetSum Finset.univ fun p _ => hind_int p] at hmono
  have hterm : ∀ p : Fin n, ∫ y, ind p y ∂(μCube n) = ∫ t in Set.Icc r (1 - r), kern1 m t := by
    intro p
    cases n with
    | zero => exact p.elim0
    | succ k =>
        rw [integral_cube_succ_eq p (hind_int p)]
        have hslice : ∀ t : ℝ,
            ∫ y, ind p (p.insertNth (α := fun _ => ℝ) t y) ∂(μCube k) =
              if t ∈ Set.Icc r (1 - r) then kern1 m t else 0 := fun t => by
          have hpt_ind : ∀ y : Fin k → ℝ,
              ind p (p.insertNth (α := fun _ => ℝ) t y) =
                (if t ∈ Set.Icc r (1 - r) then kern1 m t else 0) *
                  (∏ j : Fin k, kern1 m (y j)) := fun y => by
            dsimp only [ind, kern]
            rw [Fin.insertNth_apply_same]
            have hprod : ∏ q : Fin (k + 1), kern1 m ((p.insertNth (α := fun _ => ℝ) t y) q) =
                kern1 m t * ∏ j : Fin k, kern1 m (y j) := by
              rw [Fin.prod_univ_succAbove _ p]
              simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            split_ifs <;> simp [hprod]
          simp_rw [hpt_ind, integral_const_mul]
          have hk1 : ∫ y, (∏ j : Fin k, kern1 m (y j)) ∂(μCube k) = 1 := kern_integral_eq_one k m
          rw [hk1, mul_one]
        simp_rw [hslice]
        have h_if : (fun t : ℝ => if t ∈ Set.Icc r (1 - r) then kern1 m t else 0) =
            (Set.Icc r (1 - r)).indicator (kern1 m) := funext fun t => by simp [Set.indicator]
        rw [h_if, integral_indicator measurableSet_Icc, μUnit, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_left.mpr (Set.Icc_subset_Icc hr0.le (by linarith))]
  simp_rw [hterm] at hmono
  simpa [Finset.sum_const, nsmul_eq_mul] using hmono

private lemma integral_sq_le_of_eLpNorm_le {n : ℕ} {ν : Measure (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f 2 ν) {t : ℝ} (ht : 0 ≤ t)
    (h : eLpNorm f 2 ν ≤ ENNReal.ofReal t) :
    ∫ x, (f x) ^ 2 ∂ν ≤ t ^ 2 := by
  have hint : Integrable (fun x => (f x) ^ 2) ν :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hpow : (eLpNorm f 2 ν) ^ (2 : ℝ) ≤ (ENNReal.ofReal t) ^ (2 : ℝ) :=
    ENNReal.rpow_le_rpow h (by norm_num)
  have hlhs : (eLpNorm f 2 ν) ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂ν := by
    have h2 : ENNReal.toReal 2 = 2 := by norm_num
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
      h2, one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    refine lintegral_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  have hrhs : (ENNReal.ofReal t) ^ (2 : ℝ) = ENNReal.ofReal (t ^ 2) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow ht 2]
  have hofReal : ENNReal.ofReal (∫ x, (f x) ^ 2 ∂ν) = ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) ∂ν :=
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => sq_nonneg (f x))
  rw [hlhs, hrhs, ← hofReal] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg t)).mp hpow

private lemma cube_coord_eq_null {n : ℕ} (a : ℝ) (p : Fin n) :
    volume ((fun x : Fin n → ℝ => x p) ⁻¹' {a}) = 0 := by
  cases n with
  | zero => exact p.elim0
  | succ k =>
      let ep := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p
      have hpre : ep ⁻¹' (({a} : Set ℝ) ×ˢ Set.univ) = (fun x : Fin (k + 1) → ℝ => x p) ⁻¹' {a} := by
        ext x; simp [ep]
      rw [← hpre, hmp.measure_preimage (MeasurableSet.singleton a |>.prod MeasurableSet.univ).nullMeasurableSet]
      change (volume.prod volume) (({a} : Set ℝ) ×ˢ Set.univ) = 0
      rw [Measure.prod_prod]
      simp

private lemma cube_mem_Ioo_ae {n : ℕ} :
    ∀ᵐ x ∂(μCube n), ∀ p : Fin n, x p ∈ Set.Ioo (0 : ℝ) 1 := by
  let B0 := Set.univ.pi (fun _ : Fin n => Set.Ioo (0 : ℝ) 1)
  have hsub : cube n \ B0 ⊆ ⋃ p : Fin n,
      ((fun x : Fin n → ℝ => x p) ⁻¹' {0}) ∪ ((fun x : Fin n → ℝ => x p) ⁻¹' {1}) := by
    intro x hx
    rw [Set.mem_sdiff, cube_eq_pi] at hx
    by_contra hnot
    apply hx.2
    intro p _
    have hxp := hx.1 p (Set.mem_univ p)
    refine ⟨lt_of_le_of_ne hxp.1 ?_, lt_of_le_of_ne hxp.2 ?_⟩
    · intro h0; exact hnot (Set.mem_iUnion.mpr ⟨p, Or.inl h0.symm⟩)
    · intro h1; exact hnot (Set.mem_iUnion.mpr ⟨p, Or.inr h1⟩)
  have hnull : volume (cube n \ B0) = 0 := by
    refine measure_mono_null hsub (measure_iUnion_null fun p => ?_)
    rw [measure_union_null_iff]
    exact ⟨cube_coord_eq_null 0 p, cube_coord_eq_null 1 p⟩
  have hae : ∀ᵐ x ∂(μCube n), x ∈ B0 := by
    change ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : Fin n → ℝ) 1)), x ∈ B0
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hnull
    rw [Set.mem_ofPred_eq, not_imp] at hx
    exact hx
  filter_upwards [hae] with x hx p
  exact hx p (Set.mem_univ p)

private lemma continuous_cut1_periodicExt {n : ℕ} (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (φ : (Fin n → ℝ) → ℝ) (hφ : Continuous φ) :
    Continuous (fun x : Fin n → ℝ =>
      (∏ p : Fin n, cut1 δ (Int.fract (x p))) * periodicExt n φ x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  by_cases hex : ∃ p : Fin n, x₀ p = (⌊x₀ p⌋ : ℝ)
  · obtain ⟨p₀, hp₀⟩ := hex
    let U : Set (Fin n → ℝ) := {x | |x p₀ - (⌊x₀ p₀⌋ : ℝ)| < δ / 4}
    have hU_open : IsOpen U := isOpen_lt
      (continuous_abs.comp ((continuous_apply p₀).sub continuous_const)) continuous_const
    have hx₀_U : x₀ ∈ U := by
      show |x₀ p₀ - (⌊x₀ p₀⌋ : ℝ)| < δ / 4
      have hsub0 : x₀ p₀ - (⌊x₀ p₀⌋ : ℝ) = 0 := sub_eq_zero.mpr hp₀
      rw [hsub0, abs_zero]
      positivity
    have hzero : ∀ x ∈ U,
        (∏ p : Fin n, cut1 δ (Int.fract (x p))) * periodicExt n φ x = 0 := fun x hx => by
      have hcut : cut1 δ (Int.fract (x p₀)) = 0 := cut1_zero_near_int hδ0 hδ1 ⌊x₀ p₀⌋ hx
      rw [Finset.prod_eq_zero (Finset.mem_univ p₀) hcut, zero_mul]
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hU_open.mem_nhds hx₀_U] with x hx
    exact (hzero x hx).symm
  · push Not at hex
    have hfr : ∀ p : Fin n, ContinuousAt (fun x : Fin n → ℝ => Int.fract (x p)) x₀ := fun p => by
      have hap : ContinuousAt (fun x : Fin n → ℝ => x p) x₀ := (continuous_apply p).continuousAt
      exact ContinuousAt.comp (f := fun x : Fin n → ℝ => x p) (continuousAt_fract (hex p)) hap
    have hfrv : ContinuousAt (fractVec (n := n)) x₀ := continuousAt_pi.mpr hfr
    have hpe : ContinuousAt (periodicExt n φ) x₀ := hφ.continuousAt.comp hfrv
    have hprod : ContinuousAt
        (fun x : Fin n → ℝ => ∏ p ∈ (Finset.univ : Finset (Fin n)), cut1 δ (Int.fract (x p))) x₀ := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction with
      | empty => simp [continuousAt_const]
      | insert a s has ih =>
          simp_rw [Finset.prod_insert has]
          exact ((cut1_continuous δ).continuousAt.comp (hfr a)).mul ih
    exact hprod.mul hpe

private lemma periodic_cut_approx {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : MemLp g 2 (μCube n))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : (Fin n → ℝ) → ℝ, PeriodicCoord ψ ∧ Continuous ψ ∧
      ∫ x, (g x - ψ x) ^ 2 ∂(μCube n) < ε := by
  let g_ind : (Fin n → ℝ) → ℝ := (cube n).indicator g
  have hg_ind : MemLp g_ind 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_Icc : IsClosed (cube n)).measurableSet.nullMeasurableSet).mpr hg
  let δe := ENNReal.ofReal (Real.sqrt (ε / 4))
  have hδe_ne : δe ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (by positivity))).ne'
  obtain ⟨φ, hφ_e, hφ_mem⟩ := hg_ind.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hδe_ne
  have hφ_sub_vol : MemLp (fun x => g_ind x - φ x) 2 volume := hg_ind.sub hφ_mem
  have hφ_sq_vol : ∫ x, (g_ind x - φ x) ^ 2 ∂volume ≤ ε / 4 := by
    have h1 := integral_sq_le_of_eLpNorm_le hφ_sub_vol (Real.sqrt_nonneg _) hφ_e
    rwa [Real.sq_sqrt (by positivity : 0 ≤ ε / 4)] at h1
  have hφ_sq_cube : ∫ x, (g x - φ x) ^ 2 ∂(μCube n) ≤ ε / 4 := by
    have hcongr : (fun x => (g x - φ x) ^ 2) =ᵐ[μCube n] fun x => (g_ind x - φ x) ^ 2 := by
      filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
      simp [g_ind, hx]
    have h_res : ∫ x, (g_ind x - φ x) ^ 2 ∂(μCube n) ≤ ∫ x, (g_ind x - φ x) ^ 2 ∂volume := by
      rw [μCube]
      exact setIntegral_le_integral
        ((memLp_two_iff_integrable_sq hφ_sub_vol.aestronglyMeasurable).mp hφ_sub_vol)
        (Eventually.of_forall fun x => sq_nonneg _)
    rw [integral_congr_ae hcongr]
    exact h_res.trans hφ_sq_vol
  let ψk : ℕ → (Fin n → ℝ) → ℝ := fun k x =>
    (∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) * periodicExt n (φ : (Fin n → ℝ) → ℝ) x
  have hψ_cont : ∀ k : ℕ, Continuous (ψk k) := fun k => by
    have hk_lt : 1 / ((k : ℝ) + 5) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact continuous_cut1_periodicExt (1 / ((k : ℝ) + 5)) (by positivity) hk_lt
      (φ : (Fin n → ℝ) → ℝ) φ.continuous
  have hψ_per : ∀ k : ℕ, PeriodicCoord (ψk k) := fun k x q => by
    dsimp only [ψk]
    have hprod : (∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (Function.update x q (x q + 1) p))) =
        ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p)) := by
      refine Finset.prod_congr rfl fun p _ => ?_
      by_cases hpq : p = q
      · subst hpq; rw [Function.update_self, Int.fract_add_one]
      · rw [Function.update_of_ne hpq]
    rw [hprod, periodicExt_periodic n (φ : (Fin n → ℝ) → ℝ) x q]
  have htend : Tendsto (fun k : ℕ => ∫ x, (φ x - ψk k x) ^ 2 ∂(μCube n)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : Fin n → ℝ, (0 : ℝ) ∂(μCube n) by simp]
    refine tendsto_integral_of_dominated_convergence (F := fun k x => (φ x - ψk k x) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun _ : Fin n → ℝ => ‖φ‖ ^ 2) ?_
      (integrable_const (‖φ‖ ^ 2) : Integrable _ (μCube n)) ?_ ?_
    · intro k
      have hc : Continuous (fun x => (φ x - ψk k x) ^ 2) := (φ.continuous.sub (hψ_cont k)).pow 2
      exact hc.aestronglyMeasurable
    · intro k
      filter_upwards [cube_mem_Ioo_ae] with x hx
      have hfr : fractVec x = x := funext fun p => Int.fract_eq_self.mpr ⟨(hx p).1.le, (hx p).2⟩
      have hpe : periodicExt n (φ : (Fin n → ℝ) → ℝ) x = φ x := by dsimp [periodicExt]; rw [hfr]
      have hprod_bd : 0 ≤ (∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) ∧
          (∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) ≤ 1 := by
        refine ⟨Finset.prod_nonneg fun p _ => (cut1_bounds _ _).1, ?_⟩
        simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀
          (fun p _ => (cut1_bounds (1 / ((k : ℝ) + 5)) (Int.fract (x p))).1)
          (fun p _ => (cut1_bounds (1 / ((k : ℝ) + 5)) (Int.fract (x p))).2)
      have hdiff : φ x - ψk k x =
          (1 - ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) * φ x := by
        dsimp only [ψk]; rw [hpe]; ring
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdiff, mul_pow]
      have h1 : (1 - ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) ^ 2 ≤ 1 := by
        nlinarith [hprod_bd.1, hprod_bd.2]
      have h2 : (φ x) ^ 2 ≤ ‖φ‖ ^ 2 := by
        rw [← sq_abs (φ x), ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (φ.norm_coe_le_norm x) 2
      calc (1 - ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) ^ 2 * (φ x) ^ 2
          ≤ 1 * ‖φ‖ ^ 2 := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
        _ = ‖φ‖ ^ 2 := one_mul _
    · filter_upwards [cube_mem_Ioo_ae] with x hx
      have hfr : ∀ p, Int.fract (x p) = x p := fun p =>
        Int.fract_eq_self.mpr ⟨(hx p).1.le, (hx p).2⟩
      have hfrv : fractVec x = x := funext hfr
      have hpe : periodicExt n (φ : (Fin n → ℝ) → ℝ) x = φ x := by dsimp [periodicExt]; rw [hfrv]
      have hlim_prod : Tendsto (fun k : ℕ => ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p)))
          atTop (𝓝 1) := by
        have h_eq : (fun k : ℕ => ∏ p : Fin n, cut1 (1 / ((k : ℝ) + 5)) (Int.fract (x p))) =
            fun k : ℕ => ∏ p ∈ (Finset.univ : Finset (Fin n)), cut1 (1 / ((k : ℝ) + 5)) (x p) :=
          funext fun k => Finset.prod_congr rfl fun p _ => by rw [hfr p]
        rw [h_eq]
        induction (Finset.univ : Finset (Fin n)) using Finset.induction with
        | empty => simp
        | insert a s has ih =>
            simp_rw [Finset.prod_insert has]
            simpa only [one_mul] using (cut1_tendsto_one_Ioo (x a) (hx a)).mul ih
      have hlim_ψ : Tendsto (fun k : ℕ => ψk k x) atTop (𝓝 (φ x)) := by
        have := hlim_prod.mul tendsto_const_nhds (b := φ x)
        simpa only [one_mul, ψk, hpe] using this
      have := ((tendsto_const_nhds (x := φ x)).sub hlim_ψ).pow 2
      simpa using this
  obtain ⟨k, hk⟩ := (tendsto_order.mp htend).2 (ε / 4) (by positivity) |> Eventually.exists
  refine ⟨ψk k, hψ_per k, hψ_cont k, ?_⟩
  have hg_mem_sub : MemLp (fun x => g x - ψk k x) 2 (μCube n) :=
    hg.sub (memLp_cube_of_continuousOn 2 (hψ_cont k).continuousOn)
  have hphi_g : Integrable (fun x => (g x - φ x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (hg.sub (memLp_cube_of_continuousOn 2 φ.continuous.continuousOn)).aestronglyMeasurable).mp
      (hg.sub (memLp_cube_of_continuousOn 2 φ.continuous.continuousOn))
  have hphi_ψ : Integrable (fun x => (φ x - ψk k x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq ((φ.continuous.sub (hψ_cont k)).aestronglyMeasurable)).mp
      (memLp_cube_of_continuousOn 2 (φ.continuous.sub (hψ_cont k)).continuousOn)
  have hg_ψ : Integrable (fun x => (g x - ψk k x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq hg_mem_sub.aestronglyMeasurable).mp hg_mem_sub
  have hpt : ∀ x, (g x - ψk k x) ^ 2 ≤ 2 * (g x - φ x) ^ 2 + 2 * (φ x - ψk k x) ^ 2 := fun x => by
    nlinarith [sq_nonneg ((g x - φ x) - (φ x - ψk k x))]
  have hle_sum : ∫ x, (g x - ψk k x) ^ 2 ∂(μCube n) ≤
      2 * ∫ x, (g x - φ x) ^ 2 ∂(μCube n) + 2 * ∫ x, (φ x - ψk k x) ^ 2 ∂(μCube n) := by
    calc ∫ x, (g x - ψk k x) ^ 2 ∂(μCube n)
        ≤ ∫ x, (2 * (g x - φ x) ^ 2 + 2 * (φ x - ψk k x) ^ 2) ∂(μCube n) :=
          integral_mono hg_ψ ((hphi_g.const_mul 2).add (hphi_ψ.const_mul 2)) hpt
      _ = ∫ x, 2 * (g x - φ x) ^ 2 ∂(μCube n) + ∫ x, 2 * (φ x - ψk k x) ^ 2 ∂(μCube n) :=
          integral_add (hphi_g.const_mul 2) (hphi_ψ.const_mul 2)
      _ = 2 * ∫ x, (g x - φ x) ^ 2 ∂(μCube n) + 2 * ∫ x, (φ x - ψk k x) ^ 2 ∂(μCube n) := by
          rw [integral_const_mul, integral_const_mul]
  linarith

private lemma periodicCoord_half_shift {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} (hper : PeriodicCoord ψ)
    (x y : Fin n → ℝ) :
    ψ (x - y) = ψ (x - fun p => if y p ≤ 1 / 2 then y p else y p - 1) := by
  let y' : Fin n → ℝ := fun p => if y p ≤ 1 / 2 then y p else y p - 1
  have hstep : ∀ k : ℕ, k ≤ n →
      ψ (fun p : Fin n => if (p : ℕ) < k then x p - y' p else x p - y p) = ψ (x - y) := by
    intro k hk
    induction k with
    | zero => simp [Pi.sub_def]
    | succ k ih =>
        let q : Fin n := ⟨k, hk⟩
        have hrec := ih (Nat.le_of_lt hk)
        let s : ℤ := if y q ≤ 1 / 2 then 0 else 1
        have hupd : Function.update (fun p : Fin n => if (p : ℕ) < k then x p - y' p else x p - y p) q
            ((fun p : Fin n => if (p : ℕ) < k then x p - y' p else x p - y p) q + (s : ℝ)) =
            (fun p : Fin n => if (p : ℕ) < k + 1 then x p - y' p else x p - y p) := by
          ext p
          by_cases hpq : p = q
          · subst hpq
            simp only [Function.update_self, q, lt_self_iff_false, ↓reduceIte,
              lt_add_iff_pos_right, zero_lt_one]
            dsimp only [y', s]
            split_ifs
            · simp
            · simp; ring
          · have hp_ne : (p : ℕ) ≠ k := fun h => hpq (Fin.ext h)
            rw [Function.update_of_ne hpq]
            have : (p : ℕ) < k + 1 ↔ (p : ℕ) < k := by omega
            simp [this]
        rw [← hupd, periodicCoord_zsmul hper]
        exact hrec
  have heq := hstep n le_rfl
  convert heq.symm using 2
  ext p
  simp [p.isLt, y']

private lemma periodicCoord_kern_mul_sub {n m : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord ψ) (x : Fin n → ℝ) :
    PeriodicCoord (fun z : Fin n → ℝ => kern n m z * ψ (x - z)) := fun z q => by
  have hupd : x - Function.update z q (z q + 1) =
      Function.update (x - z) q ((x - z) q + (-1 : ℤ)) := by
    ext p; by_cases hpq : p = q
    · subst hpq; simp; ring
    · simp [hpq]
  dsimp only
  rw [kern_periodic n m z q, hupd, periodicCoord_zsmul hper]

private lemma conv_eq_sub_periodic {n m : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord ψ) (hcont : Continuous ψ) (x : Fin n → ℝ) :
    conv n m ψ x = ∫ y, kern n m y * ψ (x - y) ∂(μCube n) := by
  have hF_cont : Continuous (fun z : Fin n → ℝ => kern n m z * ψ (x - z)) :=
    (kern_contDiff n m).continuous.mul (hcont.comp (continuous_const.sub continuous_id))
  have hF_int : Integrable (fun z : Fin n → ℝ => kern n m z * ψ (x - z)) (μCube n) :=
    integrable_cube_of_continuousOn hF_cont.continuousOn
  have hsub := (integrable_cube_periodic_sub_left
    (periodicCoord_kern_mul_sub (m := m) hper x) hF_int x).2
  rw [conv, ← hsub]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [sub_sub_cancel])

private lemma conv_continuous_periodic_pointwise_le {n m : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord ψ) (hcont : Continuous ψ)
    {B η r : ℝ} (_hB_nn : 0 ≤ B) (hB : ∀ u, |ψ u| ≤ B) (hη : 0 < η)
    (hr0 : 0 < r) (hr1 : r < 1 / 2)
    (hsmall_fn : ∀ x ∈ cube n, ∀ y ∈ cube n, (¬∃ p : Fin n, y p ∈ Set.Icc r (1 - r)) →
      |ψ (x - y) - ψ x| ≤ η)
    {x : Fin n → ℝ} (hx : x ∈ cube n) :
    |conv n m ψ x - ψ x| ≤ η + (2 * B + 1) * (n : ℝ) * ∫ t in Set.Icc r (1 - r), kern1 m t := by
  have hdiff_eq : conv n m ψ x - ψ x = ∫ y, kern n m y * (ψ (x - y) - ψ x) ∂(μCube n) := by
    have hint1 : Integrable (fun y => kern n m y * ψ (x - y)) (μCube n) :=
      integrable_cube_of_continuousOn
        ((kern_contDiff n m).continuous.mul (hcont.comp (continuous_const.sub continuous_id))).continuousOn
    have hint2 : Integrable (fun y => kern n m y * ψ x) (μCube n) :=
      (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn).mul_const (ψ x)
    have hconv_y := conv_eq_sub_periodic (m := m) hper hcont x
    have hψ_eq : ∫ y, kern n m y * ψ x ∂(μCube n) = ψ x := by
      rw [integral_mul_const, kern_integral_eq_one n m, one_mul]
    calc conv n m ψ x - ψ x
        = (∫ y, kern n m y * ψ (x - y) ∂(μCube n)) - ∫ y, kern n m y * ψ x ∂(μCube n) := by
          rw [hconv_y, hψ_eq]
      _ = ∫ y, (kern n m y * ψ (x - y) - kern n m y * ψ x) ∂(μCube n) := (integral_sub hint1 hint2).symm
      _ = ∫ y, kern n m y * (ψ (x - y) - ψ x) ∂(μCube n) :=
          integral_congr_ae (Eventually.of_forall fun y => by ring)
  let tailInd : (Fin n → ℝ) → ℝ :=
    ({y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)}).indicator (kern n m)
  have hmeas_set : MeasurableSet {y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)} := by
    rw [show {y : Fin n → ℝ | ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)} =
        ⋃ p : Fin n, (fun y : Fin n → ℝ => y p) ⁻¹' Set.Icc r (1 - r) by ext; simp]
    exact MeasurableSet.iUnion fun p => measurableSet_Icc.preimage (measurable_pi_apply p)
  have hk_int := integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn
  have htail_int : Integrable tailInd (μCube n) := hk_int.indicator hmeas_set
  let maj : (Fin n → ℝ) → ℝ := fun y => η * kern n m y + (2 * B + 1) * tailInd y
  have hmaj_int : Integrable maj (μCube n) := (hk_int.const_mul η).add (htail_int.const_mul (2 * B + 1))
  have hpt_maj : ∀ᵐ y ∂(μCube n), ‖kern n m y * (ψ (x - y) - ψ x)‖ ≤ maj y := by
    filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kern_nonneg n m y)]
    by_cases hex : ∃ p : Fin n, y p ∈ Set.Icc r (1 - r)
    · have hbd : |ψ (x - y) - ψ x| ≤ 2 * B + 1 := by
        calc |ψ (x - y) - ψ x| ≤ |ψ (x - y)| + |ψ x| := abs_sub _ _
          _ ≤ B + B := add_le_add (hB _) (hB _)
          _ ≤ 2 * B + 1 := by linarith
      have hm_eq : maj y = η * kern n m y + (2 * B + 1) * kern n m y := by
        dsimp only [maj, tailInd]
        rw [Set.indicator_of_mem hex]
      rw [hm_eq]
      nlinarith [mul_nonneg hη.le (kern_nonneg n m y)]
    · have hm_eq : maj y = η * kern n m y := by
        dsimp only [maj, tailInd]
        rw [Set.indicator_of_notMem hex, mul_zero, add_zero]
      rw [hm_eq, mul_comm (kern n m y)]
      exact mul_le_mul_of_nonneg_right (hsmall_fn x hx y hy hex) (kern_nonneg n m y)
  have hnorm_le : |conv n m ψ x - ψ x| ≤ ∫ y, maj y ∂(μCube n) := by
    rw [hdiff_eq, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le hmaj_int hpt_maj
  have hint_maj : ∫ y, maj y ∂(μCube n) =
      η * 1 + (2 * B + 1) * ∫ y, tailInd y ∂(μCube n) := by
    have h1 : ∫ y, maj y ∂(μCube n) =
        η * (∫ y, kern n m y ∂(μCube n)) + (2 * B + 1) * ∫ y, tailInd y ∂(μCube n) := by
      dsimp only [maj]
      rw [integral_add (hk_int.const_mul η) (htail_int.const_mul (2 * B + 1)),
        integral_const_mul, integral_const_mul]
    rw [h1, kern_integral_eq_one n m]
  have htail_eq : tailInd = fun y : Fin n → ℝ =>
      if ∃ p : Fin n, y p ∈ Set.Icc r (1 - r) then kern n m y else 0 := by
    ext y; simp [tailInd, Set.indicator]
  have htail_le := kern_complement_integral_le (n := n) (m := m) hr0 hr1
  rw [← htail_eq] at htail_le
  rw [hint_maj, mul_one] at hnorm_le
  have hmul_tail := mul_le_mul_of_nonneg_left htail_le (by linarith : 0 ≤ 2 * B + 1)
  linarith

private lemma conv_continuous_periodic_tendsto {n : ℕ} {ψ : (Fin n → ℝ) → ℝ}
    (hper : PeriodicCoord ψ) (hcont : Continuous ψ) :
    Tendsto (fun m : ℕ => ∫ x, (conv n m ψ x - ψ x) ^ 2 ∂(μCube n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  let B := max M0 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hB : ∀ u : Fin n → ℝ, |ψ u| ≤ B := fun u => by
    rw [← periodicCoord_fractVec hper u]
    have hmem : fractVec u ∈ cube n := ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
    have h1 := hM0 (fractVec u) hmem
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let η := Real.sqrt (ε / 8)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have huc : UniformContinuousOn ψ (Set.Icc (-1 : Fin n → ℝ) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, huc_δ⟩ := huc η hη_pos
  let r := min (δ / 2) (1 / 4 : ℝ)
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hsmall_fn : ∀ x ∈ cube n, ∀ y ∈ cube n, (¬∃ p : Fin n, y p ∈ Set.Icc r (1 - r)) →
      |ψ (x - y) - ψ x| ≤ η := fun x hx y hy hex => by
    push Not at hex
    let y' : Fin n → ℝ := fun p => if y p ≤ 1 / 2 then y p else y p - 1
    have hy'_bd : ∀ p : Fin n, |y' p| < r := fun p => by
      have hnot := hex p
      dsimp only [y']
      by_cases h12 : y p ≤ 1 / 2
      · simp only [h12, ↓reduceIte]
        have hlt : y p < r := by
          by_contra hge
          push Not at hge
          exact hnot ⟨hge, h12.trans (by linarith)⟩
        exact abs_lt.mpr ⟨by linarith [show (0 : ℝ) ≤ y p from hy.1 p], hlt⟩
      · simp only [h12, ↓reduceIte]
        have hgt : 1 - r < y p := by
          by_contra hle
          push Not at hle
          exact hnot ⟨by linarith, hle⟩
        exact abs_lt.mpr ⟨by linarith, by linarith [show y p ≤ (1 : ℝ) from hy.2 p]⟩
    have hx_mem : x ∈ Set.Icc (-1 : Fin n → ℝ) 2 :=
      ⟨fun p => show (-1 : ℝ) ≤ x p by linarith [show (0 : ℝ) ≤ x p from hx.1 p],
       fun p => show x p ≤ (2 : ℝ) by linarith [show x p ≤ (1 : ℝ) from hx.2 p]⟩
    have hxy'_mem : x - y' ∈ Set.Icc (-1 : Fin n → ℝ) 2 :=
      ⟨fun p => by
         have h2 := abs_lt.mp (hy'_bd p)
         show (-1 : ℝ) ≤ x p - y' p
         linarith [show (0 : ℝ) ≤ x p from hx.1 p],
       fun p => by
         have h2 := abs_lt.mp (hy'_bd p)
         show x p - y' p ≤ (2 : ℝ)
         linarith [show x p ≤ (1 : ℝ) from hx.2 p]⟩
    have hdist : dist (x - y') x < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hle_r : ‖y'‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).mpr fun p => by
        rw [Real.norm_eq_abs]; exact (hy'_bd p).le
      exact hle_r.trans_lt hr_lt_δ
    rw [periodicCoord_half_shift hper x y]
    have h1 := huc_δ (x - y') hxy'_mem x hx_mem hdist
    rw [Real.dist_eq] at h1
    exact h1.le
  have hconc := kern1_concentrate hr0 hr1
  have hconc_scaled : Tendsto (fun m : ℕ => (2 * B + 1) * (n : ℝ) * ∫ t in Set.Icc r (1 - r), kern1 m t)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul hconc :
      Tendsto (fun m => ((2 * B + 1) * (n : ℝ)) * ∫ t in Set.Icc r (1 - r), kern1 m t)
        atTop (𝓝 (((2 * B + 1) * (n : ℝ)) * 0)))
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hconc_scaled) η hη_pos
  refine ⟨N, fun m hm => ?_⟩
  have hm_tail : (2 * B + 1) * (n : ℝ) * ∫ t in Set.Icc r (1 - r), kern1 m t < η := by
    have := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg] at this
    · exact this
    · refine mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _))
        (setIntegral_nonneg measurableSet_Icc fun t _ => kern1_nonneg m t)
  have hψ_mem : MemLp ψ 2 (μCube n) := memLp_cube_of_continuousOn 2 hcont.continuousOn
  have hconv_cont := conv_continuous (m := m) (hψ_mem.integrable one_le_two)
  have hconv_mem := memLp_cube_of_continuousOn 2 hconv_cont.continuousOn
  have hsq_int : Integrable (fun x => (conv n m ψ x - ψ x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (hconv_mem.sub hψ_mem).aestronglyMeasurable).mp (hconv_mem.sub hψ_mem)
  have hsq_bd : ∀ᵐ x ∂(μCube n), (conv n m ψ x - ψ x) ^ 2 ≤ ε / 2 := by
    filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
    have hpt := conv_continuous_periodic_pointwise_le (m := m) hper hcont hB_nn hB hη_pos hr0 hr1 hsmall_fn hx
    have h1 : |conv n m ψ x - ψ x| ≤ 2 * η := by linarith
    have h2 : (conv n m ψ x - ψ x) ^ 2 ≤ (2 * η) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h3 : (2 * η) ^ 2 = ε / 2 := by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (by positivity)]
      ring
    linarith
  have hmono : ∫ x, (conv n m ψ x - ψ x) ^ 2 ∂(μCube n) ≤ ∫ _ : Fin n → ℝ, ε / 2 ∂(μCube n) :=
    integral_mono_ae hsq_int (integrable_const _) hsq_bd
  rw [integral_const, smul_eq_mul, Measure.real_def, μCube_univ, ENNReal.toReal_one, one_mul] at hmono
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  linarith

lemma conv_tendsto_L2 {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : MemLp g 2 (μCube n)) :
    Tendsto (fun m : ℕ => ∫ x, (conv n m g x - g x) ^ 2 ∂(μCube n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ψ, hψ_per, hψ_cont, hψ_approx⟩ := periodic_cut_approx hg (by positivity : 0 < ε / 9)
  have hψ_mem : MemLp ψ 2 (μCube n) := memLp_cube_of_continuousOn 2 hψ_cont.continuousOn
  have hψ_int : Integrable ψ (μCube n) := hψ_mem.integrable one_le_two
  have hg_int : Integrable g (μCube n) := hg.integrable one_le_two
  have htend_ψ := conv_continuous_periodic_tendsto hψ_per hψ_cont
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_ψ) (ε / 9) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hm_ψ : ∫ x, (conv n m ψ x - ψ x) ^ 2 ∂(μCube n) < ε / 9 := by
    have := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)] at this
    exact this
  have hdiff_mem : MemLp (fun x => g x - ψ x) 2 (μCube n) := hg.sub hψ_mem
  have hconv_contr := (conv_memLp_two (m := m) hdiff_mem).2
  have hconv_mem := (conv_memLp_two (m := m) hg).1
  have hconv_ψ_mem := (conv_memLp_two (m := m) hψ_mem).1
  have hsq1 : Integrable (fun x => (conv n m g x - g x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (hconv_mem.sub hg).aestronglyMeasurable).mp (hconv_mem.sub hg)
  have hsq2 : Integrable (fun x => (conv n m (fun z => g z - ψ z) x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (conv_memLp_two (m := m) hdiff_mem).1.aestronglyMeasurable).mp
      (conv_memLp_two (m := m) hdiff_mem).1
  have hsq3 : Integrable (fun x => (conv n m ψ x - ψ x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (hconv_ψ_mem.sub hψ_mem).aestronglyMeasurable).mp
      (hconv_ψ_mem.sub hψ_mem)
  have hsq4 : Integrable (fun x => (ψ x - g x) ^ 2) (μCube n) :=
    (memLp_two_iff_integrable_sq (hψ_mem.sub hg).aestronglyMeasurable).mp (hψ_mem.sub hg)
  have hpt : ∀ x, (conv n m g x - g x) ^ 2 ≤
      3 * (conv n m (fun z => g z - ψ z) x) ^ 2 +
        3 * (conv n m ψ x - ψ x) ^ 2 + 3 * (ψ x - g x) ^ 2 := fun x => by
    rw [conv_sub hg_int hψ_int x]
    set a := conv n m g x - conv n m ψ x
    set b := conv n m ψ x - ψ x
    set c := ψ x - g x
    have habc : conv n m g x - g x = a + b + c := by ring
    rw [habc]
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hle_sum : ∫ x, (conv n m g x - g x) ^ 2 ∂(μCube n) ≤
      3 * ∫ x, (conv n m (fun z => g z - ψ z) x) ^ 2 ∂(μCube n) +
        3 * ∫ x, (conv n m ψ x - ψ x) ^ 2 ∂(μCube n) +
        3 * ∫ x, (ψ x - g x) ^ 2 ∂(μCube n) := by
    calc ∫ x, (conv n m g x - g x) ^ 2 ∂(μCube n)
        ≤ ∫ x, (3 * (conv n m (fun z => g z - ψ z) x) ^ 2 +
            3 * (conv n m ψ x - ψ x) ^ 2 + 3 * (ψ x - g x) ^ 2) ∂(μCube n) :=
          integral_mono hsq1 (((hsq2.const_mul 3).add (hsq3.const_mul 3)).add (hsq4.const_mul 3)) hpt
      _ = ∫ x, (3 * (conv n m (fun z => g z - ψ z) x) ^ 2 + 3 * (conv n m ψ x - ψ x) ^ 2) ∂(μCube n) +
            ∫ x, 3 * (ψ x - g x) ^ 2 ∂(μCube n) :=
          integral_add ((hsq2.const_mul 3).add (hsq3.const_mul 3)) (hsq4.const_mul 3)
      _ = ∫ x, 3 * (conv n m (fun z => g z - ψ z) x) ^ 2 ∂(μCube n) +
            ∫ x, 3 * (conv n m ψ x - ψ x) ^ 2 ∂(μCube n) +
            ∫ x, 3 * (ψ x - g x) ^ 2 ∂(μCube n) := by
          rw [integral_add (hsq2.const_mul 3) (hsq3.const_mul 3)]
      _ = 3 * ∫ x, (conv n m (fun z => g z - ψ z) x) ^ 2 ∂(μCube n) +
            3 * ∫ x, (conv n m ψ x - ψ x) ^ 2 ∂(μCube n) +
            3 * ∫ x, (ψ x - g x) ^ 2 ∂(μCube n) := by
          rw [integral_const_mul, integral_const_mul, integral_const_mul]
  have hψ_sym : ∫ x, (ψ x - g x) ^ 2 ∂(μCube n) = ∫ x, (g x - ψ x) ^ 2 ∂(μCube n) := by
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hψ_sym] at hle_sum
  have hnn : 0 ≤ ∫ x, (conv n m g x - g x) ^ 2 ∂(μCube n) :=
    integral_nonneg fun x => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  linarith

end

end TriangleLogSavingQ13
