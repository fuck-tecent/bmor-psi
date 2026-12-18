import Conjectures.TriangleLogSaving.Q13.WeakDeriv

namespace TriangleLogSavingQ13

open MeasureTheory Filter
open scoped Topology

noncomputable section

private def psiM (s M t : ℝ) : ℝ :=
  if t ≤ M then Real.exp (s * t / 2)
  else Real.exp (s * M / 2) * (2 - Real.exp (-s * (t - M) / 2))

private def psiM' (s M t : ℝ) : ℝ :=
  if t ≤ M then (s / 2) * Real.exp (s * t / 2)
  else (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)

private lemma psiM'_continuous (s M : ℝ) : Continuous (psiM' s M) := by
  have hc1 : Continuous (fun t : ℝ => (s / 2) * Real.exp (s * t / 2)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2))
  have hc2 : Continuous (fun t : ℝ => (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)) :=
    continuous_const.mul (Real.continuous_exp.comp
      (((continuous_const.mul (continuous_id.sub continuous_const)).div_const 2)))
  have hpatch : Continuous (fun t : ℝ => if t ≤ M then (s / 2) * Real.exp (s * t / 2)
      else (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)) :=
    hc1.if_le hc2 continuous_id continuous_const fun t ht => by
      have htM : t = M := ht
      subst htM
      simp
  exact hpatch

private lemma psiM_hd1 (s y : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (s * u / 2)) ((s / 2) * Real.exp (s * y / 2)) y := by
  have hlin : HasDerivAt (fun u : ℝ => s * u / 2) (s / 2) y := by
    have h1 : HasDerivAt (fun u : ℝ => s * u) (s * 1) y := (hasDerivAt_id' y).const_mul s
    simpa only [mul_one] using h1.div_const 2
  simpa only [Function.comp_def, mul_comm (Real.exp _) (s / 2)] using
    (Real.hasDerivAt_exp (s * y / 2)).comp y hlin

private lemma psiM_hd2 (s M y : ℝ) :
    HasDerivAt (fun u : ℝ => Real.exp (s * M / 2) * (2 - Real.exp (-s * (u - M) / 2)))
      ((s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (y - M) / 2)) y := by
  have hlin : HasDerivAt (fun u : ℝ => -s * (u - M) / 2) (-s / 2) y := by
    have h1 : HasDerivAt (fun u : ℝ => u - M) 1 y := (hasDerivAt_id' y).sub_const M
    have h2 : HasDerivAt (fun u : ℝ => -s * (u - M)) (-s * 1) y := h1.const_mul (-s)
    simpa only [mul_one] using h2.div_const 2
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-s * (u - M) / 2))
      (Real.exp (-s * (y - M) / 2) * (-s / 2)) y := hlin.exp
  have hsub : HasDerivAt (fun u : ℝ => 2 - Real.exp (-s * (u - M) / 2))
      (-(Real.exp (-s * (y - M) / 2) * (-s / 2))) y := hexp.const_sub 2
  have hmul := hsub.const_mul (Real.exp (s * M / 2))
  exact hmul.congr_deriv (by ring)

private lemma psiM_hasDerivAt (s M t : ℝ) : HasDerivAt (psiM s M) (psiM' s M t) t := by
  let f1 : ℝ → ℝ := fun y => Real.exp (s * y / 2)
  let f2 : ℝ → ℝ := fun y => Real.exp (s * M / 2) * (2 - Real.exp (-s * (y - M) / 2))
  have hd1 := fun y => psiM_hd1 s y
  have hd2 := fun y => psiM_hd2 s M y
  rcases lt_trichotomy t M with hlt | h_eq | hgt
  · have h_ev : psiM s M =ᶠ[𝓝 t] f1 := by
      filter_upwards [Iio_mem_nhds hlt] with y hy
      have hy_le : y ≤ M := (Set.mem_Iio.mp hy).le
      simp only [psiM, f1, hy_le, ↓reduceIte]
    have h1 := (hd1 t).congr_of_eventuallyEq h_ev
    simpa only [psiM', hlt.le, ↓reduceIte] using h1
  · have heq_Iic : Set.EqOn (psiM s M) f1 (Set.Iic M) := fun y hy => by
      have hy_le : y ≤ M := Set.mem_Iic.mp hy
      simp only [psiM, f1, hy_le, ↓reduceIte]
    have heq_Ici : Set.EqOn (psiM s M) f2 (Set.Ici M) := fun y hy => by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp hy) with rfl | hgt'
      · simp [psiM, f2]; norm_num
      · simp [psiM, f2, not_le_of_gt hgt']
    have hw1 : HasDerivWithinAt (psiM s M) ((s / 2) * Real.exp (s * M / 2)) (Set.Iic M) M :=
      (hd1 M).hasDerivWithinAt.congr heq_Iic (heq_Iic (Set.mem_Iic.mpr le_rfl))
    have hw2 : HasDerivWithinAt (psiM s M) ((s / 2) * Real.exp (s * M / 2)) (Set.Ici M) M := by
      have h2 := (hd2 M).hasDerivWithinAt.congr heq_Ici (heq_Ici (Set.mem_Ici.mpr le_rfl))
      simpa using h2
    have huni : HasDerivWithinAt (psiM s M) ((s / 2) * Real.exp (s * M / 2)) (Set.Iic M ∪ Set.Ici M) M :=
      hw1.union hw2
    rw [Set.Iic_union_Ici] at huni
    have hderiv_M := huni.hasDerivAt Filter.univ_mem
    simpa only [h_eq, psiM', le_rfl, ↓reduceIte] using hderiv_M
  · have h_ev : psiM s M =ᶠ[𝓝 t] f2 := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy
      have hy_gt : M < y := Set.mem_Ioi.mp hy
      simp only [psiM, f2, not_le_of_gt hy_gt, ↓reduceIte]
    have h2 := (hd2 t).congr_of_eventuallyEq h_ev
    simpa only [psiM', not_le_of_gt hgt, ↓reduceIte] using h2

private lemma psiM_contDiff (s M : ℝ) : ContDiff ℝ 1 (psiM s M) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun t => ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (psiM' s M t),
    ?_, fun t => (psiM_hasDerivAt s M t).hasFDerivAt⟩
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous).comp
    (psiM'_continuous s M)

private lemma psiM_bounds {s : ℝ} (hs : 0 < s) (M t : ℝ) :
    0 < psiM s M t ∧ psiM s M t ≤ 2 * Real.exp (s * M / 2) ∧
    psiM s M t ≤ 2 * Real.exp (s * t / 2) ∧
    0 < psiM' s M t ∧ psiM' s M t ≤ (s / 2) * Real.exp (s * M / 2) ∧
    (psiM' s M t) ^ 2 ≤ (s ^ 2 / 4) * Real.exp (s * t) := by
  dsimp only [psiM, psiM']
  by_cases htm : t ≤ M
  · simp only [htm, ↓reduceIte]
    have hexp_pos : 0 < Real.exp (s * t / 2) := Real.exp_pos _
    have hexp_le : Real.exp (s * t / 2) ≤ Real.exp (s * M / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hsq : ((s / 2) * Real.exp (s * t / 2)) ^ 2 = (s ^ 2 / 4) * Real.exp (s * t) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    refine ⟨hexp_pos, by linarith, by linarith, mul_pos (by positivity) hexp_pos,
      mul_le_mul_of_nonneg_left hexp_le (by positivity), hsq.le⟩
  · push Not at htm
    simp only [not_le_of_gt htm, ↓reduceIte]
    have harg : -s * (t - M) / 2 < 0 := by nlinarith
    have he1 : Real.exp (-s * (t - M) / 2) < 1 := Real.exp_lt_one_iff.mpr harg
    have he0 : 0 < Real.exp (-s * (t - M) / 2) := Real.exp_pos _
    have hM_pos : 0 < Real.exp (s * M / 2) := Real.exp_pos _
    have hMt_le : Real.exp (s * M / 2) ≤ Real.exp (s * t / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hpos : 0 < Real.exp (s * M / 2) * (2 - Real.exp (-s * (t - M) / 2)) :=
      mul_pos hM_pos (by linarith)
    have hbdM : Real.exp (s * M / 2) * (2 - Real.exp (-s * (t - M) / 2)) ≤ 2 * Real.exp (s * M / 2) := by
      nlinarith
    have hbdt : Real.exp (s * M / 2) * (2 - Real.exp (-s * (t - M) / 2)) ≤ 2 * Real.exp (s * t / 2) := by
      nlinarith
    have hd_pos : 0 < (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2) :=
      mul_pos (mul_pos (by positivity) hM_pos) he0
    have hd_M : (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2) ≤
        (s / 2) * Real.exp (s * M / 2) := by
      nlinarith [mul_nonneg (by positivity : 0 ≤ s / 2) hM_pos.le]
    have hprod_exp : Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2) ≤ Real.exp (s * t / 2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hd_t : (s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2) ≤
        (s / 2) * Real.exp (s * t / 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod_exp (by positivity)
    have hd_sq : ((s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)) ^ 2 ≤
        (s ^ 2 / 4) * Real.exp (s * t) := by
      have h1 : ((s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)) ^ 2 ≤
          ((s / 2) * Real.exp (s * t / 2)) ^ 2 := by
        rw [← sq_abs ((s / 2) * Real.exp (s * M / 2) * Real.exp (-s * (t - M) / 2)),
          ← sq_abs ((s / 2) * Real.exp (s * t / 2))]
        exact pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_pos hd_pos, abs_of_pos (by positivity)]; exact hd_t) 2
      have h2 : ((s / 2) * Real.exp (s * t / 2)) ^ 2 = (s ^ 2 / 4) * Real.exp (s * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      exact h1.trans h2.le
    exact ⟨hpos, hbdM, hbdt, hd_pos, hd_M, hd_sq⟩

private lemma psiM_sq_log_bound {s : ℝ} (hs : 0 < s) {M : ℝ} (hM : 0 ≤ M) (t : ℝ) :
    |(psiM s M t) ^ 2 * Real.log ((psiM s M t) ^ 2)| ≤
      (4 * Real.log 4 + 4 * s * |t|) * Real.exp (s * t) := by
  have hb := psiM_bounds hs M t
  rcases le_or_gt t 0 with ht0 | ht0
  · have htm : t ≤ M := ht0.trans hM
    have hpsi : psiM s M t = Real.exp (s * t / 2) := by simp [psiM, htm]
    have hsq : (psiM s M t) ^ 2 = Real.exp (s * t) := by
      rw [hpsi, ← Real.exp_nat_mul]; ring_nf
    rw [hsq, Real.log_exp, abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos hs,
      mul_comm (Real.exp (s * t))]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hlog4 : 0 ≤ 4 * Real.log 4 := by positivity
    nlinarith [abs_nonneg t]
  · have hge1 : 1 ≤ psiM s M t := by
      dsimp only [psiM]
      by_cases htm : t ≤ M
      · simp only [htm, ↓reduceIte, Real.one_le_exp_iff]
        nlinarith
      · simp only [htm, ↓reduceIte]
        have hM_ge1 : 1 ≤ Real.exp (s * M / 2) := Real.one_le_exp (by positivity)
        have harg : -s * (t - M) / 2 ≤ 0 := by nlinarith [lt_of_not_ge htm]
        have he1 : Real.exp (-s * (t - M) / 2) ≤ 1 := Real.exp_le_one_iff.mpr harg
        nlinarith
    have hsq_ge1 : 1 ≤ (psiM s M t) ^ 2 := by nlinarith
    have hsq_le : (psiM s M t) ^ 2 ≤ 4 * Real.exp (s * t) := by
      have h1 : (psiM s M t) ^ 2 ≤ (2 * Real.exp (s * t / 2)) ^ 2 :=
        pow_le_pow_left₀ hb.1.le hb.2.2.1 2
      have h2 : (2 * Real.exp (s * t / 2)) ^ 2 = 4 * Real.exp (s * t) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      exact h1.trans h2.le
    have hlog_nn : 0 ≤ Real.log ((psiM s M t) ^ 2) := Real.log_nonneg hsq_ge1
    have hlog_le : Real.log ((psiM s M t) ^ 2) ≤ Real.log 4 + s * t := by
      have h1 := Real.log_le_log (by positivity) hsq_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      exact h1
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hlog_nn), abs_of_pos ht0]
    have h1 : (psiM s M t) ^ 2 * Real.log ((psiM s M t) ^ 2) ≤
        (4 * Real.exp (s * t)) * (Real.log 4 + s * t) :=
      mul_le_mul hsq_le hlog_le hlog_nn (by positivity)
    linarith

private lemma abs_sq_mul_log_sq_le (B : ℝ) (hB : 0 ≤ B) {r : ℝ} (hr0 : 0 ≤ r) (hrB : r ≤ B) :
    |r ^ 2 * Real.log (r ^ 2)| ≤ Real.exp (-1) + B ^ 2 * |Real.log (B ^ 2)| := by
  by_cases hr0' : r = 0
  · subst hr0'; simp; positivity
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
  by_cases hr1 : r ≤ 1
  · have hsq_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
    have hsq_le : r ^ 2 ≤ 1 := by nlinarith
    have hlog_np : Real.log (r ^ 2) ≤ 0 := Real.log_nonpos hsq_pos.le hsq_le
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hsq_pos.le hlog_np)]
    have hexp : r ^ 2 * Real.exp 1 * (-Real.log (r ^ 2)) ≤ 1 := by
      have h_ineq : -Real.log (r ^ 2) - 1 ≤ Real.exp (-Real.log (r ^ 2) - 1) - 1 + 1 := by
        linarith [Real.add_one_le_exp (-Real.log (r ^ 2) - 1)]
      have h_simp : -Real.log (r ^ 2) ≤ Real.exp (-Real.log (r ^ 2) - 1) := by
        have := Real.add_one_le_exp (-Real.log (r ^ 2) - 1)
        linarith
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log hsq_pos] at h_simp
      have h2 := mul_le_mul_of_nonneg_left h_simp (mul_nonneg hsq_pos.le (Real.exp_pos 1).le)
      have h3 : r ^ 2 * Real.exp 1 * ((r ^ 2)⁻¹ / Real.exp 1) = 1 := by
        field_simp [hsq_pos.ne', (Real.exp_pos 1).ne']
      linarith
    have hdiv : -(r ^ 2 * Real.log (r ^ 2)) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos 1)]
      linarith
    have hnn : 0 ≤ B ^ 2 * |Real.log (B ^ 2)| := by positivity
    linarith
  · push Not at hr1
    have hB1 : 1 ≤ B := hr1.le.trans hrB
    have hsq_ge1 : 1 ≤ r ^ 2 := by nlinarith
    have hsq_le : r ^ 2 ≤ B ^ 2 := by nlinarith
    have hlog_nn : 0 ≤ Real.log (r ^ 2) := Real.log_nonneg hsq_ge1
    have hlog_le : Real.log (r ^ 2) ≤ Real.log (B ^ 2) := Real.log_le_log (by positivity) hsq_le
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hlog_nn),
      abs_of_nonneg (Real.log_nonneg (by nlinarith : 1 ≤ B ^ 2))]
    have hmul : r ^ 2 * Real.log (r ^ 2) ≤ B ^ 2 * Real.log (B ^ 2) :=
      mul_le_mul hsq_le hlog_le hlog_nn (sq_nonneg _)
    linarith [Real.exp_pos (-1)]

private lemma conv_le_const {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (μCube n))
    {C : ℝ} (hC : ∀ z ∈ cube n, g z ≤ C) (x : Fin n → ℝ) :
    conv n m g x ≤ C := by
  dsimp only [conv]
  have hk_cont : Continuous (fun z => kern n m (x - z)) :=
    (kern_contDiff n m).continuous.comp (continuous_const.sub continuous_id)
  have h1 : Integrable (fun z => kern n m (x - z) * g z) (μCube n) := by
    obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hk_cont.continuousOn
    refine hg.bdd_mul (c := M1) hk_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with z hz
    exact hM1 z hz
  have hk_int : Integrable (fun z => kern n m (x - z)) (μCube n) :=
    (integrable_cube_periodic_sub_left (kern_periodic n m)
      (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn) x).1
  have hk_one : ∫ z, kern n m (x - z) ∂(μCube n) = 1 := by
    rw [(integrable_cube_periodic_sub_left (kern_periodic n m)
      (integrable_cube_of_continuousOn (kern_contDiff n m).continuous.continuousOn) x).2]
    exact kern_integral_eq_one n m
  have hpt : (fun z => kern n m (x - z) * g z) ≤ᵐ[μCube n] fun z => kern n m (x - z) * C := by
    filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with z hz
    exact mul_le_mul_of_nonneg_left (hC z hz) (kern_nonneg n m _)
  have hmono := integral_mono_ae h1 (hk_int.mul_const C) hpt
  rw [integral_mul_const, hk_one, one_mul] at hmono
  exact hmono

private lemma conv_nonneg {n m : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_nonneg : ∀ z ∈ cube n, 0 ≤ g z) (x : Fin n → ℝ) :
    0 ≤ conv n m g x := by
  dsimp only [conv]
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with z hz
  exact mul_nonneg (kern_nonneg n m _) (hg_nonneg z hz)

private lemma psiM_memLp {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : MemLp Φ 2 (μCube n))
    {s : ℝ} (_hs : 0 < s) (M : ℝ) :
    MemLp (fun x => psiM s M (Φ x)) 2 (μCube n) := by
  have hmeas : AEStronglyMeasurable (fun x => psiM s M (Φ x)) (μCube n) :=
    (psiM_contDiff s M).continuous.comp_aestronglyMeasurable hΦ.aestronglyMeasurable
  refine MemLp.of_bound hmeas (2 * Real.exp (s * M / 2)) ?_
  filter_upwards with x
  have hb := psiM_bounds _hs M (Φ x)
  rw [Real.norm_eq_abs, abs_of_pos hb.1]
  exact hb.2.1

private lemma psiM'_mul_memLp {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} (hΦ : MemLp Φ 2 (μCube n))
    {u : (Fin n → ℝ) → ℝ} (hu : MemLp u 2 (μCube n)) {s : ℝ} (hs : 0 < s) (M : ℝ) :
    MemLp (fun x => psiM' s M (Φ x) * u x) 2 (μCube n) := by
  have hmeas : AEStronglyMeasurable (fun x => psiM' s M (Φ x) * u x) (μCube n) :=
    ((psiM'_continuous s M).comp_aestronglyMeasurable hΦ.aestronglyMeasurable).mul hu.aestronglyMeasurable
  refine MemLp.mono' (hu.abs.const_mul ((s / 2) * Real.exp (s * M / 2))) hmeas ?_
  filter_upwards with x
  have hb := psiM_bounds hs M (Φ x)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos hb.2.2.2.1]
  exact mul_le_mul_of_nonneg_right hb.2.2.2.2.1 (abs_nonneg _)

private lemma psiM_weak_deriv {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {U : (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : MemLp Φ 2 (μCube n)) (hU : ∀ p, MemLp (fun x => U x p) 2 (μCube n))
    (hweak : ∀ p (H : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 H → PeriodicCoord H →
      (∫ x, Φ x * partialD H x p ∂(μCube n)) = -(∫ x, U x p * H x ∂(μCube n)))
    {s : ℝ} (hs : 0 < s) (M : ℝ) (p : Fin n) (H : (Fin n → ℝ) → ℝ)
    (hH : ContDiff ℝ 1 H) (hH_per : PeriodicCoord H) :
    (∫ x, psiM s M (Φ x) * partialD H x p ∂(μCube n)) =
      -(∫ x, (psiM' s M (Φ x) * U x p) * H x ∂(μCube n)) := by
  obtain ⟨ns, _, hns⟩ := conv_exists_seq_tendsto_ae hΦ
  have hΦ_int : Integrable Φ (μCube n) := hΦ.integrable one_le_two
  let C1 : ℝ := 2 * Real.exp (s * M / 2)
  let C2 : ℝ := (s / 2) * Real.exp (s * M / 2)
  have hC1_nn : 0 ≤ C1 := by positivity
  have hC2_nn : 0 ≤ C2 := by positivity
  obtain ⟨BH, hBH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH.continuous.continuousOn
  obtain ⟨BDH, hBDH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_continuous_partialD hH p).continuousOn
  have hBH_nn : ∀ x ∈ cube n, |H x| ≤ max BH 0 := fun x hx =>
    (by simpa only [Real.norm_eq_abs] using hBH x hx : |H x| ≤ BH).trans (le_max_left _ _)
  have hBDH_nn : ∀ x ∈ cube n, |partialD H x p| ≤ max BDH 0 := fun x hx =>
    (by simpa only [Real.norm_eq_abs] using hBDH x hx : |partialD H x p| ≤ BDH).trans (le_max_left _ _)
  have h_ibp : ∀ i : ℕ,
      (∫ x, psiM s M (conv n (ns i) Φ x) * partialD H x p ∂(μCube n)) =
        -(∫ x, (psiM' s M (conv n (ns i) Φ x) * conv n (ns i) (fun z => U z p) x) * H x
          ∂(μCube n)) := fun i => by
    let φi := conv n (ns i) Φ
    have hφ_cd : ContDiff ℝ 1 φi := conv_contDiff hΦ_int
    have hφ_per : PeriodicCoord φi := conv_periodic n (ns i) Φ
    have hcomp_cd : ContDiff ℝ 1 (fun x => psiM s M (φi x)) := (psiM_contDiff s M).comp hφ_cd
    have hcomp_per : PeriodicCoord (fun x => psiM s M (φi x)) := fun x q => by
      dsimp only; rw [hφ_per x q]
    have hD_comp : ∀ x : Fin n → ℝ,
        partialD (fun y => psiM s M (φi y)) x p =
          psiM' s M (φi x) * conv n (ns i) (fun z => U z p) x := fun x => by
      have hd1 : HasDerivAt (fun a => φi (Function.update x p a)) (partialD φi x p) (x p) := by
        have h1 := (contDiff_partialD_eq hφ_cd x p).1
        rwa [← (contDiff_partialD_eq hφ_cd x p).2] at h1
      have hd2 : HasDerivAt (psiM s M) (psiM' s M (φi x)) (φi (Function.update x p (x p))) := by
        rw [Function.update_eq_self]
        exact psiM_hasDerivAt s M (φi x)
      have hderiv := (hd2.comp (x p) hd1).deriv
      dsimp only [partialD]
      rw [show (fun a => psiM s M (φi (Function.update x p a))) =
          psiM s M ∘ fun a => φi (Function.update x p a) from rfl, hderiv]
      change _ = psiM' s M (φi x) * conv n (ns i) (fun z => U z p) x
      rw [conv_weak_deriv hΦ (hU p) p (hweak p) x]
    have hibp := periodic_ibp hcomp_cd hH hcomp_per hH_per p
    simp_rw [hD_comp] at hibp
    exact hibp
  have hlhs_tend : Tendsto (fun i : ℕ => ∫ x, psiM s M (conv n (ns i) Φ x) * partialD H x p ∂(μCube n))
      atTop (𝓝 (∫ x, psiM s M (Φ x) * partialD H x p ∂(μCube n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Fin n → ℝ => C1 * max BDH 0) ?_
      (integrable_const (C1 * max BDH 0) : Integrable _ (μCube n)) ?_ ?_
    · intro i
      exact (((psiM_contDiff s M).continuous.comp (conv_continuous hΦ_int)).mul
        (contDiff_continuous_partialD hH p)).aestronglyMeasurable
    · intro i
      filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
      have hb := psiM_bounds hs M (conv n (ns i) Φ x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb.1]
      exact mul_le_mul hb.2.1 (hBDH_nn x hx) (abs_nonneg _) hC1_nn
    · filter_upwards [hns] with x hx
      exact (((psiM_contDiff s M).continuous.tendsto (Φ x)).comp hx).mul tendsto_const_nhds
  have hrhs_tend : Tendsto (fun i : ℕ =>
      ∫ x, (psiM' s M (conv n (ns i) Φ x) * conv n (ns i) (fun z => U z p) x) * H x ∂(μCube n))
      atTop (𝓝 (∫ x, (psiM' s M (Φ x) * U x p) * H x ∂(μCube n))) := by
    let T1 : ℕ → ℝ := fun i =>
      ∫ x, psiM' s M (conv n (ns i) Φ x) * (conv n (ns i) (fun z => U z p) x - U x p) * H x ∂(μCube n)
    let T2 : ℕ → ℝ := fun i =>
      ∫ x, psiM' s M (conv n (ns i) Φ x) * U x p * H x ∂(μCube n)
    have hsplit : ∀ i : ℕ,
        (∫ x, (psiM' s M (conv n (ns i) Φ x) * conv n (ns i) (fun z => U z p) x) * H x ∂(μCube n)) =
          T1 i + T2 i := fun i => by
      have hi1 : Integrable (fun x =>
          psiM' s M (conv n (ns i) Φ x) * (conv n (ns i) (fun z => U z p) x - U x p) * H x)
          (μCube n) := by
        have hdiff_mem : MemLp (fun x => conv n (ns i) (fun z => U z p) x - U x p) 2 (μCube n) :=
          (conv_memLp_two (hU p)).1.sub (hU p)
        have hm : AEStronglyMeasurable (fun x =>
            psiM' s M (conv n (ns i) Φ x) * H x) (μCube n) :=
          (((psiM'_continuous s M).comp (conv_continuous hΦ_int)).mul hH.continuous).aestronglyMeasurable
        have hbdd : Integrable (fun x => (psiM' s M (conv n (ns i) Φ x) * H x) *
            (conv n (ns i) (fun z => U z p) x - U x p)) (μCube n) := by
          refine (hdiff_mem.integrable one_le_two).bdd_mul (c := C2 * max BH 0) hm ?_
          filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
          have hb := psiM_bounds hs M (conv n (ns i) Φ x)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb.2.2.2.1]
          exact mul_le_mul hb.2.2.2.2.1 (hBH_nn x hx) (abs_nonneg _) hC2_nn
        simpa only [mul_right_comm] using hbdd
      have hi2 : Integrable (fun x => psiM' s M (conv n (ns i) Φ x) * U x p * H x) (μCube n) := by
        have hm : AEStronglyMeasurable (fun x => psiM' s M (conv n (ns i) Φ x) * H x) (μCube n) :=
          (((psiM'_continuous s M).comp (conv_continuous hΦ_int)).mul hH.continuous).aestronglyMeasurable
        have hbdd : Integrable (fun x => (psiM' s M (conv n (ns i) Φ x) * H x) * U x p) (μCube n) := by
          refine ((hU p).integrable one_le_two).bdd_mul (c := C2 * max BH 0) hm ?_
          filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
          have hb := psiM_bounds hs M (conv n (ns i) Φ x)
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hb.2.2.2.1]
          exact mul_le_mul hb.2.2.2.2.1 (hBH_nn x hx) (abs_nonneg _) hC2_nn
        simpa only [mul_right_comm] using hbdd
      dsimp only [T1, T2]
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => by ring)
    have hT1_tend : Tendsto T1 atTop (𝓝 0) := by
      have hU_tend : Tendsto (fun i : ℕ =>
          ∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n)) atTop (𝓝 0) :=
        (conv_tendsto_L2 (hU p)).comp (StrictMono.tendsto_atTop ‹StrictMono ns›)
      have hsq_tend : Tendsto (fun i : ℕ =>
          C2 * max BH 0 * Real.sqrt (∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n)))
          atTop (𝓝 0) := by
        have h1 := (Real.continuous_sqrt.tendsto 0).comp hU_tend
        simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using tendsto_const_nhds.mul h1
      have hbd_T1 : ∀ i : ℕ, |T1 i| ≤
          C2 * max BH 0 * Real.sqrt (∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n)) :=
        fun i => by
        dsimp only [T1]
        have hdiff_mem : MemLp (fun x => conv n (ns i) (fun z => U z p) x - U x p) 2 (μCube n) :=
          (conv_memLp_two (hU p)).1.sub (hU p)
        have hdiff_int := hdiff_mem.integrable one_le_two
        have h_abs : |∫ x, psiM' s M (conv n (ns i) Φ x) *
            (conv n (ns i) (fun z => U z p) x - U x p) * H x ∂(μCube n)| ≤
            ∫ x, (C2 * max BH 0) * |conv n (ns i) (fun z => U z p) x - U x p| ∂(μCube n) := by
          have hint_maj : Integrable (fun x => (C2 * max BH 0) *
              |conv n (ns i) (fun z => U z p) x - U x p|) (μCube n) :=
            hdiff_int.abs.const_mul (C2 * max BH 0)
          have hae : ∀ᵐ x ∂(μCube n),
              ‖psiM' s M (conv n (ns i) Φ x) *
                (conv n (ns i) (fun z => U z p) x - U x p) * H x‖ ≤
              (C2 * max BH 0) * |conv n (ns i) (fun z => U z p) x - U x p| := by
            filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
            have hb := psiM_bounds hs M (conv n (ns i) Φ x)
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb.2.2.2.1]
            have h1 := mul_le_mul hb.2.2.2.2.1 (hBH_nn x hx) (abs_nonneg _) hC2_nn
            calc psiM' s M (conv n (ns i) Φ x) * |conv n (ns i) (fun z => U z p) x - U x p| * |H x|
                = (psiM' s M (conv n (ns i) Φ x) * |H x|) *
                    |conv n (ns i) (fun z => U z p) x - U x p| := by ring
              _ ≤ (C2 * max BH 0) * |conv n (ns i) (fun z => U z p) x - U x p| :=
                  mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le hint_maj hae
        have hcs2 := cauchy_schwarz_sq (ν := μCube n)
          (memLp_cube_of_continuousOn 2 (continuous_const (y := (1 : ℝ))).continuousOn) hdiff_mem.abs
        have hone_sq : ∫ _ : Fin n → ℝ, (1 : ℝ) ^ 2 ∂(μCube n) = 1 := by simp [probReal_univ]
        have habs_sq : ∫ x, |conv n (ns i) (fun z => U z p) x - U x p| ^ 2 ∂(μCube n) =
            ∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n) :=
          integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
        have hlin_sq : (∫ x, |conv n (ns i) (fun z => U z p) x - U x p| ∂(μCube n)) ^ 2 ≤
            ∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n) := by
          simpa only [hone_sq, one_mul, habs_sq, Pi.abs_apply] using hcs2
        have hlin_le : ∫ x, |conv n (ns i) (fun z => U z p) x - U x p| ∂(μCube n) ≤
            Real.sqrt (∫ x, (conv n (ns i) (fun z => U z p) x - U x p) ^ 2 ∂(μCube n)) := by
          have h1 := Real.sqrt_le_sqrt hlin_sq
          rwa [Real.sqrt_sq (integral_nonneg fun x => abs_nonneg _)] at h1
        rw [integral_const_mul] at h_abs
        exact h_abs.trans (mul_le_mul_of_nonneg_left hlin_le (by positivity))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hsq_tend.neg) hsq_tend
        (fun i => neg_le_of_abs_le (hbd_T1 i)) (fun i => le_abs_self _ |>.trans (hbd_T1 i))
    have hT2_tend : Tendsto T2 atTop (𝓝 (∫ x, (psiM' s M (Φ x) * U x p) * H x ∂(μCube n))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => C2 * max BH 0 * |U x p|) ?_
        (((hU p).integrable one_le_two).abs.const_mul (C2 * max BH 0)) ?_ ?_
      · intro i
        have hm1 : AEStronglyMeasurable (fun x => psiM' s M (conv n (ns i) Φ x) * H x) (μCube n) :=
          (((psiM'_continuous s M).comp (conv_continuous hΦ_int)).mul hH.continuous).aestronglyMeasurable
        exact (hm1.mul (hU p).aestronglyMeasurable).congr (Eventually.of_forall fun x => by
          dsimp only [Pi.mul_apply]; ring)
      · intro i
        filter_upwards [ae_restrict_mem (isClosed_Icc : IsClosed (cube n)).measurableSet] with x hx
        have hb := psiM_bounds hs M (conv n (ns i) Φ x)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb.2.2.2.1]
        have h1 := mul_le_mul hb.2.2.2.2.1 (hBH_nn x hx) (abs_nonneg _) hC2_nn
        calc psiM' s M (conv n (ns i) Φ x) * |U x p| * |H x|
            = (psiM' s M (conv n (ns i) Φ x) * |H x|) * |U x p| := by ring
          _ ≤ (C2 * max BH 0) * |U x p| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      · filter_upwards [hns] with x hx
        have hlim := ((psiM'_continuous s M).tendsto (Φ x)).comp hx
        exact (hlim.mul tendsto_const_nhds).mul tendsto_const_nhds
    simp_rw [hsplit]
    simpa only [zero_add] using hT1_tend.add hT2_tend
  have hneg := hrhs_tend.neg
  have hconv_eq : (fun i : ℕ => ∫ x, psiM s M (conv n (ns i) Φ x) * partialD H x p ∂(μCube n)) =
      fun i => -(∫ x, (psiM' s M (conv n (ns i) Φ x) * conv n (ns i) (fun z => U z p) x) * H x
        ∂(μCube n)) := funext h_ibp
  rw [hconv_eq] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hneg

private lemma lsi_for_psiM {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {U : (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : MemLp Φ 2 (μCube n)) (hU : ∀ p, MemLp (fun x => U x p) 2 (μCube n))
    (hweak : ∀ p (H : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 H → PeriodicCoord H →
      (∫ x, Φ x * partialD H x p ∂(μCube n)) = -(∫ x, U x p * H x ∂(μCube n)))
    {s : ℝ} (hs : 0 < s) (hGW : Integrable (fun x => (∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x)) (μCube n))
    (M : ℝ) :
    let fM := fun x => psiM s M (Φ x)
    (∫ x, (fM x) ^ 2 * Real.log ((fM x) ^ 2) ∂(μCube n)) -
        (∫ x, (fM x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM x) ^ 2 ∂(μCube n)) ≤
      (121 / 4) * s ^ 2 * ∫ x, (∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x) ∂(μCube n) := by
  intro fM
  have hfM_mem := psiM_memLp hΦ hs M
  have hfM_int := hfM_mem.integrable one_le_two
  obtain ⟨ns, _, hns⟩ := conv_exists_seq_tendsto_ae hfM_mem
  let B : ℝ := 2 * Real.exp (s * M / 2)
  have hB_nn : 0 ≤ B := by positivity
  let f : ℕ → (Fin n → ℝ) → ℝ := fun i => conv n (ns i) fM
  have hf_pos : ∀ i x, 0 < f i x := fun i x =>
    conv_pos hfM_int (fun z _ => (psiM_bounds hs M (Φ z)).1) x
  have hf_leB : ∀ i x, f i x ≤ B := fun i x =>
    conv_le_const hfM_int (fun z _ => (psiM_bounds hs M (Φ z)).2.1) x
  have hlsi_seq : ∀ i : ℕ,
      (∫ x, (f i x) ^ 2 * Real.log ((f i x) ^ 2) ∂(μCube n)) -
          (∫ x, (f i x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (f i x) ^ 2 ∂(μCube n)) ≤
        121 * ∑ p : Fin n, ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) := fun i => by
    have hi_lsi := lsi_cube n (f i) (conv_contDiff (m := ns i) hfM_int) (fun x _ => hf_pos i x)
    have hgrad : ∀ p : Fin n,
        ∫ x, (deriv (fun a => f i (Function.update x p a)) (x p)) ^ 2 ∂(μCube n) ≤
          ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) := fun p => by
      have hV_mem := psiM'_mul_memLp hΦ (hU p) hs M
      have hw : ∀ x : Fin n → ℝ,
          deriv (fun a => f i (Function.update x p a)) (x p) =
            conv n (ns i) (fun z => psiM' s M (Φ z) * U z p) x := fun x =>
        conv_weak_deriv hfM_mem hV_mem p (psiM_weak_deriv hΦ hU hweak hs M p) x
      simp_rw [hw]
      exact (conv_memLp_two (m := ns i) hV_mem).2
    have hsum_le : ∑ p : Fin n, ∫ x, (deriv (fun a => f i (Function.update x p a)) (x p)) ^ 2 ∂(μCube n) ≤
        ∑ p : Fin n, ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) :=
      Finset.sum_le_sum fun p _ => hgrad p
    exact hi_lsi.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num))
  have hZ_tend : Tendsto (fun i : ℕ => ∫ x, (f i x) ^ 2 ∂(μCube n)) atTop
      (𝓝 (∫ x, (fM x) ^ 2 ∂(μCube n))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : Fin n → ℝ => B ^ 2) ?_
      (integrable_const (B ^ 2) : Integrable _ (μCube n)) ?_ ?_
    · intro i
      exact ((conv_continuous hfM_int).pow 2).aestronglyMeasurable
    · intro i
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hf_pos i x).le (hf_leB i x) 2
    · filter_upwards [hns] with x hx
      exact hx.pow 2
  have hEnt_tend : Tendsto (fun i : ℕ => ∫ x, (f i x) ^ 2 * Real.log ((f i x) ^ 2) ∂(μCube n))
      atTop (𝓝 (∫ x, (fM x) ^ 2 * Real.log ((fM x) ^ 2) ∂(μCube n))) := by
    let Cent : ℝ := Real.exp (-1) + B ^ 2 * |Real.log (B ^ 2)|
    refine tendsto_integral_of_dominated_convergence (fun _ : Fin n → ℝ => Cent) ?_
      (integrable_const Cent : Integrable _ (μCube n)) ?_ ?_
    · intro i
      exact (Real.continuous_mul_log.comp ((conv_continuous hfM_int).pow 2)).aestronglyMeasurable
    · intro i
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact abs_sq_mul_log_sq_le B hB_nn (hf_pos i x).le (hf_leB i x)
    · filter_upwards [hns] with x hx
      exact (Real.continuous_mul_log.tendsto ((fM x) ^ 2)).comp (hx.pow 2)
  have hlim_lhs : Tendsto (fun i : ℕ =>
      (∫ x, (f i x) ^ 2 * Real.log ((f i x) ^ 2) ∂(μCube n)) -
        (∫ x, (f i x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (f i x) ^ 2 ∂(μCube n)))
      atTop (𝓝 ((∫ x, (fM x) ^ 2 * Real.log ((fM x) ^ 2) ∂(μCube n)) -
        (∫ x, (fM x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM x) ^ 2 ∂(μCube n)))) :=
    hEnt_tend.sub ((Real.continuous_mul_log.tendsto _).comp hZ_tend)
  have hlsi_M : (∫ x, (fM x) ^ 2 * Real.log ((fM x) ^ 2) ∂(μCube n)) -
      (∫ x, (fM x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM x) ^ 2 ∂(μCube n)) ≤
      121 * ∑ p : Fin n, ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) :=
    le_of_tendsto hlim_lhs (Eventually.of_forall hlsi_seq)
  have hrhs_bound : ∑ p : Fin n, ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) ≤
      (s ^ 2 / 4) * ∫ x, (∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x) ∂(μCube n) := by
    have hint_p : ∀ p : Fin n, Integrable (fun x => (psiM' s M (Φ x) * U x p) ^ 2) (μCube n) := fun p =>
      (memLp_two_iff_integrable_sq (psiM'_mul_memLp hΦ (hU p) hs M).aestronglyMeasurable).mp
        (psiM'_mul_memLp hΦ (hU p) hs M)
    rw [← integral_finsetSum Finset.univ fun p _ => hint_p p]
    have hpt : ∀ x : Fin n → ℝ,
        (∑ p : Fin n, (psiM' s M (Φ x) * U x p) ^ 2) ≤
          (s ^ 2 / 4) * ((∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x)) := fun x => by
      have hb := (psiM_bounds hs M (Φ x)).2.2.2.2.2
      have hsum_eq : (∑ p : Fin n, (psiM' s M (Φ x) * U x p) ^ 2) =
          (psiM' s M (Φ x)) ^ 2 * ∑ p : Fin n, (U x p) ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
      rw [hsum_eq]
      calc (psiM' s M (Φ x)) ^ 2 * ∑ p : Fin n, (U x p) ^ 2
          ≤ ((s ^ 2 / 4) * Real.exp (s * Φ x)) * ∑ p : Fin n, (U x p) ^ 2 :=
            mul_le_mul_of_nonneg_right hb (Finset.sum_nonneg fun p _ => sq_nonneg _)
        _ = (s ^ 2 / 4) * ((∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x)) := by ring
    have hmono := integral_mono (integrable_finsetSum Finset.univ fun p _ => hint_p p)
      (hGW.const_mul (s ^ 2 / 4)) hpt
    rwa [integral_const_mul] at hmono
  calc (∫ x, (fM x) ^ 2 * Real.log ((fM x) ^ 2) ∂(μCube n)) -
        (∫ x, (fM x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM x) ^ 2 ∂(μCube n))
      ≤ 121 * ∑ p : Fin n, ∫ x, (psiM' s M (Φ x) * U x p) ^ 2 ∂(μCube n) := hlsi_M
    _ ≤ 121 * ((s ^ 2 / 4) * ∫ x, (∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x) ∂(μCube n)) :=
        mul_le_mul_of_nonneg_left hrhs_bound (by norm_num)
    _ = (121 / 4) * s ^ 2 * ∫ x, (∑ p : Fin n, (U x p) ^ 2) * Real.exp (s * Φ x) ∂(μCube n) := by ring

end

end TriangleLogSavingQ13

open TriangleLogSavingQ13 MeasureTheory Filter
open scoped Topology

theorem Conjectures.TriangleLogSaving.Q13 : (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (Φ : (Fin n → ℝ) → ℝ)
 (U : (Fin n → ℝ) → Fin n → ℝ) (s : ℝ), 0 < s →
 let B := Set.Icc (0 : Fin n → ℝ) 1
 let μ := MeasureTheory.volume.restrict B
 let D := fun (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (p : Fin n) =>
   deriv (fun a : ℝ => H (Function.update x p a)) (x p)
 MeasureTheory.MemLp Φ 2 μ →
 (∀ p, MeasureTheory.MemLp (fun x => U x p) 2 μ ∧
  ∀ H : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 H →
   (∀ x : (Fin n → ℝ), ∀ q : Fin n, H (Function.update x q (x q+1)) = H x) →
   (∫ x in B, Φ x * D H x p) = -(∫ x in B, U x p * H x)) →
 let W := fun x => Real.exp (s * Φ x)
 let G := fun x => ∑ p : Fin n, (U x p)^2
 MeasureTheory.Integrable W μ → MeasureTheory.Integrable (fun x => Φ x * W x) μ →
 MeasureTheory.Integrable (fun x => G x * W x) μ →
 let Z := ∫ x in B, W x
 s*(∫ x in B, Φ x * W x) - Z * Real.log Z ≤ C*s^2*(∫ x in B, G x * W x)) := by
  refine ⟨121 / 4, by norm_num, ?_⟩
  intro n Φ U s hs B μ D hΦ hU W G hW hΦW hGW Z
  change MemLp Φ 2 (μCube n) at hΦ
  have hU_mem : ∀ p, MemLp (fun x => U x p) 2 (μCube n) := fun p => (hU p).1
  have hweak : ∀ p (H : (Fin n → ℝ) → ℝ), ContDiff ℝ 1 H → PeriodicCoord H →
      (∫ x, Φ x * partialD H x p ∂(μCube n)) = -(∫ x, U x p * H x ∂(μCube n)) :=
    fun p H hH hH_per => (hU p).2 H hH hH_per
  change Integrable W (μCube n) at hW
  change Integrable (fun x => Φ x * W x) (μCube n) at hΦW
  change Integrable (fun x => G x * W x) (μCube n) at hGW
  let fM : ℕ → (Fin n → ℝ) → ℝ := fun M x => psiM s (M : ℝ) (Φ x)
  have hZM_tend : Tendsto (fun M : ℕ => ∫ x, (fM M x) ^ 2 ∂(μCube n)) atTop (𝓝 Z) := by
    refine tendsto_integral_of_dominated_convergence (fun x => 4 * W x) ?_ (hW.const_mul 4) ?_ ?_
    · intro M
      have hm := psiM_memLp hΦ hs (M : ℝ)
      exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm).aestronglyMeasurable
    · intro M
      filter_upwards with x
      have hb := psiM_bounds hs (M : ℝ) (Φ x)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : (fM M x) ^ 2 ≤ (2 * Real.exp (s * Φ x / 2)) ^ 2 :=
        pow_le_pow_left₀ hb.1.le hb.2.2.1 2
      have h2 : (2 * Real.exp (s * Φ x / 2)) ^ 2 = 4 * W x := by
        dsimp only [W]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      exact h1.trans h2.le
    · filter_upwards with x
      obtain ⟨N, hN⟩ := exists_nat_ge (Φ x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
      have hle : Φ x ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
      have hpsi : fM M x = Real.exp (s * Φ x / 2) := by simp [fM, psiM, hle]
      dsimp only [W]
      rw [hpsi, ← Real.exp_nat_mul]
      ring_nf
  have hEntM_tend : Tendsto (fun M : ℕ => ∫ x, (fM M x) ^ 2 * Real.log ((fM M x) ^ 2) ∂(μCube n))
      atTop (𝓝 (s * ∫ x, Φ x * W x ∂(μCube n))) := by
    have hrhs_eq : s * ∫ x, Φ x * W x ∂(μCube n) = ∫ x, s * Φ x * W x ∂(μCube n) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    rw [hrhs_eq]
    have hdom_int : Integrable (fun x => (4 * Real.log 4) * W x + (4 * s) * |Φ x * W x|) (μCube n) :=
      (hW.const_mul (4 * Real.log 4)).add (hΦW.abs.const_mul (4 * s))
    refine tendsto_integral_of_dominated_convergence
      (fun x => (4 * Real.log 4) * W x + (4 * s) * |Φ x * W x|) ?_ hdom_int ?_ ?_
    · intro M
      have hm := psiM_memLp hΦ hs (M : ℝ)
      exact Real.continuous_mul_log.comp_aestronglyMeasurable
        ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm).aestronglyMeasurable
    · intro M
      filter_upwards with x
      have hb := psiM_sq_log_bound hs (Nat.cast_nonneg M) (Φ x)
      rw [Real.norm_eq_abs]
      have heq : (4 * Real.log 4 + 4 * s * |Φ x|) * W x =
          (4 * Real.log 4) * W x + (4 * s) * |Φ x * W x| := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        ring
      simpa only [fM, W, heq] using hb
    · filter_upwards with x
      obtain ⟨N, hN⟩ := exists_nat_ge (Φ x)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun M hM => ?_⟩)
      have hle : Φ x ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
      have hpsi : fM M x = Real.exp (s * Φ x / 2) := by simp [fM, psiM, hle]
      have hsq : (fM M x) ^ 2 = W x := by dsimp only [W]; rw [hpsi, ← Real.exp_nat_mul]; ring_nf
      dsimp only
      rw [hsq, show W x = Real.exp (s * Φ x) from rfl, Real.log_exp]
      ring
  have hlsi_M : ∀ M : ℕ,
      (∫ x, (fM M x) ^ 2 * Real.log ((fM M x) ^ 2) ∂(μCube n)) -
          (∫ x, (fM M x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM M x) ^ 2 ∂(μCube n)) ≤
        (121 / 4) * s ^ 2 * ∫ x, G x * W x ∂(μCube n) := fun M =>
    lsi_for_psiM hΦ hU_mem hweak hs hGW (M : ℝ)
  have hlim_sub : Tendsto (fun M : ℕ =>
      (∫ x, (fM M x) ^ 2 * Real.log ((fM M x) ^ 2) ∂(μCube n)) -
        (∫ x, (fM M x) ^ 2 ∂(μCube n)) * Real.log (∫ x, (fM M x) ^ 2 ∂(μCube n)))
      atTop (𝓝 (s * (∫ x, Φ x * W x ∂(μCube n)) - Z * Real.log Z)) :=
    hEntM_tend.sub ((Real.continuous_mul_log.tendsto Z).comp hZM_tend)
  exact le_of_tendsto hlim_sub (Eventually.of_forall hlsi_M)