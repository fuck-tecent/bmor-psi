import Conjectures.Goldbach.GmSmoothedExplicitFormula

/- From KcDeviationWindowPowerManyPairs.SelbergCore by caciniep, revision 9b400f1bb. -/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators

noncomputable section

namespace SingleN2sSelberg

abbrev GRHProp : Prop :=
  ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def zetaLowZeroFinset : Finset ℂ :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose

lemma mem_zetaLowZeroFinset {s : ℂ} :
    s ∈ zetaLowZeroFinset ↔
      0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ 3 ∧
        (1 : DirichletCharacter ℂ 1).LFunction s = 0 :=
  (exists_nontrivial_character_zero_finset (1 : DirichletCharacter ℂ 1) 3).choose_spec s

def zetaLowZeroConst : ℝ :=
  ((∑ ρ ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction ρ : ℕ) : ℝ)

lemma zetaLowZeroConst_nonneg : 0 ≤ zetaLowZeroConst := Nat.cast_nonneg _

lemma primitive_unit_zero_count_all {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (t : ℝ) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z.re = 1 / 2 ∧ |z.im - t| ≤ 1 / 2 ∧ χ.LFunction z = 0) :
    ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) ≤
      zetaLowZeroConst + 5 * Real.log (96 * (q : ℝ) * (|t| + 3)) := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlog_nn : 0 ≤ Real.log (96 * (q : ℝ) * (|t| + 3)) := by
    apply Real.log_nonneg
    nlinarith [abs_nonneg t]
  by_cases ht : (5 / 2 : ℝ) ≤ |t|
  · have h1 := primitive_window_order_le χ hχ t ht Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
    have hz0 := zetaLowZeroConst_nonneg
    have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
        ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
    rw [hnat]
    linarith
  · push_neg at ht
    by_cases h1 : χ = 1
    · subst h1
      have hqeq : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hχ.symm
      subst hqeq
      have hsub : Z ⊆ zetaLowZeroFinset := by
        intro z hz
        obtain ⟨hre, him, hzero⟩ := hZ z hz
        rw [mem_zetaLowZeroFinset]
        refine ⟨by linarith, by linarith, ?_, hzero⟩
        have htri : |z.im| ≤ |z.im - t| + |t| := by
          have := abs_add_le (z.im - t) t
          simpa [sub_add_cancel] using this
        linarith
      have hle : (∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z) ≤
          ∑ z ∈ zetaLowZeroFinset, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z :=
        Finset.sum_le_sum_of_subset hsub
      have hleR : ((∑ z ∈ Z, analyticOrderNatAt (1 : DirichletCharacter ℂ 1).LFunction z : ℕ) : ℝ) ≤
          zetaLowZeroConst := by dsimp [zetaLowZeroConst]; exact_mod_cast hle
      linarith
    · have h2 := nonprincipal_window_order_le χ h1 t Z (fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.1⟩)
      have hz0 := zetaLowZeroConst_nonneg
      have hnat : ((∑ z ∈ Z, analyticOrderNatAt χ.LFunction z : ℕ) : ℝ) =
          ∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) := by push_cast; rfl
      rw [hnat]
      linarith

lemma norm_mellin_le_exp {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s ≠ 0) :
    ‖mellin δ s‖ ≤ Real.exp (δ * |s.re|) := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ s hδ hs]
  exact Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_int δ s hδ

lemma norm_mellin_one_sub_one_le {δ : ℝ} (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    ‖mellin δ 1 - 1‖ ≤ 2 * δ := by
  unfold Triangular.mellin
  rw [← Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ 1 hδ one_ne_zero]
  have h1 : (1 : ℂ) = ∫ v in (-δ)..δ, (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1 := by
    simp only [mul_one, intervalIntegral.integral_ofReal]
    rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ]
    simp
  have hf : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ))) := by
    fun_prop
  have hg : Continuous (fun v : ℝ => (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1) := by
    fun_prop
  have hsub := (intervalIntegral.integral_sub (μ := volume)
    (hf.intervalIntegrable (-δ) δ) (hg.intervalIntegrable (-δ) δ)).symm
  rw [← h1] at hsub
  rw [hsub]
  calc
    ‖∫ v in (-δ)..δ,
        ((((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
         (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1)‖
      ≤ ∫ v in (-δ)..δ,
          ‖(((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * Complex.exp (1 * (v : ℂ)) -
           (((1 / δ) * (1 - |v| / δ) : ℝ) : ℂ) * 1‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ ≤ ∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ) * (2 * δ) := by
        refine intervalIntegral.integral_mono_on (by linarith)
          ((continuous_norm.comp (hf.sub hg)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun v : ℝ => (1 / δ) * (1 - |v| / δ) * (2 * δ)).intervalIntegrable _ _) ?_
        intro v hv
        have habs : |v| ≤ δ := abs_le.mpr ⟨hv.1, hv.2⟩
        have hker : 0 ≤ (1 / δ) * (1 - |v| / δ) :=
          Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδ habs
        rw [← mul_sub, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker]
        apply mul_le_mul_of_nonneg_left _ hker
        rw [show Complex.exp (v : ℂ) - 1 = ((Real.exp v - 1 : ℝ) : ℂ) by
          rw [Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_one]]
        rw [Complex.norm_real, Real.norm_eq_abs]
        have hup : Real.exp v - 1 ≤ 2 * δ := by
          have h1e := Real.exp_bound (x := v) (n := 1) (by linarith : |v| ≤ 1) (by omega)
          simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
            pow_one, Nat.factorial_one, mul_one] at h1e
          have h2 : |Real.exp v - 1| ≤ 2 * |v| := by
            have h3 : (2 : ℝ) * |v| = |v| * ((1 + 1) / (1 * 1)) := by ring
            have h4 : |Real.exp v - 1| ≤ |v| * ((1 + 1 : ℕ) / ((1 : ℕ).factorial * (1 : ℕ))) := by
              simpa [sub_eq_add_neg] using h1e
            norm_num at h4
            linarith
          have := le_abs_self (Real.exp v - 1)
          linarith
        have hlo : -(2 * δ) ≤ Real.exp v - 1 := by
          have := Real.add_one_le_exp v
          have := neg_le_of_abs_le habs
          linarith
        exact abs_le.mpr ⟨hlo, hup⟩
    _ = (∫ v in (-δ)..δ, (1 / δ) * (1 - |v| / δ)) * (2 * δ) :=
        intervalIntegral.integral_mul_const _ _
    _ = 2 * δ := by
        rw [Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδ, one_mul]

lemma smoothed_diff_explicit_formula (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {x h δ T : ℝ} (hx : 4 ≤ x) (hh : 0 < h) (hhx : h ≤ x)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ T ∧ χ.LFunction s = 0) ∧
      ‖mangoldtSum χ H -
        ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
          ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ))‖ ≤
        5 * (Real.log (x + h) + δ - 1 / 8) +
        (8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2) *
          (8 * (Real.log ((q : ℝ) * T) + 6) / T ^ 2) := by
  intro H
  classical
  obtain ⟨Z, hZ⟩ := exists_nontrivial_character_zero_finset χ T
  refine ⟨Z, hZ, ?_⟩
  have hlogx : (1 : ℝ) ≤ Real.log x := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx
    have h4 : (4 : ℝ) = 2 * 2 := by norm_num
    rw [h4, Real.log_mul (by norm_num) (by norm_num)] at h1
    linarith [Real.log_two_gt_d9]
  have hlogxh : Real.log x ≤ Real.log (x + h) :=
    Real.log_le_log (by linarith) (by linarith)
  have ha_le : (1 / 8 : ℝ) ≤ min (Real.log (x + h) - δ) (Real.log x - δ) :=
    le_min (by linarith) (by linarith)
  have hb_le : max (Real.log (x + h) + δ) (Real.log x + δ) ≤ Real.log (x + h) + δ :=
    max_le le_rfl (by linarith)
  have hab : (1 / 8 : ℝ) ≤ Real.log (x + h) + δ := by linarith
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun t =>
    (difference_hasDerivAt (c := Real.log (x + h)) (c₀ := Real.log x) hδ hδ t).continuousAt
  have hsupp : tsupport H ⊆ Icc (1 / 8 : ℝ) (Real.log (x + h) + δ) :=
    difference_tsupport hδ hδ ha_le hb_le
  have hDecay : HasLaplaceCubicDecay H (1 / 8) (Real.log (x + h) + δ) :=
    laplace_difference_cubic_decay hδ hδ ha_le hb_le
  have hmain := mangoldtSum_eq_full_zero_sums_of_cubic hχ hcont hsupp hab hDecay (by norm_num)
  
  have hlap : ∀ {z : ℂ}, z ≠ 0 →
      laplaceTransform H z = ((((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z) * mellin δ z) / z := by
    intro z hz
    change laplace (difference (Real.log (x + h)) δ (Real.log x) δ) z = _
    rw [laplace_difference hδ hδ hz]
    have hex1 : Complex.exp ((Real.log (x + h) : ℂ) * z) = ((x + h : ℝ) : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    have hex2 : Complex.exp ((Real.log x : ℂ) * z) = (x : ℂ) ^ z := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith)),
        ← Complex.ofReal_log (by linarith)]
    rw [hex1, hex2]; ring
  have hlap1 : laplaceTransform H 1 = (h : ℂ) * mellin δ 1 := by
    rw [hlap one_ne_zero, Complex.cpow_one, Complex.cpow_one, div_one]
    push_cast; ring
  
  have hdirOrder : ∀ {z : ℂ}, z.re < 1 →
      dirichletOrder χ z = (analyticOrderNatAt χ.LFunction z : ℤ) := by
    intro z hz
    have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
      intro he; norm_num [he] at hz))
    have hm := meromorphicOrderAt_dirichletL_ne_top χ z
    rw [ha.meromorphicOrderAt_eq] at hm
    have hn : analyticOrderAt χ.LFunction z ≠ ⊤ := fun ht => by simp [ht] at hm
    apply WithTop.coe_injective
    rw [dirichletOrder_spec, ha.meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt hn]
    simp
  have hcrit_eq : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z =
      criticalWeighted χ (laplaceTransform H) z := by
    intro z
    by_cases hz : z.re ∈ Ioo (0 : ℝ) 1
    · rcases eq_or_ne (χ.LFunction z) 0 with hzero | hzero
      · simp only [criticalWeighted, hz.1, hz.2, hzero, and_self, ↓reduceIte, dirichletCriticalZeroTerm, hz]
        rw [
          hdirOrder hz.2, Int.cast_natCast]
      · have ha : AnalyticAt ℂ χ.LFunction z := analyticAt_dirichletL_of_regular_parameter (.inl (by
          intro he; have := hz.2; norm_num [he] at this))
        have horder := (ha.analyticOrderAt_eq_zero).2 hzero
        simp [criticalWeighted, hzero, dirichletCriticalZeroTerm, hz, hdirOrder hz.2,
          analyticOrderNatAt, horder]
    · rw [criticalWeighted, if_neg (fun h' => hz ⟨h'.1, h'.2.1⟩), dirichletCriticalZeroTerm, if_neg hz]
  
  let V (z : ℂ) : ℂ := if z ∈ Z then ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z else 0
  let U (z : ℂ) : ℂ := if T < |z.im| then criticalWeighted χ (laplaceTransform H) z else 0
  let A : ℝ := 8 * Real.sqrt (x + h) * Real.exp (δ / 2) / δ ^ 2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hU_spec : ∀ z : ℂ, ‖U z‖ ≠ 0 → z.re = 1 / 2 ∧ T ≤ |z.im| ∧
      ‖U z‖ ≤ A * ((analyticOrderNatAt χ.LFunction z : ℝ) / |z.im| ^ 3) := by
    intro z hz
    have hTz : T < |z.im| := by by_contra h'; exact hz (by simp [U, h'])
    have hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0 := by
      by_contra h'; exact hz (by simp [U, hTz, criticalWeighted, h'])
    have hRe : z.re = 1 / 2 := hGRH q χ z hRoot.1 hRoot.2.1 hRoot.2.2
    refine ⟨hRe, hTz.le, ?_⟩
    have hi : 0 < |z.im| := by linarith
    have hzne : z ≠ 0 := fun h' => by simp [h'] at hRoot
    have hnorm_z : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    have hM : ‖mellin δ z‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2) := by
      have h1 := Conjectures.Goldbach.GmSmoothingKernelMellin_aux.bound_closed δ z hδ hzne
      rw [hRe, show |((1 / 2 : ℝ))| = 1 / 2 by norm_num, mul_one_div] at h1
      exact h1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.le hnorm_z 2) (by positivity)))
    have hcp1 : ‖((x + h : ℝ) : ℂ) ^ z‖ = Real.sqrt (x + h) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hcp2 : ‖(x : ℂ) ^ z‖ = Real.sqrt x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), hRe, Real.sqrt_eq_rpow]
    have hdiff_cp : ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ ≤ 2 * Real.sqrt (x + h) := by
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖
          ≤ ‖((x + h : ℝ) : ℂ) ^ z‖ + ‖(x : ℂ) ^ z‖ := norm_sub_le _ _
        _ = Real.sqrt (x + h) + Real.sqrt x := by rw [hcp1, hcp2]
        _ ≤ Real.sqrt (x + h) + Real.sqrt (x + h) :=
            by linarith [Real.sqrt_le_sqrt (show x ≤ x + h by linarith)]
        _ = 2 * Real.sqrt (x + h) := by ring
    have hlap_bd : ‖laplaceTransform H z‖ ≤ A / |z.im| ^ 3 := by
      rw [hlap hzne, norm_div, norm_mul]
      calc ‖((x + h : ℝ) : ℂ) ^ z - (x : ℂ) ^ z‖ * ‖mellin δ z‖ / ‖z‖
          ≤ (2 * Real.sqrt (x + h)) * (4 * Real.exp (δ / 2) / (δ ^ 2 * |z.im| ^ 2)) / |z.im| := by
            refine div_le_div₀ (by positivity) (mul_le_mul hdiff_cp hM (norm_nonneg _) (by positivity)) hi hnorm_z
        _ = A / |z.im| ^ 3 := by dsimp [A]; field_simp [hδ.ne', hi.ne']; ring
    dsimp only [U]
    rw [if_pos hTz, criticalWeighted, if_pos hRoot, norm_mul, Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left hlap_bd (Nat.cast_nonneg _)).trans_eq (by ring)
  obtain ⟨hUsum, hUbd⟩ := primitive_tsum_tail_norm_bound χ hχ hT hA (fun z => ‖U z‖) (fun _ => norm_nonneg _) hU_spec
  have hVsum : Summable V := summable_of_ne_finset_zero (s := Z) (fun z hz => if_neg hz)
  have hVeq : (∑' z, V z) = ∑ z ∈ Z, ((analyticOrderNatAt χ.LFunction z : ℕ) : ℂ) * laplaceTransform H z := by
    rw [tsum_eq_sum (s := Z) (fun z hz => if_neg hz)]
    exact Finset.sum_congr rfl fun z hz => if_pos hz
  have hsplit : ∀ z : ℂ, dirichletCriticalZeroTerm χ (laplaceTransform H) z = V z + U z := by
    intro z
    rw [hcrit_eq z]
    by_cases hRoot : 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0
    · have hZz : z ∈ Z ↔ |z.im| ≤ T := by simp [hZ, hRoot.1, hRoot.2.1, hRoot.2.2]
      dsimp only [U, V]
      rcases le_or_gt |z.im| T with ht | ht
      · rw [if_pos (hZz.mpr ht), if_neg (not_lt.mpr ht), criticalWeighted, if_pos hRoot, add_zero]
      · rw [if_neg (fun h' => (not_le.mpr ht) (hZz.mp h')), if_pos ht, criticalWeighted, if_pos hRoot, zero_add]
    · have hZz : z ∉ Z := fun hm => by
        have h' := (hZ z).mp hm; exact hRoot ⟨h'.1, h'.2.1, h'.2.2.2⟩
      simp [criticalWeighted, hRoot, U, V, hZz]
  have hcrit : (∑' z, dirichletCriticalZeroTerm χ (laplaceTransform H) z) = (∑' z, V z) + (∑' z, U z) := by
    simp_rw [hsplit]
    exact hVsum.tsum_add hUsum.of_norm
  have hV_final : (∑' z, V z) =
      ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
        ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ) := by
    rw [hVeq]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hρne : ρ ≠ 0 := fun h' => by have := ((hZ ρ).mp hρ).1; simp [h'] at this
    rw [hlap hρne]
  
  have htriv : ‖∑' n, laplaceTransform H (dirichletTrivialZero χ n)‖ ≤
      5 * (Real.log (x + h) + δ - 1 / 8) := by
    change ‖∑' n, laplace H (dirichletTrivialZero χ n)‖ ≤ _
    refine norm_laplace_tsum_of_negative_real_parts hab hcont hsupp (norm_difference_le_one hδ hδ)
      (dirichletTrivialZero χ) ?_
    intro n
    rw [dirichletTrivialZero]
    split_ifs <;> simp [Complex.mul_re] <;> linarith
  have hif1 : (if q = 1 then laplaceTransform H 1 else 0) = if q = 1 then (h : ℂ) * mellin δ 1 else 0 := by
    split_ifs <;> simp [hlap1]
  rw [hmain, hcrit, hV_final, hif1]
  have halg :
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑' n, laplaceTransform H (dirichletTrivialZero χ n) -
        ((∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
            ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) + ∑' z, U z)) -
      ((if q = 1 then (h : ℂ) * mellin δ 1 else 0) -
        ∑ ρ ∈ Z, ((analyticOrderNatAt χ.LFunction ρ : ℕ) : ℂ) *
          ((((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) * mellin δ ρ / ρ)) =
      -(∑' n, laplaceTransform H (dirichletTrivialZero χ n)) + -(∑' z, U z) := by ring
  rw [halg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_neg]
  exact add_le_add htriv ((norm_tsum_le_tsum_norm hUsum).trans hUbd)

lemma norm_mangoldtSum_diff_sub_sharp_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {X x h δ : ℝ} (hX : 10 ≤ X) (hx : 4 ≤ x) (hh : 0 < h) (hxh : x + h ≤ 3 * X)
    (hδ : δ = 1 / (100 * X)) :
    let H := difference (Real.log (x + h)) δ (Real.log x) δ
    let Nmax := ⌊4 * X⌋₊
    ‖mangoldtSum χ H -
      ∑ n ∈ Finset.Icc 1 Nmax,
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) else 0‖ ≤
      6 * Real.log (4 * X) := by
  intro H Nmax
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by rw [hδ]; rw [div_le_iff₀ (by positivity)]; linarith
  have hexp_hi : Real.exp δ * (x + h) ≤ 4 * X := by
    have h1 : Real.exp δ ≤ 1 + 2 * δ := by
      have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        pow_one, Nat.factorial_one, mul_one] at h2
      have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
      norm_num at h2
      rw [abs_of_pos hδpos] at h2
      linarith
    have h2 : (1 + 2 * δ) * (x + h) ≤ 4 * X := by
      have : 2 * δ * (x + h) ≤ 1 := by
        rw [hδ]; field_simp [show X ≠ 0 by linarith]; linarith
      nlinarith
    exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans h2
  have hmang_fin : mangoldtSum χ H =
      ∑ n ∈ Finset.Icc 1 Nmax,
        (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) := by
    unfold mangoldtSum
    rw [tsum_eq_sum (s := Finset.Icc 1 Nmax)]
    intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hgt : Nmax < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨by omega, not_lt.mp hle⟩)
      have hn_gt : 4 * X < (n : ℝ) := (Nat.floor_lt (by positivity)).mp hgt
      have h1 : Real.exp δ * (x + h) < (n : ℝ) := lt_of_le_of_lt hexp_hi hn_gt
      have h2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
        exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr h1.le)
      have h3 : δ ≤ Real.log (n : ℝ) - Real.log x := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith)
        linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]
        rw [window_eq_zero hδpos h2, window_eq_zero hδpos h3, sub_self]
      rw [hH0, Complex.ofReal_zero, mul_zero]
  rw [hmang_fin, ← Finset.sum_sub_distrib]
  
  let B := (Finset.Icc 1 Nmax).filter (fun n : ℕ =>
    (Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
    (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h)))
  have hzero_off : ∀ n ∈ Finset.Icc 1 Nmax, n ∉ B →
      (χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0) = 0 := by
    intro n hn hnB
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hnot : ¬ ((Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x) ∨
        (Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))) := by
      intro h'; exact hnB (Finset.mem_filter.mpr ⟨hn, h'⟩)
    have hnx : (n : ℝ) ≤ Real.exp (-δ) * x ∨ Real.exp δ * x ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inl hc)
    have hnxh : (n : ℝ) ≤ Real.exp (-δ) * (x + h) ∨ Real.exp δ * (x + h) ≤ (n : ℝ) := by
      by_contra hc; push_neg at hc; exact hnot (Or.inr hc)
    have hex_lt1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hex_gt1 : 1 < Real.exp δ := Real.one_lt_exp_iff.mpr hδpos
    rcases hnx with hlo_x | hhi_x
    · 
      have hlt_x : (n : ℝ) < x := lt_of_le_of_lt hlo_x (by nlinarith)
      have hlog1 : Real.log (n : ℝ) - Real.log x ≤ -δ := by
        rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
        exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_x)
      have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
        have := Real.log_le_log (by linarith) (show x ≤ x + h by linarith); linarith
      have hH0 : H (Real.log (n : ℝ)) = 0 := by
        dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_one hlog1, sub_self]
      rw [hH0, if_neg (by intro hc; linarith [hc.1])]; simp
    · rcases hnxh with hlo_xh | hhi_xh
      · 
        have hgt_x : x < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_x
        have hle_xh : (n : ℝ) ≤ x + h := hlo_xh.trans (by nlinarith)
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : Real.log (n : ℝ) - Real.log (x + h) ≤ -δ := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp (-δ)]
          exact Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr hlo_xh)
        have hH1 : H (Real.log (n : ℝ)) = 1 := by
          dsimp only [H, difference]; rw [window_eq_one hlog2, window_eq_zero hδpos hlog1, sub_zero]
        rw [hH1, if_pos ⟨hgt_x, hle_xh⟩]; simp
      · 
        have hgt_xh : x + h < (n : ℝ) := lt_of_lt_of_le (by nlinarith) hhi_xh
        have hlog1 : δ ≤ Real.log (n : ℝ) - Real.log x := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_x)
        have hlog2 : δ ≤ Real.log (n : ℝ) - Real.log (x + h) := by
          rw [← Real.log_div (by positivity) (by linarith), ← Real.log_exp δ]
          exact Real.log_le_log (Real.exp_pos _) ((le_div_iff₀ (by linarith)).mpr hhi_xh)
        have hH0 : H (Real.log (n : ℝ)) = 0 := by
          dsimp only [H, difference]; rw [window_eq_zero hδpos hlog2, window_eq_zero hδpos hlog1, sub_self]
        rw [hH0, if_neg (by intro hc; linarith [hc.2])]; simp
  rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_off]
  
  have hinterval_card : ∀ y : ℝ, 0 < y → y ≤ 3 * X →
      ((Finset.Icc 1 Nmax).filter (fun n : ℕ =>
        Real.exp (-δ) * y < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * y)).card ≤ 1 := by
    intro y hy hyX
    have hgap : Real.exp δ * y - Real.exp (-δ) * y < 1 := by
      have he1 : Real.exp δ ≤ 1 + 2 * δ := by
        have h2 := Real.exp_bound (x := δ) (n := 1) (by rw [abs_of_pos hδpos]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at h2
        have h3 : Real.exp δ - 1 ≤ |Real.exp δ - 1| := le_abs_self _
        norm_num at h2; rw [abs_of_pos hδpos] at h2; linarith
      have he2 : 1 - δ ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
      have hdiff : Real.exp δ - Real.exp (-δ) ≤ 3 * δ := by linarith
      calc Real.exp δ * y - Real.exp (-δ) * y
          = (Real.exp δ - Real.exp (-δ)) * y := by ring
        _ ≤ (3 * δ) * (3 * X) := mul_le_mul hdiff hyX hy.le (by positivity)
        _ = 9 / 100 := by rw [hδ]; field_simp [show X ≠ 0 by linarith]; ring
        _ < 1 := by norm_num
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hab1 : (a : ℝ) - (b : ℝ) < 1 := by linarith
    have hab2 : (b : ℝ) - (a : ℝ) < 1 := by linarith
    have hle1 : a ≤ b := by
      by_contra hlt; have : b + 1 ≤ a := by omega
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast this
      linarith
    have hle2 : b ≤ a := by
      by_contra hlt; have : a + 1 ≤ b := by omega
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast this
      linarith
    omega
  have hB_card : B.card ≤ 2 := by
    let B1 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * x < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * x)
    let B2 := (Finset.Icc 1 Nmax).filter (fun n : ℕ => Real.exp (-δ) * (x + h) < (n : ℝ) ∧ (n : ℝ) < Real.exp δ * (x + h))
    have hsub : B ⊆ B1 ∪ B2 := by
      intro n hn
      rcases (Finset.mem_filter.mp hn).2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, h2⟩)
    calc B.card ≤ (B1 ∪ B2).card := Finset.card_le_card hsub
      _ ≤ B1.card + B2.card := Finset.card_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add (hinterval_card x (by linarith) (by linarith)) (hinterval_card (x + h) (by linarith) hxh)
      _ = 2 := rfl
  calc
    ‖∑ n ∈ B, ((χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
        if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0)‖
      ≤ ∑ n ∈ B, ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ) -
          if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ B, (2 * Real.log (4 * X)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
        have hΛ_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (4 * X) := by
          refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
          apply Real.log_le_log (by exact_mod_cast hnI.1)
          exact (Nat.cast_le.mpr hnI.2).trans (Nat.floor_le (by positivity))
        have hχ_le : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
        have hH_le : ‖(H (Real.log (n : ℝ)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real]; exact norm_difference_le_one hδpos hδpos _
        have hterm1 : ‖(χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)) * (H (Real.log (n : ℝ)) : ℂ)‖ ≤
            Real.log (4 * X) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n * ‖(H (Real.log (n : ℝ)) : ℂ)‖
              ≤ 1 * Real.log (4 * X) * 1 := by
                have h1 := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
                exact mul_le_mul h1 hH_le (norm_nonneg _) (mul_nonneg zero_le_one (Real.log_nonneg (by linarith)))
            _ = Real.log (4 * X) := by ring
        have hterm2 : ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then
              χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) else 0‖ ≤ Real.log (4 * X) := by
          split_ifs
          · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
                ≤ 1 * Real.log (4 * X) := mul_le_mul hχ_le hΛ_le ArithmeticFunction.vonMangoldt_nonneg zero_le_one
              _ = Real.log (4 * X) := one_mul _
          · rw [norm_zero]; exact Real.log_nonneg (by linarith)
        exact (norm_sub_le _ _).trans (by linarith)
    _ = (B.card : ℝ) * (2 * Real.log (4 * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (2 * Real.log (4 * X)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hB_card) (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    _ ≤ 6 * Real.log (4 * X) := by linarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 * X by linarith)]

end SingleN2sSelberg
