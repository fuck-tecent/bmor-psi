import Mathlib

open MeasureTheory Set Complex Real

private noncomputable def rho (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

private lemma rho_nonneg (x : ℝ) : 0 ≤ rho x := by
  dsimp only [rho]
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

private lemma rho_le_abs_sub_int (x : ℝ) (k : ℤ) : rho x ≤ |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hEq : x - (k : ℝ) = ((⌊x⌋ - k : ℤ) : ℝ) + Int.fract x := by
    rw [Int.fract]
    push_cast
    ring
  rw [hEq]
  set d : ℤ := ⌊x⌋ - k
  by_cases hd0 : d = 0
  · rw [hd0, Int.cast_zero, zero_add, abs_of_nonneg h0]
    exact min_le_left _ _
  · by_cases hdm1 : d = -1
    · rw [hdm1, Int.cast_neg, Int.cast_one]
      have hneg : (-1 : ℝ) + Int.fract x ≤ 0 := by linarith
      rw [abs_of_nonpos hneg]
      have : -((-1 : ℝ) + Int.fract x) = 1 - Int.fract x := by ring
      rw [this]
      exact min_le_right _ _
    · have hcase : 1 ≤ d ∨ d ≤ -2 := by omega
      rcases hcase with hge | hle
      · have hgeR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hge
        have hpos : 0 ≤ (d : ℝ) + Int.fract x := by linarith
        rw [abs_of_nonneg hpos]
        exact le_trans (min_le_left _ _) (by linarith)
      · have hleR : (d : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hle
        have hneg : (d : ℝ) + Int.fract x ≤ 0 := by linarith
        rw [abs_of_nonpos hneg]
        exact le_trans (min_le_right _ _) (by linarith)

private lemma exists_int_rho_eq (x : ℝ) : ∃ k : ℤ, rho x = |x - (k : ℝ)| := by
  dsimp only [rho]
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_total (Int.fract x) (1 - Int.fract x) with hle | hge
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left hle, Int.fract, abs_of_nonneg (by rw [← Int.fract]; exact h0)]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right hge]
    have hEq : x - ((⌊x⌋ + 1 : ℤ) : ℝ) = -(1 - Int.fract x) := by
      rw [Int.fract]
      push_cast
      ring
    rw [hEq, abs_neg, abs_of_nonneg (by linarith)]

private lemma rho_add_le (x y : ℝ) : rho (x + y) ≤ rho x + rho y := by
  obtain ⟨kx, hkx⟩ := exists_int_rho_eq x
  obtain ⟨ky, hky⟩ := exists_int_rho_eq y
  calc
    rho (x + y) ≤ |(x + y) - ((kx + ky : ℤ) : ℝ)| := rho_le_abs_sub_int (x + y) (kx + ky)
    _ = |(x - (kx : ℝ)) + (y - (ky : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (kx : ℝ)| + |y - (ky : ℝ)| := abs_add_le _ _
    _ = rho x + rho y := by rw [hkx, hky]

private lemma rho_neg (x : ℝ) : rho (-x) = rho x := by
  have hle : ∀ u : ℝ, rho (-u) ≤ rho u := by
    intro u
    obtain ⟨k, hk⟩ := exists_int_rho_eq u
    calc
      rho (-u) ≤ |-u - ((-k : ℤ) : ℝ)| := rho_le_abs_sub_int (-u) (-k)
      _ = |-(u - (k : ℝ))| := by push_cast; ring_nf
      _ = |u - (k : ℝ)| := abs_neg _
      _ = rho u := hk.symm
  exact le_antisymm (hle x) (by simpa using hle (-x))

private lemma rho_sub_le_rho_add (x y : ℝ) : rho x - rho y ≤ rho (x + y) := by
  have h := rho_add_le (x + y) (-y)
  have heq : x + y + -y = x := by ring
  rw [heq, rho_neg] at h
  linarith

private lemma rho_add_int (x : ℝ) (k : ℤ) : rho (x + (k : ℝ)) = rho x := by
  dsimp only [rho]
  rw [Int.fract_add_intCast]

private lemma rho_int_mul_le (n : ℤ) (x : ℝ) : rho ((n : ℝ) * x) ≤ |(n : ℝ)| * rho x := by
  obtain ⟨k, hk⟩ := exists_int_rho_eq x
  calc
    rho ((n : ℝ) * x) ≤ |(n : ℝ) * x - ((n * k : ℤ) : ℝ)| :=
      rho_le_abs_sub_int ((n : ℝ) * x) (n * k)
    _ = |(n : ℝ) * (x - (k : ℝ))| := by push_cast; ring_nf
    _ = |(n : ℝ)| * |x - (k : ℝ)| := abs_mul _ _
    _ = |(n : ℝ)| * rho x := by rw [hk]

private lemma rho_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    rho (∑ j ∈ s, f j) ≤ ∑ j ∈ s, rho (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rho]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := rho_add_le (f a) (∑ x ∈ s, f x)
    linarith

private lemma rho_continuous : Continuous rho := by
  have hlip : LipschitzWith 1 rho := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_le]
    have h1 : rho x - rho y ≤ |x - y| := by
      have ha : rho x ≤ rho y + rho (x - y) := by
        simpa [add_sub_cancel] using rho_add_le y (x - y)
      have hb : rho (x - y) ≤ |x - y| := by
        simpa using rho_le_abs_sub_int (x - y) 0
      linarith
    have h2 : rho y - rho x ≤ |x - y| := by
      have ha : rho y ≤ rho x + rho (y - x) := by
        simpa [add_sub_cancel] using rho_add_le x (y - x)
      have hb : rho (y - x) ≤ |y - x| := by
        simpa using rho_le_abs_sub_int (y - x) 0
      rw [abs_sub_comm] at hb
      linarith
    exact ⟨by linarith, h1⟩
  exact hlip.continuous

private lemma rho_eq_of_unitAddCircle_eq {a b : ℝ}
    (h : (a : UnitAddCircle) = (b : UnitAddCircle)) : rho a = rho b := by
  rw [QuotientAddGroup.eq] at h
  rcases h with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hb : b = a + (m : ℝ) := by linarith
  rw [hb, rho_add_int]

private lemma integrable_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℂ μ
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_sum_finset {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_sum_finset s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add hfa hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma intervalIntegral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp_rw [Finset.sum_insert hc]
    have hfc : IntervalIntegrable (f c) volume a b := hf c (Finset.mem_insert_self c s)
    have hfs : IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
      have : (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i := by ext x; simp
      rw [this]
      exact IntervalIntegrable.sum s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hfc hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_unitAddCircle_eq_interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : UnitAddCircle → E) :
    ∫ u : UnitAddCircle, f u ∂AddCircle.haarAddCircle =
      ∫ x in (0 : ℝ)..1, f (x : UnitAddCircle) := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simpa using (AddCircle.integral_preimage 1 0 f).symm

private lemma integral_fourier_haarAddCircle (n : ℤ) :
    ∫ u : UnitAddCircle, fourier n u ∂AddCircle.haarAddCircle = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn
    simp only [fourier_zero, integral_const, probReal_univ, one_smul]
  · rw [integral_unitAddCircle_eq_interval]
    have hfun : (fun x : ℝ => fourier n (x : UnitAddCircle)) =
        (fun x : ℝ => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * (x : ℂ))) := by
      ext x
      rw [fourier_coe_apply]
      simp only [Complex.ofReal_one, div_one]
    rw [hfun]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    rw [integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one]
      have : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
        ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma kronecker_pos (r : ℕ) (α : Fin r → ℝ) (hli : LinearIndependent ℚ α)
    (θ : Fin r → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ j : Fin r, rho (t * α j - θ j) < ε := by
  classical
  by_contra hnone
  push Not at hnone
  -- Build 1D continuous bump functions on UnitAddCircle
  let bumpReal : Fin r → ℝ → ℝ := fun j u => max 0 (ε - rho (u - θ j))
  have hbump_well : ∀ (j : Fin r) (a b : ℝ),
      (a : UnitAddCircle) = (b : UnitAddCircle) → bumpReal j a = bumpReal j b := by
    intro j a b hab
    dsimp only [bumpReal]
    have hsub : ((a - θ j : ℝ) : UnitAddCircle) = ((b - θ j : ℝ) : UnitAddCircle) := by
      have h1 : ((a - θ j : ℝ) : UnitAddCircle) = (a : UnitAddCircle) - (θ j : UnitAddCircle) :=
        QuotientAddGroup.mk_sub _ a (θ j)
      have h2 : ((b - θ j : ℝ) : UnitAddCircle) = (b : UnitAddCircle) - (θ j : UnitAddCircle) :=
        QuotientAddGroup.mk_sub _ b (θ j)
      rw [h1, h2, hab]
    rw [rho_eq_of_unitAddCircle_eq hsub]
  let bumpCirc : Fin r → UnitAddCircle → ℝ := fun j =>
    Quotient.lift (bumpReal j) (fun a b hab => hbump_well j a b (Quotient.sound hab))
  have hbump_coe : ∀ (j : Fin r) (u : ℝ), bumpCirc j (u : UnitAddCircle) = bumpReal j u :=
    fun _ _ => rfl
  have hbump_cont : ∀ j : Fin r, Continuous (bumpCirc j) := by
    intro j
    refine continuous_quot_lift _ ?_
    dsimp only [bumpReal]
    exact continuous_const.max
      (continuous_const.sub (rho_continuous.comp (continuous_id.sub continuous_const)))
  -- Product bump function g ∈ C(UnitAddTorus (Fin r), ℂ)
  let g : C(UnitAddTorus (Fin r), ℂ) :=
    ⟨fun x => ((∏ j : Fin r, bumpCirc j (x j) : ℝ) : ℂ), by fun_prop⟩
  -- Product probability Haar measure on UnitAddTorus (Fin r)
  let μT : Measure (UnitAddTorus (Fin r)) :=
    Measure.pi (fun _ : Fin r => (AddCircle.haarAddCircle : Measure UnitAddCircle))
  have hμT_prob : IsProbabilityMeasure μT := inferInstance
  -- Compute torus integral I_real of g
  let I_fac : Fin r → ℝ := fun j => ∫ u in (0 : ℝ)..1, bumpReal j u
  let I_real : ℝ := ∏ j : Fin r, I_fac j
  have hI_fac_pos : ∀ j : Fin r, 0 < I_fac j := by
    intro j
    dsimp only [I_fac]
    have hcont : Continuous (bumpReal j) := by
      dsimp only [bumpReal]
      exact continuous_const.max
        (continuous_const.sub (rho_continuous.comp (continuous_id.sub continuous_const)))
    have hnonneg : ∀ x ∈ Set.Ioc (0 : ℝ) 1, 0 ≤ bumpReal j x := fun x _ => le_max_left _ _
    have hc_mem : Int.fract (θ j) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, le_of_lt (Int.fract_lt_one _)⟩
    have hc_pos : 0 < bumpReal j (Int.fract (θ j)) := by
      dsimp only [bumpReal]
      have hdiff : Int.fract (θ j) - θ j = ((-⌊θ j⌋ : ℤ) : ℝ) := by
        rw [Int.fract]; push_cast; ring
      have hrho0 : rho (Int.fract (θ j) - θ j) = 0 := by
        rw [hdiff]
        have := rho_add_int 0 (-⌊θ j⌋)
        rw [zero_add] at this
        rw [this]
        simp [rho]
      rw [hrho0, sub_zero, max_eq_right (le_of_lt hε)]
      exact hε
    exact intervalIntegral.integral_pos (by norm_num) hcont.continuousOn hnonneg
      ⟨Int.fract (θ j), hc_mem, hc_pos⟩
  have hI_pos : 0 < I_real := Finset.prod_pos (fun j _ => hI_fac_pos j)
  have hint_g : ∫ x, g x ∂μT = (I_real : ℂ) := by
    have hge : (fun x : UnitAddTorus (Fin r) => g x) =
        (fun x => ∏ j : Fin r, ((bumpCirc j (x j) : ℝ) : ℂ)) := by
      ext x
      dsimp only [g, ContinuousMap.coe_mk]
      rw [Complex.ofReal_prod]
    rw [hge]
    dsimp only [μT]
    rw [integral_fintype_prod_eq_prod (f := fun j (u : UnitAddCircle) => ((bumpCirc j u : ℝ) : ℂ))]
    dsimp only [I_real]
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [integral_unitAddCircle_eq_interval]
    simp_rw [hbump_coe]
    exact intervalIntegral.integral_ofReal
  -- Approximate g uniformly within I_real / 3 by a finite trig polynomial P
  have hg_mem : g ∈ (Submodule.span ℂ (Set.range (UnitAddTorus.mFourier (d := Fin r)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]
    trivial
  have hclose := Metric.mem_closure_iff.mp hg_mem (I_real / 3) (by positivity)
  obtain ⟨P, hP_span, hP_dist⟩ := hclose
  have hP_bound : ∀ x : UnitAddTorus (Fin r), ‖g x - P x‖ ≤ I_real / 3 := by
    intro x
    have h1 : dist (g x) (P x) ≤ dist g P := ContinuousMap.dist_apply_le_dist x
    rw [dist_eq_norm] at h1
    linarith
  obtain ⟨c, hc_eq⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP_span
  have hP_eval : ∀ x : UnitAddTorus (Fin r),
      P x = ∑ m ∈ c.support, c m * UnitAddTorus.mFourier m x := by
    intro x
    rw [← hc_eq, Finsupp.sum]
    simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
  -- Integral of mFourier m over μT
  have hint_mFourier : ∀ m : Fin r → ℤ,
      ∫ x, UnitAddTorus.mFourier m x ∂μT = if m = 0 then 1 else 0 := by
    intro m
    have hprod : (fun x : UnitAddTorus (Fin r) => UnitAddTorus.mFourier m x) =
        (fun x => ∏ j : Fin r, fourier (m j) (x j)) := rfl
    rw [hprod]
    dsimp only [μT]
    rw [integral_fintype_prod_eq_prod]
    simp_rw [integral_fourier_haarAddCircle]
    split_ifs with hm
    · subst hm
      simp
    · obtain ⟨j, hj⟩ := Function.ne_iff.mp hm
      simp only [Pi.zero_apply] at hj
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
  -- Integral of P over μT equals c 0
  have hint_P : ∫ x, P x ∂μT = c 0 := by
    simp_rw [hP_eval]
    have hint_term : ∀ m ∈ c.support,
        Integrable (fun x : UnitAddTorus (Fin r) => c m * UnitAddTorus.mFourier m x) μT := by
      intro m _
      exact (continuous_const.mul (UnitAddTorus.mFourier m).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sum_finset _ _ hint_term]
    have hsimp : ∀ m ∈ c.support,
        (∫ x, c m * UnitAddTorus.mFourier m x ∂μT) = if m = 0 then c 0 else 0 := by
      intro m _
      rw [integral_const_mul, hint_mFourier m]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [Finset.sum_congr rfl hsimp]
    by_cases h0 : (0 : Fin r → ℤ) ∈ c.support
    · rw [Finset.sum_ite_eq' c.support 0 (fun _ => c 0)]
      simp only [h0, ↓reduceIte]
    · rw [Finset.sum_ite_eq' c.support 0 (fun _ => c 0)]
      simp only [h0, ↓reduceIte]
      exact (Finsupp.notMem_support_iff.mp h0).symm
  -- Lower bound on ‖c 0‖
  have hc0_lb : 2 * I_real / 3 ≤ ‖c 0‖ := by
    have hg_int : Integrable (fun x => g x) μT :=
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP_int : Integrable (fun x => P x) μT :=
      P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hdiff : ‖(I_real : ℂ) - c 0‖ ≤ I_real / 3 := by
      rw [← hint_g, ← hint_P, ← integral_sub hg_int hP_int]
      calc
        ‖∫ x, (g x - P x) ∂μT‖ ≤ ∫ x, ‖g x - P x‖ ∂μT := norm_integral_le_integral_norm _
        _ ≤ ∫ _x, (I_real / 3) ∂μT := by
          refine integral_mono_of_nonneg (ae_of_all _ (fun _ => norm_nonneg _))
            (integrable_const _) (ae_of_all _ hP_bound)
        _ = I_real / 3 := by simp
    have hnormI : ‖(I_real : ℂ)‖ = I_real := by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hI_pos)]
    have htri : ‖(I_real : ℂ)‖ - ‖c 0‖ ≤ ‖(I_real : ℂ) - c 0‖ := norm_sub_norm_le _ _
    linarith
  -- Now compare with positive time average ∫ t in 0..B, P (φ t)
  let φ : ℝ → UnitAddTorus (Fin r) := fun t j => ((t * α j : ℝ) : UnitAddCircle)
  let ω : (Fin r → ℤ) → ℝ := fun m => ∑ j : Fin r, (m j : ℝ) * α j
  have hω_ne : ∀ m : Fin r → ℤ, m ≠ 0 → ω m ≠ 0 := by
    intro m hm h0
    apply hm
    ext j
    have hq : ∑ i : Fin r, (m i : ℚ) • α i = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast] using h0
    have hqj : (m j : ℚ) = 0 := Fintype.linearIndependent_iff.mp hli (fun i => (m i : ℚ)) hq j
    exact_mod_cast hqj
  have hmFourier_phi : ∀ (m : Fin r → ℤ) (t : ℝ),
      UnitAddTorus.mFourier m (φ t) =
        Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ)) * (t : ℂ)) := by
    intro m t
    dsimp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, φ]
    simp_rw [fourier_coe_apply]
    simp only [Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum]
    congr 1
    dsimp only [ω]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hterm_bound : ∀ (m : Fin r → ℤ) (B : ℝ), m ≠ 0 →
      ‖∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖ ≤ 1 / (Real.pi * |ω m|) := by
    intro m B hm
    simp_rw [hmFourier_phi m]
    have hωm : ω m ≠ 0 := hω_ne m hm
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hωm
    rw [integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [norm_div]
    have hnum : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ)) - 1‖ ≤ 2 := by
      have hexp_norm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ))‖ = 1 := by
        have hre : (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ)).re = 0 := by
          have : 2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ) =
              (((2 * Real.pi * ω m * B : ℝ) : ℂ)) * Complex.I := by push_cast; ring
          rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
        rw [Complex.norm_exp, hre, Real.exp_zero]
      calc
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ)) - 1‖
            ≤ ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
        _ = 1 + 1 := by rw [hexp_norm, norm_one]
        _ = 2 := by norm_num
    have hden : ‖(2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ))‖ = 2 * Real.pi * |ω m| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (le_of_lt Real.pi_pos),
        Real.norm_eq_abs]
    rw [hden]
    have hden_pos : 0 < 2 * Real.pi * |ω m| := by
      have := Real.pi_pos
      have := abs_pos.mpr hωm
      positivity
    calc
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ) * (B : ℂ)) - 1‖ / (2 * Real.pi * |ω m|)
          ≤ 2 / (2 * Real.pi * |ω m|) := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ = 1 / (Real.pi * |ω m|) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have habs : |ω m| ≠ 0 := abs_ne_zero.mpr hωm
        field_simp [hpi, habs]
  -- Pick B large enough
  let M_err : ℝ := ∑ m ∈ c.support.erase 0, ‖c m‖ / (Real.pi * |ω m|)
  have hM_nonneg : 0 ≤ M_err := by
    refine Finset.sum_nonneg ?_
    intro m _
    have := Real.pi_pos
    positivity
  let B : ℝ := 3 * (M_err + 1) / I_real
  have hB_pos : 0 < B := by positivity
  have hB_large : M_err < (I_real / 3) * B := by
    dsimp only [B]
    have hIne : I_real ≠ 0 := ne_of_gt hI_pos
    have : (I_real / 3) * (3 * (M_err + 1) / I_real) = M_err + 1 := by
      field_simp [hIne]
    linarith
  -- Upper bound on ‖∫ t in 0..B, P (φ t)‖ from g (φ t) = 0 for t > 0
  have hupper : ‖∫ t in (0 : ℝ)..B, P (φ t)‖ ≤ (I_real / 3) * B := by
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) B, ‖P (φ t)‖ ≤ I_real / 3 := by
      intro t ht
      rw [Set.uIoc_of_le (le_of_lt hB_pos)] at ht
      have ht_pos : 0 < t := ht.1
      obtain ⟨j, hj⟩ := hnone t ht_pos
      have hg0 : g (φ t) = 0 := by
        dsimp only [g, ContinuousMap.coe_mk, φ]
        rw [Complex.ofReal_eq_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        rw [hbump_coe]
        dsimp only [bumpReal]
        exact max_eq_left (by linarith)
      have hb := hP_bound (φ t)
      rw [hg0, zero_sub, norm_neg] at hb
      exact hb
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [sub_zero, abs_of_pos hB_pos] at h1
    exact h1
  -- Exact decomposition of ∫ t in 0..B, P (φ t)
  have hcont_term : ∀ m : Fin r → ℤ, Continuous (fun t : ℝ => c m * UnitAddTorus.mFourier m (φ t)) := by
    intro m
    have hfun : (fun t : ℝ => c m * UnitAddTorus.mFourier m (φ t)) =
        (fun t : ℝ => c m * Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (ω m : ℂ)) * (t : ℂ))) := by
      ext t; rw [hmFourier_phi]
    rw [hfun]
    fun_prop
  have hdecomp : (∫ t in (0 : ℝ)..B, P (φ t)) =
      c 0 * (B : ℂ) + ∑ m ∈ c.support.erase 0, c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t) := by
    simp_rw [hP_eval]
    rw [intervalIntegral_sum_finset _ _ _ _ (fun m _ => (hcont_term m).intervalIntegrable _ _)]
    simp_rw [intervalIntegral.integral_const_mul]
    have h0_val : c 0 * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier 0 (φ t) = c 0 * (B : ℂ) := by
      simp [UnitAddTorus.mFourier_zero]
    by_cases h0 : (0 : Fin r → ℤ) ∈ c.support
    · rw [← Finset.add_sum_erase c.support _ h0, h0_val]
    · have hc0 : c 0 = 0 := Finsupp.notMem_support_iff.mp h0
      rw [hc0, zero_mul, zero_add, Finset.erase_eq_of_notMem h0]
  have htail_bound : ‖∑ m ∈ c.support.erase 0,
      c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖ ≤ M_err := by
    calc
      ‖∑ m ∈ c.support.erase 0, c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖
          ≤ ∑ m ∈ c.support.erase 0, ‖c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖ :=
        norm_sum_le _ _
      _ = ∑ m ∈ c.support.erase 0, ‖c m‖ * ‖∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖ := by
        refine Finset.sum_congr rfl (fun m _ => norm_mul _ _)
      _ ≤ ∑ m ∈ c.support.erase 0, ‖c m‖ / (Real.pi * |ω m|) := by
        refine Finset.sum_le_sum ?_
        intro m hm
        have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (hterm_bound m B hm0) (norm_nonneg _)
  have hnorm_c0B : ‖c 0 * (B : ℂ)‖ = ‖c 0‖ * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hB_pos)]
  have htri2 : ‖c 0 * (B : ℂ)‖ ≤ ‖∫ t in (0 : ℝ)..B, P (φ t)‖ +
      ‖∑ m ∈ c.support.erase 0, c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t)‖ := by
    have heq : c 0 * (B : ℂ) = (∫ t in (0 : ℝ)..B, P (φ t)) -
        ∑ m ∈ c.support.erase 0, c m * ∫ t in (0 : ℝ)..B, UnitAddTorus.mFourier m (φ t) := by
      rw [hdecomp]; ring
    rw [heq]
    exact norm_sub_le _ _
  have hfinal_lb : (2 * I_real / 3) * B ≤ ‖c 0‖ * B :=
    mul_le_mul_of_nonneg_right hc0_lb (le_of_lt hB_pos)
  linarith

theorem Conjectures.LonelyRunner.RationalPhaseTransfer : (by
  classical
  exact ∀ (k r : ℕ) (v : Fin k → ℝ), 0 < k → (∀ i, v i ≠ 0) →
    Module.finrank ℚ (Submodule.span ℚ (Set.range v)) = r →
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∃ (b : Fin r ↪ Fin k) (D : ℕ) (C : Fin k → Fin r → ℤ) (α : Fin r → ℝ),
      0 < D ∧ LinearIndependent ℚ α ∧
      (∀ i, ∃ j, C i j ≠ 0) ∧
      (∀ i j, C (b i) j = if i = j then (D : ℤ) else 0) ∧
      (∀ i, v i = ∑ j, (C i j : ℝ) * α j) ∧
      (∀ δ : ℝ, (∃ t : ℝ, 0 < t ∧ ∀ i, δ < ρ (t * v i)) ↔
        (∃ θ : Fin r → ℝ, ∀ i, δ < ρ (∑ j, (C i j : ℝ) * θ j)))) := by
  classical
  intro k r v hk hv hrank ρ
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range v)
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  let : Fintype s := hs_fin.fintype
  have hs_span' : Submodule.span ℚ (Set.range (Subtype.val : s → ℝ)) = W := by
    rw [Subtype.range_coe_subtype]
    exact hs_span
  let B0 : Module.Basis s ℚ (Submodule.span ℚ (Set.range (Subtype.val : s → ℝ))) :=
    Module.Basis.span hs_li
  have hcard : Fintype.card s = r := by
    have h1 := Module.finrank_eq_card_basis B0
    rw [hs_span'] at h1
    exact h1.symm.trans hrank
  let e : Fin r ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hex_idx : ∀ j : Fin r, ∃ i : Fin k, v i = (e j : ℝ) := fun j => hs_sub (e j).property
  let b_fn : Fin r → Fin k := fun j => Classical.choose (hex_idx j)
  have hb_spec : ∀ j : Fin r, v (b_fn j) = (e j : ℝ) := fun j => Classical.choose_spec (hex_idx j)
  have hb_inj : Function.Injective b_fn := by
    intro j1 j2 h
    have hval : (e j1 : ℝ) = (e j2 : ℝ) := by rw [← hb_spec j1, ← hb_spec j2, h]
    exact e.injective (Subtype.ext hval)
  let b : Fin r ↪ Fin k := ⟨b_fn, hb_inj⟩
  -- Build basis B : Module.Basis (Fin r) ℚ W with (B j : ℝ) = v (b j)
  let B : Module.Basis (Fin r) ℚ W :=
    (B0.map (LinearEquiv.ofEq (Submodule.span ℚ (Set.range (Subtype.val : s → ℝ))) W hs_span')).reindex e.symm
  have hB_coe : ∀ j : Fin r, (B j : ℝ) = v (b j) := by
    intro j
    dsimp only [B, B0, b]
    rw [Module.Basis.reindex_apply, Module.Basis.map_apply, Equiv.symm_symm]
    change ((Module.Basis.span hs_li (e j) : Submodule.span ℚ (Set.range (Subtype.val : s → ℝ))) : ℝ) =
      v (b_fn j)
    rw [Module.Basis.span_apply, hb_spec j]
  -- Rational coordinates q i j
  let q : Fin k → Fin r → ℚ := fun i j =>
    B.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ j
  have hq_sum : ∀ i : Fin k, v i = ∑ j : Fin r, (q i j : ℝ) * v (b j) := by
    intro i
    have hlin := B.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congr_arg Subtype.val hlin
    rw [Submodule.coe_sum] at hval
    simp only [SetLike.val_smul, hB_coe, Rat.smul_def] at hval
    exact hval.symm
  have hq_diag : ∀ i j : Fin r, q (b i) j = if i = j then 1 else 0 := by
    intro i j
    have hmem : (⟨v (b i), Submodule.subset_span ⟨b i, rfl⟩⟩ : W) = B i :=
      Subtype.ext (hB_coe i).symm
    dsimp only [q]
    rw [hmem, B.repr_self, Finsupp.single_apply]
  -- Clear denominators with D = ∏ i, ∏ j, (q i j).den
  let D : ℕ := ∏ i : Fin k, ∏ j : Fin r, (q i j).den
  have hD_pos : 0 < D := by
    refine Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ => (q i j).den_pos))
  have hD_dvd : ∀ i j, (q i j).den ∣ D := by
    intro i j
    exact dvd_trans (Finset.dvd_prod_of_mem (fun j' => (q i j').den) (Finset.mem_univ j))
      (Finset.dvd_prod_of_mem (fun i' => ∏ j', (q i' j').den) (Finset.mem_univ i))
  let C : Fin k → Fin r → ℤ := fun i j => (q i j).num * ((D / (q i j).den : ℕ) : ℤ)
  have hC_rat : ∀ i j, (C i j : ℚ) = (D : ℚ) * q i j := by
    intro i j
    dsimp only [C]
    have hdvd := hD_dvd i j
    have hden_pos : (0 : ℚ) < ((q i j).den : ℚ) := Nat.cast_pos.mpr (q i j).den_pos
    have hden_ne : ((q i j).den : ℚ) ≠ 0 := ne_of_gt hden_pos
    have hmul : ((D / (q i j).den : ℕ) : ℚ) * ((q i j).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den (q i j)]
    field_simp [hden_ne]
    rw [← hmul]
    ring
  have hC_real : ∀ i j, (C i j : ℝ) = (D : ℝ) * (q i j : ℝ) := by
    intro i j
    have h := congr_arg ((↑) : ℚ → ℝ) (hC_rat i j)
    simpa using h
  let α : Fin r → ℝ := fun j => v (b j) / (D : ℝ)
  have hD_real_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
  have hα_li : LinearIndependent ℚ α := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ j : Fin r, g j • (B j : ℝ) = 0 := by
      have h1 : (D : ℝ) * (∑ j : Fin r, g j • α j) = 0 := by rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      have h2 : ∀ j : Fin r, (D : ℝ) * (g j • α j) = g j • (B j : ℝ) := by
        intro j
        rw [hB_coe j, Rat.smul_def, Rat.smul_def]
        dsimp only [α]
        field_simp [hD_real_ne]
      simpa only [h2] using h1
    have hgW : ∑ j : Fin r, g j • B j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simpa only [SetLike.val_smul] using hg'
    exact Fintype.linearIndependent_iff.mp B.linearIndependent g hgW
  have hv_eq : ∀ i, v i = ∑ j : Fin r, (C i j : ℝ) * α j := by
    intro i
    rw [hq_sum i]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hC_real i j]
    dsimp only [α]
    field_simp [hD_real_ne]
  have hC_nonzero : ∀ i, ∃ j, C i j ≠ 0 := by
    intro i
    by_contra hall
    push Not at hall
    have hvi0 : v i = 0 := by
      rw [hv_eq i]
      simp [hall]
    exact hv i hvi0
  have hC_diag : ∀ i j, C (b i) j = if i = j then (D : ℤ) else 0 := by
    intro i j
    have hq' := hC_rat (b i) j
    rw [hq_diag i j] at hq'
    split_ifs at hq' ⊢
    · rw [mul_one] at hq'
      exact_mod_cast hq'
    · rw [mul_zero] at hq'
      exact_mod_cast hq'
  refine ⟨b, D, C, α, hD_pos, hα_li, hC_nonzero, hC_diag, hv_eq, ?_⟩
  intro δ
  constructor
  · rintro ⟨t, _ht, hgood⟩
    refine ⟨fun j => t * α j, ?_⟩
    intro i
    have heq : (∑ j : Fin r, (C i j : ℝ) * (t * α j)) = t * v i := by
      rw [hv_eq i, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [heq]
    exact hgood i
  · rintro ⟨θ, hgood⟩
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let margin : Fin k → ℝ := fun i => rho (∑ j : Fin r, (C i j : ℝ) * θ j) - δ
    have hmargin_pos : ∀ i : Fin k, 0 < margin i := fun i => sub_pos.mpr (hgood i)
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty margin
    have hη_pos : 0 < η := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hmargin_pos i
    let S : ℝ := 1 + ∑ i : Fin k, ∑ j : Fin r, |(C i j : ℝ)|
    have hS_pos : 0 < S := by
      have : 0 ≤ ∑ i : Fin k, ∑ j : Fin r, |(C i j : ℝ)| :=
        Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      dsimp only [S]; linarith
    let ε : ℝ := η / S
    have hε_pos : 0 < ε := div_pos hη_pos hS_pos
    obtain ⟨t, ht_pos, ht_approx⟩ := kronecker_pos r α hα_li θ ε hε_pos
    refine ⟨t, ht_pos, ?_⟩
    intro i
    have hdecomp : t * v i = (∑ j : Fin r, (C i j : ℝ) * θ j) +
        ∑ j : Fin r, (C i j : ℝ) * (t * α j - θ j) := by
      rw [hv_eq i, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have herr : rho (∑ j : Fin r, (C i j : ℝ) * (t * α j - θ j)) < η := by
      have h1 : rho (∑ j : Fin r, (C i j : ℝ) * (t * α j - θ j)) ≤
          ∑ j : Fin r, |(C i j : ℝ)| * rho (t * α j - θ j) := by
        refine le_trans (rho_sum_le _ _) ?_
        exact Finset.sum_le_sum (fun j _ => rho_int_mul_le (C i j) _)
      have h2 : ∑ j : Fin r, |(C i j : ℝ)| * rho (t * α j - θ j) ≤
          (∑ j : Fin r, |(C i j : ℝ)|) * ε := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum (fun j _ => ?_)
        exact mul_le_mul_of_nonneg_left (le_of_lt (ht_approx j)) (abs_nonneg _)
      have hrow_lt_S : (∑ j : Fin r, |(C i j : ℝ)|) < S := by
        have hle : (∑ j : Fin r, |(C i j : ℝ)|) ≤ ∑ i' : Fin k, ∑ j : Fin r, |(C i' j : ℝ)| :=
          Finset.single_le_sum (f := fun i' => ∑ j : Fin r, |(C i' j : ℝ)|)
            (fun i' _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (Finset.mem_univ i)
        dsimp only [S]; linarith
      have h3 : (∑ j : Fin r, |(C i j : ℝ)|) * ε < S * ε :=
        mul_lt_mul_of_pos_right hrow_lt_S hε_pos
      have h4 : S * ε = η := mul_div_cancel₀ η (ne_of_gt hS_pos)
      linarith
    have hη_le : η ≤ margin i := Finset.inf'_le margin (Finset.mem_univ i)
    have hrev : rho (∑ j : Fin r, (C i j : ℝ) * θ j) -
        rho (∑ j : Fin r, (C i j : ℝ) * (t * α j - θ j)) ≤ rho (t * v i) := by
      rw [hdecomp]
      exact rho_sub_le_rho_add _ _
    change δ < rho (t * v i)
    dsimp only [margin] at hη_le
    linarith
