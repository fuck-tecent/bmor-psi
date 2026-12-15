import Conjectures.Erdos.Beal55SplitPrimeEstimate.StripGrowth
import Conjectures.Goldbach.Anon16Fermat5p29.Part2Euler

/- Adapted from sariabell's Beal55SplitPrimeEstimate.DiscriminantVolume and StripGrowth.
   The finite Fourier factors now have an additional character of norm one. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Classical BigOperators ENNReal NNReal Pointwise
namespace Fermat529.HalfPlane
namespace Completed
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

lemma standard_eq (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    ψ.standard = (1 : Hecke K).standard := by
  funext v
  cases v with
  | inf w => simp [Hecke.standard, hp, Hecke.parityBit_one]
  | fin w => simp [Hecke.standard, hu, Hecke.unramified_one]

lemma local_ratio (hu : ∀ w, ψ.Unramified w) (w : FinPlace K) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s : ℂ, 0 < s.re →
      ψ.localZeta (Place.fin w) (Thesis.hat ψ.standard (Place.fin w)) s =
        (c * (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))) *
          ψ.localZeta (Place.fin w) (ψ.standard (Place.fin w)) s := by
  obtain ⟨a, ha⟩ := Place.exists_dual_radius w
  refine ⟨_,ψ.norm_coe_component (Place.fin w) a, fun s _ => ?_⟩
  have hstd : ψ.standard (Place.fin w) = (Place.fin w).basic := by
    simp [Hecke.standard, hu]
  change ψ.localZeta (Place.fin w) ((Place.fin w).fourier (ψ.standard (Place.fin w))) s = _
  rw [hstd]
  have hfourier : (Place.fin w).fourier (Place.fin w).basic =
      fun x => ((Place.fin w).dx.real (closedBall 0 1) : ℂ) * (Place.fin w).basic ((a⁻¹).val * x) := by
    funext x
    rw [Place.fourier_basic_fin, ha, Units.val_inv_eq_inv_val, Place.basic_scaled]
    simp [indicator]
  rw [hfourier, Hecke.localZeta_mul, Hecke.localZeta_dilate, inv_inv]
  have hmc_pos : 0 < (Place.fin w).moduleCharacter a := (Place.fin w).moduleCharacter_pos a
  have hdx_pos : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  -- Relate `moduleCharacter a` to `(dx.real (closedBall 0 1))⁻²` via `dx_dualBall`.
  have hscale : (Place.fin w).dx.real (Place.fin w).dualBall =
      (Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1) := by
    have hdual_img : (Place.fin w).dualBall = a • (closedBall (0 : (Place.fin w).Completion) 1) := by
      rw [ha]
      ext x
      simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
      constructor
      · intro hx
        refine ⟨a.val⁻¹ * x, ?_, mul_inv_cancel_left₀ a.ne_zero x⟩
        rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero), mul_one]
        exact hx
      · rintro ⟨y, hy, rfl⟩
        change ‖a.val * y‖ ≤ ‖a.val‖
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hy
    rw [hdual_img, Measure.real_def, Place.dx_smul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hmc_pos.le, Measure.real_def]
  have hmc_eq : (Place.fin w).moduleCharacter a = ((Place.fin w).dx.real (closedBall 0 1)) ^ (-2 : ℝ) := by
    have h1 := Place.dx_dualBall w
    rw [hscale] at h1
    have h2 : (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 = 1 := by
      linarith [show (Place.fin w).dx.real (closedBall 0 1) *
          ((Place.fin w).moduleCharacter a * (Place.fin w).dx.real (closedBall 0 1)) =
          (Place.fin w).moduleCharacter a * ((Place.fin w).dx.real (closedBall 0 1)) ^ 2 by ring]
    rw [Real.rpow_neg hdx_pos.le, Real.rpow_two]
    exact eq_inv_of_mul_eq_one_left h2

  rw [Hecke.localTwist_apply, ← mul_assoc]
  congr 1
  rw [mul_left_comm]
  congr 1
  rw [hmc_eq, ← Complex.cpow_mul_ofReal_nonneg hdx_pos.le]
  have h1 : (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) =
      (((Place.fin w).dx.real (closedBall 0 1) : ℂ)) ^ (1 : ℂ) := (Complex.cpow_one _).symm
  conv_lhs => arg 1; rw [h1]
  rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hdx_pos.ne')]
  congr 1
  push_cast
  ring

lemma global_ratio (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ s : ℂ, 1 < s.re →
    Thesis.Z (Thesis.hat ψ.standard) ψ s =
      (c * (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s - 1 / 2))) * Thesis.Z ψ.standard ψ s := by
  choose c hcn hc using local_ratio ψ hu
  have hfin_bad : ({w : FinPlace K | ¬ ((Place.fin w).dx (closedBall 0 1) = 1 ∧
      (Place.fin w).fourier (Place.fin w).basic = (Place.fin w).basic)}).Finite :=
    Filter.eventually_cofinite.mp ((Place.eventually_dx (K := K)).and
      (Place.eventually_iff_fin.mp Place.fourier_basic))
  refine ⟨∏ w ∈ hfin_bad.toFinset, c w, by simp [norm_prod, hcn], fun s hs => ?_⟩
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hprod1 := ψ.test_standard.Z_hasProd (ψ := ψ) hs
  have hprod2 := ψ.test_standard.hat.Z_hasProd (ψ := ψ) hs
  let factor : Place K → ℂ := fun v => match v with
    | .inf _ => 1
    | .fin w => c w * (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))
  let S : Finset (Place K) := hfin_bad.toFinset.image Place.fin
  have hfac_one : ∀ v : Place K, v ∉ S → factor v = 1 := by
    intro v hv
    cases v with
    | inf _ => rfl
    | fin w =>
      have hw : (Place.fin w).dx (closedBall 0 1) = 1 ∧
          (Place.fin w).fourier (Place.fin w).basic = (Place.fin w).basic := by
        by_contra hne
        exact hv (Finset.mem_image_of_mem _ (hfin_bad.mem_toFinset.mpr hne))
      have hbasic : ψ.standard (Place.fin w) = (Place.fin w).basic := by
        simp [Hecke.standard,hu]
      have hstd : Thesis.hat ψ.standard (Place.fin w) = ψ.standard (Place.fin w) := by
        rw [Thesis.hat,hbasic]
        exact hw.2
      have hn : ψ.localZeta (Place.fin w) (ψ.standard (Place.fin w)) s ≠ 0 := by
        rw [ψ.localZeta_standard_fin w hs0]
        exact inv_ne_zero (ψ.den_ne w hs0.ne')
      apply mul_right_cancel₀ hn
      rw [one_mul]
      have he := hc w s hs0
      rw [hstd] at he
      exact he.symm
  have hprod_fac : HasProd factor (∏ v ∈ S, factor v) :=
    hasProd_prod_of_ne_finset_one hfac_one
  have hprod_eq : HasProd (fun v => ψ.localZeta v (Thesis.hat ψ.standard v) s)
      ((∏ v ∈ S, factor v) * Thesis.Z ψ.standard ψ s) := by
    convert! hprod_fac.mul hprod1 using 1
    funext v
    cases v with
    | inf w =>
      simp only [factor, one_mul, standard_eq ψ hu hp, Beal55Split.hat_standard_inf K w]
    | fin w =>
      exact hc w s hs0
  rw [hprod2.unique hprod_eq]
  congr 1
  rw [Finset.prod_image (fun _ _ _ _ h => Place.fin.inj h)]
  simp only [factor,Finset.prod_mul_distrib]
  congr 1
  have hdx_pos (w : FinPlace K) : 0 < (Place.fin w).dx.real (closedBall 0 1) := by
    have h1 := Place.dx_dualBall w
    have hnn : 0 ≤ (Place.fin w).dx.real (closedBall 0 1) := measureReal_nonneg
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, zero_mul] at h1; norm_num at h1
    · exact hpos
  have hprod_cpow : ∀ (T : Finset (FinPlace K)),
      (∏ w ∈ T, (((Place.fin w).dx.real (closedBall 0 1) : ℂ) ^ (1 - 2 * s))) =
        ((∏ w ∈ T, (Place.fin w).dx.real (closedBall 0 1) : ℝ) : ℂ) ^ (1 - 2 * s) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert w T hw ih =>
      rw [Finset.prod_insert hw, ih, Finset.prod_insert hw, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (hdx_pos w).le (Finset.prod_nonneg fun u _ => (hdx_pos u).le)]
  rw [hprod_cpow]
  have hfp : ∏ w ∈ hfin_bad.toFinset, (Place.fin w).dx.real (closedBall 0 1) =
      (Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ := by
    rw [← Beal55Split.finDx_prod_eq_inv_sqrt_discr K]
    symm
    refine finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    intro h
    exact hw (by dsimp only; rw [Measure.real_def, h.1, ENNReal.toReal_one])
  rw [hfp]
  have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hsq : ((Real.sqrt |(NumberField.discr K : ℝ)|)⁻¹ : ℝ) =
      |(NumberField.discr K : ℝ)| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hd_pos.le]
  rw [hsq, ← Complex.cpow_mul_ofReal_nonneg hd_pos.le]
  congr 1
  push_cast
  ring

def poly (s : ℂ) : ℂ := if ψ = 1 then s*(s-1) else 1

lemma poly_entire : Differentiable ℂ (poly ψ) := by
  unfold poly
  by_cases h : ψ = 1
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]; fun_prop

lemma poly_norm (z : ℂ) : ‖poly ψ z‖ ≤ (‖z‖+1)^2 := by
  unfold poly
  split
  · rw [norm_mul, sq]
    exact mul_le_mul (by linarith) ((norm_sub_le _ _).trans (by simp))
      (norm_nonneg _) (by positivity)
  · rw [norm_one]
    nlinarith [norm_nonneg z]

def reg := toMeromorphicNFOn (poly ψ * Z ψ.standard ψ) univ

lemma reg_mero : MeromorphicOn (poly ψ * Z ψ.standard ψ) univ :=
  MeromorphicOn.mul (fun z _ => ((poly_entire ψ).analyticAt z).meromorphicAt)
    (Z_nf _ ψ).meromorphicOn

lemma reg_eq (z : ℂ) (hz : ψ = 1 → z ≠ 0 ∧ z ≠ 1) :
    reg ψ z = poly ψ z * Z ψ.standard ψ z := by
  unfold reg
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (reg_mero ψ) (mem_univ z),
    toMeromorphicNFAt_eq_self.mpr (((poly_entire ψ).analyticAt z).mul
      (ψ.test_standard.Z_analytic ψ z hz)).meromorphicNFAt]
  rfl

lemma reg_entire : Differentiable ℂ (reg ψ) := by
  intro z
  have hn : MeromorphicNFAt (reg ψ) z := meromorphicNFOn_toMeromorphicNFOn _ _ (mem_univ z)
  refine (hn.meromorphicOrderAt_nonneg_iff_analyticAt.mp ?_).differentiableAt
  rw [reg, meromorphicOrderAt_toMeromorphicNFOn (reg_mero ψ) (mem_univ z),
    meromorphicOrderAt_mul ((poly_entire ψ).analyticAt z).meromorphicAt
      ((Z_nf _ ψ).meromorphicOn _ (mem_univ z))]
  by_cases h : ψ = 1 → z ≠ 0 ∧ z ≠ 1
  · exact add_nonneg ((poly_entire ψ).analyticAt z).meromorphicOrderAt_nonneg
      (ψ.test_standard.Z_analytic ψ z h).meromorphicOrderAt_nonneg
  push Not at h
  obtain ⟨rfl,h⟩ := h
  have h : z = 0 ∨ z = 1 := or_iff_not_imp_left.mpr h
  have hm := (1 : Hecke K).test_standard.Z_order h
  have hp : meromorphicOrderAt (poly (1 : Hecke K)) z = 1 := by
    rw [((poly_entire (1 : Hecke K)).analyticAt z).meromorphicOrderAt_eq]
    rw [((poly_entire (1 : Hecke K)).analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero ?_ ?_]
    · rfl
    · rcases h with rfl|rfl <;> simp [poly]
    · have hp : poly (1 : Hecke K) = fun u : ℂ => u * (u-1) := by ext; simp [poly]
      rw [hp,deriv_fun_mul (by fun_prop) (by fun_prop)]
      rcases h with rfl|rfl <;> simp
  rw [hp]
  simpa using add_le_add_right hm (1 : WithTop ℤ)

def disc (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s/2)

lemma disc_entire : Differentiable ℂ (disc K) := by
  have hd : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
  unfold disc
  simp_rw [Complex.cpow_def_of_ne_zero hd]
  fun_prop

lemma reflection (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0)
    (hi : ψ⁻¹ = ψ) (z : ℂ) :
    ‖disc K (1-z) * reg ψ (1-z)‖ = ‖disc K z * reg ψ z‖ := by
  obtain ⟨c,hc,he⟩ := global_ratio ψ hu hp
  have eq : (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) =
      fun z : ℂ => c * (disc K z * reg ψ z) := by
    have hd : Differentiable ℂ (disc K) := disc_entire
    have hr := reg_entire ψ
    have ha : Differentiable ℂ (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) := by fun_prop
    have hb : Differentiable ℂ (fun z : ℂ => c * (disc K z * reg ψ z)) := by fun_prop
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (fun s _ => ha.analyticAt s) (fun s _ => hb.analyticAt s) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with s hs
    have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hpoly : poly ψ (1-s) = poly ψ s := by unfold poly; split <;> ring
    have hd0 : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
    rw [reg_eq ψ s (fun _ => ⟨h0,h1⟩),reg_eq ψ (1-s)
      (fun _ => ⟨sub_ne_zero.mpr (Ne.symm h1),by simpa using h0⟩),hpoly,
      ψ.test_standard.Z_fe,hi,sub_sub_cancel,he s hs]
    have hd' : disc K (1-s) * ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s - 1/2) =
        disc K s := by
      unfold disc
      rw [← Complex.cpow_add _ _ hd0]
      congr 1
      ring
    rw [←hd']
    ring
  have h := congrArg norm (congrFun eq z)

  rwa [norm_mul c,hc,one_mul] at h

end Completed
end Fermat529.HalfPlane
end
