import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.SoftDefs

/-!
# Holomorphy into L2 (blueprint section 3.3)

Generic lemmas: basic calculus of `toLpOr`; a family `s ↦ f s` that is pointwise holomorphic in `s`
and locally uniformly bounded defines a holomorphic map into `L²` of a finite measure
(`differentiableOn_toLpOr`); and holomorphy of `s ↦ ⟪V (conj s), W s⟫` (`differentiableAt_inner_conj`).
-/

namespace DISoft.SR

open MeasureTheory Complex Metric Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace ENNReal NNReal

section Basic

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem toLpOr_of_memLp {f : α → ℂ} (hf : MemLp f 2 μ) : toLpOr μ f = hf.toLp f := by
  unfold toLpOr
  rw [dite_cond_eq_true (eq_true hf)]

theorem toLpOr_of_not_memLp {f : α → ℂ} (hf : ¬ MemLp f 2 μ) : toLpOr μ f = 0 := by
  unfold toLpOr
  rw [dite_cond_eq_false (eq_false hf)]

theorem coeFn_toLpOr {f : α → ℂ} (hf : MemLp f 2 μ) : (toLpOr μ f : α → ℂ) =ᵐ[μ] f := by
  rw [toLpOr_of_memLp hf]
  exact hf.coeFn_toLp

theorem toLpOr_congr_ae {f g : α → ℂ} (h : f =ᵐ[μ] g) : toLpOr μ f = toLpOr μ g := by
  by_cases hf : MemLp f 2 μ
  · have hg : MemLp g 2 μ := (memLp_congr_ae h).1 hf
    rw [toLpOr_of_memLp hf, toLpOr_of_memLp hg]
    exact (MemLp.toLp_eq_toLp_iff hf hg).2 h
  · have hg : ¬ MemLp g 2 μ := fun hg => hf ((memLp_congr_ae h).2 hg)
    rw [toLpOr_of_not_memLp hf, toLpOr_of_not_memLp hg]

theorem toLpOr_zero : toLpOr μ (fun _ : α => (0 : ℂ)) = 0 := by
  have h0 : MemLp (fun _ : α => (0 : ℂ)) 2 μ := MemLp.zero
  rw [toLpOr_of_memLp h0]
  exact MemLp.toLp_zero h0

theorem toLpOr_add {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOr μ (fun x => f x + g x) = toLpOr μ f + toLpOr μ g := by
  have h1 : MemLp (fun x => f x + g x) 2 μ := hf.add hg
  rw [toLpOr_of_memLp h1, toLpOr_of_memLp hf, toLpOr_of_memLp hg]
  exact MemLp.toLp_add hf hg

theorem toLpOr_const_mul (c : ℂ) {f : α → ℂ} (hf : MemLp f 2 μ) :
    toLpOr μ (fun x => c * f x) = c • toLpOr μ f := by
  have h1 : MemLp (fun x => c * f x) 2 μ := hf.const_smul c
  rw [toLpOr_of_memLp h1, toLpOr_of_memLp hf]
  exact MemLp.toLp_const_smul c hf

theorem toLpOr_finset_sum {ι : Type*} (S : Finset ι) (c : ι → ℂ) (f : ι → α → ℂ)
    (hf : ∀ i ∈ S, MemLp (f i) 2 μ) :
    toLpOr μ (fun x => ∑ i ∈ S, c i * f i x) = ∑ i ∈ S, c i • toLpOr μ (f i) := by
  classical
  suffices H : MemLp (fun x => ∑ i ∈ S, c i * f i x) 2 μ ∧
      toLpOr μ (fun x => ∑ i ∈ S, c i * f i x) = ∑ i ∈ S, c i • toLpOr μ (f i) from H.2
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨MemLp.zero, toLpOr_zero⟩
  | insert a S ha ih =>
    have hfa : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a S)
    obtain ⟨ihm, ihe⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    refine ⟨(hfa.const_smul (c a)).add ihm, ?_⟩
    rw [toLpOr_add (f := fun x => c a * f a x) (hfa.const_smul (c a)) ihm,
      toLpOr_const_mul (c a) hfa, ihe]

theorem inner_toLpOr {f g : α → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪toLpOr μ f, toLpOr μ g⟫_ℂ = ∫ x, conj (f x) * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toLpOr hf, coeFn_toLpOr hg] with x hx1 hx2
  rw [hx1, hx2, RCLike.inner_apply']

theorem norm_toLpOr_sq {f : α → ℂ} (hf : MemLp f 2 μ) : ‖toLpOr μ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 := inner_toLpOr hf hf
  have h2 : (∫ x, conj (f x) * f x ∂μ) = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.conj_mul', Complex.ofReal_pow]
  rw [h2] at h1
  have h3 := @norm_sq_eq_re_inner ℂ _ _ _ _ (toLpOr μ f)
  rw [h3, h1]
  simp

theorem memLp_of_bound [IsFiniteMeasure μ] {f : α → ℂ} (hm : AEStronglyMeasurable f μ) {B : ℝ}
    (hB : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) : MemLp f 2 μ :=
  MemLp.of_bound hm B hB

end Basic

section Cauchy

/-- Cauchy estimate on a closed disc contained in a domain of holomorphy. -/
theorem norm_deriv_le_of_closedBall {g : ℂ → ℂ} {U : Set ℂ} (hg : DifferentiableOn ℂ g U)
    {z : ℂ} {R B : ℝ} (hR : 0 < R) (hsub : closedBall z R ⊆ U)
    (hB : ∀ w ∈ closedBall z R, ‖g w‖ ≤ B) : ‖deriv g z‖ ≤ B / R := by
  have hd : DiffContOnCl ℂ g (ball z R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball z hR.ne']
    exact hg.mono hsub
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hd
    (fun w hw => hB w (sphere_subset_closedBall hw))

/-- Second order Taylor bound from Cauchy estimates, uniform in terms of a sup bound. -/
theorem taylor_bound {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hg : DifferentiableOn ℂ g U)
    {s₀ : ℂ} {r B : ℝ} (hr : 0 < r) (hsub : closedBall s₀ (2 * r) ⊆ U)
    (hB : ∀ w ∈ closedBall s₀ (2 * r), ‖g w‖ ≤ B) {h : ℂ} (hh : ‖h‖ ≤ r / 2) :
    ‖g (s₀ + h) - g s₀ - h * deriv g s₀‖ ≤ 2 * B / r ^ 2 * ‖h‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB s₀ (mem_closedBall_self (by positivity)))
  have hg' : DifferentiableOn ℂ (deriv g) U := hg.deriv hU
  have h1 : ∀ z ∈ closedBall s₀ r, ‖deriv g z‖ ≤ B / r := by
    intro z hz
    rw [mem_closedBall] at hz
    have hsub' : closedBall z r ⊆ closedBall s₀ (2 * r) := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      linarith [dist_triangle w z s₀]
    exact norm_deriv_le_of_closedBall hg hr (hsub'.trans hsub) (fun w hw => hB w (hsub' hw))
  have h2 : ∀ z ∈ closedBall s₀ (r / 2), ‖deriv (deriv g) z‖ ≤ B / r / (r / 2) := by
    intro z hz
    rw [mem_closedBall] at hz
    have hsub' : closedBall z (r / 2) ⊆ closedBall s₀ r := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      linarith [dist_triangle w z s₀]
    have hsub'' : closedBall s₀ r ⊆ closedBall s₀ (2 * r) :=
      closedBall_subset_closedBall (by linarith)
    exact norm_deriv_le_of_closedBall hg' (by positivity) (hsub'.trans (hsub''.trans hsub))
      (fun w hw => h1 w (hsub' hw))
  have hsmall : closedBall s₀ (r / 2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have h3 : ∀ z ∈ closedBall s₀ ‖h‖, ‖deriv g z - deriv g s₀‖ ≤ B / r / (r / 2) * ‖h‖ := by
    intro z hz
    have hz' : z ∈ closedBall s₀ (r / 2) := closedBall_subset_closedBall hh hz
    have hm := Convex.norm_image_sub_le_of_norm_deriv_le (s := closedBall s₀ (r / 2))
      (fun x hx => hg'.differentiableAt (hU.mem_nhds (hsmall hx))) h2 (convex_closedBall _ _)
      (mem_closedBall_self (by positivity)) hz'
    refine hm.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← dist_eq_norm]
    exact hz
  have hhU : closedBall s₀ ‖h‖ ⊆ U := (closedBall_subset_closedBall hh).trans hsmall
  have hderφ : ∀ z ∈ closedBall s₀ ‖h‖,
      HasDerivAt (fun w => g w - w * deriv g s₀) (deriv g z - deriv g s₀) z := by
    intro z hz
    have hgz : HasDerivAt g (deriv g z) z := (hg.differentiableAt (hU.mem_nhds (hhU hz))).hasDerivAt
    have := hgz.sub ((hasDerivAt_id' z).mul_const (deriv g s₀))
    convert this using 1
    ring
  have h4 := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun w => g w - w * deriv g s₀)
    (s := closedBall s₀ ‖h‖) (C := B / r / (r / 2) * ‖h‖)
    (fun z hz => (hderφ z hz).differentiableAt)
    (fun z hz => by rw [(hderφ z hz).deriv]; exact h3 z hz) (convex_closedBall _ _)
    (mem_closedBall_self (norm_nonneg h)) (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  have he : g (s₀ + h) - g s₀ - h * deriv g s₀ =
      (g (s₀ + h) - (s₀ + h) * deriv g s₀) - (g s₀ - s₀ * deriv g s₀) := by ring
  rw [he]
  refine h4.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, div_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

end Cauchy

section Holo

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Pointwise holomorphic + locally uniformly bounded ⇒ holomorphic into L². -/
theorem differentiableOn_toLpOr [IsFiniteMeasure μ] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → α → ℂ}
    (hmeas : ∀ s ∈ U, AEStronglyMeasurable (f s) μ)
    (hhol : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun s => f s x) U)
    (hbdd : ∀ K ⊆ U, IsCompact K → ∃ B : ℝ, ∀ᵐ x ∂μ, ∀ s ∈ K, ‖f s x‖ ≤ B) :
    DifferentiableOn ℂ (fun s => toLpOr μ (f s)) U := by
  intro s₀ hs₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU s₀ hs₀
  set r : ℝ := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hsub : closedBall s₀ (2 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨B₀, hB₀⟩ := hbdd _ hsub (isCompact_closedBall _ _)
  set B : ℝ := max B₀ 0 with hB_def
  have hB0 : 0 ≤ B := le_max_right _ _
  have hgood : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun s => f s x) U ∧
      ∀ s ∈ closedBall s₀ (2 * r), ‖f s x‖ ≤ B := by
    filter_upwards [hhol, hB₀] with x hx1 hx2
    exact ⟨hx1, fun s hs => (hx2 s hs).trans (le_max_left _ _)⟩
  set F' : α → ℂ := fun x => deriv (fun s => f s x) s₀ with hF'_def
  -- measurability of the pointwise derivative
  have hF'meas : AEStronglyMeasurable F' μ := by
    set c : ℕ → ℂ := fun n => ((r * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ) with hc_def
    have hcpos : ∀ n : ℕ, 0 < r * (1 / ((n : ℝ) + 1)) := fun n => by positivity
    have hc0 : ∀ n, c n ≠ 0 := fun n => by
      simp only [hc_def, ne_eq, Complex.ofReal_eq_zero]
      exact (hcpos n).ne'
    have hcU : ∀ n, s₀ + c n ∈ U := by
      intro n
      apply hsub
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hc_def]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hcpos n)]
      have : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      nlinarith
    have hct : Tendsto c atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => hc0 n⟩
      have h1 : Tendsto (fun n : ℕ => r * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul r
        rwa [mul_zero] at this
      have h2 := (Complex.continuous_ofReal.tendsto 0).comp h1
      rw [Complex.ofReal_zero] at h2
      exact h2
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (c n)⁻¹ • (f (s₀ + c n) x - f s₀ x)) (fun n => ?_) ?_
    · exact ((hmeas _ (hcU n)).sub (hmeas _ hs₀)).const_smul (c n)⁻¹
    · filter_upwards [hhol] with x hx
      have hd : HasDerivAt (fun s => f s x) (F' x) s₀ :=
        (hx.differentiableAt (hU.mem_nhds hs₀)).hasDerivAt
      exact hd.tendsto_slope_zero.comp hct
  have hF'bd : ∀ᵐ x ∂μ, ‖F' x‖ ≤ B / r := by
    filter_upwards [hgood] with x hx
    have hsub' : closedBall s₀ r ⊆ closedBall s₀ (2 * r) :=
      closedBall_subset_closedBall (by linarith)
    exact norm_deriv_le_of_closedBall hx.1 hr (hsub'.trans hsub) (fun w hw => hx.2 w (hsub' hw))
  have hF'mem : MemLp F' 2 μ := MemLp.of_bound hF'meas _ hF'bd
  have hmemf : ∀ s ∈ closedBall s₀ (2 * r), MemLp (f s) 2 μ := by
    intro s hs
    refine MemLp.of_bound (hmeas s (hsub hs)) B ?_
    filter_upwards [hgood] with x hx
    exact hx.2 s hs
  have hD : HasDerivAt (fun s => toLpOr μ (f s)) (toLpOr μ F') s₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine IsBigO.trans_isLittleO (g := fun h : ℂ => h ^ 2) ?_ (isLittleO_pow_id (by norm_num))
    set M : ℝ := ((measureUnivNNReal μ ^ (2 : ℝ≥0∞).toReal⁻¹ : ℝ≥0) : ℝ) with hM_def
    have hM : 0 ≤ M := NNReal.coe_nonneg _
    refine IsBigO.of_bound (M * (2 * B / r ^ 2)) ?_
    have hev : ∀ᶠ h : ℂ in 𝓝 0, ‖h‖ ≤ r / 2 := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (by positivity : 0 < r / 2)] with h hh
      rwa [mem_closedBall_zero_iff] at hh
    filter_upwards [hev] with h hh
    have hs1 : s₀ + h ∈ closedBall s₀ (2 * r) := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      linarith
    have hmem1 : MemLp (f (s₀ + h)) 2 μ := hmemf _ hs1
    have hmem0 : MemLp (f s₀) 2 μ := hmemf _ (mem_closedBall_self (by positivity))
    show ‖toLpOr μ (f (s₀ + h)) - toLpOr μ (f s₀) - h • toLpOr μ F'‖ ≤ M * (2 * B / r ^ 2) * ‖h ^ 2‖
    rw [toLpOr_of_memLp hmem1, toLpOr_of_memLp hmem0, toLpOr_of_memLp hF'mem,
      ← MemLp.toLp_sub hmem1 hmem0, ← MemLp.toLp_const_smul h hF'mem,
      ← MemLp.toLp_sub (hmem1.sub hmem0) (hF'mem.const_smul h)]
    have hC : 0 ≤ 2 * B / r ^ 2 * ‖h‖ ^ 2 := by positivity
    refine (Lp.norm_le_of_ae_bound hC ?_).trans (le_of_eq ?_)
    · filter_upwards [MemLp.coeFn_toLp ((hmem1.sub hmem0).sub (hF'mem.const_smul h)), hgood]
        with x hx1 hx2
      rw [hx1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      exact taylor_bound hU hx2.1 hr hsub hx2.2 hh
    · rw [norm_pow, hM_def, NNReal.coe_rpow]
      ring
  exact hD.differentiableAt.differentiableWithinAt

/-- Holomorphy of a sesquilinear pairing whose first argument is antiholomorphic. -/
theorem differentiableAt_inner_conj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {V W : ℂ → E} {s : ℂ} (hV : DifferentiableAt ℂ V (conj s)) (hW : DifferentiableAt ℂ W s) :
    DifferentiableAt ℂ (fun s => ⟪V (conj s), W s⟫_ℂ) s := by
  set v' : E := deriv V (conj s)
  set w' : E := deriv W s
  have hVd : HasDerivAt V v' (conj s) := hV.hasDerivAt
  have hWd : HasDerivAt W w' s := hW.hasDerivAt
  -- real derivative of `s ↦ V (conj s)`
  have hA : HasFDerivAt (fun t : ℂ => V (conj t))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v').restrictScalars ℝ).comp
        (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap) s := by
    have h1 := (hVd.hasFDerivAt.restrictScalars ℝ)
    have h2 : HasFDerivAt (fun t : ℂ => conj t) (conjCLE : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap s :=
      (conjCLE : ℂ ≃L[ℝ] ℂ).hasFDerivAt
    exact h1.comp s h2
  have hB : HasFDerivAt W ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) w').restrictScalars ℝ) s :=
    hWd.hasFDerivAt.restrictScalars ℝ
  have hI := HasFDerivAt.inner ℂ hA hB
  refine (hasFDerivAt_of_restrictScalars ℝ hI
    (f' := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (⟪V (conj s), w'⟫_ℂ + ⟪v', W s⟫_ℂ))
    ?_).differentiableAt
  ext1 h
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, ContinuousLinearMap.coe_comp, Function.comp_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, inner_smul_right, inner_smul_left, smul_eq_mul]
  simp only [Complex.conj_conj, mul_add]

end Holo

end DISoft.SR
