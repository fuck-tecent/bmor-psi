import Mathlib

/-!
# Abstract resolvent of a bounded operator 0 <= T <= b (Section 6 of gap_and_operator.md)

Setting: `H` a complex Hilbert space, `T : H →L[ℂ] H` self-adjoint with
`0 <= re ⟪T x, x⟫ <= b ‖x‖^2`, `0 < b`. Put `κ = 1/b - 1` (κ = 1/4 for b = 4/5).
Think of `T = (Δ + 1)⁻¹`. For `z` in `slit κ = ℂ \ [κ, ∞)` we define the resolvent
`res T z = T * (1 - (z + 1) • T)⁻¹` and prove:

1. `isUnit_S`: `1 - (z + 1) • T` is invertible.
2. `norm_res_le`: `‖res T z‖ <= 1 / slitDist κ z` (explicit distance to `[κ, ∞)`).
3. `res_mul_S`, `S_mul_res`, `res_eq_T_add`, `res_apply_eq`, `eq_res_of_S`,
   `inverse_S_eq`, `res_sub_res` (resolvent identity).
4. `differentiableOn_res`, `differentiableOn_inner_res`.
5. `norm_integral_inner_res_le` (and the conjugate variant `norm_integral_inner_res_le'`).

Convention: Mathlib's inner product is conjugate-linear in the FIRST slot, so the holomorphic
matrix coefficient is `z ↦ ⟪v, res T z u⟫_ℂ`, while `z ↦ ⟪res T z u, v⟫_ℂ` is antiholomorphic.
-/

namespace DISoft

open scoped InnerProductSpace ComplexConjugate
open Complex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ## The slit domain and the explicit distance -/

/-- `ℂ` minus the real half-line `[κ, ∞)`. -/
def slit (κ : ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re < κ}

lemma mem_slit_iff {κ : ℝ} {z : ℂ} : z ∈ slit κ ↔ ∀ μ : ℝ, κ ≤ μ → z ≠ (μ : ℂ) := by
  constructor
  · rintro (h | h) μ hμ rfl
    · simp at h
    · simp at h; linarith
  · intro h
    by_contra h'
    simp only [slit, Set.mem_ofPred_eq, not_or, not_not, not_lt] at h'
    exact h z.re h'.2 (Complex.ext (by simp) (by simp [h'.1]))

lemma slit_eq_compl (κ : ℝ) : slit κ = ((↑) '' Set.Ici κ : Set ℂ)ᶜ := by
  ext z
  rw [mem_slit_iff]
  simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_Ici, not_exists, not_and]
  exact ⟨fun h μ hμ he => h μ hμ he.symm, fun h μ hμ he => h μ hμ he.symm⟩

lemma isOpen_slit (κ : ℝ) : IsOpen (slit κ) :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re continuous_const)

/-- Explicit distance from `z` to the half-line `[κ, ∞)`. -/
noncomputable def slitDist (κ : ℝ) (z : ℂ) : ℝ := if κ ≤ z.re then |z.im| else ‖z - κ‖

lemma slitDist_le {κ μ : ℝ} (hμ : κ ≤ μ) (z : ℂ) : slitDist κ z ≤ ‖(μ : ℂ) - z‖ := by
  unfold slitDist
  split_ifs with h
  · calc |z.im| = |((μ : ℂ) - z).im| := by simp [abs_neg]
      _ ≤ ‖(μ : ℂ) - z‖ := Complex.abs_im_le_norm _
  · push Not at h
    rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]
    nlinarith

lemma slitDist_pos {κ : ℝ} {z : ℂ} (hz : z ∈ slit κ) : 0 < slitDist κ z := by
  unfold slitDist
  split_ifs with h
  · rcases hz with h' | h'
    · exact abs_pos.mpr h'
    · linarith
  · apply norm_pos_iff.mpr
    intro h0
    rw [sub_eq_zero] at h0
    apply h
    rw [h0]
    simp

/-- The explicit distance equals the metric distance to the half-line `[κ, ∞)`. -/
lemma slitDist_eq_infDist (κ : ℝ) (z : ℂ) :
    slitDist κ z = Metric.infDist z ((↑) '' Set.Ici κ : Set ℂ) := by
  apply le_antisymm
  · rw [Metric.le_infDist (Set.Nonempty.image _ Set.nonempty_Ici)]
    rintro _ ⟨μ, hμ, rfl⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact slitDist_le hμ z
  · unfold slitDist
    split_ifs with h
    · calc Metric.infDist z ((↑) '' Set.Ici κ : Set ℂ) ≤ dist z (z.re : ℂ) :=
            Metric.infDist_le_dist_of_mem ⟨z.re, h, rfl⟩
        _ = |z.im| := by
            have e : z - (z.re : ℂ) = (z.im : ℂ) * I := by
              apply Complex.ext <;> simp
            rw [dist_eq_norm, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs]
    · calc Metric.infDist z ((↑) '' Set.Ici κ : Set ℂ) ≤ dist z (κ : ℂ) :=
            Metric.infDist_le_dist_of_mem ⟨κ, le_refl κ, rfl⟩
        _ = ‖z - κ‖ := dist_eq_norm _ _

/-! ## Spectrum of `T` -/

lemma re_inner_ofReal_smul_self (r : ℝ) (x : H) :
    (⟪(r : ℂ) • x, x⟫_ℂ).re = r * ‖x‖ ^ 2 := by
  rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  congr 1
  exact inner_self_eq_norm_sq (𝕜 := ℂ) x

lemma isUnit_of_re_inner_ge (A : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, c * ‖x‖ ^ 2 ≤ (⟪A x, x⟫_ℂ).re) : IsUnit A := by
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A (c := ⟨c, hc.le⟩) hc
    fun x => ?_
  calc ‖x‖ ^ 2 * ((⟨c, hc.le⟩ : NNReal) : ℝ) = c * ‖x‖ ^ 2 := by simp [mul_comm]
    _ ≤ (⟪A x, x⟫_ℂ).re := h x
    _ ≤ ‖⟪A x, x⟫_ℂ‖ := Complex.re_le_norm _

/-- Proposition 6.1: the spectrum of `T` lies in `[0, b]`. -/
lemma spectrum_props {T : H →L[ℂ] H} {b : ℝ} (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    {z : ℂ} (hz : z ∈ spectrum ℂ T) : ∃ r : ℝ, z = r ∧ 0 ≤ r ∧ r ≤ b := by
  have hzr : z = (z.re : ℂ) := hT.mem_spectrum_eq_re hz
  rw [spectrum.mem_iff] at hz
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, z = r := ⟨z.re, hzr⟩
  have key : ∀ x, (⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) - T) x, x⟫_ℂ).re
      = r * ‖x‖ ^ 2 - (⟪T x, x⟫_ℂ).re := by
    intro x
    rw [Algebra.algebraMap_eq_smul_one, sub_apply,
      smul_apply, one_apply_eq_self, inner_sub_left,
      Complex.sub_re, re_inner_ofReal_smul_self]
  refine ⟨r, rfl, ?_, ?_⟩
  · by_contra hneg
    push Not at hneg
    apply hz
    have hu : IsUnit (-(algebraMap ℂ (H →L[ℂ] H) (r : ℂ) - T)) := by
      refine isUnit_of_re_inner_ge _ (c := -r) (by linarith) fun x => ?_
      rw [neg_apply, inner_neg_left, Complex.neg_re, key]
      nlinarith [hpos x, sq_nonneg ‖x‖]
    simpa using hu.neg
  · by_contra hgt
    push Not at hgt
    apply hz
    refine isUnit_of_re_inner_ge _ (c := r - b) (by linarith) fun x => ?_
    rw [key]
    nlinarith [hle x, sq_nonneg ‖x‖]

/-! ## The scalar resolvent function -/

/-- `rf z x = x / (1 - (z + 1) x)`; on the spectrum `R(z) = rf z (T)`. -/
noncomputable def rf (z x : ℂ) : ℂ := x / (1 - (z + 1) * x)

/-- The resolvent `R(z) = T (1 - (z+1) T)⁻¹` of `Δ = T⁻¹ - 1`. -/
noncomputable def res (T : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  T * Ring.inverse (1 - (z + 1) • T)

lemma denom_ne_zero {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) {r : ℝ}
    (hr0 : 0 ≤ r) (hrb : r ≤ b) : 1 - (z + 1) * (r : ℂ) ≠ 0 := by
  intro h
  have h1 : (z + 1) * (r : ℂ) = 1 := by linear_combination -h
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
    zero_add] at hre him
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hre
  have hzim : z.im = 0 := by
    rcases mul_eq_zero.mp him with h2 | h2
    · exact h2
    · exact absurd h2 hr
  have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
  have e : z.re + 1 = 1 / r := by
    field_simp
    linarith
  have : 1 / b ≤ 1 / r := one_div_le_one_div_of_le hrpos hrb
  rcases hz with h2 | h2
  · exact h2 hzim
  · linarith

lemma rf_ofReal_eq {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    rf z r = 1 / (((1 / r - 1 : ℝ) : ℂ) - z) := by
  unfold rf
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  rw [show (((1 / r - 1 : ℝ) : ℂ) - z) = (1 - (z + 1) * r) / r by
    push_cast
    field_simp
    ring, one_div_div]

section Ops

variable {T : H →L[ℂ] H} {b : ℝ}

lemma continuousOn_rf (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    ContinuousOn (rf z) (spectrum ℂ T) := by
  have h1 : ContinuousOn (fun x : ℂ => x) (spectrum ℂ T) := continuousOn_id
  have h2 : ContinuousOn (fun x : ℂ => 1 - (z + 1) * x) (spectrum ℂ T) := by fun_prop
  have h3 : ∀ x ∈ spectrum ℂ T, 1 - (z + 1) * x ≠ 0 := by
    intro x hx
    obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
    exact denom_ne_zero hb hz hr0 hrb
  exact h1.div h2 h3

lemma S_eq_cfc (hT : IsSelfAdjoint T) (z : ℂ) :
    (1 - (z + 1) • T) = cfc (fun x : ℂ => 1 - (z + 1) * x) T := by
  have := hT.isStarNormal
  rw [cfc_sub (fun _ => (1 : ℂ)) (fun x => (z + 1) * x) T, cfc_const_mul_id (z + 1) T, cfc_const_one ℂ T]

/-- Item 1 (Proposition 6.2): `1 - (z+1) T` is invertible for `z ∉ [κ, ∞)`. -/
theorem isUnit_S (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    IsUnit (1 - (z + 1) • T) := by
  have := hT.isStarNormal
  rw [S_eq_cfc hT, isUnit_cfc_iff (fun x : ℂ => 1 - (z + 1) * x) T]
  intro x hx
  obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
  exact denom_ne_zero hb hz hr0 hrb

lemma res_eq_cfc (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    res T z = cfc (rf z) T := by
  have := hT.isStarNormal
  have hU := isUnit_S hT hpos hle hb hz
  have hc := continuousOn_rf hT hpos hle hb hz
  have h1 : cfc (rf z) T * (1 - (z + 1) • T) = T := by
    rw [S_eq_cfc hT z, ← cfc_mul (rf z) (fun x => 1 - (z + 1) * x) T hc]
    conv_rhs => rw [← cfc_id' ℂ T]
    apply cfc_congr
    intro x hx
    obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
    have hne := denom_ne_zero hb hz hr0 hrb
    simp only [rf]
    exact div_mul_cancel₀ _ hne
  calc res T z = cfc (rf z) T * (1 - (z + 1) • T) * Ring.inverse (1 - (z + 1) • T) := by
        rw [h1]; rfl
    _ = cfc (rf z) T := Ring.mul_inverse_cancel_right _ _ hU

/-- Item 2 (Proposition 6.3): `‖R(z)‖ <= 1 / dist(z, [κ, ∞))`. -/
theorem norm_res_le (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    ‖res T z‖ ≤ 1 / slitDist (1 / b - 1) z := by
  have := hT.isStarNormal
  rw [res_eq_cfc hT hpos hle hb hz]
  have hd := slitDist_pos hz
  refine norm_cfc_le (by positivity) fun x hx => ?_
  obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
  rcases eq_or_lt_of_le hr0 with h0 | hrpos
  · rw [← h0]
    simp only [rf, Complex.ofReal_zero, zero_div, norm_zero]
    positivity
  · rw [rf_ofReal_eq hrpos.ne', norm_div, norm_one]
    have hμ : 1 / b - 1 ≤ 1 / r - 1 := by
      have := one_div_le_one_div_of_le hrpos hrb
      linarith
    exact one_div_le_one_div_of_le hd (slitDist_le hμ z)

/-! ## Item 3: algebraic identities -/

lemma S_comm (z : ℂ) : (1 - (z + 1) • T) * T = T * (1 - (z + 1) • T) := by
  rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]

/-- `R(z) (1 - (z+1) T) = T`. -/
theorem res_mul_S (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    res T z * (1 - (z + 1) • T) = T :=
  Ring.inverse_mul_cancel_right _ _ (isUnit_S hT hpos hle hb hz)

/-- `(1 - (z+1) T) R(z) = T`. -/
theorem S_mul_res (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    (1 - (z + 1) • T) * res T z = T := by
  unfold res
  rw [← mul_assoc, S_comm, Ring.mul_inverse_cancel_right _ _ (isUnit_S hT hpos hle hb hz)]

/-- `R(z) = T + (z+1) T R(z)`, i.e. `R(z) = T (1 + (z+1) R(z))`. -/
theorem res_eq_T_add (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    res T z = T + (z + 1) • (T * res T z) := by
  have h := S_mul_res hT hpos hle hb hz
  rw [sub_mul, one_mul, smul_mul_assoc] at h
  calc res T z = (res T z - (z + 1) • (T * res T z)) + (z + 1) • (T * res T z) := by abel
    _ = T + (z + 1) • (T * res T z) := by rw [h]

/-- With `h := R(z) w`: `h = T (w + (z+1) h)`. -/
theorem res_apply_eq (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) (w : H) :
    res T z w = T (w + (z + 1) • res T z w) := by
  conv_lhs => rw [res_eq_T_add hT hpos hle hb hz]
  rw [map_add, map_smul]
  rfl

/-- `(1 - (z+1) T)⁻¹ = 1 + (z+1) R(z)` (used in Proposition 6.3: `w = u + (z+1) f`). -/
theorem inverse_S_eq (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) :
    Ring.inverse (1 - (z + 1) • T) = 1 + (z + 1) • res T z := by
  have hU := isUnit_S hT hpos hle hb hz
  have h : (1 - (z + 1) • T) * (1 + (z + 1) • res T z) = 1 := by
    rw [mul_add, mul_one, mul_smul_comm, S_mul_res hT hpos hle hb hz]
    abel
  calc Ring.inverse (1 - (z + 1) • T)
      = Ring.inverse (1 - (z + 1) • T) * ((1 - (z + 1) • T) * (1 + (z + 1) • res T z)) := by
        rw [h, mul_one]
    _ = 1 + (z + 1) • res T z := Ring.inverse_mul_cancel_left _ _ hU

/-- Corollary 6.5 form: if `(1 - (z+1) T) p = T q` then `p = R(z) q`. -/
theorem eq_res_of_S (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z : ℂ} (hz : z ∈ slit (1 / b - 1)) {p q : H}
    (h : (1 - (z + 1) • T) p = T q) : p = res T z q := by
  have hU := isUnit_S hT hpos hle hb hz
  set S := (1 - (z + 1) • T) with hS
  have hc : Ring.inverse S * T = T * Ring.inverse S := by
    calc Ring.inverse S * T = Ring.inverse S * T * (S * Ring.inverse S) := by
          rw [Ring.mul_inverse_cancel _ hU, mul_one]
      _ = Ring.inverse S * (S * T) * Ring.inverse S := by
          rw [hS, S_comm]; noncomm_ring
      _ = T * Ring.inverse S := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hU, one_mul]
  calc p = (Ring.inverse S * S) p := by rw [Ring.inverse_mul_cancel _ hU]; rfl
    _ = (Ring.inverse S * T) q := by
        show Ring.inverse S (S p) = Ring.inverse S (T q)
        rw [h]
    _ = res T z q := by rw [hc]; rfl

/-- Resolvent identity `R(z) - R(w) = (z - w) R(z) R(w)`. -/
theorem res_sub_res (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {z w : ℂ} (hz : z ∈ slit (1 / b - 1)) (hw : w ∈ slit (1 / b - 1)) :
    res T z - res T w = (z - w) • (res T z * res T w) := by
  have := hT.isStarNormal
  have hcz := continuousOn_rf hT hpos hle hb hz
  have hcw := continuousOn_rf hT hpos hle hb hw
  rw [res_eq_cfc hT hpos hle hb hz, res_eq_cfc hT hpos hle hb hw,
    ← cfc_mul (rf z) (rf w) T hcz hcw,
    ← cfc_const_mul (z - w) (fun x => rf z x * rf w x) T (hcz.mul hcw),
    ← cfc_sub (rf z) (rf w) T hcz hcw]
  apply cfc_congr
  intro x hx
  obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
  have hnz := denom_ne_zero hb hz hr0 hrb
  have hnw := denom_ne_zero hb hw hr0 hrb
  simp only [rf]
  rw [div_sub_div _ _ hnz hnw, eq_comm, mul_comm (z - w), div_mul_div_comm, div_mul_eq_mul_div]
  congr 1
  ring

/-! ## Item 4: analyticity -/

/-- Item 4 (Proposition 6.4): `z ↦ R(z)` is holomorphic on `ℂ \ [κ, ∞)`. -/
theorem differentiableOn_res (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) : DifferentiableOn ℂ (res T) (slit (1 / b - 1)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have hS : DifferentiableAt ℂ (fun w : ℂ => (1 : H →L[ℂ] H) - (w + 1) • T) z := by fun_prop
  exact (hS.inverse (isUnit_S hT hpos hle hb hz)).const_mul T

/-- The (holomorphic) matrix coefficients `z ↦ ⟪v, R(z) u⟫`. -/
theorem differentiableOn_inner_res (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) (u v : H) :
    DifferentiableOn ℂ (fun z => ⟪v, res T z u⟫_ℂ) (slit (1 / b - 1)) := by
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)
  have := L.differentiable.comp_differentiableOn (differentiableOn_res hT hpos hle hb)
  exact this

/-! ## Item 5: integrated bound -/

/-- Item 5: integrated resolvent bound, holomorphic matrix coefficient. -/
theorem norm_integral_inner_res_le (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {γ : ℝ → ℂ} (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ slit (1 / b - 1))
    {a c : ℝ} (hac : a ≤ c) {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ μ : ℝ, 1 / b - 1 ≤ μ → ∫ t in a..c, ‖g t‖ / ‖(μ : ℂ) - γ t‖ ≤ K) (u v : H) :
    ‖∫ t in a..c, g t * ⟪v, res T (γ t) u⟫_ℂ‖ ≤ K * ‖u‖ * ‖v‖ := by
  have := hT.isStarNormal
  have hRc : Continuous fun t => res T (γ t) :=
    (differentiableOn_res hT hpos hle hb).continuousOn.comp_continuous hγ hγU
  have hF : Continuous fun t => g t • res T (γ t) := hg.smul hRc
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H u)
  have hL : ∀ A : H →L[ℂ] H, L A = ⟪v, A u⟫_ℂ := fun A => rfl
  have step1 : ∫ t in a..c, g t * ⟪v, res T (γ t) u⟫_ℂ
      = L (∫ t in a..c, g t • res T (γ t)) := by
    rw [← L.intervalIntegral_comp_comm (hF.intervalIntegrable a c)]
    congr 1
    funext t
    rw [hL, smul_apply, inner_smul_right]
  -- the two-variable integrand
  let f : ℝ → ℂ → ℂ := fun t x => g t * rf (γ t) x
  have hfc : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ spectrum ℂ T) := by
    have hu : Function.uncurry f = fun p : ℝ × ℂ => g p.1 * (p.2 / (1 - (γ p.1 + 1) * p.2)) :=
      rfl
    rw [hu]
    have hA : ContinuousOn (fun p : ℝ × ℂ => g p.1) (Set.univ ×ˢ spectrum ℂ T) :=
      (hg.comp continuous_fst).continuousOn
    have hB : ContinuousOn (fun p : ℝ × ℂ => p.2) (Set.univ ×ˢ spectrum ℂ T) :=
      continuous_snd.continuousOn
    have hC : ContinuousOn (fun p : ℝ × ℂ => 1 - (γ p.1 + 1) * p.2)
        (Set.univ ×ˢ spectrum ℂ T) :=
      (continuous_const.sub (((hγ.comp continuous_fst).add continuous_const).mul
        continuous_snd)).continuousOn
    have hD : ∀ p ∈ Set.univ ×ˢ spectrum ℂ T, 1 - (γ p.1 + 1) * p.2 ≠ 0 := by
      rintro ⟨t, x⟩ ⟨-, hx⟩
      obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
      exact denom_ne_zero hb (hγU t) hr0 hrb
    exact hA.mul (hB.div hC hD)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := c)).prod (spectrum.isCompact T)
    |>.exists_bound_of_continuousOn (hfc.mono (Set.prod_mono (Set.subset_univ _) le_rfl))
  have hcf : ∀ t, ContinuousOn (rf (γ t)) (spectrum ℂ T) := fun t =>
    continuousOn_rf hT hpos hle hb (hγU t)
  have step2 : ∫ t in a..c, g t • res T (γ t) = cfc (fun x => ∫ t in a..c, f t x) T := by
    rw [intervalIntegral.integral_of_le hac]
    simp_rw [intervalIntegral.integral_of_le hac]
    have e : ∀ t, g t • res T (γ t) = cfc (f t) T := by
      intro t
      rw [res_eq_cfc hT hpos hle hb (hγU t), ← cfc_const_mul (g t) (rf (γ t)) T (hcf t)]
    simp_rw [e]
    refine (cfc_setIntegral measurableSet_Ioc f (fun _ => M) T ?_ ?_ ?_).symm
    · exact hfc.mono (Set.prod_mono (Set.subset_univ _) le_rfl)
    · refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun t ht x hx => ?_
      exact hM (t, x) ⟨Set.Ioc_subset_Icc_self ht, hx⟩
    · exact MeasureTheory.hasFiniteIntegral_const M
  have hK0 : 0 ≤ K := le_trans
    (intervalIntegral.integral_nonneg hac (fun t _ => by positivity)) (hK _ le_rfl)
  have hnorm : ‖cfc (fun x => ∫ t in a..c, f t x) T‖ ≤ K := by
    refine norm_cfc_le hK0 fun x hx => ?_
    obtain ⟨r, rfl, hr0, hrb⟩ := spectrum_props hT hpos hle hx
    rcases eq_or_lt_of_le hr0 with h0 | hrpos
    · rw [← h0]
      simp only [f, rf, Complex.ofReal_zero, zero_div, mul_zero, intervalIntegral.integral_zero,
        norm_zero]
      exact hK0
    · have hμ : 1 / b - 1 ≤ 1 / r - 1 := by
        have := one_div_le_one_div_of_le hrpos hrb
        linarith
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm hac) (le_trans ?_ (hK _ hμ))
      apply le_of_eq
      congr 1
      funext t
      simp only [f]
      rw [rf_ofReal_eq hrpos.ne', norm_mul, norm_div, norm_one, mul_one_div]
  rw [step1, step2, hL]
  calc ‖⟪v, (cfc (fun x => ∫ t in a..c, f t x) T) u⟫_ℂ‖
      ≤ ‖v‖ * ‖(cfc (fun x => ∫ t in a..c, f t x) T) u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖cfc (fun x => ∫ t in a..c, f t x) T‖ * ‖u‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖v‖ * (K * ‖u‖) := by gcongr
    _ = K * ‖u‖ * ‖v‖ := by ring

/-- Item 5, variant with the inner product in the order `⟪R(γ t) u, v⟫` (antiholomorphic in `z`). -/
theorem norm_integral_inner_res_le' (hT : IsSelfAdjoint T)
    (hpos : ∀ x, 0 ≤ (⟪T x, x⟫_ℂ).re) (hle : ∀ x, (⟪T x, x⟫_ℂ).re ≤ b * ‖x‖ ^ 2)
    (hb : 0 < b) {γ : ℝ → ℂ} (hγ : Continuous γ) (hγU : ∀ t, γ t ∈ slit (1 / b - 1))
    {a c : ℝ} (hac : a ≤ c) {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ}
    (hK : ∀ μ : ℝ, 1 / b - 1 ≤ μ → ∫ t in a..c, ‖g t‖ / ‖(μ : ℂ) - γ t‖ ≤ K) (u v : H) :
    ‖∫ t in a..c, g t * ⟪res T (γ t) u, v⟫_ℂ‖ ≤ K * ‖u‖ * ‖v‖ := by
  have e : (fun t => g t * ⟪res T (γ t) u, v⟫_ℂ)
      = fun t => conj (conj (g t) * ⟪v, res T (γ t) u⟫_ℂ) := by
    funext t
    rw [map_mul, Complex.conj_conj, inner_conj_symm]
  rw [e, intervalIntegral.intervalIntegral_conj, Complex.norm_conj]
  refine norm_integral_inner_res_le hT hpos hle hb hγ hγU hac
    (Complex.continuous_conj.comp hg) (fun μ hμ => ?_) u v
  simpa only [Function.comp_apply, Complex.norm_conj] using hK μ hμ

end Ops

end DISoft
