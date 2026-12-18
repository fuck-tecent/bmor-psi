import Mathlib

namespace Conjectures.Cuts.RefuteSI13V2

noncomputable def e (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

lemma e_zero : e 0 = 1 := by
  simp [e]

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma e_sub (x y : ℝ) : e (x - y) = e x / e y := by
  simp only [e, Complex.ofReal_sub, mul_sub, Complex.exp_sub]

lemma e_neg (x : ℝ) : e (-x) = (e x)⁻¹ := by
  simp only [e, Complex.ofReal_neg, mul_neg, Complex.exp_neg]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  simp [e]

lemma e_two_pi_mul_int (n : ℤ) : e (2 * Real.pi * n) = 1 := by
  unfold e
  have h : Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma e_two_pi_mul_nat (n : ℕ) : e (2 * Real.pi * n) = 1 := by
  simpa using e_two_pi_mul_int (n : ℤ)

lemma e_re (x : ℝ) : (e x).re = Real.cos x := by
  have h : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  simp [e, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma e_im (x : ℝ) : (e x).im = Real.sin x := by
  have h : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  simp [e, h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma norm_e_sub_one_eq (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (x / 2)| := by
  have hre : (e x - 1).re = Real.cos x - 1 := by simp [e_re]
  have him : (e x - 1).im = Real.sin x := by simp [e_im]
  have hsq : ‖e x - 1‖ ^ 2 = (2 * Real.sin (x / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hc : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at this
      have hcs := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    have hs : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
      have := Real.sin_two_mul (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at this
      exact this
    have hcs := Real.sin_sq_add_cos_sq (x / 2)
    rw [hc, hs]
    nlinarith
  have hnn1 : 0 ≤ 2 * |Real.sin (x / 2)| := by positivity
  have hnn2 : 0 ≤ ‖e x - 1‖ := norm_nonneg _
  have hsq2 : (2 * |Real.sin (x / 2)|) ^ 2 = ‖e x - 1‖ ^ 2 := by
    rw [hsq]
    ring_nf
    rw [sq_abs]
  nlinarith [sq_nonneg (2 * |Real.sin (x / 2)| - ‖e x - 1‖)]

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ |x| := by
  rw [norm_e_sub_one_eq]
  have h1 : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have h2 : |x / 2| = |x| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

lemma norm_e_sub_e_le (x y : ℝ) : ‖e x - e y‖ ≤ |x - y| := by
  have h : e x - e y = e y * (e (x - y) - 1) := by
    rw [mul_sub, mul_one, ← e_add, add_sub_cancel]
  rw [h, norm_mul, norm_e, one_mul]
  exact norm_e_sub_one_le (x - y)

lemma e_arg_eq_div_norm {z : ℂ} (hz : z ≠ 0) : e (Complex.arg z) = z / (‖z‖ : ℂ) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  have hnorm : (‖z‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr hz
  rw [eq_div_iff hnorm]
  simpa [e, mul_comm] using h

lemma abs_arg_e_le_two_mul_norm {x : ℝ} : |Complex.arg (e x)| ≤ 2 * ‖e x - 1‖ := by
  let θ : ℝ := Complex.arg (e x)
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc (e x)
  have hθ_e : e θ = e x := by
    have hz : e x ≠ 0 := Complex.exp_ne_zero _
    have h1 := e_arg_eq_div_norm hz
    rw [norm_e, Complex.ofReal_one, div_one] at h1
    exact h1
  have hsin : 2 * |Real.sin (θ / 2)| = ‖e x - 1‖ := by
    rw [← hθ_e, norm_e_sub_one_eq]
  have hhalf_abs : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_le]
    constructor <;> linarith [hθ_mem.1, hθ_mem.2]
  have hjordan : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := by
    have hpos : 0 ≤ |θ / 2| := abs_nonneg _
    have h1 := Real.mul_le_sin hpos hhalf_abs
    rcases le_total 0 (θ / 2) with hnn | hnp
    · rw [abs_of_nonneg hnn] at h1 ⊢
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [hθ_mem.2]))]
      exact h1
    · rw [abs_of_nonpos hnp] at h1 ⊢
      have hsin_eq : Real.sin (-(θ / 2)) = -Real.sin (θ / 2) := Real.sin_neg (θ / 2)
      have hneg_nn : 0 ≤ -(θ / 2) := neg_nonneg.mpr hnp
      have hsin_nn : 0 ≤ Real.sin (-(θ / 2)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn (by linarith [hθ_mem.1])
      rw [abs_of_nonpos (by linarith)]
      linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hhalf_eq : |θ / 2| = |θ| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hhalf_eq] at hjordan
  have hstep : |θ| ≤ (Real.pi / 2) * ‖e x - 1‖ := by
    have h1 : (2 / Real.pi) * |θ| ≤ ‖e x - 1‖ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have h3 : (Real.pi / 2) * ((2 / Real.pi) * |θ|) = |θ| := by field_simp
    linarith
  have h4 : (Real.pi / 2) * ‖e x - 1‖ ≤ 2 * ‖e x - 1‖ := by
    nlinarith [norm_nonneg (e x - 1)]
  exact le_trans hstep h4

-- Smooth unimodal window w0 on [0, 1]
noncomputable def w0 (x : ℝ) : ℝ :=
  Real.exp 4 * expNegInvGlue x * expNegInvGlue (1 - x)

lemma w0_smooth (order : ℕ) : ContDiff ℝ order w0 := by
  unfold w0
  have h1 : ContDiff ℝ order expNegInvGlue :=
    expNegInvGlue.contDiff
  have h2 : ContDiff ℝ order (fun x : ℝ => expNegInvGlue (1 - x)) :=
    h1.comp (contDiff_const.sub contDiff_id)
  exact (contDiff_const.mul h1).mul h2

lemma w0_eq_exp {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    w0 x = Real.exp (4 - 1 / (x * (1 - x))) := by
  unfold w0
  have hx1 : 0 < x := hx.1
  have hx2 : 0 < 1 - x := sub_pos.mpr hx.2
  have h1 : expNegInvGlue x = Real.exp (-x⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hx1]
  have h2 : expNegInvGlue (1 - x) = Real.exp (-(1 - x)⁻¹) := by
    simp [expNegInvGlue, not_le.mpr hx2]
  rw [h1, h2, ← Real.exp_add, ← Real.exp_add]
  congr 1
  have hne1 : x ≠ 0 := ne_of_gt hx1
  have hne2 : 1 - x ≠ 0 := ne_of_gt hx2
  field_simp
  ring

lemma w0_half : w0 (1 / 2) = 1 := by
  rw [w0_eq_exp ⟨by norm_num, by norm_num⟩]
  norm_num

lemma w0_pos_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < w0 x := by
  rw [w0_eq_exp hx]
  exact Real.exp_pos _

lemma w0_zero_outside {x : ℝ} (hx : x ∉ Set.Ioo (0 : ℝ) 1) : w0 x = 0 := by
  unfold w0
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hle | hge
  · rw [expNegInvGlue.zero_of_nonpos hle]; ring
  · rw [expNegInvGlue.zero_of_nonpos (x := 1 - x) (by linarith)]; ring

lemma w0_nonneg (x : ℝ) : 0 ≤ w0 x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · exact le_of_lt (w0_pos_Ioo hx)
  · rw [w0_zero_outside hx]

lemma w0_symm (x : ℝ) : w0 (1 - x) = w0 x := by
  unfold w0
  have h : 1 - (1 - x) = x := by ring
  rw [h]
  ring

lemma w0_strictMonoOn : StrictMonoOn w0 (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  by_cases hx0 : x = 0
  · subst hx0
    rw [w0_zero_outside (by simp)]
    exact w0_pos_Ioo ⟨hxy, lt_of_le_of_lt hy.2 (by norm_num)⟩
  · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hx_oo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, lt_of_le_of_lt hx.2 (by norm_num)⟩
    have hy_oo : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hx_pos hxy, lt_of_le_of_lt hy.2 (by norm_num)⟩
    rw [w0_eq_exp hx_oo, w0_eq_exp hy_oo]
    apply Real.exp_lt_exp.mpr
    have hprod : x * (1 - x) < y * (1 - y) := by
      have h1 : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
      have h2 : 0 < y - x := sub_pos.mpr hxy
      have h3 : 0 < 1 - x - y := by linarith [hx.2, hy.2]
      linarith [mul_pos h2 h3]
    have hinv : 1 / (y * (1 - y)) < 1 / (x * (1 - x)) :=
      one_div_lt_one_div_of_lt (mul_pos hx_oo.1 (sub_pos.mpr hx_oo.2)) hprod
    linarith

lemma w0_mono : MonotoneOn w0 (Set.Icc (0 : ℝ) (1 / 2)) :=
  w0_strictMonoOn.monotoneOn

lemma w0_anti : AntitoneOn w0 (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  rw [← w0_symm x, ← w0_symm y]
  apply w0_mono
  · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · linarith

lemma w0_le_one (x : ℝ) : w0 x ≤ 1 := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · rcases le_total x (1 / 2) with hle | hge
    · rw [← w0_half]
      exact w0_mono ⟨le_of_lt hx.1, hle⟩ ⟨by norm_num, le_rfl⟩ hle
    · rw [← w0_half]
      exact w0_anti ⟨le_rfl, by norm_num⟩ ⟨hge, le_of_lt hx.2⟩ hge
  · rw [w0_zero_outside hx]; norm_num

-- Existence and bounds on t1 in (0, 1/2) with w0 t1 = 1/4
lemma exists_t1 :
    ∃ t1 : ℝ, 1 / 5 < t1 ∧ t1 < 1 / 4 ∧ w0 t1 = 1 / 4 := by
  have hcont : ContinuousOn w0 (Set.Icc (1 / 5 : ℝ) (1 / 4)) :=
    (w0_smooth 0).continuous.continuousOn
  have h15 : w0 (1 / 5) < 1 / 4 := by
    rw [w0_eq_exp ⟨by norm_num, by norm_num⟩]
    have h1 : (4 : ℝ) - 1 / ((1 / 5 : ℝ) * (1 - 1 / 5)) = -(9 / 4) := by norm_num
    rw [h1]
    have hexp : Real.exp (-(9 / 4 : ℝ)) = (Real.exp (9 / 4))⁻¹ := Real.exp_neg _
    rw [hexp]
    have hgt : (4 : ℝ) < Real.exp (9 / 4) := by
      have h2 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 4) 4
      simp [Finset.sum_range_succ, Nat.factorial] at h2
      linarith
    have hpos : (0 : ℝ) < Real.exp (9 / 4) := Real.exp_pos _
    rw [inv_lt_comm₀ hpos (by norm_num : (0 : ℝ) < 1 / 4)]
    linarith
  have h14 : 1 / 4 < w0 (1 / 4) := by
    rw [w0_eq_exp ⟨by norm_num, by norm_num⟩]
    have h1 : (4 : ℝ) - 1 / ((1 / 4 : ℝ) * (1 - 1 / 4)) = -(4 / 3) := by norm_num
    rw [h1]
    have hexp : Real.exp (-(4 / 3 : ℝ)) = (Real.exp (4 / 3))⁻¹ := Real.exp_neg _
    rw [hexp]
    have hlt : Real.exp (4 / 3) < 4 := by
      have h2 : Real.exp (4 / 3 : ℝ) < 4 := by
        have h13 : Real.exp (2 / 3 : ℝ) < 2 := by
          have := Real.exp_bound (x := 2 / 3) (n := 4) (by norm_num) (by norm_num)
          simp [Finset.sum_range_succ, Nat.factorial] at this
          rw [abs_le] at this
          linarith
        have hsq : Real.exp (4 / 3 : ℝ) = Real.exp (2 / 3) * Real.exp (2 / 3) := by
          rw [← Real.exp_add]; norm_num
        rw [hsq]
        nlinarith [Real.exp_pos (2 / 3)]
      exact h2
    have hpos : (0 : ℝ) < Real.exp (4 / 3) := Real.exp_pos _
    rw [lt_inv_comm₀ (by norm_num : (0 : ℝ) < 1 / 4) hpos]
    linarith
  have hivt := intermediate_value_Ioo (by norm_num : (1 / 5 : ℝ) ≤ 1 / 4) hcont
  have hmem : (1 / 4 : ℝ) ∈ Set.Ioo (w0 (1 / 5)) (w0 (1 / 4)) := ⟨h15, h14⟩
  rcases hivt hmem with ⟨t1, ht1, hval⟩
  exact ⟨t1, ht1.1, ht1.2, hval⟩

noncomputable def t1 : ℝ := Classical.choose exists_t1

lemma t1_gt : (1 / 5 : ℝ) < t1 := (Classical.choose_spec exists_t1).1
lemma t1_lt : t1 < 1 / 4 := (Classical.choose_spec exists_t1).2.1
lemma w0_t1 : w0 t1 = 1 / 4 := (Classical.choose_spec exists_t1).2.2

lemma w0_ge_quarter_iff {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    1 / 4 ≤ w0 x ↔ t1 ≤ x ∧ x ≤ 1 - t1 := by
  have ht1_lo : 0 < t1 := lt_trans (by norm_num) t1_gt
  have ht1_hi : t1 < 1 / 2 := lt_trans t1_lt (by norm_num)
  constructor
  · intro hge
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : w0 x < w0 t1 :=
        w0_strictMonoOn ⟨hx.1, le_of_lt (lt_trans hlt ht1_hi)⟩ ⟨le_of_lt ht1_lo, le_of_lt ht1_hi⟩ hlt
      linarith [w0_t1]
    · by_contra hgt
      push Not at hgt
      have hlt : 1 - x < t1 := by linarith
      have h1 : w0 (1 - x) < w0 t1 :=
        w0_strictMonoOn ⟨by linarith [hx.2], le_of_lt (lt_trans hlt ht1_hi)⟩
          ⟨le_of_lt ht1_lo, le_of_lt ht1_hi⟩ hlt
      rw [w0_symm] at h1
      linarith [w0_t1]
  · intro ⟨hlo, hhi⟩
    rcases le_total x (1 / 2) with hle | hge
    · rw [← w0_t1]
      exact w0_mono ⟨le_of_lt ht1_lo, le_of_lt ht1_hi⟩ ⟨hx.1, hle⟩ hlo
    · rw [← w0_t1, ← w0_symm x]
      exact w0_mono ⟨le_of_lt ht1_lo, le_of_lt ht1_hi⟩ ⟨by linarith [hx.2], by linarith⟩ (by linarith)

-- Smooth transition derivative bounds and D0
lemma exists_smoothTransition_deriv_bound (j : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, |iteratedDeriv j Real.smoothTransition t| ≤ M := by
  have hsm : ContDiff ℝ j Real.smoothTransition :=
    Real.smoothTransition.contDiff
  have hcont : Continuous (fun t => |iteratedDeriv j Real.smoothTransition t|) :=
    (hsm.continuous_iteratedDeriv j le_rfl).abs
  rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn with ⟨M0, hM0⟩
  refine ⟨max M0 1 + 1, by positivity, ?_⟩
  intro t
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have h1 := hM0 t ht
    rw [Real.norm_eq_abs, abs_abs] at h1
    exact le_trans h1 (by linarith [le_max_left M0 1])
  · rcases eq_or_ne j 0 with rfl | hj
    · rw [iteratedDeriv_zero]
      rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact le_trans (Real.smoothTransition.le_one t) (by linarith [le_max_right M0 1])
    · rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      have hzero : iteratedDeriv j Real.smoothTransition t = 0 := by
        cases j with
        | zero => exact absurd rfl hj
        | succ m =>
          rcases ht with hlt | hgt
          · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds hlt] with s hs
              exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
            rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_succ', deriv_const']
            simp
          · have hev : Real.smoothTransition =ᶠ[nhds t] fun _ => (1 : ℝ) := by
              filter_upwards [Ioi_mem_nhds hgt] with s hs
              exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
            rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_succ', deriv_const']
            simp
      rw [hzero, abs_zero]
      positivity

noncomputable def MPhi (j : ℕ) : ℝ :=
  Classical.choose (exists_smoothTransition_deriv_bound j)

lemma MPhi_pos (j : ℕ) : 0 < MPhi j :=
  (Classical.choose_spec (exists_smoothTransition_deriv_bound j)).1

lemma iteratedDeriv_smoothTransition_le (j : ℕ) (t : ℝ) :
    |iteratedDeriv j Real.smoothTransition t| ≤ MPhi j :=
  (Classical.choose_spec (exists_smoothTransition_deriv_bound j)).2 t

noncomputable def D0 (j : ℕ) : ℝ :=
  (Nat.factorial j : ℝ) + (2 * Real.pi * MPhi j + 1) * (2 : ℝ) ^ (2 ^ j) + 1

lemma D0_pos (j : ℕ) : 0 < D0 j := by
  unfold D0
  have h1 : 0 < MPhi j := MPhi_pos j
  have h2 : 0 < Real.pi := Real.pi_pos
  positivity

-- Elementary inequality: for any K0 > 0, for all sufficiently large X,
-- (K0 * log X)^j <= X * 2^(2^j) for ALL j >= 2
lemma pow_log_le_mul_tower (K0 : ℝ) (hK0 : 1 ≤ K0) :
    ∃ X1 : ℝ, 10 ≤ X1 ∧ ∀ X : ℝ, X1 ≤ X → ∀ j : ℕ, 2 ≤ j →
      (K0 * Real.log X) ^ j ≤ X * (2 : ℝ) ^ (2 ^ j) := by
  -- Choose N0 large enough so that for all j >= N0, j * (log K0 / log 2) + j^2 <= 2^j
  -- Actually simpler: for j >= N0, (K0 * 2^j)^j <= 2^(2^j), i.e. K0 * 2^j <= 2^(2^j / j)
  -- Pick J0 such that K0 <= 2^J0 and J0 >= 10
  let J0 : ℕ := max 10 ⌈Real.log K0 / Real.log 2⌉₊
  have hK0_le : K0 ≤ (2 : ℝ) ^ J0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.log K0 / Real.log 2 ≤ (J0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 10 _)
    have h2 : Real.log K0 ≤ (J0 : ℝ) * Real.log 2 := (div_le_iff₀ hlog2).mp h1
    have h3 : K0 = Real.exp (Real.log K0) := (Real.exp_log (by linarith)).symm
    have h4 : (2 : ℝ) ^ J0 = Real.exp ((J0 : ℝ) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [h3, h4]
    exact Real.exp_le_exp.mpr h2
  -- For any j >= J0 with 2^j >= log X:
  -- K0 * log X <= 2^J0 * 2^j <= 2^(2*j), so (K0 * log X)^j <= 2^(2*j^2) <= 2^(2^j) since j >= 10 -> 2*j^2 <= 2^j!
  have h2j2_le : ∀ j : ℕ, 10 ≤ j → 2 * j ^ 2 ≤ 2 ^ j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk2 : 2 * k ^ 2 + 4 * k + 2 ≤ 2 * (2 * k ^ 2) := by nlinarith
      calc 2 * (k + 1) ^ 2 = 2 * k ^ 2 + 4 * k + 2 := by ring
        _ ≤ 2 * (2 * k ^ 2) := hk2
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  -- Also for j <= J0, (K0 * log X)^j <= (K0 * log X)^J0 <= X for large X
  -- And for j > J0 with 2^j < log X: j * log(K0 * log X) <= (log log X / log 2) * log(K0 * log X) <= log X for large X!
  -- Even simpler: for ANY X >= exp(exp(10)), if 2^j < log X, then j < log X / (log X)^0.5?
  -- Wait: 2^j < log X => j <= (log X)^(1/4) => (K0 * log X)^j <= exp((log X)^(1/4) * log(K0 * log X)) <= exp(log X) = X!
  -- Let's prove: ∃ X1 >= max 10 (Real.exp (2 ^ J0)), for X >= X1:
  -- 1) (K0 * Real.log X) ^ J0 <= X
  -- 2) For all j with 2^j < log X: (K0 * log X)^j <= X
  -- Since (log X)^(1/4) * log(K0 * log X) <= log X for large X, and j <= 2^j < log X is too weak;
  -- use: for all n : ℕ, n^4 <= 2^n for n >= 16!
  have hn4_le : ∀ n : ℕ, 16 ≤ n → n ^ 4 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk4 : (k + 1) ^ 4 ≤ 2 * k ^ 4 := by
        have h1 : 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 ≤ k ^ 4 := by
          have hk2 : 16 * k ≤ k ^ 2 := by nlinarith
          have hk3 : 16 * k ^ 2 ≤ k ^ 3 := by nlinarith
          have hk4' : 16 * k ^ 3 ≤ k ^ 4 := by nlinarith
          nlinarith
        linarith [show (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 by ring]
      calc (k + 1) ^ 4 ≤ 2 * k ^ 4 := hk4
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by ring
  -- Choose X1 large enough so that for all X >= X1:
  -- log X >= 2^16, and (K0 * log X) ^ (max J0 16) <= X, and log X >= (K0 * 16)^4
  -- Actually: if 2^j < log X and j >= 16, then j^4 <= 2^j < log X, so j < (log X)^(1/4).
  -- Also log(K0 * log X) <= K0 * (log X)^(1/2) (since log t <= t^(1/2) for t >= 1? Even simpler: log t <= t!).
  -- Better: log(K0 * log X) = log K0 + log(log X) <= K0 + (log X)^(1/4) (since log u <= 4 * u^(1/4) for u > 0!).
  -- Then j * log(K0 * log X) <= (log X)^(1/4) * (K0 + 4 * (log X)^(1/4)) <= (K0 + 4) * (log X)^(1/2) <= log X
  -- as soon as (K0 + 4)^2 <= log X!
  let M_small : ℕ := max J0 16
  -- For X >= exp(X_log), where X_log = max (2^16) ((K0 + 4)^2 + (4 * K0 * M_small)^2):
  -- Check (K0 * log X)^M_small <= X:
  -- log((K0 * log X)^M_small) = M_small * (log K0 + log(log X)) <= M_small * (K0 + 4 * (log X)^(1/4))
  -- <= M_small * (K0 + 4) * (log X)^(1/2) <= log X as soon as (M_small * (K0 + 4))^2 <= log X!
  let L0 : ℝ := max (2 ^ 16 : ℝ) (((M_small : ℝ) * (K0 + 4)) ^ 2 + 10)
  refine ⟨Real.exp L0, ?_, ?_⟩
  · have hL0 : (10 : ℝ) ≤ L0 :=
      le_trans (by linarith [sq_nonneg ((M_small : ℝ) * (K0 + 4))]) (le_max_right _ _)
    have h1 := Real.add_one_le_exp L0
    linarith
  · intro X hX j hj
    have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos L0) hX
    have hlogX_ge : L0 ≤ Real.log X := by
      rw [← Real.log_exp L0]
      exact Real.log_le_log (Real.exp_pos L0) hX
    have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le (by positivity : (0 : ℝ) < 2 ^ 16) (le_trans (le_max_left _ _) hlogX_ge)
    have hK0log_ge1 : 1 ≤ K0 * Real.log X := by
      have : (1 : ℝ) ≤ Real.log X := le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ 16) (le_trans (le_max_left _ _) hlogX_ge)
      nlinarith
    have hlog_quarter : ∀ u : ℝ, 0 < u → Real.log u ≤ 4 * u ^ ((1 : ℝ) / 4) := by
      intro u hu
      have h1 : Real.log (u ^ ((1 : ℝ) / 4)) ≤ u ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu _)
      rw [Real.log_rpow hu] at h1
      linarith
    have hlog_K0log : Real.log (K0 * Real.log X) ≤ (K0 + 4) * (Real.log X) ^ ((1 : ℝ) / 4) := by
      rw [Real.log_mul (by linarith) (ne_of_gt hlogX_pos)]
      have h1 : Real.log K0 ≤ K0 := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
      have h2 := hlog_quarter (Real.log X) hlogX_pos
      have h3 : (1 : ℝ) ≤ (Real.log X) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ 16) (le_trans (le_max_left _ _) hlogX_ge)) (by norm_num)
      nlinarith
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ j) := by
      exact one_le_pow₀ (by norm_num)
    by_cases hbig : Real.log X ≤ (2 : ℝ) ^ j ∧ M_small ≤ j
    · -- Case 1: 2^j >= log X and j >= max J0 16
      have hjJ0 : J0 ≤ j := le_trans (le_max_left _ _) hbig.2
      have hj10 : 10 ≤ j := le_trans (by norm_num : 10 ≤ 16) (le_trans (le_max_right _ _) hbig.2)
      have hbase : K0 * Real.log X ≤ (2 : ℝ) ^ (2 * j) := by
        have h1 : K0 ≤ (2 : ℝ) ^ j := le_trans hK0_le (pow_le_pow_right₀ (by norm_num) hjJ0)
        calc K0 * Real.log X ≤ (2 : ℝ) ^ j * (2 : ℝ) ^ j :=
              mul_le_mul h1 hbig.1 (le_of_lt hlogX_pos) (by positivity)
          _ = (2 : ℝ) ^ (2 * j) := by rw [← pow_add, two_mul]
      have hpow : (K0 * Real.log X) ^ j ≤ (2 : ℝ) ^ (2 ^ j) := by
        calc (K0 * Real.log X) ^ j ≤ ((2 : ℝ) ^ (2 * j)) ^ j :=
              pow_le_pow_left₀ (by positivity) hbase j
          _ = (2 : ℝ) ^ (2 * j ^ 2) := by rw [← pow_mul]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (2 ^ j) := pow_le_pow_right₀ (by norm_num) (h2j2_le j hj10)
      have hX_ge1 : 1 ≤ X := by
        have := Real.add_one_le_exp L0
        have hL0_nn : 0 ≤ L0 := le_trans (by positivity) (le_max_left _ _)
        linarith
      calc (K0 * Real.log X) ^ j ≤ 1 * (2 : ℝ) ^ (2 ^ j) := by rw [one_mul]; exact hpow
        _ ≤ X * (2 : ℝ) ^ (2 ^ j) := mul_le_mul_of_nonneg_right hX_ge1 (by positivity)
    · -- Case 2: either j < M_small or 2^j < log X
      -- In both subcases, (K0 * log X)^j <= X <= X * 2^(2^j)!
      suffices hleX : (K0 * Real.log X) ^ j ≤ X by
        calc (K0 * Real.log X) ^ j ≤ X * 1 := by rw [mul_one]; exact hleX
          _ ≤ X * (2 : ℝ) ^ (2 ^ j) := mul_le_mul_of_nonneg_left hpow_ge1 (le_of_lt hX_pos)
      suffices hle_log : (j : ℝ) * Real.log (K0 * Real.log X) ≤ Real.log X by
        calc (K0 * Real.log X) ^ j
            = Real.exp (Real.log ((K0 * Real.log X) ^ j)) :=
              (Real.exp_log (pow_pos (by linarith) j)).symm
          _ = Real.exp ((j : ℝ) * Real.log (K0 * Real.log X)) := by rw [Real.log_pow]
          _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr hle_log
          _ = X := Real.exp_log hX_pos
      have hsq_le : ((M_small : ℝ) * (K0 + 4)) ^ 2 ≤ Real.log X :=
        le_trans (by linarith [le_max_right (2 ^ 16 : ℝ) (((M_small : ℝ) * (K0 + 4)) ^ 2 + 10)]) hlogX_ge
      have hsqrt_ge : (M_small : ℝ) * (K0 + 4) ≤ Real.sqrt (Real.log X) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (M_small : ℝ) * (K0 + 4))]
        exact Real.sqrt_le_sqrt hsq_le
      have hq_sq : (Real.log X) ^ ((1 : ℝ) / 4) * (Real.log X) ^ ((1 : ℝ) / 4) = Real.sqrt (Real.log X) := by
        rw [← Real.rpow_add hlogX_pos, Real.sqrt_eq_rpow]
        norm_num
      have hq_le_sqrt : (Real.log X) ^ ((1 : ℝ) / 4) ≤ Real.sqrt (Real.log X) := by
        have h1 : (1 : ℝ) ≤ (Real.log X) ^ ((1 : ℝ) / 4) :=
          Real.one_le_rpow (le_trans (by norm_num : (1 : ℝ) ≤ 2 ^ 16) (le_trans (le_max_left _ _) hlogX_ge)) (by norm_num)
        nlinarith
      by_cases hjM : j ≤ M_small
      · calc (j : ℝ) * Real.log (K0 * Real.log X)
            ≤ (M_small : ℝ) * ((K0 + 4) * (Real.log X) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul (by exact_mod_cast hjM) hlog_K0log
                (Real.log_nonneg hK0log_ge1) (by positivity)
          _ = ((M_small : ℝ) * (K0 + 4)) * (Real.log X) ^ ((1 : ℝ) / 4) := by ring
          _ ≤ Real.sqrt (Real.log X) * Real.sqrt (Real.log X) :=
              mul_le_mul hsqrt_ge hq_le_sqrt (by positivity) (Real.sqrt_nonneg _)
          _ = Real.log X := Real.mul_self_sqrt (le_of_lt hlogX_pos)
      · push Not at hjM
        have h2j_lt : (2 : ℝ) ^ j < Real.log X := by
          by_contra hge
          push Not at hge
          exact hbig ⟨hge, le_of_lt hjM⟩
        have hj16 : 16 ≤ j := le_trans (le_max_right J0 16) (le_of_lt hjM)
        have hj4 : ((j : ℝ) ^ 4) < Real.log X := by
          have hnat : j ^ 4 ≤ 2 ^ j := hn4_le j hj16
          have hreal : ((j : ℝ) ^ 4) ≤ (2 : ℝ) ^ j := by exact_mod_cast hnat
          linarith
        have hj_le_q : (j : ℝ) ≤ (Real.log X) ^ ((1 : ℝ) / 4) := by
          have h1 : ((j : ℝ) ^ 4) ^ ((1 : ℝ) / 4) ≤ (Real.log X) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (le_of_lt hj4) (by norm_num)
          have h2 : ((j : ℝ) ^ 4) ^ ((1 : ℝ) / 4) = (j : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg j)]
            norm_num
          linarith
        have hK04_le : K0 + 4 ≤ Real.sqrt (Real.log X) := by
          have hM1 : (1 : ℝ) ≤ (M_small : ℝ) := by
            have : 16 ≤ M_small := le_max_right J0 16
            exact_mod_cast (by omega : 1 ≤ M_small)
          nlinarith
        calc (j : ℝ) * Real.log (K0 * Real.log X)
            ≤ (Real.log X) ^ ((1 : ℝ) / 4) * ((K0 + 4) * (Real.log X) ^ ((1 : ℝ) / 4)) :=
              mul_le_mul hj_le_q hlog_K0log (Real.log_nonneg hK0log_ge1) (by positivity)
          _ = (K0 + 4) * ((Real.log X) ^ ((1 : ℝ) / 4) * (Real.log X) ^ ((1 : ℝ) / 4)) := by ring
          _ = (K0 + 4) * Real.sqrt (Real.log X) := by rw [hq_sq]
          _ ≤ Real.sqrt (Real.log X) * Real.sqrt (Real.log X) :=
              mul_le_mul_of_nonneg_right hK04_le (Real.sqrt_nonneg _)
          _ = Real.log X := Real.mul_self_sqrt (le_of_lt hlogX_pos)

end Conjectures.Cuts.RefuteSI13V2
