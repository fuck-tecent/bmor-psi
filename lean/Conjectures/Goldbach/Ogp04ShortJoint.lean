import Conjectures.Goldbach.Ogp04ShortJoint.Arithmetic

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

variable {ι : Type} [Fintype ι]

def freq (q : ι → ℝ) (M : ℕ) (a d : Bool) (t u : ℝ) := ∏ i, localCF (q i) M a d t u
def close (f : ℝ → ℝ → ℂ) (W C : ℝ) : Prop :=
  ∀ t u : ℝ, |t| ≤ π → |u| ≤ π → ‖f t u - bell W W t * bell W W u‖ ≤
    C / sqrt W * exp (-(1/100:ℝ)*W*t^2) * exp (-(1/100:ℝ)*W*u^2)
end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

lemma phase_zero (t : ℝ) : phase 0 t = 1 := by simp [phase]
lemma phase_add (a b : ℤ) (t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  simp [phase,add_mul,Complex.exp_add]
lemma phase_neg_t (a : ℤ) (t : ℝ) : phase a (-t) = phase (-a) t := by
  simp [phase]

lemma cf_eq (q : ℝ) (M : ℕ) (a d : Bool) (t u : ℝ) :
    localCF q M a d t u =
      ∑ v ∈ (range (M+1)) ×ˢ (range (M+1)), (prob q M v : ℂ) *
        (phase (cnt a v.1) t * phase (cnt d v.2) u) := by
  have h0 : 0 ∉ Icc 1 M := by simp
  have he : range (M+1) = insert 0 (Icc 1 M) := by ext n; simp;omega
  have hz (b : Bool) : cnt b 0 = 0 := by simp [cnt]
  let g (i j : ℕ) := (prob q M (i,j) : ℂ) * (phase (cnt a i) t * phase (cnt d j) u)
  rw [sum_product,he]
  change localCF q M a d t u = ∑ i ∈ insert 0 (Icc 1 M), ∑ j ∈ insert 0 (Icc 1 M), g i j
  rw [sum_insert h0, sum_insert h0]
  have hr (i : ℕ) (hi : i ∈ Icc 1 M) :
      ∑ j ∈ insert 0 (Icc 1 M), g i j = (wt q M i : ℂ) * phase (cnt a i) t := by
    have hi0 : i ≠ 0 := ne_of_gt (mem_Icc.mp hi).1
    rw [sum_insert h0,sum_eq_zero]
    · simp [g,prob,hi0,hz,phase_zero]
    · intro j hj
      simp [g,prob,hi0,ne_of_gt (show 0 < j from (mem_Icc.mp hj).1)]
  have hc (i : ℕ) (hi : i ∈ Icc 1 M) :
      g 0 i = (wt q M i : ℂ) * phase (cnt d i) u := by
    simp [g,prob,ne_of_gt (show 0 < i from (mem_Icc.mp hi).1),hz,phase_zero]
  rw [sum_congr rfl hr,sum_congr rfl hc]
  simp only [localCF,mul_add,sum_add_distrib]
  have hh : g 0 0 = ((1-2*q:ℝ):ℂ) := by simp [g,prob,hz,phase_zero]
  rw [hh];ring

variable {ι : Type} [Fintype ι]

lemma phase_prod (k : ι → ℤ) (t : ℝ) : ∏ i, phase (k i) t = phase (∑ i, k i) t := by
  simp [phase,Complex.exp_sum, sum_mul]

lemma freq_eq (q : ι → ℝ) (M : ℕ) (a d : Bool) (t u : ℝ) :
    freq q M a d t u =
      ∑ v ∈ sample ι M, (mass q M v : ℂ) * (phase (left a v) t * phase (right d v) u) := by
  unfold freq
  simp_rw [cf_eq]
  rw [prod_univ_sum (fun _ : ι => (range (M+1)) ×ˢ (range (M+1)))
    (fun i v => (prob (q i) M v : ℂ) * (phase (cnt a v.1) t * phase (cnt d v.2) u))]
  refine sum_congr rfl fun v _ => ?_
  rw [prod_mul_distrib,prod_mul_distrib,phase_prod,phase_prod]
  simp only [mass,left,right,Complex.ofReal_prod]

lemma freq_cont (q : ι → ℝ) (M : ℕ) (a d : Bool) :
    Continuous (Function.uncurry (freq q M a d)) := by
  change Continuous (fun z : ℝ × ℝ => freq q M a d z.1 z.2)
  simp only [freq_eq,phase]
  fun_prop

end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

open MeasureTheory

private lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

private lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

variable {ι : Type} [Fintype ι]

lemma inv_diff (q : ι → ℝ) (M : ℕ) (a d : Bool) (k : ℤ) :
    (∫ t in -π..π, freq q M a d (-t) t * phase (-k) t) / (2 * π : ℂ) =
      (event q M a d (fun i j => j - i = k) : ℂ) := by
  have he (t : ℝ) : freq q M a d (-t) t =
      ∑ v ∈ sample ι M, (mass q M v : ℂ) * phase (right d v - left a v) t := by
    simp only [freq_eq,phase_neg_t,← phase_add,sub_eq_neg_add]
  simp_rw [he]
  rw [extract (sample ι M) (fun v => (mass q M v : ℂ)) (fun v => right d v - left a v) k,
    mul_div_cancel_right₀ _ (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))]
  simp only [event,Complex.ofReal_sum]

lemma inv_joint (q : ι → ℝ) (M : ℕ) (a d : Bool) (i j : ℤ) :
    (∫ t in -π..π, (∫ u in -π..π, freq q M a d t u * phase (-i) t * phase (-j) u)) /
      ((2 * π : ℂ)^2) = (event q M a d (fun l r => l=i ∧ r=j) : ℂ) := by
  let S := (sample ι M).filter (fun v => right d v = j)
  have he (t : ℝ) : (∫ u in -π..π, freq q M a d t u * phase (-i) t * phase (-j) u) =
        ((∑ v ∈ S, (mass q M v : ℂ) * phase (left a v) t) * phase (-i) t) * (2 * π : ℂ) := by
    let A (v : ι → ℕ × ℕ) := (mass q M v : ℂ) * phase (left a v) t * phase (-i) t
    have hf (u : ℝ) : freq q M a d t u * phase (-i) t =
        ∑ v ∈ sample ι M, A v * phase (right d v) u := by
      rw [freq_eq,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold A; ring
    simp_rw [hf]
    rw [extract _ A (right d) j]
    congr 1
    rw [sum_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,extract S (fun v => (mass q M v : ℂ)) (left a) i,
    mul_assoc,← sq,mul_div_cancel_right₀ _ (by
      exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))]
  simp only [event,Complex.ofReal_sum,S,filter_filter]
  exact sum_congr (by ext v;simp only [mem_filter];tauto) (fun _ _ => rfl)

end
end OgpSj

namespace OgpSj
noncomputable section
open Real MeasureTheory

lemma gauss_bound {c V : ℝ} (hc : 0 < c) (hV : 0 < V) :
    (∫ t in -π..π, exp (-c * V * t^2)) ≤ √(π/c) / √V := by
  rw [intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]), neg_mul c V]
  have hi := integrable_exp_neg_mul_sq (mul_pos hc hV)
  refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => (exp_pos _).le)).trans_eq ?_
  rw [integral_gaussian, ← div_div, sqrt_div (by positivity)]

private lemma bell_factor (m V t : ℝ) (k : ℤ) :
    bell m V t * phase (-k) t =
      Complex.exp (Complex.I * ((m:ℂ) - k) * t) *
      Complex.exp (-((V:ℂ) / 2) * (t:ℂ)^2) := by
  rw [bell, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bell_prefix {V : ℝ} (hV : 0 < V) :
    √(π / (V / 2)) * √(2 * π * V) = 2 * π := by
  rw [← sqrt_mul (by positivity)]
  rw [show π / (V / 2) * (2 * π * V) = (2 * π)^2 by field_simp]
  exact sqrt_sq (by positivity)

theorem bell_exact (m V : ℝ) (hV : 0 < V) (k : ℤ) :
    (∫ t : ℝ, bell m V t * phase (-k) t) / (2 * (π : ℂ)) =
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ) := by
  have h : 0 < ((V:ℂ)/2).re := by simp; positivity
  have hr : ((√(π / (V / 2)) : ℝ) : ℂ) =
      ((π:ℂ) / ((V:ℂ) / 2))^(1/2:ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp_rw [bell_factor]
  rw [fourierIntegral_gaussian h, ← hr]
  have he : -((m:ℂ)-k)^2 / (4*((V:ℂ)/2)) = ((-((k:ℝ)-m)^2 / (2*V) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm, bell_prefix hV, mul_comm]

private lemma bell_osc_norm (m V t : ℝ) (k : ℤ) :
    ‖bell m V t * phase (-k) t‖ = exp (-(V/2)*t^2) := by
  rw [bell_factor, norm_mul, norm_cexp_neg_mul_sq, Complex.norm_exp]
  simp

private lemma bell_outside {V t : ℝ} (hV : 1 ≤ V)
    (ht : t ∈ (Set.Ioc (-π) π)ᶜ) :
    exp (-(V/2)*t^2) ≤ (4/V) * exp (-(1/4)*t^2) := by
  have ht' : 1 ≤ t^2 := by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le] at ht
    rcases le_or_gt t (-π) with h|h
    · nlinarith [pi_gt_three, sq_nonneg (t+1)]
    · nlinarith [pi_gt_three, ht h, sq_nonneg (t-1)]
  have hV' : 0 < V := by linarith
  have h1 : exp (-(V / 4)) ≤ 4 / V := by
    rw [le_div_iff₀ hV']
    nlinarith [mul_exp_neg_le_exp_neg_one (V / 4), exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith

theorem bell_bound : ∃ C : ℝ, 0 < C ∧ ∀ m V : ℝ, 1 ≤ V → ∀ k : ℤ,
    ‖(∫ t in -π..π, bell m V t * phase (-k) t) / (2 * (π : ℂ)) -
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ)‖ ≤ C / V := by
  refine ⟨4 * √(π / (1/4)) / (2 * π), by positivity, ?_⟩
  intro m V hV k
  have hV' : 0 < V := by linarith
  let f := fun t : ℝ => bell m V t * phase (-k) t
  have hf : Integrable f := by
    refine ⟨by unfold f bell phase; fun_prop, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    unfold f
    simp_rw [bell_osc_norm]
    exact (integrable_exp_neg_mul_sq (show 0 < V/2 by positivity)).hasFiniteIntegral
  have hi := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/4 by norm_num)).const_mul (4/V)
  rw [← bell_exact m V hV' k, ← sub_div, norm_div, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pi_pos,
    intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← integral_add_compl measurableSet_Ioc hf, sub_add_cancel_left, norm_neg]
  refine (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm f).trans
    ((setIntegral_mono_on hf.norm.integrableOn hi.integrableOn
      measurableSet_Ioc.compl (fun t ht => (bell_osc_norm m V t k).trans_le
      (bell_outside hV ht))).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by dsimp; positivity))))
    two_pi_pos.le).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  ring

end
end OgpSj

namespace OgpSj
noncomputable section
open Real MeasureTheory

private lemma gauss_peak {W : ℝ} (hW : 0 < W) (k : ℤ) :
    ‖((exp (-((k:ℝ)-W)^2/(2*W)) / √(2*π*W) : ℝ) : ℂ)‖ ≤ 1 / √W := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he : exp (-((k:ℝ)-W)^2/(2*W)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (sqrt_le_sqrt (by nlinarith [pi_gt_three])))

private lemma gauss_mul_est {W C : ℝ} (hW : 1 ≤ W) (hC : 0 < C) {a b x y : ℂ}
    (ha : ‖a - x‖ ≤ C / W) (hb : ‖b - y‖ ≤ C / W)
    (hx : ‖x‖ ≤ 1 / √W) (hy : ‖y‖ ≤ 1 / √W) :
    ‖a*b - x*y‖ ≤ C * (2+C) / (W * √W) := by
  have hw : 0 < W := by linarith
  have h1 : ‖b‖ ≤ C/√W + 1/√W :=
    (norm_le_norm_sub_add b y).trans (add_le_add
      (hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_iff.mpr ⟨hw.le, by nlinarith⟩))) hy)
  rw [show a*b - x*y = (a-x)*b + x*(b-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha h1 (norm_nonneg _) (by positivity))
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem bell_joint : ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ i j : ℤ,
    ‖((∫ t in -π..π, bell W W t * phase (-i) t) / (2 * (π : ℂ))) *
      ((∫ u in -π..π, bell W W u * phase (-j) u) / (2 * (π : ℂ))) -
      ((exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W) : ℝ) : ℂ)‖ ≤
    C / (W * √W) := by
  obtain ⟨C,hC,main⟩ := bell_bound
  refine ⟨C * (2+C),by positivity,?_⟩
  intro W hW i j
  have hw : 0 < W := by linarith
  have h := gauss_mul_est hW hC (main W W hW i) (main W W hW j)
    (gauss_peak hw i) (gauss_peak hw j)
  rw [← Complex.ofReal_mul,div_mul_div_comm (exp _), mul_self_sqrt (by positivity),
    ← exp_add, ← add_div, ← neg_add] at h
  exact h

theorem bell_diff : ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ i : ℤ,
    ‖(∫ t in -π..π, bell W W (-t) * bell W W t * phase (-i) t) / (2 * (π : ℂ)) -
      ((exp (-((i:ℝ)^2)/(4*W))/(2*√(π*W)) : ℝ) : ℂ)‖ ≤ C / W := by
  obtain ⟨C,hC,main⟩ := bell_bound
  refine ⟨C,hC,?_⟩
  intro W hW i
  have hw : 0 < W := by linarith
  have h (t : ℝ) : bell W W (-t) * bell W W t = bell 0 (2*W) t := by
    unfold bell
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  have hh := main 0 (2*W) (by linarith) i
  rw [sub_zero, show 2*(2*W) = 4*W by ring, show 2*π*(2*W) = 2^2*(π*W) by ring,
    sqrt_mul (by positivity), sqrt_sq (by norm_num)] at hh
  exact hh.trans (div_le_div_of_nonneg_left hC.le hw (by linarith))

end
end OgpSj

namespace OgpSj
noncomputable section
open Real MeasureTheory

private lemma sg_limit {W A : ℝ} (hW : 0 < W) (hA : 0 ≤ A) {g h : ℝ → ℂ}
    (hg : Continuous g) (hh : Continuous h)
    (he : ∀ t : ℝ, |t| ≤ π → ‖g t - h t‖ ≤ A * exp (-(1/100)*W*t^2)) :
    ‖(∫ t in -π..π, g t) - ∫ t in -π..π, h t‖ ≤ A * (√(π/(1/100)) / √W) := by
  rw [← intervalIntegral.integral_sub (hg.intervalIntegrable _ _) (hh.intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun t => A * exp (-(1/100)*W*t^2))
    (by linarith [pi_pos]) (Filter.Eventually.of_forall fun t ht =>
    he t (abs_le.mpr ⟨ht.1.le,ht.2⟩)) ((by fun_prop : Continuous fun t : ℝ =>
      A * exp (-(1/100)*W*t^2)).intervalIntegrable _ _)).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (gauss_bound (by norm_num) hW) hA

private lemma sg_outer {f : ℝ → ℝ → ℂ} {C W : ℝ} (hC : 0 < C) (hW : 0 < W)
    (hf : Continuous (Function.uncurry f)) (h : close f W C) (i j : ℤ) :
    ‖(∫ t in -π..π, (∫ u in -π..π, f t u * phase (-i) t * phase (-j) u)) -
      (∫ t in -π..π, bell W W t * phase (-i) t) *
      (∫ u in -π..π, bell W W u * phase (-j) u)‖ ≤
    C / √W * (√(π/(1/100)) / √W) * (√(π/(1/100)) / √W) := by
  have hf' : Continuous fun x : ℝ × ℝ => f x.1 x.2 := hf
  have hg : Continuous (fun t : ℝ =>
      (∫ u in -π..π, f t u * phase (-i) t * phase (-j) u)) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    change Continuous fun x : ℝ × ℝ => f x.1 x.2 * phase (-i) x.1 * phase (-j) x.2
    exact (hf'.mul (by unfold phase; fun_prop)).mul (by unfold phase; fun_prop)
  rw [← intervalIntegral.integral_mul_const]
  refine sg_limit hW (by positivity) hg ((by unfold bell phase; fun_prop : Continuous fun t => bell W W t * phase (-i) t).mul continuous_const) ?_
  intro t ht
  have hft : Continuous (f t) := hf.comp (continuous_const.prodMk continuous_id)
  rw [← intervalIntegral.integral_const_mul, mul_right_comm (C / √W)]
  refine sg_limit hW (by positivity) (by unfold phase; fun_prop) (by unfold bell phase; fun_prop) ?_
  intro u hu
  rw [show f t u * phase (-i) t * phase (-j) u -
      bell W W t * phase (-i) t * (bell W W u * phase (-j) u) =
      (f t u - bell W W t * bell W W u) * phase (-i) t * phase (-j) u by ring,
      norm_mul, norm_mul, show ‖phase (-i) t‖ = 1 by simp [phase, Complex.norm_exp],
      show ‖phase (-j) u‖ = 1 by simp [phase, Complex.norm_exp], mul_one, mul_one]
  exact h t u ht hu

private lemma sg_diag {f : ℝ → ℝ → ℂ} {C W : ℝ} (hC : 0 < C) (hW : 0 < W)
    (hf : Continuous (Function.uncurry f)) (h : close f W C) (i : ℤ) :
    ‖(∫ t in -π..π, f (-t) t * phase (-i) t) -
      (∫ t in -π..π, bell W W (-t) * bell W W t * phase (-i) t)‖ ≤
    C / √W * (√(π/(1/100)) / √W) := by
  have hg : Continuous (fun t : ℝ => f (-t) t) := hf.comp (continuous_id.neg.prodMk continuous_id)
  refine sg_limit hW (by positivity) (hg.mul (by unfold phase; fun_prop)) (by unfold bell phase; fun_prop) ?_
  intro t ht
  rw [← sub_mul, norm_mul, show ‖phase (-i) t‖ = 1 by simp [phase, Complex.norm_exp], mul_one]
  refine (h (-t) t (by rwa [abs_neg]) ht).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity)))) (by positivity)


private lemma sg_two_pi : ‖(2:ℂ)*π‖ = 2*π := by
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos two_pi_pos]

theorem joint_bound {C : ℝ} (hC : 0 < C) : ∃ D : ℝ, 0 < D ∧
    ∀ W : ℝ, 1 ≤ W → ∀ f : ℝ → ℝ → ℂ, Continuous (Function.uncurry f) →
    close f W C → ∀ i j : ℤ,
    ‖(∫ t in -π..π, (∫ u in -π..π, f t u * phase (-i) t * phase (-j) u)) /
      ((2*π:ℂ)^2) - ((exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W) : ℝ) : ℂ)‖ ≤
    D / (W * √W) := by
  obtain ⟨B,hB,main⟩ := bell_joint
  refine ⟨C * (√(π/(1/100)))^2 / (2*π)^2 + B,by positivity,?_⟩
  intro W hW f hf h i j
  have hw : 0 < W := by linarith
  have hm := main W hW i j
  rw [div_mul_div_comm, ← sq] at hm
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ hm)
  rw [← sub_div, norm_div, norm_pow, sg_two_pi]
  refine (div_le_div_of_nonneg_right (sg_outer hC hw hf h i j) (sq_nonneg _)).trans_eq ?_
  rw [div_mul_div_comm, mul_self_sqrt hw.le]
  ring

theorem diff_bound {C : ℝ} (hC : 0 < C) : ∃ D : ℝ, 0 < D ∧
    ∀ W : ℝ, 1 ≤ W → ∀ f : ℝ → ℝ → ℂ, Continuous (Function.uncurry f) →
    close f W C → ∀ i : ℤ,
    ‖(∫ t in -π..π, f (-t) t * phase (-i) t)/(2*π:ℂ) -
      ((exp (-((i:ℝ)^2)/(4*W))/(2*√(π*W)) : ℝ) : ℂ)‖ ≤ D/W := by
  obtain ⟨B,hB,main⟩ := bell_diff
  refine ⟨C * √(π/(1/100)) / (2*π) + B,by positivity,?_⟩
  intro W hW f hf h i
  have hw : 0 < W := by linarith
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ (main W hW i))
  rw [← sub_div, norm_div, sg_two_pi]
  refine (div_le_div_of_nonneg_right (sg_diag hC hw hf h i) two_pi_pos.le).trans_eq ?_
  rw [div_mul_div_comm, mul_self_sqrt hw.le]
  ring

end
end OgpSj

namespace OgpSj
noncomputable section
open Real Filter

private lemma scale_fall {L V C a : ℝ} (hc : 0 < C) (hv : 1 ≤ V) (hl : V ≤ L)
    (ha : a ≤ 10) : C/L^10 ≤ C/V^a := by
  have hv0 : 0 < V := by linarith
  refine div_le_div_of_nonneg_left hc.le (by positivity) ?_
  refine (Real.rpow_le_rpow_of_exponent_le hv ha).trans ?_
  rw [show (10:ℝ) = (↑(10:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  gcongr

lemma joint_scale {C D L V W : ℝ} (hc : 0 < C) (hd : 0 < D) (hw : 1 ≤ W)
    (hvw : V ≤ 2*W) (hv : 1 ≤ V) (hl : V ≤ L) :
    C/L^10 + D/(W*√W) ≤ (C + 4*D) / V^(3/2:ℝ) := by
  have hv0 : 0 < V := by linarith
  have hw0 : 0 < W := by linarith
  rw [add_div]
  refine add_le_add (scale_fall hc hv hl (by norm_num)) ?_
  have hsq : √V ≤ 2*√W := by
    rw [sqrt_le_iff, mul_pow, sq_sqrt hw0.le]
    exact ⟨by positivity, by linarith⟩
  have h : V^(3/2:ℝ) ≤ 4*(W*√W) := by
    rw [show (3/2:ℝ) = 1 + 1/2 by norm_num, Real.rpow_add hv0, Real.rpow_one,
      ← sqrt_eq_rpow]
    exact (mul_le_mul hvw hsq (sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h hd.le).trans_eq (by ring)

lemma diff_scale {C D L V W : ℝ} (hc : 0 < C) (hd : 0 < D) (hw : 1 ≤ W)
    (hvw : V ≤ 2*W) (hv : 1 ≤ V) (hl : V ≤ L) :
    C/L^10 + D/W ≤ (C + 4*D) / V^(1:ℝ) := by
  have hv0 : 0 < V := by linarith
  have hw0 : 0 < W := by linarith
  rw [add_div]
  refine add_le_add (scale_fall hc hv hl (by norm_num)) ?_
  rw [Real.rpow_one, div_le_div_iff₀ hw0 hv0]
  exact (mul_le_mul_of_nonneg_left (show V ≤ 4*W by linarith) hd.le).trans_eq (by ring)

end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

variable {ι : Type}

lemma prod_error (f g : ι → ℂ) (E H : ι → ℝ) (s : Finset ι)
    (hf : ∀ i, ‖f i‖ ≤ H i) (hg : ∀ i, ‖g i‖ ≤ H i)
    (he : ∀ i, 0 ≤ E i) (herr : ∀ i, ‖f i - g i‖ ≤ E i * H i) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ (∑ i ∈ s, E i) * ∏ i ∈ s, H i := by
  have hh (i : ι) := (norm_nonneg _).trans (hf i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi,prod_insert hi]
    have hfg : ‖∏ j ∈ s, g j‖ ≤ ∏ j ∈ s, H j := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hg j)
    have ha := mul_le_mul (hf i) ih (norm_nonneg _) (hh i)
    have hb := mul_le_mul (herr i) hfg (norm_nonneg _) (mul_nonneg (he i) (hh i))
    rw [show f i * (∏ j ∈ s, f j) - g i * (∏ j ∈ s, g j) =
        f i * ((∏ j ∈ s, f j) - ∏ j ∈ s, g j) + (f i - g i) * ∏ j ∈ s, g j by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add ha hb).trans_eq (by ring)

def argB (t u : ℝ) : ℂ :=
  Complex.I * (t:ℂ) - (t:ℂ)^2/2 + (Complex.I * (u:ℂ) - (u:ℂ)^2/2)
def targetB (r t u : ℝ) : ℂ := Complex.exp ((r:ℂ)*argB t u)

lemma expandB (r t u : ℝ) : targetB r t u = bell r r t * bell r r u := by
  rw [targetB,argB,bell,bell,← Complex.exp_add]
  congr 1;ring

lemma normB (r t u : ℝ) : ‖targetB r t u‖ = exp (-r*(t^2+u^2)/2) := by
  rw [targetB, Complex.norm_exp]
  congr 1
  simp [argB,pow_two]
  ring

lemma prodB (q : ι → ℝ) (s : Finset ι) (t u : ℝ) :
    ∏ i ∈ s, targetB (q i) t u = targetB (∑ i ∈ s, q i) t u := by
  simp [targetB,sum_mul,Complex.exp_sum]

lemma norm_argB {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖argB t u‖ ≤ 3 * (|t|+|u|) := by
  have h (x : ℝ) (hx : |x| ≤ π) :
      ‖Complex.I * (x:ℂ) - (x:ℂ)^2/2‖ ≤ 3*|x| := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,norm_div,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs]
    norm_num
    nlinarith [sq_abs x,mul_le_mul_of_nonneg_right (hx.trans pi_lt_four.le) (abs_nonneg x)]
  exact (norm_add_le _ _).trans ((add_le_add (h t ht) (h u hu)).trans_eq (by ring))

lemma exp_diff (z w : ℂ) :
    ‖Complex.exp z - Complex.exp w‖ ≤ (‖Complex.exp z‖ + ‖Complex.exp w‖) * (2 * ‖z-w‖) := by
  by_cases h : ‖z-w‖ ≤ 1
  · have he : Complex.exp z - Complex.exp w = Complex.exp w * (Complex.exp (z-w) - 1) := by
      rw [mul_sub,← Complex.exp_add,add_sub_cancel,mul_one]
    rw [he,norm_mul]
    exact mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (Complex.norm_exp_sub_one_le h)
      (norm_nonneg _) (by positivity)
  · exact (norm_sub_le _ _).trans (le_mul_of_one_le_right (by positivity) (by linarith))

end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

private def axisTerm (a d : Bool) (t u : ℝ) (k : ℕ) : ℂ :=
  phase (cnt a k) t + phase (cnt d k) u

private lemma weighted_split (q : ℝ) {M : ℕ} (hm : 1 ≤ M) (f : ℕ → ℂ) :
    (∑ i ∈ Icc 1 M, (wt q M i : ℂ) * f i) =
    (∑ i ∈ Icc 1 (M-1), ((q:ℂ)^i - (q:ℂ)^(i+1)) * f i) + (q:ℂ)^M * f M := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1)]
  rw [Nat.succ_sub_one]
  congr 1
  · refine sum_congr rfl (fun i hi => ?_)
    have h : i ≠ k+1 := by have := (mem_Icc.mp hi).2; omega
    simp [wt,h]
  · simp [wt]

private lemma cf_step (q : ℝ) {M : ℕ} (hm : 1 ≤ M) (a d : Bool) (t u : ℝ) :
    localCF q (M+1) a d t u - localCF q M a d t u =
      (q:ℂ)^(M+1) * (axisTerm a d t u (M+1) - axisTerm a d t u M) := by
  unfold localCF axisTerm
  rw [weighted_split q (show 1 ≤ M+1 by omega),weighted_split q hm,Nat.add_sub_cancel]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [sum_Icc_succ_top (by omega : 1 ≤ k+1), Nat.succ_sub_one]
  simp only [Nat.succ_eq_add_one]
  ring

private lemma phase_change (a : Bool) (t : ℝ) {M : ℕ} (hm : 1 ≤ M) :
    ‖phase (cnt a (M+1)) t - phase (cnt a M) t‖ ≤ |t| := by
  cases a with
  | false =>
    simp [cnt, show M ≠ 0 by omega]
  | true =>
    have he : phase (cnt true (M+1)) t = phase (cnt true M) t * Complex.exp (Complex.I * t) := by
      rw [phase,phase,← Complex.exp_add]
      simp only [cnt, ite_true, Nat.cast_add, Nat.cast_one]
      push_cast
      ring_nf
    rw [he,← mul_sub_one,norm_mul]
    have h : ‖phase (cnt true M) t‖ = 1 := by
      simp [phase,Complex.norm_exp]
    rw [h,one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le

private def leading (q t u : ℝ) : ℂ :=
  1 + (q:ℂ) * ((Complex.exp (Complex.I * t) - 1) + (Complex.exp (Complex.I * u) - 1))

private lemma cf_leading {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    {M : ℕ} (hm : 1 ≤ M) (a d : Bool) (t u : ℝ) :
    ‖localCF q M a d t u - leading q t u‖ ≤ 2*q^2*(|t|+|u|) := by
  suffices h : ‖localCF q M a d t u - leading q t u‖ ≤
      (2*q^2 - 2*q^(M+1))*(|t|+|u|) by
    exact h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity))
  induction M, hm using Nat.le_induction with
  | base =>
    have h : localCF q 1 a d t u = leading q t u := by
      simp only [localCF,leading,Icc_self,sum_singleton,wt, ↓reduceIte,sub_zero,pow_one]
      have h1 (v : Bool) : cnt v 1 = 1 := by cases v <;> simp [cnt]
      simp only [h1,phase,Int.cast_one,one_mul]
      push_cast
      ring
    rw [h,sub_self,norm_zero]
    exact le_of_eq (by ring)
  | succ M hm ih =>
    have hΔ : ‖axisTerm a d t u (M+1) - axisTerm a d t u M‖ ≤ |t|+|u| := by
      rw [axisTerm,axisTerm,add_sub_add_comm]
      exact (norm_add_le _ _).trans (add_le_add (phase_change a t hm) (phase_change d u hm))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (localCF q M a d t u) _).trans ?_
    rw [cf_step q hm,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    refine (add_le_add (mul_le_mul_of_nonneg_left hΔ (by positivity)) ih).trans ?_
    rw [pow_succ q (M+1)]
    have h1 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ q^(M+1) by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ |t|+|u| by positivity)]

private lemma norm_shift (w : ℂ) : ‖1+w‖ ≤ 1+w.re+‖w‖^2/2 := by
  have hw : ‖1+w‖^2 = 1 + ‖w‖^2 + 2*w.re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im]
    ring
  linarith only [hw, sq_nonneg (‖1+w‖-1)]

private lemma cos_upper {t : ℝ} (ht : |t| ≤ π) : cos t ≤ 1-(1:ℝ)/10*t^2 := by
  have hpi : (1:ℝ)/10 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four, pi_pos]
  linarith only [mul_le_mul_of_nonneg_right hpi (sq_nonneg t), cos_le_one_sub_mul_cos_sq ht]

private lemma leading_decay {q : ℝ} (hq : 0 ≤ q) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖leading q t u‖ ≤ 1 - 1/10*q*(t^2+u^2) + 8*q^2 := by
  let w := (q:ℂ) * ((Complex.exp (Complex.I*t) - 1) + (Complex.exp (Complex.I*u) - 1))
  have hw : ‖w‖ ≤ q*4 := by
    unfold w
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hq
    refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
    rw [Complex.norm_exp_I_mul_ofReal,Complex.norm_exp_I_mul_ofReal,norm_one]
    norm_num
  have hre : w.re = q*((cos t - 1) + (cos u - 1)) := by
    simp [w,Complex.exp_re]
  have hs : (cos t - 1) + (cos u - 1) ≤ -(1/10)*(t^2+u^2) := by
    linarith only [cos_upper ht,cos_upper hu]
  refine (norm_shift w).trans ?_
  rw [hre]
  linarith only [mul_le_mul_of_nonneg_left hs hq,pow_le_pow_left₀ (norm_nonneg _) hw 2]

theorem local_decay {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    {M : ℕ} (hm : 2 ≤ M) (a d : Bool) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖localCF q M a d t u‖ ≤ exp (-(1/10 : ℝ)*q*(t^2+u^2)+32*q^2) := by
  have hs : |t|+|u| ≤ 8 := by linarith only [ht,hu,pi_lt_four]
  refine (norm_le_norm_sub_add _ (leading q t u)).trans ?_
  refine (add_le_add (cf_leading hq hq' (by omega : 1 ≤ M) a d t u)
    (leading_decay hq ht hu)).trans ?_
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg q),sq_nonneg q]

private def poly (t : ℝ) : ℂ := Complex.I*(t:ℂ) - (t:ℂ)^2/2

private def Z (q t u : ℝ) : ℂ := (q:ℂ)*(poly t+poly u)

private lemma exp_quad {t : ℝ} (ht : |t| ≤ π) :
    ‖Complex.exp (Complex.I * t) - 1 - poly t‖ ≤ 81*|t|^3 := by
  have h1 : (∑ m ∈ range 3, (Complex.I*(t:ℂ))^m / (m.factorial:ℂ)) = 1 + poly t := by
    norm_num [sum_range_succ, Nat.factorial, mul_pow, Complex.I_sq, poly]
    ring
  have h2 : exp |t| ≤ 81 := by
    refine (exp_le_exp.mpr (show |t| ≤ (4:ℕ) * (1:ℝ) by
      norm_num; linarith only [ht,pi_lt_four])).trans ?_
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_three.le 4).trans (by norm_num)
  rw [sub_sub, ← h1]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real, Real.norm_eq_abs, mul_comm 81]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma leading_quad {q : ℝ} (hq : 0 ≤ q) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖leading q t u - (1 + Z q t u)‖ ≤ 81*q*(|t|^3+|u|^3) := by
  have h : leading q t u - (1 + Z q t u) = (q:ℂ) *
      ((Complex.exp (Complex.I*t) - 1 - poly t) + (Complex.exp (Complex.I*u) - 1 - poly u)) := by
    unfold leading Z
    ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (exp_quad ht) (exp_quad hu))) hq).trans ?_
  exact le_of_eq (by ring)

private lemma poly_bound {t : ℝ} (ht : |t| ≤ π) : ‖poly t‖ ≤ 3*|t| := by
  unfold poly
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.ofReal_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  nlinarith only [mul_le_mul_of_nonneg_right (ht.trans pi_lt_four.le) (abs_nonneg t)]

private lemma Z_bound {q : ℝ} (hq : 0 ≤ q) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖Z q t u‖ ^ 2 ≤ 72*q^2*(|t|+|u|) := by
  have h : ‖Z q t u‖ ≤ q*(3*(|t|+|u|)) := by
    unfold Z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hq,mul_add 3]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (poly_bound ht) (poly_bound hu))) hq
  have hs : |t|+|u| ≤ 8 := by linarith only [ht,hu,pi_lt_four]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ q^2*(|t|+|u|) by positivity)]

private lemma Z_exp_bound {q : ℝ} (hq : 0 ≤ q) (t u : ℝ) :
    ‖Complex.exp (Z q t u)‖ ≤ 1 := by
  rw [Complex.norm_exp, exp_le_one_iff]
  have h : (Z q t u).re = -q*(t^2+u^2)/2 := by
    simp [Z,poly,sq]
    ring
  rw [h]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hq) (by positivity)) (by norm_num)

private lemma exp_remainder {z : ℂ} (h : ‖Complex.exp z‖ ≤ 1) :
    ‖1 + z - Complex.exp z‖ ≤ 3*‖z‖^2 := by
  rw [norm_sub_rev, ← sub_sub]
  by_cases hz : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le hz).trans (by linarith only [sq_nonneg ‖z‖])
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_one]
  nlinarith only [h,hz]

theorem local_approx {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    {M : ℕ} (hm : 2 ≤ M) (a d : Bool) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖localCF q M a d t u - bell q q t * bell q q u‖ ≤
      1000 * (q^2*(|t|+|u|)+q*(|t|^3+|u|^3)) := by
  have h : bell q q t * bell q q u = Complex.exp (Z q t u) := by
    rw [bell,bell,← Complex.exp_add,Z,poly,poly]
    congr 1
    ring
  rw [h]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (leading q t u) _).trans ?_
  have herr := (exp_remainder (Z_exp_bound hq t u)).trans
    (mul_le_mul_of_nonneg_left (Z_bound hq ht hu) (show (0:ℝ) ≤ 3 by norm_num))
  refine (add_le_add (cf_leading hq hq' (by omega : 1 ≤ M) a d t u)
    ((norm_sub_le_norm_sub_add_norm_sub _ (1 + Z q t u) _).trans
      (add_le_add (leading_quad hq ht hu) herr))).trans ?_
  linarith only [show 0 ≤ q^2*(|t|+|u|) by positivity,
    show 0 ≤ q*(|t|^3+|u|^3) by positivity]

end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

def envB (q t u : ℝ) := exp (-(1/10:ℝ)*q*(t^2+u^2)+32*q^2)
def localErr (q t u : ℝ) := exp 2 * 1000 * (q^2*(|t|+|u|)+q*(|t|^3+|u|^3))

private lemma localErr_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1/2)
    {M : ℕ} (hm : 2 ≤ M) (a d : Bool) {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖localCF q M a d t u - targetB q t u‖ ≤ localErr q t u * envB q t u := by
  have h1 : t^2+u^2 ≤ 32 := by
    have h2 := pow_le_pow_left₀ (abs_nonneg _) (ht.trans pi_lt_four.le) 2
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (hu.trans pi_lt_four.le) 2
    rw [sq_abs] at h2 h3
    linarith
  have h4 : 1 ≤ exp 2 * envB q t u := by
    rw [envB,← exp_add,one_le_exp_iff]
    nlinarith [mul_le_mul_of_nonneg_left h1 hq]
  rw [expandB]
  refine (local_approx hq hq' hm a d ht hu).trans ?_
  exact (le_mul_of_one_le_right (by positivity) h4).trans_eq (by unfold localErr;ring)

lemma prod_bound {ι : Type} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2) {M : ℕ} (hm : 2 ≤ M) (a d : Bool)
    {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖freq q M a d t u - targetB (∑ i, q i) t u‖ ≤
      exp 2 * 1000 * ((∑ i, q i^2)*(|t|+|u|)+(∑ i, q i)*(|t|^3+|u|^3)) *
        exp (-(1/10:ℝ)*(∑ i, q i)*(t^2+u^2)+32*(∑ i, q i^2)) := by
  have hg (i : ι) : ‖targetB (q i) t u‖ ≤ envB (q i) t u := by
    rw [normB,envB,exp_le_exp]
    nlinarith [mul_nonneg (hq i).1 (show 0 ≤ t^2+u^2 by positivity)]
  have he (i : ι) : 0 ≤ localErr (q i) t u := by
    have hh := (hq i).1
    unfold localErr
    positivity
  have hb := prod_error (fun i => localCF (q i) M a d t u) (fun i => targetB (q i) t u)
    (fun i => localErr (q i) t u) (fun i => envB (q i) t u) univ
    (fun i => local_decay (hq i).1 (hq i).2 hm a d ht hu) hg he
    (fun i => localErr_bound (hq i).1 (hq i).2 hm a d ht hu)
  rw [prodB] at hb
  refine hb.trans_eq ?_
  simp only [localErr,envB,← Real.exp_sum,sum_add_distrib,← mul_sum,← sum_mul]

private lemma cube_le (t u : ℝ) : |t|^3+|u|^3 ≤ (|t|+|u|)*(t^2+u^2) := by
  rw [pow_succ,pow_succ (|u|),sq_abs,sq_abs]
  linarith [mul_nonneg (abs_nonneg t) (sq_nonneg u),mul_nonneg (abs_nonneg u) (sq_nonneg t)]

lemma prod_scaled {ι : Type} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2) {M : ℕ} (hm : 2 ≤ M) (a d : Bool)
    {t u : ℝ} (ht : |t| ≤ π) (hu : |u| ≤ π) {D W : ℝ} (hd : 1 ≤ D)
    (hw : 2*D ≤ W) (hs : |(∑ i, q i)-W| ≤ D) (hb : (∑ i, q i^2) ≤ D) :
    ‖freq q M a d t u - targetB (∑ i, q i) t u‖ ≤
      (exp 2 * 1000 * (2*D) * exp (32*D)) * (|t|+|u|) * (1+W*(t^2+u^2)) *
        exp (-W*(t^2+u^2)/20) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hs
  have h3 : W/2 ≤ ∑ i, q i := by linarith
  have h4 : (∑ i, q i) ≤ 2*D*W := by nlinarith
  have h5 : (∑ i, q i^2)*(|t|+|u|)+(∑ i, q i)*(|t|^3+|u|^3) ≤
      2*D*(|t|+|u|)+2*D*W*((|t|+|u|)*(t^2+u^2)) := add_le_add
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul h4 (cube_le t u) (by positivity) (by nlinarith))
  have h6 : exp (-(1/10:ℝ)*(∑ i, q i)*(t^2+u^2)+32*(∑ i, q i^2)) ≤
      exp (32*D) * exp (-W*(t^2+u^2)/20) := by
    rw [← exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h3 (show 0 ≤ t^2+u^2 by positivity)]
  refine (prod_bound q hq hm a d ht hu).trans ?_
  have hd' : 0 < D := by linarith
  have hw' : 0 < W := by linarith
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ exp 2 * 1000))
    h6 (by positivity) (by positivity)).trans_eq (by ring)

end
end OgpSj

namespace OgpSj
noncomputable section
open Real

lemma absorb {W K t u : ℝ} (hw : 1 ≤ W) (hk : 0 ≤ K) :
    K * (|t|+|u|) * (1+W*(t^2+u^2)) * exp (-W*(t^2+u^2)/20) ≤
    2500*K / √W * exp (-(1/100:ℝ)*W*t^2) * exp (-(1/100:ℝ)*W*u^2) := by
  have hw' : 0 < W := by linarith
  let X := W*(t^2+u^2)
  have hx : 0 ≤ X := by unfold X; positivity
  have h0 (x : ℝ) : 2 * √W * |x| ≤ 1 + W*x^2 := by
    have h := sq_nonneg (√W * |x| - 1)
    rw [sub_sq, mul_pow, sq_sqrt hw'.le, sq_abs] at h
    linarith
  have h1 : (|t|+|u|) ≤ (1+X) / √W := by
    rw [le_div_iff₀ (by positivity)]
    unfold X
    linarith [h0 t, h0 u]
  have h2 : 1+X ≤ 50 * exp (X/50) := by linarith [add_one_le_exp (X/50)]
  have h3 : (1+X)^2 ≤ 2500 * exp (X/50 + X/50) := by
    refine (pow_le_pow_left₀ (by positivity) h2 2).trans_eq ?_
    rw [exp_add]
    ring
  rw [neg_mul W, show W*(t^2+u^2) = X by rfl]
  calc
    _ ≤ K * ((1+X)/√W) * (1+X) * exp (-X/20) := by gcongr
    _ = K / √W * ((1+X)^2) * exp (-X/20) := by ring
    _ ≤ K / √W * (2500 * exp (X/50 + X/50)) * exp (-X/20) := by gcongr
    _ = _ := by
      rw [show K / √W * (2500 * exp (X/50 + X/50)) =
          2500*K / √W * exp (X/50 + X/50) by ring, mul_assoc, mul_assoc (2500*K / √W),
          ← exp_add, ← exp_add]
      unfold X
      ring_nf

end
end OgpSj

namespace OgpSj
noncomputable section
open Finset Real
open scoped Classical

private lemma change_B {U W D t u : ℝ} (hd : 1 ≤ D)
    (hw : 2*D ≤ W) (hs : |U-W| ≤ D) (ht : |t| ≤ π) (hu : |u| ≤ π) :
    ‖targetB U t u - targetB W t u‖ ≤
      12*D * (|t|+|u|) * (1+W*(t^2+u^2)) * exp (-W*(t^2+u^2)/20) := by
  let E := exp (-W*(t^2+u^2)/20)
  have hu1 := (abs_le.mp hs).1
  have h1 : ‖targetB U t u‖ + ‖targetB W t u‖ ≤ E + E := by
    rw [normB,normB]
    have hp : 0 ≤ t^2+u^2 := by positivity
    exact add_le_add (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right (show W/10 ≤ U by linarith) hp]))
      (exp_le_exp.mpr (by
        linarith [mul_nonneg (show 0 ≤ W by linarith) hp]))
  have h2 : ‖(U:ℂ)*argB t u - (W:ℂ)*argB t u‖ ≤ D * (3*(|t|+|u|)) := by
    rw [← sub_mul, ← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul hs (norm_argB ht hu) (norm_nonneg _) (by linarith)
  have hp : 0 < D := by linarith
  have hw' : 0 < W := by linarith
  have he : 0 < E := exp_pos _
  refine (exp_diff _ _).trans ((mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
    (by positivity) (by positivity)).trans ?_)
  calc
    _ = 12*D * (|t|+|u|) * 1 * E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (by positivity)) he.le

def costB (D : ℝ) := exp 2 * 1000 * (2*D) * exp (32*D) + 12*D

lemma cost_pos {D : ℝ} (hd : 1 ≤ D) : 0 < 2500*costB D := by
  have : 0 < D := by linarith
  unfold costB;positivity

theorem close_freq {ι : Type} [Fintype ι] (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1/2) {M : ℕ} (hm : 2 ≤ M) (a d : Bool)
    {D W : ℝ} (hd : 1 ≤ D) (hw : 2*D ≤ W) (hs : |(∑ i, q i)-W| ≤ D)
    (hb : (∑ i, q i^2) ≤ D) :
    close (freq q M a d) W (2500 * costB D) := by
  intro t u ht hu
  rw [← expandB]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (targetB (∑ i, q i) t u) _).trans ?_
  have hk : 0 ≤ costB D := by
    have : 0 < D := by linarith
    unfold costB;positivity
  refine (add_le_add (prod_scaled q hq hm a d ht hu hd hw hs hb) (change_B hd hw hs ht hu)).trans ?_
  rw [← add_mul,← add_mul,← add_mul]
  exact absorb (by linarith) hk

end
end OgpSj

open Finset Filter Real OgpSj

theorem Conjectures.Goldbach.Ogp04ShortJoint : (
by
  classical
  exact
    ∀ (R : Type) [CommRing R] [IsDedekindDomain R] [CharZero R] (n : ℕ) (b : Module.Basis (Fin n) ℤ R), 0 < n →
    ∀ U : Set (Fin n → ℝ), Bornology.IsBounded U → MeasurableSet U → 0 < MeasureTheory.volume U →
    (∃ s : Finset ((Fin (n-1) → ℝ) → (Fin n → ℝ)), (∀ f ∈ s, ∃ k, LipschitzWith k f) ∧
      frontier U ⊆ ⋃ f ∈ s, f '' Set.Icc 0 1) →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    let L := Real.log X
    let V := Real.log L
    let y := X^(1/(100000*n*V))
    let B := fun z : R => (fun i => (b.repr z i : ℝ) / X^(1/(n : ℝ))) ∈ U
    let S := {z : R | B z ∧ z ≠ 0 ∧ z+1 ≠ 0}
    let W := Real.log (Real.log y)
    let F := fun (a : Bool) (z : R) =>
      let D := (UniqueFactorizationMonoid.factors (Ideal.span ({z} : Set R))).filter (fun p : Ideal R => (Ideal.absNorm p : ℝ) ≤ y)
      ((if a then D.card else D.toFinset.card) : ℤ)
    ∀ (a d : Bool) (i j : ℤ), |((Set.ncard {z ∈ S | F a z = i ∧ F d (z+1) = j} : ℝ)/S.ncard) - Real.exp (-(((i : ℝ)-W)^2+((j : ℝ)-W)^2)/(2*W))/(2*Real.pi*W)| ≤ C/V^(3/2 : ℝ)
) := by
  classical
  intro R _ _ _ n b hn U hU _ hv hb
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  obtain ⟨C,hC,hc⟩ := short_compare b hn U hU hv hb
  obtain ⟨D,hD,hd⟩ := slog R n hn
  obtain ⟨A,hA,ha⟩ := joint_bound (cost_pos hD)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.and hd)
  refine ⟨C + 4*A,N,by positivity,?_⟩
  intro X hx L V y B S W F a d i j
  let q := fun p : OgpSjIdeal.primes R y => 1/(Ideal.absNorm p.val:ℝ)
  obtain ⟨⟨M,hm,hcomp⟩,hw,hvw,hdw,hv1,hl,hs,hsq,hq⟩ := hN X hx
  have hf := close_freq q hq hm a d hD hdw hs hsq
  have hmain := ha W hw _ (freq_cont q M a d) hf i j
  rw [inv_joint,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hmain
  have h1 := hcomp a d (fun l r => l=i ∧ r=j)
  refine (abs_sub_le _ (event q M a d (fun l r => l=i ∧ r=j)) _).trans ?_
  exact (add_le_add h1 hmain).trans (joint_scale hC hA hw hvw hv1 hl)
