import Mathlib

namespace Es2Aux

open Filter Topology

noncomputable def A_G (n : ℕ) : ℂ → ℂ :=
  ((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[n]) (fun w => (w + 1) / (2 * (w - 1)))

noncomputable def A_E (z : ℂ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z)

noncomputable def A_zs (x : ℝ) (N : ℕ) : ℂ :=
  (x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I

theorem A_G_succ (n : ℕ) (w : ℂ) : A_G (n + 1) w = w * deriv (A_G n) w := by
  unfold A_G
  rw [Function.iterate_succ_apply']

theorem A_f_diff : DifferentiableOn ℂ (fun w : ℂ => (w + 1) / (2 * (w - 1))) {w : ℂ | w ≠ 1} := by
  intro w hw
  have hw' : 2 * (w - 1) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hw)
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w + 1) w := by fun_prop
  have h2 : DifferentiableAt ℂ (fun w : ℂ => 2 * (w - 1)) w := by fun_prop
  exact (h1.div h2 hw').differentiableWithinAt

theorem A_G_zero : A_G 0 = fun w : ℂ => (w + 1) / (2 * (w - 1)) := rfl

theorem A_G_diff (n : ℕ) : DifferentiableOn ℂ (A_G n) {w : ℂ | w ≠ 1} := by
  induction n with
  | zero =>
    rw [A_G_zero]
    exact A_f_diff
  | succ n ih =>
    have h1 : A_G (n + 1) = fun w : ℂ => w * deriv (A_G n) w := funext (A_G_succ n)
    rw [h1]
    exact differentiableOn_id.mul (ih.deriv isOpen_ne)

theorem A_E_ne_one_of_im_pos {z : ℂ} (hz : 0 < z.im) : A_E z ≠ 1 := by
  intro h
  have hre : (2 * (Real.pi : ℂ) * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have h1 : ‖A_E z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
    unfold A_E
    rw [Complex.norm_exp, hre]
  have h2 : Real.exp (-(2 * Real.pi * z.im)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.pi_pos
    nlinarith
  rw [h] at h1
  simp at h1
  linarith

theorem A_E_ne_one_real {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : A_E (x : ℂ) ≠ 1 := by
  intro h
  unfold A_E at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have h3 : (x : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]; ring
  have h4 : x = (n : ℝ) := by exact_mod_cast h3
  rw [h4] at hx0 hx1
  have h5 : (0 : ℤ) < n := by exact_mod_cast hx0
  have h6 : n < (1 : ℤ) := by exact_mod_cast hx1
  omega

theorem A_E_hasDerivAt (z : ℂ) :
    HasDerivAt A_E (A_E z * (2 * (Real.pi : ℂ) * Complex.I)) z := by
  have h : HasDerivAt (fun z : ℂ => 2 * (Real.pi : ℂ) * Complex.I * z)
      (2 * (Real.pi : ℂ) * Complex.I) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * (Real.pi : ℂ) * Complex.I)
  exact h.cexp

theorem A_iter (n : ℕ) : ∀ z ∈ UpperHalfPlane.upperHalfPlaneSet,
    iteratedDerivWithin n (fun x : ℂ => (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x))
      UpperHalfPlane.upperHalfPlaneSet z =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) * A_G n (A_E z) := by
  induction n with
  | zero =>
    intro z hz
    have hne : A_E z ≠ 1 := A_E_ne_one_of_im_pos hz
    have h1 : A_E z - 1 ≠ 0 := sub_ne_zero.mpr hne
    have h2 : 1 - A_E z ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hG0 : A_G 0 (A_E z) = (A_E z + 1) / (2 * (A_E z - 1)) := rfl
    simp only [iteratedDerivWithin_zero]
    rw [Complex.cot_pi_eq_exp_ratio, hG0]
    change (Real.pi : ℂ) * ((A_E z + 1) / (Complex.I * (1 - A_E z))) = _
    have h3 : (A_E z + 1) / (Complex.I * (1 - A_E z)) = Complex.I * (A_E z + 1) / (A_E z - 1) := by
      rw [div_eq_div_iff (mul_ne_zero Complex.I_ne_zero h2) h1]
      linear_combination ((A_E z + 1) * (A_E z - 1)) * Complex.I_sq
    rw [h3]
    field_simp
    ring
  | succ n ih =>
    intro z hz
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih z hz),
      derivWithin_of_isOpen UpperHalfPlane.isOpen_upperHalfPlaneSet hz]
    have hne : A_E z ≠ 1 := A_E_ne_one_of_im_pos hz
    have hG : HasDerivAt (A_G n) (deriv (A_G n) (A_E z)) (A_E z) :=
      ((A_G_diff n).differentiableAt (isOpen_ne.mem_nhds hne)).hasDerivAt
    have hc : HasDerivAt
        (fun y : ℂ => (2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) * A_G n (A_E y))
        ((2 * (Real.pi : ℂ) * Complex.I) ^ (n + 1) *
          (deriv (A_G n) (A_E z) * (A_E z * (2 * (Real.pi : ℂ) * Complex.I)))) z :=
      (HasDerivAt.comp z hG (A_E_hasDerivAt z)).const_mul _
    rw [hc.deriv, A_G_succ]
    ring

theorem A_upper (K : ℕ) (hK : 1 ≤ K) (z : ℂ) (hz : 0 < z.im) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E z) =
      (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / (z + n) ^ (K + 1) := by
  rw [← A_iter K z hz]
  exact iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow hK hz

theorem A_bound_summable (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    Summable (fun n : ℤ => 1 / |(n : ℝ) + x| ^ (K + 1)) := by
  have h := (Real.summable_one_div_int_add_rpow x ((K + 1 : ℕ) : ℝ)).mpr (by norm_cast; omega)
  refine h.congr (fun n => ?_)
  rw [Real.rpow_natCast]

theorem A_norm (K : ℕ) (x : ℝ) (n : ℤ) :
    ‖(1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)‖ = 1 / |(n : ℝ) + x| ^ (K + 1) := by
  have h : (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; ring
  rw [h, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_eq_abs]

theorem A_summ_int (K : ℕ) (hK : 1 ≤ K) (x : ℝ) :
    Summable (fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)) := by
  apply Summable.of_norm
  exact (A_bound_summable K hK x).congr (fun n => (A_norm K x n).symm)

theorem A_abs_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (n : ℤ) : (0 : ℝ) < |(n : ℝ) + x| := by
  rw [abs_pos]
  intro h
  have h4 : x = ((-n : ℤ) : ℝ) := by push_cast; linarith
  rw [h4] at hx0 hx1
  have h5 : (0 : ℤ) < -n := by exact_mod_cast hx0
  have h6 : -n < (1 : ℤ) := by exact_mod_cast hx1
  omega

theorem A_real (K : ℕ) (hK : 1 ≤ K) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ)) =
      (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1) := by
  have hzim : ∀ N, 0 < (A_zs x N).im := by
    intro N
    have : (A_zs x N).im = 1 / ((N : ℝ) + 1) := by
      unfold A_zs
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    rw [this]
    positivity
  have hzre : ∀ (N : ℕ) (n : ℤ), (A_zs x N + (n : ℂ)).re = (n : ℝ) + x := by
    intro N n
    unfold A_zs
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, Complex.intCast_re]
    ring
  have hzlim : Tendsto (A_zs x) atTop (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun N : ℕ => (1 / ((N : ℝ) + 1) : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun N : ℕ => ((1 / ((N : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp h0
    have h2 := (h1.mul_const Complex.I).const_add (x : ℂ)
    have h3 : A_zs x = fun N : ℕ => (x : ℂ) + ((1 / ((N : ℝ) + 1) : ℝ) : ℂ) * Complex.I := rfl
    rw [h3]
    convert h2 using 2
    simp
  have hne : A_E (x : ℂ) ≠ 1 := A_E_ne_one_real hx0 hx1
  have hcont : ContinuousAt (A_G K) (A_E (x : ℂ)) :=
    ((A_G_diff K).differentiableAt (isOpen_ne.mem_nhds hne)).continuousAt
  have hEcont : Continuous A_E := by unfold A_E; fun_prop
  have hL : Tendsto
      (fun N => (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (A_zs x N))) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ)))) :=
    (hcont.tendsto.comp ((hEcont.tendsto _).comp hzlim)).const_mul _
  have hR : Tendsto (fun N => ∑' n : ℤ, (1 : ℂ) / (A_zs x N + n) ^ (K + 1)) atTop
      (𝓝 (∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1))) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (N : ℕ) (n : ℤ) => (1 : ℂ) / (A_zs x N + n) ^ (K + 1))
      (g := fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1))
      (bound := fun n : ℤ => 1 / |(n : ℝ) + x| ^ (K + 1))
      (A_bound_summable K hK x) ?_ ?_
    · intro n
      have hx' : ((x : ℂ) + n) ^ (K + 1) ≠ 0 := by
        apply pow_ne_zero
        have h : (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) := by push_cast; ring
        rw [h]
        exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (A_abs_pos hx0 hx1 n))
      have hnum : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) := tendsto_const_nhds
      have hden : Tendsto (fun N : ℕ => (A_zs x N + (n : ℂ)) ^ (K + 1)) atTop
          (𝓝 (((x : ℂ) + (n : ℂ)) ^ (K + 1))) := (hzlim.add_const (n : ℂ)).pow (K + 1)
      exact hnum.div hden hx'
    · filter_upwards with N n
      rw [norm_div, norm_one, norm_pow]
      apply one_div_le_one_div_of_le (pow_pos (A_abs_pos hx0 hx1 n) _)
      apply pow_le_pow_left₀ (abs_nonneg _)
      rw [← hzre N n]
      exact Complex.abs_re_le_norm _
  have hR' := hR.const_mul ((-1) ^ K * (K.factorial : ℂ))
  have heq : (fun N => (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (A_zs x N))) =
      fun N => (-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, (1 : ℂ) / (A_zs x N + n) ^ (K + 1) :=
    funext fun N => A_upper K hK (A_zs x N) (hzim N)
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR'

theorem A_summ_nat (k : ℕ) (hk : 2 ≤ k) (x : ℝ) :
    Summable (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hS := (A_summ_int K (by omega) x).comp_injective Nat.cast_injective
  refine hS.congr (fun m => ?_)
  simp [add_comm]

theorem key (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    ((2 * (Real.pi : ℂ) * Complex.I) ^ k) *
      ((((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) *
        (((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[k - 1]) (fun w => (w + 1) / (2 * (w - 1)))
          (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))))) =
      ∑' m : ℕ, ((1 : ℂ) / (((m : ℂ) + (x : ℂ)) ^ k) +
         ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (x : ℂ)) ^ k)) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have hK : 1 ≤ K := by omega
  have h := A_real K hK x hx0 hx1
  have hS := A_summ_int K hK x
  have hf1 : Summable (fun m : ℕ => (1 : ℂ) / ((x : ℂ) + ((m : ℤ) : ℂ)) ^ (K + 1)) :=
    hS.comp_injective Nat.cast_injective
  have hinj : Function.Injective (fun m : ℕ => -((m : ℤ) + 1)) := by
    intro a b hab
    simpa using hab
  have hf2 : Summable
      (fun m : ℕ => (1 : ℂ) / ((x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ)) ^ (K + 1)) :=
    hS.comp_injective hinj
  have hsplit : ∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1) =
      ∑' m : ℕ, (1 : ℂ) / ((x : ℂ) + ((m : ℤ) : ℂ)) ^ (K + 1) +
      ∑' m : ℕ, (1 : ℂ) / ((x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ)) ^ (K + 1) :=
    tsum_of_nat_of_neg_add_one (f := fun n : ℤ => (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1)) hf1 hf2
  simp only [Nat.add_sub_cancel]
  change (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
    ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) = _
  have hfac : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast K.factorial_ne_zero
  have hsq : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have e1 : (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
      ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) =
      ∑' n : ℤ, (1 : ℂ) / ((x : ℂ) + n) ^ (K + 1) := by
    have e0 : (2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) *
        ((-1 : ℂ) ^ K / (K.factorial : ℂ) * A_G K (A_E (x : ℂ))) =
        (-1 : ℂ) ^ K / (K.factorial : ℂ) *
          ((2 * (Real.pi : ℂ) * Complex.I) ^ (K + 1) * A_G K (A_E (x : ℂ))) := by ring
    rw [e0, h]
    have e00 : (-1 : ℂ) ^ K / (K.factorial : ℂ) *
        ((-1) ^ K * (K.factorial : ℂ) * ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1)) =
        ((-1 : ℂ) ^ K * (-1 : ℂ) ^ K) * ((K.factorial : ℂ) / (K.factorial : ℂ)) *
          ∑' n : ℤ, 1 / ((x : ℂ) + n) ^ (K + 1) := by ring
    rw [e00, hsq, div_self hfac, one_mul, one_mul]
  rw [e1, hsplit, ← hf1.tsum_add hf2]
  refine tsum_congr (fun m => ?_)
  have h1 : ((-1 : ℂ) ^ (K + 1))⁻¹ = (-1) ^ (K + 1) := by rw [← inv_pow]; norm_num
  have e2 : (x : ℂ) + ((m : ℤ) : ℂ) = (m : ℂ) + x := by push_cast; ring
  have e3 : (x : ℂ) + ((-((m : ℤ) + 1) : ℤ) : ℂ) = -((m : ℂ) + 1 - x) := by push_cast; ring
  rw [e2, e3, neg_pow]
  congr 1
  rw [one_div, mul_inv, h1, div_eq_mul_inv]

end Es2Aux

namespace Es2Aux
open Polynomial

noncomputable def G (n : ℕ) : ℂ → ℂ :=
  ((fun (g : ℂ → ℂ) (w : ℂ) => w * deriv g w)^[n]) (fun w => (w + 1) / (2 * (w - 1)))

noncomputable def pQ : ℕ → ℚ[X]
  | 0 => X + C (1/2)
  | (n+1) => -(X^2 + X) * derivative (pQ n)

lemma G_eq (n : ℕ) : ∀ w : ℂ, w ≠ 1 → G n w = aeval ((w-1)⁻¹) (pQ n) := by
  induction n with
  | zero =>
    intro w hw
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    simp only [G, Function.iterate_zero, id, pQ, map_add, aeval_X, aeval_C, eq_ratCast]
    push_cast
    field_simp
    ring
  | succ n ih =>
    intro w hw
    have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw
    have hG : G (n+1) w = w * deriv (G n) w := by
      simp only [G, Function.iterate_succ_apply']
    have hev : G n =ᶠ[nhds w] fun w => aeval ((w-1)⁻¹) (pQ n) := by
      filter_upwards [isOpen_ne.mem_nhds hw] with v hv using ih v hv
    have hd : HasDerivAt (fun w : ℂ => (w-1)⁻¹) (-1 / (w-1)^2) w := by
      have h0 := ((hasDerivAt_id w).sub_const 1).inv h1
      exact h0
    have hp : HasDerivAt (fun y : ℂ => aeval y (pQ n))
        (aeval ((w-1)⁻¹) (derivative (pQ n))) ((w-1)⁻¹) :=
      Polynomial.hasDerivAt_aeval (pQ n) ((w-1)⁻¹)
    have hd2 := HasDerivAt.comp (h₂ := fun y : ℂ => aeval y (pQ n))
      (h := fun w : ℂ => (w-1)⁻¹) w hp hd
    have hd3 : deriv (fun w : ℂ => aeval ((w-1)⁻¹) (pQ n)) w
        = aeval ((w-1)⁻¹) (derivative (pQ n)) * (-1 / (w-1)^2) := hd2.deriv
    rw [hG, hev.deriv_eq, hd3]
    simp only [pQ, map_mul, map_neg, map_add, map_pow, aeval_X]
    generalize aeval ((w-1)⁻¹) (derivative (pQ n)) = P
    field_simp
    ring

noncomputable def T (q : ℕ) : ℚ[X] :=
  C (-(1:ℚ)/q) * ∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, X^i

lemma T_spec (q : ℕ) (hq : 0 < q) (w : ℂ) (hw : w^q = 1) (hw1 : w ≠ 1) :
    aeval w (T q) = (w-1)⁻¹ := by
  have h1 : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  apply eq_inv_of_mul_eq_one_left
  simp only [T, map_mul, aeval_C, map_sum, map_pow, aeval_X]
  have h2 : (∑ j ∈ Finset.range q, ∑ i ∈ Finset.range j, w^i) * (w - 1) = -(q:ℂ) := by
    rw [Finset.sum_mul]
    simp only [geom_sum_mul]
    rw [Finset.sum_sub_distrib]
    have h3 : (∑ j ∈ Finset.range q, w^j) = 0 := by
      have := geom_sum_mul w q
      rw [hw, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right h1
    simp [h3]
  rw [mul_assoc, h2]
  have : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [eq_ratCast]
  push_cast
  field_simp

noncomputable def U (q k : ℕ) : ℚ[X] :=
  (C (((-1:ℚ)^(k-1)) / ((k-1).factorial : ℚ)) * pQ (k-1)).comp (T q)

noncomputable def Rk (k : ℕ) (z : ℂ) : ℂ :=
  (((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) * G (k-1) z

lemma U_spec (q k : ℕ) (hq : 0 < q) (w : ℂ) (hw : w^q = 1) (hw1 : w ≠ 1) :
    aeval w (U q k) = Rk k w := by
  rw [U, aeval_comp, T_spec q hq w hw hw1, map_mul, aeval_C, Rk, G_eq _ w hw1]
  congr 1
  simp

lemma galois (q k : ℕ) (hq : 3 ≤ q) (H : Finset ℕ) (hH : ∀ a ∈ H, 1 ≤ a ∧ a < q)
    (c : ℕ → ℚ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ q)
    (h : ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^a) = 0) (b : ℕ) (hb : b.Coprime q) :
    ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^(a*b)) = 0 := by
  have hq0 : 0 < q := by omega
  have hev : ∀ b : ℕ, b.Coprime q →
      aeval (ζ^b) (∑ a ∈ H, C (c a) * (U q k).comp (X^a)) =
        ∑ a ∈ H, (c a : ℂ) * Rk k (ζ^(a*b)) := by
    intro b hb
    simp only [map_sum, map_mul, aeval_C, aeval_comp, map_pow, aeval_X, eq_ratCast]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [← pow_mul, mul_comm b a]
    congr 1
    apply U_spec q k hq0
    · rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    · intro h1
      have h2 := (hζ.pow_eq_one_iff_dvd _).1 h1
      have h3 : q ∣ a := (hb.symm).dvd_of_dvd_mul_right h2
      have h4 := hH a ha
      have h5 := Nat.le_of_dvd (by omega) h3
      omega
  have h1 : aeval ζ (∑ a ∈ H, C (c a) * (U q k).comp (X^a)) = 0 := by
    have h2 := hev 1 (Nat.coprime_one_left q)
    simp only [pow_one, mul_one] at h2
    rw [h2, h]
  have hmin := minpoly.dvd ℚ ζ h1
  have hζb : IsPrimitiveRoot (ζ^b) q := hζ.pow_of_coprime b hb
  have e1 := Polynomial.cyclotomic_eq_minpoly_rat hζ hq0
  have e2 := Polynomial.cyclotomic_eq_minpoly_rat hζb hq0
  rw [← e1, e2] at hmin
  obtain ⟨W, hW⟩ := hmin
  rw [← hev b hb, hW, map_mul, minpoly.aeval, zero_mul]

lemma card_half (q : ℕ) (hq : 3 ≤ q) :
    2 * ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
  rw [Nat.totient_eq_card_coprime]
  have hdis : Disjoint ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q))
      (((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).image (fun a => q - a)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rw [Finset.mem_image] at hb
    obtain ⟨b, hb, rfl⟩ := hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    have h2 : q = 2 * b := by omega
    have h3 : b ∣ Nat.gcd b q := Nat.dvd_gcd dvd_rfl (h2 ▸ Dvd.intro_left 2 rfl)
    have h4 : Nat.gcd b q = 1 := hb.2
    rw [h4] at h3
    have h5 := Nat.dvd_one.1 h3
    omega
  have hunion : (Finset.range q).filter (fun a => q.Coprime a) =
      ((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)) ∪
      (((Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)).image (fun a => q - a)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at h2
        omega
      by_cases h : a ≤ q / 2
      · left; exact ⟨⟨by omega, h⟩, h2.symm⟩
      · right
        refine ⟨q - a, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        exact (Nat.coprime_self_sub_left h1.le).2 h2.symm
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨b, ⟨⟨h1, h2⟩, h3⟩, rfl⟩)
      · exact ⟨by omega, h3.symm⟩
      · refine ⟨by omega, ?_⟩
        have h4 : b ≤ q := by omega
        exact ((Nat.coprime_self_sub_left h4).2 h3).symm
  rw [hunion, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn, two_mul]
  intro a ha b hb hab
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
  simp only at hab
  omega

noncomputable def zt (q : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (q : ℂ))

noncomputable def A (q k : ℕ) (j : ZMod q) : ℂ :=
  ∑' m : ℕ, (1 : ℂ) / ((m : ℂ) + (j.val : ℂ) / (q : ℂ)) ^ k

noncomputable def Dz (q k : ℕ) (j : ZMod q) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) ^ k * Rk k (zt q ^ j.val)

lemma summA (k : ℕ) (hk : 2 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    Summable (fun m : ℕ => (1 : ℂ) / ((m : ℂ) + (x : ℂ)) ^ k) := by
  rw [← summable_nat_add_iff 1]
  have hs : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) := by
    have h0 := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine h0.congr fun m => ?_
    push_cast
    rfl
  refine Summable.of_norm_bounded hs fun m => ?_
  have h1 : ((↑(m + 1) : ℂ) + (x : ℂ)) = (((m : ℝ) + 1 + x : ℝ) : ℂ) := by push_cast; ring
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  rw [h1, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1 + x) ^ k :=
    le_trans (pow_le_pow_right₀ (by linarith) hk) (pow_le_pow_left₀ (by positivity) (by linarith) k)
  exact one_div_le_one_div_of_le (by positivity) h2

lemma charsum (q k : ℕ) [NeZero q] (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * A q k j = (q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hk1 : (1 : ℝ) < ((k : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast hk
  have hs := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hk1
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [LSeries, Nat.sumByResidueClasses hs q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ m : ℕ, LSeries.term (fun n : ℕ => χ (n : ZMod q)) k (j.val + q * m) =
      χ j / (q : ℂ) ^ k * ((1 : ℂ) / ((m : ℂ) + (j.val : ℂ) / (q : ℂ)) ^ k) := by
    intro m
    rw [LSeries.term_of_ne_zero' hk0, Complex.cpow_natCast]
    have e0 : ((↑(j.val + q * m) : ℕ) : ZMod q) = j := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have e1 : (m : ℂ) + (j.val : ℂ) / (q : ℂ) = ((↑(j.val + q * m) : ℕ) : ℂ) / (q : ℂ) := by
      push_cast
      field_simp
      ring
    rw [e0, e1, div_pow, one_div_div, div_mul_div_comm, mul_comm (χ j), mul_div_mul_left _ _ (pow_ne_zero k hq0)]
  simp_rw [hterm]
  have hqk : (q : ℂ) ^ k ≠ 0 := pow_ne_zero k hq0
  rw [tsum_mul_left, A, ← mul_assoc]
  congr 1
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hqk, mul_one]

lemma Dz_eq (q k : ℕ) [NeZero q] (hk : 2 ≤ k) (j : ZMod q) (hj : j ≠ 0) :
    Dz q k j = A q k j + (-1) ^ k * A q k (-j) := by
  have hq0 : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
  have hjpos : 0 < j.val := Nat.pos_of_ne_zero (by rwa [Ne, ZMod.val_eq_zero])
  have hjlt : j.val < q := ZMod.val_lt j
  have hjr : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.2 hjpos
  have hx0 : (0 : ℝ) < (j.val : ℝ) / q := by positivity
  have hx1 : (j.val : ℝ) / q < 1 := by
    rw [div_lt_one hq0]; exact_mod_cast hjlt
  have hkey := key k hk ((j.val : ℝ) / q) hx0 hx1
  have s1 := summA k hk ((j.val : ℝ) / q) hx0.le
  have s2 := summA k hk (1 - (j.val : ℝ) / q) (by linarith)
  have hX : ((((j.val : ℝ) / q : ℝ)) : ℂ) = (j.val : ℂ) / (q : ℂ) := by push_cast; rfl
  have hX2 : (((1 - (j.val : ℝ) / q : ℝ)) : ℂ) = 1 - (j.val : ℂ) / (q : ℂ) := by push_cast; rfl
  rw [hX] at hkey s1
  rw [hX2] at s2
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j.val : ℂ) / (q : ℂ))) = zt q ^ j.val := by
    rw [zt, ← Complex.exp_nat_mul]; congr 1; ring
  rw [he] at hkey
  have hneg : (((-j).val : ℕ) : ℂ) / (q : ℂ) = 1 - (j.val : ℂ) / (q : ℂ) := by
    simp only [ZMod.neg_val, hj, ↓reduceIte]
    rw [Nat.cast_sub hjlt.le]; field_simp
  refine Eq.trans hkey ?_
  have e : ∀ m : ℕ, ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (j.val : ℂ) / (q : ℂ)) ^ k) =
      (-1) ^ k * ((1 : ℂ) / ((m : ℂ) + (1 - (j.val : ℂ) / (q : ℂ))) ^ k) := by
    intro m
    rw [mul_one_div, add_sub_assoc]
  simp_rw [e]
  rw [Summable.tsum_add s1 (s2.mul_left _), tsum_mul_left, A, A, hneg]

lemma charsumD (q k : ℕ) [NeZero q] (hq : 3 ≤ q) (hk : 2 ≤ k) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * Dz q k j =
      (1 + (-1) ^ k * χ (-1)) * ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) := by
  have : Fact (1 < q) := ⟨by omega⟩
  have h0 : χ 0 = 0 := χ.map_nonunit not_isUnit_zero
  have h1 : ∀ j : ZMod q, χ j * Dz q k j = χ j * A q k j + (-1) ^ k * (χ j * A q k (-j)) := by
    intro j
    by_cases hj : j = 0
    · subst hj; simp [h0]
    · rw [Dz_eq q k hk j hj]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, charsum q k hk χ]
  have h2 : ∑ j : ZMod q, χ j * A q k (-j) =
      χ (-1) * ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) := by
    rw [← charsum q k hk χ, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun j => ?_
    simp only [Equiv.neg_apply]
    rw [← mul_assoc, ← map_mul, neg_one_mul, neg_neg]
  rw [h2]; ring

lemma neg_inv_unit (q : ℕ) (u : (ZMod q)ˣ) : (-(u : ZMod q))⁻¹ = -(u : ZMod q)⁻¹ := by
  rw [← Units.val_neg, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_neg, Units.val_neg]

lemma core (q k : ℕ) (hq : 3 ≤ q) (hk : 2 ≤ k) (c : ℕ → ℚ)
    (h : ∑ a ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q),
      (c a : ℂ) * Rk k (zt q ^ a) = 0) :
    ∀ a0 ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q), c a0 = 0 := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  have hHmem : ∀ a ∈ (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q),
      1 ≤ a ∧ a ≤ q / 2 ∧ Nat.Coprime a q := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha
    exact ⟨ha.1.1, ha.1.2, ha.2⟩
  generalize hHdef : (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q) = H at h hHmem ⊢
  have hζ : IsPrimitiveRoot (zt q) q := Complex.isPrimitiveRoot_exp q (by omega)
  have hstar := galois q k hq H
    (fun a ha => ⟨(hHmem a ha).1, by have := (hHmem a ha).2.1; omega⟩) c (zt q) hζ h
  have hss : ∀ u : (ZMod q)ˣ, ∑ a ∈ H, (c a : ℂ) * Dz q k ((a : ZMod q) * u) = 0 := by
    intro u
    have h1 := hstar (u : ZMod q).val (ZMod.val_coe_unit_coprime u)
    have h2 : ∀ a : ℕ, Dz q k ((a : ZMod q) * u) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k * Rk k (zt q ^ (a * (u : ZMod q).val)) := by
      intro a
      have h3 : ((a : ZMod q) * (u : ZMod q)).val = (a * (u : ZMod q).val) % q := by
        rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
      rw [Dz, h3, ← pow_eq_pow_mod _ hζ.pow_eq_one]
    simp_rw [h2]
    have h4 : ∑ a ∈ H, (c a : ℂ) * ((2 * (Real.pi : ℂ) * Complex.I) ^ k *
        Rk k (zt q ^ (a * (u : ZMod q).val))) =
        (2 * (Real.pi : ℂ) * Complex.I) ^ k * ∑ a ∈ H, (c a : ℂ) *
          Rk k (zt q ^ (a * (u : ZMod q).val)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [h4, h1, mul_zero]
  have hχ : ∀ χ : DirichletCharacter ℂ q,
      (1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹) = 0 := by
    intro χ
    have hL : (q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) ?_
      refine DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ ?_
      rw [Complex.natCast_re]; exact_mod_cast hk
    have hS : ∑ j : ZMod q, χ j * ∑ a ∈ H, (c a : ℂ) * Dz q k ((a : ZMod q) * j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : IsUnit j
      · obtain ⟨u, rfl⟩ := hj
        rw [hss u, mul_zero]
      · rw [χ.map_nonunit hj, zero_mul]
    have hT : ∀ a ∈ H, ∑ j : ZMod q, χ j * Dz q k ((a : ZMod q) * j) =
        χ ((a : ZMod q)⁻¹) * ((1 + (-1) ^ k * χ (-1)) *
          ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k)) := by
      intro a ha
      obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
      rw [← hu, ZMod.inv_coe_unit, ← charsumD q k hq hk χ, Finset.mul_sum]
      refine Fintype.sum_equiv (Units.mulLeft u) _ _ fun j => ?_
      rw [Units.mulLeft_apply, ← mul_assoc, ← map_mul, ← mul_assoc, ← Units.val_mul,
        inv_mul_cancel, Units.val_one, one_mul]
    have hS2 : (∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) * (1 + (-1) ^ k * χ (-1)) *
        ((q : ℂ) ^ k * LSeries (fun n : ℕ => χ (n : ZMod q)) k) = 0 := by
      rw [← hS]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      have e : ∑ j : ZMod q, χ j * ((c a : ℂ) * Dz q k ((a : ZMod q) * j)) =
          (c a : ℂ) * ∑ j : ZMod q, χ j * Dz q k ((a : ZMod q) * j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hT a ha]; ring
    rcases mul_eq_zero.1 hS2 with h3 | h3
    · rw [mul_comm]; exact h3
    · exact absurd h3 hL
  intro a0 ha0
  have hfin : ∑ χ : DirichletCharacter ℂ q, χ (a0 : ZMod q) *
      ((1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) = 0 :=
    Finset.sum_eq_zero fun χ _ => by rw [hχ χ, mul_zero]
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ (a0 : ZMod q) *
      ((1 + (-1) ^ k * χ (-1)) * ∑ a ∈ H, (c a : ℂ) * χ ((a : ZMod q)⁻¹)) =
      ∑ a ∈ H, (c a : ℂ) * (χ ((a : ZMod q)⁻¹) * χ (a0 : ZMod q) +
        (-1) ^ k * (χ ((-(a : ZMod q))⁻¹) * χ (a0 : ZMod q))) := by
    intro χ
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
    rw [← hu, neg_inv_unit, ← neg_one_mul ((u : ZMod q)⁻¹), map_mul]
    ring
  simp_rw [hterm] at hfin
  rw [Finset.sum_comm] at hfin
  have hsum : ∀ a ∈ H, ∑ χ : DirichletCharacter ℂ q, (c a : ℂ) *
      (χ ((a : ZMod q)⁻¹) * χ (a0 : ZMod q) +
        (-1) ^ k * (χ ((-(a : ZMod q))⁻¹) * χ (a0 : ZMod q))) =
      (c a : ℂ) * (if a = a0 then (q.totient : ℂ) else 0) := by
    intro a ha
    have hu := (ZMod.isUnit_iff_coprime a q).2 (hHmem a ha).2.2
    have ha' := hHmem a ha
    have ha0' := hHmem a0 ha0
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu.neg]
    have e1 : ((a : ZMod q) = (a0 : ZMod q)) ↔ a = a0 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e2 : ¬ (-(a : ZMod q) = (a0 : ZMod q)) := by
      intro h
      have h1 : ((a0 + a : ℕ) : ZMod q) = 0 := by rw [Nat.cast_add, ← h]; ring
      rw [ZMod.natCast_eq_zero_iff] at h1
      have h2 := Nat.le_of_dvd (by omega) h1
      have h3 : q = a * 2 := by omega
      have h4 : a ∣ Nat.gcd a q := Nat.dvd_gcd dvd_rfl ⟨2, h3⟩
      have h5 : Nat.gcd a q = 1 := ha'.2.2
      rw [h5] at h4
      have h6 := Nat.dvd_one.1 h4
      omega
    simp only [e2, ↓reduceIte, mul_zero, add_zero, e1]
  rw [Finset.sum_congr rfl hsum] at hfin
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', ha0, ↓reduceIte] at hfin
  have hφ : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.totient_pos.2 (by omega)).ne'
  exact_mod_cast (mul_eq_zero.1 hfin).resolve_right hφ

end Es2Aux

theorem Conjectures.Erdos.Ms20Wc1ChowlaMilnorSameParityCotangentQRank : (∀ (q k : ℕ),
  3 ≤ q → 2 ≤ k →
  let op : (ℂ → ℂ) → (ℂ → ℂ) := fun g w => w * deriv g w
  let R_cot : ℂ → ℂ := fun z =>
    (((-1 : ℂ) ^ (k - 1)) / (Nat.factorial (k - 1) : ℂ)) *
      ((op^[k - 1]) (fun w => (w + 1) / (2 * (w - 1))) z)
  let halfUnits : Finset ℕ := (Finset.Icc 1 (q / 2)).filter (fun a => Nat.Coprime a q)
  let zeta : ℕ → ℂ := fun a =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ))
  2 * halfUnits.card = Nat.totient q ∧
  (∀ a ∈ halfUnits,
    ((2 * (Real.pi : ℂ) * Complex.I) ^ k) * R_cot (zeta a) =
      ∑' m : ℕ,
        ((1 : ℂ) / (((m : ℂ) + (a : ℂ) / (q : ℂ)) ^ k) +
         ((-1 : ℂ) ^ k) / (((m : ℂ) + 1 - (a : ℂ) / (q : ℂ)) ^ k))) ∧
  LinearIndependent ℚ (fun a : ↥halfUnits => R_cot (zeta a.val))) := by
  intro q k hq hk op R_cot halfUnits zeta
  have hR : ∀ z, R_cot z = Es2Aux.Rk k z := fun z => rfl
  have hz : ∀ a : ℕ, zeta a = Es2Aux.zt q ^ a := by
    intro a
    show Complex.exp _ = Complex.exp _ ^ a
    rw [← Complex.exp_nat_mul]; congr 1; ring
  refine ⟨Es2Aux.card_half q hq, ?_, ?_⟩
  · intro a ha
    have ha3 := Finset.mem_filter.1 ha
    have ha' := Finset.mem_Icc.1 ha3.1
    have har : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.2 (by omega)
    have hqr : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 (by omega)
    have hx0 : (0 : ℝ) < (a : ℝ) / q := by positivity
    have hx1 : (a : ℝ) / q < 1 := by
      rw [div_lt_one hqr]
      have : a < q := by omega
      exact_mod_cast this
    have hkey := Es2Aux.key k hk ((a : ℝ) / q) hx0 hx1
    have e : ((((a : ℝ) / q : ℝ)) : ℂ) = (a : ℂ) / (q : ℂ) := by push_cast; rfl
    have e2 : 2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) / (q : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) / (q : ℂ) := by ring
    rw [e, e2] at hkey
    exact hkey
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hc : ∀ j : ↥halfUnits,
        (fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) j.val = g j := by
      intro j
      simp only [j.2, ↓reduceDIte, Subtype.coe_eta]
    have h1 : ∑ a ∈ halfUnits,
        (((fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) a : ℚ) : ℂ) *
          Es2Aux.Rk k (Es2Aux.zt q ^ a) = 0 := by
      rw [← Finset.sum_coe_sort halfUnits (fun a : ℕ =>
        (((fun a : ℕ => if h : a ∈ halfUnits then g ⟨a, h⟩ else 0) a : ℚ) : ℂ) *
          Es2Aux.Rk k (Es2Aux.zt q ^ a)), ← hg]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc j, Rat.smul_def, hz, hR]
    have h2 := Es2Aux.core q k hq hk _ h1 i.val i.2
    exact (hc i).symm.trans h2
