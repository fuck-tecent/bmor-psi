import Mathlib

/- A half-plane estimate for comparing two logarithmic derivatives.
   The pole at one is removed before applying Phragmen-Lindelof.
   Only the decay on the real ray is required. -/
noncomputable section
namespace Fermat529.HalfPlane
open Complex Filter Metric
open scoped Topology

def Right (F : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ F z ∧ 0 < (F z).re

lemma cayley {z : ℂ} (hz : 0 < z.re) {t : ℝ} (ht : 0 < t) :
    ‖z - t‖ ≤ ‖z + t‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
  nlinarith

lemma harnack {F : ℂ → ℂ} (h : Right F) {t : ℝ} (ht : F (11 / 10) = t) :
    ‖F 1‖ ≤ 7 / 5 * t := by
  have hp : 0 < t := by
    have h' := (h (11 / 10) (by norm_num)).2
    rwa [ht, ofReal_re] at h'
  let g := fun z => (F z - t) / (F z + t)
  have hball {z : ℂ} (hz : z ∈ ball (11 / 10 : ℂ) (3 / 5)) : 1 / 2 < z.re := by
    rw [mem_ball, dist_eq_norm] at hz
    have he := (abs_re_le_norm _).trans_lt hz
    norm_num at he
    linarith [(abs_lt.mp he).1]
  have hd : DifferentiableOn ℂ g (ball (11 / 10) (3 / 5)) := by
    intro z hz
    obtain ⟨hd,hp'⟩ := h z (hball hz)
    have hn : F z + t ≠ 0 := by
      intro he
      have := congrArg re he
      simp only [add_re, ofReal_re, zero_re] at this
      linarith
    exact ((hd.sub_const _).div (hd.add_const _) hn).differentiableWithinAt
  have hg : g (11 / 10) = 0 := by simp [g,ht]
  have hm : Set.MapsTo g (ball (11 / 10) (3 / 5)) (closedBall (g (11 / 10)) 1) := by
    intro z hz
    rw [hg,mem_closedBall_zero_iff]
    dsimp [g]
    rw [norm_div]
    exact div_le_one_of_le₀ (cayley (h z (hball hz)).2 hp) (norm_nonneg _)
  have he : dist (1 : ℂ) (11 / 10) = 1 / 10 := by
    rw [dist_eq_norm, show (1 : ℂ) - 11 / 10 = ((-1 / 10 : ℝ) : ℂ) by norm_num,
      norm_real, Real.norm_eq_abs]
    norm_num
  have hb := dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (1 : ℂ) ∈ ball (11 / 10) (3 / 5) by rw [mem_ball, he]; norm_num)
  rw [he, hg, dist_zero_right] at hb
  have hn : F 1 + t ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, ofReal_re, zero_re] at this
    linarith [(h 1 (by norm_num)).2]
  change ‖(F 1 - t) / (F 1 + t)‖ ≤ _ at hb
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hn)] at hb
  have ha := norm_sub_norm_le (F 1) (t:ℂ)
  have hc := norm_add_le (F 1) (t:ℂ)
  rw [Complex.norm_of_nonneg hp.le] at ha hc
  linarith

/-- An exponential weight that is bounded far along the positive real axis
can be transported to the pole without losing the uniform boundary bound. -/
theorem transfer {f : ℂ → ℂ} {C L : ℝ} (hL : 0 ≤ L)
    (hd : ∀ z : ℂ, 1 / 2 < z.re → DifferentiableAt ℂ f z)
    (hb : ∀ z : ℂ, 1 / 2 < z.re → ‖f z‖ ≤ C)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x → Real.exp (L*x) * ‖f x‖ ≤ A) :
    Real.exp (L/2) * ‖f 1‖ ≤ C := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 1 (by norm_num))
  obtain ⟨A,hA⟩ := hr
  have step (a : ℝ) (ha : 1 / 2 < a) (ha' : a < 1) :
      Real.exp (L*(1-a)) * ‖f 1‖ ≤ C := by
    let g := fun z : ℂ => Complex.exp (L * z) * f (z + a)
    have hn (z : ℂ) : ‖g z‖ = Real.exp (L * z.re) * ‖f (z + a)‖ := by
      rw [show g z = _ from rfl,norm_mul,norm_exp,re_ofReal_mul]
    have hg : DiffContOnCl ℂ g {z | 0 < z.re} := by
      apply DifferentiableOn.diffContOnCl
      intro z hz
      have hz' : 0 ≤ z.re :=
        closure_minimal (show {w : ℂ | 0 < w.re} ⊆ {w : ℂ | 0 ≤ w.re} from fun w hw => (show 0 < w.re from hw).le)
          (isClosed_le continuous_const continuous_re) hz
      have hf := hd (z+a) (by rw [add_re, ofReal_re]; linarith)
      exact (((differentiableAt_id.const_mul (L : ℂ)).cexp).mul
        (hf.comp z (differentiableAt_id.add_const _))).differentiableWithinAt
    have h := PhragmenLindelof.right_half_plane_of_bounded_on_real
      (z := ((1-a : ℝ) : ℂ)) (C := C) hg
    have h' : ‖g ((1-a : ℝ) : ℂ)‖ ≤ C := by
      apply h
      · refine ⟨1, by norm_num, L, Asymptotics.IsBigO.of_bound C ?_⟩
        refine eventually_inf_principal.mpr (Eventually.of_forall fun z (hz : 0 < z.re) => ?_)
        rw [hn, Real.rpow_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), mul_comm C]
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (re_le_norm z) hL))
          (hb _ (by rw [add_re, ofReal_re]; linarith)) (norm_nonneg _) (Real.exp_pos _).le
      · apply isBoundedUnder_of_eventually_le (a := A)
        filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
        rw [hn,ofReal_re,←ofReal_add]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith : x ≤ x+a) hL)) (norm_nonneg _)).trans
          (hA _ (by linarith))
      · intro y
        rw [hn,re_ofReal_mul,I_re,mul_zero,mul_zero,Real.exp_zero,one_mul]
        exact hb _ (by simpa using ha)
      · rw [ofReal_re]; linarith
    rw [hn,ofReal_re,←ofReal_add,sub_add_cancel,ofReal_one] at h'
    exact h'
  rw [show L/2 = L*(1-1/2) by ring]
  apply le_of_tendsto (f := fun a : ℝ => Real.exp (L*(1-a)) * ‖f 1‖)
    (x := 𝓝[>] (1/2 : ℝ)) (by exact ContinuousWithinAt.tendsto (by fun_prop))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (1/2 : ℝ) < 1))]
    with a ha ha' using step a ha ha'


def kernel (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((z - 1) / z) * (F z - G z) - 1 / z) / ((F z + 130) * (G z + 130))

lemma shift {u : ℂ} (hu : 0 < u.re) : 130 ≤ ‖u + 130‖ := by
  apply le_trans _ (re_le_norm _)
  norm_num
  linarith

lemma shift_ne {u : ℂ} (hu : 0 < u.re) : u + 130 ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 130).trans_le (shift hu))

lemma separation {u v : ℂ} (hu : 0 < u.re) (hv : 0 < v.re) :
    130 * ‖u - v‖ ≤ ‖u + 130‖ * ‖v + 130‖ := by
  have ha : ‖u - 130‖ ≤ ‖u + 130‖ := by
    simpa using cayley hu (show (0 : ℝ) < 130 by norm_num)
  have hb : ‖v - 130‖ ≤ ‖v + 130‖ := by
    simpa using cayley hv (show (0 : ℝ) < 130 by norm_num)
  have he := norm_sub_le ((u-130)*(v+130)) ((v-130)*(u+130))
  rw [show (u-130)*(v+130)-(v-130)*(u+130) = 260*(u-v) by ring,
    norm_mul,norm_mul,norm_mul] at he
  norm_num at he
  nlinarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v+130)),
    mul_le_mul_of_nonneg_right hb (norm_nonneg (u+130))]

lemma blaschke {z : ℂ} (hz : 1 / 2 < z.re) : ‖(z - 1) / z‖ ≤ 1 := by
  rw [norm_div]
  apply div_le_one_of_le₀ _ (norm_nonneg _)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, one_re, one_im]
  nlinarith

lemma kernel_bound {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : ‖kernel F G z‖ ≤ 132 / 16900 := by
  have hu := (hf z hz).2
  have hv := (hg z hz).2
  have hp := mul_le_mul (shift hu) (shift hv) (by norm_num) (norm_nonneg _)
  have h1 : ‖1 / z‖ ≤ 2 := by
    rw [norm_div,norm_one]
    have h := hz.trans_le (re_le_norm z)
    rw [div_le_iff₀ (by linarith : 0 < ‖z‖)]
    linarith
  unfold kernel
  rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have h2 := mul_le_of_le_one_left (norm_nonneg (F z - G z)) (blaschke hz)
  linarith [separation hu hv]

lemma kernel_diff {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    (z : ℂ) (hz : 1/2 < z.re) : DifferentiableAt ℂ (kernel F G) z := by
  obtain ⟨hf',hu⟩ := hf z hz
  obtain ⟨hg',hv⟩ := hg z hz
  have hn : z ≠ 0 := by rintro rfl; norm_num at hz
  have he := mul_ne_zero (shift_ne hu) (shift_ne hv)
  unfold kernel
  fun_prop (disch := assumption)


/-- A pole of residue one cannot be hidden by two positive real part functions
whose difference away from the pole is supported beyond the indicated norm. -/
theorem pole {F G : ℂ → ℂ} (hf : Right F) (hg : Right G)
    {u v : ℝ} (hu : F (11/10) = u) (hv : G (11/10) = v) (hs : u + v ≤ 185)
    (hr : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 500000 * x) * ‖F x - G x - 1 / ((x : ℂ)-1)‖ ≤ A) : False := by
  obtain ⟨A,hA⟩ := hr
  have ht : ∃ A : ℝ, ∀ x : ℝ, 2 ≤ x →
      Real.exp (Real.log 500000 * x) * ‖kernel F G x‖ ≤ A := by
    refine ⟨A,fun x hx => le_trans ?_ (hA x hx)⟩
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hz : 1 / 2 < (x:ℂ).re := by rw [ofReal_re]; linarith
    have hn : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr (by linarith)
    have hn' : (x:ℂ) - 1 ≠ 0 := by
      rw [sub_ne_zero,Ne,ofReal_eq_one]
      linarith
    unfold kernel
    have he : ((x:ℂ)-1)/x * (F x - G x) - 1/x =
        ((x:ℂ)-1)/x * (F x - G x - 1/((x:ℂ)-1)) := by field_simp
    rw [he,norm_div,norm_mul,norm_mul]
    have hd := mul_le_mul (shift (hf x hz).2) (shift (hg x hz).2)
      (by norm_num) (norm_nonneg _)
    exact (div_le_self (by positivity) (by linarith)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (blaschke hz))
  have hh := transfer (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 500000))
    (kernel_diff hf hg) (kernel_bound hf hg) ht
  rw [Real.exp_half,Real.exp_log (by norm_num : (0:ℝ) < 500000)] at hh
  have hv' : ‖kernel F G 1‖ = 1 / (‖F 1 + 130‖ * ‖G 1 + 130‖) := by
    simp [kernel]
  have hp := mul_le_mul (shift (hf 1 (by norm_num)).2)
    (shift (hg 1 (by norm_num)).2) (by norm_num) (norm_nonneg _)
  rw [hv',←mul_div_assoc,mul_one,div_le_iff₀ (by linarith)] at hh
  have hsum : ‖F 1 + 130‖ + ‖G 1 + 130‖ ≤ 520 := by
    have ha := norm_add_le (F 1) 130
    have hb := norm_add_le (G 1) 130
    norm_num at ha hb
    linarith [harnack hf hu, harnack hg hv]
  have hprod : ‖F 1 + 130‖ * ‖G 1 + 130‖ ≤ 67600 := by
    nlinarith [sq_nonneg (‖F 1 + 130‖ - ‖G 1 + 130‖),
      pow_le_pow_left₀ (by positivity) hsum 2]
  have : (700 : ℝ) ≤ Real.sqrt 500000 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  linarith

end Fermat529.HalfPlane
end
