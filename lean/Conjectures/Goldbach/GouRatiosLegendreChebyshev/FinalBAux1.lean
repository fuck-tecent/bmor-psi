import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalDefs
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.Explicit

/-!
Auxiliary lemmas for the second differences of the explicit integrands:
mean value bounds for `x ↦ x ^ (s + 1)`, conjugation symmetry, and tail integrals.
-/

namespace GouLegendre

namespace FB

open Complex MeasureTheory

noncomputable section

/-! ### Mean value bounds for complex powers of positive reals -/

/-- Mean value inequality for a complex power of a positive real base. -/
lemma cpow_sub_le {A x y : ℝ} (hA : 0 < A) (hx : A ≤ x) (hy : A ≤ y) {w : ℂ} (hw : w ≠ 0)
    (hre : w.re ≤ 1) :
    ‖(y : ℂ) ^ w - (x : ℂ) ^ w‖ ≤ ‖w‖ * A ^ (w.re - 1) * ‖y - x‖ := by
  have hderiv : ∀ u ∈ Set.Ici A, HasDerivWithinAt (fun v : ℝ => (v : ℂ) ^ w)
      (w * (u : ℂ) ^ (w - 1)) (Set.Ici A) u := fun u hu =>
    (hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hA hu).ne' hw).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ici A, ‖w * (u : ℂ) ^ (w - 1)‖ ≤ ‖w‖ * A ^ (w.re - 1) := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hA hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hA hu (by linarith))
      (norm_nonneg _)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici A) hx hy

/-- Second difference bound for a complex power (mean value inequality twice). -/
lemma second_diff_cpow_le {A a b Θ : ℝ} (hA : 0 < A) (ha : A ≤ a) (hb : A ≤ b) (hΘ : 0 ≤ Θ)
    {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0) (hre : s.re ≤ 1) :
    ‖((b + Θ : ℝ) : ℂ) ^ (s + 1) - (b : ℂ) ^ (s + 1) - ((a + Θ : ℝ) : ℂ) ^ (s + 1) +
        (a : ℂ) ^ (s + 1)‖ ≤ ‖s + 1‖ * (‖s‖ * A ^ (s.re - 1) * Θ) * ‖b - a‖ := by
  have hderiv : ∀ u ∈ Set.Ici A, HasDerivWithinAt
      (fun v : ℝ => ((v + Θ : ℝ) : ℂ) ^ (s + 1) - (v : ℂ) ^ (s + 1))
      ((s + 1) * ((u + Θ : ℝ) : ℂ) ^ (s + 1 - 1) - (s + 1) * (u : ℂ) ^ (s + 1 - 1))
      (Set.Ici A) u := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hA hu
    have huΘ : u + Θ ≠ 0 := (by linarith : (0 : ℝ) < u + Θ).ne'
    have h1 : HasDerivAt (fun v : ℝ => ((v + Θ : ℝ) : ℂ) ^ (s + 1))
        ((s + 1) * ((u + Θ : ℝ) : ℂ) ^ (s + 1 - 1)) u :=
      HasDerivAt.comp_add_const u Θ (hasDerivAt_ofReal_cpow_const huΘ hs1)
    have h2 : HasDerivAt (fun v : ℝ => (v : ℂ) ^ (s + 1))
        ((s + 1) * (u : ℂ) ^ (s + 1 - 1)) u := hasDerivAt_ofReal_cpow_const hu0.ne' hs1
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ u ∈ Set.Ici A,
      ‖(s + 1) * ((u + Θ : ℝ) : ℂ) ^ (s + 1 - 1) - (s + 1) * (u : ℂ) ^ (s + 1 - 1)‖ ≤
        ‖s + 1‖ * (‖s‖ * A ^ (s.re - 1) * Θ) := by
    intro u hu
    have hu' : A ≤ u := hu
    have h := cpow_sub_le hA hu' (by linarith : A ≤ u + Θ) hs hre
    have hn : ‖u + Θ - u‖ = Θ := by
      rw [add_sub_cancel_left, Real.norm_of_nonneg hΘ]
    rw [hn] at h
    rw [add_sub_cancel_right, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Ici A)
    ha hb
  have heq : ((b + Θ : ℝ) : ℂ) ^ (s + 1) - (b : ℂ) ^ (s + 1) - ((a + Θ : ℝ) : ℂ) ^ (s + 1) +
      (a : ℂ) ^ (s + 1) = (((b + Θ : ℝ) : ℂ) ^ (s + 1) - (b : ℂ) ^ (s + 1)) -
        (((a + Θ : ℝ) : ℂ) ^ (s + 1) - (a : ℂ) ^ (s + 1)) := by ring
  rw [heq]
  exact key

lemma norm_four_le {X Y Z W : ℂ} {B : ℝ} (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hZ : ‖Z‖ ≤ B)
    (hW : ‖W‖ ≤ B) : ‖X - Y - Z + W‖ ≤ 4 * B := by
  have e1 := norm_add_le (X - Y - Z) W
  have e2 := norm_sub_le (X - Y) Z
  have e3 := norm_sub_le X Y
  linarith

/-! ### The second difference of `x ↦ x ^ (s + 1)` on the line -/

/-- The second difference of `x ↦ x ^ (s + 1)` at `s = d + i t`. -/
def Nfun (d a₁ b₁ Θ t : ℝ) : ℂ :=
  ((b₁ + Θ : ℝ) : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) - (b₁ : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) -
    ((a₁ + Θ : ℝ) : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) + (a₁ : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1)

lemma Nfun_norm_le_small {d a₁ b₁ Θ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (t : ℝ) :
    ‖Nfun d a₁ b₁ Θ t‖ ≤ ‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖ *
      (Θ * (b₁ - a₁) * a₁ ^ (d - 1)) := by
  have h := second_diff_cpow_le (A := a₁) (a := a₁) (b := b₁) (Θ := Θ) ha₁ le_rfl hab hΘ
    (expl_line_ne_zero hd t) (expl_line_add_one_ne_zero hd t)
    (by rw [expl_line_re]; exact hd1)
  rw [expl_line_re, Real.norm_of_nonneg (sub_nonneg.mpr hab)] at h
  unfold Nfun
  refine h.trans (le_of_eq ?_)
  ring

lemma Nfun_norm_le_large {d a₁ b₁ Θ : ℝ} (hd : 0 < d) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (t : ℝ) :
    ‖Nfun d a₁ b₁ Θ t‖ ≤ 4 * (b₁ + Θ) ^ (d + 1) := by
  have hb : 0 < b₁ := lt_of_lt_of_le ha₁ hab
  have hd' : 0 ≤ d + 1 := by linarith
  have h1 : ‖((b₁ + Θ : ℝ) : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1)‖ ≤ (b₁ + Θ) ^ (d + 1) := by
    rw [expl_norm_cpow (by linarith)]
  have h2 : ‖(b₁ : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1)‖ ≤ (b₁ + Θ) ^ (d + 1) := by
    rw [expl_norm_cpow hb]
    exact Real.rpow_le_rpow hb.le (by linarith) hd'
  have h3 : ‖((a₁ + Θ : ℝ) : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1)‖ ≤ (b₁ + Θ) ^ (d + 1) := by
    rw [expl_norm_cpow (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by linarith) hd'
  have h4 : ‖(a₁ : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1)‖ ≤ (b₁ + Θ) ^ (d + 1) := by
    rw [expl_norm_cpow ha₁]
    exact Real.rpow_le_rpow ha₁.le (by linarith) hd'
  unfold Nfun
  exact norm_four_le h1 h2 h3 h4

/-! ### Lower bounds for the linear factors -/

lemma abs_le_norm_line (d t : ℝ) : |t| ≤ ‖(d : ℂ) + (t : ℂ) * I‖ := by
  have h := Complex.abs_im_le_norm ((d : ℂ) + (t : ℂ) * I)
  rwa [expl_line_im] at h

lemma abs_le_norm_line_add_one (d t : ℝ) : |t| ≤ ‖(d : ℂ) + (t : ℂ) * I + 1‖ := by
  have h := Complex.abs_im_le_norm ((d : ℂ) + (t : ℂ) * I + 1)
  rwa [expl_line_add_one_im] at h

lemma abs_le_norm_line_sub_one (d t : ℝ) : |t| ≤ ‖(d : ℂ) + (t : ℂ) * I - 1‖ := by
  have h := Complex.abs_im_le_norm ((d : ℂ) + (t : ℂ) * I - 1)
  rwa [Complex.sub_im, expl_line_im, Complex.one_im, sub_zero] at h

lemma one_sub_le_norm_line_sub_one (d t : ℝ) : 1 - d ≤ ‖(d : ℂ) + (t : ℂ) * I - 1‖ := by
  have h := Complex.abs_re_le_norm ((d : ℂ) + (t : ℂ) * I - 1)
  rw [Complex.sub_re, expl_line_re, Complex.one_re] at h
  have h' := neg_abs_le (d - 1)
  linarith

/-! ### The second differences in closed form -/

lemma d2E_eq (d a₁ b₁ Θ t : ℝ) :
    d2E d a₁ b₁ Θ t = Zl ((d : ℂ) + (t : ℂ) * I) * Nfun d a₁ b₁ Θ t /
      (((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)) := by
  unfold d2E explicitIntegrand Nfun
  ring

/-- Second difference of the pole integrand. -/
def d2P (d a₁ b₁ Θ t : ℝ) : ℂ :=
  poleIntegrand d (b₁ + Θ) t - poleIntegrand d b₁ t - poleIntegrand d (a₁ + Θ) t +
    poleIntegrand d a₁ t

lemma d2P_eq (d a₁ b₁ Θ t : ℝ) :
    d2P d a₁ b₁ Θ t = Nfun d a₁ b₁ Θ t /
      (((d : ℂ) + (t : ℂ) * I - 1) * ((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)) := by
  unfold d2P poleIntegrand Nfun
  ring

lemma d2P_norm_le_small {d a₁ b₁ Θ : ℝ} (hd : 0 < d) (hd1 : d < 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) (t : ℝ) :
    ‖d2P d a₁ b₁ Θ t‖ ≤ Θ * (b₁ - a₁) * a₁ ^ (d - 1) / (1 - d) := by
  have hN := Nfun_norm_le_small hd hd1.le ha₁ hab hΘ t
  have hs : 0 < ‖(d : ℂ) + (t : ℂ) * I‖ := norm_pos_iff.mpr (expl_line_ne_zero hd t)
  have hs1 : 0 < ‖(d : ℂ) + (t : ℂ) * I + 1‖ :=
    norm_pos_iff.mpr (expl_line_add_one_ne_zero hd t)
  have hm := one_sub_le_norm_line_sub_one d t
  have h1d : 0 < 1 - d := by linarith
  have hm0 : 0 < ‖(d : ℂ) + (t : ℂ) * I - 1‖ := lt_of_lt_of_le h1d hm
  have hX : 0 ≤ Θ * (b₁ - a₁) * a₁ ^ (d - 1) :=
    mul_nonneg (mul_nonneg hΘ (sub_nonneg.mpr hab)) (Real.rpow_nonneg ha₁.le _)
  rw [d2P_eq, norm_div, norm_mul, norm_mul,
    div_le_div_iff₀ (mul_pos (mul_pos hm0 hs) hs1) h1d]
  calc ‖Nfun d a₁ b₁ Θ t‖ * (1 - d)
      ≤ (‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖ *
          (Θ * (b₁ - a₁) * a₁ ^ (d - 1))) * ‖(d : ℂ) + (t : ℂ) * I - 1‖ :=
        mul_le_mul hN hm h1d.le (mul_nonneg (mul_nonneg hs.le hs1.le) hX)
    _ = Θ * (b₁ - a₁) * a₁ ^ (d - 1) * (‖(d : ℂ) + (t : ℂ) * I - 1‖ *
          ‖(d : ℂ) + (t : ℂ) * I‖ * ‖(d : ℂ) + (t : ℂ) * I + 1‖) := by ring

lemma d2P_norm_le_large {d a₁ b₁ Θ : ℝ} (hd : 0 < d) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 ≤ Θ) {t : ℝ} (ht : t ≠ 0) :
    ‖d2P d a₁ b₁ Θ t‖ ≤ 4 * (b₁ + Θ) ^ (d + 1) / |t| ^ 3 := by
  have hN := Nfun_norm_le_large hd ha₁ hab hΘ t
  have ht' : 0 < |t| := abs_pos.mpr ht
  have h0 := abs_le_norm_line_sub_one d t
  have h1 := abs_le_norm_line d t
  have h2 := abs_le_norm_line_add_one d t
  have hB : 0 ≤ (b₁ + Θ) ^ (d + 1) := Real.rpow_nonneg (by linarith) _
  have hden : |t| ^ 3 ≤ ‖(d : ℂ) + (t : ℂ) * I - 1‖ * ‖(d : ℂ) + (t : ℂ) * I‖ *
      ‖(d : ℂ) + (t : ℂ) * I + 1‖ := by
    calc |t| ^ 3 = |t| * |t| * |t| := by ring
      _ ≤ ‖(d : ℂ) + (t : ℂ) * I - 1‖ * ‖(d : ℂ) + (t : ℂ) * I‖ *
          ‖(d : ℂ) + (t : ℂ) * I + 1‖ :=
        mul_le_mul (mul_le_mul h0 h1 ht'.le (norm_nonneg _)) h2 ht'.le
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [d2P_eq, norm_div, norm_mul, norm_mul]
  exact div_le_div₀ (mul_nonneg (by norm_num) hB) hN (pow_pos ht' 3) hden

/-! ### Continuity and conjugation symmetry of the explicit integrand -/

lemma explicitIntegrand_continuous (hRH : RiemannHypothesis) {d x : ℝ} (hd : 1 / 2 < d)
    (hd1 : d < 1) (hx : 0 < x) : Continuous (explicitIntegrand d x) := by
  have hd0 : 0 < d := by linarith
  have hne : ∀ t : ℝ, ((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1) ≠ 0 := fun t =>
    mul_ne_zero (expl_line_ne_zero hd0 t) (expl_line_add_one_ne_zero hd0 t)
  have h : Continuous fun t : ℝ =>
      Zl ((d : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((d : ℂ) + (t : ℂ) * I + 1) /
        (((d : ℂ) + (t : ℂ) * I) * ((d : ℂ) + (t : ℂ) * I + 1)) :=
    ((Zl_line_continuous hRH hd hd1).mul (expl_cpow_continuous hx d)).div (by fun_prop) hne
  exact h

lemma line_neg (d t : ℝ) :
    (d : ℂ) + ((-t : ℝ) : ℂ) * I = (starRingEnd ℂ) ((d : ℂ) + (t : ℂ) * I) := by
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma explicit_conj_aux {x : ℝ} (hx : 0 < x) (s : ℂ) :
    Zl ((starRingEnd ℂ) s) * (x : ℂ) ^ ((starRingEnd ℂ) s + 1) /
        ((starRingEnd ℂ) s * ((starRingEnd ℂ) s + 1)) =
      (starRingEnd ℂ) (Zl s * (x : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have hpow : (x : ℂ) ^ ((starRingEnd ℂ) s + 1) = (starRingEnd ℂ) ((x : ℂ) ^ (s + 1)) := by
    have h1 : (starRingEnd ℂ) s + 1 = (starRingEnd ℂ) (s + 1) := by rw [map_add, map_one]
    have harg : ((x : ℂ)).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]
      exact Real.pi_ne_zero.symm
    rw [h1, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  rw [Zl_conj, hpow]
  simp only [map_div₀, map_mul, map_add, map_one]

lemma explicitIntegrand_neg {d x : ℝ} (hx : 0 < x) (t : ℝ) :
    explicitIntegrand d x (-t) = (starRingEnd ℂ) (explicitIntegrand d x t) := by
  unfold explicitIntegrand
  rw [line_neg]
  exact explicit_conj_aux hx _

lemma d2E_neg {d a₁ b₁ Θ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (t : ℝ) :
    d2E d a₁ b₁ Θ (-t) = (starRingEnd ℂ) (d2E d a₁ b₁ Θ t) := by
  have e1 := explicitIntegrand_neg (d := d) (x := b₁ + Θ) (by linarith) t
  have e2 := explicitIntegrand_neg (d := d) (x := b₁) (by linarith) t
  have e3 := explicitIntegrand_neg (d := d) (x := a₁ + Θ) (by linarith) t
  have e4 := explicitIntegrand_neg (d := d) (x := a₁) ha₁ t
  unfold d2E
  rw [e1, e2, e3, e4, map_add, map_sub, map_sub]

/-! ### Integrals of the second differences -/

lemma d2E_integral (hRH : RiemannHypothesis) {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) :
    ∫ t : ℝ, d2E d a₁ b₁ Θ t =
      (∫ t : ℝ, explicitIntegrand d (b₁ + Θ) t) - (∫ t : ℝ, explicitIntegrand d b₁ t) -
        (∫ t : ℝ, explicitIntegrand d (a₁ + Θ) t) + ∫ t : ℝ, explicitIntegrand d a₁ t := by
  have h1 := explicitIntegrand_integrable hRH hd hd1 (x := b₁ + Θ) (by linarith)
  have h2 := explicitIntegrand_integrable hRH hd hd1 (x := b₁) (by linarith)
  have h3 := explicitIntegrand_integrable hRH hd hd1 (x := a₁ + Θ) (by linarith)
  have h4 := explicitIntegrand_integrable hRH hd hd1 ha₁
  have e : ∀ t : ℝ, d2E d a₁ b₁ Θ t = explicitIntegrand d (b₁ + Θ) t -
      explicitIntegrand d b₁ t - explicitIntegrand d (a₁ + Θ) t + explicitIntegrand d a₁ t :=
    fun t => rfl
  have h12 : Integrable (fun t : ℝ => explicitIntegrand d (b₁ + Θ) t -
      explicitIntegrand d b₁ t) := h1.sub h2
  have h123 : Integrable (fun t : ℝ => explicitIntegrand d (b₁ + Θ) t -
      explicitIntegrand d b₁ t - explicitIntegrand d (a₁ + Θ) t) := h12.sub h3
  rw [integral_congr_ae (ae_of_all _ e), integral_add h123 h4, integral_sub h12 h3,
    integral_sub h1 h2]

lemma d2P_integrable {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) : Integrable (d2P d a₁ b₁ Θ) := by
  have h1 := poleIntegrand_integrable hd hd1 (x := b₁ + Θ) (by linarith)
  have h2 := poleIntegrand_integrable hd hd1 (x := b₁) (by linarith)
  have h3 := poleIntegrand_integrable hd hd1 (x := a₁ + Θ) (by linarith)
  have h4 := poleIntegrand_integrable hd hd1 ha₁
  have e : d2P d a₁ b₁ Θ = fun t : ℝ => poleIntegrand d (b₁ + Θ) t -
      poleIntegrand d b₁ t - poleIntegrand d (a₁ + Θ) t + poleIntegrand d a₁ t := rfl
  rw [e]
  exact ((h1.sub h2).sub h3).add h4

lemma d2P_integral {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) :
    ∫ t : ℝ, d2P d a₁ b₁ Θ t =
      (∫ t : ℝ, poleIntegrand d (b₁ + Θ) t) - (∫ t : ℝ, poleIntegrand d b₁ t) -
        (∫ t : ℝ, poleIntegrand d (a₁ + Θ) t) + ∫ t : ℝ, poleIntegrand d a₁ t := by
  have h1 := poleIntegrand_integrable hd hd1 (x := b₁ + Θ) (by linarith)
  have h2 := poleIntegrand_integrable hd hd1 (x := b₁) (by linarith)
  have h3 := poleIntegrand_integrable hd hd1 (x := a₁ + Θ) (by linarith)
  have h4 := poleIntegrand_integrable hd hd1 ha₁
  have e : ∀ t : ℝ, d2P d a₁ b₁ Θ t = poleIntegrand d (b₁ + Θ) t -
      poleIntegrand d b₁ t - poleIntegrand d (a₁ + Θ) t + poleIntegrand d a₁ t :=
    fun t => rfl
  have h12 : Integrable (fun t : ℝ => poleIntegrand d (b₁ + Θ) t -
      poleIntegrand d b₁ t) := h1.sub h2
  have h123 : Integrable (fun t : ℝ => poleIntegrand d (b₁ + Θ) t -
      poleIntegrand d b₁ t - poleIntegrand d (a₁ + Θ) t) := h12.sub h3
  rw [integral_congr_ae (ae_of_all _ e), integral_add h123 h4, integral_sub h12 h3,
    integral_sub h1 h2]

lemma D2J_eq {d a₁ b₁ Θ : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) :
    D2J d a₁ b₁ Θ = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, d2P d a₁ b₁ Θ t := by
  rw [d2P_integral hd hd1 ha₁ hab hΘ]
  unfold D2J Jfun
  ring

/-! ### Tail integrals -/

/-- A cubic decay bound gives a quadratic bound for the tail integral. -/
lemma tail_cube_bound {g : ℝ → ℂ} {T L : ℝ} (hT : 0 < T)
    (hg : ∀ t : ℝ, T < t → ‖g t‖ ≤ L / |t| ^ 3) :
    ‖∫ t in Set.Ioi T, g t‖ ≤ L / T ^ 2 / 2 := by
  have hexp : (-3 : ℝ) < -1 := by norm_num
  have hgint : IntegrableOn (fun t : ℝ => L * t ^ (-3 : ℝ)) (Set.Ioi T) :=
    Integrable.const_mul (integrableOn_Ioi_rpow_of_lt hexp hT) L
  have hbound : ∀ᵐ t ∂(volume.restrict (Set.Ioi T)), ‖g t‖ ≤ L * t ^ (-3 : ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t ht => ?_)
    have ht' : T < t := ht
    have ht0 : 0 < t := hT.trans ht'
    have h := hg t ht'
    rw [abs_of_pos ht0] at h
    have e : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
      rw [Real.rpow_neg ht0.le, ← Real.rpow_natCast]
      norm_num
    rw [e, ← div_eq_mul_inv]
    exact h
  have h := norm_integral_le_of_norm_le hgint hbound
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hexp hT] at h
  refine h.trans (le_of_eq ?_)
  have e : T ^ ((-3 : ℝ) + 1) = (T ^ 2)⁻¹ := by
    rw [show ((-3 : ℝ) + 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hT.le, Real.rpow_two]
  rw [e, show ((-3 : ℝ) + 1) = -(2 : ℝ) by norm_num]
  have hT2 : T ^ 2 ≠ 0 := (pow_pos hT 2).ne'
  field_simp

/-- A uniform bound near the origin and a cubic decay bound give a bound for the integral
over the whole line. -/
lemma norm_integral_le_three {f : ℝ → ℂ} {T K L : ℝ} (hf : Integrable f) (hT : 0 < T)
    (hsmall : ∀ t : ℝ, ‖f t‖ ≤ K) (hlarge : ∀ t : ℝ, t ≠ 0 → ‖f t‖ ≤ L / |t| ^ 3) :
    ‖∫ t : ℝ, f t‖ ≤ 2 * T * K + L / T ^ 2 := by
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := -T)
    (hf.integrableOn (s := Set.Iic (-T))) (hf.integrableOn (s := Set.Ioi (-T)))
  have h2 := intervalIntegral.integral_interval_add_Ioi (a := -T) (b := T)
    (hf.integrableOn (s := Set.Ioi (-T))) (hf.integrableOn (s := Set.Ioi T))
  have h3 : ‖∫ t in Set.Ioi T, f t‖ ≤ L / T ^ 2 / 2 :=
    tail_cube_bound hT (fun t ht => hlarge t (hT.trans ht).ne')
  have h4 : ‖∫ t in Set.Iic (-T), f t‖ ≤ L / T ^ 2 / 2 := by
    rw [← integral_comp_neg_Ioi T f]
    refine tail_cube_bound hT (fun t ht => ?_)
    have h := hlarge (-t) (neg_ne_zero.mpr (hT.trans ht).ne')
    rwa [abs_neg] at h
  have h5 : ‖∫ t in (-T)..T, f t‖ ≤ K * |T - (-T)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hsmall t)
  have h6 : |T - (-T)| = 2 * T := by
    rw [sub_neg_eq_add, abs_of_pos (by linarith)]
    ring
  rw [h6] at h5
  rw [← h1, ← h2]
  calc ‖(∫ t in Set.Iic (-T), f t) + ((∫ t in (-T)..T, f t) + ∫ t in Set.Ioi T, f t)‖
      ≤ ‖∫ t in Set.Iic (-T), f t‖ + (‖∫ t in (-T)..T, f t‖ + ‖∫ t in Set.Ioi T, f t‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L / T ^ 2 / 2 + (K * (2 * T) + L / T ^ 2 / 2) := add_le_add h4 (add_le_add h5 h3)
    _ = 2 * T * K + L / T ^ 2 := by ring

/-- Pointwise bound of the second difference on the tail `t ≥ 1`. -/
lemma tail_pointwise {d a₁ b₁ Θ CF ε' t : ℝ} (hd : 1 / 2 < d) (hd1 : d < 1) (ha₁ : 0 < a₁)
    (hab : a₁ ≤ b₁) (hΘ : 0 < Θ) (hε' : 0 ≤ ε') (hε'2 : ε' ≤ 1 / 2)
    (hF : ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ ≤ CF * (1 + |t|) ^ ε') (hCF : 0 ≤ CF) (ht : 1 ≤ t)
    (hlarge : ‖d2E d a₁ b₁ Θ t‖ ≤
      ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (4 * (b₁ + Θ) ^ (d + 1) / t ^ 2)) :
    ‖d2E d a₁ b₁ Θ t‖ ≤ 8 * CF * (b₁ + Θ) ^ (d + 1) * t ^ (ε' - 2) := by
  have ht0 : 0 < t := by linarith
  have hB : 0 ≤ (b₁ + Θ) ^ (d + 1) := Real.rpow_nonneg (by linarith) _
  rw [abs_of_pos ht0] at hF
  have h2 : (1 + t) ^ ε' ≤ 2 * t ^ ε' := by
    calc (1 + t) ^ ε' ≤ (2 * t) ^ ε' := Real.rpow_le_rpow (by linarith) (by linarith) hε'
      _ = 2 ^ ε' * t ^ ε' := Real.mul_rpow (by norm_num) ht0.le
      _ ≤ 2 * t ^ ε' := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht0.le _)
        calc (2 : ℝ) ^ ε' ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one 2
  have h3 : t ^ (ε' - 2) = t ^ ε' / t ^ 2 := by
    rw [Real.rpow_sub ht0, Real.rpow_two]
  have hq : 0 ≤ 4 * (b₁ + Θ) ^ (d + 1) / t ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) hB) (sq_nonneg t)
  calc ‖d2E d a₁ b₁ Θ t‖
      ≤ ‖Zl ((d : ℂ) + (t : ℂ) * I)‖ * (4 * (b₁ + Θ) ^ (d + 1) / t ^ 2) := hlarge
    _ ≤ (CF * (2 * t ^ ε')) * (4 * (b₁ + Θ) ^ (d + 1) / t ^ 2) :=
        mul_le_mul_of_nonneg_right (hF.trans (mul_le_mul_of_nonneg_left h2 hCF)) hq
    _ = 8 * CF * (b₁ + Θ) ^ (d + 1) * t ^ (ε' - 2) := by
        rw [h3]
        ring

end

end FB

end GouLegendre
