import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorCore
import Conjectures.Goldbach.HeathBrown1979RiemannZetaFourthMomentPowerSaving.ShiftedDivisorOsc2D
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SumOverResidueClass

namespace HeathBrown1979

open Real Complex MeasureTheory Set Filter Asymptotics
open scoped BigOperators Topology ContDiff FourierTransform

noncomputable section

/-- The scaled mixed partials of a compactly supported test. Only derivatives through
order three are used in estimates; joint `C⁴` also allows Poisson summation in a parameter. -/
structure WeilBoxAmplitude (M R B : ℝ) (F : ℝ → ℝ → ℂ) where
  jet : ℕ → ℕ → ℝ → ℝ → ℂ
  jet_zero : jet 0 0 = F
  smooth : ContDiff ℝ 4 (Function.uncurry F)
  continuous : ∀ i j, i + j ≤ 3 → Continuous (Function.uncurry (jet i j))
  dx : ∀ i, i < 3 → ∀ x r, HasDerivAt (fun t => jet i 0 t r) (jet (i+1) 0 x r) x
  dr : ∀ i j, i + j < 3 → ∀ x r, HasDerivAt (jet i j x) (jet i (j+1) x r) r
  vanish : ∀ i j, i + j ≤ 3 → ∀ x r, (x ∉ Ioo (M/2) (4*M) ∨ r ∉ Ioo (R/2) (4*R)) →
    jet i j x r = 0
  bound : ∀ i j, i + j ≤ 3 → ∀ x r, ‖jet i j x r‖ ≤ B / (M ^ i * R ^ j)

private abbrev unitBox := Set.Icc (1/2 : ℝ) 4

/-- The rescaled double Fourier integral. Its two linear parameters have their actual signs. -/
def weilBoxKernel (F : ℝ → ℝ → ℂ) (c p s : ℝ) : ℂ :=
  ∫ r in (1/2 : ℝ)..4, ∫ x in (1/2 : ℝ)..4,
    ((r⁻¹ : ℝ) : ℂ) * F x r * Complex.exp (((c/x + p*x/r + s*r : ℝ) : ℂ) * Complex.I)

private lemma wb_phase (a b : ℝ) :
    Complex.exp (((a+b : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) := by
  rw [← Complex.exp_add, Complex.ofReal_add, add_mul]

private lemma wb_int {f : ℝ → ℂ} {D : ℝ} (hb : ∀ x ∈ unitBox, ‖f x‖ ≤ D) :
    ‖∫ x in (1/2 : ℝ)..4, f x‖ ≤ D * (7/2) := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D) (fun x hx =>
    hb x (Ioc_subset_Icc_self (by
      simpa only [Set.uIoc_of_le (by norm_num : (1/2 : ℝ) ≤ 4)] using hx)))).trans_eq ?_
  norm_num

private lemma wb_inv {r : ℝ} (hr : r ∈ unitBox) : ‖((r⁻¹ : ℝ) : ℂ)‖ ≤ 2 := by
  have hr0 : 0 < r := by linarith [hr.1]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), inv_eq_one_div]
  exact (div_le_iff₀ hr0).mpr (by linarith [hr.1])

private lemma wb_bound {B : ℝ} {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude 1 1 B F)
    {i j : ℕ} (h : i+j ≤ 3) (x r : ℝ) : ‖H.jet i j x r‖ ≤ B := by
  simpa using H.bound i j h x r

private lemma wb_nonneg {B : ℝ} {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude 1 1 B F) :
    0 ≤ B := (norm_nonneg _).trans (wb_bound H (i := 0) (j := 0) (by decide) 0 0)

private lemma wb_trivial {F : ℝ → ℝ → ℂ} {B : ℝ} (H : WeilBoxAmplitude 1 1 B F) (c p s : ℝ) :
    ‖weilBoxKernel F c p s‖ ≤ 25*B := by
  have hB := wb_nonneg H
  have hF (x r : ℝ) : ‖F x r‖ ≤ B := H.jet_zero ▸ wb_bound H (i:=0) (j:=0) (by decide) x r
  apply (wb_int (D := 2*B*(7/2)) ?_).trans (by linarith)
  intro r hr
  apply wb_int
  intro x _
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact mul_le_mul (wb_inv hr) (hF x r) (norm_nonneg _) (by norm_num)

private lemma wb_x_ibp {F : ℝ → ℝ → ℂ} {B c p s μ : ℝ} (H : WeilBoxAmplitude 1 1 B F)
    (hμ : 0 < μ) (hc : |c| / 4 ≤ 4*μ)
    (hd : ∀ x ∈ unitBox, ∀ r ∈ unitBox, μ ≤ |-(c/x^2) + p/r|) :
    ‖weilBoxKernel F c p s‖ ≤ 10^33 * B / μ^3 := by
  have hB := wb_nonneg H
  have hfor (r : ℝ) (hr : r ∈ unitBox) :
      ‖∫ x in (1/2 : ℝ)..4, F x r * Complex.exp (((c/x - (-p/r)*x : ℝ) : ℂ) * Complex.I)‖
      ≤ 10^30 * 2 * (8*B) / (2*μ)^3 := by
    rw [← H.jet_zero]
    apply osc_1d_inv_lin_ibp3_bound (x1:=1/2) (x2:=4) (L := 2) (M0 := 8*B)
      (a:=c) (b:=-p/r) (u:= fun x => H.jet 0 0 x r)
      (u1 := fun x => H.jet 1 0 x r) (u2 := fun x => H.jet 2 0 x r)
      (u3 := fun x => H.jet 3 0 x r) (by norm_num) (by norm_num) (by positivity) hμ
      (by norm_num) (by norm_num)
    · intro x hx
      simpa only [neg_div, sub_neg_eq_add] using hd x hx r hr
    · norm_num at hc ⊢; exact hc
    · exact fun x _ => H.dx 0 (by decide) x r
    · exact fun x _ => H.dx 1 (by decide) x r
    · exact fun x _ => H.dx 2 (by decide) x r
    · exact ((H.continuous 3 0 (by decide)).comp (continuous_id.prodMk continuous_const)).continuousOn
    · constructor <;> apply H.vanish 0 0 (by decide) <;> left <;> norm_num
    · constructor <;> apply H.vanish 1 0 (by decide) <;> left <;> norm_num
    · constructor <;> apply H.vanish 2 0 (by decide) <;> left <;> norm_num
    · exact fun x _ => (wb_bound H (i:=0) (j:=0) (by decide) x r).trans (by linarith)
    · exact fun x _ => (wb_bound H (i:=1) (j:=0) (by decide) x r).trans (by linarith)
    · exact fun x _ => (wb_bound H (i:=2) (j:=0) (by decide) x r).trans (by linarith)
    · exact fun x _ => (wb_bound H (i:=3) (j:=0) (by decide) x r).trans (by linarith)
  unfold weilBoxKernel
  refine (wb_int (D:=2 * (10^30 * 2 * (8*B) / (2*μ)^3)) ?_).trans ?_
  · intro r hr
    have he (x : ℝ) : c/x + p*x/r + s*r = (c/x - (-p/r)*x) + s*r := by ring
    simp_rw [he, wb_phase]
    have hfac (x : ℝ) :
        ((r⁻¹ : ℝ) : ℂ) * F x r * (Complex.exp (((c/x - (-p/r)*x : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((s*r : ℝ) : ℂ) * Complex.I)) =
        (((r⁻¹ : ℝ) : ℂ) * Complex.exp (((s*r : ℝ) : ℂ) * Complex.I)) *
          (F x r * Complex.exp (((c/x - (-p/r)*x : ℝ) : ℂ) * Complex.I)) := by ring
    simp_rw [hfac]
    rw [intervalIntegral.integral_const_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul (wb_inv hr) (hfor r hr) (norm_nonneg _) (by norm_num)
  · field_simp
    nlinarith

private lemma wb_stationary {F : ℝ → ℝ → ℂ} {B c p s : ℝ}
    (H : WeilBoxAmplitude 1 1 B F) (hc : 0 ≤ c) (hp : 0 < p) :
    ‖weilBoxKernel F c p s‖ ≤ 10^13 * B / (1+c) := by
  have h := osc_2d_hyperbola_xq_bound
    (x1:=1/2) (x2:=4) (q1:=1/2) (q2:=4) (M:=1) (Q:=1) (γ:=c) (α:=-p) (β:=-s)
    (M0:=B) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc (by linarith) (wb_nonneg H)
    (F:=H.jet 0 0) (Fx:=H.jet 1 0) (Fq:=H.jet 0 1) (Fxx:=H.jet 2 0) (Fxq:=H.jet 1 1)
    (fun x r bad => H.vanish 0 0 (by decide) x r (by
      rcases bad with hx | hr
      · exact Or.inl (fun h => hx (Ioo_subset_Icc_self (by simpa using h)))
      · exact Or.inr (fun h => hr (Ioo_subset_Icc_self (by simpa using h)))))
    (H.continuous 0 0 (by decide)) (H.continuous 1 0 (by decide))
    (H.continuous 0 1 (by decide)) (H.continuous 2 0 (by decide)) (H.continuous 1 1 (by decide))
    (H.dx 0 (by decide)) (H.dr 0 0 (by decide)) (H.dx 1 (by decide)) (H.dr 1 0 (by decide))
    (wb_bound H (i:=0) (j:=0) (by decide))
    (by simpa using wb_bound H (i:=1) (j:=0) (by decide))
    (by simpa using wb_bound H (i:=0) (j:=1) (by decide))
    (by simpa using wb_bound H (i:=2) (j:=0) (by decide))
    (by simpa using wb_bound H (i:=1) (j:=1) (by decide))
  simpa only [weilBoxKernel, H.jet_zero, neg_mul, neg_div, sub_neg_eq_add, div_one, mul_div_assoc,
    one_div, mul_right_comm, div_eq_mul_inv, inv_one, mul_one, one_mul] using h

private lemma wb_r_ibp_inner {F : ℝ → ℝ → ℂ} {B a b μ : ℝ} (H : WeilBoxAmplitude 1 1 B F)
    (x : ℝ) (hμ : 0 < μ) (ha : |a| / 4 ≤ 4*μ)
    (hd : ∀ r ∈ unitBox, μ ≤ |-(a/r^2) - b|) :
    ‖∫ r in (1/2 : ℝ)..4, ((r⁻¹ : ℝ) : ℂ) * F x r *
      Complex.exp (((a/r - b*r : ℝ) : ℂ) * Complex.I)‖ ≤ 10^34 * B / μ^3 := by
  have hB := wb_nonneg H
  let v : ℝ → ℂ := fun r => ((r⁻¹ : ℝ) : ℂ)
  let J := fun j => H.jet 0 j x
  have dv (r : ℝ) (hr : r ∈ unitBox) : HasDerivAt v (-(v r)^2) r := by
    have hr0 : r ≠ 0 := by linarith [hr.1]
    convert ((hasDerivAt_id r).inv hr0).ofReal_comp using 1 <;>
      simp [v, inv_pow, div_eq_mul_inv]
  have dJ (j : ℕ) (hj : j < 3) (r : ℝ) : HasDerivAt (J j) (J (j+1) r) r :=
    H.dr 0 j (by omega) x r
  let U1 : ℝ → ℂ := fun r => -(v r)^2 * J 0 r + v r * J 1 r
  let U2 : ℝ → ℂ := fun r => 2 * (v r)^3 * J 0 r - 2 * (v r)^2 * J 1 r + v r * J 2 r
  let U3 : ℝ → ℂ := fun r => -(6 * (v r)^4 * J 0 r) + 6 * (v r)^3 * J 1 r -
    3 * (v r)^2 * J 2 r + v r * J 3 r
  have d1 (r : ℝ) (hr : r ∈ unitBox) : HasDerivAt (fun t => v t * J 0 t) (U1 r) r :=
    (dv r hr).mul (dJ 0 (by decide) r)
  have d2 (r : ℝ) (hr : r ∈ unitBox) : HasDerivAt U1 (U2 r) r := by
    convert! (((dv r hr).pow 2).neg.mul (dJ 0 (by decide) r)).add
      ((dv r hr).mul (dJ 1 (by decide) r)) using 1 <;> dsimp [U1, U2] <;> ring
  have d3 (r : ℝ) (hr : r ∈ unitBox) : HasDerivAt U2 (U3 r) r := by
    convert! (((((dv r hr).pow 3).const_mul 2).mul (dJ 0 (by decide) r)).sub
      ((((dv r hr).pow 2).const_mul 2).mul (dJ 1 (by decide) r))).add
      ((dv r hr).mul (dJ 2 (by decide) r)) using 1 <;> dsimp [U2, U3] <;> ring
  have cJ (j : ℕ) (hj : j ≤ 3) : Continuous (J j) :=
    (H.continuous 0 j (by omega)).comp (continuous_const.prodMk continuous_id)
  have cv : ContinuousOn v unitBox := Complex.continuous_ofReal.comp_continuousOn
    (continuousOn_id.inv₀ (fun r hr => (by linarith [hr.1] : r ≠ 0)))
  have vb (r : ℝ) (hr : r ∈ unitBox) : ‖v r‖ ≤ 2 := wb_inv hr
  have jb (j : ℕ) (hj : j ≤ 3) (r : ℝ) : ‖J j r‖ ≤ B := wb_bound H (i:=0) (j:=j) (by omega) x r
  have term (t j : ℕ) (hj : j ≤ 3) (r : ℝ) (hr : r ∈ unitBox) :
      ‖v r ^ t * J j r‖ ≤ (2:ℝ)^t*B := by
    rw [norm_mul, norm_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (vb r hr) _) (jb j hj _) (norm_nonneg _) (by positivity)
  have coeff (n t j : ℕ) (hj : j ≤ 3) (r : ℝ) (hr : r ∈ unitBox) :
      ‖(n:ℂ) * v r ^ t * J j r‖ ≤ (n:ℝ)*2^t*B := by
    rw [mul_assoc, norm_mul, Complex.norm_natCast, mul_assoc]
    gcongr
    exact term _ _ hj _ hr
  have van (j : ℕ) (hj : j ≤ 3) : J j (1/2) = 0 ∧ J j 4 = 0 := by
    constructor <;> apply H.vanish 0 j (by omega) <;> right <;> norm_num
  rw [← H.jet_zero]
  refine (osc_1d_inv_lin_ibp3_bound (L:=2) (M0:=2048*B) (u:=fun r => v r * J 0 r)
    (u1:=U1) (u2:=U2) (u3:=U3) (by norm_num) (by norm_num) (by positivity) hμ
    (by norm_num) (by norm_num) hd (by norm_num at ha ⊢; exact ha) d1 d2 d3 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · have co (n t j : ℕ) (hj : j ≤ 3) : ContinuousOn (fun r => (n:ℂ)*v r^t*J j r) unitBox :=
      (continuousOn_const.mul (cv.pow t)).mul (cJ j hj).continuousOn
    have t1 := (co 6 4 0 (by decide)).neg.add (co 6 3 1 (by decide))
    have t2 := t1.sub (co 3 2 2 (by decide))
    exact t2.add (cv.mul (cJ 3 (by decide)).continuousOn)
  · simp only [(van 0 (by decide)).1, (van 0 (by decide)).2, mul_zero, and_self]
  · simp only [U1, (van 0 (by decide)).1, (van 0 (by decide)).2, (van 1 (by decide)).1,
      (van 1 (by decide)).2, mul_zero, add_zero, and_self]
  · simp only [U2, (van 0 (by decide)).1, (van 0 (by decide)).2, (van 1 (by decide)).1,
      (van 1 (by decide)).2, (van 2 (by decide)).1, (van 2 (by decide)).2, mul_zero,
      sub_zero, add_zero, and_self]
  · intro r hr
    have e : ‖v r * J 0 r‖ ≤ 2*B := by simpa only [pow_one] using term 1 0 (by decide) r hr
    exact e.trans (by linarith)
  · intro r hr
    dsimp only [U1]
    apply (norm_add_le _ _).trans
    rw [neg_mul, norm_neg]
    have e := term 1 1 (by decide) r hr
    have e' := term 2 0 (by decide) r hr
    norm_num at e e' ⊢; linarith
  · intro r hr
    dsimp only [U2]
    apply (norm_add_le _ _).trans
    have a1 := coeff 2 3 0 (by decide) r hr
    have a2 := coeff 2 2 1 (by decide) r hr
    have a3 := term 1 2 (by decide) r hr
    simp only [Nat.cast_ofNat, pow_one] at a1 a2 a3
    linarith only [norm_sub_le (2 * v r ^ 3 * J 0 r) (2 * v r ^ 2 * J 1 r), a1, a2, a3, hB]
  · intro r hr
    dsimp only [U3]
    apply (norm_add_le _ _).trans
    have a1 := coeff 6 4 0 (by decide) r hr
    have a2 := coeff 6 3 1 (by decide) r hr
    have a3 := coeff 3 2 2 (by decide) r hr
    have a4 := term 1 3 (by decide) r hr
    have a5 := norm_add_le (-(6 * v r ^ 4 * J 0 r)) (6 * v r ^ 3 * J 1 r)
    rw [norm_neg] at a5
    simp only [Nat.cast_ofNat, pow_one] at a1 a2 a3 a4
    linarith only [norm_sub_le (-(6 * v r ^ 4 * J 0 r) + 6 * v r ^ 3 * J 1 r)
      (3 * v r ^ 2 * J 2 r), a1, a2, a3, a4, a5, hB]
  · field_simp
    nlinarith

private lemma wb_r_ibp {F : ℝ → ℝ → ℂ} {B c p s μ : ℝ} (H : WeilBoxAmplitude 1 1 B F)
    (hμ : 0 < μ) (ha : ∀ x ∈ unitBox, |p*x| / 4 ≤ 4*μ)
    (hd : ∀ x ∈ unitBox, ∀ r ∈ unitBox, μ ≤ |-(p*x/r^2) + s|) :
    ‖weilBoxKernel F c p s‖ ≤ 10^35 * B / μ^3 := by
  let K := fun (x r : ℝ) => ((r⁻¹ : ℝ) : ℂ) * F x r *
    Complex.exp (((c/x + p*x/r + s*r : ℝ) : ℂ) * Complex.I)
  have hn1 : ∀ u ∈ unitBox ×ˢ unitBox, u.1 ≠ 0 := fun u hu => by linarith [hu.1.1]
  have hn2 : ∀ u ∈ unitBox ×ˢ unitBox, u.2 ≠ 0 := fun u hu => by linarith [hu.2.1]
  have hK : ContinuousOn (Function.uncurry K) (unitBox ×ˢ unitBox) := by
    have co : ContinuousOn (fun u : ℝ × ℝ => c/u.1 + p*u.1/u.2 + s*u.2) (unitBox ×ˢ unitBox) :=
      ((continuousOn_const.div continuousOn_fst hn1).add
        ((continuousOn_const.mul continuousOn_fst).div continuousOn_snd hn2)).add
        (continuousOn_const.mul continuousOn_snd)
    exact ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_snd.inv₀ hn2)).mul
      H.smooth.continuous.continuousOn).mul (Complex.continuous_exp.comp_continuousOn
        ((Complex.continuous_ofReal.comp_continuousOn co).mul continuousOn_const))
  change ‖∫ r in (1/2 : ℝ)..4, ∫ x in (1/2 : ℝ)..4, K x r‖ ≤ _
  rw [intervalIntegral_swap_of_continuousOn (by norm_num) (by norm_num) hK]
  refine (wb_int (D:=10^34*B/μ^3) ?_).trans ?_
  · intro x hx
    have eq (r : ℝ) : K x r = Complex.exp (((c/x : ℝ) : ℂ) * Complex.I) *
        (((r⁻¹ : ℝ) : ℂ) * F x r * Complex.exp (((p*x/r - (-s)*r : ℝ) : ℂ) * Complex.I)) := by
      dsimp only [K]
      rw [show c / x + p * x / r + s * r = c/x + (p*x/r - (-s)*r) by ring, wb_phase]
      ring
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact wb_r_ibp_inner H x hμ (ha x hx) (by simpa only [sub_neg_eq_add] using hd x hx)
  · have := wb_nonneg H
    field_simp
    nlinarith

private lemma wb_sq_bounds {x : ℝ} (hx : x ∈ unitBox) : 1/4 ≤ x^2 ∧ x^2 ≤ 16 := by
  constructor
  · nlinarith only [hx.1, sq_nonneg (x-1/2)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 4+x by linarith [hx.1])]

/-- In the bounded frequency box the integral gains the full inverse oscillation parameter.
The negative longitudinal frequency is nonstationary, without any conjugation of `c`. -/
theorem weilBoxKernel_stationary {F : ℝ → ℝ → ℂ} {B c p s : ℝ}
    (H : WeilBoxAmplitude 1 1 B F) (hc : 0 ≤ c) (hp : p ≠ 0) :
    ‖weilBoxKernel F c p s‖ ≤ 10^38 * B / (1+c) := by
  have hB := wb_nonneg H
  have hX : 0 < 1+c := by linarith
  rcases lt_or_gt_of_ne hp with hp | hp
  · by_cases h : c ≤ 1
    · apply (wb_trivial H _ _ _).trans
      rw [le_div_iff₀ hX]
      nlinarith only [mul_nonneg (sub_nonneg.mpr h) hB, hB]
    have hc1 : 1 < c := lt_of_not_ge h
    have hμ : 0 < c/16 := by positivity
    refine (wb_x_ibp H hμ (by rw [abs_of_nonneg hc]; linarith) ?_).trans ?_
    · intro x hx r hr
      have hx0 : 0 < x^2 := by linarith [(wb_sq_bounds hx).1]
      have hr0 : 0 < r := by linarith [hr.1]
      have hcx : c / 16 ≤ c / x^2 := div_le_div_of_nonneg_left hc hx0 (wb_sq_bounds hx).2
      rw [abs_of_nonpos (by linarith [div_neg_of_neg_of_pos hp hr0] : -(c/x^2)+p/r ≤ 0)]
      linarith [div_neg_of_neg_of_pos hp hr0]
    · have hpow : c ≤ c^3 := by nlinarith only [mul_nonneg (show 0 ≤ c*(c+1) by positivity) (sub_nonneg.mpr hc1.le)]
      apply (div_le_div_iff₀ (pow_pos hμ _) hX).mpr
      nlinarith only [mul_nonneg hB (sub_nonneg.mpr hpow), mul_nonneg hB (sub_nonneg.mpr hc1.le), hB]
  · apply (wb_stationary H hc hp).trans
    gcongr <;> norm_num

/-- Off a common dilate of the two stationary frequency intervals, one coordinate alone
admits three integrations by parts. No mixed derivatives of order four or higher are used. -/
theorem weilBoxKernel_tail {F : ℝ → ℝ → ℂ} {B c p s U : ℝ} (H : WeilBoxAmplitude 1 1 B F)
    (hc : 0 ≤ c) (hU : 1+c ≤ U) (hout : 64*U ≤ |p| ∨ 4096*U ≤ |s|) :
    ‖weilBoxKernel F c p s‖ ≤ 10^38 * B / U^3 := by
  have hB := wb_nonneg H
  have hU0 : 0 < U := by linarith
  by_cases hp : 64*U ≤ |p|
  · refine (wb_x_ibp H hU0 (by rw [abs_of_nonneg hc]; linarith) ?_).trans ?_
    · intro x hx r hr
      have hr0 : 0 < r := by linarith [hr.1]
      have hx0 : 0 < x^2 := by linarith [(wb_sq_bounds hx).1]
      have e1 : c/x^2 ≤ 4*U := (div_le_iff₀ hx0).mpr (by
        nlinarith only [mul_nonneg hU0.le (sub_nonneg.mpr (wb_sq_bounds hx).1), hU])
      have e2 : 16*U ≤ |p/r| := by
        rw [abs_div, abs_of_pos hr0, le_div_iff₀ hr0]
        nlinarith only [hp, mul_nonneg hU0.le (sub_nonneg.mpr hr.2)]
      have e := abs_sub_abs_le_abs_sub (p/r) (c/x^2)
      rw [abs_of_nonneg (div_nonneg hc hx0.le)] at e
      rw [show -(c/x^2)+p/r = p/r-c/x^2 by ring]
      linarith
    · gcongr <;> norm_num
  · have hs : 4096*U ≤ |s| := hout.resolve_left hp
    have hp' := (lt_of_not_ge hp).le
    have hpa (x : ℝ) (hx : x ∈ unitBox) : |p*x| ≤ 256*U := by
      rw [abs_mul, abs_of_pos (by linarith [hx.1] : 0 < x)]
      have := mul_le_mul hp' hx.2 (by linarith [hx.1]) (by positivity)
      linarith
    refine (wb_r_ibp H (μ:=64*U) (by positivity) (fun x hx => by linarith [hpa x hx]) ?_).trans ?_
    · intro x hx r hr
      have hr0 : 0 < r^2 := by linarith [(wb_sq_bounds hr).1]
      have e1 : |p*x/r^2| ≤ 1024*U := by
        rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
        nlinarith only [hpa x hx, mul_nonneg hU0.le (sub_nonneg.mpr (wb_sq_bounds hr).1)]
      have e := abs_sub_abs_le_abs_sub s (p*x/r^2)
      rw [show -(p*x/r^2)+s = s-p*x/r^2 by ring]
      linarith
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg hB (pow_nonneg hU0.le 3)]

private def wbSigned (T : ℝ) : Finset ℤ :=
 ((Finset.Icc 1 ⌊T⌋₊).image fun n : ℕ => (n:ℤ)) ∪
 ((Finset.Icc 1 ⌊T⌋₊).image fun n : ℕ => -(n:ℤ))

private lemma wb_mem_signed {T : ℝ} (hT : 0 ≤ T) {k : ℤ} :
   k ∈ wbSigned T ↔ k ≠ 0 ∧ (k.natAbs : ℝ) ≤ T := by
 simp only [wbSigned, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
 constructor
 · rintro (⟨n, ⟨hn, hn'⟩, rfl⟩ | ⟨n, ⟨hn, hn'⟩, rfl⟩) <;>
     simpa [show n ≠ 0 by omega] using (Nat.le_floor_iff hT).mp hn'
 · rintro ⟨hk, ht⟩
   have hn : 1 ≤ k.natAbs := by omega
   have hm := (Nat.le_floor_iff hT).mpr ht
   by_cases h : 0 ≤ k
   · exact Or.inl ⟨_, ⟨hn,hm⟩, Int.natCast_natAbs k |>.trans (abs_of_nonneg h)⟩
   · exact Or.inr ⟨_, ⟨hn,hm⟩, by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge h), neg_neg]⟩

private lemma wb_signed_sum (T : ℝ) (w : ℕ → ℝ) :
   ∑ k ∈ wbSigned T, w k.natAbs = 2 * ∑ n ∈ Finset.Icc 1 ⌊T⌋₊, w n := by
 classical
 unfold wbSigned
 rw [Finset.sum_union]
 · rw [Finset.sum_image, Finset.sum_image]
   · simp [two_mul]
   · intro a _ b _ h; simpa using h
   · intro a _ b _ h; simpa using h
 · rw [Finset.disjoint_left]
   intro a ha hb
   obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
   obtain ⟨m,hm,he⟩ := Finset.mem_image.mp hb
   have := (Finset.mem_Icc.mp hn).1
   omega

private lemma wb_count_signed {T : ℝ} (hT : 0 ≤ T) : ((wbSigned T).card : ℝ) ≤ 2*T := by
 have e := wb_signed_sum T (fun _ => 1)
 simp at e
 linarith [Nat.floor_le hT]

private lemma wb_klo_nonzero (q : ℕ) [NeZero q] (k l : ℤ) :
   ‖kloostermanSum q (-l) k‖ ≤ (q.divisors.card : ℝ) * Real.sqrt q *
     Real.sqrt (Nat.gcd l.natAbs q : ℝ) := by
 have hg : Nat.gcd (Nat.gcd l.natAbs k.natAbs) q ∣ Nat.gcd l.natAbs q :=
   Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
 have hle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_neZero q)) hg
 have e := norm_kloostermanSum_le q (-l) k
 rw [Int.natAbs_neg, Real.sqrt_mul (by positivity)] at e
 rw [mul_right_comm, mul_assoc]
 apply e.trans
 gcongr <;> exact_mod_cast hle

private lemma wb_klo_zero (q d : ℕ) [NeZero q] (hd : 0 < d) {k : ℤ} (hk : k ≠ 0) :
   ‖kloostermanSum q 0 (-k * (d:ℤ))‖ ≤
     (q.divisors.card : ℝ) * ((k.natAbs : ℝ) * (Nat.gcd d q : ℝ)) := by
 have hg : Nat.gcd (k.natAbs*d) q ∣ Nat.gcd (k.natAbs*d) (k.natAbs*q) :=
   Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.dvd_mul_left _ _))
 rw [Nat.gcd_mul_left] at hg
 have hkp : 0 < k.natAbs := by omega
 have hpos := Nat.mul_pos hkp (Nat.gcd_pos_of_pos_left q hd)
 apply (norm_kloostermanSum_zero_left_le q _).trans
 simp only [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
 gcongr
 exact_mod_cast Nat.le_of_dvd hpos hg

private def wbRect (K L : ℝ) := (wbSigned K) ×ˢ (insert 0 (wbSigned L))

private def wbWeight (q d : ℕ) [NeZero q] (z : ℤ × ℤ) : ℝ :=
 ‖kloostermanSum q (-z.2) (-z.1 * (d:ℤ))‖

private lemma wb_rect_mass (q d : ℕ) [NeZero q] (hd : 0 < d) {K L : ℝ}
   (hK : 0 ≤ K) (hL : 0 ≤ L) :
   ∑ z ∈ wbRect K L, wbWeight q d z ≤
     4*K*L*(q.divisors.card:ℝ)^2*Real.sqrt q +
     2*K^2*(q.divisors.card:ℝ)*(Nat.gcd d q : ℝ) := by
 have hq := Nat.pos_of_neZero q
 have hl0 : (0:ℤ) ∉ wbSigned L := fun e => ((wb_mem_signed hL).mp e).1 rfl
 have hl : ∑ l ∈ wbSigned L, Real.sqrt (Nat.gcd l.natAbs q : ℝ) ≤ 2 * L * (q.divisors.card:ℝ) := by
   rw [wb_signed_sum L (fun n => Real.sqrt (Nat.gcd n q : ℝ))]
   calc 2 * ∑ n ∈ Finset.Icc 1 ⌊L⌋₊, Real.sqrt (Nat.gcd n q : ℝ)
       ≤ 2 * ((⌊L⌋₊:ℝ) * (q.divisors.card:ℝ)) := by gcongr; exact sum_sqrt_gcd_le q _ hq
     _ ≤ _ := by rw [mul_assoc]; gcongr; exact Nat.floor_le hL
 let D : ℝ := q.divisors.card
 let G : ℝ := Nat.gcd d q
 have hD : 0 ≤ D := Nat.cast_nonneg _
 have hG : 0 ≤ G := Nat.cast_nonneg _
 have row (k : ℤ) (hk : k ∈ wbSigned K) :
     ∑ l ∈ insert 0 (wbSigned L), wbWeight q d (k,l) ≤
       D*(K*G) + (D*Real.sqrt q)*(2*L*D) := by
   rw [Finset.sum_insert hl0]
   apply add_le_add
   · simp only [wbWeight, neg_zero]
     apply (wb_klo_zero q d hd ((wb_mem_signed hK).mp hk).1).trans
     gcongr
     exact ((wb_mem_signed hK).mp hk).2
   · calc ∑ l ∈ wbSigned L, wbWeight q d (k,l)
         ≤ ∑ l ∈ wbSigned L, (D*Real.sqrt q)*Real.sqrt (Nat.gcd l.natAbs q:ℝ) :=
           Finset.sum_le_sum (fun _ _ => wb_klo_nonzero _ _ _)
       _ ≤ _ := by rw [← Finset.mul_sum]; gcongr
 rw [wbRect, Finset.sum_product]
 calc ∑ k ∈ wbSigned K, ∑ l ∈ insert 0 (wbSigned L), wbWeight q d (k,l)
     ≤ ∑ _k ∈ wbSigned K, (D*(K*G) + (D*Real.sqrt q)*(2*L*D)) := Finset.sum_le_sum row
   _ = ((wbSigned K).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
   _ ≤ (2*K) * _ := by gcongr; exact wb_count_signed hK
   _ = _ := by dsimp [D,G]; ring

private lemma wb_dyadic_sum {ι : Type*} [DecidableEq ι] (box : ℕ → Finset ι) (wt val : ι → ℝ)
   {H V : ℝ} (hH : 0 ≤ H) (hV : 0 ≤ V) (hw : ∀ i, 0 ≤ wt i)
   (hm : Monotone box) (hmass : ∀ n : ℕ, ∑ i ∈ box n, wt i ≤ H*(2:ℝ)^(2*n))
   (hbase : ∀ i ∈ box 0, val i ≤ V)
   (htail : ∀ n i, i ∉ box n → i ∈ box (n+1) → val i ≤ V/(2:ℝ)^(3*n)) (N : ℕ) :
   ∑ i ∈ box N, wt i * val i ≤ 9*H*V := by
 have aux (n : ℕ) : ∑ i ∈ box n, wt i * val i ≤ H*V*(9-8/(2:ℝ)^n) := by
   induction n with
   | zero =>
     have e := hmass 0
     norm_num at e ⊢
     calc ∑ i ∈ box 0, wt i * val i ≤ ∑ i ∈ box 0, wt i * V :=
         Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hbase i hi) (hw i))
       _ ≤ H*V := by rw [← Finset.sum_mul]; gcongr
   | succ n ih =>
     have hsub : box n ⊆ box (n+1) := hm (Nat.le_succ n)
     have hrest := Finset.sum_le_sum_of_subset_of_nonneg
       (f:=wt) (Finset.sdiff_subset : box (n+1) \ box n ⊆ box (n+1)) (fun i _ _ => hw i)
     have e : ∑ i ∈ box (n+1) \ box n, wt i * val i ≤ H*(2:ℝ)^(2*(n+1))*(V/2^(3*n)) := by
       calc _ ≤ ∑ i ∈ box (n+1) \ box n, wt i * (V/(2:ℝ)^(3*n)) := Finset.sum_le_sum
             (fun i hi => mul_le_mul_of_nonneg_left
               (htail n i (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hi).1) (hw i))
         _ ≤ _ := by rw [← Finset.sum_mul]; gcongr; exact hrest.trans (hmass _)
     rw [← Finset.sum_sdiff hsub]
     apply (add_le_add e ih).trans_eq
     rw [show 2*(n+1) = n*2+2 by omega, show 3*n = n*3 by omega, pow_add, pow_mul, pow_mul, pow_succ]
     field_simp
     <;> ring
 exact (aux N).trans (by
   have h := mul_nonneg (mul_nonneg hH hV) (by positivity : 0 ≤ 8/(2:ℝ)^N)
   linarith only [h])

private lemma wb_rect_mem {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) {z : ℤ × ℤ} :
   z ∈ wbRect K L ↔ z.1 ≠ 0 ∧ (z.1.natAbs:ℝ) ≤ K ∧ (z.2.natAbs:ℝ) ≤ L := by
 simp only [wbRect, Finset.mem_product, Finset.mem_insert, wb_mem_signed hK, wb_mem_signed hL]
 by_cases h : z.2 = 0 <;> simp [h, hL, and_assoc]

private lemma wb_abs (k : ℤ) : (k.natAbs:ℝ) = |(k:ℝ)| := by
 rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

/-- A completed nonzero longitudinal Fourier mode, with either sign of the physical
frequency spacings. The transverse zero mode is included. -/
def weilBoxFourierTerm (q d : ℕ) [NeZero q] (F : ℝ → ℝ → ℂ) (c P Q : ℝ) (z : ℤ × ℤ) : ℂ :=
 if z.1 = 0 then 0 else
   kloostermanSum q (-z.2) (-z.1*(d:ℤ)) * weilBoxKernel F c (P*z.1) (Q*z.2)

/-- Absolute summability and a quantitative bound for the complete two-dimensional
frequency lattice. The second summand is the Ramanujan (`k₂ = 0`) contribution. -/
theorem weilBoxFourierTerm_tsum (q d : ℕ) [NeZero q] (hd : 0 < d)
   {F : ℝ → ℝ → ℂ} {B c P Q : ℝ} (A : WeilBoxAmplitude 1 1 B F)
   (hc : 0 ≤ c) (hP : P ≠ 0) (hQ : Q ≠ 0) :
   Summable (fun z => ‖weilBoxFourierTerm q d F c P Q z‖) ∧
     ∑' z, ‖weilBoxFourierTerm q d F c P Q z‖ ≤ 10^46 * B * (1+c) *
       ((q.divisors.card:ℝ)^2*Real.sqrt q / (|P| * |Q|) +
        (q.divisors.card:ℝ)*(Nat.gcd d q:ℝ) / |P|^2) := by
 let X := 1+c
 let K := 64*X/|P|
 let L := 4096*X/|Q|
 let D : ℝ := q.divisors.card
 let G : ℝ := Nat.gcd d q
 let H := 4*K*L*D^2*Real.sqrt q + 2*K^2*D*G
 let V := 10^38*B/X
 let box := fun n : ℕ => wbRect (K*(2:ℝ)^n) (L*(2:ℝ)^n)
 let val := fun z : ℤ × ℤ => ‖weilBoxKernel F c (P*z.1) (Q*z.2)‖
 have hB := wb_nonneg A
 have hX1 : 1 ≤ X := by dsimp [X]; linarith
 have hX : 0 < X := by linarith
 have hp := abs_pos.mpr hP
 have hq := abs_pos.mpr hQ
 have hK : 0 < K := by dsimp [K]; positivity
 have hL : 0 < L := by dsimp [L]; positivity
 have hD : 0 ≤ D := Nat.cast_nonneg _
 have hG : 0 ≤ G := Nat.cast_nonneg _
 have hH : 0 ≤ H := by dsimp [H]; positivity
 have hV : 0 ≤ V := by dsimp [V]; positivity
 have mem (n : ℕ) (z : ℤ × ℤ) : z ∈ box n ↔ z.1 ≠ 0 ∧
     (z.1.natAbs:ℝ) ≤ K*2^n ∧ (z.2.natAbs:ℝ) ≤ L*2^n :=
   wb_rect_mem (by positivity) (by positivity)
 have hm : Monotone box := by
   intro n m hnm z hz
   obtain ⟨hk, h1,h2⟩ := (mem n z).mp hz
   refine (mem m z).mpr ⟨hk,h1.trans ?_,h2.trans ?_⟩ <;> gcongr <;> norm_num
 have mass (n : ℕ) : ∑ z ∈ box n, wbWeight q d z ≤ H*(2:ℝ)^(2*n) := by
   apply (wb_rect_mass q d hd (K:=K*2^n) (L:=L*2^n) (by positivity) (by positivity)).trans_eq
   dsimp only [H,D,G]
   rw [show 2*n=n*2 by omega, pow_mul]
   ring
 have base (z : ℤ × ℤ) (hz : z ∈ box 0) : val z ≤ V := by
   exact weilBoxKernel_stationary A hc (mul_ne_zero hP (Int.cast_ne_zero.mpr ((mem 0 z).mp hz).1))
 have tail (n : ℕ) (z : ℤ × ℤ) (hz : z ∉ box n) (hz' : z ∈ box (n+1)) :
     val z ≤ V/(2:ℝ)^(3*n) := by
   have hk := ((mem (n+1) z).mp hz').1
   have hU : 1+c ≤ X*2^n := le_mul_of_one_le_right hX.le (one_le_pow₀ (by norm_num))
   have hh : 64*(X*2^n) ≤ |P*z.1| ∨ 4096*(X*2^n) ≤ |Q*z.2| := by
     have bad : ¬((z.1.natAbs:ℝ) ≤ K*2^n ∧ (z.2.natAbs:ℝ) ≤ L*2^n) :=
       fun h => hz ((mem n z).mpr ⟨hk,h⟩)
     rw [not_and_or, not_le, not_le] at bad
     rcases bad with bad | bad
     · left; rw [abs_mul, ← wb_abs]
       calc 64*(X*2^n) = |P| * (K*2^n) := by dsimp [K]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left bad.le hp.le
     · right; rw [abs_mul, ← wb_abs]
       calc 4096*(X*2^n) = |Q| * (L*2^n) := by dsimp [L]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left bad.le hq.le
   apply (weilBoxKernel_tail A hc hU hh).trans
   dsimp only [V]
   rw [div_div, mul_pow, show 3*n=n*3 by omega, pow_mul]
   apply div_le_div_of_nonneg_left (by positivity) (by positivity)
   gcongr
   exact le_self_pow₀ hX1 (by decide)
 have cover (z : ℤ × ℤ) (hz : z.1 ≠ 0) : ∃ n, z ∈ box n := by
   obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt
     (max ((z.1.natAbs:ℝ)/K) ((z.2.natAbs:ℝ)/L)) (by norm_num : (1:ℝ)<2)
   refine ⟨n,(mem n z).mpr ⟨hz,?_,?_⟩⟩
   · rw [mul_comm]; exact (div_le_iff₀ hK).mp ((le_max_left _ _).trans hn.le)
   · rw [mul_comm]; exact (div_le_iff₀ hL).mp ((le_max_right _ _).trans hn.le)
 have finiteCover (S : Finset (ℤ × ℤ)) : ∃ n, ∀ z ∈ S, z.1 ≠ 0 → z ∈ box n := by
   induction S using Finset.induction_on with
   | empty => exact ⟨0,by simp⟩
   | @insert z S _ ih =>
     obtain ⟨n,hn⟩ := ih
     by_cases hz : z.1 = 0
     · exact ⟨n,by simpa [hz] using hn⟩
     · obtain ⟨m,hm'⟩ := cover z hz
       refine ⟨max m n, fun t ht h0 => ?_⟩
       rcases Finset.mem_insert.mp ht with rfl | ht
       · exact hm (le_max_left _ _) hm'
       · exact hm (le_max_right _ _) (hn _ ht h0)
 have sums (S : Finset (ℤ × ℤ)) : ∑ z ∈ S, ‖weilBoxFourierTerm q d F c P Q z‖ ≤ 9*H*V := by
   obtain ⟨n,hn⟩ := finiteCover S
   calc ∑ z ∈ S, ‖weilBoxFourierTerm q d F c P Q z‖ =
       ∑ z ∈ S.filter (fun z => z.1 ≠ 0), wbWeight q d z * val z := by
         rw [Finset.sum_filter]
         refine Finset.sum_congr rfl fun z _ => ?_
         by_cases hz : z.1=0 <;> simp [weilBoxFourierTerm,hz,wbWeight,val]
     _ ≤ ∑ z ∈ box n, wbWeight q d z * val z := Finset.sum_le_sum_of_subset_of_nonneg
       (fun z hz => hn z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
       (fun z _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
     _ ≤ _ := wb_dyadic_sum box (wbWeight q d) val hH hV (fun _ => norm_nonneg _)
       hm mass base tail n
 have hsum := summable_of_sum_le (fun z => norm_nonneg (weilBoxFourierTerm q d F c P Q z)) sums
 refine ⟨hsum,(hsum.tsum_le_of_sum_le sums).trans ?_⟩
 let u := D^2*Real.sqrt q / (|P| * |Q|)
 let v := D*G/|P|^2
 have hu : 0 ≤ u := by dsimp [u]; positivity
 have hv : 0 ≤ v := by dsimp [v]; positivity
 change 9*H*V ≤ 10^46*B*X*(u+v)
 calc 9*H*V = (9*10^38)*B*X*(1048576*u+8192*v) := by
       dsimp only [u,v,H,V,K,L]
       field_simp
       <;> ring
   _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hB hX.le) hu,
         mul_nonneg (mul_nonneg hB hX.le) hv]

private lemma wb_fourier_summable {a b q : ℝ} (hab : a ≤ b) (hq : 0 < q)
   {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hs : ∀ x ∉ Icc a b, f x = 0) :
   Summable fun k : ℤ => ∫ x in a..b, f x * eC (-((k:ℝ)*x/q)) := by
  let g := fun t => f (q*t)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.mul contDiff_id)
  have hs' (t : ℝ) (ht : t ∉ Icc (a/q) (b/q)) : g t = 0 := by
   apply hs
   intro e
   exact ht ⟨(div_le_iff₀ hq).mpr (mul_comm q t ▸ e.1),
     (le_div_iff₀ hq).mpr (mul_comm q t ▸ e.2)⟩
  have dec := fourier_decay_of_contDiff_two (div_le_div_of_nonneg_right hab hq.le) hg hs'
  have sm : Summable fun k : ℤ => 𝓕 g (k:ℝ) :=
   summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1:ℝ)<2))
     (dec.comp_tendsto Int.tendsto_coe_cofinite)
  apply (sm.mul_left (q:ℂ)).congr
  intro k
  rw [show 𝓕 g (k:ℝ) = ((q⁻¹:ℝ):ℂ)*𝓕 f ((k:ℝ)/q) from
   AnalyticNumberTheory.AnalyticTools.Summation.fourier_scale_real f hq _,
   ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq.ne'),
   one_mul, fourier_eq_integral_eC, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  simp_rw [show ∀ x : ℝ, (k:ℝ)/q*x = (k:ℝ)*x/q by intro x; ring]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [hs x hx])

private lemma wb_sum_units (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
   (∑ u : ZMod q, if IsUnit u then f u else 0) = ∑ v : (ZMod q)ˣ, f (v:ZMod q) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun v _ => (v:ZMod q)) (fun v _ => Finset.mem_filter.mpr
   ⟨Finset.mem_univ _,v.isUnit⟩) (fun _ _ _ _ h => Units.ext h) ?_ (fun _ _ => rfl)
  intro u hu
  exact ⟨(Finset.mem_filter.mp hu).2.unit,Finset.mem_univ _,(Finset.mem_filter.mp hu).2.unit_spec⟩

set_option maxHeartbeats 600000 in
/-- Poisson completion of a coprime progression with an inverse-residue additive twist.
The signs of the Fourier integral and the first Kloosterman argument are opposite. -/
theorem poisson_coprime_inverse_twist (q : ℕ) [NeZero q] (b : ℤ) {lo hi : ℝ}
   (hlo : 0 < lo) (hlh : lo ≤ hi) {f : ℝ → ℂ}
   (hf : ContDiff ℝ 2 f) (hs : ∀ x ∉ Icc lo hi, f x = 0) :
   (∑ r ∈ (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter (fun r => Nat.Coprime r q),
     eC ((b:ℝ)*(((r:ZMod q)⁻¹).val:ℝ)/(q:ℝ))*f (r:ℝ)) =
     (((q:ℝ)⁻¹:ℝ):ℂ) * ∑' l : ℤ, kloostermanSum q (-l) b *
       ∫ r in lo..hi, f r * eC ((l:ℝ)*r/(q:ℝ)) := by
  classical
  let S := Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊
  let w := fun u : ZMod q => eC ((b:ℝ)*(u⁻¹.val:ℝ)/(q:ℝ))
  let t := fun n : ℕ => if IsUnit (n:ZMod q) then w (n:ZMod q)*f (n:ℝ) else 0
  let Ft := fun l : ℤ => ∫ r in lo..hi, f r * eC (-((l:ℝ)*r/(q:ℝ)))
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_neZero q
  have hhi : 0 ≤ hi := hlo.le.trans hlh
  have hv (r : ℕ) (hr : r ∉ S) : f (r:ℝ) = 0 := hs _ (fun h => hr
   (Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h.1,(Nat.le_floor_iff hhi).mpr h.2⟩))
  have hts (r : ℕ) (hr : r ∉ S) : t r = 0 := by simp [t,hv r hr]
  have hft : Summable Ft := wb_fourier_summable hlh hq hf hs
  let W := fun (u : (ZMod q)ˣ) (l : ℤ) => w (u:ZMod q) *
   (eC ((l:ℝ)*((u:ZMod q).val:ℝ)/(q:ℝ))*Ft l)
  have hW (u : (ZMod q)ˣ) : Summable (W u) := by
   apply Summable.of_norm
   simpa only [W,w,norm_mul,norm_eC,one_mul] using hft.norm
  have hAP (u : ZMod q) :
     (∑' m : ℕ, f ((u.val:ℝ)+(q:ℝ)*m)) =
       (((q:ℝ)⁻¹:ℝ):ℂ)*∑' l : ℤ, eC ((l:ℝ)*(u.val:ℝ)/(q:ℝ))*Ft l := by
   calc _ = ∑' n : ℤ, f ((u.val:ℝ)+(q:ℝ)*n) := by
             have e := Int.ofNat_injective.tsum_eq (f:=fun n : ℤ => f ((u.val:ℝ)+(q:ℝ)*n)) (by
               intro n hn
               have hn0 : 0 ≤ n := by
                 by_contra! h
                 have e : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
                 have hu : (u.val:ℝ) < q := by exact_mod_cast ZMod.val_lt u
                 exact hn (hs _ (fun hh => by
                   nlinarith only [hh.1,hu,hlo,mul_le_mul_of_nonneg_left e hq.le]))
               exact ⟨n.toNat,Int.toNat_of_nonneg hn0⟩)
             simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using e
     _ = _ := poisson_ap_of_contDiff_two hlh hf hs hq _
  have residue (u : ZMod q) :
     (∑' n : ℕ, t (u.val + q*n)) =
       if IsUnit u then w u * ((((q:ℝ)⁻¹:ℝ):ℂ)*∑' l : ℤ, eC ((l:ℝ)*(u.val:ℝ)/(q:ℝ))*Ft l)
       else 0 := by
   by_cases hu : IsUnit u
   · simp only [t, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, CharP.cast_eq_zero,
       zero_mul, add_zero, hu, ite_true, tsum_mul_left, hAP]
   · simp [t,hu]
  calc _ = ∑' r : ℕ, t r := by
         rw [tsum_eq_sum hts, Finset.sum_filter]
         simp only [S,t,w,ZMod.isUnit_iff_coprime]
   _ = ∑ u : ZMod q, ∑' m : ℕ, t (u.val + q*m) :=
         Nat.sumByResidueClasses (summable_of_ne_finset_zero hts) q
   _ = ∑ u : (ZMod q)ˣ, w (u:ZMod q) * ((((q:ℝ)⁻¹:ℝ):ℂ) *
         ∑' l : ℤ, eC ((l:ℝ)*((u:ZMod q).val:ℝ)/(q:ℝ))*Ft l) := by
         simp_rw [residue]
         exact wb_sum_units _ _
   _ = (((q:ℝ)⁻¹:ℝ):ℂ) * ∑' l : ℤ, ∑ u : (ZMod q)ˣ, W u l := by
         rw [Summable.tsum_finsetSum (fun u _ => hW u), Finset.mul_sum]
         refine Finset.sum_congr rfl fun u _ => ?_
         simp only [W,tsum_mul_left]
         ring
   _ = (((q:ℝ)⁻¹:ℝ):ℂ) * ∑' l : ℤ, kloostermanSum q l b * Ft l := by
         congr 1
         refine tsum_congr fun l => ?_
         rw [kloostermanSum,Finset.sum_mul]
         refine Finset.sum_congr rfl fun u _ => ?_
         dsimp only [W,w]
         rw [← mul_assoc, ← eC_add, ZMod.inv_coe_unit]
         congr 2
         ring
   _ = _ := by
         apply congrArg (fun z : ℂ => (((q:ℝ)⁻¹:ℝ):ℂ)*z)
         rw [← tsum_comp_neg (fun l : ℤ => kloostermanSum q l b * Ft l)]
         simp only [Ft,Int.cast_neg,neg_mul,neg_div,neg_neg]

/-- Transport a physical-scale test to the fixed rectangle, preserving its amplitude bound. -/
def WeilBoxAmplitude.normalize {M R B : ℝ} {F : ℝ → ℝ → ℂ}
    (H : WeilBoxAmplitude M R B F) (hM : 0 < M) (hR : 0 < R) :
    WeilBoxAmplitude 1 1 B (fun x r => F (M*x) (R*r)) where
  jet i j x r := ((M^i*R^j:ℝ):ℂ)*H.jet i j (M*x) (R*r)
  jet_zero := by funext x r; simp [H.jet_zero]
  smooth := H.smooth.comp ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd))
  continuous i j hij := continuous_const.mul ((H.continuous i j hij).comp
    ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)))
  dx i hij x r := by
    have h := ((H.dx i hij (M*x) (R*r)).scomp x ((hasDerivAt_id x).const_mul M)).const_mul
      ((M^i*R^0:ℝ):ℂ)
    convert! h using 1 <;> simp only [mul_one,Complex.real_smul,pow_succ,
      Complex.ofReal_mul,Complex.ofReal_pow] <;> ring
  dr i j hij x r := by
    have h := ((H.dr i j hij (M*x) (R*r)).scomp r ((hasDerivAt_id r).const_mul R)).const_mul
      ((M^i*R^j:ℝ):ℂ)
    convert! h using 1 <;> simp only [mul_one,Complex.real_smul,pow_succ,
      Complex.ofReal_mul,Complex.ofReal_pow] <;> ring
  vanish i j hij x r bad := by
    apply mul_eq_zero_of_right
    apply H.vanish i j hij
    have elim {a y : ℝ} (ha : 0 < a) (hy : y ∉ Ioo (1/2:ℝ) (4*1)) :
        a*y ∉ Ioo (a/2) (4*a) := by
      intro e
      apply hy
      constructor
      · exact (mul_lt_mul_iff_right₀ ha).mp (by linarith only [e.1] : a*(1/2) < a*y)
      · exact (mul_lt_mul_iff_right₀ ha).mp (by linarith only [e.2] : a*y < a*(4*1))
    exact bad.imp (elim hM) (elim hR)
  bound i j hij x r := by
    have co : ‖((M^i*R^j:ℝ):ℂ)‖ = M^i*R^j := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (pow_pos hM i) (pow_pos hR j))]
    rw [norm_mul,co]
    simp only [one_pow,one_mul,div_one]
    apply (mul_le_mul_of_nonneg_left (H.bound i j hij (M*x) (R*r)) (by positivity)).trans_eq
    field_simp

private def wbProfile (M γ u : ℝ) (F : ℝ → ℝ → ℂ) (r : ℝ) : ℂ :=
  ∫ x in M/2..4*M, ((r⁻¹:ℝ):ℂ)*F x r*Complex.exp (((γ/x+u*x/r:ℝ):ℂ)*Complex.I)

private lemma wb_vanish {M R B : ℝ} {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude M R B F)
    {x r : ℝ} (h : x ∉ Ioo (M/2) (4*M) ∨ r ∉ Ioo (R/2) (4*R)) : F x r = 0 :=
  H.jet_zero ▸ H.vanish 0 0 (by decide) x r h

private lemma wb_profile_supp {M R B γ u : ℝ} {F : ℝ → ℝ → ℂ}
    (H : WeilBoxAmplitude M R B F) (r : ℝ) (hr : r ∉ Icc (R/2) (4*R)) : wbProfile M γ u F r = 0 := by
  unfold wbProfile
  simp [fun x => wb_vanish H (x:=x) (Or.inr (fun h => hr (Ioo_subset_Icc_self h)))]

private lemma wb_profile_smooth {M R B γ u : ℝ} {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude M R B F)
    (hM : 0 < M) (hR : 0 < R) : ContDiff ℝ 2 (wbProfile M γ u F) := by
  let g := fun z : ℝ × ℝ => ((z.1⁻¹:ℝ):ℂ)*F z.2 z.1*Complex.exp (((γ/z.2+u*z.2/z.1:ℝ):ℂ)*Complex.I)
  have hg : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases h1 : p.1 = 0
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      have e : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.1 < R/2 :=
        continuousAt_fst.eventually_lt continuousAt_const (by rw [h1]; positivity)
      filter_upwards [e] with z hz
      simp [g,wb_vanish H (x:=z.2) (r:=z.1) (Or.inr (fun h => not_lt_of_ge hz.le h.1))]
    by_cases h2 : p.2 = 0
    · apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      have e : ∀ᶠ z : ℝ × ℝ in 𝓝 p, z.2 < M/2 :=
        continuousAt_snd.eventually_lt continuousAt_const (by rw [h2]; positivity)
      filter_upwards [e] with z hz
      simp [g,wb_vanish H (x:=z.2) (r:=z.1) (Or.inl (fun h => not_lt_of_ge hz.le h.1))]
    have hf' : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => F z.2 z.1) p :=
      ((H.smooth.of_le (by norm_num : (2:WithTop ℕ∞) ≤ 4)).comp (contDiff_snd.prodMk contDiff_fst)).contDiffAt
    have inv1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.1⁻¹) p := contDiffAt_fst.inv h1
    have cr : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => γ/z.2+u*z.2/z.1) p :=
      (contDiffAt_const.div contDiffAt_snd h2).add ((contDiffAt_const.mul contDiffAt_snd).div contDiffAt_fst h1)
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp p inv1).mul hf').mul
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp p cr).mul contDiffAt_const).cexp)
  exact hg.parametric_intervalIntegral

private lemma wb_scale_int (f : ℝ → ℂ) (L : ℝ) :
    (∫ x in L/2..4*L, f x) = (L:ℂ)*∫ x in (1/2:ℝ)..4, f (L*x) := by
  simpa only [Complex.real_smul,show L*(1/2)=L/2 by ring,mul_comm L 4] using
    (intervalIntegral.smul_integral_comp_mul_left (a:=(1/2:ℝ)) (b:=4) f L).symm

private lemma wb_profile_transform (F : ℝ → ℝ → ℂ) {M R : ℝ} (hR : 0 < R)
    (γ u q : ℝ) (l : ℤ) :
    (∫ r in R/2..4*R, wbProfile M γ u F r * eC ((l:ℝ)*r/q)) =
      (M:ℂ)*weilBoxKernel (fun x r => F (M*x) (R*r)) (γ/M) (u*M/R) ((2*Real.pi*R/q)*l) := by
  have phase (r x : ℝ) : Complex.exp (((γ/x+u*x/r:ℝ):ℂ)*Complex.I) * eC ((l:ℝ)*r/q) =
      Complex.exp (((γ/x+u*x/r + (2*Real.pi*(l:ℝ)*r/q):ℝ):ℂ)*Complex.I) := by
    rw [wb_phase (γ/x+u*x/r) (2*Real.pi*(l:ℝ)*r/q)]
    apply congrArg (fun z : ℂ => Complex.exp (((γ/x+u*x/r:ℝ):ℂ)*Complex.I)*z)
    unfold eC
    apply congrArg Complex.exp
    push_cast
    ring
  have comb : (∫ r in R/2..4*R, wbProfile M γ u F r * eC ((l:ℝ)*r/q)) =
      ∫ r in R/2..4*R, ∫ x in M/2..4*M, ((r⁻¹:ℝ):ℂ)*F x r*
        Complex.exp (((γ/x+u*x/r+2*Real.pi*(l:ℝ)*r/q:ℝ):ℂ)*Complex.I) := by
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [wbProfile, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [mul_assoc,phase]
  rw [comb,wb_scale_int _ R,weilBoxKernel, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun r _ => ?_
  rw [wb_scale_int _ M, ← mul_assoc, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have he : γ/(M*x) + u*(M*x)/(R*r) + 2*Real.pi*(l:ℝ)*(R*r)/q =
      γ/M/x + (u*M/R)*x/r + (2*Real.pi*R/q)*(l:ℝ)*r := by
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  rw [he]
  push_cast
  have hrC : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  simp only [mul_inv_rev]
  field_simp
  <;> ring

/-- The first Poisson sum on one dyadic block. `sgn` permits either convention for
the longitudinal Fourier transform; in applications it is `1` or `-1`. -/
def weilFirstPoissonTerm (g d a : ℕ) (M R γ sgn : ℝ) (F : ℝ → ℝ → ℂ) (k : ℤ) : ℂ :=
  if k = 0 then 0 else
    ∑ r ∈ (Finset.Icc ⌈R/2⌉₊ ⌊4*R⌋₊).filter (fun r => Nat.Coprime r a),
      eC (-((k:ℝ)*(d:ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ))) *
      ∫ x in M/2..4*M, (1/((g*r:ℕ):ℂ))*F x (r:ℝ)*
        Complex.exp (((γ/x + sgn*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ):ℝ):ℂ)*Complex.I)

def weilFirstPoissonBox (g d : ℕ) (M A R γ sgn : ℝ) (F : ℕ → ℝ → ℝ → ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊, (a:ℂ)⁻¹*∑' k : ℤ, weilFirstPoissonTerm g d a M R γ sgn (F a) k

/-- Exact completion of the second Poisson summation, before any absolute values are taken. -/
theorem weilFirstPoissonTerm_eq (g d a : ℕ) [NeZero a] {M R B : ℝ} (γ sgn : ℝ)
    {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude M R B F) (hM : 0 < M) (hR : 0 < R) (k : ℤ) :
    weilFirstPoissonTerm g d a M R γ sgn F k =
      ((M:ℂ)/((g:ℂ)*a)) * ∑' l : ℤ, weilBoxFourierTerm a d (fun x r => F (M*x) (R*r))
        (γ/M) (sgn*2*Real.pi*M/((g:ℝ)*a*R)) (2*Real.pi*R/a) (k,l) := by
  by_cases hk : k=0
  · simp [weilFirstPoissonTerm,weilBoxFourierTerm,hk]
  let u := sgn*2*Real.pi*(k:ℝ)/((g:ℝ)*a)
  let f := wbProfile M γ u F
  have hi : R/2 ≤ 4*R := by linarith
  have E := poisson_coprime_inverse_twist a (-k*(d:ℤ)) (by positivity : 0 < R/2) hi
    (f:=f) (wb_profile_smooth H hM hR) (wb_profile_supp H)
  have scale (r : ℕ) : (∫ x in M/2..4*M, (1/((g*r:ℕ):ℂ))*F x (r:ℝ)*
      Complex.exp (((γ/x + sgn*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ):ℝ):ℂ)*Complex.I)) =
      (g:ℂ)⁻¹*f r := by
    dsimp only [f,wbProfile]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have e : sgn*2*Real.pi*(k:ℝ)*x/((g*r*a:ℕ):ℝ) = u*x/r := by
      push_cast; dsimp [u]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    rw [e]
    push_cast
    simp only [one_div,mul_inv_rev]; ring
  have he (r : ℕ) : -((k:ℝ)*(d:ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ)) =
      ((-k*(d:ℤ):ℤ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ) := by push_cast; ring
  simp only [weilFirstPoissonTerm,hk,ite_false,scale,he]
  calc _ = (g:ℂ)⁻¹ * ∑ r ∈ (Finset.Icc ⌈R/2⌉₊ ⌊4*R⌋₊).filter (fun r => Nat.Coprime r a),
         eC (((-k*(d:ℤ):ℤ):ℝ)*(((r:ZMod a)⁻¹).val:ℝ)/(a:ℝ))*f r := by
           rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
         rw [E,← mul_assoc,← tsum_mul_left,← tsum_mul_left]
         refine tsum_congr fun l => ?_
         rw [show (∫ r in R/2..4*R, f r * eC ((l:ℝ)*r/(a:ℝ))) = _ from
           wb_profile_transform F hR γ u a l]
         have eq : u*M/R = sgn*2*Real.pi*M/((g:ℝ)*a*R)*(k:ℝ) := by
           dsimp [u]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
         simp only [weilBoxFourierTerm,hk,ite_false,eq,Complex.ofReal_inv,Complex.ofReal_natCast,
           div_eq_mul_inv,mul_inv_rev]
         ring

private lemma wb_gcd_sum (d N : ℕ) (hd : 0 < d) :
    ∑ a ∈ Finset.Icc 1 N, (Nat.gcd d a:ℝ) ≤ (N:ℝ)*(d.divisors.card:ℝ) := by
  have localBd (a : ℕ) : (Nat.gcd d a:ℝ) ≤ ∑ t ∈ d.divisors, if t ∣ a then (t:ℝ) else 0 := by
    have mem : Nat.gcd d a ∈ d.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd.ne'⟩
    simpa [Nat.gcd_dvd_right] using (Finset.single_le_sum (f:=fun t => if t ∣ a then (t:ℝ) else 0)
      (fun i _ => by split_ifs <;> positivity) mem)
  have col (t : ℕ) (ht : t ∈ d.divisors) :
      (∑ a ∈ Finset.Icc 1 N, if t ∣ a then (t:ℝ) else 0) ≤ N := by
    have ht0 : (0:ℝ) < t := by exact_mod_cast Nat.pos_of_mem_divisors ht
    have sub : (Finset.Icc 1 N).filter (t ∣ ·) ⊆
        (Finset.range (N+1)).filter (fun a => a ≠ 0 ∧ t ∣ a) := by
      intro a ha
      obtain ⟨ha,hdiv⟩ := Finset.mem_filter.mp ha
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,hdiv⟩
    have hcard := (Finset.card_le_card sub).trans_eq (Nat.card_multiples' N t)
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← le_div_iff₀ ht0]
    exact (show (((Finset.Icc 1 N).filter (t ∣ ·)).card:ℝ) ≤ (N/t:ℕ) by exact_mod_cast hcard).trans
      Nat.cast_div_le
  calc _ ≤ ∑ a ∈ Finset.Icc 1 N, ∑ t ∈ d.divisors, if t ∣ a then (t:ℝ) else 0 :=
         Finset.sum_le_sum (fun a _ => localBd a)
    _ = _ := Finset.sum_comm
    _ ≤ ∑ _t ∈ d.divisors, (N:ℝ) := Finset.sum_le_sum col
    _ = _ := by simp [mul_comm]

/-- Fixed-modulus estimate after both Poisson summations. The second term is elementary
and is averaged over the moduli rather than bounded by `gcd(d,a) ≤ d`. -/
theorem weilFirstPoissonTerm_row (g d a : ℕ) [NeZero a] (hg : 0 < g) (hd : 0 < d)
    {M R B γ sgn : ℝ} {F : ℝ → ℝ → ℂ} (H : WeilBoxAmplitude M R B F)
    (hM : 0 < M) (hR : 0 < R) (hγ : 0 ≤ γ) (hsgn : |sgn| = 1) :
    ‖(a:ℂ)⁻¹*∑' k : ℤ, weilFirstPoissonTerm g d a M R γ sgn F k‖ ≤
      10^46*(B*M)*(1+γ/M)*((a.divisors.card:ℝ)^2*Real.sqrt a/M +
        (a.divisors.card:ℝ)*(Nat.gcd d a:ℝ)*(g:ℝ)*R^2/M^2) := by
  let F' := fun x r => F (M*x) (R*r)
  let P := sgn*2*Real.pi*M/((g:ℝ)*a*R)
  let Q := 2*Real.pi*R/a
  let T := weilBoxFourierTerm a d F' (γ/M) P Q
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have har : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_neZero a
  have hsg : sgn ≠ 0 := by intro e; simp [e] at hsgn
  have hp : P ≠ 0 := by dsimp [P]; exact div_ne_zero (by positivity) (by positivity)
  have hq : 0 < Q := by dsimp [Q]; positivity
  have A := H.normalize hM hR
  have hB := wb_nonneg A
  have ht := weilBoxFourierTerm_tsum a d hd A (div_nonneg hγ hM.le) hp hq.ne'
  have ht' : Summable (fun z => ‖T z‖) := ht.1
  have he : (a:ℂ)⁻¹ * ∑' k : ℤ, weilFirstPoissonTerm g d a M R γ sgn F k =
      ((M:ℂ)/((g:ℂ)*(a:ℂ)^2)) * ∑' z, T z := by
    simp_rw [weilFirstPoissonTerm_eq g d a γ sgn H hM hR]
    rw [tsum_mul_left,(Summable.of_norm ht').tsum_prod]
    change (a:ℂ)⁻¹ * (((M:ℂ)/((g:ℂ)*a))*(∑' k : ℤ, ∑' l : ℤ, T (k,l))) =
      ((M:ℂ)/((g:ℂ)*(a:ℂ)^2))*(∑' k : ℤ, ∑' l : ℤ, T (k,l))
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hmag : |P| = 2*Real.pi*M/((g:ℝ)*a*R) := by
    dsimp only [P]
    simp only [abs_div,abs_mul,hsgn,abs_of_pos hM,abs_of_pos hR,abs_of_pos hgr,
      abs_of_pos har,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2),one_mul]
  let D : ℝ := a.divisors.card
  let G : ℝ := Nat.gcd d a
  let U := D^2*Real.sqrt a/M+D*G*(g:ℝ)*R^2/M^2
  have hU : 0 ≤ U := by dsimp [U,D,G]; positivity
  have hpi : 1 ≤ (2*Real.pi)^2 := by nlinarith only [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  rw [he,norm_mul,norm_div,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hM]
  calc M/((g:ℝ)*(a:ℝ)^2) * ‖∑' z, T z‖
      ≤ M/((g:ℝ)*(a:ℝ)^2) * (10^46*B*(1+γ/M)*(D^2*Real.sqrt a/(|P| * |Q|)+D*G/|P|^2)) :=
         mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm ht').trans ht.2) (by positivity)
    _ = 10^46*(B*M)*(1+γ/M)*(U/(2*Real.pi)^2) := by
         rw [hmag,abs_of_pos hq]
         dsimp only [Q,U]
         field_simp [Real.pi_ne_zero]
         <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_self hU hpi) (by positivity)

set_option maxHeartbeats 600000 in
/-- The modulus need not be dyadically localized: any subset of the positive
moduli up to `4*A` is allowed. Only the transverse summation variable needs a smooth cutoff. -/
theorem weilFirstPoissonModuli_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {S : Finset ℕ} {g d : ℕ} {M A R γ B sgn : ℝ} {F : ℕ → ℝ → ℝ → ℂ},
      64 ≤ M → 1 ≤ g → 1 ≤ d → (d:ℝ) ≤ M → 1 ≤ A → 1 ≤ R →
      A ≤ 8*Real.sqrt M/g → R ≤ 8*Real.sqrt M/g → 0 ≤ γ → 0 ≤ B → |sgn| = 1 →
      (∀ a ∈ S, 1 ≤ a ∧ (a:ℝ) ≤ 4*A) → (∀ a ∈ S, WeilBoxAmplitude M R B (F a)) →
      ‖∑ a ∈ S, (a:ℂ)⁻¹*∑' k : ℤ, weilFirstPoissonTerm g d a M R γ sgn (F a) k‖ ≤
        C*(B*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)*(g:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨c,hc,hdiv⟩ := divisor_card_le_rpow (show 0 < δ/4 by positivity)
  refine ⟨3000*10^46*c^2,by positivity,?_⟩
  intro S g d M A R γ B sgn F hM0 hg hd hdM hA hR hAM hRM hγ hB hsg sh H
  have hM : 0 < M := by linarith
  have hM1 : 1 ≤ M := by linarith
  have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hgp : (0:ℝ) < g := by linarith
  let m := M^(1/4:ℝ)
  have m1 : 1 ≤ m := Real.one_le_rpow hM1 (by norm_num)
  have hm : 0 < m := by linarith
  have m2 : m^2 = Real.sqrt M := by
    dsimp only [m]
    rw [← Real.rpow_mul_natCast hM.le,Real.sqrt_eq_rpow]
    norm_num
  have m4 : m^4 = M := by
    dsimp only [m]
    rw [← Real.rpow_mul_natCast hM.le]
    norm_num
  have hA' := (le_div_iff₀ hgp).mp hAM
  have hR' := (le_div_iff₀ hgp).mp hRM
  have hAm : 4*A*(g:ℝ) ≤ 32*m^2 := by rw [m2]; linarith
  have hRm : R*(g:ℝ) ≤ 8*m^2 := by rw [m2]; exact hR'
  have hAlo : 0 < A := by linarith
  have hRlo : 0 < R := by linarith
  have hp4 : 0 ≤ 4*A := by positivity
  have hAs : 4*A ≤ 32*m^2 := (le_mul_of_one_le_right hp4 hg1).trans hAm
  have h4M : 4*A ≤ M^2 := by
    rw [m2] at hAs
    have hs := Real.sqrt_le_self_iff.mpr (Or.inr hM1)
    nlinarith only [hAs,hs,mul_nonneg hM.le (sub_nonneg.mpr (by linarith : 32 ≤ M))]
  let D := c*M^(δ/2)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have divbound (n : ℕ) (hn : 1 ≤ n) (hnM : (n:ℝ) ≤ M^2) : (n.divisors.card:ℝ) ≤ D := by
    apply (hdiv n hn).trans
    refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity) hnM (by positivity : 0 ≤ δ/4)).trans_eq ?_) hc.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM.le]
    congr 1; push_cast; ring
  have dd := divbound d hd (hdM.trans (le_self_pow₀ hM1 (by decide)))
  have ssub : S ⊆ Finset.Icc 1 ⌊4*A⌋₊ :=
    fun a ha => Finset.mem_Icc.mpr ⟨(sh a ha).1,(Nat.le_floor_iff hp4).mpr (sh a ha).2⟩
  have card : (S.card:ℝ) ≤ 4*A := by
    have e : S.card ≤ ⌊4*A⌋₊ := by simpa using Finset.card_le_card ssub
    exact (show (S.card:ℝ) ≤ (⌊4*A⌋₊:ℝ) by exact_mod_cast e).trans (Nat.floor_le hp4)
  have sumg : ∑ a ∈ S, (Nat.gcd d a:ℝ) ≤ (4*A)*D := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg ssub (fun _ _ _ => Nat.cast_nonneg _)).trans
    exact (wb_gcd_sum d _ hd).trans (mul_le_mul (Nat.floor_le hp4) dd (by positivity) hp4)
  let C₀ := 10^46*(B*M)*(1+γ/M)
  have cpos : 0 ≤ C₀ := by dsimp [C₀]; positivity
  let U := D^2*(6*m)/M
  let V := D*(g:ℝ)*R^2/M^2
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have row (a : ℕ) (ha : a ∈ S) :
      ‖(a:ℂ)⁻¹*∑' k, weilFirstPoissonTerm g d a M R γ sgn (F a) k‖ ≤ C₀*(U+V*(Nat.gcd d a:ℝ)) := by
    have ⟨ha1,ha4⟩ := sh a ha
    letI : NeZero a := ⟨by omega⟩
    have ds := divbound a ha1 (ha4.trans h4M)
    have sr : Real.sqrt (a:ℝ) ≤ 6*m := (Real.sqrt_le_left (by positivity)).mpr (by
      nlinarith only [ha4,hAs,sq_nonneg m])
    apply (weilFirstPoissonTerm_row g d a hg hd (H a ha) hM hRlo hγ hsg).trans
    apply mul_le_mul_of_nonneg_left _ cpos
    apply add_le_add
    · dsimp [U]; gcongr
    · dsimp [V]
      calc
        _ ≤ D*(Nat.gcd d a:ℝ)*(g:ℝ)*R^2/M^2 := by gcongr
        _ = _ := by ring
  have rr : (g:ℝ)*R^2 ≤ 64*M := by
    calc
      (g:ℝ)*R^2 ≤ (R*(g:ℝ))^2 := by
        nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg R) hgp.le) (sub_nonneg.mpr hg1)]
      _ ≤ (8*m^2)^2 := by gcongr
      _ = 64*M := by rw [← m4]; ring
  have e1 : 4*A*(6*m)/M ≤ 192/((g:ℝ)*m) := (div_le_div_iff₀ hM (by positivity)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right hAm (sq_nonneg m),m4])
  have e2 : (4*A)*((g:ℝ)*R^2)/M^2 ≤ 2048/((g:ℝ)*m) := by
    calc _ ≤ (4*A)*(64*M)/M^2 := by gcongr
      _ = (4*A)*64/M := by field_simp
      _ ≤ _ := (div_le_div_iff₀ hM (by positivity)).mpr (by
        have e := mul_le_mul_of_nonneg_right hAm hm.le
        have e' : m^3 ≤ m^4 := by nlinarith only [mul_nonneg (pow_nonneg hm.le 3) (sub_nonneg.mpr m1)]
        nlinarith only [e,e',m4])
  have geom : 4*A*(6*m)/M + (4*A)*((g:ℝ)*R^2)/M^2 ≤ 3000/((g:ℝ)*m) := by
    calc _ ≤ 192/((g:ℝ)*m)+2048/((g:ℝ)*m) := add_le_add e1 e2
      _ ≤ _ := by rw [← add_div]; gcongr <;> norm_num
  have d2 : D^2 = c^2*M^δ := by
    dsimp only [D]; rw [mul_pow,← Real.rpow_mul_natCast hM.le]
    congr 2; push_cast; ring
  have dmag : M^(-(1/4:ℝ)+δ) = m⁻¹*M^δ := by rw [Real.rpow_add hM,Real.rpow_neg hM.le]
  have gin : (g:ℝ)⁻¹ ≤ (g:ℝ)^(-(1/2:ℝ)) := by
    rw [Real.rpow_neg hgp.le,← Real.sqrt_eq_rpow]
    exact inv_anti₀ (Real.sqrt_pos.mpr hgp) (Real.sqrt_le_self_iff.mpr (Or.inr hg1))
  calc ‖∑ a ∈ S, (a:ℂ)⁻¹*∑' k : ℤ, weilFirstPoissonTerm g d a M R γ sgn (F a) k‖
      ≤ ∑ a ∈ S, ‖(a:ℂ)⁻¹*∑' k, weilFirstPoissonTerm g d a M R γ sgn (F a) k‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, C₀*(U+V*(Nat.gcd d a:ℝ)) := Finset.sum_le_sum row
    _ = C₀*((S.card:ℝ)*U+V*∑ a ∈ S, (Nat.gcd d a:ℝ)) := by
         rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
    _ ≤ C₀*((4*A)*U+V*((4*A)*D)) := by gcongr
    _ = C₀*D^2*(4*A*(6*m)/M+(4*A)*((g:ℝ)*R^2)/M^2) := by dsimp [U,V]; ring
    _ ≤ C₀*D^2*(3000/((g:ℝ)*m)) := by gcongr
    _ = (3000*10^46*c^2)*(B*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)*(g:ℝ)⁻¹ := by
         rw [d2,dmag]; dsimp [C₀]; simp only [div_eq_mul_inv,mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left gin (by positivity)

/-- Dyadic nonzero-frequency estimate. The two scales need not be ordered and there
is no upper restriction on `γ`. -/
theorem weilFirstPoissonBox_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g d : ℕ} {M A R γ B sgn : ℝ} {F : ℕ → ℝ → ℝ → ℂ},
      64 ≤ M → 1 ≤ g → 1 ≤ d → (d:ℝ) ≤ M → 1 ≤ A → 1 ≤ R →
      A ≤ 8*Real.sqrt M/g → R ≤ 8*Real.sqrt M/g → 0 ≤ γ → 0 ≤ B → |sgn| = 1 →
      (∀ a ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊, WeilBoxAmplitude M R B (F a)) →
      ‖weilFirstPoissonBox g d M A R γ sgn F‖ ≤
        C*(B*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)*(g:ℝ)^(-(1/2:ℝ)) := by
  obtain ⟨c,hc,h⟩ := weilFirstPoissonModuli_bound hδ
  refine ⟨c,hc,?_⟩
  intro g d M A R γ B sgn F hM hg hd hdM hA hR hAM hRM hγ hB hs hF
  apply h hM hg hd hdM hA hR hAM hRM hγ hB hs _ hF
  intro a ha
  obtain ⟨e1,e2⟩ := Finset.mem_Icc.mp ha
  have e := (Nat.ceil_le.mp e1 : A/2 ≤ (a:ℝ))
  exact ⟨Nat.cast_pos.mp (by linarith : (0:ℝ)<a), (Nat.le_floor_iff (by linarith)).mp e2⟩

/-- Ordinary mixed section derivative, taking `i` derivatives in `x` and then `j` in `r`. -/
def weilBoxPartial (F : ℝ → ℝ → ℂ) (i j : ℕ) (x r : ℝ) : ℂ :=
  iteratedDeriv j (fun s => iteratedDeriv i (fun t => F t s) x) r

private lemma wb_cd_dx (F : ℝ → ℝ → ℂ) (m : ℕ)
    (h : ContDiff ℝ ((m:WithTop ℕ∞)+1) (Function.uncurry F)) :
    ContDiff ℝ m (fun p : ℝ × ℝ => deriv (fun t => F t p.2) p.1) := by
  let G := fun (p : ℝ × ℝ) (t : ℝ) => F t p.2
  have hg : ContDiff ℝ ((m:WithTop ℕ∞)+1) (Function.uncurry G) :=
    h.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
  exact hg.fderiv_apply (g:=Prod.fst) (k:=fun _ => (1:ℝ)) contDiff_fst contDiff_const le_rfl

private lemma wb_cd_dr (F : ℝ → ℝ → ℂ) (m : ℕ)
    (h : ContDiff ℝ ((m:WithTop ℕ∞)+1) (Function.uncurry F)) :
    ContDiff ℝ m (fun p : ℝ × ℝ => deriv (F p.1) p.2) := by
  let G := fun (p : ℝ × ℝ) (t : ℝ) => F p.1 t
  have hg : ContDiff ℝ ((m:WithTop ℕ∞)+1) (Function.uncurry G) :=
    h.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact hg.fderiv_apply (g:=Prod.snd) (k:=fun _ => (1:ℝ)) contDiff_snd contDiff_const le_rfl

private lemma wb_cd_xs (F : ℝ → ℝ → ℂ) (i m : ℕ)
    (h : ContDiff ℝ ((m+i:ℕ):WithTop ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ m (fun p : ℝ × ℝ => iteratedDeriv i (fun t => F t p.2) p.1) := by
  induction i generalizing m with
  | zero =>
    rw [Nat.add_zero] at h
    change ContDiff ℝ m (fun p : ℝ × ℝ => iteratedDeriv 0 (fun t => F t p.2) p.1)
    simp only [iteratedDeriv_zero]
    exact h
  | succ i ih =>
    have h' := ih (m+1) (by simpa only [show m+1+i=m+(i+1) by omega] using h)
    simp only [iteratedDeriv_succ]
    apply wb_cd_dx (fun x r => iteratedDeriv i (fun t => F t r) x) m
    convert! h' using 1 <;> norm_num

private lemma wb_cd_mixed (F : ℝ → ℝ → ℂ) (i j m : ℕ)
    (h : ContDiff ℝ ((m+i+j:ℕ):WithTop ℕ∞) (Function.uncurry F)) :
    ContDiff ℝ m (Function.uncurry (weilBoxPartial F i j)) := by
  induction j generalizing m with
  | zero =>
    rw [Nat.add_zero] at h
    change ContDiff ℝ m (fun p : ℝ × ℝ => iteratedDeriv 0 (fun s => iteratedDeriv i (fun t => F t s) p.1) p.2)
    simp only [iteratedDeriv_zero]
    exact wb_cd_xs F i m h
  | succ j ih =>
    have h' := ih (m+1) (by simpa only [show m+1+i+j=m+i+(j+1) by omega] using h)
    change ContDiff ℝ m (fun p : ℝ × ℝ => iteratedDeriv (j+1) (fun s => iteratedDeriv i (fun t => F t s) p.1) p.2)
    simp only [iteratedDeriv_succ]
    apply wb_cd_dr (weilBoxPartial F i j) m
    convert! h' using 1 <;> norm_num

private lemma wb_iter_out {a b : ℝ} {f : ℝ → ℂ} (h : ∀ t ∉ Icc a b, f t = 0)
    (j : ℕ) (r : ℝ) (hr : r ∉ Icc a b) : iteratedDeriv j f r = 0 := by
  have he : f =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hr] with t ht
    exact h t ht
  simpa using he.iteratedDeriv_eq j

private lemma wb_open_support {a b : ℝ} {f : ℝ → ℂ} (hc : Continuous f)
    (h : ∀ x ∉ Icc a b, f x = 0) (x : ℝ) (hx : x ∉ Ioo a b) : f x = 0 := by
  have closed : IsClosed {t | f t=0} := isClosed_eq hc continuous_const
  have left : Iio a ⊆ {t | f t=0} := fun t ht => h t (fun e => not_lt_of_ge e.1 ht)
  have right : Ioi b ⊆ {t | f t=0} := fun t ht => h t (fun e => not_lt_of_ge e.2 ht)
  rcases le_or_gt x a with hxa | hxa
  · exact closure_minimal left closed (by rwa [closure_Iio])
  · exact closure_minimal right closed (by rw [closure_Ioi]; exact le_of_not_gt (fun e => hx ⟨hxa,e⟩))

/-- Input hypotheses in terms of standard, unbundled `C⁴` regularity, ordinary closed
rectangle support and the conventional scaled coordinate-derivative bounds. -/
structure WeilBoxTest (M R B : ℝ) (F : ℝ → ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 4 (Function.uncurry F)
  support : ∀ x r : ℝ, (x ∉ Icc (M/2) (4*M) ∨ r ∉ Icc (R/2) (4*R)) → F x r = 0
  bound : ∀ i j : ℕ, i+j ≤ 4 → ∀ x r : ℝ,
    ‖weilBoxPartial F i j x r‖ ≤ B*M^(-(i:ℝ))*R^(-(j:ℝ))

/-- No endpoint-jet hypotheses need be supplied by a user: continuity and support give
them, including at the boundary of the closed rectangle. -/
def WeilBoxAmplitude.ofContDiff {M R B : ℝ} {F : ℝ → ℝ → ℂ} (hM : 0 < M) (hR : 0 < R)
    (h : WeilBoxTest M R B F) : WeilBoxAmplitude M R B F := by
  have cd (i j : ℕ) (hij : i+j ≤ 3) : ContDiff ℝ 1 (Function.uncurry (weilBoxPartial F i j)) := by
    apply wb_cd_mixed F i j 1
    apply h.smooth.of_le
    exact_mod_cast (show 1+i+j≤4 by omega)
  have sx (i : ℕ) (x r : ℝ) (hx : x ∉ Icc (M/2) (4*M)) : iteratedDeriv i (fun t => F t r) x = 0 :=
    wb_iter_out (fun t ht => h.support t r (Or.inl ht)) i x hx
  have sr (i : ℕ) (x r : ℝ) (hr : r ∉ Icc (R/2) (4*R)) : iteratedDeriv i (fun t => F t r) x = 0 := by
    rw [show (fun t => F t r) = fun _ => 0 from funext (fun t => h.support t r (Or.inr hr))]
    simp
  refine ⟨weilBoxPartial F,by funext x r; simp [weilBoxPartial],h.smooth,fun i j e => (cd i j e).continuous,
    ?_,?_,?_,?_⟩
  · intro i hi x r
    have z := ((cd i 0 (by omega)).comp (contDiff_id.prodMk (contDiff_const (c:=r)))).differentiable
      (by decide : (1:WithTop ℕ∞) ≠ 0) x
    change HasDerivAt (fun y => iteratedDeriv 0 (fun s => iteratedDeriv i (fun t => F t s) y) r)
      (iteratedDeriv 0 (fun s => iteratedDeriv (i+1) (fun t => F t s) x) r) x
    simp only [iteratedDeriv_zero,iteratedDeriv_succ]
    exact z.hasDerivAt
  · intro i j hij x r
    have z := ((cd i j (by omega)).comp ((contDiff_const (c:=x)).prodMk contDiff_id)).differentiable
      (by decide : (1:WithTop ℕ∞) ≠ 0) r
    change HasDerivAt (iteratedDeriv j (fun s => iteratedDeriv i (fun t => F t s) x))
      (iteratedDeriv (j+1) (fun s => iteratedDeriv i (fun t => F t s) x) r) r
    rw [iteratedDeriv_succ]
    exact z.hasDerivAt
  · intro i j hij x r hxr
    have c := (cd i j hij).continuous
    rcases hxr with hx | hr
    · apply wb_open_support (c.comp (continuous_id.prodMk (continuous_const (y:=r)))) _ x hx
      intro t ht
      change iteratedDeriv j (fun s => iteratedDeriv i (fun y => F y s) t) r = 0
      rw [show (fun s => iteratedDeriv i (fun y => F y s) t) = fun _ => 0 from funext (fun s => sx i t s ht)]
      simp
    · exact wb_open_support (c.comp ((continuous_const (y:=x)).prodMk continuous_id))
        (fun s hs => wb_iter_out (sr i x) j s hs) r hr
  · intro i j hij x r
    simpa only [Real.rpow_neg hM.le,Real.rpow_neg hR.le,Real.rpow_natCast,div_eq_mul_inv,mul_inv_rev,
      mul_assoc,mul_comm (R^j)⁻¹ (M^i)⁻¹] using h.bound i j (by omega) x r

private lemma wb_test_nonneg {M A R B : ℝ} {F : ℕ → ℝ → ℝ → ℂ} (hA : 1 ≤ A)
    (H : ∀ a ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊, WeilBoxTest M R B (F a)) : 0 ≤ B := by
  have ha : ⌈A/2⌉₊ ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊ := by
    apply Finset.mem_Icc.mpr
    refine ⟨le_rfl,(Nat.le_floor_iff (by linarith)).mpr ?_⟩
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ A/2)]
  have e := (H _ ha).bound 0 0 (by decide) 0 0
  simpa using (norm_nonneg _).trans e

/-- The two original first-Poisson sums, oriented in either direction. The same constant
works for both. The longitudinal phase convention in either block may be chosen
independently, and the bound in fact needs no upper cutoff on `γ`. -/
theorem shiftedDivisor_nonzero_doublePoisson_weil_and_dual {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {M γ A R B s t : ℝ} {h g : ℕ} {F G : ℕ → ℝ → ℝ → ℂ},
      64 ≤ M → 0 ≤ γ → 1 ≤ h → (h:ℝ) ≤ M^(1/3:ℝ) → 1 ≤ g → g ∣ h →
      1 ≤ R → R ≤ A → A ≤ 8*Real.sqrt M/g → |s| = 1 → |t| = 1 →
      (∀ a ∈ Finset.Icc ⌈A/2⌉₊ ⌊4*A⌋₊, WeilBoxTest M R B (F a)) →
      (∀ r ∈ Finset.Icc ⌈R/2⌉₊ ⌊4*R⌋₊, WeilBoxTest M A B (G r)) →
      let E := C*(B*M)*M^(-(1/4:ℝ)+δ)*(1+γ/M)*(g:ℝ)^(-(1/2:ℝ))
      ‖weilFirstPoissonBox g (h/g) M A R γ s F‖ ≤ E ∧
      ‖weilFirstPoissonBox g (h/g) M R A γ t G‖ ≤ E := by
  obtain ⟨C,hC,hb⟩ := weilFirstPoissonBox_bound hδ
  refine ⟨C,hC,?_⟩
  intro M γ A R B s t h g F G hM hγ hh hhM hg hgh hR hRA hAM hs ht hf hG
  have hA := hR.trans hRA
  have hd : 1 ≤ h/g := Nat.div_pos (Nat.le_of_dvd hh hgh) hg
  have hM1 : 1 ≤ M := by linarith
  have hdM : ((h/g:ℕ):ℝ) ≤ M := by
    calc ((h/g:ℕ):ℝ) ≤ h := by exact_mod_cast Nat.div_le_self h g
      _ ≤ M^(1/3:ℝ) := hhM
      _ ≤ M := (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num : (1/3:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hB := wb_test_nonneg hA hf
  exact ⟨hb hM hg hd hdM hA hR hAM (hRA.trans hAM) hγ hB hs (fun a ha =>
      WeilBoxAmplitude.ofContDiff (by linarith) (by linarith) (hf a ha)),
    hb hM hg hd hdM hR hA (hRA.trans hAM) hAM hγ hB ht (fun r hr =>
      WeilBoxAmplitude.ofContDiff (by linarith) (by linarith) (hG r hr))⟩

end
end HeathBrown1979
