import Conjectures.TriangleLogSaving.SM24.Lower
import Conjectures.TriangleLogSaving.SM24.Geometry24

open Real Filter

namespace Mesh24

/-- The phase factor is kept separate so that only three facts about the
Riemann–Siegel expansion enter the window argument. -/
noncomputable def trueZ (θ : ℂ → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * θ z) * riemannZeta (1/2 + Complex.I*z)

def GammaData (q : ℝ) (θ : ℂ → ℂ) : Prop :=
  ∀ u : ℝ, 2*q^16 ≤ Real.log u → Real.log u ≤ 2*q^16+5 → 2 ≤ u →
    (q^16 * 3 / 4 ≤ (deriv θ (u:ℂ)).re ∧ (deriv θ (u:ℂ)).re ≤ q^16 * 5 / 4) ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1/10000 →
      Real.exp (-(q^16 / 1000)) ≤ ‖Complex.exp (Complex.I * θ ((u:ℂ) - (y:ℂ)*Complex.I))‖

def Reflects (Z : ℂ → ℂ) : Prop :=
  ∀ u y : ℝ, 2 ≤ u → 0 ≤ y → y ≤ 1/10000 →
    ‖Z ((u:ℂ)+(y:ℂ)*Complex.I)‖ = ‖Z ((u:ℂ)-(y:ℂ)*Complex.I)‖

def Strip (q t l : ℝ) (Z Y : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, t+1 ≤ z.re → z.re ≤ t+l - 1 →
    |z.im| ≤ 1/10000 → AnalyticAt ℂ Z z ∧ AnalyticAt ℂ Y z ∧
    ‖Z z‖ ≤ Real.exp (5*q^16) ∧ ‖Y z - Z z‖ ≤ Real.exp (-(1.48*q^16))

private theorem relative_error {B : ℝ} {Z Y : ℂ} (hB : 0 < B)
    (hZ : exp (-(1.455*B)) ≤ ‖Z‖) (he : ‖Y-Z‖ ≤ exp (-(1.48*B))) :
    Z ≠ 0 ∧ Y ≠ 0 ∧ ‖Y-Z‖ ≤ exp (-(B/50))*‖Z‖ := by
  have hn : 0 < ‖Z‖ := (exp_pos _).trans_le hZ
  refine ⟨norm_pos_iff.mp hn, ?_, ?_⟩
  · intro hy
    rw [hy, zero_sub, norm_neg] at he
    exact (not_lt_of_ge (hZ.trans he)) (exp_lt_exp.mpr (by linarith))
  · apply he.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hZ (exp_pos _).le)
    rw [← exp_add, exp_le_exp]
    linarith

theorem local_control (rh : RiemannHypothesis) :
    ∀ᶠ q : ℝ in atTop, ∀ (K : ℕ) (t l a c : ℝ) (θ Y : ℂ → ℂ),
      log K = q^16 → 1000 ≤ K → 0 < t →
      (∀ u ∈ Set.Icc t (t+l), Fits K u) → t+a+2 ≤ c → c+a+2 ≤ t+l →
      GammaData q θ → Reflects (trueZ θ) → Strip q t l (trueZ θ) Y →
      Local q a c (trueZ θ) Y := by
  filter_upwards [eventually_ge_atTop (10000:ℝ), gw_lower rh] with q hq hl
  intro K t l a c θ Y hlog hK ht hw hc hce hg hr hp
  have hq0 : 0 < q := by linarith
  have hpos : 0 < q^16 := by positivity
  have hdom (x : ℝ) (hx : |x-c| ≤ a+1) : t+1 ≤ x ∧ x ≤ t+l-1 := by
    obtain ⟨_,_⟩ := abs_le.mp hx
    constructor <;> linarith
  have hside (z : ℂ) (hx : |z.re-c| ≤ a+1) (hy : |z.im| ≤ 1/10000) :
      AnalyticAt ℂ (trueZ θ) z ∧ ‖trueZ θ z‖ ≤ exp (5*q^16) ∧ (trueZ θ z = 0 → z.im = 0) := by
    obtain ⟨hs,he⟩ := hdom _ hx
    have ha := hp z hs he hy
    refine ⟨ha.1,ha.2.2.1,?_⟩
    intro hf
    have hz := (mul_eq_zero.mp hf).resolve_left (Complex.exp_ne_zero _)
    have hzeta := zeta_re rh _ hz (by simp; linarith)
    norm_num at hzeta
    linarith
  have hlow (z : ℂ) (hx : |z.re-c| ≤ a+1/2) (hy : |z.im| ≤ 1/10000)
      (hη : 1/q^22 ≤ |z.im|) : exp (-(1.45*q^16)) ≤ ‖trueZ θ z‖ := by
    obtain ⟨hs,he⟩ := hdom z.re (by linarith)
    obtain ⟨hu,hl',hu'⟩ := coord hK hlog (show 0 < z.re by linarith)
      (hw z.re ⟨by linarith, by linarith⟩)
    have hu2 : 2 ≤ z.re := by linarith
    have hy0 := abs_nonneg z.im
    have hswap : ‖trueZ θ z‖ = ‖trueZ θ ((z.re:ℂ)-((|z.im|:ℝ):ℂ)*Complex.I)‖ := by
      rcases le_total 0 z.im with hi|hi
      · rw [abs_of_nonneg hi, ← hr z.re z.im hu2 hi (by simpa [abs_of_nonneg hi] using hy), Complex.re_add_im]
      · rw [abs_of_nonpos hi, Complex.ofReal_neg, neg_mul, sub_neg_eq_add, Complex.re_add_im]
    rw [hswap, trueZ, norm_mul]
    have phase := (hg _ hl' hu' hu2).2 _ hy0 hy
    have core := hl z.re _ (by linarith) hl' hu' hη hy
    have heq : (1/2 + Complex.I*((z.re:ℂ) - ((|z.im|:ℝ):ℂ)*Complex.I)) =
        (((1/2+|z.im|:ℝ):ℂ)+(z.re:ℂ)*Complex.I) := by
      apply Complex.ext <;> simp
    rw [heq]
    apply le_trans _ (mul_le_mul phase core (exp_pos _).le (norm_nonneg _))
    rw [← exp_add, exp_le_exp]
    linarith
  intro z hx hy
  obtain ⟨hs,he⟩ := hdom z.re (by linarith)
  obtain ⟨hz,hy',_,ha⟩ := hp z hs he hy
  exact ⟨hz,hy',fun h => relative_error hpos (propagate hq a c _ hside hlow z hx hy h) ha⟩

end Mesh24
