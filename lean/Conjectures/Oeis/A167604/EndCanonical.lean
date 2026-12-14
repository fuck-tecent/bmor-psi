import Conjectures.Oeis.A167604.ChuaAll
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order

/- Private analytic reduction. GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Append to PrimeWitness.lean with headers combined. -/
namespace ChuaExplicitIndexed
open scoped ComplexConjugate
noncomputable section

/-- The nontrivial zero term divided by sqrt(x), with ordinate g. -/
def zeroTerm (x g : ℝ) : ℂ :=
  Complex.exp (↑(g * Real.log x) * Complex.I) / (1 + (g:ℂ) * Complex.I)^2

theorem zeroTerm_norm (x g : ℝ) : ‖zeroTerm x g‖ = 1 / (1 + g^2) := by
  rw [zeroTerm, norm_div, Complex.norm_exp_ofReal_mul_I, norm_pow, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.one_im,
    Complex.mul_im, mul_zero, mul_one, add_zero, zero_add, sub_zero, sq]

def trivialTerm (x : ℝ) (a n : ℕ) : ℝ :=
  (x^(a + 2*n))⁻¹ / ((1/2:ℝ) - ↑(a+2*n:ℕ))^2

private theorem trivial_nonneg {x : ℝ} (hx : 2 ≤ x) (a n : ℕ) :
    0 ≤ trivialTerm x a n := by
  have h : 0 ≤ x := by linarith
  unfold trivialTerm
  positivity

private theorem trivial_le {x : ℝ} (hx : 2 ≤ x) (a n : ℕ) :
    trivialTerm x a n ≤ 4 * (1/2:ℝ)^n := by
  let m := a+2*n
  have hp : 0 < x := by linarith only [hx]
  have hden : (1/4 : ℝ) ≤ (1/2 - (m:ℝ))^2 := by
    by_cases hm : m = 0
    · rw [hm]
      norm_num
    have hmn : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith only [hmn]
  have hex : (2:ℝ)^n ≤ x^m :=
    le_trans (pow_le_pow_left₀ (by norm_num) hx n)
      (pow_le_pow_right₀ (by linarith : 1 ≤ x) (by dsimp [m]; omega))
  have hinv := (inv_le_inv₀ (by positivity) (by positivity)).mpr hex
  unfold trivialTerm
  calc
    _ ≤ ((2:ℝ)^n)⁻¹ / (1/4) :=
      div_le_div₀ (by positivity) hinv (by norm_num) hden
    _ = _ := by rw [← inv_pow, one_div]; ring

theorem trivial_sum {x : ℝ} (hx : 2 ≤ x) (a : ℕ) :
    |∑' n, trivialTerm x a n| ≤ 8 := by
  have hG := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hS := Summable.of_nonneg_of_le (trivial_nonneg hx a) (trivial_le hx a) (hG.mul_left 4)
  rw [abs_of_nonneg (tsum_nonneg (trivial_nonneg hx a))]
  refine (hS.tsum_le_tsum (trivial_le hx a) (hG.mul_left 4)).trans ?_
  rw [hG.tsum_mul_left,
    tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

/-- Residue bound for the order-two smoothing kernel. -/
theorem kernel_bound {x L : ℝ} (hx : 1000000 ≤ x) (hL : 0 ≤ L)
    {A B : ℂ} (hA : ‖A‖ ≤ L + 12) (hB : ‖B‖ ≤ 1020) :
    8 + ‖((Real.sqrt x : ℂ)⁻¹) * (B + (Real.log x : ℂ) * A)‖ ≤
      Real.sqrt x * (1 + 1/100 * L) := by
  have hx0 : 0 ≤ x := by linarith
  have hy : 1000 ≤ Real.sqrt x := by
    apply (Real.le_sqrt (by norm_num) hx0).mpr
    linarith only [hx]
  have hy0 : 0 < Real.sqrt x := by linarith
  have ht := Real.log_le_sub_one_of_pos hy0
  rw [Real.log_sqrt hx0] at ht
  have hl : 0 ≤ Real.log x := Real.log_nonneg (by linarith only [hx])
  have hin : ‖B + (Real.log x : ℂ) * A‖ ≤ Real.sqrt x * (26 + 2*L) := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
    linarith only [hB, hy,
      mul_le_mul_of_nonneg_left hA hl,
      mul_le_mul_of_nonneg_right (show Real.log x ≤ 2 * Real.sqrt x by linarith only [ht])
        (show 0 ≤ L + 12 by linarith only [hL])]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0]
  have hr := mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr hy0.le)
  rw [inv_mul_cancel_left₀ hy0.ne'] at hr
  linarith only [hr,hy,hL,mul_le_mul_of_nonneg_right hy hL]

/-- Analytic input for the smoothed explicit formula at one character.
u and v denote the values of the digamma function minus log π at
(3/2 + a)/2 and (-1/2 + a)/2, respectively. du and dv are the
corresponding trigamma values. A and B are L'/L and its derivative
at 3/2. The two left-side values are at -1/2. -/
structure Data (x : ℝ) (f : ℕ) (δ : ℝ) (W : ℂ) where
  ι : Type
  ords : ι → ℝ
  offset : ℕ
  u : ℝ
  v : ℝ
  du : ℝ
  dv : ℝ
  A : ℂ
  B : ℂ
  leftA : ℂ
  leftB : ℂ
  hu : |u| ≤ 7
  hu' : u ≤ 0
  hv : |v| ≤ 7
  hdu : |du| ≤ 20
  hdv : |dv| ≤ 20
  hA : ‖A‖ ≤ 3
  hA1 : δ = 1 → A.re ≤ 0
  hB : ‖B‖ ≤ 1000
  left_eq : leftA = (↑(-Real.log f - (v+u)/2) : ℂ) - conj A
  left_deriv_eq : leftB = (↑((du-dv)/4) : ℂ) + conj B
  summable : Summable fun n => 1 / (1 + (ords n)^2)
  hadamard : (∑' n, 1 / (1 + (ords n)^2)) =
    8*δ/3 + Real.log f/2 + u/2 + A.re
  explicit : W - (↑(4*δ*x/9):ℂ) =
    -(Real.sqrt x : ℂ) * (∑' n, zeroTerm x (ords n)) -
      ((∑' n, trivialTerm x offset n):ℝ) -
      ((Real.sqrt x : ℂ)⁻¹) * (leftB + (Real.log x : ℂ) * leftA)

variable {x δ : ℝ} {f : ℕ} {W : ℂ}

private theorem left_bounds (h : Data x f δ W) (hf : 0 < f) :
    ‖h.leftA‖ ≤ Real.log f + 12 ∧ ‖h.leftB‖ ≤ 1020 := by
  have hL : 0 ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
  obtain ⟨hu1,hu2⟩ := abs_le.mp h.hu
  obtain ⟨hv1,hv2⟩ := abs_le.mp h.hv
  obtain ⟨hd1,hd2⟩ := abs_le.mp h.hdu
  obtain ⟨hd3,hd4⟩ := abs_le.mp h.hdv
  constructor
  · rw [h.left_eq]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have ha : |-Real.log f - (h.v+h.u)/2| ≤ Real.log f + 7 := by
      rw [abs_le]; constructor <;> linarith only [hu1,hu2,hv1,hv2,hL]
    linarith only [ha,h.hA]
  · rw [h.left_deriv_eq]
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have hb : |(h.du-h.dv)/4| ≤ 10 := by
      rw [abs_le]; constructor <;> linarith only [hd1,hd2,hd3,hd4]
    linarith only [hb,h.hB]

theorem zero_sum_bound (h : Data x f δ W) (hδ : δ = 0 ∨ δ = 1) :
    ‖∑' n, zeroTerm x (h.ords n)‖ ≤ Real.log f/2 + 3 := by
  have hs : Summable (fun n => ‖zeroTerm x (h.ords n)‖) := by
    simp only [zeroTerm_norm]
    exact h.summable
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  simp only [zeroTerm_norm, h.hadamard]
  rcases hδ with hd | hd
  · linarith only [hd,h.hu', h.hA, Complex.re_le_norm h.A]
  · linarith only [hd,h.hu',h.hA1 hd]

theorem estimate (h : Data x f δ W) (hx : 1000000 ≤ x) (hf : 0 < f)
    (hδ : δ = 0 ∨ δ = 1) :
    ‖W - (↑(4*δ*x/9):ℂ)‖ ≤ (51/100 * Real.log f + 4) * Real.sqrt x := by
  obtain ⟨hA,hB⟩ := left_bounds h hf
  have hL : 0 ≤ Real.log f := Real.log_nonneg (by exact_mod_cast hf)
  have hk := kernel_bound hx hL hA hB
  rw [h.explicit]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  linarith only [hk, trivial_sum (by linarith only [hx] : 2 ≤ x) h.offset,
    mul_le_mul_of_nonneg_left (zero_sum_bound h hδ) (Real.sqrt_nonneg x)]

/-- The principal and primitive nonprincipal explicit-formula inputs at a
fixed real cutoff. This proposition must be supplied by analytic lemmas. -/
def FormulaAt (x : ℝ) : Prop :=
  Nonempty (Data x 1 1 (↑(∑ n ∈ ChuaPrime.terms x, ChuaPrime.weight x n) : ℂ)) ∧
  ∀ f : ℕ, 0 < f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
    Nonempty (Data x f 0 (ChuaPrime.twist x χ))

theorem raw (hx : 1000000 ≤ x) (h : FormulaAt x) : ChuaPrime.Raw x := by
  constructor
  · obtain ⟨h1⟩ := h.1
    have hmain := estimate h1 hx (by decide) (Or.inr rfl)
    rw [mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Nat.cast_one, Real.log_one,
      mul_zero, zero_add] at hmain
    exact hmain
  · intro f hf χ hprim hne
    obtain ⟨hχ⟩ := h.2 f hf χ hprim hne
    have hh := estimate hχ hx hf (Or.inl rfl)
    rw [mul_zero, zero_mul, zero_div, Complex.ofReal_zero, sub_zero] at hh
    exact hh

theorem raw_of_data (h : ∀ x : ℝ, 1000000 ≤ x → FormulaAt x) :
    ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x := fun x hx => raw hx (h x hx)

end
end ChuaExplicitIndexed


/- Gamma-factor constants for the private A167604 argument.
  Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1). -/
namespace ChuaGamma
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Offset t is either -1/4 or 1/4 according to parity. The digamma at
1+t is the following series minus Euler's constant. -/
def psiTerm (t : ℝ) (n : ℕ) : ℝ :=
  t / (((n:ℝ)+1) * ((n:ℝ)+1+t))

def triTerm (t : ℝ) (n : ℕ) : ℝ := 1 / ((n:ℝ)+1+t)^2

def u (γ t : ℝ) := (∑' n, psiTerm t n) - γ - Real.log Real.pi
def v (γ t : ℝ) := u γ t - 1/t
def du (t : ℝ) := ∑' n, triTerm t n
def dv (t : ℝ) := du t + 1/t^2

private def tel (n : ℕ) := 1 / ((n:ℝ)+1) - 1 / ((↑(n+1:ℕ):ℝ)+1)

private theorem tel_eq (n : ℕ) :
    tel n = 1 / (((n:ℝ)+1)*((n:ℝ)+2)) := by
  unfold tel
  push_cast
  field_simp
  ring

private theorem tel_nonneg (n : ℕ) : 0 ≤ tel n := by
  rw [tel_eq]
  positivity

private theorem tel_sum (n : ℕ) : ∑ j ∈ range n, tel j ≤ 1 := by
  unfold tel
  rw [sum_range_sub' (fun i => 1 / ((i:ℝ)+1)) n]
  rw [Nat.cast_zero, zero_add, div_one]
  exact sub_le_self _ (by positivity)

private theorem tel_series : Summable tel := summable_of_sum_range_le tel_nonneg tel_sum

private theorem tel_le : ∑' n, tel n ≤ 1 := tel_series.tsum_le_of_sum_range_le tel_sum

private theorem psi_le {t : ℝ} (ht : t = -1/4 ∨ t = 1/4) (n : ℕ) :
    ‖psiTerm t n‖ ≤ (2/3)*tel n := by
  have h : (0:ℝ) < (n:ℝ)+1+t := by
    rcases ht with h | h <;> linarith only [h,Nat.cast_nonneg (α := ℝ) n]
  have ha : |t| = 1/4 := by rcases ht with rfl | rfl <;> norm_num
  rw [psiTerm, Real.norm_eq_abs, abs_div, ha, abs_of_pos (mul_pos (by positivity) h), tel_eq]
  have hn := Nat.cast_nonneg (α := ℝ) n
  field_simp
  rcases ht with rfl | rfl <;> linarith

private theorem tri_le {t : ℝ} (ht : t = -1/4 ∨ t = 1/4) (n : ℕ) :
    triTerm t n ≤ 4 * tel n := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h : (0:ℝ) < (n:ℝ)+1+t := by rcases ht with h | h <;> linarith
  rw [triTerm,tel_eq]
  field_simp
  rcases ht with rfl | rfl <;> nlinarith

theorem gammaSum {t : ℝ} (ht : t = -1/4 ∨ t = 1/4) :
    |∑' n, psiTerm t n| ≤ 2/3 ∧ 0 ≤ du t ∧ du t ≤ 4 := by
  have hp := Summable.of_nonneg_of_le (fun n => norm_nonneg (psiTerm t n)) (psi_le ht)
    (tel_series.mul_left (2/3))
  have hp' := hp.tsum_le_tsum (psi_le ht) (tel_series.mul_left (2/3))
  rw [tel_series.tsum_mul_left] at hp'
  have hpos : ∀ n, 0 ≤ triTerm t n := fun n => div_nonneg zero_le_one (sq_nonneg _)
  have hd := Summable.of_nonneg_of_le hpos (tri_le ht) (tel_series.mul_left 4)
  have hd' := hd.tsum_le_tsum (tri_le ht) (tel_series.mul_left 4)
  rw [tel_series.tsum_mul_left] at hd'
  refine ⟨?_,tsum_nonneg hpos,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hp).trans (by linarith only [hp',tel_le])
  · unfold du
    linarith only [hd',tel_le]

theorem log_pi_bounds : 2/3 ≤ Real.log Real.pi ∧ Real.log Real.pi ≤ 2 := by
  have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2) Real.two_le_pi
  have h2 : (2:ℝ) ≤ Real.log ((2:ℝ)^3) := by
    rw [Real.le_log_iff_exp_le (by norm_num),
      show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  have h4 := Real.log_le_log Real.pi_pos Real.pi_le_four
  have he : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.exp_one_gt_d9]
  rw [Real.log_pow] at h2
  push_cast at h2
  exact ⟨by linarith, h4.trans he⟩

theorem bounds {γ t : ℝ} (hγ : 0 ≤ γ ∧ γ ≤ 1) (ht : t = -1/4 ∨ t = 1/4) :
    |u γ t| ≤ 7 ∧ u γ t ≤ 0 ∧ |v γ t| ≤ 7 ∧ |du t| ≤ 20 ∧ |dv t| ≤ 20 := by
  obtain ⟨h₁,h₂⟩ := hγ
  obtain ⟨hp,hd,h4⟩ := gammaSum ht
  obtain ⟨hl,hr⟩ := abs_le.mp hp
  obtain ⟨hpi,hpi'⟩ := log_pi_bounds
  have htv : 1 / t^2 = 16 := by rcases ht with rfl | rfl <;> norm_num
  unfold v dv u
  rw [htv]
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩, by linarith, ?_,
    abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  rcases ht with rfl | rfl
  · rw [abs_le]; constructor <;> linarith
  · have ht : 0 ≤ ∑' n, psiTerm (1/4) n :=
      tsum_nonneg fun n => by unfold psiTerm; positivity
    rw [abs_le]; constructor <;> linarith

end
end ChuaGamma


open Finset
open scoped ArithmeticFunction

/-!
Absolute Euler-series estimates at 3/2. These use only a finite
divisor convolution and telescoping bounds, without zero hypotheses.
Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
-/
namespace ChuaEuler

noncomputable def W (n : ℕ) : ℝ := (n : ℝ) * Real.sqrt n
noncomputable def A (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Real.log n * f (Real.log n) / W n
noncomputable def F (P : ℝ → ℝ) (n : ℕ) : ℝ :=
  P (Real.log n) / Real.sqrt n

theorem step_aux (l h u : ℝ) (hu : 1 ≤ u) (hu' : u ≤ 5/4)
    (hl : 0 ≤ l) (hh : l ≤ h) (hd : h-l ≤ 2*(u-1)) :
    2 * (u-1) * (h * 1) ≤ u * (2*l+5) - (2*h+5) ∧
    2 * (u-1) * (h * h) ≤ u * (2*l^2+10*l+25) - (2*h^2+10*h+25) := by
  have hu0 : 0 ≤ u := by linarith
  have h0 : 0 ≤ (u-1)*(5-4*u) := mul_nonneg (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_left hd hu0
  constructor
  · linarith only [h0, h1]
  · have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2*h + 2*l + 10 by linarith)
    have h3 := mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ u*(u-1) from
        mul_nonneg hu0 (sub_nonneg.mpr hu))
    have h4 := mul_nonneg h0 (show 0 ≤ h by linarith)
    linarith only [h0, h2, h3, h4]

theorem root_step (x : ℝ) (hx : 2 ≤ x) :
    let u := Real.sqrt (x+1) / Real.sqrt x
    1 ≤ u ∧ u ≤ 5/4 ∧ 1/(x+1) ≤ 2*(u-1) ∧
    Real.log (x+1) - Real.log x ≤ 2*(u-1) := by
  let u := Real.sqrt (x+1) / Real.sqrt x
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x+1 := by linarith
  have hu : 1 ≤ u := by
    apply (one_le_div (Real.sqrt_pos_of_pos hx0)).mpr
    exact Real.sqrt_le_sqrt (by linarith)
  have hq : u^2 = (x+1)/x := by
    dsimp [u]
    rw [div_pow, Real.sq_sqrt hy0.le, Real.sq_sqrt hx0.le]
  have hq' : u^2*x = x+1 := (eq_div_iff hx0.ne').mp hq
  refine ⟨hu, ?_, ?_, ?_⟩
  · change u ≤ 5/4
    apply (sq_le_sq₀ (by linarith : 0 ≤ u) (by norm_num : (0:ℝ) ≤ 5/4)).mp
    rw [hq]
    exact (div_le_iff₀ hx0).mpr (by linarith)
  · change 1/(x+1) ≤ 2*(u-1)
    have hq'' : (x+1) * (1/u)^2 = x := by
      have hu0 : 0 < u := by linarith
      field_simp
      linarith only [hq']
    have huv : 2 - 2*u ≤ (1/u)^2 - 1 := by
      have hu0 : 0 < u := by linarith
      have hi : 2-u ≤ 1/u := by
        rw [le_div_iff₀ hu0]
        nlinarith only [sq_nonneg (u-1)]
      nlinarith only [hi, sq_nonneg (1/u-1)]
    rw [div_le_iff₀ hy0]
    linarith only [hq'', mul_le_mul_of_nonneg_left huv hy0.le]
  · change Real.log (x+1) - Real.log x ≤ 2*(u-1)
    have hu0 : 0 < u := by linarith
    have hl := Real.log_le_sub_one_of_pos hu0
    dsimp [u] at hl ⊢
    rw [Real.log_div (Real.sqrt_ne_zero'.mpr hy0) (Real.sqrt_ne_zero'.mpr hx0),
      Real.log_sqrt hy0.le, Real.log_sqrt hx0.le] at hl
    linarith only [hl]

theorem A_step (f P : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (he : ∀ l h u : ℝ, 1 ≤ u → u ≤ 5/4 → 0 ≤ l → l ≤ h → h-l ≤ 2*(u-1) →
       2*(u-1)*(h*f h) ≤ u * P l - P h) {n : ℕ} (hn : 2 ≤ n) :
    A f (n+1) + F P (n+1) ≤ F P n := by
  let x := (n : ℝ)
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hn
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < x+1 := by linarith
  have hlog := Real.log_nonneg (show 1 ≤ x by linarith)
  have hle := Real.log_le_log hx0 (show x ≤ x+1 by linarith)
  obtain ⟨h1,h2,h3,h4⟩ := root_step x hx
  have hr := he _ _ _ h1 h2 hlog hle h4
  have h0 := hlog.trans hle
  have hh := mul_le_mul_of_nonneg_right h3 (mul_nonneg h0 (hf _ h0))
  unfold A W F
  rw [Nat.cast_add, Nat.cast_one]
  change Real.log (x+1)*f (Real.log (x+1))/((x+1)*Real.sqrt (x+1)) +
    P (Real.log (x+1))/Real.sqrt (x+1) ≤ P (Real.log x)/Real.sqrt x
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos_of_pos hy0)).mp
  rw [add_mul, ← div_div, div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hy0),
    div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr hy0)]
  rw [show P (Real.log x) / Real.sqrt x * Real.sqrt (x+1) =
      Real.sqrt (x+1) / Real.sqrt x * P (Real.log x) by ring]
  rw [div_mul_eq_mul_div, one_mul] at hh
  linarith only [hr,hh]

theorem A_sum (f P : ℝ → ℝ) (hf : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hp : ∀ x, 0 ≤ x → 0 ≤ P x)
    (he : ∀ l h u : ℝ, 1 ≤ u → u ≤ 5/4 → 0 ≤ l → l ≤ h → h-l ≤ 2*(u-1) →
       2*(u-1)*(h*f h) ≤ u * P l - P h)
    (c : ℝ) (hbase : A f 2 + F P 2 ≤ c) {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Icc 1 N, A f n ≤ c := by
  have haux (k : ℕ) (hk : 2 ≤ k) : (∑ n ∈ Icc 1 k, A f n) + F P k ≤ c := by
    induction k, hk using Nat.le_induction with
    | base =>
      rw [show Icc 1 2 = ({1,2} : Finset ℕ) by decide, sum_insert (by decide),
        sum_singleton, show A f 1 = 0 by simp [A], zero_add]
      exact hbase
    | succ k hk ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      linarith only [ih, A_step f P hf he hk]
  apply le_trans (le_add_of_nonneg_right _) (haux N hN)
  exact div_nonneg (hp _ (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))))
    (Real.sqrt_nonneg _)

theorem A_base :
    A (fun _ => 1) 2 + F (fun l => 2*l+5) 2 ≤ 5 ∧
    A (fun l => l) 2 + F (fun l => 2*l^2+10*l+25) 2 ≤ 25 := by
  have h0 := Real.sqrt_pos_of_pos (by norm_num : (0:ℝ)<2)
  have h1 : (7/5:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.log 2 ≤ 7/10 := by linarith only [Real.log_two_lt_d9]
  have h3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have h4 : Real.log 2 ^ 2 ≤ (7/10:ℝ)^2 :=
    (sq_le_sq₀ h3 (by norm_num)).mpr h2
  unfold A W F
  norm_num only [Nat.cast_ofNat, mul_one]
  constructor
  · field_simp
    linarith only [h1,h2]
  · field_simp
    linarith only [h1,h2,h4]

theorem A0_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Icc 1 N, A (fun _ => 1) n ≤ 5 := by
  exact A_sum _ (fun l => 2*l+5) (fun _ _ => zero_le_one)
    (fun l hl => by linarith)
    (fun l h u hu hu' hl hh hd => (step_aux l h u hu hu' hl hh hd).1)
    _ A_base.1 hN

theorem A1_sum {N : ℕ} (hN : 2 ≤ N) :
    ∑ n ∈ Icc 1 N, A (fun l => l) n ≤ 25 := by
  exact A_sum _ (fun l => 2*l^2+10*l+25) (fun _ h => h)
    (fun l hl => by positivity)
    (fun l h u hu hu' hl hh hd => (step_aux l h u hu hu' hl hh hd).2)
    _ A_base.2 hN

theorem factor5 : 5/3 ≤ ∑ i ∈ Icc 1 5, 1 / W i := by
  have h2 : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h3 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h4 : Real.sqrt 4 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h5 : Real.sqrt 5 ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have c2 : (1/3:ℝ) ≤ 1 / W 2 := by
    unfold W
    norm_num only [Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have c3 : (1/6:ℝ) ≤ 1 / W 3 := by
    unfold W
    norm_num only [Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have c4 : (1/8:ℝ) ≤ 1 / W 4 := by
    unfold W
    norm_num only [Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have c5 : (1/15:ℝ) ≤ 1 / W 5 := by
    unfold W
    norm_num only [Nat.cast_ofNat]
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [show Icc 1 5 = ({1,2,3,4,5}:Finset ℕ) by decide,
      sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
      sum_insert (by decide), sum_singleton, show W 1 = 1 by simp [W]]
  linarith only [c2,c3,c4,c5]

noncomputable def U (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  Λ n * f (Real.log n) / W n

theorem W_nonneg (n : ℕ) : 0 ≤ W n := by unfold W; positivity

theorem W_mul (a b : ℕ) : W (a*b) = W a * W b := by
  unfold W
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem log_nat_nonneg (n : ℕ) : 0 ≤ Real.log n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))

theorem U_nonneg (f : ℝ → ℝ) (hf : ∀ l, 0 ≤ l → 0 ≤ f l) (n : ℕ) :
    0 ≤ U f n :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
     (hf _ (log_nat_nonneg n))) (W_nonneg n)

/-- At product n, the second coordinates of the pairs are distinct divisors.
The identity for the divisor sum of Λ converts them to log n. -/
theorem conv_row (f : ℝ → ℝ) (hf : ∀ l, 0 ≤ l → 0 ≤ f l) (hmono : Monotone f)
    (n : ℕ) (hn : 0 < n) (T : Finset (ℕ × ℕ))
    (hT : ∀ a ∈ T, a.1 * a.2 = n) :
    ∑ a ∈ T, 1 / W a.1 * U f a.2 ≤ A f n := by
  have hp (a : ℕ × ℕ) (ha : a ∈ T) : 0 < a.2 := by
    have hh : 0 < a.1 * a.2 := (hT a ha).symm ▸ hn
    exact Nat.pos_of_ne_zero (fun h => by rw [h,mul_zero] at hh; omega)
  have hd (a : ℕ × ℕ) (ha : a ∈ T) : a.2 ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨(hT a ha) ▸ dvd_mul_left _ _, hn.ne'⟩
  calc
    _ ≤ ∑ d ∈ n.divisors, Λ d * f (Real.log n) / W n := by
      apply sum_le_sum_of_injOn Prod.snd
      · intro a ha b hb he
        have h := (hT a ha).trans (hT b hb).symm
        rw [show a.2 = b.2 from he] at h
        exact Prod.ext (Nat.eq_of_mul_eq_mul_right (hp b hb) h) he
      · intro d hd'
        obtain ⟨a, ha,rfl⟩ := mem_image.mp hd'
        exact hd a ha
      · intro a ha
        have hle := Nat.le_of_dvd hn (Nat.mem_divisors.mp (hd a ha)).1
        have hl := Real.log_le_log (Nat.cast_pos.mpr (hp a ha))
          (show (a.2 : ℝ) ≤ n by exact_mod_cast hle)
        have he : W a.1 * W a.2 = W n := (W_mul _ _).symm.trans (congrArg W (hT a ha))
        rw [U, div_mul_div_comm, one_mul, he]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hmono hl) ArithmeticFunction.vonMangoldt_nonneg)
          (W_nonneg n)
      · intro d _ _
        exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (hf _ (log_nat_nonneg n))) (W_nonneg n)
    _ = _ := by
      simp only [A, div_eq_mul_inv, ← sum_mul, ArithmeticFunction.vonMangoldt_sum]

theorem conv_bound (f : ℝ → ℝ) (hf : ∀ l, 0 ≤ l → 0 ≤ f l) (hmono : Monotone f)
    (N : ℕ) : (5/3 : ℝ) * (∑ n ∈ Icc 1 N, U f n) ≤ ∑ m ∈ Icc 1 (5*N), A f m := by
  let T := Icc 1 5 ×ˢ Icc 1 N
  let g (a : ℕ × ℕ) := a.1 * a.2
  have hmap : ∀ a ∈ T, g a ∈ Icc 1 (5*N) := by
    intro a ha
    obtain ⟨hi,hj⟩ := mem_product.mp ha
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    obtain ⟨h3,h4⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos h1 h3, Nat.mul_le_mul h2 h4⟩
  calc
    _ ≤ (∑ i ∈ Icc 1 5, 1 / W i) * (∑ n ∈ Icc 1 N, U f n) :=
      mul_le_mul_of_nonneg_right factor5 (sum_nonneg (fun n _ => U_nonneg f hf n))
    _ = ∑ a ∈ T, 1 / W a.1 * U f a.2 := by rw [sum_mul_sum, sum_product]
    _ = ∑ m ∈ Icc 1 (5*N), ∑ a ∈ T with g a = m, 1 / W a.1 * U f a.2 :=
      (sum_fiberwise_of_maps_to hmap (fun a => 1 / W a.1 * U f a.2)).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      exact conv_row f hf hmono m (mem_Icc.mp hm).1 _ (fun a ha => (mem_filter.mp ha).2)

theorem U_sum (f : ℝ → ℝ) (hf : ∀ l, 0 ≤ l → 0 ≤ f l) (hmono : Monotone f)
    (c : ℝ) (hc : ∀ N, 2 ≤ N → ∑ n ∈ Icc 1 N, A f n ≤ c)
    (T : Finset ℕ) : ∑ n ∈ T, U f n ≤ 3*c/5 := by
  let N := T.sup id + 1
  have hsub : T.erase 0 ⊆ Icc 1 N := by
    intro n hn
    obtain ⟨hn0,hn'⟩ := mem_erase.mp hn
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, Nat.le_succ_of_le
      (show id n ≤ T.sup id from le_sup hn')⟩
  have hN : 2 ≤ 5*N := by dsimp [N]; omega
  calc
    _ = ∑ n ∈ T.erase 0, U f n := by
      symm
      apply sum_subset (erase_subset _ _)
      intro n hn hn'
      have he : n = 0 := by
        by_contra h
        exact hn' (mem_erase.mpr ⟨h,hn⟩)
      simp [he,U,W]
    _ ≤ ∑ n ∈ Icc 1 N, U f n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => U_nonneg f hf n)
    _ ≤ _ := by linarith only [conv_bound f hf hmono N, hc (5*N) hN]

theorem norm_series (f : ℝ → ℝ) (hf : ∀ l, 0 ≤ l → 0 ≤ f l) (hmono : Monotone f)
    (c : ℝ) (hc : ∀ N, 2 ≤ N → ∑ n ∈ Icc 1 N, A f n ≤ c)
    (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ‖∑' n : ℕ, u n * (U f n : ℂ)‖ ≤ 3*c/5 := by
  let g (n : ℕ) := ‖u n * (U f n : ℂ)‖
  have hg : 0 ≤ g := fun _ => norm_nonneg _
  have hs (T : Finset ℕ) : ∑ n ∈ T, g n ≤ 3*c/5 := by
    refine le_trans (sum_le_sum ?_) (U_sum f hf hmono c hc T)
    intro n _
    rw [show g n = ‖u n * (U f n : ℂ)‖ by rfl, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (U_nonneg f hf n)]
    exact mul_le_of_le_one_left (U_nonneg f hf n) (hu n)
  have hsum : Summable g := summable_of_sum_le hg hs
  exact le_trans (norm_tsum_le_tsum_norm hsum) (Real.tsum_le_of_sum_le hg hs)

noncomputable def B (u : ℕ → ℂ) : ℂ :=
  -(∑' n : ℕ, u n * ((Λ n / ((n:ℝ) * Real.sqrt n) : ℝ) : ℂ))

noncomputable def D (u : ℕ → ℂ) : ℂ :=
  ∑' n : ℕ, u n * (((Λ n * Real.log n) / ((n:ℝ) * Real.sqrt n) : ℝ) : ℂ)

theorem B_bound (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) : ‖B u‖ ≤ 3 := by
  have hh := norm_series (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ _ => le_rfl) 5 (fun _ h => A0_sum h) u hu
  simpa [B,U,W] using hh

theorem D_bound (u : ℕ → ℂ) (hu : ∀ n, ‖u n‖ ≤ 1) : ‖D u‖ ≤ 17 := by
  have hh := norm_series (fun l => l) (fun _ h => h)
    (fun _ _ h => h) 25 (fun _ h => A1_sum h) u hu
  exact le_trans hh (by norm_num)

theorem B_main : (B (fun _ => 1)).re ≤ 0 := by
  simp only [B, one_mul, ← Complex.ofReal_tsum, Complex.neg_re, Complex.ofReal_re]
  apply neg_nonpos.mpr
  apply tsum_nonneg
  intro n
  exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (W_nonneg n)

end ChuaEuler



/- Exact analytic input for the private candidate L-oeis-a167604.
   Model GPT-6 (OpenAI Codex), model user seafire (@Ununi1).
   Use after PrimeWitness, RawReduction, GammaBounds and EulerBounds. -/
namespace ChuaExactIndexed
open scoped Classical ComplexConjugate
noncomputable section

/-- For parity a the gamma arguments over -1/2 and 3/2 are t and 1+t. -/
def shift (a : ℕ) : ℝ := (-1/2 + (a:ℝ))/2
def U (a : ℕ) : ℝ := ChuaGamma.u Real.eulerMascheroniConstant (shift a)
def V (a : ℕ) : ℝ := ChuaGamma.v Real.eulerMascheroniConstant (shift a)

/-- Functional-equation expressions for L'/L and its derivative at -1/2. -/
def left (f a : ℕ) (u : ℕ → ℂ) : ℂ :=
  (↑(-Real.log f - (V a + U a)/2) : ℂ) - conj (ChuaEuler.B u)

def dleft (a : ℕ) (u : ℕ → ℂ) : ℂ :=
  (↑((ChuaGamma.du (shift a) - ChuaGamma.dv (shift a))/4) : ℂ) + conj (ChuaEuler.D u)

/-- Precise remaining analytic input. The same ordinate sequence works for
all cutoffs. For the zeta function δ = 1, f = 1, a = 0. For a primitive
nonprincipal character δ = 0, f is its level and a its parity. -/
structure Formula (f δ a : ℕ) (u : ℕ → ℂ) (S : ℝ → ℂ) where
  ι : Type
  ords : ι → ℝ
  summable : Summable fun n => 1 / (1 + (ords n)^2)
  hadamard : (∑' n, 1 / (1 + (ords n)^2)) =
    8*(δ:ℝ)/3 + Real.log f/2 + U a/2 + (ChuaEuler.B u).re
  explicit : ∀ x : ℝ, 1000000 ≤ x →
      S x - (↑(4*(δ:ℝ)*x/9):ℂ) =
        -(Real.sqrt x : ℂ) * (∑' n, ChuaExplicitIndexed.zeroTerm x (ords n)) -
          ((∑' n, ChuaExplicitIndexed.trivialTerm x (a+2*δ) n):ℝ) -
          ((Real.sqrt x : ℂ)⁻¹) * (dleft a u + (Real.log x : ℂ) * left f a u)

/-- The required analytic identities, with no growth or prime selection
hypothesis. All Euler and gamma quantities here are explicit series. -/
def Input : Prop :=
  Nonempty (Formula 1 1 0 (fun _ => 1)
    (fun x => ↑(∑ n ∈ ChuaPrime.terms x, ChuaPrime.weight x n))) ∧
  ∀ f : ℕ, 0 < f → ∀ χ : DirichletCharacter ℂ f, χ.IsPrimitive → χ ≠ 1 →
    Nonempty (Formula f 0 (if χ (-1) = 1 then 0 else 1)
      (fun n => χ (n : ZMod f)) (fun x => ChuaPrime.twist x χ))

theorem data {f δ a : ℕ} {u : ℕ → ℂ} {S : ℝ → ℂ}
    (ha : a = 0 ∨ a = 1) (hu : ∀ n, ‖u n‖ ≤ 1)
    (hm : (δ:ℝ) = 1 → u = fun _ => 1)
    (h : Formula f δ a u S) {x : ℝ} (hx : 1000000 ≤ x) :
    Nonempty (ChuaExplicitIndexed.Data x f δ (S x)) := by
  have hγ : 0 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 1 := by
    constructor
    · linarith only [Real.one_half_lt_eulerMascheroniConstant]
    · linarith only [Real.eulerMascheroniConstant_lt_two_thirds]
  have ht : shift a = -1/4 ∨ shift a = 1/4 := by
    rcases ha with rfl | rfl <;> norm_num [shift]
  obtain ⟨hu1,hu2,hv,hdu,hdv⟩ := ChuaGamma.bounds hγ ht
  exact ⟨{
    ι := h.ι
    ords := h.ords
    offset := a+2*δ
    u := U a
    v := V a
    du := ChuaGamma.du (shift a)
    dv := ChuaGamma.dv (shift a)
    A := ChuaEuler.B u
    B := ChuaEuler.D u
    leftA := left f a u
    leftB := dleft a u
    hu := hu1
    hu' := hu2
    hv := hv
    hdu := hdu
    hdv := hdv
    hA := ChuaEuler.B_bound u hu
    hA1 := fun heq => by rw [hm heq]; exact ChuaEuler.B_main
    hB := (ChuaEuler.D_bound u hu).trans (by norm_num)
    left_eq := rfl
    left_deriv_eq := rfl
    summable := h.summable
    hadamard := h.hadamard
    explicit := h.explicit x hx }⟩

theorem formula_at (h : Input) (x : ℝ) (hx : 1000000 ≤ x) :
    ChuaExplicitIndexed.FormulaAt x := by
  constructor
  · obtain ⟨h1⟩ := h.1
    have e := data (Or.inl rfl) (fun _ => by simp) (fun _ => rfl) h1 hx
    rw [Nat.cast_one] at e
    exact e
  · intro f hf χ hp hn
    obtain ⟨hχ⟩ := h.2 f hf χ hp hn
    have e := data (by split <;> simp) (fun _ => χ.norm_le_one _)
      (fun hh => by norm_num at hh) hχ hx
    rw [Nat.cast_zero] at e
    exact e

theorem raw_of_exact (h : Input) : ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x :=
  ChuaExplicitIndexed.raw_of_data (formula_at h)

end
end ChuaExactIndexed


/- Private canonical zero indexing, A167604. Model GPT-6 (OpenAI Codex),
  user seafire (@Ununi1). Append after ExactFormula. -/
namespace ChuaCanonical
open scoped Classical
noncomputable section

/-- Every nontrivial zero of L, with one index per unit of multiplicity. -/
abbrev Root (L : ℂ → ℂ) := {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ L z = 0}
abbrev Zero (L : ℂ → ℂ) := Σ z : Root L, Fin (analyticOrderNatAt L z.val)
def val {L : ℂ → ℂ} (z : Zero L) : ℂ := z.1.val

def ZeroLine : Prop := ∀ f : ℕ, ∀ _ : NeZero f, ∀ χ : DirichletCharacter ℂ f,
  ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2

def kernel (x : ℝ) (s : ℂ) :=
  Complex.exp ((Real.log x : ℂ) * s) / (s + 1/2)^2

def realPart (s : ℂ) : ℝ := ((3/2 - s)⁻¹).re

theorem realPart_line {s : ℂ} (h : s.re = 1/2) :
    realPart s = 1 / (1 + s.im ^ 2) := by
  rw [realPart, Complex.inv_re, Complex.normSq_apply,
    show (3/2:ℂ) = ((3/2:ℝ):ℂ) by norm_num]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, h]
  ring

theorem kernel_line {s : ℂ} (h : s.re = 1/2) {x : ℝ} (hx : 0 < x) :
    kernel x s = (Real.sqrt x : ℂ) * ChuaExplicitIndexed.zeroTerm x s.im := by
  have hs : s = 1/2 + ↑s.im * Complex.I := by
    have he := (Complex.re_add_im s).symm
    rw [h, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at he
    exact he
  have ha : (Real.log x : ℂ) * s =
      ↑(Real.log x / 2) + ↑(s.im * Real.log x) * Complex.I := by
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul]
    calc
      _ = (Real.log x : ℂ) * (1/2 + ↑s.im * Complex.I) := congrArg _ hs
      _ = _ := by ring
  have hb : s + 1/2 = 1 + ↑s.im * Complex.I := by
    calc
      _ = 1/2 + ↑s.im * Complex.I + 1/2 := congrArg (fun z : ℂ => z + 1/2) hs
      _ = _ := by ring
  rw [kernel, ha, hb, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_half,
    Real.exp_log hx, ChuaExplicitIndexed.zeroTerm, mul_div_assoc]

open ChuaExactIndexed

/-- Hadamard and the integrated explicit formula, stated before imposing
the zero-line condition. Multiplicities are the actual analytic orders. -/
structure Identities (f δ a : ℕ) (u : ℕ → ℂ) (S : ℝ → ℂ) (L : ℂ → ℂ) : Prop where
  summable : Summable (fun z : Zero L => realPart (val z))
  hadamard : (∑' z : Zero L, realPart (val z)) =
    8*(δ:ℝ)/3 + Real.log f/2 + U a/2 + (ChuaEuler.B u).re
  explicit : ∀ x : ℝ, 1000000 ≤ x →
      S x - (↑(4*(δ:ℝ)*x/9):ℂ) =
        -(∑' z : Zero L, kernel x (val z)) -
          ((∑' n, ChuaExplicitIndexed.trivialTerm x (a+2*δ) n):ℝ) -
          ((Real.sqrt x : ℂ)⁻¹) * (dleft a u + (Real.log x : ℂ) * left f a u)

def Input : Prop :=
  Identities 1 1 0 (fun _ => 1)
    (fun x => ↑(∑ n ∈ ChuaPrime.terms x, ChuaPrime.weight x n))
    (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ∧
  ∀ f : ℕ, ∀ _ : NeZero f, ∀ χ : DirichletCharacter ℂ f,
    χ.IsPrimitive → χ ≠ 1 →
    Identities f 0 (if χ (-1) = 1 then 0 else 1)
      (fun n => χ (n : ZMod f)) (fun x => ChuaPrime.twist x χ) χ.LFunction

theorem to_formula {f δ a : ℕ} [hn : NeZero f] {χ : DirichletCharacter ℂ f}
    {u : ℕ → ℂ} {S : ℝ → ℂ}
    (hi : Identities f δ a u S χ.LFunction) (hg : ZeroLine) :
    Nonempty (Formula f δ a u S) := by
  have hl (z : Zero χ.LFunction) : (val z).re = 1/2 :=
    hg f hn χ (val z) z.1.property.1 z.1.property.2.1 z.1.property.2.2
  have hfn : (fun z : Zero χ.LFunction => realPart (val z)) =
      fun z => (1:ℝ) / (1 + (val z).im^2) :=
    funext fun z => realPart_line (hl z)
  refine ⟨⟨Zero χ.LFunction, fun z => (val z).im, ?_, ?_, ?_⟩⟩
  · rw [← hfn]; exact hi.summable
  · rw [← hfn]; exact hi.hadamard
  · intro x hx
    have hfn' : (fun z : Zero χ.LFunction => kernel x (val z)) =
        fun z => (Real.sqrt x : ℂ) * ChuaExplicitIndexed.zeroTerm x (val z).im :=
      funext fun z => kernel_line (hl z) (by linarith only [hx])
    rw [hi.explicit x hx, hfn', tsum_mul_left, neg_mul]

theorem raw_of_canonical (hi : Input) (hg : ZeroLine) :
    ∀ x : ℝ, 1000000 ≤ x → ChuaPrime.Raw x := by
  apply raw_of_exact
  refine ⟨to_formula hi.1 hg, ?_⟩
  intro f hf χ hp hn
  let _ : NeZero f := ⟨hf.ne'⟩
  exact to_formula (hi.2 f inferInstance χ hp hn) hg

end
end ChuaCanonical


namespace ChuaFinal
theorem original_of_canonical (h : ChuaCanonical.Input) (hg : ChuaCanonical.ZeroLine) :
  open scoped Classical in
  letI := Classical.propDecidable;
  let next (n : ℕ) : ℕ := Nat.minFac (∏ d ∈ n.divisors, (d + n / d))
  let rec product : ℕ → ℕ
  | 0 => 1
  | n + 1 => product n * next (product n)
  let a : ℕ → ℕ
  | 0 => 1
  | n + 1 => next (product n)
  ∀ p : ℕ, p.Prime → ∃ n ≥ 1, a n = p := by
  exact original_of_raw (ChuaCanonical.raw_of_canonical h hg)
end ChuaFinal
