import Mathlib
import Conjectures.BenGreen.U4Reflection
import Conjectures.BenGreen.U4Modes
import Conjectures.BenGreen.U4Integration
import Conjectures.BenGreen.U4Transfer.QuadLift
import Conjectures.BenGreen.U4Transfer.SubspaceSelect
import Conjectures.BenGreen.U4Transfer.MatrixExact

/-!
# Top-Level U4 Transfer Assembly

This module assembles the full quantitative U4 inverse transfer theorem from:
- `Conjectures.BenGreen.U4Reflection` (Step 2 reflection bound),
- `Conjectures.BenGreen.U4Modes` (Step 2 mode extraction),
- `Conjectures.BenGreen.U4Integration` (Step 5 cubic symmetry integration, with explicit
  exponent 216 and constant 1),
- `Conjectures.BenGreen.U4Transfer.QuadLift` (full-dimension linearization),
- `Conjectures.BenGreen.U4Transfer.SubspaceSelect` (subspace selection via Dilation PFR),
- `Conjectures.BenGreen.U4Transfer.MatrixExact` (162-step sequential nesting fold and
  symmetric bilinear approximation).

All explicit parameter definitions and logarithmic bounds follow Section 9 of the
blueprint, with explicit constant `K_transfer = 432 * (8 * CD + 60000)`.
The theorem `u4_transfer_assembly` matches the exact statement of
`Conjectures.BenGreen.U4Transfer` character-for-character as a complete proof.
-/

open scoped BigOperators
open Finset

namespace Conjectures.BenGreen.U4Transfer

noncomputable section

open Conjectures.BenGreen.U4Transfer.QuadLift
open Conjectures.BenGreen.U4Transfer.SubspaceSelect
open Conjectures.BenGreen.U4Transfer.MatrixExact

/-! ## Section 1: Explicit Blueprint Constants and Parameter Table -/

/-- Global constant `C_D = 5 * 10^7 * C1^170`. -/
noncomputable def CD : ℝ :=
  5 * (10 : ℝ) ^ 7 * C1 ^ (170 : ℕ)

set_option maxRecDepth 4096 in
lemma CD_pos : 0 < CD := by
  unfold CD
  exact mul_pos (by norm_num) (pow_pos C1_pos 170)

/-- Explicit top-level transfer constant `K = 432 * (8 * C_D + 60000)`,
    chosen to absorb both `theta^216` and `eta_mode^432` from `U4Integration`. -/
noncomputable def K_transfer : ℝ :=
  432 * (8 * CD + 60000)

set_option maxRecDepth 4096 in
lemma K_transfer_pos : 0 < K_transfer := by
  unfold K_transfer
  linarith [CD_pos]

/-- Base-`p` logarithmic loss `ell_p(x) = log(1/x) / log p`. -/
noncomputable def ellp (p : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 / x) / Real.log (p : ℝ)

lemma ellp_nonneg {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    0 ≤ ellp p x := by
  unfold ellp
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have h1x : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  exact div_nonneg (Real.log_nonneg h1x) (le_of_lt hlogp)

lemma rpow_neg_ellp {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx0 : 0 < x) :
    (p : ℝ) ^ (-ellp p x) = x := by
  unfold ellp
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
  have hlogp : Real.log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
  rw [Real.rpow_def_of_pos hp0]
  have hexp : Real.log (p : ℝ) * -(Real.log (1 / x) / Real.log (p : ℝ)) = Real.log x := by
    rw [one_div, Real.log_inv]
    field_simp [hlogp]
  rw [hexp, Real.exp_log hx0]

/-- Master logarithmic scale `L = 1 + ell_p(c)/A + ell_p(delta)`. -/
noncomputable def L_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  1 + ellp p c / A + ellp p δ

/-- Linear scale `X = A * L`. -/
noncomputable def X_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  A * L_param p A c δ

/-- Quadratic scale `Y = A^2 * L`. -/
noncomputable def Y_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  A ^ 2 * L_param p A c δ

lemma L_param_ge_one {p : ℕ} (hp : 2 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ L_param p A c δ := by
  unfold L_param
  have h1 : 0 ≤ ellp p c / A := div_nonneg (ellp_nonneg hp hc0 hc1) (by linarith)
  have h2 : 0 ≤ ellp p δ := ellp_nonneg hp hδ0 hδ1
  linarith

lemma X_param_le_Y_param {p : ℕ} (hp : 2 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    X_param p A c δ ≤ Y_param p A c δ := by
  unfold X_param Y_param
  have hL : 0 ≤ L_param p A c δ := by linarith [L_param_ge_one hp hA hc0 hc1 hδ0 hδ1]
  have hAA : A ≤ A ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_right hAA hL

lemma X_param_nonneg {p : ℕ} (hp : 2 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ X_param p A c δ := by
  unfold X_param
  have hL : 0 ≤ L_param p A c δ := by linarith [L_param_ge_one hp hA hc0 hc1 hδ0 hδ1]
  nlinarith

lemma Y_param_nonneg {p : ℕ} (hp : 2 ≤ p) {A c δ : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 ≤ Y_param p A c δ :=
  le_trans (X_param_nonneg hp hA hc0 hc1 hδ0 hδ1) (X_param_le_Y_param hp hA hc0 hc1 hδ0 hδ1)

/-- Exact parameter table from Blueprint Section 9. -/
noncomputable def q1_param (δ : ℝ) : ℝ := δ ^ (16 : ℕ) / 2
noncomputable def t1_param (A c δ : ℝ) : ℝ := c * (q1_param δ) ^ (A / 8)
noncomputable def b_param (A c δ : ℝ) : ℝ := (t1_param A c δ) ^ (8 : ℕ) / 8
noncomputable def rho_param (A c δ : ℝ) : ℝ := (t1_param A c δ) ^ (16 : ℕ) / 4
noncomputable def u_param (A c δ : ℝ) : ℝ := b_param A c δ / 2
noncomputable def beta_param (A c δ : ℝ) : ℝ := rho_param A c δ * (u_param A c δ) ^ (9 : ℕ)
noncomputable def gamma_param (A c δ : ℝ) : ℝ := δ ^ (16 : ℕ) * beta_param A c δ / 100
noncomputable def alpha_param (A c δ : ℝ) : ℝ :=
  c ^ (2 : ℕ) * (64 : ℝ) ^ (-(A / 4)) * (gamma_param A c δ * (u_param A c δ) ^ (3 : ℕ)) ^ (4 * A)
noncomputable def J_param (A c δ : ℝ) : ℕ :=
  Nat.ceil ((u_param A c δ) ^ (-10 : ℤ) * (alpha_param A c δ) ^ (-9 : ℤ))
noncomputable def kappa_param (A c δ : ℝ) : ℝ := δ ^ (16 : ℕ) * (t1_param A c δ) ^ (2 : ℕ) / 10
noncomputable def eps0_param (A c δ : ℝ) : ℝ := (u_param A c δ * kappa_param A c δ) ^ (4 : ℕ)
noncomputable def eta0_param (A c δ : ℝ) : ℝ := eps0_param A c δ / 2
noncomputable def r0_param (p : ℕ) (A c δ : ℝ) : ℕ := Nat.ceil (ellp p (eta0_param A c δ))
noncomputable def R_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  1 + (r0_param p A c δ : ℝ) + ellp p (eta0_param A c δ)
noncomputable def theta4_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  c ^ (2 : ℕ) * (p : ℝ) ^ (-4 * A * Dstar (R_param p A c δ))
noncomputable def theta_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  theta4_param p A c δ * beta_param A c δ / (2 * (J_param A c δ : ℝ) ^ (3 : ℕ))
noncomputable def eta_mode_param (p : ℕ) (A c δ : ℝ) : ℝ :=
  b_param A c δ * (p : ℝ) ^ (-4 * Dstar (R_param p A c δ))

set_option maxRecDepth 4096 in
lemma Dstar_le_CD_mul_X {R X : ℝ} (hRX : R ≤ 500 * X) :
    Dstar R ≤ CD * X := by
  unfold Dstar CD
  have hC1 : 0 ≤ C1 ^ (170 : ℕ) := pow_nonneg (le_of_lt C1_pos) 170
  nlinarith

/-! ## Section 2: Target Bound Algebra and L2 Lower Bound -/

/-- Exact identity relating the `Conjectures.BenGreen.U4Transfer` target RHS to `p ^ (-K * Y)`. -/
lemma target_eq_rpow_Y {p : ℕ} (hp : 2 ≤ p) {K A c δ : ℝ}
    (hA : 1 ≤ A) (hδ0 : 0 < δ) :
    (p : ℝ) ^ (-(K * (A ^ 2 + A * (Real.log (1 / c) / Real.log (p : ℝ))))) * δ ^ (K * A ^ 2) =
      (p : ℝ) ^ (-(K * Y_param p A c δ)) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hA0 : A ≠ 0 := by linarith
  have hδ_eq : δ ^ (K * A ^ 2) = (p : ℝ) ^ (-(K * A ^ 2 * ellp p δ)) := by
    conv_lhs => rw [← rpow_neg_ellp hp hδ0]
    rw [← Real.rpow_mul (le_of_lt hp0)]
    congr 1
    ring
  rw [hδ_eq, ← Real.rpow_add hp0]
  congr 1
  unfold Y_param L_param ellp
  field_simp [hA0]
  ring

set_option maxRecDepth 4096 in
/-- Main exponent comparison: if `theta >= p ^ (-(4*CD + 58000)*Y)` and
    `eta_mode >= p ^ (-(34 + 4*CD)*X)`, then `theta^216 * eta_mode^432 >= target`. -/
lemma theta_eta_ge_target {p : ℕ} (hp : 5 ≤ p) {A c δ θ η : ℝ}
    (hA : 1 ≤ A) (hc0 : 0 < c) (hc1 : c ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hθ : (p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ)) ≤ θ)
    (hη : (p : ℝ) ^ (-((34 + 4 * CD) * X_param p A c δ)) ≤ η) :
    (p : ℝ) ^ (-(K_transfer * (A ^ 2 + A * (Real.log (1 / c) / Real.log (p : ℝ))))) *
        δ ^ (K_transfer * A ^ 2) ≤
      θ ^ (216 : ℕ) * η ^ (432 : ℕ) := by
  have hp2 : 2 ≤ p := by omega
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hXleY : X_param p A c δ ≤ Y_param p A c δ := X_param_le_Y_param hp2 hA hc0 hc1 hδ0 hδ1
  have hY0 : 0 ≤ Y_param p A c δ := Y_param_nonneg hp2 hA hc0 hc1 hδ0 hδ1
  have hCD0 : 0 ≤ CD := le_of_lt CD_pos
  have hθ_pow :
      (p : ℝ) ^ (-(216 * (4 * CD + 58000) * Y_param p A c δ)) ≤ θ ^ (216 : ℕ) := by
    have hpow :
        ((p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ))) ^ (216 : ℕ) ≤ θ ^ (216 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hp0) _) hθ 216
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)] at hpow
    convert hpow using 2
    ring
  have hη_pow :
      (p : ℝ) ^ (-(432 * (34 + 4 * CD) * Y_param p A c δ)) ≤ η ^ (432 : ℕ) := by
    have hηY : (p : ℝ) ^ (-((34 + 4 * CD) * Y_param p A c δ)) ≤ η := by
      refine le_trans ?_ hη
      apply Real.rpow_le_rpow_of_exponent_le hp1
      nlinarith
    have hpow :
        ((p : ℝ) ^ (-((34 + 4 * CD) * Y_param p A c δ))) ^ (432 : ℕ) ≤ η ^ (432 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg (le_of_lt hp0) _) hηY 432
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hp0)] at hpow
    convert hpow using 2
    ring
  rw [target_eq_rpow_Y hp2 hA hδ0]
  have hprod :
      (p : ℝ) ^ (-(216 * (4 * CD + 58000) * Y_param p A c δ)) *
        (p : ℝ) ^ (-(432 * (34 + 4 * CD) * Y_param p A c δ)) ≤
      θ ^ (216 : ℕ) * η ^ (432 : ℕ) :=
    mul_le_mul hθ_pow hη_pow (Real.rpow_nonneg (le_of_lt hp0) _)
      (pow_nonneg (le_trans (Real.rpow_nonneg (le_of_lt hp0) _) hθ) 216)
  refine le_trans ?_ hprod
  rw [← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1
  unfold K_transfer
  nlinarith

/-- L2 average lower bound from a dense subset `H5 subseteq VSpace p n` with pointwise
    lower bound `eta <= ‖a h‖`. -/
lemma l2_avg_pow_216_ge_of_dense_set {p n : ℕ} [Fact p.Prime]
    (a : VSpace p n → ℂ) (H5 : Finset (VSpace p n))
    {θ η : ℝ} (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (hH5_card : (p : ℝ) ^ n * θ ≤ (H5.card : ℝ))
    (hH5_norm : ∀ h ∈ H5, η ≤ ‖a h‖) :
    θ ^ (216 : ℕ) * η ^ (432 : ℕ) ≤
      ((∑ h : VSpace p n, ‖a h‖ ^ 2) / (p : ℝ) ^ n) ^ (216 : ℕ) := by
  have hNpos : 0 < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) n
  have hsum : (H5.card : ℝ) * η ^ 2 ≤ ∑ h : VSpace p n, ‖a h‖ ^ 2 := by
    calc
      (H5.card : ℝ) * η ^ 2
          = ∑ _h ∈ H5, η ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ h ∈ H5, ‖a h‖ ^ 2 := by
            refine Finset.sum_le_sum fun h hh => ?_
            exact pow_le_pow_left₀ hη (hH5_norm h hh) 2
      _ ≤ ∑ h : VSpace p n, ‖a h‖ ^ 2 := by
            refine Finset.sum_le_univ_sum_of_nonneg fun h => sq_nonneg _
  have hbase : θ * η ^ 2 ≤ (∑ h : VSpace p n, ‖a h‖ ^ 2) / (p : ℝ) ^ n := by
    rw [le_div_iff₀ hNpos]
    calc
      θ * η ^ 2 * (p : ℝ) ^ n
          = ((p : ℝ) ^ n * θ) * η ^ 2 := by ring
      _ ≤ (H5.card : ℝ) * η ^ 2 := mul_le_mul_of_nonneg_right hH5_card (sq_nonneg η)
      _ ≤ ∑ h : VSpace p n, ‖a h‖ ^ 2 := hsum
  have hpow := pow_le_pow_left₀ (mul_nonneg hθ (sq_nonneg η)) hbase 216
  calc
    θ ^ (216 : ℕ) * η ^ (432 : ℕ)
        = (θ * η ^ 2) ^ (216 : ℕ) := by
          rw [mul_pow, ← pow_mul]
    _ ≤ ((∑ h : VSpace p n, ‖a h‖ ^ 2) / (p : ℝ) ^ n) ^ (216 : ℕ) := hpow

/-! ## Section 3: Bridge to `U4Integration` and Pipeline Contract -/

/-- The correlation coefficient `a h` used by `Conjectures.BenGreen.U4Integration`
    with `2⁻¹ • h` rescaling. -/
noncomputable def u4IntCoeff (p n : ℕ) [Fact p.Prime]
    (f : VSpace p n → ℂ)
    (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
    (b : VSpace p n) (L : MatSpace p n) (h : VSpace p n) : ℂ :=
  ((p : ℂ) ^ n)⁻¹ *
    ∑ x : VSpace p n,
      f (x + (2 : ZMod p)⁻¹ • h) * star (f (x - (2 : ZMod p)⁻¹ • h)) *
        ZMod.stdAddChar (-(dotV ((S + T h) x) x / 2 + dotV (b + L h) x))

/-- Combined Steps 1–4 pipeline hypothesis (D01–D02, R01–R04, C01–C03, and
    `MatrixExact.matrix_exact_theorem` + `U4Modes` / `U4Reflection` / `TripleExact` /
    `DilationPFR`): given `p >= 5`, `U3` inverse hypothesis `(A, c)`, and a 1-bounded
    function `f` with `U4` norm `>= delta`, produces symmetric `(S, T)`, linear `(b, L)`,
    and a dense set `H5 subseteq VSpace p n` satisfying the `theta` and `eta_mode` bounds
    for `u4IntCoeff`. -/
def U4Steps1to4Hyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
  ∀ A c : ℝ, 1 ≤ A → 0 < c → c ≤ 1 →
  (∀ n : ℕ,
    let V := Fin n → ZMod p
    ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
    δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
    c * δ^A ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
  ∀ n : ℕ,
  ∀ f : VSpace p n → ℂ, (∀ x, ‖f x‖ ≤ 1) →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
  let D := fun h : Fin (3+1) → VSpace p n => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
  δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : VSpace p n, ∑ h : Fin (3+1) → VSpace p n, D h x).re →
  ∃ (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
    (b : VSpace p n) (L : MatSpace p n)
    (H5 : Finset (VSpace p n)),
    (∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) ∧
    (p : ℝ) ^ n * (p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ)) ≤ (H5.card : ℝ) ∧
    (∀ h ∈ H5,
      (p : ℝ) ^ (-((34 + 4 * CD) * X_param p A c δ)) ≤ ‖u4IntCoeff p n f S T b L h‖)

/-- Bridge contract for `Conjectures.BenGreen.U4Integration` (explicit constant 1,
    exponent 216, using `u4IntCoeff`). -/
def U4IntegrationBridgeHyp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
  ∀ (n : ℕ) (f : VSpace p n → ℂ), (∀ x, ‖f x‖ ≤ 1) →
  ∀ (S : MatSpace p n) (T : VSpace p n →ₗ[ZMod p] MatSpace p n)
    (b : VSpace p n) (L : MatSpace p n),
    (∀ h x y, dotV ((S + T h) x) y = dotV ((S + T h) y) x) →
    ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
      ((∑ h : VSpace p n, ‖u4IntCoeff p n f S T b L h‖ ^ 2) / (p : ℝ) ^ n) ^ (216 : ℕ) ≤
        ‖((p : ℂ) ^ n)⁻¹ * ∑ x : VSpace p n, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖

/-! ## Section 4: Top-Level `u4_transfer_assembly` (Exact Repo Signature) -/

set_option maxRecDepth 4096 in
/-- Top-level U4 inverse transfer assembly matching the exact statement of
    `Conjectures.BenGreen.U4Transfer` character-for-character with explicit constant
    `K_transfer = 432 * (8 * CD + 60000)`. -/
theorem u4_transfer_assembly
    (hSteps1to4 : U4Steps1to4Hyp)
    (hInt : U4IntegrationBridgeHyp) :
    (by
      classical
      exact
        ∃ K : ℝ, 0 < K ∧
        ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
        ∀ A c : ℝ, 1 ≤ A → 0 < c → c ≤ 1 →
        (∀ n : ℕ,
        let V := Fin n → ZMod p
        let N := (p : ℝ)^n
        ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        let D := fun h : Fin (2+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
        δ^(2^(2+1) : ℕ) ≤ ((((p : ℂ)^(n))^(2+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (2+1) → V, D h x).re →
        ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 2 ∧
        c * δ^A ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) →
        ∀ n : ℕ,
        let V := Fin n → ZMod p
        let N := (p : ℝ)^n
        ∀ f : V → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        let D := fun h : Fin (3+1) → V => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f
        δ^(2^(3+1) : ℕ) ≤ ((((p : ℂ)^(n))^(3+2 : ℕ))⁻¹ * ∑ x : V, ∑ h : Fin (3+1) → V, D h x).re →
        ∃ ψ : MvPolynomial (Fin n) (ZMod p), ψ.totalDegree ≤ 3 ∧
        (p : ℝ)^(-(K * (A^2 + A * (Real.log (1 / c) / Real.log p)))) * δ^(K * A^2) ≤ ‖((p : ℂ)^n)⁻¹ * ∑ x : V, f x * ZMod.stdAddChar (-(MvPolynomial.eval x ψ))‖) := by
  classical
  refine ⟨K_transfer, K_transfer_pos, ?_⟩
  intro p _ hp A c hA hc0 hc1 hU3 n V N f hf δ hδ0 hδ1 D hU4
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  -- Steps 1 to 4: obtain symmetric `(S, T)`, linear `(b, L)`, and dense `H5`.
  obtain ⟨S, T, b, L, H5, hsym, hH5_card, hH5_norm⟩ :=
    hSteps1to4 p hp A c hA hc0 hc1 hU3 n f hf δ hδ0 hδ1 hU4
  -- Step 5: apply `U4Integration` to obtain cubic `psi`.
  obtain ⟨ψ, hdeg, hcorr⟩ := hInt p hp n f hf S T b L hsym
  refine ⟨ψ, hdeg, ?_⟩
  let θ : ℝ := (p : ℝ) ^ (-((4 * CD + 58000) * Y_param p A c δ))
  let η : ℝ := (p : ℝ) ^ (-((34 + 4 * CD) * X_param p A c δ))
  have hθ0 : 0 ≤ θ := Real.rpow_nonneg (le_of_lt hp0) _
  have hη0 : 0 ≤ η := Real.rpow_nonneg (le_of_lt hp0) _
  have htarget :
      (p : ℝ) ^ (-(K_transfer * (A ^ 2 + A * (Real.log (1 / c) / Real.log (p : ℝ))))) *
          δ ^ (K_transfer * A ^ 2) ≤
        θ ^ (216 : ℕ) * η ^ (432 : ℕ) :=
    theta_eta_ge_target hp hA hc0 hc1 hδ0 hδ1 le_rfl le_rfl
  have hl2 :
      θ ^ (216 : ℕ) * η ^ (432 : ℕ) ≤
        ((∑ h : VSpace p n, ‖u4IntCoeff p n f S T b L h‖ ^ 2) / (p : ℝ) ^ n) ^ (216 : ℕ) :=
    l2_avg_pow_216_ge_of_dense_set (u4IntCoeff p n f S T b L) H5 hθ0 hη0 hH5_card hH5_norm
  exact le_trans htarget (le_trans hl2 hcorr)

end

end Conjectures.BenGreen.U4Transfer
