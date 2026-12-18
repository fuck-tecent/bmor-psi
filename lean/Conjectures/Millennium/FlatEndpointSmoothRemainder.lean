import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-
Adapted from OpenAI, NavierStokesAndEuler, Apache License 2.0.
https://github.com/openai/NavierStokesAndEuler/tree/f9e8bc5b38b6e212696e8a30e3e91517af887bbd/NavierStokes
Files: FlatKernelBounds.lean, SmoothParameterIntegral.lean, FlatPrimitiveFactor.lean.
Changes: selected kernel and scalar differentiation results only, consolidated dependencies,
and specialized the result to the frozen statement. License: https://www.apache.org/licenses/LICENSE-2.0
-/

/-!
# Derivative bounds for the normalized flat primitive kernel

The expression algebra below is closed under actual differentiation in `x`.
It bounds all derivatives of the concrete square-root kernel from finitely
many derivatives of its smooth profile and proves continuity in the integral
parameter. Exponential-majorant integrability is supplied separately.
-/

noncomputable section

open Set
open scoped ContDiff

namespace NavierStokes.FlatKernelBounds

def denominator (x t : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 * t)

def coordinate (x t : ℝ) : ℝ := x / denominator x t

theorem base_pos {x t : ℝ} (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * t := by
  positivity

theorem denominator_pos {x t : ℝ} (ht : 0 ≤ t) : 0 < denominator x t :=
  Real.sqrt_pos.2 (base_pos ht)

theorem denominator_ne_zero {x t : ℝ} (ht : 0 ≤ t) : denominator x t ≠ 0 :=
  ne_of_gt (denominator_pos ht)

theorem denominator_sq {x t : ℝ} (ht : 0 ≤ t) :
    denominator x t ^ 2 = 1 + x ^ 2 * t :=
  Real.sq_sqrt (le_of_lt (base_pos ht))

theorem one_le_denominator {x t : ℝ} (ht : 0 ≤ t) : 1 ≤ denominator x t := by
  apply Real.one_le_sqrt.2
  nlinarith [mul_nonneg (sq_nonneg x) ht]

theorem hasDerivAt_denominator {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => denominator y t)
      (x * t * (denominator x t)⁻¹) x := by
  have hbase : HasDerivAt (fun y : ℝ => 1 + y ^ 2 * t) (2 * x * t) x := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (((hasDerivAt_id x).pow 2).mul_const t).const_add 1
  convert! hbase.sqrt (ne_of_gt (base_pos ht)) using 1
  simp only [denominator, div_eq_mul_inv, mul_inv_rev]
  ring

theorem hasDerivAt_inv_denominator {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => (denominator y t)⁻¹)
      (-(x * t) * ((denominator x t)⁻¹) ^ 3) x := by
  convert! (hasDerivAt_denominator ht).inv (denominator_ne_zero ht) using 1
  field_simp

theorem hasDerivAt_coordinate {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => coordinate y t) ((denominator x t)⁻¹ ^ 3) x := by
  have h := (hasDerivAt_id x).mul (hasDerivAt_inv_denominator ht)
  convert! h using 1
  have hd := denominator_ne_zero (x := x) ht
  have hsq := denominator_sq (x := x) ht
  simp only [id_eq] at *
  field_simp [hd]
  nlinarith [congrArg (fun z : ℝ => z * denominator x t) hsq]

/-- Finite expressions in the variables needed by every kernel derivative. -/
inductive Expr where
  | const (c : ℝ)
  | x
  | t
  | root
  | invRoot
  | jet (k : ℕ)
  | add (e f : Expr)
  | mul (e f : Expr)

def Expr.eval : Expr → (ℝ → ℝ) → ℝ → ℝ → ℝ
  | .const c, _, _, _ => c
  | .x, _, xv, _ => xv
  | .t, _, _, tv => tv
  | .root, _, xv, tv => denominator xv tv
  | .invRoot, _, xv, tv => (denominator xv tv)⁻¹
  | .jet k, b, xv, tv => iteratedDeriv k b (coordinate xv tv)
  | .add e f, b, xv, tv => e.eval b xv tv + f.eval b xv tv
  | .mul e f, b, xv, tv => e.eval b xv tv * f.eval b xv tv

def Expr.pow (e : Expr) : ℕ → Expr
  | 0 => .const 1
  | n + 1 => .mul (e.pow n) e

@[simp] theorem Expr.eval_pow (e : Expr) (n : ℕ) (b : ℝ → ℝ) (x t : ℝ) :
    (e.pow n).eval b x t = (e.eval b x t) ^ n := by
  induction n with
  | zero => simp [Expr.pow, Expr.eval]
  | succ n ih => simp [Expr.pow, Expr.eval, ih, pow_succ]

def Expr.diff : Expr → Expr
  | .const _ => .const 0
  | .x => .const 1
  | .t => .const 0
  | .root => .mul (.mul .x .t) .invRoot
  | .invRoot => .mul (.const (-1)) (.mul (.mul .x .t) (Expr.invRoot.pow 3))
  | .jet k => .mul (.jet (k + 1)) (Expr.invRoot.pow 3)
  | .add e f => .add e.diff f.diff
  | .mul e f => .add (.mul e.diff f) (.mul e f.diff)

theorem Expr.hasDerivAt_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {x t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun y => e.eval b y t) (e.diff.eval b x t) x := by
  induction e with
  | const c => exact hasDerivAt_const x c
  | x => exact hasDerivAt_id x
  | t => exact hasDerivAt_const x t
  | root => exact hasDerivAt_denominator ht
  | invRoot =>
      simpa [Expr.diff, Expr.eval, Expr.eval_pow, neg_mul] using
        (hasDerivAt_inv_denominator (x := x) ht)
  | jet k =>
      have hk : HasDerivAt (iteratedDeriv k b)
          (iteratedDeriv (k + 1) b (coordinate x t)) (coordinate x t) := by
        rw [iteratedDeriv_succ]
        exact ((hb.differentiable_iteratedDeriv k
          (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) _).hasDerivAt
      simpa only [Function.comp_def, Expr.diff, Expr.eval, Expr.eval_pow] using
        hk.comp x (hasDerivAt_coordinate ht)
  | add e f ihe ihf => exact HasDerivAt.add ihe ihf
  | mul e f ihe ihf => exact ihe.mul ihf

theorem Expr.iteratedDeriv_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    iteratedDeriv n (fun x => e.eval b x t) =
      fun x => ((Expr.diff^[n]) e).eval b x t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      simpa only [Function.iterate_succ_apply'] using
        (((Expr.diff^[n]) e).hasDerivAt_eval hb ht).deriv

theorem Expr.contDiff_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => e.eval b x t) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [e.iteratedDeriv_eval hb ht n]
  exact fun x => (((Expr.diff^[n]) e).hasDerivAt_eval hb ht).differentiableAt

theorem abs_coordinate_le {x t : ℝ} (ht : 0 ≤ t) :
    |coordinate x t| ≤ |x| := by
  rw [coordinate, abs_div, abs_of_pos (denominator_pos ht)]
  exact div_le_self (abs_nonneg x) (one_le_denominator ht)

theorem denominator_le_polynomial {R x t : ℝ} (hR : 0 ≤ R)
    (hx : |x| ≤ R) (ht : 0 ≤ t) :
    denominator x t ≤ (1 + R ^ 2) * (1 + t) := by
  have hsq : x ^ 2 ≤ R ^ 2 := by
    nlinarith [sq_abs x,
      mul_nonneg (sub_nonneg.mpr hx) (add_nonneg hR (abs_nonneg x))]
  have hd : denominator x t ≤ 1 + x ^ 2 * t := by
    nlinarith [denominator_sq (x := x) ht, one_le_denominator (x := x) ht,
      sq_nonneg (denominator x t - 1)]
  exact hd.trans (by nlinarith [mul_le_mul_of_nonneg_right hsq ht, sq_nonneg R])

theorem abs_inv_denominator_le_one {x t : ℝ} (ht : 0 ≤ t) :
    |(denominator x t)⁻¹| ≤ 1 := by
  rw [abs_of_pos (inv_pos.mpr (denominator_pos ht))]
  simpa using one_div_le_one_div_of_le (show (0 : ℝ) < 1 by norm_num)
    (one_le_denominator (x := x) ht)

/-- A bound uniform in a closed `x` interval and polynomial in nonnegative `t`. -/
def PolynomialBound (R : ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
    ∀ x t : ℝ, |x| ≤ R → 0 ≤ t → |F x t| ≤ C * (1 + t) ^ N

theorem PolynomialBound.add {R : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : PolynomialBound R F) (hG : PolynomialBound R G) :
    PolynomialBound R (fun x t => F x t + G x t) := by
  obtain ⟨C, N, hC, hF⟩ := hF
  obtain ⟨D, M, hD, hG⟩ := hG
  refine ⟨C + D, N + M, add_nonneg hC hD, ?_⟩
  intro x t hx ht
  have hbase : 1 ≤ 1 + t := by linarith
  have hN : (1 + t) ^ N ≤ (1 + t) ^ (N + M) :=
    pow_le_pow_right₀ hbase (Nat.le_add_right N M)
  have hM : (1 + t) ^ M ≤ (1 + t) ^ (N + M) :=
    pow_le_pow_right₀ hbase (Nat.le_add_left M N)
  calc
    |F x t + G x t| ≤ |F x t| + |G x t| := abs_add_le _ _
    _ ≤ C * (1 + t) ^ N + D * (1 + t) ^ M := add_le_add (hF x t hx ht) (hG x t hx ht)
    _ ≤ C * (1 + t) ^ (N + M) + D * (1 + t) ^ (N + M) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hN hC) (mul_le_mul_of_nonneg_left hM hD)
    _ = (C + D) * (1 + t) ^ (N + M) := by ring

theorem PolynomialBound.mul {R : ℝ} {F G : ℝ → ℝ → ℝ}
    (hF : PolynomialBound R F) (hG : PolynomialBound R G) :
    PolynomialBound R (fun x t => F x t * G x t) := by
  obtain ⟨C, N, hC, hF⟩ := hF
  obtain ⟨D, M, hD, hG⟩ := hG
  refine ⟨C * D, N + M, mul_nonneg hC hD, ?_⟩
  intro x t hx ht
  calc
    |F x t * G x t| = |F x t| * |G x t| := abs_mul _ _
    _ ≤ (C * (1 + t) ^ N) * (D * (1 + t) ^ M) :=
      mul_le_mul (hF x t hx ht) (hG x t hx ht) (abs_nonneg _)
        (mul_nonneg hC (pow_nonneg (by linarith) _))
    _ = (C * D) * (1 + t) ^ (N + M) := by rw [pow_add]; ring

/-- The greatest profile derivative order present in a finite expression. -/
def Expr.jetOrder : Expr → ℕ
  | .jet k => k
  | .add e f => max e.jetOrder f.jetOrder
  | .mul e f => max e.jetOrder f.jetOrder
  | _ => 0

/-- Only finitely many profile jets are needed for a given expression bound. -/
theorem Expr.polynomialBound_of_jetBound (e : Expr) {b : ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (hjets : ∀ k ≤ e.jetOrder, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C) :
    PolynomialBound R (e.eval b) := by
  induction e with
  | const c => exact ⟨|c|, 0, abs_nonneg c, by intro x t hx ht; simp [Expr.eval]⟩
  | x => exact ⟨R, 0, hR, by intro x t hx ht; simpa [Expr.eval] using hx⟩
  | t =>
      exact ⟨1, 1, by norm_num, by intro x t hx ht; simp [Expr.eval, abs_of_nonneg ht]⟩
  | root =>
      refine ⟨1 + R ^ 2, 1, by positivity, ?_⟩
      intro x t hx ht
      simpa [Expr.eval, abs_of_pos (denominator_pos ht)] using
        denominator_le_polynomial hR hx ht
  | invRoot =>
      refine ⟨1, 0, by norm_num, ?_⟩
      intro x t hx ht
      simpa [Expr.eval] using (abs_inv_denominator_le_one (x := x) ht)
  | jet k =>
      obtain ⟨C, hC, hbound⟩ := hjets k (le_refl _)
      refine ⟨C, 0, hC, ?_⟩
      intro x t hx ht
      simpa [Expr.eval] using hbound (coordinate x t) ((abs_coordinate_le ht).trans hx)
  | add e f ihe ihf =>
      exact (ihe (fun k hk => hjets k (hk.trans (le_max_left _ _)))).add
        (ihf (fun k hk => hjets k (hk.trans (le_max_right _ _))))
  | mul e f ihe ihf =>
      exact (ihe (fun k hk => hjets k (hk.trans (le_max_left _ _)))).mul
        (ihf (fun k hk => hjets k (hk.trans (le_max_right _ _))))

theorem bounded_profile_jet {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (R : ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C := by
  have hcont := hb.continuous_iteratedDeriv k
    (le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-R) R) hcont.continuousOn
  refine ⟨|C|, abs_nonneg C, ?_⟩
  intro y hy
  have hbnd : |iteratedDeriv k b y| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC y (abs_le.mp hy)
  exact hbnd.trans (le_abs_self C)

theorem Expr.polynomialBound (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {R : ℝ} (hR : 0 ≤ R) :
    PolynomialBound R (e.eval b) :=
  e.polynomialBound_of_jetBound hR (fun k _ => bounded_profile_jet hb R k)

theorem continuous_denominator_t (x : ℝ) : Continuous (denominator x) := by
  exact (continuous_const.add (continuous_const.mul continuous_id)).sqrt

theorem continuousOn_coordinate_t (x : ℝ) :
    ContinuousOn (coordinate x) (Ici 0) := by
  exact continuous_const.continuousOn.div (continuous_denominator_t x).continuousOn
    (fun t ht => denominator_ne_zero ht)

theorem Expr.continuousOn_eval_t (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (x : ℝ) :
    ContinuousOn (fun t => e.eval b x t) (Ici 0) := by
  induction e with
  | const c => exact continuous_const.continuousOn
  | x => exact continuous_const.continuousOn
  | t => exact continuous_id.continuousOn
  | root => exact (continuous_denominator_t x).continuousOn
  | invRoot =>
      exact (continuous_denominator_t x).continuousOn.inv₀
        (fun t ht => denominator_ne_zero ht)
  | jet k =>
      exact (hb.continuous_iteratedDeriv k
        (le_of_lt (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)))).comp_continuousOn
          (continuousOn_coordinate_t x)
  | add e f ihe ihf => exact ihe.add ihf
  | mul e f ihe ihf => exact ihe.mul ihf

theorem Expr.jetOrder_pow_le (e : Expr) (n : ℕ) :
    (e.pow n).jetOrder ≤ e.jetOrder := by
  induction n with
  | zero => simp [Expr.pow, Expr.jetOrder]
  | succ n ih => exact max_le ih le_rfl

theorem Expr.jetOrder_diff_le (e : Expr) : e.diff.jetOrder ≤ e.jetOrder + 1 := by
  induction e with
  | const c => simp [Expr.diff, Expr.jetOrder]
  | x => simp [Expr.diff, Expr.jetOrder]
  | t => simp [Expr.diff, Expr.jetOrder]
  | root => simp [Expr.diff, Expr.jetOrder]
  | invRoot => simp [Expr.diff, Expr.jetOrder, Expr.pow]
  | jet k => simp [Expr.diff, Expr.jetOrder, Expr.pow]
  | add e f ihe ihf =>
      exact max_le (ihe.trans (Nat.add_le_add_right (le_max_left _ _) 1))
        (ihf.trans (Nat.add_le_add_right (le_max_right _ _) 1))
  | mul e f ihe ihf =>
      refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
      · exact ihe.trans (Nat.add_le_add_right (le_max_left _ _) 1)
      · exact (le_max_right _ _).trans (Nat.le_add_right _ _)
      · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
      · exact ihf.trans (Nat.add_le_add_right (le_max_right _ _) 1)

theorem Expr.jetOrder_iterate_diff_le (e : Expr) (n : ℕ) :
    ((Expr.diff^[n]) e).jetOrder ≤ e.jetOrder + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ((Expr.diff^[n]) e).jetOrder_diff_le.trans
        (by simpa only [Nat.add_assoc] using Nat.add_le_add_right ih 1)

def kernelExpr (j : ℕ) : Expr :=
  .mul (.mul (Expr.root.pow j) (Expr.invRoot.pow 3)) (.jet 0)

theorem kernelExpr_jetOrder (j : ℕ) : (kernelExpr j).jetOrder = 0 := by
  have hroot := Expr.root.jetOrder_pow_le j
  have hinv := Expr.invRoot.jetOrder_pow_le 3
  have hroot' : (Expr.root.pow j).jetOrder = 0 := Nat.eq_zero_of_le_zero hroot
  have hinv' : (Expr.invRoot.pow 3).jetOrder = 0 := Nat.eq_zero_of_le_zero hinv
  simp [kernelExpr, Expr.jetOrder, hroot', hinv']

def kernel (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (denominator x t ^ j / denominator x t ^ 3) * b (coordinate x t)

theorem kernel_eq_expr (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) :
    kernel c j b x t = ((1 / 2 : ℝ) * Real.exp (-c * t)) * (kernelExpr j).eval b x t := by
  simp [kernel, kernelExpr, Expr.eval, Expr.eval_pow, div_eq_mul_inv, inv_pow, mul_assoc]

theorem Expr.iteratedDeriv_const_mul_eval (e : Expr) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) {t : ℝ} (ht : 0 ≤ t) (w : ℝ) (n : ℕ) :
    iteratedDeriv n (fun x => w * e.eval b x t) =
      fun x => w * ((Expr.diff^[n]) e).eval b x t := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [iteratedDeriv_succ, ih]
      ext x
      simpa only [Function.iterate_succ_apply'] using
        ((((Expr.diff^[n]) e).hasDerivAt_eval hb ht).const_mul w).deriv

theorem iteratedDeriv_kernel {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDeriv n (fun x => kernel c j b x t) =
      fun x => ((1 / 2 : ℝ) * Real.exp (-c * t)) *
        ((Expr.diff^[n]) (kernelExpr j)).eval b x t := by
  simp_rw [kernel_eq_expr]
  exact (kernelExpr j).iteratedDeriv_const_mul_eval hb ht _ n

theorem kernel_contDiff_x {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (fun x => kernel c j b x t) := by
  simp_rw [kernel_eq_expr]
  exact contDiff_const.mul ((kernelExpr j).contDiff_eval hb ht)

theorem kernel_iteratedDeriv_contDiff_x {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ ∞ (iteratedDeriv n (fun x => kernel c j b x t)) := by
  rw [iteratedDeriv_kernel hb c j n ht]
  exact contDiff_const.mul (((Expr.diff^[n]) (kernelExpr j)).contDiff_eval hb ht)

theorem unweighted_iteratedDeriv_bound {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y => (denominator y t ^ j / denominator y t ^ 3) *
        b (coordinate y t)) x| ≤ C * (1 + t) ^ N := by
  obtain ⟨C, N, hC, hbound⟩ := ((Expr.diff^[n]) (kernelExpr j)).polynomialBound hb hR
  refine ⟨C, N, hC, ?_⟩
  intro x t hx ht
  have hcore : (fun y => (denominator y t ^ j / denominator y t ^ 3) *
      b (coordinate y t)) = fun y => (kernelExpr j).eval b y t := by
    funext y
    simp [kernelExpr, Expr.eval, div_eq_mul_inv, inv_pow]
  rw [hcore, (kernelExpr j).iteratedDeriv_eval hb ht n]
  exact hbound x t hx ht

/-- An order-`n` bound uses only the first `n` profile jets on `[-R,R]`.
The global smoothness assumption identifies the expression with the actual derivative. -/
theorem kernel_iteratedDeriv_bound_of_jetBounds {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (c : ℝ) (j n : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hjets : ∀ k ≤ n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |y| ≤ R → |iteratedDeriv k b y| ≤ C) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y => kernel c j b y t) x| ≤
        C * (1 + t) ^ N * Real.exp (-c * t) := by
  have horder : ((Expr.diff^[n]) (kernelExpr j)).jetOrder ≤ n := by
    simpa only [kernelExpr_jetOrder, Nat.zero_add] using
      (kernelExpr j).jetOrder_iterate_diff_le n
  obtain ⟨C, N, hC, hbound⟩ :=
    ((Expr.diff^[n]) (kernelExpr j)).polynomialBound_of_jetBound hR
      (fun k hk => hjets k (hk.trans horder))
  refine ⟨C / 2, N, by positivity, ?_⟩
  intro x t hx ht
  rw [iteratedDeriv_kernel hb c j n ht]
  rw [abs_mul, abs_of_nonneg (show 0 ≤ (1 / 2 : ℝ) * Real.exp (-c * t) by positivity)]
  calc
    (1 / 2 * Real.exp (-c * t)) *
        |((Expr.diff^[n]) (kernelExpr j)).eval b x t| ≤
      (1 / 2 * Real.exp (-c * t)) * (C * (1 + t) ^ N) :=
        mul_le_mul_of_nonneg_left (hbound x t hx ht) (by positivity)
    _ = C / 2 * (1 + t) ^ N * Real.exp (-c * t) := by ring

theorem kernel_iteratedDeriv_bound {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ x t : ℝ, |x| ≤ R → 0 ≤ t →
      |iteratedDeriv n (fun y => kernel c j b y t) x| ≤
        C * (1 + t) ^ N * Real.exp (-c * t) :=
  kernel_iteratedDeriv_bound_of_jetBounds hb c j n hR
    (fun k _ => bounded_profile_jet hb R k)

theorem kernel_iteratedDeriv_continuousOn_t {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (c : ℝ) (j n : ℕ) (x : ℝ) :
    ContinuousOn (fun t => iteratedDeriv n (fun y => kernel c j b y t) x) (Ici 0) := by
  have hweight : Continuous (fun t : ℝ => (1 / 2 : ℝ) * Real.exp (-c * t)) :=
    continuous_const.mul (continuous_const.mul continuous_id).rexp
  apply (hweight.continuousOn.mul
    (((Expr.diff^[n]) (kernelExpr j)).continuousOn_eval_t hb x)).congr
  intro t ht
  exact congrFun (iteratedDeriv_kernel hb c j n ht) x

end NavierStokes.FlatKernelBounds
end

/-!
# Smooth parameter integrals with local integrable majorants

The Taylor coefficients below are integrals of the actual `iteratedFDeriv` of
the integrand. Their successive derivative relation is proved using dominated
differentiation and the currying identity for `iteratedFDeriv`; it is not an
assumption on a separately supplied family of jets.
-/

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff

namespace NavierStokes.SmoothParameterIntegral

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The genuine derivative in the parameter, with the integration variable last. -/
def jet (F : H → α → E) (k : ℕ) (x : H) (t : α) : H [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k (fun y => F y t) x

/-- Each order has an integrable majorant on a neighborhood of each parameter.
The neighborhood is uniform in the integration variable; it may depend on the
order and the center. -/
def LocallyDominated (F : H → α → E) (μ : Measure α) : Prop :=
  ∀ (k : ℕ) (x : H), ∃ ε : ℝ, 0 < ε ∧ ∃ bound : α → ℝ,
    Integrable bound μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ ball x ε, ‖jet F k y t‖ ≤ bound t

variable {F : H → α → E} {μ : Measure α}

theorem integrable_jet
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) (k : ℕ) (x : H) :
    Integrable (jet F k x) μ := by
  obtain ⟨ε, hε, bound, hb, hbound⟩ := h_dom k x
  exact hb.mono' (h_meas k x)
    (hbound.mono fun t ht => ht x (mem_ball_self hε))

/-- Differentiation of every integrated genuine jet, with the correct curry map. -/
theorem hasFDerivAt_integral_jet
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x => F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) (k : ℕ) (x : H) :
    HasFDerivAt (fun y => ∫ t, jet F k y t ∂μ)
      (∫ t, jet F (k + 1) x t ∂μ).curryLeft x := by
  let curry : (H [×(k + 1)]→L[ℝ] E) ≃ₗᵢ[ℝ] (H →L[ℝ] H [×k]→L[ℝ] E) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => H) E
  obtain ⟨ε, hε, bound, hb, hbound⟩ := h_dom (k + 1) x
  have hm : AEStronglyMeasurable (fun t => curry (jet F (k + 1) x t)) μ :=
    curry.continuous.comp_aestronglyMeasurable (h_meas (k + 1) x)
  have hd : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      HasFDerivAt (fun z => jet F k z t) (curry (jet F (k + 1) y t)) y := by
    filter_upwards [h_smooth] with t ht
    intro y _
    simpa only [jet, fderiv_iteratedFDeriv, Function.comp_apply] using
      (ht.differentiable_iteratedFDeriv (m := k)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) y).hasFDerivAt
  have hnorm : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      ‖curry (jet F (k + 1) y t)‖ ≤ bound t := by
    filter_upwards [hbound] with t ht
    intro y hy
    simpa only [LinearIsometryEquiv.norm_map] using ht y hy
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hε)
    (Filter.Eventually.of_forall (h_meas k)) (integrable_jet h_meas h_dom k x)
    hm hnorm hb hd
  have hc : (∫ t, curry (jet F (k + 1) x t) ∂μ) =
      curry (∫ t, jet F (k + 1) x t ∂μ) := by
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
        (E := H [×(k + 1)]→L[ℝ] E) (F := H →L[ℝ] H [×k]→L[ℝ] E)
        (curry.toContinuousLinearEquiv) (fun t => jet F (k + 1) x t))
  rw [hc] at hi
  exact hi

/-- The Taylor series consists of the integrated genuine derivatives. -/
theorem hasFTaylorSeriesUpTo_integral
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x => F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) :
    HasFTaylorSeriesUpTo ∞ (fun x => ∫ t, F x t ∂μ)
      (fun x k => ∫ t, jet F k x t ∂μ) := by
  constructor
  · intro x
    calc
      (∫ t, jet F 0 x t ∂μ).curry0 = ∫ t, (jet F 0 x t).curry0 ∂μ :=
        ((continuousMultilinearCurryFin0 ℝ H E).toContinuousLinearEquiv.integral_comp_comm
          (fun t => jet F 0 x t)).symm
      _ = ∫ t, F x t ∂μ := rfl
  · intro k _ x
    exact hasFDerivAt_integral_jet h_smooth h_meas h_dom k x
  · intro k _
    have hd : Differentiable ℝ (fun x => ∫ t, jet F k x t ∂μ) :=
      fun x => (hasFDerivAt_integral_jet h_smooth h_meas h_dom k x).differentiableAt
    exact hd.continuous

theorem contDiff_integral
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x => F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) :
    ContDiff ℝ ∞ (fun x => ∫ t, F x t ∂μ) :=
  (hasFTaylorSeriesUpTo_integral h_smooth h_meas h_dom).contDiff

section ScalarParameter

variable {F : ℝ → α → E}

/-- One-dimensional form of the same local domination condition, using actual
scalar iterated derivatives rather than multilinear maps. -/
def LocallyDominatedDeriv (F : ℝ → α → E) (μ : Measure α) : Prop :=
  ∀ (k : ℕ) (x : ℝ), ∃ ε : ℝ, 0 < ε ∧ ∃ bound : α → ℝ,
    Integrable bound μ ∧ ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      ‖iteratedDeriv k (fun z => F z t) y‖ ≤ bound t

theorem LocallyDominatedDeriv.toLocallyDominated
    (h : LocallyDominatedDeriv F μ) : LocallyDominated F μ := by
  intro k x
  obtain ⟨ε, hε, bound, hb, hbound⟩ := h k x
  refine ⟨ε, hε, bound, hb, ?_⟩
  simpa only [jet, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound

theorem aestronglyMeasurable_jet_of_iteratedDeriv
    (h : ∀ k x, AEStronglyMeasurable
      (fun t => iteratedDeriv k (fun y => F y t) x) μ) :
    ∀ k x, AEStronglyMeasurable (jet F k x) μ := by
  intro k x
  change AEStronglyMeasurable (fun t => iteratedFDeriv ℝ k (fun y => F y t) x) μ
  simp_rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).continuous.comp_aestronglyMeasurable
    (h k x)

/-- The scalar-parameter interface can be applied directly to a restricted
Lebesgue measure, including `volume.restrict (Ioi 0)`. -/
theorem contDiff_integral_of_iteratedDeriv
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x => F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable
      (fun t => iteratedDeriv k (fun y => F y t) x) μ)
    (h_dom : LocallyDominatedDeriv F μ) :
    ContDiff ℝ ∞ (fun x => ∫ t, F x t ∂μ) :=
  contDiff_integral h_smooth (aestronglyMeasurable_jet_of_iteratedDeriv h_meas)
    h_dom.toLocallyDominated

end ScalarParameter

end NavierStokes.SmoothParameterIntegral
end
noncomputable section

open Filter Topology Set MeasureTheory
open scoped ContDiff
namespace NavierStokes.FlatPrimitiveFactor

def denominator (x t : ℝ) : ℝ := Real.sqrt (1 + x ^ 2 * t)

def coordinate (x t : ℝ) : ℝ := x / denominator x t

def kernel (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (denominator x t ^ j / denominator x t ^ 3) * b (coordinate x t)

def factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b x t

/-- Every fixed polynomial majorant is integrable against the decaying
exponential on the transformed half-line. -/
theorem polynomial_exp_integrable {c : ℝ} (hc : 0 < c) (N : ℕ) :
    IntegrableOn (fun t : ℝ => (1 + t) ^ N * Real.exp (-c * t)) (Ioi 0) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have hshift : Tendsto (fun t : ℝ => 1 + t) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r] with t ht
    linarith
  have hbase : Tendsto (fun t : ℝ => (1 + t) ^ N * Real.exp (-(c / 2) * (1 + t)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_natCast] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) (c / 2) hc2).comp hshift
  have hratio : Tendsto
      (fun t : ℝ => ((1 + t) ^ N * Real.exp (-c * t)) / Real.exp (-(c / 2) * t))
      atTop (𝓝 0) := by
    have hh := hbase.mul_const (Real.exp (c / 2))
    simp only [zero_mul] at hh
    convert! hh using 1
    funext t
    rw [mul_div_assoc, ← Real.exp_sub, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have ho : (fun t : ℝ => (1 + t) ^ N * Real.exp (-c * t)) =o[atTop]
      (fun t : ℝ => Real.exp (-(c / 2) * t)) :=
    Asymptotics.isLittleO_of_tendsto (fun t ht => (Real.exp_ne_zero _ ht).elim) hratio
  apply integrable_of_isBigO_exp_neg hc2 _ ho.isBigO
  exact (((continuous_const.add continuous_id).pow N).mul
    ((continuous_const.mul continuous_id).rexp)).continuousOn

theorem const_polynomial_exp_integrable {c : ℝ} (hc : 0 < c) (C : ℝ) (N : ℕ) :
    IntegrableOn (fun t : ℝ => C * (1 + t) ^ N * Real.exp (-c * t)) (Ioi 0) := by
  simpa only [IntegrableOn, mul_assoc] using (polynomial_exp_integrable hc N).const_mul C

theorem kernel_ae_contDiff (c : ℝ) (j : ℕ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ContDiff ℝ ∞ (fun x => kernel c j b x t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact NavierStokes.FlatKernelBounds.kernel_contDiff_x hb c j ht.le

theorem kernel_iteratedDeriv_measurable (c : ℝ) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (n : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun t => iteratedDeriv n (fun y => kernel c j b y t) x)
      (volume.restrict (Ioi 0)) := by
  have hcont : ContinuousOn
      (fun t => iteratedDeriv n (fun y => kernel c j b y t) x) (Ioi 0) :=
    (NavierStokes.FlatKernelBounds.kernel_iteratedDeriv_continuousOn_t hb c j n x).mono
      Ioi_subset_Ici_self
  exact hcont.aestronglyMeasurable measurableSet_Ioi

/-- All hypotheses for dominated differentiation come from actual kernel
derivatives and polynomial-exponential bounds on bounded parameter sets. -/
theorem kernel_locallyDominated {c : ℝ} (hc : 0 < c) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    NavierStokes.SmoothParameterIntegral.LocallyDominatedDeriv
      (kernel c j b) (volume.restrict (Ioi 0)) := by
  intro n x
  have hR : 0 ≤ |x| + 1 := by positivity
  obtain ⟨C, N, _hC, hbound⟩ :=
    NavierStokes.FlatKernelBounds.kernel_iteratedDeriv_bound hb c j n hR
  refine ⟨1, by norm_num, (fun t => C * (1 + t) ^ N * Real.exp (-c * t)),
    const_polynomial_exp_integrable hc C N, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro y hy
  have hdist : |y - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
  have hyR : |y| ≤ |x| + 1 := by
    have htri : |y| ≤ |y - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (y - x) x
    linarith
  simpa only [Real.norm_eq_abs, kernel, FlatKernelBounds.kernel, coordinate, denominator, FlatKernelBounds.coordinate, FlatKernelBounds.denominator] using hbound y t hyR ht.le

def edge (c x : ℝ) := if x ≤ 0 then 0 else Real.exp (-c / x ^ 2)
lemma edge_of_pos (c : ℝ) {x : ℝ} (h : 0 < x) : edge c x = Real.exp (-c / x ^ 2) := if_neg (not_le.mpr h)
def integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (u : ℝ) := edge c u / u ^ j * b u
def primitive (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (x : ℝ) := ∫ u in (0:ℝ)..x, integrand c j b u
def scale (c : ℝ) (j : ℕ) (x : ℝ) := edge c x / x ^ j * x ^ 3
theorem denominator_inner_pos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + x ^ 2 * t := by
  have := mul_nonneg (sq_nonneg x) ht
  linarith

theorem denominator_pos (x : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < denominator x t :=
  Real.sqrt_pos.mpr (denominator_inner_pos x ht)

theorem denominator_sq (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    denominator x t ^ 2 = 1 + x ^ 2 * t :=
  Real.sq_sqrt (denominator_inner_pos x ht).le

theorem coordinate_pos {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) : 0 < coordinate x t :=
  div_pos hx (denominator_pos x ht)

theorem coordinate_hasDerivAt (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (coordinate x) (-(x ^ 3 / (2 * denominator x t ^ 3))) t := by
  have ha : HasDerivAt (fun s : ℝ => 1 + x ^ 2 * s) (x ^ 2) t := by
    simpa using ((hasDerivAt_id t).const_mul (x ^ 2)).const_add 1
  have hd : HasDerivAt (denominator x) (x ^ 2 / (2 * denominator x t)) t :=
    ha.sqrt (denominator_inner_pos x ht).ne'
  have hu := (hasDerivAt_const t x).div hd (denominator_pos x ht).ne'
  convert! hu using 1
  field_simp ; ring

theorem coordinate_mem_Ioo {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    coordinate x t ∈ Ioo 0 x := by
  have hinner : 1 < 1 + x ^ 2 * t := by
    have := mul_pos (sq_pos_of_pos hx) ht
    linarith
  have hd : 1 < denominator x t := by
    simpa only [denominator, Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) hinner
  constructor
  · exact coordinate_pos hx ht.le
  · apply (div_lt_iff₀ (denominator_pos x ht.le)).mpr
    nlinarith

theorem coordinate_injOn {x : ℝ} (hx : 0 < x) : InjOn (coordinate x) (Ioi 0) := by
  intro t ht s hs h
  have hcross := (div_eq_div_iff (denominator_pos x ht.le).ne'
    (denominator_pos x hs.le).ne').mp h
  have hd : denominator x t = denominator x s := (mul_left_cancel₀ hx.ne' hcross).symm
  have hsq := congrArg (fun a : ℝ => a ^ 2) hd
  rw [denominator_sq x ht.le, denominator_sq x hs.le] at hsq
  have hmul : x ^ 2 * t = x ^ 2 * s := by linarith
  exact mul_left_cancel₀ (pow_ne_zero 2 hx.ne') hmul

theorem coordinate_image {x : ℝ} (hx : 0 < x) : coordinate x '' Ioi 0 = Ioo 0 x := by
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact coordinate_mem_Ioo hx ht
  · intro hu
    let t : ℝ := (x ^ 2 - u ^ 2) / (x ^ 2 * u ^ 2)
    have ht : 0 < t := by
      apply div_pos
      · nlinarith [hu.1, hu.2]
      · exact mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hu.1)
    refine ⟨t, ht, ?_⟩
    have ha : 1 + x ^ 2 * t = (x / u) ^ 2 := by
      dsimp [t]
      field_simp [hx.ne', hu.1.ne'] ; ring
    have hd : denominator x t = x / u := by
      rw [denominator, ha, Real.sqrt_sq (div_nonneg hx.le hu.1.le)]
    rw [coordinate, hd]
    field_simp

theorem edge_coordinate (c : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    edge c (coordinate x t) = edge c x * Real.exp (-c * t) := by
  rw [edge_of_pos c (coordinate_pos hx ht), edge_of_pos c hx, ← Real.exp_add]
  congr 1
  calc
    -c / coordinate x t ^ 2 = (-c / x ^ 2) * denominator x t ^ 2 := by
      dsimp [coordinate]
      field_simp
    _ = (-c / x ^ 2) * (1 + x ^ 2 * t) := by rw [denominator_sq x ht]
    _ = -c / x ^ 2 + -c * t := by field_simp ; ring

theorem transformed_integrand (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
    |-(x ^ 3 / (2 * denominator x t ^ 3))| *
        integrand c j b (coordinate x t) =
      scale c j x * kernel c j b x t := by
  have hd : 0 < denominator x t := denominator_pos x ht
  rw [abs_neg, abs_of_pos (div_pos (pow_pos hx 3) (mul_pos (by norm_num) (pow_pos hd 3)))]
  simp only [integrand, scale, kernel, edge_coordinate c hx ht]
  dsimp [coordinate]
  rw [div_pow]
  field_simp

/-- Exact change of variables for the actual primitive. The Jacobian theorem
supplies the equality even before separate integrability estimates are used. -/
theorem primitive_eq_scale_mul_factor (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x : ℝ} (hx : 0 < x) :
    primitive c j b x = scale c j x * factor c j b x := by
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t ht => (coordinate_hasDerivAt x ht.le).hasDerivWithinAt)
    (coordinate_injOn hx) (integrand c j b)
  rw [coordinate_image hx] at hchange
  rw [primitive, intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo,
    hchange]
  calc
    (∫ t in Ioi (0 : ℝ), |-(x ^ 3 / (2 * denominator x t ^ 3))| •
        integrand c j b (coordinate x t)) =
        ∫ t in Ioi (0 : ℝ), scale c j x * kernel c j b x t := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact transformed_integrand c j b hx ht.le
    _ = scale c j x * factor c j b x := integral_const_mul _ _

theorem kernel_at_zero (c : ℝ) (j : ℕ) (b : ℝ → ℝ) (t : ℝ) :
    kernel c j b 0 t = (b 0 / 2) * Real.exp (-c * t) := by
  simp [kernel, denominator, coordinate]
  ring

/-- The transformed integral has the predicted endpoint value directly,
without passing to the normalized primitive's limit. -/
theorem factor_at_zero {c : ℝ} (hc : 0 < c) (j : ℕ) (b : ℝ → ℝ) :
    factor c j b 0 = b 0 / (2 * c) := by
  simp only [factor, kernel_at_zero]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  simp
  ring

/-- The concrete transformed integral is smooth on all of `ℝ`, including
across the endpoint of the original primitive. -/
theorem factor_contDiff {c : ℝ} (hc : 0 < c) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (factor c j b) :=
  NavierStokes.SmoothParameterIntegral.contDiff_integral_of_iteratedDeriv
    (kernel_ae_contDiff c j hb) (kernel_iteratedDeriv_measurable c j hb)
    (kernel_locallyDominated hc j hb)

theorem integral_exp_eq_primitive (c : ℝ) (j : ℕ) (b : ℝ → ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    (∫ u in (0 : ℝ)..x, (Real.exp (-c / u ^ 2) / u ^ j) * b u) =
      primitive c j b x := by
  rw [primitive, intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  simp only [integrand, edge_of_pos c hu.1]

theorem scale_eq_rpow (c : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    scale c j x = Real.exp (-c / x ^ 2) * x ^ (3 - (j : ℝ)) := by
  rw [scale, edge_of_pos c hx]
  calc
    (Real.exp (-c / x ^ 2) / x ^ j) * x ^ 3 =
        Real.exp (-c / x ^ 2) * (x ^ 3 / x ^ j) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_natCast x j, ← Real.rpow_sub hx]
      norm_num

theorem exists_smooth_factor_original {c : ℝ} (hc : 0 < c) (j : ℕ) {b : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = b 0 / (2 * c) ∧
      ∀ x : ℝ, 0 < x →
        (∫ u in (0 : ℝ)..x, (Real.exp (-c / u ^ 2) / u ^ j) * b u) =
          Real.exp (-c / x ^ 2) * x ^ (3 - (j : ℝ)) * F x := by
  refine ⟨factor c j b, factor_contDiff hc j hb, factor_at_zero hc j b, ?_⟩
  intro x hx
  rw [integral_exp_eq_primitive c j b hx.le,
    primitive_eq_scale_mul_factor c j b hx, scale_eq_rpow c j hx]
end NavierStokes.FlatPrimitiveFactor
end

theorem Conjectures.Millennium.FlatEndpointSmoothRemainder : (by
  classical
  exact
    ∀ (c : ℝ) (j : ℕ) (b : ℝ → ℝ), 0 < c → ContDiff ℝ ((⊤ : ENat) : WithTop ENat) b →
    ∃ F : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) F ∧ F 0 = b 0 / (2 * c) ∧
    ∀ x : ℝ, 0 < x → (∫ u in (0 : ℝ)..x, (Real.exp (-c / u ^ 2) / u ^ j) * b u) =
    Real.exp (-c / x ^ 2) * x ^ (3 - (j : ℝ)) * F x) := by
  intro c j b hc hb
  exact NavierStokes.FlatPrimitiveFactor.exists_smooth_factor_original hc j hb
