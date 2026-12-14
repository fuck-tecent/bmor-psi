import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part042MatSeries
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part034VolumeLimit
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part079CauchyBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part091MarkingBound
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part109Transport
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part038CauchyBounds
import Conjectures.Goldbach.OaiDec12B17TrdegGeRationalrank.Part069BranchCovariance

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets
section

/-!
# Analytic jets of transition matrices

Taylor expansions of an analytic matrix give truncated multiplication operators. The estimates
control determinants and coefficients after rescaling around a center.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

open OAI.LinearAlgebra.Matrix (truncatedMul translateJet truncatedMul_mul truncatedMul_one
  translateJet_zero det_translateJet det_truncatedMul)

open Matrix PowerSeries Metric
open OAI.NumberTheory.Transcendence.Schanuel Leakage
open Real (exp)
open scoped Matrix.Norms.L2Operator Kronecker

variable {m n p : Type} {H K : ℝ} {D : ℕ}

/-- Taylor matrix at zero. -/
abbrev expansion (f : ℂ → Matrix m n ℂ) : Matrix m n ℂ⟦X⟧ :=
  MumfordTate.L.matSeries 0 f

lemma expansion_constant (f : ℂ → Matrix m n ℂ) :
    (expansion f).map constantCoeff = f 0 :=
  Matrix.ext fun _ _ => constantCoeff_taylorSeries ..

variable [Fintype m]

section
variable [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
variable {f : ℂ → Matrix m n ℂ} {g : ℂ → Matrix n p ℂ}

lemma analytic_mul {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun z => f z * g z) x :=
  analyticAt_l2.mpr (analyticAt_matrix_mul f g (analyticAt_l2.mp hf) (analyticAt_l2.mp hg))

lemma expansion_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    expansion (fun z => f z * g z) = expansion f * expansion g := by
  refine Matrix.ext fun i j => ?_
  have a := analyticAt_l2.mp hf
  have b := analyticAt_l2.mp hg
  simp only [expansion, MumfordTate.L.matSeries, Matrix.mul_apply, of_apply]
  rw [taylorSeries_fun_sum (fun k _ => (a i k).fun_mul (b k j))]
  exact Finset.sum_congr rfl fun k _ => taylorSeries_mul (a i k) (b k j)

private lemma jet_mul (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    jet D (fun z => f z * g z) =
      MumfordTate.L.conv D D (expansion f) * jet D g := by
  change MumfordTate.L.pack _ (expansion _) = _ * MumfordTate.L.pack _ (expansion _)
  rw [expansion_mul hf hg, MumfordTate.L.conv_mul_pack le_rfl]

omit [Fintype p] [DecidableEq p] in
private lemma jet_right (hf : AnalyticAt ℂ f 0) (B : Matrix n p ℂ) :
    jet D (fun z => f z * B) = jet D f * B := by
  ext ⟨k,i⟩ j
  have a := analyticAt_l2.mp hf
  simp only [jet_apply, Matrix.mul_apply]
  rw [taylorSeries_fun_sum (fun l _ => (a i l).fun_mul analyticAt_const), map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [taylorSeries_fun_mul (a i l) analyticAt_const, taylorSeries_const, coeff_mul_C]

lemma jet_dilate [DecidableEq m] (hf : AnalyticAt ℂ f 0)
    {s r : ℂ} (hs : s ≠ 0) (hr : r ≠ 0) :
    (diagonal (fun j : Fin D => (s * r ^ j.val)⁻¹) ⊗ₖ 1) *
      jet D (fun z => s • f (z * r)) = jet D f := by
  rw [← diagonal_one, diagonal_kronecker_diagonal]
  ext i k
  rw [diagonal_mul, mul_one, jet_apply, jet_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, taylorSeries_const_mul, coeff_C_mul]
  rw [coeff_taylor_scale (analyticAt_l2.mp hf i.2 k), ← mul_assoc s,
    inv_mul_cancel_left₀ (mul_ne_zero hs (pow_ne_zero _ hr))]

end

variable [DecidableEq m]

/-- IntegerEncodingPolynomial on the powers of the local coordinate. -/
def monomialRow (m : Type) [DecidableEq m] (D : ℕ) (z : ℂ) : ModeRow m D :=
  ribbon m fun j => z ^ j.val

lemma analytic_monomialRow (x : ℂ) : AnalyticAt ℂ (monomialRow m D) x :=
  analyticAt_l2.mpr fun _ j => (analyticAt_id.pow j.1.val).mul analyticAt_const

omit [Fintype m] in
lemma jet_monomialRow_add (b : ℂ) :
    jet D (fun z => monomialRow m D (z+b)) = translateJet m D b := by
  ext ⟨j,k⟩ ⟨i,l⟩
  simp only [jet_apply, monomialRow, ribbon, of_apply, translateJet, kroneckerMap_apply]
  have a : AnalyticAt ℂ (fun z => z+b) 0 := analyticAt_id.add analyticAt_const
  rw [taylorSeries_fun_mul (a.fun_pow i.val) analyticAt_const, taylorSeries_const, coeff_mul_C,
    taylorSeries_fun_pow a, taylorSeries_comp_add_const 0 b (fun z => z),
    taylorSeries_fun_id, zero_add,
    ← Polynomial.coe_X, ← Polynomial.coe_C, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow, mul_comm _ (Nat.cast _)]
  rfl

omit [Fintype m] in
lemma jet_monomialRow :
    jet D (monomialRow m D) = 1 := by
  simpa using (jet_monomialRow_add (m := m) (D := D) 0)

/-! ### Local analytic frames -/

/-- Local frame and inverse in additive coordinate centered at a base. -/
structure LocalFrame (m : Type) where
  base : ℂ
  fore : ℂ → Matrix m m ℂ
  aft : ℂ → Matrix m m ℂ

/-- The uniform local hypotheses just concern a small neighborhood.
Costs `K` needn't be controlled in the geometry, as long as
they're uniform over a cloud (including gate dimensions and mode count). -/
structure BoundedFrame (H K : ℝ) (x : LocalFrame m) : Prop where
  bound : ‖x.base‖ ≤ exp H
  fore : Meromorphic.Disk 0 H K x.fore
  aft : Meromorphic.Disk 0 H K x.aft
  inv : expansion x.fore * expansion x.aft = 1

section

variable (D)

def localTransport (x y : LocalFrame m) : ModeMat m D :=
  truncatedMul D (expansion y.fore) * translateJet m D (y.base - x.base) * truncatedMul D (expansion x.aft)

/-- The output row. It takes arguments

* w : ℂ = global coordinate minus x.base,
* f : the frame matrix on a branch at w.

Argument order supports analytic substitution.
-/
def row (x : LocalFrame m) (w : ℂ) (f : Matrix m m ℂ) : ModeRow m D :=
  f * monomialRow m D w * truncatedMul D (expansion x.aft)

def localRow (x y : LocalFrame m) (z : ℂ) : ModeRow m D :=
  row D x (z + (y.base - x.base)) (y.fore z)

lemma row_local (x : LocalFrame m) (z : ℂ) :
    row D x z (x.fore z) = localRow D x x z := by
  simp [localRow]

end

variable {x y : LocalFrame m}

lemma BoundedFrame.transport_self (hx : BoundedFrame H K x) : localTransport D x x = 1 := by
  rw [localTransport, sub_self, translateJet_zero, mul_one, ← truncatedMul_mul, hx.inv, truncatedMul_one]

lemma analytic_row {w : ℂ → ℂ} {f : ℂ → Matrix m m ℂ} {z : ℂ}
    (hw : AnalyticAt ℂ w z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => row D x (w t) (f t)) z :=
  analytic_mul (analytic_mul hf ((analytic_monomialRow _).comp hw)) analyticAt_const

lemma BoundedFrame.analytic_local (hy : BoundedFrame H K y) :
    AnalyticOnNhd ℂ (localRow D x y) (closedBall 0 (exp (-H))) :=
  fun z hz => analytic_row (analyticAt_id.add analyticAt_const) (hy.fore z hz).1

lemma BoundedFrame.jet_local (hy : BoundedFrame H K y) : jet D (localRow D x y) = localTransport D x y := by
  have af := hy.fore.analytic
  have ao : AnalyticAt ℂ (fun z => monomialRow m D (z + (y.base - x.base))) 0 :=
    (analytic_monomialRow _).comp (analyticAt_id.add analyticAt_const)
  unfold localRow row
  rw [jet_right (analytic_mul af ao), jet_mul af ao, jet_monomialRow_add]
  rfl

/-- Analytic numerator after adjusting by a ribbon at the source,
divisible by the Dth power. -/
lemma BoundedFrame.analytic_strip (hx : BoundedFrame H K x) :
    AnalyticOnNhd ℂ (strip D (fun z => localRow D x x z - monomialRow m D z))
      (closedBall 0 (exp (-H))) := by
  have af := hx.analytic_local (D := D) (x := x)
  refine Leakage.analytic_strip (fun z hz => (af z hz).sub (analytic_monomialRow z)) D ?_
  intro i j k hk
  have a := analyticAt_l2.mp (af 0 (mem_closedBall_self (Real.exp_nonneg _))) i j
  have b := analyticAt_l2.mp (analytic_monomialRow 0) i j
  simp only [Pi.sub_apply, Matrix.sub_apply, taylorSeries_fun_sub a b, map_sub]
  change jet D _ (⟨k,hk⟩,i) j - jet D _ (⟨k,hk⟩,i) j = 0
  rw [hx.jet_local, hx.transport_self, jet_monomialRow, sub_self]

/-! ### Bounds -/

private lemma overhead : Real.sqrt (Fintype.card (Fin D)) * exp K ≤ exp (D+K) := by
  rw [Fintype.card_fin, Real.exp_add]
  gcongr
  exact (Real.sqrt_le_left (Real.exp_nonneg _)).mpr (by nlinarith [Real.add_one_le_exp D])

lemma ribbon_exp {c : Fin D → ℂ} (hc : ∀ j, ‖c j‖ ≤ exp K) :
    ‖ribbon m c‖ ≤ exp (D+K) :=
  (norm_ribbon (Real.exp_nonneg _) hc).trans overhead

omit [DecidableEq m] in
private lemma norm_jet [Fintype n] [DecidableEq n] (hH : 0 ≤ H)
    {f : ℂ → Matrix m n ℂ} (hf : Meromorphic.Disk 0 H K f) :
    ‖jet D f‖ ≤ exp (D+(K+D*H)) := by
  have e : jet D f = rows (fun i : Fin D => tcoeff f 0 i.val) :=
    Matrix.ext fun i j => (Meromorphic.tcoeff_apply hf.analytic _ _ _).symm
  rw [e]
  have b (i : Fin D) : ‖tcoeff f 0 i.val‖ ≤ exp (K+D*H) :=
    (hf.cauchy _).trans (by gcongr; exact i.isLt.le)
  exact (norm_rows (Real.exp_nonneg _) b).trans overhead

omit [DecidableEq m] in
lemma mul_exp [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    {A : Matrix m n ℂ} {B : Matrix n p ℂ}
    (ha : ‖A‖ ≤ exp H) (hb : ‖B‖ ≤ exp K) :
    ‖A * B‖ ≤ exp (H+K) := by
  rw [Real.exp_add]
  exact (l2_opNorm_mul ..).trans (mul_le_mul ha hb (norm_nonneg _) (Real.exp_nonneg _))

lemma norm_truncatedMul (hH : 0 ≤ H) {f : ℂ → Matrix m m ℂ} (hf : Meromorphic.Disk 0 H K f) :
    ‖truncatedMul D (expansion f)‖ ≤ exp (D+(K+D+D*H)) := by
  have hj := jet_mul (D := D) hf.analytic (analytic_monomialRow (D := D) 0)
  rw [jet_monomialRow, mul_one] at hj
  rw [truncatedMul, ← hj]
  apply norm_jet hH
  intro z hz
  refine ⟨analytic_mul (hf z hz).1 (analytic_monomialRow _), mul_exp (hf z hz).2 ?_⟩
  rw [← add_zero (D : ℝ)]
  apply ribbon_exp
  intro j
  rw [norm_pow, Real.exp_zero]
  exact pow_le_one₀ (norm_nonneg _) ((mem_closedBall_zero_iff.mp hz).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hH)))

/-! ### Determinant -/

private lemma BoundedFrame.inv_center (hx : BoundedFrame H K x) : x.fore 0 * x.aft 0 = 1 := by
  rw [← expansion_constant x.fore, ← expansion_constant x.aft, ← Matrix.map_mul, hx.inv]
  exact Matrix.map_one _ (map_zero constantCoeff) (map_one constantCoeff)

open Spectrum in
private lemma det_exp {A B : Matrix m m ℂ}
    (ha : ‖A‖ ≤ exp K) (hb : ‖B‖ ≤ exp K) (e : A * B = 1) :
    |Real.log ‖A.det‖| ≤ Fintype.card m * K := by
  let s := LogSVD.choose _ (mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, e⟩)
  rw [← depth_square, s.depth_eq]
  calc
    _ ≤ ∑ j, |s.pitch j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : m, K := Finset.sum_le_sum fun _ _ => s.abs_pitch_le ha e hb _
    _ = _ := by simp

/-- The determinant cost normalized per mode and per register
is bounded independently of both dimensions. -/
lemma det_bound (hx : BoundedFrame H K x) (hy : BoundedFrame H K y) :
    |Real.log ‖(localTransport D x y).det‖| ≤ Fintype.card (Fin D × m) * (K+K) := by
  rw [localTransport, det_mul, det_mul, det_translateJet, mul_one, det_truncatedMul, det_truncatedMul, expansion_constant,
    expansion_constant, ← mul_pow, ← det_mul, norm_pow, Real.log_pow,
    abs_mul, Nat.abs_cast, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hb : dist (0 : ℂ) 0 ≤ exp (-H) := mem_closedBall_self (Real.exp_nonneg _)
  apply det_exp (mul_exp (hy.fore _ hb).2 (hx.aft _ hb).2)
    (mul_exp (hx.fore _ hb).2 (hy.aft _ hb).2)
  rw [← mul_assoc, mul_assoc _ (x.aft 0), (mul_eq_one_comm.mp hx.inv_center), mul_one,
    hy.inv_center]

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.DiscBounds
section

/-!
# Analytic frame estimates on discs

Rescaling and damping the rows of the analytic frame controls its jets. The possible poles have
order bounded by the truncation degree.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

open Matrix Metric
open OAI.NumberTheory.Transcendence.Schanuel Presentation Leakage
open Real (exp)
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} {cl : ThermalScale ι} {V : ThermalReg cl} {a : ι}
variable {H K : ℝ} {D : ℕ}

section

/-- Good (closedBall (0 : ℂ) 1) for one query (in additive coordinates relative to the target).
Along the (closedBall (0 : ℂ) 1), we track the position `w` (relative to the source)
and a continued frame (only its agreement to the frame
at the query itself, and its good-boundary values, are required
to be witnessed). -/
structure FrameDisk (a : ι) (H K : ℝ) (x y : LocalFrame (V a)) (z : ℂ)
    (mask : Mask V) (w : ℂ → ℂ) (f : ℂ → Matrix (V a) (V a) ℂ) : Prop where
  path : AnalyticOnNhd ℂ w (closedBall (0 : ℂ) 1)
  frame : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1)
  bound : ∀ t ∈ (closedBall (0 : ℂ) 1), ‖f t‖ ≤ exp K
  away : ∀ t ∈ (closedBall (0 : ℂ) 1), exp (-5*H) ≤ ‖w t‖
  near : ∀ t ∈ mask.good, ‖w t‖ ≤ exp (-4*H)
  center : w 0 = z + (y.base - x.base)
  start : f 0 = y.fore z
  finish : ∀ t ∈ mask.good, f t = (mask.perm t a).pmat ℂ * x.fore (w t)

def HasFrameDisks (a : ι) (H K : ℝ) (x y : LocalFrame (V a)) (menu : Finset (Mask V)) : Prop :=
  ∀ z, ‖z‖ ≤ exp (-2*H) → exp (-3*H) ≤ ‖z + (y.base - x.base)‖ →
    ∃ mask ∈ menu, ∃ w f, FrameDisk a H K x y z mask w f

end -- public

lemma exists_separated_radius (hH : 100 ≤ H) (d : ℂ) :
    ∃ r : ℂ, exp (-3*H) ≤ ‖r‖ ∧ ‖r‖ ≤ exp (-2*H) ∧
      ∀ z : ℂ, ‖z‖ = 1 → exp (-3*H) ≤ ‖z*r + d‖ := by
  have b : 3 * exp (-3*H) ≤ exp (-2*H) := by
    rw [show -2*H = H + (-3*H) by ring, Real.exp_add]
    gcongr
    exact (by linarith : (3:ℝ) ≤ H+1).trans (Real.add_one_le_exp H)
  have b₀ := Real.exp_pos (-3*H)
  obtain ⟨r,lo,hi,h⟩ : ∃ r : ℝ, exp (-3*H) ≤ r ∧ r ≤ exp (-2*H) ∧
      exp (-3*H) ≤ |r - ‖d‖| := by
    by_cases hd : ‖d‖ ≤ 2 * exp (-3*H)
    · refine ⟨_, by linarith, le_rfl, le_trans ?_ (le_abs_self _)⟩
      linarith
    · refine ⟨_, le_rfl, by linarith, le_trans ?_ (neg_le_abs _)⟩
      linarith
  refine ⟨r, ?_⟩
  have e := Complex.norm_of_nonneg (b₀.le.trans lo)
  rw [e]
  refine ⟨lo,hi,fun z hz => h.trans ?_⟩
  simpa only [norm_mul, hz, one_mul, e, norm_neg, sub_neg_eq_add] using
    abs_norm_sub_norm_le (z * r) (-d)

structure DampedChart (m : Type) [Fintype m] [DecidableEq m] (D : ℕ) where
  H : ℝ
  K : ℝ
  hH : 100 ≤ H
  hK : K ≤ D*H
  hD : 1 ≤ (D:ℝ)
  x : LocalFrame m
  y : LocalFrame m
  hx : BoundedFrame H K x
  hy : BoundedFrame H K y
  r : ℂ
  lo : exp (-3*H) ≤ ‖r‖
  hi : ‖r‖ ≤ exp (-2*H)
  avoids : ∀ z : ℂ, ‖z‖ = 1 → exp (-3*H) ≤ ‖z*r + (y.base - x.base)‖

namespace DampedChart

section

variable {m : Type} [Fintype m] [DecidableEq m] (c : DampedChart m D)

/-! ### The damped rows -/

def damp : ℂ := (exp (-20*D*c.H) : ℝ)

def weight (w : ℂ) := c.damp * (w^D)⁻¹

/-- Small scalars for the source-side ribbon correction. -/
def corr (w : ℂ) (j : Fin D) := c.weight w * w ^ j.val

/-- The meromorphic section. -/
def psi (w : ℂ) (f : Matrix m m ℂ) : ModeRow m D :=
  c.weight w • row D c.x w f

/-- Source chart: strip the principal part. -/
def g (z : ℂ) : ModeRow m D :=
  c.damp • strip D (fun w => localRow D c.x c.x w - monomialRow m D w) (z*c.r)

/-- Target chart, with extra damping. -/
def F (z : ℂ) : ModeRow m D :=
  (c.damp * c.damp) • localRow D c.x c.y (z*c.r)

/-- Scaling to recover the desired target jet. -/
def boost (j : Fin D) : ℂ := (c.damp * c.damp * c.r ^ j.val)⁻¹

lemma psi_left (w : ℂ) (M f : Matrix m m ℂ) :
    c.psi w (M * f) = M * c.psi w f := by
  simp only [psi, row, Matrix.mul_smul, Matrix.mul_assoc]

lemma psi_source {z w : ℂ} (hn : w ≠ 0) (hw : z*c.r = w) :
    c.psi w (c.x.fore w) = c.g z + ribbon m (c.corr w) := by
  have hr : ribbon m (c.corr w) = c.weight w • monomialRow m D w :=
    (smul_ribbon _ _).symm
  rw [hr, g, hw, strip_ne hn, smul_smul, ← weight, smul_sub, sub_add_cancel, psi, row_local]

lemma psi_target {w z : ℂ} (hn : w ≠ 0) (hw : w = z*c.r + (c.y.base - c.x.base)) :
    c.F z = (c.damp * w^D) • c.psi w (c.y.fore (z*c.r)) := by
  rw [F, psi, smul_smul, weight, mul_mul_mul_comm c.damp,
    mul_inv_cancel₀ (pow_ne_zero _ hn), mul_one, hw]
  rfl

lemma h0 : 0 ≤ c.H := by linarith only [c.hH]

lemma total : (D:ℝ) ≤ D*c.H :=
  le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith only [c.hH])

lemma radius_pos : 0 < ‖c.r‖ := (Real.exp_pos _).trans_le c.lo

lemma norm_damp : ‖c.damp‖ = exp (-20*D*c.H) :=
  Complex.norm_of_nonneg (Real.exp_nonneg _)

lemma jet_F : localTransport D c.x c.y = (diagonal c.boost ⊗ₖ 1) * jet D c.F := by
  have hd : c.damp ≠ 0 := norm_pos_iff.mp (by rw [c.norm_damp]; positivity)
  have a := c.hy.analytic_local (x := c.x) (D := D) 0 (mem_closedBall_self (Real.exp_nonneg _))
  exact (c.hy.jet_local).symm.trans
    (jet_dilate a (mul_ne_zero hd hd) (norm_pos_iff.mp c.radius_pos)).symm

/-! ### Analyticity -/

lemma scale {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖z*c.r‖ ≤ exp (-2*c.H) :=
  norm_rad c.hi hz

lemma scale_maps :
    Set.MapsTo (fun z => z*c.r) (closedBall (0 : ℂ) 1) (closedBall 0 (exp (-c.H))) :=
  fun _ hz => mem_closedBall_zero_iff.mpr ((c.scale (mem_closedBall_zero_iff.mp hz)).trans
    (Real.exp_le_exp.mpr (by linarith [c.hH])))

lemma analytic_g : AnalyticOnNhd ℂ c.g (closedBall (0 : ℂ) 1) :=
  analyticOnNhd_const.smul
    (c.hx.analytic_strip.comp (analyticOnNhd_id.mul analyticOnNhd_const) c.scale_maps)

lemma analytic_F : AnalyticOnNhd ℂ c.F (closedBall (0 : ℂ) 1) :=
  analyticOnNhd_const.smul
    (c.hy.analytic_local.comp (analyticOnNhd_id.mul analyticOnNhd_const) c.scale_maps)

lemma analytic_psi {w : ℂ → ℂ} {f : ℂ → Matrix m m ℂ} {t : ℂ}
    (hw : AnalyticAt ℂ w t) (hf : AnalyticAt ℂ f t) (hn : w t ≠ 0) :
    AnalyticAt ℂ (fun u => c.psi (w u) (f u)) t :=
  (analyticAt_const.mul ((hw.pow D).inv (pow_ne_zero _ hn))).smul (analytic_row hw hf)

/-! ### Estimates -/

lemma nz {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) : w ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le hw)

lemma pow_inv {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : exp (-a) ≤ ‖w‖) {j : ℕ} (hj : j ≤ D) :
    ‖(w^j)⁻¹‖ ≤ exp (D*a) := by
  rw [norm_inv, norm_pow, ← inv_pow, Real.exp_nat_mul]
  have hi := inv_anti₀ (Real.exp_pos _) hw
  rw [Real.exp_neg, inv_inv] at hi
  exact (pow_le_pow_left₀ (by positivity) hi j).trans
    (pow_le_pow_right₀ (Real.one_le_exp ha) hj)

lemma boost_bound (j : Fin D) : ‖c.boost j‖ ≤ exp (43*D*c.H) := by
  rw [boost, mul_inv, norm_mul, norm_inv, norm_mul, c.norm_damp]
  have h := pow_inv (a := 3*c.H) (by linarith [c.hH])
    (by rw [← neg_mul]; exact c.lo) j.isLt.le
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_neg, ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

lemma corr_bound {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) (j : Fin D) :
    ‖c.corr w j‖ ≤ exp (-15*D*c.H) := by
  rw [corr, weight, mul_assoc, ← div_eq_inv_mul, ← inv_div, div_eq_mul_inv,
    ← pow_sub₀ _ (c.nz hw) j.isLt.le,
    norm_mul, c.norm_damp]
  have h := pow_inv (a := 5*c.H) (by linarith [c.hH])
    (by rw [← neg_mul]; exact hw) (Nat.sub_le D j.val)
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

lemma corr_one {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) (j : Fin D) :
    ‖c.corr w j‖ ≤ 1 :=
  (c.corr_bound hw j).trans (Real.exp_le_one_iff.mpr (by linarith [c.total]))

lemma half_bound {u : ℝ} (hu : u ≤ -1) : exp u ≤ 1/2 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have h : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left h (Real.exp_nonneg u)).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  linarith

lemma ribbon_half {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) :
    ‖ribbon m (c.corr w)‖ ≤ 1/2 :=
  (ribbon_exp (c.corr_bound hw)).trans (half_bound (by linarith [c.total, c.hD]))

lemma psi_half {w : ℂ} (hw : exp (-5*c.H) ≤ ‖w‖) {f : Matrix m m ℂ} (hf : ‖f‖ ≤ exp c.K) :
    ‖c.psi w f‖ ≤ 1/2 := by
  rw [psi, row, ← Matrix.smul_mul, ← Matrix.mul_smul, monomialRow, smul_ribbon]
  exact (mul_exp (mul_exp hf (ribbon_exp (c.corr_bound hw))) (norm_truncatedMul c.h0 c.hx.aft)).trans
    (half_bound (by linarith [c.total, c.hD, c.hK]))

lemma target_factor {w z : ℂ} (hz : ‖z‖ = 1) (hw : w = z*c.r + (c.y.base - c.x.base)) :
    ‖c.damp * w^D‖ ≤ 1 := by
  have h : ‖w‖ ≤ exp (2*c.H) := calc
    ‖w‖ ≤ ‖z*c.r‖ + (‖c.y.base‖ + ‖c.x.base‖) := by
      rw [hw]; exact (norm_add_le ..).trans (by gcongr; exact norm_sub_le ..)
    _ ≤ 3*exp c.H := by
      have e : ‖z*c.r‖ ≤ exp c.H :=
        (c.scale hz.le).trans (Real.exp_le_exp.mpr (by linarith [c.hH]))
      linarith [c.hy.bound, c.hx.bound]
    _ ≤ _ := by
      rw [two_mul, Real.exp_add]
      gcongr
      linarith [Real.add_one_le_exp c.H, c.hH]
  rw [norm_mul, c.norm_damp, norm_pow]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h D)
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  linarith [c.total]

lemma landing {w : ℂ} (hw : ‖w‖ ≤ exp (-4*c.H)) :
    ∃ u : ℂ, ‖u‖ ≤ exp (-c.H) ∧ u*c.r = w := by
  refine ⟨w/c.r, ?_, div_mul_cancel₀ _ (norm_pos_iff.mp c.radius_pos)⟩
  rw [norm_div, div_le_iff₀ c.radius_pos]
  refine hw.trans ?_
  rw [show -4*c.H = -c.H + (-3*c.H) by ring, Real.exp_add]
  gcongr
  exact c.lo

end

/-! ### Return disks through the samples -/

variable (c : DampedChart (V a) D)

section

variable {q : LocalFrame (V a)} {z : ℂ} {mask : Mask V}
    {w : ℂ → ℂ} {f : ℂ → Matrix (V a) (V a) ℂ}
    (v : FrameDisk a c.H c.K c.x q z mask w f)
include v

lemma calm : Calm (fun t => c.psi (w t) (f t)) where
  analytic t ht := c.analytic_psi (v.path _ ht) (v.frame _ ht) (c.nz (v.away _ ht))
  norm_le t ht := by
    have h := mem_closedBall_zero_iff.mpr ht
    exact (c.psi_half (v.away _ h) (v.bound _ h)).trans (by norm_num)

lemma good (t : Circle) (ht : t ∈ mask.good) :
    ∃ (u : ℂ) (d : Fin D → ℂ), ‖u‖ ≤ exp (-c.H) ∧ (∀ j, ‖d j‖ ≤ 1) ∧
      c.psi (w t) (f t) = (mask.perm t a).pmat ℂ * (c.g u + ribbon (V a) d) := by
  obtain ⟨u,h,e⟩ := c.landing (v.near t ht)
  have hw := v.away t (by simp)
  refine ⟨u, _, h, c.corr_one hw, ?_⟩
  rw [v.finish t ht, c.psi_left, c.psi_source (c.nz hw) e]

end

lemma source {menu : Finset (Mask V)} (hs : HasFrameDisks a c.H c.K c.x c.x menu)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.g z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ h, Return a ⊤ c.H c.g c.F false z m h := by
  obtain ⟨m,hm,w,f,v⟩ := hs _ (c.scale hz.le)
    (by rw [sub_self, add_zero, norm_mul, hz, one_mul]; exact c.lo)
  have h0 : (0 : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
  have hw := v.away _ h0
  have e : z*c.r = w 0 := by rw [v.center, sub_self, add_zero]
  have eq : c.psi (w 0) (f 0) = c.g z + ribbon (V a) (c.corr (w 0)) := by
    rw [v.start, e, c.psi_source (c.nz hw) e]
  constructor
  · rw [eq_sub_iff_add_eq.mpr eq.symm]
    exact (norm_sub_le ..).trans ((add_le_add
      (c.psi_half hw (v.bound _ h0)) (c.ribbon_half hw)).trans (by norm_num))
  · exact ⟨m, hm, _, c.calm v,
      fun _ => ⟨_, c.corr_one hw, eq⟩, by simp, fun _ _ => trivial, c.good v⟩

lemma target {menu : Finset (Mask V)} (ht : HasFrameDisks a c.H c.K c.x c.y menu)
    (z : ℂ) (hz : ‖z‖ = 1) :
    ‖c.F z‖ ≤ 1 ∧ ∃ m ∈ menu, ∃ h, Return a ⊤ c.H c.g c.F true z m h := by
  obtain ⟨m,hm,w,f,v⟩ := ht _ (c.scale hz.le) (c.avoids z hz)
  have eq : c.F z = (c.damp * (w 0)^D) • c.psi (w 0) (f 0) := by
    rw [v.start, c.psi_target (c.nz (v.away 0 (by simp))) v.center]
  have small := c.target_factor hz v.center
  constructor
  · rw [eq, norm_smul]
    calc
      _ ≤ 1 * ‖c.psi (w 0) (f 0)‖ := mul_le_mul_of_nonneg_right small (norm_nonneg _)
      _ = ‖c.psi (w 0) (f 0)‖ := one_mul _
      _ ≤ 1 := (c.calm v).norm_le 0 (by simp)
  · exact ⟨m, hm, _, c.calm v, by simp, fun _ => ⟨_, small, eq⟩, fun _ _ => trivial, c.good v⟩

lemma sheet {menu : Bool → Finset (Mask V)} {η : ℝ}
    (hs : HasFrameDisks a c.H c.K c.x c.x (menu false))
    (ht : HasFrameDisks a c.H c.K c.x c.y (menu true))
    (cost : 43*D*c.H ≤ 10000 * η / cl.temp a) :
    Sheet V a D ⊤ η c.H menu (localTransport D c.x c.y) c.g c.F where
  source_calm := ⟨c.analytic_g, analytic_disk_bound c.analytic_g fun z h => (c.source hs z h).1⟩
  target_calm := ⟨c.analytic_F, analytic_disk_bound c.analytic_F fun z h => (c.target ht z h).1⟩
  band _ _ _ := trivial
  returns := by
    rintro (_|_) z hz
    · exact (c.source hs z hz).2
    · exact (c.target ht z hz).2
  target_jet := ⟨_, fun j => (c.boost_bound j).trans (Real.exp_le_exp.mpr cost), c.jet_F⟩

end DampedChart

lemma exists_sheet [NeZero D] (hH : 100 ≤ H) (hK : K ≤ D*H) {η : ℝ}
    (cost : 43*D*H ≤ 10000 * η / cl.temp a)
    {x y : LocalFrame (V a)} (hx : BoundedFrame H K x) (hy : BoundedFrame H K y)
    {menu : Bool → Finset (Mask V)}
    (hs : HasFrameDisks a H K x x (menu false))
    (ht : HasFrameDisks a H K x y (menu true)) :
    ∃ g F, Sheet V a D ⊤ η H menu (localTransport D x y) g F := by
  obtain ⟨r, lo, hi, avoids⟩ := exists_separated_radius hH (y.base - x.base)
  let c : DampedChart (V a) D :=
    ⟨H, K, hH, hK, by exact_mod_cast NeZero.pos D, x, y, hx, hy, r, lo, hi, avoids⟩
  exact ⟨_, _, c.sheet hs ht cost⟩

/-! ### Rig assembly -/

open Filter Topology

theorem blueprint (hH : 100 ≤ H)
    {D : ι → ℕ} [∀ a, NeZero (D a)] {η : ℝ} (tune : Tuned cl D η H)
    {menu : Bool → Finset (Mask V)} {g : ∀ a, ModeMat (V a) (D a)}
    (h : ∀ᶠ a in cl.U, ∃ x y, BoundedFrame H K x ∧ BoundedFrame H K y ∧ localTransport (D a) x y = g a ∧
      HasFrameDisks a H K x x (menu false) ∧ HasFrameDisks a H K x y (menu true)) :
    Nonempty (AnalyticData V D (fun _ => ⊤) η H menu g) ∧
      Tendsto (fun a => cl.temp a * Real.log ‖(g a).det‖ / Fintype.card (Fin (D a) × V a))
        cl.U (𝓝 0) := by
  constructor
  · have sheets : ∀ᶠ a in cl.U, ∃ s t, Sheet V a (D a) ⊤ η H menu (g a) s t := by
      filter_upwards [h, tune.2.2, tune.tendsto.eventually (eventually_ge_atTop (K/H))]
        with a ha b d
      obtain ⟨x,y,hx,hy,e,hs,ht⟩ := ha
      rw [← e]
      refine exists_sheet hH ((div_le_iff₀ tune.2.1).mp d) ?_ hx hy hs ht
      rw [le_div_iff₀ (cl.temp_pos _)]
      linarith only [b.2, tune.1]
    obtain ⟨p,hp,f⟩ := eventually_iff_exists_mem.mp sheets
    choose! s t spec using f
    exact ⟨s, t, eventually_of_mem hp spec⟩
  · have t : Tendsto (fun a => cl.temp a * (K+K)) cl.U (𝓝 0) := by
      simpa using (tendsto_temp_zero cl).mul_const (K+K)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ t
    filter_upwards [h] with a ha
    obtain ⟨x,y,hx,hy,e,_⟩ := ha
    rw [← e, mul_div_assoc, Real.norm_eq_abs, abs_mul, abs_of_pos (cl.temp_pos _), abs_div, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mpr (det_bound hx hy))
      (cl.temp_pos _).le

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.AnalyticJets

end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames.CauchyBoundsProof
section

/-!
# Cauchy bounds from analytic Fourier frames

The analytic Fourier frame has a norm bound independent of the permutation representation
dimension. Its Taylor expansion and monodromy covariance give the required transition estimates.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

open OAI.Analysis.Fourier

open Polylogarithm Shape AnalyticJets Matrix Metric Filter PowerSeries PolyAction
open OAI.NumberTheory.Transcendence.Schanuel Leakage Presentation
open Real (exp)
open scoped Matrix.Norms.L2Operator Topology

namespace IsDirectedWalk

variable {s : Shape} {c : s.Code} {i : s.Q} {N : ℕ} [NeZero N]
variable {m : Type} [Fintype m] [DecidableEq m]

/-! ### RegisterFamily calculations -/

section
variable {J : Type} [Fintype J] [DecidableEq J]
variable (ζ : ℂ) (P : (J → ZMod N) → Equiv.Perm m)

lemma characterMatrix_analytic_expansion {w : ℂ → J → ℂ} {a : ℂ}
    (h : ∀ j, AnalyticAt ℂ (fun z => w z j) a) :
    AnalyticAt ℂ (fun z => characterMatrix ζ P (w z)) a ∧
    (a = 0 → expansion (fun z => characterMatrix ζ P (w z)) =
      characterMatrix ζ P (fun j => taylorSeries 0 (fun z => w z j))) := by
  let A := analyticAtSubalgebra a
  let W (j : J) : A := ⟨fun z => w z j, h j⟩
  let ev (z : ℂ) := (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp A.val
  have e : (fun z => characterMatrix ζ P (w z)) =
      fun z => (characterMatrix ζ P W).map (ev z) :=
    funext fun z => (map_characterMatrix (ev z) ζ P W).symm
  rw [e]
  refine ⟨analyticAt_l2.mpr (fun k l => (characterMatrix ζ P W k l).property), ?_⟩
  rintro rfl
  exact map_characterMatrix (taylorSeriesHom 0) ζ P W

variable {ζ}

lemma spectralProjector_bound (hζ : IsPrimitiveRoot ζ N) (j : J → ZMod N) :
    ‖spectralProjector ζ P j‖ ≤ 1 := by
  rw [spectralProjector, norm_smul, norm_inv, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity), mul_one]
  apply le_trans _ (show (∑ _ : J → ZMod N, (1 : ℝ)) ≤ _ from by simp)
  refine norm_sum_le_of_le _ fun d _ => ?_
  rw [norm_smul, norm_pow, hζ.norm'_eq_one (NeZero.ne _), one_pow, one_mul]
  exact Equiv.norm_pmat_le _

variable (J N) in
def cost (r : ℝ) : ℝ :=
  ∑ j : J → ZMod N, ∏ k, r ^ (j k).val

lemma characterMatrix_bound (hζ : IsPrimitiveRoot ζ N) {w : J → ℂ} {r : ℝ}
    (h : ∀ k, ‖w k‖ ≤ r) :
    ‖characterMatrix ζ P w‖ ≤ exp (cost N J r) := by
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [norm_smul]
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (spectralProjector_bound P hζ j))
  rw [norm_prod]
  simp only [norm_pow]
  gcongr with k
  exact h k

end

/-! ### Evaluations -/

variable {H B : ℝ} (p : GL s.Wire (ZMod N) →* Equiv.Perm m)

def radius (N : ℕ) (B : ℝ) := exp (‖tatePeriod‖ * (B/N))

variable (c i N) in
def K (B : ℝ) := cost N (s.Sheet c i (ZMod N)) (radius N B) + cost N Unit (radius N B)

omit [NeZero N] in
lemma radius_bound {z : ℂ} (h : ‖z‖ ≤ B) : ‖spin (z/N)‖ ≤ radius N B := by
  unfold spin radius
  apply (Complex.norm_exp_le_exp_norm _).trans
  rw [norm_mul, norm_div, Complex.norm_natCast]
  gcongr

omit [NeZero N] in
lemma inv_radius_bound {z : ℂ} (h : ‖z‖ ≤ B) : ‖(spin (z/N))⁻¹‖ ≤ radius N B := by
  rw [← spin_neg, ← neg_div]
  exact radius_bound (by rwa [norm_neg])

def F (l : ℂ) (w : (s.Sheet c i (ZMod N)) → ℂ) :=
  frameMatrix p (spin (1 / N)) (spin (l/N)) (fun j => spin (w j/N))

def G (l : ℂ) (w : (s.Sheet c i (ZMod N)) → ℂ) :=
  frameMatrixInv p (spin (1 / N)) (spin (l/N)) (fun j => spin (w j/N))

lemma FG (l : ℂ) (w : (s.Sheet c i (ZMod N)) → ℂ) : F p l w * G p l w = 1 :=
  frameMatrix_mul_inv p (spin_primitive _) (mul_inv_cancel₀ (spin_ne _))
    (fun _ => mul_inv_cancel₀ (spin_ne _))

lemma F_bound {l : ℂ} {w : (s.Sheet c i (ZMod N)) → ℂ} (hl : ‖l‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) :
    ‖F p l w‖ ≤ exp (K c i N B) :=
  mul_exp
    (characterMatrix_bound _ (spin_primitive _) (fun j => radius_bound (hw j)))
    (characterMatrix_bound _ (spin_primitive _) (fun _ => radius_bound hl))

lemma G_bound {l : ℂ} {w : (s.Sheet c i (ZMod N)) → ℂ} (hl : ‖l‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) :
    ‖G p l w‖ ≤ exp (K c i N B) := by
  rw [K, add_comm]
  exact mul_exp
    (characterMatrix_bound _ (spin_primitive _) (fun _ => inv_radius_bound hl))
    (characterMatrix_bound _ (spin_primitive _) (fun j => inv_radius_bound (hw j)))

section
variable {l : ℂ → ℂ} {w : ℂ → s.Sheet c i (ZMod N) → ℂ} {z : ℂ}
variable (al : AnalyticAt ℂ l z)
variable (aw : ∀ j, AnalyticAt ℂ (fun t => w t j) z)
include al aw

lemma analytic_F : AnalyticAt ℂ (fun t => F p (l t) (w t)) z ∧
    (z = 0 → expansion (fun t => F p (l t) (w t)) =
      frameMatrix p (spin (1 / N)) (taylorSeries 0 (fun t => spin (l t/N)))
        (fun j => taylorSeries 0 (fun t => spin (w t j/N)))) := by
  have a := characterMatrix_analytic_expansion (spin (1 / N)) (sheetAction p c i)
    (w := fun t j => spin (w t j/N)) (fun j => spin_ana_comp (aw j).div_const)
  have b := characterMatrix_analytic_expansion (spin (1 / N)) (translationAction p i)
    (w := fun t _ => spin (l t/N)) (fun _ => spin_ana_comp al.div_const)
  refine ⟨AnalyticJets.analytic_mul a.1 b.1, ?_⟩
  rintro rfl
  unfold F frameMatrix
  rw [expansion_mul a.1 b.1, a.2 rfl, b.2 rfl]

lemma analytic_G : AnalyticAt ℂ (fun t => G p (l t) (w t)) z :=
  analytic_mul
    (characterMatrix_analytic_expansion _ _
      (fun _ => (spin_ana_comp al.div_const).inv (spin_ne _))).1
    (characterMatrix_analytic_expansion _ _
      (fun j => (spin_ana_comp (aw j).div_const).inv (spin_ne _))).1

end

/-! ### Within tubes -/

variable (i) in
def logs (x : s.Q → ℂ) (z : ℂ) := coordinateLog i x (z + spin (x i))

variable (c i N) in
def pages (x : s.Q → ℂ) (z : ℂ) (j : (s.Sheet c i (ZMod N))) := principalSheetLog (dot j.1.val (logs i x z)) j.2

variable (c i) in
def analyticFrame (x : s.Q → ℂ) : LocalFrame m where
  base := spin (x i)
  fore z := F p (logs i x z i) (pages c i N x z)
  aft z := G p (logs i x z i) (pages c i N x z)

variable {x y : s.Q → ℂ} {z : ℂ}

lemma center_mem : (0 : ℂ) ∈ (closedBall (0 : ℂ) (exp (-H))) := mem_closedBall_self (Real.exp_nonneg _)

lemma logs_zero : logs i x 0 = x := by simp [logs]

lemma dist_base (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) (a : ℂ) : dist (z+a) a ≤ exp (-H) := by
  simpa only [mem_closedBall, dist_eq_norm, add_sub_cancel_right, sub_zero] using hz

section
variable (hx : s.Tube c i N H B x)
include hx

omit [NeZero N] in
lemma spin_logs (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) : spin (logs i x z i) = z + spin (x i) := by
  refine spin_coordinateLog _ _ fun h => ?_
  have := (dist_base hz (spin (x i))).trans_lt hx.away
  rw [h, dist_zero_left] at this
  exact lt_irrefl _ this

omit [NeZero N] in
lemma letters (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) : ∀ a ∈ s.active c i, ‖spin (dot a (logs i x z))‖ < 1 :=
  fun _ ha => hx.letters _ (dist_base hz _) _ ((Finset.mem_filter.mp ha).1)

lemma good (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) : (analyticRoots c i N (logs i x z)).Good (spin (1 / N)) :=
  analyticRoots_good _ _ (letters hx hz)

lemma center_good : (analyticRoots c i N x).Good (spin (1 / N)) := by
  simpa only [logs_zero] using good hx center_mem

omit [NeZero N] in
lemma analytic_logs (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) (j : s.Q) : AnalyticAt ℂ (fun t => logs i x t j) z := by
  have a : AnalyticAt ℂ (logs i x) z :=
    (coordinateLog_ana ((dist_base hz _).trans_lt hx.away)).comp (f := fun t => t + spin (x i))
      (analyticAt_id.add analyticAt_const)
  exact analyticAt_pi_iff.mp a j

lemma analytic_pages (hz : z ∈ (closedBall (0 : ℂ) (exp (-H)))) (j : (s.Sheet c i (ZMod N))) :
    AnalyticAt ℂ (fun t => pages c i N x t j) z :=
  (principalSheetLog_ana (letters hx hz _ j.1.property) j.2).comp (f := fun t => dot j.1.val (logs i x t))
    (dot_ana _ (analyticAt_pi_iff.mpr (analytic_logs hx hz)))

lemma safe (hb : ‖spin (x i)‖ ≤ exp H) :
    BoundedFrame H (K c i N B) (analyticFrame c i p x) := by
  have fore : Meromorphic.Disk 0 H (K c i N B) (analyticFrame c i p x).fore :=
    fun z hz => ⟨(analytic_F p (analytic_logs hx hz i) (analytic_pages hx hz)).1,
      F_bound p ((norm_le_pi_norm _ _).trans (hx.log_bound _ (dist_base hz _)))
        (hx.principalSheetLog_bound _ (dist_base hz _))⟩
  have aft : Meromorphic.Disk 0 H (K c i N B) (analyticFrame c i p x).aft :=
    fun z hz => ⟨analytic_G p (analytic_logs hx hz i) (analytic_pages hx hz),
      G_bound p ((norm_le_pi_norm _ _).trans (hx.log_bound _ (dist_base hz _)))
        (hx.principalSheetLog_bound _ (dist_base hz _))⟩
  refine ⟨hb, fore, aft, ?_⟩
  have e : (fun z => (analyticFrame c i p x).fore z * (analyticFrame c i p x).aft z) = (fun _ => 1) :=
    funext fun _ => FG p _ _
  rw [← expansion_mul fore.analytic aft.analytic, e]
  refine Matrix.ext fun k l => ?_
  simp [expansion, MumfordTate.L.matSeries, Matrix.one_apply]

lemma expand_v (j : s.Q) :
    (((EndpointRoots.expand (analyticRoots c i N x) (spin (1 / N)))).v j).val = taylorSeries 0 (fun z => spin (logs i x z j/N)) := by
  by_cases h : j = i
  · subst j
    apply (center_good hx).v_eq
    · rw [constantCoeff_taylorSeries, logs_zero]
      rfl
    dsimp only [analyticRoots]
    rw [← taylorSeries_fun_pow (spin_ana_comp (analytic_logs hx center_mem i).div_const),
      ite_eq_left rfl, spin_div_pow]
    have e : (fun z => spin (logs i x z i/N) ^ N) =ᶠ[𝓝 0] (fun z => z + spin (x i)) := by
      filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-H))] with z hz
      rw [spin_div_pow, spin_logs hx hz]
    rw [taylorSeries_congr e, taylorSeries_comp_add_const _ _ (fun z => z),
      taylorSeries_fun_id, zero_add, add_comm]
  · simp_rw [logs, coordinateLog_still h, taylorSeries_const]
    exact (center_good hx).v_of_ne h

omit hx in
private lemma taylorSeries_fun_prod {ι : Type*} {x : ℂ} {u : Finset ι}
    {f : ι → ℂ → ℂ} (h : ∀ i ∈ u, AnalyticAt ℂ (f i) x) :
    taylorSeries x (fun z => ∏ i ∈ u, f i z) = ∏ i ∈ u, taylorSeries x (f i) := by
  rw [show (fun z => ∏ i ∈ u, f i z) = ∏ i ∈ u, f i from funext fun z => (Finset.prod_apply ..).symm]
  exact taylorSeries_prod h

lemma expand_w (j : (s.Sheet c i (ZMod N))) :
    (((EndpointRoots.expand (analyticRoots c i N x) (spin (1 / N)))).w j).val = taylorSeries 0 (fun z => spin (pages c i N x z j/N)) := by
  apply (center_good hx).w_eq
  · rw [constantCoeff_taylorSeries, pages, logs_zero]
    rfl
  let v (k : s.Q) (z : ℂ) := spin (logs i x z k/N)
  have av (k : s.Q) : AnalyticAt ℂ (v k) 0 :=
    spin_ana_comp (analytic_logs hx center_mem k).div_const
  have e : (fun z => spin (pages c i N x z j/N) ^ N) =ᶠ[𝓝 0]
      (fun z => 1 - (spin (1 / N)) ^ (-j.2).val * ∏ k, v k z ^ (j.1.val k)) := by
    filter_upwards [closedBall_mem_nhds _ (Real.exp_pos (-H))] with z hz
    have h := (good hx hz).w_pow j
    rw [monoEval_prod] at h
    exact h
  have ap := Finset.univ.analyticAt_fun_prod (fun k _ => (av k).fun_pow (j.1.val k))
  rw [← taylorSeries_fun_pow (spin_ana_comp (analytic_pages hx center_mem j).div_const),
    taylorSeries_congr e,
    taylorSeries_fun_sub analyticAt_const (analyticAt_const.fun_mul ap),
    taylorSeries_const, map_one, taylorSeries_const_mul,
    taylorSeries_fun_prod (fun k _ => (av k).fun_pow _), monoEval_prod]
  simp only [taylorSeries_fun_pow (av _), expand_v hx]
  rfl

lemma fore :
    expansion (analyticFrame c i p x).fore = seriesFrame p (spin (1 / N)) ((EndpointRoots.expand (analyticRoots c i N x) (spin (1 / N)))) := by
  rw [seriesFrame, expand_v hx, funext (expand_w hx)]
  exact (analytic_F p (analytic_logs hx center_mem i) (analytic_pages hx center_mem)).2 rfl

lemma aft (hb : ‖spin (x i)‖ ≤ exp H) :
    expansion (analyticFrame c i p x).aft = seriesFrameInv p (spin (1 / N)) ((EndpointRoots.expand (analyticRoots c i N x) (spin (1 / N)))) := by
  have e := (safe p hx hb).inv
  rw [fore p hx] at e
  conv_lhs =>
    rw [← one_mul (expansion _), ← seriesFrameInv_mul p (spin_primitive _) ((EndpointRoots.expand (analyticRoots c i N x) (spin (1 / N)))),
        mul_assoc, e, mul_one]

lemma localTransport_eq_torusTransport (hy : s.Tube c i N H B y) (hb : ‖spin (x i)‖ ≤ exp H)
    (D : ℕ) :
    localTransport D (analyticFrame c i p x) (analyticFrame c i p y) = (torusTransport c i D p x y).val := by
  rw [torusTransport, rootTransport_val _ _ (spin_primitive _), transitionMatrix_def, localTransport, fore p hy, aft p hx hb]
  simp only [analyticFrame, EndpointRoots.expand_x, analyticRoots, spin_div_pow]

end

/-! ### Logarithmic disks and Fourier transport -/

lemma jump {L : s.Label c i N} {t : Circle}
    {l : s.Q → ℂ} {w : (s.Sheet c i (ZMod N)) → ℂ}
    (hl : l = logs i x z + Pi.single i (L.d t : ℂ))
    (hw : ∀ j, w j = principalSheetLog (dot j.1.val l) j.2 + (L.wind t j : ℂ)) :
    F p (l i) w = (p (L.jump t)).pmat ℂ * (analyticFrame c i p x).fore z := by
  dsimp only [analyticFrame, F, Label.jump]
  apply frameMatrix_continue _ (spin_primitive _)
  · rw [hl, Pi.add_apply, Pi.single_eq_same, spin_div_add_int]
  · intro j
    rw [hw, hl, principalSheetLog_dot_add_single, spin_div_add_int]
    simp only [pages, relabel_apply, dot_single, Units.val_one, one_mul]

variable {ι : Type} {cl : ThermalScale ι} {V : ThermalReg cl}

lemma fetch (action : Action s N V) (a : ι)
    (hH : 100 ≤ H) {menu : Finset (s.Label c i N)} (h : HasLogDisks H B menu x y) :
    HasFrameDisks a H (K c i N B) (analyticFrame c i (action a) x) (analyticFrame c i (action a) y)
      (masks action menu) := by
  intro z hz hz'
  have hd : z ∈ (closedBall (0 : ℂ) (exp (-H))) := mem_closedBall_zero_iff.mpr (hz.trans
    (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨L,hL,l,w,T⟩ := h.ask (z + spin (y i))
    (by rwa [dist_eq_norm, add_sub_cancel_right])
    (by rw [dist_eq_norm, add_sub_assoc]; exact hz')
  refine ⟨stitch action L, (mem_masks ..).mpr ⟨_,hL,rfl⟩,
    fun t => spin (l t i) - spin (x i), fun t => F (action a) (l t i) (w t), ?_⟩
  have e : l 0 = logs i y z := T.log_start
  exact {
    path := fun t ht => (spin_ana_comp (analyticAt_pi_iff.mp (T.log_ana t ht) i)).sub
      analyticAt_const
    frame := fun t ht => (analytic_F _ (analyticAt_pi_iff.mp (T.log_ana t ht) i)
      (analyticAt_pi_iff.mp (T.principalSheetLog_ana t ht))).1
    bound := fun t ht => F_bound _
      ((norm_le_pi_norm _ _).trans (T.log_bound t ht))
      (fun _ => (norm_le_pi_norm _ _).trans (T.principalSheetLog_bound t ht))
    away := fun t ht => by rw [← dist_eq_norm]; exact T.away t ht
    near := fun t ht => by rw [← dist_eq_norm]; exact T.near t ht
    center := by rw [e, spin_logs h.tube_right hd, add_sub_assoc]; rfl
    start := by rw [funext T.principalSheetLog_start, e]; rfl
    finish := fun t ht => jump _
      (by rw [logs, sub_add_cancel]; exact T.log_exit t ht) (T.principalSheetLog_exit t ht)
  }

end IsDirectedWalk

open IsDirectedWalk in
theorem CauchyTransportEstimates.holds : CauchyTransportEstimates := by
  intro ι cl s N _ c i V p D _ x y m η H B hH _ tune h
  apply blueprint (K := K c i N B) hH tune
  filter_upwards [h] with a ha
  obtain ⟨hx,hy,hs,ht⟩ := ha
  exact ⟨_, _, safe (p a) ht.tube_left hx, safe (p a) ht.tube_right hy,
    localTransport_eq_torusTransport (p a) ht.tube_left ht.tube_right hx _,
    fetch p a hH hs, fetch p a hH ht⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.FourierFrames

end
end
