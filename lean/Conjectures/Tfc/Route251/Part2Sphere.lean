import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace TfcRoute251

open MeasureTheory Set
open scoped ENNReal Pointwise

noncomputable section

abbrev X2 := EuclideanSpace ℝ (Fin 2)
abbrev X3 := EuclideanSpace ℝ (Fin 3)
abbrev Y4 := EuclideanSpace ℝ (Fin 4)

def vFun (x : X3) : ℝ :=
  1 / (1 + ‖x‖ ^ 2 / 100)

def SFun (x : X3) : Y4 :=
  WithLp.toLp 2 ![vFun x * x 0 / 5, vFun x * x 1 / 5, vFun x * x 2 / 5, 2 * vFun x - 1]

def pole4 : Y4 :=
  WithLp.toLp 2 ![0, 0, 0, -1]

def μS3 : Measure Y4 :=
  Measure.map (fun z : Metric.sphere (0 : Y4) 1 => (z : Y4))
    (volume : Measure Y4).toSphere

lemma norm_sq_X2 (x : X2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma norm_sq_X3 (x : X3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

lemma norm_sq_Y4 (y : Y4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

lemma vFun_pos (x : X3) : 0 < vFun x := by
  unfold vFun; positivity

lemma vFun_le_one (x : X3) : vFun x ≤ 1 := by
  unfold vFun
  exact div_le_one_of_le₀ (by linarith [sq_nonneg ‖x‖]) (by positivity)

lemma vFun_den_pos (x : X3) : 0 < 1 + ‖x‖ ^ 2 / 100 := by positivity

lemma continuous_vFun : Continuous vFun := by
  unfold vFun
  exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 100))
    fun x => (vFun_den_pos x).ne'

lemma norm_sq_SFun (x : X3) : ‖SFun x‖ ^ 2 = 1 := by
  rw [norm_sq_Y4]
  simp only [SFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hnx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := (norm_sq_X3 x).symm
  have hd : 1 + ‖x‖ ^ 2 / 100 ≠ 0 := (vFun_den_pos x).ne'
  unfold vFun
  have h1 : (1 / (1 + ‖x‖ ^ 2 / 100) * x 0 / 5) ^ 2 +
      (1 / (1 + ‖x‖ ^ 2 / 100) * x 1 / 5) ^ 2 +
      (1 / (1 + ‖x‖ ^ 2 / 100) * x 2 / 5) ^ 2 =
      (1 / (1 + ‖x‖ ^ 2 / 100)) ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / 25 := by ring
  rw [h1, hnx]
  field_simp [hd]
  ring

lemma norm_SFun (x : X3) : ‖SFun x‖ = 1 := by
  have hsq : ‖SFun x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_SFun, one_pow]
  have hnn : 0 ≤ ‖SFun x‖ := norm_nonneg _
  nlinarith

lemma SFun_mem_sphere (x : X3) : SFun x ∈ Metric.sphere (0 : Y4) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_SFun]

lemma SFun_ne_pole (x : X3) : SFun x ≠ pole4 := by
  intro heq
  have h3 := congr_arg (fun y : Y4 => y 3) heq
  simp only [SFun, pole4, Matrix.cons_val] at h3
  linarith [vFun_pos x]

lemma dist_sq_SFun (x y : X3) :
    ‖SFun x - SFun y‖ ^ 2 = (4 / 100 : ℝ) * vFun x * vFun y * ‖x - y‖ ^ 2 := by
  rw [norm_sq_Y4, norm_sq_X3]
  simp only [PiLp.sub_apply, SFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hnx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := (norm_sq_X3 x).symm
  have hny : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = ‖y‖ ^ 2 := (norm_sq_X3 y).symm
  have hdx : 1 + ‖x‖ ^ 2 / 100 ≠ 0 := (vFun_den_pos x).ne'
  have hdy : 1 + ‖y‖ ^ 2 / 100 ≠ 0 := (vFun_den_pos y).ne'
  unfold vFun
  rw [← hnx] at hdx ⊢
  rw [← hny] at hdy ⊢
  field_simp [hdx, hdy]
  ring

lemma SFun_injective : Function.Injective SFun := by
  intro x y hxy
  have hdist := dist_sq_SFun x y
  rw [hxy, sub_self, norm_zero, zero_pow two_ne_zero] at hdist
  have hvx : 0 < vFun x := vFun_pos x
  have hvy : 0 < vFun y := vFun_pos y
  have hcoef : (4 / 100 : ℝ) * vFun x * vFun y ≠ 0 := by positivity
  have hnorm0 : ‖x - y‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp hdist.symm with hc | hn
    · exact absurd hc hcoef
    · exact hn
  have hxy0 : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hxy0)

lemma range_SFun : Set.range SFun = Metric.sphere (0 : Y4) 1 \ {pole4} := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨SFun_mem_sphere x, SFun_ne_pole x⟩
  · rintro ⟨hs_sph, hs_ne⟩
    have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs_sph
    have hns2 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 + s 3 ^ 2 = 1 := by
      rw [← norm_sq_Y4, hns, one_pow]
    have hs3_ne : s 3 ≠ -1 := by
      intro h3
      have h012 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 0 := by nlinarith
      have hs0 : s 0 = 0 := by nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
      have hs1 : s 1 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)]
      have hs2 : s 2 = 0 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
      apply hs_ne
      ext i
      fin_cases i
      · simpa [pole4] using hs0
      · simpa [pole4] using hs1
      · simpa [pole4] using hs2
      · simpa [pole4] using h3
    have h1ps3 : 0 < 1 + s 3 := by
      have hle : s 3 ^ 2 ≤ 1 := by nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
      have hge : -1 ≤ s 3 := by nlinarith
      have hgt : -1 < s 3 := lt_of_le_of_ne hge hs3_ne.symm
      linarith
    let x : X3 := WithLp.toLp 2 ![10 * s 0 / (1 + s 3), 10 * s 1 / (1 + s 3), 10 * s 2 / (1 + s 3)]
    refine ⟨x, ?_⟩
    have hnx2 : ‖x‖ ^ 2 = 100 * (1 - s 3 ^ 2) / (1 + s 3) ^ 2 := by
      rw [norm_sq_X3]
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have h012 : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 - s 3 ^ 2 := by linarith
      field_simp [h1ps3.ne']
      nlinarith
    have hvx : vFun x = (1 + s 3) / 2 := by
      unfold vFun
      rw [hnx2]
      have hden : 1 + 100 * (1 - s 3 ^ 2) / (1 + s 3) ^ 2 / 100 = 2 / (1 + s 3) := by
        field_simp [h1ps3.ne']; ring
      rw [hden]
      field_simp [h1ps3.ne']
    ext i
    fin_cases i
    · simp [SFun, x, hvx]; field_simp [h1ps3.ne']; ring
    · simp [SFun, x, hvx]; field_simp [h1ps3.ne']; ring
    · simp [SFun, x, hvx]; field_simp [h1ps3.ne']; ring
    · simp [SFun, hvx]; ring

lemma continuous_SFun : Continuous SFun := by
  have hpi : Continuous (fun x : X3 => ![vFun x * x 0 / 5, vFun x * x 1 / 5, vFun x * x 2 / 5, 2 * vFun x - 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (continuous_vFun.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).div_const 5
    · exact (continuous_vFun.mul (EuclideanSpace.proj (1 : Fin 3)).continuous).div_const 5
    · exact (continuous_vFun.mul (EuclideanSpace.proj (2 : Fin 3)).continuous).div_const 5
    · exact (continuous_const.mul continuous_vFun).sub continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp hpi

private def xOf (u : Y4) : X3 :=
  WithLp.toLp 2 ![u 0, u 1, u 2]

private def PsiFun (u : Y4) : Y4 :=
  u 3 • SFun (xOf u)

private def JMatPoly (a b c r v : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let dv0 := -v ^ 2 * a / 50
  let dv1 := -v ^ 2 * b / 50
  let dv2 := -v ^ 2 * c / 50
  Matrix.of
    ![![r / 5 * (dv0 * a + v), r / 5 * (dv1 * a), r / 5 * (dv2 * a), v * a / 5],
      ![r / 5 * (dv0 * b), r / 5 * (dv1 * b + v), r / 5 * (dv2 * b), v * b / 5],
      ![r / 5 * (dv0 * c), r / 5 * (dv1 * c), r / 5 * (dv2 * c + v), v * c / 5],
      ![2 * r * dv0, 2 * r * dv1, 2 * r * dv2, 2 * v - 1]]

private lemma det_JMatPoly (a b c r v : ℝ) :
    (JMatPoly a b c r v).det = (r ^ 3 * v ^ 3 / 125) * (v * (a ^ 2 + b ^ 2 + c ^ 2) / 50 + 2 * v - 1) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, JMatPoly]
  ring

private def JMat (u : Y4) : Matrix (Fin 4) (Fin 4) ℝ :=
  JMatPoly (u 0) (u 1) (u 2) (u 3) (vFun (xOf u))

private lemma det_JMat (u : Y4) : (JMat u).det = u 3 ^ 3 * vFun (xOf u) ^ 3 / 125 := by
  unfold JMat
  rw [det_JMatPoly]
  have hnx : ‖xOf u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [norm_sq_X3]; simp [xOf]
  have hv_eq : vFun (xOf u) = 1 / (1 + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 100) := by
    rw [vFun, hnx]
  have hden : 1 + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 100 ≠ 0 := by positivity
  have h1 : vFun (xOf u) * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) / 50 + 2 * vFun (xOf u) - 1 = 1 := by
    rw [hv_eq]
    field_simp [hden]
    ring
  rw [h1, mul_one]

private def JCLM (u : Y4) : Y4 →L[ℝ] Y4 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (JMat u))

private lemma det_JCLM (u : Y4) : (JCLM u).det = u 3 ^ 3 * vFun (xOf u) ^ 3 / 125 := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (JMat u)) = _
  rw [LinearMap.det_toLin]
  exact det_JMat u

private lemma hasFDerivAt_PsiFun (u : Y4) : HasFDerivAt PsiFun (JCLM u) u := by
  let p0 : Y4 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let p1 : Y4 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
  let p2 : Y4 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 4)
  let p3 : Y4 →L[ℝ] ℝ := EuclideanSpace.proj (3 : Fin 4)
  let a : ℝ := u 0; let b : ℝ := u 1; let c : ℝ := u 2; let r : ℝ := u 3
  let den : ℝ := 1 + (a ^ 2 + b ^ 2 + c ^ 2) / 100
  have hden_pos : 0 < den := by dsimp only [den]; positivity
  let v : ℝ := vFun (xOf u)
  have hv_eq : v = 1 / den := by simp [v, vFun, norm_sq_X3, xOf, den, a, b, c]
  let dv0 : ℝ := -v ^ 2 * a / 50
  let dv1 : ℝ := -v ^ 2 * b / 50
  let dv2 : ℝ := -v ^ 2 * c / 50
  have hp0 : HasFDerivAt (fun w : Y4 => w 0) p0 u := p0.hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Y4 => w 1) p1 u := p1.hasFDerivAt
  have hp2 : HasFDerivAt (fun w : Y4 => w 2) p2 u := p2.hasFDerivAt
  have hp3 : HasFDerivAt (fun w : Y4 => w 3) p3 u := p3.hasFDerivAt
  have hv_fderiv : HasFDerivAt (fun w : Y4 => vFun (xOf w))
      (dv0 • p0 + dv1 • p1 + dv2 • p2) u := by
    have hfun : (fun w : Y4 => vFun (xOf w)) = fun w => (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (1 / 100 : ℝ))⁻¹ := by
      ext w; simp [vFun, norm_sq_X3, xOf, div_eq_mul_inv]
    rw [hfun]
    have hq0 : HasFDerivAt (fun w : Y4 => w 0 ^ 2) ((2 * a) • p0) u := by
      have h := hp0.pow 2
      convert h using 1; ext h'; simp [a]
    have hq1 : HasFDerivAt (fun w : Y4 => w 1 ^ 2) ((2 * b) • p1) u := by
      have h := hp1.pow 2
      convert h using 1; ext h'; simp [b]
    have hq2 : HasFDerivAt (fun w : Y4 => w 2 ^ 2) ((2 * c) • p2) u := by
      have h := hp2.pow 2
      convert h using 1; ext h'; simp [c]
    have hd : HasFDerivAt (fun w : Y4 => 1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (1 / 100 : ℝ))
        ((1 / 100 : ℝ) • ((2 * a) • p0 + (2 * b) • p1 + (2 * c) • p2)) u := by
      have hsum : HasFDerivAt (fun w : Y4 => w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2)
          ((2 * a) • p0 + (2 * b) • p1 + (2 * c) • p2) u := (hq0.add hq1).add hq2
      have hmul : HasFDerivAt (fun w : Y4 => (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (1 / 100 : ℝ))
          ((1 / 100 : ℝ) • ((2 * a) • p0 + (2 * b) • p1 + (2 * c) • p2)) u := by
        simpa [mul_comm] using hsum.mul_const (1 / 100 : ℝ)
      have hadd := (hasFDerivAt_const (1 : ℝ) u).add hmul
      convert hadd using 1; ext h'; simp
    have hden_eq : 1 + (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (1 / 100 : ℝ) = den := by
      dsimp only [den, a, b, c]; ring
    have hinv : HasFDerivAt (fun w : Y4 => (1 + (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) * (1 / 100 : ℝ))⁻¹)
        ((-(den ^ 2)⁻¹) • ((1 / 100 : ℝ) • ((2 * a) • p0 + (2 * b) • p1 + (2 * c) • p2))) u := by
      have h0 := (hasDerivAt_inv (by rw [hden_eq]; exact hden_pos.ne')).comp_hasFDerivAt u hd
      simpa only [Function.comp_def, hden_eq] using h0
    convert hinv using 1
    ext h'
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, dv0, dv1, dv2, hv_eq]
    field_simp [hden_pos.ne']
    ring
  have h0 : HasFDerivAt (fun w : Y4 => PsiFun w 0)
      (JMat u 0 0 • p0 + JMat u 0 1 • p1 + JMat u 0 2 • p2 + JMat u 0 3 • p3) u := by
    have hfn : (fun w : Y4 => PsiFun w 0) = fun w => w 3 * ((vFun (xOf w) * w 0) * (1 / 5 : ℝ)) := by
      ext w; simp [PsiFun, SFun, xOf, div_eq_mul_inv]
    rw [hfn]
    have h := hp3.mul ((hv_fderiv.mul hp0).mul_const (1 / 5 : ℝ))
    convert h using 1
    ext h'
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.mul_apply, JMat, JMatPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, p0, p1, p2, p3, a, b, c, r, v, dv0, dv1, dv2]
    ring
  have h1 : HasFDerivAt (fun w : Y4 => PsiFun w 1)
      (JMat u 1 0 • p0 + JMat u 1 1 • p1 + JMat u 1 2 • p2 + JMat u 1 3 • p3) u := by
    have hfn : (fun w : Y4 => PsiFun w 1) = fun w => w 3 * ((vFun (xOf w) * w 1) * (1 / 5 : ℝ)) := by
      ext w; simp [PsiFun, SFun, xOf, div_eq_mul_inv]
    rw [hfn]
    have h := hp3.mul ((hv_fderiv.mul hp1).mul_const (1 / 5 : ℝ))
    convert h using 1
    ext h'
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.mul_apply, JMat, JMatPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, p0, p1, p2, p3, a, b, c, r, v, dv0, dv1, dv2]
    ring
  have h2 : HasFDerivAt (fun w : Y4 => PsiFun w 2)
      (JMat u 2 0 • p0 + JMat u 2 1 • p1 + JMat u 2 2 • p2 + JMat u 2 3 • p3) u := by
    have hfn : (fun w : Y4 => PsiFun w 2) = fun w => w 3 * ((vFun (xOf w) * w 2) * (1 / 5 : ℝ)) := by
      ext w; simp [PsiFun, SFun, xOf, div_eq_mul_inv]
    rw [hfn]
    have h := hp3.mul ((hv_fderiv.mul hp2).mul_const (1 / 5 : ℝ))
    convert h using 1
    ext h'
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      Pi.mul_apply, JMat, JMatPoly, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, p0, p1, p2, p3, a, b, c, r, v, dv0, dv1, dv2]
    ring
  have h3 : HasFDerivAt (fun w : Y4 => PsiFun w 3)
      (JMat u 3 0 • p0 + JMat u 3 1 • p1 + JMat u 3 2 • p2 + JMat u 3 3 • p3) u := by
    have hfn : (fun w : Y4 => PsiFun w 3) = fun w => w 3 * (2 * vFun (xOf w) - 1) := by
      ext w; simp [PsiFun, SFun, xOf]
    rw [hfn]
    have h := hp3.mul ((hv_fderiv.const_mul 2).sub (hasFDerivAt_const (1 : ℝ) u))
    convert h using 1
    ext h'
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, smul_eq_mul,
      Pi.sub_apply, Pi.mul_apply, JMat, JMatPoly, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, p0, p1, p2, p3, a, b, c, r, v, dv0, dv1, dv2]
    ring
  have hcomp_deriv : ∀ i : Fin 4,
      HasFDerivAt (fun w : Y4 => PsiFun w i)
        (JMat u i 0 • p0 + JMat u i 1 • p1 + JMat u i 2 • p2 + JMat u i 3 • p3) u := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hpi := hasFDerivAt_pi.mpr hcomp_deriv
  let toY : (Fin 4 → ℝ) →L[ℝ] Y4 := (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt PsiFun
      (toY.comp (ContinuousLinearMap.pi fun i =>
        JMat u i 0 • p0 + JMat u i 1 • p1 + JMat u i 2 • p2 + JMat u i 3 • p3)) u := by
    have h := toY.hasFDerivAt.comp u hpi
    have hfn : toY ∘ (fun w i => PsiFun w i) = PsiFun := by
      ext w i; rfl
    rwa [hfn] at h
  convert hcomp using 1
  ext h' i
  have hlin : (JCLM u h') i = ∑ j : Fin 4, JMat u i j * h' j := by
    dsimp only [JCLM]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (JMat u) h') i = _
    rw [Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr, Pi.single_apply]
  rw [hlin, Fin.sum_univ_four]
  simp only [toY, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, p0, p1, p2, p3]
  rfl

private def splitEquiv : Y4 ≃ᵐ ℝ × X3 :=
  (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

private lemma splitEquiv_measurePreserving :
    MeasurePreserving splitEquiv (volume : Measure Y4) ((volume : Measure ℝ).prod (volume : Measure X3)) := by
  unfold splitEquiv
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))

private lemma splitEquiv_apply (u : Y4) : splitEquiv u = (u 3, xOf u) := by
  ext
  · rfl
  · rename_i i
    fin_cases i <;> rfl

private lemma splitEquiv_symm_apply_3 (r : ℝ) (x : X3) : (splitEquiv.symm (r, x)) 3 = r := by
  have h := splitEquiv_apply (splitEquiv.symm (r, x))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).1.symm

private lemma xOf_splitEquiv_symm (r : ℝ) (x : X3) : xOf (splitEquiv.symm (r, x)) = x := by
  have h := splitEquiv_apply (splitEquiv.symm (r, x))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).2.symm

lemma μS3_apply_eq (A : Set Y4) (hA : MeasurableSet A) :
    μS3 A = 4 * (volume : Measure Y4) (Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere (0 : Y4) 1)) := by
  dsimp only [μS3]
  rw [Measure.map_apply measurable_subtype_coe hA,
      Measure.toSphere_apply' volume (measurable_subtype_coe hA),
      finrank_euclideanSpace_fin]
  have hset : (Subtype.val : Metric.sphere (0 : Y4) 1 → Y4) ''
      ((Subtype.val : Metric.sphere (0 : Y4) 1 → Y4) ⁻¹' A) =
      A ∩ Metric.sphere (0 : Y4) 1 := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists,
      exists_and_right, exists_eq_right]
    tauto
  rw [hset]
  norm_cast

lemma μS3_pole : μS3 {pole4} = 0 := by
  rw [μS3_apply_eq _ (measurableSet_singleton pole4)]
  have hsub : Set.Ioo (0 : ℝ) 1 • (({pole4} : Set Y4) ∩ Metric.sphere (0 : Y4) 1) ⊆
      (Submodule.span ℝ ({pole4} : Set Y4) : Set Y4) := by
    rintro y ⟨r, _, z, ⟨hz, _⟩, rfl⟩
    simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton pole4))
  have hne_top : Submodule.span ℝ ({pole4} : Set Y4) ≠ ⊤ := by
    intro htop
    have hdim1 : Module.finrank ℝ (Submodule.span ℝ ({pole4} : Set Y4)) ≤ 1 := by
      simpa using finrank_span_le_card ({pole4} : Set Y4)
    have hdim4 : Module.finrank ℝ (Submodule.span ℝ ({pole4} : Set Y4)) = 4 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  rw [measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top), mul_zero]

lemma μS3_univ : μS3 Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
  dsimp only [μS3]
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
      Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  have hgam : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
    have h3 : ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [h3, Real.Gamma_nat_eq_factorial]; norm_num
  have hpi4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
    have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [h2]
  rw [hgam, hpi4]
  have h4 : ((4 : ℕ) : ENNReal) = ENNReal.ofReal 4 := by norm_num
  rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1; ring

instance : IsFiniteMeasure μS3 :=
  ⟨by rw [μS3_univ]; exact ENNReal.ofReal_lt_top⟩

lemma map_SFun_eq_μS3 :
    Measure.map SFun (volume.withDensity (fun x => ENNReal.ofReal (vFun x ^ 3 / 125))) = μS3 := by
  refine Measure.ext fun A hA => ?_
  have hS_meas : Measurable SFun := continuous_SFun.measurable
  rw [Measure.map_apply hS_meas hA]
  let E : Set X3 := SFun ⁻¹' A
  have hE : MeasurableSet E := hS_meas hA
  have hμA : μS3 A = 4 * (volume : Measure Y4) (Set.Ioo (0 : ℝ) 1 • (A ∩ (Metric.sphere (0 : Y4) 1 \ {pole4}))) := by
    have hdiff : μS3 A = μS3 (A \ {pole4}) := (measure_sdiff_null μS3_pole).symm
    rw [hdiff, μS3_apply_eq _ (hA.diff (measurableSet_singleton pole4))]
    have hset : (A \ {pole4}) ∩ Metric.sphere (0 : Y4) 1 = A ∩ (Metric.sphere (0 : Y4) 1 \ {pole4}) := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff]; tauto
    rw [hset]
  let U : Set Y4 := splitEquiv.symm '' (Set.Ioo (0 : ℝ) 1 ×ˢ E)
  have hU_meas : MeasurableSet U :=
    splitEquiv.symm.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo.prod hE)
  have hPsi_img : PsiFun '' U = Set.Ioo (0 : ℝ) 1 • (A ∩ (Metric.sphere (0 : Y4) 1 \ {pole4})) := by
    ext y
    constructor
    · rintro ⟨u, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
      refine ⟨r, hr, SFun x, ⟨hx, SFun_mem_sphere x, SFun_ne_pole x⟩, ?_⟩
      simp only [PsiFun, splitEquiv_symm_apply_3, xOf_splitEquiv_symm]
    · rintro ⟨r, hr, s, ⟨hsA, hs_sph, hs_ne⟩, rfl⟩
      have hs_ran : s ∈ Set.range SFun := by rw [range_SFun]; exact ⟨hs_sph, hs_ne⟩
      rcases hs_ran with ⟨x, rfl⟩
      refine ⟨splitEquiv.symm (r, x), ⟨⟨r, x⟩, ⟨hr, hsA⟩, rfl⟩, ?_⟩
      simp only [PsiFun, splitEquiv_symm_apply_3, xOf_splitEquiv_symm]
  have hPsi_inj : Set.InjOn PsiFun U := by
    rintro u₁ ⟨⟨r₁, x₁⟩, ⟨hr₁, _⟩, rfl⟩ u₂ ⟨⟨r₂, x₂⟩, ⟨hr₂, _⟩, rfl⟩ heq
    simp only [PsiFun, splitEquiv_symm_apply_3, xOf_splitEquiv_symm] at heq
    have hnorm : ‖r₁ • SFun x₁‖ = ‖r₂ • SFun x₂‖ := congr_arg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.1.le, Real.norm_of_nonneg hr₂.1.le,
        norm_SFun, norm_SFun, mul_one, mul_one] at hnorm
    subst hnorm
    have hSxy : SFun x₁ = SFun x₂ := smul_right_injective Y4 hr₁.1.ne' heq
    have hx : x₁ = x₂ := SFun_injective hSxy
    subst hx; rfl
  have hvol_eq : (volume : Measure Y4) (PsiFun '' U) =
      ∫⁻ u in U, ENNReal.ofReal (u 3 ^ 3 * vFun (xOf u) ^ 3 / 125) ∂volume := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure Y4) hU_meas
      (fun u _ => (hasFDerivAt_PsiFun u).hasFDerivWithinAt) hPsi_inj (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at h
    rw [h]
    refine setLIntegral_congr_fun hU_meas fun u hu => ?_
    rcases hu with ⟨⟨r, x⟩, ⟨hr, _⟩, rfl⟩
    rw [det_JCLM, splitEquiv_symm_apply_3, xOf_splitEquiv_symm]
    have hpos : 0 ≤ r ^ 3 * vFun x ^ 3 / 125 := by
      have hr0 : 0 < r := hr.1
      have hv0 := vFun_pos x; positivity
    rw [abs_of_nonneg hpos]
  have hlint_prod : ∫⁻ u in U, ENNReal.ofReal (u 3 ^ 3 * vFun (xOf u) ^ 3 / 125) ∂volume =
      ENNReal.ofReal (1 / 4) * (volume.withDensity (fun x => ENNReal.ofReal (vFun x ^ 3 / 125))) E := by
    have hmp := splitEquiv_measurePreserving.symm
    have hpre_U : splitEquiv.symm ⁻¹' U = Set.Ioo (0 : ℝ) 1 ×ˢ E :=
      Set.preimage_image_eq _ splitEquiv.symm.injective
    have h1 : ∫⁻ u in U, ENNReal.ofReal (u 3 ^ 3 * vFun (xOf u) ^ 3 / 125) ∂volume =
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ E, ENNReal.ofReal (p.1 ^ 3 * vFun p.2 ^ 3 / 125) ∂(volume.prod volume) := by
      rw [← hmp.setLIntegral_comp_preimage_emb splitEquiv.symm.measurableEmbedding
          (fun u => ENNReal.ofReal (u 3 ^ 3 * vFun (xOf u) ^ 3 / 125)) U, hpre_U]
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod hE) ?_
      rintro ⟨r, x⟩ _
      simp only [Function.comp_apply, splitEquiv_symm_apply_3, xOf_splitEquiv_symm]
    rw [h1, ← Measure.prod_restrict]
    have hmeas_f : Measurable (fun p : ℝ × X3 => ENNReal.ofReal (p.1 ^ 3 * vFun p.2 ^ 3 / 125)) :=
      ENNReal.measurable_ofReal.comp
        ((((continuous_fst.pow 3).mul ((continuous_vFun.comp continuous_snd).pow 3)).div_const 125).measurable)
    rw [lintegral_prod _ hmeas_f.aemeasurable]
    have hsplit : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ x in E, ENNReal.ofReal (r ^ 3 * vFun x ^ 3 / 125) ∂volume =
          ENNReal.ofReal (r ^ 3) * ∫⁻ x in E, ENNReal.ofReal (vFun x ^ 3 / 125) ∂volume := by
      intro r hr
      have hfn : ∀ x, ENNReal.ofReal (r ^ 3 * vFun x ^ 3 / 125) =
          ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (vFun x ^ 3 / 125) := fun x => by
        have hr0 : 0 < r := hr.1
        rw [mul_div_assoc, ENNReal.ofReal_mul (by positivity)]
      simp_rw [hfn]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable)
    have hm_r3 : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3)) :=
      ENNReal.measurable_ofReal.comp (continuous_pow 3).measurable
    rw [setLIntegral_congr_fun measurableSet_Ioo hsplit, lintegral_mul_const _ hm_r3, withDensity_apply _ hE]
    congr 1
    have hr3_int : IntegrableOn (fun r : ℝ => r ^ 3) (Set.Ioo 0 1) volume :=
      (continuous_pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hr3_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] fun r : ℝ => r ^ 3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hr3_int hr3_nn,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hval : ∫ r in (0 : ℝ)..1, r ^ 3 = 1 / 4 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 4 / 4) (r ^ 3) r := by
        intro r _; convert (hasDerivAt_pow 4 r).div_const 4 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 3).intervalIntegrable (μ := volume) 0 1)]
      norm_num
    rw [hval]
  rw [hμA, ← hPsi_img, hvol_eq, hlint_prod, ← mul_assoc]
  have h4 : (4 : ENNReal) * ENNReal.ofReal (1 / 4) = 1 := by
    have : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
    rw [this, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  rw [h4, one_mul]

lemma V2F3_potential_eq {f : Y4 → ℝ} (hf : Measurable f) (x : X3) :
    ∫ y : X3, (vFun y ^ 2 * f (SFun y) / 5) / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) =
      vFun x * ∫ s : Y4, f s / (2 * Real.pi ^ 2 * ‖SFun x - s‖ ^ 2) ∂μS3 := by
  have hdens_meas : Measurable (fun y : X3 => ENNReal.ofReal (vFun y ^ 3 / 125)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable
  have hdens_lt : ∀ᵐ y ∂(volume : Measure X3), ENNReal.ofReal (vFun y ^ 3 / 125) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [← map_SFun_eq_μS3]
  have hg_meas : Measurable (fun s : Y4 => f s / (2 * Real.pi ^ 2 * ‖SFun x - s‖ ^ 2)) :=
    hf.div (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable)
  rw [integral_map continuous_SFun.measurable.aemeasurable hg_meas.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
      ← integral_const_mul]
  congr 1; ext y
  have hdens_nn : 0 ≤ vFun y ^ 3 / 125 := by have := vFun_pos y; positivity
  rw [ENNReal.toReal_ofReal hdens_nn, smul_eq_mul, dist_sq_SFun x y]
  by_cases hxy : ‖x - y‖ = 0
  · simp [hxy]
  · have hvx : vFun x ≠ 0 := (vFun_pos x).ne'
    have hvy : vFun y ≠ 0 := (vFun_pos y).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hvx, hvy, hpi, hxy]
    ring

lemma V2F3_energy_eq {f W : Y4 → ℝ} (hf : Measurable f) (hW : Measurable W) :
    ∫ x : X3, (vFun x * W (SFun x)) * (vFun x ^ 2 * f (SFun x) / 5) =
      25 * ∫ s : Y4, W s * f s ∂μS3 := by
  have hdens_meas : Measurable (fun y : X3 => ENNReal.ofReal (vFun y ^ 3 / 125)) :=
    ENNReal.measurable_ofReal.comp ((continuous_vFun.pow 3).div_const 125).measurable
  have hdens_lt : ∀ᵐ y ∂(volume : Measure X3), ENNReal.ofReal (vFun y ^ 3 / 125) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hWf : Measurable (fun s : Y4 => W s * f s) := hW.mul hf
  rw [← map_SFun_eq_μS3,
      integral_map continuous_SFun.measurable.aemeasurable hWf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
      ← integral_const_mul]
  congr 1; ext x
  have hdens_nn : 0 ≤ vFun x ^ 3 / 125 := by have := vFun_pos x; positivity
  rw [ENNReal.toReal_ofReal hdens_nn, smul_eq_mul]
  ring

section Rot03

def rot03LM (c s : ℝ) : Y4 →ₗ[ℝ] Y4 where
  toFun y := WithLp.toLp 2 ![c * y 0 + s * y 3, y 1, y 2, -s * y 0 + c * y 3]
  map_add' y z := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a y := by ext i; fin_cases i <;> simp <;> ring

def rot03 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : Y4 ≃ₗᵢ[ℝ] Y4 where
  toLinearEquiv :=
    LinearEquiv.ofLinear (rot03LM c s) (rot03LM c (-s))
      (by
        ext y i
        fin_cases i
        · simp [rot03LM]; linear_combination y 0 * hcs
        · simp [rot03LM]
        · simp [rot03LM]
        · simp [rot03LM]; linear_combination y 3 * hcs)
      (by
        ext y i
        fin_cases i
        · simp [rot03LM]; linear_combination y 0 * hcs
        · simp [rot03LM]
        · simp [rot03LM]
        · simp [rot03LM]; linear_combination y 3 * hcs)
  norm_map' y := by
    change ‖rot03LM c s y‖ = ‖y‖
    have hsq : ‖rot03LM c s y‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_Y4, norm_sq_Y4]
      simp only [rot03LM, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (y 0 ^ 2 + y 3 ^ 2) * hcs
    nlinarith [norm_nonneg (rot03LM c s y), norm_nonneg y]

lemma rot03_apply (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (y : Y4) :
    rot03 c s hcs y = WithLp.toLp 2 ![c * y 0 + s * y 3, y 1, y 2, -s * y 0 + c * y 3] := rfl

lemma rot03_measurePreserving_μS3 (c s : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (rot03 c s hcs) μS3 μS3 := by
  let R := rot03 c s hcs
  have hmeas : Measurable R := R.continuous.measurable
  refine ⟨hmeas, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hmeas hA, μS3_apply_eq _ (hmeas hA), μS3_apply_eq _ hA]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 • ((R ⁻¹' A) ∩ Metric.sphere (0 : Y4) 1) =
      R ⁻¹' (Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere (0 : Y4) 1)) := by
    ext y
    constructor
    · rintro ⟨r, hr, z, ⟨hzA, hzS⟩, rfl⟩
      refine ⟨r, hr, R z, ⟨hzA, ?_⟩, (map_smul R r z).symm⟩
      simpa [Metric.mem_sphere, dist_zero_right] using hzS
    · rintro ⟨r, hr, w, ⟨hwA, hwS⟩, hRy⟩
      refine ⟨r, hr, R.symm w, ⟨?_, ?_⟩, ?_⟩
      · simpa [Set.mem_preimage] using hwA
      · simpa [Metric.mem_sphere, dist_zero_right] using hwS
      · apply R.injective
        rw [map_smul, LinearIsometryEquiv.apply_symm_apply]
        exact hRy
  rw [hpre]
  have hmp : MeasurePreserving R.toHomeomorph.toMeasurableEquiv (volume : Measure Y4) (volume : Measure Y4) :=
    R.measurePreserving
  exact hmp.measure_preimage_equiv _

end Rot03

section Polar2D

private def polar2 (p : X2) : X2 :=
  WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1)]

private def JMat2 (p : X2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![Real.cos (p 1), -p 0 * Real.sin (p 1)],
      ![Real.sin (p 1), p 0 * Real.cos (p 1)]]

private lemma det_JMat2 (p : X2) : (JMat2 p).det = p 0 := by
  rw [Matrix.det_fin_two]
  simp only [JMat2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination p 0 * Real.cos_sq_add_sin_sq (p 1)

private def JCLM2 (p : X2) : X2 →L[ℝ] X2 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMat2 p))

private lemma det_JCLM2 (p : X2) : (JCLM2 p).det = p 0 := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMat2 p)) = _
  rw [LinearMap.det_toLin]
  exact det_JMat2 p

private lemma hasFDerivAt_polar2 (p : X2) : HasFDerivAt polar2 (JCLM2 p) p := by
  let q0 : X2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let q1 : X2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hq0 : HasFDerivAt (fun w : X2 => w 0) q0 p := q0.hasFDerivAt
  have hq1 : HasFDerivAt (fun w : X2 => w 1) q1 p := q1.hasFDerivAt
  have hcos : HasFDerivAt (fun w : X2 => Real.cos (w 1)) ((-Real.sin (p 1)) • q1) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hq1
  have hsin : HasFDerivAt (fun w : X2 => Real.sin (w 1)) ((Real.cos (p 1)) • q1) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hq1
  have h0 : HasFDerivAt (fun w : X2 => polar2 w 0) (JMat2 p 0 0 • q0 + JMat2 p 0 1 • q1) p := by
    have hfn : (fun w : X2 => polar2 w 0) = fun w => w 0 * Real.cos (w 1) := by ext w; rfl
    rw [hfn]
    convert hq0.mul hcos using 1
    ext h'; simp [JMat2, q0, q1]; ring
  have h1 : HasFDerivAt (fun w : X2 => polar2 w 1) (JMat2 p 1 0 • q0 + JMat2 p 1 1 • q1) p := by
    have hfn : (fun w : X2 => polar2 w 1) = fun w => w 0 * Real.sin (w 1) := by ext w; rfl
    rw [hfn]
    convert hq0.mul hsin using 1
    ext h'; simp [JMat2, q0, q1]; ring
  have hcomp_deriv : ∀ i : Fin 2,
      HasFDerivAt (fun w : X2 => polar2 w i) (JMat2 p i 0 • q0 + JMat2 p i 1 • q1) p := by
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hpi := hasFDerivAt_pi.mpr hcomp_deriv
  let toX2 : (Fin 2 → ℝ) →L[ℝ] X2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt polar2
      (toX2.comp (ContinuousLinearMap.pi fun i => JMat2 p i 0 • q0 + JMat2 p i 1 • q1)) p := by
    have h := toX2.hasFDerivAt.comp p hpi
    have hfn : toX2 ∘ (fun w i => polar2 w i) = polar2 := by ext w i; rfl
    rwa [hfn] at h
  convert hcomp using 1
  ext h' i
  have hlin : (JCLM2 p h') i = ∑ j : Fin 2, JMat2 p i j * h' j := by
    dsimp only [JCLM2]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMat2 p) h') i = _
    rw [Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr]
    fin_cases i <;> simp
  rw [hlin, Fin.sum_univ_two]
  simp only [toX2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, add_apply, smul_apply, smul_eq_mul, q0, q1]
  fin_cases i <;> rfl

private def splitX2 : X2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.finTwoArrow)

private lemma splitX2_measurePreserving :
    MeasurePreserving splitX2 (volume : Measure X2) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  unfold splitX2
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans ?_
  exact volume_preserving_finTwoArrow ℝ

private lemma splitX2_symm_apply (a b : ℝ) :
    splitX2.symm (a, b) = WithLp.toLp 2 ![a, b] := by
  ext i; fin_cases i <;> rfl

lemma lintegral_X2_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w : X2, f ‖w‖ ∂volume =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ * f ρ ∂volume := by
  let U : Set X2 := splitX2.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))
  have hU_meas : MeasurableSet U :=
    splitX2.symm.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioi.prod measurableSet_Ioo)
  have hImg : polar2 '' U = {w : X2 | ¬ (w 1 = 0 ∧ 0 ≤ w 0)} := by
    ext w
    constructor
    · rintro ⟨p, ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩, rfl⟩
      have hr_pos : 0 < r := hr
      simp only [Set.mem_setOf_eq, polar2, splitX2_symm_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rintro ⟨hsin0, hcos_nn⟩
      have hsin : Real.sin θ = 0 := by
        rcases mul_eq_zero.mp hsin0 with hr0 | hs0
        · linarith
        · exact hs0
      have hθpi : θ = Real.pi := by
        rcases Real.sin_eq_zero_iff.mp hsin with ⟨k, hk⟩
        have h1 : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ.1]
        have h2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hθ.2]
        have hk1 : k = 1 := by
          have : (0 : ℤ) < k := Int.cast_pos.mp h1
          have : k < (2 : ℤ) := by exact_mod_cast h2
          omega
        subst hk1; simpa using hk.symm
      rw [hθpi, Real.cos_pi] at hcos_nn
      linarith
    · intro hw
      simp only [Set.mem_setOf_eq] at hw
      have hnw_pos : 0 < ‖w‖ := by
        by_contra h
        have h0 : ‖w‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg w)
        have hw0 : w = 0 := norm_eq_zero.mp h0
        apply hw; subst hw0; simp
      have hsq : w 0 ^ 2 + w 1 ^ 2 = ‖w‖ ^ 2 := (norm_sq_X2 w).symm
      have hcos_mem : w 0 / ‖w‖ ∈ Set.Icc (-1 : ℝ) 1 := by
        have hle : |w 0| ≤ ‖w‖ := by
          have : w 0 ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [sq_nonneg (w 1)]
          nlinarith [abs_nonneg (w 0), sq_abs (w 0), hnw_pos]
        rw [abs_le] at hle
        exact ⟨by rw [le_div_iff₀ hnw_pos]; linarith, by rw [div_le_iff₀ hnw_pos]; linarith⟩
      let α := Real.arccos (w 0 / ‖w‖)
      have hα_mem : α ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      have hcosα : Real.cos α = w 0 / ‖w‖ := Real.cos_arccos hcos_mem.1 hcos_mem.2
      have hsinα : Real.sin α = |w 1| / ‖w‖ := by
        rw [Real.sin_arccos]
        have h1 : 1 - (w 0 / ‖w‖) ^ 2 = (|w 1| / ‖w‖) ^ 2 := by
          rw [div_pow, div_pow, sq_abs]; field_simp [hnw_pos.ne']; linarith
        rw [h1, Real.sqrt_sq (by positivity)]
      by_cases hw1 : 0 ≤ w 1
      · refine ⟨splitX2.symm (‖w‖, α), ⟨⟨‖w‖, α⟩, ⟨hnw_pos, ?_, ?_⟩, rfl⟩, ?_⟩
        · by_contra hα0
          have h0 : α = 0 := le_antisymm (not_lt.mp hα0) hα_mem.1
          rw [h0, Real.cos_zero] at hcosα
          rw [h0, Real.sin_zero] at hsinα
          have hw10 : w 1 = 0 := by
            have : |w 1| = 0 := (div_eq_zero_iff.mp hsinα.symm).resolve_right hnw_pos.ne'
            exact abs_eq_zero.mp this
          have hw0p : 0 ≤ w 0 := by
            have : w 0 = ‖w‖ := by have := (div_eq_iff hnw_pos.ne').mp hcosα.symm; linarith
            linarith
          exact hw ⟨hw10, hw0p⟩
        · linarith [hα_mem.2, Real.pi_pos]
        · ext i; fin_cases i
          · simp [polar2, splitX2_symm_apply, hcosα]; field_simp [hnw_pos.ne']
          · simp [polar2, splitX2_symm_apply, hsinα, abs_of_nonneg hw1]; field_simp [hnw_pos.ne']
      · push Not at hw1
        let θ := 2 * Real.pi - α
        have hα_pos : 0 < α := by
          by_contra hα0
          have h0 : α = 0 := le_antisymm (not_lt.mp hα0) hα_mem.1
          rw [h0, Real.sin_zero] at hsinα
          have : |w 1| = 0 := (div_eq_zero_iff.mp hsinα.symm).resolve_right hnw_pos.ne'
          have : w 1 = 0 := abs_eq_zero.mp this
          linarith
        refine ⟨splitX2.symm (‖w‖, θ), ⟨⟨‖w‖, θ⟩, ⟨hnw_pos, by linarith [hα_mem.2, Real.pi_pos], by linarith⟩, rfl⟩, ?_⟩
        ext i; fin_cases i
        · simp [polar2, splitX2_symm_apply, θ, Real.cos_two_pi_sub, hcosα]; field_simp [hnw_pos.ne']
        · simp [polar2, splitX2_symm_apply, θ, Real.sin_two_pi_sub, hsinα, abs_of_neg hw1]; field_simp [hnw_pos.ne']
  have hInj : Set.InjOn polar2 U := by
    rintro p₁ ⟨⟨r₁, θ₁⟩, ⟨hr₁, hθ₁⟩, rfl⟩ p₂ ⟨⟨r₂, θ₂⟩, ⟨hr₂, hθ₂⟩, rfl⟩ heq
    have hr₁_pos : 0 < r₁ := hr₁
    have hr₂_pos : 0 < r₂ := hr₂
    have hnorm : ‖polar2 (splitX2.symm (r₁, θ₁))‖ ^ 2 = ‖polar2 (splitX2.symm (r₂, θ₂))‖ ^ 2 := by
      rw [heq]
    have hnr : ∀ r θ : ℝ, ‖polar2 (splitX2.symm (r, θ))‖ ^ 2 = r ^ 2 := fun r θ => by
      rw [norm_sq_X2]; simp only [polar2, splitX2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    rw [hnr, hnr] at hnorm
    have hr_eq : r₁ = r₂ := by nlinarith
    subst hr_eq
    have h0 := congr_arg (fun w : X2 => w 0) heq
    have h1 := congr_arg (fun w : X2 => w 1) heq
    simp only [polar2, splitX2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcos : Real.cos θ₁ = Real.cos θ₂ := mul_left_cancel₀ hr₁_pos.ne' h0
    have hsin : Real.sin θ₁ = Real.sin θ₂ := mul_left_cancel₀ hr₁_pos.ne' h1
    have hsub : Real.cos (θ₁ - θ₂) = 1 := by
      rw [Real.cos_sub, hcos, hsin, ← pow_two, ← pow_two]; exact Real.cos_sq_add_sin_sq θ₂
    have hsin_sub : Real.sin (θ₁ - θ₂) = 0 := by
      rw [Real.sin_sub, hcos, hsin]; ring
    rcases Real.sin_eq_zero_iff.mp hsin_sub with ⟨k, hk⟩
    have hk_lt : (k : ℝ) < 2 := by nlinarith [Real.pi_pos, hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hk_gt : (-2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos, hθ₁.1, hθ₁.2, hθ₂.1, hθ₂.2]
    have hk_int : k = -1 ∨ k = 0 ∨ k = 1 := by
      have h1 : k < (2 : ℤ) := by exact_mod_cast hk_lt
      have h2 : (-2 : ℤ) < k := by exact_mod_cast hk_gt
      omega
    have hθ_eq : θ₁ = θ₂ := by
      rcases hk_int with rfl | rfl | rfl
      · rw [← hk] at hsub; simp [Real.cos_neg, Real.cos_pi] at hsub; norm_num at hsub
      · simp at hk; linarith
      · rw [← hk] at hsub; simp [Real.cos_pi] at hsub; norm_num at hsub
    subst hθ_eq; rfl
  have hcompl_null : (volume : Measure X2) (polar2 '' U)ᶜ = 0 := by
    rw [hImg]
    let K1 : Submodule ℝ X2 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 2) : X2 →L[ℝ] ℝ).toLinearMap
    have hsub : {w : X2 | ¬ (w 1 = 0 ∧ 0 ≤ w 0)}ᶜ ⊆ (K1 : Set X2) := by
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_not] at hw
      exact hw.1
    have hne_top : K1 ≠ ⊤ := by
      intro htop
      have hmem : (WithLp.toLp 2 ![0, 1] : X2) ∈ K1 := by rw [htop]; trivial
      change (WithLp.toLp 2 ![(0 : ℝ), 1] : X2) 1 = 0 at hmem
      simp at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top)
  have hAE : (volume : Measure X2).restrict (polar2 '' U) = (volume : Measure X2) :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hcompl_null)
  rw [← hAE]
  have hcov := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure X2) hU_meas
    (fun p _ => (hasFDerivAt_polar2 p).hasFDerivWithinAt) hInj (fun w => f ‖w‖)
  rw [hcov]
  have hmp := splitX2_measurePreserving.symm
  have hpre_U : splitX2.symm ⁻¹' U = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi) :=
    Set.preimage_image_eq _ splitX2.symm.injective
  rw [← hmp.setLIntegral_comp_preimage_emb splitX2.symm.measurableEmbedding _ U, hpre_U]
  have hcongr : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi),
      (fun u => ENNReal.ofReal |(JCLM2 u).det| * f ‖polar2 u‖) (splitX2.symm p) =
        ENNReal.ofReal p.1 * f p.1 := by
    rintro ⟨r, θ⟩ ⟨hr, _⟩
    have hr_pos : 0 < r := hr
    simp only [det_JCLM2, splitX2_symm_apply, Matrix.cons_val_zero]
    rw [abs_of_pos hr_pos]
    have hnr : ‖polar2 (WithLp.toLp 2 ![r, θ])‖ = r := by
      have hsq : ‖polar2 (WithLp.toLp 2 ![r, θ])‖ ^ 2 = r ^ 2 := by
        rw [norm_sq_X2]; simp only [polar2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (polar2 (WithLp.toLp 2 ![r, θ])), hr_pos]
    rw [hnr]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
      ← Measure.prod_restrict]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f p.1) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
  have hm1 : Measurable (fun ρ : ℝ => ENNReal.ofReal ρ * f ρ) :=
    ENNReal.measurable_ofReal.mul hf
  rw [lintegral_mul_const _ hm1, mul_comm]

end Polar2D

section SphereMarginal

private def splitY4_30 : Y4 ≃ᵐ (ℝ × ℝ) × X2 where
  toFun y := ((y 3, y 0), WithLp.toLp 2 ![y 1, y 2])
  invFun p := WithLp.toLp 2 ![p.1.2, p.2 0, p.2 1, p.1.1]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, w⟩
    ext
    · rfl
    · rfl
    · rename_i i; fin_cases i <;> rfl
  measurable_toFun := by
    refine (((EuclideanSpace.proj (3 : Fin 4)).continuous.prodMk
      (EuclideanSpace.proj (0 : Fin 4)).continuous).prodMk ?_).measurable
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (2 : Fin 4)).continuous
  measurable_invFun := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi fun i => ?_)).measurable
    fin_cases i
    · exact continuous_snd.comp continuous_fst
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd
    · exact continuous_fst.comp continuous_fst

private lemma prodAssoc_measurePreserving {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ))
      ((μ.prod ν).prod ρ) (μ.prod (ν.prod ρ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable, ?_⟩
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable (hA.prod hB),
      Measure.prod_apply (MeasurableEquiv.prodAssoc.measurable (hA.prod hB)),
      Measure.prod_apply hB]
  have h1 : ∀ p : α × β,
      ρ (Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (A ×ˢ B))) =
        A.indicator (fun _ => ρ (Prod.mk p.2 ⁻¹' B)) p.1 := by
    intro p
    by_cases hp : p.1 ∈ A
    · rw [Set.indicator_of_mem hp]
      congr 1; ext z; simp [MeasurableEquiv.prodAssoc, hp]
    · rw [Set.indicator_of_notMem hp]
      have hemp : Prod.mk p ⁻¹' (MeasurableEquiv.prodAssoc ⁻¹' (A ×ˢ B)) = ∅ := by
        ext z; simp [MeasurableEquiv.prodAssoc, hp]
      rw [hemp, measure_empty]
  simp_rw [h1]
  have hm : Measurable (fun p : α × β => A.indicator (fun _ => ρ (Prod.mk p.2 ⁻¹' B)) p.1) :=
    ((measurable_measure_prodMk_left hB).comp measurable_snd).indicator (hA.preimage measurable_fst)
  rw [lintegral_prod _ hm.aemeasurable]
  have h2 : ∀ a : α, ∫⁻ b : β, A.indicator (fun _ => ρ (Prod.mk b ⁻¹' B)) a ∂ν =
      A.indicator (fun _ => ∫⁻ b : β, ρ (Prod.mk b ⁻¹' B) ∂ν) a := by
    intro a
    by_cases ha : a ∈ A
    · simp [Set.indicator_of_mem ha]
    · simp [Set.indicator_of_notMem ha]
  simp_rw [h2]
  rw [lintegral_indicator hA, setLIntegral_const, mul_comm]

private lemma splitY4_30_measurePreserving :
    MeasurePreserving splitY4_30 (volume : Measure Y4)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure X2)) := by
  let perm : Y4 ≃ₗᵢ[ℝ] Y4 :=
    { toLinearEquiv :=
        LinearEquiv.ofLinear
          { toFun := fun y => WithLp.toLp 2 ![y 3, y 0, y 1, y 2]
            map_add' := fun y z => by ext i; fin_cases i <;> rfl
            map_smul' := fun c y => by ext i; fin_cases i <;> rfl }
          { toFun := fun y => WithLp.toLp 2 ![y 1, y 2, y 3, y 0]
            map_add' := fun y z => by ext i; fin_cases i <;> rfl
            map_smul' := fun c y => by ext i; fin_cases i <;> rfl }
          (by ext y i; fin_cases i <;> rfl)
          (by ext y i; fin_cases i <;> rfl)
      norm_map' := fun y => by
        change ‖(WithLp.toLp 2 ![y 3, y 0, y 1, y 2] : Y4)‖ = ‖y‖
        have hsq : ‖(WithLp.toLp 2 ![y 3, y 0, y 1, y 2] : Y4)‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [norm_sq_Y4, norm_sq_Y4]; simp; ring
        nlinarith [norm_nonneg (WithLp.toLp 2 ![y 3, y 0, y 1, y 2] : Y4), norm_nonneg y] }
  let e1 : Y4 ≃ᵐ ℝ × X3 :=
    (MeasurableEquiv.toLp 2 (Fin 4 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))
  let e2 : X3 ≃ᵐ ℝ × X2 :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
  let e_all : Y4 ≃ᵐ (ℝ × ℝ) × X2 :=
    perm.toHomeomorph.toMeasurableEquiv.trans
      (e1.trans (((MeasurableEquiv.refl ℝ).prodCongr e2).trans MeasurableEquiv.prodAssoc.symm))
  have heq : (splitY4_30 : Y4 → (ℝ × ℝ) × X2) = e_all := by
    ext y
    · rfl
    · rfl
    · rename_i i; fin_cases i <;> rfl
  have hmp1 : MeasurePreserving e1 (volume : Measure Y4) ((volume : Measure ℝ).prod (volume : Measure X3)) := by
    refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans ?_
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 3))
  have hmp2 : MeasurePreserving e2 (volume : Measure X3) ((volume : Measure ℝ).prod (volume : Measure X2)) := by
    refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have hmp_all : MeasurePreserving e_all (volume : Measure Y4)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure X2)) := by
    refine perm.measurePreserving.trans ?_
    refine hmp1.trans ?_
    refine ((MeasurePreserving.id volume).prod hmp2).trans ?_
    exact (prodAssoc_measurePreserving volume volume volume).symm
  rw [heq]; exact hmp_all

private def splitX3_3 : X3 ≃ᵐ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, c⟩; rfl
  measurable_toFun :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.prodMk
      (EuclideanSpace.proj (1 : Fin 3)).continuous).prodMk
      (EuclideanSpace.proj (2 : Fin 3)).continuous).measurable
  measurable_invFun := by
    refine ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)).measurable
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd

private lemma splitX3_3_symm_apply (a b c : ℝ) :
    splitX3_3.symm ((a, b), c) = WithLp.toLp 2 ![a, b, c] := rfl

private lemma splitX3_3_measurePreserving :
    MeasurePreserving splitX3_3 (volume : Measure X3)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) := by
  let e1 : X3 ≃ᵐ ℝ × X2 :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
  let e_all : X3 ≃ᵐ (ℝ × ℝ) × ℝ :=
    e1.trans (((MeasurableEquiv.refl ℝ).prodCongr splitX2).trans MeasurableEquiv.prodAssoc.symm)
  have heq : (splitX3_3 : X3 → (ℝ × ℝ) × ℝ) = e_all := by
    ext x <;> rfl
  have hmp1 : MeasurePreserving e1 (volume : Measure X3) ((volume : Measure ℝ).prod (volume : Measure X2)) := by
    refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have hmp_all : MeasurePreserving e_all (volume : Measure X3)
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure ℝ)) :=
    hmp1.trans (((MeasurePreserving.id volume).prod splitX2_measurePreserving).trans
      (prodAssoc_measurePreserving volume volume volume).symm)
  rw [heq]; exact hmp_all

private def sph3 (p : X3) : X3 :=
  WithLp.toLp 2 ![p 0 * Real.cos (p 1), p 0 * Real.sin (p 1) * p 2,
    p 0 * Real.sin (p 1) * Real.sqrt (1 - p 2 ^ 2)]

private def JMatSph3 (p : X3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let r := p 0; let φ := p 1; let u := p 2
  let sq := Real.sqrt (1 - u ^ 2)
  Matrix.of
    ![![Real.cos φ, -r * Real.sin φ, 0],
      ![Real.sin φ * u, r * Real.cos φ * u, r * Real.sin φ],
      ![Real.sin φ * sq, r * Real.cos φ * sq, -r * Real.sin φ * u / sq]]

private lemma det_JMatSph3 (p : X3) (hu : p 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    (JMatSph3 p).det = -(p 0 ^ 2 * Real.sin (p 1) / Real.sqrt (1 - p 2 ^ 2)) := by
  have h1u : 0 < 1 - p 2 ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_pos : 0 < Real.sqrt (1 - p 2 ^ 2) := Real.sqrt_pos.mpr h1u
  have hsq2 : Real.sqrt (1 - p 2 ^ 2) ^ 2 = 1 - p 2 ^ 2 := Real.sq_sqrt h1u.le
  rw [Matrix.det_fin_three]
  simp only [JMatSph3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hsq_pos.ne']
  linear_combination -(p 0 ^ 2 * Real.sin (p 1) * Real.cos (p 1) ^ 2 +
    p 0 ^ 2 * Real.sin (p 1) ^ 3) * hsq2 - p 0 ^ 2 * Real.sin (p 1) * Real.cos_sq_add_sin_sq (p 1)

private def JCLMSph3 (p : X3) : X3 →L[ℝ] X3 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (JMatSph3 p))

private lemma det_JCLMSph3 (p : X3) (hu : p 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    (JCLMSph3 p).det = -(p 0 ^ 2 * Real.sin (p 1) / Real.sqrt (1 - p 2 ^ 2)) := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (JMatSph3 p)) = _
  rw [LinearMap.det_toLin]
  exact det_JMatSph3 p hu

private lemma hasFDerivAt_sph3 (p : X3) (hu : p 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt sph3 (JCLMSph3 p) p := by
  have h1u : 0 < 1 - p 2 ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_pos : 0 < Real.sqrt (1 - p 2 ^ 2) := Real.sqrt_pos.mpr h1u
  let q0 : X3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let q1 : X3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let q2 : X3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hq0 : HasFDerivAt (fun w : X3 => w 0) q0 p := q0.hasFDerivAt
  have hq1 : HasFDerivAt (fun w : X3 => w 1) q1 p := q1.hasFDerivAt
  have hq2 : HasFDerivAt (fun w : X3 => w 2) q2 p := q2.hasFDerivAt
  have hcos : HasFDerivAt (fun w : X3 => Real.cos (w 1)) ((-Real.sin (p 1)) • q1) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_cos (p 1)).comp_hasFDerivAt p hq1
  have hsin : HasFDerivAt (fun w : X3 => Real.sin (w 1)) ((Real.cos (p 1)) • q1) p := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sin (p 1)).comp_hasFDerivAt p hq1
  have hsq : HasFDerivAt (fun w : X3 => Real.sqrt (1 - w 2 ^ 2))
      ((-p 2 / Real.sqrt (1 - p 2 ^ 2)) • q2) p := by
    have hpow : HasFDerivAt (fun w : X3 => 1 - w 2 ^ 2) ((-(2 * p 2)) • q2) p := by
      have h := (hasFDerivAt_const (1 : ℝ) p).sub (hq2.pow 2)
      convert h using 1; ext h'; simp [pow_one]
    have hrt : HasFDerivAt (fun w : X3 => Real.sqrt (1 - w 2 ^ 2))
        ((1 / (2 * Real.sqrt (1 - p 2 ^ 2))) • ((-(2 * p 2)) • q2)) p := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt h1u.ne').comp_hasFDerivAt p hpow
    convert hrt using 1
    ext h'
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [hsq_pos.ne']
  have h0 : HasFDerivAt (fun w : X3 => sph3 w 0)
      (JMatSph3 p 0 0 • q0 + JMatSph3 p 0 1 • q1 + JMatSph3 p 0 2 • q2) p := by
    have hfn : (fun w : X3 => sph3 w 0) = fun w => w 0 * Real.cos (w 1) := by ext w; rfl
    rw [hfn]
    convert hq0.mul hcos using 1
    ext h'; simp [JMatSph3, q0, q1, q2]; ring
  have h1 : HasFDerivAt (fun w : X3 => sph3 w 1)
      (JMatSph3 p 1 0 • q0 + JMatSph3 p 1 1 • q1 + JMatSph3 p 1 2 • q2) p := by
    have hfn : (fun w : X3 => sph3 w 1) = fun w => (w 0 * Real.sin (w 1)) * w 2 := by ext w; rfl
    rw [hfn]
    convert (hq0.mul hsin).mul hq2 using 1
    ext h'; simp [JMatSph3, q0, q1, q2]; ring
  have h2 : HasFDerivAt (fun w : X3 => sph3 w 2)
      (JMatSph3 p 2 0 • q0 + JMatSph3 p 2 1 • q1 + JMatSph3 p 2 2 • q2) p := by
    have hfn : (fun w : X3 => sph3 w 2) = fun w => (w 0 * Real.sin (w 1)) * Real.sqrt (1 - w 2 ^ 2) := by
      ext w; rfl
    rw [hfn]
    convert (hq0.mul hsin).mul hsq using 1
    ext h'; simp [JMatSph3, q0, q1, q2]; ring
  have hcomp_deriv : ∀ i : Fin 3,
      HasFDerivAt (fun w : X3 => sph3 w i)
        (JMatSph3 p i 0 • q0 + JMatSph3 p i 1 • q1 + JMatSph3 p i 2 • q2) p := by
    intro i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have hpi := hasFDerivAt_pi.mpr hcomp_deriv
  let toX3 : (Fin 3 → ℝ) →L[ℝ] X3 :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt sph3
      (toX3.comp (ContinuousLinearMap.pi fun i =>
        JMatSph3 p i 0 • q0 + JMatSph3 p i 1 • q1 + JMatSph3 p i 2 • q2)) p := by
    have h := toX3.hasFDerivAt.comp p hpi
    have hfn : toX3 ∘ (fun w i => sph3 w i) = sph3 := by ext w i; rfl
    rwa [hfn] at h
  convert hcomp using 1
  ext h' i
  have hlin : (JCLMSph3 p h') i = ∑ j : Fin 3, JMatSph3 p i j * h' j := by
    dsimp only [JCLMSph3]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (JMatSph3 p) h') i = _
    rw [Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr, Pi.single_apply]
  rw [hlin, Fin.sum_univ_three]
  simp only [toX3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, q0, q1, q2]
  rfl

lemma lintegral_μS3_eq_ball {F : Y4 → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s : Y4, F s ∂μS3 =
      4 * ∫⁻ y in Metric.ball (0 : Y4) 1 \ {0}, F (‖y‖⁻¹ • y) ∂volume := by
  let π : Y4 → Y4 := fun y => ‖y‖⁻¹ • y
  have hπ : Measurable π := (continuous_norm.measurable.inv).smul measurable_id
  let ν : Measure Y4 := (volume : Measure Y4).restrict (Metric.ball (0 : Y4) 1 \ {0})
  have hmap : Measure.map π ν = ENNReal.ofReal (1 / 4) • μS3 := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.map_apply hπ hA, Measure.smul_apply, smul_eq_mul, μS3_apply_eq A hA]
    dsimp only [ν]
    rw [Measure.restrict_apply (hπ hA)]
    have hset : π ⁻¹' A ∩ (Metric.ball (0 : Y4) 1 \ {0}) =
        Set.Ioo (0 : ℝ) 1 • (A ∩ Metric.sphere (0 : Y4) 1) := by
      ext y
      constructor
      · rintro ⟨hyA, hyB, hy0⟩
        have hny_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hny_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
        refine ⟨‖y‖, ⟨hny_pos, hny_lt⟩, π y, ⟨hyA, ?_⟩, ?_⟩
        · simp only [Metric.mem_sphere, dist_zero_right, π, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos hny_pos, inv_mul_cancel₀ hny_pos.ne']
        · simp only [π, smul_smul, mul_inv_cancel₀ hny_pos.ne', one_smul]
      · rintro ⟨r, hr, s, ⟨hsA, hsS⟩, rfl⟩
        have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hsS
        have hny : ‖r • s‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.1.le, hns, mul_one]
        refine ⟨?_, ?_, ?_⟩
        · change ‖r • s‖⁻¹ • (r • s) ∈ A
          rw [hny, smul_smul, inv_mul_cancel₀ hr.1.ne', one_smul]
          exact hsA
        · change dist (r • s) 0 < 1
          rw [dist_zero_right, hny]; exact hr.2
        · intro h0
          change r • s = 0 at h0
          rw [h0, norm_zero] at hny; linarith [hr.1]
    rw [hset, ← mul_assoc]
    have h4 : ENNReal.ofReal (1 / 4) * 4 = 1 := by
      have : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
      rw [this, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    rw [h4, one_mul]
  have h1 := lintegral_map hF hπ (μ := ν)
  rw [hmap, lintegral_smul_measure] at h1
  have h4 : (4 : ENNReal) * ENNReal.ofReal (1 / 4) = 1 := by
    have : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
    rw [this, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc ∫⁻ s : Y4, F s ∂μS3
      = 1 * ∫⁻ s : Y4, F s ∂μS3 := (one_mul _).symm
    _ = 4 * (ENNReal.ofReal (1 / 4) * ∫⁻ s : Y4, F s ∂μS3) := by rw [← mul_assoc, h4]
    _ = 4 * ∫⁻ y in Metric.ball (0 : Y4) 1 \ {0}, F (‖y‖⁻¹ • y) ∂volume := by
        rw [← smul_eq_mul, ← h1]; rfl

lemma lintegral_μS3_marginal {H : ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ s : Y4, H (s 3, s 0) ∂μS3 =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal (Real.sin φ ^ 2) *
            ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume := by
  have hF : Measurable (fun s : Y4 => H (s 3, s 0)) :=
    hH.comp ((EuclideanSpace.proj (3 : Fin 4)).continuous.prodMk
      (EuclideanSpace.proj (0 : Fin 4)).continuous).measurable
  rw [lintegral_μS3_eq_ball hF]
  let B0 : Set Y4 := Metric.ball (0 : Y4) 1 \ {0}
  let Bpos : Set Y4 := {y : Y4 | ‖y‖ < 1 ∧ 0 < ‖(WithLp.toLp 2 ![y 1, y 2] : X2)‖}
  have hBpos_sub : Bpos ⊆ B0 := by
    intro y hy
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right] using hy.1, ?_⟩
    intro hy0; subst hy0
    have h0 : ‖(WithLp.toLp 2 ![(0 : Y4) 1, (0 : Y4) 2] : X2)‖ = 0 := by
      have : (WithLp.toLp 2 ![(0 : Y4) 1, (0 : Y4) 2] : X2) = 0 := by ext i; fin_cases i <;> simp
      rw [this, norm_zero]
    linarith [hy.2]
  have hdiff_null : (volume : Measure Y4) (B0 \ Bpos) = 0 := by
    let K1 : Submodule ℝ Y4 := LinearMap.ker (EuclideanSpace.proj (1 : Fin 4) : Y4 →L[ℝ] ℝ).toLinearMap
    have hsub : B0 \ Bpos ⊆ (K1 : Set Y4) := by
      intro y ⟨⟨hyB, _⟩, hyN⟩
      have hlt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hyB
      have hle0 : ¬ 0 < ‖(WithLp.toLp 2 ![y 1, y 2] : X2)‖ := fun h => hyN ⟨hlt, h⟩
      have h0 : ‖(WithLp.toLp 2 ![y 1, y 2] : X2)‖ = 0 := le_antisymm (not_lt.mp hle0) (norm_nonneg _)
      have hsq : y 1 ^ 2 + y 2 ^ 2 = 0 := by
        have := norm_sq_X2 (WithLp.toLp 2 ![y 1, y 2] : X2)
        rw [h0, zero_pow two_ne_zero] at this
        simpa using this.symm
      change y 1 = 0
      nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]
    have hne_top : K1 ≠ ⊤ := by
      intro htop
      have hmem : (WithLp.toLp 2 ![0, 1, 0, 0] : Y4) ∈ K1 := by rw [htop]; trivial
      change (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] : Y4) 1 = 0 at hmem
      simp at hmem
    exact measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top)
  have hB_ae : (B0 : Set Y4) =ᵐ[volume] Bpos :=
    ae_eq_set.mpr ⟨hdiff_null, by simp [Set.diff_eq_empty.mpr hBpos_sub]⟩
  rw [setLIntegral_congr hB_ae]
  have hcont_y12 : Continuous (fun y : Y4 => (WithLp.toLp 2 ![y 1, y 2] : X2)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i : Fin 2 => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (1 : Fin 4)).continuous
    · exact (EuclideanSpace.proj (2 : Fin 4)).continuous
  have hBpos_meas : MeasurableSet Bpos := by
    have h1 : MeasurableSet {y : Y4 | ‖y‖ < (1 : ℝ)} :=
      (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : Y4 => (1 : ℝ))).measurableSet
    have h2 : MeasurableSet {y : Y4 | (0 : ℝ) < ‖(WithLp.toLp 2 ![y 1, y 2] : X2)‖} :=
      (isOpen_lt (continuous_const : Continuous fun _ : Y4 => (0 : ℝ)) (continuous_norm.comp hcont_y12)).measurableSet
    exact h1.inter h2
  rw [← lintegral_indicator hBpos_meas]
  have hmpY := splitY4_30_measurePreserving.symm
  rw [← hmpY.lintegral_comp_emb splitY4_30.symm.measurableEmbedding]
  have hmeas_H : Measurable (fun y : Y4 => H ((‖y‖⁻¹ • y) 3, (‖y‖⁻¹ • y) 0)) :=
    hH.comp ((continuous_norm.measurable.inv.mul (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable).prodMk
      (continuous_norm.measurable.inv.mul (EuclideanSpace.proj (0 : Fin 4)).continuous.measurable))
  have hmeas_int : Measurable (fun p : (ℝ × ℝ) × X2 =>
      Bpos.indicator (fun y : Y4 => H ((‖y‖⁻¹ • y) 3, (‖y‖⁻¹ • y) 0)) (splitY4_30.symm p)) :=
    (hmeas_H.indicator hBpos_meas).comp splitY4_30.symm.measurable
  rw [lintegral_prod _ hmeas_int.aemeasurable]
  have hinner_X2 : ∀ ab : ℝ × ℝ,
      ∫⁻ w : X2, Bpos.indicator (fun y : Y4 => H ((‖y‖⁻¹ • y) 3, (‖y‖⁻¹ • y) 0)) (splitY4_30.symm (ab, w)) ∂volume =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
            (if ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1 then
              H (ab.1 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2),
                ab.2 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2))
            else 0) ∂volume := by
    intro ab
    let g : ℝ → ℝ≥0∞ := fun ρ =>
      if ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1 ∧ 0 < ρ then
        H (ab.1 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2),
          ab.2 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2))
      else 0
    have hg_meas : Measurable g := by
      refine Measurable.ite ?_ ?_ measurable_const
      · have h1 : MeasurableSet {ρ : ℝ | ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1} :=
          (isOpen_lt ((continuous_const : Continuous fun _ : ℝ => ab.1 ^ 2 + ab.2 ^ 2).add (continuous_pow 2))
            (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))).measurableSet
        exact h1.inter (measurableSet_Ioi (a := (0 : ℝ)))
      · exact hH.comp ((measurable_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).measurable).prodMk
          (measurable_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).measurable))
    have hfun_eq : (fun w : X2 =>
        Bpos.indicator (fun y : Y4 => H ((‖y‖⁻¹ • y) 3, (‖y‖⁻¹ • y) 0)) (splitY4_30.symm (ab, w))) =
        fun w => g ‖w‖ := by
      funext w
      have hsymm : splitY4_30.symm (ab, w) = WithLp.toLp 2 ![ab.2, w 0, w 1, ab.1] := rfl
      have hny : ‖splitY4_30.symm (ab, w)‖ = Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2) := by
        have hsq : ‖splitY4_30.symm (ab, w)‖ ^ 2 = ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2 := by
          rw [hsymm, norm_sq_Y4, norm_sq_X2]; simp; ring
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have hmem_iff : splitY4_30.symm (ab, w) ∈ Bpos ↔ ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2 < 1 ∧ 0 < ‖w‖ := by
        have hw_eq : (WithLp.toLp 2 ![(splitY4_30.symm (ab, w)) 1, (splitY4_30.symm (ab, w)) 2] : X2) = w := by
          ext i; fin_cases i <;> rfl
        simp only [Bpos, Set.mem_setOf_eq, hw_eq, hny]
        constructor
        · rintro ⟨h1, h2⟩
          have hnn : 0 ≤ ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2 := by positivity
          have hlt2 : Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2) ^ 2 < 1 ^ 2 := by
            nlinarith [Real.sqrt_nonneg (ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2)]
          rw [Real.sq_sqrt hnn, one_pow] at hlt2
          exact ⟨hlt2, h2⟩
        · rintro ⟨h1, h2⟩
          exact ⟨by rw [Real.sqrt_lt' (by norm_num)]; linarith, h2⟩
      by_cases h : splitY4_30.symm (ab, w) ∈ Bpos
      · rw [Set.indicator_of_mem h]
        have h' := hmem_iff.mp h
        simp only [g, h', and_self, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, hny]
        have h3 : (splitY4_30.symm (ab, w)) 3 = ab.1 := rfl
        have h0 : (splitY4_30.symm (ab, w)) 0 = ab.2 := rfl
        rw [h3, h0, div_eq_inv_mul, div_eq_inv_mul]
      · rw [Set.indicator_of_notMem h]
        have h' : ¬ (ab.1 ^ 2 + ab.2 ^ 2 + ‖w‖ ^ 2 < 1 ∧ 0 < ‖w‖) := fun hc => h (hmem_iff.mpr hc)
        simp only [g, h', ↓reduceIte]
    rw [hfun_eq, lintegral_X2_radial hg_meas]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ => ?_
    simp only [g, Set.mem_Ioi.mp hρ, and_true]
  simp_rw [hinner_X2]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let Q : Set X3 := {x : X3 | ‖x‖ < 1 ∧ 0 < x 2}
  have hQ_meas : MeasurableSet Q :=
    (isOpen_lt continuous_norm (continuous_const : Continuous fun _ : X3 => (1 : ℝ))).measurableSet.inter
      (isOpen_lt (continuous_const : Continuous fun _ : X3 => (0 : ℝ)) (EuclideanSpace.proj (2 : Fin 3)).continuous).measurableSet
  have h3d_eq : ∫⁻ ab : ℝ × ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
        (if ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1 then
          H (ab.1 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2),
            ab.2 / Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2))
        else 0) ∂volume ∂(volume.prod volume) =
      ∫⁻ x in Q, ENNReal.ofReal (x 2) * H (x 0 / ‖x‖, x 1 / ‖x‖) ∂volume := by
    rw [← lintegral_indicator hQ_meas]
    have hmp3 := splitX3_3_measurePreserving.symm
    rw [← hmp3.lintegral_comp_emb splitX3_3.symm.measurableEmbedding]
    have hm3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        Q.indicator (fun x : X3 => ENNReal.ofReal (x 2) * H (x 0 / ‖x‖, x 1 / ‖x‖)) (splitX3_3.symm p)) :=
      (((ENNReal.measurable_ofReal.comp (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable).mul
        (hH.comp (((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.div continuous_norm.measurable).prodMk
          ((EuclideanSpace.proj (1 : Fin 3)).continuous.measurable.div continuous_norm.measurable)))).indicator hQ_meas).comp
        splitX3_3.symm.measurable
    rw [lintegral_prod _ hm3.aemeasurable]
    refine lintegral_congr fun ab => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ => ?_
    have hnx : ‖splitX3_3.symm (ab, ρ)‖ = Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2) := by
      have hsq : ‖splitX3_3.symm (ab, ρ)‖ ^ 2 = ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 := by
        rw [show splitX3_3.symm (ab, ρ) = WithLp.toLp 2 ![ab.1, ab.2, ρ] from rfl, norm_sq_X3]; simp
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hmem : splitX3_3.symm (ab, ρ) ∈ Q ↔ ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1 ∧ 0 < ρ := by
      have h2 : (splitX3_3.symm (ab, ρ)) 2 = ρ := rfl
      simp only [Q, Set.mem_setOf_eq, hnx, h2]
      constructor
      · rintro ⟨h1, h2⟩
        have hnn : 0 ≤ ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 := by positivity
        have hlt2 : Real.sqrt (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2) ^ 2 < 1 ^ 2 := by
          nlinarith [Real.sqrt_nonneg (ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2)]
        rw [Real.sq_sqrt hnn, one_pow] at hlt2
        exact ⟨hlt2, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by rw [Real.sqrt_lt' (by norm_num)]; linarith, h2⟩
    by_cases hρ : 0 < ρ
    · rw [Set.indicator_of_mem hρ]
      by_cases hlt : ab.1 ^ 2 + ab.2 ^ 2 + ρ ^ 2 < 1
      · have hmQ : splitX3_3.symm (ab, ρ) ∈ Q := hmem.mpr ⟨hlt, hρ⟩
        rw [Set.indicator_of_mem hmQ, if_pos hlt, hnx]
        have h0 : (splitX3_3.symm (ab, ρ)) 0 = ab.1 := rfl
        have h1 : (splitX3_3.symm (ab, ρ)) 1 = ab.2 := rfl
        have h2 : (splitX3_3.symm (ab, ρ)) 2 = ρ := rfl
        rw [h0, h1, h2]
      · have hmQ : splitX3_3.symm (ab, ρ) ∉ Q := fun hc => hlt (hmem.mp hc).1
        rw [Set.indicator_of_notMem hmQ, if_neg hlt, mul_zero]
    · rw [Set.indicator_of_notMem hρ]
      have hmQ : splitX3_3.symm (ab, ρ) ∉ Q := fun hc => hρ (hmem.mp hc).2
      rw [Set.indicator_of_notMem hmQ]
  rw [h3d_eq]
  -- Apply 3D change of variables sph3 on U3 = (0,1) × (0,π) × (-1,1)
  let U3 : Set X3 := splitX3_3.symm '' ((Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi) ×ˢ Set.Ioo (-1 : ℝ) 1)
  have hU3_meas : MeasurableSet U3 :=
    splitX3_3.symm.measurableEmbedding.measurableSet_image.mpr
      ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo)
  have hImg3 : sph3 '' U3 = Q := by
    ext x
    constructor
    · rintro ⟨p, ⟨⟨⟨r, φ⟩, u⟩, ⟨⟨hr, hφ⟩, hu⟩, rfl⟩, rfl⟩
      have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hsq : ‖sph3 (splitX3_3.symm ((r, φ), u))‖ ^ 2 = r ^ 2 := by
        rw [splitX3_3_symm_apply, norm_sq_X3]
        simp only [sph3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hrt2 := Real.sq_sqrt h1u.le
        linear_combination r ^ 2 * Real.sin φ ^ 2 * hrt2 + r ^ 2 * Real.cos_sq_add_sin_sq φ
      refine ⟨?_, ?_⟩
      · nlinarith [norm_nonneg (sph3 (splitX3_3.symm ((r, φ), u))), hr.1, hr.2]
      · rw [splitX3_3_symm_apply]
        change r * Real.sin φ * Real.sqrt (1 - u ^ 2) > 0
        exact mul_pos (mul_pos hr.1 hsin_pos) (Real.sqrt_pos.mpr h1u)
    · rintro ⟨hx_lt, hx2_pos⟩
      have hnx_pos : 0 < ‖x‖ := by
        have hsq := norm_sq_X3 x
        have : 0 < ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
        nlinarith [norm_nonneg x]
      have hx0_abs : |x 0| < ‖x‖ := by
        have hsq := norm_sq_X3 x
        have : x 0 ^ 2 < ‖x‖ ^ 2 := by nlinarith [sq_nonneg (x 1)]
        nlinarith [abs_nonneg (x 0), sq_abs (x 0), hnx_pos]
      have hratio : x 0 / ‖x‖ ∈ Set.Ioo (-1 : ℝ) 1 := by
        rw [abs_lt] at hx0_abs
        exact ⟨by rw [lt_div_iff₀ hnx_pos]; linarith, by rw [div_lt_iff₀ hnx_pos]; linarith⟩
      let φ := Real.arccos (x 0 / ‖x‖)
      have hcosφ : Real.cos φ = x 0 / ‖x‖ := Real.cos_arccos hratio.1.le hratio.2.le
      have hφ_mem : φ ∈ Set.Ioo (0 : ℝ) Real.pi := by
        refine ⟨?_, ?_⟩
        · by_contra hle
          have h0 : φ = 0 := le_antisymm (not_lt.mp hle) (Real.arccos_nonneg _)
          have hc := hcosφ; rw [h0, Real.cos_zero] at hc; linarith [hratio.2]
        · by_contra hge
          have hpi : φ = Real.pi := le_antisymm (Real.arccos_le_pi _) (not_lt.mp hge)
          have hc := hcosφ; rw [hpi, Real.cos_pi] at hc; linarith [hratio.1]
      have hsinφ_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ_mem.1 hφ_mem.2
      have hsinφ_sq : (‖x‖ * Real.sin φ) ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
        have h1 : Real.sin φ ^ 2 = 1 - (x 0 / ‖x‖) ^ 2 := by
          rw [← hcosφ]; linarith [Real.sin_sq_add_cos_sq φ]
        have hsq := norm_sq_X3 x
        calc (‖x‖ * Real.sin φ) ^ 2 = ‖x‖ ^ 2 * Real.sin φ ^ 2 := by ring
          _ = ‖x‖ ^ 2 * (1 - (x 0 / ‖x‖) ^ 2) := by rw [h1]
          _ = ‖x‖ ^ 2 - x 0 ^ 2 := by field_simp [hnx_pos.ne']
          _ = x 1 ^ 2 + x 2 ^ 2 := by linarith
      let u := x 1 / (‖x‖ * Real.sin φ)
      have hu_mem : u ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hd : 0 < ‖x‖ * Real.sin φ := mul_pos hnx_pos hsinφ_pos
        have h1 : x 1 ^ 2 < (‖x‖ * Real.sin φ) ^ 2 := by nlinarith
        have habs : |x 1| < ‖x‖ * Real.sin φ := by nlinarith [abs_nonneg (x 1), sq_abs (x 1)]
        rw [abs_lt] at habs
        exact ⟨by rw [lt_div_iff₀ hd]; linarith, by rw [div_lt_iff₀ hd]; linarith⟩
      refine ⟨splitX3_3.symm ((‖x‖, φ), u), ⟨⟨⟨‖x‖, φ⟩, u⟩, ⟨⟨⟨hnx_pos, hx_lt⟩, hφ_mem⟩, hu_mem⟩, rfl⟩, ?_⟩
      have hd : 0 < ‖x‖ * Real.sin φ := mul_pos hnx_pos hsinφ_pos
      rw [splitX3_3_symm_apply]
      ext i; fin_cases i
      · change ‖x‖ * Real.cos φ = x 0; rw [hcosφ]; field_simp [hnx_pos.ne']
      · change ‖x‖ * Real.sin φ * u = x 1; dsimp only [u]; field_simp [hd.ne']
      · change ‖x‖ * Real.sin φ * Real.sqrt (1 - u ^ 2) = x 2
        have hrt : Real.sqrt (1 - u ^ 2) = x 2 / (‖x‖ * Real.sin φ) := by
          dsimp only [u]
          have h1 : 1 - (x 1 / (‖x‖ * Real.sin φ)) ^ 2 = (x 2 / (‖x‖ * Real.sin φ)) ^ 2 := by
            field_simp [hd.ne']; linarith
          rw [h1, Real.sqrt_sq (by positivity)]
        rw [hrt]; field_simp [hd.ne']
  have hInj3 : Set.InjOn sph3 U3 := by
    rintro p₁ ⟨⟨⟨r₁, φ₁⟩, u₁⟩, ⟨⟨hr₁, hφ₁⟩, hu₁⟩, rfl⟩ p₂ ⟨⟨⟨r₂, φ₂⟩, u₂⟩, ⟨⟨hr₂, hφ₂⟩, hu₂⟩, rfl⟩ heq
    have hnr : ∀ r φ u : ℝ, u ∈ Set.Ioo (-1 : ℝ) 1 → ‖sph3 (splitX3_3.symm ((r, φ), u))‖ ^ 2 = r ^ 2 := by
      intro r φ u hu
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      rw [splitX3_3_symm_apply, norm_sq_X3]
      simp only [sph3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination r ^ 2 * Real.sin φ ^ 2 * Real.sq_sqrt h1u + r ^ 2 * Real.cos_sq_add_sin_sq φ
    have hnorm : r₁ ^ 2 = r₂ ^ 2 := by
      rw [← hnr r₁ φ₁ u₁ hu₁, ← hnr r₂ φ₂ u₂ hu₂, heq]
    have hr_eq : r₁ = r₂ := by nlinarith [hr₁.1, hr₂.1]
    subst hr_eq
    have h0 := congr_arg (fun x : X3 => x 0) heq
    have h1 := congr_arg (fun x : X3 => x 1) heq
    rw [splitX3_3_symm_apply, splitX3_3_symm_apply] at h0 h1
    simp only [sph3, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcos : Real.cos φ₁ = Real.cos φ₂ := mul_left_cancel₀ hr₁.1.ne' h0
    have hφ_eq : φ₁ = φ₂ := Real.injOn_cos ⟨hφ₁.1.le, hφ₁.2.le⟩ ⟨hφ₂.1.le, hφ₂.2.le⟩ hcos
    subst hφ_eq
    have hsin_pos : 0 < Real.sin φ₁ := Real.sin_pos_of_pos_of_lt_pi hφ₁.1 hφ₁.2
    have hu_eq : u₁ = u₂ := mul_left_cancel₀ (mul_pos hr₁.1 hsin_pos).ne' h1
    subst hu_eq; rfl
  rw [← hImg3]
  have hcov3 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure X3) hU3_meas
    (fun p hp => by
      rcases hp with ⟨⟨⟨r, φ⟩, u⟩, ⟨_, hu⟩, rfl⟩
      rw [splitX3_3_symm_apply]
      exact (hasFDerivAt_sph3 _ (by simpa using hu)).hasFDerivWithinAt)
    hInj3 (fun x => ENNReal.ofReal (x 2) * H (x 0 / ‖x‖, x 1 / ‖x‖))
  rw [hcov3]
  have hmp3 := splitX3_3_measurePreserving.symm
  have hpre3 : splitX3_3.symm ⁻¹' U3 =
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi) ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    Set.preimage_image_eq _ splitX3_3.symm.injective
  rw [← hmp3.setLIntegral_comp_preimage_emb splitX3_3.symm.measurableEmbedding _ U3, hpre3]
  have hcongr3 : ∀ p ∈ (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi) ×ˢ Set.Ioo (-1 : ℝ) 1,
      (fun q => ENNReal.ofReal |(JCLMSph3 q).det| *
        (ENNReal.ofReal (sph3 q 2) * H (sph3 q 0 / ‖sph3 q‖, sph3 q 1 / ‖sph3 q‖)))
        (splitX3_3.symm p) =
      ENNReal.ofReal (p.1.1 ^ 3) * (ENNReal.ofReal (Real.sin p.1.2 ^ 2) *
        H (Real.cos p.1.2, Real.sin p.1.2 * p.2)) := by
    rintro ⟨⟨r, φ⟩, u⟩ ⟨⟨hr, hφ⟩, hu⟩
    have hr_pos : 0 < r := hr.1
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
    dsimp only
    rw [splitX3_3_symm_apply]
    have hdet := det_JCLMSph3 (WithLp.toLp 2 ![r, φ, u]) (by simpa using hu)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hdet
    rw [hdet, abs_neg, abs_of_pos (by positivity)]
    have hnr : ‖sph3 (WithLp.toLp 2 ![r, φ, u])‖ = r := by
      have hsq : ‖sph3 (WithLp.toLp 2 ![r, φ, u])‖ ^ 2 = r ^ 2 := by
        rw [norm_sq_X3]
        simp only [sph3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination r ^ 2 * Real.sin φ ^ 2 * Real.sq_sqrt h1u.le + r ^ 2 * Real.cos_sq_add_sin_sq φ
      nlinarith [norm_nonneg (sph3 (WithLp.toLp 2 ![r, φ, u])), hr_pos]
    have hs0 : sph3 (WithLp.toLp 2 ![r, φ, u]) 0 = r * Real.cos φ := rfl
    have hs1 : sph3 (WithLp.toLp 2 ![r, φ, u]) 1 = r * Real.sin φ * u := rfl
    have hs2 : sph3 (WithLp.toLp 2 ![r, φ, u]) 2 = r * Real.sin φ * Real.sqrt (1 - u ^ 2) := rfl
    rw [hnr, hs0, hs1, hs2]
    have h0 : r * Real.cos φ / r = Real.cos φ := by field_simp [hr_pos.ne']
    have h1 : r * Real.sin φ * u / r = Real.sin φ * u := by field_simp [hr_pos.ne']
    rw [h0, h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hprod : r ^ 2 * Real.sin φ / Real.sqrt (1 - u ^ 2) * (r * Real.sin φ * Real.sqrt (1 - u ^ 2)) =
        r ^ 3 * Real.sin φ ^ 2 := by
      field_simp [hsq_pos.ne']
    rw [hprod, ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [setLIntegral_congr_fun ((measurableSet_Ioo.prod measurableSet_Ioo).prod measurableSet_Ioo) hcongr3,
      ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hm_all : Measurable (fun p : (ℝ × ℝ) × ℝ =>
      ENNReal.ofReal (p.1.1 ^ 3) * (ENNReal.ofReal (Real.sin p.1.2 ^ 2) *
        H (Real.cos p.1.2, Real.sin p.1.2 * p.2))) :=
    (ENNReal.measurable_ofReal.comp ((continuous_fst.comp continuous_fst).pow 3).measurable).mul
      ((ENNReal.measurable_ofReal.comp ((Real.continuous_sin.comp (continuous_snd.comp continuous_fst)).pow 2).measurable).mul
        (hH.comp ((Real.continuous_cos.comp (continuous_snd.comp continuous_fst)).measurable.prodMk
          ((Real.continuous_sin.comp (continuous_snd.comp continuous_fst)).mul continuous_snd).measurable)))
  rw [lintegral_prod _ hm_all.aemeasurable]
  have hinner_u : ∀ p : ℝ × ℝ,
      ∫⁻ u in Set.Ioo (-1 : ℝ) 1,
        ENNReal.ofReal (p.1 ^ 3) * (ENNReal.ofReal (Real.sin p.2 ^ 2) * H (Real.cos p.2, Real.sin p.2 * u)) ∂volume =
      ENNReal.ofReal (p.1 ^ 3) * (ENNReal.ofReal (Real.sin p.2 ^ 2) *
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos p.2, Real.sin p.2 * u) ∂volume) := by
    intro p
    have hm_u : Measurable (fun u : ℝ => H (Real.cos p.2, Real.sin p.2 * u)) :=
      hH.comp (measurable_const.prodMk (measurable_const.mul measurable_id))
    have hm_su : Measurable (fun u : ℝ => ENNReal.ofReal (Real.sin p.2 ^ 2) * H (Real.cos p.2, Real.sin p.2 * u)) :=
      measurable_const.mul hm_u
    rw [lintegral_const_mul _ hm_su, lintegral_const_mul _ hm_u]
  simp_rw [hinner_u]
  have hm_outer : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (p.1 ^ 3) * (ENNReal.ofReal (Real.sin p.2 ^ 2) *
        ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos p.2, Real.sin p.2 * u) ∂volume)) := by
    refine (ENNReal.measurable_ofReal.comp (continuous_fst.pow 3).measurable).mul ?_
    refine (ENNReal.measurable_ofReal.comp ((Real.continuous_sin.comp continuous_snd).pow 2).measurable).mul ?_
    have hm_pair : Measurable (fun q : ℝ × ℝ => H (Real.cos q.1, Real.sin q.1 * q.2)) :=
      hH.comp ((Real.continuous_cos.comp continuous_fst).measurable.prodMk
        ((Real.continuous_sin.comp continuous_fst).mul continuous_snd).measurable)
    exact (Measurable.lintegral_prod_right' hm_pair).comp measurable_snd
  rw [lintegral_prod _ hm_outer.aemeasurable]
  have hinner_phi : ∀ r : ℝ,
      ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ 3) * (ENNReal.ofReal (Real.sin φ ^ 2) *
          ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume) ∂volume =
      ENNReal.ofReal (r ^ 3) *
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin φ ^ 2) *
          ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume := by
    intro r
    have hm_phi : Measurable (fun φ : ℝ =>
        ENNReal.ofReal (Real.sin φ ^ 2) *
          ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume) :=
      (ENNReal.measurable_ofReal.comp (Real.continuous_sin.pow 2).measurable).mul
        (Measurable.lintegral_prod_right'
          (hH.comp ((Real.continuous_cos.comp continuous_fst).measurable.prodMk
            ((Real.continuous_sin.comp continuous_fst).mul continuous_snd).measurable)))
    exact lintegral_const_mul _ hm_phi
  simp_rw [hinner_phi]
  have hm_r3 : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3)) :=
    ENNReal.measurable_ofReal.comp (continuous_pow 3).measurable
  rw [lintegral_mul_const _ hm_r3]
  have hr3_val : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 3) ∂volume = ENNReal.ofReal (1 / 4) := by
    have hr3_int : IntegrableOn (fun r : ℝ => r ^ 3) (Set.Ioo 0 1) volume :=
      (continuous_pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hr3_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] fun r : ℝ => r ^ 3 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hr3_int hr3_nn,
        setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le zero_le_one]
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 4 / 4) (r ^ 3) r := by
      intro r _; convert (hasDerivAt_pow 4 r).div_const 4 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 3).intervalIntegrable (μ := volume) 0 1)]
    norm_num
  rw [hr3_val]
  have h4 : (4 : ENNReal) * ENNReal.ofReal (1 / 4) = 1 := by
    have : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
    rw [this, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc 4 * (ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal (1 / 4) *
        ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin φ ^ 2) *
          ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume))
      = (4 * ENNReal.ofReal (1 / 4)) * (ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin φ ^ 2) *
            ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume) := by ring
    _ = ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ φ in Set.Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin φ ^ 2) *
            ∫⁻ u in Set.Ioo (-1 : ℝ) 1, H (Real.cos φ, Real.sin φ * u) ∂volume ∂volume := by
        rw [h4, one_mul]

end SphereMarginal

section Cyl3D

private def cyl2 (p : X2) : X2 :=
  WithLp.toLp 2 ![p 0 * p 1, p 0 * Real.sqrt (1 - p 1 ^ 2)]

private def JMatCyl2 (p : X2) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := p 0; let u := p 1; let sq := Real.sqrt (1 - u ^ 2)
  Matrix.of
    ![![u, s],
      ![sq, -s * u / sq]]

private lemma det_JMatCyl2 (p : X2) (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (JMatCyl2 p).det = -(p 0 / Real.sqrt (1 - p 1 ^ 2)) := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  rw [Matrix.det_fin_two]
  simp only [JMatCyl2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hsq_pos.ne']
  linear_combination -(p 0 * Real.sq_sqrt h1u.le)

private def JCLMCyl2 (p : X2) : X2 →L[ℝ] X2 :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMatCyl2 p))

private lemma det_JCLMCyl2 (p : X2) (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    (JCLMCyl2 p).det = -(p 0 / Real.sqrt (1 - p 1 ^ 2)) := by
  change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMatCyl2 p)) = _
  rw [LinearMap.det_toLin]
  exact det_JMatCyl2 p hu

private lemma hasFDerivAt_cyl2 (p : X2) (hu : p 1 ∈ Set.Ioo (-1 : ℝ) 1) :
    HasFDerivAt cyl2 (JCLMCyl2 p) p := by
  have h1u : 0 < 1 - p 1 ^ 2 := by nlinarith [hu.1, hu.2]
  have hsq_pos : 0 < Real.sqrt (1 - p 1 ^ 2) := Real.sqrt_pos.mpr h1u
  let q0 : X2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let q1 : X2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hq0 : HasFDerivAt (fun w : X2 => w 0) q0 p := q0.hasFDerivAt
  have hq1 : HasFDerivAt (fun w : X2 => w 1) q1 p := q1.hasFDerivAt
  have hsq : HasFDerivAt (fun w : X2 => Real.sqrt (1 - w 1 ^ 2))
      ((-p 1 / Real.sqrt (1 - p 1 ^ 2)) • q1) p := by
    have hpow : HasFDerivAt (fun w : X2 => 1 - w 1 ^ 2) ((-(2 * p 1)) • q1) p := by
      have h := (hasFDerivAt_const (1 : ℝ) p).sub (hq1.pow 2)
      convert h using 1; ext h'; simp [pow_one]
    have hrt : HasFDerivAt (fun w : X2 => Real.sqrt (1 - w 1 ^ 2))
        ((1 / (2 * Real.sqrt (1 - p 1 ^ 2))) • ((-(2 * p 1)) • q1)) p := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_sqrt h1u.ne').comp_hasFDerivAt p hpow
    convert hrt using 1
    ext h'; simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [hsq_pos.ne']
  have h0 : HasFDerivAt (fun w : X2 => cyl2 w 0) (JMatCyl2 p 0 0 • q0 + JMatCyl2 p 0 1 • q1) p := by
    have hfn : (fun w : X2 => cyl2 w 0) = fun w => w 0 * w 1 := by ext w; rfl
    rw [hfn]
    convert hq0.mul hq1 using 1
    ext h'; simp [JMatCyl2, q0, q1]; ring
  have h1 : HasFDerivAt (fun w : X2 => cyl2 w 1) (JMatCyl2 p 1 0 • q0 + JMatCyl2 p 1 1 • q1) p := by
    have hfn : (fun w : X2 => cyl2 w 1) = fun w => w 0 * Real.sqrt (1 - w 1 ^ 2) := by ext w; rfl
    rw [hfn]
    convert hq0.mul hsq using 1
    ext h'; simp [JMatCyl2, q0, q1]; ring
  have hcomp_deriv : ∀ i : Fin 2,
      HasFDerivAt (fun w : X2 => cyl2 w i) (JMatCyl2 p i 0 • q0 + JMatCyl2 p i 1 • q1) p := by
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hpi := hasFDerivAt_pi.mpr hcomp_deriv
  let toX2 : (Fin 2 → ℝ) →L[ℝ] X2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt cyl2
      (toX2.comp (ContinuousLinearMap.pi fun i => JMatCyl2 p i 0 • q0 + JMatCyl2 p i 1 • q1)) p := by
    have h := toX2.hasFDerivAt.comp p hpi
    have hfn : toX2 ∘ (fun w i => cyl2 w i) = cyl2 := by ext w i; rfl
    rwa [hfn] at h
  convert hcomp using 1
  ext h' i
  have hlin : (JCLMCyl2 p h') i = ∑ j : Fin 2, JMatCyl2 p i j * h' j := by
    dsimp only [JCLMCyl2]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (JMatCyl2 p) h') i = _
    rw [Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr]
    fin_cases i <;> simp
  rw [hlin, Fin.sum_univ_two]
  simp only [toX2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.pi_apply,
    ContinuousLinearEquiv.coe_coe, add_apply, smul_apply, smul_eq_mul, q0, q1]
  fin_cases i <;> rfl

lemma lintegral_X3_cyl {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y : X3, F (‖y‖, y 0 / ‖y‖) ∂volume =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) *
          ∫⁻ u in Set.Ioo (-1 : ℝ) 1, F (s, u) ∂volume ∂volume := by
  let e1 : X3 ≃ᵐ ℝ × X2 :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))
  have hmp1 : MeasurePreserving e1 (volume : Measure X3) ((volume : Measure ℝ).prod (volume : Measure X2)) := by
    refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
    refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans ?_
    exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  have he1_symm : ∀ (a : ℝ) (w : X2), e1.symm (a, w) = WithLp.toLp 2 ![a, w 0, w 1] := by
    intro a w; ext i; fin_cases i <;> rfl
  rw [← hmp1.symm.lintegral_comp_emb e1.symm.measurableEmbedding]
  have hm1 : Measurable (fun p : ℝ × X2 => F (‖e1.symm p‖, (e1.symm p) 0 / ‖e1.symm p‖)) :=
    (hF.comp (continuous_norm.measurable.prodMk
      ((EuclideanSpace.proj (0 : Fin 3)).continuous.measurable.div continuous_norm.measurable))).comp
      e1.symm.measurable
  rw [lintegral_prod _ hm1.aemeasurable]
  have hinner : ∀ a : ℝ,
      ∫⁻ w : X2, F (‖e1.symm (a, w)‖, (e1.symm (a, w)) 0 / ‖e1.symm (a, w)‖) ∂volume =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal ρ *
            F (Real.sqrt (a ^ 2 + ρ ^ 2), a / Real.sqrt (a ^ 2 + ρ ^ 2)) ∂volume := by
    intro a
    let g : ℝ → ℝ≥0∞ := fun ρ => F (Real.sqrt (a ^ 2 + ρ ^ 2), a / Real.sqrt (a ^ 2 + ρ ^ 2))
    have hg : Measurable g :=
      hF.comp ((Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).measurable.prodMk
        (measurable_const.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2))).measurable))
    have hfun : (fun w : X2 => F (‖e1.symm (a, w)‖, (e1.symm (a, w)) 0 / ‖e1.symm (a, w)‖)) =
        fun w => g ‖w‖ := by
      funext w
      have hny : ‖e1.symm (a, w)‖ = Real.sqrt (a ^ 2 + ‖w‖ ^ 2) := by
        have hsq : ‖e1.symm (a, w)‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
          rw [he1_symm, norm_sq_X3, norm_sq_X2]; simp; ring
        rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
      have h0 : (e1.symm (a, w)) 0 = a := by rw [he1_symm]; rfl
      rw [hny, h0]
    rw [hfun, lintegral_X2_radial hg]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  -- Rewrite ℝ × Ioi 0 integral as X2 integral over upper half-plane H2 = {z | 0 < z 1}
  let H2 : Set X2 := {z : X2 | 0 < z 1}
  have hH2_meas : MeasurableSet H2 := (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet
  have h2d_eq : ∫⁻ a : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ * F (Real.sqrt (a ^ 2 + ρ ^ 2), a / Real.sqrt (a ^ 2 + ρ ^ 2)) ∂volume ∂volume =
      ∫⁻ z in H2, ENNReal.ofReal (z 1) * F (‖z‖, z 0 / ‖z‖) ∂volume := by
    rw [← lintegral_indicator hH2_meas]
    rw [← splitX2_measurePreserving.symm.lintegral_comp_emb splitX2.symm.measurableEmbedding]
    have hm2 : Measurable (fun p : ℝ × ℝ =>
        H2.indicator (fun z : X2 => ENNReal.ofReal (z 1) * F (‖z‖, z 0 / ‖z‖)) (splitX2.symm p)) :=
      (((ENNReal.measurable_ofReal.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable).mul
        (hF.comp (continuous_norm.measurable.prodMk
          ((EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.div continuous_norm.measurable)))).indicator hH2_meas).comp
        splitX2.symm.measurable
    rw [lintegral_prod _ hm2.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ => ?_
    have hnz : ‖splitX2.symm (a, ρ)‖ = Real.sqrt (a ^ 2 + ρ ^ 2) := by
      have hsq : ‖splitX2.symm (a, ρ)‖ ^ 2 = a ^ 2 + ρ ^ 2 := by
        rw [splitX2_symm_apply, norm_sq_X2]; simp
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    by_cases hρ : 0 < ρ
    · have hmem : splitX2.symm (a, ρ) ∈ H2 := by simp [H2, splitX2_symm_apply, hρ]
      rw [Set.indicator_of_mem hρ, Set.indicator_of_mem hmem, hnz]
      simp [splitX2_symm_apply]
    · have hmem : splitX2.symm (a, ρ) ∉ H2 := by simp [H2, splitX2_symm_apply, hρ]
      rw [Set.indicator_of_notMem hρ, Set.indicator_of_notMem hmem]
  rw [h2d_eq]
  -- Apply cyl2 change of variables on U2 = Ioi 0 × Ioo (-1) 1
  let U2 : Set X2 := splitX2.symm '' (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1)
  have hU2_meas : MeasurableSet U2 :=
    splitX2.symm.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioi.prod measurableSet_Ioo)
  have hImg2 : cyl2 '' U2 = H2 := by
    ext z
    constructor
    · rintro ⟨p, ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩, rfl⟩
      simp only [H2, Set.mem_setOf_eq, cyl2, splitX2_symm_apply, Matrix.cons_val_one]
      have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact mul_pos hs (Real.sqrt_pos.mpr h1u)
    · intro hz
      have hz1 : 0 < z 1 := hz
      have hnz_pos : 0 < ‖z‖ := by
        have hsq := norm_sq_X2 z
        nlinarith [sq_nonneg (z 0), norm_nonneg z]
      have hu_mem : z 0 / ‖z‖ ∈ Set.Ioo (-1 : ℝ) 1 := by
        have hsq := norm_sq_X2 z
        have hlt : z 0 ^ 2 < ‖z‖ ^ 2 := by nlinarith
        have habs : |z 0| < ‖z‖ := by nlinarith [abs_nonneg (z 0), sq_abs (z 0), hnz_pos]
        rw [abs_lt] at habs
        exact ⟨by rw [lt_div_iff₀ hnz_pos]; linarith, by rw [div_lt_iff₀ hnz_pos]; linarith⟩
      refine ⟨splitX2.symm (‖z‖, z 0 / ‖z‖), ⟨⟨‖z‖, z 0 / ‖z‖⟩, ⟨hnz_pos, hu_mem⟩, rfl⟩, ?_⟩
      ext i; fin_cases i
      · simp [cyl2, splitX2_symm_apply]; field_simp [hnz_pos.ne']
      · simp only [cyl2, splitX2_symm_apply]
        change ‖z‖ * Real.sqrt (1 - (z 0 / ‖z‖) ^ 2) = z 1
        have hsq := norm_sq_X2 z
        have h1 : 1 - (z 0 / ‖z‖) ^ 2 = (z 1 / ‖z‖) ^ 2 := by
          field_simp [hnz_pos.ne']; linarith
        rw [h1, Real.sqrt_sq (by positivity)]
        field_simp [hnz_pos.ne']
  have hInj2 : Set.InjOn cyl2 U2 := by
    rintro p₁ ⟨⟨s₁, u₁⟩, ⟨hs₁, hu₁⟩, rfl⟩ p₂ ⟨⟨s₂, u₂⟩, ⟨hs₂, hu₂⟩, rfl⟩ heq
    have hs₁_pos : 0 < s₁ := hs₁
    have hs₂_pos : 0 < s₂ := hs₂
    have hns : ∀ s u : ℝ, u ∈ Set.Ioo (-1 : ℝ) 1 → ‖cyl2 (splitX2.symm (s, u))‖ ^ 2 = s ^ 2 := by
      intro s u hu
      have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      rw [norm_sq_X2]; simp only [cyl2, splitX2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination s ^ 2 * Real.sq_sqrt h1u
    have hsq : s₁ ^ 2 = s₂ ^ 2 := by rw [← hns s₁ u₁ hu₁, ← hns s₂ u₂ hu₂, heq]
    have hs_eq : s₁ = s₂ := by nlinarith
    subst hs_eq
    have h0 := congr_arg (fun z : X2 => z 0) heq
    simp only [cyl2, splitX2_symm_apply, Matrix.cons_val_zero] at h0
    have hu_eq : u₁ = u₂ := mul_left_cancel₀ hs₁_pos.ne' h0
    subst hu_eq; rfl
  rw [← hImg2]
  have hcov2 := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure X2) hU2_meas
    (fun p hp => by
      rcases hp with ⟨⟨s, u⟩, ⟨_, hu⟩, rfl⟩
      exact (hasFDerivAt_cyl2 _ (by simpa [splitX2_symm_apply] using hu)).hasFDerivWithinAt)
    hInj2 (fun z => ENNReal.ofReal (z 1) * F (‖z‖, z 0 / ‖z‖))
  rw [hcov2]
  have hpre2 : splitX2.symm ⁻¹' U2 = Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1 :=
    Set.preimage_image_eq _ splitX2.symm.injective
  rw [← splitX2_measurePreserving.symm.setLIntegral_comp_preimage_emb splitX2.symm.measurableEmbedding _ U2, hpre2]
  have hcongr2 : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-1 : ℝ) 1,
      (fun q => ENNReal.ofReal |(JCLMCyl2 q).det| *
        (ENNReal.ofReal (cyl2 q 1) * F (‖cyl2 q‖, cyl2 q 0 / ‖cyl2 q‖))) (splitX2.symm p) =
      ENNReal.ofReal (p.1 ^ 2) * F (p.1, p.2) := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    have hs_pos : 0 < s := hs
    have h1u : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hsq_pos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr h1u
    have hdet := det_JCLMCyl2 (splitX2.symm (s, u)) (by simpa [splitX2_symm_apply] using hu)
    simp only [splitX2_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet ⊢
    rw [hdet, abs_neg, abs_of_pos (by positivity)]
    have hns : ‖cyl2 (WithLp.toLp 2 ![s, u])‖ = s := by
      have hsq : ‖cyl2 (WithLp.toLp 2 ![s, u])‖ ^ 2 = s ^ 2 := by
        rw [norm_sq_X2]; simp only [cyl2, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination s ^ 2 * Real.sq_sqrt h1u.le
      nlinarith [norm_nonneg (cyl2 (WithLp.toLp 2 ![s, u])), hs_pos]
    have hc0 : (cyl2 (WithLp.toLp 2 ![s, u])) 0 = s * u := rfl
    have hc1 : (cyl2 (WithLp.toLp 2 ![s, u])) 1 = s * Real.sqrt (1 - u ^ 2) := rfl
    rw [hns, hc0, hc1]
    have h0 : s * u / s = u := by field_simp [hs_pos.ne']
    rw [h0, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    have hprod : s / Real.sqrt (1 - u ^ 2) * (s * Real.sqrt (1 - u ^ 2)) = s ^ 2 := by
      field_simp [hsq_pos.ne']
    rw [hprod]
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr2,
      ← Measure.prod_restrict]
  have hm_f : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2) * F (p.1, p.2)) :=
    (ENNReal.measurable_ofReal.comp (continuous_fst.pow 2).measurable).mul hF
  rw [lintegral_prod _ hm_f.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
  dsimp only
  have hms : Measurable (fun u : ℝ => F (s, u)) := hF.comp (measurable_const.prodMk measurable_id)
  exact lintegral_const_mul _ hms

lemma lintegral_X3_radial {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y : X3, f ‖y‖ ∂volume =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 2) * f s ∂volume := by
  have h := lintegral_X3_cyl (F := fun p => f p.1) (hf.comp measurable_fst)
  dsimp only at h
  rw [h]
  have hinner : ∀ s : ℝ, ∫⁻ _ in Set.Ioo (-1 : ℝ) 1, f s ∂volume = ENNReal.ofReal 2 * f s := by
    intro s
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num; rw [mul_comm]
  simp_rw [hinner]
  have hrearr : (fun s : ℝ => ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal 2 * f s)) =
      fun s => ENNReal.ofReal 2 * (ENNReal.ofReal (s ^ 2) * f s) := by funext s; ring
  have hms : Measurable (fun s : ℝ => ENNReal.ofReal (s ^ 2) * f s) :=
    (ENNReal.measurable_ofReal.comp (continuous_pow 2).measurable).mul hf
  rw [hrearr, lintegral_const_mul _ hms,
      ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2; ring

end Cyl3D

end

end TfcRoute251
