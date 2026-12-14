import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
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

open MeasureTheory
open scoped Pointwise

noncomputable section

private abbrev X3 := EuclideanSpace ℝ (Fin 3)
private abbrev Y4 := EuclideanSpace ℝ (Fin 4)

private def vFun (x : X3) : ℝ :=
  1 / (1 + ‖x‖ ^ 2 / 100)

private def SFun (x : X3) : Y4 :=
  WithLp.toLp 2 ![vFun x * x 0 / 5, vFun x * x 1 / 5, vFun x * x 2 / 5, 2 * vFun x - 1]

private def pole4 : Y4 :=
  WithLp.toLp 2 ![0, 0, 0, -1]

private lemma norm_sq_X3 (x : X3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma norm_sq_Y4 (y : Y4) : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma vFun_pos (x : X3) : 0 < vFun x := by
  unfold vFun; positivity

private lemma vFun_den_pos (x : X3) : 0 < 1 + ‖x‖ ^ 2 / 100 := by positivity

private lemma norm_sq_SFun (x : X3) : ‖SFun x‖ ^ 2 = 1 := by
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

private lemma norm_SFun (x : X3) : ‖SFun x‖ = 1 := by
  have hsq : ‖SFun x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_SFun, one_pow]
  have hnn : 0 ≤ ‖SFun x‖ := norm_nonneg _
  nlinarith

private lemma SFun_mem_sphere (x : X3) : SFun x ∈ Metric.sphere (0 : Y4) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_SFun]

private lemma SFun_ne_pole (x : X3) : SFun x ≠ pole4 := by
  intro heq
  have h3 := congr_arg (fun y : Y4 => y 3) heq
  simp only [SFun, pole4, Matrix.cons_val] at h3
  linarith [vFun_pos x]

private lemma dist_sq_SFun (x y : X3) :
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

private lemma SFun_injective : Function.Injective SFun := by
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

private lemma range_SFun : Set.range SFun = Metric.sphere (0 : Y4) 1 \ {pole4} := by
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

private lemma continuous_SFun : Continuous SFun := by
  have hv_cont : Continuous vFun := by
    unfold vFun
    exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 100))
      fun x => (vFun_den_pos x).ne'
  have hpi : Continuous (fun x : X3 => ![vFun x * x 0 / 5, vFun x * x 1 / 5, vFun x * x 2 / 5, 2 * vFun x - 1]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (hv_cont.mul (EuclideanSpace.proj (0 : Fin 3)).continuous).div_const 5
    · exact (hv_cont.mul (EuclideanSpace.proj (1 : Fin 3)).continuous).div_const 5
    · exact (hv_cont.mul (EuclideanSpace.proj (2 : Fin 3)).continuous).div_const 5
    · exact (continuous_const.mul hv_cont).sub continuous_const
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

theorem Conjectures.Tfc.V2F3 : (by
    classical
    exact
      let X := EuclideanSpace ℝ (Fin 3)
      let Y := EuclideanSpace ℝ (Fin 4)
      let μ := MeasureTheory.Measure.map (fun z : Metric.sphere (0:Y) 1 => (z:Y)) (MeasureTheory.volume : MeasureTheory.Measure Y).toSphere
      let v := fun (x : X) => 1/(1+‖x‖^2/100)
      let S := fun (x : X) => (WithLp.toLp 2 ![v x * x 0 / 5, v x * x 1 / 5,
        v x * x 2 / 5, 2*v x - 1] : Y)
      let pole : Y := WithLp.toLp 2 ![0, 0, 0, -1]
      let T := fun (f : Y → ℝ) (s : Y) => ∫ t, f t / (2*Real.pi^2*‖s-t‖^2) ∂μ
      Set.range S = Metric.sphere (0:Y) 1 \ {pole} ∧ μ {pole} = 0 ∧
      μ Set.univ = ENNReal.ofReal (2*Real.pi^2) ∧
      MeasureTheory.Measure.map S (MeasureTheory.volume.withDensity (fun x => ENNReal.ofReal (v x ^ 3 / 125))) = μ ∧
      (∀ x y, ‖S x - S y‖^2 = (4/100:ℝ)*v x*v y*‖x-y‖^2) ∧
      ∀ f W : Y → ℝ, Measurable f → Measurable W →
        (∃ B : ℝ, ∀ s ∈ Metric.sphere (0:Y) 1, |f s| ≤ B ∧ |W s| ≤ B) →
        let ρ := fun (x : X) => v x ^ 2 * f (S x) / 5
        let V := fun (x : X) => v x * W (S x)
        ((∀ x, V x = ∫ y, ρ y / (2*Real.pi^2*‖x-y‖^2)) ↔
          (∀ s ∈ Metric.sphere (0:Y) 1 \ {pole}, W s = T f s)) ∧
        (∫ x, V x * ρ x) = 25 * ∫ s, W s * f s ∂μ) := by
  intro X Y μ v S pole T
  have hv_eq : v = vFun := rfl
  have hS_eq : S = SFun := rfl
  have hpole_eq : pole = pole4 := rfl
  -- Conjunct 1: Set.range S = Metric.sphere 0 1 \ {pole}
  have hrange : Set.range S = Metric.sphere (0 : Y) 1 \ {pole} := range_SFun
  -- Conjunct 2: μ {pole} = 0
  have hpole_mem : pole ∈ Metric.sphere (0 : Y) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖pole‖ ^ 2 = 1 := by
      rw [hpole_eq, norm_sq_Y4]; simp [pole4]
    nlinarith [norm_nonneg pole]
  have hμ_pole : μ {pole} = 0 := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton pole)]
    have hpre : ((Subtype.val : Metric.sphere (0 : Y) 1 → Y) ⁻¹' {pole}) = {⟨pole, hpole_mem⟩} := by
      ext z; simp [Subtype.ext_iff]
    rw [hpre, Measure.toSphere_apply' volume (measurableSet_singleton _)]
    have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Y) 1 → Y) '' {⟨pole, hpole_mem⟩}) ⊆
        (Submodule.span ℝ ({pole} : Set Y) : Set Y) := by
      rintro y ⟨r, _, z, hz, rfl⟩
      simp only [Set.image_singleton, Set.mem_singleton_iff] at hz
      subst hz
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton pole))
    have hne_top : Submodule.span ℝ ({pole} : Set Y) ≠ ⊤ := by
      intro htop
      have hdim1 : Module.finrank ℝ (Submodule.span ℝ ({pole} : Set Y)) ≤ 1 := by
        simpa using finrank_span_le_card ({pole} : Set Y)
      have hdim4 : Module.finrank ℝ (Submodule.span ℝ ({pole} : Set Y)) = 4 := by
        rw [htop, finrank_top, finrank_euclideanSpace_fin]
      omega
    have hvol0 : (volume : Measure Y) (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Y) 1 → Y) '' {⟨pole, hpole_mem⟩})) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top)
    rw [hvol0, mul_zero]
  -- Conjunct 3: μ Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2)
  have hμ_univ : μ Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    dsimp only [μ]
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ,
        Measure.toSphere_apply_univ, finrank_euclideanSpace_fin, EuclideanSpace.volume_ball]
    simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
    have hgam : Real.Gamma ((4 : ℕ) / 2 + 1) = 2 := by
      have h3 : ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
      rw [h3, Real.Gamma_nat_eq_factorial]
      norm_num
    have hpi4 : Real.sqrt Real.pi ^ 4 = Real.pi ^ 2 := by
      have h2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
      calc Real.sqrt Real.pi ^ 4 = (Real.sqrt Real.pi ^ 2) ^ 2 := by ring
        _ = Real.pi ^ 2 := by rw [h2]
    rw [hgam, hpi4]
    have h4 : ((4 : ℕ) : ENNReal) = ENNReal.ofReal 4 := by norm_num
    rw [h4, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  -- Conjunct 5: conformal distance identity
  have hdist : ∀ x y, ‖S x - S y‖ ^ 2 = (4 / 100 : ℝ) * v x * v y * ‖x - y‖ ^ 2 := dist_sq_SFun
  -- Conjunct 4: pushforward measure identity
  have hmap : Measure.map S (volume.withDensity (fun x => ENNReal.ofReal (v x ^ 3 / 125))) = μ := by
    refine Measure.ext fun A hA => ?_
    have hS_meas : Measurable S := by rw [hS_eq]; exact continuous_SFun.measurable
    rw [Measure.map_apply hS_meas hA]
    let E : Set X3 := S ⁻¹' A
    have hE : MeasurableSet E := hS_meas hA
    have hμA : μ A = 4 * (volume : Measure Y4) (Set.Ioo (0 : ℝ) 1 • (A ∩ (Metric.sphere (0 : Y4) 1 \ {pole}))) := by
      have hdiff : μ A = μ (A \ {pole}) := (measure_sdiff_null hμ_pole).symm
      dsimp only [μ] at hdiff ⊢
      rw [hdiff, Measure.map_apply measurable_subtype_coe (hA.diff (measurableSet_singleton pole)),
          Measure.toSphere_apply' volume (measurable_subtype_coe (hA.diff (measurableSet_singleton pole)))]
      rw [finrank_euclideanSpace_fin]
      congr 2
      have hset : ((Subtype.val : Metric.sphere (0 : Y4) 1 → Y4) ''
          ((Subtype.val : Metric.sphere (0 : Y4) 1 → Y4) ⁻¹' (A \ {pole}))) =
          A ∩ (Metric.sphere (0 : Y4) 1 \ {pole}) := by
        ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_inter_iff, Subtype.exists, exists_and_right, exists_eq_right]
        tauto
      rw [hset]
    -- Compute volume (Set.Ioo 0 1 • (A ∩ (sphere 0 1 \ {pole}))) via Jacobian of PsiFun
    let U : Set Y4 := splitEquiv.symm '' (Set.Ioo (0 : ℝ) 1 ×ˢ E)
    have hU_meas : MeasurableSet U :=
      splitEquiv.symm.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo.prod hE)
    have hPsi_img : PsiFun '' U = Set.Ioo (0 : ℝ) 1 • (A ∩ (Metric.sphere (0 : Y4) 1 \ {pole})) := by
      ext y
      constructor
      · rintro ⟨u, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
        refine ⟨r, hr, S x, ⟨hx, SFun_mem_sphere x, SFun_ne_pole x⟩, ?_⟩
        simp only [PsiFun, splitEquiv_symm_apply_3, xOf_splitEquiv_symm, hS_eq]
      · rintro ⟨r, hr, s, ⟨hsA, hs_sph, hs_ne⟩, rfl⟩
        have hs_ran : s ∈ Set.range S := by rw [hrange]; exact ⟨hs_sph, hs_ne⟩
        rcases hs_ran with ⟨x, rfl⟩
        refine ⟨splitEquiv.symm (r, x), ⟨⟨r, x⟩, ⟨hr, hsA⟩, rfl⟩, ?_⟩
        simp only [PsiFun, splitEquiv_symm_apply_3, xOf_splitEquiv_symm, hS_eq]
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
        ENNReal.ofReal (1 / 4) * (volume.withDensity (fun x => ENNReal.ofReal (v x ^ 3 / 125))) E := by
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
      have hmeas_f : Measurable (fun p : ℝ × X3 => ENNReal.ofReal (p.1 ^ 3 * vFun p.2 ^ 3 / 125)) := by
        have hv_cont : Continuous vFun := by
          unfold vFun
          exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 100))
            fun x => (vFun_den_pos x).ne'
        exact ENNReal.measurable_ofReal.comp
          ((((continuous_fst.pow 3).mul ((hv_cont.comp continuous_snd).pow 3)).div_const 125).measurable)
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
        exact lintegral_const_mul _ (by
          have hv_cont : Continuous vFun := by
            unfold vFun
            exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 100))
              fun x => (vFun_den_pos x).ne'
          exact ENNReal.measurable_ofReal.comp ((hv_cont.pow 3).div_const 125).measurable)
      have hm_r3 : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ 3)) :=
        ENNReal.measurable_ofReal.comp (continuous_pow 3).measurable
      rw [setLIntegral_congr_fun measurableSet_Ioo hsplit, lintegral_mul_const _ hm_r3]
      rw [withDensity_apply _ hE]
      congr 1
      have hr3_int : IntegrableOn (fun r : ℝ => r ^ 3) (Set.Ioo 0 1) volume :=
        (continuous_pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hr3_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] fun r : ℝ => r ^ 3 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
        have hr0 : 0 < r := hr.1
        positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hr3_int hr3_nn,
          setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le zero_le_one]
      have hval : ∫ r in (0 : ℝ)..1, r ^ 3 = 1 / 4 := by
        have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => t ^ 4 / 4) (r ^ 3) r := by
          intro r _; convert (hasDerivAt_pow 4 r).div_const 4 using 1; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 3).intervalIntegrable 0 1)]
        norm_num
      rw [hval]
    rw [hμA, ← hPsi_img, hvol_eq, hlint_prod, ← mul_assoc]
    have h4 : (4 : ENNReal) * ENNReal.ofReal (1 / 4) = 1 := by
      have : (4 : ENNReal) = ENNReal.ofReal 4 := by norm_num
      rw [this, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [h4, one_mul]
  -- Conjuncts 6 & 7: Integral transport for measurable bounded f, W
  refine ⟨hrange, hμ_pole, hμ_univ, hmap, hdist, ?_⟩
  intro f W hf hW _ ρ V
  have hv_cont : Continuous v := by
    rw [hv_eq]; unfold vFun
    exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 100))
      fun x => (vFun_den_pos x).ne'
  have hdens_meas : Measurable (fun x : X => ENNReal.ofReal (v x ^ 3 / 125)) :=
    ENNReal.measurable_ofReal.comp ((hv_cont.pow 3).div_const 125).measurable
  have hdens_lt : ∀ᵐ x ∂(volume : Measure X), ENNReal.ofReal (v x ^ 3 / 125) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hS_meas : Measurable S := by rw [hS_eq]; exact continuous_SFun.measurable
  have hT_eq : ∀ x : X, ∫ y : X, ρ y / (2 * Real.pi ^ 2 * ‖x - y‖ ^ 2) = v x * T f (S x) := by
    intro x
    dsimp only [T]
    rw [← hmap]
    have hg_meas : Measurable (fun t : Y => f t / (2 * Real.pi ^ 2 * ‖S x - t‖ ^ 2)) :=
      hf.div (measurable_const.mul ((continuous_const.sub continuous_id).norm.pow 2).measurable)
    rw [integral_map hS_meas.aemeasurable hg_meas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
        ← integral_const_mul]
    congr 1; ext y
    have hdens_nn : 0 ≤ v y ^ 3 / 125 := by have := vFun_pos y; positivity
    rw [ENNReal.toReal_ofReal hdens_nn, smul_eq_mul, hdist x y]
    dsimp only [ρ]
    by_cases hxy : ‖x - y‖ = 0
    · simp [hxy]
    · have hvx : v x ≠ 0 := (vFun_pos x).ne'
      have hvy : v y ≠ 0 := (vFun_pos y).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hvx, hvy, hpi, hxy]
      ring
  constructor
  · constructor
    · intro hV s hs
      have hs_ran : s ∈ Set.range S := by rwa [hrange]
      rcases hs_ran with ⟨x, rfl⟩
      have hx := hV x
      rw [hT_eq x] at hx
      exact mul_left_cancel₀ (vFun_pos x).ne' hx
    · intro hW x
      rw [hT_eq x]
      have hSx : S x ∈ Metric.sphere (0 : Y) 1 \ {pole} := ⟨SFun_mem_sphere x, SFun_ne_pole x⟩
      dsimp only [V]
      rw [hW (S x) hSx]
  · rw [← hmap]
    have hWf_meas : Measurable (fun s : Y => W s * f s) := hW.mul hf
    rw [integral_map hS_meas.aemeasurable hWf_meas.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt,
        ← integral_const_mul]
    congr 1; ext x
    have hdens_nn : 0 ≤ v x ^ 3 / 125 := by have := vFun_pos x; positivity
    rw [ENNReal.toReal_ofReal hdens_nn, smul_eq_mul]
    dsimp only [V, ρ]
    ring

end
