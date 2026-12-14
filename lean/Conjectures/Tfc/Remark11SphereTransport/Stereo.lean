import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped Pointwise BigOperators Matrix

noncomputable section

namespace TfcRemark11SphereAux

/-! ### Section 1: Stereographic Projection Geometry and Jacobian -/

abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

def OmegaFun (N : ℕ) (x : Euc N) : ℝ :=
  2 / (1 + ‖x‖ ^ (2 : ℕ))

def omegaFun (N : ℕ) (x : Euc N) : Euc (N + 1) :=
  WithLp.toLp 2
    (Fin.lastCases ((1 - ‖x‖ ^ (2 : ℕ)) / (1 + ‖x‖ ^ (2 : ℕ)))
      (fun i : Fin N => 2 * x i / (1 + ‖x‖ ^ (2 : ℕ))))

def southPole (N : ℕ) : Euc (N + 1) :=
  WithLp.toLp 2 (Fin.lastCases (-1 : ℝ) (fun _ : Fin N => (0 : ℝ)))

def northPole (N : ℕ) : Euc (N + 1) :=
  WithLp.toLp 2 (Fin.lastCases (1 : ℝ) (fun _ : Fin N => (0 : ℝ)))

lemma norm_sq_euc {N : ℕ} (x : Euc N) : ‖x‖ ^ (2 : ℕ) = ∑ i : Fin N, (x i) ^ (2 : ℕ) := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

lemma OmegaFun_den_pos {N : ℕ} (x : Euc N) : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by
  positivity

lemma OmegaFun_pos {N : ℕ} (x : Euc N) : 0 < OmegaFun N x := by
  unfold OmegaFun
  positivity

lemma OmegaFun_mul_den {N : ℕ} (x : Euc N) : OmegaFun N x * (1 + ‖x‖ ^ (2 : ℕ)) = 2 := by
  unfold OmegaFun
  exact div_mul_cancel₀ 2 (OmegaFun_den_pos x).ne'

lemma omegaFun_castSucc {N : ℕ} (x : Euc N) (i : Fin N) :
    omegaFun N x i.castSucc = OmegaFun N x * x i := by
  simp only [omegaFun, OmegaFun, Fin.lastCases_castSucc]
  ring

lemma omegaFun_last {N : ℕ} (x : Euc N) :
    omegaFun N x (Fin.last N) = OmegaFun N x - 1 := by
  simp only [omegaFun, OmegaFun, Fin.lastCases_last]
  have hd : 1 + ‖x‖ ^ (2 : ℕ) ≠ 0 := (OmegaFun_den_pos x).ne'
  field_simp [hd]
  ring

lemma omegaFun_zero {N : ℕ} : omegaFun N 0 = northPole N := by
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [omegaFun, northPole]
  · simp [omegaFun, northPole]

lemma norm_sq_omegaFun {N : ℕ} (x : Euc N) : ‖omegaFun N x‖ ^ (2 : ℕ) = 1 := by
  rw [norm_sq_euc, Fin.sum_univ_castSucc]
  simp_rw [omegaFun_castSucc, omegaFun_last]
  have hsum : ∑ i : Fin N, (OmegaFun N x * x i) ^ (2 : ℕ) = OmegaFun N x ^ (2 : ℕ) * ‖x‖ ^ (2 : ℕ) := by
    rw [norm_sq_euc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hmul : OmegaFun N x * (1 + ‖x‖ ^ (2 : ℕ)) = 2 := OmegaFun_mul_den x
  nlinarith

lemma norm_omegaFun {N : ℕ} (x : Euc N) : ‖omegaFun N x‖ = 1 := by
  have hsq : ‖omegaFun N x‖ ^ (2 : ℕ) = 1 := norm_sq_omegaFun x
  have hnn : 0 ≤ ‖omegaFun N x‖ := norm_nonneg _
  nlinarith

lemma omegaFun_mem_sphere {N : ℕ} (x : Euc N) :
    omegaFun N x ∈ Metric.sphere (0 : Euc (N + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_omegaFun]

lemma norm_southPole {N : ℕ} : ‖southPole N‖ = 1 := by
  have hsq : ‖southPole N‖ ^ (2 : ℕ) = 1 := by
    rw [norm_sq_euc, Fin.sum_univ_castSucc]
    simp [southPole]
  have hnn : 0 ≤ ‖southPole N‖ := norm_nonneg _
  nlinarith

lemma southPole_mem_sphere {N : ℕ} : southPole N ∈ Metric.sphere (0 : Euc (N + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_southPole]

lemma norm_northPole {N : ℕ} : ‖northPole N‖ = 1 := by
  rw [← omegaFun_zero]
  exact norm_omegaFun 0

lemma northPole_mem_sphere {N : ℕ} : northPole N ∈ Metric.sphere (0 : Euc (N + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_northPole]

lemma omegaFun_ne_southPole {N : ℕ} (x : Euc N) : omegaFun N x ≠ southPole N := by
  intro heq
  have hlast := congr_arg (fun z : Euc (N + 1) => z (Fin.last N)) heq
  rw [omegaFun_last] at hlast
  simp only [southPole, Fin.lastCases_last] at hlast
  linarith [OmegaFun_pos x]

lemma dist_sq_omegaFun {N : ℕ} (x y : Euc N) :
    ‖omegaFun N x - omegaFun N y‖ ^ (2 : ℕ) = OmegaFun N x * OmegaFun N y * ‖x - y‖ ^ (2 : ℕ) := by
  rw [norm_sq_euc, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, omegaFun_castSucc, omegaFun_last]
  have hdiff : ‖x - y‖ ^ (2 : ℕ) = ‖x‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ) - 2 * ∑ i : Fin N, x i * y i := by
    rw [norm_sq_euc, norm_sq_euc, norm_sq_euc]
    have h1 : ∀ i : Fin N, ((x - y) i) ^ (2 : ℕ) = (x i) ^ (2 : ℕ) + (y i) ^ (2 : ℕ) - 2 * (x i * y i) := by
      intro i; simp [PiLp.sub_apply]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : ∑ i : Fin N, (OmegaFun N x * x i - OmegaFun N y * y i) ^ (2 : ℕ) =
      OmegaFun N x ^ (2 : ℕ) * ‖x‖ ^ (2 : ℕ) + OmegaFun N y ^ (2 : ℕ) * ‖y‖ ^ (2 : ℕ) -
        2 * OmegaFun N x * OmegaFun N y * ∑ i : Fin N, x i * y i := by
    rw [norm_sq_euc, norm_sq_euc]
    have h1 : ∀ i : Fin N, (OmegaFun N x * x i - OmegaFun N y * y i) ^ (2 : ℕ) =
        OmegaFun N x ^ (2 : ℕ) * (x i) ^ (2 : ℕ) + OmegaFun N y ^ (2 : ℕ) * (y i) ^ (2 : ℕ) -
          2 * OmegaFun N x * OmegaFun N y * (x i * y i) := fun i => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum, hdiff]
  have hx : OmegaFun N x * ‖x‖ ^ (2 : ℕ) = 2 - OmegaFun N x := by linarith [OmegaFun_mul_den x]
  have hy : OmegaFun N y * ‖y‖ ^ (2 : ℕ) = 2 - OmegaFun N y := by linarith [OmegaFun_mul_den y]
  have hx2 : OmegaFun N x ^ (2 : ℕ) * ‖x‖ ^ (2 : ℕ) = 2 * OmegaFun N x - OmegaFun N x ^ (2 : ℕ) := by
    calc OmegaFun N x ^ (2 : ℕ) * ‖x‖ ^ (2 : ℕ) = OmegaFun N x * (OmegaFun N x * ‖x‖ ^ (2 : ℕ)) := by ring
      _ = OmegaFun N x * (2 - OmegaFun N x) := by rw [hx]
      _ = 2 * OmegaFun N x - OmegaFun N x ^ (2 : ℕ) := by ring
  have hy2 : OmegaFun N y ^ (2 : ℕ) * ‖y‖ ^ (2 : ℕ) = 2 * OmegaFun N y - OmegaFun N y ^ (2 : ℕ) := by
    calc OmegaFun N y ^ (2 : ℕ) * ‖y‖ ^ (2 : ℕ) = OmegaFun N y * (OmegaFun N y * ‖y‖ ^ (2 : ℕ)) := by ring
      _ = OmegaFun N y * (2 - OmegaFun N y) := by rw [hy]
      _ = 2 * OmegaFun N y - OmegaFun N y ^ (2 : ℕ) := by ring
  have hxy : OmegaFun N x * OmegaFun N y * (‖x‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ)) =
      OmegaFun N y * (2 - OmegaFun N x) + OmegaFun N x * (2 - OmegaFun N y) := by
    calc OmegaFun N x * OmegaFun N y * (‖x‖ ^ (2 : ℕ) + ‖y‖ ^ (2 : ℕ))
        = OmegaFun N y * (OmegaFun N x * ‖x‖ ^ (2 : ℕ)) + OmegaFun N x * (OmegaFun N y * ‖y‖ ^ (2 : ℕ)) := by ring
      _ = OmegaFun N y * (2 - OmegaFun N x) + OmegaFun N x * (2 - OmegaFun N y) := by rw [hx, hy]
  rw [hx2, hy2]
  linarith

lemma omegaFun_injective {N : ℕ} : Function.Injective (omegaFun N) := by
  intro x y hxy
  have hd := dist_sq_omegaFun x y
  rw [hxy, sub_self, norm_zero, zero_pow two_ne_zero] at hd
  have hpos : OmegaFun N x * OmegaFun N y ≠ 0 :=
    mul_ne_zero (OmegaFun_pos x).ne' (OmegaFun_pos y).ne'
  have hn0 : ‖x - y‖ ^ (2 : ℕ) = 0 := by
    rcases mul_eq_zero.mp hd.symm with hc | hn
    · exact absurd hc hpos
    · exact hn
  have hn : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

lemma range_omegaFun {N : ℕ} :
    Set.range (omegaFun N) = Metric.sphere (0 : Euc (N + 1)) 1 \ {southPole N} := by
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨omegaFun_mem_sphere x, omegaFun_ne_southPole x⟩
  · rintro ⟨hs_sph, hs_ne⟩
    have hns : ‖s‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hs_sph
    have hns2 : (∑ i : Fin N, (s i.castSucc) ^ (2 : ℕ)) + (s (Fin.last N)) ^ (2 : ℕ) = 1 := by
      have h := norm_sq_euc s
      rw [Fin.sum_univ_castSucc] at h
      rw [← h, hns, one_pow]
    have hsl_ne : s (Fin.last N) ≠ -1 := by
      intro hl
      have hsum0 : ∑ i : Fin N, (s i.castSucc) ^ (2 : ℕ) = 0 := by nlinarith
      have hzero : ∀ i : Fin N, s i.castSucc = 0 := by
        intro i
        have hsq0 : (s i.castSucc) ^ (2 : ℕ) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (s j.castSucc)).mp hsum0 i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq0
      apply hs_ne
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [southPole] using hl
      · simpa [southPole] using hzero j
    have h1ps : 0 < 1 + s (Fin.last N) := by
      have hsum_nn : 0 ≤ ∑ i : Fin N, (s i.castSucc) ^ (2 : ℕ) :=
        Finset.sum_nonneg fun j _ => sq_nonneg _
      have hle : (s (Fin.last N)) ^ (2 : ℕ) ≤ 1 := by linarith
      have hge : -1 ≤ s (Fin.last N) := by nlinarith
      exact by linarith [lt_of_le_of_ne hge hsl_ne.symm]
    let x : Euc N := WithLp.toLp 2 (fun i : Fin N => s i.castSucc / (1 + s (Fin.last N)))
    refine ⟨x, ?_⟩
    have hnx2 : ‖x‖ ^ (2 : ℕ) = (1 - (s (Fin.last N)) ^ (2 : ℕ)) / (1 + s (Fin.last N)) ^ (2 : ℕ) := by
      rw [norm_sq_euc]
      have h1 : ∑ i : Fin N, (x i) ^ (2 : ℕ) =
          (∑ i : Fin N, (s i.castSucc) ^ (2 : ℕ)) / (1 + s (Fin.last N)) ^ (2 : ℕ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [x]
        rw [div_pow]
      rw [h1]
      have h2 : ∑ i : Fin N, (s i.castSucc) ^ (2 : ℕ) = 1 - (s (Fin.last N)) ^ (2 : ℕ) := by linarith
      rw [h2]
    have hOm : OmegaFun N x = 1 + s (Fin.last N) := by
      unfold OmegaFun
      rw [hnx2]
      have hd : 1 + s (Fin.last N) ≠ 0 := h1ps.ne'
      have hden : 1 + (1 - (s (Fin.last N)) ^ (2 : ℕ)) / (1 + s (Fin.last N)) ^ (2 : ℕ) =
          2 / (1 + s (Fin.last N)) := by
        field_simp [hd]; ring
      rw [hden]
      field_simp [hd]
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [omegaFun_last, hOm]; ring
    · rw [omegaFun_castSucc, hOm]
      simp only [x]
      exact mul_div_cancel₀ (s j.castSucc) h1ps.ne'

lemma continuous_OmegaFun {N : ℕ} : Continuous (OmegaFun N) := by
  unfold OmegaFun
  exact continuous_const.div (continuous_const.add (continuous_norm.pow 2))
    fun x => (OmegaFun_den_pos x).ne'

lemma continuous_omegaFun {N : ℕ} : Continuous (omegaFun N) := by
  have hpi : ∀ i : Fin (N + 1), Continuous (fun x : Euc N => (omegaFun N x) i) := fun i =>
    Fin.lastCases (motive := fun i => Continuous (fun x : Euc N => (omegaFun N x) i))
      (by
        simp_rw [omegaFun_last]
        exact continuous_OmegaFun.sub continuous_const)
      (fun j => by
        simp_rw [omegaFun_castSucc]
        exact continuous_OmegaFun.mul (EuclideanSpace.proj j).continuous)
      i
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp (continuous_pi hpi)

def xOf (N : ℕ) (u : Euc (N + 1)) : Euc N :=
  WithLp.toLp 2 (fun i : Fin N => u i.castSucc)

def PsiFun (N : ℕ) (u : Euc (N + 1)) : Euc (N + 1) :=
  u (Fin.last N) • omegaFun N (xOf N u)

def JMat (N : ℕ) (u : Euc (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  let r : ℝ := u (Fin.last N)
  let x : Euc N := xOf N u
  let v : ℝ := OmegaFun N x
  Matrix.of fun a b =>
    Fin.lastCases
      (Fin.lastCases (v - 1) (fun j : Fin N => -r * v ^ (2 : ℕ) * x j) b)
      (fun i : Fin N =>
        Fin.lastCases (v * x i)
          (fun j : Fin N => r * (v * (if i = j then 1 else 0) - v ^ (2 : ℕ) * x i * x j)) b)
      a

lemma JMat_transpose_mul_self (N : ℕ) (u : Euc (N + 1)) :
    (JMat N u)ᵀ * JMat N u =
      Matrix.diagonal (Fin.lastCases (1 : ℝ) (fun _ : Fin N => (u (Fin.last N) * OmegaFun N (xOf N u)) ^ (2 : ℕ))) := by
  let r : ℝ := u (Fin.last N)
  let x : Euc N := xOf N u
  let v : ℝ := OmegaFun N x
  have hvx : v * (1 + ‖x‖ ^ (2 : ℕ)) = 2 := OmegaFun_mul_den x
  ext a b
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun j => ?_) a <;> refine Fin.lastCases ?_ (fun m => ?_) b
  · -- (last, last)
    simp only [Matrix.transpose_apply, JMat, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply_eq]
    have hsum : ∑ k : Fin N, (v * x k) * (v * x k) = v ^ (2 : ℕ) * ‖x‖ ^ (2 : ℕ) := by
      rw [norm_sq_euc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    change (∑ k : Fin N, (v * x k) * (v * x k)) + (v - 1) * (v - 1) = 1
    rw [hsum]
    nlinarith
  · -- (last, m.castSucc)
    simp only [Matrix.transpose_apply, JMat, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last m).symm]
    change (∑ k : Fin N, (v * x k) * (r * (v * (if k = m then 1 else 0) - v ^ (2 : ℕ) * x k * x m))) +
        (v - 1) * (-r * v ^ (2 : ℕ) * x m) = 0
    have hsplit : ∑ k : Fin N, (v * x k) * (r * (v * (if k = m then 1 else 0) - v ^ (2 : ℕ) * x k * x m)) =
        (∑ k : Fin N, if k = m then r * v ^ (2 : ℕ) * x k else 0) -
          r * v ^ (3 : ℕ) * x m * ‖x‖ ^ (2 : ℕ) := by
      rw [norm_sq_euc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m)]
    calc r * v ^ (2 : ℕ) * x m - r * v ^ (3 : ℕ) * x m * ‖x‖ ^ (2 : ℕ) + (v - 1) * (-r * v ^ (2 : ℕ) * x m)
        = r * v ^ (2 : ℕ) * x m * (2 - v * (1 + ‖x‖ ^ (2 : ℕ))) := by ring
      _ = 0 := by rw [hvx]; ring
  · -- (j.castSucc, last)
    simp only [Matrix.transpose_apply, JMat, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply_ne _ (Fin.castSucc_ne_last j)]
    change (∑ k : Fin N, (r * (v * (if k = j then 1 else 0) - v ^ (2 : ℕ) * x k * x j)) * (v * x k)) +
        (-r * v ^ (2 : ℕ) * x j) * (v - 1) = 0
    have hsplit : ∑ k : Fin N, (r * (v * (if k = j then 1 else 0) - v ^ (2 : ℕ) * x k * x j)) * (v * x k) =
        (∑ k : Fin N, if k = j then r * v ^ (2 : ℕ) * x k else 0) -
          r * v ^ (3 : ℕ) * x j * ‖x‖ ^ (2 : ℕ) := by
      rw [norm_sq_euc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    rw [hsplit, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    calc r * v ^ (2 : ℕ) * x j - r * v ^ (3 : ℕ) * x j * ‖x‖ ^ (2 : ℕ) + (-r * v ^ (2 : ℕ) * x j) * (v - 1)
        = r * v ^ (2 : ℕ) * x j * (2 - v * (1 + ‖x‖ ^ (2 : ℕ))) := by ring
      _ = 0 := by rw [hvx]; ring
  · -- (j.castSucc, m.castSucc)
    simp only [Matrix.transpose_apply, JMat, Matrix.of_apply, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply, Fin.castSucc_inj]
    change (∑ k : Fin N,
          (r * (v * (if k = j then 1 else 0) - v ^ (2 : ℕ) * x k * x j)) *
          (r * (v * (if k = m then 1 else 0) - v ^ (2 : ℕ) * x k * x m))) +
        (-r * v ^ (2 : ℕ) * x j) * (-r * v ^ (2 : ℕ) * x m) =
        if j = m then (r * v) ^ (2 : ℕ) else 0
    have hterm : ∀ k : Fin N,
        (r * (v * (if k = j then 1 else 0) - v ^ (2 : ℕ) * x k * x j)) *
        (r * (v * (if k = m then 1 else 0) - v ^ (2 : ℕ) * x k * x m)) =
        (if k = j then if k = m then (r * v) ^ (2 : ℕ) else 0 else 0) -
          (if k = j then r ^ (2 : ℕ) * v ^ (3 : ℕ) * x k * x m else 0) -
          (if k = m then r ^ (2 : ℕ) * v ^ (3 : ℕ) * x k * x j else 0) +
          r ^ (2 : ℕ) * v ^ (4 : ℕ) * x j * x m * (x k) ^ (2 : ℕ) := by
      intro k; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin N, if k = j then if k = m then (r * v) ^ (2 : ℕ) else 0 else 0) =
        if j = m then (r * v) ^ (2 : ℕ) else 0 := by
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    have hs2 : (∑ k : Fin N, if k = j then r ^ (2 : ℕ) * v ^ (3 : ℕ) * x k * x m else 0) =
        r ^ (2 : ℕ) * v ^ (3 : ℕ) * x j * x m := by
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]
    have hs3 : (∑ k : Fin N, if k = m then r ^ (2 : ℕ) * v ^ (3 : ℕ) * x k * x j else 0) =
        r ^ (2 : ℕ) * v ^ (3 : ℕ) * x m * x j := by
      rw [Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m)]
    have hs4 : (∑ k : Fin N, r ^ (2 : ℕ) * v ^ (4 : ℕ) * x j * x m * (x k) ^ (2 : ℕ)) =
        r ^ (2 : ℕ) * v ^ (4 : ℕ) * x j * x m * ‖x‖ ^ (2 : ℕ) := by
      rw [norm_sq_euc, Finset.mul_sum]
    rw [hs1, hs2, hs3, hs4]
    have hrem : - (r ^ (2 : ℕ) * v ^ (3 : ℕ) * x j * x m) -
        (r ^ (2 : ℕ) * v ^ (3 : ℕ) * x m * x j) +
        r ^ (2 : ℕ) * v ^ (4 : ℕ) * x j * x m * ‖x‖ ^ (2 : ℕ) +
        (-r * v ^ (2 : ℕ) * x j) * (-r * v ^ (2 : ℕ) * x m) = 0 := by
      have h0 : v * (1 + ‖x‖ ^ (2 : ℕ)) - 2 = 0 := by linarith
      calc - (r ^ (2 : ℕ) * v ^ (3 : ℕ) * x j * x m) -
            (r ^ (2 : ℕ) * v ^ (3 : ℕ) * x m * x j) +
            r ^ (2 : ℕ) * v ^ (4 : ℕ) * x j * x m * ‖x‖ ^ (2 : ℕ) +
            (-r * v ^ (2 : ℕ) * x j) * (-r * v ^ (2 : ℕ) * x m)
          = r ^ (2 : ℕ) * v ^ (3 : ℕ) * x j * x m * (v * (1 + ‖x‖ ^ (2 : ℕ)) - 2) := by ring
        _ = 0 := by rw [h0, mul_zero]
    linarith

lemma abs_det_JMat (N : ℕ) (u : Euc (N + 1)) :
    |(JMat N u).det| = |u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N| := by
  have hsq : ((JMat N u).det) ^ (2 : ℕ) = (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N) ^ (2 : ℕ) := by
    calc ((JMat N u).det) ^ (2 : ℕ)
        = (JMat N u)ᵀ.det * (JMat N u).det := by rw [Matrix.det_transpose, sq]
      _ = ((JMat N u)ᵀ * JMat N u).det := (Matrix.det_mul _ _).symm
      _ = (Matrix.diagonal (Fin.lastCases (1 : ℝ)
            (fun _ : Fin N => (u (Fin.last N) * OmegaFun N (xOf N u)) ^ (2 : ℕ)))).det := by
          rw [JMat_transpose_mul_self]
      _ = ∏ i : Fin (N + 1), Fin.lastCases (1 : ℝ)
            (fun _ : Fin N => (u (Fin.last N) * OmegaFun N (xOf N u)) ^ (2 : ℕ)) i :=
          Matrix.det_diagonal
      _ = (∏ _ : Fin N, (u (Fin.last N) * OmegaFun N (xOf N u)) ^ (2 : ℕ)) * 1 := by
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
      _ = (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N) ^ (2 : ℕ) := by
          rw [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  have habs : |(JMat N u).det| ^ (2 : ℕ) = |u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N| ^ (2 : ℕ) := by
    rw [sq_abs, sq_abs]
    exact hsq
  nlinarith [abs_nonneg (JMat N u).det, abs_nonneg (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N)]

def JCLM (N : ℕ) (u : Euc (N + 1)) : Euc (N + 1) →L[ℝ] Euc (N + 1) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis (JMat N u))

lemma abs_det_JCLM (N : ℕ) (u : Euc (N + 1)) :
    |(JCLM N u).det| = |u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N| := by
  have hd : (JCLM N u).det = (JMat N u).det := by
    change LinearMap.det (Matrix.toLin (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis (JMat N u)) = _
    rw [LinearMap.det_toLin]
  rw [hd]
  exact abs_det_JMat N u

lemma hasFDerivAt_PsiFun (N : ℕ) (u : Euc (N + 1)) :
    HasFDerivAt (PsiFun N) (JCLM N u) u := by
  let proj : Fin (N + 1) → (Euc (N + 1) →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i
  let r : ℝ := u (Fin.last N)
  let x : Euc N := xOf N u
  let v : ℝ := OmegaFun N x
  let den : ℝ := 1 + ‖x‖ ^ (2 : ℕ)
  have hden_pos : 0 < den := OmegaFun_den_pos x
  have hv_eq : v = 2 * den⁻¹ := by
    simp only [v, OmegaFun, den, div_eq_mul_inv]
  have hnorm_deriv : HasFDerivAt (fun w : Euc (N + 1) => ‖xOf N w‖ ^ (2 : ℕ))
      (∑ j : Fin N, (2 * x j) • proj j.castSucc) u := by
    have hfun : (fun w : Euc (N + 1) => ‖xOf N w‖ ^ (2 : ℕ)) =
        fun w => ∑ j : Fin N, (w j.castSucc) ^ (2 : ℕ) := by
      ext w; rw [norm_sq_euc]; rfl
    rw [hfun]
    have hterm : ∀ j : Fin N, HasFDerivAt (fun w : Euc (N + 1) => (w j.castSucc) ^ (2 : ℕ))
        ((2 * x j) • proj j.castSucc) u := fun j => by
      have h := ((proj j.castSucc).hasFDerivAt (x := u)).pow 2
      refine h.congr_fderiv ?_
      ext h'
      simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, proj, x, xOf]
      norm_num
    convert HasFDerivAt.sum (u := Finset.univ) (fun j _ => hterm j) using 1
    ext w
    simp [Finset.sum_apply]
  have hv_fderiv : HasFDerivAt (fun w : Euc (N + 1) => OmegaFun N (xOf N w))
      (∑ j : Fin N, (-v ^ (2 : ℕ) * x j) • proj j.castSucc) u := by
    have hfun : (fun w : Euc (N + 1) => OmegaFun N (xOf N w)) =
        fun w => 2 * (1 + ‖xOf N w‖ ^ (2 : ℕ))⁻¹ := by
      ext w; simp [OmegaFun, div_eq_mul_inv]
    rw [hfun]
    have hd : HasFDerivAt (fun w : Euc (N + 1) => 1 + ‖xOf N w‖ ^ (2 : ℕ))
        (∑ j : Fin N, (2 * x j) • proj j.castSucc) u := by
      convert (hasFDerivAt_const (1 : ℝ) u).add hnorm_deriv using 1
      simp
    have hinv : HasFDerivAt (fun w : Euc (N + 1) => (1 + ‖xOf N w‖ ^ (2 : ℕ))⁻¹)
        ((-(den ^ (2 : ℕ))⁻¹) • (∑ j : Fin N, (2 * x j) • proj j.castSucc)) u := by
      have h0 := (hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt u hd
      simpa only [Function.comp_def] using h0
    have hmul := hinv.const_mul (2 : ℝ)
    convert hmul using 1
    ext h'
    simp only [sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum, hv_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hden_pos.ne']
  have hcomp_deriv : ∀ i : Fin (N + 1),
      HasFDerivAt (fun w : Euc (N + 1) => PsiFun N w i)
        (∑ j : Fin (N + 1), JMat N u i j • proj j) u := by
    intro i
    refine Fin.lastCases ?_ (fun i0 => ?_) i
    · have hfn : (fun w : Euc (N + 1) => PsiFun N w (Fin.last N)) =
          fun w => w (Fin.last N) * (OmegaFun N (xOf N w) - 1) := by
        ext w; simp [PsiFun, omegaFun_last]
      rw [hfn]
      have h := ((proj (Fin.last N)).hasFDerivAt (x := u)).mul (hv_fderiv.sub (hasFDerivAt_const (1 : ℝ) u))
      convert h using 1
      · ext w; rfl
      · ext h'
        rw [Fin.sum_univ_castSucc]
        simp only [add_apply, sum_apply, smul_apply, sub_apply, zero_apply, Pi.sub_apply,
          smul_eq_mul, JMat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          sub_zero, proj]
        change (∑ j : Fin N, (-r * v ^ (2 : ℕ) * x j) * h' j.castSucc) + (v - 1) * h' (Fin.last N) =
            r * (∑ j : Fin N, (-v ^ (2 : ℕ) * x j) * h' j.castSucc) + (v - 1) * h' (Fin.last N)
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
    · have hfn : (fun w : Euc (N + 1) => PsiFun N w i0.castSucc) =
          fun w => w (Fin.last N) * (OmegaFun N (xOf N w) * w i0.castSucc) := by
        ext w; simp [PsiFun, omegaFun_castSucc, xOf]
      rw [hfn]
      have h := ((proj (Fin.last N)).hasFDerivAt (x := u)).mul (hv_fderiv.mul ((proj i0.castSucc).hasFDerivAt (x := u)))
      convert h using 1
      · ext w; rfl
      · ext h'
        rw [Fin.sum_univ_castSucc]
        simp only [ContinuousLinearMap.add_apply, sum_apply,
          smul_apply, smul_eq_mul, JMat, Matrix.of_apply,
          Fin.lastCases_last, Fin.lastCases_castSucc]
        change (∑ j : Fin N, (r * (v * (if i0 = j then 1 else 0) - v ^ (2 : ℕ) * x i0 * x j)) * h' j.castSucc) +
              (v * x i0) * h' (Fin.last N) =
            r * (v * h' i0.castSucc + x i0 * ∑ j : Fin N, (-v ^ (2 : ℕ) * x j) * h' j.castSucc) +
              (v * x i0) * h' (Fin.last N)
        congr 1
        have h1 : ∑ j : Fin N, (r * (v * (if i0 = j then 1 else 0) - v ^ (2 : ℕ) * x i0 * x j)) * h' j.castSucc =
            (∑ j : Fin N, if i0 = j then r * v * h' j.castSucc else 0) -
              ∑ j : Fin N, r * v ^ (2 : ℕ) * x i0 * x j * h' j.castSucc := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1, Finset.sum_ite_eq Finset.univ i0, if_pos (Finset.mem_univ i0), mul_add,
          Finset.mul_sum, Finset.mul_sum]
        have h2 : ∑ j : Fin N, r * (x i0 * ((-v ^ (2 : ℕ) * x j) * h' j.castSucc)) =
            -(∑ j : Fin N, r * v ^ (2 : ℕ) * x i0 * x j * h' j.castSucc) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h2]; ring
  have hpi := hasFDerivAt_pi.mpr hcomp_deriv
  let toZ : (Fin (N + 1) → ℝ) →L[ℝ] Euc (N + 1) :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : HasFDerivAt (PsiFun N)
      (toZ.comp (ContinuousLinearMap.pi fun i => ∑ j : Fin (N + 1), JMat N u i j • proj j)) u := by
    have h := toZ.hasFDerivAt.comp u hpi
    have hfn : toZ ∘ (fun w i => PsiFun N w i) = PsiFun N := by ext w i; rfl
    rwa [hfn] at h
  convert hcomp using 1
  ext h' i
  have hlin : (JCLM N u h') i = ∑ j : Fin (N + 1), JMat N u i j * h' j := by
    dsimp only [JCLM]
    change (Matrix.toLin (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (N + 1)) ℝ).toBasis (JMat N u) h') i = _
    rw [Matrix.toLin_apply]
    simp [Matrix.mulVec, dotProduct, EuclideanSpace.basisFun_repr, Pi.single_apply]
  rw [hlin]
  change ∑ j : Fin (N + 1), JMat N u i j * h' j =
      ((ContinuousLinearMap.pi fun k => ∑ j : Fin (N + 1), JMat N u k j • proj j) h') i
  simp [ContinuousLinearMap.pi_apply, sum_apply, smul_apply, proj]

def splitEquiv (N : ℕ) : Euc (N + 1) ≃ᵐ ℝ × Euc N :=
  (MeasurableEquiv.toLp 2 (Fin (N + 1) → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).trans
      ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin N → ℝ))))

lemma splitEquiv_measurePreserving (N : ℕ) :
    MeasurePreserving (splitEquiv N) (volume : Measure (Euc (N + 1)))
      ((volume : Measure ℝ).prod (volume : Measure (Euc N))) := by
  unfold splitEquiv
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (N + 1))).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (Fin.last N)).trans ?_
  exact (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin N))

lemma splitEquiv_apply (N : ℕ) (u : Euc (N + 1)) :
    splitEquiv N u = (u (Fin.last N), xOf N u) := by
  ext
  · rfl
  · rename_i i
    simp [splitEquiv, xOf, Fin.init]
    rfl

lemma splitEquiv_symm_apply_last (N : ℕ) (r : ℝ) (x : Euc N) :
    ((splitEquiv N).symm (r, x)) (Fin.last N) = r := by
  have h := splitEquiv_apply N ((splitEquiv N).symm (r, x))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).1.symm

lemma xOf_splitEquiv_symm (N : ℕ) (r : ℝ) (x : Euc N) :
    xOf N ((splitEquiv N).symm (r, x)) = x := by
  have h := splitEquiv_apply N ((splitEquiv N).symm (r, x))
  rw [MeasurableEquiv.apply_symm_apply] at h
  exact (Prod.mk.inj h).2.symm

lemma toSphere_singleton_zero {N : ℕ} (hN : 0 < N) (p : Metric.sphere (0 : Euc (N + 1)) 1) :
    (volume : Measure (Euc (N + 1))).toSphere {p} = 0 := by
  rw [Measure.toSphere_apply' volume (measurableSet_singleton p)]
  have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' {p}) ⊆
      (Submodule.span ℝ ({(p : Euc (N + 1))} : Set (Euc (N + 1))) : Set (Euc (N + 1))) := by
    rintro y ⟨r, _, z, hz, rfl⟩
    simp only [Set.image_singleton, Set.mem_singleton_iff] at hz
    subst hz
    exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton _))
  have hne_top : Submodule.span ℝ ({(p : Euc (N + 1))} : Set (Euc (N + 1))) ≠ ⊤ := by
    intro htop
    have hdim1 : Module.finrank ℝ (Submodule.span ℝ ({(p : Euc (N + 1))} : Set (Euc (N + 1)))) ≤ 1 := by
      simpa using finrank_span_le_card ({(p : Euc (N + 1))} : Set (Euc (N + 1)))
    have hdimN : Module.finrank ℝ (Submodule.span ℝ ({(p : Euc (N + 1))} : Set (Euc (N + 1)))) = N + 1 := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    omega
  have hvol0 := measure_mono_null hsub (Measure.addHaar_submodule volume _ hne_top)
  rw [hvol0, mul_zero]

lemma map_omegaFun_withDensity_eq_toSphere {N : ℕ} (hN : 0 < N)
    (hω : ∀ x : Euc N, omegaFun N x ∈ Metric.sphere (0 : Euc (N + 1)) 1) :
    Measure.map (fun x : Euc N => (⟨omegaFun N x, hω x⟩ : Metric.sphere (0 : Euc (N + 1)) 1))
      ((volume : Measure (Euc N)).withDensity (fun x => ENNReal.ofReal ((OmegaFun N x) ^ N))) =
    (volume : Measure (Euc (N + 1))).toSphere := by
  let S := Metric.sphere (0 : Euc (N + 1)) 1
  let σ : Measure S := (volume : Measure (Euc (N + 1))).toSphere
  let φ : Euc N → S := fun x => ⟨omegaFun N x, hω x⟩
  let sp : S := ⟨southPole N, southPole_mem_sphere⟩
  have hφ_meas : Measurable φ := (continuous_omegaFun.subtype_mk hω).measurable
  have hσ_sp : σ {sp} = 0 := toSphere_singleton_zero hN sp
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hφ_meas hA]
  let E : Set (Euc N) := φ ⁻¹' A
  have hE : MeasurableSet E := hφ_meas hA
  have hσA : σ A = ((N + 1 : ℕ) : ENNReal) *
      (volume : Measure (Euc (N + 1))) (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S → Euc (N + 1)) '' (A \ {sp}))) := by
    have hdiff : σ A = σ (A \ {sp}) := (measure_sdiff_null hσ_sp).symm
    rw [hdiff, Measure.toSphere_apply' volume (hA.diff (measurableSet_singleton sp)),
      finrank_euclideanSpace_fin]
  let U : Set (Euc (N + 1)) := (splitEquiv N).symm '' (Set.Ioo (0 : ℝ) 1 ×ˢ E)
  have hU_meas : MeasurableSet U :=
    (splitEquiv N).symm.measurableEmbedding.measurableSet_image.mpr (measurableSet_Ioo.prod hE)
  have hPsi_img : PsiFun N '' U =
      Set.Ioo (0 : ℝ) 1 • ((Subtype.val : S → Euc (N + 1)) '' (A \ {sp})) := by
    ext y
    constructor
    · rintro ⟨u, ⟨⟨r, x⟩, ⟨hr, hx⟩, rfl⟩, rfl⟩
      refine ⟨r, hr, omegaFun N x, ⟨φ x, ⟨hx, ?_⟩, rfl⟩, ?_⟩
      · intro hEq
        exact omegaFun_ne_southPole x (congr_arg Subtype.val hEq)
      · simp only [PsiFun, splitEquiv_symm_apply_last, xOf_splitEquiv_symm]
    · rintro ⟨r, hr, _, ⟨s, ⟨hsA, hsp⟩, rfl⟩, rfl⟩
      have hs_ne : (s : Euc (N + 1)) ≠ southPole N := fun h => hsp (Subtype.ext h)
      have hs_ran : (s : Euc (N + 1)) ∈ Set.range (omegaFun N) := by
        rw [range_omegaFun]; exact ⟨s.2, hs_ne⟩
      rcases hs_ran with ⟨x, hx⟩
      have hxE : x ∈ E := by
        change φ x ∈ A
        have hφx : φ x = s := Subtype.ext hx
        rwa [hφx]
      refine ⟨(splitEquiv N).symm (r, x), ⟨⟨r, x⟩, ⟨hr, hxE⟩, rfl⟩, ?_⟩
      simp only [PsiFun, splitEquiv_symm_apply_last, xOf_splitEquiv_symm, hx]
  have hPsi_inj : Set.InjOn (PsiFun N) U := by
    rintro u₁ ⟨⟨r₁, x₁⟩, ⟨hr₁, _⟩, rfl⟩ u₂ ⟨⟨r₂, x₂⟩, ⟨hr₂, _⟩, rfl⟩ heq
    simp only [PsiFun, splitEquiv_symm_apply_last, xOf_splitEquiv_symm] at heq
    have hnorm : ‖r₁ • omegaFun N x₁‖ = ‖r₂ • omegaFun N x₂‖ := congr_arg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hr₁.1.le, Real.norm_of_nonneg hr₂.1.le,
      norm_omegaFun, norm_omegaFun, mul_one, mul_one] at hnorm
    subst hnorm
    have hωeq : omegaFun N x₁ = omegaFun N x₂ := smul_right_injective (Euc (N + 1)) hr₁.1.ne' heq
    have hx : x₁ = x₂ := omegaFun_injective hωeq
    subst hx; rfl
  have hvol_eq : (volume : Measure (Euc (N + 1))) (PsiFun N '' U) =
      ∫⁻ u in U, ENNReal.ofReal (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N) ∂volume := by
    have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (Euc (N + 1))) hU_meas
      (fun u _ => (hasFDerivAt_PsiFun N u).hasFDerivWithinAt) hPsi_inj (fun _ => 1)
    simp only [setLIntegral_one, mul_one] at h
    rw [h]
    refine setLIntegral_congr_fun hU_meas fun u hu => ?_
    rcases hu with ⟨⟨r, x⟩, ⟨hr, _⟩, rfl⟩
    rw [abs_det_JCLM, splitEquiv_symm_apply_last, xOf_splitEquiv_symm]
    have hpos : 0 ≤ r ^ N * OmegaFun N x ^ N := by
      have hr0 : 0 < r := hr.1
      have hv0 := OmegaFun_pos x
      positivity
    rw [abs_of_nonneg hpos]
  have hlint_prod : ∫⁻ u in U, ENNReal.ofReal (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N) ∂volume =
      ENNReal.ofReal (1 / ((N : ℝ) + 1)) *
        ((volume : Measure (Euc N)).withDensity (fun x => ENNReal.ofReal ((OmegaFun N x) ^ N))) E := by
    have hmp := (splitEquiv_measurePreserving N).symm
    have hpre_U : (splitEquiv N).symm ⁻¹' U = Set.Ioo (0 : ℝ) 1 ×ˢ E :=
      Set.preimage_image_eq _ (splitEquiv N).symm.injective
    have h1 : ∫⁻ u in U, ENNReal.ofReal (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N) ∂volume =
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ E, ENNReal.ofReal (p.1 ^ N * OmegaFun N p.2 ^ N) ∂(volume.prod volume) := by
      rw [← hmp.setLIntegral_comp_preimage_emb (splitEquiv N).symm.measurableEmbedding
        (fun u => ENNReal.ofReal (u (Fin.last N) ^ N * OmegaFun N (xOf N u) ^ N)) U, hpre_U]
      refine setLIntegral_congr_fun (measurableSet_Ioo.prod hE) ?_
      rintro ⟨r, x⟩ _
      simp only [Function.comp_apply, splitEquiv_symm_apply_last, xOf_splitEquiv_symm]
    rw [h1, ← Measure.prod_restrict]
    have hmeas_f : Measurable (fun p : ℝ × Euc N => ENNReal.ofReal (p.1 ^ N * OmegaFun N p.2 ^ N)) :=
      ENNReal.measurable_ofReal.comp
        (((continuous_fst.pow N).mul ((continuous_OmegaFun.comp continuous_snd).pow N)).measurable)
    rw [lintegral_prod _ hmeas_f.aemeasurable]
    have hsplit : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ∫⁻ x in E, ENNReal.ofReal (r ^ N * OmegaFun N x ^ N) ∂volume =
          ENNReal.ofReal (r ^ N) * ∫⁻ x in E, ENNReal.ofReal (OmegaFun N x ^ N) ∂volume := by
      intro r hr
      have hfn : ∀ x, ENNReal.ofReal (r ^ N * OmegaFun N x ^ N) =
          ENNReal.ofReal (r ^ N) * ENNReal.ofReal (OmegaFun N x ^ N) := fun x => by
        have hr0 : 0 < r := hr.1
        rw [ENNReal.ofReal_mul (by positivity)]
      simp_rw [hfn]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (continuous_OmegaFun.pow N).measurable)
    have hm_rN : Measurable (fun r : ℝ => ENNReal.ofReal (r ^ N)) :=
      ENNReal.measurable_ofReal.comp (continuous_pow N).measurable
    rw [setLIntegral_congr_fun measurableSet_Ioo hsplit, lintegral_mul_const _ hm_rN,
      withDensity_apply _ hE]
    congr 1
    have hrN_int : IntegrableOn (fun r : ℝ => r ^ N) (Set.Ioo 0 1) volume :=
      (continuous_pow N).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hrN_nn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 1)] fun r : ℝ => r ^ N := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      have hr0 : 0 < r := hr.1
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hrN_int hrN_nn,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hval : ∫ r in (0 : ℝ)..1, r ^ N = 1 / ((N : ℝ) + 1) := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => t ^ (N + 1) / ((N : ℝ) + 1)) (r ^ N) r := by
        intro r _
        have h1 := (hasDerivAt_pow (N + 1) r).div_const ((N : ℝ) + 1)
        convert h1 using 1
        have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp [hN1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow N).intervalIntegrable 0 1)]
      simp
    rw [hval]
  rw [hσA, ← hPsi_img, hvol_eq, hlint_prod, ← mul_assoc]
  have hcancel : ((N + 1 : ℕ) : ENNReal) * ENNReal.ofReal (1 / ((N : ℝ) + 1)) = 1 := by
    have h1 : ((N + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((N : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (Nat.cast_nonneg N) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]
    rw [h1, ← ENNReal.ofReal_mul (by positivity)]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_one_div_cancel hN1, ENNReal.ofReal_one]
  rw [hcancel, one_mul]

/-! ### Section 2: Eigenvalue Ratio Monotonicity and Explicit Multiplier Identities -/

lemma k_pos_and_strictAnti {n α : ℝ} (hα0 : 0 < α) (hαn : α < n) :
    let m := n - α
    let β := m / 2
    let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j : ℝ) + β) / ((j : ℝ) + n - β)
    ∀ l, 0 < k l ∧ k (l + 1) < k l := by
  intro m β k l
  have hβ0 : 0 < β := by dsimp [β, m]; linarith
  have hβ_lt : β < n - β := by dsimp [β, m]; linarith
  have hpos : 0 < k l := by
    dsimp [k]
    refine Finset.prod_pos fun j _ => ?_
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hnum : 0 < (j : ℝ) + β := by linarith
    have hden : 0 < (j : ℝ) + n - β := by linarith
    exact div_pos hnum hden
  refine ⟨hpos, ?_⟩
  have hstep : k (l + 1) = k l * (((l : ℝ) + β) / ((l : ℝ) + n - β)) := by
    dsimp [k]; rw [Finset.prod_range_succ]
  rw [hstep]
  have hden : 0 < (l : ℝ) + n - β := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; linarith
  have hlt1 : ((l : ℝ) + β) / ((l : ℝ) + n - β) < 1 := (div_lt_one hden).mpr (by linarith)
  nlinarith

lemma multiplier_identities {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαn : α < (N : ℝ))
    (x : Euc N) :
    let n : ℝ := N
    let m := n - α
    let β := m / 2
    let p := (n + α + 2) / (n + 1)
    let q := 2 * (n + 2) / (n + 1)
    let d := 2 - p
    let c := p * (n + α) / d
    let k : ℕ → ℝ := fun l => ∏ j ∈ Finset.range l, ((j : ℝ) + β) / ((j : ℝ) + n - β)
    let s := ‖x‖ ^ (2 : ℕ)
    let h := 1 + omegaFun N x (Fin.last N)
    0 < h ∧
    p * (n + α) / α / (d * (1 + s) + (q - p) * m / α) = c / (n + 2 + α * s) ∧
    (c / (n + 2 + α * s))⁻¹ = k 2 + (k 1 - k 2) / h := by
  intro n m β p q d c k s h
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hN
  have hs0 : 0 ≤ s := sq_nonneg ‖x‖
  have h1ps : 0 < 1 + s := by linarith
  have hh_eq : h = 2 / (1 + s) := by
    dsimp only [h, s]
    rw [omegaFun_last]
    unfold OmegaFun
    ring
  have hh_pos : 0 < h := by rw [hh_eq]; positivity
  have hm_pos : 0 < m := by dsimp [m]; linarith
  have hd_eq : d = m / (n + 1) := by
    dsimp only [d, p, m]
    have h1 : n + 1 ≠ 0 := by positivity
    field_simp [h1]; ring
  have hd_pos : 0 < d := by rw [hd_eq]; positivity
  have hqp_eq : q - p = (m + 2) / (n + 1) := by
    dsimp only [q, p, m]
    have h1 : n + 1 ≠ 0 := by positivity
    field_simp [h1]; ring
  have hc_eq : c = (n + α + 2) * (n + α) / m := by
    dsimp only [c, p]
    rw [hd_eq]
    have h1 : n + 1 ≠ 0 := by positivity
    have h2 : m ≠ 0 := hm_pos.ne'
    field_simp [h1, h2]
  have hk1 : k 1 = m / (n + α) := by
    dsimp only [k, β, m]
    rw [Finset.prod_range_one]
    simp only [Nat.cast_zero, zero_add]
    have h1 : n + α ≠ 0 := by positivity
    have h1' : n - (n - α) / 2 ≠ 0 := by linarith
    rw [div_eq_div_iff h1' h1]; ring
  have hk2 : k 2 = m * (m + 2) / ((n + α) * (n + α + 2)) := by
    have h2 : k 2 = k 1 * ((1 + β) / (1 + n - β)) := by
      dsimp only [k]
      rw [Finset.prod_range_succ]
      simp only [Nat.cast_one]
    rw [h2, hk1]
    dsimp only [β, m]
    have h1 : n + α ≠ 0 := by positivity
    have h2' : n + α + 2 ≠ 0 := by positivity
    have h3 : 1 + n - (n - α) / 2 ≠ 0 := by linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h3) (mul_ne_zero h1 h2')]
    ring
  refine ⟨hh_pos, ?_, ?_⟩
  · dsimp only [c]
    rw [hd_eq, hqp_eq]
    have h1 : n + 1 ≠ 0 := by positivity
    have h2 : α ≠ 0 := hα0.ne'
    have h3 : m ≠ 0 := hm_pos.ne'
    have h4 : n + 2 + α * s ≠ 0 := by positivity
    have h5 : m / (n + 1) * (1 + s) + (m + 2) / (n + 1) * m / α ≠ 0 := by positivity
    field_simp [h1, h2, h3, h4, h5]
    dsimp only [m]
    ring
  · rw [hc_eq, hk1, hk2, hh_eq]
    have h1 : m ≠ 0 := hm_pos.ne'
    have h2 : n + α ≠ 0 := by positivity
    have h3 : n + α + 2 ≠ 0 := by positivity
    have h4 : n + 2 + α * s ≠ 0 := by positivity
    have h5 : 1 + s ≠ 0 := h1ps.ne'
    field_simp [h1, h2, h3, h4, h5]
    dsimp only [m]
    ring

/-! ### Section 3: Orthogonal Invariance and Spherical Harmonic Reduction -/

def householderIso {N : ℕ} (u v : Euc (N + 1)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1) :=
  if huv : u = v then
    LinearIsometryEquiv.refl ℝ (Euc (N + 1))
  else
    let w : Euc (N + 1) := u - v
    have hw : w ≠ 0 := sub_ne_zero.mpr huv
    have hwn2 : ‖w‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let R : Euc (N + 1) →ₗ[ℝ] Euc (N + 1) :=
      { toFun := fun z => z - (2 * inner ℝ w z / ‖w‖ ^ (2 : ℕ)) • w
        map_add' := fun x y => by
          rw [inner_add_right, mul_add, add_div, add_smul]; abel
        map_smul' := fun c x => by
          rw [inner_smul_right, RingHom.id_apply]
          have hcoef : 2 * (c * inner ℝ w x) / ‖w‖ ^ (2 : ℕ) = c * (2 * inner ℝ w x / ‖w‖ ^ (2 : ℕ)) := by ring
          rw [hcoef, ← smul_smul, ← smul_sub] }
    have hR_inv : ∀ z, R (R z) = z := fun z => by
      dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoef : 2 * (inner ℝ w z - 2 * inner ℝ w z / ‖w‖ ^ (2 : ℕ) * ‖w‖ ^ (2 : ℕ)) / ‖w‖ ^ (2 : ℕ) =
          -(2 * inner ℝ w z / ‖w‖ ^ (2 : ℕ)) := by
        field_simp [hwn2]; ring
      rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hR_norm : ∀ z, ‖R z‖ = ‖z‖ := fun z => by
      have hsq : ‖R z‖ ^ (2 : ℕ) = ‖z‖ ^ (2 : ℕ) := by
        dsimp only [R, LinearMap.coe_mk, AddHom.coe_mk]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
        field_simp [hwn2]; ring
      nlinarith [norm_nonneg (R z), norm_nonneg z]
    { toLinearEquiv := LinearEquiv.ofInvolutive R hR_inv
      norm_map' := hR_norm }

lemma householderIso_apply {N : ℕ} (u v : Euc (N + 1)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    householderIso u v hu hv u = v := by
  unfold householderIso
  split_ifs with huv
  · simpa using huv
  · change u - (2 * inner ℝ (u - v) u / ‖u - v‖ ^ (2 : ℕ)) • (u - v) = v
    have hwn2 : ‖u - v‖ ^ (2 : ℕ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr huv))
    have hsq : ‖u - v‖ ^ (2 : ℕ) = 2 - 2 * inner ℝ u v := by
      rw [norm_sub_sq_real, hu, hv]; ring
    have hin : inner ℝ (u - v) u = 1 - inner ℝ u v := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, one_pow, real_inner_comm]
    have hcoef : 2 * inner ℝ (u - v) u / ‖u - v‖ ^ (2 : ℕ) = 1 := by
      rw [hin, hsq]
      rw [hsq] at hwn2
      rw [div_eq_one_iff_eq hwn2]; ring
    rw [hcoef, one_smul, sub_sub_cancel]

def sphereMapOfIso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) :
    Metric.sphere (0 : Euc (N + 1)) 1 → Metric.sphere (0 : Euc (N + 1)) 1 :=
  fun y => ⟨U y, by
    have hy : ‖(y : Euc (N + 1))‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using y.2
    rw [Metric.mem_sphere, dist_zero_right, U.norm_map, hy]⟩

lemma measurePreserving_toSphere_of_iso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) :
    MeasurePreserving (sphereMapOfIso U)
      (volume : Measure (Euc (N + 1))).toSphere (volume : Measure (Euc (N + 1))).toSphere := by
  have hcont : Continuous (sphereMapOfIso U) := (U.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨hcont.measurable, ?_⟩
  refine Measure.ext fun A hA => ?_
  rw [Measure.map_apply hcont.measurable hA,
    Measure.toSphere_apply' volume (hcont.measurable hA),
    Measure.toSphere_apply' volume hA]
  congr 1
  have hpre : Set.Ioo (0 : ℝ) 1 •
        ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' (sphereMapOfIso U ⁻¹' A)) =
      U ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' A)) := by
    ext z
    constructor
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨r, hr, U y, ⟨sphereMapOfIso U y, hy, rfl⟩, (U.map_smul r y).symm⟩
    · rintro ⟨r, hr, _, ⟨y, hy, rfl⟩, hUz⟩
      let y' : Metric.sphere (0 : Euc (N + 1)) 1 := sphereMapOfIso U.symm y
      have hy'A : sphereMapOfIso U y' ∈ A := by
        have h1 : sphereMapOfIso U y' = y := Subtype.ext (U.apply_symm_apply y)
        rwa [h1]
      refine ⟨r, hr, y', ⟨y', hy'A, rfl⟩, ?_⟩
      apply U.injective
      rw [U.map_smul, ← hUz]
      congr 1
      exact U.apply_symm_apply y
  rw [hpre]
  exact U.measurePreserving.measure_preimage_emb U.toHomeomorph.measurableEmbedding _

lemma measurePreserving_probSphere_of_iso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) :
    let σ := (volume : Measure (Euc (N + 1))).toSphere
    let μ := (σ Set.univ)⁻¹ • σ
    MeasurePreserving (sphereMapOfIso U) μ μ := by
  intro σ μ
  exact (measurePreserving_toSphere_of_iso U).smul_measure _

lemma pderiv_aeval_linear {N : ℕ} (M : Fin (N + 1) → Fin (N + 1) → ℝ)
    (f : MvPolynomial (Fin (N + 1)) ℝ) (k : Fin (N + 1)) :
    let φ : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℝ :=
      fun i => ∑ j : Fin (N + 1), MvPolynomial.C (M i j) * MvPolynomial.X j
    MvPolynomial.pderiv k (MvPolynomial.aeval φ f) =
      ∑ i : Fin (N + 1), MvPolynomial.C (M i k) * MvPolynomial.aeval φ (MvPolynomial.pderiv i f) := by
  intro φ
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [MvPolynomial.pderiv_C]
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hφk : ∀ i, MvPolynomial.pderiv k (φ i) = MvPolynomial.C (M i k) := fun i => by
      dsimp only [φ]
      rw [map_sum]
      have hterm : ∀ m : Fin (N + 1),
          MvPolynomial.pderiv k (MvPolynomial.C (M i m) * MvPolynomial.X m) =
            if m = k then MvPolynomial.C (M i m) else 0 := fun m => by
        rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X]
        by_cases hmk : m = k
        · subst hmk; simp
        · simp [hmk, Ne.symm hmk]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul, hp, hφk j]
    have hrhs : ∀ i : Fin (N + 1),
        MvPolynomial.C (M i k) * MvPolynomial.aeval φ (MvPolynomial.pderiv i (p * MvPolynomial.X j)) =
          MvPolynomial.C (M i k) * MvPolynomial.aeval φ (MvPolynomial.pderiv i p) * φ j +
          (if i = j then MvPolynomial.C (M i k) * MvPolynomial.aeval φ p else 0) := fun i => by
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, map_mul, map_mul,
        MvPolynomial.aeval_X]
      by_cases hij : i = j
      · subst hij; simp [mul_add, mul_assoc]
      · simp [hij, Ne.symm hij, mul_assoc]
    simp_rw [hrhs, Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j), ← Finset.sum_mul]
    ring

def isoMatrix {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) (i j : Fin (N + 1)) : ℝ :=
  (U (EuclideanSpace.single j (1 : ℝ))) i

lemma isoMatrix_apply {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) (z : Euc (N + 1))
    (i : Fin (N + 1)) :
    (U z) i = ∑ j : Fin (N + 1), isoMatrix U i j * z j := by
  have hz : z = ∑ j : Fin (N + 1), z j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    change z k = (EuclideanSpace.proj k) (∑ j : Fin (N + 1), z j • EuclideanSpace.single j (1 : ℝ))
    rw [map_sum]
    simp [EuclideanSpace.proj, EuclideanSpace.single, Pi.single_apply]
  have hsum : (U z) i = (EuclideanSpace.proj i) (U z) := rfl
  rw [hsum]
  conv_lhs => rw [hz, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, smul_eq_mul, mul_comm]
  rfl

lemma isoMatrix_row_orthonormal {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1))
    (i j : Fin (N + 1)) :
    ∑ k : Fin (N + 1), isoMatrix U i k * isoMatrix U j k = if i = j then 1 else 0 := by
  have h1 : ∀ a k, isoMatrix U a k = (U.symm (EuclideanSpace.single a (1 : ℝ))) k := fun a k => by
    have hin : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (U (EuclideanSpace.single k (1 : ℝ))) =
        inner ℝ (U.symm (EuclideanSpace.single a (1 : ℝ))) (EuclideanSpace.single k (1 : ℝ)) := by
      calc inner ℝ (EuclideanSpace.single a (1 : ℝ)) (U (EuclideanSpace.single k (1 : ℝ)))
          = inner ℝ (U (U.symm (EuclideanSpace.single a (1 : ℝ)))) (U (EuclideanSpace.single k (1 : ℝ))) := by
            rw [U.apply_symm_apply]
        _ = inner ℝ (U.symm (EuclideanSpace.single a (1 : ℝ))) (EuclideanSpace.single k (1 : ℝ)) :=
            U.inner_map_map _ _
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
      conj_trivial, one_mul] at hin
    exact hin
  simp_rw [h1]
  have hin2 : inner ℝ (U.symm (EuclideanSpace.single i (1 : ℝ))) (U.symm (EuclideanSpace.single j (1 : ℝ))) =
      inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) :=
    U.symm.inner_map_map _ _
  rw [PiLp.inner_apply] at hin2
  simp only [RCLike.inner_apply, conj_trivial] at hin2
  have hsum : ∑ k : Fin (N + 1), (U.symm (EuclideanSpace.single i 1)) k * (U.symm (EuclideanSpace.single j 1)) k =
      ∑ k : Fin (N + 1), (U.symm (EuclideanSpace.single j 1)) k * (U.symm (EuclideanSpace.single i 1)) k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, hin2, EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.single, Pi.single_apply, eq_comm]

def mvPolyCompIso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1))
    (f : MvPolynomial (Fin (N + 1)) ℝ) : MvPolynomial (Fin (N + 1)) ℝ :=
  MvPolynomial.aeval
    (fun i => ∑ j : Fin (N + 1), MvPolynomial.C (isoMatrix U i j) * MvPolynomial.X j) f

lemma eval_mvPolyCompIso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1))
    (f : MvPolynomial (Fin (N + 1)) ℝ) (z : Euc (N + 1)) :
    MvPolynomial.eval (fun i => z i) (mvPolyCompIso U f) =
      MvPolynomial.eval (fun i => (U z) i) f := by
  unfold mvPolyCompIso
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, hp]
    congr 1
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, isoMatrix_apply]

lemma isHomogeneous_mvPolyCompIso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1))
    {l : ℕ} {f : MvPolynomial (Fin (N + 1)) ℝ} (hf : f.IsHomogeneous l) :
    (mvPolyCompIso U f).IsHomogeneous l := by
  let φ : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℝ :=
    fun i => ∑ j : Fin (N + 1), MvPolynomial.C (isoMatrix U i j) * MvPolynomial.X j
  have hφ1 : ∀ i, (φ i).IsHomogeneous 1 := fun i =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
      simpa using (MvPolynomial.isHomogeneous_C _ (isoMatrix U i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  rw [mvPolyCompIso, f.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  have hdeg : ∑ i ∈ d.support, d i = l := by
    have hcoeff : f.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf hcoeff
  have hprod : (∏ i ∈ d.support, (MvPolynomial.aeval φ) ((MvPolynomial.X i : MvPolynomial (Fin (N + 1)) ℝ) ^ d i)).IsHomogeneous
      (∑ i ∈ d.support, d i) := by
    refine Finset.induction_on d.support ?_ ?_
    · simp [MvPolynomial.isHomogeneous_one]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha, map_pow, MvPolynomial.aeval_X]
      simpa [one_mul] using ((hφ1 a).pow (d a)).mul ih
  rw [hdeg] at hprod
  have hC : (MvPolynomial.C (f.coeff d) : MvPolynomial (Fin (N + 1)) ℝ).IsHomogeneous 0 :=
    MvPolynomial.isHomogeneous_C _ _
  simpa [MvPolynomial.algebraMap_eq] using hC.mul hprod

lemma laplacian_mvPolyCompIso {N : ℕ} (U : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1))
    (f : MvPolynomial (Fin (N + 1)) ℝ) :
    ∑ k : Fin (N + 1), MvPolynomial.pderiv k (MvPolynomial.pderiv k (mvPolyCompIso U f)) =
      mvPolyCompIso U (∑ i : Fin (N + 1), MvPolynomial.pderiv i (MvPolynomial.pderiv i f)) := by
  let M := isoMatrix U
  let φ : Fin (N + 1) → MvPolynomial (Fin (N + 1)) ℝ :=
    fun i => ∑ j : Fin (N + 1), MvPolynomial.C (M i j) * MvPolynomial.X j
  have h1 : ∀ k : Fin (N + 1),
      MvPolynomial.pderiv k (MvPolynomial.pderiv k (mvPolyCompIso U f)) =
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
          MvPolynomial.C (M i k * M j k) * MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) := by
    intro k
    rw [mvPolyCompIso, pderiv_aeval_linear, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.pderiv_C_mul, pderiv_aeval_linear, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← map_mul]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : (∑ i : Fin (N + 1), ∑ k : Fin (N + 1), ∑ j : Fin (N + 1),
        MvPolynomial.C (M i k * M j k) * MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f))) =
      ∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        MvPolynomial.C (∑ k : Fin (N + 1), M i k * M j k) *
          MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, map_sum]
  rw [hswap]
  have hrow : ∀ i j : Fin (N + 1),
      MvPolynomial.C (∑ k : Fin (N + 1), M i k * M j k) *
        MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) =
      if i = j then MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) else 0 := by
    intro i j
    rw [isoMatrix_row_orthonormal U i j]
    split_ifs <;> simp
  simp_rw [hrow]
  have hdiag : ∀ i : Fin (N + 1),
      (∑ j : Fin (N + 1), if i = j then MvPolynomial.aeval φ (MvPolynomial.pderiv j (MvPolynomial.pderiv i f)) else 0) =
        MvPolynomial.aeval φ (MvPolynomial.pderiv i (MvPolynomial.pderiv i f)) := fun i => by
    rw [Finset.sum_ite_eq Finset.univ i, if_pos (Finset.mem_univ i)]
  simp_rw [hdiag]
  rw [mvPolyCompIso, map_sum]

/-! ### Section 4: Beta Integral and Stereographic-Polar Disintegration -/

def betaInt (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo (-1 : ℝ) 1, (1 - t) ^ (a - 1) * (1 + t) ^ (b - 1)

lemma integrableOn_betaInt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ (a - 1) * (1 + t) ^ (b - 1)) (Set.Ioo (-1 : ℝ) 1) volume := by
  have hunion : Set.Ioo (-1 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 ∪ Set.Ico (0 : ℝ) 1 :=
    (Set.Ioo_union_Ico_eq_Ioo (by norm_num) (by norm_num)).symm
  rw [hunion]
  refine IntegrableOn.union ?_ ?_
  · -- On (-1, 0): (1 - t)^(a - 1) is continuous on [-1, 0], (1 + t)^(b - 1) is integrable
    have hcont : ContinuousOn (fun t : ℝ => (1 - t) ^ (a - 1)) (Set.Icc (-1 : ℝ) 0) := by
      refine ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn ?_
      intro t ht; left; linarith [ht.2]
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    have h1 : IntegrableOn (fun t : ℝ => (1 + t) ^ (b - 1)) (Set.Ioo (-1 : ℝ) 0) volume := by
      have hi : IntervalIntegrable (fun u : ℝ => u ^ (b - 1)) volume (0 : ℝ) 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hshift : IntervalIntegrable (fun t : ℝ => (t + 1) ^ (b - 1)) volume (-1 : ℝ) 0 := by
        simpa using hi.comp_add_right (1 : ℝ)
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hshift
      refine hshift.congr_fun (fun t _ => by ring_nf) measurableSet_Ioo
    refine (h1.const_mul (max C 0)).mono' ?_ ?_
    · refine ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul h1.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hbnd : |(1 - t) ^ (a - 1)| ≤ max C 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hC t (Set.Ioo_subset_Icc_self ht)) (le_max_left C 0)
      exact mul_le_mul_of_nonneg_right hbnd (Real.rpow_nonneg hpos.le _)
  · -- On [0, 1): same as (0, 1) a.e.; (1 + t)^(b - 1) continuous on [0, 1], (1 - t)^(a - 1) integrable
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm]
    have hcont : ContinuousOn (fun t : ℝ => (1 + t) ^ (b - 1)) (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn ?_
      intro t ht; left; linarith [ht.1]
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    have h1 : IntegrableOn (fun t : ℝ => (1 - t) ^ (a - 1)) (Set.Ioo (0 : ℝ) 1) volume := by
      have hi : IntervalIntegrable (fun u : ℝ => u ^ (a - 1)) volume (0 : ℝ) 1 :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hsub : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (a - 1)) volume (0 : ℝ) 1 := by
        simpa using (hi.comp_sub_left (1 : ℝ)).symm
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hsub
    refine (h1.const_mul (max C 0)).mono' ?_ ?_
    · refine h1.aestronglyMeasurable.mul ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hpos : 0 < 1 - t := by linarith [ht.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_comm]
      have hbnd : |(1 + t) ^ (b - 1)| ≤ max C 0 :=
        le_trans (by simpa [Real.norm_eq_abs] using hC t (Set.Ioo_subset_Icc_self ht)) (le_max_left C 0)
      exact mul_le_mul_of_nonneg_right hbnd (Real.rpow_nonneg hpos.le _)

lemma betaInt_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < betaInt a b := by
  unfold betaInt
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support (fun t : ℝ => (1 - t) ^ (a - 1) * (1 + t) ^ (b - 1)) := by
      intro t ht
      simp only [Function.mem_support, ne_eq]
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      exact (mul_pos (Real.rpow_pos_of_pos h1 _) (Real.rpow_pos_of_pos h2 _)).ne'
    have hinter : Function.support (fun t : ℝ => (1 - t) ^ (a - 1) * (1 + t) ^ (b - 1)) ∩ Set.Ioo (-1 : ℝ) 1 =
        Set.Ioo (-1 : ℝ) 1 := Set.inter_eq_right.mpr hsub
    rw [hinter, Real.volume_Ioo]
    norm_num
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.2]) _) (Real.rpow_nonneg (by linarith [ht.1]) _)
  · exact integrableOn_betaInt ha hb

lemma betaInt_succ_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) * betaInt a (b + 1) = 2 * b * betaInt a b := by
  let h : ℝ → ℝ := fun t => (1 - t) ^ a * (1 + t) ^ b
  let h' : ℝ → ℝ := fun t =>
    -(a + b) * ((1 - t) ^ (a - 1) * (1 + t) ^ b) + 2 * b * ((1 - t) ^ (a - 1) * (1 + t) ^ (b - 1))
  have hderiv : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt h (h' t) t := by
    intro t ht
    have h1 : 0 < 1 - t := by linarith [ht.2]
    have h2 : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => (1 - s) ^ a) (a * (1 - t) ^ (a - 1) * (-1)) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const (p := a) (Or.inl h1.ne')).congr_deriv ?_
      dsimp only [Pi.sub_apply, id_eq]; ring
    have hd2 : HasDerivAt (fun s : ℝ => (1 + s) ^ b) (b * (1 + t) ^ (b - 1) * 1) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).rpow_const (p := b) (Or.inl h2.ne')).congr_deriv ?_
      dsimp only [Pi.add_apply, id_eq]; ring
    convert hd1.mul hd2 using 1
    have hp1 : (1 - t) ^ a = (1 - t) * (1 - t) ^ (a - 1) := by
      conv_lhs => rw [show a = 1 + (a - 1) by ring, Real.rpow_add h1, Real.rpow_one]
    have hp2 : (1 + t) ^ b = (1 + t) * (1 + t) ^ (b - 1) := by
      conv_lhs => rw [show b = 1 + (b - 1) by ring, Real.rpow_add h2, Real.rpow_one]
    dsimp only [h']
    rw [hp1, hp2]
    ring
  have hint1 : IntegrableOn (fun t : ℝ => (1 - t) ^ (a - 1) * (1 + t) ^ b) (Set.Ioo (-1 : ℝ) 1) volume := by
    simpa [add_sub_cancel_right] using integrableOn_betaInt ha (by linarith : 0 < b + 1)
  have hint2 : IntegrableOn (fun t : ℝ => (1 - t) ^ (a - 1) * (1 + t) ^ (b - 1)) (Set.Ioo (-1 : ℝ) 1) volume :=
    integrableOn_betaInt ha hb
  have hint_h' : IntervalIntegrable h' volume (-1 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
    exact (hint1.const_mul (-(a + b))).add (hint2.const_mul (2 * b))
  have ht_left : Filter.Tendsto h (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ a) (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds ((2 : ℝ) ^ a)) := by
      have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ a) (-1 : ℝ) :=
        ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num : (1 : ℝ) - (-1) ≠ 0)))
      simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℝ => (1 + t) ^ b) (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ => (1 + t) ^ b) (-1 : ℝ) :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inr hb.le)
      simpa [Real.zero_rpow hb.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [h] using h1.mul h2
  have ht_right : Filter.Tendsto h (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (1 - t) ^ a) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds 0) := by
      have hc : ContinuousAt (fun t : ℝ => (1 - t) ^ a) (1 : ℝ) :=
        (continuousAt_const.sub continuousAt_id).rpow_const (Or.inr ha.le)
      simpa [Real.zero_rpow ha.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun t : ℝ => (1 + t) ^ b) (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))) (nhds ((2 : ℝ) ^ b)) := by
      have hc : ContinuousAt (fun t : ℝ => (1 + t) ^ b) (1 : ℝ) :=
        (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num : (1 : ℝ) + 1 ≠ 0))
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa [h] using h1.mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (by norm_num : (-1 : ℝ) < 1)
    hderiv hint_h' ht_left ht_right
  rw [sub_self, intervalIntegral.integral_of_le (by norm_num), ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
  have hsplit : ∫ t in Set.Ioo (-1 : ℝ) 1, h' t =
      -(a + b) * betaInt a (b + 1) + 2 * b * betaInt a b := by
    dsimp only [h', betaInt]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]
    simp [add_sub_cancel_right]
  linarith

lemma betaInt_add_nat_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (l : ℕ) :
    betaInt a (b + (l : ℝ)) =
      (2 : ℝ) ^ l * (∏ j ∈ Finset.range l, (b + (j : ℝ)) / (a + b + (j : ℝ))) * betaInt a b := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hb_l : 0 < b + (l : ℝ) := by positivity
    have hab_l : a + (b + (l : ℝ)) ≠ 0 := by linarith
    have hstep := betaInt_succ_right ha hb_l
    have h1 : betaInt a (b + ((l + 1 : ℕ) : ℝ)) =
        (2 * (b + (l : ℝ)) / (a + b + (l : ℝ))) * betaInt a (b + (l : ℝ)) := by
      have hcast : b + ((l + 1 : ℕ) : ℝ) = (b + (l : ℝ)) + 1 := by push_cast; ring
      rw [hcast]
      have hab' : a + b + (l : ℝ) ≠ 0 := by linarith
      field_simp [hab']
      linarith
    rw [h1, ih, Finset.prod_range_succ, pow_succ]
    ring

def spherePt (N : ℕ) (t : ℝ) (u : Metric.sphere (0 : Euc N) 1) : Euc (N + 1) :=
  WithLp.toLp 2 (Fin.lastCases t (fun i : Fin N => Real.sqrt (1 - t ^ (2 : ℕ)) * (u : Euc N) i))

lemma spherePt_mem_sphere {N : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (u : Metric.sphere (0 : Euc N) 1) :
    spherePt N t u ∈ Metric.sphere (0 : Euc (N + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h1t : 0 ≤ 1 - t ^ (2 : ℕ) := by nlinarith [ht.1, ht.2]
  have hu : ‖(u : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
  have hsq : ‖spherePt N t u‖ ^ (2 : ℕ) = 1 := by
    rw [norm_sq_euc, Fin.sum_univ_castSucc]
    simp only [spherePt, Fin.lastCases_castSucc, Fin.lastCases_last]
    have hsum : ∑ i : Fin N, (Real.sqrt (1 - t ^ (2 : ℕ)) * (u : Euc N) i) ^ (2 : ℕ) =
        (1 - t ^ (2 : ℕ)) * ‖(u : Euc N)‖ ^ (2 : ℕ) := by
      rw [norm_sq_euc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt h1t]
    rw [hsum, hu]; ring
  nlinarith [norm_nonneg (spherePt N t u)]

def spherePtS (N : ℕ) (t : ℝ) (u : Metric.sphere (0 : Euc N) 1) :
    Metric.sphere (0 : Euc (N + 1)) 1 :=
  if ht : t ∈ Set.Icc (-1 : ℝ) 1 then ⟨spherePt N t u, spherePt_mem_sphere ht u⟩
  else ⟨northPole N, northPole_mem_sphere⟩

lemma omegaFun_smul_eq_spherePt {N : ℕ} {r : ℝ} (hr : 0 < r) (u : Metric.sphere (0 : Euc N) 1) :
    omegaFun N (r • (u : Euc N)) = spherePt N ((1 - r ^ (2 : ℕ)) / (1 + r ^ (2 : ℕ))) u := by
  have hu : ‖(u : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
  have hnorm : ‖r • (u : Euc N)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
  have hden : 0 < 1 + r ^ (2 : ℕ) := by positivity
  have hsq : 1 - ((1 - r ^ (2 : ℕ)) / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ) =
      (2 * r / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ) := by
    field_simp [hden.ne']; ring
  have hsqrt : Real.sqrt (1 - ((1 - r ^ (2 : ℕ)) / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ)) =
      2 * r / (1 + r ^ (2 : ℕ)) := by
    rw [hsq, Real.sqrt_sq (by positivity)]
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [omegaFun, spherePt, hnorm]
  · simp only [omegaFun, spherePt, Fin.lastCases_castSucc, PiLp.smul_apply, smul_eq_mul, hnorm, hsqrt]
    ring

lemma dist_sq_northPole_spherePt {N : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1)
    (u : Metric.sphere (0 : Euc N) 1) :
    ‖northPole N - spherePt N t u‖ ^ (2 : ℕ) = 2 * (1 - t) := by
  have h1t : 0 ≤ 1 - t ^ (2 : ℕ) := by nlinarith [ht.1, ht.2]
  have hu : ‖(u : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
  rw [norm_sq_euc, Fin.sum_univ_castSucc]
  simp only [PiLp.sub_apply, northPole, spherePt, Fin.lastCases_castSucc, Fin.lastCases_last, zero_sub, neg_sq]
  have hsum : ∑ i : Fin N, (Real.sqrt (1 - t ^ (2 : ℕ)) * (u : Euc N) i) ^ (2 : ℕ) =
      (1 - t ^ (2 : ℕ)) * ‖(u : Euc N)‖ ^ (2 : ℕ) := by
    rw [norm_sq_euc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, Real.sq_sqrt h1t]
  rw [hsum, hu]; ring

set_option maxHeartbeats 800000 in
lemma integral_chord_mul_continuous {N : ℕ} {α : ℝ} (hN : 0 < N) (hα0 : 0 < α) (hαn : α < (N : ℝ))
    (F : Metric.sphere (0 : Euc (N + 1)) 1 → ℝ) (hF : Continuous F) :
    let S := Metric.sphere (0 : Euc (N + 1)) 1
    let σ := (volume : Measure (Euc (N + 1))).toSphere
    let S₀ := Metric.sphere (0 : Euc N) 1
    let σ₀ := (volume : Measure (Euc N)).toSphere
    let μ₀ : Measure S₀ := (σ₀ Set.univ)⁻¹ • σ₀
    let m := (N : ℝ) - α
    let β := m / 2
    let np : S := ⟨northPole N, northPole_mem_sphere⟩
    let chord : S → ℝ := fun y => if np = y then 0 else ‖(np : Euc (N + 1)) - (y : Euc (N + 1))‖ ^ (-m)
    ∫ y : S, chord y * F y ∂σ =
      (σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
        ∫ t in Set.Ioo (-1 : ℝ) 1,
          (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1) *
            (∫ u : S₀, F (spherePtS N t u) ∂μ₀) := by
  intro S σ S₀ σ₀ μ₀ m β np chord
  haveI : Nontrivial (Euc N) := by
    have hdim : 0 < Module.finrank ℝ (Euc N) := by rw [finrank_euclideanSpace_fin]; exact hN
    exact Module.finrank_pos_iff.mp hdim
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hβ_lt : β < (N : ℝ) / 2 := by dsimp [β, m]; linarith
  have hσ₀_ne : σ₀ Set.univ ≠ 0 := by
    dsimp only [σ₀]
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') (Metric.measure_ball_pos volume (0 : Euc N) zero_lt_one).ne'
  have hσ₀_lt : σ₀ Set.univ < ⊤ := measure_lt_top σ₀ Set.univ
  have hσ₀_pos : 0 < (σ₀ Set.univ).toReal := ENNReal.toReal_pos hσ₀_ne hσ₀_lt.ne
  -- Change of variables map g(r) = (1 - r^2) / (1 + r^2) from (0, ∞) onto (-1, 1)
  let g : ℝ → ℝ := fun r => (1 - r ^ (2 : ℕ)) / (1 + r ^ (2 : ℕ))
  let g' : ℝ → ℝ := fun r => -4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ)
  have hg_deriv : ∀ r ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (g' r) (Set.Ioi (0 : ℝ)) r := by
    intro r _
    have hden : (1 : ℝ) + r ^ (2 : ℕ) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun s : ℝ => 1 - s ^ (2 : ℕ)) (-(2 * r)) r := by
      have := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
      convert this using 1; ring
    have hd2 : HasDerivAt (fun s : ℝ => 1 + s ^ (2 : ℕ)) (2 * r) r := by
      have := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)
      convert this using 1; ring
    have hq := hd1.div hd2 hden
    refine (hq.congr_deriv ?_).hasDerivWithinAt
    dsimp only [g']
    field_simp [hden]; ring
  have hg_inj : Set.InjOn g (Set.Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    have hd1 : (1 : ℝ) + r₁ ^ (2 : ℕ) ≠ 0 := by positivity
    have hd2 : (1 : ℝ) + r₂ ^ (2 : ℕ) ≠ 0 := by positivity
    dsimp only [g] at heq
    rw [div_eq_div_iff hd1 hd2] at heq
    have hsq : r₁ ^ (2 : ℕ) = r₂ ^ (2 : ℕ) := by linarith
    have hr1 : 0 < r₁ := hr₁
    have hr2 : 0 < r₂ := hr₂
    nlinarith
  have hg_img : g '' Set.Ioi (0 : ℝ) = Set.Ioo (-1 : ℝ) 1 := by
    ext t
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hr0 : 0 < r := hr
      have hden : 0 < 1 + r ^ (2 : ℕ) := by positivity
      constructor
      · rw [lt_div_iff₀ hden]; nlinarith
      · rw [div_lt_iff₀ hden]; nlinarith
    · rintro ⟨ht1, ht2⟩
      have hpos : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
      refine ⟨Real.sqrt ((1 - t) / (1 + t)), Real.sqrt_pos.mpr hpos, ?_⟩
      dsimp only [g]
      rw [Real.sq_sqrt hpos.le]
      have h1t : 1 + t ≠ 0 := by linarith
      field_simp [h1t]; ring
  -- Helper identity for Jacobian weight under g
  have hjac : ∀ r : ℝ, 0 < r →
      |g' r| * ((1 - g r) ^ (-β) * (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1)) =
        (2 : ℝ) ^ β * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β)) := by
    intro r hr
    have hden : 0 < 1 + r ^ (2 : ℕ) := by positivity
    have h1mg : 1 - g r = 2 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ)) := by
      dsimp only [g]; field_simp [hden.ne']; ring
    have h1mg2 : 1 - g r ^ (2 : ℕ) = (2 * r / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ) := by
      dsimp only [g]; field_simp [hden.ne']; ring
    have habs : |g' r| = 4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ) := by
      dsimp only [g']
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + r ^ (2 : ℕ)) ^ (2 : ℕ)),
        show -4 * r = -(4 * r) by ring, abs_neg, abs_of_pos (by positivity : 0 < 4 * r)]
    have hpow1 : (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1) = (2 * r / (1 + r ^ (2 : ℕ))) ^ ((N : ℝ) - 2) := by
      rw [h1mg2, ← Real.rpow_natCast (2 * r / (1 + r ^ (2 : ℕ))) 2,
        ← Real.rpow_mul (by positivity : 0 ≤ 2 * r / (1 + r ^ (2 : ℕ)))]
      congr 1; push_cast; ring
    have hpow2 : (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β) = (2 : ℝ) ^ (-β) * (1 - g r) ^ (-β) := by
      rw [h1mg, show 4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ)) = 2 * (2 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) by ring,
        Real.mul_rpow (by positivity) (by positivity)]
    have hpow3 : (2 * r / (1 + r ^ (2 : ℕ))) ^ ((N : ℝ) - 2) * (4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ)) =
        r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N := by
      have hpos_a : 0 < 2 * r / (1 + r ^ (2 : ℕ)) := by positivity
      have hN1 : (N : ℝ) - 2 = ((N - 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub hN, Nat.cast_one]; ring
      have hmul : (2 * r / (1 + r ^ (2 : ℕ))) ^ ((N : ℝ) - 2) * (2 * r / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ) =
          (2 * r / (1 + r ^ (2 : ℕ))) ^ N := by
        rw [← Real.rpow_natCast (2 * r / (1 + r ^ (2 : ℕ))) 2,
          ← Real.rpow_add hpos_a, show (N : ℝ) - 2 + ((2 : ℕ) : ℝ) = (N : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      have h2r : 4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ) = (2 * r / (1 + r ^ (2 : ℕ))) ^ (2 : ℕ) * r⁻¹ := by
        field_simp [hden.ne', hr.ne']; ring
      rw [h2r, ← mul_assoc, hmul]
      have hrN : r ^ N = r ^ (N - 1) * r := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ]
      have h2d : (2 / (1 + r ^ (2 : ℕ))) ^ N = (2 : ℝ) ^ N / (1 + r ^ (2 : ℕ)) ^ N := div_pow _ _ _
      rw [div_pow, mul_pow, hrN, h2d]
      field_simp [hden.ne', hr.ne']
    rw [habs, hpow1, hpow2]
    have h2b : (2 : ℝ) ^ β * (2 : ℝ) ^ (-β) = 1 := by
      rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
    calc 4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ) * ((1 - g r) ^ (-β) * (2 * r / (1 + r ^ (2 : ℕ))) ^ ((N : ℝ) - 2))
        = (1 - g r) ^ (-β) * ((2 * r / (1 + r ^ (2 : ℕ))) ^ ((N : ℝ) - 2) * (4 * r / (1 + r ^ (2 : ℕ)) ^ (2 : ℕ))) := by ring
      _ = (1 - g r) ^ (-β) * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N) := by rw [hpow3]
      _ = ((2 : ℝ) ^ β * (2 : ℝ) ^ (-β)) * ((1 - g r) ^ (-β) * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N)) := by
          rw [h2b, one_mul]
      _ = (2 : ℝ) ^ β * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N * ((2 : ℝ) ^ (-β) * (1 - g r) ^ (-β))) := by ring
  -- Formula for chord at omegaFun (r • u)
  have hchord_eval : ∀ (r : ℝ), 0 < r → ∀ (u : S₀),
      chord ⟨omegaFun N (r • (u : Euc N)), omegaFun_mem_sphere _⟩ =
        (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β) := by
    intro r hr u
    have hu : ‖(u : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
    have hne : np ≠ ⟨omegaFun N (r • (u : Euc N)), omegaFun_mem_sphere _⟩ := by
      intro heq
      have hval : northPole N = omegaFun N (r • (u : Euc N)) := congr_arg Subtype.val heq
      rw [← omegaFun_zero] at hval
      have h0 : (0 : Euc N) = r • (u : Euc N) := omegaFun_injective hval
      have hn0 : 0 = r := by
        have := congr_arg norm h0
        simpa [norm_smul, Real.norm_of_nonneg hr.le, hu] using this
      linarith
    dsimp only [chord]
    rw [if_neg hne]
    have hdist2 : ‖(np : Euc (N + 1)) - omegaFun N (r • (u : Euc N))‖ ^ (2 : ℕ) =
        4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ)) := by
      change ‖northPole N - omegaFun N (r • (u : Euc N))‖ ^ (2 : ℕ) = _
      rw [← omegaFun_zero, dist_sq_omegaFun]
      have hnorm : ‖r • (u : Euc N)‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
      simp only [OmegaFun, norm_zero, zero_pow two_ne_zero, add_zero, zero_sub, norm_neg, hnorm]
      ring
    have hnorm_eq : ‖(np : Euc (N + 1)) - omegaFun N (r • (u : Euc N))‖ =
        (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ ((1 : ℝ) / 2) := by
      have hnn : 0 ≤ ‖(np : Euc (N + 1)) - omegaFun N (r • (u : Euc N))‖ := norm_nonneg _
      rw [← Real.sqrt_eq_rpow, ← hdist2, Real.sqrt_sq hnn]
    rw [hnorm_eq, ← Real.rpow_mul (by positivity)]
    congr 1
    dsimp only [β]
    ring
  -- Step 1: Bound F on the compact sphere S
  have hS_comp : IsCompact (Set.univ : Set S) := isCompact_univ
  rcases hS_comp.exists_bound_of_continuousOn hF.continuousOn with ⟨M, hM⟩
  have hM_nn : ∀ y : S, |F y| ≤ max M 0 := fun y =>
    le_trans (by simpa [Real.norm_eq_abs] using hM y (Set.mem_univ y)) (le_max_left M 0)
  -- Step 2: Establish integrability of the radial weight on (0, ∞)
  have hrad_int : IntegrableOn (fun r : ℝ =>
      r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β))
      (Set.Ioi (0 : ℝ)) volume := by
    have hbeta : IntegrableOn (fun t : ℝ => (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1))
        (Set.Ioo (-1 : ℝ) 1) volume := by
      have hb := integrableOn_betaInt (a := (N : ℝ) / 2 - β) (b := (N : ℝ) / 2) (by linarith) (by linarith)
      refine hb.congr_fun (fun t ht => ?_) measurableSet_Ioo
      have h1 : 0 < 1 - t := by linarith [ht.2]
      have h2 : 0 < 1 + t := by linarith [ht.1]
      have hfac : 1 - t ^ (2 : ℕ) = (1 - t) * (1 + t) := by ring
      have hexp : (N : ℝ) / 2 - β - 1 = -β + ((N : ℝ) / 2 - 1) := by ring
      rw [hfac, Real.mul_rpow h1.le h2.le, ← mul_assoc, ← Real.rpow_add h1, ← hexp]
    have hchange : IntegrableOn (fun r : ℝ =>
        |g' r| * ((1 - g r) ^ (-β) * (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1))) (Set.Ioi (0 : ℝ)) volume := by
      have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj
        (fun t : ℝ => (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1))).mp
        (by rwa [hg_img])
      simpa [smul_eq_mul] using h1
    have hscaled : IntegrableOn (fun r : ℝ =>
        (2 : ℝ) ^ (-β) * (|g' r| * ((1 - g r) ^ (-β) * (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1))))
        (Set.Ioi (0 : ℝ)) volume := hchange.const_mul ((2 : ℝ) ^ (-β))
    refine hscaled.congr_fun (fun r hr => ?_) measurableSet_Ioi
    dsimp only
    rw [hjac r hr, ← mul_assoc, ← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  -- Step 3: Pull back from S to Euc N via Part 2
  let φ : Euc N → S := fun x => ⟨omegaFun N x, omegaFun_mem_sphere x⟩
  have hφ_meas : Measurable φ := (continuous_omegaFun.subtype_mk omegaFun_mem_sphere).measurable
  have hchord_meas : Measurable chord := by
    dsimp only [chord]
    refine Measurable.ite (measurableSet_eq_fun measurable_const measurable_id) measurable_const ?_
    exact (((continuous_const.sub continuous_subtype_val).norm).measurable).pow_const (-m)
  have hF_meas : Measurable F := hF.measurable
  have hdens_meas : Measurable (fun x : Euc N => ENNReal.ofReal ((OmegaFun N x) ^ N)) :=
    ENNReal.measurable_ofReal.comp (continuous_OmegaFun.pow N).measurable
  have hdens_lt : ∀ᵐ x ∂(volume : Measure (Euc N)), ENNReal.ofReal ((OmegaFun N x) ^ N) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hmap_eq : Measure.map φ
      ((volume : Measure (Euc N)).withDensity (fun x => ENNReal.ofReal ((OmegaFun N x) ^ N))) = σ :=
    map_omegaFun_withDensity_eq_toSphere hN omegaFun_mem_sphere
  have hprod_meas : AEStronglyMeasurable (fun y : S => chord y * F y)
      (Measure.map φ ((volume : Measure (Euc N)).withDensity (fun x => ENNReal.ofReal ((OmegaFun N x) ^ N)))) :=
    (hchord_meas.mul hF_meas).aestronglyMeasurable
  rw [← hmap_eq, integral_map hφ_meas.aemeasurable hprod_meas,
    integral_withDensity_eq_integral_toReal_smul hdens_meas hdens_lt]
  have htoReal : ∀ x : Euc N, (ENNReal.ofReal ((OmegaFun N x) ^ N)).toReal • (chord (φ x) * F (φ x)) =
      (OmegaFun N x) ^ N * (chord (φ x) * F (φ x)) := fun x => by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg (OmegaFun_pos x).le N)]
  simp_rw [htoReal]
  -- Step 4: Polar coordinates on Euc N via HaarToSphere
  let H : Euc N → ℝ := fun x => (OmegaFun N x) ^ N * (chord (φ x) * F (φ x))
  let Hpol : S₀ × Set.Ioi (0 : ℝ) → ℝ := fun p => H (p.2.1 • (p.1 : Euc N))
  have hpol_eq : ∫ x : Euc N, H x ∂volume =
      ∫ p : S₀ × Set.Ioi (0 : ℝ), Hpol p ∂(σ₀.prod (Measure.volumeIoiPow (N - 1))) := by
    have hdim : Module.finrank ℝ (Euc N) = N := finrank_euclideanSpace_fin
    have hmp := (volume : Measure (Euc N)).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    calc ∫ x : Euc N, H x ∂volume
        = ∫ x : ({(0 : Euc N)}ᶜ : Set (Euc N)), H x.1 ∂((volume : Measure (Euc N)).comap Subtype.val) := by
          rw [integral_subtype_comap (measurableSet_singleton _).compl H, restrict_compl_singleton]
      _ = ∫ p : S₀ × Set.Ioi (0 : ℝ), Hpol p ∂(σ₀.prod (Measure.volumeIoiPow (N - 1))) := by
          have hcomp := hmp.integral_comp (Homeomorph.measurableEmbedding _) Hpol
          rw [← hcomp]
          congr 1; funext x
          dsimp only [Function.comp_apply, Hpol]
          congr 1
          symm
          have hxne : (x : Euc N) ≠ 0 := x.2
          simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hxne)]
  change ∫ x : Euc N, H x ∂volume = _
  rw [hpol_eq]
  -- Step 5: Prove Integrable Hpol on S₀ × Ioi 0 so we can apply integral_prod_symm
  have hHpol_meas : Measurable Hpol := by
    have hsmul : Continuous (fun p : S₀ × Set.Ioi (0 : ℝ) => p.2.1 • (p.1 : Euc N)) :=
      (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
    have hH_meas : Measurable H :=
      (continuous_OmegaFun.pow N).measurable.mul ((hchord_meas.comp hφ_meas).mul (hF_meas.comp hφ_meas))
    exact hH_meas.comp hsmul.measurable
  have hHpol_int : Integrable Hpol (σ₀.prod (Measure.volumeIoiPow (N - 1))) := by
    let B : Set.Ioi (0 : ℝ) → ℝ := fun r =>
      max M 0 * ((2 / (1 + r.1 ^ (2 : ℕ))) ^ N * (4 * r.1 ^ (2 : ℕ) / (1 + r.1 ^ (2 : ℕ))) ^ (-β))
    have hB_int : Integrable B (Measure.volumeIoiPow (N - 1)) := by
      have hm_dens : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (N - 1))) :=
        ENNReal.measurable_ofReal.comp ((continuous_subtype_val.pow (N - 1)).measurable)
      rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' hm_dens
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      change Integrable ((fun r : ℝ => (ENNReal.ofReal (r ^ (N - 1))).toReal •
        (max M 0 * ((2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β)))) ∘ Subtype.val)
        (Measure.comap Subtype.val volume)
      rw [← integrableOn_iff_comap_subtypeVal measurableSet_Ioi]
      have hsc : IntegrableOn (fun r : ℝ => max M 0 * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N *
          (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β))) (Set.Ioi (0 : ℝ)) volume :=
        hrad_int.const_mul (max M 0)
      refine hsc.congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr0 : 0 < r := hr
      dsimp only
      rw [ENNReal.toReal_ofReal (pow_nonneg hr0.le _), smul_eq_mul]
      ring
    have hB_prod : Integrable (fun p : S₀ × Set.Ioi (0 : ℝ) => B p.2) (σ₀.prod (Measure.volumeIoiPow (N - 1))) :=
      hB_int.comp_snd σ₀
    refine hB_prod.mono' hHpol_meas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    have hr : 0 < p.2.1 := p.2.2
    have hu : ‖(p.1 : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using p.1.2
    have hnorm : ‖p.2.1 • (p.1 : Euc N)‖ = p.2.1 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, hu, mul_one]
    dsimp only [Hpol, H, B]
    rw [hchord_eval p.2.1 hr p.1, OmegaFun, hnorm, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 / (1 + p.2.1 ^ (2 : ℕ))) ^ N),
      abs_of_pos (Real.rpow_pos_of_pos (by positivity) (-β))]
    have hFb := hM_nn (φ (p.2.1 • (p.1 : Euc N)))
    have hpos_fac : 0 ≤ (2 / (1 + p.2.1 ^ (2 : ℕ))) ^ N * (4 * p.2.1 ^ (2 : ℕ) / (1 + p.2.1 ^ (2 : ℕ))) ^ (-β) :=
      by positivity
    calc (2 / (1 + p.2.1 ^ (2 : ℕ))) ^ N * ((4 * p.2.1 ^ (2 : ℕ) / (1 + p.2.1 ^ (2 : ℕ))) ^ (-β) * |F (φ (p.2.1 • (p.1 : Euc N)))|)
        = |F (φ (p.2.1 • (p.1 : Euc N)))| * ((2 / (1 + p.2.1 ^ (2 : ℕ))) ^ N * (4 * p.2.1 ^ (2 : ℕ) / (1 + p.2.1 ^ (2 : ℕ))) ^ (-β)) := by ring
      _ ≤ max M 0 * ((2 / (1 + p.2.1 ^ (2 : ℕ))) ^ N * (4 * p.2.1 ^ (2 : ℕ) / (1 + p.2.1 ^ (2 : ℕ))) ^ (-β)) :=
          mul_le_mul_of_nonneg_right hFb hpos_fac
  -- Step 6: Apply Fubini (integral_prod_symm) and unwrap volumeIoiPow
  rw [integral_prod_symm Hpol hHpol_int]
  simp only [Measure.volumeIoiPow]
  have hm_dens2 : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ (N - 1))) :=
    ENNReal.measurable_ofReal.comp ((continuous_subtype_val.pow (N - 1)).measurable)
  rw [integral_withDensity_eq_integral_toReal_smul hm_dens2
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ =>
      (ENNReal.ofReal (r ^ (N - 1))).toReal • ∫ u : S₀, H (r • (u : Euc N)) ∂σ₀)]
  -- Step 7: Change variables r ↦ g r = (1 - r^2) / (1 + r^2)
  let Φ : ℝ → ℝ := fun t =>
    (1 - t) ^ (-β) * (1 - t ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1) * (∫ u : S₀, F (spherePtS N t u) ∂μ₀)
  have hchange := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hg_deriv hg_inj Φ
  rw [hg_img] at hchange
  rw [hchange, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hg_mem : g r ∈ Set.Icc (-1 : ℝ) 1 := by
    have hmem : g r ∈ Set.Ioo (-1 : ℝ) 1 := by rw [← hg_img]; exact ⟨r, hr, rfl⟩
    exact Set.Ioo_subset_Icc_self hmem
  have hinner : ∫ u : S₀, H (r • (u : Euc N)) ∂σ₀ =
      (2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β) *
        (σ₀ Set.univ).toReal * (∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀) := by
    have hfun : ∀ u : S₀, H (r • (u : Euc N)) =
        ((2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β)) *
          F (spherePtS N (g r) u) := fun u => by
      have hu : ‖(u : Euc N)‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using u.2
      have hnorm : ‖r • (u : Euc N)‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hu, mul_one]
      have hpt : φ (r • (u : Euc N)) = spherePtS N (g r) u := by
        apply Subtype.ext
        dsimp only [φ, spherePtS]
        rw [dif_pos hg_mem]
        exact omegaFun_smul_eq_spherePt hr0 u
      dsimp only [H]
      rw [hchord_eval r hr0 u, hpt, OmegaFun, hnorm]
      ring
    simp_rw [hfun]
    rw [integral_const_mul]
    have hμ₀_int : ∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀ =
        (σ₀ Set.univ).toReal⁻¹ * ∫ u : S₀, F (spherePtS N (g r) u) ∂σ₀ := by
      dsimp only [μ₀]
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rw [hμ₀_int]
    have hne : (σ₀ Set.univ).toReal ≠ 0 := hσ₀_pos.ne'
    field_simp [hne]
    rfl
  rw [ENNReal.toReal_ofReal (pow_nonneg hr0.le _), smul_eq_mul, smul_eq_mul, hinner]
  dsimp only [Φ]
  have hj := hjac r hr0
  have h2b : (2 : ℝ) ^ (-β) * (2 : ℝ) ^ β = 1 := by
    rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
  calc r ^ (N - 1) * ((2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β) *
          (σ₀ Set.univ).toReal * ∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀)
      = (σ₀ Set.univ).toReal * ((2 : ℝ) ^ (-β) * (2 : ℝ) ^ β) *
          (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β)) *
          (∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀) := by rw [h2b, mul_one]; ring
    _ = (σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
          ((2 : ℝ) ^ β * (r ^ (N - 1) * (2 / (1 + r ^ (2 : ℕ))) ^ N * (4 * r ^ (2 : ℕ) / (1 + r ^ (2 : ℕ))) ^ (-β))) *
          (∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀) := by ring
    _ = (σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
          (|g' r| * ((1 - g r) ^ (-β) * (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1))) *
          (∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀) := by rw [← hj]
    _ = (σ₀ Set.univ).toReal * (2 : ℝ) ^ (-β) *
          (|g' r| * ((1 - g r) ^ (-β) * (1 - g r ^ (2 : ℕ)) ^ ((N : ℝ) / 2 - 1) *
            ∫ u : S₀, F (spherePtS N (g r) u) ∂μ₀)) := by ring

end TfcRemark11SphereAux
end
