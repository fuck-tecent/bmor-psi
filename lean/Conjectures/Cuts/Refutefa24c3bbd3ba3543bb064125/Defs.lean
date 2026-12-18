import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def orbitDist {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) : ℝ :=
  ⨅ U : {U : Matrix ι ι ℂ // Uᴴ * U = 1}, ‖A - (U.val)ᴴ * B * U.val‖

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def blockRepeat {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ :=
  Matrix.of fun (p q : Fin k × Fin n) => if p.1 = q.1 then A p.2 q.2 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbitDist_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    0 ≤ orbitDist A B := by
  unfold orbitDist
  exact Real.iInf_nonneg fun _ => norm_nonneg _

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_eq_kronecker {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    blockRepeat k A = (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ A := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst h; simp [blockRepeat]
  · simp [blockRepeat, h, one_apply_ne h]

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_mul {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    blockRepeat k A * blockRepeat k B = blockRepeat k (A * B) := by
  simp only [blockRepeat_eq_kronecker, ← mul_kronecker_mul, Matrix.one_mul]

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_conjTranspose {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    (blockRepeat k A)ᴴ = blockRepeat k Aᴴ := by
  simp only [blockRepeat_eq_kronecker, conjTranspose_kronecker, conjTranspose_one]

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_add {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    blockRepeat k (A + B) = blockRepeat k A + blockRepeat k B := by
  simp only [blockRepeat_eq_kronecker, kronecker_add]

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_smul {n : ℕ} (k : ℕ) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    blockRepeat k (c • A) = c • blockRepeat k A := by
  simp only [blockRepeat_eq_kronecker, kronecker_smul]

open scoped Kronecker in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_one {n : ℕ} (k : ℕ) :
    blockRepeat k (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simp only [blockRepeat_eq_kronecker, one_kronecker_one]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem blockRepeat_sub {n : ℕ} (k : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    blockRepeat k (A - B) = blockRepeat k A - blockRepeat k B := by
  ext p q
  by_cases h : p.1 = q.1 <;> simp [blockRepeat, h]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbitDist_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B U : Matrix ι ι ℂ)
    (hU : Uᴴ * U = 1) : orbitDist A B ≤ ‖A - Uᴴ * B * U‖ := by
  unfold orbitDist
  exact ciInf_le ⟨0, by rintro _ ⟨V, rfl⟩; exact norm_nonneg _⟩
    (⟨U, hU⟩ : {U : Matrix ι ι ℂ // Uᴴ * U = 1})

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem norm_le_one_of_unitary {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (U : Matrix κ ι ℂ) (hU : Uᴴ * U = 1) : ‖U‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self U
  rw [hU] at h
  have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp [Subsingleton.elim (1 : Matrix ι ι ℂ) 0]
    · exact norm_one.le
  nlinarith [norm_nonneg U]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isCompact_unitaries {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsCompact {U : Matrix ι ι ℂ | Uᴴ * U = 1} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_eq (by fun_prop) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Matrix ι ι ℂ)) (r := 1)).subset ?_
    intro U hU
    simpa using norm_le_one_of_unitary U hU

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbitDist_attained {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    ∃ U : Matrix ι ι ℂ, Uᴴ * U = 1 ∧ ‖A - Uᴴ * B * U‖ = orbitDist A B := by
  have hne : ({U : Matrix ι ι ℂ | Uᴴ * U = 1}).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun U : Matrix ι ι ℂ => ‖A - Uᴴ * B * U‖)
      {U : Matrix ι ι ℂ | Uᴴ * U = 1} := by fun_prop
  obtain ⟨U, hU, hmin⟩ := isCompact_unitaries.exists_isMinOn hne hcont
  refine ⟨U, hU, le_antisymm ?_ (orbitDist_le A B U hU)⟩
  have : Nonempty {U : Matrix ι ι ℂ // Uᴴ * U = 1} := ⟨⟨1, by simp⟩⟩
  unfold orbitDist
  exact le_ciInf fun V => hmin V.property

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem orbitDist_le_of_isometry {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (A B : Matrix ι ι ℂ) (P Q : Matrix κ ι ℂ) (hP : Pᴴ * P = 1)
    (hQ : Q * Qᴴ = 1) (V : Matrix κ κ ℂ) (hV : Vᴴ * V = 1) :
    orbitDist A B ≤ ‖P * A * Pᴴ - Vᴴ * (Q * B * Qᴴ) * V‖ := by
  have hU : (Qᴴ * V * P)ᴴ * (Qᴴ * V * P) = 1 := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qᴴ, hQ, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
      hP]
  refine (orbitDist_le A B _ hU).trans ?_
  set X := P * A * Pᴴ - Vᴴ * (Q * B * Qᴴ) * V
  have heq : A - (Qᴴ * V * P)ᴴ * B * (Qᴴ * V * P) = Pᴴ * X * P := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [hP, Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.one_mul]
    · simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [heq]
  have hP1 : ‖P‖ ≤ 1 := norm_le_one_of_unitary P hP
  have hP2 : ‖Pᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hP1
  calc ‖Pᴴ * X * P‖ ≤ ‖Pᴴ * X‖ * ‖P‖ := l2_opNorm_mul _ _
    _ ≤ ‖Pᴴ‖ * ‖X‖ * ‖P‖ := by gcongr; exact l2_opNorm_mul _ _
    _ ≤ 1 * ‖X‖ * 1 := by gcongr
    _ = ‖X‖ := by ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem norm_sq_le_of_gram {ι : Type*} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℂ)
    (c γ : ℝ) (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    (h : Mᴴ * M + (c : ℂ) • (Nᴴ * N) = (γ : ℂ) • 1) : ‖M‖ ^ 2 ≤ γ := by
  have gram : ∀ (X : Matrix ι ι ℂ) (y : EuclideanSpace ℂ ι),
      inner ℂ y (toEuclideanCLM (n := ι) (𝕜 := ℂ) (Xᴴ * X) y) =
        ((‖toEuclideanCLM (n := ι) (𝕜 := ℂ) X y‖ ^ 2 : ℝ) : ℂ) := by
    intro X y
    rw [← star_eq_conjTranspose, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have self : ∀ y : EuclideanSpace ℂ ι, inner ℂ y y = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have key : ∀ x : EuclideanSpace ℂ ι,
      ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) M x‖ ^ 2 ≤ γ * ‖x‖ ^ 2 := by
    intro x
    have hx := congrArg (fun A => inner ℂ x (toEuclideanCLM (n := ι) (𝕜 := ℂ) A x)) h
    simp only [map_add, map_smul, map_one, add_apply,
      smul_apply, one_apply_eq_self, inner_add_right,
      inner_smul_right, gram, self] at hx
    have hx' : ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) M x‖ ^ 2 +
        c * ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) N x‖ ^ 2 = γ * ‖x‖ ^ 2 := by
      exact_mod_cast hx
    nlinarith [mul_nonneg hc (sq_nonneg ‖toEuclideanCLM (n := ι) (𝕜 := ℂ) N x‖)]
  have hle : ‖M‖ ≤ Real.sqrt γ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    rw [← Real.sqrt_sq (norm_nonneg (toEuclideanCLM (n := ι) (𝕜 := ℂ) M x)),
      ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul hγ]
    exact Real.sqrt_le_sqrt (key x)
  calc ‖M‖ ^ 2 ≤ Real.sqrt γ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = γ := Real.sq_sqrt hγ

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def iSqrt3 : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def centre : Fin 3 → ℂ := ![1, (4 + 5 * iSqrt3) / 13, (-1 + 2 * iSqrt3) / 13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def lists : Fin 3 → Fin 6 → ℤ :=
  ![![0, 34, 69, 60, 55, 30], ![0, -34, -68, -59, -50, -25], ![34, 0, -1, -5, -10, -30]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def bCoeff : Fin 3 → ℚ := ![295, 43, 50]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def dCoeff : Fin 3 → ℚ := ![153 / 182, 225 / 182, 153 / 182]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kDiag : Fin 3 → ℚ := ![39 / 98 * 1058, 39 / 98 * (-580), 39 / 98 * 1058]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def kappa : ℚ := 39 / 98 * 295 * 43 * 50

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def eCoeff (j : Fin 3) : ℚ := -kappa - kDiag j * bCoeff j ^ 2

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def etaCoeff : Fin 3 → ℂ :=
  ![-15 + 17 * iSqrt3, -9 + 5 * iSqrt3, -15 + 17 * iSqrt3]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def fPert (j : Fin 3) (t x : ℝ) : ℂ :=
  (t : ℂ) ^ 2 * etaCoeff j * (bCoeff j : ℂ) * (x : ℂ) ^ 2 + (t : ℂ) ^ 3 * (x : ℂ) / (dCoeff j : ℂ) +
    (t : ℂ) ^ 4 * (eCoeff j : ℂ) * (x : ℂ) ^ 4 / (dCoeff j : ℂ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def entryA (t : ℝ) (p : Fin 3 × Fin 6) : ℂ :=
  centre p.1 + ![fPert 0 t (lists 0 p.2), fPert 1 t (lists 1 p.2), 0] p.1

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def entryB (t : ℝ) (p : Fin 3 × Fin 6) : ℂ :=
  -(centre p.1 + ![fPert 2 t (lists 2 p.2), 0, 0] p.1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def diagA (t : ℝ) : Fin 18 → ℂ :=
  fun i => entryA t ((finProdFinEquiv (m := 3) (n := 6)).symm (Fin.cast (by norm_num) i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def diagB (t : ℝ) : Fin 18 → ℂ :=
  fun i => entryB t ((finProdFinEquiv (m := 3) (n := 6)).symm (Fin.cast (by norm_num) i))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def pairA (t : ℝ) : Matrix (Fin 18) (Fin 18) ℂ := diagonal (diagA t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def pairB (t : ℝ) : Matrix (Fin 18) (Fin 18) ℂ := diagonal (diagB t)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def refA : Matrix (Fin 3) (Fin 3) ℂ := diagonal centre

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def refV : Fin 3 → ℂ := ![(Real.sqrt (5 / 8) : ℂ), 1 / 2, (Real.sqrt (1 / 8) : ℂ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def refR : Matrix (Fin 3) (Fin 3) ℂ := 1 - 2 • vecMulVec refV refV

end AimeOrbitProof
