import Mathlib
import Conjectures.Erdos.P1101.GridVolumes

open scoped Classical BigOperators RealInnerProductSpace
open Module

namespace Conjectures.Erdos.P1101
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I ι : Type*} {p n ℓ : ℕ}

def hsInner (A B : V →ₗ[ℝ] V) : ℝ := LinearMap.trace ℝ V (A.adjoint ∘ₗ B)

def hsNormSq (A : V →ₗ[ℝ] V) := hsInner A A

def hsNorm (A : V →ₗ[ℝ] V) := Real.sqrt (hsNormSq A)

theorem hsInner_basis [Fintype ι] (basis : OrthonormalBasis ι ℝ V) (A B : V →ₗ[ℝ] V) :
    hsInner A B = ∑ idx, ⟪A (basis idx), B (basis idx)⟫ := by
  rw [hsInner, LinearMap.trace_eq_sum_inner _ basis]
  simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]

theorem hsNormSq_basis [Fintype ι] (basis : OrthonormalBasis ι ℝ V) (A : V →ₗ[ℝ] V) :
    hsNormSq A = ∑ idx, ‖A (basis idx)‖ ^ 2 := by
  simp only [hsNormSq, hsInner_basis basis, real_inner_self_eq_norm_sq]

theorem hsInner_comm (A B : V →ₗ[ℝ] V) : hsInner A B = hsInner B A := by
  rw [hsInner_basis (stdOrthonormalBasis ℝ V), hsInner_basis (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _

theorem hsInner_add_left (A B D : V →ₗ[ℝ] V) : hsInner (A + B) D = hsInner A D + hsInner B D := by
  simp only [hsInner_basis (stdOrthonormalBasis ℝ V), LinearMap.add_apply, inner_add_left,
    Finset.sum_add_distrib]

theorem hsInner_add_right (A B D : V →ₗ[ℝ] V) : hsInner A (B + D) = hsInner A B + hsInner A D := by
  rw [hsInner_comm, hsInner_add_left, hsInner_comm B, hsInner_comm D]

theorem hsInner_smul_left (a : ℝ) (A B : V →ₗ[ℝ] V) : hsInner (a • A) B = a * hsInner A B := by
  simp only [hsInner_basis (stdOrthonormalBasis ℝ V), LinearMap.smul_apply, real_inner_smul_left,
    Finset.mul_sum]

theorem hsInner_smul_right (a : ℝ) (A B : V →ₗ[ℝ] V) : hsInner A (a • B) = a * hsInner A B := by
  rw [hsInner_comm, hsInner_smul_left, hsInner_comm B]

theorem hsInner_sum_left (indices : Finset I) (A : I → V →ₗ[ℝ] V) (B : V →ₗ[ℝ] V) :
    hsInner (∑ idx ∈ indices, A idx) B = ∑ idx ∈ indices, hsInner (A idx) B := by
  simp only [hsInner_basis (stdOrthonormalBasis ℝ V), LinearMap.sum_apply, sum_inner]
  rw [Finset.sum_comm]

theorem hsInner_sum_right (indices : Finset I) (A : V →ₗ[ℝ] V) (B : I → V →ₗ[ℝ] V) :
    hsInner A (∑ idx ∈ indices, B idx) = ∑ idx ∈ indices, hsInner A (B idx) := by
  rw [hsInner_comm, hsInner_sum_left]
  exact Finset.sum_congr rfl fun _ _ => hsInner_comm _ _

theorem hsNormSq_nonneg (A : V →ₗ[ℝ] V) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_basis (stdOrthonormalBasis ℝ V)]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem hsNorm_nonneg (A : V →ₗ[ℝ] V) : 0 ≤ hsNorm A := Real.sqrt_nonneg _

theorem hsNorm_sq (A : V →ₗ[ℝ] V) : hsNorm A ^ 2 = hsNormSq A := Real.sq_sqrt (hsNormSq_nonneg _)

theorem hsNormSq_eq_zero {A : V →ₗ[ℝ] V} : hsNormSq A = 0 ↔ A = 0 := by
  let basis := stdOrthonormalBasis ℝ V
  rw [hsNormSq_basis basis]
  constructor
  · intro he
    apply basis.toBasis.ext
    intro idx
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp he idx (Finset.mem_univ _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl
    simp

theorem hsNorm_eq_zero {A : V →ₗ[ℝ] V} : hsNorm A = 0 ↔ A = 0 := by
  rw [hsNorm, Real.sqrt_eq_zero (hsNormSq_nonneg A), hsNormSq_eq_zero]

abbrev hsCore (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    InnerProductSpace.Core ℝ (V →ₗ[ℝ] V) where
  toCore := ⟨⟨hsInner⟩, fun A B => hsInner_comm B A, hsNormSq_nonneg, hsInner_add_left,
    fun A B a => hsInner_smul_left a A B⟩
  definite _ := hsNormSq_eq_zero.mp

section HSGeometry

local instance hsCoreInst : InnerProductSpace.Core ℝ (V →ₗ[ℝ] V) := hsCore V
local instance hsNormedInst : NormedAddCommGroup (V →ₗ[ℝ] V) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
local instance hsSpaceInst : InnerProductSpace ℝ (V →ₗ[ℝ] V) := InnerProductSpace.ofCore (hsCore V).toCore

theorem hsInner_le (A B : V →ₗ[ℝ] V) : |hsInner A B| ≤ hsNorm A * hsNorm B :=
  abs_real_inner_le_norm A B

theorem hsNorm_sub_le (A B : V →ₗ[ℝ] V) : hsNorm (A - B) ≤ hsNorm A + hsNorm B := norm_sub_le A B

theorem hsNorm_smul (a : ℝ) (A : V →ₗ[ℝ] V) : hsNorm (a • A) = |a| * hsNorm A := norm_smul a A

def rankOne (x y : V) : V →ₗ[ℝ] V := (InnerProductSpace.rankOne ℝ x y).toLinearMap

omit [FiniteDimensional ℝ V] in
theorem rankOne_apply (x y z : V) : rankOne x y z = ⟪y, z⟫ • x := rfl

theorem rankOne_adjoint (x y : V) : (rankOne x y).adjoint = rankOne y x := by
  apply LinearMap.ext
  intro z
  apply ext_inner_right ℝ
  intro v
  rw [LinearMap.adjoint_inner_left, rankOne_apply, rankOne_apply, real_inner_smul_right,
    real_inner_smul_left, real_inner_comm x z, mul_comm]

theorem rankOne_symmetric (x : V) : (rankOne x x).IsSymmetric := by
  intro y z
  rw [← LinearMap.adjoint_inner_left, rankOne_adjoint]

theorem hsInner_rankOne (A : V →ₗ[ℝ] V) (x y : V) : hsInner A (rankOne x y) = ⟪A y, x⟫ := by
  have he : A.adjoint ∘ₗ rankOne x y = rankOne (A.adjoint x) y := by
    ext z
    rw [LinearMap.comp_apply, rankOne_apply, rankOne_apply, map_smul]
  rw [hsInner, he, rankOne, InnerProductSpace.trace_rankOne, LinearMap.adjoint_inner_right]

theorem hsNormSq_rankOne (x y : V) : hsNormSq (rankOne x y) = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [hsNormSq, hsInner_rankOne, rankOne_apply, real_inner_smul_left,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_comm]

theorem hsNorm_rankOne (x y : V) : hsNorm (rankOne x y) = ‖x‖ * ‖y‖ := by
  rw [hsNorm, hsNormSq_rankOne, ← mul_pow, Real.sqrt_sq (by positivity)]

theorem hsNorm_apply_le (A : V →ₗ[ℝ] V) (x : V) : ‖A x‖ ≤ hsNorm A * ‖x‖ := by
  have hh := hsInner_le A (rankOne (A x) x)
  rw [hsInner_rankOne, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), hsNorm_rankOne] at hh
  have hn := hsNorm_nonneg A
  rcases (norm_nonneg (A x)).eq_or_lt with he | hp
  · rw [← he]; positivity
  · apply le_of_mul_le_mul_left _ hp
    linarith

theorem hs_smallMap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) : smallMap A (hsNorm A) := hsNorm_apply_le A

theorem hsNormSq_adjoint (A : V →ₗ[ℝ] V) : hsNormSq A.adjoint = hsNormSq A := by
  rw [hsNormSq, hsInner, LinearMap.adjoint_adjoint, LinearMap.trace_comp_comm']
  rfl

def isSupportedOn (Y : Submodule ℝ V) (R : V →ₗ[ℝ] V) : Prop :=
  R.IsSymmetric ∧ ∀ x, R x ∈ Y

variable {Y : Submodule ℝ V} {R : V →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
theorem isSupportedOn.kill (hs : isSupportedOn Y R) {x : V} (hx : x ∈ Yᗮ) : R x = 0 := by
  apply ext_inner_left ℝ
  intro y
  rw [← hs.1, inner_zero_right]
  exact (Submodule.mem_orthogonal Y x).mp hx _ (hs.2 y)

theorem isSupportedOn.project (hs : isSupportedOn Y R) (x : V) : R (Y.starProjection x) = R x := by
  have he := hs.kill (Y.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero] at he
  exact he.symm

theorem isSupportedOn.quadratic (hs : isSupportedOn Y R) (x : V) :
    |⟪R x, x⟫| ≤ hsNorm R * ‖Y.starProjection x‖ ^ 2 := by
  have he := Y.inner_starProjection_left_eq_right (R x) x
  rw [Submodule.starProjection_eq_self_iff.mpr (hs.2 x)] at he
  rw [he, ← hs.project x, pow_two, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hsNorm_apply_le _ _) (norm_nonneg _))

theorem isSupportedOn.rank_le (hs : isSupportedOn Y R) : finrank ℝ (LinearMap.range R) ≤ finrank ℝ Y :=
  Submodule.finrank_mono (show LinearMap.range R ≤ Y from by rintro _ ⟨x, rfl⟩; exact hs.2 x)

theorem supported_spectral (hs : isSupportedOn Y R) (hp : finrank ℝ Y ≤ p) :
    ∃ k ≤ p, ∃ basis : OrthonormalBasis (Fin k) ℝ Y, ∃ μ : Fin k → ℝ,
      (∀ idx, R (basis idx) = μ idx • (basis idx : V)) ∧
      R = ∑ idx, μ idx • rankOne (basis idx : V) (basis idx : V) ∧
      hsNormSq R = ∑ idx, μ idx ^ 2 ∧
      ∀ B, hsInner R B = ∑ idx, μ idx * ⟪B (basis idx), (basis idx : V)⟫ := by
  have hsym := hs.1.restrict_invariant (V := Y) (fun x _ => hs.2 x)
  let basis := hsym.eigenvectorBasis rfl
  let μ := hsym.eigenvalues rfl
  have he : ∀ idx, R (basis idx) = μ idx • (basis idx : V) := by
    intro idx
    exact congrArg (fun val : Y => val.val) (hsym.apply_eigenvectorBasis rfl idx)
  have hd : R = ∑ idx, μ idx • rankOne (basis idx : V) (basis idx : V) := by
    apply LinearMap.ext
    intro x
    have hexp := congrArg Y.subtype (basis.sum_repr ⟨R x, hs.2 x⟩)
    rw [map_sum] at hexp
    refine hexp.symm.trans ?_
    rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro idx _
    rw [map_smul, LinearMap.smul_apply, rankOne_apply, basis.repr_apply_apply]
    change ⟪(basis idx : V), R x⟫ • (basis idx : V) = _
    rw [← hs.1, he, real_inner_smul_left, mul_smul]
  have hpair : ∀ B, hsInner R B = ∑ idx, μ idx * ⟪B (basis idx), (basis idx : V)⟫ := by
    intro B
    rw [hd, hsInner_sum_left]
    apply Finset.sum_congr rfl
    intro idx _
    rw [hsInner_smul_left, hsInner_comm, hsInner_rankOne]
  refine ⟨_, hp, basis, μ, he, hd, ?_, hpair⟩
  rw [hsNormSq, hpair]
  apply Finset.sum_congr rfl
  intro idx _
  have hn : ‖(basis idx : V)‖ = 1 := basis.orthonormal.1 idx
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
  ring

variable {S : Submodule ℝ (V →ₗ[ℝ] V)}

structure HSBasis (S : Submodule ℝ (V →ₗ[ℝ] V)) where
  vec : Fin (finrank ℝ S) → V →ₗ[ℝ] V
  mem : ∀ idx, vec idx ∈ S
  orth : ∀ idx other, hsInner (vec idx) (vec other) = if idx = other then 1 else 0
  expand : ∀ A ∈ S, ∑ idx, hsInner (vec idx) A • vec idx = A

def hsBasis (S : Submodule ℝ (V →ₗ[ℝ] V)) : HSBasis S := by
  let basis := stdOrthonormalBasis ℝ S
  refine ⟨fun idx => (basis idx).val, fun idx => (basis idx).property, ?_, ?_⟩
  · intro idx other
    exact (orthonormal_iff_ite.mp basis.orthonormal) idx other
  · intro A ha
    have he := congrArg S.subtype (basis.sum_repr ⟨A, ha⟩)
    simp only [map_sum, map_smul, basis.repr_apply_apply] at he
    exact he

def projS (basis : HSBasis S) (R : V →ₗ[ℝ] V) := ∑ idx, hsInner (basis.vec idx) R • basis.vec idx

def evalOp (basis : HSBasis S) (x : V) (R : V →ₗ[ℝ] V) := projS basis R x

def evalOpHsNormSq (basis : HSBasis S) (x : V) := ∑ idx, ‖basis.vec idx x‖ ^ 2

def isTest (basis : HSBasis S) (C : ℝ) (x : V) : Prop := ‖x‖ ≤ 1 ∧ evalOpHsNormSq basis x ≤ C

theorem HSBasis.unit (basis : HSBasis S) (idx : Fin (finrank ℝ S)) : hsNormSq (basis.vec idx) = 1 := by
  simp [hsNormSq, basis.orth]

theorem projS_mem (basis : HSBasis S) (R : V →ₗ[ℝ] V) : projS basis R ∈ S :=
  S.sum_mem fun idx _ => S.smul_mem _ (basis.mem idx)

theorem projS_eq_self (basis : HSBasis S) (hR : R ∈ S) : projS basis R = R := basis.expand R hR

theorem evalOp_of_mem (basis : HSBasis S) (hR : R ∈ S) (x : V) : evalOp basis x R = R x := by
  rw [evalOp, projS_eq_self basis hR]

theorem hsInner_projS (basis : HSBasis S) (R : V →ₗ[ℝ] V) (idx : Fin (finrank ℝ S)) :
    hsInner (basis.vec idx) (projS basis R) = hsInner (basis.vec idx) R := by
  simp [projS, hsInner_sum_right, hsInner_smul_right, basis.orth]

theorem hsInner_linear_combination (basis : HSBasis S) (coeff : Fin (finrank ℝ S) → ℝ) :
    hsNormSq (∑ idx, coeff idx • basis.vec idx) = ∑ idx, coeff idx ^ 2 := by
  rw [hsNormSq, hsInner_sum_left]
  apply Finset.sum_congr rfl
  intro idx _
  simp [hsInner_smul_left, hsInner_sum_right, hsInner_smul_right, basis.orth, pow_two]

theorem hsNormSq_projS (basis : HSBasis S) (R : V →ₗ[ℝ] V) :
    hsNormSq (projS basis R) = ∑ idx, hsInner (basis.vec idx) R ^ 2 :=
  hsInner_linear_combination basis _

def projSLinear (basis : HSBasis S) : (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) where
  toFun := projS basis
  map_add' A B := by simp only [projS, hsInner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' a A := by simp only [projS, hsInner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply]

def evalOpLinear (basis : HSBasis S) (x : V) : (V →ₗ[ℝ] V) →ₗ[ℝ] V :=
  (LinearMap.applyₗ (R := ℝ) (M₂ := V) x).comp (projSLinear basis)

theorem evalOpLinear_apply (basis : HSBasis S) (x : V) (R : V →ₗ[ℝ] V) :
    evalOpLinear basis x R = evalOp basis x R := rfl

theorem projS_orthogonal (basis : HSBasis S) (A : V →ₗ[ℝ] V) (hR : R ∈ S) :
    hsInner R (projS basis A) = hsInner R A := by
  rw [← basis.expand R hR, hsInner_sum_left, hsInner_sum_left]
  exact Finset.sum_congr rfl fun idx _ => by rw [hsInner_smul_left, hsInner_smul_left, hsInner_projS]

theorem projS_contract (basis : HSBasis S) (R : V →ₗ[ℝ] V) : hsNorm (projS basis R) ≤ hsNorm R := by
  rcases (hsNorm_nonneg (projS basis R)).eq_or_lt with he | hp
  · rw [← he]; exact hsNorm_nonneg _
  apply le_of_mul_le_mul_left _ hp
  rw [← pow_two, hsNorm_sq, hsNormSq, projS_orthogonal basis R (projS_mem basis R)]
  exact (le_abs_self _).trans (hsInner_le _ _)

theorem evalOp_bound (basis : HSBasis S) (x : V) (R : V →ₗ[ℝ] V) :
    ‖evalOp basis x R‖ ≤ hsNorm R * ‖x‖ :=
  (hsNorm_apply_le (projS basis R) x).trans (mul_le_mul_of_nonneg_right (projS_contract basis R) (norm_nonneg _))

theorem normalize_supported (hR : R ∈ S) (hs : isSupportedOn Y R) (hne : R ≠ 0) :
    ∃ Q ∈ S, isSupportedOn Y Q ∧ hsNorm Q = 1 := by
  refine ⟨(hsNorm R)⁻¹ • R, S.smul_mem _ hR, ⟨hs.1.smul (by simp),
    fun x => Y.smul_mem _ (hs.2 x)⟩, ?_⟩
  have hp : 0 < hsNorm R := lt_of_le_of_ne (hsNorm_nonneg R) (Ne.symm (mt hsNorm_eq_zero.mp hne))
  rw [hsNorm_smul, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

def hsPairs (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) : ℝ :=
  ∑ i ∈ J, ∑ j ∈ J, w i * w j * hsInner (R i) (R j) ^ 2

def hsCovariance (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) :
    (V →ₗ[ℝ] V) →ₗ[ℝ] (V →ₗ[ℝ] V) := ∑ i ∈ J, w i • rankOne (R i) (R i)

theorem hsCovariance_form (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) (D : V →ₗ[ℝ] V) :
    hsInner (hsCovariance w J R D) D = ∑ i ∈ J, w i * hsInner (R i) D ^ 2 := by
  rw [hsCovariance, LinearMap.sum_apply, hsInner_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply, hsInner_smul_left, rankOne_apply]
  change w i * hsInner (hsInner (R i) D • R i) D = _
  rw [hsInner_smul_left, pow_two]

theorem hsPairs_eq (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) :
    hsPairs w J R = hsNormSq (hsCovariance w J R) := by
  rw [hsPairs, hsNormSq, hsCovariance, hsInner_sum_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [hsInner_smul_left, hsInner_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [hsInner_smul_right, hsInner_rankOne, rankOne_apply, real_inner_smul_left]
  change _ = w i * (w j * (hsInner (R i) (R j) * hsInner (R i) (R j)))
  ring

theorem hsPairs_nonneg (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) : 0 ≤ hsPairs w J R := by
  rw [hsPairs_eq]
  exact hsNormSq_nonneg _

theorem hsCovariance_le (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) (D : V →ₗ[ℝ] V) :
    ∑ i ∈ J, w i * hsInner (R i) D ^ 2 ≤ Real.sqrt (hsPairs w J R) * hsNormSq D := by
  rw [← hsCovariance_form, hsPairs_eq, ← hsNorm_sq D]
  let cov := hsCovariance w J R
  calc
    _ ≤ hsNorm (cov D) * hsNorm D := (le_abs_self _).trans (hsInner_le _ _)
    _ ≤ hsNorm cov * hsNorm D * hsNorm D := mul_le_mul_of_nonneg_right (hsNorm_apply_le cov D) (hsNorm_nonneg _)
    _ = _ := by rw [mul_assoc, ← pow_two]; rfl

theorem pairs_lower_of_trace (basis : HSBasis S) (w : I → ℝ) (J : Finset I)
    (R : I → V →ₗ[ℝ] V) (hmem : ∀ i ∈ J, R i ∈ S) (hunit : ∀ i ∈ J, hsNorm (R i) = 1)
    {dim : ℝ} (hd : 0 < dim) (hsize : (finrank ℝ S : ℝ) ≤ dim) :
    (∑ i ∈ J, w i) ^ 2 / dim ≤ hsPairs w J R := by
  let proj := ∑ idx, rankOne (basis.vec idx) (basis.vec idx)
  have hproj : ∀ D ∈ S, proj D = D := by
    intro D hm
    unfold proj
    rw [LinearMap.sum_apply]
    exact basis.expand D hm
  have hnorm : hsNormSq proj = (finrank ℝ S : ℝ) := by
    rw [hsNormSq]
    conv => lhs; rhs; unfold proj
    rw [hsInner_sum_right]
    calc
      _ = ∑ _idx : Fin (finrank ℝ S), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro idx _
        rw [hsInner_rankOne, hproj _ (basis.mem idx)]
        exact basis.unit idx
      _ = _ := by simp
  have htrace : hsInner (hsCovariance w J R) proj = ∑ i ∈ J, w i := by
    rw [hsCovariance, hsInner_sum_left]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsInner_smul_left, hsInner_comm, hsInner_rankOne, hproj _ (hmem i hi)]
    change w i * hsNormSq (R i) = w i
    rw [← hsNorm_sq, hunit i hi, one_pow, mul_one]
  rw [div_le_iff₀ hd, ← htrace, hsPairs_eq]
  have hb := pow_le_pow_left₀ (abs_nonneg _) (hsInner_le (hsCovariance w J R) proj) 2
  rw [sq_abs, mul_pow, hsNorm_sq, hsNorm_sq, hnorm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hsize (hsNormSq_nonneg _))

end HSGeometry

variable {S : Submodule ℝ (V →ₗ[ℝ] V)} {Y : Submodule ℝ V} {R : V →ₗ[ℝ] V}
variable {w : I → ℝ} {J : Finset I} {C A₁ m M₁ K₁ b u : ℝ}

def evalRow (basis : HSBasis S) (x y : V) := ∑ idx, ⟪y, basis.vec idx x⟫ • basis.vec idx

theorem evalRow_inner (basis : HSBasis S) (x y : V) (R : V →ₗ[ℝ] V) :
    hsInner R (evalRow basis x y) = ⟪y, evalOp basis x R⟫ := by
  rw [evalRow, hsInner_sum_right, evalOp, projS, LinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro idx _
  rw [LinearMap.smul_apply, real_inner_smul_right, hsInner_smul_right, hsInner_comm, mul_comm]

theorem evalRow_cost (basis : HSBasis S) (x : V) [Fintype ι] (onb : OrthonormalBasis ι ℝ V) :
    ∑ idx, hsNormSq (evalRow basis x (onb idx)) = evalOpHsNormSq basis x := by
  simp only [evalRow, hsInner_linear_combination]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => onb.sum_sq_inner_right _)

theorem evalOpHsNormSq_basis (basis : HSBasis S) (x : V) [Fintype ι] (ops : ι → V →ₗ[ℝ] V)
    (hparseval : ∀ D, ∑ idx, hsInner (ops idx) D ^ 2 = hsNormSq D) :
    ∑ idx, ‖evalOp basis x (ops idx)‖ ^ 2 = evalOpHsNormSq basis x := by
  let onb := stdOrthonormalBasis ℝ V
  simp_rw [← onb.sum_sq_inner_right]
  rw [Finset.sum_comm, ← evalRow_cost basis x onb]
  apply Finset.sum_congr rfl
  intro row _
  simpa only [evalRow_inner] using hparseval (evalRow basis x (onb row))

theorem eval_le_sqrt_pairs (basis : HSBasis S) (x : V) (w : I → ℝ) (J : Finset I)
    (R : I → V →ₗ[ℝ] V) :
    ∑ i ∈ J, w i * ‖evalOp basis x (R i)‖ ^ 2 ≤ evalOpHsNormSq basis x * Real.sqrt (hsPairs w J R) := by
  let onb := stdOrthonormalBasis ℝ V
  simp_rw [← onb.sum_sq_inner_right, Finset.mul_sum]
  rw [Finset.sum_comm, ← evalRow_cost basis x onb, mul_comm (∑ _, _) _, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro idx _
  simpa only [evalRow_inner] using hsCovariance_le w J R (evalRow basis x (onb idx))

theorem trace_eval_le_sqrt_pairs (basis : HSBasis S) (xs : Fin ℓ → V)
    (ht : ∀ idx, evalOpHsNormSq basis (xs idx) ≤ C) (w : I → ℝ) (J : Finset I) (R : I → V →ₗ[ℝ] V) :
    ∑ i ∈ J, w i * ∑ idx, ‖evalOp basis (xs idx) (R i)‖ ^ 2 ≤
      (ℓ : ℝ) * C * Real.sqrt (hsPairs w J R) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _idx : Fin ℓ, C * Real.sqrt (hsPairs w J R) := by
      apply Finset.sum_le_sum
      intro idx _
      exact (eval_le_sqrt_pairs basis (xs idx) w J R).trans
        (mul_le_mul_of_nonneg_right (ht idx) (Real.sqrt_nonneg _))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

def planeTestCost (basis : HSBasis S) (Y : Submodule ℝ V) : ℝ :=
  ∑ idx, ∑ row, ‖Y.starProjection ((basis.vec idx).adjoint (stdOrthonormalBasis ℝ V row))‖ ^ 2

theorem projection_parseval [Fintype ι] (onb : OrthonormalBasis ι ℝ Y) (x : V) :
    ‖Y.starProjection x‖ ^ 2 = ∑ idx, ⟪(onb idx : V), x⟫ ^ 2 := by
  change ‖Y.orthogonalProjectionOnto x‖ ^ 2 = _
  rw [← onb.sum_sq_inner_right]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]

theorem planeTestCost_basis (basis : HSBasis S) [Fintype ι] (onb : OrthonormalBasis ι ℝ Y) :
    planeTestCost basis Y = ∑ col, evalOpHsNormSq basis (onb col) := by
  unfold planeTestCost evalOpHsNormSq
  conv => rhs; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro idx _
  simp only [projection_parseval onb, LinearMap.adjoint_inner_right]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => (stdOrthonormalBasis ℝ V).sum_sq_inner_left _)

theorem planeTestCost_nonneg (basis : HSBasis S) (Y : Submodule ℝ V) : 0 ≤ planeTestCost basis Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem evalOpHsNormSq_le (basis : HSBasis S) {x : V} (hx : x ∈ Y) (hn : ‖x‖ ≤ 1) :
    evalOpHsNormSq basis x ≤ planeTestCost basis Y := by
  apply Finset.sum_le_sum
  intro idx _
  rw [← (stdOrthonormalBasis ℝ V).sum_sq_inner_left]
  apply Finset.sum_le_sum
  intro row _
  let z := (basis.vec idx).adjoint (stdOrthonormalBasis ℝ V row)
  have he : ⟪x, z⟫ = ⟪x, Y.starProjection z⟫ := by
    rw [← Y.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hx]
  rw [← LinearMap.adjoint_inner_right, he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hn)) 2

theorem isTest_of_cost (basis : HSBasis S) (hc : planeTestCost basis Y ≤ C) {x : V}
    (hx : x ∈ Y) (hn : ‖x‖ ≤ 1) : isTest basis C x := ⟨hn, (evalOpHsNormSq_le basis hx hn).trans hc⟩

def FrameBound (w : I → ℝ) (J : Finset I) (planes : I → Submodule ℝ V) (factor : ℝ) : Prop :=
  ∀ x : V, ∑ i ∈ J, w i * ‖(planes i).starProjection x‖ ^ 2 ≤ factor * ‖x‖ ^ 2

variable {planes : I → Submodule ℝ V}

theorem FrameBound.mono {factor : ℝ} (hf : FrameBound w J planes factor)
    (hw : ∀ i ∈ J, 0 ≤ w i) {J' : Finset I} (hsub : J' ⊆ J) : FrameBound w J' planes factor := by
  intro x
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
    mul_nonneg (hw i hi) (sq_nonneg _)) (hf x)

theorem weighted_cost_bound (basis : HSBasis S) (ha : 0 < A₁) (hm : 0 < m)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m)) :
    ∑ i ∈ J, w i * planeTestCost basis (planes i) ≤ A₁ ^ 2 := by
  unfold planeTestCost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _idx : Fin (finrank ℝ S), A₁ / m := by
      apply Finset.sum_le_sum
      intro idx _
      rw [Finset.sum_comm]
      apply (Finset.sum_le_sum (fun row _ => hf ((basis.vec idx).adjoint (stdOrthonormalBasis ℝ V row)))).trans
      rw [← Finset.mul_sum, ← hsNormSq_basis, hsNormSq_adjoint, basis.unit, mul_one]
    _ = (finrank ℝ S : ℝ) * (A₁ / m) := by simp
    _ ≤ A₁ * m * (A₁ / m) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = A₁ ^ 2 := by field_simp

def retained (basis : HSBasis S) (planes : I → Submodule ℝ V) (J : Finset I) (C : ℝ) :=
  J.filter (fun i => planeTestCost basis (planes i) ≤ C)

theorem trim_cost (basis : HSBasis S) (hw : ∀ i ∈ J, 0 ≤ w i) (ha : 0 < A₁) (hm : 0 < m)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m)) :
    ∑ i ∈ J.filter (fun i => 8 * A₁ ^ 2 < planeTestCost basis (planes i)), w i < 1 / 8 := by
  let cost := fun i => planeTestCost basis (planes i)
  let bad := J.filter (fun i => 8 * A₁ ^ 2 < cost i)
  have hs : bad ⊆ J := Finset.filter_subset _ _
  have hb : ∑ i ∈ bad, w i * cost i ≤ A₁ ^ 2 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => mul_nonneg (hw i hi)
      (planeTestCost_nonneg basis (planes i)))).trans (weighted_cost_bound basis ha hm hd hf)
  change ∑ i ∈ bad, w i < 1 / 8
  by_contra! hlarge
  obtain ⟨idx, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ bad, w i ≠ 0 by linarith)
  have hlt : ∑ i ∈ bad, w i * (8 * A₁ ^ 2) < ∑ i ∈ bad, w i * cost i := by
    apply Finset.sum_lt_sum
    · intro i hmem
      exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hmem).2.le (hw i (hs hmem))
    · exact ⟨idx, hi, mul_lt_mul_of_pos_left (Finset.mem_filter.mp hi).2 (lt_of_le_of_ne (hw idx (hs hi)) hne.symm)⟩
  rw [← Finset.sum_mul] at hlt
  nlinarith [mul_le_mul_of_nonneg_right hlarge (sq_nonneg A₁)]

theorem retained_weight (basis : HSBasis S) (hw : ∀ i ∈ J, 0 ≤ w i) (ha : 0 < A₁) (hm : 0 < m)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m)) :
    (∑ i ∈ J, w i) - 1 / 8 ≤ ∑ i ∈ retained basis planes J (8 * A₁ ^ 2), w i := by
  have hb := trim_cost basis hw ha hm hd hf
  have he := Finset.sum_filter_add_sum_filter_not J (fun i => 8 * A₁ ^ 2 < planeTestCost basis (planes i)) w
  simp only [not_lt] at he
  unfold retained
  linarith

theorem trim_tests (basis : HSBasis S) (hw : ∀ i ∈ J, 0 ≤ w i) (ha : 0 < A₁) (hm : 0 < m)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m))
    (hwgt : 7 / 8 ≤ ∑ i ∈ J, w i) :
    ∃ keep ⊆ J, 3 / 4 ≤ ∑ i ∈ keep, w i ∧
      ∀ i ∈ keep, ∀ x ∈ planes i, ‖x‖ ≤ 1 → isTest basis (8 * A₁ ^ 2) x := by
  refine ⟨retained basis planes J (8 * A₁ ^ 2), Finset.filter_subset _ _, ?_, ?_⟩
  · exact le_trans (by linarith) (retained_weight basis hw ha hm hd hf)
  · intro i hi x hx hn
    exact isTest_of_cost basis (Finset.mem_filter.mp hi).2 hx hn

theorem pivot_row_le (basis : HSBasis S) {Y : Submodule ℝ V} {D : V →ₗ[ℝ] V}
    (hs : isSupportedOn Y D) (hp : finrank ℝ Y ≤ p) (hn : hsNorm D ≤ M₁)
    (ht : ∀ x ∈ Y, ‖x‖ ≤ 1 → isTest basis C x)
    (Q : I → V →ₗ[ℝ] V) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hub : ∀ x, isTest basis C x → ∑ i ∈ J, w i * ⟪Q i x, x⟫ ^ 2 ≤ u) :
    ∑ i ∈ J, w i * hsInner D (Q i) ^ 2 ≤ (p : ℝ) * M₁ ^ 2 * u := by
  obtain ⟨k, hk, onb, μ, _, _, hnorm, hpair⟩ := supported_spectral hs hp
  have hu : 0 ≤ u := by simpa using hub 0 (ht 0 Y.zero_mem (by simp))
  have hmu : ∑ idx, μ idx ^ 2 ≤ M₁ ^ 2 := by
    rw [← hnorm, ← hsNorm_sq]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) hn 2
  have hrow : ∀ i, hsInner D (Q i) ^ 2 ≤ M₁ ^ 2 * ∑ idx, ⟪Q i (onb idx), (onb idx : V)⟫ ^ 2 := by
    intro i
    rw [hpair]
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ μ (fun idx => ⟪Q i (onb idx), (onb idx : V)⟫)).trans
      (mul_le_mul_of_nonneg_right hmu (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ i ∈ J, w i * (M₁ ^ 2 * ∑ idx, ⟪Q i (onb idx), (onb idx : V)⟫ ^ 2) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrow i) (hw i hi)
    _ = M₁ ^ 2 * ∑ idx, ∑ i ∈ J, w i * ⟪Q i (onb idx), (onb idx : V)⟫ ^ 2 := by
      simp_rw [mul_left_comm (w _) (M₁ ^ 2), ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ M₁ ^ 2 * ∑ _idx : Fin k, u := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro idx _
      exact hub (onb idx) (ht _ (onb idx).property (onb.orthonormal.1 idx).le)
    _ = k * (M₁ : ℝ) ^ 2 * u := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ _ := by gcongr

theorem pivot_pairs_le (basis : HSBasis S) (R : I → V →ₗ[ℝ] V) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hs : ∀ i ∈ J, isSupportedOn (planes i) (R i)) (hp : ∀ i ∈ J, finrank ℝ (planes i) ≤ p)
    (hn : ∀ i ∈ J, hsNorm (R i) ≤ M₁)
    (ht : ∀ i ∈ J, ∀ x ∈ planes i, ‖x‖ ≤ 1 → isTest basis C x)
    (hub : ∀ x, isTest basis C x → ∑ i ∈ J, w i * ⟪R i x, x⟫ ^ 2 ≤ u) :
    hsPairs w J R ≤ (∑ i ∈ J, w i) * (p : ℝ) * M₁ ^ 2 * u := by
  rw [hsPairs, mul_assoc _ _ u, mul_assoc (∑ i ∈ J, w i), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  simp only [mul_assoc, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  simpa only [mul_assoc] using pivot_row_le basis (hs i hi) (hp i hi) (hn i hi) (ht i hi) R hw hub

theorem exists_pivot (basis : HSBasis S) (R : I → V →ₗ[ℝ] V) (hw : ∀ i ∈ J, 0 ≤ w i)
    (hs : ∀ i ∈ J, isSupportedOn (planes i) (R i)) (hp : ∀ i ∈ J, finrank ℝ (planes i) ≤ p)
    (hn : ∀ i ∈ J, hsNorm (R i) ≤ M₁)
    (ht : ∀ i ∈ J, ∀ x ∈ planes i, ‖x‖ ≤ 1 → isTest basis C x)
    (hbig : (∑ i ∈ J, w i) * (p : ℝ) * M₁ ^ 2 * u < hsPairs w J R) :
    ∃ x, isTest basis C x ∧ u < ∑ i ∈ J, w i * ⟪R i x, x⟫ ^ 2 := by
  by_contra! hsmall
  exact hbig.not_ge (pivot_pairs_le basis R hw hs hp hn ht hsmall)

omit [FiniteDimensional ℝ V] in
theorem quadratic_le_norm (R : V →ₗ[ℝ] V) {x : V} (hx : ‖x‖ ≤ 1) : |⟪R x, x⟫| ≤ ‖R x‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)

theorem quadratic_le_hsNorm (R : V →ₗ[ℝ] V) {x : V} (hx : ‖x‖ ≤ 1) : |⟪R x, x⟫| ≤ hsNorm R :=
  (quadratic_le_norm R hx).trans ((hsNorm_apply_le R x).trans (mul_le_of_le_one_right (hsNorm_nonneg R) hx))

theorem pivot_mass_bound (z : I → ℝ) (hw : ∀ i ∈ J, 0 ≤ w i) (hb : 0 ≤ b)
    (hz : ∀ i ∈ J, |z i| ≤ 1) :
    ∑ i ∈ J, w i * z i ^ 2 ≤ (∑ i ∈ J.filter (fun i => b ≤ |z i|), w i) + b * ∑ i ∈ J, w i * |z i| := by
  rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← sq_abs, mul_left_comm b]
  split
  · have hh := pow_le_pow_left₀ (abs_nonneg _) (hz i hi) 2
    rw [one_pow] at hh
    exact (mul_le_of_le_one_right (hw i hi) hh).trans (le_add_of_nonneg_right
      (mul_nonneg (hw i hi) (mul_nonneg hb (abs_nonneg _))))
  · rename_i hlt
    rw [zero_add, pow_two]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_of_not_ge hlt) (abs_nonneg _)) (hw i hi)

def firstU (A₁ : ℝ) (p : ℕ) := 1 / (8 * A₁ * (p : ℝ))

def firstB (A₁ : ℝ) (p : ℕ) := firstU A₁ p / (2 * A₁)

theorem exists_first_pivot (basis : HSBasis S) (Q : I → V →ₗ[ℝ] V)
    (hw : ∀ i ∈ J, 0 ≤ w i) (hwgt : 1 / 4 ≤ ∑ i ∈ J, w i) (ha : 0 < A₁) (hm : 0 < m) (hp : 1 ≤ p)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m))
    (hmem : ∀ i ∈ J, Q i ∈ S) (hunit : ∀ i ∈ J, hsNorm (Q i) = 1)
    (hs : ∀ i ∈ J, isSupportedOn (planes i) (Q i)) (hr : ∀ i ∈ J, finrank ℝ (planes i) ≤ p)
    (ht : ∀ i ∈ J, ∀ x ∈ planes i, ‖x‖ ≤ 1 → isTest basis C x) :
    ∃ x, isTest basis C x ∧ firstU A₁ p / (2 * m) ≤
      ∑ i ∈ J.filter (fun i => firstB A₁ p ≤ |⟪Q i x, x⟫|), w i ∧
      ∀ i ∈ J.filter (fun i => firstB A₁ p ≤ |⟪Q i x, x⟫|), firstB A₁ p ≤ ‖Q i x‖ := by
  have hbig : (∑ i ∈ J, w i) * (p : ℝ) * (1 : ℝ) ^ 2 * (firstU A₁ p / m) < hsPairs w J Q := by
    apply lt_of_lt_of_le _ (pairs_lower_of_trace basis w J Q hmem hunit (by positivity) hd)
    have hp' : (0 : ℝ) < p := by positivity
    unfold firstU
    field_simp
    nlinarith
  obtain ⟨x, hx, henergy⟩ := exists_pivot basis Q hw hs hr (fun i hi => (hunit i hi).le) ht hbig
  have hsum : ∑ i ∈ J, w i * |⟪Q i x, x⟫| ≤ A₁ / m := by
    calc
      _ ≤ ∑ i ∈ J, w i * ‖(planes i).starProjection x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply mul_le_mul_of_nonneg_left _ (hw i hi)
        simpa only [hunit i hi, one_mul] using (hs i hi).quadratic x
      _ ≤ _ := (hf x).trans (mul_le_of_le_one_right (by positivity)
        (by simpa using pow_le_pow_left₀ (norm_nonneg _) hx.1 2))
  have hb : 0 ≤ firstB A₁ p := by unfold firstB firstU; positivity
  have hmass := pivot_mass_bound (fun i => ⟪Q i x, x⟫) hw hb (fun i hi =>
    (quadratic_le_hsNorm _ hx.1).trans_eq (hunit i hi))
  have hrest := mul_le_mul_of_nonneg_left hsum hb
  rw [show firstB A₁ p * (A₁ / m) = firstU A₁ p / (2 * m) by unfold firstB; field_simp] at hrest
  refine ⟨x, hx, ?_, ?_⟩
  · have heq : firstU A₁ p / m = 2 * (firstU A₁ p / (2 * m)) := by ring
    linarith
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.trans (quadratic_le_norm _ hx.1)

theorem first_pivot_of_frame (basis : HSBasis S) (Q : I → V →ₗ[ℝ] V)
    (hw : ∀ i ∈ J, 0 ≤ w i) (hwgt : 1 / 2 ≤ ∑ i ∈ J, w i) (ha : 0 < A₁) (hm : 0 < m) (hp : 1 ≤ p)
    (hd : (finrank ℝ S : ℝ) ≤ A₁ * m) (hf : FrameBound w J planes (A₁ / m))
    (hmem : ∀ i ∈ J, Q i ∈ S) (hunit : ∀ i ∈ J, hsNorm (Q i) = 1)
    (hs : ∀ i ∈ J, isSupportedOn (planes i) (Q i)) (hr : ∀ i ∈ J, finrank ℝ (planes i) ≤ p) :
    ∃ x, isTest basis (8 * A₁ ^ 2) x ∧ firstU A₁ p / (2 * m) ≤
      ∑ i ∈ J.filter (fun i => firstB A₁ p ≤ |⟪Q i x, x⟫|), w i ∧
      ∀ i ∈ J.filter (fun i => firstB A₁ p ≤ |⟪Q i x, x⟫|), firstB A₁ p ≤ ‖Q i x‖ := by
  let keep := retained basis planes J (8 * A₁ ^ 2)
  have hsub : keep ⊆ J := Finset.filter_subset _ _
  have hw' : 1 / 4 ≤ ∑ i ∈ keep, w i := le_trans (by linarith) (retained_weight basis hw ha hm hd hf)
  have ht : ∀ i ∈ keep, ∀ x ∈ planes i, ‖x‖ ≤ 1 → isTest basis (8 * A₁ ^ 2) x :=
    fun _ hi _ hx hn => isTest_of_cost basis (Finset.mem_filter.mp hi).2 hx hn
  obtain ⟨x, hx, hmss, _⟩ := exists_first_pivot basis Q (fun i hi => hw i (hsub hi)) hw' ha hm hp hd
    (hf.mono hw hsub) (fun i hi => hmem i (hsub hi)) (fun i hi => hunit i (hsub hi))
    (fun i hi => hs i (hsub hi)) (fun i hi => hr i (hsub hi)) ht
  refine ⟨x, hx, hmss.trans ?_, fun i hi => (Finset.mem_filter.mp hi).2.trans (quadratic_le_norm _ hx.1)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
    (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)

def pivotUpdate (R : V →ₗ[ℝ] V) (x : V) := R - ⟪R x, x⟫⁻¹ • rankOne (R x) (R x)

omit [FiniteDimensional ℝ V] in
theorem pivotUpdate_range (R : V →ₗ[ℝ] V) (x : V) (hs : R.IsSymmetric) (hne : ⟪R x, x⟫ ≠ 0) :
    LinearMap.range (pivotUpdate R x) ≤ LinearMap.range R ⊓ (Submodule.span ℝ {x})ᗮ := by
  rintro _ ⟨y, rfl⟩
  rw [pivotUpdate, LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply]
  constructor
  · exact (LinearMap.range R).sub_mem ⟨y, rfl⟩ ((LinearMap.range R).smul_mem _
      ((LinearMap.range R).smul_mem _ ⟨x, rfl⟩))
  · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    rw [inner_sub_left,
      real_inner_smul_left, real_inner_smul_left, hs y x, real_inner_comm (R x) y]
    field_simp
    ring

theorem pivotUpdate_supported (hs : isSupportedOn Y R) (x : V) : isSupportedOn Y (pivotUpdate R x) := by
  refine ⟨hs.1.sub ((rankOne_symmetric _).smul (by simp)), ?_⟩
  intro y
  rw [pivotUpdate, LinearMap.sub_apply, LinearMap.smul_apply, rankOne_apply]
  exact Y.sub_mem (hs.2 y) (Y.smul_mem _ (Y.smul_mem _ (hs.2 x)))

omit [FiniteDimensional ℝ V] in
theorem pivotUpdate_strict (R : V →ₗ[ℝ] V) (x : V) (hs : R.IsSymmetric) (hne : ⟪R x, x⟫ ≠ 0) :
    LinearMap.range (pivotUpdate R x) < LinearMap.range R := by
  have hle := pivotUpdate_range R x hs hne
  refine lt_of_le_not_ge (hle.trans inf_le_left) ?_
  intro hrev
  have hx : R x ∈ LinearMap.range R := ⟨x, rfl⟩
  exact hne (Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle (hrev hx)).2)

theorem pivotUpdate_rank (R : V →ₗ[ℝ] V) (x : V) (hs : R.IsSymmetric) (hne : ⟪R x, x⟫ ≠ 0)
    (hr : finrank ℝ (LinearMap.range R) ≤ n) : finrank ℝ (LinearMap.range (pivotUpdate R x)) ≤ n - 1 := by
  have hlt := Submodule.finrank_lt_finrank_of_lt (pivotUpdate_strict R x hs hne)
  omega

theorem pivotUpdate_norm (R : V →ₗ[ℝ] V) {x : V} (hx : ‖x‖ ≤ 1) (hb : 0 < b)
    (hp : b ≤ |⟪R x, x⟫|) (hn : hsNorm R ≤ M₁) : hsNorm (pivotUpdate R x) ≤ M₁ + M₁ ^ 2 / b := by
  have hvec : ‖R x‖ ≤ M₁ := (hsNorm_apply_le _ _).trans ((mul_le_of_le_one_right (hsNorm_nonneg R) hx).trans hn)
  apply (hsNorm_sub_le _ _).trans
  apply add_le_add hn
  rw [hsNorm_smul, abs_inv, hsNorm_rankOne, ← pow_two, ← div_eq_inv_mul]
  exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hvec 2) hb hp

namespace PivotTable

def synth (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ) : V →ₗ[ℝ] V :=
  ∑ j, ∑ k, B j k • rankOne (Z j) (Z k)

def pad (B : Fin ℓ → Fin ℓ → ℝ) : Fin (ℓ + 1) → Fin (ℓ + 1) → ℝ :=
  Fin.snoc (fun j => Fin.snoc (B j) 0) (fun _ => 0)

def coords (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ) (x : V) : Fin (ℓ + 1) → ℝ :=
  Fin.snoc (fun j => -(∑ k, B j k * ⟪Z k, x⟫)) 1

def extend (B : Fin ℓ → Fin ℓ → ℝ) (a : Fin (ℓ + 1) → ℝ) (pivot : ℝ) :
    Fin (ℓ + 1) → Fin (ℓ + 1) → ℝ := fun j k => pad B j k + pivot⁻¹ * (a j * a k)

variable {Z : Fin ℓ → V} {B : Fin ℓ → Fin ℓ → ℝ} {a : Fin (ℓ + 1) → ℝ} {pivot : ℝ}

theorem pad_symm (hs : ∀ j k, B j k = B k j) (j k : Fin (ℓ + 1)) : pad B j k = pad B k j := by
  induction j using Fin.lastCases <;> induction k using Fin.lastCases <;> simp [pad, hs]

theorem extend_symm (hs : ∀ j k, B j k = B k j) (j k : Fin (ℓ + 1)) :
    extend B a pivot j k = extend B a pivot k j := by
  rw [extend, extend, pad_symm hs j k, mul_comm (a j)]

theorem pad_bound (hk : 0 ≤ K₁) (hB : ∀ j k, |B j k| ≤ K₁) (j k : Fin (ℓ + 1)) :
    |pad B j k| ≤ K₁ := by
  induction j using Fin.lastCases <;> induction k using Fin.lastCases <;> simp [pad, hk, hB]

omit [FiniteDimensional ℝ V] in
theorem coords_bound (hk : 0 ≤ K₁) (hB : ∀ j k, |B j k| ≤ K₁) (hZ : ∀ j, ‖Z j‖ ≤ 1)
    {x : V} (hx : ‖x‖ ≤ 1) (j : Fin (ℓ + 1)) : |coords Z B x j| ≤ 1 + (ℓ : ℝ) * K₁ := by
  induction j using Fin.lastCases with
  | last => simp [coords, mul_nonneg (Nat.cast_nonneg ℓ) hk]
  | cast j =>
    rw [coords, Fin.snoc_castSucc, abs_neg]
    calc
      _ ≤ ∑ k, |B j k * ⟪Z k, x⟫| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin ℓ, K₁ := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        have hinner := (abs_real_inner_le_norm (Z k) x).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hx).trans (hZ k))
        exact (mul_le_of_le_one_right (abs_nonneg _) hinner).trans (hB j k)
      _ ≤ _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith

theorem extend_bound (hk : 0 ≤ K₁) (hB : ∀ j k, |B j k| ≤ K₁)
    (hc : ∀ j, |a j| ≤ 1 + (ℓ : ℝ) * K₁) (hb : 0 < b) (hp : b ≤ |pivot|) (j k : Fin (ℓ + 1)) :
    |extend B a pivot j k| ≤ K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b := by
  apply (abs_add_le _ _).trans
  apply add_le_add (pad_bound hk hB j k)
  rw [abs_mul, abs_inv, abs_mul, ← div_eq_inv_mul]
  refine div_le_div₀ (sq_nonneg _) ?_ hb hp
  rw [pow_two]
  exact mul_le_mul (hc j) (hc k) (abs_nonneg _) (by positivity)

omit [FiniteDimensional ℝ V] in
theorem synth_pad (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ) (z : V) :
    synth (Fin.snoc Z z) (pad B) = synth Z B := by
  unfold synth
  rw [Fin.sum_univ_castSucc]
  simp only [pad, Fin.snoc_last, Fin.snoc_castSucc, zero_smul, Finset.sum_const_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_castSucc]
  simp

omit [FiniteDimensional ℝ V] in
theorem coords_sum (Q : V →ₗ[ℝ] V) (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ) (x : V) :
    ∑ j, coords Z B x j • (Fin.snoc Z (Q x) j) = (Q - synth Z B) x := by
  rw [Fin.sum_univ_castSucc, LinearMap.sub_apply]
  simp only [coords, Fin.snoc_castSucc, Fin.snoc_last, one_smul, neg_smul, Finset.sum_neg_distrib,
    synth, LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply, Finset.sum_smul, mul_smul]
  abel

omit [FiniteDimensional ℝ V] in
theorem rankOne_sum (Z : Fin ℓ → V) (a : Fin ℓ → ℝ) :
    rankOne (∑ j, a j • Z j) (∑ k, a k • Z k) = ∑ j, ∑ k, (a j * a k) • rankOne (Z j) (Z k) := by
  apply LinearMap.ext
  intro x
  rw [rankOne_apply, sum_inner, Finset.smul_sum, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_smul, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_smul_left, LinearMap.smul_apply, rankOne_apply, smul_smul, smul_smul]
  congr 1
  ring

omit [FiniteDimensional ℝ V] in
theorem synth_extend (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ) (z : V) (a : Fin (ℓ + 1) → ℝ) (pivot : ℝ) :
    synth (Fin.snoc Z z) (extend B a pivot) = synth Z B +
      pivot⁻¹ • rankOne (∑ j, a j • (Fin.snoc Z z j)) (∑ j, a j • (Fin.snoc Z z j)) := by
  rw [← synth_pad Z B z, rankOne_sum]
  simp only [synth, extend, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

omit [FiniteDimensional ℝ V] in
theorem residual_identity (Q R : V →ₗ[ℝ] V) (Z : Fin ℓ → V) (B : Fin ℓ → Fin ℓ → ℝ)
    (x : V) (he : R = Q - synth Z B) :
    pivotUpdate R x = Q - synth (Fin.snoc Z (Q x)) (extend B (coords Z B x) ⟪R x, x⟫) := by
  rw [synth_extend, coords_sum, ← he, ← sub_sub, ← he, pivotUpdate]

end PivotTable

structure PivotResidual (basis : HSBasis S) (planes : I → Submodule ℝ V) (Q : I → V →ₗ[ℝ] V)
    (J : Finset I) (C b₀ K₁ M₁ : ℝ) (ℓ n : ℕ) where
  len_pos : 0 < ℓ
  K_ge : 1 ≤ K₁
  M_ge : 1 ≤ M₁
  xs : Fin ℓ → V
  Z : I → Fin ℓ → V
  B : I → Fin ℓ → Fin ℓ → ℝ
  R : I → V →ₗ[ℝ] V
  tests : ∀ j, isTest basis C (xs j)
  columns : ∀ i j, Z i j = Q i (xs j)
  first : ∀ i ∈ J, b₀ ≤ ‖Z i ⟨0, len_pos⟩‖
  unit : ∀ i ∈ J, hsNorm (Q i) ≤ 1
  symmetric : ∀ i ∈ J, ∀ j k, B i j k = B i k j
  bounded : ∀ i ∈ J, ∀ j k, |B i j k| ≤ K₁
  residual : ∀ i ∈ J, R i = Q i - PivotTable.synth (Z i) (B i)
  supported : ∀ i ∈ J, isSupportedOn (planes i) (R i)
  norm_le : ∀ i ∈ J, hsNorm (R i) ≤ M₁
  rank_le : ∀ i ∈ J, finrank ℝ (LinearMap.range (R i)) ≤ n

variable {basis : HSBasis S} {Q : I → V →ₗ[ℝ] V} {b₀ : ℝ} {J' : Finset I}

def PivotResidual.initial {x₀ : V} (ht : isTest basis C x₀) (hs : ∀ i ∈ J, isSupportedOn (planes i) (Q i))
    (hp : ∀ i ∈ J, finrank ℝ (planes i) ≤ p) (hq : ∀ i ∈ J, hsNorm (Q i) ≤ 1)
    (hfirst : ∀ i ∈ J, b₀ ≤ ‖Q i x₀‖) : PivotResidual basis planes Q J C b₀ 1 1 1 p where
  len_pos := Nat.one_pos
  K_ge := le_rfl
  M_ge := le_rfl
  xs := fun _ => x₀
  Z := fun i _ => Q i x₀
  B := fun _ _ _ => 0
  R := Q
  tests := fun _ => ht
  columns := fun _ _ => rfl
  first := hfirst
  unit := hq
  symmetric := fun _ _ _ _ => rfl
  bounded := fun _ _ _ _ => by simp
  residual := fun _ _ => by simp [PivotTable.synth]
  supported := hs
  norm_le := hq
  rank_le := fun i hi => (hs i hi).rank_le.trans (hp i hi)

theorem pivotResidual_init {x₀ : V} (ht : isTest basis C x₀) (hs : ∀ i ∈ J, isSupportedOn (planes i) (Q i))
    (hp : ∀ i ∈ J, finrank ℝ (planes i) ≤ p) (hq : ∀ i ∈ J, hsNorm (Q i) ≤ 1)
    (hfirst : ∀ i ∈ J, b₀ ≤ ‖Q i x₀‖) :
    ∃ state : PivotResidual basis planes Q J C b₀ 1 1 1 p,
      state.xs 0 = x₀ ∧ state.R = Q ∧ (∀ i, state.Z i 0 = Q i x₀) ∧ ∀ i, state.B i 0 0 = 0 :=
  ⟨PivotResidual.initial ht hs hp hq hfirst, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

namespace PivotResidual

variable (state : PivotResidual basis planes Q J C b₀ K₁ M₁ ℓ n)

theorem column_norm {i : I} (hi : i ∈ J) (j : Fin ℓ) : ‖state.Z i j‖ ≤ 1 := by
  rw [state.columns]
  apply (hsNorm_apply_le _ _).trans
  exact (mul_le_of_le_one_right (hsNorm_nonneg _) (state.tests j).1).trans (state.unit i hi)

theorem projected_identity {i : I} (hi : i ∈ J) (hQ : Q i ∈ S) (j : Fin ℓ) :
    state.Z i j = evalOp basis (state.xs j) (PivotTable.synth (state.Z i) (state.B i)) +
      evalOp basis (state.xs j) (state.R i) := by
  rw [state.columns, ← evalOp_of_mem basis hQ, ← evalOpLinear_apply, ← evalOpLinear_apply,
    ← evalOpLinear_apply, ← map_add, state.residual i hi, add_sub_cancel]

theorem eval_bound (w : I → ℝ) :
    ∑ i ∈ J, w i * ∑ j, ‖evalOp basis (state.xs j) (state.R i)‖ ^ 2 ≤
      (ℓ : ℝ) * C * Real.sqrt (hsPairs w J state.R) :=
  trace_eval_le_sqrt_pairs basis state.xs (fun j => (state.tests j).2) w J state.R

theorem zero_of_rank (hn : n = 0) {i : I} (hi : i ∈ J) : state.R i = 0 := by
  apply LinearMap.range_eq_bot.mp
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((state.rank_le i hi).trans_eq hn))

def restrictTo (hsub : J' ⊆ J) : PivotResidual basis planes Q J' C b₀ K₁ M₁ ℓ n where
  len_pos := state.len_pos
  K_ge := state.K_ge
  M_ge := state.M_ge
  xs := state.xs
  Z := state.Z
  B := state.B
  R := state.R
  tests := state.tests
  columns := state.columns
  first := fun i hi => state.first i (hsub hi)
  unit := fun i hi => state.unit i (hsub hi)
  symmetric := fun i hi => state.symmetric i (hsub hi)
  bounded := fun i hi => state.bounded i (hsub hi)
  residual := fun i hi => state.residual i (hsub hi)
  supported := fun i hi => state.supported i (hsub hi)
  norm_le := fun i hi => state.norm_le i (hsub hi)
  rank_le := fun i hi => state.rank_le i (hsub hi)

def nextTable (x : V) (i : I) := PivotTable.extend (state.B i)
  (PivotTable.coords (state.Z i) (state.B i) x) ⟪state.R i x, x⟫

theorem nextTable_bound {x : V} (ht : isTest basis C x) (hb : 0 < b) {i : I} (hi : i ∈ J)
    (hp : b ≤ |⟪state.R i x, x⟫|) (j k : Fin (ℓ + 1)) :
    |state.nextTable x i j k| ≤ K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b := by
  have hk := zero_le_one.trans state.K_ge
  exact PivotTable.extend_bound hk (state.bounded i hi)
    (PivotTable.coords_bound hk (state.bounded i hi) (state.column_norm hi) ht.1) hb hp j k

def step {x : V} (ht : isTest basis C x) (hb : 0 < b) (hsub : J' ⊆ J)
    (hp : ∀ i ∈ J', b ≤ |⟪state.R i x, x⟫|) :
    PivotResidual basis planes Q J' C b₀ (K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b)
      (M₁ + M₁ ^ 2 / b) (ℓ + 1) (n - 1) where
  len_pos := Nat.succ_pos ℓ
  K_ge := state.K_ge.trans (le_add_of_nonneg_right (by positivity))
  M_ge := state.M_ge.trans (le_add_of_nonneg_right (by positivity))
  xs := Fin.snoc state.xs x
  Z := fun i => Fin.snoc (state.Z i) (Q i x)
  B := state.nextTable x
  R := fun i => pivotUpdate (state.R i) x
  tests := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa using ht
    | cast j => simpa using state.tests j
  columns := by
    intro i j
    induction j using Fin.lastCases <;> simp [state.columns]
  first := by
    intro i hi
    change b₀ ≤ ‖Fin.snoc (α := fun _ => V) (state.Z i) (Q i x) (Fin.castSucc ⟨0, state.len_pos⟩)‖
    rw [Fin.snoc_castSucc]
    exact state.first i (hsub hi)
  unit := fun i hi => state.unit i (hsub hi)
  symmetric := fun i hi => PivotTable.extend_symm (state.symmetric i (hsub hi))
  bounded := fun i hi => state.nextTable_bound ht hb (hsub hi) (hp i hi)
  residual := fun i hi => PivotTable.residual_identity _ _ _ _ _ (state.residual i (hsub hi))
  supported := fun i hi => pivotUpdate_supported (state.supported i (hsub hi)) x
  norm_le := fun i hi => pivotUpdate_norm _ ht.1 hb (hp i hi) (state.norm_le i (hsub hi))
  rank_le := fun i hi => pivotUpdate_rank _ x (state.supported i (hsub hi)).1
    (abs_pos.mp (hb.trans_le (hp i hi))) (state.rank_le i (hsub hi))

end PivotResidual

theorem pivotResidual_step (state : PivotResidual basis planes Q J C b₀ K₁ M₁ ℓ n)
    {x : V} (ht : isTest basis C x) (hb : 0 < b) (hsub : J' ⊆ J)
    (hp : ∀ i ∈ J', b ≤ |⟪state.R i x, x⟫|) :
    ∃ next : PivotResidual basis planes Q J' C b₀ (K₁ + (1 + (ℓ : ℝ) * K₁) ^ 2 / b)
      (M₁ + M₁ ^ 2 / b) (ℓ + 1) (n - 1),
      next.xs = Fin.snoc state.xs x ∧ (∀ i, next.Z i = Fin.snoc (state.Z i) (Q i x)) ∧
      (∀ i, next.Z i 0 = state.Z i ⟨0, state.len_pos⟩) ∧ next.B = state.nextTable x ∧
      (∀ i, next.R i = pivotUpdate (state.R i) x) ∧
      ∀ i ∈ J', LinearMap.range (next.R i) ≤ LinearMap.range (state.R i) ⊓ (Submodule.span ℝ {x})ᗮ ∧
        LinearMap.range (next.R i) < LinearMap.range (state.R i) := by
  refine ⟨state.step ht hb hsub hp, rfl, fun _ => rfl, ?_, rfl, fun _ => rfl, ?_⟩
  · intro i
    exact Fin.snoc_castSucc (α := fun _ => V) (Q i x) (state.Z i) ⟨0, state.len_pos⟩
  · intro i hi
    have hs := (state.supported i (hsub hi)).1
    have hne := abs_pos.mp (hb.trans_le (hp i hi))
    exact ⟨pivotUpdate_range _ _ hs hne, pivotUpdate_strict _ _ hs hne⟩

end
end Conjectures.Erdos.P1101
