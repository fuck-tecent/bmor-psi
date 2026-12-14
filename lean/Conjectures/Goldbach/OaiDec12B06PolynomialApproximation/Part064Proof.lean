import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Ideal.MinimalPrime.Colon
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part075Rect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part042Height
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part052Algebraic
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part053Minimum
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Polynomial
section

/-!
# Polynomial comparisons and truncated moments

1. A comparison family is closed under truncated symmetric algebras. We use the
column action on polynomial coefficients, i.e. transpose of the affine
matrix (on evaluations) associated to the transposed variable matrix.
This is a tensor quotient.

2. The ambient spaces in the tower. They are vectors of polynomial
distributions: linear combinations of point masses. We define moments
and restrict across levels.

3. Readouts by local polynomials. A support condition will permit
freezing coefficients as evaluated at one point.

We use PolyAction (coordinates, evaluation span) and Groups (tensors).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Matrix Module Arith Groups PolyAction
open scoped Kronecker

/-! ## Symmetric powers -/

variable {K σ : Type} [Field K]

section
variable {n : ℕ}

/-- Multiply by a variable or include by 1. -/
def succ : Mon σ n × (σ ⊕ Unit) → Mon σ (n+1)
  | (m, .inr _) => ⟨m.val, Nat.le_succ_of_le m.le⟩
  | (m, .inl j) => ⟨m.val + Finsupp.single j 1, by simpa using m.le⟩

lemma succ_surjective : Function.Surjective (@succ σ n) := by
  rintro ⟨m,h⟩
  by_cases low : m.degree ≤ n
  · exact ⟨(⟨m, low⟩, .inr ()), rfl⟩
  obtain ⟨g, le, gd⟩ := Finsupp.exists_le_degree_eq m n (by omega)
  obtain ⟨a,rfl⟩ := exists_add_of_le le
  rw [map_add, gd] at low h
  have ha : a ∈ Set.range (fun i => Finsupp.single i 1) := by
    rw [Finsupp.range_single_one, Set.mem_ofPred_eq]; omega
  obtain ⟨i,rfl⟩ := ha
  exact ⟨(⟨g,gd.le⟩, .inl i), rfl⟩

variable [Fintype σ] [DecidableEq σ]

variable (σ K) in
/-- Multiplication matrix. -/
def multiply (n : ℕ) : Matrix (Mon σ (n+1)) (Mon σ n × (σ ⊕ Unit)) K :=
  (1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K).submatrix id succ

lemma multiply_surjective (n : ℕ) : Function.Surjective (multiply K σ n).mulVec := by
  choose t ht using @succ_surjective σ n
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨of (fun i j => if i = t j then 1 else 0), ?_⟩
  ext i j
  simp [Matrix.mul_apply, multiply]
  exact congrArg ((1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) i) (ht j)

lemma multiply_eval (x : σ → K) (n : ℕ) :
    (multiply K σ n)ᵀ *ᵥ evalVec (n+1) x =
      vecTensor (evalVec n x) (Sum.elim x 1) := by
  rw [multiply, transpose_submatrix, transpose_one]
  change ((1 : Matrix (Mon σ (n+1)) (Mon σ (n+1)) K) *ᵥ evalVec (n+1) x) ∘ succ = _
  rw [one_mulVec]
  funext ⟨m, j⟩
  cases j <;> simp [succ, evalVec_eq, monoEval_add, vecTensor_apply]

lemma multiply_intertwine [Infinite K] (A : Matrix σ σ K) (n : ℕ) :
    multiply K σ n *
      ((affMat n Aᵀ 0)ᵀ ⊗ₖ fromBlocks A 0 0 (1 : Matrix Unit Unit K)) =
    (affMat (n+1) Aᵀ 0)ᵀ * multiply K σ n := by
  apply transpose_injective
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec _)
  intro x
  simp only [transpose_mul, transpose_transpose, ← kroneckerMap_transpose, fromBlocks_transpose,
    transpose_zero, transpose_one, toLin'_apply, ← mulVec_mulVec, multiply_eval,
    affMat_mulVec_evalVec_linear, kronecker_mulVec_vecTensor, fromBlocks_mulVec,
    zero_mulVec, one_mulVec, zero_add, add_zero]
  rfl

end

section
variable [Fintype σ] [DecidableEq σ]

lemma unit_affMat {A : Matrix σ σ K} (h : IsUnit A) (n : ℕ) :
    IsUnit (affMat n A 0) :=
  (AGL.sym n ⟨h.unit, 0⟩).isUnit

/-- Comparison for polynomials. -/
def poly (c : Comparison K σ) (n : ℕ) : Comparison K (Mon σ n) :=
  .ofUnit (fun v => (affMat n (c.mat v)ᵀ 0)ᵀ) (fun v =>
    (isUnit_transpose _).mpr (unit_affMat ((isUnit_transpose _).mpr (c.unit v)) _))

lemma poly_here [NumberField K] (i : RootI K) (c : Comparison K σ) (v : Place K)
    (n : ℕ) :
    ((poly c n).here i v)ᵀ = affMat n (c.here i v)ᵀ 0 := by
  cases v with
  | fin _ => simp [Comparison.here_fin]
  | inf v =>
    rw [Comparison.here_inf, Comparison.here_inf, poly, Comparison.mat_ofUnit,
      transpose_map, transpose_transpose]
    exact map_affMat_linear _ _ (i.equiv v).symm.toRingHom

lemma poly_zero (c : Comparison K σ) : poly c 0 = 1 := by
  apply Comparison.ext
  intro v
  rw [poly, Comparison.mat_ofUnit, Comparison.mat_one]
  apply transpose_injective
  rw [transpose_transpose, transpose_one]
  apply toLin'.injective
  apply LinearMap.ext_on_range (span_evalVec 0)
  intro x
  rw [toLin'_apply, affMat_mulVec_evalVec_linear, toLin'_apply, one_mulVec]
  funext m
  have h : m = 0 := Mon.ext ((Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero m.le))
  simp [h]

def poly_succ (c : Comparison K σ) (n : ℕ) :
    Projection ((poly c n).prod (c.sum (1 : Comparison K Unit))) (poly c (n+1)) where
  mat := multiply ℚ σ n
  surjective := multiply_surjective n
  intertwine v := by
    have e : (multiply ℚ σ n).map (algebraMap ℚ ℂ) = multiply ℂ σ n := by
      rw [multiply, ← submatrix_map, Matrix.map_one _ (map_zero _) (map_one _)]
      rfl
    rw [e, Comparison.mat_prod, Comparison.mat_sum, Comparison.mat_one]
    exact multiply_intertwine _ _

lemma poly_mem {A : CmpFamily K} {c : Comparison K σ} (hc : A.mem c) (n : ℕ) :
    A.mem (poly c n) := by
  induction n with
  | zero => rw [poly_zero]; exact A.one
  | succ n ih => exact A.quot (poly_succ _ _) (A.prod ih (A.sum hc A.one))

end

/-! ## Distribution coordinates -/

open MvPolynomial

variable {d L : Type}

abbrev Dist (d σ : Type) (n : ℕ) (K : Type) := d × Mon σ n → K

namespace Dist

/-- Pure mass at z. -/
def atom (n : ℕ) (z : σ → K) : (d → K) →ₗ[K] Dist d σ n K :=
  vecTensor.flip (evalVec n z)

lemma atom_apply (n : ℕ) (z : σ → K) (a : d → K) :
    atom n z a = vecTensor a (evalVec n z) := rfl

variable [Finite σ] {n : ℕ}

lemma ext_atom [Infinite K] [Finite d] {V : Type} [AddCommGroup V] [Module K V]
    {f g : Dist d σ n K →ₗ[K] V}
    (h : ∀ z a, f (atom n z a) = g (atom n z a)) :
    f = g := by
  apply LinearMap.ext
  intro y
  induction y using vecTensor_induction with
  | tmul a v =>
    have eq : f.comp (vecTensor a) = g.comp (vecTensor a) :=
      LinearMap.ext_on_range (span_evalVec n) (fun z => h z a)
    exact DFunLike.congr_fun eq v
  | add => simp [*]

variable [Field L] [Algebra K L]

variable (K n) in
/-- Read out one polynomial against one component. -/
def obs (i : d) : MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ m, (LinearMap.proj m ∘ₗ coeffVec n).smulRight
    (Algebra.linearMap K L ∘ₗ LinearMap.proj (i,m))

lemma obs_apply (i : d) (p : MvPolynomial σ L) (y : Dist d σ n K) :
    obs K n i p y = ∑ m, coeffVec n p m * algebraMap K L (y (i,m)) := by
  simp [obs, LinearMap.sum_apply]

lemma obs_atom (i : d) {p : MvPolynomial σ L} (hp : p.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    obs K n i p (atom n z a) =
      eval (algebraMap K L ∘ z) p * algebraMap K L (a i) := by
  rw [obs_apply, ← coeffVec_dotProduct _ hp, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [atom_apply, vecTensor_apply, map_mul, map_evalVec, mul_assoc, mul_comm _ (algebraMap K L _)]
  rfl

/-- Base field moments. -/
def moment (n : ℕ) :
    MvPolynomial σ K →ₗ[K] Dist d σ n K →ₗ[K] d → K where
  toFun p := LinearMap.pi (fun i => obs K n i p)
  map_add' p q := by ext; simp
  map_smul' a p := by ext; simp

lemma moment_apply (p : MvPolynomial σ K) (y : Dist d σ n K) (i : d) :
    moment n p y i = obs K n i p y := rfl

lemma moment_atom {p : MvPolynomial σ K} (hp : p.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    moment n p (atom n z a) = eval z p • a :=
  funext (fun i => obs_atom i hp z a)

lemma obs_map (i : d) (p : MvPolynomial σ K) (y : Dist d σ n K) :
    obs K n i (p.map (algebraMap K L)) y = algebraMap K L (moment n p y i) := by
  simp [moment_apply, obs_apply, coeffVec_map]

end Dist

/-! ## Utilities: monomials -/

section
variable {n : ℕ}

/-- Monomial. -/
def mono (m : Mon σ n) : MvPolynomial σ K := monomial m.val 1

lemma degree_mono (m : Mon σ n) : (mono (K := K) m).totalDegree ≤ n :=
  (totalDegree_monomial_le _ _).trans m.le

lemma eval_mono (z : σ → K) (m : Mon σ n) :
    eval z (mono m) = evalVec n z m := by
  rw [mono, eval_monomial, one_mul]
  rfl

lemma map_mono [Field L] (f : K →+* L) (m : Mon σ n) :
    MvPolynomial.map f (mono m) = mono m := by
  rw [mono, map_monomial, map_one, mono]

variable [Finite σ]

lemma sum_mono {p : MvPolynomial σ K} (hp : p.totalDegree ≤ n) :
    ∑ m, coeffVec n p m • mono m = p := by
  refine Eq.trans ?_ (fromCoeffs_coeffVec hp)
  rw [fromCoeffs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [mono, ← map_smul, smul_eq_mul, mul_one]

lemma mem_of_mono (S : Submodule K (MvPolynomial σ K))
    (h : ∀ m : Mon σ n, mono m ∈ S)
    {p} (hp : p.totalDegree ≤ n) : p ∈ S := by
  rw [← sum_mono hp]
  exact Submodule.sum_mem _ (fun m _ => S.smul_mem _ (h m))

end

namespace Dist

variable [Finite σ] [Field L] [Algebra K L]
  {n n' : ℕ}

lemma obs_mono (i : d) (m : Mon σ n) (y : Dist d σ n K) :
    obs K n i (mono m) y = algebraMap K L (y (i,m)) := by
  classical
  simp [obs_apply, mono, coeffVec_apply, coeff_monomial, Mon.val_injective.eq_iff]

/-- Dual to multiplication by r (then truncating above degree n'). -/
def shift (n n' : ℕ) (r : MvPolynomial σ K) :
    Dist d σ n' K →ₗ[K] Dist d σ n K :=
  LinearMap.pi (fun u => obs K n' u.1 (mono u.2 * r))

variable {r : MvPolynomial σ K}

lemma shift_atom (deg : n + r.totalDegree ≤ n')
    (z : σ → K) (a : d → K) :
    shift n n' r (atom n' z a) = atom n z (eval z r • a) := by
  funext ⟨i,m⟩
  change moment n' (mono m * r) (atom n' z a) i = _
  rw [moment_atom ((totalDegree_mul _ _).trans
    ((Nat.add_le_add_right (degree_mono m) _).trans deg)), atom_apply,
    map_mul, eval_mono, vecTensor_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_assoc, mul_comm]

lemma obs_shift (i : d) {q : MvPolynomial σ L} (hq : q.totalDegree ≤ n)
    (r : MvPolynomial σ K) (y : Dist d σ n' K) :
    obs K n i q (shift n n' r y) =
      obs K n' i (q * r.map (algebraMap K L)) y := by
  rw [← sum_mono hq]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [obs_mono, ← map_mono (algebraMap K L), ← map_mul, obs_map]
  rfl

lemma moment_shift {q : MvPolynomial σ K} (hq : q.totalDegree ≤ n)
    (r : MvPolynomial σ K) (y : Dist d σ n' K) :
    moment n q (shift n n' r y) = moment n' (q * r) y := by
  funext i
  rw [moment_apply, moment_apply, obs_shift i hq, Algebra.algebraMap_self, MvPolynomial.map_id]

lemma freeze {b : ℕ} {x : σ → K} {p : MvPolynomial σ K} {y : Dist d σ n K}
    (h : ∀ q : MvPolynomial σ K, q.totalDegree ≤ b → eval x q = 0 →
      moment n (p * q) y = 0) :
    shift b n p y = atom b x (moment n p y) := by
  funext ⟨i,m⟩
  let q : MvPolynomial σ K := mono m
  have deg : q.totalDegree ≤ b := degree_mono m
  have van := h (q - C (eval x q))
    ((totalDegree_sub _ _).trans (max_le deg (by simp))) (by simp)
  rw [mul_comm, sub_mul, ← smul_eq_C_mul, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, sub_eq_zero] at van
  change moment n (q * p) y i = _
  rw [van, atom_apply, vecTensor_apply, Pi.smul_apply, smul_eq_mul,
    show eval x q = evalVec b x m from eval_mono x m, mul_comm]

end Dist

/-! ## Readouts in testing systems

Apply T to variables, specialize polynomial coefficients from K,
and use as tests all low-degree multiples of the resulting polynomial
rows. Here we develop the encoding-independent API for this construction.
-/

namespace Dist

variable [Fintype σ] [Field L] [Algebra K L]
  (T : Matrix σ σ L)

/-- Evaluate in variables transformed by T. -/
def move : MvPolynomial σ K →+* MvPolynomial σ L :=
  (bind₁ (affine T 0)).toRingHom.comp (MvPolynomial.map (algebraMap K L))

lemma move_apply (p : MvPolynomial σ K) :
    move T p = bind₁ (affine T 0) (p.map (algebraMap K L)) := rfl

lemma deg_ex {p : MvPolynomial σ K} {n} (h : p.totalDegree ≤ n) :
    (p.map (algebraMap K L)).totalDegree ≤ n := by
  rw [← fromCoeffs_coeffVec h, map_fromCoeffs]
  exact totalDegree_fromCoeffs _

lemma deg_move {p : MvPolynomial σ K} {n} (h : p.totalDegree ≤ n) :
    (move T p).totalDegree ≤ n :=
  (totalDegree_bind₁_affine_le ..).trans (deg_ex h)

lemma eval_move (p : MvPolynomial σ K) (z : σ → L) :
    eval z (move T p) = aeval (T *ᵥ z) p := by
  have e : (fun i => eval₂Hom (.id L) z (affine T 0 i)) = T *ᵥ z :=
    funext fun i => (eval_affine T 0 z i).trans (by rw [add_zero])
  rw [move_apply, eval, eval₂Hom_bind₁, e, aeval_def]
  exact eval_map ..

variable (K) in
lemma mem_of_move [DecidableEq σ] (u : IsUnit T)
    (S : Submodule L (MvPolynomial σ L))
    {n : ℕ}
    (h : ∀ m : Mon σ n, move T (mono (K := K) m) ∈ S) {p} (hp : p.totalDegree ≤ n) :
    p ∈ S := by
  obtain ⟨T, rfl⟩ := u
  have ht (m : Mon σ n) :
      mono m ∈ S.comap (bind₁ (affine T.val 0)).toLinearMap := by
    simpa only [move_apply, map_mono, Submodule.mem_comap, AlgHom.toLinearMap_apply]
      using h m
  have hq := mem_of_mono _ ht
    ((totalDegree_bind₁_affine_le T⁻¹.val 0 p).trans hp)
  rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply, bind₁_affine_comp,
    Units.inv_mul, mulVec_zero, add_zero, affine_one, bind₁_X_left,
    AlgHom.id_apply] at hq

variable [Fintype d] (P : d → MvPolynomial σ K)

/-- Polynomial row-series indexed by a multiplier. -/
def series (n : ℕ) : MvPolynomial σ L →ₗ[L] Dist d σ n K →ₗ[K] L :=
  ∑ i, obs K n i ∘ₗ LinearMap.mulLeft L (move T (P i))

variable {n : ℕ}

lemma series_apply (q) (y : Dist d σ n K) :
    series T P n q y =
      ∑ i, obs K n i (move T (P i) * q) y := by
  simp only [series, LinearMap.sum_apply]
  rfl

lemma series_atom (q : MvPolynomial σ L)
    (deg : ∀ i, (P i).totalDegree + q.totalDegree ≤ n)
    (z : σ → K) (a : d → K) :
    series T P n q (atom n z a) =
      eval (algebraMap K L ∘ z) q *
        ∑ i, aeval (T *ᵥ (algebraMap K L ∘ z)) (P i) *
          algebraMap K L (a i) := by
  rw [series_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_atom, map_mul, eval_move, ← mul_assoc, mul_comm (aeval _ _)]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))

lemma series_shift (q : MvPolynomial σ L)
    (deg : ∀ i, (P i).totalDegree + q.totalDegree ≤ n)
    (n' : ℕ) (r : MvPolynomial σ K) :
    (series T P n q).comp (shift n n' r) =
      series T P n' (q * r.map (algebraMap K L)) := by
  apply LinearMap.ext
  intro y
  rw [LinearMap.comp_apply, series_apply, series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_shift, mul_assoc]
  exact (totalDegree_mul _ _).trans ((Nat.add_le_add_right (deg_move T le_rfl) _).trans (deg i))

variable [DecidableEq d]

variable (d) in
/-- Full transposed comparison. -/
def block (n : ℕ) : Matrix (d × Mon σ n) (d × Mon σ n) L :=
  (1 : Matrix d d L) ⊗ₖ affMat n T 0

lemma unit_block [DecidableEq σ] (h : IsUnit T) :
    IsUnit (block d T n) :=
  Matrix.IsUnit.kronecker isUnit_one (unit_affMat h _)

/-- Series matches rows in a Betti framing. -/
lemma row_series {J : Type} [Finite J] (w : J → ℝ) (R : Matrix J (d × Mon σ n) K)
    (j : J) (p : MvPolynomial σ K)
    (deg : ∀ i, (P i * p).totalDegree ≤ n)
    (e : ∀ i m, R j (i,m) = coeffVec n (P i * p) m) :
    (Tests.ofMatrix K (R.map (algebraMap K L) * block d T n) w).row j =
      series T P n (move T p) := by
  apply LinearMap.ext
  intro y
  rw [Tests.ofMatrix_apply, mulVec, dotProduct, Fintype.sum_prod_type, series_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [obs_apply]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  congr 1
  rw [← map_mul, move_apply, coeffVec_bind₁_affine _ _ (deg_ex (deg i)), coeffVec_map]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, block, map_apply,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, e]
  rfl

end Dist
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Frames.FlagEstimate
section

/-!
# Determinant cost by a triangular flag (paper 6 frames)

Our variant of the frames argument exploits an extra feature available in
the failure set-up: positive average cost gap not just for the full space
but for all subspaces. So it suffices to fill only part of the relevant projection
of the short hull. One can then use a triangular argument
on the projected space, estimating piece by piece.

Suppose the moments of vectors in the short hull are indexed (linearly)
by a finite-dimensional space V. Intersect the hull with the successive
kernels, from deep to shallow with respect to a filtration of V. A good
moment is a filtered morphism into the original system, provided deeper
ones are already killed. Thus for each dimension drop, one extracts
a proportional amount of determinant cost. There's a loss only on the
boundary, measured by the codimension of the good moments.

We also need enough dimensions to drop: by rank-nullity this follows from
injectivity of V → moment maps from the hull into the target system (or
large rank of this marking).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Module Submodule

variable {K P : Type} [Field K] [AddCommGroup P] [Module K P]

section Flag

/-- Compare a statistic on subspaces before and after filling a layer:
good generators cost nothing, arbitrary generators cost ≤ C. This estimate
charges only the growth modulo the good subspace W. -/
private lemma layer_bound
    {L H W : Submodule K P} [FiniteDimensional K H] [FiniteDimensional K W]
    (hLH : L ≤ H) (f : Submodule K P → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (all : ∀ T p, f T ≤ f (T ⊔ K ∙ p) + C)
    (good : ∀ T, L ≤ T → ∀ p ∈ H, p ∈ W → f T ≤ f (T ⊔ K ∙ p)) :
    f L + C * finrank K ↥(L ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W) := by
  suffices ∀ T : Submodule K P, L ≤ T → T ≤ H →
      f T + C * finrank K ↥(T ⊔ W) ≤ f H + C * finrank K ↥(H ⊔ W) from
    this _ le_rfl hLH
  intro T
  induction T using
      (measure fun T : Submodule K P => finrank K H - finrank K T).wf.induction with
  | h T ih =>
    intro hLT hTH
    rcases hTH.eq_or_lt with rfl | lt
    · exact le_rfl
    obtain ⟨p,hp,hpt,hgood⟩ : ∃ p ∈ H, p ∉ T ∧ (p ∈ W ∨ p ∉ T ⊔ W) := by
      obtain ⟨x,hx,hxt⟩ := SetLike.not_le_iff_exists.mp lt.not_ge
      by_cases h : x ∈ T ⊔ W
      · obtain ⟨y,hy,p,hp,rfl⟩ := mem_sup.mp h
        exact ⟨p, (H.add_mem_iff_right (hTH hy)).mp hx, fun e => hxt (T.add_mem hy e), .inl hp⟩
      · exact ⟨_,hx,hxt,.inr h⟩
    let U := T ⊔ K ∙ p
    have hpU : p ∈ U := mem_sup_right (mem_span_singleton_self p)
    have hTU : T < U := lt_of_le_not_ge le_sup_left (fun e => hpt (e hpU))
    have hUH : U ≤ H := sup_le hTH ((span_singleton_le_iff_mem _ _).mpr hp)
    have := finiteDimensional_of_le hUH
    have hdec : finrank K H - finrank K U < finrank K H - finrank K T := by
      have := finrank_lt_finrank_of_lt hTU
      have := finrank_mono hUH
      omega
    apply le_trans _ (ih U hdec (hLT.trans hTU.le) hUH)
    have mono : T ⊔ W ≤ U ⊔ W := sup_le_sup_right hTU.le _
    rcases hgood with good' | bad
    · exact add_le_add (good T hLT p hp good')
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (finrank_mono mono)) hC)
    · have strict : T ⊔ W < U ⊔ W :=
        lt_of_le_not_ge mono (fun e => bad (e (mem_sup_left hpU)))
      have hr : (finrank K ↥(T ⊔ W) : ℝ) + 1 ≤ finrank K ↥(U ⊔ W) := by
        exact_mod_cast finrank_lt_finrank_of_lt strict
      linarith only [show f T ≤ f U + C from all T p, mul_le_mul_of_nonneg_left hr hC]

end Flag

section Moments

variable {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  (E : P →ₗ[K] X →ₗ[K] Y)

/-- Kernel of the marking of U by moments. -/
def blind (U : Submodule K X) : Submodule K P :=
  LinearMap.ker (LinearMap.lcomp K Y U.subtype ∘ₗ E)

lemma mem_blind {U : Submodule K X} {p : P} :
    p ∈ blind E U ↔ ∀ x ∈ U, E p x = 0 := by
  refine LinearMap.mem_ker.trans ⟨?_, ?_⟩
  · exact fun h x hx => DFunLike.congr_fun h ⟨x,hx⟩
  · exact fun h => LinearMap.ext fun x => h x.val x.property

/-- Kill a space of moments. -/
def shut (U : Submodule K X) (V : Submodule K P) : Submodule K X :=
  U ⊓ blind E.flip V

lemma mem_shut {U : Submodule K X} {V : Submodule K P} {x : X} :
    x ∈ shut E U V ↔ x ∈ U ∧ ∀ p ∈ V, E p x = 0 :=
  mem_inf.trans (and_congr_right fun _ => mem_blind _)

lemma shut_eq_self {U : Submodule K X} {V : Submodule K P}
    (h : V ≤ blind E U) : shut E U V = U :=
  le_antisymm inf_le_left fun _ hx =>
    (mem_shut _).mpr ⟨hx, fun _ hp => (mem_blind _).mp (h hp) _ hx⟩

lemma shut_sup_span (U : Submodule K X) (V : Submodule K P) (p : P) :
    shut E U (V ⊔ K ∙ p) = shut E U V ⊓ (E p).ker := by
  ext x
  rw [mem_shut, mem_inf, mem_shut, and_assoc]
  change _ ∧ V ⊔ K ∙ p ≤ (E.flip x).ker ↔ _
  rw [sup_le_iff, span_singleton_le_iff_mem]
  rfl

lemma finrank_shut [FiniteDimensional K X] [FiniteDimensional K Y]
    (U : Submodule K X) (V : Submodule K P) [FiniteDimensional K V] :
    (finrank K V : ℝ) - finrank K ↥(V ⊓ blind E U) ≤
      (finrank K U - (finrank K (shut E U V) : ℝ)) * finrank K Y := by
  -- Each moment is determined as a map on U/shut(V).
  let M := shut E U V
  have sub : M ≤ U := inf_le_left
  let res : (U →ₗ[K] Y) →ₗ[K] M →ₗ[K] Y :=
    LinearMap.lcomp K Y (inclusion sub)
  have onto : res.range = ⊤ := by
    obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective (inclusion sub)
      (LinearMap.ker_eq_bot.mpr (inclusion_injective sub))
    refine LinearMap.range_eq_top.mpr fun f => ⟨f ∘ₗ g, ?_⟩
    change (_ ∘ₗ _) ∘ₗ _ = _
    rw [LinearMap.comp_assoc, hg, LinearMap.comp_id]
  let R := LinearMap.lcomp K Y U.subtype ∘ₗ E
  have h : V.map R ≤ res.ker := by
    rintro _ ⟨p,hp,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.ext fun x =>
      ((mem_shut E).mp x.property).2 p hp)
  have hr := res.finrank_range_add_finrank_ker
  rw [onto, finrank_top, finrank_linearMap, finrank_linearMap] at hr
  rw [← R.finrank_map_add_finrank_inf_ker V, show R.ker = blind E U from rfl,
      Nat.cast_add, add_sub_cancel_right, sub_mul, le_sub_iff_add_le', ← Nat.cast_mul,
      ← Nat.cast_mul, ← hr, Nat.cast_add]
  exact (add_le_add le_rfl (Nat.cast_le.mpr (finrank_mono h)))

end Moments

section Cost

variable [NumberField K] {S : Marks K}
  {n d : Type} [Fintype n] [Fintype d]
  (A : TestSystem S n) (B : TestSystem S d)
  (H : Submodule K (n → K))
  (e : (n → K) →ₗ[K] (d → K))

omit [Fintype d] in
private lemma good_step {a : ℝ}
    (semi : ∀ T : Submodule K (d → K), a * finrank K T ≤ B.cost T)
    (good : ∀ v, ((A.test v).restrict H).Pulls (B.test v) (e ∘ₗ H.subtype)) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker) := by
  have hc := TestSystem.cost_flag (A := A) (B := B) good
  rw [LinearMap.ker_comp, map_comap_eq, LinearMap.range_comp, range_subtype] at hc
  unfold score
  rw [← e.finrank_map_add_finrank_inf_ker H, Nat.cast_add, mul_add]
  linarith only [hc, semi (H.map e)]

/-- Loss per boundary moment. -/
def loss (d : Type) [Fintype d] (a : ℝ) (m : S → ℝ) : ℝ :=
  |a - ∑ v : S, v.val.weight * m v| * Fintype.card d

lemma loss_nonneg (d : Type) [Fintype d] (a : ℝ) (m : S → ℝ) :
    0 ≤ loss d a m := by
  unfold loss; positivity

private lemma any_step (a : ℝ) {m : S → ℝ} (low : ∀ v j, m v ≤ (A.test v).wt j) :
    score A.cost a H ≤ score A.cost a (H ⊓ e.ker) + loss d a m := by
  let z := ∑ v : S, v.val.weight * m v
  have hc := TestSystem.cost_le_diff low (inf_le_left (a := H) (b := e.ker))
  have hd : (a - z) * finrank K (H.map e) ≤ loss d a m := by
    refine mul_le_mul (le_abs_self _) ?_ (Nat.cast_nonneg _) (abs_nonneg _)
    exact Nat.cast_le.mpr ((H.map e).finrank_le.trans
      (finrank_fintype_fun_eq_card K).le)
  have hr : ((finrank K (H.map e)) : ℝ) = finrank K H - (finrank K ↥(H ⊓ e.ker) : ℝ) := by
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, e.finrank_map_add_finrank_inf_ker]
  unfold score
  rw [hr, sub_mul] at hd
  linarith only [hc,hd]

/-- The triangular argument. `F` is a descending filtration of the
moment indexing space; `W` is the good range. Bound the rank of the
marking of the short hull by the size of the boundary. -/
lemma flag_estimate
    {U : Submodule K (n → K)} {a s : ℝ} (hsa : s ≤ a)
    (hull : IsLargest A.cost s U)
    (semi : ∀ T : Submodule K (d → K), a * finrank K T ≤ B.cost T)
    {m : S → ℝ} (low : ∀ v j, m v ≤ (A.test v).wt j)
    (E : P →ₗ[K] (n → K) →ₗ[K] d → K)
    (V W : Submodule K P) [FiniteDimensional K V] (sub : W ≤ V)
    (F : ℕ → Submodule K P) (anti : Antitone F)
    {N : ℕ} (start : F 0 = V) (last : F N = V ⊓ blind E U)
    (good : ∀ i, ∀ p ∈ F i, p ∈ W →
      ∀ H : Submodule K (n → K), F (i+1) ≤ blind E H →
      ∀ v, ((A.test v).restrict H).Pulls (B.test v) (E p ∘ₗ H.subtype)) :
    (a - s) * (finrank K V - (finrank K ↥(V ⊓ blind E U) : ℝ)) ≤
      (loss d a m * Fintype.card d) *
      (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W) : ℝ)) := by
  let f T := score A.cost a (shut E U T)
  let C := loss d a m
  have C0 : 0 ≤ C := loss_nonneg ..
  have := finiteDimensional_of_le sub
  have ff : Antitone (fun i => f (F i) + C * finrank K ↥(F i ⊔ W)) := by
    apply antitone_nat_of_succ_le
    intro i
    have := finiteDimensional_of_le ((anti (Nat.zero_le i)).trans start.le)
    apply layer_bound (anti i.le_succ) f C0
    · intro T p
      dsimp only [f]
      rw [shut_sup_span]
      exact any_step A _ _ a low
    · intro T sub' p hp hpw
      dsimp only [f]
      rw [shut_sup_span]
      apply good_step A B _ _ semi
      exact good i p hp hpw _ (fun q hq => (mem_blind _).mpr
        (fun x hx => ((mem_shut _).mp hx).2 q (sub' hq)))
  have est := ff (Nat.zero_le N)
  dsimp only [f] at est
  rw [start, sup_eq_left.mpr sub, last, shut_eq_self _ inf_le_right] at est
  have max := hull.le (shut E U V)
  have core :
      (a - s) * (finrank K U - (finrank K (shut E U V) : ℝ)) ≤
      C * (finrank K V - (finrank K ↥((V ⊓ blind E U) ⊔ W) : ℝ)) := by
    unfold score at est max
    linarith only [est,max]
  refine (mul_le_mul_of_nonneg_left (finrank_shut E U V)
    (sub_nonneg.mpr hsa)).trans ?_
  rw [finrank_fintype_fun_eq_card, ← mul_assoc, mul_right_comm (loss d a m)]
  exact mul_le_mul_of_nonneg_right core (Nat.cast_nonneg _)

end Cost
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Boundary
section

/-!
# Følner spaces adapted to a point (paper 6 frames)

Given an ideal vanishing at the point, we isolate a single component
through the point, by multiplying by an auxiliary polynomial. This
gives a copy of that component's coordinate ring in the original
coordinate ring (as submodule; works even in presence of nilpotents).
Indeed we use the theorem that a minimal prime is an associated prime.

Within this copy, we can apply Krull intersection for separation; we
also find a piece of the degree filtration stable up to small relative
error under multiplication by any bounded-degree polynomial. Together
this will supply a triangular multiplier space.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open MvPolynomial Submodule Module

/-- Isolate a component, giving a separated filtration by order at our point. -/
private lemma exists_component_flag {R : Type*} [CommRing R] [IsNoetherianRing R]
    {J m : Ideal R} [hm : m.IsPrime] (h : J ≤ m) :
    ∃ (t : R) (G : ℕ → Ideal R), colon J {t} ≠ ⊤ ∧
      Antitone G ∧ G 0 = ⊤ ∧ ⨅ i, G i = colon J {t} ∧
      ∀ i, ∀ x ∈ G i, ∀ y ∈ m, x * y ∈ G (i + 1) := by
  obtain ⟨p,hp,hpm⟩ := Ideal.exists_minimalPrimes_le h
  have prime := hp.isPrime
  obtain ⟨t,ht⟩ := exists_eq_colon_of_mem_minimalPrimes (x := 1) (N := J) (I := p) (by
    simpa [show colon J {1} = J by ext; simp [mem_colon_singleton]] using hp)
  let π := Ideal.Quotient.mk p
  have ker : Ideal.comap π ⊥ = p := Ideal.mk_ker
  have m' : m.map π ≠ ⊤ := fun e => hm.ne_top (by
    rw [← sup_eq_left.mpr hpm, ← ker, ← Ideal.comap_map_of_surjective π
      Ideal.Quotient.mk_surjective, e]
    rfl)
  refine ⟨t, fun i => Ideal.comap π (m.map π ^ i), ht ▸ prime.ne_top, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ e => Ideal.comap_mono (Ideal.pow_le_pow_right e)
  · simp
  · rw [← Ideal.comap_iInf, Ideal.iInf_pow_eq_bot_of_isDomain _ m', ker, ht]
  · intro i x hx y hy
    rw [Ideal.mem_comap, map_mul, pow_succ]
    exact Ideal.mul_mem_mul hx (Ideal.mem_map_of_mem π hy)

open Filter

/-- Find a step of slow relative growth. -/
lemma exists_slow_step {g : ℕ → ℝ} (pos : ∀ n, 0 < g n)
    {d : ℕ} (bound : ∀ n, g n ≤ ((n : ℝ) + 1) ^ d)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∃ n, C * (g (n + b) - g n) < δ * g (n + b) := by
  by_contra! fast
  let r := 1 + δ / (C+1)
  have hr : 1 < r := (lt_add_iff_pos_right _).mpr (by positivity)
  have hr0 : 0 < r := one_pos.trans hr
  have step (n) : r * g n ≤ g (n + b) := by
    have hp := mul_pos hδ (pos (n+b))
    have mono : 0 ≤ g (n+b) - g n := by
      by_contra! h
      exact not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hC h.le)
        (hp.trans_le (fast n))
    dsimp only [r]
    rw [add_mul, one_mul, ← le_sub_iff_add_le', div_mul_eq_mul_div,
      div_le_iff₀' (by positivity)]
    exact ((mul_le_mul_of_nonneg_left (sub_nonneg.mp mono) hδ.le).trans (fast n)).trans
      (mul_le_mul_of_nonneg_right (by simp) mono)
  have lower (n : ℕ) : r ^ n * g 0 ≤ g (n*b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, Nat.succ_mul]
      exact (mul_le_mul_of_nonneg_left ih hr0.le).trans (step _)
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d hr).const_mul (((b:ℝ)+1)^d)
  rw [mul_zero] at t
  obtain ⟨n,hn,hn'⟩ :=
    ((t.eventually (gt_mem_nhds (pos 0))).and (eventually_ge_atTop 1)).exists
  apply hn.not_ge
  rw [← mul_div_assoc, ← mul_pow, le_div_iff₀' (pow_pos hr0 _)]
  refine ((lower n).trans (bound _)).trans (pow_le_pow_left₀ (by positivity) ?_ d)
  rw [Nat.cast_mul, mul_comm (_+1), mul_add, mul_one]
  exact add_le_add le_rfl (by exact_mod_cast hn')

variable {σ K : Type} [Field K]

/-- Bounded-degree piece. -/
abbrev piece (σ K : Type) [Field K] (n : ℕ) :=
  restrictTotalDegree σ K n

lemma mem_piece {n : ℕ} {p : MvPolynomial σ K} :
    p ∈ piece σ K n ↔ p.totalDegree ≤ n :=
  mem_restrictTotalDegree ..

lemma piece_mono : Monotone (piece σ K) :=
  fun _ _ h _ hp => mem_piece.mpr ((mem_piece.mp hp).trans h)

variable [Finite σ]

open PolyAction in
private lemma small_boundary {I : Submodule K (MvPolynomial σ K)} (hi : 1 ∉ I)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∃ n,
      let W := piece σ K n
      let V := piece σ K (n+b)
      C * (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W) : ℝ)) <
        δ * (finrank K V - (finrank K ↥(V ⊓ I) : ℝ)) := by
  let g (n : ℕ) : ℝ := finrank K (piece σ K n) - (finrank K ↥(piece σ K n ⊓ I) : ℝ)
  have pos n : 0 < g n := by
    refine sub_pos.mpr (Nat.cast_lt.mpr (finrank_lt_finrank_of_lt
      (lt_of_le_not_ge inf_le_left ?_)))
    exact fun h => hi ((h (show 1 ∈ piece σ K n by simp [mem_piece])).2)
  let := Fintype.ofFinite σ
  have bound n : g n ≤ ((n : ℝ) + 1) ^ Fintype.card σ := by
    refine (sub_le_self _ (Nat.cast_nonneg _)).trans ?_
    norm_cast
    have h : Function.Injective ⇑(coeffVec n ∘ₗ (piece σ K n).subtype) :=
      fun p q e => Subtype.ext
        (coeffVec_ext (mem_piece.mp p.property) (mem_piece.mp q.property) e)
    exact (LinearMap.finrank_le_finrank_of_injective h).trans
      ((finrank_fintype_fun_eq_card K).le.trans (Mon.card_le σ n))
  obtain ⟨n,hn⟩ := exists_slow_step pos bound hC hδ b
  refine ⟨n, ?_⟩
  intro W V
  have sub : W ≤ V := piece_mono (Nat.le_add_right _ _)
  have := finiteDimensional_of_le (show V ⊓ I ≤ V from inf_le_left)
  have hr := congrArg (Nat.cast : ℕ → ℝ) (finrank_sup_add_finrank_inf_eq (V ⊓ I) W)
  rw [inf_right_comm, inf_eq_right.mpr sub, Nat.cast_add, Nat.cast_add] at hr
  rw [show (finrank K V - (finrank K ↥((V ⊓ I) ⊔ W) : ℝ)) = g (n+b) - g n by
    dsimp only [g]; linarith only [hr]]
  exact hn

/-- Supply all the data needed for triangularization after multiplying
by the auxiliary `t`. Then the relevant kernel is the colon `(J:t)`;
`W ≤ V` is the good range; `F` is a filtration. -/
lemma boundary_data (b : ℕ) (x : σ → K)
    (J : Ideal (MvPolynomial σ K)) (h : J ≤ RingHom.ker (eval x))
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∃ (t : MvPolynomial σ K) (n : ℕ) (F : ℕ → Submodule K (MvPolynomial σ K)) (N : ℕ),
      let W := piece σ K n
      let V := piece σ K (n+b)
      let T := V ⊓ (colon J {t}).restrictScalars K
      Antitone F ∧ F 0 = V ∧ F N = T ∧
      (∀ i, ∀ p ∈ F i, p ∈ W → ∀ q ∈ piece σ K b, eval x q = 0 →
        p * q ∈ F (i+1)) ∧
      C * (finrank K V - (finrank K ↥(T ⊔ W) : ℝ)) <
        δ * (finrank K V - (finrank K T : ℝ)) := by
  have := RingHom.ker_isPrime (eval x)
  obtain ⟨t,G,ne,anti,start,last,mul⟩ := exists_component_flag h
  obtain ⟨n,hn⟩ := small_boundary (I := (colon J {t}).restrictScalars K)
    (fun e => ne ((Ideal.eq_top_iff_one _).mpr e)) hC hδ b
  let V := piece σ K (n+b)
  let F (i : ℕ) := V ⊓ (G i).restrictScalars K
  have anti' : Antitone F := fun _ _ le => inf_le_inf le_rfl (anti le)
  obtain ⟨N,_,min⟩ := (measure fun i => finrank K (F i)).wf.has_min _ Set.univ_nonempty
  have := finiteDimensional_of_le (show F N ≤ V from inf_le_left)
  have bottom (i) : F N ≤ F i := by
    rcases le_total i N with a|a
    · exact anti' a
    · by_contra hnle
      exact min i trivial (finrank_lt_finrank_of_lt (lt_of_le_not_ge (anti' a) hnle))
  refine ⟨t,n,F,N,anti',?_,?_,?_,hn⟩
  · simp [F,start,V]
  · rw [← last]
    refine le_antisymm ?_ (inf_le_inf le_rfl (iInf_le G N))
    intro p hp
    exact ⟨hp.1, Ideal.mem_iInf.mpr fun i => (bottom i hp).2⟩
  · intro i p hp hpw q hq e
    exact ⟨mem_piece.mpr ((totalDegree_mul p q).trans
      (Nat.add_le_add (mem_piece.mp hpw) (mem_piece.mp hq))), mul i p hp.2 q e⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Tower
section

/-!
# An abstract tower of systems for frame transfer

The first step in our approach is not an *a priori* selection of
high-weight equations for the frames. Instead, short hulls at all
stages of a tower collectively determine an ideal. It vanishes at a
chosen rational point ('center') by the putative short vectors and
convergence. A component through that point supplies a sufficiently
large triangular test space; see `boundary_data` and `flag_estimate`.
This leads to a contradiction.

Here we formulate the specification of the tower that the frame
construction will build.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open MvPolynomial Submodule

variable {K : Type} [Field K] [NumberField K]
  {S : Marks K} {d : Type}

/-- Information needed on the tower attached to a system. Each level is
a convergent system. It's marked by moments indexed by polynomials.
Only degrees ≤ D (or slightly higher) are meaningful; the moment map
is extended to all polynomials for convenience.

Killing some moments (of multiples of a given polynomial, by bounded
degree equations vanishing at center) permits another moment (at the
given polynomial itself) to function like evaluation against the
original tests: this moment becomes a filtered morphism. -/
structure Tower (σ : Type) (B : TestSystem S d) where
  center : σ → K
  b : ℕ
  shape : ℕ → Type
  [ft : ∀ D, Fintype (shape D)]
  m : S → ℝ
  stage (D : ℕ) : TestSystem S (shape D)
  low (D) (v) (j) : m v ≤ ((stage D).test v).wt j
  cvg (D) : (stage D).Converges
  moment (D) : (MvPolynomial σ K) →ₗ[K] (shape D → K) →ₗ[K] d → K
  lift (D) : (d → K) →ₗ[K] (shape D → K)
  pulls (D) : B.Pulls (stage D) (lift D)
  at_lift (D) (p) (x) (deg : p.totalDegree ≤ D) :
    moment D p (lift D x) = eval center p • x
  transition (D D') (r : MvPolynomial σ K) (deg : D + r.totalDegree ≤ D') :
    ∃ f, (stage D').Pulls (stage D) f ∧
      ∀ p : MvPolynomial σ K, p.totalDegree ≤ D →
        ∀ x, moment D' (p * r) x = moment D p (f x)
  filtered (D) (H : Submodule K (shape D → K)) (p : MvPolynomial σ K) :
    p.totalDegree ≤ D →
    (∀ q : MvPolynomial σ K, q.totalDegree ≤ b → eval center q = 0 →
      ∀ x ∈ H, moment D (p * q) x = 0) →
    ∀ v, (((stage D).test v).restrict H).Pulls (B.test v) (moment D p ∘ₗ H.subtype)

instance fieldbpi105p0 : OAI.piProjectionType (@Tower.ft) := @Tower.ft

variable {σ : Type} {B : TestSystem S d}

namespace Tower

/-- The part played by convergence plus short points. -/
structure Hulls (T : Tower σ B) (s : ℝ) where
  U (D) : Submodule K (T.shape D → K)
  largest (D) : IsLargest (T.stage D).cost s (U D)
  natural {D D' f} :
    (T.stage D').Pulls (T.stage D) f → ∀ x ∈ U D', f x ∈ U D
  central (D) : ∃ y, y ≠ 0 ∧ T.lift D y ∈ U D

namespace Hulls
variable {T : Tower σ B} {s : ℝ} (H : T.Hulls s)

/-- Degree-D relations. -/
def rel (D : ℕ) : Submodule K (MvPolynomial σ K) :=
  piece σ K D ⊓ blind (T.moment D) (H.U D)

lemma rel_mul {D D' : ℕ} {p : MvPolynomial σ K}
    (h : p ∈ H.rel D) (r : MvPolynomial σ K)
    (deg : D + r.totalDegree ≤ D') :
    p * r ∈ H.rel D' := by
  have hp := mem_piece.mp h.1
  refine ⟨mem_piece.mpr ((totalDegree_mul p r).trans
    ((Nat.add_le_add_right hp _).trans deg)), (mem_blind _).mpr ?_⟩
  obtain ⟨f,hf,he⟩ := T.transition D D' r deg
  intro x hx
  rw [he p hp]
  exact (mem_blind _).mp h.2 _ (H.natural hf x hx)

lemma rel_mono : Monotone H.rel := by
  intro D D' le p h
  simpa using H.rel_mul (D' := D') h 1 (by simpa)

/-- All relations; an ideal vanishing at center. -/
def ideal : Ideal (MvPolynomial σ K) where
  __ := (iSup H.rel).toAddSubmonoid
  smul_mem' r p hp := by
    obtain ⟨D,h⟩ := (mem_iSup_of_directed H.rel H.rel_mono.directed_le).mp hp
    rw [smul_eq_mul, mul_comm]
    exact le_iSup H.rel _ (H.rel_mul h r le_rfl)

lemma mem_ideal {p} : p ∈ H.ideal ↔ ∃ D, p ∈ H.rel D :=
  mem_iSup_of_directed H.rel H.rel_mono.directed_le

lemma vanishes : H.ideal ≤ RingHom.ker (eval T.center) := by
  intro p hp
  obtain ⟨D,h⟩ := H.mem_ideal.mp hp
  obtain ⟨y,y0,hy⟩ := H.central D
  have hx := (mem_blind _).mp h.2 _ hy
  rw [T.at_lift D p y (mem_piece.mp h.1)] at hx
  exact (smul_eq_zero.mp hx).resolve_right y0

variable [Finite σ]

lemma stable (N : ℕ) :
    ∃ D ≥ N, ∀ p : MvPolynomial σ K, p.totalDegree ≤ N →
      (p ∈ H.ideal ↔ p ∈ blind (T.moment D) (H.U D)) := by
  have h : (piece σ K N ⊓ iSup H.rel).FG :=
    Module.Finite.iff_fg.mp (finiteDimensional_of_le inf_le_left)
  rw [fg_iff_compact, isCompactElement_iff_le_of_directed_sSup_le] at h
  obtain ⟨_,⟨n,rfl⟩,hn⟩ := h _ (Set.range_nonempty H.rel)
    H.rel_mono.directed_le.directedOn_range inf_le_right
  refine ⟨max n N, le_max_right .., fun p hp =>
    ⟨fun h => (H.rel_mono (le_max_left n N) (hn ⟨mem_piece.mpr hp, h⟩)).2,
     fun h => H.mem_ideal.mpr ⟨_, mem_piece.mpr (hp.trans (le_max_right ..)), h⟩⟩⟩

open Module

include H in
/-- The abstract contradiction in a frame tower. -/
theorem contradiction [Fintype d] {a : ℝ} (hsa : s < a)
    (semi : ∀ L : Submodule K (d → K), a * finrank K L ≤ B.cost L) :
    False := by
  obtain ⟨t,n,F,N,anti,start,last,mul,small⟩ :=
    boundary_data T.b T.center H.ideal H.vanishes
      (mul_nonneg (loss_nonneg d a T.m) (Nat.cast_nonneg (Fintype.card d)))
      (sub_pos.mpr hsa)
  let W := piece σ K n
  let V := piece σ K (n + T.b)
  have wv : W ≤ V := piece_mono (Nat.le_add_right ..)
  obtain ⟨D,leD,stable⟩ := H.stable (n + T.b + t.totalDegree)
  let E := T.moment D ∘ₗ LinearMap.mulRight K t
  have shift {p} (h : p ∈ V) : (p * t).totalDegree ≤ n + T.b + t.totalDegree :=
    (totalDegree_mul p t).trans (Nat.add_le_add_right (mem_piece.mp h) _)
  have eq : V ⊓ (colon H.ideal {t}).restrictScalars K =
      V ⊓ blind E (H.U D) := by
    ext p
    exact and_congr_right fun hp =>
      mem_colon_singleton.trans (stable _ (shift hp))
  rw [eq] at last small
  apply small.not_ge
  apply flag_estimate (T.stage D) B hsa.le (H.largest D) semi
    (T.low D) E V W wv F anti start last
  intro i p hp hpw L blind'
  apply T.filtered D L (p * t) ((shift (wv hpw)).trans leD)
  intro q deg van
  rw [mul_right_comm]
  exact (mem_blind E).mp (blind' (mul i p hp hpw q (mem_piece.mpr deg) van))

end Hulls
end Tower
end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Proof
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Frames

open Arith Matrix Module PolyAction MvPolynomial OAI.NumberTheory.Transcendence.CurvePeriods.Frames.Dist

variable {K d σ : Type} [Field K]
  [Fintype d] [DecidableEq d]
  [Fintype σ] [DecidableEq σ]

/-! ## Local construction -/

namespace Encoding

variable {L : Type} [Field L] [Algebra K L]
  {x : σ → K} {T : Matrix σ σ L} {B : Matrix d d L} {w : d → ℝ}
  (e : Encoding x T B w) {n : ℕ}

/-- Desired test flag. For convenience also asserts that all the
supplied rows (except at the floor weight) are literally among the
generators of the flag. -/
structure Shows (F : Tests K L (Dist d σ n K)) : Prop where
  spans : F.Spans
  selected (k) : F.wt k = e.m ∨
    ∃ j q, e.δ + q.totalDegree ≤ n ∧ F.wt k = w j ∧
      F.row k = series T (e.P j) n q
  full (j q) : e.δ + q.totalDegree ≤ n →
    series T (e.P j) n q ∈ F.flag (w j)

lemma full_extend (F : Tests K L (Dist d σ n K)) (j : d) {a : ℕ}
    (h : ∀ m : Mon σ a,
      series T (e.P j) n (move T (mono (K := K) m)) ∈ F.flag (w j))
    {q} (dq : q.totalDegree ≤ a) :
    series T (e.P j) n q ∈ F.flag (w j) :=
  mem_of_move K T e.unit ((F.flag (w j)).comap (series T (e.P j) n)) h dq

lemma show_by_greedy (big : e.δ ≤ n) :
    ∃ G : Framing K (d × Mon σ n), e.Shows (G.tests (block d T n)) := by
  let H := block d T n
  let M := d × Mon σ n
  let J := (d × Mon σ (n - e.δ)) ⊕ M
  let r : Matrix J M K :=
    of (Sum.elim
      (fun jm im => coeffVec n (e.P jm.1 im.1 * mono jm.2) im.2)
      (1 : Matrix M M K))
  let wt : J → ℝ := Sum.elim (fun jm => w jm.1) (fun _ => e.m)
  let U := r.map (algebraMap K L) * H
  let A := Tests.ofMatrix K U wt
  have hu : IsUnit H := unit_block T e.unit
  have base : U.submatrix Sum.inr id = H := by
    change (1 : Matrix M M K).map (algebraMap K L) * H = _
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have spans : A.Spans := by
    have h₀ : (A.sub Sum.inr).Spans :=
      Tests.ofMatrix_spans K (M := U.submatrix Sum.inr id)
        (base.symm ▸ linearIndependent_rows_of_isUnit hu) (wt ∘ Sum.inr)
    apply top_unique
    rw [← h₀]
    exact Submodule.span_mono (Set.range_comp_subset_range Sum.inr A.row)
  have le {a b} (ha : a ≤ e.δ) (hb : b ≤ n - e.δ) : a + b ≤ n := by omega
  have row (j m) : A.row (Sum.inl (j,m)) = series T (e.P j) n (move T (mono (K := K) m)) :=
    row_series _ _ wt r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m)))
      (fun _ _ => rfl)
  obtain ⟨G, sel, full⟩ := Framing.greedy H r wt spans
  refine ⟨G, G.spans H hu, ?_, ?_⟩
  · intro k
    obtain ⟨(⟨j,m⟩ | _), wt_eq, row_eq⟩ := sel k
    · exact .inr ⟨j, _, le le_rfl (deg_move T (degree_mono m)), wt_eq,
        row_eq.trans (row j m)⟩
    · exact .inl wt_eq
  · intro j q deg
    refine full_extend e _ j (a := n - e.δ) ?_ (by omega)
    intro m
    rw [← row]
    exact full (Sum.inl (j,m))

lemma show_system (big : e.δ ≤ n) :
    ∃ G : Framing K (d × Mon σ n), e.Shows (G.tests (block d T n)) ∧
      (e.Plain → G.IsRepeated) := by
  by_cases plain : e.Plain
  swap
  · obtain ⟨G,h⟩ := show_by_greedy e big
    exact ⟨G,h,fun absurd => (plain absurd).elim⟩
  obtain ⟨-, δz, R, eqB, const⟩ := plain
  let C₀ : Framing K d := ⟨R, Framing.unit_from_ext (eqB.symm ▸ e.unitB), w⟩
  let G := C₀.copies (Mon σ n)
  let F := G.tests (block d T n)
  have le {a b} (ha : a ≤ e.δ) (hb : b ≤ n) : a + b ≤ n := by omega
  have row (j m) : F.row (j,m) = series T (e.P j) n (move T (mono (K := K) m)) := by
    refine row_series _ _ G.wt G.r _ _
      (fun i => (totalDegree_mul _ _).trans (le (e.deg j i) (degree_mono m))) ?_
    intro i m'
    change R j i * (1 : Matrix (Mon σ n) (Mon σ n) K) m m' = _
    simp [Matrix.one_apply, coeffVec_apply, const, coeff_C_mul, mono, coeff_monomial,
      Mon.val_injective.eq_iff]
  refine ⟨G, ⟨G.spans _ (unit_block T e.unit), ?_, ?_⟩, fun _ => ⟨C₀,rfl⟩⟩
  · rintro ⟨j,m⟩
    exact .inr ⟨j, _, le le_rfl (deg_move T (degree_mono m)), rfl, row j m⟩
  · intro j q deg
    refine full_extend e F j (a := n) ?_ (by omega)
    intro m
    rw [← row]
    exact F.row_mem_flag (j,m)

/-! ## Profile properties -/

lemma atom_center (j) (q : MvPolynomial σ L) (deg : e.δ + q.totalDegree ≤ n) :
    (series T (e.P j) n q).comp (atom n x) =
      (MvPolynomial.eval (algebraMap K L ∘ x) q * e.s) • (Tests.ofMatrix K B w).row j := by
  apply LinearMap.ext
  intro a
  rw [LinearMap.comp_apply, series_atom _ _ _
    (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
    LinearMap.smul_apply, Tests.ofMatrix_apply, mulVec, dotProduct, smul_eq_mul, mul_assoc]
  simp_rw [e.eval, mul_assoc, ← Finset.mul_sum]

namespace Shows

variable {e} {F : Tests K L (Dist d σ n K)}

lemma low (h : e.Shows F) (k) : e.m ≤ F.wt k := by
  rcases h.selected k with eq | ⟨j, _, _, eq, _⟩
  · exact eq.ge
  · rw [eq]; exact e.low j

lemma pulls_atom (h : e.Shows F) :
    (Tests.ofMatrix K B w).Pulls F (atom n x) := by
  intro k
  rcases h.selected k with eq | ⟨j, q, deg, eq, row⟩
  · have span := Tests.ofMatrix_spans K (linearIndependent_rows_of_isUnit e.unitB) w
    rw [eq, span.flag_eq_top e.low]
    exact Submodule.mem_top
  · rw [row, atom_center e j q deg, eq]
    exact Submodule.smul_mem _ _ ((Tests.ofMatrix K B w).row_mem_flag j)

lemma pulls_shift (h : e.Shows F) {n' : ℕ} {F' : Tests K L (Dist d σ n' K)}
    (h' : e.Shows F') (r : MvPolynomial σ K) (dr : n + r.totalDegree ≤ n') :
    F'.Pulls F (shift n n' r) := by
  intro k
  rcases h.selected k with eq | ⟨j, q, deg, eq, row⟩
  · rw [eq, h'.spans.flag_eq_top h'.low]
    exact Submodule.mem_top
  · rw [row, series_shift _ _ _ (fun i => (Nat.add_le_add_right (e.deg j i) _).trans deg),
      eq]
    refine h'.full _ _ ((Nat.add_le_add_left (totalDegree_mul _ _) _).trans ?_)
    rw [← Nat.add_assoc]
    exact (Nat.add_le_add deg (deg_ex le_rfl)).trans dr

lemma pulls_moment (h : e.Shows F) {p : MvPolynomial σ K} (dp : e.δ + p.totalDegree ≤ n)
    {V : Submodule K (Dist d σ n K)}
    (blind : ∀ q : MvPolynomial σ K, q.totalDegree ≤ e.δ → MvPolynomial.eval x q = 0 →
      ∀ y ∈ V, moment n (p * q) y = 0) :
    (F.restrict V).Pulls (Tests.ofMatrix K B w) ((moment n p).comp V.subtype) := by
  have eq : (shift e.δ n p).comp V.subtype =
      (atom e.δ x).comp ((moment n p).comp V.subtype) := by
    apply LinearMap.ext
    intro y
    exact freeze (fun q dq van => blind q dq van y y.property)
  intro j
  have ex := atom_center (n := e.δ) e j 1 (by simp)
  rw [map_one (MvPolynomial.eval _), one_mul] at ex
  apply (Submodule.smul_mem_iff _ e.ne).mp
  rw [← LinearMap.smul_comp, ← ex, LinearMap.comp_assoc, ← eq, ← LinearMap.comp_assoc,
    series_shift T (e.P j) 1 (fun i => by simpa using e.deg j i), one_mul]
  exact (F.pulls_restrict V).mem (h.full _ _ ((Nat.add_le_add_left (deg_ex le_rfl) _).trans dp))

end Shows
end Encoding

/-! ## Construction of the tower -/

variable [NumberField K] {i : RootI K} {A : CmpFamily K} {S : Marks K}

lemma exists_tower [GeometryResults] (ha : A.Converges i S)
    (B : BasisSystem S d) (h : B.toTest.DefinedOver (A.coeff i S)) :
    ∃ (τ : Type) (_ : Finite τ), Nonempty (Tower τ B.toTest) := by
  obtain ⟨p, e, plain⟩ := exists_encodings B h
  obtain ⟨b,hb⟩ := Finite.exists_le (fun v => (e v).δ)
  let shape := fun D => d × Mon p.shape (b + D)
  have one (D) : ∃ F : TestSystem S (shape D),
      F.Converges ∧ ∀ v, (e v).Shows (F.test v) := by
    choose G shows repeated using
      fun v => (e v).show_system ((hb v).trans (Nat.le_add_right b D))
    refine ⟨_, Framing.stages_converge i ha (poly p.c (b + D)) (poly_mem p.mem _) G
      (fun t => repeated _ (plain t)), ?_⟩
    intro v
    rw [Framing.stages_test, poly_here]
    exact shows v
  choose stage cvg shows using one
  refine ⟨p.shape, inferInstance, ⟨{
    center := p.x
    b := b
    shape := shape
    m v := (e v).m
    stage := stage
    low D v := (shows D v).low
    cvg := cvg
    moment D := moment (b + D)
    lift D := atom (b + D) p.x
    pulls D v := (shows D v).pulls_atom
    at_lift D q y deg := moment_atom (deg.trans (Nat.le_add_left ..)) p.x y
    transition := ?_
    filtered D V q deg van v := (shows D v).pulls_moment (Nat.add_le_add (hb v) deg)
      (fun r dr => van r (dr.trans (hb v)))
  }⟩⟩
  intro D D' r dr
  exact ⟨shift (b + D) (b + D') r,
    fun v => (shows D v).pulls_shift (shows D' v) r (by omega),
    fun q deg y => (moment_shift (deg.trans (Nat.le_add_left ..)) r y).symm⟩

/-! ## Conclusion -/

open Filter

omit [Fintype σ] [DecidableEq σ] [DecidableEq d] in
lemma Tower.exists_hulls [GeometryResults] {B : TestSystem S d} (T : Tower σ B)
    (s : ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (x : ℕ → d → K)
    (hx : ∀ n, x n ≠ 0) (low : ∀ n, B.ht (t n) (x n) ≤ s * t n) :
    Nonempty (T.Hulls s) := by
  choose U largest stable using
    fun D => GeometryResults.stableHull (T.stage D) (T.cvg D) s
  refine ⟨{
    U := U
    largest := largest
    natural hf y hy := (stable _).natural (stable _) hf ⟨y, hy, rfl⟩
    central := ?_
  }⟩
  intro D
  obtain ⟨δ, hd, hup⟩ := (stable D).upper
  have map := (T.pulls D).eventually_map_low (lt_add_of_pos_right s hd)
  obtain ⟨n, mapn, up⟩ := (ht.eventually (map.and hup)).exists
  exact ⟨x n, hx n, up (mapn ⟨x n, TestSystem.mem_low (low n), rfl⟩)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Frames

namespace OAI.NumberTheory.Transcendence.CurvePeriods

theorem FrameTransfer.assemblyStep [GeometryResults] : FrameTransfer := by
  intro K _ _ i A S ha
  classical
  by_contra no
  obtain ⟨d, _, B, t, x, s, a, defB, lt, semi, ht, -, hx, low⟩ :=
    GeometryResults.semistable _ no
  obtain ⟨_, _, ⟨T⟩⟩ := Frames.exists_tower ha B defB
  obtain ⟨H⟩ := T.exists_hulls s ht x hx low
  exact H.contradiction lt semi

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
