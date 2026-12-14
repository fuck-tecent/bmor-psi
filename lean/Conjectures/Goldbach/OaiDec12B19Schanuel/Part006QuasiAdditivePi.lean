import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Topology.Instances.Real.Lemmas
import Conjectures.Goldbach.OaiDec12B19Schanuel.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.Analysis.MatrixNorm
section

/-!
# Rectangular Hilbert operator norm

Additional operations (tensor, blocks, projections).
-/

section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open WithLp
open Matrix

namespace OAI.Analysis.MatrixNorm

variable {K m n p q : Type*} [RCLike K]
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

variable [DecidableEq n] [DecidableEq q]

lemma l2_opNorm_le_iff {A : Matrix m n K} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x, ‖toLp 2 (A *ᵥ x)‖ ≤ r * ‖toLp 2 x‖ := by
  refine ⟨fun h x => (l2_opNorm_mulVec A (toLp 2 x)).trans
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)), fun h => ?_⟩
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hr fun x => h x.ofLp

lemma l2_opNorm_le_iff_sq {A : Matrix m n K} {r : ℝ} (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x, ∑ i, ‖(A *ᵥ x) i‖ ^ 2 ≤ r ^ 2 * ∑ j, ‖x j‖ ^ 2 := by
  rw [l2_opNorm_le_iff hr]
  apply forall_congr'
  intro x
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _)), mul_pow,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]

lemma l2_opNorm_one_le : ‖(1 : Matrix n n K)‖ ≤ 1 :=
  (l2_opNorm_le_iff zero_le_one).mpr <| by simp

lemma l2_opNorm_rows_le {f : p → m} (hf : Function.Injective f) (A : Matrix m n K) :
    ‖A.submatrix f id‖ ≤ ‖A‖ := by
  refine (l2_opNorm_le_iff_sq (norm_nonneg A)).mpr fun x => LE.le.trans ?_
    ((l2_opNorm_le_iff_sq (norm_nonneg A)).mp le_rfl x)
  classical
  exact (Finset.sum_image (f := fun i => ‖(A *ᵥ x) i‖ ^ 2) hf.injOn).symm.le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _)

lemma l2_opNorm_cols_le {f : q → n} (hf : Function.Injective f) (A : Matrix m n K) :
    ‖A.submatrix id f‖ ≤ ‖A‖ := by
  classical
  rw [← l2_opNorm_conjTranspose A, ← l2_opNorm_conjTranspose (A.submatrix _ _),
    conjTranspose_submatrix]
  exact l2_opNorm_rows_le hf Aᴴ

lemma l2_opNorm_submatrix_le {f : p → m} {g : q → n}
    (hf : Function.Injective f) (hg : Function.Injective g) (A : Matrix m n K) :
    ‖A.submatrix f g‖ ≤ ‖A‖ :=
  (l2_opNorm_rows_le hf (A.submatrix id g)).trans (l2_opNorm_cols_le hg A)

lemma l2_opNorm_submatrix_equiv (e : p ≃ m) (f : q ≃ n) (A : Matrix m n K) :
    ‖A.submatrix e f‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_submatrix_le e.injective f.injective A) ?_
  simpa using l2_opNorm_submatrix_le e.symm.injective f.symm.injective (A.submatrix e f)

lemma l2_opNorm_reindex (e : m ≃ p) (f : n ≃ q) (A : Matrix m n K) :
    ‖reindex e f A‖ = ‖A‖ :=
  l2_opNorm_submatrix_equiv e.symm f.symm A

lemma l2_opNorm_blockDiagonal' {ι : Type*} {a b : ι → Type*}
    [Fintype ι] [∀ i, Fintype (a i)] [∀ i, Fintype (b i)]
    [DecidableEq ι] [∀ i, DecidableEq (b i)]
    (M : (i : ι) → Matrix (a i) (b i) K) :
    ‖blockDiagonal' M‖ = ‖M‖ := by
  refine le_antisymm ((l2_opNorm_le_iff_sq (norm_nonneg _)).mpr fun x => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    let y : b i → K := fun k => x ⟨i,k⟩
    have eq (j) : (blockDiagonal' M *ᵥ x) ⟨i,j⟩ = (M i *ᵥ y) j := by
      simp only [mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single i]
      · simp [y]
      · intro k _ h
        simp [blockDiagonal'_apply_ne _ _ _ h.symm]
      · simp
    simp_rw [eq]
    exact (l2_opNorm_le_iff_sq (norm_nonneg M)).mp (norm_le_pi_norm M i) y
  · have : M i = (blockDiagonal' M).submatrix (Sigma.mk i) (Sigma.mk i) := by ext; simp
    rw [this]
    exact l2_opNorm_submatrix_le (sigma_mk_injective) (sigma_mk_injective) _

lemma l2_opNorm_blockDiagonal (M : q → Matrix m n K) :
    ‖blockDiagonal M‖ = ‖M‖ := by
  rw [← blockDiagonal'_submatrix_eq_blockDiagonal]
  exact (l2_opNorm_submatrix_equiv
    ((Equiv.prodComm m q).trans (Equiv.sigmaEquivProd q m).symm)
    ((Equiv.prodComm n q).trans (Equiv.sigmaEquivProd q n).symm)
    _).trans (l2_opNorm_blockDiagonal' M)

lemma l2_opNorm_kronecker_le (A : Matrix m n K) (B : Matrix p q K) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [← show (A ⊗ₖ (1 : Matrix p p K)) * ((1 : Matrix n n K) ⊗ₖ B) = A ⊗ₖ B from
    (mul_kronecker_mul ..).symm.trans (by rw [Matrix.mul_one,Matrix.one_mul])]
  refine (l2_opNorm_mul ..).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
  · rw [kronecker_one, l2_opNorm_blockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl
  · rw [one_kronecker, l2_opNorm_reindex, l2_opNorm_blockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl

lemma l2_opNorm_mul_le {A : Matrix m n K} {c d : ℝ} (hd : 0 ≤ d)
    (h : ∀ x, ‖toLp 2 (A *ᵥ x)‖ * c ≤ d * ‖toLp 2 x‖) : ‖A‖ * c ≤ d := by
  rcases le_or_gt c 0 with hc | hc
  · exact (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) hc).trans hd
  refine (le_div_iff₀ hc).mp ((l2_opNorm_le_iff (by positivity)).mpr ?_)
  intro x
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hc).mpr (h x)

lemma norm_entry_le_l2_opNorm (A : Matrix m n K) (i j) : ‖A i j‖ ≤ ‖A‖ := by
  refine (PiLp.norm_apply_le (toLp 2 (A.col j)) i).trans ?_
  have := (l2_opNorm_le_iff (norm_nonneg A)).mp le_rfl (Pi.single j 1)
  rw [mulVec_single_one] at this
  simpa using this

lemma l2_opNorm_single [DecidableEq m] (i : m) (j : n) (c : K) :
    ‖single i j c‖ = ‖c‖ := by
  refine le_antisymm ((l2_opNorm_le_iff (norm_nonneg _)).mpr fun x => ?_) ?_
  · rw [single_mulVec]
    change ‖(PiLp.single 2 i (c * x j) : EuclideanSpace K m)‖ ≤ _
    simpa using mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (toLp 2 x) j) (norm_nonneg c)
  · simpa using norm_entry_le_l2_opNorm (single i j c) i j

lemma l2_opNorm_le_sum_norm (A : Matrix m n K) : ‖A‖ ≤ ∑ i, ∑ j, ‖A i j‖ := by
  classical
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ => (l2_opNorm_single ..).le

lemma l2_opNorm_le_of_entry (A : Matrix m n K) {C : ℝ} (h : ∀ i j, ‖A i j‖ ≤ C) :
    ‖A‖ ≤ Fintype.card m * Fintype.card n * C := by
  simpa [mul_assoc] using (l2_opNorm_le_sum_norm A).trans <|
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

lemma l2_opNorm_fromRows (A : Matrix m n K) (B : Matrix p n K) :
    ‖fromRows A B‖ ≤ ‖A‖ + ‖B‖ := by
  refine (l2_opNorm_le_iff_sq (by positivity)).mpr fun x => ?_
  rw [fromRows_mulVec, Fintype.sum_sum_type]
  refine (add_le_add
    ((l2_opNorm_le_iff_sq (norm_nonneg A)).mp le_rfl x)
    ((l2_opNorm_le_iff_sq (norm_nonneg B)).mp le_rfl x)).trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg A,norm_nonneg B])
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma l2_opNorm_fromCols (A : Matrix m n K) (B : Matrix m q K) :
    ‖fromCols A B‖ ≤ ‖A‖ + ‖B‖ := by
  classical
  rw [← l2_opNorm_conjTranspose _, ← l2_opNorm_conjTranspose A, ← l2_opNorm_conjTranspose B,
    conjTranspose_fromCols_eq_fromRows_conjTranspose]
  exact l2_opNorm_fromRows ..

lemma l2_opNorm_fromBlocks (A : Matrix m n K) (B : Matrix m q K) (C : Matrix p n K)
    (D : Matrix p q K) :
    ‖fromBlocks A B C D‖ ≤ (‖A‖ + ‖B‖) + (‖C‖ + ‖D‖) := by
  rw [← fromRows_fromCols_eq_fromBlocks]
  exact (l2_opNorm_fromRows ..).trans
    (add_le_add (l2_opNorm_fromCols ..) (l2_opNorm_fromCols ..))

end OAI.Analysis.MatrixNorm

namespace Matrix

export OAI.Analysis.MatrixNorm
  (l2_opNorm_le_iff l2_opNorm_le_iff_sq l2_opNorm_one_le l2_opNorm_rows_le l2_opNorm_cols_le
    l2_opNorm_submatrix_le l2_opNorm_submatrix_equiv l2_opNorm_reindex l2_opNorm_blockDiagonal'
    l2_opNorm_blockDiagonal l2_opNorm_kronecker_le l2_opNorm_mul_le norm_entry_le_l2_opNorm
    l2_opNorm_single l2_opNorm_le_sum_norm l2_opNorm_le_of_entry l2_opNorm_fromRows
    l2_opNorm_fromCols l2_opNorm_fromBlocks)

end Matrix

end
end

-- OAI.Analysis.RealGerm
section

/-!
# Real germs modulo infinitesimal errors

Along an ultrafilter, real germs form an ordered field. The map `trim` chooses
representatives modulo functions tending to zero. It fixes constants, is
linear and monotone, and preserves maxima and absolute values.
-/

section
noncomputable section

namespace OAI.Analysis

open Filter Topology

/-- Ordered field of real germs. -/
def RealGerm {ι : Type*} (U : Ultrafilter ι) := Germ (U : Filter ι) ℝ

variable {ι : Type*} (U : Ultrafilter ι)

abbrev realGermField : Field (RealGerm U) := inferInstanceAs (Field (Germ _ _))
abbrev realGermLinearOrder : LinearOrder (RealGerm U) := inferInstanceAs (LinearOrder (Germ _ _))
instance fieldsch1911p0 : OAI.schProjectionType (@realGermField) := @realGermField
instance fieldsch1911p1 : OAI.schProjectionType (@realGermLinearOrder) := @realGermLinearOrder
instance : IsStrictOrderedRing (RealGerm U) := inferInstanceAs (IsStrictOrderedRing (Germ _ _))

def RealGerm.seq : (ι → ℝ) →+* RealGerm U := Germ.coeRingHom (R := ℝ) (U : Filter ι)

abbrev realGermAlgebra : Algebra ℝ (RealGerm U) := ((RealGerm.seq U).comp (algebraMap ℝ (ι → ℝ))).toAlgebra

instance fieldsch1911p2 : OAI.schProjectionType (@realGermAlgebra) := @realGermAlgebra
private theorem strictMono_const : StrictMono (algebraMap ℝ (RealGerm U)) :=
  fun _ _ h => Germ.const_lt (φ := U) h

instance : IsStrictOrderedModule ℝ (RealGerm U) where
  smul_lt_smul_of_pos_left _ h _ _ l := by
    simpa only [Algebra.smul_def] using
      mul_lt_mul_of_pos_left l (by simpa using strictMono_const U h)
  smul_lt_smul_of_pos_right _ h _ _ l := by
    simpa only [Algebra.smul_def] using mul_lt_mul_of_pos_right (strictMono_const U l) h

private def RealGerm.seqAlg : (ι → ℝ) →ₐ[ℝ] RealGerm U where
  __ := RealGerm.seq U
  commutes' _ := rfl

theorem RealGerm.seq_const (c : ℝ) : seq U (fun _ => c) = algebraMap ℝ _ c := (seqAlg U).commutes c

variable {U} {f g : ι → ℝ}

theorem RealGerm.seq_lt :
    seq U f < seq U g ↔ ∀ᶠ i in U, f i < g i := Germ.coe_lt (φ := U) (f := f) (g := g)
theorem RealGerm.seq_le :
    seq U f ≤ seq U g ↔ ∀ᶠ i in U, f i ≤ g i := Germ.coe_le (l := (U : Filter ι)) (f := f) (g := g)

variable (U) in
private theorem exists_trim :
    ∃ t : (ι → ℝ) →ₗ[ℝ] RealGerm U,
      (∀ c, t (fun _ => c) = algebraMap ℝ _ c) ∧
      (∀ f, Tendsto f U (𝓝 0) → t f = 0) ∧
      (∀ f ε, 0 < ε → |RealGerm.seq U f - t f| < algebraMap ℝ _ ε) := by
  let q : Submodule ℝ (ι → ℝ) := zeroAtFilterSubmodule ℝ U
  let c := Algebra.linearMap ℝ (ι → ℝ)
  have dis : Disjoint (LinearMap.range c) q := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, rfl⟩ (h : Tendsto _ _ _)
    have : x = 0 := tendsto_nhds_unique tendsto_const_nhds h
    simp [this]
  obtain ⟨p, cp, hpq⟩ := dis.exists_isCompl
  let s := p.projection q hpq
  refine ⟨(RealGerm.seqAlg U).toLinearMap.comp s, ?_, ?_, ?_⟩
  · intro x
    have h : s (c x) = c x := Submodule.projection_apply_left hpq ⟨_, cp ⟨x,rfl⟩⟩
    exact congrArg (RealGerm.seq U) h
  · intro f h
    have : s f = 0 := (Submodule.projection_apply_eq_zero_iff hpq).2 h
    simp [this]
  · intro f ε h
    change |RealGerm.seq U f - RealGerm.seq U (s f)| < _
    have hx : Tendsto (f - s f) U (𝓝 0) := Submodule.sub_projection_mem hpq f
    rw [← map_sub, abs_lt]
    exact ⟨(RealGerm.seq_lt (f := fun _ => -ε)).mpr (hx.eventually (lt_mem_nhds (neg_lt_zero.mpr h))),
      (RealGerm.seq_lt (g := fun _ => ε)).mpr (hx.eventually (gt_mem_nhds h))⟩

variable (U)

def trimLinear : (ι → ℝ) →ₗ[ℝ] RealGerm U := (exists_trim U).choose

/-- Trimming: linearly project a real sequence along infinitesimals, fixing constants.
A finer choice of projection should be immaterial. -/
def trim (x : ι → ℝ) := trimLinear U x

@[simp] theorem trim_const (c : ℝ) :
    trim U (fun _ => c) = algebraMap ℝ _ c := by
  simpa [trim, trimLinear] using (exists_trim U).choose_spec.1 c

variable (f g)
theorem trim_add : trim U (fun i => f i + g i) = trim U f + trim U g :=
  map_add (trimLinear U) f g
theorem trim_neg : trim U (fun i => - f i) = - trim U f :=
  map_neg (trimLinear U) f
theorem trim_sub : trim U (fun i => f i - g i) = trim U f - trim U g :=
  map_sub (trimLinear U) f g
theorem trim_const_mul (c : ℝ) :
    trim U (fun i => c * f i) = algebraMap ℝ _ c * trim U f := by
  rw [← Algebra.smul_def]
  exact map_smul (trimLinear U) _ _
theorem trim_mul_const (c : ℝ) :
    trim U (fun i => f i * c) = trim U f * algebraMap ℝ _ c := by
  rw [mul_comm, ← trim_const_mul]
  simp only [mul_comm]

variable {U f g}

theorem trim_zero (h : Tendsto f U (𝓝 0)) : trim U f = 0 := by
  unfold trim trimLinear
  exact (exists_trim U).choose_spec.2.1 f h

theorem trim_close {ε : ℝ} (f) (h : 0 < ε) :
    |RealGerm.seq U f - trim U f| < algebraMap ℝ _ ε := by
  unfold trim trimLinear
  exact (exists_trim U).choose_spec.2.2 f ε h

theorem trim_pos_of_eventually {c : ℝ} (h : 0 < c) (hf : ∀ᶠ i in U, c ≤ f i) :
    0 < trim U f := by
  have h1 : algebraMap ℝ _ c ≤ RealGerm.seq U f := (RealGerm.seq_le (f := fun _ => c)).mpr hf
  linarith [(abs_lt.mp (trim_close (U := U) f h)).2]

theorem trim_pos_iff :
    0 < trim U f ↔ ∃ c > (0 : ℝ), ∀ᶠ i in U, c ≤ f i := by
  refine ⟨fun h => ?_, fun ⟨_, h, hf⟩ => trim_pos_of_eventually h hf⟩
  by_contra hn
  refine h.ne' (trim_zero ?_)
  rw [tendsto_order]
  constructor
  · intro b hb
    apply (RealGerm.seq_lt (f := fun _ => b)).mp
    have hh := (abs_lt.mp (trim_close (U := U) f (neg_pos.mpr hb))).1
    rw [map_neg, neg_neg] at hh
    change algebraMap ℝ _ b < RealGerm.seq U f
    linarith
  · intro b hb
    have : ¬ ∀ᶠ i in U, b ≤ f i := fun hf => hn ⟨b, hb, hf⟩
    simpa using Ultrafilter.eventually_not.mpr this

theorem trim_lt_iff :
    trim U f < trim U g ↔ ∃ c > (0 : ℝ), ∀ᶠ i in U, f i + c ≤ g i := by
  rw [← sub_pos, ← trim_sub, trim_pos_iff]
  simp [le_sub_iff_add_le']

theorem trim_le_iff :
    trim U f ≤ trim U g ↔ ∀ c > (0 : ℝ), ∀ᶠ i in U, f i < g i + c := by
  rw [← not_lt, trim_lt_iff]
  simp only [not_exists, not_and, ← Ultrafilter.eventually_not, not_le]

theorem trim_mono (h : ∀ᶠ i in U, f i ≤ g i) : trim U f ≤ trim U g :=
  trim_le_iff.mpr fun _ hc => h.mono fun _ hfg => hfg.trans_lt (lt_add_of_pos_right _ hc)

theorem trim_nonneg (h : ∀ᶠ i in U, 0 ≤ f i) : 0 ≤ trim U f := by
  simpa using trim_mono h

theorem trim_congr (h : ∀ᶠ i in U, f i = g i) : trim U f = trim U g :=
  le_antisymm (trim_mono (h.mono fun _ => le_of_eq)) (trim_mono (h.mono fun _ => ge_of_eq))

theorem trim_eq_zero_iff :
    trim U f = 0 ↔ Tendsto f U (𝓝 0) := by
  refine ⟨fun h => tendsto_order.mpr ⟨?_,?_⟩, trim_zero⟩
  · intro b hb
    have := trim_le_iff (f := fun _ => 0) (g := f) (U := U) |>.mp (by simp [h])
    simpa [← sub_eq_add_neg] using this _ (neg_pos.mpr hb)
  · simpa using trim_le_iff (g := fun _ => 0) (f := f) (U := U) |>.mp (by simp [h])

theorem trim_eq_iff :
    trim U f = trim U g ↔ Tendsto (fun i => f i - g i) U (𝓝 0) := by
  rw [← sub_eq_zero, ← trim_sub, trim_eq_zero_iff]

theorem trim_tendsto_iff {x : ℝ} :
    trim U f = algebraMap ℝ _ x ↔ Tendsto f U (𝓝 x) := by
  rw [← trim_const, trim_eq_iff, tendsto_sub_nhds_zero_iff]

theorem trim_gap (h : ∀ ε > (0 : ℝ), trim U f ≤ trim U g + algebraMap ℝ _ ε) :
    trim U f ≤ trim U g := by
  apply trim_le_iff.mpr
  intro c hc
  have hc' := h _ (half_pos hc)
  rw [← trim_const, ← trim_add] at hc'
  simpa [add_assoc] using trim_le_iff.mp hc' _ (half_pos hc)

/-- Decode a real in the image (arbitrary otherwise). -/
def RealGerm.toReal : RealGerm U → ℝ := Function.invFun (algebraMap ℝ _)

@[simp] theorem RealGerm.toReal_ofReal (x : ℝ) :
    RealGerm.toReal (U := U) (algebraMap ℝ _ x) = x :=
  Function.leftInverse_invFun (algebraMap_strictMono _).injective x

variable {a b : ℝ}

theorem trim_bounded
    (ha : algebraMap ℝ _ a ≤ trim U f) (hb : trim U f ≤ algebraMap ℝ _ b) :
    trim U f = algebraMap ℝ _ (trim U f).toReal := by
  rw [← trim_const] at ha hb
  have h : (U.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (a - 1) (b + 1)) := by
    rw [le_principal_iff]
    exact ((trim_le_iff.mp ha _ one_pos).and (trim_le_iff.mp hb _ one_pos)).mono
      fun _ hh => ⟨sub_le_iff_le_add.mpr hh.1.le, hh.2.le⟩
  obtain ⟨x,-,hx⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map f) h
  rw [trim_tendsto_iff.mpr (show Tendsto f U (𝓝 x) from hx), RealGerm.toReal_ofReal]

theorem tendsto_trim_bounded
    (ha : algebraMap ℝ _ a ≤ trim U f) (hb : trim U f ≤ algebraMap ℝ _ b) :
    Tendsto f U (𝓝 (trim U f).toReal) :=
  trim_tendsto_iff.mp (trim_bounded ha hb)

section

variable (U f g)

theorem trim_max :
    trim U (fun i => max (f i) (g i)) = max (trim U f) (trim U g) := by
  rcases le_total (RealGerm.seq U f) (RealGerm.seq U g) with h|h
  · exact (trim_congr ((RealGerm.seq_le.mp h).mono fun _ => max_eq_right)).trans
      (max_eq_right (trim_mono (RealGerm.seq_le.mp h))).symm
  · exact (trim_congr ((RealGerm.seq_le.mp h).mono fun _ => max_eq_left)).trans
      (max_eq_left (trim_mono (RealGerm.seq_le.mp h))).symm

theorem trim_abs :
    trim U (fun i => |f i|) = |trim U f| := by
  change trim U (fun i => max (f i) (-f i)) = max _ _
  rw [trim_max, trim_neg]

theorem trim_div_const (c : ℝ) :
    trim U (fun i => f i / c) = trim U f / algebraMap ℝ _ c := by
  simp only [div_eq_mul_inv, trim_mul_const, map_inv₀]

end

end OAI.Analysis
end
end
end

-- OAI.Analysis.TensorNorm
section

/-! # Multiplicativity of the operator norm for Kronecker products -/

section

open scoped Matrix Matrix.Norms.L2Operator Kronecker
open WithLp
open Matrix

namespace OAI.Analysis.TensorNorm

variable {K m n p q : Type*} [RCLike K]
variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

variable [DecidableEq n] [DecidableEq q]

open OAI.NumberTheory.Transcendence.Groups

lemma norm_toLp_vecTensor (x : m → K) (y : p → K) :
    ‖toLp 2 (vecTensor x y)‖ = ‖toLp 2 x‖ * ‖toLp 2 y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  simp [vecTensor, mul_pow, Finset.mul_sum]

lemma l2_opNorm_kronecker (A : Matrix m n K) (B : Matrix p q K) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  refine le_antisymm (l2_opNorm_kronecker_le A B) ?_
  refine l2_opNorm_mul_le (norm_nonneg _) fun x => ?_
  rw [mul_comm]
  refine l2_opNorm_mul_le (by positivity) fun y => ?_
  rw [mul_comm, ← norm_toLp_vecTensor, ← kronecker_mulVec_vecTensor, mul_assoc,
    ← norm_toLp_vecTensor]
  exact (l2_opNorm_le_iff (norm_nonneg _)).mp le_rfl _

end OAI.Analysis.TensorNorm

namespace Matrix

export OAI.Analysis.TensorNorm
  (norm_toLp_vecTensor l2_opNorm_kronecker)

end Matrix

end
end

-- OAI.Analysis.PermutationMatrix
section

/-!
# Rectangular permutation matrices (covariant)

Wrapper API for Mathlib's PEquiv permutation matrix; multiplication
on column vectors transports coordinates **forwards** as does
`Matrix.permMatrixHom`. In contrast, `Equiv.Perm.permMatrix` uses
the inverse convention.

The declarations are exported to `Equiv` for dot symbol.
-/

section
open Equiv Matrix
open scoped Matrix.Norms.L2Operator Kronecker

/-- Matrix of a bijection `m ≃ n`, transporting columns forwards. -/
def OAI.Analysis.PermutationMatrix.pmat {m n : Type*} [DecidableEq m]
    (R : Type*) [Zero R] [One R] (e : m ≃ n) : Matrix n m R :=
  e.symm.toPEquiv.toMatrix

namespace Equiv

export OAI.Analysis.PermutationMatrix (pmat)

end Equiv

namespace OAI.Analysis.PermutationMatrix

variable {R S m n k h : Type*} [DecidableEq m]

section

variable [Zero R] [One R]

lemma pmat_apply (e : m ≃ n) (i : n) (j : m) :
    e.pmat R i j = if e.symm i = j then 1 else 0 := by
  simp [pmat, eq_comm]

lemma pmat_apply' [DecidableEq n] (e : m ≃ n) (i : n) (j : m) :
    e.pmat R i j = if i = e j then 1 else 0 := by
  rw [pmat_apply]
  simp [e.symm_apply_eq]

@[simp] lemma pmat_refl : (Equiv.refl m).pmat R = 1 :=
  Matrix.permMatrix_refl

@[simp] lemma pmat_one : (1 : Perm m).pmat R = 1 := pmat_refl

@[simp] lemma pmat_transpose [DecidableEq n] (e : m ≃ n) :
    (e.pmat R)ᵀ = e.symm.pmat R := by
  rw [pmat, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm]
  rfl

end

section

variable [NonAssocSemiring R]

lemma pmat_mul [Fintype m] (e : m ≃ n) (A : Matrix m k R) :
    e.pmat R * A = A.submatrix e.symm id :=
  PEquiv.toMatrix_toPEquiv_mul _ _

lemma mul_pmat [Fintype n] (A : Matrix k n R) (e : m ≃ n) :
    A * e.pmat R = A.submatrix id e :=
  PEquiv.mul_toMatrix_toPEquiv _ _

lemma reindex_pmat [Fintype m] [Fintype h] [DecidableEq k]
    (e : m ≃ n) (f : h ≃ k) (A : Matrix m h R) :
    reindex e f A = e.pmat R * A * f.symm.pmat R := by
  rw [pmat_mul, mul_pmat]
  rfl

lemma pmat_mulVec [Fintype m] (e : m ≃ n) (v : m → R) :
    e.pmat R *ᵥ v = v ∘ e.symm :=
  PEquiv.toMatrix_toPEquiv_mulVec _ _

lemma pmat_trans [Fintype n] [DecidableEq n] (e : m ≃ n) (f : n ≃ k) :
    (e.trans f).pmat R = f.pmat R * e.pmat R := by
  rw [pmat_mul]
  ext
  rfl

lemma pmat_mul_perm [Fintype m] (e f : Perm m) :
    (e * f).pmat R = e.pmat R * f.pmat R :=
  pmat_trans _ _

@[simp] lemma pmat_mul_symm [Fintype m] [DecidableEq n] (e : m ≃ n) :
    e.pmat R * e.symm.pmat R = 1 := by rw [← pmat_trans]; simp

@[simp] lemma pmat_symm_mul [Fintype n] [DecidableEq n] (e : m ≃ n) :
    e.symm.pmat R * e.pmat R = 1 := pmat_mul_symm e.symm

lemma pmat_prodCongr [DecidableEq k] (e : m ≃ n) (f : k ≃ h) :
    (e.prodCongr f).pmat R = e.pmat R ⊗ₖ f.pmat R := by
  ext ⟨i, j⟩ ⟨a, b⟩
  by_cases him : e.symm i = a <;> simp [pmat_apply, Matrix.kroneckerMap_apply, him]

@[simp] lemma pmat_map [NonAssocSemiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (e : m ≃ n) (f : F) : (e.pmat R).map f = e.pmat S := by
  ext; simp [pmat_apply, apply_ite f]

@[simp] lemma pmat_conjTranspose [StarRing R] [DecidableEq n] (e : m ≃ n) :
    (e.pmat R)ᴴ = e.symm.pmat R := by
  rw [conjTranspose, pmat_transpose]
  ext
  simp [pmat_apply, apply_ite star]

end

@[simp] lemma det_pmat [CommRing R] [Fintype m] (e : Perm m) :
    (e.pmat R).det = Perm.sign e := by
  change ((e⁻¹).permMatrix R).det = _
  rw [det_permutation, Perm.sign_inv]

section

variable [RCLike R] [Fintype m] [Fintype n]

lemma norm_pmat_eq_norm_one (e : m ≃ n) :
    ‖e.pmat R‖ = ‖(1 : Matrix m m R)‖ := by
  rw [← Matrix.mul_one (e.pmat R), pmat_mul]
  exact l2_opNorm_submatrix_equiv e.symm (Equiv.refl _) _

lemma norm_pmat_le (e : m ≃ n) : ‖e.pmat R‖ ≤ 1 := by
  rw [norm_pmat_eq_norm_one]
  exact l2_opNorm_one_le

@[simp] lemma norm_pmat [Nonempty m] (e : m ≃ n) : ‖e.pmat R‖ = 1 := by
  rw [norm_pmat_eq_norm_one, norm_one]

end

end OAI.Analysis.PermutationMatrix

namespace Equiv

export OAI.Analysis.PermutationMatrix
  (pmat_apply pmat_apply' pmat_refl pmat_one pmat_transpose
    pmat_mul mul_pmat reindex_pmat pmat_mulVec pmat_trans
    pmat_mul_perm pmat_mul_symm pmat_symm_mul pmat_prodCongr pmat_map
    pmat_conjTranspose det_pmat norm_pmat_eq_norm_one norm_pmat_le norm_pmat)

end Equiv

end
end

-- OAI.Analysis.MatrixNorm.BlockDiagonal
section

/-!
# Block diagonal matrices with the block index first

Reindexing `Matrix.blockDiagonal` puts the block index in the first coordinate
of both the rows and columns. The ℓ² operator norm is the maximum of the
norms of the blocks.
-/

noncomputable section
namespace OAI.Analysis.MatrixNorm

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {ι X Y Z K : Type*} [DecidableEq ι]

/-- Diagonal blocks, indexing family on the left. -/
def rowBlockDiagonal [Zero K] (f : ι → Matrix X Y K) : Matrix (ι × X) (ι × Y) K :=
  reindex (Equiv.prodComm ..) (Equiv.prodComm ..) (blockDiagonal f)

lemma rowBlockDiagonal_apply [Zero K] (f : ι → Matrix X Y K) (x y) :
    rowBlockDiagonal f x y = if x.1 = y.1 then f x.1 x.2 y.2 else 0 :=
  blockDiagonal_apply ..

@[simp] lemma rowBlockDiagonal_same [Zero K] (f : ι → Matrix X Y K) (i x y) :
    rowBlockDiagonal f (i,x) (i,y) = f i x y := by
  simp [rowBlockDiagonal_apply]

lemma rowBlockDiagonal_const [MulZeroOneClass K] (A : Matrix X Y K) :
    rowBlockDiagonal (fun _ : ι => A) = 1 ⊗ₖ A :=
  (one_kronecker A).symm

lemma rowBlockDiagonal_one [Semiring K] [DecidableEq X] :
    rowBlockDiagonal (fun _ : ι => (1 : Matrix X X K)) = 1 := by
  rw [rowBlockDiagonal_const, one_kronecker_one]

lemma rowBlockDiagonal_add [AddZeroClass K] (f g : ι → Matrix X Y K) :
    rowBlockDiagonal (fun i => f i + g i) = rowBlockDiagonal f + rowBlockDiagonal g := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [rowBlockDiagonal_apply]
  split_ifs <;> simp

lemma rowBlockDiagonal_mul [Semiring K] [Fintype ι] [Fintype Y]
    (f : ι → Matrix X Y K) (g : ι → Matrix Y Z K) :
    rowBlockDiagonal (fun i => f i * g i) = rowBlockDiagonal f * rowBlockDiagonal g := by
  simp only [rowBlockDiagonal, blockDiagonal_mul, reindex_apply, submatrix_mul_equiv]

lemma l2_norm_rowBlockDiagonal [RCLike K] [Fintype ι] [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : ι → Matrix X Y K) : ‖rowBlockDiagonal f‖ = ‖f‖ := by
  rw [rowBlockDiagonal, l2_opNorm_reindex, l2_opNorm_blockDiagonal]

end OAI.Analysis.MatrixNorm

end
end

-- OAI.Analysis.UltrafilterScale
section

/-!
# Weighted evaluation along an ultrafilter

A scale weights each term of a real family before applying `trim` to its germ.
The resulting evaluation preserves sums and order.
-/

section
noncomputable section

namespace OAI.Analysis

open Filter Topology

/-- The ultrafilter and scale factor (e.g. 1/log k) for measuring lengths,
defects and squared distances. -/
structure Scale (ι : Type*) where
  U : Ultrafilter ι
  weight : ι → ℝ
  nonneg : ∀ i, 0 ≤ weight i

namespace Scale

variable {ι : Type*} (s : Scale ι)

/-- Take the weighted quantity; trim infinitesimals. -/
def eval (f : ι → ℝ) : RealGerm s.U := trim _ fun i => s.weight i * f i

variable (f g : ι → ℝ) (c : ℝ)

@[simp]
theorem eval_zero : s.eval (fun _ => 0) = 0 := by simp [eval]

theorem eval_add :
    s.eval (fun i => f i + g i) = s.eval f + s.eval g := by
  simp [eval, mul_add, trim_add]

theorem eval_neg :
    s.eval (fun i => -f i) = -s.eval f := by
  simp [eval, trim_neg]

theorem eval_sub :
    s.eval (fun i => f i - g i) = s.eval f - s.eval g := by
  simp [eval, mul_sub, trim_sub]

theorem eval_const_mul :
    s.eval (fun i => c * f i) = algebraMap ℝ _ c * s.eval f := by
  unfold eval
  rw [← trim_const_mul]
  simp [mul_left_comm]

theorem eval_mul_const :
    s.eval (fun i => f i * c) = s.eval f * algebraMap ℝ _ c := by
  simp [eval, ← mul_assoc, trim_mul_const]

theorem eval_div_const :
    s.eval (fun i => f i / c) = s.eval f / algebraMap ℝ _ c := by
  simp [div_eq_mul_inv, eval_mul_const]

theorem eval_abs :
    s.eval (fun i => |f i|) = |s.eval f| := by
  unfold eval
  rw [← trim_abs]
  simp [abs_mul, abs_of_nonneg, s.nonneg]

theorem eval_max :
    s.eval (fun i => max (f i) (g i)) = max (s.eval f) (s.eval g) := by
  unfold eval
  rw [← trim_max]
  congr 1
  ext i
  rw [mul_max_of_nonneg _ _ (s.nonneg i)]

variable {f g}

theorem eval_mono (h : ∀ᶠ i in s.U, f i ≤ g i) : s.eval f ≤ s.eval g :=
  trim_mono (h.mono fun i hi => mul_le_mul_of_nonneg_left hi (s.nonneg i))

theorem eval_nonneg (h : ∀ᶠ i in s.U, 0 ≤ f i) : 0 ≤ s.eval f :=
  trim_nonneg (h.mono fun i hi => mul_nonneg (s.nonneg i) hi)

theorem eval_congr (h : ∀ᶠ i in s.U, f i = g i) : s.eval f = s.eval g :=
  trim_congr (h.mono fun i hi => congrArg (s.weight i * ·) hi)

theorem eval_tendsto_iff {x : ℝ} :
    s.eval f = algebraMap ℝ _ x ↔ Tendsto (fun i => s.weight i * f i) s.U (𝓝 x) :=
  trim_tendsto_iff

theorem eval_eq_zero_iff :
    s.eval f = 0 ↔ Tendsto (fun i => s.weight i * f i) s.U (𝓝 0) :=
  trim_eq_zero_iff

end Scale
end OAI.Analysis
end
end
end

-- OAI.Analysis.MatrixNorm.InversePair
section

/-!
# Rectangular inverse pairs

Two matrices with opposite index types form an inverse pair when their
products in both orders are the appropriate identities. Such pairs compose
and act by linear equivalences. For square matrices they also give units.
-/

noncomputable section

namespace OAI.Analysis.MatrixNorm

open Matrix
open scoped Kronecker

variable {R S ι κ α β : Type*}

section
variable [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- The rectangular matrices `A`, `B` are mutually inverse. -/
structure InversePair [Semiring R] (A : Matrix ι κ R) (B : Matrix κ ι R) : Prop where
  right : A * B = 1
  left : B * A = 1

namespace InversePair

variable {A : Matrix ι κ R} {B : Matrix κ ι R}

section Semiring
variable [Semiring R]

lemma symm (h : InversePair A B) : InversePair B A where
  right := h.left
  left := h.right

lemma one : InversePair (1 : Matrix ι ι R) 1 where
  right := mul_one _
  left := mul_one _

lemma unique {C : Matrix κ ι R} (h : InversePair A B) (h' : InversePair A C) : B = C := by
  calc
    B = B * (A * C) := by rw [h'.right, Matrix.mul_one]
    _ = C := by rw [← Matrix.mul_assoc, h.left, Matrix.one_mul]

lemma card [InvariantBasisNumber R] (h : InversePair A B) :
    Fintype.card ι = Fintype.card κ :=
  square_of_invertible _ _ h.right h.left

lemma mul {C : Matrix κ α R} {D : Matrix α κ R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (A * C) (D * B) where
  right := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, h'.right, Matrix.one_mul, h.right]
  left := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, h.left, Matrix.one_mul, h'.left]

lemma map [Semiring S] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (h : InversePair A B) (f : F) : InversePair (A.map f) (B.map f) where
  right := by rw [← Matrix.map_mul, h.right, Matrix.map_one _ (map_zero f) (map_one f)]
  left := by rw [← Matrix.map_mul, h.left, Matrix.map_one _ (map_zero f) (map_one f)]

lemma conjTranspose [StarRing R] (h : InversePair A B) :
    InversePair Aᴴ Bᴴ where
  right := by rw [← conjTranspose_mul, h.left, conjTranspose_one]
  left := by rw [← conjTranspose_mul, h.right, conjTranspose_one]

lemma pmat (e : ι ≃ κ) : InversePair (e.pmat R) (e.symm.pmat R) where
  right := e.pmat_mul_symm
  left := e.pmat_symm_mul

lemma submatrix (h : InversePair A B) (e : α ≃ ι) (f : β ≃ κ) :
    InversePair (A.submatrix e f) (B.submatrix f e) where
  right := by rw [submatrix_mul_equiv, h.right, submatrix_one_equiv]
  left := by rw [submatrix_mul_equiv, h.left, submatrix_one_equiv]

lemma reindex (h : InversePair A B) (e : ι ≃ α) (f : κ ≃ β) :
    InversePair (Matrix.reindex e f A) (Matrix.reindex f e B) :=
  h.submatrix e.symm f.symm

lemma diagonal {a b : ι → R} (hr : ∀ i, a i * b i = 1) (hl : ∀ i, b i * a i = 1) :
    InversePair (Matrix.diagonal a) (Matrix.diagonal b) where
  right := by simp only [diagonal_mul_diagonal, hr, diagonal_one]
  left := by simp only [diagonal_mul_diagonal, hl, diagonal_one]

lemma blockDiagonal {X : α → Matrix ι κ R} {Y : α → Matrix κ ι R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (Matrix.blockDiagonal X) (Matrix.blockDiagonal Y) where
  right := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (h i).right)
  left := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun i => (h i).left)

lemma rowBlockDiagonal {X : α → Matrix ι κ R} {Y : α → Matrix κ ι R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (OAI.Analysis.MatrixNorm.rowBlockDiagonal X) (OAI.Analysis.MatrixNorm.rowBlockDiagonal Y) :=
  (blockDiagonal h).reindex _ _

lemma blockDiagonal' {m n : α → Type*}
    [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]
    [∀ i, DecidableEq (m i)] [∀ i, DecidableEq (n i)]
    {X : ∀ i, Matrix (m i) (n i) R} {Y : ∀ i, Matrix (n i) (m i) R}
    (h : ∀ i, InversePair (X i) (Y i)) :
    InversePair (Matrix.blockDiagonal' X) (Matrix.blockDiagonal' Y) where
  right := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).right)
  left := by
    rw [← blockDiagonal'_mul, ← blockDiagonal'_one]
    exact congrArg _ (funext fun i => (h i).left)

lemma fromBlocks {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (Matrix.fromBlocks A 0 0 C) (Matrix.fromBlocks B 0 0 D) where
  right := by simp [fromBlocks_multiply, h.right, h'.right]
  left := by simp [fromBlocks_multiply, h.left, h'.left]

lemma antiBlocks {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) :
    InversePair (Matrix.fromBlocks 0 A C 0) (Matrix.fromBlocks 0 D B 0) where
  right := by simp [fromBlocks_multiply, h.right, h'.right]
  left := by simp [fromBlocks_multiply, h.left, h'.left]

lemma bijective_mulVec (h : InversePair A B) : Function.Bijective A.mulVec :=
  let hr : Function.RightInverse B.mulVec A.mulVec :=
    fun x => by rw [mulVec_mulVec, h.right, one_mulVec]
  let hl : Function.LeftInverse B.mulVec A.mulVec :=
    fun x => by rw [mulVec_mulVec, h.left, one_mulVec]
  ⟨hl.injective, hr.surjective⟩

variable {X Y : Matrix ι ι R}

/-- Package a pair of inverse square matrices as a unit. -/
def toUnits (h : InversePair X Y) : (Matrix ι ι R)ˣ :=
  ⟨X, Y, h.right, h.left⟩

lemma units (u : (Matrix ι ι R)ˣ) : InversePair u.val (u⁻¹).val :=
  ⟨u.val_inv, u.inv_val⟩

lemma isUnit (h : InversePair X Y) : IsUnit X := h.toUnits.isUnit

lemma exists_iff : (∃ Y, InversePair X Y) ↔ IsUnit X := by
  refine ⟨fun ⟨_, h⟩ => h.isUnit, ?_⟩
  rintro ⟨u, rfl⟩
  exact ⟨_, units u⟩

lemma pow (h : InversePair X Y) (n : ℕ) : InversePair (X ^ n) (Y ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (one (R := R) (ι := ι))
  | succ n ih =>
    rw [pow_succ X, pow_succ' Y]
    exact ih.mul h

lemma of_right [IsStablyFiniteRing R] (h : X * Y = 1) : InversePair X Y :=
  ⟨h, mul_eq_one_comm.mp h⟩

lemma of_left [IsStablyFiniteRing R] (h : Y * X = 1) : InversePair X Y :=
  (of_right h).symm

end Semiring

section Ring
variable [Ring R]

lemma neg (h : InversePair A B) : InversePair (-A) (-B) where
  right := by simp [h.right]
  left := by simp [h.left]

lemma upper (X : Matrix ι κ R) :
    InversePair (Matrix.fromBlocks 1 X 0 1) (Matrix.fromBlocks 1 (-X) 0 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

lemma lower (X : Matrix κ ι R) :
    InversePair (Matrix.fromBlocks 1 0 X 1) (Matrix.fromBlocks 1 0 (-X) 1) where
  right := by simp [fromBlocks_multiply]
  left := by simp [fromBlocks_multiply]

end Ring

section CommSemiring
variable [CommSemiring R]

lemma transpose (h : InversePair A B) : InversePair Aᵀ Bᵀ where
  right := by rw [← transpose_mul, h.left, transpose_one]
  left := by rw [← transpose_mul, h.right, transpose_one]

lemma kronecker {C : Matrix α β R} {D : Matrix β α R}
    (h : InversePair A B) (h' : InversePair C D) : InversePair (A ⊗ₖ C) (B ⊗ₖ D) where
  right := by rw [← mul_kronecker_mul, h.right, h'.right, one_kronecker_one]
  left := by rw [← mul_kronecker_mul, h.left, h'.left, one_kronecker_one]

lemma smul {x y : R} (h : InversePair A B) (hxy : x * y = 1) :
    InversePair (x • A) (y • B) where
  right := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hxy, one_smul, h.right]
  left := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hxy, one_smul, h.left]

/-- Column-vector linear equivalence from mutually inverse matrices. -/
def linearEquiv (h : InversePair A B) : (κ → R) ≃ₗ[R] (ι → R) :=
  LinearEquiv.ofLinearMap A.mulVecLin B.mulVecLin
    (by rw [← mulVecLin_mul, h.right, mulVecLin_one])
    (by rw [← mulVecLin_mul, h.left, mulVecLin_one])

lemma linearEquiv_apply (h : InversePair A B) (x) :
    h.linearEquiv x = A *ᵥ x := rfl

lemma linearEquiv_symm_apply (h : InversePair A B) (x) :
    h.linearEquiv.symm x = B *ᵥ x := rfl

end CommSemiring

section CommRing
variable [CommRing R] {X Y : Matrix ι ι R}

lemma inv_eq (h : InversePair X Y) : X⁻¹ = Y :=
  Matrix.inv_eq_right_inv h.right

lemma of_isUnit (h : IsUnit X) : InversePair X X⁻¹ := by
  obtain ⟨B, h⟩ := exists_iff.mpr h
  rw [h.inv_eq]
  exact h

lemma of_det (h : IsUnit X.det) : InversePair X X⁻¹ :=
  of_isUnit ((isUnit_iff_isUnit_det _).mpr h)

end CommRing

end InversePair

end

/-- `InversePair` does not depend on the choice of `Fintype` or `DecidableEq` instances. -/
lemma InversePair.transfer [Semiring R] {A : Matrix ι κ R} {B : Matrix κ ι R}
    {u₁ u₂ : Fintype ι} {v₁ v₂ : Fintype κ}
    {r₁ r₂ : DecidableEq ι} {s₁ s₂ : DecidableEq κ}
    (h : @InversePair _ _ _ u₁ v₁ r₁ s₁ _ A B) :
    @InversePair _ _ _ u₂ v₂ r₂ s₂ _ A B := by
  rwa [Subsingleton.elim u₂ u₁, Subsingleton.elim v₂ v₁,
    Subsingleton.elim r₂ r₁, Subsingleton.elim s₂ s₁]

end OAI.Analysis.MatrixNorm

end
end

-- OAI.Analysis.QuasiAdditive
section

/-!
# Maps with negligible additive defect

A family of maps is thin when its images are eventually finite and their
logarithmic sizes vanish at the given scale. A family is quasi-additive if
its additivity defect is thin. Such families are closed under composition.
-/

noncomputable section

namespace OAI.Analysis

open Filter
open scoped Topology

namespace Scale

variable {ι : Type*} {s : Scale ι}
variable {W : ι → Type*} {X : ι → Type*} {Y : ι → Type*} {Z : ι → Type*}
variable {f g : ∀ i, X i → Y i}

/-- The range occupies asymptotically no bits. -/
structure Thin (s : Scale ι) (f : ∀ i, X i → Y i) : Prop where
  finite : ∀ᶠ i in s.U, (Set.range (f i)).Finite
  eval : s.eval (fun i ↦ Real.log (Set.range (f i)).ncard) = 0

theorem Thin.congr_eventually (hf : s.Thin f) (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.Thin g where
  finite := by
    filter_upwards [hf.finite, h] with i hi he
    rwa [← funext he]
  eval := by
    rw [← hf.eval]
    apply eval_congr
    filter_upwards [h] with i hi
    rw [funext hi]

theorem Thin.congr (hf : s.Thin f) (h : ∀ i x, f i x = g i x) : s.Thin g :=
  hf.congr_eventually (.of_forall h)

private theorem log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | h0
  · rw [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast h)

private theorem log_mul_le (a b : ℕ) :
    Real.log (↑(a * b)) ≤ Real.log a + Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simpa using Real.log_natCast_nonneg a
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

theorem Thin.of_encard_bound (b : ι → ℕ) (hb : s.eval (fun i ↦ Real.log (b i)) ≤ 0)
    (hle : ∀ᶠ i in s.U, (Set.range (f i)).encard ≤ b i) : s.Thin f where
  finite := hle.mono fun _ h ↦ (Set.encard_le_coe_iff_finite_ncard_le.mp h).1
  eval := le_antisymm
    ((s.eval_mono <| hle.mono fun _ h ↦
      log_nat_mono (Set.encard_le_coe_iff_finite_ncard_le.mp h).2).trans hb)
    (s.eval_nonneg (.of_forall fun _ ↦ Real.log_natCast_nonneg _))

theorem Thin.of_encard_le {a : ∀ i, W i → Z i} (ha : s.Thin a)
    (hle : ∀ᶠ i in s.U, (Set.range (f i)).encard ≤ (Set.range (a i)).encard) : s.Thin f :=
  .of_encard_bound _ ha.eval.le <| by
    filter_upwards [ha.finite, hle] with i hi h
    rwa [hi.cast_ncard_eq]

theorem Thin.const (c : ∀ i, Y i) : s.Thin (fun i (_ : X i) ↦ c i) :=
  .of_encard_bound (fun _ ↦ 1) (by simp) <| .of_forall <| by
    intro i
    have h : Set.range (fun _ : X i ↦ c i) ⊆ {c i} := by rintro _ ⟨_, rfl⟩; rfl
    simpa using Set.encard_le_encard h

theorem Thin.zero [∀ i, Zero (Y i)] : s.Thin (fun i (_ : X i) ↦ (0 : Y i)) :=
  .const _

theorem Thin.comp_left (hf : s.Thin f) (g : ∀ i, Y i → Z i) : s.Thin (fun i x ↦ g i (f i x)) :=
  hf.of_encard_le <| .of_forall <| by
    intro i
    change (Set.range (g i ∘ f i)).encard ≤ _
    rw [Set.range_comp]
    exact Set.encard_image_le _ _

theorem Thin.comp_right (hf : s.Thin f) (g : ∀ i, W i → X i) : s.Thin (fun i w ↦ f i (g i w)) :=
  hf.of_encard_le <| .of_forall fun _ ↦ Set.encard_le_encard (Set.range_comp_subset_range _ _)

theorem Thin.pair (hf : s.Thin f) {g : ∀ i, X i → Z i} (hg : s.Thin g) :
    s.Thin (fun i x ↦ (f i x, g i x)) := by
  apply Thin.of_encard_bound (fun i ↦ (Set.range (f i)).ncard * (Set.range (g i)).ncard)
  · rw [← add_zero 0]
    exact (s.eval_mono (.of_forall fun _ ↦ log_mul_le _ _)).trans (by
      rw [eval_add, hf.eval, hg.eval])
  · filter_upwards [hf.finite, hg.finite] with i hf' hg'
    rw [Nat.cast_mul, hf'.cast_ncard_eq, hg'.cast_ncard_eq, ← Set.encard_prod]
    apply Set.encard_le_encard
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, x, rfl⟩

theorem Thin.neg [∀ i, Neg (Y i)] (hf : s.Thin f) : s.Thin (fun i x ↦ -f i x) :=
  hf.comp_left fun _ ↦ Neg.neg

theorem Thin.add [∀ i, Add (Y i)] (hf : s.Thin f) (hg : s.Thin g) :
    s.Thin (fun i x ↦ f i x + g i x) :=
  (hf.pair hg).comp_left fun _ p ↦ p.1 + p.2

theorem Thin.sub [∀ i, Sub (Y i)] (hf : s.Thin f) (hg : s.Thin g) :
    s.Thin (fun i x ↦ f i x - g i x) :=
  (hf.pair hg).comp_left fun _ p ↦ p.1 - p.2

variable [∀ i, AddCommGroup (Y i)] [∀ i, AddCommGroup (Z i)]

/-- Equal up to a thin map. -/
def Near (s : Scale ι) (f g : ∀ i, X i → Y i) : Prop :=
  s.Thin (fun i x ↦ f i x - g i x)

theorem Near.thin_sub (h : s.Near f g) : s.Thin (fun i x ↦ f i x - g i x) := h

theorem Near.of_eventually (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.Near f g :=
  Thin.zero.congr_eventually <| h.mono fun _ he x ↦ (sub_eq_zero.mpr (he x)).symm

theorem Near.of_forall (h : ∀ i x, f i x = g i x) : s.Near f g :=
  of_eventually (.of_forall h)

theorem Near.refl (f : ∀ i, X i → Y i) : s.Near f f :=
  of_forall fun _ _ ↦ rfl

theorem Near.symm (h : s.Near f g) : s.Near g f :=
  h.thin_sub.neg.congr fun _ _ ↦ neg_sub _ _

theorem Near.trans {k : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near g k) : s.Near f k :=
  (h.thin_sub.add h'.thin_sub).congr fun _ _ ↦ sub_add_sub_cancel _ _ _

theorem Near.congr_right {k : ∀ i, X i → Y i} (h : s.Near f g) (h' : ∀ i x, g i x = k i x) :
    s.Near f k :=
  h.trans (.of_forall h')

theorem Near.neg (h : s.Near f g) : s.Near (fun i x ↦ -f i x) (fun i x ↦ -g i x) :=
  h.thin_sub.neg.congr fun _ _ ↦ (neg_sub _ _).trans (neg_sub_neg _ _).symm

theorem Near.add {k l : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ f i x + k i x) (fun i x ↦ g i x + l i x) :=
  (h.thin_sub.add h'.thin_sub).congr fun _ _ ↦ sub_add_sub_comm _ _ _ _

theorem Near.sub {k l : ∀ i, X i → Y i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ f i x - k i x) (fun i x ↦ g i x - l i x) :=
  (h.thin_sub.sub h'.thin_sub).congr fun _ _ ↦ sub_sub_sub_comm _ _ _ _

theorem Near.pair {k l : ∀ i, X i → Z i} (h : s.Near f g) (h' : s.Near k l) :
    s.Near (fun i x ↦ (f i x, k i x)) (fun i x ↦ (g i x, l i x)) :=
  h.thin_sub.pair h'.thin_sub

theorem Near.comp_right (h : s.Near f g) (k : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (k i w)) (fun i w ↦ g i (k i w)) :=
  h.thin_sub.comp_right k

theorem Thin.near (hf : s.Thin f) (hg : s.Thin g) : s.Near f g :=
  hf.sub hg

theorem Near.thin (h : s.Near f g) (hf : s.Thin f) : s.Thin g :=
  (hf.sub h.thin_sub).congr fun _ _ ↦ sub_sub_cancel _ _

variable [∀ i, AddCommGroup (X i)]

/-- A family of maps whose two-input additivity defect is thin. -/
def QuasiAdditive (s : Scale ι) (f : ∀ i, X i → Y i) : Prop :=
  s.Near (fun i (p : X i × X i) ↦ f i (p.1 + p.2)) (fun i p ↦ f i p.1 + f i p.2)

theorem QuasiAdditive.thin (hf : s.QuasiAdditive f) :
    s.Thin (fun i (p : X i × X i) ↦ f i (p.1 + p.2) - (f i p.1 + f i p.2)) := hf

theorem QuasiAdditive.map_add (hf : s.QuasiAdditive f) (a b : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (a i w + b i w)) (fun i w ↦ f i (a i w) + f i (b i w)) :=
  Near.comp_right hf fun i w ↦ (a i w, b i w)

theorem QuasiAdditive.map_sub (hf : s.QuasiAdditive f) (a b : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (a i w - b i w)) (fun i w ↦ f i (a i w) - f i (b i w)) :=
  (hf.map_add (fun i w ↦ a i w - b i w) b).symm.thin_sub.congr fun _ _ ↦ by
    rw [sub_add_cancel]; exact (sub_sub_eq_add_sub _ _ _).symm

theorem QuasiAdditive.map_neg (hf : s.QuasiAdditive f) (a : ∀ i, W i → X i) :
    s.Near (fun i w ↦ f i (-a i w)) (fun i w ↦ -f i (a i w)) :=
  ((hf.map_sub (fun _ _ ↦ 0) a).thin_sub.add
    (.const fun i ↦ f i 0)).congr fun _ _ ↦ by
      rw [zero_sub, sub_sub_eq_add_sub, sub_add_cancel, sub_neg_eq_add]

theorem QuasiAdditive.map_near (hf : s.QuasiAdditive f) {a b : ∀ i, W i → X i} (h : s.Near a b) :
    s.Near (fun i w ↦ f i (a i w)) (fun i w ↦ f i (b i w)) :=
  (hf.map_sub a b).thin (h.thin_sub.comp_left f)

theorem QuasiAdditive.of_additive (h : ∀ i x x', f i (x + x') = f i x + f i x') : s.QuasiAdditive f :=
  Near.of_forall fun i p ↦ h i p.1 p.2

theorem QuasiAdditive.id : s.QuasiAdditive (fun i (x : X i) ↦ x) :=
  of_additive fun _ _ _ ↦ rfl

theorem QuasiAdditive.zero : s.QuasiAdditive (fun i (_ : X i) ↦ (0 : Y i)) :=
  of_additive fun _ _ _ ↦ (add_zero _).symm

theorem Near.quasi (h : s.Near f g) (hf : s.QuasiAdditive f) : s.QuasiAdditive g :=
  ((h.symm.comp_right fun i (p : X i × X i) ↦ p.1 + p.2).trans hf).trans
    ((h.comp_right (fun i (p : X i × X i) ↦ p.1)).add (h.comp_right (fun i (p : X i × X i) ↦ p.2)))

theorem Thin.quasi (hf : s.Thin f) : s.QuasiAdditive f :=
  (Thin.zero.near hf).quasi .zero

theorem QuasiAdditive.congr_eventually (hf : s.QuasiAdditive f) (h : ∀ᶠ i in s.U, ∀ x, f i x = g i x) : s.QuasiAdditive g :=
  (Near.of_eventually h).quasi hf

theorem QuasiAdditive.congr (hf : s.QuasiAdditive f) (h : ∀ i x, f i x = g i x) : s.QuasiAdditive g :=
  (Near.of_forall h).quasi hf

theorem QuasiAdditive.comp {a : ∀ i, Z i → X i} (hf : s.QuasiAdditive f) (ha : s.QuasiAdditive a) :
    s.QuasiAdditive (fun i z ↦ f i (a i z)) :=
  (hf.map_near ha).trans
    (hf.map_add (fun i (p : Z i × Z i) ↦ a i p.1) (fun i (p : Z i × Z i) ↦ a i p.2))

theorem QuasiAdditive.neg (hf : s.QuasiAdditive f) : s.QuasiAdditive (fun i x ↦ -f i x) :=
  (Near.neg hf).congr_right fun _ _ ↦ neg_add _ _

theorem QuasiAdditive.add (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) : s.QuasiAdditive (fun i x ↦ f i x + g i x) :=
  (Near.add hf hg).congr_right fun _ _ ↦ add_add_add_comm _ _ _ _

theorem QuasiAdditive.sub (hf : s.QuasiAdditive f) (hg : s.QuasiAdditive g) : s.QuasiAdditive (fun i x ↦ f i x - g i x) :=
  (Near.sub hf hg).congr_right fun _ _ ↦ add_sub_add_comm _ _ _ _

theorem QuasiAdditive.pair (hf : s.QuasiAdditive f) {k : ∀ i, X i → Z i} (hk : s.QuasiAdditive k) :
    s.QuasiAdditive (fun i x ↦ (f i x, k i x)) :=
  Near.pair hf hk

theorem QuasiAdditive.near_of_map {k : ∀ i, Y i → X i}
    (hf : s.QuasiAdditive f) (hl : s.Near (fun i x ↦ k i (f i x)) (fun _ x ↦ x))
    {a b : ∀ i, W i → X i}
    (hab : s.Near (fun i w ↦ f i (a i w)) (fun i w ↦ f i (b i w))) :
    s.Near a b := by
  have := (hf.map_sub a b).symm.thin hab.thin_sub
  exact (hl.comp_right fun i w ↦ a i w - b i w).thin (this.comp_left k)

theorem QuasiAdditive.inv {k : ∀ i, Y i → X i}
    (hf : s.QuasiAdditive f) (hl : s.Near (fun i x ↦ k i (f i x)) (fun _ x ↦ x))
    (hr : s.Near (fun i y ↦ f i (k i y)) (fun _ y ↦ y)) :
    s.QuasiAdditive k := by
  apply hf.near_of_map hl
  exact ((hr.comp_right (fun i (p : Y i × Y i) ↦ p.1 + p.2)).trans
    ((hr.comp_right (fun i (p : Y i × Y i) ↦ p.1)).add
      (hr.comp_right (fun i (p : Y i × Y i) ↦ p.2))).symm).trans
      (hf.map_add (fun i (p : Y i × Y i) ↦ k i p.1) (fun i (p : Y i × Y i) ↦ k i p.2)).symm

theorem QuasiAdditive.symm {e : ∀ i, X i ≃ Y i} (he : s.QuasiAdditive (fun i x ↦ e i x)) :
    s.QuasiAdditive (fun i y ↦ (e i).symm y) :=
  he.inv (.of_forall fun i ↦ (e i).symm_apply_apply) (.of_forall fun i ↦ (e i).apply_symm_apply)

end Scale

end OAI.Analysis

end
end

-- OAI.Analysis.NegligibleDistance
section

noncomputable section

namespace OAI.Analysis.Scale
open Filter Topology

variable {ι : Type*} {s : Scale ι} {f g : ι → ℝ}

/-- Negligible after distance rescaling. -/
def Negligible (s : Scale ι) (f : ι → ℝ) : Prop :=
  s.eval (fun i => f i ^ 2) = 0

theorem Negligible.eval_sq (h : s.Negligible f) : s.eval (fun i => f i ^ 2) = 0 := h

theorem negligible_iff :
    s.Negligible f ↔ Tendsto (fun i => √(s.weight i) * f i) s.U (𝓝 0) := by
  rw [Negligible, eval_eq_zero_iff]
  have e : (fun i => s.weight i * f i ^ 2) = fun i => (√(s.weight i) * f i)^2 :=
    funext fun i => by rw [mul_pow, Real.sq_sqrt (s.nonneg _)]
  rw [e]
  constructor
  · intro h
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Function.comp_def] using h.sqrt
  · intro h
    simpa using h.pow 2

alias ⟨Negligible.tendsto, _⟩ := negligible_iff

theorem negligible_of_sq {a : ι → ℝ} (ha : s.eval a = 0) (h : ∀ᶠ i in s.U, f i ^ 2 ≤ a i) :
    s.Negligible f :=
  le_antisymm ((s.eval_mono h).trans_eq ha) (s.eval_nonneg (.of_forall fun _ => sq_nonneg _))

theorem Negligible.mono_sq (hg : s.Negligible g) (h : ∀ᶠ i in s.U, f i ^ 2 ≤ g i ^ 2) :
    s.Negligible f := negligible_of_sq hg.eval_sq h

theorem Negligible.mono (hg : s.Negligible g) (h₀ : ∀ i, 0 ≤ f i) (h : ∀ᶠ i in s.U, f i ≤ g i) :
    s.Negligible f := hg.mono_sq (h.mono fun i hi => pow_le_pow_left₀ (h₀ i) hi 2)

theorem Negligible.congr (hf : s.Negligible f) (h : ∀ᶠ i in s.U, f i = g i) : s.Negligible g :=
  hf.mono_sq (h.mono fun _ hi => (congrArg (· ^ 2) hi.symm).le)

theorem Negligible.add (hf : s.Negligible f) (hg : s.Negligible g) : s.Negligible fun i => f i + g i := by
  apply negligible_iff.mpr
  simpa only [mul_add, add_zero] using hf.tendsto.add hg.tendsto

theorem Negligible.const_mul (hf : s.Negligible f) (c : ℝ) : s.Negligible fun i => c * f i := by
  apply negligible_iff.mpr
  simpa only [mul_zero, mul_left_comm c] using hf.tendsto.const_mul c

theorem negligible_zero (s : Scale ι) : s.Negligible fun _ => 0 := by simp [Negligible]

theorem negligible_const (hs : Tendsto s.weight s.U (𝓝 0)) (c : ℝ) :
    s.Negligible fun _ => c := by
  rw [Negligible, eval_eq_zero_iff]
  simpa only [zero_mul] using hs.mul_const (c ^ 2)

theorem negligible_sq_add (hf : s.Negligible f) (hg : s.Negligible g) {e : ι → ℝ}
    (h : ∀ᶠ i in s.U, e i ^ 2 ≤ f i ^ 2 + g i ^ 2) :
    s.Negligible e := negligible_of_sq (by rw [eval_add, hf.eval_sq, hg.eval_sq, add_zero]) h

theorem negligible_of_sum_sq {J : Type*} [Fintype J] (f : J → ι → ℝ) (hf : ∀ j, s.Negligible (f j))
    (h : ∀ᶠ i in s.U, g i ^ 2 ≤ ∑ j, f j i ^ 2) :
    s.Negligible g := by
  refine negligible_of_sq ?_ h
  rw [eval_eq_zero_iff]
  simpa only [Finset.mul_sum, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun j _ => s.eval_eq_zero_iff.mp (hf j).eval_sq)

section Metric

variable {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
    {x y z : ∀ i, X i}

theorem Negligible.bound_dist (hf : s.Negligible f) (h : ∀ᶠ i in s.U, dist (x i) (y i) ≤ f i) :
    s.Negligible fun i => dist (x i) (y i) := hf.mono (fun _ => dist_nonneg) h

theorem Negligible.symm (h : s.Negligible fun i => dist (x i) (y i)) :
    s.Negligible fun i => dist (y i) (x i) := h.congr (.of_forall fun _ => dist_comm ..)

theorem Negligible.trans (h : s.Negligible fun i => dist (x i) (y i))
    (h' : s.Negligible fun i => dist (y i) (z i)) :
    s.Negligible fun i => dist (x i) (z i) :=
  (h.add h').bound_dist (.of_forall fun _ => dist_triangle ..)

theorem Negligible.dist_sub_dist {x' y' : ∀ i, X i}
    (hx : s.Negligible fun i => dist (x i) (x' i))
    (hy : s.Negligible fun i => dist (y i) (y' i)) :
    s.Negligible fun i => dist (x i) (y i) - dist (x' i) (y' i) := by
  refine (hx.add hy).mono_sq (.of_forall fun i => ?_)
  apply sq_le_sq'
  all_goals
    linarith [dist_triangle (x i) (x' i) (y i), dist_triangle (x' i) (y' i) (y i),
      dist_triangle (x' i) (x i) (y' i), dist_triangle (x i) (y i) (y' i),
      dist_comm (y i) (y' i), dist_comm (x i) (x' i)]

end Metric

theorem Negligible.sub_symm (h : s.Negligible fun i => f i - g i) :
    s.Negligible fun i => g i - f i :=
  h.mono_sq (.of_forall fun _ => (sub_sq_comm ..).le)

theorem Negligible.sub_eval {c : ℝ} (h : s.Negligible fun i => f i - g i)
    (hg : s.eval (fun i => g i ^ 2) = algebraMap ℝ _ c) :
    s.eval (fun i => f i ^ 2) = algebraMap ℝ _ c := by
  let F (i : ι) := √(s.weight i) * f i
  let G (i : ι) := √(s.weight i) * g i
  rw [eval_tendsto_iff] at hg ⊢
  have hsub : Tendsto (fun i => F i - G i) s.U (𝓝 0) := by
    simpa [F, G, mul_sub] using h.tendsto
  have hG : Tendsto (fun i => G i ^ 2) s.U (𝓝 c) := by
    simpa only [G, mul_pow, Real.sq_sqrt (s.nonneg _)]
  have hsub' : Tendsto (fun i => |F i| - |G i|) s.U (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    exact squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_abs_sub_abs_le_abs_sub ..)
      ((tendsto_zero_iff_abs_tendsto_zero _).1 hsub)
  have hc : 0 ≤ c := ge_of_tendsto hG (.of_forall fun _ => sq_nonneg _)
  have hF : Tendsto (fun i => |F i|) s.U (𝓝 √c) := by
    simpa [Real.sqrt_sq_eq_abs] using hsub'.add hG.sqrt
  simpa only [sq_abs, F, mul_pow, Real.sq_sqrt (s.nonneg _), Real.sq_sqrt hc] using hF.pow 2

theorem Negligible.sub_eval_iff (h : s.Negligible fun i => f i - g i) (c : ℝ) :
    s.eval (fun i => f i ^ 2) = algebraMap ℝ _ c ↔
    s.eval (fun i => g i ^ 2) = algebraMap ℝ _ c :=
  ⟨h.sub_symm.sub_eval, h.sub_eval⟩

theorem Negligible.sub_le {c : ℝ} (h : s.Negligible fun i => f i - g i)
    (hg : s.eval (fun i => g i ^ 2) ≤ algebraMap ℝ _ c) :
    s.eval (fun i => f i ^ 2) ≤ algebraMap ℝ _ c := by
  have h₀ : algebraMap ℝ _ 0 ≤ s.eval (fun i => g i ^ 2) := by
    rw [map_zero]
    exact s.eval_nonneg (.of_forall fun _ => sq_nonneg _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, s.eval (fun i => g i ^ 2) = algebraMap ℝ _ a :=
    ⟨_, trim_bounded h₀ hg⟩
  rw [h.sub_eval ha, ← ha]
  exact hg

theorem Negligible.sub_le_iff (h : s.Negligible fun i => f i - g i) (c : ℝ) :
    s.eval (fun i => f i ^ 2) ≤ algebraMap ℝ _ c ↔
    s.eval (fun i => g i ^ 2) ≤ algebraMap ℝ _ c :=
  ⟨h.sub_symm.sub_le, h.sub_le⟩

/-- Negligibility for every input sequence implies a uniform negligible bound.
Positivity assumption to conclude on the *unscaled* values; e.g. automatic
with DigitScale weights. -/
theorem negligible_uniform (hs : ∀ᶠ i in s.U, 0 < s.weight i)
    {X : ι → Type*} [∀ i, Nonempty (X i)] (F : ∀ i, X i → ℝ)
    (h : ∀ x : ∀ i, X i, s.Negligible fun i => F i (x i)) :
    ∃ b : ι → ℝ, s.Negligible b ∧ ∀ᶠ i in s.U, ∀ x, |F i x| ≤ b i := by
  let b i := ⨆ x, |F i x|
  have eps (c : ℝ) (hc : 0 < c) :
      ∀ᶠ i in s.U, ∀ x, |F i x| ≤ c / √(s.weight i) := by
    let x i := Classical.epsilon fun x => ¬ |F i x| ≤ c / √(s.weight i)
    filter_upwards [hs, ((h x).tendsto.eventually (Metric.ball_mem_nhds 0 hc))] with i hi he y
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at he
    by_contra h'
    exact Classical.epsilon_spec (⟨y, h'⟩ : ∃ y, ¬ |F i y| ≤ c / √(s.weight i))
      ((le_div_iff₀' (Real.sqrt_pos.2 hi)).mpr he.le)
  have bd : ∀ᶠ i in s.U, ∀ x, |F i x| ≤ b i := by
    filter_upwards [eps 1 one_pos] with i hi x
    refine le_ciSup (f := fun x => |F i x|) ⟨1 / √(s.weight i), ?_⟩ x
    rintro _ ⟨y, rfl⟩
    exact hi y
  refine ⟨b, negligible_iff.mpr (tendsto_order.2 ⟨?_, ?_⟩), bd⟩
  · intro c hc
    filter_upwards [bd] with i hi
    inhabit X i
    exact hc.trans_le (mul_nonneg (Real.sqrt_nonneg _) ((abs_nonneg _).trans (hi default)))
  · intro c hc
    filter_upwards [hs, eps _ (half_pos hc)] with i hi h
    exact ((le_div_iff₀' (Real.sqrt_pos.2 hi)).mp (ciSup_le h)).trans_lt (half_lt_self hc)

end OAI.Analysis.Scale

end
end

-- OAI.Analysis.QuasiAdditivePi
section

/-!
# Finite products and sums of quasi-additive maps
-/

section
noncomputable section

namespace OAI.Analysis

namespace Scale

variable {ι J : Type*} {s : Scale ι}
  {X : ι → Type*} {Y : J → ι → Type*} {Z : J → ι → Type*}

private theorem thin_pi [Finite J] {f : ∀ j i, X i → Y j i} (h : ∀ j, s.Thin (f j)) :
    s.Thin (fun i x j => f j i x) := by
  induction J using Finite.induction_empty_option with
  | @of_equiv α β e ih =>
    let d (i) : (∀ j, Y (e j) i) ≃ (∀ j, Y j i) := Equiv.piCongrLeft (fun j => Y j i) e
    exact ((ih (Y := Y ∘ e) (f := fun j => f (e j)) fun j => h (e j)).comp_left
      (fun i => d i)).congr (fun i x => (d i).apply_symm_apply (fun j => f j i x))
  | h_empty =>
    exact (Thin.const (fun i j => j.elim : ∀ i j, Y j i)).congr
      fun _ _ => Subsingleton.elim _ _
  | @h_option α _ ih =>
    let d (i) : (∀ j, Y j i) ≃ _ := Equiv.piOptionEquivProd
    exact (((h none).pair (ih (Y := Y ∘ some) (f := fun j => f (some j))
      fun j => h (some j))).comp_left (fun i => (d i).symm)).congr
      fun i x => (d i).symm_apply_apply (fun j => f j i x)

theorem Thin.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Thin (fun i x => f i x j)) : s.Thin f :=
  thin_pi (f := fun j i x => f i x j) h

theorem Thin.evalj {f : ∀ i, X i → ∀ j, Y j i} (hf : s.Thin f) (j : J) :
    s.Thin (fun i x => f i x j) :=
  hf.comp_left (fun _ y => y j)

theorem Thin.piMap [Finite J] {f : ∀ j i, Y j i → Z j i}
    (hf : ∀ j, s.Thin (f j)) :
    s.Thin (fun i (y : ∀ j, Y j i) j => f j i (y j)) :=
  Thin.pi fun j => (hf j).comp_right (fun i (y : ∀ j, Y j i) => y j)

section

variable [∀ j i, AddCommGroup (Y j i)]

theorem Near.pi [Finite J] {f g : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.Near (fun i x => f i x j) (fun i x => g i x j)) : s.Near f g :=
  Thin.pi h

theorem Near.evalj {f g : ∀ i, X i → ∀ j, Y j i} (hf : s.Near f g) (j : J) :
    s.Near (fun i x => f i x j) (fun i x => g i x j) :=
  hf.thin_sub.evalj j

theorem Near.piMap [Finite J] {f g : ∀ j i, Z j i → Y j i}
    (hf : ∀ j, s.Near (f j) (g j)) :
    s.Near (fun i (z : ∀ j, Z j i) j => f j i (z j)) (fun i z j => g j i (z j)) :=
  .pi fun j => (hf j).comp_right (fun i (z : ∀ j, Z j i) => z j)

theorem QuasiAdditive.proj (j : J) : s.QuasiAdditive (fun i (y : ∀ j, Y j i) => y j) :=
  .of_additive fun _ _ _ => rfl

theorem QuasiAdditive.single [DecidableEq J] (j : J) :
    s.QuasiAdditive (fun i (x : Y j i) => (Pi.single j x : ∀ j, Y j i)) :=
  .of_additive fun i => Pi.single_add (f := fun j => Y j i) j

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.pi [Finite J] {f : ∀ i, X i → ∀ j, Y j i}
    (h : ∀ j, s.QuasiAdditive (fun i x => f i x j)) : s.QuasiAdditive f :=
  Near.pi h

theorem QuasiAdditive.evalj {f : ∀ i, X i → ∀ j, Y j i} (hf : s.QuasiAdditive f) (j : J) :
    s.QuasiAdditive (fun i x => f i x j) :=
  (QuasiAdditive.proj (Y := Y) j).comp hf

theorem QuasiAdditive.piMap [Finite J] [∀ j i, AddCommGroup (Z j i)] {f : ∀ j i, Y j i → Z j i}
    (hf : ∀ j, s.QuasiAdditive (f j)) :
    s.QuasiAdditive (fun i (y : ∀ j, Y j i) j => f j i (y j)) :=
  .pi fun j => (hf j).comp (.proj (Y := Y) j)

end

variable {W : ι → Type*}

theorem Thin.sum [∀ i, AddCommMonoid (W i)] {f : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.Thin (fun i x => f i x j)) :
    s.Thin (fun i x => ∑ j ∈ t, f i x j) := by
  classical
  induction t using Finset.induction with
  | empty => simpa using Thin.zero (s := s) (X := X) (Y := W)
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable [∀ i, AddCommGroup (W i)]

theorem Near.sum {f g : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.Near (fun i x => f i x j) (fun i x => g i x j)) :
    s.Near (fun i x => ∑ j ∈ t, f i x j) (fun i x => ∑ j ∈ t, g i x j) := by
  simp only [Near, ← Finset.sum_sub_distrib]
  exact Thin.sum h

variable [∀ i, AddCommGroup (X i)]

theorem QuasiAdditive.sum {f : ∀ i, X i → J → W i} {t : Finset J}
    (h : ∀ j ∈ t, s.QuasiAdditive (fun i x => f i x j)) :
    s.QuasiAdditive (fun i x => ∑ j ∈ t, f i x j) := by
  simp only [QuasiAdditive, ← Finset.sum_add_distrib]
  exact Near.sum h

theorem QuasiAdditive.map_sum {f : ∀ i, X i → W i} (hf : s.QuasiAdditive f)
    {V : ι → Type*} (t : Finset J) (x : ∀ i, V i → J → X i) :
    s.Near (fun i v => f i (∑ j ∈ t, x i v j)) (fun i v => ∑ j ∈ t, f i (x i v j)) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Thin.const _).near Thin.zero
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf.map_add (fun i v => x i v a) (fun i v => ∑ j ∈ t, x i v j)).trans
      ((Near.refl _).add ih)

/-- A quasi-additive map on a product agrees with the sum of its columns,
modulo a map with thin range. -/
theorem QuasiAdditive.columns [Fintype J] [DecidableEq J] [∀ j i, AddCommGroup (Y j i)]
    {f : ∀ i, (∀ j, Y j i) → W i} (hf : s.QuasiAdditive f) :
    s.Near f (fun i y => ∑ j, f i (Pi.single j (y j))) := by
  simpa only [Finset.univ_sum_single] using
    hf.map_sum Finset.univ (fun i (y : ∀ j, Y j i) j => Pi.single j (y j))

end Scale
end OAI.Analysis

end
end
end
