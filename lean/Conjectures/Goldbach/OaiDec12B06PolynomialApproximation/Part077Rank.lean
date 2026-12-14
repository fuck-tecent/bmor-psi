import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part044SpanMap
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part024RectField
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part044Results
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part054Integral
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part065BoxCount

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeRank
section

/-!
# Dimension tests for scalar extension

Two more lemmas in the interface of `BaseChange`, used e.g. in paper 1
(de Rham comparison).
-/

namespace OAI.NumberTheory.Transcendence.IsBC

section Rank
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
    [StrongRankCondition R] [StrongRankCondition S]
variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N]

/-- Scalar extension doesn't change the rank of a free module. -/
theorem finrank_eq [Module.Free R M] {σ : R →+* S} {f : M → N} (h : IsBC σ f) :
    Module.finrank S N = Module.finrank R M := by
  let := σ.toAlgebra
  obtain ⟨e, _⟩ := h.exists_equiv rfl
  rw [← e.finrank_eq, Module.finrank_baseChange]

end Rank

variable {K k : Type*} [Field K] [Field k]
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module K M] [Module k N]

/-- Scalar extension of vector spaces, tested by spanning and a dimension inequality. -/
theorem of_span_of_finrank_le [Module.Finite K M]
    {σ : K →+* k} (f : M →ₛₗ[σ] N)
    (span : Submodule.span k (Set.range f) = ⊤)
    (le : Module.finrank K M ≤ Module.finrank k N) :
    IsBC σ f := by
  let := σ.toAlgebra
  have bc := IsBC.tensor K k M
  apply (bc.iff_lift_bijective f).mpr
  have hr : (bc.lift f).range = ⊤ := by
    apply top_unique
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    exact ⟨_, bc.lift_apply f x⟩
  refine ⟨LinearMap.ker_eq_bot.mp ?_, LinearMap.range_eq_top.mp hr⟩
  have : Module.Finite k (TensorProduct K k M) := Module.Finite.of_basis ((Module.Free.chooseBasis K M).baseChange k)
  have he := (bc.lift f).finrank_range_add_finrank_ker
  rw [hr, finrank_top, bc.finrank_eq] at he
  exact Submodule.finrank_eq_zero.mp (by omega)

end OAI.NumberTheory.Transcendence.IsBC

end

-- OAI.NumberTheory.Transcendence.Groups.VecSpan
section

/-!
# Vector subspaces in coordinates and extension of scalars

`Groups.vecSpan σ S` extends a subspace via a field homomorphism.
We use column vectors to go with the matrix API.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective)

variable {n m : Type*}
variable {K L F : Type*} [Field K] [Field L] [Field F]
variable (σ : K →+* L) (τ : L →+* F)

/-- Coefficient map on column vectors. -/
def vecMap : (n → K) →ₛₗ[σ] (n → L) where
  toFun v := σ ∘ v
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

lemma vecMap_eq (v : n → K) : vecMap σ v = σ ∘ v := rfl

@[simp]
lemma vecMap_apply (v : n → K) (i) : vecMap σ v i = σ (v i) := rfl

lemma vecMap_injective : Injective (vecMap (n := n) σ) :=
  fun _ _ h => funext fun i => σ.injective (congrFun h i)

lemma vecMap_id : vecMap (n := n) (RingHom.id K) = LinearMap.id := rfl

lemma vecMap_vecMap (v : n → K) :
    vecMap τ (vecMap σ v) = vecMap (τ.comp σ) v := rfl

lemma vecMap_mulVec [Fintype n] (A : Matrix m n K) (v : n → K) :
    vecMap σ (A *ᵥ v) = A.map σ *ᵥ vecMap σ v :=
  funext (σ.map_mulVec A v)

lemma vecMap_single [DecidableEq n] (i : n) (x : K) :
    vecMap σ (Pi.single i x) = Pi.single i (σ x) := by
  ext j
  simp [Pi.single_apply, apply_ite σ]

lemma vecMap_dotProduct [Fintype n] (u v : n → K) :
    σ (u ⬝ᵥ v) = vecMap σ u ⬝ᵥ vecMap σ v :=
  σ.map_dotProduct _ _

lemma vecMap_vecTensor (u : n → K) (v : m → K) :
    vecMap σ (vecTensor u v) = vecTensor (vecMap σ u) (vecMap σ v) :=
  funext fun _ => map_mul σ _ _

lemma isBC_vecMap [Finite n] : IsBC σ (vecMap (n := n) σ) :=
  IsBC.pi fun _ => IsBC.ringHom σ

/-- Extend a coordinate subspace along a field homomorphism. -/
def vecSpan (S : Submodule K (n → K)) : Submodule L (n → L) :=
  S.spanMap (vecMap σ)

/-- Descent (inverse image) of a coordinate subspace. -/
def vecLift (T : Submodule L (n → L)) : Submodule K (n → K) :=
  T.comap (vecMap σ)

lemma vecSpan_eq_span (S : Submodule K (n → K)) :
    vecSpan σ S = Submodule.span L ((fun v => σ ∘ v) '' S) := rfl

lemma mem_vecLift {T : Submodule L (n → L)} {v} :
    v ∈ vecLift σ T ↔ vecMap σ v ∈ T := Iff.rfl

lemma mem_vecSpan_of_mem {S : Submodule K (n → K)} {v} (hv : v ∈ S) :
    vecMap σ v ∈ vecSpan σ S :=
  Submodule.mem_spanMap_of_mem _ hv

lemma gc_vecSpan_vecLift :
    GaloisConnection (vecSpan (n := n) σ) (vecLift σ) :=
  Submodule.gc_spanMap_comap _

lemma vecSpan_mono : Monotone (vecSpan (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_l

lemma vecLift_mono : Monotone (vecLift (n := n) σ) :=
  (gc_vecSpan_vecLift σ).monotone_u

variable (S : Submodule K (n → K)) (T : Submodule L (n → L))

lemma vecSpan_le_iff : vecSpan σ S ≤ T ↔ ∀ v ∈ S, vecMap σ v ∈ T := by
  rw [gc_vecSpan_vecLift σ]
  exact ⟨fun h _ hx => h hx, fun h _ => h _⟩

lemma vecSpan_vecLift_le : vecSpan σ (vecLift σ T) ≤ T :=
  (gc_vecSpan_vecLift σ).l_u_le _

@[simp]
lemma vecSpan_id : vecSpan (RingHom.id K) S = S :=
  Submodule.spanMap_id _

@[simp]
lemma vecLift_id : vecLift (RingHom.id K) S = S :=
  rfl

lemma vecSpan_vecSpan :
    vecSpan τ (vecSpan σ S) = vecSpan (τ.comp σ) S :=
  eq_of_forall_ge_iff fun _ => by
    rw [gc_vecSpan_vecLift τ, gc_vecSpan_vecLift σ, gc_vecSpan_vecLift (τ.comp σ)]
    rfl

lemma vecLift_vecLift (U : Submodule F (n → F)) :
    vecLift σ (vecLift τ U) = vecLift (τ.comp σ) U := rfl

@[simp]
lemma vecSpan_bot : vecSpan (n := n) σ ⊥ = ⊥ :=
  Submodule.spanMap_bot _

lemma vecSpan_sup (S' : Submodule K (n → K)) :
    vecSpan σ (S ⊔ S') = vecSpan σ S ⊔ vecSpan σ S' :=
  Submodule.spanMap_sup ..

lemma vecSpan_iSup {ι : Sort*} (s : ι → Submodule K (n → K)) :
    vecSpan σ (⨆ i, s i) = ⨆ i, vecSpan σ (s i) :=
  Submodule.spanMap_iSup ..

lemma vecSpan_span (s : Set (n → K)) :
    vecSpan σ (Submodule.span K s) = Submodule.span L (vecMap σ '' s) :=
  Submodule.spanMap_span ..

lemma vecSpan_span_range {ι : Type*} (v : ι → n → K) :
    vecSpan σ (Submodule.span K (Set.range v)) =
      Submodule.span L (Set.range (fun i => vecMap σ (v i))) :=
  Submodule.spanMap_span_range ..

lemma vecSpan_span_singleton (v : n → K) :
    vecSpan σ (Submodule.span K {v}) = Submodule.span L {vecMap σ v} := by
  rw [vecSpan_span, Set.image_singleton]

section

variable [Finite n]

@[simp]
lemma vecSpan_top : vecSpan (n := n) σ ⊤ = ⊤ :=
  (isBC_vecMap σ).spanMap_top

@[simp]
lemma vecLift_vecSpan : vecLift σ (vecSpan σ S) = S :=
  (isBC_vecMap σ).comap_spanMap _

lemma vecMap_mem_vecSpan_iff {S : Submodule K (n → K)} {v : n → K} :
    vecMap σ v ∈ vecSpan σ S ↔ v ∈ S :=
  (isBC_vecMap σ).apply_mem_spanMap_iff

lemma vecSpan_injective : Injective (vecSpan (n := n) σ) :=
  (isBC_vecMap σ).spanMap_injective

lemma vecSpan_le_vecSpan_iff {S S' : Submodule K (n → K)} :
    vecSpan σ S ≤ vecSpan σ S' ↔ S ≤ S' :=
  (isBC_vecMap σ).spanMap_le_spanMap_iff

lemma vecSpan_inf (S' : Submodule K (n → K)) :
    vecSpan σ (S ⊓ S') = vecSpan σ S ⊓ vecSpan σ S' :=
  (isBC_vecMap σ).spanMap_inf ..

lemma vecSpan_iInf {ι : Sort*} (s : ι → Submodule K (n → K)) :
    vecSpan σ (⨅ i, s i) = ⨅ i, vecSpan σ (s i) :=
  (isBC_vecMap σ).spanMap_iInf ..

lemma isBC_vecSpan :
    IsBC σ (fun v : S =>
      (⟨vecMap σ v, mem_vecSpan_of_mem _ v.prop⟩ : vecSpan σ S)) :=
  (isBC_vecMap σ).restrict_spanMap S

lemma finrank_vecSpan : Module.finrank L (vecSpan σ S) = Module.finrank K S :=
  (isBC_vecSpan σ S).finrank_eq

end

/-! ## Interaction with matrices -/

variable [Fintype n] (A : Matrix m n K)

lemma vecSpan_map :
    vecSpan σ (S.map A.mulVecLin) =
      (vecSpan σ S).map (A.map σ).mulVecLin :=
  Submodule.spanMap_map (fun x => (vecMap_mulVec σ A x).symm) _

lemma vecSpan_comap [Finite m] (U : Submodule K (m → K)) :
    vecSpan σ (U.comap A.mulVecLin) =
      (vecSpan σ U).comap (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_comap (isBC_vecMap σ)
    (fun x => (vecMap_mulVec σ A x).symm) _

lemma vecSpan_range :
    vecSpan σ (LinearMap.range A.mulVecLin) =
      LinearMap.range (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_range (fun x => (vecMap_mulVec σ A x).symm)

lemma vecSpan_ker [Finite m] :
    vecSpan σ (LinearMap.ker A.mulVecLin) = LinearMap.ker (A.map σ).mulVecLin :=
  (isBC_vecMap σ).spanMap_ker (isBC_vecMap σ) (fun x => (vecMap_mulVec σ A x).symm)

lemma vecLift_comap (U : Submodule L (m → L)) :
    vecLift σ (U.comap (A.map σ).mulVecLin) = (vecLift σ U).comap A.mulVecLin := by
  ext
  simp only [mem_vecLift, Submodule.mem_comap, mulVecLin_apply, vecMap_mulVec]

lemma map_vecSpan_le_iff (B : Matrix m n L) (U : Submodule L (m → L)) :
    (vecSpan σ S).map B.mulVecLin ≤ U ↔ ∀ v ∈ S, B *ᵥ vecMap σ v ∈ U := by
  rw [Submodule.map_le_iff_le_comap, vecSpan_le_iff]
  rfl

lemma map_vecSpan_le_vecSpan_iff [Finite m] (U : Submodule K (m → K)) :
    (vecSpan σ S).map (A.map σ).mulVecLin ≤ vecSpan σ U ↔ S.map A.mulVecLin ≤ U := by
  rw [← vecSpan_map, vecSpan_le_vecSpan_iff]

lemma matStable_vecSpan_iff (A : Matrix n n K) :
    MatStable (A.map σ) (vecSpan σ S) ↔ MatStable A S := by
  change vecSpan σ S ≤ (vecSpan σ S).comap (A.map σ).mulVecLin ↔
    S ≤ S.comap A.mulVecLin
  rw [← vecSpan_comap, vecSpan_le_vecSpan_iff]

lemma matStable_vecSpan (B : Matrix n n L) :
    MatStable B (vecSpan σ S) ↔ ∀ v ∈ S, B *ᵥ vecMap σ v ∈ vecSpan σ S :=
  vecSpan_le_iff σ S ((vecSpan σ S).comap B.mulVecLin)

end OAI.NumberTheory.Transcendence.Groups

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Approx.Rank
section

/-!
# The rank theorem

Includes `critical_span`, the stronger supply of small vectors needed to
obtain complex approximation by algebraic numbers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Approx

open Groups Module Filter

namespace Rank

/-! ## Elementary facts about ranks -/

variable {m n : Type} [Fintype n] (A : Matrix m n ℝ)
variable {W : Submodule ℚ (n → ℚ)}

lemma applyQ_eq (x : n → ℚ) : applyQ A x = A.mulVec (vecMap (algebraMap ℚ ℝ) x) := rfl

lemma applyQ_cast (x : n → ℤ) : applyQ A (BoxData.cast x) = value A x := by
  rw [applyQ_eq, value]
  refine congrArg A.mulVec ?_
  ext
  simp [vecMap_apply, BoxData.cast]

lemma mem_kernel {x : n → ℚ} : x ∈ kernel A ↔ applyQ A x = 0 := Iff.rfl

lemma kernel_lt_top (hA : A ≠ 0) : kernel A < ⊤ := by
  classical
  refine lt_top_iff_ne_top.mpr fun h ↦ hA (Matrix.ext fun i j ↦ ?_)
  have hx := (mem_kernel A (x := Pi.single j 1)).mp (by rw [h]; trivial)
  rw [applyQ_eq, vecMap_single, map_one] at hx
  simpa using congrFun hx i

lemma rank_map (W) : rank A W = finrank ℝ ((vecSpan (algebraMap ℚ ℝ) W).map A.mulVecLin) := by
  change _ = finrank ℝ ((Submodule.span ℝ (vecMap (algebraMap ℚ ℝ) '' W)).map A.mulVecLin)
  rw [Submodule.map_span, Set.image_image]
  rfl

lemma vecSpan_le_kernel :
    vecSpan (algebraMap ℚ ℝ) W ≤ A.mulVecLin.ker ↔ W ≤ kernel A := by
  rw [vecSpan_le_iff]
  exact ⟨fun h x hx ↦ h x hx, fun h x hx ↦ h hx⟩

lemma map_bot : (vecSpan (algebraMap ℚ ℝ) W).map A.mulVecLin = ⊥ ↔ W ≤ kernel A := by
  rw [← vecSpan_le_kernel, ← le_bot_iff, Submodule.map_le_iff_le_comap]
  rfl

lemma rank_zero : rank A W = 0 ↔ W ≤ kernel A := by
  rw [rank_map, Submodule.finrank_eq_zero, map_bot]

lemma rank_pos (h : kernel A < W) : 0 < rank A W :=
  Nat.pos_of_ne_zero fun e ↦ h.not_ge ((rank_zero A).mp e)

lemma rank_sup (W) : rank A (kernel A ⊔ W) = rank A W := by
  rw [rank_map, rank_map, vecSpan_sup, Submodule.map_sup,
    (map_bot A).mpr le_rfl, bot_sup_eq]

lemma add_nullity (W) :
    rank A W + finrank ℝ ↥(vecSpan (algebraMap ℚ ℝ) W ⊓ A.mulVecLin.ker) = finrank ℚ W := by
  rw [rank_map, LinearMap.finrank_map_add_finrank_inf_ker, finrank_vecSpan]

lemma rank_le [Fintype m] (W) : rank A W ≤ Fintype.card m :=
  (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card ..).le

lemma rank_add_kernel_le (h : kernel A ≤ W) :
    rank A W + finrank ℚ (kernel A) ≤ finrank ℚ W := by
  rw [← add_nullity A W, ← finrank_vecSpan (algebraMap ℚ ℝ) (kernel A)]
  exact Nat.add_le_add le_rfl (Submodule.finrank_mono
    (le_inf (vecSpan_mono _ h) ((vecSpan_le_kernel A).mpr le_rfl)))

lemma ratio_le (h : kernel A < W) {w : ℝ} :
    ratio A W ≤ w ↔
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + w) * rank A W := by
  have hp : 0 < (rank A W : ℝ) := by exact_mod_cast rank_pos A h
  rw [ratio, sub_le_iff_le_add', div_le_iff₀ hp]

lemma ratio_eq (h : kernel A < W) {w : ℝ} :
    ratio A W = w ↔
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) = (1 + w) * rank A W := by
  have hp : 0 < (rank A W : ℝ) := by exact_mod_cast rank_pos A h
  rw [ratio, sub_eq_iff_eq_add', div_eq_iff hp.ne']

variable [Fintype m]

lemma finite_ratios : (ratios A).Finite := by
  let f (p : ℕ × ℕ) := ((p.1 : ℝ) - finrank ℚ (kernel A)) / p.2 - 1
  refine (((Set.finite_Iic (finrank ℚ (n → ℚ))).prod
    (Set.finite_Iic (Fintype.card m))).image f).subset ?_
  rintro _ ⟨W,-,rfl⟩
  exact ⟨⟨_,_⟩,⟨W.finrank_le,rank_le A W⟩,rfl⟩

lemma greatest (hA : A ≠ 0) : IsGreatest (ratios A) (exponent A) :=
  ⟨Set.Nonempty.csSup_mem ⟨_, ⊤, kernel_lt_top A hA, rfl⟩ (finite_ratios A),
    fun _ h ↦ le_csSup (finite_ratios A).bddAbove h⟩

lemma exponent_nonneg (hA : A ≠ 0) : 0 ≤ exponent A := by
  obtain ⟨W,h,he⟩ := (greatest A hA).1
  have hu := rank_add_kernel_le A h.le
  have hp := rank_pos A h
  rify at hu hp
  rw [he, ratio, sub_nonneg, le_div_iff₀ hp]
  linarith

lemma ratio_le_exponent (h : kernel A < W) : ratio A W ≤ exponent A :=
  le_csSup (finite_ratios A).bddAbove ⟨W,h,rfl⟩

lemma exponent_le (hA : A ≠ 0) {w : ℝ}
    (h : ∀ W, kernel A < W →
      (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + w) * rank A W) :
    exponent A ≤ w := by
  obtain ⟨W,hW,he⟩ := (greatest A hA).1
  exact he.le.trans ((ratio_le A hW).mpr (h W hW))

lemma dim_le (W : Submodule ℚ (n → ℚ)) :
    (finrank ℚ W : ℝ) - finrank ℚ (kernel A) ≤ (1 + exponent A) * rank A W := by
  by_cases h : W ≤ kernel A
  · rw [(rank_zero A).mpr h, Nat.cast_zero, mul_zero, sub_nonpos]
    exact_mod_cast Submodule.finrank_mono h
  have hlt : kernel A < kernel A ⊔ W := lt_of_le_not_ge le_sup_left fun e ↦ h (le_sup_right.trans e)
  rw [← rank_sup]
  refine le_trans ?_ ((ratio_le A hlt).mp (ratio_le_exponent A hlt))
  gcongr
  exact Submodule.finrank_mono le_sup_right

lemma kernel_eq_of_zero (h : exponent A = 0) :
    vecSpan (algebraMap ℚ ℝ) (kernel A) = A.mulVecLin.ker := by
  refine Submodule.eq_of_le_of_finrank_le ((vecSpan_le_kernel A).mpr le_rfl) ?_
  rw [finrank_vecSpan]
  have he := add_nullity A ⊤
  rw [vecSpan_top, top_inf_eq] at he
  have hd := dim_le A ⊤
  rw [h, add_zero, one_mul, sub_le_iff_le_add] at hd
  norm_cast at hd
  omega

/-! ## Discreteness -/

lemma clear_matrix {i j : Type} [Finite i] [Finite j] (M : Matrix i j ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ N : Matrix i j ℤ, N.map (algebraMap ℤ ℚ) = (d : ℚ) • M := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (fun ij : i × j ↦ M ij.1 ij.2)
  choose N hN using h
  refine ⟨d, nonZeroDivisors.ne_zero d.prop, Matrix.of fun i j ↦ N (i,j), ?_⟩
  exact Matrix.ext fun i j ↦ (hN (i,j)).trans (by rw [zsmul_eq_mul]; rfl)

lemma exists_int_matrix (W : Submodule ℚ (n → ℚ)) :
    ∃ N : Matrix n n ℤ, (N.map (algebraMap ℤ ℝ)).mulVecLin.ker = vecSpan (algebraMap ℚ ℝ) W := by
  classical
  obtain ⟨U,h⟩ := W.exists_isCompl
  obtain ⟨d,hd,N,hN⟩ := clear_matrix (LinearMap.toMatrix' (U.projection W h.symm))
  refine ⟨N,?_⟩
  rw [IsScalarTower.algebraMap_eq ℤ ℚ ℝ, RingHom.coe_comp, ← Matrix.map_map, ← vecSpan_ker, hN]
  congr 1
  change ((Matrix.toLin') _).ker = W
  rw [map_smul, Matrix.toLin'_toMatrix', LinearMap.ker_smul _ _ (by exact_mod_cast hd),
    Submodule.ker_projection]

lemma discrete (h : exponent A = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, value A x ≠ 0 → c ≤ ‖value A x‖ := by
  obtain ⟨N,hN⟩ := exists_int_matrix (kernel A)
  rw [kernel_eq_of_zero A h] at hN
  let f := A.mulVecLin
  let g := (N.map (algebraMap ℤ ℝ)).mulVecLin
  let l := (f.ker.liftQ g hN.ge).comp f.quotKerEquivRange.symm.toLinearMap
  obtain ⟨c,hc,hl⟩ := Metric.continuous_iff.mp l.continuous_of_finiteDimensional 0 1 one_pos
  refine ⟨c,hc,?_⟩
  intro x hx
  let y := fun i ↦ (x i : ℝ)
  by_contra! hxy
  specialize hl _ (show dist (f.quotKerEquivRange (f.ker.mkQ y)) 0 < c by rwa [dist_zero_right])
  rw [map_zero, dist_zero_right, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at hl
  change ‖g y‖ < 1 at hl
  refine hx (show y ∈ f.ker from hN.le (show y ∈ g.ker from ?_))
  ext i
  have he : g y i = N.mulVec x i := by
    simp [g, y, Matrix.mulVec, dotProduct]
  have hlt := (norm_le_pi_norm (g y) i).trans_lt hl
  rw [he, Real.norm_eq_abs] at hlt
  norm_cast at hlt
  rw [abs_lt] at hlt
  rw [he, show N.mulVec x i = 0 by omega, Int.cast_zero, Pi.zero_apply]

/-! ## Boxes -/

def data (u : ℝ) : BoxData ∅ n where
  real := { ι := m, row := fun i ↦ (LinearMap.proj i).comp (applyQ A), wt := fun _ ↦ u }
  padic p := isEmptyElim p

variable {u : ℝ}

lemma cost (hu : 0 ≤ u) (W : Submodule ℚ (n → ℚ)) :
    (data A u).cost W = u * rank A W := by
  rw [BoxData.cost, Fintype.sum_empty, add_zero,
    Tests.cost_append_coords_uniform hu (fun _ ↦ rfl), Tests.rank_eq_span_range]
  change u * (finrank ℝ (Submodule.span ℝ (Set.range fun x : W ↦ applyQ A x))) = _
  rw [rank, Set.image_eq_range]
  rfl

lemma points {H s : ℝ} (hH : 0 ≤ H) (x) :
    x ∈ (data A u).box H s 0 ↔ ‖x‖ ≤ H ^ s ∧ ‖value A x‖ ≤ H ^ (s - u) := by
  rw [← applyQ_cast, pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hH (s-u))]
  simp only [BoxData.box, Set.mem_ofPred_eq, add_zero, IsEmpty.forall_iff, and_true]
  rfl

lemma conclusions (hb : IntegralBoxTheorem) {E : IntermediateField ℚ ℝ} (hE : ArchProperty E)
    (ha : ∀ i j, A i j ∈ E) (u : ℝ) : (data A u).Conclusions := by
  refine hb hE ⟨fun i x ↦ ?_,fun p ↦ isEmptyElim p⟩
  change applyQ A x i ∈ E
  rw [applyQ_eq]
  exact E.sum_mem fun j _ ↦ E.mul_mem (ha i j) (E.algebraMap_mem _)

variable (hA : A ≠ 0) (hc : ∀ u, (data A u).Conclusions)
include hA hc

lemma no_small {t : ℝ} (ht : exponent A < t) :
    ∀ᶠ H : ℝ in atTop, ∀ x, value A x ≠ 0 → ‖x‖ ≤ H → H ^ (-t) ≤ ‖value A x‖ := by
  have hu : 0 ≤ 1 + t := by linarith [exponent_nonneg A hA]
  obtain ⟨_,_,hf,_⟩ := (hc (1+t)).polygon
  obtain ⟨W,hW⟩ := hf 1
  have hsub : W ≤ kernel A := by
    have hk := hW.le (kernel A)
    rw [score, score, cost A hu, cost A hu, (rank_zero A).mpr le_rfl] at hk
    apply (rank_zero A).mp
    by_contra hn
    have hp : 0 < (rank A W : ℝ) := by positivity
    norm_num at hk
    nlinarith [dim_le A W]
  obtain ⟨δ,hδ,hle⟩ := hW.upper
  filter_upwards [eventually_ge_atTop 1, hle] with H hH hle x hx hxH
  rw [← applyQ_cast] at hx
  by_contra! hn
  refine hx (hsub (hle (Submodule.subset_span ⟨x, BoxData.mono_relax _ hH 1 hδ.le ?_, rfl⟩)))
  simpa [points A (zero_le_one.trans hH)] using And.intro hxH hn.le

theorem critical_span (hw : kernel A < W) (he : ratio A W = exponent A)
    {t c : ℝ} (ht : t < exponent A) (hpos : 0 < c) :
    ∀ᶠ H : ℝ in atTop, W ≤ Submodule.span ℚ
      (BoxData.cast '' {x | ‖x‖ ≤ c * H ∧ ‖value A x‖ ≤ H ^ (-t)}) := by
  have hp : 0 < 1 + exponent A := by linarith [exponent_nonneg A hA]
  obtain ⟨s,hs,hs'⟩ := exists_between (show max 0 ((1+t)/(1+exponent A)) < 1 by
    rw [max_lt_iff, div_lt_one hp]; exact ⟨one_pos, by linarith⟩)
  rw [max_lt_iff, div_lt_iff₀ hp] at hs
  obtain ⟨r,hr,hr'⟩ := exists_between hs'
  let u := s * (1 + exponent A)
  have hu : 0 ≤ u := (mul_pos hs.1 hp).le
  have hu' : r - u ≤ -t := by unfold u; linarith
  have hm (U) : score (data A u).cost s U ≤ score (data A u).cost s W := by
    rw [score, score, cost A hu, cost A hu]
    rw [ratio_eq A hw] at he
    unfold u
    have hs0 := hs.1
    linear_combination s * dim_le A U - s * he
  obtain ⟨δ,hδ,h⟩ := (hc u).span_of_max hm hr
  filter_upwards [h, eventually_ge_atTop 1, Arith.eventually_lt_mul_rpow hr' hpos]
    with H h hH hh
  rw [Real.rpow_one] at hh
  refine h.trans (Submodule.span_mono (Set.image_mono fun x hx ↦ ?_))
  have hx' := BoxData.mono_relax _ hH r (neg_nonpos.mpr hδ.le) hx
  rw [points A (zero_le_one.trans hH)] at hx'
  exact ⟨hx'.1.trans hh.le,hx'.2.trans (Real.rpow_le_rpow_of_exponent_le hH hu')⟩

theorem conclusion : Conclusion A where
  greatest := greatest A hA
  nonneg := exponent_nonneg A hA
  discrete := discrete A
  minResult := by
    refine minResult (fun H ↦ (isCompact_closedBall 0 H).finite_of_discrete.subset
      (fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2)) (Arith.MinLower.asymptotic
        (fun _ ht ↦ no_small A hA hc ht) ?_)
    intro t ht
    obtain ⟨W,hw,he⟩ := (greatest A hA).1
    filter_upwards [critical_span A hA hc hw he.symm ht one_pos] with H h
    by_contra hn
    refine hw.not_ge (h.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨x, ⟨hx,hv⟩, rfl⟩
    rw [one_mul] at hx
    change applyQ A _ = 0
    rw [applyQ_cast]
    exact not_ne_iff.mp fun hne ↦ hn ⟨x,hne,hx,hv⟩

end Rank

theorem RankCore.assemblyStep (hb : IntegralBoxTheorem) : RankCore := by
  intro E hE m n _ _ A hA ha
  exact Rank.conclusion A hA (Rank.conclusions A hb hE ha)

/-! ## Linear forms -/

namespace Single

variable {n : Type} [Fintype n] (y : n → ℝ)

def row : Matrix Unit n ℝ := Matrix.of fun _ ↦ y

omit [Fintype n] in
lemma row_ne (h : y ≠ 0) : row y ≠ 0 := fun e ↦ h (congrArg (fun A ↦ A ()) e)

lemma rank_one (W) (hw : Rank.kernel (row y) < W) : Rank.rank (row y) W = 1 :=
  le_antisymm ((Rank.rank_le ..).trans (by simp)) (Rank.rank_pos _ hw)

lemma value (x : n → ℤ) (i) : Rank.value (row y) x i = combination y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm ..

lemma dim : rationalRank y + finrank ℚ (Rank.kernel (row y)) = finrank ℚ (n → ℚ) := by
  classical
  let f := (LinearMap.proj ()).comp (Rank.applyQ (row y))
  have hf (x) : f x = ∑ i, y i * (x i : ℝ) := rfl
  have hk : Rank.kernel (row y) = f.ker :=
    le_antisymm (fun _ hx ↦ congrFun hx ()) (fun _ hx ↦ funext (fun _ ↦ hx))
  have hr : Submodule.span ℚ (Set.range y) = f.range := by
    rw [LinearMap.range_eq_map, ← (Pi.basisFun ℚ n).span_eq,
      Submodule.map_span, ← Set.range_comp]
    congr
    ext i
    simp [hf, Pi.single_apply, apply_ite]
  rw [rationalRank, hr, hk]
  exact f.finrank_range_add_finrank_ker

lemma exponent (h : y ≠ 0) : Rank.exponent (row y) = rationalRank y - 1 := by
  have htop := Rank.kernel_lt_top _ (row_ne y h)
  have hd := dim y
  rify at hd
  have he : Rank.ratio (row y) ⊤ = rationalRank y - 1 := by
    rw [Rank.ratio_eq _ htop, rank_one _ _ htop, finrank_top, Nat.cast_one]
    linarith
  refine le_antisymm (Rank.exponent_le _ (row_ne y h) ?_)
    (he.ge.trans (Rank.ratio_le_exponent _ htop))
  intro W hw
  rw [rank_one _ _ hw, Nat.cast_one]
  have hl := W.finrank_le
  rify at hl
  linarith

lemma result {E} (h : RankLaw E) (hy : y ≠ 0) (hm : ∀ i, y i ∈ E) :
    ListResult y (rationalRank y - 1) := by
  rw [← exponent y hy]
  have he (x : n → ℤ) : Rank.value (row y) x = fun _ ↦ combination y x :=
    funext (value y x)
  simpa [ListResult, he, funext_iff] using
    (h _ (row_ne y hy) fun _ ↦ hm).minResult

end Single

/-! ## Rational rank as dimension of a carrier -/

section

variable {K n : Type} [Field K] [CharZero K] [Finite n]

lemma rationalRank_le_carrier {y : n → K} {W : Submodule ℚ (n → ℚ)}
    (h : y ∈ vecSpan (algebraMap ℚ K) W) : rationalRank y ≤ finrank ℚ W := by
  let b := finBasis ℚ W
  have he : vecSpan (algebraMap ℚ K) W = Submodule.span K (Set.range fun i ↦ vecMap (algebraMap ℚ K) (b i)) := by
    have hw := congrArg (Submodule.map W.subtype) b.span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hw
    conv_lhs => rw [← hw, vecSpan_span_range]
    rfl
  rw [he] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ..).mp h
  refine le_trans ?_ ((rationalRank_le c).trans (by simp))
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨i,rfl⟩
  change y i ∈ Submodule.span ℚ (Set.range c)
  rw [← hc, Finset.sum_apply]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, vecMap_apply, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

lemma exists_carrier (y : n → K) :
    ∃ W : Submodule ℚ (n → ℚ), y ∈ vecSpan (algebraMap ℚ K) W ∧ finrank ℚ W = rationalRank y := by
  let U := Submodule.span ℚ (Set.range y)
  let lift (j) : U := ⟨y j, Submodule.subset_span ⟨j,rfl⟩⟩
  have := FiniteDimensional.span_of_finite ℚ (Set.finite_range y)
  let b := finBasis ℚ U
  let v (i) (j) := b.repr (lift j) i
  let W := Submodule.span ℚ (Set.range v)
  have h : y ∈ vecSpan (algebraMap ℚ K) W := by
    rw [vecSpan_span_range]
    refine (Submodule.mem_span_range_iff_exists_fun ..).mpr ⟨fun i ↦ b i, ?_⟩
    ext j
    rw [Finset.sum_apply]
    convert! congrArg U.subtype (b.sum_repr (lift j)) using 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, vecMap_apply, ← Algebra.smul_def, map_smul]
    rfl
  refine ⟨W, h, le_antisymm ?_ (rationalRank_le_carrier h)⟩
  exact (finrank_range_le_card _).trans (by rw [Fintype.card_fin]; exact le_rfl)

end

/-! ## Simultaneous approximation -/

namespace Sim

variable {n : Type} (θ : n → ℝ)

def v (i : Option n) : ℝ := i.elim 1 θ

lemma v_ne : v θ ≠ 0 := fun h ↦ one_ne_zero (α := ℝ) (congrFun h none)

def A : Matrix n (Option n) ℝ := by
  classical
  exact Matrix.of fun i j ↦ j.elim (θ i) fun k ↦ if k = i then -1 else 0

lemma mem {E : IntermediateField ℚ ℝ} (hm : ∀ i, θ i ∈ E) : ∀ i j, A θ i j ∈ E := by
  intro i j
  cases j
  · exact hm i
  · simp [A]
    split <;> simp

variable [Fintype n]

lemma eval (x : Option n → ℝ) (i) :
    (A θ).mulVec x i = x none * θ i - x (some i) := by
  classical
  simp [Matrix.mulVec, dotProduct, Fintype.sum_option, A, mul_comm, sub_eq_add_neg]

lemma ker : (A θ).mulVecLin.ker = Submodule.span ℝ {v θ} := by
  apply le_antisymm
  · intro x hx
    refine Submodule.mem_span_singleton.mpr ⟨x none, ?_⟩
    ext (_|i)
    · exact mul_one _
    · exact sub_eq_zero.mp ((eval θ x i).symm.trans (congrFun hx i))
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    change (A θ).mulVec (v θ) = 0
    ext
    simp [eval,v]

variable {W : Submodule ℚ (Option n → ℚ)}

lemma rank_mem (h : v θ ∈ vecSpan (algebraMap ℚ ℝ) W) :
    Rank.rank (A θ) W + 1 = finrank ℚ W := by
  have hl : Submodule.span ℝ {v θ} ≤ vecSpan (algebraMap ℚ ℝ) W :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h)
  rw [← Rank.add_nullity (A θ), ker, inf_eq_right.mpr hl, finrank_span_singleton (v_ne θ)]

variable {s : ℕ} (hs : 0 < s) (hr : rationalRank (v θ) = s+1)
include hs hr

omit hs in
lemma cases_rank (W) :
    Rank.rank (A θ) W = finrank ℚ W ∨
      Rank.rank (A θ) W + 1 = finrank ℚ W ∧ s ≤ Rank.rank (A θ) W := by
  by_cases h : v θ ∈ vecSpan (algebraMap ℚ ℝ) W
  · have hl := rationalRank_le_carrier h
    have he := rank_mem θ h
    exact Or.inr ⟨he,by omega⟩
  · left
    have he := Rank.add_nullity (A θ) W
    rwa [ker, (Submodule.disjoint_span_singleton.mpr (fun hm ↦ (h hm).elim)).eq_bot,
      finrank_bot, add_zero] at he

lemma kernel : Rank.kernel (A θ) = ⊥ := by
  have h := cases_rank θ hr (Rank.kernel (A θ))
  rw [(Rank.rank_zero _).mpr le_rfl] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

lemma ne : A θ ≠ 0 := by
  intro hz
  have h := kernel θ hs hr
  have : (1 : Option n → ℚ) ∈ Rank.kernel (A θ) := by
    rw [Rank.mem_kernel, Rank.applyQ_eq, hz]; simp
  rw [h, Submodule.mem_bot] at this
  exact one_ne_zero this

lemma exponent : Rank.exponent (A θ) = 1 / s := by
  have hp : 0 < (s : ℝ) := by positivity
  apply le_antisymm
  · refine Rank.exponent_le _ (ne θ hs hr) ?_
    intro W _
    rw [kernel θ hs hr, finrank_bot, Nat.cast_zero, sub_zero, add_mul, one_mul, one_div,
      ← div_eq_inv_mul]
    rcases cases_rank θ hr W with he | ⟨he,hl⟩
    · rw [he]
      exact le_add_of_nonneg_right (by positivity)
    · rw [← he, Nat.cast_add, Nat.cast_one]
      gcongr
      exact (one_le_div hp).mpr (by exact_mod_cast hl)
  · obtain ⟨W,hm,hw⟩ := exists_carrier (v θ)
    rw [hr] at hw
    have hlt : Rank.kernel (A θ) < W := by
      rw [kernel θ hs hr]
      exact bot_lt_iff_ne_bot.mpr fun hz ↦ by rw [hz, finrank_bot] at hw; simp at hw
    have he := Nat.succ.inj ((rank_mem θ hm).trans hw)
    refine le_trans ?_ (Rank.ratio_le_exponent _ hlt)
    rw [Rank.ratio, he, hw, kernel θ hs hr, finrank_bot]
    push_cast
    rw [sub_zero, add_div, div_self hp.ne', add_sub_cancel_left]

omit hs hr

lemma sim_le (q : ℤ) (p : n → ℤ) :
    simError θ q ≤ ‖fun i ↦ (q : ℝ) * θ i - p i‖ := by
  change _ ≤ ‖(q : ℝ) • θ - fun i ↦ (p i : ℝ)‖
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem ⟨p,rfl⟩

lemma round_eq (q : ℤ) :
    ‖fun i ↦ (q : ℝ) * θ i - round ((q : ℝ) * θ i)‖ = simError θ q := by
  refine le_antisymm ((Metric.le_infDist (Set.range_nonempty _)).mpr ?_) (sim_le θ q _)
  rintro _ ⟨p,rfl⟩
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
    le_trans (round_le _ (p i)) (norm_le_pi_norm (fun i ↦ (q : ℝ) * θ i - p i) i)

lemma least (q : ℤ) :
    IsLeast (Set.range fun p : n → ℤ ↦ ‖fun i ↦ (q : ℝ) * θ i - p i‖) (simError θ q) :=
  ⟨⟨_, round_eq θ q⟩, Set.forall_mem_range.mpr (sim_le θ q)⟩

lemma value (x : Option n → ℤ) :
    Rank.value (A θ) x = fun i ↦ (x none : ℝ) * θ i - x (some i) :=
  funext (eval θ _)

lemma down_nonneg (x : Option n → ℤ) (hx : Rank.value (A θ) x ≠ 0) (hq : 0 ≤ x none) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ ‖x‖ ∧ simError θ q ≤ ‖Rank.value (A θ) x‖ := by
  by_cases hz : x none = 0
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have he : Rank.value (A θ) x i = -(x (some i) : ℝ) := by simp [value,hz]
    have hi : x (some i) ≠ 0 := by simpa [he] using hi
    have hp : 1 ≤ ‖x (some i)‖ := by
      rw [Int.norm_eq_abs]
      exact_mod_cast (Int.one_le_abs hi)
    refine ⟨1,le_rfl,by simpa using hp.trans (norm_le_pi_norm ..),?_⟩
    refine le_trans ?_ (norm_le_pi_norm _ i)
    rw [he, norm_neg, ← round_eq]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ ?_
    exact (abs_sub_round _).trans ((by norm_num : (1:ℝ) / 2 ≤ 1).trans hp)
  · rw [value]
    exact ⟨_,by omega,(le_abs_self _).trans (norm_le_pi_norm x none), sim_le θ _ _⟩

lemma down (x : Option n → ℤ) (hx : Rank.value (A θ) x ≠ 0) :
    ∃ q : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ ‖x‖ ∧ simError θ q ≤ ‖Rank.value (A θ) x‖ := by
  by_cases h : 0 ≤ x none
  · exact down_nonneg θ x hx h
  have he : Rank.value (A θ) (-x) = -Rank.value (A θ) x := by ext; simp [value]; ring
  simpa [he] using down_nonneg θ (-x) (by simpa [he]) (neg_nonneg.mpr (le_of_not_ge h))

include hs hr

lemma up (q : ℤ) (hq : 1 ≤ q) :
    ∃ x, Rank.value (A θ) x ≠ 0 ∧ ‖x‖ ≤ (1 + ‖θ‖) * q ∧
      ‖Rank.value (A θ) x‖ ≤ 1 * simError θ q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x (i : Option n) : ℤ := i.elim q fun j ↦ round ((q : ℝ) * θ j)
  refine ⟨x, ?_, ?_, by rw [value, one_mul]; exact (round_eq θ q).le⟩
  · rw [← Rank.applyQ_cast]
    intro hz
    have h : BoxData.cast x ∈ Rank.kernel (A θ) := hz
    rw [kernel θ hs hr, Submodule.mem_bot] at h
    have : q = 0 := by exact_mod_cast (show (q : ℚ) = 0 from congrFun h none)
    omega
  · have hp : (0:ℝ) ≤ q := by linarith
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    rintro (_|i) <;> rw [Int.norm_eq_abs]
    · change |(q:ℝ)| ≤ _
      rw [abs_of_nonneg hp]
      nlinarith [norm_nonneg θ]
    · have aux (a b : ℝ) : |a| ≤ |b| + |b-a| := by grind
      refine (aux _ ((q : ℝ) * θ i)).trans ?_
      rw [abs_mul, abs_of_nonneg hp]
      have hl : _ := abs_sub_round ((q : ℝ) * θ i)
      have hi : |θ i| ≤ ‖θ‖ := norm_le_pi_norm θ i
      dsimp [x]
      nlinarith

lemma result {E} (h : RankLaw E) (hm : ∀ i, θ i ∈ E) : Simultaneous θ (1 / s) := by
  suffices m : MinResult (fun q : ℤ ↦ 1 ≤ q) (fun q ↦ q) (simError θ) (1 / s) from
    ⟨least θ, fun hq ↦ m.asymptotic.lower.error_pos hq,m,m.ordinary (by positivity)⟩
  have ha := (h _ (ne θ hs hr) (mem θ hm)).minResult.asymptotic
  rw [exponent θ hs hr] at ha
  refine minResult (fun H ↦ (Set.finite_Icc 1 ⌊H⌋).subset fun _ hq ↦
    ⟨hq.1,Int.le_floor.mpr hq.2⟩) ?_
  exact (ha.lower.transfer_scaled (by positivity) one_pos (up θ hs hr)).asymptotic
    (ha.upper.transfer (down θ))

end Sim

theorem ListsCore.assemblyStep : ListsCore := by
  intro E h
  refine ⟨fun y ↦ Single.result y h, ?_,
    fun θ hm _ hs hr ↦ Sim.result θ hs hr h hm⟩
  intro ι _ _ y hy hm
  rw [← rationalRank_independent hy]
  exact Single.result y h (fun he ↦ hy.ne_zero (Classical.ofNonempty) (congrFun he _)) hm

end OAI.NumberTheory.Transcendence.CurvePeriods.Approx

end
end
end
