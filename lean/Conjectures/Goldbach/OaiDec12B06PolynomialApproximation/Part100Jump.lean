import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.LinearAlgebra.Matrix.Integer
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part023PowBound
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part040Spec
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part052Algebraic
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part063Assembly
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part066Integer
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part072Arc
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part091Game
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part093Restriction
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Spec
section

/-!
# Link to swap construction (paper 6)

To connect upstream, it will suffice to supply loop gates in
the form of membership in `Loop.GatePrimitives` for the class
of primitives coming from curves.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

/-- The key obstruction for any comparison that's a rational
projection of one equipped with loops admitting gates (actually, we
only ask that loops come by repetitions from some primitives endowed
with gate availability). -/
def GateKeyFromArm : Prop :=
  KeyFromArm Loop.GatePrimitives

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Descent
section

/-!
# Descent for the subspace theorem

* Transport projective product results along field extensions.
* It suffices to work with the joint subspace property over arbitrarily
  large Galois number fields containing i, provided we can capture any given
  archimedean coefficient over large enough choices of field. We formulate
  this capture hypothesis as eventual membership in prescribed coefficient
  fields. See `descent`. Compare cor:extension of paper 6.
* Also record some details on models of algebraic closures of completions
  and compatibility with coefficients lying in the completion.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Descent

open Arith NumberField Filter
open scoped Classical

local instance fieldbpi133p0 : OAI.piProjectionType (@primes_fact) := @primes_fact

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
variable {d : Type} [Fintype d]

/-! ## Clarifications on the product statements -/

/-- In particular, when considering matrices with entries in a coefficient
subfield, it makes no difference to test linear independence over that
subfield or over the ambient field. -/
lemma map_li_iff {k l : Type*} [Field k] [Field l] (M : Matrix d d k) (f : k →+* l) :
    LinearIndependent l (M.map f).row ↔ LinearIndependent k M.row := by
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.linearIndependent_rows_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  change (f.mapMatrix M).det ≠ 0 ↔ _
  rw [← f.map_det, map_ne_zero_iff f f.injective]

omit [Fintype d] in
/-- Agreement with the base-two normalization in the manuscript. -/
lemma exp_mul_height (a : ℝ) (x : d → K) :
    Real.exp (a * projHt x) =
      (2 : ℝ) ^ (a * ∑ᶠ v : Place K, v.weight * (Real.log (supNormAt v x) / Real.log 2)) := by
  rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_finsum]
  unfold projHt
  have h := (Real.log_pos (x := 2) (by norm_num)).ne'
  simp only [mul_left_comm (Real.log 2), mul_div_cancel₀ _ h]

/-- At a finite place we really do model `overline{K_v}` with its norm.
Take `p = v.resPrime` in this lemma. It applies to any embedding
representing the place, as used in `ProjectiveAt`. -/
lemma finite_closure_model {p : ℕ} [Fact p.Prime] (v : PPlace K p)
    (σ : K →+* PadicAlgCl p) (h : ∀ x, ‖σ x‖ = v.place.abv x) :
    ∃ τ : v.place.Completion →+* PadicAlgCl p, (∀ x, ‖τ x‖ = ‖x‖) ∧
      (∀ x, τ (algebraMap K _ x) = σ x) ∧
      (letI := τ.toAlgebra; IsAlgClosure v.place.Completion (PadicAlgCl p)) := by
  let f := v.extension σ ((PPlace.ofHom_eq_iff _ _).mpr h)
  refine ⟨f.toRingHom, v.norm_algHom f, v.extension_apply σ _, ?_⟩
  let := f.toRingHom.toAlgebra
  have : IsScalarTower ℚ_[p] v.place.Completion (PadicAlgCl p) :=
    .of_algebraMap_eq fun x => (f.commutes x).symm
  exact ⟨inferInstance, .tower_top (K := ℚ_[p]) _⟩

lemma exists_realization (v : Place K) :
    ∃ τ : v.Completion →+* closureAt v.base, ∀ x, ‖τ x‖ = ‖x‖ := by
  cases v with
  | inf w => exact ⟨_, Place.Infinity.norm_embedding w⟩
  | fin w =>
    let v : PPlace K w.resPrime.val := ⟨w,rfl⟩
    obtain ⟨τ,hτ,_⟩ := finite_closure_model v _ v.norm_embedding
    exact ⟨τ,hτ⟩

variable {P : IntermediateField ℚ ℂ} (hP : qbar ≤ P)

include hP in
lemma coeffFieldAt_algebraicClosure (b) :
    algebraicClosure ℚ _ ≤ coeffFieldAt P b := by
  cases b
  · exact hP
  · exact le_rfl

/-- Pull back an intermediate field across an embedding; making it an
intermediate field over K by the compatibility assumption. -/
def pull {L D : Type} [Field L] [CharZero L] [Algebra K L] [Field D] [CharZero D]
    (E : IntermediateField ℚ D) (σ : L →+* D) (h : ∀ x : K, σ (algebraMap K L x) ∈ E) :
    IntermediateField K L :=
  { E.comap σ.toRatAlgHom with algebraMap_mem' := h }

/-- Intersection of the coefficient field with the completion. -/
def cut {v : Place K} (τ : v.Completion →+* closureAt v.base) :
    IntermediateField K v.Completion :=
  pull (coeffFieldAt P v.base) τ fun x => coeffFieldAt_algebraicClosure hP v.base
    (mem_algebraicClosure_iff.mpr
      (((Algebra.IsIntegral.isIntegral (R := ℚ) x).map
      (τ.comp (algebraMap K _)).toRatAlgHom).isAlgebraic))

lemma cut_mem {v : Place K} (τ : v.Completion →+* closureAt v.base) (x) :
    x ∈ cut hP τ ↔ τ x ∈ coeffFieldAt P v.base := Iff.rfl

/-- Comment following def:joint. -/
theorem joint_cut (h : GeneralProjective P) (S : Marks K)
    (τ : ∀ v : S, v.val.Completion →+* closureAt v.val.base)
    (hτ : ∀ v x, ‖τ v x‖ = ‖x‖) :
    JointSubspace S (fun v => cut hP (τ v)) := by
  intro d _ hd M hM hE
  change ProductConclusion S (fun v x i => ‖(M v).mulVec (fun j => algebraMap K _ (x j)) i‖)
  let σ v := (τ v).comp (algebraMap K _)
  have hp := h K S d hd σ (fun v _ => by simp [σ, hτ]) (fun v => (M v).map (τ v))
    (fun v => (map_li_iff ..).mpr (hM v)) (fun v i j => (cut_mem ..).mp (hE v i j))
  convert hp using 1
  funext v x i
  rw [← hτ v, (τ v).map_mulVec]
  rfl

/-! ## Local lifts -/

omit [NumberField K] in
lemma eq_or_conj (σ τ : K →+* ℂ) (h : ∀ x, ‖σ x‖ = ‖τ x‖) :
    σ = τ ∨ ComplexEmbedding.conjugate σ = τ :=
  InfinitePlace.mk_eq_iff.mp (InfinitePlace.ext _ _ h)

/-- Extend the embedding representing the restriction of w, to a norm-preserving
embedding of w's completion. -/
lemma lift (j : F →+* K) (w : Place K) {b : Option Nat.Primes} (hb : w.base = b)
    (σ : F →+* closureAt b) (hσ : ∀ x, ‖σ x‖ = w.abv (j x)) :
    ∃ τ : w.Completion →+* closureAt b, (∀ x, ‖τ x‖ = ‖x‖) ∧
      (∀ x, τ (algebraMap K _ (j x)) = σ x) := by
  subst b
  cases w with
  | inf v =>
    let τ := Place.Infinity.embedding v
    let σ₀ := τ.comp ((algebraMap K _).comp j)
    have hτ : ∀ x, ‖τ x‖ = ‖x‖ := Place.Infinity.norm_embedding v
    change F →+* ℂ at σ
    change ∀ x, ‖σ x‖ = _ at hσ
    rcases eq_or_conj σ₀ σ (by simp [hσ, σ₀, hτ]) with h|h
    · exact ⟨τ, hτ, RingHom.congr_fun h⟩
    · refine ⟨ComplexEmbedding.conjugate τ, ?_, RingHom.congr_fun h⟩
      intro x
      change ‖ComplexEmbedding.conjugate τ x‖ = _
      rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj, hτ]
  | fin v =>
    let p := v.resPrime.val
    let w : PPlace K p := ⟨v,rfl⟩
    change F →+* PadicAlgCl p at σ
    have h₀ : PPlace.ofHom p (w.embedding.comp j) = PPlace.ofHom p σ :=
      (PPlace.ofHom_eq_iff ..).mpr fun x => by
        rw [RingHom.comp_apply, w.norm_embedding, PPlace.abv_ofHom]
        exact (hσ x).symm
    obtain ⟨g,hg⟩ := (PPlace.ofHom_eq_iff_exists_aut ..).mp h₀
    let τ := g.toAlgHom.comp (w.extension w.embedding w.ofHom_embedding)
    refine ⟨τ.toRingHom, w.norm_algHom τ, fun x => ?_⟩
    change g (w.extension _ _ (algebraMap K w.place.Completion (j x))) = _
    rw [PPlace.extension_apply]
    exact hg x

/-! ## Global descent along a field extension -/

variable (j : F →+* K) (S : Marks F)

lemma finite_above :
    (Place.comap j ⁻¹' {v | v ∈ S}).Finite :=
  S.finite_set.preimage' fun v _ => Place.finite_comap j v

/-- Mark all places above marked places. -/
def above : Marks K :=
  ⟨((finite_above j S).preimage Place.fin_injective.injOn).toFinset⟩

lemma mem_above {w : Place K} : w ∈ above j S ↔ w.comap j ∈ S := by
  cases w with
  | inf _ => exact Iff.rfl
  | fin _ =>
    rw [Marks.mem_fin]
    exact Set.Finite.mem_toFinset _

def below (w : above j S) : S :=
  ⟨w.val.comap j, (mem_above ..).mp w.property⟩

lemma above_empty (h : S.finite = ∅) : (above j S).finite = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w
  rw [← Marks.mem_fin, mem_above, Place.comap_fin, Marks.mem_fin, h]
  simp

lemma sum_weight_above (v : S) :
    (∑ w : above j S with below j S w = v, w.val.weight) = v.val.weight := by
  rw [Finset.sum_filter, ← Place.sum_weight_comap j v.val]
  rw [← finsum_eq_sum_of_fintype]
  let f (w : Place K) := if Place.comap j w = v.val then w.weight else 0
  have h := finsum_subtype_eq_finsum_cond (f := f) (· ∈ above j S)
  convert h using 1
  · apply finsum_congr
    intro w
    simp only [f, Subtype.ext_iff, below]
  · apply finsum_congr
    intro w
    by_cases hw : w ∈ above j S
    · simp [hw, f]
    · have : Place.comap j w ≠ v.val :=
        fun he => hw ((mem_above ..).mpr (he.symm ▸ v.property))
      simp [hw, this]

lemma normalizedProduct_above
    {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (x : d → F) :
    normalizedProduct n (fun k => j (x k)) = normalizedProduct m x := by
  unfold normalizedProduct
  rw [← Finset.prod_fiberwise _ (below j S)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← sum_weight_above j S v, Real.rpow_sum_of_nonneg
    (div_nonneg (hm ..) (supNormAt_nonneg ..)) (fun w _ => w.val.weight_pos.le)]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨_,rfl⟩ := Finset.mem_filter.mp hw
  rw [h, supNormAt_map]
  rfl

lemma of_above {m : S → (d → F) → d → ℝ}
    {n : above j S → (d → K) → d → ℝ}
    (hm : ∀ v x i, 0 ≤ m v x i)
    (h : ∀ w x i, n w (fun k => j (x k)) i = m (below j S w) x i)
    (hn : ProductConclusion (above j S) n) : ProductConclusion S m := by
  intro ε hε
  obtain ⟨U,hU,hsol⟩ := hn ε hε
  let J : (d → F) →ₛₗ[j] (d → K) :=
    { toFun := fun x i => j (x i)
      map_add' := fun _ _ => funext fun _ => map_add j _ _
      map_smul' := fun _ _ => funext fun _ => map_mul j _ _ }
  refine ⟨U.image (Submodule.comap J), ?_, ?_⟩
  · intro W hW
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hW
    intro e
    apply hU V hV
    apply top_unique
    rw [← (Pi.basisFun K d).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have : Pi.basisFun F d i ∈ V.comap J := e.symm ▸ Submodule.mem_top
    rw [Submodule.mem_comap] at this
    have hJ : J (Pi.basisFun F d i) = Pi.basisFun K d i := by
      ext k
      change j _ = _
      by_cases hki : k = i <;> simp [hki]
    rwa [hJ] at this
  intro x hx hi
  have hx' : (fun k => j (x k)) ≠ 0 :=
    fun r => hx (funext fun k => (map_eq_zero j).mp (congrFun r k))
  rw [← normalizedProduct_above j S hm h, ← projHt_map j] at hi
  obtain ⟨V,hV,hxV⟩ := hsol _ hx' hi
  exact ⟨_, Finset.mem_image_of_mem _ hV, hxV⟩

/-- Coefficients at all places simultaneously. -/
abbrev Coeff (K : Type) [Field K] [NumberField K] :=
  ∀ w : Place K, IntermediateField K w.Completion

def marks (E : Coeff K) (T : Marks K) : LocalCoeff T :=
  fun w => E w.val

/-- Any compatible embedding can realize x in the coefficient field. -/
def Captures (E : Coeff K) (b : Option Nat.Primes) (x : closureAt b) : Prop :=
  ∀ (w : Place K), w.base = b →
    ∀ (τ : w.Completion →+* closureAt b), (∀ y, ‖τ y‖ = ‖y‖) →
      x ∈ τ '' (E w : Set w.Completion)

lemma of_capture (hd : 2 ≤ Fintype.card d) (E : Coeff K)
    (h : JointSubspace (above j S) (marks E _))
    (σ : ∀ v : S, F →+* closureAt v.val.base) (hσ : ∀ v x, ‖σ v x‖ = v.val.abv x)
    (L : ∀ v : S, Matrix d d (closureAt v.val.base))
    (hL : ∀ v : S, LinearIndependent (closureAt v.val.base) (L v).row)
    (hc : ∀ v i k, Captures E _ (L v i k)) :
    ProductConclusion S (fun v x i => ‖(L v).mulVec (fun k => σ v (x k)) i‖) := by
  have lift_row (w : above j S) : let v := below j S w
      ∃ M : Matrix d d w.val.Completion,
      LinearIndependent w.val.Completion M.row ∧ (∀ i k, M i k ∈ E w.val) ∧
      ∀ (x : d → F) i, ‖M.mulVec (fun k => algebraMap K _ (j (x k))) i‖ =
        ‖(L v).mulVec (fun k => σ v (x k)) i‖ := by
    intro v
    have hb : w.val.base = v.val.base := (w.val.base_comap j).symm
    obtain ⟨τ,hτ,r⟩ := lift j _ hb (σ v) (fun x => (hσ v x).trans (w.val.abv_comap j x))
    choose m hm he using fun i k => hc v i k _ hb τ hτ
    have e : (Matrix.of m).map τ = L v := Matrix.ext he
    refine ⟨Matrix.of m, (map_li_iff _ τ).mp (e.symm ▸ hL v), hm, ?_⟩
    intro x i
    rw [← hτ, τ.map_mulVec, ← e]
    simp only [Function.comp_def, r]
  choose M hli hM happ using lift_row
  exact of_above j S (fun _ _ _ => norm_nonneg _)
    (n := fun w y i => ‖(M w).mulVec (fun k => algebraMap K _ (y k)) i‖) happ
    (h d hd M hli hM)

/-! ## Large Galois stages -/

abbrev Stage := FiniteGaloisIntermediateField ℚ qbar

scoped instance stage_NumberField (L : Stage) : NumberField L :=
  @NumberField.mk _ _ _ L.finiteDimensional

scoped instance stage_IsGalois (L : Stage) : IsGalois ℚ L := L.isGalois

lemma eventually_mem (x : qbar) :
    ∀ᶠ L : Stage in atTop, x ∈ L.toIntermediateField :=
  (eventually_ge_atTop (.adjoin ℚ {x} : Stage)).mono fun _ =>
    FiniteGaloisIntermediateField.adjoin_simple_le_iff.mp

variable (F) in
lemma eventually_embeds :
    ∀ᶠ L : Stage in atTop, Nonempty (F →+* L) := by
  let f : F →ₐ[ℚ] qbar := IsAlgClosed.lift
  let b := Module.finBasis ℚ F
  filter_upwards [eventually_all.mpr fun i => eventually_mem (f (b i))] with L h
  refine ⟨f.toRingHom.codRestrict L.toIntermediateField fun x => ?_⟩
  rw [← b.sum_repr x]
  change f _ ∈ _
  rw [map_sum]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, f.commutes, ← Algebra.smul_def]
  exact L.toIntermediateField.smul_mem (h i)

variable {D : Type} [Field D] [CharZero D] [IsAlgClosed D]

lemma eventually_factors (f : F →+* D) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ j : F →+* L, ∀ x, τ (j x) = f x := by
  filter_upwards [eventually_embeds F] with L h τ
  let j : F →+* L := h.some
  obtain ⟨σ,hσ⟩ := Emb.exists_comp_eq j f
  let := τ.toAlgebra
  let a := σ.toRatAlgHom
  refine ⟨(a.restrictNormal L).toRingHom.comp j, fun x =>
    (a.restrictNormal_commutes L (j x)).trans (RingHom.congr_fun hσ x)⟩

lemma eventually_in_image {y : D} (hy : IsAlgebraic ℚ y) :
    ∀ᶠ L : Stage in atTop, ∀ τ : L →+* D, ∃ x, τ x = y := by
  let k := IntermediateField.adjoin ℚ {y}
  let : NumberField k :=
    @NumberField.mk _ _ _ (IntermediateField.adjoin.finiteDimensional hy.isIntegral)
  filter_upwards [eventually_factors (algebraMap k D)] with L h τ
  obtain ⟨j,hj⟩ := h τ
  exact ⟨_, hj ⟨y, IntermediateField.subset_adjoin ℚ _ rfl⟩⟩

lemma eventually_rootI :
    ∀ᶠ L : Stage in atTop, Nonempty (RootI L) :=
  (eventually_mem RootI.QI).mono fun _ h => ⟨⟨⟨_,h⟩,Subtype.ext RootI.QI_sq⟩⟩

/-! ## Descent -/

/-- At large stages with a chosen i, prescribe local coefficient fields. -/
abbrev Staged := ∀ (L : Stage), RootI L → Coeff L

variable (E : Staged)

lemma eventually_algebraic (b : Option Nat.Primes) {x : closureAt b} (hx : IsAlgebraic ℚ x) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  filter_upwards [eventually_in_image hx] with L h i w hw τ _
  obtain ⟨y,hy⟩ := h (τ.comp (algebraMap L _))
  exact ⟨_, (E L i w).algebraMap_mem y, hy⟩

/-- Eventual membership in the archimedean fields, at all places via
their chosen orientations. -/
def eventualField : IntermediateField ℚ ℂ := {
  carrier := {x | ∀ᶠ L : Stage in atTop, ∀ (i : RootI L) (v : InfinitePlace L),
    (i.equiv v).symm x ∈ E L i (.inf v)}
  algebraMap_mem' x := .of_forall fun L i v => by
    rw [eq_ratCast, map_ratCast]
    rw [← map_ratCast (algebraMap L _)]
    exact IntermediateField.algebraMap_mem ..
  mul_mem' hx hy := (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_mul]; exact mul_mem (h i v) (k i v)
  , add_mem' hx hy := (Eventually.and hx hy).mono fun L ⟨h,k⟩ i v => by
    rw [map_add]; exact add_mem (h i v) (k i v)
  inv_mem' x hx := Eventually.mono hx fun L h i v => by
    rw [map_inv₀]; exact inv_mem (h i v) }

lemma mem_eventualField (x : ℂ) :
    x ∈ eventualField E ↔ ∀ᶠ L : Stage in atTop, ∀ (i : RootI L) (v : InfinitePlace L),
      (i.equiv v).symm x ∈ E L i (.inf v) := Iff.rfl

lemma qbar_le_eventualField : qbar ≤ eventualField E := by
  intro x hx
  rw [mem_eventualField]
  filter_upwards [eventually_in_image (mem_algebraicClosure_iff.mp hx)] with L h i v
  obtain ⟨y,hy⟩ := h (i.embedding v)
  rw [← hy, ← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
  exact IntermediateField.algebraMap_mem ..

lemma eventually_infinity {x : ℂ} (hx : x ∈ eventualField E)
    (hy : starRingEnd ℂ x ∈ eventualField E) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) none x := by
  rw [mem_eventualField] at hx hy
  filter_upwards [hx,hy] with L h k i w hw τ hτ
  cases w with
  | fin v => cases hw
  | inf v =>
    change _ →+* ℂ at τ
    change ∀ y, ‖τ y‖ = ‖y‖ at hτ
    rcases eq_or_conj (i.equiv v).toRingHom τ
        (fun y => (i.norm_equiv v y).trans (hτ y).symm) with rfl|rfl
    · exact ⟨_, h i v, RingEquiv.apply_symm_apply ..⟩
    refine ⟨_, k i v, ?_⟩
    rw [ComplexEmbedding.conjugate_coe_eq]
    exact (congrArg (starRingEnd ℂ) ((i.equiv v).apply_symm_apply _)).trans
      (Complex.conj_conj x)

variable (hE : P ≤ eventualField E) (hc : ∀ x ∈ P, starRingEnd ℂ x ∈ P)
include hE hc

lemma eventually_captures (b) {x : closureAt b} (hx : x ∈ coeffFieldAt P b) :
    ∀ᶠ L : Stage in atTop, ∀ i, Captures (E L i) b x := by
  cases b with
  | none => exact eventually_infinity E (hE hx) (hE (hc _ hx))
  | some _ => exact eventually_algebraic E _ (mem_algebraicClosure_iff.mp hx)

/-- To establish `ProjectiveAt`, it suffices to have archimedean
coefficient coverage and the joint property over the large fields, for the
marks above the original ones. In particular, if only archimedean places
are marked below then the same restriction suffices above (`above_empty`). -/
theorem descent
    (h : ∀ (L : Stage) (i : RootI L) (j : F →+* L),
      JointSubspace (above j S) (marks (E L i) _)) :
    ProjectiveAt S P := by
  intro d _ hd σ hσ M hM hm
  have he : ∀ᶠ L : Stage in atTop, ∀ v r s i, Captures (E L i) _ (M v r s) :=
    eventually_all.mpr fun v => eventually_all.mpr fun r => eventually_all.mpr fun s =>
      eventually_captures E hE hc _ (hm v r s)
  obtain ⟨L,hL,⟨j⟩,⟨i⟩⟩ := (he.and ((eventually_embeds F).and eventually_rootI)).exists
  exact of_capture j S hd (E L i) (h L i j) σ hσ M hM (fun _ _ _ => hL _ _ _ _)

omit hE hc

/-- The potentially smaller coefficient fields needed to run an extension
argument: only ground-field coefficients at finite places. -/
def narrow (i : RootI K) : Coeff K
  | .inf v => cut hP (i.equiv v).toRingHom
  | .fin _ => ⊥

lemma mem_narrow_inf (i : RootI K) (v : InfinitePlace K)
    (x : (Place.inf v).Completion) :
    x ∈ narrow hP i (.inf v) ↔ i.equiv v x ∈ P :=
  Iff.rfl

lemma le_eventualField_narrow :
    P ≤ eventualField (fun _ i => narrow hP i) := by
  intro x hx
  rw [mem_eventualField]
  exact .of_forall fun L i v => by
    rw [mem_narrow_inf, RingEquiv.apply_symm_apply]
    exact hx

include hc in
/-- Special case: combine with the polygon theorem's
`AllGeneric → JointSubspace` for cor:extension of paper 6. -/
theorem descent_narrow
    (h : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
          (i : RootI K) (T : Marks K),
        (S.finite = ∅ → T.finite = ∅) →
        JointSubspace T (marks (narrow hP i) T)) :
    ProjectiveAt S P :=
  descent S _ (le_eventualField_narrow hP) hc
    (fun L i j => h L i (above j S) (above_empty j S))

end Descent
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Projective.Proof
section

/-!
# Subspace theorem for curve periods

Proof of thm:projective by assembling the following inputs.

* Curves supply comparison matrices generating the period field after
  sufficient base extension, equipped with associated arc data
  (`ArcPrimitivesGenerate`).
* Arc data yield loop gates (`ArcLeGate`).
* Swap/bridge/boost/etc., in the form `GateKeyFromArm`, give the key obstruction.
* Geometry and key reduction yield convergence for Betti systems - directly
  in the trivial case, with an algebraic proxy in the general case.
* Frame transfer gives the joint subspace property from this convergence.

We first apply these last two steps just in the trivial case, giving the
algebraic proxy via the polygon theorem. We then apply them unrestricted.
Finally we descend from large number fields using the coefficient coverage.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Descent NumberField

namespace ArmClass

variable (P : ArmClass) {K : Type} [Field K] [NumberField K] (i : RootI K)

lemma joint [GeometryResults] [Reduction]
    (frame : FrameTransfer) (h : KeyFromArm P) (S : Marks K) :
    JointSubspace S ((P.family i).coeff i S) := by
  -- Trivial comparisons also belong to this family.
  have htr : (CmpFamily.trivial K).Converges i S := by
    intro n _ _ c hc
    rw [(CmpFamily.trivial_mem c).mp hc]
    exact Reduction.trivial i S (fun _ _ _ => family_key h (P.family i).one) n
  have joint0 : JointSubspace S ⊥ := by
    intro d _ hd M hli hM
    exact frame i _ S htr d hd M hli
      (fun v k l => (bot_le : (⊥ : LocalCoeff S) ≤ (CmpFamily.trivial K).coeff i S) v (hM v k l))
  obtain ⟨f,g⟩ := GeometryResults.polygon.equivs (⊥ : LocalCoeff S)
  have proxy := g.mp (f.mp joint0)
  exact frame i _ S
    (Reduction.general i S (P.family i)
      (fun _ _ _ _ hc => family_key h hc) proxy)

def staged : Staged := fun _ i => (P.family i).field i

lemma of_entryField {n : Type} [Fintype n] {c : Comparison K n}
    (hc : (P.family i).mem c) {v : InfinitePlace K} {z : ℂ}
    (hz : z ∈ c.entryField i v) :
    (i.equiv v).symm z ∈ (P.family i).field i (.inf v) := by
  let E := (((P.family i).field i (.inf v)).restrictScalars ℚ).comap
    (i.equiv v).symm.toRingHom.toRatAlgHom
  suffices c.entryField i v ≤ E from this hz
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  change (i.equiv v).symm x ∈ (P.family i).field i (.inf v)
  rcases hx with ⟨y,rfl⟩ | ⟨j,k,rfl⟩
  · rw [← i.equiv_algebraMap, RingEquiv.symm_apply_apply]
    exact IntermediateField.algebraMap_mem ..
  · exact (P.family i).entry_mem i hc (.inf v) j k

lemma captured {z : ℂ} (hz : Generates P z) : z ∈ eventualField P.staged := by
  obtain ⟨k,hk,h⟩ := hz
  rw [mem_eventualField]
  filter_upwards [eventually_factors (algebraMap k ℂ)] with L hL i v
  obtain ⟨f,hf⟩ := hL (i.embedding v)
  obtain ⟨d,_,_,A,hA,hz⟩ := h L i v f hf
  exact P.of_entryField i (family_mem hA) hz

lemma captured_adjoin {z : ℂ} (hz : z ∈ IntermediateField.adjoin qbar {w | Generates P w}) :
    z ∈ eventualField P.staged := by
  let E := IntermediateField.extendScalars (qbar_le_eventualField P.staged)
  have : IntermediateField.adjoin qbar {w | Generates P w} ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun _ hw => P.captured hw
  exact this hz

end ArmClass

theorem ProjectiveTheorem.assemblyStep
    (gen : ArcPrimitivesGenerate) (gate : Loop.ArcLeGate)
    (key : GateKeyFromArm) [GeometryResults] [Reduction] (frame : FrameTransfer) :
    ProjectiveTheorem := by
  have key' : KeyFromArm ArcPrimitives := KeyFromArm.mono gate key
  have h : PeriodComplex ≤ eventualField ArcPrimitives.staged :=
    fun _ hz => ArcPrimitives.captured_adjoin (gen hz)
  intro K _ _ S
  exact descent S _ h (fun _ => Curves.conj_mem_periodField)
    (fun _ i _ => ArcPrimitives.joint i frame key' _)

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Swap.Jump
section

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods
namespace Swap

open Matrix NumberField Pace Arith Bridge

/-! ## Two integral matrix facts -/

section

variable {a b τ : Type} [Fintype a] [Fintype b] [Fintype τ]

/-- Clear denominator. -/
lemma int_mat (M : Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : Matrix a b ℤ, B.map (Int.castRingHom ℂ) = (c : ℂ) • M.map (algebraMap ℚ ℂ) := by
  refine ⟨M.den, Nat.pos_of_ne_zero M.den_ne_zero, M.num, ?_⟩
  ext i j
  change (M.num i j : ℂ) = M.den * (M i j : ℂ)
  rw [mul_comm]
  exact_mod_cast (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i j)

/-- Simultaneous clearing. -/
lemma int_mats (M : τ → Matrix a b ℚ) :
    ∃ c : ℕ, 0 < c ∧ ∃ B : τ → Matrix a b ℤ,
      ∀ t, (B t).map (Int.castRingHom ℂ) = (c : ℂ) • (M t).map (algebraMap ℚ ℂ) := by
  obtain ⟨c, hc, B, hB⟩ := int_mat (Matrix.of fun i (j : b × τ) => M j.2 i j.1)
  refine ⟨c, hc, fun t => Matrix.of fun i j => B i (j,t), ?_⟩
  intro t
  ext i j
  exact congrArg (fun A => A i (j,t)) hB

omit [Fintype a] in
/-- Bound images of integral boxes by a constant factor. -/
lemma column_bound (B : Matrix a b ℤ) {c : ℕ}
    (h : ∀ i, ∑ j, (B i j).natAbs ≤ c)
    {t : Type} {V : ℕ} (y : Matrix b t ℤ) (hy : ∀ i j, (y i j).natAbs ≤ V)
    (i : a) (k : t) :
    ((B * y) i k).natAbs ≤ c * V := by
  rw [Matrix.mul_apply]
  refine (Int.natAbs_sum_le ..).trans (le_trans ?_ (Nat.mul_le_mul_right _ (h i)))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun _ _ => by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (hy ..)

end

open Seed (Cells)

/-! ## Matching displacements -/

open MvPolynomial (C X)

variable {n : Type} {L s : ℕ}

def jumpMat (z : Jump L s n) : Matrix n (Cells L) ℤ :=
  Matrix.of fun i c => (z c i).val

lemma jumpMat_bound (z : Jump L s n) (i : n) (c : Cells L) :
    (jumpMat z i c).natAbs ≤ K L s := by
  have ⟨h₁,h₂⟩ := (z c i).property
  change (z c i).val.natAbs ≤ K L s
  omega

lemma exists_jump (B : Matrix n (Cells L) ℤ)
    (h : ∀ i c, (B i c).natAbs ≤ K L s) :
    ∃ z : Jump L s n, jumpMat z = B :=
  ⟨fun c i => ⟨B i c, by have := h i c; constructor <;> omega⟩, rfl⟩

def outerVars (j : n ↪ Lane L) : Matrix n (Samples L) (IntPoly L) :=
  Matrix.of fun i t => X (j i, t)

variable [Fintype n] {d : Type}

/-- Outer variable gets paired with displacements via an integral projection. -/
def outer (j : n ↪ Lane L) (P : Matrix n d ℤ) :
    Matrix d (Samples L) (IntPoly L) :=
  (P.map C)ᵀ * outerVars j

def overC (L : ℕ) : IntPoly L →+* Poly L :=
  MvPolynomial.map (Int.castRingHom ℂ)

lemma overC_outer (j : n ↪ Lane L) (P : Matrix n d ℤ) :
    (outer j P).map (overC L) = ((P.map (Int.castRingHom ℂ)).map C)ᵀ * (outerVars j).map (overC L) := by
  rw [outer, Matrix.map_mul, transpose_map]
  congr 2
  ext
  simp [overC]

variable {F : Type} [Field F] [NumberField F]
variable [Fintype d] [DecidableEq d] {A : Arm F d}

/-- Suffices to match jumps matrix-wise. -/
lemma displacement_vector {U V H : ℕ} [NeZero V]
    (S : Stage A L U V H) (σ : Emb) (x : Matrix d (Cells L) ℤ)
    (j : n ↪ Lane L) (P : Matrix n d ℤ) (T : Matrix n n ℂ) (z : Jump L s n)
    (ho : S.outer = outer j P)
    (h : P.map (Int.castRingHom ℂ) * A.cmp.mat (S.place σ) * x.map (Int.castRingHom ℂ) = Tᵀ * (jumpMat z).map (Int.castRingHom ℂ)) :
    S.displacement σ x = vector j T z := by
  have hη : S.η = ((P.map (Int.castRingHom ℂ)).map C)ᵀ * (outerVars j).map (overC L) := by
    rw [Stage.η, ho]
    exact overC_outer j P
  funext i
  rcases i with ⟨c|k, t⟩
  · rw [vector, Stage.displacement]
    simp only [fromRows_apply_inl]
    rw [hη, ← Matrix.mul_assoc, ← transpose_mul, ← Matrix.map_mul, ← Matrix.mul_assoc,
      h, Matrix.map_mul, transpose_mul, transpose_map, transpose_transpose, Matrix.mul_assoc]
    simp [Matrix.mul_apply, outerVars, overC, jumpMat]
  · rfl

/-! ## Integral jump criterion -/

variable {i : RootI F}

lemma via_integral (hl : A.Lifted Loop.GatePrimitives i)
    (v : InfinitePlace F)
    {τ : Type} [Finite τ] {views : Emb → τ → Prop}
    {hi : Matrix n n ℂ} {lo : τ → Matrix n n ℂ}
    (good : ∀ σ t, views σ t → RootI.Good σ)
    (P : Matrix n d ℤ)
    (B : Matrix d n ℤ)
    (Z : τ → Matrix n d ℤ)
    (hB : P.map (Int.castRingHom ℂ) * A.cmp.mat v * B.map (Int.castRingHom ℂ) = hiᵀ)
    (hZ : ∀ σ t, views σ t →
      P.map (Int.castRingHom ℂ) * A.cmp.mat (i.move v σ) = (lo t)ᵀ * (Z t).map (Int.castRingHom ℂ)) :
    AdmitsSwap d views hi lo := by
  obtain ⟨c,hc⟩ := Finite.exists_le fun i => ∑ j, (B i j).natAbs
  obtain ⟨e,he⟩ := Finite.exists_le fun x : τ × n => ∑ j, (Z x.1 x.2 j).natAbs
  apply admitsSwap_of_jump hl v (max c e)
  intro L s U V H _ b T hu hv j
  refine ⟨outer j P, good, ?_, ?_⟩
  · intro z
    refine ⟨B * jumpMat z, ?_, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    · intro i k
      exact (column_bound B (c := max c e) (fun i => le_max_of_le_left (hc i))
        _ (jumpMat_bound z) i k).trans hu
    · rw [Stage.place_inclusion, Matrix.map_mul, ← Matrix.mul_assoc, hB]
  · intro σ t ht y hy
    obtain ⟨z,hz⟩ := exists_jump (Z t * y) (fun i k =>
      (column_bound (Z t) (c := max c e) (fun i => le_max_of_le_right (he (t,i)))
        _ hy i k).trans hv)
    refine ⟨z, displacement_vector _ _ _ _ P _ _ rfl ?_⟩
    rw [hz, Matrix.map_mul, ← Matrix.mul_assoc, ← hZ σ t ht]; rfl

/-! ## Projection gives integral jump criterion -/

variable [DecidableEq n] {cmp : Comparison F n} {S : Marks F}

lemma projected (hl : A.Lifted Loop.GatePrimitives i)
    (p : Projection A.cmp cmp) (D : KeyData i cmp S) :
    ∃ h l : ℕ, 0 < h ∧ 0 < l ∧
      AdmitsSwap d D.views (D.High h) (D.Low l) := by
  obtain ⟨a, ha, P, hP⟩ := int_mat p.mat
  obtain ⟨Q,hQ⟩ := p.exists_rightInverse
  obtain ⟨b, hb, B, hB⟩ := int_mat (Q * (D.r D.tilt)ᵀ)
  obtain ⟨l, hl₀, Z, hZ⟩ := int_mats fun t : S =>
    ((D.r t)ᵀ)⁻¹ * P.map (Int.castRingHom ℚ)
  refine ⟨a * b, l, Nat.mul_pos ha hb, hl₀,
    via_integral hl D.star (fun _ _ h => h.1) P B (fun t => Z t.2) ?_ ?_⟩
  · rw [hP, hB, Matrix.smul_mul, p.intertwine, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.map_mul, ← Matrix.mul_assoc p.mat, hQ, Matrix.one_mul,
      transpose_map, smul_smul, KeyData.High, Betti.chart, transpose_smul, transpose_mul,
      transpose_transpose, Nat.cast_mul]
  · intro σ t ht
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl₀.ne'
    have hm : (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = P.map (Int.castRingHom ℂ) := by
      ext
      exact map_intCast (algebraMap ℚ ℂ) _
    have hu : IsUnit (D.r t.2)ᵀ := by rw [isUnit_transpose]; exact D.unit t.2
    rw [← ht.2, KeyData.Low, Betti.chart, transpose_smul, transpose_mul, transpose_transpose,
      Matrix.smul_mul, hZ, Matrix.mul_smul, inv_smul_smul₀ hl', Matrix.mul_assoc,
      ← transpose_map, ← Matrix.map_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hu), Matrix.one_mul,
      hm, hP, Matrix.smul_mul, p.intertwine, Matrix.mul_smul]

end Swap

theorem GateKeyFromArm.assemblyStep (bridge : Bridge.KeyFromSwap) :
    GateKeyFromArm := by
  intro F _ _ i d _ _ A hl n _ _ cmp p S D
  obtain ⟨h,l,hh,hl,swap⟩ := Swap.projected hl p D
  exact bridge D hh hl swap

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
