import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part029SinglePlace

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Greedy
section

/-! # Optimal bases of local tests

Existence and properties of a greedy (maximum weight) basis, and
basic API for flags and linear maps respecting them (`Pulls`).
To compare costs via arbitrary linear combinations see also
`le_cost_of_mem_flag`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A : Tests K L V} {B : Tests K L W} {C : Tests K L X}
  {E : IntermediateField K L}

/-! ## Flags and filtered morphisms -/

/-- Precomposition by f. -/
def pre (L : Type) [Field L] [Algebra K L] (f : V →ₗ[K] W) :
    (W →ₗ[K] L) →ₗ[L] (V →ₗ[K] L) where
  toFun ℓ := ℓ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pre_apply (f : V →ₗ[K] W) (g : W →ₗ[K] L) : pre L f g = g.comp f := rfl

lemma pre_injective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Surjective f) : Injective (pre L f) := by
  intro ℓ ℓ' h
  ext w
  obtain ⟨v, rfl⟩ := hf w
  exact DFunLike.congr_fun h v

lemma pre_surjective (L : Type) [Field L] [Algebra K L] {f : V →ₗ[K] W}
    (hf : Injective f) : Surjective (pre L f) := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro ℓ
  exact ⟨ℓ.comp g, by rw [pre_apply, LinearMap.comp_assoc, hg]; rfl⟩

lemma Spans.comp (h : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).Spans := by
  change Submodule.span L (Set.range (pre L f ∘ B.row)) = ⊤
  rw [Set.range_comp, ← Submodule.map_span, h, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (pre_surjective L hf)

lemma Spans.restrict (h : A.Spans) (U : Submodule K V) : (A.restrict U).Spans :=
  h.comp U.subtype_injective

lemma DefinedOver.comp (h : B.DefinedOver E) (f : V →ₗ[K] W) :
    (B.comp f).DefinedOver E := fun j x => h j (f x)

lemma DefinedOver.restrict (h : A.DefinedOver E) (U : Submodule K V) :
    (A.restrict U).DefinedOver E := h.comp U.subtype

lemma DefinedOver.sub (h : A.DefinedOver E) [Finite J] (r : J → A.ι) :
    (A.sub r).DefinedOver E := fun j => h (r j)

lemma row_mem_flag_of_le {i : A.ι} {s : ℝ} (h : s ≤ A.wt i) :
    A.row i ∈ A.flag s :=
  Submodule.subset_span ⟨i,h,rfl⟩

lemma row_mem_flag (A : Tests K L V) (i) : A.row i ∈ A.flag (A.wt i) :=
  row_mem_flag_of_le le_rfl

lemma flag_le_iff {s : ℝ} {p : Submodule L (V →ₗ[K] L)} :
    A.flag s ≤ p ↔ ∀ i, s ≤ A.wt i → A.row i ∈ p := by
  constructor
  · exact fun h _ hi => h (row_mem_flag_of_le hi)
  · intro h
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact h i hi

lemma flag_antitone (A : Tests K L V) : Antitone A.flag :=
  fun _ _ h => flag_le_iff.mpr fun _ hi => row_mem_flag_of_le (h.trans hi)

lemma Spans.flag_eq_top (h : A.Spans) {s : ℝ} (hw : ∀ i, s ≤ A.wt i) :
    A.flag s = ⊤ := by
  apply top_unique
  calc
    _ = _ := h.symm
    _ ≤ _ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (hw i)

lemma Pulls.mem {f : V →ₗ[K] W} (h : A.Pulls B f) {s} {ℓ} (hℓ : ℓ ∈ B.flag s) :
    ℓ.comp f ∈ A.flag s := by
  have : B.flag s ≤ (A.flag s).comap (pre L f) :=
    flag_le_iff.mpr fun i hi => A.flag_antitone hi (h i)
  exact this hℓ

lemma Pulls.trans {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls B f) (k : B.Pulls C g) :
    A.Pulls C (g.comp f) :=
  fun i => h.mem (k i)

lemma Pulls.refl (A : Tests K L V) : A.Pulls A LinearMap.id :=
  fun i => A.row_mem_flag i

lemma pulls_comp (B : Tests K L W) (f : V →ₗ[K] W) : (B.comp f).Pulls B f :=
  fun i => (B.comp f).row_mem_flag i

lemma pulls_restrict (A : Tests K L V) (U : Submodule K V) : (A.restrict U).Pulls A U.subtype :=
  A.pulls_comp _

lemma pulls_sub (A : Tests K L V) [Finite J] (r : J → A.ι) :
    A.Pulls (A.sub r) LinearMap.id :=
  fun j => A.row_mem_flag (r j)

lemma Pulls.of_comp {f : V →ₗ[K] W} {g : W →ₗ[K] X} (h : A.Pulls C (g.comp f)) :
    A.Pulls (C.comp g) f :=
  fun i => h i

/-! ## Bases -/

lemma IsBasis.spans_sub [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (A.sub r).Spans := h.1

lemma IsBasis.spans [Finite J] {r : J → A.ι} (h : A.IsBasis r) : A.Spans := by
  apply top_unique
  refine h.1.ge.trans (Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨r i,rfl⟩

lemma IsBasis.injective [Finite J] {r : J → A.ι} (h : A.IsBasis r) : Injective r :=
  fun _ _ h' => h.2.injective (congrArg A.row h')

def IsBasis.basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    Basis J L (V →ₗ[K] L) :=
  Basis.mk h.2 h.1.ge

lemma IsBasis.coe_basis [Finite J] {r : J → A.ι} (h : A.IsBasis r) :
    (h.basis : J → _) = A.row ∘ r := by
  simp [basis]

lemma IsBasis.basis_apply [Finite J] {r : J → A.ι} (h : A.IsBasis r) (j) :
    h.basis j = A.row (r j) :=
  congrFun h.coe_basis _

/-- A greedy basis: one of maximum total weight. -/
structure Optimal (A : Tests K L V) [Fintype J] (r : J → A.ι) : Prop where
  isBasis : A.IsBasis r
  sum_eq : ∑ i, A.wt (r i) = A.cost

section
variable [FiniteDimensional K V]

lemma IsBasis.card [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    Fintype.card J = finrank K V := by
  rw [← finrank_linearMap_self K L, finrank_eq_card_basis h.basis]

lemma isBasis_of_li [Fintype J] {r : J → A.ι} (hc : Fintype.card J = finrank K V)
    (h : LinearIndependent L (A.row ∘ r)) : A.IsBasis r :=
  ⟨h.span_eq_top_of_card_eq_finrank' (by rw [hc, finrank_linearMap_self]), h⟩

lemma IsBasis.reindex [Fintype J] {r : J → A.ι} (h : A.IsBasis r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.IsBasis (r ∘ e) :=
  isBasis_of_li ((Fintype.card_congr e).trans h.card) (h.2.comp _ e.injective)

lemma Optimal.reindex [Fintype J] {r : J → A.ι} (h : A.Optimal r)
    {I : Type} [Fintype I] (e : I ≃ J) : A.Optimal (r ∘ e) :=
  ⟨h.isBasis.reindex e, (e.sum_comp (A.wt ∘ r)).trans h.sum_eq⟩

lemma Spans.exists_isBasis (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r := by
  obtain ⟨I,r,hr,span,li⟩ := exists_linearIndependent' L A.row
  have : Finite I := .of_injective _ hr
  let := Fintype.ofFinite I
  have hr : A.IsBasis r := ⟨span.trans h,li⟩
  exact ⟨_, hr.reindex (Fintype.equivFinOfCardEq hr.card).symm⟩

omit [FiniteDimensional K V] in
private lemma candidates_finite (A : Tests K L V) :
    Set.Finite {b | ∃ r : Fin (finrank K V) → A.ι, A.IsBasis r ∧ ∑ i, A.wt (r i) = b} := by
  refine (Set.finite_range (fun r : Fin (finrank K V) → A.ι => ∑ i, A.wt (r i))).subset ?_
  rintro _ ⟨r, _, rfl⟩
  exact ⟨r,rfl⟩

lemma Spans.exists_optimal (h : A.Spans) :
    ∃ r : Fin (finrank K V) → A.ι, A.Optimal r := by
  obtain ⟨u,hu⟩ := h.exists_isBasis
  obtain ⟨r,hr,he⟩ := Set.Nonempty.csSup_mem (by exact ⟨_,u,hu,rfl⟩) A.candidates_finite
  exact ⟨r,hr,he⟩

lemma Spans.exists_optimal' (h : A.Spans) [Fintype J] (hc : Fintype.card J = finrank K V) :
    ∃ r : J → A.ι, A.Optimal r := by
  obtain ⟨_,hr⟩ := h.exists_optimal
  exact ⟨_,hr.reindex (Fintype.equivFinOfCardEq hc)⟩

lemma IsBasis.le_cost [Fintype J] {r : J → A.ι} (h : A.IsBasis r) :
    ∑ i, A.wt (r i) ≤ A.cost := by
  let e := (Fintype.equivFinOfCardEq h.card).symm
  exact le_csSup A.candidates_finite.bddAbove ⟨_, h.reindex e, e.sum_comp (A.wt ∘ r)⟩

lemma Spans.cost_eq_sum [Fintype A.ι] (h : A.Spans)
    (hc : Fintype.card A.ι = finrank K V) : A.cost = ∑ i, A.wt i := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  rw [← hr.sum_eq]
  exact (Equiv.ofBijective r
    ⟨hr.isBasis.injective, Finite.injective_iff_surjective.mp hr.isBasis.injective⟩).sum_comp A.wt

lemma Spans.wt_dim_le (h : A.Spans) {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * finrank K V ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm (r i))

lemma Spans.le_wt_dim (h : A.Spans) {m : ℝ} (hm : ∀ i, A.wt i ≤ m) :
    A.cost ≤ m * finrank K V := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, mul_comm]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hm (r i))

lemma Spans.cost_const (h : A.Spans) {m : ℝ} (hm : ∀ i, A.wt i = m) :
    A.cost = m * finrank K V :=
  le_antisymm (h.le_wt_dim fun i => (hm i).le) (h.wt_dim_le fun i => (hm i).ge)

lemma Spans.cost_dim_zero (h : A.Spans) (hc : finrank K V = 0) : A.cost = 0 := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  have : IsEmpty (Fin (finrank K V)) := by rw [hc]; infer_instance
  rw [← hr.sum_eq, Finset.univ_eq_empty, Finset.sum_empty]

/-! ## Exchange -/

omit [FiniteDimensional K V] in
lemma update_li [DecidableEq J] (b : Basis J K V) {x : V} {i : J}
    (hx : b.repr x i ≠ 0) : LinearIndependent K (update (b : J → V) i x) := by
  refine b.linearIndependent.update _ _ ⟨1, one_mem _, b.repr x, mem_nonZeroDivisors_of_ne_zero hx, ?_⟩
  rw [one_smul, b.linearCombination_repr]

variable [Fintype J]

lemma sum_apply_update {α : Type} [DecidableEq J] (f : α → ℝ) (g : J → α) (i : J) (x : α) :
    ∑ j, f (update g i x j) = f x - f (g i) + ∑ j, f (g j) := by
  change (∑ j, (f ∘ update g i x) j) = _
  rw [comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => f (g j)) (Finset.mem_univ i),
    ← Finset.erase_eq]
  rw [← add_assoc, sub_add_cancel]
  rfl

namespace Optimal

variable {r : J → A.ι}

/-- In the expansion of any row in a greedy basis, only terms of
at least that weight occur. -/
lemma wt_le (h : A.Optimal r) {i : J} {j : A.ι}
    (hc : h.isBasis.basis.repr (A.row j) i ≠ 0) : A.wt j ≤ A.wt (r i) := by
  classical
  have : A.IsBasis (update r i j) := by
    apply isBasis_of_li h.isBasis.card
    rw [comp_update, ← h.isBasis.coe_basis]
    exact update_li _ hc
  have hb := this.le_cost
  rw [sum_apply_update, h.sum_eq, add_le_iff_nonpos_left] at hb
  exact sub_nonpos.mp hb

lemma repr_eq_zero (h : A.Optimal r) {s : ℝ} {ℓ} (hℓ : ℓ ∈ A.flag s)
    {i : J} (hi : A.wt (r i) < s) : h.isBasis.basis.repr ℓ i = 0 := by
  have : A.flag s ≤ LinearMap.ker (h.isBasis.basis.coord i) := by
    refine flag_le_iff.mpr fun j hj => ?_
    change h.isBasis.basis.repr (A.row j) i = 0
    by_contra hc
    exact hi.not_ge (hj.trans (h.wt_le hc))
  exact this hℓ

/-- A greedy basis is filtered-equivalent to the entire family. -/
lemma pulls (h : A.Optimal r) : (A.sub r).Pulls A LinearMap.id := by
  intro j
  change A.row j ∈ _
  rw [← h.isBasis.basis.sum_repr (A.row j)]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : h.isBasis.basis.repr (A.row j) i = 0
  · rw [hi, zero_smul]
    exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    rw [h.isBasis.basis_apply]
    exact row_mem_flag_of_le (A := A.sub r) (i := i) (h.wt_le hi)

end Optimal

lemma exists_perm_repr (b : Basis J K V) {x : J → V} (hli : LinearIndependent K x) :
    ∃ σ : Equiv.Perm J, ∀ i, b.repr (x i) (σ i) ≠ 0 := by
  classical
  have := (b.is_basis_iff_det.mp ⟨hli,
    hli.span_eq_top_of_card_eq_finrank' (finrank_eq_card_basis b).symm⟩).ne_zero
  rw [Basis.det_apply, Matrix.det_apply'] at this
  obtain ⟨σ,_,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
  exact ⟨σ,fun i => Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul h) i (Finset.mem_univ _)⟩

lemma le_cost_of_mem_flag (h : A.Spans) {x : J → V →ₗ[K] L} {w : J → ℝ}
    (hc : Fintype.card J = finrank K V) (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal' hc
  obtain ⟨σ,hσ⟩ := exists_perm_repr hr.isBasis.basis hli
  calc
    _ ≤ ∑ i, A.wt (r (σ i)) := by
      apply Finset.sum_le_sum
      intro i _
      exact le_of_not_gt fun hi => hσ i (hr.repr_eq_zero (hw i) hi)
    _ = A.cost := (Equiv.sum_comp σ (A.wt ∘ r)).trans hr.sum_eq

/-! ## Restriction and quotient inequalities -/

omit [FiniteDimensional K V] in
private lemma li_sum {I : Type} [Fintype I] {f : V →ₗ[K] W}
    {x : I → V} {y : J → V} (hx : LinearIndependent K (f ∘ x)) (hy : LinearIndependent K y)
    (h0 : ∀ j, f (y j) = 0) :
    LinearIndependent K (Sum.elim x y) := by
  rw [Fintype.linearIndependent_iff] at hx hy ⊢
  intro g h
  rw [Fintype.sum_sum_type] at h
  have h1 := congrArg f h
  simp only [map_add, map_sum, map_smul, Sum.elim_inr, h0, smul_zero, Finset.sum_const_zero, add_zero,
    map_zero] at h1
  have hi : ∀ i, g (.inl i) = 0 := hx _ h1
  simp only [hi, zero_smul, Finset.sum_const_zero, zero_add] at h
  rintro (i|j)
  · exact hi i
  · exact hy _ h j

variable [FiniteDimensional K W]

/-- Along a short exact sequence, if the quotient map respects
filtrations, restricted cost on kernel plus cost on quotient is at
most cost on total space. -/
lemma Pulls.cost_add_cost_le [FiniteDimensional K X]
    {f : V →ₗ[K] W} (h : A.Pulls B f) (hA : A.Spans) (hB : B.Spans)
    (hf : Surjective f)
    {g : X →ₗ[K] V} (hg : Injective g) (hgf : LinearMap.range g = LinearMap.ker f) :
    (A.comp g).cost + B.cost ≤ A.cost := by
  obtain ⟨r, hr⟩ := (hA.comp hg).exists_optimal
  obtain ⟨s, hs⟩ := hB.exists_optimal
  have he : _ = _ := Fintype.sum_sum_type
    (Sum.elim ((A.comp g).wt ∘ r) (B.wt ∘ s))
  simp only [Sum.elim_inl, Sum.elim_inr, comp_apply, hr.sum_eq, hs.sum_eq] at he
  rw [← he]
  refine le_cost_of_mem_flag
    (x := Sum.elim (A.row ∘ r) (pre L f ∘ B.row ∘ s)) hA ?_ ?_ ?_
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      ← f.finrank_range_add_finrank_ker, LinearMap.range_eq_top.mpr hf, finrank_top,
      ← hgf, LinearMap.finrank_range_of_inj hg, add_comm]
  · apply li_sum (f := pre L g)
    · exact hr.isBasis.2
    · exact hs.isBasis.2.map' _ (LinearMap.ker_eq_bot.mpr (pre_injective L hf))
    · intro j
      ext x
      have : f (g x) = 0 :=
        LinearMap.mem_ker.mp (hgf.le ⟨x,rfl⟩)
      change B.row (s j) (f (g x)) = 0
      rw [this,map_zero]
  · rintro (i|j)
    · exact A.row_mem_flag (r i)
    · exact h (s j)

lemma Pulls.cost_surjective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Surjective f) :
    (A.restrict (LinearMap.ker f)).cost + B.cost ≤ A.cost :=
  h.cost_add_cost_le hA hB hf (Submodule.subtype_injective _) (Submodule.range_subtype _)

omit [FiniteDimensional K W] in
lemma Pulls.cost_ker_range {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) :
    (A.restrict (LinearMap.ker f)).cost + (B.restrict (LinearMap.range f)).cost ≤ A.cost := by
  have h' : A.Pulls (B.restrict _) f.rangeRestrict := fun j => h j
  rw [← f.ker_rangeRestrict]
  exact h'.cost_surjective hA (hB.restrict _) (LinearMap.range_eq_top.mp f.range_rangeRestrict)

omit [FiniteDimensional K V] in
lemma Spans.cost_bot (hA : A.Spans) : (A.restrict ⊥).cost = 0 :=
  (hA.restrict _).cost_dim_zero (by simp)

lemma Pulls.cost_bijective {f : V →ₗ[K] W} (h : A.Pulls B f)
    (hA : A.Spans) (hB : B.Spans) (hf : Bijective f) : B.cost ≤ A.cost := by
  have h' := h.cost_surjective hA hB hf.2
  rwa [LinearMap.ker_eq_bot.mpr hf.1, hA.cost_bot, zero_add] at h'

lemma Pulls.cost_id {A' : Tests K L V} (h : A.Pulls A' LinearMap.id)
    (hA : A.Spans) (hB : A'.Spans) : A'.cost ≤ A.cost :=
  h.cost_bijective hA hB bijective_id

lemma Spans.cost_equiv (hB : B.Spans) (e : V ≃ₗ[K] W) :
    (B.comp e.toLinearMap).cost = B.cost := by
  have hA := hB.comp (f := e.toLinearMap) e.injective
  have h : B.Pulls (B.comp e.toLinearMap) e.symm.toLinearMap := by
    apply Pulls.of_comp
    simpa using Pulls.refl B
  exact le_antisymm (h.cost_bijective hB hA e.symm.bijective)
    ((B.pulls_comp _).cost_bijective hA hB e.bijective)

omit [FiniteDimensional K W] in
lemma Spans.cost_comp (hB : B.Spans) {f : V →ₗ[K] W} (hf : Injective f) :
    (B.comp f).cost = (B.restrict (LinearMap.range f)).cost :=
  (hB.restrict _).cost_equiv (LinearEquiv.ofInjective f hf)

lemma Spans.cost_top (hA : A.Spans) : (A.restrict ⊤).cost = A.cost :=
  hA.cost_equiv (Submodule.topEquiv)

lemma Spans.cost_le_sub (hA : A.Spans) (U : Submodule K V)
    {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * (finrank K V - (finrank K U : ℝ)) ≤ A.cost - (A.restrict U).cost := by
  let T : Tests K L (V ⧸ U) :=
    { ι := _
      row := finBasis L ((V ⧸ U) →ₗ[K] L)
      wt := fun _ => m }
  have hT : T.Spans := (finBasis L ((V ⧸ U) →ₗ[K] L)).span_eq
  have h : A.Pulls T U.mkQ := by
    intro i
    rw [hA.flag_eq_top hm]
    trivial
  have h' := h.cost_surjective hA hT U.mkQ_surjective
  rw [U.ker_mkQ, hT.cost_const (m := m) (fun _ => rfl)] at h'
  rw [← U.finrank_quotient_add_finrank, Nat.cast_add, add_sub_cancel_right]
  exact le_sub_iff_add_le'.mpr h'

lemma Spans.cost_le_diff (hA : A.Spans) {U T : Submodule K V} (h : T ≤ U)
    {m : ℝ} (hm : ∀ i, m ≤ A.wt i) :
    m * (finrank K U - (finrank K T : ℝ)) ≤ (A.restrict U).cost - (A.restrict T).cost := by
  have hi := Submodule.inclusion_injective h
  have hh := (hA.restrict U).cost_le_sub (LinearMap.range (Submodule.inclusion h)) hm
  rw [LinearMap.finrank_range_of_inj hi, ← (hA.restrict U).cost_comp hi] at hh
  exact hh

/-- There are only finitely many possible restriction costs. -/
lemma Spans.finite_cost (hA : A.Spans) :
    Set.Finite (Set.range fun U => (A.restrict U).cost) := by
  classical
  let := Fintype.ofFinite A.ι
  refine (Set.finite_range (fun s : Finset A.ι => ∑ i ∈ s, A.wt i)).subset ?_
  rintro _ ⟨U,rfl⟩
  obtain ⟨r, hr⟩ := (hA.restrict U).exists_optimal
  change (A.restrict U).cost ∈ _
  rw [← hr.sum_eq]
  exact ⟨Finset.univ.image r, Finset.sum_image hr.isBasis.injective.injOn⟩
end

/-! ## Coordinate API -/

lemma definedOver_basis [Fintype J] (b : Basis J K V) :
    A.DefinedOver E ↔ ∀ i j, A.row i (b j) ∈ E := by
  refine ⟨fun h i j => h i (b j), fun h i x => ?_⟩
  rw [← b.sum_repr x, map_sum]
  exact E.sum_mem fun j _ => by
    rw [map_smul, Algebra.smul_def]
    exact E.mul_mem (E.algebraMap_mem _) (h _ _)

variable [Finite d] [Finite J]

lemma matrix_apply (T : Tests K L (d → K)) (i : T.ι) (j : d) :
    T.matrix i j = T.row i (Pi.basisFun K d j) :=
  Basis.constr_symm_apply _ _ _ _

lemma matrix_ofMatrix (K : Type) [Field K] [Algebra K L] (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).matrix = M := by
  ext i j
  exact congrFun (((Pi.basisFun K d).constr L).symm_apply_apply (M i)) j

lemma ofMatrix_matrix (T : Tests K L (d → K)) :
    ofMatrix K T.matrix T.wt = T := by
  cases T with
  | mk I R w =>
    change mk I (fun j => ((Pi.basisFun K d).constr L)
      (((Pi.basisFun K d).constr L).symm (R j))) w = _
    simp only [LinearEquiv.apply_symm_apply]

lemma definedOver_matrix (T : Tests K L (d → K)) :
    T.DefinedOver E ↔ ∀ i j, T.matrix i j ∈ E := by
  let := Fintype.ofFinite d
  simp only [matrix_apply]
  exact definedOver_basis _

lemma ofMatrix_definedOver (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).DefinedOver E ↔ ∀ i j, M i j ∈ E := by
  rw [definedOver_matrix, matrix_ofMatrix]

lemma matrix_li_iff (T : Tests K L (d → K)) :
    LinearIndependent L T.matrix.row ↔ LinearIndependent L T.row := by
  -- row coordinates are via a linear equivalence
  let e := ((Pi.basisFun K d).constr (M' := L) L).symm
  exact ⟨LinearIndependent.of_comp e.toLinearMap, fun h => h.map' e.toLinearMap e.ker⟩

lemma ofMatrix_cost {d : Type} [Fintype d] (K : Type) [Field K] [Algebra K L] {M : Matrix d d L}
    (h : LinearIndependent L M.row) (w : d → ℝ) :
    (ofMatrix K M w).cost = ∑ i, w i := by
  let : Fintype (ofMatrix K M w).ι := inferInstanceAs (Fintype d)
  exact (ofMatrix_spans K h w).cost_eq_sum (finrank_fintype_fun_eq_card K).symm

variable (K L d)

lemma coords_apply (i : d) (x : d → K) :
    (coords K L d).row i x = algebraMap K L (x i) := rfl

lemma matrix_coords [DecidableEq d] :
    (coords K L d).matrix = (1 : Matrix d d L) := by
  ext i j
  rw [matrix_apply, coords_apply, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply]
  split <;> simp

lemma coords_li : LinearIndependent L (coords K L d).row := by
  classical
  let := Fintype.ofFinite d
  rw [← matrix_li_iff, matrix_coords]
  exact (Matrix.linearIndependent_rows_iff_isUnit (A := (1 : Matrix d d L))).mpr isUnit_one

lemma coords_spans : (coords K L d).Spans := by
  let h : Fintype d := Fintype.ofFinite d
  let : Fintype (coords K L d).ι := h
  apply (coords_li K L d).span_eq_top_of_card_eq_finrank'
  rw [finrank_linearMap_self, finrank_fintype_fun_eq_card]

lemma coords_definedOver (E : IntermediateField K L) : (coords K L d).DefinedOver E :=
  fun _ _ => E.algebraMap_mem _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Mag
section

/-! # Weighted magnitudes

Local magnitude estimates, notably functoriality up to a
factor constant in time for filtered maps.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [NormedField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

open Real

variable (A : Tests K L V) (t : ℝ)

private lemma finite_mag (x : V) :
    Set.Finite (insert 0 (Set.range fun j => exp (A.wt j * t) * ‖A.row j x‖)) :=
  (Set.finite_range _).insert _

lemma mag_nonneg (x : V) : 0 ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert _ _)

lemma le_mag (j : A.ι) (x : V) :
    exp (A.wt j * t) * ‖A.row j x‖ ≤ A.mag t x :=
  le_csSup (A.finite_mag t x).bddAbove (Set.mem_insert_of_mem _ (Set.mem_range_self j))

lemma norm_le (j : A.ι) (x : V) :
    ‖A.row j x‖ ≤ exp (-(A.wt j * t)) * A.mag t x := by
  rw [exp_neg, le_inv_mul_iff₀ (exp_pos _)]
  exact A.le_mag _ _ _

variable {A t}

lemma mag_le {x : V} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b) : A.mag t x ≤ b := by
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl|⟨j,rfl⟩)
  · exact hb
  · exact h j

lemma mag_le_iff {x : V} {b : ℝ} (hb : 0 ≤ b) :
    A.mag t x ≤ b ↔ ∀ j, exp (A.wt j * t) * ‖A.row j x‖ ≤ b :=
  ⟨fun h j => (A.le_mag t j x).trans h, mag_le hb⟩

lemma mag_le_exp {x : V} {u : ℝ} :
    A.mag t x ≤ exp u ↔ ∀ j, ‖A.row j x‖ ≤ exp (u - A.wt j * t) := by
  simp only [mag_le_iff (exp_pos u).le, exp_sub, le_div_iff₀' (exp_pos _)]

lemma mag_le_rpow {x : V} {H s : ℝ} (hH : 0 < H) :
    A.mag (log H) x ≤ H ^ s ↔ ∀ j, ‖A.row j x‖ ≤ H ^ (s - A.wt j) := by
  simp only [rpow_def_of_pos hH, mag_le_exp, sub_mul, mul_comm (log H)]

variable (A t)

lemma mag_zero : A.mag t 0 = 0 :=
  le_antisymm (mag_le le_rfl (by simp)) (mag_nonneg ..)

lemma mag_iSup (x : V) :
    A.mag t x = ⨆ j, exp (A.wt j * t) * ‖A.row j x‖ := by
  apply le_antisymm
  · exact mag_le (Real.iSup_nonneg (fun _ => by positivity)) (le_ciSup ((Set.finite_range _).bddAbove))
  · exact Real.iSup_le (fun j => A.le_mag _ j _) (mag_nonneg ..)

lemma mag_smul (c : K) (x : V) :
    A.mag t (c • x) = ‖algebraMap K L c‖ * A.mag t x := by
  rw [mag_iSup, mag_iSup, Real.mul_iSup_of_nonneg (norm_nonneg _)]
  simp_rw [map_smul, Algebra.smul_def, norm_mul, mul_left_comm ‖_‖]

lemma mag_add_le (x y : V) : A.mag t (x+y) ≤ A.mag t x + A.mag t y := by
  refine mag_le (add_nonneg (mag_nonneg ..) (mag_nonneg ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
  rw [mul_add]
  exact add_le_add (A.le_mag ..) (A.le_mag ..)

lemma mag_nonarch (h : IsNonarchimedean (norm : L → ℝ)) :
    IsNonarchimedean (A.mag t) := by
  intro x y
  refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) fun j => ?_
  rw [map_add]
  refine (mul_le_mul_of_nonneg_left (h ..) (exp_pos _).le).trans ?_
  rw [mul_max_of_nonneg _ _ (exp_pos _).le]
  exact max_le_max (A.le_mag ..) (A.le_mag ..)

lemma mag_comp (f : W →ₗ[K] V) (x : W) :
    (A.comp f).mag t x = A.mag t (f x) := rfl

lemma mag_restrict (U : Submodule K V) (x : U) :
    (A.restrict U).mag t x = A.mag t x := rfl

lemma mag_sub [Finite J] (r : J → A.ι) (x : V) :
    (A.sub r).mag t x ≤ A.mag t x :=
  mag_le (mag_nonneg ..) fun j => A.le_mag t (r j) x

lemma mag_append (B : Tests K L V) (x : V) :
    (A.append B).mag t x = max (A.mag t x) (B.mag t x) := by
  apply le_antisymm
  · refine mag_le ((mag_nonneg ..).trans (le_max_left ..)) ?_
    rintro (i|i)
    · exact (A.le_mag t i x).trans (le_max_left ..)
    · exact (B.le_mag t i x).trans (le_max_right ..)
  · exact max_le
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inl i) x)
      (mag_le (mag_nonneg ..) fun i => (A.append B).le_mag t (Sum.inr i) x)

lemma mag_coords (L : Type) [NormedField L] [Algebra K L] [Finite d] (x : d → K) :
    (coords K L d).mag t x = ⨆ i, ‖algebraMap K L (x i)‖ := by
  rw [mag_iSup]
  change (⨆ i, exp (0 * t) * ‖algebraMap K L (x i)‖) = _
  simp

lemma mag_ofMatrix [Finite J] [Fintype d] (M : Matrix J d L) (w : J → ℝ) (x : d → K) :
    (ofMatrix K M w).mag t x =
      ⨆ j, exp (w j * t) * ‖M.mulVec (fun i => algebraMap K L (x i)) j‖ := by
  rw [mag_iSup]
  refine iSup_congr fun i => ?_
  exact congrArg (fun z => exp (w i * t) * ‖z‖) (ofMatrix_apply M w i x)

/-! ## Comparison -/

/-- Time change. -/
lemma mag_change (t' c : ℝ) (h : ∀ j, A.wt j * (t - t') ≤ c) (x : V) :
    A.mag t x ≤ exp c * A.mag t' x := by
  refine mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_
  have hj := h j
  rw [mul_sub, sub_le_iff_le_add] at hj
  refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hj) (norm_nonneg _)).trans ?_
  rw [exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (A.le_mag ..) (exp_pos _).le

lemma mag_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : ℝ) (x : V),
    A.mag u x ≤ exp (C * |u - v|) * A.mag v x := by
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => |A.wt j|).bddAbove
  refine ⟨max C 0, le_max_right .., fun u v => A.mag_change _ _ _ fun j => ?_⟩
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right ((hC ⟨j,rfl⟩).trans (le_max_left ..)) (abs_nonneg _)

variable {A}

/-- Weighted bound for arbitrary linear forms in the flag. -/
lemma bound_flag {s : ℝ} {ℓ} (h : ℓ ∈ A.flag s) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, exp (s * t) * ‖ℓ x‖ ≤ C * A.mag t x := by
  induction h using Submodule.span_induction with
  | mem ℓ hm =>
    obtain ⟨j,hj,rfl⟩ := hm
    refine ⟨1, fun t ht x => ?_⟩
    rw [one_mul]
    exact le_trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht)) (norm_nonneg _)) (A.le_mag ..)
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨C,hC⟩ := ih
    obtain ⟨D,hD⟩ := ik
    refine ⟨C+D, fun t ht x => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le ..) (exp_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hC _ ht _) (hD _ ht _)
  | smul a _ _ ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨‖a‖ * C, fun t ht x => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, norm_mul, mul_left_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC _ ht _) (norm_nonneg _)

private lemma le_exp (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]

/-- Filtered maps are bounded uniformly in positive time. -/
lemma Pulls.mag_bound {B : Tests K L W} {f : V →ₗ[K] W} (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, B.mag t (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => bound_flag (h j)
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun t ht x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..))
    fun j => (hc j t ht x).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨j,rfl⟩).trans (le_exp C)) (mag_nonneg ..))⟩

variable {t}

lemma Spans.bound (h : A.Spans) (t : ℝ) (ℓ : V →ₗ[K] L) :
    ∃ C : ℝ, ∀ x, ‖ℓ x‖ ≤ exp C * A.mag t x := by
  obtain ⟨s,hs⟩ := (Set.finite_range A.wt).bddBelow
  have hm : ℓ ∈ A.flag s := by rw [h.flag_eq_top (fun i => hs ⟨i,rfl⟩)]; trivial
  obtain ⟨C,hC⟩ := bound_flag hm
  specialize hC 0 le_rfl
  simp only [mul_zero, exp_zero, one_mul] at hC
  obtain ⟨D,_,hD⟩ := A.mag_lip
  refine ⟨C + D * |0 - t|, fun x => (hC x).trans ?_⟩
  rw [exp_add, mul_assoc]
  exact mul_le_mul (le_exp C) (hD ..) (mag_nonneg ..) (exp_pos _).le

lemma Spans.mag_pos (h : A.Spans) (t : ℝ) {x : V} (hx : x ≠ 0) : 0 < A.mag t x := by
  refine lt_of_le_of_ne (mag_nonneg ..) fun he => hx ?_
  let b := Free.chooseBasis K V
  apply b.repr.injective
  rw [map_zero]
  ext i
  obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K L).comp (b.coord i))
  specialize hC x
  rw [← he, mul_zero, norm_le_zero_iff] at hC
  exact (map_eq_zero (algebraMap K L)).mp hC

lemma Spans.mag_bound (h : A.Spans) (B : Tests K L W) (f : V →ₗ[K] W) (t u : ℝ) :
    ∃ C : ℝ, ∀ x, B.mag u (f x) ≤ exp C * A.mag t x := by
  choose c hc using fun j => h.bound t ((B.row j).comp f)
  obtain ⟨C,hC⟩ := (Set.finite_range fun j => B.wt j * u + c j).bddAbove
  refine ⟨C, fun x => mag_le (mul_nonneg (exp_pos _).le (mag_nonneg ..)) fun j => ?_⟩
  refine (mul_le_mul_of_nonneg_left (hc j x) (exp_pos _).le).trans ?_
  rw [← mul_assoc, ← exp_add]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hC ⟨j,rfl⟩)) (mag_nonneg ..)

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Height
section

/-! # Heights for systems of tests

Line costs as heights for adelic gauges; comparisons and functoriality.
Includes naturality of the stable hull.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith Module Filter Real
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K] {S : Marks K} {d e : Type}

open Gauge

namespace Marks
variable (S)

/-- Extend by zero at unmarked places. -/
def fill (f : S → ℝ) (v : Place K) : ℝ :=
  if h : v ∈ S then f ⟨v,h⟩ else 0

@[simp] lemma fill_val (f : S → ℝ) (v : S) : S.fill f v.val = f v :=
  dite_eq_left v.property

lemma fill_zero (f : S → ℝ) {v : Place K} (hv : v ∉ S) : S.fill f v = 0 :=
  dite_eq_right hv

lemma eventually_out : ∀ᶠ v : Place K in cofinite, v ∉ S := by
  simpa [Filter.eventually_cofinite] using S.finite_set

lemma light_fill (f : S → ℝ) : Light (S.fill f) :=
  light_iff_eventually.mpr (S.eventually_out.mono (fun _ => S.fill_zero f))

lemma mean_eq_sum {f : Place K → ℝ} (h : ∀ v ∉ S, f v = 0) :
    mean f = ∑ v : S, v.val.weight * f v.val := by
  have hl : Light f := light_iff_eventually.mpr (S.eventually_out.mono h)
  rw [← hl.hasSum.tsum_eq, ← tsum_subtype_eq_of_support_subset (s := {v | v ∈ S})]
  · change (∑' v : S, v.val.weight * f v.val) = _
    rw [tsum_fintype]
  · intro v hv
    by_contra hvs
    exact hv (by dsimp; rw [h v hvs, mul_zero])

lemma mean_fill (f : S → ℝ) :
    mean (S.fill f) = ∑ v : S, v.val.weight * f v := by
  rw [S.mean_eq_sum (fun _ => S.fill_zero f)]
  simp_rw [S.fill_val]

def mass : ℝ := ∑ v : S, v.val.weight

lemma mass_nonneg : 0 ≤ S.mass :=
  Finset.sum_nonneg (fun v _ => v.val.weight_pos.le)

lemma mean_fill_const (c : ℝ) :
    mean (S.fill (fun _ => c)) = S.mass * c := by
  rw [mean_fill, mass, Finset.sum_mul]

end Marks

lemma good_supNormAt [Finite d] : Good (supNormAt (K := K) (d := d)) := good_sup

lemma hasMean_projHt [Finite d] (x : d → K) :
    HasMean (fun v => log (supNormAt v x)) (projHt x) :=
  good_supNormAt.hasMean_height x

lemma Tests.Spans.isGauge {V : Type} [AddCommGroup V] [Module K V] {v : Place K}
    {A : Tests K v.Completion V} (h : A.Spans) (t : ℝ) :
    IsGauge v (A.mag t) := {
  nonneg := A.mag_nonneg t
  triangle := A.mag_add_le t
  smul a x := by rw [Tests.mag_smul, Place.norm_algebraMap, abv_place]
  nonarch hv := A.mag_nonarch t ((isSeminorm_completion v).nonarch hv)
  bound f := by
    obtain ⟨C,hC⟩ := h.bound t ((Algebra.linearMap K v.Completion).comp f)
    refine ⟨exp C, fun x => ?_⟩
    rw [abv_place, ← Place.norm_algebraMap]
    exact hC x }

namespace TestSystem

variable (A : TestSystem S d) (t : ℝ)

lemma mag_marked (v : S) : A.mag t v.val = (A.test v).mag t := by
  ext
  rw [mag, dite_eq_left v.property]

lemma mag_unmarked {v : Place K} (hv : v ∉ S) : A.mag t v = supNormAt v := by
  ext
  rw [mag, dite_eq_right hv]

lemma mag_eq_test {v : Place K} (hv : v ∈ S) :
    A.mag t v = (A.test ⟨v,hv⟩).mag t :=
  A.mag_marked t ⟨v,hv⟩

variable [Finite d]

lemma good : Good (A.mag t) :=
  good_of_eventuallyEq (fun v => by
    by_cases hv : v ∈ S
    · rw [A.mag_eq_test t hv]
      exact (A.spans ⟨v,hv⟩).isGauge t
    · rw [A.mag_unmarked t hv]
      exact isGauge_sup v) good_supNormAt
    (S.eventually_out.mono fun _ hv => A.mag_unmarked t hv)

lemma mag_nonneg (v) (x) : 0 ≤ A.mag t v x := (A.good t).nonneg ..
lemma mag_pos (v) {x} (hx : x ≠ 0) : 0 < A.mag t v x := (A.good t).pos v hx

lemma mag_zero (v) : A.mag t v 0 = 0 := (A.good t).map_zero _

lemma mag_smul (v) (c : K) (x) : A.mag t v (c • x) = v.abv c * A.mag t v x :=
  (A.good t).smul v c x

lemma hasMean_ht (x) : HasMean (fun v => log (A.mag t v x)) (A.ht t x) :=
  (A.good t).hasMean_height x

lemma ht_smul {c : K} (hc : c ≠ 0) (x) : A.ht t (c • x) = A.ht t x :=
  (A.good t).height_smul hc x

lemma ht_zero : A.ht t 0 = 0 := (A.good t).height_zero

lemma ht_sub_projHt (x) :
    A.ht t x - projHt x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log (supNormAt v.val x)) := by
  rw [← ((A.hasMean_ht t x).sub (hasMean_projHt x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, sub_self]

lemma ht_sub_ht (B : TestSystem S d) (u : ℝ) (x) :
    A.ht t x - B.ht u x =
      ∑ v : S, v.val.weight *
        (log ((A.test v).mag t x) - log ((B.test v).mag u x)) := by
  rw [← ((A.hasMean_ht t x).sub (B.hasMean_ht u x)).eq, S.mean_eq_sum]
  · simp_rw [mag_marked]
  · intro v hv
    rw [A.mag_unmarked t hv, B.mag_unmarked u hv, sub_self]

lemma ht_le_of_marked {A B : TestSystem S d} {t u : ℝ} {x} (hx : x ≠ 0)
    {C : S → ℝ} (h : ∀ v, (A.test v).mag t x ≤ exp (C v) * (B.test v).mag u x) :
    A.ht t x ≤ B.ht u x + ∑ v : S, v.val.weight * C v := by
  rw [← sub_le_iff_le_add', ht_sub_ht]
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le
  rw [sub_le_iff_le_add, ← log_exp (C v),
    ← log_mul (exp_ne_zero _) ((B.spans v).mag_pos u hx).ne']
  exact log_le_log ((A.spans v).mag_pos t hx) (h v)

/-- Uniform Lipschitz estimate in time. -/
lemma ht_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ (t u : ℝ) (x),
    A.ht t x ≤ A.ht u x + C * |t - u| := by
  choose c hc h using fun v => (A.test v).mag_lip
  let C := ∑ v : S, v.val.weight * c v
  have hC : 0 ≤ C := Finset.sum_nonneg (fun v _ => mul_nonneg v.val.weight_pos.le (hc v))
  refine ⟨C,hC,fun t u x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, ht_zero, zero_add]
    exact mul_nonneg hC (abs_nonneg _)
  unfold C
  rw [Finset.sum_mul]
  simp_rw [mul_assoc]
  exact ht_le_of_marked hx fun v => h v t u x

lemma ht_compare (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |A.ht t x - projHt x| ≤ C := by
  obtain ⟨E,hE,he⟩ := (A.good t).bound_map good_supNormAt LinearMap.id
  obtain ⟨F,hF,hf⟩ := good_supNormAt.bound_map (A.good t) LinearMap.id
  refine ⟨max (max (mean E) (mean F)) 0, le_max_right .., fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, ht_zero, projHt_zero, sub_self, abs_zero]
    exact le_max_right ..
  apply le_sup_of_le_left
  rw [abs_sub_le_iff]
  constructor
  · exact le_trans (sub_le_iff_le_add'.mpr
      ((A.good t).height_le_add good_supNormAt hF hx (fun v => hf v x))) (le_max_right ..)
  · exact le_trans (sub_le_iff_le_add'.mpr
      (good_supNormAt.height_le_add (A.good t) hE hx (fun v => he v x))) (le_max_left ..)

/-- Comparison to ordinary height; uniform linear-in-time loss. -/
lemma ht_compare_linear :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x, |A.ht t x - projHt x| ≤ C * t := by
  obtain ⟨C,hC,h⟩ := A.ht_lip
  obtain ⟨D,hD,g⟩ := A.ht_compare 0
  refine ⟨C + D, add_nonneg hC hD, fun t ht x => ?_⟩
  rw [add_mul]
  refine (abs_sub_le _ (A.ht 0 x) _).trans
    (add_le_add ?_ ((g x).trans (le_mul_of_one_le_right hD ht)))
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  have ht' : |t| = t := abs_of_nonneg (zero_le_one.trans ht)
  constructor
  · simpa only [sub_zero, ht'] using h t 0 x
  · simpa only [zero_sub, abs_neg, ht'] using h 0 t x

/-! ## Functoriality -/

variable [Finite e]

/-- Local uniform comparisons at marked places imply global
uniform comparison on points related by a fixed linear map.
Works also with comparisons on subspaces only (e.g. inverse on a subspace). -/
lemma ht_map_le (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (p : ℝ → (d → K) → Prop)
    (h : ∀ v, ∃ C : ℝ, ∀ t x, p t x →
      (B.test v).mag t (f x) ≤ exp C * (A.test v).mag t x) :
    ∃ C : ℝ, ∀ t x, p t x → f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨E,hE,he⟩ := good_supNormAt.bound_map good_supNormAt f
  choose c hc using h
  let F (v : Place K) := if hv : v ∈ S then c ⟨v,hv⟩ else E v
  have hF : Light F := by
    rw [light_iff_eventually]
    filter_upwards [hE.eventually, S.eventually_out] with v he hv
    simp [F, hv, he]
  refine ⟨mean F, fun t x hp hx => (B.good t).height_le_add (A.good t) hF hx fun v => ?_⟩
  unfold F
  split_ifs with hv
  · rw [A.mag_eq_test t hv, B.mag_eq_test t hv]
    exact hc _ _ _ hp
  · rw [A.mag_unmarked t hv, B.mag_unmarked t hv]
    exact he v x

variable {A} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}

lemma Pulls.ht_le (h : A.Pulls B f) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x, f x ≠ 0 → B.ht t (f x) ≤ A.ht t x + C := by
  obtain ⟨C,hC⟩ := A.ht_map_le B f (fun t _ => 0 ≤ t) (fun v =>
    ((h v).mag_bound).imp fun _ hc t x ht => hc t ht x)
  exact ⟨C, fun t ht x => hC t x ht⟩

section
omit [Finite d] [Finite e]
variable {t}

lemma mem_low {x} {r} (h : A.ht t x ≤ r) : x ∈ A.low t r :=
  Submodule.subset_span h

lemma low_le {W : Submodule K (d → K)} {r} (h : ∀ x, x ≠ 0 → A.ht t x ≤ r → x ∈ W) :
    A.low t r ≤ W := by
  rw [low, Submodule.span_le]
  intro x hx
  by_cases hx' : x = 0
  · rw [hx']
    exact W.zero_mem
  · exact h x hx' hx

lemma low_map_le {W : Submodule K (e → K)} {r}
    (h : ∀ x, f x ≠ 0 → A.ht t x ≤ r → f x ∈ W) :
    (A.low t r).map f ≤ W := by
  refine Submodule.map_le_iff_le_comap.mpr (low_le fun x _ hx => ?_)
  change f x ∈ W
  by_cases hfx : f x = 0
  · rw [hfx]
    exact W.zero_mem
  · exact h x hfx hx

lemma low_mono (A : TestSystem S d) (t) : Monotone (A.low t) :=
  fun _ _ h => low_le fun _ _ hx => mem_low (hx.trans h)

end

end TestSystem

lemma eventually_add_lt_slope {a b : ℝ} (h : a < b) (C : ℝ) :
    ∀ᶠ t in atTop, a * t + C < b * t := by
  filter_upwards [eventually_gt_atTop (C / (b - a))] with t ht
  rw [div_lt_iff₀' (sub_pos.mpr h), sub_mul, lt_sub_iff_add_lt'] at ht
  exact ht

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e} {f : (d → K) →ₗ[K] (e → K)}
  {U : Submodule K (d → K)} {V : Submodule K (e → K)} {s : ℝ}

/-- On the right of s, agreement in a small interval. -/
lemma StableHull.agrees (h : A.StableHull s U) :
    ∃ b > s, ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U := by
  obtain ⟨δ,hδ,hup⟩ := h.upper
  refine ⟨s + δ, lt_add_of_pos_right _ hδ, fun a ha => ?_⟩
  filter_upwards [hup, h.lower a ha.1, eventually_ge_atTop (0:ℝ)] with t hup hlow ht
  exact le_antisymm ((A.low_mono t (mul_le_mul_of_nonneg_right ha.2 ht)).trans hup) hlow

lemma stableHull_of_agrees {b} (hb : s < b)
    (h : ∀ a ∈ Set.Ioc s b, ∀ᶠ t in atTop, A.low t (a * t) = U) :
    A.StableHull s U where
  upper := by
    refine ⟨b - s, sub_pos.mpr hb, ?_⟩
    rw [add_sub_cancel]
    exact (h b ⟨hb,le_rfl⟩).mono fun _ he => he.le
  lower a ha := by
    filter_upwards [h (min a b) ⟨lt_min ha hb,min_le_right ..⟩,
      eventually_ge_atTop (0:ℝ)] with t he ht
    exact he.ge.trans (A.low_mono t (mul_le_mul_of_nonneg_right (min_le_left ..) ht))

lemma StableHull.mono {r} {W : Submodule K (d → K)}
    (h : A.StableHull s U) (h' : A.StableHull r W) (hsr : s ≤ r) :
    U ≤ W := by
  obtain ⟨δ,hδ,hu⟩ := h'.upper
  obtain ⟨_,hl,hu'⟩ := ((h.lower _ (hsr.trans_lt (lt_add_of_pos_right _ hδ))).and hu).exists
  exact hl.trans hu'

lemma StableHull.unique {W : Submodule K (d → K)}
    (h : A.StableHull s U) (h' : A.StableHull s W) :
    U = W := le_antisymm (h.mono h' le_rfl) (h'.mono h le_rfl)

variable [Finite d] [Finite e]

lemma Pulls.eventually_map_low (h : A.Pulls B f) {a b : ℝ} (hab : a < b) :
    ∀ᶠ t in atTop, (A.low t (a * t)).map f ≤ B.low t (b * t) := by
  obtain ⟨C,hC⟩ := h.ht_le
  filter_upwards [eventually_add_lt_slope hab C, eventually_ge_atTop (0:ℝ)] with t he ht
  exact low_map_le fun x hx hlt =>
    mem_low ((hC t ht x hx).trans ((by gcongr : A.ht t x + C ≤ a * t + C).trans he.le))

lemma StableHull.natural (h : A.StableHull s U) (h' : B.StableHull s V)
    (hf : A.Pulls B f) : U.map f ≤ V := by
  obtain ⟨δ,hδ,hu⟩ := h'.upper
  obtain ⟨a,hsa,ha⟩ := exists_between (lt_add_of_pos_right s hδ)
  obtain ⟨_,hl,hm,hr⟩ :=
    ((h.lower a hsa).and ((hf.eventually_map_low ha).and hu)).exists
  exact (Submodule.map_mono hl).trans (hm.trans hr)

lemma StableHull.retract (h : B.StableHull s V)
    (f : (d → K) →ₗ[K] (e → K)) (g : (e → K) →ₗ[K] (d → K))
    (hr : g.comp f = LinearMap.id) (hf : A.Pulls B f) (hg : B.Pulls A g) :
    A.StableHull s (V.map g) where
  upper := by
    obtain ⟨δ,hδ,hu⟩ := h.upper
    obtain ⟨ε,hε,hlt⟩ := exists_between hδ
    have ha : s + ε < s + δ := by gcongr
    refine ⟨ε,hε,?_⟩
    filter_upwards [hf.eventually_map_low ha, hu] with t hm hu
    have hle := Submodule.map_mono (f := g) (hm.trans hu)
    rwa [← Submodule.map_comp, hr, Submodule.map_id] at hle
  lower a ha := by
    obtain ⟨b,hsb,hba⟩ := exists_between ha
    filter_upwards [h.lower b hsb, hg.eventually_map_low hba] with t hl hm
    exact (Submodule.map_mono hl).trans hm

end TestSystem

/-- A bit of slack in simultaneous cost and row perturbations. -/
lemma Marks.exists_slack (S : Marks K) {a b : ℝ} (h : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ a + δ + S.mass * δ < b := by
  have hc : 0 < 1 + S.mass := add_pos_of_pos_of_nonneg one_pos S.mass_nonneg
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (div_pos (sub_pos.mpr h) hc)
  rw [lt_div_iff₀' hc, add_mul, one_mul, lt_sub_iff_add_lt', ← add_assoc] at hδ'
  exact ⟨δ,hδ,hδ'⟩

namespace TestSystem

/-- Multiply row bounds by exp (p * t), individually. -/
def perturb (A : TestSystem S d) (p : ∀ v, (A.test v).ι → ℝ) :
    TestSystem S d where
  test v := { A.test v with wt := (A.test v).wt - p v }
  spans v := A.spans v

variable {A : TestSystem S d} {p : ∀ v, (A.test v).ι → ℝ}

lemma perturb_mag {δ} (hp : ∀ v j, p v j ≤ δ)
    {t} (ht : 0 ≤ t) (v) (x) :
    (A.test v).mag t x ≤ exp (δ * t) * ((A.perturb p).test v).mag t x := by
  refine Tests.mag_le (mul_nonneg (exp_pos _).le (Tests.mag_nonneg ..)) fun j => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (((A.perturb p).test v).le_mag t j x) (exp_pos _).le)
  rw [← mul_assoc, ← exp_add, ← add_mul]
  have hj : (A.test v).wt j ≤ δ + ((A.perturb p).test v).wt j := by
    change _ ≤ δ + ((A.test v).wt j - p v j)
    linarith [hp v j]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj ht))
    (norm_nonneg _)

variable [Finite d]

lemma perturb_ht {δ} (hp : ∀ v j, p v j ≤ δ)
    {t} (ht : 0 ≤ t) {x} (hx : x ≠ 0) :
    A.ht t x ≤ (A.perturb p).ht t x + S.mass * δ * t := by
  rw [mul_assoc, Marks.mass, Finset.sum_mul]
  exact ht_le_of_marked hx (fun v => perturb_mag hp ht v x)

/-- Explicit containment for perturbed line costs; dictionary
for the perturbation clause of prop:adelic-count. -/
lemma StableHull.perturbed {s U} (h : A.StableHull s U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in atTop, ∀ p : ∀ v, (A.test v).ι → ℝ,
      (∀ v j, p v j ≤ δ) → (A.perturb p).low t ((s + δ) * t) ≤ U := by
  obtain ⟨ε,hε,hu⟩ := h.upper
  obtain ⟨δ,hδ,hsl⟩ := S.exists_slack (lt_add_of_pos_right s hε)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu, eventually_ge_atTop (0:ℝ)] with t hu ht p hp
  refine low_le fun x hx hle => hu (mem_low ((perturb_ht hp ht hx).trans ?_))
  refine le_trans (add_le_add hle le_rfl) ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hsl.le ht

end TestSystem
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
