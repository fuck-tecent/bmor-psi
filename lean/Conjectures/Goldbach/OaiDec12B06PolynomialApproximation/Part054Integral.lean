import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.Padics.PadicNumbers
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part003LocalLaw
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part001IntegerHeight
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part042Height
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.QMarks
section

/-!
# Marking places of ℚ by ordinary primes

Statement `IntegerEquivalence`: integer formulation of the joint subspace property.
Includes convenience API for defining things on `qMarks s`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Arith

theorem qMarksPrimeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance fieldbpi35p0 : OAI.piProjectionType (@qMarksPrimeFact) := @qMarksPrimeFact

private theorem qFinPlace_exists (p : Nat.Primes) :
    ∃ v : FinPlace ℚ, v.resPrime = p := by
  obtain ⟨v⟩ : Nonempty (PPlace ℚ p.val) := inferInstance
  exact ⟨v.1, Subtype.ext v.property⟩

theorem resPrime_bijective : Function.Bijective (FinPlace.resPrime (K := ℚ)) :=
  ⟨FinPlace.rat_resPrime_injective, qFinPlace_exists⟩

def qFinPlace : Nat.Primes ≃ FinPlace ℚ :=
  (Equiv.ofBijective _ resPrime_bijective).symm

@[simp] lemma qFinPlace_resPrime (p : Nat.Primes) :
    (qFinPlace p).resPrime = p := qFinPlace.symm_apply_apply p

def qMarks (s : Finset Nat.Primes) : Marks ℚ := ⟨s.map qFinPlace.toEmbedding⟩

theorem qMarks_surjective : Function.Surjective qMarks := by
  rintro ⟨s⟩
  obtain ⟨t,rfl⟩ := qFinPlace.finsetCongr.surjective s
  exact ⟨t,rfl⟩

namespace qMarks
variable (s : Finset Nat.Primes)

def finIndex : s ≃ (qMarks s).finite :=
  qFinPlace.subtypeEquiv (by simp [qMarks])

abbrev arch : qMarks s := (qMarks s).inf default
abbrev fin {s : Finset Nat.Primes} (p : s) : qMarks s := (qMarks s).fin (finIndex s p)

lemma fin_val (p : s) : (fin p).val = Place.fin (qFinPlace p.val) := rfl

def equiv : Option s ≃ qMarks s :=
  (Equiv.optionEquivSumPUnit.{0} _).trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (Equiv.equivPUnit _).symm (finIndex s)).trans (qMarks s).equiv))

lemma equiv_none : equiv s none = arch s := rfl
lemma equiv_some (p : s) : equiv s (some p) = fin p := rfl

variable {s}

lemma sum {M : Type*} [AddCommMonoid M] (f : qMarks s → M) :
    ∑ v, f v = f (arch s) + ∑ p, f (fin p) := by
  rw [← (equiv s).sum_comp f, Fintype.sum_option]
  rfl

lemma prod {M : Type*} [CommMonoid M] (f : qMarks s → M) :
    ∏ v, f v = f (arch s) * ∏ p, f (fin p) := by
  rw [← (equiv s).prod_comp f, Fintype.prod_option]
  rfl

def elim {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (v : qMarks s) : motive v :=
  Equiv.piCongrLeft motive (equiv s) (Option.rec a b) v

@[simp] lemma elim_arch {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) :
    elim (motive := motive) a b (arch s) = a :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) none

@[simp] lemma elim_fin {motive : qMarks s → Sort*}
    (a : motive (arch s)) (b : ∀ p, motive (fin p)) (p) :
    elim (motive := motive) a b (fin p) = b p :=
  (equiv s).piCongrLeft_apply_apply motive
    (Option.rec (motive := fun j => motive (equiv s j)) a b) (some p)

-- Match the instance in JointSubspace specialized to ℚ. It agrees with
-- DivisionRing.toRatAlgebra, but not necessarily at instances transparency.
local instance (priority := 2000) fieldbpi35p1 : OAI.piProjectionType (@Place.instAlgebraCompletion) := @Place.instAlgebraCompletion

lemma completion_exists_equiv (v : Place ℚ) (R : Type*) [NormedField R] [CharZero R]
    [CompleteSpace R] (hd : DenseRange fun q : ℚ => (q : R))
    (h : ∀ q : ℚ, ‖(q : R)‖ = v.abv q) :
    ∃ e : v.Completion ≃ₐ[ℚ] R, ∀ x, ‖e x‖ = ‖x‖ := by
  let f := v.extend (Rat.castHom R) h
  have hrange := (v.extend_isometry (Rat.castHom R) h).isClosedEmbedding.isClosed_range
  have surj : Function.Surjective f := fun y =>
    hrange.closure_subset (closure_mono (by
      rintro _ ⟨q,rfl⟩
      exact ⟨_, v.extend_apply _ h q⟩) (hd y))
  exact ⟨AlgEquiv.ofBijective f.toRatAlgHom ⟨f.injective, surj⟩, v.norm_extend _ h⟩

lemma arch_exists_equiv (s : Finset Nat.Primes) :
    ∃ e : (arch s).val.Completion ≃ₐ[ℚ] ℝ, ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ Rat.denseRange_cast
  intro q
  change _ = (default : NumberField.InfinitePlace ℚ) q
  simpa using (default : NumberField.InfinitePlace ℚ).map_ratCast q |>.symm

def archEquiv (s : Finset Nat.Primes) : (arch s).val.Completion ≃ₐ[ℚ] ℝ :=
  (arch_exists_equiv s).choose

@[simp] lemma norm_archEquiv (x) : ‖archEquiv s x‖ = ‖x‖ :=
  (arch_exists_equiv s).choose_spec x

lemma fin_exists_equiv (p : s) :
    ∃ e : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val], ∀ x, ‖e x‖ = ‖x‖ := by
  apply completion_exists_equiv _ _ (Padic.denseRange_ratCast _)
  intro q
  let w : PPlace ℚ p.val.val := ⟨qFinPlace p, congrArg Subtype.val (qFinPlace_resPrime _)⟩
  change _ = w.val.abv q
  simpa using (w.abv_ratCast q).symm

def finEquiv (p : s) : (fin p).val.Completion ≃ₐ[ℚ] ℚ_[p.val.val] :=
  (fin_exists_equiv p).choose

@[simp] lemma norm_finEquiv (p : s) (x) : ‖finEquiv p x‖ = ‖x‖ :=
  (fin_exists_equiv p).choose_spec x

variable (E : IntermediateField ℚ ℝ) (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val])

def coeff : LocalCoeff (qMarks s) :=
  elim (E.comap (archEquiv s).toAlgHom) (fun p => (D p).comap (finEquiv p).toAlgHom)

lemma coeff_arch : coeff E D (arch s) = E.comap (archEquiv s).toAlgHom := by
  rw [coeff, elim_arch]

lemma coeff_fin (p : s) : coeff E D (fin p) = (D p).comap (finEquiv p).toAlgHom := by
  rw [coeff, elim_fin]

lemma coeff_surjective (C : LocalCoeff (qMarks s)) : ∃ E D, coeff E D = C := by
  exact ⟨(C _).map (archEquiv s).toAlgHom, fun p => (C _).map (finEquiv p).toAlgHom,
    funext (elim (by rw [coeff_arch, IntermediateField.comap_map])
      (fun _ => by rw [coeff_fin, IntermediateField.comap_map]))⟩

end qMarks

/-- Equivalence of the integer and joint formulations. -/
def IntegerEquivalence : Prop :=
  ∀ (s : Finset Nat.Primes) (E : IntermediateField ℚ ℝ)
    (D : ∀ p : s, IntermediateField ℚ ℚ_[p.val.val]),
    IntegerProduct s E D ↔ JointSubspace (qMarks s) (qMarks.coeff E D)

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.RankBasics
section

/-! # Basic rank identifications

Rank API and concatenation of rows; see also `Rank`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

/-! ## Extension to a basis -/

lemma exists_sum_basis {x : J → V} (h : LinearIndependent K x)
    [FiniteDimensional K V] :
    ∃ (I : Type) (_ : Fintype I) (b : Basis (J ⊕ I) K V), ∀ j, b (.inl j) = x j := by
  have := ((Basis.sumExtend h).linearIndependent.comp _ Sum.inr_injective).finite
  refine ⟨_, ?_, Basis.sumExtend h, fun j => ?_⟩
  · exact Fintype.ofFinite _
  · simp only [Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
    rfl

variable {A B : Tests K L V}

/-! ## Rank -/

lemma rank_eq_matrix [Fintype J] (A : Tests K L V) (b : Basis J K V) :
    A.rank = (Matrix.of fun i j => A.row i (b j)).rank := by
  let e := (b.constr (M' := L) L).symm
  rw [Matrix.rank_eq_finrank_span_row, rank, ← e.finrank_map_eq, Submodule.map_span, ← Set.range_comp]
  have : e.toLinearMap ∘ A.row = (Matrix.of fun i j => A.row i (b j)).row := by
    ext i j
    exact Basis.constr_symm_apply _ _ _ _
  rw [this]

lemma rank_matrix [Fintype d] (A : Tests K L (d → K)) :
    A.matrix.rank = A.rank := by
  have : A.matrix = Matrix.of (fun i j => A.row i (Pi.basisFun K d j)) :=
    Matrix.ext A.matrix_apply
  rw [this, rank_eq_matrix A (Pi.basisFun K d)]

lemma rank_ofMatrix (K : Type) [Field K] [Algebra K L] [Fintype d] [Finite J]
    (M : Matrix J d L) (w : J → ℝ) :
    (ofMatrix K M w).rank = M.rank := by
  rw [← rank_matrix, matrix_ofMatrix]

lemma rank_eq_span_range (A : Tests K L V) [FiniteDimensional K V] :
    A.rank = finrank L (Submodule.span L (Set.range fun x i => A.row i x)) := by
  let b := finBasis K V
  let f := LinearMap.pi A.row
  rw [A.rank_eq_matrix b, Matrix.rank_eq_finrank_span_cols]
  change finrank L (Submodule.span L (Set.range (f ∘ b))) =
    finrank L (Submodule.span L (Set.range f))
  have h : Submodule.span L (Set.range (f ∘ b)) = Submodule.span L (Set.range f) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      rw [← b.sum_repr x, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul, ← IsScalarTower.algebraMap_smul L]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [h]

lemma rank_le_dim (A : Tests K L V) [FiniteDimensional K V] :
    A.rank ≤ finrank K V :=
  (Submodule.finrank_le _).trans (finrank_linearMap_self K L V).le

/-! ## Concatenation -/

lemma DefinedOver.append {E : IntermediateField K L} (ha : A.DefinedOver E) (hb : B.DefinedOver E) :
    (A.append B).DefinedOver E := by
  rintro (i|i)
  · exact ha i
  · exact hb i

lemma Spans.append_right (ha : A.Spans) (B : Tests K L V) : (A.append B).Spans := by
  refine top_unique (ha.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inl i,rfl⟩

lemma Spans.append_left (hb : B.Spans) (A : Tests K L V) : (A.append B).Spans := by
  refine top_unique (hb.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨i,rfl⟩
  exact ⟨Sum.inr i,rfl⟩

lemma append_comp (A B : Tests K L V) (f : W →ₗ[K] V) :
    (A.append B).comp f = (A.comp f).append (B.comp f) := by
  unfold append comp
  congr 1
  funext i
  cases i <;> rfl

lemma append_restrict (A B : Tests K L V) (U : Submodule K V) :
    (A.append B).restrict U = (A.restrict U).append (B.restrict U) :=
  append_comp _ _ _

end Tests
end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Rank
section

/-! # Ranks and costs

Identifications of `Tests.rank` (dimension of span of rows)
with matrix rank and dimension of the span of the test-map range (in `RankBasics`).
The principal cost identity is `cost_append_uniform`. We also give
lower bounds via short independent families in the flag.

Finally, application to the common-rate box law (`CriticalBoxTheorem`)
via `IntegralBoxTheorem`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function
namespace Tests

variable {K L V W X : Type} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] {J d : Type}

variable {A B : Tests K L V}

/-! ## Short independent systems -/

variable [FiniteDimensional K V]

lemma le_cost_of_independent [Fintype J] (h : A.Spans) (h0 : A.flag 0 = ⊤)
    {x : J → V →ₗ[K] L} {w : J → ℝ} (hli : LinearIndependent L x)
    (hw : ∀ i, x i ∈ A.flag (w i)) :
    ∑ i, w i ≤ A.cost := by
  obtain ⟨I, _, b, hb⟩ := exists_sum_basis hli
  have hc : Fintype.card (J ⊕ I) = finrank K V := by
    rw [← finrank_eq_card_basis b, finrank_linearMap_self]
  have hmem : ∀ i, b i ∈ A.flag (Sum.elim w (fun _ => 0) i) := by
    rintro (i|i)
    · rw [hb]; exact hw i
    · rw [Sum.elim_inr,h0]; trivial
  simpa [Fintype.sum_sum_type] using le_cost_of_mem_flag h hc b.linearIndependent hmem

/-- The rank in a filtration step is the number of greedy basis elements
in that step. -/
lemma Optimal.finrank_flag [Fintype J] {r : J → A.ι} (h : A.Optimal r) (s : ℝ) :
    finrank L (A.flag s) = Fintype.card {i // s ≤ A.wt (r i)} := by
  let I := {i // s ≤ A.wt (r i)}
  let x := (A.row ∘ r) ∘ (Subtype.val : I → _)
  have hx : LinearIndependent L x := h.isBasis.2.comp _ Subtype.val_injective
  have he : A.flag s = Submodule.span L (Set.range x) := by
    apply le_antisymm
    · have h1 : A.flag s ≤ (A.sub r).flag s := fun _ hℓ => h.pulls.mem hℓ
      exact h1.trans (flag_le_iff.mpr fun i hi => Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,hi⟩,rfl⟩
      exact row_mem_flag_of_le hi
  rw [he, finrank_span_eq_card hx]

lemma Spans.cost_binary (h : A.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u ∨ A.wt i = 0) :
    A.cost = u * finrank L (A.flag u) := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, hr.finrank_flag,
    ← Fintype.sum_subtype_add_sum_subtype (fun i => u ≤ A.wt (r i))]
  have h1 : ∀ i : {i // u ≤ A.wt (r i)}, A.wt (r i) = u := by
    rintro ⟨i,hi⟩
    exact le_antisymm ((hw _).elim (fun e => e.le) (fun e => e.le.trans hu)) hi
  have h0 : ∀ i : {i // ¬ u ≤ A.wt (r i)}, A.wt (r i) = 0 := by
    rintro ⟨i,hi⟩
    exact (hw _).resolve_left (fun e => hi e.ge)
  simp_rw [h1,h0]
  simp [mul_comm]

lemma cost_append_uniform (hb : B.Spans) {u : ℝ} (hu : 0 ≤ u)
    (hw : ∀ i, A.wt i = u) (h0 : ∀ i, B.wt i = 0) :
    (A.append B).cost = u * A.rank := by
  have hbin : ∀ i, (A.append B).wt i = u ∨ (A.append B).wt i = 0 := by
    rintro (i|i)
    · exact .inl (hw i)
    · exact .inr (h0 i)
  rw [(hb.append_left A).cost_binary hu hbin]
  rcases hu.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  have : (A.append B).flag u = Submodule.span L (Set.range A.row) := by
    apply le_antisymm
    · apply flag_le_iff.mpr
      rintro (i|i) hi
      · exact Submodule.subset_span ⟨i,rfl⟩
      · exact (h.not_ge (hi.trans (h0 i).le)).elim
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact row_mem_flag_of_le (A := A.append B) (i := Sum.inl i) (hw i).ge
  rw [this]
  rfl

lemma le_cost_append [Fintype J] (h : B.Spans) (h0 : ∀ i, 0 ≤ B.wt i)
    {r : J → A.ι} (hli : LinearIndependent L (A.row ∘ r)) :
    ∑ i, A.wt (r i) ≤ (A.append B).cost := by
  have hf : (A.append B).flag 0 = ⊤ := by
    refine top_unique (h.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨j,rfl⟩
    exact row_mem_flag_of_le (A := A.append B) (i := Sum.inr j) (h0 j)
  exact le_cost_of_independent (h.append_left A) hf hli
    (fun i => (A.append B).row_mem_flag (Sum.inl (r i)))

lemma Spans.cost_le_sum [Fintype A.ι] (h : A.Spans) (h0 : ∀ i, 0 ≤ A.wt i) :
    A.cost ≤ ∑ i, A.wt i := by
  classical
  obtain ⟨r,hr⟩ := h.exists_optimal
  rw [← hr.sum_eq, ← Finset.sum_image hr.isBasis.injective.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => h0 i)

lemma cost_append_le_sum [Fintype A.ι] (h : B.Spans) (h0 : ∀ i, B.wt i = 0) (hw : ∀ i, 0 ≤ A.wt i) :
    (A.append B).cost ≤ ∑ i, A.wt i := by
  let := Fintype.ofFinite B.ι
  let : Fintype (A.append B).ι := inferInstanceAs (Fintype (A.ι ⊕ B.ι))
  have hw' : ∀ i, 0 ≤ (A.append B).wt i := by
    rintro (i|i)
    · exact hw i
    · exact (h0 i).ge
  refine ((h.append_left A).cost_le_sum hw').trans ?_
  change ∑ i, Sum.elim A.wt B.wt i ≤ _
  simp [Fintype.sum_sum_type, h0]

lemma cost_append_coords_uniform {d : Type} [Finite d] {A : Tests K L (d → K)}
    {u : ℝ} (hu : 0 ≤ u) (hw : ∀ i, A.wt i = u) (U : Submodule K (d → K)) :
    ((A.append (coords K L d)).restrict U).cost = u * (A.restrict U).rank := by
  rw [append_restrict]
  exact cost_append_uniform ((coords_spans K L d).restrict U) hu hw (fun _ => rfl)

end Tests

/-! ## Common-rate threshold and count -/

open Filter

namespace BoxData
variable {S : Finset Nat.Primes} {d : Type} [Fintype d]
variable {B : BoxData S d} {u : ℝ}

lemma Uniform.cost_eq (hw : B.Uniform u) (hu : 0 ≤ u) :
    B.cost = fun U => u * B.rank U := by
  funext U
  unfold cost rank
  rw [Tests.cost_append_coords_uniform hu hw.1, Nat.cast_add, mul_add, Nat.cast_sum, Finset.mul_sum]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun p _ => Tests.cost_append_coords_uniform hu (hw.2 p) U)

lemma cost_bot (B : BoxData S d) : B.cost ⊥ = 0 := by
  unfold cost
  rw [((Tests.coords_spans _ _ _).append_left _).cost_bot, zero_add]
  exact Finset.sum_eq_zero fun _ _ => ((Tests.coords_spans _ _ _).append_left _).cost_bot

omit [Fintype d] in
lemma cast_zero : cast (d := d) 0 = 0 := by ext; simp [cast]

omit [Fintype d] in
lemma cast_injective : Injective (cast (d := d)) :=
  fun _ _ h => funext fun i => Int.cast_injective (α := ℚ) (congrFun h i)

lemma zero_mem (B : BoxData S d) {H : ℝ} (hH : 0 ≤ H) (s e : ℝ) : 0 ∈ B.box H s e := by
  simp [box, cast_zero, Real.rpow_nonneg hH]

lemma box_mono (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) {s e s' e' : ℝ}
    (hs : s + e ≤ s' + e') (he : e ≤ e') : B.box H s e ⊆ B.box H s' e' := by
  rintro _ ⟨hx,hr,hp⟩
  exact ⟨hx.trans (Real.rpow_le_rpow_of_exponent_le hH hs),
    fun i => (hr i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith)),
    fun p i => (hp p i).trans (Real.rpow_le_rpow_of_exponent_le hH (by linarith))⟩

lemma finite_box (B : BoxData S d) (H s e : ℝ) : (B.box H s e).Finite :=
  (isCompact_closedBall 0 (H ^ (s + e))).finite_of_discrete.subset
    fun _ hx => mem_closedBall_zero_iff.mpr hx.1

lemma mono_relax (B : BoxData S d) {H : ℝ} (hH : 1 ≤ H) (s : ℝ) :
    Monotone (B.box H s) :=
  fun _ _ he => B.box_mono hH (by linarith) he

lemma Conclusions.count (h : B.Conclusions) (s : ℝ) :
    ∃ W, IsLargest B.cost s W ∧ HasCount (fun H => B.box H s) (score B.cost s W) := by
  obtain ⟨_, _, hf, _⟩ := h.polygon
  obtain ⟨W,hW⟩ := hf s
  exact ⟨W,hW.toIsLargest,by simpa using hW.count⟩

lemma Conclusions.below (h : B.Conclusions) {s : ℝ} {U}
    (hU : 0 < score B.cost s U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H in atTop, ∃ x ∈ B.box H s (-δ), x ≠ 0 := by
  obtain ⟨W, hw, hc⟩ := h.count s
  have hw' := hU.trans_le (hw.le U)
  obtain ⟨δ,hδ,hc⟩ := hc _ (half_pos hw')
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hc, eventually_gt_atTop 1] with H hcH hH
  by_contra! hh
  have hl := (hcH _ Set.Subset.rfl (B.mono_relax hH.le s (by linarith))).2.1
  have : B.box H s (-δ) = {0} :=
    Set.Subset.antisymm (fun _ hx => hh _ hx)
      (Set.singleton_subset_iff.mpr (B.zero_mem (by linarith) _ _))
  rw [this, Set.ncard_singleton, Nat.cast_one] at hl
  exact (Real.one_lt_rpow hH (sub_pos.mpr (half_lt_self hw'))).not_ge hl

lemma Conclusions.critical (h : B.Conclusions) (hu : 0 ≤ u) (hw : B.Uniform u) :
    B.Critical u := by
  constructor
  · simpa [score, hw.cost_eq hu] using h.count 1
  · rintro ⟨U,hU⟩
    apply h.below (U := U)
    simpa [score, hw.cost_eq hu] using hU
  · intro hall
    apply h.only_zero
    simpa [hw.cost_eq hu] using hall

end BoxData

/-- Common-rate box law from integral box theorem. -/
theorem CriticalBoxTheorem.assemblyStep : IntegralBoxTheorem → CriticalBoxTheorem := by
  intro H S E D iq d _ B hB u hu hw
  exact (H iq hB).critical hu.le hw

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Integral
section

/-! # Integral boxes from adelic boxes

Proof of the integral box theorem assuming the adelic box
theorem and the equivalence of the integer and projective forms
of the joint property over ℚ. The comparison also works for
tightened or relaxed bounds: negative relaxation of the adelic
system forces integrality, and positive relaxation of that system
admits the integral points of the similarly relaxed box.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Filter Arith Function

/-! ## Transport to an isometrically isomorphic completion -/

namespace Tests
variable {K L L' V : Type} [Field K] [NormedField L] [NormedField L'] [Algebra K L] [Algebra K L']
  [AddCommGroup V] [Module K V]

/-- Change of local field. We give e pointing from new to old. -/
def transport (A : Tests K L V) (e : L' ≃ₐ[K] L) : Tests K L' V where
  ι := A.ι
  row j := e.symm.toLinearEquiv.toLinearMap.comp (A.row j)
  wt := A.wt

lemma DefinedOver.transport {E : IntermediateField K L} {A : Tests K L V}
    (h : A.DefinedOver E) (e : L' ≃ₐ[K] L) :
    (A.transport e).DefinedOver (E.comap e.toAlgHom) := by
  intro j x
  change e (e.symm (A.row j x)) ∈ E
  rw [e.apply_symm_apply]
  exact h j x

lemma mag_transport (A : Tests K L V) (e : L' ≃ₐ[K] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : V) :
    (A.transport e).mag t x = A.mag t x := by
  rw [mag_iSup, mag_iSup]
  refine iSup_congr fun j => ?_
  change Real.exp (A.wt j * t) * ‖e.symm (A.row j x)‖ = _
  rw [← he, e.apply_symm_apply]

variable [FiniteDimensional K V]

lemma IsBasis.transport {A : Tests K L V} {J : Type} [Fintype J] {r : J → A.ι}
    (h : A.IsBasis r) (e : L' ≃ₐ[K] L) :
    (A.transport e).IsBasis r := by
  apply isBasis_of_li h.card
  refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
  have he : ∑ j, e (c j) • (A.row ∘ r) j = 0 := by
    ext x
    have hx := congrArg e (DFunLike.congr_fun hc x)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      map_zero, map_sum, map_mul] at hx ⊢
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hx
    exact congrArg (_ * ·) (e.apply_symm_apply _).symm
  exact (map_eq_zero e).mp ((Fintype.linearIndependent_iff.mp h.2) _ he i)

lemma Spans.transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).Spans := by
  obtain ⟨r,hr⟩ := h.exists_isBasis
  exact (hr.transport e).spans

private lemma le_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    A.cost ≤ (A.transport e).cost := by
  obtain ⟨r,hr⟩ := h.exists_optimal
  exact hr.sum_eq.ge.trans (hr.isBasis.transport e).le_cost

lemma Spans.cost_transport {A : Tests K L V} (h : A.Spans) (e : L' ≃ₐ[K] L) :
    (A.transport e).cost = A.cost := by
  have he : (A.transport e).transport e.symm = A := by
    cases A
    unfold Tests.transport
    congr 1
    ext
    exact e.apply_symm_apply _
  exact le_antisymm (by simpa only [he] using le_transport (h.transport e) e.symm)
    (le_transport h e)

end Tests

/-! ## Adelic data attached to an integral box -/

namespace BoxData

local instance (priority := 2000) fieldbpi113p0 : OAI.piProjectionType (@Place.instAlgebraCompletion) := @Place.instAlgebraCompletion

variable {S : Finset Nat.Primes} {d : Type} [Fintype d] (B : BoxData S d)

def adelic : TestSystem (qMarks S) d where
  test := qMarks.elim
    ((B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S))
    (fun p => ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p))
  spans := qMarks.elim
    (by rw [qMarks.elim_arch]; exact ((Tests.coords_spans ..).append_left _).transport _)
    (fun p => by rw [qMarks.elim_fin]; exact ((Tests.coords_spans ..).append_left _).transport _)

lemma adelic_arch :
    B.adelic.test (qMarks.arch S) =
      (B.real.append (Tests.coords ℚ ℝ d)).transport (qMarks.archEquiv S) := by
  simp only [adelic, qMarks.elim_arch]

lemma adelic_fin (p : S) :
    B.adelic.test (qMarks.fin p) =
      ((B.padic p).append (Tests.coords ℚ _ d)).transport (qMarks.finEquiv p) := by
  simp only [adelic, qMarks.elim_fin]

lemma cost_adelic : B.adelic.cost = B.cost := by
  funext U
  unfold TestSystem.cost cost
  simp only [Place.rat_weight, one_mul]
  rw [qMarks.sum, adelic_arch]
  congr 1
  · exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [adelic_fin]
    exact (((Tests.coords_spans ..).append_left _).restrict _).cost_transport _

lemma DefinedOver.adelic {B : BoxData S d} {E D} (h : B.DefinedOver E D) :
    B.adelic.DefinedOver (qMarks.coeff E D) := by
  refine qMarks.elim ?_ (fun p => ?_)
  · rw [adelic_arch, qMarks.coeff_arch]
    exact (h.1.append (Tests.coords_definedOver _ _ _ _)).transport _
  · rw [adelic_fin, qMarks.coeff_fin]
    exact ((h.2 p).append (Tests.coords_definedOver _ _ _ _)).transport _

private lemma chart_mag {L : Type} [NormedField L] [CharZero L]
    (v : Place ℚ) (T : Tests ℚ L (d → ℚ))
    (e : v.Completion ≃ₐ[ℚ] L) (he : ∀ x, ‖e x‖ = ‖x‖)
    (t : ℝ) (x : d → ℚ) :
    ((T.append (Tests.coords ℚ L d)).transport e).mag t x =
      max (T.mag t x) (supNormAt v x) := by
  rw [Tests.mag_transport _ _ he, Tests.mag_append, Tests.mag_coords]
  congr 1
  refine iSup_congr fun i => ?_
  rw [← e.commutes, he, Place.norm_algebraMap]

lemma mag_arch (t : ℝ) (x : d → ℚ) :
    B.adelic.mag t (qMarks.arch S).val x =
      max (B.real.mag t x) (supNormAt (qMarks.arch S).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.arch S).prop]
  rw [adelic_arch]
  exact chart_mag _ _ _ qMarks.norm_archEquiv _ _

lemma mag_fin (t : ℝ) (p : S) (x : d → ℚ) :
    B.adelic.mag t (qMarks.fin p).val x =
      max ((B.padic p).mag t x) (supNormAt (qMarks.fin p).val x) := by
  rw [TestSystem.mag, dite_eq_left (qMarks.fin p).prop]
  rw [adelic_fin]
  exact chart_mag _ _ _ (qMarks.norm_finEquiv p) _ _

lemma sup_le_mag (t : ℝ) (v : Place ℚ) (x : d → ℚ) :
    supNormAt v x ≤ B.adelic.mag t v x := by
  by_cases hv : v ∈ qMarks S
  · suffices ∀ w : qMarks S, supNormAt w.val x ≤ B.adelic.mag t w.val x from this ⟨_,hv⟩
    exact qMarks.elim (by rw [mag_arch]; exact le_max_right ..)
      (fun p => by rw [mag_fin]; exact le_max_right ..)
  · rw [TestSystem.mag, dite_eq_right hv]

lemma mag_arch_cast (t : ℝ) (x : d → ℤ) :
    B.adelic.mag t (qMarks.arch S).val (cast x) =
      max (B.real.mag t (cast x)) ‖x‖ := by
  rw [mag_arch]
  exact congrArg _ (supNormAt_inf_intCast _ x)

variable {s e H : ℝ}

lemma mem_box_mag (hH : 0 < H) (x : d → ℤ) :
    x ∈ B.box H s e ↔
      B.adelic.mag (Real.log H) (qMarks.arch S).val (cast x) ≤ H ^ (s + e) ∧
      ∀ p, (B.padic p).mag (Real.log H) (cast x) ≤ H ^ e := by
  rw [mag_arch_cast, max_le_iff, and_comm (a := B.real.mag _ _ ≤ _), and_assoc]
  simp only [box, Set.mem_ofPred, Tests.mag_le_rpow hH, add_sub_right_comm s,
    show ∀ w : ℝ, e - w = -w + e from fun _ => by ring]

lemma box_le_adelic (hH : 1 ≤ H) (he : 0 ≤ e) :
    cast '' B.box H s e ⊆ B.adelic.box H s e := by
  classical
  rintro _ ⟨x,hx,rfl⟩ v
  rw [mem_box_mag _ (zero_lt_one.trans_le hH)] at hx
  by_cases hv : v ∈ qMarks S
  · rw [ite_eq_left hv]
    suffices ∀ w : qMarks S,
        B.adelic.mag (Real.log H) w.val (cast x) ≤ if w.val.IsInf then H ^ (s+e) else H ^ e
      from this ⟨_,hv⟩
    refine qMarks.elim ?_ (fun p => ?_)
    · rw [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)]
      exact hx.1
    · have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
      rw [ite_eq_right hn, mag_fin]
      exact max_le (hx.2 p) ((supNormAt_intCast_le_one _ hn _).trans (Real.one_le_rpow hH he))
  · have hn := mt ((qMarks S).mem_of_isInf (v := v)) hv
    rw [ite_eq_right hn, ite_eq_right hv, TestSystem.mag, dite_eq_right hv]
    exact supNormAt_intCast_le_one _ hn _

lemma adelic_le_box (hH : 1 ≤ H) (he : e ≤ 0) :
    B.adelic.box H s e ⊆ cast '' B.box H s e := by
  intro x hx
  have hi (i : d) : IsIntegral ℤ (x i) := by
    rw [FinPlace.isIntegral_iff]
    intro v
    apply (le_supNormAt (.fin v) x i).trans
    refine le_trans ((B.sup_le_mag ..).trans (hx (.fin v))) ?_
    rw [ite_eq_right (Place.not_isInf_fin _)]
    split
    · exact Real.rpow_le_one_of_one_le_of_nonpos hH he
    · exact le_rfl
  choose z hz using fun i => IsIntegrallyClosed.isIntegral_iff.mp (hi i)
  have hzx : cast z = x := funext fun i => by simpa [cast] using hz i
  refine ⟨z, ?_, hzx⟩
  rw [mem_box_mag _ (zero_lt_one.trans_le hH), hzx]
  constructor
  · have hm := hx (qMarks.arch S).val
    rwa [ite_eq_left (show (qMarks.arch S).val.IsInf from rfl)] at hm
  · intro p
    have hn : ¬(qMarks.fin p).val.IsInf := Place.not_isInf_fin _
    have hm := hx (qMarks.fin p).val
    rw [ite_eq_right hn, ite_eq_left (qMarks.fin p).prop, mag_fin] at hm
    exact (le_max_left ..).trans hm

/-! ## Transfer the conclusions -/

variable {γ : ℕ → ℝ}

lemma face_of_adelic {W} (h : B.adelic.FaceConclusions γ s W) :
    HasBoxFace cast B.box 1 B.cost γ s W := by
  have hf : HasBoxFace id B.adelic.box 1 B.cost γ s W := by
    simpa [cost_adelic] using h.boxFace
  refine ⟨hf.toHasFace, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨δ,hδ,hc⟩ := hf.count ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hc,eventually_ge_atTop 1] with H hcH hH T hsub hsup
    obtain ⟨hfin,hbound⟩ := hcH (cast '' T)
      ((B.adelic_le_box hH (neg_nonpos.mpr hδ.le)).trans (Set.image_mono hsub))
      ((Set.image_mono hsup).trans (B.box_le_adelic hH hδ.le))
    rw [Set.ncard_image_of_injective _ cast_injective] at hbound
    exact ⟨hfin.of_finite_image cast_injective.injOn, hbound⟩
  · obtain ⟨δ,hδ,hu⟩ := hf.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 1] with H huH hH
    rw [Set.image_id] at huH
    exact (Submodule.span_mono (B.box_le_adelic hH hδ.le)).trans huH
  · intro r hr
    obtain ⟨δ,hδ,hl⟩ := hf.lower r hr
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hl,eventually_ge_atTop 1] with H hlH hH
    rw [Set.image_id] at hlH
    exact hlH.trans (Submodule.span_mono (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))

lemma minima_of_adelic (h : HasBoxMinima id B.adelic.box γ) :
    HasBoxMinima cast B.box γ where
  past i hi ε hε := by
    obtain ⟨δ,hδ,hp⟩ := h.past i hi ε hε
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hp,eventually_ge_atTop 1] with H hpH hH
    rw [Set.image_id, Set.image_id] at hpH
    exact ⟨hpH.1.trans_le (Submodule.finrank_mono (Submodule.span_mono
        (B.adelic_le_box hH (neg_nonpos.mpr hδ.le)))),
      (Submodule.finrank_mono (Submodule.span_mono (B.box_le_adelic hH hδ.le))).trans hpH.2⟩

lemma conclusions_of_adelic (hp : B.adelic.PolygonConclusions γ)
    (hf : ∀ s, ∃ W, B.adelic.FaceConclusions γ s W)
    (hm : HasBoxMinima id B.adelic.box γ) :
    B.Conclusions := by
  have hp' := hp.toIsLowerPolygon
  rw [cost_adelic] at hp'
  constructor
  · exact ⟨γ, hp', (fun s => (hf s).imp fun _ => B.face_of_adelic), B.minima_of_adelic hm⟩
  · intro s hs
    obtain ⟨W,hW⟩ := hf s
    have h := B.face_of_adelic hW
    have he : W = ⊥ := by
      by_contra hne
      have hn : 0 ≤ score B.cost s W := by
        simpa [score, cost_bot] using h.le ⊥
      exact (hs W hne).not_ge (sub_nonneg.mp hn)
    subst W
    obtain ⟨δ,hδ,hu⟩ := h.upper
    refine ⟨δ,hδ,?_⟩
    filter_upwards [hu,eventually_ge_atTop 0] with H huH hH
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr (B.zero_mem hH _ _))
    intro x hx
    have hz : cast x = 0 :=
      (Submodule.mem_bot _).mp (huH (Submodule.subset_span ⟨x,hx,rfl⟩))
    exact Set.mem_singleton_iff.mpr (cast_injective (hz.trans cast_zero.symm))

end BoxData

theorem IntegralBoxTheorem.assemblyStep :
    AdelicBoxTheorem → IntegerEquivalence → IntegralBoxTheorem := by
  intro had hie S E D iq d _ B hB
  obtain ⟨_,_,hp,hf,hm⟩ := had ((hie S E D).mp iq) B.adelic hB.adelic
  exact B.conclusions_of_adelic hp hf hm

end OAI.NumberTheory.Transcendence.CurvePeriods

end
end
end
