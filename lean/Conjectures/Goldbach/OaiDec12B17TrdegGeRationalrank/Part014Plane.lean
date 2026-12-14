import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part022Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part029EtO
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Part118AIC
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Valuation.ValuationSubring

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Deep.RZ.Basic
section

/-!
# Riemann–Zariski space of a field extension

Points are all valuation subrings; the membership predicates form an open subbasis.
We also consider the subspace over an arbitrary set of elements (valuation subrings
containing them). This is spectral, e.g. directly by ultrafilters.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Set Filter Topology TopologicalSpace Spectral

/-- Absolute Riemann–Zariski space. -/

structure RZ (K : Type*) [Field K] where
  ring : ValuationSubring K

namespace RZ

variable {K L M : Type*} [Field K] [Field L] [Field M]

def equiv : RZ K ≃ ValuationSubring K := ⟨ring, mk, fun _ => rfl, fun _ => rfl⟩

/-- The set `|x| ≤ 1`. -/
def basic (x : K) : Set (RZ K) := {v | x ∈ v.1}

instance : TopologicalSpace (RZ K) := generateFrom (range basic)

@[simp] theorem mem_basic {v : RZ K} {x : K} : v ∈ basic x ↔ x ∈ v.1 := Iff.rfl

theorem isOpen_basic (x : K) : IsOpen (basic x) :=
  isOpen_generateFrom_of_mem (mem_range_self _)

/-- Relative Riemann–Zariski space: valuation rings containing `S`. -/
def over (S : Set K) : Set (RZ K) := {v | S ⊆ v.1}

theorem mem_over {S : Set K} {v : RZ K} : v ∈ over S ↔ S ⊆ v.1 := Iff.rfl

theorem subbasis :
    (instTopologicalSpace : TopologicalSpace (RZ K)) = generateFrom (range basic) := rfl

theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → RZ K} :
    Continuous f ↔ ∀ x, IsOpen (f ⁻¹' basic x) := by
  rw [subbasis, continuous_generateFrom_iff, forall_mem_range]

theorem specializes_iff {v w : RZ K} : v ⤳ w ↔ w.1 ≤ v.1 := by
  rw [specializes_iff_subbasis subbasis, forall_mem_range]
  exact ⟨fun h x hx => h x hx, fun h _ hx => h hx⟩

instance : T0Space (RZ K) := (t0Space_iff_inseparable _).mpr fun _ _ h =>
  equiv.injective (le_antisymm (specializes_iff.mp h.symm.specializes)
    (specializes_iff.mp h.specializes))

theorem basic_union_inv (x : K) : basic x ∪ basic (x⁻¹) = univ :=
  eq_univ_of_forall fun v => v.1.mem_or_inv_mem x

private theorem ufp (u : Ultrafilter (RZ K)) :
    ∃ v, ∀ s ∈ range basic, v ∈ s ↔ s ∈ u := by
  let V : ValuationSubring K :=
    { carrier := {x | ∀ᶠ (v : RZ K) in u, x ∈ v.1}
      zero_mem' := show ∀ᶠ (v : RZ K) in u, (0 : K) ∈ v.1 from .of_forall fun v => v.1.zero_mem
      one_mem' := show ∀ᶠ (v : RZ K) in u, (1 : K) ∈ v.1 from .of_forall fun v => v.1.one_mem
      , add_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.add_mem x y h.1 h.2
      mul_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x y} hx hy => (hx.and hy).mono fun v h => v.1.mul_mem x y h.1 h.2
      neg_mem' := by
        simp only [Set.mem_ofPred]
        exact fun {x} hx => hx.mono fun v h => v.1.neg_mem x h
      mem_or_inv_mem' := fun x => show basic x ∈ u ∨ basic x⁻¹ ∈ u from Ultrafilter.union_mem_iff.mp <| by
        rw [basic_union_inv]
        exact Filter.univ_mem }
  refine ⟨⟨V⟩, ?_⟩
  rintro _ ⟨_, rfl⟩
  exact Iff.rfl

instance : SpectralSpace (RZ K) := spectralSpace_of_subbasis subbasis ufp

theorem isCompact_basic (x : K) : IsCompact (basic x) :=
  isCompact_of_subbasis subbasis ufp (mem_range_self x)

theorem isPatchClosed_basic (x : K) : IsPatchClosed (basic x) :=
  isPatchClosed_of_isOpen (isOpen_basic x) (isCompact_basic x)

theorem isSpectralMap_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] {f : X → RZ K} :
    IsSpectralMap f ↔ ∀ x, IsOpen (f ⁻¹' basic x) ∧ IsCompact (f ⁻¹' basic x) :=
  ⟨fun h x => ⟨(isOpen_basic x).preimage h.continuous,
      h.isCompact_preimage_of_isOpen (isOpen_basic x) (isCompact_basic x)⟩,
    fun h => isSpectralMap_of_subbasis subbasis (forall_mem_range.mpr h)⟩

/-! ## The relative space -/

theorem over_eq (S : Set K) : over S = ⋂ x ∈ S, basic x :=
  ext fun _ => by rw [mem_iInter₂]; exact Iff.rfl

theorem isPatchClosed_over (S : Set K) : IsPatchClosed (over S) := by
  rw [over_eq]
  exact isPatchClosed_iInter fun x => isPatchClosed_iInter fun _ => isPatchClosed_basic x

instance (S : Set K) : SpectralSpace (over S) := (isPatchClosed_over S).spectralSpace

theorem isCompact_over (S : Set K) : IsCompact (over S) :=
  (isPatchClosed_over S).isCompact

theorem isOpen_over {S : Set K} (hS : S.Finite) : IsOpen (over S) := by
  rw [over_eq]
  exact hS.isOpen_biInter fun x _ => isOpen_basic x

@[simp] theorem over_empty : over (∅ : Set K) = univ :=
  ext fun _ => iff_of_true (empty_subset _) trivial

@[simp] theorem over_singleton (x : K) : over {x} = basic x :=
  ext fun _ => singleton_subset_iff

theorem over_union (S T : Set K) : over (S ∪ T) = over S ∩ over T :=
  ext fun _ => union_subset_iff

theorem over_insert (x : K) (S : Set K) : over (insert x S) = basic x ∩ over S :=
  ext fun _ => insert_subset_iff

theorem over_anti : Antitone (over (K := K)) :=
  fun _ _ h _ hv => subset_trans h hv

theorem over_stableUnderGeneralization (S : Set K) : StableUnderGeneralization (over S) :=
  fun _ _ h hv _ hx => specializes_iff.mp h (hv hx)

theorem basis : IsTopologicalBasis (over '' {S : Set K | S.Finite}) := by
  refine (isTopologicalBasis_of_subbasis (subbasis (K := K))).of_isOpen_of_subset ?_ ?_
  · rintro _ ⟨_, h, rfl⟩; exact isOpen_over h
  · rintro _ ⟨f, ⟨hf, hf'⟩, rfl⟩
    rw [← image_univ] at hf'
    obtain ⟨S, -, hS, rfl⟩ := hf.exists_subset_finite_image_eq hf'
    exact ⟨S, hS, (over_eq S).trans (sInter_image _ _).symm⟩

theorem hasBasis_nhds (v : RZ K) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v ∈ over S) over := by
  refine hasBasis_iff.mpr fun t => ?_
  rw [basis.mem_nhds_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, hv, h⟩; exact ⟨S, ⟨hS, hv⟩, h⟩
  · rintro ⟨S, ⟨hS, hv⟩, h⟩; exact ⟨_, ⟨S, hS, rfl⟩, hv, h⟩

theorem hasBasis_nhds_sub {U : Set (RZ K)} (v : U) :
    (𝓝 v).HasBasis (fun S => S.Finite ∧ v.1 ∈ over S) (fun S => Subtype.val ⁻¹' over S) := by
  rw [nhds_subtype]
  exact (hasBasis_nhds _).comap _

def generic : RZ K := ⟨⊤⟩

theorem generic_spec (v : RZ K) : generic ⤳ v :=
  specializes_iff.mpr (show _ ≤ ⊤ from le_top)

instance : IrreducibleSpace (RZ K) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (generic_spec v) (mem_univ v)).isIrreducible

def genericOver (S : Set K) : over S := ⟨generic, fun _ _ => trivial⟩

theorem genericOver_spec {S : Set K} (v : over S) : genericOver S ⤳ v :=
  IsInducing.subtypeVal.specializes_iff.mp (generic_spec v.1)

instance (S : Set K) : IrreducibleSpace (over S) :=
  (irreducibleSpace_def _).mpr
    (isGenericPoint_iff_specializes.mpr fun v =>
      iff_of_true (genericOver_spec v) (mem_univ v)).isIrreducible

/-! ## Functoriality -/

/-- Restriction of valuations. -/
def restrict (f : K →+* L) : C(RZ L, RZ K) where
  toFun v := ⟨v.1.comap f⟩
  continuous_toFun := continuous_iff.mpr (fun x => isOpen_basic (f x))

@[simp] theorem restrict_ring (f : K →+* L) (v : RZ L) :
    (restrict f v).1 = v.1.comap f := rfl

@[simp] theorem restrict_id : restrict (RingHom.id K) = ContinuousMap.id (RZ K) := rfl

@[simp] theorem restrict_comp (f : K →+* L) (g : L →+* M) :
    restrict (g.comp f) = (restrict f).comp (restrict g) := rfl

@[simp] theorem restrict_preimage_basic (f : K →+* L) (x : K) :
    restrict f ⁻¹' basic x = basic (f x) := rfl

@[simp] theorem restrict_preimage_over (f : K →+* L) (S : Set K) :
    restrict f ⁻¹' over S = over (f '' S) :=
  Set.ext fun _ => by
    rw [mem_preimage, mem_over, mem_over, image_subset_iff]
    exact Iff.rfl

theorem isSpectralMap_restrict (f : K →+* L) : IsSpectralMap (restrict f) :=
  isSpectralMap_iff.mpr fun x => ⟨isOpen_basic (f x), isCompact_basic (f x)⟩

def map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    C(over T, over S) where
  toFun v := ⟨restrict f v.1, fun _ hx => v.2 (h hx)⟩
  continuous_toFun := ((restrict f).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem map_val {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T)
    (v : over T) : (map f h v).1 = restrict f v.1 := rfl

theorem isSpectralMap_map {S : Set K} {T : Set L} (f : K →+* L) (h : MapsTo f S T) :
    IsSpectralMap (map f h) :=
  isSpectralMap_of_comp .subtypeVal
    ((isSpectralMap_restrict f).comp (isPatchClosed_over T).isSpectralMap)

section

open ValuationSubring

variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

/-- A ring map between valuation subrings over a field embedding is local iff the source
is precisely the restriction of the target. -/
theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

def valuationMap (f : K →+* L) (h : A ≤ B.comap f) : A →+* B :=
  (f.comp A.subtype).codRestrict B (fun x => h x.2)

@[simp] theorem valuationMap_apply (f : K →+* L) (h : A ≤ B.comap f) (x : A) :
    (valuationMap f h x : L) = f x := rfl

instance (f : K →+* L) : IsLocalHom (valuationMap (A := B.comap f) f le_rfl) :=
  (local_iff f _ (fun _ => rfl)).mpr rfl

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end

theorem restrict_surjective (f : K →+* L) : Function.Surjective (restrict f) := fun v =>
  let ⟨W, h⟩ := exists_extension f v.1
  ⟨⟨W⟩, equiv.injective h⟩

theorem map_surjective (f : K →+* L) (S : Set K) :
    Function.Surjective (map f (mapsTo_image f S)) := by
  intro v
  obtain ⟨w, hw⟩ := restrict_surjective f v.1
  have : w ∈ over (f '' S) := by
    rw [← restrict_preimage_over, mem_preimage, hw]
    exact v.2
  exact ⟨⟨w, this⟩, Subtype.ext hw⟩

/-! ## Everywhere regular functions -/

/-- The elements of `K` belonging to all valuations in `U`. -/
def regular (U : Set (RZ K)) : Subring K := {
  carrier := {x | ∀ v ∈ U, x ∈ v.1}
  zero_mem' v _ := v.1.zero_mem
  one_mem' v _ := v.1.one_mem
  , add_mem' ha hb v hv := v.1.add_mem _ _ (ha v hv) (hb v hv)
  neg_mem' ha v hv := v.1.neg_mem _ (ha v hv)
  mul_mem' ha hb v hv := v.1.mul_mem _ _ (ha v hv) (hb v hv) }

theorem mem_regular {U : Set (RZ K)} {x : K} :
    x ∈ regular U ↔ ∀ v ∈ U, x ∈ v.1 := Iff.rfl

theorem regular_anti : Antitone (regular (K := K)) :=
  fun _ _ h _ hx v hv => hx v (h hv)

theorem over_regular {U : Set (RZ K)} {S : Set K} :
    U ⊆ over S ↔ S ⊆ regular U :=
  ⟨fun h _ hx _ hv => h hv hx, fun h _ hv _ hx => h hx _ hv⟩

theorem subset_regular_over (S : Set K) : S ⊆ regular (over S) :=
  over_regular.mp subset_rfl

theorem over_regular_over (S : Set K) : over (regular (over S) : Set K) = over S :=
  (over_anti (subset_regular_over S)).antisymm (over_regular.mpr subset_rfl)

@[simp] theorem over_closure (S : Set K) :
    over (Subring.closure S : Set K) = over S :=
  Set.ext fun v => Subring.closure_le (t := v.1.toSubring)

theorem regular_over_eq (S : Set K) :
    regular (over S) = (integralClosure (Subring.closure S) K).toSubring := by
  rw [← iInf_valuationSubring_superset]
  refine SetLike.ext fun x => ?_
  rw [mem_regular, Subring.mem_iInf]
  exact ⟨fun h v => h ⟨v.1⟩ v.2, fun h v hv => h ⟨v.1, hv⟩⟩

theorem mem_regular_over {S : Set K} {x : K} :
    x ∈ regular (over S) ↔ IsIntegral (Subring.closure S) x := by
  rw [regular_over_eq]
  exact mem_integralClosure_iff _ _

theorem mem_regular_over_subring {S : Subring K} {x : K} :
    x ∈ regular (over (S : Set K)) ↔ IsIntegral S x := by
  rw [mem_regular_over, Subring.closure_eq]

@[simp] theorem regular_over_valuation (V : ValuationSubring K) :
    regular (over (V : Set K)) = V.toSubring :=
  le_antisymm (fun _ hx => hx ⟨V⟩ (fun _ h => h)) (subset_regular_over (V : Set K))

theorem regular_restrict (f : K →+* L) (U : Set (RZ L)) :
    regular (restrict f '' U) = (regular U).comap f := by
  refine SetLike.ext fun x => ?_
  rw [mem_regular, forall_mem_image]
  exact Iff.rfl

theorem regular_restrict_over (f : K →+* L) (S : Set K) :
    regular (over S) = (regular (over (f '' S))).comap f := by
  rw [← regular_restrict, ← restrict_preimage_over,
    image_preimage_eq _ (restrict_surjective f)]

end RZ
end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Place
section

/-!
# Places

Partially defined homomorphisms, characterized by a valuation ring and an embedding
of its residue field. Unlike the latter presentation, they transparently compose.
Functoriality of Riemann–Zariski spaces is not limited to field embeddings but available
for places.

Also prove the place extension theorem into algebraically closed target fields.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.RZ

/-- A place from `K` to `L`, represented by its graph. -/
structure Place (K L : Type*) [Field K] [Field L] where
  graph : Subring (K × L)
  functional : ∀ {x y z}, (x, y) ∈ graph → (x, z) ∈ graph → y = z
  complete : ∀ x, (∃ y, (x, y) ∈ graph) ∨ (x⁻¹, 0) ∈ graph

namespace Place

variable {K L M N : Type*} [Field K] [Field L] [Field M] [Field N]
variable {x x' : K} {y y' : L} {z : M}

def Maps (p : Place K L) (x : K) (y : L) : Prop := (x, y) ∈ p.graph

section
variable {p : Place K L}

lemma Maps.unique (h : p.Maps x y) (h' : p.Maps x y') : y = y' :=
  p.functional h h'

lemma zero (p : Place K L) : p.Maps 0 0 := p.graph.zero_mem

lemma one (p : Place K L) : p.Maps 1 1 := p.graph.one_mem

lemma Maps.add (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x + x') (y + y') :=
  p.graph.add_mem h h'

lemma Maps.neg (h : p.Maps x y) : p.Maps (-x) (-y) :=
  p.graph.neg_mem h

lemma Maps.sub (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x - x') (y - y') :=
  p.graph.sub_mem h h'

lemma Maps.mul (h : p.Maps x y) (h' : p.Maps x' y') : p.Maps (x * x') (y * y') :=
  p.graph.mul_mem h h'

lemma Maps.pow (h : p.Maps x y) (n : ℕ) : p.Maps (x ^ n) (y ^ n) :=
  p.graph.pow_mem h n

lemma Maps.ne_zero (h : p.Maps x y) (hy : y ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact hy (h.unique p.zero)

lemma Maps.not_inv_zero (h : p.Maps x y) (hx : x ≠ 0) : ¬ p.Maps x⁻¹ 0 := by
  intro h'
  have k := h.mul h'
  rw [mul_zero, mul_inv_cancel₀ hx] at k
  exact one_ne_zero (p.one.unique k)

lemma Maps.inv (h : p.Maps x y) (hy : y ≠ 0) : p.Maps x⁻¹ y⁻¹ := by
  obtain (⟨w, hw⟩ | hx) := p.complete x⁻¹
  · have k := h.mul hw
    rw [mul_inv_cancel₀ (h.ne_zero hy)] at k
    rw [inv_eq_of_mul_eq_one_right (k.unique p.one)]
    exact hw
  · rw [inv_inv] at hx
    exact (hy (h.unique hx)).elim

end

lemma ext {p q : Place K L} (h : ∀ ⦃x y⦄, p.Maps x y → q.Maps x y) : p = q := by
  suffices e : p.graph = q.graph by cases p; cases q; cases e; rfl
  refine le_antisymm (fun _ hx => h hx) ?_
  rintro ⟨x, y⟩ hy
  change q.Maps x y at hy
  obtain ⟨z, hz⟩ : ∃ z, p.Maps x z := by
    obtain rfl | hx := eq_or_ne x 0
    · exact ⟨0, p.zero⟩
    · exact (p.complete x).resolve_right (fun hb => hy.not_inv_zero hx (h hb))
  exact hy.unique (h hz) ▸ hz

/-- A field embedding as a place. -/
def ofHom (f : K →+* L) : Place K L where
  graph := {
    carrier := {xy | f xy.1 = xy.2}
    zero_mem' := map_zero f
    one_mem' := map_one f
    , add_mem' := by simp +contextual
    mul_mem' := by simp +contextual
    neg_mem' := by simp +contextual }
  functional h h' := Eq.trans (Eq.symm h) h'
  complete x := .inl ⟨f x, rfl⟩

@[simp] lemma ofHom_maps (f : K →+* L) : (ofHom f).Maps x y ↔ f x = y := Iff.rfl

def id (K : Type*) [Field K] : Place K K := ofHom (.id K)

@[simp] lemma id_maps : (id K).Maps x x' ↔ x = x' := Iff.rfl

def comp (q : Place L M) (p : Place K L) : Place K M where
  graph := {
    carrier := {xz | ∃ y, p.Maps xz.1 y ∧ q.Maps y xz.2}
    zero_mem' := ⟨0, p.zero, q.zero⟩
    one_mem' := ⟨1, p.one, q.one⟩
    , add_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.add h', g.add g'⟩
    mul_mem' := by
      rintro _ _ ⟨_, h, g⟩ ⟨_, h', g'⟩
      exact ⟨_, h.mul h', g.mul g'⟩
    neg_mem' := by
      rintro _ ⟨_, h, g⟩
      exact ⟨_, h.neg, g.neg⟩ }
  functional := by
    rintro x z z' ⟨y, h, g⟩ ⟨y', h', g'⟩
    obtain rfl := h.unique h'
    exact g.unique g'
  complete x := by
    obtain (⟨y, h⟩ | hx) := p.complete x
    · obtain rfl | hy := eq_or_ne y 0
      · exact .inl ⟨_, _, h, q.zero⟩
      obtain (⟨z, g⟩ | g) := q.complete y
      · exact .inl ⟨_, _, h, g⟩
      · exact .inr ⟨_, Maps.inv h hy, g⟩
    · exact .inr ⟨_, hx, q.zero⟩

@[simp] lemma comp_maps (q : Place L M) (p : Place K L) :
    (q.comp p).Maps x z ↔ ∃ y, p.Maps x y ∧ q.Maps y z := Iff.rfl

lemma Maps.trans {p : Place K L} {q : Place L M} (h : p.Maps x y) (g : q.Maps y z) :
    (q.comp p).Maps x z := ⟨_, h, g⟩

lemma comp_assoc (r : Place M N) (q : Place L M) (p : Place K L) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  apply ext
  rintro _ _ ⟨_, h, _, g, k⟩
  exact ⟨_, ⟨_, h, g⟩, k⟩

@[simp] lemma id_comp (p : Place K L) : (id L).comp p = p := ext (by simp)

@[simp] lemma comp_id (p : Place K L) : p.comp (id K) = p := ext (by simp)

@[simp] lemma ofHom_comp (f : K →+* L) (g : L →+* M) :
    ofHom (g.comp f) = (ofHom g).comp (ofHom f) := ext (by simp)

lemma ofHom_injective : Function.Injective (ofHom (K := K) (L := L)) := by
  intro f g e
  ext x
  exact (ofHom_maps f).mp (e ▸ ((ofHom_maps g).mpr rfl))

/-- Raw evaluation; only valid when defined. -/
def eval (p : Place K L) (x : K) : L := Classical.epsilon (p.Maps x)

lemma Maps.eval_eq {p : Place K L} (h : p.Maps x y) : p.eval x = y :=
  Maps.unique (Classical.epsilon_spec (show ∃ y, p.Maps x y from ⟨_, h⟩)) h

/-! ## Domain and valuation ring description -/

variable (p : Place K L)

def dom : ValuationSubring K := {
  carrier := {x | ∃ y, p.Maps x y}
  zero_mem' := ⟨_, p.zero⟩
  one_mem' := ⟨_, p.one⟩
  , add_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.add g⟩
  mul_mem' := by rintro _ _ ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, h.mul g⟩
  neg_mem' := by rintro _ ⟨_, h⟩; exact ⟨_, h.neg⟩
  mem_or_inv_mem' x := (p.complete x).imp_right (fun h => ⟨_, h⟩) }

lemma mem_dom : x ∈ p.dom ↔ ∃ y, p.Maps x y := Iff.rfl

lemma maps_eval (hx : x ∈ p.dom) : p.Maps x (p.eval x) := Classical.epsilon_spec hx

lemma Maps.mem {p : Place K L} (h : p.Maps x y) : x ∈ p.dom := ⟨_, h⟩

def toHom : p.dom →+* L where
  toFun x := p.eval x
  map_zero' := p.zero.eval_eq
  map_one' := p.one.eval_eq
  map_add' x y := ((p.maps_eval x.2).add (p.maps_eval y.2)).eval_eq
  map_mul' x y := ((p.maps_eval x.2).mul (p.maps_eval y.2)).eval_eq

lemma maps_toHom (x : p.dom) : p.Maps x (p.toHom x) := p.maps_eval x.2

lemma maps_zero_of_nonunits (hx : x ∈ p.dom.nonunits) : p.Maps x 0 := by
  obtain (rfl | h) := (p.dom.mem_nonunits_iff_or).mp hx
  · exact p.zero
  simpa only [Maps, inv_inv] using (p.complete x⁻¹).resolve_left h

open IsLocalRing

instance : IsLocalHom p.toHom := by
  apply ((local_hom_TFAE p.toHom).out 1 4).mpr
  intro x hx
  rw [Ideal.mem_comap, (p.maps_toHom x).unique (p.maps_zero_of_nonunits
    (ValuationSubring.coe_mem_nonunits_iff.mpr hx))]
  exact Ideal.zero_mem _

section
variable {V : ValuationSubring K} (f : V →+* L) [IsLocalHom f]

def ofValuation : Place K L where
  graph := (V.subtype.prod f).range
  functional := by
    rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
    have e : a = b := Subtype.ext ((congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm)
    subst b
    exact congrArg Prod.snd (ha.symm.trans hb)
  complete x := by
    by_cases hx : x ∈ V
    · exact .inl ⟨f ⟨x,hx⟩, ⟨x,hx⟩, rfl⟩
    obtain ⟨h,h'⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp
      ((V.mem_nonunits_iff_or (x := x⁻¹)).mpr (.inr (by simpa)))
    refine .inr ⟨⟨_, h⟩, Prod.ext rfl ?_⟩
    change f ⟨_, h⟩ = 0
    by_contra hn
    exact h' (IsLocalHom.map_nonunit (f := f) _ (isUnit_iff_ne_zero.mpr hn))

lemma ofValuation_maps : (ofValuation f).Maps x y ↔ ∃ hx : x ∈ V, f ⟨x, hx⟩ = y := by
  constructor
  · rintro ⟨⟨a, h⟩, e⟩
    obtain rfl : a = x := congrArg Prod.fst e
    exact ⟨h, congrArg Prod.snd e⟩
  · rintro ⟨h, rfl⟩; exact ⟨⟨_, h⟩, rfl⟩

@[simp] lemma ofValuation_dom : (ofValuation f).dom = V := by
  ext; simp [mem_dom, ofValuation_maps]

end

@[simp] lemma ofValuation_toHom : ofValuation p.toHom = p := by
  apply ext
  intro x y h
  obtain ⟨hx, rfl⟩ := (ofValuation_maps _).mp h
  exact p.maps_toHom ⟨x, hx⟩

def res (V : ValuationSubring K) : Place K (ResidueField V) := ofValuation (residue V)

@[simp] lemma res_dom (V : ValuationSubring K) : (res V).dom = V := ofValuation_dom _

/-! ## Functoriality -/

def comap (V : ValuationSubring L) : ValuationSubring K := ((res V).comp p).dom

lemma dom_comp_mem (q : Place L M) :
    x ∈ (q.comp p).dom ↔ ∃ y, p.Maps x y ∧ y ∈ q.dom := by
  constructor
  · rintro ⟨_, _, h, g⟩; exact ⟨_, h, g.mem⟩
  · rintro ⟨_, h, _, g⟩; exact ⟨_, _, h, g⟩

lemma mem_comap (V : ValuationSubring L) :
    x ∈ p.comap V ↔ ∃ y, p.Maps x y ∧ y ∈ V := by
  rw [comap, dom_comp_mem, res_dom]

lemma Maps.mem_comap {p : Place K L} (h : p.Maps x y) (V : ValuationSubring L) :
    x ∈ p.comap V ↔ y ∈ V := by
  rw [Place.mem_comap]
  constructor
  · rintro ⟨_, g, hy⟩; exact g.unique h ▸ hy
  · exact fun hy => ⟨_, h, hy⟩

lemma comap_le (V : ValuationSubring L) : p.comap V ≤ p.dom := by
  intro x hx
  obtain ⟨_, h, _⟩ := (p.mem_comap _).mp hx
  exact h.mem

lemma dom_comp (q : Place L M) : (q.comp p).dom = p.comap q.dom :=
  SetLike.ext (fun _ => by rw [dom_comp_mem, mem_comap])

lemma comap_comp (q : Place L M) (V : ValuationSubring M) :
    (q.comp p).comap V = p.comap (q.comap V) := by
  rw [comap, ← comp_assoc, dom_comp]
  rfl

@[simp] lemma comap_ofHom (f : K →+* L) (V : ValuationSubring L) :
    (ofHom f).comap V = V.comap f := by
  ext; simp [mem_comap]

lemma comap_isSpectralMap :
    IsSpectralMap (fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) := by
  apply isSpectralMap_iff.mpr
  intro x
  by_cases hx : x ∈ p.dom
  · obtain ⟨y, h⟩ := (p.mem_dom).mp hx
    have e : _ = basic y := Set.ext (fun v =>
      show v ∈ ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) ↔ _ from
        h.mem_comap v.1)
    rw [e]; exact ⟨isOpen_basic y, isCompact_basic y⟩
  · have e : ((fun v : RZ L => (⟨p.comap v.1⟩ : RZ K)) ⁻¹' basic x) = ∅ :=
      Set.eq_empty_of_forall_notMem (fun v h => hx (p.comap_le v.1 h))
    rw [e]; exact ⟨isOpen_empty, isCompact_empty⟩

def rz : C(RZ L, RZ K) := ⟨_, p.comap_isSpectralMap.continuous⟩

lemma rz_comp (q : Place L M) : (q.comp p).rz = p.rz.comp q.rz :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (p.comap_comp q v.1))

lemma rz_ofHom (f : K →+* L) : (ofHom f).rz = restrict f :=
  ContinuousMap.ext (fun v => RZ.equiv.injective (comap_ofHom f v.1))

section
variable {U : ValuationSubring K} {V : ValuationSubring L} (h : U ≤ p.comap V)

def hom : U →+* V :=
  (p.toHom.comp (Subring.inclusion (show U.toSubring ≤ p.dom.toSubring from
    h.trans (p.comap_le V)))).codRestrict V fun x =>
      ((p.maps_toHom _).mem_comap V).mp (h x.2)

lemma coe_hom (x : U) : (p.hom h x : L) = p.eval x := rfl

lemma maps_hom (x : U) : p.Maps x (p.hom h x) :=
  p.maps_eval (p.comap_le V (h x.2))

instance : IsLocalHom (p.hom (U := p.comap V) le_rfl) := by
  constructor
  rintro x hx
  have hx' : (p.hom le_rfl x : L) ∉ V.nonunits := fun hn =>
    ValuationSubring.coe_mem_nonunits_iff.mp hn hx
  rw [V.mem_nonunits_iff_or, not_or, not_not] at hx'
  by_contra h
  have h' : (x : K) ∈ (p.comap V).nonunits := ValuationSubring.coe_mem_nonunits_iff.mpr h
  have m := p.maps_hom le_rfl x
  exact ((p.comap V).mem_nonunits_iff_or.mp h').resolve_left (m.ne_zero hx'.1)
    (((m.inv hx'.1).mem_comap V).mpr hx'.2)

end

/-! ## Extension theorem -/

variable {A : Type*} [CommRing A]

private def Func (G : Subring (K × L)) : Prop := ∀ y, (0, y) ∈ G → y = 0

private lemma func_range (f : A →+* K) (g : A →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : Func (f.prod g).range := by
  rintro y ⟨x, e⟩
  exact (show g x = y from congrArg Prod.snd e) ▸ h (show f x = 0 from congrArg Prod.fst e)

private lemma exists_maximal (G : Subring (K × L)) (hG : Func G) :
    ∃ G', G ≤ G' ∧ Maximal Func G' := by
  refine zorn_le_nonempty₀ {H | Func H} ?_ G hG
  intro c hc hch X hX
  have : Nonempty c := ⟨⟨X, hX⟩⟩
  refine ⟨⨆ H : c, H.1, ?_, fun H h => le_iSup (fun H : c => H.1) ⟨_, h⟩⟩
  intro y hy
  obtain ⟨H, h⟩ := (Subring.mem_iSup_of_directed hch.directedOn.directed_val).mp hy
  exact hc H.2 y h

variable [IsAlgClosed L]

lemma nonempty_algHom [Algebra K A] [Algebra K L] [Algebra.FiniteType K A]
    [Nontrivial A] : Nonempty (A →ₐ[K] L) := by
  obtain ⟨I, _⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ I)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ K I)⟩

-- Maximality + existence of a dominating valuation ring imply completeness:
-- given any element of that valuation ring, specialize its residue together with
-- the already prescribed base, via Nullstellensatz.
private lemma specializes_point {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (V : ValuationSubring K) (f : A →+* V) (g : A →+* L)
    [IsLocalHom f] [IsLocalHom g] (h : G ≤ ((V.subtype.comp f).prod g).range) (x : V) :
    ∃ y, (x.val, y) ∈ G ∧ (residue V x = 0 → y = 0) := by
  let := (ResidueField.map f).toAlgebra
  let := (ResidueField.lift g).toAlgebra
  let C := Algebra.adjoin (ResidueField A) {residue V x}
  have := C.fg_iff_finiteType.mp ⟨{residue V x}, by rw [Finset.coe_singleton]⟩
  obtain ⟨e⟩ : Nonempty (C →ₐ[ResidueField A] L) := nonempty_algHom
  let S := C.toSubring.comap (residue V)
  let i := V.subtype.comp S.subtype
  let j := e.toRingHom.comp (((residue V).comp S.subtype).codRestrict C (fun z => z.2))
  have le : (i.prod j).range ≤ G := by
    refine hG.2 (func_range i j ?_) (h.trans ?_)
    · intro z hz
      have : z = 0 := Subtype.ext (Subtype.ext hz)
      exact this ▸ Ideal.zero_mem _
    · rintro _ ⟨a, rfl⟩
      have e₁ : residue V (f a) = algebraMap (ResidueField A) (ResidueField V) (residue A a) :=
        (ResidueField.map_residue _ _).symm
      have ha : residue V (f a) ∈ C := by rw [e₁]; exact C.algebraMap_mem _
      refine ⟨⟨f a, ha⟩, Prod.ext rfl ?_⟩
      change e ⟨_, ha⟩ = g a
      rw [show (⟨_, ha⟩ : C) = algebraMap (ResidueField A) C (residue A a) from
        Subtype.ext e₁, e.commutes]
      rfl
  have hx : residue V x ∈ C := Algebra.subset_adjoin (Set.mem_singleton _)
  exact ⟨e ⟨_, hx⟩, le ⟨⟨x, hx⟩, rfl⟩, fun h =>
    (congrArg e (show (⟨_, hx⟩ : C) = 0 from Subtype.ext h)).trans (map_zero e)⟩

private lemma complete_local {G : Subring (K × L)} (hG : Maximal Func G)
    [IsLocalRing A] (f : A →+* K) (g : A →+* L) [IsLocalHom g]
    (h : G ≤ (f.prod g).range) (x : K) :
    (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have : IsLocalHom (f.codRestrict V hV) := hloc
  have aux := specializes_point hG V (f.codRestrict V hV) g h
  by_cases hx : x ∈ V
  · obtain ⟨y, hy, _⟩ := aux ⟨x, hx⟩
    exact .inl ⟨_, hy⟩
  · have hn : x⁻¹ ∈ V.nonunits :=
      V.mem_nonunits_iff_or.mpr (.inr (by simpa))
    obtain ⟨ha, hb⟩ := ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal.mp hn
    obtain ⟨y, hy, hy0⟩ := aux ⟨_, ha⟩
    obtain rfl := hy0 ((residue_eq_zero_iff _).mpr hb)
    exact .inr hy

private lemma complete_maximal {G : Subring (K × L)} (hG : Maximal Func G)
    (x : K) : (∃ y, (x, y) ∈ G) ∨ (x⁻¹, 0) ∈ G := by
  let f := (RingHom.fst K L).comp G.subtype
  let g := (RingHom.snd K L).comp G.subtype
  let P := RingHom.ker g
  have : P.IsPrime := RingHom.ker_isPrime g
  have hg : ∀ s : P.primeCompl, IsUnit (g s) :=
    fun s => isUnit_iff_ne_zero.mpr s.2
  have hf : ∀ s : P.primeCompl, IsUnit (f s) := by
    intro s
    refine isUnit_iff_ne_zero.mpr (fun e => s.2 (hG.1 (g s) ?_))
    rw [← e]; exact s.1.2
  let B := Localization.AtPrime P
  let g' : B →+* L := IsLocalization.lift hg
  have : IsLocalHom g' := by
    constructor
    intro b hb
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl b
    have hu : IsUnit (g a) := by
      rw [← IsLocalization.lift_eq (S := B) hg a, ← e, map_mul]
      exact hb.mul ((IsLocalization.map_units B s).map g')
    have hu' : IsUnit (algebraMap G B a) :=
      IsLocalization.map_units B (⟨a, hu.ne_zero⟩ : P.primeCompl)
    exact isUnit_of_mul_isUnit_left (e ▸ hu')
  refine complete_local hG (IsLocalization.lift hf) g' ?_ x
  intro a ha
  exact ⟨algebraMap G B ⟨a, ha⟩, Prod.ext (IsLocalization.lift_eq _ _) (IsLocalization.lift_eq _ _)⟩

/-- Specialize the subring of `K` given by `f`, according to any prescribed homomorphism
to an algebraically closed field. -/
theorem exists_maps (f : A →+* K) (g : A →+* L) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) := by
  obtain ⟨G, le, hm⟩ := exists_maximal _ (func_range f g h)
  refine ⟨⟨G, ?_, complete_maximal hm⟩, fun a => le ⟨_, rfl⟩⟩
  intro x y z hy hz
  refine sub_eq_zero.mp (hm.1 _ ?_)
  rw [← sub_self x]; exact G.sub_mem hy hz

theorem exists_maps_of_injective (f : A →+* K) (g : A →+* L) (hf : Function.Injective f) :
    ∃ p : Place K L, ∀ a, p.Maps (f a) (g a) :=
  exists_maps f g (by rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]; exact bot_le)

theorem exists_extension (f : K →+* M) :
    ∃ q : Place M L, q.comp (ofHom f) = p := by
  obtain ⟨q, h⟩ := exists_maps_of_injective (f.comp p.dom.subtype) p.toHom
    (f.injective.comp Subtype.val_injective)
  refine ⟨q, Eq.symm (ext ?_)⟩
  intro x y hy
  exact ⟨_, (ofHom_maps f).mpr rfl, hy.unique (p.maps_toHom ⟨x, hy.mem⟩) ▸ h ⟨x, hy.mem⟩⟩

end Place
end OAI.NumberTheory.Transcendence.RZ

end
end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Hensel
section

/-!
# Hensel lifting via tangent vectors

For a henselian local ring `R` we give a form of multivariate Hensel's lemma
(for square systems) where the equations are given functorially, and the
Jacobian hypothesis too is presented as a condition on solutions: a given
solution modulo the maximal ideal lifts provided it admits no nontrivial
tangent vector (tested at some field over the residue field). We also give a
specialization for places of algebraically closed fields.
-/

section

namespace OAI.NumberTheory.Transcendence

open scoped DualNumber

namespace Hensel

open MvPolynomial

lemma dual_taylor {R k I : Type*} [CommRing R] [CommRing k] [Fintype I] (f : R →+* k)
    (p : MvPolynomial I R) (x v : I → k) :
    eval₂Hom ((algebraMap k k[ε]).comp f) (fun i => (x i, v i)) p =
      (eval₂Hom f x p, ∑ i, eval₂Hom f x (pderiv i p) * v i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.eval₂Hom_C ((algebraMap k k[ε]).comp f) (fun i => (x i,v i)) a]; simp; rfl
  | add p q hp hq =>
    simp only [map_add,hp,hq,add_mul,Finset.sum_add_distrib]
    rfl
  | mul_X p i hp =>
    rw [map_mul, hp, MvPolynomial.eval₂Hom_X' ((algebraMap k k[ε]).comp f) (fun i => (x i,v i)) i]
    ext <;> simp [pderiv_X, Pi.single_apply, apply_ite, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
    · rfl
    · change eval₂ f x p * v i + (∑ j, eval₂ f x (pderiv j p) * v j) * x i = _
      rw [mul_comm _ (x i)]

universe u

/-- Lifting for a functorial square system via testing that a point has
no nonzero tangent vector. -/
theorem exists_lift_of_dual
    {R k I : Type u} [CommRing R] [HenselianLocalRing R] [Field k] [Finite I]
    {J : Type*} [Finite J] (card : Nat.card I = Nat.card J)
    (red : R →+* k) [IsLocalHom red]
    (sys : ∀ {S : Type u} [CommRing S], (R →+* S) → (I → S) → (J → S))
    (nat : ∀ {S T : Type u} [CommRing S] [CommRing T] (i : R →+* S)
      (f : S →+* T) (x : I → S) (j : J), f (sys i x j) = sys (f.comp i) (f ∘ x) j)
    (b : I → R)
    (hb : ∀ j, sys red (red ∘ b) j = 0)
    (tangent : ∀ y : I → k[ε], (∀ i, (y i).fst = red (b i)) →
      (∀ j, sys ((algebraMap k k[ε]).comp red) y j = 0) →
      ∀ i, (y i).snd = 0) :
    ∃ a : I → R, (∀ j, sys (.id _) a j = 0) ∧ ∀ i, red (a i) = red (b i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨e⟩ := Finite.card_eq.mp card
  let p (i : I) : MvPolynomial I R := sys C X (e i)
  have hp {S : Type u} [CommRing S] (f : R →+* S) (x : I → S) (i : I) :
      eval₂Hom f x (p i) = sys f x (e i) := by
    have hc : (eval₂Hom f x).comp C = f := by ext; simp
    have hx : eval₂Hom f x ∘ X = x := by ext; simp
    unfold p
    rw [nat, hc, hx]
  have hm (r : R) : r ∈ IsLocalRing.maximalIdeal R ↔ red r = 0 := by
    rw [← not_iff_not, IsLocalRing.notMem_maximalIdeal, ← isUnit_map_iff red, isUnit_iff_ne_zero]
  have hc : red.comp (eval b) = eval₂Hom red (red ∘ b) := by ext; simp; simp
  have hr (q : MvPolynomial I R) : red (eval b q) = eval₂Hom red (red ∘ b) q :=
    DFunLike.congr_fun hc q
  have hb' (i : I) : eval b (p i) ∈ IsLocalRing.maximalIdeal R := by rw [hm, hr, hp, hb]
  have hj : IsUnit (Matrix.of fun i j => eval b (pderiv j (p i))).det := by
    rw [← isUnit_map_iff red, red.map_det, isUnit_iff_ne_zero]
    intro h
    obtain ⟨v,hv,hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    refine hv (funext (tangent (fun i => ((red ∘ b) i, v i)) (fun _ => rfl) ?_))
    intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    erw [← hp, dual_taylor, hp, hb]
    simp only [← hr]
    exact Prod.ext rfl (congrFun hv' i)
  obtain ⟨a,ha,hred⟩ := exists_mv_root p b hb' hj
  simp only [hm,map_sub,sub_eq_zero] at hred
  refine ⟨a,fun j => ?_,hred⟩
  obtain ⟨i,rfl⟩ := e.surjective j
  rw [← hp]
  exact ha i

end Hensel

namespace RZ.Place

universe u

theorem henselian_dom {L k : Type*} [Field L] [Field k] [IsAlgClosed L] (p : Place L k) :
    HenselianLocalRing p.dom :=
  haveI : IsIntegrallyClosedIn p.dom L :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn L).mp inferInstance
  Deep.IsAIC.henselianLocalRing (.of_isIntegrallyClosedIn
    ((Deep.IsAIC.iff_isAlgClosed L).mpr inferInstance))

/-- Lift a natural square system over `k` with parameters and a solution
with zero tangent space. Any perturbation of the parameters over an
algebraically closed extension (specializing back via a place) admits a
corresponding perturbation of the solution. -/
theorem lift_of_dual
    {k L I : Type u} [Field k] [Field L] [IsAlgClosed L] [Finite I]
    (p : Place L k) (f : k →+* L) (hf : ∀ a, p.Maps (f a) a)
    {J : Type*} [Finite J] (card : Nat.card I = Nat.card J)
    {P : Type*}
    (sys : ∀ {S : Type u} [CommRing S], (k →+* S) → (P → S) → (I → S) → J → S)
    (nat : ∀ {S T : Type u} [CommRing S] [CommRing T] (i : k →+* S)
      (g : S →+* T) (s : P → S) (x : I → S) (j : J),
      g (sys i s x j) = sys (g.comp i) (g ∘ s) (g ∘ x) j)
    (s : P → k) (t : P → L) (h : ∀ i, p.Maps (t i) (s i))
    (x : I → k)
    (hx : ∀ j, sys (.id k) s x j = 0)
    (tangent : ∀ y : I → k[ε], (∀ i, (y i).fst = x i) →
      (∀ j, sys (algebraMap k k[ε]) (algebraMap k k[ε] ∘ s) y j = 0) →
      ∀ i, (y i).snd = 0) :
    ∃ a : I → L, (∀ j, sys f t a j = 0) ∧ ∀ i, p.Maps (a i) (x i) := by
  let ι : k →+* p.dom := f.codRestrict _ (fun a => (p.mem_dom).mpr ⟨_, hf a⟩)
  have hι (a) : p.toHom (ι a) = a := (p.maps_toHom _).unique (hf a)
  have hi : p.toHom.comp ι = .id _ := RingHom.ext hι
  let u (i : P) : p.dom := ⟨t i, (p.mem_dom).mpr ⟨_, h i⟩⟩
  have hu : p.toHom ∘ u = s := funext fun i => (p.maps_toHom (u i)).unique (h i)
  have hb : p.toHom ∘ (ι ∘ x) = x := funext fun _ => hι _
  have := p.henselian_dom
  obtain ⟨a,ha,ha'⟩ := Hensel.exists_lift_of_dual card p.toHom
    (fun g => sys (g.comp ι) (g ∘ u))
    (fun _ g y j => nat _ g _ y j)
    (ι ∘ x)
    (by rw [hi, hu, hb]; exact hx)
    (by
      intro y hy e
      rw [RingHom.comp_assoc, hi, RingHom.comp_id] at e
      apply tangent y (fun i => (hy i).trans (hι _))
      rw [← hu]
      exact e)
  refine ⟨p.dom.subtype ∘ a, fun j => (nat ι p.dom.subtype u a j).symm.trans ?_, fun i => ?_⟩
  · rw [show sys ι u a j = 0 from ha j, map_zero]
  · rw [← show p.toHom (a i) = _ from (ha' i).trans (hι _)]
    exact p.maps_toHom _

end RZ.Place

end OAI.NumberTheory.Transcendence

end
end

-- OAI.NumberTheory.Transcendence.Deep.RZ.Plane
namespace OAI.NumberTheory.Transcendence.RZ
namespace Place

variable {K L : Type*} [Field K] [Field L] {p : Place K L}

lemma Maps.of_zero {x : K} {y : L} (h : p.Maps x y) (hx : x = 0) : y = 0 :=
  h.unique (by rw [hx]; exact p.zero)

lemma maps_sum {ι : Type*} (s : Finset ι) {f : ι → K} {g : ι → L}
    (h : ∀ i ∈ s, p.Maps (f i) (g i)) :
    p.Maps (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Place
end OAI.NumberTheory.Transcendence.RZ
