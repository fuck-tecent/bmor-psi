import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PageRegularAverage
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ScheduledHistoryEmbedding
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPolynomialRelabel
import Mathlib.Data.List.FinRange
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingSeparatedAverages
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingOccurrenceRelabel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPairSquareLoss
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingAdaptiveSupport
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MatchedPriorCorrelation
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkLogContinuity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkBoxReassembly

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResidueCRT.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def bulkResidueModuli {I : Type*} (r : ℕ) (p : I → ℕ) : Unit ⊕ I → ℕ
  | .inl _ => r
  | .inr i => p i

def bulkResidueAssemble {I : Type*} (r : ℕ) (p : I → ℕ)
    (f : (ZMod r)ˣ) (g : ∀ i, (ZMod (p i))ˣ) :
    ∀ i, (ZMod (bulkResidueModuli r p i))ˣ
  | .inl _ => f
  | .inr i => g i


noncomputable def bulkResidueEquiv {I J : Type*} [Fintype I]
    (r : ℕ) (p : I → ℕ)
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j))) :
    (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) ≃
      (J → (ZMod r)ˣ) × (∀ i, J → (ZMod (p i))ˣ) where
  toFun x := (fun j => crtUnitEquiv (bulkResidueModuli r p) hc (x j) (.inl ()),
    fun i j => crtUnitEquiv (bulkResidueModuli r p) hc (x j) (.inr i))
  invFun z j := (crtUnitEquiv (bulkResidueModuli r p) hc).symm
    (bulkResidueAssemble r p (z.1 j) (fun i => z.2 i j))
  left_inv x := by
    funext j
    apply (crtUnitEquiv (bulkResidueModuli r p) hc).injective
    rw [MulEquiv.apply_symm_apply]
    funext i
    rcases i with u | i
    · cases u; rfl
    · rfl
  right_inv z := by
    apply Prod.ext
    · funext j
      exact congrFun ((crtUnitEquiv (bulkResidueModuli r p) hc).apply_symm_apply _) (.inl ())
    · funext i j
      exact congrFun ((crtUnitEquiv (bulkResidueModuli r p) hc).apply_symm_apply _) (.inr i)

theorem bulkResidueEquiv_frequency_modEq {I J : Type*} [Fintype I]
    (r : ℕ) [NeZero r] (p : I → ℕ)
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (x : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) (j : J) :
    Nat.ModEq r (x j).val.val ((bulkResidueEquiv r p hc x).1 j).val.val := by
  apply (ZMod.natCast_eq_natCast_iff _ _ r).mp
  simp only [ZMod.natCast_zmod_val]
  change ((x j).val.val : ZMod r) =
    ((show (ZMod r)ˣ from crtUnitEquiv (bulkResidueModuli r p) hc (x j) (.inl ())) : ZMod r)
  rw [crtUnitEquiv_apply]
  change ((x j).val.val : ZMod r) =
    (ZMod.castHom (Finset.dvd_prod_of_mem (bulkResidueModuli r p) (Finset.mem_univ (Sum.inl () : Unit ⊕ I)))
      (ZMod r)) (x j).val
  have h := congrArg
    (ZMod.castHom (Finset.dvd_prod_of_mem (bulkResidueModuli r p) (Finset.mem_univ (Sum.inl () : Unit ⊕ I)))
      (ZMod r)) (ZMod.natCast_zmod_val (x j).val)
  simpa only [map_natCast] using h


theorem bulkResidueEquiv_page {I J : Type*} [Fintype I]
    (r : ℕ) [NeZero r] (p : I → ℕ)
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (x : J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) (j : J) (y : ℝ) :
    pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val y =
      pageGiantWeight P Q r ((bulkResidueEquiv r p hc x).1 j).val.val y := by
  calc
    _ = pageGiantWeight P Q r (x j).val.val y := by simp only [pageGiantWeight, hpage]
    _ = _ := pageGiantWeight_modEq P Q r _ _ (bulkResidueEquiv_frequency_modEq r p hc x j) y


theorem bulk_residue_page_average {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (y : J → ℝ) (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ) :
    (Fintype.card (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) : ℂ)⁻¹ *
      (∑ x, (F (bulkResidueEquiv r p hc x).1 *
        ∏ j, pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val (y j)) *
        ∏ i, G i ((bulkResidueEquiv r p hc x).2 i)) =
      ((Fintype.card (J → (ZMod r)ˣ) : ℂ)⁻¹ *
        ∑ a, F a * ∏ j, pageGiantWeight P Q r (a j).val.val (y j)) *
      ∏ i, ((Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ b, G i b) := by
  simp_rw [bulkResidueEquiv_page r p hc P Q hpage]
  rw [uniform_equiv_product_average (bulkResidueEquiv (J := J) r p hc)
    (fun a => F a * ∏ j, pageGiantWeight P Q r (a j).val.val (y j))
    (fun b => ∏ i, G i (b i)), product_uniform_mean_complex]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkResiduePageBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def bulkFrequencyPageMean {J : Type*} [Fintype J]
    (P : PublishedProgressionInput) (Q r : ℕ) [NeZero r]
    (y : J → ℝ) (F : (J → (ZMod r)ˣ) → ℂ) : ℂ :=
  (Fintype.card (J → (ZMod r)ˣ) : ℂ)⁻¹ *
    ∑ a, F a * ∏ j, pageGiantWeight P Q r (a j).val.val (y j)

noncomputable def bulkSpectatorMean {J : Type*} [Fintype J]
    (p : ℕ) [NeZero p] (G : (J → (ZMod p)ˣ) → ℂ) : ℂ :=
  (Fintype.card (J → (ZMod p)ˣ) : ℂ)⁻¹ * ∑ b, G b

noncomputable def bulkResiduePageMean {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ) (y : J → ℝ)
    (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ) : ℂ :=
  (Fintype.card (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) : ℂ)⁻¹ *
    (∑ x, (F (bulkResidueEquiv r p hc x).1 *
      ∏ j, pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val (y j)) *
      ∏ i, G i ((bulkResidueEquiv r p hc x).2 i))

theorem bulk_residue_page_bound {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (y : J → ℝ) (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ)
    (δ : ℝ) (hlocal : ∀ i, ‖bulkSpectatorMean (p i) (G i)‖ ≤ δ) :
    ‖bulkResiduePageMean r p hc P Q y F G‖ ≤
      ‖bulkFrequencyPageMean P Q r y F‖ * δ ^ Fintype.card I := by
  have he : (Fintype.card (J → (ZMod (∏ i, bulkResidueModuli r p i))ˣ) : ℂ)⁻¹ *
      (∑ x, (F (bulkResidueEquiv r p hc x).1 *
        ∏ j, pageGiantWeight P Q (∏ i, bulkResidueModuli r p i) (x j).val.val (y j)) *
        ∏ i, G i ((bulkResidueEquiv r p hc x).2 i)) =
      bulkFrequencyPageMean P Q r y F * ∏ i, bulkSpectatorMean (p i) (G i) :=
    bulk_residue_page_average r p hc P Q hpage y F G
  have hs : ‖∏ i, bulkSpectatorMean (p i) (G i)‖ ≤ δ ^ Fintype.card I := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i : I, δ := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hlocal i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ]
  calc
    _ = ‖bulkFrequencyPageMean P Q r y F * ∏ i, bulkSpectatorMean (p i) (G i)‖ := congrArg norm he
    _ = ‖bulkFrequencyPageMean P Q r y F‖ * ‖∏ i, bulkSpectatorMean (p i) (G i)‖ := norm_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (norm_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSpectatorPageBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate


theorem normalized_bulk_spectator_mean_le {p : ℕ} [Fact p.Prime]
    (hp : 3 ≤ p) (n m : ℕ) (hm : 0 < m)
    (e : Equiv.Perm (TreeLeafIndex (n + 2) × Fin m))
    (hgood : 4 * Fintype.card (arrangementGraph m e).ConnectedComponent ≤
      3 * Fintype.card (TreeLeafIndex (n + 2)))
    (S : Finset (ZMod p)) (hlo : (1 / 3 : ℝ) ≤ residueDensity S)
    (hhi : residueDensity S ≤ 2 / 3) (hS : S.Nonempty) (hSp : S.card < p)
    (β ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hprincipal : 3 / Real.sqrt (p : ℝ) ≤ ε) (hβ : 2 * β ≤ ε)
    (hbias : ∀ (χ : MulChar (ZMod p) ℂ), χ ≠ 1 → ∀ a : ZMod p,
      ‖(S.card : ℂ)⁻¹ * ∑ x ∈ S, χ⁻¹ (-a - x)‖ ≤ β)
    (d₁ d₂ : SpectatorDiagram p (n + 2)) (cL cR : TreeLeafIndex n → Bool)
    (hconj : ∀ j, quartetBlockEquiv Bool n d₁.conjugations j =
      ((cL j, !(cL j)), (cR j, !(cR j))))
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : quartetTreeConstant n * (ε ^ 2 + Real.sqrt (3 / (p : ℝ))) ≤ δ ^ 2) :
    ‖(Fintype.card (TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ x : TreeLeafIndex (n + 2) × Fin m → (ZMod p)ˣ,
        d₁.bulkValue (normalizedResidueTransform S) x *
          conj (d₂.bulkValue (normalizedResidueTransform S) (x ∘ e.symm)))‖ ≤ δ := by
  apply (sq_le_sq₀ (norm_nonneg _) hδ).mp
  exact (normalized_spectator_bulk_comparison hp n m hm e hgood S hlo hhi hS hSp
    β ε hε hε1 hprincipal hβ hbias d₁ d₂ cL cR hconj).trans hnum

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSlotFieldBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem treeNaturalLift_iff_indexed {q : ℕ} (n : ℕ)
    (x : TreeLeafTuple ℕ n) (y : TreeLeafTuple (ZMod q)ˣ n) :
    TreeNaturalLift n x y ↔ ∀ j : TreeLeafIndex n,
      (treeLeafTupleEquiv ℕ n x j : ZMod q) = (treeLeafTupleEquiv (ZMod q)ˣ n y j : ZMod q) := by
  induction n with
  | zero =>
    constructor
    · intro h _; exact h
    · intro h; exact h ()
  | succ n ih =>
    constructor
    · rintro ⟨hL, hR⟩ (j | j)
      · exact (ih x.1 y.1).mp hL j
      · exact (ih x.2 y.2).mp hR j
    · intro h
      exact ⟨(ih x.1 y.1).mpr (fun j => h (.inl j)),
        (ih x.2 y.2).mpr (fun j => h (.inr j))⟩

theorem movingSlotValues_indexed {σ : Type*} (value : σ → ℕ) (n : ℕ)
    (s : TreeLeafTuple (List σ) n) (j : TreeLeafIndex n) :
    treeLeafTupleEquiv ℕ n (movingSlotValues value n s) j =
      MovingSlotReversal.naturalProduct value (treeLeafTupleEquiv (List σ) n s j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j with
    | inl j => exact ih s.1 j
    | inr j => exact ih s.2 j

noncomputable def bulkSlotLeaves {σ : Type*} (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → σ) : TreeLeafTuple (List σ) n :=
  (treeLeafTupleEquiv (List σ) n).symm (fun j => List.ofFn (fun i => slot (j, i)))

theorem bulkSlotLeaves_naturalLift {σ : Type*} {q : ℕ} (value : σ → ℕ)
    (n m : ℕ) (slot : TreeLeafIndex n × Fin m → σ)
    (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ)
    (hz : ∀ j, (value (slot j) : ZMod q) = (z j : ZMod q)) :
    TreeNaturalLift n (movingSlotValues value n (bulkSlotLeaves n m slot))
      ((treeLeafTupleEquiv (ZMod q)ˣ n).symm (bulkBlockProduct z)) := by
  rw [treeNaturalLift_iff_indexed]
  intro j
  rw [movingSlotValues_indexed]
  simp only [bulkSlotLeaves, Equiv.apply_symm_apply, MovingSlotReversal.naturalProduct,
    List.map_ofFn, List.prod_ofFn, Nat.cast_prod, bulkBlockProduct, Units.coe_prod]
  exact Finset.prod_congr rfl (fun i _ => hz (j, i))


theorem moving_field_pair_bulk_slots {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ side, movingGiantFrequencyUnits q n (t side))
    (hsmall : ∀ side, ((treeLeafProduct n (movingSlotValues value n (small side)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ side, ((samples side).values value).UnitsAt q)
    (D A B : Bool → (ZMod q)ˣ) :
    ∃ d : Bool → SpectatorDiagram q n,
      (∀ side, (d side).conjugations = transferConjugations n false) ∧
      ∀ (g : ZMod q → ℂ) (slot : TreeLeafIndex n × Fin m → σ)
        (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ),
        (∀ j, (value (slot j) : ZMod q) = (z j : ZMod q)) →
        movingModularSpectator value q g (D false)
          (buildMovingSlotData n (t false) (small false) (bulkSlotLeaves n m slot) (samples false))
          (A false) (B false) *
          conj (movingModularSpectator value q g (D true)
            (buildMovingSlotData n (t true) (small true) (bulkSlotLeaves n m (slot ∘ e.symm)) (samples true))
            (A true) (B true)) =
        (d false).bulkValue g z * conj ((d true).bulkValue g (z ∘ e.symm)) := by
  obtain ⟨d, hc, hd⟩ := moving_field_pair_diagrams value n t small samples hfreq hsmall hsamples D A B
  refine ⟨d, hc, ?_⟩
  intro g slot e z hz
  let bulk := fun b : Bool => if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot
  let Z := fun b : Bool => if b then (treeLeafTupleEquiv (ZMod q)ˣ n).symm (bulkBlockProduct (z ∘ e.symm))
    else (treeLeafTupleEquiv (ZMod q)ˣ n).symm (bulkBlockProduct z)
  have hlift (b : Bool) : TreeNaturalLift n (movingSlotValues value n (bulk b)) (Z b) := by
    cases b
    · exact bulkSlotLeaves_naturalLift value n m slot z hz
    · exact bulkSlotLeaves_naturalLift value n m (slot ∘ e.symm) (z ∘ e.symm) (fun j => hz (e.symm j))
  exact hd g bulk Z hlift

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/BulkSlotNodup.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem mem_flatten_bulkSlotLeaves {σ : Type*} (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → σ) (i : σ) :
    i ∈ flattenMovingSlots n (bulkSlotLeaves n m slot) ↔ ∃ j, slot j = i := by
  induction n with
  | zero =>
    change i ∈ List.ofFn (fun j => slot ((), j)) ↔ ∃ j, slot j = i
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨((), j), hj⟩
    · rintro ⟨⟨u, j⟩, hj⟩; cases u; exact ⟨j, hj⟩
  | succ n ih =>
    change i ∈ (flattenMovingSlots n (bulkSlotLeaves n m (fun j => slot (.inl j.1, j.2))) ++
      flattenMovingSlots n (bulkSlotLeaves n m (fun j => slot (.inr j.1, j.2)))) ↔ _
    rw [List.mem_append, ih, ih]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨(.inl j.1, j.2), hj⟩
      · exact ⟨(.inr j.1, j.2), hj⟩
    · rintro ⟨⟨j | j, k⟩, h⟩
      · exact Or.inl ⟨(j, k), h⟩
      · exact Or.inr ⟨(j, k), h⟩

theorem bulkSlotLeaves_nodup {σ : Type*} (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → σ) (hinj : Function.Injective slot) :
    (flattenMovingSlots n (bulkSlotLeaves n m slot)).Nodup := by
  induction n with
  | zero =>
    apply List.nodup_ofFn_ofInjective
    intro i j h
    exact congrArg Prod.snd (hinj h)
  | succ n ih =>
    change (flattenMovingSlots n (bulkSlotLeaves n m (fun j => slot (.inl j.1, j.2))) ++
      flattenMovingSlots n (bulkSlotLeaves n m (fun j => slot (.inr j.1, j.2)))).Nodup
    refine List.nodup_append.mpr ⟨ih _ ?_, ih _ ?_, ?_⟩
    · intro i j h
      have h' := hinj h
      have hi : i.1 = j.1 := Sum.inl.inj
        (congrArg (fun x : TreeLeafIndex (n + 1) × Fin m => x.1) h')
      have hj : i.2 = j.2 := congrArg (fun x : TreeLeafIndex (n + 1) × Fin m => x.2) h'
      exact Prod.ext hi hj
    · intro i j h
      have h' := hinj h
      have hi : i.1 = j.1 := Sum.inr.inj
        (congrArg (fun x : TreeLeafIndex (n + 1) × Fin m => x.1) h')
      have hj : i.2 = j.2 := congrArg (fun x : TreeLeafIndex (n + 1) × Fin m => x.2) h'
      exact Prod.ext hi hj
    · intro a ha b hb hab
      obtain ⟨j, hj⟩ := (mem_flatten_bulkSlotLeaves n m _ a).mp ha
      obtain ⟨k, hk⟩ := (mem_flatten_bulkSlotLeaves n m _ b).mp hb
      have h' := congrArg Prod.fst (hinj (hj.trans (hab.trans hk.symm)))
      cases h'

theorem buildMovingSlotData_root_bulk_nodup {σ : Type*} (n m : ℕ)
    (bulk : σ → Bool) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (hbulk : ∀ j, bulk (slot j) = true)
    (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, bulk i = false) :
    ((buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples).regularSlots.filter bulk).Nodup := by
  have hs : (flattenMovingSlots n small).filter bulk = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp [hsmall i hi]
  have hb : (flattenMovingSlots n (bulkSlotLeaves n m slot)).filter bulk =
      flattenMovingSlots n (bulkSlotLeaves n m slot) := by
    apply List.filter_eq_self.mpr
    intro i hi
    obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m slot i).mp hi
    exact hbulk j
  have hp := (buildMovingSlotData_regular_perm n t small (bulkSlotLeaves n m slot) samples).filter bulk
  rw [List.filter_append, hs, List.nil_append, hb] at hp
  exact hp.nodup_iff.mpr (bulkSlotLeaves_nodup n m slot slot.injective)

theorem buildMovingSlotData_bulk_nodup {σ : Type*} (n m : ℕ)
    (bulk : σ → Bool) (tier : σ → ℕ) (slot : (TreeLeafIndex n × Fin m) ↪ σ)
    (hbulk : ∀ j, bulk (slot j) = true) (htier : ∀ i, bulk i = true → n ≤ tier i)
    (t : FrequencyTree ℤ n) (small : TreeLeafTuple (List σ) n)
    (samples : MovingSampleSlots σ n)
    (hsmall : ∀ i ∈ flattenMovingSlots n small, bulk i = false)
    (hsmallTier : ∀ i ∈ flattenMovingSlots n small, n ≤ tier i)
    (hsamples : samples.Levels tier) :
    ∀ L ∈ (buildMovingSlotData n t small (bulkSlotLeaves n m slot) samples).regularLists,
      (L.filter bulk).Nodup := by
  have hlevels := buildMovingSlotData_levels tier n t small (bulkSlotLeaves n m slot) samples
    hsmallTier (fun i hi => by
      obtain ⟨j, rfl⟩ := (mem_flatten_bulkSlotLeaves n m slot i).mp hi
      exact htier _ (hbulk j)) hsamples
  apply MovingSlotData.regularLists_bulk_nodup bulk _
    (buildMovingSlotData_regular_coherent n t small (bulkSlotLeaves n m slot) samples)
  · intro i hi
    exact MovingSlotData.compensationAbsent_of_levels tier _ hlevels i (htier i hi)
  · exact buildMovingSlotData_root_bulk_nodup n m bulk slot hbulk t small samples hsmall

theorem bulk_value_injective {σ J : Type*} (value : σ → ℕ) (bulk : σ → Bool)
    (slot : J → σ) (hcover : ∀ i, bulk i = true → ∃ j, slot j = i)
    (hinj : Function.Injective (value ∘ slot)) :
    ∀ i j, bulk i = true → bulk j = true → value i = value j → i = j := by
  intro i j hi hj hv
  obtain ⟨a, rfl⟩ := hcover i hi
  obtain ⟨b, rfl⟩ := hcover j hj
  exact congrArg slot (hinj hv)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternFinite.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingPairRepresentative_map_nonempty {σ τ : Type*} (f : σ → τ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) (i : σ)
    (base : MovingPairRepresentativeOccurrences T i) :
    Nonempty (MovingPairRepresentativeOccurrences (fun b => (T b).map f) (f i)) := by
  let o := (T base.1).occurrences.get base.2.val
  have ho : o.map f ∈ ((T base.1).map f).occurrences := by
    rw [MovingSlotData.occurrences_map]
    exact List.mem_map.mpr ⟨o, List.get_mem _ _, rfl⟩
  have hi : f i ∈ (o.map f).current.compensationSlots :=
    List.mem_map.mpr ⟨i, base.2.property, rfl⟩
  obtain ⟨k, hk, hko⟩ := List.mem_iff_getElem.mp ho
  refine ⟨⟨base.1, ⟨⟨k, hk⟩, ?_⟩⟩⟩
  simpa only [List.get_eq_getElem, hko] using hi

def movingPatternFinData {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) : MovingSlotData (Fin (N + 1)) n :=
  (movingPatternSlotData n (t side) (small side) (bulk side) pattern side).map e.symm

theorem movingPatternFinData_levels {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (tierB : B → ℕ) (tierC : C → ℕ) (n : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, ∀ i ∈ flattenMovingSlots n (small b), n ≤ tierB i)
    (hbulk : ∀ b, ∀ i ∈ flattenMovingSlots n (bulk b), n ≤ tierB i)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2) (side : Bool) :
    (movingPatternFinData e n t small bulk pattern side).Levels ((Sum.elim tierB tierC) ∘ e) := by
  apply (MovingSlotData.levels_map e.symm (Sum.elim tierB tierC) ((Sum.elim tierB tierC) ∘ e)
    (fun i => by simp only [Function.comp_apply, Equiv.apply_symm_apply]) _).mpr
  exact movingPatternSlotData_levels tierB tierC n (t side) (small side) (bulk side) pattern (hsmall side) (hbulk side) htier side


noncomputable def movingPatternFinRepresentative {B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (n : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small bulk : Bool → TreeLeafTuple (List B) n) (pattern : Bool × MovingSampleIndex n → C)
    (rep : ∀ c, {i : Bool × MovingSampleIndex n // pattern i = c}) (c : C) :
    MovingPairRepresentativeOccurrences (movingPatternFinData e n t small bulk pattern)
      (e.symm (.inr c)) :=
  Classical.choice (movingPairRepresentative_map_nonempty e.symm _ (.inr c)
    (movingPatternRepresentative n t small bulk pattern rep c))


theorem movingPatternFin_unique {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hinj : Function.Injective prime)
    (x : Fin (N + 1) → A)
    (hclasses : Function.Injective (fun c => x (e.symm (.inr c))))
    (hcross : ∀ b c, prime (x (e.symm (.inl b))) ≠ prime (x (e.symm (.inr c))))
    (c : C) (i : Fin (N + 1)) (hi : prime (x i) = prime (x (e.symm (.inr c)))) :
    i = e.symm (.inr c) := by
  obtain ⟨j, rfl⟩ := e.symm.surjective i
  cases j with
  | inl b => exact False.elim (hcross b c hi)
  | inr d => exact congrArg (fun c => e.symm (.inr c)) (hclasses (hinj hi))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternActualLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

def movingPatternValueData {A B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A)
    (side : Bool) : MovingSlotData A n :=
  buildMovingSlotData n (t side)
    (treeLeafMap (List.map (fun b => x (e.symm (.inl b)))) n (small side))
    (treeLeafMap (List.map (fun b => x (e.symm (.inl b)))) n (bulk side))
    (movingPatternSamples A n (fun i => x (e.symm (.inr (pattern i)))) side)


theorem movingPatternActualBaseAverage {A B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (prime : A → ℕ) (hprime : ∀ a, (prime a).Prime)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (x : Fin (N + 1) → A) (c : C) :
    let p := prime (x (e.symm (.inr c)))
    let _ : Fact p.Prime := ⟨hprime _⟩
    (Fintype.card (ZMod p × (ZMod p)ˣ) : ℂ)⁻¹ *
      (∑ z : ZMod p × (ZMod p)ˣ,
        movingInternalBaseFactor prime (movingPatternValueData e n t small bulk pattern x) p z.1 z.2) =
      (movingSampledInternalProbability prime hprime
        (movingPatternFinData e n t small bulk pattern) x (e.symm (.inr c)) : ℂ) := by
  let p := prime (x (e.symm (.inr c)))
  let _ : Fact p.Prime := ⟨hprime _⟩
  let T := fun side => movingPatternSlotData n (t side) (small side) (bulk side) pattern side
  let eval : B ⊕ C → A :=
    Sum.elim (fun b => x (e.symm (.inl b))) (fun c => x (e.symm (.inr c)))
  have he : (fun side => (T side).map eval) = movingPatternValueData e n t small bulk pattern x := by
    funext side
    exact movingPatternSlotData_evaluate _ _ n (t side) (small side) (bulk side) pattern side
  have hv : prime ∘ eval = (fun i => prime (x i)) ∘ e.symm := by
    funext i
    cases i <;> rfl
  dsimp only
  rw [movingInternalBaseFactor_average]
  have ha := movingInternalBaseProbability_map eval prime T p
  have hf := movingInternalBaseProbability_map e.symm (fun i => prime (x i)) T p
  rw [hv, he] at ha
  exact congrArg (fun y : ℝ => (y : ℂ)) (ha.trans hf.symm)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelAdaptiveSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def frequencyModelHistory {σ : Type*} (value : σ → ℕ)
    (R : ℕ) (n : ℕ) (t : FrequencyTree ℤ n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (z : TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n)
    (hz : treeIntegerResidues (R ^ (n - 1 + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) z) :
    SampledPivotHistory n (R ^ (n - 1 + 2)) where
  bulk := treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)
  residue := z
  pivots := frequencyModelPivots value R n (buildMovingSlotData n t small bulk a) x y
  compatible := hz

theorem frequencyModelHistory_valid {σ : Type*} (value : σ → ℕ)
    (R : ℕ) (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ)) (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (z : TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n)
    (hz : treeIntegerResidues (R ^ (n - 1 + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) z)
    (hg : movingFrequencyGate value R
      (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a) x y) :
    (frequencyModelHistory value R n (frequencyTreeMap Subtype.val n t) small bulk a x y z hz).modularValid
      (frequencyModelAncestorScheme value S n t small a x y) R (n - 1)
      (movingSampleCompensation value n small a) := by
  constructor
  · exact frequencyModel_modularEquations value R S n t small bulk a x y hsmall hg
  · intro j
    exact frequencyModel_coefficient_units value R S n t small bulk a x y hsmall hR hg j

noncomputable def frequencyModelAdaptiveData {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree S n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ) :
    (ZMod (R ^ (n - 1 + 2)))ˣ → List (ZMod (R ^ (n - 1 + 2)))ˣ →
      Option (ArithmeticSplitData (R ^ (n - 1 + 2))) :=
  modularAdaptiveData n R (n - 1)
    (frequencyModelAncestorScheme value S n t small a x y)
    (movingSampleCompensation value n small a)
    (fun i => hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt))
    hR

theorem frequencyModelAdaptiveData_frequencies {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree S n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (total : (ZMod (R ^ (n - 1 + 2)))ˣ) (past : List (ZMod (R ^ (n - 1 + 2)))ˣ)
    (d : ArithmeticSplitData (R ^ (n - 1 + 2)))
    (hd : frequencyModelAdaptiveData value S n R t hS hR small a x y total past = some d) :
    d.hasFrequencies (singleTreeNodeFrequencies S n t past.length) := by
  by_cases hj : past.length < 2 ^ n - 1
  · exact modularAdaptiveData_frequencies n R (n - 1)
      (frequencyModelAncestorScheme value S n t small a x y)
      (movingSampleCompensation value n small a) _ _ total past hj d hd
  · simp only [frequencyModelAdaptiveData, modularAdaptiveData, hj, dite_false] at hd
    cases hd


theorem frequencyModelAdaptiveData_support {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree S n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (small bulk : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ))
    (z : TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n)
    (hz : treeIntegerResidues (R ^ (n - 1 + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) z)
    (hg : movingFrequencyGate value R
      (buildMovingSlotData n (frequencyTreeMap Subtype.val n t) small bulk a) x y) :
    singleArithmeticLeafSupport n
      (frequencyModelAdaptiveData value S n R t hS hR small a x y) z = 1 := by
  apply modularAdaptiveData_actual_support n R (n - 1)
    (frequencyModelAncestorScheme value S n t small a x y)
    (movingSampleCompensation value n small a)
    (fun i => movingFrameConstants_compensation_coprime value R hsmall n small a
      (preorderNodePath n i))
    (fun i => Nat.le_pred_of_lt (preorderNodePath_length n i))
    (fun i => hS _ (singleTreeNodeFrequencies_root_mem S n t i.val i.isLt))
    hR
    (frequencyModelHistory value R n (frequencyTreeMap Subtype.val n t) small bulk a x y z hz)
  exact frequencyModelHistory_valid value R S n t small bulk a x y hsmall hR z hz hg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelPairSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def frequencyModelPairData {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n) (x y : ℤ)
    (total : (ZMod (R ^ (n - 1 + 2)))ˣ) (past : List (ZMod (R ^ (n - 1 + 2)))ˣ) :
    Option (ArithmeticSplitData (R ^ (n - 1 + 2)) × ArithmeticSplitData (R ^ (n - 1 + 2))) :=
  pairArithmeticData
    (frequencyModelAdaptiveData value S n R (frequencyPairProjection S n false t)
      hS (hR false) (small false) (a false) x y total past)
    (frequencyModelAdaptiveData value S n R (frequencyPairProjection S n true t)
      hS (hR true) (small true) (a true) x y total past)

theorem frequencyModelPairData_frequencies {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n) (x y : ℤ)
    (total : (ZMod (R ^ (n - 1 + 2)))ˣ) (past : List (ZMod (R ^ (n - 1 + 2)))ˣ)
    (d e : ArithmeticSplitData (R ^ (n - 1 + 2)))
    (hde : frequencyModelPairData value S n R t hS hR small a x y total past = some (d, e)) :
    d.hasFrequencies (treeNodeFrequencies S n t past.length).1 ∧
      e.hasFrequencies (treeNodeFrequencies S n t past.length).2 := by
  let A := fun b => frequencyModelAdaptiveData value S n R (frequencyPairProjection S n b t)
    hS (hR b) (small b) (a b) x y total past
  change pairArithmeticData (A false) (A true) = some (d, e) at hde
  cases hd : A false with
  | none => simp [pairArithmeticData, hd] at hde
  | some d' =>
    cases he : A true with
    | none => simp [pairArithmeticData, he] at hde
    | some e' =>
      have h : d' = d ∧ e' = e := by
        simpa only [pairArithmeticData, hd, he, Option.some.injEq, Prod.mk.injEq] using hde
      rcases h with ⟨rfl, rfl⟩
      have hL := frequencyModelAdaptiveData_frequencies value S n R
        (frequencyPairProjection S n false t) hS (hR false) (small false) (a false) x y total past d' hd
      have hR' := frequencyModelAdaptiveData_frequencies value S n R
        (frequencyPairProjection S n true t) hS (hR true) (small true) (a true) x y total past e' he
      simpa only [treeNodeFrequencies_projection, Bool.false_eq_true, ite_false, ite_true]
        using And.intro hL hR'


theorem frequencyModelPairData_support {σ : Type*} (value : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) [NeZero (R ^ (n - 1 + 2))] (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (small : Bool → TreeLeafTuple (List σ) n) (bulk : TreeLeafTuple (List σ) n)
    (a : Bool → MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ i, IsCoprime (value i : ℤ) (R : ℤ))
    (z : TreeLeafTuple (ZMod (R ^ (n - 1 + 2)))ˣ n)
    (hz : treeIntegerResidues (R ^ (n - 1 + 2)) n
      (treeLeafMap (fun q : ℕ => (q : ℤ)) n (movingSlotValues value n bulk)) z)
    (hg : ∀ b, movingFrequencyGate value R
      (buildMovingSlotData n
        (frequencyTreeMap Subtype.val n (frequencyPairProjection S n b t))
        (small b) bulk (a b)) x y) :
    arithmeticLeafSupport n (frequencyModelPairData value S n R t hS hR small a x y) z = 1 := by
  change arithmeticLeafSupport n (fun total past => pairArithmeticData
    (frequencyModelAdaptiveData value S n R (frequencyPairProjection S n false t)
      hS (hR false) (small false) (a false) x y total past)
    (frequencyModelAdaptiveData value S n R (frequencyPairProjection S n true t)
      hS (hR true) (small true) (a true) x y total past)) z = 1
  rw [arithmeticLeafSupport_pair,
    frequencyModelAdaptiveData_support value S n R (frequencyPairProjection S n false t)
      hS (hR false) (small false) bulk (a false) x y hsmall z hz (hg false),
    frequencyModelAdaptiveData_support value S n R (frequencyPairProjection S n true t)
      hS (hR true) (small true) bulk (a true) x y hsmall z hz (hg true), one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrequencyModelFrozen.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingFrameConstants_congr {σ : Type*} (v w : σ → ℕ) (n : ℕ)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (hsmall : movingSlotValues v n small = movingSlotValues w n small)
    (ha : a.values v = a.values w) (path : List Bool) :
    movingFrameConstants v n small a path = movingFrameConstants w n small a path := by
  induction a generalizing path with
  | leaf => rfl
  | @node n a l r ihL ihR =>
    have hsL := congrArg Prod.fst hsmall
    have hsR := congrArg Prod.snd hsmall
    dsimp only [movingSlotValues] at hsL hsR
    have hc : movingCompensationValues v n a = movingCompensationValues w n a := by
      injection ha
    have hl : l.values v = l.values w := by injection ha
    have hr : r.values v = r.values w := by injection ha
    have hu : movingSlotValues v n (movingCompensationSlots n a) =
        movingSlotValues w n (movingCompensationSlots n a) := by
      rw [movingCompensationValues_product, movingCompensationValues_product, hc]
    cases path with
    | nil =>
      simp only [movingFrameConstants, movingSlotValues_flatten, hsL, hsR, hu]
    | cons b path =>
      have hleft : movingSlotValues v n (appendMovingSlotLeaves n (movingCompensationSlots n a) small.1) =
          movingSlotValues w n (appendMovingSlotLeaves n (movingCompensationSlots n a) small.1) := by
        rw [movingSlotValues_append, movingSlotValues_append, hu, hsL]
      have hright : movingSlotValues v n (appendMovingSlotLeaves n (movingCompensationSlots n a) small.2) =
          movingSlotValues w n (appendMovingSlotLeaves n (movingCompensationSlots n a) small.2) := by
        rw [movingSlotValues_append, movingSlotValues_append, hu, hsR]
      cases b
      · exact ihL _ hleft hl path
      · exact ihR _ hright hr path

theorem frequencyModelAncestorScheme_congr {σ : Type*} (v w : σ → ℕ)
    (S : Finset ℤ) (n : ℕ) (t : FrequencyTree S n)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : movingSlotValues v n small = movingSlotValues w n small)
    (ha : a.values v = a.values w) :
    frequencyModelAncestorScheme v S n t small a x y =
      frequencyModelAncestorScheme w S n t small a x y := by
  unfold frequencyModelAncestorScheme
  congr 1
  · funext path
    rw [movingFrameConstants_congr v w n small a hsmall ha path]
  · funext path
    rw [movingFrameConstants_congr v w n small a hsmall ha path]

theorem movingSampleCompensation_congr {σ : Type*} (v w : σ → ℕ) (n : ℕ)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n)
    (hsmall : movingSlotValues v n small = movingSlotValues w n small)
    (ha : a.values v = a.values w) :
    movingSampleCompensation v n small a = movingSampleCompensation w n small a := by
  funext j
  unfold movingSampleCompensation
  rw [movingFrameConstants_congr v w n small a hsmall ha]

theorem frequencyModelAdaptiveData_congr {σ : Type*} (v w : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree S n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ j : Fin (2 ^ n - 1), (singleTreeNodeFrequencies S n t j.val).root.natAbs ∣ R)
    (small : TreeLeafTuple (List σ) n) (a : MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : movingSlotValues v n small = movingSlotValues w n small)
    (ha : a.values v = a.values w) :
    frequencyModelAdaptiveData v S n R t hS hR small a x y =
      frequencyModelAdaptiveData w S n R t hS hR small a x y := by
  unfold frequencyModelAdaptiveData
  have aux {D E : PivotDependencyScheme (2 ^ n - 1)}
      {U V : Fin (2 ^ n - 1) → ℤ} (he : D = E) (hu : U = V)
      (hsD : ∀ i, (D.frequencies i).root ≠ 0) (hsE : ∀ i, (E.frequencies i).root ≠ 0)
      (hrD : ∀ i, (D.frequencies i).root.natAbs ∣ R)
      (hrE : ∀ i, (E.frequencies i).root.natAbs ∣ R) :
      modularAdaptiveData n R (n - 1) D U hsD hrD =
        modularAdaptiveData n R (n - 1) E V hsE hrE := by
    subst E
    subst V
    rfl
  exact aux (frequencyModelAncestorScheme_congr v w S n t small a x y hsmall ha)
    (movingSampleCompensation_congr v w n small a hsmall ha) _ _ _ _

theorem frequencyModelPairData_congr {σ : Type*} (v w : σ → ℕ)
    (S : Finset ℤ) (n R : ℕ) (t : FrequencyTree (S × S) n)
    (hS : ∀ s ∈ S, s ≠ 0) (hR : ∀ b (j : Fin (2 ^ n - 1)),
    (singleTreeNodeFrequencies S n (frequencyPairProjection S n b t) j.val).root.natAbs ∣ R)
    (small : Bool → TreeLeafTuple (List σ) n) (a : Bool → MovingSampleSlots σ n) (x y : ℤ)
    (hsmall : ∀ b, movingSlotValues v n (small b) = movingSlotValues w n (small b))
    (ha : ∀ b, (a b).values v = (a b).values w) :
    frequencyModelPairData v S n R t hS hR small a x y =
      frequencyModelPairData w S n R t hS hR small a x y := by
  funext total past
  unfold frequencyModelPairData
  rw [frequencyModelAdaptiveData_congr v w S n R _ hS (hR false) (small false) (a false) x y
      (hsmall false) (ha false),
    frequencyModelAdaptiveData_congr v w S n R _ hS (hR true) (small true) (a true) x y
      (hsmall true) (ha true)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/FrozenSpectatorDiagram.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

theorem buildMovingSlotData_frozen_field_diagram {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n : ℕ) (t : FrequencyTree ℤ n)
    (small : TreeLeafTuple (List σ) n) (samples : MovingSampleSlots σ n)
    (hfreq : movingGiantFrequencyUnits q n t)
    (hsmall : ((treeLeafProduct n (movingSlotValues base n small) : ℕ) : ZMod q) ≠ 0)
    (hsamples : (samples.values base).UnitsAt q) :
    ∃ (U : (ZMod q)ˣ) (R : RationalTreeData (ZMod q)ˣ n U),
      ∀ (value : σ → ℕ), movingSlotValues value n small = movingSlotValues base n small →
      samples.values value = samples.values base →
      ∀ (g : ZMod q → ℂ) (D A B : (ZMod q)ˣ)
        (bulk : TreeLeafTuple (List σ) n) (z : TreeLeafTuple (ZMod q)ˣ n),
      TreeNaturalLift n (movingSlotValues value n bulk) z →
      movingModularSpectator value q g D (buildMovingSlotData n t small bulk samples) A B =
        rationalTreeAmplitude g D R A B (transferConjugations n false) z := by
  let T := buildMovingGiantTree n t (movingSlotValues base n small) (samples.values base)
  have hT : T.UnitsAt q := buildMovingGiantTree_units t _ _ hfreq hsmall hsamples
  obtain ⟨U, R, _, _, hR⟩ := T.exists_field_diagram hT
  refine ⟨U, R, ?_⟩
  intro value hv hs g D A B bulk z hz
  rw [buildMovingSlotData_modular_spectator value g D n t small bulk samples A B z hz,
    hv, hs]
  exact hR g D A B z false


theorem moving_field_pair_frozen_diagrams {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ b, movingGiantFrequencyUnits q n (t b))
    (hsmall : ∀ b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ b, ((samples b).values base).UnitsAt q)
    (D A B : Bool → (ZMod q)ˣ) :
    ∃ d : Bool → SpectatorDiagram q n,
      (∀ b, (d b).conjugations = transferConjugations n false) ∧
      ∀ (value : σ → ℕ),
        (∀ b, movingSlotValues value n (small b) = movingSlotValues base n (small b)) →
        (∀ b, (samples b).values value = (samples b).values base) →
      ∀ (g : ZMod q → ℂ) (bulk : Bool → TreeLeafTuple (List σ) n)
        (z : Bool → TreeLeafTuple (ZMod q)ˣ n),
        (∀ b, TreeNaturalLift n (movingSlotValues value n (bulk b)) (z b)) →
        movingModularSpectator value q g (D false)
          (buildMovingSlotData n (t false) (small false) (bulk false) (samples false)) (A false) (B false) *
          conj (movingModularSpectator value q g (D true)
            (buildMovingSlotData n (t true) (small true) (bulk true) (samples true)) (A true) (B true)) =
          (d false).value g (z false) * conj ((d true).value g (z true)) := by
  have h b := buildMovingSlotData_frozen_field_diagram base n (t b) (small b) (samples b)
    (hfreq b) (hsmall b) (hsamples b)
  choose U R hR using h
  let d (b : Bool) : SpectatorDiagram q n :=
    ⟨D b, U b, R b, A b, B b, transferConjugations n false⟩
  refine ⟨d, fun _ => rfl, ?_⟩
  intro value hv hs g bulk z hz
  rw [hR false value (hv false) (hs false) g (D false) (A false) (B false) (bulk false) (z false) (hz false),
    hR true value (hv true) (hs true) g (D true) (A true) (B true) (bulk true) (z true) (hz true)]
  rfl

theorem moving_field_pair_frozen_bulk_slots {σ : Type*} {q : ℕ} [Fact q.Prime]
    (base : σ → ℕ) (n m : ℕ) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List σ) n) (samples : Bool → MovingSampleSlots σ n)
    (hfreq : ∀ b, movingGiantFrequencyUnits q n (t b))
    (hsmall : ∀ b, ((treeLeafProduct n (movingSlotValues base n (small b)) : ℕ) : ZMod q) ≠ 0)
    (hsamples : ∀ b, ((samples b).values base).UnitsAt q)
    (D A B : Bool → (ZMod q)ˣ) :
    ∃ d : Bool → SpectatorDiagram q n,
      (∀ b, (d b).conjugations = transferConjugations n false) ∧
      ∀ (value : σ → ℕ),
        (∀ b, movingSlotValues value n (small b) = movingSlotValues base n (small b)) →
        (∀ b, (samples b).values value = (samples b).values base) →
      ∀ (g : ZMod q → ℂ) (slot : TreeLeafIndex n × Fin m → σ)
        (e : Equiv.Perm (TreeLeafIndex n × Fin m)) (z : TreeLeafIndex n × Fin m → (ZMod q)ˣ),
        (∀ j, (value (slot j) : ZMod q) = (z j : ZMod q)) →
        movingModularSpectator value q g (D false)
          (buildMovingSlotData n (t false) (small false) (bulkSlotLeaves n m slot) (samples false))
          (A false) (B false) *
          conj (movingModularSpectator value q g (D true)
            (buildMovingSlotData n (t true) (small true)
              (bulkSlotLeaves n m (slot ∘ e.symm)) (samples true)) (A true) (B true)) =
          (d false).bulkValue g z * conj ((d true).bulkValue g (z ∘ e.symm)) := by
  obtain ⟨d, hd, he⟩ := moving_field_pair_frozen_diagrams base n t small samples
    hfreq hsmall hsamples D A B
  refine ⟨d, hd, ?_⟩
  intro value hv hs g slot e z hz
  let bulk := fun b : Bool => if b then bulkSlotLeaves n m (slot ∘ e.symm) else bulkSlotLeaves n m slot
  let Z := fun b : Bool => if b then
    (treeLeafTupleEquiv (ZMod q)ˣ n).symm (bulkBlockProduct (z ∘ e.symm)) else
    (treeLeafTupleEquiv (ZMod q)ˣ n).symm (bulkBlockProduct z)
  have hlift (b : Bool) : TreeNaturalLift n (movingSlotValues value n (bulk b)) (Z b) := by
    cases b
    · exact bulkSlotLeaves_naturalLift value n m slot z hz
    · exact bulkSlotLeaves_naturalLift value n m (slot ∘ e.symm) (z ∘ e.symm) (fun j => hz (e.symm j))
  exact he value hv hs g bulk Z hlift

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingFieldUnitAverage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem movingModularSpectator_zero {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (hg : g 0 = 0) (D : (ZMod q)ˣ)
    {n : ℕ} (T : MovingSlotData σ n) (x y : ZMod q) (hzero : x = 0 ∨ y = 0) :
    movingModularSpectator value q g D T x y = 0 := by
  induction T generalizing x y with
  | leaf s regular =>
    rcases hzero with h | h <;>
      simp only [movingModularSpectator, h, zero_mul, mul_zero, div_zero, hg]
  | node s CL CR U left right ihL ihR =>
    simp only [movingModularSpectator]
    split_ifs
    · rfl
    · rcases hzero with h | h
      · rw [ihL _ _ (Or.inr h), zero_mul]
      · rw [ihR _ _ (Or.inr h), star_zero, mul_zero]

theorem movingSpectatorHaarAverage_eq_units {σ : Type*} {q : ℕ} [Fact q.Prime]
    (value : σ → ℕ) (g : ZMod q → ℂ) (hg : g 0 = 0) (D : Bool → (ZMod q)ˣ)
    {n : ℕ} (T : Bool → MovingSlotData σ n) :
    movingSpectatorHaarAverage value q g D T =
      ((Fintype.card (ZMod q)ˣ : ℂ) / (q : ℂ)) *
        ((Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ) : ℂ)⁻¹ *
          ∑ z : (ZMod q)ˣ × (ZMod q)ˣ, movingSpectatorPairFactor value q g D T z.1 z.2) := by
  have hz (y : (ZMod q)ˣ) : movingSpectatorPairFactor value q g D T 0 y = 0 := by
    rw [movingSpectatorPairFactor, movingModularSpectator_zero value g hg (D false) (T false)
      0 y (Or.inl rfl), zero_mul]
  have hs : (∑ z : ZMod q × (ZMod q)ˣ, movingSpectatorPairFactor value q g D T z.1 z.2) =
      ∑ z : (ZMod q)ˣ × (ZMod q)ˣ, movingSpectatorPairFactor value q g D T z.1 z.2 := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun x y : (ZMod q)ˣ =>
      movingSpectatorPairFactor value q g D T x y)]
    apply Finset.sum_congr rfl
    intro y _
    exact (sum_units_eq_sum_of_zero (fun x => movingSpectatorPairFactor value q g D T x y) (hz y)).symm
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hu : (Fintype.card (ZMod q)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (ZMod q)ˣ ≠ 0)
  simp only [movingSpectatorHaarAverage, hs, Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkData.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem bulkSlotLeaves_map {A B : Type*} (f : A → B) (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → A) :
    treeLeafMap (List.map f) n (bulkSlotLeaves n m slot) =
      bulkSlotLeaves n m (f ∘ slot) := by
  apply (treeLeafTupleEquiv (List B) n).injective
  funext j
  rw [treeLeafTupleEquiv_map]
  simp only [bulkSlotLeaves, Equiv.apply_symm_apply, List.map_ofFn, Function.comp_def]

def movingPatternBulkEmbedding {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    {n m : ℕ} (slot : (TreeLeafIndex n × Fin m) ↪ B) :
    (TreeLeafIndex n × Fin m) ↪ Fin (N + 1) where
  toFun j := e.symm (.inl (slot j))
  inj' := fun _ _ h => slot.injective (Sum.inl.inj (e.symm.injective h))

def movingPatternFiniteSmall {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (small : TreeLeafTuple (List B) n) : TreeLeafTuple (List (Fin (N + 1))) n :=
  treeLeafMap (List.map (fun b => e.symm (.inl b))) n small

def movingPatternFiniteSamples {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    MovingSampleSlots (Fin (N + 1)) n :=
  movingPatternSamples (Fin (N + 1)) n ((fun c => e.symm (.inr c)) ∘ pattern) side

theorem movingPatternFinData_build {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n : ℕ) (t : Bool → FrequencyTree ℤ n) (small bulk : Bool → TreeLeafTuple (List B) n)
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    movingPatternFinData e n t small bulk pattern side =
      buildMovingSlotData n (t side) (movingPatternFiniteSmall e n (small side))
        (movingPatternFiniteSmall e n (bulk side))
        (movingPatternFiniteSamples e n pattern side) := by
  unfold movingPatternFinData movingPatternSlotData
  rw [buildMovingSlotData_map, treeLeafMap_list_comp, treeLeafMap_list_comp,
    movingPatternSamples_map]
  rfl

noncomputable def movingPatternBulkLeaves {B : Type*} (n m : ℕ)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m)) (side : Bool) :
    TreeLeafTuple (List B) n :=
  if side then bulkSlotLeaves n m (slot ∘ perm.symm) else bulkSlotLeaves n m slot

noncomputable def movingPatternFinBulkData {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n m : ℕ) (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    MovingSlotData (Fin (N + 1)) n :=
  movingPatternFinData e n t small (movingPatternBulkLeaves n m slot perm) pattern side

theorem movingPatternFinBulkData_build {B C : Type*} {N : ℕ} (e : Fin (N + 1) ≃ B ⊕ C)
    (n m : ℕ) (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (side : Bool) :
    movingPatternFinBulkData e n m t small slot perm pattern side =
      buildMovingSlotData n (t side) (movingPatternFiniteSmall e n (small side))
        (if side then bulkSlotLeaves n m (movingPatternBulkEmbedding e slot ∘ perm.symm)
          else bulkSlotLeaves n m (movingPatternBulkEmbedding e slot))
        (movingPatternFiniteSamples e n pattern side) := by
  rw [movingPatternFinBulkData, movingPatternFinData_build]
  cases side <;>
    simp only [movingPatternFiniteSmall, movingPatternBulkLeaves, Bool.false_eq_true,
      ite_false, ite_true, bulkSlotLeaves_map]
  <;> rfl

theorem movingPatternFiniteSamples_levels {B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (n : ℕ) (pattern : Bool × MovingSampleIndex n → C)
    (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2) (side : Bool) :
    (movingPatternFiniteSamples e n pattern side).Levels ((Sum.elim tierB tierC) ∘ e) := by
  apply movingSampleCoordinates_levels
  intro i
  simpa only [Function.comp_apply, Equiv.apply_symm_apply, Sum.elim_inr] using htier (side, i)

theorem movingPatternFinBulkData_levels {B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (n m : ℕ) (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (side : Bool) :
    (movingPatternFinBulkData e n m t small slot perm pattern side).Levels
      ((Sum.elim tierB tierC) ∘ e) :=
  movingPatternFinData_levels e tierB tierC n t small _ pattern
    (fun _ i _ => hB i) (fun _ i _ => hB i) htier side

theorem movingPatternFinBulkData_compensationAbsent {B C : Type*} {N : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (n m : ℕ) (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (side : Bool) (j : TreeLeafIndex n × Fin m) :
    (movingPatternFinBulkData e n m t small slot perm pattern side).CompensationAbsent
      (movingPatternBulkEmbedding e slot j) := by
  apply MovingSlotData.compensationAbsent_of_levels ((Sum.elim tierB tierC) ∘ e) _
    (movingPatternFinBulkData_levels e tierB tierC n m t small slot perm pattern hB htier side)
  change n ≤ Sum.elim tierB tierC (e (e.symm (.inl (slot j))))
  simpa only [Equiv.apply_symm_apply, Sum.elim_inl] using hB (slot j)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkBudgets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

theorem movingLeafLengthLE_map {A B : Type*} (f : A → B) (n : ℕ)
    (x : TreeLeafTuple (List A) n) (r : ℕ) (hx : MovingLeafLengthLE n x r) :
    MovingLeafLengthLE n (treeLeafMap (List.map f) n x) r := by
  induction n with
  | zero => simpa only [MovingLeafLengthLE, treeLeafMap, List.length_map] using hx
  | succ n ih => exact ⟨ih x.1 hx.1, ih x.2 hx.2⟩

theorem bulkSlotLeaves_length {A : Type*} (n m : ℕ)
    (slot : TreeLeafIndex n × Fin m → A) :
    MovingLeafLengthLE n (bulkSlotLeaves n m slot) m := by
  induction n with
  | zero => simp [bulkSlotLeaves, MovingLeafLengthLE, treeLeafTupleEquiv]
  | succ n ih =>
    change MovingLeafLengthLE n
      (bulkSlotLeaves n m (fun j => slot (.inl j.1, j.2))) m ∧
      MovingLeafLengthLE n (bulkSlotLeaves n m (fun j => slot (.inr j.1, j.2))) m
    exact ⟨ih _, ih _⟩

theorem movingPatternFinBulkData_size {B C : Type*} {N n m r : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r) (b : Bool) :
    (movingPatternFinBulkData e n m t small slot perm pattern b).SizeLE
      (2 ^ n * (r + m + 4 * n + 4)) := by
  rw [movingPatternFinBulkData_build]
  apply buildMovingSlotData_size n (t b) _ _ _ r m
    (movingLeafLengthLE_map _ n (small b) r (hsmall b))
  cases b <;> exact bulkSlotLeaves_length n m _

theorem movingPatternFinBulkData_regular_length {B C : Type*} {N n m r : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r) (b : Bool) :
    (movingPatternFinBulkData e n m t small slot perm pattern b).RegularLengthLE
      (2 ^ n * (r + m + 4 * n)) := by
  rw [movingPatternFinBulkData_build]
  apply buildMovingSlotData_regular_length n (t b) _ _ _ r m
    (movingLeafLengthLE_map _ n (small b) r (hsmall b))
  cases b <;> exact bulkSlotLeaves_length n m _

theorem movingPatternFinBulkData_follows {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (b : Bool) :
    (movingPatternFinBulkData e n m t small slot perm pattern b).Follows (t b) := by
  rw [movingPatternFinBulkData_build]
  exact buildMovingSlotData_follows _ _ _ _ _

theorem MovingSlotData.Follows.frequencies_iff {A : Type*} {n : ℕ}
    {T : MovingSlotData A n} {t : FrequencyTree ℤ n} (h : T.Follows t) (P : ℤ → Prop) :
    T.Frequencies P ↔ ∀ s ∈ allFrequencyList n t, P s := by
  induction T with
  | leaf s L =>
    change s = t at h
    subst s
    simp only [MovingSlotData.Frequencies, allFrequencyList, List.mem_singleton, forall_eq]
  | node s CL CR u l r hl hr =>
    rcases h with ⟨hs, hL, hR⟩
    simp only [MovingSlotData.Frequencies, hs, allFrequencyList,
      List.mem_cons, List.mem_append, or_imp, forall_and, forall_eq,
      hl hL, hr hR]


theorem movingPatternFinBulkData_frequencies {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (t : Bool → FrequencyTree ℤ n)
    (small : Bool → TreeLeafTuple (List B) n) (slot : (TreeLeafIndex n × Fin m) ↪ B)
    (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C) (P : ℤ → Prop)
    (hP : ∀ b, ∀ s ∈ allFrequencyList n (t b), P s) (b : Bool) :
    (movingPatternFinBulkData e n m t small slot perm pattern b).Frequencies P :=
  ((movingPatternFinBulkData_follows e t small slot perm pattern b).frequencies_iff P).mpr (hP b)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkLog.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical

noncomputable def selectedBulkSet {σ J : Type*} [Fintype σ] (slot : J ↪ σ) : Finset σ :=
  Finset.univ.filter (fun i => i ∈ Set.range slot)

@[simp] theorem mem_selectedBulkSet {σ J : Type*} [Fintype σ] (slot : J ↪ σ) (i : σ) :
    i ∈ selectedBulkSet slot ↔ i ∈ Set.range slot := by
  simp only [selectedBulkSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem selectedBulkLogValues {σ J : Type*} [Fintype σ]
    (base : σ → ℝ) (slot : J ↪ σ) (y : J → ℝ) :
    bulkLogValues base (selectedBulkSet slot) (bulkCoordinateInsert base slot y) =
      Function.extend slot (fun j => Real.exp (y j)) base := by
  funext i
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨j, rfl⟩ := hi
    have hs : slot j ∈ selectedBulkSet slot := (mem_selectedBulkSet slot _).mpr ⟨j, rfl⟩
    rw [slot.injective.extend_apply]
    simp only [bulkLogValues, hs, ite_true, bulkCoordinateInsert_at]
  · rw [Function.extend_apply' _ base i hi]
    simp only [bulkLogValues, mem_selectedBulkSet, hi, ite_false]

theorem selectedBulkLogValues_nat {σ J : Type*} [Fintype σ]
    (base value : σ → ℕ) (slot : J ↪ σ)
    (hv : ∀ i ∉ Set.range slot, value i = base i) (hp : ∀ j, 0 < value (slot j)) :
    bulkLogValues (fun i => (base i : ℝ)) (selectedBulkSet slot)
        (bulkCoordinateInsert (fun i => (base i : ℝ)) slot (fun j => Real.log (value (slot j) : ℝ))) =
      fun i => (value i : ℝ) := by
  rw [selectedBulkLogValues]
  funext i
  by_cases hi : i ∈ Set.range slot
  · obtain ⟨j, rfl⟩ := hi
    rw [slot.injective.extend_apply, Real.exp_log (by exact_mod_cast hp j)]
  · rw [Function.extend_apply' _ _ i hi, hv i hi]

theorem movingPatternBulkSet_compensationAbsent {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2) :
    ∀ b i, i ∈ selectedBulkSet (movingPatternBulkEmbedding e slot) →
      (movingPatternFinBulkData e n m t small slot perm pattern b).CompensationAbsent i := by
  intro b i hi
  obtain ⟨j, rfl⟩ := (mem_selectedBulkSet _ _).mp hi
  exact movingPatternFinBulkData_compensationAbsent e tierB tierC n m t small slot perm pattern hB htier b j


theorem movingPattern_bulk_kernel_nat {B C : Type*} {N n m : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (base value : Fin (N + 1) → ℕ)
    (hv : ∀ i ∉ Set.range (movingPatternBulkEmbedding e slot), value i = base i)
    (hvalue : ∀ i, value i ≠ 0) (childBound pivotBound : ℕ → ℕ)
    (hf : ∀ b, ∀ s ∈ allFrequencyList n (t b), s ≠ 0)
    (ψ : SchwartzMap ℝ ℂ) (X lo hi : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (L R : ℝ) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    realValueKernelPair
      (bulkLogValues (fun i => (base i : ℝ)) (selectedBulkSet (movingPatternBulkEmbedding e slot))
        (bulkCoordinateInsert (fun i => (base i : ℝ)) (movingPatternBulkEmbedding e slot)
          (fun j => Real.log (value (movingPatternBulkEmbedding e slot j) : ℝ))))
      childBound pivotBound T ψ X lo hi hlo hhi φ G L R =
    movingRealKernelPair value T
      (fun b => (T b).formulaNodes value hvalue childBound pivotBound
        (movingPatternFinBulkData_frequencies e t small slot perm pattern (· ≠ 0) hf b)
        (.prime false) (.prime true)) ψ X lo hi hlo hhi φ G L R := by
  dsimp only
  rw [selectedBulkLogValues_nat base value (movingPatternBulkEmbedding e slot) hv
    (fun j => Nat.pos_of_ne_zero (hvalue _))]
  exact realValueKernelPair_nat value hvalue childBound pivotBound _ _ ψ X lo hi hlo hhi φ G L R

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingPatternBulkKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open MeasureTheory
open scoped Classical BigOperators SchwartzMap


theorem PublishedProgressionInput.movingPattern_kernel_integral_comparison
    (P : PublishedProgressionInput) {B C : Type*} {N n m r₀ : ℕ}
    (e : Fin (N + 1) ≃ B ⊕ C) (tierB : B → ℕ) (tierC : C → ℕ)
    (t : Bool → FrequencyTree ℤ n) (small : Bool → TreeLeafTuple (List B) n)
    (slot : (TreeLeafIndex n × Fin m) ↪ B) (perm : Equiv.Perm (TreeLeafIndex n × Fin m))
    (pattern : Bool × MovingSampleIndex n → C)
    (hB : ∀ i, n ≤ tierB i) (htier : ∀ i, tierC (pattern i) = movingSampleTier i.2)
    (hsmall : ∀ b, MovingLeafLengthLE n (small b) r₀)
    (base : Fin (N + 1) → ℝ) (childBound pivotBound : ℕ → ℕ)
    (j₀ : TreeLeafIndex n × Fin m)
    (ψ : 𝓢(ℝ, ℂ)) (X lo hi V : ℝ) (hlo : 1 ≤ lo) (hhi : lo ≤ hi)
    (hfreq : ∀ b, ∀ s ∈ allFrequencyList n (t b), |(s : ℝ)| ≤ V)
    (φ : ℝ → ℝ) (G : ℕ → ℝ) (Bφ Dφ : ℝ) (hBφ : 0 ≤ Bφ) (hDφ : 0 ≤ Dφ)
    (hφ : ∀ x, |φ x| ≤ Bφ) (hlip : ∀ x y, |φ x - φ y| ≤ Dφ * |x - y|)
    (hout : ∀ x, 1 ≤ |x| → φ x = 0) (L R : ℝ)
    {Q : ℕ} (hQ : 2 ≤ Q)
    (q a : TreeLeafIndex n × Fin m → ℕ) (u v : TreeLeafIndex n × Fin m → ℝ)
    (hq : ∀ i, 1 ≤ q i) (hqQ : ∀ i, q i ≤ Q) (ha : ∀ i, (a i).Coprime (q i))
    (hu : ∀ i, 1 ≤ u i) (huv : ∀ i, u i ≤ v i) (hshort : ∀ i, v i ≤ u i + 1)
    (hmass : ∀ i, ∑ p ∈ primeLogCellSet (q i) (a i) (u i) (v i), (p : ℝ)⁻¹ ≤ 2) :
    let T := movingPatternFinBulkData e n m t small slot perm pattern
    let lift := movingPatternBulkEmbedding e slot
    let S := selectedBulkSet lift
    let hcomp := movingPatternBulkSet_compensationAbsent e tierB tierC t small slot perm pattern hB htier
    let hV := movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq
    let f := bulkLogKernelPairIntegrand base S childBound pivotBound T hcomp
      (lift j₀) ((mem_selectedBulkSet lift _).mpr ⟨j₀, rfl⟩)
      ψ X lo hi V hlo hhi hV φ G Bφ Dφ hBφ hDφ hφ hlip hout L R
    let K := f.pullBulk base lift
    ‖(∫ y, K y ∂Measure.pi (fun i => primeLogCellMeasure (q i) (a i) (u i) (v i))) -
      ∫ y, K y ∂Measure.pi (fun i => primeGiantMeasure P Q (q i) (a i) (u i) (v i))‖ ≤
      2 ^ Fintype.card (TreeLeafIndex n × Fin m) *
        ∑ i, bulkKernelPairComparisonBudget ψ V lo hi n
          (2 ^ n * (r₀ + m + 4 * n + 4)) (2 ^ n * (r₀ + m + 4 * n)) 0 Bφ Dφ *
          bulkPrimeErrorFactor P Q (u i) := by
  dsimp only
  let f := bulkLogKernelPairIntegrand base (selectedBulkSet (movingPatternBulkEmbedding e slot))
    childBound pivotBound (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternBulkSet_compensationAbsent e tierB tierC t small slot perm pattern hB htier)
    (movingPatternBulkEmbedding e slot j₀)
    ((mem_selectedBulkSet _ _).mpr ⟨j₀, rfl⟩) ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout L R
  exact P.bulk_kernel_integral_comparison_indexed base
    (selectedBulkSet (movingPatternBulkEmbedding e slot)) (movingPatternBulkEmbedding e slot)
    (fun j => (mem_selectedBulkSet _ _).mpr ⟨j, rfl⟩) childBound pivotBound
    (movingPatternFinBulkData e n m t small slot perm pattern)
    (movingPatternFinBulkData_compensationAbsent e tierB tierC n m t small slot perm pattern hB htier)
    ψ X lo hi V hlo hhi
    (movingPatternFinBulkData_frequencies e t small slot perm pattern (fun s => |(s : ℝ)| ≤ V) hfreq)
    φ G Bφ Dφ hBφ hDφ hφ hlip hout _ _
    (movingPatternFinBulkData_size e t small slot perm pattern hsmall)
    (movingPatternFinBulkData_regular_length e t small slot perm pattern hsmall)
    L R f (fun _ => rfl) hQ q a u v hq hqQ ha hu huv hshort hmass

end Ostmann

end OAI

end
