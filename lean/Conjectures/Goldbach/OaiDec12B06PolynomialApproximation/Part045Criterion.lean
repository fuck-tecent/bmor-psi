import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.RingHom.EssFiniteType
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part002SFT
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part012Tangent
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part032Affine

abbrev FinitePi45 (α : Type*) := Finite α

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
section

/-! # Relative dimension at smooth points

Here we relate the (differential) definition of `rdim` to
tangent spaces, and use tangent spaces to compute it.
-/

section

open Module
open scoped TensorProduct KaehlerDifferential

namespace RingHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
variable [IsLocalRing A] {f : R →+* A}

lemma FormallySmooth.basis_tangent (h : f.FormallySmooth) (he : f.EssFiniteType) (x : A →+* B) :
    Nonempty (Basis (Fin f.rdim) B (f.Tangent x)) := by
  algebraize [f, x]
  have : Free A Ω[A⁄R] := Module.free_of_flat_of_isLocalRing
  exact ⟨((finBasis A Ω[A⁄R]).baseChange B).dualBasis.map (Tangent.dualEquiv R A B)⟩

lemma FormallySmooth.finrank_tangent (h : f.FormallySmooth) (he : f.EssFiniteType)
    [Nontrivial B] (x : A →+* B) : finrank B (f.Tangent x) = f.rdim := by
  obtain ⟨b⟩ := h.basis_tangent he x
  rw [finrank_eq_card_basis b, Fintype.card_fin]

lemma FormalChart.rdim {ι : Type*} [FinitePi45 ι] {z : ι → A}
    (h : f.FormalChart z) (he : f.EssFiniteType) :
    f.rdim = Nat.card ι := by
  rw [← h.formallySmooth.finrank_tangent he (RingHom.id A),
    (LinearEquiv.ofBijective _ (h.bijective_evalPi _)).finrank_eq]
  let := Fintype.ofFinite ι
  rw [finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory

universe u

variable {X S T : Scheme.{u}} {f : X ⟶ S} {g : S ⟶ T} {x : X}
variable {A : Type u} [CommRing A] [IsLocalRing A] {a : X.pt A}

lemma SmoothAt.basis_tangent (h : f.SmoothAt a.support) :
    Nonempty (Basis (Fin (f.rdim a.support)) A (f.Tangent a)) :=
  h.formal.basis_tangent h.fpAt.essFiniteType a.evalOs

lemma SmoothAt.finrank_tangent (h : f.SmoothAt a.support) :
    finrank A (f.Tangent a) = f.rdim a.support :=
  h.formal.finrank_tangent h.fpAt.essFiniteType a.evalOs

lemma Chart.rdim {ι : Type*} [FinitePi45 ι] {z : ι → X.Os x} (h : f.Chart x z) :
    f.rdim x = Nat.card ι :=
  h.formal.rdim h.fpAt.essFiniteType

lemma EtaleAt.rdim (h : f.EtaleAt x) : f.rdim x = 0 := by
  simpa using ((chart_empty (z := Empty.elim)).mpr h).rdim

private lemma rdim_comp_support (hf : f.SmoothAt a.support) (hg : g.SmoothAt (f a.support)) :
    (f ≫ g).rdim a.support = f.rdim a.support + g.rdim (f a.support) := by
  have hg' : g.SmoothAt (f.pt a).support := by rwa [pt.support_pt]
  obtain ⟨b⟩ := hf.basis_tangent
  obtain ⟨c⟩ := hg'.basis_tangent
  have : Free A (g.Tangent (f.pt a)) := Free.of_basis c
  obtain ⟨l, hl⟩ := Module.projective_lifting_property _ LinearMap.id
    (hf.surjective_relD (g := g) rfl rfl)
  obtain ⟨e, _⟩ := (exact_vertIncl_relD f g rfl rfl).splitSurjectiveEquiv
    (vertIncl_injective f g _ _) ⟨l, hl⟩
  rw [← (hf.comp hg).finrank_tangent, e.finrank_eq, finrank_eq_card_basis (b.prod c)]
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pt.support_pt]

lemma SmoothAt.rdim_comp (hf : f.SmoothAt x) (hg : g.SmoothAt (f x)) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) := by
  rw [← pt.support_ptOs x] at hf hg ⊢
  exact rdim_comp_support hf hg

lemma rdim_comp (f : X ⟶ S) (g : S ⟶ T) [Smooth f] [Smooth g] (x : X) :
    (f ≫ g).rdim x = f.rdim x + g.rdim (f x) :=
  (f.smoothAt x).rdim_comp (g.smoothAt _)

lemma rdim_of_etale (f : X ⟶ S) [Etale f] (x : X) : f.rdim x = 0 :=
  (f.etaleAt x).rdim

variable {X' S' : Scheme.{u}} {f' : X' ⟶ S'} {i : X' ⟶ X} {j : S' ⟶ S}

lemma SmoothAt.rdim_baseChange (sq : IsPullback i f' f j) {x' : X'}
    (hf : f.SmoothAt (i x')) : f'.rdim x' = f.rdim (i x') := by
  rw [← pt.support_ptOs x'] at hf ⊢
  have hf' := hf.baseChange sq
  rw [← pt.support_pt] at hf ⊢
  rw [← hf'.finrank_tangent, ← hf.finrank_tangent]
  exact (LinearEquiv.ofBijective _ (bijective_dPt_of_isPullback sq rfl)).finrank_eq

lemma rdim_baseChange (sq : IsPullback i f' f j) [Smooth f] (x' : X') :
    f'.rdim x' = f.rdim (i x') :=
  SmoothAt.rdim_baseChange sq (f.smoothAt _)

end AlgebraicGeometry.Scheme.Hom

end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
section

/-! # Differential criteria for formal coordinates

Partial coordinates (over a formally smooth map) iff the differentials are
split independent; full charts iff basis. In particular existence of
charts in the essentially finite type smooth local case.
-/

section
noncomputable section

open Function KaehlerDifferential
open scoped TensorProduct

universe u v w

variable {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
  {ι κ : Type*} {f : R →+* A} {z : ι → A}

section Transitivity

namespace Algebra

variable (R S A) [Algebra R S] [Algebra S A] [Algebra R A] [IsScalarTower R S A]

lemma subsingleton_h1Cotangent_iff_injective_mapBaseChange
    [Subsingleton (H1Cotangent R A)] :
    Subsingleton (H1Cotangent S A) ↔ Injective (mapBaseChange R S A) := by
  rw [← LinearMap.ker_eq_bot, (H1Cotangent.exact_δ_mapBaseChange R S A).linearMap_ker_eq,
    LinearMap.range_eq_bot]
  refine ⟨fun _ => Subsingleton.elim .., fun h => subsingleton_of_forall_eq 0 fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (H1Cotangent.exact_map_δ R S A x).mp (by rw [h]; rfl)
  rw [Subsingleton.elim y 0, map_zero]

/-- Formal smoothness of the last map iff cotangent map is split injective,
assuming the composite is formally smooth. -/
lemma formallySmooth_iff_split_mapBaseChange [FormallySmooth R A] :
    FormallySmooth S A ↔
    ∃ l : Ω[A⁄R] →ₗ[A] (A ⊗[S] Ω[S⁄R]), l ∘ₗ mapBaseChange R S A = LinearMap.id := by
  rw [formallySmooth_iff, and_comm,
    subsingleton_h1Cotangent_iff_injective_mapBaseChange R,
    Module.Projective.iff_split_of_projective _ (map_surjective R S A)]
  exact ((exact_mapBaseChange_map R S A).split_tfae'.out 1 2).trans
    (and_iff_right (map_surjective R S A))

lemma formallyUnramified_iff_surjective_mapBaseChange :
    FormallyUnramified S A ↔ Surjective (mapBaseChange R S A) := by
  refine ⟨fun _ x => (exact_mapBaseChange_map R S A x).mp (Subsingleton.elim ..), fun h =>
    ⟨subsingleton_of_forall_eq 0 fun y => ?_⟩⟩
  obtain ⟨x,rfl⟩ := map_surjective R S A y
  exact (exact_mapBaseChange_map R S A x).mpr (h x)

lemma formallyEtale_iff_bijective_mapBaseChange [FormallySmooth R A] :
    FormallyEtale S A ↔ Bijective (mapBaseChange R S A) := by
  rw [FormallyEtale.iff_formallyUnramified_and_formallySmooth,
    formallySmooth_iff_split_mapBaseChange R, formallyUnramified_iff_surjective_mapBaseChange R]
  constructor
  · rintro ⟨surj, l, hl⟩
    exact ⟨(show LeftInverse l _ from LinearMap.congr_fun hl).injective, surj⟩
  · intro h
    exact ⟨h.2, (LinearEquiv.ofBijective _ h).symm.toLinearMap,
      LinearMap.ext (LinearEquiv.ofBijective _ h).symm_apply_apply⟩

end Algebra

end Transitivity

namespace RingHom
open Module

section Algebra

variable [Algebra R A]

private lemma criteria :
    ((algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1) ∧
    ((algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤) := by
  let P := MvPolynomial ι R
  let g : P →ₐ[R] A := MvPolynomial.aeval z
  let := g.toAlgebra
  have : IsScalarTower R P A := .of_algebraMap_eq' g.comp_algebraMap.symm
  let b := (mvPolynomialBasis R ι).baseChange A
  have hb (i : ι) : mapBaseChange R P A (b i) = D R A (z i) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, mvPolynomialBasis_apply, map_D]
    congr 1
    exact MvPolynomial.aeval_X _ _
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · have : Algebra.FormallySmooth R A := formallySmooth_algebraMap.mp h.formallySmooth
    obtain ⟨l, hl⟩ := (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mp h
    refine ⟨this, b.repr.toLinearMap ∘ₗ l, fun i => ?_⟩
    rw [← hb, LinearMap.comp_apply, ← LinearMap.comp_apply l, hl]
    exact b.repr_self i
  · rintro ⟨_, l, hl⟩
    apply (Algebra.formallySmooth_iff_split_mapBaseChange R P A).mpr
    refine ⟨b.repr.symm.toLinearMap ∘ₗ l, b.ext fun i => ?_⟩
    simp [hb, hl]
  · refine (Algebra.formallyUnramified_iff_surjective_mapBaseChange R P A).trans ?_
    rw [← show mapBaseChange R P A ∘ b = D R A ∘ z from funext hb,
      Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      LinearMap.range_eq_top]

lemma formalCoord_iff :
    (algebraMap R A).FormalCoord z ↔ Algebra.FormallySmooth R A ∧
      ∃ l : Ω[A⁄R] →ₗ[A] (ι →₀ A), ∀ i, l (D R A (z i)) = Finsupp.single i 1 :=
  criteria.1

lemma unramCoord_iff :
    (algebraMap R A).UnramCoord z ↔
      Submodule.span A (Set.range (D R A ∘ z)) = ⊤ :=
  criteria.2

lemma FormalCoord.exists_linearMap (h : (algebraMap R A).FormalCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] (v : ι → M) :
    ∃ l : Ω[A⁄R] →ₗ[A] M, ∀ i, l (D R A (z i)) = v i := by
  obtain ⟨_, l, hl⟩ := formalCoord_iff.mp h
  exact ⟨Finsupp.linearCombination A v ∘ₗ l, by simp [hl]⟩

lemma UnramCoord.linearMap_ext (h : (algebraMap R A).UnramCoord z)
    {M : Type*} [AddCommMonoid M] [Module A M] {l l' : Ω[A⁄R] →ₗ[A] M}
    (e : ∀ i, l (D R A (z i)) = l' (D R A (z i))) : l = l' :=
  LinearMap.ext_on_range (unramCoord_iff.mp h) e

lemma FormalCoord.linearIndependent (h : (algebraMap R A).FormalCoord z) :
    LinearIndependent A (D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := A))
  exact .of_comp l (by
    rw [show l ∘ D R A ∘ z = _ from funext hl]
    exact Basis.linearIndependent _)

lemma FormalCoord.linearIndependent_baseChange (h : (algebraMap R A).FormalCoord z)
    (S : Type*) [CommRing S] [Algebra A S] :
    LinearIndependent S (TensorProduct.mk A S Ω[A⁄R] 1 ∘ D R A ∘ z) := by
  obtain ⟨l, hl⟩ := h.exists_linearMap (Finsupp.basisSingleOne (R := S))
  refine .of_comp (l.liftBaseChange S) ?_
  convert Finsupp.basisSingleOne.linearIndependent (R := S) (ι := ι) using 1
  ext i : 1
  simp [hl]

def FormalChart.basis (h : (algebraMap R A).FormalChart z) :
    Basis ι A Ω[A⁄R] :=
  .mk h.formalCoord.linearIndependent (unramCoord_iff.mp h.unramCoord).ge

lemma FormalChart.basis_apply (h : (algebraMap R A).FormalChart z) (i : ι) :
    h.basis i = D R A (z i) := by
  simp [basis]

lemma FormalChart.of_basis (hf : Algebra.FormallySmooth R A)
    (b : Basis ι A Ω[A⁄R]) (hb : ∀ i, b i = D R A (z i)) :
    (algebraMap R A).FormalChart z := by
  rw [formalChart_iff, formalCoord_iff, unramCoord_iff,
    ← show ⇑b = D R A ∘ z from funext hb]
  exact ⟨⟨hf, b.repr.toLinearMap, by simp [← hb]⟩, b.span_eq⟩

end Algebra

lemma rdim_algebraMap (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    (algebraMap R A).rdim = finrank A Ω[A⁄R] := by
  exact congrArg (fun (_ : Algebra R A) => finrank A Ω[A⁄R]) toAlgebra_algebraMap

section

variable [Nontrivial A]

lemma FormalChart.rdim_eq (h : f.FormalChart z) : f.rdim = Nat.card ι := by
  let := f.toAlgebra
  exact finrank_eq_nat_card_basis (FormalChart.basis (R := R) h)

lemma FormalCoord.injective (h : f.FormalCoord z) : Injective z := by
  let := f.toAlgebra
  exact (FormalCoord.linearIndependent (R := R) h).injective.of_comp

lemma FormalCoord.finite (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    FinitePi45 ι := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  exact (FormalCoord.linearIndependent (R := R) h).finite

lemma FormalCoord.card_le (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    Nat.card ι ≤ f.rdim := by
  let := f.toAlgebra
  have : Algebra.EssFiniteType R A := ft
  have := h.finite ft
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card]
  exact (FormalCoord.linearIndependent (R := R) h).fintype_card_le_finrank

end

lemma unramCoord_id (f : R →+* A) : f.UnramCoord (fun x : A => x) :=
  UnramCoord.of_ext fun _ _ _ _ _ _ _ _ _ he => RingHom.ext he

section Local

variable [IsLocalRing A]

lemma UnramCoord.exists_chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) :
    ∃ a : Fin f.rdim → ι, f.FormalChart (z ∘ a) := by
  let := f.toAlgebra
  have : Algebra.FormallySmooth R A := hf
  have : Algebra.EssFiniteType R A := ft
  obtain ⟨κ, a, b, hb⟩ := exists_basis_of_span_of_flat (D R A ∘ z) (unramCoord_iff.mp h)
  have hc : f.FormalChart (z ∘ a) := FormalChart.of_basis ‹_› b hb
  have := hc.formalCoord.finite ft
  rw [hc.rdim_eq]
  exact ⟨a ∘ (Finite.equivFin κ).symm, hc.reindex (Finite.equivFin κ).symm⟩

lemma FormallySmooth.exists_chart (h : f.FormallySmooth) (ft : f.EssFiniteType) :
    ∃ z : Fin f.rdim → A, f.FormalChart z :=
  (unramCoord_id f).exists_chart h ft

lemma UnramCoord.chart (h : f.UnramCoord z) (hf : f.FormallySmooth)
    (ft : f.EssFiniteType) [FinitePi45 ι] (le : Nat.card ι ≤ f.rdim) :
    f.FormalChart z := by
  obtain ⟨a, ha⟩ := h.exists_chart hf ft
  have inj := ha.formalCoord.injective.of_comp
  have eq := Nat.card_le_card_of_injective _ inj
  rw [Nat.card_fin] at eq
  let e := Equiv.ofBijective a ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj, (Nat.card_fin _).trans (le_antisymm eq le)⟩)
  convert (show f.FormalChart (z ∘ e) from ha).reindex e.symm using 1
  ext
  simp

lemma FormalCoord.exists_chart_of_unramCoord (h : f.FormalCoord z) (ft : f.EssFiniteType)
    {t : κ → A} (ht : f.UnramCoord (Sum.elim z t)) :
    ∃ a : Fin (f.rdim - Nat.card ι) → κ, f.FormalChart (Sum.elim z (t ∘ a)) := by
  let p := algebraMap R (MvPolynomial ι R)
  let g := MvPolynomial.eval₂Hom f z
  have ge : g.comp p = f := RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
  have gz : g ∘ MvPolynomial.X = z := funext (MvPolynomial.eval₂Hom_X' _ _)
  have gt : g.UnramCoord t :=
    .of_comp (f := p) (z := MvPolynomial.X) (by rw [ge, gz]; exact ht)
  obtain ⟨a, ha⟩ := gt.exists_chart h (.of_comp p (by rwa [ge]))
  have hp : p.FormalChart MvPolynomial.X := formalChart_X _ _
  have hc := hp.comp ha
  rw [ge, gz] at hc
  have := h.finite ft
  rw [hc.rdim_eq, Nat.card_sum, Nat.card_fin, Nat.add_sub_cancel_left]
  exact ⟨a, hc⟩

set_option maxHeartbeats 800000 in
lemma FormalCoord.exists_chart (h : f.FormalCoord z) (ft : f.EssFiniteType) :
    ∃ t : Fin (f.rdim - Nat.card ι) → A, f.FormalChart (Sum.elim z t) :=
  h.exists_chart_of_unramCoord ft (t := fun x : A => x)
    ((unramCoord_id f).mono fun a _ => ⟨.inr a, rfl⟩)

lemma FormalCoord.chart (h : f.FormalCoord z) (ft : f.EssFiniteType)
    (le : f.rdim ≤ Nat.card ι) : f.FormalChart z := by
  obtain ⟨t, ht⟩ := h.exists_chart ft
  refine formalChart_iff.mpr ⟨h, ht.unramCoord.mono ?_⟩
  rintro _ ⟨(i|j), rfl⟩
  · exact ⟨i, rfl⟩
  · exact False.elim (by have := j.isLt; omega)

open IsLocalRing

lemma FormalCoord.of_linearIndependent [Algebra R A] [Algebra.EssFiniteType R A]
    (hf : Algebra.FormallySmooth R A)
    (li : LinearIndependent (ResidueField A) (TensorProduct.mk A (ResidueField A) Ω[A⁄R] 1 ∘ D R A ∘ z)) :
    (algebraMap R A).FormalCoord z := by
  have := li.finite
  have : Free A Ω[A⁄R] := free_of_flat_of_isLocalRing
  let p := Finsupp.linearCombination A (D R A ∘ z)
  let b := (Finsupp.basisSingleOne (R := A) (ι := ι)).baseChange (ResidueField A)
  have he : (p.baseChange (ResidueField A)).comp b.repr.symm.toLinearMap =
      Finsupp.linearCombination (ResidueField A) (TensorProduct.mk A (ResidueField A) Ω[A⁄R] 1 ∘ D R A ∘ z) := by
    ext i
    simp [b, p]
  have hi : Injective (p.baseChange (ResidueField A)) := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, ← he] at li
    intro x y h
    obtain ⟨x,rfl⟩ := b.repr.symm.surjective x
    obtain ⟨y,rfl⟩ := b.repr.symm.surjective y
    exact congrArg _ (li h)
  obtain ⟨l, hl⟩ := (split_injective_iff_lTensor_residueField_injective p).mpr hi
  rw [formalCoord_iff]
  refine ⟨hf, l, fun i => ?_⟩
  simpa [p] using LinearMap.congr_fun hl (Finsupp.single i 1)

variable [Algebra R A] [Algebra.EssFiniteType R A]
    {K : Type*} [Field K] [Algebra A K] [IsLocalHom (algebraMap A K)]

/-- Test independence by individual dual vectors over any residue extension. -/
lemma FormalCoord.of_dual [DecidableEq ι] (hf : Algebra.FormallySmooth R A)
    (h : ∀ i, ∃ l : Ω[A⁄R] →ₗ[A] K, ∀ j, l (D R A (z j)) = if j = i then 1 else 0) :
    (algebraMap R A).FormalCoord z := by
  let := (ResidueField.lift (algebraMap A K)).toAlgebra
  have : IsScalarTower A (ResidueField A) K := .of_algebraMap_eq fun _ => rfl
  apply of_linearIndependent hf
  rw [linearIndependent_iff']
  intro t w e i hi
  obtain ⟨l, hl⟩ := h i
  apply (algebraMap (ResidueField A) K).injective
  simpa [hl, ite_smul, smul_ite, Algebra.smul_def, hi] using congrArg (l.liftBaseChange (ResidueField A)) e

lemma FormalCoord.of_linearMap [IsLocalRing S] [Algebra A S] [IsLocalHom (algebraMap A S)]
    (hf : Algebra.FormallySmooth R A)
    (h : ∀ v : ι → S, ∃ l : Ω[A⁄R] →ₗ[A] S, ∀ i, l (D R A (z i)) = v i) :
    (algebraMap R A).FormalCoord z := by
  classical
  have : IsLocalHom (algebraMap A (ResidueField S)) := by
    rw [IsScalarTower.algebraMap_eq A S]
    change IsLocalHom ((residue S).comp _)
    infer_instance
  refine of_dual (K := ResidueField S) hf fun i => ?_
  obtain ⟨l, hl⟩ := h (fun j => if j = i then 1 else 0)
  exact ⟨(IsScalarTower.toAlgHom A S (ResidueField S)).toLinearMap.comp l,
    fun j => by simp [hl, apply_ite]⟩

/-- Nakayama in dual form. -/
lemma span_eq_top_of_dual_field {M : Type*}
    [AddCommGroup M] [Module A M] [Module.Finite A M] {v : ι → M}
    (h : ∀ l : M →ₗ[A] K, (∀ i, l (v i) = 0) → l = 0) :
    Submodule.span A (Set.range v) = ⊤ := by
  let N := Submodule.span A (Set.range v)
  rw [← Submodule.Quotient.subsingleton_iff, ← subsingleton_tensorProduct (R := A)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨x, rfl⟩ := ((TensorProduct.mk_surjective A (M ⧸ N) (ResidueField A)
    Ideal.Quotient.mk_surjective).comp N.mkQ_surjective) x
  let b := Free.chooseBasis (ResidueField A) ((ResidueField A) ⊗[A] (M ⧸ N))
  apply b.repr.injective
  ext j
  let e : (ResidueField A) →ₐ[A] K := ⟨ResidueField.lift (algebraMap A K), fun _ => rfl⟩
  have he := h (e.toLinearMap ∘ₗ ((b.coord j).restrictScalars A) ∘ₗ
    TensorProduct.mk A (ResidueField A) _ 1 ∘ₗ N.mkQ) (fun i => by
      have : N.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr
        (Submodule.subset_span ⟨i, rfl⟩)
      simp only [LinearMap.comp_apply, this, map_zero])
  rw [map_zero, Finsupp.zero_apply]
  apply e.injective
  rw [map_zero]
  exact LinearMap.congr_fun he x

lemma UnramCoord.of_linearMap
    (h : ∀ l : Ω[A⁄R] →ₗ[A] K, (∀ i, l (D R A (z i)) = 0) → l = 0) :
    (algebraMap R A).UnramCoord z :=
  unramCoord_iff.mpr (span_eq_top_of_dual_field (v := D R A ∘ z) h)

end Local

end RingHom

end
end
end

-- OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
section

/-! # Smooth coordinates, charts and the tangent criterion

* Every incomplete coordinate system is finite and can be extended to a chart:
  `Coord.finite`, `Coord.exists_chart`. In particular a smooth morphism
  has étale coordinates locally: `SmoothAt.exists_chart`, `SmoothAt.exists_affineSpace`.
  Relative dimension is locally constant.
* At a smooth point, the coordinate property is equivalent to surjectivity
  on tangent spaces, the chart property to bijectivity. Similarly for
  smoothness and étaleness of any morphism between smooth schemes,
  `smoothAt_iff_surjective_relD`, `etaleAt_iff_bijective_relD`.
  These tests work even with points valued in a local ring.
-/

section
noncomputable section

open CategoryTheory Filter Topology

namespace RingHom
open Function

variable {R A B K : Type*} [CommRing R] [CommRing A] [IsLocalRing A]
    [CommRing B] [IsLocalRing B] [Field K]
    {f : R →+* A} {ι : Type*} {z : ι → A}

lemma formalCoord_iff_surjective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalCoord z ↔ Surjective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.surjective_evalPi x, fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A B) := ‹IsLocalHom x›
  refine FormalCoord.of_linearMap (R := R) (S := B) hf fun v => ?_
  obtain ⟨d, hd⟩ := h v
  obtain ⟨l, rfl⟩ := (Tangent.cotangentEquiv R A B).surjective d
  exact ⟨l, fun i => (Tangent.cotangentEquiv_apply ..).symm.trans (congrFun hd i)⟩

lemma unramCoord_iff_injective_evalPi (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.UnramCoord z ↔ Injective (Tangent.evalPi f x z) := by
  refine ⟨fun h _ _ e => h.ext_tangent (congrFun e), fun h => ?_⟩
  algebraize [f, x]
  have : IsLocalHom (algebraMap A K) := ‹IsLocalHom x›
  refine UnramCoord.of_linearMap (R := R) (K := K) fun l hl =>
    (Tangent.cotangentEquiv R A K).injective (h ?_)
  rw [map_zero, map_zero]
  exact funext fun i => (Tangent.cotangentEquiv_apply l (z i)).trans (hl i)

lemma formalChart_iff_bijective_evalPi (hf : f.FormallySmooth) (ft : f.EssFiniteType)
    (x : A →+* B) [IsLocalHom x] :
    f.FormalChart z ↔ Bijective (Tangent.evalPi f x z) := by
  refine ⟨fun h => h.bijective_evalPi x, fun h => ?_⟩
  have hc := (formalCoord_iff_surjective_evalPi hf ft x).mpr h.surjective
  have := hc.finite ft
  let := Fintype.ofFinite ι
  refine hc.chart ft ?_
  rw [← hf.finrank_tangent ft x, (LinearEquiv.ofBijective _ h).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

lemma formallyUnramified_iff_subsingleton_tangent (ft : f.EssFiniteType)
    (x : A →+* K) [IsLocalHom x] :
    f.FormallyUnramified ↔ Subsingleton (f.Tangent x) := by
  rw [← unramCoord_empty (z := Empty.elim), unramCoord_iff_injective_evalPi ft x]
  exact ⟨fun h => ⟨fun _ _ => h (Subsingleton.elim ..)⟩, fun _ _ _ _ => Subsingleton.elim ..⟩

end RingHom

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X S Y : Scheme.{u}} {f : X ⟶ S} {x : X}
  {ι : Type*} {z : ι → X.Os x}

lemma Coord.injective (h : f.Coord x z) : Function.Injective z :=
  h.formal.injective

lemma Coord.finite (h : f.Coord x z) : FinitePi45 ι :=
  h.formal.finite h.fpAt.essFiniteType

lemma Coord.card_le (h : f.Coord x z) : Nat.card ι ≤ f.rdim x :=
  h.formal.card_le h.fpAt.essFiniteType

lemma Coord.exists_chart (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Os x, f.Chart x (Sum.elim z t) := by
  obtain ⟨t, ht⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨t, h.fpAt, ht⟩

lemma Coord.chart (h : f.Coord x z) (hle : f.rdim x ≤ Nat.card ι) : f.Chart x z :=
  ⟨h.fpAt, h.formal.chart h.fpAt.essFiniteType hle⟩

lemma Chart.rdim_eq (h : f.Chart x z) : f.rdim x = Nat.card ι :=
  h.formal.rdim_eq

lemma SmoothAt.exists_chart (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Os x, f.Chart x z := by
  obtain ⟨z, hz⟩ := h.formal.exists_chart h.fpAt.essFiniteType
  exact ⟨z, h.fpAt, hz⟩

lemma SmoothAt.etaleAt (h : f.SmoothAt x) (h0 : f.rdim x = 0) : f.EtaleAt x :=
  chart_empty.mp (((coord_empty (z := Empty.elim)).mpr h).chart (by simp [h0]))

lemma etaleAt_iff_rdim : f.EtaleAt x ↔ f.SmoothAt x ∧ f.rdim x = 0 :=
  ⟨fun h => ⟨h.smoothAt, h.rdim⟩, fun h => h.1.etaleAt h.2⟩

lemma SmoothAt.exists_chart_raw (h : f.SmoothAt x) :
    ∃ z : Fin (f.rdim x) → X.Raw,
      (∀ i, X.RegAt x (z i)) ∧ f.Chart x (fun i => z i x) := by
  obtain ⟨z, hz⟩ := h.exists_chart
  choose t ht et using fun i => X.exists_regAt (z i)
  exact ⟨t, ht, by simpa only [et]⟩

lemma Coord.exists_chart_raw (h : f.Coord x z) :
    ∃ t : Fin (f.rdim x - Nat.card ι) → X.Raw, (∀ i, X.RegAt x (t i)) ∧
      f.Chart x (Sum.elim z fun i => t i x) := by
  obtain ⟨t, ht⟩ := h.exists_chart
  choose z hz ez using fun i => X.exists_regAt (t i)
  exact ⟨z, hz, by simpa only [ez]⟩

lemma SmoothAt.eventually_rdim (h : f.SmoothAt x) :
    ∀ᶠ y in 𝓝 x, f.rdim y = f.rdim x := by
  obtain ⟨z, hz, hc⟩ := h.exists_chart_raw
  exact (hc.eventually z hz).mono fun y hy => hy.rdim.trans (Nat.card_fin _)

lemma isLocallyConstant_rdim (f : X ⟶ S) [Smooth f] :
    IsLocallyConstant f.rdim :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun x => (f.smoothAt x).eventually_rdim

lemma AlgebraicGeometry.AffineSpace.rdim {n : Type u} [Finite n]
    (x : 𝔸(n; S)) : (𝔸(n; S) ↘ S).rdim x = Nat.card n :=
  (AffineSpace.chart x).rdim

lemma SmoothAt.exists_affineSpace (h : f.SmoothAt x) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ a : U.toScheme ⟶ 𝔸(ULift.{u} (Fin (f.rdim x)); S),
        Etale a ∧ a ≫ 𝔸(ULift.{u} (Fin (f.rdim x)); S) ↘ S = U.ι ≫ f := by
  obtain ⟨z, hz⟩ := h.exists_chart
  obtain ⟨U, hx, a, ha, he, -⟩ := (hz.reindex Equiv.ulift).exists_affineSpace
  exact ⟨U, hx, a, ha, he⟩

variable {A K : Type u} [CommRing A] [IsLocalRing A] [Field K]

lemma coord_iff_surjective_tangentEval (x : X.pt A) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support) :
    f.Coord x.support z ↔ Function.Surjective (f.tangentEval x z) :=
  ⟨Coord.surjective_tangentEval, fun surj => ⟨h.fpAt,
    (RingHom.formalCoord_iff_surjective_evalPi h.formal h.fpAt.essFiniteType x.evalOs).mpr surj⟩⟩

lemma chart_iff_bijective_tangentEval (x : X.pt A) (h : f.SmoothAt x.support)
    (z : ι → X.Os x.support) :
    f.Chart x.support z ↔ Function.Bijective (f.tangentEval x z) :=
  ⟨Chart.bijective_tangentEval, fun bij => ⟨h.fpAt,
    (RingHom.formalChart_iff_bijective_evalPi h.formal h.fpAt.essFiniteType x.evalOs).mpr bij⟩⟩

variable {a : X ⟶ Y} {g : Y ⟶ S}

lemma smoothAt_iff_surjective_relD {x : X.pt A} {y : Y.pt A}
    (h : a ≫ g = f) (hx : a.pt x = y) (hf : f.SmoothAt x.support)
    (hg : g.SmoothAt y.support) :
    a.SmoothAt x.support ↔ Function.Surjective (a.relD h hx) := by
  refine ⟨fun ha => ha.surjective_relD h hx, fun surj => ?_⟩
  obtain ⟨z, -, hc⟩ := hg.exists_chart_raw
  generalize g.rdim y.support = n at z hc
  have he : y.support = a x.support := hx ▸ Scheme.pt.support_pt a x
  have hc' : g.Chart (a x.support) (fun i => z i (a x.support)) := by rwa [← he]
  subst f
  refine Coord.smoothAt_of_comp ((coord_iff_surjective_tangentEval x hf _).mpr ?_) hc'
  intro t
  obtain ⟨w, hw⟩ := hc.coord.surjective_tangentEval t
  obtain ⟨v, rfl⟩ := surj w
  exact ⟨v, funext fun i => (relD_raw a rfl hx v (z i)).symm.trans (congrFun hw i)⟩

lemma etaleAt_iff_bijective_relD {x : X.pt A} {y : Y.pt A}
    (h : a ≫ g = f) (hx : a.pt x = y) (hf : f.SmoothAt x.support)
    (hg : g.SmoothAt y.support) :
    a.EtaleAt x.support ↔ Function.Bijective (a.relD h hx) := by
  refine ⟨fun ha => ha.bijective_relD h hx, fun bij => ?_⟩
  have ha := (smoothAt_iff_surjective_relD h hx hf hg).mpr bij.surjective
  have hd := (LinearEquiv.ofBijective _ bij).finrank_eq
  rw [hf.finrank_tangent, hg.finrank_tangent] at hd
  subst f y
  rw [Scheme.pt.support_pt] at hg hd
  rw [ha.rdim_comp hg] at hd
  exact ha.etaleAt (by omega)

lemma formallyUnramified_iff_subsingleton_tangent (x : X.pt K)
    (ft : (f.mapOs x.support).EssFiniteType) :
    (f.mapOs x.support).FormallyUnramified ↔ Subsingleton (f.Tangent x) :=
  RingHom.formallyUnramified_iff_subsingleton_tangent ft x.evalOs

lemma formallyUnramified_iff_injective_relD {x : X.pt K} {y : Y.pt K}
    (h : a ≫ g = f) (hx : a.pt x = y) (ft : (a.mapOs x.support).EssFiniteType) :
    (a.mapOs x.support).FormallyUnramified ↔ Function.Injective (a.relD h hx) := by
  refine ⟨injective_relD h hx, fun inj =>
    (formallyUnramified_iff_subsingleton_tangent x ft).mpr
      (subsingleton_of_forall_eq 0 fun v => vertIncl_injective a g h x (inj ?_))⟩
  rw [map_zero, map_zero]
  exact (exact_vertIncl_relD a g h hx _).mpr ⟨v, rfl⟩

lemma rdim_of_standard {n : ℕ} {U : S.Opens} {V : X.Opens} {e : V ≤ f ⁻¹ᵁ U}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hx : x ∈ V)
    (h : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) :
    f.rdim x = n := by
  obtain ⟨g, hg, he⟩ := h.exists_etale_mvPolynomial
  have hc : (f.appLE U V e).hom.FormalChart (g ∘ MvPolynomial.X) := by
    rw [← hg]
    exact (RingHom.formalChart_X _ _).postcomp he.formallyEtale
  have hc' := hc.postcomp (AlgebraicGeometry.Scheme.Hom.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs hV hx)
  rw [← f.comp_germOs_appLE e hx] at hc'
  exact (hc'.of_precomp
    (AlgebraicGeometry.Scheme.Hom.AlgebraicGeometry.IsAffineOpen.formallyEtale_germOs hU _).formallyUnramified).rdim_eq.trans (Nat.card_fin _)

lemma smoothOfRelativeDimension_iff_rdim {n : ℕ} :
    SmoothOfRelativeDimension n f ↔ Smooth f ∧ ∀ x, f.rdim x = n := by
  constructor
  · intro h
    refine ⟨SmoothOfRelativeDimension.smooth n f, fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hx, e, hh⟩ := h.exists_isStandardSmoothOfRelativeDimension x
    exact rdim_of_standard hU hV hx hh
  · rintro ⟨_, hd⟩
    refine ⟨fun x => ?_⟩
    obtain ⟨U, hU, V, hV, hx, e, ⟨⟨_, _, _, _, ⟨P⟩⟩⟩⟩ := Smooth.exists_isStandardSmooth f x
    let := (f.appLE U V e).hom.toAlgebra
    have hs : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension _ :=
      P.isStandardSmoothOfRelativeDimension rfl
    rw [← hd x, rdim_of_standard hU hV hx hs]
    exact ⟨U, hU, V, hV, hx, e, hs⟩

end AlgebraicGeometry.Scheme.Hom

end
end
end
