import Mathlib
import Conjectures.Erdos.MerelFinitePointModel
import Conjectures.Erdos.MerelActionKernelIndex

open AlgebraicGeometry CategoryTheory

namespace MerelPrimeLevel

variable {K : Type} [Field K]

private noncomputable abbrev B (K : Type) [Field K] (F : Type) [Field F] [Algebra K F] :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K F)))

private noncomputable abbrev Q (K : Type) [Field K] := B K (AlgebraicClosure K)

private noncomputable def aut (σ : Gal(AlgebraicClosure K/K)) : Q K ⟶ Q K :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact σ.commutes x)

private lemma aut_mul (σ τ : Gal(AlgebraicClosure K/K)) :
    aut (σ * τ) = aut σ ≫ aut τ := by
  ext1
  change Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp]
  rfl

private lemma aut_one : aut (1 : Gal(AlgebraicClosure K/K)) = 𝟙 (Q K) := by
  ext1
  exact Spec.map_id _

private lemma aut_surjective (h : Q K ⟶ Q K) : ∃ σ, aut σ = h := by
  let i := CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))
  let g := Spec.preimage h.left
  have hg : i ≫ g = i := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact Over.w h
  let f : AlgebraicClosure K →ₐ[K] AlgebraicClosure K :=
    { g.hom with commutes' := fun x => congrArg (fun (u : CommRingCat.of K ⟶
        CommRingCat.of (AlgebraicClosure K)) => u.hom x) hg }
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), ?_⟩
  ext1
  exact Spec.map_preimage h.left

private noncomputable def incl (L : IntermediateField K (AlgebraicClosure K)) :
    Q K ⟶ B K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K)))) (by
    change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp]
    rfl)

private lemma fixes (L : IntermediateField K (AlgebraicClosure K))
    (σ : Gal(AlgebraicClosure K/K)) :
    aut σ ≫ incl L = incl L ↔ σ ∈ L.fixingSubgroup := by
  let i := CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))
  let g := CommRingCat.ofHom σ.toRingEquiv.toRingHom
  rw [L.mem_fixingSubgroup_iff]
  constructor
  · intro h x hx
    have he : Spec.map g ≫ Spec.map i = Spec.map i := congrArg Over.Hom.left h
    rw [← Spec.map_comp] at he
    exact congrArg (fun (u : CommRingCat.of L ⟶
      CommRingCat.of (AlgebraicClosure K)) => u.hom ⟨x,hx⟩) (Spec.map_injective he)
  · intro h
    ext1
    change Spec.map g ≫ Spec.map i = Spec.map i
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    ext x
    exact h x.val x.property

end MerelPrimeLevel
open MerelPrimeLevel

theorem Conjectures.Erdos.MerelPrimeLevel : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    let S := AlgebraicGeometry.Spec (CommRingCat.of K)
    let O := CategoryTheory.Over S
    let H := fun X Y : O => Quiver.Hom X Y
    let m := fun {X Y Z : O} (f : H X Y) (g : H Y Z) => CategoryTheory.CategoryStruct.comp f g
    let q : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
      (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))
    ∀ (X : O) (G : ∀ Y : O, AddCommGroup (H Y X)),
    AlgebraicGeometry.LocallyOfFiniteType X.hom →
    (∀ (Y Z : O) (f : H Y Z) (u v : H Z X),
      m f (@Add.add _ (G Z).toAdd u v) = @Add.add _ (G Y).toAdd (m f u) (m f v)) →
    letI : AddCommGroup (H q X) := G q
    ∀ (p r : ℕ) [Fact (Nat.Prime p)], 1 ≤ r →
    Set.encard {x : H q X | p • x = 0} = ((p^r : ℕ) : ENat) →
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧ IsGalois K L ∧
      (Module.finrank K L ∣ ∏ j : Fin r, (p^r - p^j.val)) ∧
      let B : O := CategoryTheory.Over.mk (AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap K L)))
      ∃ v : H q B, v.left = AlgebraicGeometry.Spec.map
        (CommRingCat.ofHom (algebraMap L (AlgebraicClosure K))) ∧
        ∀ h : H q q, m h v = v →
          ∀ x : H q X, p • x = 0 → m h x = x) := by
  classical
  intro K _ _ S O H m q X G hX hadd p r hp hr hcard
  let : AddCommGroup (q ⟶ X) := G q
  let A : AddSubgroup (q ⟶ X) := (nsmulAddMonoidHom (α := q ⟶ X) p).ker
  have fa : (A : Set (q ⟶ X)).Finite := Set.finite_of_encard_eq_coe hcard
  let _ : Finite A := fa
  let U := ULift.{1} ↥A
  have card : Nat.card U = p ^ r := by
    rw [Nat.card_congr (Equiv.ulift : U ≃ ↥A)]
    change Nat.card ↥(A : Set (q ⟶ X)) = _
    rw [Nat.card_coe_set_eq, Set.ncard_def]
    change {x : q ⟶ X | p • x = 0}.encard.toNat = _
    rw [hcard, ENat.toNat_natCast]
  have killed (x : U) : p • x = 0 := by
    apply ULift.ext
    apply Subtype.ext
    exact x.down.property
  let Γ := Gal(AlgebraicClosure K/K)
  let op (σ : Γ) : (q ⟶ X) →+ (q ⟶ X) :=
    AddMonoidHom.mk' (fun x => aut σ ≫ x) (hadd q q (aut σ))
  let act (σ : Γ) (x : U) : U :=
    ULift.up ⟨op σ x.down.val, by
      change p • op σ x.down.val = 0
      rw [← map_nsmul, show p • x.down.val = 0 from x.down.property, map_zero]⟩
  have act_mul (σ τ : Γ) (x : U) : act (σ*τ) x = act σ (act τ x) := by
    apply ULift.ext
    apply Subtype.ext
    change aut (σ*τ) ≫ x.down.val = aut σ ≫ aut τ ≫ x.down.val
    rw [aut_mul, Category.assoc]
  have act_one (x : U) : act 1 x = x := by
    apply ULift.ext
    apply Subtype.ext
    change aut 1 ≫ x.down.val = x.down.val
    rw [aut_one, Category.id_comp]
  let ρ : Γ →* Equiv.Perm U :=
    { toFun := fun σ => {
        toFun := act σ
        invFun := act σ⁻¹
        left_inv := fun x => by rw [← act_mul, inv_mul_cancel, act_one]
        right_inv := fun x => by rw [← act_mul, mul_inv_cancel, act_one] }
      map_one' := Equiv.Perm.ext act_one
      map_mul' := fun σ τ => Equiv.Perm.ext (act_mul σ τ) }
  have hρ (σ : Γ) (x y : U) : ρ σ (x+y) = ρ σ x + ρ σ y := by
    apply ULift.ext
    apply Subtype.ext
    exact map_add (op σ) x.down.val y.down.val
  obtain ⟨L,hL,_,v,hv,all⟩ := Conjectures.Erdos.MerelFinitePointModel K X hX fa.toFinset
  have sub : L.fixingSubgroup ≤ ρ.ker := by
    intro σ hσ
    have hv' : v = incl L := Over.OverMorphism.ext hv
    apply MonoidHom.mem_ker.mpr
    apply Equiv.Perm.ext
    intro x
    apply ULift.ext
    apply Subtype.ext
    change aut σ ≫ x.down.val = x.down.val
    obtain ⟨y,hy⟩ := all x.down.val (fa.mem_toFinset.mpr x.down.property)
    change v ≫ y = x.down.val at hy
    rw [← hy, ← Category.assoc, hv', (fixes L σ).mpr hσ]
  let M := IntermediateField.fixedField ρ.ker
  obtain ⟨hM,gal,heq,dvd⟩ := Conjectures.Erdos.MerelActionKernelIndex K p r hr U card killed
    ρ hρ ⟨L,hL,sub⟩
  refine ⟨M,hM,gal,dvd,incl M,rfl,?_⟩
  intro h hh x hx
  obtain ⟨σ,rfl⟩ := aut_surjective (K := K) h
  have hσ : σ ∈ M.fixingSubgroup := (fixes _ _).mp hh
  have hk : σ ∈ ρ.ker := heq ▸ hσ
  have hz := Equiv.congr_fun (MonoidHom.mem_ker.mp hk) (ULift.up ⟨x,hx⟩ : U)
  exact congrArg (fun z : U => z.down.val) hz
