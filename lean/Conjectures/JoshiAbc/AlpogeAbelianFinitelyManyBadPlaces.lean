import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Assemble
import Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces.Descend

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsLocalRing

namespace AbelianBadPlaces

theorem hM_holds : ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    (A : Grp (Over (Spec (.of K)))), IsProper A.X.hom → GeometricallyIntegral A.X.hom →
      Nonempty (GoodModel K A) := by
  intro K _ A hp hgi
  obtain ⟨a, ha, κ, hι, G0, gh, hlft, hqc, hsep, j, hpb, hext0⟩ := model_object K A
  obtain ⟨b, hb, G, hG, hC, κ', ρ, j', hι', hpbρ, hjρ, hj', hmul, hone⟩ :=
    descend_group K A a ha κ hι G0 gh j hpb
  exact goodModel_of_descent K A a ha κ hι G0 gh j hpb hext0 b hb G κ' ρ j' hι' hpbρ hjρ hj'
    hmul hone

end AbelianBadPlaces

theorem Conjectures.JoshiAbc.AlpogeAbelianFinitelyManyBadPlaces : (let specMap : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → (AlgebraicGeometry.Spec (CommRingCat.of S) ⟶ AlgebraicGeometry.Spec (CommRingCat.of R)) := (fun {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) => AlgebraicGeometry.Spec.map (CommRingCat.ofHom i));
let Point : ∀ {F : Type} [Field F] {R : Type} [CommRing R] (_A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of F)))), (F →+* R) → Type := (fun {F : Type} [Field F] {R : Type} [CommRing R] (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of F)))) (i : F →+* R) => CategoryTheory.Over.mk (specMap i) ⟶ A.X);
let arithmeticAction : ∀ {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of K)))) (_s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ), (∀ x : K, _s x = x) → Point A (algebraMap K (AlgebraicClosure ℚ)) → Point A (algebraMap K (AlgebraicClosure ℚ)) := (fun {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of K)))) (s : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hs : ∀ x : K, s x = x) (P : Point A (algebraMap K (AlgebraicClosure ℚ))) => CategoryTheory.CategoryStruct.comp (CategoryTheory.Over.homMk (specMap (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)) (Eq.trans (Eq.trans (Eq.symm (AlgebraicGeometry.Spec.map_comp (CommRingCat.ofHom (algebraMap K (AlgebraicClosure ℚ))) (CommRingCat.ofHom (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ)))) (congrArg AlgebraicGeometry.Spec.map (Eq.symm (CommRingCat.ofHom_comp (algebraMap K (AlgebraicClosure ℚ)) (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ))))) (congrArg (fun f : K →+* AlgebraicClosure ℚ => AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)) (RingHom.ext hs : (s : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).comp (algebraMap K (AlgebraicClosure ℚ)) = algebraMap K (AlgebraicClosure ℚ)))) : CategoryTheory.Over.mk (specMap (algebraMap K (AlgebraicClosure ℚ))) ⟶ CategoryTheory.Over.mk (specMap (algebraMap K (AlgebraicClosure ℚ)))) P);
let Q := AlgebraicClosure ℚ;
let Ground := IntermediateField ℚ Q;
let integers := (fun (K : Ground) => NumberField.RingOfIntegers K);
let Place := (fun (K : Ground) => IsDedekindDomain.HeightOneSpectrum (integers K));
let good := (fun {K : Ground} (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)))) (w : Place K) => letI : Monoid (Point A (algebraMap K Q)) := CategoryTheory.Hom.monoid; ∀ (s : Q ≃ₐ[ℚ] Q) (hs : ∀ x : K, s x = x), (∃ (p : ℕ) (_ : Fact p.Prime) (e : Q →+* PadicAlgCl p), (∀ z : integers K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Q)‖ < 1) ∧ ∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → ∀ (n : ℕ) (P : Point A (algebraMap K Q)), (n : integers K) ∉ w.asIdeal → P ^ n = 1 → arithmeticAction A s hs P = P);
(∀ (K : Ground) [NumberField K] (A : CategoryTheory.Grp (CategoryTheory.Over (AlgebraicGeometry.Spec (.of K)))) (_ : AlgebraicGeometry.IsProper A.X.hom) (hi : AlgebraicGeometry.GeometricallyIntegral A.X.hom), (∃ S : Finset (Place K), ∀ w ∉ S, good A w))) :=
  AbelianBadPlaces.final_of_model AbelianBadPlaces.hM_holds

