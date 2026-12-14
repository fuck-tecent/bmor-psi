import Mathlib
import Conjectures.Erdos.MerelFrobeniusDegree.R02
import Conjectures.Erdos.MerelFrobeniusEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace MrDesc

noncomputable abbrev q (K : Type) [Field K] : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

variable {K : Type} [Field K] {X : Over (Spec (CommRingCat.of K))} [IsProper X.hom]

/- The geometric-point detection argument is adapted from andyblocker,
   CGandGameEngineLearner/goldbach-proofs, commit d898b8fcf10700d0a2eadb2698a2d9e7edf70f85,
   lean/Conjectures/Erdos/MerelFrobeniusEtale.lean, lines 158–196. Apache-2.0. -/
private lemma detect {P : Scheme.{0}} [AlgebraicGeometry.IsReduced P]
    (p : P ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    (u v : P ⟶ X.left) (h : u ≫ X.hom = v ≫ X.hom)
    (H : ∀ c : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ P,
      c ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) →
      c ≫ u = c ≫ v) : u = v := by
  have : JacobsonSpace ↥P := LocallyOfFiniteType.jacobsonSpace p
  refine ext_of_fromSpecResidueField_eq u v X.hom (closedPoints P)
    (dense_iff_closure_eq.mpr closure_closedPoints) ?_ h
  intro x hx
  change IsClosed {x} at hx
  let a := Spec.preimage (P.fromSpecResidueField x ≫ p)
  have ha : a.hom.IsIntegral := by
    rw [← IsIntegralHom.SpecMap_iff]
    dsimp only [a]
    rw [Spec.map_preimage]
    have : IsFinite (P.fromSpecResidueField x ≫ p) := by
      rw [isClosed_singleton_iff_isClosedImmersion] at hx
      rw [isFinite_iff_locallyOfFiniteType_of_jacobsonSpace]
      infer_instance
    infer_instance
  let _ : Algebra K (P.residueField x) := a.hom.toAlgebra
  have _ : Algebra.IsIntegral K (P.residueField x) := ⟨fun z => ha z⟩
  let i : P.residueField x →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let b : P.residueField x ⟶ CommRingCat.of (AlgebraicClosure K) := CommRingCat.ofHom i.toRingHom
  have hb : a ≫ b = CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)) := by
    ext t
    exact i.commutes t
  have _ : Surjective (Spec.map b) := by
    apply (surjective_iff _).mpr
    intro y
    exact ⟨Classical.arbitrary _,Subsingleton.elim _ _⟩
  have _ : Epi (Spec.map b) := Flat.epi_of_flat_of_surjective _
  have hc : (Spec.map b ≫ P.fromSpecResidueField x) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) := by
    rw [Category.assoc,← hb,Spec.map_comp]
    exact congrArg (fun z => Spec.map b ≫ z) (Spec.map_preimage _).symm
  rw [← cancel_epi (Spec.map b)]
  simpa only [Category.assoc] using H _ hc

variable [Fintype K] [Smooth X.hom]

theorem descend (d p : X ⟶ X) [IsFinite d.left] [Etale d.left] [Surjective d.left]
    (h : ∀ x y : q K ⟶ X, x ≫ d = y ≫ d → x ≫ p = y ≫ p) :
    ∃ u : X ⟶ X, d ≫ u = p := by
  let a := pullback.fst d.left d.left
  let b := pullback.snd d.left d.left
  have hd : a ≫ d.left = b ≫ d.left := pullback.condition
  have hab : a ≫ X.hom = b ≫ X.hom := by
    rw [← Over.w d, ← Category.assoc, hd, Category.assoc]
  have : Smooth (a ≫ X.hom) := by unfold a; infer_instance
  have : AlgebraicGeometry.IsReduced (pullback d.left d.left) :=
    MerelFD.Rigidity.reduced_of_smooth (a ≫ X.hom) (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  have hpair : a ≫ p.left = b ≫ p.left := by
    apply detect (X := X) (a ≫ X.hom)
    · rw [Category.assoc, Category.assoc, Over.w, hab]
    · intro c hc
      let x : q K ⟶ X := Over.homMk (c ≫ a) (by rw [Category.assoc]; exact hc)
      let y : q K ⟶ X := Over.homMk (c ≫ b) (by rw [Category.assoc, ← hab]; exact hc)
      have he : x ≫ d = y ≫ d := by
        apply Over.OverMorphism.ext
        change (c ≫ a) ≫ d.left = (c ≫ b) ≫ d.left
        rw [Category.assoc, hd, Category.assoc]
      rw [← Category.assoc, ← Category.assoc c b]
      exact congrArg (fun v : q K ⟶ X => v.left) (h x y he)
  obtain ⟨u, hu⟩ := IsRegularEpi.exists_of_isKernelPair d.left
    (IsKernelPair.of_hasPullback d.left) p.left hpair
  have hw : u ≫ X.hom = X.hom := by
    rw [← cancel_epi d.left, ← Category.assoc, hu, Over.w, Over.w]
  exact ⟨Over.homMk u hw, Over.OverMorphism.ext hu⟩

theorem central (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F) (f : X ⟶ X) :
    F ≫ f = f ≫ F := by
  have : AlgebraicGeometry.IsReduced X.left :=
    MerelFD.Rigidity.reduced_of_smooth X.hom (fun R _ _ _ => FrobLocal.smooth_reduced K R)
  apply Over.OverMorphism.ext
  apply detect (X := X) X.hom
  · rw [Over.w, Over.w]
  · intro c hc
    let x : q K ⟶ X := Over.homMk c hc
    let π := Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom K
      (AlgebraicClosure K)).toRingHom)
    have hx : c ≫ F.left = π ≫ c := hF x
    have hy : (c ≫ f.left) ≫ F.left = π ≫ c ≫ f.left := hF (x ≫ f)
    change c ≫ F.left ≫ f.left = c ≫ f.left ≫ F.left
    rw [← Category.assoc, hx, Category.assoc, ← hy, Category.assoc]

omit [Fintype K] [IsProper X.hom] [Smooth X.hom] in
theorem onto (hc : GeometricallyConnected X.hom) (d : X ⟶ X) [IsFinite d.left]
    [Etale d.left] : Surjective d.left := by
  have : ConnectedSpace X.left := GeometricallyConnected.connectedSpace_of_subsingleton X.hom
  have hr : IsClopen (Set.range d.left) :=
    ⟨d.left.isClosedMap.isClosed_range, d.left.isOpenMap.isOpen_range⟩
  exact ⟨Set.range_eq_univ.mp (hr.eq_univ (Set.range_nonempty _))⟩

end MrDesc
