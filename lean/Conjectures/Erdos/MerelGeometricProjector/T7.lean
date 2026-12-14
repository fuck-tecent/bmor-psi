import Mathlib
import Conjectures.Erdos.MerelGeometricProjector.T0
import Conjectures.Erdos.MerelGeometricProjector.D11

namespace MGPAuxMerelDifferential.Trace

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MGPAuxMerelProjNorm TopologicalSpace

noncomputable section

variable {K E Ω C : Type} [Field K] [Field E] [Field Ω] [Field C]

abbrev Emb (a : CommRingCat.of K ⟶ CommRingCat.of E)
    (s : CommRingCat.of K ⟶ CommRingCat.of Ω) :=
  {σ : CommRingCat.of E ⟶ CommRingCat.of Ω // a ≫ σ = s}

variable {a : CommRingCat.of K ⟶ CommRingCat.of E}
    {s : CommRingCat.of K ⟶ CommRingCat.of Ω}

lemma emb_finite [IsAlgClosed Ω]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (hf : a.hom.EssFiniteType) (s : CommRingCat.of K ⟶ CommRingCat.of Ω) :
    Finite (Emb a s) := by
  let _ := a.hom.toAlgebra
  let _ := s.hom.toAlgebra
  have _ : Algebra.IsAlgebraic K E := ha
  have _ : Algebra.EssFiniteType K E := hf
  have _ : Finite (E →ₐ[K] Ω) := finite_embeddings
  let c : Emb a s → E →ₐ[K] Ω := fun t =>
    ⟨t.val.hom, fun x => congrArg (fun f => f x) t.property⟩
  apply Finite.of_injective c
  intro f g h
  exact Subtype.ext (CommRingCat.hom_ext (congrArg AlgHom.toRingHom h))

lemma emb_lift [IsAlgClosed C]
    (hs : let _ := s.hom.toAlgebra; Algebra.IsAlgebraic K Ω)
    (h : CommRingCat.of K ⟶ CommRingCat.of C) :
    ∃ j : CommRingCat.of Ω ⟶ CommRingCat.of C, s ≫ j = h := by
  let _ := s.hom.toAlgebra
  let _ := h.hom.toAlgebra
  have _ : Algebra.IsAlgebraic K Ω := hs
  let j : Ω →ₐ[K] C := IsAlgClosed.lift
  exact ⟨CommRingCat.ofHom j.toRingHom, CommRingCat.hom_ext (RingHom.ext j.commutes)⟩

lemma emb_factor [IsAlgClosed Ω]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C)
    (ρ : CommRingCat.of E ⟶ CommRingCat.of C) (hρ : a ≫ ρ = s ≫ j) :
    ∃ σ : Emb a s, σ.val ≫ j = ρ := by
  let _ := a.hom.toAlgebra
  let _ := s.hom.toAlgebra
  let _ := j.hom.toAlgebra
  let _ := (s ≫ j).hom.toAlgebra
  have _ : IsScalarTower K Ω C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : Algebra.IsAlgebraic K E := ha
  let g : E →ₐ[K] C := ⟨ρ.hom,fun x => congrArg (fun f => f x) hρ⟩
  obtain ⟨q,hq⟩ := coord_factor j ρ (by
    intro x
    have hi : IsAlgebraic Ω (g x) :=
      IsAlgebraic.tower_top Ω (IsAlgebraic.algHom g (Algebra.IsAlgebraic.isAlgebraic x))
    obtain ⟨b,hb⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := Ω) (K := integralClosure Ω C)).2 (⟨g x,hi.isIntegral⟩ : integralClosure Ω C)
    exact ⟨b,congrArg Subtype.val hb⟩)
  have _ : Mono j := ConcreteCategory.mono_of_injective j j.hom.injective
  exact ⟨⟨q,by rw [← cancel_mono j,Category.assoc,hq,hρ]⟩,hq⟩

lemma emb_permutation [IsAlgClosed Ω] [Finite (Emb a s)]
    (ha : let _ := a.hom.toAlgebra; Algebra.IsAlgebraic K E)
    (j : CommRingCat.of Ω ⟶ CommRingCat.of C)
    (ρ : Emb a s → (CommRingCat.of E ⟶ CommRingCat.of C))
    (hρ : ∀ σ, a ≫ ρ σ = s ≫ j)
    (hinj : Function.Injective ρ) :
    ∃ e : Equiv.Perm (Emb a s), ∀ σ, (e σ).val ≫ j = ρ σ := by
  choose f hf using fun σ => emb_factor ha j (ρ σ) (hρ σ)
  have hi : Function.Injective f := by
    intro x y he
    apply hinj
    rw [← hf x,← hf y,he]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),hf⟩

end
end MGPAuxMerelDifferential.Trace
