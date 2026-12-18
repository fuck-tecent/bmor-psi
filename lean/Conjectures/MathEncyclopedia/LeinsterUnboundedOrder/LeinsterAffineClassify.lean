import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineFlat
import Mathlib.Tactic.FinCases

namespace SelectionLeinster

open BigOperators Polynomial

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    [Module (ZMod 2) V] [Module (ZMod 2) Z]

abbrev CoordinateSubspace := Submodule (ZMod 2) ((ZMod 2 × Z) × V)

def FirstCoordinateZero (A : CoordinateSubspace (V := V) (Z := Z)) : Prop :=
  ∀ a ∈ A, a.1.1=0

def TwoLineCoordinates (A : CoordinateSubspace (V := V) (Z := Z)) : Prop :=
  ∃ z z' : Z, ∃ p q : V, ((1,z),p) ∈ A ∧ ((1,z'),q) ∈ A ∧ z≠z'

def IsAffineLine (A : CoordinateSubspace (V := V) (Z := Z)) : Prop :=
  ∃ z : Z, (∀ a ∈ A, a.1.2=a.1.1•z) ∧ ∃ p : V, ((1,z),p) ∈ A

lemma binary_zero_or_one (ξ : ZMod 2) : ξ=0 ∨ ξ=1 := by
  fin_cases ξ
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem coordinate_subspace_trichotomy (A : CoordinateSubspace (V := V) (Z := Z)) :
    FirstCoordinateZero A ∨ TwoLineCoordinates A ∨ IsAffineLine A := by
  classical
  by_cases hzero : FirstCoordinateZero A
  · exact Or.inl hzero
  by_cases htwo : TwoLineCoordinates A
  · exact Or.inr (Or.inl htwo)
  right; right
  obtain ⟨a,ha,hξ⟩ : ∃ a ∈ A, a.1.1≠0 := by
    unfold FirstCoordinateZero at hzero
    push Not at hzero
    exact hzero
  have hξ1 : a.1.1=1 := (binary_zero_or_one a.1.1).resolve_left hξ
  have ha1 : ((1,a.1.2),a.2) ∈ A := by simpa only [← hξ1,Prod.mk.eta] using ha
  refine ⟨a.1.2,?_,a.2,ha1⟩
  intro b hb
  rcases binary_zero_or_one b.1.1 with hb0 | hb1
  · have hab := A.add_mem hb ha1
    have hab1 : ((1,b.1.2+a.1.2),b.2+a.2) ∈ A := by
      have he : b+((1,a.1.2),a.2)=((1,b.1.2+a.1.2),b.2+a.2) := by
        apply Prod.ext
        · apply Prod.ext
          · change b.1.1+1=1
            rw [hb0,zero_add]
          · rfl
        · rfl
      rwa [he] at hab
    have he : b.1.2+a.1.2=a.1.2 := by
      by_contra hn
      exact htwo ⟨b.1.2+a.1.2,a.1.2,b.2+a.2,a.2,hab1,ha1,hn⟩
    have he0 : b.1.2=0 := add_right_cancel (show b.1.2+a.1.2=0+a.1.2 by simpa only [zero_add] using he)
    simpa only [hb0,zero_smul] using he0
  · have hb1mem : ((1,b.1.2),b.2) ∈ A := by simpa only [← hb1,Prod.mk.eta] using hb
    have he : b.1.2=a.1.2 := by
      by_contra hn
      exact htwo ⟨b.1.2,a.1.2,b.2,a.2,hb1mem,ha1,hn⟩
    simpa only [hb1,one_smul] using he

theorem affine_line_representation_unique (z z' : Z)
    (L L' : NonemptyAffineSubspaces (V := V))
    (h : affineLineSubspace z L=affineLineSubspace z' L') : z=z' ∧ L=L' := by
  obtain ⟨p,hp⟩ := L.2
  have hm := (affineLineSubspace_one_mem z L p).mpr hp
  rw [h] at hm
  have hz : z=z' := by
    simpa only [one_smul] using (affineLineSubspace_mem z' L' 1 z p).mp hm |>.1
  refine ⟨hz,?_⟩
  subst z'
  apply (affineLineEquiv z).injective
  apply Subtype.ext
  exact h

noncomputable def affineLineSigmaEquiv :
    (Σ z : Z, NonemptyAffineSubspaces (V := V)) ≃
      {A : CoordinateSubspace (V := V) (Z := Z) // IsAffineLine A} :=
  Equiv.ofBijective (fun p => ⟨affineLineSubspace p.1 p.2,p.1,(affineToLineSubspace p.1 p.2).2⟩) (by
    constructor
    · intro p q hpq
      have h := affine_line_representation_unique p.1 q.1 p.2 q.2 (congrArg Subtype.val hpq)
      rcases p with ⟨z,L⟩
      rcases q with ⟨z',L'⟩
      dsimp only at h
      rcases h with ⟨rfl,rfl⟩
      rfl
    · intro A
      obtain ⟨z,hz,hp⟩ := A.2
      let B : SubspacesOverLine (V := V) z := ⟨A.1,hz,hp⟩
      refine ⟨⟨z,(affineLineEquiv z).symm B⟩,?_⟩
      apply Subtype.ext
      change affineLineSubspace z ((affineLineEquiv z).symm B)=A.1
      exact congrArg (fun B : SubspacesOverLine (V := V) z => B.1)
        ((affineLineEquiv z).apply_symm_apply B))

lemma affineLineSubspace_ne_bot (z : Z) (L : NonemptyAffineSubspaces (V := V)) :
    affineLineSubspace z L≠⊥ := by
  obtain ⟨p,hp⟩ := L.2
  intro h
  have hm := (affineLineSubspace_one_mem z L p).mpr hp
  rw [h,Submodule.mem_bot] at hm
  have hc := congrArg (fun a : ((ZMod 2 × Z) × V) => a.1.1) hm
  exact one_ne_zero hc

end SelectionLeinster
