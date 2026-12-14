import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Resolve
import Conjectures.Erdos.MerelProjectorTorsion.Count
import Conjectures.Erdos.MerelProjectorTorsion.Bound

namespace MerelProjNorm
open CategoryTheory AlgebraicGeometry

noncomputable section

variable {k : Type} [Field k] [NumberField k]
variable {X Y W : Over (Spec (CommRingCat.of k))}

abbrev rational (k : Type) [Field k] := Over.mk (𝟙 (Spec (CommRingCat.of k)))

def tors (X : Over (Spec (CommRingCat.of k))) (G : GroupLaw X) : ENat :=
  let _ := G (rational k)
  Set.encard {x : rational k ⟶ X | IsOfFinAddOrder x}

set_option maxHeartbeats 1800000 in
lemma measure {G : GroupLaw X} {H : GroupLaw Y} {D : GroupLaw W}
    (hX : Good X G) (hY : Good Y H) (hW : Good W D)
    {g b c : ℕ} (hg : 1 ≤ g) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hx : topologicalKrullDim X.left = g) (hy : topologicalKrullDim Y.left = b)
    (hw : topologicalKrullDim W.left = c)
    (i : Y ⟶ X) [Mono i] (hi : Linear H G i) (q : X ⟶ W) (hq : Linear G D q)
    [Surjective q.left] [LocallyOfFiniteType q.left]
    (hk : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
        let _ := G T
        let _ := D T
        x ≫ q = 0 ↔ ∃ y : T ⟶ Y, y ≫ i = x) :
    g = b+c ∧ tors X G ≤ tors Y H * tors W D := by
  let _ : ∀ U, AddCommGroup (U ⟶ X) := G
  let _ : ∀ U, AddCommGroup (U ⟶ Y) := H
  let _ : ∀ U, AddCommGroup (U ⟶ W) := D
  let A := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))
  let m : Y ⟶ Y := (2 : ℕ) • 𝟙 Y
  have hm : IsFinite m.left ∧ Etale m.left ∧ Surjective m.left :=
    multiplication hY hb hy (by decide : 1 ≤ 2)
  have _ : IsFinite m.left := hm.1
  have _ : Surjective m.left := hm.2.2
  have hd : Function.Surjective (fun y : A ⟶ Y => (2 : ℕ) • y) := by
    intro y
    obtain ⟨u,hu⟩ := surj_point m y
    exact ⟨u,(pre_n H hY.2.2.2 2 u).symm.trans hu⟩
  have inj (T : Over (Spec (CommRingCat.of k))) : Function.Injective (push H G hi T) :=
    fun _ _ he => (cancel_mono i).mp he
  refine ⟨?_,bound (push H G hi (rational k)) (push G D hq (rational k))
    (inj _) (hk _)⟩
  have h := count_exact (push H G hi A) (push G D hq A) (inj A) (surj_point q) (hk A) hd
  have h₁ : Set.encard {x : A ⟶ X | (2 : ℕ) • x = 0} =
      ((2 ^ (2*g) : ℕ) : ENat) := MPTLocal.torsion k g 2 hg (by decide) X G hX hx
  have h₂ : Set.encard {x : A ⟶ Y | (2 : ℕ) • x = 0} =
      ((2 ^ (2*b) : ℕ) : ENat) := MPTLocal.torsion k b 2 hb (by decide) Y H hY hy
  have h₃ : Set.encard {x : A ⟶ W | (2 : ℕ) • x = 0} =
      ((2 ^ (2*c) : ℕ) : ENat) := MPTLocal.torsion k c 2 hc (by decide) W D hW hw
  rw [h₁,h₂,h₃,← Nat.cast_mul,← pow_add] at h
  have hp : (2 : ℕ) ^ (2*g) = 2 ^ (2*b + 2*c) := Nat.cast_injective (R := ENat) h
  have hq' := (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hp
  omega

end
end MerelProjNorm
