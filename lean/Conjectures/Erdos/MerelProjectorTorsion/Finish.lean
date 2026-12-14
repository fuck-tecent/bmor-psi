import Mathlib
import Conjectures.Erdos.MerelProjectorTorsion.Dimension

namespace MerelProjNorm
open CategoryTheory AlgebraicGeometry

variable {k : Type} [Field k] [NumberField k]
variable {X Y Z : Over (Spec (CommRingCat.of k))} {n : ℕ}

set_option maxHeartbeats 3000000 in
lemma finish (P : Diagram X Y Z n) [Surjective P.r.left] (hn : 1 ≤ n)
    (hX : Good X P.G) (hY : Good Y P.H) (hZ : Good Z P.D)
    {g b c : ℕ} (hg : 1 ≤ g) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hx : topologicalKrullDim X.left = g) (hy : topologicalKrullDim Y.left = b)
    (hz : topologicalKrullDim Z.left = c) :
    ∃ (W : Over (Spec (CommRingCat.of k))) (D : GroupLaw W), Good W D ∧
      topologicalKrullDim W.left = (g-b : ℕ) ∧ tors X P.G ≤ tors Y P.H * tors W D := by
  have _ : IsProper X.hom := hX.1
  have _ : IsProper Y.hom := hY.1
  have _ : IsProper Z.hom := hZ.1
  have _ : Smooth X.hom := hX.2.1
  have _ : Smooth Y.hom := hY.2.1
  have _ : Smooth Z.hom := hZ.2.1
  have _ : GeometricallyConnected X.hom := hX.2.2.1
  have _ : GeometricallyConnected Y.hom := hY.2.2.1
  have _ : GeometricallyConnected Z.hom := hZ.2.2.1
  have _ : IsProper P.r.left := over_proper P.r
  have _ : IsClosedImmersion P.i.left := P.ci
  have _ : Mono P.i := Over.mono_of_mono_left P.i
  have mX : IsFinite P.mX.left ∧ Etale P.mX.left ∧ Surjective P.mX.left :=
    multiplication hX hg hx hn
  have mZ : IsFinite P.mZ.left ∧ Etale P.mZ.left ∧ Surjective P.mZ.left :=
    multiplication hZ hc hz hn
  have _ : IsFinite P.mX.left := mX.1
  have _ : Etale P.mX.left := mX.2.1
  have _ : Surjective P.mX.left := mX.2.2
  have _ : IsFinite P.mZ.left := mZ.1
  have _ : Etale P.mZ.left := mZ.2.1
  have _ : Surjective P.mZ.left := mZ.2.2
  have _ : Etale P.mY.left := (multiplication hY hb hy hn).2.1
  obtain ⟨D,hW,hq,hqs,hql,hd,hk⟩ := P.quotient
  have hw : topologicalKrullDim P.W.left = c := hd.trans hz
  obtain ⟨he,hu⟩ := measure hX hY hW hg hb hc hx hy hw P.i P.hi P.q hq hk
  refine ⟨P.W,D,hW,?_,hu⟩
  rw [show g-b = c by omega]
  exact hw

end MerelProjNorm
