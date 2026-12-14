import Conjectures.Erdos.MerelRosatiAnnihilator.MrDescentStep
import Conjectures.Erdos.MerelRosatiAnnihilator.MrRestrict
import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeo

open CategoryTheory AlgebraicGeometry
open MerelFD

namespace MrBridge

noncomputable section

variable {K : Type} [Field K] {X : Over (Spec (.of K))}
  (G : ∀ Y : Over (Spec (.of K)), AddCommGroup (Y ⟶ X))
  (hX : IsAV X G)


variable [Fintype K]

/-- Factor the degree polynomial through every finite étale difference.
The geometric-point count supplies a relation without a Tate module. -/
theorem degree_factor {g : ℕ} (hg : 1 ≤ g) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F)
    (hc : ∀ f : X ⟶ X, F ≫ f = f ≫ F) :
    letI := G X
    ∃ P : Polynomial ℤ, P.Monic ∧ ∀ n : ℕ, n.Coprime (Fintype.card K) →
      ∃ u, (0 : X ⟶ X) ≫ u = 0 ∧
        n • u - (pre G hX F) u = orbit (pre G hX F) (𝟙 X) P := by
  classical
  let _ := G X
  let _ := G (testObj K)
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  obtain ⟨P,hm,_,hp⟩ := Conjectures.Erdos.MerelFrobeniusDegree K g hg X G hX hdim F hF
  obtain ⟨T,ht⟩ := frobActs G hX (End.of F) hF
  have hact (x : testObj K ⟶ X) : x ≫ F = T x := by
    have h := ht 1 x
    rw [pow_one, pow_one] at h
    exact h
  refine ⟨P, hm, ?_⟩
  intro n hn
  let d := n • (𝟙 X : X ⟶ X) - F
  have hde : IsFinite d.left ∧ Etale d.left :=
    Conjectures.Erdos.MerelFrobeniusEtale K g hg X G hX hdim F hF n hn
  have hfin := hde.1
  have het := hde.2
  have hsur : Surjective d.left := MrDesc.onto hX.2.2.1 d
  have : GeometricallyConnected X.hom := hX.2.2.1
  have : ConnectedSpace X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := X.hom)
  let y := Classical.arbitrary (↥X.left)
  have hcard := pointRank hX.2.2.1 d hde y (0 : testObj K ⟶ X)
  refine divide G hX F hc P n hfin het hsur ?_
  apply MrDesc.descend d
  exact fibers G hX F hc P n (d.left.finrank y) (hp n hn y) T hact hcard

include hX in
theorem solve {g : ℕ} (hg : 1 ≤ g) (hdim : topologicalKrullDim X.left = g)
    (F : X ⟶ X) (hF : FrobLocal.FrobOnPoints F) :
    letI := G (testObj K)
    ∃ Q : Polynomial ℤ, Q.Monic ∧ (∀ x : testObj K ⟶ X,
      (∑ i ∈ Q.support, Q.coeff i • ((fun z : testObj K ⟶ X => z ≫ F)^[i] x)) = 0) ∧
        ∀ z : ℂ, Polynomial.aeval z Q = 0 → ‖z‖ = Real.sqrt (Fintype.card K : ℝ) := by
  classical
  let _ := G X
  let _ := G (testObj K)
  have : IsProper X.hom := hX.1
  have : Smooth X.hom := hX.2.1
  have hc := MrDesc.central F hF
  obtain ⟨P,hm,hd⟩ := degree_factor G hX hg hdim F hF hc
  obtain ⟨B,h0,hn,hp,he,hpa,hq⟩ := MrGeo.geometry G hX hg hdim F hF
  have hs (x : X ⟶ X) (hx : (0 : X ⟶ X) ≫ x = 0) :
      B (pre G hX F x) = (Fintype.card K : ℤ) * B x := by
    change B (F ≫ x) = _
    rw [hc, hq x hx]
  obtain ⟨Q,hQ,hz,hr⟩ := restrict (pre G hX (0 : X ⟶ X)) (pre G hX F) (𝟙 X)
    (zero_rule G hX F hc) (Category.comp_id (0 : X ⟶ X)) B (Fintype.card K)
    Fintype.card_pos h0 hn hp he hpa hs P hm hd
  refine ⟨Q, hQ, ?_, hr⟩
  intro x
  rw [← apply_orbit G hX F hc Q x, hz]
  exact (pre G hX x).map_zero

end
end MrBridge
