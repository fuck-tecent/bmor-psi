import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeoScore
import Conjectures.Erdos.MerelFrobeniusDegree.D14

/-!
The cube identity gives the parallelogram law for arbitrary pointed
endomorphisms. The scale law only uses the equation for the pullback
of the descended divisor, so no dominance hypothesis on f is needed.
-/

open CategoryTheory AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization

noncomputable section
namespace MrGeo

variable {K : Type} [Field K] [IsAlgClosed K]
    {A : Over (Spec (.of K))} [IsProper A.hom] [IrreducibleSpace A.left]
    (G : PointLaw A) {g : ℕ} (hg : 1 ≤ g) (hdim : topologicalKrullDim A.left = g)
    (E : Movable A.left)

theorem cost_even (hE : Avoids G E.val) {L : GermLine A.left} (hs : SymmetricPair G L E.val)
    (f : A ⟶ A) (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0) :
    let _ := G.group A
    cost G hg hdim E (-f) = cost G hg hdim E f := by
  let _ := G.group A
  dsimp only [cost]
  rw [pulled_neg G E hE hs f hf]

theorem cost_scale (hE : Avoids G E.val) {q : ℕ} {F : A ⟶ A}
    (hF : E.val.comap F.left = E.val ^ q)
    (f : A ⟶ A) (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0) :
    cost G hg hdim E (f ≫ F) = (q:ℤ) * cost G hg hdim E f := by
  have hp : pulled E (f ≫ F) = pulled E f ^ q := by
    apply pulled_of_eq
    change E.val.comap (f.left ≫ F.left) = (pulled E f).val ^ q
    rw [Scheme.IdealSheafData.comap_comp, hF, comap_pow, pulled_eq G E hE hf]
  unfold cost
  rw [hp, score_pow]

theorem cost_parallelogram (hE : Avoids G E.val)
    {L : GermLine A.left} (hs : SymmetricPair G L E.val)
    (f t : A ⟶ A)
    (hp : let _ := G.group A
          Trivial ((linePull (f+t).left L * linePull (f-t).left L) /
            (linePull f.left L * linePull f.left L * (linePull t.left L * linePull t.left L))))
    (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0)
    (ht : let _ := G.group A; (0 : A ⟶ A) ≫ t = 0) :
    let _ := G.group A
    cost G hg hdim E (f+t) + cost G hg hdim E (f-t) =
      2 * cost G hg hdim E f + 2 * cost G hg hdim E t := by
  let _ := G.group A
  let z : (A ⟶ A) →+ (A ⟶ A) :=
    AddMonoidHom.mk' (fun u => (0 : A ⟶ A) ≫ u) (G.natural _ _ _)
  have hf' : z f = 0 := hf
  have ht' : z t = 0 := ht
  have hr (u : A ⟶ A) (hu : z u = 0) :
      Represents (linePull u.left L) (pulled E u).val := by
    rw [pulled_eq G E hE (f:=u) hu]
    exact represents_comap _ hs.1
  have hh : Nonempty (Pencil (pulled E (f+t) * pulled E (f-t)).val
      (pulled E f * pulled E f * (pulled E t * pulled E t)).val) :=
    pencil_of_trivial hp
      (represents_mul (hr (f+t) (by rw [map_add,hf',ht',add_zero]))
        (hr (f-t) (by rw [map_sub,hf',ht',sub_zero])))
      (represents_mul (represents_mul (hr f hf') (hr f hf'))
        (represents_mul (hr t ht') (hr t ht')))
  have he := score_pencil G hg hdim E (D := pulled E (f+t) * pulled E (f-t))
    (T := pulled E f * pulled E f * (pulled E t * pulled E t)) hh
  simp only [score_mul] at he
  dsimp only [cost]
  rw [two_mul, two_mul]
  exact he

end MrGeo
end
