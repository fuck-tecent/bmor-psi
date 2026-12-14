import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeoCut
import Conjectures.Erdos.MerelRosatiAnnihilator.MrGeoSeed
import Conjectures.Erdos.MerelFrobeniusDegree.D13

/-!
The numerical class of a divisor is tested against g-1 copies of the
symmetric ample divisor E. Only effective representatives with proper
support are used. The value on other maps is assigned by the unit ideal.
-/

open CategoryTheory AlgebraicGeometry
open MerelFD.Intersection MerelFD.Seesaw MerelFD.Polarization
open scoped Classical

noncomputable section
namespace MrGeo

variable {K : Type} [Field K] [IsAlgClosed K]
    {A : Over (Spec (.of K))} [IsProper A.hom] [IrreducibleSpace A.left]
    (G : PointLaw A) {g : ℕ} (hg : 1 ≤ g) (hdim : topologicalKrullDim A.left = g)
    (E : Movable A.left)

def score (D : Movable A.left) : ℤ :=
  topProduct G hdim.le (Function.update (fun _ => E) ⟨0,hg⟩ D)

theorem score_mul (D T : Movable A.left) :
    score G hg hdim E (D*T) = score G hg hdim E D + score G hg hdim E T := by
  unfold score
  rw [topProduct_mul,Nat.cast_add]

theorem score_one : score G hg hdim E 1 = 0 := by
  unfold score
  rw [topProduct_one,Nat.cast_zero]

theorem score_pow (D : Movable A.left) (n : ℕ) :
    score G hg hdim E (D^n) = (n:ℤ) * score G hg hdim E D := by
  induction n with
  | zero => rw [pow_zero,score_one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,score_mul,ih,Nat.cast_succ,add_mul,one_mul]

theorem score_pencil {D T : Movable A.left} (h : Nonempty (Pencil D.val T.val)) :
    score G hg hdim E D = score G hg hdim E T := by
  unfold score
  apply congrArg Nat.cast
  apply topProduct_pencil
  intro j
  rcases eq_or_ne j (⟨0,hg⟩ : Fin g) with rfl | he
  · rw [Function.update_self,Function.update_self]
    exact Or.inr h
  · rw [Function.update_of_ne he, Function.update_of_ne he]
    exact Or.inl rfl

def pulled (f : A ⟶ A) : Movable A.left :=
  if h : ((E.val.comap f.left).support : Set A.left) ≠ Set.univ
    then ⟨E.val.comap f.left, (movable_principal E).comap _, h⟩ else 1

omit [IsAlgClosed K] [IsProper A.hom] in
theorem pulled_of_eq {D : Movable A.left} {f : A ⟶ A} (h : E.val.comap f.left = D.val) :
    pulled E f = D := by
  have hs : ((E.val.comap f.left).support : Set A.left) ≠ Set.univ := by
    rw [h]
    exact movable_support D
  rw [pulled,dite_eq_left hs]
  exact Subtype.ext h

omit [IsAlgClosed K] [IsProper A.hom] in
theorem pulled_eq (hE : Avoids G E.val) {f : A ⟶ A}
    (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0) :
    (pulled E f).val = E.val.comap f.left := by
  let _ := G.group A
  have hs : ((E.val.comap f.left).support : Set A.left) ≠ Set.univ := by
    apply Set.nonempty_compl.mp
    let x : A.left := Classical.arbitrary _
    refine ⟨(0 : A ⟶ A).left x, ?_⟩
    rw [Scheme.IdealSheafData.support_comap]
    change ((0 : A ⟶ A) ≫ f).left x ∉ E.val.support
    rw [hf]
    exact hE x
  rw [pulled,dite_eq_left hs]

omit [IsAlgClosed K] [IsProper A.hom] in
theorem pulled_zero (hE : Avoids G E.val) :
    let _ := G.group A
    pulled E 0 = 1 := by
  let _ := G.group A
  apply pulled_of_eq
  change E.val.comap (0 : A ⟶ A).left = ⊤
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  apply TopologicalSpace.Closeds.ext
  exact Set.eq_empty_of_forall_notMem hE

omit [IsAlgClosed K] [IsProper A.hom] in
theorem pulled_neg (hE : Avoids G E.val) {L : GermLine A.left} (hs : SymmetricPair G L E.val)
    (f : A ⟶ A) (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0) :
    let _ := G.group A
    pulled E (-f) = pulled E f := by
  let _ := G.group A
  apply pulled_of_eq
  rw [pulled_eq G E hE hf, ← inversion_apply G f, Scheme.IdealSheafData.comap_comp, hs.2.2.2]

def cost (f : A ⟶ A) : ℤ := score G hg hdim E (pulled E f)

theorem cost_nonneg (f : A ⟶ A) : 0 ≤ cost G hg hdim E f := Int.natCast_nonneg _

theorem cost_zero (hE : Avoids G E.val) :
    let _ := G.group A
    cost G hg hdim E 0 = 0 := by
  let _ := G.group A
  dsimp only
  rw [cost, pulled_zero G E hE, score_one]

theorem cost_definite [AlgebraicGeometry.IsReduced A.left] (hE : Avoids G E.val)
    (ha : IsAffineOpen E.val.support.compl) (f : A ⟶ A)
    (hf : let _ := G.group A; (0 : A ⟶ A) ≫ f = 0)
    (hz : cost G hg hdim E f = 0) :
    let _ := G.group A
    f = 0 := by
  let _ := G.group A
  refine constant_zero G f hf E.val.support.compl ha ?_
  intro x hx
  have ht : ((pulled E f).val.support : Set A.left).Nonempty := by
    rw [pulled_eq G E hE hf, Scheme.IdealSheafData.support_comap]
    exact ⟨x,hx⟩
  have hp : 0 < cost G hg hdim E f := (Nat.cast_pos (α := ℤ)).mpr (mixed_pos G hg hdim E _ ha ht)
  exact hp.ne' hz

end MrGeo
end
