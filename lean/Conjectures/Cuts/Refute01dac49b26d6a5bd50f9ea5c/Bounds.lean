import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.LocalHeights
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Geometry
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith02
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith09
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith03
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith04
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith06
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith07
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith08
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith11

-- Section Upper213
section
/- Apply the bounded-degree criterion separately to each projection. Both
   projections use the same family of local number fields and height scales. -/
noncomputable section
namespace RationalDistance
open Filter Module Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Fields
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC

variable {B : Type} {F : B → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] {n : ℕ}
  {u : Ultrafilter B} {z w : ∀ i, Fin n → F i}

private lemma rationalBase {K : Type} [Field K] (x : Fin n → K)
    {a b : Algebra ℚ K} (h : @FreeTuple n K _ a x) : @FreeTuple n K _ b x := by
  cases Subsingleton.elim a b
  exact h

lemma upper213 (criterion : BoundedDegreeJacobianBound)
    (deg : ∀ i, finrank ℚ (F i) = 2) (d : DenseTuple u z)
    (hz : ∀ i, Function.Injective (full (z i))) {H : B → ℝ}
    (lim : Tendsto H u atTop) (bound : ∀ i j, height (z i j) ≤ H i) :
    ∀ᶠ i in u, Appropriate (H i / 1000000) (z i) := by
  classical
  let x := generators n
  have free : FreeTuple x := rationalBase x (generic_free n)
  letI : Algebra.EssFiniteType ℚ (Func n) := free.essential
  obtain ⟨E,e⟩ := free.specialize d
  have he : IsEval u E := ⟨e.zero,e.one,e.add,e.mul⟩
  have hx := e.injective hz
  let b := kaehlerBasis free.basis
  have det (p : Frame n) :
      jac x p = b.det (fun j => dlog ℚ (frameEntry x p j)) :=
    detJac x b (kaehlerBasis_apply free.basis) p
  have heights := (fieldHeightRules (F:=F)).frac lim bound free e
  have up := criterion he ⟨2,fun i => (deg i).le⟩ lim heights b (frameEntry x)
    (frame_ne hx) (jac x) det (jac_ne hx) (ε:=1/1000000) (by norm_num)
  filter_upwards [up,e.chart hx] with i hi ex
  intro p
  have a := hi p
  have eJ (v : Place (F i)) := (ex (p v)).1
  have ef (v : Place (F i)) : (fun j => E (frameEntry x (p v) j) i) = frameEntry (z i) (p v) :=
    funext (ex (p v)).2
  simp_rw [eJ,ef] at a
  rw [show 1/1000000 * H i = H i / 1000000 by ring] at a
  exact a

lemma noFamily (criterion : BoundedDegreeJacobianBound) (hn : n+2 = 10000)
    (deg : ∀ i, finrank ℚ (F i) = 2) (d : DenseTuple u z) (e : DenseTuple u w)
    (h : ∀ i, Twins (full (z i)) (full (w i))) : False := by
  let H (i : B) := diameter (z i)+diameter (w i)
  let j : Fin n := ⟨0,by omega⟩
  have lim : Tendsto H u atTop := d.escape h j (fieldHeightRules (F:=F)) archLogPos
    (ratCut F) (fun i => add_le_add (height_coord _ _) (height_coord _ _))
  have left := upper213 criterion deg d (fun i => (h i).left) lim
    (fun i k => (height_coord _ _).trans (le_add_of_nonneg_right (projectiveHeight_nonneg _)))
  have right := upper213 criterion deg e (fun i => (h i).right) lim
    (fun i k => (height_coord _ _).trans (le_add_of_nonneg_left (projectiveHeight_nonneg _)))
  obtain ⟨i,⟨a,b⟩,lt⟩ := ((left.and right).and
    (lim.eventually (eventually_gt_atTop (1000000000000000000 * log 2)))).exists
  exact lt.not_ge (heightCollapse hn (deg i) (h i) a b)

theorem boundedPlane (criterion : BoundedDegreeJacobianBound) (g : UnboundedPlane) : False := by
  obtain ⟨f⟩ := g.generic (n:=9998) ⟨0,by decide⟩
  letI : ∀ i, NumberField (f.fields i) := f.nf
  exact noFamily (F:=fun i => f.fields i) (u:=f.u) criterion rfl f.dim f.primary f.dual f.good

end RationalDistance
end
end

-- Section Bridge213
section
/- Specialization of the argument of RationalReduction in OpenAI math,
   commit 0a7d702ba75db81ba09de7600adeefcd637588c1 (Apache-2.0).
   Only the bounded-degree Jacobian criterion is used here. -/
namespace RationalDistance
open OAI.NumberTheory.Vojta.Geometry

theorem jacobianCriterion : ArithmeticJacobian.BoundedDegreeJacobianBound :=
  have rat : Boundary.RationalLogJacobianBound := Boundary.rational Jacobian.integerJacobianBound
  have ten : TensorBound := tensorBound InvariantTheory.tensorPrinciple dlogIsometry
  ArithmeticJacobian.boundedDegreeJacobianBound dlogIsometry (arithLimitTheorem rat) ten

end RationalDistance
end
