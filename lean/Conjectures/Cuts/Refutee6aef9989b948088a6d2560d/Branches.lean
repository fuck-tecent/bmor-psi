import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.RootEx
import Conjectures.Cuts.Refutee6aef9989b948088a6d2560d.Shapes

namespace Ref939

variable {a b c : ℕ}

theorem Form.isSq (f : Form c) : IsSquare c ↔ f.v*f.z ≤ 1 := by
  refine ⟨?_,fun h => ⟨f.base,by rw [← pow_two]; exact (f.square h).symm⟩⟩
  intro s
  let y := f.z^3*f.w^3*f.v^2*f.u^2
  have eq : (f.v*f.z)*(y*y)=c := by
    refine Eq.trans ?_ f.eq
    unfold y
    ring
  have yp : 0 < y := by
    have := f.hu
    have := f.hv
    have := f.hw
    have := f.hz
    unfold y
    positivity
  have sq : IsSquare (f.v*f.z) :=
    IsSquare.of_mul_right (Nat.mul_pos yp yp).ne' (by rwa [eq]) ⟨y,rfl⟩
  have sf : Squarefree (f.v*f.z) :=
    f.sf.squarefree_of_dvd (mul_dvd_mul (dvd_mul_right _ _) (dvd_refl _))
  obtain ⟨x,hx⟩ := sq
  have one := Nat.isUnit_iff.mp (sf x (dvd_of_eq hx.symm))
  rw [hx,one]

theorem Sum.notSqFirst (s : Sum a b c) (hc : IsSquare c) : ¬ IsSquare a := by
  rintro ⟨t,he⟩
  obtain ⟨f⟩ := s.fc.canonical
  exact Roots.exclude (s.square_pair f (f.isSq.mp hc) ((pow_two t).trans he.symm))

theorem Sum.distinct_squares (s : Sum a b c) (h : 2^54 ≤ c) :
    (¬ IsSquare a ∨ ¬ IsSquare b) ∧
    (¬ IsSquare a ∨ ¬ IsSquare c) ∧ (¬ IsSquare b ∨ ¬ IsSquare c) := by
  refine ⟨?_,or_iff_not_imp_right.mpr fun hc => s.notSqFirst (not_not.mp hc),
    or_iff_not_imp_right.mpr fun hc => s.swap.notSqFirst (not_not.mp hc)⟩
  apply or_iff_not_imp_left.mpr
  intro ha hb
  obtain ⟨f⟩ := s.fa.canonical
  obtain ⟨g⟩ := s.fb.canonical
  exact h.not_gt (s.addends_sq f g (f.isSq.mp (not_not.mp ha)) (g.isSq.mp hb))

theorem Sum.twists (s : Sum a b c) (h : 2^54 ≤ c)
    (fa : Form a) (fb : Form b) (fc : Form c) :
    (1 < fa.v*fa.z ∨ 1 < fb.v*fb.z) ∧
    (1 < fa.v*fa.z ∨ 1 < fc.v*fc.z) ∧ (1 < fb.v*fb.z ∨ 1 < fc.v*fc.z) := by
  simpa only [fa.isSq,fb.isSq,fc.isSq,not_le] using s.distinct_squares h

end Ref939
