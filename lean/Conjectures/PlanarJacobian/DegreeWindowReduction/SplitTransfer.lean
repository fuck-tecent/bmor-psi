import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitDescent
import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativeRoot

namespace DegreeWindow
open Polynomial LaurentAudit
variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
variable {P Q : L k} {f : k[X]} {x y c : k}

private theorem eight_divides {m n i j p : ℕ} (hp : 0 < p)
    (scale : m*8 = n*p) (ord : p*i = m*j) : 8 ∣ n*j := by
  refine ⟨i,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hp
  calc
    p*(n*j) = (n*p)*j := by ring
    _ = 8*(p*i) := by rw [ord,← scale]; ring
    _ = p*(8*i) := by ring

/-- For one of the split roots the rational companion has a pole.
    At that root both its numerator and its bracket transfer to every
    intervening direction. Their weights differ by ten, forcing each
    multiplicity on the later face to be divisible by four. -/
theorem negative_next_factor (hp : RowAt 1 (-3) P 8 f) (hc : c ≠ 0)
    (hj : jac P Q = AddMonoidAlgebra.single (0,0) c)
    (hx : f.IsRoot x) (hy : f.IsRoot y) (ne : x ≠ y)
    (mult : ∀ z, f.IsRoot z → f.rootMultiplicity z=8) :
    ∃ β : k, f.IsRoot β ∧ ∀ (r s : ℤ) (p : ℕ) (b : k[X]),
      0 < r → 3*r+s < 0 → 0 < p → 8*(4*r+s)=p →
      RowAt r s (shiftMap 3 β P) p b → b.natDegree=8 → ∀ u : k, 4 ∣ b.rootMultiplicity u := by
  classical
  obtain ⟨A,n,e,g,z,ha,nz,par,track,he,ode⟩ := split_critical hp hc hj
  have pole : ¬ z ∣ f*g := by
    rintro ⟨w,hw⟩
    have eq := negative_quotient nz he par ode hw
    exact ne (negative_unique hp.nz (Int.cast_ne_zero.mpr (by decide : (1:ℤ) ≠ 0))
      (by decide) eq hx hy)
  rw [IsAlgClosed.dvd_iff_roots_le_roots nz (mul_ne_zero hp.nz ha.nz), Multiset.le_iff_count] at pole
  push Not at pole
  obtain ⟨β,ord⟩ := pole
  rw [count_roots, count_roots, rootMultiplicity_mul (mul_ne_zero hp.nz ha.nz)] at ord
  have pos : 0 < f.rootMultiplicity β := by
    have hz := par.multiplicity (by decide) hp.nz nz β
    by_contra! h
    rw [show f.rootMultiplicity β = 0 by omega, Nat.mul_zero] at hz
    omega
  have root := (rootMultiplicity_pos hp.nz).mp pos
  have bal := residue_balance hp.nz ha.nz nz ode ord.le
  rw [mult β root] at bal
  refine ⟨β,root,?_⟩
  intro r s p b hr lo pd line row deg u
  have test : SplitTest P f β r s p b := ⟨mult β root,hr,lo,pd,line,row,deg⟩
  obtain ⟨v,w,hz,parz,scale⟩ := track β r s p b test
  obtain ⟨m,h,hm,parm,sc⟩ := test.transfer hp ha hz (by omega) (by omega) scale
  have dn := eight_divides pd sc (parm.multiplicity pd row.nz hm.nz u)
  have de := eight_divides pd scale (parz.multiplicity pd row.nz hz.nz u)
  rw [← he,Nat.add_mul,Nat.add_mul] at de
  omega

end DegreeWindow
