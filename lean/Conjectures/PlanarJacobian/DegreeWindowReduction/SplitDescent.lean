import Conjectures.PlanarJacobian.DegreeWindowReduction.SplitWeights
import Conjectures.PlanarJacobian.DegreeWindowReduction.NegativePair

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra
variable {k : Type*} [Field k] [CharZero k] {P Q A : L k}
variable {f g z : k[X]} {e n : ℕ} {c : k}

/-- The numerator is shared by all possible choices of translation.
    Only the bracket needs to be tracked on the later faces. -/
def SplitTrack (P : L k) (f : k[X]) (A : L k) (e : ℕ) : Prop :=
  ∀ (β : k) (r s : ℤ) (p : ℕ) (b : k[X]), SplitTest P f β r s p b →
    ∃ (v : ℕ) (w : k[X]), RowAt r s (shiftMap 3 β (jac P A)) v w ∧
      parallelRow p b v w ∧ v*8 = e*p

private theorem shift_three_pow (β : k) (A : L k) (i : ℕ) :
    shiftMap 3 β (A^i) = (shiftMap 3 β A)^i := by
  induction i with
  | zero =>
    rw [pow_zero,pow_zero]
    exact shiftMap_constant β (1:k)
  | succ i ih => rw [pow_succ, shiftMap_mul, ih, pow_succ]

private theorem split_start (hj : jac P Q = single (0,0) c) :
    jac P (P*(P*Q)) = single (0,0) c * P^2 := by
  rw [companion_initial_jac, companion_initial_jac, hj]
  ring

private theorem split_start_track (f : k[X]) (hc : c ≠ 0)
    (hj : jac P Q = single (0,0) c) : SplitTrack P f (P*(P*Q)) 16 := by
  intro β r s p b test
  rw [split_start hj, shiftMap_mul, shiftMap_constant, shift_three_pow]
  have aligned : parallelRow p b p b := by unfold parallelRow; ring
  exact ⟨2*p,_,(test.row.pow 2).scale hc,(aligned.pow 2).scale c,by omega⟩

private theorem SplitTrack.update (track : SplitTrack P f A e)
    (hp : RowAt 1 (-3) P 8 f) (ha : RowAt 1 (-3) A n g)
    (par : parallelRow 8 f n g) (le : e ≤ n+10) (a : k) :
    SplitTrack P f (A^8-single (0,0) a * P^n) (7*n+e) := by
  intro β r s p b test
  obtain ⟨v,w,hz,aligned,scale⟩ := track β r s p b test
  have ord := par.multiplicity (by decide) hp.nz ha.nz β
  rw [test.ord] at ord
  obtain ⟨m,h,ha',par',eq⟩ := test.transfer hp ha hz (by omega) le scale
  have cut := companion_step_jac P A 7 n a
  rw [cut,shiftMap_mul,shiftMap_mul,shiftMap_constant,shift_three_pow]
  refine ⟨7*m+v,_, ((ha'.pow 7).scale (by norm_num : ((7+1:ℕ):k) ≠ 0)).mul hz,
    ((par'.pow 7).scale _).mul aligned,?_⟩
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 7 m, eq, scale, Nat.mul_assoc 7 n]

private def SplitPair (P : L k) (f : k[X]) (n e : ℕ) : Prop :=
  8 ≤ e ∧ ∃ (A : L k) (g z : k[X]), RowAt 1 (-3) A n g ∧
    RowAt 1 (-3) (jac P A) (e+2) z ∧ parallelRow 8 f (e+2) z ∧ SplitTrack P f A (e+2)

private theorem split_bound (hp : RowAt 1 (-3) P 8 f)
    (h : SplitPair P f n e) : e+0 ≤ n+8 := by
  obtain ⟨_,A,g,z,ha,hz,_⟩ := h
  have := hz.le (hp.cap.jac ha.cap)
  omega

private theorem split_lower (hp : RowAt 1 (-3) P 8 f)
    (h : SplitPair P f n e) (strict : e+0 < n+8) :
    ∃ u < 8*n, SplitPair P f u ((8-1)*n+e) := by
  obtain ⟨high,A,g,z,ha,hz,par,track⟩ := h
  have aligned : parallelRow 8 f n g := by
    have eq := topRow_jac hp.cap ha.cap
    rw [topRow_eq_zero_of_lt hz.cap (show ((e+2:ℕ):ℤ) < ((8:ℕ):ℤ)+n-(1+ -3) by omega),
      mul_zero,hp.row,ha.row,Int.cast_natCast,Int.cast_natCast] at eq
    exact eq.symm
  obtain ⟨a,cap⟩ := cancel_row (by decide) (by decide) hp ha aligned
  let B := A^8-single (0,0) a * P^n
  have dz : RowAt 1 (-3) (jac P B) (7*n+e+2) (C ((8:ℕ):k)*g^7*z) := by
    unfold B
    rw [companion_step_jac P A 7 n a, Nat.add_assoc]
    exact ((ha.pow 7).scale (by norm_num : ((8:ℕ):k) ≠ 0)).mul hz
  obtain ⟨u,t,hu⟩ := below_numerator (E := 2) (by decide) (by decide) hp
    (by omega : 8 ≤ 7*n+e) dz
  have ub := hu.le cap
  refine ⟨u, by omega, (by omega : 8 ≤ 7*n+e),B,t,_,hu,dz,?_,?_⟩
  · rw [Nat.add_assoc]
    exact ((aligned.pow 7).scale ((8:ℕ):k)).mul par
  · rw [Nat.add_assoc]
    exact track.update hp ha aligned (by omega) a

theorem split_critical (hp : RowAt 1 (-3) P 8 f) (hc : c ≠ 0)
    (hj : jac P Q = single (0,0) c) :
    ∃ (A : L k) (n e : ℕ) (g z : k[X]), RowAt 1 (-3) A n g ∧ z ≠ 0 ∧
      parallelRow 8 f e z ∧ SplitTrack P f A e ∧ n+8+2=e ∧
      C ((8:ℕ):k)*f*g.derivative-C (n:k)*f.derivative*g = C ((1:ℤ):k)*z := by
  have hz : RowAt 1 (-3) (jac P (P*(P*Q))) (14+2) (C c*f^2) := by
    rw [split_start hj]
    exact (hp.pow 2).scale hc
  obtain ⟨m,w,ha⟩ := below_numerator (E := 2) (by decide) (by decide) hp
    (by decide : 8 ≤ 14) hz
  have par : parallelRow 8 f 8 f := by unfold parallelRow; ring
  have init : SplitPair P f m 14 :=
    ⟨by decide,_,_,_,ha,hz,(par.pow 2).scale c,split_start_track f hc hj⟩
  obtain ⟨n,e,⟨_,A,g,z,ag,az,pz,tr⟩,he⟩ :=
    companion_minimum (D := 0) (by decide : 0 < 8) init (split_bound hp) (split_lower hp)
  have eq := topRow_jac hp.cap ag.cap
  rw [show ((8:ℕ):ℤ)+n-(1+ -3) = ((e+2:ℕ):ℤ) by omega,
    az.row,hp.row,ag.row,Int.cast_natCast,Int.cast_natCast] at eq
  exact ⟨A,n,e+2,g,z,ag,az.nz,pz,tr,by omega,eq.symm⟩

end DegreeWindow
