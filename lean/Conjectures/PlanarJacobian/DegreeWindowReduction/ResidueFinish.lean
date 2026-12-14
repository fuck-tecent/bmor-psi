import Conjectures.PlanarJacobian.DegreeWindowReduction.ResidueDescent
import Conjectures.PlanarJacobian.DegreeWindowReduction.DiagonalPrimitive
import Conjectures.PlanarJacobian.DegreeWindowReduction.DiagonalRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.ZeroCenter

namespace DegreeWindow
open LaurentAudit Polynomial AddMonoidAlgebra

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

/-- The positive diagonal row of a polynomial pair with constant nonzero
Jacobian has all its roots at the origin. -/
theorem diagonal_monomial (P Q : Plane k) {c : k} {d : ℕ} (hd : 0 < d)
    (hp : capped 1 (-1) d (embed P)) (hc : c ≠ 0)
    (hj : jac (embed P) (embed Q) = single (0,0) c) :
    (topRow 1 (-1) d (embed P)).rootMultiplicity 0 =
      (topRow 1 (-1) d (embed P)).natDegree := by
  classical
  let f := topRow 1 (-1) d (embed P)
  change f.rootMultiplicity 0 = f.natDegree
  by_cases dx : f.derivative = 0
  · have h : f.rootMultiplicity 0 ≤ f.natDegree := by
      rw [← count_roots]
      exact (Multiset.count_le_card _ _).trans (card_roots' f)
    have := derivative_eq_zero.mp dx
    omega
  have hf : f ≠ 0 := fun h => dx (by rw [h, map_zero])
  have p : RowAt 1 (-1) (embed P) d f := ⟨hp, rfl, hf⟩
  obtain ⟨H, hH⟩ := diagonal_primitive P Q hj
  have ht := diagonal_source p hc dx
  rw [← hH] at ht
  obtain ⟨n,g,z,hg,hz,par,eqn⟩ := diagonal_descent hd p ht
  exact residue_linear hd hf hc hg hz par eqn

theorem Standard.diagonal_center {P Q : Plane k} {a b : ℕ} (s : Standard P Q a b) :
    ∃ P' Q' : Plane k, Standard P' Q' a b ∧ AtCorner (rotated P') (2*b) (2*a) 1 := by
  obtain ⟨A,B,t,h,cap⟩ := s.zero_center
  obtain ⟨c,hc,hj⟩ := rotated_bracket (P := A) (Q := B) t.jacobian
  let d := 2*b-2*a
  have lt := t.order
  have hd : 0 < d := by unfold d; omega
  have hw : (2:ℤ)*b-2*a = d := by unfold d; omega
  rw [hw] at cap
  have hwt : 1*((2:ℤ)*b) + -1*((2*a:ℕ):ℤ) = d := by omega
  have prior : capped 1 0 (1*(2*(b:ℤ)) + 0*((2*a:ℕ):ℤ)) (rotated A) := by
    simpa using h.cap
  have deg := Chain.cut_degree (ρ := 1) (σ := -1) (by decide) (by decide)
    prior (Or.inl (by decide)) h.nz
  rw [hwt] at deg
  have ord : (topRow 1 (-1) d (rotated A)).rootMultiplicity 0 = 2*a :=
    (diagonal_monomial (MvPolynomial.rename switchVar A) (MvPolynomial.rename switchVar B)
      hd cap hc hj).trans deg
  have row : RowAt 1 (-1) (rotated A) d (topRow 1 (-1) d (rotated A)) :=
    ⟨cap,rfl,ne_zero_of_natDegree_gt (n := 0) (by rw [deg]; have := t.positive; omega)⟩
  have he : (2:ℤ)*b-1*((2*a:ℕ):ℤ) = d := by omega
  have low := (row.low_endpoint (by decide) ord hwt).2
  exact ⟨A,B,t,h.nz,by rw [he]; exact cap,by rw [he]; exact low⟩

end DegreeWindow
