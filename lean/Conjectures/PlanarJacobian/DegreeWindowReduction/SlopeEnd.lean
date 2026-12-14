import Conjectures.PlanarJacobian.DegreeWindowReduction.SlopeBridge
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRoot
import Conjectures.PlanarJacobian.DegreeWindowReduction.Companion

noncomputable section
namespace DegreeWindow
open LaurentAudit AddMonoidAlgebra Polynomial
variable {k : Type*} [Field k]

private theorem shifted_corner {P F : L k} {d : ℕ} {split : Bool} {α : k}
    (p : BeforeFour P d split α) (ha : α ≠ 0) (s : ShearFour α P F) :
    capped (-1) 4 (4*d) F ∧ F.coeff (24*d,7*d) ≠ 0 := by
  obtain ⟨c, hc, face⟩ := p.face
  refine ⟨?_, ?_⟩
  · intro e he
    have h := (p.deficit_bound s he).1
    dsimp only [wt, deficit] at h ⊢
    omega
  · rw [(s.top face).1]
    exact mul_ne_zero hc (pow_ne_zero _ ha)

variable [CharZero k] [IsAlgClosed k]

private theorem slope_contradiction {F G : L k} {u v : ℤ} {c : k}
    (up : capped (-1) 4 8 F) (uq : capped (-1) 4 12 G)
    (fp : F.coeff (48, 14) ≠ 0) (fq : G.coeff (72, 21) ≠ 0)
    (hc : c ≠ 0) (hj : jac F G = single (0,0) c)
    (s : FirstSlope (pool F G) u v) : False := by
  let h := (4*v-7*u).toNat
  let D := (3*v-u).toNat
  have hu := s.positive
  have hv := s.interior
  have hval : (h:ℤ) = 4*v-7*u := by unfold h; omega
  have dval : (D:ℤ) = 3*v-u := by unfold D; omega
  have lo : 0 < 7*(-v) + 2*(4*v-u) := by omega
  have hi : 4*(-v) + (4*v-u) < 0 := by omega
  have ht : -v*24 + (4*v-u)*7 = h := by omega
  have hs : -v + (4*v-u) = D := by omega
  have hp : capped (-v) (4*v-u) (2*(h:ℤ)) F := by rw [hval]; exact s.bounds.1
  have hq : capped (-v) (4*v-u) (3*(h:ℤ)) G := by rw [hval]; exact s.bounds.2
  obtain ⟨f,a,deg,ha,eq,_,low,grid⟩ := leading_root lo hi ht hp hq up uq fp fq
    (by
      rw [hval]
      exact s.hit.imp (fun ⟨e,he,lt,eq⟩ => ⟨e,he,eq,lt⟩)
        (fun ⟨e,he,lt,eq⟩ => ⟨e,he,eq,lt⟩)) hj
  have nf : f ≠ 0 := by intro z; simp [z] at deg
  have nz : topRow (-v) (4*v-u) (2*(h:ℤ)) F ≠ 0 := by
    rw [eq]
    exact mul_ne_zero (C_ne_zero.mpr ha) (pow_ne_zero _ nf)
  have cast : ((2*h:ℕ):ℤ) = 2*(h:ℤ) := by omega
  have cap : capped (-v) (4*v-u) ((2*h:ℕ):ℤ) F := by rw [cast]; exact hp
  have ne : topRow (-v) (4*v-u) ((2*h:ℕ):ℤ) F ≠ 0 := by rw [cast]; exact nz
  obtain ⟨W, ode, i, hw⟩ := exists_companion (by omega) hs (by omega) cap ne c hc hj
  rw [cast] at ode
  exact early_companion_false lo hi ht hs deg ha eq low grid ode hw

/-- The signed bound follows from the Jacobian and the shape of just
the last edge. No lower-edge constraint is assumed after translation. -/
theorem final_shear {P Q : L k} {α c : k} {split : Bool}
    (ha : α ≠ 0) (hc : c ≠ 0)
    (p : BeforeFour P 2 split α) (q : BeforeFour Q 3 split α)
    (hj : jac P Q = single (0,0) c) : Output k := by
  obtain ⟨F,G,s,t,h⟩ := shear_four_jac α hj
  obtain ⟨up,fp⟩ := shifted_corner p ha s
  obtain ⟨uq,fq⟩ := shifted_corner q ha t
  have bounds : limit F 2 ∧ limit G 3 := by
    by_contra bad
    obtain ⟨u,v,first⟩ := first_after_shift p q s t bad
    exact slope_contradiction up uq fp fq hc h first
  exact from_four ha hc p q s t h bounds.1 bounds.2

end DegreeWindow
