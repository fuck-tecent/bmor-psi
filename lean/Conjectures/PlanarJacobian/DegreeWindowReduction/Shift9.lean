import Conjectures.PlanarJacobian.DegreeWindowReduction.Swap
import Conjectures.PlanarJacobian.DegreeWindowReduction.LeadingRow

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {F G : L k} {d : ℕ} {α : k}

/-- Data on the two sides before the shift of order three. -/
structure BeforeThree (F : L k) (d : ℕ) (α : k) : Prop where
  strip : ∀ e ∈ F.coeff.support, e.1 ≤ 3*(e.2:ℤ) ∧ 3*(e.2:ℤ)-e.1 ≤ 3*d
  face : ∃ a : k, a ≠ 0 ∧ Line 3 F (3*d) (C a * X^d * (X-C α)^(8*d))

structure AfterThree (F : L k) (d : ℕ) : Prop where
  strip : ∀ e ∈ F.coeff.support, e.1 ≤ 3*(e.2:ℤ) ∧ 3*(e.2:ℤ)-e.1 ≤ 3*d
  low : ∀ e ∈ F.coeff.support, 3*(e.2:ℤ)-e.1 = 3*d → 8*d ≤ e.2
  left : F.coeff (21*d,8*d) ≠ 0
  right : F.coeff (24*d,9*d) ≠ 0

theorem BeforeThree.after (p : BeforeThree F d α) (ha : α ≠ 0) (s : Shift 3 α F G) :
    AfterThree G d := by
  obtain ⟨a,hn,h⟩ := p.face
  have row : Line 3 G (3*d) (C a * (X+C α)^d * X^(8*d)) := by
    simpa only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] using s.row h
  constructor
  · rintro ⟨i,j⟩ he
    obtain ⟨m,_,hm⟩ := s.source he
    have := p.strip _ hm
    dsimp only at this ⊢
    omega
  · rintro ⟨i,j⟩ he eq
    dsimp only at eq ⊢
    have hz := Finsupp.mem_support_iff.mp he
    rw [show i = 3*(j:ℤ)-3*d by omega,row] at hz
    by_contra lt
    exact hz ((X_pow_dvd_iff.mp (dvd_mul_left (X^(8*d)) (C a * (X+C α)^d))) j (by omega))
  · have eq := row (8*d)
    rw [show 3*((8*d:ℕ):ℤ)-3*d = 21*d by omega] at eq
    have t := coeff_mul_X_pow (C a * (X+C α)^d) (8*d) 0
    rw [zero_add] at t
    rw [eq,t,coeff_C_mul,coeff_zero_eq_eval_zero]
    simp [hn,ha]
  · have eq := row (9*d)
    rw [show 3*((9*d:ℕ):ℤ)-3*d = 24*d by omega] at eq
    rw [eq,show 9*d = d + 8*d by omega,coeff_mul_X_pow,coeff_C_mul]
    have mon : ((X + C α)^d).coeff d = 1 := by
      simpa [natDegree_pow] using ((monic_X_add_C α).pow d).coeff_natDegree
    rw [mon,mul_one]
    exact hn

theorem AfterThree.cap (p : AfterThree F d) : capped (-1) 3 (3*d) F := by
  intro e he
  have := (p.strip e he).2
  unfold wt
  omega

def twice (P : Plane k) (β α : k) : L k := shiftMap 3 α (shiftMap 2 β (rotated P))

theorem twice_height {P : Plane k} {n : ℕ} (β α : k)
    (hp : ∀ e ∈ P.support, e 0 ≤ n) :
    ∀ e ∈ (twice P β α).coeff.support, e.2 ≤ n := by
  rintro ⟨i,j⟩ he
  obtain ⟨m,hm,mem⟩ := (shiftMap_spec (N := 3) α (shiftMap 2 β (rotated P))).source he
  obtain ⟨l,hl,hl'⟩ := (shiftMap_spec (N := 2) β (rotated P)).source mem
  rw [rotated_support] at hl'
  obtain ⟨e,he,eq⟩ := Finset.mem_image.mp hl'
  have := hp e he
  simp only [Prod.mk.injEq] at eq
  dsimp only
  omega

structure Edge9 (P Q : Plane k) : Prop where
  rows : ∃ β α : k, α ≠ 0 ∧ BeforeThree (shiftMap 2 β (rotated P)) 2 α ∧
    BeforeThree (shiftMap 2 β (rotated Q)) 3 α

end DegreeWindow
