import Conjectures.PlanarJacobian.DegreeWindowReduction.ShiftMap

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k]

abbrev Row (F : L k) (w : ℤ) (p : k[X]) : Prop := Line 4 F w p
abbrev ShearFour (α : k) (F G : L k) : Prop := Shift 4 α F G

theorem Row.unique {F : L k} {w : ℤ} {p q : k[X]}
    (hp : Row F w p) (hq : Row F w q) : p = q :=
  Line.unique hp hq

theorem ShearFour.row {F G : L k} {α : k} (h : ShearFour α F G) {w : ℤ}
    {p : k[X]} (hp : Row F w p) : Row G w (p.comp (X + C α)) :=
  Shift.row h hp

theorem ShearFour.source {F G : L k} {α : k} (h : ShearFour α F G)
    {i : ℤ} {j : ℕ} (he : (i,j) ∈ G.coeff.support) :
    ∃ n : ℕ, j ≤ n ∧ (i + 4*((n:ℤ)-j),n) ∈ F.coeff.support :=
  Shift.source h he

theorem ShearFour.high {F G : L k} {α : k} (h : ShearFour α F G)
    {w : ℤ} {j : ℕ} (hj : F.coeff (4*(j:ℤ)-w,j) ≠ 0)
    (hmax : ∀ n : ℕ, (4*(n:ℤ)-w,n) ∈ F.coeff.support → n ≤ j) :
    G.coeff (4*(j:ℤ)-w,j) = F.coeff (4*(j:ℤ)-w,j) :=
  Shift.high h hj hmax

theorem ShearFour.top {F G : L k} {α c : k} {d : ℕ}
    (h : ShearFour α F G)
    (hp : Row F (4*d) (C c * X^d * (X-C α)^(7*d))) :
    G.coeff (24*d,7*d) = c * α^d ∧ G.coeff (28*d,8*d) = c := by
  have ht : Row G (4*d) (C c * (X+C α)^d * X^(7*d)) := by
    have hs := h.row hp
    simpa only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] using hs
  constructor
  · have h0 := ht (7*d)
    rw [show 4*((7*d:ℕ):ℤ)-4*d = 24*d by omega] at h0
    have eq := coeff_mul_X_pow (C c * (X+C α)^d) (7*d) 0
    rw [zero_add] at eq
    rw [h0, eq, coeff_C_mul, coeff_zero_eq_eval_zero]
    simp
  · have h1 := ht (8*d)
    rw [show 4*((8*d:ℕ):ℤ)-4*d = 28*d by omega] at h1
    rw [h1, show 8*d = d + 7*d by omega, coeff_mul_X_pow, coeff_C_mul]
    have hm : ((X + C α)^d).coeff d = 1 := by
      have mon := (monic_X_add_C α).pow d
      have eq := mon.coeff_natDegree
      simpa [natDegree_pow] using eq
    rw [hm, mul_one]

end DegreeWindow
