import Conjectures.PlanarJacobian.DegreeWindowReduction.Coverage
import Conjectures.PlanarJacobian.DegreeWindowReduction.Slice

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] [CharZero k]

/-- The vertical layers of the common edge before the last shear.
The two unsplit cases have the same right half-plane bound. -/
structure BeforeFour (F : L k) (d : ℕ) (split : Bool) (α : k) : Prop where
  upper : ∀ e ∈ F.coeff.support, -e.1 + 4 * (e.2 : ℤ) ≤ 4 * d
  side : ∀ e ∈ F.coeff.support, if split then
    e.1 ≤ 4 * (e.2 : ℤ) ∧ e.1 - 3 * (e.2 : ℤ) ≤ 4 * d
    else 2 * e.1 ≤ 7 * (e.2 : ℤ)
  face : ∃ c : k, c ≠ 0 ∧ Row F (4*d) (C c * X^d * (X-C α)^(7*d))
  extra : split = true → F.coeff (16 * d, 4 * d) ≠ 0

theorem BeforeFour.shift {F G : L k} {d : ℕ} {split : Bool} {α : k}
    (p : BeforeFour F d split α) (ha : α ≠ 0) (s : ShearFour α F G)
    (low : limit G d) : LastFace G d split := by
  obtain ⟨c, hc, face⟩ := p.face
  obtain ⟨hl, hr⟩ := s.top face
  refine ⟨low, ?_, ?_, hl.symm ▸ mul_ne_zero hc (pow_ne_zero d ha), hr.symm ▸ hc, ?_⟩
  · rintro ⟨i,j⟩ he
    obtain ⟨n, hle, hn⟩ := s.source he
    have := p.upper _ hn
    dsimp only at this ⊢
    omega
  · rintro ⟨i,j⟩ he
    obtain ⟨n, hle, hn⟩ := s.source he
    have h := p.side _ hn
    cases split <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h ⊢ <;> omega
  · intro hs
    have hmax : ∀ n : ℕ, (4*(n:ℤ)-0,n) ∈ F.coeff.support → n ≤ 4*d := by
      intro n hn
      have ht := p.side _ hn
      simp only [hs, ite_true] at ht
      omega
    have key : 4*((4*d:ℕ):ℤ)-0 = 16*(d:ℤ) := by omega
    have hx := p.extra hs
    rw [← key] at hx ⊢
    rw [s.high hx hmax]
    exact hx

theorem from_four {P Q F G : L k} {α c : k} {split : Bool}
    (ha : α ≠ 0) (hc : c ≠ 0)
    (p : BeforeFour P 2 split α) (q : BeforeFour Q 3 split α)
    (left : ShearFour α P F) (right : ShearFour α Q G)
    (hj : jac F G = AddMonoidAlgebra.single (0,0) c)
    (hp : limit F 2) (hq : limit G 3) : Output k :=
  cover hc hj (p.shift ha left hp) (q.shift ha right hq)

end DegreeWindow
