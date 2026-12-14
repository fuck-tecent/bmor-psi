import Mathlib.Tactic.LinearCombination
import Conjectures.PlanarJacobian.DegreeWindowReduction.FirstSlope
import Conjectures.PlanarJacobian.DegreeWindowReduction.LastShear
import Conjectures.PlanarJacobian.DegreeWindowReduction.ShearMap

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k]

def deficit (d : ℕ) (e : ℤ × ℕ) : ℤ × ℤ :=
  (4*(d:ℤ) + e.1 - 4*(e.2:ℤ), 7*(d:ℤ) - (e.2:ℤ))

def pool (F G : L k) : Finset (ℤ × ℤ) :=
  F.coeff.support.image (deficit 2) ∪ G.coeff.support.image (deficit 3)

theorem BeforeFour.deficit_bound {P F : L k} {d : ℕ} {split : Bool} {α : k}
    (p : BeforeFour P d split α) (s : ShearFour α P F)
    {e : ℤ × ℕ} (he : e ∈ F.coeff.support) :
    0 ≤ (deficit d e).1 ∧ ((deficit d e).1 = 0 → (deficit d e).2 ≤ 0) := by
  obtain ⟨i,j⟩ := e
  obtain ⟨n, _, hn⟩ := s.source he
  have ub := p.upper _ hn
  dsimp only [deficit] at ub ⊢
  refine ⟨by omega, ?_⟩
  intro eq
  obtain ⟨c, _, face⟩ := p.face
  have ht : Row F (4*d) (C c * (X+C α)^d * X^(7*d)) := by
    have hs := s.row face
    simpa only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] using hs
  have hz := Finsupp.mem_support_iff.mp he
  have hrow := ht j
  rw [show 4*(j:ℤ)-4*d = i by omega] at hrow
  rw [hrow] at hz
  by_contra bad
  exact hz ((X_pow_dvd_iff.mp (dvd_mul_left (X^(7*d)) (C c * (X+C α)^d))) j (by omega))

theorem first_after_shift {P Q F G : L k} {split : Bool} {α : k}
    (p : BeforeFour P 2 split α) (q : BeforeFour Q 3 split α)
    (s : ShearFour α P F) (t : ShearFour α Q G)
    (bad : ¬(limit F 2 ∧ limit G 3)) : ∃ u v, FirstSlope (pool F G) u v := by
  apply first_slope
  · intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact p.deficit_bound s he
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact q.deficit_bound t he
  · by_contra none
    apply bad
    constructor
    · intro e he
      have hh : ¬(2*(deficit 2 e).1 < (deficit 2 e).2) :=
        fun w => none ⟨_, Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ he)), w⟩
      dsimp only [deficit] at hh
      omega
    · intro e he
      have hh : ¬(2*(deficit 3 e).1 < (deficit 3 e).2) :=
        fun w => none ⟨_, Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ he)), w⟩
      dsimp only [deficit] at hh
      omega

/-- The first touching point must be strictly below one of the two new corners. -/
theorem FirstSlope.hit {F G : L k} {u v : ℤ} (s : FirstSlope (pool F G) u v) :
    (∃ e ∈ F.coeff.support, e.2 < 14 ∧ -v*e.1+(4*v-u)*(e.2:ℤ) = 2*(4*v-7*u)) ∨
    (∃ e ∈ G.coeff.support, e.2 < 21 ∧ -v*e.1+(4*v-u)*(e.2:ℤ) = 3*(4*v-7*u)) := by
  have hu := s.positive
  have hv := s.interior
  rcases Finset.mem_union.mp s.touches with h | h
  · obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
    simp only [deficit, Prod.mk.injEq] at eq
    obtain ⟨l, r⟩ := eq
    left
    refine ⟨e, he, by omega, ?_⟩
    norm_num at l r
    linear_combination -v*l + u*r
  · obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
    simp only [deficit, Prod.mk.injEq] at eq
    obtain ⟨l, r⟩ := eq
    right
    refine ⟨e, he, by omega, ?_⟩
    norm_num at l r
    linear_combination -v*l + u*r

theorem FirstSlope.bounds {F G : L k} {u v : ℤ} (s : FirstSlope (pool F G) u v) :
    (∀ e ∈ F.coeff.support, -v*e.1+(4*v-u)*(e.2:ℤ) ≤ 2*(4*v-7*u)) ∧
    (∀ e ∈ G.coeff.support, -v*e.1+(4*v-u)*(e.2:ℤ) ≤ 3*(4*v-7*u)) := by
  constructor
  · intro e he
    have h := s.supports (deficit 2 e) (Finset.mem_union.mpr (.inl (Finset.mem_image_of_mem _ he)))
    norm_num [deficit] at h
    linear_combination h
  · intro e he
    have h := s.supports (deficit 3 e) (Finset.mem_union.mpr (.inr (Finset.mem_image_of_mem _ he)))
    norm_num [deficit] at h
    linear_combination h

end DegreeWindow
