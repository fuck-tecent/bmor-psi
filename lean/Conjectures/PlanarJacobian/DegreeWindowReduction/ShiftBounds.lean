import Conjectures.PlanarJacobian.DegreeWindowReduction.LastShear
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace DegreeWindow
open LaurentAudit Polynomial
variable {k : Type*} [Field k] {F G : L k} {N : ℤ} {α β : k} {d : ℕ}

structure UpperFour (F : L k) (d : ℕ) (α : k) : Prop where
  upper : ∀ e ∈ F.coeff.support, -e.1 + 4 * (e.2 : ℤ) ≤ 4 * d
  face : ∃ c : k, c ≠ 0 ∧ Row F (4*d) (C c * X^d * (X-C α)^(7*d))

private theorem edge_order {i : ℤ} {j m d : ℕ}
    (hn : N < 4) (hj : j ≤ m) (hi : -(i + N*((m:ℤ)-j)) + 4*(m:ℤ) ≤ 4*d) :
    -i + 4*(j:ℤ) ≤ 4*d ∧ (-i + 4*(j:ℤ) = 4*d → j = m) := by
  have b : 0 ≤ (m:ℤ)-j := by omega
  have t := Int.mul_le_mul_of_nonneg_right (show N ≤ 3 by omega) b
  omega

/-- For a smaller shear the entire opposite row survives, including zeros. -/
theorem UpperFour.shift (p : UpperFour F d α) (hn : N < 4) (s : Shift N β F G) :
    UpperFour G d α := by
  constructor
  · rintro ⟨i,j⟩ he
    obtain ⟨m,hm,h⟩ := s.source he
    exact (edge_order hn hm (p.upper _ h)).1
  obtain ⟨c,hc,hr⟩ := p.face
  refine ⟨c,hc,?_⟩
  intro j
  rw [← hr]
  let i := 4*(j:ℤ)-4*d
  have max (m : ℕ) (hm : (i+N*((m:ℤ)-j),m) ∈ F.coeff.support) : m ≤ j := by
    by_contra! lt
    exact lt.ne ((edge_order hn lt.le (p.upper _ hm)).2 (by unfold i; omega))
  change G.coeff (i,j) = F.coeff (i,j)
  by_cases hz : F.coeff (i,j) = 0
  · rw [hz]
    by_contra nz
    obtain ⟨m,hm,h⟩ := s.source (Finsupp.mem_support_iff.mpr nz)
    obtain rfl := le_antisymm hm (max _ h)
    simp [Finsupp.mem_support_iff,hz] at h
  let w := N*(j:ℤ)-i
  have eq : N*(j:ℤ)-w = i := by unfold w; ring
  rw [← eq] at hz ⊢
  apply s.high hz
  intro m h
  apply max
  rw [show i+N*((m:ℤ)-j) = N*(m:ℤ)-w by unfold w; ring]
  exact h

/-- On a row of weight -w the first surviving y-exponent is the
multiplicity at the center. Only rows with w < 0 can violate the bound. -/
theorem Shift.order (s : Shift N β F G) {i : ℤ} {j : ℕ}
    (he : (i,j) ∈ G.coeff.support) :
    ∃ p : k[X], Line N F (N*j-i) p ∧ p ≠ 0 ∧ p.rootMultiplicity β ≤ j := by
  obtain ⟨p,hp,hq⟩ := s (N*j-i)
  have hv := hq j
  rw [show N*(j:ℤ)-(N*j-i) = i by ring] at hv
  have ne := Finsupp.mem_support_iff.mp he
  rw [hv] at ne
  refine ⟨p,hp,?_,?_⟩
  · rintro rfl
    simp at ne
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact natTrailingDegree_le_of_mem_supp j (mem_support_iff.mpr ne)

def SimpleRows (N : ℤ) (F : L k) (β : k) : Prop :=
  ∀ (r : ℤ), 0 < r → ∀ p : k[X], Line N F (-r) p → p ≠ 0 →
    2*r ≤ (7-2*N)*(p.rootMultiplicity β:ℤ)

def SplitRows (F : L k) (d : ℕ) (β : k) : Prop :=
  (∀ (r : ℤ), 0 < r → ∀ p : k[X], Line 3 F (-r) p → p ≠ 0 →
    r ≤ (p.rootMultiplicity β:ℤ) ∧ r ≤ 4*d) ∧
  ∃ c γ : k, c ≠ 0 ∧ γ ≠ β ∧
    Line 3 F (-(4*(d:ℤ))) (C c * (X-C β)^(4*d) * (X-C γ)^(4*d))

theorem UpperFour.simple (p : UpperFour F d α) (hn : N ≤ 3) (s : Shift N β F G)
    (r : SimpleRows N F β) : BeforeFour G d false α := by
  have h := p.shift (by omega) s
  refine ⟨h.upper, ?_, h.face, by simp⟩
  rintro ⟨i,j⟩ he
  obtain ⟨q,hq,nq,ord⟩ := s.order he
  have pos : 0 ≤ 7-2*N := by omega
  have bound : 2*(i-N*(j:ℤ)) ≤ (7-2*N)*(j:ℤ) := by
    by_cases good : 0 < i-N*(j:ℤ)
    · rw [show N*(j:ℤ)-i = -(i-N*(j:ℤ)) by ring] at hq
      exact le_trans (r _ good _ hq nq)
        (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast ord) pos)
    · exact le_trans (by omega : 2*(i-N*(j:ℤ)) ≤ 0) (Int.mul_nonneg pos (by omega))
  simp only [Bool.false_eq_true, ite_false]
  linear_combination bound

private theorem extra_point {c γ : k} (hc : c ≠ 0) (hne : γ ≠ β) (s : Shift 3 β F G)
    (hp : Line 3 F (-(4*(d:ℤ))) (C c * (X-C β)^(4*d) * (X-C γ)^(4*d))) :
    G.coeff (16*d,4*d) ≠ 0 := by
  have eq := s.row hp (4*d)
  rw [show 3*((4*d:ℕ):ℤ)- -(4*(d:ℤ)) = 16*d by omega] at eq
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right] at eq
  rw [eq, mul_right_comm]
  have e := coeff_mul_X_pow (C c * (X+C β-C γ)^(4*d)) (4*d) 0
  rw [zero_add] at e
  rw [e, coeff_zero_eq_eval_zero]
  simp [hc, sub_ne_zero.mpr hne.symm]

theorem UpperFour.split (p : UpperFour F d α) (s : Shift 3 β F G)
    (r : SplitRows F d β) : BeforeFour G d true α := by
  have h := p.shift (by decide) s
  refine ⟨h.upper, ?_, h.face, ?_⟩
  · rintro ⟨i,j⟩ he
    simp only [ite_true]
    obtain ⟨q,hq,nq,ord⟩ := s.order he
    by_cases good : 0 < i-3*(j:ℤ)
    · rw [show 3*(j:ℤ)-i = -(i-3*(j:ℤ)) by ring] at hq
      have := r.1 _ good _ hq nq
      omega
    · omega
  · intro _
    obtain ⟨c,γ,hc,hne,hr⟩ := r.2
    exact extra_point hc hne s hr

end DegreeWindow
