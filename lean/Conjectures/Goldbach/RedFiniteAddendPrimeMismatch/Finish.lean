import Conjectures.Goldbach.RedFiniteAddendPrimeMismatch.Cover
import Conjectures.Goldbach.RedFiniteAddendPrimeMismatch.Mass
import Conjectures.Goldbach.RedFiniteAddendPrimeMismatch.Residue

namespace RedAdd
open Filter Finset

theorem mismatch (hgrh : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) : (by
  classical
  exact
    ∀ A : Finset ℕ, 2 ≤ A.card → ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ B : Set ℕ,
      let sumset := fun n : ℕ => ∃ a ∈ A, ∃ b ∈ B, a+b=n
      c * (X : ℝ) ≤ Real.log X *
        (((Finset.Icc 1 X).filter fun n => ¬ (sumset n ↔ Nat.Prime n)).card : ℝ)) := by
  classical
  intro A hA
  obtain ⟨q,u,M,pq,cu,t⟩ := residue A hA
  obtain ⟨c,hc,e⟩ := mass hgrh q u pq cu
  have ha : (0:ℝ) < A.card := by exact_mod_cast (show 0 < A.card by omega)
  refine ⟨c / (A.card * (A.card:ℝ)),by positivity,?_⟩
  obtain ⟨n₀,h⟩ := eventually_atTop.mp
    (e.and (eventually_ge_atTop (4 * (M + A.sup id + 2))))
  refine ⟨n₀,?_⟩
  intro N hn B sumset
  obtain ⟨a,b⟩ := h N hn
  have l : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have z := Nat.cast_le (α:=ℝ) |>.mpr (cover A hA B q u M N t b)
  rw [Nat.cast_mul,Nat.cast_mul] at z
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left z l)

end RedAdd

