import Conjectures.Goldbach.Ogp05Divisor.AdBase

open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Dv05Aux

def F (u : ℝ) (z : G) : ℂ := if z = 0 then 0 else phase u ^ omega z

lemma F_prime (u : ℝ) {z : G} (hz : Prime z) : F u z = phase u := by
  rw [F, ite_eq_right hz.ne_zero, omega, card_factors_of_irreducible hz.irreducible, pow_one]

lemma F_unit (u : ℝ) {z : G} (hz : IsUnit z) : F u z = 1 := by
  rw [F, ite_eq_right hz.ne_zero, omega, (factors_eq_zero hz.ne_zero).mpr hz]
  simp

lemma F_B (u : ℝ) : B (F u) := by
  refine ⟨by simp [F], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [F, hz, phase, norm_pow, Complex.norm_exp]
  · intro x y hx hy _
    rw [F, ite_eq_right (mul_ne_zero hx hy), F, ite_eq_right hx, F, ite_eq_right hy,
      omega, omega, omega, Multiset.card_eq_card_of_rel (factors_mul hx hy),
      Multiset.card_add, pow_add]

lemma F_U (u : ℝ) : U (F u) 0 := by
  exact Or.inr ⟨by decide, fun z hz => by rw [F_unit u hz, pow_zero]⟩

end Dv05Aux
