import Conjectures.Goldbach.Anon05Sign.AsAReduce

/- Adapted from littlett0704, Anon05Joint (d9dbe967b). -/

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace Aj05Aux

def V (X : ℕ) : ℝ := log (log (X : ℝ))
def omega (z : G) : ℕ := (UniqueFactorizationMonoid.factors z).card
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
def total (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)

def y (X : ℕ) : ℝ := (X : ℝ)^(1/(10000 * V X) : ℝ)
def P (X : ℕ) := gPrimaryPrimes ⌊y X⌋₊
def small (X : ℕ) (z : G) : ℕ := ((P X).filter fun p => p ∣ z).card
def trunc (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)
def model (X : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase (-t) - 1)) / (GaussDisk.N p : ℂ))

end Aj05Aux
end
end

section
open Finset Real Filter GaussianChen GaussDisk Aj05Aux
open scoped Classical
noncomputable section
namespace Aj05

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (omega (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def cut (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def law (X : ℕ) (s t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase s - 1)) / (GaussDisk.N p : ℂ))
def bell (v s : ℝ) : ℂ := Complex.exp ((v:ℂ) * Complex.I * (s:ℂ) - (v:ℂ) * (s:ℂ)^2/2)

end Aj05
end
end

section
open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace Aj05Aux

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

end Aj05Aux
end
end
