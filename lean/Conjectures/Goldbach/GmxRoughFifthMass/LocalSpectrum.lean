import Conjectures.Goldbach.GmxRoughFifthMass.FourierRows

/-!
Local factors on the units modulo an odd prime

The indicator, the centered factor and its square are all affine functions
of the same centered factor. Separating the principal coefficient before
taking norms keeps the diagonal exact, including at the prime three.
-/

noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass
open Finset Real

namespace Sieve

/-- Indicator of the forbidden residue. -/
def hit (n p b : ℕ) : ℝ := if bad n p b then 1 else 0

/-- Centered local factor, equal to one at every allowed residue. -/
def rowFactor (n p b : ℕ) : ℝ := 1 - ((p : ℝ) - 1) * hit n p b

lemma rowFactor_of_not_bad {n p b : ℕ} (h : ¬ bad n p b) : rowFactor n p b = 1 := by
  simp [rowFactor, hit, h]

end Sieve

namespace Fourier
open Sieve

/-- On the units at level `m`, `f` has a character expansion with principal
coefficient `a` and sum of coefficient norms at most `L`. -/
def Spectrum (m : ℕ) (f : ℕ → ℝ) (a L : ℝ) : Prop :=
  ∃ A : DirichletCharacter ℂ m → ℂ, A 1 = (a : ℂ) ∧ (∑ χ, ‖A χ‖) ≤ L ∧
    ∀ b : ℕ, b.Coprime m → (f b : ℂ) = ∑ χ, A χ * χ (b : ZMod m)

lemma Spectrum.budget_nonneg {m : ℕ} {f : ℕ → ℝ} {a L : ℝ}
    (h : Spectrum m f a L) : 0 ≤ L := by
  obtain ⟨_, _, hL, _⟩ := h
  exact (sum_nonneg fun _ _ => norm_nonneg _).trans hL

variable {p : ℕ} (n : ℕ)

/-- A common expansion of all three local functions. The constant coefficient
is specified separately because the expansion of `rowFactor` omits it. -/
theorem local_affine_spectrum (hp : p.Prime) (x y : ℝ) :
    Spectrum p (fun b => x + y * rowFactor n p b) x (|x| + |y| * ((p : ℝ) - 2)) := by
  classical
  let : NeZero p := ⟨hp.ne_zero⟩
  let a : ZMod p := residue n p
  have ha : IsUnit a := (ZMod.isUnit_iff_coprime _ _).mpr (residue_unit hp)
  let A := fun χ : DirichletCharacter ℂ p =>
    if χ = 1 then (x : ℂ) else -(y : ℂ) * χ a⁻¹
  have hA : A 1 = (x : ℂ) := ite_eq_left rfl
  have hA' (χ : DirichletCharacter ℂ p) (hχ : χ ∈ univ.erase 1) :
      A χ = -(y : ℂ) * χ a⁻¹ := ite_eq_right (mem_erase.mp hχ).1
  refine ⟨A, hA, ?_, ?_⟩
  · rw [← sum_erase_add univ _ (mem_univ 1), hA, Complex.norm_real, Real.norm_eq_abs, add_comm]
    refine add_le_add le_rfl (le_trans ?_
      (mul_le_mul_of_nonneg_left (local_l1 hp a) (abs_nonneg y)))
    rw [mul_sum]
    apply sum_le_sum
    intro χ hχ
    rw [hA' χ hχ, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  intro b hb
  have hb' : IsUnit (b : ZMod p) := (ZMod.isUnit_iff_coprime _ _).mpr hb
  have hB : (rowFactor n p b : ℂ) =
      -∑ χ ∈ (univ : Finset (DirichletCharacter ℂ p)).erase 1, χ a⁻¹ * χ (b : ZMod p) := by
    rw [← local_factor ha hb', Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
    have he : a = (b : ZMod p) ↔ bad n p b := by
      rw [eq_comm]
      exact ZMod.natCast_eq_natCast_iff _ _ _
    by_cases h : bad n p b <;> simp [rowFactor, hit, he, h]
  rw [← sum_erase_add univ _ (mem_univ 1), hA, MulChar.one_apply hb', mul_one,
    Complex.ofReal_add, Complex.ofReal_mul, hB, mul_neg, ← neg_mul, mul_sum, add_comm]
  congr 1
  apply sum_congr rfl
  intro χ hχ
  rw [hA' χ hχ, mul_assoc]

theorem local_indicator_spectrum (hp : p.Prime) :
    Spectrum p (hit n p) (1 / ((p : ℝ) - 1)) 1 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  let u : ℝ := 1 / ((p : ℝ) - 1)
  have hu : 0 < u := one_div_pos.mpr hp1
  have h := local_affine_spectrum n hp u (-u)
  have he : (fun b => u + -u * rowFactor n p b) = hit n p := by
    funext b
    unfold rowFactor u
    field_simp
    ring
  have hL : |u| + |-u| * ((p : ℝ) - 2) = 1 := by
    rw [abs_neg, abs_of_pos hu]
    unfold u
    field_simp
    ring
  rw [he, hL] at h
  exact h

theorem local_single_spectrum (hp : p.Prime) :
    Spectrum p (rowFactor n p) 0 ((p : ℝ) - 2) := by
  simpa using local_affine_spectrum n hp 0 1

/-- At a repeated prime, the square is `(p-2) - (p-3) B`.
Its principal coefficient is `p-2` and the total budget is `(p-2)^2`. -/
theorem local_square_spectrum (hp : p.Prime) (h3 : 3 ≤ p) :
    Spectrum p (fun b => rowFactor n p b ^ 2) ((p : ℝ) - 2) (((p : ℝ) - 2) ^ 2) := by
  have h3' : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have h := local_affine_spectrum n hp ((p : ℝ) - 2) (-((p : ℝ) - 3))
  have he : (fun b => ((p : ℝ) - 2) + -((p : ℝ) - 3) * rowFactor n p b) =
      fun b => rowFactor n p b ^ 2 := by
    funext b
    unfold rowFactor hit
    split <;> ring
  have hL : |(p : ℝ) - 2| + |-((p : ℝ) - 3)| * ((p : ℝ) - 2) =
      ((p : ℝ) - 2) ^ 2 := by
    rw [abs_neg, abs_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 2),
      abs_of_nonneg (by linarith : 0 ≤ (p : ℝ) - 3)]
    ring
  rw [he, hL] at h
  exact h

end Fourier
end Conjectures.Goldbach.GmxRoughFifthMass
