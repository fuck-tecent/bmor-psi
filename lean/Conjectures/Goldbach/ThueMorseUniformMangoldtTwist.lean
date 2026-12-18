import Mathlib
import Conjectures.Goldbach.ThueMorseUniformMangoldtTwist.Combine

open UniformTM

private lemma identification (θ : ℝ) (n : ℕ) :
    fDigit 2 θ n = (-1:ℂ)^(Nat.digits 2 n).sum *
        Complex.exp (((2*Real.pi*(θ*(n:ℝ)) : ℝ) : ℂ)*Complex.I) := by
  unfold fDigit sumDigits
  rw [eAdd_add, mul_comm (1/2:ℝ), eAdd_nat_mul, half]
  refine congrArg (_ * ·) ?_
  unfold eAdd
  congr 1
  push_cast
  ring

theorem Conjectures.Goldbach.ThueMorseUniformMangoldtTwist : (by
  classical
  exact
    let t := fun n : ℕ => (-1 : ℂ)^(Nat.digits 2 n).sum
    let e := fun x : ℝ => Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X → ∀ θ : ℝ,
      ‖∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℂ) *
        t n * e (θ*(n:ℝ))‖ ≤ C * (X:ℝ) ^ (1-(47:ℝ)/200000)) := by
  classical
  obtain ⟨N₀,hN⟩ := uniform_large (q := 2) le_rfl rfl
  let A : ℝ := ∑ n ∈ Finset.Icc 1 N₀, ArithmeticFunction.vonMangoldt n
  have ha : 0 ≤ A := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  refine ⟨A+1, by linarith, ?_⟩
  intro X hX θ
  change ‖∑ n ∈ Finset.Icc 1 X, (ArithmeticFunction.vonMangoldt n : ℂ) *
    (-1:ℂ)^(Nat.digits 2 n).sum *
    Complex.exp (((2*Real.pi*(θ*(n:ℝ)) : ℝ) : ℂ)*Complex.I)‖ ≤ _
  simp_rw [mul_assoc (ArithmeticFunction.vonMangoldt _ : ℂ), ← identification]
  have hx : (1:ℝ) ≤ (X:ℝ) ^ (1-(47:ℝ)/200000) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
  rcases le_total N₀ X with hl | hs
  · exact (hN θ X hl).trans (le_mul_of_one_le_left (by linarith) (by linarith))
  · refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, norm_fDigit, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    have hsub : Finset.Icc 1 X ⊆ Finset.Icc 1 N₀ :=
      Finset.Icc_subset_Icc le_rfl hs
    have hle : ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n ≤ A :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
    exact hle.trans ((show A ≤ A+1 by linarith).trans (le_mul_of_one_le_right (by linarith) hx))
