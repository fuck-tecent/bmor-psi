import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField MeasureTheory
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def idealOne (K : Type) [Field K] [NumberField K] : Ideal (𝓞 K) →*₀ ℂ where
  toFun I := if I = 0 then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' I J := by
    by_cases hI : I = 0
    · simp [hI]
    by_cases hJ : J = 0
    · simp [hJ]
    rw [ite_eq_right (mul_ne_zero hI hJ), ite_eq_right hI, ite_eq_right hJ, one_mul]

lemma idealOne_apply {I : Ideal (𝓞 K)} (hI : I ≠ 0) : idealOne K I = 1 :=
  ite_eq_right hI

lemma norm_idealOne_le_one (I : Ideal (𝓞 K)) : ‖idealOne K I‖ ≤ 1 := by
  by_cases hI : I = 0
  · rw [hI, map_zero, norm_zero]; exact zero_le_one
  · rw [idealOne_apply hI, norm_one]

def qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, ξ I

def qPrimeCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ I ∈ idealLayer K n, (vm I : ℂ) * ξ I

def qLogCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else qPrimeCoeff ξ n / (Real.log (n : ℝ) : ℂ)

def qDirSum (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, ξ I

def qTail (ξ : Ideal (𝓞 K) →*₀ ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

def qLFunction (ξ : Ideal (𝓞 K) →*₀ ℂ) (s : ℂ) : ℂ :=
  s * qTail ξ 1 s

def DirBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖∑ I ∈ idealBall K N, ξ I‖ ≤ D * (N : ℝ) ^ (1-δ)

end CMGold
end
