import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMHeckeDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMShape

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

def tri (N n : ℕ) : ℝ := max 0 (1 - (n : ℝ) / N)

def smCount (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ :=
  ∑ I ∈ idealBall K N, (tri N (Ideal.absNorm I) : ℂ) * ξ I

def smRatio (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) : ℂ := smCount ξ N / (N : ℂ)

def SmError (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) (b : ℂ) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ‖smCount ξ N - (N : ℂ) * b‖ ≤ D * (N : ℝ) ^ (1-δ)

def DilationBound (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop :=
  ∀ N k : ℕ, 1 ≤ N → 1 ≤ k →
    ‖smCount ξ (k ^ deg K * N) - (k : ℂ) ^ deg K * smCount ξ N‖ ≤
      (k : ℝ) ^ deg K * D * (N : ℝ) ^ (1-δ)

structure GoodMode (ψ : Arch K → ℂ) (L : ℝ) : Prop where
  one_le : 1 ≤ L
  norm : ∀ x : Arch K, (∀ v, x v ≠ 0) → ‖ψ x‖ = 1
  mul : ∀ {x y : Arch K}, (∀ v, x v ≠ 0) → (∀ v, y v ≠ 0) → ψ (x*y) = ψ x * ψ y
  scale : ∀ x : Arch K, (∀ v, x v ≠ 0) → ∀ r : ℝ, 0 < r → ψ (r • x) = ψ x
  lip : ∀ (x y : Arch K) (r : ℝ), 0 < r → (∀ v, r ≤ ‖x v‖) → (∀ v, r ≤ ‖y v‖) →
    ‖ψ x - ψ y‖ ≤ L * ‖x-y‖ / r

def smWeight (ψ : Arch K → ℂ) (N : ℕ) (x : 𝓞 K) : ℂ :=
  (tri N (nrm x) : ℂ) * (shape (emb x) : ℂ) * ψ (emb x)

lemma tri_nonneg (N n : ℕ) : 0 ≤ tri N n := le_max_left _ _

lemma tri_le_one (N n : ℕ) : tri N n ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tri_of_le {N n : ℕ} (hn : n ≤ N) : tri N n = 1 - (n : ℝ) / N := by
  rcases eq_or_ne N 0 with rfl|hN
  · simp [tri]
  exact max_eq_right (sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn)))

lemma tri_of_lt {N n : ℕ} (hN : 0 < N) (hn : N < n) : tri N n = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div (by positivity : (0:ℝ) < N)).mpr
    (by exact_mod_cast hn.le)))

end CMGold
end
