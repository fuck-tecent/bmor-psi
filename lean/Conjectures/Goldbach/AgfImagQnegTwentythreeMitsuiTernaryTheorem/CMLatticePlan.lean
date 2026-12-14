import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMLatticeDefs
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMSWDefs

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open NumberField
noncomputable section
namespace CMGold

def GridBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  ∀ {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
  ∀ {a t : 𝓞 K} {r H : ℝ}, 0 < r → 1 ≤ H →
    (∀ v, r ≤ ‖emb a v‖ ∧ ‖emb a v‖ ≤ H*r) → ht t ≤ H*r →
  ∀ N : ℕ, 1 ≤ N →
    (∑ᶠ y : 𝓞 K, ‖smWeight ψ (nrm a * N) (a*y+t) - smWeight ψ (nrm a * N) (a*y)‖) ≤
      C * L * H ^ k * (N:ℝ)^(1-δ)

def TrivialMode {K : Type} [Field K] [NumberField K] (ψ : Arch K → ℂ) : Prop :=
  ∀ x : Arch K, (∀ v, x v ≠ 0) → ψ x = 1

def SmoothLatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  SmError (idealOne K) δ C ((dedekindZeta_residue K : ℂ) / 2) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      SmError ξ δ (C * L * (nrm d : ℝ) ^ k) 0

def LatticeBound (K : Type) [Field K] [NumberField K] (δ C : ℝ) (k : ℕ) : Prop :=
  (∀ N : ℕ, 1 ≤ N → |((idealBall K N).card:ℝ) - (N:ℝ) * dedekindZeta_residue K| ≤
    C * (N:ℝ)^(1-δ)) ∧
  ∀ {d : 𝓞 K}, d ≠ 0 → ∀ {χ : QChar d} {ψ : Arch K → ℂ} {L : ℝ}, GoodMode ψ L →
    χ ≠ 1 ∨ ¬ TrivialMode ψ → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
    (∀ x : 𝓞 K, x ≠ 0 → ξ (spanI x) = qCharEval χ x * ψ (emb x)) →
      DirBound ξ δ (C * L * (nrm d : ℝ) ^ k)

end CMGold
end
