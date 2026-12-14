import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.N23MainGrid

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField Filter CMGold CMGold.BoxGrid
open scoped Classical nonZeroDivisors
noncomputable section
namespace N23Main

variable {K : Type} [Field K] [NumberField K]

def MainGen (g : Ideal (𝓞 K) → 𝓞 K) : Prop :=
  ∀ I : Ideal (𝓞 K), I ≠ 0 → I.IsPrincipal → I = spanI (g I)

def direction (z : 𝓞 K) : Arch K :=
  ((nrm z:ℝ)^(1/(deg K:ℝ)))⁻¹ • emb z

def mainSum (κ : ℝ) {d : 𝓞 K} (χ : QChar d) (g : Ideal (𝓞 K) → 𝓞 K)
    (F : Arch K → ℂ) (I : Ideal (𝓞 K)) : ℂ :=
  ∑ᶠ u : (𝓞 K)ˣ, ((vm I:ℂ) * qCharEval χ (g I * (u:𝓞 K)) -
    if χ = 1 then (κ:ℂ) else 0) * F (emb (u:𝓞 K) * direction (g I))

variable [IsTotallyComplex K]

def shellF (c : ℤ) (X P i : ℕ) (h : Fr K) (z : Arch K) : ℂ :=
  boxWeight c X h (edge P i • z)

def discretized (c : ℤ) (X P D : ℕ) (h : Fr K) (κ : ℝ) {d : 𝓞 K} (χ : QChar d)
    (g : Ideal (𝓞 K) → 𝓞 K) : ℂ :=
  ∑ i ∈ Finset.range (D*P), ∑ I ∈ (shell K X P i).filter (fun I => I.IsPrincipal),
    mainSum κ χ g (shellF c X P i h) I

def KernelEstimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (c : ℤ)
    (κ : ℝ) (D : ℕ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ {X P Q : ℕ}, 0 < X → 1 ≤ Real.log X → 1 ≤ P →
    ∀ {h : Fr K}, near Q X h → ∀ {d : 𝓞 K}, d ≠ 0 → ∀ χ : QChar d,
    ∀ {g : Ideal (𝓞 K) → 𝓞 K}, MainGen g →
      ‖boxCharError c X h κ χ - discretized c X P D h κ χ g‖ ≤
       C * (X:ℝ)^deg K * (((Q:ℝ)+1)*Real.log X/P)

end N23Main
end
