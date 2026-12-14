import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.Units
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ArchModes

/- A single discrepancy compares prime powers to the underlying ideal lattice.
For a nonprincipal finite character the comparison weight vanishes. -/
open NumberField
open scoped Classical
noncomputable section
namespace CMGoldNine

def boxCross {K : Type} [Field K] [NumberField K] [IsPrincipalIdealRing (𝓞 K)]
    (κ : ℝ) {d : 𝓞 K} (χ : QChar d) (I : Ideal (𝓞 K)) : ℂ :=
  (vm I : ℂ) * qCharEval χ (gen I) - if χ = 1 then (κ : ℂ) else 0

def ModeEstimate (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [IsPrincipalIdealRing (𝓞 K)] (κ : ℝ) : Prop :=
  ∃ k : ℕ, ∀ B : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {d : 𝓞 K}, d ≠ 0 → ∀ (χ : QChar d) (m : DIdx K → ℤ), ModeCompat χ m →
      ∀ N : ℕ, 2 ≤ N →
        ‖∑ I ∈ idealBall K N, boxCross κ χ I * mode χ m (emb (gen I))‖ ≤
          C * ((nrm d : ℝ) + ‖fun i => (m i : ℝ)‖ + 2) ^ k * N / Real.log N ^ B

end CMGoldNine
end
