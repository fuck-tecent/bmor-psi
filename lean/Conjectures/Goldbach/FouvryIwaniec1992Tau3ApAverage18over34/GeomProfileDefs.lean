import Mathlib

/-! Uniform inequalities used by the height interpolation and level descent. -/

namespace Dwork.Tau.Mean.Geom

def ThinBound (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      E M R T ≤ C * (M * R * T) ^ ε * (R + M + T / M)

def WeilBound (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      E M R T ≤ C * (M * R * T) ^ ε * (R + M * Real.sqrt T)

def HeightStep (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
    ∀ z : ℝ, 1 ≤ z → z ≤ T →
      E M R T ≤ C * (M * R * T) ^ ε *
        (R + M * z + Real.sqrt (E M R (T / z) * E M R (T * z)))

def LevelStep (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T →
      E M R T ≤ C * (M * R * T) ^ ε * (R + M) ∨
      ∃ S : ℝ, 1 ≤ S ∧ S ≤ K * T / R ∧
        E M R T ≤ C * (M * R * T) ^ ε * (R + M + E M S (min T (R * S)))

def ProfileBound (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M R T : ℝ, 32 ≤ M → M ≤ R → 1 ≤ T →
      E M R T ≤ C * (M * R * T) ^ ε * (R + Real.sqrt T)

end Dwork.Tau.Mean.Geom
