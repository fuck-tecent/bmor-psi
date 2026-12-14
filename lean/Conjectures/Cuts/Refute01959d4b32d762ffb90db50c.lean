import Mathlib

namespace Q13Check

def N (a b c d : ℤ) : ℕ :=
  ((a ^ 2 + b ^ 2 + 3 * c ^ 2 + 3 * d ^ 2) / 4).natAbs

def excluded (a b c d : ℤ) : Prop :=
  (a - c) % 2 = 0 → (b - d) % 2 = 0 →
  (N a b c d).minFac = N a b c d →
  (N (4-a) (6-b) (82-c) (4-d)).minFac ≠ N (4-a) (6-b) (82-c) (4-d)

instance (a b c d : ℤ) : Decidable (excluded a b c d) := by
  unfold excluded
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem check : ∀ (i : Fin 3) (j : Fin 5) (l : Fin 3) (k : Fin 81),
    excluded (i.val + 1) (j.val + 1) (k.val + 1) (l.val + 1) := by
  decide +kernel

end Q13Check

theorem Conjectures.Cuts.Refute01959d4b32d762ffb90db50c : ¬ (by
  classical
  exact
    let isPosMaxPrime13 : ℤ → ℤ → ℤ → ℤ → Prop := fun y₀ y₁ y₂ y₃ =>
      0 < y₀ ∧ 0 < y₁ ∧ 0 < y₂ ∧ 0 < y₃ ∧
      Even (y₀ - y₂) ∧ Even (y₁ - y₃) ∧
      (4 : ℤ) ∣ (y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) ∧
      ((y₀ ^ 2 + y₁ ^ 2 + 3 * y₂ ^ 2 + 3 * y₃ ^ 2) / 4).natAbs.Prime
    ∀ w₀ w₁ w₂ w₃ : ℤ,
      2 ≤ w₀ → 2 ≤ w₁ → 2 ≤ w₂ → 2 ≤ w₃ →
      ∃ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℤ,
        isPosMaxPrime13 p₀ p₁ p₂ p₃ ∧ isPosMaxPrime13 q₀ q₁ q₂ q₃ ∧
        p₀ + q₀ = 2 * w₀ ∧ p₁ + q₁ = 2 * w₁ ∧ p₂ + q₂ = 2 * w₂ ∧ p₃ + q₃ = 2 * w₃) := by
  intro h
  obtain ⟨a,b,c,d,e,f,g,i,⟨ha,hb,hc,hd,⟨u,hu⟩,⟨v,hv⟩,_,hp⟩,
    ⟨he,hf,hg,hi,_,_,_,hq⟩,h₁,h₂,h₃,h₄⟩ :=
    h 2 3 41 2 (by decide) (by decide) (by decide) (by decide)
  have hn := Q13Check.check ⟨(a-1).toNat, by omega⟩ ⟨(b-1).toNat, by omega⟩
    ⟨(d-1).toNat, by omega⟩ ⟨(c-1).toNat, by omega⟩
  dsimp only at hn
  rw [show ((a-1).toNat : ℤ) + 1 = a by omega, show ((b-1).toNat : ℤ) + 1 = b by omega,
      show ((c-1).toNat : ℤ) + 1 = c by omega, show ((d-1).toNat : ℤ) + 1 = d by omega] at hn
  unfold Q13Check.excluded at hn
  rw [show 4-a = e by omega, show 6-b = f by omega, show 82-c = g by omega,
      show 4-d = i by omega] at hn
  exact hn (by omega) (by omega) hp.minFac_eq hq.minFac_eq
