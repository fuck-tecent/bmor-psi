import Conjectures.Goldbach.Anon13Eventual.ApDefs

noncomputable section
namespace AP
open Filter Polynomial

def Roots (c : List ℤ) (Z : Fin c.length → ℂ) : Prop :=
  Function.Injective Z ∧ ∀ i, aeval (Z i) (charP c) = 0

def Base (c v : List ℤ) (A Z : Fin c.length → ℂ) : Prop :=
  Roots c Z ∧ ∀ n < c.length, powerSum A Z n = ((v.getD n 0 : ℤ) : ℂ)

def Block {k m d : ℕ} (r : ℕ) (A Z : Fin k → ℂ) (ρ : ℝ)
    (a w : Fin m → ℂ) (b y : Fin d → ℂ) : Prop :=
  0 < ρ ∧ (m = 0 → d = 0) ∧ Function.Injective w ∧ Function.Injective y ∧
  (∀ i, a i ≠ 0 ∧ ‖w i‖ = 1 ∧ ∃ j, (ρ : ℂ) * w i = Z j ^ period k) ∧
  (∀ i, ‖y i‖ < ρ ∧ ∃ j, y i = Z j ^ period k) ∧
  (∀ n < k + m + d, powerSum A Z (1 + r + period k * n) =
    (ρ : ℂ)^n * powerSum a w n + powerSum b y n)

def Good {m : ℕ} (a w : Fin m → ℂ) (M : ℕ) : Prop :=
  ∀ u : Fin m → ℂ, (∀ i, ‖u i‖ = 1) → closeRel w u M →
    0 ≤ (∑ i, a i * u i).re

def Pass {m : ℕ} (a w : Fin m → ℂ) (M : ℕ) : Prop :=
  ∀ n ≤ M, 0 ≤ (powerSum a w n).re

def GoodAt {k : ℕ} (P : ∀ {m : ℕ}, (Fin m → ℂ) → (Fin m → ℂ) → ℕ → Prop)
    (M r : ℕ) (A Z : Fin k → ℂ) : Prop :=
  ∃ m ≤ k, ∃ d ≤ k, ∃ (ρ : ℝ) (a w : Fin m → ℂ) (b y : Fin d → ℂ),
    Block r A Z ρ a w b y ∧ P a w M

def Accept (c v : List ℤ) (M : ℕ) : Prop :=
  ∃ A Z : Fin c.length → ℂ, Base c v A Z ∧
    ∀ r < period c.length, GoodAt (@Good) M r A Z

def Reject (c v : List ℤ) (M : ℕ) : Prop :=
  ∃ A Z : Fin c.length → ℂ, Base c v A Z ∧
    ∃ r < period c.length, GoodAt (fun a w t => ¬ Pass a w t) M r A Z
end AP
