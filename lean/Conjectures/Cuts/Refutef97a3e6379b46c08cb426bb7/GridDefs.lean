import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.Defs

noncomputable section
namespace PreGcd
open Finset Real

def grid {k : ℕ} (B : Fin k → ℕ) := Fintype.piFinset fun i => Icc 1 (B i)

def badLo (W d p : ℕ) (x : Fin 3 → ZMod p) : Prop :=
  (d:ZMod p)*x 1+1 = 0 ∨ (d:ZMod p)*x 2+1 = 0 ∨
  (W:ZMod p)*x 0 = (d:ZMod p)*x 1 ∨ (W:ZMod p)*x 0 = (d:ZMod p)*x 2

def badHi (W u v p : ℕ) (x : Fin 2 → ZMod p) : Prop :=
  (u:ZMod p)*x 1+1 = 0 ∨ (v:ZMod p)*x 1+1 = 0 ∨
  (W:ZMod p)*x 0 = (u:ZMod p)*x 1 ∨ (W:ZMod p)*x 0 = (v:ZMod p)*x 1

open scoped Classical in
def badFrac {k : ℕ} (bad : (p : ℕ) → (Fin k → ZMod p) → Prop) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    (((univ : Finset (Fin k → ZMod p)).filter (bad p)).card:ℝ) / (p:ℝ)^k
  else 0

def primesTo (z : ℕ) := (Icc 101 z).filter Nat.Prime

def hit {k : ℕ} (bad : (p : ℕ) → (Fin k → ZMod p) → Prop) (p : ℕ) (x : Fin k → ℕ) : Prop :=
  bad p fun i => (x i : ZMod p)

open scoped Classical in
def gridSift {k : ℕ} (B : Fin k → ℕ) (z : ℕ)
    (bad : (p : ℕ) → (Fin k → ZMod p) → Prop) :=
  (grid B).filter fun x => ∀ p ∈ primesTo z, ¬ hit bad p x

def massCond (W D : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, p.Prime → 100 < p → 0 ≤ g p ∧ g p ≤ 4 / (p:ℝ) ∧
    (¬p ∣ D → 4 / (p:ℝ) - 12 / (p:ℝ)^2 -
      (if p ∣ W then 1 / (p:ℝ) else 0) ≤ g p)

end PreGcd
