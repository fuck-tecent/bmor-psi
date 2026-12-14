import Mathlib
import Conjectures.Goldbach.BwSphereMeanSquare.Binary.Weights
namespace SpBWA
open SpBW Finset
noncomputable section
def GR : Prop := ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
def w (n : ℕ) := if n.Prime then Real.log (n:ℝ) else 0
def P (S : Finset ℕ) (x : ℝ) := ∑ p ∈ S.filter Nat.Prime, (Real.log (p:ℝ) : ℂ) * e (p*x)
def V (S : Finset ℕ) (x : ℝ) := ∑ n ∈ S, e (n*x)
def c (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℝ) / Nat.totient q
def D (d : ℤ) : ℝ := if d = 0 then 0 else ∏ l ∈ d.natAbs.primeFactors.filter (fun l => 2 < l), (1 + 1 / ((l : ℝ) - 2))
def Q (H : ℝ) := Nat.floor (H ^ ((1 : ℝ) / 4))
def R (q : ℕ) := (Icc 1 q).filter (fun a => Nat.Coprime a q)
def M (H : ℝ) (I J : Finset ℕ) (x : ℝ) := ∑ q ∈ Icc 1 (Q H), ((c q ^ 2 : ℝ) : ℂ) *
    ∑ a ∈ R q, V I (x - (a:ℝ)/q) * V J (x - (a:ℝ)/q)
def A (H : ℝ) (I : Finset ℕ) (x : ℝ) := H⁻¹ * (‖P I x‖ ^ 2 +
    ∑ q ∈ Icc 1 (Q H), c q ^ 2 * ∑ a ∈ R q, ‖V I (x - (a:ℝ)/q)‖ ^ 2)
def OK (C X H : ℝ) (I : Finset ℕ) : Prop := ∃ i j : ℕ, I = Icc i j ∧ 2 ≤ i ∧ i ≤ j ∧ (j:ℝ) ≤ C * X ∧ (I.card : ℝ) ≤ C * H
def Approx (C K : ℝ) : Prop := ∀ (X H : ℝ), 16 ≤ X → Real.sqrt X ≤ H → H ≤ C * X →
  ∀ (I : Finset ℕ), OK C X H I → ∀ (q a : ℕ), 1 ≤ q → (q:ℝ) ≤ H / Real.sqrt X → a.Coprime q →
  ∀ β : ℝ, |β| ≤ 1 → ‖P I (a / (q:ℝ) + β) - (c q : ℂ) * V I β‖ ≤
    K * Real.log X ^ 2 * Real.sqrt q * (Real.sqrt X + H * Real.sqrt |β|)
end
end SpBWA
