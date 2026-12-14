import Main
import Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin.Goldbach.DoubleSieveBoxMellin

/-
SPDX-License-Identifier: Apache-2.0
Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem Conjectures.EmberEdisonNumberTheory.FrontierBoxMellin :
    (∀ K : ℝ, 0 < K →
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (τ u : ℝ), 2 ≤ u →
      ‖(Finset.Icc 1 ⌊u⌋₊).sum (fun n =>
          ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
            (n : ℂ) ^ (-(τ * Complex.I))) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
          K * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2) →
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    let primes : ℝ → ℝ → Finset ℕ := fun a b => (Finset.Icc 1 ⌊b⌋₊).filter (fun p => p.Prime ∧ a < (p : ℝ))
    let atoms : List (ℝ × ℝ) → ℝ → ℂ := List.foldr (fun (e : ℝ × ℝ) (f : ℝ → ℂ) x =>
      (primes e.1 e.2).sum (fun p => χ (p : ZMod q) * f (x / p))) (fun x => if 1 ≤ x then 1 else 0)
    let cont : List (ℝ × ℝ) → ℝ → ℝ := List.foldr (fun (e : ℝ × ℝ) (f : ℝ → ℝ) x =>
      intervalIntegral (fun t : ℝ => f (x / t) / Real.log t) e.1 e.2 MeasureTheory.volume) (fun x => if 1 ≤ x then 1 else 0)
    ∀ (l : List (ℝ × ℝ)), l ≠ [] → l.length ≤ 5 →
    ∀ (A amax T₀ Lg : ℝ), 1 ≤ A → 1 ≤ T₀ →
    (∀ e ∈ l, 1 ≤ e.1 ∧ e.1 ≤ e.2 ∧ e.2 ≤ 2 * e.1 ∧ A ≤ e.1 ∧ e.1 ≤ amax) →
    (χ = 1 → ∀ e ∈ l, 2 ≤ e.1) → Real.log (4 * q * amax * (T₀ + 2)) ≤ Lg →
    ∀ θ : ℝ, 0 ≤ θ → θ ≤ 5 →
    let P := (l.map Prod.fst).prod
    let W : ℝ → ℂ := fun y => atoms l (Real.exp y) -
      (if χ = 1 then ((cont l (Real.exp y) : ℝ) : ℂ) else 0)
    let F : ℝ → ℝ := fun y => ‖W (y + θ) - W y‖ ^ 2
    MeasureTheory.Integrable F MeasureTheory.volume ∧
    MeasureTheory.integral MeasureTheory.volume F ≤
      θ * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) * P) +
      θ ^ 2 * (2 * (44 * ((9 * K + 5) * Lg ^ 2)) ^ (2 * l.length) *
        (if χ = 1 then P ^ 2 / A else 0)) + 3 * (2 * 21 ^ l.length * P) ^ 2 / T₀) := by
  intro K hK hT q _ χ
  let primes : ℝ → ℝ → Finset ℕ := fun a b => (Finset.Icc 1 ⌊b⌋₊).filter (fun p => p.Prime ∧ a < (p : ℝ))
  have hatom (l : List (ℝ × ℝ)) :
      l.foldr (fun (e : ℝ × ℝ) (f : ℝ → ℂ) x =>
      (primes e.1 e.2).sum (fun p => χ (p : ZMod q) * f (x / p))) (fun x => if 1 ≤ x then 1 else 0) =
        Goldbach.DSBox.atom χ l := by
    induction l with
    | nil => exact funext (fun x => (Goldbach.DSBox.atom_nil χ x).symm)
    | cons e l ih =>
      funext x
      simp only [List.foldr_cons, ih, Goldbach.DSBox.atom_cons, Goldbach.DSBox.primesIn, primes]
  have hcont (l : List (ℝ × ℝ)) :
      l.foldr (fun (e : ℝ × ℝ) (f : ℝ → ℝ) x =>
      intervalIntegral (fun t : ℝ => f (x / t) / Real.log t) e.1 e.2 MeasureTheory.volume) (fun x => if 1 ≤ x then 1 else 0) =
        Goldbach.DSBox.cont l := by
    induction l with
    | nil => exact funext (fun x => (Goldbach.DSBox.cont_nil x).symm)
    | cons e l ih =>
      funext x
      simp only [List.foldr_cons, ih, Goldbach.DSBox.cont_cons]
  dsimp only
  intro l hne hlen A amax T₀ Lg hA hT₀ hl hχ hLg θ hθ hθ'
  rw [hatom l, hcont l]
  exact Goldbach.DSBox.box_energy hK hT χ hne hlen hA hT₀ hl hχ hLg hθ hθ'
