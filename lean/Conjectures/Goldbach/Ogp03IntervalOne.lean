import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Transfer

/-!
Uniform short intervals with one controlled multiplicative function.

The free smooth coefficient contains all small primes, including powers.
The remaining squarefree rough factor is Möbius. A harmonic Rankin bound
allows a larger smoothness threshold while leaving the prime pools fixed.
After the two signed cancellation estimates only one exceptional set
is charged, on the progression itself.
-/

theorem Conjectures.Goldbach.Ogp03IntervalOne : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    ∀ D K δ ε : ℝ, 0 < D → 0 < K → 0 < δ → δ < 1 → 0 < ε → ε < 1/2 →
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → B f → B g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    let M := fun F : ℕ → ℂ => ∀ p : ℕ, Nat.Prime p → Real.exp (L^(1-δ)) < (p : ℝ) → F p = -1
    (M f ∨ M g) → ∀ a H : ℝ, X ≤ a → a+H ≤ 2*X → X/L^D ≤ H →
    ∀ S : Finset ℕ, (∀ n : ℕ, (a < n ∧ (n : ℝ) < a+H) → n ∈ S) → (∀ n ∈ S, a ≤ n ∧ (n : ℝ) ≤ a+H) →
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C * L^(-1/2+ε)) := by
  dsimp only
  intro D K δ ε hd hk hd0 hd1 he he'
  simpa only [neg_div,Ogp.Raw,Ogp.Large,Ogp.requireAt,Bool.false_eq_true,↓reduceIte,Ogp.corr]
    using Ogp.interval le_rfl Ogp.rate_one hd hk hd0 hd1 he he'
