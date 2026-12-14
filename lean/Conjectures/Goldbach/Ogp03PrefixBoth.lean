import Mathlib
import Main
import Conjectures.Goldbach.Ogp03IntervalBoth
import Conjectures.Goldbach.Ogp03PrefixOne

/- The initial interval transfer is uniform in the exponent. Apply it
with both inputs controlled and with the simultaneous exception bound. -/
theorem Conjectures.Goldbach.Ogp03PrefixBoth : (by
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
    M f → M g → let H := X
    let S := Finset.Icc 1 ⌊X⌋₊
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C * L^(-1+ε)) := by
  dsimp only
  intro D K δ ε hd hk hd0 hd1 he he'
  simpa only [Ogp.Raw,Ogp.Large,Ogp.requireAt,↓reduceIte,Ogp.corr,and_imp] using
    Ogp.initial (by norm_num : (1:ℝ)/2 ≤ 1) Ogp.rate_both hd hk hd0 hd1 he he'
