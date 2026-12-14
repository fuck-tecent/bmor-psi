import Mathlib

theorem Conjectures.Goldbach.LiuSmoothAspecialize : (by
  classical
  exact
    let twin : ℝ := ∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun n => if Even n then 2*twin*∏ p ∈ n.primeFactors, if 2<p then ((p:ℝ)-1)/(p-2:ℝ) else 1 else 0
    let V := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let R := fun (W : ℝ → ℂ) (X : ℝ) (h : ℕ) => ∑ m ∈ Finset.Icc 1 (h-1), (V m:ℂ)*V (h-m)*W (m/X)*star (W ((h-m:ℕ)/X))
    let Good := fun W : ℝ → ℂ => ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) W ∧ HasCompactSupport W ∧ tsupport W ⊆ Set.Ioi 0
    let Small := fun W : ℝ → ℂ => Good W ∧ tsupport W ⊆ Set.Ioo 0 1
    let D := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in (0:ℝ)..y, W u*star (W (y-u))
    let J := fun (W : ℝ → ℂ) (y : ℝ) => ∫ u in Set.Ioi (0:ℝ), W (u+y)*star (W u)
    let Plus := ∀ W, Good W → ∀ ε : ℝ, 0<ε → ∃ C X₀ : ℝ, 0<C ∧ ∀ X : ℝ, X₀≤X → ∀ h : ℕ, 0<h →
      ‖R W X h - (X:ℂ)*S h*D W (h/X)‖ ≤ C*X^((1:ℝ)/2+ε)
    let Diag := ∀ W, Small W → ∀ ε : ℝ, 0<ε → ∃ C : ℝ, 0<C ∧ ∃ M : ℕ, ∀ n : ℕ, M≤n →
      ‖R W n n - (n:ℂ)*S n*D W 1‖ ≤ C*(n:ℝ)^((1:ℝ)/2+ε)
    Plus → Diag) := by
  dsimp only
  intro hPlus W hW ε hε
  obtain ⟨C, X₀, hC, h⟩ := hPlus W hW.1 ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt X₀
  refine ⟨C, hC, max M 1, ?_⟩
  intro n hn
  have hmn : M ≤ n := (le_max_left _ _).trans hn
  have hn0 : 0 < n := (le_max_right _ _).trans hn
  have hx : X₀ ≤ (n : ℝ) := hM.le.trans (by exact_mod_cast hmn)
  have hne : (n : ℝ) ≠ 0 := by positivity
  simpa only [div_self hne, Complex.ofReal_natCast] using h n hx n hn0
