import Mathlib

theorem Conjectures.Cuts.Refuted4fb89c456f6943a9cbf0f46 : ¬ (by
  classical
  exact (let smooth : ℕ → ℕ → Prop := fun z d => 1 ≤ d ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → p < z; let sifted : Finset ℕ → ℕ → ℕ := fun A y => (A.filter (fun n => ∀ p : ℕ, Nat.Prime p → p < y → ¬ p ∣ n)).card; (∀ (A : Finset ℕ) (w z : ℕ), 2 ≤ w → w ≤ z → ((sifted A z : ℤ) = (sifted A w : ℤ) - ∑ p ∈ (Finset.Ico w z).filter Nat.Prime, (sifted (A.filter (fun n => p ∣ n)) p : ℤ))) ∧ (∀ (A : Finset ℕ) (z D : ℕ) (lam : ℕ → ℝ), 2 ≤ z → 1 ≤ D → lam 1 = 1 → (∀ d, D < d → lam d = 0) → (sifted A z : ℝ) ≤ ∑ n ∈ A, (∑ d ∈ n.divisors.filter (fun d => smooth z d), lam d) ^ 2) ∧ (∀ (κ K : ℝ), 0 < κ → 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℕ) (X : ℝ) (g : ℕ → ℝ) (z : ℕ) (s : ℝ), 0 < X → 2 ≤ z → 2 ≤ s → (∀ d, 0 ≤ g d) → g 1 = 1 → (∀ a b, Nat.Coprime a b → g (a * b) = g a * g b) → (∀ p, Nat.Prime p → g p < 1) → (∀ w₁ w₂ : ℕ, 2 ≤ w₁ → w₁ ≤ w₂ → ∏ p ∈ (Finset.Ico w₁ w₂).filter Nat.Prime, (1 - g p)⁻¹ ≤ (Real.log (w₂ : ℝ) / Real.log (w₁ : ℝ)) ^ κ * (1 + K / Real.log (w₁ : ℝ))) → let V : ℝ := ∏ p ∈ (Finset.range z).filter Nat.Prime, (1 - g p); let D : ℕ := Nat.floor ((z : ℝ) ^ s); let rem : ℝ := ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ smooth z d), |((A.filter (fun n => d ∣ n)).card : ℝ) - X * g d|; |(sifted A z : ℝ) - X * V| ≤ C * Real.exp (-s) * X * V + rem) ∧ (∀ (ε K : ℝ), 0 < ε → 1 ≤ K → ∃ (L : ℕ) (eγ : ℝ), 1 ≤ L ∧ (178 : ℝ) / 100 ≤ eγ ∧ eγ ≤ (179 : ℝ) / 100 ∧ ∀ (A : Finset ℕ) (X : ℝ) (g : ℕ → ℝ) (z M N : ℕ), 0 < X → 2 ≤ z → 1 ≤ M → 1 ≤ N → (z : ℝ) ≤ ((M * N : ℕ) : ℝ) → (∀ d, 0 ≤ g d) → g 1 = 1 → (∀ a b, Nat.Coprime a b → g (a * b) = g a * g b) → (∀ p, Nat.Prime p → g p < 1) → (∀ w₁ w₂ : ℕ, 2 ≤ w₁ → w₁ ≤ w₂ → ∏ p ∈ (Finset.Ico w₁ w₂).filter Nat.Prime, (1 - g p)⁻¹ ≤ (Real.log (w₂ : ℝ) / Real.log (w₁ : ℝ)) * (1 + K / Real.log (w₁ : ℝ))) → let V : ℝ := ∏ p ∈ (Finset.range z).filter Nat.Prime, (1 - g p); let s : ℝ := Real.log ((M * N : ℕ) : ℝ) / Real.log (z : ℝ); ∃ (α β : Fin L → ℕ → ℝ), (∀ l m, |α l m| ≤ 1) ∧ (∀ l n, |β l n| ≤ 1) ∧ let R : ℝ := ∑ l : Fin L, |∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, α l m * β l n * (((A.filter (fun a => (m * n) ∣ a)).card : ℝ) - X * g (m * n))|; (s ≤ 3 → (sifted A z : ℝ) ≤ X * V * (2 * eγ / s + ε) + R) ∧ (2 ≤ s → s ≤ 4 → X * V * (2 * eγ * Real.log (s - 1) / s - ε) - R ≤ (sifted A z : ℝ))))) := by
  classical
  intro claimed
  let lam : ℕ → ℝ := fun d => if d = 1 then 1 else 0
  have htail : ∀ d : ℕ, 1 < d → lam d = 0 := by
    intro d hd
    simp [lam, ne_of_gt hd]
  have bound := claimed.2.1 ({0} : Finset ℕ) 2 1 lam (by decide) (by decide)
    (by simp [lam]) htail
  have keep : ∀ p : ℕ, p.Prime → p < 2 → ¬ p ∣ (0 : ℕ) := by
    intro p hp hlt
    exact False.elim ((not_lt_of_ge hp.two_le) hlt)
  have filtered : ({0} : Finset ℕ).filter
      (fun n => ∀ p : ℕ, p.Prime → p < 2 → ¬ p ∣ n) = {0} := by
    apply Finset.filter_eq_self.mpr
    intro n hn
    obtain rfl := Finset.mem_singleton.mp hn
    exact keep
  change (((({0} : Finset ℕ).filter
    (fun n => ∀ p : ℕ, p.Prime → p < 2 → ¬ p ∣ n)).card : ℝ) ≤ _) at bound
  rw [filtered] at bound
  norm_num [Nat.divisors_zero] at bound
