import Conjectures.LonelyRunner.TripleProjectionCoverBounds.Large

open TripleCover

theorem Conjectures.LonelyRunner.TripleProjectionCoverBounds : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun y => min (Int.fract y) (1 - Int.fract y)
    let vol : Set ℝ → ℝ := fun S => MeasureTheory.volume.real S
    let I : Set ℝ := Set.Ioo 0 1
    (∀ (k : ℕ) (L x : ℝ) (b : Fin k → ℤ), Function.Injective b →
      3 ≤ k → 0 < x → x < L → L < 1 / 2 → 0 < (k : ℝ) * x - ((k : ℝ) * L - 1) →
      vol {t ∈ I | ∀ y : ℝ, ∃ i, ρ (y + (b i : ℝ) * t) ≤ L / 2} ≤
        (Nat.choose k 2 : ℝ) * x ^ 2 / ((k : ℝ) * x - ((k : ℝ) * L - 1))) →
    ∀ (p : ℕ) (u : ℤ) (a : Fin 11 → ℤ) (c : Fin 11 → ℕ),
      Nat.Prime p → 400 < p → ¬ (p : ℤ) ∣ u → (∀ i, 1 ≤ c i ∧ c i ≤ 3) →
      let V : Fin 11 → ℤ := fun i => (p : ℤ) * a i + (c i : ℤ) * u
      Function.Injective (fun i => (V i).natAbs) →
      let n₃ := (Finset.univ.filter (fun i : Fin 11 => c i = 3)).card
      let bad : Set ℝ := {τ ∈ I | ∀ l : Fin p, ∃ i,
        ρ ((V i : ℝ) * (τ + (l.val : ℝ)) / (p : ℝ)) ≤ 1 / 20}
      (n₃ = 11 → vol bad ≤ 51 / 220) ∧
      (n₃ = 10 → vol bad ≤ 27 / 200) ∧
      (n₃ = 9 → bad = ∅) ∧
      (n₃ = 8 → ∀ i j : Fin 11, i ≠ j → c i < 3 → c j < 3 →
        (c i = 1 ∧ c j = 1 → vol bad ≤ 67 / 300) ∧
        (c i ≠ c j → vol bad ≤ 37 / 150) ∧
        (c i = 2 ∧ c j = 2 → vol bad ≤ 7 / 30))) := by
  intro ρ vol I H p u a c hp hp' hu hc V hinj n₃ bad
  have hs : Spread (badSet p u a c) a c := fun _ ht => ⟨ht.1,broaden hp hp' hu hc ht⟩
  change Function.Injective (fun i => (speed p u a c i).natAbs) at hinj
  exact ⟨eleven H hinj hp hp' hu, ten H hinj hc hs, nine hc hs, eight hc hs⟩
