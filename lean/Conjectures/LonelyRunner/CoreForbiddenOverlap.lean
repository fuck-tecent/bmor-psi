import Conjectures.LonelyRunner.CoreForbiddenOverlap.Conclusion

/- L-lonely-runner-core-forbidden-overlap
   Problem and outline by lXiaoSel1. Background: Perarnau and Serra,
   https://arxiv.org/abs/2409.20160v3

   Pair and Triple turn intersections into counts of half-open cells.
   Lines, Square and Shift bound columns of the triple count. Coverage
   joins the large-speed bounds with the certified finite searches.
   Expansion and Minimum classify the possible terminal sets and measure
   their unions. Conclusion removes runners down to those terminal sets.
   The indicator-function adaptation is credited in Measure. -/

open CoreOverlap

theorem Conjectures.LonelyRunner.CoreForbiddenOverlap : (by
  classical
  exact
    let bad : ℕ → Set ℝ := fun v => {t ∈ Set.Ioo (0 : ℝ) 1 |
      min (Int.fract ((v : ℝ) * t)) (1 - Int.fract ((v : ℝ) * t)) ≤ 1 / 20}
    let vol : Set ℝ → ℝ := fun s => MeasureTheory.volume.real s
    let saving : Finset ℕ → ℝ := fun T =>
      (T.card : ℝ) / 10 - vol {t : ℝ | ∃ v ∈ T, t ∈ bad v}
    let gain : ℕ → ℕ → ℕ → ℝ := fun a b c =>
      max (vol (bad a ∩ (bad b ∪ bad c)))
        (max (vol (bad b ∩ (bad a ∪ bad c))) (vol (bad c ∩ (bad a ∪ bad b))))
    (∀ T : Finset ℕ, (∀ v ∈ T, 0 < v) → 3 ≤ T.card → T.card ≤ 11 →
      (3 : ℝ) / 190 + ((T.card : ℝ) - 3) * (7 / 500) ≤ saving T) ∧
    (∃ E : Finset (ℕ × ℕ × ℕ), E.card = 138 ∧
      (∀ a b c : ℕ, ((a, b, c) ∈ E ↔
        0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1 ∧ a + b ≠ c ∧
        gain a b c < (7 : ℝ) / 500)) ∧
      (∀ q ∈ E, q.2.2 ≤ 90) ∧ (∃ q ∈ E, q.2.2 = 90) ∧
      let small : ℕ → Finset ℕ → Prop := fun k T =>
        T.card = k ∧ (∀ v ∈ T, 0 < v) ∧ T.gcd id = 1 ∧
          ∀ a b c : ℕ, a ∈ T → b ∈ T → c ∈ T → a < b → b < c →
            let g := Nat.gcd (Nat.gcd a b) c
            a + b = c ∨ (a / g, b / g, c / g) ∈ E
      ∃ F₄ F₅ : Finset (Finset ℕ), F₄.card = 37 ∧ F₅.card = 5 ∧
        (∀ T : Finset ℕ, (T ∈ F₄ ↔ small 4 T) ∧ (T ∈ F₅ ↔ small 5 T) ∧ ¬ small 6 T) ∧
        IsLeast (saving '' (↑F₄ : Set (Finset ℕ))) ((31 : ℝ) / 1008) ∧
        IsLeast (saving '' (↑F₅ : Set (Finset ℕ))) ((1957 : ℝ) / 42900))) := by
  classical
  refine ⟨fun T hp hc _ => general_bound T hp hc, exc, exc_count, ?_, exc_bound, ?_, ?_⟩
  · intro a b c
    rw [exc,List.mem_toFinset]
    exact exceptions_iff a b c
  · exact ⟨(5,12,90),List.mem_toFinset.mpr (by decide +kernel),rfl⟩
  · refine ⟨fourSet,fiveSet,group_sizes.1,group_sizes.2,?_,least_four,least_five⟩
    intro T
    simpa only [exc,List.mem_toFinset,small,positive,structuredSet,special,primitive] using
      classification T
