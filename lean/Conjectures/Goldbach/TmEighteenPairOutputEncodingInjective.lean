import Mathlib

theorem Conjectures.Goldbach.TmEighteenPairOutputEncodingInjective :
  (by
    classical
    exact
      let Config := fun k : ℕ => Fin k × (ℤ → Bool)
      let Move := fun k : ℕ => Bool × Bool × Fin k
      let Row := fun k : ℕ => Option (Move k) × Option (Move k)
      let Machine := fun k : ℕ => Fin k → Row k
      let step := fun {k : ℕ} (M : Machine k) (c : Config k) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let run := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k)) (some c)
          (fun _ previous => previous.bind (step M)) t
      let blank := fun {k : ℕ} (start : Fin k) => (start, fun _ : ℤ => false)
      let pair := fun {k : ℕ} (entry : Fin k) (p q : ℕ) =>
        (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
          ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))
      let output := fun {k : ℕ} (stop : Fin k) (n : ℕ) =>
        (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))
      let reaches := fun {k : ℕ} (M : Machine k) (c d : Config k) =>
        ∃ t : ℕ, 0 < t ∧ run M c t = some d
      let pairRules := fun {k : ℕ} (M : Machine k) (entry : Fin k) =>
        ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
          (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))
      ∀ (start entry stop : Fin 18) (p₁ q₁ p₂ q₂ n₁ n₂ : ℕ),
        (pair entry p₁ q₁ = pair entry p₂ q₂ ↔ p₁ = p₂ ∧ q₁ = q₂) ∧
        (output stop n₁ = output stop n₂ ↔ n₁ = n₂) ∧
        pair entry p₁ q₁ ≠ blank start ∧
        output stop n₁ ≠ blank start ∧
        (pair entry p₁ q₁).2 ≠ (output stop n₁).2) := by
  dsimp only
  intro start entry stop p₁ q₁ p₂ q₂ n₁ n₂
  refine ⟨⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩, ⟨fun h => ?_, fun h => by rw [h]⟩, ?_, ?_, ?_⟩
  · have h2 := congrArg Prod.snd h
    have key : ∀ i : ℤ, ((0 ≤ i ∧ i ≤ (p₁ : ℤ)) ∨ ((p₁ : ℤ) + 2 ≤ i ∧ i ≤ (p₁ : ℤ) + (q₁ : ℤ) + 2)) ↔
        ((0 ≤ i ∧ i ≤ (p₂ : ℤ)) ∨ ((p₂ : ℤ) + 2 ≤ i ∧ i ≤ (p₂ : ℤ) + (q₂ : ℤ) + 2)) :=
      fun i => decide_eq_decide.mp (congr_fun h2 i)
    have a := key ((p₁ : ℤ) + 1)
    have b := key ((p₂ : ℤ) + 1)
    have hp : p₁ = p₂ := by omega
    subst hp
    have c := key ((p₁ : ℤ) + (q₁ : ℤ) + 2)
    have d := key ((p₁ : ℤ) + (q₂ : ℤ) + 2)
    refine ⟨rfl, by omega⟩
  · have h2 := congrArg Prod.snd h
    have key : ∀ i : ℤ, (i = -1 ∨ (1 ≤ i ∧ i ≤ (n₁ : ℤ))) ↔ (i = -1 ∨ (1 ≤ i ∧ i ≤ (n₂ : ℤ))) :=
      fun i => decide_eq_decide.mp (congr_fun h2 i)
    have a := key (n₁ : ℤ)
    have b := key (n₂ : ℤ)
    omega
  · intro h
    have h2 := congr_fun (congrArg Prod.snd h) 0
    simp at h2
  · intro h
    have h2 := congr_fun (congrArg Prod.snd h) (-1)
    simp at h2
  · intro h
    have h2 := congr_fun h 0
    simp at h2
