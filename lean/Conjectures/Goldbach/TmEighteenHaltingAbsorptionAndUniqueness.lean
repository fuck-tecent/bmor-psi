import Mathlib

theorem Conjectures.Goldbach.TmEighteenHaltingAbsorptionAndUniqueness : (by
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
      ∀ (M : Machine 18),
        (∀ (d : Config 18) (t : ℕ), step M d = none → 0 < t → run M d t = none) ∧
        (∀ (c d₁ d₂ : Config 18) (t₁ t₂ : ℕ),
          run M c t₁ = some d₁ → step M d₁ = none →
          run M c t₂ = some d₂ → step M d₂ = none →
          t₁ = t₂ ∧ d₁ = d₂)) := by
  classical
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
  show ∀ (M : Machine 18),
      (∀ (d : Config 18) (t : ℕ), step M d = none → 0 < t → run M d t = none) ∧
      (∀ (c d₁ d₂ : Config 18) (t₁ t₂ : ℕ),
        run M c t₁ = some d₁ → step M d₁ = none →
        run M c t₂ = some d₂ → step M d₂ = none →
        t₁ = t₂ ∧ d₁ = d₂)
  intro M
  have hadd : ∀ (t : ℕ) (c : Config 18) (s : ℕ),
      run M c (s + t) = (run M c s).bind (fun d => run M d t) := by
    intro t
    induction t with
    | zero =>
        intro c s
        have h0 : run M c (s + 0) = run M c s := by rw [Nat.add_zero]
        rw [h0]
        cases h : run M c s with
        | none => rfl
        | some a => rfl
    | succ t ih =>
        intro c s
        have hs : run M c (s + (t + 1)) = (run M c (s + t)).bind (step M) := by
          rw [Nat.add_succ]
        rw [hs, ih]
        cases h : run M c s with
        | none => rfl
        | some a => rfl
  have habs : ∀ (t : ℕ), 0 < t → ∀ (d : Config 18), step M d = none → run M d t = none := by
    intro t
    induction t with
    | zero => intro h; omega
    | succ t ih =>
        intro _ d hd
        rcases Nat.eq_zero_or_pos t with hz | hpos
        · subst hz
          show step M d = none
          exact hd
        · have hstep : run M d (Nat.succ t) = (run M d t).bind (step M) := rfl
          rw [hstep, ih hpos d hd]
          rfl
  refine ⟨?_, ?_⟩
  · intro d t hd ht
    exact habs t ht d hd
  · intro c d₁ d₂ t₁ t₂ h₁ hd₁ h₂ hd₂
    by_cases hle : t₁ ≤ t₂
    · have hkey : run M d₁ (t₂ - t₁) = some d₂ := by
        have h := hadd (t₂ - t₁) c t₁
        rw [show t₁ + (t₂ - t₁) = t₂ from Nat.add_sub_cancel' hle, h₂, h₁] at h
        simpa using h.symm
      rcases Nat.eq_zero_or_pos (t₂ - t₁) with hz | hpos
      · have htt : t₁ = t₂ := by omega
        have hdd : d₁ = d₂ := by
          rw [hz] at hkey
          have hsome : some d₁ = some d₂ := hkey
          exact Option.some.inj hsome
        exact ⟨htt, hdd⟩
      · have hcontr := habs (t₂ - t₁) hpos d₁ hd₁
        rw [hcontr] at hkey
        exact absurd hkey (by simp)
    · have hlt : t₂ < t₁ := by omega
      have hkey : run M d₂ (t₁ - t₂) = some d₁ := by
        have h := hadd (t₁ - t₂) c t₂
        rw [show t₂ + (t₁ - t₂) = t₁ from Nat.add_sub_cancel' (by omega), h₁, h₂] at h
        simpa using h.symm
      rcases Nat.eq_zero_or_pos (t₁ - t₂) with hz | hpos
      · have htt : t₁ = t₂ := by omega
        have hdd : d₂ = d₁ := by
          rw [hz] at hkey
          have hsome : some d₂ = some d₁ := hkey
          exact Option.some.inj hsome
        exact ⟨htt, hdd.symm⟩
      · have hcontr := habs (t₁ - t₂) hpos d₂ hd₂
        rw [hcontr] at hkey
        exact absurd hkey (by simp)
