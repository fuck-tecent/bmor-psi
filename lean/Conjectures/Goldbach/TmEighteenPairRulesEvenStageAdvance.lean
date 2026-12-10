import Mathlib

theorem Conjectures.Goldbach.TmEighteenPairRulesEvenStageAdvance :
by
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
      ∀ (M : Machine 18) (entry : Fin 18),
        pairRules M entry →
        ∀ m : ℕ, 2 ≤ m →
          (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * m) →
          reaches M (pair entry (2 * m - 2) 2) (pair entry (2 * m) 2) := by
  classical
  intro Config Move Row Machine step run blank pair output reaches pairRules M entry hrules m hm hgold
  have hadd : ∀ (c : Config 18) (s t : ℕ),
      run M c (s + t) = (run M c s).bind (fun d => run M d t) := by
    intro c s t
    induction t with
    | zero =>
      show run M c s = (run M c s).bind (fun d => run M d 0)
      cases run M c s <;> rfl
    | succ t ih =>
      show (run M c (s + t)).bind (step M) =
        (run M c s).bind (fun d => (run M d t).bind (step M))
      rw [ih]
      exact Option.bind_assoc _ _ _
  have htrans : ∀ (c d e : Config 18), reaches M c d → reaches M d e → reaches M c e := by
    intro c e f h1 h2
    obtain ⟨s, hs, h1'⟩ := h1
    obtain ⟨t, ht, h2'⟩ := h2
    refine ⟨s + t, by omega, ?_⟩
    rw [hadd c s t, h1']
    exact h2'
  have hsweep : ∀ (p q k : ℕ), 1 ≤ k → k + 1 ≤ p → 2 ≤ q →
      (∀ j : ℕ, j < k → ¬ (Nat.Prime (p - j) ∧ Nat.Prime (q + j))) →
      reaches M (pair entry p q) (pair entry (p - k) (q + k)) := by
    intro p q k hk hkp hq hnp
    induction k, hk using Nat.le_induction with
    | base =>
      have h := (hrules p q (by omega) hq).2 (by simpa using hnp 0 (by omega))
      simpa using h
    | succ k hk ih =>
      have h1 := ih (by omega) (fun j hj => hnp j (by omega))
      have h2 := (hrules (p - k) (q + k) (by omega) (by omega)).2
        (by simpa using hnp k (by omega))
      have e1 : p - k - 1 = p - (k + 1) := by omega
      have e2 : q + k + 1 = q + (k + 1) := by omega
      rw [e1, e2] at h2
      exact htrans _ _ _ h1 h2
  obtain ⟨p, q, hp, hq, hpq⟩ := hgold
  have hq2 : 2 ≤ q := hq.two_le
  have hex : ∃ j : ℕ, Nat.Prime (2 * m - 2 - j) ∧ Nat.Prime (2 + j) := by
    refine ⟨2 * m - 2 - p, ?_, ?_⟩
    · rwa [show 2 * m - 2 - (2 * m - 2 - p) = p by omega]
    · rwa [show 2 + (2 * m - 2 - p) = q by omega]
  have hspec : Nat.Prime (2 * m - 2 - Nat.find hex) ∧ Nat.Prime (2 + Nat.find hex) :=
    Nat.find_spec hex
  have hmin : ∀ j : ℕ, j < Nat.find hex →
      ¬ (Nat.Prime (2 * m - 2 - j) ∧ Nat.Prime (2 + j)) :=
    fun j hj => Nat.find_min hex hj
  have hle : Nat.find hex ≤ 2 * m - 4 := by
    have h2 := hspec.1.two_le
    omega
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hpos
  · have hzspec : Nat.Prime (2 * m - 2) ∧ Nat.Prime 2 := by
      rw [hz] at hspec
      exact ⟨by simpa using hspec.1, by norm_num⟩
    have h2p : 2 ≤ 2 * m - 2 := by omega
    have hr := (hrules (2 * m - 2) 2 h2p (le_refl 2)).1 hzspec
    have he : 2 * m - 2 + 2 = 2 * m := by omega
    rw [he] at hr
    exact hr
  · have hkp : Nat.find hex + 1 ≤ 2 * m - 2 := by omega
    have hmain := hsweep (2 * m - 2) 2 (Nat.find hex) hpos hkp (le_refl 2) hmin
    have hpp : 2 ≤ 2 * m - 2 - Nat.find hex := hspec.1.two_le
    have hqq : 2 ≤ 2 + Nat.find hex := by omega
    have hcombine :=
      (hrules (2 * m - 2 - Nat.find hex) (2 + Nat.find hex) hpp hqq).1 hspec
    have he : 2 * m - 2 - Nat.find hex + (2 + Nat.find hex) = 2 * m := by omega
    rw [he] at hcombine
    exact htrans _ _ _ hmain hcombine
