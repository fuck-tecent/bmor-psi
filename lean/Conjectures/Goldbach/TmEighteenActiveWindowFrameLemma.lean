import Mathlib

theorem Conjectures.Goldbach.TmEighteenActiveWindowFrameLemma :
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
      let stepPos := fun {k : ℕ} (M : Machine k) (st : Config k × ℤ) =>
        let c := st.1
        let pos := st.2
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          ((q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j), pos + displacement)
      let runPos := fun {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) =>
        Nat.rec (motive := fun _ => Option (Config k × ℤ)) (some (c, 0))
          (fun _ previous => previous.bind (stepPos M)) t
      ∀ (M : Machine 18) (s s' : Fin 18) (f₁ f₂ g₁ : ℤ → Bool) (A B Δ : ℤ) (t : ℕ),
        A ≤ 0 → 0 ≤ B →
        (∀ i : ℤ, A ≤ i → i ≤ B → f₂ i = f₁ i) →
        (∀ (u : ℕ) (cfg : Config 18) (pos : ℤ),
          u < t → runPos M (s, f₁) u = some (cfg, pos) → A ≤ pos ∧ pos ≤ B) →
        runPos M (s, f₁) t = some ((s', g₁), Δ) →
        run M (s, f₂) t = some (s', fun i : ℤ =>
          if A - Δ ≤ i ∧ i ≤ B - Δ then g₁ i else f₂ (i + Δ)) := by
  intro Config Move Row Machine step run blank pair output reaches pairRules stepPos runPos
    M s s' f₁ f₂ g₁ A B Δ t hA hB hagree hbound hrun
  have tstep : ∀ (p0 d : ℤ) (bit : Bool) (h0 : ℤ → Bool),
      A ≤ p0 → p0 ≤ B →
      (fun i : ℤ => if i + d = 0 then bit
          else (if A - p0 ≤ i + d ∧ i + d ≤ B - p0 then h0 (i + d) else f₂ (i + d + p0)))
        = (fun i : ℤ => if A - (p0 + d) ≤ i ∧ i ≤ B - (p0 + d)
            then (if i + d = 0 then bit else h0 (i + d))
            else f₂ (i + (p0 + d))) := by
    intro p0 d bit h0 hp0a hp0b
    funext i
    by_cases hw : i + d = 0
    · have h1 : A - (p0 + d) ≤ i := by omega
      have h2 : i ≤ B - (p0 + d) := by omega
      simp only [ite_eq_left hw,
        ite_eq_left (show A - (p0 + d) ≤ i ∧ i ≤ B - (p0 + d) from ⟨h1, h2⟩)]
    · by_cases hc : A - p0 ≤ i + d ∧ i + d ≤ B - p0
      · have h1 : A - (p0 + d) ≤ i := by omega
        have h2 : i ≤ B - (p0 + d) := by omega
        simp only [ite_eq_right hw, ite_eq_left hc,
          ite_eq_left (show A - (p0 + d) ≤ i ∧ i ≤ B - (p0 + d) from ⟨h1, h2⟩)]
      · have hnc : ¬ (A - (p0 + d) ≤ i ∧ i ≤ B - (p0 + d)) := by
          rintro ⟨h1, h2⟩
          exact hc ⟨by omega, by omega⟩
        simp only [ite_eq_right hw, ite_eq_right hc, ite_eq_right hnc]
        rw [show i + d + p0 = i + (p0 + d) from by omega]
  have key : ∀ (n : ℕ) (tq : Fin 18) (g : ℤ → Bool) (D : ℤ),
      runPos M (s, f₁) n = some ((tq, g), D) →
      (∀ (u : ℕ) (cfg : Config 18) (p : ℤ), u < n →
        runPos M (s, f₁) u = some (cfg, p) → A ≤ p ∧ p ≤ B) →
      run M (s, f₂) n = some (tq, fun i : ℤ =>
        if A - D ≤ i ∧ i ≤ B - D then g i else f₂ (i + D)) := by
    intro n
    induction n with
    | zero =>
      intro tq g D hrun0 hbnd
      have hzero : runPos M (s, f₁) 0 = some (((s, f₁) : Config 18), (0 : ℤ)) := rfl
      rw [hzero] at hrun0
      have h1 : (((s, f₁) : Config 18), (0 : ℤ)) = ((tq, g), D) := by
        simpa only [Option.some.injEq] using hrun0
      simp only [Prod.mk.injEq] at h1
      obtain ⟨⟨h2, h3⟩, h4⟩ := h1
      rw [← h2, ← h3, ← h4]
      have hgo : run M (s, f₂) 0 = some ((s, f₂) : Config 18) := rfl
      rw [hgo]
      simp only [Option.some.injEq, Prod.mk.injEq, true_and]
      funext i
      simp only [sub_zero, add_zero]
      by_cases hc : A ≤ i ∧ i ≤ B
      · rw [ite_eq_left hc]
        exact hagree i hc.1 hc.2
      · rw [ite_eq_right hc]
    | succ n ih =>
      intro tq g D hrun hbnd
      have hstep0 : (runPos M (s, f₁) n).bind (stepPos M) = some ((tq, g), D) := hrun
      obtain ⟨cfg0, hcfg, hstep0b⟩ := Option.bind_eq_some_iff.mp hstep0
      obtain ⟨cfg1, p0⟩ := cfg0
      obtain ⟨t0, h0⟩ := cfg1
      have hp0a : A ≤ p0 := (hbnd n ((t0, h0) : Config 18) p0 (by omega) hcfg).1
      have hp0b : p0 ≤ B := (hbnd n ((t0, h0) : Config 18) p0 (by omega) hcfg).2
      let H0 : ℤ → Bool := fun i : ℤ =>
        if A - p0 ≤ i ∧ i ≤ B - p0 then h0 i else f₂ (i + p0)
      have hIH : run M (s, f₂) n = some (t0, H0) :=
        ih t0 h0 p0 hcfg (fun u cfg p hu hh => hbnd u cfg p (by omega) hh)
      have hH0 : H0 0 = h0 0 := by
        show (if A - p0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ B - p0 then h0 0
          else f₂ ((0 : ℤ) + p0)) = h0 0
        rw [ite_eq_left (show A - p0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ B - p0 from ⟨by omega, by omega⟩)]
      cases hrow : (if h0 0 then (M t0).2 else (M t0).1) with
      | none =>
        have hnone : stepPos M ((t0, h0), p0) = none := by
          show (if h0 0 then (M t0).2 else (M t0).1).map (fun (bit', right', q') =>
            ((q', fun i : ℤ => if i + (if right' then (1 : ℤ) else -1) = 0 then bit'
              else h0 (i + (if right' then (1 : ℤ) else -1))),
              p0 + (if right' then (1 : ℤ) else -1))) = none
          rw [show (if h0 0 then (M t0).2 else (M t0).1) = none from hrow]
          rfl
        rw [hnone] at hstep0b
        exact absurd hstep0b (by simp)
      | some m =>
        obtain ⟨bit, right, q⟩ := m
        let d : ℤ := if right then (1 : ℤ) else -1
        let W1 : ℤ → Bool := fun i : ℤ => if i + d = 0 then bit else h0 (i + d)
        have hsp : stepPos M ((t0, h0), p0) = some ((q, W1), p0 + d) := by
          show (if h0 0 then (M t0).2 else (M t0).1).map (fun (bit', right', q') =>
            ((q', fun i : ℤ => if i + (if right' then (1 : ℤ) else -1) = 0 then bit'
              else h0 (i + (if right' then (1 : ℤ) else -1))),
              p0 + (if right' then (1 : ℤ) else -1))) = some ((q, W1), p0 + d)
          rw [show (if h0 0 then (M t0).2 else (M t0).1) = some (bit, right, q) from hrow]
          rfl
        rw [hsp] at hstep0b
        have hpr : ((q, W1), p0 + d) = ((tq, g), D) := by
          simpa only [Option.some.injEq] using hstep0b
        simp only [Prod.mk.injEq] at hpr
        obtain ⟨⟨hq, hg⟩, hD⟩ := hpr
        have hrun2 : run M (s, f₂) (n + 1) = step M (t0, H0) := by
          show (run M (s, f₂) n).bind (step M) = step M (t0, H0)
          rw [hIH]
          rfl
        let W2 : ℤ → Bool := fun i : ℤ => if i + d = 0 then bit else H0 (i + d)
        have hstep2 : step M (t0, H0) = some (q, W2) := by
          show (if H0 0 then (M t0).2 else (M t0).1).map (fun (bit', right', q') =>
            (q', fun i : ℤ => if i + (if right' then (1 : ℤ) else -1) = 0 then bit'
              else H0 (i + (if right' then (1 : ℤ) else -1)))) = some (q, W2)
          rw [show (if H0 0 then (M t0).2 else (M t0).1) = some (bit, right, q) from by
            rw [hH0, hrow]]
          rfl
        rw [hrun2, hstep2]
        rw [← hq, ← hg, ← hD]
        simp only [Option.some.injEq, Prod.mk.injEq, true_and]
        exact tstep p0 d bit h0 hp0a hp0b
  exact key t s' g₁ Δ hrun hbound
