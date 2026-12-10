import Mathlib

theorem Conjectures.Goldbach.TmEighteenGoldbachHaltingAndLeastCounterexample :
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
      let Goldbach := ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      ∀ (M : Machine 18) (entry stop : Fin 18),
        entry ≠ stop →
        reaches M (blank (0 : Fin 18)) (pair entry 2 2) →
        pairRules M entry →
        (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) →
        (∀ n : ℕ, step M (output stop n) = none) →
        ((∃ (t : ℕ) (d : Config 18), run M (blank (0 : Fin 18)) t = some d ∧ step M d = none) ↔ ¬ Goldbach) ∧
        (∀ n₀ : ℕ,
          4 ≤ n₀ → Even n₀ →
          (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n₀) →
          (∀ n : ℕ, 4 ≤ n → Even n → n < n₀ → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) →
          reaches M (blank (0 : Fin 18)) (output stop n₀)) := by
  classical
  intro Config Move Row Machine step run blank pair output reaches pairRules Goldbach M entry stop hne hstart hrules hsweep hhalt
  have hrun_add : ∀ (c : Config 18) (s t : ℕ),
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
  have hrun_one : ∀ c : Config 18, run M c 1 = step M c := by
    intro c
    rfl
  have hstep_reach : ∀ c d : Config 18, step M c = some d → reaches M c d := by
    intro c d h
    refine ⟨1, by omega, ?_⟩
    rw [hrun_one c]
    exact h
  have hreach_trans : ∀ c d e : Config 18, reaches M c d → reaches M d e → reaches M c e := by
    intro c d e h1 h2
    obtain ⟨s, hs, h1'⟩ := h1
    obtain ⟨t, ht, h2'⟩ := h2
    refine ⟨s + t, by omega, ?_⟩
    rw [hrun_add c s t, h1']
    exact h2'
  have hprime : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → Nat.Prime p → Nat.Prime q →
      reaches M (pair entry p q) (pair entry (p + q) 2) := by
    intro p q hp hq hpp hqp
    exact (hrules p q hp hq).1 ⟨hpp, hqp⟩
  have hcomp : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬ (Nat.Prime p ∧ Nat.Prime q) →
      reaches M (pair entry p q) (pair entry (p - 1) (q + 1)) := by
    intro p q hp hq h
    exact (hrules p q hp hq).2 h
  have sweep : ∀ (n a b : ℕ), n + 2 ≤ a → 2 ≤ b →
      (∀ j : ℕ, j ≤ n → ¬ (Nat.Prime (a - j) ∧ Nat.Prime (b + j))) →
      reaches M (pair entry a b) (pair entry (a - (n + 1)) (b + (n + 1))) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb h
      exact hcomp a b (by omega) hb (h 0 (by omega))
    | succ n ih =>
      intro a b ha hb h
      have h1 := hcomp a b (by omega) hb (h 0 (by omega))
      have h2 := ih (a - 1) (b + 1) (by omega) (by omega) (by
        intro j hj
        have hj' := h (j + 1) (by omega)
        have e1 : a - (j + 1) = a - 1 - j := by omega
        have e2 : b + (j + 1) = b + 1 + j := by omega
        rw [e1, e2] at hj'
        exact hj')
      have h3 := hreach_trans _ _ _ h1 h2
      have e1 : a - 1 - (n + 1) = a - (n + 1 + 1) := by omega
      have e2 : b + 1 + (n + 1) = b + (n + 1 + 1) := by omega
      rw [e1, e2] at h3
      exact h3
  have climb : ∀ (P Q : ℕ), Nat.Prime P → Nat.Prime Q → 2 ≤ P → 2 ≤ Q →
      reaches M (pair entry (P + Q - 2) 2) (pair entry (P + Q) 2) := by
    intro P Q hP hQ hP2 hQ2
    have key : ∀ d : ℕ, d ≤ Q - 2 →
        reaches M (pair entry (P + d) (Q - d)) (pair entry (P + Q) 2) := by
      intro d
      induction d with
      | zero =>
        intro _
        exact hprime P Q hP2 hQ2 hP hQ
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        have e0 : P + (d + 1) = P + d + 1 := by omega
        have e1 : Q - (d + 1) = Q - d - 1 := by omega
        rw [e0, e1]
        by_cases hcase : Nat.Prime (P + d + 1) ∧ Nat.Prime (Q - d - 1)
        · have hp := hprime (P + d + 1) (Q - d - 1) (by omega) (by omega) hcase.1 hcase.2
          have e : P + d + 1 + (Q - d - 1) = P + Q := by omega
          rw [e] at hp
          exact hp
        · have hc := hcomp (P + d + 1) (Q - d - 1) (by omega) (by omega) hcase
          have f1 : P + d + 1 - 1 = P + d := by omega
          have f2 : Q - d - 1 + 1 = Q - d := by omega
          rw [f1, f2] at hc
          exact hreach_trans _ _ _ hc ih'
    have h := key (Q - 2) (by omega)
    have e1 : P + (Q - 2) = P + Q - 2 := by omega
    have e2 : Q - (Q - 2) = 2 := by omega
    rw [e1, e2] at h
    exact h
  have chain : ∀ (k : ℕ),
      (∀ j : ℕ, j < k → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * j + 6) →
      reaches M (pair entry 2 2) (pair entry (2 * k + 4) 2) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact hprime 2 2 (by omega) (by omega) Nat.prime_two Nat.prime_two
    | succ k ih =>
      intro hG
      have ih' := ih (fun j hj => hG j (by omega))
      obtain ⟨p, q, hp, hq, hpq⟩ := hG k (by omega)
      have hcl := climb p q hp hq hp.two_le hq.two_le
      rw [hpq] at hcl
      have e0 : 2 * k + 6 - 2 = 2 * k + 4 := by omega
      rw [e0] at hcl
      have h1 := hreach_trans _ _ _ ih' hcl
      have e1 : 2 * k + 6 = 2 * (k + 1) + 4 := by omega
      rw [e1] at h1
      exact h1
  have key2 : ∀ n₀ : ℕ, 4 ≤ n₀ → Even n₀ →
      (∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n₀) →
      (∀ n : ℕ, 4 ≤ n → Even n → n < n₀ → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) →
      reaches M (blank (0 : Fin 18)) (output stop n₀) := by
    intro n₀ h4 hev hno hbelow
    have hne4 : n₀ ≠ 4 := by
      intro hEq
      exact hno 2 2 Nat.prime_two Nat.prime_two (by omega)
    obtain ⟨m, hm⟩ := hev
    have hm3 : 3 ≤ m := by omega
    have hchain := chain (m - 3) (by
      intro j hj
      exact hbelow (2 * j + 6) (by omega) ⟨j + 3, by omega⟩ (by omega))
    have e1 : 2 * (m - 3) + 4 = n₀ - 2 := by omega
    rw [e1] at hchain
    have hsw := sweep (n₀ - 4) (n₀ - 2) 2 (by omega) (by omega) (by
      intro j hj
      have hsum : n₀ - 2 - j + (2 + j) = n₀ := by omega
      rintro ⟨hp, hq⟩
      exact hno (n₀ - 2 - j) (2 + j) hp hq hsum)
    have e2 : n₀ - 2 - (n₀ - 4 + 1) = 1 := by omega
    have e3 : 2 + (n₀ - 4 + 1) = n₀ - 1 := by omega
    rw [e2, e3] at hsw
    have hlast := hsweep (n₀ - 1) (by omega)
    have e4 : n₀ - 1 + 1 = n₀ := by omega
    rw [e4] at hlast
    exact hreach_trans _ _ _ (hreach_trans _ _ _ (hreach_trans _ _ _ hstart hchain) hsw) hlast
  have hpair_inj : ∀ p p' : ℕ, pair entry p 2 = pair entry p' 2 → p = p' := by
    intro p p' h
    have h2 := congrArg Prod.snd h
    have key : ∀ i : ℤ, ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨ ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + ((2 : ℕ) : ℤ) + 2)) ↔
        ((0 ≤ i ∧ i ≤ (p' : ℤ)) ∨ ((p' : ℤ) + 2 ≤ i ∧ i ≤ (p' : ℤ) + ((2 : ℕ) : ℤ) + 2)) :=
      fun i => decide_eq_decide.mp (congr_fun h2 i)
    have a := key ((p : ℤ) + 1)
    have b := key ((p' : ℤ) + 1)
    omega
  have part1_fwd : (∃ (t : ℕ) (d : Config 18), run M (blank (0 : Fin 18)) t = some d ∧ step M d = none) → ¬ Goldbach := by
    rintro ⟨t, d, ht, hstep⟩ hG
    have chainAll : ∀ k : ℕ, reaches M (pair entry 2 2) (pair entry (2 * k + 4) 2) := by
      intro k
      exact chain k (fun j _ => hG (2 * j + 6) (by omega) ⟨j + 3, by omega⟩)
    have hno_u : ∀ u : ℕ, 1 ≤ u → run M d u = none := by
      intro u hu
      obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hu
      rw [hrun_add d 1 w, hrun_one d, hstep]
      rfl
    have hle : ∀ k : ℕ, ∃ s : ℕ, 0 < s ∧ s ≤ t ∧ run M (blank (0 : Fin 18)) s = some (pair entry (2 * k + 4) 2) := by
      intro k
      obtain ⟨s, hs, hsr⟩ := hreach_trans _ _ _ hstart (chainAll k)
      refine ⟨s, hs, ?_, hsr⟩
      by_contra hcon
      have hts : t < s := by omega
      have hpos : 1 ≤ s - t := by omega
      have hes : s = t + (s - t) := by omega
      rw [hes, hrun_add (blank (0 : Fin 18)) t (s - t), ht] at hsr
      have hb : (some d).bind (fun e => run M e (s - t)) = run M d (s - t) := rfl
      rw [hb] at hsr
      rw [hno_u (s - t) hpos] at hsr
      simp at hsr
    choose S hSpos hSle hSrun using hle
    have hinj : Function.Injective (fun k : Fin (t + 2) => (⟨S (k : ℕ), by have := hSle (k : ℕ); omega⟩ : Fin (t + 1))) := by
      intro i j hij
      have hv : S (i : ℕ) = S (j : ℕ) := by
        have hh := congrArg Fin.val hij
        simpa using hh
      have hcfg : pair entry (2 * (i : ℕ) + 4) 2 = pair entry (2 * (j : ℕ) + 4) 2 := by
        have hruns : run M (blank (0 : Fin 18)) (S (i : ℕ)) = run M (blank (0 : Fin 18)) (S (j : ℕ)) := by
          rw [hv]
        rw [hSrun (i : ℕ), hSrun (j : ℕ)] at hruns
        exact Option.some.inj hruns
      have hpp := hpair_inj _ _ hcfg
      exact Fin.ext (by omega)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin] at hcard
    omega
  have part1_bwd : ¬ Goldbach → (∃ (t : ℕ) (d : Config 18), run M (blank (0 : Fin 18)) t = some d ∧ step M d = none) := by
    intro hG
    have hex : ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n := by
      by_contra hc
      apply hG
      intro n h4 hn
      by_contra hd
      exact hc ⟨n, h4, hn, fun p q hp hq hpq => hd ⟨p, q, hp, hq, hpq⟩⟩
    let n₀ := Nat.find hex
    have hspec : 4 ≤ n₀ ∧ Even n₀ ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n₀ := Nat.find_spec hex
    have hmin : ∀ n : ℕ, n < n₀ → ¬ (4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n) := by
      intro n hn
      exact Nat.find_min hex hn
    have hbelow : ∀ n : ℕ, 4 ≤ n → Even n → n < n₀ → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
      intro n h4' hn hlt
      by_contra hd
      exact hmin n hlt ⟨h4', hn, fun p q hp hq hpq => hd ⟨p, q, hp, hq, hpq⟩⟩
    obtain ⟨t, ht, hrun⟩ := key2 n₀ hspec.1 hspec.2.1 hspec.2.2 hbelow
    exact ⟨t, output stop n₀, hrun, hhalt n₀⟩
  exact ⟨⟨part1_fwd, part1_bwd⟩, key2⟩
