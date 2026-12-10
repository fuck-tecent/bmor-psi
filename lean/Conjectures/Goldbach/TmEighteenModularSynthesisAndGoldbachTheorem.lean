import Conjectures.Goldbach.TmEighteenPrimalityCoreCompleteCorrectness

namespace GoldbachTmEighteenModularSynthesisAux

private abbrev Config (k : ℕ) := Fin k × (ℤ → Bool)
private abbrev Move (k : ℕ) := Bool × Bool × Fin k
private abbrev Row (k : ℕ) := Option (Move k) × Option (Move k)
private abbrev Machine (k : ℕ) := Fin k → Row k

private def step {k : ℕ} (M : Machine k) (c : Config k) : Option (Config k) :=
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    (q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j)

private def run {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k) :=
  Nat.rec (motive := fun _ => Option (Config k)) (some c)
    (fun _ previous => previous.bind (step M)) t

private def stepPos {k : ℕ} (M : Machine k) (st : Config k × ℤ) : Option (Config k × ℤ) :=
  let c := st.1
  let pos := st.2
  let row := M c.1
  ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
    let displacement : ℤ := if right then 1 else -1
    ((q, fun i =>
      let j := i + displacement
      if j = 0 then bit else c.2 j), pos + displacement)

private def runPos {k : ℕ} (M : Machine k) (c : Config k) (t : ℕ) : Option (Config k × ℤ) :=
  Nat.rec (motive := fun _ => Option (Config k × ℤ)) (some (c, 0))
    (fun _ previous => previous.bind (stepPos M)) t

private def blank {k : ℕ} (start : Fin k) : Config k :=
  (start, fun _ : ℤ => false)

private def pair {k : ℕ} (entry : Fin k) (p q : ℕ) : Config k :=
  (entry, fun i : ℤ => decide ((0 ≤ i ∧ i ≤ (p : ℤ)) ∨
    ((p : ℤ) + 2 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 2)))

private def output {k : ℕ} (stop : Fin k) (n : ℕ) : Config k :=
  (stop, fun i : ℤ => decide (i = -1 ∨ (1 ≤ i ∧ i ≤ (n : ℤ))))

private def reaches {k : ℕ} (M : Machine k) (c d : Config k) : Prop :=
  ∃ t : ℕ, 0 < t ∧ run M c t = some d

private def pairRules {k : ℕ} (M : Machine k) (entry : Fin k) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    (Nat.Prime p ∧ Nat.Prime q → reaches M (pair entry p q) (pair entry (p + q) 2)) ∧
    (¬ (Nat.Prime p ∧ Nat.Prime q) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1)))

private def M_prim : Machine 18 := fun s : Fin 18 =>
  if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
  else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
  else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
  else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
  else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
  else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
  else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
  else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
  else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
  else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
  else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
  else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
  else (none, none)

private def Goldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

private lemma run_add {k : ℕ} (M : Machine k) (c d : Config k) (t₁ t₂ : ℕ)
    (h₁ : run M c t₁ = some d) :
    run M c (t₁ + t₂) = run M d t₂ := by
  induction t₂ with
  | zero => simpa [run] using h₁
  | succ t₂ ih =>
    change (run M c (t₁ + t₂)).bind (step M) = (run M d t₂).bind (step M)
    rw [ih]

private lemma reaches_trans {k : ℕ} {M : Machine k} {a b c : Config k}
    (h₁ : reaches M a b) (h₂ : reaches M b c) : reaches M a c := by
  rcases h₁ with ⟨t₁, ht₁, hr₁⟩
  rcases h₂ with ⟨t₂, ht₂, hr₂⟩
  exact ⟨t₁ + t₂, by omega, by rw [run_add M a b t₁ t₂ hr₁, hr₂]⟩

private lemma run_none_after_halt {k : ℕ} (M : Machine k) (c d : Config k) (t : ℕ)
    (hrun : run M c t = some d) (hhalt : step M d = none) :
    ∀ u : ℕ, t < u → run M c u = none := by
  intro u hu
  have h1 : ∀ j : ℕ, run M c (t + 1 + j) = none := by
    intro j
    induction j with
    | zero =>
      change (run M c t).bind (step M) = none
      rw [hrun, Option.bind_some, hhalt]
    | succ j ih =>
      change (run M c (t + 1 + j)).bind (step M) = none
      rw [ih]
      rfl
  have heq : u = t + 1 + (u - t - 1) := by omega
  rw [heq]
  exact h1 (u - t - 1)

private lemma frame_lift (M₁ M₂ : Machine 18)
    (hM : ∀ s : Fin 18, s.1 < 12 → M₂ s = M₁ s)
    (s : Fin 18) (f₁ f₂ : ℤ → Bool) (A B : ℤ) (hA : A ≤ 0) (hB : 0 ≤ B)
    (hagree : ∀ i : ℤ, A ≤ i → i ≤ B → f₂ i = f₁ i) :
    ∀ (t : ℕ) (s' : Fin 18) (g₁ : ℤ → Bool) (Δ : ℤ),
      (∀ (u : ℕ) (cfg : Config 18) (pos : ℤ),
        u < t → runPos M₁ (s, f₁) u = some (cfg, pos) →
        cfg.1.1 < 12 ∧ A ≤ pos ∧ pos ≤ B) →
      runPos M₁ (s, f₁) t = some ((s', g₁), Δ) →
      run M₂ (s, f₂) t = some (s', fun i : ℤ =>
        if A - Δ ≤ i ∧ i ≤ B - Δ then g₁ i else f₂ (i + Δ)) := by
  intro t
  induction t with
  | zero =>
    intro s' g₁ Δ _ hrun
    simp only [runPos, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨⟨rfl, rfl⟩, rfl⟩
    change some (s, f₂) = _
    congr 1
    congr 1
    funext i
    by_cases hi : A - 0 ≤ i ∧ i ≤ B - 0
    · simp only [hi, ↓reduceIte]
      exact hagree i (by omega) (by omega)
    · simp only [hi, ↓reduceIte, Int.add_zero]
  | succ t ih =>
    intro s' g₁ Δ hbound hrun
    change (runPos M₁ (s, f₁) t).bind (stepPos M₁) = some ((s', g₁), Δ) at hrun
    cases hprev : runPos M₁ (s, f₁) t with
    | none => rw [hprev] at hrun; simp at hrun
    | some st =>
      rcases st with ⟨⟨s₀, g₀⟩, Δ₀⟩
      rw [hprev, Option.bind_some] at hrun
      have hb_t := hbound t (s₀, g₀) Δ₀ (Nat.lt_succ_self t) hprev
      have hb_prev : ∀ (u : ℕ) (cfg : Config 18) (pos : ℤ),
          u < t → runPos M₁ (s, f₁) u = some (cfg, pos) →
          cfg.1.1 < 12 ∧ A ≤ pos ∧ pos ≤ B :=
        fun u cfg pos hu hru => hbound u cfg pos (Nat.lt_trans hu (Nat.lt_succ_self t)) hru
      have hih := ih s₀ g₀ Δ₀ hb_prev hprev
      change (run M₂ (s, f₂) t).bind (step M₂) = _
      rw [hih, Option.bind_some]
      let ft : ℤ → Bool := fun i => if A - Δ₀ ≤ i ∧ i ≤ B - Δ₀ then g₀ i else f₂ (i + Δ₀)
      have hft0 : ft 0 = g₀ 0 := by
        have h0in : A - Δ₀ ≤ 0 ∧ 0 ≤ B - Δ₀ := by omega
        simp only [ft, h0in, and_self, ↓reduceIte]
      have hMs : M₂ s₀ = M₁ s₀ := hM s₀ hb_t.1
      change step M₂ (s₀, ft) = _
      simp only [stepPos] at hrun
      simp only [step, hMs, hft0]
      cases hmv : (if g₀ 0 then (M₁ s₀).2 else (M₁ s₀).1) with
      | none => rw [hmv] at hrun; simp at hrun
      | some mv =>
        rcases mv with ⟨bit, right, q⟩
        rw [hmv, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hrun
        rcases hrun with ⟨⟨rfl, rfl⟩, rfl⟩
        rw [Option.map_some]
        congr 1
        congr 1
        funext i
        let disp : ℤ := if right then 1 else -1
        change (if i + disp = 0 then bit else ft (i + disp)) =
          if A - (Δ₀ + disp) ≤ i ∧ i ≤ B - (Δ₀ + disp) then
            (if i + disp = 0 then bit else g₀ (i + disp))
          else f₂ (i + (Δ₀ + disp))
        by_cases hj : i + disp = 0
        · have hin : A - (Δ₀ + disp) ≤ i ∧ i ≤ B - (Δ₀ + disp) := by omega
          simp only [hj, hin, and_self, ↓reduceIte]
        · have hiff : (A - (Δ₀ + disp) ≤ i ∧ i ≤ B - (Δ₀ + disp)) ↔
              (A - Δ₀ ≤ i + disp ∧ i + disp ≤ B - Δ₀) := by omega
          by_cases hin : A - (Δ₀ + disp) ≤ i ∧ i ≤ B - (Δ₀ + disp)
          · have hin' : A - Δ₀ ≤ i + disp ∧ i + disp ≤ B - Δ₀ := hiff.mp hin
            simp only [hj, hin, ft, hin', and_self, ↓reduceIte]
          · have hin' : ¬ (A - Δ₀ ≤ i + disp ∧ i + disp ≤ B - Δ₀) := fun h => hin (hiff.mpr h)
            simp only [hj, hin, ft, hin', ↓reduceIte]
            congr 1
            omega

private lemma primality_core_spec (m : ℕ) (hm : 2 ≤ m) :
    ∃ (d t : ℕ),
      0 < t ∧ 1 ≤ d ∧ d < m ∧ d ∣ m ∧
      (∀ k : ℕ, d < k → k < m → ¬ (k ∣ m)) ∧
      (Nat.Prime m ↔ d = 1) ∧
      (∀ (u : ℕ) (cfg : Config 18) (pos : ℤ),
        u < t →
        runPos M_prim ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) u =
          some (cfg, pos) →
        cfg.1.1 < 12 ∧ -(m : ℤ) - 1 ≤ pos ∧ pos ≤ 1) ∧
      runPos M_prim ((1 : Fin 18), fun i : ℤ => decide (-(m : ℤ) + 1 ≤ i ∧ i ≤ 0)) t =
        some (((12 : Fin 18), fun i : ℤ =>
          decide (2 - (d : ℤ) ≤ i ∧ i ≤ (m : ℤ) + 2 - (d : ℤ))),
          (d : ℤ) - (m : ℤ) - 2) := by
  exact Conjectures.Goldbach.TmEighteenPrimalityCoreCompleteCorrectness m hm

private lemma stage_advance (M : Machine 18) (entry : Fin 18)
    (hrules : pairRules M entry) (n : ℕ) (hn : 4 ≤ n)
    (hgold : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) :
    reaches M (pair entry (n - 2) 2) (pair entry n 2) := by
  classical
  have hex : ∃ p : ℕ, 2 ≤ p ∧ p ≤ n - 2 ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
    rcases hgold with ⟨p, q, hp, hq, hpq⟩
    refine ⟨p, hp.two_le, by have := hq.two_le; omega, hp, ?_⟩
    have hsub : n - p = q := by omega
    rw [hsub]
    exact hq
  -- Find the largest p in [2, n - 2] with both p and n - p prime
  have hmax : ∀ k : ℕ, k ≤ n - 2 →
      (∃ p : ℕ, 2 ≤ p ∧ p ≤ k ∧ Nat.Prime p ∧ Nat.Prime (n - p)) →
      ∃ p₀ : ℕ, 2 ≤ p₀ ∧ p₀ ≤ k ∧ Nat.Prime p₀ ∧ Nat.Prime (n - p₀) ∧
        ∀ r : ℕ, p₀ < r → r ≤ k → ¬ (Nat.Prime r ∧ Nat.Prime (n - r)) := by
    intro k
    induction k with
    | zero =>
      intro _ ⟨p, hp2, hp0, _⟩
      omega
    | succ k ih =>
      intro hkn hex'
      by_cases htop : 2 ≤ k + 1 ∧ Nat.Prime (k + 1) ∧ Nat.Prime (n - (k + 1))
      · exact ⟨k + 1, htop.1, le_rfl, htop.2.1, htop.2.2, fun r hr1 hr2 => by omega⟩
      · have hexk : ∃ p : ℕ, 2 ≤ p ∧ p ≤ k ∧ Nat.Prime p ∧ Nat.Prime (n - p) := by
          rcases hex' with ⟨p, hp2, hpk, hp, hq⟩
          by_cases heq : p = k + 1
          · subst heq
            exact False.elim (htop ⟨hp2, hp, hq⟩)
          · exact ⟨p, hp2, by omega, hp, hq⟩
        rcases ih (by omega) hexk with ⟨p₀, hp₀2, hp₀k, hp₀, hq₀, hnone⟩
        refine ⟨p₀, hp₀2, by omega, hp₀, hq₀, ?_⟩
        intro r hr1 hr2 ⟨hrp, hrq⟩
        by_cases heq : r = k + 1
        · subst heq
          exact htop ⟨by omega, hrp, hrq⟩
        · exact hnone r hr1 (by omega) ⟨hrp, hrq⟩
  rcases hmax (n - 2) le_rfl hex with ⟨p₀, hp₀2, hp₀le, hp₀, hq₀, hnone⟩
  -- Walk from p = n - 2 down to p₀
  have hwalk : ∀ j : ℕ, p₀ + j ≤ n - 2 →
      reaches M (pair entry (p₀ + j) (n - (p₀ + j))) (pair entry n 2) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hq2 : 2 ≤ n - p₀ := hq₀.two_le
      have hprime := (hrules p₀ (n - p₀) hp₀2 hq2).1 ⟨hp₀, hq₀⟩
      have hadd : p₀ + (n - p₀) = n := by omega
      simpa [hadd] using hprime
    | succ j ih =>
      intro hle
      have hcur2 : 2 ≤ p₀ + (j + 1) := by omega
      have hq2 : 2 ≤ n - (p₀ + (j + 1)) := by omega
      have hnot : ¬ (Nat.Prime (p₀ + (j + 1)) ∧ Nat.Prime (n - (p₀ + (j + 1)))) :=
        hnone (p₀ + (j + 1)) (by omega) hle
      have hstep := (hrules (p₀ + (j + 1)) (n - (p₀ + (j + 1))) hcur2 hq2).2 hnot
      have hsub1 : p₀ + (j + 1) - 1 = p₀ + j := by omega
      have hadd1 : n - (p₀ + (j + 1)) + 1 = n - (p₀ + j) := by omega
      rw [hsub1, hadd1] at hstep
      exact reaches_trans hstep (ih (by omega))
  have hres := hwalk (n - 2 - p₀) (by omega)
  have he1 : p₀ + (n - 2 - p₀) = n - 2 := by omega
  have he2 : n - (n - 2) = 2 := by omega
  rw [he1, he2] at hres
  exact hres

private lemma sweep_all_composite (M : Machine 18) (entry : Fin 18)
    (hrules : pairRules M entry) (n : ℕ) (hn : 4 ≤ n)
    (hfail_n : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n) :
    reaches M (pair entry (n - 2) 2) (pair entry 1 (n - 1)) := by
  have hwalk : ∀ j : ℕ, j + 2 ≤ n - 2 →
      reaches M (pair entry (j + 2) (n - (j + 2))) (pair entry 1 (n - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hq2 : 2 ≤ n - 2 := by omega
      have hnot : ¬ (Nat.Prime 2 ∧ Nat.Prime (n - 2)) := by
        rintro ⟨h1, h2⟩
        exact hfail_n 2 (n - 2) h1 h2 (by omega)
      have hstep := (hrules 2 (n - 2) le_rfl hq2).2 hnot
      have h1 : 2 - 1 = 1 := rfl
      have h2 : n - 2 + 1 = n - 1 := by omega
      rw [h1, h2] at hstep
      exact hstep
    | succ j ih =>
      intro hle
      have hp2 : 2 ≤ j + 1 + 2 := by omega
      have hq2 : 2 ≤ n - (j + 1 + 2) := by omega
      have hnot : ¬ (Nat.Prime (j + 1 + 2) ∧ Nat.Prime (n - (j + 1 + 2))) := by
        rintro ⟨h1, h2⟩
        exact hfail_n (j + 1 + 2) (n - (j + 1 + 2)) h1 h2 (by omega)
      have hstep := (hrules (j + 1 + 2) (n - (j + 1 + 2)) hp2 hq2).2 hnot
      have h1 : j + 1 + 2 - 1 = j + 2 := by omega
      have h2 : n - (j + 1 + 2) + 1 = n - (j + 2) := by omega
      rw [h1, h2] at hstep
      exact reaches_trans hstep (ih (by omega))
  have hres := hwalk (n - 4) (by omega)
  have he1 : n - 4 + 2 = n - 2 := by omega
  have he2 : n - (n - 2) = 2 := by omega
  rw [he1, he2] at hres
  exact hres

private lemma main_synthesis (M : Machine 18) (entry stop : Fin 18)
    (hsub : ∀ s : Fin 18, s.1 < 12 → M s = M_prim s)
    (hentry12 : 12 ≤ entry.1) (hstop12 : 12 ≤ stop.1)
    (hne : entry ≠ stop) (hstop0 : (M stop).1 = none)
    (hboot : reaches M (blank (0 : Fin 18)) (pair entry 2 2))
    (hfail : ∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1)))
    (hleftEnter : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      reaches M (pair entry p q)
        ((1 : Fin 18), fun i : ℤ =>
          decide ((-(p : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ (q : ℤ) + 2))))
    (hrightEnter : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      reaches M
        ((12 : Fin 18), fun i : ℤ =>
          decide ((1 ≤ i ∧ i ≤ (p : ℤ) + 1) ∨
            ((p : ℤ) + 3 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 3)))
        ((1 : Fin 18), fun i : ℤ =>
          decide ((-((q + p + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -((q + 2 : ℕ) : ℤ)) ∨
            (-(q : ℤ) + 1 ≤ i ∧ i ≤ 0))))
    (hcompL : ∀ p q d : ℕ, 2 ≤ p → 2 ≤ q → 2 ≤ d → d < p →
      reaches M
        ((12 : Fin 18), fun i : ℤ =>
          decide ((2 - (d : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (d : ℤ)) ∨
            ((p : ℤ) + 4 - (d : ℤ) ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 4 - (d : ℤ))))
        (pair entry (p - 1) (q + 1)))
    (hcompR : ∀ p q d : ℕ, 2 ≤ p → 2 ≤ q → 2 ≤ d → d < q →
      reaches M
        ((12 : Fin 18), fun i : ℤ =>
          decide ((1 - (p : ℤ) - (d : ℤ) ≤ i ∧ i ≤ -(d : ℤ)) ∨
            (2 - (d : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (d : ℤ))))
        (pair entry (p - 1) (q + 1)))
    (hbothPrime : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
      reaches M
        ((12 : Fin 18), fun i : ℤ =>
          decide ((-(p : ℤ) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ (q : ℤ) + 1)))
        (pair entry (p + q) 2)) :
    (entry ≠ stop ∧
      reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
      pairRules M entry ∧
      (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
      (∀ n : ℕ, step M (output stop n) = none)) ∧
    ((∃ (t : ℕ) (d : Config 18), run M (blank (0 : Fin 18)) t = some d ∧ step M d = none) ↔ ¬ Goldbach) := by
  have _ := hentry12
  have _ := hstop12
  have hstep_out : ∀ n : ℕ, step M (output stop n) = none := by
    intro n
    have h0 : (output stop n).2 0 = false := by
      simp only [output, decide_eq_false_iff_not]
      omega
    simp only [step, h0, Bool.false_eq_true, ↓reduceIte]
    change (M stop).1.map _ = none
    rw [hstop0]
    rfl
  have hrules : pairRules M entry := by
    intro p q hp2 hq2
    -- Phase 1: run M_prim on left block p
    rcases primality_core_spec p hp2 with
      ⟨dp, tp, htp, hdp1, hdpp, _, _, hp_prime_iff, hp_bound, hp_run⟩
    let f₁L : ℤ → Bool := fun i => decide (-(p : ℤ) + 1 ≤ i ∧ i ≤ 0)
    let f₂L : ℤ → Bool := fun i => decide ((-(p : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ (q : ℤ) + 2))
    have hL_run : run M ((1 : Fin 18), f₂L) tp =
        some ((12 : Fin 18), fun i : ℤ =>
          decide ((2 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (dp : ℤ)) ∨
            ((p : ℤ) + 4 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 4 - (dp : ℤ)))) := by
      have hfl := frame_lift M_prim M hsub (1 : Fin 18) f₁L f₂L (-(p : ℤ) - 1) 1
        (by omega) (by omega)
        (fun i hi1 hi2 => by
          simp only [f₁L, f₂L, decide_eq_decide]
          constructor
          · rintro (h | h); exact h; omega
          · intro h; left; exact h)
        tp (12 : Fin 18) (fun i : ℤ => decide (2 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (dp : ℤ)))
        ((dp : ℤ) - (p : ℤ) - 2) hp_bound hp_run
      rw [hfl]
      congr 1
      congr 1
      funext i
      simp only [f₂L]
      by_cases hin : -(p : ℤ) - 1 - ((dp : ℤ) - (p : ℤ) - 2) ≤ i ∧ i ≤ 1 - ((dp : ℤ) - (p : ℤ) - 2)
      · simp only [hin, and_self, ↓reduceIte, decide_eq_decide]
        constructor
        · intro h; left; exact h
        · rintro (h | h); exact h; omega
      · simp only [hin, ↓reduceIte, decide_eq_decide]
        constructor
        · rintro (h | h); omega; right; omega
        · rintro (h | h); omega; right; omega
    have hL_reach : reaches M (pair entry p q)
        ((12 : Fin 18), fun i : ℤ =>
          decide ((2 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (dp : ℤ)) ∨
            ((p : ℤ) + 4 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 4 - (dp : ℤ)))) :=
      reaches_trans (hleftEnter p q hp2 hq2) ⟨tp, htp, hL_run⟩
    -- Phase 2: if p is prime, run M_prim on right block q
    have hprime_p_reach : Nat.Prime p →
        ∃ dq : ℕ, 1 ≤ dq ∧ dq < q ∧ (Nat.Prime q ↔ dq = 1) ∧
          reaches M (pair entry p q)
            ((12 : Fin 18), fun i : ℤ =>
              decide ((1 - (p : ℤ) - (dq : ℤ) ≤ i ∧ i ≤ -(dq : ℤ)) ∨
                (2 - (dq : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (dq : ℤ)))) := by
      intro hp
      have hdp1' : dp = 1 := hp_prime_iff.mp hp
      have hL1 : reaches M (pair entry p q)
          ((12 : Fin 18), fun i : ℤ =>
            decide ((1 ≤ i ∧ i ≤ (p : ℤ) + 1) ∨
              ((p : ℤ) + 3 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 3))) := by
        have hconv : (fun i : ℤ =>
            decide ((2 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (dp : ℤ)) ∨
              ((p : ℤ) + 4 - (dp : ℤ) ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 4 - (dp : ℤ)))) =
          (fun i : ℤ =>
            decide ((1 ≤ i ∧ i ≤ (p : ℤ) + 1) ∨
              ((p : ℤ) + 3 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 3))) := by
          funext i; rw [hdp1']; simp only [Nat.cast_one, decide_eq_decide]; omega
        rw [hconv] at hL_reach
        exact hL_reach
      have hR_start := reaches_trans hL1 (hrightEnter p q hp2 hq2)
      rcases primality_core_spec q hq2 with
        ⟨dq, tq, htq, hdq1, hdqq, _, _, hq_prime_iff, hq_bound, hq_run⟩
      let f₁R : ℤ → Bool := fun i => decide (-(q : ℤ) + 1 ≤ i ∧ i ≤ 0)
      let f₂R : ℤ → Bool := fun i =>
        decide ((-((q + p + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -((q + 2 : ℕ) : ℤ)) ∨
          (-(q : ℤ) + 1 ≤ i ∧ i ≤ 0))
      have hR_run : run M ((1 : Fin 18), f₂R) tq =
          some ((12 : Fin 18), fun i : ℤ =>
            decide ((1 - (p : ℤ) - (dq : ℤ) ≤ i ∧ i ≤ -(dq : ℤ)) ∨
              (2 - (dq : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (dq : ℤ)))) := by
        have hfl := frame_lift M_prim M hsub (1 : Fin 18) f₁R f₂R (-(q : ℤ) - 1) 1
          (by omega) (by omega)
          (fun i hi1 hi2 => by
            simp only [f₁R, f₂R, decide_eq_decide]
            constructor
            · rintro (h | h); omega; exact h
            · intro h; right; exact h)
          tq (12 : Fin 18) (fun i : ℤ => decide (2 - (dq : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (dq : ℤ)))
          ((dq : ℤ) - (q : ℤ) - 2) hq_bound hq_run
        rw [hfl]
        congr 1
        congr 1
        funext i
        simp only [f₂R]
        by_cases hin : -(q : ℤ) - 1 - ((dq : ℤ) - (q : ℤ) - 2) ≤ i ∧ i ≤ 1 - ((dq : ℤ) - (q : ℤ) - 2)
        · simp only [hin, and_self, ↓reduceIte, decide_eq_decide]
          constructor
          · intro h; right; exact h
          · rintro (h | h); omega; exact h
        · simp only [hin, ↓reduceIte, decide_eq_decide]
          constructor
          · rintro (h | h); left; omega; omega
          · rintro (h | h); left; omega; omega
      exact ⟨dq, hdq1, hdqq, hq_prime_iff, reaches_trans hR_start ⟨tq, htq, hR_run⟩⟩
    constructor
    · rintro ⟨hp, hq⟩
      rcases hprime_p_reach hp with ⟨dq, _, _, hq_iff, hreach⟩
      have hdq1 : dq = 1 := hq_iff.mp hq
      have hconv : (fun i : ℤ =>
          decide ((1 - (p : ℤ) - (dq : ℤ) ≤ i ∧ i ≤ -(dq : ℤ)) ∨
            (2 - (dq : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (dq : ℤ)))) =
        (fun i : ℤ =>
          decide ((-(p : ℤ) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ (q : ℤ) + 1))) := by
        funext i; rw [hdq1]; simp only [Nat.cast_one, decide_eq_decide]; omega
      rw [hconv] at hreach
      exact reaches_trans hreach (hbothPrime p q hp2 hq2)
    · intro hnot
      by_cases hp : Nat.Prime p
      · have hnq : ¬ Nat.Prime q := fun hq => hnot ⟨hp, hq⟩
        rcases hprime_p_reach hp with ⟨dq, hdq1, hdqq, hq_iff, hreach⟩
        have hdq2 : 2 ≤ dq := by
          have : dq ≠ 1 := fun h => hnq (hq_iff.mpr h)
          omega
        exact reaches_trans hreach (hcompR p q dq hp2 hq2 hdq2 hdqq)
      · have hdp2 : 2 ≤ dp := by
          have : dp ≠ 1 := fun h => hp (hp_prime_iff.mpr h)
          omega
        exact reaches_trans hL_reach (hcompL p q dp hp2 hq2 hdp2 hdpp)
  refine ⟨⟨hne, hboot, hrules, hfail, hstep_out⟩, ?_⟩
  constructor
  · rintro ⟨t, d, hrun, hhalt⟩ hgold
    have hinf : ∀ k : ℕ, ∃ u : ℕ, k ≤ u ∧ run M (blank (0 : Fin 18)) u = some (pair entry (2 + 2 * k) 2) := by
      intro k
      induction k with
      | zero =>
        rcases hboot with ⟨u, hu, hru⟩
        exact ⟨u, by omega, hru⟩
      | succ k ih =>
        rcases ih with ⟨u, huk, hru⟩
        have hev : Even (4 + 2 * k) := ⟨2 + k, by omega⟩
        have hadv := stage_advance M entry hrules (4 + 2 * k) (by omega) (hgold (4 + 2 * k) (by omega) hev)
        have hsub : 4 + 2 * k - 2 = 2 + 2 * k := by omega
        rw [hsub] at hadv
        rcases hadv with ⟨dt, hdt, hrdt⟩
        refine ⟨u + dt, by omega, ?_⟩
        rw [run_add M _ _ u dt hru]
        have heq : 4 + 2 * k = 2 + 2 * (k + 1) := by omega
        rw [← heq]
        exact hrdt
    rcases hinf (t + 1) with ⟨u, hu, hru⟩
    have hnone := run_none_after_halt M (blank (0 : Fin 18)) d t hrun hhalt u (by omega)
    rw [hnone] at hru
    cases hru
  · intro hngold
    classical
    have hex_bad : ∃ n : ℕ, 4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n := by
      by_contra hall
      apply hngold
      intro n hn hev
      by_contra hnone
      apply hall
      refine ⟨n, hn, hev, ?_⟩
      intro p q hp hq hpq
      exact hnone ⟨p, q, hp, hq, hpq⟩
    let n₀ := Nat.find hex_bad
    have hn₀_spec := Nat.find_spec hex_bad
    have hn₀_4 : 4 ≤ n₀ := hn₀_spec.1
    have hn₀_ev : Even n₀ := hn₀_spec.2.1
    have hn₀_fail : ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n₀ := hn₀_spec.2.2
    have hn₀_min : ∀ n : ℕ, 4 ≤ n → Even n → n < n₀ →
        ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
      intro n hn hev hlt
      by_contra hnone
      have hbad : 4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n :=
        ⟨hn, hev, fun p q hp hq hpq => hnone ⟨p, q, hp, hq, hpq⟩⟩
      exact Nat.find_min hex_bad hlt hbad
    have hreach_k : ∀ k : ℕ, 4 + 2 * k ≤ n₀ →
        reaches M (blank (0 : Fin 18)) (pair entry (2 + 2 * k) 2) := by
      intro k
      induction k with
      | zero =>
        intro _
        exact hboot
      | succ k ih =>
        intro hle
        have hprev := ih (by omega)
        have hlt : 4 + 2 * k < n₀ := by omega
        have hev : Even (4 + 2 * k) := ⟨2 + k, by omega⟩
        have hadv := stage_advance M entry hrules (4 + 2 * k) (by omega)
          (hn₀_min (4 + 2 * k) (by omega) hev hlt)
        have hsub : 4 + 2 * k - 2 = 2 + 2 * k := by omega
        rw [hsub] at hadv
        have heq : 4 + 2 * k = 2 + 2 * (k + 1) := by omega
        rw [heq] at hadv
        exact reaches_trans hprev hadv
    rcases hn₀_ev with ⟨m, hm⟩
    have hreach_n0 : reaches M (blank (0 : Fin 18)) (pair entry (n₀ - 2) 2) := by
      have h1 := hreach_k (m - 2) (by omega)
      have heq : 2 + 2 * (m - 2) = n₀ - 2 := by omega
      rw [heq] at h1
      exact h1
    have hsweep := sweep_all_composite M entry hrules n₀ hn₀_4 hn₀_fail
    have hout := hfail (n₀ - 1) (by omega)
    have hsub1 : n₀ - 1 + 1 = n₀ := by omega
    rw [hsub1] at hout
    rcases reaches_trans (reaches_trans hreach_n0 hsweep) hout with ⟨t, _, hrt⟩
    exact ⟨t, output stop n₀, hrt, hstep_out n₀⟩

end GoldbachTmEighteenModularSynthesisAux

theorem Conjectures.Goldbach.TmEighteenModularSynthesisAndGoldbachTheorem : (by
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
      let M_prim : Machine 18 := fun s : Fin 18 =>
        if s.1 = 0 then (some (true, false, (9 : Fin 18)), some (true, false, (0 : Fin 18)))
        else if s.1 = 1 then (some (false, false, (1 : Fin 18)), some (false, false, (11 : Fin 18)))
        else if s.1 = 2 then (some (false, true, (3 : Fin 18)), some (true, false, (8 : Fin 18)))
        else if s.1 = 3 then (some (true, true, (3 : Fin 18)), some (false, true, (4 : Fin 18)))
        else if s.1 = 4 then (some (true, true, (5 : Fin 18)), some (true, true, (4 : Fin 18)))
        else if s.1 = 5 then (some (false, false, (0 : Fin 18)), some (false, false, (6 : Fin 18)))
        else if s.1 = 6 then (some (true, false, (7 : Fin 18)), some (true, false, (6 : Fin 18)))
        else if s.1 = 7 then (some (true, true, (2 : Fin 18)), some (false, false, (7 : Fin 18)))
        else if s.1 = 8 then (some (false, true, (2 : Fin 18)), some (false, false, (8 : Fin 18)))
        else if s.1 = 9 then (some (true, false, (12 : Fin 18)), some (true, true, (1 : Fin 18)))
        else if s.1 = 10 then (some (false, false, (8 : Fin 18)), some (false, false, (10 : Fin 18)))
        else if s.1 = 11 then (some (true, false, (0 : Fin 18)), some (true, false, (10 : Fin 18)))
        else (none, none)
      let Goldbach := ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n
      ∀ (M : Machine 18) (entry stop : Fin 18),
        (∀ s : Fin 18, s.1 < 12 → M s = M_prim s) →
        12 ≤ entry.1 → 12 ≤ stop.1 → entry ≠ stop → (M stop).1 = none →
        reaches M (blank (0 : Fin 18)) (pair entry 2 2) →
        (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) →
        (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          reaches M (pair entry p q)
            ((1 : Fin 18), fun i : ℤ =>
              decide ((-(p : ℤ) + 1 ≤ i ∧ i ≤ 0) ∨ (2 ≤ i ∧ i ≤ (q : ℤ) + 2)))) →
        (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          reaches M
            ((12 : Fin 18), fun i : ℤ =>
              decide ((1 ≤ i ∧ i ≤ (p : ℤ) + 1) ∨
                ((p : ℤ) + 3 ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 3)))
            ((1 : Fin 18), fun i : ℤ =>
              decide ((-((q + p + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ -((q + 2 : ℕ) : ℤ)) ∨
                (-(q : ℤ) + 1 ≤ i ∧ i ≤ 0)))) →
        (∀ p q d : ℕ, 2 ≤ p → 2 ≤ q → 2 ≤ d → d < p →
          reaches M
            ((12 : Fin 18), fun i : ℤ =>
              decide ((2 - (d : ℤ) ≤ i ∧ i ≤ (p : ℤ) + 2 - (d : ℤ)) ∨
                ((p : ℤ) + 4 - (d : ℤ) ≤ i ∧ i ≤ (p : ℤ) + (q : ℤ) + 4 - (d : ℤ))))
            (pair entry (p - 1) (q + 1))) →
        (∀ p q d : ℕ, 2 ≤ p → 2 ≤ q → 2 ≤ d → d < q →
          reaches M
            ((12 : Fin 18), fun i : ℤ =>
              decide ((1 - (p : ℤ) - (d : ℤ) ≤ i ∧ i ≤ -(d : ℤ)) ∨
                (2 - (d : ℤ) ≤ i ∧ i ≤ (q : ℤ) + 2 - (d : ℤ))))
            (pair entry (p - 1) (q + 1))) →
        (∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
          reaches M
            ((12 : Fin 18), fun i : ℤ =>
              decide ((-(p : ℤ) ≤ i ∧ i ≤ -1) ∨ (1 ≤ i ∧ i ≤ (q : ℤ) + 1)))
            (pair entry (p + q) 2)) →
        (entry ≠ stop ∧
          reaches M (blank (0 : Fin 18)) (pair entry 2 2) ∧
          pairRules M entry ∧
          (∀ q : ℕ, 2 ≤ q → reaches M (pair entry 1 q) (output stop (q + 1))) ∧
          (∀ n : ℕ, step M (output stop n) = none)) ∧
        ((∃ (t : ℕ) (d : Config 18), run M (blank (0 : Fin 18)) t = some d ∧ step M d = none) ↔ ¬ Goldbach)) := by
  classical
  dsimp only
  exact GoldbachTmEighteenModularSynthesisAux.main_synthesis
