import Mathlib

theorem Conjectures.CaccettaHaggkvist.TerminalShell : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let Within : Rel → V → V → ℕ → Prop := fun A u v m => ∃ i ≤ m, Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Shell : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => Lapse A v w m)
    let Ball : Rel → V → ℕ → Finset V := fun A v m => Finset.univ.filter (fun w => w ≠ v ∧ Within A v w m)
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    let Span : Rel → Prop := fun A => ∀ u v, Within A u v k
    (2 ≤ k → ∀ A, Avoid A → Sat A → Split A → Span A ∧ ∀ u, Shell A u k = Out (Rev A) u ∧ Ball A u (k-1) = (Finset.univ.erase u) \ Out (Rev A) u)) := by
  classical
  intro k V _ _ Rel Out Rev Walk Avoid Lapse Within AddArc Sat Shell Ball Split Span
    hk2 A hAvoid hSat hSplit
  have hwithin_of_notA : ∀ u w, ¬ A w u → Within A u w (k - 1) := by
    intro u w hnA
    have hnot_avoid := hSat w u hnA
    have hex_closed : ∃ v₀ m, 0 < m ∧ m ≤ k ∧ Walk (AddArc A w u) m v₀ v₀ := by
      by_contra hno
      exact hnot_avoid fun v₀ m hm0 hmk hw => hno ⟨v₀, m, hm0, hmk, hw⟩
    obtain ⟨v₀, m, hm0, hmk, f₀, hf₀0, hf₀m, hf₀step⟩ := hex_closed
    have hex_bad : ∃ r < m, ¬ A (f₀ r) (f₀ (r + 1)) := by
      by_contra hgood
      push Not at hgood
      exact hAvoid v₀ m hm0 hmk ⟨f₀, hf₀0, hf₀m, hgood⟩
    obtain ⟨r, hr_lt, hnotA⟩ := hex_bad
    have hfr : f₀ r = w ∧ f₀ (r + 1) = u := by
      rcases hf₀step r hr_lt with hA | hEq
      · exact absurd hA hnotA
      · exact hEq
    let g : ℕ → V := fun j => if j < m - r then f₀ (r + j) else f₀ (j - (m - r))
    have hg_step : ∀ t < m, AddArc A w u (g t) (g (t + 1)) := by
      intro t ht
      by_cases h1 : t + 1 < m - r
      · have h0 : t < m - r := by omega
        dsimp only [g]
        simp only [h0, h1, ite_true]
        simpa [Nat.add_assoc] using hf₀step (r + t) (by omega)
      · by_cases h0 : t < m - r
        · have htmr : t + 1 = m - r := by omega
          dsimp only [g]
          simp only [h0, ite_true, htmr, Nat.sub_self, hf₀0, ← hf₀m]
          have hrt : r + t + 1 = m := by omega
          have hstep := hf₀step (r + t) (by omega)
          rw [hrt] at hstep
          simpa [h1] using hstep
        · dsimp only [g]
          simp only [h0, h1, ite_false]
          have heq : t + 1 - (m - r) = t - (m - r) + 1 := by omega
          rw [heq]
          exact hf₀step (t - (m - r)) (by omega)
    have hwalk_add : Walk (AddArc A w u) (m - 1) u w := by
      refine ⟨fun j => g (j + 1), ?_, ?_, ?_⟩
      · dsimp only [g]
        by_cases h1 : 1 < m - r
        · simp [h1, hfr.2]
        · simp [hf₀0, ← hf₀m, (by omega : m = r + 1), hfr.2]
      · have hnm : ¬ (m - 1 + 1 < m - r) := by omega
        have hm1 : m - 1 + 1 - (m - r) = r := by omega
        dsimp only [g]
        simp [hnm, hm1, hfr.1]
      · intro j hj
        exact hg_step (j + 1) (by omega)
    have hstrip : ∀ n : ℕ, Walk (AddArc A w u) n u w → ∃ i ≤ n, Walk A i u w := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        rintro ⟨f, hf0, hfn, hfstep⟩
        by_cases hgood : ∀ s < n, A (f s) (f (s + 1))
        · exact ⟨n, le_rfl, f, hf0, hfn, hgood⟩
        · push Not at hgood
          obtain ⟨s, hs_lt, hs_notA⟩ := hgood
          have hfs : f s = w := by
            rcases hfstep s hs_lt with hA | hEq
            · exact absurd hA hs_notA
            · exact hEq.1
          obtain ⟨i, hi_le, hi_walk⟩ := ih s hs_lt ⟨f, hf0, hfs, fun t ht => hfstep t (by omega)⟩
          exact ⟨i, hi_le.trans hs_lt.le, hi_walk⟩
    obtain ⟨i, hi_le, hi_walk⟩ := hstrip (m - 1) hwalk_add
    exact ⟨i, by omega, hi_walk⟩
  refine ⟨?_, ?_⟩
  · intro u w
    by_cases hAwu : A w u
    · exact ⟨k, le_rfl, (hSplit w u hAwu).1⟩
    · obtain ⟨i, hi, hwi⟩ := hwithin_of_notA u w hAwu
      exact ⟨i, by omega, hwi⟩
  · intro u
    constructor
    · ext w
      simp only [Shell, Out, Rev, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hno_short⟩
        by_contra hnA
        obtain ⟨i, hi, hwi⟩ := hwithin_of_notA u w hnA
        exact hno_short i (by omega) hwi
      · intro hAwu
        exact hSplit w u hAwu
    · ext w
      simp only [Ball, Out, Rev, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter,
        Finset.mem_univ, and_true, true_and]
      constructor
      · rintro ⟨hwu, i, hi, hwi⟩
        refine ⟨hwu, ?_⟩
        intro hAwu
        exact (hSplit w u hAwu).2 i (by omega) hwi
      · rintro ⟨hwu, hnA⟩
        exact ⟨hwu, hwithin_of_notA u w hnA⟩
