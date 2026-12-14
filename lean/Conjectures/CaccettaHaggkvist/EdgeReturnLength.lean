import Mathlib

theorem Conjectures.CaccettaHaggkvist.EdgeReturnLength : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Walk : Rel → ℕ → V → V → Prop := fun A m u v => ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, A (f i) (f (i+1))
    let Avoid : Rel → Prop := fun A => ∀ v m, 0 < m → m ≤ k → ¬ Walk A m v v
    let Lapse : Rel → V → V → ℕ → Prop := fun A u v m => Walk A m u v ∧ ∀ i < m, ¬ Walk A i u v
    let AddArc : Rel → V → V → Rel := fun A i j v w => A v w ∨ (v=i ∧ w=j)
    let Sat : Rel → Prop := fun A => ∀ i j, ¬ A i j → ¬ Avoid (AddArc A i j)
    let Anti : Rel → Prop := fun A => ∀ i j, i ≠ j → ∃ v, A i v ∧ ¬ A j v
    let Split : Rel → Prop := fun A => ∀ u v, A u v → Lapse A v u k
    (2 ≤ k → ∀ A, Avoid A → Sat A → Anti A → Split A)) := by
  classical
  intro k V _ _ Rel Walk Avoid Lapse AddArc Sat Anti Split hk2 A hAvoid hSat hAnti u v huv
  have hneq : u ≠ v := by
    rintro rfl
    exact hAvoid u 1 (by omega) (by omega) ⟨fun _ => u, rfl, rfl, fun _ _ => huv⟩
  obtain ⟨w, hvw, hnuw⟩ := hAnti v u hneq.symm
  have hnot_avoid := hSat u w hnuw
  have hex_closed : ∃ v₀ m, 0 < m ∧ m ≤ k ∧ Walk (AddArc A u w) m v₀ v₀ := by
    by_contra hno
    exact hnot_avoid fun v₀ m hm0 hmk hw => hno ⟨v₀, m, hm0, hmk, hw⟩
  obtain ⟨v₀, m, hm0, hmk, f₀, hf₀0, hf₀m, hf₀step⟩ := hex_closed
  have hex_bad : ∃ r < m, ¬ A (f₀ r) (f₀ (r + 1)) := by
    by_contra hgood
    push Not at hgood
    exact hAvoid v₀ m hm0 hmk ⟨f₀, hf₀0, hf₀m, hgood⟩
  obtain ⟨r, hr_lt, hnotA⟩ := hex_bad
  have hfr : f₀ r = u ∧ f₀ (r + 1) = w := by
    rcases hf₀step r hr_lt with hA | hEq
    · exact absurd hA hnotA
    · exact hEq
  let g : ℕ → V := fun j => if j < m - r then f₀ (r + j) else f₀ (j - (m - r))
  have hg_step : ∀ t < m, AddArc A u w (g t) (g (t + 1)) := by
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
  have hwalk_add : Walk (AddArc A u w) (m - 1) w u := by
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
  have hstrip : ∀ n : ℕ, Walk (AddArc A u w) n w u → ∃ i ≤ n, Walk A i w u := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rintro ⟨f, hf0, hfn, hfstep⟩
      by_cases hgood : ∀ s < n, A (f s) (f (s + 1))
      · exact ⟨n, le_rfl, f, hf0, hfn, hgood⟩
      · push Not at hgood
        obtain ⟨s, hs_lt, hs_notA⟩ := hgood
        have hfs : f s = u := by
          rcases hfstep s hs_lt with hA | hEq
          · exact absurd hA hs_notA
          · exact hEq.1
        obtain ⟨i, hi_le, hi_walk⟩ := ih s hs_lt ⟨f, hf0, hfs, fun t ht => hfstep t (by omega)⟩
        exact ⟨i, hi_le.trans hs_lt.le, hi_walk⟩
  obtain ⟨i, hi_le, f₁, hf₁0, hf₁i, hf₁step⟩ := hstrip (m - 1) hwalk_add
  have hik : i + 2 > k := by
    by_contra hle
    push Not at hle
    let f₂ : ℕ → V := fun t => if t = 0 then u else if t = 1 then v else f₁ (t - 2)
    have hf₂ : Walk A (i + 2) u u := by
      refine ⟨f₂, rfl, ?_, ?_⟩
      · dsimp only [f₂]
        have hi1 : i + 2 ≠ 1 := by omega
        simp [hi1, hf₁i]
      · intro t ht
        rcases Nat.lt_trichotomy t 1 with ht0 | rfl | htgt
        · have ht0' : t = 0 := by omega
          subst ht0'
          dsimp only [f₂]
          simp [huv]
        · dsimp only [f₂]
          simp [hf₁0, hvw]
        · have ht0 : t ≠ 0 := by omega
          have ht1 : t ≠ 1 := by omega
          have ht10 : t + 1 ≠ 0 := by omega
          have ht11 : t + 1 ≠ 1 := by omega
          dsimp only [f₂]
          simp only [ht0, ht1, ht10, ht11, ite_false]
          have hsub : t + 1 - 2 = t - 2 + 1 := by omega
          rw [hsub]
          exact hf₁step (t - 2) (by omega)
    exact hAvoid u (i + 2) (by omega) hle hf₂
  have hi_eq : i = k - 1 := by omega
  subst hi_eq
  refine ⟨⟨fun t => if t = 0 then v else f₁ (t - 1), rfl, ?_, ?_⟩, ?_⟩
  · have hk0 : k ≠ 0 := by omega
    simp only [hk0, ite_false]
    exact hf₁i
  · intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp [hvw, hf₁0]
    · have ht10 : t + 1 ≠ 0 := by omega
      simp only [ht0, ht10, ite_false]
      have hsub : t + 1 - 1 = t - 1 + 1 := by omega
      rw [hsub]
      exact hf₁step (t - 1) (by omega)
  · intro j hj ⟨f₃, hf₃0, hf₃j, hf₃step⟩
    let f₄ : ℕ → V := fun t => if t = 0 then u else f₃ (t - 1)
    have hf₄ : Walk A (j + 1) u u := by
      refine ⟨f₄, rfl, ?_, ?_⟩
      · dsimp only [f₄]
        simp [hf₃j]
      · intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          dsimp only [f₄]
          simp [huv, hf₃0]
        · have ht10 : t + 1 ≠ 0 := by omega
          dsimp only [f₄]
          simp only [ht0, ht10, ite_false]
          have hsub : t + 1 - 1 = t - 1 + 1 := by omega
          rw [hsub]
          exact hf₃step (t - 1) (by omega)
    exact hAvoid u (j + 1) (by omega) (by omega) hf₄
