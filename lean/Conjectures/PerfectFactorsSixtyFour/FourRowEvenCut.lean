import Mathlib

private lemma even_card_of_involution {X : Type} (A : Finset X) (f : X → X)
    (hinv : Function.Involutive f) (hfix : ∀ x, f x ≠ x)
    (hmaps : ∀ x ∈ A, f x ∈ A) : Even A.card := by
  classical
  have main : ∀ n : ℕ, ∀ A : Finset X, A.card = n →
      (∀ x ∈ A, f x ∈ A) → Even A.card := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro A hAn hmaps
      by_cases hA : A = ∅
      · subst A
        simp
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hA
        have hfxA : f x ∈ A := hmaps x hx
        have hne_x_fx : x ≠ f x := (hfix x).symm
        let A' : Finset X := (A.erase x).erase (f x)
        have hfx_erase : f x ∈ A.erase x :=
          Finset.mem_erase.mpr ⟨hfix x, hfxA⟩
        have hcard1 : A'.card + 1 = (A.erase x).card := by
          dsimp only [A']
          exact Finset.card_erase_add_one hfx_erase
        have hcard2 : (A.erase x).card + 1 = A.card :=
          Finset.card_erase_add_one hx
        have hcard : A.card = A'.card + 2 := by omega
        have hclosed : ∀ y ∈ A', f y ∈ A' := by
          intro y hy
          have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
          have hy2 : y ∈ A.erase x := (Finset.mem_erase.mp hy).2
          have hyx : y ≠ x := (Finset.mem_erase.mp hy2).1
          have hyA : y ∈ A := (Finset.mem_erase.mp hy2).2
          have hfyA : f y ∈ A := hmaps y hyA
          have hfy_ne_x : f y ≠ x := by
            intro h
            have := congrArg f h
            rw [hinv y] at this
            exact hy1 this
          have hfy_ne_fx : f y ≠ f x := by
            intro h
            apply hyx
            have := congrArg f h
            rw [hinv y, hinv x] at this
            exact this
          exact Finset.mem_erase.mpr ⟨hfy_ne_fx,
            Finset.mem_erase.mpr ⟨hfy_ne_x, hfyA⟩⟩
        have hlt : A'.card < n := by omega
        have hA'even : Even A'.card := ih A'.card hlt A' rfl hclosed
        rw [hcard]
        obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp hA'even
        rw [even_iff_exists_two_mul]
        exact ⟨k + 1, by omega⟩
  exact main A.card A rfl hmaps

theorem Conjectures.PerfectFactorsSixtyFour.FourRowEvenCut : (by
    classical
    exact ∀ (X : Type) [Fintype X] (m : Fin 5 → X → X) (U : Finset X),
      let d := fun i : Fin 5 => (U.filter (fun x : X => m i x ∉ U)).card
      let total := d 1 + d 2 + d 3 + d 4
      (∀ i, Function.Involutive (m i) ∧ ∀ x, m i x ≠ x) →
      (∀ i j : Fin 5, i ≠ j → ∀ c : X → Bool,
        (∀ x, c (m i x) = c x) → (∀ x, c (m j x) = c x) → ∀ a b, c a = c b) →
      U.Nonempty → (∃ x : X, x ∉ U) → Even U.card →
        6 ≤ total ∧
        (total = 6 → ∃ k : Fin 5, k ≠ 0 ∧ d k = 0 ∧
          ∀ i : Fin 5, i ≠ 0 → i ≠ k → d i = 2) ∧
        (d 0 = 0 → 8 ≤ total ∧ (total = 8 → ∀ i : Fin 5, i ≠ 0 → d i = 2))) := by
  classical
  intro X _ m U
  dsimp only
  intro hshape hconn hUne hXnot hUeven
  let d : Fin 5 → ℕ := fun i => (U.filter (fun x => m i x ∉ U)).card
  let total : ℕ := d 1 + d 2 + d 3 + d 4
  change 6 ≤ total ∧
    (total = 6 → ∃ k : Fin 5, k ≠ 0 ∧ d k = 0 ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ k → d i = 2) ∧
    (d 0 = 0 → 8 ≤ total ∧ (total = 8 → ∀ i : Fin 5, i ≠ 0 → d i = 2))
  have hd_even : ∀ i : Fin 5, Even (d i) := by
    intro i
    let I : Finset X := U.filter (fun x => m i x ∈ U)
    have hIclosed : ∀ x ∈ I, m i x ∈ I := by
      intro x hx
      have hxU : x ∈ U := (Finset.mem_filter.mp hx).1
      have hmxU : m i x ∈ U := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hmxU, ?_⟩
      rw [(hshape i).1 x]
      exact hxU
    have hIeven : Even I.card :=
      even_card_of_involution I (m i) (hshape i).1 (hshape i).2 hIclosed
    have hsum : I.card + d i = U.card := by
      dsimp only [I, d]
      exact Finset.card_filter_add_card_filter_not (s := U)
        (p := fun x => m i x ∈ U)
    obtain ⟨a, ha⟩ := even_iff_exists_two_mul.mp hUeven
    obtain ⟨b, hb⟩ := even_iff_exists_two_mul.mp hIeven
    rw [even_iff_exists_two_mul]
    exact ⟨a - b, by omega⟩
  have hzero_pair : ∀ i j : Fin 5, i ≠ j → d i = 0 → d j = 0 → False := by
    intro i j hij hdi hdj
    have hpres : ∀ (k : Fin 5), d k = 0 → ∀ x, (x ∈ U ↔ m k x ∈ U) := by
      intro k hk x
      have hempty : U.filter (fun y => m k y ∉ U) = ∅ :=
        Finset.card_eq_zero.mp hk
      have hforward : ∀ y, y ∈ U → m k y ∈ U := by
        intro y hy
        by_contra hnot
        have hmem : y ∈ U.filter (fun z => m k z ∉ U) :=
          Finset.mem_filter.mpr ⟨hy, hnot⟩
        rw [hempty] at hmem
        simp at hmem
      constructor
      · exact hforward x
      · intro hmx
        have h := hforward (m k x) hmx
        rwa [(hshape k).1 x] at h
    let c : X → Bool := fun x => if x ∈ U then true else false
    have hci : ∀ x, c (m i x) = c x := by
      intro x
      have hxiff := hpres i hdi x
      by_cases hx : x ∈ U
      · have hmx : m i x ∈ U := hxiff.1 hx
        simp [c, hx, hmx]
      · have hmx : m i x ∉ U := fun hm => hx (hxiff.2 hm)
        simp [c, hx, hmx]
    have hcj : ∀ x, c (m j x) = c x := by
      intro x
      have hxiff := hpres j hdj x
      by_cases hx : x ∈ U
      · have hmx : m j x ∈ U := hxiff.1 hx
        simp [c, hx, hmx]
      · have hmx : m j x ∉ U := fun hm => hx (hxiff.2 hm)
        simp [c, hx, hmx]
    obtain ⟨a, haU⟩ := hUne
    obtain ⟨b, hbU⟩ := hXnot
    have hcab := hconn i j hij c hci hcj a b
    simp [c, haU, hbU] at hcab
  have hd_ge : ∀ i : Fin 5, d i = 0 ∨ 2 ≤ d i := by
    intro i
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.mp (hd_even i)
    by_cases h0 : d i = 0
    · exact Or.inl h0
    · right
      omega
  have hge_of_zero : ∀ i j : Fin 5, i ≠ j → d j = 0 → 2 ≤ d i := by
    intro i j hij hj
    rcases hd_ge i with hzi | hge
    · exact (hzero_pair i j hij hzi hj).elim
    · exact hge
  have htotal_ge : 6 ≤ total := by
    dsimp only [total]
    rcases hd_ge 1 with h1 | h1
    · have h2 := hge_of_zero 2 1 (by decide) h1
      have h3 := hge_of_zero 3 1 (by decide) h1
      have h4 := hge_of_zero 4 1 (by decide) h1
      omega
    · rcases hd_ge 2 with h2 | h2
      · have h3 := hge_of_zero 3 2 (by decide) h2
        have h4 := hge_of_zero 4 2 (by decide) h2
        omega
      · rcases hd_ge 3 with h3 | h3
        · have h4 := hge_of_zero 4 3 (by decide) h3
          omega
        · rcases hd_ge 4 with h4 | h4
          · omega
          · omega
  have hclass6 : total = 6 → ∃ k : Fin 5, k ≠ 0 ∧ d k = 0 ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ k → d i = 2 := by
    intro htotal6
    have htotal6' : d 1 + d 2 + d 3 + d 4 = 6 := by
      simpa [total] using htotal6
    have hexzero : ∃ k : Fin 5, k ≠ 0 ∧ d k = 0 := by
      by_contra hno
      have h1 : 2 ≤ d 1 := by
        rcases hd_ge 1 with h | h
        · exact (hno ⟨1, by decide, h⟩).elim
        · exact h
      have h2 : 2 ≤ d 2 := by
        rcases hd_ge 2 with h | h
        · exact (hno ⟨2, by decide, h⟩).elim
        · exact h
      have h3 : 2 ≤ d 3 := by
        rcases hd_ge 3 with h | h
        · exact (hno ⟨3, by decide, h⟩).elim
        · exact h
      have h4 : 2 ≤ d 4 := by
        rcases hd_ge 4 with h | h
        · exact (hno ⟨4, by decide, h⟩).elim
        · exact h
      omega
    obtain ⟨k, hk0, hkz⟩ := hexzero
    have hge_other : ∀ j : Fin 5, j ≠ k → 2 ≤ d j := by
      intro j hj
      exact hge_of_zero j k hj hkz
    refine ⟨k, hk0, hkz, ?_⟩
    intro i hi0 hik
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      fin_cases k <;> simp_all
    have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
      fin_cases i <;> simp_all
    rcases hk_cases with rfl | rfl | rfl | rfl <;>
      rcases hi_cases with rfl | rfl | rfl | rfl <;>
      simp_all
    all_goals
      try have h1 : 2 ≤ d 1 := hge_other 1 (by decide)
      try have h2 : 2 ≤ d 2 := hge_other 2 (by decide)
      try have h3 : 2 ≤ d 3 := hge_other 3 (by decide)
      try have h4 : 2 ≤ d 4 := hge_other 4 (by decide)
      omega
  have hd0 : d 0 = 0 → 8 ≤ total ∧ (total = 8 → ∀ i : Fin 5, i ≠ 0 → d i = 2) := by
    intro hd0z
    have h1 : 2 ≤ d 1 := hge_of_zero 1 0 (by decide) hd0z
    have h2 : 2 ≤ d 2 := hge_of_zero 2 0 (by decide) hd0z
    have h3 : 2 ≤ d 3 := hge_of_zero 3 0 (by decide) hd0z
    have h4 : 2 ≤ d 4 := hge_of_zero 4 0 (by decide) hd0z
    refine ⟨?_, ?_⟩
    · dsimp only [total]
      omega
    · intro htotal8 i hi0
      have htotal8' : d 1 + d 2 + d 3 + d 4 = 8 := by
        simpa [total] using htotal8
      fin_cases i <;> simp_all
      all_goals omega
  exact ⟨htotal_ge, hclass6, hd0⟩
