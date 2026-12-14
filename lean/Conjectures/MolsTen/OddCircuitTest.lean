import Mathlib

theorem Conjectures.MolsTen.OddCircuitTest : (by
  classical
  let Grid : Type := (Fin 10 × Fin 10)
  let Line : Type := Finset Grid
  let Letter : Type := Fin 10
  let Base : Type := Fin 4 → Grid → Letter
  let Cols : Base → Line → Line → Prop := fun F R W => W ⊆ R ∧ ∀ x ∈ R, ∀ y ∈ R, x ≠ y → (∃ i, F i x = F i y) → ((x ∈ W) ↔ (y ∉ W))
  let Neighbour : Base → Grid → Grid → Prop := fun F x y => x ≠ y ∧ ∃ i, F i x = F i y
  let Walk : Base → Line → Grid → Grid → ℕ → Prop := fun F R x y n => ∃ a : ℕ → Grid, a 0 = x ∧ a n = y ∧ (∀ i ≤ n, a i ∈ R) ∧ ∀ i < n, Neighbour F (a i) (a (i+1))
  exact (∀ F R, (∃ W, Cols F R W) ↔ (∀ x n, Walk F R x x n → Even n))) := by
  classical
  intro Grid Line Letter Base Cols Neighbour Walk
  dsimp only [Grid, Line, Letter, Base, Cols, Neighbour, Walk]
  intro F R
  constructor
  · rintro ⟨W, _, hCols⟩
    have hpar : ∀ n x y,
        (∃ a : ℕ → Fin 10 × Fin 10, a 0 = x ∧ a n = y ∧ (∀ i ≤ n, a i ∈ R) ∧
          ∀ i < n, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1))) →
        (Even n ↔ ((x ∈ W) ↔ (y ∈ W))) := by
      intro n
      induction n with
      | zero =>
        intro x y ⟨a, ha0, hay, _, _⟩
        have hxy : x = y := ha0.symm.trans hay
        subst hxy
        simp
      | succ n ih =>
        intro x y ⟨a, ha0, han, hmem, hstep⟩
        have hw_n : ∃ b : ℕ → Fin 10 × Fin 10, b 0 = x ∧ b n = a n ∧ (∀ i ≤ n, b i ∈ R) ∧
            ∀ i < n, b i ≠ b (i + 1) ∧ ∃ k, F k (b i) = F k (b (i + 1)) :=
          ⟨a, ha0, rfl, fun i hi => hmem i (Nat.le_succ_of_le hi), fun i hi => hstep i (Nat.lt_succ_of_lt hi)⟩
        have ihn := ih x (a n) hw_n
        have hzn : a n ∈ R := hmem n (Nat.le_succ n)
        have hyn : y ∈ R := han ▸ hmem (n + 1) (le_refl _)
        have hstep_n := han ▸ hstep n (Nat.lt_succ_self n)
        have hflip : (a n ∈ W) ↔ (y ∉ W) := hCols (a n) hzn y hyn hstep_n.1 hstep_n.2
        rw [Nat.even_add_one]
        tauto
    intro x n hw
    exact (hpar n x x hw).mpr Iff.rfl
  · intro hEven
    have neigh_symm : ∀ {x y : Fin 10 × Fin 10},
        (x ≠ y ∧ ∃ i, F i x = F i y) → (y ≠ x ∧ ∃ i, F i y = F i x) := by
      intro x y ⟨hne, i, hi⟩
      exact ⟨hne.symm, i, hi.symm⟩
    have walk_zero : ∀ {x : Fin 10 × Fin 10}, x ∈ R →
        ∃ a : ℕ → Fin 10 × Fin 10, a 0 = x ∧ a 0 = x ∧ (∀ i ≤ 0, a i ∈ R) ∧
          ∀ i < 0, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1)) := by
      intro x hx
      exact ⟨fun _ => x, rfl, rfl, fun _ _ => hx, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    have walk_one : ∀ {x y : Fin 10 × Fin 10}, x ∈ R → y ∈ R →
        (x ≠ y ∧ ∃ i, F i x = F i y) →
        ∃ a : ℕ → Fin 10 × Fin 10, a 0 = x ∧ a 1 = y ∧ (∀ i ≤ 1, a i ∈ R) ∧
          ∀ i < 1, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1)) := by
      intro x y hx hy hxy
      refine ⟨fun k => if k = 0 then x else y, rfl, by simp, ?_, ?_⟩
      · intro i _
        dsimp only
        split_ifs <;> assumption
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        simpa using hxy
    have walk_trans : ∀ {a b c : Fin 10 × Fin 10} {m n : ℕ},
        (∃ p : ℕ → Fin 10 × Fin 10, p 0 = a ∧ p m = b ∧ (∀ i ≤ m, p i ∈ R) ∧
          ∀ i < m, p i ≠ p (i + 1) ∧ ∃ k, F k (p i) = F k (p (i + 1))) →
        (∃ q : ℕ → Fin 10 × Fin 10, q 0 = b ∧ q n = c ∧ (∀ i ≤ n, q i ∈ R) ∧
          ∀ i < n, q i ≠ q (i + 1) ∧ ∃ k, F k (q i) = F k (q (i + 1))) →
        ∃ f : ℕ → Fin 10 × Fin 10, f 0 = a ∧ f (m + n) = c ∧ (∀ i ≤ m + n, f i ∈ R) ∧
          ∀ i < m + n, f i ≠ f (i + 1) ∧ ∃ k, F k (f i) = F k (f (i + 1)) := by
      intro a b c m n ⟨p, hp0, hpm, hp_mem, hp_step⟩ ⟨q, hq0, hqn, hq_mem, hq_step⟩
      refine ⟨fun k => if k ≤ m then p k else q (k - m), by simp [hp0], ?_, ?_, ?_⟩
      · by_cases hn : n = 0
        · subst hn
          simp [hpm, ← hq0, hqn]
        · have hnot : ¬ (m + n ≤ m) := by omega
          simp [hnot, hqn]
      · intro k hk
        dsimp only
        split_ifs with hkm
        · exact hp_mem k hkm
        · exact hq_mem (k - m) (by omega)
      · intro k hk
        dsimp only
        split_ifs with hk0 hk1
        · exact hp_step k (by omega)
        · have hkm : k = m := by omega
          have hsub : m + 1 - m = 1 := by omega
          rw [hkm, hpm, ← hq0, hsub]
          exact hq_step 0 (by omega)
        · omega
        · have hsub : k + 1 - m = (k - m) + 1 := by omega
          rw [hsub]
          exact hq_step (k - m) (by omega)
    have walk_rev : ∀ {a b : Fin 10 × Fin 10} {m : ℕ},
        (∃ p : ℕ → Fin 10 × Fin 10, p 0 = a ∧ p m = b ∧ (∀ i ≤ m, p i ∈ R) ∧
          ∀ i < m, p i ≠ p (i + 1) ∧ ∃ k, F k (p i) = F k (p (i + 1))) →
        ∃ f : ℕ → Fin 10 × Fin 10, f 0 = b ∧ f m = a ∧ (∀ i ≤ m, f i ∈ R) ∧
          ∀ i < m, f i ≠ f (i + 1) ∧ ∃ k, F k (f i) = F k (f (i + 1)) := by
      intro a b m ⟨p, hp0, hpm, hp_mem, hp_step⟩
      refine ⟨fun k => p (m - k), by simp [hpm], by simp [hp0], ?_, ?_⟩
      · intro k _
        exact hp_mem (m - k) (by omega)
      · intro k hk
        dsimp only
        have hsub : m - k = (m - (k + 1)) + 1 := by omega
        rw [hsub]
        exact neigh_symm (hp_step (m - (k + 1)) (by omega))
    let Comp : (Fin 10 × Fin 10) → Finset (Fin 10 × Fin 10) := fun x =>
      R.filter (fun r => ∃ m, ∃ a : ℕ → Fin 10 × Fin 10, a 0 = r ∧ a m = x ∧
        (∀ i ≤ m, a i ∈ R) ∧ ∀ i < m, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1)))
    let root : (Fin 10 × Fin 10) → Fin 10 × Fin 10 := fun x =>
      if h : (Comp x).Nonempty then Classical.choose h else (0, 0)
    have root_walk : ∀ {x : Fin 10 × Fin 10}, x ∈ R →
        ∃ m, ∃ a : ℕ → Fin 10 × Fin 10, a 0 = root x ∧ a m = x ∧
          (∀ i ≤ m, a i ∈ R) ∧ ∀ i < m, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1)) := by
      intro x hx
      have hne : (Comp x).Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, 0, walk_zero hx⟩⟩
      have hspec : root x ∈ Comp x := by
        simpa [root, hne] using Classical.choose_spec hne
      exact (Finset.mem_filter.mp hspec).2
    have comp_eq_of_edge : ∀ {x y : Fin 10 × Fin 10}, x ∈ R → y ∈ R →
        (x ≠ y ∧ ∃ i, F i x = F i y) → Comp x = Comp y := by
      intro x y hx hy hxy
      ext r
      dsimp only [Comp]
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hrR, m, hm⟩
        exact ⟨hrR, m + 1, walk_trans hm (walk_one hx hy hxy)⟩
      · rintro ⟨hrR, m, hm⟩
        exact ⟨hrR, m + 1, walk_trans hm (walk_one hy hx (neigh_symm hxy))⟩
    have parity_eq : ∀ {a b : Fin 10 × Fin 10} {m n : ℕ},
        (∃ p : ℕ → Fin 10 × Fin 10, p 0 = a ∧ p m = b ∧ (∀ i ≤ m, p i ∈ R) ∧
          ∀ i < m, p i ≠ p (i + 1) ∧ ∃ k, F k (p i) = F k (p (i + 1))) →
        (∃ q : ℕ → Fin 10 × Fin 10, q 0 = a ∧ q n = b ∧ (∀ i ≤ n, q i ∈ R) ∧
          ∀ i < n, q i ≠ q (i + 1) ∧ ∃ k, F k (q i) = F k (q (i + 1))) →
        (Even m ↔ Even n) := by
      intro a b m n hm hn
      have hclosed := hEven a (m + n) (walk_trans hm (walk_rev hn))
      exact Nat.even_add.mp hclosed
    let W : Finset (Fin 10 × Fin 10) := R.filter (fun x =>
      ∃ m, (∃ a : ℕ → Fin 10 × Fin 10, a 0 = root x ∧ a m = x ∧
        (∀ i ≤ m, a i ∈ R) ∧ ∀ i < m, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1))) ∧ ¬ Even m)
    refine ⟨W, Finset.filter_subset _ _, ?_⟩
    intro x hx y hy hne hcoord
    have hxy : x ≠ y ∧ ∃ i, F i x = F i y := ⟨hne, hcoord⟩
    have hcomp : Comp x = Comp y := comp_eq_of_edge hx hy hxy
    have hroot : root x = root y := by simp only [root, hcomp]
    obtain ⟨m, hmx⟩ := root_walk hx
    have hmy : ∃ a : ℕ → Fin 10 × Fin 10, a 0 = root y ∧ a (m + 1) = y ∧
        (∀ i ≤ m + 1, a i ∈ R) ∧ ∀ i < m + 1, a i ≠ a (i + 1) ∧ ∃ k, F k (a i) = F k (a (i + 1)) := by
      rw [← hroot]
      exact walk_trans hmx (walk_one hx hy hxy)
    have hxW : x ∈ W ↔ ¬ Even m := by
      simp only [W, Finset.mem_filter, hx, true_and]
      constructor
      · rintro ⟨n, hnx, hne_n⟩ hEm
        exact hne_n ((parity_eq hnx hmx).mpr hEm)
      · intro hEm
        exact ⟨m, hmx, hEm⟩
    have hyW : y ∈ W ↔ ¬ Even (m + 1) := by
      simp only [W, Finset.mem_filter, hy, true_and]
      constructor
      · rintro ⟨n, hny, hne_n⟩ hEm1
        exact hne_n ((parity_eq hny hmy).mpr hEm1)
      · intro hEm1
        exact ⟨m + 1, hmy, hEm1⟩
    rw [hxW, hyW, Nat.even_add_one]
    tauto
