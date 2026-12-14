import Mathlib

theorem Conjectures.CaccettaHaggkvist.SparseInverseBoundary : (by
  classical
  exact ∀ (k : ℕ) (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Rev : Rel → Rel := fun A v w => A w v
    let Vec : Type := V → ℚ
    let Mass : Vec → Finset V → ℚ := fun z S => ∑ i ∈ S, z i
    let Tot : Vec → ℚ := fun z => ∑ i, z i
    let Hit : Rel → Vec → V → ℚ := fun A z i => Mass z (Out A i)
    let Act : Rel → Vec → Vec := fun A z i => (k : ℚ) * Hit A z i - Tot z
    let Table : Type := V → V → ℚ
    let Right : Rel → Table → Prop := fun A C => ∀ i j, Act A (fun t => C t j) i = if i = j then 1 else 0
    let Left : Rel → Table → Prop := fun A C => ∀ i j, Act (Rev A) (C i) j = if i = j then 1 else 0
    let Inverse : Rel → Table → Prop := fun A C => Right A C ∧ Left A C ∧ ∀ i j, 0 ≤ C i j
    let Pos : Vec → Finset V := fun z => Finset.univ.filter (fun v => 0 < z v)
    let Pred : Table → Finset V → Finset V := fun C U => Finset.univ.filter (fun i => ∃ j ∈ U, 0 < C i j)
    let Spread : Table → Prop := fun C => ∀ U : Finset V, U.Nonempty → Fintype.card V ≤ (Pred C U).card + k * (Pred C U \ U).card
    let Sparse : Table → Prop := fun C => ∃ i j, C i j = 0
    (2 ≤ k → ∀ A C, Inverse A C → Spread C → Sparse C → (∀ i, ¬ A i i) → ∃ i h j, C i j = 0 ∧ 0 < C i h ∧ 0 < C h j ∧ (Pos (fun v => C v j)) ≠ Finset.univ ∧ Fintype.card V ≤ (Pred C {j}).card + k * (Pred C {j} \ {j}).card)) := by
  classical
  intro k V _ _ Rel Out Rev Vec Mass Tot Hit Act Table Right Left Inverse Pos Pred Spread Sparse
    hk2 A C ⟨hRight, hLeft, hCnn⟩ hSpread ⟨i₀, j₀, hC0⟩ _
  let R : V → V → Prop := fun u v => 0 < C u v
  have hex_out : ∀ i : V, ∃ h : V, R i h := by
    intro i
    by_contra hno
    push Not at hno
    have hzero : ∀ t : V, C i t = 0 := fun t => le_antisymm (not_lt.mp (hno t)) (hCnn i t)
    have hact := hLeft i i
    dsimp only [Act, Hit, Mass, Tot] at hact
    simp [hzero] at hact
  have hconn : ∀ u v : V, Relation.ReflTransGen R u v := by
    intro u v
    let W : Finset V := Finset.univ.filter (fun a => Relation.ReflTransGen R a v)
    have hvW : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ v, .refl⟩
    have hpred_sub : Pred C W ⊆ W := by
      intro a ha
      obtain ⟨b, hbW, hab⟩ := (Finset.mem_filter.mp ha).2
      have hbv := (Finset.mem_filter.mp hbW).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, .head hab hbv⟩
    have hsdiff : Pred C W \ W = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hpred_sub
    have hsp := hSpread W ⟨v, hvW⟩
    rw [hsdiff, Finset.card_empty, mul_zero, add_zero] at hsp
    have hW_card : W.card = Fintype.card V :=
      le_antisymm (Finset.card_le_univ W) (hsp.trans (Finset.card_le_card hpred_sub))
    have hW_univ : W = Finset.univ := Finset.eq_univ_of_card W hW_card
    have huW : u ∈ W := hW_univ ▸ Finset.mem_univ u
    exact (Finset.mem_filter.mp huW).2
  let WalkR : ℕ → V → V → Prop := fun m x y =>
    ∃ f : ℕ → V, f 0 = x ∧ f m = y ∧ ∀ t < m, R (f t) (f (t + 1))
  have hex_pos_walk : ∃ m : ℕ, 0 < m ∧ ∃ x y : V, C x y = 0 ∧ WalkR m x y := by
    obtain ⟨h₀, hh₀⟩ := hex_out i₀
    have hreach := hconn h₀ j₀
    have hof_rt : ∀ a b : V, Relation.ReflTransGen R a b → ∃ n : ℕ, WalkR n a b := by
      intro a b hab
      induction hab with
      | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ h => by omega⟩
      | @tail b c _ hbc ih =>
          obtain ⟨n, f, hf0, hfn, hfstep⟩ := ih
          refine ⟨n + 1, fun t => if t ≤ n then f t else c, ?_, ?_, ?_⟩
          · simp [hf0]
          · have hn : ¬ (n + 1 ≤ n) := by omega
            simp [hn]
          · intro t ht
            by_cases htn : t + 1 ≤ n
            · have ht0 : t ≤ n := by omega
              simp only [ht0, htn, ite_true]
              exact hfstep t (by omega)
            · have hteq : t = n := by omega
              subst hteq
              have ht0 : t ≤ t := le_rfl
              have htn1 : ¬ (t + 1 ≤ t) := by omega
              simp only [ht0, htn1, ite_true, ite_false, hfn]
              exact hbc
    obtain ⟨n, f, hf0, hfn, hfstep⟩ := hof_rt h₀ j₀ hreach
    refine ⟨n + 1, Nat.succ_pos n, i₀, j₀, hC0, fun t => if t = 0 then i₀ else f (t - 1), rfl, ?_, ?_⟩
    · simp [hfn]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simp [hf0, hh₀]
      · have ht1 : t + 1 ≠ 0 := by omega
        simp only [ht0, ht1, ite_false]
        have heq : t + 1 - 1 = t - 1 + 1 := by omega
        rw [heq]
        exact hfstep (t - 1) (by omega)
  let m : ℕ := Nat.find hex_pos_walk
  have hm_spec : 0 < m ∧ ∃ x y : V, C x y = 0 ∧ WalkR m x y := Nat.find_spec hex_pos_walk
  obtain ⟨hm0, x, y, hCxy0, f, hf0, hfm, hfstep⟩ := hm_spec
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    rw [hm1] at hfm
    have hr := hfstep 0 (by omega)
    rw [hf0, hfm] at hr
    exact (ne_of_gt hr) hCxy0
  have hm_eq2 : m = 2 := by
    by_contra hne
    have hm3 : 3 ≤ m := by omega
    rcases lt_or_eq_of_le (hCnn (f 0) (f 2)) with hpos02 | hzero02
    · have hshorter : 0 < m - 1 ∧ ∃ x' y' : V, C x' y' = 0 ∧ WalkR (m - 1) x' y' := by
        refine ⟨by omega, x, y, hCxy0, fun t => if t = 0 then f 0 else f (t + 1), ?_, ?_, ?_⟩
        · simp [hf0]
        · have hm0' : m - 1 ≠ 0 := by omega
          simp [hm0', (by omega : m - 1 + 1 = m), hfm]
        · intro t ht
          by_cases ht0 : t = 0
          · subst ht0; simp; exact hpos02
          · have ht1 : t + 1 ≠ 0 := by omega
            simp only [ht0, ht1, ite_false]
            have heq : t + 1 + 1 = t + 1 + 1 := rfl
            exact hfstep (t + 1) (by omega)
      exact Nat.find_min hex_pos_walk (by omega : m - 1 < m) hshorter
    · have hwalk2 : 0 < 2 ∧ ∃ x' y' : V, C x' y' = 0 ∧ WalkR 2 x' y' := by
        refine ⟨by omega, f 0, f 2, hzero02.symm, f, rfl, rfl, fun t ht => hfstep t (by omega)⟩
      exact Nat.find_min hex_pos_walk (by omega : 2 < m) hwalk2
  rw [hm_eq2] at hfm
  have hr01 : R (f 0) (f 1) := hfstep 0 (by omega)
  have hr12 : R (f 1) (f 2) := hfstep 1 (by omega)
  rw [hf0] at hr01
  rw [hfm] at hr12
  refine ⟨x, f 1, y, hCxy0, hr01, hr12, ?_, hSpread {y} (Finset.singleton_nonempty y)⟩
  intro heq
  have hxmem : x ∈ Pos (fun v => C v y) := heq.symm ▸ Finset.mem_univ x
  have hCpos : 0 < C x y := (Finset.mem_filter.mp hxmem).2
  exact (ne_of_gt hCpos) hCxy0
