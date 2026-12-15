import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Abel

theorem Conjectures.FiveFlow.CycleBoundaryPrefixCriterion : (by
  classical
  let K : Type := ZMod 5
  let Prev (k : ℕ) (i : Fin k) : Fin k :=
    ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
  let PrefixCard (k : ℕ) (a : Fin k → K) : ℕ :=
    ((Finset.univ : Finset (Fin k)).image
      (fun i : Fin k => ∑ j : Fin k, if j.val < i.val then a j else (0 : K))).card
  let CycleExt (k : ℕ) (a : Fin k → K) : Prop :=
    ∃ f : Fin k → K, (∀ i : Fin k, f i ≠ (0 : K)) ∧
      ∀ i : Fin k, f i - f (Prev k i) + a i = (0 : K)
  exact ∀ (k : ℕ) (a : Fin k → K),
    1 ≤ k → (∑ i : Fin k, a i) = (0 : K) →
    (PrefixCard k a < 5 ↔ CycleExt k a)) := by
  classical
  intro _ _ _ _ k a hk htotal
  let p : ℕ → ZMod 5 := fun n => ∑ j : Fin k, if j.val < n then a j else 0
  let prev : Fin k → Fin k := fun i =>
    ⟨(i.val + k - 1) % k, Nat.mod_lt _ hk⟩
  let last : Fin k := ⟨k - 1, by omega⟩
  let vals := Finset.univ.image (fun i : Fin k => p i.val)
  change vals.card < 5 ↔ ∃ f : Fin k → ZMod 5, (∀ i, f i ≠ 0) ∧
    ∀ i, f i - f (prev i) + a i = 0
  have pzero : p 0 = 0 := by simp [p]
  have pend : p k = 0 := by
    simpa [p, Fin.isLt] using htotal
  have step (i : Fin k) : p (i.val + 1) = p i.val + a i := by
    have split (j : Fin k) :
        (if j.val < i.val + 1 then a j else 0) =
        (if j.val < i.val then a j else 0) + (if i = j then a j else 0) := by
      by_cases h : i = j
      · subst j
        simp
      · have hn : j.val ≠ i.val := fun e => h (Fin.ext e.symm)
        have hi : (j.val < i.val + 1) ↔ j.val < i.val := by omega
        simp [hi, h]
    simp only [p, split, Finset.sum_add_distrib]
    simp
  have prev_zero (i : Fin k) (hi : i.val = 0) : prev i = last := by
    apply Fin.ext
    change (i.val + k - 1) % k = k - 1
    rw [hi, zero_add, Nat.mod_eq_of_lt (show k - 1 < k by omega)]
  have prev_pos (i : Fin k) (hi : 0 < i.val) : (prev i).val + 1 = i.val := by
    change (i.val + k - 1) % k + 1 = i.val
    rw [show i.val + k - 1 = i.val - 1 + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (show i.val - 1 < k by omega)]
    omega
  have cycle (i : Fin k) : p ((prev i).val + 1) = p i.val := by
    by_cases hi : i.val = 0
    · rw [prev_zero i hi, hi, pzero, show last.val + 1 = k by dsimp [last]; omega, pend]
    · rw [prev_pos i (by omega)]
  have card : (Finset.univ : Finset (ZMod 5)).card = 5 := by
    rw [Finset.card_univ, ZMod.card]
  constructor
  · intro h
    obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card (h.trans_eq card.symm)
    refine ⟨fun i => c - p (i.val + 1), ?_, ?_⟩
    · intro i
      apply sub_ne_zero.mpr
      intro he
      apply hc
      apply Finset.mem_image.mpr
      by_cases hi : i.val + 1 < k
      · exact ⟨⟨i.val + 1, hi⟩, Finset.mem_univ _, he.symm⟩
      · refine ⟨⟨0, hk⟩, Finset.mem_univ _, ?_⟩
        change p 0 = c
        rw [he, show i.val + 1 = k by omega, pzero, pend]
    · intro i
      change c - p (i.val + 1) - (c - p ((prev i).val + 1)) + a i = 0
      rw [cycle i, step i]
      abel
  · rintro ⟨f, hf, heq⟩
    have invariant (i : Fin k) : f (prev i) = f last - p i.val := by
      suffices aux : ∀ n (hn : n < k), f (prev ⟨n, hn⟩) = f last - p n from
        aux i.val i.isLt
      intro n
      induction n with
      | zero =>
        intro hn
        rw [prev_zero _ rfl, pzero, sub_zero]
      | succ n ih =>
        intro hn
        let j : Fin k := ⟨n, by omega⟩
        have hprev : prev ⟨n+1, hn⟩ = j := by
          apply Fin.ext
          exact Nat.add_right_cancel (prev_pos ⟨n+1, hn⟩ (Nat.succ_pos _))
        rw [hprev, show p (n+1) = p n + a j from step j]
        have hrel : f j = f (prev j) - a j := by
          calc
            f j = (f j - f (prev j) + a j) + (f (prev j) - a j) := by abel
            _ = f (prev j) - a j := by rw [heq j, zero_add]
        rw [hrel, show f (prev j) = f last - p n from ih j.isLt]
        abel
    refine lt_of_lt_of_eq ?_ card
    apply Finset.card_lt_card
    refine ⟨Finset.subset_univ _, ?_⟩
    intro hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hu (Finset.mem_univ (f last)))
    apply hf (prev i)
    rw [invariant i, hi, sub_self]
