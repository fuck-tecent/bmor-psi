import Mathlib

set_option maxHeartbeats 1000000 in
theorem Conjectures.PerfectFactorsSixtyFour.SignedCircuitReconnection : (by
    classical
    exact ∀ (n r : ℕ), 0 < n →
      ∀ (a b : Fin r → ℕ) (same : Fin r → Bool),
      (∀ i, a i < b i ∧ b i < n) →
      Function.Injective a → Function.Injective b → (∀ i j, a i ≠ b j) →
      (let inside := fun (i : Fin r) (k : ℕ) => a i < k ∧ k < b i
       let inter := fun (i j : Fin r) => ¬ (inside i (a j) ↔ inside i (b j))
       let valid := fun (c : ℕ → ZMod 2) (u v : Fin r → ZMod 2) =>
         c n = c 0 ∧
         (∀ k, k < n → (∀ i, k ≠ a i ∧ k ≠ b i) → c k = c (k + 1)) ∧
         (∀ i, c (a i) = u i ∧ c (a i + 1) = v i ∧
            (if same i = true then c (b i) = u i ∧ c (b i + 1) = v i
             else c (b i) = v i ∧ c (b i + 1) = u i))
       (∀ c u v, valid c u v →
         (∀ k, k ≤ n → c k = c 0) ∧ (∀ i, u i = c 0 ∧ v i = c 0)) ↔
       (∀ x : Fin r → ZMod 2,
          (∀ i, (if same i = true then x i else 0) +
            (∑ j : Fin r, if inter i j then x j else 0) = 0) →
          ∀ i, x i = 0))) := by
  classical
  intro n r _hn a b same hab ha hb hd inside inter valid
  have twice : ∀ z : ZMod 2, z + z = 0 := by decide +kernel
  have flip : ∀ z w : ZMod 2, z - w = w - z := by decide +kernel
  let f (x : Fin r → ZMod 2) (k : ℕ) : ZMod 2 :=
    ∑ j, ((if a j < k then x j else 0) + (if b j < k then x j else 0))
  have closed (x : Fin r → ZMod 2) : f x n = f x 0 := by
    apply Finset.sum_congr rfl
    intro j _
    have h := hab j
    simp [h.2, h.1.trans h.2, twice]
  have diff (j k : ℕ) (z : ZMod 2) :
      (if j < k+1 then z else 0) - (if j < k then z else 0) =
        if k = j then z else 0 := by
    split_ifs <;> first | omega | simp
  have changeAt (x : Fin r → ZMod 2) (k : ℕ) : f x (k+1) - f x k =
      ∑ j, ((if k = a j then x j else 0) + (if k = b j then x j else 0)) := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← diff, ← diff]
    abel
  have atA (x : Fin r → ZMod 2) (i : Fin r) : f x (a i+1) - f x (a i) = x i := by
    rw [changeAt, Finset.sum_eq_single i]
    · simp [hd]
    · intro j _ hji
      simp [hd, ha.ne hji.symm]
    · simp
  have atB (x : Fin r → ZMod 2) (i : Fin r) : f x (b i+1) - f x (b i) = x i := by
    rw [changeAt, Finset.sum_eq_single i]
    · simp [(hd i i).symm]
    · intro j _ hji
      simp [(hd j i).symm, hb.ne hji.symm]
    · simp
  have away (x : Fin r → ZMod 2) (k : ℕ) (hk : ∀ i, k ≠ a i ∧ k ≠ b i) :
      f x k = f x (k+1) := by
    symm
    apply sub_eq_zero.mp
    rw [changeAt]
    exact Finset.sum_eq_zero fun j _ => by simp [(hk j).1, (hk j).2]
  have interval (i : Fin r) (y : ℕ) (z : ZMod 2) :
      (if y < b i then z else 0) - (if y < a i+1 then z else 0) =
        if inside i y then z else 0 := by
    have h := (hab i).1
    unfold inside
    split_ifs <;> first | omega | simp
  have middle (x : Fin r → ZMod 2) (i : Fin r) :
      f x (b i) - f x (a i+1) = ∑ j, if inter i j then x j else 0 := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [add_sub_add_comm, interval, interval]
    by_cases h : inside i (a j) <;> by_cases g : inside i (b j) <;>
      simp [inter, h, g, twice]
  constructor
  · intro mono x kernel
    have ok : valid (f x) (fun i => f x (a i)) (fun i => f x (a i+1)) := by
      refine ⟨closed x, fun k _ hk => away x k hk, fun i => ⟨rfl, rfl, ?_⟩⟩
      have h := kernel i
      rw [← middle] at h
      by_cases hs : same i = true
      · rw [ite_eq_left hs] at h ⊢
        have he : f x (b i) = f x (a i) := by
          apply sub_eq_zero.mp
          rw [← atA x i] at h
          convert h using 1
          abel
        exact ⟨he, sub_left_inj.mp (show f x (b i+1) - f x (a i) =
            f x (a i+1) - f x (a i) by rw [atA, ← he, atB])⟩
      · rw [ite_eq_right hs] at h ⊢
        rw [zero_add] at h
        have he := sub_eq_zero.mp h
        exact ⟨he, sub_left_inj.mp (show f x (b i+1) - f x (b i) =
            f x (a i) - f x (b i) by rw [atB, he, flip, atA])⟩
    intro i
    have hh := (mono _ _ _ ok).2 i
    rw [← atA x i, hh.1, hh.2, sub_self]
  · intro ker c u v ok
    let x (i : Fin r) := v i - u i
    have corr (k : ℕ) (hk : k ≤ n) : c k = c 0 + f x k := by
      induction k with
      | zero => simp [f]
      | succ k ih =>
        have d : c (k+1) - c k = f x (k+1) - f x k := by
          by_cases ha' : ∃ i, k = a i
          · obtain ⟨i, rfl⟩ := ha'
            rw [atA, (ok.2.2 i).1, (ok.2.2 i).2.1]
          by_cases hb' : ∃ i, k = b i
          · obtain ⟨i, rfl⟩ := hb'
            rw [atB]
            have h := (ok.2.2 i).2.2
            split at h
            · rw [h.1, h.2]
            · rw [h.1, h.2, flip]
          have h : ∀ i, k ≠ a i ∧ k ≠ b i :=
            fun i => ⟨fun e => ha' ⟨i,e⟩, fun e => hb' ⟨i,e⟩⟩
          rw [ok.2.1 k hk h, away x k h, sub_self, sub_self]
        rw [ih (by omega)] at d
        exact sub_eq_iff_eq_add.mp d |>.trans (by abel)
    have zero : ∀ i, x i = 0 := by
      apply ker
      intro i
      have hi := hab i
      have eq : c (b i) - c (a i+1) = f x (b i) - f x (a i+1) := by
        rw [corr _ (by omega), corr (a i+1) (by omega)]
        abel
      rw [← middle, ← eq, (ok.2.2 i).2.1]
      have h := (ok.2.2 i).2.2
      split at h
      · rename_i hs
        simp only [hs, ↓reduceIte, h.1, x]
        abel
      · rename_i hs
        simp [hs, h.1]
    have const (k : ℕ) (hk : k ≤ n) : c k = c 0 := by
      rw [corr _ hk]
      simp [f, zero]
    refine ⟨const, fun i => ?_⟩
    have hi := hab i
    rw [← (ok.2.2 i).1, ← (ok.2.2 i).2.1, const (a i) (by omega), const (a i+1) (by omega)]
    exact ⟨rfl, rfl⟩
