import Mathlib

theorem Conjectures.Cuts.Refute7296e38312c5a3dc4b387d1c : ¬ (by
    classical
    exact ∀ (A : Set ℕ), 0 < schnirelmannDensity A →
      ∃ (h n₀ : ℕ), ∀ n : ℕ, n₀ ≤ n →
        ∃ l : List ℕ, l.length = h ∧ (∀ a ∈ l, a ∈ A) ∧ l.sum = n) := by
  classical
  intro h
  let A : Set ℕ := {n | n ≡ 1 [MOD 2]}
  have hd : 0 < schnirelmannDensity A := by
    dsimp only [A]
    rw [schnirelmannDensity_setOfPred_modeq_one]
    norm_num
  have hD : (fun a => Classical.propDecidable (a ∈ A)) =
      (inferInstance : DecidablePred (· ∈ A)) := Subsingleton.elim _ _
  have hd' : 0 < @schnirelmannDensity A (fun a => Classical.propDecidable (a ∈ A)) := by
    rw [hD]
    exact hd
  obtain ⟨k, N, hN⟩ := h A hd'
  have parity (l : List ℕ) (hl : ∀ a ∈ l, a ∈ A) : l.sum ≡ l.length [MOD 2] := by
    induction l with
    | nil => exact Nat.ModEq.refl _
    | cons a l ih =>
      have ha : a ≡ 1 [MOD 2] := hl a (List.mem_cons_self)
      have ht := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
      simpa only [List.sum_cons, List.length_cons, Nat.succ_eq_add_one, Nat.add_comm]
        using ha.add ht
  have hs (n : ℕ) (hn : N ≤ n) : n ≡ k [MOD 2] := by
    obtain ⟨l, hlen, hl, hsum⟩ := hN n hn
    simpa only [hlen, hsum] using parity l hl
  have he := (hs N le_rfl).trans (hs (N+1) (Nat.le_succ N)).symm
  change N % 2 = (N + 1) % 2 at he
  omega
