import Mathlib

theorem TatAux.card_split {b : ℕ} {d1 : DecidableEq ℕ} {d2 : DecidablePred (fun q : ℕ => q = b)}
    (s : Finset ℕ) :
    s.card = (s.erase b).card + (s.filter (fun q => q = b)).card := by
  by_cases hq : b ∈ s
  · have he : s.filter (fun q => q = b) = {b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun hx => hx.2
      · intro hx
        refine ⟨?_, hx⟩
        subst hx
        exact hq
    rw [he, Finset.card_singleton, Finset.card_erase_of_mem hq,
      Nat.sub_add_cancel (Finset.card_pos.mpr ⟨b, hq⟩)]
  · have he : s.filter (fun q => q = b) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨hx1, hx2⟩ := hx
      subst hx2
      exact hq hx1
    rw [he, Finset.card_empty, Nat.add_zero, Finset.erase_eq_of_notMem hq]

theorem Conjectures.Goldbach.ExploreTatuzawaEffectiveSiegelDichotomyException : (letI := Classical.propDecidable;
∀ (Q_set : Finset ℕ) (q_star : ℕ) (L : ℕ → ℝ) (c_eps ε : ℝ), (∀ q ∈ Q_set, q ≠ q_star → c_eps * (q : ℝ) ^ (-ε) ≤ L q) → let Q_reg := Q_set.erase q_star; let Q_exc := Q_set.filter (fun q => q = q_star); Q_exc.card ≤ 1 ∧ Q_set.card = Q_reg.card + Q_exc.card ∧ c_eps * Finset.sum Q_reg (fun q => (q : ℝ) ^ (-ε)) ≤ Finset.sum Q_reg L) := by
  intro Q_set q_star L c_eps ε h Q_reg Q_exc
  letI : (a : Prop) → Decidable a := Classical.propDecidable
  refine ⟨?_, TatAux.card_split Q_set, ?_⟩
  · apply Finset.card_le_one.mpr
    intro a ha b hb
    simp only [Q_exc, Finset.mem_filter] at ha hb
    exact ha.2.trans hb.2.symm
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    simp only [Q_reg, Finset.mem_erase] at hq
    exact h q hq.2 hq.1
