import Mathlib
import Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2

theorem Conjectures.Goldbach.ZwsEventual : (by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q*r)) := by
  letI := Classical.propDecidable
  obtain ⟨c,T,hc,hT,H⟩ := Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2
  refine ⟨T, ?_⟩
  intro N hN he
  have h := H N hN (Nat.even_iff.mp he)
  have hn : 1 < (N : ℝ) := by exact_mod_cast (show 1 < N from Nat.lt_of_succ_le ((Nat.le_add_right 2 4).trans (hT.trans hN)))
  have hl := Real.log_pos hn
  have hp : 0 < ∏ r ∈ (Finset.Icc 3 N).filter (fun r : ℕ => r.Prime ∧ r ∣ N),
      (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
    apply Finset.prod_pos
    intro r hr
    have h3 : (3 : ℝ) ≤ r := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    exact div_pos (by linarith) (by linarith)
  have hc' := lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos hc hp) (lt_trans zero_lt_one hn)) (pow_pos hl 2)) h
  rw [Nat.cast_pos, Finset.card_pos] at hc'
  obtain ⟨p, hpm⟩ := hc'
  obtain ⟨hi, hpr, hq⟩ := Finset.mem_filter.mp hpm
  have hle := (Finset.mem_Icc.mp hi).2
  have eq : N = p + (N-p) := (Nat.add_sub_of_le (hle.trans (Nat.sub_le N 2))).symm
  refine ⟨p,hpr,?_⟩
  rcases hq with hq | ⟨q,r,hq,hr,e⟩
  · exact Or.inl ⟨N-p,hq,eq⟩
  · exact Or.inr ⟨q,r,hq,hr,by rw [e]; exact eq⟩
