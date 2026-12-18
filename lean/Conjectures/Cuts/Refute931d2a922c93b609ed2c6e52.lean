import Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52.Exhaust

open PairedWin

theorem Conjectures.Cuts.Refute931d2a922c93b609ed2c6e52 : ¬ (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    let S := fun r k : ℕ => (Finset.Ico 2 k).filter (fun a => W r k a)
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2^k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        ∃ p q : ℕ, N/5<p ∧ p<q ∧ Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧ (S p k ∩ S q k).Nonempty) := by
  intro H
  obtain ⟨p, q, hl, hlt, hp, hq, hsum, a, ha⟩ :=
    H 20 le_rfl 1058878 (by omega) (by omega) ⟨529439, rfl⟩
  change 209715 < p at hl
  have he : 1058878 - p = q := by omega
  apply exhaust divisors groups cover misses hl (by omega) hp (he.symm ▸ hq)
  obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb, hw⟩ := Finset.mem_filter.mp h₁
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hb
  apply found_spec hlo hhi
  unfold hit
  rw [show Nat.sub 1058878 p = q from he, Bool.and_eq_true]
  exact ⟨fits_spec hp.pos (by omega) hw, fits_spec hq.pos (by omega) (Finset.mem_filter.mp h₂).2⟩
