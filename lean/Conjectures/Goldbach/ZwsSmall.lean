import Mathlib

private def zwsPairs : List ℕ := [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 3, 5, 7, 31, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 3, 5, 7, 3, 5, 7, 47, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 7, 3, 5, 3, 5, 7, 13, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 23, 11, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 31, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 5, 7, 19, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 5, 7, 3]

private def zwsCheck : ℕ → List ℕ → Bool
  | _, [] => true
  | n, p :: ps => decide ((2 ≤ p ∧ p.minFac = p) ∧ (2 ≤ n-p ∧ (n-p).minFac = n-p) ∧ p ≤ n) && zwsCheck (n+2) ps

private theorem zwsCover (ps : List ℕ) (n : ℕ) (h : zwsCheck n ps)
    (k : ℕ) (hk : k < ps.length) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n + 2*k = p + q := by
  induction ps generalizing n k with
  | nil => simp at hk
  | cons p ps ih =>
    simp only [zwsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => exact ⟨p, n-p, Nat.prime_def_minFac.mpr h.1.1, Nat.prime_def_minFac.mpr h.1.2.1, by have := h.1.2.2; omega⟩
    | succ k =>
      rw [show n + 2 * (k+1) = n+2 + 2*k by omega]
      exact ih (n+2) h.2 k (Nat.lt_of_succ_lt_succ hk)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in

theorem Conjectures.Goldbach.ZwsSmall : (by
  classical
  exact
    ∀ N : ℕ, 2 < N → N ≤ 1000 → Even N → ∃ p : ℕ, Nat.Prime p ∧ ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
      ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q*r)) := by
  intro N hN hmax he
  have hc : zwsCheck 4 zwsPairs := by decide +kernel
  have hl : zwsPairs.length = 499 := by decide +kernel
  obtain ⟨a, ha⟩ := he
  obtain ⟨p,q,hp,hq,hs⟩ := zwsCover zwsPairs 4 hc (a-2) (by omega)
  exact ⟨p, hp, Or.inl ⟨q, hq, by omega⟩⟩
