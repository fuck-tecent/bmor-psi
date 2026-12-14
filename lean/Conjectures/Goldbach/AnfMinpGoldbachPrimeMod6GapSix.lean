import Mathlib.Data.Nat.Prime.Basic

private lemma prime_gt_three_mod6 {p : ℕ} (hp : p.Prime) (h3 : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : p % 2 = 1 := by
    have hnd : ¬ 2 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
    omega
  have h3d : p % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  omega

theorem Conjectures.Goldbach.AnfMinpGoldbachPrimeMod6GapSix : by
  classical
  exact
    ∀ n p p' : ℕ, 4 ≤ n → (2 * n) % 3 ≠ 0 →
      p.Prime → p'.Prime → (2 * n - p).Prime → (2 * n - p').Prime →
      3 < p → p < p' → p' < 2 * n - 3 →
        6 ∣ (p' - p) ∧ 6 ≤ p' - p := by
  intro n p p' hn h2n3 hp hp' hqp hqp' hp3 hpp' hp'hi
  have hp6 := prime_gt_three_mod6 hp hp3
  have hp'6 := prime_gt_three_mod6 hp' (by omega)
  have hqp6 := prime_gt_three_mod6 hqp (by omega)
  have hqp'6 := prime_gt_three_mod6 hqp' (by omega)
  have hmod : p' % 6 = p % 6 := by omega
  have hdvd : 6 ∣ (p' - p) := by omega
  exact ⟨hdvd, by omega⟩
