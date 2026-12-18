import Conjectures.Erdos.P389

/- Erdős 727. Mathematical argument from Tianyue Dai, Erdos727.tex, §7
   (https://github.com/Timony2008/erdos-727), using Elias's results in P389. -/

open Nat

namespace FactorialSquare727

-- Reflect the factors of the falling product in 2N, starting at distance two.
private lemma reflect_product {N p a : ℕ} (hp : p.Prime) (ha : p ^ a ∣ N)
    {j : ℕ} (hN : j + 1 < N) (hj : j + 1 < p ^ a) :
    ((2 * (N - 1)).descFactorial j).factorization p = (j + 1)!.factorization p := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hd : p ^ a ∣ 2 * (N - 1) + 1 + 1 := by
      rw [show 2 * (N - 1) + 1 + 1 = 2 * N by omega]
      exact dvd_mul_of_dvd_right ha _
    have he := factorization_row_eq_succ (j := j + 1) hp (by omega) hd hj
    rw [show 2 * (N - 1) + 1 - (j + 1) = 2 * (N - 1) - j by omega] at he
    have hn : (2 * (N - 1)).descFactorial j ≠ 0 := by
      rw [Ne, descFactorial_eq_zero_iff_lt]
      omega
    rw [descFactorial_succ, factorial_succ (j + 1), Nat.factorization_mul (by omega) hn,
      Nat.factorization_mul (by omega) (factorial_ne_zero _), Finsupp.add_apply,
      Finsupp.add_apply, he, ih (by omega) (by omega)]

private lemma remove_factors {K N j : ℕ} (hN : K < N) (hs : SmallPrimeCond K N)
    (hr : ∀ i, 1 ≤ i → i ≤ K → RowGood (2 * K) (N - i)) (hj : j + 1 ≤ K) :
    (2 * (N - 1)).descFactorial j ∣ centralBinom (N - 1) := by
  have hn : (2 * (N - 1)).descFactorial j ≠ 0 := by
    rw [Ne, descFactorial_eq_zero_iff_lt]
    omega
  apply (factorization_prime_le_iff_dvd hn (centralBinom_ne_zero _)).mp
  intro p hp
  rcases lt_or_ge (2 * K) p with h | h
  · exact large_prime_descFactorial_le hN hs hr (by omega) hp h
  let a := K + (K !).factorization p
  have hd : p ^ a ∣ N := hs p hp h
  have hk : K < p ^ a := calc
    K < 2 ^ K := Nat.lt_two_pow_self
    _ ≤ p ^ K := Nat.pow_le_pow_left hp.two_le _
    _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos (Nat.le_add_right _ _)
  rw [reflect_product hp hd (by omega) (hj.trans_lt hk)]
  have hc : N ∣ centralBinom (N - 1) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ N)] using succ_dvd_centralBinom (N - 1)
  calc
    _ ≤ (K !).factorization p :=
      (factorization_le_iff_dvd (factorial_ne_zero _) (factorial_ne_zero _)).mpr
        (factorial_dvd_factorial hj) p
    _ ≤ a := Nat.le_add_left _ _
    _ ≤ _ := (hp.pow_dvd_iff_le_factorization (centralBinom_ne_zero _)).mp (hd.trans hc)

private lemma cancel_product {x k : ℕ} (hk : k ≤ x)
    (hd : (2 * x).descFactorial (2 * k) ∣ centralBinom x) :
    (x !) ^ 2 ∣ (2 * (x - k)) ! := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  have he := Nat.add_choose_mul_factorial_mul_factorial x x
  rw [← two_mul, ← centralBinom, hc] at he
  have hm := factorial_mul_descFactorial (show 2 * k ≤ 2 * x by omega)
  rw [show 2 * x - 2 * k = 2 * (x - k) by omega] at hm
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (2 * x).descFactorial (2 * k) by
    exact descFactorial_pos.mpr (by omega))
  rw [hm, ← he]
  ring

end FactorialSquare727

theorem Conjectures.Erdos.P727 : (letI := Classical.propDecidable;
open scoped Nat in
∀ k ≥ 2,
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}) := by
  intro k _ hfin
  obtain ⟨b, hb⟩ := hfin.bddAbove
  obtain ⟨N, hn, hs, hr⟩ := exists_rowGood_block (b + 2 * k + 1)
  have hd := FactorialSquare727.remove_factors (j := 2 * k) hn hs hr (by omega)
  have hw := FactorialSquare727.cancel_product (by omega) hd
  have hu : N - 1 - k ≤ b := by
    apply hb
    change (Nat.factorial (N - 1 - k + k)) ^ 2 ∣ Nat.factorial (2 * (N - 1 - k))
    rwa [Nat.sub_add_cancel (by omega : k ≤ N - 1)]
  omega
