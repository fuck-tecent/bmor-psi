import Mathlib

theorem Conjectures.Goldbach.SynthB47KhintchineDuffinSchaefferCoprimeCompression : (letI := Classical.propDecidable;
∀ (psi : ℕ → ℝ) (Q M : ℕ) (c alpha : ℝ),
  (∀ q : ℕ, 0 ≤ psi q) → 2 ≤ Q → 2 ≤ M → 0 < c → 0 < alpha →
  let P : Finset ℕ := (Finset.Icc 1 Q).filter (fun p => Nat.Prime p);
  ((1 : ℝ) / 2 * Finset.sum P (fun p => (p : ℝ) * psi p) ≤ Finset.sum P (fun p => (Nat.totient p : ℝ) * psi p)) ∧
  ((∀ q ∈ Finset.Icc (M + 1) (2 * M), psi q ≤ c / ((q : ℝ) ^ 2 * (Real.log ((q : ℝ) + 2)) ^ alpha)) →
    Finset.sum (Finset.Icc (M + 1) (2 * M)) (fun q => (Nat.totient q : ℝ) * psi q) ≤ c / (Real.log ((M : ℝ) + 2)) ^ alpha)) := by
  classical
  intro psi Q M c alpha hpsi _ hM hc halpha P
  constructor
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hprime : p.Prime :=
      ((@Finset.mem_filter ℕ Nat.Prime (fun a => Classical.propDecidable (Nat.Prime a)) _ p).mp hp).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]
    have hfactor : (1 : ℝ) / 2 * (p : ℝ) ≤ (p : ℝ) - 1 := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfactor (hpsi p)
  · intro hshell
    let L : ℝ := (Real.log ((M : ℝ) + 2)) ^ alpha
    have hMR : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hM0 : (0 : ℝ) < M := by linarith
    have hlog : 0 < Real.log ((M : ℝ) + 2) := Real.log_pos (by linarith)
    have hL : 0 < L := Real.rpow_pos_of_pos hlog _
    change (∑ q ∈ Finset.Icc (M + 1) (2 * M), (q.totient : ℝ) * psi q) ≤ c / L
    have hterm (q : ℕ) (hq : q ∈ Finset.Icc (M + 1) (2 * M)) :
        (q.totient : ℝ) * psi q ≤ c / ((M : ℝ) * L) := by
      have hMq : (M : ℝ) ≤ q := by
        exact_mod_cast (show M ≤ q by have := (Finset.mem_Icc.mp hq).1; omega)
      have hq0 := hM0.trans_le hMq
      have hLq : L ≤ (Real.log ((q : ℝ) + 2)) ^ alpha :=
        Real.rpow_le_rpow hlog.le
          (Real.log_le_log (by linarith : 0 < (M : ℝ) + 2) (by linarith)) halpha.le
      have htq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
      calc (q.totient : ℝ) * psi q ≤ (q : ℝ) * psi q :=
        mul_le_mul_of_nonneg_right htq (hpsi q)
        _ ≤ (q : ℝ) * (c / ((q : ℝ) ^ 2 * ((Real.log ((q : ℝ) + 2)) ^ alpha))) :=
          mul_le_mul_of_nonneg_left (hshell q hq) hq0.le
        _ ≤ (q : ℝ) * (c / ((q : ℝ) ^ 2 * L)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left hc.le (mul_pos (sq_pos_of_pos hq0) hL)
              (mul_le_mul_of_nonneg_left hLq (sq_nonneg _))) hq0.le
        _ = c / ((q : ℝ) * L) := by
          field_simp [hq0.ne', hL.ne']
        _ ≤ c / ((M : ℝ) * L) :=
          div_le_div_of_nonneg_left hc.le (mul_pos hM0 hL)
            (mul_le_mul_of_nonneg_right hMq hL.le)
    have hcard : (Finset.Icc (M + 1) (2 * M)).card = M := by
      rw [Nat.card_Icc]
      omega
    calc (∑ q ∈ Finset.Icc (M + 1) (2 * M), (q.totient : ℝ) * psi q)
        ≤ ∑ _q ∈ Finset.Icc (M + 1) (2 * M), c / ((M : ℝ) * L) :=
          Finset.sum_le_sum hterm
      _ = c / L := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        field_simp [hM0.ne', hL.ne']
