import Mathlib

open Finset Real

private lemma gaussianTerm (s K n a t : ℝ) (hs : 1 ≤ s) (hk : 3 ≤ K)
    (hn : 2 ≤ n) (ha : a ≤ log n)
    (ht : 20*√(log K) < |t|) (hl : log n ≤ |t|+4*log K) :
    s * (a / √n * exp (-(s^2*t^2/2))) ≤ (K^(-2:ℤ)/16) * (1/n^2) := by
  have hp : 0 < K := by linarith
  have sp : 0 < s := by linarith
  have np : 0 < n := by linarith
  have hK : 1 ≤ log K := (le_log_iff_exp_le hp).mpr (by linarith [exp_one_lt_d9])
  have hq := pow_le_pow_left₀ (by positivity) ht.le 2
  rw [mul_pow, sq_sqrt (by linarith : 0 ≤ log K),sq_abs] at hq
  have hst : s^2 + t^2 - 1 ≤ s^2*t^2 := by
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ s^2-1) (by linarith : 0 ≤ t^2-1)]
  have hlog : log (s*n^3*K^2*16) ≤ s^2*t^2/2 := by
    rw [log_mul (by positivity) (by norm_num),log_mul (by positivity) (by positivity),
      log_mul sp.ne' (by positivity),log_pow,log_pow]
    push_cast
    have htl' : 24*|t| ≤ t^2+144 := by nlinarith [sq_nonneg (|t|-12),sq_abs t]
    linarith only [hl,htl',hK,hq,hst,log_le_self sp.le,log_le_self (by norm_num : (0:ℝ) ≤ 16),
      sq_nonneg (s-1)]
  have hmul : s*n^3*K^2*16 ≤ exp (s^2*t^2/2) :=
    (log_le_iff_le_exp (by positivity)).mp hlog
  have hn' : a/√n ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    exact (ha.trans (log_le_self np.le)).trans
      (le_mul_of_one_le_right np.le (by rw [le_sqrt (by norm_num) np.le]; linarith))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (exp_pos _).le) sp.le).trans
  rw [exp_neg,zpow_neg, zpow_ofNat]
  field_simp
  linarith only [hmul]

theorem Conjectures.TriangleLogSaving.T033 : (∃ C : ℝ, 0 < C ∧
  ∀ (K s L : ℝ) (Lam : ℕ → ℝ),
    3 ≤ K → 1 ≤ s → 0 ≤ L → L ≤ 4 * Real.log K →
    (∀ n : ℕ, 2 ≤ n → 0 ≤ Lam n ∧ Lam n ≤ Real.log (n : ℝ)) →
    let R : ℝ := C * Real.sqrt (Real.log K);
    ∀ S1 S2 : Finset ℕ,
      (∀ n ∈ S1, 2 ≤ n ∧ R < |Real.log (n : ℝ) - L|) →
      (∀ n ∈ S2, 2 ≤ n ∧ R < |-Real.log (n : ℝ) - L|) →
      (s / Real.sqrt (2 * Real.pi)) *
        ((∑ n ∈ S1, (Lam n / Real.sqrt (n : ℝ)) * Real.exp (-(s ^ 2 * (Real.log (n : ℝ) - L) ^ 2 / 2))) +
         (∑ n ∈ S2, (Lam n / Real.sqrt (n : ℝ)) * Real.exp (-(s ^ 2 * (Real.log (n : ℝ) + L) ^ 2 / 2))))
        ≤ K ^ (-2 : ℤ) / 2) := by

  refine ⟨20, by norm_num, ?_⟩
  intro K s L f hk hs hl hu hf R A B ha hb
  have hp : 0 < K := by linarith
  have hq (S : Finset ℕ) (t : ℕ → ℝ)
      (h : ∀ n ∈ S, 2 ≤ n ∧ R < |t n| ∧ log n ≤ |t n| + 4*log K) :
      s * (∑ n ∈ S, f n / √(n:ℝ) * exp (-(s^2*(t n)^2/2))) ≤ K^(-2:ℤ)/4 := by
    rw [mul_sum]
    have hsum : (∑ n ∈ S, 1 / (n:ℝ)^2) ≤ 4 := by
      apply (hasSum_zeta_two.summable.sum_le_tsum S (fun _ _ => by positivity)).trans
      rw [hasSum_zeta_two.tsum_eq]
      nlinarith [pi_le_four,pi_pos]
    calc
      _ ≤ ∑ n ∈ S, K^(-2:ℤ)/16 * (1/(n:ℝ)^2) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn',ht,hl'⟩ := h n hn
        exact gaussianTerm s K n _ _ hs hk (by exact_mod_cast hn') (hf n hn').2 ht hl'
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ K^(-2:ℤ)/16)]
  have h1 := hq A (fun n => log n-L) (by
    intro n hn
    exact ⟨(ha n hn).1,(ha n hn).2,by linarith [le_abs_self (log n-L)]⟩)
  have h2 := hq B (fun n => log n+L) (by
    intro n hn
    refine ⟨(hb n hn).1,?_,by linarith [le_abs_self (log n+L)]⟩
    simpa only [show -log n - L = -(log n + L) by ring,abs_neg] using (hb n hn).2)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < √(2*π)),mul_add]
  apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ K^(-2:ℤ)/2)
    (show 1 ≤ √(2*π) by rw [le_sqrt (by norm_num) (by positivity)]; linarith [pi_gt_three]))
  linarith only [h1,h2]