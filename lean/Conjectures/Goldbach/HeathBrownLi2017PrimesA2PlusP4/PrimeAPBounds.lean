import Mathlib
import Main
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.LargeSieve

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

/-- Chebyshev theta function in an arithmetic progression: sum_{p <= x, p = a mod q} log p. -/
noncomputable def thetaAP (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q),
    Real.log (p : ℝ)

/-- Prime-counting function in an arithmetic progression: #{p <= x, p = a mod q}. -/
noncomputable def primeCountAP (q a : ℕ) (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card

/-- Discrete logarithmic integral main term for Abel summation of prime counts. -/
noncomputable def liMain (N : ℕ) : ℝ :=
  if N < 2 then 0
  else (N : ℝ) / Real.log (N : ℝ) +
    ∑ n ∈ Finset.Icc 2 (N - 1), (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))

lemma liMain_ge_div_log {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) / Real.log (N : ℝ) ≤ liMain N := by
  unfold liMain
  rw [if_neg (by omega)]
  have hnn : 0 ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
      (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    apply Finset.sum_nonneg
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hlog1 : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog2 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1))
    have hsub : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hlog1 hlog2
    positivity
  linarith

/-- Difference between psi(x; q, a) and theta(x; q, a) is bounded by sqrt(x) * log(x). -/
lemma psiAP_sub_thetaAP_bounds (q a : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    0 ≤ psiAP q a x - thetaAP q a x ∧
      psiAP q a x - thetaAP q a x ≤ Real.sqrt x * Real.log x := by
  unfold psiAP thetaAP
  have hsub_set : (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q) ⊆
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  have htheta_eq : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q),
      Real.log (p : ℝ) =
      ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q),
        ArithmeticFunction.vonMangoldt p := by
    apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2.1]
  rw [htheta_eq]
  have hsdiff : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q),
        ArithmeticFunction.vonMangoldt n) -
      (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q),
        ArithmeticFunction.vonMangoldt p) =
      ∑ n ∈ ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)) \
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q)),
        ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_sdiff hsub_set]
    ring
  rw [hsdiff]
  constructor
  · exact Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · set S := ((Finset.Icc 1 ⌊x⌋₊).filter (fun n => n % q = a % q)) \
        ((Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p % q = a % q))
    set S' := (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ Nat.Prime n ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
    have hSS' : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n ≤
        ∑ n ∈ S', ArithmeticFunction.vonMangoldt n := by
      have h1 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
          ∑ n ∈ S.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
            ArithmeticFunction.vonMangoldt n := by
        symm; rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro n _
        by_cases h : ArithmeticFunction.vonMangoldt n = 0 <;> simp [h]
      rw [h1]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        simp only [S, S', Finset.mem_filter, Finset.mem_sdiff] at hn ⊢
        refine ⟨hn.1.1.1, ?_, hn.2⟩
        intro hpr
        exact hn.1.2 ⟨hn.1.1.1, hpr, hn.1.1.2⟩
      · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
    set M := Nat.sqrt ⌊x⌋₊
    have hmap : ∀ n ∈ S', n.minFac ∈ Finset.Icc 2 M := by
      intro n hn
      simp only [S', Finset.mem_filter, Finset.mem_Icc] at hn
      have hpp : IsPrimePow n := by
        by_contra hnot
        exact hn.2.2 (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot])
      rcases hpp with ⟨p, k, hp_nat, hk_pos, hpk⟩
      have hp : Nat.Prime p := Nat.prime_iff.mpr hp_nat
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hn.2.1 (hpk ▸ hp)
      have hmf : n.minFac = p := by
        have hne1 : n ≠ 1 := by
          have : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk_pos.ne' p)
          omega
        have hpr_mf : Nat.Prime n.minFac := Nat.minFac_prime hne1
        have hdvd_pow : n.minFac ∣ p ^ k := by rw [hpk]; exact Nat.minFac_dvd n
        have hdvd_p : n.minFac ∣ p := hpr_mf.dvd_of_dvd_pow hdvd_pow
        exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hpr_mf.ne_one
      rw [hmf, Finset.mem_Icc]
      refine ⟨hp.two_le, ?_⟩
      rw [Nat.le_sqrt]
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ = n := hpk
        _ ≤ ⌊x⌋₊ := hn.1.2
    have hfiber : ∑ n ∈ S', ArithmeticFunction.vonMangoldt n =
        ∑ p ∈ Finset.Icc 2 M,
          ∑ n ∈ S'.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_fiberwise_of_maps_to hmap]
    have hper_p : ∀ p ∈ Finset.Icc 2 M,
        ∑ n ∈ S'.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n ≤ Real.log x := by
      intro p hp
      simp only [Finset.mem_Icc] at hp
      set F := S'.filter (fun n => n.minFac = p)
      by_cases hF : F.Nonempty
      · have hconst : ∀ n ∈ F, ArithmeticFunction.vonMangoldt n = Real.log (p : ℝ) := by
          intro n hn
          simp only [F, S', Finset.mem_filter] at hn
          rw [ArithmeticFunction.vonMangoldt_apply, if_pos, hn.2]
          by_contra hnot
          exact hn.1.2.2 (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot])
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hp_gt1 : 1 < p := by omega
        have hF_inj : ∀ n ∈ F, ∃ k : ℕ, 2 ≤ k ∧ p ^ k = n := by
          intro n hn
          simp only [F, S', Finset.mem_filter] at hn
          have hpp : IsPrimePow n := by
            by_contra hnot
            exact hn.1.2.2 (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg hnot])
          rcases hpp with ⟨q', k, hq'_nat, hk_pos, hqk⟩
          have hq' : Nat.Prime q' := Nat.prime_iff.mpr hq'_nat
          have hmf : n.minFac = q' := by
            have hne1 : n ≠ 1 := by
              have : 2 ≤ q' ^ k := le_trans hq'.two_le (Nat.le_self_pow hk_pos.ne' q')
              omega
            have hpr_mf : Nat.Prime n.minFac := Nat.minFac_prime hne1
            have hdvd_pow : n.minFac ∣ q' ^ k := by rw [hqk]; exact Nat.minFac_dvd n
            have hdvd_q' : n.minFac ∣ q' := hpr_mf.dvd_of_dvd_pow hdvd_pow
            exact (hq'.eq_one_or_self_of_dvd _ hdvd_q').resolve_left hpr_mf.ne_one
          have hqp : q' = p := hmf.symm.trans hn.2
          subst hqp
          have hk2 : 2 ≤ k := by
            by_contra hlt
            have hk1 : k = 1 := by omega
            rw [hk1, pow_one] at hqk
            exact hn.1.2.1 (hqk ▸ hq')
          exact ⟨k, hk2, hqk⟩
        have hK_le : ∀ n ∈ F, n ≤ ⌊x⌋₊ := by
          intro n hn
          simp only [F, S', Finset.mem_filter, Finset.mem_Icc] at hn
          exact hn.1.1.2
        have hcard_le : p ^ (F.card + 1) ≤ ⌊x⌋₊ := by
          set K := Nat.log p ⌊x⌋₊
          have hsubK : F ⊆ (Finset.Icc 2 K).image (fun k => p ^ k) := by
            intro n hn
            rcases hF_inj n hn with ⟨k, hk2, rfl⟩
            refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
            simp only [Finset.mem_Icc]
            refine ⟨hk2, Nat.le_log_of_pow_le hp_gt1 (hK_le (p ^ k) hn)⟩
          have hcardK : F.card ≤ K - 1 := by
            calc F.card ≤ ((Finset.Icc 2 K).image (fun k => p ^ k)).card := Finset.card_le_card hsubK
              _ ≤ (Finset.Icc 2 K).card := Finset.card_image_le
              _ = K + 1 - 2 := Nat.card_Icc 2 K
              _ ≤ K - 1 := by omega
          have hposF : 0 < F.card := Finset.card_pos.mpr hF
          have h1 : F.card + 1 ≤ K := by omega
          calc p ^ (F.card + 1) ≤ p ^ K := Nat.pow_le_pow_right (by omega) h1
            _ ≤ ⌊x⌋₊ := Nat.pow_log_le_self p (by
                intro h0; rcases hF with ⟨n, hn⟩
                have := hK_le n hn
                simp only [F, S', Finset.mem_filter, Finset.mem_Icc] at hn
                omega)
        have hpow_le_x : ((p : ℝ) ^ (F.card + 1)) ≤ x := by
          calc ((p : ℝ) ^ (F.card + 1)) = ((p ^ (F.card + 1) : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hcard_le
            _ ≤ x := Nat.floor_le (by linarith)
        have hlog_pow : ((F.card + 1 : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log x := by
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) hpow_le_x
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
        push_cast at hlog_pow
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
        exact Real.log_nonneg hx
    have hM_le : (M : ℝ) ≤ Real.sqrt x := by
      have hMsq : (M : ℝ) ^ 2 ≤ x := by
        have h1 : M * M ≤ ⌊x⌋₊ := Nat.sqrt_le ⌊x⌋₊
        have h2 : (M : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
          have : (M * M : ℕ) ≤ ⌊x⌋₊ := h1
          have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
          rw [← hcast]; exact_mod_cast this
        exact h2.trans (Nat.floor_le (by linarith))
      exact Real.le_sqrt_of_sq_le hMsq
    calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ S', ArithmeticFunction.vonMangoldt n := hSS'
      _ = ∑ p ∈ Finset.Icc 2 M,
            ∑ n ∈ S'.filter (fun n => n.minFac = p), ArithmeticFunction.vonMangoldt n := hfiber
      _ ≤ ∑ _p ∈ Finset.Icc 2 M, Real.log x := Finset.sum_le_sum hper_p
      _ = ((Finset.Icc 2 M).card : ℝ) * Real.log x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * Real.log x := by
            apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg hx)
            have : (Finset.Icc 2 M).card ≤ M := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
      _ ≤ Real.sqrt x * Real.log x := mul_le_mul_of_nonneg_right hM_le (Real.log_nonneg hx)

/-- Uniform GRH bound for theta(x; q, a). -/
theorem thetaAP_grh_bound :
    ∃ C_th : ℝ, 0 < C_th ∧ ∀ (q a : ℕ), 1 ≤ q → Nat.Coprime a q → ∀ x : ℝ, 1 ≤ x →
      |thetaAP q a x - x / (Nat.totient q : ℝ)| ≤
        C_th * (Real.log (q : ℝ) + 1) * x ^ ((25 : ℝ) / 32) := by
  obtain ⟨C_ap, hCap_pos, hpsi⟩ := psiAP_grh_bound LFunction_eq_zero_re
  refine ⟨C_ap + 4, by positivity, fun q a hq ha x hx => ?_⟩
  have h1 := hpsi q a hq ha x hx
  have h2 := psiAP_sub_thetaAP_bounds q a x hx
  have hlog_le : Real.log x ≤ 4 * x ^ ((9 : ℝ) / 32) := by
    have hxpos : 0 < x := by linarith
    have hpow := Real.log_le_rpow_div (ε := (9 : ℝ) / 32) hxpos.le (by norm_num)
    have hdiv : x ^ ((9 : ℝ) / 32) / ((9 : ℝ) / 32) ≤ 4 * x ^ ((9 : ℝ) / 32) := by
      have hnn : 0 ≤ x ^ ((9 : ℝ) / 32) := Real.rpow_nonneg hxpos.le _
      linarith
    exact hpow.trans hdiv
  have hsqrt_log : Real.sqrt x * Real.log x ≤ 4 * x ^ ((25 : ℝ) / 32) := by
    have hxpos : 0 < x := by linarith
    rw [Real.sqrt_eq_rpow]
    calc x ^ ((1 : ℝ) / 2) * Real.log x
        ≤ x ^ ((1 : ℝ) / 2) * (4 * x ^ ((9 : ℝ) / 32)) :=
          mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hxpos.le _)
      _ = 4 * (x ^ ((1 : ℝ) / 2) * x ^ ((9 : ℝ) / 32)) := by ring
      _ = 4 * x ^ ((1 : ℝ) / 2 + (9 : ℝ) / 32) := by rw [← Real.rpow_add hxpos]
      _ = 4 * x ^ ((25 : ℝ) / 32) := by norm_num
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hdiff : |thetaAP q a x - x / (Nat.totient q : ℝ)| ≤
      |psiAP q a x - x / (Nat.totient q : ℝ)| + |psiAP q a x - thetaAP q a x| := by
    have heq : thetaAP q a x - x / (Nat.totient q : ℝ) =
        (psiAP q a x - x / (Nat.totient q : ℝ)) - (psiAP q a x - thetaAP q a x) := by ring
    rw [heq]
    exact abs_sub _ _
  have habs2 : |psiAP q a x - thetaAP q a x| ≤ 4 * x ^ ((25 : ℝ) / 32) := by
    rw [abs_of_nonneg h2.1]
    exact h2.2.trans hsqrt_log
  have hxp_nn : 0 ≤ x ^ ((25 : ℝ) / 32) := Real.rpow_nonneg (by linarith) _
  nlinarith

/-- Abel summation identity relating primeCountAP and thetaAP at integer N >= 2. -/
lemma primeCountAP_eq_abel (q a N : ℕ) (hN : 2 ≤ N) :
    (primeCountAP q a (N : ℝ) : ℝ) =
      thetaAP q a (N : ℝ) / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          thetaAP q a (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hstep : ∀ k : ℕ, 2 ≤ k →
      (primeCountAP q a (k : ℝ) : ℝ) - (primeCountAP q a ((k - 1 : ℕ) : ℝ) : ℝ) =
        (thetaAP q a (k : ℝ) - thetaAP q a ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    intro k hk
    unfold primeCountAP thetaAP
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hk_not : k ∉ Finset.Icc 1 (k - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.filter_insert]
    have hlogk_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    by_cases hcond : Nat.Prime k ∧ k % q = a % q
    · rw [if_pos hcond]
      have hk_not_f : k ∉ (Finset.Icc 1 (k - 1)).filter (fun p => Nat.Prime p ∧ p % q = a % q) := by
        intro hm; exact hk_not (Finset.mem_filter.mp hm).1
      rw [Finset.card_insert_of_notMem hk_not_f, Finset.sum_insert hk_not_f]
      push_cast
      field_simp
      ring
    · rw [if_neg hcond]
      simp
  have hbase1 : primeCountAP q a (1 : ℝ) = 0 := by
    unfold primeCountAP
    rw [Nat.floor_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp
    simp only [Finset.mem_Icc] at hp
    have : p = 1 := by omega
    subst this
    intro h; exact Nat.not_prime_one h.1
  have hth1 : thetaAP q a (1 : ℝ) = 0 := by
    unfold thetaAP
    rw [Nat.floor_one]
    apply Finset.sum_eq_zero
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have : p = 1 := by omega
    subst this
    exact absurd hp.2.1 Nat.not_prime_one
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 1
    · subst hm
      have h2 := hstep 2 (by omega)
      simp only [show (2 - 1 : ℕ) = 1 from rfl, Nat.cast_one, hbase1, hth1, Nat.cast_zero,
        sub_zero] at h2
      have hemp : Finset.Icc 2 (1 + 1 - 1) = ∅ := by ext x; simp
      rw [hemp, Finset.sum_empty, add_zero]
      exact h2
    · have hm2 : 2 ≤ m := by omega
      have hprev := ih hm2
      have hcur := hstep (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hcur
      have hIcc : Finset.Icc 2 m = insert m (Finset.Icc 2 (m - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm_not : m ∉ Finset.Icc 2 (m - 1) := by simp only [Finset.mem_Icc]; omega
      rw [Nat.add_sub_cancel, hIcc, Finset.sum_insert hm_not]
      have h1 : (primeCountAP q a ((m + 1 : ℕ) : ℝ) : ℝ) =
          (primeCountAP q a (m : ℝ) : ℝ) +
            (thetaAP q a ((m + 1 : ℕ) : ℝ) - thetaAP q a (m : ℝ)) / Real.log ((m + 1 : ℕ) : ℝ) := by
        linarith
      rw [h1, hprev]
      ring

/-- Uniform GRH bound for primeCountAP(N; q, a) against liMain(N) / phi(q). -/
theorem primeCountAP_grh_bound :
    ∃ C_pi : ℝ, 0 < C_pi ∧ ∀ (q a N : ℕ), 1 ≤ q → Nat.Coprime a q → 2 ≤ N →
      |(primeCountAP q a (N : ℝ) : ℝ) - liMain N / (Nat.totient q : ℝ)| ≤
        C_pi * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by
  obtain ⟨C_th, hCth_pos, hth⟩ := thetaAP_grh_bound
  refine ⟨4 * C_th, by positivity, fun q a N hq ha hN => ?_⟩
  rw [primeCountAP_eq_abel q a N hN]
  unfold liMain
  rw [if_neg (by omega : ¬ N < 2)]
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) :=
    by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogN_ge : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) :=
    hlog2_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hdiff_eq : (thetaAP q a (N : ℝ) / Real.log (N : ℝ) +
      ∑ n ∈ Finset.Icc 2 (N - 1),
        thetaAP q a (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
      ((N : ℝ) / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) / (Nat.totient q : ℝ) =
      (thetaAP q a (N : ℝ) - (N : ℝ) / (Nat.totient q : ℝ)) / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    rw [add_div, Finset.sum_div]
    have hterm : ∑ n ∈ Finset.Icc 2 (N - 1),
        (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.Icc 2 (N - 1),
          thetaAP q a (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) -
        (∑ n ∈ Finset.Icc 2 (N - 1),
          (n : ℝ) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) / (Nat.totient q : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro n _; ring
    rw [hterm]
    ring
  rw [hdiff_eq]
  have h1 : |(thetaAP q a (N : ℝ) - (N : ℝ) / (Nat.totient q : ℝ)) / Real.log (N : ℝ)| ≤
      2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by
    rw [abs_div, abs_of_pos hlogN_pos]
    have hb := hth q a hq ha (N : ℝ) (by exact_mod_cast (by omega : 1 ≤ N))
    calc |thetaAP q a (N : ℝ) - (N : ℝ) / (Nat.totient q : ℝ)| / Real.log (N : ℝ)
        ≤ (C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32)) / ((1 : ℝ) / 2) := by
          apply div_le_div₀ (by
            have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
            positivity) hb (by norm_num) hlogN_ge
      _ = 2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by ring
  have h2 : |∑ n ∈ Finset.Icc 2 (N - 1),
      (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by
    have htele : ∑ n ∈ Finset.Icc 2 (N - 1),
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤ 2 := by
      have htel_eq : ∀ M : ℕ, 2 ≤ M →
          ∑ n ∈ Finset.Icc 2 (M - 1),
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) =
            1 / Real.log 2 - 1 / Real.log (M : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ihk =>
          by_cases hk : k = 1
          · subst hk
            have hemp : Finset.Icc 2 (1 + 1 - 1) = ∅ := by ext x; simp
            rw [hemp, Finset.sum_empty]
            norm_num
          · have hk2 : 2 ≤ k := by omega
            have hI : Finset.Icc 2 k = insert k (Finset.Icc 2 (k - 1)) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            have hnot : k ∉ Finset.Icc 2 (k - 1) := by simp only [Finset.mem_Icc]; omega
            rw [Nat.add_sub_cancel, hI, Finset.sum_insert hnot, ihk hk2]
            ring
      rw [htel_eq N hN]
      have hinv2 : 1 / Real.log 2 ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hinvN : 0 ≤ 1 / Real.log (N : ℝ) := by positivity
      linarith
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    calc |∑ n ∈ Finset.Icc 2 (N - 1),
          (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
        ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            |(thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 2 (N - 1),
            (C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32)) *
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
            apply Finset.sum_le_sum
            intro n hn
            simp only [Finset.mem_Icc] at hn
            have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hsub_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
              rw [sub_nonneg]
              exact one_div_le_one_div_of_le hlogn
                (Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 1)))
            rw [abs_mul, abs_of_nonneg hsub_nn]
            apply mul_le_mul_of_nonneg_right _ hsub_nn
            have hbn := hth q a hq ha (n : ℝ) (by exact_mod_cast (by omega : 1 ≤ n))
            have hpow_le : (n : ℝ) ^ ((25 : ℝ) / 32) ≤ (N : ℝ) ^ ((25 : ℝ) / 32) :=
              Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : n ≤ N)) (by norm_num)
            exact hbn.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      _ = (C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32)) *
            ∑ n ∈ Finset.Icc 2 (N - 1),
              (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32)) * 2 :=
            mul_le_mul_of_nonneg_left htele (by positivity)
      _ = 2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by ring
  calc |(thetaAP q a (N : ℝ) - (N : ℝ) / (Nat.totient q : ℝ)) / Real.log (N : ℝ) +
        ∑ n ∈ Finset.Icc 2 (N - 1),
          (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
      ≤ |(thetaAP q a (N : ℝ) - (N : ℝ) / (Nat.totient q : ℝ)) / Real.log (N : ℝ)| +
        |∑ n ∈ Finset.Icc 2 (N - 1),
          (thetaAP q a (n : ℝ) - (n : ℝ) / (Nat.totient q : ℝ)) *
            (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| := abs_add_le _ _
    _ ≤ 2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) +
        2 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := add_le_add h1 h2
    _ = 4 * C_th * (Real.log (q : ℝ) + 1) * (N : ℝ) ^ ((25 : ℝ) / 32) := by ring

/-- GRH bound for prime character sums over (P1, P2] for any non-principal character mod q. -/
theorem prime_char_sum_grh_bound :
    ∃ C_ch : ℝ, 0 < C_ch ∧ ∀ (q : ℕ), 1 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (P₁ P₂ : ℕ), 1 ≤ P₁ → P₁ ≤ P₂ →
        ‖∑ p ∈ (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime, χ (p : ZMod q)‖ ≤
          C_ch * (q : ℝ) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by
  obtain ⟨C_pi, hCpi_pos, hpi⟩ := primeCountAP_grh_bound
  refine ⟨2 * C_pi + 2, by positivity, fun q hq χ hχ P₁ P₂ hP₁ hP₁₂ => ?_⟩
  have hq_pos : 0 < q := by omega
  have : NeZero q := ⟨hq_pos.ne'⟩
  by_cases hP₂ : P₂ < 2
  · have hemp : (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, norm_zero]
    have : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
    positivity
  have hP₂_ge2 : 2 ≤ P₂ := by omega
  set S_P := (Finset.Icc (P₁ + 1) P₂).filter Nat.Prime
  set R_q := (Finset.range q).filter (fun a => Nat.Coprime a q)
  have hsum_split : ∑ p ∈ S_P, χ (p : ZMod q) =
      ∑ a ∈ R_q, χ (a : ZMod q) *
        (((S_P.filter (fun p => p % q = a % q)).card : ℝ) : ℂ) := by
    have hcop_only : ∑ p ∈ S_P, χ (p : ZMod q) =
        ∑ p ∈ S_P.filter (fun p => Nat.Coprime p q), χ (p : ZMod q) := by
      symm; rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p _
      by_cases hcp : Nat.Coprime p q
      · rw [if_pos hcp]
      · rw [if_neg hcp]
        have hnu : ¬ IsUnit (p : ZMod q) := fun hu => hcp ((ZMod.isUnit_iff_coprime p q).mp hu)
        exact (MulChar.map_nonunit χ hnu).symm
    rw [hcop_only]
    have hmap2 : ∀ p ∈ S_P.filter (fun p => Nat.Coprime p q), p % q ∈ R_q := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp only [R_q, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt p hq_pos, ?_⟩
      rw [Nat.Coprime, ← Nat.gcd_rec]
      exact hp.2.symm
    rw [← Finset.sum_fiberwise_of_maps_to hmap2]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [R_q, Finset.mem_filter, Finset.mem_range] at ha
    have hfilt_eq : (S_P.filter (fun p => Nat.Coprime p q)).filter (fun p => p % q = a) =
        S_P.filter (fun p => p % q = a % q) := by
      ext p
      simp only [Finset.mem_filter]
      rw [Nat.mod_eq_of_lt ha.1]
      constructor
      · rintro ⟨⟨hp, _⟩, hmod⟩; exact ⟨hp, hmod⟩
      · rintro ⟨hp, hmod⟩
        refine ⟨⟨hp, ?_⟩, hmod⟩
        rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod]
        exact ha.2
    rw [hfilt_eq]
    have hconst : ∀ p ∈ S_P.filter (fun p => p % q = a % q), χ (p : ZMod q) = χ (a : ZMod q) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      congr 1
      rw [ZMod.natCast_eq_natCast_iff]
      exact hp.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    norm_cast
  have hsum_zero : ∑ a ∈ R_q, χ (a : ZMod q) = 0 := by
    have hfull : ∑ x : ZMod q, χ x = 0 := MulChar.sum_eq_zero_of_ne_one hχ
    rw [← hfull]
    have hbij : ∑ a ∈ R_q, χ (a : ZMod q) = ∑ x ∈ (Finset.univ : Finset (ZMod q)).filter IsUnit, χ x := by
      refine Finset.sum_bij (fun a _ => (a : ZMod q)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [R_q, Finset.mem_filter, Finset.mem_range] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ZMod.isUnit_iff_coprime a q).mpr ha.2
      · intro a₁ ha₁ a₂ ha₂ h
        simp only [R_q, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
        have hval := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt ha₁.1, ZMod.val_natCast_of_lt ha₂.1] at hval
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
        simp only [R_q, Finset.mem_filter, Finset.mem_range]
        refine ⟨ZMod.val_lt x, ?_⟩
        exact (ZMod.isUnit_iff_coprime x.val q).mp (by rwa [ZMod.natCast_zmod_val])
      · intro _ _; rfl
    rw [hbij]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases hu : IsUnit x
    · rw [if_pos hu]
    · rw [if_neg hu, MulChar.map_nonunit χ hu]
  set M_diff : ℝ := (liMain P₂ - liMain P₁) / (Nat.totient q : ℝ)
  have hsub_main : ∑ p ∈ S_P, χ (p : ZMod q) =
      ∑ a ∈ R_q, χ (a : ZMod q) *
        ((((S_P.filter (fun p => p % q = a % q)).card : ℝ) - M_diff : ℝ) : ℂ) := by
    rw [hsum_split]
    have h0 : ∑ a ∈ R_q, χ (a : ZMod q) * (M_diff : ℂ) = 0 := by
      rw [← Finset.sum_mul, hsum_zero, zero_mul]
    rw [← sub_zero (∑ a ∈ R_q, _), ← h0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    push_cast; ring
  have hcard_diff : ∀ a ∈ R_q,
      |((S_P.filter (fun p => p % q = a % q)).card : ℝ) - M_diff| ≤
        (2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by
    intro a ha
    simp only [R_q, Finset.mem_filter, Finset.mem_range] at ha
    have hsplit_card : (S_P.filter (fun p => p % q = a % q)).card +
        primeCountAP q a (P₁ : ℝ) = primeCountAP q a (P₂ : ℝ) := by
      unfold primeCountAP
      rw [Nat.floor_natCast, Nat.floor_natCast]
      have hdisj : Disjoint (S_P.filter (fun p => p % q = a % q))
          ((Finset.Icc 1 P₁).filter (fun p => Nat.Prime p ∧ p % q = a % q)) := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [S_P, Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
        omega
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext p
      simp only [S_P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨⟨_, _⟩, hpr⟩, hmod⟩ | ⟨⟨_, _⟩, hpr, hmod⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr, hmod⟩
      · rintro ⟨⟨_, _⟩, hpr, hmod⟩
        by_cases hle : p ≤ P₁
        · right; exact ⟨⟨by omega, hle⟩, hpr, hmod⟩
        · left; exact ⟨⟨⟨by omega, by omega⟩, hpr⟩, hmod⟩
    have hcard_eq : ((S_P.filter (fun p => p % q = a % q)).card : ℝ) =
        (primeCountAP q a (P₂ : ℝ) : ℝ) - (primeCountAP q a (P₁ : ℝ) : ℝ) := by
      have : ((S_P.filter (fun p => p % q = a % q)).card : ℝ) + (primeCountAP q a (P₁ : ℝ) : ℝ) =
          (primeCountAP q a (P₂ : ℝ) : ℝ) := by exact_mod_cast hsplit_card
      linarith
    rw [hcard_eq]
    have h2 := hpi q a P₂ hq ha.2 hP₂_ge2
    by_cases hP₁_ge2 : 2 ≤ P₁
    · have h1 := hpi q a P₁ hq ha.2 hP₁_ge2
      have hpow1 : (P₁ : ℝ) ^ ((25 : ℝ) / 32) ≤ (P₂ : ℝ) ^ ((25 : ℝ) / 32) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hP₁₂) (by norm_num)
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      have hrew : (primeCountAP q a (P₂ : ℝ) : ℝ) - (primeCountAP q a (P₁ : ℝ) : ℝ) - M_diff =
          ((primeCountAP q a (P₂ : ℝ) : ℝ) - liMain P₂ / (Nat.totient q : ℝ)) -
            ((primeCountAP q a (P₁ : ℝ) : ℝ) - liMain P₁ / (Nat.totient q : ℝ)) := by
        dsimp only [M_diff]; ring
      rw [hrew]
      have h1' : |(primeCountAP q a (P₁ : ℝ) : ℝ) - liMain P₁ / (Nat.totient q : ℝ)| ≤
          C_pi * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) :=
        h1.trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
      have htri := abs_sub ((primeCountAP q a (P₂ : ℝ) : ℝ) - liMain P₂ / (Nat.totient q : ℝ))
        ((primeCountAP q a (P₁ : ℝ) : ℝ) - liMain P₁ / (Nat.totient q : ℝ))
      have hP₂_nn : 0 ≤ (P₂ : ℝ) ^ ((25 : ℝ) / 32) := Real.rpow_nonneg (by positivity) _
      nlinarith
    · have hP₁_eq : P₁ = 1 := by omega
      subst hP₁_eq
      have hli1 : liMain 1 = 0 := by unfold liMain; simp
      have hpc1 : primeCountAP q a (1 : ℝ) = 0 := by
        unfold primeCountAP; rw [Nat.floor_one, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp; simp only [Finset.mem_Icc] at hp
        have : p = 1 := by omega
        subst this; intro h; exact Nat.not_prime_one h.1
      have hrew : (primeCountAP q a (P₂ : ℝ) : ℝ) - (primeCountAP q a (1 : ℝ) : ℝ) - M_diff =
          (primeCountAP q a (P₂ : ℝ) : ℝ) - liMain P₂ / (Nat.totient q : ℝ) := by
        dsimp only [M_diff]; rw [hli1, hpc1]; simp
      rw [Nat.cast_one, hrew]
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
      have hP₂_nn : 0 ≤ (P₂ : ℝ) ^ ((25 : ℝ) / 32) := Real.rpow_nonneg (by positivity) _
      have hprod_nn : 0 ≤ (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by positivity
      calc |(primeCountAP q a (P₂ : ℝ) : ℝ) - liMain P₂ / (Nat.totient q : ℝ)|
          ≤ C_pi * ((Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) := by linarith
        _ ≤ (2 * C_pi + 2) * ((Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) :=
            mul_le_mul_of_nonneg_right (by linarith) hprod_nn
        _ = (2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by ring
  rw [hsub_main]
  have hnorm_chi : ∀ a ∈ R_q, ‖χ (a : ZMod q)‖ ≤ 1 := by
    intro a ha
    simp only [R_q, Finset.mem_filter, Finset.mem_range] at ha
    have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha.2
    rcases hu with ⟨u, hu⟩
    have hpow : (χ (u : ZMod q)) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnp : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hpos_card : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    by_contra hgt
    push_neg at hgt
    rw [← hu] at hgt
    have : 1 ^ Fintype.card (ZMod q)ˣ < ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ :=
      pow_lt_pow_left₀ hgt (by norm_num) hpos_card.ne'
    rw [one_pow] at this; linarith
  have hcard_R : (R_q.card : ℝ) ≤ (q : ℝ) := by
    have : R_q.card ≤ q := (Finset.card_filter_le _ _).trans (by rw [Finset.card_range])
    exact_mod_cast this
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  calc ‖∑ a ∈ R_q, χ (a : ZMod q) *
        ((((S_P.filter (fun p => p % q = a % q)).card : ℝ) - M_diff : ℝ) : ℂ)‖
      ≤ ∑ a ∈ R_q, ‖χ (a : ZMod q) *
          ((((S_P.filter (fun p => p % q = a % q)).card : ℝ) - M_diff : ℝ) : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a ∈ R_q, (2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by
        apply Finset.sum_le_sum; intro a ha
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖χ (a : ZMod q)‖ * |((S_P.filter (fun p => p % q = a % q)).card : ℝ) - M_diff|
            ≤ 1 * ((2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) :=
              mul_le_mul (hnorm_chi a ha) (hcard_diff a ha) (abs_nonneg _) (by norm_num)
          _ = (2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := one_mul _
    _ = (R_q.card : ℝ) * ((2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q : ℝ) * ((2 * C_pi + 2) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_right hcard_R (by positivity)
    _ = (2 * C_pi + 2) * (q : ℝ) * (Real.log (q : ℝ) + 1) * (P₂ : ℝ) ^ ((25 : ℝ) / 32) := by ring

/-- Supermultiplicativity of Euler's totient: phi(a) * phi(b) <= phi(a * b). -/
lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
  suffices hR : ((Nat.totient a * Nat.totient b : ℕ) : ℝ) ≤ (Nat.totient (a * b) : ℝ) by
    exact_mod_cast hR
  have hqa : (Nat.totient a : ℝ) = (a : ℝ) * ∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors a)
  have hqb : (Nat.totient b : ℝ) = (b : ℝ) * ∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors b)
  have hqab : (Nat.totient (a * b) : ℝ) = ((a * b : ℕ) : ℝ) * ∏ p ∈ (a * b).primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors (a * b))
  rw [Nat.cast_mul, hqa, hqb, hqab, Nat.cast_mul]
  have hsub : (a * b).primeFactors = a.primeFactors ∪ b.primeFactors :=
    Nat.primeFactors_mul ha hb
  rw [hsub]
  have hfactor : (∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)) *
      (∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹)) =
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℝ)⁻¹)) *
        (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℝ)⁻¹)) :=
    (Finset.prod_union_inter).symm
  have hinter_le : (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
    have hgen : ∀ (S : Finset ℕ), (∀ p ∈ S, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1) →
        (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | @insert x T hx ih =>
        rw [Finset.prod_insert hx]
        have hx1 := hS x (Finset.mem_insert_self x T)
        have hT := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
        have hTnn : 0 ≤ ∏ p ∈ T, (1 - (p : ℝ)⁻¹) :=
          Finset.prod_nonneg (fun p hp => (hS p (Finset.mem_insert_of_mem hp)).1)
        nlinarith
    apply hgen
    intro p hp
    have hpr : Nat.Prime p := (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
    have hpinv : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
    exact ⟨by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hp1, by linarith⟩
  have hunion_nn : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℝ)⁻¹) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpr : Nat.Prime p := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (Nat.mem_primeFactors.mp h).1
      · exact (Nat.mem_primeFactors.mp h).1
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_lt.le
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ hp1
  have hab_nn : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by positivity
  calc (a : ℝ) * (∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)) *
        ((b : ℝ) * (∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹)))
      = ((a : ℝ) * (b : ℝ)) * ((∏ p ∈ a.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ b.primeFactors, (1 - (p : ℝ)⁻¹))) := by ring
    _ = ((a : ℝ) * (b : ℝ)) * ((∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℝ)⁻¹)) *
          (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℝ)⁻¹))) := by rw [hfactor]
    _ ≤ ((a : ℝ) * (b : ℝ)) * ((∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℝ)⁻¹)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinter_le hunion_nn) hab_nn
    _ = (a : ℝ) * (b : ℝ) * ∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℝ)⁻¹) := by ring

/-- Harmonic sum bound: sum_{m=1}^N 1/m <= log N + 1. -/
private lemma harmonic_sum_le_log_add_one_aux (N : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hI : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
      rw [hI, Finset.sum_insert hnot]
      have hprev := ih hk1
      have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
        rw [← Real.log_div hk1pos.ne' hkpos.ne']
        have h1 : 1 - ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1pos hkpos)
          rwa [inv_div] at h
        have h2 : 1 - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 / ((k + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

/-- Sum of reciprocal Euler totient: sum_{d=1}^N 1/phi(d) <= 4 * (log N + 1). -/
lemma sum_inv_totient_le (N : ℕ) (hN : 1 ≤ N) :
    (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)) ≤ 4 * (Real.log (N : ℝ) + 1) := by
  have hper_d : ∀ d ∈ Finset.Icc 1 N,
      (1 : ℝ) / (Nat.totient d : ℝ) ≤
        (1 / (d : ℝ)) * ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / (k : ℝ)) := by
    intro d hd
    simp only [Finset.mem_Icc] at hd
    have hd_pos : 0 < d := by omega
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hd_pos)
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hprod_eq : (d : ℝ) / (Nat.totient d : ℝ) =
        ∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
      have hq := Nat.totient_eq_mul_prod_factors d
      have hr : (Nat.totient d : ℝ) = (d : ℝ) * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
        simpa using congrArg (Rat.cast : ℚ → ℝ) hq
      rw [hr]
      have hprod_pos : 0 < ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := by
        apply Finset.prod_pos; intro p hp
        have hpr := (Nat.mem_primeFactors.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      rw [div_mul_eq_div_div, div_self hd_posR.ne', one_div, ← Finset.prod_inv_distrib]
      apply Finset.prod_congr rfl; intro p hp
      have hpr := (Nat.mem_primeFactors.mp hp).1
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hpm1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        linarith
      field_simp
    have hprod_le : (∏ p ∈ d.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) ≤
        ∏ p ∈ d.primeFactors, (1 + 2 / (p : ℝ)) := by
      have hgen : ∀ (S : Finset ℕ),
          (∀ p ∈ S, 0 ≤ (p : ℝ) / ((p : ℝ) - 1) ∧ (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ)) →
          (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))) ≤ ∏ p ∈ S, (1 + 2 / (p : ℝ)) := by
        intro S hS
        induction S using Finset.induction_on with
        | empty => simp
        | @insert x T hx ih =>
          rw [Finset.prod_insert hx, Finset.prod_insert hx]
          have hx1 := hS x (Finset.mem_insert_self x T)
          have hT := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
          have hTnn : 0 ≤ ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1)) :=
            Finset.prod_nonneg (fun p hp => (hS p (Finset.mem_insert_of_mem hp)).1)
          exact mul_le_mul hx1.2 hT hTnn (le_trans hx1.1 hx1.2)
      apply hgen
      intro p hp
      have hpr := (Nat.mem_primeFactors.mp hp).1
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hpm1]
      have h1 : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by field_simp; ring
      have h2 : 2 / (p : ℝ) ≤ 1 := by rw [div_le_one hp_pos]; linarith
      linarith
    have hexpand : (∏ p ∈ d.primeFactors, (1 + 2 / (p : ℝ))) =
        ∑ S ∈ d.primeFactors.powerset, ∏ p ∈ S, (2 / (p : ℝ)) :=
      Finset.prod_one_add d.primeFactors
    have hpow_le : (∑ S ∈ d.primeFactors.powerset, ∏ p ∈ S, (2 / (p : ℝ))) ≤
        ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / (k : ℝ)) := by
      set f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
      have hf_mem : ∀ S ∈ d.primeFactors.powerset, f S ∈ d.divisors := by
        intro S hS
        rw [Finset.mem_powerset] at hS
        rw [Nat.mem_divisors]
        refine ⟨?_, hd_pos.ne'⟩
        have hprod_dvd : (∏ p ∈ S, p) ∣ ∏ p ∈ d.primeFactors, p :=
          Finset.prod_dvd_prod_of_subset S d.primeFactors id hS
        exact hprod_dvd.trans (Nat.prod_primeFactors_dvd d)
      have hprime_dvd_prod : ∀ (p : ℕ) (S : Finset ℕ), Nat.Prime p →
          p ∣ (∏ q ∈ S, q) → ∃ q ∈ S, p ∣ q := by
        intro p S hp
        induction S using Finset.induction_on with
        | empty =>
          intro h; simp at h; exact absurd h hp.ne_one
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha]
          intro h
          rcases hp.dvd_mul.mp h with h1 | h2
          · exact ⟨a, Finset.mem_insert_self a T, h1⟩
          · rcases ih h2 with ⟨q, hq, hpq⟩
            exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩
      have hf_inj : Set.InjOn f (d.primeFactors.powerset : Set (Finset ℕ)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        rw [Finset.mem_coe, Finset.mem_powerset] at hS₁ hS₂
        have hpr1 : ∀ p ∈ S₁, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS₁ hp)).1
        have hpr2 : ∀ p ∈ S₂, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS₂ hp)).1
        ext p
        constructor
        · intro hp
          have hdvd : p ∣ ∏ q ∈ S₂, q := by
            change p ∣ f S₂; rw [← heq]; exact Finset.dvd_prod_of_mem id hp
          rcases hprime_dvd_prod p S₂ (hpr1 p hp) hdvd with ⟨q, hq, hpq⟩
          have hqp : p = q := ((hpr2 q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hpr1 p hp).ne_one
          exact hqp ▸ hq
        · intro hp
          have hdvd : p ∣ ∏ q ∈ S₁, q := by
            change p ∣ f S₁; rw [heq]; exact Finset.dvd_prod_of_mem id hp
          rcases hprime_dvd_prod p S₁ (hpr2 p hp) hdvd with ⟨q, hq, hpq⟩
          have hqp : p = q := ((hpr1 q hq).eq_one_or_self_of_dvd p hpq).resolve_left (hpr2 p hp).ne_one
          exact hqp ▸ hq
      have hterm_le : ∀ S ∈ d.primeFactors.powerset,
          (∏ p ∈ S, (2 / (p : ℝ))) ≤ (((f S).divisors.card : ℝ) / ((f S) : ℝ)) := by
        intro S hS
        rw [Finset.mem_powerset] at hS
        have hprS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS hp)).1
        have hfpos : 0 < f S := Finset.prod_pos (fun p hp => (hprS p hp).pos)
        have hprod_div : (∏ p ∈ S, (2 / (p : ℝ))) = ((2 ^ S.card : ℕ) : ℝ) / ((f S) : ℝ) := by
          rw [Finset.prod_div_distrib, Finset.prod_const]
          dsimp only [f]
          push_cast; rfl
        rw [hprod_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hsub_div : S.powerset.image f ⊆ (f S).divisors := by
          intro k hk
          rcases Finset.mem_image.mp hk with ⟨T, hT, rfl⟩
          rw [Finset.mem_powerset] at hT
          rw [Nat.mem_divisors]
          exact ⟨Finset.prod_dvd_prod_of_subset T S id hT, hfpos.ne'⟩
        have hcard_eq : (S.powerset.image f).card = 2 ^ S.card := by
          rw [Finset.card_image_of_injOn (hf_inj.mono (by
            intro T hT; rw [Finset.mem_coe, Finset.mem_powerset] at hT ⊢; exact hT.trans hS)),
            Finset.card_powerset]
        have hcard_le : 2 ^ S.card ≤ (f S).divisors.card := hcard_eq ▸ Finset.card_le_card hsub_div
        exact_mod_cast hcard_le
      calc ∑ S ∈ d.primeFactors.powerset, ∏ p ∈ S, (2 / (p : ℝ))
          ≤ ∑ S ∈ d.primeFactors.powerset, (((f S).divisors.card : ℝ) / ((f S) : ℝ)) :=
            Finset.sum_le_sum hterm_le
        _ = ∑ k ∈ d.primeFactors.powerset.image f, ((k.divisors.card : ℝ) / (k : ℝ)) :=
            (Finset.sum_image (f := fun k : ℕ => (k.divisors.card : ℝ) / (k : ℝ))
              (fun S₁ hS₁ S₂ hS₂ h => hf_inj (Finset.mem_coe.mpr hS₁) (Finset.mem_coe.mpr hS₂) h)).symm
        _ ≤ ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / (k : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro k hk
              rcases Finset.mem_image.mp hk with ⟨S, hS, rfl⟩
              exact hf_mem S hS
            · intro _ _ _; positivity
    have hmain : (d : ℝ) / (Nat.totient d : ℝ) ≤
        ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / (k : ℝ)) :=
      hprod_eq.le.trans (hprod_le.trans (hexpand.le.trans hpow_le))
    have hdiv := div_le_div_of_nonneg_right hmain hd_posR.le
    rw [div_div, mul_comm (Nat.totient d : ℝ) (d : ℝ), ← div_div, div_self hd_posR.ne'] at hdiv
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hsum_step1 : (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)) ≤
      ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2)) *
        ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ)
        ≤ ∑ d ∈ Finset.Icc 1 N, (1 / (d : ℝ)) * ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / (k : ℝ)) :=
          Finset.sum_le_sum hper_d
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ k ∈ d.divisors, ((k.divisors.card : ℝ) / ((d : ℝ) * (k : ℝ))) := by
          apply Finset.sum_congr rfl; intro d _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      _ ≤ ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
            ((k.divisors.card : ℝ) / (((k * m : ℕ) : ℝ) * (k : ℝ))) := by
          set P_dom := (Finset.Icc 1 N).sigma (fun d => d.divisors)
          have h1 : (∑ d ∈ Finset.Icc 1 N, ∑ k ∈ d.divisors,
              ((k.divisors.card : ℝ) / ((d : ℝ) * (k : ℝ)))) =
              ∑ x ∈ P_dom, ((x.2.divisors.card : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) :=
            Finset.sum_sigma' _ _ _
          rw [h1]
          have h2 : (∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
              ((k.divisors.card : ℝ) / (((k * m : ℕ) : ℝ) * (k : ℝ)))) =
              ∑ km ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
                ((km.1.divisors.card : ℝ) / (((km.1 * km.2 : ℕ) : ℝ) * (km.1 : ℝ))) :=
            (Finset.sum_product (Finset.Icc 1 N) (Finset.Icc 1 N)
              (fun km => (km.1.divisors.card : ℝ) / (((km.1 * km.2 : ℕ) : ℝ) * (km.1 : ℝ)))).symm
          rw [h2]
          set g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
          have hg_mem : ∀ x ∈ P_dom, g x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
            intro x hx
            simp only [P_dom, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
            simp only [g, Finset.mem_product, Finset.mem_Icc]
            have hkpos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
            have hkle : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
            have hqpos : 1 ≤ x.1 / x.2 := Nat.div_pos hkle hkpos
            have hqle : x.1 / x.2 ≤ x.1 := Nat.div_le_self x.1 x.2
            exact ⟨⟨hkpos, by omega⟩, ⟨hqpos, by omega⟩⟩
          have hg_inj : Set.InjOn g (P_dom : Set (Σ _ : ℕ, ℕ)) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [P_dom, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
            have hfst : x₁.2 = x₂.2 := congrArg Prod.fst heq
            have hsnd : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
            have h1_eq : x₁.1 = x₁.2 * (x₁.1 / x₁.2) := (Nat.mul_div_cancel' hx₁.2.1).symm
            have h2_eq : x₂.1 = x₂.2 * (x₂.1 / x₂.2) := (Nat.mul_div_cancel' hx₂.2.1).symm
            have hx1 : x₁.1 = x₂.1 := by rw [h1_eq, h2_eq, hsnd, hfst]
            cases x₁; cases x₂; simp only at hfst hx1; subst hfst; subst hx1; rfl
          have heq_val : ∑ x ∈ P_dom, ((x.2.divisors.card : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ))) =
              ∑ km ∈ P_dom.image g,
                ((km.1.divisors.card : ℝ) / (((km.1 * km.2 : ℕ) : ℝ) * (km.1 : ℝ))) := by
            rw [Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hg_inj hx₁ hx₂ h)]
            apply Finset.sum_congr rfl; intro x hx
            simp only [P_dom, Finset.mem_sigma, Nat.mem_divisors] at hx
            dsimp only [g]
            rw [Nat.mul_div_cancel' hx.2.1]
          rw [heq_val]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro km hkm
            rcases Finset.mem_image.mp hkm with ⟨x, hx, rfl⟩
            exact hg_mem x hx
          · intro _ _ _; positivity
      _ = ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2)) *
            ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by
          apply Finset.sum_congr rfl; intro k _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          push_cast; ring
  have htau_sq : ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2)) ≤ 4 := by
    have h1 : ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2)) =
        ∑ k ∈ Finset.Icc 1 N, ∑ a ∈ k.divisors, (1 : ℝ) / ((k : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [h1]
    set Q_dom := (Finset.Icc 1 N).sigma (fun k => k.divisors)
    have h2 : (∑ k ∈ Finset.Icc 1 N, ∑ a ∈ k.divisors, (1 : ℝ) / ((k : ℝ) ^ 2)) =
        ∑ x ∈ Q_dom, (1 : ℝ) / ((x.1 : ℝ) ^ 2) := Finset.sum_sigma' _ _ _
    rw [h2]
    set g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2)
    have hg_mem : ∀ x ∈ Q_dom, g x ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
      intro x hx
      simp only [Q_dom, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hx
      simp only [g, Finset.mem_product, Finset.mem_Icc]
      have hapos : 1 ≤ x.2 := Nat.pos_of_dvd_of_pos hx.2.1 (by omega)
      have hale : x.2 ≤ x.1 := Nat.le_of_dvd (by omega) hx.2.1
      exact ⟨⟨hapos, by omega⟩, ⟨Nat.div_pos hale hapos, (Nat.div_le_self x.1 x.2).trans hx.1.2⟩⟩
    have hg_inj : Set.InjOn g (Q_dom : Set (Σ _ : ℕ, ℕ)) := by
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Q_dom, Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hx₁ hx₂
      have hfst : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hsnd : x₁.1 / x₁.2 = x₂.1 / x₂.2 := congrArg Prod.snd heq
      have hx1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hx₁.2.1, ← Nat.mul_div_cancel' hx₂.2.1, hsnd, hfst]
      cases x₁; cases x₂; simp only at hfst hx1; subst hfst; subst hx1; rfl
    have h3 : (∑ x ∈ Q_dom, (1 : ℝ) / ((x.1 : ℝ) ^ 2)) =
        ∑ ab ∈ Q_dom.image g, (1 : ℝ) / (((ab.1 : ℝ) ^ 2) * ((ab.2 : ℝ) ^ 2)) := by
      rw [Finset.sum_image (fun x₁ hx₁ x₂ hx₂ h => hg_inj hx₁ hx₂ h)]
      apply Finset.sum_congr rfl; intro x hx
      simp only [Q_dom, Finset.mem_sigma, Nat.mem_divisors] at hx
      dsimp only [g]
      have hxmul : (x.1 : ℝ) = (x.2 : ℝ) * ((x.1 / x.2 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hx.2.1).symm
      rw [hxmul]; ring
    rw [h3]
    calc ∑ ab ∈ Q_dom.image g, (1 : ℝ) / (((ab.1 : ℝ) ^ 2) * ((ab.2 : ℝ) ^ 2))
        ≤ ∑ ab ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, (1 : ℝ) / (((ab.1 : ℝ) ^ 2) * ((ab.2 : ℝ) ^ 2)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro ab hab; rcases Finset.mem_image.mp hab with ⟨x, hx, rfl⟩; exact hg_mem x hx
          · intro _ _ _; positivity
      _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / ((a : ℝ) ^ 2)) *
            (∑ b ∈ Finset.Icc 1 N, (1 : ℝ) / ((b : ℝ) ^ 2)) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; ring
      _ ≤ 2 * 2 := mul_le_mul (sum_inv_sq_le_two N) (sum_inv_sq_le_two N)
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)
      _ = 4 := by norm_num
  calc (∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / (Nat.totient d : ℝ))
      ≤ ∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2)) *
          ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := hsum_step1
    _ = (∑ k ∈ Finset.Icc 1 N, ((k.divisors.card : ℝ) / ((k : ℝ) ^ 2))) *
          ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := (Finset.sum_mul _ _ _).symm
    _ ≤ 4 * (Real.log (N : ℝ) + 1) :=
        mul_le_mul htau_sq (harmonic_sum_le_log_add_one_aux N hN)
          (Finset.sum_nonneg (fun _ _ => by positivity)) (by norm_num)


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
