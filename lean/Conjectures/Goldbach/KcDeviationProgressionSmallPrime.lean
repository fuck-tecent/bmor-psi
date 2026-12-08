import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeExistence
import Conjectures.Goldbach.KcDeviationProgressionSmallPrime.A

namespace KcPsp

open Real Finset Filter Topology
open scoped BigOperators Classical

private lemma model_band_err_AP (A θ Cm : ℝ) (_hA : 1 ≤ A) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hCm : 0 ≤ Cm) :
    let B : ℕ := Nat.ceil A + 3
    let Mexp : ℕ := 2 * B + 16
    let PB : ℕ → ℕ := fun H => (Nat.log 2 (H + 2)) ^ Mexp
    ∃ N0 : ℝ, 16 ≤ N0 ∧ ∀ (N : ℝ) (H : ℕ), N0 ≤ N → N ^ (θ / 2) ≤ (H : ℝ) → (H : ℝ) ≤ 3 * N ^ θ →
      Cm * (PB H : ℝ) ^ 2 * Real.sqrt (H : ℝ) * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 *
        Real.log (Real.log N) ≤ (H : ℝ) / 512 := by
  intro B Mexp PB
  have hev : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧
      2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) ≤ N ^ 4 ∧
      512 * Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N ≤ N ^ (θ / 4) := by
    have hpoly1 := KcSpe.params_poly Mexp (6 * 3 ^ Mexp) (4 - θ) (by linarith only [hθ1])
    have hpoly2 := KcSpe.params_poly (2 * Mexp + 3) (512 * (Cm + 1) * 3 ^ (2 * Mexp) * 16) (θ / 4) (by positivity)
    filter_upwards [Filter.eventually_ge_atTop (16 : ℝ), hpoly1, hpoly2] with N h16 hp1 hp2
    have hNpos : 0 < N := by linarith only [h16]
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
    refine ⟨h16, ?_, ?_⟩
    · have h1 : 2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) =
          ((6 * 3 ^ Mexp) * (Real.log N) ^ Mexp) * N ^ θ := by rw [mul_pow]; ring
      rw [h1]
      have h2 := mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg hNpos.le θ)
      refine h2.trans_eq ?_
      rw [← Real.rpow_add hNpos, show (4 - θ) + θ = (4 : ℕ) by norm_num, Real.rpow_natCast]
    · have h1 : 512 * Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N ≤
          (512 * (Cm + 1) * 3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by
        have hpow : (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N =
            (3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by
          rw [mul_pow, mul_pow, pow_add]; ring
        have hle : 512 * Cm ≤ 512 * (Cm + 1) := by linarith
        have hnn : 0 ≤ (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N := by positivity
        have hmul := mul_le_mul_of_nonneg_right hle hnn
        calc
          512 * Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N
              = (512 * Cm) * ((3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N) := by ring
          _ ≤ (512 * (Cm + 1)) * ((3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N) := hmul
          _ = (512 * (Cm + 1) * 3 ^ (2 * Mexp) * 16) * (Real.log N) ^ (2 * Mexp + 3) := by rw [hpow]; ring
      exact h1.trans hp2
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max N0 16, le_max_right _ _, fun N H hN hH_lo hH_hi => ?_⟩
  obtain ⟨h16, hprod4, hmain⟩ := hN0 N (le_trans (le_max_left _ _) hN)
  have hNpos : 0 < N := by linarith only [h16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [h16])
  have hHpos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hH_lo
  have hP_up : (PB H : ℝ) ≤ (3 * Real.log N) ^ Mexp := by
    let m : ℕ := Nat.log 2 (H + 2)
    have h1 : (2 : ℝ) ^ m ≤ (H : ℝ) + 2 := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : H + 2 ≠ 0)
    have h2 : (H : ℝ) + 2 ≤ N ^ 2 := by
      have : N ^ θ ≤ N := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [h16]) hθ1.le
      nlinarith only [hH_hi, this, h16]
    have h3 : (m : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
      calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
        _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h1.trans h2)
        _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
    have hl2 := Real.log_two_gt_d9
    have hm : (m : ℝ) ≤ 3 * Real.log N := by nlinarith only [h3, hl2, Nat.cast_nonneg (α := ℝ) m]
    dsimp [PB]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm Mexp
  have hP1 : 1 ≤ PB H := by
    have hH2 : 2 ≤ H := by
      have h1 : (1 : ℝ) ≤ N ^ (θ / 2) := Real.one_le_rpow (by linarith only [h16]) (by positivity)
      by_cases hH1 : 2 ≤ H
      · exact hH1
      · have hH0 : H = 1 := by
          have : (1 : ℝ) ≤ (H : ℝ) := h1.trans hH_lo
          have : 1 ≤ H := by exact_mod_cast this
          omega
        subst hH0
        exfalso
        have hP1' : (PB 1 : ℝ) ≥ 1 := by dsimp [PB]; norm_num
        have hll := KcSpe.loglog_pos h16
        have h16_4 : N ^ (θ / 4) ≤ 1 := by
          have hsq : N ^ (θ / 2) = (N ^ (θ / 4)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
          have hle1 : (N ^ (θ / 4)) ^ 2 ≤ 1 := by rw [← hsq]; simpa using hH_lo
          nlinarith [Real.rpow_pos_of_pos hNpos (θ / 4)]
        have hgt1 : 1 < N ^ (θ / 4) := Real.one_lt_rpow (by linarith only [h16]) (by positivity)
        linarith only [h16_4, hgt1]
    dsimp [PB]; exact Nat.one_le_pow _ _ (Nat.log_pos (by norm_num) (by omega))
  have hPpos : (0 : ℝ) < (PB H : ℝ) := by exact_mod_cast (show 0 < PB H by omega)
  have h2PH_ge1 : 1 ≤ 2 * (PB H : ℝ) * (H : ℝ) := by
    have hP1r : (1 : ℝ) ≤ (PB H : ℝ) := by exact_mod_cast hP1
    have hH1r : (1 : ℝ) ≤ (H : ℝ) := (Real.one_le_rpow (by linarith only [h16]) (by positivity)).trans hH_lo
    nlinarith only [hP1r, hH1r]
  have hlog_2PH : Real.log (2 * (PB H : ℝ) * (H : ℝ)) ≤ 4 * Real.log N := by
    have h1 : 2 * (PB H : ℝ) * (H : ℝ) ≤ 2 * (3 * Real.log N) ^ Mexp * (3 * N ^ θ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP_up (by norm_num)) hH_hi hHpos.le (by positivity)
    calc Real.log (2 * (PB H : ℝ) * (H : ℝ))
        ≤ Real.log (N ^ 4) := Real.log_le_log (by positivity) (h1.trans hprod4)
      _ = 4 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have hlog_2PH_nn : 0 ≤ Real.log (2 * (PB H : ℝ) * (H : ℝ)) := Real.log_nonneg h2PH_ge1
  have hll_pos : 0 < Real.log (Real.log N) := KcSpe.loglog_pos h16
  have hll_le : Real.log (Real.log N) ≤ Real.log N := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  have hP2 : (PB H : ℝ) ^ 2 ≤ (3 * Real.log N) ^ (2 * Mexp) := by
    have := pow_le_pow_left₀ hPpos.le hP_up 2
    rwa [← pow_mul, mul_comm Mexp 2] at this
  have hL2 : (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 ≤ (4 * Real.log N) ^ 2 :=
    pow_le_pow_left₀ hlog_2PH_nn hlog_2PH 2
  have hsqrtH : N ^ (θ / 4) ≤ Real.sqrt (H : ℝ) := by
    rw [Real.le_sqrt (Real.rpow_nonneg hNpos.le _) hHpos.le]
    refine le_trans (le_of_eq ?_) hH_lo
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; congr 1; push_cast; ring
  have hfac : 512 * Cm * (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 *
      Real.log (Real.log N) ≤ Real.sqrt (H : ℝ) := by
    have h1 : (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N) ≤
        (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N :=
      mul_le_mul (mul_le_mul hP2 hL2 (sq_nonneg _) (by positivity)) hll_le hll_pos.le (by positivity)
    have h2 : 512 * Cm * (PB H : ℝ) ^ 2 * (Real.log (2 * (PB H : ℝ) * (H : ℝ))) ^ 2 * Real.log (Real.log N) ≤
        512 * Cm * (3 * Real.log N) ^ (2 * Mexp) * (4 * Real.log N) ^ 2 * Real.log N := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 512 * Cm)
      linarith only [this]
    exact h2.trans (hmain.trans hsqrtH)
  have hmul := mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg (H : ℝ))
  rw [Real.mul_self_sqrt hHpos.le] at hmul
  linarith only [hmul]

private lemma ap_singular_tail_sum (N d P z : ℕ) (a : ℤ)
    (hd : 1 ≤ d) (hz : 3 ≤ z) (_hzP : z ≤ P) (hdP : d * P ≤ N + 1) :
    let NS := (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
    let S0 := GoldbachDensity.primesThrough z ∪ d.primeFactors
    let S2 := ((GoldbachDensity.primesThrough P \ S0).powerset).filter
      (fun s2 => s2.Nonempty ∧ GoldbachDensity.modulusOf s2 ≤ P)
    ∑ n ∈ NS, ∑ s2 ∈ S2, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| ≤
      8 * Real.exp 4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by
  intro NS S0 S2
  set SP := GoldbachDensity.primesThrough P
  set Sz := GoldbachDensity.primesThrough z
  set g : ℕ → ℝ := fun p => 1 / ((p : ℝ) - 1) / (p : ℝ) + 1 / ((p : ℝ) - 1) ^ 2
  have hprime : ∀ p ∈ SP, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hgnn : ∀ p ∈ SP, 0 ≤ g p := fun p hp => by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hprime p hp).two_le
    dsimp [g]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp2]
    positivity
  rw [Finset.sum_comm]
  have hstep1 : ∀ s2 ∈ S2, ∑ n ∈ NS, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| ≤
      2 * ((N : ℝ) + 1) / (d : ℝ) * ∏ p ∈ s2, g p := by
    intro s2 hs2
    rcases Finset.mem_filter.mp hs2 with ⟨hs2_pow, _, hs2_mod⟩
    have hs2_sub : s2 ⊆ SP \ S0 := Finset.mem_powerset.mp hs2_pow
    have hpr_nd : ∀ p ∈ s2, Nat.Prime p ∧ ¬ (p ∣ d) := by
      intro p hp
      rcases Finset.mem_sdiff.mp (hs2_sub hp) with ⟨hpSP, hpS0⟩
      have hpr := hprime p hpSP
      refine ⟨hpr, fun hpd => hpS0 ?_⟩
      exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by omega⟩)
    exact ap_avg_subset N d P a s2 hd hpr_nd hs2_mod hdP
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [← Finset.mul_sum]
  have hS2_sub : S2 ⊆ (SP \ Sz).powerset.erase ∅ := by
    intro s2 hs2
    rcases Finset.mem_filter.mp hs2 with ⟨hs2_pow, hs2_ne, _⟩
    have hs2_sdiff : s2 ⊆ SP \ S0 := Finset.mem_powerset.mp hs2_pow
    refine Finset.mem_erase.mpr ⟨hs2_ne.ne_empty, Finset.mem_powerset.mpr ?_⟩
    intro p hp
    rcases Finset.mem_sdiff.mp (hs2_sdiff hp) with ⟨hpSP, hpS0⟩
    exact Finset.mem_sdiff.mpr ⟨hpSP, fun hpSz => hpS0 (Finset.mem_union_left _ hpSz)⟩
  have hsum_er : ∑ s2 ∈ (SP \ Sz).powerset.erase ∅, ∏ p ∈ s2, g p =
      (∏ p ∈ SP \ Sz, (1 + g p)) - 1 := by
    rw [Finset.prod_one_add]
    have h0 : (∅ : Finset ℕ) ∈ (SP \ Sz).powerset := Finset.empty_mem_powerset _
    have h1 := Finset.add_sum_erase ((SP \ Sz).powerset) (fun s2 => ∏ p ∈ s2, g p) h0
    simp only [Finset.prod_empty] at h1
    linarith only [h1]
  have hsum_le : ∑ s2 ∈ S2, ∏ p ∈ s2, g p ≤ (∏ p ∈ SP \ Sz, (1 + g p)) - 1 := by
    rw [← hsum_er]
    apply Finset.sum_le_sum_of_subset_of_nonneg hS2_sub
    intro s2 hs2 _
    have hs2_sub : s2 ⊆ SP \ Sz := Finset.mem_powerset.mp (Finset.mem_erase.mp hs2).2
    exact Finset.prod_nonneg fun p hp => hgnn p (Finset.mem_sdiff.mp (hs2_sub hp)).1
  have hy : ∑ p ∈ SP \ Sz, g p ≤ 4 / (z : ℝ) := by
    apply KcSpe.singular_g_sum (SP \ Sz) z P (by omega)
    · intro p hp
      simp only [SP, Sz, GoldbachDensity.primesThrough, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_range, Finset.mem_Ioc] at hp ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      have : ¬ p < z + 1 := fun h => h3 ⟨h, h2⟩
      omega
    · intro p hp; exact (hprime p (Finset.mem_sdiff.mp hp).1).two_le
  have hy0 : 0 ≤ ∑ p ∈ SP \ Sz, g p :=
    Finset.sum_nonneg fun p hp => hgnn p (Finset.mem_sdiff.mp hp).1
  have hT := KcSpe.singular_prod_le_exp (SP \ Sz) g fun p hp => hgnn p (Finset.mem_sdiff.mp hp).1
  set y := ∑ p ∈ SP \ Sz, g p
  have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hy4 : y ≤ 4 := hy.trans (by rw [div_le_iff₀ (by linarith only [hz1])]; linarith only [hz1])
  have hexp : Real.exp y - 1 ≤ y * Real.exp 4 := by
    have h1 : 1 - y ≤ Real.exp (-y) := by linarith only [Real.add_one_le_exp (-y)]
    have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp y ≤ Real.exp 4 := Real.exp_le_exp.mpr hy4
    have h4 : 0 < Real.exp y := Real.exp_pos y
    nlinarith [mul_le_mul_of_nonneg_left h1 h4.le, mul_le_mul_of_nonneg_left h3 hy0]
  have hdiff : (∏ p ∈ SP \ Sz, (1 + g p)) - 1 ≤ 4 / (z : ℝ) * Real.exp 4 := by
    have := mul_le_mul_of_nonneg_right hy (Real.exp_pos 4).le
    linarith only [hT, hexp, this]
  have hmul := mul_le_mul_of_nonneg_left (hsum_le.trans hdiff) (by positivity : 0 ≤ 2 * ((N : ℝ) + 1) / (d : ℝ))
  refine hmul.trans_eq ?_; ring

private lemma ap_big_prime_sum (N d z : ℕ) (a : ℤ)
    (hd : 1 ≤ d) (hz : 3 ≤ z) (h4d : 4 * d ≤ N + 1)
    (hdz : d * z * (Nat.log 2 (2 * N + 1) + 1) ≤ N + 1) :
    let NS := (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
    ∑ n ∈ NS,
      ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p ∧ ¬ (p ∣ d)),
        1 / ((p : ℝ) - 2) ≤
      8 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by
  intro NS
  let M : ℕ := (N + 1) / d
  have hM4 : 4 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  let F : ℕ → Finset ℕ := fun n =>
    (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p ∧ ¬ (p ∣ d))
  have hsplit : ∀ n ∈ NS,
      ∑ p ∈ F n, 1 / ((p : ℝ) - 2) =
        (∑ p ∈ (F n).filter (fun p => p ≤ M), 1 / ((p : ℝ) - 2)) +
        (∑ p ∈ (F n).filter (fun p => ¬ p ≤ M), 1 / ((p : ℝ) - 2)) :=
    fun n _ => (Finset.sum_filter_add_sum_filter_not (F n) (fun p => p ≤ M) _).symm
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Small primes: z < p ≤ M
  have hsmall : ∑ n ∈ NS, ∑ p ∈ (F n).filter (fun p => p ≤ M), 1 / ((p : ℝ) - 2) ≤
      4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by
    let Q := (Finset.Ioc z M).filter (fun p => Nat.Prime p ∧ ¬ (p ∣ d))
    have h1 : ∀ n ∈ NS,
        ∑ p ∈ (F n).filter (fun p => p ≤ M), 1 / ((p : ℝ) - 2) ≤
          ∑ p ∈ Q, (if p ∣ n then 1 / ((p : ℝ) - 2) else 0) := by
      intro n _
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, F, Q, Nat.mem_primeFactors, Finset.mem_Ioc] at hp ⊢
        obtain ⟨⟨⟨⟨hpp, hpn, _⟩, _⟩, hzp, hpnd⟩, hpM⟩ := hp
        exact ⟨⟨⟨hzp, hpM⟩, hpp, hpnd⟩, hpn⟩
      · intro p hp _
        simp only [Finset.mem_filter, Q, Finset.mem_Ioc] at hp
        have : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
        apply div_nonneg zero_le_one; linarith only [this]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ p ∈ Q, ∑ n ∈ NS, (if p ∣ n then 1 / ((p : ℝ) - 2) else 0) ≤
        (4 * ((N : ℝ) + 1) / (d : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      intro p hp
      simp only [Finset.mem_filter, Q, Finset.mem_Ioc] at hp
      obtain ⟨⟨hzp, hpM⟩, hpp, hpnd⟩ := hp
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hsub : NS.filter (fun n => p ∣ n) ⊆
          (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => (d : ℤ) ∣ (n : ℤ) - a ∧ p ∣ n) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnNS, hpn⟩
        rcases Finset.mem_filter.mp hnNS with ⟨hnI, _, hnd⟩
        exact Finset.mem_filter.mpr ⟨hnI, hnd, hpn⟩
      have hcop : Nat.Coprime d p := (hpp.coprime_iff_not_dvd.mpr hpnd).symm
      have hdp : d * p ≤ N + 1 := (Nat.mul_le_mul_left d hpM).trans (Nat.mul_div_le (N + 1) d)
      have hc := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub)).trans
        (ap_mult_count N d p a hd (by omega) hcop hdp)
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 2) := div_pos zero_lt_one (by linarith only [hp3])
      have hmul := mul_le_mul_of_nonneg_right hc hpos.le
      refine hmul.trans ?_
      have hN0 : (0 : ℝ) ≤ ((N : ℝ) + 1) / (d : ℝ) := by positivity
      have heqL : 2 * ((N : ℝ) + 1) / ((d : ℝ) * (p : ℝ)) * (1 / ((p : ℝ) - 2)) =
          (((N : ℝ) + 1) / (d : ℝ)) * (2 / ((p : ℝ) * ((p : ℝ) - 2))) := by
        field_simp [hd_pos.ne', (show (p : ℝ) ≠ 0 by linarith only [hp3]), (show (p : ℝ) - 2 ≠ 0 by linarith only [hp3])]
      have heqR : (4 * ((N : ℝ) + 1) / (d : ℝ)) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) =
          (((N : ℝ) + 1) / (d : ℝ)) * (4 / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
      rw [heqL, heqR]
      apply mul_le_mul_of_nonneg_left _ hN0
      rw [div_le_div_iff₀ (by nlinarith only [hp3]) (by nlinarith only [hp3])]
      nlinarith only [hp3]
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    have hsubQ : Q ⊆ Finset.Ioc z M := Finset.filter_subset _ _
    have hnn : ∀ k ∈ Finset.Ioc z M, k ∉ Q → 0 ≤ 1 / ((k : ℝ) * ((k : ℝ) - 1)) := fun k hk _ => by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by have := (Finset.mem_Ioc.mp hk).1; omega)
      apply div_nonneg zero_le_one; nlinarith only [this]
    have htel := (Finset.sum_le_sum_of_subset_of_nonneg hsubQ hnn).trans (KcSpe.singular_tele z M (by omega))
    have hmul := mul_le_mul_of_nonneg_left htel (by positivity : 0 ≤ 4 * ((N : ℝ) + 1) / (d : ℝ))
    refine hmul.trans_eq ?_; ring
  -- Large primes: p > M = (N + 1) / d
  have hbig : ∑ n ∈ NS, ∑ p ∈ (F n).filter (fun p => ¬ p ≤ M), 1 / ((p : ℝ) - 2) ≤
      4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by
    have hpt : ∀ n ∈ NS,
        ∑ p ∈ (F n).filter (fun p => ¬ p ≤ M), 1 / ((p : ℝ) - 2) ≤
          ((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) * (2 * (d : ℝ) / ((N : ℝ) + 1)) := by
      intro n hn
      have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      have hterm : ∀ p ∈ (F n).filter (fun p => ¬ p ≤ M),
          1 / ((p : ℝ) - 2) ≤ 2 * (d : ℝ) / ((N : ℝ) + 1) := by
        intro p hp
        have hpM : M < p := not_le.mp (Finset.mem_filter.mp hp).2
        have hdp_gt : N + 1 < d * p := by
          have ha := Nat.div_add_mod (N + 1) d
          have hm := Nat.mod_lt (N + 1) (show 0 < d by omega)
          have : d * M + d ≤ d * p := by
            have : M + 1 ≤ p := hpM
            have := Nat.mul_le_mul_left d this
            linarith
          dsimp [M] at this; linarith
        have hp5 : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 5 ≤ p by omega)
        have hdpR : (N : ℝ) + 1 ≤ (d : ℝ) * (p : ℝ) := by exact_mod_cast hdp_gt.le
        rw [div_le_div_iff₀ (by linarith only [hp5]) (by positivity)]
        have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
        have h2p : (p : ℝ) ≤ 2 * ((p : ℝ) - 2) := by linarith only [hp5]
        have := mul_le_mul_of_nonneg_left h2p hd_nn
        linarith only [hdpR, this]
      have hsum1 := (Finset.sum_le_sum hterm).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      have hcard_le : ((F n).filter (fun p => ¬ p ≤ M)).card ≤ Nat.log 2 (2 * N + 1) + 1 := by
        have hsub : (F n).filter (fun p => ¬ p ≤ M) ⊆ n.primeFactors :=
          (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
        have hpow_le : 2 ^ n.primeFactors.card ≤ n := by
          have h1 : 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by
            rw [Finset.prod_const]
          have h2 : ∏ _p ∈ n.primeFactors, 2 ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
          have h3 : ∏ p ∈ n.primeFactors, p ≤ n :=
            Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
          omega
        have hlt : 2 ^ n.primeFactors.card < 2 ^ (Nat.log 2 (2 * N + 1) + 1) :=
          lt_of_le_of_lt (hpow_le.trans hnI.2) (Nat.lt_pow_succ_log_self (by norm_num) (2 * N + 1))
        have hcard_pf : n.primeFactors.card < Nat.log 2 (2 * N + 1) + 1 :=
          (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hlt
        exact (Finset.card_le_card hsub).trans (by omega)
      exact hsum1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity))
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hNS_sub : NS ⊆ (Finset.Icc (N + 1) (2 * N + 1)).filter (fun n => (d : ℤ) ∣ (n : ℤ) - a ∧ 1 ∣ n) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, _, hnd⟩
      exact Finset.mem_filter.mpr ⟨hnI, hnd, one_dvd n⟩
    have hNS_card : (NS.card : ℝ) ≤ 2 * ((N : ℝ) + 1) / (d : ℝ) := by
      have hc := ap_mult_count N d 1 a hd le_rfl (Nat.coprime_one_right d) (by omega)
      have h1 := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hNS_sub)).trans hc
      simpa using h1
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hNS_card (by positivity :
      0 ≤ ((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) * (2 * (d : ℝ) / ((N : ℝ) + 1)))
    have heq : (2 * ((N : ℝ) + 1) / (d : ℝ)) *
        (((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) * (2 * (d : ℝ) / ((N : ℝ) + 1))) =
        4 * ((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) := by
      field_simp [hd_pos.ne', hN1_pos.ne']; ring
    rw [heq] at h1
    have hdzR : (d : ℝ) * (z : ℝ) * ((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast hdz
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
    have h2 : 4 * ((Nat.log 2 (2 * N + 1) + 1 : ℕ) : ℝ) ≤ 4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [hdzR]
    exact h1.trans h2
  have hsum8 : 4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) + 4 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) =
      8 * ((N : ℝ) + 1) / ((d : ℝ) * (z : ℝ)) := by ring
  linarith only [hsmall, hbig, hsum8]

private lemma kC2P_eq_primesThrough_prod (M : ℕ) :
    KcSq.kC2P M = ∏ p ∈ (GoldbachDensity.primesThrough M).filter (fun p => 2 < p),
      (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  unfold KcSq.kC2P
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (M + 1)) (fun p => Nat.Prime p ∧ 2 < p)]
  have h1 : (∏ p ∈ (Finset.range (M + 1)).filter (fun p => ¬ (Nat.Prime p ∧ 2 < p)), KcSq.kTwin p) = 1 :=
    Finset.prod_eq_one fun p hp => by
      have h := (Finset.mem_filter.mp hp).2
      simp [KcSq.kTwin, h]
  rw [h1, mul_one]
  have hset : (Finset.range (M + 1)).filter (fun p => Nat.Prime p ∧ 2 < p) =
      (GoldbachDensity.primesThrough M).filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, GoldbachDensity.primesThrough]
    tauto
  rw [hset]
  apply Finset.prod_congr rfl
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpP, hp2⟩
  have hpr : Nat.Prime p := (Finset.mem_filter.mp hpP).2
  simp [KcSq.kTwin, hpr, hp2]

private lemma singular_close_AP (n d P z : ℕ) (ϑ : ℝ)
    (hn : 0 < n) (he : Even n) (hd : 1 ≤ d) (hz : 3 ≤ z)
    (hd_le_P : d ≤ P) (h4zd : 4 ^ z * d ≤ P)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) (hzϑ : 32 / ϑ ≤ (z : ℝ))
    (hD : ∑ s2 ∈ ((GoldbachDensity.primesThrough P \ (GoldbachDensity.primesThrough z ∪ d.primeFactors)).powerset).filter
        (fun s2 => s2.Nonempty ∧ GoldbachDensity.modulusOf s2 ≤ P),
        ∏ p ∈ s2, |GoldbachDensity.localTerm n p| ≤ ϑ / 96)
    (hf : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z < p ∧ ¬ (p ∣ d)),
        1 / ((p : ℝ) - 2) ≤ ϑ / 32) :
    |GoldbachDensity.truncatedSingular n P - KcSq.kS n| ≤ (3 * ϑ / 16) * KcSq.kS n := by
  let Sz := GoldbachDensity.primesThrough z
  let S0 := Sz ∪ d.primeFactors
  have hzP : z ≤ P := by
    have h1 : z ≤ 4 ^ z := (Nat.lt_pow_self (by norm_num : 1 < 4)).le
    have h2 : 4 ^ z ≤ 4 ^ z * d := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hS0_sub : S0 ⊆ GoldbachDensity.primesThrough P := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpz | hpd
    · exact KcSpe.singular_primesThrough_mono hzP hpz
    · rcases Nat.mem_primeFactors.mp hpd with ⟨hpr, hpdvd, hd0⟩
      have hple : p ≤ d := Nat.le_of_dvd (by omega) hpdvd
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have hS0_mod : ∀ s ⊆ S0, GoldbachDensity.modulusOf s ≤ P := by
    intro s hs
    have hsplit : GoldbachDensity.modulusOf s =
        GoldbachDensity.modulusOf (s ∩ Sz) * GoldbachDensity.modulusOf (s \ Sz) := by
      unfold GoldbachDensity.modulusOf
      have hiu : (s ∩ Sz) ∪ (s \ Sz) = s := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      rw [← Finset.prod_union disjoint_inf_sdiff, hiu]
    rw [hsplit]
    have h1 : GoldbachDensity.modulusOf (s ∩ Sz) ≤ 4 ^ z := by
      have ha : GoldbachDensity.modulusOf (s ∩ Sz) ≤ primorial z :=
        Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right
          fun p hp _ => (Finset.mem_filter.mp hp).2.one_le
      exact ha.trans (primorial_le_four_pow z)
    have h2 : GoldbachDensity.modulusOf (s \ Sz) ≤ d := by
      have hsub_d : s \ Sz ⊆ d.primeFactors := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hps, hpz⟩
        rcases Finset.mem_union.mp (hs hps) with hz' | hd'
        · exact absurd hz' hpz
        · exact hd'
      have hdvd : (∏ p ∈ s \ Sz, p) ∣ d :=
        Finset.prod_primes_dvd d
          (fun p hp => (Nat.prime_of_mem_primeFactors (hsub_d hp)).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hsub_d hp))
      exact Nat.le_of_dvd (by omega) hdvd
    exact (Nat.mul_le_mul h1 h2).trans h4zd
  have h2S0 : 2 ∈ S0 :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
  have hS0_pr : ∀ p ∈ S0, Nat.Prime p := fun p hp => (Finset.mem_filter.mp (hS0_sub hp)).2
  set E0 := ∏ p ∈ S0, (1 + GoldbachDensity.localTerm n p)
  have htrunc : |GoldbachDensity.truncatedSingular n P - E0| ≤ (ϑ / 16) * KcSq.kS n := by
    have h1 := trunc_diff_ap_le n P S0 hn he hS0_sub hS0_mod
    have hS0_nn : 0 ≤ KcSq.kS n := by linarith only [KcSpe.kS_ge_one n]
    have h2 := mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 6 * KcSq.kS n)
    linarith only [h1, h2]
  have hE0_eq := finite_singular_S0_eq n S0 hn he h2S0 hS0_pr
  set C2_S0 := ∏ p ∈ S0.filter (fun p => 2 < p), (1 - 1 / ((p : ℝ) - 1) ^ 2)
  set F := n.primeFactors.filter (fun p => 2 < p)
  set A_S0 := ∏ p ∈ F.filter (fun p => p ∈ S0), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  set B_rem := ∏ p ∈ F.filter (fun p => p ∉ S0), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  have hF2 : ∀ p ∈ F, 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
  have hA1 : 1 ≤ A_S0 := KcSpe.singular_ratio_ge_one _ fun p hp => hF2 p (Finset.mem_filter.mp hp).1
  have hB1 : 1 ≤ B_rem := KcSpe.singular_ratio_ge_one _ fun p hp => hF2 p (Finset.mem_filter.mp hp).1
  have hS_eq : KcSq.kS n = 2 * KcSq.kC2 * (A_S0 * B_rem) := by
    unfold KcSq.kS
    rw [← Finset.prod_filter_mul_prod_filter_not F (fun p => p ∈ S0)]
  -- Compare C2_S0 to kC2 and kC2P z
  have hfac_in : ∀ p : ℕ, 2 < p → 0 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := by
    intro p hp2
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    have h1 : (1 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith only [hpR]
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 := div_le_one_of_le₀ h1 (by positivity)
    have h3 : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    exact ⟨by linarith only [h2], by linarith only [h3]⟩
  have hC2_le_z : C2_S0 ≤ KcSq.kC2P z := by
    rw [kC2P_eq_primesThrough_prod z]
    have hsub : Sz.filter (fun p => 2 < p) ⊆ S0.filter (fun p => 2 < p) :=
      Finset.filter_subset_filter _ Finset.subset_union_left
    dsimp [C2_S0]
    rw [← Finset.prod_sdiff hsub]
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun p hp => (hfac_in p (Finset.mem_filter.mp hp).2).1)
      ((Finset.prod_le_prod₀
        (fun p hp => (hfac_in p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).1)
        (fun p hp => (hfac_in p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).2)).trans_eq
        Finset.prod_const_one)
  have hkC2_le_C2 : KcSq.kC2 ≤ C2_S0 := by
    let M := max z d
    have hsubM : S0.filter (fun p => 2 < p) ⊆ (GoldbachDensity.primesThrough M).filter (fun p => 2 < p) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpS0, hp2⟩
      refine Finset.mem_filter.mpr ⟨?_, hp2⟩
      rcases Finset.mem_union.mp hpS0 with hpz | hpd
      · exact KcSpe.singular_primesThrough_mono (le_max_left z d) hpz
      · rcases Nat.mem_primeFactors.mp hpd with ⟨hpr, hpdvd, _⟩
        have hple : p ≤ d := Nat.le_of_dvd (by omega) hpdvd
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
    have h1 : KcSq.kC2P M ≤ C2_S0 := by
      rw [kC2P_eq_primesThrough_prod M]
      dsimp [C2_S0]
      rw [← Finset.prod_sdiff hsubM]
      exact mul_le_of_le_one_left
        (Finset.prod_nonneg fun p hp => (hfac_in p (Finset.mem_filter.mp hp).2).1)
        ((Finset.prod_le_prod₀
          (fun p hp => (hfac_in p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).1)
          (fun p hp => (hfac_in p (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2).2)).trans_eq
          Finset.prod_const_one)
    exact (KcSq.kC2_le_kC2P M).trans h1
  -- Upper bound on kC2P z
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have h2z_le : 2 / (z : ℝ) ≤ ϑ / 16 := by
    rw [div_le_iff₀ hz_pos]
    have h1 : 32 ≤ (z : ℝ) * ϑ := (div_le_iff₀ hϑ0).mp hzϑ
    linarith only [h1]
  have hC2P_ub : KcSq.kC2P z ≤ (1 + ϑ / 8) * KcSq.kC2 := by
    have hfac : (1 : ℝ) ≤ (1 + ϑ / 8) * (1 - 2 / (z : ℝ)) := by nlinarith only [hϑ0, hϑ1, h2z_le]
    have hCP_mul := KcSq.kC2P_mul_le_kC2 z (by omega)
    have hCP0 := KcSq.kC2P_pos z
    have h2 := mul_le_mul_of_nonneg_left hCP_mul (by linarith only [hϑ0] : 0 ≤ 1 + ϑ / 8)
    have h3 : KcSq.kC2P z ≤ (1 + ϑ / 8) * (KcSq.kC2P z * (1 - 2 / (z : ℝ))) := by
      rw [show (1 + ϑ / 8) * (KcSq.kC2P z * (1 - 2 / (z : ℝ))) =
          KcSq.kC2P z * ((1 + ϑ / 8) * (1 - 2 / (z : ℝ))) by ring]
      exact le_mul_of_one_le_right hCP0.le hfac
    linarith only [h2, h3]
  have hF_rem_eq : F.filter (fun p => p ∉ S0) = F.filter (fun p => z < p ∧ ¬ (p ∣ d)) := by
    ext p
    simp only [Finset.mem_filter, F, S0, Sz, GoldbachDensity.primesThrough, Finset.mem_union,
      Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨⟨hpr, hpn, hn0⟩, hp2⟩, hnot⟩
      refine ⟨⟨⟨hpr, hpn, hn0⟩, hp2⟩, ?_, ?_⟩
      · by_contra hle; exact hnot (Or.inl ⟨by omega, hpr⟩)
      · intro hpd; exact hnot (Or.inr ⟨hpr, hpd, by omega⟩)
    · rintro ⟨⟨⟨hpr, hpn, hn0⟩, hp2⟩, hzp, hpnd⟩
      refine ⟨⟨⟨hpr, hpn, hn0⟩, hp2⟩, ?_⟩
      rintro (⟨hlt, _⟩ | ⟨_, hpd, _⟩)
      · omega
      · exact hpnd hpd
  have hB_le : B_rem ≤ 1 + ϑ / 16 := by
    have hBexp : B_rem ≤ Real.exp (∑ p ∈ F.filter (fun p => p ∉ S0), 1 / ((p : ℝ) - 2)) :=
      KcSpe.singular_ratio_le_exp _ fun p hp => hF2 p (Finset.mem_filter.mp hp).1
    rw [hF_rem_eq] at hBexp
    have hexp_le : Real.exp (∑ p ∈ F.filter (fun p => z < p ∧ ¬ (p ∣ d)), 1 / ((p : ℝ) - 2)) ≤
        Real.exp (ϑ / 32) := Real.exp_le_exp.mpr hf
    have hexp_lin : Real.exp (ϑ / 32) ≤ 1 + ϑ / 16 := by
      have hsub : 1 - ϑ / 32 ≤ Real.exp (-(ϑ / 32)) := by linarith only [Real.add_one_le_exp (-(ϑ / 32))]
      have hmul : Real.exp (ϑ / 32) * Real.exp (-(ϑ / 32)) = 1 := by rw [← Real.exp_add]; simp
      have hpos : 0 < Real.exp (ϑ / 32) := Real.exp_pos _
      have h1 : Real.exp (ϑ / 32) * (1 - ϑ / 32) ≤ 1 := by nlinarith only [hsub, hmul, hpos]
      nlinarith only [h1, hϑ0, hϑ1, hpos]
    exact hBexp.trans (hexp_le.trans hexp_lin)
  have h2C2_pos : 0 < 2 * KcSq.kC2 := by
    have := KcSpe.singular_two_kC2; linarith only [this]
  have hE0_eq' : E0 = 2 * C2_S0 * A_S0 := hE0_eq
  have hE0_ub : E0 ≤ (1 + ϑ / 8) * KcSq.kS n := by
    rw [hE0_eq', hS_eq]
    have h1 : 2 * C2_S0 * A_S0 ≤ 2 * ((1 + ϑ / 8) * KcSq.kC2) * A_S0 := by
      have := hC2_le_z.trans hC2P_ub
      nlinarith only [this, hA1]
    have h2 : 2 * ((1 + ϑ / 8) * KcSq.kC2) * A_S0 ≤ (1 + ϑ / 8) * (2 * KcSq.kC2 * (A_S0 * B_rem)) := by
      have hA_le : A_S0 ≤ A_S0 * B_rem := le_mul_of_one_le_right (by linarith only [hA1]) hB1
      have hfac : 0 ≤ (1 + ϑ / 8) * (2 * KcSq.kC2) := by positivity
      have := mul_le_mul_of_nonneg_left hA_le hfac
      linarith only [this]
    linarith only [h1, h2]
  have hE0_lb : (1 - ϑ / 8) * KcSq.kS n ≤ E0 := by
    rw [hE0_eq', hS_eq]
    have h1 : (1 - ϑ / 8) * B_rem ≤ 1 := by nlinarith only [hB_le, hϑ0, hϑ1]
    have h2 : (1 - ϑ / 8) * (2 * KcSq.kC2 * (A_S0 * B_rem)) ≤ 2 * KcSq.kC2 * A_S0 := by
      have hnn : 0 ≤ 2 * KcSq.kC2 * A_S0 := by positivity
      have := mul_le_mul_of_nonneg_left h1 hnn
      linarith only [this]
    have h3 : 2 * KcSq.kC2 * A_S0 ≤ 2 * C2_S0 * A_S0 := by nlinarith only [hkC2_le_C2, hA1]
    linarith only [h2, h3]
  have hE0_abs : |E0 - KcSq.kS n| ≤ (ϑ / 8) * KcSq.kS n := by
    rw [abs_le]; constructor <;> linarith only [hE0_ub, hE0_lb]
  have htri := abs_sub_le (GoldbachDensity.truncatedSingular n P) E0 (KcSq.kS n)
  linarith only [htri, htrunc, hE0_abs]


theorem main_theorem : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ A : ℝ, 1 ≤ A → ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 16 ≤ N → N ^ θ ≤ h → h ≤ 2 * N ^ θ → ∀ (d : ℕ) (a : ℤ), 1 ≤ d → (d : ℝ) ≤ (Real.log N) ^ A → let E := 1 / Real.log (Real.log N); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)); ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E) := by
  classical
  dsimp only
  intro A hA θ hθ1 hθ2
  have hθ0 : 0 < θ := by linarith only [hθ1]
  let B : ℕ := Nat.ceil A + 3
  let Mexp : ℕ := 2 * B + 16
  let PB : ℕ → ℕ := fun H => (Nat.log 2 (H + 2)) ^ Mexp
  obtain ⟨Cv, Nv, hCv, hNv16, hvar⟩ := variance_band_AP A θ hA hθ0 hθ2
  obtain ⟨Cm, hCm, hmod⟩ := KcSpe.model_pointwise
  obtain ⟨Nm, hNm16, hmod_err⟩ := model_band_err_AP A θ Cm hA hθ0 hθ2 hCm.le
  have hBA : A + 3 ≤ (B : ℝ) := by
    have : A ≤ (Nat.ceil A : ℝ) := Nat.le_ceil A
    dsimp [B]; push_cast; linarith only [this]
  have hev_main : ∀ᶠ N : ℝ in atTop,
      16 ≤ N ∧ Nv ≤ N ∧ Nm ≤ N ∧
      1 ≤ Real.log (Real.log N) ∧
      4 * (Real.log N) ^ A ≤ N / 2 ∧
      256 * Real.log N + 4 ≤ N ^ (θ / 2) ∧
      (3 * Real.log N) ^ Mexp * (4 * Real.log N) ≤ N := by
    have hp1 := KcSpe.params_poly B 8 1 one_pos
    have hp2 := KcSpe.params_poly 1 260 (θ / 2) (by positivity)
    have hp3 := KcSpe.params_poly (Mexp + 1) (4 * 3 ^ Mexp) 1 one_pos
    filter_upwards [Filter.eventually_ge_atTop (max 16 (max Nv Nm)),
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
      Real.tendsto_log_atTop.eventually_ge_atTop 4,
      hp1, hp2, hp3] with N hN hll1 hL4 h1 h2 h3
    have h16 : 16 ≤ N := le_trans (le_max_left _ _) hN
    have hNv : Nv ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hNm : Nm ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hL1 : 1 ≤ Real.log N := by linarith only [hL4]
    refine ⟨h16, hNv, hNm, hll1, ?_, ?_, ?_⟩
    · have hAB : A ≤ (B : ℝ) := by linarith only [hBA]
      have hA_B : (Real.log N) ^ A ≤ (Real.log N) ^ B := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 hAB
        rwa [Real.rpow_natCast] at this
      rw [Real.rpow_one] at h1
      linarith only [hA_B, h1]
    · rw [pow_one] at h2
      linarith only [h2, hL4]
    · rw [Real.rpow_one] at h3
      have heq : (3 * Real.log N) ^ Mexp * (4 * Real.log N) =
          (4 * 3 ^ Mexp) * (Real.log N) ^ (Mexp + 1) := by rw [mul_pow, pow_succ]; ring
      rw [heq]; exact h3
  obtain ⟨N0_raw, hN0_raw⟩ := eventually_atTop.mp hev_main
  let N0 : ℝ := max N0_raw 16
  have hN0_16 : 16 ≤ N0 := le_max_right _ _
  have hN0_props : ∀ N : ℝ, N0 ≤ N →
      16 ≤ N ∧ Nv ≤ N ∧ Nm ≤ N ∧
      1 ≤ Real.log (Real.log N) ∧
      4 * (Real.log N) ^ A ≤ N / 2 ∧
      256 * Real.log N + 4 ≤ N ^ (θ / 2) ∧
      (3 * Real.log N) ^ Mexp * (4 * Real.log N) ≤ N :=
    fun N hN => hN0_raw N (le_trans (le_max_left _ _) hN)
  let Csmall : ℝ := 2 * (Real.log N0) ^ A * Real.log (Real.log N0)
  let Cmain : ℝ := 129 * (8192 * Cv + 1536 * Real.exp 4) + 512
  let C : ℝ := max (max Csmall 128) Cmain
  have hCmain_pos : 0 < Cmain := by dsimp [Cmain]; positivity
  refine ⟨C, lt_of_lt_of_le hCmain_pos (le_max_right _ _), ?_⟩
  intro N h hN16 hh_lo hh_hi d a hd1 hdA ϑ hϑ0 hϑ1
  let E : ℝ := 1 / Real.log (Real.log N)
  let NS : Finset ℕ := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter
    (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
  have hNpos : 0 < N := by linarith only [hN16]
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith only [hN16])
  have hll_pos : 0 < Real.log (Real.log N) := KcSpe.loglog_pos hN16
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hE_eq : E = 1 / Real.log (Real.log N) := rfl
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have h1_le_invϑ3 : 1 ≤ 1 / ϑ ^ 3 := by
    rw [one_le_div (by positivity)]
    exact pow_le_one₀ hϑ0.le hϑ1
  have hinvϑ_le3 : 1 / ϑ ≤ 1 / ϑ ^ 3 := by
    have h1 : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
    have h2 : 1 / ϑ ≤ (1 / ϑ) ^ 3 := le_self_pow₀ h1 (by norm_num)
    rwa [one_div_pow] at h2
  have hinvϑ2_le3 : 1 / ϑ ^ 2 ≤ 1 / ϑ ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : ϑ ^ 3 ≤ ϑ ^ 2 := by nlinarith only [hϑ0, hϑ1, sq_nonneg ϑ]
    linarith only [this]
  let Nn : ℕ := Nat.floor N
  have hNn_le : (Nn : ℝ) ≤ N := Nat.floor_le hNpos.le
  have hNn_gt : N - 1 < (Nn : ℝ) := Nat.sub_one_lt_floor N
  have hNn1 : 1 ≤ Nn := by
    have : (1 : ℝ) ≤ (Nn : ℝ) := by linarith only [hNn_gt, hN16]
    exact_mod_cast this
  have hfl2N_le : Nat.floor (2 * N) ≤ 2 * Nn + 1 := by
    have a1 : (Nat.floor (2 * N) : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
    have a2 : (Nat.floor (2 * N) : ℝ) < 2 * (Nn : ℝ) + 2 := by linarith only [a1, hNn_gt]
    have a3 : Nat.floor (2 * N) < 2 * Nn + 2 := by exact_mod_cast a2
    omega
  let Pbad : ℕ → Prop := fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
    (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
      ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
       (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
     (|(∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (n - t)) - (hi - lo) * KcSq.kS n| > ϑ * h * KcSq.kS n ∨
      |(∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (n + t)) - (hi - lo) * KcSq.kS n| > ϑ * h * KcSq.kS n))
  change ((NS.filter Pbad).card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E
  -- Case 1: N < N0
  by_cases hN_small : N < N0
  · have hcard_le : ((NS.filter Pbad).card : ℝ) ≤ 2 * N := by
      have h1 : (NS.filter Pbad).card ≤ (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card :=
        (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
      have h2 : (Finset.Icc (Nn + 1) (Nat.floor (2 * N))).card ≤ Nat.floor (2 * N) := by
        rw [Nat.card_Icc]; omega
      have h3 : ((NS.filter Pbad).card : ℝ) ≤ (Nat.floor (2 * N) : ℝ) := by exact_mod_cast h1.trans h2
      exact h3.trans (Nat.floor_le (by positivity))
    have hd_le_N0 : (d : ℝ) ≤ (Real.log N0) ^ A :=
      hdA.trans (Real.rpow_le_rpow hLpos.le (Real.log_le_log hNpos hN_small.le) (by linarith only [hA]))
    have hll_le_N0 : Real.log (Real.log N) ≤ Real.log (Real.log N0) :=
      Real.log_le_log hLpos (Real.log_le_log hNpos hN_small.le)
    have hstep1 : 2 * N = 2 * (d : ℝ) * Real.log (Real.log N) * (N / (d : ℝ)) * E := by
      rw [hE_eq]; field_simp [hd_pos.ne', hll_pos.ne']
    have hstep2 : 2 * (d : ℝ) * Real.log (Real.log N) ≤ Csmall := by
      dsimp [Csmall]
      have hL0 : 0 < Real.log N0 := Real.log_pos (by linarith only [hN0_16])
      have hmul := mul_le_mul hd_le_N0 hll_le_N0 hll_pos.le (Real.rpow_nonneg hL0.le A)
      linarith only [hmul]
    have hstep3 : Csmall ≤ C * (1 / ϑ ^ 3) := by
      have hCsmall_le : Csmall ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
      have hCsmall_nn : 0 ≤ Csmall := by
        dsimp [Csmall]
        have hL0 : 0 < Real.log N0 := Real.log_pos (by linarith only [hN0_16])
        have hll0 : 0 < Real.log (Real.log N0) := KcSpe.loglog_pos hN0_16
        positivity
      exact hCsmall_le.trans (le_mul_of_one_le_right (hCsmall_nn.trans hCsmall_le) h1_le_invϑ3)
    have hfac_nn : 0 ≤ (N / (d : ℝ)) * E := by positivity
    have hmul := mul_le_mul_of_nonneg_right (hstep2.trans hstep3) hfac_nn
    rw [hstep1] at hcard_le
    linarith only [hcard_le, hmul]
  -- Now N0 ≤ N
  push Not at hN_small
  obtain ⟨_, hNvN, hNmN, hll1, h4dA, h256L, hPM_N⟩ := hN0_props N hN_small
  have h4d_le : 4 * d ≤ Nn + 1 := by
    have h1 : 4 * (d : ℝ) ≤ N / 2 := (mul_le_mul_of_nonneg_left hdA (by norm_num)).trans h4dA
    have h2 : ((4 * d : ℕ) : ℝ) ≤ ((Nn + 1 : ℕ) : ℝ) := by push_cast; linarith only [h1, hNn_gt, hN16]
    exact_mod_cast h2
  let NS_big := (Finset.Icc (Nn + 1) (2 * Nn + 1)).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)
  have hNS_sub_big : NS ⊆ NS_big := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, he, hnd⟩
    rcases Finset.mem_Icc.mp hnI with ⟨h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hfl2N_le⟩, he, hnd⟩
  -- Case 2: Real.log (Real.log N) ≤ 32 / ϑ ^ 3
  by_cases hll_small : Real.log (Real.log N) ≤ 32 / ϑ ^ 3
  · have hNS_sub1 : NS_big ⊆ (Finset.Icc (Nn + 1) (2 * Nn + 1)).filter (fun n => (d : ℤ) ∣ (n : ℤ) - a ∧ 1 ∣ n) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hnI, _, hnd⟩
      exact Finset.mem_filter.mpr ⟨hnI, hnd, one_dvd n⟩
    have hcard_NS : ((NS.filter Pbad).card : ℝ) ≤ 4 * (N / (d : ℝ)) := by
      have h1 : (NS.filter Pbad).card ≤ NS_big.card := (Finset.card_filter_le _ _).trans (Finset.card_le_card hNS_sub_big)
      have hc := ap_mult_count Nn d 1 a hd1 le_rfl (Nat.coprime_one_right d) (by omega)
      have h2 : (NS_big.card : ℝ) ≤ 2 * ((Nn : ℝ) + 1) / (d : ℝ) := by
        have := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hNS_sub1)).trans hc
        simpa using this
      have h3 : 2 * ((Nn : ℝ) + 1) / (d : ℝ) ≤ 4 * (N / (d : ℝ)) := by
        rw [show 4 * (N / (d : ℝ)) = 4 * N / (d : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ hd_pos.le
        linarith only [hNn_le, hN16]
      exact ((Nat.cast_le (α := ℝ).mpr h1).trans h2).trans h3
    have h1_le_32E : (1 : ℝ) ≤ 32 * (1 / ϑ ^ 3) * E := by
      rw [hE_eq, show 32 * (1 / ϑ ^ 3) * (1 / Real.log (Real.log N)) = (32 / ϑ ^ 3) / Real.log (Real.log N) by ring]
      exact (one_le_div hll_pos).mpr hll_small
    have h4_le : 4 * (N / (d : ℝ)) ≤ 128 * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
      have hmul := mul_le_mul_of_nonneg_left h1_le_32E (by positivity : 0 ≤ 4 * (N / (d : ℝ)))
      linarith only [hmul]
    have h128_le_C : (128 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hfinal := mul_le_mul_of_nonneg_right h128_le_C (by positivity : 0 ≤ (1 / ϑ ^ 3) * (N / (d : ℝ)) * E)
    linarith only [hcard_NS, h4_le, hfinal]
  -- Case 3: 32 / ϑ ^ 3 < Real.log (Real.log N)
  push Not at hll_small
  have h32_lt_ll : 32 / ϑ < Real.log (Real.log N) := by
    have : 32 / ϑ ≤ 32 / ϑ ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hinvϑ_le3 (by norm_num : (0 : ℝ) ≤ 32)
      have he1 : 32 / ϑ = 32 * (1 / ϑ) := by ring
      have he3 : 32 / ϑ ^ 3 = 32 * (1 / ϑ ^ 3) := by ring
      linarith only [h1, he1, he3]
    exact lt_of_le_of_lt this hll_small
  have hinvϑ_lt_ll : 1 / ϑ ≤ Real.log (Real.log N) / 32 := by
    have : 32 * (1 / ϑ) = 32 / ϑ := by ring
    linarith only [h32_lt_ll, this]
  have hll_le_L : Real.log (Real.log N) ≤ Real.log N := by linarith only [Real.log_le_sub_one_of_pos hLpos]
  let K : ℕ := Nat.ceil (128 / ϑ)
  have hK_ge : 128 / ϑ ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ 128 / ϑ := by
      have : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
      have : 128 / ϑ = 128 * (1 / ϑ) := by ring
      linarith only [‹1 ≤ 1 / ϑ›, this]
    exact_mod_cast this.trans hK_ge
  have hK_le : (K : ℝ) ≤ 129 / ϑ := by
    have h1 : (K : ℝ) < 128 / ϑ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
    have h3 : 128 / ϑ + 1 / ϑ = 129 / ϑ := by ring
    linarith only [h1, h2, h3]
  have hK_le_5L : (K : ℝ) ≤ 5 * Real.log N := by
    have h1 : 129 / ϑ = 129 * (1 / ϑ) := by ring
    linarith only [hK_le, h1, hinvϑ_lt_ll, hll_le_L, hLpos]
  have hNth_pos : 0 < N ^ θ := Real.rpow_pos_of_pos hNpos θ
  have hh_pos : 0 < h := lt_of_lt_of_le hNth_pos hh_lo
  let Hfl : ℕ := Nat.floor h
  have hHfl_le : (Hfl : ℝ) ≤ h := Nat.floor_le hh_pos.le
  have hHfl_gt : h - 1 < (Hfl : ℝ) := Nat.sub_one_lt_floor h
  let grid : ℕ → ℕ := fun r => r * Hfl / K
  have hgrid_0 : grid 0 = 0 := by simp [grid]
  have hgrid_K : grid K = Hfl := by
    dsimp [grid]; exact Nat.mul_div_cancel_left Hfl (by omega)
  have hgrid_mono : ∀ r, grid r ≤ grid (r + 1) := fun r =>
    Nat.div_le_div_right (Nat.mul_le_mul_right Hfl (by omega))
  have hgrid_1_lo : N ^ (θ / 2) ≤ (grid 1 : ℝ) := by
    have h1 : (grid 1 : ℝ) = ((Hfl / K : ℕ) : ℝ) := by simp [grid]
    rw [h1]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    have hdiv_gt : (Hfl : ℝ) / (K : ℝ) - 1 < ((Hfl / K : ℕ) : ℝ) := by
      have ha := Nat.div_add_mod Hfl K
      have hm := Nat.mod_lt Hfl (show 0 < K by omega)
      have hR : (K : ℝ) * ((Hfl / K : ℕ) : ℝ) + ((Hfl % K : ℕ) : ℝ) = (Hfl : ℝ) := by exact_mod_cast ha
      have hmR : ((Hfl % K : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast hm
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hKpos]
      nlinarith only [hR, hmR]
    have hsq : N ^ (θ / 2) * N ^ (θ / 2) = N ^ θ := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hN2_ge1 : 1 ≤ N ^ (θ / 2) := Real.one_le_rpow (by linarith only [hN16]) (by positivity)
    have hmul_le : (N ^ (θ / 2) + 1) * (K : ℝ) + 1 ≤ N ^ θ := by
      have ha : (N ^ (θ / 2) + 1) * (K : ℝ) ≤ (2 * N ^ (θ / 2)) * (5 * Real.log N) :=
        mul_le_mul (by linarith only [hN2_ge1]) hK_le_5L hKpos.le (by positivity)
      have hb : (2 * N ^ (θ / 2)) * (5 * Real.log N) + 1 ≤ N ^ (θ / 2) * (256 * Real.log N + 4) := by
        nlinarith only [hN2_ge1, hLpos]
      have hc : N ^ (θ / 2) * (256 * Real.log N + 4) ≤ N ^ (θ / 2) * N ^ (θ / 2) :=
        mul_le_mul_of_nonneg_left h256L (by positivity)
      linarith only [ha, hb, hc, hsq]
    have hHfl_ge : (N ^ (θ / 2) + 1) * (K : ℝ) ≤ (Hfl : ℝ) := by linarith only [hmul_le, hh_lo, hHfl_gt]
    have hdiv_ge : N ^ (θ / 2) + 1 ≤ (Hfl : ℝ) / (K : ℝ) := (le_div_iff₀ hKpos).mpr hHfl_ge
    linarith only [hdiv_gt, hdiv_ge]
  have hgrid_in : ∀ r, 1 ≤ r → r ≤ K → N ^ (θ / 2) ≤ (grid r : ℝ) ∧ (grid r : ℝ) ≤ 3 * N ^ θ := by
    intro r hr1 hrK
    have hlo : grid 1 ≤ grid r := Nat.div_le_div_right (Nat.mul_le_mul_right Hfl hr1)
    have hhi : grid r ≤ grid K := Nat.div_le_div_right (Nat.mul_le_mul_right Hfl hrK)
    rw [hgrid_K] at hhi
    exact ⟨hgrid_1_lo.trans (by exact_mod_cast hlo),
      (Nat.cast_le (α := ℝ).mpr hhi).trans (hHfl_le.trans (by linarith only [hh_hi, hNth_pos]))⟩
  let zfun : ℕ → ℕ := fun H => Nat.log 4 (PB H / d)
  let z0 : ℕ := zfun (grid 1)
  have hz0_le_zr : ∀ r, 1 ≤ r → z0 ≤ zfun (grid r) := by
    intro r hr1
    have h1 : grid 1 ≤ grid r := Nat.div_le_div_right (Nat.mul_le_mul_right Hfl hr1)
    have h2 : PB (grid 1) ≤ PB (grid r) :=
      Nat.pow_le_pow_left (Nat.log_mono_right (by omega)) Mexp
    exact Nat.log_mono_right (Nat.div_le_div_right h2)
  let X : ℕ := KcSpe.kX N
  have hXeq : X = 4 * Nn := rfl
  have hX_le_4N : (X : ℝ) ≤ 4 * N := by
    have : (X : ℝ) = 4 * (Nn : ℝ) := by dsimp [X, KcSpe.kX, Nn]; push_cast; ring
    linarith only [this, hNn_le]
  have hX_ge_N : N ≤ (X : ℝ) := by
    have : (X : ℝ) = 4 * (Nn : ℝ) := by dsimp [X, KcSpe.kX, Nn]; push_cast; ring
    linarith only [this, hNn_gt, hN16]
  have hlX_ge_ll : Real.log (Real.log N) ≤ Real.log (X : ℝ) :=
    hll_le_L.trans (Real.log_le_log hNpos hX_ge_N)
  have h1_le_ϑh : (1 : ℝ) ≤ (ϑ / 128) * h := by
    have h1 : 128 / ϑ ≤ 4 * Real.log (Real.log N) := by
      have : 128 / ϑ = 4 * (32 / ϑ) := by ring
      linarith only [h32_lt_ll, this]
    have h2 : 4 * Real.log (Real.log N) ≤ N ^ θ := by
      have hsq : N ^ (θ / 2) ≤ N ^ θ :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hN16]) (by linarith only [hθ0])
      linarith only [h256L, hll_le_L, hLpos, hsq]
    have h3 : 128 / ϑ ≤ h := (h1.trans h2).trans hh_lo
    have h4 := (div_le_iff₀ hϑ0).mp h3
    linarith only [h4]
  -- Define bad sets on NS_big
  let S2of : ℕ → Finset (Finset ℕ) := fun H =>
    ((GoldbachDensity.primesThrough (PB H) \
      (GoldbachDensity.primesThrough (zfun H) ∪ d.primeFactors)).powerset).filter
      (fun s2 => s2.Nonempty ∧ GoldbachDensity.modulusOf s2 ≤ PB H)
  let badRm : ℕ → Finset ℕ := fun r =>
    NS_big.filter (fun n => ‖(KcSpe.kRm (grid r) n : ℂ) - KcSpe.kMm (PB (grid r)) (grid r) n‖ > (ϑ / 32) * h)
  let badRp : ℕ → Finset ℕ := fun r =>
    NS_big.filter (fun n => ‖(KcSpe.kRp (grid r) n : ℂ) - KcSpe.kMp (PB (grid r)) (grid r) n‖ > (ϑ / 32) * h)
  let badD : ℕ → Finset ℕ := fun r =>
    NS_big.filter (fun n =>
      (∑ s2 ∈ S2of (grid r), ∏ p ∈ s2, |GoldbachDensity.localTerm n p|) > ϑ / 96)
  let badF : Finset ℕ :=
    NS_big.filter (fun n =>
      (∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p ∧ ¬ (p ∣ d)),
        1 / ((p : ℝ) - 2)) > ϑ / 32)
  -- Bound badRm r, badRp r, badD r for 1 ≤ r ≤ K
  have hbad_r_bound : ∀ r ∈ Finset.Icc 1 K,
      ((badRm r).card : ℝ) + ((badRp r).card : ℝ) + ((badD r).card : ℝ) ≤
        (8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E := by
    intro r hr
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrK⟩
    obtain ⟨hHr_lo, hHr_hi⟩ := hgrid_in r hr1 hrK
    set Hr : ℕ := grid r
    set Pr : ℕ := PB Hr
    set zr : ℕ := zfun Hr
    obtain ⟨hPr1, hHr2, h10Hr, hd_le_Pr, hdPr_le, hzr3, hzr_ll, hvar_r⟩ :=
      hvar N d hNvN hd1 hdA Hr hHr_lo hHr_hi
    have hHr_le_h : (Hr : ℝ) ≤ h := by
      have : Hr ≤ Hfl := by
        have hhi : grid r ≤ grid K := Nat.div_le_div_right (Nat.mul_le_mul_right Hfl hrK)
        rwa [hgrid_K] at hhi
      exact (Nat.cast_le (α := ℝ).mpr this).trans hHfl_le
    have hNS_sub_I : NS_big ⊆ Finset.Icc (Nn + 1) (2 * Nn + 1) := Finset.filter_subset _ _
    have hmark_R : ∀ (Rfun : ℕ → ℝ) (Mfun : ℕ → ℂ),
        (∑ n ∈ Finset.Icc (Nn + 1) (2 * Nn + 1), ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 ≤
          Cv * ((X : ℝ) / (d : ℝ)) * (Hr : ℝ) ^ 2 / Real.log (X : ℝ)) →
        ((NS_big.filter (fun n => ‖(Rfun n : ℂ) - Mfun n‖ > (ϑ / 32) * h)).card : ℝ) ≤
          4096 * Cv * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E := by
      intro Rfun Mfun hsum_bound
      let Bset := NS_big.filter (fun n => ‖(Rfun n : ℂ) - Mfun n‖ > (ϑ / 32) * h)
      have hmark : (Bset.card : ℝ) * ((ϑ / 32) * h) ^ 2 ≤
          Cv * ((X : ℝ) / (d : ℝ)) * (Hr : ℝ) ^ 2 / Real.log (X : ℝ) := by
        calc
          (Bset.card : ℝ) * ((ϑ / 32) * h) ^ 2 = ∑ _n ∈ Bset, ((ϑ / 32) * h) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ Bset, ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 := Finset.sum_le_sum fun n hn =>
                pow_le_pow_left₀ (by positivity) (Finset.mem_filter.mp hn).2.le 2
          _ ≤ ∑ n ∈ Finset.Icc (Nn + 1) (2 * Nn + 1), ‖(Rfun n : ℂ) - Mfun n‖ ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hNS_sub_I)
                  fun _ _ _ => sq_nonneg _
          _ ≤ Cv * ((X : ℝ) / (d : ℝ)) * (Hr : ℝ) ^ 2 / Real.log (X : ℝ) := hsum_bound
      have hrhs : Cv * ((X : ℝ) / (d : ℝ)) * (Hr : ℝ) ^ 2 / Real.log (X : ℝ) ≤
          Cv * (4 * N / (d : ℝ)) * h ^ 2 / Real.log (Real.log N) := by
        have hnum : Cv * ((X : ℝ) / (d : ℝ)) * (Hr : ℝ) ^ 2 ≤ Cv * (4 * N / (d : ℝ)) * h ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hX_le_4N hd_pos.le) hCv.le)
            (pow_le_pow_left₀ (Nat.cast_nonneg Hr) hHr_le_h 2) (sq_nonneg _) (by positivity)
        exact (div_le_div_of_nonneg_right hnum (lt_of_lt_of_le hll_pos hlX_ge_ll).le).trans
          (div_le_div_of_nonneg_left (by positivity) hll_pos hlX_ge_ll)
      have hle := hmark.trans hrhs
      have hden_pos : 0 < ((ϑ / 32) * h) ^ 2 := by positivity
      have hdiv := (le_div_iff₀ hden_pos).mpr hle
      refine hdiv.trans_eq ?_
      rw [hE_eq]; field_simp [hϑ0.ne', hh_pos.ne', hd_pos.ne', hll_pos.ne']; ring
    have hRm_cnt : ((badRm r).card : ℝ) ≤ 4096 * Cv * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E :=
      hmark_R (KcSpe.kRm Hr) (KcSpe.kMm Pr Hr)
        ((KcSpe.final_sum_minus Hr X Pr Nn hXeq h10Hr hNn1).trans hvar_r)
    have hRp_cnt : ((badRp r).card : ℝ) ≤ 4096 * Cv * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E :=
      hmark_R (KcSpe.kRp Hr) (KcSpe.kMp Pr Hr)
        ((KcSpe.final_sum_plus Hr X Pr Nn hXeq h10Hr hNn1).trans hvar_r)
    have hD_cnt : ((badD r).card : ℝ) ≤ 1536 * Real.exp 4 * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E := by
      have hzr_le_Pr : zr ≤ Pr := (Nat.log_le_self 4 (Pr / d)).trans (Nat.div_le_self Pr d)
      have hDsum := ap_singular_tail_sum Nn d Pr zr a hd1 hzr3 hzr_le_Pr hdPr_le
      have hmark : ((badD r).card : ℝ) * (ϑ / 96) ≤
          8 * Real.exp 4 * ((Nn : ℝ) + 1) / ((d : ℝ) * (zr : ℝ)) := by
        calc
          ((badD r).card : ℝ) * (ϑ / 96) = ∑ _n ∈ badD r, (ϑ / 96) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ n ∈ badD r, ∑ s2 ∈ S2of Hr, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| :=
                Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
          _ ≤ ∑ n ∈ NS_big, ∑ s2 ∈ S2of Hr, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
          _ ≤ 8 * Real.exp 4 * ((Nn : ℝ) + 1) / ((d : ℝ) * (zr : ℝ)) := hDsum
      have hzr_pos : (0 : ℝ) < (zr : ℝ) := lt_of_lt_of_le hll_pos hzr_ll
      have hNn1_2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
      have h1 : 8 * Real.exp 4 * ((Nn : ℝ) + 1) / ((d : ℝ) * (zr : ℝ)) ≤
          16 * Real.exp 4 * (N / (d : ℝ)) * E := by
        have ha : 8 * Real.exp 4 * ((Nn : ℝ) + 1) / ((d : ℝ) * (zr : ℝ)) ≤
            8 * Real.exp 4 * (2 * N) / ((d : ℝ) * Real.log (Real.log N)) := by
          have hb := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNn1_2N (by positivity : 0 ≤ 8 * Real.exp 4)) (by positivity : 0 ≤ (d : ℝ) * (zr : ℝ))
          have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * Real.exp 4 * (2 * N))
            (by positivity : 0 < (d : ℝ) * Real.log (Real.log N))
            (mul_le_mul_of_nonneg_left hzr_ll hd_pos.le)
          exact hb.trans hc
        refine ha.trans_eq ?_; rw [hE_eq]; ring
      have h2 := (le_div_iff₀ (by positivity : 0 < ϑ / 96)).mpr (hmark.trans h1)
      have h3 : 16 * Real.exp 4 * (N / (d : ℝ)) * E / (ϑ / 96) =
          1536 * Real.exp 4 * (1 / ϑ) * (N / (d : ℝ)) * E := by field_simp [hϑ0.ne']; ring
      rw [h3] at h2
      have h1ϑ2 : 1 / ϑ ≤ 1 / ϑ ^ 2 := by
        have : 1 ≤ 1 / ϑ := (one_le_div hϑ0).mpr hϑ1
        have : 1 / ϑ ≤ (1 / ϑ) ^ 2 := le_self_pow₀ this (by norm_num)
        rwa [one_div_pow] at this
      have h4 : 1536 * Real.exp 4 * (1 / ϑ) * (N / (d : ℝ)) * E ≤
          1536 * Real.exp 4 * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E := by gcongr
      exact h2.trans h4
    have hsum_eq : (8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E =
        4096 * Cv * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E +
        4096 * Cv * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E +
        1536 * Real.exp 4 * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E := by ring
    linarith only [hRm_cnt, hRp_cnt, hD_cnt, hsum_eq]
  -- Bound badF
  have hbadF_cnt : ((badF).card : ℝ) ≤ 512 * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
    obtain ⟨hH1_lo, hH1_hi⟩ := hgrid_in 1 le_rfl hK1
    obtain ⟨_, _, _, _, _, hz03, hz0_ll, _⟩ := hvar N d hNvN hd1 hdA (grid 1) hH1_lo hH1_hi
    have hdz_le : d * z0 * (Nat.log 2 (2 * Nn + 1) + 1) ≤ Nn + 1 := by
      have hdz0 : d * z0 ≤ PB (grid 1) :=
        (Nat.mul_le_mul_left d (Nat.log_le_self 4 (PB (grid 1) / d))).trans (Nat.mul_div_le (PB (grid 1)) d)
      have hPB1_up : (PB (grid 1) : ℝ) ≤ (3 * Real.log N) ^ Mexp := by
        let m : ℕ := Nat.log 2 (grid 1 + 2)
        have h1 : (2 : ℝ) ^ m ≤ (grid 1 : ℝ) + 2 := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : grid 1 + 2 ≠ 0)
        have h2 : (grid 1 : ℝ) + 2 ≤ N ^ 2 := by
          have : N ^ θ ≤ N := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by linarith only [hN16]) hθ2.le
          nlinarith only [hH1_hi, this, hN16]
        have h3 : (m : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
          calc (m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m) := by rw [Real.log_pow]
            _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h1.trans h2)
            _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
        have hl2 := Real.log_two_gt_d9
        have hm : (m : ℝ) ≤ 3 * Real.log N := by nlinarith only [h3, hl2, Nat.cast_nonneg (α := ℝ) m]
        dsimp [PB]; push_cast; exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm Mexp
      have hlog2N : ((Nat.log 2 (2 * Nn + 1) + 1 : ℕ) : ℝ) ≤ 4 * Real.log N := by
        let m2 : ℕ := Nat.log 2 (2 * Nn + 1)
        have h1 : (2 : ℝ) ^ m2 ≤ 2 * (Nn : ℝ) + 1 := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * Nn + 1 ≠ 0)
        have h2 : 2 * (Nn : ℝ) + 1 ≤ N ^ 2 := by nlinarith only [hNn_le, hN16]
        have h3 : (m2 : ℝ) * Real.log 2 ≤ 2 * Real.log N := by
          calc (m2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ m2) := by rw [Real.log_pow]
            _ ≤ Real.log (N ^ 2) := Real.log_le_log (by positivity) (h1.trans h2)
            _ = 2 * Real.log N := by rw [Real.log_pow]; push_cast; ring
        have hl2 := Real.log_two_gt_d9
        have hm2 : (m2 : ℝ) ≤ 3 * Real.log N := by nlinarith only [h3, hl2, Nat.cast_nonneg (α := ℝ) m2]
        have hL1 : 1 ≤ Real.log N := by linarith only [hll1, hll_le_L]
        push_cast; linarith only [hm2, hL1]
      have hprodR : ((d * z0 * (Nat.log 2 (2 * Nn + 1) + 1) : ℕ) : ℝ) ≤ ((Nn + 1 : ℕ) : ℝ) := by
        have h1 : ((d * z0 : ℕ) : ℝ) ≤ (3 * Real.log N) ^ Mexp :=
          (Nat.cast_le (α := ℝ).mpr hdz0).trans hPB1_up
        have h2 : ((d * z0 : ℕ) : ℝ) * ((Nat.log 2 (2 * Nn + 1) + 1 : ℕ) : ℝ) ≤
            (3 * Real.log N) ^ Mexp * (4 * Real.log N) :=
          mul_le_mul h1 hlog2N (Nat.cast_nonneg _) (by positivity)
        have h3 : N ≤ ((Nn + 1 : ℕ) : ℝ) := by push_cast; linarith only [hNn_gt]
        push_cast at h1 h2 h3 ⊢
        linarith only [h2, hPM_N, h3]
      exact_mod_cast hprodR
    have hFsum := ap_big_prime_sum Nn d z0 a hd1 hz03 h4d_le hdz_le
    have hmark : ((badF).card : ℝ) * (ϑ / 32) ≤ 8 * ((Nn : ℝ) + 1) / ((d : ℝ) * (z0 : ℝ)) := by
      calc
        ((badF).card : ℝ) * (ϑ / 32) = ∑ _n ∈ badF, (ϑ / 32) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ badF, ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p ∧ ¬ (p ∣ d)),
              1 / ((p : ℝ) - 2) := Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
        _ ≤ ∑ n ∈ NS_big, ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p ∧ ¬ (p ∣ d)),
              1 / ((p : ℝ) - 2) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
                Finset.sum_nonneg fun p hp => by
                  have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                  apply div_nonneg zero_le_one; linarith only [hp2]
        _ ≤ 8 * ((Nn : ℝ) + 1) / ((d : ℝ) * (z0 : ℝ)) := hFsum
    have hNn1_2N : (Nn : ℝ) + 1 ≤ 2 * N := by linarith only [hNn_le, hN16]
    change Real.log (Real.log N) ≤ (z0 : ℝ) at hz0_ll
    have hz0_pos : (0 : ℝ) < (z0 : ℝ) := lt_of_lt_of_le hll_pos hz0_ll
    have h1 : 8 * ((Nn : ℝ) + 1) / ((d : ℝ) * (z0 : ℝ)) ≤ 16 * (N / (d : ℝ)) * E := by
      have ha : 8 * ((Nn : ℝ) + 1) / ((d : ℝ) * (z0 : ℝ)) ≤
          8 * (2 * N) / ((d : ℝ) * Real.log (Real.log N)) := by
        have hb := div_le_div_of_nonneg_right
          (show 8 * ((Nn : ℝ) + 1) ≤ 8 * (2 * N) by linarith only [hNn1_2N])
          (by positivity : 0 ≤ (d : ℝ) * (z0 : ℝ))
        have hc := div_le_div_of_nonneg_left (by positivity : 0 ≤ 8 * (2 * N))
          (by positivity : 0 < (d : ℝ) * Real.log (Real.log N))
          (mul_le_mul_of_nonneg_left hz0_ll hd_pos.le)
        exact hb.trans hc
      refine ha.trans_eq ?_; rw [hE_eq]; ring
    have h2 := (le_div_iff₀ (by positivity : 0 < ϑ / 32)).mpr (hmark.trans h1)
    have h3 : 16 * (N / (d : ℝ)) * E / (ϑ / 32) = 512 * (1 / ϑ) * (N / (d : ℝ)) * E := by
      field_simp [hϑ0.ne']; ring
    rw [h3] at h2
    have h4 : 512 * (1 / ϑ) * (N / (d : ℝ)) * E ≤ 512 * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by gcongr
    exact h2.trans h4
  -- Union of all bad sets
  let BadAll : Finset ℕ := ((Finset.Icc 1 K).biUnion (fun r => badRm r ∪ badRp r ∪ badD r)) ∪ badF
  have hBadAll_card : (BadAll.card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
    have hnat : BadAll.card ≤
        (∑ r ∈ Finset.Icc 1 K, ((badRm r).card + (badRp r).card + (badD r).card)) + badF.card := by
      calc
        BadAll.card ≤ ((Finset.Icc 1 K).biUnion (fun r => badRm r ∪ badRp r ∪ badD r)).card + badF.card :=
          Finset.card_union_le _ _
        _ ≤ (∑ r ∈ Finset.Icc 1 K, (badRm r ∪ badRp r ∪ badD r).card) + badF.card :=
          Nat.add_le_add_right Finset.card_biUnion_le _
        _ ≤ _ := Nat.add_le_add_right (Finset.sum_le_sum fun r _ =>
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
    have hR : (BadAll.card : ℝ) ≤
        (∑ r ∈ Finset.Icc 1 K, (((badRm r).card : ℝ) + ((badRp r).card : ℝ) + ((badD r).card : ℝ))) +
          ((badF).card : ℝ) := by exact_mod_cast hnat
    have hsum_le :
        (∑ r ∈ Finset.Icc 1 K, (((badRm r).card : ℝ) + ((badRp r).card : ℝ) + ((badD r).card : ℝ))) ≤
        (K : ℝ) * ((8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E) := by
      calc
        _ ≤ ∑ _r ∈ Finset.Icc 1 K, ((8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E) :=
              Finset.sum_le_sum hbad_r_bound
        _ = ((Finset.Icc 1 K).card : ℝ) * ((8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = (K : ℝ) * _ := by rw [Nat.card_Icc]; simp
    have hK_mul :
        (K : ℝ) * ((8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E) ≤
        129 * (8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by
      have h1 := mul_le_mul_of_nonneg_right hK_le (by positivity :
        0 ≤ (8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 2) * (N / (d : ℝ)) * E)
      refine h1.trans_eq ?_; ring
    have hCeq : Cmain * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E =
        129 * (8192 * Cv + 1536 * Real.exp 4) * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E +
        512 * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E := by dsimp [Cmain]; ring
    have hCmain_le_C : Cmain ≤ C := le_max_right _ _
    have hC_step := mul_le_mul_of_nonneg_right hCmain_le_C (by positivity : 0 ≤ (1 / ϑ ^ 3) * (N / (d : ℝ)) * E)
    linarith only [hR, hsum_le, hK_mul, hbadF_cnt, hCeq, hC_step]
  -- Show target filter ⊆ BadAll
  have hsub_bad : NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧
      (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
        ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
         (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))));
       (|(∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (n - t)) - (hi - lo) * KcSq.kS n| > ϑ * h * KcSq.kS n ∨
        |(∑ t ∈ TS, KcSpe.kw t * KcSpe.kw (n + t)) - (hi - lo) * KcSq.kS n| > ϑ * h * KcSq.kS n))) ⊆ BadAll := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnNS, lo, hi, lc, rc, hlo0, hlohi, hhi_le, hdev⟩
    have hn_big : n ∈ NS_big := hNS_sub_big hnNS
    rcases Finset.mem_filter.mp hn_big with ⟨hnI, heven, _⟩
    have hn_pos : 0 < n := by have := (Finset.mem_Icc.mp hnI).1; omega
    have hS1 : 1 ≤ KcSq.kS n := KcSpe.kS_ge_one n
    have hSpos : 0 < KcSq.kS n := lt_of_lt_of_le zero_lt_one hS1
    by_contra hnBad
    have hnot_r : ∀ r, 1 ≤ r → r ≤ K → n ∉ badRm r ∧ n ∉ badRp r ∧ n ∉ badD r := by
      intro r hr1 hrK
      have hnot_u : n ∉ badRm r ∪ badRp r ∪ badD r := fun hm =>
        hnBad (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrK⟩, hm⟩))
      simp only [Finset.mem_union, not_or] at hnot_u
      exact ⟨hnot_u.1.1, hnot_u.1.2, hnot_u.2⟩
    have hnotF : n ∉ badF := fun hm => hnBad (Finset.mem_union_right _ hm)
    have hf0_le : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => z0 < p ∧ ¬ (p ∣ d)),
        1 / ((p : ℝ) - 2) ≤ ϑ / 32 := by
      by_contra hlt; exact hnotF (Finset.mem_filter.mpr ⟨hn_big, lt_of_not_ge hlt⟩)
    -- Pointwise bound at every grid point r ∈ {0, ..., K}
    have hgood_r : ∀ r ≤ K,
        |KcSpe.kRm (grid r) n - (grid r : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * h * KcSq.kS n ∧
        |KcSpe.kRp (grid r) n - (grid r : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * h * KcSq.kS n := by
      intro r hrK
      by_cases hr0 : r = 0
      · subst hr0
        rw [hgrid_0, kRm_zero, kRp_zero]; simp only [Nat.cast_zero, zero_mul, sub_self, abs_zero]
        exact ⟨by positivity, by positivity⟩
      · have hr1 : 1 ≤ r := by omega
        obtain ⟨hHr_lo, hHr_hi⟩ := hgrid_in r hr1 hrK
        set Hr : ℕ := grid r
        set Pr : ℕ := PB Hr
        set zr : ℕ := zfun Hr
        obtain ⟨hPr1, hHr2, h10Hr, hd_le_Pr, _, hzr3, hzr_ll, _⟩ := hvar N d hNvN hd1 hdA Hr hHr_lo hHr_hi
        obtain ⟨hnm, hnp, hnd⟩ := hnot_r r hr1 hrK
        have hrm : ‖(KcSpe.kRm Hr n : ℂ) - KcSpe.kMm Pr Hr n‖ ≤ (ϑ / 32) * h := by
          by_contra hlt; exact hnm (Finset.mem_filter.mpr ⟨hn_big, lt_of_not_ge hlt⟩)
        have hrp : ‖(KcSpe.kRp Hr n : ℂ) - KcSpe.kMp Pr Hr n‖ ≤ (ϑ / 32) * h := by
          by_contra hlt; exact hnp (Finset.mem_filter.mpr ⟨hn_big, lt_of_not_ge hlt⟩)
        have hdi : ∑ s2 ∈ S2of Hr, ∏ p ∈ s2, |GoldbachDensity.localTerm n p| ≤ ϑ / 96 := by
          by_contra hlt; exact hnd (Finset.mem_filter.mpr ⟨hn_big, lt_of_not_ge hlt⟩)
        have hHr_lt_n : Hr < n := by have := (Finset.mem_Icc.mp hnI).1; omega
        obtain ⟨hmm, hmp⟩ := hmod Pr Hr n hPr1 hHr2 hHr_lt_n
        have herr_mod := hmod_err N Hr hNmN hHr_lo hHr_hi
        have hHr_le_h : (Hr : ℝ) ≤ h := by
          have : Hr ≤ Hfl := by
            have hhi : grid r ≤ grid K := Nat.div_le_div_right (Nat.mul_le_mul_right Hfl hrK)
            rwa [hgrid_K] at hhi
          exact (Nat.cast_le (α := ℝ).mpr this).trans hHfl_le
        have hmod_le : Cm * (Pr : ℝ) ^ 2 * Real.sqrt (Hr : ℝ) * (Real.log (2 * (Pr : ℝ) * (Hr : ℝ))) ^ 2 ≤
            (ϑ / 32) * h := by
          have hnn : 0 ≤ Cm * (Pr : ℝ) ^ 2 * Real.sqrt (Hr : ℝ) * (Real.log (2 * (Pr : ℝ) * (Hr : ℝ))) ^ 2 := by
            positivity
          have h1 : Cm * (Pr : ℝ) ^ 2 * Real.sqrt (Hr : ℝ) * (Real.log (2 * (Pr : ℝ) * (Hr : ℝ))) ^ 2 * (32 / ϑ) ≤
              (Hr : ℝ) / 512 :=
            (mul_le_mul_of_nonneg_left h32_lt_ll.le hnn).trans herr_mod
          have h2 := mul_le_mul_of_nonneg_right h1 hϑ0.le
          have h3 : (32 / ϑ) * ϑ = 32 := by field_simp [hϑ0.ne']
          have h4 : Cm * (Pr : ℝ) ^ 2 * Real.sqrt (Hr : ℝ) * (Real.log (2 * (Pr : ℝ) * (Hr : ℝ))) ^ 2 *
              (32 / ϑ) * ϑ =
              32 * (Cm * (Pr : ℝ) ^ 2 * Real.sqrt (Hr : ℝ) * (Real.log (2 * (Pr : ℝ) * (Hr : ℝ))) ^ 2) := by
            rw [mul_assoc, h3]; ring
          rw [h4] at h2
          have h5 : ((Hr : ℝ) / 512) * ϑ ≤ ϑ * h := by nlinarith only [hHr_le_h, hϑ0, hh_pos]
          linarith only [h2, h5]
        have hfr : ∑ p ∈ (n.primeFactors.filter (fun p => 2 < p)).filter (fun p => zr < p ∧ ¬ (p ∣ d)),
            1 / ((p : ℝ) - 2) ≤ ϑ / 32 := by
          have hz0r : z0 ≤ zr := hz0_le_zr r hr1
          refine le_trans ?_ hf0_le
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [Finset.mem_filter] at hp ⊢
            exact ⟨hp.1, by omega, hp.2.2⟩
          · intro p hp _
            have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            apply div_nonneg zero_le_one; linarith only [hp2]
        have hd_le_Pr' : d ≤ Pr := hd_le_Pr
        have h4zd : 4 ^ zr * d ≤ Pr := by
          have hdiv_ne : Pr / d ≠ 0 := by
            have : 1 ≤ Pr / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hd_le_Pr'])
            omega
          exact (Nat.mul_le_mul_right d (Nat.pow_log_le_self 4 hdiv_ne)).trans (Nat.div_mul_le_self Pr d)
        have htr_r := singular_close_AP n d Pr zr ϑ hn_pos heven hd1 hzr3 hd_le_Pr h4zd hϑ0 hϑ1
          (h32_lt_ll.le.trans hzr_ll) hdi hfr
        rw [← KcSpe.sp_eq_truncated Pr n hn_pos] at htr_r
        have hstep_re : ∀ (Rval : ℝ) (Mval : ℂ),
            ‖(Rval : ℂ) - Mval‖ ≤ (ϑ / 32) * h →
            ‖Mval - (Hr : ℂ) * KcSpe.kSp Pr n‖ ≤ (ϑ / 32) * h →
            |Rval - (Hr : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * h * KcSq.kS n := by
          intro Rval Mval h1 h2
          have htri : ‖(Rval : ℂ) - (Hr : ℂ) * KcSpe.kSp Pr n‖ ≤ (ϑ / 16) * h := by
            have : (Rval : ℂ) - (Hr : ℂ) * KcSpe.kSp Pr n =
                ((Rval : ℂ) - Mval) + (Mval - (Hr : ℂ) * KcSpe.kSp Pr n) := by ring
            rw [this]
            exact (norm_add_le _ _).trans (by linarith only [h1, h2])
          have hre : |Rval - (Hr : ℝ) * (KcSpe.kSp Pr n).re| ≤ (ϑ / 16) * h := by
            have heq : ((Rval : ℂ) - (Hr : ℂ) * KcSpe.kSp Pr n).re = Rval - (Hr : ℝ) * (KcSpe.kSp Pr n).re := by simp
            rw [← heq]
            exact (Complex.abs_re_le_norm _).trans htri
          have h2' : |(Hr : ℝ) * (KcSpe.kSp Pr n).re - (Hr : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 16) * h * KcSq.kS n := by
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg Hr)]
            have ha := mul_le_mul_of_nonneg_left htr_r (Nat.cast_nonneg (α := ℝ) Hr)
            have hb := mul_le_mul_of_nonneg_right hHr_le_h (by positivity : 0 ≤ (3 * ϑ / 16) * KcSq.kS n)
            linarith only [ha, hb]
          have h3' := abs_sub_le Rval ((Hr : ℝ) * (KcSpe.kSp Pr n).re) ((Hr : ℝ) * KcSq.kS n)
          have hϑh : (ϑ / 16) * h ≤ (ϑ / 16) * h * KcSq.kS n := by
            have : 0 ≤ (ϑ / 16) * h := by positivity
            nlinarith only [this, hS1]
          linarith only [h3', hre, h2', hϑh]
        exact ⟨hstep_re _ _ hrm (hmm.trans hmod_le), hstep_re _ _ hrp (hmp.trans hmod_le)⟩
    -- Pointwise bound at ANY integer x ≤ Hfl via grid bracketing
    have hgood_x : ∀ x ≤ Hfl,
        |KcSpe.kRm x n - (x : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * h * KcSq.kS n ∧
        |KcSpe.kRp x n - (x : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * h * KcSq.kS n := by
      intro x hx
      obtain ⟨j, hjK, hlo_j, hhi_j⟩ := exists_grid_bracket grid K x hK1
        (fun i _ => hgrid_mono i) (by rw [hgrid_0]; exact Nat.zero_le x) (by rwa [hgrid_K])
      have hstep_gap : (grid (j + 1) : ℝ) - (grid j : ℝ) ≤ (ϑ / 64) * h := by
        have hnat := grid_step_le Hfl K j (by omega)
        have hle_j : grid j ≤ grid (j + 1) := hgrid_mono j
        have hsubR : (grid (j + 1) : ℝ) - (grid j : ℝ) ≤ ((Hfl / K : ℕ) : ℝ) + 1 := by
          have hnat2 : grid (j + 1) ≤ grid j + (Hfl / K + 1) := by
            dsimp [grid] at hle_j ⊢; omega
          have hR2 : (grid (j + 1) : ℝ) ≤ (grid j : ℝ) + ((Hfl / K : ℕ) : ℝ) + 1 := by
            have := Nat.cast_le (α := ℝ).mpr hnat2
            push_cast at this; linarith only [this]
          linarith only [hR2]
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
        have hdivR : ((Hfl / K : ℕ) : ℝ) ≤ (Hfl : ℝ) / (K : ℝ) := by
          rw [le_div_iff₀ hKpos]
          exact_mod_cast Nat.div_mul_le_self Hfl K
        have hdiv_le : (Hfl : ℝ) / (K : ℝ) ≤ (ϑ / 128) * h := by
          calc
            (Hfl : ℝ) / (K : ℝ) ≤ h / (K : ℝ) := div_le_div_of_nonneg_right hHfl_le hKpos.le
            _ ≤ h / (128 / ϑ) := div_le_div_of_nonneg_left hh_pos.le (by positivity) hK_ge
            _ = (ϑ / 128) * h := by field_simp [hϑ0.ne']
        linarith only [hsubR, hdivR, hdiv_le, h1_le_ϑh]
      have hx_loR : (grid j : ℝ) ≤ (x : ℝ) := by exact_mod_cast hlo_j
      have hx_hiR : (x : ℝ) ≤ (grid (j + 1) : ℝ) := by exact_mod_cast hhi_j
      obtain ⟨hm_lo, hp_lo⟩ := hgood_r j (by omega)
      obtain ⟨hm_hi, hp_hi⟩ := hgood_r (j + 1) (by omega)
      have hsand : ∀ (Rmid Rlo Rhi : ℝ), Rlo ≤ Rmid → Rmid ≤ Rhi →
          |Rlo - (grid j : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * h * KcSq.kS n →
          |Rhi - (grid (j + 1) : ℝ) * KcSq.kS n| ≤ (ϑ / 4) * h * KcSq.kS n →
          |Rmid - (x : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * h * KcSq.kS n := by
        intro Rmid Rlo Rhi h1 h2 hloB hhiB
        have hub : Rmid - (x : ℝ) * KcSq.kS n ≤ (3 * ϑ / 8) * h * KcSq.kS n := by
          have ha := (abs_le.mp hhiB).2
          have hb : ((grid (j + 1) : ℝ) - (x : ℝ)) * KcSq.kS n ≤ (ϑ / 64) * h * KcSq.kS n :=
            mul_le_mul_of_nonneg_right (by linarith only [hx_loR, hstep_gap]) hSpos.le
          have hc : 0 ≤ ϑ * h * KcSq.kS n := by positivity
          linarith only [h2, ha, hb, hc]
        have hlb : -((3 * ϑ / 8) * h * KcSq.kS n) ≤ Rmid - (x : ℝ) * KcSq.kS n := by
          have ha := (abs_le.mp hloB).1
          have hb : ((x : ℝ) - (grid j : ℝ)) * KcSq.kS n ≤ (ϑ / 64) * h * KcSq.kS n :=
            mul_le_mul_of_nonneg_right (by linarith only [hx_hiR, hstep_gap]) hSpos.le
          have hc : 0 ≤ ϑ * h * KcSq.kS n := by positivity
          linarith only [h1, ha, hb, hc]
        exact abs_le.mpr ⟨hlb, hub⟩
      exact ⟨hsand _ _ _ (kRm_mono hlo_j n) (kRm_mono hhi_j n) hm_lo hm_hi,
        hsand _ _ _ (kRp_mono hlo_j n) (kRp_mono hhi_j n) hp_lo hp_hi⟩
    -- Apply interval_to_Ioc to (lo, hi, lc, rc)
    obtain ⟨a0, b0, hb0_le, hTS_eq, hab_le, hab_lt⟩ := interval_to_Ioc h lo hi lc rc hlo0 hlohi hhi_le
    dsimp only at hdev
    rw [hTS_eq] at hdev
    by_cases hab : a0 ≤ b0
    · rw [sum_Ioc_eq_sub_kRm a0 b0 n hab, sum_Ioc_eq_sub_kRp a0 b0 n hab] at hdev
      obtain ⟨hma, hpa⟩ := hgood_x a0 (hab.trans hb0_le)
      obtain ⟨hmb, hpb⟩ := hgood_x b0 hb0_le
      have hlen_err : |(hi - lo) - ((b0 : ℝ) - (a0 : ℝ))| ≤ (ϑ / 8) * h := by
        have : 0 ≤ ϑ * h := by positivity
        linarith only [hab_le hab, h1_le_ϑh, this]
      have hfin : ∀ (Ra Rb : ℝ),
          |Ra - (a0 : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * h * KcSq.kS n →
          |Rb - (b0 : ℝ) * KcSq.kS n| ≤ (3 * ϑ / 8) * h * KcSq.kS n →
          |(Rb - Ra) - (hi - lo) * KcSq.kS n| ≤ ϑ * h * KcSq.kS n := by
        intro Ra Rb hA' hB'
        have h1 : |(Rb - Ra) - ((b0 : ℝ) - (a0 : ℝ)) * KcSq.kS n| ≤ (3 * ϑ / 4) * h * KcSq.kS n := by
          have heq : (Rb - Ra) - ((b0 : ℝ) - (a0 : ℝ)) * KcSq.kS n =
              (Rb - (b0 : ℝ) * KcSq.kS n) - (Ra - (a0 : ℝ) * KcSq.kS n) := by ring
          rw [heq]
          exact (abs_sub _ _).trans (by linarith only [hA', hB'])
        have h2 : |((b0 : ℝ) - (a0 : ℝ)) * KcSq.kS n - (hi - lo) * KcSq.kS n| ≤ (ϑ / 8) * h * KcSq.kS n := by
          rw [← sub_mul, abs_mul, abs_sub_comm, abs_of_nonneg hSpos.le]
          exact mul_le_mul_of_nonneg_right hlen_err hSpos.le
        have h3 := abs_sub_le (Rb - Ra) (((b0 : ℝ) - (a0 : ℝ)) * KcSq.kS n) ((hi - lo) * KcSq.kS n)
        have h4 : 0 ≤ ϑ * h * KcSq.kS n := by positivity
        linarith only [h3, h1, h2, h4]
      rcases hdev with hdm | hdp
      · exact absurd (hfin _ _ hma hmb) (not_le.mpr hdm)
      · exact absurd (hfin _ _ hpa hpb) (not_le.mpr hdp)
    · have hlt : b0 < a0 := not_le.mp hab
      have hemp : Finset.Ioc a0 b0 = ∅ := Finset.Ioc_eq_empty (not_lt.mpr hlt.le)
      rw [hemp] at hdev
      simp only [Finset.sum_empty, zero_sub, abs_neg] at hdev
      have hhi_lo_nn : 0 ≤ hi - lo := sub_nonneg.mpr hlohi
      have hbound : |(hi - lo) * KcSq.kS n| ≤ ϑ * h * KcSq.kS n := by
        rw [abs_of_nonneg (mul_nonneg hhi_lo_nn hSpos.le)]
        have h1 : hi - lo ≤ ϑ * h := by
          have : 0 ≤ ϑ * h := by positivity
          linarith only [hab_lt hlt, h1_le_ϑh, this]
        exact mul_le_mul_of_nonneg_right h1 hSpos.le
      rcases hdev with hdm | hdp
      · exact absurd hbound (not_le.mpr hdm)
      · exact absurd hbound (not_le.mpr hdp)
  exact (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub_bad)).trans hBadAll_card

end KcPsp

theorem Conjectures.Goldbach.KcDeviationProgressionSmallPrime : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ A : ℝ, 1 ≤ A → ∀ θ : ℝ, 1/6 < θ → θ < 1 → ∃ C : ℝ, 0 < C ∧ ∀ (N h : ℝ), 16 ≤ N → N ^ θ ≤ h → h ≤ 2 * N ^ θ → ∀ (d : ℕ) (a : ℤ), 1 ≤ d → (d : ℝ) ≤ (Real.log N) ^ A → let E := 1 / Real.log (Real.log N); let NS := ((Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n ∧ (d : ℤ) ∣ (n : ℤ) - a)); ∀ ϑ : ℝ, 0 < ϑ → ϑ ≤ 1 → ((NS.filter (fun n : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); (|(∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n| > ϑ * h * S n ∨ |(∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n| > ϑ * h * S n)))).card : ℝ) ≤ C * (1 / ϑ ^ 3) * (N / (d : ℝ)) * E) :=
  KcPsp.main_theorem
