import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments

open Finset BigOperators

namespace FouvryRadziwill

private lemma pairwiseDisjoint_Ioc_of_monotone {f : ℕ → ℕ} (hf : Monotone f) (S : Set ℕ) :
    S.PairwiseDisjoint (fun j => Finset.Ioc (f j) (f (j + 1))) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ioc.mp hn₁
  obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ioc.mp hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : f (j₁ + 1) ≤ f j₂ := hf (Nat.succ_le_of_lt hlt)
    omega
  · have hle : f (j₂ + 1) ≤ f j₁ := hf (Nat.succ_le_of_lt hgt)
    omega

private lemma biUnion_Ioc_eq_Ioc {f : ℕ → ℕ} (hf : Monotone f) (K : ℕ) :
    (Finset.range K).biUnion (fun j => Finset.Ioc (f j) (f (j + 1))) =
      Finset.Ioc (f 0) (f K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    ext n
    simp only [Finset.mem_union, Finset.mem_Ioc]
    have h0K : f 0 ≤ f K := hf (Nat.zero_le K)
    have hKK1 : f K ≤ f (K + 1) := hf (Nat.le_succ K)
    omega

private lemma pairwiseDisjoint_Ioc_of_antitone {g : ℕ → ℕ} (hg : Antitone g) (S : Set ℕ) :
    S.PairwiseDisjoint (fun j => Finset.Ioc (g (j + 1)) (g j)) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro n hn₁ hn₂
  obtain ⟨hlo₁, hhi₁⟩ := Finset.mem_Ioc.mp hn₁
  obtain ⟨hlo₂, hhi₂⟩ := Finset.mem_Ioc.mp hn₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : g j₂ ≤ g (j₁ + 1) := hg (Nat.succ_le_of_lt hlt)
    omega
  · have hle : g j₁ ≤ g (j₂ + 1) := hg (Nat.succ_le_of_lt hgt)
    omega

private lemma card_Ioc_floor_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).card : ℝ) ≤ b - a + 1 := by
  rw [Nat.card_Ioc]
  have hfl_le : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hab
  rw [Nat.cast_sub hfl_le]
  have hb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le (ha.trans hab)
  have ha' : a < (⌊a⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one a
  linarith

private lemma sum_mul_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

private lemma sum_le_sqrt_card_mul_sqrt_sum_sq {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, g i ≤ Real.sqrt (s.card : ℝ) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h := sum_mul_le_sqrt_sum_sq s (fun _ => (1 : ℝ)) g
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using h

private lemma log_ge_one_of_ge_twelve {x : ℝ} (hx : 12 ≤ x) : 1 ≤ Real.log x := by
  have hexp : Real.exp 1 ≤ x := by
    have h := Real.exp_one_lt_d9
    linarith
  have hlog := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at hlog

private lemma regime_bounds {M N x Q ε : ℝ} {a : ℤ}
    (hε : 0 < ε) (h2N : 2 ≤ N) (hNM : N ≤ M) (hxlo : M * N / 2 ≤ x) (hNQ : N ≤ Q)
    (ha1 : 1 ≤ a.natAbs) (hax : (a.natAbs : ℝ) ≤ x / 12)
    (hbranch : (Real.exp ((Real.log x) ^ ε) ≤ N ∧
        N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
      (Real.exp ((Real.log x) ^ ε) ≤ N ∧
        N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
        Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) :
    12 ≤ x ∧ 1 ≤ Real.log x ∧ M ≤ x ∧ N ≤ x ∧ Q ≤ x ∧
      Real.exp ((Real.log x) ^ ε) ≤ N := by
  have hx12 : 12 ≤ x := by
    have ha1R : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha1
    linarith
  have hlog1 : 1 ≤ Real.log x := log_ge_one_of_ge_twelve hx12
  have hMx : M ≤ x := by nlinarith
  have hNx : N ≤ x := hNM.trans hMx
  have hx1 : 1 ≤ x := by linarith
  have hQx : Q ≤ x := by
    rcases hbranch with ⟨_, hNle⟩ | ⟨_, _, hQle⟩
    · have hQpos : 0 < Q := by linarith
      have hQp : 0 < Q ^ ((11 : ℝ) / 12) := Real.rpow_pos_of_pos hQpos _
      have h1 : Q ^ ((11 : ℝ) / 12) ≤ x ^ (((17 : ℝ) / 36) - ε) := by
        have hm := mul_le_mul_of_nonneg_left (h2N.trans hNle) hQp.le
        have hcancel : Q ^ ((11 : ℝ) / 12) * Q ^ (-((11 : ℝ) / 12)) = 1 := by
          rw [← Real.rpow_add hQpos, add_neg_cancel, Real.rpow_zero]
        have heq : Q ^ ((11 : ℝ) / 12) * (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε)) =
            x ^ (((17 : ℝ) / 36) - ε) := by
          rw [← mul_assoc, hcancel, one_mul]
        rw [heq] at hm
        linarith
      have h2 : x ^ (((17 : ℝ) / 36) - ε) ≤ x ^ ((11 : ℝ) / 12) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have h3 : Q ^ ((11 : ℝ) / 12) ≤ x ^ ((11 : ℝ) / 12) := h1.trans h2
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg hQpos.le _) h3
        (by norm_num : (0 : ℝ) ≤ (12 : ℝ) / 11)
      rw [← Real.rpow_mul hQpos.le, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x)] at h4
      have hexp : ((11 : ℝ) / 12) * ((12 : ℝ) / 11) = 1 := by norm_num
      rwa [hexp, Real.rpow_one, Real.rpow_one] at h4
    · calc
        Q ≤ x ^ (((53 : ℝ) / 105) - ε) := hQle
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x := Real.rpow_one x
  have hexpN : Real.exp ((Real.log x) ^ ε) ≤ N := by
    rcases hbranch with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h
  exact ⟨hx12, hlog1, hMx, hNx, hQx, hexpN⟩

private lemma exists_X0_exp_dominates {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) :
    ∃ X₀ : ℝ, 12 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      (Real.log x) ^ B + 1 ≤ Real.exp ((Real.log x) ^ ε) := by
  obtain ⟨C₁, hC₁, hbound⟩ :=
    log_pow_le_const_mul_exp_log_rpow hε (by norm_num : (0 : ℝ) < 1 / 2) hB
  set T : ℝ := max 1 (2 * Real.log (2 * C₁))
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set X₀ : ℝ := max 12 (Real.exp (T ^ (1 / ε)))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx12 : 12 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hlog1 : 1 ≤ Real.log x := log_ge_one_of_ge_twelve hx12
  have hlog_ge : T ^ (1 / ε) ≤ Real.log x := by
    have h1 : Real.exp (T ^ (1 / ε)) ≤ x := (le_max_right _ _).trans hx
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hT_le : T ≤ (Real.log x) ^ ε := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hT_pos.le _) hlog_ge hε.le
    rw [← Real.rpow_mul hT_pos.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h1
    exact h1
  have h2C₁_le : 2 * C₁ ≤ Real.exp ((1 / 2 : ℝ) * (Real.log x) ^ ε) := by
    have h1 : Real.log (2 * C₁) ≤ (1 / 2 : ℝ) * (Real.log x) ^ ε := by
      have h2 : 2 * Real.log (2 * C₁) ≤ T := le_max_right _ _
      linarith
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (by positivity)] at h2
  have hone_le : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlog1 hB
  have hstep := hbound x hx2
  calc
    (Real.log x) ^ B + 1
      ≤ 2 * (Real.log x) ^ B := by linarith
    _ ≤ 2 * (C₁ * Real.exp ((1 / 2 : ℝ) * (Real.log x) ^ ε)) := by linarith
    _ = (2 * C₁) * Real.exp ((1 / 2 : ℝ) * (Real.log x) ^ ε) := by ring
    _ ≤ Real.exp ((1 / 2 : ℝ) * (Real.log x) ^ ε) *
          Real.exp ((1 / 2 : ℝ) * (Real.log x) ^ ε) :=
        mul_le_mul_of_nonneg_right h2C₁_le (Real.exp_pos _).le
    _ = Real.exp ((Real.log x) ^ ε) := by
        rw [← Real.exp_add]
        congr 1
        ring

private lemma tau_le_self {m : ℕ} (hm : 1 ≤ m) : tau m ≤ (m : ℝ) := by
  unfold tau
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdm (by omega), Nat.le_of_dvd (by omega) hdm⟩
  have hcard : m.divisors.card ≤ m := by
    calc
      m.divisors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  exact_mod_cast hcard

private lemma primeSet_card_le {Q : ℝ} (hQ : 0 ≤ Q) (a : ℤ) :
    ((primeSet Q a).card : ℝ) ≤ 2 * Q := by
  have hsub : primeSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro p hp
    obtain ⟨hpI, hpp, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨hpp.one_le, (Finset.mem_Icc.mp hpI).2⟩
  have hcard : (primeSet Q a).card ≤ ⌊2 * Q⌋₊ := by
    calc
      (primeSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hsub
      _ = ⌊2 * Q⌋₊ := by simp
  calc
    ((primeSet Q a).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * Q := Nat.floor_le (by linarith)

private lemma sum_inv_totient_primeSet_le {Q : ℝ} (hQ : 2 ≤ Q) (a : ℤ) :
    ∑ p ∈ primeSet Q a, (1 / (Nat.totient p : ℝ)) ≤ 8 := by
  have hQpos : 0 < Q := by linarith
  have hterm : ∀ p ∈ primeSet Q a, 1 / (Nat.totient p : ℝ) ≤ 4 / Q := by
    intro p hp
    obtain ⟨hpI, hpp, _⟩ := Finset.mem_filter.mp hp
    have hphi : Nat.totient p = p - 1 := Nat.totient_prime hpp
    have hp2 : 2 ≤ p := hpp.two_le
    have hphi_ge : Q / 4 ≤ (Nat.totient p : ℝ) := by
      rw [hphi, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      by_cases hQ4 : Q < 4
      · have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        linarith
      · push Not at hQ4
        have hfl_le : ⌊Q⌋₊ ≤ p := (Finset.mem_Icc.mp hpI).1
        have hfl_leR : (⌊Q⌋₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hfl_le
        have hQlt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
        linarith
    have hdiv : 1 / (Nat.totient p : ℝ) ≤ 1 / (Q / 4) :=
      one_div_le_one_div_of_le (by positivity) hphi_ge
    have heq : 1 / (Q / 4) = 4 / Q := by field_simp
    linarith
  calc
    ∑ p ∈ primeSet Q a, (1 / (Nat.totient p : ℝ))
      ≤ ∑ _p ∈ primeSet Q a, (4 / Q) := Finset.sum_le_sum hterm
    _ = ((primeSet Q a).card : ℝ) * (4 / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * (4 / Q) :=
        mul_le_mul_of_nonneg_right (primeSet_card_le (by linarith) a) (by positivity)
    _ = 8 := by field_simp; ring

private lemma card_primeSet_dvd_le {Q x : ℝ} {a : ℤ} {m n : ℕ}
    (hx12 : 12 ≤ x) (hax : (a.natAbs : ℝ) ≤ x / 12)
    (hlo : x < ((m * n : ℕ) : ℝ)) (hhi : ((m * n : ℕ) : ℝ) ≤ 2 * x) :
    (((primeSet Q a).filter (fun p : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ) ≤
      4 * Real.log x := by
  set z : ℤ := ((m * n : ℕ) : ℤ) - a
  have ha_le : (a : ℝ) ≤ x / 12 := by
    have h1 : (a : ℝ) ≤ |(a : ℝ)| := le_abs_self _
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have ha_ge : -(x / 12) ≤ (a : ℝ) := by
    have h1 : -|(a : ℝ)| ≤ (a : ℝ) := neg_abs_le _
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have hzR_pos : (0 : ℝ) < (z : ℝ) := by
    have hzcast : (z : ℝ) = ((m * n : ℕ) : ℝ) - (a : ℝ) := by push_cast [z]; rfl
    linarith
  have hz_pos : 0 < z := by exact_mod_cast hzR_pos
  have hz_natAbs_ge1 : 1 ≤ z.natAbs := by omega
  have hz_eq : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz_pos.le
  have hz_natAbs_le : (z.natAbs : ℝ) ≤ 3 * x := by
    have hcast : (z.natAbs : ℝ) = (z : ℝ) := by
      rw [← Int.cast_natCast z.natAbs, hz_eq]
    have hzcast : (z : ℝ) = ((m * n : ℕ) : ℝ) - (a : ℝ) := by push_cast [z]; rfl
    linarith
  have hS : ∀ p ∈ (primeSet Q a).filter (fun p : ℕ => (p : ℤ) ∣ z), p.Prime ∧ p ∣ z.natAbs := by
    intro p hp
    obtain ⟨hpP, hpdvd⟩ := Finset.mem_filter.mp hp
    have hpp : p.Prime := (Finset.mem_filter.mp hpP).2.1
    rw [← hz_eq] at hpdvd
    exact ⟨hpp, Int.ofNat_dvd.mp hpdvd⟩
  have hcard := card_prime_dvd_le_log2 hz_natAbs_ge1 _ hS
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have h6x_le : 2 * (z.natAbs : ℝ) ≤ x ^ 2 := by nlinarith
  have hlog_le : Real.log (2 * (z.natAbs : ℝ)) ≤ 2 * Real.log x := by
    have hpos : 0 < 2 * (z.natAbs : ℝ) := by
      have : (1 : ℝ) ≤ (z.natAbs : ℝ) := by exact_mod_cast hz_natAbs_ge1
      linarith
    have h1 := Real.log_le_log hpos h6x_le
    rw [Real.log_pow] at h1
    simpa using h1
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc
    (((primeSet Q a).filter (fun p : ℕ => (p : ℤ) ∣ z)).card : ℝ)
      ≤ Real.log (2 * (z.natAbs : ℝ)) / Real.log 2 := hcard
    _ ≤ (2 * Real.log x) / Real.log 2 := div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    _ ≤ (2 * Real.log x) / (1 / 2 : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2_ge
    _ = 4 * Real.log x := by ring

private lemma deltaPrimeHyp_le_small (k : ℕ) (a : ℤ) {M N x Q X₀ : ℝ} {α β : ℕ → ℂ}
    (h2N : 2 ≤ N) (hNM : N ≤ M) (hNQ : N ≤ Q) (hMx : M ≤ x) (hQx : Q ≤ x)
    (hxX₀ : x ≤ X₀)
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) :
    deltaPrimeHyp α β M N x Q a ≤ 2 * (2 * X₀) ^ (2 * k + 3) := by
  have hM1 : 1 ≤ M := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hX₀_nn : 0 ≤ 2 * X₀ := by linarith
  have hQ_nn : 0 ≤ Q := by linarith
  have hsum_le : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P],
      ‖∑ m ∈ dyadic2 M,
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n), α m * β n‖ ≤
        (2 * X₀) ^ (2 * k + 2) := by
    intro P _
    have hinner : ∀ m ∈ dyadic2 M,
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n), ‖α m * β n‖ ≤
          (2 * X₀) * ((2 * X₀) ^ k * (2 * X₀) ^ k) := by
      intro m hm
      have hm1 : 1 ≤ m := dyadic2_pos hM1 hm
      have hmle : (m : ℝ) ≤ 2 * X₀ := (dyadic2_le (by linarith) hm).trans (by linarith)
      have hαm : ‖α m‖ ≤ (2 * X₀) ^ k :=
        (hα m hm).trans (pow_le_pow_left₀ (tau_nonneg m) ((tau_le_self hm1).trans hmle) k)
      have hcard_n : (((dyadic2 N).filter (fun n => P m n)).card : ℝ) ≤ 2 * X₀ := by
        have h1 : (((dyadic2 N).filter (fun n => P m n)).card : ℝ) ≤ ((dyadic2 N).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact h1.trans ((dyadic2_card_le (by linarith)).trans (by linarith))
      calc
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n), ‖α m * β n‖
          ≤ ∑ _n ∈ (dyadic2 N).filter (fun n => P m n), ((2 * X₀) ^ k * (2 * X₀) ^ k) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnD : n ∈ dyadic2 N := (Finset.mem_filter.mp hn).1
            have hn1 : 1 ≤ n := dyadic2_pos hN1 hnD
            have hnle : (n : ℝ) ≤ 2 * X₀ := (dyadic2_le (by linarith) hnD).trans (by linarith)
            have hβn : ‖β n‖ ≤ (2 * X₀) ^ k :=
              (hβ n hnD).trans (pow_le_pow_left₀ (tau_nonneg n) ((tau_le_self hn1).trans hnle) k)
            rw [norm_mul]
            exact mul_le_mul hαm hβn (norm_nonneg _) (by positivity)
        _ = (((dyadic2 N).filter (fun n => P m n)).card : ℝ) *
              ((2 * X₀) ^ k * (2 * X₀) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * X₀) * ((2 * X₀) ^ k * (2 * X₀) ^ k) :=
            mul_le_mul_of_nonneg_right hcard_n (by positivity)
    have hcard_m : ((dyadic2 M).card : ℝ) ≤ 2 * X₀ :=
      (dyadic2_card_le (by linarith)).trans (by linarith)
    calc
      ‖∑ m ∈ dyadic2 M, ∑ n ∈ (dyadic2 N).filter (fun n => P m n), α m * β n‖
        ≤ ∑ m ∈ dyadic2 M, ‖∑ n ∈ (dyadic2 N).filter (fun n => P m n), α m * β n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ dyadic2 M, ∑ n ∈ (dyadic2 N).filter (fun n => P m n), ‖α m * β n‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ _m ∈ dyadic2 M, ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀) ^ k)) :=
          Finset.sum_le_sum hinner
      _ = ((dyadic2 M).card : ℝ) * ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * X₀) * ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀) ^ k)) :=
          mul_le_mul_of_nonneg_right hcard_m (by positivity)
      _ = (2 * X₀) ^ (2 * k + 2) := by
          rw [← pow_add, ← pow_succ', ← pow_succ']
          congr 1
          omega
  have hp_bound : ∀ p ∈ primeSet Q a, ‖errHyp α β M N x p a‖ ≤ 2 * (2 * X₀) ^ (2 * k + 2) := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hphi1 : (1 : ℝ) ≤ (Nat.totient p : ℝ) := by
      have : 1 ≤ Nat.totient p := by rw [Nat.totient_prime hpp]; have := hpp.two_le; omega
      exact_mod_cast this
    have hcoef : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hphi1 (by positivity)
    unfold errHyp
    have h1 := hsum_le (fun m n =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))
    have h2 := hsum_le (fun m n =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      Nat.Coprime (m * n) p)
    have htri := norm_sub_le
      (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
          x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
          ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
          α m * β n)
      ((((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) p),
            α m * β n))
    rw [norm_mul] at htri
    have h2' : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ *
        ‖∑ m ∈ dyadic2 M,
          ∑ n ∈ (dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) p), α m * β n‖ ≤ (2 * X₀) ^ (2 * k + 2) := by
      calc
        _ ≤ 1 * (2 * X₀) ^ (2 * k + 2) := mul_le_mul hcoef h2 (norm_nonneg _) (by norm_num)
        _ = (2 * X₀) ^ (2 * k + 2) := one_mul _
    unfold dyadic2 at h1 h2'
    linarith only [htri, h1, h2']
  have hcardP : ((primeSet Q a).card : ℝ) ≤ 2 * X₀ :=
    (primeSet_card_le hQ_nn a).trans (by linarith)
  unfold deltaPrimeHyp
  calc
    ∑ p ∈ primeSet Q a, ‖errHyp α β M N x p a‖
      ≤ ∑ _p ∈ primeSet Q a, (2 * (2 * X₀) ^ (2 * k + 2)) := Finset.sum_le_sum hp_bound
    _ = ((primeSet Q a).card : ℝ) * (2 * (2 * X₀) ^ (2 * k + 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X₀) * (2 * (2 * X₀) ^ (2 * k + 2)) :=
        mul_le_mul_of_nonneg_right hcardP (by positivity)
    _ = 2 * (2 * X₀) ^ (2 * k + 3) := by rw [pow_succ]; ring

private lemma bdry_bilinear_le (k K : ℕ) {M N x cU cV C_tau : ℝ}
    (hK : 1 ≤ K) (h2N : 2 ≤ N) (hNM : N ≤ M) (hxlo : M * N / 2 ≤ x)
    (hMx : M ≤ x) (hx12 : 12 ≤ x)
    (hcU : 0 ≤ cU) (hcV : 0 ≤ cV) (hC_tau : 0 < C_tau)
    (htau_bound : ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (2 * k) ≤ C_tau * Y * (Real.log (2 * Y)) ^ (2 ^ (2 * k)))
    (U V : ℕ → Finset ℕ)
    (hU_disj : (Finset.range K : Set ℕ).PairwiseDisjoint U)
    (hV_disj : (Finset.range K : Set ℕ).PairwiseDisjoint V)
    (hU_sub : ∀ j ∈ Finset.range K, U j ⊆ Finset.Icc 1 ⌊2 * M⌋₊)
    (hV_sub : ∀ j ∈ Finset.range K, V j ⊆ Finset.Icc 1 ⌊2 * N⌋₊)
    (hU_card : ∀ j ∈ Finset.range K, ((U j).card : ℝ) ≤ cU * M / (K : ℝ))
    (hV_card : ∀ j ∈ Finset.range K, ((V j).card : ℝ) ≤ cV * N / (K : ℝ)) :
    ∑ j ∈ Finset.range K, (∑ m ∈ U j, tau m ^ k) * (∑ n ∈ V j, tau n ^ k) ≤
      (2 * Real.sqrt (cU * cV) * (C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k)))) *
        x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hMpos : 0 < M := by linarith
  have hNpos : 0 < N := by linarith
  have hterm : ∀ j ∈ Finset.range K,
      (∑ m ∈ U j, tau m ^ k) * (∑ n ∈ V j, tau n ^ k) ≤
        (Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ))) *
          (Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)) * Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k))) := by
    intro j hj
    have h1 : ∑ m ∈ U j, tau m ^ k ≤
        Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)) := by
      have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (U j) (fun m => tau m ^ k)
      have hsq : ∑ m ∈ U j, (tau m ^ k) ^ 2 = ∑ m ∈ U j, tau m ^ (2 * k) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← pow_mul, mul_comm k 2]
      rw [hsq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hU_card j hj))
        (Real.sqrt_nonneg _))
    have h2 : ∑ n ∈ V j, tau n ^ k ≤
        Real.sqrt (cV * N / (K : ℝ)) * Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k)) := by
      have hcs := sum_le_sqrt_card_mul_sqrt_sum_sq (V j) (fun n => tau n ^ k)
      have hsq : ∑ n ∈ V j, (tau n ^ k) ^ 2 = ∑ n ∈ V j, tau n ^ (2 * k) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← pow_mul, mul_comm k 2]
      rw [hsq] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hV_card j hj))
        (Real.sqrt_nonneg _))
    have hprod := mul_le_mul h1 h2
      (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) k) (by positivity)
    linarith only [hprod]
  have hcs_j : ∑ j ∈ Finset.range K,
      Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)) * Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k)) ≤
      Real.sqrt (∑ j ∈ Finset.range K, ∑ m ∈ U j, tau m ^ (2 * k)) *
        Real.sqrt (∑ j ∈ Finset.range K, ∑ n ∈ V j, tau n ^ (2 * k)) := by
    have h := sum_mul_le_sqrt_sum_sq (Finset.range K)
      (fun j => Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)))
      (fun j => Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k)))
    have hA : ∑ j ∈ Finset.range K, (Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k))) ^ 2 =
        ∑ j ∈ Finset.range K, ∑ m ∈ U j, tau m ^ (2 * k) :=
      Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _)
    have hB : ∑ j ∈ Finset.range K, (Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k))) ^ 2 =
        ∑ j ∈ Finset.range K, ∑ n ∈ V j, tau n ^ (2 * k) :=
      Finset.sum_congr rfl fun j _ =>
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _)
    rwa [hA, hB] at h
  set C_t : ℝ := C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k))
  set L : ℝ := (Real.log x) ^ (2 ^ (2 * k))
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hU_sum : ∑ j ∈ Finset.range K, ∑ m ∈ U j, tau m ^ (2 * k) ≤ C_t * M * L := by
    have hsub : (Finset.range K).biUnion U ⊆ Finset.Icc 1 ⌊2 * M⌋₊ :=
      Finset.biUnion_subset.mpr hU_sub
    have hlog4M : Real.log (2 * (2 * M)) ≤ 2 * Real.log x := by
      have harg : 2 * (2 * M) ≤ x ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at h1
      simpa using h1
    have hlog4M_nn : 0 ≤ Real.log (2 * (2 * M)) := Real.log_nonneg (by linarith)
    have hpow : (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k)) ≤
        (2 : ℝ) ^ (2 ^ (2 * k)) * L := by
      calc
        (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k))
          ≤ (2 * Real.log x) ^ (2 ^ (2 * k)) := pow_le_pow_left₀ hlog4M_nn hlog4M _
        _ = (2 : ℝ) ^ (2 ^ (2 * k)) * L := mul_pow _ _ _
    calc
      ∑ j ∈ Finset.range K, ∑ m ∈ U j, tau m ^ (2 * k)
        = ∑ m ∈ (Finset.range K).biUnion U, tau m ^ (2 * k) := (Finset.sum_biUnion hU_disj).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊2 * M⌋₊, tau m ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (tau_nonneg _) _
      _ ≤ C_tau * (2 * M) * (Real.log (2 * (2 * M))) ^ (2 ^ (2 * k)) :=
          htau_bound (2 * M) (by linarith)
      _ ≤ C_tau * (2 * M) * ((2 : ℝ) ^ (2 ^ (2 * k)) * L) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_t * M * L := by dsimp [C_t]; ring
  have hV_sum : ∑ j ∈ Finset.range K, ∑ n ∈ V j, tau n ^ (2 * k) ≤ C_t * N * L := by
    have hsub : (Finset.range K).biUnion V ⊆ Finset.Icc 1 ⌊2 * N⌋₊ :=
      Finset.biUnion_subset.mpr hV_sub
    have hlog4N : Real.log (2 * (2 * N)) ≤ 2 * Real.log x := by
      have harg : 2 * (2 * N) ≤ x ^ 2 := by nlinarith
      have h1 := Real.log_le_log (by positivity) harg
      rw [Real.log_pow] at h1
      simpa using h1
    have hlog4N_nn : 0 ≤ Real.log (2 * (2 * N)) := Real.log_nonneg (by linarith)
    have hpow : (Real.log (2 * (2 * N))) ^ (2 ^ (2 * k)) ≤
        (2 : ℝ) ^ (2 ^ (2 * k)) * L := by
      calc
        (Real.log (2 * (2 * N))) ^ (2 ^ (2 * k))
          ≤ (2 * Real.log x) ^ (2 ^ (2 * k)) := pow_le_pow_left₀ hlog4N_nn hlog4N _
        _ = (2 : ℝ) ^ (2 ^ (2 * k)) * L := mul_pow _ _ _
    calc
      ∑ j ∈ Finset.range K, ∑ n ∈ V j, tau n ^ (2 * k)
        = ∑ n ∈ (Finset.range K).biUnion V, tau n ^ (2 * k) := (Finset.sum_biUnion hV_disj).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, tau n ^ (2 * k) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (tau_nonneg _) _
      _ ≤ C_tau * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ (2 * k)) :=
          htau_bound (2 * N) (by linarith)
      _ ≤ C_tau * (2 * N) * ((2 : ℝ) ^ (2 ^ (2 * k)) * L) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = C_t * N * L := by dsimp [C_t]; ring
  have hsqrt_pref : Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ)) =
      Real.sqrt (cU * cV) * Real.sqrt (M * N) / (K : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : cU * M / (K : ℝ) * (cV * N / (K : ℝ)) =
        (cU * cV) * (M * N) / (K : ℝ) ^ 2 := by ring
    rw [heq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hKpos.le]
  have hsqrt_prod : Real.sqrt (C_t * M * L) * Real.sqrt (C_t * N * L) =
      C_t * L * Real.sqrt (M * N) := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : C_t * M * L * (C_t * N * L) = (C_t * L) ^ 2 * (M * N) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hMN_le : M * N ≤ 2 * x := by linarith
  calc
    ∑ j ∈ Finset.range K, (∑ m ∈ U j, tau m ^ k) * (∑ n ∈ V j, tau n ^ k)
      ≤ ∑ j ∈ Finset.range K,
          (Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ))) *
            (Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)) *
              Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k))) := Finset.sum_le_sum hterm
    _ = (Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ))) *
          ∑ j ∈ Finset.range K,
            Real.sqrt (∑ m ∈ U j, tau m ^ (2 * k)) *
              Real.sqrt (∑ n ∈ V j, tau n ^ (2 * k)) := by rw [← Finset.mul_sum]
    _ ≤ (Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ))) *
          (Real.sqrt (∑ j ∈ Finset.range K, ∑ m ∈ U j, tau m ^ (2 * k)) *
            Real.sqrt (∑ j ∈ Finset.range K, ∑ n ∈ V j, tau n ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hcs_j (by positivity)
    _ ≤ (Real.sqrt (cU * M / (K : ℝ)) * Real.sqrt (cV * N / (K : ℝ))) *
          (Real.sqrt (C_t * M * L) * Real.sqrt (C_t * N * L)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.sqrt_le_sqrt hU_sum) (Real.sqrt_le_sqrt hV_sum)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (by positivity)
    _ = (Real.sqrt (cU * cV) * Real.sqrt (M * N) / (K : ℝ)) *
          (C_t * L * Real.sqrt (M * N)) := by rw [hsqrt_pref, hsqrt_prod]
    _ = Real.sqrt (cU * cV) * C_t * ((Real.sqrt (M * N)) ^ 2) * L / (K : ℝ) := by ring
    _ = Real.sqrt (cU * cV) * C_t * (M * N) * L / (K : ℝ) := by
        rw [Real.sq_sqrt (by positivity)]
    _ ≤ Real.sqrt (cU * cV) * C_t * (2 * x) * L / (K : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hKpos.le
        have h1 : Real.sqrt (cU * cV) * C_t * (M * N) ≤ Real.sqrt (cU * cV) * C_t * (2 * x) :=
          mul_le_mul_of_nonneg_left hMN_le (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 * Real.sqrt (cU * cV) * C_t) * x * L / (K : ℝ) := by ring

private lemma hyp_sum_decomp {M N x : ℝ} {K : ℕ} (α β : ℕ → ℂ)
    (I J B : ℕ → Finset ℕ)
    (hI_disj : (Finset.range K : Set ℕ).PairwiseDisjoint I)
    (hI_union : (Finset.range K).biUnion I = dyadic2 N)
    (hJ_sub : ∀ j ∈ Finset.range K, J j ⊆ dyadic2 M)
    (hinner : ∀ j ∈ Finset.range K, ∀ m ∈ J j, ∀ n ∈ I j,
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x)
    (hbdry : ∀ j ∈ Finset.range K, ∀ m ∈ dyadic2 M, ∀ n ∈ I j,
      x < ((m * n : ℕ) : ℝ) → ((m * n : ℕ) : ℝ) ≤ 2 * x → m ∉ J j → m ∈ B j)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ m ∈ dyadic2 M,
      ∑ n ∈ (dyadic2 N).filter (fun n =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
        α m * β n) =
    (∑ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M,
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0)) +
    (∑ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M \ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0) ∧
    ‖∑ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M \ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0‖ ≤
    ∑ j ∈ Finset.range K,
      ∑ m ∈ B j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then ‖α m‖ * ‖β n‖ else 0 := by
  have hI_sub : ∀ j ∈ Finset.range K, I j ⊆ dyadic2 N := by
    intro j hj
    rw [← hI_union]
    exact Finset.subset_biUnion_of_mem I hj
  have hmain_eq : ∀ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M,
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0) =
      ∑ m ∈ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0 := by
    intro j hj
    have h1 : ∀ m ∈ dyadic2 M,
        ∑ n ∈ (dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0) =
        if m ∈ J j then ∑ n ∈ I j, if P m n then α m * β n else 0 else 0 := by
      intro m _
      by_cases hm : m ∈ J j
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_filter]
        have hstep1 : ∑ n ∈ dyadic2 N,
              (if P m n then α m * (if n ∈ I j then β n else 0) else 0) =
            ∑ n ∈ I j, (if P m n then α m * (if n ∈ I j then β n else 0) else 0) := by
          symm
          refine Finset.sum_subset (hI_sub j hj) fun n _ hnI => ?_
          simp [hnI]
        rw [hstep1]
        refine Finset.sum_congr rfl fun n hn => ?_
        simp [hn]
      · simp [hm]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hJ_sub j hj)]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hlo, hhi⟩ := hinner j hj m hm n hn
    split_ifs <;> tauto
  have hsplit : (∑ m ∈ dyadic2 M,
      ∑ n ∈ (dyadic2 N).filter (fun n =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
        α m * β n) =
      (∑ j ∈ Finset.range K,
        ∑ m ∈ dyadic2 M,
          ∑ n ∈ (dyadic2 N).filter (fun n => P m n),
            (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0)) +
      (∑ j ∈ Finset.range K,
        ∑ m ∈ dyadic2 M \ J j,
          ∑ n ∈ I j,
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
            then α m * β n else 0) := by
    calc
      ∑ m ∈ dyadic2 M,
          ∑ n ∈ (dyadic2 N).filter (fun n =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
            α m * β n
        = ∑ m ∈ dyadic2 M,
            ∑ n ∈ (Finset.range K).biUnion I,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then α m * β n else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter, ← hI_union]
      _ = ∑ m ∈ dyadic2 M,
            ∑ j ∈ Finset.range K,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0 := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_biUnion hI_disj
      _ = ∑ j ∈ Finset.range K,
            ∑ m ∈ dyadic2 M,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range K,
            ((∑ m ∈ J j,
                ∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0) +
              (∑ m ∈ dyadic2 M \ J j,
                ∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_sdiff (hJ_sub j hj), add_comm]
      _ = (∑ j ∈ Finset.range K,
            ∑ m ∈ J j,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0) +
          (∑ j ∈ Finset.range K,
            ∑ m ∈ dyadic2 M \ J j,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0) := Finset.sum_add_distrib
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun j hj => (hmain_eq j hj).symm
  refine ⟨hsplit, ?_⟩
  calc
    ‖∑ j ∈ Finset.range K,
        ∑ m ∈ dyadic2 M \ J j,
          ∑ n ∈ I j,
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
            then α m * β n else 0‖
      ≤ ∑ j ∈ Finset.range K,
          ‖∑ m ∈ dyadic2 M \ J j,
            ∑ n ∈ I j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then α m * β n else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ m ∈ dyadic2 M \ J j,
            ∑ n ∈ I j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then ‖α m‖ * ‖β n‖ else 0 := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc
          ‖∑ m ∈ dyadic2 M \ J j,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0‖
            ≤ ∑ m ∈ dyadic2 M \ J j,
                ‖∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ dyadic2 M \ J j,
                ∑ n ∈ I j,
                  ‖if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0‖ :=
              Finset.sum_le_sum fun m _ => norm_sum_le _ _
          _ = ∑ m ∈ dyadic2 M \ J j,
                ∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then ‖α m‖ * ‖β n‖ else 0 := by
              refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
              split_ifs <;> simp
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ m ∈ B j,
            ∑ n ∈ I j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then ‖α m‖ * ‖β n‖ else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have heq_inter : ∑ m ∈ dyadic2 M \ J j,
              ∑ n ∈ I j,
                (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then ‖α m‖ * ‖β n‖ else 0) =
            ∑ m ∈ (dyadic2 M \ J j) ∩ B j,
              ∑ n ∈ I j,
                (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then ‖α m‖ * ‖β n‖ else 0) := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun m hm hmnot => ?_
          refine Finset.sum_eq_zero fun n hn => ?_
          have hmD : m ∈ dyadic2 M := (Finset.mem_sdiff.mp hm).1
          have hmnotJ : m ∉ J j := (Finset.mem_sdiff.mp hm).2
          have hmnotB : m ∉ B j := fun hB => hmnot (Finset.mem_inter.mpr ⟨hm, hB⟩)
          split_ifs with hcond
          · exact absurd (hbdry j hj m hmD n hn hcond.1 hcond.2.1 hmnotJ) hmnotB
          · rfl
        rw [heq_inter]
        refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun m _ _ => ?_
        exact Finset.sum_nonneg fun n _ => by split_ifs <;> positivity

private noncomputable def boxNpt (N : ℝ) (K j : ℕ) : ℝ :=
  N + (j : ℝ) * (N / (K : ℝ))

private noncomputable def boxI (N : ℝ) (K j : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊boxNpt N K j⌋₊ ⌊boxNpt N K (j + 1)⌋₊

private noncomputable def boxJ (M N x : ℝ) (K j : ℕ) : Finset ℕ :=
  (dyadic2 M).filter (fun m : ℕ =>
    x / boxNpt N K j < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x / boxNpt N K (j + 1))

private noncomputable def boxB1 (M N x : ℝ) (K j : ℕ) : Finset ℕ :=
  (dyadic2 M) ∩ Finset.Ioc ⌊x / boxNpt N K (j + 1)⌋₊ ⌊x / boxNpt N K j⌋₊

private noncomputable def boxB2 (M N x : ℝ) (K j : ℕ) : Finset ℕ :=
  (dyadic2 M) ∩ Finset.Ioc ⌊2 * x / boxNpt N K (j + 1)⌋₊ ⌊2 * x / boxNpt N K j⌋₊

private lemma boxNpt_mono {N : ℝ} {K : ℕ} (hN : 0 ≤ N) : Monotone (boxNpt N K) := by
  intro j₁ j₂ hle
  dsimp [boxNpt]
  have hleR : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hle
  have hstep : 0 ≤ N / (K : ℝ) := by positivity
  nlinarith only [hleR, hstep]

private lemma boxNpt_ge {N : ℝ} {K : ℕ} (hN : 0 ≤ N) (j : ℕ) : N ≤ boxNpt N K j := by
  dsimp [boxNpt]
  have hstep : 0 ≤ (j : ℝ) * (N / (K : ℝ)) := by positivity
  linarith only [hstep]

private lemma boxNpt_step (N : ℝ) (K j : ℕ) :
    boxNpt N K (j + 1) - boxNpt N K j = N / (K : ℝ) := by
  dsimp [boxNpt]
  push_cast
  ring

private lemma boxI_disjoint {N : ℝ} {K : ℕ} (hN : 0 ≤ N) :
    (Finset.range K : Set ℕ).PairwiseDisjoint (boxI N K) :=
  pairwiseDisjoint_Ioc_of_monotone (fun _ _ h => Nat.floor_mono (boxNpt_mono hN h)) _

private lemma boxI_biUnion {N : ℝ} {K : ℕ} (hN : 0 ≤ N) (hK : 1 ≤ K) :
    (Finset.range K).biUnion (boxI N K) = dyadic2 N := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h := biUnion_Ioc_eq_Ioc (f := fun j => ⌊boxNpt N K j⌋₊)
    (fun _ _ h => Nat.floor_mono (boxNpt_mono hN h)) K
  have h0 : boxNpt N K 0 = N := by simp [boxNpt]
  have hKeq : boxNpt N K K = 2 * N := by
    dsimp [boxNpt]
    field_simp [hKpos.ne']
    ring
  rw [h0, hKeq] at h
  exact h

private lemma box_strips_sum_le (k K : ℕ) {M N x C_tau : ℝ}
    (hK1 : 1 ≤ K) (hK_le_N : (K : ℝ) ≤ N)
    (h2N : 2 ≤ N) (hNM : N ≤ M) (hxlo : M * N / 2 ≤ x) (hxhi : x ≤ 4 * M * N)
    (hMx : M ≤ x) (hx12 : 12 ≤ x) (hC_tau : 0 < C_tau)
    (htau_bound : ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (2 * k) ≤ C_tau * Y * (Real.log (2 * Y)) ^ (2 ^ (2 * k))) :
    ∑ j ∈ Finset.range K,
        (∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j, tau m ^ k) *
          (∑ n ∈ boxI N K j, tau n ^ k) ≤
      18 * (C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k))) *
        x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hNpos : 0 < N := by linarith
  have hMpos : 0 < M := by linarith
  have hK_le_M : (K : ℝ) ≤ M := hK_le_N.trans hNM
  have hNpt_pos : ∀ j : ℕ, 0 < boxNpt N K j := fun j => lt_of_lt_of_le hNpos (boxNpt_ge hNpos.le j)
  have hI_disj : (Finset.range K : Set ℕ).PairwiseDisjoint (boxI N K) := boxI_disjoint hNpos.le
  have hI_union : (Finset.range K).biUnion (boxI N K) = dyadic2 N := boxI_biUnion hNpos.le hK1
  have hB1_disj : (Finset.range K : Set ℕ).PairwiseDisjoint (boxB1 M N x K) := by
    have hanti : Antitone (fun j => ⌊x / boxNpt N K j⌋₊) := fun j₁ j₂ hle =>
      Nat.floor_mono (div_le_div_of_nonneg_left (by linarith) (hNpt_pos j₁)
        (boxNpt_mono hNpos.le hle))
    have hpd := pairwiseDisjoint_Ioc_of_antitone hanti (Finset.range K : Set ℕ)
    intro j₁ hj₁ j₂ hj₂ hne
    exact (hpd hj₁ hj₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hB2_disj : (Finset.range K : Set ℕ).PairwiseDisjoint (boxB2 M N x K) := by
    have hanti : Antitone (fun j => ⌊2 * x / boxNpt N K j⌋₊) := fun j₁ j₂ hle =>
      Nat.floor_mono (div_le_div_of_nonneg_left (by linarith) (hNpt_pos j₁)
        (boxNpt_mono hNpos.le hle))
    have hpd := pairwiseDisjoint_Ioc_of_antitone hanti (Finset.range K : Set ℕ)
    intro j₁ hj₁ j₂ hj₂ hne
    exact (hpd hj₁ hj₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hB1_sub : ∀ j ∈ Finset.range K, boxB1 M N x K j ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun _ _ =>
    Finset.inter_subset_left.trans (dyadic2_subset_Icc (by linarith))
  have hB2_sub : ∀ j ∈ Finset.range K, boxB2 M N x K j ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun _ _ =>
    Finset.inter_subset_left.trans (dyadic2_subset_Icc (by linarith))
  have hI_sub : ∀ j ∈ Finset.range K, boxI N K j ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun j hj => by
    have h1 : boxI N K j ⊆ dyadic2 N := by
      rw [← hI_union]
      exact Finset.subset_biUnion_of_mem (boxI N K) hj
    exact h1.trans (dyadic2_subset_Icc (by linarith))
  have hI_card : ∀ j ∈ Finset.range K, ((boxI N K j).card : ℝ) ≤ 2 * N / (K : ℝ) := by
    intro j _
    dsimp [boxI]
    have h1 := card_Ioc_floor_le (hNpt_pos j).le (boxNpt_mono hNpos.le (Nat.le_succ j))
    rw [boxNpt_step] at h1
    have hone : 1 ≤ N / (K : ℝ) := (one_le_div hKpos).mpr hK_le_N
    have h2eq : N / (K : ℝ) + N / (K : ℝ) = 2 * N / (K : ℝ) := by ring
    linarith only [h1, hone, h2eq]
  have hdiff_x : ∀ j : ℕ, x / boxNpt N K j - x / boxNpt N K (j + 1) ≤ 4 * M / (K : ℝ) := by
    intro j
    have hNj : 0 < boxNpt N K j := hNpt_pos j
    have hNj1 : 0 < boxNpt N K (j + 1) := hNpt_pos (j + 1)
    have hge1 : N ≤ boxNpt N K j := boxNpt_ge hNpos.le j
    have hge2 : N ≤ boxNpt N K (j + 1) := boxNpt_ge hNpos.le (j + 1)
    have heq : x / boxNpt N K j - x / boxNpt N K (j + 1) =
        x * (N / (K : ℝ)) / (boxNpt N K j * boxNpt N K (j + 1)) := by
      rw [div_sub_div _ _ hNj.ne' hNj1.ne']
      have hnum_eq : x * boxNpt N K (j + 1) - boxNpt N K j * x =
          x * (boxNpt N K (j + 1) - boxNpt N K j) := by ring
      rw [hnum_eq, boxNpt_step]
    rw [heq]
    have hden : N * N ≤ boxNpt N K j * boxNpt N K (j + 1) :=
      mul_le_mul hge1 hge2 hNpos.le hNj.le
    have hnum : x * (N / (K : ℝ)) ≤ (4 * M * N) * (N / (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hxhi (by positivity)
    calc
      x * (N / (K : ℝ)) / (boxNpt N K j * boxNpt N K (j + 1))
        ≤ (4 * M * N) * (N / (K : ℝ)) / (N * N) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 4 * M / (K : ℝ) := by field_simp [hNpos.ne', hKpos.ne']
  have hB1_card : ∀ j ∈ Finset.range K, ((boxB1 M N x K j).card : ℝ) ≤ 5 * M / (K : ℝ) := by
    intro j _
    have hsub : ((boxB1 M N x K j).card : ℝ) ≤
        ((Finset.Ioc ⌊x / boxNpt N K (j + 1)⌋₊ ⌊x / boxNpt N K j⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hle : x / boxNpt N K (j + 1) ≤ x / boxNpt N K j :=
      div_le_div_of_nonneg_left (by linarith) (hNpt_pos j) (boxNpt_mono hNpos.le (Nat.le_succ j))
    have hc := card_Ioc_floor_le (div_nonneg (by linarith) (hNpt_pos (j + 1)).le) hle
    have hd := hdiff_x j
    have hone : 1 ≤ M / (K : ℝ) := (one_le_div hKpos).mpr hK_le_M
    have h5eq : 4 * M / (K : ℝ) + M / (K : ℝ) = 5 * M / (K : ℝ) := by ring
    linarith only [hsub, hc, hd, hone, h5eq]
  have hB2_card : ∀ j ∈ Finset.range K, ((boxB2 M N x K j).card : ℝ) ≤ 9 * M / (K : ℝ) := by
    intro j _
    have hsub : ((boxB2 M N x K j).card : ℝ) ≤
        ((Finset.Ioc ⌊2 * x / boxNpt N K (j + 1)⌋₊ ⌊2 * x / boxNpt N K j⌋₊).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hle : 2 * x / boxNpt N K (j + 1) ≤ 2 * x / boxNpt N K j :=
      div_le_div_of_nonneg_left (by linarith) (hNpt_pos j) (boxNpt_mono hNpos.le (Nat.le_succ j))
    have hc := card_Ioc_floor_le (div_nonneg (by linarith) (hNpt_pos (j + 1)).le) hle
    have hd := hdiff_x j
    have h2eq : 2 * x / boxNpt N K j - 2 * x / boxNpt N K (j + 1) =
        2 * (x / boxNpt N K j - x / boxNpt N K (j + 1)) := by ring
    have h8eq : 2 * (4 * M / (K : ℝ)) = 8 * M / (K : ℝ) := by ring
    have hone : 1 ≤ M / (K : ℝ) := (one_le_div hKpos).mpr hK_le_M
    have h9eq : 8 * M / (K : ℝ) + M / (K : ℝ) = 9 * M / (K : ℝ) := by ring
    linarith only [hsub, hc, hd, h2eq, h8eq, hone, h9eq]
  have hS_split : ∑ j ∈ Finset.range K,
        (∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j, tau m ^ k) * (∑ n ∈ boxI N K j, tau n ^ k) ≤
      (∑ j ∈ Finset.range K, (∑ m ∈ boxB1 M N x K j, tau m ^ k) * (∑ n ∈ boxI N K j, tau n ^ k)) +
      (∑ j ∈ Finset.range K, (∑ m ∈ boxB2 M N x K j, tau m ^ k) * (∑ n ∈ boxI N K j, tau n ^ k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) k)
    have hun := Finset.sum_union_inter (s₁ := boxB1 M N x K j) (s₂ := boxB2 M N x K j)
      (f := fun m => tau m ^ k)
    have hnn : 0 ≤ ∑ m ∈ boxB1 M N x K j ∩ boxB2 M N x K j, tau m ^ k :=
      Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) k
    linarith only [hun, hnn]
  set C_t : ℝ := C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k))
  have hS1 := bdry_bilinear_le k K hK1 h2N hNM hxlo hMx hx12
    (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 2) hC_tau htau_bound
    (boxB1 M N x K) (boxI N K) hB1_disj hI_disj hB1_sub hI_sub hB1_card hI_card
  have hS2 := bdry_bilinear_le k K hK1 h2N hNM hxlo hMx hx12
    (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) ≤ 2) hC_tau htau_bound
    (boxB2 M N x K) (boxI N K) hB2_disj hI_disj hB2_sub hI_sub hB2_card hI_card
  have hsqrt10 : Real.sqrt (5 * 2) ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
  have hsqrt18 : Real.sqrt (9 * 2) ≤ 5 := by rw [Real.sqrt_le_iff]; norm_num
  have hC_t_nn : 0 ≤ C_t := by dsimp [C_t]; positivity
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have htail_nn : 0 ≤ x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by positivity
  have h1 : (2 * Real.sqrt (5 * 2) * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) ≤
      (8 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by
    have hmul : 2 * Real.sqrt (5 * 2) * C_t ≤ 8 * C_t := by nlinarith only [hsqrt10, hC_t_nn]
    have heq1 : (2 * Real.sqrt (5 * 2) * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) =
        (2 * Real.sqrt (5 * 2) * C_t) * (x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) := by ring
    have heq2 : (8 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) =
        (8 * C_t) * (x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right hmul htail_nn
  have h2 : (2 * Real.sqrt (9 * 2) * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) ≤
      (10 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by
    have hmul : 2 * Real.sqrt (9 * 2) * C_t ≤ 10 * C_t := by nlinarith only [hsqrt18, hC_t_nn]
    have heq1 : (2 * Real.sqrt (9 * 2) * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) =
        (2 * Real.sqrt (9 * 2) * C_t) * (x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) := by ring
    have heq2 : (10 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) =
        (10 * C_t) * (x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right hmul htail_nn
  have hsum12 : (8 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) +
      (10 * C_t) * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) =
      18 * C_t * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) := by ring
  linarith only [hS_split, hS1, hS2, h1, h2, hsum12]

private lemma deltaPrimeHyp_le_large (k : ℕ) {A B C_u C_tau M N x Q : ℝ} {a : ℤ}
    {α β : ℕ → ℂ}
    (hA : 0 < A) (hB_def : B = A + ((2 ^ (2 * k) : ℕ) : ℝ) + 2)
    (hC_u : 0 < C_u) (hC_tau : 0 < C_tau)
    (hUnres_inst : ∀ (α' β' : ℕ → ℂ),
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α' m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β' n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      deltaPrime α' β' M N Q a ≤ C_u * x / ((Real.log x) ^ (A + B)))
    (htau_bound : ∀ Y : ℝ, 1 ≤ Y →
      ∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, tau n ^ (2 * k) ≤ C_tau * Y * (Real.log (2 * Y)) ^ (2 ^ (2 * k)))
    (h2N : 2 ≤ N) (hNM : N ≤ M) (hxlo : M * N / 2 ≤ x) (hxhi : x ≤ 4 * M * N)
    (hNQ : N ≤ Q) (hax : (a.natAbs : ℝ) ≤ x / 12)
    (hx12 : 12 ≤ x) (hlog1 : 1 ≤ Real.log x) (hMx : M ≤ x)
    (hlogB_le_N : (Real.log x) ^ B + 1 ≤ N)
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) :
    deltaPrimeHyp α β M N x Q a ≤
      (2 * C_u + 216 * (C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k)))) * x / ((Real.log x) ^ A) := by
  have hB_nn : 0 ≤ B := by rw [hB_def]; positivity
  set K : ℕ := ⌈(Real.log x) ^ B⌉₊
  have hlogB_ge1 : 1 ≤ (Real.log x) ^ B := Real.one_le_rpow hlog1 hB_nn
  have hK_ge_logB : (Real.log x) ^ B ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le_add1 : (K : ℝ) ≤ (Real.log x) ^ B + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := hlogB_ge1.trans hK_ge_logB
    exact_mod_cast this
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK_le_2logB : (K : ℝ) ≤ 2 * (Real.log x) ^ B := by linarith only [hK_le_add1, hlogB_ge1]
  have hK_le_N : (K : ℝ) ≤ N := hK_le_add1.trans hlogB_le_N
  have hNpos : 0 < N := by linarith only [h2N]
  have hNpt_pos : ∀ j : ℕ, 0 < boxNpt N K j := fun j => lt_of_lt_of_le hNpos (boxNpt_ge hNpos.le j)
  have hI_disj : (Finset.range K : Set ℕ).PairwiseDisjoint (boxI N K) := boxI_disjoint hNpos.le
  have hI_union : (Finset.range K).biUnion (boxI N K) = dyadic2 N := boxI_biUnion hNpos.le hK1
  have hJ_sub : ∀ j ∈ Finset.range K, boxJ M N x K j ⊆ dyadic2 M :=
    fun _ _ => Finset.filter_subset _ _
  have hI_bounds : ∀ j : ℕ, ∀ n ∈ boxI N K j, boxNpt N K j < (n : ℝ) ∧ (n : ℝ) ≤ boxNpt N K (j + 1) := by
    intro j n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have hlo1 : (⌊boxNpt N K j⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlo
    have hlo2 : boxNpt N K j < (⌊boxNpt N K j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (boxNpt N K j)
    have hhi1 : (n : ℝ) ≤ (⌊boxNpt N K (j + 1)⌋₊ : ℝ) := by exact_mod_cast hhi
    have hhi2 : (⌊boxNpt N K (j + 1)⌋₊ : ℝ) ≤ boxNpt N K (j + 1) :=
      Nat.floor_le (hNpt_pos (j + 1)).le
    exact ⟨by linarith only [hlo1, hlo2], hhi1.trans hhi2⟩
  have hinner : ∀ j ∈ Finset.range K, ∀ m ∈ boxJ M N x K j, ∀ n ∈ boxI N K j,
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x := by
    intro j _ m hm n hn
    obtain ⟨_, hmlo, hmhi⟩ := Finset.mem_filter.mp hm
    obtain ⟨hnlo, hnhi⟩ := hI_bounds j n hn
    have hNj_pos : 0 < boxNpt N K j := hNpt_pos j
    have hNj1_pos : 0 < boxNpt N K (j + 1) := hNpt_pos (j + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_trans (by positivity) hmlo
    have hlo : x < (m : ℝ) * (n : ℝ) := by
      have h1 : x < (m : ℝ) * boxNpt N K j := (div_lt_iff₀ hNj_pos).mp hmlo
      have h2 : (m : ℝ) * boxNpt N K j < (m : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hnlo hm_pos
      linarith only [h1, h2]
    have hhi : (m : ℝ) * (n : ℝ) ≤ 2 * x := by
      have h1 : (m : ℝ) * boxNpt N K (j + 1) ≤ 2 * x := (le_div_iff₀ hNj1_pos).mp hmhi
      have h2 : (m : ℝ) * (n : ℝ) ≤ (m : ℝ) * boxNpt N K (j + 1) :=
        mul_le_mul_of_nonneg_left hnhi hm_pos.le
      linarith only [h1, h2]
    push_cast
    exact ⟨hlo, hhi⟩
  have hbdry : ∀ j ∈ Finset.range K, ∀ m ∈ dyadic2 M, ∀ n ∈ boxI N K j,
      x < ((m * n : ℕ) : ℝ) → ((m * n : ℕ) : ℝ) ≤ 2 * x →
      m ∉ boxJ M N x K j → m ∈ boxB1 M N x K j ∪ boxB2 M N x K j := by
    intro j _ m hmD n hn hlo hhi hmnotJ
    push_cast at hlo hhi
    obtain ⟨hnlo, hnhi⟩ := hI_bounds j n hn
    have hNj_pos : 0 < boxNpt N K j := hNpt_pos j
    have hNj1_pos : 0 < boxNpt N K (j + 1) := hNpt_pos (j + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := dyadic2_pos (by linarith only [h2N, hNM]) hmD
      exact_mod_cast this
    have hnot : ¬ (x / boxNpt N K j < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x / boxNpt N K (j + 1)) := by
      intro h
      exact hmnotJ (Finset.mem_filter.mpr ⟨hmD, h⟩)
    rw [not_and_or, not_lt, not_le] at hnot
    rcases hnot with hle | hgt
    · refine Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hmD, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩)
      · have h1 : x < (m : ℝ) * boxNpt N K (j + 1) :=
          lt_of_lt_of_le hlo (mul_le_mul_of_nonneg_left hnhi hm_pos.le)
        have h2 : x / boxNpt N K (j + 1) < (m : ℝ) := (div_lt_iff₀ hNj1_pos).mpr h1
        have h3 : (⌊x / boxNpt N K (j + 1)⌋₊ : ℝ) ≤ x / boxNpt N K (j + 1) :=
          Nat.floor_le (by positivity)
        exact_mod_cast lt_of_le_of_lt h3 h2
      · exact (Nat.le_floor_iff (by positivity)).mpr hle
    · refine Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hmD, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩)
      · have h3 : (⌊2 * x / boxNpt N K (j + 1)⌋₊ : ℝ) ≤ 2 * x / boxNpt N K (j + 1) :=
          Nat.floor_le (by positivity)
        exact_mod_cast lt_of_le_of_lt h3 hgt
      · have h1 : (m : ℝ) * boxNpt N K j ≤ 2 * x :=
          (mul_le_mul_of_nonneg_left hnlo.le hm_pos.le).trans hhi
        have h2 : (m : ℝ) ≤ 2 * x / boxNpt N K j := (le_div_iff₀ hNj_pos).mpr h1
        exact (Nat.le_floor_iff (by positivity)).mpr h2
  set αj : ℕ → ℕ → ℂ := fun j m => if m ∈ boxJ M N x K j then α m else 0
  set βj : ℕ → ℕ → ℂ := fun j n => if n ∈ boxI N K j then β n else 0
  set S_bdry : ℝ := ∑ j ∈ Finset.range K,
    (∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j, tau m ^ k) * (∑ n ∈ boxI N K j, tau n ^ k)
  have hper_p : ∀ p ∈ primeSet Q a,
      ‖errHyp α β M N x p a‖ ≤
        (∑ j ∈ Finset.range K, ‖errUnres (αj j) (βj j) M N p a‖) +
        (∑ j ∈ Finset.range K,
          ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
            ∑ n ∈ boxI N K j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
              then tau m ^ k * tau n ^ k else 0) +
        (1 / (Nat.totient p : ℝ)) * S_bdry := by
    intro p _
    have hD1 := hyp_sum_decomp α β (boxI N K) (boxJ M N x K)
      (fun j => boxB1 M N x K j ∪ boxB2 M N x K j)
      hI_disj hI_union hJ_sub hinner hbdry
      (fun m n => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
    have hD2 := hyp_sum_decomp α β (boxI N K) (boxJ M N x K)
      (fun j => boxB1 M N x K j ∪ boxB2 M N x K j)
      hI_disj hI_union hJ_sub hinner hbdry
      (fun m n => Nat.Coprime (m * n) p)
    set c : ℂ := (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)
    set R1 : ℂ := ∑ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M \ boxJ M N x K j,
        ∑ n ∈ boxI N K j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
              ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
          then α m * β n else 0
    set R2 : ℂ := ∑ j ∈ Finset.range K,
      ∑ m ∈ dyadic2 M \ boxJ M N x K j,
        ∑ n ∈ boxI N K j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ Nat.Coprime (m * n) p
          then α m * β n else 0
    have herr_eq : errHyp α β M N x p a =
        (∑ j ∈ Finset.range K, errUnres (αj j) (βj j) M N p a) + (R1 - c * R2) := by
      unfold errHyp
      change (∑ m ∈ dyadic2 M,
          ∑ n ∈ (dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))), α m * β n) -
        c * (∑ m ∈ dyadic2 M,
          ∑ n ∈ (dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) p), α m * β n) = _
      rw [hD1.1, hD2.1]
      have hunres_sum : ∑ j ∈ Finset.range K, errUnres (αj j) (βj j) M N p a =
          (∑ j ∈ Finset.range K,
            ∑ m ∈ dyadic2 M,
              ∑ n ∈ (dyadic2 N).filter (fun n : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
                αj j m * βj j n) -
          c * (∑ j ∈ Finset.range K,
            ∑ m ∈ dyadic2 M,
              ∑ n ∈ (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) p),
                αj j m * βj j n) := by
        unfold errUnres
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hunres_sum]
      ring
    have hnorm_c : ‖c‖ = 1 / (Nat.totient p : ℝ) := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hR1_le : ‖R1‖ ≤ ∑ j ∈ Finset.range K,
        ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
          ∑ n ∈ boxI N K j,
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then tau m ^ k * tau n ^ k else 0 := by
      refine hD1.2.trans (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm =>
        Finset.sum_le_sum fun n hn => ?_)
      have hmD : m ∈ dyadic2 M := by
        rcases Finset.mem_union.mp hm with hm1 | hm2
        · exact (Finset.mem_inter.mp hm1).1
        · exact (Finset.mem_inter.mp hm2).1
      have hnD : n ∈ dyadic2 N := by
        rw [← hI_union]
        exact Finset.mem_biUnion.mpr ⟨j, hj, hn⟩
      split_ifs
      · exact mul_le_mul (hα m hmD) (hβ n hnD) (norm_nonneg _) (pow_nonneg (tau_nonneg m) k)
      · exact le_rfl
    have hR2_le : ‖R2‖ ≤ S_bdry := by
      calc
        ‖R2‖ ≤ ∑ j ∈ Finset.range K,
            ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
              ∑ n ∈ boxI N K j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ Nat.Coprime (m * n) p
                then ‖α m‖ * ‖β n‖ else 0 := hD2.2
        _ ≤ ∑ j ∈ Finset.range K,
              ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
                ∑ n ∈ boxI N K j, tau m ^ k * tau n ^ k := by
            refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm =>
              Finset.sum_le_sum fun n hn => ?_
            have hmD : m ∈ dyadic2 M := by
              rcases Finset.mem_union.mp hm with hm1 | hm2
              · exact (Finset.mem_inter.mp hm1).1
              · exact (Finset.mem_inter.mp hm2).1
            have hnD : n ∈ dyadic2 N := by
              rw [← hI_union]
              exact Finset.mem_biUnion.mpr ⟨j, hj, hn⟩
            split_ifs
            · exact mul_le_mul (hα m hmD) (hβ n hnD) (norm_nonneg _)
                (pow_nonneg (tau_nonneg m) k)
            · exact mul_nonneg (pow_nonneg (tau_nonneg m) k) (pow_nonneg (tau_nonneg n) k)
        _ = S_bdry := by
            dsimp [S_bdry]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
    have htri1 : ‖errHyp α β M N x p a‖ ≤
        ‖∑ j ∈ Finset.range K, errUnres (αj j) (βj j) M N p a‖ + ‖R1 - c * R2‖ := by
      rw [herr_eq]
      exact norm_add_le _ _
    have htri2 : ‖R1 - c * R2‖ ≤ ‖R1‖ + (1 / (Nat.totient p : ℝ)) * ‖R2‖ := by
      calc
        ‖R1 - c * R2‖ ≤ ‖R1‖ + ‖c * R2‖ := norm_sub_le _ _
        _ = ‖R1‖ + (1 / (Nat.totient p : ℝ)) * ‖R2‖ := by rw [norm_mul, hnorm_c]
    have htri3 : ‖∑ j ∈ Finset.range K, errUnres (αj j) (βj j) M N p a‖ ≤
        ∑ j ∈ Finset.range K, ‖errUnres (αj j) (βj j) M N p a‖ := norm_sum_le _ _
    have hR2_scaled : (1 / (Nat.totient p : ℝ)) * ‖R2‖ ≤ (1 / (Nat.totient p : ℝ)) * S_bdry :=
      mul_le_mul_of_nonneg_left hR2_le (by positivity)
    linarith only [htri1, htri2, htri3, hR1_le, hR2_scaled]
  have hmain_sum : ∑ p ∈ primeSet Q a, ∑ j ∈ Finset.range K, ‖errUnres (αj j) (βj j) M N p a‖ ≤
      2 * C_u * x / ((Real.log x) ^ A) := by
    rw [Finset.sum_comm]
    have hper_j : ∀ j ∈ Finset.range K,
        deltaPrime (αj j) (βj j) M N Q a ≤ C_u * x / ((Real.log x) ^ (A + B)) := by
      intro j _
      refine hUnres_inst (αj j) (βj j) (fun m hm => ?_) (fun n hn => ?_)
      · dsimp [αj]
        split_ifs
        · exact hα m hm
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) k
      · dsimp [βj]
        split_ifs
        · exact hβ n hn
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) k
    have hlogx_pos : 0 < Real.log x := by linarith only [hlog1]
    have hrpow_add : (Real.log x) ^ (A + B) = (Real.log x) ^ A * (Real.log x) ^ B :=
      Real.rpow_add hlogx_pos A B
    have hpowA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    have hpowB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos B
    calc
      ∑ j ∈ Finset.range K, ∑ p ∈ primeSet Q a, ‖errUnres (αj j) (βj j) M N p a‖
        = ∑ j ∈ Finset.range K, deltaPrime (αj j) (βj j) M N Q a := rfl
      _ ≤ ∑ _j ∈ Finset.range K, (C_u * x / ((Real.log x) ^ (A + B))) :=
          Finset.sum_le_sum hper_j
      _ = (K : ℝ) * (C_u * x / ((Real.log x) ^ (A + B))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (Real.log x) ^ B) * (C_u * x / ((Real.log x) ^ (A + B))) :=
          mul_le_mul_of_nonneg_right hK_le_2logB (by positivity)
      _ = 2 * C_u * x / ((Real.log x) ^ A) := by
          rw [hrpow_add]
          field_simp [hpowA_pos.ne', hpowB_pos.ne']
  have hterm2_sum : ∑ p ∈ primeSet Q a,
      ∑ j ∈ Finset.range K,
        ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
          ∑ n ∈ boxI N K j,
            (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then tau m ^ k * tau n ^ k else 0) ≤
      (4 * Real.log x) * S_bdry := by
    have hswap : ∑ p ∈ primeSet Q a,
        ∑ j ∈ Finset.range K,
          ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
            ∑ n ∈ boxI N K j,
              (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
              then tau m ^ k * tau n ^ k else 0) =
        ∑ j ∈ Finset.range K,
          ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
            ∑ n ∈ boxI N K j,
              ∑ p ∈ primeSet Q a,
                (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                    ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
                then tau m ^ k * tau n ^ k else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      exact Finset.sum_comm
    rw [hswap]
    have hinner_p : ∀ j ∈ Finset.range K, ∀ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
        ∀ n ∈ boxI N K j,
        ∑ p ∈ primeSet Q a,
          (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
              ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
          then tau m ^ k * tau n ^ k else 0) ≤
        (4 * Real.log x) * (tau m ^ k * tau n ^ k) := by
      intro j _ m _ n _
      by_cases hH : x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x
      · have hfilt : ∑ p ∈ primeSet Q a,
            (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then tau m ^ k * tau n ^ k else 0) =
          (((primeSet Q a).filter (fun p : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ) *
            (tau m ^ k * tau n ^ k) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ => ?_
          split_ifs <;> tauto
        rw [hfilt]
        exact mul_le_mul_of_nonneg_right
          (card_primeSet_dvd_le hx12 hax hH.1 hH.2)
          (mul_nonneg (pow_nonneg (tau_nonneg m) k) (pow_nonneg (tau_nonneg n) k))
      · have hzero : ∑ p ∈ primeSet Q a,
            (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then tau m ^ k * tau n ^ k else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ => ?_
          split_ifs with h
          · exact absurd ⟨h.1, h.2.1⟩ hH
          · rfl
        rw [hzero]
        exact mul_nonneg (by linarith only [hlog1])
          (mul_nonneg (pow_nonneg (tau_nonneg m) k) (pow_nonneg (tau_nonneg n) k))
    calc
      ∑ j ∈ Finset.range K,
          ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
            ∑ n ∈ boxI N K j,
              ∑ p ∈ primeSet Q a,
                (if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                    ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
                then tau m ^ k * tau n ^ k else 0)
        ≤ ∑ j ∈ Finset.range K,
            ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
              ∑ n ∈ boxI N K j, (4 * Real.log x) * (tau m ^ k * tau n ^ k) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun m hm =>
            Finset.sum_le_sum fun n hn => hinner_p j hj m hm n hn
      _ = (4 * Real.log x) * S_bdry := by
          dsimp [S_bdry]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
  have hS_nn : 0 ≤ S_bdry := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) k)
      (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) k)
  have hterm3_sum : ∑ p ∈ primeSet Q a, (1 / (Nat.totient p : ℝ)) * S_bdry ≤ 8 * S_bdry := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_inv_totient_primeSet_le (h2N.trans hNQ) a) hS_nn
  set C_t : ℝ := C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k))
  have hS_bdry_le : S_bdry ≤ 18 * C_t * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ) :=
    box_strips_sum_le k K hK1 hK_le_N h2N hNM hxlo hxhi hMx hx12 hC_tau htau_bound
  have hlog_kill : (Real.log x) ^ (2 ^ (2 * k) + 1) / (K : ℝ) ≤ 1 / ((Real.log x) ^ A) := by
    have hlogx_pos : 0 < Real.log x := by linarith only [hlog1]
    have hpowA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    rw [div_le_div_iff₀ hKpos hpowA_pos, one_mul]
    calc
      (Real.log x) ^ (2 ^ (2 * k) + 1) * (Real.log x) ^ A
        = (Real.log x) ^ (((2 ^ (2 * k) + 1 : ℕ) : ℝ)) * (Real.log x) ^ A := by
          rw [Real.rpow_natCast]
      _ = (Real.log x) ^ ((((2 ^ (2 * k) + 1 : ℕ) : ℝ)) + A) :=
          (Real.rpow_add hlogx_pos _ _).symm
      _ ≤ (Real.log x) ^ B := by
          refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
          rw [hB_def]
          push_cast
          linarith only
      _ ≤ (K : ℝ) := hK_ge_logB
  have hbdry_total : (4 * Real.log x) * S_bdry + 8 * S_bdry ≤
      216 * C_t * x / ((Real.log x) ^ A) := by
    have h12 : (4 * Real.log x) * S_bdry + 8 * S_bdry ≤ (12 * Real.log x) * S_bdry := by
      nlinarith only [hlog1, hS_nn]
    have hstep1 : (12 * Real.log x) * S_bdry ≤
        (12 * Real.log x) * (18 * C_t * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) :=
      mul_le_mul_of_nonneg_left hS_bdry_le (by linarith only [hlog1])
    have hrew : (12 * Real.log x) * (18 * C_t * x * (Real.log x) ^ (2 ^ (2 * k)) / (K : ℝ)) =
        (216 * C_t * x) * ((Real.log x) ^ (2 ^ (2 * k) + 1) / (K : ℝ)) := by
      rw [pow_succ]
      ring
    have hstep2 : (216 * C_t * x) * ((Real.log x) ^ (2 ^ (2 * k) + 1) / (K : ℝ)) ≤
        (216 * C_t * x) * (1 / ((Real.log x) ^ A)) :=
      mul_le_mul_of_nonneg_left hlog_kill (by dsimp [C_t]; positivity)
    have hrew2 : (216 * C_t * x) * (1 / ((Real.log x) ^ A)) =
        216 * C_t * x / ((Real.log x) ^ A) := by ring
    linarith only [h12, hstep1, hrew, hstep2, hrew2]
  have hsum_all : deltaPrimeHyp α β M N x Q a ≤
      (∑ p ∈ primeSet Q a, ∑ j ∈ Finset.range K, ‖errUnres (αj j) (βj j) M N p a‖) +
      (∑ p ∈ primeSet Q a,
        ∑ j ∈ Finset.range K,
          ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
            ∑ n ∈ boxI N K j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                  ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
              then tau m ^ k * tau n ^ k else 0) +
      (∑ p ∈ primeSet Q a, (1 / (Nat.totient p : ℝ)) * S_bdry) := by
    unfold deltaPrimeHyp
    calc
      ∑ p ∈ primeSet Q a, ‖errHyp α β M N x p a‖
        ≤ ∑ p ∈ primeSet Q a,
            ((∑ j ∈ Finset.range K, ‖errUnres (αj j) (βj j) M N p a‖) +
            (∑ j ∈ Finset.range K,
              ∑ m ∈ boxB1 M N x K j ∪ boxB2 M N x K j,
                ∑ n ∈ boxI N K j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
                      ((p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
                  then tau m ^ k * tau n ^ k else 0) +
            (1 / (Nat.totient p : ℝ)) * S_bdry) := Finset.sum_le_sum hper_p
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hrhs : 2 * C_u * x / ((Real.log x) ^ A) + 216 * C_t * x / ((Real.log x) ^ A) =
      (2 * C_u + 216 * C_t) * x / ((Real.log x) ^ A) := by ring
  linarith only [hsum_all, hmain_sum, hterm2_sum, hterm3_sum, hbdry_total, hrhs]

theorem deltaPrimeHyp_of_unres (hUnres : UnresBoundProp) :
    ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
      ∃ C_pm : ℝ, 0 < C_pm ∧
        ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
          2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
          N ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
          ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
              N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
           (Real.exp ((Real.log x) ^ ε) ≤ N ∧
              N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
              Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) →
          (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
          (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
          deltaPrimeHyp α β M N x Q a ≤ C_pm * x / ((Real.log x) ^ A) := by
  intro k ε A hk hε hε10 hA
  set B : ℝ := A + ((2 ^ (2 * k) : ℕ) : ℝ) + 2
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hAB_pos : 0 < A + B := by dsimp [B]; positivity
  obtain ⟨X₀, hX₀12, hX₀_exp⟩ := exists_X0_exp_dominates hε hB_nn
  obtain ⟨C_u, hC_u, hUnres_bound⟩ := hUnres k ε (A + B) hk hε hε10 hAB_pos
  obtain ⟨C_tau, hC_tau, htau_bound⟩ := sum_tau_pow_le (2 * k)
  have hlogX₀_pos : 0 < Real.log X₀ := by linarith [log_ge_one_of_ge_twelve hX₀12]
  set C_small : ℝ := 2 * (2 * X₀) ^ (2 * k + 3) * (Real.log X₀) ^ A / 12
  set C_large : ℝ := 2 * C_u + 216 * (C_tau * 2 * (2 : ℝ) ^ (2 ^ (2 * k)))
  have hC_small_pos : 0 < C_small := by dsimp [C_small]; positivity
  have hC_large_pos : 0 < C_large := by dsimp [C_large]; positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_small_pos (le_max_left _ _), ?_⟩
  intro M N x Q a α β h2N hNM hxlo hxhi hNQ ha1 hax hbranch hα hβ
  obtain ⟨hx12, hlog1, hMx, _, hQx, hexpN⟩ :=
    regime_bounds hε h2N hNM hxlo hNQ ha1 hax hbranch
  have hlogx_pos : 0 < Real.log x := by linarith
  by_cases hxX₀ : x ≤ X₀
  · have hsmall := deltaPrimeHyp_le_small k a h2N hNM hNQ hMx hQx hxX₀ hα hβ
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hxX₀
    have hpow_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le hA.le
    have hfrac : 12 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A :=
      div_le_div₀ (by linarith) hx12 (Real.rpow_pos_of_pos hlogx_pos A) hpow_le
    have hstep : 2 * (2 * X₀) ^ (2 * k + 3) ≤ C_small * x / (Real.log x) ^ A := by
      have heq : 2 * (2 * X₀) ^ (2 * k + 3) = C_small * (12 / (Real.log X₀) ^ A) := by
        dsimp [C_small]
        have hpowX₀_ne : (Real.log X₀) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogX₀_pos A).ne'
        field_simp [hpowX₀_ne]
      rw [heq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfrac hC_small_pos.le
    have hmax : C_small * x / (Real.log x) ^ A ≤ max C_small C_large * x / (Real.log x) ^ A := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hlogx_pos A).le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    exact hsmall.trans (hstep.trans hmax)
  · push Not at hxX₀
    have hlogB_le_N : (Real.log x) ^ B + 1 ≤ N := (hX₀_exp x hxX₀.le).trans hexpN
    have hreg : UnresRegime M N x Q ε := ⟨h2N, hNM, hxlo, hxhi, hNQ, hbranch⟩
    have hlarge := deltaPrimeHyp_le_large k hA rfl hC_u hC_tau
      (fun α' β' hα' hβ' => hUnres_bound M N x Q a α' β' hreg ha1 hax hα' hβ')
      htau_bound h2N hNM hxlo hxhi hNQ hax hx12 hlog1 hMx hlogB_le_N hα hβ
    have hmax : C_large * x / (Real.log x) ^ A ≤ max C_small C_large * x / (Real.log x) ^ A := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hlogx_pos A).le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact hlarge.trans hmax

end FouvryRadziwill
