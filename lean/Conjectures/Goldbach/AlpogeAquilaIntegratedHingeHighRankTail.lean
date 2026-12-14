import Mathlib
import Conjectures.Goldbach.AlpogeAquilaHingeSmallFactorBoundedRank.Primes
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Defs
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.Parseval
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.CosineMertens
import Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail.ShiuSelberg

namespace Conjectures.Goldbach.AlpogeAquilaHighRank

open Finset

private lemma primeFactorsList_length_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).primeFactorsList.length = a.primeFactorsList.length + b.primeFactorsList.length := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hcop
    subst hb
    simp
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    · rw [(Nat.perm_primeFactorsList_mul ha hb).length_eq, List.length_append]

private lemma primeFactorsList_length_prime_pow {p e : ℕ} (hp : Nat.Prime p) :
    (p ^ e).primeFactorsList.length = e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, (Nat.perm_primeFactorsList_mul (pow_ne_zero e hp.ne_zero) hp.ne_zero).length_eq,
      List.length_append, ih, Nat.primeFactorsList_prime hp]
    simp

private lemma primeFactors_prime_pow {p e : ℕ} (hp : Nat.Prime p) (he : 1 ≤ e) :
    (p ^ e).primeFactors = {p} := by
  rw [Nat.primeFactors_pow p (by omega : e ≠ 0), hp.primeFactors]

private lemma prod_primeFactors_mul_of_coprime (f : ℕ → ℝ) {a b : ℕ} (hcop : Nat.Coprime a b) :
    (∏ p ∈ (a * b).primeFactors, f p) =
      (∏ p ∈ a.primeFactors, f p) * (∏ p ∈ b.primeFactors, f p) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa using hcop
    subst hb
    simp
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa using hcop
      subst ha1
      simp
    · rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma vonMangoldt_le_log_of_lt {N n : ℕ} (hn : n < N) :
    ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log (N : ℝ) := by
  have hle : ArithmeticFunction.vonMangoldt (N - n) ≤ Real.log ((N - n : ℕ) : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hpos : (0 : ℝ) < ((N - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - n)
  have hleN : ((N - n : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - n ≤ N)
  exact hle.trans (Real.log_le_log hpos hleN)

private lemma log_le_rpow_of_pos {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)).trans (by linarith)
  rw [Real.log_rpow hx] at h1
  exact (le_div_iff₀ ha).mpr (by linarith)

private lemma rpow_neg_half_from_bern (K : ℕ) (hK : 2 ≤ K) :
    ((51 / 50 : ℝ) ^ (-(K : ℝ) / 2)) ≤ 8 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hbern : 1 + (K : ℝ) * (1 / 50 : ℝ) ≤ (1 + (1 / 50 : ℝ)) ^ K :=
    one_add_mul_le_pow (by norm_num) K
  have hpow : (K : ℝ) / 50 ≤ (51 / 50 : ℝ) ^ K := by
    have heq : (1 + (1 / 50 : ℝ)) = 51 / 50 := by norm_num
    rw [heq] at hbern
    linarith
  have hpow_rpow : (51 / 50 : ℝ) ^ ((K : ℝ) / 2) = Real.sqrt ((51 / 50 : ℝ) ^ K) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (51 / 50 : ℝ) K, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hsqrt_le : Real.sqrt (K : ℝ) / 8 ≤ Real.sqrt ((51 / 50 : ℝ) ^ K) := by
    have h1 : Real.sqrt ((K : ℝ) / 50) ≤ Real.sqrt ((51 / 50 : ℝ) ^ K) := Real.sqrt_le_sqrt hpow
    have h2 : Real.sqrt (K : ℝ) / 8 ≤ Real.sqrt ((K : ℝ) / 50) := by
      rw [Real.sqrt_div hKpos.le]
      have h50 : Real.sqrt 50 ≤ 8 := by
        rw [Real.sqrt_le_iff]
        norm_num
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by norm_num)) h50
    exact h2.trans h1
  have hKrpow : (K : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (K : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hKpos.le, ← one_div]
  have hLHS : (51 / 50 : ℝ) ^ (-(K : ℝ) / 2) = 1 / Real.sqrt ((51 / 50 : ℝ) ^ K) := by
    rw [show -(K : ℝ) / 2 = -((K : ℝ) / 2) by ring, Real.rpow_neg (by norm_num), one_div, hpow_rpow]
  rw [hLHS, hKrpow]
  have hsK : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
  have hsP : 0 < Real.sqrt ((51 / 50 : ℝ) ^ K) := Real.sqrt_pos.mpr (by positivity)
  rw [mul_one_div, div_le_div_iff₀ hsP hsK]
  linarith

private lemma two_pow_card_le (C_pow : ℝ) (hCpow : ∀ (g : ℕ → ℝ) (n : ℕ), 1 ≤ n →
    g 1 = 1 → (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
    (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
    0 ≤ g n ∧ g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ))
    {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n < N) :
    (2 : ℝ) ^ n.primeFactors.card ≤ C_pow * (N : ℝ) ^ (4 / 100 : ℝ) := by
  let g : ℕ → ℝ := fun m => (2 : ℝ) ^ m.primeFactors.card
  have hg1 : g 1 = 1 := by simp [g]
  have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hcop
    dsimp only [g]
    have : ∀ m : ℕ, (2 : ℝ) ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, (2 : ℝ) := fun m => by simp
    rw [this, this, this]
    exact prod_primeFactors_mul_of_coprime (fun _ => (2 : ℝ)) hcop
  have hgpe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
    intro p e hp he
    dsimp only [g]
    rw [primeFactors_prime_pow hp he, Finset.card_singleton, pow_one]
    have h1 : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    exact ⟨by norm_num, by linarith⟩
  have hbd := (hCpow g n hn1 hg1 hgmul hgpe).2
  have hmono : (n : ℝ) ^ (4 / 100 : ℝ) ≤ (N : ℝ) ^ (4 / 100 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hnN.le) (by norm_num)
  have hCnn : 0 ≤ C_pow := by
    have h0 := (hCpow g 1 le_rfl hg1 hgmul hgpe).2
    simp [g] at h0
    linarith
  exact hbd.trans (mul_le_mul_of_nonneg_left hmono hCnn)

private noncomputable def wPrime (N T p : ℕ) : ℝ :=
  if (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ)) then
    4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  else
    7 / 5

private lemma wPrime_of_le {N T p : ℕ} (hle : (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ))) :
    wPrime N T p = 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) := by
  unfold wPrime
  split_ifs
  rfl

private lemma wPrime_of_not_le {N T p : ℕ} (hgt : ¬ ((p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ)))) :
    wPrime N T p = 7 / 5 := by
  unfold wPrime
  split_ifs
  rfl

private lemma wPrime_pos {N T p : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hp : Nat.Prime p) :
    0 < wPrime N T p := by
  unfold wPrime
  split_ifs
  · have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  · norm_num

private lemma wPrime_le_16 {N T p : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) (hp : Nat.Prime p) :
    wPrime N T p ≤ 16 := by
  unfold wPrime
  split_ifs with hle
  · have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
    have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hlogp : Real.log (p : ℝ) ≤ (1 / (T : ℝ)) * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log hppos hle
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < N) : (0 : ℝ) < (N : ℝ))] at h1
    have hfrac : (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := by
      rw [div_le_one hlogN]
      have hmul := mul_le_mul_of_nonneg_left hlogp hTpos.le
      have hsimp : (T : ℝ) * (1 / (T : ℝ) * Real.log (N : ℝ)) = Real.log (N : ℝ) := by
        field_simp
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have h4pi : 4 * Real.pi * ((T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ 4 * Real.pi * 1 :=
      mul_le_mul_of_nonneg_left hfrac (by positivity)
    linarith [show 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) =
      4 * Real.pi * ((T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring]
  · norm_num

private noncomputable def wWeight (N T n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, wPrime N T p

private lemma wWeight_pos {N T n : ℕ} (hN : 2 ≤ N) (hT : 1 ≤ T) :
    0 < wWeight N T n := by
  unfold wWeight
  exact Finset.prod_pos fun p hp => wPrime_pos hN hT (Nat.prime_of_mem_primeFactors hp)

private lemma split_primes_at (N : ℕ) (X : ℝ) (hX : ⌊X⌋₊ ≤ N) (f : ℕ → ℝ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, f p =
      (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, f p) +
      (∑ p ∈ (Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime, f p) := by
  have hunion : (Finset.Icc 1 N).filter Nat.Prime =
      ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime) ∪ ((Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases hle : p ≤ ⌊X⌋₊
      · exact Or.inl ⟨⟨h1, hle⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨h1, h2.trans hX⟩, hp⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  have hdisj : Disjoint ((Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊X⌋₊ N).filter Nat.Prime) := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1).1
    omega
  rw [hunion, Finset.sum_union hdisj]

private lemma piece_not_coprime_le (C_pow : ℝ) (hCpow : ∀ (g : ℕ → ℝ) (n : ℕ), 1 ≤ n →
    g 1 = 1 → (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
    (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
    0 ≤ g n ∧ g n ≤ C_pow * (n : ℝ) ^ (4 / 100 : ℝ))
    {N K : ℕ} (hN : 4 ≤ N) :
    ∑ n ∈ ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
        (fun n => ¬ Nat.Coprime n N),
      ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) *
        Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by
  classical
  let S := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
    (fun n => ¬ Nat.Coprime n N)
  let S' := S.filter (fun n => ArithmeticFunction.vonMangoldt (N - n) ≠ 0)
  have hsum_eq : ∑ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n =
      ∑ n ∈ S', ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n := by
    symm
    dsimp only [S']
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h0 : ArithmeticFunction.vonMangoldt (N - n) = 0
    · simp [h0]
    · simp [h0]
  rw [hsum_eq]
  have hcard : S'.card ≤ N.primeFactors.card * (Nat.log 2 N + 1) := by
    let Tset := N.primeFactors.biUnion fun q =>
      (Finset.Icc 1 (Nat.log 2 N + 1)).image fun e => N - q ^ e
    have hsub : S' ⊆ Tset := by
      intro n hn
      have hnS : n ∈ S := (Finset.mem_filter.mp hn).1
      have hLam : ArithmeticFunction.vonMangoldt (N - n) ≠ 0 := (Finset.mem_filter.mp hn).2
      have hnI : n ∈ Finset.Ico 2 N := (Finset.mem_filter.mp (Finset.mem_filter.mp hnS).1).1
      have hncop : ¬ Nat.Coprime n N := (Finset.mem_filter.mp hnS).2
      have hpp : IsPrimePow (N - n) := by
        by_contra hnot
        exact hLam (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨q, e, hq_prime, he_pos, hqe⟩ := hpp
      have hq : Nat.Prime q := Nat.prime_iff.mpr hq_prime
      have hg_ne1 : Nat.gcd n N ≠ 1 := hncop
      have hr : Nat.Prime (Nat.gcd n N).minFac := Nat.minFac_prime hg_ne1
      have hr_n : (Nat.gcd n N).minFac ∣ n := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left n N)
      have hr_N : (Nat.gcd n N).minFac ∣ N := (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right n N)
      have hr_sub : (Nat.gcd n N).minFac ∣ N - n := Nat.dvd_sub hr_N hr_n
      rw [← hqe] at hr_sub
      have hr_q : (Nat.gcd n N).minFac = q :=
        (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hr_sub)
      have hq_N : q ∣ N := hr_q ▸ hr_N
      have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hq_N, by omega⟩
      have he_le : e ≤ Nat.log 2 N + 1 := by
        have h2e : 2 ^ e ≤ N := calc
          2 ^ e ≤ q ^ e := Nat.pow_le_pow_left hq.two_le e
          _ = N - n := hqe
          _ ≤ N := Nat.sub_le N n
        have hlt : e ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by omega) h2e
        omega
      refine Finset.mem_biUnion.mpr ⟨q, hq_mem, Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨he_pos, he_le⟩, ?_⟩⟩
      have hle : n < N := (Finset.mem_Ico.mp hnI).2
      omega
    calc
      S'.card ≤ Tset.card := Finset.card_le_card hsub
      _ ≤ ∑ q ∈ N.primeFactors, ((Finset.Icc 1 (Nat.log 2 N + 1)).image fun e => N - q ^ e).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ N.primeFactors, (Nat.log 2 N + 1) := by
        refine Finset.sum_le_sum fun q _ => Finset.card_image_le.trans (by simp)
      _ = N.primeFactors.card * (Nat.log 2 N + 1) := by simp
  have hterm : ∀ n ∈ S', ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by
    intro n hn
    have hnS := (Finset.mem_filter.mp hn).1
    have hnI := (Finset.mem_filter.mp (Finset.mem_filter.mp hnS).1).1
    obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hnI
    have hL := vonMangoldt_le_log_of_lt hnN
    have hH := (hingeInt_le_two_pow N n (by omega) (by omega)).trans
      (two_pow_card_le C_pow hCpow (by omega) hnN)
    have hHnn : 0 ≤ hingeInt N n := by
      unfold hingeInt
      exact intervalIntegral.integral_nonneg (by norm_num) fun z _ => abs_nonneg _
    exact mul_le_mul hL hH hHnn (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hCnn : 0 ≤ C_pow := by
    have h0 := (hCpow (fun _ => 1) 1 le_rfl rfl (fun _ _ _ => by simp)
      (fun _ e _ _ => ⟨by norm_num, by
        have : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ e := one_le_pow₀ (by norm_num)
        linarith⟩)).2
    simp at h0
    linarith
  have hfac : 0 ≤ Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by
    have hlognn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    positivity
  have hcardR : (S'.card : ℝ) ≤ (N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcard
  calc
    ∑ n ∈ S', ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
      ≤ ∑ _n ∈ S', (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = (S'.card : ℝ) * (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ))) := by simp
    _ ≤ ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) *
        (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_right hcardR hfac
    _ = ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) *
        Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) := by ring

private lemma piece_card_le_one_le {N K : ℕ} (hN : 4 ≤ N) (hK : 2 ≤ K) :
    ∑ n ∈ ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
        (fun n => Nat.Coprime n N ∧ n.primeFactors.card ≤ 1),
      ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      (2 * Real.sqrt (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ) * 2) := by
  classical
  let S := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
    (fun n => Nat.Coprime n N ∧ n.primeFactors.card ≤ 1)
  have hcard : S.card ≤ Nat.sqrt N * (Nat.log 2 N + 1) := by
    let Tset := (Finset.Icc 1 (Nat.sqrt N)).biUnion fun p =>
      (Finset.Icc 1 (Nat.log 2 N + 1)).image fun e => p ^ e
    have hsub : S ⊆ Tset := by
      intro n hn
      have hn1 := Finset.mem_filter.mp hn
      have hn2 := Finset.mem_filter.mp hn1.1
      obtain ⟨h2n, hnN⟩ := Finset.mem_Ico.mp hn2.1
      have hlen : K < n.primeFactorsList.length := hn2.2
      have hcard1 : n.primeFactors.card ≤ 1 := hn1.2.2
      have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
      have hcard_eq1 : n.primeFactors.card = 1 := le_antisymm hcard1 (Finset.one_le_card.mpr hne)
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_eq1
      have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
      have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
      have hne_pow : n = p ^ n.factorization p := by
        have hfac := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization, hp_eq, Finset.prod_singleton] at hfac
        exact hfac.symm
      set e := n.factorization p
      have he_len : e = n.primeFactorsList.length := by
        have hlen' := primeFactorsList_length_prime_pow (e := e) hp
        rw [← hne_pow] at hlen'
        exact hlen'.symm
      have he3 : 3 ≤ e := by omega
      have hp_sq : p ^ 2 ≤ N := calc
        p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos (by omega)
        _ = n := hne_pow.symm
        _ ≤ N := hnN.le
      have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt'.mpr (by simpa [sq] using hp_sq)
      have he_le : e ≤ Nat.log 2 N + 1 := by
        have h2e : 2 ^ e ≤ N := calc
          2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
          _ = n := hne_pow.symm
          _ ≤ N := hnN.le
        have hlt := Nat.le_log_of_pow_le (by omega) h2e
        omega
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, hp_le_sqrt⟩,
        Finset.mem_image.mpr ⟨e, Finset.mem_Icc.mpr ⟨by omega, he_le⟩, hne_pow.symm⟩⟩
    calc
      S.card ≤ Tset.card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Finset.Icc 1 (Nat.sqrt N), ((Finset.Icc 1 (Nat.log 2 N + 1)).image fun e => p ^ e).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.sqrt N), (Nat.log 2 N + 1) := by
        refine Finset.sum_le_sum fun p _ => Finset.card_image_le.trans (by simp)
      _ = Nat.sqrt N * (Nat.log 2 N + 1) := by simp
  have hterm : ∀ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      Real.log (N : ℝ) * 2 := by
    intro n hn
    have hn1 := Finset.mem_filter.mp hn
    have hn2 := Finset.mem_filter.mp hn1.1
    obtain ⟨h2n, hnN⟩ := Finset.mem_Ico.mp hn2.1
    have hL := vonMangoldt_le_log_of_lt hnN
    have hH1 := hingeInt_le_two_pow N n (by omega) (by omega)
    have hpow2 : (2 : ℝ) ^ n.primeFactors.card ≤ 2 := by
      calc (2 : ℝ) ^ n.primeFactors.card ≤ (2 : ℝ) ^ 1 := pow_le_pow_right₀ (by norm_num) hn1.2.2
        _ = 2 := pow_one _
    have hHnn : 0 ≤ hingeInt N n := by
      unfold hingeInt
      exact intervalIntegral.integral_nonneg (by norm_num) fun z _ => abs_nonneg _
    exact mul_le_mul hL (hH1.trans hpow2) hHnn (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hsqrtR : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le N
  have hcardR : (S.card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by
    have h1 : (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    have h2 : (Nat.sqrt N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith [Real.sqrt_nonneg (N : ℝ)]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have hlognn : 0 ≤ Real.log (N : ℝ) * 2 :=
    mul_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (by norm_num)
  calc
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
      ≤ ∑ _n ∈ S, (Real.log (N : ℝ) * 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (Real.log (N : ℝ) * 2) := by simp
    _ ≤ (2 * Real.sqrt (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ) * 2) :=
      mul_le_mul_of_nonneg_right hcardR hlognn

private lemma piece_card_two_le (C_shiu : ℝ) (hCshiu_pos : 0 < C_shiu)
    (hShiu : ∀ (N : ℕ) (g : ℕ → ℝ), 2 ≤ N → Even N → g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
        ArithmeticFunction.vonMangoldt (N - n) * g n ≤
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)))
    {N K : ℕ} (hN : 4 ≤ N) (hNeven : Even N) (hK : 2 ≤ K) :
    ∑ n ∈ ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
        (fun n => Nat.Coprime n N ∧ n.primeFactors.card = 2),
      ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      (8 * C_shiu * Real.exp 3) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
        Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
  classical
  let g : ℕ → ℝ := fun n =>
    ((51 / 50 : ℝ) ^ n.primeFactorsList.length) *
      ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ))
  have hg1 : g 1 = 1 := by simp [g]
  have hgmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b := by
    intro a b hcop
    dsimp only [g]
    rw [primeFactorsList_length_mul_of_coprime hcop, pow_add,
      prod_primeFactors_mul_of_coprime _ hcop]
    ring
  have hgpe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
    intro p e hp he
    dsimp only [g]
    rw [primeFactorsList_length_prime_pow hp, primeFactors_prime_pow hp he, Finset.prod_singleton]
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hmin_nn : 0 ≤ min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) :=
      le_min zero_le_one (div_nonneg hlogp hlogN.le)
    have hmin_le : min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ 1 := min_le_left _ _
    have hpow_nn : 0 ≤ (51 / 50 : ℝ) ^ e := by positivity
    exact ⟨mul_nonneg hpow_nn hmin_nn, by nlinarith⟩
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := by
    intro n
    dsimp only [g]
    refine mul_nonneg (by positivity) (Finset.prod_nonneg fun p hp => ?_)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    exact le_min zero_le_one (div_nonneg hlogp hlogN.le)
  let S := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
    (fun n => Nat.Coprime n N ∧ n.primeFactors.card = 2)
  have hsub : S ⊆ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    exact Finset.mem_filter.mpr ⟨h2.1, h1.2.1⟩
  have hstep1 : ∑ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
        ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
          ArithmeticFunction.vonMangoldt (N - n) * g n := by
    rw [Finset.mul_sum]
    have hle_S : ∑ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
        ∑ n ∈ S, ((51 / 50 : ℝ) ^ (-(K : ℝ))) * (ArithmeticFunction.vonMangoldt (N - n) * g n) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 := Finset.mem_filter.mp hn
      have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp h2.1
      have hH := hingeInt_le_of_card_two N n (by omega) hn2 hnN h1.2.2
      have hprod_eq : (∏ p ∈ n.primeFactors, (Real.log (p : ℝ) / Real.log (N : ℝ))) =
          ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_le_N : p ≤ N := (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hnN.le
        have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
        have hdiv_le : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := by
          rw [div_le_one hlogN]
          exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hp_le_N)
        rw [min_eq_right hdiv_le]
      have hpow_ge : (1 : ℝ) ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) * ((51 / 50 : ℝ) ^ n.primeFactorsList.length) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
        refine Real.one_le_rpow (by norm_num) ?_
        have hKlt : (K : ℝ) < (n.primeFactorsList.length : ℝ) := by exact_mod_cast h2.2
        linarith
      have hprod_nn : 0 ≤ ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        refine Finset.prod_nonneg fun p hp => ?_
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact le_min zero_le_one (div_nonneg (Real.log_nonneg (by exact_mod_cast hpr.one_lt.le))
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))))
      have hH_le : hingeInt N n ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) * g n := by
        calc
          hingeInt N n ≤ ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
            rwa [← hprod_eq]
          _ = 1 * ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) := (one_mul _).symm
          _ ≤ (((51 / 50 : ℝ) ^ (-(K : ℝ))) * ((51 / 50 : ℝ) ^ n.primeFactorsList.length)) *
              ∏ p ∈ n.primeFactors, min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_ge hprod_nn
          _ = ((51 / 50 : ℝ) ^ (-(K : ℝ))) * g n := by dsimp only [g]; ring
      have hLnn : 0 ≤ ArithmeticFunction.vonMangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
      calc
        ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
          ≤ ArithmeticFunction.vonMangoldt (N - n) * (((51 / 50 : ℝ) ^ (-(K : ℝ))) * g n) :=
            mul_le_mul_of_nonneg_left hH_le hLnn
        _ = ((51 / 50 : ℝ) ^ (-(K : ℝ))) * (ArithmeticFunction.vonMangoldt (N - n) * g n) := by ring
    exact hle_S.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
      mul_nonneg (by positivity) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hg_nn n)))
  have hshiu_bd := hShiu N g (by omega) hNeven hg1 hgmul hgpe
  have hpsum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ) ≤ 3 := by
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ) ≤
        ((51 / 50 : ℝ) / Real.log (N : ℝ)) *
          ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hpr := (Finset.mem_filter.mp hp).2
      have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hgp : g p = (51 / 50 : ℝ) * min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) := by
        dsimp only [g]
        rw [Nat.primeFactorsList_prime hpr, hpr.primeFactors]
        simp
      rw [hgp]
      have hmin : min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) ≤ Real.log (p : ℝ) / Real.log (N : ℝ) :=
        min_le_right _ _
      have hstep : (51 / 50 : ℝ) * min 1 (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ) ≤
          (51 / 50 : ℝ) * (Real.log (p : ℝ) / Real.log (N : ℝ)) / (p : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin (by norm_num)) hppos.le
      exact hstep.trans_eq (by ring)
    have h2 : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        2 * Real.log (N : ℝ) := by
      have hfl := AlpogeAquilaHingeAux.sum_log_div_prime_le_real (N : ℝ)
        (by exact_mod_cast (by omega : 1 ≤ N))
      simpa [Nat.floor_natCast] using hfl
    have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hsimp : (51 / 50 : ℝ) / Real.log (N : ℝ) * (2 * Real.log (N : ℝ)) = 102 / 50 := by
      field_simp
      ring
    linarith
  have hKdecay : (51 / 50 : ℝ) ^ (-(K : ℝ)) ≤ 8 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hle1 : (51 / 50 : ℝ) ^ (-(K : ℝ)) ≤ (51 / 50 : ℝ) ^ (-(K : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hKnn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      linarith
    exact hle1.trans (rpow_neg_half_from_bern K hK)
  have hSpos : 0 < Sfun N := Sfun_pos N
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbase_nn : 0 ≤ C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by positivity
  calc
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
      ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
          (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ))) :=
        hstep1.trans (mul_le_mul_of_nonneg_left hshiu_bd (by positivity))
    _ ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
          (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * Real.exp 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpsum) hbase_nn
    _ ≤ (8 * (K : ℝ) ^ (-(1 / 2 : ℝ))) *
          (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * Real.exp 3) :=
        mul_le_mul_of_nonneg_right hKdecay (by positivity)
    _ = (8 * C_shiu * Real.exp 3) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
          Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by ring

private lemma dyadic_F1_le (C_shiu C_inv : ℝ) (hCshiu_pos : 0 < C_shiu)
    (hShiu : ∀ (N : ℕ) (g : ℕ → ℝ), 2 ≤ N → Even N → g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
        ArithmeticFunction.vonMangoldt (N - n) * g n ≤
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)))
    (hInv : ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C_inv)
    {N K j : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    let T := 2 ^ j
    let A := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
      (fun n => Nat.Coprime n N ∧ 3 ≤ n.primeFactors.card)
    ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n ≤
      ((51 / 50 : ℝ) ^ (-(K : ℝ))) * C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
  classical
  intro T A
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hAsub : A ⊆ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    exact Finset.mem_filter.mpr ⟨h2.1, h1.2.1⟩
  let g1 : ℕ → ℝ := fun n => ((51 / 50 : ℝ) ^ n.primeFactorsList.length) * wWeight N T n
  have hg1_one : g1 1 = 1 := by simp [g1, wWeight]
  have hg1_mul : ∀ a b : ℕ, Nat.Coprime a b → g1 (a * b) = g1 a * g1 b := by
    intro a b hcop
    dsimp only [g1, wWeight]
    rw [primeFactorsList_length_mul_of_coprime hcop, pow_add,
      prod_primeFactors_mul_of_coprime _ hcop]
    ring
  have hg1_pe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
      0 ≤ g1 (p ^ e) ∧ g1 (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
    intro p e hp he
    dsimp only [g1, wWeight]
    rw [primeFactorsList_length_prime_pow hp, primeFactors_prime_pow hp he, Finset.prod_singleton]
    have hwpos := wPrime_pos (N := N) (T := T) (by omega) hT1 hp
    have hwle := wPrime_le_16 (N := N) (T := T) (by omega) hT1 hp
    exact ⟨mul_nonneg (by positivity) hwpos.le, by nlinarith [show (0 : ℝ) ≤ (51 / 50 : ℝ) ^ e by positivity]⟩
  have hF1_step : ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n ≤
      ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
        ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
          ArithmeticFunction.vonMangoldt (N - n) * g1 n := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hAsub fun n _ _ =>
        mul_nonneg (by positivity) (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (mul_nonneg (by positivity) (wWeight_pos (by omega) hT1).le)))
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    have hpow_ge : (1 : ℝ) ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) * ((51 / 50 : ℝ) ^ n.primeFactorsList.length) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      have hKlt : (K : ℝ) < (n.primeFactorsList.length : ℝ) := by exact_mod_cast h2.2
      linarith
    have hLnn : 0 ≤ ArithmeticFunction.vonMangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
    have hwnn : 0 ≤ wWeight N T n := (wWeight_pos (by omega) hT1).le
    have hstep : wWeight N T n ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) * g1 n := by
      dsimp only [g1]
      nlinarith
    calc
      ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n
        ≤ ArithmeticFunction.vonMangoldt (N - n) * (((51 / 50 : ℝ) ^ (-(K : ℝ))) * g1 n) :=
          mul_le_mul_of_nonneg_left hstep hLnn
      _ = ((51 / 50 : ℝ) ^ (-(K : ℝ))) * (ArithmeticFunction.vonMangoldt (N - n) * g1 n) := by ring
  set X_T : ℝ := (N : ℝ) ^ (1 / (T : ℝ))
  have hXT_ge1 : 1 ≤ X_T := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hXT_leN : X_T ≤ (N : ℝ) := by
    have h1 : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hT1) hTpos.le
    calc X_T = (N : ℝ) ^ (1 / (T : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) h1
      _ = (N : ℝ) := Real.rpow_one _
  have hflXT_leN : ⌊X_T⌋₊ ≤ N := by
    have h := Nat.floor_le_floor hXT_leN
    simpa [Nat.floor_natCast] using h
  have hg1_psum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ) ≤
      (357 / 250 : ℝ) * Real.log (T : ℝ) + (28 + (357 / 250 : ℝ) * C_inv) := by
    rw [split_primes_at N X_T hflXT_leN]
    have hlow : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g1 p / (p : ℝ) ≤ 28 := by
      have h1 : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g1 p / (p : ℝ) =
          ((51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ)) *
            ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hple : (p : ℝ) ≤ X_T :=
          (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        have hgp : g1 p = (51 / 50 : ℝ) * wPrime N T p := by
          dsimp only [g1, wWeight]
          rw [Nat.primeFactorsList_prime hpr, hpr.primeFactors]
          simp
        rw [hgp, wPrime_of_le hple]
        ring
      rw [h1]
      have h2 := AlpogeAquilaHingeAux.sum_log_div_prime_le_real X_T hXT_ge1
      have hlogXT : Real.log X_T = Real.log (N : ℝ) / (T : ℝ) := by
        dsimp only [X_T]
        rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]
        ring
      rw [hlogXT] at h2
      have h3 := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ (51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ))
      have hsimp : (51 / 50 : ℝ) * 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ) *
          (2 * (Real.log (N : ℝ) / (T : ℝ))) = (51 / 50 : ℝ) * 8 * Real.pi := by
        field_simp
        ring
      rw [hsimp] at h3
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      linarith
    have hhigh : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g1 p / (p : ℝ) ≤
        (357 / 250 : ℝ) * (Real.log (T : ℝ) + C_inv) := by
      have h1 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g1 p / (p : ℝ) =
          (357 / 250 : ℝ) * ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr := (Finset.mem_filter.mp hp).2
        have hpgt : ¬ ((p : ℝ) ≤ X_T) := by
          intro hle
          have hfl := Nat.le_floor hle
          have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
          omega
        have hgp : g1 p = (51 / 50 : ℝ) * wPrime N T p := by
          dsimp only [g1, wWeight]
          rw [Nat.primeFactorsList_prime hpr, hpr.primeFactors]
          simp
        rw [hgp, wPrime_of_not_le hpgt]
        ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (hInv N T (by omega) hT1) (by norm_num)
    linarith
  have hS1 := hShiu N g1 (by omega) hNeven hg1_one hg1_mul hg1_pe
  have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ)) ≤
      Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
    calc
      Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ))
        ≤ Real.exp ((357 / 250 : ℝ) * Real.log (T : ℝ) + (28 + (357 / 250 : ℝ) * C_inv)) :=
          Real.exp_le_exp.mpr hg1_psum
      _ = Real.exp (28 + (357 / 250 : ℝ) * C_inv) * Real.exp (Real.log (T : ℝ) * (357 / 250 : ℝ)) := by
          rw [Real.exp_add, mul_comm]; congr 2; ring
      _ = Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) := by
          rw [Real.rpow_def_of_pos hTpos]
  have hSpos := Sfun_pos N
  have hbase_nn : 0 ≤ C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by positivity
  calc
    ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n
      ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
          (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g1 p / (p : ℝ))) :=
        hF1_step.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
    _ ≤ ((51 / 50 : ℝ) ^ (-(K : ℝ))) *
          (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
            (Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hbase_nn) (by positivity)
    _ = _ := by ring

private lemma sin_sq_div_wPrime_le {N T m p : ℕ} (hN : 4 ≤ N) (hT : 1 ≤ T)
    (hm2T : m < 2 * T) (hp : Nat.Prime p) (hple : (p : ℝ) ≤ (N : ℝ) ^ (1 / (T : ℝ))) :
    4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
        wPrime N T p ≤
      4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) := by
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hpi : 0 < Real.pi := Real.pi_pos
  set x : ℝ := Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  set y : ℝ := Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)
  have hx_nn : 0 ≤ x := by positivity
  have hy_pos : 0 < y := by positivity
  have hx_le : x ≤ 2 * y := by
    have hmle : (m : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hm2T.le
    have hfac : 0 ≤ Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hmle hfac
    dsimp only [x, y]
    linarith [show Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) =
      (m : ℝ) * (Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring,
      show 2 * (Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ)) =
      2 * (T : ℝ) * (Real.pi * Real.log (p : ℝ) / Real.log (N : ℝ)) by ring]
  have hsin_abs : |Real.sin x| ≤ 2 * y := by
    calc |Real.sin x| ≤ |x| := Real.abs_sin_le_abs
      _ = x := abs_of_nonneg hx_nn
      _ ≤ 2 * y := hx_le
  have hsin_sq : (Real.sin x) ^ 2 ≤ (2 * y) ^ 2 := by
    rw [← sq_abs (Real.sin x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin_abs 2
  have hw_eq : wPrime N T p = 4 * y := by
    rw [wPrime_of_le hple]
    dsimp only [y]
    ring
  rw [hw_eq, show 4 * Real.pi * (T : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ) = 4 * y by
    dsimp only [y]; ring]
  rw [div_le_iff₀ (by positivity)]
  nlinarith

private lemma dyadic_F2_le (C_shiu C_sin : ℝ) (hCshiu_pos : 0 < C_shiu)
    (hShiu : ∀ (N : ℕ) (g : ℕ → ℝ), 2 ≤ N → Even N → g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
        ArithmeticFunction.vonMangoldt (N - n) * g n ≤
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)))
    (hSin : ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C_sin)
    {N K j : ℕ} (hN : 4 ≤ N) (hNeven : Even N) :
    let T := 2 ^ j
    let A := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
      (fun n => Nat.Coprime n N ∧ 3 ≤ n.primeFactors.card)
    ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n) ≤
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) := by
  classical
  intro T A
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hAsub : A ⊆ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N) := by
    intro n hn
    have h1 := Finset.mem_filter.mp hn
    have h2 := Finset.mem_filter.mp h1.1
    exact Finset.mem_filter.mpr ⟨h2.1, h1.2.1⟩
  set X_T : ℝ := (N : ℝ) ^ (1 / (T : ℝ))
  have hXT_ge1 : 1 ≤ X_T := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have hXT_leN : X_T ≤ (N : ℝ) := by
    have h1 : 1 / (T : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hT1) hTpos.le
    calc X_T = (N : ℝ) ^ (1 / (T : ℝ)) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) h1
      _ = (N : ℝ) := Real.rpow_one _
  have hflXT_leN : ⌊X_T⌋₊ ≤ N := by
    have h := Nat.floor_le_floor hXT_leN
    simpa [Nat.floor_natCast] using h
  let g2 : ℕ → ℕ → ℝ := fun m n =>
    ∏ p ∈ n.primeFactors,
      (4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / wPrime N T p)
  have hF2_swap : ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n) =
      ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) *
        ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * g2 m n := by
    have hinner : ∀ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n) =
        ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) * (ArithmeticFunction.vonMangoldt (N - n) * g2 m n) := by
      intro n _
      unfold dyadicBlock
      rw [show 2 ^ (j + 1) = 2 * T by simp [T, pow_succ'], Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hdiv : sinProd N m n / wWeight N T n = g2 m n := by
        dsimp only [sinProd, wWeight, g2]
        rw [Finset.prod_div_distrib]
      rw [← hdiv]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  have hF2_m : ∀ m ∈ Finset.Ico T (2 * T),
      ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * g2 m n ≤
        C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
          Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
    intro m hm
    obtain ⟨hTm, hm2T⟩ := Finset.mem_Ico.mp hm
    have hm1 : 1 ≤ m := le_trans hT1 hTm
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hg2_one : g2 m 1 = 1 := by simp [g2]
    have hg2_mul : ∀ a b : ℕ, Nat.Coprime a b → g2 m (a * b) = g2 m a * g2 m b := fun a b hcop =>
      prod_primeFactors_mul_of_coprime _ hcop
    have hg2_pe : ∀ p e : ℕ, Nat.Prime p → 1 ≤ e →
        0 ≤ g2 m (p ^ e) ∧ g2 m (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e) := by
      intro p e hp he
      dsimp only [g2]
      rw [primeFactors_prime_pow hp he, Finset.prod_singleton]
      have hwpos := wPrime_pos (N := N) (T := T) (by omega) hT1 hp
      have hnn : 0 ≤ 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
          wPrime N T p := div_nonneg (by positivity) hwpos.le
      refine ⟨hnn, ?_⟩
      have hpow1 : (1 : ℝ) ≤ (51 / 50 : ℝ) ^ e := one_le_pow₀ (by norm_num)
      suffices h16 : 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
          wPrime N T p ≤ 16 by linarith
      by_cases hle : (p : ℝ) ≤ X_T
      · have hq := sin_sq_div_wPrime_le hN hT1 hm2T hp hle
        have hw16 := wPrime_le_16 (N := N) (T := T) (by omega) hT1 hp
        rw [wPrime_of_le hle] at hw16
        exact hq.trans hw16
      · rw [wPrime_of_not_le hle]
        have hs1 := Real.sin_sq_le_one (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))
        linarith
    have hg2_nn : ∀ n : ℕ, 0 ≤ g2 m n := fun n =>
      Finset.prod_nonneg fun p hp =>
        div_nonneg (by positivity) (wPrime_pos (by omega) hT1 (Nat.prime_of_mem_primeFactors hp)).le
    have hsub_sum : ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * g2 m n ≤
        ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
          ArithmeticFunction.vonMangoldt (N - n) * g2 m n :=
      Finset.sum_le_sum_of_subset_of_nonneg hAsub fun n _ _ =>
        mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hg2_nn n)
    have hS2 := hShiu N (g2 m) (by omega) hNeven hg2_one hg2_mul hg2_pe
    have hg2_psum : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ) ≤
        (101 / 70 : ℝ) * Real.log (T : ℝ) + (28 + (5 / 7 : ℝ) * C_sin) := by
      rw [split_primes_at N X_T hflXT_leN]
      have hlow : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g2 m p / (p : ℝ) ≤ 26 := by
        have h1 : ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, g2 m p / (p : ℝ) ≤
            (4 * Real.pi * (T : ℝ) / Real.log (N : ℝ)) *
              ∑ p ∈ (Finset.Icc 1 ⌊X_T⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hple : (p : ℝ) ≤ X_T :=
            (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
          have hgp : g2 m p = 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
              wPrime N T p := by
            dsimp only [g2]; rw [hpr.primeFactors, Finset.prod_singleton]
          rw [hgp]
          have hq := sin_sq_div_wPrime_le hN hT1 hm2T hpr hple
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
          exact (div_le_div_of_nonneg_right hq hppos.le).trans_eq (by ring)
        have h2 := AlpogeAquilaHingeAux.sum_log_div_prime_le_real X_T hXT_ge1
        have hlogXT : Real.log X_T = Real.log (N : ℝ) / (T : ℝ) := by
          dsimp only [X_T]; rw [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))]; ring
        rw [hlogXT] at h2
        have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hsimp : 4 * Real.pi * (T : ℝ) / Real.log (N : ℝ) * (2 * (Real.log (N : ℝ) / (T : ℝ))) =
            8 * Real.pi := by field_simp; ring
        rw [hsimp] at h3
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        linarith
      have hhigh : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g2 m p / (p : ℝ) ≤
          (101 / 70 : ℝ) * Real.log (T : ℝ) + (2 + (5 / 7 : ℝ) * C_sin) := by
        have h1 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime, g2 m p / (p : ℝ) =
            (5 / 7 : ℝ) * ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpr := (Finset.mem_filter.mp hp).2
          have hpgt : ¬ ((p : ℝ) ≤ X_T) := by
            intro hle
            have hfl := Nat.le_floor hle
            have hlt := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            omega
          have hgp : g2 m p = 4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 /
              wPrime N T p := by
            dsimp only [g2]; rw [hpr.primeFactors, Finset.prod_singleton]
          rw [hgp, wPrime_of_not_le hpgt]
          ring
        rw [h1]
        have hsub_Ioc : (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime ⊆
            (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime := by
          intro p hp
          obtain ⟨hpI, hpr⟩ := Finset.mem_filter.mp hp
          obtain ⟨hgt, hleN⟩ := Finset.mem_Ioc.mp hpI
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hleN⟩, hpr⟩
          have hpow_le : (N : ℝ) ^ (1 / (m : ℝ)) ≤ X_T := by
            dsimp only [X_T]
            refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) ?_
            exact one_div_le_one_div_of_le hTpos (by exact_mod_cast hTm)
          have hfl_le : ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ ≤ ⌊X_T⌋₊ := Nat.floor_le_floor hpow_le
          omega
        have h2 : ∑ p ∈ (Finset.Ioc ⌊X_T⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
            ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
              4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Ioc fun p _ _ => by positivity
        have h3 := h2.trans (hSin N m (by omega) hm1)
        have hlogm : Real.log (m : ℝ) ≤ Real.log (T : ℝ) + Real.log 2 := by
          have hm2 : (m : ℝ) ≤ 2 * (T : ℝ) := by exact_mod_cast hm2T.le
          calc Real.log (m : ℝ) ≤ Real.log (2 * (T : ℝ)) := Real.log_le_log hmpos hm2
            _ = Real.log 2 + Real.log (T : ℝ) := Real.log_mul (by norm_num) hTpos.ne'
            _ = Real.log (T : ℝ) + Real.log 2 := add_comm _ _
        have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
        have hmul := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 5 / 7)
        linarith
      linarith
    have hexp : Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ)) ≤
        Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
      calc
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ))
          ≤ Real.exp ((101 / 70 : ℝ) * Real.log (T : ℝ) + (28 + (5 / 7 : ℝ) * C_sin)) :=
            Real.exp_le_exp.mpr hg2_psum
        _ = Real.exp (28 + (5 / 7 : ℝ) * C_sin) * Real.exp (Real.log (T : ℝ) * (101 / 70 : ℝ)) := by
            rw [Real.exp_add, mul_comm]; congr 2; ring
        _ = Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ) := by
            rw [Real.rpow_def_of_pos hTpos]
    have hSpos := Sfun_pos N
    have hbase_nn : 0 ≤ C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by positivity
    calc
      ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * g2 m n
        ≤ C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
            Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g2 m p / (p : ℝ)) :=
          hsub_sum.trans hS2
      _ ≤ C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
            (Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp hbase_nn
      _ = _ := by ring
  rw [hF2_swap]
  have hSpos := Sfun_pos N
  set B2 : ℝ := C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
    Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ (101 / 70 : ℝ)
  have hB2_nn : 0 ≤ B2 := by positivity
  have hsum1 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) *
      ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * g2 m n ≤
      (∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4)) * B2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hF2_m m hm) (by positivity)
  have hinv4 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) ≤ (T : ℝ) ^ (-3 : ℝ) := by
    have h1 : ∑ m ∈ Finset.Ico T (2 * T), (1 / (m : ℝ) ^ 4) ≤
        ∑ _m ∈ Finset.Ico T (2 * T), (1 / (T : ℝ) ^ 4) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hTm : (T : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hTpos.le hTm 4)
    have hcard : (Finset.Ico T (2 * T)).card = T := by
      rw [Nat.card_Ico]
      omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at h1
    have hsimp : (T : ℝ) * (1 / (T : ℝ) ^ 4) = (T : ℝ) ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hTpos.le, Real.rpow_natCast]
      field_simp
    linarith
  have hmul := hsum1.trans (mul_le_mul_of_nonneg_right hinv4 hB2_nn)
  have hcomb : (T : ℝ) ^ (-3 : ℝ) * B2 =
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) := by
    dsimp only [B2]
    have hTpow : (T : ℝ) ^ ((101 / 70 : ℝ) - 3) = (T : ℝ) ^ (101 / 70 : ℝ) * (T : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_add hTpos, sub_eq_add_neg]
    rw [hTpow]; ring
  linarith

private lemma dyadic_slice_le (C_shiu C_inv C_sin : ℝ)
    (hCshiu_pos : 0 < C_shiu) (hCinv_pos : 0 < C_inv) (hCsin_pos : 0 < C_sin)
    (hShiu : ∀ (N : ℕ) (g : ℕ → ℝ), 2 ≤ N → Even N → g 1 = 1 →
      (∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b) →
      (∀ p e : ℕ, Nat.Prime p → 1 ≤ e → 0 ≤ g (p ^ e) ∧ g (p ^ e) ≤ 16 * ((51 / 50 : ℝ) ^ e)) →
      ∑ n ∈ (Finset.Ico 2 N).filter (fun n => Nat.Coprime n N),
        ArithmeticFunction.vonMangoldt (N - n) * g n ≤
      C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
        Real.exp (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, g p / (p : ℝ)))
    (hInv : ∀ (N T : ℕ), 2 ≤ N → 1 ≤ T →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (T : ℝ))⌋₊ N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        Real.log (T : ℝ) + C_inv)
    (hSin : ∀ (N m : ℕ), 2 ≤ N → 1 ≤ m →
      ∑ p ∈ (Finset.Ioc ⌊(N : ℝ) ^ (1 / (m : ℝ))⌋₊ N).filter Nat.Prime,
        4 * (Real.sin (Real.pi * (m : ℝ) * Real.log (p : ℝ) / Real.log (N : ℝ))) ^ 2 / (p : ℝ) ≤
        (2 + 1 / 50 : ℝ) * Real.log (m : ℝ) + C_sin)
    {N K j : ℕ} (hN : 4 ≤ N) (hNeven : Even N) (hK : 2 ≤ K) :
    ∑ n ∈ ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
        (fun n => Nat.Coprime n N ∧ 3 ≤ n.primeFactors.card),
      ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n) ≤
      (8 * C_shiu * Real.exp (28 + C_inv + C_sin)) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
        Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j := by
  classical
  set T : ℕ := 2 ^ j
  have hT1 : 1 ≤ T := Nat.one_le_pow j 2 (by omega)
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let A := ((Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)).filter
    (fun n => Nat.Coprime n N ∧ 3 ≤ n.primeFactors.card)
  let u : ℕ → ℝ := fun n => Real.sqrt (ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n)
  let v : ℕ → ℝ := fun n =>
    Real.sqrt (ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n))
  have huv : ∀ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n) =
      u n * v n := by
    intro n _
    dsimp only [u, v]
    have hL : 0 ≤ ArithmeticFunction.vonMangoldt (N - n) := ArithmeticFunction.vonMangoldt_nonneg
    have hw : 0 < wWeight N T n := wWeight_pos (by omega) hT1
    have hd : 0 ≤ dyadicBlock N j n := dyadicBlock_nonneg N j n
    rw [← Real.sqrt_mul (mul_nonneg hL hw.le)]
    have heq : ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n *
        (ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n)) =
        (ArithmeticFunction.vonMangoldt (N - n)) ^ 2 * dyadicBlock N j n := by
      field_simp [hw.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL]
  have hCS_sq : (∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n)) ^ 2 ≤
      (∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n) *
        (∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n)) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq A u v
    have hu2 : ∀ n ∈ A, u n ^ 2 = ArithmeticFunction.vonMangoldt (N - n) * wWeight N T n := fun n _ =>
      Real.sq_sqrt (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (wWeight_pos (by omega) hT1).le)
    have hv2 : ∀ n ∈ A, v n ^ 2 =
        ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n) := fun n _ =>
      Real.sq_sqrt (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (div_nonneg (dyadicBlock_nonneg N j n) (wWeight_pos (by omega) hT1).le))
    rw [Finset.sum_congr rfl huv]
    simpa only [Finset.sum_congr rfl hu2, Finset.sum_congr rfl hv2] using h1
  have hF1_bd := dyadic_F1_le C_shiu C_inv hCshiu_pos hShiu hInv (K := K) (j := j) hN hNeven
  have hF2_bd := dyadic_F2_le C_shiu C_sin hCshiu_pos hShiu hSin (K := K) (j := j) hN hNeven
  have hF2_nn : 0 ≤ ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * (dyadicBlock N j n / wWeight N T n) :=
    Finset.sum_nonneg fun n _ =>
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (div_nonneg (dyadicBlock_nonneg N j n) (wWeight_pos (by omega) hT1).le)
  have hSpos := Sfun_pos N
  have hTexp : (T : ℝ) ^ (357 / 250 : ℝ) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3) ≤
      (((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 := by
    rw [← Real.rpow_add hTpos]
    have hbase : (T : ℝ) = (2 : ℝ) ^ (j : ℝ) := by
      dsimp only [T]; rw [Real.rpow_natCast]; norm_cast
    rw [hbase, ← Real.rpow_mul (by norm_num)]
    have hRHS : (((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 = (2 : ℝ) ^ ((j : ℝ) * (-(1 / 10 : ℝ))) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 20 : ℝ))) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rw [hRHS]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hjnn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    nlinarith
  have hKsq : (51 / 50 : ℝ) ^ (-(K : ℝ)) ≤ (8 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 := by
    have h1 := rpow_neg_half_from_bern K hK
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    have hsq : ((51 / 50 : ℝ) ^ (-(K : ℝ) / 2)) ^ 2 = (51 / 50 : ℝ) ^ (-(K : ℝ)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    rwa [hsq] at h2
  have hexp_le : Real.exp (28 + (357 / 250 : ℝ) * C_inv) * Real.exp (28 + (5 / 7 : ℝ) * C_sin) ≤
      (Real.exp (28 + C_inv + C_sin)) ^ 2 := by
    rw [← Real.exp_add, sq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hprod_bd : (∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n)) ^ 2 ≤
      ((8 * C_shiu * Real.exp (28 + C_inv + C_sin)) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
        Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 := by
    have h1 := hCS_sq.trans (mul_le_mul hF1_bd hF2_bd hF2_nn (by positivity))
    have hmul_id : ((51 / 50 : ℝ) ^ (-(K : ℝ))) * C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
          Real.exp (28 + (357 / 250 : ℝ) * C_inv) * (T : ℝ) ^ (357 / 250 : ℝ) *
        (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) *
          Real.exp (28 + (5 / 7 : ℝ) * C_sin) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3)) =
        (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 *
          (((51 / 50 : ℝ) ^ (-(K : ℝ))) *
            (Real.exp (28 + (357 / 250 : ℝ) * C_inv) * Real.exp (28 + (5 / 7 : ℝ) * C_sin)) *
            ((T : ℝ) ^ (357 / 250 : ℝ) * (T : ℝ) ^ ((101 / 70 : ℝ) - 3))) := by ring
    have hRHS_id : ((8 * C_shiu * Real.exp (28 + C_inv + C_sin)) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
        Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2 =
        (C_shiu * Sfun N * ((N : ℝ) / Real.log (N : ℝ))) ^ 2 *
          ((8 * (K : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 *
            (Real.exp (28 + C_inv + C_sin)) ^ 2 *
            (((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j) ^ 2) := by ring
    rw [hmul_id] at h1
    rw [hRHS_id]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact mul_le_mul (mul_le_mul hKsq hexp_le (by positivity) (by positivity)) hTexp
      (by positivity) (by positivity)
  have hRHS_nn : 0 ≤ (8 * C_shiu * Real.exp (28 + C_inv + C_sin)) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
      Sfun N * ((N : ℝ) / Real.log (N : ℝ)) * ((2 : ℝ) ^ (-(1 / 20 : ℝ))) ^ j := by positivity
  have hLHS_nn : 0 ≤ ∑ n ∈ A, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n) :=
    Finset.sum_nonneg fun n _ => mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hsq := Real.sqrt_le_sqrt hprod_bd
  rw [Real.sqrt_sq hLHS_nn, Real.sqrt_sq hRHS_nn] at hsq
  exact hsq

private theorem main_high_rank_tail :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ K : ℕ, 2 ≤ K → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        (∑ n ∈ (Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length),
          ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n)
        ≤ C * (K : ℝ) ^ (-δ) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by
  classical
  obtain ⟨C_shiu, hCshiu_pos, hShiu⟩ := shiu_selberg_shifted_primes
  obtain ⟨C_pow, hCpow_pos, hCpow⟩ := mult_le_rpow
  obtain ⟨C_inv, hCinv_pos, hInv⟩ := sum_inv_prime_tail_upper
  obtain ⟨C_sin, hCsin_pos, hSin⟩ := sum_sinSq_div_prime_upper
  set q : ℝ := (2 : ℝ) ^ (-(1 / 20 : ℝ))
  have hq_pos : 0 < q := by positivity
  have hq_lt1 : q < 1 := by
    dsimp only [q]
    have h1 : (2 : ℝ) ^ (-(1 / 20 : ℝ)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    simpa using h1
  set C_dyad : ℝ := (8 * C_shiu * Real.exp (28 + C_inv + C_sin)) / (1 - q)
  set C_main : ℝ := 8 * C_shiu * Real.exp 3 + C_dyad + 3
  refine ⟨C_main, 1 / 2, by positivity, by norm_num, ?_⟩
  intro K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
  set M_err : ℝ := max 10000 ((100000 * (C_pow + 1) * (K : ℝ)) ^ 40)
  refine ⟨max 4 (Nat.ceil M_err), le_max_left _ _, ?_⟩
  intro N hN hNeven
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M_err ≤ (N : ℝ) :=
    (Nat.le_ceil M_err).trans (by exact_mod_cast (le_trans (le_max_right _ _) hN))
  have hN_ge : (100000 * (C_pow + 1) * (K : ℝ)) ^ 40 ≤ (N : ℝ) :=
    (le_max_right _ _).trans hNM
  have hN10000 : (10000 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hNM
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hNpow : 100000 * (C_pow + 1) * (K : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hN_ge (by norm_num : (0 : ℝ) ≤ 1 / 40)
    rw [← Real.rpow_natCast _ 40, ← Real.rpow_mul (by positivity)] at h1
    simpa using h1
  have hlog_bd : Real.log (N : ℝ) ≤ 200 * (N : ℝ) ^ (1 / 200 : ℝ) := by
    have h1 := log_le_rpow_of_pos hNpos (by norm_num : (0 : ℝ) < 1 / 200)
    linarith
  let All := (Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length)
  let S0 := All.filter (fun n => ¬ Nat.Coprime n N)
  let S1 := All.filter (fun n => Nat.Coprime n N ∧ n.primeFactors.card ≤ 1)
  let S2 := All.filter (fun n => Nat.Coprime n N ∧ n.primeFactors.card = 2)
  let S3 := All.filter (fun n => Nat.Coprime n N ∧ 3 ≤ n.primeFactors.card)
  have hpart : ∀ f : ℕ → ℝ, ∑ n ∈ All, f n =
      (∑ n ∈ S0, f n) + (∑ n ∈ S1, f n) + (∑ n ∈ S2, f n) + (∑ n ∈ S3, f n) := by
    intro f
    have hAll : All = S0 ∪ (S1 ∪ (S2 ∪ S3)) := by
      ext n
      simp only [S0, S1, S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hn
        by_cases hc : Nat.Coprime n N
        · by_cases h1 : n.primeFactors.card ≤ 1
          · exact Or.inr (Or.inl ⟨hn, hc, h1⟩)
          · by_cases h2 : n.primeFactors.card = 2
            · exact Or.inr (Or.inr (Or.inl ⟨hn, hc, h2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨hn, hc, by omega⟩))
        · exact Or.inl ⟨hn, hc⟩
      · rintro (⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
    have hd23 : Disjoint S2 S3 := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_filter.mp h1).2.2; have := (Finset.mem_filter.mp h2).2.2; omega
    have hd123 : Disjoint S1 (S2 ∪ S3) := Finset.disjoint_left.mpr fun n h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2.2
      rcases Finset.mem_union.mp h2 with hb | hb
      · have := (Finset.mem_filter.mp hb).2.2; omega
      · have := (Finset.mem_filter.mp hb).2.2; omega
    have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ S3)) := Finset.disjoint_left.mpr fun n h1 h2 => by
      have ha := (Finset.mem_filter.mp h1).2
      rcases Finset.mem_union.mp h2 with hb | hb
      · exact ha (Finset.mem_filter.mp hb).2.1
      · rcases Finset.mem_union.mp hb with hc | hc
        · exact ha (Finset.mem_filter.mp hc).2.1
        · exact ha (Finset.mem_filter.mp hc).2.1
    rw [hAll, Finset.sum_union hd0, Finset.sum_union hd123, Finset.sum_union hd23]
    ring
  rw [hpart]
  have hKinv_le : (1 : ℝ) / (K : ℝ) ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hKpos.le, one_div]
    refine inv_anti₀ (Real.rpow_pos_of_pos hKpos _) ?_
    calc (K : ℝ) ^ (1 / 2 : ℝ) ≤ (K : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ K)) (by norm_num)
      _ = (K : ℝ) := Real.rpow_one _
  have h1leS : 1 ≤ Sfun N := one_le_Sfun N
  have hNlog_nn : 0 ≤ (N : ℝ) / Real.log (N : ℝ) := by positivity
  -- Bound S0
  have hS0 : ∑ n ∈ S0, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h0 := piece_not_coprime_le C_pow hCpow (K := K) hN4
    have hlog2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
      have h2le : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) h2le
      rw [Real.log_pow] at hlog
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast; nlinarith
    have hpf_le : (N.primeFactors.card : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have h2le : 2 ^ N.primeFactors.card ≤ N := calc
        2 ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, 2 := by simp
        _ ≤ ∏ p ∈ N.primeFactors, p :=
          Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ N := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
      have h2leR : (2 : ℝ) ^ N.primeFactors.card ≤ (N : ℝ) := by exact_mod_cast h2le
      have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ N.primeFactors.card) h2leR
      rw [Real.log_pow] at hlog
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog, hl2, (Nat.cast_nonneg N.primeFactors.card : (0 : ℝ) ≤ _)]
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) this
    have herr : ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) *
        Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) ≤
        (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have h1 : (N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤
          6 * (Real.log (N : ℝ)) ^ 2 := by
        nlinarith only [hpf_le, hlog2, hlog_ge1,
          (Nat.cast_nonneg N.primeFactors.card : (0 : ℝ) ≤ _),
          (Nat.cast_nonneg (Nat.log 2 N + 1) : (0 : ℝ) ≤ _)]
      have h2 : (Real.log (N : ℝ)) ^ 4 ≤ (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hlogN_pos.le hlog_bd 4
      have h4_eq : (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 4 = 1600000000 * (N : ℝ) ^ (1 / 50 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 200 : ℝ)) 4, ← Real.rpow_mul hNpos.le]; norm_num
      rw [h4_eq] at h2
      have hNpow_big : 6 * 1600000000 * C_pow * (K : ℝ) ≤ (N : ℝ) ^ (94 / 100 : ℝ) := by
        have h94 : (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (1 / 40 : ℝ) ≤ (N : ℝ) ^ (94 / 100 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h100 : (100000 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
          have hCK : (1 : ℝ) ≤ (C_pow + 1) * (K : ℝ) := by nlinarith only [hCpow_pos, hK1]
          nlinarith only [hNpow, hCK]
        have hCK2 : 96000 * C_pow * (K : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
          nlinarith only [hNpow, hCpow_pos, hKpos]
        have hmul := mul_le_mul h100 hCK2 (by positivity) (by positivity)
        linarith [hmul, h94]
      have hcomb : (N : ℝ) ^ (94 / 100 : ℝ) * ((N : ℝ) ^ (1 / 50 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ)) = (N : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      rw [show (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) =
            (N : ℝ) / (Real.log (N : ℝ) * (K : ℝ)) by ring,
          le_div_iff₀ (mul_pos hlogN_pos hKpos), ← mul_assoc]
      have hstep1 : ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) *
          Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ)) * Real.log (N : ℝ) * (K : ℝ) =
          ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 *
            (C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ)) := by ring
      rw [hstep1]
      have hmul1 : ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
          6 * (1600000000 * (N : ℝ) ^ (1 / 50 : ℝ)) := by
        have h1' : ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
            6 * (Real.log (N : ℝ)) ^ 4 := by
          have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (N : ℝ)))
          linarith [show 6 * (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ 2 = 6 * (Real.log (N : ℝ)) ^ 4 by ring]
        linarith only [h1', h2]
      have hfac_nn : 0 ≤ C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) := by positivity
      have hmain : ((N.primeFactors.card : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ)) ^ 2 *
          (C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ)) ≤
          (6 * 1600000000 * C_pow * (K : ℝ)) * ((N : ℝ) ^ (1 / 50 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ)) := by
        exact (mul_le_mul_of_nonneg_right hmul1 hfac_nn).trans_eq (by ring)
      have hmul3 := mul_le_mul_of_nonneg_right hNpow_big
        (by positivity : 0 ≤ (N : ℝ) ^ (1 / 50 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ))
      linarith only [hmain, hmul3, hcomb]
    have h0' := h0.trans herr
    calc
      ∑ n ∈ S0, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
        ≤ (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := h0'
      _ ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hKinv_le hNlog_nn
      _ ≤ 1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hKn := mul_nonneg (Real.rpow_nonneg hKpos.le (-(1 / 2 : ℝ))) hNlog_nn
        have hS := mul_le_mul_of_nonneg_left h1leS hKn
        linarith [hS]
  -- Bound S1
  have hS1 : ∑ n ∈ S1, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
    have h1 := piece_card_le_one_le (N := N) (K := K) hN4 hK
    have hlog2 : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) + 1 := by
      have h2le : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlog := Real.log_le_log (by positivity) h2le
      rw [Real.log_pow] at hlog
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      push_cast; nlinarith only [hlog, hl2, (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)]
    have hlog_ge1 : 1 ≤ Real.log (N : ℝ) := by
      have : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa using Real.log_le_log (Real.exp_pos 1) this
    have herr : (2 * Real.sqrt (N : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ) * 2) ≤
        (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hlog3 : (Real.log (N : ℝ)) ^ 3 ≤ (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hlogN_pos.le hlog_bd 3
      have h3_eq : (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 3 = 8000000 * (N : ℝ) ^ (3 / 200 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 200 : ℝ)) 3, ← Real.rpow_mul hNpos.le]; norm_num
      rw [h3_eq] at hlog3
      have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hNbig : 12 * 8000000 * (K : ℝ) ≤ (N : ℝ) ^ (97 / 200 : ℝ) := by
        have h97 : (N : ℝ) ^ (1 / 40 : ℝ) * (N : ℝ) ^ (1 / 40 : ℝ) ≤ (N : ℝ) ^ (97 / 200 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h100 : (100000 : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
          have hCK : (1 : ℝ) ≤ (C_pow + 1) * (K : ℝ) := by nlinarith only [hCpow_pos, hK1]
          nlinarith only [hNpow, hCK]
        have hK960 : 960 * (K : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
          nlinarith only [hNpow, hCpow_pos, hKpos]
        have hmul := mul_le_mul h100 hK960 (by positivity) (by positivity)
        linarith [hmul, h97]
      have hcomb : (N : ℝ) ^ (97 / 200 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 200 : ℝ)) = (N : ℝ) := by
        rw [← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; norm_num
      rw [show (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) =
            (N : ℝ) / (Real.log (N : ℝ) * (K : ℝ)) by ring,
          le_div_iff₀ (mul_pos hlogN_pos hKpos), ← mul_assoc, hsqrt_eq]
      have hstep : (2 * (N : ℝ) ^ (1 / 2 : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ)) * (Real.log (N : ℝ) * 2) *
          Real.log (N : ℝ) * (K : ℝ) ≤
          (12 * (K : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 3 := by
        have hlog2' : ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith only [hlog2, hlog_ge1]
        have hnn : 0 ≤ 4 * (N : ℝ) ^ (1 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 2 * (K : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hlog2' hnn
        linarith [hmul]
      have hstep2 : (12 * (K : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (Real.log (N : ℝ)) ^ 3 ≤
          (12 * 8000000 * (K : ℝ)) * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 200 : ℝ)) :=
        (mul_le_mul_of_nonneg_left hlog3 (by positivity)).trans_eq (by ring)
      have hstep3 := mul_le_mul_of_nonneg_right hNbig
        (by positivity : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (3 / 200 : ℝ))
      linarith only [hstep, hstep2, hstep3, hcomb]
    have h1' := h1.trans herr
    calc
      ∑ n ∈ S1, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n
        ≤ (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := h1'
      _ ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hKinv_le hNlog_nn
      _ ≤ 1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hKn := mul_nonneg (Real.rpow_nonneg hKpos.le (-(1 / 2 : ℝ))) hNlog_nn
        have hS := mul_le_mul_of_nonneg_left h1leS hKn
        linarith [hS]
  -- Bound S2
  have hS2 : ∑ n ∈ S2, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      (8 * C_shiu * Real.exp 3) * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) :=
    piece_card_two_le C_shiu hCshiu_pos hShiu hN4 hNeven hK
  -- Bound S3 via Parseval + dyadic Cauchy-Schwarz
  set J : ℕ := ⌊Real.log ((N : ℝ) ^ (1 / 20 : ℝ)) / Real.log 2⌋₊ + 1
  have h2J_ge : (N : ℝ) ^ (1 / 20 : ℝ) ≤ (2 : ℝ) ^ J := by
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log ((N : ℝ) ^ (1 / 20 : ℝ)) / Real.log 2 < (J : ℝ) := by
      dsimp only [J]; push_cast; exact Nat.lt_floor_add_one _
    have hmul : Real.log ((N : ℝ) ^ (1 / 20 : ℝ)) < (J : ℝ) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp hlt
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (Real.rpow_pos_of_pos hNpos _)] at hexp
    have hpow : Real.exp ((J : ℝ) * Real.log 2) = (2 : ℝ) ^ J := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    linarith
  have htail_pow : (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) ≤ (N : ℝ) ^ (-(3 / 40 : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)) = ((2 : ℝ) ^ J) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) J, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have h2 : ((N : ℝ) ^ (1 / 20 : ℝ)) ^ (-(3 / 2 : ℝ)) = (N : ℝ) ^ (-(3 / 40 : ℝ)) := by
      rw [← Real.rpow_mul hNpos.le]; congr 1; ring
    rw [h1, ← h2]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hNpos _) h2J_ge (by norm_num)
  have hS3_split : ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
      (∑ j ∈ Finset.range J,
        ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n)) +
      ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
        ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) := by
    have h1 : ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n ≤
        ∑ n ∈ S3, (ArithmeticFunction.vonMangoldt (N - n) * (∑ j ∈ Finset.range J, Real.sqrt (dyadicBlock N j n)) +
          ArithmeticFunction.vonMangoldt (N - n) * ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)))) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h1 := Finset.mem_filter.mp hn
      have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp h2.1
      have hP := hingeInt_le_dyadic_sum N n J (by omega) hn2 hnN h1.2.2
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hP ArithmeticFunction.vonMangoldt_nonneg
    rw [Finset.sum_add_distrib] at h1
    have hswap : ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
        (∑ j ∈ Finset.range J, Real.sqrt (dyadicBlock N j n)) =
        ∑ j ∈ Finset.range J,
          ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    linarith
  have hS3_dyad : (∑ j ∈ Finset.range J,
      ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n)) ≤
      C_dyad * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
    set B := (8 * C_shiu * Real.exp (28 + C_inv + C_sin)) * (K : ℝ) ^ (-(1 / 2 : ℝ)) *
      Sfun N * ((N : ℝ) / Real.log (N : ℝ))
    have hB_nn : 0 ≤ B := by have := Sfun_pos N; positivity
    have h1 : (∑ j ∈ Finset.range J,
        ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n)) ≤
        B * ∑ j ∈ Finset.range J, q ^ j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ =>
        dyadic_slice_le C_shiu C_inv C_sin hCshiu_pos hCinv_pos hCsin_pos hShiu hInv hSin hN4 hNeven hK
    have hgeom : ∑ j ∈ Finset.range J, q ^ j ≤ 1 / (1 - q) := by
      rw [geom_sum_eq hq_lt1.ne]
      have h1mq : 0 < 1 - q := by linarith
      rw [show (q ^ J - 1) / (q - 1) = (1 - q ^ J) / (1 - q) by
        rw [← neg_div_neg_eq]; ring_nf]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_pos.le J]) h1mq.le
    calc
      (∑ j ∈ Finset.range J,
          ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * Real.sqrt (dyadicBlock N j n))
        ≤ B * (1 / (1 - q)) := h1.trans (mul_le_mul_of_nonneg_left hgeom hB_nn)
      _ = C_dyad * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
        dsimp only [B, C_dyad]; ring
  have hS3_tail : ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
      ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) ≤
      1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
    have hcard : S3.card ≤ N := by
      have hsub : S3 ⊆ Finset.Ico 2 N := fun n hn =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact (Finset.card_le_card hsub).trans (by simp)
    have hterm : ∀ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
        ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) ≤
        Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ))) := by
      intro n hn
      have hnI := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      obtain ⟨hn2, hnN⟩ := Finset.mem_Ico.mp hnI
      have hL := vonMangoldt_le_log_of_lt hnN
      have h2 := two_pow_card_le C_pow hCpow (by omega) hnN
      have hmul := mul_le_mul h2 htail_pow (by positivity) (by positivity)
      exact mul_le_mul hL hmul (by positivity) hlogN_pos.le
    have hsum : ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
        ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ))) ≤
        (N : ℝ) * (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ)))) :=
      (Finset.sum_le_sum hterm).trans (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity))
    have herr : (N : ℝ) * (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ)))) ≤
        (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := by
      have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlogN_pos.le hlog_bd 2
      have h2_eq : (200 * (N : ℝ) ^ (1 / 200 : ℝ)) ^ 2 = 40000 * (N : ℝ) ^ (1 / 100 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (1 / 200 : ℝ)) 2, ← Real.rpow_mul hNpos.le]; norm_num
      rw [h2_eq] at hlog2
      have hNbig : 40000 * C_pow * (K : ℝ) ≤ (N : ℝ) ^ (1 / 40 : ℝ) := by
        nlinarith only [hNpow, hCpow_pos, hKpos]
      have hcomb : (N : ℝ) ^ (1 / 40 : ℝ) *
          ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ))) = 1 := by
        rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
        norm_num
      rw [show (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) =
            (N : ℝ) / (Real.log (N : ℝ) * (K : ℝ)) by ring,
          le_div_iff₀ (mul_pos hlogN_pos hKpos), ← mul_assoc]
      have hrew : (N : ℝ) * (Real.log (N : ℝ) * (C_pow * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ)))) *
          Real.log (N : ℝ) * (K : ℝ) =
          (N : ℝ) * ((Real.log (N : ℝ)) ^ 2 * (C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ)))) := by
        ring
      rw [hrew]
      have h1 : (Real.log (N : ℝ)) ^ 2 * (C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ))) ≤
          (40000 * C_pow * (K : ℝ)) *
            ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ))) := by
        exact (mul_le_mul_of_nonneg_right hlog2
          (by positivity : 0 ≤ C_pow * (K : ℝ) * (N : ℝ) ^ (4 / 100 : ℝ) * (N : ℝ) ^ (-(3 / 40 : ℝ)))).trans_eq (by ring)
      have h2 := h1.trans (mul_le_mul_of_nonneg_right hNbig (by positivity))
      rw [hcomb] at h2
      have hmul := mul_le_mul_of_nonneg_left h2 hNpos.le
      linarith only [hmul]
    have hsum' := hsum.trans herr
    calc
      ∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) *
          ((2 : ℝ) ^ n.primeFactors.card * (2 : ℝ) ^ (-(3 : ℝ) / 2 * (J : ℝ)))
        ≤ (1 / (K : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) := hsum'
      _ ≤ (K : ℝ) ^ (-(1 / 2 : ℝ)) * ((N : ℝ) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hKinv_le hNlog_nn
      _ ≤ 1 * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
        have hKn := mul_nonneg (Real.rpow_nonneg hKpos.le (-(1 / 2 : ℝ))) hNlog_nn
        have hS := mul_le_mul_of_nonneg_left h1leS hKn
        linarith [hS]
  have htot : (∑ n ∈ S0, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n) +
      (∑ n ∈ S1, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n) +
      (∑ n ∈ S2, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n) +
      (∑ n ∈ S3, ArithmeticFunction.vonMangoldt (N - n) * hingeInt N n) ≤
      C_main * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) := by
    dsimp only [C_main]
    linarith [hS0, hS1, hS2, hS3_split, hS3_dyad, hS3_tail]
  have hdiv_eq : C_main * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * ((N : ℝ) / Real.log (N : ℝ)) =
      C_main * (K : ℝ) ^ (-(1 / 2 : ℝ)) * Sfun N * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

end Conjectures.Goldbach.AlpogeAquilaHighRank

theorem Conjectures.Goldbach.AlpogeAquilaIntegratedHingeHighRankTail : (by
  classical
  exact
    let S := fun N : ℕ =>
      2 * (∏' p : Nat.Primes, if 2 < p.1 then 1 - 1/((p.1 : ℝ)-1)^2 else 1) *
        (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2))
    let D := fun (N n : ℕ) (z : ℝ) =>
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) *
        max 0 (z - Real.log d / Real.log N)
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ K : ℕ, 2 ≤ K → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
        (∑ n ∈ (Finset.Ico 2 N).filter (fun n => K < n.primeFactorsList.length),
          ArithmeticFunction.vonMangoldt (N-n) * (∫ z in (1/100 : ℝ)..(99/100 : ℝ),
            |D N n z|))
        ≤ C * (K : ℝ)^(-δ) * S N * (N : ℝ) / Real.log N) :=
  Conjectures.Goldbach.AlpogeAquilaHighRank.main_high_rank_tail
