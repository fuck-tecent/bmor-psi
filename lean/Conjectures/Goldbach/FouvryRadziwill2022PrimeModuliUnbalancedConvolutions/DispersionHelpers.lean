import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.IncompleteKloosterman
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.SmoothPoisson
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform

open Finset BigOperators

namespace FouvryRadziwill

lemma one_le_log_two_x {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : 1 ≤ Real.log (2 * x) := by
  have h2x : (4 : ℝ) ≤ 2 * x := by nlinarith
  have he : Real.exp 1 ≤ 2 * x := by linarith [Real.exp_one_lt_d9]
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) he

lemma log_four_N_le {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : Real.log (4 * N) ≤ 2 * Real.log (2 * x) := by
  have hx2 : 2 ≤ x := by nlinarith
  have hNx : N ≤ x := by nlinarith
  have h1 : 4 * N ≤ (2 * x) ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 4 * N) h1
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma log_forty_x_le {M N x : ℝ} (hN : 2 ≤ N) (hNM : N ≤ M)
    (hx : M * N / 2 ≤ x) : Real.log (40 * x) ≤ 4 * Real.log (2 * x) := by
  have hx2 : 2 ≤ x := by nlinarith
  have h1 : 40 * x ≤ (2 * x) ^ 4 := by
    have hpow : (2 * x) ^ 4 = 16 * x ^ 4 := by ring
    have hx2_sq : 4 ≤ x ^ 2 := by nlinarith
    have hx3 : 8 ≤ x ^ 3 := by nlinarith
    have hx4 : 8 * x ≤ x ^ 4 := by
      have : x ^ 4 = x ^ 3 * x := by ring
      nlinarith
    linarith
  have hlog := Real.log_le_log (by linarith : (0 : ℝ) < 40 * x) h1
  rw [Real.log_pow] at hlog
  simpa using hlog

lemma norm_c_mul_conj_le_one {c : ℕ → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1) (p q : ℕ) :
    ‖c p * starRingEnd ℂ (c q)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_conj]
  exact (mul_le_mul (hc p) (hc q) (norm_nonneg _) zero_le_one).trans (by norm_num)

lemma primeSet_mem_props {Q : ℝ} (hQ : 2 ≤ Q) {a : ℤ} {p : ℕ}
    (hp : p ∈ primeSet Q a) :
    p.Prime ∧ Nat.Coprime p a.natAbs ∧ ⌊Q⌋₊ ≤ p ∧ p ≤ ⌊2 * Q⌋₊ ∧
    Q / 2 ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * Q ∧ Q / 3 ≤ (Nat.totient p : ℝ) := by
  obtain ⟨hIcc, hpr, hcop⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hIcc
  have hQlt : Q < (⌊Q⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Q
  have hloR : (⌊Q⌋₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo
  have hhiR : (p : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by linarith)).mp hhi
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
  have htot : (Nat.totient p : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hpr, Nat.cast_sub hpr.one_le, Nat.cast_one]
  refine ⟨hpr, hcop, hlo, hhi, ?_, hhiR, ?_⟩
  · linarith
  · rw [htot]; linarith

lemma primeSet_card_le {Q : ℝ} (hQ : 2 ≤ Q) (a : ℤ) :
    ((primeSet Q a).card : ℝ) ≤ 2 * Q := by
  have hsub : primeSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro p hp
    have hprops := primeSet_mem_props hQ hp
    exact Finset.mem_Icc.mpr ⟨hprops.1.one_le, hprops.2.2.2.1⟩
  have hc : (primeSet Q a).card ≤ ⌊2 * Q⌋₊ := by
    calc (primeSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hsub
      _ = ⌊2 * Q⌋₊ := by simp
  have hcR : ((primeSet Q a).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hc
  exact hcR.trans (Nat.floor_le (by linarith))

lemma sum_inv_primeSet_le {Q : ℝ} (hQ : 2 ≤ Q) (a : ℤ) :
    ∑ p ∈ primeSet Q a, (1 : ℝ) / (p : ℝ) ≤ 4 := by
  have hQpos : (0 : ℝ) < Q := by linarith
  calc
    ∑ p ∈ primeSet Q a, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ primeSet Q a, (2 : ℝ) / Q := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlo := (primeSet_mem_props hQ hp).2.2.2.2.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        rw [div_le_div_iff₀ hp_pos hQpos]
        linarith
    _ = ((primeSet Q a).card : ℝ) * (2 / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * (2 / Q) := mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity)
    _ = 4 := by field_simp [hQpos.ne']; ring

lemma card_primeSet_dvd_le {Q Y : ℝ} (hQ : 2 ≤ Q) (a : ℤ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmY : (m : ℝ) ≤ Y) :
    (((primeSet Q a).filter (fun p : ℕ => p ∣ m)).card : ℝ) ≤ Real.log (2 * Y) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have h1 := card_prime_dvd_le_log2 hm1 ((primeSet Q a).filter (fun p : ℕ => p ∣ m)) (fun p hp => by
    obtain ⟨hpQ, hpm⟩ := Finset.mem_filter.mp hp
    exact ⟨(primeSet_mem_props hQ hpQ).1, hpm⟩)
  exact h1.trans (div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by linarith)) hlog2.le)

lemma coprime_of_dvd_mul_sub {p m n : ℕ} {a : ℤ}
    (hp : p.Prime) (hpa : Nat.Coprime p a.natAbs)
    (hdvd : (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) :
    Nat.Coprime m p ∧ Nat.Coprime n p := by
  have hnot_a : ¬ p ∣ a.natAbs := fun h =>
    hp.not_dvd_one (hpa ▸ Nat.dvd_gcd (dvd_refl p) h)
  have hnot_m : ¬ p ∣ m := by
    intro hpm
    have hpmn : (p : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_of_dvd_left hpm n)
    have hpaZ : (p : ℤ) ∣ a := by
      have h := dvd_sub hpmn hdvd
      simpa using h
    exact hnot_a (Int.ofNat_dvd_left.mp hpaZ)
  have hnot_n : ¬ p ∣ n := by
    intro hpn
    have hpmn : (p : ℤ) ∣ ((m * n : ℕ) : ℤ) := Int.ofNat_dvd.mpr (dvd_mul_of_dvd_right hpn m)
    have hpaZ : (p : ℤ) ∣ a := by
      have h := dvd_sub hpmn hdvd
      simpa using h
    exact hnot_a (Int.ofNat_dvd_left.mp hpaZ)
  exact ⟨(hp.coprime_iff_not_dvd.mpr hnot_m).symm, (hp.coprime_iff_not_dvd.mpr hnot_n).symm⟩

lemma dvd_mul_sub_iff_modEq {p m n : ℕ} {a : ℤ}
    (hp : p.Prime) (hcop : Nat.Coprime n p) :
    (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔
      (m : ℤ) ≡ a * (BettinChandee.invVal n p : ℤ) [ZMOD (p : ℤ)] := by
  have hinv : ((n : ℤ) * (BettinChandee.invVal n p : ℤ)) ≡ 1 [ZMOD (p : ℤ)] := by
    exact_mod_cast BettinChandee.invVal_mul_modEq hp.one_le hcop
  have h0 : (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a) ↔ (m : ℤ) * (n : ℤ) ≡ a [ZMOD (p : ℤ)] := by
    rw [Nat.cast_mul]
    constructor
    · intro h; exact (Int.modEq_iff_dvd.mpr h).symm
    · intro h; exact Int.modEq_iff_dvd.mp h.symm
  rw [h0]
  constructor
  · intro h
    have h1 := Int.ModEq.mul_right (BettinChandee.invVal n p : ℤ) h
    have h2 := Int.ModEq.mul_left (m : ℤ) hinv
    rw [mul_one] at h2
    rw [mul_assoc] at h1
    exact h2.symm.trans h1
  · intro h
    have h1 := Int.ModEq.mul_right (n : ℤ) h
    have h2 := Int.ModEq.mul_left a hinv
    rw [mul_one] at h2
    have hcomm : a * (BettinChandee.invVal n p : ℤ) * (n : ℤ) =
        a * ((n : ℤ) * (BettinChandee.invVal n p : ℤ)) := by ring
    rw [hcomm] at h1
    exact h1.trans h2

lemma card_dyadic2_sub_dvd_le_three {N Q : ℝ} (hN : 2 ≤ N) (hNQ : N ≤ Q)
    {a : ℤ} {p n₁ : ℕ} (hp : p ∈ primeSet Q a) (hn₁ : n₁ ∈ dyadic2 N) :
    (((dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ))).card : ℝ) ≤ 3 := by
  have hflN_le_p : ⌊N⌋₊ ≤ p :=
    (Nat.floor_mono hNQ).trans (primeSet_mem_props (by linarith) hp).2.2.1
  have hp_pos : 1 ≤ p := (primeSet_mem_props (by linarith) hp).1.one_le
  have hfl2N : ⌊2 * N⌋₊ ≤ 2 * ⌊N⌋₊ + 1 := by
    have hlt : 2 * N < ((2 * ⌊N⌋₊ + 2 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.lt_floor_add_one N]
    have hltN : ⌊2 * N⌋₊ < 2 * ⌊N⌋₊ + 2 := (Nat.floor_lt (by linarith)).mpr hlt
    omega
  have hsub : (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)) ⊆
      ({n₁, n₁ + p, n₁ - p} : Finset ℕ) := by
    intro n₂ hn₂
    obtain ⟨hn₂D, hdvd⟩ := Finset.mem_filter.mp hn₂
    obtain ⟨k, hk⟩ := hdvd
    have h1 := Finset.mem_Ioc.mp hn₁
    have h2 := Finset.mem_Ioc.mp hn₂D
    have hdiff_le : -(p : ℤ) ≤ (n₁ : ℤ) - (n₂ : ℤ) ∧ (n₁ : ℤ) - (n₂ : ℤ) ≤ (p : ℤ) := by
      constructor <;> omega
    have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by
      have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp_pos
      have h1' : -(p : ℤ) ≤ (p : ℤ) * k := by linarith
      have h2' : (p : ℤ) * k ≤ (p : ℤ) := by linarith
      have hk1 : -1 ≤ k := by nlinarith
      have hk2 : k ≤ 1 := by nlinarith
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hk_cases with rfl | rfl | rfl
    · right; left; omega
    · left; omega
    · right; right; omega
  have hcard : ((dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ))).card ≤ 3 := by
    calc _ ≤ ({n₁, n₁ + p, n₁ - p} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 3 := by
        calc ({n₁, n₁ + p, n₁ - p} : Finset ℕ).card
            ≤ ({n₁ + p, n₁ - p} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({n₁ - p} : Finset ℕ).card + 1 + 1 := by
              have := Finset.card_insert_le (n₁ + p) ({n₁ - p} : Finset ℕ); omega
          _ = 3 := by simp
  exact_mod_cast hcard

lemma psiBump_sum_Icc_le (r : ℕ) {M : ℝ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M) ≤ 3 * M := by
  calc
    ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M)
      ≤ ∑ _m ∈ Finset.Icc 1 ⌊3 * M⌋₊, (1 : ℝ) := Finset.sum_le_sum fun _ _ => psiBump_le_one r _
    _ = (⌊3 * M⌋₊ : ℝ) := by simp
    _ ≤ 3 * M := Nat.floor_le (by linarith)

lemma sum_beta_norm_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N x : ℝ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ n ∈ dyadic2 N, ‖β n‖ ≤ C * N * (Real.log (2 * x)) ^ (2 ^ k) := by
  obtain ⟨C0, hC0, htau⟩ := sum_tau_pow_le k
  refine ⟨C0 * 2 * (2 : ℝ) ^ (2 ^ k), by positivity, fun M N x β hN hNM hx hβ => ?_⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog_pow : (Real.log (4 * N)) ^ (2 ^ k) ≤
      (2 : ℝ) ^ (2 ^ k) * (Real.log (2 * x)) ^ (2 ^ k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (log_four_N_le hN hNM hx) _
  calc
    ∑ n ∈ dyadic2 N, ‖β n‖
      ≤ ∑ n ∈ dyadic2 N, tau n ^ k := Finset.sum_le_sum fun n hn => hβ n hn
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, tau n ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (dyadic2_subset_Icc (by linarith))
          fun _ _ _ => pow_nonneg (tau_nonneg _) k
    _ ≤ C0 * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ k) := htau (2 * N) (by linarith)
    _ = C0 * (2 * N) * (Real.log (4 * N)) ^ (2 ^ k) := by ring_nf
    _ ≤ C0 * (2 * N) * ((2 : ℝ) ^ (2 ^ k) * (Real.log (2 * x)) ^ (2 ^ k)) :=
        mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    _ = (C0 * 2 * (2 : ℝ) ^ (2 ^ k)) * N * (Real.log (2 * x)) ^ (2 ^ k) := by ring

lemma sum_beta_norm_sq_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N x : ℝ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2 ≤ C * N * (Real.log (2 * x)) ^ (2 ^ (2 * k)) := by
  obtain ⟨C0, hC0, htau⟩ := sum_tau_pow_le (2 * k)
  refine ⟨C0 * 2 * (2 : ℝ) ^ (2 ^ (2 * k)), by positivity, fun M N x β hN hNM hx hβ => ?_⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have hlog_pow : (Real.log (4 * N)) ^ (2 ^ (2 * k)) ≤
      (2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log (2 * x)) ^ (2 ^ (2 * k)) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (log_four_N_le hN hNM hx) _
  calc
    ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2
      ≤ ∑ n ∈ dyadic2 N, tau n ^ (2 * k) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have h1 : ‖β n‖ ^ 2 ≤ (tau n ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hβ n hn) 2
        rwa [← pow_mul, mul_comm k 2] at h1
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * N⌋₊, tau n ^ (2 * k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (dyadic2_subset_Icc (by linarith))
          fun _ _ _ => pow_nonneg (tau_nonneg _) (2 * k)
    _ ≤ C0 * (2 * N) * (Real.log (2 * (2 * N))) ^ (2 ^ (2 * k)) := htau (2 * N) (by linarith)
    _ = C0 * (2 * N) * (Real.log (4 * N)) ^ (2 ^ (2 * k)) := by ring_nf
    _ ≤ C0 * (2 * N) * ((2 : ℝ) ^ (2 ^ (2 * k)) * (Real.log (2 * x)) ^ (2 ^ (2 * k))) :=
        mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    _ = (C0 * 2 * (2 : ℝ) ^ (2 ^ (2 * k))) * N * (Real.log (2 * x)) ^ (2 ^ (2 * k)) := by ring

private lemma sum_biUnion_le_nonneg {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ i ∈ s, ∀ x ∈ t i, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx =>
        hf a (Finset.mem_insert_self a s) x (Finset.mem_inter.mp hx).1
    have hih := ih (fun i hi x hx => hf i (Finset.mem_insert_of_mem hi) x hx)
    linarith

lemma sum_beta_bad_gcd (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N x D : ℝ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ D → D < N →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ n₁ ∈ dyadic2 N,
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => D < (nGcd n₁ n₂ : ℝ)),
          ‖β n₁‖ * ‖β n₂‖ ≤
        C * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k + 2 ^ (2 * k) + 1) / Real.sqrt D := by
  obtain ⟨Ck, hCk, htau_k⟩ := sum_tau_pow_le k
  obtain ⟨Ct, hCt, htail⟩ := sum_tau_pow_div_sq_tail (2 * k)
  let E : ℕ := 2 * 2 ^ k + 2 ^ (2 * k) + 1
  refine ⟨4 * Ck ^ 2 * Ct * (2 : ℝ) ^ E, by positivity, fun M N x D β hN hNM hx hD1 hDN hβ => ?_⟩
  let S : Finset (ℕ × ℕ) :=
    ((dyadic2 N) ×ˢ (dyadic2 N)).filter (fun p : ℕ × ℕ => D < (nGcd p.1 p.2 : ℝ))
  let Ds : Finset ℕ := (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d : ℕ => D < (d : ℝ))
  let T : ℕ → Finset (ℕ × ℕ) := fun d =>
    (Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).image
      (fun v => (d * v.1, d * v.2))
  have hcov : S ⊆ Ds.biUnion T := by
    intro p hp
    obtain ⟨hpP, hgt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1pos : 1 ≤ p.1 := dyadic2_pos (by linarith) hp1
    have h2pos : 1 ≤ p.2 := dyadic2_pos (by linarith) hp2
    have h1le : p.1 ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hp1).2
    set d := nGcd p.1 p.2
    have hd1 : 1 ≤ d := nGcd_pos h1pos
    have hd_le : d ≤ ⌊2 * N⌋₊ :=
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)).trans h1le
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    set v₁ := p.1 / d
    set v₂ := p.2 / d
    have hv₁_eq : d * v₁ = p.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
    have hv₂_eq : d * v₂ = p.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
    have hv₁_pos : 1 ≤ v₁ := by
      by_contra h0; push Not at h0; interval_cases v₁; simp at hv₁_eq; omega
    have hv₂_pos : 1 ≤ v₂ := by
      by_contra h0; push Not at h0; interval_cases v₂; simp at hv₂_eq; omega
    have hv₁_le : v₁ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have h1R : ((d * v₁ : ℕ) : ℝ) ≤ 2 * N := by rw [hv₁_eq]; exact dyadic2_le (by linarith) hp1
      push_cast at h1R; linarith
    have hv₂_le : v₂ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have h2R : ((d * v₂ : ℕ) : ℝ) ≤ 2 * N := by rw [hv₂_eq]; exact dyadic2_le (by linarith) hp2
      push_cast at h2R; linarith
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_le⟩, hgt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(v₁, v₂),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hv₁_pos, hv₁_le⟩,
        Finset.mem_Icc.mpr ⟨hv₂_pos, hv₂_le⟩⟩, Prod.ext hv₁_eq hv₂_eq⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have htau_nn : ∀ n : ℕ, 0 ≤ tau n ^ k := fun n => pow_nonneg (tau_nonneg n) k
  have hsum_eq : ∑ n₁ ∈ dyadic2 N,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => D < (nGcd n₁ n₂ : ℝ)), ‖β n₁‖ * ‖β n₂‖ =
      ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_filter]
  have hS_le : ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖ ≤ ∑ p ∈ S, tau p.1 ^ k * tau p.2 ^ k := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mul_le_mul (hβ p.1 hp1) (hβ p.2 hp2) (norm_nonneg _) (htau_nn p.1)
  have hd_term : ∀ d ∈ Ds,
      ∑ p ∈ T d, tau p.1 ^ k * tau p.2 ^ k ≤
        4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) * (tau d ^ (2 * k) / (d : ℝ) ^ 2) := by
    intro d hd
    have hdI := (Finset.mem_filter.mp hd).1
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
    have hd_leN : (d : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hdI).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have h2Nd_ge1 : 1 ≤ (2 * N) / (d : ℝ) := (one_le_div hd_pos).mpr hd_leN
    have hlog_le : Real.log (2 * ((2 * N) / (d : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hd1R
      linarith
    have hlog_nn : 0 ≤ Real.log (2 * ((2 * N) / (d : ℝ))) := Real.log_nonneg (by linarith)
    have hinner : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, tau v ^ k ≤
        Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k) :=
      (htau_k (2 * N / (d : ℝ)) h2Nd_ge1).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le _) (by positivity))
    calc
      ∑ p ∈ T d, tau p.1 ^ k * tau p.2 ^ k
        ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            tau (d * v.1) ^ k * tau (d * v.2) ^ k :=
          Finset.sum_image_le_of_nonneg fun v _ => mul_nonneg (htau_nn _) (htau_nn _)
      _ ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            (tau d ^ k * tau v.1 ^ k) * (tau d ^ k * tau v.2 ^ k) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
          have h1 : tau (d * v.1) ^ k ≤ tau d ^ k * tau v.1 ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d v.1 hd1 (Finset.mem_Icc.mp hv1).1) k
          have h2 : tau (d * v.2) ^ k ≤ tau d ^ k * tau v.2 ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d v.2 hd1 (Finset.mem_Icc.mp hv2).1) k
          exact mul_le_mul h1 h2 (htau_nn _) (mul_nonneg (htau_nn _) (htau_nn _))
      _ = tau d ^ (2 * k) * (∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, tau v ^ k) ^ 2 := by
          rw [Finset.sum_product, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hpow : tau d ^ (2 * k) = tau d ^ k * tau d ^ k := by rw [two_mul, pow_add]
          rw [hpow]; ring
      _ ≤ tau d ^ (2 * k) * (Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (tau_nonneg _) _)
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => htau_nn _) hinner 2
      _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) * (tau d ^ (2 * k) / (d : ℝ) ^ 2) := by
          have hlp : ((Real.log (4 * N)) ^ (2 ^ k)) ^ 2 = (Real.log (4 * N)) ^ (2 * 2 ^ k) := by
            rw [← pow_mul, mul_comm (2 ^ k) 2]
          rw [mul_pow, mul_pow, div_pow, hlp]; ring
  have hD_sqrt : Real.sqrt D ≤ D := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have htail_bd := htail D (2 * N) hD1 (by linarith)
  have hlog_comb : (Real.log (4 * N)) ^ (2 * 2 ^ k) * (Real.log (4 * N)) ^ (2 ^ (2 * k) + 1) =
      (Real.log (4 * N)) ^ E := by
    rw [← pow_add]
    exact congrArg ((Real.log (4 * N)) ^ ·) (by dsimp [E]; omega)
  have hlog2x_nn : 0 ≤ Real.log (2 * x) := by linarith [one_le_log_two_x hN hNM hx]
  have hlogE : (Real.log (4 * N)) ^ E ≤ (2 : ℝ) ^ E * (Real.log (2 * x)) ^ E := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (log_four_N_le hN hNM hx) E
  rw [hsum_eq]
  calc
    ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖
      ≤ ∑ p ∈ S, tau p.1 ^ k * tau p.2 ^ k := hS_le
    _ ≤ ∑ p ∈ Ds.biUnion T, tau p.1 ^ k * tau p.2 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ p ∈ T d, tau p.1 ^ k * tau p.2 ^ k :=
        sum_biUnion_le_nonneg Ds T _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) *
          (tau d ^ (2 * k) / (d : ℝ) ^ 2) := Finset.sum_le_sum hd_term
    _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) *
          ∑ d ∈ Ds, tau d ^ (2 * k) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) *
          (Ct * (Real.log (2 * (2 * N))) ^ (2 ^ (2 * k) + 1) / D) :=
        mul_le_mul_of_nonneg_left htail_bd (by positivity)
    _ = 4 * Ck ^ 2 * Ct * N ^ 2 *
          ((Real.log (4 * N)) ^ (2 * 2 ^ k) * (Real.log (4 * N)) ^ (2 ^ (2 * k) + 1)) / D := by
        have h4 : 2 * (2 * N) = 4 * N := by ring
        rw [h4]; ring
    _ = 4 * Ck ^ 2 * Ct * N ^ 2 * (Real.log (4 * N)) ^ E / D := by rw [hlog_comb]
    _ ≤ 4 * Ck ^ 2 * Ct * N ^ 2 * ((2 : ℝ) ^ E * (Real.log (2 * x)) ^ E) / D := by
        refine div_le_div_of_nonneg_right ?_ (by linarith)
        exact mul_le_mul_of_nonneg_left hlogE (by positivity)
    _ ≤ 4 * Ck ^ 2 * Ct * N ^ 2 * ((2 : ℝ) ^ E * (Real.log (2 * x)) ^ E) / Real.sqrt D :=
        div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by linarith)) hD_sqrt
    _ = (4 * Ck ^ 2 * Ct * (2 : ℝ) ^ E) * N ^ 2 * (Real.log (2 * x)) ^ E / Real.sqrt D := by ring

lemma sum_beta_bad_smooth (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M N x D : ℝ) (β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → 1 ≤ D → D < N →
      (∀ n ∈ dyadic2 N, ‖β n‖ ≤ tau n ^ k) →
      ∑ n₁ ∈ dyadic2 N,
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)),
          ‖β n₁‖ * ‖β n₂‖ ≤
        C * N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) / Real.sqrt D := by
  obtain ⟨Ck, hCk, htau_k⟩ := sum_tau_pow_le k
  obtain ⟨Csm, Esm, hCsm, hsmooth⟩ := sum_smooth_tau_div_sqrt_le k
  obtain ⟨Call, hCall, hall⟩ := sum_tau_pow_div_sq_all (2 * k + Esm)
  refine ⟨4 * Ck ^ 2 * Csm * Call * (2 : ℝ) ^ (2 * 2 ^ k), by positivity,
    fun M N x D β hN hNM hx hD1 hDN hβ => ?_⟩
  let S : Finset (ℕ × ℕ) := ((dyadic2 N) ×ˢ (dyadic2 N)).filter
    (fun p : ℕ × ℕ => (nGcd p.1 p.2 : ℝ) ≤ D ∧ D < (nSmooth p.1 p.2 : ℝ))
  let Ds : Finset ℕ := Finset.Icc 1 ⌊2 * N⌋₊
  let D1s : ℕ → Finset ℕ := fun d =>
    (Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).filter (fun d₁ : ℕ => IsSmoothOver d d₁ ∧ D < (d₁ : ℝ))
  let T : ℕ → ℕ → Finset (ℕ × ℕ) := fun d d₁ =>
    (Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊).image
      (fun v => (d * d₁ * v.1, d * v.2))
  have hcov : S ⊆ Ds.biUnion (fun d => (D1s d).biUnion (fun d₁ => T d d₁)) := by
    intro p hp
    obtain ⟨hpP, _, hsm_gt⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpP
    have h1pos : 1 ≤ p.1 := dyadic2_pos (by linarith) hp1
    have h2pos : 1 ≤ p.2 := dyadic2_pos (by linarith) hp2
    have h1le : p.1 ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hp1).2
    set d := nGcd p.1 p.2
    set d₁ := nSmooth p.1 p.2
    set ν₁' := nPrime1 p.1 p.2
    set ν₂ := nRed2 p.1 p.2
    have hd1 : 1 ≤ d := nGcd_pos h1pos
    have hd₁1 : 1 ≤ d₁ := nSmooth_pos h1pos
    have hν₁'1 : 1 ≤ ν₁' := nPrime1_pos h1pos
    have hν₂1 : 1 ≤ ν₂ := nRed2_pos h2pos
    have hp1_eq : p.1 = d * d₁ * ν₁' := n1_eq_decomp h1pos
    have hp2_eq : p.2 = d * ν₂ := n2_eq_decomp
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hdd1_pos : (0 : ℝ) < ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
    have hp1R : (p.1 : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hp1
    have hp2R : (p.2 : ℝ) ≤ 2 * N := dyadic2_le (by linarith) hp2
    have hd_le : d ≤ ⌊2 * N⌋₊ :=
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)).trans h1le
    have hd₁_le : d₁ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have hmul : d * d₁ ≤ p.1 := by
        rw [hp1_eq]; exact Nat.le_mul_of_pos_right _ hν₁'1
      have hmulR : ((d * d₁ : ℕ) : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hmul
      push_cast at hmulR; linarith
    have hν₁'_le : ν₁' ≤ ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hdd1_pos]
      have hmulR : (((d * d₁) * ν₁' : ℕ) : ℝ) ≤ 2 * N := by rw [← hp1_eq]; exact hp1R
      push_cast at hmulR ⊢; linarith
    have hν₂_le : ν₂ ≤ ⌊(2 * N) / (d : ℝ)⌋₊ := by
      apply (Nat.le_floor_iff (by positivity)).mpr
      rw [le_div_iff₀ hd_pos]
      have hmulR : ((d * ν₂ : ℕ) : ℝ) ≤ 2 * N := by rw [← hp2_eq]; exact hp2R
      push_cast at hmulR; linarith
    have hsm : IsSmoothOver d d₁ := fun q hq hqd => nSmooth_prime_dvd h1pos hq hqd
    refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_Icc.mpr ⟨hd1, hd_le⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨d₁,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd₁1, hd₁_le⟩, hsm, hsm_gt⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨(ν₁', ν₂),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hν₁'1, hν₁'_le⟩,
        Finset.mem_Icc.mpr ⟨hν₂1, hν₂_le⟩⟩, Prod.ext hp1_eq.symm hp2_eq.symm⟩
  have hlog4N_nn : 0 ≤ Real.log (4 * N) := Real.log_nonneg (by linarith)
  have htau_nn : ∀ n : ℕ, 0 ≤ tau n ^ k := fun n => pow_nonneg (tau_nonneg n) k
  have hsum_eq : ∑ n₁ ∈ dyadic2 N,
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (nGcd n₁ n₂ : ℝ) ≤ D ∧ D < (nSmooth n₁ n₂ : ℝ)),
        ‖β n₁‖ * ‖β n₂‖ =
      ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖ := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_filter]
  have hS_le : ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖ ≤ ∑ p ∈ S, tau p.1 ^ k * tau p.2 ^ k := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact mul_le_mul (hβ p.1 hp1) (hβ p.2 hp2) (norm_nonneg _) (htau_nn p.1)
  have hinner_d1 : ∀ d ∈ Ds, ∀ d₁ ∈ D1s d,
      ∑ p ∈ T d d₁, tau p.1 ^ k * tau p.2 ^ k ≤
        (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
          (tau d ^ (2 * k) / (d : ℝ) ^ 2) * (tau d₁ ^ k / Real.sqrt (d₁ : ℝ)) := by
    intro d hd d₁ hd₁
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_leN : (d : ℝ) ≤ 2 * N := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hd).2
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    obtain ⟨hd₁I, _, hd₁_gt⟩ := Finset.mem_filter.mp hd₁
    have hd₁1 : 1 ≤ d₁ := (Finset.mem_Icc.mp hd₁I).1
    have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁1
    have hd₁_le : (d₁ : ℝ) ≤ (2 * N) / (d : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hd₁I).2
    have hdd1_le : ((d * d₁ : ℕ) : ℝ) ≤ 2 * N := by
      push_cast; exact (le_div_iff₀ hd_pos).mp hd₁_le |> fun h => by linarith
    have hdd1_pos : (0 : ℝ) < ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
    have h1_dd1 : 1 ≤ (2 * N) / ((d * d₁ : ℕ) : ℝ) := (one_le_div hdd1_pos).mpr hdd1_le
    have h1_d : 1 ≤ (2 * N) / (d : ℝ) := (one_le_div hd_pos).mpr hd_leN
    have hlog1 : Real.log (2 * ((2 * N) / ((d * d₁ : ℕ) : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ ((d * d₁ : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hd₁1
      have : (2 * N) / ((d * d₁ : ℕ) : ℝ) ≤ 2 * N := div_le_self (by linarith) hge1
      linarith
    have hlog2 : Real.log (2 * ((2 * N) / (d : ℝ))) ≤ Real.log (4 * N) := by
      refine Real.log_le_log (by positivity) ?_
      have hge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      have : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hge1
      linarith
    have hS1 : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊, tau v ^ k ≤
        Ck * (2 * N / ((d * d₁ : ℕ) : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k) :=
      (htau_k _ h1_dd1).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog1 _) (by positivity))
    have hS2 : ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, tau v ^ k ≤
        Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k) :=
      (htau_k _ h1_d).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2 _) (by positivity))
    have hinv_d1 : (1 : ℝ) / (d₁ : ℝ) ≤ 1 / (Real.sqrt D * Real.sqrt (d₁ : ℝ)) := by
      have hsq : Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ) = (d₁ : ℝ) :=
        Real.mul_self_sqrt hd₁_pos.le
      have hle : Real.sqrt D ≤ Real.sqrt (d₁ : ℝ) := Real.sqrt_le_sqrt hd₁_gt.le
      have hden : Real.sqrt D * Real.sqrt (d₁ : ℝ) ≤ (d₁ : ℝ) := by
        calc Real.sqrt D * Real.sqrt (d₁ : ℝ)
            ≤ Real.sqrt (d₁ : ℝ) * Real.sqrt (d₁ : ℝ) :=
              mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _)
          _ = (d₁ : ℝ) := hsq
      exact one_div_le_one_div_of_le (mul_pos (Real.sqrt_pos.mpr (by linarith))
        (Real.sqrt_pos.mpr hd₁_pos)) hden
    have htd_nn : 0 ≤ tau d ^ (2 * k) / (d : ℝ) ^ 2 :=
      div_nonneg (pow_nonneg (tau_nonneg d) (2 * k)) (sq_nonneg _)
    calc
      ∑ p ∈ T d d₁, tau p.1 ^ k * tau p.2 ^ k
        ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            tau (d * d₁ * v.1) ^ k * tau (d * v.2) ^ k :=
          Finset.sum_image_le_of_nonneg fun _ _ => mul_nonneg (htau_nn _) (htau_nn _)
      _ ≤ ∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊ ×ˢ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊,
            (tau d ^ k * tau d₁ ^ k * tau v.1 ^ k) * (tau d ^ k * tau v.2 ^ k) := by
          refine Finset.sum_le_sum fun v hv => ?_
          obtain ⟨hv1, hv2⟩ := Finset.mem_product.mp hv
          have hv1_pos : 1 ≤ v.1 := (Finset.mem_Icc.mp hv1).1
          have hv2_pos : 1 ≤ v.2 := (Finset.mem_Icc.mp hv2).1
          have h1a : tau (d * d₁ * v.1) ≤ tau d * tau d₁ * tau v.1 :=
            (tau_mul_le (d * d₁) v.1 (Nat.mul_pos hd1 hd₁1) hv1_pos).trans
              (mul_le_mul_of_nonneg_right (tau_mul_le d d₁ hd1 hd₁1) (tau_nonneg _))
          have h1 : tau (d * d₁ * v.1) ^ k ≤ tau d ^ k * tau d₁ ^ k * tau v.1 ^ k := by
            rw [← mul_pow, ← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) h1a k
          have h2 : tau (d * v.2) ^ k ≤ tau d ^ k * tau v.2 ^ k := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d v.2 hd1 hv2_pos) k
          exact mul_le_mul h1 h2 (htau_nn _)
            (mul_nonneg (mul_nonneg (htau_nn _) (htau_nn _)) (htau_nn _))
      _ = tau d ^ (2 * k) * tau d₁ ^ k *
            ((∑ v ∈ Finset.Icc 1 ⌊(2 * N) / ((d * d₁ : ℕ) : ℝ)⌋₊, tau v ^ k) *
             (∑ v ∈ Finset.Icc 1 ⌊(2 * N) / (d : ℝ)⌋₊, tau v ^ k)) := by
          rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v₂ _ => ?_
          have hpow : tau d ^ (2 * k) = tau d ^ k * tau d ^ k := by rw [two_mul, pow_add]
          rw [hpow]; ring
      _ ≤ tau d ^ (2 * k) * tau d₁ ^ k *
            ((Ck * (2 * N / ((d * d₁ : ℕ) : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k)) *
             (Ck * (2 * N / (d : ℝ)) * (Real.log (4 * N)) ^ (2 ^ k))) := by
          have hprod := mul_le_mul hS1 hS2
            (Finset.sum_nonneg fun _ _ => htau_nn _) (by positivity)
          exact mul_le_mul_of_nonneg_left hprod
            (mul_nonneg (pow_nonneg (tau_nonneg d) (2 * k)) (htau_nn d₁))
      _ = 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) * tau d₁ ^ k * (1 / (d₁ : ℝ)) := by
          have hlp : (Real.log (4 * N)) ^ (2 ^ k) * (Real.log (4 * N)) ^ (2 ^ k) =
              (Real.log (4 * N)) ^ (2 * 2 ^ k) := by rw [← pow_add, two_mul]
          rw [← hlp, Nat.cast_mul]
          field_simp [hd_pos.ne', hd₁_pos.ne']
          ring
      _ ≤ 4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) * tau d₁ ^ k *
            (1 / (Real.sqrt D * Real.sqrt (d₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_d1
            (mul_nonneg (mul_nonneg (by positivity) htd_nn) (htau_nn d₁))
      _ = (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) * (tau d₁ ^ k / Real.sqrt (d₁ : ℝ)) := by ring
  have hd_step : ∀ d ∈ Ds,
      ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁, tau p.1 ^ k * tau p.2 ^ k ≤
        (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
          (tau d ^ (2 * k + Esm) / (d : ℝ) ^ 2) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have htd_nn : 0 ≤ tau d ^ (2 * k) / (d : ℝ) ^ 2 :=
      div_nonneg (pow_nonneg (tau_nonneg d) (2 * k)) (sq_nonneg _)
    have hpref_nn : 0 ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
        (tau d ^ (2 * k) / (d : ℝ) ^ 2) := mul_nonneg (by positivity) htd_nn
    have hsub_d1 : D1s d ⊆ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d₁ => IsSmoothOver d d₁) := by
      intro d₁ hd₁
      obtain ⟨hd₁I, hsm, _⟩ := Finset.mem_filter.mp hd₁
      have hd₁_le : d₁ ≤ ⌊2 * N⌋₊ := by
        have h1 : (d₁ : ℝ) ≤ (2 * N) / (d : ℝ) :=
          (Nat.le_floor_iff (by positivity)).mp (Finset.mem_Icc.mp hd₁I).2
        have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
        have h2 : (2 * N) / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) hd1R
        exact (Nat.le_floor_iff (by linarith)).mpr (h1.trans h2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₁I).1, hd₁_le⟩, hsm⟩
    have hsm_bd := hsmooth d ⌊2 * N⌋₊ hd1
    calc
      ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁, tau p.1 ^ k * tau p.2 ^ k
        ≤ ∑ d₁ ∈ D1s d,
            (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
              (tau d ^ (2 * k) / (d : ℝ) ^ 2) * (tau d₁ ^ k / Real.sqrt (d₁ : ℝ)) :=
          Finset.sum_le_sum fun d₁ hd₁ => hinner_d1 d hd d₁ hd₁
      _ = (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) *
            ∑ d₁ ∈ D1s d, tau d₁ ^ k / Real.sqrt (d₁ : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) *
            ∑ d₁ ∈ (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun d₁ => IsSmoothOver d d₁),
              tau d₁ ^ k / Real.sqrt (d₁ : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub_d1 fun _ _ _ =>
              div_nonneg (htau_nn _) (Real.sqrt_nonneg _)) hpref_nn
      _ ≤ (4 * Ck ^ 2 * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k) / (d : ℝ) ^ 2) * (Csm * tau d ^ Esm) :=
          mul_le_mul_of_nonneg_left hsm_bd hpref_nn
      _ = (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k + Esm) / (d : ℝ) ^ 2) := by rw [pow_add]; ring
  have hlog2k : (Real.log (4 * N)) ^ (2 * 2 ^ k) ≤
      (2 : ℝ) ^ (2 * 2 ^ k) * (Real.log (2 * x)) ^ (2 * 2 ^ k) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlog4N_nn (log_four_N_le hN hNM hx) _
  rw [hsum_eq]
  calc
    ∑ p ∈ S, ‖β p.1‖ * ‖β p.2‖
      ≤ ∑ p ∈ S, tau p.1 ^ k * tau p.2 ^ k := hS_le
    _ ≤ ∑ p ∈ Ds.biUnion (fun d => (D1s d).biUnion (fun d₁ => T d d₁)),
          tau p.1 ^ k * tau p.2 ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ p ∈ (D1s d).biUnion (fun d₁ => T d d₁), tau p.1 ^ k * tau p.2 ^ k :=
        sum_biUnion_le_nonneg Ds _ _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds, ∑ d₁ ∈ D1s d, ∑ p ∈ T d d₁, tau p.1 ^ k * tau p.2 ^ k :=
        Finset.sum_le_sum fun d _ =>
          sum_biUnion_le_nonneg (D1s d) _ _ fun _ _ _ _ => mul_nonneg (htau_nn _) (htau_nn _)
    _ ≤ ∑ d ∈ Ds,
          (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
            (tau d ^ (2 * k + Esm) / (d : ℝ) ^ 2) := Finset.sum_le_sum hd_step
    _ = (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) *
          ∑ d ∈ Ds, tau d ^ (2 * k + Esm) / (d : ℝ) ^ 2 := by rw [← Finset.mul_sum]
    _ ≤ (4 * Ck ^ 2 * Csm * N ^ 2 * (Real.log (4 * N)) ^ (2 * 2 ^ k) / Real.sqrt D) * Call :=
        mul_le_mul_of_nonneg_left (hall ⌊2 * N⌋₊) (by positivity)
    _ ≤ (4 * Ck ^ 2 * Csm * N ^ 2 *
          ((2 : ℝ) ^ (2 * 2 ^ k) * (Real.log (2 * x)) ^ (2 * 2 ^ k)) / Real.sqrt D) * Call := by
        refine mul_le_mul_of_nonneg_right ?_ hCall.le
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg D)
        exact mul_le_mul_of_nonneg_left hlog2k (by positivity)
    _ = (4 * Ck ^ 2 * Csm * Call * (2 : ℝ) ^ (2 * 2 ^ k)) *
          N ^ 2 * (Real.log (2 * x)) ^ (2 * 2 ^ k) / Real.sqrt D := by ring

noncomputable def dispA (N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ primeSet Q a, c p *
    ∑ n ∈ (dyadic2 N).filter (fun n : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n

noncomputable def dispB (N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ p ∈ primeSet Q a, c p * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
    ∑ n ∈ (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) p), β n

noncomputable def dispW (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (psiBump r ((m : ℝ) / M) : ℂ) * (dispA N Q a c β m * starRingEnd ℂ (dispA N Q a c β m))

noncomputable def dispV (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (psiBump r ((m : ℝ) / M) : ℂ) * (dispA N Q a c β m * starRingEnd ℂ (dispB N Q a c β m))

noncomputable def dispU (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
    (psiBump r ((m : ℝ) / M) : ℂ) * (dispB N Q a c β m * starRingEnd ℂ (dispB N Q a c β m))

noncomputable def dispWDiag (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primeSet Q a, (c p * starRingEnd ℂ (c p)) *
    ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
            (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
          (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispWOff (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂), (c q₁ * starRingEnd ℂ (c q₂)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
            (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispVDiag (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primeSet Q a, (c p * starRingEnd ℂ (c p)) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
    ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
            (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p),
          (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispVOff (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂),
            (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispUDiag (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ p ∈ primeSet Q a,
    (c p * starRingEnd ℂ (c p)) *
      ((((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)) *
    ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
      ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
        β n₁ * starRingEnd ℂ (β n₂) *
        ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m p),
          (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispUOff (r : ℕ) (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) *
        ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          β n₁ * starRingEnd ℂ (β n₂) *
          ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m (q₁ * q₂)),
            (psiBump r ((m : ℝ) / M) : ℂ)

noncomputable def dispMT (M N Q : ℝ) (a : ℤ) (c β : ℕ → ℂ) : ℂ :=
  ∑ q₁ ∈ primeSet Q a,
    ∑ q₂ ∈ (primeSet Q a).filter (fun q₂ : ℕ => q₁ ≠ q₂),
      (c q₁ * starRingEnd ℂ (c q₂)) * (((3 : ℂ) / 2) * ((M : ℂ) / ((q₁ * q₂ : ℕ) : ℂ))) *
      ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
        ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
          β n₁ * starRingEnd ℂ (β n₂)

private lemma norm_sub_sq_eq_re (z w : ℂ) :
    ‖z - w‖ ^ 2 = (z * starRingEnd ℂ z - 2 * (z * starRingEnd ℂ w) + w * starRingEnd ℂ w).re := by
  have h1 : ∀ u : ℂ, (u * starRingEnd ℂ u).re = ‖u‖ ^ 2 := by
    intro u
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h2 : (w * starRingEnd ℂ z).re = (z * starRingEnd ℂ w).re := by
    have : starRingEnd ℂ (z * starRingEnd ℂ w) = w * starRingEnd ℂ z := by simp [mul_comm]
    rw [← this, Complex.conj_re]
  have hexp : (z - w) * starRingEnd ℂ (z - w) =
      z * starRingEnd ℂ z - z * starRingEnd ℂ w - w * starRingEnd ℂ z + w * starRingEnd ℂ w := by
    simp only [map_sub]; ring
  have h2re : (2 * (z * starRingEnd ℂ w)).re = 2 * (z * starRingEnd ℂ w).re := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  rw [← h1 (z - w), hexp]
  simp only [Complex.add_re, Complex.sub_re, h2re]
  linarith [h2]

lemma deltaPrime_sq_le_re_disp {r : ℕ} (hr : 1 ≤ r) {M N Q : ℝ}
    (hM : 1 ≤ M) (a : ℤ) (α β : ℕ → ℂ) :
    ∃ c : ℕ → ℂ, (∀ p : ℕ, ‖c p‖ ≤ 1) ∧
      (deltaPrime α β M N Q a) ^ 2 ≤
        (∑ m ∈ dyadic2 M, ‖α m‖ ^ 2) *
          (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re := by
  let c : ℕ → ℂ := fun p =>
    if errUnres α β M N p a = 0 then 0
    else starRingEnd ℂ (errUnres α β M N p a) / (‖errUnres α β M N p a‖ : ℂ)
  have hc : ∀ p : ℕ, ‖c p‖ ≤ 1 := by
    intro p
    dsimp [c]
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ p : ℕ, c p * errUnres α β M N p a = (‖errUnres α β M N p a‖ : ℂ) := by
    intro p
    dsimp [c]
    split_ifs with h0
    · simp [h0]
    · have hnorm_ne : (‖errUnres α β M N p a‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ _), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hnorm_ne]
  have hdelta_eq : (deltaPrime α β M N Q a : ℂ) =
      ∑ m ∈ dyadic2 M, α m * (dispA N Q a c β m - dispB N Q a c β m) := by
    unfold deltaPrime
    rw [Complex.ofReal_sum]
    have h1 : ∑ p ∈ primeSet Q a, (‖errUnres α β M N p a‖ : ℂ) =
        ∑ p ∈ primeSet Q a, c p * errUnres α β M N p a :=
      Finset.sum_congr rfl fun p _ => (hc_mul p).symm
    rw [h1]
    have h2 : ∀ p ∈ primeSet Q a, c p * errUnres α β M N p a =
        ∑ m ∈ dyadic2 M, α m * (c p *
          (∑ n ∈ (dyadic2 N).filter (fun n : ℕ => (p : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)), β n) -
          c p * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
          (∑ n ∈ (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) p), β n)) := by
      intro p _
      unfold errUnres dyadic2
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [Finset.sum_congr rfl h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdelta_nn : 0 ≤ deltaPrime α β M N Q a :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hdelta_le : deltaPrime α β M N Q a ≤
      ∑ m ∈ dyadic2 M, ‖α m‖ * ‖dispA N Q a c β m - dispB N Q a c β m‖ := by
    have hnorm : deltaPrime α β M N Q a = ‖(deltaPrime α β M N Q a : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdelta_nn]
    rw [hnorm, hdelta_eq]
    calc
      ‖∑ m ∈ dyadic2 M, α m * (dispA N Q a c β m - dispB N Q a c β m)‖
        ≤ ∑ m ∈ dyadic2 M, ‖α m * (dispA N Q a c β m - dispB N Q a c β m)‖ := norm_sum_le _ _
      _ = ∑ m ∈ dyadic2 M, ‖α m‖ * ‖dispA N Q a c β m - dispB N Q a c β m‖ :=
          Finset.sum_congr rfl fun _ _ => norm_mul _ _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (dyadic2 M)
    (fun m => ‖α m‖) (fun m => ‖dispA N Q a c β m - dispB N Q a c β m‖)
  have hsq_le : (deltaPrime α β M N Q a) ^ 2 ≤
      (∑ m ∈ dyadic2 M, ‖α m‖ ^ 2) *
        (∑ m ∈ dyadic2 M, ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2) :=
    (pow_le_pow_left₀ hdelta_nn hdelta_le 2).trans hcs
  have hsubM : dyadic2 M ⊆ Finset.Icc 1 ⌊3 * M⌋₊ := by
    intro m hm
    have hm1 : 1 ≤ m := dyadic2_pos hM hm
    have hm2 : m ≤ ⌊2 * M⌋₊ := (Finset.mem_Ioc.mp hm).2
    have hfl : ⌊2 * M⌋₊ ≤ ⌊3 * M⌋₊ := Nat.floor_mono (by linarith)
    exact Finset.mem_Icc.mpr ⟨hm1, hm2.trans hfl⟩
  have hbump_le : ∑ m ∈ dyadic2 M, ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
        psiBump r ((m : ℝ) / M) * ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2 := by
    have heq1 : ∑ m ∈ dyadic2 M, ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2 =
        ∑ m ∈ dyadic2 M,
          psiBump r ((m : ℝ) / M) * ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2 := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hgt : M < (m : ℝ) := dyadic2_gt (by linarith) hm
      have hle : (m : ℝ) ≤ 2 * M := dyadic2_le (by linarith) hm
      have hMpos : (0 : ℝ) < M := by linarith
      have ht1 : 1 ≤ (m : ℝ) / M := (one_le_div hMpos).mpr hgt.le
      have ht2 : (m : ℝ) / M ≤ 2 := (div_le_iff₀ hMpos).mpr hle
      rw [psiBump_eq_one hr ht1 ht2, one_mul]
    rw [heq1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubM fun m _ _ =>
      mul_nonneg (psiBump_nonneg r _) (sq_nonneg _)
  have hexp_re : ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊,
      psiBump r ((m : ℝ) / M) * ‖dispA N Q a c β m - dispB N Q a c β m‖ ^ 2 =
      (dispW r M N Q a c β - 2 * dispV r M N Q a c β + dispU r M N Q a c β).re := by
    unfold dispW dispV dispU
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [norm_sub_sq_eq_re]
    have hmul : (psiBump r ((m : ℝ) / M) : ℂ) *
          (dispA N Q a c β m * starRingEnd ℂ (dispA N Q a c β m)) -
        2 * ((psiBump r ((m : ℝ) / M) : ℂ) *
          (dispA N Q a c β m * starRingEnd ℂ (dispB N Q a c β m))) +
        (psiBump r ((m : ℝ) / M) : ℂ) *
          (dispB N Q a c β m * starRingEnd ℂ (dispB N Q a c β m)) =
        (psiBump r ((m : ℝ) / M) : ℂ) *
          (dispA N Q a c β m * starRingEnd ℂ (dispA N Q a c β m) -
           2 * (dispA N Q a c β m * starRingEnd ℂ (dispB N Q a c β m)) +
           dispB N Q a c β m * starRingEnd ℂ (dispB N Q a c β m)) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  refine ⟨c, hc, ?_⟩
  rw [← hexp_re]
  exact hsq_le.trans (mul_le_mul_of_nonneg_left hbump_le
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma psi_mul_filter_sums (z : ℂ) (s₁ s₂ : Finset ℕ) (P₁ P₂ : ℕ → Prop)
    [DecidablePred P₁] [DecidablePred P₂] (f₁ f₂ : ℕ → ℂ) :
    z * ((∑ n₁ ∈ s₁.filter P₁, f₁ n₁) * (∑ n₂ ∈ s₂.filter P₂, f₂ n₂)) =
      ∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, f₁ n₁ * f₂ n₂ * (if P₁ n₁ ∧ P₂ n₂ then z else 0) := by
  have h1 : ∑ n₁ ∈ s₁.filter P₁, f₁ n₁ = ∑ n₁ ∈ s₁, if P₁ n₁ then f₁ n₁ else 0 :=
    Finset.sum_filter _ _
  have h2 : ∑ n₂ ∈ s₂.filter P₂, f₂ n₂ = ∑ n₂ ∈ s₂, if P₂ n₂ then f₂ n₂ else 0 :=
    Finset.sum_filter _ _
  rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₂ _ => ?_
  by_cases hp1 : P₁ n₁ <;> by_cases hp2 : P₂ n₂ <;> simp [hp1, hp2]
  ring

private lemma disp_swap_split (I P : Finset ℕ) (S₁ S₂ : ℕ → Finset ℕ)
    (w : ℕ → ℕ → ℂ) (f₁ f₂ : ℕ → ℂ) (g : ℕ → ℂ) (Q : ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    [∀ q₁ q₂ n₁ n₂ m, Decidable (Q q₁ q₂ n₁ n₂ m)] :
    (∑ m ∈ I, ∑ q₁ ∈ P, ∑ q₂ ∈ P, w q₁ q₂ *
      ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₂, f₁ n₁ * f₂ n₂ * (if Q q₁ q₂ n₁ n₂ m then g m else 0)) =
    (∑ p ∈ P, w p p *
      ∑ n₁ ∈ S₁ p, ∑ n₂ ∈ S₂ p, f₁ n₁ * f₂ n₂ *
        ∑ m ∈ I.filter (fun m => Q p p n₁ n₂ m), g m) +
    (∑ q₁ ∈ P, ∑ q₂ ∈ P.filter (fun q₂ => q₁ ≠ q₂), w q₁ q₂ *
      ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₂, f₁ n₁ * f₂ n₂ *
        ∑ m ∈ I.filter (fun m => Q q₁ q₂ n₁ n₂ m), g m) := by
  rw [Finset.sum_comm]
  have hswap : ∀ q₁ ∈ P,
      ∑ m ∈ I, ∑ q₂ ∈ P, w q₁ q₂ *
        ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₂, f₁ n₁ * f₂ n₂ * (if Q q₁ q₂ n₁ n₂ m then g m else 0) =
      ∑ q₂ ∈ P, w q₁ q₂ *
        ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₂, f₁ n₁ * f₂ n₂ *
          ∑ m ∈ I.filter (fun m => Q q₁ q₂ n₁ n₂ m), g m := by
    intro q₁ _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    rw [← Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
  have hsplit := (Finset.sum_filter_add_sum_filter_not P (fun q₂ => q₁ = q₂)
    (fun q₂ => w q₁ q₂ * ∑ n₁ ∈ S₁ q₁, ∑ n₂ ∈ S₂ q₂, f₁ n₁ * f₂ n₂ *
      ∑ m ∈ I.filter (fun m => Q q₁ q₂ n₁ n₂ m), g m)).symm
  rw [hsplit]
  congr 1
  have hfilt_eq : P.filter (fun q₂ => q₁ = q₂) = {q₁} := by
    ext q₂; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨h ▸ hq₁, h.symm⟩⟩
  rw [hfilt_eq, Finset.sum_singleton]

lemma dispW_eq_diag_add_off (r : ℕ) {M N Q : ℝ} (hQ : 2 ≤ Q) (a : ℤ) (c β : ℕ → ℂ) :
    dispW r M N Q a c β = dispWDiag r M N Q a c β + dispWOff r M N Q a c β := by
  have hterm : ∀ m : ℕ,
      (psiBump r ((m : ℝ) / M) : ℂ) * (dispA N Q a c β m * starRingEnd ℂ (dispA N Q a c β m)) =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a, (c q₁ * starRingEnd ℂ (c q₂)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)
               then (psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold dispA
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ hq₂ => ?_
    rw [map_mul, map_sum]
    have hq1_props := primeSet_mem_props hQ hq₁
    have hq2_props := primeSet_mem_props hQ hq₂
    have hf1 : (dyadic2 N).filter (fun n : ℕ => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₁)).filter
          (fun n : ℕ => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub hq1_props.1 hq1_props.2.1 h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hf2 : (dyadic2 N).filter (fun n : ℕ => (q₂ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₂)).filter
          (fun n : ℕ => (q₂ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub hq2_props.1 hq2_props.2.1 h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    rw [hf1, hf2, ← psi_mul_filter_sums]
    ring
  unfold dispW dispWDiag dispWOff
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  exact disp_swap_split (Finset.Icc 1 ⌊3 * M⌋₊) (primeSet Q a)
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q₁ q₂ => c q₁ * starRingEnd ℂ (c q₂)) β (fun n => starRingEnd ℂ (β n))
    (fun m => (psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ n₁ n₂ m => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧
      (q₂ : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a))

lemma dispV_eq_diag_add_off (r : ℕ) {M N Q : ℝ} (hQ : 2 ≤ Q) (a : ℤ) (c β : ℕ → ℂ) :
    dispV r M N Q a c β = dispVDiag r M N Q a c β + dispVOff r M N Q a c β := by
  have hterm : ∀ m : ℕ,
      (psiBump r ((m : ℝ) / M) : ℂ) * (dispA N Q a c β m * starRingEnd ℂ (dispB N Q a c β m)) =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂
               then (psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold dispA dispB
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, map_sum]
    have hq1_props := primeSet_mem_props hQ hq₁
    have hf1 : (dyadic2 N).filter (fun n : ℕ => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₁)).filter
          (fun n : ℕ => (q₁ : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)) := by
      ext n; simp only [Finset.mem_filter]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, (coprime_of_dvd_mul_sub hq1_props.1 hq1_props.2.1 h2).2⟩, h2⟩,
        fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hf2 : (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) q₂) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₂)).filter
          (fun _ => Nat.Coprime m q₂) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    rw [hf1, hf2, ← psi_mul_filter_sums]
    ring
  unfold dispV dispVDiag dispVOff
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  exact disp_swap_split (Finset.Icc 1 ⌊3 * M⌋₊) (primeSet Q a)
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q₁ q₂ => (c q₁ * starRingEnd ℂ (c q₂)) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ))
    β (fun n => starRingEnd ℂ (β n))
    (fun m => (psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ n₁ _ m => (q₁ : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m q₂)

lemma dispU_eq_diag_add_off (r : ℕ) {M N Q : ℝ} (a : ℤ) (c β : ℕ → ℂ) :
    dispU r M N Q a c β = dispUDiag r M N Q a c β + dispUOff r M N Q a c β := by
  have hterm : ∀ m : ℕ,
      (psiBump r ((m : ℝ) / M) : ℂ) * (dispB N Q a c β m * starRingEnd ℂ (dispB N Q a c β m)) =
      ∑ q₁ ∈ primeSet Q a, ∑ q₂ ∈ primeSet Q a,
        (c q₁ * starRingEnd ℂ (c q₂)) *
          ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) *
        ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ q₁),
          ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ q₂),
            β n₁ * starRingEnd ℂ (β n₂) *
              (if Nat.Coprime m q₁ ∧ Nat.Coprime m q₂
               then (psiBump r ((m : ℝ) / M) : ℂ) else 0) := by
    intro m
    unfold dispB
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, map_sum]
    have hf1 : (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) q₁) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₁)).filter (fun _ => Nat.Coprime m q₁) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    have hf2 : (dyadic2 N).filter (fun n : ℕ => Nat.Coprime (m * n) q₂) =
        ((dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q₂)).filter (fun _ => Nat.Coprime m q₂) := by
      ext n; simp only [Finset.mem_filter, Nat.coprime_mul_iff_left]; tauto
    rw [hf1, hf2, ← psi_mul_filter_sums]
    ring
  unfold dispU dispUDiag dispUOff
  rw [Finset.sum_congr rfl fun m _ => hterm m]
  rw [disp_swap_split (Finset.Icc 1 ⌊3 * M⌋₊) (primeSet Q a)
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q => (dyadic2 N).filter (fun n : ℕ => Nat.Coprime n q))
    (fun q₁ q₂ => (c q₁ * starRingEnd ℂ (c q₂)) *
      ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)))
    β (fun n => starRingEnd ℂ (β n))
    (fun m => (psiBump r ((m : ℝ) / M) : ℂ))
    (fun q₁ q₂ _ _ m => Nat.Coprime m q₁ ∧ Nat.Coprime m q₂)]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun p _ => ?_
    refine congrArg (fun x : ℂ => (c p * starRingEnd ℂ (c p)) *
      ((((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)) * x) ?_
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    refine congrArg (fun x : ℂ => β n₁ * starRingEnd ℂ (β n₂) * x) ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp
  · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
    refine congrArg (fun x : ℂ => (c q₁ * starRingEnd ℂ (c q₂)) *
      ((((1 / (Nat.totient q₁ : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient q₂ : ℝ)) : ℝ) : ℂ)) * x) ?_
    refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
    refine congrArg (fun x : ℂ => β n₁ * starRingEnd ℂ (β n₂) * x) ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext m; simp [Nat.coprime_mul_iff_right]

lemma norm_sum_beta_mul_bound {s₁ s₂ : Finset ℕ} {N B : ℝ}
    (hs₁ : s₁ ⊆ dyadic2 N) (hs₂ : s₂ ⊆ dyadic2 N) (hB : 0 ≤ B)
    (β : ℕ → ℂ) (F : ℕ → ℕ → ℂ) (hF : ∀ n₁ ∈ s₁, ∀ n₂ ∈ s₂, ‖F n₁ n₂‖ ≤ B) :
    ‖∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, β n₁ * starRingEnd ℂ (β n₂) * F n₁ n₂‖ ≤
      B * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  calc
    ‖∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, β n₁ * starRingEnd ℂ (β n₂) * F n₁ n₂‖
      ≤ ∑ n₁ ∈ s₁, ∑ n₂ ∈ s₂, ‖β n₁‖ * ‖β n₂‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
        rw [norm_mul, norm_mul, Complex.norm_conj]
        exact mul_le_mul_of_nonneg_left (hF n₁ hn₁ n₂ hn₂) (by positivity)
    _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N, ‖β n₁‖ * ‖β n₂‖ * B := by
        refine (Finset.sum_le_sum fun n₁ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg hs₂ fun _ _ _ => by positivity).trans ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg hs₁
          fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
    _ = B * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => by ring

lemma norm_dispUDiag_le (r : ℕ) {M N Q : ℝ} (hM : 1 ≤ M) (hQ : 2 ≤ Q)
    (a : ℤ) {c β : ℕ → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1) :
    ‖dispUDiag r M N Q a c β‖ ≤ 54 * (M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have hQpos : (0 : ℝ) < Q := by linarith
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold dispUDiag
  calc
    ‖∑ p ∈ primeSet Q a, _‖
      ≤ ∑ p ∈ primeSet Q a, ‖(c p * starRingEnd ℂ (c p)) *
          ((((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m p),
                (psiBump r ((m : ℝ) / M) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ primeSet Q a, (9 / Q ^ 2) * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprops := primeSet_mem_props hQ hp
        have htot_pos : (0 : ℝ) < (Nat.totient p : ℝ) := by linarith [hprops.2.2.2.2.2.2]
        have hinv : 1 / (Nat.totient p : ℝ) ≤ 3 / Q := by
          rw [div_le_div_iff₀ htot_pos hQpos]; linarith [hprops.2.2.2.2.2.2]
        have hphi : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
            (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ ≤ 9 / Q ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (1 / (Nat.totient p : ℝ)) * (1 / (Nat.totient p : ℝ))
              ≤ (3 / Q) * (3 / Q) := mul_le_mul hinv hinv (by positivity) (by positivity)
            _ = 9 / Q ^ 2 := by ring
        have hm_bd : ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m p),
            (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤ 3 * M := by
          calc
            _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m p),
                psiBump r ((m : ℝ) / M) := by
              refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r _)]
            _ ≤ ∑ m ∈ Finset.Icc 1 ⌊3 * M⌋₊, psiBump r ((m : ℝ) / M) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => psiBump_nonneg r _
            _ ≤ 3 * M := psiBump_sum_Icc_le r hM
        have hn_bd := norm_sum_beta_mul_bound
          (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ p) (dyadic2 N))
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ p) (dyadic2 N))
          (by linarith : (0 : ℝ) ≤ 3 * M) β (fun _ _ =>
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => Nat.Coprime m p),
              (psiBump r ((m : ℝ) / M) : ℂ)) (fun _ _ _ _ => hm_bd)
        rw [norm_mul, norm_mul]
        calc
          ‖c p * starRingEnd ℂ (c p)‖ *
              ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ *
              ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p), _‖
            ≤ 1 * (9 / Q ^ 2) * ((3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
              mul_le_mul (mul_le_mul (norm_c_mul_conj_le_one hc p p) hphi (norm_nonneg _)
                zero_le_one) hn_bd (norm_nonneg _) (by positivity)
          _ = (9 / Q ^ 2) * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring
    _ = ((primeSet Q a).card : ℝ) * ((9 / Q ^ 2) * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((9 / Q ^ 2) * (3 * M) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity)
    _ = 54 * (M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by field_simp [hQpos.ne']; ring

lemma norm_dispVDiag_le {r : ℕ} (hr : 2 ≤ r) {M N Q : ℝ}
    (hQ : 2 ≤ Q) (hQM : Q ≤ M) (a : ℤ) {c β : ℕ → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1) :
    ‖dispVDiag r M N Q a c β‖ ≤ 42 * (M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
  have hM : 1 ≤ M := by linarith
  have hQpos : (0 : ℝ) < Q := by linarith
  have hSβ_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold dispVDiag
  calc
    ‖∑ p ∈ primeSet Q a, _‖
      ≤ ∑ p ∈ primeSet Q a, ‖(c p * starRingEnd ℂ (c p)) * (((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p),
                (psiBump r ((m : ℝ) / M) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ primeSet Q a, (3 / Q) * (7 * M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprops := primeSet_mem_props hQ hp
        have htot_pos : (0 : ℝ) < (Nat.totient p : ℝ) := by linarith [hprops.2.2.2.2.2.2]
        have hinv : 1 / (Nat.totient p : ℝ) ≤ 3 / Q := by
          rw [div_le_div_iff₀ htot_pos hQpos]; linarith [hprops.2.2.2.2.2.2]
        have hphi : ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ ≤ 3 / Q := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact hinv
        have hp_lo : Q / 2 ≤ (p : ℝ) := hprops.2.2.2.2.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hm_ap : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p),
              (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤ 7 * M / Q := by
          intro n₁ hn₁
          have hcop1 : Nat.Coprime n₁ p := (Finset.mem_filter.mp hn₁).2
          let r0 : ℤ := a * (BettinChandee.invVal n₁ p : ℤ)
          have hsub : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p) ⊆
              (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => (m : ℤ) ≡ r0 [ZMOD (p : ℤ)]) := by
            intro m hm
            obtain ⟨hmI, hdvd, _⟩ := Finset.mem_filter.mp hm
            exact Finset.mem_filter.mpr ⟨hmI, (dvd_mul_sub_iff_modEq hprops.1 hcop1).mp hdvd⟩
          have h3Mp : 3 * M / (p : ℝ) + 1 ≤ 7 * M / Q := by
            have h1 : 3 * M / (p : ℝ) ≤ 6 * M / Q := by
              rw [div_le_div_iff₀ hp_pos hQpos]; nlinarith
            have h2 : (1 : ℝ) ≤ M / Q := (one_le_div hQpos).mpr hQM
            have h3 : 6 * M / Q + M / Q = 7 * M / Q := by ring
            linarith
          calc
            _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p),
                psiBump r ((m : ℝ) / M) := by
              refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r _)]
            _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
                (fun m : ℕ => (m : ℤ) ≡ r0 [ZMOD (p : ℤ)]),
                psiBump r ((m : ℝ) / M) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => psiBump_nonneg r _
            _ ≤ 3 * M / (p : ℝ) + 1 := poisson_ap_real_sum_bound r hr p r0 M hprops.1.one_le hM
            _ ≤ 7 * M / Q := h3Mp
        have hn_bd := norm_sum_beta_mul_bound
          (Finset.filter_subset (fun n₁ : ℕ => Nat.Coprime n₁ p) (dyadic2 N))
          (Finset.filter_subset (fun n₂ : ℕ => Nat.Coprime n₂ p) (dyadic2 N))
          (by positivity : (0 : ℝ) ≤ 7 * M / Q) β (fun n₁ _ =>
            ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
              (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ Nat.Coprime m p),
              (psiBump r ((m : ℝ) / M) : ℂ)) (fun n₁ hn₁ _ _ => hm_ap n₁ hn₁)
        rw [norm_mul, norm_mul]
        calc
          ‖c p * starRingEnd ℂ (c p)‖ * ‖(((1 / (Nat.totient p : ℝ)) : ℝ) : ℂ)‖ *
              ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p), _‖
            ≤ 1 * (3 / Q) * ((7 * M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
              mul_le_mul (mul_le_mul (norm_c_mul_conj_le_one hc p p) hphi (norm_nonneg _)
                zero_le_one) hn_bd (norm_nonneg _) (by positivity)
          _ = (3 / Q) * (7 * M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by ring
    _ = ((primeSet Q a).card : ℝ) * ((3 / Q) * (7 * M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((3 / Q) * (7 * M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2) :=
        mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity)
    _ = 42 * (M / Q) * (∑ n ∈ dyadic2 N, ‖β n‖) ^ 2 := by field_simp [hQpos.ne']; ring

lemma norm_dispWDiag_le {r : ℕ} (hr : 2 ≤ r) {M N Q : ℝ}
    (hN : 2 ≤ N) (hNQ : N ≤ Q) (hQM : Q ≤ M) (a : ℤ) {c β : ℕ → ℂ} (hc : ∀ p, ‖c p‖ ≤ 1) :
    ‖dispWDiag r M N Q a c β‖ ≤ 42 * M * (∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) := by
  have hQ : 2 ≤ Q := by linarith
  have hM : 1 ≤ M := by linarith
  have hQpos : (0 : ℝ) < Q := by linarith
  have hS2_nn : 0 ≤ ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold dispWDiag
  calc
    ‖∑ p ∈ primeSet Q a, _‖
      ≤ ∑ p ∈ primeSet Q a, ‖(c p * starRingEnd ℂ (c p)) *
          ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ primeSet Q a, (7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprops := primeSet_mem_props hQ hp
        have hp_lo : Q / 2 ≤ (p : ℝ) := hprops.2.2.2.2.1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have h3Mp : 3 * M / (p : ℝ) + 1 ≤ 7 * M / Q := by
          have h1 : 3 * M / (p : ℝ) ≤ 6 * M / Q := by
            rw [div_le_div_iff₀ hp_pos hQpos]; nlinarith
          have h2 : (1 : ℝ) ≤ M / Q := (one_le_div hQpos).mpr hQM
          have h3 : 6 * M / Q + M / Q = 7 * M / Q := by ring
          linarith
        have hm_bd : ∀ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ∀ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
              ‖∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤
              if (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) then 7 * M / Q else 0 := by
          intro n₁ hn₁ n₂ _
          split_ifs with hdiv
          · have hcop1 : Nat.Coprime n₁ p := (Finset.mem_filter.mp hn₁).2
            let r0 : ℤ := a * (BettinChandee.invVal n₁ p : ℤ)
            have hsub : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) ⊆
                (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ => (m : ℤ) ≡ r0 [ZMOD (p : ℤ)]) := by
              intro m hm
              obtain ⟨hmI, hd1, _⟩ := Finset.mem_filter.mp hm
              exact Finset.mem_filter.mpr ⟨hmI, (dvd_mul_sub_iff_modEq hprops.1 hcop1).mp hd1⟩
            calc
              _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                  psiBump r ((m : ℝ) / M) := by
                refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_))
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiBump_nonneg r _)]
              _ ≤ ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter
                  (fun m : ℕ => (m : ℤ) ≡ r0 [ZMOD (p : ℤ)]),
                  psiBump r ((m : ℝ) / M) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => psiBump_nonneg r _
              _ ≤ 3 * M / (p : ℝ) + 1 := poisson_ap_real_sum_bound r hr p r0 M hprops.1.one_le hM
              _ ≤ 7 * M / Q := h3Mp
          · have hempty : (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro m _ ⟨hd1, hd2⟩
              have hcopm : Nat.Coprime m p :=
                (coprime_of_dvd_mul_sub hprops.1 hprops.2.1 hd1).1
              have hsub_dvd : (p : ℤ) ∣ (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by
                have h := dvd_sub hd1 hd2
                have heq : (((m * n₁ : ℕ) : ℤ) - a) - (((m * n₂ : ℕ) : ℤ) - a) =
                    (m : ℤ) * ((n₁ : ℤ) - (n₂ : ℤ)) := by push_cast; ring
                rwa [heq] at h
              exact hdiv (hcopm.symm.isCoprime.dvd_of_dvd_mul_left hsub_dvd)
            rw [hempty, Finset.sum_empty, norm_zero]
        have hpair_bd : ∑ n₁ ∈ dyadic2 N,
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
              ‖β n₁‖ * ‖β n₂‖ ≤ 3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2 := by
          have ham : ∑ n₁ ∈ dyadic2 N,
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                ‖β n₁‖ * ‖β n₂‖ ≤
              ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                  ((‖β n₁‖ ^ 2) / 2 + (‖β n₂‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum fun n₂ _ => ?_
            nlinarith [sq_nonneg (‖β n₁‖ - ‖β n₂‖)]
          have hsym : ∑ n₁ ∈ dyadic2 N,
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                (‖β n₂‖ ^ 2) / 2 =
              ∑ n₁ ∈ dyadic2 N,
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                  (‖β n₁‖ ^ 2) / 2 := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
            have hiff : ((p : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ)) ↔ ((p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)) := by
              rw [show (n₂ : ℤ) - (n₁ : ℤ) = -((n₁ : ℤ) - (n₂ : ℤ)) by ring, dvd_neg]
            simp only [hiff]
          have hsplit : ∑ n₁ ∈ dyadic2 N,
              ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                ((‖β n₁‖ ^ 2) / 2 + (‖β n₂‖ ^ 2) / 2) =
              ∑ n₁ ∈ dyadic2 N,
                (((dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ))).card : ℝ) *
                  ‖β n₁‖ ^ 2 := by
            simp_rw [Finset.sum_add_distrib]
            rw [hsym, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
          calc
            _ ≤ _ := ham
            _ = ∑ n₁ ∈ dyadic2 N,
                  (((dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ))).card : ℝ) *
                    ‖β n₁‖ ^ 2 := hsplit
            _ ≤ ∑ n₁ ∈ dyadic2 N, 3 * ‖β n₁‖ ^ 2 :=
                Finset.sum_le_sum fun n₁ hn₁ =>
                  mul_le_mul_of_nonneg_right (card_dyadic2_sub_dvd_le_three hN hNQ hp hn₁)
                    (sq_nonneg _)
            _ = 3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2 := by rw [← Finset.mul_sum]
        have hn_bd : ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
            ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
              β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ (Finset.Icc 1 ⌊3 * M⌋₊).filter (fun m : ℕ =>
                  (p : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a) ∧ (p : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a)),
                (psiBump r ((m : ℝ) / M) : ℂ)‖ ≤
            (7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) := by
          calc
            _ ≤ ∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p),
                ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => Nat.Coprime n₂ p),
                  ‖β n₁‖ * ‖β n₂‖ * (if (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) then 7 * M / Q else 0) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ => ?_)
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₂ hn₂ => ?_)
                rw [norm_mul, norm_mul, Complex.norm_conj]
                exact mul_le_mul_of_nonneg_left (hm_bd n₁ hn₁ n₂ hn₂) (by positivity)
            _ ≤ ∑ n₁ ∈ dyadic2 N, ∑ n₂ ∈ dyadic2 N,
                  ‖β n₁‖ * ‖β n₂‖ * (if (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ) then 7 * M / Q else 0) := by
                refine (Finset.sum_le_sum fun n₁ _ =>
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
                    split_ifs <;> positivity).trans ?_
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
            _ = (7 * M / Q) * ∑ n₁ ∈ dyadic2 N,
                  ∑ n₂ ∈ (dyadic2 N).filter (fun n₂ : ℕ => (p : ℤ) ∣ (n₁ : ℤ) - (n₂ : ℤ)),
                    ‖β n₁‖ * ‖β n₂‖ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₁ _ => ?_
                rw [Finset.sum_filter, Finset.mul_sum]
                refine Finset.sum_congr rfl fun n₂ _ => ?_
                split_ifs <;> ring
            _ ≤ (7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) :=
                mul_le_mul_of_nonneg_left hpair_bd (by positivity)
        rw [norm_mul]
        calc
          ‖c p * starRingEnd ℂ (c p)‖ *
              ‖∑ n₁ ∈ (dyadic2 N).filter (fun n₁ : ℕ => Nat.Coprime n₁ p), _‖
            ≤ 1 * ((7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2)) :=
              mul_le_mul (norm_c_mul_conj_le_one hc p p) hn_bd (norm_nonneg _) zero_le_one
          _ = (7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) := one_mul _
    _ = ((primeSet Q a).card : ℝ) * ((7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q) * ((7 * M / Q) * (3 * ∑ n ∈ dyadic2 N, ‖β n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_right (primeSet_card_le hQ a) (by positivity)
    _ = 42 * M * (∑ n ∈ dyadic2 N, ‖β n‖ ^ 2) := by field_simp [hQpos.ne']; ring

end FouvryRadziwill
