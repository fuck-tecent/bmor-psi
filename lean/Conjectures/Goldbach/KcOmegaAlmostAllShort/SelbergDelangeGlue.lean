import Mathlib
import Conjectures.Goldbach.KcOmegaAlmostAllShort.Defs
import Conjectures.Goldbach.KcOmegaAlmostAllShort.MajorArcsAndModel

namespace KcAAS

noncomputable section

open Finset Filter MeasureTheory
open scoped BigOperators Interval Classical

private lemma bern_sub_le_pow {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * δ ≤ (1 - δ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := bern_sub_le_pow h0 h1 n
    have hmul := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - δ by linarith)
    rw [pow_succ]
    have hnn : 0 ≤ (n : ℝ) * δ ^ 2 := by positivity
    push_cast
    nlinarith only [hmul, hnn]

private lemma factorial_le_pow : ∀ n : ℕ, (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := factorial_le_pow n
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hle : (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) ^ n := by
      gcongr; exact_mod_cast Nat.le_succ n
    have hpos : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left ih hpos).trans (mul_le_mul_of_nonneg_left hle hpos)

private lemma log_le_four_rpow_quarter {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1 / 4 : ℝ))
  rw [Real.log_rpow ht] at h1
  linarith

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) :
    Real.log t ≤ 2 * Real.sqrt t := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  rw [Real.log_sqrt ht.le] at h1
  linarith

private lemma eventually_rpow_mul_exp_neg_le (a c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ U0 : ℝ, 1 ≤ U0 ∧ ∀ u : ℝ, U0 ≤ u → u ^ a * Real.exp (-(c * u)) ≤ ε := by
  let k : ℕ := Nat.ceil (max 0 a) + 1
  have hlim : Filter.Tendsto (fun u : ℝ => u ^ k * Real.exp (-(c * u))) Filter.atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have h2 : Filter.Tendsto (fun u : ℝ => c * u) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc tendsto_id
    have h3 := (h1.comp h2).const_mul (c ^ k)⁻¹
    simp only [mul_zero] at h3
    refine h3.congr fun u => ?_
    dsimp only [Function.comp_apply]
    rw [mul_pow]
    have hck : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
    field_simp [hck]
  obtain ⟨U1, hU1⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨max 1 U1, le_max_left 1 U1, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left 1 U1).trans hu
  have hak : a ≤ (k : ℝ) := by
    dsimp only [k]; push_cast
    exact (le_max_right 0 a).trans ((Nat.le_ceil _).trans (by linarith))
  have hpow : u ^ a ≤ u ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hu1 hak
  calc u ^ a * Real.exp (-(c * u))
      ≤ u ^ k * Real.exp (-(c * u)) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ ε := (hU1 u ((le_max_right 1 U1).trans hu)).le

private lemma one_le_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith only [h1, h2]

private lemma C2_pos : 0 < C2 := by
  let f : ℕ → ℝ := fun p => if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hf_pos : ∀ p : ℕ, 0 < f p := by
    intro p; dsimp only [f]
    split_ifs with h
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      have hdiv : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hp3])
      linarith
    · norm_num
  have hlog_neg_le : ∀ p : ℕ, 0 ≤ -Real.log (f p) ∧
      -Real.log (f p) ≤ if 2 ≤ p then 2 / ((p : ℝ) - 1) ^ 2 else 0 := by
    intro p; dsimp only [f]
    split_ifs with h h2
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.2
      set t : ℝ := 1 / ((p : ℝ) - 1) ^ 2
      have ht0 : 0 ≤ t := by positivity
      have ht4 : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hp3])
      have h1t : 0 < 1 - t := by linarith
      have hle0 : Real.log (1 - t) ≤ 0 := Real.log_nonpos h1t.le (by linarith)
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
      rw [Real.log_inv] at hinv
      have hsub_eq : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
      have hfrac : (1 - t)⁻¹ - 1 ≤ 2 * t := by
        rw [hsub_eq, div_le_iff₀ h1t]
        nlinarith only [ht0, ht4]
      refine ⟨by linarith, ?_⟩
      calc -Real.log (1 - t) ≤ 2 * t := hinv.trans hfrac
        _ = 2 / ((p : ℝ) - 1) ^ 2 := by dsimp only [t]; ring
    · exfalso; omega
    · simp only [Real.log_one, neg_zero]; exact ⟨le_rfl, by positivity⟩
    · simp
  have hsum_dom : Summable (fun p : ℕ => if 2 ≤ p then (2 : ℝ) / ((p : ℝ) - 1) ^ 2 else 0) := by
    have hshift : Summable (fun n : ℕ => (2 : ℝ) / ((n : ℝ)) ^ 2) := by
      simpa only [div_eq_mul_inv, one_mul] using
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (2 : ℝ)
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_) hshift
    split_ifs
    · have heq : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [heq]
    · positivity
  have hsum_neg : Summable (fun p : ℕ => -Real.log (f p)) :=
    Summable.of_nonneg_of_le (fun p => (hlog_neg_le p).1) (fun p => (hlog_neg_le p).2) hsum_dom
  have hsum : Summable (fun p : ℕ => Real.log (f p)) := by
    simpa only [neg_neg] using hsum_neg.neg
  have hprod := hsum.hasSum.rexp
  have hfun_eq : (Real.exp ∘ fun p => Real.log (f p)) = f := funext fun p => Real.exp_log (hf_pos p)
  rw [hfun_eq] at hprod
  change 0 < ∏' p : ℕ, f p
  rw [hprod.tprod_eq]
  exact Real.exp_pos _

private lemma Sstar_ge_two_C2 (N : ℕ) : 2 * C2 ≤ Sstar N := by
  unfold Sstar
  have hprod : 1 ≤ ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine one_le_finset_prod _ _ fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [one_le_div (by linarith : 0 < (p : ℝ) - 2)]
    linarith
  have h2C2 : 0 < 2 * C2 := mul_pos two_pos C2_pos
  nlinarith only [hprod, h2C2]

private lemma Sstar_pos (N : ℕ) : 0 < Sstar N :=
  (mul_pos two_pos C2_pos).trans_le (Sstar_ge_two_C2 N)

private lemma primeFactors_card_le_two_log {d : ℕ} (hd : 1 ≤ d) :
    (d.primeFactors.card : ℝ) ≤ 2 * Real.log (d : ℝ) := by
  have hle_d : ∏ p ∈ d.primeFactors, p ≤ d := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd d)
  have h2pow : 2 ^ d.primeFactors.card ≤ ∏ p ∈ d.primeFactors, p := by
    calc 2 ^ d.primeFactors.card
        = ∏ _p ∈ d.primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ d.primeFactors, p :=
          Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow_le : (2 : ℝ) ^ d.primeFactors.card ≤ (d : ℝ) := by exact_mod_cast h2pow.trans hle_d
  have hlog := Real.log_le_log (by positivity) hpow_le
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) d.primeFactors.card]

private lemma rhoFn_nonneg (d : ℕ) : 0 ≤ rhoFn d := by
  unfold rhoFn
  refine Finset.prod_nonneg fun p hp => ?_
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

private lemma prod_shift_ratio_le_card_add_one :
    ∀ (k : ℕ) (S : Finset ℕ), S.card = k → (∀ p ∈ S, 2 < p) →
      (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤ (k : ℝ) + 1
  | 0, S, hk, _ => by rw [Finset.card_eq_zero.mp hk]; simp
  | k + 1, S, hk, hS => by
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := Finset.max'_mem S hne
    have hsub : S ⊆ Finset.Icc 3 m := fun p hp =>
      Finset.mem_Icc.mpr ⟨hS p hp, Finset.le_max' S p hp⟩
    have hcard_le : k + 1 ≤ (Finset.Icc 3 m).card := hk ▸ Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard_le
    have hm3 : 3 ≤ m := hS m hm_mem
    have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) - 2 := by
      have hcast : ((k + 3 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k + 3 ≤ m)
      push_cast at hcast; linarith
    have hm_ratio : ((m : ℝ) - 1) / ((m : ℝ) - 2) ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith only [hm_ge]
    have hS'_card : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hm_mem, hk]; omega
    have hih := prod_shift_ratio_le_card_add_one k (S.erase m) hS'_card
      (fun p hp => hS p (Finset.mem_of_mem_erase hp))
    have hprod_nn : 0 ≤ ∏ p ∈ S.erase m, ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p (Finset.mem_of_mem_erase hp)
      exact div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase S _ hm_mem]
    have hhk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    calc ((m : ℝ) - 1) / ((m : ℝ) - 2) * (∏ p ∈ S.erase m, ((p : ℝ) - 1) / ((p : ℝ) - 2))
        ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) * ((k : ℝ) + 1) :=
          mul_le_mul hm_ratio hih hprod_nn (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; field_simp [hhk1]; ring

private lemma rhoFn_le_two_log_add_one {d : ℕ} (hd : 1 ≤ d) :
    rhoFn d ≤ 2 * Real.log (d : ℝ) + 1 := by
  unfold rhoFn
  let S := d.primeFactors.filter (fun p => 2 < p)
  have h1 := prod_shift_ratio_le_card_add_one S.card S rfl (fun p hp => (Finset.mem_filter.mp hp).2)
  have h2 : (S.card : ℝ) ≤ (d.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
  linarith [primeFactors_card_le_two_log hd]

private lemma rN_nonneg (N n : ℕ) : 0 ≤ rN N n := by
  unfold rN; split_ifs; exact rhoFn_nonneg n; exact le_rfl

private lemma rN_le_rhoFn (N n : ℕ) : rN N n ≤ rhoFn n := by
  unfold rN; split_ifs; exact le_rfl; exact rhoFn_nonneg n

private lemma sum_inv_primes_le {x : ℝ} (hx : 80 ≤ x) :
    (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      3 * Real.log (Real.log x) + 82 := by
  have hθ_bd : ∀ t ∈ Set.Icc (80 : ℝ) x,
      |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ t := by
    intro t ht
    have ht_pos : 0 < t := by linarith [ht.1]
    have hθ_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
      Finset.sum_nonneg fun p hp =>
        Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le)
    have hθ_le_ψ : (∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) ≤
        ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
      calc _ = ∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p :=
              Finset.sum_congr rfl fun p hp =>
                (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hψ := rh_psi_error t (by linarith [ht.1])
    have hlog_bd := log_le_four_rpow_quarter ht_pos
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
    have hsq_bd : (Real.log t) ^ 2 ≤ 16 * Real.sqrt t := by
      calc (Real.log t) ^ 2 ≤ (4 * t ^ (1 / 4 : ℝ)) ^ 2 := by gcongr
        _ = 16 * (t ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 16 * t ^ ((1 / 4 : ℝ) * (2 : ℕ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        _ = 16 * Real.sqrt t := by rw [Real.sqrt_eq_rpow]; norm_num
    have herr_le : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ t := by
      have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity : 0 < 8 * Real.pi)]
      calc Real.sqrt t * (Real.log t) ^ 2
          ≤ Real.sqrt t * (16 * Real.sqrt t) := mul_le_mul_of_nonneg_left hsq_bd (Real.sqrt_nonneg _)
        _ = 16 * (Real.sqrt t * Real.sqrt t) := by ring
        _ = 16 * t := by rw [Real.mul_self_sqrt ht_pos.le]
        _ ≤ t * (8 * Real.pi) := by nlinarith only [ht_pos, hpi]
    rw [abs_le] at hψ ⊢
    constructor <;> linarith
  have hM := Conjectures.Goldbach.MertensAbelBridge (80 : ℝ) x (fun t => t) (by norm_num) hx
    continuousOn_id hθ_bd
  have hlog80_ge1 : (1 : ℝ) ≤ Real.log 80 := by
    have h1 := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ 80 by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h1
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := hlog80_ge1.trans (Real.log_le_log (by norm_num) hx)
  have hll80_nn : 0 ≤ Real.log (Real.log 80) := Real.log_nonneg hlog80_ge1
  have h_end1 : x / (x * Real.log x) ≤ 1 := by
    have hx0 : x ≠ 0 := by linarith
    have heq : x / (x * Real.log x) = 1 / Real.log x := by field_simp [hx0]
    rw [heq]; exact (div_le_one (by linarith)).mpr hlogx_ge1
  have h_end0 : (80 : ℝ) / (80 * Real.log 80) ≤ 1 := by
    have heq : (80 : ℝ) / (80 * Real.log 80) = 1 / Real.log 80 := by field_simp
    rw [heq]; exact (div_le_one (by linarith)).mpr hlog80_ge1
  have h_int_le : (∫ t in (80 : ℝ)..x, t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤
      2 * (Real.log (Real.log x) - Real.log (Real.log 80)) := by
    have hcont1 : ContinuousOn (fun t : ℝ => t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
        (Set.Icc (80 : ℝ) x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      have hden : t ^ 2 * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hlt)
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hcont2 : ContinuousOn (fun t : ℝ => 2 * (t⁻¹ / Real.log t)) (Set.Icc (80 : ℝ) x) := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
    have hle_int : (∫ t in (80 : ℝ)..x, t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) ≤
        ∫ t in (80 : ℝ)..x, 2 * (t⁻¹ / Real.log t) := by
      refine intervalIntegral.integral_mono_on hx
        (ContinuousOn.intervalIntegrable_of_Icc hx hcont1)
        (ContinuousOn.intervalIntegrable_of_Icc hx hcont2) fun t ht => ?_
      have htpos : 0 < t := by linarith [ht.1]
      have hlt1 : 1 ≤ Real.log t := hlog80_ge1.trans (Real.log_le_log (by norm_num) ht.1)
      have hltpos : 0 < Real.log t := by linarith
      have heq1 : t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
          (Real.log t + 1) / (t * (Real.log t) ^ 2) := by field_simp [htpos.ne', hltpos.ne']
      have heq2 : 2 * (t⁻¹ / Real.log t) =
          (2 * Real.log t) / (t * (Real.log t) ^ 2) := by field_simp [htpos.ne', hltpos.ne']
      rw [heq1, heq2]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hderiv : ∀ t ∈ Set.uIcc (80 : ℝ) x,
        HasDerivAt (fun y : ℝ => 2 * Real.log (Real.log y)) (2 * (t⁻¹ / Real.log t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht80 : 80 ≤ t := ht.1
      exact (Real.hasDerivAt_log_log (by linarith) (by linarith) (by linarith)).const_mul 2
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (ContinuousOn.intervalIntegrable_of_Icc hx hcont2)
    linarith
  have htail : (∑ p ∈ (Finset.Ioc ⌊(80 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      3 * Real.log (Real.log x) + 2 := by rw [abs_le] at hM; linarith
  have hhead : (∑ p ∈ (Finset.Icc 1 ⌊(80 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ 80 := by
    have hfl80 : ⌊(80 : ℝ)⌋₊ = 80 := by norm_num
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 ⌊(80 : ℝ)⌋₊).filter Nat.Prime, (1 : ℝ) :=
            Finset.sum_le_sum fun p hp => by
              have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
              exact (div_le_one (by linarith)).mpr hp1
      _ = (((Finset.Icc 1 ⌊(80 : ℝ)⌋₊).filter Nat.Prime).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 ⌊(80 : ℝ)⌋₊).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      _ = 80 := by rw [hfl80, Nat.card_Icc]; norm_num
  have hsplit : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      (Finset.Icc 1 ⌊(80 : ℝ)⌋₊).filter Nat.Prime ∪
        (Finset.Ioc ⌊(80 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    have hle : ⌊(80 : ℝ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono hx
    have h80 : ⌊(80 : ℝ)⌋₊ = 80 := by norm_num
    by_cases hp : Nat.Prime p
    · simp only [hp, and_true]; omega
    · simp only [hp, and_false, or_self]
  have hdisj : Disjoint ((Finset.Icc 1 ⌊(80 : ℝ)⌋₊).filter Nat.Prime)
      ((Finset.Ioc ⌊(80 : ℝ)⌋₊ ⌊x⌋₊).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hp1 hp2; omega
  rw [hsplit, Finset.sum_union hdisj]
  linarith

private lemma sN_le_three_log_log {N : ℕ} (hN : 1 ≤ N) (h80 : 80 ≤ 2 * Real.log (N : ℝ)) :
    sN N ≤ 3 * Real.log (Real.log (2 * Real.log (N : ℝ))) + 83 := by
  unfold sN
  let x : ℝ := 2 * Real.log (N : ℝ)
  let S := N.primeFactors.filter (fun p => 2 < p)
  let S1 := S.filter (fun p => p ≤ ⌊x⌋₊)
  let S2 := S.filter (fun p => ¬ p ≤ ⌊x⌋₊)
  rw [(Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ ⌊x⌋₊) (fun p => 1 / (p : ℝ))).symm]
  have hS1_sub : S1 ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
    intro p hp; simp only [S1, S, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.2⟩, Nat.prime_of_mem_primeFactors hp.1.1⟩
  have h1 : ∑ p ∈ S1, 1 / (p : ℝ) ≤ 3 * Real.log (Real.log x) + 82 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ => by positivity)).trans
      (sum_inv_primes_le h80)
  have hx_pos : 0 < x := by linarith
  have hS2_card : (S2.card : ℝ) ≤ (N.primeFactors.card : ℝ) := by
    have hsub : S2 ⊆ N.primeFactors := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ∑ p ∈ S2, 1 / (p : ℝ) ≤ 1 := by
    calc ∑ p ∈ S2, 1 / (p : ℝ)
        ≤ ∑ _p ∈ S2, 1 / x := Finset.sum_le_sum fun p hp => by
            simp only [S2, Finset.mem_filter, not_le] at hp
            exact one_div_le_one_div_of_le hx_pos
              ((Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hp.2))
      _ = (S2.card : ℝ) * (1 / x) := by simp
      _ ≤ (N.primeFactors.card : ℝ) * (1 / x) := mul_le_mul_of_nonneg_right hS2_card (by positivity)
      _ ≤ x * (1 / x) := mul_le_mul_of_nonneg_right (primeFactors_card_le_two_log hN) (by positivity)
      _ = 1 := by field_simp [hx_pos.ne']
  linarith

private lemma sN_eventually_le_mul_L2 {δ : ℝ} (hδ : 0 < δ) :
    ∃ U0 : ℝ, 4 ≤ U0 ∧ ∀ N : ℕ, 1 ≤ N → U0 ≤ Real.log (Real.log (N : ℝ)) →
      sN N ≤ δ * Real.log (Real.log (N : ℝ)) := by
  let U0 : ℝ := max 4 (max ((24 / δ) ^ 2) (166 / δ))
  refine ⟨U0, le_max_left _ _, fun N hN hL2 => ?_⟩
  set L : ℝ := Real.log (N : ℝ)
  set L2 : ℝ := Real.log L
  have hL2_ge4 : 4 ≤ L2 := (le_max_left _ _).trans hL2
  have hL_nn : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have hL_pos : 0 < L := by
    by_contra hle
    have h0 : L = 0 := le_antisymm (not_lt.mp hle) hL_nn
    have : L2 = 0 := by simp [L2, h0]
    linarith
  have hL_ge : Real.exp 4 ≤ L := by
    have := Real.exp_le_exp.mpr hL2_ge4
    rwa [Real.exp_log hL_pos] at this
  have hL_ge40 : 40 ≤ L := by
    have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := by gcongr
    rw [← Real.exp_nat_mul] at he4
    norm_num at he4
    linarith
  have hs := sN_le_three_log_log hN (by linarith)
  have hlog2L : Real.log (2 * L) ≤ 2 * L2 := by
    rw [Real.log_mul two_ne_zero hL_pos.ne']
    linarith [Real.log_two_lt_d9]
  have hll2L : Real.log (Real.log (2 * L)) ≤ 4 * Real.sqrt L2 := by
    calc Real.log (Real.log (2 * L))
        ≤ Real.log (2 * L2) := Real.log_le_log (Real.log_pos (by linarith)) hlog2L
      _ ≤ 2 * Real.sqrt (2 * L2) := log_le_two_sqrt (by linarith)
      _ ≤ 4 * Real.sqrt L2 := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
          have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith only [hsq2, Real.sqrt_nonneg L2]
  have hU1 : (24 / δ) ^ 2 ≤ L2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hL2
  have hU2 : 166 / δ ≤ L2 := ((le_max_right _ _).trans (le_max_right _ _)).trans hL2
  have hsqrt : 24 / δ ≤ Real.sqrt L2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 24 / δ)]
    exact Real.sqrt_le_sqrt hU1
  have hterm1 : 12 * Real.sqrt L2 ≤ (δ / 2) * L2 := by
    have h1 : (24 / δ) * Real.sqrt L2 ≤ L2 :=
      (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
    field_simp [hδ.ne'] at h2
    linarith
  have hterm2 : (83 : ℝ) ≤ (δ / 2) * L2 := by
    have h2 := mul_le_mul_of_nonneg_left hU2 hδ.le
    field_simp [hδ.ne'] at h2
    linarith
  linarith

private lemma cardFactors_eq_primeFactors_card_of_squarefree :
    ∀ n : ℕ, Squarefree n → ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hsq
    rcases eq_or_ne n 0 with rfl | hn0
    · exact absurd hsq not_squarefree_zero
    rcases eq_or_ne n 1 with rfl | hn1
    · simp
    let q := n.minFac
    have hq_prime : Nat.Prime q := Nat.minFac_prime hn1
    let m := n / q
    have hmq : m * q = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
      rw [hm0, zero_mul] at hmq; exact hn0 hmq.symm
    have hm_lt : m < n := by have := hq_prime.two_le; nlinarith only [hmq, hm_pos, this]
    have hsq_mq : Squarefree (m * q) := by rwa [hmq]
    rw [Nat.squarefree_mul_iff] at hsq_mq
    have hcf : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors m + 1 := by
      rw [← hmq, ArithmeticFunction.cardFactors_mul hm_pos.ne' hq_prime.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hq_prime]
    have hpf : n.primeFactors = insert q m.primeFactors := by
      rw [← hmq, Nat.primeFactors_mul hm_pos.ne' hq_prime.ne_zero, hq_prime.primeFactors]
      ext p; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
    have hq_not_mem : q ∉ m.primeFactors := by
      intro hmem
      have hq1 : q ∣ 1 := by
        have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hmem) (dvd_refl q)
        rwa [hsq_mq.1.gcd_eq_one] at this
      exact hq_prime.not_dvd_one hq1
    rw [hcf, hpf, Finset.card_insert_of_notMem hq_not_mem, ih m hm_lt hsq_mq.2.1]

private lemma maxPrimeFac_spec {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime (maxPrimeFac n) ∧ maxPrimeFac n ∣ n ∧
      (∀ p ∈ n.primeFactors, p ≤ maxPrimeFac n) ∧
      ePart n * maxPrimeFac n = n ∧ 1 ≤ ePart n := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hdef : maxPrimeFac n = n.primeFactors.max' hne := by simp [maxPrimeFac, hne]
  have hmem : maxPrimeFac n ∈ n.primeFactors := hdef ▸ Finset.max'_mem _ hne
  have hmul : ePart n * maxPrimeFac n = n := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hmem)
  have he1 : 1 ≤ ePart n := by
    by_contra h0; have : ePart n = 0 := by omega
    rw [this, zero_mul] at hmul; omega
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem,
    fun p hp => hdef ▸ Finset.le_max' _ p hp, hmul, he1⟩

private def statAll (j : ℕ) : Statistic where
  cstar e := if ArithmeticFunction.cardFactors e = j - 1 then 1 else 0
  hc_bound e := by split_ifs <;> norm_num
  qLo _ := 0
  qHi _ := 0
  qUpperUnbdd _ := True

private def statFlat (j : ℕ) : Statistic where
  cstar e := if Squarefree e ∧ ArithmeticFunction.cardFactors e = j - 1 then 1 else 0
  hc_bound e := by split_ifs <;> norm_num
  qLo e := (maxPrimeFac e : ℝ)
  qHi _ := 0
  qUpperUnbdd _ := True

private lemma evalStat_statAll {j n : ℕ} (hj : 1 ≤ j) :
    evalStat (statAll j) n = if ArithmeticFunction.cardFactors n = j then 1 else 0 := by
  unfold evalStat inQ statAll
  by_cases hn : 2 ≤ n
  · obtain ⟨hq_prime, _, _, hmul, he1⟩ := maxPrimeFac_spec hn
    have hq_pos : (0 : ℝ) < (maxPrimeFac n : ℝ) := by exact_mod_cast hq_prime.pos
    have hcf : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors (ePart n) + 1 := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.cardFactors_mul (by omega) hq_prime.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hq_prime]
    have hiff : ArithmeticFunction.cardFactors (ePart n) = j - 1 ↔
        ArithmeticFunction.cardFactors n = j := by omega
    simp only [hn, ite_true, hq_pos, true_or, and_self, hiff]
  · have hcf0 : ArithmeticFunction.cardFactors n = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have hne : ArithmeticFunction.cardFactors n ≠ j := by omega
    simp [hn, hne]

private lemma evalStat_statFlat {j n : ℕ} (hj : 1 ≤ j) :
    evalStat (statFlat j) n = if Squarefree n ∧ n.primeFactors.card = j then 1 else 0 := by
  unfold evalStat inQ statFlat
  by_cases hn : 2 ≤ n
  · obtain ⟨hq_prime, _, hmax, hmul, he1⟩ := maxPrimeFac_spec hn
    let e := ePart n
    let q := maxPrimeFac n
    have hcf : ArithmeticFunction.cardFactors n = ArithmeticFunction.cardFactors e + 1 := by
      conv_lhs => rw [← hmul]
      rw [ArithmeticFunction.cardFactors_mul (by omega) hq_prime.ne_zero,
        ArithmeticFunction.cardFactors_apply_prime hq_prime]
    have hlt_iff : (maxPrimeFac e : ℝ) < (q : ℝ) ↔ ¬ q ∣ e := by
      rw [Nat.cast_lt]
      constructor
      · intro hlt hdvd
        have hmem : q ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, by omega⟩
        have hne_e : e.primeFactors.Nonempty := ⟨q, hmem⟩
        have hle : q ≤ maxPrimeFac e := by
          simp only [maxPrimeFac, hne_e, dite_true]; exact Finset.le_max' _ q hmem
        omega
      · intro hndvd
        by_cases hne_e : e.primeFactors.Nonempty
        · have hmem : maxPrimeFac e ∈ e.primeFactors := by
            simp only [maxPrimeFac, hne_e, dite_true]; exact Finset.max'_mem _ hne_e
          have hp_e : maxPrimeFac e ∣ e := Nat.dvd_of_mem_primeFactors hmem
          have hp_n : maxPrimeFac e ∈ n.primeFactors := Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors hmem, hp_e.trans (hmul ▸ dvd_mul_right e q), by omega⟩
          have hle := hmax _ hp_n
          have hne_q : maxPrimeFac e ≠ q := fun heq => hndvd (heq ▸ hp_e)
          omega
        · have : maxPrimeFac e = 1 := by simp [maxPrimeFac, hne_e]
          have hq2 := hq_prime.two_le; omega
    have hsq_iff : Squarefree n ↔ Squarefree e ∧ ¬ q ∣ e := by
      conv_lhs => rw [← hmul]
      rw [Nat.squarefree_mul_iff]
      constructor
      · rintro ⟨hcop, hsq_e, _⟩
        refine ⟨hsq_e, fun hdvd => hq_prime.not_dvd_one ?_⟩
        have := Nat.dvd_gcd hdvd (dvd_refl q); rwa [hcop.gcd_eq_one] at this
      · rintro ⟨hsq_e, hndvd⟩
        exact ⟨(hq_prime.coprime_iff_not_dvd.mpr hndvd).symm, hsq_e, hq_prime.squarefree⟩
    simp only [hn, ite_true, true_or, and_true]
    by_cases h1 : (maxPrimeFac e : ℝ) < (q : ℝ)
    · simp only [e, q] at h1 ⊢
      simp only [h1, ite_true]
      have hndvd : ¬ q ∣ e := hlt_iff.mp h1
      by_cases hsq_e : Squarefree e
      · have hsq_n : Squarefree n := hsq_iff.mpr ⟨hsq_e, hndvd⟩
        have hcard_eq := cardFactors_eq_primeFactors_card_of_squarefree n hsq_n
        have hiff : (Squarefree e ∧ ArithmeticFunction.cardFactors e = j - 1) ↔
            (Squarefree n ∧ n.primeFactors.card = j) :=
          ⟨fun h => ⟨hsq_n, by omega⟩, fun h => ⟨hsq_e, by omega⟩⟩
        dsimp only [e] at hiff
        simp only [hiff]
      · have hnsq_n : ¬ Squarefree n := fun h => hsq_e (hsq_iff.mp h).1
        dsimp only [e] at hsq_e
        simp [hsq_e, hnsq_n]
    · simp only [e, q] at h1 ⊢
      simp only [h1, ite_false]
      have hdvd : q ∣ e := by by_contra hndvd; exact h1 (hlt_iff.mpr hndvd)
      have hnsq_n : ¬ Squarefree n := fun h => (hsq_iff.mp h).2 hdvd
      simp [hnsq_n]
  · have hpf0 : n.primeFactors.card = 0 := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp
    have hne : n.primeFactors.card ≠ j := by omega
    simp [hn, hne]

private lemma sum_primes_evalStat_statAll {j N : ℕ} (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.range N).filter Nat.Prime, evalStat (statAll j) (N - p)) = (piJ j N : ℝ) := by
  unfold piJ; simp_rw [evalStat_statAll hj]; rw [Finset.sum_boole, Finset.filter_filter]

private lemma sum_primes_evalStat_statFlat {j N : ℕ} (hj : 1 ≤ j) :
    (∑ p ∈ (Finset.range N).filter Nat.Prime, evalStat (statFlat j) (N - p)) = (piJb j N : ℝ) := by
  unfold piJb; simp_rw [evalStat_statFlat hj]; rw [Finset.sum_boole, Finset.filter_filter]

private lemma pR_spec (R : ℝ) :
    Nat.Prime (sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}) ∧
      R < ((sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)} : ℕ) : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨M, hM⟩ := exists_nat_gt R
    obtain ⟨p, hpM, hpp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨p, hpp, hM.trans_le (by exact_mod_cast (Nat.le_succ M).trans hpM)⟩
  exact Nat.sInf_mem hne

private def GbpartC (N : ℕ) (ξ : ℂ) (y : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
      (if 2 < p ∧ ¬ (p ∣ N) then
        1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * (p : ℂ))
      else if p = 2 then (if Even N then 1 else 1 / 2) else 1)

private def GpartC (N : ℕ) (ξ : ℂ) (y : ℕ) : ℂ :=
  ∏ p ∈ (Finset.range y).filter Nat.Prime,
    Complex.exp (ξ * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
      (if 2 < p ∧ ¬ (p ∣ N) then
        1 + ((p : ℂ) - 1) * ξ / (((p : ℂ) - 2) * ((p : ℂ) - ξ))
      else if p = 2 then (if Even N then 1 else 1 / (2 - ξ)) else 1)

private lemma ofReal_Gb_eq_GbpartC (N : ℕ) (α : ℝ) (y : ℕ) :
    ((Gb N α y : ℝ) : ℂ) = GbpartC N (α : ℂ) y := by
  unfold Gb Phib GbpartC
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
  congr 1; simp only [hp_pr, true_and]; split_ifs <;> push_cast <;> rfl

private lemma ofReal_G_eq_GpartC (N : ℕ) (α : ℝ) (y : ℕ) :
    ((G N α y : ℝ) : ℂ) = GpartC N (α : ℂ) y := by
  unfold G Phi GpartC
  push_cast
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
  congr 1; simp only [hp_pr, true_and]; split_ifs <;> push_cast <;> rfl

private lemma holo_real_lip {F G : ℂ → ℂ} {part : ℝ → ℕ → ℝ} {s R1 r K1 : ℝ}
    (hr : 0 < r)
    (hdiff : ∀ z ∈ Metric.closedBall (0 : ℂ) R1, DifferentiableAt ℂ F z)
    (hdc : ∀ z ∈ Metric.closedBall (0 : ℂ) R1, DiffContOnCl ℂ F (Metric.ball z r))
    (hsp : ∀ z ∈ Metric.closedBall (0 : ℂ) R1, ∀ w ∈ Metric.sphere z r, ‖F w‖ ≤ K1)
    (hbd0 : ∀ α ∈ Set.Icc 0 R1, ‖F (α : ℂ)‖ ≤ K1)
    (hlim : ∀ α ∈ Set.Icc 0 R1,
      Filter.Tendsto (fun y : ℕ => ((part α y : ℝ) : ℂ)) Filter.atTop (nhds (G (α : ℂ))))
    (hFeq : ∀ α ∈ Set.Icc 0 R1,
      F (α : ℂ) = Complex.exp ((α : ℂ) * (s : ℂ)) * G (α : ℂ) / Complex.Gamma (1 + (α : ℂ))) :
    ∃ A : ℝ → ℝ,
      (∀ α ∈ Set.Icc 0 R1, ∃ g : ℝ, Filter.Tendsto (part α) Filter.atTop (nhds g) ∧
        A α = Real.exp (s * α) * g / Real.Gamma (1 + α)) ∧
      (∀ α ∈ Set.Icc 0 R1, |A α| ≤ K1) ∧
      (∀ α₁ ∈ Set.Icc 0 R1, ∀ α₂ ∈ Set.Icc 0 R1, |A α₁ - A α₂| ≤ (K1 / r) * |α₁ - α₂|) := by
  have hderiv_bd : ∀ z ∈ Metric.closedBall (0 : ℂ) R1, ‖deriv F z‖ ≤ K1 / r := fun z hz =>
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hdc z hz) (hsp z hz)
  have hlip_C : ∀ z₁ ∈ Metric.closedBall (0 : ℂ) R1, ∀ z₂ ∈ Metric.closedBall (0 : ℂ) R1,
      ‖F z₂ - F z₁‖ ≤ (K1 / r) * ‖z₂ - z₁‖ := fun z₁ hz₁ z₂ hz₂ =>
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hderiv_bd (convex_closedBall 0 R1) hz₁ hz₂
  let A : ℝ → ℝ := fun α => (F (α : ℂ)).re
  have hreal : ∀ α ∈ Set.Icc 0 R1,
      ∃ g : ℝ, Filter.Tendsto (part α) Filter.atTop (nhds g) ∧
        F (α : ℂ) = ((Real.exp (s * α) * g / Real.Gamma (1 + α) : ℝ) : ℂ) := by
    intro α hα
    let g : ℝ := (G (α : ℂ)).re
    have hre : Filter.Tendsto (part α) Filter.atTop (nhds g) := by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        (Complex.continuous_re.tendsto _).comp (hlim α hα)
    have him : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds (G (α : ℂ)).im) := by
      simpa only [Function.comp_def, Complex.ofReal_im] using
        (Complex.continuous_im.tendsto _).comp (hlim α hα)
    have him0 : (G (α : ℂ)).im = 0 := tendsto_nhds_unique him tendsto_const_nhds
    have hGeq : G (α : ℂ) = (g : ℂ) := Complex.ext rfl (by simp [him0])
    refine ⟨g, hre, ?_⟩
    rw [hFeq α hα, hGeq]
    have hgam : Complex.Gamma (1 + (α : ℂ)) = ((Real.Gamma (1 + α) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) + (α : ℂ) = ((1 + α : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.Gamma_ofReal (1 + α)
    rw [hgam, show (α : ℂ) * (s : ℂ) = ((s * α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    push_cast; rfl
  refine ⟨A, ?_, ?_, ?_⟩
  · intro α hα
    obtain ⟨g, hlim_g, hF⟩ := hreal α hα
    exact ⟨g, hlim_g, by dsimp only [A]; rw [hF, Complex.ofReal_re]⟩
  · intro α hα
    obtain ⟨_, _, hF⟩ := hreal α hα
    have : |A α| = ‖F (α : ℂ)‖ := by
      dsimp only [A]; rw [hF, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
    rw [this]; exact hbd0 α hα
  · intro α₁ hα₁ α₂ hα₂
    obtain ⟨_, _, hF1⟩ := hreal α₁ hα₁
    obtain ⟨_, _, hF2⟩ := hreal α₂ hα₂
    have hm1 : (α₁ : ℂ) ∈ Metric.closedBall (0 : ℂ) R1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hα₁.1]; exact hα₁.2
    have hm2 : (α₂ : ℂ) ∈ Metric.closedBall (0 : ℂ) R1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hα₂.1]; exact hα₂.2
    have hsub : |A α₁ - A α₂| = ‖F (α₁ : ℂ) - F (α₂ : ℂ)‖ := by
      dsimp only [A]
      rw [hF1, hF2, Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hsub]
    calc ‖F (α₁ : ℂ) - F (α₂ : ℂ)‖ ≤ (K1 / r) * ‖(α₁ : ℂ) - (α₂ : ℂ)‖ := hlip_C _ hm2 _ hm1
      _ = (K1 / r) * |α₁ - α₂| := by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

private lemma sb_eq_sN (N : ℕ) [inst : DecidablePred (fun p : ℕ => 2 < p)] :
    (∑ p ∈ @Finset.filter ℕ (fun p => 2 < p) inst (Int.natAbs (N : ℤ)).primeFactors, 1 / (p : ℝ)) =
      sN N := by
  unfold sN
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p; simp

private lemma varpi_coe_eq (N : ℕ) [inst : Decidable (Even (N : ℤ))] :
    (@ite ℕ (Even (N : ℤ)) inst 0 1) = varpi N := by
  unfold varpi
  have hev : Even (N : ℤ) ↔ Even N := Int.even_natCast N
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hev.mp h1) h2
  · exact absurd (hev.mpr h2) h1
  · rfl

private lemma rfun_eq_rN (N d : ℕ)
    [inst1 : Decidable (Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ)))]
    [inst2 : DecidablePred (fun p : ℕ => 2 < p)] :
    (@ite ℝ (Nat.Coprime d (Int.natAbs (N : ℤ)) ∧ Even ((N : ℤ) * (d : ℤ))) inst1
      (∏ p ∈ @Finset.filter ℕ (fun p => 2 < p) inst2 d.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2))
      0) = rN N d := by
  unfold rN rhoFn
  have hnat : Int.natAbs (N : ℤ) = N := Int.natAbs_natCast N
  have hev : Even ((N : ℤ) * (d : ℤ)) ↔ Even (N * d) := by
    rw [← Int.natCast_mul, Int.even_natCast]
  split_ifs with h1 h2 h2
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p; simp
  · exfalso; rw [hnat, hev] at h1; exact h2 h1
  · exfalso; apply h1; rwa [hnat, hev]
  · rfl

private lemma sd_flat_term_eq {N j n : ℕ} (hj : 1 ≤ j) [inst : Decidable (Squarefree n)] :
    (if ArithmeticFunction.cardFactors n = j then (@ite ℝ (Squarefree n) inst 1 0) * rN N n else 0) =
      rN N n * evalStat (statFlat j) n := by
  rw [evalStat_statFlat hj]
  by_cases hsq : Squarefree n
  · rw [cardFactors_eq_primeFactors_card_of_squarefree n hsq]
    by_cases hc : n.primeFactors.card = j <;> simp [hsq, hc]
  · simp [hsq]

private lemma sd_gen_term_eq {N j n : ℕ} (hj : 1 ≤ j) :
    (if ArithmeticFunction.cardFactors n = j then rN N n else 0) =
      rN N n * evalStat (statAll j) n := by
  rw [evalStat_statAll hj]
  split_ifs <;> ring

private lemma tendsto_GbpartC_of_int {N : ℕ} {z Gz : ℂ}
    [inst1 : DecidablePred Nat.Prime]
    [inst2 : ∀ p, Decidable (Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)))]
    [inst3 : Decidable (Even (N : ℤ))]
    (h : Filter.Tendsto (fun y : ℕ =>
      ∏ p ∈ @Finset.filter ℕ Nat.Prime inst1 (Finset.range y),
        Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
          (@ite ℂ (Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) (inst2 p)
            (1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * (p : ℂ)))
            (if p = 2 then (@ite ℂ (Even (N : ℤ)) inst3 1 (1 / 2)) else 1)))
      Filter.atTop (nhds Gz)) :
    Filter.Tendsto (GbpartC N z) Filter.atTop (nhds Gz) := by
  refine h.congr fun y => ?_
  dsimp only [GbpartC]
  refine Finset.prod_congr (by ext p; simp) fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp_pr : Nat.Prime p := hp.2
  have hdvd_iff : ((p : ℤ) ∣ (N : ℤ)) ↔ (p ∣ N) := Int.ofNat_dvd
  have hev_iff : Even (N : ℤ) ↔ Even N := Int.even_natCast N
  congr 1; simp only [hp_pr, true_and, hdvd_iff, hev_iff]

private lemma tendsto_GpartC_of_int {N : ℕ} {z Gz : ℂ}
    [inst1 : DecidablePred Nat.Prime]
    [inst2 : ∀ p, Decidable (Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ)))]
    [inst3 : Decidable (Even (N : ℤ))]
    (h : Filter.Tendsto (fun y : ℕ =>
      ∏ p ∈ @Finset.filter ℕ Nat.Prime inst1 (Finset.range y),
        Complex.exp (z * (Real.log (1 - 1 / (p : ℝ)) : ℂ)) *
          (@ite ℂ (Nat.Prime p ∧ 2 < p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))) (inst2 p)
            (1 + ((p : ℂ) - 1) * z / (((p : ℂ) - 2) * ((p : ℂ) - z)))
            (if p = 2 then (@ite ℂ (Even (N : ℤ)) inst3 1 (1 / (2 - z))) else 1)))
      Filter.atTop (nhds Gz)) :
    Filter.Tendsto (GpartC N z) Filter.atTop (nhds Gz) := by
  refine h.congr fun y => ?_
  dsimp only [GpartC]
  refine Finset.prod_congr (by ext p; simp) fun p hp => ?_
  simp only [Finset.mem_filter] at hp
  have hp_pr : Nat.Prime p := hp.2
  have hdvd_iff : ((p : ℤ) ∣ (N : ℤ)) ↔ (p ∣ N) := Int.ofNat_dvd
  have hev_iff : Even (N : ℤ) ↔ Even N := Int.even_natCast N
  congr 1; simp only [hp_pr, true_and, hdvd_iff, hev_iff]

private lemma euler_lipschitz_and_bound (R : ℝ) (hR : 0 < R) :
    let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
    let Rp : ℝ := (R + (pR : ℝ)) / 2
    let R1g : ℝ := (R + Rp) / 2
    let R1f : ℝ := (R + (R + 1)) / 2
    ∃ K1 : ℝ, 1 ≤ K1 ∧ ∃ C_lip : ℝ, 0 < C_lip ∧
      (∀ N : ℕ, 1 ≤ N →
        ∃ A_f : ℝ → ℝ,
          (∀ α ∈ Set.Icc 0 R1f,
            ∃ G1 : ℝ, Filter.Tendsto (fun y : ℕ => Gb N α y) Filter.atTop (nhds G1) ∧
              A_f α = Real.exp (sN N * α) * G1 / Real.Gamma (1 + α)) ∧
          (∀ α ∈ Set.Icc 0 R1f, |A_f α| ≤ K1) ∧
          (∀ α₁ ∈ Set.Icc 0 R1f, ∀ α₂ ∈ Set.Icc 0 R1f, |A_f α₁ - A_f α₂| ≤ C_lip * |α₁ - α₂|)) ∧
      (∀ N : ℕ, 1 ≤ N → (∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → p ∣ N) →
        ∃ A_g : ℝ → ℝ,
          (∀ α ∈ Set.Icc 0 R1g,
            ∃ G2 : ℝ, Filter.Tendsto (fun y : ℕ => G N α y) Filter.atTop (nhds G2) ∧
              A_g α = Real.exp (sN N * α) * G2 / Real.Gamma (1 + α)) ∧
          (∀ α ∈ Set.Icc 0 R1g, |A_g α| ≤ K1) ∧
          (∀ α₁ ∈ Set.Icc 0 R1g, ∀ α₂ ∈ Set.Icc 0 R1g, |A_g α₁ - A_g α₂| ≤ C_lip * |α₁ - α₂|)) := by
  dsimp only
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
  let Rp : ℝ := (R + (pR : ℝ)) / 2
  let R1g : ℝ := (R + Rp) / 2
  let R1f : ℝ := (R + (R + 1)) / 2
  have hpR_gt : R < (pR : ℝ) := (pR_spec R).2
  let r_g : ℝ := (Rp - R1g) / 2
  have hrg_pos : 0 < r_g := by dsimp only [r_g, Rp, R1g]; linarith
  have hrf_pos : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨K1, hK1_ge1, hB_gen, hB_flat⟩ := Conjectures.Goldbach.KcOmegaEulerProductBounds R hR
  dsimp only at hB_gen hB_flat
  let C_lip : ℝ := max (K1 / r_g) (K1 / (1 / 4 : ℝ))
  have hC_lip_pos : 0 < C_lip := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K1, hK1_ge1, C_lip, hC_lip_pos, ?_, ?_⟩
  · intro N hN
    have hb : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hHolo := (Conjectures.Goldbach.KcOmegaEulerProductHolomorphic (N : ℤ) hb).2
    dsimp only at hHolo
    obtain ⟨GbC, hGb_lim, _, hF_diff, _⟩ := hHolo
    rw [sb_eq_sN N] at hF_diff
    let F : ℂ → ℂ := fun ξ => Complex.exp (ξ * (sN N : ℂ)) * GbC ξ / Complex.Gamma (1 + ξ)
    have hGb_lim_can : ∀ z : ℂ, Filter.Tendsto (GbpartC N z) Filter.atTop (nhds (GbC z)) :=
      fun z => tendsto_GbpartC_of_int (hGb_lim z)
    have hF_bd : ∀ z : ℂ, ‖z‖ ≤ R + 1 → ‖F z‖ ≤ K1 := by
      intro z hz
      obtain ⟨Gz, hGz_lim, hGz_bd⟩ := (hB_flat (N : ℤ) hb).1 z hz
      rw [sb_eq_sN N] at hGz_bd
      have hEq : GbC z = Gz := tendsto_nhds_unique (hGb_lim_can z) (tendsto_GbpartC_of_int hGz_lim)
      dsimp only [F]; rw [hEq]; exact hGz_bd
    obtain ⟨A_f, h1, h2, h3⟩ := holo_real_lip (F := F) (G := GbC) (part := Gb N) (s := sN N)
      (R1 := R1f) (r := 1 / 4) (K1 := K1) hrf_pos (fun z _ => hF_diff z)
      (fun z _ => hF_diff.differentiableOn.diffContOnCl)
      (fun z hz w hw => by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        exact hF_bd w (by
          calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ 1 / 4 + R1f := by linarith
            _ ≤ R + 1 := by dsimp only [R1f]; linarith))
      (fun α hα => hF_bd (α : ℂ) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
        dsimp only [R1f] at hα; linarith [hα.2]))
      (fun α _ => (hGb_lim_can (α : ℂ)).congr fun y => (ofReal_Gb_eq_GbpartC N α y).symm)
      (fun α _ => rfl)
    exact ⟨A_f, h1, h2, fun α₁ hα₁ α₂ hα₂ =>
      (h3 α₁ hα₁ α₂ hα₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩
  · intro N hN hdivN
    have hb : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hdivb : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ (N : ℤ) := fun p hp hpR =>
      Int.ofNat_dvd.mpr (hdivN p hp hpR)
    let Pb : ℕ := sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))}
    have hPb_geR : (pR : ℝ) ≤ (Pb : ℝ) := by
      have hne_Pb : {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ (N : ℤ))}.Nonempty := by
        obtain ⟨q, hqN, hqp⟩ := Nat.exists_infinite_primes (N + 1)
        refine ⟨q, hqp, ?_⟩
        rw [Int.ofNat_dvd]; intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
      have hmem_Pb : Nat.Prime Pb ∧ ¬ ((Pb : ℤ) ∣ (N : ℤ)) := Nat.sInf_mem hne_Pb
      have hPb_gt : R < (Pb : ℝ) := by
        by_contra hle; exact hmem_Pb.2 (hdivb Pb hmem_Pb.1 (not_lt.mp hle))
      have hle_nat : pR ≤ Pb :=
        Nat.sInf_le (s := {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}) ⟨hmem_Pb.1, hPb_gt⟩
      exact_mod_cast hle_nat
    have hHolo := (Conjectures.Goldbach.KcOmegaEulerProductHolomorphic (N : ℤ) hb).1
    dsimp only at hHolo
    obtain ⟨GC, hG_lim, _, hF_diff, _⟩ := hHolo
    rw [sb_eq_sN N] at hF_diff
    let F : ℂ → ℂ := fun ξ => Complex.exp (ξ * (sN N : ℂ)) * GC ξ / Complex.Gamma (1 + ξ)
    have hG_lim_can : ∀ z : ℂ, ‖z‖ < (Pb : ℝ) →
        Filter.Tendsto (GpartC N z) Filter.atTop (nhds (GC z)) :=
      fun z hz => tendsto_GpartC_of_int (hG_lim z hz)
    have hF_bd : ∀ z : ℂ, ‖z‖ ≤ Rp → ‖F z‖ ≤ K1 := by
      intro z hz
      have hz_lt : ‖z‖ < (Pb : ℝ) := by
        have : Rp < (pR : ℝ) := by dsimp only [Rp]; linarith
        linarith
      obtain ⟨Gz, hGz_lim, hGz_bd⟩ := (hB_gen (N : ℤ) hb hdivb).1 z hz
      rw [sb_eq_sN N] at hGz_bd
      have hEq : GC z = Gz := tendsto_nhds_unique (hG_lim_can z hz_lt) (tendsto_GpartC_of_int hGz_lim)
      dsimp only [F]; rw [hEq]; exact hGz_bd
    have hball_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) R1g,
        Metric.closedBall z r_g ⊆ {ξ : ℂ | ‖ξ‖ < (Pb : ℝ)} := by
      intro z hz w hw
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      change ‖w‖ < (Pb : ℝ)
      have hw_le : ‖w‖ ≤ R1g + r_g :=
        (show ‖w‖ = ‖(w - z) + z‖ by ring_nf).trans_le ((norm_add_le _ _).trans (by linarith))
      have hlt : R1g + r_g < (pR : ℝ) := by dsimp only [r_g, R1g, Rp]; linarith
      linarith
    have hopen : IsOpen {ξ : ℂ | ‖ξ‖ < (Pb : ℝ)} := by
      have : {ξ : ℂ | ‖ξ‖ < (Pb : ℝ)} = Metric.ball (0 : ℂ) (Pb : ℝ) := by
        ext ξ; simp [Metric.mem_ball, dist_zero_right]
      rw [this]; exact Metric.isOpen_ball
    obtain ⟨A_g, h1, h2, h3⟩ := holo_real_lip (F := F) (G := GC) (part := G N) (s := sN N)
      (R1 := R1g) (r := r_g) (K1 := K1) hrg_pos
      (fun z hz => hF_diff.differentiableAt (hopen.mem_nhds
        (hball_sub z hz (Metric.mem_closedBall_self hrg_pos.le))))
      (fun z hz =>
        let hd := hF_diff.mono (hball_sub z hz)
        ⟨hd.mono Metric.ball_subset_closedBall, hd.continuousOn.mono Metric.closure_ball_subset_closedBall⟩)
      (fun z hz w hw => by
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        rw [Metric.mem_sphere, dist_eq_norm] at hw
        exact hF_bd w (by
          calc ‖w‖ = ‖(w - z) + z‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ r_g + R1g := by linarith
            _ ≤ Rp := by dsimp only [r_g, R1g, Rp]; linarith))
      (fun α hα => hF_bd (α : ℂ) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
        have : R1g ≤ Rp := by dsimp only [R1g, Rp]; linarith
        linarith [hα.2]))
      (fun α hα => (hG_lim_can (α : ℂ) (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hα.1]
        have : R1g < (pR : ℝ) := by dsimp only [R1g, Rp]; linarith
        linarith [hα.2])).congr fun y => (ofReal_G_eq_GpartC N α y).symm)
      (fun α _ => rfl)
    exact ⟨A_g, h1, h2, fun α₁ hα₁ α₂ hα₂ =>
      (h3 α₁ hα₁ α₂ hα₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))⟩

private lemma T_lower_bound {R m L : ℝ} {r' : ℕ}
    (hR : 0 < R) (hL1 : 1 ≤ L)
    (hr_m : (r' : ℝ) ≤ (R + 1) * m) (hr_L2 : (r' : ℝ) ≤ R * Real.log L) :
    L ^ (-(R * Real.log (R + 1) + 2)) ≤ m ^ r' / (Nat.factorial r' : ℝ) := by
  have hLpos : 0 < L := by linarith
  have hlogR1 : 0 < Real.log (R + 1) := Real.log_pos (by linarith)
  have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := by exact_mod_cast Nat.factorial_pos r'
  have hfac_le : (Nat.factorial r' : ℝ) ≤ (R + 1) ^ r' * m ^ r' :=
    (factorial_le_pow r').trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg r') hr_m r').trans_eq (mul_pow _ _ _))
  have hstep1 : ((R + 1) ^ r')⁻¹ ≤ m ^ r' / (Nat.factorial r' : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hfac_pos, one_mul, mul_comm]
    exact hfac_le
  have hpow_le : (R + 1) ^ r' ≤ L ^ (R * Real.log (R + 1) + 2) := by
    calc (R + 1) ^ r'
        = Real.exp ((r' : ℝ) * Real.log (R + 1)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]; ring_nf
      _ ≤ Real.exp (R * Real.log L * Real.log (R + 1)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr_L2 hlogR1.le)
      _ = L ^ (R * Real.log (R + 1)) := by rw [Real.rpow_def_of_pos hLpos]; congr 1; ring
      _ ≤ L ^ (R * Real.log (R + 1) + 2) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  calc L ^ (-(R * Real.log (R + 1) + 2))
      = (L ^ (R * Real.log (R + 1) + 2))⁻¹ := Real.rpow_neg hLpos.le _
    _ ≤ ((R + 1) ^ r')⁻¹ := inv_anti₀ (by positivity) hpow_le
    _ ≤ m ^ r' / (Nat.factorial r' : ℝ) := hstep1

private lemma model_sum_main_diff
    {N N1 r' : ℕ} {κ R1 K1 C_lip : ℝ} {A : ℝ → ℝ}
    (hκ : 2 < κ) (hR1 : 0 < R1) (hK1 : 1 ≤ K1) (hClip : 0 < C_lip)
    (hN2 : 4 ≤ N) (hN1_ge2 : 2 ≤ N1) (hN1_le : N1 ≤ N / 4)
    (hN1_upper : (N1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (κ + 5))
    (hL_ge40 : 40 ≤ Real.log (N : ℝ))
    (hL2_ge4 : 4 ≤ Real.log (Real.log (N : ℝ)))
    (hL2_cube : (Real.log (Real.log (N : ℝ))) ^ 3 ≤ Real.log (N : ℝ))
    (hlogN2 : Real.log (N : ℝ) - (κ + 6) * Real.log (Real.log (N : ℝ)) ≤ Real.log ((N - N1 : ℕ) : ℝ) ∧
      Real.log (N : ℝ) / 2 ≤ Real.log ((N - N1 : ℕ) : ℝ) ∧
      Real.log ((N - N1 : ℕ) : ℝ) ≤ Real.log (N : ℝ))
    (hm_lo : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log (N : ℝ)) - sN N)
    (hm2_lo : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N)
    (hr_R1_m2 : (r' : ℝ) ≤ R1 * (Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N))
    (hr_R1_m : (r' : ℝ) ≤ R1 * (Real.log (Real.log (N : ℝ)) - sN N))
    (hA_bd : ∀ α ∈ Set.Icc 0 R1, |A α| ≤ K1)
    (hA_lip : ∀ α₁ ∈ Set.Icc 0 R1, ∀ α₂ ∈ Set.Icc 0 R1, |A α₁ - A α₂| ≤ C_lip * |α₁ - α₂|) :
    let L := Real.log (N : ℝ)
    let L2 := Real.log L
    let m := L2 - sN N
    let T := m ^ r' / (Nat.factorial r' : ℝ)
    let ξ := (r' : ℝ) / m
    let m2 := Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N
    let main2 := ((N - N1 : ℕ) : ℝ) / Real.log ((N - N1 : ℕ) : ℝ) * m2 ^ r' / (Nat.factorial r' : ℝ)
    let Q := (N : ℝ) / L * T
    let B_main := (2 * (κ + 7) + 2 * (κ + 6) * R1) * K1 + 4 * C_lip * R1 * (κ + 6)
    |main2 * A ((r' : ℝ) / m2) - Q * A ξ| ≤ B_main * Q / L2 ^ 2 := by
  dsimp only
  set L : ℝ := Real.log (N : ℝ)
  set L2 : ℝ := Real.log L
  set m : ℝ := L2 - sN N
  set T : ℝ := m ^ r' / (Nat.factorial r' : ℝ)
  set ξ : ℝ := (r' : ℝ) / m
  set N2 : ℕ := N - N1
  set m2 : ℝ := Real.log (Real.log (N2 : ℝ)) - sN N
  set T2 : ℝ := m2 ^ r' / (Nat.factorial r' : ℝ)
  set α2 : ℝ := (r' : ℝ) / m2
  set main2 : ℝ := (N2 : ℝ) / Real.log (N2 : ℝ) * m2 ^ r' / (Nat.factorial r' : ℝ)
  set Q : ℝ := (N : ℝ) / L * T
  set B_main : ℝ := (2 * (κ + 7) + 2 * (κ + 6) * R1) * K1 + 4 * C_lip * R1 * (κ + 6)
  have hL_pos : 0 < L := by linarith only [hL_ge40]
  have hL2_pos : 0 < L2 := by linarith only [hL2_ge4]
  have hm_pos : 0 < m := by linarith only [hL2_ge4, hm_lo]
  have hm2_pos : 0 < m2 := by linarith only [hL2_ge4, hm2_lo]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
  have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := by exact_mod_cast Nat.factorial_pos r'
  have hT_pos : 0 < T := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hlog2_pos : 0 < Real.log (N2 : ℝ) := by linarith only [hlogN2.2.1, hL_pos]
  have hm2_le_m : m2 ≤ m := by
    dsimp only [m2, m]; linarith only [Real.log_le_log hlog2_pos hlogN2.2.2]
  have hT2_le_T : T2 ≤ T :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hm2_pos.le hm2_le_m r') hfac_pos.le
  have hα2_mem : α2 ∈ Set.Icc 0 R1 := ⟨by positivity, (div_le_iff₀ hm2_pos).mpr hr_R1_m2⟩
  have hξ_mem : ξ ∈ Set.Icc 0 R1 := ⟨by positivity, (div_le_iff₀ hm_pos).mpr hr_R1_m⟩
  have hL2_div_L : L2 / L ≤ 1 / L2 ^ 2 := by
    rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith only [hL2_cube]
  have hinvL_le : 1 / L ≤ 1 / L2 ^ 2 :=
    (div_le_div_of_nonneg_right (by linarith only [hL2_ge4]) hL_pos.le).trans hL2_div_L
  have hB_m2 : m - m2 ≤ 2 * (κ + 6) * L2 / L := by
    have heq : m - m2 = Real.log (L / Real.log (N2 : ℝ)) := by
      dsimp only [m, m2, L2]; rw [Real.log_div hL_pos.ne' hlog2_pos.ne']; ring
    rw [heq]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hL_pos hlog2_pos)
    have h2 : L / Real.log (N2 : ℝ) - 1 = (L - Real.log (N2 : ℝ)) / Real.log (N2 : ℝ) := by
      field_simp [hlog2_pos.ne']
    rw [h2] at h1
    calc Real.log (L / Real.log (N2 : ℝ))
        ≤ (L - Real.log (N2 : ℝ)) / Real.log (N2 : ℝ) := h1
      _ ≤ ((κ + 6) * L2) / (L / 2) :=
          div_le_div₀ (by positivity) (by linarith only [hlogN2.1]) (by linarith only [hL_pos]) hlogN2.2.1
      _ = 2 * (κ + 6) * L2 / L := by ring
  have hrat1 : |(N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L| ≤ (2 * (κ + 7) * L2 / L) * ((N : ℝ) / L) := by
    have hN2_sub : (N2 : ℝ) = (N : ℝ) - (N1 : ℝ) := Nat.cast_sub (by omega)
    have hnum_eq : (N2 : ℝ) * L - (N : ℝ) * Real.log (N2 : ℝ) =
        (-(N1 : ℝ)) * L + (N : ℝ) * (L - Real.log (N2 : ℝ)) := by
      have hmulN2 : (N2 : ℝ) * L = ((N : ℝ) - (N1 : ℝ)) * L := by rw [hN2_sub]
      linarith only [hmulN2]
    have hid : (N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L =
        ((-(N1 : ℝ)) * L + (N : ℝ) * (L - Real.log (N2 : ℝ))) / (L * Real.log (N2 : ℝ)) := by
      rw [← hnum_eq]; field_simp [hlog2_pos.ne', hL_pos.ne']
    rw [hid, abs_div, abs_of_pos (mul_pos hL_pos hlog2_pos)]
    have hnum : |(-(N1 : ℝ)) * L + (N : ℝ) * (L - Real.log (N2 : ℝ))| ≤
        (N1 : ℝ) * L + (N : ℝ) * ((κ + 6) * L2) := by
      calc _ ≤ |(-(N1 : ℝ)) * L| + |(N : ℝ) * (L - Real.log (N2 : ℝ))| := abs_add_le _ _
        _ = (N1 : ℝ) * L + (N : ℝ) * (L - Real.log (N2 : ℝ)) := by
            rw [abs_mul, abs_neg, abs_of_pos hN1_pos, abs_of_pos hL_pos,
              abs_mul, abs_of_pos hN_pos, abs_of_nonneg (by linarith only [hlogN2.2.2])]
        _ ≤ _ := by gcongr; linarith only [hlogN2.1]
    have hN1L_le : (N1 : ℝ) * L ≤ (N : ℝ) * L2 := by
      have hLκ5 : L ≤ L ^ (κ + 5) := by
        conv_lhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge40]) (by linarith only [hκ])
      calc (N1 : ℝ) * L ≤ ((N : ℝ) / L ^ (κ + 5)) * L := mul_le_mul_of_nonneg_right hN1_upper hL_pos.le
        _ ≤ ((N : ℝ) / L) * L := by gcongr
        _ = (N : ℝ) := by field_simp [hL_pos.ne']
        _ ≤ (N : ℝ) * L2 := by nlinarith only [hN_pos, hL2_ge4]
    calc _ ≤ ((N1 : ℝ) * L + (N : ℝ) * ((κ + 6) * L2)) / (L * (L / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity)
              (mul_le_mul_of_nonneg_left hlogN2.2.1 hL_pos.le)
      _ ≤ ((N : ℝ) * L2 + (N : ℝ) * ((κ + 6) * L2)) / (L * (L / 2)) := by gcongr
      _ = (2 * (κ + 7) * L2 / L) * ((N : ℝ) / L) := by ring
  have hrat2 : |T2 - T| ≤ (2 * (κ + 6) * R1 * L2 / L) * T := by
    rw [abs_of_nonpos (by linarith only [hT2_le_T]), neg_sub]
    set δ : ℝ := (m - m2) / m
    have hδ0 : 0 ≤ δ := div_nonneg (by linarith only [hm2_le_m]) hm_pos.le
    have hδ1 : δ ≤ 1 := (div_le_one hm_pos).mpr (by linarith only [hm2_pos])
    have hrat_eq : m2 / m = 1 - δ := by dsimp only [δ]; field_simp [hm_pos.ne']; ring
    have hbern := bern_sub_le_pow hδ0 hδ1 r'
    rw [← hrat_eq] at hbern
    have hT2_eq : T2 = T * (m2 / m) ^ r' := by
      dsimp only [T2, T]; rw [div_pow]; field_simp [hm_pos.ne', hfac_pos.ne']
    rw [hT2_eq]
    calc T - T * (m2 / m) ^ r' = T * (1 - (m2 / m) ^ r') := by ring
      _ ≤ T * ((r' : ℝ) * δ) := mul_le_mul_of_nonneg_left (by linarith only [hbern]) hT_pos.le
      _ = T * (ξ * (m - m2)) := by dsimp only [δ, ξ]; ring
      _ ≤ T * (R1 * (2 * (κ + 6) * L2 / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hξ_mem.2 hB_m2 (by linarith only [hm2_le_m]) hR1.le) hT_pos.le
      _ = (2 * (κ + 6) * R1 * L2 / L) * T := by ring
  have hrat3 : |A α2 - A ξ| ≤ 4 * C_lip * R1 * (κ + 6) / L := by
    have hdiff_eq : α2 - ξ = ξ * (m - m2) / m2 := by
      dsimp only [α2, ξ]; field_simp [hm_pos.ne', hm2_pos.ne']
    have hdiff_nn : 0 ≤ α2 - ξ := by
      rw [hdiff_eq]; exact div_nonneg (mul_nonneg hξ_mem.1 (by linarith only [hm2_le_m])) hm2_pos.le
    have hdiff_le : |α2 - ξ| ≤ 4 * R1 * (κ + 6) / L := by
      rw [abs_of_nonneg hdiff_nn, hdiff_eq]
      calc ξ * (m - m2) / m2
          ≤ (R1 * (2 * (κ + 6) * L2 / L)) / (L2 / 2) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hξ_mem.2 hB_m2 (by linarith only [hm2_le_m]) hR1.le) (by linarith only [hL2_pos]) hm2_lo
        _ = 4 * R1 * (κ + 6) / L := by field_simp [hL2_pos.ne', hL_pos.ne']; ring
    exact (hA_lip α2 hα2_mem ξ hξ_mem).trans
      ((mul_le_mul_of_nonneg_left hdiff_le hClip.le).trans_eq (by ring))
  have hteles : main2 * A α2 - Q * A ξ =
      ((N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L) * T2 * A α2 +
      ((N : ℝ) / L) * (T2 - T) * A α2 + Q * (A α2 - A ξ) := by dsimp only [main2, T2, Q]; ring
  rw [hteles]
  have h1 : |((N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L) * T2 * A α2| ≤
      (2 * (κ + 7) * K1) * Q / L2 ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hT2_nn]
    calc _ ≤ ((2 * (κ + 7) * L2 / L) * ((N : ℝ) / L)) * T * K1 := by gcongr; exact hA_bd α2 hα2_mem
      _ = (2 * (κ + 7) * K1) * Q * (L2 / L) := by dsimp only [Q]; ring
      _ ≤ (2 * (κ + 7) * K1) * Q * (1 / L2 ^ 2) := by gcongr
      _ = _ := by ring
  have h2 : |((N : ℝ) / L) * (T2 - T) * A α2| ≤ (2 * (κ + 6) * R1 * K1) * Q / L2 ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hN_pos hL_pos)]
    calc _ ≤ ((N : ℝ) / L) * ((2 * (κ + 6) * R1 * L2 / L) * T) * K1 := by gcongr; exact hA_bd α2 hα2_mem
      _ = (2 * (κ + 6) * R1 * K1) * Q * (L2 / L) := by dsimp only [Q]; ring
      _ ≤ (2 * (κ + 6) * R1 * K1) * Q * (1 / L2 ^ 2) := by gcongr
      _ = _ := by ring
  have h3 : |Q * (A α2 - A ξ)| ≤ (4 * C_lip * R1 * (κ + 6)) * Q / L2 ^ 2 := by
    rw [abs_mul, abs_of_pos hQ_pos]
    calc _ ≤ Q * (4 * C_lip * R1 * (κ + 6) / L) := by gcongr
      _ = (4 * C_lip * R1 * (κ + 6)) * Q * (1 / L) := by ring
      _ ≤ (4 * C_lip * R1 * (κ + 6)) * Q * (1 / L2 ^ 2) := by gcongr
      _ = _ := by ring
  have ha := abs_add_le
    (((N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L) * T2 * A α2 + ((N : ℝ) / L) * (T2 - T) * A α2)
    (Q * (A α2 - A ξ))
  have hb := abs_add_le
    (((N2 : ℝ) / Real.log (N2 : ℝ) - (N : ℝ) / L) * T2 * A α2)
    (((N : ℝ) / L) * (T2 - T) * A α2)
  have hsum_eq : (2 * (κ + 7) * K1) * Q / L2 ^ 2 + (2 * (κ + 6) * R1 * K1) * Q / L2 ^ 2 +
      (4 * C_lip * R1 * (κ + 6)) * Q / L2 ^ 2 = B_main * Q / L2 ^ 2 := by dsimp only [B_main]; ring
  linarith only [ha, hb, h1, h2, h3, hsum_eq]

private lemma model_sum_eval
    {N N1 r' : ℕ} {R κ R1 K1 C_lip C_sd : ℝ}
    {ind : ℕ → ℝ} {A : ℝ → ℝ}
    (hR : 0 < R) (hκ : 2 < κ) (hR1 : 0 < R1) (hK1 : 1 ≤ K1) (hClip : 0 < C_lip) (hCsd : 0 < C_sd)
    (hN2 : 4 ≤ N) (hN1_ge2 : 2 ≤ N1) (hN1_le : N1 ≤ N / 4)
    (hN1_upper : (N1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (κ + 5))
    (hN1_lower : (N : ℝ) / (2 * (Real.log (N : ℝ)) ^ (κ + 5)) ≤ (N1 : ℝ))
    (hL_ge40 : 40 ≤ Real.log (N : ℝ))
    (hL2_ge4 : 4 ≤ Real.log (Real.log (N : ℝ)))
    (hL2_cube : (Real.log (Real.log (N : ℝ))) ^ 3 ≤ Real.log (N : ℝ))
    (hlog_gap : (κ + 6) * Real.log (Real.log (N : ℝ)) ≤ Real.log (N : ℝ) / 2)
    (hm_lo : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log (N : ℝ)) - sN N)
    (hm1_lo : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log (N1 : ℝ)) - sN N)
    (hm2_lo : Real.log (Real.log (N : ℝ)) / 2 ≤ Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N)
    (hr_R1_m1 : (r' : ℝ) ≤ R1 * (Real.log (Real.log (N1 : ℝ)) - sN N))
    (hr_R1_m2 : (r' : ℝ) ≤ R1 * (Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N))
    (hr_R1_m : (r' : ℝ) ≤ R1 * (Real.log (Real.log (N : ℝ)) - sN N))
    (hr_L2 : (r' : ℝ) ≤ R * Real.log (Real.log (N : ℝ)))
    (hT_lo : (Real.log (N : ℝ)) ^ (-κ) ≤
      (Real.log (Real.log (N : ℝ)) - sN N) ^ r' / (Nat.factorial r' : ℝ))
    (hind : ∀ n, 0 ≤ ind n ∧ ind n ≤ 1)
    (hA_bd : ∀ α ∈ Set.Icc 0 R1, |A α| ≤ K1)
    (hA_lip : ∀ α₁ ∈ Set.Icc 0 R1, ∀ α₂ ∈ Set.Icc 0 R1, |A α₁ - A α₂| ≤ C_lip * |α₁ - α₂|)
    (hSD1 :
      let m1 := Real.log (Real.log (N1 : ℝ)) - sN N
      let main1 := (N1 : ℝ) / Real.log (N1 : ℝ) * m1 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 N1, rN N n * ind n) - main1 * A ((r' : ℝ) / m1)| ≤
        C_sd * main1 * ((r' : ℝ) + 1) / m1 ^ 2)
    (hSD2 :
      let m2 := Real.log (Real.log ((N - N1 : ℕ) : ℝ)) - sN N
      let main2 := ((N - N1 : ℕ) : ℝ) / Real.log ((N - N1 : ℕ) : ℝ) * m2 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 (N - N1), rN N n * ind n) - main2 * A ((r' : ℝ) / m2)| ≤
        C_sd * main2 * ((r' : ℝ) + 1) / m2 ^ 2) :
    let L := Real.log (N : ℝ)
    let L2 := Real.log L
    let m := L2 - sN N
    let T := m ^ r' / (Nat.factorial r' : ℝ)
    let ξ := (r' : ℝ) / m
    let C_mod : ℝ :=
      12 + 4 * (κ + 7) * (K1 + 4 * C_sd * (R + 1)) +
      (2 * (κ + 7) + 2 * (κ + 6) * R1) * K1 +
      4 * C_lip * R1 * (κ + 6) + 8 * C_sd
    |(∑ n ∈ Finset.Icc 2 (N - 2), rN N n * ind n / Real.log ((N - n : ℕ) : ℝ)) -
        ((N : ℝ) / L ^ 2 * T) * A ξ| ≤
      C_mod * ((N : ℝ) / L ^ 2 * T) * ((r' : ℝ) + 1) / L2 ^ 2 := by
  dsimp only
  set L : ℝ := Real.log (N : ℝ)
  set L2 : ℝ := Real.log L
  set m : ℝ := L2 - sN N
  set T : ℝ := m ^ r' / (Nat.factorial r' : ℝ)
  set ξ : ℝ := (r' : ℝ) / m
  set N2 : ℕ := N - N1
  set m1 : ℝ := Real.log (Real.log (N1 : ℝ)) - sN N
  set m2 : ℝ := Real.log (Real.log (N2 : ℝ)) - sN N
  set T1 : ℝ := m1 ^ r' / (Nat.factorial r' : ℝ)
  set T2 : ℝ := m2 ^ r' / (Nat.factorial r' : ℝ)
  set α1 : ℝ := (r' : ℝ) / m1
  set α2 : ℝ := (r' : ℝ) / m2
  set main1 : ℝ := (N1 : ℝ) / Real.log (N1 : ℝ) * m1 ^ r' / (Nat.factorial r' : ℝ)
  set main2 : ℝ := (N2 : ℝ) / Real.log (N2 : ℝ) * m2 ^ r' / (Nat.factorial r' : ℝ)
  have hmain1_eq : main1 = (N1 : ℝ) / Real.log (N1 : ℝ) * T1 := by dsimp only [main1, T1]; ring
  have hmain2_eq : main2 = (N2 : ℝ) / Real.log (N2 : ℝ) * T2 := by dsimp only [main2, T2]; ring
  set P : ℝ := (N : ℝ) / L ^ 2 * T
  set Q : ℝ := (N : ℝ) / L * T
  set K_ub : ℝ := K1 + 4 * C_sd * (R + 1)
  have hL_pos : 0 < L := by linarith only [hL_ge40]
  have hL2_pos : 0 < L2 := by linarith only [hL2_ge4]
  have hm_pos : 0 < m := by linarith only [hL2_ge4, hm_lo]
  have hm1_pos : 0 < m1 := by linarith only [hL2_ge4, hm1_lo]
  have hm2_pos : 0 < m2 := by linarith only [hL2_ge4, hm2_lo]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1_lt_N2 : N1 < N2 := by omega
  have hN2_le : N2 ≤ N - 2 := by omega
  have hN1_le_N : (N1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N1 ≤ N)
  have hN2_le_N : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N2 ≤ N)
  have hN1_le_N2 : (N1 : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast hN1_lt_N2.le
  have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
  have hN2_pos : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast (by omega : 0 < N2)
  have hfac_pos : (0 : ℝ) < (Nat.factorial r' : ℝ) := by exact_mod_cast Nat.factorial_pos r'
  have hT_pos : 0 < T := by positivity
  have hT1_nn : 0 ≤ T1 := by positivity
  have hT2_nn : 0 ≤ T2 := by positivity
  have hP_pos : 0 < P := by positivity
  have hQ_pos : 0 < Q := by positivity
  have hKub_pos : 0 < K_ub := by positivity
  have hlog_ge_half : ∀ t : ℝ, (N1 : ℝ) ≤ t → t ≤ (N : ℝ) →
      L - (κ + 6) * L2 ≤ Real.log t ∧ L / 2 ≤ Real.log t ∧ Real.log t ≤ L := by
    intro t ht1 htN
    have ht_pos : 0 < t := hN1_pos.trans_le ht1
    have h1 := Real.log_le_log (by positivity) (hN1_lower.trans ht1)
    rw [Real.log_div hN_pos.ne' (by positivity), Real.log_mul two_ne_zero (by positivity),
      Real.log_rpow hL_pos] at h1
    have hlog2_le : Real.log 2 ≤ L2 := by linarith only [hL2_ge4, Real.log_two_lt_d9]
    have hge : L - (κ + 6) * L2 ≤ Real.log t := by linarith only [h1, hlog2_le]
    exact ⟨hge, by linarith only [hge, hlog_gap], Real.log_le_log ht_pos htN⟩
  have hlogN1 := hlog_ge_half (N1 : ℝ) le_rfl hN1_le_N
  have hlogN2 := hlog_ge_half (N2 : ℝ) hN1_le_N2 hN2_le_N
  have hm1_le_m : m1 ≤ m := by
    dsimp only [m1, m]
    linarith only [Real.log_le_log (show 0 < Real.log (N1 : ℝ) by linarith only [hlogN1.2.1, hL_pos]) hlogN1.2.2]
  have hm2_le_m : m2 ≤ m := by
    dsimp only [m2, m]
    linarith only [Real.log_le_log (show 0 < Real.log (N2 : ℝ) by linarith only [hlogN2.2.1, hL_pos]) hlogN2.2.2]
  have hT1_le_T : T1 ≤ T :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hm1_pos.le hm1_le_m r') hfac_pos.le
  have hT2_le_T : T2 ≤ T :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hm2_pos.le hm2_le_m r') hfac_pos.le
  have hα1_mem : α1 ∈ Set.Icc 0 R1 := ⟨by positivity, (div_le_iff₀ hm1_pos).mpr hr_R1_m1⟩
  have hα2_mem : α2 ∈ Set.Icc 0 R1 := ⟨by positivity, (div_le_iff₀ hm2_pos).mpr hr_R1_m2⟩
  have hrp1_L2 : (1 : ℝ) ≤ (r' : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) r']
  have hL2_sq : L2 ≤ L2 ^ 2 := by nlinarith only [hL2_ge4]
  have hL2_le_L2cube : L2 ≤ L2 ^ 3 := by nlinarith only [hL2_ge4, hL2_sq]
  have hL2_le_L : L2 ≤ L := hL2_le_L2cube.trans hL2_cube
  have hL2_sq_le : L2 ^ 2 ≤ L ^ 2 := by nlinarith only [hL2_pos, hL2_le_L]
  have hL2_div_L : L2 / L ≤ 1 / L2 ^ 2 := by
    rw [div_le_div_iff₀ hL_pos (by positivity)]; nlinarith only [hL2_cube]
  have hr_div_sq : ∀ x : ℝ, L2 / 2 ≤ x → ((r' : ℝ) + 1) / x ^ 2 ≤ 4 * (R + 1) := by
    intro x hx
    have hx_pos : 0 < x := by linarith only [hL2_pos, hx]
    rw [div_le_iff₀ (by positivity : 0 < x ^ 2)]
    have hsq : L2 ^ 2 / 4 ≤ x ^ 2 := by nlinarith only [hL2_pos, hx]
    have h1 : (r' : ℝ) + 1 ≤ (R + 1) * L2 ^ 2 := by nlinarith only [hr_L2, hL2_ge4, hR]
    nlinarith only [hsq, h1, hR]
  have hterm_bd : ∀ n ∈ Finset.Icc 2 (N - 2), 0 ≤ rN N n * ind n ∧ rN N n * ind n ≤ 3 * L := by
    intro n hn
    have hn1 : 1 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    have hnN : n ≤ N := by have := (Finset.mem_Icc.mp hn).2; omega
    refine ⟨mul_nonneg (rN_nonneg N n) (hind n).1, ?_⟩
    calc rN N n * ind n ≤ rN N n * 1 := mul_le_mul_of_nonneg_left (hind n).2 (rN_nonneg N n)
      _ = rN N n := mul_one _
      _ ≤ rhoFn n := rN_le_rhoFn N n
      _ ≤ 2 * Real.log (n : ℝ) + 1 := rhoFn_le_two_log_add_one hn1
      _ ≤ 2 * L + 1 := by
          gcongr; exact Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)
      _ ≤ 3 * L := by linarith only [hL_ge40]
  -- Partition `Finset.Icc 2 (N - 2)` into `I_low`, `I_mid`, `I_high`
  let I_low := Finset.Icc 2 N1
  let I_mid := Finset.Ioc N1 N2
  let I_high := Finset.Ioc N2 (N - 2)
  have hpart : Finset.Icc 2 (N - 2) = (I_low ∪ I_mid) ∪ I_high := by
    ext n; simp only [I_low, I_mid, I_high, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hdisj1 : Disjoint I_low I_mid := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [I_low, I_mid, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hdisj2 : Disjoint (I_low ∪ I_mid) I_high := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [I_low, I_mid, I_high, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  let g : ℕ → ℝ := fun n => rN N n * ind n / Real.log ((N - n : ℕ) : ℝ)
  have hsum_split : ∑ n ∈ Finset.Icc 2 (N - 2), g n =
      (∑ n ∈ I_low, g n) + (∑ n ∈ I_mid, g n) + (∑ n ∈ I_high, g n) := by
    rw [hpart, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hLκ_3 : L ^ (κ + 5) = L ^ 2 * L ^ κ * L ^ 3 := by
    rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 3,
      ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
  have hN1L_le_P : (N1 : ℝ) * L ≤ P / L2 ^ 2 := by
    have hLκ_21 : L ^ (κ + 5) = L ^ 2 * L ^ κ * L ^ 2 * L := by
      rw [hLκ_3]; ring
    calc (N1 : ℝ) * L ≤ ((N : ℝ) / L ^ (κ + 5)) * L := mul_le_mul_of_nonneg_right hN1_upper hL_pos.le
      _ = (N : ℝ) / L ^ 2 * L ^ (-κ) / L ^ 2 := by
          rw [hLκ_21, Real.rpow_neg hL_pos.le]
          have h1' : L ^ κ ≠ 0 := (Real.rpow_pos_of_pos hL_pos κ).ne'
          field_simp [hL_pos.ne', h1']
      _ ≤ P / L2 ^ 2 := div_le_div₀ (by positivity) (by dsimp only [P]; gcongr) (by positivity) hL2_sq_le
  have hN1_le_P : (N1 : ℝ) ≤ P / L2 ^ 2 := by
    have : (N1 : ℝ) ≤ (N1 : ℝ) * L := by nlinarith only [hN1_pos, hL_ge40]
    exact this.trans hN1L_le_P
  -- Low and high boundary sums
  have hlow_bd : |∑ n ∈ I_low, g n| ≤ 6 * P / L2 ^ 2 := by
    have hnn : 0 ≤ ∑ n ∈ I_low, g n := Finset.sum_nonneg fun n hn => by
      have hn_all : n ∈ Finset.Icc 2 (N - 2) := by
        simp only [I_low, Finset.mem_Icc] at hn ⊢; omega
      have hlp : 0 < Real.log ((N - n : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn_all).2; omega : 1 < N - n))
      exact div_nonneg (hterm_bd n hn_all).1 hlp.le
    rw [abs_of_nonneg hnn]
    have h1 : ∑ n ∈ I_low, g n ≤ (N1 : ℝ) * (3 * L / (L / 2)) := by
      calc ∑ n ∈ I_low, g n
          ≤ ∑ _n ∈ I_low, (3 * L / (L / 2)) := Finset.sum_le_sum fun n hn => by
              have hn_all : n ∈ Finset.Icc 2 (N - 2) := by
                simp only [I_low, Finset.mem_Icc] at hn ⊢; omega
              have hNn_ge : (N2 : ℝ) ≤ ((N - n : ℕ) : ℝ) := by
                have := (Finset.mem_Icc.mp hn).2; exact_mod_cast (by omega : N - N1 ≤ N - n)
              exact div_le_div₀ (by positivity) (hterm_bd n hn_all).2 (by linarith only [hL_pos])
                (hlogN2.2.1.trans (Real.log_le_log hN2_pos hNn_ge))
        _ = (I_low.card : ℝ) * (3 * L / (L / 2)) := by simp
        _ ≤ (N1 : ℝ) * (3 * L / (L / 2)) := by
            gcongr; exact_mod_cast (by simp only [I_low, Nat.card_Icc]; omega : I_low.card ≤ N1)
    have hsimp : (N1 : ℝ) * (3 * L / (L / 2)) = 6 * (N1 : ℝ) := by field_simp [hL_pos.ne']; ring
    rw [hsimp] at h1
    have hmul6 : 6 * (P / L2 ^ 2) = 6 * P / L2 ^ 2 := by ring
    linarith only [h1, hN1_le_P, hmul6]
  have hhigh_bd : |∑ n ∈ I_high, g n| ≤ 6 * P / L2 ^ 2 := by
    have hnn : 0 ≤ ∑ n ∈ I_high, g n := Finset.sum_nonneg fun n hn => by
      have hn_all : n ∈ Finset.Icc 2 (N - 2) := by
        simp only [I_high, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
      have hlp : 0 < Real.log ((N - n : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn_all).2; omega : 1 < N - n))
      exact div_nonneg (hterm_bd n hn_all).1 hlp.le
    rw [abs_of_nonneg hnn]
    have h1 : ∑ n ∈ I_high, g n ≤ (N1 : ℝ) * (3 * L / (1 / 2 : ℝ)) := by
      calc ∑ n ∈ I_high, g n
          ≤ ∑ _n ∈ I_high, (3 * L / (1 / 2 : ℝ)) := Finset.sum_le_sum fun n hn => by
              have hn_all : n ∈ Finset.Icc 2 (N - 2) := by
                simp only [I_high, Finset.mem_Ioc, Finset.mem_Icc] at hn ⊢; omega
              have hNn2 : (2 : ℝ) ≤ ((N - n : ℕ) : ℝ) := by
                have := (Finset.mem_Icc.mp hn_all).2; exact_mod_cast (by omega : 2 ≤ N - n)
              have hlg : (1 / 2 : ℝ) ≤ Real.log ((N - n : ℕ) : ℝ) := by
                linarith only [Real.log_le_log two_pos hNn2, Real.log_two_gt_d9]
              exact div_le_div₀ (by positivity) (hterm_bd n hn_all).2 (by norm_num) hlg
        _ = (I_high.card : ℝ) * (3 * L / (1 / 2 : ℝ)) := by simp
        _ ≤ (N1 : ℝ) * (3 * L / (1 / 2 : ℝ)) := by
            gcongr; exact_mod_cast (by simp only [I_high, Nat.card_Ioc]; omega : I_high.card ≤ N1)
    have hsimp : (N1 : ℝ) * (3 * L / (1 / 2 : ℝ)) = 6 * ((N1 : ℝ) * L) := by ring
    rw [hsimp] at h1
    have hmul6 : 6 * (P / L2 ^ 2) = 6 * P / L2 ^ 2 := by ring
    linarith only [h1, hN1L_le_P, hmul6]
  -- Middle piece `I_mid`
  let C1 : ℝ := ∑ n ∈ Finset.Icc 1 N1, rN N n * ind n
  let C2_sum : ℝ := ∑ n ∈ Finset.Icc 1 N2, rN N n * ind n
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun n _ => mul_nonneg (rN_nonneg N n) (hind n).1
  have hC2_nn : 0 ≤ C2_sum := Finset.sum_nonneg fun n _ => mul_nonneg (rN_nonneg N n) (hind n).1
  have hmid_diff : ∑ n ∈ I_mid, rN N n * ind n = C2_sum - C1 := by
    have hu : Finset.Icc 1 N2 = Finset.Icc 1 N1 ∪ I_mid := by
      ext n; simp only [I_mid, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd : Disjoint (Finset.Icc 1 N1) I_mid := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [I_mid, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    dsimp only [C1, C2_sum]; rw [hu, Finset.sum_union hd]; ring
  have hmid_log_err : |(∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)| ≤
      (2 * (κ + 6) * L2 / L) * ((1 / L) * C2_sum) := by
    have hrewrite : (∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1) =
        ∑ n ∈ I_mid, rN N n * ind n * (1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L) := by
      rw [← hmid_diff, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by dsimp only [g]; ring
    rw [hrewrite]
    have hnn_term : ∀ n ∈ I_mid,
        0 ≤ rN N n * ind n * (1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L) ∧
        rN N n * ind n * (1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L) ≤
          rN N n * ind n * ((2 * (κ + 6) * L2 / L) * (1 / L)) := by
      intro n hn
      simp only [I_mid, Finset.mem_Ioc] at hn
      have hlg := hlog_ge_half ((N - n : ℕ) : ℝ)
        (by exact_mod_cast (by omega : N1 ≤ N - n)) (by exact_mod_cast (by omega : N - n ≤ N))
      have hlg_pos : 0 < Real.log ((N - n : ℕ) : ℝ) := by linarith only [hlg.2.1, hL_pos]
      have hsub_nn : 0 ≤ 1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L := by
        linarith only [one_div_le_one_div_of_le hlg_pos hlg.2.2]
      have hsub_eq : 1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L =
          (L - Real.log ((N - n : ℕ) : ℝ)) / (L * Real.log ((N - n : ℕ) : ℝ)) := by
        field_simp [hlg_pos.ne', hL_pos.ne']
      have hsub_le : 1 / Real.log ((N - n : ℕ) : ℝ) - 1 / L ≤ (2 * (κ + 6) * L2 / L) * (1 / L) := by
        rw [hsub_eq]
        calc _ ≤ ((κ + 6) * L2) / (L * (L / 2)) :=
                div_le_div₀ (by positivity) (by linarith only [hlg.1]) (by positivity)
                  (mul_le_mul_of_nonneg_left hlg.2.1 hL_pos.le)
          _ = (2 * (κ + 6) * L2 / L) * (1 / L) := by ring
      have hrnn : 0 ≤ rN N n * ind n := mul_nonneg (rN_nonneg N n) (hind n).1
      exact ⟨mul_nonneg hrnn hsub_nn, mul_le_mul_of_nonneg_left hsub_le hrnn⟩
    rw [abs_of_nonneg (Finset.sum_nonneg fun n hn => (hnn_term n hn).1)]
    calc _ ≤ ∑ n ∈ I_mid, rN N n * ind n * ((2 * (κ + 6) * L2 / L) * (1 / L)) :=
            Finset.sum_le_sum fun n hn => (hnn_term n hn).2
      _ = (C2_sum - C1) * ((2 * (κ + 6) * L2 / L) * (1 / L)) := by rw [← Finset.sum_mul, hmid_diff]
      _ ≤ C2_sum * ((2 * (κ + 6) * L2 / L) * (1 / L)) :=
            mul_le_mul_of_nonneg_right (by linarith only [hC1_nn]) (by positivity)
      _ = (2 * (κ + 6) * L2 / L) * ((1 / L) * C2_sum) := by ring
  -- Bounds on `C1` and `C2_sum` from `hSD1`, `hSD2`
  have hmain1_nn : 0 ≤ main1 := by
    rw [hmain1_eq]; exact mul_nonneg (div_nonneg hN1_pos.le (by linarith only [hlogN1.2.1, hL_pos])) hT1_nn
  have hmain2_nn : 0 ≤ main2 := by
    rw [hmain2_eq]; exact mul_nonneg (div_nonneg hN2_pos.le (by linarith only [hlogN2.2.1, hL_pos])) hT2_nn
  have hmain1_le : main1 ≤ 2 * P / L2 ^ 2 * L := by
    have hpow : L ^ (κ + 5) * L = L ^ (κ + 6) := by rw [← Real.rpow_add_one hL_pos.ne']; congr 1; ring
    have h1 : (N1 : ℝ) / Real.log (N1 : ℝ) ≤ 2 * (N : ℝ) / L ^ (κ + 6) := by
      calc (N1 : ℝ) / Real.log (N1 : ℝ)
          ≤ ((N : ℝ) / L ^ (κ + 5)) / (L / 2) :=
            div_le_div₀ (by positivity) hN1_upper (by linarith only [hL_pos]) hlogN1.2.1
        _ = 2 * (N : ℝ) / (L ^ (κ + 5) * L) := by ring
        _ = 2 * (N : ℝ) / L ^ (κ + 6) := by rw [hpow]
    have hLκ6 : L2 ^ 2 * L ≤ L ^ (κ + 6) := by
      have hL3 : L ^ (3 : ℕ) ≤ L ^ (κ + 6) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge40]) (by push_cast; linarith only [hκ])
      have : L2 ^ 2 * L ≤ L ^ 3 := by nlinarith only [hL2_sq_le, hL_pos]
      exact this.trans hL3
    have h2 : 2 * (N : ℝ) / L ^ (κ + 6) ≤ 2 * (N : ℝ) / L ^ 2 / L2 ^ 2 * L := by
      have heq : 2 * (N : ℝ) / L ^ 2 / L2 ^ 2 * L = 2 * (N : ℝ) / (L2 ^ 2 * L) := by
        field_simp [hL_pos.ne', hL2_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) hLκ6
    rw [hmain1_eq]
    calc (N1 : ℝ) / Real.log (N1 : ℝ) * T1 ≤ (2 * (N : ℝ) / L ^ (κ + 6)) * T := mul_le_mul h1 hT1_le_T hT1_nn (by positivity)
      _ ≤ (2 * (N : ℝ) / L ^ 2 / L2 ^ 2 * L) * T := mul_le_mul_of_nonneg_right h2 hT_pos.le
      _ = 2 * P / L2 ^ 2 * L := by dsimp only [P]; ring
  have hmain2_le : main2 ≤ 2 * Q := by
    rw [hmain2_eq]
    have h1 : (N2 : ℝ) / Real.log (N2 : ℝ) ≤ 2 * ((N : ℝ) / L) :=
      (div_le_div₀ hN_pos.le hN2_le_N (by linarith only [hL_pos]) hlogN2.2.1).trans_eq (by ring)
    exact (mul_le_mul h1 hT2_le_T hT2_nn (by positivity)).trans_eq (by dsimp only [Q]; ring)
  have hsd_ub : ∀ {S mn A_v m_v : ℝ}, 0 ≤ mn → |A_v| ≤ K1 → L2 / 2 ≤ m_v →
      |S - mn * A_v| ≤ C_sd * mn * ((r' : ℝ) + 1) / m_v ^ 2 → S ≤ mn * K_ub := by
    intro S mn A_v m_v hmn hA hm_v hsd
    have habs : S ≤ mn * A_v + C_sd * mn * ((r' : ℝ) + 1) / m_v ^ 2 := by
      linarith only [(abs_le.mp hsd).2]
    have hmulA : mn * A_v ≤ mn * K1 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hA) hmn
    have hmulE : C_sd * mn * ((r' : ℝ) + 1) / m_v ^ 2 ≤ mn * (4 * C_sd * (R + 1)) := by
      have h := mul_le_mul_of_nonneg_left (hr_div_sq m_v hm_v) (mul_nonneg hCsd.le hmn)
      linarith only [h, show C_sd * mn * ((r' : ℝ) + 1) / m_v ^ 2 =
        C_sd * mn * (((r' : ℝ) + 1) / m_v ^ 2) by ring]
    dsimp only [K_ub]; linarith only [habs, hmulA, hmulE]
  have hC1_le : |(1 / L) * C1| ≤ 2 * K_ub * P / L2 ^ 2 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity) hC1_nn)]
    have hC1_ub : C1 ≤ main1 * K_ub := hsd_ub hmain1_nn (hA_bd α1 hα1_mem) hm1_lo hSD1
    calc (1 / L) * C1 ≤ (1 / L) * (main1 * K_ub) := mul_le_mul_of_nonneg_left hC1_ub (by positivity)
      _ ≤ (1 / L) * ((2 * P / L2 ^ 2 * L) * K_ub) := by gcongr
      _ = 2 * K_ub * P / L2 ^ 2 := by field_simp [hL_pos.ne']
  have hC2_ub : (1 / L) * C2_sum ≤ 2 * K_ub * P := by
    have hC2_le : C2_sum ≤ main2 * K_ub := hsd_ub hmain2_nn (hA_bd α2 hα2_mem) hm2_lo hSD2
    calc (1 / L) * C2_sum ≤ (1 / L) * (main2 * K_ub) := mul_le_mul_of_nonneg_left hC2_le (by positivity)
      _ ≤ (1 / L) * ((2 * Q) * K_ub) := by gcongr
      _ = 2 * K_ub * P := by dsimp only [P, Q]; ring
  -- Compare `main2 * A α2` with `Q * A ξ` via `model_sum_main_diff`
  set B_main : ℝ := (2 * (κ + 7) + 2 * (κ + 6) * R1) * K1 + 4 * C_lip * R1 * (κ + 6)
  have hBmain_nn : 0 ≤ B_main := by positivity
  have hmain_diff : |main2 * A α2 - Q * A ξ| ≤ B_main * Q / L2 ^ 2 :=
    model_sum_main_diff hκ hR1 hK1 hClip hN2 hN1_ge2 hN1_le hN1_upper hL_ge40 hL2_ge4 hL2_cube
      hlogN2 hm_lo hm2_lo hr_R1_m2 hr_R1_m hA_bd hA_lip
  have hSD2_scaled : |C2_sum - main2 * A α2| ≤ 8 * C_sd * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by
    have hm2_sq : L2 ^ 2 / 4 ≤ m2 ^ 2 := by nlinarith only [hL2_pos, hm2_lo]
    refine hSD2.trans ?_
    calc C_sd * main2 * ((r' : ℝ) + 1) / m2 ^ 2
        ≤ (C_sd * (2 * Q) * ((r' : ℝ) + 1)) / (L2 ^ 2 / 4) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hm2_sq
      _ = 8 * C_sd * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by ring
  have hC2_err : |(1 / L) * C2_sum - P * A ξ| ≤ (B_main + 8 * C_sd) * P * ((r' : ℝ) + 1) / L2 ^ 2 := by
    have heq : (1 / L) * C2_sum - P * A ξ =
        (1 / L) * ((C2_sum - main2 * A α2) + (main2 * A α2 - Q * A ξ)) := by dsimp only [P, Q]; ring
    rw [heq, abs_mul, abs_of_pos (one_div_pos.mpr hL_pos)]
    have h2 : |main2 * A α2 - Q * A ξ| ≤ B_main * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by
      have hnn : 0 ≤ B_main * Q / L2 ^ 2 := by positivity
      calc |main2 * A α2 - Q * A ξ| ≤ (B_main * Q / L2 ^ 2) * 1 := by linarith only [hmain_diff]
        _ ≤ (B_main * Q / L2 ^ 2) * ((r' : ℝ) + 1) := mul_le_mul_of_nonneg_left hrp1_L2 hnn
        _ = B_main * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by ring
    have htri := abs_add_le (C2_sum - main2 * A α2) (main2 * A α2 - Q * A ξ)
    have hcomb : |(C2_sum - main2 * A α2) + (main2 * A α2 - Q * A ξ)| ≤
        (B_main + 8 * C_sd) * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by
      have he : B_main * Q * ((r' : ℝ) + 1) / L2 ^ 2 + 8 * C_sd * Q * ((r' : ℝ) + 1) / L2 ^ 2 =
          (B_main + 8 * C_sd) * Q * ((r' : ℝ) + 1) / L2 ^ 2 := by ring
      linarith only [htri, hSD2_scaled, h2, he]
    calc (1 / L) * |(C2_sum - main2 * A α2) + (main2 * A α2 - Q * A ξ)|
        ≤ (1 / L) * ((B_main + 8 * C_sd) * Q * ((r' : ℝ) + 1) / L2 ^ 2) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = (B_main + 8 * C_sd) * P * ((r' : ℝ) + 1) / L2 ^ 2 := by dsimp only [P, Q]; ring
  have hmid_log_final : |(∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)| ≤
      4 * (κ + 6) * K_ub * P / L2 ^ 2 := by
    refine hmid_log_err.trans ?_
    calc (2 * (κ + 6) * L2 / L) * ((1 / L) * C2_sum)
        ≤ (2 * (κ + 6) * (1 / L2 ^ 2)) * (2 * K_ub * P) :=
          mul_le_mul (by
            rw [show 2 * (κ + 6) * L2 / L = 2 * (κ + 6) * (L2 / L) by ring]
            exact mul_le_mul_of_nonneg_left hL2_div_L (by positivity)) hC2_ub (by positivity) (by positivity)
      _ = 4 * (κ + 6) * K_ub * P / L2 ^ 2 := by ring
  -- Combine all five pieces
  have htotal_eq : (∑ n ∈ Finset.Icc 2 (N - 2), g n) - P * A ξ =
      (∑ n ∈ I_low, g n) + (∑ n ∈ I_high, g n) +
      ((∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)) - (1 / L) * C1 +
      ((1 / L) * C2_sum - P * A ξ) := by rw [hsum_split]; ring
  change |(∑ n ∈ Finset.Icc 2 (N - 2), g n) - P * A ξ| ≤ _
  rw [htotal_eq]
  have htri :
      |(∑ n ∈ I_low, g n) + (∑ n ∈ I_high, g n) +
        ((∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)) - (1 / L) * C1 +
        ((1 / L) * C2_sum - P * A ξ)| ≤
      |∑ n ∈ I_low, g n| + |∑ n ∈ I_high, g n| +
      |(∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)| + |(1 / L) * C1| +
      |(1 / L) * C2_sum - P * A ξ| := by
    have h1 := abs_add_le
      ((∑ n ∈ I_low, g n) + (∑ n ∈ I_high, g n) +
        ((∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)) - (1 / L) * C1)
      ((1 / L) * C2_sum - P * A ξ)
    have h2 := abs_sub
      ((∑ n ∈ I_low, g n) + (∑ n ∈ I_high, g n) + ((∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)))
      ((1 / L) * C1)
    have h3 := abs_add_le
      ((∑ n ∈ I_low, g n) + (∑ n ∈ I_high, g n))
      ((∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1))
    have h4 := abs_add_le (∑ n ∈ I_low, g n) (∑ n ∈ I_high, g n)
    linarith only [h1, h2, h3, h4]
  have hpre : |∑ n ∈ I_low, g n| + |∑ n ∈ I_high, g n| +
      |(∑ n ∈ I_mid, g n) - (1 / L) * (C2_sum - C1)| + |(1 / L) * C1| ≤
      (12 + 4 * (κ + 7) * K_ub) * P * ((r' : ℝ) + 1) / L2 ^ 2 := by
    have h1 : 6 * P / L2 ^ 2 + 6 * P / L2 ^ 2 + 4 * (κ + 6) * K_ub * P / L2 ^ 2 + 2 * K_ub * P / L2 ^ 2 ≤
        (12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2 := by
      have hfac1 : 6 * P / L2 ^ 2 + 6 * P / L2 ^ 2 + 4 * (κ + 6) * K_ub * P / L2 ^ 2 + 2 * K_ub * P / L2 ^ 2 =
          (12 + (4 * (κ + 6) + 2) * K_ub) * (P / L2 ^ 2) := by ring
      have hfac2 : (12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2 =
          (12 + 4 * (κ + 7) * K_ub) * (P / L2 ^ 2) := by ring
      rw [hfac1, hfac2]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hKub_pos]) (by positivity)
    have h2 : (12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2 ≤
        (12 + 4 * (κ + 7) * K_ub) * P * ((r' : ℝ) + 1) / L2 ^ 2 := by
      have hnn : 0 ≤ (12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2 := by positivity
      calc _ = ((12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2) * 1 := (mul_one _).symm
        _ ≤ ((12 + 4 * (κ + 7) * K_ub) * P / L2 ^ 2) * ((r' : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hrp1_L2 hnn
        _ = _ := by ring
    linarith only [hlow_bd, hhigh_bd, hmid_log_final, hC1_le, h1, h2]
  have hfinal_eq : (12 + 4 * (κ + 7) * K_ub) * P * ((r' : ℝ) + 1) / L2 ^ 2 +
      (B_main + 8 * C_sd) * P * ((r' : ℝ) + 1) / L2 ^ 2 =
      (12 + 4 * (κ + 7) * (K1 + 4 * C_sd * (R + 1)) +
        (2 * (κ + 7) + 2 * (κ + 6) * R1) * K1 +
        4 * C_lip * R1 * (κ + 6) + 8 * C_sd) * P * ((r' : ℝ) + 1) / L2 ^ 2 := by
    dsimp only [K_ub, B_main]; ring
  linarith only [htri, hpre, hC2_err, hfinal_eq]

private lemma combine_prop_and_model {val model_sum SstarN P A_val err_p C_prop C_mod C rp1 L2 : ℝ}
    (hS : 0 < SstarN) (hP : 0 ≤ P) (hrp1 : 0 ≤ rp1) (hL2 : 0 < L2)
    (hC_ge : C_prop + C_mod ≤ C)
    (hProp : |val - SstarN * model_sum| ≤ err_p)
    (hErr : err_p ≤ C_prop * (SstarN * P) * rp1 / L2 ^ 2)
    (hMod : |model_sum - P * A_val| ≤ C_mod * P * rp1 / L2 ^ 2) :
    |val - (SstarN * P) * A_val| ≤ C * (SstarN * P) * rp1 / L2 ^ 2 := by
  have heq : val - (SstarN * P) * A_val =
      (val - SstarN * model_sum) + SstarN * (model_sum - P * A_val) := by ring
  rw [heq]
  calc |(val - SstarN * model_sum) + SstarN * (model_sum - P * A_val)|
      ≤ |val - SstarN * model_sum| + |SstarN * (model_sum - P * A_val)| := abs_add_le _ _
    _ = |val - SstarN * model_sum| + SstarN * |model_sum - P * A_val| := by
        rw [abs_mul, abs_of_pos hS]
    _ ≤ err_p + SstarN * (C_mod * P * rp1 / L2 ^ 2) := by
        exact add_le_add hProp (mul_le_mul_of_nonneg_left hMod hS.le)
    _ ≤ C_prop * (SstarN * P) * rp1 / L2 ^ 2 + C_mod * (SstarN * P) * rp1 / L2 ^ 2 := by
        have h1 : SstarN * (C_mod * P * rp1 / L2 ^ 2) = C_mod * (SstarN * P) * rp1 / L2 ^ 2 := by ring
        linarith only [hErr, h1]
    _ = (C_prop + C_mod) * (SstarN * P) * rp1 / L2 ^ 2 := by ring
    _ ≤ C * (SstarN * P) * rp1 / L2 ^ 2 := by
        have hnn : 0 ≤ (SstarN * P) * rp1 / L2 ^ 2 := by positivity
        rw [show (C_prop + C_mod) * (SstarN * P) * rp1 / L2 ^ 2 =
              (C_prop + C_mod) * ((SstarN * P) * rp1 / L2 ^ 2) by ring,
            show C * (SstarN * P) * rp1 / L2 ^ 2 =
              C * ((SstarN * P) * rp1 / L2 ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right hC_ge hnn

theorem theorem1_13_almost_all_short :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R →
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        ∀ a len : ℕ, X ≤ a → a + len ≤ 2 * X → (X : ℝ) ^ (8 / 33 + ε) ≤ (len : ℝ) →
          ∃ E : Finset ℕ, E ⊆ Finset.Icc a (a + len) ∧
            (E.card : ℝ) ≤ C * (len : ℝ) / (Real.log (X : ℝ)) ^ A ∧
            ∀ N ∈ Finset.Icc a (a + len), N ∉ E →
              ∀ j : ℕ, 1 + varpi N ≤ j →
                ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N : ℝ)) →
                let r' : ℕ := j - 1 - varpi N
                let m : ℝ := Real.log (Real.log (N : ℝ)) - sN N
                let ξ : ℝ := (r' : ℝ) / m
                let pref : ℝ := Sstar N * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 *
                  m ^ r' / ((Nat.factorial r' : ℝ))
                (∃ G1 : ℝ, Filter.Tendsto (fun y : ℕ => Gb N ξ y) Filter.atTop (nhds G1) ∧
                  |(piJb j N : ℝ) - pref * (Real.exp (sN N * ξ) * G1 / Real.Gamma (1 + ξ))| ≤
                    C * pref * ((r' : ℝ) + 1) / (Real.log (Real.log (N : ℝ))) ^ 2) ∧
                ((∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → p ∣ N) →
                  ∃ G2 : ℝ, Filter.Tendsto (fun y : ℕ => G N ξ y) Filter.atTop (nhds G2) ∧
                  |(piJ j N : ℝ) - pref * (Real.exp (sN N * ξ) * G2 / Real.Gamma (1 + ξ))| ≤
                    C * pref * ((r' : ℝ) + 1) / (Real.log (Real.log (N : ℝ))) ^ 2) := by
  intro A hA ε hε R hR
  let pR : ℕ := sInf {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}
  let Rp : ℝ := (R + (pR : ℝ)) / 2
  let R1g : ℝ := (R + Rp) / 2
  let R1f : ℝ := (R + (R + 1)) / 2
  let R1min : ℝ := min R1g R1f
  let R1max : ℝ := max R1g R1f
  have hpR_gt : R < (pR : ℝ) := (pR_spec R).2
  have hR_lt_R1g : R < R1g := by dsimp only [R1g, Rp]; linarith only [hpR_gt]
  have hR_lt_R1f : R < R1f := by dsimp only [R1f]; linarith
  have hR_lt_R1min : R < R1min := lt_min hR_lt_R1g hR_lt_R1f
  have hR1min_pos : 0 < R1min := hR.trans hR_lt_R1min
  have hR1g_pos : 0 < R1g := hR.trans hR_lt_R1g
  have hR1f_pos : 0 < R1f := hR.trans hR_lt_R1f
  let κ : ℝ := R * Real.log (R + 1) + 2
  have hκ_gt2 : 2 < κ := by
    have : 0 < R * Real.log (R + 1) := mul_pos hR (Real.log_pos (by linarith only [hR]))
    dsimp only [κ]; linarith only [this]
  let A_plus : ℝ := max A (κ + 5)
  have hA_plus_pos : 0 < A_plus := lt_of_lt_of_le hA (le_max_left _ _)
  obtain ⟨C_p, hCp_pos, X0_p, hX0p_16, hProp⟩ :=
    prop12_1_model_comparison A_plus 1 ε hA_plus_pos zero_lt_one hε
  obtain ⟨C_sd, hCsd_pos, X0_sd, hSD⟩ :=
    Conjectures.Goldbach.KcOmegaSelbergDelangeCoeff R hR
  obtain ⟨K1, hK1_ge1, C_lip, hClip_pos, hEuler_f, hEuler_g⟩ :=
    euler_lipschitz_and_bound R hR
  let δ_s : ℝ := min (1 / 4) ((R1min - R) / (4 * R1min))
  have hδs_pos : 0 < δ_s := lt_min (by norm_num) (div_pos (by linarith only [hR_lt_R1min]) (by positivity))
  have hδs_le4 : δ_s ≤ 1 / 4 := min_le_left _ _
  have hδs_R1 : δ_s ≤ (R1min - R) / (4 * R1min) := min_le_right _ _
  obtain ⟨U0_s, hU0s_ge4, hsN_bd⟩ := sN_eventually_le_mul_L2 hδs_pos
  let η_L : ℝ := min 1 (min (δ_s / (2 * (κ + 6))) (1 / (2 * (κ + 6))))
  have hηL_pos : 0 < η_L :=
    lt_min zero_lt_one (lt_min (div_pos hδs_pos (by positivity)) (div_pos zero_lt_one (by positivity)))
  obtain ⟨U0_L2, _, hL2_decay⟩ := eventually_rpow_mul_exp_neg_le 3 1 η_L zero_lt_one hηL_pos
  obtain ⟨U0_L, _, hL_decay⟩ :=
    eventually_rpow_mul_exp_neg_le (κ + 5) (1 / 2) (1 / 4) (by norm_num) (by norm_num)
  let U_L2 : ℝ := max (max 4 U0_s) U0_L2
  let U_L : ℝ := max (max (max 40 (Real.exp U_L2)) U0_L) (max 16 ((16 * R) ^ 2))
  let X0_real : ℝ := max (Real.exp U_L) ((max 1 X0_sd) ^ 2 + 16)
  let X₀ : ℕ := max X0_p (Nat.ceil X0_real + 16)
  let C_mod : ℝ :=
    12 + 4 * (κ + 7) * (K1 + 4 * C_sd * (R + 1)) +
    (2 * (κ + 7) + 2 * (κ + 6) * R1max) * K1 +
    4 * C_lip * R1max * (κ + 6) + 8 * C_sd
  let C_prop : ℝ := C_p * (2 : ℝ) ^ A_plus / (2 * C2)
  let C : ℝ := max C_p (C_prop + C_mod)
  refine ⟨C, lt_of_lt_of_le hCp_pos (le_max_left _ _), X₀, ?_⟩
  intro X hX a len ha hlen_hi hlen_lo
  have hX_p : X0_p ≤ X := (le_max_left _ _).trans hX
  have hX_16 : 16 ≤ X := hX0p_16.trans hX_p
  have hX_ge16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX_16
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith only [hX_ge16]
  have hX_real : X0_real ≤ (X : ℝ) := by
    have h1 : Nat.ceil X0_real + 16 ≤ X := (le_max_right _ _).trans hX
    have h3 : (Nat.ceil X0_real : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : Nat.ceil X0_real ≤ X)
    exact (Nat.le_ceil X0_real).trans h3
  have hlogX_ge_UL : U_L ≤ Real.log (X : ℝ) := by
    have h2 := Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hX_real)
    rwa [Real.log_exp] at h2
  have hlogX_ge16 : 16 ≤ Real.log (X : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlogX_ge_UL
  have hlogX_geR : (16 * R) ^ 2 ≤ Real.log (X : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hlogX_ge_UL
  let J_max : ℕ := Nat.floor (R * Real.log (Real.log (2 * (X : ℝ)))) + 4
  let W : List Statistic :=
    (List.range' 1 J_max).map statAll ++ (List.range' 1 J_max).map statFlat
  have hW_len : (W.length : ℝ) ≤ (Real.log (X : ℝ)) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hlen_eq : W.length = 2 * J_max := by
      simp only [W, List.length_append, List.length_map, List.length_range']; ring
    rw [hlen_eq, Nat.cast_mul, Nat.cast_ofNat]
    have hJ_le : (J_max : ℝ) ≤ R * Real.log (Real.log (2 * (X : ℝ))) + 4 := by
      dsimp only [J_max]; push_cast
      have h1 : Real.exp 1 ≤ Real.log (2 * (X : ℝ)) := by
        have := Real.log_le_log hX_pos (show (X : ℝ) ≤ 2 * (X : ℝ) by linarith only [hX_pos])
        linarith only [this, hlogX_ge16, Real.exp_one_lt_d9]
      have h2 : 1 ≤ Real.log (Real.log (2 * (X : ℝ))) := by
        have := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at this
      linarith only [Nat.floor_le (show 0 ≤ R * Real.log (Real.log (2 * (X : ℝ))) by positivity)]
    have hlog2X : Real.log (2 * (X : ℝ)) ≤ 2 * Real.log (X : ℝ) := by
      calc Real.log (2 * (X : ℝ))
          ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) (by nlinarith only [hX_ge16])
        _ = 2 * Real.log (X : ℝ) := by rw [Real.log_pow]; norm_num
    have hll2X : Real.log (Real.log (2 * (X : ℝ))) ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
      calc Real.log (Real.log (2 * (X : ℝ)))
          ≤ Real.log (2 * Real.log (X : ℝ)) :=
            Real.log_le_log (Real.log_pos (by linarith only [hX_ge16])) hlog2X
        _ ≤ 2 * Real.sqrt (2 * Real.log (X : ℝ)) := log_le_two_sqrt (by linarith only [hlogX_ge16])
        _ ≤ 4 * Real.sqrt (Real.log (X : ℝ)) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            nlinarith only [hsq2, Real.sqrt_nonneg (Real.log (X : ℝ))]
    have hsqrtR : 16 * R ≤ Real.sqrt (Real.log (X : ℝ)) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 16 * R)]
      exact Real.sqrt_le_sqrt hlogX_geR
    have hterm1 : 8 * R * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) / 2 := by
      have h1 : (16 * R) * Real.sqrt (Real.log (X : ℝ)) ≤ Real.log (X : ℝ) :=
        (mul_le_mul_of_nonneg_right hsqrtR (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt (by linarith only [hlogX_ge16]))
      linarith only [h1]
    nlinarith only [hJ_le, hll2X, hterm1, hlogX_ge16, hR]
  obtain ⟨E, hE_sub, hE_card, hE_good⟩ :=
    hProp X hX_p W hW_len a len ha hlen_hi hlen_lo
  refine ⟨E, hE_sub, ?_, ?_⟩
  · have hpow : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ A_plus :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hlogX_ge16]) (le_max_left A (κ + 5))
    calc (E.card : ℝ) ≤ C_p * (len : ℝ) / (Real.log (X : ℝ)) ^ A_plus := hE_card
      _ ≤ C_p * (len : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_left (by positivity)
            (Real.rpow_pos_of_pos (by linarith only [hlogX_ge16]) A) hpow
      _ ≤ C * (len : ℝ) / (Real.log (X : ℝ)) ^ A := by gcongr; exact le_max_left _ _
  · intro N hN_mem hN_notE j hj_lo hj_hi
    have hX_le_N : X ≤ N := ha.trans (Finset.mem_Icc.mp hN_mem).1
    have hN_le_2X : N ≤ 2 * X := (Finset.mem_Icc.mp hN_mem).2.trans hlen_hi
    have hN_ge16 : 16 ≤ N := hX_16.trans hX_le_N
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set L : ℝ := Real.log (N : ℝ)
    set L2 : ℝ := Real.log L
    set r' : ℕ := j - 1 - varpi N
    set m : ℝ := L2 - sN N
    set ξ : ℝ := (r' : ℝ) / m
    set T : ℝ := m ^ r' / (Nat.factorial r' : ℝ)
    set pref : ℝ := Sstar N * (N : ℝ) / L ^ 2 * m ^ r' / (Nat.factorial r' : ℝ)
    have hL_ge_UL : U_L ≤ L := hlogX_ge_UL.trans (Real.log_le_log hX_pos (by exact_mod_cast hX_le_N))
    have hL_ge40 : 40 ≤ L :=
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge_UL
    have hL_ge_exp : Real.exp U_L2 ≤ L :=
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hL_ge_UL
    have hL_ge_U0L : U0_L ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL_ge_UL
    have hL2_ge_UL2 : U_L2 ≤ L2 := by
      have := Real.log_le_log (Real.exp_pos _) hL_ge_exp; rwa [Real.log_exp] at this
    have hL2_ge4 : 4 ≤ L2 := ((le_max_left _ _).trans (le_max_left _ _)).trans hL2_ge_UL2
    have hL2_ge_U0s : U0_s ≤ L2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hL2_ge_UL2
    have hL2_ge_U0L2 : U0_L2 ≤ L2 := (le_max_right _ _).trans hL2_ge_UL2
    have hL_pos : 0 < L := by linarith only [hL_ge40]
    have hL2_pos : 0 < L2 := by linarith only [hL2_ge4]
    have hL2_div_L_η : L2 ^ 3 / L ≤ η_L := by
      have h1 := hL2_decay L2 hL2_ge_U0L2
      rw [one_mul, Real.exp_neg, Real.exp_log hL_pos, show L2 ^ (3 : ℝ) = L2 ^ (3 : ℕ) by
        exact_mod_cast Real.rpow_natCast L2 3] at h1
      simpa only [div_eq_mul_inv] using h1
    have hL2_cube : L2 ^ 3 ≤ L := (div_le_one hL_pos).mp (hL2_div_L_η.trans (min_le_left _ _))
    have hL2_sq : L2 ≤ L2 ^ 2 := by nlinarith only [hL2_ge4]
    have hL2_le_L2cube : L2 ≤ L2 ^ 3 := by nlinarith only [hL2_ge4, hL2_sq]
    have hL2_div_L_le_η : L2 / L ≤ η_L :=
      (div_le_div_of_nonneg_right hL2_le_L2cube hL_pos.le).trans hL2_div_L_η
    have hlog_gap : (κ + 6) * L2 ≤ L / 2 := by
      have h3 : L2 / L ≤ 1 / (2 * (κ + 6)) :=
        hL2_div_L_le_η.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpos2 : 0 < 2 * (κ + 6) := by linarith only [hκ_gt2]
      rw [div_le_div_iff₀ hL_pos hpos2] at h3
      linarith only [h3]
    have hB_m_δs : 2 * (κ + 6) * L2 / L ≤ δ_s := by
      have h3 : L2 / L ≤ δ_s / (2 * (κ + 6)) :=
        hL2_div_L_le_η.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hpos2 : 0 < 2 * (κ + 6) := by linarith only [hκ_gt2]
      rw [div_le_div_iff₀ hL_pos hpos2] at h3
      rw [div_le_iff₀ hL_pos]
      linarith only [h3]
    have hLκ5_sqrt : 4 * L ^ (κ + 5) ≤ Real.sqrt (N : ℝ) := by
      have h1 := hL_decay L hL_ge_U0L
      have hsqrt_eq : Real.exp (-(1 / 2 * L)) = (Real.sqrt (N : ℝ))⁻¹ := by
        rw [Real.exp_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hN_pos]; congr 1; congr 1; ring
      rw [hsqrt_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.mpr hN_pos)] at h1
      linarith only [h1]
    have hsN_le : sN N ≤ δ_s * L2 := hsN_bd N (by omega) hL2_ge_U0s
    let N1 : ℕ := Nat.floor ((N : ℝ) / L ^ (κ + 5))
    let N2 : ℕ := N - N1
    have hN1_upper : (N1 : ℝ) ≤ (N : ℝ) / L ^ (κ + 5) := Nat.floor_le (by positivity)
    have hN_div_ge : 4 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / L ^ (κ + 5) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hL_pos _)]
      calc 4 * Real.sqrt (N : ℝ) * L ^ (κ + 5) = Real.sqrt (N : ℝ) * (4 * L ^ (κ + 5)) := by ring
        _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_left hLκ5_sqrt (Real.sqrt_nonneg _)
        _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
    have hsqrt_ge4 : 4 ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hN_pos.le]; exact_mod_cast hN_ge16
    have hN1_lower : (N : ℝ) / (2 * L ^ (κ + 5)) ≤ (N1 : ℝ) := by
      have hfl : (N : ℝ) / L ^ (κ + 5) - 1 ≤ (N1 : ℝ) := (Nat.sub_one_lt_floor _).le
      have hhalf : (N : ℝ) / (2 * L ^ (κ + 5)) = (N : ℝ) / L ^ (κ + 5) / 2 := by ring
      linarith only [hfl, hN_div_ge, hsqrt_ge4, hhalf]
    have hN1_ge_2sqrt : 2 * Real.sqrt (N : ℝ) ≤ (N1 : ℝ) := by
      have hhalf : (N : ℝ) / (2 * L ^ (κ + 5)) = ((N : ℝ) / L ^ (κ + 5)) / 2 := by ring
      linarith only [hN1_lower, hN_div_ge, hhalf]
    have hN1_ge2 : 2 ≤ N1 := by exact_mod_cast (show (2 : ℝ) ≤ (N1 : ℝ) by linarith only [hN1_ge_2sqrt, hsqrt_ge4])
    have hN1_le_div4 : N1 ≤ N / 4 := by
      have hLκ5_ge4 : (4 : ℝ) ≤ L ^ (κ + 5) := by
        have : L ≤ L ^ (κ + 5) := by
          conv_lhs => rw [← Real.rpow_one L]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge40]) (by linarith only [hκ_gt2])
        linarith only [this, hL_ge40]
      have h4N1 : 4 * (N1 : ℝ) ≤ (N : ℝ) := by
        calc 4 * (N1 : ℝ) ≤ 4 * ((N : ℝ) / L ^ (κ + 5)) := by linarith only [hN1_upper]
          _ ≤ 4 * ((N : ℝ) / 4) := by gcongr
          _ = (N : ℝ) := by ring
      have h4N1_nat : 4 * N1 ≤ N := by exact_mod_cast h4N1
      omega
    have hN1_le_N2 : (N1 : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast (by omega : N1 ≤ N2)
    have hN1_le_N : (N1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N1 ≤ N)
    have hN2_le_N : (N2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N2 ≤ N)
    have hN1_pos : (0 : ℝ) < (N1 : ℝ) := by exact_mod_cast (by omega : 0 < N1)
    have hN1_ge_X0sd : X0_sd ≤ (N1 : ℝ) := by
      have h1 : (max 1 X0_sd) ^ 2 + 16 ≤ (X : ℝ) := (le_max_right _ _).trans hX_real
      have h2 : (X : ℝ) ≤ (N : ℝ) := by exact_mod_cast hX_le_N
      have hsqrt_sd : max 1 X0_sd ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ max 1 X0_sd)]
        exact Real.sqrt_le_sqrt (by linarith only [h1, h2])
      linarith only [hsqrt_sd, le_max_right (1 : ℝ) X0_sd, hN1_ge_2sqrt, hsqrt_ge4]
    have hN2_ge_X0sd : X0_sd ≤ (N2 : ℝ) := hN1_ge_X0sd.trans hN1_le_N2
    have hN_le_N1sq : (N : ℝ) ≤ (N1 : ℝ) ^ 2 := by
      rw [← Real.sq_sqrt hN_pos.le]
      nlinarith only [hN1_ge_2sqrt, Real.sqrt_nonneg (N : ℝ)]
    have hN_le_N2sq : (N : ℝ) ≤ (N2 : ℝ) ^ 2 :=
      hN_le_N1sq.trans (pow_le_pow_left₀ hN1_pos.le hN1_le_N2 2)
    have hm_lo_δ : (1 - δ_s) * L2 ≤ m := by dsimp only [m]; linarith only [hsN_le]
    have hm_lo : L2 / 2 ≤ m := by nlinarith only [hm_lo_δ, hδs_le4, hL2_pos]
    have hm_pos : 0 < m := by linarith only [hm_lo, hL2_pos]
    have hm_gap_t : ∀ t : ℝ, (N1 : ℝ) ≤ t → t ≤ (N : ℝ) → L2 - Real.log (Real.log t) ≤ δ_s * L2 := by
      intro t ht1 htN
      have ht_pos : 0 < t := hN1_pos.trans_le ht1
      have h1 := Real.log_le_log (by positivity) (hN1_lower.trans ht1)
      rw [Real.log_div hN_pos.ne' (by positivity), Real.log_mul two_ne_zero (by positivity),
        Real.log_rpow hL_pos] at h1
      have hlog2_le : Real.log 2 ≤ L2 := by linarith only [hL2_ge4, Real.log_two_lt_d9]
      have hlt_ge : L - (κ + 6) * L2 ≤ Real.log t := by linarith only [h1, hlog2_le]
      have hlt_half : L / 2 ≤ Real.log t := by linarith only [hlt_ge, hlog_gap]
      have hlt_pos : 0 < Real.log t := by linarith only [hlt_half, hL_pos]
      have heq_ll : L2 - Real.log (Real.log t) = Real.log (L / Real.log t) := by
        dsimp only [L2]; rw [Real.log_div hL_pos.ne' hlt_pos.ne']
      rw [heq_ll]
      have hsub_eq : L / Real.log t - 1 = (L - Real.log t) / Real.log t := by field_simp [hlt_pos.ne']
      have h2 := Real.log_le_sub_one_of_pos (div_pos hL_pos hlt_pos)
      rw [hsub_eq] at h2
      calc Real.log (L / Real.log t) ≤ (L - Real.log t) / Real.log t := h2
        _ ≤ ((κ + 6) * L2) / (L / 2) :=
            div_le_div₀ (by positivity) (by linarith only [hlt_ge]) (by linarith only [hL_pos]) hlt_half
        _ = 2 * (κ + 6) * L2 / L := by ring
        _ ≤ δ_s * L2 := by nlinarith only [hB_m_δs, hL2_ge4, hδs_pos]
    have hm1_lo_δ : (1 - 2 * δ_s) * L2 ≤ Real.log (Real.log (N1 : ℝ)) - sN N := by
      linarith only [hm_gap_t (N1 : ℝ) le_rfl hN1_le_N, hsN_le]
    have hm2_lo_δ : (1 - 2 * δ_s) * L2 ≤ Real.log (Real.log (N2 : ℝ)) - sN N := by
      linarith only [hm_gap_t (N2 : ℝ) hN1_le_N2 hN2_le_N, hsN_le]
    have hm1_lo : L2 / 2 ≤ Real.log (Real.log (N1 : ℝ)) - sN N := by nlinarith only [hm1_lo_δ, hδs_le4, hL2_pos]
    have hm2_lo : L2 / 2 ≤ Real.log (Real.log (N2 : ℝ)) - sN N := by nlinarith only [hm2_lo_δ, hδs_le4, hL2_pos]
    have hr'_cast : (r' : ℝ) = (j : ℝ) - 1 - (varpi N : ℝ) := by
      dsimp only [r']
      have h2 : j - 1 - varpi N + (1 + varpi N) = j := by omega
      have h3 : ((j - 1 - varpi N + (1 + varpi N) : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast h2
      push_cast at h3; linarith only [h3]
    have hr_L2 : (r' : ℝ) ≤ R * L2 := by rw [hr'_cast]; exact hj_hi
    have hR_le_R1_fac : R ≤ R1min * (1 - 2 * δ_s) := by
      have h1 := mul_le_mul_of_nonneg_right hδs_R1 hR1min_pos.le
      field_simp [hR1min_pos.ne'] at h1
      nlinarith only [h1, hR_lt_R1min]
    have hr_R1min_m1 : (r' : ℝ) ≤ R1min * (Real.log (Real.log (N1 : ℝ)) - sN N) :=
      hr_L2.trans ((mul_le_mul_of_nonneg_right hR_le_R1_fac hL2_pos.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm1_lo_δ hR1min_pos.le))
    have hr_R1min_m2 : (r' : ℝ) ≤ R1min * (Real.log (Real.log (N2 : ℝ)) - sN N) :=
      hr_L2.trans ((mul_le_mul_of_nonneg_right hR_le_R1_fac hL2_pos.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm2_lo_δ hR1min_pos.le))
    have hr_R1min_m : (r' : ℝ) ≤ R1min * m :=
      hr_L2.trans ((mul_le_mul_of_nonneg_right hR_le_R1_fac hL2_pos.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by nlinarith only [hm_lo_δ, hδs_pos, hL2_pos]) hR1min_pos.le))
    have hr_R1f_m1 : (r' : ℝ) ≤ R1f * (Real.log (Real.log (N1 : ℝ)) - sN N) :=
      hr_R1min_m1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hm1_lo, hL2_pos]))
    have hr_R1f_m2 : (r' : ℝ) ≤ R1f * (Real.log (Real.log (N2 : ℝ)) - sN N) :=
      hr_R1min_m2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hm2_lo, hL2_pos]))
    have hr_R1f_m : (r' : ℝ) ≤ R1f * m :=
      hr_R1min_m.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hm_pos.le)
    have hr_R1g_m1 : (r' : ℝ) ≤ R1g * (Real.log (Real.log (N1 : ℝ)) - sN N) :=
      hr_R1min_m1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hm1_lo, hL2_pos]))
    have hr_R1g_m2 : (r' : ℝ) ≤ R1g * (Real.log (Real.log (N2 : ℝ)) - sN N) :=
      hr_R1min_m2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith only [hm2_lo, hL2_pos]))
    have hr_R1g_m : (r' : ℝ) ≤ R1g * m :=
      hr_R1min_m.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hm_pos.le)
    have hT_lo : L ^ (-κ) ≤ T :=
      T_lower_bound hR (by linarith only [hL_ge40])
        (hr_R1f_m.trans (mul_le_mul_of_nonneg_right (by dsimp only [R1f]; linarith) hm_pos.le)) hr_L2
    have hj_ge1 : 1 ≤ j := by omega
    have hj_mem_range : j ∈ List.range' 1 J_max := by
      rw [List.mem_range']
      refine ⟨j - 1, ?_, by omega⟩
      have hvarpi_le : (varpi N : ℝ) ≤ 1 := by unfold varpi; split_ifs <;> norm_num
      have hL2_le_2X : L2 ≤ Real.log (Real.log (2 * (X : ℝ))) :=
        Real.log_le_log hL_pos (Real.log_le_log hN_pos (by exact_mod_cast hN_le_2X))
      have hj_le_real : (j : ℝ) ≤ R * Real.log (Real.log (2 * (X : ℝ))) + 2 := by
        nlinarith only [hj_hi, hvarpi_le, hL2_le_2X, hR]
      have hj_lt_Jmax : (j : ℝ) < (J_max : ℝ) := by
        dsimp only [J_max]; push_cast
        linarith only [hj_le_real, Nat.lt_floor_add_one (R * Real.log (Real.log (2 * (X : ℝ))))]
      have hj_lt_nat : j < J_max := by exact_mod_cast hj_lt_Jmax
      omega
    have hstatAll_mem : statAll j ∈ W := List.mem_append_left _ (List.mem_map_of_mem hj_mem_range)
    have hstatFlat_mem : statFlat j ∈ W := List.mem_append_right _ (List.mem_map_of_mem hj_mem_range)
    have hpref_eq : Sstar N * (N : ℝ) / L ^ 2 * m ^ r' / (Nat.factorial r' : ℝ) =
        Sstar N * ((N : ℝ) / L ^ 2 * T) := by dsimp only [T]; ring
    have hProp_err_le : C_p * (X : ℝ) / (Real.log (X : ℝ)) ^ A_plus ≤
        C_prop * (Sstar N * ((N : ℝ) / L ^ 2 * T)) * ((r' : ℝ) + 1) / L2 ^ 2 := by
      have hlogX_ge_half : L / 2 ≤ Real.log (X : ℝ) := by
        have hN2X : (N : ℝ) / 2 ≤ (X : ℝ) := by
          have : (N : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hN_le_2X
          linarith only [this]
        have h1 := Real.log_le_log (by positivity) hN2X
        rw [Real.log_div hN_pos.ne' two_ne_zero] at h1
        linarith only [h1, Real.log_two_lt_d9, hL_ge40]
      have hpow_X : (L / 2) ^ A_plus ≤ (Real.log (X : ℝ)) ^ A_plus :=
        Real.rpow_le_rpow (by positivity) hlogX_ge_half hA_plus_pos.le
      have hL_Aplus : L ^ (κ + 5) ≤ L ^ A_plus :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hL_ge40]) (le_max_right A (κ + 5))
      have hLκ5 : L ^ (κ + 5) = L ^ 2 * L ^ κ * L ^ 3 := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 3,
          ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]; congr 1; ring
      have hL3 : L2 ^ 2 ≤ L ^ 3 := by
        have hL2_le_L : L2 ≤ L := hL2_le_L2cube.trans hL2_cube
        have hL2_sq_le : L2 ^ 2 ≤ L ^ 2 := by nlinarith only [hL2_pos, hL2_le_L]
        nlinarith only [hL2_sq_le, hL_ge40]
      have h1 : (N : ℝ) / L ^ A_plus ≤ ((N : ℝ) / L ^ 2 * T) / L2 ^ 2 := by
        calc (N : ℝ) / L ^ A_plus
            ≤ (N : ℝ) / L ^ (κ + 5) :=
              div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hL_pos _) hL_Aplus
          _ = (N : ℝ) / L ^ 2 * L ^ (-κ) / L ^ 3 := by
              rw [hLκ5, Real.rpow_neg hL_pos.le]
              have h1' : L ^ κ ≠ 0 := (Real.rpow_pos_of_pos hL_pos κ).ne'
              field_simp [hL_pos.ne', h1']
          _ ≤ ((N : ℝ) / L ^ 2 * T) / L2 ^ 2 :=
              div_le_div₀ (by positivity) (by gcongr) (by positivity) hL3
      have h2C2_pos : 0 < 2 * C2 := mul_pos two_pos C2_pos
      have hSstar_ratio : 1 ≤ Sstar N / (2 * C2) := (one_le_div h2C2_pos).mpr (Sstar_ge_two_C2 N)
      have hrp1 : (1 : ℝ) ≤ (r' : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) r']
      have hpow_split : (L / 2) ^ A_plus = L ^ A_plus / (2 : ℝ) ^ A_plus :=
        Real.div_rpow hL_pos.le two_pos.le A_plus
      calc C_p * (X : ℝ) / (Real.log (X : ℝ)) ^ A_plus
          ≤ C_p * (N : ℝ) / (L / 2) ^ A_plus :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hX_le_N) hCp_pos.le)
              (Real.rpow_pos_of_pos (by positivity) _) hpow_X
        _ = (C_p * (2 : ℝ) ^ A_plus) * ((N : ℝ) / L ^ A_plus) := by
            rw [hpow_split]; field_simp [(Real.rpow_pos_of_pos two_pos A_plus).ne']
        _ ≤ (C_p * (2 : ℝ) ^ A_plus) * (((N : ℝ) / L ^ 2 * T) / L2 ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (C_p * (2 : ℝ) ^ A_plus) * (((N : ℝ) / L ^ 2 * T) / L2 ^ 2) *
              ((Sstar N / (2 * C2)) * ((r' : ℝ) + 1)) := by
            have hfac : 1 ≤ (Sstar N / (2 * C2)) * ((r' : ℝ) + 1) := by
              nlinarith only [hSstar_ratio, hrp1]
            have hnn1 : 0 ≤ (C_p * (2 : ℝ) ^ A_plus) * (((N : ℝ) / L ^ 2 * T) / L2 ^ 2) := by
              positivity
            calc _ = _ * 1 := (mul_one _).symm
              _ ≤ _ := mul_le_mul_of_nonneg_left hfac hnn1
        _ = C_prop * (Sstar N * ((N : ℝ) / L ^ 2 * T)) * ((r' : ℝ) + 1) / L2 ^ 2 := by
            dsimp only [C_prop]; ring
    have hb : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hr'_add : r' + 1 + varpi N = j := by dsimp only [r']; omega
    have hT_nn : 0 ≤ (N : ℝ) / L ^ 2 * T := by positivity
    constructor
    · -- Part 1: `piJb` (squarefree)
      obtain ⟨A_f, hAf_eq, hAf_bd, hAf_lip⟩ := hEuler_f N (by omega)
      have hξ_mem : ξ ∈ Set.Icc 0 R1f := ⟨by positivity, (div_le_iff₀ hm_pos).mpr hr_R1f_m⟩
      obtain ⟨G1, hG1_lim, hAf_ξ⟩ := hAf_eq ξ hξ_mem
      refine ⟨G1, hG1_lim, ?_⟩
      have hSD_flat_at : ∀ M : ℕ, X0_sd ≤ (M : ℝ) → (N : ℝ) ≤ (M : ℝ) ^ 2 →
          (r' : ℝ) ≤ R1f * (Real.log (Real.log (M : ℝ)) - sN N) →
          0 < Real.log (Real.log (M : ℝ)) - sN N →
          let mM := Real.log (Real.log (M : ℝ)) - sN N
          let mainM := (M : ℝ) / Real.log (M : ℝ) * mM ^ r' / (Nat.factorial r' : ℝ)
          |(∑ n ∈ Finset.Icc 1 M, rN N n * evalStat (statFlat j) n) - mainM * A_f ((r' : ℝ) / mM)| ≤
            C_sd * mainM * ((r' : ℝ) + 1) / mM ^ 2 := by
        intro M hMX hMN hrM hmM_pos
        have hSD_M := (hSD (M : ℝ) hMX (N : ℤ) hb (by simpa using hMN)).2 r'
          (by rw [sb_eq_sN N]; exact hrM)
        dsimp only at hSD_M
        rw [sb_eq_sN N] at hSD_M
        obtain ⟨GbM, hGbM_lim, hGbM_bd⟩ := hSD_M
        have hαM_mem : (r' : ℝ) / (Real.log (Real.log (M : ℝ)) - sN N) ∈ Set.Icc 0 R1f :=
          ⟨by positivity, (div_le_iff₀ hmM_pos).mpr hrM⟩
        obtain ⟨GM_eul, hGM_lim, hAf_M⟩ := hAf_eq _ hαM_mem
        have hGbM_lim' : Filter.Tendsto
            (fun y : ℕ => Gb N ((r' : ℝ) / (Real.log (Real.log (M : ℝ)) - sN N)) y)
            Filter.atTop (nhds GbM) := by
          refine hGbM_lim.congr fun y => ?_
          unfold Gb Phib
          refine Finset.prod_congr (by ext p; simp) fun p hp => ?_
          have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hdvd_iff : ((p : ℤ) ∣ (N : ℤ)) ↔ (p ∣ N) := Int.ofNat_dvd
          have hev_iff : Even (N : ℤ) ↔ Even N := Int.even_natCast N
          congr 1; simp only [hp_pr, true_and, hdvd_iff, hev_iff]
        have hGeq : GbM = GM_eul := tendsto_nhds_unique hGbM_lim' hGM_lim
        rw [Nat.floor_natCast, hGeq] at hGbM_bd
        simp_rw [varpi_coe_eq N, hr'_add, rfun_eq_rN N, sd_flat_term_eq hj_ge1] at hGbM_bd
        simpa only [hAf_M] using hGbM_bd
      have hSD1_f := hSD_flat_at N1 hN1_ge_X0sd hN_le_N1sq hr_R1f_m1 (by linarith only [hm1_lo, hL2_pos])
      have hSD2_f := hSD_flat_at N2 hN2_ge_X0sd hN_le_N2sq hr_R1f_m2 (by linarith only [hm2_lo, hL2_pos])
      have hind_f : ∀ n, 0 ≤ evalStat (statFlat j) n ∧ evalStat (statFlat j) n ≤ 1 := fun n => by
        rw [evalStat_statFlat hj_ge1]; split_ifs <;> norm_num
      have hModel := model_sum_eval hR hκ_gt2 hR1f_pos hK1_ge1 hClip_pos hCsd_pos
        (by omega) hN1_ge2 hN1_le_div4 hN1_upper hN1_lower hL_ge40 hL2_ge4 hL2_cube hlog_gap
        hm_lo hm1_lo hm2_lo hr_R1f_m1 hr_R1f_m2 hr_R1f_m hr_L2 hT_lo hind_f hAf_bd hAf_lip
        hSD1_f hSD2_f
      have hCmod_le :
          (12 + 4 * (κ + 7) * (K1 + 4 * C_sd * (R + 1)) +
            (2 * (κ + 7) + 2 * (κ + 6) * R1f) * K1 +
            4 * C_lip * R1f * (κ + 6) + 8 * C_sd) ≤ C_mod := by
        have hR1f_le : R1f ≤ R1max := le_max_right _ _
        dsimp only [C_mod]
        gcongr
      have hModel' :
          |(∑ n ∈ Finset.Icc 2 (N - 2),
              rN N n * evalStat (statFlat j) n / Real.log ((N - n : ℕ) : ℝ)) -
              ((N : ℝ) / L ^ 2 * T) * A_f ξ| ≤
            C_mod * ((N : ℝ) / L ^ 2 * T) * ((r' : ℝ) + 1) / L2 ^ 2 :=
        hModel.trans (by gcongr)
      have hProp_f := hE_good N hN_mem hN_notE (statFlat j) hstatFlat_mem
      rw [sum_primes_evalStat_statFlat hj_ge1] at hProp_f
      rw [← hAf_ξ, hpref_eq]
      exact combine_prop_and_model (Sstar_pos N) hT_nn (by positivity) hL2_pos (le_max_right _ _)
        hProp_f hProp_err_le hModel'
    · -- Part 2: `piJ` (general, under `∀ p ≤ R, p ∣ N`)
      intro hdivN
      have hdivb : ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ (N : ℤ) := fun p hp hpR =>
        Int.ofNat_dvd.mpr (hdivN p hp hpR)
      obtain ⟨A_g, hAg_eq, hAg_bd, hAg_lip⟩ := hEuler_g N (by omega) hdivN
      have hξ_mem : ξ ∈ Set.Icc 0 R1g := ⟨by positivity, (div_le_iff₀ hm_pos).mpr hr_R1g_m⟩
      obtain ⟨G2, hG2_lim, hAg_ξ⟩ := hAg_eq ξ hξ_mem
      refine ⟨G2, hG2_lim, ?_⟩
      have hSD_gen_at : ∀ M : ℕ, X0_sd ≤ (M : ℝ) → (N : ℝ) ≤ (M : ℝ) ^ 2 →
          (r' : ℝ) ≤ R1g * (Real.log (Real.log (M : ℝ)) - sN N) →
          0 < Real.log (Real.log (M : ℝ)) - sN N →
          let mM := Real.log (Real.log (M : ℝ)) - sN N
          let mainM := (M : ℝ) / Real.log (M : ℝ) * mM ^ r' / (Nat.factorial r' : ℝ)
          |(∑ n ∈ Finset.Icc 1 M, rN N n * evalStat (statAll j) n) - mainM * A_g ((r' : ℝ) / mM)| ≤
            C_sd * mainM * ((r' : ℝ) + 1) / mM ^ 2 := by
        intro M hMX hMN hrM hmM_pos
        have hSD_M := (hSD (M : ℝ) hMX (N : ℤ) hb (by simpa using hMN)).1 r'
          (by rw [sb_eq_sN N]; exact hrM) hdivb
        dsimp only at hSD_M
        rw [sb_eq_sN N] at hSD_M
        obtain ⟨GM, hGM_lim, hGM_bd⟩ := hSD_M
        have hαM_mem : (r' : ℝ) / (Real.log (Real.log (M : ℝ)) - sN N) ∈ Set.Icc 0 R1g :=
          ⟨by positivity, (div_le_iff₀ hmM_pos).mpr hrM⟩
        obtain ⟨GM_eul, hGM_eul_lim, hAg_M⟩ := hAg_eq _ hαM_mem
        have hGM_lim' : Filter.Tendsto
            (fun y : ℕ => G N ((r' : ℝ) / (Real.log (Real.log (M : ℝ)) - sN N)) y)
            Filter.atTop (nhds GM) := by
          refine hGM_lim.congr fun y => ?_
          unfold G Phi
          refine Finset.prod_congr (by ext p; simp) fun p hp => ?_
          have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2
          have hdvd_iff : ((p : ℤ) ∣ (N : ℤ)) ↔ (p ∣ N) := Int.ofNat_dvd
          have hev_iff : Even (N : ℤ) ↔ Even N := Int.even_natCast N
          congr 1; simp only [hp_pr, true_and, hdvd_iff, hev_iff]
        have hGeq : GM = GM_eul := tendsto_nhds_unique hGM_lim' hGM_eul_lim
        rw [Nat.floor_natCast, hGeq] at hGM_bd
        simp_rw [varpi_coe_eq N, hr'_add, rfun_eq_rN N, sd_gen_term_eq hj_ge1] at hGM_bd
        simpa only [hAg_M] using hGM_bd
      have hSD1_g := hSD_gen_at N1 hN1_ge_X0sd hN_le_N1sq hr_R1g_m1 (by linarith only [hm1_lo, hL2_pos])
      have hSD2_g := hSD_gen_at N2 hN2_ge_X0sd hN_le_N2sq hr_R1g_m2 (by linarith only [hm2_lo, hL2_pos])
      have hind_g : ∀ n, 0 ≤ evalStat (statAll j) n ∧ evalStat (statAll j) n ≤ 1 := fun n => by
        rw [evalStat_statAll hj_ge1]; split_ifs <;> norm_num
      have hModel := model_sum_eval hR hκ_gt2 hR1g_pos hK1_ge1 hClip_pos hCsd_pos
        (by omega) hN1_ge2 hN1_le_div4 hN1_upper hN1_lower hL_ge40 hL2_ge4 hL2_cube hlog_gap
        hm_lo hm1_lo hm2_lo hr_R1g_m1 hr_R1g_m2 hr_R1g_m hr_L2 hT_lo hind_g hAg_bd hAg_lip
        hSD1_g hSD2_g
      have hCmod_le :
          (12 + 4 * (κ + 7) * (K1 + 4 * C_sd * (R + 1)) +
            (2 * (κ + 7) + 2 * (κ + 6) * R1g) * K1 +
            4 * C_lip * R1g * (κ + 6) + 8 * C_sd) ≤ C_mod := by
        have hR1g_le : R1g ≤ R1max := le_max_left _ _
        dsimp only [C_mod]
        gcongr
      have hModel' :
          |(∑ n ∈ Finset.Icc 2 (N - 2),
              rN N n * evalStat (statAll j) n / Real.log ((N - n : ℕ) : ℝ)) -
              ((N : ℝ) / L ^ 2 * T) * A_g ξ| ≤
            C_mod * ((N : ℝ) / L ^ 2 * T) * ((r' : ℝ) + 1) / L2 ^ 2 :=
        hModel.trans (by gcongr)
      have hProp_g := hE_good N hN_mem hN_notE (statAll j) hstatAll_mem
      rw [sum_primes_evalStat_statAll hj_ge1] at hProp_g
      rw [← hAg_ξ, hpref_eq]
      exact combine_prop_and_model (Sstar_pos N) hT_nn (by positivity) hL2_pos (le_max_right _ _)
        hProp_g hProp_err_le hModel'

end
end KcAAS
