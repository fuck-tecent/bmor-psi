import Conjectures.Goldbach.Ogp12DiagonalWeighted.PrimeBalance
import Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter Topology
noncomputable section

theorem roots_eq {a b p : ℕ} (_ha : 0 < a) (_hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    (roots a b p : ℤ) = if p ∣ b then 0 else quadChar a b p + 1 := by
  by_cases hpb : p ∣ b
  · rw [ite_eq_left hpb]
    have hna : ¬ p ∣ a := fun hpa => hp.ne_one (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hpa hpb))
    have hemp : ((range p).filter fun v => form a b 1 v % p = 0) = ∅ := by
      rw [filter_eq_empty_iff]
      intro v _ hmod
      have hdvd : p ∣ a * 1 ^ 2 + b * v ^ 2 := Nat.dvd_of_mod_eq_zero hmod
      rw [one_pow, mul_one] at hdvd
      exact hna ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpb (v ^ 2))).mp hdvd)
    simp [roots, hemp]
  · rw [ite_eq_right hpb]
    by_cases hpa : p ∣ a
    · have hq0 : quadChar a b p = 0 := quadChar_eq_zero_of_not_coprime (fun hc =>
        hp.ne_one (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd (dvd_refl p)
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa 4) b))))
      have hsing : ((range p).filter fun v => form a b 1 v % p = 0) = {0} := by
        ext v
        simp only [mem_filter, mem_range, mem_singleton, form, one_pow, mul_one]
        constructor
        · rintro ⟨hv, hmod⟩
          have hdvd : p ∣ a + b * v ^ 2 := Nat.dvd_of_mod_eq_zero hmod
          have hbv : p ∣ b * v ^ 2 := (Nat.dvd_add_right hpa).mp hdvd
          have hv2 : p ∣ v ^ 2 := (hp.dvd_mul.mp hbv).resolve_left hpb
          have hpv : p ∣ v := hp.dvd_of_dvd_pow hv2
          exact Nat.eq_zero_of_dvd_of_lt hpv hv
        · rintro rfl
          exact ⟨hp.pos, by simpa using Nat.mod_eq_zero_of_dvd hpa⟩
      simp [roots, hsing, hq0]
    · by_cases h2 : p = 2
      · subst p
        have hq0 : quadChar a b 2 = 0 := quadChar_eq_zero_of_not_coprime (fun hc => by
          have h24 : 2 ∣ 4 * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) a) b
          have := Nat.dvd_gcd (dvd_refl 2) h24
          rw [hc] at this
          omega)
        have ha1 : a % 2 = 1 := by omega
        have hb1 : b % 2 = 1 := by omega
        have hsing : ((range 2).filter fun v => form a b 1 v % 2 = 0) = {1} := by
          ext v
          simp only [mem_filter, mem_range, mem_singleton, form, one_pow, mul_one]
          constructor
          · rintro ⟨hv, hmod⟩
            interval_cases v <;> omega
          · rintro rfl
            exact ⟨by decide, by omega⟩
        simp [roots, hsing, hq0]
      · have : Fact p.Prime := ⟨hp⟩
        have hb0 : (b : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hpb
        have he (v : ℕ) : form a b 1 v % p = 0 ↔ (b : ZMod p) * (v : ZMod p) ^ 2 = -(a : ZMod p) := by
          rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
          simp only [form, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, one_pow, mul_one]
          rw [add_comm, ← eq_neg_iff_add_eq_zero]
        rw [roots, ← sum_boole, quadChar_prime h2 hpa hpb]
        simp_rw [he]
        rw [FiDiag.rangeZ (fun v : ZMod p => if (b : ZMod p) * v ^ 2 = -(a : ZMod p) then (1 : ℤ) else 0),
          FiDiag.sqCount (lt_of_le_of_ne hp.two_le (Ne.symm h2)) (b : ZMod p) (-(a : ZMod p)) hb0]
        simp [legendreSym, neg_mul]

theorem factor_eq {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    factor a b p =
      if p ∣ b then 1 + 1 / ((p : ℝ) - 1) else 1 - (quadChar a b p : ℝ) / ((p : ℝ) - 1) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hr := roots_eq ha hb hab hp
  rw [factor]
  split_ifs with hpb
  · rw [ite_eq_left hpb] at hr
    have hr' : (roots a b p : ℝ) = 0 := by exact_mod_cast hr
    rw [hr']
    field_simp
    ring
  · rw [ite_eq_right hpb] at hr
    have hr' : (roots a b p : ℝ) = (quadChar a b p : ℝ) + 1 := by exact_mod_cast hr
    rw [hr']
    field_simp
    ring

theorem factor_lower {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    1 / 2 ≤ factor a b p := by
  rw [factor_eq ha hb hab hp]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hd : 0 < (p : ℝ) - 1 := by linarith
  split_ifs with hpb
  · have : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) := by positivity
    linarith
  · by_cases ht : p = 2
    · subst p
      have hq0 : quadChar a b 2 = 0 := quadChar_eq_zero_of_not_coprime (fun hc => by
        have h24 : 2 ∣ 4 * a * b := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) a) b
        have := Nat.dvd_gcd (dvd_refl 2) h24
        rw [hc] at this
        omega)
      rw [hq0]
      norm_num
    · have hp3 : (3 : ℝ) ≤ p := by
        exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
      rcases quadChar_values a b p with h | h | h <;> rw [h] <;> push_cast <;> field_simp <;> linarith

theorem factor_pos {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hp : p.Prime) :
    0 < factor a b p :=
  lt_of_lt_of_le (by norm_num) (factor_lower ha hb hab hp)

def logFactor (a b n : ℕ) : ℝ := if n.Prime then Real.log (factor a b n) else 0

lemma factor_remainder {a b p : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hp4 : 4 ≤ p) (hpb : b < p) :
    |logFactor a b p + signedRecip a b p| ≤ 4 * (1 / (p : ℝ) ^ 2) := by
  by_cases h : p.Prime
  · have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp4
    have h₀ : (0 : ℝ) < p := by linarith
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    have h₂ : 0 < (p : ℝ) - 2 := by linarith
    have hnd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt hb hpb
    have hfeq : factor a b p = 1 - (quadChar a b p : ℝ) / ((p : ℝ) - 1) := by
      rw [factor_eq ha hb hab h, ite_eq_right hnd]
    rw [logFactor, signedRecip, ite_eq_left h, ite_eq_left h, abs_le]
    constructor
    · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos (factor_pos ha hb hab h)) _)
      rw [hfeq]
      rcases quadChar_values a b p with hq | hq | hq <;> rw [hq] <;> push_cast
      · simp
      · rw [show 1 - 1 / ((p : ℝ) - 1) = (p - 2 : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
      · rw [show 1 - -1 / ((p : ℝ) - 1) = (p : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
    · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos (factor_pos ha hb hab h)) _) ?_
      rw [hfeq]
      rcases quadChar_values a b p with hq | hq | hq <;> rw [hq] <;> push_cast <;> field_simp <;> nlinarith
  · simp [logFactor, signedRecip, h]

theorem logFactor_limit {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ∃ L : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), logFactor a b n) atTop (𝓝 L) := by
  have hs : Summable (fun n => logFactor a b n + signedRecip a b n) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 4
      ).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop (max 4 (b + 1))] with n hn
    rw [Real.norm_eq_abs]
    exact factor_remainder ha hb hab (le_trans (le_max_left _ _) hn)
      (Nat.lt_of_succ_le (le_trans (le_max_right _ _) hn))
  obtain ⟨L, hL⟩ := signedRecip_limit ha hb
  have ht := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (ht.sub hL).congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [Function.comp_apply, sum_add_distrib, add_sub_cancel_right]

lemma prime_range (N : ℕ) : (range (N + 1)).filter Nat.Prime =
    (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ 1) := by
  ext p
  simp only [mem_filter, mem_range, mem_Icc]
  constructor
  · rintro ⟨hn, hp⟩
    exact ⟨⟨hp.two_le, by omega⟩, hp, fun h => hp.ne_one (Nat.dvd_one.mp h)⟩
  · rintro ⟨⟨_, hn⟩, hp, _⟩
    exact ⟨by omega, hp⟩

theorem psi_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    0 < psi a b 1 ∧ Tendsto (trunc a b 1) atTop (𝓝 (psi a b 1)) := by
  obtain ⟨L, hL⟩ := logFactor_limit ha hb hab
  have ht : Tendsto (trunc a b 1) atTop (𝓝 (Real.exp L)) := by
    refine hL.rexp.congr' (Eventually.of_forall fun N => ?_)
    rw [Real.exp_sum, trunc, ← prime_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [logFactor, hp, Real.exp_log (factor_pos ha hb hab hp)]
    · simp [logFactor, hp]
  rw [psi, ht.limUnder_eq]
  exact ⟨Real.exp_pos _, ht⟩

def deleted (a b q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, factor a b p

lemma deleted_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (q : ℕ) :
    0 < deleted a b q :=
  prod_pos fun _ hp => factor_pos ha hb hab (Nat.prime_of_mem_primeFactors hp)

theorem trunc_mul_deleted {a b q N : ℕ} (hq : 1 ≤ q) (hN : q ≤ N) :
    trunc a b q N * deleted a b q = trunc a b 1 N := by
  let S := (range (N + 1)).filter Nat.Prime
  have hq' : S.filter (fun p => ¬ p ∣ q) = (Icc 2 N).filter (fun p => p.Prime ∧ ¬ p ∣ q) := by
    ext p
    simp only [S, mem_filter, mem_range, mem_Icc]
    exact ⟨fun ⟨⟨h, hp⟩, hn⟩ => ⟨⟨hp.two_le, by omega⟩, hp, hn⟩,
      fun ⟨⟨_, h⟩, hp, hn⟩ => ⟨⟨by omega, hp⟩, hn⟩⟩
  have hd : S.filter (fun p => p ∣ q) = q.primeFactors := by
    ext p
    simp only [S, mem_filter, mem_range, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, hp⟩, h⟩ => ⟨hp, h, by omega⟩,
      fun ⟨hp, h, _⟩ => ⟨⟨Nat.lt_succ_of_le ((Nat.le_of_dvd hq h).trans hN), hp⟩, h⟩⟩
  rw [trunc, deleted, trunc, ← hq', ← hd, mul_comm, prod_filter_mul_prod_filter_not,
    ← prime_range]

theorem psi_formula {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 1 ≤ q) :
    psi a b q = psi a b 1 / deleted a b q ∧ Tendsto (trunc a b q) atTop (𝓝 (psi a b q)) := by
  have ht : Tendsto (trunc a b q) atTop (𝓝 (psi a b 1 / deleted a b q)) := by
    refine ((psi_one ha hb hab).2.div_const (deleted a b q)).congr' ?_
    filter_upwards [eventually_ge_atTop q] with N hN
    exact (div_eq_iff (deleted_pos ha hb hab q).ne').mpr (trunc_mul_deleted hq hN).symm
  exact ⟨ht.limUnder_eq, tendsto_nhds_limUnder ⟨_, ht⟩⟩

theorem psi_pos {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 1 ≤ q) :
    0 < psi a b q := by
  rw [(psi_formula ha hb hab hq).1]
  exact div_pos (psi_one ha hb hab).1 (deleted_pos ha hb hab q)

theorem psi_le {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 1 ≤ q) :
    psi a b q ≤ psi a b 1 * tau q := by
  have h : 1 ≤ tau q * deleted a b q := by
    unfold deleted tau
    rw [Nat.card_divisors (by omega : q ≠ 0), Nat.cast_prod, ← prod_mul_distrib]
    refine one_le_prod₀ fun p hp => ?_
    obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have ht : (2 : ℝ) ≤ (↑(q.factorization p + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hp'.factorization_pos_of_dvd hn hd)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2))
      (mul_le_mul ht (factor_lower ha hb hab hp') (by norm_num) (by positivity))
  rw [(psi_formula ha hb hab hq).1, div_le_iff₀ (deleted_pos ha hb hab q), mul_assoc]
  exact le_mul_of_one_le_right (psi_one ha hb hab).1.le h

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
