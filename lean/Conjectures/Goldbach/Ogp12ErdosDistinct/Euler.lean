import Conjectures.Goldbach.Ogp12ErdosDistinct.PrimeBalance
import Conjectures.QuadraticPrimes.FiDiagonalFormLocalAndClasses

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology
noncomputable section

theorem roots_eq {p : ℕ} (hp : p.Prime) : (roots p : ℤ) = ZMod.χ₄ p + 1 := by
  by_cases ht : p = 2
  · subst p
    rw [show roots 2 = 1 by decide, ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  have : Fact p.Prime := ⟨hp⟩
  have he (v : ℕ) : form 1 v % p = 0 ↔ (1 : ZMod p) * (v : ZMod p) ^ 2 = -1 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    simp only [form, Nat.cast_add, Nat.cast_one, Nat.cast_pow, one_pow, one_mul]
    rw [add_comm, ← eq_neg_iff_add_eq_zero]
  rw [roots, ← sum_boole, ← legendreSym.at_neg_one ht]
  simp_rw [he]
  rw [FiDiag.rangeZ (fun v : ZMod p => if 1 * v ^ 2 = -1 then (1 : ℤ) else 0),
    FiDiag.sqCount (lt_of_le_of_ne hp.two_le (Ne.symm ht)) _ _ one_ne_zero]
  simp [legendreSym]

theorem factor_eq {p : ℕ} (hp : p.Prime) :
    factor p = 1 - (ZMod.χ₄ p : ℝ) / (p - 1 : ℝ) := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr : (roots p : ℝ) = (ZMod.χ₄ p : ℝ) + 1 := by exact_mod_cast roots_eq hp
  rw [factor, hr]
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  ring

theorem factor_lower {p : ℕ} (hp : p.Prime) : 1 / 2 ≤ factor p := by
  rw [factor_eq hp, ZMod.χ₄_nat_eq_if_mod_four]
  by_cases ht : p = 2
  · subst p; norm_num
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
  have hd : 0 < (p : ℝ) - 1 := by linarith
  split_ifs <;> push_cast <;> field_simp <;> linarith

theorem factor_pos {p : ℕ} (hp : p.Prime) : 0 < factor p :=
  lt_of_lt_of_le (by norm_num) (factor_lower hp)

def logFactor (n : ℕ) : ℝ := if n.Prime then Real.log (factor n) else 0

lemma factor_remainder {p : ℕ} (hp : 4 ≤ p) :
    |logFactor p + signedRecip p| ≤ 4 * (1 / (p : ℝ) ^ 2) := by
  by_cases h : p.Prime
  · have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
    have h₀ : (0 : ℝ) < p := by linarith
    have h₁ : 0 < (p : ℝ) - 1 := by linarith
    have h₂ : 0 < (p : ℝ) - 2 := by linarith
    rw [logFactor, signedRecip, ite_eq_left h, ite_eq_left h, abs_le]
    constructor
    · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos (factor_pos h)) _)
      rw [factor_eq h, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast
      · simp
      · rw [show 1 - 1 / ((p : ℝ) - 1) = (p - 2 : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
      · rw [show 1 - -1 / ((p : ℝ) - 1) = (p : ℝ) / (p - 1) by field_simp; ring]
        field_simp
        nlinarith
    · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos (factor_pos h)) _) ?_
      rw [factor_eq h, ZMod.χ₄_nat_eq_if_mod_four]
      split_ifs <;> push_cast <;> field_simp <;> nlinarith
  · simp [logFactor, signedRecip, h]

theorem logFactor_limit : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), logFactor n)
    atTop (𝓝 b) := by
  have hs : Summable (fun n => logFactor n + signedRecip n) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 4
      ).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    rw [Real.norm_eq_abs]
    exact factor_remainder hn
  obtain ⟨b, hb⟩ := signedRecip_limit
  have ht := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (ht.sub hb).congr' (Eventually.of_forall fun N => ?_)⟩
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

theorem psi_one : 0 < psi 1 ∧ Tendsto (trunc 1) atTop (𝓝 (psi 1)) := by
  obtain ⟨b, hb⟩ := logFactor_limit
  have ht : Tendsto (trunc 1) atTop (𝓝 (Real.exp b)) := by
    refine hb.rexp.congr' (Eventually.of_forall fun N => ?_)
    rw [Real.exp_sum, trunc, ← prime_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [logFactor, hp, Real.exp_log (factor_pos hp)]
    · simp [logFactor, hp]
  rw [psi, ht.limUnder_eq]
  exact ⟨Real.exp_pos _, ht⟩

def deleted (q : ℕ) : ℝ := ∏ p ∈ q.primeFactors, factor p

lemma deleted_pos (q : ℕ) : 0 < deleted q :=
  prod_pos fun _ hp => factor_pos (Nat.prime_of_mem_primeFactors hp)

theorem trunc_mul_deleted {q N : ℕ} (hq : 1 ≤ q) (hN : q ≤ N) :
    trunc q N * deleted q = trunc 1 N := by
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

theorem psi_formula {q : ℕ} (hq : 1 ≤ q) :
    psi q = psi 1 / deleted q ∧ Tendsto (trunc q) atTop (𝓝 (psi q)) := by
  have ht : Tendsto (trunc q) atTop (𝓝 (psi 1 / deleted q)) := by
    refine (psi_one.2.div_const (deleted q)).congr' ?_
    filter_upwards [eventually_ge_atTop q] with N hN
    exact (div_eq_iff (deleted_pos q).ne').mpr (trunc_mul_deleted hq hN).symm
  exact ⟨ht.limUnder_eq, tendsto_nhds_limUnder ⟨_, ht⟩⟩

theorem psi_pos {q : ℕ} (hq : 1 ≤ q) : 0 < psi q := by
  rw [(psi_formula hq).1]
  exact div_pos psi_one.1 (deleted_pos q)

theorem psi_le {q : ℕ} (hq : 1 ≤ q) : psi q ≤ psi 1 * tau q := by
  have h : 1 ≤ tau q * deleted q := by
    unfold deleted tau
    rw [Nat.card_divisors (by omega : q ≠ 0), Nat.cast_prod, ← prod_mul_distrib]
    refine one_le_prod₀ fun p hp => ?_
    obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have ht : (2 : ℝ) ≤ (↑(q.factorization p + 1) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (hp'.factorization_pos_of_dvd hn hd)
    exact le_trans (by norm_num : (1 : ℝ) ≤ 2 * (1 / 2))
      (mul_le_mul ht (factor_lower hp') (by norm_num) (by positivity))
  rw [(psi_formula hq).1, div_le_iff₀ (deleted_pos q), mul_assoc]
  exact le_mul_of_one_le_right psi_one.1.le h

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
