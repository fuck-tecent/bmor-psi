import Mathlib
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFIDispersionTypeI2h

/-!
# Type I Dispersion Core (Part 2i): Final Assembly of `fixedZJacobiCancellation`

Assembles the full fixed-`z` separated Jacobi cancellation theorem
`fixedZJacobiCancellation : FixedZJacobiCancellationProp` for all
`X^(25/100) <= M <= X^(46/100)` by combining:
1. Elementary divisor and square-divisor tails (`sum_tau_detIm_gt_T_le`,
   `sum_pairs_small_detIm_tau_le`, `sum_pairs_two_pow_detIm_tau_le`,
   `sum_pairs_sq_dvd_qOdd_tau_le`, `sum_pairs_re_dvd_tau_le`, and `sum_pairs_k_sq_tau_quot_le`).
2. Direct Regime A bound (`regimeA_fixedZ_single_w1_le`).
3. Swapped decomposition (`swapped_divisor_decomp`) splitting into:
   - Regime C (`regimeC_fixedZ_single_w1_le`), and
   - Regime B (`regimeB_fixedZ_total_le`, using Polya-Vinogradov + Heath-Brown quadratic large sieve).
4. Explicit polylog parameter calibration proving the bound
   `M^2 / ((boxP1 X)^2 * (log X)^10)` for all sufficiently large `X`.
-/

open scoped BigOperators Classical

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-! ## Section 1: Elementary Tails and Pointwise Weight Bounds -/

/-- Tail for the `k > B_sq` square-divisor term in `swapped_divisor_decomp`:
`sum_{w1, w2} sum_{B_sq < k, k^2 | q_odd} tau(q_odd / k^2) <= 1152 * M^2 * (log(2M) + 1)^2 / B_sq`. -/
private lemma sum_pairs_k_sq_tau_quot_le {M B_sq : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B_sq) :
    (∑ w₁ ∈ primaryPrimitiveSet M,
      ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
          ((q_odd / k ^ 2).divisors.card : ℝ)) ≤
      1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (2 * (M : ℝ)) + 1 := by
    have h1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith
    linarith [Real.log_nonneg h1]
  have hper_w1 : ∀ w₁ ∈ primaryPrimitiveSet M,
      (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
        ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
          ((q_odd / k ^ 2).divisors.card : ℝ)) ≤
      72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) := by
    intro w₁ hw₁
    have hstep1 : ∀ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        (let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
         ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
           ((q_odd / k ^ 2).divisors.card : ℝ)) ≤
        ∑ k ∈ Finset.Icc (B_sq + 1) (2 * M),
          if k ^ 2 ∣ (detIm w₁ w₂).natAbs then
            (((detIm w₁ w₂).natAbs / k ^ 2).divisors.card : ℝ) else 0 := by
      intro w₂ hw₂
      dsimp only
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
      set q := (detIm w₁ w₂).natAbs
      set q_odd := q / 2 ^ (q.factorization 2)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hq_le : q ≤ 2 * M := detIm_natAbs_le_two_mul hw₁ hw₂M
      have hqo_le : q_odd ≤ 2 * M := (Nat.div_le_self _ _).trans hq_le
      have hsub : (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd) ⊆
          (Finset.Icc (B_sq + 1) (2 * M)).filter (fun k => k ^ 2 ∣ q) := by
        intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkI, hkd⟩
        rcases Finset.mem_Icc.mp hkI with ⟨h1, h2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2.trans hqo_le⟩,
          dvd_trans hkd (Nat.ordCompl_dvd q 2)⟩
      rw [← Finset.sum_filter]
      refine (Finset.sum_le_sum fun k hk => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _)
      rcases Finset.mem_filter.mp hk with ⟨hkI, hkd⟩
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hkI).1; omega
      have hkq_dvd : k ^ 2 ∣ q := dvd_trans hkd (Nat.ordCompl_dvd q 2)
      have hqdiv_pos : 0 < q / k ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hkq_dvd) (by positivity)
      have hdiv_dvd : q_odd / k ^ 2 ∣ q / k ^ 2 := by
        refine ⟨2 ^ (q.factorization 2), ?_⟩
        have hmul : k ^ 2 * (q / k ^ 2) = k ^ 2 * ((q_odd / k ^ 2) * 2 ^ (q.factorization 2)) := by
          rw [Nat.mul_div_cancel' hkq_dvd]
          calc q = q_odd * 2 ^ (q.factorization 2) := by
                rw [mul_comm]; exact (Nat.mul_div_cancel' (Nat.ordProj_dvd q 2)).symm
            _ = (k ^ 2 * (q_odd / k ^ 2)) * 2 ^ (q.factorization 2) := by rw [Nat.mul_div_cancel' hkd]
            _ = k ^ 2 * ((q_odd / k ^ 2) * 2 ^ (q.factorization 2)) := by ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < k ^ 2) hmul
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hdiv_dvd)
    refine (Finset.sum_le_sum hstep1).trans ?_
    rw [Finset.sum_comm]
    have hper_k : ∀ k ∈ Finset.Icc (B_sq + 1) (2 * M),
        (∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if k ^ 2 ∣ (detIm w₁ w₂).natAbs then (((detIm w₁ w₂).natAbs / k ^ 2).divisors.card : ℝ) else 0) ≤
        36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by
      intro k hk
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      rw [← Finset.sum_filter]
      have hf_eq : ((primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0)).filter
            (fun w₂ => k ^ 2 ∣ (detIm w₁ w₂).natAbs) =
          (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ k ^ 2 ∣ (detIm w₁ w₂).natAbs) := by
        ext w₂; simp only [Finset.mem_filter]; tauto
      rw [hf_eq]
      have hbd := sum_w2_dvd_detIm_tau_quot_le hM (Nat.one_le_pow 2 k (by omega)) hw₁
      have hcast : ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) ^ 2 := by push_cast; ring
      rw [hcast] at hbd
      calc _ ≤ 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / ((k : ℝ) ^ 2) := hbd
        _ = 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 * ((1 : ℝ) / ((k : ℝ) ^ 2)) := by ring
    refine (Finset.sum_le_sum hper_k).trans ?_
    rw [← Finset.mul_sum]
    calc 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 *
          (∑ k ∈ Finset.Icc (B_sq + 1) (2 * M), (1 : ℝ) / ((k : ℝ) ^ 2))
        ≤ 36 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 * (2 / (B_sq : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_succ_le hB) (by positivity)
      _ = 72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) := by ring
  refine (Finset.sum_le_sum hper_w1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcardW : ((primaryPrimitiveSet M).card : ℝ) ≤ 16 * (M : ℝ) := by
    exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
  calc ((primaryPrimitiveSet M).card : ℝ) * (72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ))
      ≤ (16 * (M : ℝ)) * (72 * (M : ℝ) * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ)) :=
        mul_le_mul_of_nonneg_right hcardW (by positivity)
    _ = 1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) := by ring

/-- Pointwise bound `<= 4 * (log G₀ + 1)^2` on the nonnegative common weight
`normBoxF w₁ * normBoxF w₂ * dispC8 w₁ w₂ * ∑_{g | q_odd, Sqf g, g <= G₀} 1 / phi(g)`. -/
private lemma common_weight_abs_le {X z₀ H G₀ M : ℕ}
    (hX : 100000 ≤ X) (hG₀ : 1 ≤ G₀) (z : ℝ × ℝ)
    {w₁ w₂ : GaussianInt} (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (q_odd : ℕ) :
    let W0 := normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
      (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ))
    0 ≤ W0 ∧ W0 ≤ 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 := by
  dsimp only
  have hpri₁ : IsPrimary w₁ := (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
  have hpri₂ : IsPrimary w₂ := (mem_primaryPrimitiveSet_iff.mp hw₂).2.2.1
  have h1_nn := normBoxF_nonneg X z₀ H z w₁
  have h2_nn := normBoxF_nonneg X z₀ H z w₂
  have hc_nn := dispC8_nonneg w₁ w₂
  have hg_nn : 0 ≤ ∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨by positivity, ?_⟩
  have h1_le := normBoxF_le_one (z₀ := z₀) (H := H) hX z w₁
  have h2_le := normBoxF_le_one (z₀ := z₀) (H := H) hX z w₂
  have hc_le := dispC8_le_four hpri₁ hpri₂
  have hg_le := sum_divisors_inv_totient_le (q_odd := q_odd) hG₀
  have h12 : normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ ≤ 1 := by nlinarith
  have h12c : normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ ≤ 4 := by nlinarith
  calc normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
        (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ))
      ≤ 4 * (Real.log (G₀ : ℝ) + 1) ^ 2 :=
        mul_le_mul h12c hg_le hg_nn (by norm_num)

/-- Pointwise bound on `|∑_{d | q_odd, P d} (lam2 / d)| <= q_odd.divisors.card`. -/
private lemma abs_jacobi_divisors_sum_le (a : ℤ) (q_odd : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    |∑ d ∈ q_odd.divisors.filter P, (jacobiSym a d : ℝ)| ≤ (q_odd.divisors.card : ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => abs_jacobiSym_le_one a d).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (Finset.filter_subset P q_odd.divisors)

/-- Pointwise bound on `|spin * ∑_{s <= B_sq} ∑_{k <= B_sq} mu(k) * ∑_{r_sf in R s} ...| <= B_sq^2 * tau(q_odd)`. -/
private lemma abs_swapped_inner_le {B_sq q_odd : ℕ} (hqo1 : 1 ≤ q_odd)
    (w₁ w₂ : GaussianInt) (R : ℕ → Finset ℕ) :
    |((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)) *
      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ R s,
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
      (B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ) := by
  have hspin1 : |(quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    have hq : |(quadrantSpinSign w₁ w₂ : ℝ)| ≤ 1 := by
      rw [quadrantSpinSign_eq_ite]; split_ifs <;> norm_num
    have hg1 : |(gSpin w₁ : ℝ)| ≤ 1 := by unfold gSpin; exact abs_jacobiSym_le_one _ _
    have hg2 : |(gSpin w₂ : ℝ)| ≤ 1 := by unfold gSpin; exact abs_jacobiSym_le_one _ _
    have hm1 := mul_le_mul hq hg1 (abs_nonneg _) (by norm_num)
    have hm2 := mul_le_mul hm1 hg2 (abs_nonneg _) (by norm_num)
    linarith
  rw [abs_mul]
  refine (mul_le_mul hspin1 (le_refl _) (abs_nonneg _) (by norm_num)).trans ?_
  rw [one_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hper_s : ∀ s ∈ oddIcc B_sq,
      |∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ R s, if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
          (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
      (B_sq : ℝ) * (q_odd.divisors.card : ℝ) := fun s _ => by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper_k : ∀ k ∈ oddSqf B_sq,
        |(ArithmeticFunction.moebius k : ℝ) *
          ∑ r_sf ∈ R s, if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
        (q_odd.divisors.card : ℝ) := fun k _ => by
      rw [abs_mul]
      refine (mul_le_mul (typeI_abs_moebius_le_one k) (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _) (by norm_num)).trans ?_
      rw [one_mul]
      have hterm : ∀ r_sf ∈ R s,
          |if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0| ≤
          if r_sf ∈ q_odd.divisors then (1 : ℝ) else 0 := fun r_sf _ => by
        by_cases hd : (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd
        · have hr_dvd : r_sf ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hd
          rw [ite_eq_left hd, ite_eq_left (Nat.mem_divisors.mpr ⟨hr_dvd, by omega⟩)]
          exact abs_jacobiSym_le_one _ _
        · rw [ite_eq_right hd, abs_zero]; split_ifs <;> norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : (R s).filter (fun r_sf => r_sf ∈ q_odd.divisors) ⊆ q_odd.divisors :=
        fun r hr => (Finset.mem_filter.mp hr).2
      exact_mod_cast Finset.card_le_card hsub
    refine (Finset.sum_le_sum hper_k).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((oddSqf B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
      have hsub : oddSqf B_sq ⊆ Finset.Icc 1 B_sq := fun x hx => by
        unfold oddSqf at hx; simp only [Finset.mem_filter] at hx; exact hx.1
      exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    exact mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hper_s).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((oddIcc B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
    exact_mod_cast (Finset.card_le_card (Finset.filter_subset Odd (Finset.Icc 1 B_sq))).trans
      (by rw [Nat.card_Icc]; omega)
  calc ((oddIcc B_sq).card : ℝ) * ((B_sq : ℝ) * (q_odd.divisors.card : ℝ))
      ≤ (B_sq : ℝ) * ((B_sq : ℝ) * (q_odd.divisors.card : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ) := by ring

/-- If `w₁, w₂` share no common real-part divisor `> B_re`, then every odd squarefree divisor
`r | q_odd` automatically satisfies `gcd(r, |w₁.re|) <= B_re`. -/
private lemma gcd_le_of_no_common_re_dvd {M B_re r : ℕ} {w₁ w₂ : GaussianInt}
    (hw₁ : w₁ ∈ primaryPrimitiveSet M) (hw₂ : w₂ ∈ primaryPrimitiveSet M)
    (hdet : detIm w₁ w₂ ≠ 0)
    (hno : ¬ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs)
    (hr1 : 1 ≤ r) (hr_odd : Odd r) (hr_sqf : Squarefree r)
    (hr_dvd : r ∣ (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) :
    Nat.gcd r w₁.re.natAbs ≤ B_re := by
  have hsp := jacobiSym_canonicalLam2_dvd_split hw₁ hw₂ hdet hr1 hr_odd hr_sqf hr_dvd
  by_contra hgt
  exact hno ⟨Nat.gcd r w₁.re.natAbs, by omega, hsp.2.1, hsp.2.2.1⟩

/-- If `dispC8 w₁ w₂ != 0` for primary `w₁, w₂`, then `(w₁.re : ZMod 8) = (w₂.re : ZMod 8)`. -/
private lemma re_zmod8_eq_of_dispC8_ne_zero {w₁ w₂ : GaussianInt}
    (hpri₁ : IsPrimary w₁) (hpri₂ : IsPrimary w₂) (hne : dispC8 w₁ w₂ ≠ 0) :
    (w₁.re : ZMod 8) = (w₂.re : ZMod 8) := by
  unfold dispC8 at hne
  rw [c8_count_primary hpri₁ hpri₂] at hne
  by_contra h
  rw [ite_eq_right (fun hc => h hc.1)] at hne
  exact hne rfl

/-! ## Section 2: Master Non-Asymptotic Decomposition -/

set_option maxHeartbeats 800000 in
/-- **Master Non-Asymptotic Decomposition**:
bounds the normalized fixed-`z` separated `d >= 2` Jacobi sum (with `tau(q_odd) <= T_tau`)
by the explicit sum of all tails, add-backs, Regime A, Regime C, and Regime B bounds. -/
theorem fixedZ_normalized_master_le :
    ∃ C_qls > 0, ∀ (X z₀ H G₀ M T_τ E_2 B_re B_sq R_small R_cut T_B D₀ L_sq K_prim : ℕ),
      100000 ≤ X → 1 ≤ M → 1 ≤ G₀ → 1 ≤ T_τ → 1 ≤ E_2 → 1 ≤ B_re → 1 ≤ B_sq →
      1 ≤ R_small → 1 ≤ R_cut → 1 ≤ T_B → 1 ≤ D₀ → 1 ≤ L_sq → L_sq ≤ Nat.sqrt (2 * M) →
      1 ≤ K_prim → B_sq ^ 2 * R_small ≤ R_cut → D₀ * (B_re * B_sq ^ 2) ≤ R_small →
      ∀ z : ℝ × ℝ, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
        let L : ℕ := Nat.sqrt (2 * M)
        let L_f : ℕ := 2 * L + 2
        let N : ℕ := gridCount L L_sq
        let D_max : ℕ := 2 * M / R_cut
        let e_max : ℕ := Nat.log 2 E_2
        let Q_max : ℕ := 2 ^ (e_max + 4) * G₀ * B_re * K_prim
        let q_im_max : ℕ := 2 ^ (e_max + 3) * G₀ * B_sq ^ 4 * R_small ^ 2
        let D_mid : ℕ := max 1 (Nat.floor ((M : ℝ) ^ ((1 : ℝ) / 5)))
        let R_min : ℕ := R_small / (B_re * B_sq ^ 2)
        let B_pv_max : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) * (2 * (L : ℝ) + 1) / ((R_min : ℝ) / 2) +
              16 * (T_B : ℝ) ^ 2 * (D_mid : ℝ) * (Real.log ((2 * (R_cut : ℝ) + 2) ^ 2) + 2))
        let K_max : ℝ := ((L : ℝ) * (2 * (R_cut : ℝ) + 2)) ^ ((1 : ℝ) / 1000)
        let B_qls_max : ℝ :=
          8 * (T_B : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R_cut : ℝ)) ^ 2 +
              48 * (R_cut : ℝ) * ((L_f : ℝ) + 12 * (R_cut : ℝ))) +
          4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * (T_B : ℝ) *
            ((D₀ : ℝ) / ((R_min : ℝ) / 2) +
              4 * C_qls * K_max * (4 * (D₀ : ℝ) * (L : ℝ) / (D_mid : ℝ) +
                2 * ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ)))
        |∑ w₁ ∈ primaryPrimitiveSet M,
          ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            let q := (detIm w₁ w₂).natAbs
            let q_odd := q / 2 ^ (q.factorization 2)
            if q_odd.divisors.card ≤ T_τ then
              normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
                (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
                (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                  (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
            else 0| ≤
          4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
            (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) +
             (2 + 2 * (B_sq : ℝ) ^ 2) *
               (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
                2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) +
             1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) +
             2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) +
             1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) +
             (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ))) +
          16 * (M : ℝ) *
            (4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
                (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
             4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
             4 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (18 * (4 * (L : ℝ) * (L_sq : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 1) + 2 * (D_max : ℝ))) +
             4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) +
             8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 * ((N : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
              ((Q_max : ℝ) ^ 2 *
                (4 * ((L_sq : ℝ) + 1) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) +
                  (D_max : ℝ) * Real.sqrt (D_max : ℝ) * (Real.log ((D_max + 1 : ℕ) : ℝ) + 2) ^ 2) +
               (L_sq : ℝ) * (Q_max : ℝ) * (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1))) +
          16 * (M : ℝ) *
            (4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (L : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
                (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
               18 * Real.sqrt ((L : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
             8 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
              (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
              (8 * (L : ℝ) * (q_im_max : ℝ) * ((Nat.sqrt (2 * L) + 1 : ℕ) : ℝ) +
               8 * (N : ℝ) * (q_im_max : ℝ) * ((R_small : ℝ) ^ 2) * (L : ℝ) *
                 Real.sqrt (2 * (L : ℝ) * (R_small : ℝ)) *
                 (Real.log (2 * (L : ℝ) * (R_small : ℝ)) + 1) ^ 3)) +
          16 * ((e_max + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
            ((B_sq : ℝ) ^ 2 * (Real.log (B_sq : ℝ) + 1) ^ 4) *
            ((Nat.log 2 (R_cut + 1) + 1 : ℕ) : ℝ) *
            ((Real.log (B_re : ℝ) + 1) * (B_pv_max + B_qls_max) * (16 * (M : ℝ)) +
             (B_re : ℝ) * (288 * (M : ℝ) * (R_cut : ℝ))) := by
  obtain ⟨C_qls, hC_pos, hRegB_all⟩ := regimeB_fixedZ_total_le
  refine ⟨C_qls, hC_pos, fun X z₀ H G₀ M T_τ E_2 B_re B_sq R_small R_cut T_B D₀ L_sq K_prim
      hX hM hG₀ hTτ hE hBre hBsq hRs hR hTB hD₀ hLsq hLsq_le hK hprod_le hRmin_ge z hz => ?_⟩
  dsimp only
  set W := primaryPrimitiveSet M
  set Cg : ℝ := 4 * (Real.log (G₀ : ℝ) + 1) ^ 2
  have hCg_nn : 0 ≤ Cg := by dsimp only [Cg]; positivity
  -- Helper shorthand for pair-level terms
  let W0 : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
    normBoxF X z₀ H z w₁ * normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
      (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ))
  let Ffull : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
    W0 w₁ w₂ * (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
      (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
  let FA : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
    W0 w₁ w₂ * (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
      Nat.gcd d w₁.re.natAbs ≤ B_re), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ))
  let FC : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
    W0 w₁ w₂ * ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ oddSqf (R_small - 1),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)
  let FB : GaussianInt → GaussianInt → ℝ := fun w₁ w₂ =>
    let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
    W0 w₁ w₂ * ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
        ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
            (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)
  let GoodP : GaussianInt → GaussianInt → Prop := fun w₁ w₂ =>
    E_2 * R_cut < (detIm w₁ w₂).natAbs ∧
    2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 ∧
    ¬ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs
  -- Define the target sum and the 3 clean Base sums
  set S_lhs : ℝ := ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
    if ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card ≤ T_τ then
      Ffull w₁ w₂ else 0
  set S_A_base : ℝ := ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
    detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2), FA w₁ w₂
  set S_C_base : ℝ := ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
    detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2), FC w₁ w₂
  set S_B_base : ℝ := ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
    detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2), FB w₁ w₂
  -- Step 1: Pointwise bound on `|S_lhs - (S_A_base + S_C_base + S_B_base)|`
  have hdiff_le : |S_lhs - (S_A_base + S_C_base + S_B_base)| ≤
      Cg * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_τ : ℝ) +
        (2 + 2 * (B_sq : ℝ) ^ 2) *
          (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
           2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) +
        1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) +
        2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) +
        1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (B_sq : ℝ) +
        (B_sq : ℝ) ^ 2 * (576 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (T_B : ℝ))) := by
    have hrew_base : ∀ (F : GaussianInt → GaussianInt → ℝ),
        (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          F w₁ w₂) =
        ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 then F w₁ w₂ else 0 := fun F => by
      refine Finset.sum_congr rfl fun w₁ _ => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext w₂; simp only [Finset.mem_filter]; tauto
    have hsub_eq : S_lhs - (S_A_base + S_C_base + S_B_base) =
        ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          ((if ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card ≤ T_τ then
              Ffull w₁ w₂ else 0) -
           (if 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2 then
              FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)) := by
      dsimp only [S_lhs, S_A_base, S_C_base, S_B_base]
      rw [hrew_base FA, hrew_base FC, hrew_base FB]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w₁ _ => Finset.sum_congr rfl fun w₂ _ => by split_ifs <;> ring
    rw [hsub_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun w₁ _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ w₁ ∈ W, ∀ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        let q := (detIm w₁ w₂).natAbs
        let q_odd := q / 2 ^ (q.factorization 2)
        |(if q_odd.divisors.card ≤ T_τ then Ffull w₁ w₂ else 0) -
         (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)| ≤
        Cg *
          ((if T_τ < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) +
           (2 + 2 * (B_sq : ℝ) ^ 2) *
             ((if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
              (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0)) +
           (if E_2 < 2 ^ (q.factorization 2) then (q_odd.divisors.card : ℝ) else 0) +
           (if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0) +
           (∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd), ((q_odd / k ^ 2).divisors.card : ℝ)) +
           (B_sq : ℝ) ^ 2 * (if T_B < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0)) := by
      intro w₁ hw₁ w₂ hw₂
      dsimp only
      rcases Finset.mem_filter.mp hw₂ with ⟨hw₂M, hdet⟩
      set q := (detIm w₁ w₂).natAbs
      set q_odd := q / 2 ^ (q.factorization 2)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hdet)
      have hqo1 : 1 ≤ q_odd := Nat.ordCompl_pos 2 (by omega)
      have hqo_odd : Odd q_odd := Nat.odd_iff.mpr (by
        have := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q ≠ 0); omega)
      have hW0 := common_weight_abs_le (z₀ := z₀) (H := H) hX hG₀ z hw₁ hw₂M q_odd
      have hW0_nn : 0 ≤ W0 w₁ w₂ := hW0.1
      have hW0_le : W0 w₁ w₂ ≤ Cg := hW0.2
      have hFfull_le : |Ffull w₁ w₂| ≤ Cg * (q_odd.divisors.card : ℝ) := by
        dsimp only [Ffull]; rw [abs_mul, abs_of_nonneg hW0_nn]
        exact mul_le_mul hW0_le (abs_jacobi_divisors_sum_le _ _ _) (abs_nonneg _) hCg_nn
      have hFA_le : |FA w₁ w₂| ≤ Cg * (q_odd.divisors.card : ℝ) := by
        dsimp only [FA]; rw [abs_mul, abs_of_nonneg hW0_nn]
        exact mul_le_mul hW0_le (abs_jacobi_divisors_sum_le _ _ _) (abs_nonneg _) hCg_nn
      have hFC_le : |FC w₁ w₂| ≤ Cg * ((B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ)) := by
        dsimp only [FC]; rw [abs_mul, abs_of_nonneg hW0_nn]
        exact mul_le_mul hW0_le (abs_swapped_inner_le hqo1 w₁ w₂ (fun _ => oddSqf (R_small - 1))) (abs_nonneg _) hCg_nn
      have hFB_le : |FB w₁ w₂| ≤ Cg * ((B_sq : ℝ) ^ 2 * (q_odd.divisors.card : ℝ)) := by
        dsimp only [FB]; rw [abs_mul, abs_of_nonneg hW0_nn]
        exact mul_le_mul hW0_le (abs_swapped_inner_le hqo1 w₁ w₂ (fun s =>
          (oddSqf ((R_cut - 1) / s ^ 2)).filter
            (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re))) (abs_nonneg _) hCg_nn
      -- Split: drop `q_odd.divisors.card ≤ T_τ` first
      have htri_tau : |(if q_odd.divisors.card ≤ T_τ then Ffull w₁ w₂ else 0) -
            (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)| ≤
          (if T_τ < q_odd.divisors.card then Cg * (q_odd.divisors.card : ℝ) else 0) +
          |Ffull w₁ w₂ - (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)| := by
        by_cases hτ : q_odd.divisors.card ≤ T_τ
        · rw [ite_eq_left hτ, ite_eq_right (by omega : ¬ T_τ < q_odd.divisors.card), zero_add]
        · rw [ite_eq_right hτ, ite_eq_left (by omega : T_τ < q_odd.divisors.card)]
          have hsub_id : (0 : ℝ) - (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0) =
              (-Ffull w₁ w₂) + (Ffull w₁ w₂ - (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)) := by ring
          rw [hsub_id]
          refine (abs_add_le _ _).trans ?_
          rw [abs_neg]
          exact add_le_add hFfull_le le_rfl
      refine htri_tau.trans ?_
      have hite_nn : ∀ {P : Prop} [Decidable P] {x : ℝ}, 0 ≤ x → 0 ≤ (if P then x else 0) :=
        fun {P} _ {_} hx => by
          by_cases h : P
          · rw [ite_eq_left h]; exact hx
          · rw [ite_eq_right h]
      -- Now bound `|Ffull w₁ w₂ - if 2^e <= E_2 then FA + FC + FB else 0|` by cases on `GoodP w₁ w₂`!
      have hcore : |Ffull w₁ w₂ - (if 2 ^ (q.factorization 2) ≤ E_2 then FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂ else 0)| ≤
          Cg * ((2 + 2 * (B_sq : ℝ) ^ 2) *
              ((if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
               (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0)) +
            (if E_2 < 2 ^ (q.factorization 2) then (q_odd.divisors.card : ℝ) else 0) +
            (if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0) +
            (∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd), ((q_odd / k ^ 2).divisors.card : ℝ)) +
            (B_sq : ℝ) ^ 2 * (if T_B < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0)) := by
        have ht1_nn : 0 ≤ (if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) := hite_nn (Nat.cast_nonneg _)
        have ht2_nn : 0 ≤ (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0) := hite_nn (Nat.cast_nonneg _)
        have ht3_nn : 0 ≤ (if E_2 < 2 ^ (q.factorization 2) then (q_odd.divisors.card : ℝ) else 0) := hite_nn (Nat.cast_nonneg _)
        have ht4_nn : 0 ≤ (if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0) := hite_nn (Nat.cast_nonneg _)
        have ht5_nn : 0 ≤ ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd), ((q_odd / k ^ 2).divisors.card : ℝ) :=
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
        have ht6_nn : 0 ≤ (B_sq : ℝ) ^ 2 * (if T_B < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) :=
          mul_nonneg (sq_nonneg _) (hite_nn (Nat.cast_nonneg _))
        by_cases he : 2 ^ (q.factorization 2) ≤ E_2
        · rw [ite_eq_left he]
          by_cases hgood : GoodP w₁ w₂
          · rcases hgood with ⟨hq_gt, _, hno_re⟩
            -- On `GoodP w₁ w₂`, either `W0 w₁ w₂ = 0` (trivially 0) or `swapped_divisor_decomp` applies!
            by_cases hW0_zero : W0 w₁ w₂ = 0
            · have hz : Ffull w₁ w₂ - (FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂) = 0 := by
                dsimp only [Ffull, FA, FC, FB]; rw [hW0_zero]; ring
              rw [hz, abs_zero]
              have hpos_pre : 0 ≤ (2 + 2 * (B_sq : ℝ) ^ 2) *
                  ((if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
                   (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0)) :=
                mul_nonneg (by positivity) (add_nonneg ht1_nn ht2_nn)
              exact mul_nonneg hCg_nn (by linarith)
            · have hnb1_ne : normBoxF X z₀ H z w₁ ≠ 0 := by
                intro h0; apply hW0_zero; dsimp only [W0]; rw [h0]; ring
              have hnb2_ne : normBoxF X z₀ H z w₂ ≠ 0 := by
                intro h0; apply hW0_zero; dsimp only [W0]; rw [h0]; ring
              have hc8_ne : dispC8 w₁ w₂ ≠ 0 := by
                intro h0; apply hW0_zero; dsimp only [W0]; rw [h0]; ring
              have hbf1_pos : 0 < boxDensityF X z₀ H w₁ z := by
                have hnn := boxDensityF_nonneg X z₀ H w₁ z
                rcases eq_or_lt_of_le hnn with h0 | hpos
                · exfalso; apply hnb1_ne; unfold normBoxF; rw [← h0, mul_zero]
                · exact hpos
              have hbf2_pos : 0 < boxDensityF X z₀ H w₂ z := by
                have hnn := boxDensityF_nonneg X z₀ H w₂ z
                rcases eq_or_lt_of_le hnn with h0 | hpos
                · exfalso; apply hnb2_ne; unfold normBoxF; rw [← h0, mul_zero]
                · exact hpos
              have hdot : 0 < dotRe w₁ w₂ := dotRe_pos_of_boxDensityF_pos hbf1_pos hbf2_pos
              have hre8 : (w₁.re : ZMod 8) = (w₂.re : ZMod 8) :=
                re_zmod8_eq_of_dispC8_ne_zero (mem_primaryPrimitiveSet_iff.mp hw₁).2.2.1
                  (mem_primaryPrimitiveSet_iff.mp hw₂M).2.2.1 hc8_ne
              -- Split `Ffull` into `FA` + swapped sum
              have hA_eq : (q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
                    Nat.gcd d w₁.re.natAbs ≤ B_re)) =
                  q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd) := by
                ext d; simp only [Finset.mem_filter]
                refine ⟨fun ⟨h1, h2, h3, h4, _⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4, ?_⟩⟩
                have hd_dvd := Nat.dvd_of_mem_divisors h1
                exact gcd_le_of_no_common_re_dvd hw₁ hw₂M hdet hno_re (by omega)
                  (hqo_odd.of_dvd_nat hd_dvd) h2 hd_dvd
              have hsplit_d :
                  (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d),
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) =
                  (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
                      Nat.gcd d w₁.re.natAbs ≤ B_re), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) +
                  (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ q_odd < d * R_cut),
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) := by
                rw [hA_eq, ← Finset.sum_filter_add_sum_filter_not
                  (q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d)) (fun d => d * R_cut ≤ q_odd)]
                congr 1
                · refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext d; simp only [Finset.mem_filter]; tauto
                · refine Finset.sum_congr ?_ fun _ _ => rfl
                  ext d; simp only [Finset.mem_filter, not_le]
                  exact ⟨fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩⟩
              -- Apply `swapped_divisor_decomp`
              have hsw := swapped_divisor_decomp hE hBsq hRs hR hprod_le hw₁ hw₂M hdet hdot hre8 he hq_gt
              dsimp only at hsw
              set spin := (quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ)
              set SB_raw := spin *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0
              set SB_filt := spin *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter
                      (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0
              -- Bound `|SB_raw - SB_filt| <= B_sq^2 * (if T_B < tau(q_odd) then tau(q_odd) else 0)`
              have hSB_diff : |SB_raw - SB_filt| ≤
                  (B_sq : ℝ) ^ 2 * (if T_B < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) := by
                by_cases hTB_le : q_odd.divisors.card ≤ T_B
                · rw [ite_eq_right (by omega : ¬ T_B < q_odd.divisors.card), mul_zero]
                  have heq_B : SB_raw = SB_filt := by
                    dsimp only [SB_raw, SB_filt]; congr 1
                    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
                    congr 1
                    have hsub_r : ((oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r ∧
                          r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re)) ⊆
                        (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r) := fun r hr => by
                      rcases Finset.mem_filter.mp hr with ⟨h1, h2, _, _⟩
                      exact Finset.mem_filter.mpr ⟨h1, h2⟩
                    symm
                    refine Finset.sum_subset hsub_r fun r hr hnot => ?_
                    by_cases hd : (s ^ 2 * k ^ 2 * r) ∣ q_odd
                    · exfalso; apply hnot
                      rcases Finset.mem_filter.mp hr with ⟨hr_sq, hRs_r⟩
                      have hr_sq' := hr_sq; unfold oddSqf at hr_sq'; simp only [Finset.mem_filter, Finset.mem_Icc] at hr_sq'
                      have hr_dvd : r ∣ q_odd := dvd_trans ⟨s ^ 2 * k ^ 2, by ring⟩ hd
                      have htau_r : r.divisors.card ≤ T_B :=
                        (Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega) hr_dvd)).trans hTB_le
                      have hgcd_r : Nat.gcd r w₁.re.natAbs ≤ B_re :=
                        gcd_le_of_no_common_re_dvd hw₁ hw₂M hdet hno_re hr_sq'.1.1 hr_sq'.2.1 hr_sq'.2.2 hr_dvd
                      exact Finset.mem_filter.mpr ⟨hr_sq, hRs_r, htau_r, hgcd_r⟩
                    · exact ite_eq_right hd
                  rw [heq_B, sub_self, abs_zero]
                · rw [ite_eq_left (by omega : T_B < q_odd.divisors.card)]
                  have hsub_B : SB_raw - SB_filt = spin *
                      ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                        ∑ r_sf ∈ (oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r ∧
                            ¬ (r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re)),
                          if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                            (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0 := by
                    dsimp only [SB_raw, SB_filt]
                    rw [← mul_sub]; congr 1
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun s _ => ?_
                    rw [← Finset.sum_sub_distrib]
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [← mul_sub]; congr 1
                    have hpart := (Finset.sum_filter_add_sum_filter_not
                      ((oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r))
                      (fun r => r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re)
                      (fun r_sf => if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                        (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0)).symm
                    have hf1 : ((oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r)).filter
                          (fun r => r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re) =
                        (oddSqf ((R_cut - 1) / s ^ 2)).filter
                          (fun r => R_small ≤ r ∧ r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re) := by
                      ext r; simp only [Finset.mem_filter]; tauto
                    have hf2 : ((oddSqf ((R_cut - 1) / s ^ 2)).filter (fun r => R_small ≤ r)).filter
                          (fun r => ¬ (r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re)) =
                        (oddSqf ((R_cut - 1) / s ^ 2)).filter
                          (fun r => R_small ≤ r ∧ ¬ (r.divisors.card ≤ T_B ∧ Nat.gcd r w₁.re.natAbs ≤ B_re)) := by
                      ext r; simp only [Finset.mem_filter]; tauto
                    rw [hf1, hf2] at hpart; linarith
                  rw [hsub_B]
                  exact abs_swapped_inner_le hqo1 w₁ w₂ _
              -- Combine `hsplit_d`, `hsw`, and `hSB_diff`
              set SC_in := spin *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ oddSqf (R_small - 1),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0
              have hfac : Ffull w₁ w₂ - (FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂) =
                  W0 w₁ w₂ * (((∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ q_odd < d * R_cut),
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) - (SC_in + SB_raw)) + (SB_raw - SB_filt)) := by
                dsimp only [Ffull, FA, FC, FB, SC_in, SB_raw, SB_filt, spin]
                rw [hsplit_d]; ring
              rw [hfac, abs_mul, abs_of_nonneg hW0_nn]
              have htri_in : |((∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ q_odd < d * R_cut),
                    (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) - (SC_in + SB_raw)) + (SB_raw - SB_filt)| ≤
                  ((if ∃ s > B_sq, s ^ 2 ∣ q_odd then (q_odd.divisors.card : ℝ) else 0) +
                   ∑ k ∈ (Finset.Icc (B_sq + 1) q_odd).filter (fun k => k ^ 2 ∣ q_odd),
                     ((q_odd / k ^ 2).divisors.card : ℝ)) +
                  (B_sq : ℝ) ^ 2 * (if T_B < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) :=
                (abs_add_le _ _).trans (add_le_add hsw hSB_diff)
              refine (mul_le_mul hW0_le htri_in (abs_nonneg _) hCg_nn).trans ?_
              refine mul_le_mul_of_nonneg_left ?_ hCg_nn
              have hpos_pre : 0 ≤ (2 + 2 * (B_sq : ℝ) ^ 2) *
                  ((if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
                   (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0)) :=
                mul_nonneg (by positivity) (add_nonneg ht1_nn ht2_nn)
              linarith
          · -- `¬ GoodP w₁ w₂` while `2^e <= E_2`: either `q <= E_2 * R_cut` or `∃ d_b > B_re, ...`!
            have hbad : q ≤ E_2 * R_cut ∨ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs := by
              by_contra h
              push Not at h
              exact hgood ⟨by omega, he, fun ⟨d_b, h1, h2, h3⟩ => h.2 d_b h1 h2 h3⟩
            have htri4 : |Ffull w₁ w₂ - (FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂)| ≤
                Cg * ((2 + 2 * (B_sq : ℝ) ^ 2) * (q_odd.divisors.card : ℝ)) := by
              have h1 : |Ffull w₁ w₂ - (FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂)| ≤
                  |Ffull w₁ w₂| + |FA w₁ w₂| + |FC w₁ w₂| + |FB w₁ w₂| := by
                have ha := abs_sub (Ffull w₁ w₂) (FA w₁ w₂ + FC w₁ w₂ + FB w₁ w₂)
                have hb := abs_add_le (FA w₁ w₂ + FC w₁ w₂) (FB w₁ w₂)
                have hc := abs_add_le (FA w₁ w₂) (FC w₁ w₂)
                linarith
              linarith
            have htau_le : (q_odd.divisors.card : ℝ) ≤
                (if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
                (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0) := by
              rcases hbad with h1 | h2
              · rw [ite_eq_left h1]; linarith
              · rw [ite_eq_left h2]; linarith
            refine htri4.trans (mul_le_mul_of_nonneg_left ?_ hCg_nn)
            have hm := mul_le_mul_of_nonneg_left htau_le (by positivity : (0 : ℝ) ≤ 2 + 2 * (B_sq : ℝ) ^ 2)
            linarith
        · -- `E_2 < 2^e`: second term is 0, bound `|Ffull| <= Cg * tau(q_odd)`!
          rw [ite_eq_right he, sub_zero]
          refine hFfull_le.trans (mul_le_mul_of_nonneg_left ?_ hCg_nn)
          rw [ite_eq_left (by omega : E_2 < 2 ^ (q.factorization 2))]
          have hpos_pre : 0 ≤ (2 + 2 * (B_sq : ℝ) ^ 2) *
              ((if q ≤ E_2 * R_cut then (q_odd.divisors.card : ℝ) else 0) +
               (if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then (q_odd.divisors.card : ℝ) else 0)) :=
            mul_nonneg (by positivity) (add_nonneg ht1_nn ht2_nn)
          linarith
      refine (add_le_add le_rfl hcore).trans ?_
      have hite_pull : (if T_τ < q_odd.divisors.card then Cg * (q_odd.divisors.card : ℝ) else 0) =
          Cg * (if T_τ < q_odd.divisors.card then (q_odd.divisors.card : ℝ) else 0) := by
        by_cases h : T_τ < q_odd.divisors.card
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, mul_zero]
      rw [hite_pull, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hCg_nn
      linarith
    -- Sum `hpt` over `(w₁, w₂)` and apply our 6 pre-proved tail theorems!
    refine (Finset.sum_le_sum fun w₁ hw₁ => Finset.sum_le_sum fun w₂ hw₂ => hpt w₁ hw₁ w₂ hw₂).trans ?_
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hCg_nn
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- 1. `T_τ < tau(q_odd)` tail
    have hP0 := sum_tau_detIm_gt_T_le hM hTτ
    -- 2. `q <= E_2 * R_cut` tail
    have hP1 : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if (detIm w₁ w₂).natAbs ≤ E_2 * R_cut then
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) ≤
        288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 := by
      have heq : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if (detIm w₁ w₂).natAbs ≤ E_2 * R_cut then
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) =
          ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => 0 < (detIm w₁ w₂).natAbs ∧ (detIm w₁ w₂).natAbs ≤ E_2 * R_cut),
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) := by
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w₂; simp only [Finset.mem_filter, Int.natAbs_pos]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact sum_pairs_small_detIm_tau_le hM (Nat.mul_pos hE hR)
    -- 3. `∃ d_b > B_re` tail
    have hP3 : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) ≤
        2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ) := by
      have heq : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) =
          ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
              detIm w₁ w₂ ≠ 0 ∧ ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs),
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) := by
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w₂; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact sum_pairs_re_dvd_tau_le hM hBre
    -- 4. `E_2 < 2^e` tail
    have hP2 : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) then
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) ≤
        1152 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 2 / (E_2 : ℝ) := by
      have heq : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) then
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) =
          ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
              detIm w₁ w₂ ≠ 0 ∧ E_2 < 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)),
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) := by
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w₂; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact sum_pairs_two_pow_detIm_tau_le hM hE
    -- 5. `∃ s > B_sq, s^2 | q_odd` tail
    have hP4 : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
        if ∃ s > B_sq, s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) then
          (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) ≤
        2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 10 / (B_sq : ℝ) := by
      have heq : (∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0),
          if ∃ s > B_sq, s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)) then
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) =
          ∑ w₁ ∈ W, ∑ w₂ ∈ W.filter (fun w₂ =>
              detIm w₁ w₂ ≠ 0 ∧ ∃ s, B_sq < s ∧ s ^ 2 ∣ ((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2))),
            (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) := by
        refine Finset.sum_congr rfl fun w₁ _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext w₂; simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [heq]; exact sum_pairs_sq_dvd_qOdd_tau_le hM hBsq
    -- 6. `k > B_sq` tail
    have hP5 := sum_pairs_k_sq_tau_quot_le hM hBsq
    -- 7. `T_B < tau(q_odd)` tail
    have hP6 := sum_tau_detIm_gt_T_le hM hTB
    dsimp only [W] at hP1 hP3 hP2 hP4 ⊢
    dsimp only at hP0 hP5 hP6
    have hP13 : (2 + 2 * (B_sq : ℝ) ^ 2) *
        ((∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if (detIm w₁ w₂).natAbs ≤ E_2 * R_cut then
              (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0) +
         (∑ w₁ ∈ primaryPrimitiveSet M, ∑ w₂ ∈ (primaryPrimitiveSet M).filter (fun w₂ => detIm w₁ w₂ ≠ 0),
            if ∃ d_b, B_re < d_b ∧ d_b ∣ w₁.re.natAbs ∧ d_b ∣ w₂.re.natAbs then
              (((detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)).divisors.card : ℝ) else 0)) ≤
        (2 + 2 * (B_sq : ℝ) ^ 2) *
          (288 * (M : ℝ) * ((E_2 * R_cut : ℕ) : ℝ) * (Real.log ((E_2 * R_cut : ℕ) : ℝ) + 1) ^ 2 +
           2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B_re : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hP1 hP3) (by positivity)
    have hP6m := mul_le_mul_of_nonneg_left hP6 (sq_nonneg (B_sq : ℝ))
    simp_rw [Finset.sum_add_distrib]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hP0 hP13) hP2) hP4) hP5) hP6m
  -- Step 2: Bound `|S_A_base|` via `regimeA_fixedZ_single_w1_le`
  set BoundA : ℝ :=
    4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (12 * Real.sqrt ((6 * (H : ℝ) + 39) * (Nat.sqrt (2 * M) : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
    4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (18 * Real.sqrt ((Nat.sqrt (2 * M) : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
    4 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (18 * (4 * (Nat.sqrt (2 * M) : ℝ) * (L_sq : ℝ) * (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1) +
        2 * ((2 * M / R_cut : ℕ) : ℝ))) +
    4 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (384 * (M : ℝ) * (Real.log (4 * (M : ℝ)) + 1) ^ 4 / Real.sqrt (K_prim : ℝ)) +
    8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      ((gridCount (Nat.sqrt (2 * M)) L_sq : ℝ) ^ 2) * (B_re : ℝ) * (K_prim : ℝ) *
      (((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) ^ 2 *
        (4 * ((L_sq : ℝ) + 1) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
            (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) +
          ((2 * M / R_cut : ℕ) : ℝ) * Real.sqrt ((2 * M / R_cut : ℕ) : ℝ) *
            (Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 2) ^ 2) +
       (L_sq : ℝ) * ((2 ^ (Nat.log 2 E_2 + 4) * G₀ * B_re * K_prim : ℕ) : ℝ) *
         (B_re : ℝ) * Real.sqrt (B_re : ℝ) * (Real.log (B_re : ℝ) + 1))
  have hSA_le : |S_A_base| ≤ 16 * (M : ℝ) * BoundA := by
    dsimp only [S_A_base]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ w₁ ∈ W,
        |∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          FA w₁ w₂| ≤ BoundA := fun w₁ hw₁ => by
      have hpull : (∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          FA w₁ w₂) =
        normBoxF X z₀ H z w₁ *
          ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
            let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
            normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              (∑ d ∈ q_odd.divisors.filter (fun d => Squarefree d ∧ 2 ≤ d ∧ d * R_cut ≤ q_odd ∧
                  Nat.gcd d w₁.re.natAbs ≤ B_re), (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => by dsimp only [FA, W0]; ring
      rw [hpull, abs_mul, abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
      have hregA := regimeA_fixedZ_single_w1_le (z₀ := z₀) (H := H) (G₀ := G₀) (E_2 := E_2)
        (B_re := B_re) (R_cut := R_cut) (L_sq := L_sq) (K_prim := K_prim)
        hX hM hG₀ hE hBre hR hLsq hLsq_le hK hz hw₁
      dsimp only at hregA
      refine (mul_le_mul (normBoxF_le_one (z₀ := z₀) (H := H) hX z w₁) hregA (abs_nonneg _) (by norm_num)).trans ?_
      rw [one_mul]
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardW : ((W.card : ℕ) : ℝ) ≤ 16 * (M : ℝ) := by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
    have hlogG_nn : 0 ≤ Real.log (G₀ : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (G₀ : ℝ) := by exact_mod_cast hG₀
      linarith [Real.log_nonneg this]
    have hlogD_nn : 0 ≤ Real.log (((2 * M / R_cut) + 1 : ℕ) : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (((2 * M / R_cut) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * M / R_cut)
      linarith [Real.log_nonneg this]
    have hlogB_nn : 0 ≤ Real.log (B_re : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (B_re : ℝ) := by exact_mod_cast hBre
      linarith [Real.log_nonneg this]
    have hBA_nn : 0 ≤ BoundA := by dsimp only [BoundA]; positivity
    exact mul_le_mul_of_nonneg_right hcardW hBA_nn
  -- Step 3: Bound `|S_C_base|` via `regimeC_fixedZ_single_w1_le`
  set BoundC : ℝ :=
    4 * (B_sq : ℝ) ^ 2 * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (12 * Real.sqrt ((6 * (H : ℝ) + 42) * (Nat.sqrt (2 * M) : ℝ) * (L_sq : ℝ) * (M : ℝ)) *
        (Real.log (2 * (M : ℝ)) + 1) ^ 2 +
       18 * Real.sqrt ((Nat.sqrt (2 * M) : ℝ) * (M : ℝ)) * (Real.log (2 * (M : ℝ)) + 1) ^ 2) +
    8 * ((Nat.log 2 E_2 + 1 : ℕ) : ℝ) * (Real.log (G₀ : ℝ) + 1) ^ 2 *
      (B_sq : ℝ) ^ 2 * (R_small : ℝ) ^ 2 *
      (8 * (Nat.sqrt (2 * M) : ℝ) * ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((Nat.sqrt (2 * Nat.sqrt (2 * M)) + 1 : ℕ) : ℝ) +
       8 * (gridCount (Nat.sqrt (2 * M)) L_sq : ℝ) *
          ((2 ^ (Nat.log 2 E_2 + 3) * G₀ * B_sq ^ 4 * R_small ^ 2 : ℕ) : ℝ) *
          ((R_small : ℝ) ^ 2) * (Nat.sqrt (2 * M) : ℝ) *
          Real.sqrt (2 * (Nat.sqrt (2 * M) : ℝ) * (R_small : ℝ)) *
          (Real.log (2 * (Nat.sqrt (2 * M) : ℝ) * (R_small : ℝ)) + 1) ^ 3)
  have hSC_le : |S_C_base| ≤ 16 * (M : ℝ) * BoundC := by
    dsimp only [S_C_base]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hper : ∀ w₁ ∈ W,
        |∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          FC w₁ w₂| ≤ BoundC := fun w₁ hw₁ => by
      have hpull : (∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
          FC w₁ w₂) =
        normBoxF X z₀ H z w₁ *
          ∑ w₂ ∈ W.filter (fun w₂ => detIm w₁ w₂ ≠ 0 ∧ 2 ^ ((detIm w₁ w₂).natAbs.factorization 2) ≤ E_2),
            let q_odd := (detIm w₁ w₂).natAbs / 2 ^ ((detIm w₁ w₂).natAbs.factorization 2)
            normBoxF X z₀ H z w₂ * dispC8 w₁ w₂ *
              (∑ g ∈ q_odd.divisors.filter (fun g => Squarefree g ∧ g ≤ G₀), (1 : ℝ) / (Nat.totient g : ℝ)) *
              ((quadrantSpinSign w₁ w₂ : ℝ) * (gSpin w₁ : ℝ) * (gSpin w₂ : ℝ) *
                ∑ s ∈ oddIcc B_sq, ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℝ) *
                  ∑ r_sf ∈ oddSqf (R_small - 1),
                    if (s ^ 2 * k ^ 2 * r_sf) ∣ q_odd then
                      (jacobiSym (canonicalLam2 w₁ w₂ : ℤ) r_sf : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w₂ _ => by dsimp only [FC, W0]; ring
      rw [hpull, abs_mul, abs_of_nonneg (normBoxF_nonneg _ _ _ _ _)]
      have hregC := regimeC_fixedZ_single_w1_le (z₀ := z₀) (H := H) (G₀ := G₀) (E_2 := E_2)
        (B_sq := B_sq) (R_small := R_small) (L_sq := L_sq)
        hX hM hG₀ hE hBsq hRs hLsq hLsq_le hz hw₁
      dsimp only at hregC
      refine (mul_le_mul (normBoxF_le_one (z₀ := z₀) (H := H) hX z w₁) hregC (abs_nonneg _) (by norm_num)).trans ?_
      rw [one_mul]
    refine (Finset.sum_le_sum hper).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcardW : ((W.card : ℕ) : ℝ) ≤ 16 * (M : ℝ) := by exact_mod_cast card_primaryPrimitiveSet_le_sixteen_mul hM
    have hL1 : 1 ≤ Nat.sqrt (2 * M) := Nat.le_sqrt.mpr (by omega)
    have hlog2LR : 0 ≤ Real.log (2 * (Nat.sqrt (2 * M) : ℝ) * (R_small : ℝ)) + 1 := by
      have h1 : (1 : ℝ) ≤ 2 * (Nat.sqrt (2 * M) : ℝ) * (R_small : ℝ) := by
        have a : (1 : ℝ) ≤ (Nat.sqrt (2 * M) : ℝ) := by exact_mod_cast hL1
        have b : (1 : ℝ) ≤ (R_small : ℝ) := by exact_mod_cast hRs
        nlinarith only [a, b]
      linarith only [Real.log_nonneg h1]
    have hBC_nn : 0 ≤ BoundC := by dsimp only [BoundC]; positivity
    exact mul_le_mul_of_nonneg_right hcardW hBC_nn
  -- Step 4: Bound `|S_B_base|` via `regimeB_fixedZ_total_le`
  have hSB_le := hRegB_all X z₀ H G₀ M E_2 B_re B_sq R_small R_cut T_B D₀
    hX hM hG₀ hE hBre hBsq hRs hR hTB hD₀ hRmin_ge z
  dsimp only at hSB_le
  -- Step 5: Combine via triangle inequality!
  have htri_all : |S_lhs| ≤ |S_lhs - (S_A_base + S_C_base + S_B_base)| + |S_A_base| + |S_C_base| + |S_B_base| := by
    have h1 := abs_add_le (S_lhs - (S_A_base + S_C_base + S_B_base)) (S_A_base + S_C_base + S_B_base)
    have h2 := abs_add_le (S_A_base + S_C_base) S_B_base
    have h3 := abs_add_le S_A_base S_C_base
    have h4 : (S_lhs - (S_A_base + S_C_base + S_B_base)) + (S_A_base + S_C_base + S_B_base) = S_lhs := by ring
    rw [h4] at h1
    linarith only [h1, h2, h3]
  have hSB_le' : |S_B_base| ≤ _ := hSB_le
  exact htri_all.trans (add_le_add (add_le_add (add_le_add hdiff_le hSA_le) hSC_le) hSB_le')


end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
