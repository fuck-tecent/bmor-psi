import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIProjection

/-!
# Ideal Comparison Bridge (Part 2): Isolated Type II Projection Wrapper & Heath-Brown Regime

Provides a self-contained Type II wrapper around `CubicTypeIIProjection` (avoiding any
dependency on `PrimePairReduction`):
1. Elementary polynomial divisor bound `exists_divisor_card_le_rpow`: for every `eps > 0`,
   `d(m) <= C * m^eps` for all `m >= 1`.
2. Linear-norm wrappers `norm_typeII_prim_bilinear_sub_modProj_le` and
   `norm_typeII_prim_bilinear_sub_predProj_le` around `CubicTypeIIProjection`.
3. Full Heath-Brown Type II regime specialization `norm_typeII_sub_modProj_hb_regime`:
   for any `eps in (0, 1]` and `tau in (0, 1/12)`, chooses a constant `Q0` (depending only
   on `eps`), any constant modulus `W` divisible by `Q0!`, logarithmic box count
   `K = ceil(10^6 * (log N + 1) / eps^2)`, and proves that for all `G in [N^(1/3 + tau), N^(1/2 - tau)]`
   and `B in [N / (4 * G), 4 * N / G]`, the bilinear error after subtracting `t2BoxModProj`
   satisfies `||err|| <= eps * sqrt(B * G) * L2(c) * L2(beta) + Mbeta * L2(c) * N^(1/2 - tau/8) * G^(3/2)`.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

noncomputable section

/-! ## Section 1: Elementary Divisor Bound `d(m) <= C * m^eps` -/

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- For every `eps > 0`, there exists `C > 0` such that `m.divisors.card <= C * m^eps`
    for all positive natural numbers `m >= 1`. -/
theorem exists_divisor_card_le_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → (m.divisors.card : ℝ) ≤ C * (m : ℝ) ^ ε := by
  set P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  set M₀ : ℝ := max 1 (1 / (ε * Real.log 2))
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM₀_ge1 : 1 ≤ M₀ := le_max_left _ _
  have hM₀_pos : 0 < M₀ := by linarith
  refine ⟨M₀ ^ P₀, by positivity, fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by omega
  have hdiv_prod : (m.divisors.card : ℝ) =
      ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ) := by
    have hnat : m.divisors.card = ∏ p ∈ m.primeFactors, (m.factorization p + 1) :=
      Nat.card_divisors hm0
    rw [hnat, Nat.cast_prod]
  have hm_prod : (m : ℝ) = ∏ p ∈ m.primeFactors, ((p ^ m.factorization p : ℕ) : ℝ) := by
    have hnat : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      rw [← Nat.support_factorization]
      exact Nat.prod_factorization_pow_eq_self hm0
    rw [← Nat.cast_prod, hnat]
  have hm_rpow : (m : ℝ) ^ ε =
      ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ) ^ ε) := by
    rw [hm_prod]
    exact finset_prod_rpow m.primeFactors _ (fun p _ => Nat.cast_nonneg _) ε
  have hterm_le : ∀ p ∈ m.primeFactors,
      ((m.factorization p + 1 : ℕ) : ℝ) ≤
        (if p ≤ P₀ then M₀ else 1) * (((p ^ m.factorization p : ℕ) : ℝ) ^ ε) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set a : ℕ := m.factorization p
    have hpa_rpow : (((p ^ a : ℕ) : ℝ) ^ ε) = ((p : ℝ) ^ ε) ^ a := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul (by linarith),
        mul_comm, Real.rpow_mul (by linarith), Real.rpow_natCast]
    rw [hpa_rpow]
    by_cases hle : p ≤ P₀
    · simp only [hle, ↓reduceIte]
      have h2_le : (2 : ℝ) ^ ε ≤ (p : ℝ) ^ ε :=
        Real.rpow_le_rpow (by norm_num) hp2 hε.le
      have hpow_ge : ((2 : ℝ) ^ ε) ^ a ≤ ((p : ℝ) ^ ε) ^ a :=
        pow_le_pow_left₀ (by positivity) h2_le a
      have hexp_ge : 1 + (a : ℝ) * (ε * Real.log 2) ≤ ((2 : ℝ) ^ ε) ^ a := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) a, ← Real.rpow_mul (by norm_num),
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 := Real.add_one_le_exp (Real.log 2 * (ε * (a : ℝ)))
        have hrew : Real.log 2 * (ε * (a : ℝ)) = (a : ℝ) * (ε * Real.log 2) := by ring
        linarith
      have ha1_le : ((a + 1 : ℕ) : ℝ) ≤ M₀ * (1 + (a : ℝ) * (ε * Real.log 2)) := by
        push_cast
        have hM1 : 1 ≤ M₀ := le_max_left _ _
        have hM2 : 1 / (ε * Real.log 2) ≤ M₀ := le_max_right _ _
        have hprod1 : (a : ℝ) ≤ M₀ * ((a : ℝ) * (ε * Real.log 2)) := by
          have hmul : 1 ≤ M₀ * (ε * Real.log 2) := by
            have := mul_le_mul_of_nonneg_right hM2 (mul_pos hε hlog2).le
            rwa [one_div_mul_cancel (mul_pos hε hlog2).ne'] at this
          calc (a : ℝ) = (a : ℝ) * 1 := (mul_one _).symm
            _ ≤ (a : ℝ) * (M₀ * (ε * Real.log 2)) :=
                mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg a)
            _ = M₀ * ((a : ℝ) * (ε * Real.log 2)) := by ring
        linarith
      calc ((a + 1 : ℕ) : ℝ) ≤ M₀ * (1 + (a : ℝ) * (ε * Real.log 2)) := ha1_le
        _ ≤ M₀ * ((2 : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left hexp_ge hM₀_pos.le
        _ ≤ M₀ * ((p : ℝ) ^ ε) ^ a := mul_le_mul_of_nonneg_left hpow_ge hM₀_pos.le
    · simp only [hle, ↓reduceIte, one_mul]
      have hP0_lt : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have h1 : (P₀ : ℝ) < (p : ℝ) := by exact_mod_cast (show P₀ < p by omega)
        exact le_trans (Nat.le_ceil _) h1.le
      have h2_le_peps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        have h1 := Real.rpow_le_rpow (by positivity) hP0_lt hε.le
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at h1
        exact h1
      have ha1_le_2a : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ a := by
        have hnat : a + 1 ≤ 2 ^ a := by
          induction a with
          | zero => norm_num
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
            rw [pow_succ]; omega
        exact_mod_cast hnat
      exact ha1_le_2a.trans (pow_le_pow_left₀ (by norm_num) h2_le_peps a)
  have hprod_le : ∀ S : Finset ℕ, (∀ p ∈ S, p ∈ m.primeFactors) →
      ∏ p ∈ S, ((m.factorization p + 1 : ℕ) : ℝ) ≤
        ∏ p ∈ S, ((if p ≤ P₀ then M₀ else 1) * (((p ^ m.factorization p : ℕ) : ℝ) ^ ε)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert q s hq ihS =>
      intro hS
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      have h1 := hterm_le q (hS q (Finset.mem_insert_self q s))
      have h2 := ihS fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hnn1 : 0 ≤ ∏ p ∈ s, ((m.factorization p + 1 : ℕ) : ℝ) :=
        Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
      have hnn2 : 0 ≤ (if q ≤ P₀ then M₀ else 1) * (((q ^ m.factorization q : ℕ) : ℝ) ^ ε) := by
        split_ifs <;> positivity
      exact mul_le_mul h1 h2 hnn1 hnn2
  have hconst_le : ∏ p ∈ m.primeFactors, (if p ≤ P₀ then M₀ else 1) ≤ M₀ ^ P₀ := by
    have hfilt : (∏ p ∈ m.primeFactors, (if p ≤ P₀ then M₀ else 1)) =
        ∏ _p ∈ m.primeFactors.filter (fun p => p ≤ P₀), M₀ := by
      rw [Finset.prod_filter]
    rw [hfilt, Finset.prod_const]
    have hsub : m.primeFactors.filter (fun p => p ≤ P₀) ⊆ Finset.Icc 1 P₀ := by
      intro p hp
      have ⟨hp_mem, hp_le⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp_mem).pos, hp_le⟩
    have hcard_le : (m.primeFactors.filter (fun p => p ≤ P₀)).card ≤ P₀ := by
      calc (m.primeFactors.filter (fun p => p ≤ P₀)).card
          ≤ (Finset.Icc 1 P₀).card := Finset.card_le_card hsub
        _ = P₀ := by simp
    exact pow_le_pow_right₀ hM₀_ge1 hcard_le
  rw [hdiv_prod, hm_rpow]
  calc ∏ p ∈ m.primeFactors, ((m.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ m.primeFactors, ((if p ≤ P₀ then M₀ else 1) * (((p ^ m.factorization p : ℕ) : ℝ) ^ ε)) :=
        hprod_le m.primeFactors (fun _ h => h)
    _ = (∏ p ∈ m.primeFactors, (if p ≤ P₀ then M₀ else 1)) *
          ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ) ^ ε) :=
        Finset.prod_mul_distrib
    _ ≤ M₀ ^ P₀ * ∏ p ∈ m.primeFactors, (((p ^ m.factorization p : ℕ) : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hconst_le (Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-! ## Section 2: Linear-Norm Type II Projection Wrappers -/

/-- Linear-norm wrapper around `typeII_prim_bilinear_sub_modProj_le` (Way 2, zero discrepancy). -/
theorem norm_typeII_prim_bilinear_sub_modProj_le (U V : Finset Vec3Z)
    {B G G0 Q0 W D1 D2 h K : ℕ}
    (hB : 1 ≤ B)
    (hU_prim : ∀ a ∈ U, isPrimitive3 a) (hU_box : ∀ a ∈ U, vec3InfNorm a ≤ B)
    (hV_prim : ∀ b ∈ V, isPrimitive3 b) (hV_box : ∀ b ∈ V, vec3InfNorm b ≤ G)
    (hG0 : 1 ≤ G0) (hG0_le : G0 ≤ G) (hV_norm : ∀ b ∈ V, G0 ≤ vec3InfNorm b)
    (hQ0 : 1 ≤ Q0) (hW : 1 ≤ W) (hW_dvd : ∀ d ∈ Finset.Icc 2 Q0, d ∣ W)
    (hD1 : 1 ≤ D1) (hQ0D1 : Q0 ≤ D1) (hD12 : D1 ≤ D2)
    (hh : 1 ≤ h) (hcov : 2 * G < K * h)
    (c beta : Vec3Z → ℂ)
    {Mbeta tauMaxV : ℝ}
    (hMbeta : 0 ≤ Mbeta) (hbeta : ∀ b ∈ V, ‖beta b‖ ≤ Mbeta)
    (htauV : 0 ≤ tauMaxV) (htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV) :
    ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
        (beta b - t2BoxModProj G h W V beta b)‖ ≤
      Real.sqrt
        ((∑ a ∈ U, ‖c a‖ ^ 2) *
          ((2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
            2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
            (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
            2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
                 8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
                 4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
            2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
              ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
                Real.log ((D2 : ℝ) / (D1 : ℝ)) +
               (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
            2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2) * (∑ b ∈ V, ‖beta b‖ ^ 2) +
           (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))))) := by
  have hsq := typeII_prim_bilinear_sub_modProj_le U V hB hU_prim hU_box hV_prim hV_box
    hG0 hG0_le hV_norm hQ0 hW hW_dvd hD1 hQ0D1 hD12 hh hcov c beta hMbeta hbeta htauV htauV_le
  exact Real.le_sqrt_of_sq_le hsq

/-! ## Section 3: Heath-Brown Type II Regime Parameter Specialization -/

/-- Auxiliary: `Real.log x <= 2 * Real.sqrt x` for all `x > 0`. -/
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    linarith [Real.log_le_sub_one_of_pos hs_pos]
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

/-- Auxiliary: `(Real.log x + 1)^k / x^alpha -> 0` for any `alpha > 0` and `k : ℕ`. -/
lemma tendsto_log_add_one_pow_div_rpow_zero {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) ^ k / (N : ℝ) ^ α) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ => (Real.log x) ^ k / x ^ α) atTop (nhds 0) := by
    have h := isLittleO_log_rpow_rpow_atTop (k : ℝ) hα
    have hlim := h.tendsto_div_nhds_zero
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    rw [Real.rpow_natCast]
  have hcomp : Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α) atTop (nhds 0) :=
    h0.comp tendsto_natCast_atTop_atTop
  have hscaled : Tendsto (fun N : ℕ => (2 : ℝ) ^ k * ((Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α))
      atTop (nhds 0) := by
    simpa using hcomp.const_mul ((2 : ℝ) ^ k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    positivity
  · filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlog1 : 1 ≤ Real.log (N : ℝ) := by
      have he : Real.exp 1 ≤ (N : ℝ) := by
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos 1) he
    have hpow : (Real.log (N : ℝ) + 1) ^ k ≤ (2 * Real.log (N : ℝ)) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    rw [mul_pow] at hpow
    calc (Real.log (N : ℝ) + 1) ^ k / (N : ℝ) ^ α
        ≤ (2 : ℝ) ^ k * (Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α :=
          div_le_div_of_nonneg_right hpow (by positivity)
      _ = (2 : ℝ) ^ k * ((Real.log (N : ℝ)) ^ k / (N : ℝ) ^ α) := by ring

set_option maxHeartbeats 800000 in
private lemma typeII_hb_T4_le
    {ε τ η_small C_tau : ℝ} {Q0 N B G G0 D1 D2 K h : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ)
    (hη_def : η_small = ε ^ 8 / (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)))
    (hQ0_pos : (0 : ℝ) < (Q0 : ℝ))
    (hNpos : (0 : ℝ) < (N : ℝ)) (hNge1 : (1 : ℝ) ≤ (N : ℝ))
    (hBpos : (0 : ℝ) < (B : ℝ)) (hG0pos : (0 : ℝ) < (G0 : ℝ)) (hGpos : (0 : ℝ) < (G : ℝ))
    (hG_le2R : (G : ℝ) ≤ 2 * (G0 : ℝ)) (hG_le_B : (G : ℝ) ≤ (B : ℝ))
    (hL_ge20 : 20 ≤ Real.log (N : ℝ) + 1)
    (hsmall_b : (Real.log (N : ℝ) + 1) ^ 8 / (N : ℝ) ^ (τ / 4) < η_small)
    (hG_div_B_hi : (G : ℝ) / (B : ℝ) ≤ 4 * (N : ℝ) ^ (-(2 * τ)))
    (hD1_lo : (ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)) ≤ (D1 : ℝ))
    (hD2_div_G : (D2 : ℝ) / (G : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 * τ / 2)))
    (hK_pos_nat : 1 ≤ K) (hK_pos : (0 : ℝ) < (K : ℝ))
    (hK_lo : (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 ≤ (K : ℝ))
    (hh_hi : (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ))
    (hlog_ratio : Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ 2 * (Real.log (N : ℝ) + 1))
    (hlog_ratio_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)))
    (hpow_neg_le : ∀ c : ℝ, (1 : ℝ) / 4 ≤ c → (N : ℝ) ^ (-(c * τ)) ≤ η_small) :
    2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
          8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
          4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) ≤ (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
  have hG02 : (G : ℝ) ^ 2 / 4 ≤ (G0 : ℝ) ^ 2 := by nlinarith
  have hcast8 : ((8 * G * h : ℕ) : ℝ) = 8 * (G : ℝ) * (h : ℝ) := by push_cast; ring
  rw [hcast8]
  have h4a : 32 * (G : ℝ) * (8 * (G : ℝ) * (h : ℝ)) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) ≤
      (ε ^ 2 / 20) * ((B : ℝ) * (G : ℝ)) := by
    have hden : ((G : ℝ) ^ 2 / 4) * ((ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ))) ≤ (G0 : ℝ) ^ 2 * (D1 : ℝ) :=
      mul_le_mul hG02 hD1_lo (by positivity) (by positivity)
    have hK_ge : (1000000 : ℝ) / ε ^ 2 ≤ (K : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
      calc (1000000 : ℝ) / ε ^ 2 = (1000000 : ℝ) * 1 / ε ^ 2 := by ring
        _ ≤ (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 := by gcongr
        _ ≤ (K : ℝ) := hK_lo
    have hK2 : (1000000 : ℝ) ^ 2 / ε ^ 4 ≤ (K : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hK_ge 2
      rw [div_pow, ← pow_mul] at this
      simpa using this
    calc 32 * (G : ℝ) * (8 * (G : ℝ) * (h : ℝ)) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ))
        ≤ 32 * (G : ℝ) * (8 * (G : ℝ) * (3 * (G : ℝ) / (K : ℝ))) ^ 2 /
            (((G : ℝ) ^ 2 / 4) * ((ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)))) :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
      _ = (32 * 576 * 8000 / ((K : ℝ) ^ 2 * ε ^ 2)) * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hGpos.ne', hBpos.ne', hK_pos.ne', hε0.ne']; ring
      _ ≤ (32 * 576 * 8000 / ((1000000 : ℝ) ^ 2 / ε ^ 4 * ε ^ 2)) * ((B : ℝ) * (G : ℝ)) := by
          gcongr
      _ = (32 * 576 * 8000 / (1000000 : ℝ) ^ 2) * ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hε0.ne']
      _ ≤ (ε ^ 2 / 20) * ((B : ℝ) * (G : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ ε ^ 2 * ((B : ℝ) * (G : ℝ)) by positivity]
  have h4b : 8 * (8 * (G : ℝ) * (h : ℝ)) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤
      (ε ^ 2 / 40) * ((B : ℝ) * (G : ℝ)) := by
    have hh_le3G : (h : ℝ) ≤ 3 * (G : ℝ) := by
      calc (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ) := hh_hi
        _ ≤ 3 * (G : ℝ) / 1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hK_pos_nat)
        _ = 3 * (G : ℝ) := div_one _
    have hlog_pow : Real.log (N : ℝ) + 1 ≤ (Real.log (N : ℝ) + 1) ^ 8 := by
      have h1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by linarith
      exact le_self_pow₀ h1 (by norm_num)
    have hsmall : (Real.log (N : ℝ) + 1) * (N : ℝ) ^ (-(2 * τ)) ≤ η_small := by
      calc (Real.log (N : ℝ) + 1) * (N : ℝ) ^ (-(2 * τ))
          ≤ (Real.log (N : ℝ) + 1) ^ 8 * (N : ℝ) ^ (-(τ / 4)) :=
            mul_le_mul hlog_pow (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith))
              (by positivity) (by positivity)
        _ = (Real.log (N : ℝ) + 1) ^ 8 / (N : ℝ) ^ (τ / 4) := by rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv]
        _ ≤ η_small := hsmall_b.le
    have hη_le : 147456 * η_small ≤ ε ^ 2 / 40 := by
      rw [hη_def]
      have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have hden : 147456 * 40 ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
        have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 8 * (8 * (G : ℝ) * (h : ℝ)) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ))
        ≤ 8 * (8 * (G : ℝ) * (3 * (G : ℝ))) ^ 2 / ((G : ℝ) ^ 2 / 4) * (2 * (Real.log (N : ℝ) + 1)) := by
          gcongr
      _ = 36864 * ((G : ℝ) / (B : ℝ)) * (Real.log (N : ℝ) + 1) * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hGpos.ne', hBpos.ne']; ring
      _ ≤ 36864 * (4 * (N : ℝ) ^ (-(2 * τ))) * (Real.log (N : ℝ) + 1) * ((B : ℝ) * (G : ℝ)) := by
          gcongr
      _ = 147456 * ((Real.log (N : ℝ) + 1) * (N : ℝ) ^ (-(2 * τ))) * ((B : ℝ) * (G : ℝ)) := by ring
      _ ≤ 147456 * η_small * ((B : ℝ) * (G : ℝ)) := by gcongr
      _ ≤ (ε ^ 2 / 40) * ((B : ℝ) * (G : ℝ)) := by gcongr
  have h4c : 4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2 ≤ (ε ^ 2 / 40) * ((B : ℝ) * (G : ℝ)) := by
    have hD2_le_G : (D2 : ℝ) ≤ (G : ℝ) := by
      have h1 : (D2 : ℝ) / (G : ℝ) ≤ 1 := by
        have h32 : (N : ℝ) ^ (-(3 * τ / 2)) ≤ η_small := by
          have := hpow_neg_le (3 / 2) (by norm_num)
          rwa [show (3 : ℝ) / 2 * τ = 3 * τ / 2 by ring] at this
        calc (D2 : ℝ) / (G : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 * τ / 2)) := hD2_div_G
          _ ≤ 8 * η_small := mul_le_mul_of_nonneg_left h32 (by norm_num)
          _ ≤ 1 := by
              rw [hη_def]
              have hε8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
              have hden : 8 ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
                have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
                have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
                nlinarith
              rw [mul_div_assoc', div_le_one (by positivity)]
              linarith
      exact (div_le_one hGpos).mp h1
    have hη_le : 48 * η_small ≤ ε ^ 2 / 40 := by
      rw [hη_def]
      have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have hden : 48 * 40 ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
        have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h32 : (N : ℝ) ^ (-(3 * τ / 2)) ≤ η_small := by
      have := hpow_neg_le (3 / 2) (by norm_num)
      rwa [show (3 : ℝ) / 2 * τ = 3 * τ / 2 by ring] at this
    calc 4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2
        ≤ 6 * (G : ℝ) * (D2 : ℝ) := by nlinarith
      _ = 6 * ((D2 : ℝ) / (G : ℝ)) * ((G : ℝ) / (B : ℝ)) * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hGpos.ne', hBpos.ne']
      _ ≤ 6 * (8 * (N : ℝ) ^ (-(3 * τ / 2))) * 1 * ((B : ℝ) * (G : ℝ)) := by
          gcongr
          exact (div_le_one hBpos).mpr hG_le_B
      _ ≤ 48 * η_small * ((B : ℝ) * (G : ℝ)) := by
          nlinarith [h32, show (0 : ℝ) ≤ (B : ℝ) * (G : ℝ) by positivity]
      _ ≤ (ε ^ 2 / 40) * ((B : ℝ) * (G : ℝ)) := by gcongr
  linarith

private lemma typeII_hb_T5_le
    {ε τ η_small C_tau : ℝ} {Q0 N B G G0 D1 D2 K h : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hη_def : η_small = ε ^ 8 / (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)))
    (hQ0_pos : (0 : ℝ) < (Q0 : ℝ))
    (hB : 1 ≤ B) (hG0 : 1 ≤ G0)
    (_hBpos : (0 : ℝ) < (B : ℝ)) (hG0pos : (0 : ℝ) < (G0 : ℝ)) (hGpos : (0 : ℝ) < (G : ℝ))
    (hG_le2R : (G : ℝ) ≤ 2 * (G0 : ℝ)) (hG_le_B : (G : ℝ) ≤ (B : ℝ))
    (_hL_ge20 : 20 ≤ Real.log (N : ℝ) + 1)
    (hD2_div_G : (D2 : ℝ) / (G : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 * τ / 2)))
    (_hK_pos : (0 : ℝ) < (K : ℝ))
    (hK_lo : (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 ≤ (K : ℝ))
    (hh_hi : (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ))
    (hlog_ratio : Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ 2 * (Real.log (N : ℝ) + 1))
    (hlog_ratio_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)))
    (hpow_neg_le : ∀ c : ℝ, (1 : ℝ) / 4 ≤ c → (N : ℝ) ^ (-(c * τ)) ≤ η_small) :
    2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
            Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) ≤
      (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
  have hcast8 : ((8 * G * h : ℕ) : ℝ) = 8 * (G : ℝ) * (h : ℝ) := by push_cast; ring
  rw [hcast8]
  have hG0_ge : (G : ℝ) / 2 ≤ (G0 : ℝ) := by linarith
  have hpref : 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) ≤ 10 := by
    have h1 : 2 * (G : ℝ) / (G0 : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hG0pos]; linarith
    linarith
  have h5a : (24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / (G0 : ℝ) + 6 * (8 * (G : ℝ) * (h : ℝ))) *
        Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ (ε ^ 2 / 100) * ((B : ℝ) * (G : ℝ)) := by
    have h1 : 24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / (G0 : ℝ) ≤ 384 * (B : ℝ) * (h : ℝ) := by
      calc 24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / (G0 : ℝ)
          ≤ 24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / ((G : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hG0_ge
        _ = 384 * (B : ℝ) * (h : ℝ) := by field_simp [hGpos.ne']; ring
    have h2 : 6 * (8 * (G : ℝ) * (h : ℝ)) ≤ 48 * (B : ℝ) * (h : ℝ) := by
      have := mul_le_mul_of_nonneg_right hG_le_B (show (0 : ℝ) ≤ 48 * (h : ℝ) by positivity)
      linarith
    calc (24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / (G0 : ℝ) + 6 * (8 * (G : ℝ) * (h : ℝ))) *
          Real.log ((D2 : ℝ) / (D1 : ℝ))
        ≤ (432 * (B : ℝ) * (h : ℝ)) * (2 * (Real.log (N : ℝ) + 1)) := by
          gcongr; linarith
      _ ≤ (432 * (B : ℝ) * (3 * (G : ℝ) / (K : ℝ))) * (2 * (Real.log (N : ℝ) + 1)) := by
          gcongr
      _ = (2592 * (Real.log (N : ℝ) + 1) / (K : ℝ)) * ((B : ℝ) * (G : ℝ)) := by ring
      _ ≤ (2592 * (Real.log (N : ℝ) + 1) / ((1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2)) *
            ((B : ℝ) * (G : ℝ)) := by gcongr
      _ = (2592 / 1000000) * ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by
          field_simp [(show (0 : ℝ) < Real.log (N : ℝ) + 1 by linarith).ne', hε0.ne']
      _ ≤ (ε ^ 2 / 100) * ((B : ℝ) * (G : ℝ)) := by
          nlinarith [show (0 : ℝ) ≤ ε ^ 2 * ((B : ℝ) * (G : ℝ)) by positivity]
  have h5b : (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ) ≤
      (ε ^ 2 / 100) * ((B : ℝ) * (G : ℝ)) := by
    have h1 : 24 * (B : ℝ) / (G0 : ℝ) ≤ 24 * (B : ℝ) :=
      div_le_self (by positivity) (by exact_mod_cast hG0)
    have h2 : (18 : ℝ) ≤ 18 * (B : ℝ) := by
      have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    have hη_le : 528 * η_small ≤ ε ^ 2 / 100 := by
      rw [hη_def]
      have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have hden : 528 * 100 ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
        have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h32 : (N : ℝ) ^ (-(3 * τ / 2)) ≤ η_small := by
      have := hpow_neg_le (3 / 2) (by norm_num)
      rwa [show (3 : ℝ) / 2 * τ = 3 * τ / 2 by ring] at this
    calc (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)
        ≤ 66 * (B : ℝ) * (D2 : ℝ) := by nlinarith
      _ = 66 * ((D2 : ℝ) / (G : ℝ)) * ((B : ℝ) * (G : ℝ)) := by field_simp [hGpos.ne']
      _ ≤ 66 * (8 * (N : ℝ) ^ (-(3 * τ / 2))) * ((B : ℝ) * (G : ℝ)) := by gcongr
      _ ≤ 528 * η_small * ((B : ℝ) * (G : ℝ)) := by
          nlinarith [h32, show (0 : ℝ) ≤ (B : ℝ) * (G : ℝ) by positivity]
      _ ≤ (ε ^ 2 / 100) * ((B : ℝ) * (G : ℝ)) := by gcongr
  have hsum5 : (24 * (B : ℝ) * (8 * (G : ℝ) * (h : ℝ)) / (G0 : ℝ) + 6 * (8 * (G : ℝ) * (h : ℝ))) *
        Real.log ((D2 : ℝ) / (D1 : ℝ)) +
      (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ) ≤
      (ε ^ 2 / 50) * ((B : ℝ) * (G : ℝ)) := by linarith
  calc 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) * _
      ≤ 10 * ((ε ^ 2 / 50) * ((B : ℝ) * (G : ℝ))) :=
        mul_le_mul hpref hsum5 (by positivity) (by norm_num)
    _ = (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by ring

set_option maxHeartbeats 800000 in
private lemma typeII_hb_T6_le
    {ε τ η_small C_tau C_Q0 : ℝ} {Q0 N B G D1 D2 K h : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ)
    (hCQ0_def : C_Q0 = 2 * 12800000 * 27 * 64 * 2000 * 7)
    (hη_def : η_small = ε ^ 8 / (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)))
    (hQ0_ge2 : 2 ≤ Q0) (hQ0_pos : (0 : ℝ) < (Q0 : ℝ))
    (hQ0_sqrt : 10 * C_Q0 / ε ^ 4 ≤ Real.sqrt (Q0 : ℝ))
    (hNpos : (0 : ℝ) < (N : ℝ)) (hNge1 : (1 : ℝ) ≤ (N : ℝ))
    (hBpos : (0 : ℝ) < (B : ℝ)) (hGpos : (0 : ℝ) < (G : ℝ))
    (hL_ge20 : 20 ≤ Real.log (N : ℝ) + 1)
    (hsmall_b : (Real.log (N : ℝ) + 1) ^ 8 / (N : ℝ) ^ (τ / 4) < η_small)
    (hD1_pos_nat : 1 ≤ D1) (hD1_pos : (0 : ℝ) < (D1 : ℝ)) (hD12 : D1 ≤ D2)
    (hD1_lo : (ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)) ≤ (D1 : ℝ))
    (hD2_div_G : (D2 : ℝ) / (G : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 * τ / 2)))
    (hlogD2 : Real.log (D2 : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1))
    (hK_pos : (0 : ℝ) < (K : ℝ)) (hK_le_G : (K : ℝ) ≤ (G : ℝ))
    (hK_hi : (K : ℝ) ≤ (2000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2)
    (hh_hi : (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ))
    (hpow_neg_le : ∀ c : ℝ, (1 : ℝ) / 4 ≤ c → (N : ℝ) ^ (-(c * τ)) ≤ η_small) :
    2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 ≤
      (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
  have hη_pos : 0 < η_small := by rw [hη_def]; positivity
  unfold t2SharpLSFactorNoTau
  have h2h1 : ((2 * h + 1 : ℕ) : ℝ) ≤ 9 * (G : ℝ) / (K : ℝ) := by
    have h1 : (1 : ℝ) ≤ (G : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr hK_le_G
    have hcast : ((2 * h + 1 : ℕ) : ℝ) = 2 * (h : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have h6 : 2 * (h : ℝ) ≤ 6 * (G : ℝ) / (K : ℝ) := by
      calc 2 * (h : ℝ) ≤ 2 * (3 * (G : ℝ) / (K : ℝ)) := by linarith [hh_hi]
        _ = 6 * (G : ℝ) / (K : ℝ) := by ring
    calc 2 * (h : ℝ) + 1 ≤ 6 * (G : ℝ) / (K : ℝ) + 3 * ((G : ℝ) / (K : ℝ)) := by linarith
      _ = 9 * (G : ℝ) / (K : ℝ) := by ring
  have h2h1_le : ((2 * h + 1 : ℕ) : ℝ) ≤ 12 * (G : ℝ) / (K : ℝ) := by
    calc ((2 * h + 1 : ℕ) : ℝ) ≤ 9 * (G : ℝ) / (K : ℝ) := h2h1
      _ = 12 * (G : ℝ) / (K : ℝ) - 3 * ((G : ℝ) / (K : ℝ)) := by ring
      _ ≤ 12 * (G : ℝ) / (K : ℝ) := by linarith [show (0 : ℝ) ≤ (G : ℝ) / (K : ℝ) by positivity]
  have h6a : 2 * 12800000 * ((K : ℝ) ^ 3) *
      (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ))) ≤
      (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by
    have hlogQ : Real.log (Q0 : ℝ) + 5 ≤ 7 * Real.sqrt (Q0 : ℝ) := by
      have h1 := log_le_two_sqrt hQ0_pos
      have h2 : (1 : ℝ) ≤ Real.sqrt (Q0 : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hQ0_pos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Q0)
      linarith
    have hratioQ : (Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ) ≤ 7 / Real.sqrt (Q0 : ℝ) := by
      calc (Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ)
          ≤ (7 * Real.sqrt (Q0 : ℝ)) / (Real.sqrt (Q0 : ℝ) * Real.sqrt (Q0 : ℝ)) := by
            rw [Real.mul_self_sqrt hQ0_pos.le]; exact div_le_div_of_nonneg_right hlogQ hQ0_pos.le
        _ = 7 / Real.sqrt (Q0 : ℝ) := by field_simp [(Real.sqrt_pos.mpr hQ0_pos).ne']
    have hK3h3 : ((K : ℝ) ^ 3) * ((2 * h + 1 : ℕ) : ℝ) ^ 3 ≤ (12 * (G : ℝ)) ^ 3 := by
      calc ((K : ℝ) ^ 3) * ((2 * h + 1 : ℕ) : ℝ) ^ 3
          ≤ ((K : ℝ) ^ 3) * (12 * (G : ℝ) / (K : ℝ)) ^ 3 := by gcongr
        _ = (12 * (G : ℝ)) ^ 3 := by field_simp [hK_pos.ne']
    have hnum : (12 : ℝ) ^ 3 = 27 * 64 := by norm_num
    have hCQ0_pos : 0 < C_Q0 := by rw [hCQ0_def]; norm_num
    calc 2 * 12800000 * ((K : ℝ) ^ 3) *
          (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)))
        = 2 * 12800000 * (((K : ℝ) ^ 3) * ((2 * h + 1 : ℕ) : ℝ) ^ 3) *
            ((Real.log (Q0 : ℝ) + 5) / (Q0 : ℝ)) / (D1 : ℝ) := by ring
      _ ≤ 2 * 12800000 * (12 * (G : ℝ)) ^ 3 * (7 / Real.sqrt (Q0 : ℝ)) /
            ((ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ))) :=
          div_le_div₀ (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_left hK3h3 (by positivity)) hratioQ (by positivity) (by positivity))
            (by positivity) hD1_lo
      _ = (C_Q0 / (Real.sqrt (Q0 : ℝ) * ε ^ 2)) * ((B : ℝ) * (G : ℝ)) := by
          rw [hCQ0_def, mul_pow, hnum]
          field_simp [hGpos.ne', hBpos.ne', hε0.ne', (Real.sqrt_pos.mpr hQ0_pos).ne']
      _ ≤ (C_Q0 / ((10 * C_Q0 / ε ^ 4) * ε ^ 2)) * ((B : ℝ) * (G : ℝ)) := by gcongr
      _ = (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hε0.ne', hCQ0_pos.ne']
  have h6_rem : 2 * 12800000 * ((K : ℝ) ^ 3) *
      (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
       ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
       (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) ≤
      (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by
    set L : ℝ := Real.log (N : ℝ) + 1
    have hL1 : 1 ≤ L := by linarith
    have hKD2_le_G : (K : ℝ) * (D2 : ℝ) ≤ (G : ℝ) := by
      have h1 : (K : ℝ) * ((D2 : ℝ) / (G : ℝ)) ≤ 1 := by
        have hL8 : L ≤ L ^ 8 := le_self_pow₀ hL1 (by norm_num)
        have hpow : L * (N : ℝ) ^ (-(3 * τ / 2)) ≤ η_small := by
          calc L * (N : ℝ) ^ (-(3 * τ / 2))
              ≤ L ^ 8 * (N : ℝ) ^ (-(τ / 4)) :=
                mul_le_mul hL8 (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith))
                  (by positivity) (by positivity)
            _ = L ^ 8 / (N : ℝ) ^ (τ / 4) := by rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv]
            _ ≤ η_small := hsmall_b.le
        calc (K : ℝ) * ((D2 : ℝ) / (G : ℝ))
            ≤ (2000000 * L / ε ^ 2) * (8 * (N : ℝ) ^ (-(3 * τ / 2))) := by gcongr
          _ = (16000000 / ε ^ 2) * (L * (N : ℝ) ^ (-(3 * τ / 2))) := by ring
          _ ≤ (16000000 / ε ^ 2) * η_small := by gcongr
          _ ≤ 1 := by
              rw [hη_def]
              have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
              have hden : 16000000 ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
                have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
                have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
                nlinarith
              rw [mul_div_assoc', div_le_one (by positivity)]
              calc (16000000 / ε ^ 2) * ε ^ 8 = 16000000 * (ε ^ 8 / ε ^ 2) := by ring
                _ ≤ 16000000 * 1 := by
                    gcongr
                    exact (div_le_one (by positivity)).mpr hε6
                _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by linarith [hden]
      calc (K : ℝ) * (D2 : ℝ) = (K : ℝ) * ((D2 : ℝ) / (G : ℝ)) * (G : ℝ) := by field_simp [hGpos.ne']
        _ ≤ 1 * (G : ℝ) := by gcongr
        _ = (G : ℝ) := one_mul _
    have hlog_nn : 0 ≤ Real.log (D2 : ℝ) + 1 := by
      linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D2 : ℝ) by exact_mod_cast (le_trans hD1_pos_nat hD12))]
    have hL24 : (2 * L) ^ 2 ≤ (2 * L) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hL34 : (2 * L) ^ 3 ≤ (2 * L) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have ht1 : ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2) ≤
        144 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by
      calc ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2)
          ≤ ((K : ℝ) ^ 3) * ((12 * (G : ℝ) / (K : ℝ)) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4) := by
            gcongr
            exact (pow_le_pow_left₀ hlog_nn hlogD2 2).trans hL24
        _ = 144 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by field_simp [hK_pos.ne']; ring
    have ht2 : ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3) ≤
        12 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by
      calc ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3)
          ≤ ((K : ℝ) ^ 3) * ((12 * (G : ℝ) / (K : ℝ)) * (D2 : ℝ) ^ 2 * (2 * L) ^ 4) := by
            gcongr
            exact (pow_le_pow_left₀ hlog_nn hlogD2 3).trans hL34
        _ = 12 * (K : ℝ) * (G : ℝ) * ((K : ℝ) * (D2 : ℝ)) * (D2 : ℝ) * (2 * L) ^ 4 := by
            field_simp [hK_pos.ne']
        _ ≤ 12 * (K : ℝ) * (G : ℝ) * (G : ℝ) * (D2 : ℝ) * (2 * L) ^ 4 := by gcongr
        _ = 12 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by ring
    have ht3 : ((K : ℝ) ^ 3) * ((D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4) ≤
        (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by
      calc ((K : ℝ) ^ 3) * ((D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4)
          ≤ ((K : ℝ) ^ 3) * ((D2 : ℝ) ^ 3 * (2 * L) ^ 4) := by gcongr
        _ = (K : ℝ) * ((K : ℝ) * (D2 : ℝ)) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by ring
        _ ≤ (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 := by gcongr
    have hsum_num : ((K : ℝ) ^ 3) *
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
         ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
         (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) ≤
        157 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 / (D1 : ℝ) := by
      have hrew : ((K : ℝ) ^ 3) *
          (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
           ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
           (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) =
          (((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2) +
           ((K : ℝ) ^ 3) * (((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3) +
           ((K : ℝ) ^ 3) * ((D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4)) / (D1 : ℝ) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hD1_pos.le
    have hL5_sq : L ^ 5 * (N : ℝ) ^ (-(3 * τ / 2)) ≤ η_small ^ 2 := by
      have hL58 : L ^ 5 ≤ L ^ 8 := pow_le_pow_right₀ hL1 (by norm_num)
      have hsplit : (N : ℝ) ^ (-(3 * τ / 2)) = (N : ℝ) ^ (-(τ / 4)) * (N : ℝ) ^ (-(5 * τ / 4)) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      rw [hsplit]
      calc L ^ 5 * ((N : ℝ) ^ (-(τ / 4)) * (N : ℝ) ^ (-(5 * τ / 4)))
          = (L ^ 5 * (N : ℝ) ^ (-(τ / 4))) * (N : ℝ) ^ (-(5 * τ / 4)) := by ring
        _ ≤ (L ^ 8 / (N : ℝ) ^ (τ / 4)) * η_small := by
            rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv]
            have h54 : (N : ℝ) ^ (-(5 * τ / 4)) ≤ η_small := by
              have := hpow_neg_le (5 / 4) (by norm_num)
              rwa [show (5 : ℝ) / 4 * τ = 5 * τ / 4 by ring] at this
            exact mul_le_mul (div_le_div_of_nonneg_right hL58 (by positivity)) h54 (by positivity) (by positivity)
        _ ≤ η_small * η_small := by gcongr
        _ = η_small ^ 2 := (sq η_small).symm
    have hη2_le : (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / ε ^ 4) * η_small ^ 2 ≤ ε ^ 2 / 10 := by
      have hη1 : η_small ≤ ε ^ 8 / 10 ^ 16 := by
        rw [hη_def]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        nlinarith
      have hη2 : η_small ^ 2 ≤ (ε ^ 8 / 10 ^ 16) ^ 2 := pow_le_pow_left₀ hη_pos.le hη1 2
      have hε12 : ε ^ 16 ≤ ε ^ 6 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      calc (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / ε ^ 4) * η_small ^ 2
          ≤ (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / ε ^ 4) * (ε ^ 8 / 10 ^ 16) ^ 2 := by gcongr
        _ = (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / (10 ^ 16) ^ 2) * (ε ^ 16 / ε ^ 4) := by ring
        _ ≤ (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / (10 ^ 16) ^ 2) * (ε ^ 6 / ε ^ 4) := by gcongr
        _ = (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / (10 ^ 16) ^ 2) * ε ^ 2 := by
            field_simp [hε0.ne']
        _ ≤ ε ^ 2 / 10 := by nlinarith [show (0 : ℝ) ≤ ε ^ 2 by positivity]
    calc 2 * 12800000 * ((K : ℝ) ^ 3) *
          (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
           ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
           (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))
        = (2 * 12800000) * (((K : ℝ) ^ 3) *
          (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
           ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
           (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))) := by ring
      _ ≤ (2 * 12800000) * (157 * (K : ℝ) * (G : ℝ) ^ 2 * (D2 : ℝ) * (2 * L) ^ 4 / (D1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_num (by positivity)
      _ ≤ 2 * 12800000 *
            (157 * (2000000 * L / ε ^ 2) * (G : ℝ) ^ 2 * (8 * (G : ℝ) * (N : ℝ) ^ (-(3 * τ / 2))) *
              (2 * L) ^ 4 / ((ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)))) := by
          have hD2_le : (D2 : ℝ) ≤ 8 * (G : ℝ) * (N : ℝ) ^ (-(3 * τ / 2)) := by
            have := mul_le_mul_of_nonneg_right hD2_div_G hGpos.le
            rw [div_mul_cancel₀ _ hGpos.ne'] at this
            linarith
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact div_le_div₀ (by positivity) (by gcongr) (by positivity) hD1_lo
      _ = (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / ε ^ 4) *
            (L ^ 5 * (N : ℝ) ^ (-(3 * τ / 2))) * ((B : ℝ) * (G : ℝ)) := by
          field_simp [hGpos.ne', hBpos.ne', hε0.ne']; ring
      _ ≤ (2 * 12800000 * 157 * 16 * 2000 * 2000000 * 8 / ε ^ 4) * η_small ^ 2 * ((B : ℝ) * (G : ℝ)) := by
          gcongr
      _ ≤ (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by gcongr
  have hrew6 : 2 * ((K : ℝ) ^ 3) * (12800000 *
      (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ)) +
       ((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
       ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
       (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ))) =
      2 * 12800000 * ((K : ℝ) ^ 3) *
        (((2 * h + 1 : ℕ) : ℝ) ^ 3 * (Real.log (Q0 : ℝ) + 5) / ((Q0 : ℝ) * (D1 : ℝ))) +
      2 * 12800000 * ((K : ℝ) ^ 3) *
        (((2 * h + 1 : ℕ) : ℝ) ^ 2 * (D2 : ℝ) * (Real.log (D2 : ℝ) + 1) ^ 2 / (D1 : ℝ) +
         ((2 * h + 1 : ℕ) : ℝ) * (D2 : ℝ) ^ 2 * (Real.log (D2 : ℝ) + 1) ^ 3 / (D1 : ℝ) +
         (D2 : ℝ) ^ 3 * (Real.log (D2 : ℝ) + 1) ^ 4 / (D1 : ℝ)) := by ring
  rw [hrew6]
  linarith

set_option maxHeartbeats 1600000 in
/-- **Heath-Brown Type II Regime Specialization (Zero-Discrepancy Mod-`W` Projection)**:
    For every `eps in (0, 1]` and `tau in (0, 1/12)`, there exist a constant `Q0 >= 2`
    (depending ONLY on `eps`) and `N0 >= 16` such that for every modulus `W >= 1` divisible by
    all `d in [2, Q0]`, every `N >= N0`, and every balanced primitive Type II configuration
    `U <= [-B, B]^3`, `V <= [-G, G]^3` with `G0 <= ||b||_inf <= G <= 2 * G0`,
    `N^(1/3 + tau) <= G <= N^(1/2 - tau)`, and `N / (4 * G) <= B <= 4 * N / G`:
    taking `K = ceil(10^6 * (log N + 1) / eps^2)` and `h = 2 * G / K + 1`,
      `||sum_{a in U} c a * sum_{b in V, dot3 a b = 0} (beta b - t2BoxModProj G h W V beta b)||
        <= eps * sqrt(B * G) * sqrt(sum_{a in U} ||c a||^2) * sqrt(sum_{b in V} ||beta b||^2)
           + Mbeta * sqrt(sum_{a in U} ||c a||^2) * sqrt(B * G) * (G : R)^(3/2) * (N : R)^(-tau / 8)`. -/
theorem norm_typeII_sub_modProj_hb_regime
    {ε τ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hτ0 : 0 < τ) (hτ1 : τ < 1 / 12) :
    ∃ (Q0 N0 : ℕ), 2 ≤ Q0 ∧ 16 ≤ N0 ∧
      ∀ (W N B G G0 : ℕ), 1 ≤ W → (∀ d ∈ Finset.Icc 2 Q0, d ∣ W) →
        N0 ≤ N → 1 ≤ B → 1 ≤ G0 → G0 ≤ G → G ≤ 2 * G0 →
        (N : ℝ) ^ ((1 : ℝ) / 3 + τ) ≤ (G : ℝ) →
        (G : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - τ) →
        (N : ℝ) / (4 * (G : ℝ)) ≤ (B : ℝ) →
        (B : ℝ) ≤ 4 * (N : ℝ) / (G : ℝ) →
        ∀ (U V : Finset Vec3Z) (c beta : Vec3Z → ℂ) {Mbeta : ℝ},
          (∀ a ∈ U, isPrimitive3 a) → (∀ a ∈ U, vec3InfNorm a ≤ B) →
          (∀ b ∈ V, isPrimitive3 b) → (∀ b ∈ V, vec3InfNorm b ≤ G) →
          (∀ b ∈ V, G0 ≤ vec3InfNorm b) →
          0 ≤ Mbeta → (∀ b ∈ V, ‖beta b‖ ≤ Mbeta) →
          let K : ℕ := ⌈(1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2⌉₊
          let h : ℕ := 2 * G / K + 1
          ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
              (beta b - t2BoxModProj G h W V beta b)‖ ≤
            ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
              Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2) +
            Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
              (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16)) := by
  -- Step 1: Choose constant `Q0` depending only on `ε`.
  set C_Q0 : ℝ := 2 * 12800000 * 27 * 64 * 2000 * 7
  set Q0 : ℕ := max 2 ⌈(10 * C_Q0 / ε ^ 4) ^ 2⌉₊
  have hQ0_ge2 : 2 ≤ Q0 := le_max_left _ _
  have hQ0_pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (show 0 < Q0 by omega)
  have hQ0_sqrt : 10 * C_Q0 / ε ^ 4 ≤ Real.sqrt (Q0 : ℝ) := by
    have h1 : (10 * C_Q0 / ε ^ 4) ^ 2 ≤ (Q0 : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 _)
    have hnn : 0 ≤ 10 * C_Q0 / ε ^ 4 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt h1
  -- Step 2: Obtain polynomial divisor bound `d(m) <= C_div * m^(τ / 16)`.
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := exists_divisor_card_le_rpow (ε := τ / 16) (by positivity)
  set C_tau : ℝ := C_div * (2 : ℝ) ^ (τ / 16)
  have hCtau_pos : 0 < C_tau := by positivity
  -- Step 3: Collect `Tendsto ... atTop (nhds 0)` for all power-saving terms to extract a single `N0`.
  have hlim_a : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ) ^ (τ / 4)) atTop (nhds 0) := by
    simpa using tendsto_log_add_one_pow_div_rpow_zero (α := τ / 4) (by positivity) 0
  have hlim_b : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) ^ 8 / (N : ℝ) ^ (τ / 4))
      atTop (nhds 0) :=
    tendsto_log_add_one_pow_div_rpow_zero (α := τ / 4) (by positivity) 8
  have hlim_c : Tendsto (fun N : ℕ => (Real.log (N : ℝ) + 1) / (N : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds 0) := by
    simpa using tendsto_log_add_one_pow_div_rpow_zero (α := 1 / 3) (by norm_num) 1
  -- Extract thresholds from the three limits.
  set η_small : ℝ := ε ^ 8 / (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1))
  have hη_pos : 0 < η_small := by positivity
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim_a) η_small hη_pos
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hlim_b) η_small hη_pos
  obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim_c) η_small hη_pos
  set N0 : ℕ := max (max N₁ N₂) (max N₃ (max 16 (⌈Real.exp (20 + Real.log (1 / ε ^ 2))⌉₊ + 1)))
  refine ⟨Q0, N0, hQ0_ge2,
    le_trans (le_max_left 16 _) (le_trans (le_max_right N₃ _) (le_max_right _ _)), ?_⟩
  intro W N B G G0 hW hW_dvd hN hB hG0 hG0_le hG_le2 hG_lo hG_hi hB_lo hB_hi
    U V c beta Mbeta hU_prim hU_box hV_prim hV_box hV_norm hMbeta hbeta
  intro K h
  have hN16 : 16 ≤ N := le_trans (le_max_left 16 _) (le_trans (le_max_right N₃ _) (le_trans (le_max_right _ _) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hG0pos : (0 : ℝ) < (G0 : ℝ) := by exact_mod_cast hG0
  have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (le_trans hG0 hG0_le)
  have hG_le2R : (G : ℝ) ≤ 2 * (G0 : ℝ) := by exact_mod_cast hG_le2
  have hlogN_ge : 20 + Real.log (1 / ε ^ 2) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp (20 + Real.log (1 / ε ^ 2)) ≤ (N : ℝ) := by
      have hceil := Nat.le_ceil (Real.exp (20 + Real.log (1 / ε ^ 2)))
      have hNge : ⌈Real.exp (20 + Real.log (1 / ε ^ 2))⌉₊ ≤ N :=
        le_trans (Nat.le_succ _)
          (le_trans (le_max_right 16 _) (le_trans (le_max_right N₃ _) (le_trans (le_max_right _ _) hN)))
      exact le_trans hceil (by exact_mod_cast hNge)
    calc 20 + Real.log (1 / ε ^ 2)
        = Real.log (Real.exp (20 + Real.log (1 / ε ^ 2))) := (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlogN_pos : 0 < Real.log (N : ℝ) := by
    have h1 : 0 ≤ Real.log (1 / ε ^ 2) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      nlinarith
    linarith
  have hL_ge20 : 20 ≤ Real.log (N : ℝ) + 1 := by
    have h1 : 0 ≤ Real.log (1 / ε ^ 2) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity)]
      nlinarith
    linarith
  -- Extract quantitative power-saving inequalities at `N`.
  have hsmall_a : (1 : ℝ) / (N : ℝ) ^ (τ / 4) < η_small := by
    have h1 := hN₁ N (le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hsmall_b : (Real.log (N : ℝ) + 1) ^ 8 / (N : ℝ) ^ (τ / 4) < η_small := by
    have h1 := hN₂ N (le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hN)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hsmall_c : (Real.log (N : ℝ) + 1) / (N : ℝ) ^ ((1 : ℝ) / 3) < η_small := by
    have h1 := hN₃ N (le_trans (le_max_left N₃ _) (le_trans (le_max_right _ _) hN))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
  have hN_pow_ge : 1 / η_small ≤ (N : ℝ) ^ (τ / 4) := by
    rw [div_le_iff₀ hη_pos]
    have := (div_lt_iff₀ (show (0 : ℝ) < (N : ℝ) ^ (τ / 4) by positivity)).mp hsmall_a
    linarith
  -- Key ratios among `B`, `G`, `N`.
  have hBG_lo : (N : ℝ) / 4 ≤ (B : ℝ) * (G : ℝ) := by
    have := mul_le_mul_of_nonneg_right hB_lo hGpos.le
    rwa [div_mul_eq_mul_div, show (N : ℝ) * (G : ℝ) / (4 * (G : ℝ)) = (N : ℝ) / 4 by
      field_simp [hGpos.ne']] at this
  have hBG_hi : (B : ℝ) * (G : ℝ) ≤ 4 * (N : ℝ) := by
    have := mul_le_mul_of_nonneg_right hB_hi hGpos.le
    rwa [div_mul_cancel₀ _ hGpos.ne'] at this
  have hG2_div_B_lo : (N : ℝ) ^ (3 * τ) / 4 ≤ (G : ℝ) ^ 2 / (B : ℝ) := by
    have hG3 : (N : ℝ) ^ (1 + 3 * τ) ≤ (G : ℝ) ^ 3 := by
      have := Real.rpow_le_rpow (by positivity) hG_lo (by norm_num : (0 : ℝ) ≤ (3 : ℕ))
      rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
      have hexp : ((1 : ℝ) / 3 + τ) * ((3 : ℕ) : ℝ) = 1 + 3 * τ := by push_cast; ring
      rwa [hexp] at this
    have hN3t : (N : ℝ) * (N : ℝ) ^ (3 * τ) = (N : ℝ) ^ (1 + 3 * τ) := by
      rw [Real.rpow_add hNpos, Real.rpow_one]
    have hB_le : (B : ℝ) * (G : ℝ) ≤ 4 * (N : ℝ) := hBG_hi
    rw [div_le_div_iff₀ (by norm_num) hBpos]
    calc (N : ℝ) ^ (3 * τ) * (B : ℝ)
        = ((N : ℝ) ^ (3 * τ) * ((B : ℝ) * (G : ℝ))) / (G : ℝ) := by field_simp [hGpos.ne']
      _ ≤ ((N : ℝ) ^ (3 * τ) * (4 * (N : ℝ))) / (G : ℝ) := by gcongr
      _ = 4 * (N : ℝ) ^ (1 + 3 * τ) / (G : ℝ) := by rw [← hN3t]; ring
      _ ≤ 4 * (G : ℝ) ^ 3 / (G : ℝ) := by gcongr
      _ = (G : ℝ) ^ 2 * 4 := by field_simp [hGpos.ne']
  have hG_div_B_hi : (G : ℝ) / (B : ℝ) ≤ 4 * (N : ℝ) ^ (-(2 * τ)) := by
    have hG2 : (G : ℝ) ^ 2 ≤ (N : ℝ) ^ (1 - 2 * τ) := by
      have := Real.rpow_le_rpow hGpos.le hG_hi (by norm_num : (0 : ℝ) ≤ (2 : ℕ))
      rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
      have hexp : ((1 : ℝ) / 2 - τ) * ((2 : ℕ) : ℝ) = 1 - 2 * τ := by push_cast; ring
      rwa [hexp] at this
    have h1 : (N : ℝ) ^ (1 - 2 * τ) / (N : ℝ) = (N : ℝ) ^ (-(2 * τ)) := by
      rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le]
      field_simp [hNpos.ne']
    rw [div_le_iff₀ hBpos]
    calc (G : ℝ) = (G : ℝ) ^ 2 / (G : ℝ) := by field_simp [hGpos.ne']
      _ ≤ (N : ℝ) ^ (1 - 2 * τ) / (G : ℝ) := by gcongr
      _ = 4 * ((N : ℝ) ^ (1 - 2 * τ) / (N : ℝ)) * ((N : ℝ) / (4 * (G : ℝ))) := by
          field_simp [hNpos.ne', hGpos.ne']
      _ ≤ 4 * (N : ℝ) ^ (-(2 * τ)) * (B : ℝ) := by rw [h1]; gcongr
  have hB_div_G2_hi : (B : ℝ) / (G : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ (-(3 * τ)) := by
    have hG3 : (N : ℝ) ^ (1 + 3 * τ) ≤ (G : ℝ) ^ 3 := by
      have := Real.rpow_le_rpow (by positivity) hG_lo (by norm_num : (0 : ℝ) ≤ (3 : ℕ))
      rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
      have hexp : ((1 : ℝ) / 3 + τ) * ((3 : ℕ) : ℝ) = 1 + 3 * τ := by push_cast; ring
      rwa [hexp] at this
    have h1 : (N : ℝ) / (N : ℝ) ^ (1 + 3 * τ) = (N : ℝ) ^ (-(3 * τ)) := by
      rw [Real.rpow_add hNpos, Real.rpow_one, Real.rpow_neg hNpos.le]
      field_simp [hNpos.ne']
    calc (B : ℝ) / (G : ℝ) ^ 2
        = ((B : ℝ) * (G : ℝ)) / (G : ℝ) ^ 3 := by field_simp [hGpos.ne']
      _ ≤ (4 * (N : ℝ)) / (N : ℝ) ^ (1 + 3 * τ) :=
          div_le_div₀ (by positivity) hBG_hi (by positivity) hG3
      _ = 4 * ((N : ℝ) / (N : ℝ) ^ (1 + 3 * τ)) := by ring
      _ = 4 * (N : ℝ) ^ (-(3 * τ)) := by rw [h1]
  -- Choose `D1`, `D2`, `tauMaxV`.
  set D1 : ℕ := ⌊(ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ))⌋₊
  set D2 : ℕ := ⌈((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2)⌉₊
  set tauMaxV : ℝ := C_tau * (N : ℝ) ^ (τ / 16)
  have htauV_nn : 0 ≤ tauMaxV := by positivity
  have htauV_le : ∀ m ∈ Finset.Icc 1 (2 * G ^ 2), (m.divisors.card : ℝ) ≤ tauMaxV := by
    intro m hm
    have ⟨hm1, hmhi⟩ := Finset.mem_Icc.mp hm
    have h1 := hCdiv m hm1
    have h2 : (m : ℝ) ≤ 2 * (N : ℝ) := by
      have hmR : (m : ℝ) ≤ 2 * (G : ℝ) ^ 2 := by exact_mod_cast hmhi
      have hG2 : (G : ℝ) ^ 2 ≤ (N : ℝ) := by
        have hG_half : (G : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) :=
          hG_hi.trans (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith))
        have := Real.rpow_le_rpow hGpos.le hG_half (by norm_num : (0 : ℝ) ≤ (2 : ℕ))
        rw [← Real.rpow_mul hNpos.le, Real.rpow_natCast] at this
        have hexp : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [hexp, Real.rpow_one] at this
        exact this
      linarith
    have h3 : (m : ℝ) ^ (τ / 16) ≤ (2 * (N : ℝ)) ^ (τ / 16) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m) h2 (by positivity)
    rw [Real.mul_rpow (by norm_num) hNpos.le] at h3
    calc (m.divisors.card : ℝ) ≤ C_div * (m : ℝ) ^ (τ / 16) := h1
      _ ≤ C_div * ((2 : ℝ) ^ (τ / 16) * (N : ℝ) ^ (τ / 16)) :=
          mul_le_mul_of_nonneg_left h3 hCdiv_pos.le
      _ = tauMaxV := by dsimp only [tauMaxV, C_tau]; ring
  -- Useful power comparisons: `N^(τ/4) ≤ N^(τ/2) ≤ N^(3τ/2) ≤ N^(2τ) ≤ N^(3τ)`.
  have hpow_14_3 : (N : ℝ) ^ (τ / 4) ≤ (N : ℝ) ^ (3 * τ) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  have hN_pow_neg : (N : ℝ) ^ (-(τ / 4)) < η_small := by
    rwa [Real.rpow_neg hNpos.le, ← one_div]
  have hQ0_le_D1_real : (Q0 : ℝ) + 1 ≤ (ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)) := by
    have h1 : ((Q0 : ℝ) + 1) * (8000 / ε ^ 2) ≤ 1 / η_small := by
      dsimp only [η_small]
      rw [one_div_div]
      have hε_le : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have hC1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by nlinarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have hQ1 : (0 : ℝ) < (Q0 : ℝ) + 1 := by positivity
      calc ((Q0 : ℝ) + 1) * 8000 * ε ^ 8
          ≤ ((Q0 : ℝ) + 1) * 8000 * ε ^ 2 := by gcongr
        _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) * ε ^ 2 := by
            have : (8000 : ℝ) ≤ 10 ^ 16 * (1 + C_tau ^ 2) := by linarith
            nlinarith [mul_pos hQ1 (show (0 : ℝ) < ε ^ 2 by positivity)]
    calc (Q0 : ℝ) + 1
        = ((Q0 : ℝ) + 1) * (8000 / ε ^ 2) * (ε ^ 2 / 8000) := by field_simp [hε0.ne']
      _ ≤ (1 / η_small) * (ε ^ 2 / 8000) := by gcongr
      _ ≤ (N : ℝ) ^ (τ / 4) * (ε ^ 2 / 8000) := by gcongr
      _ ≤ (N : ℝ) ^ (3 * τ) * (ε ^ 2 / 8000) := by gcongr
      _ = (ε ^ 2 / 2000) * ((N : ℝ) ^ (3 * τ) / 4) := by ring
      _ ≤ (ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)) := by gcongr
  have hD1_lo : (ε ^ 2 / 2000) * ((G : ℝ) ^ 2 / (B : ℝ)) ≤ (D1 : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ)))
    linarith [hQ0_le_D1_real]
  have hD1_hi : (D1 : ℝ) ≤ (ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ)) :=
    Nat.floor_le (by positivity)
  have hQ0D1 : Q0 ≤ D1 := by
    have : (Q0 : ℝ) ≤ (D1 : ℝ) := by linarith [hQ0_le_D1_real, hD1_lo]
    exact_mod_cast this
  have hD1_pos_nat : 1 ≤ D1 := le_trans (by omega : 1 ≤ Q0) hQ0D1
  have hD1_pos : (0 : ℝ) < (D1 : ℝ) := by exact_mod_cast hD1_pos_nat
  have hD2_lo : ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2) ≤ (D2 : ℝ) := Nat.le_ceil _
  have hD2_hi : (D2 : ℝ) ≤ 2 * ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2) := by
    have h1 := Nat.ceil_lt_add_one (a := ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2)) (by positivity)
    have h2 : (1 : ℝ) ≤ ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 2) := Real.one_le_rpow hNge1 (by positivity)
      have hG2B : (1 : ℝ) ≤ (G : ℝ) ^ 2 / (B : ℝ) := by
        have hε2 : ε ^ 2 / 2000 ≤ 1 := by nlinarith [hε0, hε1]
        have hQ1 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        exact hQ1.trans (hQ0_le_D1_real.trans (mul_le_of_le_one_left (by positivity) hε2))
      exact le_mul_of_one_le_right (by linarith) hN1 |> le_trans hG2B
    linarith
  have hD12 : D1 ≤ D2 := by
    have h1 : (D1 : ℝ) ≤ (D2 : ℝ) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 2) := Real.one_le_rpow hNge1 (by positivity)
      have hε2 : ε ^ 2 / 1000 ≤ 1 := by nlinarith [hε0, hε1]
      calc (D1 : ℝ) ≤ (ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ)) := hD1_hi
        _ ≤ 1 * ((G : ℝ) ^ 2 / (B : ℝ)) := by gcongr
        _ = (G : ℝ) ^ 2 / (B : ℝ) := one_mul _
        _ ≤ ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2) := le_mul_of_one_le_right (by positivity) hN1
        _ ≤ (D2 : ℝ) := hD2_lo
    exact_mod_cast h1
  have hD2_pos : (0 : ℝ) < (D2 : ℝ) := by exact_mod_cast (le_trans hD1_pos_nat hD12)
  -- Bounds on `K` and `h`.
  have hK_lo : (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 ≤ (K : ℝ) := Nat.le_ceil _
  have h1_le_Kraw : (1 : ℝ) ≤ (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 := by
    rw [one_le_div (by positivity)]
    have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
    linarith [hL_ge20]
  have hK_hi : (K : ℝ) ≤ (2000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 := by
    have h1 : (K : ℝ) < (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 + 1 :=
      Nat.ceil_lt_add_one (a := (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2) (by positivity)
    calc (K : ℝ) ≤ (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 + 1 := h1.le
      _ ≤ (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 +
            (1000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 := by linarith [h1_le_Kraw]
      _ = (2000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2 := by ring
  have hK_pos_nat : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := h1_le_Kraw.trans hK_lo
    exact_mod_cast this
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
  have hh_pos : 1 ≤ h := Nat.succ_le_succ (Nat.zero_le _)
  have hcov : 2 * G < K * h := by
    dsimp only [h]
    exact Nat.lt_mul_div_succ (2 * G) (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos_nat)
  have hK_le_G : (K : ℝ) ≤ (G : ℝ) := by
    have hN13 : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (G : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hG_lo
    have h1 : (K : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 := by
      calc (K : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)
          ≤ ((2000000 : ℝ) * (Real.log (N : ℝ) + 1) / ε ^ 2) / (N : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
        _ = (2000000 / ε ^ 2) * ((Real.log (N : ℝ) + 1) / (N : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ (2000000 / ε ^ 2) * η_small := by gcongr
        _ ≤ 1 := by
            dsimp only [η_small]
            have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
            have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by linarith [sq_nonneg C_tau]
            have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
            have h12 : (1 : ℝ) ≤ (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h1 h2
            have hden : (2000000 : ℝ) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
              calc (2000000 : ℝ) ≤ 10 ^ 16 * 1 := by norm_num
                _ ≤ 10 ^ 16 * ((1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left h12 (by positivity)
                _ = 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by ring
            rw [mul_div_assoc', div_le_one (by positivity)]
            calc (2000000 / ε ^ 2) * ε ^ 8 = 2000000 * (ε ^ 8 / ε ^ 2) := by ring
              _ ≤ 2000000 * 1 := by
                  gcongr
                  exact (div_le_one (by positivity)).mpr hε6
              _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by linarith [hden]
    calc (K : ℝ) = ((K : ℝ) / (N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
          field_simp [(show (0 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 3) by positivity).ne']
      _ ≤ 1 * (N : ℝ) ^ ((1 : ℝ) / 3) := by gcongr
      _ ≤ (G : ℝ) := by linarith
  have hh_hi : (h : ℝ) ≤ 3 * (G : ℝ) / (K : ℝ) := by
    have hdiv : ((2 * G / K : ℕ) : ℝ) ≤ 2 * (G : ℝ) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos]
      exact_mod_cast Nat.div_mul_le_self (2 * G) K
    have h1 : (1 : ℝ) ≤ (G : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr hK_le_G
    have hcast : (h : ℝ) = ((2 * G / K : ℕ) : ℝ) + 1 := by dsimp only [h]; push_cast; rfl
    calc (h : ℝ) = ((2 * G / K : ℕ) : ℝ) + 1 := hcast
      _ ≤ 2 * (G : ℝ) / (K : ℝ) + (G : ℝ) / (K : ℝ) := by linarith [hdiv, h1]
      _ = 3 * (G : ℝ) / (K : ℝ) := by ring
  -- Apply `typeII_prim_bilinear_sub_modProj_le`.
  have hbase := typeII_prim_bilinear_sub_modProj_le U V hB hU_prim hU_box hV_prim hV_box
    hG0 hG0_le hV_norm (by omega : 1 ≤ Q0) hW hW_dvd hD1_pos_nat hQ0D1 hD12 hh_pos hcov
    c beta hMbeta hbeta htauV_nn htauV_le
  -- Bound the bracket `F <= ε^2 * B * G` and the thin-annulus term.
  have hD2_div_G : (D2 : ℝ) / (G : ℝ) ≤ 8 * (N : ℝ) ^ (-(3 * τ / 2)) := by
    have hpow : (N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 2) = (N : ℝ) ^ (-(3 * τ / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    calc (D2 : ℝ) / (G : ℝ)
        ≤ (2 * ((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2)) / (G : ℝ) := by gcongr
      _ = 2 * ((G : ℝ) / (B : ℝ)) * (N : ℝ) ^ (τ / 2) := by field_simp [hGpos.ne']
      _ ≤ 2 * (4 * (N : ℝ) ^ (-(2 * τ))) * (N : ℝ) ^ (τ / 2) := by gcongr
      _ = 8 * ((N : ℝ) ^ (-(2 * τ)) * (N : ℝ) ^ (τ / 2)) := by ring
      _ = 8 * (N : ℝ) ^ (-(3 * τ / 2)) := by rw [hpow]
  have hlogD2 : Real.log (D2 : ℝ) + 1 ≤ 2 * (Real.log (N : ℝ) + 1) := by
    have hD2_le_N : (D2 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      have h1 : (D2 : ℝ) ≤ 8 * (G : ℝ) * (N : ℝ) ^ (-(3 * τ / 2)) := by
        have := mul_le_mul_of_nonneg_right hD2_div_G hGpos.le
        rw [div_mul_cancel₀ _ hGpos.ne'] at this
        linarith
      have h2 : (N : ℝ) ^ (-(3 * τ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNge1 (by linarith)
      have h3 : (G : ℝ) ≤ (N : ℝ) := by
        calc (G : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - τ) := hG_hi
          _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
          _ = (N : ℝ) := Real.rpow_one _
      have h4 : 8 * (N : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
        rw [show (N : ℝ) ^ (2 : ℝ) = (N : ℝ) ^ (2 : ℕ) by exact_mod_cast Real.rpow_natCast (N : ℝ) 2]
        have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        calc 8 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hNpos.le
          _ = (N : ℝ) ^ (2 : ℕ) := (sq (N : ℝ)).symm
      calc (D2 : ℝ) ≤ 8 * (G : ℝ) * (N : ℝ) ^ (-(3 * τ / 2)) := h1
        _ ≤ 8 * (G : ℝ) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ 8 * (N : ℝ) := by linarith
        _ ≤ (N : ℝ) ^ (2 : ℝ) := h4
    have hlog_le : Real.log (D2 : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      calc Real.log (D2 : ℝ) ≤ Real.log ((N : ℝ) ^ (2 : ℝ)) := Real.log_le_log hD2_pos hD2_le_N
        _ = 2 * Real.log (N : ℝ) := Real.log_rpow hNpos 2
    linarith
  have hlog_ratio : Real.log ((D2 : ℝ) / (D1 : ℝ)) ≤ 2 * (Real.log (N : ℝ) + 1) := by
    have hdiv_le : (D2 : ℝ) / (D1 : ℝ) ≤ (D2 : ℝ) := div_le_self hD2_pos.le (by exact_mod_cast hD1_pos_nat)
    have h1 := Real.log_le_log (div_pos hD2_pos hD1_pos) hdiv_le
    linarith
  have hlog_ratio_nn : 0 ≤ Real.log ((D2 : ℝ) / (D1 : ℝ)) :=
    Real.log_nonneg ((one_le_div hD1_pos).mpr (by exact_mod_cast hD12))
  -- Common `N^(-τ/4)` dominance bound: for `c >= 1/4`, `N^(-c * τ) <= η_small`.
  have hpow_neg_le : ∀ c : ℝ, (1 : ℝ) / 4 ≤ c → (N : ℝ) ^ (-(c * τ)) ≤ η_small := fun c hc => by
    have hexp : -(c * τ) ≤ -(τ / 4) := by
      have := mul_le_mul_of_nonneg_right hc hτ0.le
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le hNge1 hexp).trans hN_pow_neg.le
  -- Bound each of the 6 terms in the `L2(beta)` bracket by a fraction of `ε^2 * B * G`.
  have hT1 : 2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) ≤ (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by
    have hG0_ge : (G : ℝ) / 2 ≤ (G0 : ℝ) := by linarith
    have h1 : 4 * (B : ℝ) ^ 2 / (G0 : ℝ) ≤ 8 * (B : ℝ) ^ 2 / (G : ℝ) := by
      calc 4 * (B : ℝ) ^ 2 / (G0 : ℝ) ≤ 4 * (B : ℝ) ^ 2 / ((G : ℝ) / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hG0_ge
        _ = 8 * (B : ℝ) ^ 2 / (G : ℝ) := by ring
    have h2 : 8 * (B : ℝ) ^ 2 / (G : ℝ) ≤ 32 * (N : ℝ) ^ (-(3 * τ)) * ((B : ℝ) * (G : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hB_div_G2_hi (show (0 : ℝ) ≤ 8 * (B : ℝ) * (G : ℝ) by positivity)
      have hl : (B : ℝ) / (G : ℝ) ^ 2 * (8 * (B : ℝ) * (G : ℝ)) = 8 * (B : ℝ) ^ 2 / (G : ℝ) := by
        field_simp [hGpos.ne']
      linarith
    have h3 : 4 * (B : ℝ) + 1 ≤ 5 * (B : ℝ) := by
      have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      linarith
    have h4 : 5 * (B : ℝ) ≤ 5 * (N : ℝ) ^ (-(τ / 4)) * ((B : ℝ) * (G : ℝ)) := by
      have hG_ge : (N : ℝ) ^ (τ / 4) ≤ (G : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)).trans hG_lo
      have hinv : 1 / (G : ℝ) ≤ (N : ℝ) ^ (-(τ / 4)) := by
        rw [Real.rpow_neg hNpos.le, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hG_ge
      calc 5 * (B : ℝ) = 5 * (1 / (G : ℝ)) * ((B : ℝ) * (G : ℝ)) := by field_simp [hGpos.ne']
        _ ≤ 5 * (N : ℝ) ^ (-(τ / 4)) * ((B : ℝ) * (G : ℝ)) := by gcongr
    have hη_le : 74 * η_small ≤ ε ^ 2 / 10 := by
      dsimp only [η_small]
      have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by linarith [sq_nonneg C_tau]
      have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
      have h12 : (1 : ℝ) ≤ (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h1 h2
      have hden : (740 : ℝ) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
        calc (740 : ℝ) ≤ 10 ^ 16 * 1 := by norm_num
          _ ≤ 10 ^ 16 * ((1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left h12 (by positivity)
          _ = 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by ring
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      calc 74 * ε ^ 8 * 10 = 740 * ε ^ 8 := by ring
        _ ≤ (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) * ε ^ 2 :=
            mul_le_mul hden hε6 (by positivity) (by positivity)
        _ = ε ^ 2 * (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) := by ring
    have h3τ : (N : ℝ) ^ (-(3 * τ)) ≤ η_small := hpow_neg_le 3 (by norm_num)
    calc 2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1)
        ≤ 2 * (32 * η_small * ((B : ℝ) * (G : ℝ)) + 5 * η_small * ((B : ℝ) * (G : ℝ))) := by
          have h2' : 8 * (B : ℝ) ^ 2 / (G : ℝ) ≤ 32 * η_small * ((B : ℝ) * (G : ℝ)) :=
            h2.trans (by gcongr)
          have h4' : 5 * (B : ℝ) ≤ 5 * η_small * ((B : ℝ) * (G : ℝ)) :=
            h4.trans (by gcongr)
          linarith
      _ = (74 * η_small) * ((B : ℝ) * (G : ℝ)) := by ring
      _ ≤ (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by gcongr
  have hG_le_B : (G : ℝ) ≤ (B : ℝ) := by
    have h1 : (G : ℝ) / (B : ℝ) ≤ 1 := by
      calc (G : ℝ) / (B : ℝ) ≤ 4 * (N : ℝ) ^ (-(2 * τ)) := hG_div_B_hi
        _ ≤ 4 * η_small := by gcongr; exact hpow_neg_le 2 (by norm_num)
        _ ≤ 1 := by
            dsimp only [η_small]
            have hε8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
            have h1 : (1 : ℝ) ≤ 1 + C_tau ^ 2 := by linarith [sq_nonneg C_tau]
            have h2 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
            have h12 : (1 : ℝ) ≤ (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := one_le_mul_of_one_le_of_one_le h1 h2
            have hden : (4 : ℝ) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
              calc (4 : ℝ) ≤ 10 ^ 16 * 1 := by norm_num
                _ ≤ 10 ^ 16 * ((1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left h12 (by positivity)
                _ = 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by ring
            rw [mul_div_assoc', div_le_one (by positivity)]
            linarith
    exact (div_le_one hBpos).mp h1
  have hT2 : 2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 ≤
      (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
    have hD1_le_G : (D1 : ℝ) ≤ (G : ℝ) := by
      have hε2 : ε ^ 2 / 1000 ≤ 1 := by
        have := pow_le_one₀ hε0.le hε1 (n := 2)
        linarith
      calc (D1 : ℝ) ≤ (ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ)) := hD1_hi
        _ ≤ 1 * ((G : ℝ) ^ 2 / (B : ℝ)) := by gcongr
        _ = (G : ℝ) * ((G : ℝ) / (B : ℝ)) := by ring
        _ ≤ (G : ℝ) * 1 := by gcongr; exact (div_le_one hBpos).mpr hG_le_B
        _ = (G : ℝ) := mul_one _
    have hBG0 : 2 * (B : ℝ) / (G0 : ℝ) + 1 ≤ 5 * (B : ℝ) / (G : ℝ) := by
      have hG0_ge : (G : ℝ) / 2 ≤ (G0 : ℝ) := by linarith
      have h1 : 2 * (B : ℝ) / (G0 : ℝ) ≤ 4 * (B : ℝ) / (G : ℝ) := by
        calc 2 * (B : ℝ) / (G0 : ℝ) ≤ 2 * (B : ℝ) / ((G : ℝ) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hG0_ge
          _ = 4 * (B : ℝ) / (G : ℝ) := by ring
      have h2 : (1 : ℝ) ≤ (B : ℝ) / (G : ℝ) := (one_le_div hGpos).mpr hG_le_B
      calc 2 * (B : ℝ) / (G0 : ℝ) + 1 ≤ 4 * (B : ℝ) / (G : ℝ) + (B : ℝ) / (G : ℝ) := by linarith [h1, h2]
        _ = 5 * (B : ℝ) / (G : ℝ) := by ring
    calc 2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2
        ≤ 2 * (3 * (G : ℝ) * (D1 : ℝ)) * (5 * (B : ℝ) / (G : ℝ)) ^ 2 := by
          have hsq1 : (D1 : ℝ) ^ 2 ≤ (G : ℝ) * (D1 : ℝ) := by
            rw [sq]
            exact mul_le_mul_of_nonneg_right hD1_le_G hD1_pos.le
          have hsq2 : (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 ≤ (5 * (B : ℝ) / (G : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hBG0 2
          exact mul_le_mul (by linarith) hsq2 (by positivity) (by positivity)
      _ = 150 * (B : ℝ) ^ 2 * (D1 : ℝ) / (G : ℝ) := by field_simp [hGpos.ne']; ring
      _ ≤ 150 * (B : ℝ) ^ 2 * ((ε ^ 2 / 1000) * ((G : ℝ) ^ 2 / (B : ℝ))) / (G : ℝ) := by gcongr
      _ = (150 / 1000) * ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by field_simp [hBpos.ne', hGpos.ne']
      _ ≤ (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
          have hnn : (0 : ℝ) ≤ ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by positivity
          linarith
  have hT3 : (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) ≤
      (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by
    have hG0_ge : (G : ℝ) / 2 ≤ (G0 : ℝ) := by linarith
    have h1 : 1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)) ≤
        4096 * (N : ℝ) ^ (-(τ / 2)) * ((B : ℝ) * (G : ℝ)) := by
      have hG02 : (G : ℝ) ^ 2 / 4 ≤ (G0 : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hG0_ge 2
        linarith
      have hden : (G : ℝ) ^ 4 * (N : ℝ) ^ (τ / 2) / (4 * (B : ℝ)) ≤ (G0 : ℝ) ^ 2 * (D2 : ℝ) := by
        calc (G : ℝ) ^ 4 * (N : ℝ) ^ (τ / 2) / (4 * (B : ℝ))
            = ((G : ℝ) ^ 2 / 4) * (((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2)) := by ring
          _ ≤ (G0 : ℝ) ^ 2 * (D2 : ℝ) := mul_le_mul hG02 hD2_lo (by positivity) (by positivity)
      calc 1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))
          ≤ 1024 * (G : ℝ) ^ 5 / ((G : ℝ) ^ 4 * (N : ℝ) ^ (τ / 2) / (4 * (B : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = 4096 * (1 / (N : ℝ) ^ (τ / 2)) * ((B : ℝ) * (G : ℝ)) := by
            field_simp [hGpos.ne', hBpos.ne', (show (0 : ℝ) < (N : ℝ) ^ (τ / 2) by positivity).ne']; norm_num
        _ = 4096 * (N : ℝ) ^ (-(τ / 2)) * ((B : ℝ) * (G : ℝ)) := by
            rw [Real.rpow_neg hNpos.le, one_div]
    have htau2 : 1 + tauMaxV ^ 2 ≤ (1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 8) := Real.one_le_rpow hNge1 (by positivity)
      have hsq : tauMaxV ^ 2 = C_tau ^ 2 * (N : ℝ) ^ (τ / 8) := by
        dsimp only [tauMaxV]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (τ / 16)) 2, ← Real.rpow_mul hNpos.le]
        congr 2; ring
      rw [hsq]
      linarith
    have hcomb : (N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 2)) ≤ η_small := by
      rw [← Real.rpow_add hNpos, show τ / 8 + -(τ / 2) = -(3 / 8 * τ) by ring]
      exact hpow_neg_le (3 / 8) (by norm_num)
    have hη_le : 4096 * (1 + C_tau ^ 2) * η_small ≤ ε ^ 2 / 10 := by
      dsimp only [η_small]
      have hε6 : ε ^ 8 ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le hε1 (by norm_num)
      have hQ1 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      have hden : 40960 * (1 + C_tau ^ 2) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
        calc 40960 * (1 + C_tau ^ 2) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * 1 := by
              have hC0 : (0 : ℝ) ≤ 1 + C_tau ^ 2 := by positivity
              linarith
          _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left hQ1 (by positivity)
      calc 4096 * (1 + C_tau ^ 2) * ε ^ 8 * 10
          = (40960 * (1 + C_tau ^ 2)) * ε ^ 8 := by ring
        _ ≤ (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) * ε ^ 2 :=
            mul_le_mul hden hε6 (by positivity) (by positivity)
        _ = ε ^ 2 * (10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1)) := by ring
    calc (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ)))
        ≤ ((1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8)) * (4096 * (N : ℝ) ^ (-(τ / 2)) * ((B : ℝ) * (G : ℝ))) :=
          mul_le_mul htau2 h1 (by positivity) (by positivity)
      _ = 4096 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 2))) * ((B : ℝ) * (G : ℝ)) := by ring
      _ ≤ 4096 * (1 + C_tau ^ 2) * η_small * ((B : ℝ) * (G : ℝ)) := by gcongr
      _ ≤ (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) := by gcongr
  have hT4 : 2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
        8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
        4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) ≤ (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) :=
    typeII_hb_T4_le hε0 hε1 hτ0 rfl hQ0_pos hNpos hNge1 hBpos hG0pos hGpos
      hG_le2R hG_le_B hL_ge20 hsmall_b hG_div_B_hi hD1_lo hD2_div_G hK_pos_nat hK_pos
      hK_lo hh_hi hlog_ratio hlog_ratio_nn hpow_neg_le
  have hT5 : 2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
          Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) ≤
      (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) :=
    typeII_hb_T5_le hε0 hε1 rfl hQ0_pos hB hG0 hBpos hG0pos hGpos
      hG_le2R hG_le_B hL_ge20 hD2_div_G hK_pos hK_lo hh_hi hlog_ratio hlog_ratio_nn hpow_neg_le
  have hT45 : 2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
        8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
        4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
      2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
        ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
          Real.log ((D2 : ℝ) / (D1 : ℝ)) +
         (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) ≤
      (2 * ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by
    calc _ ≤ (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) + (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := add_le_add hT4 hT5
      _ = (2 * ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) := by ring
  have hT6 : 2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 ≤
      (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) :=
    typeII_hb_T6_le hε0 hε1 hτ0 rfl rfl hQ0_ge2 hQ0_pos hQ0_sqrt hNpos hNge1 hBpos hGpos
      hL_ge20 hsmall_b hD1_pos_nat hD1_pos hD12 hD1_lo hD2_div_G hlogD2 hK_pos hK_le_G
      hK_hi hh_hi hpow_neg_le
  -- Bound the thin-annulus term.
  have hThin : (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ))) ≤
      Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3 * (N : ℝ) ^ (-(τ / 8)) := by
    have hmin : min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)) ≤ 2 * (G : ℝ) ^ 2 / (D2 : ℝ) := min_le_right _ _
    have hD2_inv : 2 * (G : ℝ) ^ 2 / (D2 : ℝ) ≤ 2 * (B : ℝ) * (N : ℝ) ^ (-(τ / 2)) := by
      calc 2 * (G : ℝ) ^ 2 / (D2 : ℝ)
          ≤ 2 * (G : ℝ) ^ 2 / (((G : ℝ) ^ 2 / (B : ℝ)) * (N : ℝ) ^ (τ / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hD2_lo
        _ = 2 * (B : ℝ) * (1 / (N : ℝ) ^ (τ / 2)) := by
            field_simp [hGpos.ne', hBpos.ne', (show (0 : ℝ) < (N : ℝ) ^ (τ / 2) by positivity).ne']
        _ = 2 * (B : ℝ) * (N : ℝ) ^ (-(τ / 2)) := by rw [Real.rpow_neg hNpos.le, one_div]
    have htau2 : 1 + tauMaxV ^ 2 ≤ (1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8) := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ (τ / 8) := Real.one_le_rpow hNge1 (by positivity)
      have hsq : tauMaxV ^ 2 = C_tau ^ 2 * (N : ℝ) ^ (τ / 8) := by
        dsimp only [tauMaxV]
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (τ / 16)) 2, ← Real.rpow_mul hNpos.le]
        congr 2; ring
      rw [hsq]
      linarith
    have hconst_le : 69984 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 4)) ≤ 1 := by
      have h1 : 69984 * (1 + C_tau ^ 2) * η_small ≤ 1 := by
        dsimp only [η_small]
        have hε8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε0.le hε1
        have hQ1 : (1 : ℝ) ≤ (Q0 : ℝ) + 1 := by linarith
        rw [mul_div_assoc', div_le_one (by positivity)]
        have hden : 69984 * (1 + C_tau ^ 2) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by
          calc 69984 * (1 + C_tau ^ 2) ≤ 10 ^ 16 * (1 + C_tau ^ 2) * 1 := by
                have hC0 : (0 : ℝ) ≤ 1 + C_tau ^ 2 := by positivity
                linarith
            _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hQ1 (by positivity)
        calc 69984 * (1 + C_tau ^ 2) * ε ^ 8 ≤ (69984 * (1 + C_tau ^ 2)) * 1 :=
              mul_le_mul_of_nonneg_left hε8 (by positivity)
          _ ≤ 10 ^ 16 * (1 + C_tau ^ 2) * ((Q0 : ℝ) + 1) := by linarith [hden]
      exact (mul_le_mul_of_nonneg_left hN_pow_neg.le (by positivity)).trans h1
    have hpow_eq : (N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 2)) =
        (N : ℝ) ^ (-(τ / 4)) * (N : ℝ) ^ (-(τ / 8)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 1; ring
    calc (1 + tauMaxV ^ 2) * (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * min (G : ℝ) (2 * (G : ℝ) ^ 2 / (D2 : ℝ)))
        ≤ ((1 + C_tau ^ 2) * (N : ℝ) ^ (τ / 8)) *
            (34992 * Mbeta ^ 2 * (G : ℝ) ^ 4 * (2 * (B : ℝ) * (N : ℝ) ^ (-(τ / 2)))) :=
          mul_le_mul htau2 (mul_le_mul_of_nonneg_left (hmin.trans hD2_inv) (by positivity))
            (by positivity) (by positivity)
      _ = (69984 * (1 + C_tau ^ 2) * ((N : ℝ) ^ (τ / 8) * (N : ℝ) ^ (-(τ / 2)))) *
            (Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3) := by ring
      _ = (69984 * (1 + C_tau ^ 2) * (N : ℝ) ^ (-(τ / 4))) *
            (Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3 * (N : ℝ) ^ (-(τ / 8))) := by
          rw [hpow_eq]; ring
      _ ≤ 1 * (Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3 * (N : ℝ) ^ (-(τ / 8))) :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ = Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3 * (N : ℝ) ^ (-(τ / 8)) := one_mul _
  -- Combine `hT1..hT6` and `hThin`, then take square roots via `sqrt(A + B) <= sqrt A + sqrt B`.
  have hL2c_nn : 0 ≤ ∑ a ∈ U, ‖c a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL2b_nn : 0 ≤ ∑ b ∈ V, ‖beta b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_le : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
        (beta b - t2BoxModProj G h W V beta b)‖ ^ 2 ≤
      (ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2)) ^ 2 +
      (Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16))) ^ 2 := by
    have hbr :
        2 * (4 * (B : ℝ) ^ 2 / (G0 : ℝ) + 4 * (B : ℝ) + 1) +
        2 * (2 * (G : ℝ) * (D1 : ℝ) + (D1 : ℝ) ^ 2) * (2 * (B : ℝ) / (G0 : ℝ) + 1) ^ 2 +
        (1 + tauMaxV ^ 2) * (1024 * (G : ℝ) ^ 5 / ((G0 : ℝ) ^ 2 * (D2 : ℝ))) +
        2 * (32 * (G : ℝ) * ((8 * G * h : ℕ) : ℝ) ^ 2 / ((G0 : ℝ) ^ 2 * (D1 : ℝ)) +
              8 * ((8 * G * h : ℕ) : ℝ) ^ 2 / (G0 : ℝ) ^ 2 * Real.log ((D2 : ℝ) / (D1 : ℝ)) +
              4 * (G : ℝ) * (D2 : ℝ) + 2 * (D2 : ℝ) ^ 2) +
        2 * (2 * (G : ℝ) / (G0 : ℝ) + 1) *
          ((24 * (B : ℝ) * ((8 * G * h : ℕ) : ℝ) / (G0 : ℝ) + 6 * ((8 * G * h : ℕ) : ℝ)) *
            Real.log ((D2 : ℝ) / (D1 : ℝ)) +
           (24 * (B : ℝ) / (G0 : ℝ) + 24 * (B : ℝ) + 18) * (D2 : ℝ)) +
        2 * ((K : ℝ) ^ 3) * t2SharpLSFactorNoTau h Q0 D1 D2 ≤
        ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by
      calc _ ≤ (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) + (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) +
            (ε ^ 2 / 10) * ((B : ℝ) * (G : ℝ)) + (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) +
            (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) + (ε ^ 2 / 5) * ((B : ℝ) * (G : ℝ)) :=
            (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hT1 hT2) hT3) hT4) hT5) hT6)
        _ = ε ^ 2 * ((B : ℝ) * (G : ℝ)) := by ring
    have h1 : (ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2)) ^ 2 =
        (∑ a ∈ U, ‖c a‖ ^ 2) * (ε ^ 2 * ((B : ℝ) * (G : ℝ)) * (∑ b ∈ V, ‖beta b‖ ^ 2)) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hL2c_nn,
        Real.sq_sqrt hL2b_nn]
      ring
    have h2 : (Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16))) ^ 2 =
        (∑ a ∈ U, ‖c a‖ ^ 2) * (Mbeta ^ 2 * ((B : ℝ) * (G : ℝ)) * (G : ℝ) ^ 3 * (N : ℝ) ^ (-(τ / 8))) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL2c_nn, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast ((G : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hGpos.le,
        ← Real.rpow_natCast ((N : ℝ) ^ (-(τ / 16))) 2, ← Real.rpow_mul hNpos.le]
      have hg3 : ((3 : ℝ) / 2) * (2 : ℕ) = (3 : ℕ) := by norm_num
      have hn8 : -(τ / 16) * (2 : ℕ) = -(τ / 8) := by norm_num; ring
      rw [hg3, Real.rpow_natCast, hn8]
      ring
    rw [h1, h2, ← mul_add]
    exact hbase.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hbr hL2b_nn) hThin) hL2c_nn)
  have hfinal : ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
        (beta b - t2BoxModProj G h W V beta b)‖ ^ 2 ≤
      (ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2) +
       Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16))) ^ 2 := by
    have hnn1 : 0 ≤ ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2) := by positivity
    have hnn2 : 0 ≤ Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16)) := by positivity
    have hcross : 0 ≤ 2 * ((ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2)) *
       (Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
        (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16)))) := by positivity
    calc ‖∑ a ∈ U, c a * ∑ b ∈ V.filter (fun b => dot3 a b = 0),
          (beta b - t2BoxModProj G h W V beta b)‖ ^ 2
        ≤ (ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
            Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2)) ^ 2 +
          (Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
            (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16))) ^ 2 := hsq_le
      _ ≤ (ε * Real.sqrt ((B : ℝ) * (G : ℝ)) *
            Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt (∑ b ∈ V, ‖beta b‖ ^ 2) +
           Mbeta * Real.sqrt (∑ a ∈ U, ‖c a‖ ^ 2) * Real.sqrt ((B : ℝ) * (G : ℝ)) *
            (G : ℝ) ^ ((3 : ℝ) / 2) * (N : ℝ) ^ (-(τ / 16))) ^ 2 := by
          rw [add_sq]; linarith [hcross]
  exact le_of_sq_le_sq hfinal (by positivity)

end

end HeathBrown2001
