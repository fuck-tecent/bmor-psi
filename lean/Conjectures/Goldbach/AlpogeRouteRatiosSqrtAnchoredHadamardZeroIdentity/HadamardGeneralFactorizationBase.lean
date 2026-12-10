import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneLogDerivMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneSummabilityMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneQuotientCancellation
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardOrderOneOrderFromMaxModulus
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardZeroSetMultiplicity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity.HadamardTheorem

/- Adapted from the linnik-69-slab reference proof by JiangZhexin. Copyright (c) 2026 Nicholas Bulka. All rights reserved. Apache-2.0. -/
open scoped BigOperators
open Complex Real Filter Topology

namespace Hadamard
namespace General

noncomputable def canonicalProductZeroSetMultiplicityRank
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (p : ℕ) (s : ℂ) : ℂ :=
  ∏' i : Z.ZeroWithMultiplicity, weierstrass_E p (s / Z.zWithMultiplicity i)

@[simp] lemma canonicalProductZeroSetMultiplicityRank_one
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z 1 s =
      Z.canonicalProductZeroSetMultiplicity s := rfl

set_option maxHeartbeats 4000000 in

lemma weierstrass_E_away_from_one_lower_bound_explicit
    (h : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ z : ℂ, (1 / 2 : ℝ) ≤ ‖z‖ → δ ≤ ‖z - 1‖ →
      Real.log ‖weierstrass_E h z‖
        ≥ -(((2 : ℝ) ^ h * ((h : ℝ) + |Real.log δ|)) * ‖z‖ ^ h) := by
  intro z hz_ge hz_delta
  set r : ℝ := ‖z‖ with hrdef
  have hr_ge : (1 / 2 : ℝ) ≤ r := by simpa [hrdef] using hz_ge
  have hδ_le_norm : δ ≤ ‖1 - z‖ := by
    simpa [norm_sub_rev] using hz_delta
  have hnorm_ne : ‖1 - z‖ ≠ 0 := ne_of_gt (lt_of_lt_of_le hδ hδ_le_norm)
  set S : ℂ := ∑ k ∈ Finset.range h, z ^ (k + 1) / (k + 1) with hS
  have logE : Real.log ‖weierstrass_E h z‖ = Real.log ‖1 - z‖ + S.re := by
    have : weierstrass_E h z = (1 - z) * Complex.exp S := by
      simp [weierstrass_E, S]
    simp [this, Complex.norm_exp, Real.log_mul, hnorm_ne, Real.exp_ne_zero,
      Real.log_exp]
  have hlog1 : Real.log ‖1 - z‖ ≥ Real.log δ := Real.log_le_log hδ hδ_le_norm
  have hSre : S.re ≥ -‖S‖ := by
    have h1 : -|S.re| ≤ S.re := neg_abs_le S.re
    have h2 : |S.re| ≤ ‖S‖ := abs_re_le_norm S
    have h3 : -‖S‖ ≤ -|S.re| := by linarith
    exact le_trans h3 h1
  have base_lower : Real.log ‖weierstrass_E h z‖ ≥ Real.log δ - ‖S‖ := by
    have : Real.log ‖weierstrass_E h z‖ ≥ Real.log δ + (-‖S‖) := by
      have := add_le_add hlog1 hSre
      simpa [logE, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using this
    simpa [sub_eq_add_neg, add_assoc] using this
  have hS_bound : ‖S‖ ≤ (2 : ℝ) ^ h * h * r ^ h := by
    by_cases hr1 : r ≤ 1
    · have hS0 : ‖S‖ ≤ (h : ℝ) * r := by
        simpa [S, hrdef] using finite_sum_pow_bound z h (by simpa [hrdef] using hr1)
      have hr_le : r ≤ (2 : ℝ) ^ h * r ^ h := by
        have hone : (1 : ℝ) ≤ (2 * r) ^ h := by
          have : (1 : ℝ) ≤ 2 * r := by linarith [hr_ge]
          simpa using (one_le_pow₀ this (n := h))
        have hone' : (1 : ℝ) ≤ (2 : ℝ) ^ h * r ^ h := by
          simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using hone
        exact le_trans hr1 hone'
      have : (h : ℝ) * r ≤ (h : ℝ) * ((2 : ℝ) ^ h * r ^ h) :=
        mul_le_mul_of_nonneg_left hr_le (by positivity : 0 ≤ (h : ℝ))
      have : (h : ℝ) * r ≤ (2 : ℝ) ^ h * (h : ℝ) * r ^ h := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      exact le_trans hS0 this
    · have hr1' : 1 ≤ r := le_of_not_ge hr1
      have hterm : ∀ k ∈ Finset.range h, ‖z ^ (k + 1) / (k + 1 : ℂ)‖ ≤ r ^ h := by
        intro k hk
        have hk1 : k.succ ≤ h := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
        have hden_ge : (1 : ℝ) ≤ ‖(k + 1 : ℂ)‖ := by
          have : (1 : ℝ) ≤ (k + 1 : ℝ) := by
            have : (1 : ℕ) ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
            exact_mod_cast this
          have hnorm_den : ‖(k + 1 : ℂ)‖ = (k + 1 : ℝ) := by
            have hden : (k + 1 : ℂ) = ((k + 1 : ℕ) : ℂ) := by
              norm_cast
            have hnorm : ‖(k + 1 : ℂ)‖ = ‖((k + 1 : ℕ) : ℂ)‖ := congrArg norm hden
            have hn : ‖((k + 1 : ℕ) : ℂ)‖ = ((k + 1 : ℕ) : ℝ) :=
              Complex.norm_natCast (k + 1)
            have hn_cast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by
              norm_cast
            exact hnorm.trans (hn.trans hn_cast)
          simp [hnorm_den]
        have hpow : r ^ (k + 1) ≤ r ^ h := by
          simpa using (pow_le_pow_right₀ hr1' hk1)
        calc
          ‖z ^ (k + 1) / (k + 1 : ℂ)‖ = ‖z‖ ^ (k + 1) / ‖(k + 1 : ℂ)‖ := by
              simp [norm_pow]
          _ ≤ ‖z‖ ^ (k + 1) := by
              exact div_le_self (pow_nonneg (norm_nonneg z) _) hden_ge
          _ = r ^ (k + 1) := by simp [hrdef]
          _ ≤ r ^ h := hpow
      have hsum : ‖S‖ ≤ (h : ℝ) * r ^ h := by
        have hsum0 : ‖S‖ ≤ ∑ k ∈ Finset.range h, ‖z ^ (k + 1) / (k + 1 : ℂ)‖ := by
          simpa [S] using (norm_sum_le (Finset.range h) (fun k => z ^ (k + 1) / (k + 1)))
        have hsum1 :
            (∑ k ∈ Finset.range h, ‖z ^ (k + 1) / (k + 1 : ℂ)‖)
              ≤ ∑ _k ∈ Finset.range h, r ^ h := by
          refine Finset.sum_le_sum ?_
          intro k hk
          exact hterm k hk
        have hsum2 : (∑ _k ∈ Finset.range h, r ^ h) = (h : ℝ) * r ^ h := by
          simp [Finset.sum_const]
        exact le_trans hsum0 (le_trans hsum1 (by simp [hsum2]))
      have h2pos : (1 : ℝ) ≤ (2 : ℝ) ^ h := by
        have : (1 : ℝ) ≤ 2 := by norm_num
        simpa using (one_le_pow₀ this (n := h))
      have : (h : ℝ) * r ^ h ≤ (2 : ℝ) ^ h * (h : ℝ) * r ^ h := by
        have := mul_le_mul_of_nonneg_right h2pos (by positivity : 0 ≤ (h : ℝ) * r ^ h)
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      exact le_trans hsum this
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ h * r ^ h := by
    have : (1 : ℝ) ≤ 2 * r := by linarith [hr_ge]
    have : (1 : ℝ) ≤ (2 * r) ^ h := by
      simpa using (one_le_pow₀ this (n := h))
    simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using this
  have hlogδ : Real.log δ ≥ -((2 : ℝ) ^ h * |Real.log δ| * r ^ h) := by
    have h0 : -|Real.log δ| ≤ Real.log δ := by
      simpa using (neg_abs_le (Real.log δ))
    have habs : |Real.log δ| ≤ (2 : ℝ) ^ h * |Real.log δ| * r ^ h := by
      have := mul_le_mul_of_nonneg_left hone (abs_nonneg (Real.log δ))
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have h1 : -((2 : ℝ) ^ h * |Real.log δ| * r ^ h) ≤ -|Real.log δ| := by
      exact neg_le_neg habs
    exact le_trans h1 h0
  have hmain :
      Real.log ‖weierstrass_E h z‖
        ≥ -((2 : ℝ) ^ h * ((h : ℝ) + |Real.log δ|) * r ^ h) := by
    have hS' :
        Real.log ‖weierstrass_E h z‖ ≥ Real.log δ - ((2 : ℝ) ^ h * h * r ^ h) := by
      have : Real.log δ - ‖S‖ ≥ Real.log δ - ((2 : ℝ) ^ h * h * r ^ h) := by
        linarith [hS_bound]
      exact ge_trans base_lower this
    have : Real.log δ - ((2 : ℝ) ^ h * h * r ^ h) ≥
        -((2 : ℝ) ^ h * |Real.log δ| * r ^ h) - ((2 : ℝ) ^ h * h * r ^ h) := by
      linarith [hlogδ]
    have htmp :
        Real.log ‖weierstrass_E h z‖ ≥
          -((2 : ℝ) ^ h * |Real.log δ| * r ^ h) - ((2 : ℝ) ^ h * h * r ^ h) :=
      ge_trans hS' this
    have hEq :
        -((2 : ℝ) ^ h * |Real.log δ| * r ^ h) - ((2 : ℝ) ^ h * h * r ^ h) =
          -((2 : ℝ) ^ h * ((h : ℝ) + |Real.log δ|) * r ^ h) := by
      ring
    exact hEq ▸ htmp
  simpa [hrdef] using hmain

lemma exists_pow_two_lt_and_le_two_mul (r : ℝ) (hr : (2 : ℝ) ≤ r) :
    ∃ n : ℕ, r < (2 : ℝ) ^ n ∧ (2 : ℝ) ^ n ≤ 2 * r := by
  have hex : ∃ n : ℕ, r < (2 : ℝ) ^ n := by
    simpa using (pow_unbounded_of_one_lt r (by norm_num : (1 : ℝ) < 2))
  let n : ℕ := Nat.find hex
  have hn_lt : r < (2 : ℝ) ^ n := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro hn0
    have : r < (1 : ℝ) := by
      simpa [n, hn0] using hn_lt
    exact (not_lt_of_ge hr) (lt_of_lt_of_le this (by norm_num))
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hprev : ¬ r < (2 : ℝ) ^ (n - 1) := by
    have hlt : n - 1 < Nat.find hex := by
      have : n - 1 < n := Nat.sub_lt hn_pos (by decide)
      simpa [n] using this
    exact Nat.find_min hex hlt
  have hprev_le : (2 : ℝ) ^ (n - 1) ≤ r := le_of_not_gt hprev
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    have hn_ge1 : 1 ≤ n := Nat.succ_le_of_lt hn_pos
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_ge1).symm
    rw [hn_eq]
    simp [pow_succ, mul_comm]
  refine ⟨n, hn_lt, ?_⟩
  calc
    (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := hpow
    _ ≤ 2 * r := by
      gcongr

theorem summable_mult_div_norm_pow_of_order_le
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam_nonneg : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    Summable (fun ρ : Z.Zero =>
      (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) := by
  have hbase :
      Summable (fun ρ : Z.toZeroSet.Zero =>
        (analyticOrderNatAt f (Z.z ρ) : ℝ) / ‖Z.z ρ‖ ^ (Nat.floor lam + 1)) :=
    Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_pow_of_order_le
      (f := f) hf_entire hf_finite hlam_nonneg hf_order_le Z.toZeroSet
      (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero)
  
  refine hbase.congr (fun ρ => ?_)
  have := h_mult ρ
  simp [this]

lemma cofinal_zerosBallFinset_of_entire
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ t : Finset Z.Zero, ∃ n : ℕ,
      t ⊆ Hadamard.OrderOne.zerosBallFinset_of_entire
        (hf_entire := hf_entire) (Z := Z.toZeroSet)
        (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n := by
  classical
  intro t
  by_cases ht : t = ∅
  · subst ht
    refine ⟨0, by simp⟩
  · have ht_ne : t.Nonempty := Finset.nonempty_iff_ne_empty.2 ht
    let R : ℝ := t.sup' ht_ne fun ρ : Z.Zero => ‖Z.z ρ‖
    have hR : ∀ ρ : Z.Zero, ρ ∈ t → ‖Z.z ρ‖ ≤ R := by
      intro ρ hρ
      exact Finset.le_sup' (f := fun ρ : Z.Zero => ‖Z.z ρ‖) hρ
    have hpow : ∃ n : ℕ, max R 1 < (2 : ℝ) ^ n := by
      simpa using pow_unbounded_of_one_lt (max R 1) (by norm_num : (1 : ℝ) < 2)
    refine ⟨Nat.find hpow, ?_⟩
    intro ρ hρt
    have hρ_leR : ‖Z.z ρ‖ ≤ R := hR ρ hρt
    have hρ_le : ‖Z.z ρ‖ ≤ max R 1 := le_trans hρ_leR (le_max_left _ _)
    have hmax_le : max R 1 ≤ (2 : ℝ) ^ Nat.find hpow := le_of_lt (Nat.find_spec hpow)
    have hρ_ball : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ Nat.find hpow := le_trans hρ_le hmax_le
    exact
      (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
        (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) _ _).2 hρ_ball

lemma tsum_zeroWithMultiplicity_eq_weighted_tsum_of_nonneg
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (g : Z.Zero → ℝ) (hg_nonneg : ∀ ρ : Z.Zero, 0 ≤ g ρ)
    (hg : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) * g ρ)) :
    (∑' i : Z.ZeroWithMultiplicity, g i.1) =
      ∑' ρ : Z.Zero, (Z.mult ρ : ℝ) * g ρ := by
  classical
  have hsigma : Summable (fun i : Z.ZeroWithMultiplicity => g i.1) := by
    refine
      (summable_sigma_of_nonneg (f := fun i : Z.ZeroWithMultiplicity => g i.1) ?_).2 ?_
    · intro i
      exact hg_nonneg i.1
    · refine ⟨fun _ => Summable.of_finite, ?_⟩
      refine hg.congr fun ρ => ?_
      calc
        (Z.mult ρ : ℝ) * g ρ = ∑' _k : Fin (Z.mult ρ), g ρ := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑' k : Fin (Z.mult ρ), g (⟨ρ, k⟩ : Z.ZeroWithMultiplicity).1 := by
          rfl
  have hsigma_tsum :
      (∑' i : Z.ZeroWithMultiplicity, g i.1) =
        ∑' ρ : Z.Zero, ∑' _k : Fin (Z.mult ρ), g ρ := by
    exact
      (hsigma.tsum_sigma' (fun ρ =>
        (hasSum_fintype (fun _ : Fin (Z.mult ρ) => g ρ)).summable))
  have hinner :
      (fun ρ : Z.Zero => ∑' _k : Fin (Z.mult ρ), g ρ) =
        (fun ρ : Z.Zero => (Z.mult ρ : ℝ) * g ρ) := by
    funext ρ
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simpa [hinner] using hsigma_tsum

theorem sum_mult_div_norm_pow_le_rpow_of_two_pow
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam_nonneg : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ)
    {p : ℕ} (hp_le_lam : (p : ℝ) ≤ lam)
    {δ : ℝ} (hδ_pos : 0 < δ) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, n₀ ≤ n →
        (∑ ρ ∈ Hadamard.OrderOne.zerosBallFinset_of_entire
            (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
            (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n,
          (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ p)
          ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - p) := by
  classical
  obtain ⟨Rcount, Ccount, hCcount_nonneg, hW_le_raw⟩ :=
    Hadamard.OrderOne.sum_multiplicity_zeros_le_rpow_of_order_le
      (f := f) hf_entire hf_finite hf_order_le hlam_nonneg Z.toZeroSet
      (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) δ hδ_pos
  let w : Z.Zero → ℝ := fun ρ => (Z.mult ρ : ℝ)
  have hW_le :
      ∀ r : ℝ, Rcount ≤ r →
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then w ρ else 0) ≤
          Ccount * r ^ (lam + δ) := by
    intro r hr
    simpa [w, h_mult] using hW_le_raw r hr
  let R0 : ℝ := max Rcount 1
  have hR0_le : ∃ n₀ : ℕ, R0 ≤ (2 : ℝ) ^ n₀ := by
    have h : ∃ n : ℕ, R0 < (2 : ℝ) ^ n := by
      simpa using (pow_unbounded_of_one_lt R0 (by norm_num : (1 : ℝ) < 2))
    refine ⟨Nat.find h, le_of_lt (Nat.find_spec h)⟩
  obtain ⟨n₀, hn₀⟩ := hR0_le
  have hRcount_le : Rcount ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_left _ _) hn₀
  have hone_le : (1 : ℝ) ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_right _ _) hn₀
  let ball : ℕ → Finset Z.Zero := fun n =>
    Hadamard.OrderOne.zerosBallFinset_of_entire
      (hf_entire := hf_entire) (Z := Z.toZeroSet)
      (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n
  let smallSum : ℝ := ∑ ρ ∈ ball n₀, w ρ / ‖Z.z ρ‖ ^ p
  have hsmallSum_nonneg : 0 ≤ smallSum := by
    refine Finset.sum_nonneg ?_
    intro ρ hρ
    positivity [w]
  let α : ℝ := lam + δ - p
  have hα_pos : 0 < α := by
    linarith
  let q : ℝ := (2 : ℝ) ^ α
  have hq_gt1 : 1 < q := by
    simpa [q] using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hα_pos
  have hq_sub_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  have hq_sub_ne : q - 1 ≠ 0 := ne_of_gt hq_sub_pos
  let A : ℝ := (2 : ℝ) ^ (lam + δ) * Ccount
  have hA_nonneg : 0 ≤ A := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (lam + δ) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    exact mul_nonneg hpow_nonneg hCcount_nonneg
  let Ctail : ℝ := A / (q - 1)
  let C : ℝ := smallSum + Ctail
  have hC_nonneg : 0 ≤ C := by
    have hCtail_nonneg : 0 ≤ Ctail := div_nonneg hA_nonneg (le_of_lt hq_sub_pos)
    exact add_nonneg hsmallSum_nonneg hCtail_nonneg
  have hsub_ball : ∀ k : ℕ, ball k ⊆ ball (k + 1) := by
    intro k ρ hρ
    have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k :=
      (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
        (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) k ρ).1 hρ
    have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
    exact
      (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
        (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).2
          (le_trans hnorm hk_le)
  have hball_finsum :
      ∀ k : ℕ,
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) =
          ∑ ρ ∈ ball (k + 1), w ρ := by
    intro k
    have hsupp :
        Function.support
            (fun ρ : Z.Zero => if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) ⊆
          ball (k + 1) := by
      intro ρ hρ
      have hne : (if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) ≠ 0 :=
        Function.mem_support.1 hρ
      have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) := by
        by_contra hle
        apply hne
        simp [hle]
      exact
        (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
          (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).2 hle
    have this :=
      finsum_eq_sum_of_support_subset
        (f := fun ρ : Z.Zero => if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0)
        (s := ball (k + 1)) hsupp
    have hsum_if :
        (∑ ρ ∈ ball (k + 1), if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) =
          ∑ ρ ∈ ball (k + 1), w ρ := by
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) :=
        (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
          (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).1 hρ
      simp [hle]
    simpa [hsum_if] using this
  refine ⟨n₀, C, hC_nonneg, ?_⟩
  intro n hn
  have hmain :
      ∀ m : ℕ,
        (∑ ρ ∈ ball (n₀ + m), w ρ / ‖Z.z ρ‖ ^ p) ≤ C * q ^ (n₀ + m) := by
    intro m
    induction m with
    | zero =>
        have hqpow_ge1 : (1 : ℝ) ≤ q ^ n₀ := one_le_pow₀ hq_gt1.le (n := n₀)
        have hsmall_le_C : smallSum ≤ C := by
          have hCtail_nonneg : 0 ≤ Ctail := div_nonneg hA_nonneg (le_of_lt hq_sub_pos)
          simpa [C] using (le_add_of_nonneg_right (a := smallSum) (b := Ctail) hCtail_nonneg)
        have : smallSum ≤ C * q ^ n₀ := by
          exact le_trans hsmall_le_C (le_mul_of_one_le_right hC_nonneg hqpow_ge1)
        simpa [smallSum, ball] using this
    | succ m ih =>
        set k : ℕ := n₀ + m
        let diff : Finset Z.Zero := ball (k + 1) \ ball k
        have hdiff :
            (∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ p) ≤ A * q ^ k := by
          have hterm_le :
              ∀ ρ, ρ ∈ diff → w ρ / ‖Z.z ρ‖ ^ p ≤ w ρ / ((2 : ℝ) ^ k) ^ p := by
            intro ρ hρ
            have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
              intro hle
              have : ρ ∈ ball k :=
                (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                  (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                  (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) k ρ).2 hle
              exact (Finset.mem_sdiff.1 hρ).2 this
            have hk_le_norm : (2 : ℝ) ^ k ≤ ‖Z.z ρ‖ := le_of_lt (lt_of_not_ge hnot)
            have hk_pos : 0 < ((2 : ℝ) ^ k) ^ p := by positivity
            have hk_pow_le : ((2 : ℝ) ^ k) ^ p ≤ ‖Z.z ρ‖ ^ p :=
              pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hk_le_norm p
            have hw_nonneg : 0 ≤ w ρ := by positivity [w]
            have hfrac : (1 : ℝ) / ‖Z.z ρ‖ ^ p ≤ (1 : ℝ) / ((2 : ℝ) ^ k) ^ p := by
              simpa [one_div, inv_pow] using (one_div_le_one_div_of_le hk_pos hk_pow_le)
            simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using
              (mul_le_mul_of_nonneg_left hfrac hw_nonneg)
          have hsum_le :
              (∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ p) ≤
                ∑ ρ ∈ diff, w ρ / ((2 : ℝ) ^ k) ^ p := Finset.sum_le_sum hterm_le
          have hRcount_le' : Rcount ≤ (2 : ℝ) ^ (k + 1) := by
            have hn₀_le_k1 : n₀ ≤ k + 1 := by
              dsimp [k]
              omega
            have hpow : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ (k + 1) :=
              pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn₀_le_k1
            exact le_trans hRcount_le hpow
          have hsum_ball :
              (∑ ρ ∈ ball (k + 1), w ρ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) := by
            have hcount_ball := hW_le ((2 : ℝ) ^ (k + 1)) hRcount_le'
            simpa [hball_finsum, ball] using hcount_ball
          have hsum_diff :
              (∑ ρ ∈ diff, w ρ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) := by
            have hdiff_le_ball :
                (∑ ρ ∈ diff, w ρ) ≤ ∑ ρ ∈ ball (k + 1), w ρ := by
              refine
                Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.sdiff_subset : diff ⊆ ball (k + 1)) ?_
              intro ρ _ _
              positivity [w]
            exact le_trans hdiff_le_ball hsum_ball
          have hqk : q ^ k = ((2 : ℝ) ^ k) ^ (lam + δ - p) := by
            simpa [q] using
              (Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity) (lam + δ - p) k)
          have hpow_rat :
              ((2 : ℝ) ^ k) ^ (lam + δ - p) =
                ((2 : ℝ) ^ k) ^ (lam + δ) / ((2 : ℝ) ^ k) ^ p := by
            have hk_pos : 0 < (2 : ℝ) ^ k := by positivity
            have hsub : lam + δ - p = (lam + δ) - ((p : ℕ) : ℝ) := by
              norm_num
            have hnat : ((2 : ℝ) ^ k) ^ p = ((2 : ℝ) ^ k) ^ ((p : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
            rw [hnat, hsub]
            exact Real.rpow_sub hk_pos (lam + δ) ((p : ℕ) : ℝ)
          have hrewrite :
              Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p) =
                A * q ^ k := by
            have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
              simp [pow_succ, mul_comm]
            have hpowk_nonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
            have h2_nonneg : (0 : ℝ) ≤ 2 := by norm_num
            calc
              Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p)
                  =
                    Ccount * ((2 * (2 : ℝ) ^ k) ^ (lam + δ)) *
                      ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p) := by
                      simp [hpow_succ]
              _ = Ccount * ((2 : ℝ) ^ (lam + δ) * ((2 : ℝ) ^ k) ^ (lam + δ)) *
                    ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p) := by
                      have hsplit :
                          ((2 : ℝ) * (2 : ℝ) ^ k) ^ (lam + δ) =
                            (2 : ℝ) ^ (lam + δ) * ((2 : ℝ) ^ k) ^ (lam + δ) := by
                        simpa using
                          (Real.mul_rpow
                            (x := (2 : ℝ)) (y := (2 : ℝ) ^ k) (z := lam + δ)
                            h2_nonneg hpowk_nonneg)
                      simp [hsplit, mul_assoc,
                        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
              _ = (2 : ℝ) ^ (lam + δ) * Ccount *
                    (((2 : ℝ) ^ k) ^ (lam + δ) / ((2 : ℝ) ^ k) ^ p) := by
                      simp [div_eq_mul_inv, mul_assoc, mul_comm,
                        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
              _ = (2 : ℝ) ^ (lam + δ) * Ccount * (((2 : ℝ) ^ k) ^ (lam + δ - p)) := by
                      rw [hpow_rat]
              _ = A * q ^ k := by
                      simp [A, hqk, mul_assoc, mul_comm]
          calc
            (∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ p)
                ≤ ∑ ρ ∈ diff, w ρ / ((2 : ℝ) ^ k) ^ p := hsum_le
            _ = (∑ ρ ∈ diff, w ρ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p) := by
                simp [div_eq_mul_inv, Finset.sum_mul]
            _ ≤
                (Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ)) *
                  ((1 : ℝ) / ((2 : ℝ) ^ k) ^ p) := by
                  have hconst_nonneg : 0 ≤ (1 : ℝ) / ((2 : ℝ) ^ k) ^ p := by positivity
                  exact mul_le_mul_of_nonneg_right hsum_diff hconst_nonneg
            _ = A * q ^ k := by
                  simpa [mul_assoc, mul_left_comm, mul_comm] using hrewrite
        have ih' :
            (∑ ρ ∈ ball k, w ρ / ‖Z.z ρ‖ ^ p) ≤ C * q ^ k := by
          simpa [k, ball, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
        have hCtail_le_C : Ctail ≤ C := by
          simpa [C] using (le_add_of_nonneg_left (a := Ctail) (b := smallSum) hsmallSum_nonneg)
        have hmul_le : Ctail * (q - 1) ≤ C * (q - 1) :=
          mul_le_mul_of_nonneg_right hCtail_le_C (le_of_lt hq_sub_pos)
        have hmul_eq : Ctail * (q - 1) = A := by
          dsimp [Ctail]
          field_simp [hq_sub_ne]
        have hA_le : A ≤ C * (q - 1) := by
          simpa [hmul_eq] using hmul_le
        have hC_rec : A + C ≤ C * q := by
          calc
            A + C ≤ C * (q - 1) + C := by linarith
            _ = C * q := by ring
        calc
          (∑ ρ ∈ ball (k + 1), w ρ / ‖Z.z ρ‖ ^ p)
              =
                (∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ p) +
                  (∑ ρ ∈ ball k, w ρ / ‖Z.z ρ‖ ^ p) := by
                  simpa [diff, k, ball, add_assoc, add_comm, add_left_comm] using
                    (Finset.sum_sdiff (s₁ := ball k) (s₂ := ball (k + 1))
                      (f := fun ρ : Z.Zero => w ρ / ‖Z.z ρ‖ ^ p) (hsub_ball k)).symm
          _ ≤ A * q ^ k + C * q ^ k := by
                gcongr
          _ = (A + C) * q ^ k := by ring
          _ ≤ (C * q) * q ^ k := by
                gcongr
          _ = C * q ^ (k + 1) := by
                simp [pow_succ, mul_assoc, mul_left_comm, mul_comm]
  have hqpow : q ^ n = ((2 : ℝ) ^ n) ^ (lam + δ - p) := by
    simpa [q] using
      (Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity) (lam + δ - p) n)
  simpa [Nat.add_sub_of_le hn, hqpow] using hmain (n - n₀)

theorem tsum_mult_div_norm_pow_tail_le_rpow_of_two_pow
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f)
    {lam : ℝ} (hlam_nonneg : 0 ≤ lam) (hf_order_le : order f ≤ lam)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ)
    {p : ℕ} {δ : ℝ} (hδ_pos : 0 < δ)
    (hgap : lam + δ < (p : ℝ) + 1) :
    ∃ n₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, n₀ ≤ n →
        (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero),
            (Z.mult ρ.val : ℝ) / ‖Z.z ρ.val‖ ^ (p + 1))
          ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
  classical
  obtain ⟨Rcount, Ccount, hCcount_nonneg, hW_le_raw⟩ :=
    Hadamard.OrderOne.sum_multiplicity_zeros_le_rpow_of_order_le
      (f := f) hf_entire hf_finite hf_order_le hlam_nonneg Z.toZeroSet
      (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) δ hδ_pos
  let w : Z.Zero → ℝ := fun ρ => (Z.mult ρ : ℝ)
  have hW_le :
      ∀ r : ℝ, Rcount ≤ r →
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then w ρ else 0) ≤
          Ccount * r ^ (lam + δ) := by
    intro r hr
    simpa [w, h_mult] using hW_le_raw r hr
  let R0 : ℝ := max Rcount 1
  have hR0_le : ∃ n₀ : ℕ, R0 ≤ (2 : ℝ) ^ n₀ := by
    have h : ∃ n : ℕ, R0 < (2 : ℝ) ^ n := by
      simpa using (pow_unbounded_of_one_lt R0 (by norm_num : (1 : ℝ) < 2))
    refine ⟨Nat.find h, le_of_lt (Nat.find_spec h)⟩
  obtain ⟨n₀, hn₀⟩ := hR0_le
  have hRcount_le : Rcount ≤ (2 : ℝ) ^ n₀ := le_trans (le_max_left _ _) hn₀
  let q : ℝ := (2 : ℝ) ^ (lam + δ - ((p : ℝ) + 1))
  have hq_pos : 0 < q := by
    simpa [q] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hq_lt_one : q < 1 := by
    have hneg : lam + δ - ((p : ℝ) + 1) < 0 := by linarith
    simpa [q] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) hneg
  let A : ℝ := (2 : ℝ) ^ (lam + δ) * Ccount
  let C : ℝ := A * q / (1 - q)
  have hC_nonneg : 0 ≤ C := by
    have hpow_nonneg : 0 ≤ (2 : ℝ) ^ (lam + δ) :=
      Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
    have hnum_nonneg : 0 ≤ A * q := by
      have hA_nonneg : 0 ≤ A := mul_nonneg hpow_nonneg hCcount_nonneg
      exact mul_nonneg hA_nonneg (le_of_lt hq_pos)
    have hden_pos : 0 < 1 - q := sub_pos.mpr hq_lt_one
    exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  let ball : ℕ → Finset Z.Zero := fun n =>
    Hadamard.OrderOne.zerosBallFinset_of_entire
      (hf_entire := hf_entire) (Z := Z.toZeroSet)
      (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n
  have hsub_ball : ∀ k : ℕ, ball k ⊆ ball (k + 1) := by
    intro k ρ hρ
    have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k :=
      (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
        (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) k ρ).1 hρ
    have hk_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k)
    exact
      (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
        (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
        (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).2 (le_trans hnorm hk_le)
  have hball_finsum :
      ∀ k : ℕ,
        (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) =
          ∑ ρ ∈ ball (k + 1), w ρ := by
    intro k
    have hsupp :
        Function.support
            (fun ρ : Z.Zero => if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) ⊆
          ball (k + 1) := by
      intro ρ hρ
      have hne : (if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) ≠ 0 :=
        Function.mem_support.1 hρ
      have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) := by
        by_contra hle
        apply hne
        simp [hle]
      exact
        (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
          (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).2 hle
    have this :=
      finsum_eq_sum_of_support_subset
        (f := fun ρ : Z.Zero => if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0)
        (s := ball (k + 1)) hsupp
    have hsum_if :
        (∑ ρ ∈ ball (k + 1), if ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) then w ρ else 0) =
          ∑ ρ ∈ ball (k + 1), w ρ := by
      refine Finset.sum_congr rfl ?_
      intro ρ hρ
      have hle : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (k + 1) :=
        (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
          (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (k + 1) ρ).1 hρ
      simp [hle]
    simpa [hsum_if] using this
  refine ⟨n₀, C, hC_nonneg, ?_⟩
  intro n hn
  let g : Z.Zero → ℝ := fun ρ =>
    if (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ then w ρ / ‖Z.z ρ‖ ^ (p + 1) else 0
  have hg_nonneg : ∀ ρ : Z.Zero, 0 ≤ g ρ := by
    intro ρ
    by_cases hρ : (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖
    · positivity [g, w, hρ]
    · simp [g, hρ]
  have hball :
      ∀ m : ℕ,
        (∑ ρ ∈ ball m, g ρ) ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
    intro m
    by_cases hm : m ≤ n + 1
    · have hsum0 : (∑ ρ ∈ ball m, g ρ) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro ρ hρ
        have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ m :=
          (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
            (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
            (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) m ρ).1 hρ
        have hpow : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (n + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
        have : ¬ (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ := not_lt_of_ge (le_trans hnorm hpow)
        simp [g, this]
      have hrhs_nonneg : 0 ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
        have : 0 ≤ ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) :=
          Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) _
        exact mul_nonneg hC_nonneg this
      simpa [hsum0] using hrhs_nonneg
    · have hm_ge : n + 1 < m := lt_of_not_ge hm
      let t : ℕ := m - (n + 1)
      have hm_eq : n + 1 + t = m := Nat.add_sub_of_le (Nat.le_of_lt hm_ge)
      have hshell :
          ∀ k : ℕ, n + 1 ≤ k →
            (∑ ρ ∈ ball (k + 1) \ ball k, g ρ) ≤ A * q ^ k := by
        intro k hk
        let diff : Finset Z.Zero := ball (k + 1) \ ball k
        have hterm_le :
            ∀ ρ, ρ ∈ diff →
              w ρ / ‖Z.z ρ‖ ^ (p + 1) ≤ w ρ / ((2 : ℝ) ^ k) ^ (p + 1) := by
          intro ρ hρ
          have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
            intro hle
            have : ρ ∈ ball k :=
              (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) k ρ).2 hle
            exact (Finset.mem_sdiff.1 hρ).2 this
          have hk_le_norm : (2 : ℝ) ^ k ≤ ‖Z.z ρ‖ := le_of_lt (lt_of_not_ge hnot)
          have hk_pos : 0 < ((2 : ℝ) ^ k) ^ (p + 1) := by positivity
          have hk_pow_le : ((2 : ℝ) ^ k) ^ (p + 1) ≤ ‖Z.z ρ‖ ^ (p + 1) :=
            pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) hk_le_norm (p + 1)
          have hw_nonneg : 0 ≤ w ρ := by positivity [w]
          have hfrac :
              (1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1) ≤ (1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1) := by
            simpa [one_div, inv_pow] using (one_div_le_one_div_of_le hk_pos hk_pow_le)
          simpa [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm, mul_comm] using
            (mul_le_mul_of_nonneg_left hfrac hw_nonneg)
        have hsum_le :
            (∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ (p + 1)) ≤
              ∑ ρ ∈ diff, w ρ / ((2 : ℝ) ^ k) ^ (p + 1) := Finset.sum_le_sum hterm_le
        have hRcount_le' : Rcount ≤ (2 : ℝ) ^ (k + 1) := by
          have hn₀_le_k1 : n₀ ≤ k + 1 := by
            exact le_trans hn (le_trans (Nat.le_succ n) (Nat.le_succ_of_le hk))
          have hpow : (2 : ℝ) ^ n₀ ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn₀_le_k1
          exact le_trans hRcount_le hpow
        have hsum_ball :
            (∑ ρ ∈ ball (k + 1), w ρ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) := by
          have hcount_ball := hW_le ((2 : ℝ) ^ (k + 1)) hRcount_le'
          simpa [hball_finsum, ball] using hcount_ball
        have hsum_diff :
            (∑ ρ ∈ diff, w ρ) ≤ Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) := by
          have hdiff_le_ball :
              (∑ ρ ∈ diff, w ρ) ≤ ∑ ρ ∈ ball (k + 1), w ρ := by
            refine
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.sdiff_subset : diff ⊆ ball (k + 1)) ?_
            intro ρ _ _
            positivity [w]
          exact le_trans hdiff_le_ball hsum_ball
        have hqk :
            q ^ k = ((2 : ℝ) ^ k) ^ (lam + δ - ((p : ℝ) + 1)) := by
          simpa [q] using
            (Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity)
              (lam + δ - ((p : ℝ) + 1)) k)
        have hpow_rat :
            ((2 : ℝ) ^ k) ^ (lam + δ - ((p : ℝ) + 1)) =
              ((2 : ℝ) ^ k) ^ (lam + δ) / ((2 : ℝ) ^ k) ^ (p + 1) := by
          have hk_pos : 0 < (2 : ℝ) ^ k := by positivity
          have hsub : lam + δ - ((p : ℝ) + 1) = (lam + δ) - ((p + 1 : ℕ) : ℝ) := by
            norm_num
          have hnat :
              ((2 : ℝ) ^ k) ^ (p + 1 : ℕ) = ((2 : ℝ) ^ k) ^ (((p + 1 : ℕ)) : ℝ) := by
            rw [Real.rpow_natCast]
          rw [hnat, hsub]
          exact Real.rpow_sub hk_pos (lam + δ) (((p + 1 : ℕ)) : ℝ)
        have hrewrite :
            Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1)) =
              A * q ^ k := by
          have hpow_succ : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
              simp [pow_succ, mul_comm]
          have hpowk_nonneg : 0 ≤ (2 : ℝ) ^ k := by positivity
          have h2_nonneg : (0 : ℝ) ≤ 2 := by norm_num
          calc
            Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1))
                = Ccount * ((2 * (2 : ℝ) ^ k) ^ (lam + δ)) *
                    ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1)) := by
                      simp [hpow_succ]
            _ = Ccount * ((2 : ℝ) ^ (lam + δ) * ((2 : ℝ) ^ k) ^ (lam + δ)) *
                  ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1)) := by
                    have hsplit :
                        ((2 : ℝ) * (2 : ℝ) ^ k) ^ (lam + δ) =
                          (2 : ℝ) ^ (lam + δ) * ((2 : ℝ) ^ k) ^ (lam + δ) := by
                      simpa using
                        (Real.mul_rpow (x := (2 : ℝ)) (y := (2 : ℝ) ^ k) (z := lam + δ)
                          h2_nonneg hpowk_nonneg)
                    simp [hsplit, mul_assoc,
                      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
            _ = (2 : ℝ) ^ (lam + δ) * Ccount *
                  (((2 : ℝ) ^ k) ^ (lam + δ) / ((2 : ℝ) ^ k) ^ (p + 1)) := by
                    simp [div_eq_mul_inv, mul_assoc, mul_comm,
                      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
            _ = (2 : ℝ) ^ (lam + δ) * Ccount *
                  (((2 : ℝ) ^ k) ^ (lam + δ - ((p : ℝ) + 1))) := by
                    rw [hpow_rat]
            _ = A * q ^ k := by
                    simp [A, hqk, mul_assoc, mul_comm]
        have hdiff_simp :
            (∑ ρ ∈ diff, g ρ) = ∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ (p + 1) := by
          refine Finset.sum_congr rfl ?_
          intro ρ hρ
          have hnot : ¬ ‖Z.z ρ‖ ≤ (2 : ℝ) ^ k := by
            intro hle
            have : ρ ∈ ball k :=
              (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) k ρ).2 hle
            exact (Finset.mem_sdiff.1 hρ).2 this
          have hlt : (2 : ℝ) ^ k < ‖Z.z ρ‖ := lt_of_not_ge hnot
          have hk_pow_le : (2 : ℝ) ^ (n + 1) ≤ (2 : ℝ) ^ k :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
          have hcond : (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ := by
            exact lt_of_lt_of_le (hk_pow_le.trans_lt hlt) (le_rfl)
          simp [g, hcond]
        calc
          (∑ ρ ∈ diff, g ρ) = ∑ ρ ∈ diff, w ρ / ‖Z.z ρ‖ ^ (p + 1) := hdiff_simp
          _ ≤ ∑ ρ ∈ diff, w ρ / ((2 : ℝ) ^ k) ^ (p + 1) := hsum_le
          _ = (∑ ρ ∈ diff, w ρ) * ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1)) := by
                simp [div_eq_mul_inv, Finset.sum_mul]
          _ ≤
              (Ccount * ((2 : ℝ) ^ (k + 1)) ^ (lam + δ)) *
                ((1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1)) := by
                have hconst_nonneg : 0 ≤ (1 : ℝ) / ((2 : ℝ) ^ k) ^ (p + 1) := by positivity
                exact mul_le_mul_of_nonneg_right hsum_diff hconst_nonneg
          _ = A * q ^ k := by
                simpa [mul_assoc, mul_left_comm, mul_comm] using hrewrite
      have hind :
          ∀ j : ℕ,
            (∑ ρ ∈ ball (n + 1 + j), g ρ) ≤
              A * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
        intro j
        induction j with
        | zero =>
            have hsum0 : (∑ ρ ∈ ball (n + 1), g ρ) = 0 := by
              refine Finset.sum_eq_zero ?_
              intro ρ hρ
              have hnorm : ‖Z.z ρ‖ ≤ (2 : ℝ) ^ (n + 1) :=
                (Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
                  (hf_entire := hf_entire) (Z := Z.toZeroSet) (h_zeros_only := h_zeros_only)
                  (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) (n + 1) ρ).1 hρ
              have : ¬ (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖ := not_lt_of_ge hnorm
              simp [g, this]
            simp [ball, hsum0]
        | succ j ih =>
            set k : ℕ := n + 1 + j
            have hk : n + 1 ≤ k := Nat.le_add_right _ _
            have hdecomp :=
              (Finset.sum_sdiff (s₁ := ball k) (s₂ := ball (k + 1)) (f := g) (hsub_ball k)).symm
            have hshell_le :
                (∑ ρ ∈ ball (k + 1) \ ball k, g ρ) ≤ A * q ^ k := hshell k hk
            have hgeom :
                (∑ i ∈ Finset.range (j + 1), q ^ (n + 1 + i))
                  = (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k := by
              simpa [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
                (Finset.sum_range_succ (f := fun i => q ^ (n + 1 + i)) j)
            have ih' :
                (∑ ρ ∈ ball k, g ρ) ≤ A * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
              simpa [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih
            calc
              (∑ ρ ∈ ball (k + 1), g ρ)
                  = (∑ ρ ∈ ball (k + 1) \ ball k, g ρ) + (∑ ρ ∈ ball k, g ρ) := by
                        simpa [k, add_assoc, add_comm, add_left_comm] using hdecomp
              _ ≤ A * q ^ k + A * (∑ i ∈ Finset.range j, q ^ (n + 1 + i)) := by
                        gcongr
              _ = A * ((∑ i ∈ Finset.range j, q ^ (n + 1 + i)) + q ^ k) := by
                        ring
              _ = A * (∑ i ∈ Finset.range (j + 1), q ^ (n + 1 + i)) := by
                        rw [hgeom]
      have hfinite_le :
          (∑ ρ ∈ ball m, g ρ) ≤ A * (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) := by
        simpa [hm_eq, ball] using hind t
      have hgeom_le :
          (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) ≤ (q ^ (n + 1)) * (1 - q)⁻¹ := by
        have hsum : Summable (fun i : ℕ => q ^ i) :=
          summable_geometric_of_lt_one (le_of_lt hq_pos) hq_lt_one
        have hsum' : Summable (fun i : ℕ => q ^ (n + 1) * q ^ i) :=
          hsum.mul_left (q ^ (n + 1))
        have hnonneg : ∀ i : ℕ, 0 ≤ q ^ (n + 1) * q ^ i := by
          intro i
          positivity
        have hle_tsum :
            (∑ i ∈ Finset.range t, q ^ (n + 1) * q ^ i)
              ≤ ∑' i : ℕ, q ^ (n + 1) * q ^ i := by
          refine
            Summable.sum_le_tsum
              (s := Finset.range t) (f := fun i : ℕ => q ^ (n + 1) * q ^ i) ?_ hsum'
          intro i hi
          exact hnonneg i
        have hpow_add : ∀ i : ℕ, q ^ (n + 1 + i) = q ^ (n + 1) * q ^ i := by
          intro i
          simp [pow_add, mul_assoc]
        have hsum_eq :
            (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) =
              (∑ i ∈ Finset.range t, q ^ (n + 1) * q ^ i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp [hpow_add i]
        have htsum_eq :
            (∑' i : ℕ, q ^ (n + 1) * q ^ i) = (q ^ (n + 1)) * (1 - q)⁻¹ := by
          have hgeom0 : (∑' i : ℕ, q ^ i) = (1 - q)⁻¹ :=
            tsum_geometric_of_lt_one (h₁ := le_of_lt hq_pos) (h₂ := hq_lt_one)
          calc
            (∑' i : ℕ, q ^ (n + 1) * q ^ i) = (q ^ (n + 1)) * ∑' i : ℕ, q ^ i := by
                rw [tsum_mul_left]
            _ = (q ^ (n + 1)) * (1 - q)⁻¹ := by rw [hgeom0]
        have hle_tsum' :
            (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) ≤ ∑' i : ℕ, q ^ (n + 1) * q ^ i := by
          rw [hsum_eq]
          exact hle_tsum
        exact le_trans hle_tsum' (by rw [htsum_eq])
      have hconst :
          A * (q ^ (n + 1) * (1 - q)⁻¹) =
            C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
        have hqpow :
            q ^ n = ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
          dsimp [q]
          exact
            Real.rpow_pow_comm (x := (2 : ℝ)) (hx := by positivity)
              (lam + δ - ((p : ℝ) + 1)) n
        have hqsucc : q ^ (n + 1) = q ^ n * q := by
          simp [pow_succ]
        calc
          A * (q ^ (n + 1) * (1 - q)⁻¹) = A * q / (1 - q) * q ^ n := by
                rw [hqsucc]
                ring_nf
          _ = C * q ^ n := by
                simp [C, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
          _ = C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
                rw [hqpow]
      calc
        (∑ ρ ∈ ball m, g ρ) ≤ A * (∑ i ∈ Finset.range t, q ^ (n + 1 + i)) := hfinite_le
        _ ≤ A * (q ^ (n + 1) * (1 - q)⁻¹) := by
              gcongr
        _ = C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := hconst
  have hfinset :
      ∀ t : Finset Z.Zero,
        (∑ ρ ∈ t, g ρ) ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
    intro t
    obtain ⟨m, hm⟩ := cofinal_zerosBallFinset_of_entire
      (hf_entire := hf_entire) (Z := Z) (h_zeros_only := h_zeros_only)
      (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) t
    have hle_ball :
        (∑ ρ ∈ t, g ρ) ≤ ∑ ρ ∈ ball m, g ρ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hm ?_
      intro ρ _ _
      exact hg_nonneg ρ
    exact le_trans hle_ball (hball m)
  have ht_nonneg : 0 ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) := by
    have : 0 ≤ ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) :=
      Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n) _
    exact mul_nonneg hC_nonneg this
  have htsum_g :
      (∑' ρ : Z.Zero, g ρ) ≤ C * ((2 : ℝ) ^ n) ^ (lam + δ - ((p : ℝ) + 1)) :=
    tsum_le_of_sum_le' ht_nonneg hfinset
  have hsub :
      (∑' ρ : ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero),
          (Z.mult ρ.val : ℝ) / ‖Z.z ρ.val‖ ^ (p + 1))
        = ∑' ρ : Z.Zero, g ρ := by
    simpa [g, Set.indicator, Set.mem_ofPred_eq] using
      (tsum_subtype
        (s := ({ρ : Z.Zero | (2 : ℝ) ^ (n + 1) < ‖Z.z ρ‖} : Set Z.Zero))
        (f := fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
  rw [hsub]
  exact htsum_g

lemma summable_inv_norm_pow_zWithMultiplicity
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1))) :
    Summable
      (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) := by
  classical
  
  have hnonneg : ∀ i : Z.ZeroWithMultiplicity,
      0 ≤ (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1) := by
    intro i; positivity
  refine (summable_sigma_of_nonneg hnonneg).2 ?_
  refine ⟨fun _ => summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩

  refine hsum.congr (fun ρ => ?_)

  calc
    (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)
        = (Z.mult ρ : ℝ) * ((1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1)) := by
          rw [mul_one_div]
      _ = ∑ _k : Fin (Z.mult ρ), (1 : ℝ) / ‖Z.z ρ‖ ^ (p + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑' k : Fin (Z.mult ρ), (1 : ℝ) / ‖Z.zWithMultiplicity ⟨ρ, k⟩‖ ^ (p + 1) := by
          rw [tsum_fintype]
          rfl

theorem canonicalProductZeroSetMultiplicityRank_differentiable
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    Differentiable ℂ (canonicalProductZeroSetMultiplicityRank Z p) := by
  
  have hz0 : ∀ i : Z.ZeroWithMultiplicity, Z.zWithMultiplicity i ≠ 0 := by
    intro i
    exact h_z_ne_zero i.1
  
  have hsum' :
      Summable (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) :=
    summable_inv_norm_pow_zWithMultiplicity (f := f) (Z := Z) (p := p) hsum
  
  exact
    Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
      (z := Z.zWithMultiplicity) (p := p) hz0 hsum'

theorem canonicalProductZeroSetMultiplicityRank_eq_zero_iff
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s = 0 ↔
      ∃ ρ : Z.Zero, s = Z.z ρ := by
  classical
  let _ := h_inj
  have hz0 : ∀ i : Z.ZeroWithMultiplicity, Z.zWithMultiplicity i ≠ 0 := fun i =>
    h_z_ne_zero i.1
  have hsum' :
      Summable (fun i : Z.ZeroWithMultiplicity =>
        (1 : ℝ) / ‖Z.zWithMultiplicity i‖ ^ (p + 1)) :=
    summable_inv_norm_pow_zWithMultiplicity (f := f) (Z := Z) (p := p) hsum
  constructor
  · 
    intro hP
    by_contra hne
    push Not at hne
    
    have hx : ∀ i : Z.ZeroWithMultiplicity, s ≠ Z.zWithMultiplicity i := by
      intro i hs
      exact hne i.1 hs
    have hne_prod :
        (∏' i : Z.ZeroWithMultiplicity,
            weierstrass_E p (s / Z.zWithMultiplicity i)) ≠ 0 :=
      Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
        (z := Z.zWithMultiplicity) (p := p) hz0 hsum' s hx
    exact hne_prod hP
  · 
    
    rintro ⟨ρ₀, rfl⟩
    
    have hmult_pos : 0 < Z.mult ρ₀ := Z.mult_pos ρ₀
    
    let i₀ : Z.ZeroWithMultiplicity := ⟨ρ₀, ⟨0, hmult_pos⟩⟩
    have hi0_eq : Z.zWithMultiplicity i₀ = Z.z ρ₀ := rfl
    have hE_zero :
        weierstrass_E p (Z.z ρ₀ / Z.zWithMultiplicity i₀) = 0 := by
      rw [hi0_eq]
      rw [div_self (h_z_ne_zero ρ₀)]
      exact weierstrass_E_at_one p
    
    have hex :
        ∃ i : Z.ZeroWithMultiplicity,
          weierstrass_E p (Z.z ρ₀ / Z.zWithMultiplicity i) = 0 := ⟨i₀, hE_zero⟩
    exact tprod_of_exists_eq_zero hex

lemma tprod_sigma_weierstrass_E_eq_tprod_pow_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (s / z j.1)) =
      ∏' i : ι, weierstrass_E p (s / z i) ^ m i := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  
  have hsum_sigma :
      Summable (fun j : Σ i : ι, Fin (m i) =>
        (1 : ℝ) / ‖z j.1‖ ^ (p + 1)) := by
    have hnonneg : ∀ j : Σ i : ι, Fin (m i),
        0 ≤ (1 : ℝ) / ‖z j.1‖ ^ (p + 1) := by
      intro j; positivity
    refine (summable_sigma_of_nonneg hnonneg).2 ?_
    refine ⟨fun _ => Summable.of_finite, ?_⟩
    refine hsum.congr (fun i => ?_)
    have heq :
        (fun b : Fin (m i) => (1 : ℝ) / ‖z (⟨i, b⟩ : Σ i : ι, Fin (m i)).1‖ ^ (p + 1))
          = (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
      funext b; rfl
    rw [tsum_fintype, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div]
  
  have hmul :
      Multipliable (fun j : Σ i : ι, Fin (m i) => weierstrass_E p (s / z j.1)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) => weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite

  have hsigma :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (s / z j.1)) =
        ∏' (i : ι) (k : Fin (m i)),
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1) :=
    Multipliable.tprod_sigma' hmul_inner hmul
  rw [hsigma]
  refine tprod_congr (fun i => ?_)
  
  have hconst :
      (fun k : Fin (m i) => weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
        = (fun _ : Fin (m i) => weierstrass_E p (s / z i)) := by
    funext k; rfl
  rw [hconst, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma analyticOrderNatAt_weierstrass_E_div {p : ℕ} {a : ℂ} (ha : a ≠ 0) :
    analyticOrderNatAt (fun s : ℂ => weierstrass_E p (s / a)) a = 1 := by
  classical
  
  let g : ℂ → ℂ := fun s => s / a
  have hg_diff : Differentiable ℂ g := by fun_prop
  have hg_analytic : AnalyticAt ℂ g a := (hg_diff.analyticAt a)
  have hg_val : g a = 1 := by
    simp [g, div_self ha]
  
  have hg_deriv : deriv g a = 1 / a := by
    have : HasDerivAt g (1 / a) a := by
      have : HasDerivAt (fun s : ℂ => s / a) ((1 : ℂ) / a) a := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id a).mul_const (a⁻¹)
      exact this
    exact this.deriv
  have hg_deriv_ne : deriv g a ≠ 0 := by
    rw [hg_deriv]
    exact one_div_ne_zero ha
  
  have hcomp :
      analyticOrderAt (weierstrass_E p ∘ g) a =
        analyticOrderAt (weierstrass_E p) (g a) :=
    analyticOrderAt_comp_of_deriv_ne_zero (f := weierstrass_E p) (g := g)
      (z₀ := a) hg_analytic hg_deriv_ne
  have hE_order : analyticOrderAt (weierstrass_E p) (1 : ℂ) = 1 :=
    Hadamard.weierstrass_E_analyticOrderAt_one p
  have horder :
      analyticOrderAt (fun s : ℂ => weierstrass_E p (s / a)) a = 1 := by
    rw [← hE_order, ← hg_val]
    exact hcomp
  unfold analyticOrderNatAt
  rw [horder]
  rfl

lemma canonicalProductZeroSetMultiplicityRank_eq_tprod_pow
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum :
      Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    canonicalProductZeroSetMultiplicityRank Z p s =
      ∏' ρ : Z.Zero, weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ := by

  exact tprod_sigma_weierstrass_E_eq_tprod_pow_generic
    (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum s

lemma summable_sigma_inv_norm_pow_generic
    {ι : Type 0} {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1))) :
    Summable (fun j : Σ i : ι, Fin (m i) => (1 : ℝ) / ‖z j.1‖ ^ (p + 1)) := by
  classical
  have hnonneg : ∀ j : Σ i : ι, Fin (m i),
      0 ≤ (1 : ℝ) / ‖z j.1‖ ^ (p + 1) := fun j => by positivity
  refine (summable_sigma_of_nonneg hnonneg).2 ?_
  refine ⟨fun _ => Summable.of_finite, ?_⟩
  refine hsum.congr (fun i => ?_)
  have heq :
      (fun b : Fin (m i) =>
          (1 : ℝ) / ‖z (⟨i, b⟩ : Σ i : ι, Fin (m i)).1‖ ^ (p + 1))
        = (fun _ : Fin (m i) => (1 : ℝ) / ‖z i‖ ^ (p + 1)) := by
    funext b; rfl
  rw [tsum_fintype, heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one_div]

lemma multipliable_pow_weierstrass_E_div_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (s : ℂ) :
    Multipliable
      (fun i : ι => weierstrass_E p (s / z i) ^ m i) := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma := summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hmul_sigma :
      Multipliable
        (fun j : Σ i : ι, Fin (m i) => weierstrass_E p (s / z j.1)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) =>
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite
  
  have houter_mul :
      Multipliable
        (fun i : ι =>
          ∏' k : Fin (m i),
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    hmul_sigma.sigma' hmul_inner
  
  have houter_eq :
      (fun i : ι =>
          ∏' k : Fin (m i),
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
        = (fun i : ι => weierstrass_E p (s / z i) ^ m i) := by
    funext i
    have hconst :
        (fun k : Fin (m i) =>
            weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1))
          = (fun _ : Fin (m i) => weierstrass_E p (s / z i)) := by
      funext k; rfl
    rw [hconst, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [houter_eq] at houter_mul
  exact houter_mul

lemma tprod_pow_weierstrass_E_div_ne_zero_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (x : ℂ) (hx : ∀ i : ι, x ≠ z i) :
    (∏' i : ι, weierstrass_E p (x / z i) ^ m i) ≠ 0 := by
  classical
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma := summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hxsigma : ∀ j : Σ i : ι, Fin (m i), x ≠ z j.1 := fun j => hx j.1
  have hne_sigma :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (x / z j.1)) ≠ 0 :=
    Hadamard.OrderOne.tprod_weierstrass_E_div_ne_zero_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma x hxsigma
  have hconv :
      (∏' j : Σ i : ι, Fin (m i), weierstrass_E p (x / z j.1)) =
        ∏' i : ι, weierstrass_E p (x / z i) ^ m i :=
    tprod_sigma_weierstrass_E_eq_tprod_pow_generic
      (z := z) (m := m) (p := p) hz0 hsum x
  rw [hconv] at hne_sigma
  exact hne_sigma

lemma multipliable_pow_weierstrass_E_div_of_summable
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (s : ℂ) :
    Multipliable
      (fun ρ : Z.Zero => weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ) :=
  multipliable_pow_weierstrass_E_div_generic
    (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum s

noncomputable def sigmaFiberSplitEquiv
    {ι : Type 0} [DecidableEq ι] {m : ι → ℕ} (b : ι) :
    (Σ i : ι, Fin (m i)) ≃
      Fin (m b) ⊕ (Σ i : {i : ι // i ≠ b}, Fin (m i.val)) :=
  { toFun := fun j =>
      if h : j.1 = b then Sum.inl (h ▸ j.2)
      else Sum.inr ⟨⟨j.1, h⟩, j.2⟩
    invFun := fun x =>
      match x with
      | Sum.inl k => ⟨b, k⟩
      | Sum.inr j => ⟨j.1.val, j.2⟩
    left_inv := fun ⟨i, k⟩ => by
      simp only
      split_ifs with h
      · subst h; rfl
      · rfl
    right_inv := fun x => by
      match x with
      | Sum.inl k => simp
      | Sum.inr ⟨⟨i, hi⟩, k⟩ => simp [hi] }

lemma tprod_pow_weierstrass_E_split_generic
    {ι : Type 0} [Countable ι] {z : ι → ℂ} {m : ι → ℕ} {p : ℕ}
    (hz0 : ∀ i : ι, z i ≠ 0)
    (hsum : Summable (fun i : ι => (m i : ℝ) / ‖z i‖ ^ (p + 1)))
    (b : ι) (s : ℂ) :
    (∏' i : ι, weierstrass_E p (s / z i) ^ m i) =
      weierstrass_E p (s / z b) ^ m b *
        (∏' i : {i : ι // i ≠ b}, weierstrass_E p (s / z i.val) ^ m i.val) := by
  classical
  let f : ι → ℂ := fun i => weierstrass_E p (s / z i)
  let g : (Σ i : ι, Fin (m i)) → ℂ := fun j => f j.1
  let e := sigmaFiberSplitEquiv (m := m) b
  have hz0_sigma : ∀ j : Σ i : ι, Fin (m i), z j.1 ≠ 0 := fun j => hz0 j.1
  have hsum_sigma :=
    summable_sigma_inv_norm_pow_generic (z := z) (m := m) (p := p) hsum
  have hmul_sigma : Multipliable g :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : ι, Fin (m i) => z j.1) (p := p) hz0_sigma hsum_sigma s
  have hmul_inner :
      ∀ i : ι, Multipliable
        (fun k : Fin (m i) =>
          weierstrass_E p (s / z (⟨i, k⟩ : Σ i : ι, Fin (m i)).1)) :=
    fun _ => Multipliable.of_finite
  have hsigma_eq :
      (∏' j : Σ i : ι, Fin (m i), g j) =
        ∏' i : ι, weierstrass_E p (s / z i) ^ m i := by
    simpa [f, g] using
      (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := z) (m := m) (p := p) hz0 hsum s)
  let h : Fin (m b) ⊕ (Σ i : {i : ι // i ≠ b}, Fin (m i.val)) → ℂ :=
    fun x => g (e.symm x)
  have hequiv : (∏' j, g j) = ∏' x, h x := (Equiv.tprod_eq e.symm g).symm
  have hmul_left : Multipliable (h ∘ Sum.inl) := Multipliable.of_finite
  have hsum_sub :
      Summable (fun i : {i : ι // i ≠ b} =>
        (m i.val : ℝ) / ‖z i.val‖ ^ (p + 1)) :=
    hsum.comp_injective Subtype.val_injective
  have hcompl_summable :
      Summable (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
        (1 : ℝ) / ‖z j.1.val‖ ^ (p + 1)) := by
    exact summable_sigma_inv_norm_pow_generic
      (z := fun i : {i : ι // i ≠ b} => z i.val)
      (m := fun i : {i : ι // i ≠ b} => m i.val) (p := p) hsum_sub
  have hmul_right_sigma :
      Multipliable (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
        weierstrass_E p (s / z j.1.val)) :=
    Hadamard.OrderOne.multipliable_weierstrass_E_of_summable_inv_norm_pow
      (z := fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) => z j.1.val)
      (p := p) (fun j => hz0 j.1.val) hcompl_summable s
  have hright_eq :
      (h ∘ Sum.inr) =
        (fun j : Σ i : {i : ι // i ≠ b}, Fin (m i.val) =>
          weierstrass_E p (s / z j.1.val)) := by
    funext ⟨⟨i, hi⟩, k⟩; rfl
  have hmul_right : Multipliable (h ∘ Sum.inr) := by rw [hright_eq]; exact hmul_right_sigma
  have hsplit := Multipliable.tprod_sum hmul_left hmul_right
  have hleft_eq : (∏' k, h (Sum.inl k)) = weierstrass_E p (s / z b) ^ m b := by
    have : (fun k : Fin (m b) => h (Sum.inl k)) =
        (fun _ : Fin (m b) => weierstrass_E p (s / z b)) := by funext; rfl
    rw [this, tprod_fintype, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hright_val :
      (∏' j, h (Sum.inr j)) =
        ∏' i : {i : ι // i ≠ b}, weierstrass_E p (s / z i.val) ^ m i.val := by
    rw [show (∏' j, h (Sum.inr j)) = ∏' j, (h ∘ Sum.inr) j from rfl, hright_eq]
    simpa using
      (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := fun i : {i : ι // i ≠ b} => z i.val)
        (m := fun i : {i : ι // i ≠ b} => m i.val)
        (p := p)
        (fun i => hz0 i.val)
        hsum_sub
        s)
  rw [← hsigma_eq, hequiv, hsplit, hleft_eq, hright_val]

theorem analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank
    {f : ℂ → ℂ} (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) (ρ : Z.Zero) :
    analyticOrderNatAt (canonicalProductZeroSetMultiplicityRank Z p)
      (Z.z ρ) = Z.mult ρ := by
  classical
  
  set f₁ : ℂ → ℂ := fun s => weierstrass_E p (s / Z.z ρ) ^ Z.mult ρ with hf₁_def
  set Q : ℂ → ℂ := fun s =>
    ∏' ρ' : {ρ' : Z.Zero // ρ' ≠ ρ},
      weierstrass_E p (s / Z.z ρ'.val) ^ Z.mult ρ'.val with hQ_def
  
  have hP_fun_eq :
      canonicalProductZeroSetMultiplicityRank Z p = fun s => f₁ s * Q s := by
    funext s
    rw [hf₁_def, hQ_def]
    exact (canonicalProductZeroSetMultiplicityRank_eq_tprod_pow Z hsum h_z_ne_zero s).trans
      (tprod_pow_weierstrass_E_split_generic
        (z := Z.z) (m := Z.mult) (p := p) h_z_ne_zero hsum ρ s)
  
  have hf₁_diff : Differentiable ℂ f₁ := by
    simp only [hf₁_def]
    exact ((weierstrass_E_differentiable p).comp (by fun_prop)).pow _
  have hf₁_analytic : AnalyticAt ℂ f₁ (Z.z ρ) := hf₁_diff.analyticAt _
  
  have hf₁_order : analyticOrderNatAt f₁ (Z.z ρ) = Z.mult ρ := by
    have hbase :
        analyticOrderNatAt (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) (Z.z ρ) = 1 :=
      analyticOrderNatAt_weierstrass_E_div (p := p) (h_z_ne_zero ρ)
    
    have hf₁_eq :
        f₁ = (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) ^ Z.mult ρ := by
      funext s; simp [hf₁_def, Pi.pow_apply]
    have hg_an : AnalyticAt ℂ (fun s : ℂ => weierstrass_E p (s / Z.z ρ)) (Z.z ρ) :=
      ((weierstrass_E_differentiable p).comp (by fun_prop)).analyticAt _
    rw [hf₁_eq, analyticOrderNatAt_pow hg_an, hbase]
    simp
  
  have hQ_ne : Q (Z.z ρ) ≠ 0 := by
    simp only [hQ_def]
    exact tprod_pow_weierstrass_E_div_ne_zero_generic
      (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
      (m := fun ρ' => Z.mult ρ'.val) (p := p)
      (fun ρ' => h_z_ne_zero ρ'.val)
      (hsum.comp_injective Subtype.val_injective) (Z.z ρ)
      (fun ρ' hEq => ρ'.2 (h_inj hEq).symm)
  
  have hQ_analytic : AnalyticAt ℂ Q (Z.z ρ) := by
    change ∃ _, _
    have hz0' : ∀ ρ' : {ρ' : Z.Zero // ρ' ≠ ρ}, Z.z ρ'.val ≠ 0 :=
      fun ρ' => h_z_ne_zero ρ'.val
    have hsum' : Summable (fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} =>
        (Z.mult ρ'.val : ℝ) / ‖Z.z ρ'.val‖ ^ (p + 1)) :=
      hsum.comp_injective Subtype.val_injective
    
    have hsum_sigma :=
      summable_sigma_inv_norm_pow_generic
        (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
        (m := fun ρ' => Z.mult ρ'.val) (p := p) hsum'

    have hQ_sigma_diff :
        Differentiable ℂ (fun s : ℂ =>
          ∏' j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val),
            weierstrass_E p (s / Z.z j.1.val)) :=
      Hadamard.OrderOne.differentiable_tprod_weierstrass_E_of_summable_inv_norm_pow
        (z := fun j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val) => Z.z j.1.val)
        (p := p) (fun j => hz0' j.1) hsum_sigma
    have hQ_eq :
        Q = fun s => ∏' j : Σ i : {i : Z.Zero // i ≠ ρ}, Fin (Z.mult i.val),
          weierstrass_E p (s / Z.z j.1.val) := by
      funext s; rw [hQ_def]
      exact (tprod_sigma_weierstrass_E_eq_tprod_pow_generic
        (z := fun ρ' : {ρ' : Z.Zero // ρ' ≠ ρ} => Z.z ρ'.val)
        (m := fun ρ' => Z.mult ρ'.val) (p := p) hz0' hsum' s).symm
    exact (hQ_eq ▸ hQ_sigma_diff).analyticAt _
  
  have hQ_order : analyticOrderNatAt Q (Z.z ρ) = 0 := by
    simp only [analyticOrderNatAt]
    rw [hQ_analytic.analyticOrderAt_eq_zero.mpr hQ_ne]; rfl
  have hf₁_order_ne_top : analyticOrderAt f₁ (Z.z ρ) ≠ ⊤ := by
    intro htop
    have h0 : analyticOrderNatAt f₁ (Z.z ρ) = 0 := by
      simp only [analyticOrderNatAt, htop]; rfl
    rw [hf₁_order] at h0
    exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) h0
  have hQ_order_ne_top : analyticOrderAt Q (Z.z ρ) ≠ ⊤ := by
    rw [Ne, analyticOrderAt_eq_top]
    intro hev
    exact hQ_ne hev.self_of_nhds
  rw [hP_fun_eq, show (fun s => f₁ s * Q s) = f₁ * Q from rfl,
      analyticOrderNatAt_mul hf₁_analytic hQ_analytic hf₁_order_ne_top hQ_order_ne_top,
      hf₁_order, hQ_order, Nat.add_zero]

theorem exists_quotient_entire
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSetMultiplicity f) [Countable Z.Zero] {p : ℕ}
    (hsum : Summable (fun ρ : Z.Zero => (Z.mult ρ : ℝ) / ‖Z.z ρ‖ ^ (p + 1)))
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_mult : ∀ ρ : Z.Zero, analyticOrderNatAt f (Z.z ρ) = Z.mult ρ) :
    ∃ Q : ℂ → ℂ,
      Differentiable ℂ Q ∧ (∀ z : ℂ, Q z ≠ 0) ∧
      (∀ z : ℂ, f z = canonicalProductZeroSetMultiplicityRank Z p z * Q z) := by
  classical
  set P := canonicalProductZeroSetMultiplicityRank Z p with hP_def
  
  have hP_diff : Differentiable ℂ P :=
    canonicalProductZeroSetMultiplicityRank_differentiable Z hsum h_z_ne_zero
  have hP_zero_iff : ∀ s, P s = 0 ↔ ∃ ρ, s = Z.z ρ :=
    canonicalProductZeroSetMultiplicityRank_eq_zero_iff Z hsum h_inj h_z_ne_zero
  have hP_mult : ∀ ρ, analyticOrderNatAt P (Z.z ρ) = Z.mult ρ :=
    analyticOrderNatAt_canonicalProductZeroSetMultiplicityRank Z hsum h_inj h_z_ne_zero
  
  have hP_ord_ne_top : ∀ ρ, analyticOrderAt P (Z.z ρ) ≠ ⊤ := by
    intro ρ htop
    have : analyticOrderNatAt P (Z.z ρ) = 0 := by simp only [analyticOrderNatAt, htop]; rfl
    rw [hP_mult ρ] at this; exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) this
  have hf_ord_ne_top : ∀ ρ, analyticOrderAt f (Z.z ρ) ≠ ⊤ := by
    intro ρ htop
    have : analyticOrderNatAt f (Z.z ρ) = 0 := by simp only [analyticOrderNatAt, htop]; rfl
    rw [h_mult ρ] at this; exact (Nat.pos_iff_ne_zero.mp (Z.mult_pos ρ)) this
  
  have hrem : ∀ z₀ : ℂ, ∃ q : ℂ,
      AnalyticAt ℂ (fun z => if z = z₀ then q else f z / P z) z₀ := by
    intro z₀
    by_cases hPz₀ : P z₀ = 0
    · 
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z₀).mp hPz₀
      exact Hadamard.OrderOne.exists_analyticAt_update_div_of_analyticOrderNatAt_eq
        (hf_entire.analyticAt _) (hP_diff.analyticAt _)
        (hf_ord_ne_top ρ) (hP_ord_ne_top ρ) ((h_mult ρ).trans (hP_mult ρ).symm)
    · 
      exact ⟨f z₀ / P z₀,
        ((hf_entire.analyticAt z₀).div (hP_diff.analyticAt z₀) hPz₀).congr <|
          by
            filter_upwards with z
            simp only [Pi.div_apply]
            split_ifs with h <;> [rw [h]; rfl]⟩
  
  choose Q hQ_an using hrem
  
  have hQ_eq_div : ∀ z, P z ≠ 0 → Q z = f z / P z := by
    intro z hPz
    
    set g : ℂ → ℂ := fun w => if w = z then Q z else f w / P w with hg_def
    
    have hg_cont : ContinuousAt g z := (hQ_an z).continuousAt
    
    have hg_fP : g =ᶠ[𝓝[≠] z] fun w => f w / P w :=
      eventually_nhdsWithin_of_forall fun w hw => ite_eq_right hw
    
    have hfP_cont : ContinuousAt (fun w => f w / P w) z :=
      hf_entire.continuous.continuousAt.div hP_diff.continuous.continuousAt hPz
    
    have h1 : Filter.Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
      hg_cont.tendsto.mono_left nhdsWithin_le_nhds
    
    have h2 : Filter.Tendsto g (𝓝[≠] z) (𝓝 (f z / P z)) :=
      (tendsto_congr' hg_fP).mpr (hfP_cont.tendsto.mono_left nhdsWithin_le_nhds)
    
    have hgz : g z = Q z := ite_eq_left rfl
    exact hgz ▸ tendsto_nhds_unique h1 h2
  
  have hP_isolated : ∀ ρ : Z.Zero, ∀ᶠ z in 𝓝[≠] (Z.z ρ), P z ≠ 0 := by
    intro ρ
    rcases (hP_diff.analyticAt (Z.z ρ)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (analyticOrderAt_eq_top.mpr h) (hP_ord_ne_top ρ)
    · exact h
  
  have hQ_diff : Differentiable ℂ Q := by
    intro z₀
    by_cases hPz₀ : P z₀ = 0
    · 
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z₀).mp hPz₀
      have h_imp := eventually_nhdsWithin_iff.mp (hP_isolated ρ)
      have hQ_near : Q =ᶠ[𝓝 (Z.z ρ)]
          fun z => if z = Z.z ρ then Q (Z.z ρ) else f z / P z := by
        filter_upwards [h_imp] with z hz
        by_cases heq : z = Z.z ρ
        · subst heq; simp
        · rw [ite_eq_right heq, hQ_eq_div z (hz heq)]
      exact (hQ_an (Z.z ρ)).differentiableAt.congr_of_eventuallyEq hQ_near
    · 
      have hPne := hP_diff.continuous.continuousAt.eventually_ne hPz₀
      have hQ_near : Q =ᶠ[𝓝 z₀] fun z => f z / P z := by
        filter_upwards [hPne] with z hz; exact hQ_eq_div z hz
      exact (hf_entire.differentiableAt.div hP_diff.differentiableAt hPz₀).congr_of_eventuallyEq
        hQ_near
  
  have hfact : ∀ z, f z = P z * Q z := by
    intro z
    by_cases hPz : P z = 0
    · rw [hPz, zero_mul]; exact (h_zeros_only z).mpr ((hP_zero_iff z).mp hPz)
    · rw [hQ_eq_div z hPz, mul_comm, div_mul_cancel₀ (f z) hPz]
  
  have hQ_ne : ∀ z, Q z ≠ 0 := by
    intro z
    by_cases hPz : P z = 0
    · 
      obtain ⟨ρ, rfl⟩ := (hP_zero_iff z).mp hPz
      intro hQz
      
      have hQ_ne_top : analyticOrderAt Q (Z.z ρ) ≠ ⊤ := by
        rw [Ne, analyticOrderAt_eq_top]; intro hev; apply hf_ord_ne_top ρ
        rw [analyticOrderAt_eq_top]
        filter_upwards [hev] with w hw; rw [hfact w, hw, mul_zero]
      
      have hmul := analyticOrderNatAt_mul (hP_diff.analyticAt (Z.z ρ))
        (hQ_diff.analyticAt (Z.z ρ)) (hP_ord_ne_top ρ) hQ_ne_top
      rw [← show f = P * Q from funext hfact, h_mult ρ, hP_mult ρ] at hmul
      
      have hQ0 : analyticOrderNatAt Q (Z.z ρ) = 0 := by omega
      
      have hord_zero : analyticOrderAt Q (Z.z ρ) = 0 := by
        have h := ENat.natCast_toNat hQ_ne_top
        simp only [analyticOrderNatAt] at hQ0; rw [hQ0, Nat.cast_zero] at h; exact h.symm
      exact absurd hQz ((hQ_diff.analyticAt _).analyticOrderAt_eq_zero.mp hord_zero)
    · 
      rw [hQ_eq_div z hPz]
      exact div_ne_zero (by intro h; exact hPz ((hP_zero_iff z).mpr ((h_zeros_only z).mp h))) hPz
  exact ⟨Q, hQ_diff, hQ_ne, hfact⟩


end General
end Hadamard
