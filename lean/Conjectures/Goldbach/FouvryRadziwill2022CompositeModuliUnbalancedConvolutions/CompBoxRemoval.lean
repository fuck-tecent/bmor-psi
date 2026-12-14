import Mathlib
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.LandreauShiu

open Finset BigOperators

namespace FouvryRadziwillComp

/-! ### Elementary Helpers -/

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

private lemma sum_mul_le_sqrt_sum_sq {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, f i * g i ≤
      Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

private lemma log_ge_two_of_ge_twelve {x : ℝ} (hx : 12 ≤ x) : 2 ≤ Real.log x := by
  have hexp2 : Real.exp 2 ≤ x := by
    have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have heq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    rw [heq]
    nlinarith
  have hlog := Real.log_le_log (Real.exp_pos 2) hexp2
  rwa [Real.log_exp] at hlog

private lemma tau_le_self {m : ℕ} (hm : 1 ≤ m) : FouvryRadziwill.tau m ≤ (m : ℝ) := by
  unfold FouvryRadziwill.tau
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    obtain ⟨hdm, _⟩ := Nat.mem_divisors.mp hd
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdm (by omega), Nat.le_of_dvd (by omega) hdm⟩
  have hcard : m.divisors.card ≤ m := by
    calc
      m.divisors.card ≤ (Finset.Icc 1 m).card := Finset.card_le_card hsub
      _ = m := by simp
  exact_mod_cast hcard

private lemma compSet_card_le {Q : ℝ} (hQ : 0 ≤ Q) (a : ℤ) :
    ((compSet Q a).card : ℝ) ≤ 2 * Q := by
  have hsub : compSet Q a ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := by
    intro q hq
    obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Icc.mp hqI).2⟩
  have hcard : (compSet Q a).card ≤ ⌊2 * Q⌋₊ := by
    calc
      (compSet Q a).card ≤ (Finset.Icc 1 ⌊2 * Q⌋₊).card := Finset.card_le_card hsub
      _ = ⌊2 * Q⌋₊ := by simp
  calc
    ((compSet Q a).card : ℝ) ≤ (⌊2 * Q⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * Q := Nat.floor_le (by linarith)

private lemma sum_inv_totient_compSet_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℝ) (a : ℤ), 1 ≤ Q →
      ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := sum_inv_totient_Icc_le
  refine ⟨C, hC, fun Q a hQ => ?_⟩
  have hsub : compSet Q a ⊆ (Finset.Icc ⌊Q⌋₊ ⌊2 * Q⌋₊).filter (fun q : ℕ => 1 ≤ q) := by
    intro q hq
    obtain ⟨hqI, hq1, _⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hqI, hq1⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
    (hbound Q hQ)

private lemma regime_bounds {M N x Q ε : ℝ} {a : ℤ}
    (hε : 0 < ε) (hreg : CompRegime M N x Q ε)
    (ha1 : 1 ≤ a.natAbs) (hax : (a.natAbs : ℝ) ≤ x / 12) :
    12 ≤ x ∧ 2 ≤ Real.log x ∧ M ≤ x ∧ N ≤ x ∧ Q ≤ x := by
  obtain ⟨h2N, hNM, hxlo, _, h1Q, hbranch⟩ := hreg
  have hx12 : 12 ≤ x := by
    have ha1R : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast ha1
    linarith
  have hlog2 : 2 ≤ Real.log x := log_ge_two_of_ge_twelve hx12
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
        have heq : Q ^ ((11 : ℝ) / 12) *
            (Q ^ (-((11 : ℝ) / 12)) * x ^ (((17 : ℝ) / 36) - ε)) =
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
  exact ⟨hx12, hlog2, hMx, hNx, hQx⟩

private lemma exists_X0_log_le_sqrt {B : ℝ} (hB : 0 ≤ B) :
    ∃ X₀ : ℝ, 12 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      2 * (Real.log x) ^ B ≤ x ^ ((1 : ℝ) / 2) := by
  obtain ⟨C₁, hC₁, h1⟩ := FouvryRadziwill.log_pow_le_const_mul_exp_log_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1) hB
  obtain ⟨C₂, hC₂, h2⟩ := FouvryRadziwill.exp_log_rpow_le_const_mul_rpow
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1 / 4)
  set C₀ : ℝ := 2 * C₁ * C₂
  have hC₀_pos : 0 < C₀ := by positivity
  set X₀ : ℝ := max 12 (C₀ ^ 4)
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx12 : 12 ≤ x := (le_max_left _ _).trans hx
  have hx2 : 2 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hC₀_le : C₀ ≤ x ^ ((1 : ℝ) / 4) := by
    have hpow : C₀ ^ 4 ≤ x := (le_max_right _ _).trans hx
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast C₀ 4, ← Real.rpow_mul hC₀_pos.le] at hr
    have hexp : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
    rwa [hexp, Real.rpow_one] at hr
  have hstep1 : 2 * (Real.log x) ^ B ≤ C₀ * x ^ ((1 : ℝ) / 4) := by
    have ha := h1 x hx2
    have hb := h2 x hx2
    calc
      2 * (Real.log x) ^ B
        ≤ 2 * (C₁ * Real.exp (1 * (Real.log x) ^ ((1 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left ha (by norm_num)
      _ ≤ 2 * (C₁ * (C₂ * x ^ ((1 : ℝ) / 4))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb hC₁.le) (by norm_num)
      _ = C₀ * x ^ ((1 : ℝ) / 4) := by dsimp [C₀]; ring
  calc
    2 * (Real.log x) ^ B
      ≤ C₀ * x ^ ((1 : ℝ) / 4) := hstep1
    _ ≤ x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 4) :=
        mul_le_mul_of_nonneg_right hC₀_le (by positivity)
    _ = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hx_pos]
        norm_num

/-! ### Admissible β Helpers -/

private lemma interval_restrict_exists {lo hi N₁ N₂ nLo nHi : ℕ}
    (h1 : lo ≤ N₁) (h12 : N₁ ≤ N₂) (h2 : N₂ ≤ hi) :
    ∃ N₁' N₂' : ℕ, lo ≤ N₁' ∧ N₁' ≤ N₂' ∧ N₂' ≤ hi ∧
      ∀ n, (n ∈ Finset.Ioc nLo nHi ∧ n ∈ Finset.Ioc N₁ N₂) ↔ n ∈ Finset.Ioc N₁' N₂' := by
  by_cases hcmp : max N₁ nLo ≤ min N₂ nHi
  · refine ⟨max N₁ nLo, min N₂ nHi, le_trans h1 (le_max_left _ _), hcmp,
      le_trans (min_le_left _ _) h2, fun n => ?_⟩
    simp only [Finset.mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  · refine ⟨lo, lo, le_rfl, le_rfl, le_trans h1 (le_trans h12 h2), fun n => ?_⟩
    simp only [Finset.mem_Ioc]
    omega

private lemma isAdmissibleBeta_restrict {N : ℝ} {β : ℕ → ℂ} (hβ : IsAdmissibleBeta N β)
    (nLo nHi : ℕ) :
    IsAdmissibleBeta N (fun n => if n ∈ Finset.Ioc nLo nHi then β n else 0) := by
  rcases hβ with ⟨N₁, N₂, h1, h12, h2, hval⟩ | ⟨N₁, N₂, h1, h12, h2, hval⟩
  · obtain ⟨N₁', N₂', h1', h12', h2', hiff⟩ := interval_restrict_exists (nLo := nLo) (nHi := nHi) h1 h12 h2
    refine Or.inl ⟨N₁', N₂', h1', h12', h2', fun n => ?_⟩
    dsimp only
    rw [hval n]
    by_cases hA : n ∈ Finset.Ioc nLo nHi
    · by_cases hB : n ∈ Finset.Ioc N₁ N₂
      · have hC : n ∈ Finset.Ioc N₁' N₂' := (hiff n).mp ⟨hA, hB⟩
        simp [hA, hB, hC]
      · have hC : n ∉ Finset.Ioc N₁' N₂' := fun h => hB ((hiff n).mpr h).2
        simp [hA, hB, hC]
    · have hC : n ∉ Finset.Ioc N₁' N₂' := fun h => hA ((hiff n).mpr h).1
      simp [hA, hC]
  · obtain ⟨N₁', N₂', h1', h12', h2', hiff⟩ := interval_restrict_exists (nLo := nLo) (nHi := nHi) h1 h12 h2
    refine Or.inr ⟨N₁', N₂', h1', h12', h2', fun n => ?_⟩
    dsimp only
    rw [hval n]
    by_cases hA : n ∈ Finset.Ioc nLo nHi
    · by_cases hB : n ∈ Finset.Ioc N₁ N₂
      · have hC : n ∈ Finset.Ioc N₁' N₂' := (hiff n).mp ⟨hA, hB⟩
        simp [hA, hB, hC]
      · have hC : n ∉ Finset.Ioc N₁' N₂' := fun h => hB ((hiff n).mpr h).2
        simp [hA, hB, hC]
    · have hC : n ∉ Finset.Ioc N₁' N₂' := fun h => hA ((hiff n).mpr h).1
      simp [hA, hC]

private lemma isAdmissibleBeta_norm_le {N x : ℝ} {β : ℕ → ℂ}
    (h2N : 2 ≤ N) (hNx : N ≤ x) (hx12 : 12 ≤ x) (hβ : IsAdmissibleBeta N β) :
    ∀ n : ℕ, ‖β n‖ ≤ 2 * Real.log x := by
  have hlog2 : 2 ≤ Real.log x := log_ge_two_of_ge_twelve hx12
  have hlog2x_le : Real.log (2 * x) ≤ 2 * Real.log x := by
    have harg : 2 * x ≤ x ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by linarith) harg
    rw [Real.log_pow] at h1
    simpa using h1
  intro n
  rcases hβ with ⟨N₁, N₂, h1, _, h2, hval⟩ | ⟨N₁, N₂, _, _, _, hval⟩
  · rw [hval n]
    split_ifs with hn
    · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hn_lo : ⌊N⌋₊ < n := lt_of_le_of_lt h1 (Finset.mem_Ioc.mp hn).1
      have hfl2 : 2 ≤ ⌊N⌋₊ := Nat.le_floor (by norm_cast)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by omega
        exact_mod_cast this
      have hn_le : (n : ℝ) ≤ 2 * x := by
        have hleN : n ≤ ⌊2 * N⌋₊ := (Finset.mem_Ioc.mp hn).2.trans h2
        have h1R : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast hleN
        have h2R : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
        linarith
      exact (ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hn_pos hn_le)).trans
        hlog2x_le
    · rw [norm_zero]
      linarith
  · rw [hval n]
    split_ifs
    · rw [norm_one]
      linarith
    · rw [norm_zero]
      linarith

private lemma deltaCompHyp_congr_beta {α β₁ β₂ : ℕ → ℂ} {M N x Q : ℝ} {a : ℤ}
    (hβ : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, β₁ n = β₂ n) :
    deltaCompHyp α β₁ M N x Q a = deltaCompHyp α β₂ M N x Q a := by
  unfold deltaCompHyp
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  unfold errCompHyp
  congr 1
  · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
    rw [hβ n (Finset.mem_filter.mp hn).1]
  · congr 1
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
    rw [hβ n (Finset.mem_filter.mp hn).1]

/-! ### Small-x Trivial Bound -/

private lemma deltaCompHyp_le_small (k : ℕ) (a : ℤ) {M N x Q X₀ : ℝ} {α β : ℕ → ℂ}
    (h2N : 2 ≤ N) (hNM : N ≤ M) (h1Q : 1 ≤ Q) (hMx : M ≤ x) (hQx : Q ≤ x)
    (hx12 : 12 ≤ x) (hxX₀ : x ≤ X₀)
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : IsAdmissibleBeta N β) :
    deltaCompHyp α β M N x Q a ≤ 2 * (2 * X₀) ^ (k + 4) := by
  have hM1 : 1 ≤ M := by linarith
  have hNx : N ≤ x := hNM.trans hMx
  have hX₀_nn : 0 ≤ 2 * X₀ := by linarith
  have hβ_norm : ∀ n : ℕ, ‖β n‖ ≤ 2 * X₀ := by
    intro n
    have h1 := isAdmissibleBeta_norm_le h2N hNx hx12 hβ n
    have h2 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    linarith
  have hsum_le : ∀ (P : ℕ → ℕ → Prop) [DecidableRel P],
      ‖∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), α m * β n‖ ≤
        (2 * X₀) ^ (k + 3) := by
    intro P _
    have hinner : ∀ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), ‖α m * β n‖ ≤
          (2 * X₀) * ((2 * X₀) ^ k * (2 * X₀)) := by
      intro m hm
      have hm1 : 1 ≤ m := FouvryRadziwill.dyadic2_pos hM1 hm
      have hmle : (m : ℝ) ≤ 2 * X₀ :=
        (FouvryRadziwill.dyadic2_le (by linarith) hm).trans (by linarith)
      have hαm : ‖α m‖ ≤ (2 * X₀) ^ k :=
        (hα m hm).trans (pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg m)
          ((tau_le_self hm1).trans hmle) k)
      have hcard_n : (((FouvryRadziwill.dyadic2 N).filter (fun n => P m n)).card : ℝ) ≤
          2 * X₀ := by
        have h1 : (((FouvryRadziwill.dyadic2 N).filter (fun n => P m n)).card : ℝ) ≤
            ((FouvryRadziwill.dyadic2 N).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
        exact h1.trans ((FouvryRadziwill.dyadic2_card_le (by linarith)).trans (by linarith))
      calc
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), ‖α m * β n‖
          ≤ ∑ _n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n),
              ((2 * X₀) ^ k * (2 * X₀)) := by
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul]
            exact mul_le_mul hαm (hβ_norm n) (norm_nonneg _) (by positivity)
        _ = (((FouvryRadziwill.dyadic2 N).filter (fun n => P m n)).card : ℝ) *
              ((2 * X₀) ^ k * (2 * X₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * X₀) * ((2 * X₀) ^ k * (2 * X₀)) :=
            mul_le_mul_of_nonneg_right hcard_n (by positivity)
    have hcard_m : ((FouvryRadziwill.dyadic2 M).card : ℝ) ≤ 2 * X₀ :=
      (FouvryRadziwill.dyadic2_card_le (by linarith)).trans (by linarith)
    calc
      ‖∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), α m * β n‖
        ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ‖∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), α m * β n‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n), ‖α m * β n‖ :=
          Finset.sum_le_sum fun m _ => norm_sum_le _ _
      _ ≤ ∑ _m ∈ FouvryRadziwill.dyadic2 M, ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀))) :=
          Finset.sum_le_sum hinner
      _ = ((FouvryRadziwill.dyadic2 M).card : ℝ) * ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * X₀) * ((2 * X₀) * ((2 * X₀) ^ k * (2 * X₀))) :=
          mul_le_mul_of_nonneg_right hcard_m (by positivity)
      _ = (2 * X₀) ^ (k + 3) := by ring
  have hq_bound : ∀ q ∈ compSet Q a, ‖errCompHyp α β M N x q a‖ ≤ 2 * (2 * X₀) ^ (k + 3) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_filter.mp hq).2.1
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by
      have : 1 ≤ Nat.totient q := Nat.totient_pos.mpr hq1
      exact_mod_cast this
    have hcoef : ‖(((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ hphi1 (by positivity)
    unfold errCompHyp
    have h1 := hsum_le (fun m n =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)))
    have h2 := hsum_le (fun m n =>
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
      Nat.Coprime (m * n) q)
    have htri := norm_sub_le
      (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
        ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
          x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
          ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))),
          α m * β n)
      ((((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ) *
        (∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
          ∑ n ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) q),
            α m * β n))
    rw [norm_mul] at htri
    have h2' : ‖(((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ)‖ *
        ‖∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) q), α m * β n‖ ≤ (2 * X₀) ^ (k + 3) := by
      calc
        _ ≤ 1 * (2 * X₀) ^ (k + 3) := mul_le_mul hcoef h2 (norm_nonneg _) (by norm_num)
        _ = (2 * X₀) ^ (k + 3) := one_mul _
    unfold FouvryRadziwill.dyadic2 at h1 h2'
    linarith only [htri, h1, h2']
  have hcardQ : ((compSet Q a).card : ℝ) ≤ 2 * X₀ :=
    (compSet_card_le (by linarith) a).trans (by linarith)
  unfold deltaCompHyp
  calc
    ∑ q ∈ compSet Q a, ‖errCompHyp α β M N x q a‖
      ≤ ∑ _q ∈ compSet Q a, (2 * (2 * X₀) ^ (k + 3)) := Finset.sum_le_sum hq_bound
    _ = ((compSet Q a).card : ℝ) * (2 * (2 * X₀) ^ (k + 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * X₀) * (2 * (2 * X₀) ^ (k + 3)) :=
        mul_le_mul_of_nonneg_right hcardQ (by positivity)
    _ = 2 * (2 * X₀) ^ (k + 4) := by rw [pow_succ]; ring

/-! ### Short-Interval Divisor Moment Bound for Boundary Strips -/

private lemma shift_pos_of_gt {x : ℝ} {a : ℤ} {ℓ : ℕ}
    (hax : (a.natAbs : ℝ) ≤ x / 12) (hℓ : x / 2 < (ℓ : ℝ)) (hx : 0 < x) :
    0 < ((ℓ : ℤ) - a) ∧ 1 ≤ (((ℓ : ℤ) - a).natAbs) ∧
      ((((ℓ : ℤ) - a).natAbs : ℕ) : ℝ) = (ℓ : ℝ) - (a : ℝ) := by
  have ha_le : (a : ℝ) ≤ x / 12 := by
    have h1 : (a : ℝ) ≤ |(a : ℝ)| := le_abs_self _
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have hzR : (0 : ℝ) < (((ℓ : ℤ) - a : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : 0 < (ℓ : ℤ) - a := by exact_mod_cast hzR
  have hnat1 : 1 ≤ ((ℓ : ℤ) - a).natAbs := by omega
  have hcast : ((((ℓ : ℤ) - a).natAbs : ℕ) : ℝ) = (ℓ : ℝ) - (a : ℝ) := by
    have hZ : ((((ℓ : ℤ) - a).natAbs : ℕ) : ℤ) = (ℓ : ℤ) - a := Int.natAbs_of_nonneg hz.le
    have hR : ((((((ℓ : ℤ) - a).natAbs : ℕ) : ℤ) : ℝ)) = (((ℓ : ℤ) - a : ℤ) : ℝ) := by
      exact_mod_cast hZ
    simpa using hR
  exact ⟨hz, hnat1, hcast⟩

private lemma card_compSet_dvd_le_tau {Q x : ℝ} {a : ℤ} {ℓ : ℕ}
    (hx : 0 < x) (hax : (a.natAbs : ℝ) ≤ x / 12) (hℓ : x / 2 < (ℓ : ℝ)) :
    (((compSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - a))).card : ℝ) ≤
      FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) := by
  obtain ⟨hz, hnat1, _⟩ := shift_pos_of_gt hax hℓ hx
  have hz_eq : ((((ℓ : ℤ) - a).natAbs : ℕ) : ℤ) = (ℓ : ℤ) - a := Int.natAbs_of_nonneg hz.le
  have hsub : (compSet Q a).filter (fun q : ℕ => (q : ℤ) ∣ ((ℓ : ℤ) - a)) ⊆
      (((ℓ : ℤ) - a).natAbs).divisors := by
    intro q hq
    have hdvdZ : (q : ℤ) ∣ ((ℓ : ℤ) - a) := (Finset.mem_filter.mp hq).2
    rw [← hz_eq] at hdvdZ
    exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp hdvdZ, by omega⟩
  unfold FouvryRadziwill.tau
  exact_mod_cast Finset.card_le_card hsub

private lemma sum_dyadic_prod_mem_le (k : ℕ) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (S : Finset ℕ) (hS_pos : ∀ ℓ ∈ S, 1 ≤ ℓ) (w : ℕ → ℝ) (hw : ∀ ℓ, 0 ≤ w ℓ) :
    ∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ FouvryRadziwill.dyadic2 N,
        (if m * n ∈ S then FouvryRadziwill.tau m ^ k * w (m * n) else 0) ≤
      ∑ ℓ ∈ S, FouvryRadziwill.tau ℓ ^ (k + 1) * w ℓ := by
  have _ := hN
  have hrew : ∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ FouvryRadziwill.dyadic2 N,
        (if m * n ∈ S then FouvryRadziwill.tau m ^ k * w (m * n) else 0) =
      ∑ ℓ ∈ S, w ℓ *
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0) := by
    have h1 : ∀ m ∈ FouvryRadziwill.dyadic2 M, ∀ n ∈ FouvryRadziwill.dyadic2 N,
        (if m * n ∈ S then FouvryRadziwill.tau m ^ k * w (m * n) else 0) =
          ∑ ℓ ∈ S, (if m * n = ℓ then FouvryRadziwill.tau m ^ k * w ℓ else 0) := by
      intro m _ n _
      exact (Finset.sum_ite_eq S (m * n) (fun ℓ => FouvryRadziwill.tau m ^ k * w ℓ)).symm
    calc
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n ∈ S then FouvryRadziwill.tau m ^ k * w (m * n) else 0)
        = ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ n ∈ FouvryRadziwill.dyadic2 N,
              ∑ ℓ ∈ S, (if m * n = ℓ then FouvryRadziwill.tau m ^ k * w ℓ else 0) :=
            Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => h1 m hm n hn
      _ = ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ ℓ ∈ S,
              ∑ n ∈ FouvryRadziwill.dyadic2 N,
                (if m * n = ℓ then FouvryRadziwill.tau m ^ k * w ℓ else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ ℓ ∈ S,
            ∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ FouvryRadziwill.dyadic2 N,
                (if m * n = ℓ then FouvryRadziwill.tau m ^ k * w ℓ else 0) := Finset.sum_comm
      _ = ∑ ℓ ∈ S, w ℓ *
            ∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ FouvryRadziwill.dyadic2 N,
                (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0) := by
            refine Finset.sum_congr rfl fun ℓ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            split_ifs <;> ring
  rw [hrew]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := hS_pos ℓ hℓ
  have hℓ0 : ℓ ≠ 0 := by omega
  have hinner : ∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ FouvryRadziwill.dyadic2 N,
        (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0) ≤
      FouvryRadziwill.tau ℓ ^ (k + 1) := by
    have hm_bound : ∀ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0) ≤
        if m ∣ ℓ then FouvryRadziwill.tau m ^ k else 0 := by
      intro m hm
      have hm1 : 1 ≤ m := FouvryRadziwill.dyadic2_pos hM hm
      by_cases hmd : m ∣ ℓ
      · simp only [hmd, ↓reduceIte]
        have hsub : (FouvryRadziwill.dyadic2 N).filter (fun n => m * n = ℓ) ⊆ {ℓ / m} := by
          intro n hn
          have heq : m * n = ℓ := (Finset.mem_filter.mp hn).2
          refine Finset.mem_singleton.mpr ?_
          have hcancel : m * n = m * (ℓ / m) := by rw [heq, Nat.mul_div_cancel' hmd]
          exact Nat.eq_of_mul_eq_mul_left hm1 hcancel
        have hcard : ((FouvryRadziwill.dyadic2 N).filter (fun n => m * n = ℓ)).card ≤ 1 := by
          calc
            ((FouvryRadziwill.dyadic2 N).filter (fun n => m * n = ℓ)).card
              ≤ ({ℓ / m} : Finset ℕ).card := Finset.card_le_card hsub
            _ = 1 := Finset.card_singleton _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcardR : (((FouvryRadziwill.dyadic2 N).filter (fun n => m * n = ℓ)).card : ℝ) ≤ 1 := by
          exact_mod_cast hcard
        calc
          (((FouvryRadziwill.dyadic2 N).filter (fun n => m * n = ℓ)).card : ℝ) *
              FouvryRadziwill.tau m ^ k
            ≤ 1 * FouvryRadziwill.tau m ^ k :=
              mul_le_mul_of_nonneg_right hcardR (pow_nonneg (FouvryRadziwill.tau_nonneg m) k)
          _ = FouvryRadziwill.tau m ^ k := one_mul _
      · simp only [hmd, ↓reduceIte]
        have hzero : ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0) = 0 := by
          refine Finset.sum_eq_zero fun n _ => ?_
          split_ifs with heq
          · exact absurd ⟨n, heq.symm⟩ hmd
          · rfl
        rw [hzero]
    have hdiv_sub : (FouvryRadziwill.dyadic2 M).filter (fun m => m ∣ ℓ) ⊆ ℓ.divisors := by
      intro m hm
      exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hm).2, hℓ0⟩
    have htau_div : ∀ m ∈ ℓ.divisors, FouvryRadziwill.tau m ^ k ≤ FouvryRadziwill.tau ℓ ^ k := by
      intro m hm
      have hmd : m ∣ ℓ := (Nat.mem_divisors.mp hm).1
      have hsub : m.divisors ⊆ ℓ.divisors := fun d hd =>
        Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans hmd, hℓ0⟩
      have hle : FouvryRadziwill.tau m ≤ FouvryRadziwill.tau ℓ := by
        unfold FouvryRadziwill.tau
        exact_mod_cast Finset.card_le_card hsub
      exact pow_le_pow_left₀ (FouvryRadziwill.tau_nonneg m) hle k
    calc
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0)
        ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M, (if m ∣ ℓ then FouvryRadziwill.tau m ^ k else 0) :=
          Finset.sum_le_sum hm_bound
      _ = ∑ m ∈ (FouvryRadziwill.dyadic2 M).filter (fun m => m ∣ ℓ), FouvryRadziwill.tau m ^ k := by
          rw [Finset.sum_filter]
      _ ≤ ∑ m ∈ ℓ.divisors, FouvryRadziwill.tau m ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hdiv_sub fun _ _ _ =>
            pow_nonneg (FouvryRadziwill.tau_nonneg _) k
      _ ≤ ∑ _m ∈ ℓ.divisors, FouvryRadziwill.tau ℓ ^ k := Finset.sum_le_sum htau_div
      _ = FouvryRadziwill.tau ℓ * FouvryRadziwill.tau ℓ ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, FouvryRadziwill.tau]
      _ = FouvryRadziwill.tau ℓ ^ (k + 1) := by rw [pow_succ']
  calc
    w ℓ * ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          (if m * n = ℓ then FouvryRadziwill.tau m ^ k else 0)
      ≤ w ℓ * FouvryRadziwill.tau ℓ ^ (k + 1) := mul_le_mul_of_nonneg_left hinner (hw ℓ)
    _ = FouvryRadziwill.tau ℓ ^ (k + 1) * w ℓ := mul_comm _ _

private lemma sum_tau_mul_shifted_Ioc_short (k : ℕ) :
    ∃ (C_s : ℝ) (κ : ℕ), 0 < C_s ∧
      ∀ (x Y Δ : ℝ) (a : ℤ),
        12 ≤ x → (a.natAbs : ℝ) ≤ x / 12 →
        x / 2 ≤ Y → Y + Δ ≤ 2 * x → (3 * x) ^ ((1 : ℝ) / 4) ≤ Δ →
        ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
            FouvryRadziwill.tau ℓ ^ (k + 1) *
              FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) ≤
          C_s * Δ * (Real.log x) ^ κ := by
  obtain ⟨C_a, κ_a, hC_a, hshort_a⟩ := sum_tau_pow_Ioc_short (2 * k + 2) (by omega)
  obtain ⟨C_b, κ_b, hC_b, hshort_b⟩ := sum_tau_pow_Ioc_short 2 (by norm_num)
  let κ : ℕ := max κ_a κ_b
  let C_s : ℝ := Real.sqrt (C_a * C_b) * (2 : ℝ) ^ κ
  have hC_s_pos : 0 < C_s := by dsimp [C_s]; positivity
  refine ⟨C_s, κ, hC_s_pos, fun x Y Δ a hx12 hax hYlo hYΔhi hΔlo => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlog2 : 2 ≤ Real.log x := log_ge_two_of_ge_twelve hx12
  have hlogx_nn : 0 ≤ Real.log x := by linarith
  have h2logx_ge1 : 1 ≤ 2 * Real.log x := by linarith
  have ha_abs : |(a : ℝ)| ≤ x / 12 := by
    have h2 : |(a : ℝ)| = (a.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  have ha_le : (a : ℝ) ≤ x / 12 := (le_abs_self _).trans ha_abs
  have ha_ge : -(x / 12) ≤ (a : ℝ) := by linarith [neg_abs_le (a : ℝ)]
  have hΔ1 : 1 ≤ Δ := by
    have h1 : (1 : ℝ) ≤ (3 * x) ^ ((1 : ℝ) / 4) := by
      calc
        (1 : ℝ) = (1 : ℝ) ^ ((1 : ℝ) / 4) := by simp
        _ ≤ (3 * x) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    exact h1.trans hΔlo
  have hY_nn : 0 ≤ Y := by linarith
  have hYa_nn : 0 ≤ Y - (a : ℝ) := by linarith
  have hlog8x_le : Real.log (8 * x) ≤ 2 * Real.log x := by
    have harg : 8 * x ≤ x ^ 2 := by nlinarith
    have h1 := Real.log_le_log (by linarith) harg
    rw [Real.log_pow] at h1
    simpa using h1
  have hcs := sum_mul_le_sqrt_sum_sq (Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊)
    (fun ℓ => FouvryRadziwill.tau ℓ ^ (k + 1))
    (fun ℓ => FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs))
  have hfac1 : ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, (FouvryRadziwill.tau ℓ ^ (k + 1)) ^ 2 ≤
      C_a * Δ * (2 * Real.log x) ^ κ := by
    have hsq_eq : ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, (FouvryRadziwill.tau ℓ ^ (k + 1)) ^ 2 =
        ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, ((ℓ.divisors.card : ℝ) ^ (2 * k + 2)) := by
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [← pow_mul, FouvryRadziwill.tau]
      congr 1
      ring
    rw [hsq_eq]
    have hcond : (Y + Δ) ^ ((1 : ℝ) / 4) ≤ Δ :=
      (Real.rpow_le_rpow (by linarith) (by linarith : Y + Δ ≤ 3 * x) (by norm_num)).trans hΔlo
    have h1 := hshort_a Y Δ hY_nn hΔ1 hcond
    have hlog_le : Real.log (2 * (Y + Δ) + 2) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith) (by linarith : 2 * (Y + Δ) + 2 ≤ 8 * x)).trans hlog8x_le
    have hlog_nn : 0 ≤ Real.log (2 * (Y + Δ) + 2) := Real.log_nonneg (by linarith)
    have hpow_le : (Real.log (2 * (Y + Δ) + 2)) ^ κ_a ≤ (2 * Real.log x) ^ κ :=
      (pow_le_pow_left₀ hlog_nn hlog_le κ_a).trans (pow_le_pow_right₀ h2logx_ge1 (le_max_left _ _))
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have hfac2 : ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
      (FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)) ^ 2 ≤
      C_b * Δ * (2 * Real.log x) ^ κ := by
    let z : ℕ → ℕ := fun ℓ => ((ℓ : ℤ) - a).natAbs
    have hℓ_gt : ∀ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, Y < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Y + Δ := by
      intro ℓ hℓ
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hℓ
      have hlo1 : (⌊Y⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hlo
      have hlo2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hhi1 : (ℓ : ℝ) ≤ (⌊Y + Δ⌋₊ : ℝ) := by exact_mod_cast hhi
      have hhi2 : (⌊Y + Δ⌋₊ : ℝ) ≤ Y + Δ := Nat.floor_le (by linarith)
      exact ⟨by linarith, hhi1.trans hhi2⟩
    have hinj : Set.InjOn z (Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊ : Set ℕ) := by
      intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      dsimp only [z] at heq
      have h1 := (shift_pos_of_gt hax (lt_of_le_of_lt hYlo (hℓ_gt ℓ₁ hℓ₁).1) hx_pos).1
      have h2 := (shift_pos_of_gt hax (lt_of_le_of_lt hYlo (hℓ_gt ℓ₂ hℓ₂).1) hx_pos).1
      have hZ1 : (((ℓ₁ : ℤ) - a).natAbs : ℤ) = (ℓ₁ : ℤ) - a := Int.natAbs_of_nonneg h1.le
      have hZ2 : (((ℓ₂ : ℤ) - a).natAbs : ℤ) = (ℓ₂ : ℤ) - a := Int.natAbs_of_nonneg h2.le
      have hZeq : (ℓ₁ : ℤ) - a = (ℓ₂ : ℤ) - a := by rw [← hZ1, ← hZ2, heq]
      omega
    have himg : (Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).image z ⊆
        Finset.Ioc ⌊Y - (a : ℝ)⌋₊ ⌊(Y - (a : ℝ)) + Δ⌋₊ := by
      intro u hu
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hℓlo, hℓhi⟩ := hℓ_gt ℓ hℓ
      have hcast := (shift_pos_of_gt hax (lt_of_le_of_lt hYlo hℓlo) hx_pos).2.2
      refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
      · have hfl : (⌊Y - (a : ℝ)⌋₊ : ℝ) ≤ Y - (a : ℝ) := Nat.floor_le hYa_nn
        have hlt : (⌊Y - (a : ℝ)⌋₊ : ℝ) < (z ℓ : ℝ) := by dsimp [z]; linarith
        exact_mod_cast hlt
      · refine (Nat.le_floor_iff (by linarith)).mpr ?_
        dsimp [z]
        linarith
    have hshift_le : ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, (FouvryRadziwill.tau (z ℓ)) ^ 2 ≤
        ∑ u ∈ Finset.Ioc ⌊Y - (a : ℝ)⌋₊ ⌊(Y - (a : ℝ)) + Δ⌋₊, ((u.divisors.card : ℝ) ^ 2) := by
      calc
        ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, (FouvryRadziwill.tau (z ℓ)) ^ 2
          = ∑ u ∈ (Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊).image z, (FouvryRadziwill.tau u) ^ 2 :=
            (Finset.sum_image (f := fun u : ℕ => (FouvryRadziwill.tau u) ^ 2) hinj).symm
        _ ≤ ∑ u ∈ Finset.Ioc ⌊Y - (a : ℝ)⌋₊ ⌊(Y - (a : ℝ)) + Δ⌋₊, (FouvryRadziwill.tau u) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => sq_nonneg _
        _ = ∑ u ∈ Finset.Ioc ⌊Y - (a : ℝ)⌋₊ ⌊(Y - (a : ℝ)) + Δ⌋₊, ((u.divisors.card : ℝ) ^ 2) :=
            rfl
    have hcond : ((Y - (a : ℝ)) + Δ) ^ ((1 : ℝ) / 4) ≤ Δ :=
      (Real.rpow_le_rpow (by linarith) (by linarith : (Y - (a : ℝ)) + Δ ≤ 3 * x)
        (by norm_num)).trans hΔlo
    have h1 := hshort_b (Y - (a : ℝ)) Δ hYa_nn hΔ1 hcond
    have hlog_le : Real.log (2 * ((Y - (a : ℝ)) + Δ) + 2) ≤ 2 * Real.log x :=
      (Real.log_le_log (by linarith)
        (by linarith : 2 * ((Y - (a : ℝ)) + Δ) + 2 ≤ 8 * x)).trans hlog8x_le
    have hlog_nn : 0 ≤ Real.log (2 * ((Y - (a : ℝ)) + Δ) + 2) := Real.log_nonneg (by linarith)
    have hpow_le : (Real.log (2 * ((Y - (a : ℝ)) + Δ) + 2)) ^ κ_b ≤ (2 * Real.log x) ^ κ :=
      (pow_le_pow_left₀ hlog_nn hlog_le κ_b).trans (pow_le_pow_right₀ h2logx_ge1 (le_max_right _ _))
    exact hshift_le.trans (h1.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity)))
  have hsqrt_eq : Real.sqrt (C_a * Δ * (2 * Real.log x) ^ κ) *
      Real.sqrt (C_b * Δ * (2 * Real.log x) ^ κ) = C_s * Δ * (Real.log x) ^ κ := by
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (C_a * Δ * (2 * Real.log x) ^ κ) * (C_b * Δ * (2 * Real.log x) ^ κ) =
        (C_a * C_b) * (Δ * (2 * Real.log x) ^ κ) ^ 2 := by ring
    rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_pow]
    dsimp [C_s]
    ring
  calc
    ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
        FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)
      ≤ Real.sqrt (∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊, (FouvryRadziwill.tau ℓ ^ (k + 1)) ^ 2) *
          Real.sqrt (∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
            (FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)) ^ 2) := hcs
    _ ≤ Real.sqrt (C_a * Δ * (2 * Real.log x) ^ κ) *
          Real.sqrt (C_b * Δ * (2 * Real.log x) ^ κ) :=
        mul_le_mul (Real.sqrt_le_sqrt hfac1) (Real.sqrt_le_sqrt hfac2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = C_s * Δ * (Real.log x) ^ κ := hsqrt_eq

/-! ### Box Decomposition -/

private noncomputable def boxNpt (N : ℝ) (K j : ℕ) : ℝ :=
  N + (j : ℝ) * (N / (K : ℝ))

private noncomputable def boxI (N : ℝ) (K j : ℕ) : Finset ℕ :=
  Finset.Ioc ⌊boxNpt N K j⌋₊ ⌊boxNpt N K (j + 1)⌋₊

private noncomputable def boxJ (M N x : ℝ) (K j : ℕ) : Finset ℕ :=
  (FouvryRadziwill.dyadic2 M).filter (fun m : ℕ =>
    x / boxNpt N K j < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x / boxNpt N K (j + 1))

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
    (Finset.range K).biUnion (boxI N K) = FouvryRadziwill.dyadic2 N := by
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

private lemma hyp_sum_decomp_comp {M N x : ℝ} {K : ℕ} (α β : ℕ → ℂ)
    (I J : ℕ → Finset ℕ) (S_bdry : Finset ℕ)
    (hI_disj : (Finset.range K : Set ℕ).PairwiseDisjoint I)
    (hI_union : (Finset.range K).biUnion I = FouvryRadziwill.dyadic2 N)
    (hJ_sub : ∀ j ∈ Finset.range K, J j ⊆ FouvryRadziwill.dyadic2 M)
    (hinner : ∀ j ∈ Finset.range K, ∀ m ∈ J j, ∀ n ∈ I j,
      x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x)
    (hbdry : ∀ j ∈ Finset.range K, ∀ m ∈ FouvryRadziwill.dyadic2 M, ∀ n ∈ I j,
      x < ((m * n : ℕ) : ℝ) → ((m * n : ℕ) : ℝ) ≤ 2 * x → m ∉ J j → m * n ∈ S_bdry)
    (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
        α m * β n) =
    (∑ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0)) +
    (∑ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0) ∧
    ‖∑ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0‖ ≤
    ∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ FouvryRadziwill.dyadic2 N,
        if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := by
  have hI_sub : ∀ j ∈ Finset.range K, I j ⊆ FouvryRadziwill.dyadic2 N := by
    intro j hj
    rw [← hI_union]
    exact Finset.subset_biUnion_of_mem I hj
  have hmain_eq : ∀ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0) =
      ∑ m ∈ J j,
        ∑ n ∈ I j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
          then α m * β n else 0 := by
    intro j hj
    have h1 : ∀ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n),
          (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0) =
        if m ∈ J j then ∑ n ∈ I j, if P m n then α m * β n else 0 else 0 := by
      intro m _
      by_cases hm : m ∈ J j
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_filter]
        have hstep1 : ∑ n ∈ FouvryRadziwill.dyadic2 N,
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
  have hsplit : (∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n =>
        x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
        α m * β n) =
      (∑ j ∈ Finset.range K,
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n => P m n),
            (if m ∈ J j then α m else 0) * (if n ∈ I j then β n else 0)) +
      (∑ j ∈ Finset.range K,
        ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
          ∑ n ∈ I j,
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
            then α m * β n else 0) := by
    calc
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n),
            α m * β n
        = ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ n ∈ (Finset.range K).biUnion I,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then α m * β n else 0 := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_filter, ← hI_union]
      _ = ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ j ∈ Finset.range K,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0 :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_biUnion hI_disj
      _ = ∑ j ∈ Finset.range K,
            ∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0 := Finset.sum_comm
      _ = ∑ j ∈ Finset.range K,
            ((∑ m ∈ J j,
                ∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0) +
              (∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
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
            ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0) := Finset.sum_add_distrib
      _ = _ := by
          congr 1
          exact Finset.sum_congr rfl fun j hj => (hmain_eq j hj).symm
  refine ⟨hsplit, ?_⟩
  calc
    ‖∑ j ∈ Finset.range K,
        ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
          ∑ n ∈ I j,
            if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
            then α m * β n else 0‖
      ≤ ∑ j ∈ Finset.range K,
          ‖∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
            ∑ n ∈ I j,
              if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
              then α m * β n else 0‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
            ∑ n ∈ I j,
              if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := by
        refine Finset.sum_le_sum fun j hj => ?_
        calc
          ‖∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
              ∑ n ∈ I j,
                if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                then α m * β n else 0‖
            ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
                ‖∑ n ∈ I j,
                  if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0‖ := norm_sum_le _ _
          _ ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
                ∑ n ∈ I j,
                  ‖if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ P m n
                  then α m * β n else 0‖ :=
              Finset.sum_le_sum fun m _ => norm_sum_le _ _
          _ ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M \ J j,
                ∑ n ∈ I j,
                  if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := by
              refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
              have hmD : m ∈ FouvryRadziwill.dyadic2 M := (Finset.mem_sdiff.mp hm).1
              have hmnotJ : m ∉ J j := (Finset.mem_sdiff.mp hm).2
              split_ifs with h1 h2 h2
              · simp
              · exact absurd ⟨hbdry j hj m hmD n hn h1.1 h1.2.1 hmnotJ, h1.2.2⟩ h2
              · rw [norm_zero]; positivity
              · rw [norm_zero]
    _ ≤ ∑ j ∈ Finset.range K,
          ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ n ∈ I j,
              if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := by
        refine Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ j ∈ Finset.range K,
            ∑ n ∈ I j,
              if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := Finset.sum_comm
    _ = ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            if m * n ∈ S_bdry ∧ P m n then ‖α m‖ * ‖β n‖ else 0 := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_biUnion hI_disj, hI_union]

/-! ### Large-x Bound -/

private lemma deltaCompHyp_le_large (k κ : ℕ) {A B C_u C_phi C_s M N x Q : ℝ} {a : ℤ}
    {α β : ℕ → ℂ}
    (hA : 0 < A) (hB_def : B = A + (κ : ℝ) + 2)
    (hC_u : 0 < C_u) (hC_phi : 0 < C_phi) (hC_s : 0 < C_s)
    (hUnres_inst : ∀ (α' β' : ℕ → ℂ),
      (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α' m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
      IsAdmissibleBeta N β' →
      deltaComp α' β' M N Q a ≤ C_u * x / ((Real.log x) ^ (A + B)))
    (hphi_bound : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) ≤ C_phi)
    (hshort_bound : ∀ (Y Δ : ℝ), x / 2 ≤ Y → Y + Δ ≤ 2 * x → (3 * x) ^ ((1 : ℝ) / 4) ≤ Δ →
      ∑ ℓ ∈ Finset.Ioc ⌊Y⌋₊ ⌊Y + Δ⌋₊,
        FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) ≤
        C_s * Δ * (Real.log x) ^ κ)
    (h2N : 2 ≤ N) (hNM : N ≤ M) (hNx : N ≤ x) (hax : (a.natAbs : ℝ) ≤ x / 12)
    (hx12 : 12 ≤ x) (hlog2 : 2 ≤ Real.log x)
    (hlogB_le_sqrt : 2 * (Real.log x) ^ B ≤ x ^ ((1 : ℝ) / 2))
    (hα : ∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k))
    (hβ : IsAdmissibleBeta N β) :
    deltaCompHyp α β M N x Q a ≤
      (2 * C_u + 6 * (1 + C_phi) * C_s) * x / ((Real.log x) ^ A) := by
  have hx_pos : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by linarith
  have hlogx_pos : 0 < Real.log x := by linarith
  have hB_ge1 : 1 ≤ B := by
    rw [hB_def]
    have hκ_nn : (0 : ℝ) ≤ (κ : ℝ) := Nat.cast_nonneg κ
    linarith
  have hB_nn : 0 ≤ B := by linarith
  set K : ℕ := ⌈(Real.log x) ^ B⌉₊
  have hlogB_ge2 : 2 ≤ (Real.log x) ^ B := by
    calc
      (2 : ℝ) ≤ Real.log x := hlog2
      _ = (Real.log x) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Real.log x) ^ B := Real.rpow_le_rpow_of_exponent_le hlog1 hB_ge1
  have hK_ge_logB : (Real.log x) ^ B ≤ (K : ℝ) := Nat.le_ceil _
  have hK_le_add1 : (K : ℝ) ≤ (Real.log x) ^ B + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hK2 : 2 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := hlogB_ge2.trans hK_ge_logB
    exact_mod_cast this
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK2R : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hK_le_2logB : (K : ℝ) ≤ 2 * (Real.log x) ^ B := by linarith only [hK_le_add1, hlogB_ge2]
  have hK_le_sqrt : (K : ℝ) ≤ x ^ ((1 : ℝ) / 2) := hK_le_2logB.trans hlogB_le_sqrt
  have h3x_le_xK : (3 * x) ^ ((1 : ℝ) / 4) ≤ x / (K : ℝ) := by
    have h1 : (3 * x) ^ ((1 : ℝ) / 4) ≤ x ^ ((1 : ℝ) / 2) := by
      have harg : 3 * x ≤ x ^ 2 := by nlinarith
      have hr := Real.rpow_le_rpow (by positivity) harg (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx_pos.le] at hr
      have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 / 2 := by norm_num
      rwa [hexp] at hr
    have h2 : x ^ ((1 : ℝ) / 2) ≤ x / (K : ℝ) := by
      rw [le_div_iff₀ hKpos]
      calc
        x ^ ((1 : ℝ) / 2) * (K : ℝ)
          ≤ x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
    exact h1.trans h2
  have hNpos : 0 < N := by linarith only [h2N]
  have hM1 : 1 ≤ M := by linarith only [h2N, hNM]
  have hN1 : 1 ≤ N := by linarith only [h2N]
  have hNpt_pos : ∀ j : ℕ, 0 < boxNpt N K j := fun j => lt_of_lt_of_le hNpos (boxNpt_ge hNpos.le j)
  have hI_disj : (Finset.range K : Set ℕ).PairwiseDisjoint (boxI N K) := boxI_disjoint hNpos.le
  have hI_union : (Finset.range K).biUnion (boxI N K) = FouvryRadziwill.dyadic2 N :=
    boxI_biUnion hNpos.le hK1
  have hJ_sub : ∀ j ∈ Finset.range K, boxJ M N x K j ⊆ FouvryRadziwill.dyadic2 M :=
    fun _ _ => Finset.filter_subset _ _
  have hI_bounds : ∀ j : ℕ, ∀ n ∈ boxI N K j,
      boxNpt N K j < (n : ℝ) ∧ (n : ℝ) ≤ boxNpt N K (j + 1) := by
    intro j n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
    have hlo1 : (⌊boxNpt N K j⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlo
    have hlo2 : boxNpt N K j < (⌊boxNpt N K j⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (boxNpt N K j)
    have hhi1 : (n : ℝ) ≤ (⌊boxNpt N K (j + 1)⌋₊ : ℝ) := by exact_mod_cast hhi
    have hhi2 : (⌊boxNpt N K (j + 1)⌋₊ : ℝ) ≤ boxNpt N K (j + 1) :=
      Nat.floor_le (hNpt_pos (j + 1)).le
    exact ⟨by linarith only [hlo1, hlo2], hhi1.trans hhi2⟩
  set I₁ : Finset ℕ := Finset.Ioc ⌊x⌋₊ ⌊x + x / (K : ℝ)⌋₊
  set I₂ : Finset ℕ := Finset.Ioc ⌊2 * x - 2 * x / (K : ℝ)⌋₊ ⌊2 * x⌋₊
  set S_bdry : Finset ℕ := I₁ ∪ I₂
  have h2xK_le_x : 2 * x / (K : ℝ) ≤ x := by
    rw [div_le_iff₀ hKpos]
    nlinarith
  have hxK_le_x : x / (K : ℝ) ≤ x := div_le_self hx_pos.le (by linarith)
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
  have hbdry : ∀ j ∈ Finset.range K, ∀ m ∈ FouvryRadziwill.dyadic2 M, ∀ n ∈ boxI N K j,
      x < ((m * n : ℕ) : ℝ) → ((m * n : ℕ) : ℝ) ≤ 2 * x →
      m ∉ boxJ M N x K j → m * n ∈ S_bdry := by
    intro j _ m hmD n hn hlo hhi hmnotJ
    push_cast at hlo hhi
    obtain ⟨hnlo, hnhi⟩ := hI_bounds j n hn
    have hNj_pos : 0 < boxNpt N K j := hNpt_pos j
    have hNj1_pos : 0 < boxNpt N K (j + 1) := hNpt_pos (j + 1)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := FouvryRadziwill.dyadic2_pos hM1 hmD
      exact_mod_cast this
    have hnot : ¬ (x / boxNpt N K j < (m : ℝ) ∧ (m : ℝ) ≤ 2 * x / boxNpt N K (j + 1)) := by
      intro h
      exact hmnotJ (Finset.mem_filter.mpr ⟨hmD, h⟩)
    rw [not_and_or, not_lt, not_le] at hnot
    rcases hnot with hle | hgt
    · refine Finset.mem_union_left _ (Finset.mem_Ioc.mpr ⟨?_, ?_⟩)
      · have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
        have hlt : (⌊x⌋₊ : ℝ) < ((m * n : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast hlt
      · refine (Nat.le_floor_iff (by positivity)).mpr ?_
        push_cast
        have h1 : (m : ℝ) * (n : ℝ) ≤ (x / boxNpt N K j) * boxNpt N K (j + 1) :=
          mul_le_mul hle hnhi (by positivity) (by positivity)
        have h2 : (x / boxNpt N K j) * boxNpt N K (j + 1) =
            x + x * (N / (K : ℝ)) / boxNpt N K j := by
          have hstep : boxNpt N K (j + 1) = boxNpt N K j + N / (K : ℝ) := by
            have := boxNpt_step N K j; linarith
          rw [hstep]
          field_simp [hNj_pos.ne']
        have h3 : x * (N / (K : ℝ)) / boxNpt N K j ≤ x * (N / (K : ℝ)) / N :=
          div_le_div_of_nonneg_left (by positivity) hNpos (boxNpt_ge hNpos.le j)
        have h4 : x * (N / (K : ℝ)) / N = x / (K : ℝ) := by
          field_simp [hNpos.ne', hKpos.ne']
        linarith only [h1, h2, h3, h4]
    · refine Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨?_, ?_⟩)
      · have h1a : (2 * x / boxNpt N K (j + 1)) * boxNpt N K j < (m : ℝ) * boxNpt N K j :=
          mul_lt_mul_of_pos_right hgt hNj_pos
        have h1b : (m : ℝ) * boxNpt N K j < (m : ℝ) * (n : ℝ) :=
          mul_lt_mul_of_pos_left hnlo hm_pos
        have h2 : (2 * x / boxNpt N K (j + 1)) * boxNpt N K j =
            2 * x - 2 * x * (N / (K : ℝ)) / boxNpt N K (j + 1) := by
          have hstep : boxNpt N K j = boxNpt N K (j + 1) - N / (K : ℝ) := by
            have := boxNpt_step N K j; linarith
          rw [hstep]
          field_simp [hNj1_pos.ne']
        have h3 : 2 * x * (N / (K : ℝ)) / boxNpt N K (j + 1) ≤ 2 * x * (N / (K : ℝ)) / N :=
          div_le_div_of_nonneg_left (by positivity) hNpos (boxNpt_ge hNpos.le (j + 1))
        have h4 : 2 * x * (N / (K : ℝ)) / N = 2 * x / (K : ℝ) := by
          field_simp [hNpos.ne', hKpos.ne']
        have hfl : (⌊2 * x - 2 * x / (K : ℝ)⌋₊ : ℝ) ≤ 2 * x - 2 * x / (K : ℝ) :=
          Nat.floor_le (by linarith)
        have hlt : (⌊2 * x - 2 * x / (K : ℝ)⌋₊ : ℝ) < ((m * n : ℕ) : ℝ) := by
          push_cast; linarith only [h1a, h1b, h2, h3, h4, hfl]
        exact_mod_cast hlt
      · refine (Nat.le_floor_iff (by positivity)).mpr ?_
        push_cast
        exact hhi
  have hS_bdry_gt : ∀ ℓ ∈ S_bdry, x / 2 < (ℓ : ℝ) ∧ 1 ≤ ℓ := by
    intro ℓ hℓ
    rcases Finset.mem_union.mp hℓ with h1 | h2
    · have hlo : ⌊x⌋₊ < ℓ := (Finset.mem_Ioc.mp h1).1
      have hloR : (⌊x⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hlo
      have hxlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      exact ⟨by linarith, by omega⟩
    · have hlo : ⌊2 * x - 2 * x / (K : ℝ)⌋₊ < ℓ := (Finset.mem_Ioc.mp h2).1
      have hloR : (⌊2 * x - 2 * x / (K : ℝ)⌋₊ : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hlo
      have hxlt : 2 * x - 2 * x / (K : ℝ) < (⌊2 * x - 2 * x / (K : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      exact ⟨by linarith, by omega⟩
  have hβ_norm : ∀ n : ℕ, ‖β n‖ ≤ 2 * Real.log x :=
    isAdmissibleBeta_norm_le h2N hNx hx12 hβ
  set αj : ℕ → ℕ → ℂ := fun j m => if m ∈ boxJ M N x K j then α m else 0
  set βj : ℕ → ℕ → ℂ := fun j n => if n ∈ boxI N K j then β n else 0
  set B_sum : ℝ := ∑ ℓ ∈ S_bdry,
    FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)
  have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (FouvryRadziwill.tau_nonneg _)
  have hcop_le : ∑ m ∈ FouvryRadziwill.dyadic2 M,
      ∑ n ∈ FouvryRadziwill.dyadic2 N,
        (if m * n ∈ S_bdry then ‖α m‖ * ‖β n‖ else 0) ≤
      (2 * Real.log x) * B_sum := by
    have hstep1 : ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          (if m * n ∈ S_bdry then ‖α m‖ * ‖β n‖ else 0) ≤
        (2 * Real.log x) * ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n ∈ S_bdry then FouvryRadziwill.tau m ^ k * 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs
      · have hmul := mul_le_mul (hα m hm) (hβ_norm n) (norm_nonneg _)
          (pow_nonneg (FouvryRadziwill.tau_nonneg m) k)
        unfold FouvryRadziwill.tau
        linarith only [hmul]
      · simp
    have hstep2 := sum_dyadic_prod_mem_le k hM1 hN1 S_bdry
      (fun ℓ hℓ => (hS_bdry_gt ℓ hℓ).2) (fun _ => (1 : ℝ)) (fun _ => by norm_num)
    have hstep3 : ∑ ℓ ∈ S_bdry, FouvryRadziwill.tau ℓ ^ (k + 1) * 1 ≤ B_sum := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have htau1 : 1 ≤ FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) :=
        FouvryRadziwill.tau_pos
          (shift_pos_of_gt hax (hS_bdry_gt ℓ hℓ).1 hx_pos).2.1
      exact mul_le_mul_of_nonneg_left htau1 (pow_nonneg (FouvryRadziwill.tau_nonneg ℓ) _)
    exact hstep1.trans (mul_le_mul_of_nonneg_left (hstep2.trans hstep3) (by positivity))
  have hper_q : ∀ q ∈ compSet Q a,
      ‖errCompHyp α β M N x q a‖ ≤
        (∑ j ∈ Finset.range K, ‖errCompUnres (αj j) (βj j) M N q a‖) +
        (∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) +
        (1 / (Nat.totient q : ℝ)) * ((2 * Real.log x) * B_sum) := by
    intro q _
    have hD1 := hyp_sum_decomp_comp α β (boxI N K) (boxJ M N x K) S_bdry
      hI_disj hI_union hJ_sub hinner hbdry
      (fun m n => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
    have hD2 := hyp_sum_decomp_comp α β (boxI N K) (boxJ M N x K) S_bdry
      hI_disj hI_union hJ_sub hinner hbdry
      (fun m n => Nat.Coprime (m * n) q)
    set c : ℂ := (((1 / (Nat.totient q : ℝ)) : ℝ) : ℂ)
    set R1 : ℂ := ∑ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M \ boxJ M N x K j,
        ∑ n ∈ boxI N K j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
              ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
          then α m * β n else 0
    set R2 : ℂ := ∑ j ∈ Finset.range K,
      ∑ m ∈ FouvryRadziwill.dyadic2 M \ boxJ M N x K j,
        ∑ n ∈ boxI N K j,
          if x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧ Nat.Coprime (m * n) q
          then α m * β n else 0
    have herr_eq : errCompHyp α β M N x q a =
        (∑ j ∈ Finset.range K, errCompUnres (αj j) (βj j) M N q a) + (R1 - c * R2) := by
      unfold errCompHyp
      change (∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))), α m * β n) -
        c * (∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter (fun n : ℕ =>
            x < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ 2 * x ∧
            Nat.Coprime (m * n) q), α m * β n) = _
      rw [hD1.1, hD2.1]
      have hunres_sum : ∑ j ∈ Finset.range K, errCompUnres (αj j) (βj j) M N q a =
          (∑ j ∈ Finset.range K,
            ∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter
                (fun n : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a)),
                αj j m * βj j n) -
          c * (∑ j ∈ Finset.range K,
            ∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ (FouvryRadziwill.dyadic2 N).filter
                (fun n : ℕ => Nat.Coprime (m * n) q),
                αj j m * βj j n) := by
        unfold errCompUnres
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      rw [hunres_sum]
      ring
    have hnorm_c : ‖c‖ = 1 / (Nat.totient q : ℝ) := by
      dsimp [c]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hR1_le : ‖R1‖ ≤ ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
          then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0 := by
      refine hD1.2.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n _ => ?_)
      split_ifs
      · exact mul_le_mul (hα m hm) (hβ_norm n) (norm_nonneg _)
          (pow_nonneg (FouvryRadziwill.tau_nonneg m) k)
      · exact le_rfl
    have hR2_le : ‖R2‖ ≤ (2 * Real.log x) * B_sum := by
      have hdrop : ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n ∈ S_bdry ∧ Nat.Coprime (m * n) q then ‖α m‖ * ‖β n‖ else 0) ≤
          ∑ m ∈ FouvryRadziwill.dyadic2 M,
            ∑ n ∈ FouvryRadziwill.dyadic2 N,
              (if m * n ∈ S_bdry then ‖α m‖ * ‖β n‖ else 0) := by
        refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
        split_ifs <;> try positivity
        · exact le_rfl
        · tauto
      exact (hD2.2.trans hdrop).trans hcop_le
    have htri1 : ‖errCompHyp α β M N x q a‖ ≤
        ‖∑ j ∈ Finset.range K, errCompUnres (αj j) (βj j) M N q a‖ + ‖R1 - c * R2‖ := by
      rw [herr_eq]
      exact norm_add_le _ _
    have htri2 : ‖R1 - c * R2‖ ≤ ‖R1‖ + (1 / (Nat.totient q : ℝ)) * ‖R2‖ := by
      calc
        ‖R1 - c * R2‖ ≤ ‖R1‖ + ‖c * R2‖ := norm_sub_le _ _
        _ = ‖R1‖ + (1 / (Nat.totient q : ℝ)) * ‖R2‖ := by rw [norm_mul, hnorm_c]
    have htri3 : ‖∑ j ∈ Finset.range K, errCompUnres (αj j) (βj j) M N q a‖ ≤
        ∑ j ∈ Finset.range K, ‖errCompUnres (αj j) (βj j) M N q a‖ := norm_sum_le _ _
    have hR2_scaled : (1 / (Nat.totient q : ℝ)) * ‖R2‖ ≤
        (1 / (Nat.totient q : ℝ)) * ((2 * Real.log x) * B_sum) :=
      mul_le_mul_of_nonneg_left hR2_le (by positivity)
    linarith only [htri1, htri2, htri3, hR1_le, hR2_scaled]
  have hmain_sum : ∑ q ∈ compSet Q a, ∑ j ∈ Finset.range K,
      ‖errCompUnres (αj j) (βj j) M N q a‖ ≤
      2 * C_u * x / ((Real.log x) ^ A) := by
    rw [Finset.sum_comm]
    have hper_j : ∀ j ∈ Finset.range K,
        deltaComp (αj j) (βj j) M N Q a ≤ C_u * x / ((Real.log x) ^ (A + B)) := by
      intro j _
      refine hUnres_inst (αj j) (βj j) (fun m hm => ?_) ?_
      · dsimp [αj]
        split_ifs
        · exact hα m hm
        · rw [norm_zero]; exact pow_nonneg (Nat.cast_nonneg _) k
      · exact isAdmissibleBeta_restrict hβ ⌊boxNpt N K j⌋₊ ⌊boxNpt N K (j + 1)⌋₊
    have hrpow_add : (Real.log x) ^ (A + B) = (Real.log x) ^ A * (Real.log x) ^ B :=
      Real.rpow_add hlogx_pos A B
    have hpowA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    have hpowB_pos : 0 < (Real.log x) ^ B := Real.rpow_pos_of_pos hlogx_pos B
    calc
      ∑ j ∈ Finset.range K, ∑ q ∈ compSet Q a, ‖errCompUnres (αj j) (βj j) M N q a‖
        = ∑ j ∈ Finset.range K, deltaComp (αj j) (βj j) M N Q a := rfl
      _ ≤ ∑ _j ∈ Finset.range K, (C_u * x / ((Real.log x) ^ (A + B))) :=
          Finset.sum_le_sum hper_j
      _ = (K : ℝ) * (C_u * x / ((Real.log x) ^ (A + B))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (2 * (Real.log x) ^ B) * (C_u * x / ((Real.log x) ^ (A + B))) :=
          mul_le_mul_of_nonneg_right hK_le_2logB (by positivity)
      _ = 2 * C_u * x / ((Real.log x) ^ A) := by
          rw [hrpow_add]
          field_simp [hpowA_pos.ne', hpowB_pos.ne']
  have hterm2_sum : ∑ q ∈ compSet Q a,
      ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          (if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
          then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) ≤
      (2 * Real.log x) * B_sum := by
    have hswap : ∑ q ∈ compSet Q a,
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) =
        (2 * Real.log x) * ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            if m * n ∈ S_bdry then
              FouvryRadziwill.tau m ^ k *
                (((compSet Q a).filter
                  (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ)
            else 0 := by
      rw [Finset.sum_comm]
      have h1 : ∀ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ q ∈ compSet Q a,
            ∑ n ∈ FouvryRadziwill.dyadic2 N,
              (if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
              then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) =
          (2 * Real.log x) * ∑ n ∈ FouvryRadziwill.dyadic2 N,
            if m * n ∈ S_bdry then
              FouvryRadziwill.tau m ^ k *
                (((compSet Q a).filter
                  (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ)
            else 0 := by
        intro m _
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hmn : m * n ∈ S_bdry
        · simp only [hmn, true_and, ↓reduceIte]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          ring
        · simp only [hmn, false_and, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    rw [hswap]
    have hle_tau : ∑ m ∈ FouvryRadziwill.dyadic2 M,
        ∑ n ∈ FouvryRadziwill.dyadic2 N,
          (if m * n ∈ S_bdry then
            FouvryRadziwill.tau m ^ k *
              (((compSet Q a).filter
                (fun q : ℕ => (q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))).card : ℝ)
          else 0) ≤
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            (if m * n ∈ S_bdry then
              FouvryRadziwill.tau m ^ k *
                FouvryRadziwill.tau (((m * n : ℕ) : ℤ) - a).natAbs
            else 0) := by
      refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun n _ => ?_
      split_ifs with hmn
      · exact mul_le_mul_of_nonneg_left
          (card_compSet_dvd_le_tau hx_pos hax (hS_bdry_gt (m * n) hmn).1)
          (pow_nonneg (FouvryRadziwill.tau_nonneg m) k)
      · exact le_rfl
    have hgroup := sum_dyadic_prod_mem_le k hM1 hN1 S_bdry
      (fun ℓ hℓ => (hS_bdry_gt ℓ hℓ).2)
      (fun ℓ => FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs))
      (fun ℓ => FouvryRadziwill.tau_nonneg _)
    exact mul_le_mul_of_nonneg_left (hle_tau.trans hgroup) (by positivity)
  have hterm3_sum : ∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) * ((2 * Real.log x) * B_sum) ≤
      C_phi * ((2 * Real.log x) * B_sum) := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hphi_bound (by positivity)
  have hB_sum_le : B_sum ≤ 3 * C_s * (x / (K : ℝ)) * (Real.log x) ^ κ := by
    have hsplit : B_sum ≤
        (∑ ℓ ∈ I₁, FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)) +
        (∑ ℓ ∈ I₂, FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs)) := by
      have hun := Finset.sum_union_inter (s₁ := I₁) (s₂ := I₂)
        (f := fun ℓ => FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs))
      have hnn : 0 ≤ ∑ ℓ ∈ I₁ ∩ I₂,
          FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) :=
        Finset.sum_nonneg fun _ _ =>
          mul_nonneg (pow_nonneg (FouvryRadziwill.tau_nonneg _) _) (FouvryRadziwill.tau_nonneg _)
      dsimp [B_sum, S_bdry]
      linarith only [hun, hnn]
    have hI₁_le : ∑ ℓ ∈ I₁,
        FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) ≤
        C_s * (x / (K : ℝ)) * (Real.log x) ^ κ :=
      hshort_bound x (x / (K : ℝ)) (by linarith) (by linarith) h3x_le_xK
    have hI₂_le : ∑ ℓ ∈ I₂,
        FouvryRadziwill.tau ℓ ^ (k + 1) * FouvryRadziwill.tau (((ℓ : ℤ) - a).natAbs) ≤
        C_s * (2 * x / (K : ℝ)) * (Real.log x) ^ κ := by
      have h2eq : (2 * x - 2 * x / (K : ℝ)) + 2 * x / (K : ℝ) = 2 * x := by ring
      have h2xK : x / (K : ℝ) ≤ 2 * x / (K : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hKpos.le
      have h := hshort_bound (2 * x - 2 * x / (K : ℝ)) (2 * x / (K : ℝ))
        (by linarith) (by linarith) (h3x_le_xK.trans h2xK)
      rwa [h2eq] at h
    have hcomb : C_s * (x / (K : ℝ)) * (Real.log x) ^ κ +
        C_s * (2 * x / (K : ℝ)) * (Real.log x) ^ κ =
        3 * C_s * (x / (K : ℝ)) * (Real.log x) ^ κ := by ring
    linarith only [hsplit, hI₁_le, hI₂_le, hcomb]
  have hlog_kill : (Real.log x) ^ (κ + 1) / (K : ℝ) ≤ 1 / ((Real.log x) ^ A) := by
    have hpowA_pos : 0 < (Real.log x) ^ A := Real.rpow_pos_of_pos hlogx_pos A
    rw [div_le_div_iff₀ hKpos hpowA_pos, one_mul]
    calc
      (Real.log x) ^ (κ + 1) * (Real.log x) ^ A
        = (Real.log x) ^ (((κ + 1 : ℕ) : ℝ)) * (Real.log x) ^ A := by rw [Real.rpow_natCast]
      _ = (Real.log x) ^ ((((κ + 1 : ℕ) : ℝ)) + A) := (Real.rpow_add hlogx_pos _ _).symm
      _ ≤ (Real.log x) ^ B := by
          refine Real.rpow_le_rpow_of_exponent_le hlog1 ?_
          rw [hB_def]
          push_cast
          linarith only
      _ ≤ (K : ℝ) := hK_ge_logB
  have hbdry_total : (2 * Real.log x) * B_sum + C_phi * ((2 * Real.log x) * B_sum) ≤
      6 * (1 + C_phi) * C_s * x / ((Real.log x) ^ A) := by
    have hfac : (2 * Real.log x) * B_sum + C_phi * ((2 * Real.log x) * B_sum) =
        (1 + C_phi) * (2 * Real.log x) * B_sum := by ring
    have hstep1 : (1 + C_phi) * (2 * Real.log x) * B_sum ≤
        (1 + C_phi) * (2 * Real.log x) * (3 * C_s * (x / (K : ℝ)) * (Real.log x) ^ κ) :=
      mul_le_mul_of_nonneg_left hB_sum_le (by positivity)
    have hrew : (1 + C_phi) * (2 * Real.log x) * (3 * C_s * (x / (K : ℝ)) * (Real.log x) ^ κ) =
        (6 * (1 + C_phi) * C_s * x) * ((Real.log x) ^ (κ + 1) / (K : ℝ)) := by
      rw [pow_succ]
      ring
    have hstep2 : (6 * (1 + C_phi) * C_s * x) * ((Real.log x) ^ (κ + 1) / (K : ℝ)) ≤
        (6 * (1 + C_phi) * C_s * x) * (1 / ((Real.log x) ^ A)) :=
      mul_le_mul_of_nonneg_left hlog_kill (by positivity)
    have hrew2 : (6 * (1 + C_phi) * C_s * x) * (1 / ((Real.log x) ^ A)) =
        6 * (1 + C_phi) * C_s * x / ((Real.log x) ^ A) := by ring
    linarith only [hfac, hstep1, hrew, hstep2, hrew2]
  have hsum_all : deltaCompHyp α β M N x Q a ≤
      (∑ q ∈ compSet Q a, ∑ j ∈ Finset.range K, ‖errCompUnres (αj j) (βj j) M N q a‖) +
      (∑ q ∈ compSet Q a,
        ∑ m ∈ FouvryRadziwill.dyadic2 M,
          ∑ n ∈ FouvryRadziwill.dyadic2 N,
            if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
            then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) +
      (∑ q ∈ compSet Q a, (1 / (Nat.totient q : ℝ)) * ((2 * Real.log x) * B_sum)) := by
    unfold deltaCompHyp
    calc
      ∑ q ∈ compSet Q a, ‖errCompHyp α β M N x q a‖
        ≤ ∑ q ∈ compSet Q a,
            ((∑ j ∈ Finset.range K, ‖errCompUnres (αj j) (βj j) M N q a‖) +
            (∑ m ∈ FouvryRadziwill.dyadic2 M,
              ∑ n ∈ FouvryRadziwill.dyadic2 N,
                if m * n ∈ S_bdry ∧ ((q : ℤ) ∣ (((m * n : ℕ) : ℤ) - a))
                then FouvryRadziwill.tau m ^ k * (2 * Real.log x) else 0) +
            (1 / (Nat.totient q : ℝ)) * ((2 * Real.log x) * B_sum)) :=
          Finset.sum_le_sum hper_q
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hrhs : 2 * C_u * x / ((Real.log x) ^ A) +
      6 * (1 + C_phi) * C_s * x / ((Real.log x) ^ A) =
      (2 * C_u + 6 * (1 + C_phi) * C_s) * x / ((Real.log x) ^ A) := by ring
  linarith only [hsum_all, hmain_sum, hterm2_sum, hterm3_sum, hbdry_total, hrhs]

/-! ### Main Theorems -/

theorem deltaCompHyp_of_unres_admissible (hUnres : CompUnresBoundProp) :
    ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
      ∃ C_cm : ℝ, 0 < C_cm ∧
        ∀ (M N x Q : ℝ) (a : ℤ) (α β : ℕ → ℂ),
          CompRegime M N x Q ε →
          1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
          (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
          IsAdmissibleBeta N β →
          deltaCompHyp α β M N x Q a ≤ C_cm * x / ((Real.log x) ^ A) := by
  intro k ε A hk hε hε10 hA
  obtain ⟨C_phi, hC_phi, hphi_bound⟩ := sum_inv_totient_compSet_le
  obtain ⟨C_s, κ, hC_s, hshort_bound⟩ := sum_tau_mul_shifted_Ioc_short k
  set B : ℝ := A + (κ : ℝ) + 2
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hAB_pos : 0 < A + B := by dsimp [B]; positivity
  obtain ⟨X₀, hX₀12, hX₀_sqrt⟩ := exists_X0_log_le_sqrt hB_nn
  obtain ⟨C_u, hC_u, hUnres_bound⟩ := hUnres k ε (A + B) hk hε hε10 hAB_pos
  have hlogX₀_pos : 0 < Real.log X₀ := by linarith [log_ge_two_of_ge_twelve hX₀12]
  set C_small : ℝ := 2 * (2 * X₀) ^ (k + 4) * (Real.log X₀) ^ A / 12
  set C_large : ℝ := 2 * C_u + 6 * (1 + C_phi) * C_s
  have hC_small_pos : 0 < C_small := by dsimp [C_small]; positivity
  have hC_large_pos : 0 < C_large := by dsimp [C_large]; positivity
  refine ⟨max C_small C_large, lt_of_lt_of_le hC_small_pos (le_max_left _ _), ?_⟩
  intro M N x Q a α β hreg ha1 hax hα hβ
  have ⟨h2N, hNM, _, _, h1Q, _⟩ := hreg
  obtain ⟨hx12, hlog2, hMx, hNx, hQx⟩ := regime_bounds hε hreg ha1 hax
  have hlogx_pos : 0 < Real.log x := by linarith
  by_cases hxX₀ : x ≤ X₀
  · have hsmall := deltaCompHyp_le_small k a h2N hNM h1Q hMx hQx hx12 hxX₀ hα hβ
    have hlog_le : Real.log x ≤ Real.log X₀ := Real.log_le_log (by linarith) hxX₀
    have hpow_le : (Real.log x) ^ A ≤ (Real.log X₀) ^ A :=
      Real.rpow_le_rpow hlogx_pos.le hlog_le hA.le
    have hfrac : 12 / (Real.log X₀) ^ A ≤ x / (Real.log x) ^ A :=
      div_le_div₀ (by linarith) hx12 (Real.rpow_pos_of_pos hlogx_pos A) hpow_le
    have hstep : 2 * (2 * X₀) ^ (k + 4) ≤ C_small * x / (Real.log x) ^ A := by
      have heq : 2 * (2 * X₀) ^ (k + 4) = C_small * (12 / (Real.log X₀) ^ A) := by
        dsimp [C_small]
        have hpowX₀_ne : (Real.log X₀) ^ A ≠ 0 := (Real.rpow_pos_of_pos hlogX₀_pos A).ne'
        field_simp [hpowX₀_ne]
      rw [heq, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hfrac hC_small_pos.le
    have hmax : C_small * x / (Real.log x) ^ A ≤
        max C_small C_large * x / (Real.log x) ^ A := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hlogx_pos A).le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    exact hsmall.trans (hstep.trans hmax)
  · push Not at hxX₀
    have hlarge := deltaCompHyp_le_large k κ hA rfl hC_u hC_phi hC_s
      (fun α' β' hα' hβ' => hUnres_bound M N x Q a α' β' hreg ha1 hax hα' hβ')
      (hphi_bound Q a h1Q)
      (fun Y Δ hY hYΔ hΔ => hshort_bound x Y Δ a hx12 hax hY hYΔ hΔ)
      h2N hNM hNx hax hx12 hlog2 (hX₀_sqrt x hxX₀.le) hα hβ
    have hmax : C_large * x / (Real.log x) ^ A ≤
        max C_small C_large * x / (Real.log x) ^ A := by
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos hlogx_pos A).le
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
    exact hlarge.trans hmax

theorem deltaCompHyp_of_unres (hUnres : CompUnresBoundProp) :
    ∀ (k : ℕ) (ε A : ℝ), 1 ≤ k → 0 < ε → ε < (1 : ℝ) / 10 → 0 < A →
      ∃ C_cm : ℝ, 0 < C_cm ∧
        ∀ (M N x Q : ℝ) (a : ℤ) (α : ℕ → ℂ),
          2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
          1 ≤ Q → 1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
          ((Real.exp ((Real.log x) ^ ε) ≤ N ∧
              N ≤ (Q ^ (-((11 : ℝ) / 12))) * (x ^ (((17 : ℝ) / 36) - ε))) ∨
           (Real.exp ((Real.log x) ^ ε) ≤ N ∧
              N ≤ (x ^ (((7 : ℝ) / 90) - ε)) ∧
              Q ≤ (x ^ (((53 : ℝ) / 105) - ε)))) →
          (∀ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖α m‖ ≤ ((m.divisors.card : ℝ) ^ k)) →
          deltaCompHyp α (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) M N x Q a ≤
            C_cm * x / ((Real.log x) ^ A) ∧
          deltaCompHyp α (fun _ => (1 : ℂ)) M N x Q a ≤
            C_cm * x / ((Real.log x) ^ A) := by
  intro k ε A hk hε hε10 hA
  obtain ⟨C_cm, hC_cm, hbound⟩ := deltaCompHyp_of_unres_admissible hUnres k ε A hk hε hε10 hA
  refine ⟨C_cm, hC_cm, fun M N x Q a α h2N hNM hxlo hxhi h1Q ha1 hax hbranch hα => ?_⟩
  have hreg : CompRegime M N x Q ε := ⟨h2N, hNM, hxlo, hxhi, h1Q, hbranch⟩
  have hfl_le : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_mono (by linarith)
  let β₁ : ℕ → ℂ := fun n =>
    if n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) else 0
  let β₂ : ℕ → ℂ := fun n =>
    if n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ then (1 : ℂ) else 0
  have hβ₁_adm : IsAdmissibleBeta N β₁ :=
    Or.inl ⟨⌊N⌋₊, ⌊2 * N⌋₊, le_rfl, hfl_le, le_rfl, fun _ => rfl⟩
  have hβ₂_adm : IsAdmissibleBeta N β₂ :=
    Or.inr ⟨⌊N⌋₊, ⌊2 * N⌋₊, le_rfl, hfl_le, le_rfl, fun _ => rfl⟩
  have hβ₁_eq : deltaCompHyp α (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) M N x Q a =
      deltaCompHyp α β₁ M N x Q a :=
    deltaCompHyp_congr_beta fun n hn => by dsimp only [β₁]; simp only [hn, ↓reduceIte]
  have hβ₂_eq : deltaCompHyp α (fun _ => (1 : ℂ)) M N x Q a =
      deltaCompHyp α β₂ M N x Q a :=
    deltaCompHyp_congr_beta fun n hn => by dsimp only [β₂]; simp only [hn, ↓reduceIte]
  rw [hβ₁_eq, hβ₂_eq]
  exact ⟨hbound M N x Q a α β₁ hreg ha1 hax hα hβ₁_adm,
    hbound M N x Q a α β₂ hreg ha1 hax hα hβ₂_adm⟩

end FouvryRadziwillComp
