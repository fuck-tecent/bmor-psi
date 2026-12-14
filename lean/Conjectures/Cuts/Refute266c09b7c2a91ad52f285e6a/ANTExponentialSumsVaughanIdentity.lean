import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationDivisorSums
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationAbel
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionChebyshev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Divisors
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTExponentialSumsVaughanIdentityPart1

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

noncomputable section

open Complex Finset
open scoped BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius
  ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.PrimeDistribution

namespace AnalyticNumberTheory.ExponentialSums
section BilinearTypeIAndTypeII

private lemma sum_biUnion_le_sum_of_nonneg' {α β : Type*} [DecidableEq α]
    (s : Finset β) (t : β → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ b ∈ s, ∑ a ∈ t b, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hb]
    have hunion : ∑ a ∈ t b ∪ s.biUnion t, f a ≤
        ∑ a ∈ t b, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t b) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ a ∈ t b ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
      linarith
    exact hunion.trans (add_le_add le_rfl ih)

private lemma log_two_gt_half : (1 / 2 : ℝ) < Real.log 2 := by
  have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)
    linarith
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hexp : Real.exp 1 < 4 := by
    have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hlog4 : 1 < Real.log 4 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

private lemma sum_Icc_dyadic_vLinBound_le {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (D : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ d ∈ Finset.Icc 1 D, replayedVaughanIdentityVLinBound (x / d) (α * d) ≤
      36 * (1 + Real.log (max D 1 : ℕ)) * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hlog_pos : 0 < Real.log (2 * (q : ℝ)) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · simp; positivity
  · rw [max_eq_left hD]
    let J := Nat.log 2 D + 1
    let block : ℕ → Finset ℕ := fun j => Finset.Icc (2 ^ j) (min D (2 ^ (j + 1)))
    have hcover : Finset.Icc 1 D ⊆ (Finset.range J).biUnion block := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_pos : 0 < d := hd.1
      let j := Nat.log 2 d
      have hj_lt : j < J := by
        dsimp only [J]
        exact Nat.lt_succ_of_le (Nat.log_mono_right hd.2)
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
      · exact Nat.pow_log_le_self 2 hd_pos.ne'
      · exact le_min hd.2 (Nat.lt_pow_succ_log_self one_lt_two d).le
    have hblock_bd : ∀ j : ℕ,
        ∑ d ∈ block j, replayedVaughanIdentityVLinBound (x / d) (α * d) ≤
          18 * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by
      intro j
      let Xj := min D (2 ^ (j + 1))
      let Yj := x / (2 ^ j : ℝ)
      have hYj : 0 ≤ Yj := by positivity
      calc ∑ d ∈ block j, replayedVaughanIdentityVLinBound (x / d) (α * d)
          ≤ ∑ d ∈ block j, replayedVaughanIdentityVLinBound Yj (α * d) := by
            refine Finset.sum_le_sum fun d hd => replayedVaughanIdentityVLinBound_mono_left ?_ _
            simp only [block, Finset.mem_Icc] at hd
            have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
            have hd_ge : (2 ^ j : ℝ) ≤ d := by exact_mod_cast hd.1
            exact div_le_div_of_nonneg_left hx h2j_pos hd_ge
        _ ≤ ∑ d ∈ Finset.Icc 1 Xj, replayedVaughanIdentityVLinBound Yj (α * d) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => replayedVaughanIdentityVLinBound_nonneg hYj _)
            intro d hd
            simp only [block, Finset.mem_Icc] at hd
            exact Finset.mem_Icc.mpr ⟨(Nat.one_le_two_pow).trans hd.1, hd.2⟩
        _ ≤ 9 * (((Xj : ℝ) + q) * Real.log (2 * (q : ℝ)) + (Xj : ℝ) * Yj / q) :=
            replayedVaughanIdentitySum_Icc_vLinBound_le hq hcop hα Xj hYj
        _ ≤ 18 * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by
            have hXj_le_D : (Xj : ℝ) ≤ D := by exact_mod_cast min_le_left D (2 ^ (j + 1))
            have hXj_le_pow : (Xj : ℝ) ≤ 2 * (2 ^ j : ℝ) := by
              have hle : Xj ≤ 2 ^ (j + 1) := min_le_right D (2 ^ (j + 1))
              have hleR : (Xj : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hle
              simpa [pow_succ'] using hleR
            have hprod : (Xj : ℝ) * Yj ≤ 2 * x := by
              have hpow_ne : (2 ^ j : ℝ) ≠ 0 := by positivity
              calc (Xj : ℝ) * Yj ≤ (2 * (2 ^ j : ℝ)) * (x / (2 ^ j : ℝ)) :=
                    mul_le_mul_of_nonneg_right hXj_le_pow hYj
                _ = 2 * x := by field_simp [hpow_ne]
            have htermA : ((Xj : ℝ) + q) * Real.log (2 * (q : ℝ)) ≤
                ((D : ℝ) + q) * Real.log (2 * (q : ℝ)) := by gcongr
            have htermB : (Xj : ℝ) * Yj / q ≤ 2 * (x / q) := by
              calc (Xj : ℝ) * Yj / q ≤ (2 * x) / q := div_le_div_of_nonneg_right hprod hq0.le
                _ = 2 * (x / q) := by ring
            have h0A : 0 ≤ ((D : ℝ) + q) * Real.log (2 * (q : ℝ)) := by positivity
            have h0B : 0 ≤ x / q := by positivity
            linarith
    have hJ_le : (J : ℝ) ≤ 2 * (1 + Real.log (D : ℝ)) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 D) ≤ D := by
        exact_mod_cast Nat.pow_log_le_self 2 hD.ne'
      have hlog_pow : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log (D : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have hJ_R : (J : ℝ) = (Nat.log 2 D : ℝ) + 1 := by simp [J]
      nlinarith [log_two_gt_half]
    calc ∑ d ∈ Finset.Icc 1 D, replayedVaughanIdentityVLinBound (x / d) (α * d)
        ≤ ∑ d ∈ (Finset.range J).biUnion block, replayedVaughanIdentityVLinBound (x / d) (α * d) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun d hd _ =>
            replayedVaughanIdentityVLinBound_nonneg (by positivity) _
      _ ≤ ∑ j ∈ Finset.range J, ∑ d ∈ block j, replayedVaughanIdentityVLinBound (x / d) (α * d) :=
          sum_biUnion_le_sum_of_nonneg' (Finset.range J) block _ fun _ => replayedVaughanIdentityVLinBound_nonneg (by positivity) _
      _ ≤ ∑ _j ∈ Finset.range J, 18 * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) :=
          Finset.sum_le_sum fun j _ => hblock_bd j
      _ = (J : ℝ) * (18 * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (1 + Real.log (D : ℝ))) * (18 * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q)) :=
          mul_le_mul_of_nonneg_right hJ_le (by positivity)
      _ = 36 * (1 + Real.log (D : ℝ)) * (((D : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by ring

theorem typeI_bilinear_exp_sum_bound {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (M : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ m ∈ Finset.Icc 1 M,
      ‖∑ n ∈ Finset.Icc 1 (⌊x⌋₊ / m),
        Complex.exp (2 * Real.pi * ((α * (m * n : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
      36 * (1 + Real.log (max M 1 : ℕ)) * (((M : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by
  have hterm : ∀ m ∈ Finset.Icc 1 M,
      ‖∑ n ∈ Finset.Icc 1 (⌊x⌋₊ / m),
        Complex.exp (2 * Real.pi * ((α * (m * n : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
      replayedVaughanIdentityVLinBound (x / m) (α * m) := by
    intro m hm
    have hm_pos : 0 < m := (Finset.mem_Icc.mp hm).1
    have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
    have hdiv_le : ((⌊x⌋₊ / m : ℕ) : ℝ) ≤ x / m := by
      have h1 : (⌊x⌋₊ / m : ℕ) * m ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ m
      have h2 : ((⌊x⌋₊ / m : ℕ) : ℝ) * m ≤ ⌊x⌋₊ := by exact_mod_cast h1
      have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      rw [le_div_iff₀ hm_posR]
      exact h2.trans h3
    have hrew : ∑ n ∈ Finset.Icc 1 (⌊x⌋₊ / m),
          Complex.exp (2 * Real.pi * ((α * (m * n : ℕ) : ℝ) : ℂ) * Complex.I) =
        ∑ n ∈ Finset.Icc 1 (⌊x⌋₊ / m), replayedVaughanIdentityVaughanE ((α * m) * n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [replayedVaughanIdentityVaughanE, Nat.cast_mul, Complex.ofReal_mul]
      congr 1; ring
    rw [hrew]
    exact replayedVaughanIdentityNorm_sum_Icc_one_vaughanE_le_vLinBound (α * m) (⌊x⌋₊ / m) hdiv_le
  exact (Finset.sum_le_sum hterm).trans (sum_Icc_dyadic_vLinBound_le hq hcop hα M hx)

private lemma typeII_offdiag_half_bound (I : Finset ℕ) (K M : ℕ) (α : ℝ)
    (hI_sub : ∀ n ∈ I, 1 ≤ n ∧ n ≤ K) (hI_card : (I.card : ℝ) ≤ K)
    {P : Finset (ℕ × ℕ)} (hP : ∀ p ∈ P, p ∈ I ×ˢ I ∧ p.2 < p.1) :
    ∑ p ∈ P, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
  have hstep : ∑ p ∈ P, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      ∑ h ∈ Finset.Icc 1 K, ∑ _n ∈ I, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
    have hinj : P ⊆ (Finset.Icc 1 K ×ˢ I).image (fun q : ℕ × ℕ => (q.2 + q.1, q.2)) := by
      intro p hp
      rcases hP p hp with ⟨hpI, hlt⟩
      simp only [Finset.mem_product] at hpI
      have hp1 := hI_sub p.1 hpI.1
      have hp2 := hI_sub p.2 hpI.2
      refine Finset.mem_image.mpr ⟨(p.1 - p.2, p.2), Finset.mem_product.mpr ⟨?_, hpI.2⟩, ?_⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · exact Prod.ext (by omega) rfl
    calc ∑ p ∈ P, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ)))
        ≤ ∑ p ∈ (Finset.Icc 1 K ×ˢ I).image (fun q : ℕ × ℕ => (q.2 + q.1, q.2)),
            replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ =>
            replayedVaughanIdentityVLinBound_nonneg (Nat.cast_nonneg M) _
      _ ≤ ∑ q ∈ Finset.Icc 1 K ×ˢ I,
            replayedVaughanIdentityVLinBound (M : ℝ) (α * ((((q.2 + q.1 : ℕ) : ℝ)) - (q.2 : ℝ))) :=
          Finset.sum_image_le_of_nonneg fun _ _ => replayedVaughanIdentityVLinBound_nonneg (Nat.cast_nonneg M) _
      _ = ∑ h ∈ Finset.Icc 1 K, ∑ _n ∈ I, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun _n _ => ?_
          rw [Nat.cast_add]; congr 1; ring
  calc ∑ p ∈ P, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ)))
      ≤ ∑ h ∈ Finset.Icc 1 K, (I.card : ℝ) * replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
        refine hstep.trans_eq (Finset.sum_congr rfl fun h _ => ?_)
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h ∈ Finset.Icc 1 K, (K : ℝ) * replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
        refine Finset.sum_le_sum fun h _ =>
          mul_le_mul_of_nonneg_right hI_card (replayedVaughanIdentityVLinBound_nonneg (Nat.cast_nonneg M) _)
    _ = (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
        rw [Finset.mul_sum]

theorem typeII_bilinear_exp_sum_bound {α : ℝ} {a₀ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a₀.natAbs q) (hα : |α - (a₀ : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (a b : ℕ → ℂ) {M M' N : ℕ} (hM : 1 ≤ M) (hM' : M' ≤ 2 * M) {x : ℝ}
    {A2 B_inf : ℝ} (hA2_nn : 0 ≤ A2) (hB_nn : 0 ≤ B_inf)
    (hA2 : ∑ m ∈ Finset.Ioc M M', ‖a m‖ ^ 2 ≤ A2)
    (hB : ∀ n ∈ Finset.Ioc N (⌊x⌋₊ / M), ‖b n‖ ≤ B_inf) :
    ‖∑ m ∈ Finset.Ioc M M', a m *
        ∑ n ∈ Finset.Ioc N (⌊x⌋₊ / m), b n *
          Complex.exp (2 * Real.pi * ((α * (m * n : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
      A2 * B_inf ^ 2 *
        (((⌊x⌋₊ / M : ℕ) : ℝ) * M +
          18 * ((⌊x⌋₊ / M : ℕ) : ℝ) *
            ((((⌊x⌋₊ / M : ℕ) : ℝ) + q) * Real.log (2 * (q : ℝ)) +
              ((⌊x⌋₊ / M : ℕ) : ℝ) * M / q)) := by
  let K := ⌊x⌋₊ / M
  let S := Finset.Ioc M M'
  let inner : ℕ → ℂ := fun m =>
    ∑ n ∈ Finset.Ioc N (⌊x⌋₊ / m), b n * replayedVaughanIdentityVaughanE (α * (m * n : ℕ))
  have hrew_sum :
      ∑ m ∈ S, a m *
          ∑ n ∈ Finset.Ioc N (⌊x⌋₊ / m), b n *
            Complex.exp (2 * Real.pi * ((α * (m * n : ℕ) : ℝ) : ℂ) * Complex.I) =
        ∑ m ∈ S, a m * inner m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
  rw [hrew_sum]
  have hcs : ‖∑ m ∈ S, a m * inner m‖ ^ 2 ≤
      (∑ m ∈ S, ‖a m‖ ^ 2) * ∑ m ∈ S, ‖inner m‖ ^ 2 := by
    calc ‖∑ m ∈ S, a m * inner m‖ ^ 2
        ≤ (∑ m ∈ S, ‖a m‖ * ‖inner m‖) ^ 2 := by
          have h1 : ‖∑ m ∈ S, a m * inner m‖ ≤ ∑ m ∈ S, ‖a m‖ * ‖inner m‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => (norm_mul _ _).le)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ m ∈ S, ‖a m‖ ^ 2) * ∑ m ∈ S, ‖inner m‖ ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq S (fun m => ‖a m‖) (fun m => ‖inner m‖)
  let I := Finset.Ioc N K
  let c : ℕ → ℕ → ℂ := fun m n =>
    if n ≤ ⌊x⌋₊ / m then b n * replayedVaughanIdentityVaughanE (α * (m * n : ℕ)) else 0
  have hinner_eq : ∀ m ∈ S, inner m = ∑ n ∈ I, c m n := by
    intro m hm
    have hm_gt : M < m := (Finset.mem_Ioc.mp hm).1
    have hdiv_le : ⌊x⌋₊ / m ≤ K := Nat.div_le_div_left hm_gt.le hM
    have hfilt : Finset.Ioc N (⌊x⌋₊ / m) = I.filter (fun n => n ≤ ⌊x⌋₊ / m) := by
      ext n; simp only [I, Finset.mem_Ioc, Finset.mem_filter]; constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hdiv_le⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [← Finset.sum_filter, ← hfilt]
  have hexpand : ∑ m ∈ S, ‖inner m‖ ^ 2 =
      ∑ p ∈ I ×ˢ I,
        ((∑ m ∈ S, c m p.1 * star (c m p.2))).re := by
    have hterm : ∀ m ∈ S, ‖inner m‖ ^ 2 =
        ∑ p ∈ I ×ˢ I, (c m p.1 * star (c m p.2)).re := by
      intro m hm
      rw [hinner_eq m hm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (∑ n ∈ I, c m n).re * (∑ n ∈ I, c m n).re +
          (∑ n ∈ I, c m n).im * (∑ n ∈ I, c m n).im =
          (∑ n₁ ∈ I, c m n₁ * star (∑ n₂ ∈ I, c m n₂)).re := by
        rw [← Finset.sum_mul, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      rw [hre, star_sum]
      simp only [Finset.mul_sum, Complex.re_sum]
      rw [Finset.sum_product]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum]
  have hp_bd : ∀ p ∈ I ×ˢ I,
      (∑ m ∈ S, c m p.1 * star (c m p.2)).re ≤
        B_inf ^ 2 * replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) := by
    intro p hp
    simp only [Finset.mem_product, I, Finset.mem_Ioc] at hp
    have hp1_pos : 0 < p.1 := Nat.pos_of_ne_zero (by omega)
    have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero (by omega)
    let Mtop := min M' (⌊x⌋₊ / max p.1 p.2)
    have hsplit_c : ∑ m ∈ S, c m p.1 * star (c m p.2) =
        b p.1 * star (b p.2) * ∑ m ∈ Finset.Ioc M Mtop, replayedVaughanIdentityVaughanE ((α * ((p.1 : ℝ) - (p.2 : ℝ))) * m) := by
      have hfilt : Finset.Ioc M Mtop = S.filter (fun m => p.1 ≤ ⌊x⌋₊ / m ∧ p.2 ≤ ⌊x⌋₊ / m) := by
        ext m
        simp only [S, Mtop, Finset.mem_Ioc, Finset.mem_filter]
        constructor
        · rintro ⟨hm1, hm2⟩
          have hm_pos : 0 < m := le_trans hM hm1.le
          have hle_max : m ≤ ⌊x⌋₊ / max p.1 p.2 := le_trans hm2 (min_le_right _ _)
          have hmax_pos : 0 < max p.1 p.2 := lt_of_lt_of_le hp1_pos (le_max_left _ _)
          have hmul : max p.1 p.2 * m ≤ ⌊x⌋₊ :=
            (Nat.mul_le_mul_left (max p.1 p.2) hle_max).trans (Nat.mul_div_le ⌊x⌋₊ _)
          have h1 : p.1 ≤ ⌊x⌋₊ / m := (Nat.le_div_iff_mul_le hm_pos).mpr
            ((Nat.mul_le_mul_right m (le_max_left p.1 p.2)).trans hmul)
          have h2 : p.2 ≤ ⌊x⌋₊ / m := (Nat.le_div_iff_mul_le hm_pos).mpr
            ((Nat.mul_le_mul_right m (le_max_right p.1 p.2)).trans hmul)
          exact ⟨⟨hm1, hm2.trans (min_le_left _ _)⟩, h1, h2⟩
        · rintro ⟨⟨hm1, hm2⟩, h1, h2⟩
          have hm_pos : 0 < m := le_trans hM hm1.le
          have hmul1 : p.1 * m ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hm_pos).mp h1
          have hmul2 : p.2 * m ≤ ⌊x⌋₊ := (Nat.le_div_iff_mul_le hm_pos).mp h2
          have hmul : max p.1 p.2 * m ≤ ⌊x⌋₊ := max_le_iff.mpr ⟨hmul1, hmul2⟩ |> fun h => by
            rcases le_total p.1 p.2 with hp12 | hp21
            · rw [max_eq_right hp12]; exact hmul2
            · rw [max_eq_left hp21]; exact hmul1
          have hmax_pos : 0 < max p.1 p.2 := lt_of_lt_of_le hp1_pos (le_max_left _ _)
          exact ⟨hm1, le_min hm2 ((Nat.le_div_iff_mul_le hmax_pos).mpr (by simpa [mul_comm] using hmul))⟩
      rw [hfilt, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [c]
      by_cases hp1 : p.1 ≤ ⌊x⌋₊ / m; swap; · simp [hp1]
      by_cases hp2 : p.2 ≤ ⌊x⌋₊ / m; swap; · simp [hp2]
      simp only [hp1, hp2, and_self, ↓reduceIte]
      have he : replayedVaughanIdentityVaughanE (α * (m * p.1 : ℕ)) * star (replayedVaughanIdentityVaughanE (α * (m * p.2 : ℕ))) =
          replayedVaughanIdentityVaughanE (α * ((p.1 : ℝ) - (p.2 : ℝ)) * (m : ℝ)) := by
        rw [replayedVaughanIdentityStar_vaughanE, ← replayedVaughanIdentityVaughanE_add]
        congr 1
        push_cast
        ring
      calc b p.1 * replayedVaughanIdentityVaughanE (α * (m * p.1 : ℕ)) * star (b p.2 * replayedVaughanIdentityVaughanE (α * (m * p.2 : ℕ)))
          = b p.1 * star (b p.2) *
              (replayedVaughanIdentityVaughanE (α * (m * p.1 : ℕ)) * star (replayedVaughanIdentityVaughanE (α * (m * p.2 : ℕ)))) := by
              rw [star_mul]; ring
        _ = b p.1 * star (b p.2) * replayedVaughanIdentityVaughanE (α * ((p.1 : ℝ) - (p.2 : ℝ)) * (m : ℝ)) := by rw [he]
    calc (∑ m ∈ S, c m p.1 * star (c m p.2)).re
        ≤ ‖∑ m ∈ S, c m p.1 * star (c m p.2)‖ := Complex.re_le_norm _
      _ = ‖b p.1‖ * ‖b p.2‖ *
            ‖∑ m ∈ Finset.Ioc M Mtop, replayedVaughanIdentityVaughanE ((α * ((p.1 : ℝ) - (p.2 : ℝ))) * m)‖ := by
          rw [hsplit_c, norm_mul, norm_mul, norm_star]
      _ ≤ B_inf ^ 2 * replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) := by
          have hb1 : ‖b p.1‖ ≤ B_inf := hB p.1 (Finset.mem_Ioc.mpr hp.1)
          have hb2 : ‖b p.2‖ ≤ B_inf := hB p.2 (Finset.mem_Ioc.mpr hp.2)
          have hlen : ((Mtop - M : ℕ) : ℝ) ≤ (M : ℝ) := by
            have hle : Mtop ≤ 2 * M := (min_le_left _ _).trans hM'
            have hsub : Mtop - M ≤ M := by calc Mtop - M ≤ 2 * M - M := Nat.sub_le_sub_right hle M
              _ = M := by omega
            exact_mod_cast hsub
          have hsum_bd := replayedVaughanIdentityNorm_sum_Ioc_vaughanE_le_vLinBound (α * ((p.1 : ℝ) - (p.2 : ℝ))) hlen
          have hbb : ‖b p.1‖ * ‖b p.2‖ ≤ B_inf ^ 2 := by
            rw [sq]; exact mul_le_mul hb1 hb2 (norm_nonneg _) hB_nn
          exact mul_le_mul hbb hsum_bd (norm_nonneg _) (sq_nonneg B_inf)
  have hI_card : (I.card : ℝ) ≤ K := by
    have hcard : I.card ≤ K := by
      dsimp only [I]
      rw [Nat.card_Ioc]
      exact Nat.sub_le K N
    exact_mod_cast hcard
  have hdiag_le : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2),
      replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤ (K : ℝ) * M := by
    calc ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2), replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ)))
        ≤ ∑ _p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2), (M : ℝ) :=
          Finset.sum_le_sum fun p _ => replayedVaughanIdentityVLinBound_le_left _ _
      _ = (((I ×ˢ I).filter (fun p => p.1 = p.2)).card : ℝ) * M := by simp
      _ ≤ (I.card : ℝ) * M := by
          have hle : ((I ×ˢ I).filter (fun p => p.1 = p.2)).card ≤ I.card := by
            refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
              exact hp.1.1
            · intro p₁ hp₁ p₂ hp₂ h
              simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
              exact Prod.ext h (by rw [← hp₁.2, h, hp₂.2])
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg M)
      _ ≤ (K : ℝ) * M := mul_le_mul_of_nonneg_right hI_card (Nat.cast_nonneg M)
  have hgt_le : ∑ p ∈ (I ×ˢ I).filter (fun p => p.2 < p.1),
      replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) :=
    typeII_offdiag_half_bound I K M α
      (fun n hn => by simp only [I, Finset.mem_Ioc] at hn; omega) hI_card
      (fun p hp => by simp only [Finset.mem_filter] at hp; exact hp)
  have hlt_le : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2),
      replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by
    let Q := (I ×ˢ I).filter (fun p => p.2 < p.1)
    have hbij : ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2),
          replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) =
        ∑ p ∈ Q, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product, Q] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Q] at hq
        exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2⟩,
          Prod.ext rfl rfl⟩
      · intro p _
        dsimp only
        rw [show α * ((p.2 : ℝ) - (p.1 : ℝ)) = -(α * ((p.1 : ℝ) - (p.2 : ℝ))) by ring, replayedVaughanIdentityVLinBound_neg]
    rw [hbij]; exact hgt_le
  have hpart : I ×ˢ I = (I ×ˢ I).filter (fun p => p.1 = p.2) ∪
      ((I ×ˢ I).filter (fun p => p.2 < p.1) ∪ (I ×ˢ I).filter (fun p => p.1 < p.2)) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · intro hp; rcases lt_trichotomy p.1 p.2 with h1 | h1 | h1
      · exact Or.inr (Or.inr ⟨hp, h1⟩)
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr (Or.inl ⟨hp, h1⟩)
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hd1 : Disjoint ((I ×ˢ I).filter (fun p => p.1 = p.2))
      ((I ×ˢ I).filter (fun p => p.2 < p.1) ∪ (I ×ˢ I).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h2 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
  have hd2 : Disjoint ((I ×ˢ I).filter (fun p => p.2 < p.1))
      ((I ×ˢ I).filter (fun p => p.1 < p.2)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  have hlin_K := replayedVaughanIdentitySum_Icc_vLinBound_le hq hcop hα K (Nat.cast_nonneg M)
  have hsum_v : ∑ p ∈ I ×ˢ I, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) ≤
      (K : ℝ) * M + 18 * (K : ℝ) * (((K : ℝ) + q) * Real.log (2 * (q : ℝ)) + (K : ℝ) * M / q) := by
    calc ∑ p ∈ I ×ˢ I, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ)))
        = ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 = p.2), replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) +
          (∑ p ∈ (I ×ˢ I).filter (fun p => p.2 < p.1), replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) +
          ∑ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2), replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ)))) := by
          conv_lhs => rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
      _ ≤ (K : ℝ) * M + ((K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) +
            (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h)) := add_le_add hdiag_le (add_le_add hgt_le hlt_le)
      _ = (K : ℝ) * M + 2 * (K : ℝ) * ∑ h ∈ Finset.Icc 1 K, replayedVaughanIdentityVLinBound (M : ℝ) (α * h) := by ring
      _ ≤ (K : ℝ) * M + 2 * (K : ℝ) * (9 * (((K : ℝ) + q) * Real.log (2 * (q : ℝ)) + (K : ℝ) * M / q)) := by
          gcongr
      _ = (K : ℝ) * M + 18 * (K : ℝ) * (((K : ℝ) + q) * Real.log (2 * (q : ℝ)) + (K : ℝ) * M / q) := by ring
  have hS_sq_nn : 0 ≤ ∑ m ∈ S, ‖inner m‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinner_bd : ∑ m ∈ S, ‖inner m‖ ^ 2 ≤
      B_inf ^ 2 * ((K : ℝ) * M + 18 * (K : ℝ) * (((K : ℝ) + q) * Real.log (2 * (q : ℝ)) + (K : ℝ) * M / q)) := by
    calc ∑ m ∈ S, ‖inner m‖ ^ 2
        = ∑ p ∈ I ×ˢ I, (∑ m ∈ S, c m p.1 * star (c m p.2)).re := hexpand
      _ ≤ ∑ p ∈ I ×ˢ I, B_inf ^ 2 * replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) :=
          Finset.sum_le_sum hp_bd
      _ = B_inf ^ 2 * ∑ p ∈ I ×ˢ I, replayedVaughanIdentityVLinBound (M : ℝ) (α * ((p.1 : ℝ) - (p.2 : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ B_inf ^ 2 * ((K : ℝ) * M + 18 * (K : ℝ) * (((K : ℝ) + q) * Real.log (2 * (q : ℝ)) + (K : ℝ) * M / q)) :=
          mul_le_mul_of_nonneg_left hsum_v (sq_nonneg B_inf)
  exact hcs.trans ((mul_le_mul hA2 hinner_bd hS_sq_nn hA2_nn).trans_eq (by ring))

end BilinearTypeIAndTypeII

section VinogradovPrimeExpSum

private lemma real_log_two_mul_le_two_mul_log {x : ℝ} {q : ℕ} (hx : 2 ≤ x) (hq1 : 1 ≤ q)
    (hqx : (q : ℝ) ≤ x) :
    Real.log (2 * (q : ℝ)) ≤ 2 * Real.log x := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hx0 : 0 < x := by linarith
  have h2qx : 2 * (q : ℝ) ≤ x ^ 2 := by nlinarith
  calc Real.log (2 * (q : ℝ)) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) h2qx
    _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num

private lemma one_add_log_le_three_mul_log {x y : ℝ} (hx : 2 ≤ x) (hy1 : 1 ≤ y) (hyx : y ≤ x) :
    1 + Real.log y ≤ 3 * Real.log x := by
  have h1 : 1 ≤ 2 * Real.log 2 := by linarith [log_two_gt_half]
  have h2 : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
  have h3 : Real.log y ≤ Real.log x := Real.log_le_log (by positivity) hyx
  linarith

private lemma sum_Ico_log_sub (K : ℕ) (hK : 1 ≤ K) :
    ∑ k ∈ Finset.Ico 1 K, (Real.log (k + 1 : ℕ) - Real.log k) = Real.log K := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma typeI_log_sum_bound {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (U : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) *
        ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (Real.log m : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
      72 * Real.log x * (1 + Real.log (max U 1 : ℕ)) *
        (((U : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by
  have hx0 : 0 ≤ x := by linarith
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hterm : ∀ d ∈ Finset.Icc 1 U,
      ‖(μ d : ℂ) * ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (Real.log m : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
        2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
    let K := ⌊x⌋₊ / d
    have hK_le : (K : ℝ) ≤ x / d := by
      have h1 : K * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
      have h2 : (K : ℝ) * d ≤ ⌊x⌋₊ := by exact_mod_cast h1
      rw [le_div_iff₀ hd_posR]; exact h2.trans (Nat.floor_le hx0)
    have hmu : ‖(μ d : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    have hrew : ∑ m ∈ Finset.Icc 1 K, (Real.log m : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I) =
        ∑ m ∈ Finset.Icc 1 K, replayedVaughanIdentityVaughanE ((α * d) * m) * (Real.log m : ℂ) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [replayedVaughanIdentityVaughanE, Nat.cast_mul, Complex.ofReal_mul]
      rw [mul_comm (Real.log m : ℂ)]; congr 2; ring
    rw [norm_mul, hrew]
    have habel := abel_discrete_Icc_one (fun m => replayedVaughanIdentityVaughanE ((α * d) * m))
      (fun m => (Real.log m : ℂ)) K
    rw [habel]
    have hps_bd : ∀ t ≤ K, ‖∑ i ∈ Finset.Icc 1 t, replayedVaughanIdentityVaughanE ((α * d) * i)‖ ≤
        replayedVaughanIdentityVLinBound (x / d) (α * d) := fun t ht =>
      replayedVaughanIdentityNorm_sum_Icc_one_vaughanE_le_vLinBound (α * d) t
        ((Nat.cast_le.mpr ht).trans hK_le)
    rcases Nat.eq_zero_or_pos K with hK0 | hK_pos
    · rw [hK0]
      have hIcc0 : Finset.Icc 1 0 = ∅ := by ext; simp
      have hIco0 : Finset.Ico 1 0 = ∅ := by ext; simp
      rw [hIcc0, hIco0, Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero, mul_zero]
      exact mul_nonneg (mul_nonneg zero_le_two hlogx_nn)
        (replayedVaughanIdentityVLinBound_nonneg (div_nonneg hx0 (Nat.cast_nonneg d)) (α * (d : ℝ)))
    · have hK_le_x : (K : ℝ) ≤ x := hK_le.trans (div_le_self hx0 (by exact_mod_cast hd_pos))
      have hlogK_le : Real.log K ≤ Real.log x :=
        Real.log_le_log (by exact_mod_cast hK_pos) hK_le_x
      have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK_pos)
      have ht1 : ‖(∑ i ∈ Finset.Icc 1 K, replayedVaughanIdentityVaughanE ((α * d) * i)) * (Real.log K : ℂ)‖ ≤
          Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogK_nn]
        exact (mul_le_mul (hps_bd K le_rfl) hlogK_le hlogK_nn
          (replayedVaughanIdentityVLinBound_nonneg (by positivity) _)).trans_eq (mul_comm _ _)
      have ht2 : ‖∑ k ∈ Finset.Ico 1 K,
          (∑ i ∈ Finset.Icc 1 k, replayedVaughanIdentityVaughanE ((α * d) * i)) *
            ((Real.log (k + 1 : ℕ) : ℂ) - (Real.log k : ℂ))‖ ≤
          Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
        calc ‖∑ k ∈ Finset.Ico 1 K, _‖
            ≤ ∑ k ∈ Finset.Ico 1 K,
                ‖∑ i ∈ Finset.Icc 1 k, replayedVaughanIdentityVaughanE ((α * d) * i)‖ *
                  ‖(Real.log (k + 1 : ℕ) : ℂ) - (Real.log k : ℂ)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => (norm_mul _ _).le)
          _ ≤ ∑ k ∈ Finset.Ico 1 K,
                replayedVaughanIdentityVLinBound (x / d) (α * d) * (Real.log (k + 1 : ℕ) - Real.log k) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
              have hk_lt : k < K := (Finset.mem_Ico.mp hk).2
              have hdiff_nn : 0 ≤ Real.log (k + 1 : ℕ) - Real.log k :=
                sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast hk_ge) (by norm_cast; omega))
              have hnorm_d : ‖(Real.log (k + 1 : ℕ) : ℂ) - (Real.log k : ℂ)‖ =
                  Real.log (k + 1 : ℕ) - Real.log k := by
                rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
              rw [hnorm_d]
              exact mul_le_mul_of_nonneg_right (hps_bd k hk_lt.le) hdiff_nn
          _ = replayedVaughanIdentityVLinBound (x / d) (α * d) *
                ∑ k ∈ Finset.Ico 1 K, (Real.log (k + 1 : ℕ) - Real.log k) := by
              rw [← Finset.mul_sum]
          _ = replayedVaughanIdentityVLinBound (x / d) (α * d) * Real.log K := by
              rw [sum_Ico_log_sub K hK_pos]
          _ ≤ Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_right hlogK_le (replayedVaughanIdentityVLinBound_nonneg (by positivity) _)
      have hinner : ‖(∑ i ∈ Finset.Icc 1 K, replayedVaughanIdentityVaughanE ((α * d) * i)) * (Real.log K : ℂ) -
            ∑ k ∈ Finset.Ico 1 K,
              (∑ i ∈ Finset.Icc 1 k, replayedVaughanIdentityVaughanE ((α * d) * i)) *
                ((Real.log (k + 1 : ℕ) : ℂ) - (Real.log k : ℂ))‖ ≤
          2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
        calc _ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
          _ ≤ Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) +
                Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := add_le_add ht1 ht2
          _ = 2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by ring
      calc ‖(μ d : ℂ)‖ * ‖_‖ ≤ 1 * (2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d)) :=
            mul_le_mul hmu hinner (norm_nonneg _) zero_le_one
        _ = 2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := one_mul _
  calc ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) * _‖
      ≤ ∑ d ∈ Finset.Icc 1 U, ‖(μ d : ℂ) * _‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 U, 2 * Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) :=
        Finset.sum_le_sum hterm
    _ = 2 * Real.log x * ∑ d ∈ Finset.Icc 1 U, replayedVaughanIdentityVLinBound (x / d) (α * d) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * Real.log x *
          (36 * (1 + Real.log (max U 1 : ℕ)) * (((U : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q)) :=
        mul_le_mul_of_nonneg_left (sum_Icc_dyadic_vLinBound_le hq hcop hα U hx0) (by positivity)
    _ = 72 * Real.log x * (1 + Real.log (max U 1 : ℕ)) *
          (((U : ℝ) + q) * Real.log (2 * (q : ℝ)) + x / q) := by ring

private lemma typeII_dyadic_sum_bound {α : ℝ} {a₀ : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a₀.natAbs q) (hα : |α - (a₀ : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (U V : ℕ) (hU : 1 ≤ U) (hV : 1 ≤ V) {x : ℝ} (hx : 2 ≤ x) (hqx : (q : ℝ) ≤ x)
    (hUV_x : U ≤ ⌊x⌋₊ / V) (_hU_le_x : (U : ℝ) ≤ x) (_hV_le_x : (V : ℝ) ≤ x) :
    ‖∑ m ∈ Finset.Ioc U (⌊x⌋₊ / V), (vaughanTypeIICoeff U m : ℂ) *
        ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
      408 * (Real.log x) ^ 4 *
        (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
          x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let W := ⌊x⌋₊ / V
  have hx0 : 0 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2q : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log x := real_log_two_mul_le_two_mul_log hx hq hqx
  have hlog_x1 : 1 + Real.log x ≤ 3 * Real.log x :=
    one_add_log_le_three_mul_log hx (by linarith) le_rfl
  let j₀ := Nat.log 2 U
  let j₁ := Nat.log 2 W
  let block : ℕ → Finset ℕ := fun j =>
    if j = j₀ then Finset.Ioc U (min W (2 ^ (j₀ + 1)))
    else Finset.Ioc (2 ^ j) (min W (2 ^ (j + 1)))
  have hcover : Finset.Ioc U W ⊆ (Finset.Icc j₀ j₁).biUnion block := by
    intro m hm
    simp only [Finset.mem_Ioc] at hm
    by_cases hm_small : m ≤ 2 ^ (j₀ + 1)
    · refine Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_Icc.mpr ⟨le_rfl, Nat.log_mono_right hUV_x⟩, ?_⟩
      simp only [block, ↓reduceIte, Finset.mem_Ioc]
      exact ⟨hm.1, le_min hm.2 hm_small⟩
    · have hm_gt : 2 ^ (j₀ + 1) < m := not_le.mp hm_small
      have hm_pos : 0 < m := hU.trans hm.1.le
      let jm := Nat.log 2 m
      have hjm_ge : j₀ + 1 ≤ jm := by
        dsimp only [jm]
        exact Nat.le_log_of_pow_le one_lt_two hm_gt.le
      by_cases hpow : m = 2 ^ jm
      · let j := jm - 1
        have hj_ge : j₀ + 1 ≤ j + 1 := by omega
        have hj_not : j ≠ j₀ := by
          have : 2 ^ (j₀ + 1) < 2 ^ jm := by rw [← hpow]; exact hm_gt
          have : j₀ + 1 < jm := Nat.pow_lt_pow_iff_right one_lt_two |>.mp this
          omega
        have hj_lo : j₀ ≤ j := by omega
        have hj_hi : j ≤ j₁ := by
          have : 2 ^ j ≤ W := by
            have hle : 2 ^ j ≤ 2 ^ jm := Nat.pow_le_pow_right (by norm_num) (by omega)
            rw [← hpow] at hle; exact hle.trans hm.2
          exact Nat.le_log_of_pow_le one_lt_two this
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩, ?_⟩
        simp only [block, hj_not, ↓reduceIte, Finset.mem_Ioc]
        have hlt : 2 ^ j < m := by
          rw [hpow]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
        have hle : m ≤ 2 ^ (j + 1) := by rw [hpow, show j + 1 = jm by omega]
        exact ⟨hlt, le_min hm.2 hle⟩
      · have hjm_gt : 2 ^ jm < m :=
          lt_of_le_of_ne (Nat.pow_log_le_self 2 hm_pos.ne') (Ne.symm hpow)
        have hj_not : jm ≠ j₀ := by omega
        have hj_hi : jm ≤ j₁ := Nat.log_mono_right hm.2
        refine Finset.mem_biUnion.mpr ⟨jm, Finset.mem_Icc.mpr ⟨by omega, hj_hi⟩, ?_⟩
        simp only [block, hj_not, ↓reduceIte, Finset.mem_Ioc]
        exact ⟨hjm_gt, le_min hm.2 (Nat.lt_pow_succ_log_self one_lt_two m).le⟩
  have hdisj : ∀ j ∈ Finset.Icc j₀ j₁,
      block j ⊆ Finset.Ioc U W := fun j hj m hm => by
    simp only [Finset.mem_Icc] at hj
    dsimp only [block] at hm
    split_ifs at hm with hjj
    · simp only [Finset.mem_Ioc] at hm
      exact Finset.mem_Ioc.mpr ⟨hm.1, hm.2.trans (min_le_left _ _)⟩
    · simp only [Finset.mem_Ioc] at hm
      have hj_gt : j₀ < j := by omega
      have hU_lt : U < 2 ^ j :=
        (Nat.lt_pow_succ_log_self one_lt_two U).trans_le (Nat.pow_le_pow_right (by norm_num) hj_gt)
      exact Finset.mem_Ioc.mpr ⟨hU_lt.trans hm.1, hm.2.trans (min_le_left _ _)⟩
  have hsum_split :
      ‖∑ m ∈ Finset.Ioc U W, (vaughanTypeIICoeff U m : ℂ) *
          ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
        ∑ j ∈ Finset.Icc j₀ j₁,
          ‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
            ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ := by
    have hdisj_pw : Set.PairwiseDisjoint (Finset.Icc j₀ j₁ : Set ℕ) block := by
      intro i hi j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro m hmi hmj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
      rcases lt_or_gt_of_ne hij with hilt | hjlt
      · simp only [block] at hmi hmj
        have hle : m ≤ 2 ^ (i + 1) := by
          split_ifs at hmi with hii
          · subst hii; exact (Finset.mem_Ioc.mp hmi).2.trans (min_le_right _ _)
          · exact (Finset.mem_Ioc.mp hmi).2.trans (min_le_right _ _)
        have hgt : 2 ^ j < m := by
          split_ifs at hmj with hjj
          · omega
          · exact (Finset.mem_Ioc.mp hmj).1
        have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hilt
        omega
      · simp only [block] at hmi hmj
        have hle : m ≤ 2 ^ (j + 1) := by
          split_ifs at hmj with hjj
          · subst hjj; exact (Finset.mem_Ioc.mp hmj).2.trans (min_le_right _ _)
          · exact (Finset.mem_Ioc.mp hmj).2.trans (min_le_right _ _)
        have hgt : 2 ^ i < m := by
          split_ifs at hmi with hii
          · omega
          · exact (Finset.mem_Ioc.mp hmi).1
        have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hjlt
        omega
    have heq_set : Finset.Ioc U W = (Finset.Icc j₀ j₁).biUnion block := by
      refine Finset.Subset.antisymm hcover ?_
      rw [Finset.biUnion_subset]
      exact hdisj
    rw [heq_set, Finset.sum_biUnion hdisj_pw]
    exact norm_sum_le _ _
  have hblock_norm : ∀ j ∈ Finset.Icc j₀ j₁,
      ‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
          ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
        68 * (Real.log x) ^ 3 *
          (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    let M : ℕ := if j = j₀ then U else 2 ^ j
    let M' : ℕ := min W (2 ^ (j + 1))
    have hblock_eq : block j = Finset.Ioc M M' := by
      dsimp only [block, M, M']
      split_ifs with hjj
      · subst hjj; rfl
      · rfl
    have hM_ge_U : U ≤ M := by
      dsimp only [M]
      split_ifs with hjj
      · exact le_rfl
      · have hj_gt : j₀ < j := by omega
        exact (Nat.lt_pow_succ_log_self one_lt_two U).le.trans
          (Nat.pow_le_pow_right (by norm_num) hj_gt)
    have hM_pos : 1 ≤ M := hU.trans hM_ge_U
    have hM_le_W : M ≤ W := by
      dsimp only [M]
      split_ifs
      · exact hUV_x
      · exact (Nat.pow_le_pow_right (by norm_num) hj.2).trans (Nat.pow_log_le_self 2 (by
          have : 1 ≤ W := hU.trans hUV_x; omega))
    have hM'_le : M' ≤ 2 * M := by
      dsimp only [M', M]
      split_ifs with hjj
      · subst hjj
        have h1 : 2 ^ (j₀ + 1) ≤ 2 * U := by
          have hpow : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
          change 2 ^ (Nat.log 2 U + 1) ≤ 2 * U
          rw [pow_succ']
          omega
        exact (min_le_right _ _).trans h1
      · rw [pow_succ']
        exact min_le_right _ _
    have h2M_le : 2 * M ≤ 2 * ⌊x⌋₊ := by
      have hW_le : W ≤ ⌊x⌋₊ := Nat.div_le_self ⌊x⌋₊ V
      omega
    let A2 : ℝ := (2 * (M : ℝ)) * (4 * Real.log x) ^ 3
    have hA2_nn : 0 ≤ A2 := by positivity
    have hA2 : ∑ m ∈ Finset.Ioc M M', ‖(vaughanTypeIICoeff U m : ℂ)‖ ^ 2 ≤ A2 := by
      have hsub : Finset.Ioc M M' ⊆ Finset.Icc 1 (2 * M) := fun m hm => by
        simp only [Finset.mem_Ioc] at hm
        exact Finset.mem_Icc.mpr ⟨hM_pos.trans hm.1.le, hm.2.trans hM'_le⟩
      have hdiv_sum : ∑ m ∈ Finset.Ioc M M', ‖(vaughanTypeIICoeff U m : ℂ)‖ ^ 2 ≤
          ∑ m ∈ Finset.Icc 1 (2 * M), ((Nat.divisors m).card : ℝ) ^ 2 := by
        calc ∑ m ∈ Finset.Ioc M M', ‖(vaughanTypeIICoeff U m : ℂ)‖ ^ 2
            ≤ ∑ m ∈ Finset.Ioc M M', ((Nat.divisors m).card : ℝ) ^ 2 := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [Complex.norm_real, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_vaughanTypeIICoeff_le_divisors U m) 2
          _ ≤ ∑ m ∈ Finset.Icc 1 (2 * M), ((Nat.divisors m).card : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      have hmax : max (2 * M) 1 = 2 * M := max_eq_left (by omega)
      have h2M_le_x : ((2 * M : ℕ) : ℝ) ≤ 2 * x := by
        have h1 : (2 * M : ℕ) ≤ 2 * ⌊x⌋₊ := h2M_le
        have h2 : ((2 * M : ℕ) : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
        exact h2.trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx0) zero_le_two)
      have hlog_2M : 1 + Real.log (2 * (M : ℝ)) ≤ 4 * Real.log x := by
        have h12 : Real.log (2 * (M : ℝ)) ≤ Real.log (2 * x) :=
          Real.log_le_log (by positivity) (by push_cast at h2M_le_x; exact h2M_le_x)
        have hlog2x : Real.log (2 * x) = Real.log 2 + Real.log x := Real.log_mul two_ne_zero (by linarith)
        have h2x : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
        have h1l : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [log_two_gt_half]
        linarith
      have hlog_2M_nn : 0 ≤ 1 + Real.log (2 * (M : ℝ)) := by
        have h1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * M)
        linarith [Real.log_nonneg h1]
      calc ∑ m ∈ Finset.Ioc M M', ‖(vaughanTypeIICoeff U m : ℂ)‖ ^ 2
          ≤ ((2 * M : ℕ) : ℝ) * (1 + Real.log ((max (2 * M) 1 : ℕ) : ℝ)) ^ 3 :=
            hdiv_sum.trans (sum_Icc_card_divisors_sq_le (2 * M))
        _ = (2 * (M : ℝ)) * (1 + Real.log (2 * (M : ℝ))) ^ 3 := by
            rw [hmax]; push_cast; rfl
        _ ≤ (2 * (M : ℝ)) * (4 * Real.log x) ^ 3 := by gcongr
    have hB : ∀ k ∈ Finset.Ioc V (⌊x⌋₊ / M), ‖(Λ k : ℂ)‖ ≤ Real.log x := by
      intro k hk
      simp only [Finset.mem_Ioc] at hk
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      have hk_pos : 1 ≤ k := hV.trans hk.1.le
      have hk_le_x : (k : ℝ) ≤ x := by
        have h1 : k ≤ ⌊x⌋₊ := hk.2.trans (Nat.div_le_self ⌊x⌋₊ M)
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx0)
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hk_pos) hk_le_x)
    have hII := typeII_bilinear_exp_sum_bound hq hcop hα
      (fun m => (vaughanTypeIICoeff U m : ℂ)) (fun k => (Λ k : ℂ))
      hM_pos hM'_le (x := x) hA2_nn hlog_pos.le hA2 hB
    rw [← hblock_eq] at hII
    let K := ⌊x⌋₊ / M
    have hM_posR : (0 : ℝ) < M := by exact_mod_cast hM_pos
    have hK_le : (K : ℝ) ≤ x / (M : ℝ) := by
      have h1 : K * M ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ M
      have h2 : (K : ℝ) * (M : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
      rw [le_div_iff₀ hM_posR]; exact h2.trans (Nat.floor_le hx0)
    have hKM_le : (K : ℝ) * (M : ℝ) ≤ x := by
      have := mul_le_mul_of_nonneg_right hK_le hM_posR.le
      rwa [div_mul_cancel₀ _ hM_posR.ne'] at this
    have hU_posR : (0 : ℝ) < U := by exact_mod_cast hU
    have hV_posR : (0 : ℝ) < V := by exact_mod_cast hV
    have hq_posR : (0 : ℝ) < q := by positivity
    have hM_ge_UR : (U : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge_U
    have hM_le_xV : (M : ℝ) ≤ x / (V : ℝ) := by
      have h1 : M * V ≤ ⌊x⌋₊ := (Nat.mul_le_mul_right V hM_le_W).trans (Nat.div_mul_le_self ⌊x⌋₊ V)
      have h2 : (M : ℝ) * (V : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
      rw [le_div_iff₀ hV_posR]; exact h2.trans (Nat.floor_le hx0)
    have hterm1 : (M : ℝ) * ((K : ℝ) * (M : ℝ)) ≤ x ^ 2 / (V : ℝ) := by
      calc (M : ℝ) * ((K : ℝ) * (M : ℝ)) ≤ (x / (V : ℝ)) * x :=
            mul_le_mul hM_le_xV hKM_le (by positivity) (by positivity)
        _ = x ^ 2 / (V : ℝ) := by ring
    have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    have hterm2 : (M : ℝ) * ((K : ℝ) * ((K : ℝ) * Real.log (2 * (q : ℝ)))) ≤
        (x ^ 2 / (U : ℝ)) * (2 * Real.log x) := by
      calc (M : ℝ) * ((K : ℝ) * ((K : ℝ) * Real.log (2 * (q : ℝ))))
          ≤ (M : ℝ) * ((x / (M : ℝ)) * ((x / (M : ℝ)) * (2 * Real.log x))) := by gcongr
        _ = (x ^ 2 / (M : ℝ)) * (2 * Real.log x) := by field_simp [hM_posR.ne']
        _ ≤ (x ^ 2 / (U : ℝ)) * (2 * Real.log x) := by gcongr
    have hterm3 : (M : ℝ) * ((K : ℝ) * ((q : ℝ) * Real.log (2 * (q : ℝ)))) ≤
        (x * (q : ℝ)) * (2 * Real.log x) := by
      calc (M : ℝ) * ((K : ℝ) * ((q : ℝ) * Real.log (2 * (q : ℝ))))
          = ((K : ℝ) * (M : ℝ)) * ((q : ℝ) * Real.log (2 * (q : ℝ))) := by ring
        _ ≤ x * ((q : ℝ) * (2 * Real.log x)) := by gcongr
        _ = (x * (q : ℝ)) * (2 * Real.log x) := by ring
    have hterm4 : (M : ℝ) * ((K : ℝ) * ((K : ℝ) * (M : ℝ) / (q : ℝ))) ≤ x ^ 2 / (q : ℝ) := by
      calc (M : ℝ) * ((K : ℝ) * ((K : ℝ) * (M : ℝ) / (q : ℝ)))
          = ((K : ℝ) * (M : ℝ)) * ((K : ℝ) * (M : ℝ)) / (q : ℝ) := by ring
        _ ≤ x * x / (q : ℝ) := by gcongr
        _ = x ^ 2 / (q : ℝ) := by ring
    have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log zero_lt_two hx
    have h1_le_2logx : 1 ≤ 2 * Real.log x := by linarith [log_two_gt_half]
    have hinner_sq :
        (2 * (M : ℝ)) * ((K : ℝ) * (M : ℝ) + 18 * (K : ℝ) *
          (((K : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + (K : ℝ) * (M : ℝ) / (q : ℝ))) ≤
        72 * Real.log x *
          (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by
      have hexp :
          (2 * (M : ℝ)) * ((K : ℝ) * (M : ℝ) + 18 * (K : ℝ) *
            (((K : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + (K : ℝ) * (M : ℝ) / (q : ℝ))) =
          2 * ((M : ℝ) * ((K : ℝ) * (M : ℝ))) +
            36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * Real.log (2 * (q : ℝ))))) +
            36 * ((M : ℝ) * ((K : ℝ) * ((q : ℝ) * Real.log (2 * (q : ℝ))))) +
            36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * (M : ℝ) / (q : ℝ)))) := by ring
      rw [hexp]
      have h1' : 2 * ((M : ℝ) * ((K : ℝ) * (M : ℝ))) ≤ 72 * Real.log x * (x ^ 2 / (V : ℝ)) := by
        have hv0 : 0 ≤ x ^ 2 / (V : ℝ) := by positivity
        calc 2 * ((M : ℝ) * ((K : ℝ) * (M : ℝ))) ≤ 2 * (x ^ 2 / (V : ℝ)) := by linarith [hterm1]
          _ ≤ 2 * ((2 * Real.log x) * (x ^ 2 / (V : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hv0 h1_le_2logx) zero_le_two
          _ = 4 * Real.log x * (x ^ 2 / (V : ℝ)) := by ring
          _ ≤ 72 * Real.log x * (x ^ 2 / (V : ℝ)) := by
              have : 0 ≤ Real.log x * (x ^ 2 / (V : ℝ)) := mul_nonneg hlog_pos.le hv0
              linarith
      have h2' : 36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * Real.log (2 * (q : ℝ))))) ≤
          72 * Real.log x * (x ^ 2 / (U : ℝ)) := by
        calc 36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * Real.log (2 * (q : ℝ)))))
            ≤ 36 * ((x ^ 2 / (U : ℝ)) * (2 * Real.log x)) := by linarith [hterm2]
          _ = 72 * Real.log x * (x ^ 2 / (U : ℝ)) := by ring
      have h3' : 36 * ((M : ℝ) * ((K : ℝ) * ((q : ℝ) * Real.log (2 * (q : ℝ))))) ≤
          72 * Real.log x * (x * (q : ℝ)) := by
        calc 36 * ((M : ℝ) * ((K : ℝ) * ((q : ℝ) * Real.log (2 * (q : ℝ)))))
            ≤ 36 * ((x * (q : ℝ)) * (2 * Real.log x)) := by linarith [hterm3]
          _ = 72 * Real.log x * (x * (q : ℝ)) := by ring
      have h4' : 36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * (M : ℝ) / (q : ℝ)))) ≤
          72 * Real.log x * (x ^ 2 / (q : ℝ)) := by
        have hq0' : 0 ≤ x ^ 2 / (q : ℝ) := by positivity
        calc 36 * ((M : ℝ) * ((K : ℝ) * ((K : ℝ) * (M : ℝ) / (q : ℝ))))
            ≤ 36 * (x ^ 2 / (q : ℝ)) := by linarith [hterm4]
          _ ≤ 36 * ((2 * Real.log x) * (x ^ 2 / (q : ℝ))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hq0' h1_le_2logx) (by norm_num)
          _ = 72 * Real.log x * (x ^ 2 / (q : ℝ)) := by ring
      linarith
    have hsq_full :
        ‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
            ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ 2 ≤
          4624 * (Real.log x) ^ 6 *
            (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by
      have hnonneg : 0 ≤ (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by
        positivity
      calc _ ≤ A2 * (Real.log x) ^ 2 * _ := hII
        _ = 64 * (Real.log x) ^ 5 *
              ((2 * (M : ℝ)) * ((K : ℝ) * (M : ℝ) + 18 * (K : ℝ) *
                (((K : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + (K : ℝ) * (M : ℝ) / (q : ℝ)))) := by
              dsimp only [A2]; ring
        _ ≤ 64 * (Real.log x) ^ 5 *
              (72 * Real.log x * (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ))) := by
              gcongr
        _ = 4608 * (Real.log x) ^ 6 *
              (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by ring
        _ ≤ 4624 * (Real.log x) ^ 6 *
              (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by
              have hnn : 0 ≤ (Real.log x) ^ 6 *
                  (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := by positivity
              linarith only [hnn]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_full
    have hleft_sq : Real.sqrt (‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
        ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ^ 2) =
        ‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
          ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ :=
      Real.sqrt_sq (norm_nonneg _)
    rw [hleft_sq] at hsqrt_le
    have h68_sq : (4624 : ℝ) * (Real.log x) ^ 6 = (68 * (Real.log x) ^ 3) ^ 2 := by ring
    have h68_nn : 0 ≤ 68 * (Real.log x) ^ 3 := by positivity
    have hsum_sqrt :
        Real.sqrt (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) ≤
          Real.sqrt (x ^ 2 / (U : ℝ)) + Real.sqrt (x ^ 2 / (V : ℝ)) +
            Real.sqrt (x * (q : ℝ)) + Real.sqrt (x ^ 2 / (q : ℝ)) := by
      let r1 := Real.sqrt (x ^ 2 / (U : ℝ))
      let r2 := Real.sqrt (x ^ 2 / (V : ℝ))
      let r3 := Real.sqrt (x * (q : ℝ))
      let r4 := Real.sqrt (x ^ 2 / (q : ℝ))
      have hr_nn : 0 ≤ r1 + r2 + r3 + r4 := by positivity
      rw [← Real.sqrt_sq hr_nn]
      refine Real.sqrt_le_sqrt ?_
      have hsq1 : r1 ^ 2 = x ^ 2 / (U : ℝ) := Real.sq_sqrt (div_nonneg (sq_nonneg x) hU_posR.le)
      have hsq2 : r2 ^ 2 = x ^ 2 / (V : ℝ) := Real.sq_sqrt (div_nonneg (sq_nonneg x) hV_posR.le)
      have hsq3 : r3 ^ 2 = x * (q : ℝ) := Real.sq_sqrt (mul_nonneg hx0 hq_posR.le)
      have hsq4 : r4 ^ 2 = x ^ 2 / (q : ℝ) := Real.sq_sqrt (div_nonneg (sq_nonneg x) hq_posR.le)
      have hc12 : 0 ≤ r1 * r2 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc13 : 0 ≤ r1 * r3 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc14 : 0 ≤ r1 * r4 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc23 : 0 ≤ r2 * r3 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc24 : 0 ≤ r2 * r4 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hc34 : 0 ≤ r3 * r4 := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hexp_sq : (r1 + r2 + r3 + r4) ^ 2 = r1 ^ 2 + r2 ^ 2 + r3 ^ 2 + r4 ^ 2 +
          2 * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) := by ring
      linarith only [hsq1, hsq2, hsq3, hsq4, hc12, hc13, hc14, hc23, hc24, hc34, hexp_sq]
    have hr1_eq : Real.sqrt (x ^ 2 / (U : ℝ)) = x * (U : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx0, div_eq_mul_inv, Real.sqrt_eq_rpow,
        Real.rpow_neg hU_posR.le]
    have hr2_eq : Real.sqrt (x ^ 2 / (V : ℝ)) = x * (V : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx0, div_eq_mul_inv, Real.sqrt_eq_rpow,
        Real.rpow_neg hV_posR.le]
    have hr3_eq : Real.sqrt (x * (q : ℝ)) = x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul hx0, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hr4_eq : Real.sqrt (x ^ 2 / (q : ℝ)) = x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx0, div_eq_mul_inv, Real.sqrt_eq_rpow,
        Real.rpow_neg hq_posR.le]
    rw [Real.sqrt_mul (by positivity), h68_sq, Real.sqrt_sq h68_nn] at hsqrt_le
    calc _ ≤ 68 * (Real.log x) ^ 3 *
            Real.sqrt (x ^ 2 / (U : ℝ) + x ^ 2 / (V : ℝ) + x * (q : ℝ) + x ^ 2 / (q : ℝ)) := hsqrt_le
      _ ≤ 68 * (Real.log x) ^ 3 *
            (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
              x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [hr1_eq, hr2_eq, hr3_eq, hr4_eq] at hsum_sqrt
            exact mul_le_mul_of_nonneg_left hsum_sqrt h68_nn
  have hcard_blocks : ((Finset.Icc j₀ j₁).card : ℝ) ≤ 6 * Real.log x := by
    have hW_pos : 1 ≤ W := hU.trans hUV_x
    have hW_le_x : (W : ℝ) ≤ x := by
      have h1 : W ≤ ⌊x⌋₊ := Nat.div_le_self ⌊x⌋₊ V
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hx0)
    have hpow : (2 : ℝ) ^ j₁ ≤ (W : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlog_pow : (j₁ : ℝ) * Real.log 2 ≤ Real.log (W : ℝ) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hpow
    have hlog_W : Real.log (W : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hW_pos) hW_le_x
    have hcard_le : (Finset.Icc j₀ j₁).card ≤ j₁ + 1 := by
      rw [Nat.card_Icc]; omega
    have hcard_R : ((Finset.Icc j₀ j₁).card : ℝ) ≤ (j₁ : ℝ) + 1 := by exact_mod_cast hcard_le
    nlinarith [log_two_gt_half, hlog_x1]
  have hrhs_nn : 0 ≤ x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
      x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  calc ‖∑ m ∈ Finset.Ioc U W, (vaughanTypeIICoeff U m : ℂ) *
        ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖
      ≤ ∑ j ∈ Finset.Icc j₀ j₁,
          ‖∑ m ∈ block j, (vaughanTypeIICoeff U m : ℂ) *
            ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ := hsum_split
    _ ≤ ∑ _j ∈ Finset.Icc j₀ j₁,
          68 * (Real.log x) ^ 3 *
            (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
              x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ))) :=
        Finset.sum_le_sum hblock_norm
    _ = ((Finset.Icc j₀ j₁).card : ℝ) *
          (68 * (Real.log x) ^ 3 *
            (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
              x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (6 * Real.log x) *
          (68 * (Real.log x) ^ 3 *
            (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
              x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ)))) :=
        mul_le_mul_of_nonneg_right hcard_blocks (by positivity)
    _ = 408 * (Real.log x) ^ 4 *
          (x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

theorem vinogradov_prime_exp_sum_bound {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime a.natAbs q) (hα : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    {x : ℝ} (hx : 2 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) *
        Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
      10000 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
        x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by
  have hx0 : 0 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1_R : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hcheb :
      ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) *
          Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ 6 * x := by
    have hlog4 : Real.log 4 < 2 := by
      have hexp1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have hexp2 : (4 : ℝ) < Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (by norm_num) hexp2
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(Λ n : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ :=
          norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            show Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
              replayedVaughanIdentityVaughanE (α * n) from rfl, replayedVaughanIdentityNorm_vaughanE, mul_one]
      _ = Chebyshev.psi x := (psi_eq_sum_Icc x).symm
      _ ≤ (Real.log 4 + 4) * x := psi_le_const_mul_self hx0
      _ ≤ 6 * x := mul_le_mul_of_nonneg_right (by linarith) hx0
  by_cases hx32 : x < 32
  · have hx_split : x = x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have hx15 : x ^ (1 / 5 : ℝ) ≤ 2 := by
      have h32 : x ^ (1 / 5 : ℝ) ≤ (32 : ℝ) ^ (1 / 5 : ℝ) :=
        Real.rpow_le_rpow hx0 hx32.le (by norm_num)
      have h32eq : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 5,
          ← Real.rpow_mul zero_le_two]
        norm_num
      linarith
    have hx45_nn : 0 ≤ x ^ (4 / 5 : ℝ) := Real.rpow_nonneg hx0 _
    have hlog4_lb : (1 / 16 : ℝ) ≤ (Real.log x) ^ 4 := by
      have hlog_ge : 1 / 2 ≤ Real.log x :=
        (log_two_gt_half.le).trans (Real.log_le_log zero_lt_two hx)
      calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.log x) ^ 4 := pow_le_pow_left₀ (by norm_num) hlog_ge 4
    have hmain : 6 * x ≤ 192 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 := by
      calc 6 * x = 6 * (x ^ (1 / 5 : ℝ) * x ^ (4 / 5 : ℝ)) := by rw [← hx_split]
        _ ≤ 6 * (2 * x ^ (4 / 5 : ℝ)) := by gcongr
        _ = 12 * x ^ (4 / 5 : ℝ) := by ring
        _ = 192 * x ^ (4 / 5 : ℝ) * (1 / 16 : ℝ) := by ring
        _ ≤ 192 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 := by gcongr
    have hsum_ge : x ^ (4 / 5 : ℝ) ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
        x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have ha : 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      have hb : 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
      linarith
    calc _ ≤ 6 * x := hcheb
      _ ≤ 192 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 := hmain
      _ ≤ 10000 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by
          have hlog4_nn : 0 ≤ (Real.log x) ^ 4 := by positivity
          calc 192 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4
              ≤ 10000 * x ^ (4 / 5 : ℝ) * (Real.log x) ^ 4 := by nlinarith
            _ ≤ 10000 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
                  x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by gcongr
  have hx32' : 32 ≤ x := not_lt.mp hx32
  by_cases hqx : (q : ℝ) ≤ x
  · let U : ℕ := ⌊x ^ (2 / 5 : ℝ)⌋₊
    let V : ℕ := U
    have hx25_ge4 : 4 ≤ x ^ (2 / 5 : ℝ) := by
      have h32_25 : (32 : ℝ) ^ (2 / 5 : ℝ) = 4 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 5,
          ← Real.rpow_mul zero_le_two]
        norm_num
      rw [← h32_25]
      exact Real.rpow_le_rpow (by norm_num) hx32' (by norm_num)
    have hU4 : 4 ≤ U := (Nat.le_floor_iff (by positivity)).mpr hx25_ge4
    have hU1 : 1 ≤ U := by omega
    have hU_le : (U : ℝ) ≤ x ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
    have hU_ge_half : x ^ (2 / 5 : ℝ) / 2 ≤ (U : ℝ) := by
      have hlt : x ^ (2 / 5 : ℝ) < (U : ℝ) + 1 := Nat.lt_floor_add_one _
      have hU4R : (4 : ℝ) ≤ U := by exact_mod_cast hU4
      linarith
    have hx15_ge2 : 2 ≤ x ^ (1 / 5 : ℝ) := by
      have h32_15 : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
        rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 5,
          ← Real.rpow_mul zero_le_two]
        norm_num
      rw [← h32_15]
      exact Real.rpow_le_rpow (by norm_num) hx32' (by norm_num)
    have hx45_le_x : x ^ (4 / 5 : ℝ) ≤ x := by
      calc x ^ (4 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hx25_le_x : x ^ (2 / 5 : ℝ) ≤ x := by
      calc x ^ (2 / 5 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x
    have hUV_le_45 : ((U * V : ℕ) : ℝ) ≤ x ^ (4 / 5 : ℝ) := by
      have hmul : (U : ℝ) * (V : ℝ) ≤ x ^ (2 / 5 : ℝ) * x ^ (2 / 5 : ℝ) :=
        mul_le_mul hU_le hU_le (by positivity) (by positivity)
      have hexp : x ^ (2 / 5 : ℝ) * x ^ (2 / 5 : ℝ) = x ^ (4 / 5 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      push_cast; linarith
    have hUV_le_x : ((U * V : ℕ) : ℝ) ≤ x := hUV_le_45.trans hx45_le_x
    have hU_le_x : (U : ℝ) ≤ x := hU_le.trans hx25_le_x
    have hUV_div : U ≤ ⌊x⌋₊ / V := by
      refine (Nat.le_div_iff_mul_le hU1).mpr ?_
      exact (Nat.le_floor_iff hx0).mpr hUV_le_x
    have hvaughan := @vaughan_identity_sum x U U hU1
      (fun n => Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I))
    have hlog2q : Real.log (2 * (q : ℝ)) ≤ 2 * Real.log x := real_log_two_mul_le_two_mul_log hx hq hqx
    have h1_le_2logx : 1 ≤ 2 * Real.log x := by
      have := Real.log_le_log zero_lt_two hx
      linarith [log_two_gt_half]
    have hq_sqrt : (q : ℝ) ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hq0.le hqx (by norm_num)
      have h2 : (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hq0]; norm_num
      calc (q : ℝ) = (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := h2
        _ ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    have hq_neg : x / (q : ℝ) ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one (q : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ hx0
      exact Real.rpow_le_rpow_of_exponent_le hq1_R (by norm_num)
    let M : ℝ := x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
      x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
    have hM_nn : 0 ≤ M := by positivity
    have hT0 :
        ‖∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V), (Λ n : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          96 * M * (Real.log x) ^ 4 := by
      have hlog4 : Real.log 4 < 2 := by
        have hexp1 : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0); linarith
        have hexp2 : (4 : ℝ) < Real.exp 2 := by
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        rw [← Real.log_exp 2]; exact Real.log_lt_log (by norm_num) hexp2
      have hsub : Finset.Icc 1 (min ⌊x⌋₊ V) ⊆ Finset.Icc 1 ⌊(U : ℝ)⌋₊ := by
        intro n hn
        simp only [Finset.mem_Icc] at hn ⊢
        rw [Nat.floor_natCast]
        exact ⟨hn.1, hn.2.trans (min_le_right _ _)⟩
      have hle_psi :
          ‖∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V), (Λ n : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤ 6 * x ^ (4 / 5 : ℝ) := by
        calc _ ≤ ∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V),
                ‖(Λ n : ℂ) * Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ :=
              norm_sum_le _ _
          _ = ∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V), Λ n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
                show Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
                  replayedVaughanIdentityVaughanE (α * n) from rfl, replayedVaughanIdentityNorm_vaughanE, mul_one]
          _ ≤ ∑ n ∈ Finset.Icc 1 ⌊(U : ℝ)⌋₊, Λ n :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                ArithmeticFunction.vonMangoldt_nonneg
          _ = Chebyshev.psi (U : ℝ) := (psi_eq_sum_Icc (U : ℝ)).symm
          _ ≤ (Real.log 4 + 4) * (U : ℝ) := psi_le_const_mul_self (Nat.cast_nonneg U)
          _ ≤ 6 * x ^ (4 / 5 : ℝ) := by
              calc (Real.log 4 + 4) * (U : ℝ) ≤ 6 * (U : ℝ) :=
                    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg U)
                _ ≤ 6 * x ^ (2 / 5 : ℝ) := mul_le_mul_of_nonneg_left hU_le (by norm_num)
                _ ≤ 6 * x ^ (4 / 5 : ℝ) :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by norm_num)
      have h16_log4 : 1 ≤ 16 * (Real.log x) ^ 4 := by
        have h1 : 1 / 2 ≤ Real.log x :=
          log_two_gt_half.le.trans (Real.log_le_log zero_lt_two hx)
        calc (1 : ℝ) = 16 * (1 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ 16 * (Real.log x) ^ 4 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 4) (by norm_num)
      calc _ ≤ 6 * x ^ (4 / 5 : ℝ) := hle_psi
        _ ≤ 6 * M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith [show 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) by positivity]) (by norm_num)
        _ ≤ (6 * M) * (16 * (Real.log x) ^ 4) := le_mul_of_one_le_right (by positivity) h16_log4
        _ = 96 * M * (Real.log x) ^ 4 := by ring
    have hlog2q_nn : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith [hq1_R])
    have hT1 :
        ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) *
            ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (Real.log m : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
          864 * M * (Real.log x) ^ 4 := by
      have h1 := typeI_log_sum_bound hq hcop hα U hx
      have hmaxU : max U 1 = U := max_eq_left hU1
      have hlogU : 1 + Real.log ((max U 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
        rw [hmaxU]
        exact one_add_log_le_three_mul_log hx (by exact_mod_cast hU1) hU_le_x
      have hlogU_nn : 0 ≤ 1 + Real.log ((max U 1 : ℕ) : ℝ) := by positivity
      have hUx45 : (U : ℝ) ≤ x ^ (4 / 5 : ℝ) := hU_le.trans
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have hbr : ((U : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ) ≤
          2 * Real.log x * M := by
        have ha : ((U : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) ≤
            (x ^ (4 / 5 : ℝ) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log x) :=
          mul_le_mul (add_le_add hUx45 hq_sqrt) hlog2q hlog2q_nn (by positivity)
        have hb : x / (q : ℝ) ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.log x) :=
          hq_neg.trans (le_mul_of_one_le_right (by positivity) h1_le_2logx)
        calc ((U : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ)
            ≤ (x ^ (4 / 5 : ℝ) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log x) +
                x * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.log x) := add_le_add ha hb
          _ = 2 * Real.log x * M := by dsimp only [M]; ring
      have hbr_nn : 0 ≤ ((U : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ) := add_nonneg (mul_nonneg (by positivity) hlog2q_nn) (by positivity)
      calc _ ≤ 72 * Real.log x * (1 + Real.log ((max U 1 : ℕ) : ℝ)) *
              (((U : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ)) := by
            simpa using h1
        _ ≤ 72 * Real.log x * (3 * Real.log x) * (2 * Real.log x * M) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hlogU (by positivity))
              hbr hbr_nn (by positivity)
        _ = 432 * M * (Real.log x) ^ 3 := by ring
        _ ≤ 432 * M * (Real.log x) ^ 3 * (2 * Real.log x) :=
            le_mul_of_one_le_right (by positivity) h1_le_2logx
        _ = 864 * M * (Real.log x) ^ 4 := by ring
    have hT2 :
        ‖∑ d ∈ Finset.Icc 1 (U * V), (vaughanTypeICoeff U V d : ℂ) *
            ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
              Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
          432 * M * (Real.log x) ^ 4 := by
      have hterm : ∀ d ∈ Finset.Icc 1 (U * V),
          ‖(vaughanTypeICoeff U V d : ℂ) *
              ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
                Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
            Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) := by
        intro d hd
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hd_posR : (0 : ℝ) < d := by exact_mod_cast hd_pos
        have hd_le_x : (d : ℝ) ≤ x :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hUV_le_x
        have hcoeff : ‖(vaughanTypeICoeff U V d : ℂ)‖ ≤ Real.log x := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (abs_vaughanTypeICoeff_le_log U V d).trans (Real.log_le_log hd_posR hd_le_x)
        have hdiv_le : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / d := by
          have h1 : (⌊x⌋₊ / d : ℕ) * d ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ d
          have h2 : ((⌊x⌋₊ / d : ℕ) : ℝ) * d ≤ ⌊x⌋₊ := by exact_mod_cast h1
          rw [le_div_iff₀ hd_posR]; exact h2.trans (Nat.floor_le hx0)
        have hrew : ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
              Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I) =
            ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), replayedVaughanIdentityVaughanE ((α * d) * m) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [replayedVaughanIdentityVaughanE, Nat.cast_mul, Complex.ofReal_mul]; congr 1; ring
        rw [norm_mul, hrew]
        exact mul_le_mul hcoeff (replayedVaughanIdentityNorm_sum_Icc_one_vaughanE_le_vLinBound (α * d) (⌊x⌋₊ / d) hdiv_le)
          (norm_nonneg _) hlogx_pos.le
      have hUV1 : 1 ≤ U * V := Nat.mul_pos hU1 hU1
      have hmaxUV : max (U * V) 1 = U * V := max_eq_left hUV1
      have hlogUV : 1 + Real.log ((max (U * V) 1 : ℕ) : ℝ) ≤ 3 * Real.log x := by
        rw [hmaxUV]; exact one_add_log_le_three_mul_log hx (by exact_mod_cast hUV1) hUV_le_x
      have hbr : (((U * V : ℕ) : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ) ≤
          2 * Real.log x * M := by
        have ha : (((U * V : ℕ) : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) ≤
            (x ^ (4 / 5 : ℝ) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log x) :=
          mul_le_mul (add_le_add hUV_le_45 hq_sqrt) hlog2q hlog2q_nn (by positivity)
        have hb : x / (q : ℝ) ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.log x) :=
          hq_neg.trans (le_mul_of_one_le_right (by positivity) h1_le_2logx)
        calc (((U * V : ℕ) : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ)
            ≤ (x ^ (4 / 5 : ℝ) + x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (2 * Real.log x) +
                x * (q : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * Real.log x) := add_le_add ha hb
          _ = 2 * Real.log x * M := by dsimp only [M]; ring
      have hbr_nn : 0 ≤ (((U * V : ℕ) : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ) := add_nonneg (mul_nonneg (by positivity) hlog2q_nn) (by positivity)
      calc ‖∑ d ∈ Finset.Icc 1 (U * V), _‖
          ≤ ∑ d ∈ Finset.Icc 1 (U * V), ‖(vaughanTypeICoeff U V d : ℂ) * _‖ := norm_sum_le _ _
        _ ≤ ∑ d ∈ Finset.Icc 1 (U * V), Real.log x * replayedVaughanIdentityVLinBound (x / d) (α * d) :=
            Finset.sum_le_sum hterm
        _ = Real.log x * ∑ d ∈ Finset.Icc 1 (U * V), replayedVaughanIdentityVLinBound (x / d) (α * d) := by
            rw [← Finset.mul_sum]
        _ ≤ Real.log x * (36 * (1 + Real.log ((max (U * V) 1 : ℕ) : ℝ)) *
              ((((U * V : ℕ) : ℝ) + (q : ℝ)) * Real.log (2 * (q : ℝ)) + x / (q : ℝ))) := by
            gcongr; exact sum_Icc_dyadic_vLinBound_le hq hcop hα (U * V) hx0
        _ ≤ Real.log x * (36 * (3 * Real.log x) * (2 * Real.log x * M)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_left hlogUV (by norm_num)) hbr hbr_nn (by positivity))
              hlogx_pos.le
        _ = 216 * M * (Real.log x) ^ 3 := by ring
        _ ≤ 216 * M * (Real.log x) ^ 3 * (2 * Real.log x) :=
            le_mul_of_one_le_right (by positivity) h1_le_2logx
        _ = 432 * M * (Real.log x) ^ 4 := by ring
    have hT3 :
        ‖∑ m ∈ Finset.Ioc U (⌊x⌋₊ / V), (vaughanTypeIICoeff U m : ℂ) *
            ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ ≤
          1632 * M * (Real.log x) ^ 4 := by
      have hII := typeII_dyadic_sum_bound hq hcop hα U V hU1 hU1 hx hqx hUV_div hU_le_x hU_le_x
      have hU_neg : x * (U : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * x ^ (4 / 5 : ℝ) := by
        have h2 : (U : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * x ^ (-(1 / 5 : ℝ)) := by
          have hinv : ((U : ℝ) ^ (1 / 2 : ℝ))⁻¹ = (U : ℝ) ^ (-(1 / 2 : ℝ)) :=
            (Real.rpow_neg (by positivity) _).symm
          have hposU : 0 < (U : ℝ) := by exact_mod_cast hU1
          have hsq_half : (x ^ (2 / 5 : ℝ) / 2) ^ (1 / 2 : ℝ) ≤ (U : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hU_ge_half (by norm_num)
          have hmul_eq : x ^ (1 / 5 : ℝ) / 2 ≤ (x ^ (2 / 5 : ℝ) / 2) ^ (1 / 2 : ℝ) := by
            rw [Real.div_rpow (by positivity) zero_le_two, ← Real.rpow_mul hx0,
              show (2 / 5 : ℝ) * (1 / 2) = 1 / 5 by norm_num]
            have hsq2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
              have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
              simpa using h1
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq2
          have hlb : x ^ (1 / 5 : ℝ) / 2 ≤ (U : ℝ) ^ (1 / 2 : ℝ) := hmul_eq.trans hsq_half
          rw [← hinv, Real.rpow_neg hx0]
          calc ((U : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤ (x ^ (1 / 5 : ℝ) / 2)⁻¹ :=
                (inv_anti₀ (by positivity) hlb)
            _ = 2 * (x ^ (1 / 5 : ℝ))⁻¹ := by ring
        calc x * (U : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x * (2 * x ^ (-(1 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2 hx0
          _ = 2 * (x ^ (1 : ℝ) * x ^ (-(1 / 5 : ℝ))) := by rw [Real.rpow_one]; ring
          _ = 2 * x ^ (4 / 5 : ℝ) := by rw [← Real.rpow_add hx_pos]; norm_num
      have hbr_le : x * (U : ℝ) ^ (-(1 / 2 : ℝ)) + x * (V : ℝ) ^ (-(1 / 2 : ℝ)) +
          x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) + x * (q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 4 * M := by
        dsimp only [M, V] at *
        have hqp : 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
        have hxqp : 0 ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
      calc _ ≤ 408 * (Real.log x) ^ 4 * _ := hII
        _ ≤ 408 * (Real.log x) ^ 4 * (4 * M) := by gcongr
        _ = 1632 * M * (Real.log x) ^ 4 := by ring
    have htri :
        ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (Λ n : ℂ) *
            Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ ≤
          ‖∑ n ∈ Finset.Icc 1 (min ⌊x⌋₊ V), (Λ n : ℂ) *
              Complex.exp (2 * Real.pi * ((α * (n : ℝ) : ℝ) : ℂ) * Complex.I)‖ +
          ‖∑ d ∈ Finset.Icc 1 U, (μ d : ℂ) *
              ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d), (Real.log m : ℂ) *
                Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ +
          ‖∑ d ∈ Finset.Icc 1 (U * V), (vaughanTypeICoeff U V d : ℂ) *
              ∑ m ∈ Finset.Icc 1 (⌊x⌋₊ / d),
                Complex.exp (2 * Real.pi * ((α * (d * m : ℕ) : ℝ) : ℂ) * Complex.I)‖ +
          ‖∑ m ∈ Finset.Ioc U (⌊x⌋₊ / V), (vaughanTypeIICoeff U m : ℂ) *
              ∑ k ∈ Finset.Ioc V (⌊x⌋₊ / m), (Λ k : ℂ) *
                Complex.exp (2 * Real.pi * ((α * (m * k : ℕ) : ℝ) : ℂ) * Complex.I)‖ := by
      rw [hvaughan]
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    calc _ ≤ 96 * M * (Real.log x) ^ 4 + 864 * M * (Real.log x) ^ 4 +
            432 * M * (Real.log x) ^ 4 + 1632 * M * (Real.log x) ^ 4 :=
          htri.trans (add_le_add (add_le_add (add_le_add hT0 hT1) hT2) hT3)
      _ = 3024 * M * (Real.log x) ^ 4 := by ring
      _ ≤ 10000 * M * (Real.log x) ^ 4 := by
          have hnn : 0 ≤ M * (Real.log x) ^ 4 := by positivity
          linarith
  · have hxq : x < (q : ℝ) := not_le.mp hqx
    have hlog32 : 2 ≤ Real.log x := by
      have hexp : Real.exp 2 < 32 := by
        have h1 : Real.exp 1 < 4 := by
          have hhalf : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
            have := Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num); linarith
          have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
            rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg,
              inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
            linarith
          have hsq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
            rw [sq, ← Real.exp_add]; congr 1; norm_num
          rw [hsq]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hsq2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          rw [sq, ← Real.exp_add]; congr 1; norm_num
        rw [hsq2]; nlinarith [Real.exp_pos 1]
      calc 2 = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 2) (hexp.le.trans hx32')
    have hx_split : x ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : x ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow hx0 hxq.le (by norm_num)
      have h2 : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      calc x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := h2
        _ ≤ x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by gcongr
    have hlog4_ge1 : 1 ≤ (Real.log x) ^ 4 := by
      calc (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
        _ ≤ (Real.log x) ^ 4 := pow_le_pow_left₀ zero_le_one (by linarith) 4
    have hsum_ge : x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) ≤
        x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
          x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) := by
      have : 0 ≤ x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) := by positivity
      linarith
    calc _ ≤ 6 * x := hcheb
      _ ≤ 6 * (x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by linarith
      _ ≤ 6 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by
          have h1 : 6 * (x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) ≤
              6 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
                x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
          exact h1.trans (le_mul_of_one_le_right (by positivity) hlog4_ge1)
      _ ≤ 10000 * (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
            x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by
          have hnn : 0 ≤ (x * (q : ℝ) ^ (-(1 / 2 : ℝ)) + x ^ (4 / 5 : ℝ) +
              x ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * (Real.log x) ^ 4 := by positivity
          linarith

end VinogradovPrimeExpSum

end AnalyticNumberTheory.ExponentialSums
