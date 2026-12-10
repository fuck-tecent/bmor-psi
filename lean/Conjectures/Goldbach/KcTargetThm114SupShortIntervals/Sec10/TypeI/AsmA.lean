import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Stmts

/-! Block (c), assembly lemmas, part A (owner KTc): elementary reductions of the proof of
(10.18): from the Vaughan sum to `∑ R_a`, and absolute values from signed sums. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- Signed bounds over all subsets give the bound for the sum of absolute values. -/
theorem abs_sum_le_of_subsets (S₀ : Finset ℕ) (f : ℕ → ℝ) (ε : ℝ)
    (h : ∀ S ⊆ S₀, |∑ a ∈ S, f a| ≤ ε) : ∑ a ∈ S₀, |f a| ≤ 2 * ε := by
  have hp := h (S₀.filter (fun a => 0 ≤ f a)) (filter_subset _ _)
  have hn := h (S₀.filter (fun a => ¬ 0 ≤ f a)) (filter_subset _ _)
  have e1 : ∑ a ∈ S₀, |f a| = ∑ a ∈ S₀.filter (fun a => 0 ≤ f a), f a -
      ∑ a ∈ S₀.filter (fun a => ¬ 0 ≤ f a), f a := by
    rw [← sum_filter_add_sum_filter_not S₀ (fun a => 0 ≤ f a) (fun a => |f a|)]
    have h1 : ∑ a ∈ S₀.filter (fun a => 0 ≤ f a), |f a| =
        ∑ a ∈ S₀.filter (fun a => 0 ≤ f a), f a :=
      sum_congr rfl fun a ha => abs_of_nonneg (mem_filter.mp ha).2
    have h2 : ∑ a ∈ S₀.filter (fun a => ¬ 0 ≤ f a), |f a| =
        -∑ a ∈ S₀.filter (fun a => ¬ 0 ≤ f a), f a := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun a ha => abs_of_neg (not_le.mp (mem_filter.mp ha).2)
    rw [h1, h2]; ring
  rw [e1]
  have := abs_le.mp hp
  have := abs_le.mp hn
  linarith

/-- The number of proper prime powers up to `N`. -/
theorem card_primePow_not_prime (N : ℕ) :
    ((Icc 1 N).filter (fun v => IsPrimePow v ∧ ¬ v.Prime)).card ≤ Nat.sqrt N * Nat.log 2 N := by
  have hsub : (Icc 1 N).filter (fun v => IsPrimePow v ∧ ¬ v.Prime) ⊆
      ((Icc 1 (Nat.sqrt N)) ×ˢ (Icc 2 (Nat.log 2 N))).image (fun x => x.1 ^ x.2) := by
    intro v hv
    obtain ⟨hvI, hpp, hnp⟩ := mem_filter.mp hv
    have hvN : v ≤ N := (mem_Icc.mp hvI).2
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : k = 1 := by omega
        subst this; simp at hnp; exact absurd hp hnp
      · exact h
    have hp2 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
    have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
    refine mem_image.mpr ⟨(p, k), mem_product.mpr ⟨mem_Icc.mpr ⟨hp.one_lt.le, ?_⟩,
      mem_Icc.mpr ⟨hk2, ?_⟩⟩, rfl⟩
    · exact Nat.le_sqrt'.mpr (hp2.trans hvN)
    · exact Nat.le_log_of_pow_le (by norm_num) (h2k.trans hvN)
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_product, Nat.card_Icc, Nat.card_Icc]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- Real form of `F`. -/
noncomputable def FcR (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (v : ℕ) : ℝ :=
  ∑ a ∈ S.filter (fun a => v ≤ N ∧ a ∣ N - v ∧ Nat.Prime ((N - v) / a) ∧
      (J a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (J a).2),
    Real.log (((N - v) / a : ℕ) : ℝ)

theorem Fcells_eq (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (v : ℕ) :
    Fcells N S J v = ((FcR N S J v : ℝ) : ℂ) := by
  unfold Fcells FcR; push_cast; rfl

/-- Real form of `R_z`. -/
noncomputable def RzR (z : ℝ) (n : ℕ) : ℝ := if ∀ p ∈ n.primeFactors, z < (p : ℝ) then 1 else 0

theorem Rz_eq (z : ℝ) (n : ℕ) : Rz z n = ((RzR z n : ℝ) : ℂ) := by
  unfold Rz RzR; split_ifs <;> simp

/-- The Vaughan sum of `F` versus `∑_{a ∈ S} R_a(J a)` (prime powers only). -/
theorem vaughan_sum_sub_Rsum (z : ℝ) (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ)
    (hJ : ∀ a ∈ S, z < (J a).1) :
    0 ≤ (∑ v ∈ Icc 1 N, ArithmeticFunction.vonMangoldt v * RzR z v * FcR N S J v) -
        ∑ a ∈ S, KcThm114.Rsum N a (J a).1 (J a).2 ∧
    (∑ v ∈ Icc 1 N, ArithmeticFunction.vonMangoldt v * RzR z v * FcR N S J v) -
        ∑ a ∈ S, KcThm114.Rsum N a (J a).1 (J a).2 ≤
      (S.card : ℝ) * Real.log (N : ℝ) ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
  set L := Real.log (N : ℝ)
  let P : ℕ → ℕ → Prop := fun a v => v ≤ N ∧ a ∣ N - v ∧ Nat.Prime ((N - v) / a) ∧
      (J a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (J a).2
  let g : ℕ → ℕ → ℝ := fun a v =>
    ArithmeticFunction.vonMangoldt v * RzR z v * Real.log (((N - v) / a : ℕ) : ℝ)
  have hswap : (∑ v ∈ Icc 1 N, ArithmeticFunction.vonMangoldt v * RzR z v * FcR N S J v) =
      ∑ a ∈ S, ∑ v ∈ (Icc 1 N).filter (P a), g a v := by
    unfold FcR
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
  rw [hswap, ← sum_sub_distrib]
  -- per multiplier
  have hper : ∀ a ∈ S, 0 ≤ ∑ v ∈ (Icc 1 N).filter (P a), g a v - KcThm114.Rsum N a (J a).1 (J a).2 ∧
      ∑ v ∈ (Icc 1 N).filter (P a), g a v - KcThm114.Rsum N a (J a).1 (J a).2 ≤
        L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
    intro a ha
    set Q := (Icc 1 N).filter (fun p => Nat.Prime p ∧ (J a).1 ≤ (p : ℝ) ∧
      (p : ℝ) ≤ (J a).2 ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)) with hQ
    have hR : KcThm114.Rsum N a (J a).1 (J a).2 =
        ∑ p ∈ Q, Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := rfl
    have hQP : Q ⊆ (Icc 1 N).filter (P a) := by
      intro p hp
      obtain ⟨hpI, hpp, h1, h2, h3, h4⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨hpI, (mem_Icc.mp hpI).2, h3, h4, h1, h2⟩
    have hgQ : ∀ p ∈ Q, g a p = Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ) := by
      intro p hp
      obtain ⟨_, hpp, h1, _, _, _⟩ := mem_filter.mp hp
      have hrz : RzR z p = 1 := by
        unfold RzR
        rw [if_pos]
        intro r hr
        rw [Nat.Prime.primeFactors hpp, mem_singleton] at hr
        subst hr; linarith [hJ a ha]
      simp only [g, ArithmeticFunction.vonMangoldt_apply_prime hpp, hrz, mul_one]
    rw [hR, ← sum_sdiff hQP, sum_congr rfl hgQ, add_sub_cancel_right]
    have hL0 : 0 ≤ L := Real.log_natCast_nonneg N
    have hbd : ∀ v ∈ (Icc 1 N).filter (P a) \ Q, 0 ≤ g a v ∧
        g a v ≤ if IsPrimePow v ∧ ¬ v.Prime then L ^ 2 else 0 := by
      intro v hv
      obtain ⟨hvP, hvQ⟩ := mem_sdiff.mp hv
      obtain ⟨hvI, hvN, hdiv, hq, hx, hy⟩ := mem_filter.mp hvP
      have hnp : ¬ v.Prime := fun hp => hvQ (mem_filter.mpr ⟨hvI, hp, hx, hy, hdiv, hq⟩)
      have hrz0 : 0 ≤ RzR z v := by unfold RzR; split_ifs <;> norm_num
      have hrz1 : RzR z v ≤ 1 := by unfold RzR; split_ifs <;> norm_num
      have hq1 : (1 : ℝ) ≤ (((N - v) / a : ℕ) : ℝ) := by exact_mod_cast hq.one_lt.le
      have hlq0 : 0 ≤ Real.log (((N - v) / a : ℕ) : ℝ) := Real.log_nonneg hq1
      have hqN : (((N - v) / a : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
      have hlqL : Real.log (((N - v) / a : ℕ) : ℝ) ≤ L :=
        Real.log_le_log (by linarith) hqN
      have hΛ0 := @ArithmeticFunction.vonMangoldt_nonneg v
      refine ⟨by positivity, ?_⟩
      split_ifs with hpp
      · have hΛL : ArithmeticFunction.vonMangoldt v ≤ L :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast (mem_Icc.mp hvI).1) (by exact_mod_cast hvN))
        calc g a v ≤ L * 1 * L := by
              simp only [g]
              exact mul_le_mul (mul_le_mul hΛL hrz1 hrz0 hL0) hlqL hlq0 (by positivity)
          _ = L ^ 2 := by ring
      · have : ArithmeticFunction.vonMangoldt v = 0 := by
          by_contra h0
          exact hpp ⟨ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h0, hnp⟩
        simp [g, this]
    refine ⟨sum_nonneg fun v hv => (hbd v hv).1, ?_⟩
    calc ∑ v ∈ (Icc 1 N).filter (P a) \ Q, g a v
        ≤ ∑ v ∈ (Icc 1 N).filter (P a) \ Q,
            (if IsPrimePow v ∧ ¬ v.Prime then L ^ 2 else 0) := sum_le_sum fun v hv => (hbd v hv).2
      _ ≤ ∑ v ∈ Icc 1 N, (if IsPrimePow v ∧ ¬ v.Prime then L ^ 2 else 0) := by
          refine sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans (filter_subset _ _)) ?_
          intro v _ _; split_ifs <;> positivity
      _ = L ^ 2 * (((Icc 1 N).filter (fun v => IsPrimePow v ∧ ¬ v.Prime)).card : ℝ) := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]; ring
      _ ≤ L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
          gcongr
          exact_mod_cast card_primePow_not_prime N
  refine ⟨sum_nonneg fun a ha => (hper a ha).1, ?_⟩
  calc ∑ a ∈ S, (∑ v ∈ (Icc 1 N).filter (P a), g a v - KcThm114.Rsum N a (J a).1 (J a).2)
      ≤ ∑ a ∈ S, L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := sum_le_sum fun a ha => (hper a ha).2
    _ = (S.card : ℝ) * L ^ 2 * ((Nat.sqrt N * Nat.log 2 N : ℕ) : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring

end KcSec10.TypeI
