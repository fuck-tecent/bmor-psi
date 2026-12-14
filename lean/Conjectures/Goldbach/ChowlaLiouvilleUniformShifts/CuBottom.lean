import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors,
Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation,
revision 7753c16cdc34464a4a1f5045e19d1ca793d57175, ChowlaLiouvilleTop.typeII_bottom_remainder_bound.
The summation endpoint X is separate from the arithmetic shift h.
The shifted argument is the product minus h in the natural numbers.
-/
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

set_option maxHeartbeats 1800000 in
lemma typeII_bottom_remainder_bound {ε A_t κ : ℝ} {H X h z S₀ W K k : ℕ}
    (hH : 16 ≤ H) (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hS₀ : 1 ≤ S₀) (hW : 1 ≤ W) (hκ : 0 ≤ κ)
    (hL_pos : 0 < Real.log (H : ℝ)) (hS₀_le_H : S₀ ≤ H) (h2W_le_H : 2 * W ≤ H)
    (hprod_le : (((2 * W) * S₀ * W : ℕ) : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ))
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p.Coprime h ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (J Avoid : Finset ℕ) (hJsub : J ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (hJcard : J.card = 3 * k) (hAvoid : Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H))
    (uT : ℕ → ℕ) (huT_lt : ∀ b < K, uT b < 2 * W)
    (huT_prod : ∀ b < K, uT b * ChowlaBoxRamare.geomPt W κ (b + 1) < X)
    (hTypeI :
      let L : ℝ := Real.log (H : ℝ)
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < X →
        |∑ r ∈ Ioc N₁ N₂,
          if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ q * r - h) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * r - h)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * r - h)))
          then (ArithmeticFunction.liouville (q * r - h) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (X : ℝ) ^ (85 / 100 : ℝ)) :
    let L : ℝ := Real.log (H : ℝ)
    let pt := ChowlaBoxRamare.geomPt W κ
    let Ibox := fun b => (Ioc (pt b) (pt (b + 1))).filter (fun n => n ≤ X)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    let F_J : ℕ → ℝ := fun v =>
      if (∀ p ∈ g_sm, ¬ p ∣ v) ∧ ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j v) ∧
        (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j v)) then (ArithmeticFunction.liouville v : ℝ) else 0
    |∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (m * n - h)| ≤
      (X : ℝ) * (1 + L) ^ 3 / L ^ A_t + (K : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) := by
  -- The pool and size assumptions accompany the supplied Type I bound.
  have _setup := And.intro hH (And.intro hh (And.intro hhX
    (And.intro hg_sm (And.intro hJsub (And.intro hJcard hAvoid)))))
  intro L pt Ibox isGoodS α₀ β_raw F_J
  set P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  have hL_nn : 0 ≤ L := hL_pos.le
  have hrough_iff : ∀ r : ℕ, 1 ≤ r → r.Coprime h →
      (ChowlaCore.isRough z r ↔ ∀ p ∈ P₁, ¬ p ∣ r) := by
    intro r hr1 hrcop
    constructor
    · intro hr p hp hpr
      rcases mem_filter.mp hp with ⟨hI, hprime, _⟩
      have hgt := hr.2 p (Nat.mem_primeFactors.mpr ⟨hprime, hpr, by omega⟩)
      have hle := (mem_Icc.mp hI).2; omega
    · intro hall
      refine ⟨hr1, fun p hp => ?_⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpr := Nat.dvd_of_mem_primeFactors hp
      by_contra hle; push Not at hle
      exact hall p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime, hrcop.coprime_dvd_left hpr⟩) hpr
  -- Expand each fixed b ∈ range K and m ∈ Ioc W (uT b): rewrite ∑ n ∈ Ibox b as ∑ s, ∑ d, ∑ r ∈ Ioc N₁' N₂'
  have hinner_eq : ∀ b ∈ range K, ∀ m ∈ Ioc W (uT b),
      (∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (m * n - h)) =
      -(α₀ m *
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
            let N₂' := min (pt (b + 1)) X / (s * d)
            let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
            ∑ r ∈ Ioc N₁' N₂',
              if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
              then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0) := by
    intro b _ m _
    have hpull : (∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (m * n - h)) =
        α₀ m * ∑ n ∈ Ibox b, β_raw n * F_J (m * n - h) := by
      rw [Finset.mul_sum]; exact sum_congr rfl fun n _ => by ring
    rw [hpull, ← mul_neg]; congr 1
    -- Bijection between {(n, d) : n ∈ Ibox b, ..., d ∣ roughPart z n, d ≤ W} and {(s, d, r) : ...}
    let Lset : Finset (ℕ × ℕ) :=
      ((Ibox b).filter (fun n => n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n)).biUnion
        fun n => ((ChowlaCore.roughPart z n).divisors.filter (fun d => d ≤ W)).image fun d => (n, d)
    let Rset : Finset (ℕ × ℕ × ℕ) :=
      ((Icc 1 S₀).filter isGoodS).biUnion fun s =>
        ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d =>
          let N₂' := min (pt (b + 1)) X / (s * d)
          let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
          ((Ioc N₁' N₂').filter (fun r => r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r))).image fun r => (s, d, r)
    have hL : (∑ n ∈ Ibox b, β_raw n * F_J (m * n - h)) =
        -(∑ x ∈ Lset, (ArithmeticFunction.liouville (ChowlaCore.smoothPart z x.1) : ℝ) * (moebius x.2 : ℝ) * F_J (m * x.1 - h)) := by
      dsimp only [Lset, β_raw]
      have hite_mul : ∀ n : ℕ,
          (if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
              (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
                -(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0)
            else 0) * F_J (m * n - h) =
          if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
              ((ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
                -(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0)) * F_J (m * n - h)
            else 0 := fun n => by split_ifs <;> ring
      simp_rw [hite_mul]
      rw [← Finset.sum_filter, Finset.sum_biUnion, ← Finset.sum_neg_distrib]
      · refine sum_congr rfl fun n _ => ?_
        rw [Finset.sum_image (fun a _ c _ h => by injection h)]
        rw [mul_neg, neg_mul, ← Finset.sum_neg_distrib]
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        have hite_d : ∀ d : ℕ,
            -((ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) * (if d ≤ W then (moebius d : ℝ) else 0) * F_J (m * n - h)) =
            if d ≤ W then -((ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) * (moebius d : ℝ) * F_J (m * n - h)) else 0 :=
          fun d => by split_ifs <;> ring
        simp_rw [hite_d]
        rw [← Finset.sum_filter]
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
              let N₂' := min (pt (b + 1)) X / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
                then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0) =
        ∑ y ∈ Rset, (ArithmeticFunction.liouville y.1 : ℝ) * (moebius y.2.1 : ℝ) * F_J (m * (y.1 * y.2.1 * y.2.2) - h) := by
      dsimp only [Rset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_biUnion]
        · refine sum_congr rfl fun d _ => ?_
          rw [Finset.sum_image (fun a _ c _ h => by injection h with _ h1; injection h1)]
          rw [Finset.sum_filter, Finset.mul_sum]
          refine sum_congr rfl fun r _ => ?_
          have hmul : (m * s * d) * r = m * (s * d * r) := by ring
          rw [hmul]; dsimp only [F_J]
          by_cases h1 : r.Coprime h ∧ ∀ p ∈ P₁, ¬ p ∣ r
          · rw [ite_eq_left h1]
            by_cases h2 : (∀ p ∈ g_sm, ¬ p ∣ m * (s * d * r) - h) ∧
                ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (m * (s * d * r) - h)) ∧
                 (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (m * (s * d * r) - h)))
            · rw [ite_eq_left ⟨h1.1, h1.2, h2.1, h2.2⟩, ite_eq_left h2]
            · rw [ite_eq_right (fun hc => h2 ⟨hc.2.2.1, hc.2.2.2⟩), ite_eq_right h2]
          · rw [ite_eq_right (fun hc => h1 ⟨hc.1, hc.2.1⟩), ite_eq_right h1]; ring
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases mem_image.mp hy1 with ⟨_, _, rfl⟩; rcases mem_image.mp hy2 with ⟨_, _, h⟩
          injection h with _ h1; injection h1 with h2 _; exact hne h2.symm
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_image.mp hy1' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_image.mp hy2' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    rw [hL, hR]; congr 1
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.smoothPart z x.1, x.2, ChowlaCore.roughPart z x.1 / x.2))
      (fun y => (y.1 * y.2.1 * y.2.2, y.2.1))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      rcases mem_filter.mp hn with ⟨hnBox, hn_cop, hs_good, hr_gt⟩
      rcases mem_filter.mp hnBox with ⟨hnI, hnh⟩
      rcases mem_Ioc.mp hnI with ⟨hpt_lt, hpt_le⟩
      rcases mem_filter.mp hd with ⟨hd_div, hd_W⟩
      have hn1 : 1 ≤ n := by
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      set s := ChowlaCore.smoothPart z n; set k0 := ChowlaCore.roughPart z n
      have hsk : s * k0 = n := ChowlaCore.smoothPart_mul_roughPart z n hn1
      have hs_sm := hs_good.1; have hk0_rg := ChowlaCore.roughPart_isRough z n
      have hd_k : d ∣ k0 := (Nat.mem_divisors.mp hd_div).1
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_k hk0_rg.1
      set r := k0 / d
      have hdr : d * r = k0 := Nat.mul_div_cancel' hd_k
      have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hk0_rg.1 hd_k) hd_pos
      have hd_rg : ChowlaCore.isRough z d := ⟨hd_pos, fun p hp =>
        hk0_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) hd_k, by have := hk0_rg.1; omega⟩)⟩
      have hr_rg : ChowlaCore.isRough z r := ⟨hr_pos, fun p hp =>
        hk0_rg.2 p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd hd_k), by have := hk0_rg.1; omega⟩)⟩
      have hn_eq : (s * d) * r = n := by calc (s * d) * r = s * (d * r) := by ring
        _ = s * k0 := by rw [hdr]
        _ = n := hsk
      have hr_cop : r.Coprime h := hn_cop.coprime_dvd_left ⟨s * d, by rw [mul_comm, hn_eq]⟩
      have hd_n : d * (s * r) = n := by calc d * (s * r) = (s * d) * r := by ring
        _ = n := hn_eq
      have hd_cop : d.Coprime h := hn_cop.coprime_dvd_left ⟨s * r, hd_n.symm⟩
      have hr_le : r ≤ min (pt (b + 1)) X / (s * d) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos hs_sm.1 hd_pos)]
        rw [mul_comm, hn_eq]; exact le_min hpt_le hnh
      have hr_gt1 : W / d < r := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [mul_comm, hdr]; exact hr_gt)
      have hr_gt2 : pt b / (s * d) < r := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs_sm.1 hd_pos)).mpr (by rw [mul_comm, hn_eq]; exact hpt_lt)
      dsimp only [Rset]
      refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_sm.1, hs_good.2.1⟩, hs_good⟩,
        mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_W⟩, hd_cop, hd_rg⟩,
        mem_image.mpr ⟨r, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hr_le⟩,
          hr_cop, (hrough_iff r hr_pos hr_cop).mp hr_rg⟩, rfl⟩⟩⟩
    · -- Backward map
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d, hd, hy2⟩
      rcases mem_image.mp hy2 with ⟨r, hr, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_good⟩
      rcases mem_filter.mp hd with ⟨hdI, hd_cop, hd_rg⟩
      rcases mem_filter.mp hr with ⟨hrI, hr_cop, hr_P1⟩
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hrI).1)
      have hr_rg := (hrough_iff r hr1 hr_cop).mpr hr_P1
      have hdr_rg : ChowlaCore.isRough z (d * r) := by
        refine ⟨Nat.mul_pos hd_rg.1 hr1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hd_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd_rg.1; omega⟩)
        · exact hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_good.1 hdr_rg
      have hn_eq : s * d * r = s * (d * r) := by ring
      have hr_gt_min := (mem_Ioc.mp hrI).1
      have hr_le_top := (mem_Ioc.mp hrI).2
      have hmax_lt : max (W / d) (pt b / (s * d)) < r := by omega
      have hdr_gt : W < d * r := by
        have := (Nat.div_lt_iff_lt_mul hd_rg.1).mp ((le_max_left _ _).trans_lt hmax_lt)
        linarith
      have hpt_lt : pt b < s * d * r := by
        have := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hs_good.1.1 hd_rg.1)).mp ((le_max_right _ _).trans_lt hmax_lt)
        linarith
      have hpt_le_min : s * d * r ≤ min (pt (b + 1)) X := by
        have := (Nat.le_div_iff_mul_le (Nat.mul_pos hs_good.1.1 hd_rg.1)).mp hr_le_top
        linarith
      dsimp only [Lset]
      refine mem_biUnion.mpr ⟨s * d * r, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpt_lt, hpt_le_min.trans (min_le_left _ _)⟩,
          hpt_le_min.trans (min_le_right _ _)⟩, (hs_good.2.2.1.mul_left hd_cop).mul_left hr_cop,
          by rw [hn_eq, huniq.1]; exact hs_good, by rw [hn_eq, huniq.2]; exact hdr_gt⟩, ?_⟩
      rw [hn_eq, huniq.2]
      exact mem_image.mpr ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right d r, (Nat.mul_pos hd_rg.1 hr1).ne'⟩,
        (mem_Icc.mp hdI).2⟩, rfl⟩
    · -- Left inverse
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      have hn1 : 1 ≤ n := by
        have h1 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      have hd_k : d ∣ ChowlaCore.roughPart z n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hmul : ChowlaCore.smoothPart z n * d * (ChowlaCore.roughPart z n / d) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hd_k, ChowlaCore.smoothPart_mul_roughPart z n hn1]
      simp only [hmul]
    · -- Right inverse
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d, hd, hy2⟩
      rcases mem_image.mp hy2 with ⟨r, hr, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_good⟩
      rcases mem_filter.mp hd with ⟨_, _, hd_rg⟩
      rcases mem_filter.mp hr with ⟨hrI, hr_cop, hr_P1⟩
      have hr1 : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hrI).1)
      have hr_rg := (hrough_iff r hr1 hr_cop).mpr hr_P1
      have hdr_rg : ChowlaCore.isRough z (d * r) := by
        refine ⟨Nat.mul_pos hd_rg.1 hr1, fun p hp => ?_⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        rcases hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp) with h1 | h2
        · exact hd_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h1, by have := hd_rg.1; omega⟩)
        · exact hr_rg.2 p (Nat.mem_primeFactors.mpr ⟨hpr, h2, by omega⟩)
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_good.1 hdr_rg
      have hn_eq : s * d * r = s * (d * r) := by ring
      simp only [hn_eq, huniq.1, huniq.2, Nat.mul_div_cancel_left r hd_rg.1]
    · -- Term equality
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n, hn, hx1⟩
      rcases mem_image.mp hx1 with ⟨d, hd, rfl⟩
      have hn1 : 1 ≤ n := by
        have h1 := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hn).1).1).1
        have : W ≤ pt b := (ChowlaBoxRamare.geomPt_zero W κ).symm.le.trans (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le b))
        omega
      have hd_k : d ∣ ChowlaCore.roughPart z n := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
      have hmul : ChowlaCore.smoothPart z n * d * (ChowlaCore.roughPart z n / d) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hd_k, ChowlaCore.smoothPart_mul_roughPart z n hn1]
      simp only [hmul]
  -- Now swap sums: outer m ∈ Ioc W (2*W), s, d, inner b ∈ range K with m ≤ uT b
  have hrewrite :
      (∑ b ∈ range K, ∑ m ∈ Ioc W (uT b), ∑ n ∈ Ibox b, α₀ m * β_raw n * F_J (m * n - h)) =
      -(∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (moebius m : ℝ) * (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
            ∑ b ∈ (range K).filter (fun b => m ≤ uT b),
              let N₂' := min (pt (b + 1)) X / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
                then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0) := by
    rw [sum_congr rfl fun b hb => sum_congr rfl fun m hm => hinner_eq b hb m hm]
    simp_rw [Finset.sum_neg_distrib]
    congr 1
    -- Extend m ∈ Ioc W (uT b) to m ∈ Ioc W (2 * W) with indicator m ≤ uT b
    have hext : ∀ b ∈ range K,
        (∑ m ∈ Ioc W (uT b), α₀ m *
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
              let N₂' := min (pt (b + 1)) X / (s * d)
              let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
              ∑ r ∈ Ioc N₁' N₂',
                if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                   ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                    (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
                then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0) =
        ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
          if m ≤ uT b then
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              (moebius m : ℝ) * (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
                let N₂' := min (pt (b + 1)) X / (s * d)
                let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
                ∑ r ∈ Ioc N₁' N₂',
                  if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                     ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                      (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
                  then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0
          else 0 := by
      intro b hb
      have hsub : Ioc W (uT b) ⊆ Ioc W (2 * W) := fun m hm =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, (mem_Ioc.mp hm).2.trans (huT_lt b (mem_range.mp hb)).le⟩
      rw [Finset.sum_filter]
      rw [← Finset.sum_subset hsub]
      · refine sum_congr rfl fun m hm => ?_
        have hle : m ≤ uT b := (mem_Ioc.mp hm).2
        dsimp only [α₀]
        by_cases hc : m.Coprime h ∧ ChowlaCore.isRough z m
        · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hle, Finset.mul_sum]
          refine sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine sum_congr rfl fun d _ => by ring
        · simp [hc]
      · intro m hm hnot
        have hgt : ¬ m ≤ uT b := by simp only [mem_Ioc] at hm hnot; omega
        simp [hgt]
    rw [sum_congr rfl hext, Finset.sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_filter]
    have hsw : ∀ (G : ℕ → ℕ → ℕ → ℝ),
        (∑ b ∈ (range K).filter (fun b => m ≤ uT b),
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), G b s d) =
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ b ∈ (range K).filter (fun b => m ≤ uT b), G b s d := by
      intro G; rw [Finset.sum_comm]; refine sum_congr rfl fun s _ => Finset.sum_comm
    rw [hsw]
    refine sum_congr rfl fun s _ => sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
  -- Bound each (m, s, d) using hTypeI + exact telescoping in b!
  rw [hrewrite, abs_neg]
  have hper_msd :
      ∀ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
      ∀ s ∈ (Icc 1 S₀).filter isGoodS,
      ∀ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        |(moebius m : ℝ) * (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ) *
          ∑ b ∈ (range K).filter (fun b => m ≤ uT b),
            let N₂' := min (pt (b + 1)) X / (s * d)
            let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
            ∑ r ∈ Ioc N₁' N₂',
              if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ (m * s * d) * r - h) ∧
                 ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j ((m * s * d) * r - h)))
              then (ArithmeticFunction.liouville ((m * s * d) * r - h) : ℝ) else 0| ≤
          ((X : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t + (K : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
    intro m hm s hs d hd
    rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_rg⟩
    rcases mem_filter.mp hs with ⟨hsI, hs_sm, _, hs_cop, _, _⟩
    rcases mem_filter.mp hd with ⟨hdI, hd_cop, hd_rg⟩
    have hμ1 : |(moebius m : ℝ) * (ArithmeticFunction.liouville s : ℝ) * (moebius d : ℝ)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      have a1 : |(moebius m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
      have a2 : |(ArithmeticFunction.liouville s : ℝ)| ≤ 1 := ChowlaLiouvilleTypeI.abs_liouville_real_le_one s
      have a3 : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have h12 : |(moebius m : ℝ)| * |(ArithmeticFunction.liouville s : ℝ)| ≤ 1 := by nlinarith [abs_nonneg (moebius m : ℝ), abs_nonneg (ArithmeticFunction.liouville s : ℝ)]
      nlinarith [abs_nonneg (moebius d : ℝ), mul_nonneg (abs_nonneg (moebius m : ℝ)) (abs_nonneg (ArithmeticFunction.liouville s : ℝ))]
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hμ1 (abs_nonneg _)).trans ?_
    rw [one_mul]
    set q := m * s * d
    have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hm_rg.1 hs_sm.1) hd_rg.1
    have hq_cop : q.Coprime h := (hm_cop.mul_left hs_cop).mul_left hd_cop
    have hq_le : (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) := by
      have hnat : q ≤ (2 * W) * S₀ * W :=
        Nat.mul_le_mul (Nat.mul_le_mul (mem_Ioc.mp hmI).2 (mem_Icc.mp hsI).2) (mem_Icc.mp hdI).2
      exact (Nat.cast_le.mpr hnat).trans hprod_le
    -- Apply hTypeI per b
    have hper_b : ∀ b ∈ (range K).filter (fun b => m ≤ uT b),
        |let N₂' := min (pt (b + 1)) X / (s * d)
         let N₁' := min (max (W / d) (pt b / (s * d))) N₂'
         ∑ r ∈ Ioc N₁' N₂',
           if r.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ r) ∧ (∀ p ∈ g_sm, ¬ p ∣ q * r - h) ∧
              ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * r - h)) ∧
               (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * r - h)))
           then (ArithmeticFunction.liouville (q * r - h) : ℝ) else 0| ≤
        (((min (pt (b + 1)) ((X - 1) / m) / (s * d) - min (pt b) ((X - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t +
          (X : ℝ) ^ (85 / 100 : ℝ) := by
      intro b hb
      rcases mem_filter.mp hb with ⟨hbK, hmu⟩
      set N₂' := min (pt (b + 1)) X / (s * d)
      set N₁' := min (max (W / d) (pt b / (s * d))) N₂'
      have hprod_lt : m * pt (b + 1) < X :=
        (Nat.mul_le_mul_right _ hmu).trans_lt (huT_prod b (mem_range.mp hbK))
      have hqN₂ : q * N₂' < X := by
        have h1 : (s * d) * N₂' ≤ pt (b + 1) :=
          (Nat.mul_div_le (min (pt (b + 1)) X) (s * d)).trans (min_le_left _ _)
        calc q * N₂' = m * ((s * d) * N₂') := by dsimp [q]; ring
          _ ≤ m * pt (b + 1) := Nat.mul_le_mul_left m h1
          _ < X := hprod_lt
      have hbd := hTypeI q N₁' N₂' hq1 hq_cop hq_le (min_le_right _ _) hqN₂
      have hpt1_le : pt (b + 1) ≤ (X - 1) / m := by
        rw [Nat.le_div_iff_mul_le hm_rg.1]; rw [mul_comm]; omega
      have hpt0_le : pt b ≤ (X - 1) / m :=
        (ChowlaBoxRamare.geomPt_mono hκ (Nat.le_succ b)).trans hpt1_le
      have hmin1 : min (pt (b + 1)) ((X - 1) / m) = pt (b + 1) := min_eq_left hpt1_le
      have hmin0 : min (pt b) ((X - 1) / m) = pt b := min_eq_left hpt0_le
      have hdiff_le : N₂' - N₁' ≤ min (pt (b + 1)) ((X - 1) / m) / (s * d) - min (pt b) ((X - 1) / m) / (s * d) := by
        rw [hmin1, hmin0]
        have hN₂_le : N₂' ≤ pt (b + 1) / (s * d) := Nat.div_le_div_right (min_le_left _ _)
        by_cases hcmp : max (W / d) (pt b / (s * d)) ≤ N₂'
        · have hN₁_eq : N₁' = max (W / d) (pt b / (s * d)) := min_eq_left hcmp
          have hge : pt b / (s * d) ≤ N₁' := hN₁_eq ▸ le_max_right _ _
          omega
        · have hN₁_eq : N₁' = N₂' := min_eq_right (by omega)
          omega
      have hdiv_le : ((N₂' - N₁' : ℕ) : ℝ) / L ^ A_t ≤
          (((min (pt (b + 1)) ((X - 1) / m) / (s * d) - min (pt b) ((X - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdiff_le) (Real.rpow_nonneg hL_nn A_t)
      linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hper_b).trans ?_)
    rw [Finset.sum_add_distrib]
    have htele :
        (∑ b ∈ (range K).filter (fun b => m ≤ uT b),
          (((min (pt (b + 1)) ((X - 1) / m) / (s * d) - min (pt b) ((X - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t) ≤
        ((X : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun b => (((min (pt (b + 1)) ((X - 1) / m) / (s * d) - min (pt b) ((X - 1) / m) / (s * d) : ℕ) : ℝ)) / L ^ A_t)
        (filter_subset (fun b => m ≤ uT b) (range K))
        (fun _ _ _ => div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL_nn A_t))
      refine hsub.trans ?_
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hL_nn A_t)
      let a_seq : ℕ → ℕ := fun b => min (pt b) ((X - 1) / m) / (s * d)
      have ha_mono : ∀ b, a_seq b ≤ a_seq (b + 1) := fun b =>
        Nat.div_le_div_right (min_le_min_right _ (ChowlaBoxRamare.geomPt_mono hκ (Nat.le_succ b)))
      have hsum_nat_all : ∀ n : ℕ, ∑ b ∈ range n, (a_seq (b + 1) - a_seq b) = a_seq n - a_seq 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have h0n : a_seq 0 ≤ a_seq n :=
            Nat.div_le_div_right (min_le_min_right _ (ChowlaBoxRamare.geomPt_mono hκ (Nat.zero_le n)))
          have hnn1 := ha_mono n
          omega
      have hsum_nat := hsum_nat_all K
      have hcast_sum : (∑ b ∈ range K, ((a_seq (b + 1) - a_seq b : ℕ) : ℝ)) = ((a_seq K - a_seq 0 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hsum_nat]
      rw [hcast_sum]
      have haK_le : a_seq K ≤ X / q := by
        dsimp [a_seq, q]
        have h1 : min (pt K) ((X - 1) / m) ≤ X / m := (min_le_right _ _).trans (Nat.div_le_div_right (Nat.sub_le X 1))
        calc min (pt K) ((X - 1) / m) / (s * d) ≤ (X / m) / (s * d) := Nat.div_le_div_right h1
          _ = X / (m * (s * d)) := Nat.div_div_eq_div_mul X m (s * d)
          _ = X / (m * s * d) := by rw [mul_assoc]
      have hdiv_q : ((a_seq K - a_seq 0 : ℕ) : ℝ) ≤ (X : ℝ) / (q : ℝ) := by
        have hle : a_seq K - a_seq 0 ≤ X / q := (Nat.sub_le _ _).trans haK_le
        calc ((a_seq K - a_seq 0 : ℕ) : ℝ) ≤ ((X / q : ℕ) : ℝ) := by exact_mod_cast hle
          _ ≤ (X : ℝ) / (q : ℝ) := (le_div_iff₀ (Nat.cast_pos.mpr hq1)).mpr (by exact_mod_cast Nat.div_mul_le_self X q)
      simpa only [q, Nat.cast_mul] using hdiv_q
    have herr_K :
        (∑ _b ∈ (range K).filter (fun b => m ≤ uT b), (X : ℝ) ^ (85 / 100 : ℝ)) ≤
        (K : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
      simp only [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (by simp)
    linarith
  -- Sum hper_msd over m, s, d
  have hsum_all := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun s hs =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => hper_msd m hm s hs d hd)))
  simp_rw [Finset.sum_add_distrib] at hsum_all
  have hpart1 :
      (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ((X : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t) ≤
      (X : ℝ) * (1 + L) ^ 3 / L ^ A_t := by
    have hfac :
        (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
          ∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            ((X : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t) =
        ((X : ℝ) / L ^ A_t) *
          (∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m), (1 : ℝ) / (m : ℝ)) *
          (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
          (∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ)) := by
      calc ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
            ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
              ((X : ℝ) / ((m : ℝ) * (s : ℝ) * (d : ℝ))) / L ^ A_t
          = ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
            ∑ s ∈ (Icc 1 S₀).filter isGoodS,
              (((X : ℝ) / L ^ A_t) * ((1 : ℝ) / (m : ℝ)) * ((1 : ℝ) / (s : ℝ))) *
                ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ) :=
            sum_congr rfl fun m _ => sum_congr rfl fun s _ => by
              rw [Finset.mul_sum]; exact sum_congr rfl fun d _ => by ring
        _ = ∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
              (((X : ℝ) / L ^ A_t) * ((1 : ℝ) / (m : ℝ)) *
                ∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
                ∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ) :=
            sum_congr rfl fun m _ => by
              rw [← Finset.sum_mul]; congr 1
              rw [Finset.mul_sum]
        _ = _ := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]; congr 2
            rw [Finset.mul_sum]
    rw [hfac]
    have hharm : ∀ N : ℕ, 1 ≤ N → N ≤ H → ∀ S : Finset ℕ, S ⊆ Icc 1 N →
        ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ 1 + L := fun N hN1 hNH S hS => by
      calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity
        _ ≤ 1 + Real.log (N : ℝ) := ChowlaCore.harmonic_sum_le N hN1
        _ ≤ 1 + L := by
            have := Real.log_le_log (Nat.cast_pos.mpr hN1) (by exact_mod_cast hNH : (N : ℝ) ≤ (H : ℝ))
            linarith
    have h1 := hharm (2 * W) (by omega) h2W_le_H
      ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)) (fun m hm => by
      have := mem_Ioc.mp (mem_filter.mp hm).1; exact mem_Icc.mpr ⟨by omega, this.2⟩)
    have h2 := hharm S₀ hS₀ hS₀_le_H ((Icc 1 S₀).filter isGoodS) (filter_subset _ _)
    have h3 := hharm W hW (by omega) ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)) (filter_subset _ _)
    have hnn : ∀ S : Finset ℕ, 0 ≤ ∑ n ∈ S, (1 : ℝ) / (n : ℝ) := fun S => sum_nonneg fun _ _ => by positivity
    have hprod3 : _ ≤ (1 + L) ^ 3 :=
      calc _ ≤ ((1 + L) * (1 + L)) * (1 + L) :=
            mul_le_mul (mul_le_mul h1 h2 (hnn _) (by positivity)) h3 (hnn _) (by positivity)
        _ = (1 + L) ^ 3 := by ring
    calc ((X : ℝ) / L ^ A_t) * _ * _ * _
        = ((X : ℝ) / L ^ A_t) * ((∑ m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m), (1 : ℝ) / (m : ℝ)) *
            (∑ s ∈ (Icc 1 S₀).filter isGoodS, (1 : ℝ) / (s : ℝ)) *
            (∑ d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d), (1 : ℝ) / (d : ℝ))) := by ring
      _ ≤ ((X : ℝ) / L ^ A_t) * (1 + L) ^ 3 :=
          mul_le_mul_of_nonneg_left hprod3 (div_nonneg (Nat.cast_nonneg X) (Real.rpow_nonneg hL_nn A_t))
      _ = (X : ℝ) * (1 + L) ^ 3 / L ^ A_t := by ring
  have hpart2 :
      (∑ _m ∈ (Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m),
        ∑ _s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ _d ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (K : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ)) ≤
      (K : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) := by
    simp only [sum_const, nsmul_eq_mul]
    have hc1 : (((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) ≤ ((2 * W : ℕ) : ℝ) := by
      have hle : ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card ≤ (Ioc W (2 * W)).card := card_filter_le _ _
      rw [Nat.card_Ioc] at hle
      exact_mod_cast (show ((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card ≤ 2 * W by omega)
    have hc2 : (((Icc 1 S₀).filter isGoodS).card : ℝ) ≤ (S₀ : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hc3 : (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast (card_filter_le _ _).trans (by simp [Nat.card_Icc])
    have hprod_c :
        (((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) *
        ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
          (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ)) ≤
        (((2 * W) * S₀ * W : ℕ) : ℝ) := by
      push_cast at hc1 ⊢
      calc _ ≤ (2 * (W : ℝ)) * ((S₀ : ℝ) * (W : ℝ)) :=
            mul_le_mul hc1 (mul_le_mul hc2 hc3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity) (by positivity)
        _ = 2 * (W : ℝ) * (S₀ : ℝ) * (W : ℝ) := by ring
    have hXpos : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
    calc _ = (K : ℝ) * (((((Ioc W (2 * W)).filter (fun m => m.Coprime h ∧ ChowlaCore.isRough z m)).card : ℝ) *
              ((((Icc 1 S₀).filter isGoodS).card : ℝ) *
                (((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).card : ℝ))) * (X : ℝ) ^ (85 / 100 : ℝ)) := by ring
      _ ≤ (K : ℝ) * ((((2 * W) * S₀ * W : ℕ) : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_c (by positivity)) (Nat.cast_nonneg K)
      _ ≤ (K : ℝ) * ((X : ℝ) ^ (3 / 50 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (Nat.cast_nonneg K)
      _ = (K : ℝ) * (X : ℝ) ^ (91 / 100 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 2; norm_num
  linarith

end CU
end
