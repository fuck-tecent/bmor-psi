import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
open Finset ArithmeticFunction ChowlaLiouvilleTop
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section

namespace CU

-- Adapted from ChowlaTypicalLiouvilleCancellation.lean, lines 16413–16960.
-- The endpoint X is independent of h, and the weight is evaluated at x - h.

/-- Vaughan decomposition for a shifted weight on the positive integers below X.
The smooth factor is s and the rough factor is d₁ * d₂ * m in Type I,
or m * k with n = s * k in Type II. -/
lemma vaughan_smooth_rough_split {X h z S₀ W : ℕ} (hX : 1 ≤ X) (hh : 1 ≤ h) (hhX : h ≤ X) (hW : 1 ≤ W)
    (g_sm : Finset ℕ) (hg_sm : ∀ p ∈ g_sm, p.Prime ∧ p ≤ z)
    (Qs : ℕ → Prop) [DecidablePred Qs]
    (F : ℕ → ℝ) :
    let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
    let isGoodS : ℕ → Prop := fun s =>
      ChowlaCore.isSmooth z s ∧ s ≤ S₀ ∧ s.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ s) ∧ Qs s
    let α₀ : ℕ → ℝ := fun m => if m.Coprime h ∧ ChowlaCore.isRough z m then (moebius m : ℝ) else 0
    let β_raw : ℕ → ℝ := fun n =>
      if n.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z n) ∧ W < ChowlaCore.roughPart z n then
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n) : ℝ) *
          (-(∑ d ∈ (ChowlaCore.roughPart z n).divisors, if d ≤ W then (moebius d : ℝ) else 0))
      else 0
    (∑ n' ∈ (Ioo 0 X).filter (fun n' =>
        n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
        ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n'),
      (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) * (moebius (ChowlaCore.roughPart z n') : ℝ) * F (n' - h)) =
    -(∑ s ∈ (Icc 1 S₀).filter isGoodS,
        ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
        ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          (ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
            ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
              if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
                F ((s * d₁ * d₂) * m - h)
              else 0) +
    (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X,
      if m * n < X then α₀ m * β_raw n * F (m * n - h) else 0) := by
  intro P₁ isGoodS α₀ β_raw
  -- For positive r coprime to h, it suffices to avoid the primes in P₁.
  have hrough_iff : ∀ r : ℕ, 1 ≤ r → r.Coprime h →
      (ChowlaCore.isRough z r ↔ ∀ p ∈ P₁, ¬ p ∣ r) := by
    intro r hr1 hrcop
    constructor
    · intro hr p hp hpr
      rcases mem_filter.mp hp with ⟨hI, hprime, _⟩
      have hpf : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hpr, by omega⟩
      have hgt := hr.2 p hpf
      have hle := (mem_Icc.mp hI).2
      omega
    · intro hall
      refine ⟨hr1, fun p hp => ?_⟩
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpr := Nat.dvd_of_mem_primeFactors hp
      by_contra hle; push Not at hle
      have hph : p.Coprime h := hrcop.coprime_dvd_left hpr
      exact hall p (mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le, hle⟩, hprime, hph⟩) hpr
  have rough_dvd {a b : ℕ} (hb : ChowlaCore.isRough z b) (hab : a ∣ b) :
      ChowlaCore.isRough z a :=
    ⟨Nat.pos_of_dvd_of_pos hab hb.1,
      fun p hp => hb.2 p (Nat.primeFactors_mono hab (Nat.ne_of_gt hb.1) hp)⟩
  have rough_mul {a b : ℕ} (ha : ChowlaCore.isRough z a) (hb : ChowlaCore.isRough z b) :
      ChowlaCore.isRough z (a * b) := by
    refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp => ?_⟩
    rw [Nat.primeFactors_mul (Nat.ne_of_gt ha.1) (Nat.ne_of_gt hb.1)] at hp
    exact (mem_union.mp hp).elim (ha.2 p) (hb.2 p)
  set DomN := (Ioo 0 X).filter (fun n' =>
    n'.Coprime h ∧ (∀ p ∈ g_sm, ¬ p ∣ n') ∧ Qs (ChowlaCore.smoothPart z n') ∧
    ChowlaCore.smoothPart z n' ≤ S₀ ∧ W < ChowlaCore.roughPart z n')
  -- A rough factor cannot introduce a forbidden small prime.
  have product_mem {n s r : ℕ} (hn : n = s * r) (hs : isGoodS s)
      (hr : ChowlaCore.isRough z r) (hnX : n < X) (hcop : n.Coprime h) (hW' : W < r) :
      n ∈ DomN := by
    subst n
    have huniq := ChowlaCore.smoothPart_roughPart_unique hs.1 hr
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨Nat.mul_pos hs.1.1 hr.1, hnX⟩, hcop, ?_, ?_⟩
    · intro p hp hd
      obtain ⟨hp', hpz⟩ := hg_sm p hp
      rcases hp'.dvd_mul.mp hd with hps | hpr
      · exact hs.2.2.2.1 p hp hps
      · exact (not_lt_of_ge hpz) (hr.2 p (Nat.mem_primeFactors.mpr ⟨hp', hpr, Nat.ne_of_gt hr.1⟩))
    · rw [huniq.1, huniq.2]
      exact ⟨hs.2.2.2.2, hs.2.1, hW'⟩
  -- Insert the exact Vaughan identity for the rough part.
  have hstep1 :
      (∑ n' ∈ DomN,
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) * (moebius (ChowlaCore.roughPart z n') : ℝ) * F (n' - h)) =
      -(∑ n' ∈ DomN,
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
            if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (n' - h)) +
      (∑ n' ∈ DomN,
        (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
          (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
            if W < c ∧ W < ChowlaCore.roughPart z n' / c then
              (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
                (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
            else 0) * F (n' - h)) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun n' hn' => ?_
    rcases mem_filter.mp hn' with ⟨hI, _, _, _, _, hr_gt⟩
    rw [ChowlaCore.vaughan_exact_on_gt W (ChowlaCore.roughPart z n') hr_gt]
    have hc_ne1 :
        (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
          if W < c ∧ W < ChowlaCore.roughPart z n' / c then
            ((if c = 1 then (1 : ℝ) else 0) - ∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0) *
              (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
          else 0) =
        ∑ c ∈ (ChowlaCore.roughPart z n').divisors,
          if W < c ∧ W < ChowlaCore.roughPart z n' / c then
            (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
              (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
          else 0 := by
      refine sum_congr rfl fun c _ => ?_
      by_cases hc : W < c ∧ W < ChowlaCore.roughPart z n' / c
      · have hne1 : c ≠ 1 := by omega
        rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hne1, zero_sub]
      · rw [ite_eq_right hc, ite_eq_right hc]
    rw [hc_ne1]; ring
  rw [hstep1]
  congr 1
  · -- Part A: Type I bijection (n', d₁, d₂) ↔ (s, d₁, d₂, m)
    congr 1
    -- Rewrite LHS as sum over 4-tuples (s, d₁, d₂, m) via Finset.sum_nbij'
    let Lset : Finset (ℕ × ℕ × ℕ) :=
      (DomN.biUnion fun n' =>
        ((ChowlaCore.roughPart z n').divisors.filter (fun d₁ => d₁ ≤ W)).biUnion fun d₁ =>
          (((ChowlaCore.roughPart z n') / d₁).divisors.filter (fun d₂ => d₂ ≤ W)).image fun d₂ =>
            (n', d₁, d₂))
    let Rset : Finset (ℕ × ℕ × ℕ × ℕ) :=
      (((Icc 1 S₀).filter isGoodS).biUnion fun s =>
        ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d₁ =>
          ((Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d)).biUnion fun d₂ =>
            ((Ioc 0 ((X - 1) / (s * d₁ * d₂))).filter
              (fun m => m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m)).image fun m =>
                (s, d₁, d₂, m))
    have hL_eq :
        (∑ n' ∈ DomN,
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
              if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (n' - h)) =
        ∑ x ∈ Lset,
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z x.1) : ℝ) * (moebius x.2.1 : ℝ) * (moebius x.2.2 : ℝ) * F (x.1 - h) := by
      dsimp only [Lset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_biUnion]
        · have h1 :
              (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
                (∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors, ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
                  if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) * F (n' - h) =
              ∑ d₁ ∈ (ChowlaCore.roughPart z n').divisors.filter (fun d₁ => d₁ ≤ W),
                ∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors.filter (fun d₂ => d₂ ≤ W),
                  (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) * F (n' - h) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
            refine sum_congr rfl fun d₁ _ => ?_
            by_cases hd₁ : d₁ ≤ W
            · rw [ite_eq_left hd₁, Finset.mul_sum, Finset.sum_mul, Finset.sum_filter]
              refine sum_congr rfl fun d₂ _ => ?_
              by_cases hd₂ : d₂ ≤ W
              · rw [ite_eq_left ⟨hd₁, hd₂⟩, ite_eq_left hd₂]; ring
              · rw [ite_eq_right (fun hc => hd₂ hc.2), ite_eq_right hd₂]; ring
            · rw [ite_eq_right hd₁]
              have h0 : (∑ d₂ ∈ ((ChowlaCore.roughPart z n') / d₁).divisors,
                  if d₁ ≤ W ∧ d₂ ≤ W then (moebius d₁ : ℝ) * (moebius d₂ : ℝ) else 0) = 0 :=
                sum_eq_zero fun _ _ => ite_eq_right fun hc => hd₁ hc.1
              rw [h0]; ring
          rw [h1]
          refine sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => by injection h with _ h'; injection h')]
        · intro d₁ _ d₁' _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases mem_image.mp hx2 with ⟨_, _, h⟩
          injection h with _ h'; injection h' with h1 _; exact hne h1.symm
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩; rcases mem_image.mp hx1' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩; rcases mem_image.mp hx2' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR_eq :
        (∑ s ∈ (Icc 1 S₀).filter isGoodS,
          ∑ d₁ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
          ∑ d₂ ∈ (Icc 1 W).filter (fun d => d.Coprime h ∧ ChowlaCore.isRough z d),
            (ArithmeticFunction.liouville s : ℝ) * (moebius d₁ : ℝ) * (moebius d₂ : ℝ) *
              ∑ m ∈ Ioc 0 ((X - 1) / (s * d₁ * d₂)),
                if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧ W < d₁ * d₂ * m then
                  F ((s * d₁ * d₂) * m - h)
                else 0) =
        ∑ y ∈ Rset,
          (ArithmeticFunction.liouville y.1 : ℝ) * (moebius y.2.1 : ℝ) * (moebius y.2.2.1 : ℝ) * F ((y.1 * y.2.1 * y.2.2.1) * y.2.2.2 - h) := by
      dsimp only [Rset]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun s _ => ?_
        rw [Finset.sum_biUnion]
        · refine sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_biUnion]
          · refine sum_congr rfl fun d₂ _ => ?_
            rw [Finset.sum_image (fun a _ b _ h => by injection h with _ h1; injection h1 with _ h2; injection h2)]
            rw [Finset.sum_filter, Finset.mul_sum]
            refine sum_congr rfl fun m _ => by split_ifs <;> ring
          · intro d₂ _ d₂' _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
            rcases mem_image.mp hy1 with ⟨_, _, rfl⟩; rcases mem_image.mp hy2 with ⟨_, _, h⟩
            injection h with _ h1; injection h1 with _ h2; injection h2 with h3 _; exact hne h3.symm
        · intro d₁ _ d₁' _ hne
          dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
          rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_image.mp hy1' with ⟨_, _, rfl⟩
          rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_image.mp hy2' with ⟨_, _, h⟩
          injection h with _ h1; injection h1 with h2 _; exact hne h2.symm
      · intro s₁ _ s₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro y hy1 hy2
        rcases mem_biUnion.mp hy1 with ⟨_, _, hy1'⟩; rcases mem_biUnion.mp hy1' with ⟨_, _, hy1''⟩
        rcases mem_image.mp hy1'' with ⟨_, _, rfl⟩
        rcases mem_biUnion.mp hy2 with ⟨_, _, hy2'⟩; rcases mem_biUnion.mp hy2' with ⟨_, _, hy2''⟩
        rcases mem_image.mp hy2'' with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    rw [hL_eq, hR_eq]
    -- Both the inverse map and the equality of weights use this reconstruction.
    have recover (x : ℕ × ℕ × ℕ) (hx : x ∈ Lset) :
        ChowlaCore.smoothPart z x.1 * x.2.1 * x.2.2 *
          (ChowlaCore.roughPart z x.1 / x.2.1 / x.2.2) = x.1 := by
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_biUnion.mp hx1 with ⟨d₁, hd₁, hx2⟩
      rcases mem_image.mp hx2 with ⟨d₂, hd₂, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hd₁_r : d₁ ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1
      have hd₂_rd : d₂ ∣ ChowlaCore.roughPart z n' / d₁ := (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
      dsimp only
      rw [mul_assoc _ d₂, Nat.mul_div_cancel' hd₂_rd, mul_assoc, Nat.mul_div_cancel' hd₁_r]
      exact ChowlaCore.smoothPart_mul_roughPart z n' hn1
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.smoothPart z x.1, x.2.1, x.2.2, (ChowlaCore.roughPart z x.1 / x.2.1) / x.2.2))
      (fun y => (y.1 * y.2.1 * y.2.2.1 * y.2.2.2, y.2.1, y.2.2.1))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map lands in Rset
      intro x hx
      dsimp only [Lset] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_biUnion.mp hx1 with ⟨d₁, hd₁, hx2⟩
      rcases mem_image.mp hx2 with ⟨d₂, hd₂, rfl⟩
      rcases mem_filter.mp hn' with ⟨hI, hcop_n', hnd_n', hQs, hs_le, hr_gt⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp hI).1
      have hnlt : n' < X := (mem_Ioo.mp hI).2
      set s := ChowlaCore.smoothPart z n'
      set r := ChowlaCore.roughPart z n'
      have hsr : s * r = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      have hs_sm : ChowlaCore.isSmooth z s := ChowlaCore.smoothPart_isSmooth z n'
      have hr_rg : ChowlaCore.isRough z r := ChowlaCore.roughPart_isRough z n'
      have hs_cop : s.Coprime h := hcop_n'.coprime_dvd_left ⟨r, hsr.symm⟩
      have hr_cop : r.Coprime h := hcop_n'.coprime_dvd_left ⟨s, by rw [mul_comm, hsr]⟩
      rcases mem_filter.mp hd₁ with ⟨hd₁_div, hd₁_W⟩
      rcases mem_filter.mp hd₂ with ⟨hd₂_div, hd₂_W⟩
      have hd₁_r : d₁ ∣ r := (Nat.mem_divisors.mp hd₁_div).1
      have hd₂_rd : d₂ ∣ r / d₁ := (Nat.mem_divisors.mp hd₂_div).1
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hd₁_r hr_rg.1
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_dvd_of_pos hd₂_rd (Nat.div_pos (Nat.le_of_dvd hr_rg.1 hd₁_r) hd₁_pos)
      set m := (r / d₁) / d₂
      have hm_eq : d₁ * d₂ * m = r := by
        calc d₁ * d₂ * m = d₁ * (d₂ * ((r / d₁) / d₂)) := by ring
          _ = d₁ * (r / d₁) := by rw [Nat.mul_div_cancel' hd₂_rd]
          _ = r := Nat.mul_div_cancel' hd₁_r
      have hd₁_rg := rough_dvd hr_rg hd₁_r
      have hd₂_rg := rough_dvd hr_rg (dvd_trans hd₂_rd (Nat.div_dvd_of_dvd hd₁_r))
      have hm_r : m ∣ r := ⟨d₁ * d₂, by rw [mul_comm, hm_eq]⟩
      have hm_rg := rough_dvd hr_rg hm_r
      have hm_cop := hr_cop.coprime_dvd_left hm_r
      have hs_good : isGoodS s := ⟨hs_sm, hs_le, hs_cop,
        fun p hp hps => hnd_n' p hp (dvd_trans hps ⟨r, hsr.symm⟩), hQs⟩
      have hm_le : m ≤ (X - 1) / (s * d₁ * d₂) := by
        rw [Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos hs_sm.1 hd₁_pos) hd₂_pos)]
        have hprod : m * (s * d₁ * d₂) = n' := by calc m * (s * d₁ * d₂) = s * (d₁ * d₂ * m) := by ring
          _ = s * r := by rw [hm_eq]
          _ = n' := hsr
        rw [hprod]
        exact (Nat.le_sub_iff_add_le hX).mpr hnlt
      dsimp only [Rset]
      refine mem_biUnion.mpr ⟨s, mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_sm.1, hs_le⟩, hs_good⟩,
        mem_biUnion.mpr ⟨d₁, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁_pos, hd₁_W⟩, hr_cop.coprime_dvd_left hd₁_r, hd₁_rg⟩,
        mem_biUnion.mpr ⟨d₂, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₂_pos, hd₂_W⟩,
            hr_cop.coprime_dvd_left (dvd_trans hd₂_rd (Nat.div_dvd_of_dvd hd₁_r)), hd₂_rg⟩,
        mem_image.mpr ⟨m, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm_rg.1, hm_le⟩,
            hm_cop, (hrough_iff m hm_rg.1 hm_cop).mp hm_rg, hm_eq.symm ▸ hr_gt⟩, rfl⟩⟩⟩⟩
    · -- Backward map lands in Lset
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d₁, hd₁, hy2⟩
      rcases mem_biUnion.mp hy2 with ⟨d₂, hd₂, hy3⟩
      rcases mem_image.mp hy3 with ⟨m, hm, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_good⟩
      have hs_sm := hs_good.1
      have hs_cop := hs_good.2.2.1
      rcases mem_filter.mp hd₁ with ⟨hd₁I, hd₁_cop, hd₁_rg⟩
      rcases mem_filter.mp hd₂ with ⟨hd₂I, hd₂_cop, hd₂_rg⟩
      rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_P1, hr_gt⟩
      have hm1 : 1 ≤ m := (mem_Ioc.mp hmI).1
      have hm_rg : ChowlaCore.isRough z m := (hrough_iff m hm1 hm_cop).mpr hm_P1
      set r := d₁ * d₂ * m
      have hr_rg : ChowlaCore.isRough z r := rough_mul (rough_mul hd₁_rg hd₂_rg) hm_rg
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hr_rg
      have hprod_eq : s * d₁ * d₂ * m = s * r := by dsimp [r]; ring
      have hnlt : s * d₁ * d₂ * m < X := by
        have hle := (mem_Ioc.mp hmI).2
        have hmul : m * (s * d₁ * d₂) ≤ X - 1 :=
          (Nat.le_div_iff_mul_le (by have := hs_sm.1; have := hd₁_rg.1; have := hd₂_rg.1; positivity)).mp hle
        rw [mul_comm]
        exact lt_of_le_of_lt hmul (Nat.sub_lt (hh.trans hhX) Nat.one_pos)
      have hn_cop : (s * d₁ * d₂ * m).Coprime h := ((hs_cop.mul_left hd₁_cop).mul_left hd₂_cop).mul_left hm_cop
      have hn_mem := product_mem hprod_eq hs_good hr_rg hnlt hn_cop hr_gt
      have hd₁_r : d₁ ∣ r := ⟨d₂ * m, by dsimp [r]; ring⟩
      have hrd1 : r / d₁ = d₂ * m := by
        have : r = d₁ * (d₂ * m) := by dsimp [r]; ring
        rw [this, Nat.mul_div_cancel_left _ hd₁_rg.1]
      dsimp only [Lset]
      refine mem_biUnion.mpr ⟨s * d₁ * d₂ * m, hn_mem, ?_⟩
      rw [hprod_eq, huniq.2]
      refine mem_biUnion.mpr ⟨d₁, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁_r, by have := hr_rg.1; omega⟩, (mem_Icc.mp hd₁I).2⟩,
        mem_image.mpr ⟨d₂, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨by rw [hrd1]; exact dvd_mul_right d₂ m,
          by rw [hrd1]; have := hd₂_rg.1; positivity⟩, (mem_Icc.mp hd₂I).2⟩, rfl⟩⟩
    · -- Left inverse
      intro x hx
      simp only [recover x hx]
    · -- Right inverse
      intro y hy
      dsimp only [Rset] at hy
      rcases mem_biUnion.mp hy with ⟨s, hs, hy1⟩
      rcases mem_biUnion.mp hy1 with ⟨d₁, hd₁, hy2⟩
      rcases mem_biUnion.mp hy2 with ⟨d₂, hd₂, hy3⟩
      rcases mem_image.mp hy3 with ⟨m, hm, rfl⟩
      rcases mem_filter.mp hs with ⟨_, hs_sm, _, _, _, _⟩
      rcases mem_filter.mp hd₁ with ⟨_, _, hd₁_rg⟩
      rcases mem_filter.mp hd₂ with ⟨_, _, hd₂_rg⟩
      rcases mem_filter.mp hm with ⟨hmI, hm_cop, hm_P1, _⟩
      have hm_rg := (hrough_iff m (mem_Ioc.mp hmI).1 hm_cop).mpr hm_P1
      have hr_rg := rough_mul (rough_mul hd₁_rg hd₂_rg) hm_rg
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hr_rg
      have hprod_eq : s * d₁ * d₂ * m = s * (d₁ * d₂ * m) := by ring
      have hdiv : d₁ * d₂ * m / d₁ / d₂ = m := by
        rw [show d₁ * d₂ * m = d₁ * (d₂ * m) by ring,
          Nat.mul_div_cancel_left _ hd₁_rg.1, Nat.mul_div_cancel_left _ hd₂_rg.1]
      simp only [hprod_eq, huniq.1, huniq.2, hdiv]
    · -- Term equality
      intro x hx
      simp only [recover x hx]
  · -- Part B: Type II bijection (n', c) ↔ (m = roughPart z n' / c, n = smoothPart z n' * c)
    let Lset2 : Finset (ℕ × ℕ) :=
      DomN.biUnion fun n' =>
        ((ChowlaCore.roughPart z n').divisors.filter (fun c => W < c ∧ W < ChowlaCore.roughPart z n' / c)).image
          fun c => (n', c)
    let Rset2 : Finset (ℕ × ℕ) :=
      (Ioc W X ×ˢ Ioc W X).filter (fun mn =>
        mn.1 * mn.2 < X ∧ mn.1.Coprime h ∧ ChowlaCore.isRough z mn.1 ∧
        mn.2.Coprime h ∧ isGoodS (ChowlaCore.smoothPart z mn.2) ∧ W < ChowlaCore.roughPart z mn.2)
    have hL2 :
        (∑ n' ∈ DomN,
          (ArithmeticFunction.liouville (ChowlaCore.smoothPart z n') : ℝ) *
            (∑ c ∈ (ChowlaCore.roughPart z n').divisors,
              if W < c ∧ W < ChowlaCore.roughPart z n' / c then
                (-(∑ d ∈ c.divisors, if d ≤ W then (moebius d : ℝ) else 0)) *
                  (moebius (ChowlaCore.roughPart z n' / c) : ℝ)
              else 0) * F (n' - h)) =
        ∑ x ∈ Lset2,
          (moebius (ChowlaCore.roughPart z x.1 / x.2) : ℝ) *
            ((ArithmeticFunction.liouville (ChowlaCore.smoothPart z x.1) : ℝ) *
              (-(∑ d ∈ x.2.divisors, if d ≤ W then (moebius d : ℝ) else 0))) * F (x.1 - h) := by
      dsimp only [Lset2]
      rw [Finset.sum_biUnion]
      · refine sum_congr rfl fun n' _ => ?_
        rw [Finset.sum_image (fun a _ b _ h => by injection h)]
        rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun c _ => by split_ifs <;> ring
      · intro n₁ _ n₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases mem_image.mp hx1 with ⟨_, _, rfl⟩; rcases mem_image.mp hx2 with ⟨_, _, h⟩
        injection h with h1 _; exact hne h1.symm
    have hR2 :
        (∑ m ∈ Ioc W X, ∑ n ∈ Ioc W X,
          if m * n < X then α₀ m * β_raw n * F (m * n - h) else 0) =
        ∑ y ∈ Rset2,
          (moebius y.1 : ℝ) *
            ((ArithmeticFunction.liouville (ChowlaCore.smoothPart z y.2) : ℝ) *
              (-(∑ d ∈ (ChowlaCore.roughPart z y.2).divisors, if d ≤ W then (moebius d : ℝ) else 0))) *
            F (y.1 * y.2 - h) := by
      dsimp only [Rset2]
      rw [← Finset.sum_product', Finset.sum_filter]
      refine sum_congr rfl fun mn _ => ?_
      dsimp only [α₀, β_raw]
      split_ifs with h1 h2 h3 h4 <;> try ring1
      all_goals tauto
    rw [hL2, hR2]
    have recover (x : ℕ × ℕ) (hx : x ∈ Lset2) :
        ChowlaCore.roughPart z x.1 / x.2 * (ChowlaCore.smoothPart z x.1 * x.2) = x.1 ∧
        ChowlaCore.smoothPart z (ChowlaCore.smoothPart z x.1 * x.2) = ChowlaCore.smoothPart z x.1 ∧
        ChowlaCore.roughPart z (ChowlaCore.smoothPart z x.1 * x.2) = x.2 := by
      dsimp only [Lset2] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_image.mp hx1 with ⟨c, hc, rfl⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp (mem_filter.mp hn').1).1
      have hc_r : c ∣ ChowlaCore.roughPart z n' := (Nat.mem_divisors.mp (mem_filter.mp hc).1).1
      have hr_rg := ChowlaCore.roughPart_isRough z n'
      refine ⟨?_, ChowlaCore.smoothPart_roughPart_unique
        (ChowlaCore.smoothPart_isSmooth z n') (rough_dvd hr_rg hc_r)⟩
      dsimp only
      rw [mul_comm, mul_assoc, Nat.mul_div_cancel' hc_r]
      exact ChowlaCore.smoothPart_mul_roughPart z n' hn1
    refine Finset.sum_nbij'
      (fun x => (ChowlaCore.roughPart z x.1 / x.2, ChowlaCore.smoothPart z x.1 * x.2))
      (fun y => (y.1 * y.2, ChowlaCore.roughPart z y.2))
      ?_ ?_ ?_ ?_ ?_
    · -- Forward map lands in Rset2
      intro x hx
      dsimp only [Lset2] at hx
      rcases mem_biUnion.mp hx with ⟨n', hn', hx1⟩
      rcases mem_image.mp hx1 with ⟨c, hc, rfl⟩
      rcases mem_filter.mp hn' with ⟨hI, hcop_n', hnd_n', hQs, hs_le, _⟩
      rcases mem_filter.mp hc with ⟨hc_div, hc_W, hm_W⟩
      have hn1 : 1 ≤ n' := (mem_Ioo.mp hI).1
      have hnlt : n' < X := (mem_Ioo.mp hI).2
      set s := ChowlaCore.smoothPart z n'
      set r := ChowlaCore.roughPart z n'
      have hsr : s * r = n' := ChowlaCore.smoothPart_mul_roughPart z n' hn1
      have hs_sm := ChowlaCore.smoothPart_isSmooth z n'
      have hr_rg := ChowlaCore.roughPart_isRough z n'
      have hc_r : c ∣ r := (Nat.mem_divisors.mp hc_div).1
      set m := r / c
      have hcm : m * c = r := by rw [mul_comm]; exact Nat.mul_div_cancel' hc_r
      have hmn_eq : m * (s * c) = n' := by calc m * (s * c) = s * (m * c) := by ring
        _ = s * r := by rw [hcm]
        _ = n' := hsr
      have hm_rg : ChowlaCore.isRough z m := rough_dvd hr_rg (Nat.div_dvd_of_dvd hc_r)
      have hc_rg := rough_dvd hr_rg hc_r
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hc_rg
      have hm_le_X : m ≤ X := by
        have : m ≤ m * (s * c) := Nat.le_mul_of_pos_right m (Nat.mul_pos hs_sm.1 (by omega))
        omega
      have hsc_gt : W < s * c := by
        have : c ≤ s * c := Nat.le_mul_of_pos_left c hs_sm.1; omega
      have hsc_le_X : s * c ≤ X := by
        have : s * c ≤ m * (s * c) := Nat.le_mul_of_pos_left (s * c) (by omega)
        omega
      have hs_good : isGoodS s := ⟨hs_sm, hs_le, hcop_n'.coprime_dvd_left ⟨r, hsr.symm⟩,
        fun p hp hps => hnd_n' p hp (dvd_trans hps ⟨r, hsr.symm⟩), hQs⟩
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hm_W, hm_le_X⟩, mem_Ioc.mpr ⟨hsc_gt, hsc_le_X⟩⟩,
        hmn_eq.symm ▸ hnlt, hcop_n'.coprime_dvd_left ⟨s * c, hmn_eq.symm⟩, hm_rg,
        hcop_n'.coprime_dvd_left ⟨m, by rw [mul_comm, hmn_eq]⟩,
        huniq.1.symm ▸ hs_good, huniq.2.symm ▸ hc_W⟩
    · -- Backward map lands in Lset2
      intro y hy
      rcases mem_filter.mp hy with ⟨hprod, hlt, hm_cop, hm_rg, hn_cop, hs_good, hk_W⟩
      rcases mem_product.mp hprod with ⟨hmI, hnI⟩
      set m := y.1; set n := y.2
      set s := ChowlaCore.smoothPart z n; set k := ChowlaCore.roughPart z n
      have hsk : s * k = n := ChowlaCore.smoothPart_mul_roughPart z n (by have := (mem_Ioc.mp hnI).1; omega)
      have hk_rg := ChowlaCore.roughPart_isRough z n
      have hmk_rg := rough_mul hm_rg hk_rg
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_good.1 hmk_rg
      have hmn_eq : m * n = s * (m * k) := by rw [← hsk]; ring
      have hmk_gt : W < m * k := lt_of_lt_of_le hk_W (Nat.le_mul_of_pos_left k hm_rg.1)
      have hmn_mem := product_mem hmn_eq hs_good hmk_rg hlt (hm_cop.mul_left hn_cop) hmk_gt
      dsimp only [Lset2]
      refine mem_biUnion.mpr ⟨m * n, hmn_mem, ?_⟩
      rw [hmn_eq, huniq.2]
      refine mem_image.mpr ⟨k, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left k m, by have := hmk_rg.1; omega⟩,
        hk_W, ?_⟩, rfl⟩
      rw [Nat.mul_div_cancel m hk_rg.1]
      exact (mem_Ioc.mp hmI).1
    · -- Left inverse
      intro x hx
      have hrec := recover x hx
      simp only [hrec.1, hrec.2.2]
    · -- Right inverse
      intro y hy
      rcases mem_filter.mp hy with ⟨hprod, _, _, hm_rg, _, ⟨hs_sm, _, _, _, _⟩, _⟩
      have hn1 : 1 ≤ y.2 := by have := (mem_Ioc.mp (mem_product.mp hprod).2).1; omega
      have hsk := ChowlaCore.smoothPart_mul_roughPart z y.2 hn1
      have hk_rg := ChowlaCore.roughPart_isRough z y.2
      have hmk_rg := rough_mul hm_rg hk_rg
      have huniq := ChowlaCore.smoothPart_roughPart_unique hs_sm hmk_rg
      have hmn_eq : y.1 * y.2 = ChowlaCore.smoothPart z y.2 * (y.1 * ChowlaCore.roughPart z y.2) := by
        conv_lhs => rw [← hsk]
        ring
      simp only [hmn_eq, huniq.1, huniq.2, Nat.mul_div_cancel y.1 hk_rg.1, hsk]
    · -- Term equality
      intro x hx
      have hrec := recover x hx
      simp only [hrec.1, hrec.2.1, hrec.2.2]

end CU
