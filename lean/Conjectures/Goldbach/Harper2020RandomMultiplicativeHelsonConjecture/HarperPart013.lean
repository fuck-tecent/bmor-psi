import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart001
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart002
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart003
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart004
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart005
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart012
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ConditionalExpectation

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Reduction.Suppliers -/
section HarperUnit73
open MeasureTheory Filter Set
open scoped Real

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω]

noncomputable def smoothCount (y : ℕ) (x : ℝ) : ℕ :=
  {n ∈ Finset.Icc 1 ⌊x⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}.card

noncomputable def roughCount (y : ℕ) (x : ℝ) : ℕ :=
  {n ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y n}.card

noncomputable def smoothSum (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (t : ℝ) (ω : Ω) : ℂ :=
  (∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, f ω n) / (Real.sqrt t : ℂ)

noncomputable def dirichletSeries (a : ℕ → ℂ) (s : ℂ) : ℂ := ∑' n : ℕ, a n / (n : ℂ) ^ s

noncomputable def rpowNegHom {σ : ℝ} (hσ : σ ≠ 0) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' m n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Real.zero_rpow (neg_ne_zero.2 hσ)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Real.zero_rpow (neg_ne_zero.2 hσ)]
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    push_cast
    exact Real.mul_rpow hm0 hn0

lemma rpowNegHom_apply {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) :
    rpowNegHom hσ n = (n : ℝ) ^ (-σ) := rfl

lemma norm_rpowNegHom_prime_lt_one {σ : ℝ} (hσ : σ ≠ 0) (hσ0 : 0 < σ) {p : ℕ} (hp : p.Prime) :
    ‖rpowNegHom hσ p‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  rw [rpowNegHom_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp0.le _)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)

theorem roughCount_sub_le_brun {y : ℕ} (hy : 2 ≤ y) {x H : ℝ} (hx : 0 < x) (hH : 0 < H) :
    (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ)
      ≤ 2 * H / Real.log y + 5 * (y : ℝ) * (1 + Real.log y) ^ 3 := by
  classical
  have hy1 : (1 : ℝ) < (y : ℝ) := by exact_mod_cast hy
  have hxH : x ≤ x + H := by linarith
  set A : Finset ℕ := {n ∈ Finset.Icc 1 ⌊x + H⌋₊ | IsRough y n} with hA
  set B : Finset ℕ := {n ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y n} with hB
  have hBA : B ⊆ A := by
    intro n hn
    rw [hB, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [hA, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor hxH)⟩, hn.2⟩
  
  have hdiff : (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) = ((A \ B).card : ℝ) := by
    have hcard := Finset.card_sdiff_add_card_eq_card hBA
    rw [roughCount, roughCount, ← hA, ← hB]
    have : ((A \ B).card : ℝ) + (B.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hcard
    linarith
  
  have hsub : A \ B ⊆ {d ∈ Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊ |
      ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (y : ℝ) → ¬ p ∣ d} := by
    intro n hn
    rw [Finset.mem_sdiff, hA, hB, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_Icc] at hn
    obtain ⟨⟨⟨hn1, hn2⟩, hrough⟩, hnotB⟩ := hn
    have hgt : ⌊x⌋₊ < n := by
      by_contra hle
      push Not at hle
      exact hnotB ⟨⟨hn1, hle⟩, hrough⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_trans (Nat.ceil_le_floor_add_one x) (by omega), hn2⟩, fun p hp hpy hpn => ?_⟩
    have := (isRough_iff.1 hrough) p hp hpn
    have : (y : ℝ) < (p : ℝ) := by exact_mod_cast this
    linarith
  calc (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) = ((A \ B).card : ℝ) := hdiff
    _ ≤ (({d ∈ Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊ |
          ∀ p : ℕ, p.Prime → (p : ℝ) ≤ (y : ℝ) → ¬ p ∣ d}).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ = BoundingSieve.siftedSum (s := SelbergSieve.toBoundingSieve
          (self := BrunTitchmarsh.primeInterSieve x H (y : ℝ) hy1.le)) := by
        rw [BrunTitchmarsh.siftedSum_eq_card]
    _ ≤ 2 * H / Real.log y + 5 * (y : ℝ) * (1 + Real.log y) ^ 3 :=
        BrunTitchmarsh.siftedSum_le x H (y : ℝ) hx hH hy1

lemma summable_smoothNumbers_rpow (y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (Set.indicator (Nat.smoothNumbers (y + 1)) fun n : ℕ => (n : ℝ) ^ (-σ)) := by
  classical
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := rpowNegHom hσ.ne') (fun {p} hp => norm_rpowNegHom_prime_lt_one hσ.ne' hσ hp) (y + 1)).1
  have h' : Summable ((fun n : ℕ => ‖(rpowNegHom hσ.ne') n‖) ∘
      (Subtype.val : Nat.smoothNumbers (y + 1) → ℕ)) := h
  rw [summable_subtype_iff_indicator] at h'
  refine h'.congr fun n => ?_
  by_cases hn : n ∈ Nat.smoothNumbers (y + 1)
  · rw [Set.indicator_of_mem hn, Set.indicator_of_mem hn, rpowNegHom_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  · rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hn]

lemma smoothCount_le_rpow_mul_tsum (y : ℕ) {x σ : ℝ} (hσ : 0 < σ) (hx : 1 ≤ x) :
    (smoothCount y x : ℝ)
      ≤ x ^ σ * ∑' n : ℕ, Set.indicator (Nat.smoothNumbers (y + 1))
          (fun n : ℕ => (n : ℝ) ^ (-σ)) n := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  have hsum := summable_smoothNumbers_rpow y hσ
  set S : Finset ℕ := {n ∈ Finset.Icc 1 ⌊x⌋₊ | n ∈ Nat.smoothNumbers (y + 1)} with hS
  have hterm : ∀ n ∈ S, (1 : ℝ) ≤ x ^ σ * (n : ℝ) ^ (-σ) := by
    intro n hn
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
    have hnx : (n : ℝ) ≤ x := le_trans (by exact_mod_cast hn.1.2) (Nat.floor_le hx0.le)
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hn0 _),
      one_mul]
    exact Real.rpow_le_rpow hn0.le hnx hσ.le
  calc (smoothCount y x : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by
        rw [smoothCount, hS, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ n ∈ S, x ^ σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hterm
    _ = x ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ x ^ σ * ∑' n : ℕ, Set.indicator (Nat.smoothNumbers (y + 1))
          (fun n : ℕ => (n : ℝ) ^ (-σ)) n := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
        refine le_trans (le_of_eq ?_) (hsum.sum_le_tsum S fun n _ => ?_)
        · refine Finset.sum_congr rfl fun n hn => ?_
          rw [hS, Finset.mem_filter] at hn
          rw [Set.indicator_of_mem hn.2]
        · exact Set.indicator_nonneg (fun m _ => Real.rpow_nonneg (Nat.cast_nonneg m) _) n

lemma tsum_smoothNumbers_rpow_eq (y : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑' n : ℕ, Set.indicator (Nat.smoothNumbers (y + 1))
        (fun n : ℕ => (n : ℝ) ^ (-σ)) n
      = ∏ p ∈ Nat.primesBelow (y + 1), (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  classical
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := rpowNegHom hσ.ne') (fun {p} hp => norm_rpowNegHom_prime_lt_one hσ.ne' hσ hp) (y + 1)).2
  rw [← tsum_subtype]
  exact h.tsum_eq

lemma inv_one_sub_le_exp {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 9 / 10) :
    (1 - t)⁻¹ ≤ Real.exp (6 * t) := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h3 : 1 + 3 * t ≤ Real.exp (3 * t) := by linarith [Real.add_one_le_exp (3 * t)]
  have h6 : Real.exp (6 * t) = Real.exp (3 * t) * Real.exp (3 * t) := by
    rw [← Real.exp_add]
    ring_nf
  have hsq : (1 + 3 * t) ^ 2 ≤ Real.exp (6 * t) := by
    rw [h6]
    nlinarith [h3, Real.exp_pos (3 * t)]
  rw [inv_eq_one_div, div_le_iff₀ h1t]
  have hmul : (1 + 3 * t) ^ 2 * (1 - t) ≤ Real.exp (6 * t) * (1 - t) :=
    mul_le_mul_of_nonneg_right hsq h1t.le
  nlinarith [hmul, ht0, ht, mul_nonneg (sub_nonneg.2 ht) ht0, mul_nonneg ht0 ht0]

lemma prod_inv_one_sub_le_exp {N : ℕ} {σ : ℝ}
    (hb : ∀ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ) ≤ 9 / 10) :
    ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ Real.exp (6 * ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ)) := by
  have hnn : ∀ p ∈ Nat.primesBelow N, (0 : ℝ) ≤ (p : ℝ) ^ (-σ) :=
    fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _
  calc ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ ∏ p ∈ Nat.primesBelow N, Real.exp (6 * (p : ℝ) ^ (-σ)) := by
        refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => inv_one_sub_le_exp
          (hnn p hp) (hb p hp))
        have h1 : (1 : ℝ) - (p : ℝ) ^ (-σ) > 0 := by linarith [hb p hp]
        positivity
    _ = Real.exp (6 * ∑ p ∈ Nat.primesBelow N, (p : ℝ) ^ (-σ)) := by
        rw [← Real.exp_sum, Finset.mul_sum]

lemma rpow_neg_sigma_le {y p : ℕ} (hy : 2 ≤ y) (hp : 2 ≤ p) (hpy : p ≤ y) {c : ℝ} (hc : 0 < c) :
    (p : ℝ) ^ (-(1 - c / Real.log y)) ≤ Real.exp c * (p : ℝ)⁻¹ := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hLy : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hlogp : (0 : ℝ) ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.trans' one_le_two)
  have hlog : Real.log p ≤ Real.log y := Real.log_le_log hp0 (by exact_mod_cast hpy)
  have hpow : (p : ℝ) ^ (c / Real.log y) ≤ Real.exp c := by
    rw [Real.rpow_def_of_pos hp0]
    refine Real.exp_le_exp.2 ?_
    calc Real.log p * (c / Real.log y) ≤ Real.log y * (c / Real.log y) := by
          exact mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = c := by field_simp
  calc (p : ℝ) ^ (-(1 - c / Real.log y))
      = (p : ℝ)⁻¹ * (p : ℝ) ^ (c / Real.log y) := by
        rw [show -(1 - c / Real.log y) = -1 + c / Real.log y by ring, Real.rpow_add hp0,
          Real.rpow_neg_one]
    _ ≤ (p : ℝ)⁻¹ * Real.exp c := by
        exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = Real.exp c * (p : ℝ)⁻¹ := by ring

lemma sum_rpow_neg_sigma_le {y : ℕ} (hy : 2 ≤ y) {c : ℝ} (hc : 0 < c) :
    ∑ p ∈ Nat.primesBelow (y + 1), (p : ℝ) ^ (-(1 - c / Real.log y))
      ≤ Real.exp c * ∑ p ∈ Nat.primesBelow (y + 1), (p : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hplt : p < y + 1 := Nat.lt_of_mem_primesBelow hp
  exact rpow_neg_sigma_le hy hpp.two_le (by omega) hc

theorem exists_smoothCount_le :
    ∃ A c C : ℝ, 0 ≤ A ∧ 0 < c ∧ 0 < C ∧
      ∀ (y : ℕ) (x : ℝ), 2 ≤ y → 2 ≤ x →
        (smoothCount y x : ℝ)
          ≤ C * x * Real.log y ^ A * Real.exp (-c * Real.log x / Real.log y) := by
  obtain ⟨CM, hCM0, hM⟩ := exists_abs_sum_primesBelow_inv_sub_log_log_le
  refine ⟨6 * Real.exp (1 / 4), 1 / 4, Real.exp (6 * Real.exp (1 / 4) * CM),
    by positivity, by norm_num, Real.exp_pos _, ?_⟩
  intro y x hy hx
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hl2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLy : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hyR
  have hLy0 : (0 : ℝ) < Real.log y := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  set σ : ℝ := 1 - (1 / 4) / Real.log y with hσdef
  have hquart : (1 / 4 : ℝ) / Real.log y ≤ (1 / 4) / Real.log 2 := by
    gcongr
  have hq2 : (1 / 4 : ℝ) / Real.log 2 < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hσ0 : (1 / 2 : ℝ) < σ := by
    rw [hσdef]
    linarith
  have hσpos : (0 : ℝ) < σ := by linarith
  
  have hb : ∀ p ∈ Nat.primesBelow (y + 1), (p : ℝ) ^ (-σ) ≤ 9 / 10 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.two_le
    have hstep : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
    have hexp : (2 : ℝ) ^ (-σ) = Real.exp (-(σ * Real.log 2)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      ring
    have hpos : (0 : ℝ) < 1 + σ * Real.log 2 := by nlinarith
    have hinv : Real.exp (-(σ * Real.log 2)) ≤ (1 + σ * Real.log 2)⁻¹ := by
      rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) hpos]
      linarith [Real.add_one_le_exp (σ * Real.log 2)]
    have hfin : (1 + σ * Real.log 2)⁻¹ ≤ 9 / 10 := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    rw [hexp] at hstep
    linarith
  
  have hmert : ∑ p ∈ Nat.primesBelow (y + 1), ((p : ℝ))⁻¹ ≤ Real.log (Real.log y) + CM := by
    have := abs_le.1 (hM y hy)
    linarith [this.2]
  have hchain : (smoothCount y x : ℝ)
      ≤ x ^ σ * Real.exp (6 * (Real.exp (1 / 4) * (Real.log (Real.log y) + CM))) := by
    refine le_trans (smoothCount_le_rpow_mul_tsum y hσpos (by linarith)) ?_
    rw [tsum_smoothNumbers_rpow_eq y hσpos]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _)
    refine le_trans (prod_inv_one_sub_le_exp hb) (Real.exp_le_exp.2 ?_)
    have hsum := sum_rpow_neg_sigma_le (c := 1 / 4) hy (by norm_num)
    have hcast : ∀ p : ℕ, (p : ℝ) ^ (-(1 - (1 / 4) / Real.log y)) = (p : ℝ) ^ (-σ) := by
      intro p
      rw [hσdef]
    simp only [hcast] at hsum
    have hE : (0 : ℝ) < Real.exp (1 / 4) := Real.exp_pos _
    nlinarith [hsum, hmert, hE]
  
  have hxs : x ^ σ = x * Real.exp (-(1 / 4) * Real.log x / Real.log y) := by
    rw [Real.rpow_def_of_pos hx0, hσdef,
      show Real.log x * (1 - (1 / 4) / Real.log y)
        = Real.log x + -(1 / 4) * Real.log x / Real.log y by field_simp; ring,
      Real.exp_add, Real.exp_log hx0]
  have hloglog : Real.exp (6 * Real.exp (1 / 4) * Real.log (Real.log y))
      = Real.log y ^ (6 * Real.exp (1 / 4)) := by
    rw [Real.rpow_def_of_pos hLy0]
    congr 1
    ring
  refine le_trans hchain (le_of_eq ?_)
  rw [hxs, show (6 : ℝ) * (Real.exp (1 / 4) * (Real.log (Real.log y) + CM))
      = 6 * Real.exp (1 / 4) * Real.log (Real.log y) + 6 * Real.exp (1 / 4) * CM by ring,
    Real.exp_add, hloglog]
  ring

theorem exists_roughCount_sub_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (y : ℕ) (x H : ℝ), 2 ≤ y → 0 < x → 0 < H → (y : ℝ) ≤ H →
        5 * (y : ℝ) * (1 + Real.log y) ^ 3 * Real.log y ≤ H →
        (roughCount y (x + H) : ℝ) - (roughCount y x : ℝ) ≤ C * H / Real.log y := by
  refine ⟨3, by norm_num, fun y x H hy hx hH _ habs => ?_⟩
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hLy : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  refine le_trans (roughCount_sub_le_brun hy hx hH) ?_
  have hkey : 5 * (y : ℝ) * (1 + Real.log y) ^ 3 ≤ H / Real.log y := by
    rw [le_div_iff₀ hLy]
    linarith [habs]
  rw [← sub_nonneg, show 3 * H / Real.log y
      - (2 * H / Real.log y + 5 * (y : ℝ) * (1 + Real.log y) ^ 3)
      = H / Real.log y - 5 * (y : ℝ) * (1 + Real.log y) ^ 3 by ring]
  linarith [hkey]

theorem integral_normSq_partialSum_eq (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ / Real.sqrt n) :
    IntegrableOn (fun u : ℝ => ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ 2) (Ioi (0 : ℝ))
      ∧ ∫ u in Ioi (0 : ℝ), ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n‖ ^ 2 / u ^ 2
        = (2 * π)⁻¹ * ∫ t : ℝ,
            ‖dirichletSeries a (1 / 2 + t * Complex.I) / (1 / 2 + t * Complex.I)‖ ^ 2 := by
  refine ⟨integrableOn_normSq_partialSum_half a ha, ?_⟩
  simpa [dirichletSeries] using integral_normSq_partialSum_eq_line_half a ha

noncomputable abbrev smoothAlgebra (X : ℕ → Ω → ℂ) (y : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : ℕ | p.Prime ∧ p ≤ y}, MeasurableSpace.comap (X p) inferInstance

lemma smoothAlgebra_le {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (y : ℕ) :
    smoothAlgebra X y ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun p hp => (hX.measurable p hp.1).comap_le

omit [MeasurableSpace Ω] in

theorem sum_Icc_eq_sum_rough_smooth {f : Ω → ArithmeticFunction ℂ} (y : ℕ)
    {x : ℝ} (hx : 0 ≤ x) {ω : Ω} (hmul : (f ω).IsMultiplicative) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f ω n
      = ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          ∑ k ∈ {k ∈ Finset.Icc 1 ⌊x / m⌋₊ | k ∈ Nat.smoothNumbers (y + 1)}, f ω m * f ω k := by
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun n => (⟨roughPart y n, smoothPart y n⟩ : Σ _ : ℕ, ℕ))
    (fun p => p.1 * p.2) ?_ ?_ ?_ ?_ ?_
  · 
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : n ≠ 0 := by omega
    have hnx : (n : ℝ) ≤ x := le_trans (Nat.cast_le.2 hn.2) (Nat.floor_le hx)
    have hrpos : 0 < roughPart y n := roughPart_pos y n
    have hrposR : (0 : ℝ) < (roughPart y n : ℝ) := by exact_mod_cast hrpos
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    refine ⟨⟨⟨hrpos, le_trans (Nat.le_of_dvd (by omega) (roughPart_dvd y hn0)) hn.2⟩,
      isRough_roughPart y n⟩, ⟨smoothPart_pos y n, ?_⟩, smoothPart_mem_smoothNumbers y n⟩
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hrposR, ← Nat.cast_mul, mul_comm]
    exact le_trans (Nat.cast_le.2 (le_of_eq (roughPart_mul_smoothPart y hn0))) hnx
  · 
    rintro ⟨m, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hm1, _⟩, _⟩, ⟨hk1, hk2⟩, _⟩ := hp
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hkx : (k : ℝ) ≤ x / m :=
      le_trans (Nat.cast_le.2 hk2) (Nat.floor_le (by positivity))
    rw [Finset.mem_Icc]
    refine ⟨Nat.one_le_iff_ne_zero.2 (by positivity), Nat.le_floor ?_⟩
    rw [Nat.cast_mul]
    calc (m : ℝ) * k ≤ (m : ℝ) * (x / m) := by nlinarith [hkx, hmR]
      _ = x := by field_simp
  · 
    intro n hn
    rw [Finset.mem_Icc] at hn
    exact roughPart_mul_smoothPart y (by omega)
  · 
    rintro ⟨m, k⟩ hp
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hm1, _⟩, hmr⟩, _, hks⟩ := hp
    obtain ⟨h1, h2⟩ := roughPart_smoothPart_mul hmr hks hm1
    exact Sigma.ext h1 (heq_of_eq h2)
  · 
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [← hmul.map_mul_of_coprime
      ((isRough_roughPart y n).coprime_of_mem_smoothNumbers (smoothPart_mem_smoothNumbers y n)),
      roughPart_mul_smoothPart y (by omega)]

noncomputable abbrev roughAlgebra (X : ℕ → Ω → ℂ) (y : ℕ) : MeasurableSpace Ω :=
  ⨆ p ∈ {p : Nat.Primes | y < (p : ℕ)}, MeasurableSpace.comap (X (p : ℕ)) inferInstance

lemma roughAlgebra_le {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (y : ℕ) : roughAlgebra X y ≤ ‹MeasurableSpace Ω› :=
  iSup₂_le fun p _ => (hX.measurable p p.2).comap_le

omit [MeasurableSpace Ω] in

lemma smoothAlgebra_eq_iSup_primes (X : ℕ → Ω → ℂ) (y : ℕ) :
    smoothAlgebra X y
      = ⨆ p ∈ {p : Nat.Primes | (p : ℕ) ≤ y}, MeasurableSpace.comap (X (p : ℕ)) inferInstance := by
  refine le_antisymm (iSup₂_le fun p hp => ?_) (iSup₂_le fun p hp => ?_)
  · exact le_iSup₂_of_le (⟨p, hp.1⟩ : Nat.Primes) hp.2 le_rfl
  · exact le_iSup₂_of_le (p : ℕ) ⟨p.2, hp⟩ le_rfl

theorem indep_smoothAlgebra_roughAlgebra {X : ℕ → Ω → ℂ} {ν : Measure ℂ} {μ : Measure Ω}
    (hX : IsIIDPrimeValues X ν μ) (y : ℕ) :
    ProbabilityTheory.Indep (smoothAlgebra X y) (roughAlgebra X y) μ := by
  rw [smoothAlgebra_eq_iSup_primes]
  exact ProbabilityTheory.indep_iSup_of_disjoint
    (fun p : Nat.Primes => (hX.measurable (p : ℕ) p.2).comap_le)
    hX.iIndep (Set.disjoint_left.2 fun p hp hq =>
      absurd (Set.mem_setOf.1 hq) (not_lt.2 (Set.mem_setOf.1 hp)))

omit [MeasurableSpace Ω] in

lemma measurable_roughAlgebra_compMultExtension {X : ℕ → Ω → ℂ} {y n : ℕ} (hn : IsRough y n)
    (hn0 : n ≠ 0) :
    Measurable[roughAlgebra X y] fun ω => compMultExtension (fun p => X p ω) n := by
  simp only [compMultExtension_apply_of_ne_zero _ hn0, Finsupp.prod, Nat.support_factorization]
  refine Finset.measurable_prod _ fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : MeasurableSpace.comap (X p) inferInstance ≤ roughAlgebra X y :=
    le_iSup₂_of_le (⟨p, hpp⟩ : Nat.Primes)
      (isRough_iff.1 hn p hpp (Nat.dvd_of_mem_primeFactors hp)) le_rfl
  exact (Measurable.mono (Measurable.of_comap_le le_rfl) hle le_rfl).pow_const _

omit [MeasurableSpace Ω] in

lemma measurable_roughAlgebra_squarefreeExtension {X : ℕ → Ω → ℂ} {y n : ℕ} (hn : IsRough y n) :
    Measurable[roughAlgebra X y] fun ω => squarefreeExtension (fun p => X p ω) n := by
  by_cases hsf : Squarefree n
  · simp only [squarefreeExtension_apply_of_squarefree _ hsf]
    refine Finset.measurable_prod _ fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : MeasurableSpace.comap (X p) inferInstance ≤ roughAlgebra X y :=
      le_iSup₂_of_le (⟨p, hpp⟩ : Nat.Primes)
        (isRough_iff.1 hn p hpp (Nat.dvd_of_mem_primeFactors hp)) le_rfl
    exact Measurable.mono (Measurable.of_comap_le le_rfl) hle le_rfl
  · simp only [squarefreeExtension_apply_of_not_squarefree _ hsf]
    exact measurable_const

omit [MeasurableSpace Ω] in

lemma measurable_rough_mul_conj_sqfree {X : ℕ → Ω → ℂ} {y m m' : ℕ} (hm : IsRough y m)
    (hm' : IsRough y m') :
    Measurable[roughAlgebra X y] fun ω => squarefreeExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (squarefreeExtension (fun p => X p ω) m') :=
  (measurable_roughAlgebra_squarefreeExtension hm).mul
    (Complex.continuous_conj.measurable.comp
      (measurable_roughAlgebra_squarefreeExtension hm'))

omit [MeasurableSpace Ω] in

lemma measurable_rough_mul_conj {X : ℕ → Ω → ℂ} {y m m' : ℕ} (hm : IsRough y m)
    (hm' : IsRough y m') (hm0 : m ≠ 0) (hm'0 : m' ≠ 0) :
    Measurable[roughAlgebra X y] fun ω => compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m') :=
  (measurable_roughAlgebra_compMultExtension hm hm0).mul
    (Complex.continuous_conj.measurable.comp
      (measurable_roughAlgebra_compMultExtension hm' hm'0))

omit [MeasurableSpace Ω] in

lemma measurable_smoothAlgebra_compMultExtension {X : ℕ → Ω → ℂ} {y n : ℕ}
    (hn : n ∈ Nat.smoothNumbers (y + 1)) :
    Measurable[smoothAlgebra X y] fun ω => compMultExtension (fun p => X p ω) n := by
  have hn0 : n ≠ 0 := Nat.ne_zero_of_mem_smoothNumbers hn
  simp only [compMultExtension_apply_of_ne_zero _ hn0, Finsupp.prod, Nat.support_factorization]
  refine Finset.measurable_prod _ fun p hp => ?_
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : MeasurableSpace.comap (X p) inferInstance ≤ smoothAlgebra X y :=
    le_iSup₂_of_le p
      ⟨hpp, mem_smoothNumbers_succ_iff.1 hn p hpp (Nat.dvd_of_mem_primeFactors hp)⟩ le_rfl
  exact (Measurable.mono (Measurable.of_comap_le le_rfl) hle le_rfl).pow_const _

omit [MeasurableSpace Ω] in

lemma measurable_smoothAlgebra_smoothSum {f : Ω → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    (hf : f = fun ω => compMultExtension fun p => X p ω) (y : ℕ) (t : ℝ) :
    Measurable[smoothAlgebra X y] (smoothSum f y t) := by
  subst hf
  refine Measurable.div_const (Finset.measurable_sum _ fun n hn => ?_) _
  exact measurable_smoothAlgebra_compMultExtension (Finset.mem_filter.1 hn).2

omit [MeasurableSpace Ω] in

lemma measurable_smoothAlgebra_squarefreeExtension {X : ℕ → Ω → ℂ} {y n : ℕ}
    (hn : n ∈ Nat.smoothNumbers (y + 1)) :
    Measurable[smoothAlgebra X y] fun ω => squarefreeExtension (fun p => X p ω) n := by
  by_cases hsf : Squarefree n
  · simp only [squarefreeExtension_apply_of_squarefree _ hsf]
    refine Finset.measurable_prod _ fun p hp => ?_
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle : MeasurableSpace.comap (X p) inferInstance ≤ smoothAlgebra X y :=
      le_iSup₂_of_le p
        ⟨hpp, mem_smoothNumbers_succ_iff.1 hn p hpp (Nat.dvd_of_mem_primeFactors hp)⟩ le_rfl
    exact Measurable.mono (Measurable.of_comap_le le_rfl) hle le_rfl
  · simp only [squarefreeExtension_apply_of_not_squarefree _ hsf]
    exact measurable_const

omit [MeasurableSpace Ω] in

lemma measurable_smoothAlgebra_smoothSum_sqfree {X : ℕ → Ω → ℂ} (y : ℕ) (t : ℝ) :
    Measurable[smoothAlgebra X y]
      (smoothSum (fun ω => squarefreeExtension fun p => X p ω) y t) := by
  refine Measurable.div_const (Finset.measurable_sum _ fun n hn => ?_) _
  exact measurable_smoothAlgebra_squarefreeExtension (Finset.mem_filter.1 hn).2

lemma condExp_rough_mul_conj_re {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsSteinhausPrimeValues X μ) {y m m' : ℕ} (hm : IsRough y m) (hm' : IsRough y m')
    (hm0 : m ≠ 0) (hm'0 : m' ≠ 0) :
    μ[fun ω => (compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).re | smoothAlgebra X y]
      =ᵐ[μ] fun _ => if m = m' then (1 : ℝ) else 0 := by
  have hSt : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  have hint := hSt.integrable_mul_conj hm0 hm'0
  refine (MeasureTheory.condExp_indep_eq (roughAlgebra_le hX y) (smoothAlgebra_le hX y)
    (Complex.continuous_re.measurable.comp
      (measurable_rough_mul_conj hm hm' hm0 hm'0)).stronglyMeasurable
    (indep_smoothAlgebra_roughAlgebra hX y).symm).trans
    (Filter.EventuallyEq.of_eq (funext fun _ => ?_))
  have hre : ∫ ω, (compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).re ∂μ
      = (∫ ω, compMultExtension (fun p => X p ω) m
          * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m') ∂μ).re := by
    simpa using Complex.reCLM.integral_comp_comm hint
  simp only [Function.comp_apply]
  rw [hre, hSt.orthogonality hm0 hm'0]
  split_ifs <;> simp

lemma condExp_rough_mul_conj_im {X : ℕ → Ω → ℂ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : IsSteinhausPrimeValues X μ) {y m m' : ℕ} (hm : IsRough y m) (hm' : IsRough y m')
    (hm0 : m ≠ 0) (hm'0 : m' ≠ 0) :
    μ[fun ω => (compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).im | smoothAlgebra X y]
      =ᵐ[μ] fun _ => (0 : ℝ) := by
  have hSt : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  have hint := hSt.integrable_mul_conj hm0 hm'0
  refine (MeasureTheory.condExp_indep_eq (roughAlgebra_le hX y) (smoothAlgebra_le hX y)
    (Complex.continuous_im.measurable.comp
      (measurable_rough_mul_conj hm hm' hm0 hm'0)).stronglyMeasurable
    (indep_smoothAlgebra_roughAlgebra hX y).symm).trans
    (Filter.EventuallyEq.of_eq (funext fun _ => ?_))
  have him : ∫ ω, (compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).im ∂μ
      = (∫ ω, compMultExtension (fun p => X p ω) m
          * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m') ∂μ).im := by
    simpa using Complex.imCLM.integral_comp_comm hint
  simp only [Function.comp_apply]
  rw [him, hSt.orthogonality hm0 hm'0]
  split_ifs <;> simp

lemma norm_sq_sum_eq_sum_re {ι : Type*} (s : Finset ι) (a : ι → ℂ) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (a i * (starRingEnd ℂ) (a j)).re := by
  have hz : ‖∑ i ∈ s, a i‖ ^ 2
      = ((∑ i ∈ s, a i) * (starRingEnd ℂ) (∑ i ∈ s, a i)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hz, map_sum, Finset.sum_mul_sum]
  simp [Complex.re_sum]

lemma ae_norm_smoothSum_le {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (y : ℕ) (t : ℝ) :
    ∀ᵐ ω ∂μ, ‖smoothSum f y t ω‖ ≤ (⌊t⌋₊ : ℝ) / Real.sqrt t := by
  have hall : ∀ᵐ ω ∂μ, ∀ n ∈ (Finset.Icc 1 ⌊t⌋₊ : Finset ℕ), ‖f ω n‖ = 1 := by
    have hset := (MeasureTheory.ae_ball_iff
      (Finset.Icc 1 ⌊t⌋₊ : Finset ℕ).countable_toSet).2
      (fun n (hn : n ∈ ((Finset.Icc 1 ⌊t⌋₊ : Finset ℕ) : Set ℕ)) =>
        hf.norm_apply (n := n) (by simp only [Finset.mem_coe, Finset.mem_Icc] at hn; omega))
    filter_upwards [hset] with ω hω n hn
    exact hω n (by simpa using hn)
  filter_upwards [hall] with ω hω
  have hnum : ‖∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, f ω n‖
      ≤ (⌊t⌋₊ : ℝ) := by
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, ‖f ω n‖
        ≤ ∑ _n ∈ {n ∈ Finset.Icc 1 ⌊t⌋₊ | n ∈ Nat.smoothNumbers (y + 1)}, (1 : ℝ) :=
          Finset.sum_le_sum fun n hn =>
            le_of_eq (hω n (by simpa using (Finset.mem_filter.1 hn).1))
      _ ≤ (⌊t⌋₊ : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
  rw [smoothSum, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg t)]
  exact div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg t)

lemma condExp_mul_rough_re {f : Ω → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : IsSteinhausPrimeValues X μ)
    (hf : f = fun ω => compMultExtension fun p => X p ω) {y m m' : ℕ}
    (hm : IsRough y m) (hm' : IsRough y m') (hm0 : m ≠ 0) (hm'0 : m' ≠ 0) {V : Ω → ℂ} {c : ℝ}
    (hV : Measurable[smoothAlgebra X y] V) (hVb : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ c) :
    μ[fun ω => (V ω * (f ω m * (starRingEnd ℂ) (f ω m'))).re | smoothAlgebra X y]
      =ᵐ[μ] fun ω => (if m = m' then (1 : ℝ) else 0) * (V ω).re := by
  subst hf
  have hSt : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  have hZint := hSt.integrable_mul_conj hm0 hm'0
  have hZre : Integrable (fun ω => (compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).re) μ := by
    simpa using hZint.re
  have hZim : Integrable (fun ω => (compMultExtension (fun p => X p ω) m
      * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).im) μ := by
    simpa using hZint.im
  have hVre : StronglyMeasurable[smoothAlgebra X y] fun ω => (V ω).re :=
    (Complex.continuous_re.measurable.comp hV).stronglyMeasurable
  have hVim : StronglyMeasurable[smoothAlgebra X y] fun ω => (V ω).im :=
    (Complex.continuous_im.measurable.comp hV).stronglyMeasurable
  have hVreb : ∀ᵐ ω ∂μ, ‖(V ω).re‖ ≤ c := by
    filter_upwards [hVb] with ω hω
    exact le_trans (Complex.abs_re_le_norm _) hω
  have hVimb : ∀ᵐ ω ∂μ, ‖(V ω).im‖ ≤ c := by
    filter_upwards [hVb] with ω hω
    exact le_trans (Complex.abs_im_le_norm _) hω
  have hle := smoothAlgebra_le hX y
  have hi1 : Integrable ((fun ω => (V ω).re)
      * fun ω => (compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).re) μ :=
    hZre.bdd_mul ((hVre.mono hle).aestronglyMeasurable) hVreb
  have hi2 : Integrable ((fun ω => (V ω).im)
      * fun ω => (compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).im) μ :=
    hZim.bdd_mul ((hVim.mono hle).aestronglyMeasurable) hVimb
  have key : (fun ω => (V ω * (compMultExtension (fun p => X p ω) m
        * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m'))).re)
      = ((fun ω => (V ω).re) * fun ω => (compMultExtension (fun p => X p ω) m
          * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).re)
        - ((fun ω => (V ω).im) * fun ω => (compMultExtension (fun p => X p ω) m
          * (starRingEnd ℂ) (compMultExtension (fun p => X p ω) m')).im) := by
    funext ω
    simp [Complex.mul_re]
  rw [key]
  filter_upwards [condExp_sub hi1 hi2 (smoothAlgebra X y),
    condExp_stronglyMeasurable_mul_of_bound hle hVre hZre c hVreb,
    condExp_stronglyMeasurable_mul_of_bound hle hVim hZim c hVimb,
    condExp_rough_mul_conj_re hX hm hm' hm0 hm'0,
    condExp_rough_mul_conj_im hX hm hm' hm0 hm'0] with ω e0 e1 e2 e3 e4
  rw [e0]
  simp only [Pi.sub_apply, Pi.mul_apply] at e1 e2 ⊢
  rw [e1, e2, e3, e4]
  ring

omit [MeasurableSpace Ω] in

theorem normalisedSum_eq_sum_rough_smooth {f : Ω → ArithmeticFunction ℂ} (y : ℕ)
    {x : ℝ} (hx : 1 ≤ x) {ω : Ω} (hmul : (f ω).IsMultiplicative) :
    normalisedSum f x ω
      = ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          f ω m / (Real.sqrt m : ℂ) * smoothSum f y (x / m) ω := by
  rw [normalisedSum, randomSum, sum_Icc_eq_sum_rough_smooth y (by linarith) hmul, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hm
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1.1
  have hsm : Real.sqrt m * Real.sqrt (x / m) = Real.sqrt x := by
    rw [← Real.sqrt_mul hmR.le]
    congr 1
    field_simp
  rw [smoothSum, ← Finset.mul_sum, div_mul_div_comm, ← Complex.ofReal_mul, hsm]

lemma normSq_normalisedSum_eq_double_sum {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hSt : IsSteinhausRMF f μ) (y : ℕ) {x : ℝ} (hx : 1 ≤ x) (ω : Ω) :
    ‖normalisedSum f x ω‖ ^ 2
      = ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          ∑ m' ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
            ((((Real.sqrt m * Real.sqrt m')⁻¹ : ℝ) : ℂ)
                * (smoothSum f y (x / m) ω * (starRingEnd ℂ) (smoothSum f y (x / m') ω))
              * (f ω m * (starRingEnd ℂ) (f ω m'))).re := by
  rw [normalisedSum_eq_sum_rough_smooth y hx (hSt.isMultiplicative ω), norm_sq_sum_eq_sum_re]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => ?_
  congr 1
  rw [map_mul, map_div₀, Complex.conj_ofReal]
  push_cast
  ring

lemma integrable_mul_rough_re {f : Ω → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : IsSteinhausPrimeValues X μ)
    (hf : f = fun ω => compMultExtension fun p => X p ω) {m m' : ℕ}
    (hm0 : m ≠ 0) (hm'0 : m' ≠ 0)
    {V : Ω → ℂ} {c : ℝ} (hV : AEStronglyMeasurable V μ) (hVb : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ c) :
    Integrable (fun ω => (V ω * (f ω m * (starRingEnd ℂ) (f ω m'))).re) μ := by
  subst hf
  have hSt : IsSteinhausRMF (fun ω => compMultExtension fun p => X p ω) μ := hX.isSteinhausRMF
  simpa using ((hSt.integrable_mul_conj hm0 hm'0).bdd_mul hV hVb).re

theorem condExp_normSq_normalisedSum {f : Ω → ArithmeticFunction ℂ} {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hX : IsSteinhausPrimeValues X μ)
    (hf : f = fun ω => compMultExtension fun p => X p ω) {y : ℕ}
    {x : ℝ} (hx : 1 ≤ x) :
    μ[fun ω => ‖normalisedSum f x ω‖ ^ 2 | smoothAlgebra X y]
      =ᵐ[μ] fun ω => ∑ m ∈ {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m},
          (m : ℝ)⁻¹ * ‖smoothSum f y (x / m) ω‖ ^ 2 := by
  have hSt : IsSteinhausRMF f μ := isSteinhausRMF_iff_exists.2 ⟨X, hX, hf⟩
  have hle := smoothAlgebra_le hX y
  set A : Finset ℕ := {m ∈ Finset.Icc 1 ⌊x⌋₊ | IsRough y m} with hAdef
  have hAmem : ∀ m ∈ A, m ≠ 0 ∧ IsRough y m := by
    intro m hm
    rw [hAdef, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨by omega, hm.2⟩
  
  set V : ℕ → ℕ → Ω → ℂ := fun m m' ω =>
    (((Real.sqrt m * Real.sqrt m')⁻¹ : ℝ) : ℂ)
      * (smoothSum f y (x / m) ω * (starRingEnd ℂ) (smoothSum f y (x / m') ω)) with hVdef
  set T : ℕ → ℕ → Ω → ℝ := fun m m' ω =>
    (V m m' ω * (f ω m * (starRingEnd ℂ) (f ω m'))).re with hTdef
  have hVmeas : ∀ m m' : ℕ, Measurable[smoothAlgebra X y] (V m m') := by
    intro m m'
    simp only [hVdef]
    exact Measurable.const_mul ((measurable_smoothAlgebra_smoothSum hf y (x / m)).mul
      (Complex.continuous_conj.measurable.comp
        (measurable_smoothAlgebra_smoothSum hf y (x / m')))) _
  have hVb : ∀ m m' : ℕ, ∀ᵐ ω ∂μ, ‖V m m' ω‖
      ≤ (Real.sqrt m * Real.sqrt m')⁻¹ * (((⌊x / m⌋₊ : ℝ) / Real.sqrt (x / m))
          * ((⌊x / m'⌋₊ : ℝ) / Real.sqrt (x / m'))) := by
    intro m m'
    filter_upwards [ae_norm_smoothSum_le hSt y (x / m), ae_norm_smoothSum_le hSt y (x / m')]
      with ω h1 h2
    simp only [hVdef]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul,
      Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
      (by positivity)
  have hGint : ∀ m ∈ A, ∀ m' ∈ A, Integrable (T m m') μ := fun m hm m' hm' =>
    integrable_mul_rough_re hX hf (hAmem m hm).1 (hAmem m' hm').1
      ((hVmeas m m').mono hle le_rfl).aestronglyMeasurable (hVb m m')
  
  have hrow : ∀ m ∈ A, μ[fun ω => ∑ m' ∈ A, T m m' ω | smoothAlgebra X y]
      =ᵐ[μ] fun ω => (m : ℝ)⁻¹ * ‖smoothSum f y (x / m) ω‖ ^ 2 := by
    intro m hm
    rw [show (fun ω => ∑ m' ∈ A, T m m' ω) = ∑ m' ∈ A, T m m' from
      funext fun ω => by simp [Finset.sum_apply]]
    refine (condExp_finsetSum (fun m' hm' => hGint m hm m' hm') (smoothAlgebra X y)).trans ?_
    have hpairs : ∀ᵐ ω ∂μ, ∀ m' ∈ (A : Set ℕ),
        (μ[T m m' | smoothAlgebra X y]) ω
          = (if m = m' then (1 : ℝ) else 0) * (V m m' ω).re := by
      rw [MeasureTheory.ae_ball_iff A.countable_toSet]
      intro m' hm'
      have hm'A : m' ∈ A := by simpa using hm'
      exact condExp_mul_rough_re hX hf (hAmem m hm).2 (hAmem m' hm'A).2 (hAmem m hm).1
        (hAmem m' hm'A).1 (hVmeas m m') (hVb m m')
    filter_upwards [hpairs] with ω hω
    simp only [Finset.sum_apply]
    rw [Finset.sum_congr rfl fun m' hm' => hω m' (by simpa using hm'), Finset.sum_eq_single m]
    · simp only [hVdef]
      rw [Real.mul_self_sqrt (Nat.cast_nonneg m), Complex.mul_conj, ← Complex.ofReal_mul,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      simp
    · intro m' _ hne
      rw [if_neg fun h => hne h.symm, zero_mul]
    · intro hnm
      exact absurd hm hnm
  
  rw [show (fun ω => ‖normalisedSum f x ω‖ ^ 2) = ∑ m ∈ A, fun ω => ∑ m' ∈ A, T m m' ω from
    funext fun ω => by
      simp only [Finset.sum_apply, hTdef, hVdef]
      exact normSq_normalisedSum_eq_double_sum hSt y hx ω]
  refine (condExp_finsetSum (fun m hm =>
    integrable_finsetSum _ fun m' hm' => hGint m hm m' hm') (smoothAlgebra X y)).trans ?_
  have hrows : ∀ᵐ ω ∂μ, ∀ m ∈ (A : Set ℕ),
      (μ[fun ω => ∑ m' ∈ A, T m m' ω | smoothAlgebra X y]) ω
        = (m : ℝ)⁻¹ * ‖smoothSum f y (x / m) ω‖ ^ 2 := by
    rw [MeasureTheory.ae_ball_iff A.countable_toSet]
    intro m hm
    exact hrow m (by simpa using hm)
  filter_upwards [hrows] with ω hω
  simp only [Finset.sum_apply]
  exact Finset.sum_congr rfl fun m hm => hω m (by simpa using hm)

theorem summable_smoothIndicator_div_sqrt (y : ℕ) :
    Summable fun n : ℕ =>
      (if n ∈ Nat.smoothNumbers (y + 1) then (1 : ℝ) else 0) / Real.sqrt n := by
  classical
  have hσ : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hsum := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := rpowNegHom hσ) (fun {p} hp => norm_rpowNegHom_prime_lt_one hσ (by norm_num) hp)
    (y + 1)).1
  have hsum' : Summable ((fun n : ℕ => ‖(rpowNegHom hσ) n‖) ∘
      (Subtype.val : Nat.smoothNumbers (y + 1) → ℕ)) := hsum
  rw [summable_subtype_iff_indicator] at hsum'
  refine hsum'.congr fun n => ?_
  by_cases hn : n ∈ Nat.smoothNumbers (y + 1)
  · have hn0 : n ≠ 0 := hn.1
    have hnR : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := Nat.pos_of_ne_zero hn0
      exact_mod_cast this
    rw [Set.indicator_of_mem hn, if_pos hn, rpowNegHom_apply, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnR.le _), Real.sqrt_eq_rpow,
      Real.rpow_neg hnR.le, inv_eq_one_div]
  · rw [Set.indicator_of_notMem hn, if_neg hn, zero_div]

noncomputable def eulerLineIntegral (f : Ω → ArithmeticFunction ℂ) (y : ℝ) (ω : Ω) : ℝ :=
  (Real.log y)⁻¹ * ∫ t : ℝ,
    ‖randomEulerProduct f (⌊y⌋₊ + 1) (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) ω /
      (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2

noncomputable def chaosUnit (f : Ω → ArithmeticFunction ℂ) (y : ℝ) (ω : Ω) : ℝ :=
  (Real.log y)⁻¹ * ∫ h in (0 : ℝ)..1,
    ‖randomEulerProduct f (⌊y⌋₊ + 1) (((1 / 2 : ℝ) : ℂ) + (h : ℂ) * Complex.I) ω‖ ^ 2

omit [MeasurableSpace Ω] in

lemma chaosUnit_nonneg {f : Ω → ArithmeticFunction ℂ} {y : ℝ} (hy : 2 ≤ y) (ω : Ω) :
    0 ≤ chaosUnit f y ω := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  refine mul_nonneg (inv_nonneg.2 hlog.le) ?_
  exact intervalIntegral.integral_nonneg (by norm_num) fun h _ => by positivity

omit [MeasurableSpace Ω] in

lemma eulerLineIntegral_nonneg {f : Ω → ArithmeticFunction ℂ} {y : ℝ} (hy : 2 ≤ y) (ω : Ω) :
    0 ≤ eulerLineIntegral f y ω := by
  have hlog : 0 < Real.log y := Real.log_pos (by linarith)
  exact mul_nonneg (inv_nonneg.2 hlog.le)
    (MeasureTheory.integral_nonneg fun t => by positivity)

theorem integrable_eulerLineIntegral_rpow {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {y q : ℝ} (hy : 2 ≤ y) (hq : 0 ≤ q) :
    Integrable (fun ω => eulerLineIntegral f y ω ^ q) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hae := ae_forall_norm_le_one hX norm_le_one_steinhausLaw (⌊y⌋₊ + 1)
  set C : ℝ := (Real.log y)⁻¹ * (8 * eulerBound (⌊y⌋₊ + 1) ^ 2 * ∑' n : ℤ, shiftWeight 1 n)
    with hCdef
  have hmeas : AEStronglyMeasurable
      (fun ω => eulerLineIntegral (fun ω => compMultExtension fun p => X p ω) y ω ^ q) μ := by
    have h1 := (measurable_lineFunctional (1 / 2) (⌊y⌋₊ + 1)).comp
      (measurable_pi_lambda fun p : Nat.Primes => hX.measurable (p : ℕ) p.2)
    have hmap : Measurable fun ω =>
        ((Real.log y)⁻¹ * lineFunctional (1 / 2) (⌊y⌋₊ + 1)
          (fun p : Nat.Primes => X (p : ℕ) ω)) ^ q := by fun_prop
    refine hmap.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [lineFunctional_eq (1 / 2) (by norm_num) hω]
    rfl
  have hbd : ∀ᵐ ω ∂μ,
      ‖eulerLineIntegral (fun ω => compMultExtension fun p => X p ω) y ω ^ q‖ ≤ C ^ q := by
    filter_upwards [hae] with ω hω
    have hnn : 0 ≤ eulerLineIntegral (fun ω => compMultExtension fun p => X p ω) y ω :=
      eulerLineIntegral_nonneg hy ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn q)]
    refine Real.rpow_le_rpow hnn ?_ hq
    rw [eulerLineIntegral, hCdef]
    exact mul_le_mul_of_nonneg_left (integral_lineDivSq_le (1 / 2) (by norm_num) hω)
      (inv_nonneg.2 hlog.le)
  exact (memLp_top_of_bound hmeas _ hbd).integrable le_top

theorem integrable_chaosUnit_rpow {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) {y q : ℝ} (hy : 2 ≤ y) (hq : 0 ≤ q) :
    Integrable (fun ω => chaosUnit f y ω ^ q) μ := by
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  haveI := hX.isProbabilityMeasure
  have hlog : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hae := ae_forall_norm_le_one hX norm_le_one_steinhausLaw (⌊y⌋₊ + 1)
  set C : ℝ := (Real.log y)⁻¹ * eulerBound (⌊y⌋₊ + 1) ^ 2 with hCdef
  have hmeas : AEStronglyMeasurable
      (fun ω => chaosUnit (fun ω => compMultExtension fun p => X p ω) y ω ^ q) μ := by
    have h1 := (measurable_unitFunctional (1 / 2) (⌊y⌋₊ + 1)).comp
      (measurable_pi_lambda fun p : Nat.Primes => hX.measurable (p : ℕ) p.2)
    have hmap : Measurable fun ω =>
        ((Real.log y)⁻¹ * unitFunctional (1 / 2) (⌊y⌋₊ + 1)
          (fun p : Nat.Primes => X (p : ℕ) ω)) ^ q := by fun_prop
    refine hmap.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with ω hω
    rw [unitFunctional_eq (1 / 2) (by norm_num) hω, chaosUnit,
      intervalIntegral.integral_of_le zero_le_one]
    rfl
  have hbd : ∀ᵐ ω ∂μ,
      ‖chaosUnit (fun ω => compMultExtension fun p => X p ω) y ω ^ q‖ ≤ C ^ q := by
    filter_upwards [hae] with ω hω
    have hnn : 0 ≤ chaosUnit (fun ω => compMultExtension fun p => X p ω) y ω :=
      chaosUnit_nonneg hy ω
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn q)]
    refine Real.rpow_le_rpow hnn ?_ hq
    rw [chaosUnit, intervalIntegral.integral_of_le zero_le_one, hCdef]
    exact mul_le_mul_of_nonneg_left (integral_unit_le (1 / 2) (by norm_num) hω)
      (inv_nonneg.2 hlog.le)
  exact (memLp_top_of_bound hmeas _ hbd).integrable le_top

noncomputable def compMultCpowHom (x : ℕ → ℂ) (s : ℂ) : ℕ →* ℂ where
  toFun n := compMultExtension x n * (n : ℂ) ^ (-s)
  map_one' := by simp
  map_mul' m n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have hcast : ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
      have h := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) m)
        (Nat.cast_nonneg (α := ℝ) n) (-s)
      push_cast at h ⊢
      exact h
    rw [compMultExtension_apply_mul x hm.ne' hn.ne', hcast]
    ring

lemma compMultCpowHom_apply (x : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    compMultCpowHom x s n = compMultExtension x n * (n : ℂ) ^ (-s) := rfl

noncomputable def smoothCoeff (f : Ω → ArithmeticFunction ℂ) (y : ℕ) (ω : Ω) (n : ℕ) : ℂ :=
  if n ∈ Nat.smoothNumbers (y + 1) then f ω n else 0

theorem dirichletSeries_smoothCoeff_eq {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}
    (hf : IsSteinhausRMF f μ) (y : ℕ) :
    ∀ᵐ ω ∂μ, ∀ s : ℂ, 0 < s.re →
      dirichletSeries (smoothCoeff f y ω) s = randomEulerProduct f (y + 1) s ω := by
  classical
  obtain ⟨X, hX, rfl⟩ := hf.exists_primeValues
  have hmeasP : Measurable fun z : ℂ => ‖z‖ ≤ 1 :=
    measurableSet_setOf.1 (measurableSet_le measurable_norm measurable_const)
  have hall : ∀ᵐ ω ∂μ, ∀ p : ℕ, p.Prime → ‖X p ω‖ ≤ 1 := by
    rw [MeasureTheory.ae_all_iff]
    intro p
    rw [MeasureTheory.ae_all_iff]
    intro hp
    exact ((hX.hasLaw p hp).ae_iff hmeasP).2 norm_le_one_steinhausLaw
  filter_upwards [hall] with ω hω
  intro s hs
  
  have hlt : ∀ {p : ℕ}, p.Prime → ‖compMultCpowHom (fun p => X p ω) s p‖ < 1 := by
    intro p hp
    rw [compMultCpowHom_apply, norm_mul,
      compMultExtension_apply_prime _ hp, Complex.norm_natCast_cpow_of_pos hp.pos,
      Complex.neg_re]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt1 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hpos : (0 : ℝ) < (p : ℝ) ^ (-s.re) :=
      Real.rpow_pos_of_pos (by linarith) _
    nlinarith [hω p hp, norm_nonneg (X p ω)]
  have hprod := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := compMultCpowHom (fun p => X p ω) s) hlt (y + 1)).2
  
  have hds : dirichletSeries (smoothCoeff (fun ω => compMultExtension fun p => X p ω) y ω) s
      = ∑' m : Nat.smoothNumbers (y + 1), compMultCpowHom (fun p => X p ω) s m := by
    rw [tsum_subtype, dirichletSeries]
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ Nat.smoothNumbers (y + 1)
    · rw [Set.indicator_of_mem hn, smoothCoeff, if_pos hn, compMultCpowHom_apply,
        Complex.cpow_neg, div_eq_mul_inv]
    · rw [Set.indicator_of_notMem hn, smoothCoeff, if_neg hn, zero_div]
  rw [hds, hprod.tsum_eq, randomEulerProduct_compMult_eq hs
    (fun p hp => hω p (Nat.prime_of_mem_primesBelow hp))]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [compMultCpowHom_apply, compMultExtension_apply_prime _ (Nat.prime_of_mem_primesBelow hp)]

end RMF
end HarperUnit73

/- Source: RMF.NumberTheory.StrongPNT -/
section HarperUnit74
open Filter Asymptotics Real Chebyshev

namespace RMF

lemma rpow_tenth_le_self {L : ℝ} (hL : 1 ≤ L) : L ^ ((1 : ℝ) / 10) ≤ L := by
  calc L ^ ((1 : ℝ) / 10) ≤ L ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = L := Real.rpow_one L

lemma sqrt_mul_log_isBigO_exp {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 3) :
    (fun x : ℝ => 2 * Real.sqrt x * Real.log x) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) := by
  refine isBigO_iff.2 ⟨12, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by linarith [Real.exp_one_gt_d9]) hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : (1 : ℝ) ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at h
  have hL0 : (0 : ℝ) ≤ Real.log x := by linarith
  
  have hlog6 : Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
    calc Real.log x ≤ x ^ ((1 : ℝ) / 6) / (1 / 6) := by
          simpa using Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 1 / 6)
      _ = 6 * x ^ ((1 : ℝ) / 6) := by ring
  
  have hsqrt : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
  have hprod : 2 * Real.sqrt x * Real.log x ≤ 12 * x ^ ((2 : ℝ) / 3) := by
    have h1 : (0 : ℝ) ≤ 2 * Real.sqrt x := by positivity
    have h2 := mul_le_mul_of_nonneg_left hlog6 h1
    have hxx : x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 6) = x ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hx0]
      norm_num
    calc 2 * Real.sqrt x * Real.log x ≤ 2 * Real.sqrt x * (6 * x ^ ((1 : ℝ) / 6)) := h2
      _ = 12 * (x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 6)) := by rw [hsqrt]; ring
      _ = 12 * x ^ ((2 : ℝ) / 3) := by rw [hxx]
  
  have hxe : x ^ ((2 : ℝ) / 3) = x * Real.exp (-(Real.log x / 3)) := by
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_log hx0]
    rw [← Real.exp_add]
    · congr 1
      rw [Real.log_exp]
      ring
  have hexp : Real.exp (-(Real.log x / 3)) ≤ Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 : Real.log x ^ ((1 : ℝ) / 10) ≤ Real.log x := rpow_tenth_le_self hL1
    have h2 : c * Real.log x ^ ((1 : ℝ) / 10) ≤ (1 / 3) * Real.log x := by
      have h3 : c * Real.log x ^ ((1 : ℝ) / 10) ≤ c * Real.log x :=
        mul_le_mul_of_nonneg_left h1 hc0.le
      nlinarith [Real.rpow_nonneg hL0 ((1 : ℝ) / 10)]
    linarith
  have hfin : 2 * Real.sqrt x * Real.log x
      ≤ 12 * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
    calc 2 * Real.sqrt x * Real.log x ≤ 12 * x ^ ((2 : ℝ) / 3) := hprod
      _ = 12 * (x * Real.exp (-(Real.log x / 3))) := by rw [hxe]
      _ ≤ 12 * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
          have := mul_le_mul_of_nonneg_left hexp hx0.le
          linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt x * Real.log x),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))]
  linarith

theorem theta_sub_id_isBigO_exp :
    ∃ c > 0, (θ - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)) := by
  obtain ⟨c, hc0, hc⟩ := MediumPNT
  refine ⟨min c (1 / 3), lt_min hc0 (by norm_num), ?_⟩
  have hmin0 : (0 : ℝ) < min c (1 / 3) := lt_min hc0 (by norm_num)
  have hmin3 : min c (1 / 3) ≤ 1 / 3 := min_le_right _ _
  have hminc : min c (1 / 3) ≤ c := min_le_left _ _
  
  have hψ : (ψ - id) =O[atTop]
      fun x : ℝ => x * Real.exp (-(min c (1 / 3)) * Real.log x ^ ((1 : ℝ) / 10)) := by
    refine hc.trans (isBigO_iff.2 ⟨1, ?_⟩)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : (0 : ℝ) < x := by linarith
    have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
    have hr0 : (0 : ℝ) ≤ Real.log x ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hL0 _
    have hle : Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))
        ≤ Real.exp (-(min c (1 / 3)) * Real.log x ^ ((1 : ℝ) / 10)) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))),
      abs_of_nonneg (by positivity :
        (0 : ℝ) ≤ x * Real.exp (-(min c (1 / 3)) * Real.log x ^ ((1 : ℝ) / 10)))]
    nlinarith [mul_le_mul_of_nonneg_left hle hx0.le]
  
  have hθψ : (θ - ψ) =O[atTop]
      fun x : ℝ => x * Real.exp (-(min c (1 / 3)) * Real.log x ^ ((1 : ℝ) / 10)) := by
    refine IsBigO.trans (isBigO_iff.2 ⟨1, ?_⟩) (sqrt_mul_log_isBigO_exp hmin0 hmin3)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have h := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
    have hL0 : (0 : ℝ) ≤ Real.log x := Real.log_nonneg hx
    have hnn : (0 : ℝ) ≤ 2 * Real.sqrt x * Real.log x :=
      mul_nonneg (by positivity) hL0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
    simp only [Pi.sub_apply]
    rw [← neg_sub, abs_neg]
    linarith
  have hsplit : θ - id = (ψ - id) + (θ - ψ) := by ring
  exact hsplit ▸ hψ.add hθψ

lemma pow_ten_le_exp {y : ℝ} (hy : 0 ≤ y) : y ^ 10 ≤ 10 ^ 10 * Real.exp y := by
  have h1 : y / 10 ≤ Real.exp (y / 10) := by
    linarith [Real.add_one_le_exp (y / 10)]
  have h2 : (y / 10) ^ 10 ≤ Real.exp (y / 10) ^ 10 :=
    pow_le_pow_left₀ (by linarith) h1 10
  have h3 : Real.exp (y / 10) ^ 10 = Real.exp y := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h3] at h2
  calc y ^ 10 = 10 ^ 10 * (y / 10) ^ 10 := by ring
    _ ≤ 10 ^ 10 * Real.exp y := by linarith

lemma mul_exp_neg_rpow_le {a L : ℝ} (ha : 0 < a) (hL : 1 ≤ L) :
    L * Real.exp (-a * L ^ ((1 : ℝ) / 10)) ≤ (10 / a) ^ 10 := by
  set u : ℝ := L ^ ((1 : ℝ) / 10) with hudef
  have hu0 : (0 : ℝ) < u := Real.rpow_pos_of_pos (by linarith) _
  have huL : u ^ (10 : ℕ) = L := by
    rw [hudef, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 10)) 10, ← Real.rpow_mul (by linarith)]
    norm_num
  have hau : (0 : ℝ) ≤ a * u := by positivity
  have hpow := pow_ten_le_exp hau
  have hexp0 : (0 : ℝ) < Real.exp (-a * u) := Real.exp_pos _
  have hcancel : Real.exp (a * u) * Real.exp (-a * u) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hkey : L * Real.exp (-a * u) ≤ (10 / a) ^ 10 := by
    have h1 : a ^ 10 * L = (a * u) ^ 10 := by rw [← huL]; ring
    have h2 : a ^ 10 * L ≤ 10 ^ 10 * Real.exp (a * u) := by rw [h1]; exact hpow
    have h3 : a ^ 10 * (L * Real.exp (-a * u))
        ≤ 10 ^ 10 * (Real.exp (a * u) * Real.exp (-a * u)) := by
      have := mul_le_mul_of_nonneg_right h2 hexp0.le
      nlinarith
    rw [hcancel, mul_one] at h3
    have ha10 : (0 : ℝ) < a ^ 10 := by positivity
    rw [div_pow]
    rw [le_div_iff₀ ha10]
    nlinarith
  exact hkey

theorem exists_abs_theta_sub_le_exp :
    ∃ c > 0, ∃ C ≥ 0, ∃ x₀ ≥ 2, ∀ x ≥ x₀,
      |θ x - x| ≤ C * (x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) := by
  obtain ⟨c, hc0, hbig⟩ := theta_sub_id_isBigO_exp
  obtain ⟨C, hC0, hev⟩ := isBigO_iff'.1 hbig
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨c, hc0, C, hC0.le, max N 2, le_max_right _ _, fun x hx => ?_⟩
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have h := hN x hxN
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at h
  rwa [abs_of_nonneg (by positivity :
    (0 : ℝ) ≤ x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))] at h

set_option maxHeartbeats 800000 in

theorem exists_abs_cos_prime_sum_block_le_wide :
    ∃ K c y₀ : ℝ, 0 < K ∧ 0 < c ∧ 2 ≤ y₀ ∧
      ∀ τ : ℝ, 0 < τ → ∀ y₁ y₂ : ℝ, y₀ ≤ y₁ → y₁ ≤ y₂ →
        Real.log y₂ ≤ 3 * Real.log y₁ →
        τ ^ 2 ≤ Real.exp (c / 2 * Real.log y₁ ^ ((1 : ℝ) / 10)) →
        |∑ p ∈ Finset.Ioc ⌊y₁⌋₊ ⌊y₂⌋₊ with Nat.Prime p, Real.cos (τ * Real.log p) / p|
          ≤ K / (τ * Real.log y₁) := by
  obtain ⟨c, hc0, C₀, hC₀, x₀, hx₀2, hE⟩ := exists_abs_theta_sub_le_exp
  refine ⟨3 + 36 * C₀ + 9 / 2 * C₀ * (4 * (20 / c) ^ 10 + 3 * (10 / c) ^ 10), c,
    max x₀ (Real.exp 1), by positivity, hc0, le_trans hx₀2 (le_max_left _ _), ?_⟩
  intro τ hτ y₁ y₂ hy₁ hy hlog2 hτ2
  have hy₁x₀ : x₀ ≤ y₁ := le_trans (le_max_left _ _) hy₁
  have hy₁e : Real.exp 1 ≤ y₁ := le_trans (le_max_right _ _) hy₁
  have hy₁2 : (2 : ℝ) ≤ y₁ := le_trans hx₀2 hy₁x₀
  set L : ℝ := Real.log y₁ with hLdef
  have hL1 : (1 : ℝ) ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) hy₁e
    rwa [Real.log_exp] at h
  have hL0 : (0 : ℝ) < L := by linarith
  have hr0 : (0 : ℝ) ≤ L ^ ((1 : ℝ) / 10) := Real.rpow_nonneg hL0.le _
  set E : ℝ := Real.exp (-c * L ^ ((1 : ℝ) / 10)) with hEdef
  have hE0 : (0 : ℝ) < E := Real.exp_pos _
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set Cy : ℝ := 9 * C₀ * E * L ^ 2 with hCydef
  have hCy0 : (0 : ℝ) ≤ Cy := by positivity
  
  have hEy : ∀ t : ℝ, y₁ ≤ t → t ≤ y₂ →
      |Chebyshev.theta t - t| ≤ Cy * t / Real.log t ^ 2 := by
    intro s hs1 hs2
    have hs0 : (0 : ℝ) < s := by linarith
    have hLs : L ≤ Real.log s := Real.log_le_log (by linarith) hs1
    have hLs0 : (0 : ℝ) < Real.log s := by linarith
    have hLs2 : Real.log s ≤ 3 * L := le_trans (Real.log_le_log (by linarith) hs2) hlog2
    have h1 := hE s (le_trans hy₁x₀ hs1)
    have h2 : Real.exp (-c * Real.log s ^ ((1 : ℝ) / 10)) ≤ E := by
      refine Real.exp_le_exp.2 ?_
      have h3 : L ^ ((1 : ℝ) / 10) ≤ Real.log s ^ ((1 : ℝ) / 10) :=
        Real.rpow_le_rpow hL0.le hLs (by norm_num)
      nlinarith
    have h4 : |Chebyshev.theta s - s| ≤ C₀ * s * E := by
      have h5 : C₀ * (s * Real.exp (-c * Real.log s ^ ((1 : ℝ) / 10))) ≤ C₀ * (s * E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hs0.le) hC₀
      nlinarith
    have h6 : C₀ * s * E ≤ Cy * s / Real.log s ^ 2 := by
      rw [hCydef, le_div_iff₀ (by positivity)]
      have h7 : Real.log s ^ 2 ≤ 9 * L ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hC₀ hs0.le) hE0.le]
    linarith
  refine (abs_cos_prime_sum_block_le hτ hCy0 hEy hy₁2 hy).trans ?_
  
  set S : ℝ := Real.exp (c / 2 * L ^ ((1 : ℝ) / 10)) with hSdef
  have hS0 : (0 : ℝ) < S := Real.exp_pos _
  have hES : E * S = Real.exp (-(c / 2) * L ^ ((1 : ℝ) / 10)) := by
    rw [hEdef, hSdef, ← Real.exp_add]
    congr 1
    ring
  have hEL : L * E ≤ (10 / c) ^ 10 := mul_exp_neg_rpow_le hc0 hL1
  have hELS : L * (E * S) ≤ (20 / c) ^ 10 := by
    rw [hES]
    have h := mul_exp_neg_rpow_le (by linarith : (0 : ℝ) < c / 2) hL1
    calc L * Real.exp (-(c / 2) * L ^ ((1 : ℝ) / 10)) ≤ (10 / (c / 2)) ^ 10 := h
      _ = (20 / c) ^ 10 := by rw [show (10 : ℝ) / (c / 2) = 20 / c by field_simp; norm_num]
  have hτS : τ ≤ 1 + S := by nlinarith [sq_nonneg (τ - 1)]
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < τ * L), add_mul, add_mul]
  have e1 : 3 / (τ * L) * (τ * L) = 3 := by field_simp
  have e2 : 2 * Cy / L ^ 3 * (τ * L) = 18 * C₀ * (E * τ) := by
    rw [hCydef]
    field_simp
    ring
  have e3 : Cy * (|τ| + 3) / (2 * L ^ 2) * (τ * L)
      = 9 / 2 * C₀ * (E * L * (τ ^ 2 + 3 * τ)) := by
    rw [abs_of_pos hτ, hCydef]
    field_simp
  rw [e1, e2, e3]
  have hbound1 : 18 * C₀ * (E * τ) ≤ 36 * C₀ := by
    have h1 : E * τ ≤ E * (1 + S) := mul_le_mul_of_nonneg_left hτS hE0.le
    have h2 : E * (1 + S) = E + E * S := by ring
    have h3 : E * S ≤ 1 := by
      rw [hES]
      exact Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have hbound2 : 9 / 2 * C₀ * (E * L * (τ ^ 2 + 3 * τ))
      ≤ 9 / 2 * C₀ * (4 * (20 / c) ^ 10 + 3 * (10 / c) ^ 10) := by
    have h1 : τ ^ 2 + 3 * τ ≤ 4 * S + 3 := by nlinarith
    have h2 : E * L * (τ ^ 2 + 3 * τ) ≤ E * L * (4 * S + 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : E * L * (4 * S + 3) = 4 * (L * (E * S)) + 3 * (L * E) := by ring
    nlinarith
  linarith

end RMF
end HarperUnit74

/- Source: RMF.NumberTheory.MertensBlock -/
section HarperUnit75
open Finset

namespace RMF

lemma mertens_error_const_nonneg : (0 : ℝ) ≤ Real.log 4 + 6 + Mertens.E₁ := by
  have h := Mertens.E₂p.abs_le (x := 2) le_rfl
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : (0 : ℝ) ≤ (Real.log 4 + 6 + Mertens.E₁) / Real.log 2 :=
    le_trans (abs_nonneg _) h
  rwa [le_div_iff₀ hlog, zero_mul] at h0

theorem abs_sum_prime_Ioc_inv_sub_log_log_sub_le (x y : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y) :
    |(∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p)
        - (Real.log (Real.log y) - Real.log (Real.log x))| ≤ 20 / Real.log x := by
  set K : ℝ := Real.log 4 + 6 + Mertens.E₁ with hK
  have hK10 : K ≤ 10 := by
    have hE := Mertens.E₁.le
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    rw [hK, hlog4]
    linarith [Real.log_two_lt_d9]
  have hy : (2 : ℝ) ≤ y := hx.trans hxy
  have hlx : (0 : ℝ) < Real.log x := Real.log_pos (by linarith)
  have hly : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hlxy : Real.log x ≤ Real.log y := Real.log_le_log (by linarith) hxy
  
  have hfloor : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_mono hxy
  have hsplit : (∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with Nat.Prime p, (1 : ℝ) / p)
      + (∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p)
      = ∑ p ∈ Finset.Ioc 0 ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p := by
    simp only [Finset.sum_filter]
    exact Finset.sum_Ioc_consecutive _ (Nat.zero_le _) hfloor
  have hxeq := Mertens.sum_prime_div_eq x
  have hyeq := Mertens.sum_prime_div_eq y
  have hEx := Mertens.E₂p.abs_le hx
  have hEy := Mertens.E₂p.abs_le hy
  
  have hblock : (∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p)
      - (Real.log (Real.log y) - Real.log (Real.log x))
      = Mertens.E₂p y - Mertens.E₂p x := by
    rw [← hsplit] at hyeq
    rw [hxeq] at hyeq
    linarith
  rw [hblock]
  
  have h1 : |Mertens.E₂p y| ≤ K / Real.log x :=
    hEy.trans (div_le_div_of_nonneg_left mertens_error_const_nonneg hlx hlxy)
  have h2 : |Mertens.E₂p x| ≤ K / Real.log x := hEx
  have h3 : |Mertens.E₂p y - Mertens.E₂p x| ≤ |Mertens.E₂p y| + |Mertens.E₂p x| :=
    abs_sub _ _
  have h4 : (0 : ℝ) < 1 / Real.log x := by positivity
  calc |Mertens.E₂p y - Mertens.E₂p x| ≤ K / Real.log x + K / Real.log x := by linarith
    _ ≤ 20 / Real.log x := by
        rw [show K / Real.log x + K / Real.log x = 2 * K / Real.log x by ring]
        gcongr
        linarith

theorem sum_prime_Ioc_inv_le_of_log_le {y z : ℕ} {Λ : ℝ} (hy : 2 ≤ y) (hyz : y ≤ z)
    (hΛ : 1 ≤ Λ) (hlog : Real.log z ≤ Λ * Real.log y) :
    (∑ p ∈ Finset.Ioc y z with Nat.Prime p, (1 : ℝ) / p)
      ≤ Real.log Λ + 20 / Real.log 2 := by
  have hy2 : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have hyzR : (y : ℝ) ≤ (z : ℝ) := by exact_mod_cast hyz
  have hly : (0 : ℝ) < Real.log y := Real.log_pos (by linarith)
  have hlz : (0 : ℝ) < Real.log z := lt_of_lt_of_le hly (Real.log_le_log (by linarith) hyzR)
  have hkey := abs_sum_prime_Ioc_inv_sub_log_log_sub_le (y : ℝ) (z : ℝ) hy2 hyzR
  rw [Nat.floor_natCast, Nat.floor_natCast] at hkey
  
  have hΛ0 : (0 : ℝ) < Λ := lt_of_lt_of_le zero_lt_one hΛ
  have hmain : Real.log (Real.log z) ≤ Real.log Λ + Real.log (Real.log y) := by
    have h := Real.log_le_log hlz hlog
    rwa [Real.log_mul (ne_of_gt hΛ0) (ne_of_gt hly)] at h
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2y : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy2
  have herr : 20 / Real.log y ≤ 20 / Real.log 2 :=
    div_le_div_of_nonneg_left (by norm_num) hlog2 hl2y
  have hub := (abs_le.1 hkey).2
  linarith

lemma rpow_neg_one_sub_two_mul_bounds_of_le {t y σ η : ℝ} (ht : 1 ≤ t) (hty : t ≤ y)
    (hσ : |σ| * Real.log y ≤ η) :
    Real.exp (-(2 * η)) * (1 / t) ≤ t ^ (-1 - 2 * σ)
      ∧ t ^ (-1 - 2 * σ) ≤ Real.exp (2 * η) * (1 / t) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hσt : |σ| * Real.log t ≤ η :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 hty) (abs_nonneg σ)) hσ
  have hsplit : t ^ (-1 - 2 * σ) = t ^ (-(2 * σ)) * (1 / t) := by
    rw [show (-1 - 2 * σ : ℝ) = -(2 * σ) - 1 by ring, Real.rpow_sub ht0, Real.rpow_one,
      div_eq_mul_one_div]
  have hinv : (0 : ℝ) ≤ 1 / t := by positivity
  rw [hsplit]
  exact ⟨mul_le_mul_of_nonneg_right (le_rpow_neg_two_mul_of_le ht hσt) hinv,
    mul_le_mul_of_nonneg_right (rpow_neg_two_mul_le_of_le ht hσt) hinv⟩

lemma rpow_neg_one_sub_two_mul_bounds {t y σ : ℝ} (ht : 1 ≤ t) (hty : t ≤ y)
    (hσ : |σ| * Real.log y ≤ 1) :
    Real.exp (-2) * (1 / t) ≤ t ^ (-1 - 2 * σ) ∧ t ^ (-1 - 2 * σ) ≤ Real.exp 2 * (1 / t) := by
  simpa using rpow_neg_one_sub_two_mul_bounds_of_le ht hty hσ

theorem sum_prime_Ioc_rpow_bounds_of_le {x y σ η : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hσ : |σ| * Real.log y ≤ η) :
    Real.exp (-(2 * η)) * (∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p)
        ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ)
      ∧ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ)
        ≤ Real.exp (2 * η) * (∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (1 : ℝ) / p) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hkey : ∀ p ∈ {p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime p},
      Real.exp (-(2 * η)) * ((1 : ℝ) / p) ≤ (p : ℝ) ^ (-1 - 2 * σ)
        ∧ (p : ℝ) ^ (-1 - 2 * σ) ≤ Real.exp (2 * η) * ((1 : ℝ) / p) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hfx : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      have : 1 ≤ p := by omega
      exact_mod_cast this
    have hpy : (p : ℝ) ≤ y :=
      le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hy0)
    exact rpow_neg_one_sub_two_mul_bounds_of_le hp1 hpy hσ
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (hkey p hp).1
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (hkey p hp).2

theorem sum_prime_Ioc_rpow_mertens_bounds_of_le (x y σ η : ℝ) (hx : 2 ≤ x) (hxy : x ≤ y)
    (hσ : |σ| * Real.log y ≤ η) :
      Real.exp (-(2 * η)) * (Real.log (Real.log y) - Real.log (Real.log x) - 20 / Real.log x)
          ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ)
        ∧ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ)
          ≤ Real.exp (2 * η)
            * (Real.log (Real.log y) - Real.log (Real.log x) + 20 / Real.log x) := by
  obtain ⟨hlo, hhi⟩ := sum_prime_Ioc_rpow_bounds_of_le hx hxy hσ
  have hm := abs_le.1 (abs_sum_prime_Ioc_inv_sub_log_log_sub_le x y hx hxy)
  have he₁ : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
  have he₂ : (0 : ℝ) < Real.exp (2 * η) := Real.exp_pos _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ he₁.le) hlo
    linarith [hm.1]
  · refine le_trans hhi (mul_le_mul_of_nonneg_left ?_ he₂.le)
    linarith [hm.2]

theorem sum_prime_block_rpow_bounds_of_le (X σ η : ℝ) (hX : Real.exp (Real.exp 1) ≤ X)
    (hσ : |σ| * Real.log X ≤ η) :
      Real.exp (-(2 * η)) * (1 - 60 / Real.log X)
          ≤ ∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p,
              (p : ℝ) ^ (-1 - 2 * σ)
        ∧ ∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p,
              (p : ℝ) ^ (-1 - 2 * σ)
          ≤ Real.exp (2 * η) * (1 + 60 / Real.log X) := by
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlX : Real.exp 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hlX0 : (0 : ℝ) < Real.log X := lt_of_lt_of_le he0 hlX
  
  have hx0 : (0 : ℝ) < X ^ (Real.exp 1)⁻¹ := Real.rpow_pos_of_pos hX0 _
  have hlogx : Real.log (X ^ (Real.exp 1)⁻¹) = Real.log X / Real.exp 1 := by
    rw [Real.log_rpow hX0, inv_mul_eq_div]
  have hlogx0 : (0 : ℝ) < Real.log (X ^ (Real.exp 1)⁻¹) := by
    rw [hlogx]; positivity
  have hx2 : (2 : ℝ) ≤ X ^ (Real.exp 1)⁻¹ := by
    refine le_trans he1 ((Real.le_log_iff_exp_le hx0).1 ?_)
    rw [hlogx, le_div_iff₀ he0, one_mul]
    exact hlX
  have hxX : X ^ (Real.exp 1)⁻¹ ≤ X := by
    refine (Real.log_le_log_iff hx0 hX0).1 ?_
    rw [hlogx, div_le_iff₀ he0]
    nlinarith
  
  have hll : Real.log (Real.log X) - Real.log (Real.log (X ^ (Real.exp 1)⁻¹)) = 1 := by
    rw [hlogx, Real.log_div hlX0.ne' he0.ne', Real.log_exp]
    ring
  
  have hCdiv : (20 : ℝ) / Real.log (X ^ (Real.exp 1)⁻¹) = 20 * Real.exp 1 / Real.log X := by
    rw [hlogx, div_div_eq_mul_div, mul_comm]
  obtain ⟨hlo, hhi⟩ :=
    sum_prime_Ioc_rpow_mertens_bounds_of_le (X ^ (Real.exp 1)⁻¹) X σ η hx2 hxX hσ
  rw [hll, hCdiv] at hlo hhi
  have h60 : (20 : ℝ) * Real.exp 1 / Real.log X ≤ 60 / Real.log X := by
    gcongr
    linarith [Real.exp_one_lt_d9]
  have he₁ : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
  have he₂ : (0 : ℝ) < Real.exp (2 * η) := Real.exp_pos _
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ he₁.le) hlo
    linarith
  · refine le_trans hhi (mul_le_mul_of_nonneg_left ?_ he₂.le)
    linarith

theorem sum_prime_block_rpow_le_of_nonneg (X σ : ℝ) (hX : Real.exp (Real.exp 1) ≤ X)
    (hσ : 0 ≤ σ) :
    ∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ)
      ≤ 1 + 60 / Real.log X := by
  have h0 := (sum_prime_block_rpow_bounds_of_le X 0 0 hX (by simp)).2
  rw [mul_zero, Real.exp_zero, one_mul] at h0
  refine le_trans (Finset.sum_le_sum fun p hp => ?_) h0
  have hpp : Nat.Prime p := (Finset.mem_filter.1 hp).2
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpp.one_lt.le
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)

theorem sum_prime_block_rpow_bounds (X σ : ℝ) (hX : Real.exp (Real.exp 1) ≤ X)
    (hσ : |σ| * Real.log X ≤ 1) :
      Real.exp (-2) * (1 - 60 / Real.log X)
          ≤ ∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p,
              (p : ℝ) ^ (-1 - 2 * σ)
        ∧ ∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p,
              (p : ℝ) ^ (-1 - 2 * σ)
          ≤ Real.exp 2 * (1 + 60 / Real.log X) := by
  simpa using sum_prime_block_rpow_bounds_of_le X σ 1 hX hσ

theorem abs_sum_prime_block_rpow_sub_one_le (X σ η : ℝ) (hη : 0 ≤ η)
    (hX : Real.exp (Real.exp 1) ≤ X) (hσ : |σ| * Real.log X ≤ η) :
    |(∑ p ∈ Finset.Ioc ⌊X ^ (Real.exp 1)⁻¹⌋₊ ⌊X⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - 2 * σ))
        - 1|
      ≤ (Real.exp (2 * η) - 1) + Real.exp (2 * η) * (60 / Real.log X) := by
  obtain ⟨hlo, hhi⟩ := sum_prime_block_rpow_bounds_of_le X σ η hX hσ
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hlX : Real.exp 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).2 hX
  have hlX0 : (0 : ℝ) < Real.log X := lt_of_lt_of_le (Real.exp_pos 1) hlX
  have hd : (0 : ℝ) ≤ 60 / Real.log X := by positivity
  have ha : (0 : ℝ) < Real.exp (2 * η) := Real.exp_pos _
  have hb : (0 : ℝ) < Real.exp (-(2 * η)) := Real.exp_pos _
  
  have hab : Real.exp (2 * η) * Real.exp (-(2 * η)) = 1 := by
    rw [← Real.exp_add]; simp
  have hsum2 : (2 : ℝ) ≤ Real.exp (2 * η) + Real.exp (-(2 * η)) := by
    nlinarith [sq_nonneg (Real.exp (2 * η) - 1), hab, ha, hb]
  
  have hle : Real.exp (-(2 * η)) ≤ Real.exp (2 * η) := Real.exp_le_exp.2 (by linarith)
  rw [abs_le]
  constructor
  · nlinarith [hlo, hd, hsum2, hle]
  · nlinarith [hhi, hd, ha]

lemma sum_prime_Ioc_rpow_sq_block_le {a s : ℝ} (ha : 2 ≤ a) (hs : 0 ≤ s) :
    (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
      ≤ Real.exp (-(s * Real.log a)) * (Real.log 2 + 20 / Real.log a) := by
  have ha0 : (0 : ℝ) < a := by linarith
  have hla : (0 : ℝ) < Real.log a := Real.log_pos (by linarith)
  have haa : a ≤ a ^ 2 := by nlinarith
  
  have hmain : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
      ≤ ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, a ^ (-s) * ((1 : ℝ) / p) := by
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hap : a < (p : ℝ) := (Nat.floor_lt ha0.le).1 hp.1.1
    have hp0 : (0 : ℝ) < (p : ℝ) := lt_trans ha0 hap
    have hsplit : (p : ℝ) ^ (-1 - s) = (p : ℝ) ^ (-s) * (p : ℝ) ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hp0]
      ring_nf
    have hw : (p : ℝ) ^ (-s) ≤ a ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos ha0 hap.le (by linarith)
    rw [hsplit, Real.rpow_neg_one, one_div]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  refine le_trans hmain ?_
  rw [← Finset.mul_sum]
  
  have hmert := abs_sum_prime_Ioc_inv_sub_log_log_sub_le a (a ^ 2) ha haa
  have hlogsq : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    push_cast
    ring
  have hll : Real.log (Real.log (a ^ 2)) = Real.log 2 + Real.log (Real.log a) := by
    rw [hlogsq, Real.log_mul (by norm_num) hla.ne']
  rw [abs_le] at hmert
  have hmass : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (1 : ℝ) / p)
      ≤ Real.log 2 + 20 / Real.log a := by
    have h := hmert.2
    rw [hll] at h
    linarith
  have hwpos : a ^ (-s) = Real.exp (-(s * Real.log a)) := by
    rw [Real.rpow_def_of_pos ha0]
    ring_nf
  rw [hwpos]
  exact mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le

lemma sum_prime_Ioc_rpow_dyadic_le {s : ℝ} (hs : 0 ≤ s) :
    ∀ (n : ℕ) (a b : ℝ), 2 ≤ a → a ≤ b → Real.log b ≤ 2 ^ n * Real.log a →
      (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
        ≤ (Real.log 2 + 20 / Real.log a)
            * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a))) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hab hlog
    have ha0 : (0 : ℝ) < a := by linarith
    have hb0 : (0 : ℝ) < b := by linarith
    have hba : b ≤ a := by
      have hl : Real.log b ≤ Real.log a := by simpa using hlog
      calc b = Real.exp (Real.log b) := (Real.exp_log hb0).symm
        _ ≤ Real.exp (Real.log a) := Real.exp_le_exp.2 hl
        _ = a := Real.exp_log ha0
    have hfl : ⌊b⌋₊ ≤ ⌊a⌋₊ := Nat.floor_mono hba
    have hempty : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ = ∅ := Finset.Ioc_eq_empty (by omega)
    simp [hempty]
  | succ n ih =>
    intro a b ha hab hlog
    have ha0 : (0 : ℝ) < a := by linarith
    have hla : (0 : ℝ) < Real.log a := Real.log_pos (by linarith)
    have ha2 : (2 : ℝ) ≤ a ^ 2 := by nlinarith
    have haa : a ≤ a ^ 2 := by nlinarith
    have hlogsq : Real.log (a ^ 2) = 2 * Real.log a := by
      rw [Real.log_pow]; push_cast; ring
    have hblock := sum_prime_Ioc_rpow_sq_block_le ha hs
    have hcoef : (0 : ℝ) ≤ Real.log 2 + 20 / Real.log a := by
      have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    have hrest : (0 : ℝ) ≤ (Real.log 2 + 20 / Real.log a)
        * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ (k + 1) * (s * Real.log a))) :=
      mul_nonneg hcoef (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
    have hblock' : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
        ≤ (Real.log 2 + 20 / Real.log a) * Real.exp (-(s * Real.log a)) := by
      rw [mul_comm]; exact hblock
    rw [Finset.sum_range_succ', pow_zero, one_mul]
    have hexpand : (Real.log 2 + 20 / Real.log a)
        * ((∑ k ∈ Finset.range n, Real.exp (-(2 ^ (k + 1) * (s * Real.log a))))
            + Real.exp (-(s * Real.log a)))
        = (Real.log 2 + 20 / Real.log a)
            * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ (k + 1) * (s * Real.log a)))
          + (Real.log 2 + 20 / Real.log a) * Real.exp (-(s * Real.log a)) := by ring
    rw [hexpand]
    rcases le_or_gt b (a ^ 2) with hb | hb
    · 
      have hsub : Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ ⊆ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ :=
        Finset.Ioc_subset_Ioc_right (Nat.floor_mono hb)
      have hmono : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
          ≤ ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hsub)
          fun p _ _ => Real.rpow_nonneg (by positivity) _
      linarith
    · 
      have hsplit : (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊a ^ 2⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
          + (∑ p ∈ Finset.Ioc ⌊a ^ 2⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
          = ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s) := by
        simp only [Finset.sum_filter]
        exact Finset.sum_Ioc_consecutive _ (Nat.floor_mono haa) (Nat.floor_mono hb.le)
      have hlog' : Real.log b ≤ 2 ^ n * Real.log (a ^ 2) := by
        rw [hlogsq]
        calc Real.log b ≤ 2 ^ (n + 1) * Real.log a := hlog
          _ = 2 ^ n * (2 * Real.log a) := by ring
      have hIH := ih (a ^ 2) b ha2 hb.le hlog'
      have hcoef' : Real.log 2 + 20 / Real.log (a ^ 2) ≤ Real.log 2 + 20 / Real.log a := by
        rw [hlogsq]
        have hd : 20 / (2 * Real.log a) ≤ 20 / Real.log a :=
          div_le_div_of_nonneg_left (by norm_num) hla (by linarith)
        linarith
      have hterms : ∀ k ∈ Finset.range n,
          Real.exp (-(2 ^ k * (s * Real.log (a ^ 2))))
            = Real.exp (-(2 ^ (k + 1) * (s * Real.log a))) := by
        intro k _
        rw [hlogsq]
        ring_nf
      rw [Finset.sum_congr rfl hterms] at hIH
      have hsum0 : (0 : ℝ)
          ≤ ∑ k ∈ Finset.range n, Real.exp (-(2 ^ (k + 1) * (s * Real.log a))) :=
        Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
      have hIH' : (∑ p ∈ Finset.Ioc ⌊a ^ 2⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s))
          ≤ (Real.log 2 + 20 / Real.log a)
              * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ (k + 1) * (s * Real.log a))) :=
        le_trans hIH (mul_le_mul_of_nonneg_right hcoef' hsum0)
      linarith

theorem exists_sum_prime_Ioc_rpow_tail_le :
    ∃ C > 0, ∀ (s a b : ℝ), 0 ≤ s → 2 ≤ a → a ≤ b → 1 ≤ s * Real.log a →
      (∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ with Nat.Prime p, (p : ℝ) ^ (-1 - s)) ≤ C := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he1 : Real.exp (-1 : ℝ) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have he0 : (0 : ℝ) < Real.exp (-1 : ℝ) := Real.exp_pos _
  refine ⟨(Real.log 2 + 20 / Real.log 2) * (Real.exp (-1 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹),
    by positivity, fun s a b hs ha hab hL => ?_⟩
  have ha0 : (0 : ℝ) < a := by linarith
  have hla : (0 : ℝ) < Real.log a := Real.log_pos (by linarith)
  have hla2 : Real.log 2 ≤ Real.log a := Real.log_le_log (by norm_num) ha
  have hb0 : (0 : ℝ) < b := by linarith
  
  set n : ℕ := ⌈Real.log b / Real.log a⌉₊ with hn
  have hnge : Real.log b / Real.log a ≤ (n : ℝ) := Nat.le_ceil _
  have h2n : ((n : ℝ)) ≤ 2 ^ n := by
    have := Nat.lt_two_pow_self (n := n)
    have : (n : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  have hlog : Real.log b ≤ 2 ^ n * Real.log a := by
    rw [div_le_iff₀ hla] at hnge
    nlinarith [hnge, h2n, hla]
  refine le_trans (sum_prime_Ioc_rpow_dyadic_le hs n a b ha hab hlog) ?_
  
  have hgeo : ∀ k : ℕ, Real.exp (-(2 ^ k * (s * Real.log a))) ≤ Real.exp (-1 : ℝ) ^ (k + 1) := by
    intro k
    have hk : ((k : ℝ) + 1) ≤ 2 ^ k := by
      have := Nat.lt_two_pow_self (n := k)
      have h : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at h
      have hint : (k : ℝ) + 1 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      push_cast at hint
      linarith
    have hmul : ((k : ℝ) + 1) ≤ 2 ^ k * (s * Real.log a) := by nlinarith [hk, hL]
    calc Real.exp (-(2 ^ k * (s * Real.log a))) ≤ Real.exp (-((k : ℝ) + 1)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (-1 : ℝ) ^ (k + 1) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hsum : (∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a))))
      ≤ Real.exp (-1 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹ := by
    have hstep : (∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a))))
        ≤ ∑ k ∈ Finset.range n, Real.exp (-1 : ℝ) ^ (k + 1) :=
      Finset.sum_le_sum fun k _ => hgeo k
    have hgeom : (∑ k ∈ Finset.range n, Real.exp (-1 : ℝ) ^ (k + 1))
        ≤ Real.exp (-1 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹ := by
      have hfac : ∀ k : ℕ, Real.exp (-1 : ℝ) ^ (k + 1)
          = Real.exp (-1 : ℝ) * Real.exp (-1 : ℝ) ^ k := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => hfac k, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ he0.le
      have hsummable : Summable (fun k : ℕ => Real.exp (-1 : ℝ) ^ k) :=
        summable_geometric_of_lt_one he0.le he1
      calc (∑ k ∈ Finset.range n, Real.exp (-1 : ℝ) ^ k)
          ≤ ∑' k : ℕ, Real.exp (-1 : ℝ) ^ k :=
            hsummable.sum_le_tsum _ (fun k _ => by positivity)
        _ = (1 - Real.exp (-1 : ℝ))⁻¹ := tsum_geometric_of_lt_one he0.le he1
    linarith
  have hcoef : Real.log 2 + 20 / Real.log a ≤ Real.log 2 + 20 / Real.log 2 := by
    have : 20 / Real.log a ≤ 20 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) hl2 hla2
    linarith
  have hsum0 : (0 : ℝ) ≤ ∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a))) :=
    Finset.sum_nonneg fun k _ => (Real.exp_pos _).le
  have hcoef0 : (0 : ℝ) ≤ Real.log 2 + 20 / Real.log a := by positivity
  calc (Real.log 2 + 20 / Real.log a)
        * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a)))
      ≤ (Real.log 2 + 20 / Real.log 2)
        * ∑ k ∈ Finset.range n, Real.exp (-(2 ^ k * (s * Real.log a))) :=
        mul_le_mul_of_nonneg_right hcoef hsum0
    _ ≤ (Real.log 2 + 20 / Real.log 2) * (Real.exp (-1 : ℝ) * (1 - Real.exp (-1 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end RMF
end HarperUnit75

/- Source: RMF.NumberTheory.PrimeTail -/
section HarperUnit76
open Filter MeasureTheory

namespace RMF

noncomputable def rpowLogDiv (t : ℝ) : ℝ := t ^ (-(3 / 2) : ℝ) / Real.log t

lemma rpowLogDiv_nonneg {t : ℝ} (ht : 2 ≤ t) : 0 ≤ rpowLogDiv t := by
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have h : (0 : ℝ) < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  exact div_nonneg h.le hlog.le

lemma rpow_neg_three_halves_mul_inv {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2) : ℝ) * t⁻¹ = t ^ (-(5 / 2) : ℝ) := by
  rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]
  norm_num

lemma rpow_neg_three_halves_mul_self {t : ℝ} (ht : 0 < t) :
    t ^ (-(3 / 2) : ℝ) * t = (Real.sqrt t)⁻¹ := by
  have h1 : t ^ (-(3 / 2) : ℝ) * t ^ (1 : ℝ) = t ^ (-(1 / 2) : ℝ) := by
    rw [← Real.rpow_add ht]; norm_num
  rw [Real.rpow_one] at h1
  rw [h1, Real.rpow_neg ht.le, Real.sqrt_eq_rpow]

lemma hasDerivAt_rpowLogDiv {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt rpowLogDiv
      ((-(3 / 2) * t ^ (-(5 / 2) : ℝ) * Real.log t - t ^ (-(5 / 2) : ℝ)) / Real.log t ^ 2) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
  have hf : HasDerivAt (fun u : ℝ => u ^ (-(3 / 2) : ℝ))
      (-(3 / 2) * t ^ (-(3 / 2) - 1 : ℝ)) t := Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
  have hg : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  refine (hf.div hg hlog).congr_deriv ?_
  rw [show (-(3 / 2) - 1 : ℝ) = -(5 / 2) by norm_num, rpow_neg_three_halves_mul_inv ht0]

lemma differentiableAt_rpowLogDiv {t : ℝ} (ht : 2 ≤ t) :
    DifferentiableAt ℝ rpowLogDiv t := (hasDerivAt_rpowLogDiv ht).differentiableAt

lemma abs_deriv_rpowLogDiv_le {t : ℝ} (ht : 2 ≤ t) :
    |deriv rpowLogDiv t| ≤ 3 * t ^ (-(5 / 2) : ℝ) / Real.log t := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hlow : (0.6931471803 : ℝ) < Real.log t :=
    lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) ht)
  have hr : (0 : ℝ) < t ^ (-(5 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
  rw [(hasDerivAt_rpowLogDiv ht).deriv, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < Real.log t ^ 2), div_le_div_iff₀ (by positivity) hlog]
  have hnum : |(-(3 / 2) * t ^ (-(5 / 2) : ℝ) * Real.log t - t ^ (-(5 / 2) : ℝ))|
      = t ^ (-(5 / 2) : ℝ) * (3 / 2 * Real.log t + 1) := by
    rw [abs_of_nonpos (by nlinarith)]
    ring
  rw [hnum]
  nlinarith [mul_pos hr hlog, hr.le]

lemma continuousOn_deriv_rpowLogDiv {x y : ℝ} (hx : 2 ≤ x) :
    ContinuousOn (deriv rpowLogDiv) (Set.Icc x y) := by
  have hform : Set.EqOn (deriv rpowLogDiv)
      (fun t => (-(3 / 2) * t ^ (-(5 / 2) : ℝ) * Real.log t - t ^ (-(5 / 2) : ℝ))
        / Real.log t ^ 2) (Set.Icc x y) :=
    fun t ht => (hasDerivAt_rpowLogDiv (hx.trans ht.1)).deriv
  refine ContinuousOn.congr ?_ hform
  have hlog : ContinuousOn Real.log (Set.Icc x y) :=
    continuousOn_log_Icc (a := x) (b := y) (by linarith)
  have hrpow : ContinuousOn (fun t : ℝ => t ^ (-(5 / 2) : ℝ)) (Set.Icc x y) :=
    ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : t ≠ 0)
  refine ContinuousOn.div (((continuousOn_const.mul hrpow).mul hlog).sub hrpow) (hlog.pow 2)
    fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne'

lemma integrableOn_deriv_rpowLogDiv {x y : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (deriv rpowLogDiv) (Set.Icc x y) :=
  (continuousOn_deriv_rpowLogDiv hx).integrableOn_Icc

theorem sum_prime_Ioc_rpow_eq {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) : ℝ)
      = rpowLogDiv y * Chebyshev.theta y - rpowLogDiv x * Chebyshev.theta x
        - ∫ t in Set.Ioc x y, deriv rpowLogDiv t * Chebyshev.theta t := by
  have habel := sum_mul_eq_sub_sub_integral_mul (c := primeLog) (f := rpowLogDiv)
    (by linarith : (0 : ℝ) ≤ x) hxy (fun t ht => differentiableAt_rpowLogDiv (hx.trans ht.1))
    (integrableOn_deriv_rpowLogDiv hx)
  simp_rw [sum_primeLog_eq_theta] at habel
  rw [← habel, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk => ?_
  by_cases hp : k.Prime
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp.two_le
    have hlog : Real.log k ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [if_pos hp, primeLog, if_pos hp, rpowLogDiv]
    field_simp
  · rw [if_neg hp, primeLog, if_neg hp, mul_zero]

lemma rpowLogDiv_mul_theta_le {t : ℝ} (ht : 2 ≤ t) :
    rpowLogDiv t * Chebyshev.theta t ≤ Real.log 4 / (Real.sqrt t * Real.log t) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos (by linarith)
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  calc rpowLogDiv t * Chebyshev.theta t
      ≤ rpowLogDiv t * (Real.log 4 * t) :=
        mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht0.le) (rpowLogDiv_nonneg ht)
    _ = Real.log 4 / (Real.sqrt t * Real.log t) := by
        rw [rpowLogDiv, div_mul_eq_mul_div, mul_comm (Real.log 4) t, ← mul_assoc,
          rpow_neg_three_halves_mul_self ht0]
        field_simp

lemma one_div_sqrt_mul_log_antitone {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    Real.log 4 / (Real.sqrt y * Real.log y) ≤ Real.log 4 / (Real.sqrt x * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hly : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hsy : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  exact div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by positivity)
    (mul_le_mul hsy hly hlx.le (by positivity))

lemma integral_rpow_neg_three_halves_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, t ^ (-(3 / 2) : ℝ)) ≤ 2 / Real.sqrt x := by
  have hderiv : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun u : ℝ => -2 * u ^ (-(1 / 2) : ℝ)) (t ^ (-(3 / 2) : ℝ)) t := by
    intro t ht
    rw [Set.uIcc_of_le hxy] at ht
    have ht0 : (0 : ℝ) < t := by linarith [ht.1]
    refine ((Real.hasDerivAt_rpow_const (p := (-(1 / 2) : ℝ)) (Or.inl ht0.ne')).const_mul
      (-2 : ℝ)).congr_deriv ?_
    rw [show (-(1 / 2) - 1 : ℝ) = -(3 / 2) by norm_num]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-(3 / 2) : ℝ)) volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hxy]
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : t ≠ 0)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hxe : x ^ (-(1 / 2) : ℝ) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]
  have hye : (0 : ℝ) ≤ y ^ (-(1 / 2) : ℝ) := (Real.rpow_pos_of_pos hy0 _).le
  rw [hxe]
  have : (2 : ℝ) / Real.sqrt x = 2 * (Real.sqrt x)⁻¹ := by rw [div_eq_mul_inv]
  linarith [this]

theorem sum_prime_Ioc_rpow_le {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) : ℝ)
      ≤ 8 * Real.log 4 / (Real.sqrt x * Real.log x) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  
  have hIcc : IntegrableOn (fun t => deriv rpowLogDiv t * Chebyshev.theta t) (Set.Icc x y) := by
    have hmeas : AEStronglyMeasurable (fun t => deriv rpowLogDiv t * Chebyshev.theta t)
        (volume.restrict (Set.Icc x y)) :=
      ((continuousOn_deriv_rpowLogDiv hx).aestronglyMeasurable measurableSet_Icc).mul
        (Chebyshev.theta_mono.measurable.aestronglyMeasurable.restrict)
    refine MeasureTheory.Integrable.mono'
      (g := fun _ : ℝ => 3 * x ^ (-(5 / 2) : ℝ) / Real.log x * (Real.log 4 * y))
      (integrable_const _) hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht
    have ht2 : 2 ≤ t := hx.trans ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hltx : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1
    have hrt : t ^ (-(5 / 2) : ℝ) ≤ x ^ (-(5 / 2) : ℝ) := by
      rw [Real.rpow_neg ht0.le, Real.rpow_neg hx0.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _)
        (Real.rpow_le_rpow hx0.le ht.1 (by norm_num))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg t)]
    calc |deriv rpowLogDiv t| * Chebyshev.theta t
        ≤ 3 * t ^ (-(5 / 2) : ℝ) / Real.log t * (Real.log 4 * t) :=
          mul_le_mul (abs_deriv_rpowLogDiv_le ht2) (Chebyshev.theta_le_log4_mul_x ht0.le)
            (Chebyshev.theta_nonneg t) (by positivity)
      _ ≤ 3 * x ^ (-(5 / 2) : ℝ) / Real.log x * (Real.log 4 * y) := by
          have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          gcongr
          exact ht.2
  have hint1 : IntervalIntegrable (fun t => deriv rpowLogDiv t * Chebyshev.theta t) volume x y := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hxy]
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntervalIntegrable
      (fun t : ℝ => 3 * Real.log 4 / Real.log x * t ^ (-(3 / 2) : ℝ)) volume x y := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hxy]
    exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (by linarith [ht.1] : t ≠ 0))
  
  have hbound : ∀ t ∈ Set.Icc x y, |deriv rpowLogDiv t * Chebyshev.theta t|
      ≤ 3 * Real.log 4 / Real.log x * t ^ (-(3 / 2) : ℝ) := by
    intro t ht
    have ht2 : 2 ≤ t := hx.trans ht.1
    have ht0 : (0 : ℝ) < t := by linarith
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have hltx : Real.log x ≤ Real.log t := Real.log_le_log hx0 ht.1
    rw [abs_mul, abs_of_nonneg (Chebyshev.theta_nonneg t)]
    calc |deriv rpowLogDiv t| * Chebyshev.theta t
        ≤ 3 * t ^ (-(5 / 2) : ℝ) / Real.log t * (Real.log 4 * t) :=
          mul_le_mul (abs_deriv_rpowLogDiv_le ht2) (Chebyshev.theta_le_log4_mul_x ht0.le)
            (Chebyshev.theta_nonneg t) (by positivity)
      _ = 3 * Real.log 4 / Real.log t * t ^ (-(3 / 2) : ℝ) := by
          rw [show (-(3 / 2) : ℝ) = -(5 / 2) + 1 by norm_num, Real.rpow_add ht0, Real.rpow_one]
          field_simp
      _ ≤ 3 * Real.log 4 / Real.log x * t ^ (-(3 / 2) : ℝ) := by
          have : (0 : ℝ) < t ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos ht0 _
          have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          gcongr
  have habs : |∫ t in x..y, deriv rpowLogDiv t * Chebyshev.theta t|
      ≤ 6 * Real.log 4 / (Real.sqrt x * Real.log x) := by
    calc |∫ t in x..y, deriv rpowLogDiv t * Chebyshev.theta t|
        ≤ ∫ t in x..y, |deriv rpowLogDiv t * Chebyshev.theta t| :=
          intervalIntegral.abs_integral_le_integral_abs hxy
      _ ≤ ∫ t in x..y, 3 * Real.log 4 / Real.log x * t ^ (-(3 / 2) : ℝ) :=
          intervalIntegral.integral_mono_on hxy hint1.abs hint2 hbound
      _ = 3 * Real.log 4 / Real.log x * ∫ t in x..y, t ^ (-(3 / 2) : ℝ) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ 3 * Real.log 4 / Real.log x * (2 / Real.sqrt x) := by
          have hlog4 : (0 : ℝ) ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          gcongr
          exact integral_rpow_neg_three_halves_le hx hxy
      _ = 6 * Real.log 4 / (Real.sqrt x * Real.log x) := by field_simp; ring
  
  rw [sum_prime_Ioc_rpow_eq hx hxy, ← intervalIntegral.integral_of_le hxy]
  have hby : rpowLogDiv y * Chebyshev.theta y ≤ Real.log 4 / (Real.sqrt x * Real.log x) :=
    (rpowLogDiv_mul_theta_le (hx.trans hxy)).trans (one_div_sqrt_mul_log_antitone hx hxy)
  have hbx : 0 ≤ rpowLogDiv x * Chebyshev.theta x :=
    mul_nonneg (rpowLogDiv_nonneg hx) (Chebyshev.theta_nonneg x)
  have hle := neg_abs_le (∫ t in x..y, deriv rpowLogDiv t * Chebyshev.theta t)
  have hlog4 : (0 : ℝ) < Real.log 4 := Real.log_pos (by norm_num)
  have hkey : (8 : ℝ) * Real.log 4 / (Real.sqrt x * Real.log x)
      = Real.log 4 / (Real.sqrt x * Real.log x) + 6 * Real.log 4 / (Real.sqrt x * Real.log x)
        + Real.log 4 / (Real.sqrt x * Real.log x) := by field_simp; ring
  have hpos : (0 : ℝ) < Real.log 4 / (Real.sqrt x * Real.log x) := by positivity
  rw [hkey]
  linarith [abs_le.1 habs |>.1, abs_le.1 habs |>.2]

lemma rpow_neg_three_halves_le {t y σ : ℝ} (ht : 1 ≤ t) (hty : t ≤ y)
    (hσ : |σ| * Real.log y ≤ 1) :
    t ^ (-(3 / 2) - 3 * σ) ≤ Real.exp 3 * t ^ (-(3 / 2) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht
  have hσt : |σ| * Real.log t ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 hty) (abs_nonneg σ)) hσ
  have hkey : t ^ (-(3 * σ)) ≤ Real.exp 3 := by
    have habs : |3 * σ / 2| * Real.log t ≤ 3 / 2 := by
      rw [show (3 : ℝ) * σ / 2 = 3 / 2 * σ by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      nlinarith [hσt, abs_nonneg σ, hlog]
    have h := rpow_neg_two_mul_le_of_le (σ := 3 * σ / 2) (η := 3 / 2) ht habs
    rw [show -(2 * (3 * σ / 2)) = -(3 * σ) by ring,
      show (2 : ℝ) * (3 / 2) = 3 by norm_num] at h
    exact h
  have hsplit : t ^ (-(3 / 2) - 3 * σ) = t ^ (-(3 * σ)) * t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg ht0.le _)

theorem sum_prime_Ioc_rpow_cube_le {x y σ : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hσ : |σ| * Real.log y ≤ 1) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hkey : ∀ p ∈ {p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime p},
      (p : ℝ) ^ (-(3 / 2) - 3 * σ) ≤ Real.exp 3 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hfx : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
    exact rpow_neg_three_halves_le hq1 hqy hσ
  calc ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          Real.exp 3 * (p : ℝ) ^ (-(3 / 2) : ℝ) := Finset.sum_le_sum hkey
    _ = Real.exp 3 * ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          (p : ℝ) ^ (-(3 / 2) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) :=
        mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_le hx hxy) (Real.exp_pos 3).le

lemma rpow_neg_three_halves_le_of_le {t y σ η : ℝ} (ht : 1 ≤ t) (hty : t ≤ y)
    (hσ : |σ| * Real.log y ≤ η) :
    t ^ (-(3 / 2) - 3 * σ) ≤ Real.exp (3 * η) * t ^ (-(3 / 2) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht
  have hσt : |σ| * Real.log t ≤ η :=
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log ht0 hty) (abs_nonneg σ)) hσ
  have hkey : t ^ (-(3 * σ)) ≤ Real.exp (3 * η) := by
    have habs : |3 * σ / 2| * Real.log t ≤ 3 / 2 * η := by
      rw [show (3 : ℝ) * σ / 2 = 3 / 2 * σ by ring, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      nlinarith [hσt, abs_nonneg σ, hlog]
    have h := rpow_neg_two_mul_le_of_le (σ := 3 * σ / 2) (η := 3 / 2 * η) ht habs
    rw [show -(2 * (3 * σ / 2)) = -(3 * σ) by ring,
      show (2 : ℝ) * (3 / 2 * η) = 3 * η by ring] at h
    exact h
  have hsplit : t ^ (-(3 / 2) - 3 * σ) = t ^ (-(3 * σ)) * t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg ht0.le _)

theorem sum_prime_Ioc_rpow_cube_le_of_le {x y σ η : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hσ : |σ| * Real.log y ≤ η) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ Real.exp (3 * η) * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hkey : ∀ p ∈ {p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime p},
      (p : ℝ) ^ (-(3 / 2) - 3 * σ) ≤ Real.exp (3 * η) * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hfx : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
    exact rpow_neg_three_halves_le_of_le hq1 hqy hσ
  calc ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          Real.exp (3 * η) * (p : ℝ) ^ (-(3 / 2) : ℝ) := Finset.sum_le_sum hkey
    _ = Real.exp (3 * η) * ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          (p : ℝ) ^ (-(3 / 2) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (3 * η) * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) :=
        mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_le hx hxy) (Real.exp_pos _).le

lemma rpow_neg_three_halves_le' {t y σ : ℝ} (hy : 1 < y) (ht : 1 ≤ t) (hty : t ≤ y)
    (hσ : -(1 / Real.log y) ≤ σ) :
    t ^ (-(3 / 2) - 3 * σ) ≤ Real.exp 3 * t ^ (-(3 / 2) : ℝ) := by
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : (0 : ℝ) ≤ Real.log t := Real.log_nonneg ht
  have hlogy : 0 < Real.log y := Real.log_pos hy
  have hkey : t ^ (-(3 * σ)) ≤ Real.exp 3 := by
    rw [Real.rpow_def_of_pos ht0]
    refine Real.exp_le_exp.2 ?_
    rcases le_or_gt 0 σ with hs | hs
    · nlinarith [mul_nonneg hlog hs]
    · have h1 : Real.log t ≤ Real.log y := Real.log_le_log ht0 hty
      have h2 : -σ * Real.log y ≤ 1 := by
        have h3 := mul_le_mul_of_nonneg_right (neg_le_neg hσ) hlogy.le
        rwa [neg_neg, one_div, inv_mul_cancel₀ hlogy.ne'] at h3
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -σ)
        (by linarith : (0 : ℝ) ≤ Real.log y - Real.log t)]
  have hsplit : t ^ (-(3 / 2) - 3 * σ) = t ^ (-(3 * σ)) * t ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_add ht0]
    congr 1
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg ht0.le _)

theorem sum_prime_Ioc_rpow_cube_le' {x y σ : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y)
    (hσ : -(1 / Real.log y) ≤ σ) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) := by
  have hy0 : (0 : ℝ) ≤ y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hkey : ∀ p ∈ {p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ | Nat.Prime p},
      (p : ℝ) ^ (-(3 / 2) - 3 * σ) ≤ Real.exp 3 * (p : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hq
    have hfx : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by
      have : 1 ≤ q := by omega
      exact_mod_cast this
    have hqy : (q : ℝ) ≤ y := le_trans (by exact_mod_cast hq.1.2) (Nat.floor_le hy0)
    exact rpow_neg_three_halves_le' hy1 hq1 hqy hσ
  calc ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p, (p : ℝ) ^ (-(3 / 2) - 3 * σ)
      ≤ ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          Real.exp 3 * (p : ℝ) ^ (-(3 / 2) : ℝ) := Finset.sum_le_sum hkey
    _ = Real.exp 3 * ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with Nat.Prime p,
          (p : ℝ) ^ (-(3 / 2) : ℝ) := by rw [Finset.mul_sum]
    _ ≤ Real.exp 3 * (8 * Real.log 4 / (Real.sqrt x * Real.log x)) :=
        mul_le_mul_of_nonneg_left (sum_prime_Ioc_rpow_le hx hxy) (Real.exp_pos 3).le

end RMF
end HarperUnit76

/- Source: RMF.NumberTheory.LogPrimeSum -/
section HarperUnit77
open Finset

namespace RMF

theorem sum_log_div_prime_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p / p
      ≤ Real.log x + Real.log 4 + 4 := by
  have heq := Mertens.sum_log_prime_div_eq x
  have hle := Mertens.E₁p.le hx
  linarith

theorem sum_log_prime_le {x : ℝ} (hx : 0 ≤ x) :
    ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, Real.log p ≤ Real.log 4 * x :=
  Chebyshev.theta_le_log4_mul_x hx

lemma log_div_natCast_nonneg (p : ℕ) : 0 ≤ Real.log p / p :=
  div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

theorem sum_log_prime_mul_smoothing_le {x X : ℝ} (hx : 1 ≤ x) (hX : 0 < X) {S : Finset ℕ}
    (hS : S ⊆ {p ∈ Finset.Ioc 0 ⌊x⌋₊ | p.Prime}) :
    ∑ p ∈ S, Real.log p * (x / (p * X) + 1)
      ≤ x * (Real.log x + Real.log 4 + 4) / X + Real.log 4 * x := by
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hX0 : X ≠ 0 := ne_of_gt hX
  have hprime : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.1 (hS hp)).2
  
  have hsplit : ∀ p ∈ S, Real.log p * (x / (p * X) + 1)
      = x / X * (Real.log p / p) + Real.log p := by
    intro p hp
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hprime p hp).ne_zero
    field_simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  
  have hA : ∑ p ∈ S, Real.log p / p ≤ Real.log x + Real.log 4 + 4 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS ?_) (sum_log_div_prime_le hx)
    exact fun p _ _ => log_div_natCast_nonneg p
  
  have hB : ∑ p ∈ S, Real.log p ≤ Real.log 4 * x := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hS ?_) (sum_log_prime_le hx0)
    exact fun p _ _ => Real.log_natCast_nonneg p
  have hxX : (0 : ℝ) ≤ x / X := by positivity
  have hmul := mul_le_mul_of_nonneg_left hA hxX
  have heq : x / X * (Real.log x + Real.log 4 + 4)
      = x * (Real.log x + Real.log 4 + 4) / X := by ring
  linarith

noncomputable def windowPrimes (s t : ℝ) : Finset ℕ :=
  {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime ∧ (p : ℝ) < t}

lemma windowPrimes_spec {s t : ℝ} {p : ℕ} (hp : p ∈ windowPrimes s t) :
    p.Prime ∧ s < p ∧ (p : ℝ) < t := by
  rw [windowPrimes, Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨hp.2.1, ?_, hp.2.2⟩
  have h := hp.1.1
  have : s < (⌊s⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one s
  have hcast : (⌊s⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast h
  linarith

lemma theta_sub_theta_eq {s t : ℝ} (hst : ⌊s⌋₊ ≤ ⌊t⌋₊) :
    Chebyshev.theta t - Chebyshev.theta s
      = ∑ p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ with p.Prime, Real.log p := by
  have hsub : {p ∈ Finset.Ioc 0 ⌊s⌋₊ | p.Prime} ⊆ {p ∈ Finset.Ioc 0 ⌊t⌋₊ | p.Prime} :=
    Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hst)
  have hdiff : {p ∈ Finset.Ioc 0 ⌊t⌋₊ | p.Prime} \ {p ∈ Finset.Ioc 0 ⌊s⌋₊ | p.Prime}
      = {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime} := by
    ext n
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, not_and]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, h3⟩
      refine ⟨⟨?_, h2⟩, hp⟩
      by_contra h
      exact absurd hp (h3 ⟨h1, by omega⟩)
    · rintro ⟨⟨h1, h2⟩, hp⟩
      exact ⟨⟨⟨by omega, h2⟩, hp⟩, fun h => absurd h.2 (by omega)⟩
  simp only [Chebyshev.theta]
  rw [← Finset.sum_sdiff_eq_sub hsub, hdiff]

lemma sum_log_windowPrimes_ge {s t : ℝ} (hst : ⌊s⌋₊ ≤ ⌊t⌋₊) (ht : 1 ≤ t) :
    Chebyshev.theta t - Chebyshev.theta s - Real.log t
      ≤ ∑ p ∈ windowPrimes s t, Real.log p := by
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hsub : windowPrimes s t ⊆ {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime} := by
    intro p hp
    rw [windowPrimes, Finset.mem_filter] at hp
    exact Finset.mem_filter.2 ⟨hp.1, hp.2.1⟩
  
  have hone : {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime} \ windowPrimes s t ⊆ {⌊t⌋₊} := by
    intro p hp
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioc, windowPrimes,
      Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨⟨h1, h2⟩, hprime⟩, hnot⟩ := hp
    have hge : t ≤ (p : ℝ) := by
      by_contra hlt
      exact hnot ⟨⟨h1, h2⟩, hprime, by linarith⟩
    have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
    have : (⌊t⌋₊ : ℝ) ≤ (p : ℝ) := by linarith
    have : ⌊t⌋₊ ≤ p := by exact_mod_cast this
    simp only [Finset.mem_singleton]
    omega
  have hlast : ∑ p ∈ {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime} \ windowPrimes s t, Real.log p
      ≤ Real.log t := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hone
      (fun p _ _ => Real.log_natCast_nonneg p)) ?_
    rw [Finset.sum_singleton]
    have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
    have hpos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast h1
    exact Real.log_le_log hpos (Nat.floor_le ht0)
  have hsplit : ∑ p ∈ {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime} \ windowPrimes s t, Real.log p
      = (∑ p ∈ {p ∈ Finset.Ioc ⌊s⌋₊ ⌊t⌋₊ | p.Prime}, Real.log p)
        - ∑ p ∈ windowPrimes s t, Real.log p := Finset.sum_sdiff_eq_sub hsub
  rw [theta_sub_theta_eq hst]
  linarith

lemma theta_sub_theta_ge {C : ℝ}
    (hC : ∀ u : ℝ, 2 ≤ u → |Chebyshev.theta u - u| ≤ C * u / Real.log u ^ 2)
    {s t : ℝ} (hs : 2 ≤ s) (hst : s ≤ t) :
    t - s - (C * t / Real.log t ^ 2 + C * s / Real.log s ^ 2)
      ≤ Chebyshev.theta t - Chebyshev.theta s := by
  have h1 := abs_le.1 (hC t (by linarith))
  have h2 := abs_le.1 (hC s hs)
  linarith [h1.1, h2.2]

lemma pow_four_le_exp_half {X : ℝ} (hX : 0 ≤ X) : X ^ 4 / 1024 ≤ Real.exp (X / 2) := by
  have hq : X ^ 2 / 32 ≤ Real.exp (X / 4) := by
    have h := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ X / 4 by linarith)
    nlinarith
  have h0 : (0 : ℝ) ≤ X ^ 2 / 32 := by positivity
  have hmul : X ^ 2 / 32 * (X ^ 2 / 32) ≤ Real.exp (X / 4) * Real.exp (X / 4) :=
    mul_le_mul hq hq h0 (le_trans h0 hq)
  have hexp : Real.exp (X / 4) * Real.exp (X / 4) = Real.exp (X / 2) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hexp] at hmul
  nlinarith

lemma window_weight_numeric {C X L t : ℝ} (hC0 : 0 ≤ C) (hX : 200 + 80 * C ≤ X)
    (hLlb : X / 2 ≤ L) (hLub : L ≤ X) (hXt : X ^ 4 / 1024 ≤ t) :
    (1 : ℝ) / 2 ≤ X / (X + 1) - 5 * C * X / L ^ 2 - X * L / t := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hd4 : (0 : ℝ) < X ^ 4 / 1024 := by positivity
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hd4 hXt
  have hb1 : 1 - 1 / X ≤ X / (X + 1) := by
    have h : X / (X + 1) - (1 - 1 / X) = 1 / (X * (X + 1)) := by
      field_simp
      ring
    have hp : (0 : ℝ) < 1 / (X * (X + 1)) := by positivity
    linarith
  have hb2 : 5 * C * X / L ^ 2 ≤ 20 * C / X := by
    have hden : X ^ 2 / 4 ≤ L ^ 2 := by nlinarith
    have hd0 : (0 : ℝ) < X ^ 2 / 4 := by positivity
    have h1 : 5 * C * X / L ^ 2 ≤ 5 * C * X / (X ^ 2 / 4) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hd0 hden) (by positivity)
    have h2 : 5 * C * X / (X ^ 2 / 4) = 20 * C / X := by
      field_simp
      ring
    linarith
  have hb3 : X * L / t ≤ 1024 / X ^ 2 := by
    have hnum : X * L ≤ X ^ 2 := by nlinarith
    have h1 : X * L / t ≤ X ^ 2 / (X ^ 4 / 1024) := by
      calc X * L / t ≤ X ^ 2 / t := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ X ^ 2 / (X ^ 4 / 1024) := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hd4 hXt) (by positivity)
    have h2 : X ^ 2 / (X ^ 4 / 1024) = 1024 / X ^ 2 := by field_simp
    linarith
  have hc1 : 1 / X + 20 * C / X ≤ 1 / 4 := by
    rw [← add_div, div_le_iff₀ hX0]
    linarith
  have hc2 : 1024 / X ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < X ^ 2)]
    nlinarith
  linarith

theorem window_weight_ge :
    ∃ x₀ : ℝ, ∀ x t : ℝ, x₀ ≤ x → Real.sqrt x ≤ t → t ≤ x →
      ∀ T : Finset ℕ,
        (∀ p : ℕ, p.Prime → (p : ℝ) < t → t ≤ p * (1 + 1 / Real.log x) → p ∈ T) →
        (1 : ℝ) / 2 ≤ Real.log x * ∑ p ∈ T, Real.log p / p := by
  obtain ⟨C, hC0, hC⟩ := RS_prime.pnt
  refine ⟨Real.exp (200 + 80 * C), fun x t hx hsx htx T hT => ?_⟩
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hX : 200 + 80 * C ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hX0 : (0 : ℝ) < Real.log x := by linarith
  have hsqrt : Real.sqrt x = Real.exp (Real.log x / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx0]
    congr 1
    ring
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le (by rw [hsqrt]; exact Real.exp_pos _) hsx
  have hLlb : Real.log x / 2 ≤ Real.log t := by
    rw [Real.le_log_iff_exp_le ht0, ← hsqrt]
    exact hsx
  have hLub : Real.log t ≤ Real.log x := Real.log_le_log ht0 htx
  have hXt : Real.log x ^ 4 / 1024 ≤ t := by
    refine le_trans (pow_four_le_exp_half hX0.le) ?_
    rw [← hsqrt]
    exact hsx
  have hlogt : (100 : ℝ) ≤ Real.log t := by linarith
  have hlogt0 : (0 : ℝ) < Real.log t := by linarith
  have ht101 : (101 : ℝ) ≤ t := by
    have hexp : Real.log x / 2 + 1 ≤ Real.exp (Real.log x / 2) := Real.add_one_le_exp _
    rw [hsqrt] at hsx
    linarith
  
  set r : ℝ := 1 + 1 / Real.log x with hrdef
  have hr0 : (0 : ℝ) < r := by
    have : (0 : ℝ) < 1 / Real.log x := by positivity
    linarith
  have hr1 : (1 : ℝ) < r := by
    have : (0 : ℝ) < 1 / Real.log x := by positivity
    linarith
  have hr2 : r ≤ 2 := by
    have h : 1 / Real.log x ≤ 1 := by
      rw [div_le_one hX0]
      linarith
    linarith
  set s : ℝ := t / r with hsdef
  have hsr : s * r = t := by
    rw [hsdef]
    field_simp
  have hst : s ≤ t := by nlinarith
  have hs2 : t / 2 ≤ s := by nlinarith
  have hs0 : (2 : ℝ) ≤ s := by linarith
  have hs4 : (4 : ℝ) ≤ t := by linarith
  
  have hlogs : Real.log t / 2 ≤ Real.log s := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
    have h2 : (2 : ℝ) ≤ Real.sqrt t := by
      have h4 : Real.sqrt 4 ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
      rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h4
    have h3 : Real.sqrt t ≤ s := by nlinarith [Real.sqrt_nonneg t]
    have h5 := Real.log_le_log (Real.sqrt_pos.2 (by linarith)) h3
    rwa [Real.log_sqrt (by linarith)] at h5
  have hlogs0 : (0 : ℝ) < Real.log s := by linarith
  
  have hsub : windowPrimes s t ⊆ T := by
    intro p hp
    obtain ⟨hprime, hps, hpt⟩ := windowPrimes_spec hp
    exact hT p hprime hpt (by nlinarith)
  have hmono : ∑ p ∈ windowPrimes s t, Real.log p / p ≤ ∑ p ∈ T, Real.log p / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_div_natCast_nonneg p
  
  have hdiv : (∑ p ∈ windowPrimes s t, Real.log p) / t
      ≤ ∑ p ∈ windowPrimes s t, Real.log p / p := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hprime, hps, hpt⟩ := windowPrimes_spec hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hp0 hpt.le) (Real.log_natCast_nonneg p)
  
  have hfl : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hst
  have hstep4 := sum_log_windowPrimes_ge hfl (by linarith)
  have hstep5 := theta_sub_theta_ge hC hs0 hst
  have htsub : t - s = t / (Real.log x + 1) := by
    rw [hsdef, hrdef]
    field_simp
    ring
  have hkey2 : C * s / Real.log s ^ 2 ≤ 4 * (C * t / Real.log t ^ 2) := by
    have hden : (Real.log t / 2) ^ 2 ≤ Real.log s ^ 2 := by nlinarith
    have hd0 : (0 : ℝ) < (Real.log t / 2) ^ 2 := by positivity
    have hnum : C * s ≤ C * t := mul_le_mul_of_nonneg_left hst hC0
    have h1 : C * s / Real.log s ^ 2 ≤ C * t / (Real.log t / 2) ^ 2 := by
      calc C * s / Real.log s ^ 2 ≤ C * t / Real.log s ^ 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ C * t / (Real.log t / 2) ^ 2 := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ hd0 hden)
              (mul_nonneg hC0 ht0.le)
    have h2 : C * t / (Real.log t / 2) ^ 2 = 4 * (C * t / Real.log t ^ 2) := by
      field_simp
      ring
    linarith
  
  have h1 : t / (Real.log x + 1) - 5 * (C * t / Real.log t ^ 2) - Real.log t
      ≤ ∑ p ∈ windowPrimes s t, Real.log p := by linarith
  have h2 : (t / (Real.log x + 1) - 5 * (C * t / Real.log t ^ 2) - Real.log t) / t
      ≤ (∑ p ∈ windowPrimes s t, Real.log p) / t := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h5 := mul_le_mul_of_nonneg_left (le_trans (le_trans h2 hdiv) hmono) hX0.le
  have hexpand : Real.log x
      * ((t / (Real.log x + 1) - 5 * (C * t / Real.log t ^ 2) - Real.log t) / t)
      = Real.log x / (Real.log x + 1) - 5 * C * Real.log x / Real.log t ^ 2
        - Real.log x * Real.log t / t := by
    have h1' : t ≠ 0 := ne_of_gt ht0
    have h2' : Real.log x + 1 ≠ 0 := by positivity
    have h3' : Real.log t ≠ 0 := ne_of_gt hlogt0
    field_simp
  rw [hexpand] at h5
  exact le_trans (window_weight_numeric hC0 hX hLlb hLub hXt) h5

end RMF
end HarperUnit77

/- Source: RMF.NumberTheory.MertensProduct -/
section HarperUnit78
namespace RMF

open Finset

theorem abs_log_one_sub_inv_inv_sub_inv_le {p : ℕ} (hp : 2 ≤ p) :
    |Real.log ((1 - ((p : ℝ))⁻¹)⁻¹) - ((p : ℝ))⁻¹| ≤ 2 / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  set t : ℝ := ((p : ℝ))⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 1 / 2 := by
    rw [ht, inv_le_comm₀ hp0 (by norm_num)]
    linarith
  have htabs : |t| < 1 := by
    rw [abs_of_pos ht0]
    linarith
  have hkey := Real.abs_log_sub_add_sum_range_le htabs 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one] at hkey
  have habs : |t| = t := abs_of_pos ht0
  rw [habs] at hkey
  have hlog : Real.log ((1 - t)⁻¹) = -Real.log (1 - t) := Real.log_inv _
  rw [hlog, show -Real.log (1 - t) - t = -(t + Real.log (1 - t)) by ring, abs_neg]
  refine hkey.trans ?_
  have hden : (1 : ℝ) / 2 ≤ 1 - t := by linarith
  have hsq : t ^ 2 = 1 / (p : ℝ) ^ 2 := by
    rw [ht, inv_pow, one_div]
  calc t ^ 2 / (1 - t) ≤ t ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
    _ = 2 / (p : ℝ) ^ 2 := by rw [hsq]; ring

theorem exists_sum_primesBelow_inv_sq_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∑ p ∈ Nat.primesBelow N, 1 / ((p : ℝ)) ^ 2 ≤ B := by
  classical
  have hf0 : ∀ n : ℕ, 0 ≤ (if n.Prime then 1 / ((n : ℝ)) ^ 2 else 0) := by
    intro n
    split <;> positivity
  have hle : ∀ n : ℕ, (if n.Prime then 1 / ((n : ℝ)) ^ 2 else 0) ≤ 1 / ((n : ℝ)) ^ 2 := by
    intro n
    split
    · exact le_rfl
    · positivity
  have hsum : Summable (fun n : ℕ => if n.Prime then 1 / ((n : ℝ)) ^ 2 else 0) :=
    Summable.of_nonneg_of_le hf0 hle (Real.summable_one_div_nat_pow.2 one_lt_two)
  refine ⟨∑' n : ℕ, (if n.Prime then 1 / ((n : ℝ)) ^ 2 else 0), tsum_nonneg hf0, fun N => ?_⟩
  calc ∑ p ∈ Nat.primesBelow N, 1 / ((p : ℝ)) ^ 2
      = ∑ p ∈ Nat.primesBelow N, (if p.Prime then 1 / ((p : ℝ)) ^ 2 else 0) :=
        Finset.sum_congr rfl fun p hp => by rw [if_pos (Nat.prime_of_mem_primesBelow hp)]
    _ ≤ ∑' n : ℕ, (if n.Prime then 1 / ((n : ℝ)) ^ 2 else 0) :=
        hsum.sum_le_tsum _ (fun n _ => hf0 n)

theorem exists_abs_log_prod_primesBelow_sub_log_log_le :
    ∃ C > 0, ∀ N : ℕ, 2 ≤ N →
      |Real.log (∏ p ∈ Nat.primesBelow (N + 1), (1 - ((p : ℝ))⁻¹)⁻¹)
        - Real.log (Real.log N)| ≤ C := by
  obtain ⟨C₀, hC₀, hmertens⟩ := exists_abs_sum_primesBelow_inv_sub_log_log_le
  obtain ⟨B, hB0, hB⟩ := exists_sum_primesBelow_inv_sq_le
  refine ⟨C₀ + 2 * B, by positivity, fun N hN => ?_⟩
  
  have hne : ∀ p ∈ Nat.primesBelow (N + 1), (1 - ((p : ℝ))⁻¹)⁻¹ ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primesBelow hp).two_le
    have hinv : ((p : ℝ))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    exact inv_ne_zero (ne_of_gt (by linarith : (0 : ℝ) < 1 - ((p : ℝ))⁻¹))
  rw [Real.log_prod hne]
  
  have htail : |∑ p ∈ Nat.primesBelow (N + 1), Real.log ((1 - ((p : ℝ))⁻¹)⁻¹)
      - ∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹| ≤ 2 * B := by
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ p ∈ Nat.primesBelow (N + 1),
          |Real.log ((1 - ((p : ℝ))⁻¹)⁻¹) - ((p : ℝ))⁻¹|
        ≤ ∑ p ∈ Nat.primesBelow (N + 1), 2 / ((p : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun p hp =>
            abs_log_one_sub_inv_inv_sub_inv_le (Nat.prime_of_mem_primesBelow hp).two_le
      _ = 2 * ∑ p ∈ Nat.primesBelow (N + 1), 1 / ((p : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * B := by
          have := hB (N + 1)
          linarith
  have := hmertens N hN
  calc |∑ p ∈ Nat.primesBelow (N + 1), Real.log ((1 - ((p : ℝ))⁻¹)⁻¹) - Real.log (Real.log N)|
      ≤ |∑ p ∈ Nat.primesBelow (N + 1), Real.log ((1 - ((p : ℝ))⁻¹)⁻¹)
          - ∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹|
        + |∑ p ∈ Nat.primesBelow (N + 1), ((p : ℝ))⁻¹ - Real.log (Real.log N)| := by
        exact abs_sub_le _ _ _
    _ ≤ 2 * B + C₀ := by gcongr
    _ = C₀ + 2 * B := by ring

end RMF
end HarperUnit78
