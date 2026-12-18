import Mathlib
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SemiprimeClosing
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SemiprimeGap

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.SemiprimeCountTransfer (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.Semiprime

open Finset
open scoped Classical

noncomputable section
private lemma overlap {X n : ℕ} (hX : 1 ≤ X) (hn : n ∈ Icc X (Y X)) :
    srI X ⊆ (Icc 1 (Y X)).filter (fun j => j < n ∧ n - j ≤ Y X) := by
  intro j hj
  obtain ⟨hjlo, hjhi⟩ := mem_Ioc.mp (show j ∈ Ioc (X / 4) (X / 2) from hj)
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hn
  unfold Y at hhi ⊢
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

private lemma addCount_on_srI {X n : ℕ} {γ : ℝ} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) (f : ℕ → ℂ) :
    addCount (spWeightC X γ) f (Y X) n = ∑ j ∈ srI X, spWeightC X γ j * f (n - j) := by
  unfold addCount
  symm
  exact sum_subset (overlap hX hn) fun j _ hj => by simp [spWeightC, spWeight, hj]

private lemma centered_count_re {X n : ℕ} {p : SemiprimeParams} (hX : 1 ≤ X)
    (hn : n ∈ Icc X (Y X)) :
    (addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n).re =
      (addCount (spWeightC X p.γ) vM (Y X) n).re -
        (addCount (spWeightC X p.γ) (model (spCutoff X p)) (Y X) n).re := by
  have hsplit : addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n =
      addCount (spWeightC X p.γ) vM (Y X) n -
        addCount (spWeightC X p.γ) (model (spCutoff X p)) (Y X) n := by
    rw [addCount_on_srI hX hn, addCount_on_srI hX hn, addCount_on_srI hX hn, ← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjn, htop⟩ := (mem_filter.mp (overlap hX hn hj)).2
    rw [spf₀, if_pos (mem_Icc.mpr ⟨by omega, htop⟩), mul_sub]
  simpa only [Complex.sub_re] using congrArg Complex.re hsplit

def countedPrimes (γ : ℝ) (X n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter (fun p => p.Prime ∧ ∃ r q : ℕ,
    r.Prime ∧ q.Prime ∧ n = p + r*q ∧
    ⌈(X : ℝ)^γ⌉₊ ≤ r ∧ r < 2 * ⌈(X : ℝ)^γ⌉₊ ∧ r*q ∈ Finset.Ioc (X / 4) (X / 2))

private theorem primePowerPart {X n : ℕ} {γ : ℝ} (hX : 3 ≤ X)
    (hZ : 16 * (semiprimeZ γ X : ℝ) ^ 2 ≤ x X) (hn : n ∈ Icc X (Y X)) :
    (addCount (spWeightC X γ) vM (Y X) n).re ≤
      (countedPrimes γ X n).card * L X ^ 3 + 4 * Real.sqrt (x X) * L X ^ 3 := by
  have hX₁ : 1 ≤ X := by omega
  rw [addCount_on_srI hX₁ hn]
  simp only [spWeightC, vM, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hYlog : Real.log (Y X : ℝ) ≤ L X := by rw [PowerSavingGap.cast_Y, L]; linarith
  let J := (srI X).filter (fun j => spWeight X γ j ≠ 0 ∧ (n-j).Prime)
  have hJ : J ⊆ srI X := filter_subset _ _
  have hjn (j : ℕ) (hj : j ∈ srI X) : j < n :=
    (mem_filter.mp (overlap hX₁ hn hj)).2.1
  have hinj : Set.InjOn (fun j => n-j) (srI X : Set ℕ) := by
    intro u hu v hv huv
    have hu' := hjn u hu
    have hv' := hjn v hv
    dsimp only at huv
    omega
  have hJcard : J.card ≤ (countedPrimes γ X n).card := by
    rw [← card_image_of_injOn (hinj.mono hJ)]
    apply card_le_card
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨hjI, hw, hp⟩ := mem_filter.mp hj
    obtain ⟨r, hr, q, hq, he⟩ := weight_support hw
    obtain ⟨hrp, hrlo, hrhi⟩ := mem_short.mp hr
    obtain ⟨hqp, hjprod⟩ := (mem_slice hrp.pos).mp hq
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hjn j hjI; omega, Nat.sub_le ..⟩, hp,
      r, q, hrp, hqp, by rw [he, Nat.sub_add_cancel (hjn j hjI).le], hrlo, hrhi, hjprod⟩
  have hnp : (∑ j ∈ srI X, Exc.npL (n-j)) ≤ ∑ k ∈ Ioc 0 (Y X), Exc.npL k := by
    rw [← sum_image (f := Exc.npL) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun k _ _ => Exc.npL_nonneg k)
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
    obtain ⟨hjn', htop⟩ := (mem_filter.mp (overlap hX₁ hn hj)).2
    exact mem_Ioc.mpr ⟨by omega, htop⟩
  have hL : 0 ≤ L X := zero_le_one.trans (SieveRangePieces.one_le_L hX)
  have hprimeterm (j : ℕ) (hj : j ∈ srI X) :
      spWeight X γ j * ArithmeticFunction.vonMangoldt (n-j) ≤
        (if j ∈ J then L X ^ 3 else 0) + L X ^ 2 * Exc.npL (n-j) := by
    by_cases hw : spWeight X γ j = 0
    · rw [hw, zero_mul]
      exact add_nonneg (by split <;> positivity) (mul_nonneg (sq_nonneg _) (Exc.npL_nonneg _))
    by_cases hp : (n-j).Prime
    · rw [if_pos (mem_filter.mpr ⟨hj, hw, hp⟩), ArithmeticFunction.vonMangoldt_apply_prime hp]
      have hlog : Real.log (n-j : ℕ) ≤ L X := by
        have hjtop := (mem_filter.mp (overlap hX₁ hn hj)).2.2
        exact (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hjtop)).trans hYlog
      calc
        _ ≤ L X ^ 2 * L X := mul_le_mul (weight_le hX hZ j) hlog
          (Real.log_natCast_nonneg _) (sq_nonneg _)
        _ ≤ _ := by
          rw [← pow_succ]
          exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (Exc.npL_nonneg _))
    · rw [if_neg (fun h => hp (mem_filter.mp h).2.2), zero_add, ← Exc.npL_of_not_prime hp]
      exact mul_le_mul_of_nonneg_right (weight_le hX hZ j) (Exc.npL_nonneg _)
  have htail : (∑ j ∈ srI X, Exc.npL (n-j)) ≤ 4 * Real.sqrt (x X) * L X := calc
    _ ≤ 2 * Real.sqrt (Y X : ℝ) * Real.log (Y X : ℝ) :=
      hnp.trans (Exc.sum_npL_le (by unfold Y; omega))
    _ ≤ 2 * (2 * Real.sqrt (x X)) * L X :=
      mul_le_mul (mul_le_mul_of_nonneg_left (PowerSavingGap.sqrt_Y_le X) (by norm_num))
        hYlog (Real.log_natCast_nonneg _) (by positivity)
    _ = _ := by ring
  have hfilter : (srI X).filter (· ∈ J) = J := by
    ext j
    exact mem_filter.trans ⟨And.right, fun hj => ⟨hJ hj, hj⟩⟩
  have hcount : ∑ j ∈ srI X, (if j ∈ J then L X ^ 3 else 0) =
      (J.card : ℝ) * L X ^ 3 := by
    rw [← sum_filter, hfilter, sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ srI X, ((if j ∈ J then L X ^ 3 else 0) + L X ^ 2 * Exc.npL (n-j)) :=
      sum_le_sum hprimeterm
    _ = (J.card : ℝ) * L X ^ 3 + L X ^ 2 * ∑ j ∈ srI X, Exc.npL (n-j) := by
      rw [sum_add_distrib, hcount, mul_sum]
    _ ≤ (countedPrimes γ X n).card * L X ^ 3 + L X ^ 2 * (4 * Real.sqrt (x X) * L X) :=
      (add_le_add) (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJcard) (pow_nonneg hL _))
        (mul_le_mul_of_nonneg_left htail (sq_nonneg _))
    _ = _ := by ring

private theorem log_comparison {X : ℕ} (hX : 3 ≤ X) : L X ≤ 4 * Real.log X := by
  have hx : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by omega)
  have hlog := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hx
  have hlo := Real.log_two_gt_d9
  rw [L, x, Real.log_mul (by norm_num) (by positivity)]
  linarith

theorem few_count_gap (H : DirichletLZerosOnLine) (p : SemiprimeParams) :
    ∃ X₁ : ℕ, 3 ≤ X₁ ∧ ∀ X ≥ X₁, ∀ n ∈ Icc X (Y X), Even n →
        ((countedPrimes p.γ X n).card : ℝ) < (1 / 5120 : ℝ) * (X : ℝ) / Real.log X ^ 3 →
      (addCount (spWeightC X p.γ) (spf₀ X p) (Y X) n).re ≤ -(x X / 10) := by
  obtain ⟨Xz, hXz, hZ⟩ := eventually_z_square p
  obtain ⟨Xm, _, hmass⟩ := mass_bounds H p
  obtain ⟨C, hC, Xc, _, hcoeff⟩ := model_coefficient H p
  obtain ⟨Xr, _, hcut⟩ := ps_log_budget_of 2 (spNu p) 0 (nu_pos p)
  obtain ⟨Xe, _, herror⟩ := ps_log_budget_of (160 * C) (1 / 4) 5 (by norm_num)
  obtain ⟨Xp, _, hproper⟩ := ps_log_budget_of 640 (1 / 2) 3 (by norm_num)
  let X₁ := max Xz (max Xm (max Xc (max Xr (max Xe Xp))))
  refine ⟨X₁, hXz.trans (le_max_left _ _), ?_⟩
  intro X hX n hnI heven hcount
  dsimp only [X₁] at hX
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  have hL := zero_le_one.trans (SieveRangePieces.one_le_L (show 3 ≤ X by omega))
  have hnX := (mem_Icc.mp hnI).1
  have hR : 2 ≤ spCutoff X p := Nat.le_floor (by simpa using hcut X (by omega))
  have hseries := singularTrunc_ge_one hR heven (by omega : 0 < n)
  have hmass' := (hmass X (by omega)).1
  have hmain : x X / 8 ≤ spMass X p.γ * singularTrunc (spCutoff X p) n :=
    hmass'.trans (le_mul_of_one_le_right (by linarith only [hx, hmass']) hseries)
  have hmodelErr : C * x X ^ ((1 + p.γ) / 2 + spNu p) * L X ^ 5 ≤ x X / 160 := by
    have hν : (1 + p.γ) / 2 + spNu p ≤ 3 / 4 := by
      unfold spNu
      linarith only [min_le_right p.γ (1 - 2 * p.γ)]
    have hbudget : 160 * C * L X ^ 5 ≤ x X ^ (1 / 4 : ℝ) := by
      simpa only [abs_of_pos (show 0 < 160 * C by positivity)] using herror X (by omega)
    have hx₁ : 1 ≤ x X := Nat.one_le_cast.mpr hX₀
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 160)).mpr
    calc
      _ ≤ (160 * C * L X ^ 5) * x X ^ (3 / 4 : ℝ) := by
        have h := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx₁ hν)
          (show 0 ≤ 160 * C * L X ^ 5 by positivity)
        linarith only [h]
      _ ≤ x X ^ (1 / 4 : ℝ) * x X ^ (3 / 4 : ℝ) := mul_le_mul_of_nonneg_right hbudget (by positivity)
      _ = x X := by rw [← Real.rpow_add hx]; norm_num
  have hprimeErr : 4 * Real.sqrt (x X) * L X ^ 3 ≤ x X / 160 := by
    have hb : (640 : ℝ) * L X ^ 3 ≤ x X ^ (1 / 2 : ℝ) := by simpa using hproper X (by omega)
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 160)).mpr
    calc
      _ = Real.sqrt (x X) * (640 * L X ^ 3) := by ring
      _ ≤ Real.sqrt (x X) * x X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = x X := by rw [← Real.sqrt_eq_rpow, ← sq, Real.sq_sqrt hx.le]
  have hX3 : 3 ≤ X := by omega
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hmainCount : ((countedPrimes p.γ X n).card : ℝ) * L X ^ 3 ≤ x X / 80 := by
    have hlogs := pow_le_pow_left₀ (zero_le_one.trans (SieveRangePieces.one_le_L hX3))
      (log_comparison hX3) 3
    have hm := (lt_div_iff₀ (pow_pos hlog 3)).mp hcount
    calc
      _ ≤ ((countedPrimes p.γ X n).card : ℝ) * (4 * Real.log X) ^ 3 :=
        mul_le_mul_of_nonneg_left hlogs (Nat.cast_nonneg _)
      _ = 64 * (((countedPrimes p.γ X n).card : ℝ) * Real.log X ^ 3) := by ring
      _ ≤ x X / 80 := by dsimp [x]; linarith only [hm]
  have htotal := primePowerPart hX3 (hZ X (by omega)) hnI
  have herr := (abs_le.mp ((hcoeff X (by omega) n hnI).trans hmodelErr)).1
  rw [centered_count_re hX₀ hnI]
  linarith only [htotal, hmainCount, hprimeErr, herr, hmain]

theorem fewSemiprimeSummands (H : DirichletLZerosOnLine) (γ : ℝ)
    (hγ : 0 < γ) (hγ' : γ < 1 / 2) (θ : ℝ) (hθ : γ < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
      (((Icc X (2 * X)).filter fun n => Even n ∧
          ((countedPrimes γ X n).card : ℝ) < (1 / 5120 : ℝ) * (X : ℝ) / Real.log X ^ 3).card : ℝ)
        ≤ C * (X : ℝ) ^ θ := by
  let p : SemiprimeParams := ⟨γ, min θ ((γ + 1 / 2) / 2), hγ,
    lt_min hθ (by linarith only [hγ']), (min_le_right _ _).trans_lt (by linarith only [hγ'])⟩
  let failures (X : ℕ) := (Icc X (2 * X)).filter fun n => Even n ∧
     ((countedPrimes γ X n).card : ℝ) < (1 / 5120 : ℝ) * (X : ℝ) / Real.log X ^ 3
  have haθ : p.a ≤ θ := min_le_left _ _
  obtain ⟨Xn, hXn, hno⟩ := no_subset H p
  obtain ⟨Xg, _, hgap⟩ := few_count_gap H p
  refine GeneralTargets.dyadic_bound_of_eventually (B := failures) (C := 1)
    (X₁ := max Xn Xg) (fun _ => filter_subset _ _) (by linarith only [hθ, hγ]) zero_lt_one ?_
  intro X hX hlarge
  have hcard : (failures X).card < ⌈x X ^ p.a⌉₊ := by
    by_contra! hge
    obtain ⟨A, hA, hcard⟩ := exists_subset_card_eq hge
    apply hno X (by omega) A
    refine ⟨hA.trans (filter_subset _ _), hcard, -1, by norm_num, ?_⟩
    intro n hn
    obtain ⟨hnI, hnEven, hnFew⟩ := mem_filter.mp (hA hn)
    have h := hgap X (by omega) n hnI hnEven hnFew
    linarith only [h]
  rw [one_mul]
  exact (Nat.lt_ceil.mp hcard).le.trans
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by omega)) haθ)

end
end Goldbach.Semiprime
