import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Inner009
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0, including ports of razeghi71/SingmasterBounds (6bbbb938, Copyright 2026
Mohammad Razeghi, Apache-2.0) and AlexKontorovich/PrimeNumberTheoremAnd (471f10c8,
Apache-2.0). Changes: packed and adapted for v4.36.0 and static guard compliance.
Prime Number Theorem and More by Alex Kontorovich, Terence Tao and contributors.
Original formalization and exposition include contributions by GPT-6.3 Astra.
The analytic estimate now uses the Lixiang Bombieri-Vinogradov project.
-/

section

namespace Singmaster

open Finset
open scoped Real

namespace VinoHolder

theorem holder_aux {ι : Type*} (s : Finset ι) (ν a : ι → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (m : ℕ) :
    (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1)) ≤
      (∑ i ∈ s, ν i) ^ (2 * m) * (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
  set N := ∑ i ∈ s, ν i with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg hν
  have h1 : (∑ i ∈ s, ν i * a i) ^ (m + 1) ≤ N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1) := by
    rcases hN0.eq_or_lt with h0 | hpos
    · have hz : ∀ i ∈ s, ν i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hν).1 h0.symm
      have : ∑ i ∈ s, ν i * a i = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      rw [this, zero_pow (Nat.succ_ne_zero m)]
      exact mul_nonneg (pow_nonneg hN0 _) (Finset.sum_nonneg fun i hi =>
        mul_nonneg (hν i hi) (pow_nonneg (ha i hi) _))
    · have hw := Real.pow_arith_mean_le_arith_mean_pow s (fun i => ν i / N) a
        (fun i hi => div_nonneg (hν i hi) hN0)
        (by rw [← Finset.sum_div, div_self hpos.ne']) ha (m + 1)
      have e1 : ∑ i ∈ s, ν i / N * a i = (∑ i ∈ s, ν i * a i) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i ∈ s, ν i / N * a i ^ (m + 1) = (∑ i ∈ s, ν i * a i ^ (m + 1)) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hpos] at hw
      refine le_of_mul_le_mul_right ?_ hpos
      calc (∑ i ∈ s, ν i * a i) ^ (m + 1) * N
          ≤ (∑ i ∈ s, ν i * a i ^ (m + 1)) * N ^ (m + 1) := hw
        _ = N ^ m * (∑ i ∈ s, ν i * a i ^ (m + 1)) * N := by ring
  have h2 : (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 ≤
      (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s ν (fun i => a i ^ (m + 1))
    simpa [← pow_mul, mul_comm] using this
  have hnn : 0 ≤ (∑ i ∈ s, ν i * a i) ^ (m + 1) := by
    refine pow_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hν i hi) (ha i hi)) _
  calc (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1))
      = ((∑ i ∈ s, ν i * a i) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ (N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hnn h1 2
    _ = N ^ (2 * m) * (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]
    _ ≤ N ^ (2 * m) * ((∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1))) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hN0 _)
    _ = _ := by ring

theorem exists_unit_mul (w : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, by simp, by simp [hw]⟩
  · have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨(starRingEnd ℂ) w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (norm_nonneg _),
        div_self hn]
    · rw [div_mul_eq_mul_div, Complex.conj_mul']
      have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      field_simp

theorem prod_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ h ∈ Icc 1 k, f h = ∏ i : Fin k, f (i + 1) := by
  have : Icc 1 k = Ico 1 (k + 1) := rfl
  rw [this, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range (fun i => f (1 + i)) k]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

noncomputable def Tsum (α : ℕ → ℝ) (k P x : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 P, vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)

noncomputable def G (α : ℕ → ℝ) (k : ℕ) (μ : Fin k → ℤ) (x : ℕ) : ℂ :=
  vinoE (∑ i : Fin k, α ((i : ℕ) + 1) * (μ i : ℝ) * (x : ℝ) ^ ((i : ℕ) + 1))

theorem poly_split (α : ℕ → ℝ) (k x y : ℕ) :
    ∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j =
      α 0 + ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) := by
  rw [Finset.sum_range_succ', add_comm]
  have : ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) =
      ∑ i ∈ range k, α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1)) k
  rw [this]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem term_eq (α : ℕ → ℝ) (k ℓ x : ℕ) (p : Fin ℓ → ℕ) :
    ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x := by
  rw [G, ← vinoE_sum, ← vinoE_add]
  congr 1
  simp only [poly_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPhi, vinoPow]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Tsum_pow (α : ℕ → ℝ) (k P x ℓ : ℕ) :
    Tsum α k P x ^ ℓ = vinoE (ℓ * α 0) *
      ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℂ) * G α k μ x := by
  classical
  rw [Tsum, Finset.sum_pow']
  have h1 : ∑ p ∈ Fintype.piFinset fun _ : Fin ℓ => Icc 1 P,
      ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      ∑ p ∈ vinoBox ℓ P, vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x :=
    Finset.sum_congr rfl fun p _ => term_eq α k ℓ x p
  rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comp (s := vinoBox ℓ P) (fun μ => G α k μ x) (vinoPhi ℓ k)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [nsmul_eq_mul]
  rfl

noncomputable def Aof (α : ℕ → ℝ) (k P : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) : ℂ :=
  ∑ x ∈ Icc 1 P, ζ x * G α k μ x

theorem exists_twist (α : ℕ → ℝ) (k P ℓ : ℕ) :
    ∃ ζ : ℕ → ℂ, (∀ x, ‖ζ x‖ = 1) ∧
      ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ ≤
        ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
          (vinoNu ℓ k P μ : ℝ) * ‖Aof α k P ζ μ‖ := by
  set Timg := (vinoBox ℓ P).image (vinoPhi ℓ k) with hTimg
  set w : ℕ → ℂ := fun x => ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * G α k μ x with hw
  have hT : ∀ x, ‖Tsum α k P x‖ ^ ℓ = ‖w x‖ := fun x => by
    rw [← norm_pow, Tsum_pow, norm_mul, norm_vinoE, one_mul]
  choose ζ hζ1 hζ2 using fun x => exists_unit_mul (w x)
  refine ⟨ζ, hζ1, ?_⟩
  set R := ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ with hR
  have hC : (R : ℂ) = ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [hT]
    simp only [Aof, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hζ2 x, hw]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)]
    _ = ‖∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := by rw [hC]
    _ ≤ ∑ μ ∈ Timg, ‖(vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun μ _ => by rw [norm_mul, Complex.norm_natCast]

noncomputable def Phi (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y : Fin ℓ → ℕ) : ℝ :=
  ∑ j : Fin k, α ((j : ℕ) + 1) * (μ j : ℝ) * (vinoPow ℓ y ((j : ℕ) + 1) : ℝ)

def sdiff (ℓ k : ℕ) (p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)) : Fin k → ℤ :=
  fun j => (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℤ) - vinoPow ℓ p.2 ((j : ℕ) + 1)

noncomputable def EE (α : ℕ → ℝ) (k : ℕ) (σ μ : Fin k → ℤ) : ℂ :=
  vinoE (∑ j : Fin k, α ((j : ℕ) + 1) * (σ j : ℝ) * (μ j : ℝ))

theorem Aof_pow (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    Aof α k P ζ μ ^ ℓ =
      ∑ y ∈ vinoBox ℓ P, (∏ i, ζ (y i)) * vinoE (Phi α k ℓ μ y) := by
  rw [Aof, Finset.sum_pow']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [G, Phi, ← vinoE_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPow]
  push_cast
  rw [Finset.mul_sum]

theorem phase_diff (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y z : Fin ℓ → ℕ) :
    vinoE (Phi α k ℓ μ y - Phi α k ℓ μ z) = EE α k (sdiff ℓ k (y, z)) μ := by
  rw [EE, Phi, Phi, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sdiff]
  push_cast
  ring

theorem norm_pow_two_mul (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
        ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
          EE α k (sdiff ℓ k p) μ := by
  have h1 : ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      Aof α k P ζ μ ^ ℓ * (starRingEnd ℂ) (Aof α k P ζ μ ^ ℓ) := by
    rw [map_pow, ← mul_pow, Complex.mul_conj', pow_mul]
    push_cast
    rfl
  rw [h1, Aof_pow, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← phase_diff, sub_eq_add_neg, vinoE_add, vinoE_neg, map_mul]
  ring

def Mset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

def Nset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k =>
    Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

noncomputable def Wt (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) : ℝ :=
  ∏ j : Fin k, ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
    vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ))‖

theorem norm_sum_EE (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) :
    ‖∑ μ ∈ Mset ℓ k P, EE α k σ μ‖ = Wt α ℓ k P σ := by
  have h := Finset.prod_univ_sum
    (fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
    (fun j t => vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ)))
  rw [Wt, ← norm_prod, h, Mset]
  simp only [EE, vinoE_sum]

theorem vinoPow_le {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    vinoPow ℓ y j ≤ ℓ * P ^ j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc vinoPow ℓ y j ≤ ∑ _i : Fin ℓ, P ^ j :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hy i).2 j
    _ = ℓ * P ^ j := by simp

theorem le_vinoPow {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    ℓ ≤ vinoPow ℓ y j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc ℓ = ∑ _i : Fin ℓ, 1 := by simp
    _ ≤ vinoPow ℓ y j := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (hy i).1

theorem vinoPhi_mem {ℓ k P : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) :
    vinoPhi ℓ k y ∈ Mset ℓ k P := by
  rw [Mset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := le_vinoPow hy ((j : ℕ) + 1)
  have h2 := vinoPow_le hy ((j : ℕ) + 1)
  simp only [vinoPhi]
  constructor
  · exact_mod_cast hℓ.trans h1
  · exact_mod_cast h2

theorem sdiff_mem {ℓ k P : ℕ} {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)}
    (hp : p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P) : sdiff ℓ k p ∈ Nset ℓ k P := by
  rw [Finset.mem_product] at hp
  rw [Nset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := vinoPow_le hp.1 ((j : ℕ) + 1)
  have h2 := vinoPow_le hp.2 ((j : ℕ) + 1)
  simp only [sdiff]
  have h1' : ((vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2' : ((vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ (vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  constructor <;> omega

theorem sum_norm_le (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1) (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) := by
  have hsub : (vinoBox ℓ P).image (vinoPhi ℓ k) ⊆ Mset ℓ k P := by
    intro μ hμ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hμ
    exact vinoPhi_mem hℓ hy
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  set R := ∑ μ ∈ Mset ℓ k P, ‖Aof α k P ζ μ‖ ^ (2 * ℓ) with hR
  have hC : (R : ℂ) = ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
      ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
        ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [norm_pow_two_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    _ = ‖∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
          ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
            ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := by rw [hC]
    _ ≤ ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, ‖((∏ i, ζ (p.1 i)) * (starRingEnd ℂ)
          (∏ i, ζ (p.2 i))) * ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := norm_sum_le _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_mul, norm_prod, Complex.norm_conj, norm_prod]
        simp [hζ, norm_sum_EE]

open scoped Classical in
theorem card_fiber_le (ℓ k P : ℕ) (σ' : Fin k → ℤ) :
    ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p => sdiff ℓ k p = σ').card ≤ vinoJ ℓ k P := by
  set σ : ℕ → ℤ := fun j => if h : j - 1 < k then σ' ⟨j - 1, h⟩ else 0 with hσ
  refine le_trans (le_of_eq ?_) (vinoCount_le_vinoJ ℓ k P σ)
  rw [vinoCount]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have h1 := congrFun h ⟨j - 1, by omega⟩
    simp only [sdiff] at h1
    have e : j - 1 + 1 = j := by omega
    rw [e] at h1
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega
  · intro h
    funext i
    have h1 := h ((i : ℕ) + 1) (by rw [Finset.mem_Icc]; omega)
    simp only [sdiff]
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega

theorem sum_Wt_le (α : ℕ → ℝ) (ℓ k P : ℕ) :
    ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := sdiff ℓ k) (t := Nset ℓ k P)
    (fun p hp => sdiff_mem hp)]
  have hprod : ∑ σ' ∈ Nset ℓ k P, Wt α ℓ k P σ' =
      ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
    have h := Finset.prod_univ_sum
      (fun j : Fin k => Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
      (fun j s => ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        vinoE (α ((j : ℕ) + 1) * (s : ℝ) * (t : ℝ))‖)
    rw [Nset]
    simp only [Wt]
    rw [← h]
    rfl
  rw [← hprod, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ' _ => ?_
  have hnn : 0 ≤ Wt α ℓ k P σ' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P (sdiff ℓ k p)
      = ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P σ' :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ')).card : ℝ) *
          Wt α ℓ k P σ' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le ℓ k P σ') hnn

theorem sum_norm_le_J (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1)
    (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) :=
  (sum_norm_le α k P ℓ ζ hζ hℓ).trans (sum_Wt_le α ℓ k P)

theorem sum_nu (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) = (P : ℝ) ^ ℓ := by
  classical
  have h1 : (vinoBox ℓ P).card = P ^ ℓ := by
    simp [vinoBox, Fintype.card_piFinset]
  have h2 := Finset.card_eq_sum_card_image (vinoPhi ℓ k) (vinoBox ℓ P)
  rw [h1] at h2
  have h3 : (P ^ ℓ : ℕ) = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ := h2
  exact_mod_cast h3.symm

theorem sum_nu_sq (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) ^ 2 = (vinoJ ℓ k P : ℝ) := by
  have h : vinoJ ℓ k P = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [h]
  push_cast
  rfl

end VinoHolder

open VinoHolder in

theorem vino_holder : VinoHolder := by
  intro k ℓ P α hℓ hP
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨ζ, hζ, hR⟩ := exists_twist α k P (m + 1)
  set Timg := (vinoBox (m + 1) P).image (vinoPhi (m + 1) k) with hTimg
  set ν : (Fin k → ℤ) → ℝ := fun μ => (vinoNu (m + 1) k P μ : ℝ) with hν
  set a : (Fin k → ℤ) → ℝ := fun μ => ‖Aof α k P ζ μ‖ with ha
  set D := ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) ((m + 1) * P ^ ((j : ℕ) + 1)) with hD
  have hDeq : ∏ h ∈ Icc 1 k, vinoD (α h) ((m + 1) * P ^ h) = D :=
    prod_Icc_eq_prod_fin k (fun h => vinoD (α h) ((m + 1) * P ^ h))
  rw [hDeq]
  have hS : ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ≤
        ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ := norm_sum_le _ _
  set S := ∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j) with hSdef
  have hU : (∑ x ∈ Icc 1 P, ‖Tsum α k P x‖) ^ (m + 1) ≤
      (P : ℝ) ^ m * ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ (m + 1) := by
    have h := pow_sum_div_card_le_sum_pow (s := Icc 1 P) (f := fun x => ‖Tsum α k P x‖)
      (fun _ _ => norm_nonneg _) m
    have hc : ((Icc 1 P).card : ℝ) = P := by simp
    rw [hc, div_le_iff₀ (by positivity)] at h
    linarith
  have hV0 : 0 ≤ ∑ μ ∈ Timg, ν μ * a μ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hS1 : ‖S‖ ^ (m + 1) ≤ (P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hS _).trans
      (hU.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hH := holder_aux Timg ν a (fun μ _ => Nat.cast_nonneg _) (fun μ _ => norm_nonneg _) m
  have hZ : ∑ μ ∈ Timg, a μ ^ (2 * (m + 1)) ≤ (vinoJ (m + 1) k P : ℝ) * D :=
    sum_norm_le_J α k P (m + 1) ζ hζ (by omega)
  have hν1 : ∑ μ ∈ Timg, ν μ = (P : ℝ) ^ (m + 1) := sum_nu (m + 1) k P
  have hν2 : ∑ μ ∈ Timg, ν μ ^ 2 = (vinoJ (m + 1) k P : ℝ) := sum_nu_sq (m + 1) k P
  rw [hν1, hν2] at hH
  have hJ0 : (0 : ℝ) ≤ vinoJ (m + 1) k P := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have e : (P : ℝ) ^ (4 * (m + 1) * (m + 1 - 1)) =
      (P : ℝ) ^ (m * (2 * (m + 1))) * ((P : ℝ) ^ (m + 1)) ^ (2 * m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel]
    congr 1
    ring
  calc ‖S‖ ^ (2 * (m + 1) ^ 2) = (‖S‖ ^ (m + 1)) ^ (2 * (m + 1)) := by
        rw [← pow_mul]; ring_nf
    _ ≤ ((P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) :=
        pow_le_pow_left₀ (by positivity) hS1 _
    _ = (P : ℝ) ^ (m * (2 * (m + 1))) * (∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (P : ℝ) ^ (m * (2 * (m + 1))) * (((P : ℝ) ^ (m + 1)) ^ (2 * m) *
          (vinoJ (m + 1) k P : ℝ) * ((vinoJ (m + 1) k P : ℝ) * D)) := by
        refine mul_le_mul_of_nonneg_left (hH.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by rw [e]; ring

end Singmaster

end

section

namespace Singmaster

open Finset
open scoped Real

namespace VinoD

theorem vinoE_nat_mul (x : ℝ) (n : ℕ) : vinoE (x * n) = vinoE x ^ n := by
  induction n with
  | zero => simp [vinoE_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, vinoE_add, ih, pow_succ]

theorem vinoE_int (n : ℤ) : vinoE n = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℤ → M) (X : ℕ) :
    ∑ t ∈ Icc (1 : ℤ) X, f t = ∑ i ∈ range X, f ((i : ℤ) + 1) := by
  refine Finset.sum_nbij' (fun t => (t - 1).toNat) (fun i : ℕ => (i : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_Icc] at ht; simp only [mem_range]; omega
  · intro i hi; simp only [mem_Icc]; simp only [mem_range] at hi; omega
  · intro t ht; simp only [mem_Icc] at ht; omega
  · intro i _; omega
  · intro t ht; simp only [mem_Icc] at ht; congr 1; omega

theorem norm_vinoE_sub_one (x : ℝ) : ‖vinoE x - 1‖ = ‖2 * Real.sin (π * x)‖ := by
  have : vinoE x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
    rw [vinoE]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one]
  congr 3; ring

theorem four_mul_abs_le (x : ℝ) (h2 : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖vinoE x - 1‖ := by
  have hπ := Real.pi_pos
  have hpx : |π * x| = π * |x| := by rw [abs_mul, abs_of_pos hπ]
  have h1 : |π * x| ≤ π := by rw [hpx]; nlinarith [abs_nonneg x]
  have h3 : 2 / π * (π * |x|) ≤ Real.sin (π * |x|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg x])
  have h4 : 2 / π * (π * |x|) = 2 * |x| := by field_simp
  rw [norm_vinoE_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi h1, hpx]
  linarith

theorem norm_geom_le (x : ℝ) (hx : x ≠ 0) (h2 : |x| ≤ 1 / 2) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t)‖ ≤ 1 / (2 * |x|) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h4 := four_mul_abs_le x h2
  have hz1 : vinoE x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; linarith
  have hsum : ∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t) =
      vinoE x * ((vinoE x ^ X - 1) / (vinoE x - 1)) := by
    rw [sum_Icc_one]
    have : ∀ i : ℕ, vinoE (x * (((i : ℤ) + 1 : ℤ) : ℝ)) = vinoE x * vinoE x ^ i := by
      intro i
      have := vinoE_nat_mul x (i + 1)
      push_cast at this ⊢
      rw [this, pow_succ, mul_comm]
    simp only [this]
    rw [← mul_sum, geom_sum_eq (sub_ne_zero.1 hz1)]
  rw [hsum, norm_mul, norm_vinoE, one_mul, norm_div]
  have hn : ‖vinoE x ^ X - 1‖ ≤ 2 := by
    calc ‖vinoE x ^ X - 1‖ ≤ ‖vinoE x ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_vinoE]; norm_num
  have hpos : 0 < ‖vinoE x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

noncomputable def hfun (X : ℕ) (x : ℝ) : ℝ := 1 / max (2 * |x|) (1 / (X : ℝ))

theorem hfun_zero {X : ℕ} (hX : 1 ≤ X) : hfun X 0 = X := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_zero, mul_zero, max_eq_right (by positivity)]
  field_simp

theorem hfun_neg (X : ℕ) (x : ℝ) : hfun X (-x) = hfun X x := by
  rw [hfun, hfun, abs_neg]

theorem hfun_anti {X : ℕ} (hX : 1 ≤ X) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    hfun X y ≤ hfun X x := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  refine one_div_le_one_div_of_le (lt_max_of_lt_right (by positivity)) ?_
  exact max_le_max (by linarith) le_rfl

theorem hfun_le_inv {X : ℕ} (hX : 1 ≤ X) {x : ℝ} (hx : x ≠ 0) :
    hfun X x ≤ 1 / (2 * |x|) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hx' : 0 < |x| := abs_pos.2 hx
  unfold hfun
  exact one_div_le_one_div_of_le (by positivity) (le_max_left _ _)

theorem norm_sum_le_X (θ : ℝ) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ X := by
  calc ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ ∑ t ∈ Icc (1 : ℤ) X, ‖vinoE (θ * t)‖ :=
        norm_sum_le _ _
    _ = X := by simp [norm_vinoE]

theorem norm_sum_le_hfun (θ : ℝ) {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ hfun X (θ - round θ) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hshift : ∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t) =
      ∑ t ∈ Icc (1 : ℤ) X, vinoE ((θ - round θ) * t) := by
    refine sum_congr rfl fun t _ => ?_
    have : θ * t = (θ - round θ) * t + ((round θ * t : ℤ) : ℝ) := by push_cast; ring
    rw [this, vinoE_add, vinoE_int, mul_one]
  rw [hshift]
  by_cases hc : 2 * |θ - round θ| ≤ 1 / (X : ℝ)
  · have : hfun X (θ - round θ) = X := by
      unfold hfun; rw [max_eq_right hc]; field_simp
    rw [this]
    exact norm_sum_le_X _ X
  · rw [not_le] at hc
    have hne : θ - round θ ≠ 0 := by
      intro h; rw [h, abs_zero, mul_zero] at hc
      exact absurd hc (not_lt.2 (by positivity))
    have hm : hfun X (θ - round θ) = 1 / (2 * |θ - round θ|) := by
      unfold hfun; rw [max_eq_left hc.le]
    rw [hm]
    exact norm_geom_le _ hne (abs_sub_round θ) X

theorem rank_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ)
    (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ ∑ j ∈ range T.card, hfun X (α * j) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert haT, card_insert_of_notMem haT, sum_range_succ]
    have ih' := ih fun s hs => hT s (mem_insert_of_mem hs)
    have hra := hT a (mem_insert_self _ _)
    set m : ℤ := ⌈r / α⌉ with hm
    have hmr : r ≤ α * m := by
      have := Int.le_ceil (r / α)
      rw [← hm] at this
      rw [div_le_iff₀ hα] at this
      linarith
    have hma : m ≤ a := by
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hsub : T ⊆ Ico m a := by
      intro x hx
      rw [mem_Ico]
      refine ⟨?_, hlt x hx⟩
      have h1 := hT x (mem_insert_of_mem hx)
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hcard : (T.card : ℤ) ≤ a - m := by
      have := card_le_card hsub
      rw [Int.card_Ico] at this
      omega
    have hcard' : (T.card : ℝ) ≤ a - m := by exact_mod_cast hcard
    have : hfun X (α * a - r) ≤ hfun X (α * (T.card : ℕ)) := by
      refine hfun_anti hX (by positivity) ?_
      nlinarith
    linarith

theorem range_sum_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) {n N : ℕ} (hn : n ≤ N)
    (hN : 1 ≤ N) :
    ∑ j ∈ range n, hfun X (α * j) ≤ X + (1 + Real.log N) / (2 * α) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hpos : 0 ≤ (1 + Real.log N) / (2 * α) := by positivity
  cases n with
  | zero => simp only [range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, hfun_zero hX]
    have h1 : ∀ j ∈ range n,
        hfun X (α * ((j + 1 : ℕ) : ℝ)) ≤ (1 / (2 * α)) * (1 / ((j : ℝ) + 1)) := by
      intro j _
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hne : α * ((j + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      refine (hfun_le_inv hX hne).trans (le_of_eq ?_)
      rw [abs_of_pos (by push_cast; positivity)]
      push_cast
      field_simp
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have h3 : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = ((harmonic n : ℚ) : ℝ) := by
      simp [harmonic]
    rw [h3] at h2
    have h4 : ((harmonic n : ℚ) : ℝ) ≤ 1 + Real.log N := by
      refine (harmonic_le_one_add_log n).trans ?_
      have : Real.log n ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos n with rfl | hpn
        · simpa using hlog
        · exact Real.log_le_log (by exact_mod_cast hpn) (by exact_mod_cast (by omega : n ≤ N))
      linarith
    have h5 : (1 / (2 * α)) * ((harmonic n : ℚ) : ℝ) ≤ (1 + Real.log N) / (2 * α) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    linarith

theorem one_sided {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ) {N : ℕ}
    (hN : 1 ≤ N) (hc : T.card ≤ N) (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ X + (1 + Real.log N) / (2 * α) :=
  (rank_bound hX hα r T hT).trans (range_sum_le hX hα hc hN)

theorem card_Icc_X (X : ℕ) : (Icc (-(X : ℤ)) X).card = 2 * X + 1 := by
  rw [Int.card_Icc]; omega

theorem fiber_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℤ) :
    ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤
      2 * (X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α)) := by
  set T := (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r) with hTdef
  have hN : 1 ≤ 3 * X := by omega
  have hTc : T.card ≤ 3 * X := by
    have : T.card ≤ (Icc (-(X : ℤ)) X).card := card_le_card (filter_subset _ _)
    rw [card_Icc_X] at this
    omega
  have hcongr : ∑ s ∈ T, hfun X (α * s - round (α * s)) = ∑ s ∈ T, hfun X (α * s - r) := by
    refine sum_congr rfl fun s hs => ?_
    rw [hTdef, mem_filter] at hs
    rw [hs.2]
  rw [hcongr, ← sum_filter_add_sum_filter_not T (fun s : ℤ => r ≤ α * s)]
  have hpos : ∑ s ∈ T.filter (fun s : ℤ => r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) :=
    one_sided hX hα r _ hN ((card_le_card (filter_subset _ _)).trans hTc)
      fun s hs => (mem_filter.1 hs).2
  have hneg : ∑ s ∈ T.filter (fun s : ℤ => ¬ r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) := by
    set U := T.filter (fun s : ℤ => ¬ r ≤ α * s) with hU
    have hinj : Function.Injective (fun s : ℤ => -s) := neg_injective
    have hsum : ∑ s ∈ U, hfun X (α * s - r) =
        ∑ y ∈ U.image (fun s : ℤ => -s), hfun X (α * y - ((-r : ℤ) : ℝ)) := by
      rw [sum_image (fun a _ b _ h => hinj h)]
      refine sum_congr rfl fun s _ => ?_
      rw [← hfun_neg]
      congr 1
      push_cast
      ring
    rw [hsum]
    refine one_sided hX hα _ _ hN ?_ ?_
    · refine (card_image_le).trans ?_
      exact (card_le_card (filter_subset _ _)).trans hTc
    · intro y hy
      rw [mem_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have := (mem_filter.1 hs).2
      rw [not_le] at this
      push_cast
      linarith
  linarith

theorem sum_hfun_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) ≤
      (2 * α * X + 2) * (2 * (X + (1 + Real.log (3 * X)) / (2 * α))) := by
  set R : ℤ := ⌊α * X + 1 / 2⌋ with hR
  have hRle : (R : ℝ) ≤ α * X + 1 / 2 := Int.floor_le _
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 (by positivity)
  have hmaps : ∀ s ∈ Icc (-(X : ℤ)) X, round (α * s) ∈ Icc (-R) R := by
    intro s hs
    rw [mem_Icc] at hs
    have hs1 : |(s : ℝ)| ≤ X := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have h1 : |α * s| ≤ α * X := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hs1 hα.le
    have h2 := abs_sub_round (α * s)
    have h3 : |((round (α * s) : ℤ) : ℝ)| ≤ α * X + 1 / 2 := by
      calc |((round (α * s) : ℤ) : ℝ)| = |α * s - (α * s - round (α * s))| := by ring_nf
        _ ≤ |α * s| + |α * s - round (α * s)| := abs_sub _ _
        _ ≤ α * X + 1 / 2 := by linarith
    rw [abs_le] at h3
    rw [mem_Icc]
    constructor
    · have : -(round (α * s)) ≤ R := Int.le_floor.2 (by push_cast; linarith [h3.1])
      omega
    · exact Int.le_floor.2 h3.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hbound : ∀ r ∈ Icc (-R) R,
      ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    intro r _
    have := fiber_bound hX hα r
    push_cast at this
    exact this
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  have hc : (((R + 1 - -R).toNat : ℕ) : ℝ) ≤ 2 * α * X + 2 := by
    have : (((R + 1 - -R).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
      have : ((R + 1 - -R).toNat : ℤ) = 2 * R + 1 := by omega
      have h2 : (((R + 1 - -R).toNat : ℕ) : ℝ) = (((R + 1 - -R).toNat : ℤ) : ℝ) := by norm_cast
      rw [h2, this]; push_cast; ring
    rw [this]; linarith
  have hnn : 0 ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    have : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX
      linarith)
    positivity
  exact mul_le_mul_of_nonneg_right hc hnn

theorem alg_bound {α x L : ℝ} (hα : 0 < α) (hx : 1 ≤ x) (hL : 1 ≤ L) :
    (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) ≤ 8 * (α * x ^ 2 + α⁻¹) * L := by
  have hx0 : 0 < x := by linarith
  have hamgm : 2 * x ≤ α * x ^ 2 + α⁻¹ := by
    have : α * x ^ 2 + α⁻¹ - 2 * x = (α * x - 1) ^ 2 / α := by field_simp; ring
    have h2 : 0 ≤ (α * x - 1) ^ 2 / α := by positivity
    linarith
  have hexp : (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) =
      4 * α * x ^ 2 + 2 * x * (1 + L) + 4 * x + 2 * (1 + L) * α⁻¹ := by
    field_simp; ring
  rw [hexp]
  have hi : 0 < α⁻¹ := inv_pos.2 hα
  have h1 : 4 * α * x ^ 2 ≤ 4 * (α * x ^ 2) * L := by nlinarith [mul_pos hα (pow_pos hx0 2)]
  have h2 : 2 * x * (1 + L) + 4 * x ≤ 8 * x * L := by nlinarith
  have h3 : 8 * x * L ≤ 4 * (α * x ^ 2 + α⁻¹) * L := by nlinarith
  have h4 : 2 * (1 + L) * α⁻¹ ≤ 4 * L * α⁻¹ := by nlinarith
  nlinarith [mul_pos hα (pow_pos hx0 2)]

theorem vinoD_neg (α : ℝ) (X : ℕ) : vinoD (-α) X = vinoD α X := by
  unfold vinoD
  refine sum_equiv (Equiv.neg ℤ) (fun i => by simp [mem_Icc]; omega) fun s _ => ?_
  refine congrArg (‖·‖) (sum_congr rfl fun t _ => ?_)
  congr 1
  simp

theorem vinoD_le_sum {X : ℕ} (hX : 1 ≤ X) (α : ℝ) :
    vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) :=
  sum_le_sum fun s _ => norm_sum_le_hfun (α * s) hX

theorem vinoD_le_triv (α : ℝ) (X : ℕ) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h : vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, (X : ℝ) :=
    sum_le_sum fun s _ => norm_sum_le_X (α * s) X
  rw [sum_const, card_Icc_X, nsmul_eq_mul] at h
  push_cast at h
  have : (X : ℝ) ≤ X ^ 2 ∨ X = 0 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · right; exact h0
    · left; have : (1 : ℝ) ≤ X := by exact_mod_cast h0
      nlinarith
  rcases this with h1 | h1
  · nlinarith [sq_nonneg (X : ℝ)]
  · subst h1; simp at h ⊢; linarith

theorem vinoD_le_log {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    vinoD α X ≤ 8 * (α * (X : ℝ) ^ 2 + α⁻¹) * Real.log (3 * X) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 1 ≤ Real.log (3 * X) := by
    have h3 : Real.exp 1 ≤ 3 * X := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  exact (vinoD_le_sum hX α).trans ((sum_hfun_le hX hα).trans (alg_bound hα hX1 hL))

end VinoD

theorem vino_dBound : VinoDBound := by
  refine ⟨8, by norm_num, fun α X hα hX => ⟨VinoD.vinoD_le_triv α X, ?_⟩⟩
  rcases hα.lt_or_gt with hneg | hpos
  · rw [← VinoD.vinoD_neg, abs_of_neg hneg]
    exact VinoD.vinoD_le_log hX (neg_pos.2 hneg)
  · have := VinoD.vinoD_le_log hX hpos
    rwa [abs_of_pos hpos]

end Singmaster

end

section

namespace Singmaster

open Finset
open scoped Real

theorem sum_Icc_two_mul (k : ℕ) : ∑ h ∈ Icc 1 k, 2 * h = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

theorem prod_Icc_pow_sq (ℓ P k : ℕ) :
    ∏ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 =
      (ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) := by
  have : ∀ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 = (ℓ : ℝ) ^ 2 * (P : ℝ) ^ (2 * h) := by
    intro h _
    push_cast
    ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  rw [Finset.prod_pow_eq_pow_sum, sum_Icc_two_mul]
  simp [pow_mul]

def MVTWith (C₁ C₂ : ℝ) : Prop :=
  ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

def DBoundWith (C_D : ℝ) : Prop :=
  ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C_D * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

theorem vinoD_nonneg (α : ℝ) (X : ℕ) : 0 ≤ vinoD α X :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem vinoD_le_three (α : ℝ) {X : ℕ} (hX : 1 ≤ X) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h1 : ∀ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖ ≤ X := by
    intro s _
    refine (norm_sum_le _ _).trans ?_
    simp [norm_vinoE]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul]
  have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
  rw [this]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  push_cast
  nlinarith

theorem vino_pointwise {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hM : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hD : DBoundWith C_D) (k m P : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hP : (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P) (α : ℕ → ℝ) (I : Finset ℕ)
    (g : ℕ → ℝ)
    (hg : ∀ h ∈ I, α h ≠ 0 ∧ |α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹ ≤ g h) :
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * (k * (k + m)) ^ 2) ≤
      C₁ ^ (2 * (k * (k + m)) * m) * ((k * (k + m) : ℕ) : ℝ) ^ (2 * k) *
        (P : ℝ) ^ ((4 * ((k * (k + m) : ℕ) : ℝ) ^ 2) +
          k * (k + 1) * (1 - 1 / (k : ℝ)) ^ m) *
        ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h * Real.log (3 * ((k * (k + m) * P ^ h : ℕ) : ℝ))
          else 3) := by
  set ℓ : ℕ := k * (k + m) with hℓdef
  have hk0 : 0 < k := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.mul_pos hk0 (by omega)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) := by
      refine Real.one_le_rpow (by linarith) ?_
      have : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      positivity
    exact_mod_cast h1.trans hP
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hHolder := hH k ℓ P α hℓ1 hP1
  have hJ := hM k m ℓ P hk hm le_rfl hP
  have hprod : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ∏ h ∈ Icc 1 k, ((((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 *
        (if h ∈ I then C_D * g h * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3)) := by
    refine Finset.prod_le_prod₀ (fun h _ => vinoD_nonneg _ _) fun h hh => ?_
    have hX1 : 1 ≤ ℓ * P ^ h := Nat.mul_pos hℓ1 (pow_pos hP1 h)
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      obtain ⟨hne, hgh⟩ := hg h hhI
      refine (hD (α h) _ hne hX1).2.trans ?_
      have hXR : (P : ℝ) ^ h ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by
        have : P ^ h ≤ ℓ * P ^ h := Nat.le_mul_of_pos_left _ hℓ1
        exact_mod_cast this
      have hXpos : (0 : ℝ) < ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
      have hlog : 0 ≤ Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) :=
        Real.log_nonneg (by have : (1 : ℝ) ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
                            linarith)
      have hPh2 : (P : ℝ) ^ (2 * h) ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) hXR 2
      have hPh2pos : (0 : ℝ) < (P : ℝ) ^ (2 * h) := by positivity
      have hinv : |α h|⁻¹ ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by
        have h0 : 0 ≤ |α h|⁻¹ := by positivity
        calc |α h|⁻¹ = |α h|⁻¹ * ((P : ℝ) ^ (2 * h) * ((P : ℝ) ^ (2 * h))⁻¹) := by
              rw [mul_inv_cancel₀ hPh2pos.ne', mul_one]
          _ ≤ |α h|⁻¹ * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = _ := by ring
      have hbr : |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹ ≤
          ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h := by
        calc _ ≤ |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 +
              ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by ring
          _ ≤ _ := by gcongr
      calc C_D * (|α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹) *
            Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ))
          ≤ C_D * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h) * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) := by
            gcongr
        _ = _ := by ring
    · simp only [hhI, ↓reduceIte]
      calc vinoD (α h) (ℓ * P ^ h) ≤ 3 * (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 := vinoD_le_three _ hX1
        _ = _ := by ring
  set G : ℝ := ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
    Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3) with hG
  set ϑ : ℝ := (1 - 1 / (k : ℝ)) ^ m with hϑ
  set e : ℝ := (2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * ϑ with he
  have hprod' : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G := by
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, prod_Icc_pow_sq]
  have hJ0 : (0 : ℝ) ≤ vinoJ ℓ k P := Nat.cast_nonneg _
  have hJ2 : (vinoJ ℓ k P : ℝ) ^ 2 ≤ (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 :=
    pow_le_pow_left₀ hJ0 hJ 2
  have hPe : (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1)) =
      (P : ℝ) ^ ((4 * (ℓ : ℝ) ^ 2) + k * (k + 1) * ϑ) := by
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := Nat.cast_sub hℓ1 |>.trans (by simp)
    rw [← Real.rpow_natCast (P : ℝ) (4 * ℓ * (ℓ - 1)), ← Real.rpow_natCast (P : ℝ) (k * (k + 1)),
      ← Real.rpow_natCast ((P : ℝ) ^ e) 2, ← Real.rpow_mul hPpos.le, ← Real.rpow_add hPpos,
      ← Real.rpow_add hPpos]
    congr 1
    push_cast
    rw [hcast, he]
    ring
  have hC1pos : (0 : ℝ) < C₁ := by linarith
  calc _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) := hHolder
    _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 *
        (((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G) := by
        gcongr
        exact Finset.prod_nonneg fun h _ => vinoD_nonneg _ _
    _ = C₁ ^ (2 * ℓ * m) * (ℓ : ℝ) ^ (2 * k) *
        ((P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1))) * G := by
        rw [mul_pow, ← pow_mul]
        ring_nf
    _ = _ := by rw [hPe]

end Singmaster

end

section

namespace Singmaster

open Finset
open scoped Real

theorem taylor_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) {u v : ℝ} (huv : u < v) (hsub : Set.Icc u v ⊆ U)
    (N : ℕ) : ∃ ξ ∈ Set.Ioo u v, f v - ∑ k ∈ range (N + 1),
      iteratedDeriv k f u / k.factorial * (v - u) ^ k =
        iteratedDeriv (N + 1) f ξ * (v - u) ^ (N + 1) / (N + 1).factorial := by
  have hI : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv.le
  have hudo : UniqueDiffOn ℝ (Set.uIcc u v) := by
    rw [hI]; exact uniqueDiffOn_Icc huv
  have hcd : ∀ m : ℕ, ContDiffOn ℝ m f (Set.uIcc u v) := fun m =>
    (hf.of_le (by exact_mod_cast le_top)).mono (hI ▸ hsub)
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin N f (Set.uIcc u v)) (Set.uIoo u v) :=
    ((hcd (N + 1)).differentiableOn_iteratedDerivWithin (by exact_mod_cast N.lt_succ_self)
      hudo).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange huv.ne (hcd N) hdiff
  have hat : ∀ (m : ℕ), ∀ x ∈ Set.Icc u v,
      iteratedDerivWithin m f (Set.uIcc u v) x = iteratedDeriv m f x :=
    fun m x hx => iteratedDerivWithin_eq_iteratedDeriv hudo
      (((hf.of_le (by exact_mod_cast le_top)).contDiffAt (hU.mem_nhds (hsub hx)))) (hI ▸ hx)
  refine ⟨ξ, by rwa [Set.uIoo_of_le huv.le] at hξ, ?_⟩
  rw [Set.uIoo_of_le huv.le] at hξ
  rw [hat _ ξ (Set.Ioo_subset_Icc_self hξ)] at h
  rw [taylor_within_apply] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hat k u (Set.left_mem_Icc.2 huv.le), smul_eq_mul]
  ring

noncomputable def vinoPoly (f : ℝ → ℝ) (R : ℕ) (n q : ℝ) : ℝ :=
  ∑ r ∈ range (R + 1), iteratedDeriv r f n / r.factorial * q ^ r

theorem norm_sum_shift_le (g : ℤ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (A B : ℤ) (Q q : ℕ) (hq : q ≤ Q) :
    ‖∑ n ∈ Icc A B, g n - ∑ n ∈ Icc A (B - Q), g (n + q)‖ ≤ Q := by
  have hsub : (Icc A (B - Q)).image (· + (q : ℤ)) ⊆ Icc A B := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have himg : ∑ n ∈ Icc A (B - Q), g (n + q) =
      ∑ m ∈ (Icc A (B - Q)).image (· + (q : ℤ)), g m := by
    rw [Finset.sum_image]
    intro x _ y _ h
    simpa using h
  rw [himg, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), ‖g m‖
      ≤ ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => hg m
    _ = ((Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card : ℝ) := by simp
    _ ≤ Q := by
        have h1 := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_image_of_injective _ (add_left_injective _), Int.card_Icc,
          Int.card_Icc] at h1
        have : (Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card ≤ Q := by
          omega
        exact_mod_cast this

theorem abs_sub_vinoPoly_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R : ℕ) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B)
    {n q : ℝ} (hn : a ≤ n) (hq : 0 < q) (hnq : n + q ≤ b) :
    |f (n + q) - vinoPoly f R n q| ≤ B * q ^ (R + 1) := by
  have hsub : Set.Icc n (n + q) ⊆ Set.Ioo (a - 1) (b + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ξ, hξ, h⟩ := taylor_iteratedDeriv isOpen_Ioo hf (show n < n + q by linarith) hsub R
  rw [add_sub_cancel_left] at h
  have h' : f (n + q) - vinoPoly f R n q =
      iteratedDeriv (R + 1) f ξ * q ^ (R + 1) / (R + 1).factorial := by
    rw [← h, vinoPoly]
  rw [h', abs_div, abs_mul, abs_pow, abs_of_pos hq, Nat.abs_cast, mul_comm, mul_div_assoc,
    mul_comm]
  have hξ' : ξ ∈ Set.Icc a b := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have := hB ξ hξ'
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem norm_expSum_le_avg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R V : ℕ)
    (hV : 1 ≤ V) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B) :
    ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
  set S := ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n) with hS
  set P : Finset (ℕ × ℕ) := Icc 1 V ×ˢ Icc 1 V with hP
  set E : ℝ := (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) with hE
  have hB0 : 0 ≤ B :=
    (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans (hB a ⟨le_rfl, hab⟩)
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  let T : ℕ × ℕ → ℂ := fun p => ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
    vinoE (vinoPoly f R n ((p.1 * p.2 : ℕ) : ℝ))
  have key : ∀ p ∈ P, ‖S - T p‖ ≤ E := by
    intro p hp
    rw [hP, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    set q : ℕ := p.1 * p.2 with hq
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hqV : q ≤ V ^ 2 := by
      rw [hq, sq]; exact Nat.mul_le_mul hx2 hy2
    have h1 := norm_sum_shift_le (fun n : ℤ => vinoE (f n)) (fun n => (norm_vinoE _).le)
      ⌈a⌉ ⌊b⌋ (V ^ 2) q hqV
    have h2 : ‖∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p‖ ≤
        2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
      rw [show T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        vinoE (vinoPoly f R n q) from rfl, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
          ‖vinoE (f ((n + q : ℤ) : ℝ)) - vinoE (vinoPoly f R n q)‖ ≤
            2 * π * (B * (V : ℝ) ^ (2 * (R + 1))) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hna : a ≤ n := (Int.le_ceil a).trans (by exact_mod_cast hn.1)
        have hnb : (n : ℝ) + q ≤ b := by
          have h3 : n + (q : ℤ) ≤ ⌊b⌋ := by
            have : (q : ℤ) ≤ ((V ^ 2 : ℕ) : ℤ) := by exact_mod_cast hqV
            omega
          have h4 : ((n + (q : ℤ) : ℤ) : ℝ) ≤ b :=
            (Int.cast_le.2 h3).trans (Int.floor_le b)
          push_cast at h4
          exact h4
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
        have h5 := abs_sub_vinoPoly_le hf R hB hna hqpos hnb
        have h6 : (q : ℝ) ^ (R + 1) ≤ (V : ℝ) ^ (2 * (R + 1)) := by
          rw [pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          exact_mod_cast hqV
        refine (norm_vinoE_sub_le _ _).trans ?_
        push_cast
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h6 hB0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) ≤ b - a + 1 := by
        rw [Int.card_Icc]
        have h7 : ((⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ b - a + 1 := by
          have := Int.floor_le b
          have := Int.le_ceil a
          have : (0 : ℝ) ≤ (V : ℝ) ^ 2 := by positivity
          push_cast
          linarith
        rcases le_or_gt 0 (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉) with h8 | h8
        · rw [← Int.cast_natCast, Int.toNat_of_nonneg h8]
          exact h7
        · rw [Int.toNat_of_nonpos h8.le]
          simp
          linarith
      calc ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) *
            (2 * π * (B * (V : ℝ) ^ (2 * (R + 1))))
          ≤ (b - a + 1) * (2 * π * (B * (V : ℝ) ^ (2 * (R + 1)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by ring
    have h1' : ‖S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ))‖ ≤
        (V : ℝ) ^ 2 := by
      have := h1
      simpa using this
    calc ‖S - T p‖ = ‖(S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
            vinoE (f ((n + q : ℤ) : ℝ))) +
          (∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
  have hPcard : (P.card : ℝ) = (V : ℝ) ^ 2 := by simp [hP, sq]
  have hsum : ‖∑ p ∈ P, (S - T p)‖ ≤ P.card * E := by
    refine (norm_sum_le_of_le _ key).trans ?_
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hPpos : (0 : ℝ) < P.card := by rw [hPcard]; positivity
  have hTsum : ‖∑ p ∈ P, T p‖ ≤ ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ := by
    have hc : ∑ p ∈ P, T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        ∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ)) := by
      rw [Finset.sum_comm, hP]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_product]
    rw [hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      norm_nonneg _)
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hS' : (P.card : ℝ) * ‖S‖ ≤ (P.card : ℝ) * E + ‖∑ p ∈ P, T p‖ := by
    have : (P.card : ℝ) * ‖S‖ = ‖(P.card : ℂ) * S‖ := by
      rw [norm_mul]; simp
    rw [this]
    calc ‖(P.card : ℂ) * S‖ = ‖((P.card : ℂ) * S - ∑ p ∈ P, T p) + ∑ p ∈ P, T p‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsum le_rfl)
  rw [hPcard] at hS' hPpos
  have : ‖S‖ ≤ ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ + E := by
    have hne : ((V : ℝ) ^ 2) ≠ 0 := hPpos.ne'
    calc ‖S‖ = ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * ‖S‖) := by field_simp
      _ ≤ ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * E + ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
          ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖) := by
          gcongr
          exact hS'.trans (by linarith [hTsum])
      _ = _ := by field_simp; ring
  linarith [this, hE]

theorem taylor_exponent_le {L LF lα r : ℝ} (hL : 0 < L) (hLF : 4 * L ≤ LF) (hlα : 0 ≤ lα)
    (hs : lα * LF ^ 2 / L ^ 3 < 1 / 2197) (hr1 : 10 * (LF / L) + 1 ≤ r)
    (hr2 : r ≤ 13 * (LF / L)) : r ^ 3 * lα + LF - r * L / 2 ≤ -L / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = LF / L := ⟨_, rfl⟩
  rw [← hA] at hr1 hr2
  have hLFA : LF = A * L := by rw [hA]; field_simp
  have hA4 : 4 ≤ A := by
    rw [hA, le_div_iff₀ hL]; exact hLF
  have hr0 : 0 ≤ r := by linarith
  have h1 : lα * A ^ 2 < L / 2197 := by
    have : lα * LF ^ 2 / L ^ 3 = lα * A ^ 2 / L := by rw [hLFA]; field_simp
    rw [this, div_lt_iff₀ hL] at hs
    linarith
  have h2 : r ^ 3 ≤ (13 * A) ^ 3 := pow_le_pow_left₀ hr0 hr2 3
  have h3 : r ^ 3 * lα ≤ LF := by
    calc r ^ 3 * lα ≤ (13 * A) ^ 3 * lα := mul_le_mul_of_nonneg_right h2 hlα
      _ = 2197 * A * (lα * A ^ 2) := by ring
      _ ≤ 2197 * A * (L / 2197) := by gcongr
      _ = LF := by rw [hLFA]; ring
  have h4 : (10 * A + 1) * L / 2 ≤ r * L / 2 := by gcongr
  rw [hLFA] at h3 ⊢
  nlinarith [h3, h4]

def VinoDerivBound (X F α a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
    α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
      t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F

def VinogradovPoly : Prop := ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    VinoDerivBound X F α a b f →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    (((⌊X ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊, ∑ y ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊,
        vinoE (vinoPoly f (10 * ⌈Real.log F / Real.log X⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2)

theorem vinogradov_expSum_of_poly (h : VinogradovPoly) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2) := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, C₀, hC₀, hh⟩ := h
  refine ⟨min c₀ 8, lt_min hc₀ (by norm_num), min δ₀ (1 / 2197), lt_min hδ₀ (by norm_num),
    C₀ + 11, by positivity, ?_⟩
  intro X F α a b f hX hF hα ha hab hb hcd hder hsmall
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLF : 4 * Real.log X ≤ Real.log F := by
    have := Real.log_le_log (by positivity) hF
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hα0 : 0 < α := by linarith
  have hlα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hsmall₀ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ₀ :=
    hsmall.trans_le (min_le_left _ _)
  have hsmall₁ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < 1 / 2197 :=
    hsmall.trans_le (min_le_right _ _)
  set L := Real.log X with hLdef
  set LF := Real.log F with hLFdef
  set A := LF / L with hAdef
  have hA4 : 4 ≤ A := by rw [hAdef, le_div_iff₀ hL]; exact hLF
  set Rn : ℕ := 10 * ⌈A⌉₊ with hRn
  have hceil1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hceil2 : (⌈A⌉₊ : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceilZ : ((⌈A⌉ : ℤ) : ℝ) = (⌈A⌉₊ : ℝ) := by
    rw [← Int.natCast_ceil_eq_ceil (by linarith), Int.cast_natCast]
  set V : ℕ := ⌊X ^ ((1 : ℝ) / 4)⌋₊ with hVdef
  have hXq : 1 ≤ X ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hV : 1 ≤ V := Nat.le_floor (by simpa using hXq)
  have hVle : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hexpL : X = Real.exp L := (Real.exp_log hX0).symm

  have hV2 : (V : ℝ) ^ 2 ≤ Real.exp (L / 2) := by
    calc (V : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
      _ = Real.exp (L / 2) := by
        rw [Real.rpow_def_of_pos hX0, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
  set r : ℕ := Rn + 1 with hr
  set B : ℝ := α ^ ((r : ℝ) ^ 3) * F / X ^ r with hBdef
  have hr1 : 1 ≤ r := by omega
  have hrcast : (r : ℝ) = 10 * (⌈A⌉₊ : ℝ) + 1 := by simp [hr, hRn]
  have hrle : (r : ℝ) ≤ 10 * ((⌈A⌉ : ℤ) : ℝ) + 1 := by rw [hceilZ, hrcast]
  have hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (Rn + 1) f t| / (Rn + 1).factorial ≤ B := by
    intro t ht
    have htX : X ≤ t := ha.trans ht.1
    have h1 := (hder r hr1 hrle t ht).2
    have hfac : (0 : ℝ) < r.factorial := by positivity
    have hXr : 0 < X ^ r := by positivity
    have h2 : X ^ r * (|iteratedDeriv r f t| / r.factorial) ≤ α ^ ((r : ℝ) ^ 3) * F := by
      calc X ^ r * (|iteratedDeriv r f t| / r.factorial)
          ≤ t ^ r * (|iteratedDeriv r f t| / r.factorial) := by gcongr
        _ = t ^ r * |iteratedDeriv r f t| / r.factorial := by ring
        _ ≤ _ := h1
    rw [hBdef, le_div_iff₀ hXr, mul_comm]
    exact h2
  have h1 : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) :=
    norm_expSum_le_avg hab hcd Rn V hV hB
  have havg : ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ ≤
      C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) :=
    hh X F α a b f hX hF hα ha hab hb hcd hder hsmall₀

  have hLF2 : 16 * L ^ 2 ≤ LF ^ 2 := by nlinarith
  have hLFpos : 0 < LF := by linarith
  have hK : L ^ 3 / LF ^ 2 ≤ L / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hL 2]
  have hK0 : 0 ≤ L ^ 3 / LF ^ 2 := by positivity
  have hmin : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ L / 2 := by
    calc min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ 8 * (L / 16) := by
          gcongr
          exact min_le_right _ _
      _ = L / 2 := by ring
  set Ec : ℝ := Real.exp (-min c₀ 8 * L ^ 3 / LF ^ 2) with hEc
  have hEcdef : -min c₀ 8 * L ^ 3 / LF ^ 2 = -(min c₀ 8 * (L ^ 3 / LF ^ 2)) := by ring
  have hEc1 : Real.exp (-L / 2) ≤ Ec := by
    rw [hEc, hEcdef]
    exact Real.exp_le_exp.2 (by linarith)
  have hEc2 : Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ Ec := by
    rw [hEc, hEcdef, show -c₀ * L ^ 3 / LF ^ 2 = -(c₀ * (L ^ 3 / LF ^ 2)) by ring]
    refine Real.exp_le_exp.2 ?_
    have : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ c₀ * (L ^ 3 / LF ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hK0
    linarith
  have hXexp : X * Real.exp (-L / 2) = Real.exp (L / 2) := by
    rw [hexpL, ← Real.exp_add]
    congr 1; ring
  have hEc0 : 0 < Ec := Real.exp_pos _
  have hXE : Real.exp (L / 2) ≤ α * X * Ec := by
    calc Real.exp (L / 2) = X * Real.exp (-L / 2) := hXexp.symm
      _ ≤ X * Ec := by gcongr
      _ ≤ α * (X * Ec) := le_mul_of_one_le_left (mul_pos hX0 hEc0).le hα
      _ = α * X * Ec := by ring

  have hF0 : 0 < F := by linarith [pow_pos hX0 4]
  have hBpos : 0 < B := div_pos (mul_pos (Real.rpow_pos_of_pos hα0 _) hF0) (pow_pos hX0 r)
  have hBV : B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ Real.exp (-L / 2) := by
    have hr3 : (V : ℝ) ^ (2 * r) ≤ Real.exp (r * L / 2) := by
      rw [pow_mul]
      calc ((V : ℝ) ^ 2) ^ r ≤ Real.exp (L / 2) ^ r := by gcongr
        _ = Real.exp (r * L / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hBe : B = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) := by
      rw [hBdef, Real.rpow_def_of_pos hα0, Real.exp_sub, Real.exp_add,
        show X ^ r = Real.exp (r * L) by rw [Real.exp_nat_mul, ← hexpL],
        show F = Real.exp LF from (Real.exp_log hF0).symm]
    have hexp := taylor_exponent_le hL hLF hlα hsmall₁ (r := (r : ℝ))
      (by rw [hrcast, ← hAdef]; linarith) (by rw [hrcast, ← hAdef]; linarith)
    calc B * (V : ℝ) ^ (2 * r) ≤ Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) *
          Real.exp (r * L / 2) := by rw [hBe]; gcongr
      _ = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L + r * L / 2) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-L / 2) := Real.exp_le_exp.2 (by linarith)
  have hE2 : 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ 10 * Real.exp (L / 2) := by
    have hpi := Real.pi_lt_d2
    have hba : b - a + 1 ≤ X + 1 := by linarith
    have hX1 : X + 1 ≤ 3 / 2 * X := by linarith
    have hB0 : 0 ≤ B * (V : ℝ) ^ (2 * (Rn + 1)) := mul_nonneg hBpos.le (by positivity)
    calc 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1))
        = (2 * π * (b - a + 1)) * (B * (V : ℝ) ^ (2 * (Rn + 1))) := by ring
      _ ≤ (2 * π * (3 / 2 * X)) * Real.exp (-L / 2) := by
          gcongr
          exact hba.trans hX1
      _ = 3 * π * Real.exp (L / 2) := by rw [← hXexp]; ring
      _ ≤ 10 * Real.exp (L / 2) := by gcongr; linarith
  have hfinal : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤ (C₀ + 11) * α * X * Ec := by
    have hav : C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ C₀ * α * X * Ec := by
      gcongr
    linarith [h1, havg, hav, hV2, hXE, hE2]
  exact hfinal

end Singmaster

end
