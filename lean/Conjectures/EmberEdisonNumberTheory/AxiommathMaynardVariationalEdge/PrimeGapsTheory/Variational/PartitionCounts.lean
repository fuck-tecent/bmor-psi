import Mathlib.Analysis.Normed.Ring.Basic
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardVariationalEdge.PrimeGapsTheory.Sieve.MaynardG

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
Source PrimeGapsTheory.Variational.PartitionCounts (cached source snapshot).
Adapted for Goldbach Proofs.
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

open scoped Finset
open scoped Nat

open Finset

namespace PrimeGaps

private lemma one_le_hammingNorm_of_sum_pos {k : ℕ} (b_vec : Fin k → ℕ)
    (h : 1 ≤ ∑ i, b_vec i) : 1 ≤ hammingNorm b_vec :=
  hammingNorm_pos_iff.mpr fun h0 ↦ by simp [h0] at h

private lemma hammingNorm_mem_Icc (k b : ℕ) (hb : 1 ≤ b) (b_vec : Fin k → ℕ)
    (h : b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b)) :
    hammingNorm b_vec ∈ Finset.Icc 1 b := by
  rw [Finset.mem_piAntidiag] at h
  obtain ⟨hsum, _⟩ := h
  rw [Finset.mem_Icc]
  exact ⟨one_le_hammingNorm_of_sum_pos b_vec (hsum ▸ hb),
    hsum ▸ MaynardGOpt.hammingNorm_le_sum b_vec⟩

private noncomputable def fwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) : Fin k → ℕ :=
  fun i ↦ if h : i ∈ S then c (Finset.equivFinOfCardEq hS ⟨i, h⟩) else 0

private noncomputable def bwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (b_vec : Fin k → ℕ) : Fin r → ℕ :=
  fun j ↦ b_vec ((Finset.equivFinOfCardEq hS).symm j : Fin k)

private lemma fwdF_eq_zero_of_not_mem {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (i : Fin k) (h : i ∉ S) : fwdF S hS c i = 0 :=
  dif_neg h

private lemma fwdF_eq_of_mem {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (i : Fin k) (h : i ∈ S) :
    fwdF S hS c i = c (Finset.equivFinOfCardEq hS ⟨i, h⟩) :=
  dif_pos h

private lemma bwdF_sum_eq {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    ∑ j, bwdF S hS b_vec j = ∑ i, b_vec i := by
  rw [show ∑ j, bwdF S hS b_vec j = ∑ i ∈ S, b_vec i from
        (MaynardGOpt.sum_eq_sum_equivFin hS b_vec).symm,
      show ∑ i, b_vec i = ∑ i ∈ S, b_vec i by
        rw [← hsupp]
        exact (Finset.sum_filter_of_ne fun i _ hne ↦ Nat.pos_of_ne_zero hne).symm]

private lemma bwdF_pos {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    ∀ j, 0 < bwdF S hS b_vec j := fun j ↦ by
  let e : Fin r ≃ S := (Finset.equivFinOfCardEq hS).symm
  have hmem : (e j : Fin k) ∈ {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} := by
    rw [hsupp]
    exact (e j).property
  exact (Finset.mem_filter.mp hmem).2

private lemma bwdF_fwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (c : Fin r → ℕ) :
    bwdF S hS (fwdF S hS c) = c := by
  funext j
  simp [bwdF, fwdF]

private lemma fwdF_bwdF {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (b_vec : Fin k → ℕ)
    (hsupp : {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} = S) :
    fwdF S hS (bwdF S hS b_vec) = b_vec := by
  funext i
  unfold fwdF bwdF
  by_cases h : i ∈ S
  · simp [h]
  · simp only [h, dite_false]
    have hi : i ∉ {i ∈ (Finset.univ : Finset (Fin k)) | 0 < b_vec i} := hsupp ▸ h
    simp [Finset.mem_filter] at hi
    omega

private lemma fwdF_sum_eq {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r) (c : Fin r → ℕ) :
    ∑ i, fwdF S hS c i = ∑ j, c j := by
  rw [show (∑ i, fwdF S hS c i) = ∑ i ∈ S, fwdF S hS c i from
        (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦
          fwdF_eq_zero_of_not_mem S hS c i hi).symm,
      ← Finset.sum_attach S (fun i ↦ fwdF S hS c i)]
  symm
  apply Fintype.sum_equiv (Finset.equivFinOfCardEq hS).symm c
    (fun s : {x // x ∈ S} ↦ fwdF S hS c s.val)
  intro jj
  simp [fwdF]

private lemma fwdF_support {k r : ℕ} (S : Finset (Fin k)) (hS : #S = r)
    (c : Fin r → ℕ) (hc : ∀ j, 0 < c j) :
    {i ∈ (Finset.univ : Finset (Fin k)) | 0 < fwdF S hS c i} = S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold fwdF
  refine ⟨fun h ↦ by by_contra hi; rw [dif_neg hi] at h; exact absurd h (lt_irrefl 0),
    fun hi ↦ by rw [dif_pos hi]; exact hc _⟩

private lemma sum_fiber_eq_choose_mul (k b j r : ℕ) :
    (∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b) with hammingNorm b_vec = r,
        ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))
    =
    k.choose r * ∑ c ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b) with (∀ i, 0 < c i),
      ∏ i, ((j * c i)! / (c i)! : ℕ) := by
  rw [Finset.piAntidiag_univ_fin_eq_antidiagonalTuple,
      Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rcases le_or_gt r b with hrb | hbr
  · rw [MaynardGOpt.sum_fiber_eq_choose_mul j hrb,
      MaynardGFast.antidiagonalTuple_shift r (b - r) (fun i ↦ (j * i)! / i !),
      Nat.sub_add_cancel hrb]
  · have hL : ∀ d ∈ {d ∈ (Finset.Nat.antidiagonalTuple k b) | hammingNorm d = r},
        ∏ i, ((j * d i)! / (d i)! : ℕ) = 0 := by
      intro d hd
      rw [Finset.mem_filter, Nat.mem_antidiagonalTuple] at hd
      obtain ⟨hsum, hcard⟩ := hd
      have hle := MaynardGOpt.hammingNorm_le_sum d
      exact absurd hcard (by omega)
    have hR : ∀ c ∈ {c ∈ (Finset.Nat.antidiagonalTuple r b) | ∀ i, 0 < c i},
        ∏ i, ((j * c i)! / (c i)! : ℕ) = 0 := by
      intro c hc
      rw [Finset.mem_filter, Nat.mem_antidiagonalTuple] at hc
      obtain ⟨hsum, hpos⟩ := hc
      have hge : r ≤ ∑ i, c i :=
        calc r = ∑ _ : Fin r, 1 := by simp
          _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ ↦ hpos i
      exact absurd hsum (by omega)
    rw [Finset.sum_eq_zero hL, Finset.sum_eq_zero hR, Nat.mul_zero]

theorem lem_partition_count (k b j : ℕ) (hb : 1 ≤ b) :
    (∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b),
        ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))
    =
    ∑ r ∈ Finset.Icc 1 b, k.choose r * ∑ b_vec ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < b_vec i) then
          ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ)
        else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ((Finset.univ : Finset (Fin k)).piAntidiag b))
      (t := Finset.Icc 1 b)
      (g := hammingNorm)
      (fun b_vec h ↦ hammingNorm_mem_Icc k b hb b_vec h)
      (f := fun b_vec ↦ ∏ i, ((j * b_vec i)! / (b_vec i)! : ℕ))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [sum_fiber_eq_choose_mul k b j r, Finset.sum_filter]

open scoped BigOperators

noncomputable def posSum (r b : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ c_vec ∈ {c ∈ ((univ : Finset (Fin r)).piAntidiag b) | ∀ i, 0 < c i},
    ∏ i : Fin r, φ (c_vec i)

lemma sum_if_pos_eq_posSum (r b : ℕ) (φ : ℕ → ℝ) :
    (∑ c_vec ∈ ((univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < c_vec i) then ∏ i : Fin r, φ (c_vec i) else 0) = posSum r b φ := by
  rw [← Finset.sum_filter]
  rfl

lemma lhs_partition_by_support (k b : ℕ) (φ : ℕ → ℝ) :
    (∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b), ∏ i : Fin k, φ (c_vec i)) =
    ∑ S ∈ (univ : Finset (Fin k)).powerset, ∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b).filter
          (fun c ↦ univ.filter (fun i ↦ 0 < c i) = S),
        ∏ i : Fin k, φ (c_vec i) := by
  classical
  rw [Finset.sum_fiberwise_of_maps_to]
  intros; simp

lemma stratum_eq_posSum (k b : ℕ) (φ : ℕ → ℝ) (hφ0 : φ 0 = 1) (S : Finset (Fin k)) :
    (∑ c_vec ∈ ((univ : Finset (Fin k)).piAntidiag b).filter
        (fun c ↦ univ.filter (fun i ↦ 0 < c i) = S),
      ∏ i : Fin k, φ (c_vec i)) = posSum #S b φ := by
  unfold posSum
  refine Finset.sum_nbij' (bwdF S rfl) (fwdF S rfl) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_piAntidiag] at hc ⊢
    obtain ⟨⟨hsum, _⟩, hsupp⟩ := hc
    refine ⟨⟨?_, fun _ _ ↦ mem_univ _⟩, bwdF_pos S rfl c hsupp⟩
    rw [bwdF_sum_eq S rfl c hsupp, hsum]
  · intro c' hc'
    simp only [mem_filter, mem_piAntidiag] at hc' ⊢
    obtain ⟨⟨hsum, _⟩, hpos⟩ := hc'
    refine ⟨⟨?_, fun _ _ ↦ mem_univ _⟩, fwdF_support S rfl c' hpos⟩
    rw [fwdF_sum_eq S rfl c', hsum]
  · intro c hc
    exact fwdF_bwdF S rfl c (mem_filter.mp hc).2
  · intro c' _
    exact bwdF_fwdF S rfl c'
  · intro c hc
    have hsupp := (mem_filter.mp hc).2
    calc ∏ i : Fin k, φ (c i)
        = ∏ i ∈ S, φ (c i) := by
          refine (Finset.prod_subset (subset_univ S) fun i _ hi ↦ ?_).symm
          have hzero : c i = 0 := by
            by_contra hne
            exact hi (hsupp ▸ mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩)
          rw [hzero, hφ0]
      _ = ∏ j : Fin #S, φ (bwdF S rfl c j) :=
        MaynardGOpt.prod_eq_prod_equivFin rfl fun i ↦ φ (c i)

lemma sum_powerset_by_card (k : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ (univ : Finset (Fin k)).powerset, f #S) =
    ∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * f r := by
  rw [Finset.sum_powerset_apply_card]
  simp [card_univ, nsmul_eq_mul]

lemma posSum_zero (b : ℕ) (hb : 1 ≤ b) (φ : ℕ → ℝ) : posSum 0 b φ = 0 := by
  simp [posSum, show b ≠ 0 from by omega]

lemma posSum_eq_zero_of_lt (r b : ℕ) (hbr : b < r) (φ : ℕ → ℝ) : posSum r b φ = 0 := by
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  simp only [mem_filter, mem_piAntidiag] at hc
  obtain ⟨⟨hsum, _⟩, hpos⟩ := hc
  have hge : ∑ i : Fin r, c i ≥ ∑ i : Fin r, 1 := Finset.sum_le_sum fun i _ ↦ hpos i
  simp [hsum] at hge
  omega

lemma sum_range_eq_sum_Icc (k b : ℕ) (hb : 1 ≤ b) (φ : ℕ → ℝ) :
    (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * posSum r b φ) =
    ∑ r ∈ Finset.Icc 1 b, (k.choose r : ℝ) * posSum r b φ := by
  trans ∑ r ∈ Finset.Icc 0 (max k b), (k.choose r : ℝ) * posSum r b φ
  · refine Finset.sum_subset
      (fun r hr ↦ by rw [Finset.mem_range] at hr; rw [mem_Icc]; omega)
      (fun r _ hr' ↦ by
        rw [Finset.mem_range] at hr'
        rw [Nat.choose_eq_zero_of_lt (by omega : k < r), Nat.cast_zero, zero_mul])
  · refine (Finset.sum_subset
      (fun r hr ↦ by rw [mem_Icc] at hr ⊢; omega)
      (fun r _ hr' ↦ by
        rw [mem_Icc] at hr'
        by_cases hr0 : r = 0
        · rw [hr0, posSum_zero b hb, mul_zero]
        · rw [posSum_eq_zero_of_lt r b (by omega) φ, mul_zero])).symm

theorem lem_partition_count_piantidiag_support (k b : ℕ) (hk : 1 ≤ k) (hb : 1 ≤ b)
    (φ : ℕ → ℝ) (hφ0 : φ 0 = 1) :
    (∑ c_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b), ∏ i : Fin k, φ (c_vec i)) =
    ∑ r ∈ Finset.Icc 1 b, k.choose r * (∑ c_vec ∈ ((Finset.univ : Finset (Fin r)).piAntidiag b),
        if (∀ i, 0 < c_vec i) then ∏ i : Fin r, φ (c_vec i) else 0) := by
  let _ := hk
  rw [lhs_partition_by_support k b φ,
    Finset.sum_congr rfl (fun S _ ↦ stratum_eq_posSum k b φ hφ0 S),
    sum_powerset_by_card k (fun r ↦ posSum r b φ),
    sum_range_eq_sum_Icc k b hb φ]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← sum_if_pos_eq_posSum r b φ]

theorem lem_multinomial_Pj {R : Type*} [CommSemiring R] (k : ℕ) (t : Fin k → R) (j b : ℕ) :
    (∑ i, (t i) ^ j) ^ b = ∑ b_vec ∈ ((Finset.univ : Finset (Fin k)).piAntidiag b),
        (b ! / (∏ i, (b_vec i)!) : ℕ) *
        ∏ i, (t i) ^ (j * b_vec i) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_congr rfl fun b_vec hb_vec ↦ ?_
  rw [show Nat.multinomial Finset.univ b_vec = b ! / ∏ i, (b_vec i)! from
    (Finset.mem_piAntidiag.mp hb_vec).1 ▸ rfl]
  exact congrArg _ <| Finset.prod_congr rfl fun i _ ↦ (pow_mul _ _ _).symm

end PrimeGaps
