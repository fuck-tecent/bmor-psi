import Conjectures.EmberEdisonNumberTheory.FrontierDs4ModelGap.Goldbach.DoubleSieve4GapAuxModel

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/tree/v0.2.0
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Topology

noncomputable section

namespace DoubleSieve4Gap

lemma sum_Ioc_sub_const (w : ℕ → ℝ) (c : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ioc a b, (w k - c) = ∑ k ∈ Ioc a b, w k - ((b : ℝ) - a) * c := by
  rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hab]

lemma uniform_partial (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (a : ℕ → ℕ) (N : ℕ) (MT η₁ ℓ : ℝ)
    (hMT : 0 ≤ MT) (hη₁ : 0 ≤ η₁) (hℓ : 0 ≤ ℓ)
    (hmono : ∀ i < N, a i ≤ a (i + 1))
    (hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1)
    (hblock : ∀ i < N, |∑ k ∈ Ioc (a i) (a (i + 1)), w k - MT * ℓ| ≤ η₁ * ℓ) :
    ∀ y, a 0 ≤ y → y ≤ a N → |∑ k ∈ Ioc (a 0) y, (w k - MT)| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
  let G (y : ℕ) : ℝ := ∑ k ∈ Ioc (a 0) y, (w k - MT)
  have hbase : ∀ m ≤ N, a 0 ≤ a m := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih => intro hm; exact (ih (by omega)).trans (hmono m (by omega))

  have hends : ∀ m ≤ N, |G (a m)| ≤ m * (η₁ * ℓ + MT) := by
    intro m
    induction m with
    | zero =>
        intro _
        simp [G, Finset.Ioc_eq_empty_of_le (le_refl (a 0))]
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      have hsplit : G (a (m + 1)) = G (a m) + ∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT) := by
        simp only [G]
        rw [← sum_Ioc_consecutive _ (hbase m hm'.le) (hmono m hm')]
      have hblk : |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| ≤ η₁ * ℓ + MT := by
        rw [sum_Ioc_sub_const w MT (hmono m hm')]
        have h1 := hblock m hm'
        have h2 := hlen m hm'
        have h3 : |(((a (m + 1) : ℝ) - a m) - ℓ) * MT| ≤ MT := by
          rw [abs_mul, abs_of_nonneg hMT]
          exact (mul_le_mul_of_nonneg_right h2 hMT).trans_eq (one_mul _)
        calc
          _ = |(∑ k ∈ Ioc (a m) (a (m + 1)), w k - MT * ℓ) -
                (((a (m + 1) : ℝ) - a m) - ℓ) * MT| := by ring_nf
          _ ≤ _ := (abs_sub _ _).trans (add_le_add h1 h3)
      rw [hsplit]
      push_cast
      calc
        _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) (a (m + 1)), (w k - MT)| := abs_add_le _ _
        _ ≤ m * (η₁ * ℓ + MT) + (η₁ * ℓ + MT) := add_le_add (ih (by omega)) hblk
        _ = _ := by ring
  have hB0 : 0 ≤ (N : ℝ) * (η₁ * ℓ + MT) := by positivity
  intro y hy0 hyN

  have key : ∀ m ≤ N, ∀ y, a 0 ≤ y → y ≤ a m → |G y| ≤
      N * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) := by
    intro m
    induction m with
    | zero =>
      intro _ y h1 h2
      have : y = a 0 := le_antisymm h2 h1
      subst this
      simp only [G, Ioc_self, sum_empty, abs_zero]
      positivity
    | succ m ih =>
      intro hm y h1 h2
      by_cases hy : y ≤ a m
      · exact ih (by omega) y h1 hy
      · have hm' : m < N := by omega
        have hy' : a m ≤ y := by omega
        have hsplit : G y = G (a m) + ∑ k ∈ Ioc (a m) y, (w k - MT) := by
          simp only [G]
          rw [← sum_Ioc_consecutive _ (hbase m hm'.le) hy']
        have hS0 : 0 ≤ ∑ k ∈ Ioc (a m) y, w k := sum_nonneg fun k _ => hw k
        have hS1 : ∑ k ∈ Ioc (a m) y, w k ≤ ∑ k ∈ Ioc (a m) (a (m + 1)), w k :=
          sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc le_rfl h2) (fun k _ _ => hw k)
        have hblk := abs_le.mp (hblock m hm')
        have hlen' := abs_le.mp (hlen m hm')
        have hyc : ((y : ℝ) - a m) ≤ ((a (m + 1) : ℝ) - a m) := by
          have : (y : ℝ) ≤ a (m + 1) := by exact_mod_cast h2
          linarith
        have hyc0 : 0 ≤ ((y : ℝ) - a m) := by
          have : (a m : ℝ) ≤ y := by exact_mod_cast hy'
          linarith
        have hloc : |∑ k ∈ Ioc (a m) y, (w k - MT)| ≤ (MT + η₁) * ℓ + MT * (ℓ + 1) := by
          rw [sum_Ioc_sub_const w MT hy', abs_le]
          constructor
          · have hyc2 : (y : ℝ) - a m ≤ ℓ + 1 := by linarith [hlen'.2]
            nlinarith [mul_le_mul_of_nonneg_left hyc2 hMT]
          · nlinarith [mul_nonneg hyc0 hMT]
        have hGm := hends m hm'.le
        have hGm' : |G (a m)| ≤ N * (η₁ * ℓ + MT) :=
          hGm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm'.le) (by positivity))
        rw [hsplit]
        calc
          _ ≤ |G (a m)| + |∑ k ∈ Ioc (a m) y, (w k - MT)| := abs_add_le _ _
          _ ≤ _ := by linarith
  exact key N le_rfl y hy0 hyN

lemma floor_half (X : ℕ) : ⌊(1 / 2 : ℝ) * (X : ℝ)⌋₊ = X / 2 := by
  rw [show (1 / 2 : ℝ) * (X : ℝ) = (X : ℝ) / ((2 : ℕ) : ℝ) by push_cast; ring,
    Nat.floor_div_eq_div]

lemma floor_diff (u v : ℝ) (hv : 0 ≤ v) (huv : v ≤ u) :
    |(((⌊u⌋₊ : ℕ) : ℝ) - ((⌊v⌋₊ : ℕ) : ℝ)) - (u - v)| ≤ 1 := by
  have h1 := Nat.floor_le (hv.trans huv)
  have h2 := Nat.lt_floor_add_one u
  have h3 := Nat.floor_le hv
  have h4 := Nat.lt_floor_add_one v
  rw [abs_le]
  constructor <;> linarith

lemma ceil_le_of_le {t : ℝ} {X : ℕ} (h : ⌈t⌉₊ ≤ X) : t ≤ (X : ℝ) :=
  le_trans (Nat.le_ceil t) (Nat.cast_le.mpr h)

lemma le_ceil_succ_mul {a b m : ℝ} (hb : 0 < b) (hm : 0 < m) :
    a ≤ ((⌈m * a / b⌉₊ + 1 : ℕ) : ℝ) * b / m := by
  have h1 : m * a ≤ (⌈m * a / b⌉₊ : ℝ) * b := (div_le_iff₀ hb).mp (Nat.le_ceil (m * a / b))
  have h2 : m * a ≤ ((⌈m * a / b⌉₊ + 1 : ℕ) : ℝ) * b :=
    h1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hb.le)
  exact (le_div_iff₀ hm).mpr (by rw [mul_comm a m]; exact h2)

lemma grid_step (N : ℕ) (i : ℕ) :
    (1 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ) / (2 * N) - (1 / 2 + (i : ℝ) / (2 * N)) = 1 / (2 * N) := by
  rw [add_sub_add_left_eq_sub, ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

lemma grid_step_lt {N : ℕ} (hN : 0 < N) (i : ℕ) :
    (1 / 2 : ℝ) + (i : ℝ) / (2 * N) < 1 / 2 + ((i + 1 : ℕ) : ℝ) / (2 * N) := by
  rw [← sub_pos, grid_step N i]
  exact one_div_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hN))

lemma grid_ge_half (N : ℕ) (i : ℕ) : (1 / 2 : ℝ) ≤ 1 / 2 + (i : ℝ) / (2 * N) :=
  le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg i)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg N)))

lemma grid_le_one {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i + 1 ≤ N) :
    (1 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 := by
  have hN' : (0 : ℝ) < 2 * N := mul_pos (by norm_num : (0 : ℝ) < 2) (Nat.cast_pos.mpr hN)
  have hi' : ((i + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
  have hdiv : ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 := by
    rw [div_le_iff₀ hN']
    linarith only [hi']
  calc (1 / 2 : ℝ) + ((i + 1 : ℕ) : ℝ) / (2 * N) ≤ 1 / 2 + 1 / 2 := add_le_add_right hdiv (1 / 2)
    _ = 1 := by norm_num

lemma grid_nonneg {N : ℕ} {t : ℝ} (ht : 0 ≤ t) (i : ℕ) :
    0 ≤ ((1 / 2 : ℝ) + (i : ℝ) / (2 * N)) * t :=
  mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) (grid_ge_half N i)) ht

lemma grid_start (N X : ℕ) :
    ⌊((1 / 2 : ℝ) + ((0 : ℕ) : ℝ) / (2 * N)) * (X : ℝ)⌋₊ = X / 2 := by
  simp only [Nat.cast_zero, zero_div, add_zero]
  exact floor_half X

lemma grid_end {N : ℕ} (hN : 0 < N) (X : ℕ) :
    ⌊((1 / 2 : ℝ) + (N : ℝ) / (2 * N)) * (X : ℝ)⌋₊ = X := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h : (N : ℝ) / (2 * N) = 1 / 2 := by
    rw [mul_comm (2 : ℝ) (N : ℝ), ← div_div, div_self hN']
  have h2 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  rw [h, h2, one_mul, Nat.floor_natCast]

lemma grid_step_mono {b : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (hstep : ∀ i, b (i + 1) - b i = d) (i : ℕ) : ⌊b i⌋₊ ≤ ⌊b (i + 1)⌋₊ :=
  Nat.floor_le_floor (sub_nonneg.mp (by rw [hstep i]; exact hd))

lemma grid_step_len {b : ℕ → ℝ} {d : ℝ} (hd : 0 ≤ d) (hb : ∀ i, 0 ≤ b i)
    (hstep : ∀ i, b (i + 1) - b i = d) (i : ℕ) :
    |((⌊b (i + 1)⌋₊ : ℕ) : ℝ) - ((⌊b i⌋₊ : ℕ) : ℝ) - d| ≤ 1 := by
  have huv : b i ≤ b (i + 1) := sub_nonneg.mp (by rw [hstep i]; exact hd)
  rw [← hstep i]
  exact floor_diff (b (i + 1)) (b i) (hb i) huv

lemma grid_len_mul {N : ℕ} (hN : 0 < N) (t : ℝ) :
    (N : ℝ) * (t / (2 * N)) = t / 2 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [mul_div_assoc', mul_comm (N : ℝ) t, mul_div_mul_right t 2 hN']

lemma grid_len_le {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    t / (2 * N) ≤ t / 2 := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have h2 : (2 : ℝ) ≤ 2 * (N : ℝ) := by linarith only [h1]
  exact div_le_div_of_nonneg_left ht (by norm_num : (0 : ℝ) < 2) h2

lemma div_two_mul_cancel {a c t : ℝ} (hc : c ≠ 0) : a / (2 * c) * t * (2 * c) = a * t := by
  rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hc)]

lemma mass_split (S M ℓ : ℝ) (hℓ : ℓ ≠ 0) : S - M * ℓ = (S / ℓ - M) * ℓ := by
  rw [sub_mul, div_mul_cancel₀ S hℓ]

lemma abs_le_of_nonneg_bounds {y C : ℝ} (hy : 0 ≤ y) (hC : 0 ≤ C) (h : y ≤ C) : |y| ≤ C :=
  abs_le.mpr ⟨(neg_nonpos.mpr hC).trans hy, h⟩

lemma error_budget {N : ℕ} {MT η' ℓ t : ℝ} (hN : 0 < N) (hη' : 0 < η') (ht : 0 ≤ t)
    (hℓ : ℓ = t / (2 * N)) (hMTN : MT ≤ (N : ℝ) * η' / 4)
    (hXg : 2 * ((N : ℝ) + 1) * MT / η' ≤ t) :
    (N : ℝ) * ((η' / 4) * ℓ + MT) + (MT + η' / 4) * ℓ + MT * (ℓ + 1) ≤ η' * t := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : ((N : ℝ) + 1) * MT ≤ η' * t / 2 := by
    have h' : 2 * (((N : ℝ) + 1) * MT) ≤ η' * t := by
      rw [← mul_assoc]
      simpa only [mul_comm t η'] using (div_le_iff₀ hη').mp hXg
    linarith only [h']
  have h2 : MT / (N : ℝ) ≤ η' / 4 := by
    rw [div_le_iff₀ hNpos, div_mul_eq_mul_div, mul_comm η' (N : ℝ)]
    exact hMTN
  have hNℓ : (N : ℝ) * ℓ = t / 2 := by rw [hℓ]; exact grid_len_mul hN t
  have hℓle : ℓ ≤ t / 2 := by rw [hℓ]; exact grid_len_le hN ht
  have h3 : MT * ℓ = (MT / (N : ℝ)) * ((N : ℝ) * ℓ) := by
    rw [← mul_assoc, div_mul_cancel₀ MT hNpos.ne']
  have h4' : MT / (N : ℝ) * (t / 2) ≤ η' / 4 * (t / 2) :=
    mul_le_mul_of_nonneg_right h2 (div_nonneg ht (by norm_num : (0 : ℝ) ≤ 2))
  have h4 : MT * ℓ ≤ η' * t / 8 := by
    rw [h3, hNℓ]
    exact h4'.trans_eq (by ring)
  have e1 : (N : ℝ) * ((η' / 4) * ℓ) = η' * t / 8 := by
    calc (N : ℝ) * ((η' / 4) * ℓ) = (η' / 4) * ((N : ℝ) * ℓ) := by ring
      _ = (η' / 4) * (t / 2) := by rw [hNℓ]
      _ = η' * t / 8 := by ring
  have e2 : (N : ℝ) * MT + MT ≤ η' * t / 2 := by
    have h : (N : ℝ) * MT + MT = ((N : ℝ) + 1) * MT := by ring
    rw [h]
    exact h1
  have e3' : (η' / 4) * ℓ ≤ (η' / 4) * (t / 2) :=
    mul_le_mul_of_nonneg_left hℓle (div_nonneg hη'.le (by norm_num : (0 : ℝ) ≤ 4))
  have e3 : (MT + η' / 4) * ℓ ≤ η' * t / 4 := by
    calc (MT + η' / 4) * ℓ = MT * ℓ + (η' / 4) * ℓ := by ring
      _ ≤ η' * t / 8 + (η' / 4) * (t / 2) := add_le_add h4 e3'
      _ = η' * t / 4 := by ring
  calc (N : ℝ) * ((η' / 4) * ℓ + MT) + (MT + η' / 4) * ℓ + MT * (ℓ + 1)
      = (N : ℝ) * ((η' / 4) * ℓ) + ((N : ℝ) * MT + MT) + (MT + η' / 4) * ℓ + MT * ℓ := by ring
    _ ≤ η' * t / 8 + η' * t / 2 + η' * t / 4 + η' * t / 8 := by
        exact add_le_add (add_le_add (add_le_add e1.le e2) e3) h4
    _ = η' * t := by ring

section



set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private lemma grid_sync_tail {u : ℕ → ℕ → ℝ} {L : ℝ} {N : ℕ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ i : Fin N, Tendsto (fun X : ℕ => u X (i : ℕ)) atTop (𝓝 L)) :
    ∀ᶠ X : ℕ in atTop, ∀ i < N, |u X i - L| < ε := by
  have h' : ∀ᶠ X : ℕ in atTop, ∀ i : Fin N, |u X (i : ℕ) - L| < ε := by
    rw [eventually_all]
    intro i
    exact (Metric.tendsto_nhds.mp (h i) ε hε).mono fun X hX => by
      simpa only [Real.dist_eq] using hX
  refine h'.mono fun _ hX i hi => ?_
  exact hX ⟨i, hi⟩


set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
private lemma marked_mean_grid (τ : DSTable) (plus : Bool) (β γ : ℝ)
    (hMM : ∀ b g : ℝ, (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ b → b < g →
      g ≤ (if plus then (1 : ℝ) else 1 / 2) →
      Tendsto (fun X : ℕ => dsMassIv (ds4W τ plus) X ⌊b * x X⌋₊ ⌊g * x X⌋₊ /
        ((g - b) * x X)) atTop (𝓝 (ds4Limit τ)))
    (hlo : (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β) (hlt : β < γ)
    (hhi : γ ≤ (if plus then (1 : ℝ) else 1 / 2)) :
    Tendsto (fun X : ℕ =>
      dsMassIv (ds4W τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (ds4Limit τ)) :=
  hMM β γ hlo hlt hhi

set_option maxRecDepth 10000 in
private lemma grid_block_error {w : ℕ → ℕ → ℝ} {β : ℕ → ℝ} {N : ℕ} {M ε : ℝ}
    (h : ∀ᶠ X : ℕ in atTop, ∀ i < N,
      |dsMassIv w X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ /
        ((β (i + 1) - β i) * x X) - M| < ε) :
    ∃ Xb : ℕ, ∀ X ≥ Xb, ∀ (ℓ : ℝ), 0 < ℓ →
      (∀ i : ℕ, (β (i + 1) - β i) * x X = ℓ) →
      ∀ i < N,
        |∑ k ∈ Ioc ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊, w X k - M * ℓ| ≤ ε * ℓ := by
  obtain ⟨Xb, hXb⟩ := eventually_atTop.1 h
  refine ⟨Xb, ?_⟩
  intro X hX ℓ hℓ hstep i hi
  have hb := hXb X hX i hi
  rw [hstep i] at hb
  simp only [dsMassIv] at hb
  rw [mass_split (S := ∑ k ∈ Ioc ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊, w X k) M ℓ hℓ.ne',
    abs_mul, abs_of_pos hℓ]
  exact mul_le_mul_of_nonneg_right hb.le hℓ.le

end

end DoubleSieve4Gap

open DoubleSieve4Gap

set_option maxRecDepth 120000 in
set_option maxHeartbeats 12000000 in
theorem ds4_profile_convolution_of (hMean : ds4_marked_mean) (hRho : ds4_rho_regular) :
    ds4_profile_convolution := by
  intro H τm τp hτm hτp hSigns η hη
  obtain ⟨C, hC, hRhoAt⟩ := hRho
  obtain ⟨Xρ, hXρ, hρ⟩ := hRhoAt τm hτm
  obtain ⟨Xs, _, hsign⟩ := hSigns
  set MT := ds4Limit τp with hMTdef

  have hMT : 0 ≤ MT := by
    have hT := hMean H τp hτp true (1 / 2) 1 (by simp) (by norm_num) (by simp)
    refine ge_of_tendsto hT (eventually_atTop.2 ⟨Xs, fun X hX => ?_⟩)
    apply div_nonneg _ (by unfold x; positivity)
    exact sum_nonneg fun k _ => (hsign X hX k).2.1
  set η' := η / (2 * C) with hη'def
  have hη' : 0 < η' := by positivity
  set η₁ := η' / 4 with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈4 * MT / η'⌉₊ + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hMTN : MT ≤ N * η' / 4 := by
    rw [hNdef]
    exact le_ceil_succ_mul (a := MT) (b := η') (m := 4) hη' (by norm_num : (0 : ℝ) < 4)
  let β : ℕ → ℝ := fun i => 1 / 2 + (i : ℝ) / (2 * N)
  let u : ℕ → ℕ → ℝ := fun X i =>
    dsMassIv (ds4W τp true) X ⌊β i * x X⌋₊ ⌊β (i + 1) * x X⌋₊ / ((β (i + 1) - β i) * x X)
  have hblocks : ∀ᶠ X : ℕ in atTop, ∀ i < N, |u X i - MT| < η₁ := by
    refine grid_sync_tail hη₁ ?_
    intro i
    have hi : (i : ℕ) + 1 ≤ N := i.isLt
    have hlo : (if true = true then (1 / 2 : ℝ) else 1 / 4) ≤ β i := by
      simp only [ite_true, β]
      exact grid_ge_half N i
    have hlt : β i < β ((i : ℕ) + 1) := by
      simp only [β]
      exact grid_step_lt hN0 i
    have hhi : β ((i : ℕ) + 1) ≤ (if true = true then (1 : ℝ) else 1 / 2) := by
      simp only [ite_true, β]
      exact grid_le_one hN0 hi
    have hMM := hMean H τp hτp true
    exact marked_mean_grid τp true (β i) (β ((i : ℕ) + 1)) hMM hlo hlt hhi
  obtain ⟨Xb, hXb⟩ := @grid_block_error (ds4W τp true) β N MT η₁ hblocks
  let Xg : ℕ := ⌈2 * ((N : ℝ) + 1) * MT / η'⌉₊
  refine ⟨max Xρ (max Xs (max Xb Xg)), hXρ.trans (le_max_left _ _), ?_⟩
  intro X hX n hn
  have hX₀ : 1 ≤ X := by omega
  have hx : 0 < x X := Nat.cast_pos.mpr (by omega)
  obtain ⟨⟨_, hn2X⟩, -, -, hnlo, _⟩ := target_mem hn
  obtain ⟨hρpt, hvar⟩ := hρ X (by omega)
  have hρabs : ∀ j, |ds4Rho τm X j| ≤ C := fun j =>
    abs_le_of_nonneg_bounds (hρpt j).1 hC.le (hρpt j).2.1
  have hsupp : ∀ k, k ∉ dsIv true X → ds4W τp true X k = 0 := fun k hk =>
    (hsign X (by omega) k).1 hk
  have hw : ∀ k, 0 ≤ ds4W τp true X k := fun k => (hsign X (by omega) k).2.1
  have hXb' : Xb ≤ X :=
    (le_max_left Xb Xg).trans
      ((le_max_right Xs (max Xb Xg)).trans ((le_max_right Xρ (max Xs (max Xb Xg))).trans hX))
  have hXg' : Xg ≤ X :=
    (le_max_right Xb Xg).trans
      ((le_max_right Xs (max Xb Xg)).trans ((le_max_right Xρ (max Xs (max Xb Xg))).trans hX))

  let a : ℕ → ℕ := fun i => ⌊β i * x X⌋₊
  let ℓ : ℝ := x X / (2 * N)
  have hℓ : 0 ≤ ℓ := div_nonneg hx.le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hNpos.le)
  have hℓpos : 0 < ℓ := div_pos hx (mul_pos (by norm_num : (0 : ℝ) < 2) hNpos)
  have hstepx : ∀ i : ℕ, (β (i + 1) - β i) * x X = ℓ := fun i => by
    simp only [β, ℓ]
    rw [grid_step N i, one_div_mul_eq_div]
  have hstep' : ∀ i : ℕ, β (i + 1) * x X - β i * x X = ℓ := fun i => by
    rw [← sub_mul, hstepx i]
  have ha0 : a 0 = X / 2 := by
    simp only [a, β]
    unfold x
    exact grid_start N X
  have haN : a N = X := by
    simp only [a, β]
    unfold x
    exact grid_end hN0 X
  have hmono : ∀ i < N, a i ≤ a (i + 1) :=
    fun i _ => grid_step_mono (b := fun j => β j * x X) (d := ℓ) hℓ hstep' i
  have hβnn : ∀ i : ℕ, 0 ≤ β i * x X := fun i => by
    simp only [β]
    exact grid_nonneg hx.le i
  have hlen : ∀ i < N, |((a (i + 1) : ℝ) - a i) - ℓ| ≤ 1 :=
    fun i _ => grid_step_len (b := fun j => β j * x X) (d := ℓ) hℓ hβnn hstep' i
  have hblock := hXb X hXb' ℓ hℓpos hstepx
  have hunif := uniform_partial (ds4W τp true X) hw a N MT η₁ ℓ hMT hη₁.le hℓ hmono hlen hblock

  have hXg : 2 * ((N : ℝ) + 1) * MT / η' ≤ x X := by
    unfold x
    exact ceil_le_of_le (t := 2 * ((N : ℝ) + 1) * MT / η') hXg'
  have hbound : (N : ℝ) * (η₁ * ℓ + MT) + (MT + η₁) * ℓ + MT * (ℓ + 1) ≤ η' * x X :=
    error_budget (N := N) (MT := MT) (η' := η') (ℓ := ℓ) (t := x X) hN0 hη' hx.le rfl hMTN hXg
  have hB : ∀ y, X / 2 ≤ y → y ≤ X →
      |∑ k ∈ Ioc (X / 2) y, (ds4W τp true X k - MT)| ≤ η' * x X := by
    intro y h1 h2
    have := hunif y (by rw [ha0]; exact h1) (by rw [haN]; exact h2)
    rw [ha0] at this
    exact this.trans hbound
  have habel := abel_profile_real (fun k => ds4W τp true X k - MT) (ds4Rho τm X) hnlo hn2X
    hB hρabs hvar
  have hJ := sum_plus_real hnlo hn2X hsupp (ds4Rho τm X)

  have hshift : ∑ k ∈ Ioc (X / 2) X, ds4Rho τm X (n - k) ≤ ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j := by
    have hinj : Set.InjOn (fun k => n - k) (Ioc (X / 2) X : Set ℕ) := by
      intro u hu v hv huv
      rw [Finset.mem_coe, mem_Ioc] at hu hv
      simp only at huv
      omega
    rw [← sum_image (f := ds4Rho τm X) hinj]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun j _ _ => (hρpt j).1)
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
    have := mem_Ioc.mp hk
    exact mem_Icc.mpr ⟨by omega, by unfold Y; omega⟩
  have hsplit : ∑ k ∈ Ioc (X / 2) X, ds4Rho τm X (n - k) * ds4W τp true X k =
      ∑ k ∈ Ioc (X / 2) X, (ds4W τp true X k - MT) * ds4Rho τm X (n - k) +
        MT * ∑ k ∈ Ioc (X / 2) X, ds4Rho τm X (n - k) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    ring
  have hηx : η' * x X * (2 * C) = η * x X := by
    simp only [η']
    exact div_two_mul_cancel hC.ne'
  rw [hJ, hsplit]
  have h1 := (abs_le.mp habel).2
  have h2 := mul_le_mul_of_nonneg_left hshift hMT
  refine (add_le_add h1 h2).trans_eq ?_
  rw [hηx, hMTdef]
  exact add_comm _ _

end
end Goldbach
