import Conjectures.EmberEdisonNumberTheory.FrontierDs4AnalyticMean.Goldbach.DoubleSieve4MeanCertAuxCutBox

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4MeanCert (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DoubleSieve4MeanCert

open Set MeasureTheory Filter
open scoped Interval Topology

noncomputable section

theorem boxes_bounds {k lo smin smax : ℕ} {b : List ℕ} (hb : b ∈ dsBoxesBetween k lo smin smax) :
    b.length = k ∧ (∀ v ∈ b, lo ≤ v) ∧ b.sum ≤ smax := by
  induction k generalizing lo smin smax b with
  | zero =>
    have h : b = [] := by
      simp only [dsBoxesBetween] at hb
      split_ifs at hb
      · simpa only [List.mem_singleton] using hb
      · simp at hb
    subst b
    simp
  | succ k ih =>
    rw [dsBoxesBetween, List.mem_flatMap] at hb
    obtain ⟨v, hv, hb⟩ := hb
    rw [List.mem_range'_1] at hv
    obtain ⟨tail, htail, rfl⟩ := List.mem_map.mp hb
    have hv' : v ≤ smax := by
      have hb' := Nat.div_le_self smax (k+1)
      omega
    obtain ⟨hLen, hLow, hBudget⟩ := ih htail
    refine ⟨by simp [hLen], ?_, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hv.1
      · exact hv.1.trans (hLow w hw)
    · simp only [List.sum_cons]
      omega

theorem mark_box_bounds {b : List ℕ} (hb : b ∈ ds4MarkBoxes) :
    1 ≤ b.length ∧ b.length ≤ 4 ∧ (∀ v ∈ b, 83 ≤ v) ∧ b.sum ≤ 361 := by
  obtain ⟨k, hk, hb⟩ := List.mem_flatMap.mp hb
  obtain ⟨hLen, hLow, hBudget⟩ := boxes_bounds hb
  have hk' : 1 ≤ k ∧ k ≤ 4 := by simp at hk; omega
  exact ⟨hLen.symm ▸ hk'.1, hLen.symm ▸ hk'.2, hLow, hBudget⟩

def cT (y : ℝ) : ℝ := if 279/641 ≤ y then fT y else 0

theorem cT_LOK (h : ds_delay) : LOK cT := (fT_LOK h).ind _

theorem clip_eq_cT {y : ℝ} (hy : y ≤ 1) : ds4Clip y = cT y := by
  simp only [ds4Clip, cT]
  split_ifs with h1
  · rw [fT_eq ⟨(by norm_num [residualLo] : residualLo ≤ 279/641).trans h1, hy⟩]
  · rfl

theorem unest_zero_below {Λ : ℝ → ℝ} {c : ℝ} (hΛ : ∀ y < c, Λ y = 0) :
    ∀ (qs : List (ℝ → ℝ)) (r : ℝ), r < c → unest Λ qs r = 0
  | [], r, hr => hΛ r hr
  | q :: qs, r, hr => by
    rw [unest_cons]
    have : ∀ v ∈ uIcc (0:ℝ) 1, q v * unest Λ qs (r - v) = 0 := by
      intro v hv
      rw [uIcc_of_le zero_le_one] at hv
      rw [unest_zero_below hΛ qs (r - v) (by linarith [hv.1]), mul_zero]
    rw [intervalIntegral.integral_congr this]
    simp

theorem unest_zero_at {Λ : ℝ → ℝ} {c : ℝ} (hΛ : ∀ y < c, Λ y = 0) (q : ℝ → ℝ) (qs : List (ℝ → ℝ))
    {r : ℝ} (hr : r ≤ c) : unest Λ (q :: qs) r = 0 := by
  rw [unest_cons]
  have : (∫ v in (0:ℝ)..1, q v * unest Λ qs (r - v)) = ∫ v in (0:ℝ)..1, (0:ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun v hv => ?_)
    rw [uIoc_of_le zero_le_one] at hv
    rw [unest_zero_below hΛ qs (r - v) (by linarith [hv.1]), mul_zero]
  rw [this]
  simp

theorem subCells_length {b js : List ℕ} (h : js.length = b.length) : (subCells b js).length = b.length := by
  simp [subCells, List.length_zipWith, h]

theorem subCells_sum : ∀ {b js : List ℕ}, js.length = b.length → (subCells b js).sum = 4 * b.sum + js.sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: b, j :: js, h => by
    simp only [subCells, List.zipWith_cons_cons, List.sum_cons] at h ⊢
    have := subCells_sum (b := b) (js := js) (by simpa using h)
    simp only [subCells] at this
    rw [this]
    ring

theorem ds4Sub_zero (f : ℕ → ℕ) {b js : List ℕ} (h : 1448 ≤ (subCells b js).sum) :
    ds4Sub f b js = (0, 0) := by
  simp only [ds4Sub, subCells] at h ⊢
  have hU : ds4U = 362 := rfl
  have hc : 4 * ds4U - (List.zipWith (fun c j => 4 * c + j) b js).sum = 0 := by rw [hU]; omega
  rw [if_pos hc]

theorem ds4Sub_uncut (f : ℕ → ℕ) {b js : List ℕ} (hk : 1 ≤ b.length)
    (h : (subCells b js).sum + b.length ≤ 1448) :
    ds4Sub f b js = ds4Uncut f 2564 (subCells b js) := by
  simp only [ds4Sub, subCells] at h ⊢
  have hU : ds4U = 362 := rfl
  have hc0 : ¬ (4 * ds4U - (List.zipWith (fun c j => 4 * c + j) b js).sum = 0) := by rw [hU]; omega
  have hc1 : b.length ≤ 4 * ds4U - (List.zipWith (fun c j => 4 * c + j) b js).sum := by rw [hU]; omega
  rw [if_neg hc0, if_pos hc1]

theorem ds4Sub_cut (f : ℕ → ℕ) {b js : List ℕ} (h1 : (subCells b js).sum < 1448)
    (h2 : 1448 < (subCells b js).sum + b.length) :
    ds4Sub f b js = ds4Cut f 2564 (subCells b js) (1448 - (subCells b js).sum) := by
  simp only [ds4Sub, subCells] at h1 h2 ⊢
  have hU : ds4U = 362 := rfl
  have hc0 : ¬ (4 * ds4U - (List.zipWith (fun c j => 4 * c + j) b js).sum = 0) := by rw [hU]; omega
  have hc1 : ¬ (b.length ≤ 4 * ds4U - (List.zipWith (fun c j => 4 * c + j) b js).sum) := by
    rw [hU]; omega
  rw [if_neg hc0, if_neg hc1]
  rfl

theorem sub_bounds (h : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) {b js : List ℕ}
    (hk : 1 ≤ b.length) (hk4 : b.length ≤ 4) (hb : ∀ v ∈ b, 83 ≤ v) (hjs : js ∈ ds4Offsets b.length) :
    (((ds4Sub f b js).1 : ℚ) : ℝ) ≤
      unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) ∧
    unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) ≤
      (((ds4Sub f b js).2 : ℚ) : ℝ) := by
  have hlen := ds4Offsets_length _ js hjs
  have hmsl : (subCells b js).length = b.length := subCells_length hlen
  have hms176 : ∀ x ∈ subCells b js, 332 ≤ x := fun x hx => by
    have := subCells_ge hb x hx; omega
  have hR1 : ∀ y ∈ Icc ((2564:ℝ) - (subCells b js).sum - ((subCells b js).map cellW).length)
      (2564 - (subCells b js).sum), y / 2564 ≤ 1 := by
    intro y hy
    have : (0:ℝ) ≤ (subCells b js).sum := Nat.cast_nonneg _
    rw [div_le_one (by norm_num)]
    linarith [hy.2]
  by_cases h0 : 1448 ≤ (subCells b js).sum
  ·
    rw [ds4Sub_zero f h0]
    obtain ⟨a, ms', hms'⟩ : ∃ a ms', (subCells b js).map cellW = a :: ms' := by
      cases hc : subCells b js with
      | nil => rw [hc] at hmsl; simp at hmsl; omega
      | cons x xs => exact ⟨_, _, rfl⟩
    have hz : unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) = 0 := by
      rw [hms']
      refine unest_zero_at (c := 1116) (fun y hy => ?_) a ms' ?_
      · have : ¬ (279/641 : ℝ) ≤ y / 2564 := by rw [le_div_iff₀ (by norm_num)]; linarith
        simp [cT, this]
      · have : (1448:ℝ) ≤ (subCells b js).sum := by exact_mod_cast h0
        linarith
    rw [hz]
    simp
  by_cases hkm : (subCells b js).sum + b.length ≤ 1448
  ·
    rw [ds4Sub_uncut f hk hkm]
    have hun : 641 * ((subCells b js).sum + (subCells b js).length) ≤ 362 * 2564 := by omega
    have hcongr : unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) =
        unest (fun y => fT (y / ((2564:ℕ):ℝ))) ((subCells b js).map cellW)
          (((2564:ℕ):ℝ) - (subCells b js).sum) := by
      simp only [Nat.cast_ofNat]
      refine unest_congr _ _ fun y hy => ?_
      have h1 : (279/641 : ℝ) ≤ y / 2564 := by
        rw [le_div_iff₀ (by norm_num)]
        have : ((subCells b js).sum : ℝ) + (subCells b js).length ≤ 1448 := by
          exact_mod_cast (by omega : (subCells b js).sum + (subCells b js).length ≤ 1448)
        rw [List.length_map] at hy
        linarith [hy.1]
      simp [cT, h1]
    rw [hcongr]
    exact uncut_bounds h hf (Or.inr rfl) (hmsl ▸ hk) (fun x hx => le_trans (by norm_num) (hms176 x hx)) hun
  ·
    rw [ds4Sub_cut f (by omega) (by omega)]
    have hcongr : unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) =
        unest (fun y => ds4Clip (y / ((2564:ℕ):ℝ))) ((subCells b js).map cellW)
          (((2564:ℕ):ℝ) - (subCells b js).sum) := by
      simp only [Nat.cast_ofNat]
      exact unest_congr _ _ fun y hy => (clip_eq_cT (hR1 y hy)).symm
    rw [hcongr]
    exact cut_bounds h hf rfl (by omega) hms176 (by omega) (by omega) (by omega)

theorem foldr_pair_fst {α : Type*} (L : List α) (g : α → ℚ × ℚ) :
    ((L.map g).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)).1 = (L.map fun x => (g x).1).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih]

theorem foldr_pair_snd {α : Type*} (L : List α) (g : α → ℚ × ℚ) :
    ((L.map g).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)).2 = (L.map fun x => (g x).2).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons, ih]

theorem cast_sum_list {α : Type*} (L : List α) (g : α → ℚ) :
    (((L.map g).sum : ℚ) : ℝ) = (L.map fun x => ((g x : ℚ) : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Rat.cast_add, ih]

theorem sum_map_le {α : Type*} {L : List α} {u v : α → ℝ} (h : ∀ x ∈ L, u x ≤ v x) :
    (L.map u).sum ≤ (L.map v).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem box_bounds (h : ds_delay) {f : ℕ → ℕ} (hf : ds4GridOK f) {b : List ℕ} (hb : b ∈ ds4MarkBoxes) :
    (((ds4BoxBounds f b).1 : ℚ) : ℝ) ≤ ds4IntBox ds4Clip b 1 ∧
      ds4IntBox ds4Clip b 1 ≤ (((ds4BoxBounds f b).2 : ℚ) : ℝ) := by
  obtain ⟨hk1, hk4, hb44, hsum⟩ := mark_box_bounds hb
  have hb1 : ∀ c ∈ b, 1 ≤ c := fun c hc => le_trans (by norm_num) (hb44 c hc)
  have hI : ds4IntBox ds4Clip b 1 = unest (fun y => cT (y / 641)) (b.map cellW) (641 - b.sum) := by
    rw [intBox_eq_unest, mul_one]
    refine unest_congr _ _ fun y hy => clip_eq_cT ?_
    have : (0:ℝ) ≤ b.sum := Nat.cast_nonneg _
    rw [div_le_one (by norm_num)]
    linarith [hy.2]
  rw [hI]
  by_cases hun : b.sum + b.length ≤ ds4U
  ·
    have hU : ds4U = 362 := rfl
    rw [hU] at hun
    have hBB : ds4BoxBounds f b = ds4Uncut f 641 b := by
      simp only [ds4BoxBounds, hU]; rw [if_pos hun]
    rw [hBB]
    have hcongr : unest (fun y => cT (y / 641)) (b.map cellW) (641 - b.sum) =
        unest (fun y => fT (y / ((641:ℕ):ℝ))) (b.map cellW) (((641:ℕ):ℝ) - b.sum) := by
      simp only [Nat.cast_ofNat]
      refine unest_congr _ _ fun y hy => ?_
      have h1 : (279/641 : ℝ) ≤ y / 641 := by
        rw [le_div_iff₀ (by norm_num)]
        have : (b.sum : ℝ) + b.length ≤ 362 := by exact_mod_cast hun
        rw [List.length_map] at hy
        linarith [hy.1]
      simp [cT, h1]
    rw [hcongr]
    exact uncut_bounds h hf (Or.inl rfl) hk1 hb44 (by omega)
  ·
    have hBB : ds4BoxBounds f b = ((ds4Offsets b.length).map (ds4Sub f b)).foldr
        (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0) := by
      simp only [ds4BoxBounds]; rw [if_neg hun]
    rw [hBB, foldr_pair_fst, foldr_pair_snd, cast_sum_list, cast_sum_list,
      unest_split ((cT_LOK h).comp_div (by norm_num)) b hb1]
    have hterm : ∀ js ∈ ds4Offsets b.length,
        unest (fun y => cT (y / 4 / 641)) ((subCells b js).map cellW) (4 * (641 - (b.sum:ℝ)) - js.sum) =
        unest (fun y => cT (y / 2564)) ((subCells b js).map cellW) (2564 - (subCells b js).sum) := by
      intro js hjs
      have hlen := ds4Offsets_length _ js hjs
      have hs := subCells_sum hlen
      have hs' : ((subCells b js).sum : ℝ) = 4 * b.sum + js.sum := by exact_mod_cast hs
      rw [hs', show 4 * (641 - (b.sum:ℝ)) - js.sum = 2564 - (4 * b.sum + js.sum) by ring]
      refine unest_congr _ _ fun y _ => ?_
      rw [div_div]
      norm_num
    constructor
    · refine sum_map_le fun js hjs => ?_
      rw [hterm js hjs]
      exact (sub_bounds h hf hk1 hk4 hb44 hjs).1
    · refine sum_map_le fun js hjs => ?_
      rw [hterm js hjs]
      exact (sub_bounds h hf hk1 hk4 hb44 hjs).2

theorem box_term (h : ds_delay) (τ : DSTable) {f : ℕ → ℕ} (hf : ds4GridOK f) {b : List ℕ}
    (hb : b ∈ ds4MarkBoxes) :
    ((ds4BoxTerm τ f b : ℚ) : ℝ) ≤ ds4BoxCoeff τ b * ds4IntBox ds4Clip b 1 := by
  obtain ⟨hlo, hhi⟩ := box_bounds h hf hb
  have hc : ds4BoxCoeff τ b = (((ds4Num τ b : ℚ) / (100000000 * dsSym b) : ℚ) : ℝ) := by
    simp only [ds4BoxCoeff]
    push_cast
    rfl
  simp only [ds4BoxTerm]
  rw [hc]
  split_ifs with h0
  · rw [Rat.cast_mul]
    exact mul_le_mul_of_nonneg_left hlo (by exact_mod_cast h0)
  · rw [Rat.cast_mul]
    exact mul_le_mul_of_nonpos_left hhi (by exact_mod_cast (le_of_lt (not_le.1 h0)))

end

end Goldbach.DoubleSieve4MeanCert

namespace Goldbach

theorem ds4_mean_lower_of : ds4_mean_lower := by
  intro hDelay τ f _hτ hf
  unfold ds4MeanLB ds4Lin
  rw [DoubleSieve4MeanCert.cast_sum_list]
  exact DoubleSieve4MeanCert.sum_map_le fun b hb => DoubleSieve4MeanCert.box_term hDelay τ hf hb

end Goldbach
