import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccSlice
import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccVolumeBasic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/SliceCover.lean.
The last cut has moved to one third.
-/

/-! Assign a labelled tuple to its first coordinates' grid cell, keeping the
last prime as a separate summation variable. -/

open Finset Filter
open scoped Classical
noncomputable section
namespace OC.Grid

variable {d n N : ℕ} {g : Fin (d+1) → ℕ} {a b : ℝ}

private def locate (n : ℕ) (x : Fin (d+1) → ℝ) (j : Fin d) : ℕ :=
  ⌊x j.castSucc * n⌋₊

private theorem locate_bounds {x : Fin (d+1) → ℝ} (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hx : ∀ j, x j ∈ band (g j))
    (hs : 1 - step n ≤ ∑ j, x j) (ht : ∑ j, x j ≤ 1 + step n) :
    locate n x ∈ active g n ∧
    (∀ j : Fin d, x j.castSucc ∈ Set.Ico (left n (locate n x) j) (right n (locate n x) j)) ∧
    remLo n (locate n x) ≤ x (Fin.last d) := by
  let i := locate n x
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hstep : ((d:ℝ)+2)*step n ≤ 0.01 := by
    have hn' : 100*((d:ℝ)+2) ≤ n := by exact_mod_cast hn
    rw [step, ← mul_div_assoc, div_le_iff₀ hn₀]
    linarith
  have hsmall : step n ≤ 0.01 := by
    have hnn : 0 ≤ step n := by unfold step; positivity
    have hd : 0 ≤ (d:ℝ) * step n := by positivity
    linarith
  have hx₀ (j) : 0.09 ≤ x j := (edge_bounds (hg j)).1.trans (hx j).1
  have hx₁ (j) : x j < 1 := (hx j).2.trans_le (edge_bounds (hg j)).2.2
  have hpos (j) : 0 ≤ x j*n := mul_nonneg (by linarith [hx₀ j]) hn₀.le
  have hi : i ∈ cells d n := by
    refine Fintype.mem_piFinset.mpr fun j => mem_range.mpr ?_
    apply (Nat.floor_lt (hpos j.castSucc)).mpr
    simpa using mul_lt_mul_of_pos_right (hx₁ j.castSucc) hn₀
  have hbox (j : Fin d) : x j.castSucc ∈ Set.Ico (left n i j) (right n i j) :=
    ⟨(div_le_iff₀ hn₀).mpr (Nat.floor_le (hpos j.castSucc)),
      (lt_div_iff₀ hn₀).mpr (Nat.lt_floor_add_one _)⟩
  have hr (j : Fin d) : right n i j = left n i j + step n := by
    rw [right, left, step, add_div]
  have hL : ∑ j, left n i j ≤ ∑ j : Fin d, x j.castSucc :=
    sum_le_sum fun j _ => (hbox j).1
  have hR : ∑ j : Fin d, x j.castSucc ≤ ∑ j, right n i j :=
    sum_le_sum fun j _ => (hbox j).2.le
  have hshift : ∑ j, right n i j ≤ (∑ j : Fin d, x j.castSucc) + d * step n := by
    simp only [hr, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add_left hL _
  rw [Fin.sum_univ_castSucc] at hs ht
  have hlo : remLo n i ≤ x (Fin.last d) := by
    unfold remLo lastExp
    linarith only [hs,hR]
  have hhi : x (Fin.last d) ≤ remHi n i := by
    unfold remHi lastExp
    linarith only [ht,hL]
  have hmin : 0.08 ≤ remLo n i := by
    unfold remLo lastExp
    linarith only [hshift,ht,hstep,hx₀ (Fin.last d)]
  refine ⟨mem_filter.mpr ⟨hi, ?_⟩,hbox,hlo⟩
  refine ⟨fun j => ?_, hmin, (hx _).1.trans hhi, hlo.trans (hx _).2.le⟩
  have h := hbox j
  exact ⟨by linarith only [hr j, h.2, hx₀ j.castSucc, hsmall],
    (hx _).1.trans h.2.le, h.1.trans (hx _).2.le⟩

private def coords (N : ℕ) (q : Fin (d+1) → ℕ) (j : Fin (d+1)) : ℝ :=
  Real.logb N (q j)

private theorem window_cell (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hN : (1:ℝ) < N) (hbig : 2 ≤ (N:ℝ)^step n)
    (hb : b ≤ 2) {q : Fin (d+1) → ℕ} (hq : q ∈ window g N a b n) :
    let i := locate n (coords N q)
    let u := fun j : Fin d => q j.castSucc
    i ∈ active g n ∧ u ∈ inside N n i ∧ q (Fin.last d) ∈ fibre N n i a b u := by
  obtain ⟨hp,hl,ha,hb'⟩ := mem_filter.mp hq
  have hq' (j) := mem_filter.mp (Fintype.mem_piFinset.mp hp j)
  have hpos (j) : 0 < (q j:ℝ) := by exact_mod_cast (hq' j).2.1.pos
  have hv : 0 < (val q:ℝ) := by
    unfold val
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun j _ => hpos j
  have hlog : Real.logb N (val q) = ∑ j, coords N q j := by
    rw [val, Nat.cast_prod]
    exact Real.logb_prod _ _ fun j _ => (hpos j).ne'
  have hleft := (Real.le_logb_iff_rpow_le hN hv).mpr hl
  have hright : Real.logb N (val q) ≤ 1 + step n := by
    rw [Real.logb_le_iff_le_rpow hN hv, Real.rpow_add (by positivity), Real.rpow_one, mul_comm]
    exact hb'.trans (mul_le_mul_of_nonneg_right (hb.trans hbig) (by positivity))
  rw [hlog] at hleft hright
  have hx (j) : coords N q j ∈ band (g j) :=
    ⟨(Real.le_logb_iff_rpow_le hN (hpos j)).mpr (hq' j).2.2.2.1,
      (Real.logb_lt_iff_lt_rpow hN (hpos j)).mpr (hq' j).2.2.2.2⟩
  obtain ⟨hi,hbox,hlo⟩ := locate_bounds hg hn hx hleft hright
  intro i u
  refine ⟨hi,Fintype.mem_piFinset.mpr fun j => ?_,?_⟩
  · obtain ⟨hr,hpr,hnd,_⟩ := hq' j.castSucc
    exact mem_filter.mpr ⟨hr,hpr,hnd,
      (Real.le_logb_iff_rpow_le hN (hpos _)).mp (hbox j).1,
      (Real.logb_lt_iff_lt_rpow hN (hpos _)).mp (hbox j).2⟩
  · have he : (val q:ℝ) = (val u:ℝ) * q (Fin.last d) := by
      rw [val, Fin.prod_univ_castSucc, Nat.cast_mul]
      rfl
    rw [he] at ha hb'
    obtain ⟨hr,hpr,_⟩ := hq' (Fin.last d)
    exact mem_filter.mpr ⟨hr,hpr,(Real.le_logb_iff_rpow_le hN (hpos _)).mp hlo,ha,hb'⟩

private theorem count_window (hg : ∀ i, g i ≤ 4)
    (hn : 100 * (d + 2) ≤ n) (hN : (1:ℝ) < N) (hbig : 2 ≤ (N:ℝ)^step n) (hb : b ≤ 2) :
    (window g N a b n).card ≤ ∑ i ∈ active g n, piece N n i a b := by
  let store : Finset (Σ _i : Fin d → ℕ, Σ _q : Fin d → ℕ, ℕ) :=
    (active g n).sigma fun i => (inside N n i).sigma (fibre N n i a b)
  let code : (Fin (d+1) → ℕ) → (Σ _i : Fin d → ℕ, Σ _q : Fin d → ℕ, ℕ) :=
    fun q => ⟨locate n (coords N q),fun j => q j.castSucc,q (Fin.last d)⟩
  have he : store.card = ∑ i ∈ active g n, piece N n i a b := by
    simp only [store,card_sigma,piece]
  rw [← he]
  apply card_le_card_of_injOn code
  · intro q hq
    obtain ⟨hi,hu,hf⟩ := window_cell hg hn hN hbig hb hq
    exact mem_sigma.mpr ⟨hi,mem_sigma.mpr ⟨hu,hf⟩⟩
  · intro q _ q' _ h
    have ht := congrArg (fun z => z.2.2) h
    have hs := congrArg (fun z => z.2.1) h
    funext j
    exact Fin.lastCases (motive := fun k => q k = q' k) ht (fun k => congrFun hs k) j

theorem window_cover (hg : ∀ i, g i ≤ 4) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ a b : ℝ, b ≤ 2 →
      (window g N a b n).card ≤ ∑ i ∈ active g n, piece N n i a b := by
  filter_upwards [eventually_ge_atTop (100 * (d + 2))] with n hn
  have hpos : 0 < step n := by
    have : 0 < n := by omega
    unfold step
    positivity
  have hbig := ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop 1,hbig] with N hN h2 a b hb
  exact count_window hg hn (by exact_mod_cast hN) h2 hb

end OC.Grid
end
