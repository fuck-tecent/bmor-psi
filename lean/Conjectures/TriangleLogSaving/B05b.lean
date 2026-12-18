import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.CapData21
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.CapData22
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.CapData23
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.AngularCore
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.BinomialMomentCore
import Conjectures.TriangleLogSaving.B05b.PrimeGap186Data.NewtonCore

import Mathlib

namespace TriangleBlocks

open Real Finset Filter

noncomputable section

def s (j : ℕ) : ℝ := 4 * 3 ^ j

def scale (j : ℕ) : ℝ := exp (4 * s j)

def width (j : ℕ) := ⌊√(scale j / 2) / (2 * √(exp 1))⌋₊

def start (j : ℕ) := Real.rpow (scale j) (1 / 4 : ℝ)

def gap (j : ℕ) := 2 * π / log (scale j / 2)

def offset (j : ℕ) : ℤ := ⌈start j / gap j - (1 / 8 : ℝ)⌉

def grid (j k : ℕ) := gap j * ((offset j : ℝ) + (k : ℝ) + 1 / 8)

theorem s_lb (j : ℕ) : 4 ≤ s j := by
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))

theorem s_mono : StrictMono s := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hs : 4 ≤ 4 * (3:ℝ)^j := s_lb j
  unfold s
  rw [pow_succ]
  linarith

theorem gap_bounds (j : ℕ) : 0 < gap j ∧ gap j ≤ 1 ∧ 2 / gap j ≤ 2 * s j := by
  have hs := s_lb j
  have hlog : log (scale j / 2) = 4 * s j - log 2 := by
    unfold scale
    rw [log_div (by positivity) (by norm_num), log_exp]
  have hL : 0 < log (scale j / 2) := by linarith [log_two_lt_d9]
  have hg : 0 < gap j := div_pos (by positivity) hL
  refine ⟨hg, (div_le_iff₀ hL).mpr (by linarith [log_two_lt_d9, pi_lt_four]), ?_⟩
  rw [div_le_iff₀ hg, gap, ← mul_div_assoc, le_div_iff₀ hL]
  nlinarith only [mul_le_mul_of_nonneg_left pi_gt_three.le
    (show 0 ≤ s j by linarith), hs, hlog, log_two_gt_d9]

theorem start_eq (j : ℕ) : start j = exp (s j) := by
  change (exp (4 * s j)) ^ (1 / 4 : ℝ) = exp (s j)
  rw [← exp_mul]
  ring_nf

theorem width_le (j : ℕ) : (width j : ℝ) ≤ exp (2 * s j) := by
  unfold width scale
  refine (Nat.floor_le (by positivity)).trans ?_
  have hsqrt : 1 ≤ √(exp 1) := by simp
  refine (div_le_self (by positivity) (by linarith : 1 ≤ 2 * √(exp 1))).trans ?_
  rw [sqrt_eq_rpow]
  refine (rpow_le_rpow (by positivity)
    (div_le_self (exp_pos (4 * s j)).le (by norm_num : (1:ℝ) ≤ 2)) (by norm_num)).trans_eq ?_
  rw [← exp_mul]
  ring_nf

theorem grid_bounds {j k : ℕ} (hk : k ≤ width j) :
    exp (s j) ≤ grid j k ∧ grid j k ≤ exp (s j) + 1 + exp (2 * s j) := by
  obtain ⟨hd, hd1, _⟩ := gap_bounds j
  have h₁ : start j / gap j - 1 / 8 ≤ (offset j : ℝ) := Int.le_ceil _
  have h₂ : (offset j : ℝ) < start j / gap j - 1 / 8 + 1 := Int.ceil_lt_add_one _
  have hlo := (div_le_iff₀ hd).mp (show start j / gap j ≤ (offset j : ℝ) + 1/8 by linarith)
  have hhi := (le_div_iff₀ hd).mp
    (show (offset j : ℝ) + 1/8 - 1 ≤ start j / gap j by linarith)
  rw [start_eq] at hlo hhi
  have hk' : (k : ℝ) ≤ exp (2 * s j) := (Nat.cast_le.mpr hk).trans (width_le j)
  have hk'' : (k:ℝ) * gap j ≤ exp (2 * s j) :=
    (mul_le_of_le_one_right (by positivity) hd1).trans hk'
  unfold grid
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hd.le]
  · linarith

theorem apart {j k i l : ℕ} (hk : k ≤ width j) (hl : l ≤ width i) (hji : j < i) :
    grid j k + 2 < grid i l := by
  have hsi : 3 * s j ≤ s i := by
    have hs := s_mono.monotone (show j + 1 ≤ i from hji)
    refine le_trans (le_of_eq ?_) hs
    unfold s
    rw [pow_succ]
    ring
  have ha := add_one_le_exp (s j)
  have hb : exp (s j) ≤ exp (2 * s j) := exp_le_exp.mpr (by linarith [s_lb j])
  have hc : exp (2 * s j) * exp (s j) ≤ exp (s i) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hs := s_lb j
  linarith only [hs, ha, hb, hc, (grid_bounds hk).2, (grid_bounds hl).1,
    mul_le_mul_of_nonneg_left (show 5 ≤ exp (s j) by linarith) (exp_pos (2 * s j)).le]

end
end TriangleBlocks


namespace TriangleBlocks

open Finset Real Filter

abbrev Entry := Σ j, Fin (width j + 1)

noncomputable def val (u : Entry) := grid u.1 u.2

theorem far (u v : Entry) (h : u.1 < v.1) : val u + 2 < val v :=
  apart (Nat.le_of_lt_succ u.2.isLt) (Nat.le_of_lt_succ v.2.isLt) h

theorem same (u v : Entry) {t : ℝ} (hu : t - 1 ≤ val u ∧ val u ≤ t + 1)
    (hv : t - 1 ≤ val v ∧ val v ≤ t + 1) : u.1 = v.1 := by
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · linarith [far v u h]
  · linarith [far u v h]

theorem count (e : ℕ ≃ Entry) (t : ℝ) (S : Finset ℕ)
    (hw : ∀ n ∈ S, t-1 ≤ val (e n) ∧ val (e n) ≤ t+1) :
    S.card ≤ ⌈3 * log (|t| + 2)⌉₊ := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  let col := fun n => ((e n).2 : ℕ)
  let j := (e (S.min' hS)).1
  have hs : ∀ n ∈ S, (e n).1 = j := by
    intro n hn
    exact same _ _ (hw n hn) (hw _ (S.min'_mem hS))
  have hv (n : ℕ) (hn : n ∈ S) : val (e n) = grid j (col n) := by
    unfold val col
    conv => lhs; arg 1; rw [hs n hn]
  obtain ⟨a, ha, hamin⟩ := S.exists_min_image col hS
  obtain ⟨b, hb, hbmax⟩ := S.exists_max_image col hS
  have hcard : S.card ≤ (Icc (col a) (col b)).card := by
    refine card_le_card_of_injOn col
      (fun n hn => mem_Icc.mpr ⟨hamin n hn, hbmax n hn⟩) ?_
    intro n hn m hm hnm
    have hfst := (hs n hn).trans (hs m hm).symm
    apply e.injective
    change ((e n).2 : ℕ) = ((e m).2 : ℕ) at hnm
    generalize e n = u at hfst hnm ⊢
    generalize e m = v at hfst hnm ⊢
    rcases u with ⟨i, k⟩
    rcases v with ⟨i', l⟩
    change i = i' at hfst
    subst i'
    exact congrArg (Sigma.mk i) (Fin.ext hnm)
  rw [Nat.card_Icc] at hcard
  have hcard' := Nat.cast_le (α := ℝ) |>.mpr hcard
  have hab := hamin _ hb
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hcard'
  have hd := gap_bounds j
  have hw0 := (hw a ha).1
  have hw1 := (hw b hb).2
  rw [hv a ha, grid] at hw0
  rw [hv b hb, grid] at hw1
  have hspan : (col b : ℝ) - col a ≤ 2 / gap j :=
    (le_div_iff₀ hd.1).mpr (by linarith)
  have hlog : s j ≤ log (|t| + 2) := by
    have hlow : exp (s j) ≤ val (e a) := by
      rw [← hs a ha]
      exact (grid_bounds (Nat.le_of_lt_succ (e a).2.isLt)).1
    exact (le_log_iff_exp_le (by positivity)).mpr (by linarith [(hw a ha).2, le_abs_self t])
  exact Nat.cast_le (α := ℝ) |>.mp (le_trans
    (by linarith [hspan.trans hd.2.2, s_lb j] : (S.card : ℝ) ≤ 3 * log (|t| + 2))
    (Nat.le_ceil _))

end TriangleBlocks

open TriangleBlocks Real

theorem Conjectures.TriangleLogSaving.B05b : (∃ (x0 Cdens : ℝ) (f : ℝ → ℝ) (γ : ℕ → ℝ) (Nseq : ℕ → ℝ),
  2 ≤ x0 ∧ 0 < Cdens ∧
  (∀ t : ℝ, 2 ≤ t → 0 ≤ f t) ∧
  (∀ n : ℕ, 0 < γ n) ∧
  Filter.Tendsto Nseq Filter.atTop Filter.atTop ∧
  (∀ t : ℝ,
    ((Finset.range (⌈|t| + 2⌉₊ * 10)).filter (fun k => t - 1 ≤ γ k ∧ γ k ≤ t + 1)).card ≤
      ⌈Cdens * Real.log (|t| + 2)⌉₊) ∧
  (∀ j : ℕ,
    let N : ℝ := Nseq j
    let L : ℝ := Real.log (N / 2)
    let δ : ℝ := 2 * Real.pi / L
    let Ta : ℝ := Real.rpow N (1 / 4 : ℝ)
    let M : ℕ := ⌊Real.sqrt (N / 2) / (2 * Real.sqrt (Real.exp 1))⌋₊
    let k0 : ℤ := ⌈Ta / δ - (1 / 8 : ℝ)⌉
    ∀ k : ℕ, k < M → ∃ idx : ℕ, γ idx = δ * ((k0 + (k : ℤ) : ℝ) + (1 / 8 : ℝ)))) := by
  let _ : Infinite Entry :=
    Infinite.of_injective (fun n : ℕ => (⟨n, 0⟩ : Entry))
      (fun i j h => congrArg Sigma.fst h)
  let _ := Denumerable.ofEncodableOfInfinite Entry
  let e := (Denumerable.eqv Entry).symm
  refine ⟨2, 3, (fun _ => 0), (fun i => val (e i)), scale, le_rfl, by norm_num,
    (fun _ _ => le_rfl), ?_, ?_, ?_, ?_⟩
  · intro n
    exact (exp_pos _).trans_le (grid_bounds (Nat.le_of_lt_succ (e n).2.isLt)).1
  · exact tendsto_exp_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 4)
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 4)
          (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 3 by norm_num))))
  · intro t
    exact TriangleBlocks.count e t _ (fun _ hn => (Finset.mem_filter.mp hn).2)
  · intro j N L δ Ta M k0 k hk
    let u : Entry := ⟨j, k, Nat.lt_succ_of_lt hk⟩
    refine ⟨e.symm u, ?_⟩
    change val (e (e.symm u)) = _
    rw [e.apply_symm_apply, Int.cast_natCast]
    rfl
