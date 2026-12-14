import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Boxes
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Short
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Large
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Small
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Central
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Middle
import Conjectures.Goldbach.PortWangSieveS3SingleMarkUpperPremise.Tariff

section

/-! The displaced marking and prime cells satisfy every retained facet of their thirteen certified polytopes. -/
noncomputable section
namespace WangS3.Slices
open Finset WangS1.Split WangS3.Geometry
open WangS7.Poly WangS7.Poly.Cert

section
open WangS7.Poly.Cert.S3Hfour

set_option maxHeartbeats 2400000 in
theorem insideHfour : Contains upperFour {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hz : HighFour id (List.ofFn x) (b j) := h.mark
  unfold HighFour at hz
  simp only [acc_succ,acc_zero] at hb
  norm_num [term] at hc hb hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 8 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((-8989600 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.lower, hy.1, mark_gap j]
  · change 0 ≤ ((9000000 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [0, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((10 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 4) ≤ 1 by decide)]
  · change 0 ≤ ((10 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 4) ≤ 2 by decide)]
  · change 0 ≤ ((10 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 4) ≤ 3 by decide)]
  · change 0 ≤ ((58250000 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [-1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((16725000 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [-1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.2]
  · change 0 ≤ ((-8304990 : ℤ) : ℝ)/(100000000:ℕ) + ∑ k : Fin 5, ((zget [0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1]

end

section
open WangS7.Poly.Cert.S3Lfour

set_option maxHeartbeats 2400000 in
theorem insideLfour : Contains lowerFour {x | ∀ p ∈ grid.box 5, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hb := h.data.cube 2 (by decide)
  have hz : LowFour id (List.ofFn x) (b j) := h.mark
  unfold LowFour at hz
  simp only [acc_succ,acc_zero] at hb
  norm_num [term] at hb hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 6 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((29296875 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [-1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((15 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 4) ≤ 1 by decide)]
  · change 0 ≤ ((15 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 4) ≤ 2 by decide)]
  · change 0 ≤ ((15 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 4) ≤ 3 by decide)]
  · change 0 ≤ ((87375000 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [-1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((-74959590 : ℤ) : ℝ)/(150000000:ℕ) + ∑ k : Fin 5, ((zget [1, 0, 1, 1, 2] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1]

end

section
open WangS7.Poly.Cert.S3Flat

set_option maxHeartbeats 2400000 in
theorem insideFlat : Contains (thinSix 0) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Slim id (List.ofFn x) (b j) 0 := h.mark.2
  unfold Slim at hz
  simp only [acc_succ,acc_zero] at hd ho
  norm_num [term, slimMask] at hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 10 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((-377563200 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.lower, hy.1, mark_gap j]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((2446500000 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-4895354100 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-256199580 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((33600420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 1 ≤ x 0 from (hw 0).2, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Double

set_option maxHeartbeats 2400000 in
theorem insideDouble : Contains (thinSix 1) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Slim id (List.ofFn x) (b j) 1 := h.mark.2
  unfold Slim at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, slimMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 14 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((820312500 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((378000000 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((2446500000 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((2446500000 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-4895354100 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-298199580 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1]
  · change 0 ≤ ((16800420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 1 ≤ x 0 from (hw 0).2, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1]
  · change 0 ≤ ((-100799580 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((8400420 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, -1, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 5 ≤ x 4 from (hw 4).2, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-2098868100 : ℤ) : ℝ)/(4200000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 1, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Triple

set_option maxHeartbeats 2400000 in
theorem insideTriple : Contains (thinSix 2) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have hz : Slim id (List.ofFn x) (b j) 2 := h.mark.2
  unfold Slim at hz
  simp only [acc_succ,acc_zero] at hb hd
  norm_num [term, slimMask] at hb hd hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((117187500 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((60 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((60 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((60 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((60 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((349500000 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((349500000 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((2400060 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 1 ≤ x 0 from (hw 0).2, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1]
  · change 0 ≤ ((-20999940 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((5400060 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, -1, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 4 ≤ x 3 from (hw 3).2, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-299838300 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 0, 1, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((1200060 : ℤ) : ℝ)/(600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, -1, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 5 ≤ x 4 from (hw 4).2, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Big

set_option maxHeartbeats 2400000 in
theorem insideBig : Contains (broadSix 0) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 0 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hd ho
  norm_num [term, sixMask] at hc hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 10 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((-323949225600 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.lower, hy.1, mark_gap j]
  · change 0 ≤ ((324324000000 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((360360 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((360360 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((360360 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((360360 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((360360 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((2099097000000 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-4200213817800 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-598556878920 : ℤ) : ℝ)/(3603600000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, 2] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Cross

set_option maxHeartbeats 2400000 in
theorem insideCross : Contains (broadSix 1) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 1 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hd ho
  norm_num [term, sixMask] at hc hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((-62297928000 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.lower, hy.1, mark_gap j]
  · change 0 ≤ ((135351562500 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((62370000000 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((69300 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((69300 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((69300 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((69300 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((403672500000 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-807733426500 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-57553580700 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1]
  · change 0 ≤ ((-25502330700 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((44352000000 : ℤ) : ℝ)/(693000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 3 ≤ x 2 from (hw 2).2]

end

section
open WangS7.Poly.Cert.S3Trip

set_option maxHeartbeats 2400000 in
theorem insideTrip : Contains (broadSix 2) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 2 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, sixMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((-2265379200 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.lower, hy.1, mark_gap j]
  · change 0 ≤ ((2268000000 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((2520 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((2520 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((2520 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((2520 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((2520 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((14679000000 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((14679000000 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-29372124600 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-2092857480 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1]
  · change 0 ≤ ((-927357480 : ℤ) : ℝ)/(25200000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Low

set_option maxHeartbeats 2400000 in
theorem insideLow : Contains (broadSix 3) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 3 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hd ho
  norm_num [term, sixMask] at hc hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((1759570312500 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((810810000000 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((900900 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((900900 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((900900 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((900900 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((5247742500000 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-10500534544500 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-748196549100 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1]
  · change 0 ≤ ((-1440503064000 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j]
  · change 0 ≤ ((-324323099100 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((576576000000 : ℤ) : ℝ)/(9009000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show y 2 ≤ x 1 from (hw 1).2]

end

section
open WangS7.Poly.Cert.S3High

set_option maxHeartbeats 2400000 in
theorem insideHigh : Contains (broadSix 4) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 4 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, sixMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 11 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((29912695312500 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((13783770000000 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((15315300 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((15315300 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((15315300 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((15315300 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((89211622500000 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((89211622500000 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-178509087256500 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-76535225266500 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 1, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-25438667354100 : ℤ) : ℝ)/(153153000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 2, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Mid

set_option maxHeartbeats 2400000 in
theorem insideMid : Contains (broadSix 5) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 5 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, sixMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((81210937500 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((37422000000 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((41580 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((41580 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((41580 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((41580 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((242203500000 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((242203500000 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-484640055900 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-207787941900 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 1, 0, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-34532148420 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1]
  · change 0 ≤ ((-145486673640 : ℤ) : ℝ)/(415800000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1]

end

section
open WangS7.Poly.Cert.S3Tri

set_option maxHeartbeats 2400000 in
theorem insideTri : Contains (broadSix 6) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 6 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, sixMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 10 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((11601562500 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((5346000000 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((5940 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((5940 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((5940 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, -1, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 5 ≤ y 4 from hm (show (3 : Fin 6) ≤ 4 by decide)]
  · change 0 ≤ ((5940 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((34600500000 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((34600500000 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-69234293700 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-29683991700 : ℤ) : ℝ)/(59400000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 0, 1, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

section
open WangS7.Poly.Cert.S3Top

set_option maxHeartbeats 2400000 in
theorem insideTop : Contains (broadSix 7) {x | ∀ p ∈ grid.box 7, 0 ≤ p.atPoint x} := by
  intro j _ x h y hy hw hm p hp
  have hc := h.data.cap 0
  have hb := h.data.cube 2 (by decide)
  have hd := h.data.cube 4 (by decide)
  have ho : Obstruction id (List.ofFn x) (b j) 5 := h.mark.1
  unfold Obstruction at ho
  have hz : Six id (List.ofFn x) (b j) 7 := h.mark.2.2.2.2
  unfold Six at hz
  simp only [acc_succ,acc_zero] at hb hd ho
  norm_num [term, sixMask] at hc hb hd ho hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
  have hr : i < 12 := List.mem_range.mp hi
  interval_cases i
  · change 0 ≤ ((24609375000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [h.upper, hy.2]
  · change 0 ≤ ((11340000000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, -1, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hc, show y 1 ≤ x 0 from (hw 0).2]
  · change 0 ≤ ((12600 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 1, -1, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 2 ≤ y 1 from hm (show (0 : Fin 6) ≤ 1 by decide)]
  · change 0 ≤ ((12600 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 1, -1, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 3 ≤ y 2 from hm (show (1 : Fin 6) ≤ 2 by decide)]
  · change 0 ≤ ((12600 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 1, -1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 4 ≤ y 3 from hm (show (2 : Fin 6) ≤ 3 by decide)]
  · change 0 ≤ ((12600 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 0, 1, -1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [show y 6 ≤ y 5 from hm (show (4 : Fin 6) ≤ 5 by decide)]
  · change 0 ≤ ((73395000000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -3, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hb, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2]
  · change 0 ≤ ((73395000000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [-1, -1, -1, -1, -1, -3, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hd, hy.2, show y 1 ≤ x 0 from (hw 0).2, show y 2 ≤ x 1 from (hw 1).2, show y 3 ≤ x 2 from (hw 2).2, show y 4 ≤ x 3 from (hw 3).2, show y 5 ≤ x 4 from (hw 4).2]
  · change 0 ≤ ((-146860623000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [2, 2, 2, 2, 2, 2, 5] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [ho, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]
  · change 0 ≤ ((-24430896000 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [1, 0, 0, 0, 0, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j]
  · change 0 ≤ ((-8189987400 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [0, 0, 0, 0, 1, 0, 0] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1]
  · change 0 ≤ ((-68782820400 : ℤ) : ℝ)/(126000000000:ℕ) + ∑ k : Fin 7, ((zget [1, 1, 1, 1, 1, 1, 1] k.val : ℤ) : ℝ) * y k
    norm_num [Fin.sum_univ_succ,zget]
    linarith only [hz, hy.1, mark_gap j, show x 0 - 1/10^7 ≤ y 1 from (hw 0).1, show x 1 - 1/10^7 ≤ y 2 from (hw 1).1, show x 2 - 1/10^7 ≤ y 3 from (hw 2).1, show x 3 - 1/10^7 ≤ y 4 from (hw 3).1, show x 4 - 1/10^7 ≤ y 5 from (hw 4).1, show x 5 - 1/10^7 ≤ y 6 from (hw 5).1]

end

end WangS3.Slices
end

end

section

/-! The thirteen certified masses include all short schedules. Their sum also covers overlaps. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical
open WangS7.Poly MeasureTheory
open scoped ENNReal
variable {n : ℕ} {z : Zone} {w : Fin n → ℝ} {y : Vec (n+1)}

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

open WangS7.Poly.Cert

def Evidence (z : Zone) (c : ℝ) : Prop :=
  ∃ n : ℕ, z.size = n ∧ ∃ F : Fee (n+1), ∃ P : Set (Vec (n+1)),
    Priced z F P ∧ 0 ≤ c ∧ F.content P ≤ ENNReal.ofReal c

theorem boundHfour : Evidence upperFour (((64864329242:ℝ)/10000000000000000)) := by
  refine ⟨4, rfl, rebate 5, {x | ∀ p ∈ S3Hfour.grid.box 5, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl strong_upper insideHfour,by norm_num,?_⟩
  exact S3Hfour.estimate

theorem boundLfour : Evidence lowerFour (2108 * ((65956240:ℝ)/10000000000000000)) := by
  refine ⟨4, rfl, flat 5, {x | ∀ p ∈ S3Lfour.grid.box 5, 0 ≤ p.atPoint x},
    price_light rfl insideLfour,by norm_num,?_⟩
  exact flat_bound (b₀ := ((65956240:ℝ)/10000000000000000)) S3Lfour.estimate

theorem boundFlat : Evidence (thinSix 0) (2108 * ((36783357:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, flat 7, {x | ∀ p ∈ S3Flat.grid.box 7, 0 ≤ p.atPoint x},
    price_light rfl insideFlat,by norm_num,?_⟩
  exact flat_bound (b₀ := ((36783357:ℝ)/10000000000000000)) S3Flat.estimate

theorem boundDouble : Evidence (thinSix 1) (2108 * ((78194565:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, flat 7, {x | ∀ p ∈ S3Double.grid.box 7, 0 ≤ p.atPoint x},
    price_light rfl insideDouble,by norm_num,?_⟩
  exact flat_bound (b₀ := ((78194565:ℝ)/10000000000000000)) S3Double.estimate

theorem boundTriple : Evidence (thinSix 2) (2108 * ((3221659:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, flat 7, {x | ∀ p ∈ S3Triple.grid.box 7, 0 ≤ p.atPoint x},
    price_light rfl insideTriple,by norm_num,?_⟩
  exact flat_bound (b₀ := ((3221659:ℝ)/10000000000000000)) S3Triple.estimate

theorem boundBig : Evidence (broadSix 0) (((408061716048:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Big.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 0) insideBig,by norm_num,?_⟩
  exact S3Big.estimate

theorem boundCross : Evidence (broadSix 1) (((403161658433:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Cross.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 1) insideCross,by norm_num,?_⟩
  exact S3Cross.estimate

theorem boundTrip : Evidence (broadSix 2) (((124693288160:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Trip.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 2) insideTrip,by norm_num,?_⟩
  exact S3Trip.estimate

theorem boundLow : Evidence (broadSix 3) (((316717994691:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Low.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 3) insideLow,by norm_num,?_⟩
  exact S3Low.estimate

theorem boundHigh : Evidence (broadSix 4) (((964237565864:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3High.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 4) insideHigh,by norm_num,?_⟩
  exact S3High.estimate

theorem boundMid : Evidence (broadSix 5) (((723695505327:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Mid.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 5) insideMid,by norm_num,?_⟩
  exact S3Mid.estimate

theorem boundTri : Evidence (broadSix 6) (((84285047740:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Tri.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 6) insideTri,by norm_num,?_⟩
  exact S3Tri.estimate

theorem boundTop : Evidence (broadSix 7) (((44389334482:ℝ)/10000000000000000)) := by
  refine ⟨6, rfl, rebate 7, {x | ∀ p ∈ S3Top.grid.box 7, 0 ≤ p.atPoint x},
    price_deep (by decide) rfl (strong_broad 7) insideTop,by norm_num,?_⟩
  exact S3Top.estimate

def piece : Short → ℝ
  | .inl i => ![((64864329242:ℝ)/10000000000000000), 2108 * ((65956240:ℝ)/10000000000000000)] i
  | .inr (.inl i) => ![2108 * ((36783357:ℝ)/10000000000000000),
      2108 * ((78194565:ℝ)/10000000000000000),
      2108 * ((3221659:ℝ)/10000000000000000)] i
  | .inr (.inr i) => ![((408061716048:ℝ)/10000000000000000),
      ((403161658433:ℝ)/10000000000000000),
      ((124693288160:ℝ)/10000000000000000),
      ((316717994691:ℝ)/10000000000000000),
      ((964237565864:ℝ)/10000000000000000),
      ((723695505327:ℝ)/10000000000000000),
      ((84285047740:ℝ)/10000000000000000),
      ((44389334482:ℝ)/10000000000000000)] i

theorem evidence (i : Short) : Evidence (short i) (piece i) := by
  rcases i with i | (i | i)
  · fin_cases i
    · exact boundHfour
    · exact boundLfour
  · fin_cases i
    · exact boundFlat
    · exact boundDouble
    · exact boundTriple
  fin_cases i
  · exact boundBig
  · exact boundCross
  · exact boundTrip
  · exact boundLow
  · exact boundHigh
  · exact boundMid
  · exact boundTri
  · exact boundTop

theorem total_short : 1002/1000 * (∑ i : Short, piece i) ≤ 354/1000000 := by
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_succ,piece]

end WangS3.Slices
end

end

section

/-! Sum the finite collection of bounds after fixing the small-prime parameter. -/
noncomputable section
namespace WangS3.Slices
open Finset Filter WangSieve Dyadic2k.RI WangS1.Split WangS3.Geometry Packets
open WangS1 (bin)
open WangS4.Pack (UpperData)
open scoped Classical

variable {α : Type} {v : α → ℝ} {xs : List α} {k N r j : ℕ} {x : Fin r → ℕ}
  {m ν η : ℝ} {S : Finset ℕ}

theorem early_due (η : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      (∑ i : Short, due (short i) η k N) ≤ 354/1000000 := by
  have h (i : Short) : ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      due (short i) η k N ≤ 1002/1000*piece i := by
    obtain ⟨n,hn,F,P,hp,hb,hc⟩ := evidence i
    exact due_le hn hp hb hc η
  filter_upwards [eventually_all.mpr h] with N hh k hk hN
  apply le_trans _ total_short
  rw [mul_sum]
  exact sum_le_sum fun i _ => hh i k hk hN

end WangS3.Slices
end

end
