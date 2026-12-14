import Conjectures.PlanarJacobian.WindowBranch1Certificate.Frontend
import Conjectures.PlanarJacobian.WindowBranch1Certificate.DataAD
import Conjectures.PlanarJacobian.WindowBranch2Certificate.TopAlgebra

noncomputable section
open B1BranchRows B1Poly5 B1DataAD

namespace B1TopRight

private def topF {K : Type*} [CommRing K] (p : ℕ → ℕ → K) (i : ℕ) : K :=
  if i ≤ 7 then p 0 (8 - i) else 0

private def topG {K : Type*} [CommRing K] (q : ℕ → ℕ → K) (j : ℕ) : K :=
  if j ≤ 10 then q 0 (12 - j) else 0

private theorem b1_top_from_rows_hi {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (rows0 : rows p q) :
    (-2 * topF p 0 * topG q 1 + 3 * topF p 1 * topG q 0 = 0) ∧
    (-4 * topF p 0 * topG q 2 + topF p 1 * topG q 1 + 6 * topF p 2 * topG q 0 = 0) ∧
    (-6 * topF p 0 * topG q 3 - topF p 1 * topG q 2 + 4 * topF p 2 * topG q 1 + 9 * topF p 3 * topG q 0 = 0) ∧
    (-8 * topF p 0 * topG q 4 - 3 * topF p 1 * topG q 3 + 2 * topF p 2 * topG q 2 + 7 * topF p 3 * topG q 1 + 12 * topF p 4 * topG q 0 = 0) ∧
    (-10 * topF p 0 * topG q 5 - 5 * topF p 1 * topG q 4 + 5 * topF p 3 * topG q 2 + 10 * topF p 4 * topG q 1 + 15 * topF p 5 * topG q 0 = 0) ∧
    (-12 * topF p 0 * topG q 6 - 7 * topF p 1 * topG q 5 - 2 * topF p 2 * topG q 4 + 3 * topF p 3 * topG q 3 + 8 * topF p 4 * topG q 2 + 13 * topF p 5 * topG q 1 + 18 * topF p 6 * topG q 0 = 0) ∧
    (-14 * topF p 0 * topG q 7 - 9 * topF p 1 * topG q 6 - 4 * topF p 2 * topG q 5 + topF p 3 * topG q 4 + 6 * topF p 4 * topG q 3 + 11 * topF p 5 * topG q 2 + 16 * topF p 6 * topG q 1 + 21 * topF p 7 * topG q 0 = 0) ∧
    (-16 * topF p 0 * topG q 8 - 11 * topF p 1 * topG q 7 - 6 * topF p 2 * topG q 6 - topF p 3 * topG q 5 + 4 * topF p 4 * topG q 4 + 9 * topF p 5 * topG q 3 + 14 * topF p 6 * topG q 2 + 19 * topF p 7 * topG q 1 = 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have cert : quick 0 18 = {((0, 8), (0, 11)), ((0, 7), (0, 12))} := by decide
    have h := rows0 0 18; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 17 = {((0, 8), (0, 10)), ((0, 7), (0, 11)), ((0, 6), (0, 12))} := by decide
    have h := rows0 0 17; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 16 = {((0, 8), (0, 9)), ((0, 7), (0, 10)), ((0, 6), (0, 11)), ((0, 5), (0, 12))} := by decide
    have h := rows0 0 16; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 15 = {((0, 8), (0, 8)), ((0, 7), (0, 9)), ((0, 6), (0, 10)), ((0, 5), (0, 11)), ((0, 4), (0, 12))} := by decide
    have h := rows0 0 15; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 14 = {((0, 8), (0, 7)), ((0, 7), (0, 8)), ((0, 5), (0, 10)), ((0, 4), (0, 11)), ((0, 3), (0, 12))} := by decide
    have h := rows0 0 14; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 13 = {((0, 8), (0, 6)), ((0, 7), (0, 7)), ((0, 6), (0, 8)), ((0, 5), (0, 9)), ((0, 4), (0, 10)), ((0, 3), (0, 11)), ((0, 2), (0, 12))} := by decide
    have h := rows0 0 13; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 12 = {((0, 8), (0, 5)), ((0, 7), (0, 6)), ((0, 6), (0, 7)), ((0, 5), (0, 8)), ((0, 4), (0, 9)), ((0, 3), (0, 10)), ((0, 2), (0, 11)), ((0, 1), (0, 12))} := by decide
    have h := rows0 0 12; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 11 = {((0, 8), (0, 4)), ((0, 7), (0, 5)), ((0, 6), (0, 6)), ((0, 5), (0, 7)), ((0, 4), (0, 8)), ((0, 3), (0, 9)), ((0, 2), (0, 10)), ((0, 1), (0, 11))} := by decide
    have h := rows0 0 11; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h

private theorem b1_top_from_rows_lo {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (rows0 : rows p q) :
    (-18 * topF p 0 * topG q 9 - 13 * topF p 1 * topG q 8 - 8 * topF p 2 * topG q 7 - 3 * topF p 3 * topG q 6 + 2 * topF p 4 * topG q 5 + 7 * topF p 5 * topG q 4 + 12 * topF p 6 * topG q 3 + 17 * topF p 7 * topG q 2 = 0) ∧
    (-20 * topF p 0 * topG q 10 - 15 * topF p 1 * topG q 9 - 10 * topF p 2 * topG q 8 - 5 * topF p 3 * topG q 7 + 5 * topF p 5 * topG q 5 + 10 * topF p 6 * topG q 4 + 15 * topF p 7 * topG q 3 = 0) ∧
    (-17 * topF p 1 * topG q 10 - 12 * topF p 2 * topG q 9 - 7 * topF p 3 * topG q 8 - 2 * topF p 4 * topG q 7 + 3 * topF p 5 * topG q 6 + 8 * topF p 6 * topG q 5 + 13 * topF p 7 * topG q 4 = 0) ∧
    (-14 * topF p 2 * topG q 10 - 9 * topF p 3 * topG q 9 - 4 * topF p 4 * topG q 8 + topF p 5 * topG q 7 + 6 * topF p 6 * topG q 6 + 11 * topF p 7 * topG q 5 = 0) ∧
    (-11 * topF p 3 * topG q 10 - 6 * topF p 4 * topG q 9 - topF p 5 * topG q 8 + 4 * topF p 6 * topG q 7 + 9 * topF p 7 * topG q 6 = 0) ∧
    (-8 * topF p 4 * topG q 10 - 3 * topF p 5 * topG q 9 + 2 * topF p 6 * topG q 8 + 7 * topF p 7 * topG q 7 = 0) ∧
    (-5 * topF p 5 * topG q 10 + 5 * topF p 7 * topG q 8 = 0) ∧
    (-2 * topF p 6 * topG q 10 + 3 * topF p 7 * topG q 9 = 0) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have cert : quick 0 10 = {((0, 8), (0, 3)), ((0, 7), (0, 4)), ((0, 6), (0, 5)), ((0, 5), (0, 6)), ((0, 4), (0, 7)), ((0, 3), (0, 8)), ((0, 2), (0, 9)), ((0, 1), (0, 10))} := by decide
    have h := rows0 0 10; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 9 = {((0, 8), (0, 2)), ((0, 7), (0, 3)), ((0, 6), (0, 4)), ((0, 5), (0, 5)), ((0, 3), (0, 7)), ((0, 2), (0, 8)), ((0, 1), (0, 9))} := by decide
    have h := rows0 0 9; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 8 = {((0, 7), (0, 2)), ((0, 6), (0, 3)), ((0, 5), (0, 4)), ((0, 4), (0, 5)), ((0, 3), (0, 6)), ((0, 2), (0, 7)), ((0, 1), (0, 8))} := by decide
    have h := rows0 0 8; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 7 = {((0, 6), (0, 2)), ((0, 5), (0, 3)), ((0, 4), (0, 4)), ((0, 3), (0, 5)), ((0, 2), (0, 6)), ((0, 1), (0, 7))} := by decide
    have h := rows0 0 7; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 6 = {((0, 5), (0, 2)), ((0, 4), (0, 3)), ((0, 3), (0, 4)), ((0, 2), (0, 5)), ((0, 1), (0, 6))} := by decide
    have h := rows0 0 6; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 5 = {((0, 4), (0, 2)), ((0, 3), (0, 3)), ((0, 2), (0, 4)), ((0, 1), (0, 5))} := by decide
    have h := rows0 0 5; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 4 = {((0, 3), (0, 2)), ((0, 1), (0, 4))} := by decide
    have h := rows0 0 4; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h
  · have cert : quick 0 3 = {((0, 2), (0, 2)), ((0, 1), (0, 3))} := by decide
    have h := rows0 0 3; rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, topF, topG, Finset.sum_insert] at h ⊢; linear_combination h

private theorem b1_top_from_rows {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (rows0 : rows p q) : W2QTopRows (topF p) (topG q) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := b1_top_from_rows_hi p q rows0
  obtain ⟨r9, r10, r11, r12, r13, r14, r15, r16⟩ := b1_top_from_rows_lo p q rows0
  exact ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15, r16⟩

private def xQ : Q5 := ⟨-53, -24, 288, -3456, 0⟩
private def yQ : Q5 := ⟨196, 600, 6048, 17280, 103680⟩
private def kQ : Q5 := ⟨-217, -888, -9792, -17280, -165888⟩
private def bQ : Q5 := ⟨129, 440, 4560, 12672, 76032⟩
private def iQ : Q5 := ⟨760, 3456, 40320, 55296, 663552⟩
private def i2Q : Q5 := ⟨551488, 2184192, 29288448, 36716544, 468467712⟩
private def oneQ : Q5 := ⟨1, 0, 0, 0, 0⟩
private def wQ : Q5 := ⟨0, 1, 0, 0, 0⟩

private theorem check_A6 :
    checkDivHw (dotList [(sc5 52 xQ, xQ), (sc5 1352 yQ, oneQ), (sc5 (-1) (Aint 6), oneQ)]) 0 = true := by decide
private theorem check_A5 :
    checkDivHw (dotList [(sc5 1352 kQ, oneQ), (sc5 104 xQ, yQ), (sc5 (-1) (Aint 5), oneQ)]) 0 = true := by decide
private theorem check_A4 :
    checkDivHw (dotList [(sc5 104 xQ, kQ), (sc5 52 yQ, yQ), (sc5 676 iQ, oneQ), (sc5 (-1) (Aint 4), oneQ)]) 0 = true := by decide
private theorem check_A3 :
    checkDivHw (dotList [(sc5 104 yQ, kQ), (sc5 676 iQ, oneQ), (sc5 52 xQ, iQ), (sc5 (-1) (Aint 3), oneQ)]) 0 = true := by decide
private theorem check_A2 :
    checkDivHw (dotList [(sc5 52 kQ, kQ), (sc5 52 bQ, iQ), (sc5 (-1) (Aint 2), oneQ)]) 0 = true := by decide
private theorem check_i2 :
    checkDivHw (dotList [(iQ, iQ), (sc5 (-1) i2Q, oneQ)]) 0 = true := by decide
private theorem check_A1 :
    checkDivHw (dotList [(sc5 52 wQ, i2Q), (sc5 (-1) (Aint 1), oneQ)]) 0 = true := by decide

private theorem quintic_coords_eq {K : Type*} [Field K] [CharZero K] (n w x y k b : K)
    (hn : n ≠ 0) (hcoord : W2QuinticCoordinates n w x y k b) :
    Hw w = 0 ∧ x = eval5 xQ w / 13 ∧ y = eval5 yQ w / 13 ∧ k = eval5 kQ w / 13 ∧
    b = eval5 bQ w / 13 ∧ n⁻¹ = eval5 iQ w / 13 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Hw; linear_combination hcoord.gp
  · apply mul_left_cancel₀ hn
    simp only [eval5, xQ, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]
    linear_combination (1 / 4) * hcoord.gx +
      ((1728 * w ^ 3 - 144 * w ^ 2 + 12 * w + 7) / 208) * hcoord.gn +
      ((1 - 12 * w) / 208) * hcoord.gp
  · apply mul_left_cancel₀ hn
    simp only [eval5, yQ, Int.cast_ofNat]
    linear_combination (1 / 2) * hcoord.gy + (-3 / 8) * hcoord.gx +
      ((-103680 * w ^ 4 - 17280 * w ^ 3 - 6048 * w ^ 2 - 600 * w - 157) / 416) * hcoord.gn +
      ((720 * w ^ 2 + 120 * w + 37) / 416) * hcoord.gp
  · apply mul_left_cancel₀ hn
    simp only [eval5, kQ, Int.cast_neg, Int.cast_ofNat]
    linear_combination (1 / 2) * hcoord.gk + (-1 / 2) * hcoord.gy +
      ((41472 * w ^ 4 + 4320 * w ^ 3 + 2448 * w ^ 2 + 222 * w + 51) / 104) * hcoord.gn +
      ((-288 * w ^ 2 - 30 * w - 15) / 104) * hcoord.gp
  · apply mul_left_cancel₀ hn
    simp only [eval5, bQ, Int.cast_ofNat]
    linear_combination (1 / 3) * hcoord.gb + (1 / 3) * hcoord.gy + (-1 / 4) * hcoord.gx +
      ((-19008 * w ^ 4 - 3168 * w ^ 3 - 1140 * w ^ 2 - 110 * w - 29) / 104) * hcoord.gn +
      ((132 * w ^ 2 + 22 * w + 7) / 104) * hcoord.gp
  · apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn]
    simp only [eval5, iQ, Int.cast_ofNat]
    linear_combination ((-82944 * w ^ 4 - 6912 * w ^ 3 - 5040 * w ^ 2 - 432 * w - 95) / 52) *
      hcoord.gn + ((576 * w ^ 2 + 48 * w + 31) / 52) * hcoord.gp

private theorem b1_step1_top {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (hrows : rows p q) (h1 : p 0 1 = 1) (h8 : p 0 8 = 1) (hc : p 2 8 = 1) (hd : q 0 12 ≠ 0) :
    ∃ (w : K) (p1 q1 : ℕ → ℕ → K),
      Hw w = 0 ∧
      (∀ L m, ¬(L = 0 ∧ m = 2) → row p1 q1 L m = 0) ∧
      p1 0 8 = 1 ∧ p1 2 8 = 1 ∧ q1 0 12 = 1 ∧
      (∀ i, 1 ≤ i → i ≤ 8 → p1 0 i = eval5 (Aint i) w / 8788) := by
  have top := b1_top_from_rows p q hrows
  let f := topF p
  let g := topG q
  have hf0 : f 0 = 1 := by simpa [f, topF] using h8
  have hf7 : f 7 = 1 := by simpa [f, topF] using h1
  have hg0 : g 0 ≠ 0 := by simpa [g, topG] using hd
  let x0 := f 1 / 2
  let y0 := (f 2 - x0 ^ 2) / 2
  let k0 := (f 3 - 2 * x0 * y0) / 2
  let e0 := f 4 - 2 * k0 * x0 - y0 ^ 2
  let v0 := f 5 - 2 * k0 * y0
  let t0 := f 6 - k0 ^ 2
  have hf1 : f 1 = 2 * x0 := by dsimp only [x0]; ring
  have hf2 : f 2 = x0 ^ 2 + 2 * y0 := by dsimp only [y0]; ring
  have hf3 : f 3 = 2 * k0 + 2 * x0 * y0 := by dsimp only [k0]; ring
  have hf4 : f 4 = e0 + 2 * k0 * x0 + y0 ^ 2 := by dsimp only [e0]; ring
  have hf5 : f 5 = 2 * k0 * y0 + v0 := by dsimp only [v0]; ring
  have hf6 : f 6 = k0 ^ 2 + t0 := by dsimp only [t0]; ring
  have sq := w2qRawToSquare f g top x0 y0 k0 e0 v0 t0 1 hf0 hg0 hf1 hf2 hf3 hf4 hf5 hf6 hf7
  obtain ⟨he, hδ⟩ := w2QuinticChartUnits e0 v0 t0 (1 : K) x0 y0 k0 one_ne_zero
    (by linear_combination sq.r3) (by linear_combination 6 * sq.r6)
    (by linear_combination (-6) * sq.r7)
  let rsc := v0 / e0 - x0
  have hrsc : rsc ≠ 0 := by
    intro hr; apply hδ
    have z : v0 = e0 * x0 := by
      have zz := (div_eq_iff he).mp (sub_eq_zero.mp hr); simpa [mul_comm] using zz
    rw [z, sub_self]
  have hv0 : v0 = e0 * (rsc + x0) := by dsimp only [rsc]; field_simp [he]; ring
  have sqn : W2QSquareRows x0 y0 k0 e0 (e0 * (rsc + x0)) t0 1 := hv0 ▸ sq
  have natRows := w2qSquareScale x0 y0 k0 e0 t0 rsc he hrsc sqn
  have hcoord := w2QuinticRecover _ _ _ _ _ _ natRows
  have hn : rsc ^ 4 / e0 ≠ 0 := div_ne_zero (pow_ne_zero _ hrsc) he
  obtain ⟨hHw, hX, hY, hK, hB, hI⟩ := quintic_coords_eq _ _ _ _ _ _ hn hcoord
  set w := rsc / e0 ^ 2
  set x := x0 / rsc
  set y := y0 / rsc ^ 2
  set k := k0 / rsc ^ 3
  set b := t0 / (e0 * rsc ^ 2)
  set n := rsc ^ 4 / e0
  let p1 := scale (rsc ^ 8)⁻¹ rsc 1 p
  let q1 := scale (q 0 12 * rsc ^ 12)⁻¹ rsc 1 q
  have hrow1 : ∀ L m, ¬(L = 0 ∧ m = 2) → row p1 q1 L m = 0 := by
    intro L m hne
    rw [row_scale, hrows, ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero]
  have hp1_08 : p1 0 8 = 1 := by simp only [p1, scale, pow_zero, mul_one, h8]; field_simp [hrsc]
  have hp1_28 : p1 2 8 = 1 := by simp only [p1, scale, one_pow, mul_one, hc]; field_simp [hrsc]
  have hq1_012 : q1 0 12 = 1 := by simp only [q1, scale, pow_zero, mul_one]; field_simp [hd, hrsc]
  have hone : eval5 oneQ w = 1 := by simp [eval5, oneQ]
  have hA8 : p1 0 8 = eval5 (Aint 8) w / 8788 := by rw [hp1_08]; simp [eval5, Aint]
  have hA7 : p1 0 7 = eval5 (Aint 7) w / 8788 := by
    have hs : p1 0 7 = 2 * x := by
      have : p 0 7 = 2 * x0 := hf1
      simp only [p1, scale, pow_zero, mul_one, this, x]; field_simp [hrsc]
    rw [hs, hX]
    simp only [eval5, xQ, Aint, Int.cast_neg, Int.cast_ofNat, Int.cast_zero]; ring
  have hA6 : p1 0 6 = eval5 (Aint 6) w / 8788 := by
    have hs : p1 0 6 = x ^ 2 + 2 * y := by
      have : p 0 6 = x0 ^ 2 + 2 * y0 := hf2
      simp only [p1, scale, pow_zero, mul_one, this, x, y]; field_simp [hrsc]
    have hc6 := eval9_eq_of_checkDivHw _ 0 w hHw check_A6
    rw [eval9_dotList] at hc6
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hc6
    push_cast at hc6
    rw [hs, hX, hY]; linear_combination hc6 / 8788
  have hA5 : p1 0 5 = eval5 (Aint 5) w / 8788 := by
    have hs : p1 0 5 = 2 * k + 2 * x * y := by
      have : p 0 5 = 2 * k0 + 2 * x0 * y0 := hf3
      simp only [p1, scale, pow_zero, mul_one, this, x, y, k]; field_simp [hrsc]
    have hc5 := eval9_eq_of_checkDivHw _ 0 w hHw check_A5
    rw [eval9_dotList] at hc5
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hc5
    push_cast at hc5
    rw [hs, hX, hY, hK]; linear_combination hc5 / 8788
  have hA4 : p1 0 4 = eval5 (Aint 4) w / 8788 := by
    have hs : p1 0 4 = 2 * x * k + y ^ 2 + n⁻¹ := by
      have : p 0 4 = e0 + 2 * k0 * x0 + y0 ^ 2 := hf4
      simp only [p1, scale, pow_zero, mul_one, this, x, y, k, n]; field_simp [hrsc, he]; ring
    have hc4 := eval9_eq_of_checkDivHw _ 0 w hHw check_A4
    rw [eval9_dotList] at hc4
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hc4
    push_cast at hc4
    rw [hs, hX, hY, hK, hI]; linear_combination hc4 / 8788
  have hA3 : p1 0 3 = eval5 (Aint 3) w / 8788 := by
    have hs : p1 0 3 = 2 * y * k + (1 + x) * n⁻¹ := by
      have : p 0 3 = 2 * k0 * y0 + e0 * (rsc + x0) := hf5.trans (by rw [hv0])
      simp only [p1, scale, pow_zero, mul_one, this, x, y, k, n]; field_simp [hrsc, he]
    have hc3 := eval9_eq_of_checkDivHw _ 0 w hHw check_A3
    rw [eval9_dotList] at hc3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hc3
    push_cast at hc3
    rw [hs, hX, hY, hK, hI]; linear_combination hc3 / 8788
  have hA2 : p1 0 2 = eval5 (Aint 2) w / 8788 := by
    have hs : p1 0 2 = k ^ 2 + b * n⁻¹ := by
      have : p 0 2 = k0 ^ 2 + t0 := hf6
      simp only [p1, scale, pow_zero, mul_one, this, k, b, n]; field_simp [hrsc, he]
    have hc2 := eval9_eq_of_checkDivHw _ 0 w hHw check_A2
    rw [eval9_dotList] at hc2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hc2
    push_cast at hc2
    rw [hs, hK, hB, hI]; linear_combination hc2 / 8788
  have hA1 : p1 0 1 = eval5 (Aint 1) w / 8788 := by
    have hs : p1 0 1 = w * n⁻¹ ^ 2 := by
      simp only [p1, scale, pow_zero, mul_one, h1, w, n]; field_simp [hrsc, he]
    have hi2 := eval9_eq_of_checkDivHw _ 0 w hHw check_i2
    rw [eval9_dotList] at hi2
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone] at hi2
    have h1c := eval9_eq_of_checkDivHw _ 0 w hHw check_A1
    rw [eval9_dotList] at h1c
    have hwq : eval5 wQ w = w := by simp [eval5, wQ]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hone, hwq] at h1c
    push_cast at hi2 h1c
    rw [hs, hI]; linear_combination (w / 169) * hi2 + h1c / 8788
  refine ⟨w, p1, q1, hHw, hrow1, hp1_08, hp1_28, hq1_012, ?_⟩
  intro i hi1 hi8; interval_cases i <;> assumption

private theorem b1_step2_m17_expand {K : Type*} [Field K] [CharZero K] (p' q' : ℕ → ℕ → K)
    (hrow' : ∀ L m, ¬(L = 0 ∧ m = 2) → row p' q' L m = 0)
    (hp'08 : p' 0 8 = 1) (hp'18 : p' 1 8 = 2) (hp'28 : p' 2 8 = 1)
    (hq'012 : q' 0 12 = 1) (hq'112 : q' 1 12 = 3) (hq'212 : q' 2 12 = 3) (hq'312 : q' 3 12 = 1) :
    7 * (p' 0 7 - p' 1 7 + p' 2 7 - p' 3 7) *
        (19 * q' 0 11 - 20 * q' 1 11 + 21 * q' 2 11 - 22 * q' 3 11 + 23 * q' 4 11) +
    11 * (-12 * p' 0 7 + 13 * p' 1 7 - 14 * p' 2 7 + 15 * p' 3 7) *
        (q' 0 11 - q' 1 11 + q' 2 11 - q' 3 11 + q' 4 11) = 0 := by
  classical
  have r0 : 6 * p' 0 6 + p' 0 7 * q' 0 11 - 4 * q' 0 10 = 0 := by
    have c : quick 0 17 = {((0, 6), (0, 12)), ((0, 7), (0, 11)), ((0, 8), (0, 10))} := by decide
    have h := hrow' 0 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hq'012] at h; linear_combination h
  have r1 : 36 * p' 0 6 + 8 * p' 0 7 * q' 1 11 + 4 * q' 1 10 - 6 * p' 1 6 - 10 * p' 1 7 * q' 0 11 - 28 * q' 0 10 = 0 := by
    have c : quick 1 17 = {((0, 6), (1, 12)), ((0, 7), (1, 11)), ((0, 8), (1, 10)), ((1, 6), (0, 12)), ((1, 7), (0, 11)), ((1, 8), (0, 10))} := by decide
    have h := hrow' 1 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hq'012, hq'112] at h; linear_combination h
  have r2 : 54 * p' 0 6 + 15 * p' 0 7 * q' 2 11 + 12 * q' 2 10 - 3 * p' 1 7 * q' 1 11 - 12 * q' 1 10 - 18 * p' 2 6 - 21 * p' 2 7 * q' 0 11 - 24 * q' 0 10 = 0 := by
    have c : quick 2 17 = {((0, 6), (2, 12)), ((0, 7), (2, 11)), ((0, 8), (2, 10)), ((1, 7), (1, 11)), ((1, 8), (1, 10)), ((2, 6), (0, 12)), ((2, 7), (0, 11)), ((2, 8), (0, 10))} := by decide
    have h := hrow' 2 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112, hq'212] at h; linear_combination h
  have r3 : 24 * p' 0 6 + 22 * p' 0 7 * q' 3 11 + 20 * q' 3 10 + 18 * p' 1 6 + 4 * p' 1 7 * q' 2 11 + 4 * q' 2 10 - 36 * p' 2 6 - 14 * p' 2 7 * q' 1 11 - 16 * q' 1 10 - 30 * p' 3 6 - 32 * p' 3 7 * q' 0 11 = 0 := by
    have c : quick 3 17 = {((0, 6), (3, 12)), ((0, 7), (3, 11)), ((0, 8), (3, 10)), ((1, 6), (2, 12)), ((1, 7), (2, 11)), ((1, 8), (2, 10)), ((2, 6), (1, 12)), ((2, 7), (1, 11)), ((2, 8), (1, 10)), ((3, 6), (0, 12)), ((3, 7), (0, 11))} := by decide
    have h := hrow' 3 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112, hq'212, hq'312] at h; linear_combination h
  have r4 : 29 * p' 0 7 * q' 4 11 + 28 * q' 4 10 + 12 * p' 1 6 + 11 * p' 1 7 * q' 3 11 + 20 * q' 3 10 - 18 * p' 2 6 - 7 * p' 2 7 * q' 2 11 - 8 * q' 2 10 - 72 * p' 3 6 - 25 * p' 3 7 * q' 1 11 - 42 * p' 4 6 = 0 := by
    have c : quick 4 17 = {((0, 7), (4, 11)), ((0, 8), (4, 10)), ((1, 6), (3, 12)), ((1, 7), (3, 11)), ((1, 8), (3, 10)), ((2, 6), (2, 12)), ((2, 7), (2, 11)), ((2, 8), (2, 10)), ((3, 6), (1, 12)), ((3, 7), (1, 11)), ((4, 6), (0, 12))} := by decide
    have h := hrow' 4 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112, hq'212, hq'312] at h; linear_combination h
  have r5 : 36 * q' 5 10 + 18 * p' 1 7 * q' 4 11 + 36 * q' 4 10 - 54 * p' 3 6 - 18 * p' 3 7 * q' 2 11 - 108 * p' 4 6 = 0 := by
    have c : quick 5 17 = {((0, 8), (5, 10)), ((1, 7), (4, 11)), ((1, 8), (4, 10)), ((3, 6), (2, 12)), ((3, 7), (2, 11)), ((4, 6), (1, 12))} := by decide
    have h := hrow' 5 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'112, hq'212] at h; linear_combination h
  have r6 : 52 * q' 5 10 + 7 * p' 2 7 * q' 4 11 + 8 * q' 4 10 - 12 * p' 3 6 - 11 * p' 3 7 * q' 3 11 - 90 * p' 4 6 = 0 := by
    have c : quick 6 17 = {((1, 8), (5, 10)), ((2, 7), (4, 11)), ((2, 8), (4, 10)), ((3, 6), (3, 12)), ((3, 7), (3, 11)), ((4, 6), (2, 12))} := by decide
    have h := hrow' 6 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'18, hp'28, hq'212, hq'312] at h; linear_combination h
  have r7 : 16 * q' 5 10 - 4 * p' 3 7 * q' 4 11 - 24 * p' 4 6 = 0 := by
    have c : quick 7 17 = {((2, 8), (5, 10)), ((3, 7), (4, 11)), ((4, 6), (3, 12))} := by decide
    have h := hrow' 7 17 (by decide); rw [row_eq_sparse, terms_eq_quick, c] at h
    norm_num [val, Finset.sum_insert, hp'28, hq'312] at h; linear_combination h
  linear_combination r0 - r1 + r2 - r3 + r4 - r5 + r6 - r7

private theorem b1_step2_right {K : Type*} [Field K] [CharZero K] (p1 q1 : ℕ → ℕ → K)
    (hrow1 : ∀ L m, ¬(L = 0 ∧ m = 2) → row p1 q1 L m = 0)
    (hp1_08 : p1 0 8 = 1) (hp1_28 : p1 2 8 = 1) (hq1_012 : q1 0 12 = 1) :
    ∃ p' q' : ℕ → ℕ → K,
      (∀ L m, ¬(L = 0 ∧ m = 2) → row p' q' L m = 0) ∧
      (∀ i, p' 0 i = p1 0 i) ∧ (∀ j, q' 0 j = q1 0 j) ∧
      p' 1 8 = 2 ∧ p' 2 8 = 1 ∧
      q' 1 12 = 3 ∧ q' 2 12 = 3 ∧ q' 3 12 = 1 ∧
      q' 3 11 = 2 * q' 2 11 - 3 * q' 1 11 + 4 * q' 0 11 := by
  classical
  have hm19_1 : 8 * q1 1 12 - 12 * p1 1 8 = 0 := by
    have cert : quick 1 19 = {((0, 8), (1, 12)), ((1, 8), (0, 12))} := by decide
    have h := hrow1 1 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp1_08, hq1_012] at h; linear_combination h
  have hm19_2 : 16 * q1 2 12 - 4 * p1 1 8 * q1 1 12 - 24 = 0 := by
    have cert : quick 2 19 = {((0, 8), (2, 12)), ((1, 8), (1, 12)), ((2, 8), (0, 12))} := by decide
    have h := hrow1 2 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp1_08, hp1_28, hq1_012] at h; linear_combination h
  have hm19_3 : 24 * q1 3 12 + 4 * p1 1 8 * q1 2 12 - 16 * q1 1 12 = 0 := by
    have cert : quick 3 19 = {((0, 8), (3, 12)), ((1, 8), (2, 12)), ((2, 8), (1, 12))} := by decide
    have h := hrow1 3 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp1_08, hp1_28] at h; linear_combination h
  have hm19_4 : 12 * p1 1 8 * q1 3 12 - 8 * q1 2 12 = 0 := by
    have cert : quick 4 19 = {((1, 8), (3, 12)), ((2, 8), (2, 12))} := by decide
    have h := hrow1 4 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp1_28] at h; linear_combination h
  have hp1_18_sq : (p1 1 8 - 2) * (p1 1 8 + 2) = 0 := by
    have h4 : ((p1 1 8) ^ 2 - 4) ^ 2 = 0 := by
      linear_combination
        (-4 / 3) * hm19_4 + (2 / 3 * p1 1 8) * hm19_3 +
        (-2 / 3 - 1 / 6 * (p1 1 8) ^ 2) * hm19_2 +
        (p1 1 8 - 1 / 12 * (p1 1 8) ^ 3) * hm19_1
    have h2 : (p1 1 8) ^ 2 - 4 = 0 := eq_zero_of_pow_eq_zero h4
    linear_combination h2
  let sgn : K := if p1 1 8 = 2 then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hp'_18 : sgn * p1 1 8 = 2 := by
    rcases mul_eq_zero.mp hp1_18_sq with hpos | hneg
    · have hp2 : p1 1 8 = 2 := sub_eq_zero.mp hpos; simp [sgn, hp2]
    · have hpm2 : p1 1 8 = -2 := eq_neg_of_add_eq_zero_left hneg
      by_cases h2 : p1 1 8 = 2
      · simp [sgn, h2]
      · simp only [sgn, h2, ↓reduceIte]; rw [hpm2]; ring
  let p' := scale 1 1 sgn p1
  let q' := scale 1 1 sgn q1
  have hrow' : ∀ L m, ¬(L = 0 ∧ m = 2) → row p' q' L m = 0 := by
    intro L m hne; rw [row_scale, hrow1 L m hne, mul_zero]
  have hp'0 : ∀ i, p' 0 i = p1 0 i := by intro i; simp [p', scale]
  have hq'0 : ∀ j, q' 0 j = q1 0 j := by intro j; simp [q', scale]
  have hp'08 : p' 0 8 = 1 := by rw [hp'0, hp1_08]
  have hp'18 : p' 1 8 = 2 := by simpa [p', scale] using hp'_18
  have hp'28 : p' 2 8 = 1 := by simp [p', scale, hsgn_sq, hp1_28]
  have hq'012 : q' 0 12 = 1 := by rw [hq'0, hq1_012]
  have hq'112 : q' 1 12 = 3 := by
    have cert : quick 1 19 = {((0, 8), (1, 12)), ((1, 8), (0, 12))} := by decide
    have h := hrow' 1 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hq'012] at h; linear_combination h / 8
  have hq'212 : q' 2 12 = 3 := by
    have cert : quick 2 19 = {((0, 8), (2, 12)), ((1, 8), (1, 12)), ((2, 8), (0, 12))} := by decide
    have h := hrow' 2 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112] at h; linear_combination h / 16
  have hq'312 : q' 3 12 = 1 := by
    have cert : quick 3 19 = {((0, 8), (3, 12)), ((1, 8), (2, 12)), ((2, 8), (1, 12))} := by decide
    have h := hrow' 3 19 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'112, hq'212] at h; linear_combination h / 24
  have hr18_1 : 30 * p' 0 7 + 6 * q' 1 11 - 9 * p' 1 7 - 26 * q' 0 11 = 0 := by
    have cert : quick 1 18 = {((0, 7), (1, 12)), ((0, 8), (1, 11)), ((1, 7), (0, 12)), ((1, 8), (0, 11))} := by decide
    have h := hrow' 1 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hq'012, hq'112] at h; linear_combination h
  have hr18_2 : 51 * p' 0 7 + 14 * q' 2 11 - 6 * p' 1 7 - 10 * q' 1 11 - 21 * p' 2 7 - 24 * q' 0 11 = 0 := by
    have cert : quick 2 18 = {((0, 7), (2, 12)), ((0, 8), (2, 11)), ((1, 7), (1, 12)), ((1, 8), (1, 11)), ((2, 7), (0, 12)), ((2, 8), (0, 11))} := by decide
    have h := hrow' 2 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112, hq'212] at h; linear_combination h
  have hr18_3 : 24 * p' 0 7 + 22 * q' 3 11 + 15 * p' 1 7 + 6 * q' 2 11 - 42 * p' 2 7 - 16 * q' 1 11 - 33 * p' 3 7 = 0 := by
    have cert : quick 3 18 = {((0, 7), (3, 12)), ((0, 8), (3, 11)), ((1, 7), (2, 12)), ((1, 8), (2, 11)), ((2, 7), (1, 12)), ((2, 8), (1, 11)), ((3, 7), (0, 12))} := by decide
    have h := hrow' 3 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'012, hq'112, hq'212, hq'312] at h; linear_combination h
  have hr18_4 : 30 * q' 4 11 + 12 * p' 1 7 + 22 * q' 3 11 - 21 * p' 2 7 - 8 * q' 2 11 - 78 * p' 3 7 = 0 := by
    have cert : quick 4 18 = {((0, 8), (4, 11)), ((1, 7), (3, 12)), ((1, 8), (3, 11)), ((2, 7), (2, 12)), ((2, 8), (2, 11)), ((3, 7), (1, 12))} := by decide
    have h := hrow' 4 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'08, hp'18, hp'28, hq'112, hq'212, hq'312] at h; linear_combination h
  have hr18_5 : 38 * q' 4 11 - 57 * p' 3 7 = 0 := by
    have cert : quick 5 18 = {((1, 8), (4, 11)), ((3, 7), (2, 12))} := by decide
    have h := hrow' 5 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'18, hq'212] at h; linear_combination h
  have hr18_6 : 8 * q' 4 11 - 12 * p' 3 7 = 0 := by
    have cert : quick 6 18 = {((2, 8), (4, 11)), ((3, 7), (3, 12))} := by decide
    have h := hrow' 6 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at h
    norm_num [val, Finset.sum_insert, hp'28, hq'312] at h; linear_combination h
  have hr17_expand := b1_step2_m17_expand p' q' hrow' hp'08 hp'18 hp'28 hq'012 hq'112 hq'212 hq'312
  have hQ11m : q' 0 11 - q' 1 11 + q' 2 11 - q' 3 11 + q' 4 11 = 0 := by
    linear_combination
      (1 / 22) * hr18_1 - (2 / 22) * hr18_2 + (3 / 22) * hr18_3 -
      (4 / 22) * hr18_4 + (5 / 22) * hr18_5 - (6 / 22) * hr18_6
  have hRel18 :
      3 * (p' 0 7 - p' 1 7 + p' 2 7 - p' 3 7) +
      2 * (19 * q' 0 11 - 20 * q' 1 11 + 21 * q' 2 11 - 22 * q' 3 11 + 23 * q' 4 11) = 0 := by
    linear_combination
      (-1 / 14) * (2 * hr18_2 - 6 * hr18_3 + 12 * hr18_4 - 20 * hr18_5 + 30 * hr18_6) +
      (242 / 7) * hQ11m
  have hQ11pm : 19 * q' 0 11 - 20 * q' 1 11 + 21 * q' 2 11 - 22 * q' 3 11 + 23 * q' 4 11 = 0 := by
    have hsq :
        (19 * q' 0 11 - 20 * q' 1 11 + 21 * q' 2 11 - 22 * q' 3 11 + 23 * q' 4 11) ^ 2 = 0 := by
      linear_combination
        (-3 / 14) * hr17_expand +
        (1 / 2) * (19 * q' 0 11 - 20 * q' 1 11 + 21 * q' 2 11 - 22 * q' 3 11 + 23 * q' 4 11) * hRel18 +
        (33 / 14) * (-12 * p' 0 7 + 13 * p' 1 7 - 14 * p' 2 7 + 15 * p' 3 7) * hQ11m
    exact eq_zero_of_pow_eq_zero hsq
  have hq'311 : q' 3 11 = 2 * q' 2 11 - 3 * q' 1 11 + 4 * q' 0 11 := by
    linear_combination hQ11pm - 23 * hQ11m
  exact ⟨p', q', hrow', hp'0, hq'0, hp'18, hp'28, hq'112, hq'212, hq'312, hq'311⟩

private theorem chkD18 : checkDivHw (dotList [(sc5 3 (Aint 7), Dint 12), (sc5 (-2) (Aint 8), Dint 11)]) 0 = true := by decide
private theorem chkD17 : checkDivHw (dotList [(sc5 6 (Aint 6), Dint 12), (sc5 1 (Aint 7), Dint 11), (sc5 (-4) (Aint 8), Dint 10)]) 0 = true := by decide
private theorem chkD16 : checkDivHw (dotList [(sc5 9 (Aint 5), Dint 12), (sc5 4 (Aint 6), Dint 11), (sc5 (-1) (Aint 7), Dint 10), (sc5 (-6) (Aint 8), Dint 9)]) 0 = true := by decide
private theorem chkD15 : checkDivHw (dotList [(sc5 12 (Aint 4), Dint 12), (sc5 7 (Aint 5), Dint 11), (sc5 2 (Aint 6), Dint 10), (sc5 (-3) (Aint 7), Dint 9), (sc5 (-8) (Aint 8), Dint 8)]) 0 = true := by decide
private theorem chkD14 : checkDivHw (dotList [(sc5 15 (Aint 3), Dint 12), (sc5 10 (Aint 4), Dint 11), (sc5 5 (Aint 5), Dint 10), (sc5 (-5) (Aint 7), Dint 8), (sc5 (-10) (Aint 8), Dint 7)]) 0 = true := by decide
private theorem chkD13 : checkDivHw (dotList [(sc5 18 (Aint 2), Dint 12), (sc5 13 (Aint 3), Dint 11), (sc5 8 (Aint 4), Dint 10), (sc5 3 (Aint 5), Dint 9), (sc5 (-2) (Aint 6), Dint 8), (sc5 (-7) (Aint 7), Dint 7), (sc5 (-12) (Aint 8), Dint 6)]) 0 = true := by decide
private theorem chkD12 : checkDivHw (dotList [(sc5 21 (Aint 1), Dint 12), (sc5 16 (Aint 2), Dint 11), (sc5 11 (Aint 3), Dint 10), (sc5 6 (Aint 4), Dint 9), (sc5 1 (Aint 5), Dint 8), (sc5 (-4) (Aint 6), Dint 7), (sc5 (-9) (Aint 7), Dint 6), (sc5 (-14) (Aint 8), Dint 5)]) 0 = true := by decide
private theorem chkD11 : checkDivHw (dotList [(sc5 19 (Aint 1), Dint 11), (sc5 14 (Aint 2), Dint 10), (sc5 9 (Aint 3), Dint 9), (sc5 4 (Aint 4), Dint 8), (sc5 (-1) (Aint 5), Dint 7), (sc5 (-6) (Aint 6), Dint 6), (sc5 (-11) (Aint 7), Dint 5), (sc5 (-16) (Aint 8), Dint 4)]) 0 = true := by decide
private theorem chkD10 : checkDivHw (dotList [(sc5 17 (Aint 1), Dint 10), (sc5 12 (Aint 2), Dint 9), (sc5 7 (Aint 3), Dint 8), (sc5 2 (Aint 4), Dint 7), (sc5 (-3) (Aint 5), Dint 6), (sc5 (-8) (Aint 6), Dint 5), (sc5 (-13) (Aint 7), Dint 4), (sc5 (-18) (Aint 8), Dint 3)]) 0 = true := by decide
private theorem chkD9 : checkDivHw (dotList [(sc5 15 (Aint 1), Dint 9), (sc5 10 (Aint 2), Dint 8), (sc5 5 (Aint 3), Dint 7), (sc5 (-5) (Aint 5), Dint 5), (sc5 (-10) (Aint 6), Dint 4), (sc5 (-15) (Aint 7), Dint 3), (sc5 (-20) (Aint 8), Dint 2)]) 0 = true := by decide

private theorem b1_step3_D {K : Type*} [Field K] [CharZero K] (w : K) (p' q' : ℕ → ℕ → K)
    (hHw : Hw w = 0)
    (hrow' : ∀ L m, ¬(L = 0 ∧ m = 2) → row p' q' L m = 0)
    (hA : ∀ i, 1 ≤ i → i ≤ 8 → p' 0 i = eval5 (Aint i) w / 8788)
    (hq12 : q' 0 12 = 1) :
    ∀ j, 2 ≤ j → j ≤ 12 → q' 0 j = eval5 (Dint j) w / 8788 := by
  classical
  have hA1 := hA 1 (by decide) (by decide)
  have hA2 := hA 2 (by decide) (by decide)
  have hA3 := hA 3 (by decide) (by decide)
  have hA4 := hA 4 (by decide) (by decide)
  have hA5 := hA 5 (by decide) (by decide)
  have hA6 := hA 6 (by decide) (by decide)
  have hA7 := hA 7 (by decide) (by decide)
  have hA8 := hA 8 (by decide) (by decide)
  have hA8v : eval5 (Aint 8) w = 8788 := by simp [eval5, Aint]
  have hD12 : q' 0 12 = eval5 (Dint 12) w / 8788 := by rw [hq12]; simp [eval5, Dint]
  have hD11 : q' 0 11 = eval5 (Dint 11) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD18
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 18 = {((0, 7), (0, 12)), ((0, 8), (0, 11))} := by decide
    have hr := hrow' 0 18 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA7, hA8, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 2
  have hD10 : q' 0 10 = eval5 (Dint 10) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD17
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 17 = {((0, 6), (0, 12)), ((0, 7), (0, 11)), ((0, 8), (0, 10))} := by decide
    have hr := hrow' 0 17 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA6, hA7, hA8, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 4
  have hD9 : q' 0 9 = eval5 (Dint 9) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD16
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 16 = {((0, 5), (0, 12)), ((0, 6), (0, 11)), ((0, 7), (0, 10)), ((0, 8), (0, 9))} := by decide
    have hr := hrow' 0 16 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA5, hA6, hA7, hA8, hD10, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 6
  have hD8 : q' 0 8 = eval5 (Dint 8) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD15
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 15 = {((0, 4), (0, 12)), ((0, 5), (0, 11)), ((0, 6), (0, 10)), ((0, 7), (0, 9)), ((0, 8), (0, 8))} := by decide
    have hr := hrow' 0 15 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA4, hA5, hA6, hA7, hA8, hD9, hD10, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 8
  have hD7 : q' 0 7 = eval5 (Dint 7) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD14
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 14 = {((0, 3), (0, 12)), ((0, 4), (0, 11)), ((0, 5), (0, 10)), ((0, 7), (0, 8)), ((0, 8), (0, 7))} := by decide
    have hr := hrow' 0 14 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA3, hA4, hA5, hA7, hA8, hD8, hD10, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 10
  have hD6 : q' 0 6 = eval5 (Dint 6) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD13
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 13 = {((0, 2), (0, 12)), ((0, 3), (0, 11)), ((0, 4), (0, 10)), ((0, 5), (0, 9)), ((0, 6), (0, 8)), ((0, 7), (0, 7)), ((0, 8), (0, 6))} := by decide
    have hr := hrow' 0 13 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hD7, hD8, hD9, hD10, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 12
  have hD5 : q' 0 5 = eval5 (Dint 5) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD12
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 12 = {((0, 1), (0, 12)), ((0, 2), (0, 11)), ((0, 3), (0, 10)), ((0, 4), (0, 9)), ((0, 5), (0, 8)), ((0, 6), (0, 7)), ((0, 7), (0, 6)), ((0, 8), (0, 5))} := by decide
    have hr := hrow' 0 12 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hD6, hD7, hD8, hD9, hD10, hD11, hD12, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 14
  have hD4 : q' 0 4 = eval5 (Dint 4) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD11
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 11 = {((0, 1), (0, 11)), ((0, 2), (0, 10)), ((0, 3), (0, 9)), ((0, 4), (0, 8)), ((0, 5), (0, 7)), ((0, 6), (0, 6)), ((0, 7), (0, 5)), ((0, 8), (0, 4))} := by decide
    have hr := hrow' 0 11 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hD5, hD6, hD7, hD8, hD9, hD10, hD11, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 16
  have hD3 : q' 0 3 = eval5 (Dint 3) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD10
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 10 = {((0, 1), (0, 10)), ((0, 2), (0, 9)), ((0, 3), (0, 8)), ((0, 4), (0, 7)), ((0, 5), (0, 6)), ((0, 6), (0, 5)), ((0, 7), (0, 4)), ((0, 8), (0, 3))} := by decide
    have hr := hrow' 0 10 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hD4, hD5, hD6, hD7, hD8, hD9, hD10, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 18
  have hD2 : q' 0 2 = eval5 (Dint 2) w / 8788 := by
    have h0 := eval9_eq_of_checkDivHw _ 0 w hHw chkD9
    rw [eval9_dotList] at h0
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, eval5_sc5, hA8v] at h0
    push_cast at h0
    have cert : quick 0 9 = {((0, 1), (0, 9)), ((0, 2), (0, 8)), ((0, 3), (0, 7)), ((0, 5), (0, 5)), ((0, 6), (0, 4)), ((0, 7), (0, 3)), ((0, 8), (0, 2))} := by decide
    have hr := hrow' 0 9 (by decide); rw [row_eq_sparse, terms_eq_quick, cert] at hr
    norm_num [val, Finset.sum_insert, hA1, hA2, hA3, hA5, hA6, hA7, hA8, hD3, hD4, hD5, hD7, hD8, hD9, hA8v] at hr
    linear_combination (h0 / (8788 * 8788) - hr) / 20
  intro j hj2 hj12; interval_cases j <;> assumption

theorem b1_top_and_right {K : Type*} [Field K] [CharZero K] (p q : ℕ → ℕ → K)
    (hrows : rows p q) (h1 : p 0 1 = 1) (h8 : p 0 8 = 1) (hc : p 2 8 = 1) (hd : q 0 12 ≠ 0) :
    ∃ (w : K) (p' q' : ℕ → ℕ → K),
      Hw w = 0 ∧
      (∀ L m, L ≠ 0 → row p' q' L m = 0) ∧
      (∀ i, 1 ≤ i → i ≤ 8 → p' 0 i = eval5 (Aint i) w / 8788) ∧
      (∀ j, 2 ≤ j → j ≤ 12 → q' 0 j = eval5 (Dint j) w / 8788) ∧
      p' 1 8 = 2 ∧ p' 2 8 = 1 ∧
      q' 1 12 = 3 ∧ q' 2 12 = 3 ∧ q' 3 12 = 1 ∧
      q' 3 11 = 2 * q' 2 11 - 3 * q' 1 11 + 4 * q' 0 11 := by
  obtain ⟨w, p1, q1, hHw, hrow1, hp1_08, hp1_28, hq1_012, hA1⟩ := b1_step1_top p q hrows h1 h8 hc hd
  obtain ⟨p', q', hrow', hp'0, hq'0, hp'18, hp'28, hq'112, hq'212, hq'312, hq'311⟩ :=
    b1_step2_right p1 q1 hrow1 hp1_08 hp1_28 hq1_012
  have hA' : ∀ i, 1 ≤ i → i ≤ 8 → p' 0 i = eval5 (Aint i) w / 8788 := fun i h1 h8 => by
    rw [hp'0]; exact hA1 i h1 h8
  have hD' := b1_step3_D w p' q' hHw hrow' hA' (by rw [hq'0]; exact hq1_012)
  exact ⟨w, p', q', hHw, fun L m hL => hrow' L m (fun h => hL h.1), hA', hD',
    hp'18, hp'28, hq'112, hq'212, hq'312, hq'311⟩

end B1TopRight
