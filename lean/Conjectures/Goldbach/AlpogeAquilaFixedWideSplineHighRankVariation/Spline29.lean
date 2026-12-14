import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SplineOuter
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Physical
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Tail

section

noncomputable section

open Set MeasureTheory
open AquilaSpline
open AquilaSpline.SourceSpline
open AquilaSpline.Fit

namespace WideSpline29

/-! ### Exact frozen 29-interval odd quadratic spline -/

def c29Int : Fin 29 → ℤ :=
  ![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265, -231, -189, -149,
    -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507]

def c29 : Fin 29 → ℝ :=
  ![4318, 4218, 4562, 4133, 3209, 2167, 1250, 564, 117, -134, -248, -279, -265, -231, -189, -149,
    -113, -85, -67, -62, -76, -113, -177, -262, -355, -426, -439, -361, -507]

def q29 (z : ℝ) : ℝ :=
  ∑ i : Fin 29, c29 i / 20000 *
    ((max 0 (1 + (i.val : ℝ) / 2 - z)) ^ 2 - (max 0 (1 / 2 + (i.val : ℝ) / 2 - z)) ^ 2)

def g29 (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then -(q29 (5000 * (1 / 2 - t))) / 5000 else q29 (5000 * (t - 1 / 2)) / 5000

def B29 (y : ℝ) : ℝ :=
  if y ≤ 0 then -(q29 (-y)) else q29 y

theorem g29_eq_physical : g29 = AquilaSpline.Fit.physical B29 := by
  funext t
  unfold g29 AquilaSpline.Fit.physical B29 AquilaSpline.Fit.eps
  by_cases h : t ≤ 1 / 2
  · have h' : (t - 1 / 2) / (1 / 5000 : ℝ) ≤ 0 := by linarith
    rw [ite_eq_left h, ite_eq_left h']
    have heq : -((t - 1 / 2) / (1 / 5000 : ℝ)) = 5000 * (1 / 2 - t) := by ring
    rw [heq]
    ring
  · have h' : ¬ ((t - 1 / 2) / (1 / 5000 : ℝ) ≤ 0) := by linarith
    rw [ite_eq_right h, ite_eq_right h']
    have heq : (t - 1 / 2) / (1 / 5000 : ℝ) = 5000 * (t - 1 / 2) := by ring
    rw [heq]
    ring

/-! ### Hinge representation of B29 -/

abbrev Jump29 := Fin 30 × Bool

def placeNum29 : Fin 30 → ℤ := fun i => 2 * (i.val + 1 : ℤ)

def place29 (i : Jump29) : ℝ :=
  if i.2 then (placeNum29 i.1 : ℝ) / 4 else -((placeNum29 i.1 : ℝ) / 4)

def alpha29 : Fin 30 → ℤ :=
  ![-4318, 100, -344, 429, 924, 1042, 917, 686, 447, 251, 114, 31, -14, -34, -42, -40, -36, -28,
    -18, -5, 14, 37, 64, 85, 93, 71, 13, -78, 146, -507]

def changeNum29 (k : Fin 30) : ℤ := -alpha29 k

def change29 (i : Jump29) : ℝ := (changeNum29 i.1 : ℝ) / 10000

private theorem c29_eq_int (i : Fin 29) : c29 i = (c29Int i : ℝ) := by
  fin_cases i <;> norm_num [c29, c29Int]

private theorem alpha29_zero : alpha29 0 = -c29Int 0 := by decide

private theorem alpha29_last : alpha29 (Fin.last 29) = c29Int (Fin.last 28) := by decide

private theorem alpha29_mid :
    ∀ i : Fin 28, alpha29 i.succ.castSucc = c29Int i.castSucc - c29Int i.succ := by decide

private theorem alpha29_sum : (∑ k : Fin 30, alpha29 k) = 0 := by decide +kernel

private theorem alpha29_sq_sum : (∑ k : Fin 30, alpha29 k * (placeNum29 k) ^ 2) = 0 := by
  decide +kernel

private theorem changeNum29_abs_sum : (∑ k : Fin 30, |changeNum29 k|) = 10928 := by
  decide +kernel

private theorem alpha29_sum_real : (∑ k : Fin 30, (alpha29 k : ℝ)) = 0 := by
  exact_mod_cast alpha29_sum

private theorem alpha29_place_sq_sum_real :
    (∑ k : Fin 30, (alpha29 k : ℝ) * ((placeNum29 k : ℝ) / 4) ^ 2) = 0 := by
  have h : (∑ k : Fin 30, (alpha29 k : ℝ) * ((placeNum29 k : ℝ) / 4) ^ 2) =
      ((∑ k : Fin 30, alpha29 k * (placeNum29 k) ^ 2 : ℤ) : ℝ) / 16 := by
    push_cast
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h, alpha29_sq_sum]
  norm_num

theorem change29_sum : ∑ i : Jump29, change29 i = 0 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ k : Fin 30, ∑ b : Bool, change29 (k, b)) =
      -(2 / 10000 : ℝ) * (∑ k : Fin 30, (alpha29 k : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fintype.sum_bool, change29, changeNum29, Int.cast_neg]
    ring
  rw [h, alpha29_sum_real, mul_zero]

theorem change29_place_sum : ∑ i : Jump29, change29 i * place29 i = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro k _
  simp only [Fintype.sum_bool, change29, place29, Bool.false_eq_true, ite_true, ite_false]
  ring

private theorem telescope_c29 (f : Fin 30 → ℝ) :
    (∑ i : Fin 29, c29 i * (f i.succ - f i.castSucc)) =
      ∑ k : Fin 30, (alpha29 k : ℝ) * f k := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, c29_eq_int]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin 29 => (c29Int i : ℝ) * f i.succ)]
  rw [Fin.sum_univ_succ (f := fun i : Fin 29 => (c29Int i : ℝ) * f i.castSucc)]
  rw [Fin.sum_univ_succ (f := fun k : Fin 30 => (alpha29 k : ℝ) * f k)]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin 29 => (alpha29 i.succ : ℝ) * f i.succ)]
  have hlast : (Fin.last 28 : Fin 29).succ = Fin.last 29 := by
    ext
    simp
  have hcast : (0 : Fin 29).castSucc = (0 : Fin 30) := by
    ext
    simp
  have hmid :
      (∑ i : Fin 28, (c29Int i.castSucc : ℝ) * f i.castSucc.succ) -
        (∑ i : Fin 28, (c29Int i.succ : ℝ) * f i.succ.castSucc) =
      ∑ i : Fin 28, (alpha29 i.succ.castSucc : ℝ) * f i.succ.castSucc := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.castSucc.succ = i.succ.castSucc := by
      ext
      simp
    have ha : (alpha29 i.succ.castSucc : ℝ) = (c29Int i.castSucc : ℝ) - (c29Int i.succ : ℝ) := by
      exact_mod_cast alpha29_mid i
    rw [hi, ha]
    ring
  have h0 : (alpha29 0 : ℝ) = -(c29Int 0 : ℝ) := by exact_mod_cast alpha29_zero
  have h29 : (alpha29 (Fin.last 29) : ℝ) = (c29Int (Fin.last 28) : ℝ) := by
    exact_mod_cast alpha29_last
  have hmid' : (∑ i : Fin 28, (alpha29 i.castSucc.succ : ℝ) * f i.castSucc.succ) =
      ∑ i : Fin 28, (alpha29 i.succ.castSucc : ℝ) * f i.succ.castSucc := by
    apply Finset.sum_congr rfl
    intro i _
    have hi : i.castSucc.succ = i.succ.castSucc := by
      ext
      simp
    rw [hi]
  rw [hlast, hcast, hmid', ← hmid, h0, h29]
  ring

private theorem q29_eq_alpha (z : ℝ) :
    q29 z = ∑ k : Fin 30, (alpha29 k : ℝ) / 20000 * max ((placeNum29 k : ℝ) / 4 - z) 0 ^ 2 := by
  let f : Fin 30 → ℝ := fun k => max ((placeNum29 k : ℝ) / 4 - z) 0 ^ 2
  have hq : q29 z = (1 / 20000 : ℝ) * ∑ i : Fin 29, c29 i * (f i.succ - f i.castSucc) := by
    unfold q29
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h1 : 1 + (i.val : ℝ) / 2 - z = (placeNum29 i.succ : ℝ) / 4 - z := by
      simp only [placeNum29, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    have h2 : 1 / 2 + (i.val : ℝ) / 2 - z = (placeNum29 i.castSucc : ℝ) / 4 - z := by
      simp only [placeNum29, Fin.val_castSucc]
      push_cast
      ring
    dsimp only [f]
    rw [max_comm 0 _, max_comm 0 _, h1, h2]
    ring
  rw [hq, telescope_c29, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [f]
  ring

private def hingeSum29 (y : ℝ) : ℝ :=
  ∑ i : Jump29, (change29 i / 2) * max (y - place29 i) 0 ^ 2

private theorem hingeSum29_nonneg {y : ℝ} (hy : 0 ≤ y) : hingeSum29 y = q29 y := by
  unfold hingeSum29
  rw [Fintype.sum_prod_type, q29_eq_alpha]
  have hterm (k : Fin 30) :
      (∑ b : Bool, (change29 (k, b) / 2) * max (y - place29 (k, b)) 0 ^ 2) =
        (-(alpha29 k : ℝ) / 10000) * y ^ 2 +
        (-(alpha29 k : ℝ) / 10000) * ((placeNum29 k : ℝ) / 4) ^ 2 +
        (alpha29 k : ℝ) / 20000 * max ((placeNum29 k : ℝ) / 4 - y) 0 ^ 2 := by
    simp only [Fintype.sum_bool, change29, changeNum29, place29, Bool.false_eq_true,
      ite_true, ite_false, Int.cast_neg]
    set p : ℝ := (placeNum29 k : ℝ) / 4
    have hp : 0 ≤ p := by
      dsimp only [p, placeNum29]
      positivity
    have hadd : max (y - -p) 0 = y + p := by
      rw [sub_neg_eq_add, max_eq_left (by linarith)]
    have hmir : max (y - p) 0 ^ 2 = (p - y) ^ 2 - max (p - y) 0 ^ 2 := by
      have hm := mirror_square (p - y)
      rw [show -(p - y) = y - p by ring] at hm
      exact hm
    rw [hadd, hmir]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * y ^ 2) = 0 := by
    have he : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * y ^ 2) =
        (-y ^ 2 / 10000) * ∑ k : Fin 30, (alpha29 k : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he, alpha29_sum_real, mul_zero]
  have h2 : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * ((placeNum29 k : ℝ) / 4) ^ 2) = 0 := by
    have he : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * ((placeNum29 k : ℝ) / 4) ^ 2) =
        (-1 / 10000 : ℝ) * ∑ k : Fin 30, (alpha29 k : ℝ) * ((placeNum29 k : ℝ) / 4) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [he, alpha29_place_sq_sum_real, mul_zero]
  rw [h1, h2, zero_add, zero_add]

private theorem hingeSum29_odd (y : ℝ) : hingeSum29 (-y) = -hingeSum29 y := by
  have hadd : hingeSum29 (-y) + hingeSum29 y = 0 := by
    unfold hingeSum29
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    have hterm (k : Fin 30) :
        (∑ b : Bool, (change29 (k, b) / 2) * max (-y - place29 (k, b)) 0 ^ 2) +
          (∑ b : Bool, (change29 (k, b) / 2) * max (y - place29 (k, b)) 0 ^ 2) =
        (-(alpha29 k : ℝ) / 10000) * y ^ 2 +
          (-(alpha29 k : ℝ) / 10000) * ((placeNum29 k : ℝ) / 4) ^ 2 := by
      simp only [Fintype.sum_bool, change29, changeNum29, place29, Bool.false_eq_true,
        ite_true, ite_false, Int.cast_neg]
      set p : ℝ := (placeNum29 k : ℝ) / 4
      have hm1 : max (-y - p) 0 ^ 2 = (y + p) ^ 2 - max (y + p) 0 ^ 2 := by
        have hm := mirror_square (y + p)
        rw [show -(y + p) = -y - p by ring] at hm
        exact hm
      have hm2 : max (-y - -p) 0 ^ 2 = (y - p) ^ 2 - max (y - p) 0 ^ 2 := by
        have hm := mirror_square (y - p)
        rw [show -(y - p) = -y - -p by ring] at hm
        exact hm
      rw [hm1, hm2, sub_neg_eq_add]
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * y ^ 2) = 0 := by
      have he : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * y ^ 2) =
          (-y ^ 2 / 10000) * ∑ k : Fin 30, (alpha29 k : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [he, alpha29_sum_real, mul_zero]
    have h2 : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * ((placeNum29 k : ℝ) / 4) ^ 2) = 0 := by
      have he : (∑ k : Fin 30, -(alpha29 k : ℝ) / 10000 * ((placeNum29 k : ℝ) / 4) ^ 2) =
          (-1 / 10000 : ℝ) * ∑ k : Fin 30, (alpha29 k : ℝ) * ((placeNum29 k : ℝ) / 4) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [he, alpha29_place_sq_sum_real, mul_zero]
    rw [h1, h2, zero_add]
  linarith

theorem B29_hinges (y : ℝ) :
    B29 y = ∑ i : Jump29, (change29 i / 2) * max (y - place29 i) 0 ^ 2 := by
  change B29 y = hingeSum29 y
  unfold B29
  by_cases h : y ≤ 0
  · rw [ite_eq_left h, ← hingeSum29_nonneg (neg_nonneg.mpr h), hingeSum29_odd, neg_neg]
  · rw [ite_eq_right h, ← hingeSum29_nonneg (le_of_not_ge h)]

theorem B29_odd (y : ℝ) : B29 (-y) = -B29 y := by
  rw [B29_hinges, B29_hinges]
  exact hingeSum29_odd y

theorem B29_hinges_rev (y : ℝ) :
    B29 y = ∑ i : Jump29, (-change29 i / 2) * max (place29 i - y) 0 ^ 2 := by
  rw [← neg_neg (B29 y), ← B29_odd, B29_hinges]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool, change29, place29, Bool.false_eq_true, ite_true, ite_false]
  rw [show -y - -((placeNum29 k : ℝ) / 4) = (placeNum29 k : ℝ) / 4 - y by ring,
    show -y - (placeNum29 k : ℝ) / 4 = -((placeNum29 k : ℝ) / 4) - y by ring]
  ring

theorem place29_range (i : Jump29) : -15 ≤ place29 i ∧ place29 i ≤ 15 := by
  rcases i with ⟨k, b⟩
  have hk1 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg _
  have hk2 : (k.val : ℝ) ≤ 29 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hp0 : (0 : ℝ) ≤ (placeNum29 k : ℝ) / 4 := by
    simp only [placeNum29]
    push_cast
    linarith
  have hp15 : (placeNum29 k : ℝ) / 4 ≤ 15 := by
    simp only [placeNum29]
    push_cast
    linarith
  cases b
  · simp only [place29, Bool.false_eq_true, ite_false]
    exact ⟨by linarith, by linarith⟩
  · simp only [place29, ite_true]
    exact ⟨by linarith, hp15⟩

theorem B29_right {y : ℝ} (hy : 15 ≤ y) : B29 y = 0 := by
  rw [B29_hinges_rev]
  apply Finset.sum_eq_zero
  intro i _
  have hle : place29 i - y ≤ 0 := by linarith [(place29_range i).2]
  simp [max_eq_right hle]

theorem B29_left {y : ℝ} (hy : y ≤ -15) : B29 y = 0 := by
  have h := B29_right (y := -y) (by linarith)
  rwa [B29_odd, neg_eq_zero] at h

theorem B29_support : Function.support B29 ⊆ Set.Icc (-15 : ℝ) 15 := by
  intro x hx
  change B29 x ≠ 0 at hx
  exact ⟨by by_contra! h; exact hx (B29_left h.le),
    by by_contra! h; exact hx (B29_right h.le)⟩

theorem g29_odd (t : ℝ) : g29 (1 - t) = -g29 t := by
  rw [g29_eq_physical]
  simp only [AquilaSpline.Fit.physical]
  rw [show (1 - t - 1 / 2) / eps = -((t - 1 / 2) / eps) by ring, B29_odd]
  ring

theorem g29_support_tight :
    Function.support g29 ⊆
      Set.Icc (1 / 2 - 15 * AquilaSpline.Fit.eps) (1 / 2 + 15 * AquilaSpline.Fit.eps) := by
  rw [g29_eq_physical]
  intro x hx
  change eps * B29 ((x - 1 / 2) / eps) ≠ 0 at hx
  have hb : B29 ((x - 1 / 2) / eps) ≠ 0 := right_ne_zero_of_mul hx
  have hs := B29_support hb
  constructor
  · have := hs.1
    unfold eps at this ⊢
    linarith
  · have := hs.2
    unfold eps at this ⊢
    linarith

def B1_29 (x : ℝ) : ℝ := ∑ i : Jump29, change29 i * max (x - place29 i) 0

def B2_29 (x : ℝ) : ℝ := ∑ i : Jump29, change29 i * (if place29 i < x then 1 else 0)

theorem B1_29_rev (x : ℝ) : B1_29 x = ∑ i : Jump29, change29 i * max (place29 i - x) 0 := by
  have hl (a : ℝ) : max (x - a) 0 = max (a - x) 0 + (x - a) := by
    rcases le_total x a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold B1_29
  simp_rw [hl, mul_add, mul_sub]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    change29_sum, change29_place_sum]
  ring

theorem B2_29_rev (x : ℝ) :
    B2_29 x = ∑ i : Jump29, -change29 i * (if x ≤ place29 i then 1 else 0) := by
  have hl (a : ℝ) : (if a < x then 1 else 0 : ℝ) = 1 - (if x ≤ a then 1 else 0) := by
    rcases lt_or_ge a x with h | h
    · simp [h, h.not_ge]
    · simp [h, h.not_gt]
  unfold B2_29
  simp_rw [hl, mul_sub, mul_one, neg_mul]
  rw [Finset.sum_sub_distrib, change29_sum, Finset.sum_neg_distrib, zero_sub]

theorem B1_29_support : Function.support B1_29 ⊆ Set.Icc (-15 : ℝ) 15 := by
  intro x hx
  change B1_29 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold B1_29
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr (h.le.trans (place29_range i).1)), mul_zero]
  · by_contra! h
    apply hx
    rw [B1_29_rev]
    apply Finset.sum_eq_zero
    intro i _
    rw [max_eq_right (sub_nonpos.mpr ((place29_range i).2.trans h.le)), mul_zero]

theorem B2_29_support : Function.support B2_29 ⊆ Set.Icc (-15 : ℝ) 15 := by
  intro x hx
  change B2_29 x ≠ 0 at hx
  constructor
  · by_contra! h
    apply hx
    unfold B2_29
    apply Finset.sum_eq_zero
    intro i _
    simp [not_lt.mpr (h.le.trans (place29_range i).1)]
  · by_contra! h
    apply hx
    rw [B2_29_rev]
    apply Finset.sum_eq_zero
    intro i _
    simp [not_le.mpr ((place29_range i).2.trans_lt h)]

theorem B29_continuous : Continuous B29 := by
  rw [show B29 = _ from funext B29_hinges]
  fun_prop

theorem B1_29_continuous : Continuous B1_29 := by
  unfold B1_29
  fun_prop

def variationNumber29 : ℝ := ∑ i : Jump29, |change29 i|

theorem variationNumber29_value : variationNumber29 = 21856 / 10000 := by
  unfold variationNumber29
  rw [Fintype.sum_prod_type]
  have h : (∑ k : Fin 30, ∑ b : Bool, |change29 (k, b)|) =
      2 * ((∑ k : Fin 30, |changeNum29 k| : ℤ) : ℝ) / 10000 := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Fintype.sum_bool, change29, abs_div]
    norm_num
    ring
  rw [h, changeNum29_abs_sum]
  norm_num

theorem B29_bounded : AquilaSpline.boundedField B29 :=
  ⟨B29_continuous.measurable, by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B29_support).exists_bound_of_continuous
        B29_continuous⟩

theorem B1_29_bounded : AquilaSpline.boundedField B1_29 :=
  ⟨B1_29_continuous.measurable, by
    simpa only [Real.norm_eq_abs] using
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B1_29_support).exists_bound_of_continuous
        B1_29_continuous⟩

theorem B2_29_bounded : AquilaSpline.boundedField B2_29 := by
  refine ⟨?_, variationNumber29, fun x => ?_⟩
  · unfold B2_29
    exact Finset.measurable_sum _ (fun i _ => measurable_const.mul
      (Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const))
  · unfold B2_29 variationNumber29
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    by_cases h : place29 i < x <;> simp [h]

theorem B29_deriv (x : ℝ) : HasDerivAt B29 (B1_29 x) x := by
  rw [show B29 = _ from funext B29_hinges]
  unfold B1_29
  apply HasDerivAt.fun_sum
  intro i _
  have h := ((squareHinge_pair (place29 i)).slope x).const_mul (change29 i / 2)
  convert h using 1
  · rfl
  change change29 i * max (x - place29 i) 0 = change29 i / 2 * (2 * max (x - place29 i) 0)
  ring

theorem B29_integral (x y : ℝ) : B29 y - B29 x = ∫ t in x..y, B1_29 t :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => B29_deriv z)
    (B1_29_continuous.intervalIntegrable _ _)).symm

theorem B1_29_integral (x y : ℝ) : B1_29 y - B1_29 x = ∫ t in x..y, B2_29 t := by
  have hterm (i : Jump29) :
      IntervalIntegrable (fun t => change29 i * (if place29 i < t then 1 else 0 : ℝ)) volume x y := by
    have hb : boundedField (fun t => if place29 i < t then 1 else 0) := by
      refine ⟨Measurable.ite (measurableSet_lt measurable_const measurable_id)
        measurable_const measurable_const, 1, fun t => ?_⟩
      by_cases h : place29 i < t <;> simp [h]
    exact (hb.interval _ _).const_mul _
  unfold B1_29 B2_29
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum (fun i _ => hterm i)]
  apply Finset.sum_congr rfl
  intro i _
  have hh := (squareHinge_pair (place29 i)).slope_sub x y
  have he : hingeField (place29 i) = fun t => 2 * (if place29 i < t then 1 else 0 : ℝ) := by
    funext t
    by_cases h : place29 i < t <;> simp [hingeField, h]
  rw [he, intervalIntegral.integral_const_mul] at hh
  rw [intervalIntegral.integral_const_mul]
  simp only [hingeSlope] at hh
  nlinarith [congrArg (fun c : ℝ => (change29 i / 2) * c) hh]

private theorem hasDerivAt_scale_shift {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (x : ℝ) :
    HasDerivAt (fun z : ℝ => (1 / 5000 : ℝ) * f (5000 * (z - 1 / 2))) (f' (5000 * (x - 1 / 2))) x := by
  have hh : HasDerivAt (fun z : ℝ => 5000 * (z - 1 / 2)) 5000 x := by
    simpa using (((hasDerivAt_id x).sub_const (1 / 2 : ℝ)).const_mul (5000 : ℝ))
  have hc : HasDerivAt (fun z : ℝ => f (5000 * (z - 1 / 2)))
      (f' (5000 * (x - 1 / 2)) * 5000) x :=
    HasDerivAt.comp x (hf (5000 * (x - 1 / 2))) hh
  have hd : HasDerivAt (fun z : ℝ => (1 / 5000 : ℝ) * f (5000 * (z - 1 / 2)))
      ((1 / 5000 : ℝ) * (f' (5000 * (x - 1 / 2)) * 5000)) x :=
    hc.const_mul (1 / 5000 : ℝ)
  have hmul : (1 / 5000 : ℝ) * (f' (5000 * (x - 1 / 2)) * 5000) = f' (5000 * (x - 1 / 2)) := by
    ring
  rwa [hmul] at hd

theorem g29_pair :
    AquilaSpline.primitivePair g29
      (fun x => B1_29 (5000 * (x - 1 / 2)))
      (fun x => 5000 * B2_29 (5000 * (x - 1 / 2))) := by
  obtain ⟨hm, C, hC⟩ := B2_29_bounded
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨measurable_const.mul
        (hm.comp (measurable_const.mul (measurable_id.sub measurable_const))),
      5000 * C, fun x => ?_⟩
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5000)]
    exact mul_le_mul_of_nonneg_left (hC _) (by norm_num)
  · intro x
    rw [g29_eq_physical]
    have hfun : AquilaSpline.Fit.physical B29 = fun z : ℝ => (1 / 5000 : ℝ) * B29 (5000 * (z - 1 / 2)) := by
      funext z
      unfold AquilaSpline.Fit.physical eps
      congr 1
      ring_nf
    rw [hfun]
    exact hasDerivAt_scale_shift B29_deriv x
  · intro x y
    have hrewrite : (fun t : ℝ => 5000 * B2_29 (5000 * (t - 1 / 2))) =
        fun t : ℝ => 5000 * B2_29 (5000 * t - 2500) := by
      funext t
      congr 2
      ring
    rw [hrewrite, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_sub B2_29 (by norm_num : (5000 : ℝ) ≠ 0),
      ← B1_29_integral]
    simp only [smul_eq_mul]
    have hx : 5000 * x - 2500 = 5000 * (x - 1 / 2) := by ring
    have hy : 5000 * y - 2500 = 5000 * (y - 1 / 2) := by ring
    rw [hx, hy]
    ring

theorem g29_contDiff : ContDiff ℝ 1 g29 := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (g29_pair.slope x).differentiableAt, ?_⟩
  rw [show deriv g29 = fun x => B1_29 (5000 * (x - 1 / 2)) from
    funext fun x => (g29_pair.slope x).deriv]
  exact B1_29_continuous.comp (by fun_prop)

/-! ### L2 vectors, correlations, orbit slopes, and curvature bounds -/

theorem B29_memLp : MeasureTheory.MemLp B29 2 :=
  B29_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B29_support)

theorem B1_29_memLp : MeasureTheory.MemLp B1_29 2 :=
  B1_29_continuous.memLp_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B1_29_support)

theorem B2_29_memLp : MeasureTheory.MemLp B2_29 2 := by
  obtain ⟨hm, C, hC⟩ := B2_29_bounded
  exact (HasCompactSupport.of_support_subset_isCompact isCompact_Icc B2_29_support).memLp_of_bound
    hm.aestronglyMeasurable C (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hC x))

def B29vec : AquilaSpline.RealL2 := B29_memLp.toLp B29

def B1_29vec : AquilaSpline.RealL2 := B1_29_memLp.toLp B1_29

def B2_29vec : AquilaSpline.RealL2 := B2_29_memLp.toLp B2_29

theorem corr_B29 (t : ℝ) :
    AquilaSpline.corrReal B29 t =
      ∑ i : Jump29, ∑ j : Jump29,
        -(change29 i * change29 j) * max (place29 j - place29 i - t) 0 ^ 5 / 120 :=
  AquilaSpline.quadratic_corr _ place29 change29 B29 B29_hinges B29_hinges_rev t

theorem corr_B1_29 (t : ℝ) :
    AquilaSpline.corrReal B1_29 t =
      ∑ i : Jump29, ∑ j : Jump29,
        (change29 i * change29 j) * max (place29 j - place29 i - t) 0 ^ 3 / 6 :=
  AquilaSpline.affine_corr _ place29 change29 B1_29
    (fun x => by simp [B1_29]) (fun x => by simpa using B1_29_rev x) t

theorem corr_B2_29 (t : ℝ) :
    AquilaSpline.corrReal B2_29 t =
      ∑ i : Jump29, ∑ j : Jump29,
        -(change29 i * change29 j) * max (place29 j - place29 i - t) 0 :=
  AquilaSpline.step_corr _ place29 change29 B2_29 (fun _ => rfl) B2_29_rev t

theorem B29_orbit : AquilaSpline.orbitSlope B29vec B1_29vec :=
  translation_deriv B29_memLp B1_29_memLp B1_29_bounded B29_integral

theorem B1_29_orbit : AquilaSpline.orbitSlope B1_29vec B2_29vec :=
  translation_deriv B1_29_memLp B2_29_memLp B2_29_bounded B1_29_integral

def signedPlace29 (i : Jump29) : ℤ :=
  if i.2 then placeNum29 i.1 else -(placeNum29 i.1)

def jumpNum29 (i : Jump29) : ℤ := changeNum29 i.1

def gramNumerator29 (q : ℕ) (D t : ℤ) : ℤ :=
  ∑ i : Jump29, ∑ j : Jump29,
    jumpNum29 i * jumpNum29 j * max ((signedPlace29 j - signedPlace29 i) * D - 4 * t) 0 ^ q

private theorem signedPlace29_cast (i : Jump29) : (signedPlace29 i : ℝ) = 4 * place29 i := by
  rcases i with ⟨k, b⟩
  cases b <;> simp [signedPlace29, place29] <;> ring

private theorem jumpNum29_cast (i : Jump29) : (jumpNum29 i : ℝ) = 10000 * change29 i := by
  simp [jumpNum29, change29]
  ring

private theorem gram29_cast (q : ℕ) {D : ℤ} (hD : 0 < D) (t : ℤ) :
    (gramNumerator29 q D t : ℝ) = 10000 ^ 2 * (4 * D : ℝ) ^ q *
      ∑ i : Jump29, ∑ j : Jump29,
        change29 i * change29 j * max (place29 j - place29 i - (t : ℝ) / D) 0 ^ q := by
  unfold gramNumerator29
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hD' : (0 : ℝ) < D := Int.cast_pos.mpr hD
  simp only [signedPlace29_cast, jumpNum29_cast]
  rw [show (4 * place29 j - 4 * place29 i) * D - 4 * t =
      (place29 j - place29 i - (t : ℝ) / D) * (4 * D) by field_simp,
    positive_part_scale (by positivity), mul_pow]
  ring

theorem corr_B29_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    AquilaSpline.corrReal B29 ((t : ℝ) / D) =
      -(gramNumerator29 5 D t : ℝ) / (120 * 10000 ^ 2 * (4 * D) ^ 5) := by
  have hd : (D : ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_B29, gram29_cast 5 hD]
  have hsum :
      (∑ i : Jump29, ∑ j : Jump29,
          -(change29 i * change29 j) * max (place29 j - place29 i - (t : ℝ) / D) 0 ^ 5 / 120) =
        (-1 / 120 : ℝ) * ∑ i : Jump29, ∑ j : Jump29,
          change29 i * change29 j * max (place29 j - place29 i - (t : ℝ) / D) 0 ^ 5 := by
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  set S : ℝ := ∑ i : Jump29, ∑ j : Jump29,
    change29 i * change29 j * max (place29 j - place29 i - (t : ℝ) / D) 0 ^ 5
  field_simp

theorem corr_B2_29_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    AquilaSpline.corrReal B2_29 ((t : ℝ) / D) =
      -(gramNumerator29 1 D t : ℝ) / (10000 ^ 2 * (4 * D)) := by
  have hd : (D : ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_B2_29, gram29_cast 1 hD, pow_one]
  have hsum :
      (∑ i : Jump29, ∑ j : Jump29,
          -(change29 i * change29 j) * max (place29 j - place29 i - (t : ℝ) / D) 0) =
        -(∑ i : Jump29, ∑ j : Jump29,
          change29 i * change29 j * max (place29 j - place29 i - (t : ℝ) / D) 0 ^ 1) := by
    simp_rw [pow_one, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  simp only [pow_one]
  set S : ℝ := ∑ i : Jump29, ∑ j : Jump29,
    change29 i * change29 j * max (place29 j - place29 i - (t : ℝ) / D) 0
  field_simp

private def gramCurvZero29 : ℤ :=
  ∑ k : Fin 30, ∑ l : Fin 30,
    changeNum29 k * changeNum29 l * (2 * max (placeNum29 k) (placeNum29 l))

private theorem gramCurvZero29_value : gramCurvZero29 = -370365128 := by decide +kernel

private theorem four_max_sum {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (b - a) 0 + max (-b - a) 0 + max (b + a) 0 + max (-b + a) 0 = 2 * max a b := by
  omega

private theorem gramNumerator29_one_zero : gramNumerator29 1 1 0 = gramCurvZero29 := by
  unfold gramNumerator29 gramCurvZero29
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Fintype.sum_bool, jumpNum29, signedPlace29, Bool.false_eq_true,
    ite_true, ite_false, mul_one, mul_zero, sub_zero, pow_one]
  have hk : 0 ≤ placeNum29 k := by unfold placeNum29; omega
  have hl : 0 ≤ placeNum29 l := by unfold placeNum29; omega
  have h4 := four_max_sum hk hl
  have hrew :
      changeNum29 k * changeNum29 l * max (placeNum29 l - placeNum29 k) 0 +
      changeNum29 k * changeNum29 l * max (-placeNum29 l - placeNum29 k) 0 +
      (changeNum29 k * changeNum29 l * max (placeNum29 l - -placeNum29 k) 0 +
      changeNum29 k * changeNum29 l * max (-placeNum29 l - -placeNum29 k) 0) =
      changeNum29 k * changeNum29 l *
        (max (placeNum29 l - placeNum29 k) 0 + max (-placeNum29 l - placeNum29 k) 0 +
          max (placeNum29 l + placeNum29 k) 0 + max (-placeNum29 l + placeNum29 k) 0) := by
    rw [sub_neg_eq_add, sub_neg_eq_add]
    ring
  rw [hrew, h4]

theorem B2_29vec_bound : ‖B2_29vec‖ ≤ 962244 / 1000000 := by
  have h := norm_sq_toLp_corr B2_29_memLp
  change ‖B2_29vec‖ ^ 2 = AquilaSpline.corrReal B2_29 0 at h
  have ht := corr_B2_29_integer (D := 1) (by decide) 0
  rw [gramNumerator29_one_zero, gramCurvZero29_value] at ht
  norm_num at ht
  rw [ht] at h
  nlinarith only [h, norm_nonneg B2_29vec]

private theorem curvature29_corr (t : ℝ) (ht : 0 ≤ t) :
    2 * (AquilaSpline.corrReal B2_29 0 - AquilaSpline.corrReal B2_29 t) ≤
      variationNumber29 ^ 2 * t := by
  have h : 2 * (AquilaSpline.corrReal B2_29 0 - AquilaSpline.corrReal B2_29 t) =
      2 * AquilaSpline.corrReal B2_29 0 - AquilaSpline.corrReal B2_29 t -
        AquilaSpline.corrReal B2_29 (-t) := by
    rw [corr_neg]
    ring
  rw [h, corr_B2_29, corr_B2_29, corr_B2_29]
  simp only [sub_zero, sub_neg_eq_add]
  unfold variationNumber29
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  let d := place29 j - place29 i
  let k := max (d - t) 0 + max (d + t) 0 - 2 * max d 0
  obtain ⟨hk, ht'⟩ := tent_bound d t ht
  change _ ≤ |change29 i| * |change29 j| * t
  calc
    _ = (change29 i * change29 j) * k := by dsimp [k, d]; ring
    _ ≤ |change29 i * change29 j| * k := mul_le_mul_of_nonneg_right (le_abs_self _) hk
    _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ht' (by positivity)

theorem curvature29_diff_nonneg (t : ℝ) (ht : 0 ≤ t) :
    ‖AquilaSpline.diffL t B2_29vec‖ ≤ variationNumber29 * Real.sqrt t := by
  have hv : 0 ≤ variationNumber29 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have h := norm_sq_toLp_corr (memLp_step B2_29_memLp t)
  rw [← diffL_eq_step B2_29_memLp, corr_step_zero B2_29_memLp] at h
  change ‖diffL t B2_29vec‖ ^ 2 = _ at h
  have hc := curvature29_corr t ht
  have hh : (variationNumber29 * Real.sqrt t) ^ 2 = variationNumber29 ^ 2 * t := by
    rw [mul_pow, Real.sq_sqrt ht]
  nlinarith only [h, hc, hh, mul_nonneg hv (Real.sqrt_nonneg t), norm_nonneg (diffL t B2_29vec)]

theorem curvature29_exchange (a b : ℝ) :
    ‖AquilaSpline.translateL a B2_29vec - AquilaSpline.translateL b B2_29vec‖ ≤
      variationNumber29 * Real.sqrt |a - b| := by
  wlog h : a ≤ b generalizing a b
  · rw [norm_sub_rev, abs_sub_comm]
    exact this b a (le_of_not_ge h)
  have he : translateL a B2_29vec - translateL b B2_29vec =
      translateL a (diffL (b - a) B2_29vec) := by
    rw [diffL, map_sub, ← translateL_add]
    rw [show a + (b - a) = b by ring]
  rw [he, translateL_norm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  exact curvature29_diff_nonneg _ (sub_nonneg.mpr h)

/-! ### Spectral integrability and mesh/outer bounds for B29 -/

private theorem one29_value_meas (s : ℝ) :
    Measurable (fun x => spectralSize s (stepDiff x B29) / x) := by
  apply Measurable.div _ measurable_id
  apply spectralSize_measurable measurable_const
  exact (B29_continuous.measurable.comp measurable_snd).sub
    (B29_continuous.measurable.comp (measurable_snd.add measurable_fst))

private theorem two29_value_meas :
    Measurable (fun p : ℝ × ℝ => spectralSize p.1 (stepDiff p.2 (stepDiff p.1 B29)) / p.2) :=
  double_value_meas B29_continuous.measurable

theorem oneField29_integrable :
    MeasureTheory.IntegrableOn
      (fun x => AquilaSpline.Fit.spectralSize (7 / 2) (AquilaSpline.stepDiff x B29) / x)
      (Set.Ioo 0 (7 / 2)) := by
  apply (integrable_const (5 * ‖B1_29vec‖)).mono' (one29_value_meas (7 / 2)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  have hs := spectralSize_easy (by norm_num : (0 : ℝ) ≤ 7 / 2) (by norm_num : (7 / 2 : ℝ) ≤ 5)
    (B29_bounded.step x) (memLp_step B29_memLp x)
  rw [← diffL_eq_step B29_memLp] at hs
  change spectralSize (7 / 2) (stepDiff x B29) ≤ 5 * ‖diffL x B29vec‖ at hs
  have h := orbitSlope_difference_bound B29_orbit x
  rw [abs_of_nonneg hx.1.le] at h
  rw [Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (show 0 ≤ spectralSize _ _ from Real.sqrt_nonneg _) hx.1.le)]
  apply (div_le_iff₀ hx.1).mpr
  linarith only [hs, h]

private theorem two29_mark_estimate {s x : ℝ} (hs : 0 < s) (hs' : s ≤ 5) (hx : 0 < x) :
    spectralSize s (stepDiff x (stepDiff s B29)) / x ≤ 5 * s * ‖B2_29vec‖ := by
  have hh := spectralSize_easy hs.le hs' ((B29_bounded.step s).step x)
    (memLp_step (memLp_step B29_memLp s) x)
  rw [← diffL_eq_step (memLp_step B29_memLp s), ← diffL_eq_step B29_memLp] at hh
  change spectralSize s (stepDiff x (stepDiff s B29)) ≤ 5 * ‖diffL x (diffL s B29vec)‖ at hh
  have h := orbit_double_difference B29_orbit B1_29_orbit x s
  rw [abs_of_nonneg hs.le, abs_of_nonneg hx.le] at h
  apply (div_le_iff₀ hx).mpr
  nlinarith only [hh, h]

theorem twoField29_integrable :
    ∀ s ∈ Set.Ioo (0 : ℝ) (7 / 2),
      MeasureTheory.IntegrableOn
        (fun x => AquilaSpline.Fit.spectralSize s
          (AquilaSpline.stepDiff x (AquilaSpline.stepDiff s B29)) / x)
        (Set.Ioo 0 s) := by
  intro s hs
  apply (integrable_const (5 * s * ‖B2_29vec‖)).mono'
    (two29_value_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  change ‖spectralSize s (stepDiff x (stepDiff s B29)) / x‖ ≤ _
  rw [Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (show 0 ≤ spectralSize _ _ from Real.sqrt_nonneg _) hx.1.le)]
  exact two29_mark_estimate hs.1 (by linarith [hs.2]) hx.1

private theorem integrated_two29_measurable :
    Measurable (fun s =>
      ∫ x in Set.Ioo (0 : ℝ) s, spectralSize s (stepDiff x (stepDiff s B29)) / x) := by
  let U : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1}
  have hm : MeasurableSet U :=
    (measurableSet_lt (measurable_const (a := (0 : ℝ))) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have h := (two29_value_meas.indicator hm).stronglyMeasurable.integral_prod_right'
    (ν := (volume : Measure ℝ)) |>.measurable
  convert h using 1
  funext s
  rw [← integral_indicator measurableSet_Ioo]
  congr 1

theorem lastField29_integrable :
    MeasureTheory.IntegrableOn
      (fun s => s ^ (-(17 / 12) : ℝ) / s *
        ∫ x in Set.Ioo 0 s, AquilaSpline.Fit.spectralSize s
          (AquilaSpline.stepDiff x (AquilaSpline.stepDiff s B29)) / x)
      (Set.Ioo 0 (7 / 2)) := by
  have hi : IntegrableOn (fun s : ℝ => s ^ (-(5 / 12) : ℝ)) (Ioo 0 (7 / 2)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 7 / 2)).mpr (by norm_num)
  apply (hi.const_mul (5 * ‖B2_29vec‖)).mono'
    (((measurable_id.pow_const (-(17 / 12) : ℝ)).div measurable_id).mul
      integrated_two29_measurable).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
  let g := fun x => spectralSize s (stepDiff x (stepDiff s B29)) / x
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 s)] g :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => div_nonneg (Real.sqrt_nonneg _) hx.1.le)
  have hG : (∫ x in Ioo 0 s, g x) ≤ (5 * s * ‖B2_29vec‖) * s := by
    calc
      _ ≤ ∫ _ : ℝ in Ioo 0 s, 5 * s * ‖B2_29vec‖ :=
        integral_mono_of_nonneg hn (integrable_const _)
          ((ae_restrict_mem measurableSet_Ioo).mono
            (fun x hx => two29_mark_estimate hs.1 (by linarith [hs.2]) hx.1))
      _ = _ := by simp [Measure.real, Real.volume_Ioo, hs.1.le, smul_eq_mul, mul_comm]
  have hp := Real.rpow_pos_of_pos hs.1 (-(17 / 12) : ℝ)
  have hd := (div_pos hp hs.1).le
  change ‖s ^ (-(17 / 12) : ℝ) / s * (∫ x in Ioo 0 s, g x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hd (integral_nonneg_of_ae hn))]
  calc
    _ ≤ (s ^ (-(17 / 12) : ℝ) / s) * ((5 * s * ‖B2_29vec‖) * s) := mul_le_mul_of_nonneg_left hG hd
    _ = 5 * ‖B2_29vec‖ * (s ^ (-(17 / 12) : ℝ) * s) := by field_simp [hs.1.ne']
    _ = _ := by rw [← Real.rpow_add_one hs.1.ne']; norm_num

def innerNodes29 (n : ℕ) (l h s : ℝ) :=
  AquilaSpline.Mesh.hatSum n
    (fun j => AquilaSpline.Fit.nodeSize l h
      (AquilaSpline.diffL (s * (j : ℝ) / ((n : ℝ) + 1)) (AquilaSpline.diffL s B29vec)))

def oneNodes29 (n : ℕ) (s : ℝ) :=
  AquilaSpline.Mesh.hatSum n
    (fun j => AquilaSpline.Fit.nodeSize s s
      (AquilaSpline.diffL (s * (j : ℝ) / ((n : ℝ) + 1)) B29vec))

def innerLoss29 (n : ℕ) (h : ℝ) :=
  AquilaSpline.Fit.nodeOp h * h ^ 2 *
    min (2 * ‖B2_29vec‖) (variationNumber29 * Real.sqrt h) * AquilaSpline.Mesh.hatLoss n

def outerLoss29 (n : ℕ) (l h : ℝ) :=
  AquilaSpline.Fit.nodeOp h * ‖B2_29vec‖ * (h - l) ^ 2 / 8 *
    AquilaSpline.Mesh.hatSum n
      (fun j => 1 + (AquilaSpline.Fit.nodeFrac n j) ^ 2 +
        (1 + AquilaSpline.Fit.nodeFrac n j) ^ 2)

def twoInner29 (s : ℝ) :=
  ∫ x in Set.Ioo (0 : ℝ) s,
    AquilaSpline.Fit.spectralSize s (AquilaSpline.stepDiff x (AquilaSpline.stepDiff s B29)) / x

theorem innerNodes29_nonneg (n : ℕ) (l h s : ℝ) : 0 ≤ innerNodes29 n l h s :=
  Mesh.hatSum_nonneg _ (fun _ => nodeSize_nonneg _ _ _)

theorem outerLoss29_nonneg (n : ℕ) (l h : ℝ) : 0 ≤ outerLoss29 n l h := by
  have hw := Mesh.hatSum_nonneg n
    (V := fun j => 1 + (nodeFrac n j) ^ 2 + (1 + nodeFrac n j) ^ 2) (fun _ => by positivity)
  unfold outerLoss29 nodeOp
  positivity

theorem innerLoss29_nonneg (n : ℕ) (h : ℝ) : 0 ≤ innerLoss29 n h := by
  have hv : 0 ≤ variationNumber29 := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have ht := Mesh.hatLoss_nonneg n
  unfold innerLoss29 nodeOp
  positivity

theorem twoInner29_nonneg {s : ℝ} : 0 ≤ twoInner29 s :=
  integral_nonneg_of_ae
    ((ae_restrict_mem measurableSet_Ioo).mono (fun _ hx => div_nonneg (Real.sqrt_nonneg _) hx.1.le))

private theorem B29_upperCap : ∃ R : ℝ, ∀ x, R ≤ x → B29 x = 0 :=
  ⟨15, fun _ h => B29_right h⟩

theorem nodeTwo29_scale {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) (x : ℝ) :
    spectralSize s (stepDiff x (stepDiff s B29)) ≤
      (s / l) ^ (3 / 4 : ℝ) * nodeSize l h (diffL x (diffL s B29vec)) := by
  have H := nodeSize_scale hl hls hsh ((B29_bounded.step s).step x)
    (memLp_step (memLp_step B29_memLp s) x)
    (upperCap_step (upperCap_step B29_upperCap s) x)
  simpa only [B29vec, diffL_eq_step] using H

theorem nodeOne29_exact (s x : ℝ) :
    spectralSize s (stepDiff x B29) = nodeSize s s (diffL x B29vec) := by
  rw [spectralSize_gauge _ (B29_bounded.step _) (memLp_step B29_memLp x), B29vec, diffL_eq_step]
  rfl

private theorem differenceCurvature29_le {s h : ℝ} (hs : 0 ≤ s) (hsh : s ≤ h) :
    ‖diffL s B2_29vec‖ ≤ min (2 * ‖B2_29vec‖) (variationNumber29 * Real.sqrt h) := by
  apply le_min
  · simpa [diffL, translateL_norm, two_mul] using norm_sub_le B2_29vec (translateL s B2_29vec)
  · have h := curvature29_diff_nonneg s hs
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsh)
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

private theorem nodeDouble29_derivative {l h v s : ℝ} (hh : 0 ≤ h) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    nodeSize l h (diffL v (diffL s B29vec)) ≤ v * s * nodeSize l h B2_29vec := by
  have h₀ := orbit_double_difference B29_orbit B1_29_orbit v s
  have h₁ := orbit_double_difference
    (orbitSlope_spectral B29_orbit l) (orbitSlope_spectral B1_29_orbit l) v s
  simp only [abs_of_nonneg hv, abs_of_nonneg hs] at h₀ h₁
  have hd := nodeError_nonneg hh
  apply (sq_le_sq₀ (nodeSize_nonneg _ _ _)
    (mul_nonneg (mul_nonneg hv hs) (nodeSize_nonneg _ _ _))).mp
  simp only [nodeSize, energyGauge_sq _ hd, spectral_diff, mul_pow, mul_add]
  have he₁ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h₁
  have he₀ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hv hs) (norm_nonneg _))).2 h₀
  simp only [mul_pow] at he₀ he₁
  nlinarith only [he₁, mul_le_mul_of_nonneg_left he₀ hd]

theorem oneInner29_mesh (n : ℕ) {s : ℝ} (hs : 0 < s) :
    (∫ x in Set.Ioo (0 : ℝ) s, spectralSize s (stepDiff x B29) / x) ≤
      oneNodes29 n s + nodeOp s * s ^ 2 * ‖B2_29vec‖ * Mesh.hatLoss n := by
  have H := oneDimHat (l := s) (h := s) (r := 1) n hs hs.le zero_le_one B29_orbit B1_29_orbit
    (F := fun x => spectralSize s (stepDiff x B29)) (fun _ => Real.sqrt_nonneg _)
    (fun x => by rw [one_mul, nodeOne29_exact])
  simpa only [one_mul, oneNodes29] using H

theorem spectralOne29_mesh (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) (7 / 2),
        AquilaSpline.Fit.spectralSize (7 / 2) (AquilaSpline.stepDiff x B29) / x) ≤
      oneNodes29 n (7 / 2) +
        AquilaSpline.Fit.nodeOp (7 / 2) * (7 / 2) ^ 2 * ‖B2_29vec‖ * AquilaSpline.Mesh.hatLoss n :=
  oneInner29_mesh n (by norm_num : (0 : ℝ) < 7 / 2)

private theorem twoInner29_mesh (n : ℕ) {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    twoInner29 s ≤ (s / l) ^ (3 / 4 : ℝ) * (innerNodes29 n l h s + innerLoss29 n h) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  have hr := Real.rpow_nonneg (div_nonneg hs.le hl.le) (3 / 4 : ℝ)
  have H := oneDimHat n hs hh hr (orbitSlope_diff B29_orbit s) (orbitSlope_diff B1_29_orbit s)
    (F := fun x => spectralSize s (stepDiff x (stepDiff s B29))) (fun _ => Real.sqrt_nonneg _)
    (nodeTwo29_scale hl hls hsh)
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hr
  apply add_le_add le_rfl
  unfold innerLoss29
  apply mul_le_mul_of_nonneg_right _ (Mesh.hatLoss_nonneg n)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le hh).2 hsh) (Real.sqrt_nonneg _))
    (differenceCurvature29_le hs.le hsh) (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

private theorem innerNodes29_chord (n : ℕ) {l h v : ℝ} (hh : 0 ≤ h) (hlh : l < h)
    (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    innerNodes29 n l h (l + v * (h - l)) ≤
      (1 - v) * innerNodes29 n l h l + v * innerNodes29 n l h h + outerLoss29 n l h := by
  let V := fun (s : ℝ) (j : ℕ) =>
    nodeSize l h (diffL (s * (j : ℝ) / ((n : ℝ) + 1)) (diffL s B29vec))
  let M := fun j => 1 + (nodeFrac n j) ^ 2 + (1 + nodeFrac n j) ^ 2
  let C := nodeOp h * ‖B2_29vec‖ * (h - l) ^ 2 / 8
  have hvv : v * (1 - v) ≤ 1 / 4 := by nlinarith only [sq_nonneg (v - 1 / 2)]
  have hval (j : ℕ) : V (l + v * (h - l)) j ≤ (1 - v) * V l j + v * V h j + C * M j := by
    let b := nodeFrac n j
    obtain ⟨p, hp⟩ := orbit_double_quad B29_orbit B1_29_orbit b
    have hstep := nodeSize_chord (l := l) hh hp hlh hv
    have hP : 0 ≤ nodeOp h * ((1 + b ^ 2 + (1 + b) ^ 2) * ‖B2_29vec‖) * (h - l) ^ 2 / 2 := by
      unfold nodeOp
      positivity
    have he (s : ℝ) : s * b = s * (j : ℝ) / ((n : ℝ) + 1) := by dsimp only [b, nodeFrac]; ring
    simp only [he] at hstep
    apply hstep.trans
    change _ ≤ (1 - v) * _ + v * _ + C * M j
    apply add_le_add le_rfl
    have H := mul_le_mul_of_nonneg_left hvv hP
    dsimp only [M, C]
    change _ ≤ nodeOp h * ‖B2_29vec‖ * (h - l) ^ 2 / 8 * (1 + b ^ 2 + (1 + b) ^ 2)
    linarith only [H]
  change Mesh.hatSum n (V _) ≤ _
  apply (Mesh.hatSum_mono n (fun j _ => hval j)).trans_eq
  rw [Mesh.hatSum_add, Mesh.hatSum_add, Mesh.hatSum_mul, Mesh.hatSum_mul, Mesh.hatSum_mul]
  rfl

theorem twoOuter29_cell (n : ℕ) {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    let h := l * (1 + r)
    let e := innerLoss29 n h + outerLoss29 n l h
    (∫ s in Set.Ioo l h, AquilaSpline.Mesh.outerField twoInner29 s) ≤
      l ^ (-(17 / 12) : ℝ) * r *
        (AquilaSpline.Mesh.outerLeft (5 / 3) r * (innerNodes29 n l h l + e) +
          AquilaSpline.Mesh.outerRight (5 / 3) r * (innerNodes29 n l h h + e)) := by
  let h := l * (1 + r)
  have hlh : l < h := by dsimp [h]; nlinarith only [mul_pos hl hr]
  have he := add_nonneg (innerLoss29_nonneg n h) (outerLoss29_nonneg n l h)
  apply Mesh.outer_cell hl hr.le (add_nonneg (innerNodes29_nonneg _ _ _ _) he)
    (add_nonneg (innerNodes29_nonneg _ _ _ _) he) (fun _ _ => twoInner29_nonneg)
  intro v hv
  let s := l * (1 + r * v)
  have hls : l ≤ s := by dsimp [s]; nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le hv.1)]
  have hsh : s ≤ h := by
    dsimp [s, h]
    nlinarith only [mul_nonneg hl.le (mul_nonneg hr.le (sub_nonneg.mpr hv.2))]
  have hsp : s / l = 1 + r * v := by dsimp [s]; field_simp
  have hss : s = l + v * (h - l) := by dsimp [s, h]; ring
  have hn := innerNodes29_chord n (hl.le.trans hlh.le) hlh hv
  rw [← hss] at hn
  have H := twoInner29_mesh n hl hls hsh
  rw [hsp] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by nlinarith only [mul_nonneg hr.le hv.1]) _)
  change innerNodes29 n l h s + innerLoss29 n h ≤
    (1 - v) * (innerNodes29 n l h l + (innerLoss29 n h + outerLoss29 n l h)) +
      v * (innerNodes29 n l h h + (innerLoss29 n h + outerLoss29 n l h))
  calc
    innerNodes29 n l h s + innerLoss29 n h ≤
        ((1 - v) * innerNodes29 n l h l + v * innerNodes29 n l h h + outerLoss29 n l h) +
          innerLoss29 n h := add_le_add hn le_rfl
    _ = (1 - v) * (innerNodes29 n l h l + (innerLoss29 n h + outerLoss29 n l h)) +
        v * (innerNodes29 n l h h + (innerLoss29 n h + outerLoss29 n l h)) := by ring

private theorem twoInner29_small {l s h : ℝ} (hl : 0 < l) (hls : l ≤ s) (hsh : s ≤ h) :
    twoInner29 s ≤ (s / l) ^ (3 / 4 : ℝ) * (s ^ 2 * nodeSize l h B2_29vec) := by
  have hs := hl.trans_le hls
  have hh := hs.le.trans hsh
  let q := (s / l) ^ (3 / 4 : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg (div_nonneg hs.le hl.le) _
  calc
    _ ≤ ∫ _ : ℝ in Ioo 0 s, q * (s * nodeSize l h B2_29vec) := by
      refine integral_mono_of_nonneg ?_ (integrable_const _) ?_
      · exact (ae_restrict_mem measurableSet_Ioo).mono
          (fun _ hx => div_nonneg (Real.sqrt_nonneg _) hx.1.le)
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
        apply (div_le_iff₀ hx.1).mpr
        apply (nodeTwo29_scale hl hls hsh x).trans
        apply (mul_le_mul_of_nonneg_left
          (nodeDouble29_derivative (l := l) hh hx.1.le hs.le) hq).trans_eq
        ring
    _ = _ := by simp [Measure.real, Real.volume_Ioo, hs.le, smul_eq_mul, q]; ring

theorem twoOuter29_short {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) :
    (∫ s in Set.Ioo l (l * (1 + r)), AquilaSpline.Mesh.outerField twoInner29 s) ≤
      l ^ (7 / 12 : ℝ) * r * (1 + r / 3) * AquilaSpline.Fit.nodeSize l (l * (1 + r)) B2_29vec := by
  apply Mesh.short_cell hl hr (nodeSize_nonneg _ _ _) (fun _ _ => twoInner29_nonneg)
  intro v hv
  have hls : l ≤ l * (1 + r * v) := by nlinarith only [mul_nonneg hl.le (mul_nonneg hr hv.1)]
  have hsh : l * (1 + r * v) ≤ l * (1 + r) := by
    nlinarith only [mul_nonneg hl.le (mul_nonneg hr (sub_nonneg.mpr hv.2))]
  have H := twoInner29_small hl hls hsh
  simpa only [mul_div_cancel_left₀ _ hl.ne'] using H

theorem twoOuter29_tail_gen {z : ℝ} (hz : 0 < z) :
    (∫ s in Set.Ioo 0 z, AquilaSpline.Mesh.outerField twoInner29 s) ≤
      AquilaSpline.Fit.nodeOp z * ‖B2_29vec‖ * z ^ (7 / 12 : ℝ) / (7 / 12) := by
  apply Mesh.outer_tail hz (fun _ _ => twoInner29_nonneg)
  intro x hx
  have H := twoInner29_small hx.1 le_rfl hx.2.le
  simp only [div_self hx.1.ne', Real.one_rpow, one_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_left (nodeSize_le hz.le x B2_29vec) (sq_nonneg _))

private theorem rpow29_from_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) (hn : 0 < n)
    (h : x ^ m ≤ y ^ n) : x ^ ((m : ℝ) / n) ≤ y := by
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hx _) hy hn.ne').mp
  rw [← Real.rpow_natCast (x ^ ((m : ℝ) / n)) n, ← Real.rpow_mul hx,
    div_mul_cancel₀ _ hn', Real.rpow_natCast]
  exact h

private theorem op29_bound {h : ℝ} (hh : 0 ≤ h) (h5 : h ≤ 5) : nodeOp h ≤ 203 / 100 := by
  let c := eps * h
  have h₀ : 0 ≤ c := mul_nonneg eps_pos.le hh
  have h₁ : c ≤ 1 / 1000 := by dsimp only [c, eps]; linarith
  have hv := pow_le_pow_left₀ h₀ h₁ 3
  have hr : c ^ (3 / 4 : ℝ) ≤ 57 / 10000 := by
    apply rpow29_from_power h₀ (by norm_num) 3 4 (by decide)
    exact hv.trans (by norm_num)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num, ?_⟩
  change 4 + (1 / 500 + 20 * c ^ (3 / 4 : ℝ)) ≤ (203 / 100 : ℝ) ^ 2
  linarith only [hr]

private theorem tail29_power : (1 / 4096 : ℝ) ^ (7 / 12 : ℝ) ≤ 1 / 128 := by
  apply rpow29_from_power (by norm_num) (by norm_num) 7 12 (by decide)
  norm_num

theorem twoOuter29_tail :
    (∫ s in Set.Ioo (0 : ℝ) (1 / 4096), AquilaSpline.Mesh.outerField twoInner29 s) ≤
      (203 / 100) * (963 / 1000) * (1 / 128) / (7 / 12) := by
  apply (twoOuter29_tail_gen (by norm_num : (0 : ℝ) < 1 / 4096)).trans
  have hop : nodeOp (1 / 4096) ≤ 203 / 100 := op29_bound (by norm_num) (by norm_num)
  have hB : ‖B2_29vec‖ ≤ 963 / 1000 := B2_29vec_bound.trans (by norm_num)
  have hP : (1 / 4096 : ℝ) ^ (7 / 12 : ℝ) ≤ 1 / 128 := tail29_power
  have h0op : 0 ≤ nodeOp (1 / 4096) := Real.sqrt_nonneg _
  have h0B : 0 ≤ ‖B2_29vec‖ := norm_nonneg _
  have h0P : 0 ≤ (1 / 4096 : ℝ) ^ (7 / 12 : ℝ) := Real.rpow_nonneg (by norm_num) _
  gcongr

end WideSpline29

end
end
