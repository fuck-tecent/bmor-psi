import Mathlib

open scoped BigOperators Classical
open MeasureTheory intervalIntegral

namespace Chen1978.CertAux

/-!
# Certified Fixed-Point Interval, Logarithm, and O(1/n²) Quadrature Engine

Provides kernel-reducible fixed-point interval arithmetic (`Ival`), unnormalized
rationals (`Q`), certified `Real.log` bounds (`logPos`, `ivLog`), and O(1/n²)
secant/tangent quadrature bounds (`intLogAffTLo`, `intLogAffTHi`,
`intLogAffQuadLo`, `intLogAffQuadHi`) for `NumericCert.lean`.
-/

/-! ## Part 1: Fixed-Point Interval Arithmetic and Unnormalized Rationals -/

def FPScale : ℤ := 10000000000

lemma FPScale_pos : (0 : ℝ) < (FPScale : ℝ) := by
  unfold FPScale; norm_num

lemma FPScale_int_pos : (0 : ℤ) < FPScale := by decide

def fdiv (a b : ℤ) : ℤ := Int.ediv a b
def cdiv (a b : ℤ) : ℤ := -Int.ediv (-a) b

lemma fdiv_le {a b : ℤ} (hb : 0 < b) :
    (fdiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : a / b * b ≤ a := by
    have hm : 0 ≤ a % b := Int.emod_nonneg a (by omega)
    have hq := Int.ediv_mul_add_emod a b
    omega
  exact_mod_cast h1

lemma le_cdiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdiv a b : ℝ) := by
  have h := fdiv_le (a := -a) hb
  unfold cdiv fdiv at *
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

lemma cdiv_le_of_le_mul {a b k : ℤ} (hb : 0 < b) (h : a ≤ k * b) :
    cdiv a b ≤ k := by
  unfold cdiv
  have h1 : -k * b ≤ -a := by linarith
  have h2 : -k ≤ (-a) / b := by
    have hm := Int.ediv_mul_add_emod (-a) b
    have hr := Int.emod_lt_of_pos (-a) hb
    nlinarith
  exact neg_le.mp h2

structure Ival where
  lo : ℤ
  hi : ℤ

def Ival.mem (x : ℝ) (I : Ival) : Prop :=
  (I.lo : ℝ) / (FPScale : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (FPScale : ℝ)

def Ival.ofInt (n : ℤ) : Ival := ⟨n * FPScale, n * FPScale⟩

lemma Ival.ofInt_mem (n : ℤ) : (Ival.ofInt n).mem (n : ℝ) := by
  have hS : (FPScale : ℝ) ≠ 0 := FPScale_pos.ne'
  simp [Ival.mem, Ival.ofInt, mul_div_cancel_right₀ _ hS]

def Ival.ofRat (p q : ℤ) : Ival :=
  ⟨fdiv (p * FPScale) q, cdiv (p * FPScale) q⟩

lemma Ival.ofRat_mem {p q : ℤ} (hq : 0 < q) :
    (Ival.ofRat p q).mem ((p : ℝ) / (q : ℝ)) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have h1 := fdiv_le (a := p * FPScale) hq
  have h2 := le_cdiv (a := p * FPScale) hq
  push_cast at h1 h2
  constructor
  · rw [div_le_iff₀ hS]
    calc (fdiv (p * FPScale) q : ℝ) ≤ (p : ℝ) * (FPScale : ℝ) / (q : ℝ) := h1
      _ = (p : ℝ) / (q : ℝ) * (FPScale : ℝ) := by ring
  · rw [le_div_iff₀ hS]
    calc (p : ℝ) / (q : ℝ) * (FPScale : ℝ) = (p : ℝ) * (FPScale : ℝ) / (q : ℝ) := by ring
      _ ≤ (cdiv (p * FPScale) q : ℝ) := h2

def Ival.add (I J : Ival) : Ival := ⟨I.lo + J.lo, I.hi + J.hi⟩
def Ival.sub (I J : Ival) : Ival := ⟨I.lo - J.hi, I.hi - J.lo⟩
def Ival.neg (I : Ival) : Ival := ⟨-I.hi, -I.lo⟩

lemma Ival.add_mem {x y : ℝ} {I J : Ival} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  constructor <;> simp only [Ival.add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma Ival.sub_mem {x y : ℝ} {I J : Ival} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  constructor <;> simp only [Ival.sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma Ival.neg_mem {x : ℝ} {I : Ival} (hx : I.mem x) :
    I.neg.mem (-x) := by
  constructor <;> simp only [Ival.neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

def Ival.mul (I J : Ival) : Ival :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)) FPScale,
   cdiv (max (max p1 p2) (max p3 p4)) FPScale⟩

lemma Ival.mul_mem {x y : ℝ} {I J : Ival} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hx1 : (I.lo : ℝ) ≤ x * (FPScale : ℝ) := (div_le_iff₀ hS).mp hx.1
  have hx2 : x * (FPScale : ℝ) ≤ (I.hi : ℝ) := (le_div_iff₀ hS).mp hx.2
  have hy1 : (J.lo : ℝ) ≤ y * (FPScale : ℝ) := (div_le_iff₀ hS).mp hy.1
  have hy2 : y * (FPScale : ℝ) ≤ (J.hi : ℝ) := (le_div_iff₀ hS).mp hy.2
  have hlo : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤
      (x * (FPScale : ℝ)) * (y * (FPScale : ℝ)) := by
    have hm1 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤ (I.lo : ℝ) * (J.lo : ℝ) := by
      exact_mod_cast (min_le_left _ _).trans (min_le_left _ _)
    have hm2 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤ (I.lo : ℝ) * (J.hi : ℝ) := by
      exact_mod_cast (min_le_left _ _).trans (min_le_right _ _)
    have hm3 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤ (I.hi : ℝ) * (J.lo : ℝ) := by
      exact_mod_cast (min_le_right _ _).trans (min_le_left _ _)
    have hm4 : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) ≤ (I.hi : ℝ) * (J.hi : ℝ) := by
      exact_mod_cast (min_le_right _ _).trans (min_le_right _ _)
    set M := ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
    have hly : M ≤ (I.lo : ℝ) * (y * (FPScale : ℝ)) := by
      rcases le_or_gt 0 (I.lo : ℝ) with h | h <;> nlinarith
    have hhy : M ≤ (I.hi : ℝ) * (y * (FPScale : ℝ)) := by
      rcases le_or_gt 0 (I.hi : ℝ) with h | h <;> nlinarith
    rcases le_or_gt 0 (y * (FPScale : ℝ)) with hy0 | hy0 <;> nlinarith
  have hhi : (x * (FPScale : ℝ)) * (y * (FPScale : ℝ)) ≤
      ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
    have hm1 : (I.lo : ℝ) * (J.lo : ℝ) ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_left _ _)
    have hm2 : (I.lo : ℝ) * (J.hi : ℝ) ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_left _ _)
    have hm3 : (I.hi : ℝ) * (J.lo : ℝ) ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans (le_max_right _ _)
    have hm4 : (I.hi : ℝ) * (J.hi : ℝ) ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) := by
      exact_mod_cast (le_max_right _ _).trans (le_max_right _ _)
    set M := ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)
    have hly : (I.lo : ℝ) * (y * (FPScale : ℝ)) ≤ M := by
      rcases le_or_gt 0 (I.lo : ℝ) with h | h <;> nlinarith
    have hhy : (I.hi : ℝ) * (y * (FPScale : ℝ)) ≤ M := by
      rcases le_or_gt 0 (I.hi : ℝ) with h | h <;> nlinarith
    rcases le_or_gt 0 (y * (FPScale : ℝ)) with hy0 | hy0 <;> nlinarith
  constructor
  · have hfd := fdiv_le (a := min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) FPScale_int_pos
    rw [Ival.mul, div_le_iff₀ hS]
    have hlo' : ((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) / (FPScale : ℝ) ≤ x * y * (FPScale : ℝ) := by
      rw [div_le_iff₀ hS]; linarith
    exact hfd.trans hlo'
  · have hcd := le_cdiv (a := max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) FPScale_int_pos
    rw [Ival.mul, le_div_iff₀ hS]
    have hhi' : x * y * (FPScale : ℝ) ≤ ((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ) / (FPScale : ℝ) := by
      rw [le_div_iff₀ hS]; linarith
    exact hhi'.trans hcd

def Ival.scaleQ (I : Ival) (p q : ℤ) : Ival :=
  if 0 ≤ p then ⟨fdiv (I.lo * p) q, cdiv (I.hi * p) q⟩
  else ⟨fdiv (I.hi * p) q, cdiv (I.lo * p) q⟩

lemma Ival.scaleQ_mem {x : ℝ} {I : Ival} (hx : I.mem x) {p q : ℤ} (hq : 0 < q) :
    (I.scaleQ p q).mem (((p : ℝ) / (q : ℝ)) * x) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  by_cases hp : 0 ≤ p
  · have hpR : (0 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 := fdiv_le (a := I.lo * p) hq
    have h2 := le_cdiv (a := I.hi * p) hq
    push_cast at h1 h2
    simp only [Ival.scaleQ, hp, ↓reduceIte, Ival.mem]
    constructor
    · rw [div_le_iff₀ hS]
      calc (fdiv (I.lo * p) q : ℝ) ≤ (I.lo : ℝ) * (p : ℝ) / (q : ℝ) := h1
        _ = ((p : ℝ) / (q : ℝ)) * ((I.lo : ℝ) / (FPScale : ℝ)) * (FPScale : ℝ) := by field_simp
        _ ≤ ((p : ℝ) / (q : ℝ)) * x * (FPScale : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.1 (div_nonneg hpR hqR.le)) hS.le
    · rw [le_div_iff₀ hS]
      calc ((p : ℝ) / (q : ℝ)) * x * (FPScale : ℝ)
          ≤ ((p : ℝ) / (q : ℝ)) * ((I.hi : ℝ) / (FPScale : ℝ)) * (FPScale : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.2 (div_nonneg hpR hqR.le)) hS.le
        _ = (I.hi : ℝ) * (p : ℝ) / (q : ℝ) := by field_simp
        _ ≤ (cdiv (I.hi * p) q : ℝ) := h2
  · have hpR : (p : ℝ) ≤ 0 := by exact_mod_cast (le_of_not_ge hp)
    have h1 := fdiv_le (a := I.hi * p) hq
    have h2 := le_cdiv (a := I.lo * p) hq
    push_cast at h1 h2
    simp only [Ival.scaleQ, hp, ↓reduceIte, Ival.mem]
    have hneg : (p : ℝ) / (q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hpR hqR.le
    constructor
    · rw [div_le_iff₀ hS]
      calc (fdiv (I.hi * p) q : ℝ) ≤ (I.hi : ℝ) * (p : ℝ) / (q : ℝ) := h1
        _ = ((p : ℝ) / (q : ℝ)) * ((I.hi : ℝ) / (FPScale : ℝ)) * (FPScale : ℝ) := by field_simp
        _ ≤ ((p : ℝ) / (q : ℝ)) * x * (FPScale : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hx.2 hneg) hS.le
    · rw [le_div_iff₀ hS]
      calc ((p : ℝ) / (q : ℝ)) * x * (FPScale : ℝ)
          ≤ ((p : ℝ) / (q : ℝ)) * ((I.lo : ℝ) / (FPScale : ℝ)) * (FPScale : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hx.1 hneg) hS.le
        _ = (I.lo : ℝ) * (p : ℝ) / (q : ℝ) := by field_simp
        _ ≤ (cdiv (I.lo * p) q : ℝ) := h2

/-- Unnormalized rational `num / den` with `den > 0`. -/
structure Q where
  num : ℤ
  den : ℤ

noncomputable def Q.val (q : Q) : ℝ := (q.num : ℝ) / (q.den : ℝ)
def Q.add (a b : Q) : Q := ⟨a.num * b.den + b.num * a.den, a.den * b.den⟩
def Q.sub (a b : Q) : Q := ⟨a.num * b.den - b.num * a.den, a.den * b.den⟩
def Q.mul (a b : Q) : Q := ⟨a.num * b.num, a.den * b.den⟩
def Q.neg (a : Q) : Q := ⟨-a.num, a.den⟩
def Q.divPos (a b : Q) : Q := ⟨a.num * b.den, a.den * b.num⟩
def Q.leBool (a b : Q) : Bool := decide (a.num * b.den ≤ b.num * a.den)
def Q.max (a b : Q) : Q := if Q.leBool a b then b else a
def Q.min (a b : Q) : Q := if Q.leBool a b then a else b

lemma Q.add_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.add b).den := mul_pos ha hb
lemma Q.sub_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.sub b).den := mul_pos ha hb
lemma Q.mul_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (a.mul b).den := mul_pos ha hb
lemma Q.divPos_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.num) : 0 < (a.divPos b).den := mul_pos ha hb

lemma Q.add_val {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : (a.add b).val = a.val + b.val := by
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Q.add, Q.val, Int.cast_add, Int.cast_mul]; field_simp

lemma Q.sub_val {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : (a.sub b).val = a.val - b.val := by
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [Q.sub, Q.val, Int.cast_sub, Int.cast_mul]; field_simp

lemma Q.mul_val (a b : Q) : (a.mul b).val = a.val * b.val := by
  simp only [Q.mul, Q.val, Int.cast_mul]; ring

lemma Q.neg_val (a : Q) : a.neg.val = -a.val := by
  simp only [Q.neg, Q.val, Int.cast_neg, neg_div]

lemma Q.divPos_val {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) (hbn : 0 < b.num) :
    (a.divPos b).val = a.val / b.val := by
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hbn' : (b.num : ℝ) ≠ 0 := by exact_mod_cast hbn.ne'
  simp only [Q.divPos, Q.val, Int.cast_mul]; field_simp

lemma Q.leBool_iff {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    Q.leBool a b = true ↔ a.val ≤ b.val := by
  have haR : (0 : ℝ) < (a.den : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b.den : ℝ) := by exact_mod_cast hb
  simp only [Q.leBool, decide_eq_true_eq, Q.val, div_le_div_iff₀ haR hbR]
  exact_mod_cast Iff.rfl

lemma Q.max_val {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    (Q.max a b).val = Max.max a.val b.val := by
  unfold Q.max
  split_ifs with h
  · exact (max_eq_right ((Q.leBool_iff ha hb).mp h)).symm
  · exact (max_eq_left (le_of_not_ge (fun hle => h ((Q.leBool_iff ha hb).mpr hle)))).symm

lemma Q.min_val {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) :
    (Q.min a b).val = Min.min a.val b.val := by
  unfold Q.min
  split_ifs with h
  · exact (min_eq_left ((Q.leBool_iff ha hb).mp h)).symm
  · exact (min_eq_right (le_of_not_ge (fun hle => h ((Q.leBool_iff ha hb).mpr hle)))).symm

lemma Q.max_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Q.max a b).den := by
  unfold Q.max; split_ifs <;> assumption

lemma Q.min_den_pos {a b : Q} (ha : 0 < a.den) (hb : 0 < b.den) : 0 < (Q.min a b).den := by
  unfold Q.min; split_ifs <;> assumption

/-! ## Part 2: Certified Fixed-Point `Real.log` Bounds -/

private lemma log_atanh_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) ≤ Real.log ((1 + u) / (1 - u)) ∧
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) +
        2 * u ^ 11 / (11 * (1 - u ^ 2)) := by
  let P : ℝ → ℝ := fun t => 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / 9)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 + t ^ 8)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (t ^ 2) t := by
      simpa using (hasDerivAt_pow 3 t).div_const 3
    have h5 : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (t ^ 4) t := by
      simpa using (hasDerivAt_pow 5 t).div_const 5
    have h7 : HasDerivAt (fun x : ℝ => x ^ 7 / 7) (t ^ 6) t := by
      simpa using (hasDerivAt_pow 7 t).div_const 7
    have h9 : HasDerivAt (fun x : ℝ => x ^ 9 / 9) (t ^ 8) t := by
      simpa using (hasDerivAt_pow 9 t).div_const 9
    exact ((((h1.add h3).add h5).add h7).add h9).const_mul 2
  have hlog_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt (fun x => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have ha : HasDerivAt (fun x => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log ht1.ne'
    have hb : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).log ht2.ne'
    have hsub := ha.sub hb
    have heq : (fun x => Real.log ((1 + x) / (1 - x))) =ᶠ[nhds t]
        (fun x => Real.log (1 + x) - Real.log (1 - x)) := by
      have hc1 : Continuous (fun x : ℝ => 1 + x) := continuous_const.add continuous_id
      have hc2 : Continuous (fun x : ℝ => 1 - x) := continuous_const.sub continuous_id
      have hopen : IsOpen ({x : ℝ | 0 < 1 + x} ∩ {x : ℝ | 0 < 1 - x}) :=
        (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
      filter_upwards [hopen.mem_nhds ⟨ht1, ht2⟩] with x hx
      exact Real.log_div hx.1.ne' hx.2.ne'
    have hd : 1 / (1 + t) - (-1) / (1 - t) = 2 / (1 - t ^ 2) := by
      have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [ht1.ne', ht2.ne', h12]; ring
    rw [hd] at hsub
    exact hsub.congr_of_eventuallyEq heq
  constructor
  · let f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - P t
    have hfd : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt f (2 * t ^ 10 / (1 - t ^ 2)) t := by
      intro t ht
      have hsub := (hlog_deriv t ht).sub (hP_deriv t)
      have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      convert hsub using 1; field_simp [h12]; ring
    have hf_cont : ContinuousOn f (Set.Icc 0 u) :=
      fun t ht => (hfd t ht).continuousAt.continuousWithinAt
    have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hf_cont
      · intro t ht; exact (hfd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Set.Icc 0 u := interior_subset ht
        rw [(hfd t htI).deriv]
        have h12 : 0 < 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
        exact div_nonneg (by positivity) h12.le
    have h0 : f 0 ≤ f u := hf_mono ⟨le_refl 0, hu0⟩ ⟨hu0, le_refl u⟩ hu0
    have hf0 : f 0 = 0 := by simp [f, P]
    rw [hf0] at h0
    dsimp only [f, P] at h0
    linarith
  · let C : ℝ := 2 / (1 - u ^ 2)
    let g : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - P t - C * t ^ 11 / 11
    have hgd : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * t ^ 10 / (1 - t ^ 2) - C * t ^ 10) t := by
      intro t ht
      have h1 := (hlog_deriv t ht).sub (hP_deriv t)
      have h2 : HasDerivAt (fun x : ℝ => C * x ^ 11 / 11) (C * t ^ 10) t := by
        have hp : HasDerivAt (fun x : ℝ => x ^ 11) (11 * t ^ 10) t := by
          simpa using hasDerivAt_pow 11 t
        convert (hp.const_mul C).div_const 11 using 1; ring
      have hsub := h1.sub h2
      have h12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      convert hsub using 1; field_simp [h12]; ring
    have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
      fun t ht => (hgd t ht).continuousAt.continuousWithinAt
    have hg_anti : AntitoneOn g (Set.Icc 0 u) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hg_cont
      · intro t ht; exact (hgd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have htI : t ∈ Set.Icc 0 u := interior_subset ht
        rw [(hgd t htI).deriv]
        have h1u : 0 < 1 - u ^ 2 := by nlinarith
        have h1t : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [htI.1, htI.2]
        have hinv : 2 / (1 - t ^ 2) ≤ 2 / (1 - u ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) h1u h1t
        have hmul : 2 / (1 - t ^ 2) * t ^ 10 ≤ C * t ^ 10 :=
          mul_le_mul_of_nonneg_right hinv (by positivity)
        linarith [show 2 * t ^ 10 / (1 - t ^ 2) = 2 / (1 - t ^ 2) * t ^ 10 by ring]
    have h0 : g u ≤ g 0 := hg_anti ⟨le_refl 0, hu0⟩ ⟨hu0, le_refl u⟩ hu0
    have hg0 : g 0 = 0 := by simp [g, P]
    have hCeq : C * u ^ 11 / 11 = 2 * u ^ 11 / (11 * (1 - u ^ 2)) := by
      have h1u : 1 - u ^ 2 ≠ 0 := by nlinarith
      simp only [C]; field_simp [h1u]
    rw [hg0] at h0
    dsimp only [g, P] at h0
    linarith [h0, hCeq]

def atanh2Lo (u : ℤ) : ℤ :=
  let u2 := fdiv (u * u) FPScale
  let u3 := fdiv (u2 * u) FPScale
  let u5 := fdiv (u3 * u2) FPScale
  let u7 := fdiv (u5 * u2) FPScale
  let u9 := fdiv (u7 * u2) FPScale
  2 * (u + fdiv u3 3 + fdiv u5 5 + fdiv u7 7 + fdiv u9 9)

def atanh2Hi (u : ℤ) : ℤ :=
  let u2 := cdiv (u * u) FPScale
  let u3 := cdiv (u2 * u) FPScale
  let u5 := cdiv (u3 * u2) FPScale
  let u7 := cdiv (u5 * u2) FPScale
  let u9 := cdiv (u7 * u2) FPScale
  let u11 := cdiv (u9 * u2) FPScale
  let err := cdiv (2 * u11 * FPScale) (11 * (FPScale - u2))
  2 * (u + cdiv u3 3 + cdiv u5 5 + cdiv u7 7 + cdiv u9 9) + err

private lemma atanh2Lo_le {u_fp : ℤ} {u : ℝ} (hu0 : 0 ≤ u_fp)
    (hle : (u_fp : ℝ) / (FPScale : ℝ) ≤ u) (hu1 : u < 1) :
    (atanh2Lo u_fp : ℝ) / (FPScale : ℝ) ≤ Real.log ((1 + u) / (1 - u)) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have huR0 : (0 : ℝ) ≤ (u_fp : ℝ) / (FPScale : ℝ) :=
    div_nonneg (by exact_mod_cast hu0) hS.le
  have hpow : ∀ (a b : ℤ) (x y : ℝ), 0 ≤ a → 0 ≤ b →
      (a : ℝ) / (FPScale : ℝ) ≤ x → (b : ℝ) / (FPScale : ℝ) ≤ y →
      (fdiv (a * b) FPScale : ℝ) / (FPScale : ℝ) ≤ x * y ∧ 0 ≤ fdiv (a * b) FPScale := by
    intro a b x y ha hb hx hy
    have hfd := fdiv_le (a := a * b) FPScale_int_pos
    have haR : (0 : ℝ) ≤ (a : ℝ) / (FPScale : ℝ) := div_nonneg (by exact_mod_cast ha) hS.le
    have hbR : (0 : ℝ) ≤ (b : ℝ) / (FPScale : ℝ) := div_nonneg (by exact_mod_cast hb) hS.le
    constructor
    · calc (fdiv (a * b) FPScale : ℝ) / (FPScale : ℝ)
          ≤ ((a * b : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) :=
            div_le_div_of_nonneg_right hfd hS.le
        _ = ((a : ℝ) / (FPScale : ℝ)) * ((b : ℝ) / (FPScale : ℝ)) := by push_cast; ring
        _ ≤ x * y := mul_le_mul hx hy hbR (haR.trans hx)
    · exact Int.ediv_nonneg (mul_nonneg ha hb) FPScale_int_pos.le
  set u2 := fdiv (u_fp * u_fp) FPScale
  set u3 := fdiv (u2 * u_fp) FPScale
  set u5 := fdiv (u3 * u2) FPScale
  set u7 := fdiv (u5 * u2) FPScale
  set u9 := fdiv (u7 * u2) FPScale
  have ⟨h2, h2n⟩ := hpow u_fp u_fp u u hu0 hu0 hle hle
  have ⟨h3, h3n⟩ := hpow u2 u_fp (u * u) u h2n hu0 h2 hle
  have ⟨h5, h5n⟩ := hpow u3 u2 (u * u * u) (u * u) h3n h2n h3 h2
  have ⟨h7, h7n⟩ := hpow u5 u2 (u * u * u * (u * u)) (u * u) h5n h2n h5 h2
  have ⟨h9, _⟩ := hpow u7 u2 (u * u * u * (u * u) * (u * u)) (u * u) h7n h2n h7 h2
  have hd3 : (fdiv u3 3 : ℝ) / (FPScale : ℝ) ≤ u ^ 3 / 3 := by
    have h := fdiv_le (a := u3) (b := 3) (by decide)
    calc (fdiv u3 3 : ℝ) / (FPScale : ℝ) ≤ (u3 : ℝ) / 3 / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h) hS.le
      _ = ((u3 : ℝ) / (FPScale : ℝ)) / 3 := by ring
      _ ≤ (u * u * u) / 3 := div_le_div_of_nonneg_right h3 (by norm_num)
      _ = u ^ 3 / 3 := by ring
  have hd5 : (fdiv u5 5 : ℝ) / (FPScale : ℝ) ≤ u ^ 5 / 5 := by
    have h := fdiv_le (a := u5) (b := 5) (by decide)
    calc (fdiv u5 5 : ℝ) / (FPScale : ℝ) ≤ (u5 : ℝ) / 5 / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h) hS.le
      _ = ((u5 : ℝ) / (FPScale : ℝ)) / 5 := by ring
      _ ≤ (u * u * u * (u * u)) / 5 := div_le_div_of_nonneg_right h5 (by norm_num)
      _ = u ^ 5 / 5 := by ring
  have hd7 : (fdiv u7 7 : ℝ) / (FPScale : ℝ) ≤ u ^ 7 / 7 := by
    have h := fdiv_le (a := u7) (b := 7) (by decide)
    calc (fdiv u7 7 : ℝ) / (FPScale : ℝ) ≤ (u7 : ℝ) / 7 / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h) hS.le
      _ = ((u7 : ℝ) / (FPScale : ℝ)) / 7 := by ring
      _ ≤ (u * u * u * (u * u) * (u * u)) / 7 := div_le_div_of_nonneg_right h7 (by norm_num)
      _ = u ^ 7 / 7 := by ring
  have hd9 : (fdiv u9 9 : ℝ) / (FPScale : ℝ) ≤ u ^ 9 / 9 := by
    have h := fdiv_le (a := u9) (b := 9) (by decide)
    calc (fdiv u9 9 : ℝ) / (FPScale : ℝ) ≤ (u9 : ℝ) / 9 / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right (by simpa using h) hS.le
      _ = ((u9 : ℝ) / (FPScale : ℝ)) / 9 := by ring
      _ ≤ (u * u * u * (u * u) * (u * u) * (u * u)) / 9 := div_le_div_of_nonneg_right h9 (by norm_num)
      _ = u ^ 9 / 9 := by ring
  have hmain := (log_atanh_bounds (huR0.trans hle) hu1).1
  have hsum : (atanh2Lo u_fp : ℝ) / (FPScale : ℝ) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) := by
    unfold atanh2Lo; push_cast
    have hsplit : (2 * ((u_fp : ℝ) + (fdiv u3 3 : ℝ) + (fdiv u5 5 : ℝ) +
        (fdiv u7 7 : ℝ) + (fdiv u9 9 : ℝ))) / (FPScale : ℝ) =
        2 * ((u_fp : ℝ) / (FPScale : ℝ) + (fdiv u3 3 : ℝ) / (FPScale : ℝ) +
          (fdiv u5 5 : ℝ) / (FPScale : ℝ) + (fdiv u7 7 : ℝ) / (FPScale : ℝ) +
          (fdiv u9 9 : ℝ) / (FPScale : ℝ)) := by ring
    change (2 * ((u_fp : ℝ) + (fdiv u3 3 : ℝ) + (fdiv u5 5 : ℝ) +
        (fdiv u7 7 : ℝ) + (fdiv u9 9 : ℝ))) / (FPScale : ℝ) ≤ _
    rw [hsplit]; linarith
  exact hsum.trans hmain

private lemma le_atanh2Hi {u_fp : ℤ} {u : ℝ} (hu0 : 0 ≤ u)
    (hle : u ≤ (u_fp : ℝ) / (FPScale : ℝ)) (hsmall : u_fp ≤ FPScale / 2) :
    Real.log ((1 + u) / (1 - u)) ≤ (atanh2Hi u_fp : ℝ) / (FPScale : ℝ) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hu1 : u < 1 := by
    have h1 : (u_fp : ℝ) ≤ (FPScale : ℝ) / 2 := by
      have : u_fp ≤ 5000000000 := by unfold FPScale at hsmall; omega
      have hSval : (FPScale : ℝ) = 10000000000 := by unfold FPScale; norm_num
      have hfp : (u_fp : ℝ) ≤ 5000000000 := by exact_mod_cast this
      linarith
    have : (u_fp : ℝ) / (FPScale : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hS]; linarith
    linarith
  have hpow : ∀ (a b : ℤ) (x y : ℝ), 0 ≤ x → 0 ≤ y →
      x ≤ (a : ℝ) / (FPScale : ℝ) → y ≤ (b : ℝ) / (FPScale : ℝ) →
      x * y ≤ (cdiv (a * b) FPScale : ℝ) / (FPScale : ℝ) := by
    intro a b x y hx0 hy0 hx hy
    have hcd := le_cdiv (a := a * b) FPScale_int_pos
    calc x * y ≤ ((a : ℝ) / (FPScale : ℝ)) * ((b : ℝ) / (FPScale : ℝ)) :=
          mul_le_mul hx hy hy0 (hx0.trans hx)
      _ = ((a * b : ℤ) : ℝ) / (FPScale : ℝ) / (FPScale : ℝ) := by push_cast; ring
      _ ≤ (cdiv (a * b) FPScale : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right hcd hS.le
  set u2 := cdiv (u_fp * u_fp) FPScale
  set u3 := cdiv (u2 * u_fp) FPScale
  set u5 := cdiv (u3 * u2) FPScale
  set u7 := cdiv (u5 * u2) FPScale
  set u9 := cdiv (u7 * u2) FPScale
  set u11 := cdiv (u9 * u2) FPScale
  have h2 := hpow u_fp u_fp u u hu0 hu0 hle hle
  have h3 := hpow u2 u_fp (u * u) u (by positivity) hu0 h2 hle
  have h5 := hpow u3 u2 (u * u * u) (u * u) (by positivity) (by positivity) h3 h2
  have h7 := hpow u5 u2 (u * u * u * (u * u)) (u * u) (by positivity) (by positivity) h5 h2
  have h9 := hpow u7 u2 (u * u * u * (u * u) * (u * u)) (u * u) (by positivity) (by positivity) h7 h2
  have h11 := hpow u9 u2 (u * u * u * (u * u) * (u * u) * (u * u)) (u * u) (by positivity) (by positivity) h9 h2
  have hu_fp_nn : 0 ≤ u_fp := by
    have : (0 : ℝ) ≤ (u_fp : ℝ) / (FPScale : ℝ) := hu0.trans hle
    have : (0 : ℝ) ≤ (u_fp : ℝ) := by
      rcases div_nonneg_iff.mp this with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · linarith
    exact_mod_cast this
  have hu2_lt : u2 < FPScale := by
    have hhalf : u_fp ≤ 5000000000 := by unfold FPScale at hsmall; omega
    have hprod : u_fp * u_fp ≤ 5000000000 * 5000000000 :=
      mul_le_mul hhalf hhalf hu_fp_nn (by decide)
    have hbound : u_fp * u_fp ≤ (FPScale - 1) * FPScale := by
      have : (5000000000 : ℤ) * 5000000000 ≤ (FPScale - 1) * FPScale := by decide
      omega
    have hc : u2 ≤ FPScale - 1 := cdiv_le_of_le_mul FPScale_int_pos hbound
    omega
  have hden_pos : 0 < 11 * (FPScale - u2) := by omega
  have hd3 : u ^ 3 / 3 ≤ (cdiv u3 3 : ℝ) / (FPScale : ℝ) := by
    have h := le_cdiv (a := u3) (b := 3) (by decide)
    calc u ^ 3 / 3 = (u * u * u) / 3 := by ring
      _ ≤ ((u3 : ℝ) / (FPScale : ℝ)) / 3 := div_le_div_of_nonneg_right h3 (by norm_num)
      _ = (u3 : ℝ) / 3 / (FPScale : ℝ) := by ring
      _ ≤ (cdiv u3 3 : ℝ) / (FPScale : ℝ) := div_le_div_of_nonneg_right (by simpa using h) hS.le
  have hd5 : u ^ 5 / 5 ≤ (cdiv u5 5 : ℝ) / (FPScale : ℝ) := by
    have h := le_cdiv (a := u5) (b := 5) (by decide)
    calc u ^ 5 / 5 = (u * u * u * (u * u)) / 5 := by ring
      _ ≤ ((u5 : ℝ) / (FPScale : ℝ)) / 5 := div_le_div_of_nonneg_right h5 (by norm_num)
      _ = (u5 : ℝ) / 5 / (FPScale : ℝ) := by ring
      _ ≤ (cdiv u5 5 : ℝ) / (FPScale : ℝ) := div_le_div_of_nonneg_right (by simpa using h) hS.le
  have hd7 : u ^ 7 / 7 ≤ (cdiv u7 7 : ℝ) / (FPScale : ℝ) := by
    have h := le_cdiv (a := u7) (b := 7) (by decide)
    calc u ^ 7 / 7 = (u * u * u * (u * u) * (u * u)) / 7 := by ring
      _ ≤ ((u7 : ℝ) / (FPScale : ℝ)) / 7 := div_le_div_of_nonneg_right h7 (by norm_num)
      _ = (u7 : ℝ) / 7 / (FPScale : ℝ) := by ring
      _ ≤ (cdiv u7 7 : ℝ) / (FPScale : ℝ) := div_le_div_of_nonneg_right (by simpa using h) hS.le
  have hd9 : u ^ 9 / 9 ≤ (cdiv u9 9 : ℝ) / (FPScale : ℝ) := by
    have h := le_cdiv (a := u9) (b := 9) (by decide)
    calc u ^ 9 / 9 = (u * u * u * (u * u) * (u * u) * (u * u)) / 9 := by ring
      _ ≤ ((u9 : ℝ) / (FPScale : ℝ)) / 9 := div_le_div_of_nonneg_right h9 (by norm_num)
      _ = (u9 : ℝ) / 9 / (FPScale : ℝ) := by ring
      _ ≤ (cdiv u9 9 : ℝ) / (FPScale : ℝ) := div_le_div_of_nonneg_right (by simpa using h) hS.le
  have herr : 2 * u ^ 11 / (11 * (1 - u ^ 2)) ≤
      (cdiv (2 * u11 * FPScale) (11 * (FPScale - u2)) : ℝ) / (FPScale : ℝ) := by
    have hcd := le_cdiv (a := 2 * u11 * FPScale) hden_pos
    have h1mu2 : 0 < 1 - (u2 : ℝ) / (FPScale : ℝ) := by
      have : (u2 : ℝ) < (FPScale : ℝ) := by exact_mod_cast hu2_lt
      rw [sub_pos, div_lt_one hS]; exact this
    have h1u : 1 - (u2 : ℝ) / (FPScale : ℝ) ≤ 1 - u ^ 2 := by
      have : u ^ 2 ≤ (u2 : ℝ) / (FPScale : ℝ) := by simpa [sq] using h2
      linarith
    have hu11_pow : u ^ 11 ≤ (u11 : ℝ) / (FPScale : ℝ) := by convert h11 using 1; ring
    have hnum : 2 * u ^ 11 ≤ 2 * ((u11 : ℝ) / (FPScale : ℝ)) := by linarith
    have hnum_nn : 0 ≤ 2 * ((u11 : ℝ) / (FPScale : ℝ)) := by
      have : (0 : ℝ) ≤ u ^ 11 := by positivity
      linarith
    have hden_le : 11 * (1 - (u2 : ℝ) / (FPScale : ℝ)) ≤ 11 * (1 - u ^ 2) := by linarith
    have hne : (FPScale : ℝ) - (u2 : ℝ) ≠ 0 := by
      have : (u2 : ℝ) < (FPScale : ℝ) := by exact_mod_cast hu2_lt
      linarith
    calc 2 * u ^ 11 / (11 * (1 - u ^ 2))
        ≤ 2 * ((u11 : ℝ) / (FPScale : ℝ)) / (11 * (1 - (u2 : ℝ) / (FPScale : ℝ))) :=
          div_le_div₀ hnum_nn hnum (by linarith) hden_le
      _ = ((2 * u11 * FPScale : ℤ) : ℝ) / ((11 * (FPScale - u2) : ℤ) : ℝ) / (FPScale : ℝ) := by
          push_cast; field_simp [hS.ne', hne]
      _ ≤ (cdiv (2 * u11 * FPScale) (11 * (FPScale - u2)) : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right hcd hS.le
  have hmain := (log_atanh_bounds hu0 hu1).2
  have hsum : 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9) +
        2 * u ^ 11 / (11 * (1 - u ^ 2)) ≤
      (atanh2Hi u_fp : ℝ) / (FPScale : ℝ) := by
    unfold atanh2Hi; push_cast
    have hsplit : (2 * ((u_fp : ℝ) + (cdiv u3 3 : ℝ) + (cdiv u5 5 : ℝ) +
        (cdiv u7 7 : ℝ) + (cdiv u9 9 : ℝ)) +
        (cdiv (2 * u11 * FPScale) (11 * (FPScale - u2)) : ℝ)) / (FPScale : ℝ) =
        2 * ((u_fp : ℝ) / (FPScale : ℝ) + (cdiv u3 3 : ℝ) / (FPScale : ℝ) +
          (cdiv u5 5 : ℝ) / (FPScale : ℝ) + (cdiv u7 7 : ℝ) / (FPScale : ℝ) +
          (cdiv u9 9 : ℝ) / (FPScale : ℝ)) +
          (cdiv (2 * u11 * FPScale) (11 * (FPScale - u2)) : ℝ) / (FPScale : ℝ) := by ring
    change _ ≤ (2 * ((u_fp : ℝ) + (cdiv u3 3 : ℝ) + (cdiv u5 5 : ℝ) +
        (cdiv u7 7 : ℝ) + (cdiv u9 9 : ℝ)) +
        (cdiv (2 * u11 * FPScale) (11 * (FPScale - u2)) : ℝ)) / (FPScale : ℝ)
    rw [hsplit]; linarith
  exact hmain.trans hsum

def logSmall (p q : ℤ) : Ival :=
  ⟨atanh2Lo (fdiv ((p - q) * FPScale) (p + q)),
   atanh2Hi (cdiv ((p - q) * FPScale) (p + q))⟩

private lemma logSmall_mem {p q : ℤ} (hq : 0 < q) (hqp : q ≤ p) (hbound : 2 * p ≤ 3 * q) :
    (logSmall p q).mem (Real.log ((p : ℝ) / (q : ℝ))) := by
  have hS : (0 : ℝ) < (FPScale : ℝ) := FPScale_pos
  have hpq : 0 < p + q := by omega
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (lt_of_lt_of_le hq hqp)
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let u : ℝ := ((p : ℝ) - (q : ℝ)) / ((p : ℝ) + (q : ℝ))
  have hu0 : 0 ≤ u := div_nonneg (by linarith [show (q : ℝ) ≤ (p : ℝ) by exact_mod_cast hqp]) (by linarith)
  have hu1 : u < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hratio : (1 + u) / (1 - u) = (p : ℝ) / (q : ℝ) := by
    have h1 : (p : ℝ) + (q : ℝ) ≠ 0 := by linarith
    simp only [u]; field_simp [h1, hqR.ne']; ring
  rw [← hratio]
  have hu_lo_nn : 0 ≤ fdiv ((p - q) * FPScale) (p + q) :=
    Int.ediv_nonneg (mul_nonneg (by omega) FPScale_int_pos.le) hpq.le
  have hu_lo_le : (fdiv ((p - q) * FPScale) (p + q) : ℝ) / (FPScale : ℝ) ≤ u := by
    have h := fdiv_le (a := (p - q) * FPScale) hpq
    calc (fdiv ((p - q) * FPScale) (p + q) : ℝ) / (FPScale : ℝ)
        ≤ (((p - q) * FPScale : ℤ) : ℝ) / ((p + q : ℤ) : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right h hS.le
      _ = u := by push_cast; simp only [u]; field_simp [hS.ne']
  have hu_hi_ge : u ≤ (cdiv ((p - q) * FPScale) (p + q) : ℝ) / (FPScale : ℝ) := by
    have h := le_cdiv (a := (p - q) * FPScale) hpq
    calc u = (((p - q) * FPScale : ℤ) : ℝ) / ((p + q : ℤ) : ℝ) / (FPScale : ℝ) := by
          push_cast; simp only [u]; field_simp [hS.ne']
      _ ≤ (cdiv ((p - q) * FPScale) (p + q) : ℝ) / (FPScale : ℝ) :=
          div_le_div_of_nonneg_right h hS.le
  have hu_hi_small : cdiv ((p - q) * FPScale) (p + q) ≤ FPScale / 2 := by
    apply cdiv_le_of_le_mul hpq
    have hF : FPScale = 10000000000 := rfl
    have hF2 : FPScale / 2 = 5000000000 := by decide
    rw [hF2, hF]; omega
  exact ⟨atanh2Lo_le hu_lo_nn hu_lo_le hu1, le_atanh2Hi hu0 hu_hi_ge hu_hi_small⟩

def LN2 : Ival :=
  let a := logSmall 4 3
  let b := logSmall 9 8
  ⟨2 * a.lo + b.lo, 2 * a.hi + b.hi⟩

lemma LN2_mem : LN2.mem (Real.log 2) := by
  have ha := logSmall_mem (p := 4) (q := 3) (by decide) (by decide) (by decide)
  have hb := logSmall_mem (p := 9) (q := 8) (by decide) (by decide) (by decide)
  have h2 : Real.log 2 = 2 * Real.log ((4 : ℝ) / 3) + Real.log ((9 : ℝ) / 8) := by
    rw [show (2 : ℝ) = ((4 : ℝ) / 3) ^ 2 * ((9 : ℝ) / 8) by norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num
  rw [h2]
  constructor
  · simp only [LN2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have : (2 * ((logSmall 4 3).lo : ℝ) + ((logSmall 9 8).lo : ℝ)) / (FPScale : ℝ) =
        2 * (((logSmall 4 3).lo : ℝ) / (FPScale : ℝ)) + ((logSmall 9 8).lo : ℝ) / (FPScale : ℝ) := by ring
    rw [this]; linarith [ha.1, hb.1]
  · simp only [LN2, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    have : (2 * ((logSmall 4 3).hi : ℝ) + ((logSmall 9 8).hi : ℝ)) / (FPScale : ℝ) =
        2 * (((logSmall 4 3).hi : ℝ) / (FPScale : ℝ)) + ((logSmall 9 8).hi : ℝ) / (FPScale : ℝ) := by ring
    rw [this]; linarith [ha.2, hb.2]

def logGe1Aux : ℕ → ℤ → ℤ → ℤ → Ival
  | 0, k, p, q =>
    if q ≤ p then
      let r := logSmall p q; ⟨k * LN2.lo + r.lo, k * LN2.hi + r.hi⟩
    else
      let r := logSmall q p; ⟨k * LN2.lo - r.hi, k * LN2.hi - r.lo⟩
  | fuel + 1, k, p, q =>
    if 2 * p > 3 * q then logGe1Aux fuel (k + 1) p (2 * q)
    else if q ≤ p then
      let r := logSmall p q; ⟨k * LN2.lo + r.lo, k * LN2.hi + r.hi⟩
    else
      let r := logSmall q p; ⟨k * LN2.lo - r.hi, k * LN2.hi - r.lo⟩

private lemma logGe1Aux_mem : ∀ (fuel : ℕ) (k p q : ℤ),
    0 ≤ k → 0 < p → 0 < q → 3 * q ≤ 4 * p → 2 * p ≤ 3 * q * (2 : ℤ) ^ fuel →
    (logGe1Aux fuel k p q).mem ((k : ℝ) * Real.log 2 + Real.log ((p : ℝ) / (q : ℝ))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k p q hk hp hq hlow hhi
    simp only [pow_zero, mul_one] at hhi
    have hLN2 := LN2_mem
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    simp only [logGe1Aux]
    split_ifs with hqp
    · have hr := logSmall_mem hq hqp hhi
      constructor <;> simp only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]
      · nlinarith [hLN2.1, hr.1]
      · nlinarith [hLN2.2, hr.2]
    · have hr := logSmall_mem (p := q) hp (by omega) (by omega)
      have hinv : Real.log ((p : ℝ) / (q : ℝ)) = -Real.log ((q : ℝ) / (p : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      constructor <;> simp only [Int.cast_sub, Int.cast_mul, sub_div, mul_div_assoc]
      · nlinarith [hLN2.1, hr.2]
      · nlinarith [hLN2.2, hr.1]
  | succ fuel ih =>
    intro k p q hk hp hq hlow hhi
    simp only [logGe1Aux]
    split_ifs with hgt hqp
    · have hih := ih (k + 1) p (2 * q) (by omega) hp (by omega) (by omega)
        (by rw [pow_succ'] at hhi; linarith)
      have heq : ((k : ℝ) * Real.log 2 + Real.log ((p : ℝ) / (q : ℝ))) =
          ((k + 1 : ℤ) : ℝ) * Real.log 2 + Real.log ((p : ℝ) / ((2 * q : ℤ) : ℝ)) := by
        have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        push_cast
        have hd : (p : ℝ) / (2 * (q : ℝ)) = ((p : ℝ) / (q : ℝ)) / 2 := by ring
        rw [hd, Real.log_div (div_pos hpR hqR).ne' (by norm_num)]; ring
      rw [heq]; exact hih
    · have hLN2 := LN2_mem
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr := logSmall_mem hq hqp (by omega)
      constructor <;> simp only [Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]
      · nlinarith [hLN2.1, hr.1]
      · nlinarith [hLN2.2, hr.2]
    · have hLN2 := LN2_mem
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr := logSmall_mem (p := q) hp (by omega) (by omega)
      have hinv : Real.log ((p : ℝ) / (q : ℝ)) = -Real.log ((q : ℝ) / (p : ℝ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      constructor <;> simp only [Int.cast_sub, Int.cast_mul, sub_div, mul_div_assoc]
      · nlinarith [hLN2.1, hr.2]
      · nlinarith [hLN2.2, hr.1]

def logPos (p q : ℤ) : Ival :=
  if p < q then (logGe1Aux 30 0 q p).neg
  else logGe1Aux 30 0 p q

lemma logPos_mem {p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (h1 : p ≤ q * 1000000000) (h2 : q ≤ p * 1000000000) :
    (logPos p q).mem (Real.log ((p : ℝ) / (q : ℝ))) := by
  have h230 : (1000000000 : ℤ) ≤ (2 : ℤ) ^ (30 : ℕ) := by decide
  unfold logPos
  split_ifs with hlt
  · have hinv : Real.log ((p : ℝ) / (q : ℝ)) = -Real.log ((q : ℝ) / (p : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv]
    apply Ival.neg_mem
    have h := logGe1Aux_mem 30 0 q p (le_refl 0) hq hp (by omega) (by nlinarith)
    simpa using h
  · have h := logGe1Aux_mem 30 0 p q (le_refl 0) hp hq (by omega) (by nlinarith)
    simpa using h

def ivLog (q : Q) : Ival := logPos q.num q.den

lemma ivLog_mem {q : Q} (hn : 0 < q.num) (hd : 0 < q.den)
    (h1 : q.num ≤ q.den * 1000000000) (h2 : q.den ≤ q.num * 1000000000) :
    (ivLog q).mem (Real.log q.val) :=
  logPos_mem hn hd h1 h2

/-! ## Part 3: O(1/n²) Tangent/Secant Quadrature Primitives -/

private lemma log_secant_le {u v t p q : ℝ} (huv : u < v) (htu : u ≤ t) (htv : t ≤ v)
    (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) :
    (v - t) / (v - u) * Real.log (p * u + q) + (t - u) / (v - u) * Real.log (p * v + q) ≤
      Real.log (p * t + q) := by
  have hvu : 0 < v - u := by linarith
  set α : ℝ := (v - t) / (v - u)
  set β : ℝ := (t - u) / (v - u)
  have hα : 0 ≤ α := div_nonneg (by linarith) hvu.le
  have hβ : 0 ≤ β := div_nonneg (by linarith) hvu.le
  have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hvu.ne']; ring
  have hlin : α * (p * u + q) + β * (p * v + q) = p * t + q := by
    simp only [α, β]; field_simp [hvu.ne']; ring
  have hpt : 0 < p * t + q := by
    rw [← hlin]
    rcases eq_or_lt_of_le hα with hα0 | hαp
    · have hβ1 : β = 1 := by linarith
      rw [← hα0, hβ1]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hαp hpu) (mul_nonneg hβ hpv.le)
  have h1 : Real.log (p * u + q) - Real.log (p * t + q) ≤ (p * u + q) / (p * t + q) - 1 := by
    rw [← Real.log_div hpu.ne' hpt.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hpu hpt)
  have h2 : Real.log (p * v + q) - Real.log (p * t + q) ≤ (p * v + q) / (p * t + q) - 1 := by
    rw [← Real.log_div hpv.ne' hpt.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hpv hpt)
  have hcomb : α * (Real.log (p * u + q) - Real.log (p * t + q)) +
      β * (Real.log (p * v + q) - Real.log (p * t + q)) ≤
      α * ((p * u + q) / (p * t + q) - 1) + β * ((p * v + q) / (p * t + q) - 1) :=
    (add_le_add (mul_le_mul_of_nonneg_left h1 hα) (mul_le_mul_of_nonneg_left h2 hβ))
  have hrhs : α * ((p * u + q) / (p * t + q) - 1) + β * ((p * v + q) / (p * t + q) - 1) = 0 := by
    have : α * ((p * u + q) / (p * t + q) - 1) + β * ((p * v + q) / (p * t + q) - 1) =
        (α * (p * u + q) + β * (p * v + q)) / (p * t + q) - (α + β) := by ring
    rw [this, hlin, hαβ, div_self hpt.ne', sub_self]
  have hlhs : α * (Real.log (p * u + q) - Real.log (p * t + q)) +
      β * (Real.log (p * v + q) - Real.log (p * t + q)) =
      α * Real.log (p * u + q) + β * Real.log (p * v + q) - Real.log (p * t + q) := by
    calc _ = α * Real.log (p * u + q) + β * Real.log (p * v + q) - (α + β) * Real.log (p * t + q) := by ring
      _ = _ := by rw [hαβ, one_mul]
  linarith

private lemma log_tangent_ge {m t p q : ℝ} (hpm : 0 < p * m + q) (hpt : 0 < p * t + q) :
    Real.log (p * t + q) ≤
      (Real.log (p * m + q) - p * m / (p * m + q)) + (p / (p * m + q)) * t := by
  have h1 : Real.log (p * t + q) - Real.log (p * m + q) ≤ (p * t + q) / (p * m + q) - 1 := by
    rw [← Real.log_div hpt.ne' hpm.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hpt hpm)
  have h2 : (p * t + q) / (p * m + q) - 1 = -(p * m / (p * m + q)) + (p / (p * m + q)) * t := by
    field_simp [hpm.ne']; ring
  linarith

lemma integral_one_div_t {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ t in u..v, (1 : ℝ) / t = Real.log (v / u) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  simpa [one_div] using integral_inv_of_pos hu hv

lemma integral_one_div_quad {sp u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < sp) :
    ∫ t in u..v, (1 : ℝ) / (t * (1 - t / sp)) = Real.log (v * (sp - u) / (u * (sp - v))) := by
  have hsp : 0 < sp := lt_trans (lt_of_lt_of_le hu huv) hv
  have hsp_ne : sp ≠ 0 := hsp.ne'
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun x => Real.log x - Real.log (sp - x)) (1 / (t * (1 - t / sp))) t := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    have hts : 0 < sp - t := by linarith [ht.2]
    have ha : HasDerivAt Real.log (t⁻¹) t := Real.hasDerivAt_log ht0.ne'
    have hb : HasDerivAt (fun x => Real.log (sp - x)) ((-1) / (sp - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub sp).log hts.ne'
    have hsub := ha.sub hb
    convert hsub using 1
    have h1t : 1 - t / sp ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [ht.2])))
    field_simp [ht0.ne', hts.ne', hsp_ne, h1t]; ring
  have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * (1 - t / sp))) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    exact continuousOn_const.div
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp)))
      (fun x (hx : x ∈ Set.Icc u v) => mul_ne_zero (lt_of_lt_of_le hu hx.1).ne'
        (ne_of_gt (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [hx.2])))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hv0 : 0 < v := lt_of_lt_of_le hu huv
  have hsu : 0 < sp - u := by linarith
  have hsv : 0 < sp - v := by linarith
  rw [show Real.log v - Real.log (sp - v) - (Real.log u - Real.log (sp - u)) =
      (Real.log v + Real.log (sp - u)) - (Real.log u + Real.log (sp - v)) by ring,
    ← Real.log_mul hv0.ne' hsu.ne', ← Real.log_mul hu.ne' hsv.ne',
    ← Real.log_div (mul_pos hv0 hsu).ne' (mul_pos hu hsv).ne']

lemma integral_t_div_quad {sp u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < sp) :
    ∫ t in u..v, t / (t * (1 - t / sp)) = sp * Real.log ((sp - u) / (sp - v)) := by
  have hsp : 0 < sp := lt_trans (lt_of_lt_of_le hu huv) hv
  have hsp_ne : sp ≠ 0 := hsp.ne'
  have hderiv : ∀ t ∈ Set.uIcc u v,
      HasDerivAt (fun x => -sp * Real.log (sp - x)) (t / (t * (1 - t / sp))) t := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    have hts : 0 < sp - t := by linarith [ht.2]
    have hb : HasDerivAt (fun x => Real.log (sp - x)) ((-1) / (sp - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub sp).log hts.ne'
    convert hb.const_mul (-sp) using 1
    have h1t : 1 - t / sp ≠ 0 := ne_of_gt (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [ht.2])))
    field_simp [ht0.ne', hts.ne', hsp_ne, h1t]
  have hcont : ContinuousOn (fun t : ℝ => t / (t * (1 - t / sp))) (Set.uIcc u v) := by
    rw [Set.uIcc_of_le huv]
    exact continuousOn_id.div
      (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp)))
      (fun x (hx : x ∈ Set.Icc u v) => mul_ne_zero (lt_of_lt_of_le hu hx.1).ne'
        (ne_of_gt (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [hx.2])))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hsu : 0 < sp - u := by linarith
  have hsv : 0 < sp - v := by linarith
  rw [show -sp * Real.log (sp - v) - -sp * Real.log (sp - u) =
      sp * (Real.log (sp - u) - Real.log (sp - v)) by ring,
    ← Real.log_div hsu.ne' hsv.ne']

private lemma aff_pos_on_Icc {p q u v t : ℝ} (huv : u < v) (ht : t ∈ Set.Icc u v)
    (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) : 0 < p * t + q := by
  have hvu : 0 < v - u := by linarith
  have h1 : (v - t) / (v - u) ≥ 0 := div_nonneg (by linarith [ht.2]) hvu.le
  have h2 : (t - u) / (v - u) ≥ 0 := div_nonneg (by linarith [ht.1]) hvu.le
  have hlin : (v - t) / (v - u) * (p * u + q) + (t - u) / (v - u) * (p * v + q) = p * t + q := by
    field_simp [hvu.ne']; ring
  rw [← hlin]
  rcases eq_or_lt_of_le h1 with h10 | h1p
  · have h21 : (t - u) / (v - u) = 1 := by
      have : (v - t) / (v - u) + (t - u) / (v - u) = 1 := by field_simp [hvu.ne']; ring
      linarith
    rw [← h10, h21]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos h1p hpu) (mul_nonneg h2 hpv.le)

lemma integral_log_aff_div_t_ge_cell {p q u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) :
    Real.log (p * u + q) * (v / (v - u) * Real.log (v / u) - 1) +
      Real.log (p * v + q) * (1 - u / (v - u) * Real.log (v / u)) ≤
      ∫ t in u..v, Real.log (p * t + q) / t := by
  have hvu : 0 < v - u := by linarith
  set A : ℝ := (v * Real.log (p * u + q) - u * Real.log (p * v + q)) / (v - u)
  set B : ℝ := (Real.log (p * v + q) - Real.log (p * u + q)) / (v - u)
  have hmono : ∀ t ∈ Set.Icc u v, (A / t + B) ≤ Real.log (p * t + q) / t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    have hsec := log_secant_le huv ht.1 ht.2 hpu hpv
    have heq : A + B * t = (v - t) / (v - u) * Real.log (p * u + q) +
        (t - u) / (v - u) * Real.log (p * v + q) := by
      simp only [A, B]; field_simp [hvu.ne']; ring
    calc A / t + B = (A + B * t) / t := by field_simp [ht0.ne']
      _ ≤ Real.log (p * t + q) / t := div_le_div_of_nonneg_right (heq.symm ▸ hsec) ht0.le
  have hintL : IntervalIntegrable (fun t => A / t + B) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact (continuousOn_const.div continuousOn_id
      (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')).add continuousOn_const
  have hintR : IntervalIntegrable (fun t => Real.log (p * t + q) / t) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
      (fun x (hx : x ∈ Set.Icc u v) => (aff_pos_on_Icc huv hx hpu hpv).ne')).div continuousOn_id
      (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')
  have hle := intervalIntegral.integral_mono_on huv.le hintL hintR hmono
  have hint_eval : ∫ t in u..v, (A / t + B) = A * Real.log (v / u) + B * (v - u) := by
    have hA : IntervalIntegrable (fun t => A / t) volume u v := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
      exact continuousOn_const.div continuousOn_id
        (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')
    rw [intervalIntegral.integral_add hA intervalIntegrable_const,
      show (fun t : ℝ => A / t) = (fun t => A * (1 / t)) by ext t; ring,
      intervalIntegral.integral_const_mul, integral_one_div_t hu huv.le,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hint_eval] at hle
  have hident : A * Real.log (v / u) + B * (v - u) =
      Real.log (p * u + q) * (v / (v - u) * Real.log (v / u) - 1) +
        Real.log (p * v + q) * (1 - u / (v - u) * Real.log (v / u)) := by
    simp only [A, B]; field_simp [hvu.ne']; ring
  linarith

lemma integral_log_aff_div_t_le_cell {p q u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) :
    ∫ t in u..v, Real.log (p * t + q) / t ≤
      (Real.log (p * ((u + v) / 2) + q) -
          p * ((u + v) / 2) / (p * ((u + v) / 2) + q)) * Real.log (v / u) +
        (p / (p * ((u + v) / 2) + q)) * (v - u) := by
  set m : ℝ := (u + v) / 2
  have hpm : 0 < p * m + q := by
    have : p * m + q = ((p * u + q) + (p * v + q)) / 2 := by simp only [m]; ring
    linarith
  set A : ℝ := Real.log (p * m + q) - p * m / (p * m + q)
  set B : ℝ := p / (p * m + q)
  have hmono : ∀ t ∈ Set.Icc u v, Real.log (p * t + q) / t ≤ A / t + B := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    have htan := log_tangent_ge hpm (aff_pos_on_Icc huv ht hpu hpv)
    calc Real.log (p * t + q) / t ≤ (A + B * t) / t := div_le_div_of_nonneg_right htan ht0.le
      _ = A / t + B := by field_simp [ht0.ne']
  have hintL : IntervalIntegrable (fun t => Real.log (p * t + q) / t) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
      (fun x (hx : x ∈ Set.Icc u v) => (aff_pos_on_Icc huv hx hpu hpv).ne')).div continuousOn_id
      (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')
  have hintR : IntervalIntegrable (fun t => A / t + B) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact (continuousOn_const.div continuousOn_id
      (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')).add continuousOn_const
  have hle := intervalIntegral.integral_mono_on huv.le hintL hintR hmono
  have hint_eval : ∫ t in u..v, (A / t + B) = A * Real.log (v / u) + B * (v - u) := by
    have hA : IntervalIntegrable (fun t => A / t) volume u v := by
      apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
      exact continuousOn_const.div continuousOn_id
        (fun x (hx : x ∈ Set.Icc u v) => (lt_of_lt_of_le hu hx.1).ne')
    rw [intervalIntegral.integral_add hA intervalIntegrable_const,
      show (fun t : ℝ => A / t) = (fun t => A * (1 / t)) by ext t; ring,
      intervalIntegral.integral_const_mul, integral_one_div_t hu huv.le,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  linarith

lemma integral_log_aff_div_quad_ge_cell {sp p q u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < sp) (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) :
    let Lwt := Real.log (v * (sp - u) / (u * (sp - v)))
    let Ls := sp * Real.log ((sp - u) / (sp - v))
    Real.log (p * u + q) * ((v * Lwt - Ls) / (v - u)) +
      Real.log (p * v + q) * ((Ls - u * Lwt) / (v - u)) ≤
      ∫ t in u..v, Real.log (p * t + q) / (t * (1 - t / sp)) := by
  intro Lwt Ls
  have hvu : 0 < v - u := by linarith
  have hsp : 0 < sp := lt_trans (lt_trans hu huv) hv
  set A : ℝ := (v * Real.log (p * u + q) - u * Real.log (p * v + q)) / (v - u)
  set B : ℝ := (Real.log (p * v + q) - Real.log (p * u + q)) / (v - u)
  have hwt_pos : ∀ t ∈ Set.Icc u v, 0 < t * (1 - t / sp) := fun t ht =>
    mul_pos (lt_of_lt_of_le hu ht.1) (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [ht.2])))
  have hmono : ∀ t ∈ Set.Icc u v,
      A * (1 / (t * (1 - t / sp))) + B * (t / (t * (1 - t / sp))) ≤
        Real.log (p * t + q) / (t * (1 - t / sp)) := by
    intro t ht
    have hsec := log_secant_le huv ht.1 ht.2 hpu hpv
    have heq : A + B * t = (v - t) / (v - u) * Real.log (p * u + q) +
        (t - u) / (v - u) * Real.log (p * v + q) := by
      simp only [A, B]; field_simp [hvu.ne']; ring
    calc A * (1 / (t * (1 - t / sp))) + B * (t / (t * (1 - t / sp)))
        = (A + B * t) / (t * (1 - t / sp)) := by ring
      _ ≤ Real.log (p * t + q) / (t * (1 - t / sp)) :=
          div_le_div_of_nonneg_right (heq.symm ▸ hsec) (hwt_pos t ht).le
  have hcont_w : ContinuousOn (fun t : ℝ => t * (1 - t / sp)) (Set.Icc u v) :=
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp))
  have hint1 : IntervalIntegrable (fun t => A * (1 / (t * (1 - t / sp)))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact continuousOn_const.mul (continuousOn_const.div hcont_w (fun x hx => (hwt_pos x hx).ne'))
  have hint2 : IntervalIntegrable (fun t => B * (t / (t * (1 - t / sp)))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact continuousOn_const.mul (continuousOn_id.div hcont_w (fun x hx => (hwt_pos x hx).ne'))
  have hintR : IntervalIntegrable (fun t => Real.log (p * t + q) / (t * (1 - t / sp))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
      (fun x hx => (aff_pos_on_Icc huv hx hpu hpv).ne')).div hcont_w (fun x hx => (hwt_pos x hx).ne')
  have hle := intervalIntegral.integral_mono_on huv.le (hint1.add hint2) hintR hmono
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_quad hu huv.le hv, integral_t_div_quad hu huv.le hv] at hle
  have hident : A * Lwt + B * Ls =
      Real.log (p * u + q) * ((v * Lwt - Ls) / (v - u)) +
        Real.log (p * v + q) * ((Ls - u * Lwt) / (v - u)) := by
    simp only [A, B]; field_simp [hvu.ne']; ring
  linarith

lemma integral_log_aff_div_quad_le_cell {sp p q u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < sp) (hpu : 0 < p * u + q) (hpv : 0 < p * v + q) :
    let m := (u + v) / 2
    let Lwt := Real.log (v * (sp - u) / (u * (sp - v)))
    let Ls := sp * Real.log ((sp - u) / (sp - v))
    ∫ t in u..v, Real.log (p * t + q) / (t * (1 - t / sp)) ≤
      (Real.log (p * m + q) - p * m / (p * m + q)) * Lwt + (p / (p * m + q)) * Ls := by
  intro m Lwt Ls
  have hsp : 0 < sp := lt_trans (lt_trans hu huv) hv
  have hpm : 0 < p * m + q := by
    have : p * m + q = ((p * u + q) + (p * v + q)) / 2 := by simp only [m]; ring
    linarith
  set A : ℝ := Real.log (p * m + q) - p * m / (p * m + q)
  set B : ℝ := p / (p * m + q)
  have hwt_pos : ∀ t ∈ Set.Icc u v, 0 < t * (1 - t / sp) := fun t ht =>
    mul_pos (lt_of_lt_of_le hu ht.1) (sub_pos.mpr ((div_lt_one hsp).mpr (by linarith [ht.2])))
  have hmono : ∀ t ∈ Set.Icc u v,
      Real.log (p * t + q) / (t * (1 - t / sp)) ≤
        A * (1 / (t * (1 - t / sp))) + B * (t / (t * (1 - t / sp))) := by
    intro t ht
    have htan := log_tangent_ge hpm (aff_pos_on_Icc huv ht hpu hpv)
    calc Real.log (p * t + q) / (t * (1 - t / sp))
        ≤ (A + B * t) / (t * (1 - t / sp)) := div_le_div_of_nonneg_right htan (hwt_pos t ht).le
      _ = A * (1 / (t * (1 - t / sp))) + B * (t / (t * (1 - t / sp))) := by ring
  have hcont_w : ContinuousOn (fun t : ℝ => t * (1 - t / sp)) (Set.Icc u v) :=
    continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp))
  have hintL : IntervalIntegrable (fun t => Real.log (p * t + q) / (t * (1 - t / sp))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
      (fun x hx => (aff_pos_on_Icc huv hx hpu hpv).ne')).div hcont_w (fun x hx => (hwt_pos x hx).ne')
  have hint1 : IntervalIntegrable (fun t => A * (1 / (t * (1 - t / sp)))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact continuousOn_const.mul (continuousOn_const.div hcont_w (fun x hx => (hwt_pos x hx).ne'))
  have hint2 : IntervalIntegrable (fun t => B * (t / (t * (1 - t / sp)))) volume u v := by
    apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
    exact continuousOn_const.mul (continuousOn_id.div hcont_w (fun x hx => (hwt_pos x hx).ne'))
  have hle := intervalIntegral.integral_mono_on huv.le hintL (hint1.add hint2) hmono
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_div_quad hu huv.le hv, integral_t_div_quad hu huv.le hv] at hle
  exact hle

/-! ## Part 4: Computable Multi-Cell Uniform-Partition Quadrature -/

/-- Uniform grid point `a + (k/n) * (b - a)` with shared denominator `a.den * b.den * n`. -/
def gridPt (a b : Q) (n k : ℕ) : Q :=
  ⟨a.num * b.den * (n : ℤ) + (k : ℤ) * (b.num * a.den - a.num * b.den),
   a.den * b.den * (n : ℤ)⟩

lemma gridPt_den_pos {a b : Q} {n : ℕ} (ha : 0 < a.den) (hb : 0 < b.den) (hn : 0 < n) (k : ℕ) :
    0 < (gridPt a b n k).den := by
  simp only [gridPt]
  exact mul_pos (mul_pos ha hb) (by exact_mod_cast hn)

lemma gridPt_val {a b : Q} {n : ℕ} (ha : 0 < a.den) (hb : 0 < b.den) (hn : 0 < n) (k : ℕ) :
    (gridPt a b n k).val = a.val + ((k : ℝ) / (n : ℝ)) * (b.val - a.val) := by
  have ha' : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [gridPt, Q.val, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
  field_simp [ha', hb', hn']

def sumIval (f : ℕ → Ival) : ℕ → Ival
  | 0 => ⟨0, 0⟩
  | n + 1 => (sumIval f n).add (f n)

lemma sumIval_lo_le {f : ℕ → Ival} {g : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, ((f k).lo : ℝ) / (FPScale : ℝ) ≤ g k) :
    ((sumIval f n).lo : ℝ) / (FPScale : ℝ) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [sumIval]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumIval]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    simp only [Ival.add, Int.cast_add, add_div]
    linarith

lemma sumIval_hi_ge {f : ℕ → Ival} {g : ℕ → ℝ} {n : ℕ}
    (h : ∀ k < n, g k ≤ ((f k).hi : ℝ) / (FPScale : ℝ)) :
    ∑ k ∈ Finset.range n, g k ≤ ((sumIval f n).hi : ℝ) / (FPScale : ℝ) := by
  induction n with
  | zero => simp [sumIval]
  | succ m ih =>
    rw [Finset.sum_range_succ, sumIval]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    simp only [Ival.add, Int.cast_add, add_div]
    linarith

/-- Check validity of outer endpoints for `intLogAffTLo`/`intLogAffTHi`. -/
def affTOk (p q a b : Q) (n : ℕ) : Bool :=
  let fa := (p.mul a).add q
  let fb := (p.mul b).add q
  decide (0 < n) && decide (0 < a.den) && decide (0 < b.den) &&
  decide (0 < p.den) && decide (0 < q.den) &&
  decide (0 < a.num) && decide (a.num * b.den < b.num * a.den) &&
  decide (b.num * a.den ≤ a.num * b.den * 1000000000) &&
  decide (0 < fa.num) && decide (0 < fb.num) &&
  decide (fa.num ≤ fa.den * 1000000) && decide (fa.den ≤ fa.num * 1000000) &&
  decide (fb.num ≤ fb.den * 1000000) && decide (fb.den ≤ fb.num * 1000000)

/-- Check validity of outer endpoints for `intLogAffQuadLo`/`intLogAffQuadHi`. -/
def affQuadOk (sp p q a b : Q) (n : ℕ) : Bool :=
  affTOk p q a b n &&
  decide (0 < sp.den) && decide (0 < sp.num) &&
  decide (b.num * sp.den < sp.num * b.den) &&
  decide ((sp.num * a.den - a.num * sp.den) * b.den ≤
          (sp.num * b.den - b.num * sp.den) * a.den * 10000) &&
  decide (b.num * a.den ≤ a.num * b.den * 10000)

private lemma aff_cell_bounds {p q a b : Q} {n : ℕ} (hok : affTOk p q a b n = true)
    (t : Q) (htd : 0 < t.den) (hta : a.val ≤ t.val) (htb : t.val ≤ b.val) :
    let ft := (p.mul t).add q
    0 < ft.num ∧ 0 < ft.den ∧ ft.num ≤ ft.den * 1000000000 ∧ ft.den ≤ ft.num * 1000000000 ∧
      ft.val = p.val * t.val + q.val := by
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, had⟩, hbd⟩, hpd⟩, hqd⟩, han⟩, hab⟩, _⟩, hfan⟩, hfbn⟩, hfa1⟩, hfa2⟩, hfb1⟩, hfb2⟩ := hok
  set fa := (p.mul a).add q
  set fb := (p.mul b).add q
  set ft := (p.mul t).add q
  have hfad : 0 < fa.den := Q.add_den_pos (Q.mul_den_pos hpd had) hqd
  have hfbd : 0 < fb.den := Q.add_den_pos (Q.mul_den_pos hpd hbd) hqd
  have hftd : 0 < ft.den := Q.add_den_pos (Q.mul_den_pos hpd htd) hqd
  have hfa_val : fa.val = p.val * a.val + q.val := by
    rw [Q.add_val (Q.mul_den_pos hpd had) hqd, Q.mul_val]
  have hfb_val : fb.val = p.val * b.val + q.val := by
    rw [Q.add_val (Q.mul_den_pos hpd hbd) hqd, Q.mul_val]
  have hft_val : ft.val = p.val * t.val + q.val := by
    rw [Q.add_val (Q.mul_den_pos hpd htd) hqd, Q.mul_val]
  have hmin : min fa.val fb.val ≤ ft.val := by
    rw [hfa_val, hfb_val, hft_val]
    rcases le_or_gt 0 p.val with hp | hp
    · exact (min_le_left _ _).trans (by nlinarith)
    · exact (min_le_right _ _).trans (by nlinarith)
  have hmax : ft.val ≤ max fa.val fb.val := by
    rw [hfa_val, hfb_val, hft_val]
    rcases le_or_gt 0 p.val with hp | hp
    · exact (show p.val * t.val + q.val ≤ p.val * b.val + q.val by nlinarith).trans (le_max_right _ _)
    · exact (show p.val * t.val + q.val ≤ p.val * a.val + q.val by nlinarith).trans (le_max_left _ _)
  have hfa_lo : (1 : ℝ) / 1000000 ≤ fa.val := by
    rw [Q.val, div_le_div_iff₀ (by norm_num) (by exact_mod_cast hfad)]
    have : (fa.den : ℝ) ≤ (fa.num : ℝ) * 1000000 := by exact_mod_cast hfa2
    linarith
  have hfb_lo : (1 : ℝ) / 1000000 ≤ fb.val := by
    rw [Q.val, div_le_div_iff₀ (by norm_num) (by exact_mod_cast hfbd)]
    have : (fb.den : ℝ) ≤ (fb.num : ℝ) * 1000000 := by exact_mod_cast hfb2
    linarith
  have hfa_hi : fa.val ≤ 1000000 := by
    rw [Q.val, div_le_iff₀ (by exact_mod_cast hfad)]
    have : (fa.num : ℝ) ≤ (fa.den : ℝ) * 1000000 := by exact_mod_cast hfa1
    linarith
  have hfb_hi : fb.val ≤ 1000000 := by
    rw [Q.val, div_le_iff₀ (by exact_mod_cast hfbd)]
    have : (fb.num : ℝ) ≤ (fb.den : ℝ) * 1000000 := by exact_mod_cast hfb1
    linarith
  have hft_lo : (1 : ℝ) / 1000000 ≤ ft.val := (le_min hfa_lo hfb_lo).trans hmin
  have hft_hi : ft.val ≤ 1000000 := hmax.trans (max_le hfa_hi hfb_hi)
  have hftdR : (0 : ℝ) < (ft.den : ℝ) := by exact_mod_cast hftd
  have hft_pos : 0 < ft.num := by
    have : (0 : ℝ) < (ft.num : ℝ) / (ft.den : ℝ) := lt_of_lt_of_le (by norm_num) hft_lo
    have : (0 : ℝ) < (ft.num : ℝ) := (div_pos_iff_of_pos_right hftdR).mp this
    exact_mod_cast this
  have hft1 : ft.num ≤ ft.den * 1000000000 := by
    have h1 : (ft.num : ℝ) ≤ (ft.den : ℝ) * 1000000 := by
      have := (div_le_iff₀ hftdR).mp hft_hi; linarith
    have : (ft.num : ℝ) ≤ ((ft.den * 1000000000 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hft2 : ft.den ≤ ft.num * 1000000000 := by
    have h1 : (ft.den : ℝ) ≤ (ft.num : ℝ) * 1000000 := by
      have := (div_le_div_iff₀ (by norm_num) hftdR).mp hft_lo; linarith
    have : (ft.den : ℝ) ≤ ((ft.num * 1000000000 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  exact ⟨hft_pos, hftd, hft1, hft2, hft_val⟩


private lemma gridCell_basic {p q a b : Q} {n k : ℕ} (hok : affTOk p q a b n = true) (hk : k < n) :
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    0 < a.val ∧ a.val ≤ u.val ∧ u.val < v.val ∧ v.val ≤ b.val ∧
      0 < u.den ∧ 0 < u.num ∧ 0 < v.num ∧ 0 < v.num - u.num ∧
      (logPos v.num u.num).mem (Real.log (v.val / u.val)) := by
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, had⟩, hbd⟩, _⟩, _⟩, han⟩, hab⟩, hratio⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hok
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have ha0 : 0 < a.val := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have habR : a.val < b.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hbd)]
    exact_mod_cast hab
  have hu_ge : a.val ≤ u.val := by
    rw [gridPt_val had hbd hn]; nlinarith [show (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) by positivity]
  have hv_le : v.val ≤ b.val := by
    rw [gridPt_val had hbd hn]
    have hkn : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk
    nlinarith
  have huv : u.val < v.val := by
    rw [gridPt_val had hbd hn, gridPt_val had hbd hn]
    have hlt : (k : ℝ) / (n : ℝ) < ((k + 1 : ℕ) : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right (by push_cast; linarith) (by exact_mod_cast hn)
    nlinarith
  have hu0 : 0 < u.val := ha0.trans_le hu_ge
  have hden_eq : u.den = v.den := rfl
  have hD : 0 < u.den := gridPt_den_pos had hbd hn k
  have hun_pos : 0 < u.num := by
    have : (0 : ℝ) < (u.num : ℝ) := (div_pos_iff_of_pos_right (by exact_mod_cast hD)).mp hu0
    exact_mod_cast this
  have hdu_pos : 0 < v.num - u.num := by
    have : (u.num : ℝ) < (v.num : ℝ) := by
      have := huv; simp only [Q.val, hden_eq] at this
      exact (div_lt_div_iff_of_pos_right (by exact_mod_cast hD)).mp this
    exact_mod_cast (sub_pos.mpr this)
  have hvn_pos : 0 < v.num := by omega
  have hvu_eq : (v.num : ℝ) / (u.num : ℝ) = v.val / u.val := by
    simp only [Q.val, hden_eq]; field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
  have hvn_rat : v.num ≤ u.num * 1000000000 := by
    have hba : v.val / u.val ≤ b.val / a.val := div_le_div₀ (ha0.trans habR).le hv_le ha0 hu_ge
    have hba2 : b.val / a.val ≤ 1000000000 := by
      rw [Q.val, Q.val, div_div_div_eq, div_le_iff₀ (mul_pos (by exact_mod_cast hbd) (by exact_mod_cast han))]
      have : ((b.num * a.den : ℤ) : ℝ) ≤ ((a.num * b.den * 1000000000 : ℤ) : ℝ) := by exact_mod_cast hratio
      push_cast at this; linarith
    have h1 : (v.num : ℝ) / (u.num : ℝ) ≤ 1000000000 := hvu_eq ▸ hba.trans hba2
    have h2 : (v.num : ℝ) ≤ (u.num : ℝ) * 1000000000 := by
      have := (div_le_iff₀ (by exact_mod_cast hun_pos)).mp h1; linarith
    exact_mod_cast h2
  have hLvu : (logPos v.num u.num).mem (Real.log (v.val / u.val)) := by
    rw [← hvu_eq]; exact logPos_mem hvn_pos hun_pos hvn_rat (by nlinarith)
  exact ⟨ha0, hu_ge, huv, hv_le, hD, hun_pos, hvn_pos, hdu_pos, hLvu⟩

private lemma aff_midpoint_AB {p q a b : Q} {n k : ℕ} (hok : affTOk p q a b n = true) (hk : k < n) :
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let m : Q := ⟨u.num + v.num, 2 * u.den⟩
    let fm := (p.mul m).add q
    let pm := p.mul m
    m.val = (u.val + v.val) / 2 ∧
      ((ivLog fm).sub (Ival.ofRat (pm.num * fm.den) (pm.den * fm.num))).mem
        (Real.log (p.val * m.val + q.val) - p.val * m.val / (p.val * m.val + q.val)) ∧
      (Ival.ofRat (p.num * fm.den) (p.den * fm.num)).mem (p.val / (p.val * m.val + q.val)) := by
  have hok0 := hok
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hpd⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hok
  have ⟨_, hu_ge, huv, hv_le, hD, _, _, _, _⟩ := gridCell_basic hok0 hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  set m : Q := ⟨u.num + v.num, 2 * u.den⟩
  have hm_den : 0 < m.den := by simp only [m]; omega
  have hden_eq : u.den = v.den := rfl
  have hm_val : m.val = (u.val + v.val) / 2 := by
    simp only [m, Q.val, hden_eq, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
  have ⟨hfm_p, hfm_d, hfm1, hfm2, hfm_v⟩ := aff_cell_bounds hok0 m hm_den (by linarith) (by linarith)
  set fm := (p.mul m).add q
  set pm := p.mul m
  have hpm_d : 0 < pm.den := Q.mul_den_pos hpd hm_den
  have hlogM : (ivLog fm).mem (Real.log (p.val * m.val + q.val)) := by
    rw [← hfm_v]; exact ivLog_mem hfm_p hfm_d hfm1 hfm2
  have hpm_rat : (Ival.ofRat (pm.num * fm.den) (pm.den * fm.num)).mem
      (p.val * m.val / (p.val * m.val + q.val)) := by
    have h := Ival.ofRat_mem (p := pm.num * fm.den) (q := pm.den * fm.num) (mul_pos hpm_d hfm_p)
    have h1 : ((pm.num * fm.den : ℤ) : ℝ) / ((pm.den * fm.num : ℤ) : ℝ) = pm.val / fm.val := by
      simp only [Q.val, Int.cast_mul]
      field_simp [show (pm.den : ℝ) ≠ 0 by exact_mod_cast hpm_d.ne',
        show (fm.den : ℝ) ≠ 0 by exact_mod_cast hfm_d.ne',
        show (fm.num : ℝ) ≠ 0 by exact_mod_cast hfm_p.ne']
    have h2 : pm.val / fm.val = p.val * m.val / (p.val * m.val + q.val) := by
      rw [hfm_v]; exact congrArg (· / _) (Q.mul_val p m)
    rw [h1, h2] at h; exact h
  have hB_rat : (Ival.ofRat (p.num * fm.den) (p.den * fm.num)).mem
      (p.val / (p.val * m.val + q.val)) := by
    have h := Ival.ofRat_mem (p := p.num * fm.den) (q := p.den * fm.num) (mul_pos hpd hfm_p)
    have h1 : ((p.num * fm.den : ℤ) : ℝ) / ((p.den * fm.num : ℤ) : ℝ) = p.val / fm.val := by
      simp only [Q.val, Int.cast_mul]
      field_simp [show (p.den : ℝ) ≠ 0 by exact_mod_cast hpd.ne',
        show (fm.den : ℝ) ≠ 0 by exact_mod_cast hfm_d.ne',
        show (fm.num : ℝ) ≠ 0 by exact_mod_cast hfm_p.ne']
    rw [h1, hfm_v] at h; exact h
  exact ⟨hm_val, Ival.sub_mem hlogM hpm_rat, hB_rat⟩

private lemma affT_split {p q a b : Q} {n : ℕ} (hok : affTOk p q a b n = true) :
    ∑ k ∈ Finset.range n,
      ∫ t in (gridPt a b n k).val..(gridPt a b n (k + 1)).val, Real.log (p.val * t + q.val) / t =
    ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / t := by
  have hok0 := hok
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, had⟩, hbd⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hok
  have h0 : (gridPt a b n 0).val = a.val := by rw [gridPt_val had hbd hn]; simp
  have hn_eq : (gridPt a b n n).val = b.val := by
    rw [gridPt_val had hbd hn]; rw [div_self (by exact_mod_cast hn.ne')]; ring
  rw [← h0, ← hn_eq]
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro k hk
  have ⟨ha0, hu_ge, huv, hv_le, hD, _, _, _, _⟩ := gridCell_basic hok0 hk
  have ⟨hfu_p, hfu_d, _, _, hfu_v⟩ := aff_cell_bounds hok0 (gridPt a b n k) hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, _, _, hfv_v⟩ := aff_cell_bounds hok0 (gridPt a b n (k + 1)) hD (hu_ge.trans huv.le) hv_le
  apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
  exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
    (fun x (hx : x ∈ Set.Icc _ _) => (aff_pos_on_Icc huv hx
      (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
      (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))).ne')).div
    continuousOn_id (fun x (hx : x ∈ Set.Icc _ _) => (lt_of_lt_of_le (ha0.trans_le hu_ge) hx.1).ne')

def intLogAffTLo (p q a b : Q) (n : ℕ) : Ival :=
  sumIval (fun k =>
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let Lvu := logPos v.num u.num
    let du := v.num - u.num
    let Wu := (Lvu.scaleQ v.num du).sub (Ival.ofInt 1)
    let Wv := (Ival.ofInt 1).sub (Lvu.scaleQ u.num du)
    let fu := (p.mul u).add q
    let fv := (p.mul v).add q
    ((ivLog fu).mul Wu).add ((ivLog fv).mul Wv)) n

lemma intLogAffTLo_le {p q a b : Q} {n : ℕ} (hok : affTOk p q a b n = true) :
    ((intLogAffTLo p q a b n).lo : ℝ) / (FPScale : ℝ) ≤
      ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / t := by
  rw [← affT_split hok]
  apply sumIval_lo_le
  intro k hk
  have ⟨ha0, hu_ge, huv, hv_le, hD, _, _, hdu_pos, hLvu⟩ := gridCell_basic hok hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have hden_eq : u.den = v.den := rfl
  have hvdu : (v.num : ℝ) / ((v.num - u.num : ℤ) : ℝ) = v.val / (v.val - u.val) := by
    simp only [Q.val, hden_eq, Int.cast_sub]; field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
  have hudu : (u.num : ℝ) / ((v.num - u.num : ℤ) : ℝ) = u.val / (v.val - u.val) := by
    simp only [Q.val, hden_eq, Int.cast_sub]; field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
  have hWu : ((logPos v.num u.num).scaleQ v.num (v.num - u.num) |>.sub (Ival.ofInt 1)).mem
      (v.val / (v.val - u.val) * Real.log (v.val / u.val) - 1) := by
    rw [← hvdu]
    exact Ival.sub_mem (Ival.scaleQ_mem hLvu hdu_pos) (by simpa using Ival.ofInt_mem 1)
  have hWv : ((Ival.ofInt 1).sub ((logPos v.num u.num).scaleQ u.num (v.num - u.num))).mem
      (1 - u.val / (v.val - u.val) * Real.log (v.val / u.val)) := by
    rw [← hudu]
    exact Ival.sub_mem (by simpa using Ival.ofInt_mem 1) (Ival.scaleQ_mem hLvu hdu_pos)
  have ⟨hfu_p, hfu_d, hfu1, hfu2, hfu_v⟩ := aff_cell_bounds hok u hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, hfv1, hfv2, hfv_v⟩ := aff_cell_bounds hok v hD (hu_ge.trans huv.le) hv_le
  have hlogU : (ivLog ((p.mul u).add q)).mem (Real.log (p.val * u.val + q.val)) := by
    rw [← hfu_v]; exact ivLog_mem hfu_p hfu_d hfu1 hfu2
  have hlogV : (ivLog ((p.mul v).add q)).mem (Real.log (p.val * v.val + q.val)) := by
    rw [← hfv_v]; exact ivLog_mem hfv_p hfv_d hfv1 hfv2
  have htot := Ival.add_mem (Ival.mul_mem hlogU hWu) (Ival.mul_mem hlogV hWv)
  have hcell := integral_log_aff_div_t_ge_cell (ha0.trans_le hu_ge) huv
    (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
    (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))
  exact htot.1.trans hcell

def intLogAffTHi (p q a b : Q) (n : ℕ) : Ival :=
  sumIval (fun k =>
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let m : Q := ⟨u.num + v.num, 2 * u.den⟩
    let fm := (p.mul m).add q
    let pm := p.mul m
    let A := (ivLog fm).sub (Ival.ofRat (pm.num * fm.den) (pm.den * fm.num))
    let B := Ival.ofRat (p.num * fm.den) (p.den * fm.num)
    let Lvu := logPos v.num u.num
    (A.mul Lvu).add (B.scaleQ (v.num - u.num) u.den)) n

lemma intLogAffTHi_ge {p q a b : Q} {n : ℕ} (hok : affTOk p q a b n = true) :
    ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / t ≤
      ((intLogAffTHi p q a b n).hi : ℝ) / (FPScale : ℝ) := by
  rw [← affT_split hok]
  apply sumIval_hi_ge
  intro k hk
  have ⟨ha0, hu_ge, huv, hv_le, hD, _, _, _, hLvu⟩ := gridCell_basic hok hk
  have ⟨hm_val, hA, hB⟩ := aff_midpoint_AB hok hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have hden_eq : u.den = v.den := rfl
  have ⟨hfu_p, hfu_d, _, _, hfu_v⟩ := aff_cell_bounds hok u hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, _, _, hfv_v⟩ := aff_cell_bounds hok v hD (hu_ge.trans huv.le) hv_le
  have hvu_sub : ((v.num - u.num : ℤ) : ℝ) / (u.den : ℝ) = v.val - u.val := by
    simp only [Q.val, hden_eq, Int.cast_sub, sub_div]
  have hBterm := Ival.scaleQ_mem hB (p := v.num - u.num) hD
  rw [hvu_sub, mul_comm] at hBterm
  have htot := Ival.add_mem (Ival.mul_mem hA hLvu) hBterm
  have hcell := integral_log_aff_div_t_le_cell (ha0.trans_le hu_ge) huv
    (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
    (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))
  rw [← hm_val] at hcell
  exact hcell.trans htot.2

private lemma affQuad_split {sp p q a b : Q} {n : ℕ} (hok : affQuadOk sp p q a b n = true) :
    ∑ k ∈ Finset.range n,
      ∫ t in (gridPt a b n k).val..(gridPt a b n (k + 1)).val,
        Real.log (p.val * t + q.val) / (t * (1 - t / sp.val)) =
    ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / (t * (1 - t / sp.val)) := by
  simp only [affQuadOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hokT, hspd⟩, _⟩, hbsp⟩, _⟩, _⟩ := hok
  have hok0 := hokT
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hokT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, had⟩, hbd⟩, _⟩, _⟩, han⟩, hab⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hokT
  have ha0 : 0 < a.val := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have habR : a.val < b.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hbd)]
    exact_mod_cast hab
  have hbspR : b.val < sp.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast hbd) (by exact_mod_cast hspd)]
    exact_mod_cast hbsp
  have hsp0 : 0 < sp.val := lt_trans (lt_trans ha0 habR) hbspR
  have h0 : (gridPt a b n 0).val = a.val := by rw [gridPt_val had hbd hn]; simp
  have hn_eq : (gridPt a b n n).val = b.val := by
    rw [gridPt_val had hbd hn]; rw [div_self (by exact_mod_cast hn.ne')]; ring
  rw [← h0, ← hn_eq]
  apply intervalIntegral.sum_integral_adjacent_intervals
  intro k hk
  have ⟨_, hu_ge, huv, hv_le, hD, _, _, _, _⟩ := gridCell_basic hok0 hk
  have ⟨hfu_p, hfu_d, _, _, hfu_v⟩ := aff_cell_bounds hok0 (gridPt a b n k) hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, _, _, hfv_v⟩ := aff_cell_bounds hok0 (gridPt a b n (k + 1)) hD (hu_ge.trans huv.le) hv_le
  apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le huv.le]
  exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).log
    (fun x (hx : x ∈ Set.Icc _ _) => (aff_pos_on_Icc huv hx
      (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
      (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))).ne')).div
    (continuousOn_id.mul (continuousOn_const.sub (continuousOn_id.div_const sp.val)))
    (fun x (hx : x ∈ Set.Icc _ _) => mul_ne_zero (lt_of_lt_of_le (ha0.trans_le hu_ge) hx.1).ne'
      (ne_of_gt (sub_pos.mpr ((div_lt_one hsp0).mpr (by linarith [hx.2, hv_le, hbspR])))))

private lemma affQuad_cell_logs {sp p q a b : Q} {n k : ℕ}
    (hok : affQuadOk sp p q a b n = true) (hk : k < n) :
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let su := sp.num * u.den - u.num * sp.den
    let sv := sp.num * u.den - v.num * sp.den
    v.val < sp.val ∧
      (logPos (v.num * su) (u.num * sv)).mem
        (Real.log (v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)))) ∧
      ((logPos su sv).scaleQ sp.num sp.den).mem
        (sp.val * Real.log ((sp.val - u.val) / (sp.val - v.val))) := by
  simp only [affQuadOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨hokT, hspd⟩, _⟩, hbsp⟩, hsp_rat⟩, hba_rat⟩ := hok
  have hok0 := hokT
  simp only [affTOk, Bool.and_eq_true, decide_eq_true_eq] at hokT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, had⟩, hbd⟩, _⟩, _⟩, han⟩, hab⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hokT
  have ⟨ha0, hu_ge, huv, hv_le, hD, hun_pos, hvn_pos, hdu_pos, _⟩ := gridCell_basic hok0 hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have hden_eq : u.den = v.den := rfl
  have habR : a.val < b.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast had) (by exact_mod_cast hbd)]
    exact_mod_cast hab
  have hbspR : b.val < sp.val := by
    rw [Q.val, Q.val, div_lt_div_iff₀ (by exact_mod_cast hbd) (by exact_mod_cast hspd)]
    exact_mod_cast hbsp
  have hv_sp : v.val < sp.val := hv_le.trans_lt hbspR
  set su := sp.num * u.den - u.num * sp.den
  set sv := sp.num * u.den - v.num * sp.den
  have hsu_eq : (su : ℝ) / ((u.den * sp.den : ℤ) : ℝ) = sp.val - u.val := by
    simp only [su, Q.val, Int.cast_sub, Int.cast_mul]
    field_simp [show (u.den : ℝ) ≠ 0 by exact_mod_cast hD.ne',
      show (sp.den : ℝ) ≠ 0 by exact_mod_cast hspd.ne']
  have hsv_eq : (sv : ℝ) / ((u.den * sp.den : ℤ) : ℝ) = sp.val - v.val := by
    simp only [sv, Q.val, hden_eq, Int.cast_sub, Int.cast_mul]
    field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne',
      show (sp.den : ℝ) ≠ 0 by exact_mod_cast hspd.ne']
  have hsv_pos : 0 < sv := by
    have h1 : (0 : ℝ) < (sv : ℝ) / ((u.den * sp.den : ℤ) : ℝ) := by rw [hsv_eq]; linarith
    have h2 : (0 : ℝ) < (sv : ℝ) :=
      (div_pos_iff_of_pos_right (by exact_mod_cast mul_pos hD hspd)).mp h1
    exact_mod_cast h2
  have hsu_ge : sv ≤ su := by simp only [su, sv]; nlinarith
  have hsu_pos : 0 < su := lt_of_lt_of_le hsv_pos hsu_ge
  have hsu_rat_R : (sp.val - u.val) / (sp.val - v.val) ≤ 10000 := by
    have h1 : (sp.val - u.val) / (sp.val - v.val) ≤ (sp.val - a.val) / (sp.val - b.val) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 : (sp.val - a.val) / (sp.val - b.val) ≤ 10000 := by
      have hsa : sp.val - a.val = ((sp.num * a.den - a.num * sp.den : ℤ) : ℝ) / ((a.den * sp.den : ℤ) : ℝ) := by
        simp only [Q.val, Int.cast_sub, Int.cast_mul]
        field_simp [show (a.den : ℝ) ≠ 0 by exact_mod_cast had.ne',
          show (sp.den : ℝ) ≠ 0 by exact_mod_cast hspd.ne']
      have hsb : sp.val - b.val = ((sp.num * b.den - b.num * sp.den : ℤ) : ℝ) / ((b.den * sp.den : ℤ) : ℝ) := by
        simp only [Q.val, Int.cast_sub, Int.cast_mul]
        field_simp [show (b.den : ℝ) ≠ 0 by exact_mod_cast hbd.ne',
          show (sp.den : ℝ) ≠ 0 by exact_mod_cast hspd.ne']
      have hsb_pos : (0 : ℝ) < (sp.num * b.den - b.num * sp.den : ℤ) := by
        have : 0 < sp.val - b.val := by linarith
        rw [hsb] at this
        exact (div_pos_iff_of_pos_right (by exact_mod_cast mul_pos hbd hspd)).mp this
      rw [hsa, hsb, div_le_iff₀ (div_pos hsb_pos (by exact_mod_cast mul_pos hbd hspd))]
      have hcast : (((sp.num * a.den - a.num * sp.den) * b.den : ℤ) : ℝ) ≤
          (((sp.num * b.den - b.num * sp.den) * a.den * 10000 : ℤ) : ℝ) := by exact_mod_cast hsp_rat
      rw [div_le_iff₀ (by exact_mod_cast mul_pos had hspd)]
      have hrew : 10000 * (((sp.num * b.den - b.num * sp.den : ℤ) : ℝ) / ((b.den * sp.den : ℤ) : ℝ)) *
          ((a.den * sp.den : ℤ) : ℝ) =
          (((sp.num * b.den - b.num * sp.den) * a.den * 10000 : ℤ) : ℝ) / (b.den : ℝ) := by
        push_cast; field_simp [show (b.den : ℝ) ≠ 0 by exact_mod_cast hbd.ne',
          show (sp.den : ℝ) ≠ 0 by exact_mod_cast hspd.ne']
      rw [hrew, le_div_iff₀ (by exact_mod_cast hbd)]
      push_cast at hcast ⊢; linarith
    exact h1.trans h2
  have hvu_rat_R : v.val / u.val ≤ 10000 := by
    have h1 : v.val / u.val ≤ b.val / a.val := div_le_div₀ (ha0.trans habR).le hv_le ha0 hu_ge
    have h2 : b.val / a.val ≤ 10000 := by
      rw [Q.val, Q.val, div_div_div_eq, div_le_iff₀ (mul_pos (by exact_mod_cast hbd) (by exact_mod_cast han))]
      have : ((b.num * a.den : ℤ) : ℝ) ≤ ((a.num * b.den * 10000 : ℤ) : ℝ) := by exact_mod_cast hba_rat
      push_cast at this; linarith
    exact h1.trans h2
  have hsu_div_sv : (su : ℝ) / (sv : ℝ) = (sp.val - u.val) / (sp.val - v.val) := by
    rw [← hsu_eq, ← hsv_eq]
    field_simp [show ((u.den * sp.den : ℤ) : ℝ) ≠ 0 by exact_mod_cast (mul_pos hD hspd).ne']
  have hsu_bound : su ≤ sv * 1000000000 := by
    have hsvR : (0 : ℝ) < (sv : ℝ) := by exact_mod_cast hsv_pos
    have h1 : (su : ℝ) ≤ (sv : ℝ) * 10000 := by
      have := (div_le_iff₀ hsvR).mp (hsu_div_sv.symm ▸ hsu_rat_R); linarith
    have : (su : ℝ) ≤ ((sv * 1000000000 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hwt_eq : ((v.num * su : ℤ) : ℝ) / ((u.num * sv : ℤ) : ℝ) =
      v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)) := by
    have hvu_eq : (v.num : ℝ) / (u.num : ℝ) = v.val / u.val := by
      simp only [Q.val, hden_eq]; field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne']
    calc ((v.num * su : ℤ) : ℝ) / ((u.num * sv : ℤ) : ℝ)
        = ((v.num : ℝ) / (u.num : ℝ)) * ((su : ℝ) / (sv : ℝ)) := by push_cast; ring
      _ = (v.val / u.val) * ((sp.val - u.val) / (sp.val - v.val)) := by rw [hvu_eq, hsu_div_sv]
      _ = v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)) := div_mul_div_comm _ _ _ _
  have hwt_bound : v.num * su ≤ u.num * sv * 1000000000 := by
    have hprod : (v.val / u.val) * ((sp.val - u.val) / (sp.val - v.val)) ≤ 10000 * 10000 :=
      mul_le_mul hvu_rat_R hsu_rat_R (div_nonneg (by linarith) (by linarith)) (by norm_num)
    have h1 : ((v.num * su : ℤ) : ℝ) / ((u.num * sv : ℤ) : ℝ) ≤ 1000000000 := by
      rw [hwt_eq, ← div_mul_div_comm]; linarith
    have h2 : ((v.num * su : ℤ) : ℝ) ≤ ((u.num * sv * 1000000000 : ℤ) : ℝ) := by
      have := (div_le_iff₀ (by exact_mod_cast mul_pos hun_pos hsv_pos)).mp h1
      push_cast at this ⊢; linarith
    exact_mod_cast h2
  have hLwt : (logPos (v.num * su) (u.num * sv)).mem
      (Real.log (v.val * (sp.val - u.val) / (u.val * (sp.val - v.val)))) := by
    rw [← hwt_eq]
    exact logPos_mem (mul_pos hvn_pos hsu_pos) (mul_pos hun_pos hsv_pos) hwt_bound
      (by nlinarith [mul_le_mul (show u.num ≤ v.num by omega) hsu_ge hsv_pos.le hvn_pos.le])
  have hLs : ((logPos su sv).scaleQ sp.num sp.den).mem
      (sp.val * Real.log ((sp.val - u.val) / (sp.val - v.val))) := by
    have hL : (logPos su sv).mem (Real.log ((sp.val - u.val) / (sp.val - v.val))) := by
      rw [← hsu_div_sv]; exact logPos_mem hsu_pos hsv_pos hsu_bound (by nlinarith)
    exact Ival.scaleQ_mem hL hspd
  exact ⟨hv_sp, hLwt, hLs⟩

def intLogAffQuadLo (sp p q a b : Q) (n : ℕ) : Ival :=
  sumIval (fun k =>
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let D := u.den
    let su := sp.num * D - u.num * sp.den
    let sv := sp.num * D - v.num * sp.den
    let Lwt := logPos (v.num * su) (u.num * sv)
    let Ls := (logPos su sv).scaleQ sp.num sp.den
    let du := v.num - u.num
    let Wu := ((Lwt.scaleQ v.num D).sub Ls).scaleQ D du
    let Wv := (Ls.sub (Lwt.scaleQ u.num D)).scaleQ D du
    let fu := (p.mul u).add q
    let fv := (p.mul v).add q
    ((ivLog fu).mul Wu).add ((ivLog fv).mul Wv)) n

lemma intLogAffQuadLo_le {sp p q a b : Q} {n : ℕ} (hok : affQuadOk sp p q a b n = true) :
    ((intLogAffQuadLo sp p q a b n).lo : ℝ) / (FPScale : ℝ) ≤
      ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / (t * (1 - t / sp.val)) := by
  have hokT : affTOk p q a b n = true := by
    simp only [affQuadOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [← affQuad_split hok]
  apply sumIval_lo_le
  intro k hk
  have ⟨ha0, hu_ge, huv, hv_le, hD, _, _, hdu_pos, _⟩ := gridCell_basic hokT hk
  have ⟨hv_sp, hLwt, hLs⟩ := affQuad_cell_logs hok hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have hden_eq : u.den = v.den := rfl
  have hD_du : (u.den : ℝ) / ((v.num - u.num : ℤ) : ℝ) = 1 / (v.val - u.val) := by
    simp only [Q.val, hden_eq, Int.cast_sub]
    field_simp [show (v.den : ℝ) ≠ 0 by exact_mod_cast hD.ne',
      show (v.num : ℝ) - (u.num : ℝ) ≠ 0 by exact_mod_cast hdu_pos.ne']
  have hWu := Ival.scaleQ_mem (Ival.sub_mem (Ival.scaleQ_mem hLwt (p := v.num) hD) hLs) (p := u.den) hdu_pos
  have hv_eq : (v.num : ℝ) / (u.den : ℝ) = v.val := rfl
  rw [hv_eq, hD_du, one_div_mul_eq_div] at hWu
  have hWv := Ival.scaleQ_mem (Ival.sub_mem hLs (Ival.scaleQ_mem hLwt (p := u.num) hD)) (p := u.den) hdu_pos
  have hu_eq : (u.num : ℝ) / (u.den : ℝ) = u.val := rfl
  rw [hu_eq, hD_du, one_div_mul_eq_div] at hWv
  have ⟨hfu_p, hfu_d, hfu1, hfu2, hfu_v⟩ := aff_cell_bounds hokT u hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, hfv1, hfv2, hfv_v⟩ := aff_cell_bounds hokT v hD (hu_ge.trans huv.le) hv_le
  have hlogU : (ivLog ((p.mul u).add q)).mem (Real.log (p.val * u.val + q.val)) := by
    rw [← hfu_v]; exact ivLog_mem hfu_p hfu_d hfu1 hfu2
  have hlogV : (ivLog ((p.mul v).add q)).mem (Real.log (p.val * v.val + q.val)) := by
    rw [← hfv_v]; exact ivLog_mem hfv_p hfv_d hfv1 hfv2
  have htot := Ival.add_mem (Ival.mul_mem hlogU hWu) (Ival.mul_mem hlogV hWv)
  have hcell := integral_log_aff_div_quad_ge_cell (ha0.trans_le hu_ge) huv hv_sp
    (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
    (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))
  exact htot.1.trans hcell

def intLogAffQuadHi (sp p q a b : Q) (n : ℕ) : Ival :=
  sumIval (fun k =>
    let u := gridPt a b n k
    let v := gridPt a b n (k + 1)
    let D := u.den
    let m : Q := ⟨u.num + v.num, 2 * D⟩
    let fm := (p.mul m).add q
    let pm := p.mul m
    let A := (ivLog fm).sub (Ival.ofRat (pm.num * fm.den) (pm.den * fm.num))
    let B := Ival.ofRat (p.num * fm.den) (p.den * fm.num)
    let su := sp.num * D - u.num * sp.den
    let sv := sp.num * D - v.num * sp.den
    let Lwt := logPos (v.num * su) (u.num * sv)
    let Ls := (logPos su sv).scaleQ sp.num sp.den
    (A.mul Lwt).add (B.mul Ls)) n

lemma intLogAffQuadHi_ge {sp p q a b : Q} {n : ℕ} (hok : affQuadOk sp p q a b n = true) :
    ∫ t in a.val..b.val, Real.log (p.val * t + q.val) / (t * (1 - t / sp.val)) ≤
      ((intLogAffQuadHi sp p q a b n).hi : ℝ) / (FPScale : ℝ) := by
  have hokT : affTOk p q a b n = true := by
    simp only [affQuadOk, Bool.and_eq_true] at hok; exact hok.1.1.1.1.1
  rw [← affQuad_split hok]
  apply sumIval_hi_ge
  intro k hk
  have ⟨ha0, hu_ge, huv, hv_le, hD, _, _, _, _⟩ := gridCell_basic hokT hk
  have ⟨hv_sp, hLwt, hLs⟩ := affQuad_cell_logs hok hk
  have ⟨hm_val, hA, hB⟩ := aff_midpoint_AB hokT hk
  set u := gridPt a b n k
  set v := gridPt a b n (k + 1)
  have ⟨hfu_p, hfu_d, _, _, hfu_v⟩ := aff_cell_bounds hokT u hD hu_ge (huv.le.trans hv_le)
  have ⟨hfv_p, hfv_d, _, _, hfv_v⟩ := aff_cell_bounds hokT v hD (hu_ge.trans huv.le) hv_le
  have htot := Ival.add_mem (Ival.mul_mem hA hLwt) (Ival.mul_mem hB hLs)
  have hcell := integral_log_aff_div_quad_le_cell (ha0.trans_le hu_ge) huv hv_sp
    (by rw [← hfu_v]; exact div_pos (by exact_mod_cast hfu_p) (by exact_mod_cast hfu_d))
    (by rw [← hfv_v]; exact div_pos (by exact_mod_cast hfv_p) (by exact_mod_cast hfv_d))
  rw [← hm_val] at hcell
  exact hcell.trans htot.2

end Chen1978.CertAux
