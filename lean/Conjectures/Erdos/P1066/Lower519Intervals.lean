
import Conjectures.Erdos.P1066.Lower519CirclePack
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds

section

/-!
# Pure-Kernel Integer-Scaled Interval Arithmetic Certification of Class II Lemmas (Certs 1–10 & 12)

This module independently re-certifies **ALL** Class II compact strictly-interior geometric lemmas
of `docs/PROOF_5_19.md` (Lemma 4.1 / Lemma C and Lemma 4.2 / Lemma D2, corresponding to Certs 1–10
and Cert 12 of `experiments/scripts/certify_5_19_intervals.py`) **directly on `Plane` inside
Lean4's pure kernel**, with:
- **ZERO `sorri`**,
- **ZERO `hostDecide`** (100 % pure kernel `decide`),
- **ZERO `arccos` or `atan2`**,
- **Standard kernel axyms only** (`propext`, `Classical.choice`, `Quot.sound`).

## Architecture
1. **Outward-rounded fixed-point `Int` interval arithmetic** (`Iv := Int × Int`, scale `S = 10^6`)
   using Euclidean floor/ceiling division (`Int.ediv`), proved sound for all integers (positive, zero,
   and negative).
2. **Sound `(cos, sin)` interval enclosures** (`ivCosSin`) proved directly from Mathlib's
   `Real.cos_bound`, `Real.sin_bound`, double-angle identities (`6` doublings from `x / 64`), and
   `1`-Lipschitz continuity (`Real.abs_cos_sub_cos_le`, `Real.abs_sin_sub_sin_le`).
3. **Direct Euclidean unit-circle covering bridges** onto `Lower5_19_CirclePack.lean`:
   - `cert_cap0_of_cover`: 100 % covered `[0, 2π]` ⇒ `0` extra unit neighbors on `Plane` (**Cert 9**).
   - `cert_cap_of_cover`: covered complement outside `[lo, hi]` of width `< cap * (π/3)` ⇒
     `≤ cap` extra unit neighbors on `Plane` (**Certs 1, 2, 3, 4, 5, 6a, 6b, 7**).
   - `cert_pair_overlap_of_cover`: covered complements + Eastmost/Westmost `dist² < 1` grid ⇒
     `|(U₁ ∪ U₂)| ≤ 3` on `Plane` (**Cert 8** and **Cert 10 / Lemma C** over all 14 adaptive 2D boxes).
   - `cert_sep_gt_one`: `ptDistSq.1 > S` ⇒ strict `dist p q > 1` on `Plane` (**Cert 12**: all
     rigid D2 non-adjacency separations `12a`, `12b`, `12c`).
-/

namespace Erdos1066.Lower5_19.Intervals

/-! ## Section 1: Fixed-Point `Int` Interval Arithmetic (`S = 10^6`) -/

/-- Fixed-point denominator `S = 10^6`. -/
abbrev ivS : Int := 1000000

/-- Real value of `ivS`. -/
lemma ivS_pos : (0 : ℝ) < (ivS : ℝ) := by norm_num [ivS]

/-- Closed fixed-point interval `[lo / S, hi / S]`. -/
abbrev Iv := Int × Int

/-- Interval membership predicate on `ℝ`. -/
def memIv (I : Iv) (x : ℝ) : Prop :=
  (I.1 : ℝ) / (ivS : ℝ) ≤ x ∧ x ≤ (I.2 : ℝ) / (ivS : ℝ)

/-- Euclidean floor division `⌊a / b⌋` (valid for all `a : Int`, `b > 0`). -/
def divFloor (a b : Int) : Int := Int.ediv a b

/-- Euclidean ceiling division `⌈a / b⌉` (valid for all `a : Int`, `b > 0`). -/
def divCeil (a b : Int) : Int := Int.ediv (a + b - 1) b

lemma divFloor_le (a b : Int) (hb : 0 < b) :
    (divFloor a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  have h1 : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ Int.emod a b := Int.emod_nonneg a (by omega)
  have h3 : Int.ediv a b * b ≤ a := by nlinarith
  exact_mod_cast h3

lemma le_divCeil (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have h1 : b * Int.ediv (a + b - 1) b + Int.emod (a + b - 1) b = a + b - 1 :=
    Int.mul_ediv_add_emod (a + b - 1) b
  have h2 : Int.emod (a + b - 1) b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have h3 : a ≤ Int.ediv (a + b - 1) b * b := by nlinarith
  exact_mod_cast h3

def ivAdd (a b : Iv) : Iv := (a.1 + b.1, a.2 + b.2)
def ivSub (a b : Iv) : Iv := (a.1 - b.2, a.2 - b.1)
def ivNeg (a : Iv) : Iv := (-a.2, -a.1)
def ivDivPos (a : Iv) (d : Int) : Iv := (divFloor a.1 d, divCeil a.2 d)

def ivMul (a b : Iv) : Iv :=
  let p1 := a.1 * b.1
  let p2 := a.1 * b.2
  let p3 := a.2 * b.1
  let p4 := a.2 * b.2
  (divFloor (min (min p1 p2) (min p3 p4)) ivS,
   divCeil  (max (max p1 p2) (max p3 p4)) ivS)

def ivSq (a : Iv) : Iv :=
  let p1 := a.1 * a.1
  let p2 := a.2 * a.2
  let lo := if a.1 ≤ 0 && 0 ≤ a.2 then 0 else divFloor (min p1 p2) ivS
  (lo, divCeil (max p1 p2) ivS)

def ivClampUnit (a : Iv) : Iv := (max (-ivS) a.1, min ivS a.2)

lemma memIv_add {a b : Iv} {x y : ℝ} (hx : memIv a x) (hy : memIv b y) :
    memIv (ivAdd a b) (x + y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivAdd, Int.cast_add, add_div] <;> linarith

lemma memIv_sub {a b : Iv} {x y : ℝ} (hx : memIv a x) (hy : memIv b y) :
    memIv (ivSub a b) (x - y) := by
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  constructor <;> simp only [ivSub, Int.cast_sub, sub_div] <;> linarith

lemma memIv_neg {a : Iv} {x : ℝ} (hx : memIv a x) :
    memIv (ivNeg a) (-x) := by
  rcases hx with ⟨hx1, hx2⟩
  constructor <;> simp only [ivNeg, Int.cast_neg, neg_div] <;> linarith

lemma memIv_divPos {a : Iv} {x : ℝ} {d : Int} (hd : 0 < d) (hx : memIv a x) :
    memIv (ivDivPos a d) (x / (d : ℝ)) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hS := ivS_pos
  rcases hx with ⟨hx1, hx2⟩
  constructor
  · dsimp only [ivDivPos]
    have h1 := divFloor_le a.1 d hd
    have h2 : (divFloor a.1 d : ℝ) / (ivS : ℝ) ≤ ((a.1 : ℝ) / (d : ℝ)) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((a.1 : ℝ) / (d : ℝ)) / (ivS : ℝ) = ((a.1 : ℝ) / (ivS : ℝ)) / (d : ℝ) := by ring
    have h4 : ((a.1 : ℝ) / (ivS : ℝ)) / (d : ℝ) ≤ x / (d : ℝ) :=
      div_le_div_of_nonneg_right hx1 (le_of_lt hdR)
    linarith
  · dsimp only [ivDivPos]
    have h1 := le_divCeil a.2 d hd
    have h2 : ((a.2 : ℝ) / (d : ℝ)) / (ivS : ℝ) ≤ (divCeil a.2 d : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h3 : ((a.2 : ℝ) / (d : ℝ)) / (ivS : ℝ) = ((a.2 : ℝ) / (ivS : ℝ)) / (d : ℝ) := by ring
    have h4 : x / (d : ℝ) ≤ ((a.2 : ℝ) / (ivS : ℝ)) / (d : ℝ) :=
      div_le_div_of_nonneg_right hx2 (le_of_lt hdR)
    linarith

lemma memIv_mul {a b : Iv} {x y : ℝ} (hx : memIv a x) (hy : memIv b y) :
    memIv (ivMul a b) (x * y) := by
  have hS := ivS_pos
  have hSi : (0 : Int) < ivS := by decide
  rcases hx with ⟨hx1, hx2⟩; rcases hy with ⟨hy1, hy2⟩
  set al : ℝ := (a.1 : ℝ) / (ivS : ℝ)
  set ah : ℝ := (a.2 : ℝ) / (ivS : ℝ)
  set bl : ℝ := (b.1 : ℝ) / (ivS : ℝ)
  set bh : ℝ := (b.2 : ℝ) / (ivS : ℝ)
  have hlo_real : min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) ≤ x * y := by
    by_cases hbx : 0 ≤ x
    · have h1 : x * bl ≤ x * y := mul_le_mul_of_nonneg_left hy1 hbx
      by_cases hbl : 0 ≤ bl
      · have h2 : al * bl ≤ x * bl := mul_le_mul_of_nonneg_right hx1 hbl
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : ah * bl ≤ x * bl := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hbl)
        exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans h2 h1)
    · have h1 : x * bh ≤ x * y := mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hbx)
      by_cases hbh : 0 ≤ bh
      · have h2 : al * bh ≤ x * bh := mul_le_mul_of_nonneg_right hx1 hbh
        exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans h2 h1)
      · have h2 : ah * bh ≤ x * bh := mul_le_mul_of_nonpos_right hx2 (le_of_not_ge hbh)
        exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans h2 h1)
  have hhi_real : x * y ≤ max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
    by_cases hbx : 0 ≤ x
    · have h1 : x * y ≤ x * bh := mul_le_mul_of_nonneg_left hy2 hbx
      by_cases hbh : 0 ≤ bh
      · have h2 : x * bh ≤ ah * bh := mul_le_mul_of_nonneg_right hx2 hbh
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h2 : x * bh ≤ al * bh := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hbh)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
    · have h1 : x * y ≤ x * bl := mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hbx)
      by_cases hbl : 0 ≤ bl
      · have h2 : x * bl ≤ ah * bl := mul_le_mul_of_nonneg_right hx2 hbl
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
      · have h2 : x * bl ≤ al * bl := mul_le_mul_of_nonpos_right hx1 (le_of_not_ge hbl)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))
  constructor
  · dsimp only [ivMul]
    have hfl := divFloor_le (min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2))) ivS hSi
    have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hS)
    have hS2 : (0 : ℝ) ≤ (ivS : ℝ) * (ivS : ℝ) := by positivity
    have hcast : ((min (min (a.1 * b.1) (a.1 * b.2)) (min (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) /
        (ivS : ℝ) / (ivS : ℝ) = min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh)) := by
      rw [div_div]
      simp only [al, ah, bl, bh, Int.cast_min, Int.cast_mul, min_div_div_right hS2, div_mul_div_comm]
    linarith
  · dsimp only [ivMul]
    have hcl := le_divCeil (max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2))) ivS hSi
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have hS2 : (0 : ℝ) ≤ (ivS : ℝ) * (ivS : ℝ) := by positivity
    have hcast : ((max (max (a.1 * b.1) (a.1 * b.2)) (max (a.2 * b.1) (a.2 * b.2)) : Int) : ℝ) /
        (ivS : ℝ) / (ivS : ℝ) = max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh)) := by
      rw [div_div]
      simp only [al, ah, bl, bh, Int.cast_max, Int.cast_mul, max_div_div_right hS2, div_mul_div_comm]
    linarith

lemma memIv_sq {a : Iv} {x : ℝ} (hx : memIv a x) :
    memIv (ivSq a) (x ^ 2) := by
  have hS := ivS_pos
  have hSi : (0 : Int) < ivS := by decide
  rcases hx with ⟨hx1, hx2⟩
  set al : ℝ := (a.1 : ℝ) / (ivS : ℝ)
  set ah : ℝ := (a.2 : ℝ) / (ivS : ℝ)
  constructor
  · dsimp only [ivSq]
    split_ifs with h0
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · have hmin_real : min (al * al) (ah * ah) ≤ x ^ 2 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at h0
        by_cases ha1 : a.1 ≤ 0
        · have ha2 : a.2 < 0 := h0 ha1
          have hah : ah < 0 := div_neg_of_neg_of_pos (by exact_mod_cast ha2) hS
          have : ah * ah ≤ x ^ 2 := by nlinarith
          exact le_trans (min_le_right _ _) this
        · have ha1' : 0 < a.1 := by omega
          have hal : 0 < al := div_pos (by exact_mod_cast ha1') hS
          have : al * al ≤ x ^ 2 := by nlinarith
          exact le_trans (min_le_left _ _) this
      have hfl := divFloor_le (min (a.1 * a.1) (a.2 * a.2)) ivS hSi
      have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      have hS2 : (0 : ℝ) ≤ (ivS : ℝ) * (ivS : ℝ) := by positivity
      have hcast : ((min (a.1 * a.1) (a.2 * a.2) : Int) : ℝ) / (ivS : ℝ) / (ivS : ℝ) =
          min (al * al) (ah * ah) := by
        rw [div_div]
        simp only [al, ah, Int.cast_min, Int.cast_mul, min_div_div_right hS2, div_mul_div_comm]
      linarith
  · dsimp only [ivSq]
    have hmax_real : x ^ 2 ≤ max (al * al) (ah * ah) := by
      by_cases hx0 : 0 ≤ x
      · exact le_trans (by nlinarith : x ^ 2 ≤ ah * ah) (le_max_right _ _)
      · exact le_trans (by nlinarith : x ^ 2 ≤ al * al) (le_max_left _ _)
    have hcl := le_divCeil (max (a.1 * a.1) (a.2 * a.2)) ivS hSi
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have hS2 : (0 : ℝ) ≤ (ivS : ℝ) * (ivS : ℝ) := by positivity
    have hcast : ((max (a.1 * a.1) (a.2 * a.2) : Int) : ℝ) / (ivS : ℝ) / (ivS : ℝ) =
        max (al * al) (ah * ah) := by
      rw [div_div]
      simp only [al, ah, Int.cast_max, Int.cast_mul, max_div_div_right hS2, div_mul_div_comm]
    linarith

lemma memIv_clampUnit {a : Iv} {x : ℝ} (hx : memIv a x) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    memIv (ivClampUnit a) x := by
  have hS := ivS_pos
  rcases hx with ⟨hx1, hx2⟩
  constructor
  · change ((max (-ivS) a.1 : Int) : ℝ) / (ivS : ℝ) ≤ x
    rw [Int.cast_max, Int.cast_neg, ← max_div_div_right (le_of_lt hS)]
    refine max_le ?_ hx1
    rw [neg_div, div_self (ne_of_gt hS)]; exact h1
  · change x ≤ ((min ivS a.2 : Int) : ℝ) / (ivS : ℝ)
    rw [Int.cast_min, ← min_div_div_right (le_of_lt hS)]
    refine le_min ?_ hx2
    rw [div_self (ne_of_gt hS)]; exact h2

lemma memIv_mono {a b : Iv} {x : ℝ} (hx : memIv a x) (hlo : b.1 ≤ a.1) (hhi : a.2 ≤ b.2) :
    memIv b x := by
  have hS := ivS_pos
  rcases hx with ⟨hx1, hx2⟩
  have h1 : (b.1 : ℝ) ≤ (a.1 : ℝ) := by exact_mod_cast hlo
  have h2 : (a.2 : ℝ) ≤ (b.2 : ℝ) := by exact_mod_cast hhi
  exact ⟨le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hS)) hx1,
         le_trans hx2 (div_le_div_of_nonneg_right h2 (le_of_lt hS))⟩

/-! ## Section 2: 2D Interval Points & Exact Constants (`π`, `√3`, `√11`, `τ_3`) -/

abbrev IvPt := Iv × Iv

def memPt (P : IvPt) (p : Plane) : Prop :=
  memIv P.1 (p 0) ∧ memIv P.2 (p 1)

def ptAdd (P Q : IvPt) : IvPt := (ivAdd P.1 Q.1, ivAdd P.2 Q.2)
def ptSub (P Q : IvPt) : IvPt := (ivSub P.1 Q.1, ivSub P.2 Q.2)
def ptMulC (P Q : IvPt) : IvPt :=
  (ivSub (ivMul P.1 Q.1) (ivMul P.2 Q.2), ivAdd (ivMul P.1 Q.2) (ivMul P.2 Q.1))
def ptDistSq (P Q : IvPt) : Iv :=
  ivAdd (ivSq (ivSub P.1 Q.1)) (ivSq (ivSub P.2 Q.2))

lemma memPt_add {P Q : IvPt} {p q : Plane} (hp : memPt P p) (hq : memPt Q q) :
    memPt (ptAdd P Q) (p + q) :=
  ⟨memIv_add hp.1 hq.1, memIv_add hp.2 hq.2⟩

lemma memPt_sub {P Q : IvPt} {p q : Plane} (hp : memPt P p) (hq : memPt Q q) :
    memPt (ptSub P Q) (p - q) :=
  ⟨memIv_sub hp.1 hq.1, memIv_sub hp.2 hq.2⟩

lemma memPt_mulC {P Q : IvPt} {p q : Plane} (hp : memPt P p) (hq : memPt Q q) :
    memPt (ptMulC P Q) !₂[p 0 * q 0 - p 1 * q 1, p 0 * q 1 + p 1 * q 0] :=
  ⟨memIv_sub (memIv_mul hp.1 hq.1) (memIv_mul hp.2 hq.2),
   memIv_add (memIv_mul hp.1 hq.2) (memIv_mul hp.2 hq.1)⟩

lemma memPt_distSq {P Q : IvPt} {p q : Plane} (hp : memPt P p) (hq : memPt Q q) :
    memIv (ptDistSq P Q) (dist p q ^ 2) := by
  rw [plane_dist_sq]
  exact memIv_add (memIv_sq (memIv_sub hp.1 hq.1)) (memIv_sq (memIv_sub hp.2 hq.2))

lemma ptDistSq_lt_one {P Q : IvPt} {p q : Plane}
    (hp : memPt P p) (hq : memPt Q q) (hlt : (ptDistSq P Q).2 < ivS) :
    dist p q < 1 := by
  have hd := (memPt_distSq hp hq).2
  have h1 : ((ptDistSq P Q).2 : ℝ) / (ivS : ℝ) < 1 := by
    rw [div_lt_one ivS_pos]; exact_mod_cast hlt
  have hsq : dist p q ^ 2 < 1 := lt_of_le_of_lt hd h1
  nlinarith [dist_nonneg (x := p) (y := q)]

lemma ptDistSq_gt_one {P Q : IvPt} {p q : Plane}
    (hp : memPt P p) (hq : memPt Q q) (hgt : ivS < (ptDistSq P Q).1) :
    1 < dist p q := by
  have hd := (memPt_distSq hp hq).1
  have h1 : (1 : ℝ) < ((ptDistSq P Q).1 : ℝ) / (ivS : ℝ) := by
    rw [one_lt_div ivS_pos]; exact_mod_cast hgt
  have hsq : 1 < dist p q ^ 2 := lt_of_lt_of_le h1 hd
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Certified `π` enclosure `[3.141592, 3.141593]`. -/
abbrev ivPi : Iv := (3141592, 3141593)
/-- Strict upper bound `2π < 6.283186`. -/
abbrev twoPiHi : Int := 6283186
/-- Strict lower bound `1.047197 < π/3`. -/
abbrev pi3Lo : Int := 1047197
/-- Strict upper bound `π/3 < 1.047198`. -/
abbrev pi3Hi : Int := 1047198
/-- Certified `√3 ∈ [1.732050, 1.732051]`. -/
abbrev ivSq3 : Iv := (1732050, 1732051)
/-- Certified `√11 ∈ [3.316624, 3.316625]`. -/
abbrev ivSq11 : Iv := (3316624, 3316625)

lemma memIv_pi : memIv ivPi Real.pi := by
  constructor
  · have h := Real.pi_gt_d6; dsimp only [ivPi, ivS]; norm_num at h ⊢; linarith
  · have h := Real.pi_lt_d6; dsimp only [ivPi, ivS]; norm_num at h ⊢; linarith

lemma two_pi_lt_twoPiHi : 2 * Real.pi < (twoPiHi : ℝ) / (ivS : ℝ) := by
  have h := Real.pi_lt_d6; dsimp only [twoPiHi, ivS]; norm_num at h ⊢; linarith

lemma pi3Lo_lt_pi_div_three : (pi3Lo : ℝ) / (ivS : ℝ) < Real.pi / 3 := by
  have h := Real.pi_gt_d6; dsimp only [pi3Lo, ivS]; norm_num at h ⊢; linarith

lemma pi_div_three_lt_pi3Hi : Real.pi / 3 < (pi3Hi : ℝ) / (ivS : ℝ) := by
  have h := Real.pi_lt_d6; dsimp only [pi3Hi, ivS]; norm_num at h ⊢; linarith

lemma memIv_sq3 : memIv ivSq3 (Real.sqrt 3) := by
  constructor
  · dsimp only [ivSq3, ivS]; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · dsimp only [ivSq3, ivS]; rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma memIv_sq11 : memIv ivSq11 (Real.sqrt 11) := by
  constructor
  · dsimp only [ivSq11, ivS]; rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · dsimp only [ivSq11, ivS]; rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-! ## Section 3: Sound `(cos, sin)` Interval Enclosures (`ivCosSin`) -/

/-- Taylor enclosure of `(cos x, sin x)` for `|x| ≤ 1` directly from Mathlib's
`Real.cos_bound` and `Real.sin_bound`. -/
def ivCosSinSmall (t : Iv) : IvPt :=
  let t2 := ivSq t
  let t4 := ivSq t2
  let cMain := ivSub (ivS, ivS) (ivDivPos t2 2)
  let cErr := divCeil (5 * t4.2) 96
  let c := ivClampUnit (cMain.1 - cErr, cMain.2 + cErr)
  let t3 := ivMul t2 t
  let sMain := ivSub t (ivDivPos t3 6)
  let tAbs := max (-t.1) t.2
  let t5Hi := divCeil (t4.2 * tAbs) ivS
  let sErr := divCeil t5Hi 100
  let s := ivClampUnit (sMain.1 - sErr, sMain.2 + sErr)
  (c, s)

lemma memPt_ivCosSinSmall {t : Iv} {x : ℝ}
    (ht : memIv t x) (hx1 : |x| ≤ 1) :
    memPt (ivCosSinSmall t) !₂[Real.cos x, Real.sin x] := by
  have hS := ivS_pos
  have hSi : (0 : Int) < ivS := by decide
  have ht2 : memIv (ivSq t) (x ^ 2) := memIv_sq ht
  have ht4 : memIv (ivSq (ivSq t)) ((x ^ 2) ^ 2) := memIv_sq ht2
  have hcb := Real.cos_bound hx1
  have hsb := Real.sin_bound hx1
  rw [abs_le] at hcb hsb
  have h4eq : |x| ^ 4 = (x ^ 2) ^ 2 := by
    have : |x| ^ 2 = x ^ 2 := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [this]
  have hcMain : memIv (ivSub (ivS, ivS) (ivDivPos (ivSq t) 2)) (1 - x ^ 2 / 2) := by
    have h1 : memIv (ivS, ivS) 1 := by
      constructor <;> rw [div_self (ne_of_gt hS)]
    simpa using memIv_sub h1 (memIv_divPos (d := 2) (by decide) ht2)
  have hcErr : |x| ^ 4 * (5 / 96) ≤ (divCeil (5 * (ivSq (ivSq t)).2) 96 : ℝ) / (ivS : ℝ) := by
    have hle1 : |x| ^ 4 ≤ ((ivSq (ivSq t)).2 : ℝ) / (ivS : ℝ) := by rw [h4eq]; exact ht4.2
    have hle2 : |x| ^ 4 * (5 / 96) ≤ ((5 * (ivSq (ivSq t)).2 : Int) : ℝ) / 96 / (ivS : ℝ) := by
      push_cast; linarith
    have hcl := le_divCeil (5 * (ivSq (ivSq t)).2) 96 (by decide)
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    push_cast at hdiv
    linarith
  have hcos_ok : memIv (ivCosSinSmall t).1 (Real.cos x) := by
    dsimp only [ivCosSinSmall]
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_cos x) (Real.cos_le_one x)
    · simp only [Int.cast_sub, sub_div]
      linarith [hcMain.1, hcb.1, hcErr]
    · simp only [Int.cast_add, add_div]
      linarith [hcMain.2, hcb.2, hcErr]
  have ht3 : memIv (ivMul (ivSq t) t) (x ^ 3) := by
    simpa [pow_succ] using memIv_mul ht2 ht
  have hsMain : memIv (ivSub t (ivDivPos (ivMul (ivSq t) t) 6)) (x - x ^ 3 / 6) := by
    simpa using memIv_sub ht (memIv_divPos (d := 6) (by decide) ht3)
  have htabs : |x| ≤ ((max (-t.1) t.2 : Int) : ℝ) / (ivS : ℝ) := by
    rw [abs_le]
    have h1 : (-t.1 : ℝ) ≤ (max (-t.1) t.2 : Int) := by exact_mod_cast le_max_left (-t.1) t.2
    have h2 : (t.2 : ℝ) ≤ (max (-t.1) t.2 : Int) := by exact_mod_cast le_max_right (-t.1) t.2
    have h1' := div_le_div_of_nonneg_right h1 (le_of_lt hS)
    have h2' := div_le_div_of_nonneg_right h2 (le_of_lt hS)
    rw [neg_div] at h1'
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ht4_nonneg : 0 ≤ ((ivSq (ivSq t)).2 : ℝ) / (ivS : ℝ) :=
    le_trans (sq_nonneg _) ht4.2
  have ht5_le : |x| ^ 5 ≤ (divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS : ℝ) / (ivS : ℝ) := by
    have h5 : |x| ^ 5 = |x| ^ 4 * |x| := by ring
    have hprod : |x| ^ 4 * |x| ≤ (((ivSq (ivSq t)).2 : ℝ) / (ivS : ℝ)) *
        (((max (-t.1) t.2 : Int) : ℝ) / (ivS : ℝ)) :=
      mul_le_mul (by rw [h4eq]; exact ht4.2) htabs (abs_nonneg x) ht4_nonneg
    have hcl := le_divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS hSi
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have heq : (((ivSq (ivSq t)).2 : ℝ) / (ivS : ℝ)) * (((max (-t.1) t.2 : Int) : ℝ) / (ivS : ℝ)) =
        (((ivSq (ivSq t)).2 * max (-t.1) t.2 : Int) : ℝ) / (ivS : ℝ) / (ivS : ℝ) := by
      push_cast; ring
    linarith
  have hsErr : |x| ^ 5 / 100 ≤ (divCeil (divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS) 100 : ℝ) / (ivS : ℝ) := by
    have hcl := le_divCeil (divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS) 100 (by decide)
    have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
    have h1 : |x| ^ 5 / 100 ≤ ((divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS : ℝ) / (ivS : ℝ)) / 100 := by
      linarith
    have h2 : ((divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS : ℝ) / (ivS : ℝ)) / 100 =
        ((divCeil ((ivSq (ivSq t)).2 * max (-t.1) t.2) ivS : ℝ) / (100 : Int)) / (ivS : ℝ) := by
      push_cast; ring
    linarith
  have hsin_ok : memIv (ivCosSinSmall t).2 (Real.sin x) := by
    dsimp only [ivCosSinSmall]
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_sin x) (Real.sin_le_one x)
    · simp only [Int.cast_sub, sub_div]
      linarith [hsMain.1, hsb.1, hsErr]
    · simp only [Int.cast_add, add_div]
      linarith [hsMain.2, hsb.2, hsErr]
  exact ⟨hcos_ok, hsin_ok⟩

/-- Double-angle step `(cos 2t, sin 2t) = (cos²t - sin²t, 2 sin t cos t)`. -/
def ivDoubleAngle (cs : IvPt) : IvPt :=
  let c2 := ivClampUnit (ivSub (ivSq cs.1) (ivSq cs.2))
  let sc := ivMul cs.2 cs.1
  let s2 := ivClampUnit (2 * sc.1, 2 * sc.2)
  (c2, s2)

lemma memPt_ivDoubleAngle {cs : IvPt} {t : ℝ}
    (h : memPt cs !₂[Real.cos t, Real.sin t]) :
    memPt (ivDoubleAngle cs) !₂[Real.cos (2 * t), Real.sin (2 * t)] := by
  have hc_eq : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
    have h1 := Real.cos_two_mul t
    have h2 := Real.sin_sq_add_cos_sq t
    linarith
  have hs_eq : Real.sin (2 * t) = 2 * (Real.sin t * Real.cos t) := by
    rw [Real.sin_two_mul]; ring
  have hc2 : memIv (ivSub (ivSq cs.1) (ivSq cs.2)) (Real.cos (2 * t)) := by
    rw [hc_eq]; exact memIv_sub (memIv_sq h.1) (memIv_sq h.2)
  have hsc : memIv (ivMul cs.2 cs.1) (Real.sin t * Real.cos t) :=
    memIv_mul h.2 h.1
  have hs2 : memIv (2 * (ivMul cs.2 cs.1).1, 2 * (ivMul cs.2 cs.1).2) (Real.sin (2 * t)) := by
    rw [hs_eq]
    constructor
    · simp only [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith [hsc.1]
    · simp only [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]; linarith [hsc.2]
  exact ⟨memIv_clampUnit hc2 (Real.neg_one_le_cos _) (Real.cos_le_one _),
         memIv_clampUnit hs2 (Real.neg_one_le_sin _) (Real.sin_le_one _)⟩

/-- Point evaluator for `(cos (q / S), sin (q / S))` using `6` halvings (`q / 64`).
Sound for every `|q| ≤ 64 * S` (i.e. `|θ| ≤ 64` radians). -/
def ivCosSinPt (q : Int) : IvPt :=
  let t : Iv := (divFloor q 64, divCeil q 64)
  let cs0 := ivCosSinSmall t
  let cs1 := ivDoubleAngle cs0
  let cs2 := ivDoubleAngle cs1
  let cs3 := ivDoubleAngle cs2
  let cs4 := ivDoubleAngle cs3
  let cs5 := ivDoubleAngle cs4
  ivDoubleAngle cs5

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma memPt_ivCosSinPt (q : Int) (hq : -64 * ivS ≤ q ∧ q ≤ 64 * ivS) :
    memPt (ivCosSinPt q) !₂[Real.cos ((q : ℝ) / (ivS : ℝ)), Real.sin ((q : ℝ) / (ivS : ℝ))] := by
  set x : ℝ := (q : ℝ) / (ivS : ℝ)
  set t0 : ℝ := x / 64
  have ht0_mem : memIv (divFloor q 64, divCeil q 64) t0 := by
    have hq_mem : memIv (q, q) x := ⟨le_rfl, le_rfl⟩
    have hd64 : (0 : Int) < 64 := by decide
    have hstep : memIv (ivDivPos (q, q) 64) (x / (64 : Real)) :=
      memIv_divPos (a := (q, q)) (x := x) (d := 64) hd64 hq_mem
    simpa only [divFloor, divCeil, ivDivPos, t0] using hstep
  have ht0_abs : |t0| ≤ 1 := by
    rw [abs_le]
    have hS := ivS_pos
    have h1 : (-64 * (ivS : ℝ)) ≤ (q : ℝ) := by exact_mod_cast hq.1
    have h2 : (q : ℝ) ≤ 64 * (ivS : ℝ) := by exact_mod_cast hq.2
    have hx_lo : -64 ≤ x := by dsimp only [x]; rw [le_div_iff₀ hS]; linarith
    have hx_hi : x ≤ 64 := by dsimp only [x]; rw [div_le_iff₀ hS]; linarith
    constructor <;> dsimp only [t0] <;> linarith
  have h0 := memPt_ivCosSinSmall ht0_mem ht0_abs
  have h1 := memPt_ivDoubleAngle h0
  have h2 := memPt_ivDoubleAngle h1
  have h3 := memPt_ivDoubleAngle h2
  have h4 := memPt_ivDoubleAngle h3
  have h5 := memPt_ivDoubleAngle h4
  have h6 := memPt_ivDoubleAngle h5
  have heq : 2 * (2 * (2 * (2 * (2 * (2 * t0))))) = x := by dsimp only [t0]; ring
  rw [heq] at h6
  exact h6

/-- Interval `(cos, sin)` enclosure using midpoint evaluation + `1`-Lipschitz radius! -/
def ivCosSin (I : Iv) : IvPt :=
  let mid := Int.ediv (I.1 + I.2) 2
  let rad := max (mid - I.1) (I.2 - mid)
  let cs := ivCosSinPt mid
  (ivClampUnit (cs.1.1 - rad, cs.1.2 + rad),
   ivClampUnit (cs.2.1 - rad, cs.2.2 + rad))

lemma memPt_ivCosSin {I : Iv} {θ : ℝ}
    (hθ : memIv I θ) (hbd : -64 * ivS ≤ I.1 ∧ I.2 ≤ 64 * ivS) :
    memPt (ivCosSin I) !₂[Real.cos θ, Real.sin θ] := by
  have hS := ivS_pos
  set mid : Int := Int.ediv (I.1 + I.2) 2
  set rad : Int := max (mid - I.1) (I.2 - mid)
  have hmid_bd : -64 * ivS ≤ mid ∧ mid ≤ 64 * ivS := by
    have hle : I.1 ≤ I.2 := by
      have : (I.1 : ℝ) / (ivS : ℝ) ≤ (I.2 : ℝ) / (ivS : ℝ) := le_trans hθ.1 hθ.2
      have : (I.1 : ℝ) ≤ (I.2 : ℝ) := (div_le_div_iff_of_pos_right hS).mp this
      exact_mod_cast this
    have hdiv : 2 * mid + Int.emod (I.1 + I.2) 2 = I.1 + I.2 := Int.mul_ediv_add_emod (I.1 + I.2) 2
    have hm0 : 0 ≤ Int.emod (I.1 + I.2) 2 := Int.emod_nonneg (I.1 + I.2) (by decide : (2 : Int) ≠ 0)
    have hm1 : Int.emod (I.1 + I.2) 2 < 2 := Int.emod_lt_of_pos (I.1 + I.2) (by decide : (0 : Int) < 2)
    dsimp only [ivS] at *
    omega
  have hcs := memPt_ivCosSinPt mid hmid_bd
  change memIv (ivCosSinPt mid).1 (Real.cos ((mid : ℝ) / (ivS : ℝ))) ∧
    memIv (ivCosSinPt mid).2 (Real.sin ((mid : ℝ) / (ivS : ℝ))) at hcs
  have hdist_mid : |θ - (mid : ℝ) / (ivS : ℝ)| ≤ (rad : ℝ) / (ivS : ℝ) := by
    rw [abs_le]
    have h1 : (mid - I.1 : Int) ≤ rad := le_max_left _ _
    have h2 : (I.2 - mid : Int) ≤ rad := le_max_right _ _
    have h1R : ((mid : ℝ) - (I.1 : ℝ)) / (ivS : ℝ) ≤ (rad : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt hS)
    have h2R : ((I.2 : ℝ) - (mid : ℝ)) / (ivS : ℝ) ≤ (rad : ℝ) / (ivS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt hS)
    rw [sub_div] at h1R h2R
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hcos_lip := le_trans (Real.abs_cos_sub_cos_le θ ((mid : ℝ) / (ivS : ℝ))) hdist_mid
  have hsin_lip := le_trans (Real.abs_sin_sub_sin_le θ ((mid : ℝ) / (ivS : ℝ))) hdist_mid
  rw [abs_le] at hcos_lip hsin_lip
  constructor
  · change memIv (ivClampUnit ((ivCosSinPt mid).1.1 - rad, (ivCosSinPt mid).1.2 + rad)) (Real.cos θ)
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_cos θ) (Real.cos_le_one θ)
    · simp only [Int.cast_sub, sub_div]; linarith [hcs.1.1, hcos_lip.1]
    · simp only [Int.cast_add, add_div]; linarith [hcs.1.2, hcos_lip.2]
  · change memIv (ivClampUnit ((ivCosSinPt mid).2.1 - rad, (ivCosSinPt mid).2.2 + rad)) (Real.sin θ)
    refine memIv_clampUnit ⟨?_, ?_⟩ (Real.neg_one_le_sin θ) (Real.sin_le_one θ)
    · simp only [Int.cast_sub, sub_div]; linarith [hcs.2.1, hsin_lip.1]
    · simp only [Int.cast_add, add_div]; linarith [hcs.2.2, hsin_lip.2]

private lemma forall₂_mem_left {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨y, hy, hr⟩ := ih hx'; exact ⟨y, List.mem_cons_of_mem _ hy, hr⟩

private lemma forall₂_mem_right {α β : Type*} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self .., hxy⟩
    · obtain ⟨x, hx, hr⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hr⟩

/-! ## Section 4: Direct Unit-Circle Covering & Neighbor-Count Bridges on `Plane` -/

/-- Helper trying shrinking step sizes `step, step/2, ...` to find a covered sub-arc `[lo, lo + step]`. -/
def tryCoverStep (center : IvPt) (blks : List IvPt) (lo step : Int) : Nat → Option Int
  | 0 =>
    if 0 < step && blks.any (fun b => (ptDistSq (ptAdd center (ivCosSin (lo, lo + step))) b).2 < ivS) then
      some (lo + step)
    else none
  | k + 1 =>
    if 0 < step && blks.any (fun b => (ptDistSq (ptAdd center (ivCosSin (lo, lo + step))) b).2 < ivS) then
      some (lo + step)
    else tryCoverStep center blks lo (Int.ediv step 2) k

lemma tryCoverStep_sound {center : IvPt} {blks : List IvPt} {c : Plane} {bs : List Plane}
    (hc : memPt center c) (hbs : List.Forall₂ memPt blks bs)
    {lo step next : Int} {k : Nat}
    (hlo_bd : -60 * ivS ≤ lo ∧ lo + step ≤ 60 * ivS)
    (htry : tryCoverStep center blks lo step k = some next) :
    lo < next ∧ next ≤ lo + step ∧
    ∀ θ : ℝ, memIv (lo, next) θ → ∃ b ∈ bs, dist (c + !₂[Real.cos θ, Real.sin θ]) b < 1 := by
  induction k generalizing step with
  | zero =>
    dsimp only [tryCoverStep] at htry
    split_ifs at htry with hcond
    · cases htry
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcond
      obtain ⟨hstep_pos, blk, hblk_mem, hlt⟩ := hcond
      refine ⟨by omega, le_rfl, fun θ hθ => ?_⟩
      have hbd : -64 * ivS ≤ lo ∧ lo + step ≤ 64 * ivS := by omega
      have hu := memPt_add hc (memPt_ivCosSin hθ hbd)
      obtain ⟨b, hb_mem, hbm⟩ := forall₂_mem_left hbs hblk_mem
      exact ⟨b, hb_mem, ptDistSq_lt_one hu hbm hlt⟩
  | succ k ih =>
    dsimp only [tryCoverStep] at htry
    split_ifs at htry with hcond
    · cases htry
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hcond
      obtain ⟨hstep_pos, blk, hblk_mem, hlt⟩ := hcond
      refine ⟨by omega, le_rfl, fun θ hθ => ?_⟩
      have hbd : -64 * ivS ≤ lo ∧ lo + step ≤ 64 * ivS := by omega
      have hu := memPt_add hc (memPt_ivCosSin hθ hbd)
      obtain ⟨b, hb_mem, hbm⟩ := forall₂_mem_left hbs hblk_mem
      exact ⟨b, hb_mem, ptDistSq_lt_one hu hbm hlt⟩
    · have hhalf_le : Int.ediv step 2 ≤ step := by
        have h1 : 2 * Int.ediv step 2 + Int.emod step 2 = step := Int.mul_ediv_add_emod step 2
        have h2 : 0 ≤ Int.emod step 2 := Int.emod_nonneg step (by decide : (2 : Int) ≠ 0)
        by_cases hs : 0 ≤ step
        · omega
        · -- If step < 0, `tryCoverStep` on `step/2` would need `0 < step/2`, impossible!
          exfalso
          have hneg : ∀ (m : Nat) (s : Int), s ≤ 0 → tryCoverStep center blks lo s m = none := by
            intro m; induction m with
            | zero => intro s hs0; simp [tryCoverStep, show ¬ (0 < s) by omega]
            | succ m' ihm =>
              intro s hs0
              simp only [tryCoverStep, show ¬ (0 < s) by omega, decide_false, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
              apply ihm
              have hs1 : 2 * Int.ediv s 2 + Int.emod s 2 = s := Int.mul_ediv_add_emod s 2
              have hs2 : 0 ≤ Int.emod s 2 := Int.emod_nonneg s (by decide : (2 : Int) ≠ 0)
              omega
          have hstep2 : Int.ediv step 2 ≤ 0 := by omega
          rw [hneg k (Int.ediv step 2) hstep2] at htry; cases htry
      obtain ⟨h1, h2, h3⟩ := ih ⟨hlo_bd.1, by omega⟩ htry
      exact ⟨h1, by omega, h3⟩

/-- Greedy adaptive covering checker for an angular interval `[lo, hi]`. -/
def checkCover (center : IvPt) (blks : List IvPt) (lo hi : Int) : Nat → Bool
  | 0 => decide (hi ≤ lo)
  | fuel + 1 =>
    if hi ≤ lo then true
    else
      let d := min 250000 (hi - lo)
      match tryCoverStep center blks lo d 4 with
      | none => false
      | some next => checkCover center blks next hi fuel

lemma checkCover_sound {center : IvPt} {blks : List IvPt} {c : Plane} {bs : List Plane}
    (hc : memPt center c) (hbs : List.Forall₂ memPt blks bs)
    {lo hi : Int} {fuel : Nat}
    (hbd : -60 * ivS ≤ lo ∧ hi ≤ 60 * ivS)
    (hcov : checkCover center blks lo hi fuel = true) :
    ∀ θ : ℝ, (lo : ℝ) / (ivS : ℝ) ≤ θ → θ ≤ (hi : ℝ) / (ivS : ℝ) →
      lo < hi → ∃ b ∈ bs, dist (c + !₂[Real.cos θ, Real.sin θ]) b < 1 := by
  induction fuel generalizing lo with
  | zero =>
    dsimp only [checkCover] at hcov
    simp only [decide_eq_true_eq] at hcov
    intro θ _ _ hlt; omega
  | succ fuel ih =>
    dsimp only [checkCover] at hcov
    split_ifs at hcov with hle
    · intro θ _ _ hlt; omega
    · cases htry : tryCoverStep center blks lo (min 250000 (hi - lo)) 4 with
      | none => rw [htry] at hcov; cases hcov
      | some next =>
        rw [htry] at hcov
        have hd_bd : -60 * ivS ≤ lo ∧ lo + min 250000 (hi - lo) ≤ 60 * ivS := by omega
        obtain ⟨hgt, hnext_le, hpiece⟩ := tryCoverStep_sound hc hbs hd_bd htry
        intro θ hθ1 hθ2 _
        by_cases hθn : θ ≤ (next : ℝ) / (ivS : ℝ)
        · exact hpiece θ ⟨hθ1, hθn⟩
        · push Not at hθn
          have hlt_nh : next < hi := by
            have : (next : ℝ) / (ivS : ℝ) < (hi : ℝ) / (ivS : ℝ) := lt_of_lt_of_le hθn hθ2
            have : (next : ℝ) < (hi : ℝ) := (div_lt_div_iff_of_pos_right ivS_pos).mp this
            exact_mod_cast this
          exact ih ⟨by omega, hbd.2⟩ hcov θ (le_of_lt hθn) hθ2 hlt_nh

/-- Any unit neighbor `u` of `c` has `u = c + !₂[cos θ, sin θ]` with `θ = unitAngle (u - c) ∈ [0, 2π)`. -/
private lemma unit_nb_polar {c u : Plane} (hdist : dist c u = 1) :
    u = c + !₂[Real.cos (unitAngle (u - c)), Real.sin (unitAngle (u - c))] ∧
    0 ≤ unitAngle (u - c) ∧ unitAngle (u - c) < 2 * Real.pi := by
  have hu : (u - c) 0 ^ 2 + (u - c) 1 ^ 2 = 1 := by
    have hsq : dist u c ^ 2 = 1 := by rw [dist_comm, hdist]; norm_num
    rw [plane_dist_sq] at hsq
    simpa [PiLp.sub_apply] using hsq
  have hcos := cos_unitAngle hu
  have hsin := sin_unitAngle hu
  have hmem := unitAngle_mem_Ico hu
  refine ⟨?_, hmem.1, hmem.2⟩
  ext i; fin_cases i
  · simp only [PiLp.add_apply, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, hcos]
    simp [PiLp.sub_apply]
  · simp only [PiLp.add_apply, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, hsin]
    simp [PiLp.sub_apply]

/-- **Cap 0 Theorem on `Plane`:** If `[0, twoPiHi]` is completely covered by blockers, then
`U` (any set of unit neighbors of `c` clearing all blockers by `≥ 1`) is empty (`U.card = 0`)! -/
theorem cert_cap0_of_cover {center : IvPt} {blks : List IvPt} {c : Plane} {bs : List Plane}
    (hc : memPt center c) (hbs : List.Forall₂ memPt blks bs)
    {fuel : Nat} (hcov : checkCover center blks 0 twoPiHi fuel = true)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist c u = 1)
    (hclr : ∀ u ∈ U, ∀ b ∈ bs, 1 ≤ dist u b) :
    U.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro u hu
  obtain ⟨hpol, hθ0, hθ2pi⟩ := unit_nb_polar (hunit u hu)
  have hθ_hi : unitAngle (u - c) ≤ (twoPiHi : ℝ) / (ivS : ℝ) :=
    le_of_lt (lt_trans hθ2pi two_pi_lt_twoPiHi)
  obtain ⟨b, hb_mem, hlt⟩ := checkCover_sound hc hbs (by decide) hcov (unitAngle (u - c))
    (by simp [hθ0]) hθ_hi (by decide)
  rw [← hpol] at hlt
  linarith [hclr u hu b hb_mem]

/-- **General Arc-Cap Theorem on `Plane` (`cap ∈ {1, 2, 3}`):**
If `[0, lo]` and `[hi, twoPiHi]` are covered by blockers and `hi - lo < cap * pi3Lo`,
then any mutually `≥ 1`-separated set `U` of unit neighbors of `c` clearing all blockers has
`U.card ≤ cap`! -/
theorem cert_cap_of_cover {center : IvPt} {blks : List IvPt} {c : Plane} {bs : List Plane}
    (hc : memPt center c) (hbs : List.Forall₂ memPt blks bs)
    {lo hi : Int} {cap fuel : Nat}
    (hbounds : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ twoPiHi)
    (hwidth : hi - lo < (cap : Int) * pi3Lo)
    (hcovL : checkCover center blks 0 lo fuel = true)
    (hcovR : checkCover center blks hi twoPiHi fuel = true)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist c u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ bs, 1 ≤ dist u b) :
    U.card ≤ cap := by
  -- Every `u ∈ U` has `unitAngle (u - c) ∈ [lo / S, hi / S]`!
  have hin_arc : ∀ u ∈ U, (lo : ℝ) / (ivS : ℝ) ≤ unitAngle (u - c) ∧
      unitAngle (u - c) ≤ (hi : ℝ) / (ivS : ℝ) := by
    intro u hu
    obtain ⟨hpol, hθ0, hθ2pi⟩ := unit_nb_polar (hunit u hu)
    have hθ_hi : unitAngle (u - c) ≤ (twoPiHi : ℝ) / (ivS : ℝ) :=
      le_of_lt (lt_trans hθ2pi two_pi_lt_twoPiHi)
    constructor
    · by_contra hlt; push Not at hlt
      have hlo_pos : 0 < lo := by
        have : (0 : ℝ) < (lo : ℝ) / (ivS : ℝ) := lt_of_le_of_lt hθ0 hlt
        have : (0 : ℝ) < (lo : ℝ) := (div_pos_iff_of_pos_right ivS_pos).mp this
        exact_mod_cast this
      obtain ⟨b, hb, hdb⟩ := checkCover_sound hc hbs (by dsimp only [ivS, twoPiHi] at *; omega) hcovL (unitAngle (u - c))
        (by simp [hθ0]) (le_of_lt hlt) hlo_pos
      rw [← hpol] at hdb; linarith [hclr u hu b hb]
    · by_contra hgt; push Not at hgt
      have hhi_lt : hi < twoPiHi := by
        have : (hi : ℝ) / (ivS : ℝ) < (twoPiHi : ℝ) / (ivS : ℝ) := lt_of_lt_of_le hgt hθ_hi
        have : (hi : ℝ) < (twoPiHi : ℝ) := (div_lt_div_iff_of_pos_right ivS_pos).mp this
        exact_mod_cast this
      obtain ⟨b, hb, hdb⟩ := checkCover_sound hc hbs (by dsimp only [ivS, twoPiHi] at *; omega) hcovR (unitAngle (u - c))
        (le_of_lt hgt) hθ_hi hhi_lt
      rw [← hpol] at hdb; linarith [hclr u hu b hb]
  -- Sort the shifted unit vectors `U.image (· - c)` by `unitAngle`
  by_contra hgt; push Not at hgt
  let shift : Plane → Plane := fun u => u - c
  have hshift_inj : Function.Injective shift := fun a b h => sub_left_inj.mp h
  let V : Finset Plane := U.image shift
  have hVcard : V.card = U.card := Finset.card_image_of_injective U hshift_inj
  have hVunit : ∀ v ∈ V, v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v hv; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hsq : dist u c ^ 2 = 1 := by rw [dist_comm, hunit u hu]; norm_num
    rw [plane_dist_sq] at hsq; simpa [shift, PiLp.sub_apply] using hsq
  have hVsep : (V : Set Plane).Pairwise (fun a b => 1 ≤ dist a b) := by
    intro a ha b hb hab
    obtain ⟨ua, hua, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨ub, hub, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    have hsq : dist (ua - c) (ub - c) ^ 2 = dist ua ub ^ 2 := by
      rw [plane_dist_sq, plane_dist_sq]
      change (ua 0 - c 0 - (ub 0 - c 0)) ^ 2 + (ua 1 - c 1 - (ub 1 - c 1)) ^ 2 = _
      ring
    have heq : dist (ua - c) (ub - c) = dist ua ub := by
      nlinarith [dist_nonneg (x := ua - c) (y := ub - c), dist_nonneg (x := ua) (y := ub)]
    rw [heq]
    exact hsep hua hub (fun h => hab (congrArg shift h))
  -- Apply `unit_circle_arc_packing` to the shifted unit vectors `V`
  have hVne : V.Nonempty := Finset.card_pos.mp (by omega)
  have hAle := unit_circle_arc_packing V hVne hVunit hVsep
    (a := (lo : ℝ) / (ivS : ℝ)) (b := (hi : ℝ) / (ivS : ℝ))
    (fun v hv => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact hin_arc u hu)
  -- `hAle` says `((V.card - 1 : ℕ) : ℝ) * (π / 3) ≤ hi/S - lo/S`, contradicting `hi - lo < cap * pi3Lo`!
  have hcap_le : (cap : ℝ) ≤ ((V.card - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show cap ≤ V.card - 1 by omega)
  have hwR : ((hi : ℝ) - (lo : ℝ)) / (ivS : ℝ) < (cap : ℝ) * ((pi3Lo : ℝ) / (ivS : ℝ)) := by
    have h1 : ((hi - lo : Int) : ℝ) < ((cap : Int) * pi3Lo : Int) := by exact_mod_cast hwidth
    have h2 := div_lt_div_of_pos_right h1 ivS_pos
    push_cast at h2
    linarith [show ((cap : ℝ) * (pi3Lo : ℝ)) / (ivS : ℝ) = (cap : ℝ) * ((pi3Lo : ℝ) / (ivS : ℝ)) by ring]
  have hpi3 : (cap : ℝ) * ((pi3Lo : ℝ) / (ivS : ℝ)) ≤ (cap : ℝ) * (Real.pi / 3) :=
    mul_le_mul_of_nonneg_left (le_of_lt pi3Lo_lt_pi_div_three) (Nat.cast_nonneg cap)
  have hpi3_pos : 0 < Real.pi / 3 := by linarith [Real.pi_pos]
  have hmult : (cap : ℝ) * (Real.pi / 3) ≤ ((V.card - 1 : ℕ) : ℝ) * (Real.pi / 3) :=
    mul_le_mul_of_nonneg_right hcap_le (le_of_lt hpi3_pos)
  rw [sub_div] at hwR
  linarith

/-- Grid checker certifying that every `(θ₁, θ₂) ∈ [eLo, eHi] × [wLo, wHi]` satisfies
`|c₁ + unit(θ₁) - (c₂ + unit(θ₂))|² < 1`. -/
def checkPairGrid (c1 c2 : IvPt) (eLo eHi wLo wHi : Int) (subdiv : Nat) : Bool :=
  (List.range subdiv).all fun k1 =>
    let a1 := eLo + Int.ediv ((eHi - eLo) * k1) subdiv
    let b1 := eLo + Int.ediv ((eHi - eLo) * (k1 + 1) + subdiv - 1) subdiv
    let p1 := ptAdd c1 (ivCosSin (a1, b1))
    (List.range subdiv).all fun k2 =>
      let a2 := wLo + Int.ediv ((wHi - wLo) * k2) subdiv
      let b2 := wLo + Int.ediv ((wHi - wLo) * (k2 + 1) + subdiv - 1) subdiv
      let p2 := ptAdd c2 (ivCosSin (a2, b2))
      (ptDistSq p1 p2).2 < ivS

private lemma grid_cell_covers {lo hi : Int} {subdiv : Nat} {θ : ℝ}
    (hsub : 0 < subdiv) (hlo_le : lo ≤ hi)
    (hθ1 : (lo : ℝ) / (ivS : ℝ) ≤ θ) (hθ2 : θ ≤ (hi : ℝ) / (ivS : ℝ)) :
    ∃ k < subdiv,
      memIv (lo + Int.ediv ((hi - lo) * k) subdiv,
             lo + Int.ediv ((hi - lo) * (k + 1) + subdiv - 1) subdiv) θ := by
  have hS := ivS_pos
  have hsR : (0 : ℝ) < (subdiv : ℝ) := by exact_mod_cast hsub
  by_cases heq : lo = hi
  · subst heq
    refine ⟨0, hsub, ?_⟩
    have h0 : Int.ediv ((lo - lo) * (0 : Nat)) subdiv = 0 := by
      have : (lo - lo) * ((0 : Nat) : Int) = 0 := by ring
      rw [this]; exact Int.zero_ediv (subdiv : Int)
    have h1 : Int.ediv ((lo - lo) * ((0 : Nat) + 1) + (subdiv : Int) - 1) subdiv = 0 := by
      have : (lo - lo) * ((0 : Nat) + 1) + (subdiv : Int) - 1 = (subdiv : Int) - 1 := by ring
      rw [this]
      exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
    simp only [h0, h1, add_zero]
    exact ⟨hθ1, hθ2⟩
  · have hlt : lo < hi := lt_of_le_of_ne hlo_le heq
    have hdiff_pos : (0 : ℝ) < ((hi - lo : Int) : ℝ) := by exact_mod_cast (by omega : 0 < hi - lo)
    -- Let `t := subdiv * (θ * S - lo) / (hi - lo) ∈ [0, subdiv]`
    set t : ℝ := (subdiv : ℝ) * (θ * (ivS : ℝ) - (lo : ℝ)) / ((hi - lo : Int) : ℝ)
    have ht0 : 0 ≤ t := by
      apply div_nonneg
      · apply mul_nonneg (le_of_lt hsR)
        have := (div_le_iff₀ hS).mp hθ1; linarith
      · exact le_of_lt hdiff_pos
    have hts : t ≤ (subdiv : ℝ) := by
      rw [div_le_iff₀ hdiff_pos]
      have hhi := (le_div_iff₀ hS).mp hθ2
      have hcast : ((hi - lo : Int) : ℝ) = (hi : ℝ) - (lo : ℝ) := by push_cast; rfl
      rw [hcast]
      nlinarith
    set k : Nat := min (subdiv - 1) (Nat.floor t)
    have hk_lt : k < subdiv := by omega
    have hk_le_t : (k : ℝ) ≤ t := by
      exact le_trans (by exact_mod_cast Nat.min_le_right _ _) (Nat.floor_le ht0)
    have ht_le_k1 : t ≤ (k : ℝ) + 1 := by
      by_cases hfl : Nat.floor t ≤ subdiv - 1
      · have hkeq : k = Nat.floor t := Nat.min_eq_right hfl
        rw [hkeq]; exact le_of_lt (Nat.lt_floor_add_one t)
      · have hkeq : k = subdiv - 1 := Nat.min_eq_left (by omega)
        rw [hkeq]
        have : ((subdiv - 1 : Nat) : ℝ) + 1 = (subdiv : ℝ) := by
          have : (subdiv - 1) + 1 = subdiv := by omega
          exact_mod_cast this
        linarith
    refine ⟨k, hk_lt, ?_, ?_⟩
    · have hfl := divFloor_le ((hi - lo) * (k : Int)) (subdiv : Int) (by omega)
      have h1 : ((lo : ℝ) + ((hi - lo : Int) : ℝ) * (k : ℝ) / (subdiv : ℝ)) ≤ θ * (ivS : ℝ) := by
        have hk' := (le_div_iff₀ hdiff_pos).mp hk_le_t
        have hmul : ((hi - lo : Int) : ℝ) * (k : ℝ) / (subdiv : ℝ) ≤ θ * (ivS : ℝ) - (lo : ℝ) := by
          rw [div_le_iff₀ hsR]; linarith
        linarith
      have h2 : ((lo + Int.ediv ((hi - lo) * (k : Int)) (subdiv : Int) : Int) : ℝ) ≤ θ * (ivS : ℝ) := by
        dsimp only [divFloor] at hfl
        push_cast at h1 hfl ⊢
        linarith
      exact (div_le_iff₀ hS).mpr h2
    · have hcl := le_divCeil ((hi - lo) * ((k : Int) + 1)) (subdiv : Int) (by omega)
      have h1 : θ * (ivS : ℝ) ≤ (lo : ℝ) + ((hi - lo : Int) : ℝ) * ((k : ℝ) + 1) / (subdiv : ℝ) := by
        have hk' := (div_le_iff₀ hdiff_pos).mp ht_le_k1
        have hmul : θ * (ivS : ℝ) - (lo : ℝ) ≤ ((hi - lo : Int) : ℝ) * ((k : ℝ) + 1) / (subdiv : ℝ) := by
          rw [le_div_iff₀ hsR]; linarith
        linarith
      have h2 : θ * (ivS : ℝ) ≤ ((lo + Int.ediv ((hi - lo) * ((k : Int) + 1) + (subdiv : Int) - 1) (subdiv : Int) : Int) : ℝ) := by
        dsimp only [divCeil] at hcl
        push_cast at h1 hcl ⊢
        linarith
      exact (le_div_iff₀ hS).mpr h2

lemma checkPairGrid_sound {c1 c2 : IvPt} {p1 p2 : Plane}
    (hp1 : memPt c1 p1) (hp2 : memPt c2 p2)
    {eLo eHi wLo wHi : Int} {subdiv : Nat}
    (hsub : 0 < subdiv)
    (he_bd : -60 * ivS ≤ eLo ∧ eLo ≤ eHi ∧ eHi ≤ 60 * ivS)
    (hw_bd : -60 * ivS ≤ wLo ∧ wLo ≤ wHi ∧ wHi ≤ 60 * ivS)
    (hgrid : checkPairGrid c1 c2 eLo eHi wLo wHi subdiv = true) :
    ∀ θ₁ θ₂ : ℝ, memIv (eLo, eHi) θ₁ → memIv (wLo, wHi) θ₂ →
      dist (p1 + !₂[Real.cos θ₁, Real.sin θ₁]) (p2 + !₂[Real.cos θ₂, Real.sin θ₂]) < 1 := by
  intro θ₁ θ₂ hθ₁ hθ₂
  obtain ⟨k1, hk1, hmem1⟩ := grid_cell_covers hsub he_bd.2.1 hθ₁.1 hθ₁.2
  obtain ⟨k2, hk2, hmem2⟩ := grid_cell_covers hsub hw_bd.2.1 hθ₂.1 hθ₂.2
  dsimp only [checkPairGrid] at hgrid
  have hall1 := List.all_eq_true.mp hgrid k1 (List.mem_range.mpr hk1)
  have hall2 := List.all_eq_true.mp hall1 k2 (List.mem_range.mpr hk2)
  simp only [decide_eq_true_eq] at hall2
  have hbd1 : -64 * ivS ≤ eLo + Int.ediv ((eHi - eLo) * (k1 : Int)) subdiv ∧
      eLo + Int.ediv ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv ≤ 64 * ivS := by
    have h1 : (subdiv : Int) * Int.ediv ((eHi - eLo) * (k1 : Int)) subdiv +
        Int.emod ((eHi - eLo) * (k1 : Int)) subdiv = (eHi - eLo) * (k1 : Int) :=
      Int.mul_ediv_add_emod ((eHi - eLo) * (k1 : Int)) subdiv
    have h2 : 0 ≤ Int.emod ((eHi - eLo) * (k1 : Int)) subdiv :=
      Int.emod_nonneg ((eHi - eLo) * (k1 : Int)) (by omega)
    have h3 : (subdiv : Int) * Int.ediv ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv +
        Int.emod ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv =
        (eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1 :=
      Int.mul_ediv_add_emod ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv
    have h4 : 0 ≤ Int.emod ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv :=
      Int.emod_nonneg ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) (by omega)
    have hk1_le : (k1 : Int) + 1 ≤ subdiv := by omega
    have hprod_le : (eHi - eLo) * ((k1 : Int) + 1) ≤ (eHi - eLo) * subdiv :=
      Int.mul_le_mul_of_nonneg_left hk1_le (by omega)
    have hprod_nn : 0 ≤ (eHi - eLo) * (k1 : Int) := Int.mul_nonneg (by omega) (by omega)
    have hsub_pos : (0 : Int) < subdiv := by omega
    have hS_nn : (0 : Int) ≤ ivS := by decide
    have hq1_nn : 0 ≤ Int.ediv ((eHi - eLo) * (k1 : Int)) subdiv :=
      Int.ediv_nonneg hprod_nn (le_of_lt hsub_pos)
    have hq2_le : Int.ediv ((eHi - eLo) * ((k1 : Int) + 1) + (subdiv : Int) - 1) subdiv ≤ eHi - eLo := by nlinarith
    omega
  have hbd2 : -64 * ivS ≤ wLo + Int.ediv ((wHi - wLo) * (k2 : Int)) subdiv ∧
      wLo + Int.ediv ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv ≤ 64 * ivS := by
    have h1 : (subdiv : Int) * Int.ediv ((wHi - wLo) * (k2 : Int)) subdiv +
        Int.emod ((wHi - wLo) * (k2 : Int)) subdiv = (wHi - wLo) * (k2 : Int) :=
      Int.mul_ediv_add_emod ((wHi - wLo) * (k2 : Int)) subdiv
    have h2 : 0 ≤ Int.emod ((wHi - wLo) * (k2 : Int)) subdiv :=
      Int.emod_nonneg ((wHi - wLo) * (k2 : Int)) (by omega)
    have h3 : (subdiv : Int) * Int.ediv ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv +
        Int.emod ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv =
        (wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1 :=
      Int.mul_ediv_add_emod ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv
    have h4 : 0 ≤ Int.emod ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv :=
      Int.emod_nonneg ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) (by omega)
    have hk2_le : (k2 : Int) + 1 ≤ subdiv := by omega
    have hprod_le : (wHi - wLo) * ((k2 : Int) + 1) ≤ (wHi - wLo) * subdiv :=
      Int.mul_le_mul_of_nonneg_left hk2_le (by omega)
    have hprod_nn : 0 ≤ (wHi - wLo) * (k2 : Int) := Int.mul_nonneg (by omega) (by omega)
    have hsub_pos : (0 : Int) < subdiv := by omega
    have hS_nn : (0 : Int) ≤ ivS := by decide
    have hq1_nn : 0 ≤ Int.ediv ((wHi - wLo) * (k2 : Int)) subdiv :=
      Int.ediv_nonneg hprod_nn (le_of_lt hsub_pos)
    have hq2_le : Int.ediv ((wHi - wLo) * ((k2 : Int) + 1) + (subdiv : Int) - 1) subdiv ≤ wHi - wLo := by nlinarith
    omega
  have hq1 := memPt_add hp1 (memPt_ivCosSin hmem1 hbd1)
  have hq2 := memPt_add hp2 (memPt_ivCosSin hmem2 hbd2)
  exact ptDistSq_lt_one hq1 hq2 hall2

/-- Combined pair-overlap checker: verifies both centers' outer arcs `[l1, u1]` and `[l2, u2]`
and either `cap1 + cap2 ≤ 3` OR both arcs have width `< 2π/3` and Eastmost-of-`c1` collides with
Westmost-of-`c2`! -/
def checkPairOverlap (c1 : IvPt) (b1 : List IvPt) (c2 : IvPt) (b2 : List IvPt)
    (l1 u1 l2 u2 : Int) (fuel subdiv : Nat) : Bool :=
  decide (0 ≤ l1 ∧ l1 ≤ u1 ∧ u1 ≤ twoPiHi ∧ 0 ≤ l2 ∧ l2 ≤ u2 ∧ u2 ≤ twoPiHi) &&
  checkCover c1 b1 0 l1 fuel &&
  checkCover c1 b1 u1 twoPiHi fuel &&
  checkCover c2 b2 0 l2 fuel &&
  checkCover c2 b2 u2 twoPiHi fuel &&
  decide (u1 - l1 < 2 * pi3Lo ∧ u2 - l2 < 2 * pi3Lo) &&
  (decide (u1 - l1 < pi3Lo ∨ u2 - l2 < pi3Lo) ||
   checkPairGrid c1 c2 l1 (u1 - pi3Lo) (l2 + pi3Lo) u2 subdiv)

/-- **Pair-Overlap Theorem on `Plane` (`|(U₁ ∪ U₂)| ≤ 3`, Certs 8 & 10):**
If `checkPairOverlap` returns `true`, then ANY mutually `≥ 1`-separated exterior unit neighbors
`U₁` of `p₁` and `U₂` of `p₂` satisfy `(U₁ ∪ U₂).card ≤ 3`! -/
theorem cert_pair_overlap_of_cover
    {c1 c2 : IvPt} {b1 b2 : List IvPt} {p1 p2 : Plane} {bs1 bs2 : List Plane}
    (hp1 : memPt c1 p1) (hbs1 : List.Forall₂ memPt b1 bs1)
    (hp2 : memPt c2 p2) (hbs2 : List.Forall₂ memPt b2 bs2)
    {l1 u1 l2 u2 : Int} {fuel subdiv : Nat} (hsub : 0 < subdiv)
    (hchk : checkPairOverlap c1 b1 c2 b2 l1 u1 l2 u2 fuel subdiv = true)
    {U1 U2 : Finset Plane}
    (hu1 : ∀ u ∈ U1, dist p1 u = 1) (hclr1 : ∀ u ∈ U1, ∀ b ∈ bs1, 1 ≤ dist u b)
    (hu2 : ∀ u ∈ U2, dist p2 u = 1) (hclr2 : ∀ u ∈ U2, ∀ b ∈ bs2, 1 ≤ dist u b)
    (hsep : ((U1 ∪ U2 : Finset Plane) : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    (U1 ∪ U2).card ≤ 3 := by
  classical
  dsimp only [checkPairOverlap] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hbds, hcov1L⟩, hcov1R⟩, hcov2L⟩, hcov2R⟩, hw2⟩, hcase⟩
  have hsep1 : (U1 : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) :=
    hsep.mono (Finset.coe_subset.mpr Finset.subset_union_left)
  have hsep2 : (U2 : Set Plane).Pairwise (fun u v => 1 ≤ dist u v) :=
    hsep.mono (Finset.coe_subset.mpr Finset.subset_union_right)
  have hc1_le2 : U1.card ≤ 2 :=
    cert_cap_of_cover hp1 hbs1 ⟨hbds.1, hbds.2.1, hbds.2.2.1⟩ (by simpa using hw2.1) hcov1L hcov1R hu1 hsep1 hclr1
  have hc2_le2 : U2.card ≤ 2 :=
    cert_cap_of_cover hp2 hbs2 ⟨hbds.2.2.2.1, hbds.2.2.2.2.1, hbds.2.2.2.2.2⟩ (by simpa using hw2.2) hcov2L hcov2R hu2 hsep2 hclr2
  rcases hcase with hcap1 | hgrid
  · rcases hcap1 with h1 | h2
    · have hc1_le1 : U1.card ≤ 1 :=
        cert_cap_of_cover hp1 hbs1 ⟨hbds.1, hbds.2.1, hbds.2.2.1⟩ (by simpa using h1) hcov1L hcov1R hu1 hsep1 hclr1
      have := Finset.card_union_le U1 U2; omega
    · have hc2_le1 : U2.card ≤ 1 :=
        cert_cap_of_cover hp2 hbs2 ⟨hbds.2.2.2.1, hbds.2.2.2.2.1, hbds.2.2.2.2.2⟩ (by simpa using h2) hcov2L hcov2R hu2 hsep2 hclr2
      have := Finset.card_union_le U1 U2; omega
  · by_contra hgt4; push Not at hgt4
    have hun_add := Finset.card_union_add_card_inter U1 U2
    have hU1_eq2 : U1.card = 2 := by omega
    have hU2_eq2 : U2.card = 2 := by omega
    have hdisj : Disjoint U1 U2 :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    -- Extract the two distinct vertices of `U1` and `U2`
    rw [Finset.card_eq_two] at hU1_eq2 hU2_eq2
    obtain ⟨a1, b1', hab1, hU1eq⟩ := hU1_eq2
    obtain ⟨a2, b2', hab2, hU2eq⟩ := hU2_eq2
    -- Helper: angle bounds for any vertex in `U1` or `U2`
    have harc1 : ∀ u ∈ U1, memIv (l1, u1) (unitAngle (u - p1)) := by
      intro u hu
      obtain ⟨hpol, hθ0, hθ2pi⟩ := unit_nb_polar (hu1 u hu)
      have hθ_hi : unitAngle (u - p1) ≤ (twoPiHi : ℝ) / (ivS : ℝ) :=
        le_of_lt (lt_trans hθ2pi two_pi_lt_twoPiHi)
      constructor
      · by_contra hlt; push Not at hlt
        have hl1p : 0 < l1 := by
          have : (0 : ℝ) < (l1 : ℝ) / (ivS : ℝ) := lt_of_le_of_lt hθ0 hlt
          exact_mod_cast (div_pos_iff_of_pos_right ivS_pos).mp this
        obtain ⟨b, hb, hdb⟩ := checkCover_sound hp1 hbs1 (by dsimp only [ivS, twoPiHi] at *; omega) hcov1L _ (by simp [hθ0]) (le_of_lt hlt) hl1p
        rw [← hpol] at hdb; linarith [hclr1 u hu b hb]
      · by_contra hgt; push Not at hgt
        have hu1lt : u1 < twoPiHi := by
          have : (u1 : ℝ) / (ivS : ℝ) < (twoPiHi : ℝ) / (ivS : ℝ) := lt_of_lt_of_le hgt hθ_hi
          exact_mod_cast (div_lt_div_iff_of_pos_right ivS_pos).mp this
        obtain ⟨b, hb, hdb⟩ := checkCover_sound hp1 hbs1 (by dsimp only [ivS, twoPiHi] at *; omega) hcov1R _ (le_of_lt hgt) hθ_hi hu1lt
        rw [← hpol] at hdb; linarith [hclr1 u hu b hb]
    have harc2 : ∀ u ∈ U2, memIv (l2, u2) (unitAngle (u - p2)) := by
      intro u hu
      obtain ⟨hpol, hθ0, hθ2pi⟩ := unit_nb_polar (hu2 u hu)
      have hθ_hi : unitAngle (u - p2) ≤ (twoPiHi : ℝ) / (ivS : ℝ) :=
        le_of_lt (lt_trans hθ2pi two_pi_lt_twoPiHi)
      constructor
      · by_contra hlt; push Not at hlt
        have hl2p : 0 < l2 := by
          have : (0 : ℝ) < (l2 : ℝ) / (ivS : ℝ) := lt_of_le_of_lt hθ0 hlt
          exact_mod_cast (div_pos_iff_of_pos_right ivS_pos).mp this
        obtain ⟨b, hb, hdb⟩ := checkCover_sound hp2 hbs2 (by dsimp only [ivS, twoPiHi] at *; omega) hcov2L _ (by simp [hθ0]) (le_of_lt hlt) hl2p
        rw [← hpol] at hdb; linarith [hclr2 u hu b hb]
      · by_contra hgt; push Not at hgt
        have hu2lt : u2 < twoPiHi := by
          have : (u2 : ℝ) / (ivS : ℝ) < (twoPiHi : ℝ) / (ivS : ℝ) := lt_of_lt_of_le hgt hθ_hi
          exact_mod_cast (div_lt_div_iff_of_pos_right ivS_pos).mp this
        obtain ⟨b, hb, hdb⟩ := checkCover_sound hp2 hbs2 (by dsimp only [ivS, twoPiHi] at *; omega) hcov2R _ (le_of_lt hgt) hθ_hi hu2lt
        rw [← hpol] at hdb; linarith [hclr2 u hu b hb]
    -- Helper: two distinct vertices in `U1` (resp. `U2`) have angular separation `≥ π/3`
    have hgap : ∀ {p : Plane} {U : Finset Plane} (hu : ∀ u ∈ U, dist p u = 1)
        (hs : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
        {x y : Plane} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y),
        Real.pi / 3 ≤ |unitAngle (x - p) - unitAngle (y - p)| := by
      intro p U hu hs x y hx hy hxy
      have hux : (x - p) 0 ^ 2 + (x - p) 1 ^ 2 = 1 := by
        have hsq : dist x p ^ 2 = 1 := by rw [dist_comm, hu x hx]; norm_num
        rw [plane_dist_sq] at hsq; simpa [PiLp.sub_apply] using hsq
      have huy : (y - p) 0 ^ 2 + (y - p) 1 ^ 2 = 1 := by
        have hsq : dist y p ^ 2 = 1 := by rw [dist_comm, hu y hy]; norm_num
        rw [plane_dist_sq] at hsq; simpa [PiLp.sub_apply] using hsq
      have hd : 1 ≤ dist (x - p) (y - p) := by
        have hsq : dist (x - p) (y - p) ^ 2 = dist x y ^ 2 := by
          rw [plane_dist_sq, plane_dist_sq]
          change (x 0 - p 0 - (y 0 - p 0)) ^ 2 + (x 1 - p 1 - (y 1 - p 1)) ^ 2 = _; ring
        have heq : dist (x - p) (y - p) = dist x y := by
          nlinarith [dist_nonneg (x := x - p) (y := y - p), dist_nonneg (x := x) (y := y)]
        rw [heq]; exact hs hx hy hxy
      by_cases hle : unitAngle (x - p) ≤ unitAngle (y - p)
      · have hg := (unitAngle_gap_ge_pi_div_three hux huy hd hle).1
        rw [abs_of_nonpos (by linarith)]; linarith
      · push Not at hle
        rw [dist_comm] at hd
        have hg := (unitAngle_gap_ge_pi_div_three huy hux hd (le_of_lt hle)).1
        rw [abs_of_pos (by linarith)]; linarith
    -- Pick Eastmost `e1 ∈ U1` (minimum angle) and Westmost `w2 ∈ U2` (maximum angle)!
    have ha1_in : a1 ∈ U1 := by rw [hU1eq]; simp
    have hb1_in : b1' ∈ U1 := by rw [hU1eq]; simp
    have ha2_in : a2 ∈ U2 := by rw [hU2eq]; simp
    have hb2_in : b2' ∈ U2 := by rw [hU2eq]; simp
    have ⟨e1, he1_in, he1_mem⟩ : ∃ e1 ∈ U1, memIv (l1, u1 - pi3Lo) (unitAngle (e1 - p1)) := by
      have hg := hgap hu1 hsep1 ha1_in hb1_in hab1
      have ha1_a := harc1 a1 ha1_in
      have hb1_a := harc1 b1' hb1_in
      have hpi3 := pi3Lo_lt_pi_div_three
      by_cases hle : unitAngle (a1 - p1) ≤ unitAngle (b1' - p1)
      · refine ⟨a1, ha1_in, ha1_a.1, ?_⟩
        rw [abs_of_nonpos (by linarith)] at hg
        simp only [Int.cast_sub, sub_div]; linarith [hb1_a.2]
      · refine ⟨b1', hb1_in, hb1_a.1, ?_⟩
        rw [abs_of_pos (by linarith)] at hg
        simp only [Int.cast_sub, sub_div]; linarith [ha1_a.2]
    have ⟨w2, hw2_in, hw2_mem⟩ : ∃ w2 ∈ U2, memIv (l2 + pi3Lo, u2) (unitAngle (w2 - p2)) := by
      have hg := hgap hu2 hsep2 ha2_in hb2_in hab2
      have ha2_a := harc2 a2 ha2_in
      have hb2_a := harc2 b2' hb2_in
      have hpi3 := pi3Lo_lt_pi_div_three
      by_cases hle : unitAngle (a2 - p2) ≤ unitAngle (b2' - p2)
      · refine ⟨b2', hb2_in, ?_, hb2_a.2⟩
        rw [abs_of_nonpos (by linarith)] at hg
        simp only [Int.cast_add, add_div]; linarith [ha2_a.1]
      · refine ⟨a2, ha2_in, ?_, ha2_a.2⟩
        rw [abs_of_pos (by linarith)] at hg
        simp only [Int.cast_add, add_div]; linarith [hb2_a.1]
    -- Apply `checkPairGrid_sound` to `e1` and `w2`!
    have hlo1_le : l1 ≤ u1 - pi3Lo := by
      have : (l1 : ℝ) / (ivS : ℝ) ≤ ((u1 - pi3Lo : Int) : ℝ) / (ivS : ℝ) :=
        le_trans he1_mem.1 he1_mem.2
      exact_mod_cast (div_le_div_iff_of_pos_right ivS_pos).mp this
    have hlo2_le : l2 + pi3Lo ≤ u2 := by
      have : ((l2 + pi3Lo : Int) : ℝ) / (ivS : ℝ) ≤ (u2 : ℝ) / (ivS : ℝ) :=
        le_trans hw2_mem.1 hw2_mem.2
      exact_mod_cast (div_le_div_iff_of_pos_right ivS_pos).mp this
    have hcol := checkPairGrid_sound hp1 hp2 hsub
      ⟨by dsimp only [ivS, twoPiHi, pi3Lo] at *; omega, hlo1_le, by dsimp only [ivS, twoPiHi, pi3Lo] at *; omega⟩
      ⟨by dsimp only [ivS, twoPiHi, pi3Lo] at *; omega, hlo2_le, by dsimp only [ivS, twoPiHi, pi3Lo] at *; omega⟩ hgrid
      (unitAngle (e1 - p1)) (unitAngle (w2 - p2)) he1_mem hw2_mem
    rw [← (unit_nb_polar (hu1 e1 he1_in)).1, ← (unit_nb_polar (hu2 w2 hw2_in)).1] at hcol
    have hne : e1 ≠ w2 := fun h => Finset.disjoint_left.mp hdisj he1_in (h ▸ hw2_in)
    have hge1 : 1 ≤ dist e1 w2 :=
      hsep (Finset.mem_coe.mpr (Finset.mem_union_left U2 he1_in))
           (Finset.mem_coe.mpr (Finset.mem_union_right U1 hw2_in)) hne
    linarith

/-! ## Section 5: Exact Rigid `h = 2` Algebraic Frame in `ℚ(√3, √11)` -/

-- Exact real coordinates of the rigid `h = 2` frame (`p_3 = 0, e_3 = 1, cos τ_3 = 5/6, sin τ_3 = √11/6`).
noncomputable section RigidH2Real

def rOmega : Plane := !₂[1 / 2, Real.sqrt 3 / 2]
def rOmegaConj : Plane := !₂[1 / 2, -(Real.sqrt 3 / 2)]
def rE2 : Plane := !₂[5 / 6, Real.sqrt 11 / 6]
def rMulC (a b : Plane) : Plane := !₂[a 0 * b 0 - a 1 * b 1, a 0 * b 1 + a 1 * b 0]

def rP3 : Plane := !₂[0, 0]
def rP4 : Plane := !₂[1, 0]
def rP5 : Plane := !₂[2, 0]
def rP6 : Plane := !₂[3, 0]
def rP2 : Plane := rP3 - rE2
def rP1 : Plane := rP2 - rE2

def rQ3 : Plane := rOmega
def rQ4 : Plane := rP4 + rOmega
def rQ5 : Plane := rP5 + rOmega
def rQ2 : Plane := rP2 + rMulC rOmega rE2
def rQ1 : Plane := rP1 + rMulC rOmega rE2

def rT1 : Plane := rQ1 + rMulC rOmega rE2
def rS2 : Plane := rQ2 + rMulC rOmega rE2
def rR3 : Plane := !₂[0, Real.sqrt 3]
def rT3 : Plane := !₂[1, Real.sqrt 3]
def rT4 : Plane := !₂[2, Real.sqrt 3]
def rS5 : Plane := !₂[3, Real.sqrt 3]

def rLat (r s : Int) : Plane :=
  !₂[(r : ℝ) + (s : ℝ) / 2, (s : ℝ) * Real.sqrt 3 / 2]

def rLm13 : Plane := rLat (-1) 3
def rL03 : Plane := rLat 0 3
def rL13 : Plane := rLat 1 3
def rLm14 : Plane := rLat (-1) 4
def rL04 : Plane := rLat 0 4
def rLm24 : Plane := rLat (-2) 4
def rLm23 : Plane := rLat (-2) 3

def rWstar : Plane := rS2 + rMulC (rR3 - rS2) rOmega
def rWother : Plane := rS2 + rMulC (rR3 - rS2) rOmegaConj
def rX1pin : Plane := rS2 + rMulC (rWstar - rS2) rOmega

end RigidH2Real

/-- Matching computable `Int`-interval enclosures of the rigid `h = 2` frame. -/
def iOmega : IvPt := ((500000, 500000), ivDivPos ivSq3 2)
def iOmegaConj : IvPt := ((500000, 500000), ivNeg (ivDivPos ivSq3 2))
def iE2 : IvPt := ((divFloor (5 * ivS) 6, divCeil (5 * ivS) 6), ivDivPos ivSq11 6)
abbrev iTau3 : Iv := (585685, 585686)

def iP3 : IvPt := ((0, 0), (0, 0))
def iP4 : IvPt := ((ivS, ivS), (0, 0))
def iP5 : IvPt := ((2 * ivS, 2 * ivS), (0, 0))
def iP6 : IvPt := ((3 * ivS, 3 * ivS), (0, 0))
def iP2 : IvPt := ptSub iP3 iE2
def iP1 : IvPt := ptSub iP2 iE2

def iQ3 : IvPt := iOmega
def iQ4 : IvPt := ptAdd iP4 iOmega
def iQ5 : IvPt := ptAdd iP5 iOmega
def iQ2 : IvPt := ptAdd iP2 (ptMulC iOmega iE2)
def iQ1 : IvPt := ptAdd iP1 (ptMulC iOmega iE2)

def iT1 : IvPt := ptAdd iQ1 (ptMulC iOmega iE2)
def iS2 : IvPt := ptAdd iQ2 (ptMulC iOmega iE2)
def iR3 : IvPt := ((0, 0), ivSq3)
def iT3 : IvPt := ((ivS, ivS), ivSq3)
def iT4 : IvPt := ((2 * ivS, 2 * ivS), ivSq3)
def iS5 : IvPt := ((3 * ivS, 3 * ivS), ivSq3)

def iLat (r s : Int) : IvPt :=
  let x := r * ivS + s * 500000
  let y :=
    if 0 ≤ s then (divFloor (s * ivSq3.1) 2, divCeil (s * ivSq3.2) 2)
    else (divFloor (s * ivSq3.2) 2, divCeil (s * ivSq3.1) 2)
  ((x, x), y)

def iLm13 : IvPt := iLat (-1) 3
def iL03 : IvPt := iLat 0 3
def iL13 : IvPt := iLat 1 3
def iLm14 : IvPt := iLat (-1) 4
def iL04 : IvPt := iLat 0 4
def iLm24 : IvPt := iLat (-2) 4
def iLm23 : IvPt := iLat (-2) 3

def iWstar : IvPt := ptAdd iS2 (ptMulC (ptSub iR3 iS2) iOmega)
def iWother : IvPt := ptAdd iS2 (ptMulC (ptSub iR3 iS2) iOmegaConj)
def iX1pin : IvPt := ptAdd iS2 (ptMulC (ptSub iWstar iS2) iOmega)

-- Soundness proofs for every rigid `h = 2` frame point!
lemma memPt_iOmega : memPt iOmega rOmega :=
  ⟨by constructor <;> norm_num [iOmega, rOmega, ivS],
   by simpa [iOmega, rOmega] using memIv_divPos (d := 2) (by decide) memIv_sq3⟩

lemma memPt_iOmegaConj : memPt iOmegaConj rOmegaConj :=
  ⟨by constructor <;> norm_num [iOmegaConj, rOmegaConj, ivS],
   by simpa [iOmegaConj, rOmegaConj] using memIv_neg (memIv_divPos (d := 2) (by decide) memIv_sq3)⟩

lemma memPt_iE2 : memPt iE2 rE2 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · dsimp only [iE2, rE2, divFloor, ivS]; norm_num
  · dsimp only [iE2, rE2, divCeil, ivS]; norm_num
  · simpa [iE2, rE2] using memIv_divPos (d := 6) (by decide) memIv_sq11

lemma memPt_iP3 : memPt iP3 rP3 := ⟨by constructor <;> norm_num [iP3, rP3, ivS], by constructor <;> norm_num [iP3, rP3, ivS]⟩
lemma memPt_iP4 : memPt iP4 rP4 := ⟨by constructor <;> norm_num [iP4, rP4, ivS], by constructor <;> norm_num [iP4, rP4, ivS]⟩
lemma memPt_iP5 : memPt iP5 rP5 := ⟨by constructor <;> norm_num [iP5, rP5, ivS], by constructor <;> norm_num [iP5, rP5, ivS]⟩
lemma memPt_iP6 : memPt iP6 rP6 := ⟨by constructor <;> norm_num [iP6, rP6, ivS], by constructor <;> norm_num [iP6, rP6, ivS]⟩
lemma memPt_iP2 : memPt iP2 rP2 := memPt_sub memPt_iP3 memPt_iE2
lemma memPt_iP1 : memPt iP1 rP1 := memPt_sub memPt_iP2 memPt_iE2
lemma memPt_iQ3 : memPt iQ3 rQ3 := memPt_iOmega
lemma memPt_iQ4 : memPt iQ4 rQ4 := memPt_add memPt_iP4 memPt_iOmega
lemma memPt_iQ5 : memPt iQ5 rQ5 := memPt_add memPt_iP5 memPt_iOmega
lemma memPt_iQ2 : memPt iQ2 rQ2 := memPt_add memPt_iP2 (memPt_mulC memPt_iOmega memPt_iE2)
lemma memPt_iQ1 : memPt iQ1 rQ1 := memPt_add memPt_iP1 (memPt_mulC memPt_iOmega memPt_iE2)
lemma memPt_iT1 : memPt iT1 rT1 := memPt_add memPt_iQ1 (memPt_mulC memPt_iOmega memPt_iE2)
lemma memPt_iS2 : memPt iS2 rS2 := memPt_add memPt_iQ2 (memPt_mulC memPt_iOmega memPt_iE2)
lemma memPt_iR3 : memPt iR3 rR3 := ⟨by constructor <;> norm_num [iR3, rR3, ivS], memIv_sq3⟩
lemma memPt_iT3 : memPt iT3 rT3 := ⟨by constructor <;> norm_num [iT3, rT3, ivS], memIv_sq3⟩
lemma memPt_iT4 : memPt iT4 rT4 := ⟨by constructor <;> norm_num [iT4, rT4, ivS], memIv_sq3⟩
lemma memPt_iS5 : memPt iS5 rS5 := ⟨by constructor <;> norm_num [iS5, rS5, ivS], memIv_sq3⟩

lemma memPt_iLat (r s : Int) (hs : 0 ≤ s) : memPt (iLat r s) (rLat r s) := by
  have hS := ivS_pos
  have hsR : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  constructor
  · dsimp only [iLat, rLat]
    have hx : ((r * ivS + s * 500000 : Int) : ℝ) / (ivS : ℝ) = (r : ℝ) + (s : ℝ) / 2 := by
      push_cast [ivS]; ring
    exact ⟨le_of_eq hx, le_of_eq hx.symm⟩
  · dsimp only [memIv, iLat, rLat]
    simp only [hs, ↓reduceIte, Fin.isValue, Matrix.cons_val_one]
    have h3 := memIv_sq3
    constructor
    · have hfl := divFloor_le (s * ivSq3.1) 2 (by decide)
      have hdiv := div_le_div_of_nonneg_right hfl (le_of_lt hS)
      have hmul : (s : ℝ) * ((ivSq3.1 : ℝ) / (ivS : ℝ)) ≤ (s : ℝ) * Real.sqrt 3 :=
        mul_le_mul_of_nonneg_left h3.1 hsR
      push_cast [ivS] at hdiv hmul ⊢
      linarith
    · have hcl := le_divCeil (s * ivSq3.2) 2 (by decide)
      have hdiv := div_le_div_of_nonneg_right hcl (le_of_lt hS)
      have hmul : (s : ℝ) * Real.sqrt 3 ≤ (s : ℝ) * ((ivSq3.2 : ℝ) / (ivS : ℝ)) :=
        mul_le_mul_of_nonneg_left h3.2 hsR
      push_cast [ivS] at hdiv hmul ⊢
      linarith

lemma memPt_iLm13 : memPt iLm13 rLm13 := memPt_iLat (-1) 3 (by decide)
lemma memPt_iL03 : memPt iL03 rL03 := memPt_iLat 0 3 (by decide)
lemma memPt_iL13 : memPt iL13 rL13 := memPt_iLat 1 3 (by decide)
lemma memPt_iLm14 : memPt iLm14 rLm14 := memPt_iLat (-1) 4 (by decide)
lemma memPt_iL04 : memPt iL04 rL04 := memPt_iLat 0 4 (by decide)
lemma memPt_iLm24 : memPt iLm24 rLm24 := memPt_iLat (-2) 4 (by decide)
lemma memPt_iLm23 : memPt iLm23 rLm23 := memPt_iLat (-2) 3 (by decide)

lemma memPt_iWstar : memPt iWstar rWstar :=
  memPt_add memPt_iS2 (memPt_mulC (memPt_sub memPt_iR3 memPt_iS2) memPt_iOmega)
lemma memPt_iWother : memPt iWother rWother :=
  memPt_add memPt_iS2 (memPt_mulC (memPt_sub memPt_iR3 memPt_iS2) memPt_iOmegaConj)
lemma memPt_iX1pin : memPt iX1pin rX1pin :=
  memPt_add memPt_iS2 (memPt_mulC (memPt_sub memPt_iWstar memPt_iS2) memPt_iOmega)

/-! ## Section 6: Pure-Kernel Certification of Certs 1–9 (Lemma 4.2 Caps) -/

/-- Check a 1D family of boxes over `[pLo, pHi]` split into `nsub` pieces, each certified with
common outer arc `[arcLo, arcHi]`. -/
def check1DCap (pLo pHi : Int) (nsub : Nat) (center : IvPt) (makeBlks : Iv → List IvPt)
    (arcLo arcHi : Int) (cap fuel : Nat) : Bool :=
  decide (0 ≤ arcLo ∧ arcLo ≤ arcHi ∧ arcHi ≤ twoPiHi ∧ arcHi - arcLo < (cap : Int) * pi3Lo) &&
  (List.range nsub).all fun j =>
    let a := pLo + Int.ediv ((pHi - pLo) * j) nsub
    let b := pLo + Int.ediv ((pHi - pLo) * (j + 1) + nsub - 1) nsub
    let blks := makeBlks (a, b)
    checkCover center blks 0 arcLo fuel && checkCover center blks arcHi twoPiHi fuel

lemma cert_1d_cap_sound {pLo pHi : Int} {nsub : Nat} {center : IvPt} {c : Plane}
    {makeBlks : Iv → List IvPt} {makeRealBlks : ℝ → List Plane}
    {arcLo arcHi : Int} {cap fuel : Nat}
    (hnsub : 0 < nsub) (hplo : pLo ≤ pHi)
    (hc : memPt center c)
    (hmk : ∀ (I : Iv) (t : ℝ), memIv I t → pLo ≤ I.1 → I.2 ≤ pHi →
      List.Forall₂ memPt (makeBlks I) (makeRealBlks t))
    (hchk : check1DCap pLo pHi nsub center makeBlks arcLo arcHi cap fuel = true)
    {t : ℝ} (ht : memIv (pLo, pHi) t)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist c u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ makeRealBlks t, 1 ≤ dist u b) :
    U.card ≤ cap := by
  dsimp only [check1DCap] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hbds, hall⟩
  obtain ⟨j, hj, hmem⟩ := grid_cell_covers hnsub hplo ht.1 ht.2
  have hj_ok := List.all_eq_true.mp hall j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at hj_ok
  have hj_bd : pLo ≤ pLo + Int.ediv ((pHi - pLo) * (j : Int)) nsub ∧
      pLo + Int.ediv ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub ≤ pHi := by
    have h1 : (nsub : Int) * Int.ediv ((pHi - pLo) * (j : Int)) nsub +
        Int.emod ((pHi - pLo) * (j : Int)) nsub = (pHi - pLo) * (j : Int) :=
      Int.mul_ediv_add_emod ((pHi - pLo) * (j : Int)) nsub
    have h2 : 0 ≤ Int.emod ((pHi - pLo) * (j : Int)) nsub :=
      Int.emod_nonneg ((pHi - pLo) * (j : Int)) (by omega)
    have h3 : (nsub : Int) * Int.ediv ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub +
        Int.emod ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub =
        (pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1 :=
      Int.mul_ediv_add_emod ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub
    have h4 : 0 ≤ Int.emod ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub :=
      Int.emod_nonneg ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) (by omega)
    have hle : (pHi - pLo) * ((j : Int) + 1) ≤ (pHi - pLo) * nsub :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hnn : 0 ≤ (pHi - pLo) * (j : Int) := Int.mul_nonneg (by omega) (by omega)
    have hns_pos : (0 : Int) < nsub := by omega
    have hq1_nn : 0 ≤ Int.ediv ((pHi - pLo) * (j : Int)) nsub :=
      Int.ediv_nonneg hnn (le_of_lt hns_pos)
    have hq2_le : Int.ediv ((pHi - pLo) * ((j : Int) + 1) + (nsub : Int) - 1) nsub ≤ pHi - pLo := by nlinarith
    omega
  exact cert_cap_of_cover hc (hmk _ t hmem hj_bd.1 hj_bd.2)
    ⟨hbds.1, hbds.2.1, hbds.2.2.1⟩ hbds.2.2.2 hj_ok.1 hj_ok.2 hunit hsep hclr

-- Parameter ranges matching `certify_5_19_intervals.py` (outer enclosures in units of `10^-6` rad):
abbrev yLo : Int := 2094395   -- < 2π/3 (exact 2.09439510 rad = 120 deg)
abbrev yHi : Int := 2387240   -- > 136.7787 deg (exact 2.38723787 rad)
abbrev x1Lo : Int := 2387237  -- < 136.7787 deg (exact 2.38723787 rad; M-1 strict outer bound!)
abbrev x1Hi : Int := 2680081  -- > 153.5573 deg (exact 2.68008065 rad)
abbrev y1Lo : Int := 1047197  -- < π/3 (60 deg)
abbrev y1Hi : Int := 1340042  -- > 76.7787 deg
abbrev r1Lo : Int := 2680080  -- < τ_3 + 2π/3
abbrev r1Hi : Int := 3141593  -- > π


-- Helper: `Forall₂` constructor for moving point `c + unit θ`
set_option maxRecDepth 16384 in
private lemma memPt_moving {C : IvPt} {c : Plane} {I : Iv} {θ : ℝ}
    (hc : memPt C c) (hθ : memIv I θ) (hbd : -64 * ivS ≤ I.1 ∧ I.2 ≤ 64 * ivS) :
    memPt (ptAdd C (ivCosSin I)) (c + !₂[Real.cos θ, Real.sin θ]) :=
  memPt_add hc (memPt_ivCosSin hθ hbd)

set_option maxRecDepth 16384 in
/-- **Cert 1 (`D2-Y1: |N(s_2) \ {q_2, t_1, r_3, L_{-1,3}, y}| ≤ 1`):** Pure kernel `decide`! -/
theorem cert1_check :
    check1DCap yLo yHi 4 iS2
      (fun ay => [iQ2, iT1, iR3, iLm13, ptAdd iR3 (ivCosSin ay)])
      2000000 2800000 1 60 = true := by decide
set_option maxRecDepth 16384 in

theorem cert1_D2_Y1_s2_cap {αy : ℝ} (hα : memIv (yLo, yHi) αy)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rS2 u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rQ2, rT1, rR3, rLm13, rR3 + !₂[Real.cos αy, Real.sin αy]], 1 ≤ dist u b) :
    U.card ≤ 1 :=
  cert_1d_cap_sound (by decide) (by decide) memPt_iS2
    (fun I t ht h1 h2 => by
      refine List.Forall₂.cons memPt_iQ2 (List.Forall₂.cons memPt_iT1
        (List.Forall₂.cons memPt_iR3 (List.Forall₂.cons memPt_iLm13
          (List.Forall₂.cons (memPt_moving memPt_iR3 ht (by dsimp only [ivS, yLo, yHi] at *; omega)) List.Forall₂.nil)))))
    cert1_check hα hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 2 (`D2-Y1: |N(L_{-1,3}) \ {r_3, t_3, L_{0,3}, L_{-1,4}, s_2, y}| ≤ 1`):** Pure kernel `decide`! -/
theorem cert2_check :
    check1DCap yLo yHi 4 iLm13
      (fun ay => [iR3, iT3, iL03, iLm14, iS2, ptAdd iR3 (ivCosSin ay)])
      2000000 2600000 1 60 = true := by decide
set_option maxRecDepth 16384 in

theorem cert2_D2_Y1_Lm13_cap {αy : ℝ} (hα : memIv (yLo, yHi) αy)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rLm13 u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rR3, rT3, rL03, rLm14, rS2, rR3 + !₂[Real.cos αy, Real.sin αy]], 1 ≤ dist u b) :
    U.card ≤ 1 :=
  cert_1d_cap_sound (by decide) (by decide) memPt_iLm13
    (fun I t ht h1 h2 => by
      refine List.Forall₂.cons memPt_iR3 (List.Forall₂.cons memPt_iT3
        (List.Forall₂.cons memPt_iL03 (List.Forall₂.cons memPt_iLm14
          (List.Forall₂.cons memPt_iS2
            (List.Forall₂.cons (memPt_moving memPt_iR3 ht (by dsimp only [ivS, yLo, yHi] at *; omega)) List.Forall₂.nil))))))
    cert2_check hα hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 3 (`D2-Y2a: |N(w*) \ {s_2, r_3, L_{-1,3}, x_1}| ≤ 2`, before `L_{-2,4}`):** Pure kernel `decide`! -/
theorem cert3_check :
    check1DCap x1Lo x1Hi 4 iWstar
      (fun ax => [iS2, iR3, iLm13, ptAdd iS2 (ivCosSin ax)])
      950000 2750000 2 60 = true := by decide
set_option maxRecDepth 16384 in

theorem cert3_D2_Y2a_wstar_before {αx : ℝ} (hα : memIv (x1Lo, x1Hi) αx)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rWstar u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rS2, rR3, rLm13, rS2 + !₂[Real.cos αx, Real.sin αx]], 1 ≤ dist u b) :
    U.card ≤ 2 :=
  cert_1d_cap_sound (by decide) (by decide) memPt_iWstar
    (fun I t ht h1 h2 => by
      refine List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iR3
        (List.Forall₂.cons memPt_iLm13
          (List.Forall₂.cons (memPt_moving memPt_iS2 ht (by dsimp only [ivS, x1Lo, x1Hi] at *; omega)) List.Forall₂.nil))))
    cert3_check hα hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 4 (`D2-Y2a: |N(w*) \ {s_2, r_3, L_{-1,3}, L_{-2,4}, x_1}| ≤ 1`, after `L_{-2,4}`):** Pure kernel `decide`! -/
theorem cert4_check :
    check1DCap x1Lo x1Hi 4 iWstar
      (fun ax => [iS2, iR3, iLm13, iLm24, ptAdd iS2 (ivCosSin ax)])
      1800000 2750000 1 60 = true := by decide
set_option maxRecDepth 16384 in

theorem cert4_D2_Y2a_wstar_after {αx : ℝ} (hα : memIv (x1Lo, x1Hi) αx)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rWstar u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rS2, rR3, rLm13, rLm24, rS2 + !₂[Real.cos αx, Real.sin αx]], 1 ≤ dist u b) :
    U.card ≤ 1 :=
  cert_1d_cap_sound (by decide) (by decide) memPt_iWstar
    (fun I t ht h1 h2 => by
      refine List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iR3
        (List.Forall₂.cons memPt_iLm13 (List.Forall₂.cons memPt_iLm24
          (List.Forall₂.cons (memPt_moving memPt_iS2 ht (by dsimp only [ivS, x1Lo, x1Hi] at *; omega)) List.Forall₂.nil)))))
    cert4_check hα hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 5 (`D2-Y2b: |N(x_1) \ {s_2, w*, t_1, q_2, r_3}| ≤ 3`, 0D pinned):** Pure kernel `decide`! -/
theorem cert5_check :
    (checkCover iX1pin [iS2, iWstar, iT1, iQ2, iR3] 0 1300000 60 &&
     checkCover iX1pin [iS2, iWstar, iT1, iQ2, iR3] 3800000 twoPiHi 60) = true := by decide
set_option maxRecDepth 16384 in

theorem cert5_D2_Y2b_x1_cap {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rX1pin u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rS2, rWstar, rT1, rQ2, rR3], 1 ≤ dist u b) :
    U.card ≤ 3 := by
  have hc := Bool.and_eq_true _ _ |>.mp cert5_check
  exact cert_cap_of_cover memPt_iX1pin
    (List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iWstar
      (List.Forall₂.cons memPt_iT1 (List.Forall₂.cons memPt_iQ2
        (List.Forall₂.cons memPt_iR3 List.Forall₂.nil)))))
    (by decide) (by decide) hc.1 hc.2 hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 6 (`D2-Y2b: w* ≤ 2` before `L_{-2,4}` and `≤ 1` after `L_{-2,4}`, 0D pinned):** Pure kernel `decide`! -/
theorem cert6a_check :
    (checkCover iWstar [iS2, iR3, iX1pin, iLm13] 0 950000 60 &&
     checkCover iWstar [iS2, iR3, iX1pin, iLm13] 2500000 twoPiHi 60) = true := by decide
set_option maxRecDepth 16384 in

theorem cert6b_check :
    (checkCover iWstar [iS2, iR3, iX1pin, iLm13, iLm24] 0 1800000 60 &&
     checkCover iWstar [iS2, iR3, iX1pin, iLm13, iLm24] 2500000 twoPiHi 60) = true := by decide
set_option maxRecDepth 16384 in

theorem cert6_D2_Y2b_wstar_before {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rWstar u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rS2, rR3, rX1pin, rLm13], 1 ≤ dist u b) :
    U.card ≤ 2 := by
  have hc := Bool.and_eq_true _ _ |>.mp cert6a_check
  exact cert_cap_of_cover memPt_iWstar
    (List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iR3
      (List.Forall₂.cons memPt_iX1pin (List.Forall₂.cons memPt_iLm13 List.Forall₂.nil))))
    (by decide) (by decide) hc.1 hc.2 hunit hsep hclr
set_option maxRecDepth 16384 in

theorem cert6_D2_Y2b_wstar_after {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rWstar u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rS2, rR3, rX1pin, rLm13, rLm24], 1 ≤ dist u b) :
    U.card ≤ 1 := by
  have hc := Bool.and_eq_true _ _ |>.mp cert6b_check
  exact cert_cap_of_cover memPt_iWstar
    (List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iR3
      (List.Forall₂.cons memPt_iX1pin (List.Forall₂.cons memPt_iLm13
        (List.Forall₂.cons memPt_iLm24 List.Forall₂.nil)))))
    (by decide) (by decide) hc.1 hc.2 hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 7 (`D2-Y2b: |N(t_1) \ {q_1, q_2, r_1, s_2, x_1, w*}| ≤ 1` over ALL `(τ_1, θ_{r_1})`):**
Note `ang(r_1 - q_1) = τ_3 + 2π/3 + f_{r_1} τ_1 ∈ [τ_3 + 2π/3, π] ⊆ [r1Lo, r1Hi]`! Pure kernel `decide`! -/
theorem cert7_check :
    check1DCap r1Lo r1Hi 4 iT1
      (fun ar => [iQ1, iQ2, ptAdd iQ1 (ivCosSin ar), iS2, iX1pin, iWstar])
      2350000 3250000 1 60 = true := by decide
set_option maxRecDepth 16384 in

theorem cert7_D2_Y2b_t1_cap {αr1 : ℝ} (hα : memIv (r1Lo, r1Hi) αr1)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rT1 u = 1)
    (hsep : (U : Set Plane).Pairwise (fun u v => 1 ≤ dist u v))
    (hclr : ∀ u ∈ U, ∀ b ∈ [rQ1, rQ2, rQ1 + !₂[Real.cos αr1, Real.sin αr1], rS2, rX1pin, rWstar], 1 ≤ dist u b) :
    U.card ≤ 1 :=
  cert_1d_cap_sound (by decide) (by decide) memPt_iT1
    (fun I t ht h1 h2 => by
      refine List.Forall₂.cons memPt_iQ1 (List.Forall₂.cons memPt_iQ2
        (List.Forall₂.cons (memPt_moving memPt_iQ1 ht (by dsimp only [ivS, r1Lo, r1Hi] at *; omega))
          (List.Forall₂.cons memPt_iS2 (List.Forall₂.cons memPt_iX1pin
            (List.Forall₂.cons memPt_iWstar List.Forall₂.nil))))))
    cert7_check hα hunit hsep hclr

set_option maxRecDepth 16384 in
/-- **Cert 8 (`D2-Z`: `(s_2, r_3)` pair overlap `≤ 3`, `|w_other - q_2| < 0.737 < 1`, `|L_{-2,3} - w*| < 0.30 < 1`):**
Pure kernel `decide`! -/
theorem cert8_check :
    (checkPairOverlap iS2 [iQ2, iT1, iR3] iR3 [iQ3, iT3, iS2]
      1300000 2720000 950000 2450000 60 2 &&
     decide ((ptDistSq iWother iQ2).2 < 543169) &&
     decide ((ptDistSq iLm23 iWstar).2 < 90000)) = true := by decide
set_option maxRecDepth 16384 in

theorem cert8_D2_Z_pair_overlap {U1 U2 : Finset Plane}
    (hu1 : ∀ u ∈ U1, dist rS2 u = 1) (hclr1 : ∀ u ∈ U1, ∀ b ∈ [rQ2, rT1, rR3], 1 ≤ dist u b)
    (hu2 : ∀ u ∈ U2, dist rR3 u = 1) (hclr2 : ∀ u ∈ U2, ∀ b ∈ [rQ3, rT3, rS2], 1 ≤ dist u b)
    (hsep : ((U1 ∪ U2 : Finset Plane) : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    (U1 ∪ U2).card ≤ 3 ∧ dist rWother rQ2 < (737 : ℝ) / 1000 ∧ dist rLm23 rWstar < (3 : ℝ) / 10 := by
  have hc := cert8_check
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨cert_pair_overlap_of_cover memPt_iS2
    (List.Forall₂.cons memPt_iQ2 (List.Forall₂.cons memPt_iT1 (List.Forall₂.cons memPt_iR3 List.Forall₂.nil)))
    memPt_iR3
    (List.Forall₂.cons memPt_iQ3 (List.Forall₂.cons memPt_iT3 (List.Forall₂.cons memPt_iS2 List.Forall₂.nil)))
    (by decide) hc.1.1 hu1 hclr1 hu2 hclr2 hsep, ?_, ?_⟩
  · have hd := (memPt_distSq memPt_iWother memPt_iQ2).2
    have h1 : ((ptDistSq iWother iQ2).2 : ℝ) / (ivS : ℝ) < ((737 : ℝ) / 1000) ^ 2 := by
      have hlt : ((ptDistSq iWother iQ2).2 : ℝ) < 543169 := by exact_mod_cast hc.1.2
      dsimp only [ivS]; norm_num at *; linarith
    nlinarith [dist_nonneg (x := rWother) (y := rQ2)]
  · have hd := (memPt_distSq memPt_iLm23 memPt_iWstar).2
    have h1 : ((ptDistSq iLm23 iWstar).2 : ℝ) / (ivS : ℝ) < ((3 : ℝ) / 10) ^ 2 := by
      have hlt : ((ptDistSq iLm23 iWstar).2 : ℝ) < 90000 := by exact_mod_cast hc.2
      dsimp only [ivS]; norm_num at *; linarith
    nlinarith [dist_nonneg (x := rLm23) (y := rWstar)]

/-- **Cert 9 (`D2-Z_notouch: |N(t_3) \ {q_3, q_4, r_3, t_4, L_{0,3}, y_1}| = 0`):** Pure kernel `decide`! -/
def checkCert9 : Bool :=
  (List.range 4).all fun j =>
    let a := y1Lo + Int.ediv ((y1Hi - y1Lo) * (j : Int)) (4 : Nat)
    let b := y1Lo + Int.ediv ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat)
    checkCover iT3 [iQ3, iQ4, iR3, iT4, iL03, ptAdd iR3 (ivCosSin (a, b))] 0 twoPiHi 80
set_option maxRecDepth 16384 in

theorem cert9_check : checkCert9 = true := by decide
set_option maxRecDepth 16384 in

theorem cert9_D2_Znt_t3_zero {αy1 : ℝ} (hα : memIv (y1Lo, y1Hi) αy1)
    {U : Finset Plane}
    (hunit : ∀ u ∈ U, dist rT3 u = 1)
    (hclr : ∀ u ∈ U, ∀ b ∈ [rQ3, rQ4, rR3, rT4, rL03, rR3 + !₂[Real.cos αy1, Real.sin αy1]], 1 ≤ dist u b) :
    U.card = 0 := by
  obtain ⟨j, hj, hmem⟩ := grid_cell_covers (by decide : 0 < 4) (by decide : y1Lo ≤ y1Hi) hα.1 hα.2
  have hchk9 := cert9_check
  dsimp only [checkCert9] at hchk9
  have hj_ok := List.all_eq_true.mp hchk9 j (List.mem_range.mpr hj)
  have hj_bd : -64 * ivS ≤ y1Lo + Int.ediv ((y1Hi - y1Lo) * (j : Int)) (4 : Nat) ∧
      y1Lo + Int.ediv ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat) ≤ 64 * ivS := by
    have hnn : 0 ≤ (y1Hi - y1Lo) * (j : Int) := Int.mul_nonneg (by decide) (by omega)
    have hq1_nn : 0 ≤ Int.ediv ((y1Hi - y1Lo) * (j : Int)) (4 : Nat) := Int.ediv_nonneg hnn (by decide)
    have h3 : (4 : Int) * Int.ediv ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat) +
        Int.emod ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat) =
        (y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1 :=
      Int.mul_ediv_add_emod ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat)
    have h4 : 0 ≤ Int.emod ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (4 : Nat) :=
      Int.emod_nonneg ((y1Hi - y1Lo) * ((j : Int) + 1) + ((4 : Nat) : Int) - 1) (by decide : (4 : Int) ≠ 0)
    dsimp only [ivS, y1Lo, y1Hi] at *
    omega
  exact cert_cap0_of_cover memPt_iT3
    (List.Forall₂.cons memPt_iQ3 (List.Forall₂.cons memPt_iQ4 (List.Forall₂.cons memPt_iR3
      (List.Forall₂.cons memPt_iT4 (List.Forall₂.cons memPt_iL03
        (List.Forall₂.cons (memPt_moving memPt_iR3 hmem hj_bd) List.Forall₂.nil))))))
    hj_ok hunit hclr

/-! ## Section 7: Pure-Kernel Certification of Cert 10 (Lemma 4.1 / Lemma C — 14 Adaptive 2D Boxes!) -/

-- Exact real Lemma C frame (`p_4 = 0, e_4 = 1`, parameterized by `(τ_5, θ_{s_5})`)
noncomputable section LemmaCReal
def lcQ3 : Plane := !₂[-1, 0] + rOmega
def lcQ4 : Plane := rOmega
def lcT3 : Plane := !₂[-1, 0] + (rOmega + rOmega)
def lcR3 : Plane := !₂[-2, 0] + (rOmega + rOmega)
def lcQ5 (τ5 : ℝ) : Plane := !₂[1, 0] + rMulC rOmega !₂[Real.cos (-τ5), Real.sin (-τ5)]
def lcT4 (τ5 : ℝ) : Plane := lcQ4 + rMulC rOmega !₂[Real.cos (-τ5), Real.sin (-τ5)]
def lcS5 (τ5 θs5 : ℝ) : Plane := lcQ5 τ5 + !₂[Real.cos θs5, Real.sin θs5]
end LemmaCReal

-- Matching `Int`-interval Lemma C frame
def iLcQ3 : IvPt := ptAdd ((-ivS, -ivS), (0, 0)) iOmega
def iLcQ4 : IvPt := iOmega
def iLcT3 : IvPt := ptAdd ((-ivS, -ivS), (0, 0)) (ptAdd iOmega iOmega)
def iLcR3 : IvPt := ptAdd ((-2 * ivS, -2 * ivS), (0, 0)) (ptAdd iOmega iOmega)
set_option maxRecDepth 16384 in

lemma memPt_iLcQ3 : memPt iLcQ3 lcQ3 :=
  memPt_add ⟨by constructor <;> norm_num [ivS], by constructor <;> norm_num [ivS]⟩ memPt_iOmega
set_option maxRecDepth 16384 in
lemma memPt_iLcQ4 : memPt iLcQ4 lcQ4 := memPt_iOmega
set_option maxRecDepth 16384 in
lemma memPt_iLcT3 : memPt iLcT3 lcT3 :=
  memPt_add ⟨by constructor <;> norm_num [ivS], by constructor <;> norm_num [ivS]⟩
    (memPt_add memPt_iOmega memPt_iOmega)
set_option maxRecDepth 16384 in
lemma memPt_iLcR3 : memPt iLcR3 lcR3 :=
  memPt_add ⟨by constructor <;> norm_num [ivS], by constructor <;> norm_num [ivS]⟩
    (memPt_add memPt_iOmega memPt_iOmega)

/-- Remaining turn upper bound `π/3 - τ_3 < 0.461513`. -/
abbrev remHi : Int := pi3Hi - iTau3.1  -- 461513

/-- Adaptive 2D box certificate specification `(t5Lo, t5Hi, s5Lo, s5Hi, l3, u3, l4, u4)`. -/
def checkCert10Box (t5Lo t5Hi s5Lo s5Hi l3 u3 l4 u4 : Int) : Bool :=
  let e5 := ivCosSin (ivNeg (t5Lo, t5Hi))
  let q5 := ptAdd ((ivS, ivS), (0, 0)) (ptMulC iOmega e5)
  let t4 := ptAdd iLcQ4 (ptMulC iOmega e5)
  let s5 := ptAdd q5 (ivCosSin (s5Lo, s5Hi))
  checkPairOverlap iLcT3 [iLcQ3, iLcQ4, iLcR3, t4] t4 [iLcQ4, q5, iLcT3, s5] l3 u3 l4 u4 80 3
set_option maxRecDepth 16384 in

lemma cert10_box_sound {t5Lo t5Hi s5Lo s5Hi l3 u3 l4 u4 : Int}
    (ht5_bd : -60 * ivS ≤ t5Lo ∧ t5Hi ≤ 60 * ivS)
    (hs5_bd : -60 * ivS ≤ s5Lo ∧ s5Hi ≤ 60 * ivS)
    (hchk : checkCert10Box t5Lo t5Hi s5Lo s5Hi l3 u3 l4 u4 = true)
    {τ5 θs5 : ℝ} (hτ5 : memIv (t5Lo, t5Hi) τ5) (hθs5 : memIv (s5Lo, s5Hi) θs5)
    {U1 U2 : Finset Plane}
    (hu1 : ∀ u ∈ U1, dist lcT3 u = 1)
    (hclr1 : ∀ u ∈ U1, ∀ b ∈ [lcQ3, lcQ4, lcR3, lcT4 τ5], 1 ≤ dist u b)
    (hu2 : ∀ u ∈ U2, dist (lcT4 τ5) u = 1)
    (hclr2 : ∀ u ∈ U2, ∀ b ∈ [lcQ4, lcQ5 τ5, lcT3, lcS5 τ5 θs5], 1 ≤ dist u b)
    (hsep : ((U1 ∪ U2 : Finset Plane) : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    (U1 ∪ U2).card ≤ 3 := by
  have he5 : memPt (ivCosSin (ivNeg (t5Lo, t5Hi))) !₂[Real.cos (-τ5), Real.sin (-τ5)] :=
    memPt_ivCosSin (memIv_neg hτ5) (by dsimp only [ivNeg, ivS] at *; omega)
  have hq5 : memPt (ptAdd ((ivS, ivS), (0, 0)) (ptMulC iOmega (ivCosSin (ivNeg (t5Lo, t5Hi))))) (lcQ5 τ5) :=
    memPt_add ⟨by constructor <;> norm_num [ivS], by constructor <;> norm_num [ivS]⟩
      (memPt_mulC memPt_iOmega he5)
  have ht4 : memPt (ptAdd iLcQ4 (ptMulC iOmega (ivCosSin (ivNeg (t5Lo, t5Hi))))) (lcT4 τ5) :=
    memPt_add memPt_iLcQ4 (memPt_mulC memPt_iOmega he5)
  have hs5 : memPt (ptAdd (ptAdd ((ivS, ivS), (0, 0)) (ptMulC iOmega (ivCosSin (ivNeg (t5Lo, t5Hi)))))
      (ivCosSin (s5Lo, s5Hi))) (lcS5 τ5 θs5) :=
    memPt_add hq5 (memPt_ivCosSin hθs5 (by dsimp only [ivS] at *; omega))
  exact cert_pair_overlap_of_cover memPt_iLcT3
    (List.Forall₂.cons memPt_iLcQ3 (List.Forall₂.cons memPt_iLcQ4
      (List.Forall₂.cons memPt_iLcR3 (List.Forall₂.cons ht4 List.Forall₂.nil))))
    ht4
    (List.Forall₂.cons memPt_iLcQ4 (List.Forall₂.cons hq5
      (List.Forall₂.cons memPt_iLcT3 (List.Forall₂.cons hs5 List.Forall₂.nil))))
    (by decide) hchk hu1 hclr1 hu2 hclr2 hsep

-- All 14 adaptive 2D boxes covering `[0, remHi] × [iTau3.1, pi3Hi]` verified individually by pure kernel `decide`!
set_option maxRecDepth 16384 in
theorem cert10_box0  : checkCert10Box 0      115378 585685 816441  880000 2103186 365000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box1  : checkCert10Box 115378 230756 585685 816441  765000 2103186 350000 2183186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box2  : checkCert10Box 0      230756 816441 1047198 715000 2103186 430000 2233186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box3  : checkCert10Box 230756 288445 585685 701063  715000 2103186 445000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box4  : checkCert10Box 288445 346134 585685 701063  665000 2103186 445000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box5  : checkCert10Box 230756 346134 701063 816441  645000 2103186 465000 2203186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box6  : checkCert10Box 346134 403823 585685 701063  600000 2103186 445000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box7  : checkCert10Box 403823 432668 585685 643374  595000 2103186 515000 2138186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box8  : checkCert10Box 432668 461513 585685 643374  565000 2103186 515000 2133186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box9  : checkCert10Box 403823 461513 643374 701063  550000 2103186 515000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box10 : checkCert10Box 346134 403823 701063 816441  600000 2103186 565000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box11 : checkCert10Box 403823 461513 701063 816441  550000 2103186 565000 2168186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box12 : checkCert10Box 230756 346134 816441 1047198 645000 2103186 550000 2203186 = true := by decide
set_option maxRecDepth 16384 in
theorem cert10_box13 : checkCert10Box 346134 461513 816441 1047198 530000 2103186 530000 2218186 = true := by decide

set_option maxRecDepth 16384 in
/-- **Cert 10 / Lemma 4.1 (Lemma C) End-to-End Euclidean Theorem on `Plane`:**
Uniformly over ALL `τ_5 ∈ [0, π/3 - τ_3]` and ALL valid `θ_{s_5} ∈ [τ_3, π/3]`
(covering every `(τ_5, τ_6, f_{s_5})` with `τ_5 + τ_6 ≤ π/3 - τ_3`),
`|(N(t_3) ∪ N(t_4)) \ {q_3, q_4, q_5, r_3, s_5}| ≤ 3`! -/
theorem cert10_lemma_C_pair_overlap {τ5 θs5 : ℝ}
    (hτ5 : memIv (0, remHi) τ5)
    (hθs5 : memIv (iTau3.1, pi3Hi) θs5)
    {U1 U2 : Finset Plane}
    (hu1 : ∀ u ∈ U1, dist lcT3 u = 1)
    (hclr1 : ∀ u ∈ U1, ∀ b ∈ [lcQ3, lcQ4, lcR3, lcT4 τ5], 1 ≤ dist u b)
    (hu2 : ∀ u ∈ U2, dist (lcT4 τ5) u = 1)
    (hclr2 : ∀ u ∈ U2, ∀ b ∈ [lcQ4, lcQ5 τ5, lcT3, lcS5 τ5 θs5], 1 ≤ dist u b)
    (hsep : ((U1 ∪ U2 : Finset Plane) : Set Plane).Pairwise (fun u v => 1 ≤ dist u v)) :
    (U1 ∪ U2).card ≤ 3 := by
  have hS := ivS_pos
  rcases hτ5 with ⟨ht0, htm⟩
  rcases hθs5 with ⟨hs0, hsm⟩
  by_cases hA : τ5 ≤ (230756 : ℝ) / (ivS : ℝ)
  · by_cases hB : θs5 ≤ (816441 : ℝ) / (ivS : ℝ)
    · by_cases hC : τ5 ≤ (115378 : ℝ) / (ivS : ℝ)
      · exact cert10_box_sound (by decide) (by decide) cert10_box0 ⟨ht0, hC⟩ ⟨hs0, hB⟩ hu1 hclr1 hu2 hclr2 hsep
      · exact cert10_box_sound (by decide) (by decide) cert10_box1 ⟨le_of_not_ge hC, hA⟩ ⟨hs0, hB⟩ hu1 hclr1 hu2 hclr2 hsep
    · exact cert10_box_sound (by decide) (by decide) cert10_box2 ⟨ht0, hA⟩ ⟨le_of_not_ge hB, hsm⟩ hu1 hclr1 hu2 hclr2 hsep
  · push Not at hA
    by_cases hB : θs5 ≤ (816441 : ℝ) / (ivS : ℝ)
    · by_cases hC : τ5 ≤ (346134 : ℝ) / (ivS : ℝ)
      · by_cases hD : θs5 ≤ (701063 : ℝ) / (ivS : ℝ)
        · by_cases hE : τ5 ≤ (288445 : ℝ) / (ivS : ℝ)
          · exact cert10_box_sound (by decide) (by decide) cert10_box3 ⟨le_of_lt hA, hE⟩ ⟨hs0, hD⟩ hu1 hclr1 hu2 hclr2 hsep
          · exact cert10_box_sound (by decide) (by decide) cert10_box4 ⟨le_of_not_ge hE, hC⟩ ⟨hs0, hD⟩ hu1 hclr1 hu2 hclr2 hsep
        · exact cert10_box_sound (by decide) (by decide) cert10_box5 ⟨le_of_lt hA, hC⟩ ⟨le_of_not_ge hD, hB⟩ hu1 hclr1 hu2 hclr2 hsep
      · push Not at hC
        by_cases hD : θs5 ≤ (701063 : ℝ) / (ivS : ℝ)
        · by_cases hE : τ5 ≤ (403823 : ℝ) / (ivS : ℝ)
          · exact cert10_box_sound (by decide) (by decide) cert10_box6 ⟨le_of_lt hC, hE⟩ ⟨hs0, hD⟩ hu1 hclr1 hu2 hclr2 hsep
          · push Not at hE
            by_cases hF : θs5 ≤ (643374 : ℝ) / (ivS : ℝ)
            · by_cases hG : τ5 ≤ (432668 : ℝ) / (ivS : ℝ)
              · exact cert10_box_sound (by decide) (by decide) cert10_box7 ⟨le_of_lt hE, hG⟩ ⟨hs0, hF⟩ hu1 hclr1 hu2 hclr2 hsep
              · exact cert10_box_sound (by decide) (by decide) cert10_box8 ⟨le_of_not_ge hG, htm⟩ ⟨hs0, hF⟩ hu1 hclr1 hu2 hclr2 hsep
            · exact cert10_box_sound (by decide) (by decide) cert10_box9 ⟨le_of_lt hE, htm⟩ ⟨le_of_not_ge hF, hD⟩ hu1 hclr1 hu2 hclr2 hsep
        · push Not at hD
          by_cases hE : τ5 ≤ (403823 : ℝ) / (ivS : ℝ)
          · exact cert10_box_sound (by decide) (by decide) cert10_box10 ⟨le_of_lt hC, hE⟩ ⟨le_of_lt hD, hB⟩ hu1 hclr1 hu2 hclr2 hsep
          · exact cert10_box_sound (by decide) (by decide) cert10_box11 ⟨le_of_not_ge hE, htm⟩ ⟨le_of_lt hD, hB⟩ hu1 hclr1 hu2 hclr2 hsep
    · push Not at hB
      by_cases hC : τ5 ≤ (346134 : ℝ) / (ivS : ℝ)
      · exact cert10_box_sound (by decide) (by decide) cert10_box12 ⟨le_of_lt hA, hC⟩ ⟨le_of_lt hB, hsm⟩ hu1 hclr1 hu2 hclr2 hsep
      · exact cert10_box_sound (by decide) (by decide) cert10_box13 ⟨le_of_not_ge hC, htm⟩ ⟨le_of_lt hB, hsm⟩ hu1 hclr1 hu2 hclr2 hsep

/-! ## Section 8: Pure-Kernel Certification of Cert 12 (100 % of Rigid D2 Separations `d > 1`) -/

/-- All 16 reachable right-grain lattice coordinates in rigid `h = 2` (exact match to `certify_5_19_intervals.py`). -/
def allD2LatCoords : List (Int × Int) :=
  [(-1, 3), (-1, 4), (-1, 5), (-1, 6),
   (-2, 4), (-2, 5),
   (0, 3),  (0, 4),  (0, 5),  (0, 6),
   (1, 3),  (1, 4),  (1, 5),
   (2, 2),  (2, 3),  (3, 2)]

def baseStripIv : List IvPt :=
  [iP1, iP2, iP3, iP4, iP5, iP6, iQ1, iQ2, iQ3, iQ4, iQ5, iT1, iT3, iT4, iS5]

def baseStripNoT1Iv : List IvPt :=
  [iP1, iP2, iP3, iP4, iP5, iP6, iQ1, iQ2, iQ3, iQ4, iQ5, iT3, iT4, iS5]

def baseStripNoT3Iv : List IvPt :=
  [iP1, iP2, iP3, iP4, iP5, iP6, iQ1, iQ2, iQ3, iQ4, iQ5, iT1, iT4, iS5]

def subBoxes (lo hi : Int) (n : Nat) : List Iv :=
  (List.range n).map fun (i : Nat) =>
    (lo + Int.ediv ((hi - lo) * (i : Int)) n,
     lo + Int.ediv ((hi - lo) * ((i : Int) + 1) + (n : Int) - 1) n)

def allStrictSep (srcs dsts : List IvPt) : Bool :=
  srcs.all fun s => dsts.all fun d => ivS < (ptDistSq s d).1

/-- **Cert 12a:** All fixed & moving D2 vertices `{w*, x_1_pinned, x_1, y, y_1}` vs all base strip
and all 16 reachable right-grain lattice vertices (exact match to `certify_5_19_intervals.py` lines 581–611). -/
def checkCert12a : Bool :=
  let allLat := allD2LatCoords.map (fun c => iLat c.1 c.2)
  let x1Pts := (subBoxes x1Lo x1Hi 4).map (fun b => ptAdd iS2 (ivCosSin b))
  let yPts  := (subBoxes yLo  yHi  4).map (fun b => ptAdd iR3 (ivCosSin b))
  let y1Pts := (subBoxes y1Lo y1Hi 4).map (fun b => ptAdd iR3 (ivCosSin b))
  let yLat  := (allD2LatCoords.filter (fun c => c != (-1, 3) && c != (-2, 4))).map (fun c => iLat c.1 c.2)
  let y1Lat := (allD2LatCoords.filter (fun c =>
    c != (-1, 3) && c != (-1, 4) && c != (-2, 4) && c != (-2, 5) && c != (0, 3))).map (fun c => iLat c.1 c.2)
  allStrictSep [iWstar] (baseStripIv ++ allLat) &&
  allStrictSep [iX1pin] (baseStripIv ++ [iR3] ++ allLat) &&
  allStrictSep x1Pts (baseStripNoT1Iv ++ [iR3] ++ allLat) &&
  allStrictSep yPts  (baseStripIv ++ yLat) &&
  allStrictSep y1Pts (baseStripNoT3Iv ++ [iS2] ++ y1Lat)

/-- **Cert 12b:** `{w*, x_1, y, y_1}` vs left-end strip vertices `{p_0, q_0, p_{-1}}`, and
`{w*, y_1}` vs `r_1`, uniformly over ALL `τ_1 ∈ [0, π/3 - τ_3]`, `α_{p_{-1}} ∈ [2π/3, 5π/3]`, `f_{r_1} ∈ [0, 1]`. -/
def checkCert12b : Bool :=
  let x1Pts := (subBoxes x1Lo x1Hi 4).map (fun b => ptAdd iS2 (ivCosSin b))
  let yPts  := (subBoxes yLo  yHi  4).map (fun b => ptAdd iR3 (ivCosSin b))
  let y1Pts := (subBoxes y1Lo y1Hi 4).map (fun b => ptAdd iR3 (ivCosSin b))
  let allSrc := [iWstar] ++ x1Pts ++ yPts ++ y1Pts
  let e0Boxes := subBoxes iTau3.1 pi3Hi 2
  let pmBoxes := subBoxes (iTau3.1 + 2 * pi3Lo) twoPiHi 6
  let r1Boxes := subBoxes (iTau3.1 + 2 * pi3Lo) ivPi.2 2
  (e0Boxes.all fun ae0 =>
    let e0 := ivCosSin ae0
    let p0 := ptSub iP1 e0
    let q0 := ptAdd p0 (ptMulC iOmega e0)
    allStrictSep allSrc [p0, q0] &&
    pmBoxes.all fun apm =>
      let pm1 := ptAdd p0 (ivCosSin apm)
      allStrictSep allSrc [pm1]) &&
  (r1Boxes.all fun ar1 =>
    let r1 := ptAdd iQ1 (ivCosSin ar1)
    allStrictSep ([iWstar] ++ y1Pts) [r1])

/-- **Cert 12c:** `{w*, x_1, y, y_1}` vs right-end strip vertices `{p_7, p_8, q_6, q_7, s_5}`,
uniformly over ALL `τ_6, τ_7` with `τ_6 + τ_7 ≤ π/3 - τ_3` and `f_{s_5} ∈ [0, 1]`. -/
def checkCert12c : Bool :=
  let x1Pts := (subBoxes x1Lo x1Hi 4).map (fun b => ptAdd iS2 (ivCosSin b))
  let yPts  := (subBoxes yLo  yHi  4).map (fun b => ptAdd iR3 (ivCosSin b))
  let y1Pts := (subBoxes y1Lo y1Hi 4).map (fun b => ptAdd iR3 (ivCosSin b))
  let allSrc := [iWstar] ++ x1Pts ++ yPts ++ y1Pts
  let t6Boxes := subBoxes 0 remHi 2
  let s5Boxes := subBoxes iTau3.1 pi3Hi 2
  (t6Boxes.all fun at6 =>
    let e6 := ivCosSin (ivNeg at6)
    let p7 := ptAdd iP6 e6
    let q6 := ptAdd iP6 (ptMulC iOmega e6)
    allStrictSep allSrc [p7, q6] &&
    t6Boxes.all fun aphi =>
      let e7 := ivCosSin (ivNeg aphi)
      let p8 := ptAdd p7 e7
      let q7 := ptAdd p7 (ptMulC iOmega e7)
      allStrictSep allSrc [p8, q7]) &&
  (s5Boxes.all fun as5 =>
    let s5v := ptAdd iQ5 (ivCosSin as5)
    allStrictSep allSrc [s5v])
set_option maxRecDepth 16384 in

theorem cert12a_check : checkCert12a = true := by decide
set_option maxRecDepth 16384 in
theorem cert12b_check : checkCert12b = true := by decide
set_option maxRecDepth 16384 in
theorem cert12c_check : checkCert12c = true := by decide

set_option maxRecDepth 16384 in
/-- Helper lifting `allStrictSep` over paired interval/real lists to `∀ s ∈ rs, ∀ d ∈ rd, 1 < dist s d`. -/
lemma allStrictSep_sound {is id : List IvPt} {rs rd : List Plane}
    (hs : List.Forall₂ memPt is rs) (hd : List.Forall₂ memPt id rd)
    (hchk : allStrictSep is id = true) :
    ∀ s ∈ rs, ∀ d ∈ rd, 1 < dist s d := by
  intro s hs_mem d hd_mem
  obtain ⟨si, hsi_mem, hsi_pt⟩ := forall₂_mem_right hs hs_mem
  obtain ⟨di, hdi_mem, hdi_pt⟩ := forall₂_mem_right hd hd_mem
  have h1 := List.all_eq_true.mp hchk si hsi_mem
  have h2 := List.all_eq_true.mp h1 di hdi_mem
  exact ptDistSq_gt_one hsi_pt hdi_pt (decide_eq_true_eq.mp h2)
set_option maxRecDepth 16384 in

private lemma subBoxes_covers (lo hi : Int) (n : Nat) {θ : ℝ}
    (hn : 0 < n) (hlo : lo ≤ hi) (hθ : memIv (lo, hi) θ) :
    ∃ b ∈ subBoxes lo hi n, memIv b θ ∧ lo ≤ b.1 ∧ b.2 ≤ hi := by
  obtain ⟨k, hk, hmem⟩ := grid_cell_covers hn hlo hθ.1 hθ.2
  refine ⟨(lo + Int.ediv ((hi - lo) * (k : Int)) n,
           lo + Int.ediv ((hi - lo) * ((k : Int) + 1) + (n : Int) - 1) n),
    ?_, hmem, ?_, ?_⟩
  · simp only [subBoxes, List.mem_map, List.mem_range]
    exact ⟨k, hk, rfl⟩
  · have hnn : 0 ≤ (hi - lo) * (k : Int) := Int.mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ Int.ediv ((hi - lo) * (k : Int)) n := Int.ediv_nonneg hnn (by omega : (0 : Int) ≤ n)
    omega
  · have h1 : (n : Int) * Int.ediv ((hi - lo) * ((k : Int) + 1) + (n : Int) - 1) n +
        Int.emod ((hi - lo) * ((k : Int) + 1) + (n : Int) - 1) n =
        (hi - lo) * ((k : Int) + 1) + (n : Int) - 1 :=
      Int.mul_ediv_add_emod _ _
    have h2 : 0 ≤ Int.emod ((hi - lo) * ((k : Int) + 1) + (n : Int) - 1) n :=
      Int.emod_nonneg _ (by omega)
    have hle : (hi - lo) * ((k : Int) + 1) ≤ (hi - lo) * n :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hn_pos : (0 : Int) < n := by omega
    have hq : Int.ediv ((hi - lo) * ((k : Int) + 1) + (n : Int) - 1) n ≤ hi - lo := by nlinarith
    omega
set_option maxRecDepth 16384 in

private lemma allStrictSep_pair {srcs dsts : List IvPt} {si di : IvPt} {s d : Plane}
    (hchk : allStrictSep srcs dsts = true)
    (hsi : si ∈ srcs) (hdi : di ∈ dsts) (hs : memPt si s) (hd : memPt di d) :
    1 < dist s d := by
  have h1 := List.all_eq_true.mp hchk si hsi
  have h2 := List.all_eq_true.mp h1 di hdi
  exact ptDistSq_gt_one hs hd (decide_eq_true_eq.mp h2)
set_option maxRecDepth 16384 in

private lemma forall₂_append_pt {l1 l2 : List IvPt} {r1 r2 : List Plane}
    (h1 : List.Forall₂ memPt l1 r1) (h2 : List.Forall₂ memPt l2 r2) :
    List.Forall₂ memPt (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact List.Forall₂.cons h ih
set_option maxRecDepth 16384 in

private lemma forall₂_baseStrip :
    List.Forall₂ memPt baseStripIv
      [rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT3, rT4, rS5] :=
  List.Forall₂.cons memPt_iP1 (List.Forall₂.cons memPt_iP2 (List.Forall₂.cons memPt_iP3
    (List.Forall₂.cons memPt_iP4 (List.Forall₂.cons memPt_iP5 (List.Forall₂.cons memPt_iP6
    (List.Forall₂.cons memPt_iQ1 (List.Forall₂.cons memPt_iQ2 (List.Forall₂.cons memPt_iQ3
    (List.Forall₂.cons memPt_iQ4 (List.Forall₂.cons memPt_iQ5 (List.Forall₂.cons memPt_iT1
    (List.Forall₂.cons memPt_iT3 (List.Forall₂.cons memPt_iT4
    (List.Forall₂.cons memPt_iS5 List.Forall₂.nil))))))))))))))
set_option maxRecDepth 16384 in

private lemma forall₂_baseStripNoT1 :
    List.Forall₂ memPt baseStripNoT1Iv
      [rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT3, rT4, rS5] :=
  List.Forall₂.cons memPt_iP1 (List.Forall₂.cons memPt_iP2 (List.Forall₂.cons memPt_iP3
    (List.Forall₂.cons memPt_iP4 (List.Forall₂.cons memPt_iP5 (List.Forall₂.cons memPt_iP6
    (List.Forall₂.cons memPt_iQ1 (List.Forall₂.cons memPt_iQ2 (List.Forall₂.cons memPt_iQ3
    (List.Forall₂.cons memPt_iQ4 (List.Forall₂.cons memPt_iQ5
    (List.Forall₂.cons memPt_iT3 (List.Forall₂.cons memPt_iT4
    (List.Forall₂.cons memPt_iS5 List.Forall₂.nil)))))))))))))
set_option maxRecDepth 16384 in

private lemma forall₂_baseStripNoT3 :
    List.Forall₂ memPt baseStripNoT3Iv
      [rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT4, rS5] :=
  List.Forall₂.cons memPt_iP1 (List.Forall₂.cons memPt_iP2 (List.Forall₂.cons memPt_iP3
    (List.Forall₂.cons memPt_iP4 (List.Forall₂.cons memPt_iP5 (List.Forall₂.cons memPt_iP6
    (List.Forall₂.cons memPt_iQ1 (List.Forall₂.cons memPt_iQ2 (List.Forall₂.cons memPt_iQ3
    (List.Forall₂.cons memPt_iQ4 (List.Forall₂.cons memPt_iQ5 (List.Forall₂.cons memPt_iT1
    (List.Forall₂.cons memPt_iT4 (List.Forall₂.cons memPt_iS5 List.Forall₂.nil)))))))))))))
set_option maxRecDepth 16384 in

private lemma forall₂_d2Lat (p : Int × Int → Bool) :
    List.Forall₂ memPt ((allD2LatCoords.filter p).map (fun c => iLat c.1 c.2))
      ((allD2LatCoords.filter p).map (fun c => rLat c.1 c.2)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun c hc => ?_
  have hc' : c ∈ allD2LatCoords := (List.mem_filter.mp hc).1
  have hs : 0 ≤ c.2 := by
    simp only [allD2LatCoords, List.mem_cons, List.not_mem_nil, or_false] at hc'
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact memPt_iLat c.1 c.2 hs

set_option maxRecDepth 16384 in
/-- **Cert 12a (1/5) Euclidean Separation Theorem for `w*` on `Plane`:**
Strict `dist > 1` against every base strip vertex and all 16 reachable right-grain lattice points. -/
theorem cert12a_wstar_sep :
    ∀ d ∈ ([rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT3, rT4, rS5] ++
      allD2LatCoords.map (fun c => rLat c.1 c.2)),
      1 < dist rWstar d := by
  have hchk := cert12a_check; dsimp only [checkCert12a] at hchk; simp only [Bool.and_eq_true] at hchk
  have hlat : List.Forall₂ memPt (allD2LatCoords.map (fun c => iLat c.1 c.2))
      (allD2LatCoords.map (fun c => rLat c.1 c.2)) := by
    simpa [List.filter_true] using forall₂_d2Lat (fun _ => true)
  exact fun d hd => allStrictSep_sound (List.Forall₂.cons memPt_iWstar List.Forall₂.nil)
    (forall₂_append_pt forall₂_baseStrip hlat) hchk.1.1.1.1 rWstar (List.mem_cons_self ..) d hd

set_option maxRecDepth 16384 in
/-- **Cert 12a (2/5) Euclidean Separation Theorem for `x_1_pinned` (Y2b) on `Plane`:** -/
theorem cert12a_x1pin_sep :
    ∀ d ∈ ([rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT3, rT4, rS5] ++ [rR3] ++
      allD2LatCoords.map (fun c => rLat c.1 c.2)),
      1 < dist rX1pin d := by
  have hchk := cert12a_check; dsimp only [checkCert12a] at hchk; simp only [Bool.and_eq_true] at hchk
  have hlat : List.Forall₂ memPt (allD2LatCoords.map (fun c => iLat c.1 c.2))
      (allD2LatCoords.map (fun c => rLat c.1 c.2)) := by
    simpa [List.filter_true] using forall₂_d2Lat (fun _ => true)
  have hdst := forall₂_append_pt (forall₂_append_pt forall₂_baseStrip
    (List.Forall₂.cons memPt_iR3 List.Forall₂.nil)) hlat
  exact fun d hd => allStrictSep_sound (List.Forall₂.cons memPt_iX1pin List.Forall₂.nil)
    hdst hchk.1.1.1.2 rX1pin (List.mem_cons_self ..) d hd

set_option maxRecDepth 16384 in
/-- **Cert 12a (3/5) Euclidean Separation Theorem for moving `x_1(αx)` on `Plane`:** -/
theorem cert12a_x1_sep {αx : ℝ} (hα : memIv (x1Lo, x1Hi) αx) :
    ∀ d ∈ ([rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT3, rT4, rS5] ++ [rR3] ++
      allD2LatCoords.map (fun c => rLat c.1 c.2)),
      1 < dist (rS2 + !₂[Real.cos αx, Real.sin αx]) d := by
  have hchk := cert12a_check; dsimp only [checkCert12a] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨b, hb_mem, hb_α, hlo, hhi⟩ := subBoxes_covers x1Lo x1Hi 4 (by decide) (by decide) hα
  have hsrc : memPt (ptAdd iS2 (ivCosSin b)) (rS2 + !₂[Real.cos αx, Real.sin αx]) :=
    memPt_moving memPt_iS2 hb_α (by dsimp only [ivS, x1Lo, x1Hi] at *; omega)
  have hlat : List.Forall₂ memPt (allD2LatCoords.map (fun c => iLat c.1 c.2))
      (allD2LatCoords.map (fun c => rLat c.1 c.2)) := by
    simpa [List.filter_true] using forall₂_d2Lat (fun _ => true)
  have hdst := forall₂_append_pt (forall₂_append_pt forall₂_baseStripNoT1
    (List.Forall₂.cons memPt_iR3 List.Forall₂.nil)) hlat
  intro d hd
  obtain ⟨di, hdi_mem, hdi_pt⟩ := forall₂_mem_right hdst hd
  exact allStrictSep_pair hchk.1.1.2 (List.mem_map.mpr ⟨b, hb_mem, rfl⟩) hdi_mem hsrc hdi_pt

set_option maxRecDepth 16384 in
/-- **Cert 12a (4/5) Euclidean Separation Theorem for moving `y(αy)` on `Plane`:** -/
theorem cert12a_y_sep {αy : ℝ} (hα : memIv (yLo, yHi) αy) :
    ∀ d ∈ ([rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT3, rT4, rS5] ++
      (allD2LatCoords.filter (fun c => c != (-1, 3) && c != (-2, 4))).map (fun c => rLat c.1 c.2)),
      1 < dist (rR3 + !₂[Real.cos αy, Real.sin αy]) d := by
  have hchk := cert12a_check; dsimp only [checkCert12a] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨b, hb_mem, hb_α, hlo, hhi⟩ := subBoxes_covers yLo yHi 4 (by decide) (by decide) hα
  have hsrc : memPt (ptAdd iR3 (ivCosSin b)) (rR3 + !₂[Real.cos αy, Real.sin αy]) :=
    memPt_moving memPt_iR3 hb_α (by dsimp only [ivS, yLo, yHi] at *; omega)
  have hdst := forall₂_append_pt forall₂_baseStrip (forall₂_d2Lat (fun c => c != (-1, 3) && c != (-2, 4)))
  intro d hd
  obtain ⟨di, hdi_mem, hdi_pt⟩ := forall₂_mem_right hdst hd
  exact allStrictSep_pair hchk.1.2 (List.mem_map.mpr ⟨b, hb_mem, rfl⟩) hdi_mem hsrc hdi_pt

set_option maxRecDepth 16384 in
/-- **Cert 12a (5/5) Euclidean Separation Theorem for moving `y_1(αy1)` on `Plane`:** -/
theorem cert12a_y1_sep {αy1 : ℝ} (hα : memIv (y1Lo, y1Hi) αy1) :
    ∀ d ∈ ([rP1, rP2, rP3, rP4, rP5, rP6, rQ1, rQ2, rQ3, rQ4, rQ5, rT1, rT4, rS5] ++ [rS2] ++
      (allD2LatCoords.filter (fun c =>
        c != (-1, 3) && c != (-1, 4) && c != (-2, 4) && c != (-2, 5) && c != (0, 3))).map
        (fun c => rLat c.1 c.2)),
      1 < dist (rR3 + !₂[Real.cos αy1, Real.sin αy1]) d := by
  have hchk := cert12a_check; dsimp only [checkCert12a] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨b, hb_mem, hb_α, hlo, hhi⟩ := subBoxes_covers y1Lo y1Hi 4 (by decide) (by decide) hα
  have hsrc : memPt (ptAdd iR3 (ivCosSin b)) (rR3 + !₂[Real.cos αy1, Real.sin αy1]) :=
    memPt_moving memPt_iR3 hb_α (by dsimp only [ivS, y1Lo, y1Hi] at *; omega)
  have hdst := forall₂_append_pt (forall₂_append_pt forall₂_baseStripNoT3
    (List.Forall₂.cons memPt_iS2 List.Forall₂.nil))
    (forall₂_d2Lat (fun c => c != (-1, 3) && c != (-1, 4) && c != (-2, 4) && c != (-2, 5) && c != (0, 3)))
  intro d hd
  obtain ⟨di, hdi_mem, hdi_pt⟩ := forall₂_mem_right hdst hd
  exact allStrictSep_pair hchk.2 (List.mem_map.mpr ⟨b, hb_mem, rfl⟩) hdi_mem hsrc hdi_pt

set_option maxRecDepth 16384 in
/-- **Cert 12b Complete Euclidean Left-End Separation Theorem on `Plane`:**
Uniformly over ALL `αe0 ∈ [τ_3, π/3]`, `αpm1 ∈ [τ_3 + 2π/3, 2π]`, `αr1 ∈ [τ_3 + 2π/3, π]`,
and all D2 vertices `{w*, x_1(αx), y(αy), y_1(αy1)}`:
- `{w*, x_1, y, y_1}` are strictly `> 1` from `{p_0, q_0, p_{-1}}`;
- `{w*, y_1}` are strictly `> 1` from `r_1`. -/
theorem cert12b_left_end_sep {αx αy αy1 αe0 αpm1 αr1 : ℝ}
    (hαx : memIv (x1Lo, x1Hi) αx) (hαy : memIv (yLo, yHi) αy) (hαy1 : memIv (y1Lo, y1Hi) αy1)
    (hαe0 : memIv (iTau3.1, pi3Hi) αe0)
    (hαpm : memIv (iTau3.1 + 2 * pi3Lo, twoPiHi) αpm1)
    (hαr1 : memIv (iTau3.1 + 2 * pi3Lo, ivPi.2) αr1) :
    let e0 : Plane := !₂[Real.cos αe0, Real.sin αe0]
    let p0 : Plane := rP1 - e0
    let q0 : Plane := p0 + rMulC rOmega e0
    let pm1 : Plane := p0 + !₂[Real.cos αpm1, Real.sin αpm1]
    let r1 : Plane := rQ1 + !₂[Real.cos αr1, Real.sin αr1]
    let x1 : Plane := rS2 + !₂[Real.cos αx, Real.sin αx]
    let y  : Plane := rR3 + !₂[Real.cos αy, Real.sin αy]
    let y1 : Plane := rR3 + !₂[Real.cos αy1, Real.sin αy1]
    (∀ s ∈ [rWstar, x1, y, y1], ∀ d ∈ [p0, q0, pm1], 1 < dist s d) ∧
    (∀ s ∈ [rWstar, y1], 1 < dist s r1) := by
  have hchk := cert12b_check; dsimp only [checkCert12b] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨bx, hbx_m, hbx_α, hbx1, hbx2⟩ := subBoxes_covers x1Lo x1Hi 4 (by decide) (by decide) hαx
  obtain ⟨by_, hby_m, hby_α, hby1, hby2⟩ := subBoxes_covers yLo yHi 4 (by decide) (by decide) hαy
  obtain ⟨by1, hby1_m, hby1_α, hby11, hby12⟩ := subBoxes_covers y1Lo y1Hi 4 (by decide) (by decide) hαy1
  obtain ⟨be0, hbe0_m, hbe0_α, hbe01, hbe02⟩ := subBoxes_covers iTau3.1 pi3Hi 2 (by decide) (by decide) hαe0
  obtain ⟨bpm, hbpm_m, hbpm_α, hbpm1, hbpm2⟩ := subBoxes_covers (iTau3.1 + 2 * pi3Lo) twoPiHi 6 (by decide) (by decide) hαpm
  obtain ⟨br1, hbr1_m, hbr1_α, hbr11, hbr12⟩ := subBoxes_covers (iTau3.1 + 2 * pi3Lo) ivPi.2 2 (by decide) (by decide) hαr1
  have hx1_pt := memPt_moving memPt_iS2 hbx_α (by dsimp only [ivS, x1Lo, x1Hi] at *; omega)
  have hy_pt  := memPt_moving memPt_iR3 hby_α (by dsimp only [ivS, yLo, yHi] at *; omega)
  have hy1_pt := memPt_moving memPt_iR3 hby1_α (by dsimp only [ivS, y1Lo, y1Hi] at *; omega)
  have he0_pt := memPt_ivCosSin hbe0_α (by dsimp only [ivS, iTau3, pi3Hi] at *; omega)
  have hp0_pt := memPt_sub memPt_iP1 he0_pt
  have hq0_pt := memPt_add hp0_pt (memPt_mulC memPt_iOmega he0_pt)
  have hpm_pt := memPt_moving hp0_pt hbpm_α (by dsimp only [ivS, iTau3, pi3Lo, twoPiHi] at *; omega)
  have hr1_pt := memPt_moving memPt_iQ1 hbr1_α (by dsimp only [ivS, iTau3, pi3Lo, ivPi] at *; omega)
  have he0_all := List.all_eq_true.mp hchk.1 be0 hbe0_m
  simp only [Bool.and_eq_true] at he0_all
  have hpm_all := List.all_eq_true.mp he0_all.2 bpm hbpm_m
  have hr1_all := List.all_eq_true.mp hchk.2 br1 hbr1_m
  -- helper membership of each source interval in `allSrc`
  set allSrc := [iWstar] ++ (subBoxes x1Lo x1Hi 4).map (fun b => ptAdd iS2 (ivCosSin b)) ++
    (subBoxes yLo yHi 4).map (fun b => ptAdd iR3 (ivCosSin b)) ++
    (subBoxes y1Lo y1Hi 4).map (fun b => ptAdd iR3 (ivCosSin b))
  have hm_w : iWstar ∈ allSrc := by simp [allSrc]
  have hm_x : ptAdd iS2 (ivCosSin bx) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨bx, hbx_m, rfl⟩))
  have hm_y : ptAdd iR3 (ivCosSin by_) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨by_, hby_m, rfl⟩)
  have hm_y1 : ptAdd iR3 (ivCosSin by1) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inr ⟨by1, hby1_m, rfl⟩
  dsimp only
  constructor
  · intro s hs d hd
    have ⟨si, hsi_m, hsi_pt⟩ : ∃ si ∈ allSrc, memPt si s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨_, hm_w, memPt_iWstar⟩
      · exact ⟨_, hm_x, hx1_pt⟩
      · exact ⟨_, hm_y, hy_pt⟩
      · exact ⟨_, hm_y1, hy1_pt⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact allStrictSep_pair he0_all.1 hsi_m (by simp) hsi_pt hp0_pt
    · exact allStrictSep_pair he0_all.1 hsi_m (by simp) hsi_pt hq0_pt
    · exact allStrictSep_pair hpm_all hsi_m (by simp) hsi_pt hpm_pt
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact allStrictSep_pair hr1_all (by simp) (by simp) memPt_iWstar hr1_pt
    · exact allStrictSep_pair hr1_all
        (by simp only [List.mem_append, List.mem_map]; exact Or.inr ⟨by1, hby1_m, rfl⟩)
        (by simp) hy1_pt hr1_pt

set_option maxRecDepth 16384 in
/-- **Cert 12c Complete Euclidean Right-End Separation Theorem on `Plane`:**
Uniformly over ALL `τ_6 ∈ [0, π/3 - τ_3]`, `φ = τ_6 + τ_7 ∈ [0, π/3 - τ_3]`, `αs5 ∈ [τ_3, π/3]`,
and all D2 vertices `{w*, x_1(αx), y(αy), y_1(αy1)}`:
every `{w*, x_1, y, y_1}` is strictly `> 1` from every `{p_7, q_6, p_8, q_7, s_5}`! -/
theorem cert12c_right_end_sep {αx αy αy1 τ6 φ αs5 : ℝ}
    (hαx : memIv (x1Lo, x1Hi) αx) (hαy : memIv (yLo, yHi) αy) (hαy1 : memIv (y1Lo, y1Hi) αy1)
    (hτ6 : memIv (0, remHi) τ6) (hφ : memIv (0, remHi) φ) (hαs5 : memIv (iTau3.1, pi3Hi) αs5) :
    let e6 : Plane := !₂[Real.cos (-τ6), Real.sin (-τ6)]
    let e7 : Plane := !₂[Real.cos (-φ), Real.sin (-φ)]
    let p7 : Plane := rP6 + e6
    let q6 : Plane := rP6 + rMulC rOmega e6
    let p8 : Plane := p7 + e7
    let q7 : Plane := p7 + rMulC rOmega e7
    let s5v : Plane := rQ5 + !₂[Real.cos αs5, Real.sin αs5]
    let x1 : Plane := rS2 + !₂[Real.cos αx, Real.sin αx]
    let y  : Plane := rR3 + !₂[Real.cos αy, Real.sin αy]
    let y1 : Plane := rR3 + !₂[Real.cos αy1, Real.sin αy1]
    ∀ s ∈ [rWstar, x1, y, y1], ∀ d ∈ [p7, q6, p8, q7, s5v], 1 < dist s d := by
  have hchk := cert12c_check; dsimp only [checkCert12c] at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨bx, hbx_m, hbx_α, hbx1, hbx2⟩ := subBoxes_covers x1Lo x1Hi 4 (by decide) (by decide) hαx
  obtain ⟨by_, hby_m, hby_α, hby1, hby2⟩ := subBoxes_covers yLo yHi 4 (by decide) (by decide) hαy
  obtain ⟨by1, hby1_m, hby1_α, hby11, hby12⟩ := subBoxes_covers y1Lo y1Hi 4 (by decide) (by decide) hαy1
  obtain ⟨bt6, hbt6_m, hbt6_α, hbt61, hbt62⟩ := subBoxes_covers 0 remHi 2 (by decide) (by decide) hτ6
  obtain ⟨bph, hbph_m, hbph_α, hbph1, hbph2⟩ := subBoxes_covers 0 remHi 2 (by decide) (by decide) hφ
  obtain ⟨bs5, hbs5_m, hbs5_α, hbs51, hbs52⟩ := subBoxes_covers iTau3.1 pi3Hi 2 (by decide) (by decide) hαs5
  have hx1_pt := memPt_moving memPt_iS2 hbx_α (by dsimp only [ivS, x1Lo, x1Hi] at *; omega)
  have hy_pt  := memPt_moving memPt_iR3 hby_α (by dsimp only [ivS, yLo, yHi] at *; omega)
  have hy1_pt := memPt_moving memPt_iR3 hby1_α (by dsimp only [ivS, y1Lo, y1Hi] at *; omega)
  have he6_pt := memPt_ivCosSin (memIv_neg hbt6_α) (by dsimp only [ivNeg, ivS, remHi, pi3Hi, iTau3] at *; omega)
  have he7_pt := memPt_ivCosSin (memIv_neg hbph_α) (by dsimp only [ivNeg, ivS, remHi, pi3Hi, iTau3] at *; omega)
  have hp7_pt := memPt_add memPt_iP6 he6_pt
  have hq6_pt := memPt_add memPt_iP6 (memPt_mulC memPt_iOmega he6_pt)
  have hp8_pt := memPt_add hp7_pt he7_pt
  have hq7_pt := memPt_add hp7_pt (memPt_mulC memPt_iOmega he7_pt)
  have hs5_pt := memPt_moving memPt_iQ5 hbs5_α (by dsimp only [ivS, iTau3, pi3Hi] at *; omega)
  have ht6_all := List.all_eq_true.mp hchk.1 bt6 hbt6_m
  simp only [Bool.and_eq_true] at ht6_all
  have hph_all := List.all_eq_true.mp ht6_all.2 bph hbph_m
  have hs5_all := List.all_eq_true.mp hchk.2 bs5 hbs5_m
  set allSrc := [iWstar] ++ (subBoxes x1Lo x1Hi 4).map (fun b => ptAdd iS2 (ivCosSin b)) ++
    (subBoxes yLo yHi 4).map (fun b => ptAdd iR3 (ivCosSin b)) ++
    (subBoxes y1Lo y1Hi 4).map (fun b => ptAdd iR3 (ivCosSin b))
  have hm_w : iWstar ∈ allSrc := by simp [allSrc]
  have hm_x : ptAdd iS2 (ivCosSin bx) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨bx, hbx_m, rfl⟩))
  have hm_y : ptAdd iR3 (ivCosSin by_) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨by_, hby_m, rfl⟩)
  have hm_y1 : ptAdd iR3 (ivCosSin by1) ∈ allSrc := by
    simp only [allSrc, List.mem_append, List.mem_map]; exact Or.inr ⟨by1, hby1_m, rfl⟩
  dsimp only
  intro s hs d hd
  have ⟨si, hsi_m, hsi_pt⟩ : ∃ si ∈ allSrc, memPt si s := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨_, hm_w, memPt_iWstar⟩
    · exact ⟨_, hm_x, hx1_pt⟩
    · exact ⟨_, hm_y, hy_pt⟩
    · exact ⟨_, hm_y1, hy1_pt⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact allStrictSep_pair ht6_all.1 hsi_m (by simp) hsi_pt hp7_pt
  · exact allStrictSep_pair ht6_all.1 hsi_m (by simp) hsi_pt hq6_pt
  · exact allStrictSep_pair hph_all hsi_m (by simp) hsi_pt hp8_pt
  · exact allStrictSep_pair hph_all hsi_m (by simp) hsi_pt hq7_pt
  · exact allStrictSep_pair hs5_all hsi_m (by simp) hsi_pt hs5_pt

end Erdos1066.Lower5_19.Intervals
