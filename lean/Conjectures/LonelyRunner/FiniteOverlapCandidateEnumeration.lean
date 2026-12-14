import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Find
import Mathlib.Tactic.Convert
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.ByContra
import Conjectures.LonelyRunner.ShortestCongruenceSquareAndPhaseSeparation
import Conjectures.LonelyRunner.CoreForbiddenOverlap.Numeric

/- Finite overlap candidates. Problem and outline by lXiaoSel1.
   Background survey arXiv 2409.20160v3. We use woainiaki13's shortest
   relation theorem and epsilonmeow's natural summation, sorting and
   normalization in CoreOverlap. -/
namespace Count20
open Finset
open scoped Classical
noncomputable section

def f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
def J : ℕ → ℕ → ℚ := fun x y =>
  let a := min x y / Nat.gcd x y
  let b := max x y / Nat.gcd x y
  ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
abbrev hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
  ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
    (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
def rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
  (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
def prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
  0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
def normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
def gc : ℕ → ℕ → ℚ := fun x y =>
  let d := Nat.gcd x y
  J x y * (↑((d+9)/10) : ℚ) / d
def U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
def top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
  max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
def D := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy : ℕ × ℕ =>
  xy.1 * xy.2 ≤ 156 ∧ xy.1 ≠ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ J xy.1 xy.2 < 21/2500)
def bases := (((D ×ˢ D).filter (fun z => z.1 ≠ z.2)).image (fun z =>
  normSet {z.1.2*z.2.2, z.1.1*z.2.2, z.2.1*z.1.2}))
def mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
  max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
def L : ℕ → ℕ → ℚ := fun c h =>
  (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
def U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
  let u := U₀ a b c
  let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
  if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
def cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
  prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
def budget : ℕ → ℚ := fun c =>
  7/500 + (((Finset.Icc 2 (Nat.sqrt c)).image (L c)).max).unbotD 0
def gen : ℕ → ℕ → ℕ → Prop := fun a b c =>
  (3 ≤ mx a b c ∧ ({a,b,c} : Finset ℕ) ∈ bases) ∨
  (mx a b c ≤ 2 ∧ 4 ≤ c ∧ c < 400 ∧
    2*min (J a c) (J b c) < budget c ∧ top a b c < budget c ∧
    top a b c < 7/500 + U₀ a b c)

end

def seeds : List (ℕ × ℕ) :=
  [(1,12), (1,13), (1,14), (1,15), (1,16), (1,17), (1,18), (1,19),
   (1,36), (1,37), (1,38), (1,39), (2,13), (2,15), (2,17), (2,19),
   (2,37), (3,13), (3,14), (3,16), (3,17), (3,37), (4,13), (4,15),
   (4,17), (5,12), (5,13), (5,14), (5,16), (5,17), (6,13), (7,12),
   (7,13), (12,1), (12,5), (12,7), (13,1), (13,2), (13,3), (13,4),
   (13,5), (13,6), (13,7), (14,1), (14,3), (14,5), (15,1), (15,2),
   (15,4), (16,1), (16,3), (16,5), (17,1), (17,2), (17,3), (17,4),
   (17,5), (18,1), (19,1), (19,2), (36,1), (37,1), (37,2), (37,3),
   (38,1), (39,1)]

def winners : List (ℕ × ℕ × ℕ) :=
  [(1,12,39), (1,15,36), (1,15,39), (1,18,39), (2,15,36), (4,15,48), (5,12,90)]

def big : Finset (ℕ × ℕ × ℕ) := winners.toFinset

def bump (n : ℕ) := n % 20 * (20 - n % 20)

def pay (x y : ℕ) : ℕ :=
  let d := Nat.gcd x y
  let a := min x y / d
  let b := max x y / d
  d*d*(4*a*b + bump (a+b) - bump (b-a))

def W (a b c : ℕ) : ℕ :=
  let p := pay a b * c
  let q := pay a c * b
  let r := pay b c * a
  5 * max (p+q) (max (p+r) (q+r))

def S (a b c : ℕ) : ℕ := 28*a*b*c

def K (c h : ℕ) : ℕ := (h+4)/5 * ((c+10*h-1)/(10*h))

def K₂ (c : ℕ) : ℕ := (c+19)/20

def K₃ (c : ℕ) : ℕ := if c ≤ 30 then 1 else if c ≤ 60 then 2 else 4

def face (a b c h : ℕ) : Bool :=
  (List.range (2*h+1)).any fun i =>
    ((h*(c+a-b)+i*b) % c == 0) || ((h*(c+b-a)+i*a) % c == 0)

def seek (a b c : ℕ) : ℕ :=
  ((List.range' 2 18).find? (face a b c)).getD 0

def line (a b c : ℕ) : Bool :=
  if c ≤ 90 ∧ S a b c + 200*a*b*K₃ c ≤ W a b c then face a b c 2
  else decide (W a b c < S a b c + 200*a*b*K c (seek a b c))

def byEdge (x y z w s : ℕ) : Bool :=
  let d := Nat.gcd x y
  decide (w*d < s*d + 5*pay x y*z*((d+9)/10))

def fixed (a b c : ℕ) : Bool :=
  let w := W a b c
  let s := S a b c
  byEdge a b c w s && byEdge a c b w s && byEdge b c a w s &&
    (if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then decide (w < s+200*a*b) else true)

def gate (c x : ℕ) : Bool :=
  decide (0 < x) && decide (Nat.gcd x c ≤ 2) &&
    decide (10*pay x c < 28*x*c + 200*x*K₂ c)

def ok (a b c : ℕ) : Bool :=
  decide (0 < a) && decide (a < b) && decide (b < c) &&
  decide (4 ≤ c) && decide (c < 400) && decide (a+b ≠ c) &&
  decide (mx a b c ≤ 2) && decide (Nat.gcd (Nat.gcd a b) c = 1) &&
  decide (W a b c < S a b c + 200*a*b*K₂ c) && fixed a b c && line a b c

def move (c x y : ℕ) : ℕ :=
  if x < y then if ok x y c then 1 else 0
  else if y < x then if gate c y then 0 else if ok y x c then 1 else 0
  else 0

def row (c : ℕ) : ℕ :=
  CoreOverlap.sumTo c fun x =>
    if gate c x then CoreOverlap.sumTo c (move c x) else 0

def rows (p n : ℕ) : ℕ :=
  CoreOverlap.sumTo n fun i => row (p+i)

def layer (c : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (((range c) ×ˢ (range c)).filter fun z => ok z.1 z.2 c).image fun z => (z.1,z.2,c)

def low (p n : ℕ) : Finset (ℕ × ℕ × ℕ) := (Ico p (p+n)).biUnion layer

def build (p q : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let t := CoreOverlap.sortedThree (p.2*q.2) (p.1*q.2) (q.1*p.2)
  CoreOverlap.primitive t.1 t.2.1 t.2.2

def largePass (a b c : ℕ) : Bool :=
  decide (0 < a) && decide (a < b) && decide (b < c) &&
  decide (Nat.gcd (Nat.gcd a b) c = 1) && decide (a+b ≠ c) &&
  decide (3 ≤ mx a b c) && fixed a b c

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem pay_f (n : ℕ) : f n = (bump n : ℤ) := by
  unfold f bump
  by_cases h : n % 20 = 0
  · simp [h]
  · rw [Nat.mod_eq_of_lt (show 20 - n % 20 < 20 by omega)]
    simp

private theorem pay_bound (n : ℕ) : bump n ≤ 100 := by
  unfold bump
  have h := Nat.mod_lt n (by decide : 0 < 20)
  generalize n % 20 = r at *
  interval_cases r <;> decide

private theorem pay_small :
    (List.range' 1 24).all (fun a => (List.range' 1 24).all fun b =>
      decide (bump (b-a) ≤ 4*a*b + bump (a+b))) = true := by
  decide +kernel

private theorem pay_sub {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    bump (b-a) ≤ 4*a*b + bump (a+b) := by
  by_cases h : 25 ≤ a*b
  · rw [mul_assoc]
    have := pay_bound (b-a)
    omega
  · have h₁ := Nat.le_mul_of_pos_right a hb
    have h₂ := Nat.le_mul_of_pos_left b ha
    have t := List.all_eq_true.mp pay_small a (List.mem_range'_1.mpr (by omega))
    exact of_decide_eq_true (List.all_eq_true.mp t b (List.mem_range'_1.mpr (by omega)))

theorem pay_eq {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (pay x y : ℚ) = 400 * x * y * J x y := by
  let d := Nat.gcd x y
  let a := min x y / d
  let b := max x y / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left y hx
  have dx : d ∣ x := Nat.gcd_dvd_left x y
  have dy : d ∣ y := Nat.gcd_dvd_right x y
  have da : d ∣ min x y := by
    rcases le_total x y with h | h
    · rwa [min_eq_left h]
    · rwa [min_eq_right h]
  have db : d ∣ max x y := by
    rcases le_total x y with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd (lt_min hx hy) da) hd
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd (hx.trans_le (le_max_left x y)) db) hd
  have hxy : (x : ℚ)*y = (d*a : ℚ)*(d*b) := by
    have h : x*y = (d*a)*(d*b) := by
      rw [show d*a = min x y from Nat.mul_div_cancel' da,
          show d*b = max x y from Nat.mul_div_cancel' db, min_mul_max]
    exact_mod_cast h
  change ((d*d*(4*a*b + bump (a+b) - bump (b-a)) : ℕ) : ℚ) =
    400 * x * y * (((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400*a*b))
  rw [pay_f, pay_f, Nat.cast_mul, Nat.cast_sub (pay_sub ha hb)]
  push_cast
  rw [mul_assoc (400 : ℚ) _ _, hxy, ← mul_div_assoc]
  apply (eq_div_iff (by positivity)).2
  ring

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem ratio_lt {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    J x y < 21/2500 ↔ 25*pay x y < 84*x*y := by
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast
  rw [pay_eq hx hy, ← mul_lt_mul_iff_right₀ (show (0 : ℚ) < 25*(400*x*y) by positivity)]
  ring_nf

private def ratio_ok (x y : ℕ) : Bool :=
  decide (((1 ≤ x ∧ x ≤ 156) ∧ (1 ≤ y ∧ y ≤ 156)) ∧
    x*y ≤ 156 ∧ x ≠ y ∧ Nat.Coprime x y ∧ 25*pay x y < 84*x*y)

private theorem ratio_test (x y : ℕ) : (x,y) ∈ D ↔ ratio_ok x y = true := by
  simp only [D, mem_filter, mem_product, mem_Icc, ratio_ok, decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  rw [ratio_lt h.1.1 h.2.1]

private theorem ratio_complete :
    (List.range' 1 156).all (fun x =>
      (List.range' 1 (156/x)).all fun y =>
        !ratio_ok x y || seeds.contains (x,y)) = true := by
  decide +kernel

private theorem ratio_sound :
    seeds.all (fun p => ratio_ok p.1 p.2) = true := by
  decide +kernel

theorem ratio_mem (p : ℕ × ℕ) : p ∈ D ↔ p ∈ seeds := by
  rcases p with ⟨x,y⟩
  rw [ratio_test]
  constructor
  · intro h
    have hh := h
    simp only [ratio_ok, decide_eq_true_eq] at hh
    have hy : y ≤ 156/x := (Nat.le_div_iff_mul_le hh.1.1.1).2
      ((Nat.mul_comm y x).trans_le hh.2.1)
    have h₁ := List.all_eq_true.mp ratio_complete x (List.mem_range'_1.mpr (by omega))
    have h₂ := List.all_eq_true.mp h₁ y (List.mem_range'_1.mpr (by omega))
    exact List.contains_iff_mem.mp (by simpa [h] using h₂)
  · exact List.all_eq_true.mp ratio_sound (x,y)

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem face_shift {a b c : ℕ} (hb : b < c) (h i : ℕ) :
    (h*(c+a-b)+i*b) % c = 0 ↔ (c : ℤ) ∣ (h : ℤ)*a + ((i : ℤ)-h)*b := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast,
    Int.natCast_add, Int.natCast_mul, Int.natCast_mul,
    Int.natCast_sub (show b ≤ c+a by omega), Int.natCast_add]
  rw [show (h : ℤ)*(c+a-b) + i*b = (c : ℤ)*h + ((h : ℤ)*a + ((i : ℤ)-h)*b) by ring]
  exact dvd_add_right (dvd_mul_right _ _)

theorem face_iff {a b c : ℕ} (ha : a < c) (hb : b < c) (h : ℕ) :
    face a b c h = true ↔ hit a b c h := by
  simp only [face, List.any_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    face_shift hb, face_shift ha, hit, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact ⟨(i : ℤ)-h, by omega, hi'⟩
  · rintro ⟨j, ⟨hj₁, hj₂⟩, hj⟩
    refine ⟨(j+h).toNat, by omega, ?_⟩
    rwa [show ((j+h).toNat : ℤ) - h = j by omega]

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem radius_spec {a b c : ℕ} (hp : prim a b c) (hn : a+b ≠ c) :
    2 ≤ rad a b c ∧ rad a b c * rad a b c ≤ c ∧ face a b c (rad a b c) = true := by
  have h := Conjectures.LonelyRunner.ShortestCongruenceSquareAndPhaseSeparation a b c hp hn
  exact ⟨h.1, h.2.1, (face_iff (hp.2.1.trans hp.2.2.1) hp.2.2.1 _).2 h.2.2.1⟩

theorem radius_find {a b c : ℕ} (hp : prim a b c) (hn : a+b ≠ c) (hc : c < 400) :
    seek a b c = rad a b c ∧ (face a b c 2 = true ↔ rad a b c = 2) := by
  obtain ⟨hr, hs, hf⟩ := radius_spec hp hn
  have hcut : rad a b c < 20 := by
    by_contra! h
    have := Nat.mul_le_mul h h
    omega
  have hmin (i : ℕ) (hi : 2 ≤ i) (hfi : face a b c i = true) : rad a b c ≤ i := by
    obtain h | h := le_total (rad a b c) i
    · exact h
    have hm : i ∈ (Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hi, h.trans (Nat.le_sqrt.mpr hs)⟩,
        (face_iff (hp.2.1.trans hp.2.2.1) hp.2.2.1 i).1 hfi⟩
    have hx := Finset.min_le hm
    exact (WithTop.untopD_le_iff (ne_of_lt (lt_of_le_of_lt hx (WithTop.coe_lt_top i)))).mpr hx
  constructor
  · have hfind : (List.range' 2 18).find? (face a b c) = some (rad a b c) := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨hf, rad a b c - 2, ?_, ?_, ?_⟩
      · rw [List.length_range']
        omega
      · rw [List.getElem_range', one_mul]
        omega
      · intro j hj
        rw [List.getElem_range', one_mul]
        cases hj' : face a b c (2+j) with
        | false => rfl
        | true =>
          have := hmin (2+j) (by omega) hj'
          omega
    rw [seek, hfind]
    rfl
  · exact ⟨fun h => le_antisymm (hmin 2 le_rfl h) hr, fun h => h ▸ hf⟩

private theorem radius_bound {c h : ℕ} (hc : c ≤ 90) (hh : 3 ≤ h) (hs : h*h ≤ c) :
    K c h ≤ K₃ c := by
  have hu : h < 10 := by
    by_contra! hl
    have := Nat.mul_le_mul hl hl
    omega
  interval_cases h <;> norm_num [K, K₃] <;> split_ifs <;> omega

theorem radius_line {a b c : ℕ} (hp : prim a b c) (hn : a+b ≠ c) (hc : c < 400)
    (hw : W a b c < S a b c + 200*a*b*K₂ c) :
    line a b c = true ↔ W a b c < S a b c + 200*a*b*K c (rad a b c) := by
  obtain ⟨hseek, hface⟩ := radius_find hp hn hc
  unfold line
  split
  next h =>
    rw [hface]
    constructor
    · intro hr
      have hk : K c 2 = K₂ c := by norm_num [K, K₂]
      rwa [hr, hk]
    · intro hw'
      obtain ⟨hr, hs, _⟩ := radius_spec hp hn
      by_contra hne
      have hk := radius_bound h.1 (show 3 ≤ rad a b c by omega) hs
      exact hw'.not_ge ((Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hk)).trans h.2)
  next => rw [hseek, decide_eq_true_eq]

end Count20

namespace Count20
open Finset
open scoped Classical

theorem gcs_W {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (W a b c : ℚ) = 2000 * a * b * c * top a b c := by
  have h₅ : (0 : ℚ) ≤ 5 := by norm_num
  have hm : (0 : ℚ) ≤ 2000*a*b*c := by positivity
  simp only [W, top, Nat.cast_mul, Nat.cast_add, Nat.cast_max, Nat.cast_ofNat,
    pay_eq ha hb, pay_eq ha hc, pay_eq hb hc, mul_max_of_nonneg _ _ h₅,
    mul_max_of_nonneg _ _ hm]
  congr 1
  · ring
  · congr 1 <;> ring

private theorem gcs_cmp {a b c d n : ℕ} {x : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (he : (n : ℚ) = 2000*a*b*c*x*d) :
    W a b c*d < S a b c*d + n ↔ top a b c < 7/500 + x := by
  have hm : (0 : ℚ) < 2000*a*b*c := by positivity
  have hs : ((S a b c*d + n : ℕ) : ℚ) = 2000*a*b*c*(7/500 + x)*d := by
    simp only [S, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, he]
    ring
  rw [← Nat.cast_lt (α := ℚ), hs, Nat.cast_mul, gcs_W ha hb hc,
    mul_lt_mul_iff_left₀ (Nat.cast_pos.mpr hd), mul_lt_mul_iff_right₀ hm]

theorem gcs_bound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    W a b c < S a b c + 200*a*b*k ↔
      top a b c < 7/500 + (k : ℚ)/(10*c) := by
  have he : ((200*a*b*k : ℕ) : ℚ) = 2000*a*b*c*((k : ℚ)/(10*c))*(1 : ℕ) := by
    simp only [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, mul_one]
    field_simp
    ring
  simpa only [mul_one] using gcs_cmp ha hb hc Nat.zero_lt_one he

private theorem gcs_edge {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (he : (x : ℚ)*y*z = (a : ℚ)*b*c) :
    byEdge x y z (W a b c) (S a b c) = true ↔ top a b c < 7/500 + gc x y := by
  have hd := Nat.gcd_pos_of_pos_left y hx
  have hd' : (0 : ℚ) < Nat.gcd x y := Nat.cast_pos.mpr hd
  simp only [byEdge, decide_eq_true_eq]
  apply gcs_cmp ha hb hc hd
  simp only [Nat.cast_mul, Nat.cast_ofNat, gc, pay_eq hx hy]
  rw [mul_assoc _ (_ / _) _, div_mul_cancel₀ _ hd'.ne']
  linear_combination (2000 * J x y * (↑((Nat.gcd x y + 9)/10) : ℚ)) * he

theorem gcs_fixed {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    fixed a b c = true ↔ top a b c < 7/500 +
      (if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min (U₀ a b c) (1/(10*(c : ℚ))) else U₀ a b c) := by
  have h₀ : (byEdge a b c (W a b c) (S a b c) && byEdge a c b (W a b c) (S a b c) &&
      byEdge b c a (W a b c) (S a b c)) = true ↔ top a b c < 7/500 + U₀ a b c := by
    simp only [Bool.and_eq_true, gcs_edge ha hb hc ha hb (z := c) rfl,
      gcs_edge ha hb hc ha hc (z := b) (by ring), gcs_edge ha hb hc hb hc (z := a) (by ring),
      and_assoc, U₀, add_min, lt_min_iff]
  have h₁ := gcs_bound ha hb hc 1
  simp only [mul_one, Nat.cast_one] at h₁
  unfold fixed
  dsimp only
  rw [Bool.and_eq_true, h₀]
  by_cases h : a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b
  · simp only [ite_eq_left h, decide_eq_true_eq, h₁, add_min, lt_min_iff]
  · simp only [ite_eq_right h, and_true]

end Count20

namespace Count20
open Finset
open scoped Classical

theorem caps_low {a b c : ℕ} (hp : prim a b c) (hn : a+b ≠ c) (hm : mx a b c ≤ 2) :
    (fixed a b c = true ∧ W a b c < S a b c + 200*a*b*K c (rad a b c)) ↔
      (cand a b c ∧ top a b c < 7/500 + U₀ a b c) := by
  have hb := hp.1.trans hp.2.1
  have hc := hb.trans hp.2.2.1
  have hu : (if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min (U₀ a b c) (1/(10*(c : ℚ)))
      else U₀ a b c) ≤ U₀ a b c := by
    split
    · exact min_le_left _ _
    · exact le_rfl
  rw [gcs_fixed hp.1 hb hc, gcs_bound hp.1 hb hc]
  simp only [cand, sub_lt_iff_lt_add, U, ite_eq_left (And.intro hn hm), add_min, lt_min_iff]
  constructor
  · exact fun h => ⟨⟨hp, hn, h⟩, h.1.trans_le (add_le_add_right hu _)⟩
  · exact fun h => h.1.2.2

theorem caps_high (a b c : ℕ) :
    largePass a b c = true ↔ 3 ≤ mx a b c ∧ cand a b c := by
  have hf (hp : prim a b c) (hm : 3 ≤ mx a b c) :
      fixed a b c = true ↔ top a b c - U a b c < 7/500 := by
    have hb := hp.1.trans hp.2.1
    have h : ¬ (a+b ≠ c ∧ mx a b c ≤ 2) := fun h => Nat.not_le_of_gt hm h.2
    rw [gcs_fixed hp.1 hb (hb.trans hp.2.2.1), sub_lt_iff_lt_add]
    simp only [U, ite_eq_right h]
  simp only [largePass, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨ha, hab, hbc, hg, hn, hm, h⟩
    have hp : prim a b c := ⟨ha, hab, hbc, hg⟩
    exact ⟨hm, hp, hn, (hf hp hm).mp h⟩
  · rintro ⟨hm, hp, hn, h⟩
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, hn, hm, (hf hp hm).mpr h⟩

end Count20

namespace Count20
open Finset
open scoped Classical

set_option maxHeartbeats 800000 in
private theorem budget_K {c h : ℕ} (hc : c < 400) (hh : h ∈ Icc 2 (Nat.sqrt c)) :
    K c h ≤ K₂ c := by
  obtain ⟨hl, hr⟩ := mem_Icc.mp hh
  have hsq := Nat.le_sqrt.mp hr
  have hu := hr.trans_lt (Nat.sqrt_lt.mpr (show c < 20 * 20 from hc))
  clear hr hc
  interval_cases h <;> norm_num [K, K₂] at hsq ⊢ <;> omega

theorem budget_eq {c : ℕ} (hc : 4 ≤ c) (hc' : c < 400) :
    budget c = 7/500 + (K₂ c : ℚ)/(10*c) := by
  have hmax : ((Icc 2 (Nat.sqrt c)).image (L c)).max =
      ↑((K₂ c : ℚ)/(10*c)) := by
    apply le_antisymm
    · apply Finset.max_le
      intro r hr
      obtain ⟨h, hh, rfl⟩ := mem_image.mp hr
      apply WithBot.coe_le_coe.mpr
      change (K c h : ℚ)/(10*c) ≤ _
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (budget_K hc' hh)) (by positivity)
    · apply Finset.le_max
      refine mem_image.mpr ⟨2, mem_Icc.mpr ⟨le_rfl, Nat.le_sqrt.mpr hc⟩, ?_⟩
      have hk : K c 2 = K₂ c := by norm_num [K, K₂]
      change (K c 2 : ℚ)/(10*c) = _
      rw [hk]
  unfold budget
  rw [hmax, WithBot.unbotD_coe]

end Count20

namespace Count20
open Finset
open scoped Classical

theorem gate_top {a b c : ℕ} (hp : prim a b c) (h4 : 4 ≤ c) (hc : c < 400) :
    W a b c < S a b c + 200*a*b*K₂ c ↔
      (2*min (J a c) (J b c) < budget c ∧ top a b c < budget c) := by
  have hb := hp.1.trans hp.2.1
  rw [gcs_bound hp.1 hb (hb.trans hp.2.2.1), ← budget_eq h4 hc]
  refine ⟨fun h => ⟨lt_of_le_of_lt ?_ h, h⟩, And.right⟩
  rw [two_mul]
  exact (add_le_add (min_le_left _ _) (min_le_right _ _)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

private theorem gate_edge {x c : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hg : Nat.gcd x c ≤ 2) (ht : 2 * J x c < 7/500 + (K₂ c : ℚ)/(10*c)) :
    gate c x = true := by
  simp only [gate, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hx, hg⟩, (Nat.cast_lt (α := ℚ)).mp ?_⟩
  push_cast
  calc
    10 * (pay x c : ℚ) = 2000 * x * c * (2 * J x c) := by rw [pay_eq hx hc]; ring
    _ < 2000 * x * c * (7/500 + (K₂ c : ℚ)/(10*c)) :=
      mul_lt_mul_of_pos_left ht (by positivity)
    _ = 28 * x * c + 200 * x * (K₂ c : ℚ) := by field_simp; ring

theorem gate_one {a b c : ℕ} (hp : prim a b c) (h4 : 4 ≤ c) (hc : c < 400)
    (hm : mx a b c ≤ 2) (ht : 2*min (J a c) (J b c) < budget c) :
    gate c a = true ∨ gate c b = true := by
  have hb := hp.1.trans hp.2.1
  have hc0 := hb.trans hp.2.2.1
  obtain ⟨ha', hb'⟩ := max_le_iff.mp (max_le_iff.mp hm).2
  rw [budget_eq h4 hc] at ht
  rcases min_choice (J a c) (J b c) with h | h
  · rw [h] at ht
    exact Or.inl (gate_edge hp.1 hc0 ha' ht)
  · rw [h] at ht
    exact Or.inr (gate_edge hb hc0 hb' ht)

end Count20

namespace Count20
open Finset
open scoped Classical

theorem valid_iff (a b c : ℕ) :
    ok a b c = true ↔ mx a b c ≤ 2 ∧ gen a b c ∧ cand a b c := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  constructor
  · rintro ⟨ha, hab, hbc, h4, hc, hn, hm, hd, hw, hf, hl⟩
    have hp : prim a b c := ⟨ha, hab, hbc, hd⟩
    obtain ⟨ht, ht'⟩ := (gate_top hp h4 hc).mp hw
    obtain ⟨hs, hu⟩ := (caps_low hp hn hm).mp ⟨hf, (radius_line hp hn hc hw).mp hl⟩
    exact ⟨hm, Or.inr ⟨hm, h4, hc, ht, ht', hu⟩, hs⟩
  · rintro ⟨hm, (⟨h3, _⟩ | ⟨_, h4, hc, ht, ht', hu⟩), hs⟩
    · exact (Nat.not_succ_le_self 2 (h3.trans hm)).elim
    have hp := hs.1
    have hn := hs.2.1
    have hw := (gate_top hp h4 hc).mpr ⟨ht, ht'⟩
    obtain ⟨hf, hl⟩ := (caps_low hp hn hm).mpr ⟨hs, hu⟩
    exact ⟨hp.1, hp.2.1, hp.2.2.1, h4, hc, hn, hm, hp.2.2.2, hw, hf,
      (radius_line hp hn hc hw).mpr hl⟩

theorem valid_gate {a b c : ℕ} (h : ok a b c = true) :
    gate c a = true ∨ gate c b = true := by
  obtain ⟨hm, (⟨h3, _⟩ | ⟨_, h4, hc, ht, _⟩), hs⟩ := (valid_iff a b c).mp h
  · exact (Nat.not_succ_le_self 2 (h3.trans hm)).elim
  exact gate_one hs.1 h4 hc hm ht

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem orient_no {a b c : ℕ} (hab : b ≤ a) : ¬ ok a b c = true := by
  intro h
  exact (not_lt_of_ge hab) ((valid_iff a b c).mp h).2.2.1.2.1

private theorem orient_lt (c a b : ℕ) (hab : a < b) :
    (if gate c a then move c a b else 0) + (if gate c b then move c b a else 0) =
      (if ok a b c then 1 else 0) + (if ok b a c then 1 else 0) := by
  simp only [move, ite_eq_left hab, ite_eq_right (not_lt_of_ge hab.le),
    ite_eq_right (orient_no (c := c) hab.le), Nat.add_zero]
  by_cases ha : gate c a = true
  · simp only [ite_eq_left ha, ite_self, Nat.add_zero]
  by_cases hb : gate c b = true
  · simp only [ite_eq_right ha, ite_eq_left hb, Nat.zero_add]
  have hn : ¬ ok a b c = true := fun h => hb ((valid_gate h).resolve_left ha)
  simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_right hn, Nat.add_zero]

theorem orient_swap (c a b : ℕ) :
    (if gate c a then move c a b else 0) + (if gate c b then move c b a else 0) =
      (if ok a b c then 1 else 0) + (if ok b a c then 1 else 0) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact orient_lt c a b hab
  · simp only [move, ite_eq_right (lt_irrefl a),
      ite_eq_right (orient_no (c := c) (le_refl a)), ite_self]
  · rw [Nat.add_comm, Nat.add_comm (if ok a b c then 1 else 0)]
    exact orient_lt c b a hba

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem counts_range (n : ℕ) (g : ℕ → ℕ) :
    CoreOverlap.sumTo n g = ∑ i ∈ range n, g i := by
  induction n with
  | zero =>
    rw [range_zero, sum_empty]
    rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    rfl

private theorem counts_double (s : Finset ℕ) (g : ℕ → ℕ → ℕ) :
    2 * (∑ a ∈ s, ∑ b ∈ s, g a b) =
      ∑ a ∈ s, ∑ b ∈ s, (g a b + g b a) := by
  simp only [two_mul, sum_add_distrib]
  exact congrArg (_ + ·) sum_comm

theorem counts_layer (c : ℕ) : (layer c).card = row c := by
  have hi : Function.Injective (fun z : ℕ × ℕ => (z.1,z.2,c)) := by
    intro x y h
    exact congrArg (fun t : ℕ × ℕ × ℕ => (t.1,t.2.1)) h
  rw [layer, card_image_of_injective _ hi, card_filter, sum_product]
  symm
  calc
    row c = ∑ a ∈ range c, ∑ b ∈ range c, if gate c a then move c a b else 0 := by
      simp only [row, counts_range, sum_ite_irrel, sum_const_zero]
    _ = _ := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
      rw [counts_double, counts_double]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => orient_swap c a b

theorem counts_add (p m n : ℕ) : rows p (m+n) = rows p m + rows (p+m) n := by
  simp only [rows, counts_range, sum_range_add, Nat.add_assoc]

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem table_last {t : ℕ × ℕ × ℕ} {c : ℕ} (ht : t ∈ layer c) :
    t.2.2 = c := by
  obtain ⟨z, _, rfl⟩ := mem_image.mp ht
  rfl

theorem table_card (p n : ℕ) : (low p n).card = rows p n := by
  have hd : (↑(Ico p (p+n)) : Set ℕ).PairwiseDisjoint layer := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun _ hi hj => hij ((table_last hi).symm.trans (table_last hj))
  rw [low, card_biUnion hd]
  simp only [counts_layer]
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  clear hd
  induction n with
  | zero =>
    rw [range_zero, sum_empty]
    rfl
  | succ n ih =>
    rw [sum_range_succ, ih]
    rfl

theorem table_mem (p n a b c : ℕ) :
    (a,b,c) ∈ low p n ↔ p ≤ c ∧ c < p+n ∧ mx a b c ≤ 2 ∧ gen a b c ∧ cand a b c := by
  rw [low, mem_biUnion]
  constructor
  · rintro ⟨i, hi, ht⟩
    obtain ⟨⟨x,y⟩, hf, he⟩ := mem_image.mp ht
    change (x,y,i) = (a,b,c) at he
    cases he
    exact ⟨(mem_Ico.mp hi).1, (mem_Ico.mp hi).2, (valid_iff _ _ _).mp (mem_filter.mp hf).2⟩
  · rintro ⟨h₁, h₂, h⟩
    have hp : prim a b c := h.2.2.1
    have hb := hp.2.2.1
    refine ⟨c, mem_Ico.mpr ⟨h₁,h₂⟩, mem_image.mpr ⟨(a,b), ?_, rfl⟩⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hp.2.1.trans hb),
      mem_range.mpr hb⟩, (valid_iff _ _ _).mpr h⟩

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem sorted_order (x y z : ℕ) :
    let t := CoreOverlap.sortedThree x y z
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      ({t.1,t.2.1,t.2.2} : Finset ℕ) = {x,y,z} := by
  unfold CoreOverlap.sortedThree
  split_ifs <;> dsimp only <;> refine ⟨by omega, by omega, ?_⟩ <;>
    ext u <;> simp only [mem_insert, mem_singleton] <;> tauto

private theorem sorted_div (a b c : ℕ) :
    let t := CoreOverlap.primitive a b c
    ({t.1,t.2.1,t.2.2} : Finset ℕ) = normSet {a,b,c} := by
  have hg : ({a,b,c} : Finset ℕ).gcd id = Nat.gcd (Nat.gcd a b) c := by
    rw [gcd_insert, gcd_insert, gcd_singleton, normalize_eq, Nat.gcd_assoc]
    rfl
  rw [normSet, hg, image_insert, image_insert, image_singleton]
  rfl

theorem sorted_repr (p q : ℕ × ℕ) :
    let t := build p q
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
      ({t.1,t.2.1,t.2.2} : Finset ℕ) = normSet {p.2*q.2,p.1*q.2,q.1*p.2} := by
  let t := CoreOverlap.sortedThree (p.2*q.2) (p.1*q.2) (q.1*p.2)
  obtain ⟨ha,hb,he⟩ := sorted_order (p.2*q.2) (p.1*q.2) (q.1*p.2)
  exact ⟨Nat.div_le_div_right ha, Nat.div_le_div_right hb,
    (sorted_div t.1 t.2.1 t.2.2).trans (congrArg normSet he)⟩

private theorem sorted_unique {a b c x y z : ℕ} (hab : a < b) (hbc : b < c)
    (hxy : x ≤ y) (hyz : y ≤ z) (he : ({x,y,z} : Finset ℕ) = {a,b,c}) :
    (x,y,z) = (a,b,c) := by
  have ha : a ∈ ({x,y,z} : Finset ℕ) := by rw [he]; simp
  have hb : b ∈ ({x,y,z} : Finset ℕ) := by rw [he]; simp
  have hc : c ∈ ({x,y,z} : Finset ℕ) := by rw [he]; simp
  simp only [mem_insert, mem_singleton] at ha hb hc
  simp only [Prod.mk.injEq]
  omega

theorem sorted_base {a b c : ℕ} (hab : a < b) (hbc : b < c) :
    ({a,b,c} : Finset ℕ) ∈ bases ↔
      ∃ p ∈ seeds, ∃ q ∈ seeds, p ≠ q ∧ build p q = (a,b,c) := by
  simp only [bases, mem_image, mem_filter, mem_product, ratio_mem]
  constructor
  · rintro ⟨⟨p,q⟩,⟨⟨hp,hq⟩,hn⟩,he⟩
    refine ⟨p,hp,q,hq,hn,?_⟩
    obtain ⟨h₁,h₂,hr⟩ := sorted_repr p q
    exact sorted_unique hab hbc h₁ h₂ (hr.trans he)
  · rintro ⟨p,hp,q,hq,hn,he⟩
    refine ⟨(p,q),⟨⟨hp,hq⟩,hn⟩,?_⟩
    have hr := (sorted_repr p q).2.2
    rw [he] at hr
    exact hr.symm

end Count20

namespace Count20
open Finset
open scoped Classical

private def high_pairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  [((12,1),(39,1)), ((15,1),(36,1)), ((15,1),(39,1)), ((18,1),(39,1)),
   ((15,2),(18,1)), ((12,1),(15,4)), ((12,5),(18,1))]

private theorem high_inside :
    (winners.all fun t =>
      largePass t.1 t.2.1 t.2.2 && high_pairs.any fun z =>
        seeds.contains z.1 && seeds.contains z.2 && (z.1 != z.2) && (build z.1 z.2 == t)) =
      true := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem high_cover :
    (seeds.all fun p => seeds.all fun q =>
      let t := build p q
      if largePass t.1 t.2.1 t.2.2 then winners.contains t else true) = true := by
  decide +kernel

theorem high_iff (a b c : ℕ) :
    (a,b,c) ∈ big ↔ 3 ≤ mx a b c ∧ gen a b c ∧ cand a b c := by
  rw [big, List.mem_toFinset]
  constructor
  · intro h
    have hi := List.all_eq_true.mp high_inside (a,b,c) h
    simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem, bne_iff_ne,
      beq_iff_eq] at hi
    obtain ⟨hpass,z,_,⟨⟨hp,hq⟩,hne⟩,he⟩ := hi
    obtain ⟨hm,hc⟩ := (caps_high a b c).mp hpass
    rw [gen, sorted_base hc.1.2.1 hc.1.2.2.1]
    exact ⟨hm,Or.inl ⟨hm,z.1,hp,z.2,hq,hne,he⟩,hc⟩
  · rintro ⟨hm,hg,hc⟩
    rw [gen, sorted_base hc.1.2.1 hc.1.2.2.1] at hg
    obtain ⟨_,p,hp,q,hq,_,he⟩ := hg.resolve_right (fun h => Nat.not_le_of_lt hm h.1)
    have h := List.all_eq_true.mp (List.all_eq_true.mp high_cover p hp) q hq
    have hpass := (caps_high a b c).mpr ⟨hm,hc⟩
    simpa only [he, hpass, ite_true, List.contains_iff_mem] using h

end Count20

namespace Count20
open Finset
open scoped Classical

private theorem rows_join (p q m n t u v w : ℕ) (hq : p+m=q) (ht : m+n=t)
    (hw : u+v=w) (ha : rows p m = u) (hb : rows q n = v) : rows p t = w := by
  rw [← ht, counts_add, hq, ha, hb, hw]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at0 : rows 0 31 = 224 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at31 : rows 31 10 = 173 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at41 : rows 41 3 = 87 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at44 : rows 44 3 = 37 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at47 : rows 47 3 = 72 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at50 : rows 50 11 = 9 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at61 : rows 61 1 = 160 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at62 : rows 62 1 = 41 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at63 : rows 63 1 = 111 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at64 : rows 64 1 = 58 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at65 : rows 65 2 = 76 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at67 : rows 67 14 = 43 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at81 : rows 81 1 = 56 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at82 : rows 82 1 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at83 : rows 83 1 = 41 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at84 : rows 84 7 = 1 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at91 : rows 91 24 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at115 : rows 115 41 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at156 : rows 156 49 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at205 : rows 205 67 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at272 : rows 272 52 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at324 : rows 324 60 = 0 := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 64000000 in
private theorem rows_at384 : rows 384 16 = 0 := by
  decide +kernel

theorem rows_front : rows 0 91 = 1189 := by
  have h83 : rows 83 8 = 42 :=
    rows_join 83 84 1 7 8 41 1 42 rfl rfl rfl rows_at83 rows_at84
  have h82 : rows 82 9 = 42 :=
    rows_join 82 83 1 8 9 0 42 42 rfl rfl rfl rows_at82 h83
  have h81 : rows 81 10 = 98 :=
    rows_join 81 82 1 9 10 56 42 98 rfl rfl rfl rows_at81 h82
  have h67 : rows 67 24 = 141 :=
    rows_join 67 81 14 10 24 43 98 141 rfl rfl rfl rows_at67 h81
  have h65 : rows 65 26 = 217 :=
    rows_join 65 67 2 24 26 76 141 217 rfl rfl rfl rows_at65 h67
  have h64 : rows 64 27 = 275 :=
    rows_join 64 65 1 26 27 58 217 275 rfl rfl rfl rows_at64 h65
  have h63 : rows 63 28 = 386 :=
    rows_join 63 64 1 27 28 111 275 386 rfl rfl rfl rows_at63 h64
  have h62 : rows 62 29 = 427 :=
    rows_join 62 63 1 28 29 41 386 427 rfl rfl rfl rows_at62 h63
  have h61 : rows 61 30 = 587 :=
    rows_join 61 62 1 29 30 160 427 587 rfl rfl rfl rows_at61 h62
  have h50 : rows 50 41 = 596 :=
    rows_join 50 61 11 30 41 9 587 596 rfl rfl rfl rows_at50 h61
  have h47 : rows 47 44 = 668 :=
    rows_join 47 50 3 41 44 72 596 668 rfl rfl rfl rows_at47 h50
  have h44 : rows 44 47 = 705 :=
    rows_join 44 47 3 44 47 37 668 705 rfl rfl rfl rows_at44 h47
  have h41 : rows 41 50 = 792 :=
    rows_join 41 44 3 47 50 87 705 792 rfl rfl rfl rows_at41 h44
  have h31 : rows 31 60 = 965 :=
    rows_join 31 41 10 50 60 173 792 965 rfl rfl rfl rows_at31 h41
  have h0 : rows 0 91 = 1189 :=
    rows_join 0 31 31 60 91 224 965 1189 rfl rfl rfl rows_at0 h31
  exact h0

theorem rows_tail : rows 91 309 = 0 := by
  have h324 : rows 324 76 = 0 :=
    rows_join 324 384 60 16 76 0 0 0 rfl rfl rfl rows_at324 rows_at384
  have h272 : rows 272 128 = 0 :=
    rows_join 272 324 52 76 128 0 0 0 rfl rfl rfl rows_at272 h324
  have h205 : rows 205 195 = 0 :=
    rows_join 205 272 67 128 195 0 0 0 rfl rfl rfl rows_at205 h272
  have h156 : rows 156 244 = 0 :=
    rows_join 156 205 49 195 244 0 0 0 rfl rfl rfl rows_at156 h205
  have h115 : rows 115 285 = 0 :=
    rows_join 115 156 41 244 285 0 0 0 rfl rfl rfl rows_at115 h156
  have h91 : rows 91 309 = 0 :=
    rows_join 91 115 24 285 309 0 0 0 rfl rfl rfl rows_at91 h115
  exact h91

end Count20

namespace Count20
open Finset
open scoped Classical

theorem low_end : low 91 309 = ∅ :=
  card_eq_zero.mp ((table_card 91 309).trans rows_tail)

theorem low_iff (a b c : ℕ) :
    (a,b,c) ∈ low 0 91 ↔ mx a b c ≤ 2 ∧ gen a b c ∧ cand a b c := by
  rw [table_mem]
  refine ⟨fun h => h.2.2, fun h => ⟨Nat.zero_le _, ?_, h⟩⟩
  have h4 : c < 400 := by
    rcases h.2.1 with hg | hg
    · exact False.elim ((Nat.not_succ_le_self 2) (le_trans hg.1 h.1))
    · exact hg.2.2.1
  by_contra! hn
  have hu := table_mem 91 309 a b c
  rw [low_end] at hu
  exact notMem_empty _ (hu.mpr ⟨hn,h4,h⟩)

theorem united (a b c : ℕ) :
    (a,b,c) ∈ low 0 91 ∪ big ↔ gen a b c ∧ cand a b c := by
  rw [mem_union, low_iff, high_iff]
  refine ⟨fun h => h.elim And.right And.right, fun h => ?_⟩
  exact (Nat.lt_or_ge (mx a b c) 3).imp (fun t => ⟨Nat.le_of_lt_succ t,h⟩) (fun t => ⟨t,h⟩)

theorem combine_aux (A : Finset (ℕ × ℕ × ℕ)) (hA : A = low 0 91) :
    ∃ E : Finset (ℕ × ℕ × ℕ), E.card = 1196 ∧
      (∀ a b c, ((a,b,c) ∈ E ↔ gen a b c ∧ cand a b c)) ∧
      (∀ t ∈ E, t.2.2 ≤ 90) ∧ (5,12,90) ∈ E ∧
      (E.filter (fun t => 3 ≤ mx t.1 t.2.1 t.2.2)).card = 7 := by
  have hmem : ∀ a b c, (a,b,c) ∈ A ↔ mx a b c ≤ 2 ∧ gen a b c ∧ cand a b c := by
    rw [hA]
    exact low_iff
  have hun : ∀ a b c, (a,b,c) ∈ A ∪ big ↔ gen a b c ∧ cand a b c := by
    rw [hA]
    exact united
  have hd : Disjoint A big := by
    refine disjoint_left.mpr ?_
    rintro ⟨a,b,c⟩ hl hb
    exact (Nat.not_succ_le_self 2) (le_trans ((high_iff a b c).mp hb).1
      ((hmem a b c).mp hl).1)
  have hb : big.card = 7 := by decide +kernel
  have hbig : (5,12,90) ∈ big := by decide +kernel
  refine ⟨A ∪ big, ?_, hun, ?_, mem_union_right A hbig, ?_⟩
  · rw [card_union_of_disjoint hd, hA, table_card, rows_front, hb]
  · rintro ⟨a,b,c⟩ ht
    rcases mem_union.mp ht with h | h
    · rw [hA, table_mem] at h
      exact Nat.le_of_lt_succ h.2.1
    · have hh : ∀ t ∈ big, t.2.2 ≤ 90 := by decide +kernel
      exact hh _ h
  · convert hb using 2
    ext ⟨a,b,c⟩
    rw [mem_filter, hun, high_iff]
    exact and_comm

end Count20

theorem Conjectures.LonelyRunner.FiniteOverlapCandidateEnumeration : (by
  classical
  exact
    let f : ℕ → ℤ := fun n => (n % 20 : ℕ) * ((20 - n % 20) % 20 : ℕ)
    let J : ℕ → ℕ → ℚ := fun x y =>
      let a := min x y / Nat.gcd x y
      let b := max x y / Nat.gcd x y
      ((4 : ℚ)*a*b + f (a+b) - f (b-a)) / (400 * (a : ℚ) * b)
    let hit : ℕ → ℕ → ℕ → ℕ → Prop := fun a b c h =>
      ∃ j ∈ Finset.Icc (-(h : ℤ)) (h : ℤ),
        (c : ℤ) ∣ (h : ℤ)*a + j*b ∨ (c : ℤ) ∣ (h : ℤ)*b + j*a
    let rad : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      (((Finset.Icc 2 (Nat.sqrt c)).filter (hit a b c)).min).untopD 0
    let prim : ℕ → ℕ → ℕ → Prop := fun a b c =>
      0 < a ∧ a < b ∧ b < c ∧ Nat.gcd (Nat.gcd a b) c = 1
    let normSet : Finset ℕ → Finset ℕ := fun T => T.image (fun x => x / T.gcd id)
    let gc : ℕ → ℕ → ℚ := fun x y =>
      let d := Nat.gcd x y
      J x y * (↑((d+9)/10) : ℚ) / d
    let U₀ : ℕ → ℕ → ℕ → ℚ := fun a b c => min (gc a b) (min (gc a c) (gc b c))
    let top : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      max (J a b + J a c) (max (J a b + J b c) (J a c + J b c))
    let D := ((Finset.Icc 1 156) ×ˢ (Finset.Icc 1 156)).filter (fun xy : ℕ × ℕ =>
      xy.1 * xy.2 ≤ 156 ∧ xy.1 ≠ xy.2 ∧ Nat.Coprime xy.1 xy.2 ∧ J xy.1 xy.2 < 21/2500)
    let bases := (((D ×ˢ D).filter (fun z => z.1 ≠ z.2)).image (fun z =>
      normSet {z.1.2*z.2.2, z.1.1*z.2.2, z.2.1*z.1.2}))
    let mx : ℕ → ℕ → ℕ → ℕ := fun a b c =>
      max (Nat.gcd a b) (max (Nat.gcd a c) (Nat.gcd b c))
    let L : ℕ → ℕ → ℚ := fun c h =>
      (↑((h+4)/5 * ((c+10*h-1)/(10*h))) : ℚ) / (10*(c : ℚ))
    let U : ℕ → ℕ → ℕ → ℚ := fun a b c =>
      let u := U₀ a b c
      let v := if a = 1 ∧ b ≤ 19 ∧ c ≤ 19*b then min u (1/(10*(c : ℚ))) else u
      if a + b ≠ c ∧ mx a b c ≤ 2 then min v (L c (rad a b c)) else v
    let cand : ℕ → ℕ → ℕ → Prop := fun a b c =>
      prim a b c ∧ a+b ≠ c ∧ top a b c - U a b c < 7/500
    let budget : ℕ → ℚ := fun c =>
      7/500 + (((Finset.Icc 2 (Nat.sqrt c)).image (L c)).max).unbotD 0
    let gen : ℕ → ℕ → ℕ → Prop := fun a b c =>
      (3 ≤ mx a b c ∧ ({a,b,c} : Finset ℕ) ∈ bases) ∨
      (mx a b c ≤ 2 ∧ 4 ≤ c ∧ c < 400 ∧
        2*min (J a c) (J b c) < budget c ∧ top a b c < budget c ∧
        top a b c < 7/500 + U₀ a b c)
    ∃ E : Finset (ℕ × ℕ × ℕ), E.card = 1196 ∧
      (∀ a b c, ((a,b,c) ∈ E ↔ gen a b c ∧ cand a b c)) ∧
      (∀ t ∈ E, t.2.2 ≤ 90) ∧ (5,12,90) ∈ E ∧
      (E.filter (fun t => 3 ≤ mx t.1 t.2.1 t.2.2)).card = 7) := by
  exact Count20.combine_aux (Count20.low 0 91) rfl
