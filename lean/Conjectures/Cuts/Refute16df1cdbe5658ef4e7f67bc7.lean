import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Finset.Card

namespace Spoke

def joinBits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => joinBits f k ||| f k

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

def row (d : ℕ) : ℕ :=
  repMask d (Nat.log 2 (145000 / d) + 1)

def low (t : ℕ) := (1 <<< t : ℕ) - 1

def flip (s : ℕ) := low 145000 ^^^ s

def pm : ℕ := flip (low 5 ||| joinBits (fun i => row (i+2) <<< (2*(i+2))) 380)
def qm : ℕ := flip (joinBits (fun i => row (i+2) <<< (281822 % (i+2))) 530)

def bad (i : ℕ) := joinBits (fun j =>
  let r := if j < 8 then j else j+734
  if 8 ≤ r + 2*(i % 9) ∧ r + 2*(i % 9) < 758 then 0
  else repMask 750 8 <<< r) 16

def off (i : ℕ) := 2*(i % 9) + 750*(i/9)

def near (s i : ℕ) := ((s <<< 3008) >>> off i) &&& flip (bad i)

def dd (i j : ℕ) :=
  (Nat.dist (i % 9) (j % 9))^2 + (Nat.dist (i/9) (j/9))^2

def blocks (i j : ℕ) : Prop :=
  j ≠ 40 ∧ j ≠ i ∧ dd 40 j + dd j i ≤ dd 40 i

instance (i j : ℕ) : Decidable (blocks i j) := by unfold blocks; infer_instance

def edge (i : ℕ) :=
  if i ≠ 40 ∧ dd 40 i ≤ 18 then
    near (pm ^^^ qm) i &&& flip (joinBits (fun j =>
      if blocks i j then near (pm ||| qm) j else 0) 81)
  else 0

def hits : ℕ → ℕ → ℕ
  | _, 0 => low 145000
  | 0, _+1 => 0
  | n+1, k+1 => hits n (k+1) ||| (hits n k &&& edge n)
termination_by structural n _ => n

def resultMask := low 140911 &&& pm &&& qm &&& hits 81 5

def answer : ℕ := (1 <<< 18439) ||| (1 <<< 21031) ||| (1 <<< 25339) |||
  (1 <<< 52963) ||| (1 <<< 58549) ||| (1 <<< 64333) ||| (1 <<< 89293) ||| (1 <<< 109159)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem computation : resultMask = answer := by rfl

theorem join_iff (f : ℕ → ℕ) (k x : ℕ) :
    (joinBits f k).testBit x = true ↔ ∃ i < k, (f i).testBit x = true := by
  induction k with
  | zero => simp [joinBits]
  | succ k ih =>
    rw [joinBits, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases he : i = k
      · exact .inr (he ▸ h)
      · exact .inl ⟨i, by omega, h⟩

theorem low_bit (n x : ℕ) : (low n).testBit x = decide (x < n) := by
  rw [low, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem flip_bit (s x : ℕ) (hx : x < 145000) :
    (flip s).testBit x = true ↔ ¬ s.testBit x = true := by
  rw [flip, Nat.testBit_xor, low_bit, decide_eq_true hx]
  cases s.testBit x <;> simp

theorem testBit_repMask (d : ℕ) (hd : 0 < d) :
    ∀ k t : ℕ, (repMask d k).testBit t = decide (d ∣ t ∧ t < d * 2 ^ k)
  | 0, t => by
    simp only [repMask, Nat.pow_zero, mul_one]
    by_cases ht : t = 0
    · subst ht; simp [hd]
    · have hb : (1 : ℕ).testBit t = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h1 : 1 < 2 ^ t := Nat.one_lt_two_pow ht
        rw [Nat.div_eq_of_lt h1]
        rfl
      rw [hb]
      symm
      rw [decide_eq_false_iff_not]
      intro ⟨hdiv, hlt⟩
      exact ht (Nat.eq_zero_of_dvd_of_lt hdiv hlt)
  | k + 1, t => by
    simp only [repMask, Nat.testBit_or, Nat.testBit_shiftLeft, testBit_repMask d hd k]
    by_cases hle : d * 2 ^ k ≤ t
    · have hlt_false : ¬ (t < d * 2 ^ k) := Nat.not_lt.mpr hle
      simp only [hlt_false, and_false, decide_false, Bool.false_or, ge_iff_le, hle, decide_true, Bool.true_and]
      have hsub : d ∣ t - d * 2 ^ k ↔ d ∣ t := by
        have hmul : d ∣ d * 2 ^ k := dvd_mul_right d _
        exact Nat.dvd_sub_iff_left hle hmul
      have hpow : d * 2 ^ (k + 1) = d * 2 ^ k + d * 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
      simp only [hsub, hpow]
      have hlt_iff : t - d * 2 ^ k < d * 2 ^ k ↔ t < d * 2 ^ k + d * 2 ^ k := by omega
      simp [hlt_iff]
    · have hlt : t < d * 2 ^ k := Nat.lt_of_not_ge hle
      have hlt2 : t < d * 2 ^ (k + 1) := by
        have : d * 2 ^ k ≤ d * 2 ^ (k + 1) := Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by omega) (by omega))
        omega
      simp [hle, hlt, hlt2]

theorem row_bit {d x : ℕ} (hd : 2 ≤ d) (hx : x < 145000) :
    (row d).testBit x = true ↔ d ∣ x := by
  have ht := Nat.lt_pow_succ_log_self (b := 2) (by omega) (145000 / d)
  have hb := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp ht
  rw [Nat.mul_comm] at hb
  rw [row, testBit_repMask d (by omega), decide_eq_true_eq]
  exact and_iff_left (lt_trans hx hb)

theorem pm_bit {x : ℕ} (hx : x < 145000) :
    pm.testBit x = true ↔ 5 ≤ x ∧ x.Prime := by
  rw [pm, flip_bit _ _ hx, Nat.testBit_or, Bool.or_eq_true, low_bit,
    decide_eq_true_eq, join_iff]
  constructor
  · intro h
    have h5 : 5 ≤ x := Nat.le_of_not_lt (fun hlt => h (.inl hlt))
    refine ⟨h5, ?_⟩
    by_contra hn
    have hd := (Nat.minFac_prime (n := x) (by omega)).two_le
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have ht : x.minFac ≤ 381 := by
      by_contra hh
      have := Nat.pow_le_pow_left (by omega : 382 ≤ x.minFac) 2
      omega
    have hm : 2*x.minFac ≤ x := by
      have := Nat.mul_le_mul_right x.minFac hd
      rw [Nat.pow_two] at hs
      omega
    apply h
    right
    refine ⟨x.minFac-2, by omega, ?_⟩
    rw [Nat.sub_add_cancel hd, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq, row_bit hd (by omega)]
    exact ⟨hm, (Nat.dvd_sub_iff_left hm (dvd_mul_left _ _)).mpr (Nat.minFac_dvd x)⟩
  · rintro ⟨h5, hp⟩ (hlt | ⟨i, _, h⟩)
    · omega
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      row_bit (by omega) (by omega)] at h
    have hd := (Nat.dvd_sub_iff_left h.1 (dvd_mul_left _ _)).mp h.2
    exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega) hp

theorem shift_bit {x d : ℕ} (hx : x < 145000) (hd : 2 ≤ d) :
    (row d <<< (281822 % d)).testBit x = true ↔ d ∣ (281822 - x) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, row_bit hd (by omega)]
  have he := Nat.mod_add_div 281822 d
  constructor
  · rintro ⟨hle, q, hq⟩
    refine ⟨281822 / d - q, ?_⟩
    rw [Nat.mul_sub]
    omega
  · rintro ⟨q, hq⟩
    have hle : q ≤ 281822 / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      rw [Nat.mul_comm]; omega)
    have hm := Nat.mul_le_mul_left d hle
    refine ⟨by omega, 281822 / d - q, ?_⟩
    rw [Nat.mul_sub]
    omega

theorem qm_bit {x : ℕ} (hx : x < 145000) :
    qm.testBit x = true ↔ (281822-x).Prime := by
  rw [qm, flip_bit _ _ hx, join_iff]
  constructor
  · intro h
    by_contra hn
    have hd := (Nat.minFac_prime (n := 281822-x) (by omega)).two_le
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have ht : (281822-x).minFac ≤ 531 := by
      by_contra hh
      have := Nat.pow_le_pow_left (by omega : 532 ≤ (281822-x).minFac) 2
      omega
    apply h
    refine ⟨(281822-x).minFac-2, by omega, ?_⟩
    rw [Nat.sub_add_cancel hd, shift_bit hx hd]
    exact Nat.minFac_dvd _
  · rintro hp ⟨i, hi, h⟩
    rw [shift_bit hx (by omega)] at h
    exact Nat.not_prime_of_dvd_of_lt h (by omega) (by omega) hp

def P := (Finset.range 281822).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
def Q := P.image (fun p => 281822-p)
def U := P ∪ Q
def T := (P \ Q) ∪ (Q \ P)

theorem memP {x : ℕ} : x ∈ P ↔ x < 281822 ∧ 5 ≤ x ∧ x.Prime := by
  simp [P]

theorem memQ {x : ℕ} : x ∈ Q ↔ 0 < x ∧ x ≤ 281817 ∧ (281822-x).Prime := by
  rw [Q, Finset.mem_image]
  constructor
  · rintro ⟨p, h, rfl⟩
    obtain ⟨hlt,h5,hp⟩ := memP.mp h
    rw [Nat.sub_sub_self hlt.le]
    exact ⟨by omega, by omega, hp⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨281822-x, memP.mpr ⟨by omega, by omega, h3⟩, by omega⟩

theorem oddU {x : ℕ} (h : x ∈ U) : x % 2 = 1 := by
  rcases Finset.mem_union.mp h with p | q
  · obtain ⟨_, h5, hp⟩ := memP.mp p
    have := hp.eq_two_or_odd
    omega
  · obtain ⟨_, h5, hp⟩ := memQ.mp q
    have := hp.eq_two_or_odd
    omega

theorem bitsPQ {x : ℕ} (h : x < 145000) (ho : x % 2 = 1) :
    (pm.testBit x = true ↔ x ∈ P) ∧ (qm.testBit x = true ↔ x ∈ Q) := by
  rw [pm_bit h, qm_bit h, memP, memQ]
  simp [show x < 281822 by omega, show 0 < x by omega, show x ≤ 281817 by omega]

theorem residue {x r : ℕ} (hx : x < 140911) (hr : r < 750) :
    (repMask 750 8 <<< r).testBit x = true ↔ x % 750 = r := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    testBit_repMask 750 (by omega), decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  omega

theorem bad_iff {x i : ℕ} (hx : x < 140911) :
    (bad i).testBit x = true ↔
      ¬ (8 ≤ x % 750 + 2*(i % 9) ∧ x % 750 + 2*(i % 9) < 758) := by
  rw [bad, join_iff]
  constructor
  · rintro ⟨j,hj,h⟩
    dsimp only at h
    have hr : (if j < 8 then j else j+734) < 750 := by split <;> omega
    generalize (if j < 8 then j else j+734) = r at hr h
    split at h
    · simp at h
    · rw [residue hx hr] at h
      rwa [h]
  · intro h
    have he : ∃ j < 16, (if j < 8 then j else j+734) = x % 750 := by
      by_cases hh : x % 750 < 8
      · exact ⟨x % 750, by omega, ite_eq_left hh⟩
      · refine ⟨x % 750 - 734, by omega, ?_⟩
        split <;> omega
    obtain ⟨j,hj,he⟩ := he
    refine ⟨j,hj,?_⟩
    dsimp only
    rw [he, ite_eq_right h, residue hx (by omega)]

def aligned (x i y : ℕ) : Prop :=
  y/2 % 375 + 4 = x/2 % 375 + i % 9 ∧ y/2/375 + 4 = x/2/375 + i/9

theorem align_eq {x i y : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1) (ha : aligned x i y) :
    y + 3008 = off i + x := by
  unfold aligned at ha
  unfold off
  omega

theorem near_iff {x i s : ℕ} (hx : x < 140911) (ho : x % 2 = 1) (hi : i < 81) :
    (near s i).testBit x = true ↔
      ∃ y < 145000, y % 2 = 1 ∧ aligned x i y ∧ s.testBit y = true := by
  rw [near, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, flip_bit _ _ (by omega),
    bad_iff hx, not_not]
  constructor
  · rintro ⟨⟨hle,h⟩,hb⟩
    refine ⟨off i + x - 3008, ?_, ?_, ?_, h⟩
    · unfold off; omega
    · unfold off at *; omega
    · unfold aligned
      unfold off at *
      omega
  · rintro ⟨y,_,hy,ha,h⟩
    have he := align_eq ho hy ha
    rw [← he, Nat.add_sub_cancel]
    unfold aligned at ha
    exact ⟨⟨by omega, h⟩, by omega⟩

def dist (x y : ℕ) :=
  (Nat.dist (x/2 % 375) (y/2 % 375))^2 + (Nat.dist (x/2/375) (y/2/375))^2

theorem align_dist {x i j y z : ℕ} (ha : aligned x i y) (hb : aligned x j z) :
    dist y z = dd i j := by
  unfold aligned at *
  have h₁ : Nat.dist (y/2 % 375) (z/2 % 375) = Nat.dist (i % 9) (j % 9) := by
    unfold Nat.dist; omega
  have h₂ : Nat.dist (y/2/375) (z/2/375) = Nat.dist (i/9) (j/9) := by
    unfold Nat.dist; omega
  rw [dist, dd, h₁, h₂]

theorem self_align (x : ℕ) : aligned x 40 x := by unfold aligned; omega

theorem align_unique {x i j y : ℕ} (ha : aligned x i y) (hb : aligned x j y) :
    i = j := by unfold aligned at *; omega

theorem small {a b : ℕ} (h : (Nat.dist a b)^2 ≤ 18) :
    a ≤ b + 4 ∧ b ≤ a + 4 := by
  have hlt : Nat.dist a b < 5 := by
    by_contra hge
    have := Nat.pow_le_pow_left (by omega : 5 ≤ Nat.dist a b) 2
    omega
  unfold Nat.dist at hlt
  omega

def idx (x y : ℕ) :=
  (y/2 % 375 + 4 - x/2 % 375) + 9*(y/2/375 + 4 - x/2/375)

theorem idx_spec {x y : ℕ} (h : dist x y ≤ 18) :
    idx x y < 81 ∧ aligned x (idx x y) y := by
  unfold dist at h
  have := small (a := x/2 % 375) (b := y/2 % 375) (by omega)
  have := small (a := x/2/375) (b := y/2/375) (by omega)
  unfold aligned idx
  omega

def B (x : ℕ) := U.filter (fun y => y ≠ x ∧ dist x y ≤ 18 ∧
  ∀ z ∈ U, z ≠ x → z ≠ y → dist x y < dist x z + dist z y)

theorem xor_bit (a b : ℕ) (x : ℕ) :
    (a ^^^ b).testBit x = true ↔
    (a.testBit x = true ∧ ¬ b.testBit x = true) ∨
    (b.testBit x = true ∧ ¬ a.testBit x = true) := by
  rw [Nat.testBit_xor]
  cases a.testBit x <;> cases b.testBit x <;> simp

theorem edge_of_mem {x y : ℕ} (hx : x < 140911) (ho : x % 2 = 1)
    (h : y ∈ B x ∩ T) :
    idx x y < 81 ∧ (edge (idx x y)).testBit x = true := by
  obtain ⟨hb,ht⟩ := Finset.mem_inter.mp h
  obtain ⟨hu,hne,hle,hgab⟩ := Finset.mem_filter.mp hb
  have hy := oddU hu
  obtain ⟨hi,ha⟩ := idx_spec hle
  have he := align_eq ho hy ha
  have hbound : y < 145000 := by unfold off at he; omega
  have hi40 : idx x y ≠ 40 := by
    intro hh
    rw [hh] at he
    unfold off at he
    omega
  have hd := align_dist (self_align x) ha
  refine ⟨hi, ?_⟩
  rw [edge, ite_eq_left (And.intro hi40 (hd ▸ hle : dd 40 (idx x y) ≤ 18)),
    Nat.testBit_and, Bool.and_eq_true, near_iff hx ho hi, flip_bit _ _ (by omega), join_iff]
  constructor
  · refine ⟨y,hbound,hy,ha,?_⟩
    rw [xor_bit, (bitsPQ hbound hy).1, (bitsPQ hbound hy).2]
    simpa only [T, Finset.mem_union, Finset.mem_sdiff] using ht
  · rintro ⟨j,hj,hbj⟩
    split at hbj
    next hblock =>
      obtain ⟨hjx,hjy,hjd⟩ := hblock
      obtain ⟨z,hz,hzo,haz,hbit⟩ := (near_iff hx ho hj).mp hbj
      rw [Nat.testBit_or, Bool.or_eq_true, (bitsPQ hz hzo).1, (bitsPQ hz hzo).2] at hbit
      have hzx : z ≠ x := by
        rintro rfl
        exact hjx (align_unique haz (self_align _))
      have hzy : z ≠ y := by
        rintro rfl
        exact hjy (align_unique haz ha)
      have hcontr := hgab z (Finset.mem_union.mpr hbit) hzx hzy
      rw [hd, align_dist (self_align x) haz, align_dist haz ha] at hcontr
      exact Nat.not_lt.mpr hjd hcontr
    next => simp at hbj

def S (x n : ℕ) := (Finset.range n).filter (fun i => (edge i).testBit x = true)

theorem count_le {x : ℕ} (hx : x < 140911) (ho : x % 2 = 1) :
    (B x ∩ T).card ≤ (S x 81).card := by
  apply Finset.card_le_card_of_injOn (idx x)
  · intro y hy
    obtain ⟨hi,hb⟩ := edge_of_mem hx ho hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hb⟩
  · intro y hy z hz he
    obtain ⟨huy,_,hdy,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hy).1
    obtain ⟨huz,_,hdz,_⟩ := Finset.mem_filter.mp (Finset.mem_inter.mp hz).1
    have ay := align_eq ho (oddU huy) (idx_spec hdy).2
    have az := align_eq ho (oddU huz) (idx_spec hdz).2
    rw [he] at ay
    omega

theorem hits_of_card {x : ℕ} (hx : x < 140911) (n k : ℕ)
    (h : k ≤ (S x n).card) : (hits n k).testBit x = true := by
  induction n generalizing k with
  | zero =>
    have he : k = 0 := by simpa [S] using h
    subst k
    rw [hits, low_bit, decide_eq_true_eq]
    omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [hits, low_bit, decide_eq_true_eq]
      omega
    | succ k =>
      rw [hits, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true]
      unfold S at h
      rw [Finset.range_add_one, Finset.filter_insert] at h
      split at h
      next hn =>
        have h' := Finset.card_insert_le n (S x n)
        change k+1 ≤ (insert n (S x n)).card at h
        exact .inr ⟨ih k (by omega), hn⟩
      next => exact .inl (ih (k+1) h)

theorem result_of_center {x : ℕ} (h : x ∈ P ∩ Q) (h2 : 2*x < 281822)
    (hc : 5 ≤ (B x ∩ T).card) : resultMask.testBit x = true := by
  obtain ⟨hp,hq⟩ := Finset.mem_inter.mp h
  have hx : x < 140911 := by omega
  have ho := oddU (Finset.mem_union.mpr (.inl hp))
  obtain ⟨bp,bq⟩ := bitsPQ (x := x) (by omega) ho
  simp only [resultMask, Nat.testBit_and, Bool.and_eq_true, low_bit, decide_eq_true_eq]
  exact ⟨⟨⟨hx,bp.mpr hp⟩,bq.mpr hq⟩,hits_of_card hx 81 5 (hc.trans (count_le hx ho))⟩

def centers : List ℕ := [18439,21031,25339,52963,58549,64333,89293,109159]

theorem answer_mem {x : ℕ} (h : resultMask.testBit x = true) :
    x ∈ centers.toFinset := by
  rw [computation] at h
  simp only [answer, Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft,
    Nat.testBit_two_pow, decide_eq_true_eq] at h
  simp only [List.mem_toFinset, centers, List.mem_cons, List.not_mem_nil]
  omega

theorem bound (s : Finset ℕ) (h : ∀ x ∈ s, x ∈ P ∩ Q ∧ 2*x < 281822 ∧
    5 ≤ (B x ∩ T).card) : s.card ≤ 8 := by
  have hs : s ⊆ centers.toFinset := by
    intro x hx
    obtain ⟨hp,ht,hc⟩ := h x hx
    exact answer_mem (result_of_center hp ht hc)
  exact (Finset.card_le_card hs).trans (List.toFinset_card_le _)

end Spoke

theorem Conjectures.Cuts.Refute16df1cdbe5658ef4e7f67bc7 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let Q := P.image (fun p => n-p)
      let U := P ∪ Q
      let m := Nat.sqrt (n/2)
      let d := fun x y : ℕ =>
        (Nat.dist (x/2 % m) (y/2 % m))^2 + (Nat.dist (x/2/m) (y/2/m))^2
      let B := fun x : ℕ => U.filter (fun y => y ≠ x ∧ d x y ≤ k ∧
        ∀ z ∈ U, z ≠ x → z ≠ y → d x y < d x z + d z y)
      k/2 ≤ ((P ∩ Q).filter (fun x => 2*x<n ∧
        2 ≤ (B x ∩ (P \ Q)).card ∧ 2 ≤ (B x ∩ (Q \ P)).card ∧
        5 ≤ (B x ∩ ((P \ Q) ∪ (Q \ P))).card)).card) := by
  classical
  intro hall
  have h := hall 281822 (by omega) ⟨140911, by omega⟩
  have hk : Nat.log 2 281822 = 18 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by omega)
  have hm : Nat.sqrt (281822/2) = 375 := Eq.symm (Nat.eq_sqrt.mpr ⟨by omega, by omega⟩)
  dsimp only at h
  rw [hk, hm] at h
  have hc : 18 / 2 ≤ 8 := h.trans (Spoke.bound _ (by
    intro x hx
    obtain ⟨hp,ht,_,_,hb⟩ := Finset.mem_filter.mp hx
    exact ⟨hp,ht,hb⟩))
  omega
