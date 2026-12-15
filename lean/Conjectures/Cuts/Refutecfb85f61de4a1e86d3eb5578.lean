import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ShortUnits

def walk (s limit : ℕ) (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (fun _ _ _ a b _ _ => Nat.ble limit (Nat.add a b))
    (fun _ next A B C a b l r =>
    let q := Nat.div (Nat.add s B) C
    let m := Nat.sub (Nat.mul q C) B
    let d := Nat.sub (Nat.add A (Nat.mul q B)) (Nat.mul q m)
    Nat.ble limit (Nat.add a b) ||
      (Nat.ble B (Nat.mul q C) && Nat.ble (Nat.succ r) d &&
        next C m d b (Nat.add a (Nat.mul q b)) r l)) fuel

def check (p : ℕ) : Bool :=
  walk p.sqrt (p^18+1) 216 p 0 1 0 1 1 0

theorem walk_zero (s limit A B C a b l r : ℕ) :
    walk s limit 0 A B C a b l r = Nat.ble limit (a+b) := rfl

theorem walk_succ (s limit i A B C a b l r : ℕ) :
    walk s limit (i+1) A B C a b l r =
    (let q := (s+B)/C
     let m := q*C-B
     let d := A+q*B-q*m
     Nat.ble limit (a+b) ||
       (Nat.ble B (q*C) && Nat.ble (r+1) d &&
         walk s limit i C m d b (a+q*b) r l)) := rfl

theorem advance {A B C q m d u v l r : ℕ}
    (hu : 0 < u) (hv : 0 < v) (ha : r ≤ A)
    (h : A*u^2 + 2*B*u*v + l = C*v^2 + r)
    (hm : q*C = B+m) (hd : A+q*B = d+q*m) (hr : r < d) :
    q*u < v := by
  by_contra! he
  have h₁ : C*v^2 ≤ (B+m)*u*v := by
    rw [← hm]
    calc
      _ = v * (C*v) := by ring
      _ ≤ q*u * (C*v) := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have h₂ : r*u^2 + m*u*v < A*u^2 + B*u*v := by
    by_cases ht : B ≤ m
    · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le ht
      rw [hz] at hd ⊢
      have h₃ : r+q*z < A := by rw [mul_add] at hd; omega
      have h₄ := Nat.mul_lt_mul_of_pos_right h₃ (show 0 < u^2 from Nat.pow_pos hu)
      have h₅ := Nat.mul_le_mul_left (z*u) he
      linarith only [h₄,h₅]
    · have h₃ := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge ht) (Nat.mul_pos hu hv)
      have h₄ := Nat.mul_le_mul_right (u^2) ha
      linarith only [h₃,h₄]
  have h₃ : r ≤ r*u^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hu)
  linarith only [h,h₁,h₂,h₃,Nat.zero_le l]

theorem transform {A B C q m d u w l r : ℕ}
    (h : A*u^2 + 2*B*u*(q*u+w) + l = C*(q*u+w)^2 + r)
    (hm : q*C = B+m) (hd : A+q*B = d+q*m) :
    C*w^2 + 2*m*w*u + r = d*u^2 + l := by
  linarith only [h, congrArg (fun t => t * (q*u^2+2*u*w)) hm,
    congrArg (fun t => t * u^2) hd]

theorem walk_sound {s limit i A B C a b l r : ℕ}
    (hc : walk s limit i A B C a b l r = true)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (ha : r ≤ A) (hb : l ≤ C)
    (h : A*u^2 + 2*B*u*v + l = C*v^2 + r)
    (ht : a*u+b*v < limit) : False := by
  induction i generalizing A B C a b l r u v with
  | zero =>
    rw [walk_zero, Nat.ble_eq] at hc
    exact (Nat.not_lt_of_ge (hc.trans (Nat.add_le_add
      (Nat.le_mul_of_pos_right _ hu) (Nat.le_mul_of_pos_right _ hv)))) ht
  | succ i ih =>
    simp only [walk_succ, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hc
    rcases hc with hc | ⟨⟨hm,hd⟩,hw⟩
    · exact (Nat.not_lt_of_ge (hc.trans (Nat.add_le_add
        (Nat.le_mul_of_pos_right _ hu) (Nat.le_mul_of_pos_right _ hv)))) ht
    let q := (s+B)/C
    let m := q*C-B
    let d := A+q*B-q*m
    change r < d at hd
    have em : q*C = B+m := (Nat.add_sub_of_le hm).symm
    have ed : A+q*B = d+q*m := by unfold d at *; omega
    have hs := advance hu hv ha h em ed hd
    obtain ⟨w, hw'⟩ := Nat.exists_eq_add_of_le hs.le
    subst v
    exact ih hw (show 0 < w by omega) hu hb (Nat.le_of_lt hd)
      (transform h em ed) (by
        change b*w+(a+q*b)*u < limit
        convert ht using 1
        ring)

def UnitAt (p : ℕ) : Prop := ∃ x y : ℕ, 0 < y ∧ x ≤ p^18 ∧ x^2 = 1+p*y^2

theorem no_unit {p : ℕ} (hc : check p = true) : ¬ UnitAt p := by
  rintro ⟨x,y,hy,hx,he⟩
  have hx' : 0 < x := by
    by_contra! hn
    rw [show x = 0 by omega] at he
    omega
  exact walk_sound hc hy hx' (Nat.zero_le p) (Nat.le_refl 1)
    (by simp only [mul_zero, zero_mul, add_zero, one_mul]; omega)
    (by simpa using Nat.lt_succ_of_le hx)

def repMask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let w := repMask d k
    w ||| (w <<< (d * 2 ^ k))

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

def compRow (B d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (2 * d)

theorem not_prime_of_testBit_compRow {B d t : ℕ} (hd : 2 ≤ d)
    (h : (compRow B d).testBit t = true) : ¬ Nat.Prime t := by
  simp only [compRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  have hdvd : d ∣ t := by
    obtain ⟨m, hm⟩ := hbit.1
    refine ⟨m + 2, ?_⟩
    rw [Nat.mul_add]
    omega
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def shiftCompRow (B M d : ℕ) : ℕ :=
  (repMask d (Nat.log 2 (B / d) + 1)) <<< (M % d)

theorem dvd_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d) (hx : x ≤ M)
    (h : (shiftCompRow B M d).testBit x = true) : d ∣ (M - x) := by
  simp only [shiftCompRow, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hle, hbit⟩ := h
  rw [testBit_repMask d (by omega)] at hbit
  simp only [decide_eq_true_eq] at hbit
  obtain ⟨q, hq⟩ := hbit.1
  refine ⟨M / d - q, ?_⟩
  have hdiv : d * (M / d) + M % d = M := Nat.div_add_mod M d
  have hle_q : q ≤ M / d := by
    have : d * q ≤ d * (M / d) := by omega
    exact Nat.le_of_mul_le_mul_left this (by omega)
  rw [Nat.mul_sub]
  omega

theorem not_prime_sub_of_testBit_shiftCompRow {B M d x : ℕ} (hd : 2 ≤ d)
    (hx : x + 2 * d ≤ M) (h : (shiftCompRow B M d).testBit x = true) :
    ¬ Nat.Prime (M - x) := by
  have hdvd := dvd_sub_of_testBit_shiftCompRow hd (by omega) h
  exact Nat.not_prime_of_dvd_of_lt hdvd hd (by omega)

def keep : List ℕ := [829, 1093, 2539, 3673, 4933, 29191, 29671, 37243, 50671, 56629, 58099, 60259, 72109, 75679, 91969, 110629, 126433]

def mask (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | t::ts => f t ||| mask f ts

theorem hit {f : ℕ → ℕ} {xs : List ℕ} {x : ℕ}
    (h : (mask f xs).testBit x = true) : ∃ t ∈ xs, (f t).testBit x = true := by
  induction xs with
  | nil => simp [mask] at h
  | cons t ts ih =>
    rw [mask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨a,ha,hb⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem _ ha,hb⟩

def Safe (z : ℕ) : Prop :=
  ∀ x : ℕ, 5 ≤ x → 2*x < 285632 → Nat.Prime x → Nat.Prime (285632-x) →
    UnitAt x → UnitAt (285632-x) → z.testBit x = true → x ∈ keep

theorem combine {z w : ℕ} (hz : Safe z) (hw : Safe w) : Safe (z ||| w) := by
  intro x h₁ h₂ h₃ h₄ h₅ h₆ ht
  rw [Nat.testBit_or, Bool.or_eq_true] at ht
  exact ht.elim (hz x h₁ h₂ h₃ h₄ h₅ h₆) (hw x h₁ h₂ h₃ h₄ h₅ h₆)

def row (j : ℕ) : ℕ :=
  let d := min j 535 + 2
  compRow 142816 d ||| shiftCompRow 142816 285632 d

theorem composite (ds : List ℕ) : Safe (mask row ds) := by
  intro x _ hx hp hq _ _ ht
  obtain ⟨j,_,hb⟩ := hit ht
  simp only [row, Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · exact (not_prime_of_testBit_compRow (by omega) hb hp).elim
  · exact (not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) hb hq).elim

def endpoint (t : ℕ) : ℕ := 2 ^ min t (285632-t)

theorem excluded {xs : List ℕ} (h : xs.all check = true) : Safe (mask endpoint xs) := by
  intro x hx _ _ _ hu hv ht
  obtain ⟨p,hp,hb⟩ := hit ht
  simp only [endpoint, Nat.testBit_two_pow, decide_eq_true_eq] at hb
  have hn := no_unit (List.all_eq_true.mp h p hp)
  rcases (show p = x ∨ p = 285632-x by omega) with he | he
  · exact (hn (he.symm ▸ hu)).elim
  · exact (hn (he.symm ▸ hv)).elim

theorem remaining : Safe ((2^5-1) ||| mask (fun t => 2^t) keep) := by
  intro x hx _ _ _ _ _ ht
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at ht
  rcases ht with ht | ht
  · omega
  obtain ⟨p,hp,hb⟩ := hit ht
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hb
  exact hb ▸ hp

def allBits : ℕ := 2^142816-1

theorem finish {z : ℕ} (hs : Safe z) (h : Nat.beq (z &&& allBits) allBits = true)
    {x : ℕ} (hx : 5 ≤ x) (hlt : 2*x < 285632) (hp : Nat.Prime x) (hq : Nat.Prime (285632-x))
    (hu : UnitAt x) (hv : UnitAt (285632-x)) : x ∈ keep := by
  apply hs x hx hlt hp hq hu hv
  rw [Nat.beq_eq] at h
  have hb := congrArg (fun z => Nat.testBit z x) h
  have he : allBits.testBit x = true := by
    rw [allBits, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  simpa only [Nat.testBit_and, he, Bool.and_true] using hb

def ds : List ℕ := [0, 1, 3, 5, 9, 11, 15, 17, 21, 27, 29, 35, 39, 41, 45, 51, 57, 59, 65, 69, 71, 77, 81, 87, 95, 99, 101, 105, 107, 111, 125, 129, 135, 137, 147, 149, 155, 161, 165, 171, 177, 179, 189, 191, 195, 197, 209, 221, 225, 227, 231, 237, 239, 249, 255, 261, 267, 269, 275, 279, 281, 291, 305, 309, 311, 315, 329, 335, 345, 347, 351, 357, 365, 371, 377, 381, 387, 395, 399, 407, 417, 419, 429, 431, 437, 441, 447, 455, 459, 461, 465, 477, 485, 489, 497, 501, 507, 519, 521]

def block0 : List ℕ := [285613, 285559, 285553, 285469, 285451, 285433, 285421, 285301, 285283, 285199, 285091, 285031, 284989, 284899, 284881, 284749, 284623, 284593, 284509, 284341]
theorem verified0 : Safe (mask endpoint block0) :=
  excluded (by decide +kernel)

def block1 : List ℕ := [284311, 284233, 284173, 284161, 284149, 1549, 284023, 283909, 283873, 1801, 283771, 283639, 2053, 283519, 283501, 283489, 283411, 2473, 2521, 282973]
theorem verified1 : Safe (mask endpoint block1) :=
  excluded (by decide +kernel)

def block2 : List ℕ := [282913, 282679, 282661, 3061, 282313, 282241, 3529, 3541, 3613, 282001, 281989, 281923, 281893, 3793, 281581, 281539, 4201, 281191, 280909, 4789]
theorem verified2 : Safe (mask endpoint block2) :=
  excluded (by decide +kernel)

def block3 : List ℕ := [4861, 280729, 4951, 4993, 5119, 280351, 5413, 5449, 280129, 280069, 280009, 5641, 279949, 279883, 5881, 279709, 5953, 279553, 279541, 6121]
theorem verified3 : Safe (mask endpoint block3) :=
  excluded (by decide +kernel)

def block4 : List ℕ := [279481, 6211, 6421, 278809, 6961, 7069, 7129, 7219, 7489, 7561, 278041, 278029, 277993, 7741, 7993, 8053, 277531, 8221, 8269, 8353]
theorem verified4 : Safe (mask endpoint block4) :=
  excluded (by decide +kernel)

def block5 : List ℕ := [8419, 277051, 277003, 276919, 276901, 8893, 276589, 276499, 9403, 276019, 9721, 9859, 10009, 275593, 10111, 10141, 275389, 275299, 10369, 10501]
theorem verified5 : Safe (mask endpoint block5) :=
  excluded (by decide +kernel)

def block6 : List ℕ := [274993, 274909, 274861, 10789, 274723, 274693, 11161, 11299, 11551, 11689, 11719, 11731, 273709, 273289, 12379, 12451, 273043, 12721, 272809, 272659]
theorem verified6 : Safe (mask endpoint block6) :=
  excluded (by decide +kernel)

def block7 : List ℕ := [13093, 272533, 13183, 13249, 272341, 13441, 271939, 13729, 271753, 271729, 14029, 271549, 271489, 271483, 271351, 271231, 271129, 14629, 14869, 270709]
theorem verified7 : Safe (mask endpoint block7) :=
  excluded (by decide +kernel)

def block8 : List ℕ := [270619, 15031, 15139, 15289, 15361, 15391, 270121, 15559, 15601, 15679, 15913, 15919, 15991, 16249, 16381, 269221, 16453, 269029, 16633, 16843]
theorem verified8 : Safe (mask endpoint block8) :=
  excluded (by decide +kernel)

def block9 : List ℕ := [268729, 17341, 268189, 17509, 268063, 17851, 17911, 17971, 267643, 18121, 18181, 18199, 267403, 267199, 267193, 267139, 18583, 266971, 266953, 18793]
theorem verified9 : Safe (mask endpoint block9) :=
  excluded (by decide +kernel)

def block10 : List ℕ := [18913, 19141, 266449, 19231, 19273, 266089, 19603, 19609, 265873, 19801, 19813, 19819, 20011, 20071, 265543, 20149, 20161, 265459, 20233, 20359]
theorem verified10 : Safe (mask endpoint block10) :=
  excluded (by decide +kernel)

def block11 : List ℕ := [20509, 265021, 20641, 264889, 21001, 264619, 264601, 21169, 264349, 264139, 21499, 21601, 21649, 263881, 21871, 22111, 263503, 263443, 22441, 22531]
theorem verified11 : Safe (mask endpoint block11) :=
  excluded (by decide +kernel)

def block12 : List ℕ := [22543, 22549, 262981, 262621, 23131, 23143, 262459, 23311, 23371, 23563, 23581, 23833, 23893, 261721, 261631, 24103, 24109, 261463, 261451, 24391]
theorem verified12 : Safe (mask endpoint block12) :=
  excluded (by decide +kernel)

def block13 : List ℕ := [24571, 260941, 24841, 260773, 24919, 25171, 25219, 260329, 260209, 25453, 25609, 260011, 25639, 25819, 25849, 25951, 259603, 26203, 259381, 26293]
theorem verified13 : Safe (mask endpoint block13) :=
  excluded (by decide +kernel)

def block14 : List ℕ := [26431, 26449, 26641, 258949, 258919, 26959, 258421, 27259, 27739, 27763, 27901, 27919, 257689, 27961, 28279, 28351, 28393, 257221, 28579, 28729]
theorem verified14 : Safe (mask endpoint block14) :=
  excluded (by decide +kernel)

def block15 : List ℕ := [28759, 28909, 28933, 29023, 29209, 29269, 29443, 29599, 256021, 255649, 30109, 255499, 255361, 30319, 30661, 30703, 254869, 30829, 30841, 254773]
theorem verified15 : Safe (mask endpoint block15) :=
  excluded (by decide +kernel)

def block16 : List ℕ := [254593, 31219, 31249, 254299, 254119, 31663, 31723, 31891, 31981, 32059, 32089, 32251, 253273, 32479, 32569, 32653, 32713, 32719, 32803, 32941]
theorem verified16 : Safe (mask endpoint block16) :=
  excluded (by decide +kernel)

def block17 : List ℕ := [33049, 33073, 33091, 252481, 33223, 33343, 33349, 33409, 252163, 252139, 33619, 251893, 33871, 33931, 34141, 34159, 34273, 34369, 34429, 251149]
theorem verified17 : Safe (mask endpoint block17) :=
  excluded (by decide +kernel)

def block18 : List ℕ := [34819, 250693, 35089, 35353, 250123, 249763, 35911, 36433, 36451, 36529, 248893, 36781, 36793, 36913, 36931, 37039, 37123, 37159, 37171, 37201]
theorem verified18 : Safe (mask endpoint block18) :=
  excluded (by decide +kernel)

def block19 : List ℕ := [37309, 37339, 37561, 37591, 37633, 247939, 37861, 247579, 38113, 38239, 38431, 38449, 38653, 38713, 38821, 38839, 38851, 38923, 246661, 39019]
theorem verified19 : Safe (mask endpoint block19) :=
  excluded (by decide +kernel)

def block20 : List ℕ := [39163, 39229, 39241, 39313, 39343, 39409, 39439, 39499, 39511, 39733, 39769, 39979, 40039, 40099, 245521, 40213, 245209, 40459, 40483, 40609]
theorem verified20 : Safe (mask endpoint block20) :=
  excluded (by decide +kernel)

def block21 : List ℕ := [40693, 40759, 40771, 244813, 40879, 40993, 41161, 41203, 41221, 41233, 41281, 41299, 41341, 41389, 41413, 41491, 41611, 41659, 41761, 243781]
theorem verified21 : Safe (mask endpoint block21) :=
  excluded (by decide +kernel)

def block22 : List ℕ := [41863, 243673, 42019, 42043, 42331, 42373, 42643, 42709, 242779, 42859, 42901, 42943, 43003, 43261, 43573, 241981, 43669, 241921, 43759, 43969]
theorem verified22 : Safe (mask endpoint block22) :=
  excluded (by decide +kernel)

def block23 : List ℕ := [44029, 44071, 44089, 44119, 44179, 44203, 44269, 44371, 44383, 44449, 44491, 241069, 44773, 44893, 45061, 45361, 45481, 45523, 45589, 45853]
theorem verified23 : Safe (mask endpoint block23) :=
  excluded (by decide +kernel)

def block24 : List ℕ := [45943, 46021, 46093, 46171, 46381, 46399, 46831, 46993, 47041, 47059, 47161, 47269, 47293, 47419, 47431, 47491, 47533, 47623, 47659, 47869]
theorem verified24 : Safe (mask endpoint block24) :=
  excluded (by decide +kernel)

def block25 : List ℕ := [48259, 48271, 48313, 48481, 48541, 48589, 48649, 236881, 48859, 236749, 236659, 48991, 49069, 49171, 49339, 49681, 49741, 235849, 49843, 235513]
theorem verified25 : Safe (mask endpoint block25) :=
  excluded (by decide +kernel)

def block26 : List ℕ := [235369, 50359, 50461, 50581, 50821, 50833, 51043, 51061, 51133, 51169, 51361, 51421, 51439, 51511, 233941, 51721, 51949, 51991, 52081, 52291]
theorem verified26 : Safe (mask endpoint block26) :=
  excluded (by decide +kernel)

def block27 : List ℕ := [52489, 52561, 52813, 232753, 52951, 52963, 52999, 53173, 53269, 53299, 53479, 53503, 53551, 53629, 53731, 53773, 53791, 53923, 54001, 54139]
theorem verified27 : Safe (mask endpoint block27) :=
  excluded (by decide +kernel)

def block28 : List ℕ := [231481, 54361, 54409, 54601, 54631, 54673, 230833, 54949, 54979, 55021, 230431, 55243, 55249, 55291, 55351, 55399, 55411, 229819, 55819, 55921]
theorem verified28 : Safe (mask endpoint block28) :=
  excluded (by decide +kernel)

def block29 : List ℕ := [55933, 229591, 56113, 56209, 56239, 56311, 229249, 56443, 229153, 56509, 56671, 56731, 56773, 56779, 57073, 57163, 57223, 57301, 228301, 57493]
theorem verified29 : Safe (mask endpoint block29) :=
  excluded (by decide +kernel)

def block30 : List ℕ := [57529, 57571, 58441, 58543, 227053, 58789, 58963, 59011, 226609, 59083, 226483, 226189, 59509, 59671, 225889, 59863, 60013, 225529, 60133, 60139]
theorem verified30 : Safe (mask endpoint block30) :=
  excluded (by decide +kernel)

def block31 : List ℕ := [60289, 60343, 60703, 224869, 60889, 61141, 61231, 224299, 61381, 61483, 61519, 61561, 61729, 61879, 223621, 223441, 62533, 62581, 222979, 62701]
theorem verified31 : Safe (mask endpoint block31) :=
  excluded (by decide +kernel)

def block32 : List ℕ := [62791, 62989, 63031, 63079, 63439, 63559, 222043, 221941, 63913, 64123, 64171, 221401, 64381, 64399, 64693, 220783, 220681, 64969, 65053, 65089]
theorem verified32 : Safe (mask endpoint block32) :=
  excluded (by decide +kernel)

def block33 : List ℕ := [65119, 220279, 219931, 65761, 65809, 65983, 219529, 66109, 66169, 66271, 219169, 66499, 66529, 66541, 66601, 66643, 218749, 218629, 67021, 67033]
theorem verified33 : Safe (mask endpoint block33) :=
  excluded (by decide +kernel)

def block34 : List ℕ := [67153, 67213, 218401, 67261, 67399, 67489, 67651, 67699, 67723, 67783, 217579, 68059, 68071, 68113, 217351, 68521, 68659, 68713, 216841, 216751]
theorem verified34 : Safe (mask endpoint block34) :=
  excluded (by decide +kernel)

def block35 : List ℕ := [69061, 69109, 216481, 69259, 69313, 69499, 69739, 70111, 70393, 70489, 214993, 214849, 70843, 70849, 70891, 214663, 70981, 71233, 71389, 71413]
theorem verified35 : Safe (mask endpoint block35) :=
  excluded (by decide +kernel)

def block36 : List ℕ := [71419, 71443, 71503, 214069, 214063, 71713, 71881, 71983, 72019, 72043, 72271, 72313, 72379, 72493, 72613, 212869, 212701, 212683, 73039, 73351]
theorem verified36 : Safe (mask endpoint block36) :=
  excluded (by decide +kernel)

def block37 : List ℕ := [73471, 73699, 73939, 73951, 74131, 74293, 74413, 74419, 74719, 210901, 210853, 74821, 74923, 75013, 75109, 75133, 75211, 75391, 210229, 75703]
theorem verified37 : Safe (mask endpoint block37) :=
  excluded (by decide +kernel)

def block38 : List ℕ := [75781, 75913, 75931, 76099, 209401, 76261, 76333, 76369, 76543, 209071, 209029, 76873, 77023, 77041, 77191, 77239, 77323, 77419, 208141, 208111]
theorem verified38 : Safe (mask endpoint block38) :=
  excluded (by decide +kernel)

def block39 : List ℕ := [77659, 77863, 207511, 78163, 78301, 78511, 78553, 207061, 78721, 206779, 79039, 206299, 206233, 79411, 79423, 79549, 79669, 79873, 79999, 80149]
theorem verified39 : Safe (mask endpoint block39) :=
  excluded (by decide +kernel)

def block40 : List ℕ := [80191, 80209, 80233, 205141, 80599, 204931, 204871, 80953, 81019, 81031, 81049, 204301, 81619, 81919, 81973, 82171, 82183, 82279, 203293, 82609]
theorem verified40 : Safe (mask endpoint block40) :=
  excluded (by decide +kernel)

def block41 : List ℕ := [82633, 82651, 82699, 82903, 82939, 202291, 202243, 83401, 83431, 202183, 201979, 84121, 84181, 84229, 84421, 201151, 84559, 84649, 84751, 84919]
theorem verified41 : Safe (mask endpoint block41) :=
  excluded (by decide +kernel)

def block42 : List ℕ := [84961, 85303, 85711, 85819, 199729, 86011, 86029, 86131, 86143, 86179, 199321, 86371, 86599, 198943, 86959, 87103, 87223, 198109, 87541, 87559]
theorem verified42 : Safe (mask endpoint block42) :=
  excluded (by decide +kernel)

def block43 : List ℕ := [87589, 197893, 197779, 197689, 87991, 88093, 197371, 88321, 197293, 88411, 88471, 88609, 88801, 88861, 88951, 196663, 89071, 196549, 89113, 89203]
theorem verified43 : Safe (mask endpoint block43) :=
  excluded (by decide +kernel)

def block44 : List ℕ := [196303, 89431, 196111, 196033, 89659, 89899, 89923, 90121, 90163, 195343, 195319, 90373, 90379, 90403, 195193, 90469, 195121, 90529, 90583, 90793]
theorem verified44 : Safe (mask endpoint block44) :=
  excluded (by decide +kernel)

def block45 : List ℕ := [90823, 91153, 91309, 91369, 194239, 91453, 194119, 91639, 91771, 91909, 92083, 92119, 92251, 92431, 193153, 92581, 92623, 92641, 92671, 92683]
theorem verified45 : Safe (mask endpoint block45) :=
  excluded (by decide +kernel)

def block46 : List ℕ := [192853, 92821, 93001, 93103, 93133, 93169, 93241, 93529, 93703, 94033, 94099, 94219, 191341, 94351, 94513, 94543, 191071, 94723, 94789, 190783]
theorem verified46 : Safe (mask endpoint block46) :=
  excluded (by decide +kernel)

def block47 : List ℕ := [94873, 94933, 94993, 94999, 95089, 95311, 95383, 95539, 95569, 95581, 95731, 189859, 95971, 95989, 96013, 96199, 189421, 96493, 96589, 188869]
theorem verified47 : Safe (mask endpoint block47) :=
  excluded (by decide +kernel)

def block48 : List ℕ := [188863, 96799, 96931, 96979, 97159, 97231, 97453, 97711, 97771, 97789, 98101, 187189, 187141, 98563, 98773, 186763, 186733, 98953, 99013, 99181]
theorem verified48 : Safe (mask endpoint block48) :=
  excluded (by decide +kernel)

def block49 : List ℕ := [99241, 99289, 99349, 186163, 99529, 185971, 99709, 99991, 185299, 185221, 185149, 100501, 184831, 184651, 184633, 101281, 184309, 101341, 184273, 101653]
theorem verified49 : Safe (mask endpoint block49) :=
  excluded (by decide +kernel)

def block50 : List ℕ := [101869, 183571, 183511, 102181, 183373, 183151, 182953, 182839, 102811, 102829, 102859, 102931, 103123, 103291, 103393, 103399, 103423, 182059, 182041, 103651]
theorem verified50 : Safe (mask endpoint block50) :=
  excluded (by decide +kernel)

def block51 : List ℕ := [103843, 181729, 103963, 103993, 104119, 104173, 104233, 104491, 104551, 104593, 180949, 104761, 104953, 105253, 105373, 105733, 179749, 179719, 105943, 179269]
theorem verified51 : Safe (mask endpoint block51) :=
  excluded (by decide +kernel)

def block52 : List ℕ := [106543, 106591, 178951, 106693, 106699, 106759, 178831, 106993, 107071, 107101, 178513, 107449, 107563, 107719, 107791, 177691, 108079, 177493, 177421, 108223]
theorem verified52 : Safe (mask endpoint block52) :=
  excluded (by decide +kernel)

def block53 : List ℕ := [108421, 177091, 108643, 108649, 176923, 108991, 109111, 176461, 109201, 176353, 109303, 109441, 109453, 109471, 176053, 109609, 109639, 109741, 175843, 109849]
theorem verified53 : Safe (mask endpoint block53) :=
  excluded (by decide +kernel)

def block54 : List ℕ := [109873, 175573, 175411, 175309, 110491, 110503, 110563, 174991, 110731, 111049, 111301, 174259, 111781, 111919, 173683, 111973, 112339, 112573, 172969, 172801]
theorem verified54 : Safe (mask endpoint block54) :=
  excluded (by decide +kernel)

def block55 : List ℕ := [172681, 172489, 113209, 172399, 172093, 113623, 113809, 113899, 114073, 171439, 114229, 114553, 114661, 114679, 170851, 170773, 170749, 115123, 115249, 115279]
theorem verified55 : Safe (mask endpoint block55) :=
  excluded (by decide +kernel)

def block56 : List ℕ := [170029, 115741, 115849, 169753, 116041, 116101, 169501, 116293, 169093, 116689, 168913, 168901, 116959, 116989, 117109, 117133, 168409, 168391, 168013, 167953]
theorem verified56 : Safe (mask endpoint block56) :=
  excluded (by decide +kernel)

def block57 : List ℕ := [167911, 167641, 167443, 167413, 167221, 118891, 119233, 119359, 166099, 166081, 166063, 119611, 119671, 119701, 165709, 119929, 120079, 165541, 120121, 165469]
theorem verified57 : Safe (mask endpoint block57) :=
  excluded (by decide +kernel)

def block58 : List ℕ := [165349, 120319, 120721, 164893, 120811, 164809, 164743, 121063, 164443, 164341, 121333, 121441, 121609, 121621, 163789, 122011, 122149, 163309, 163243, 163129]
theorem verified58 : Safe (mask endpoint block58) :=
  excluded (by decide +kernel)

def block59 : List ℕ := [122611, 162889, 122929, 162601, 123289, 123553, 123661, 161779, 123973, 161611, 161461, 161341, 124309, 124351, 161071, 160933, 124753, 124771, 124819, 124909]
theorem verified59 : Safe (mask endpoint block59) :=
  excluded (by decide +kernel)

def block60 : List ℕ := [124951, 124981, 160603, 125053, 160483, 125539, 125551, 125821, 159769, 125959, 126001, 126079, 126211, 159403, 159361, 158941, 126751, 127051, 158551, 127189]
theorem verified60 : Safe (mask endpoint block60) :=
  excluded (by decide +kernel)

def block61 : List ℕ := [158371, 127291, 158269, 158233, 158209, 157951, 127819, 128053, 128113, 157513, 128203, 157411, 128239, 157321, 157291, 128389, 128413, 128551, 128833, 128941]
theorem verified61 : Safe (mask endpoint block61) :=
  excluded (by decide +kernel)

def block62 : List ℕ := [129001, 156511, 156319, 129379, 129403, 129769, 129901, 155581, 130171, 155371, 155269, 130423, 130513, 130651, 154933, 130783, 154789, 154621, 154591, 131059]
theorem verified62 : Safe (mask endpoint block62) :=
  excluded (by decide +kernel)

def block63 : List ℕ := [154339, 131311, 131449, 154153, 131641, 153889, 153739, 131899, 132103, 132109, 132313, 132361, 132499, 132631, 152953, 132961, 152599, 133069, 152419, 133321]
theorem verified63 : Safe (mask endpoint block63) :=
  excluded (by decide +kernel)

def block64 : List ℕ := [133723, 133981, 151579, 134059, 151471, 151339, 134353, 134359, 151189, 134581, 150901, 150589, 135049, 135193, 135409, 135463, 135571, 149971, 135721, 135829]
theorem verified64 : Safe (mask endpoint block64) :=
  excluded (by decide +kernel)

def block65 : List ℕ := [149791, 136069, 149533, 136111, 136261, 136309, 136393, 149161, 136519, 136531, 149059, 149011, 148921, 148783, 136963, 148639, 148633, 148513, 137131, 137251]
theorem verified65 : Safe (mask endpoint block65) :=
  excluded (by decide +kernel)

def block66 : List ℕ := [148279, 148249, 137713, 138181, 138241, 138349, 138403, 138469, 138493, 147073, 146953, 146893, 146833, 146749, 138889, 146359, 146323, 139333, 146239, 139429]
theorem verified66 : Safe (mask endpoint block66) :=
  excluded (by decide +kernel)

def block67 : List ℕ := [146173, 139609, 139663, 145903, 139753, 139813, 139861, 139999, 140191, 140419, 145021, 140659, 144763, 141121, 141181, 144409, 141283, 141529, 144031, 144013]
theorem verified67 : Safe (mask endpoint block67) :=
  excluded (by decide +kernel)

def block68 : List ℕ := [141679, 143821, 143779, 143593, 143509, 142189, 143401, 142369, 142873]
theorem verified68 : Safe (mask endpoint block68) :=
  excluded (by decide +kernel)

def total : ℕ :=
  ((((((((2^5-1) ||| mask (fun t => 2^t) keep) ||| (mask row ds)) ||| ((mask endpoint block0) ||| (mask endpoint block1))) ||| (((mask endpoint block2) ||| (mask endpoint block3)) ||| ((mask endpoint block4) ||| (mask endpoint block5)))) ||| ((((mask endpoint block6) ||| (mask endpoint block7)) ||| ((mask endpoint block8) ||| (mask endpoint block9))) ||| (((mask endpoint block10) ||| (mask endpoint block11)) ||| ((mask endpoint block12) ||| ((mask endpoint block13) ||| (mask endpoint block14)))))) ||| (((((mask endpoint block15) ||| (mask endpoint block16)) ||| ((mask endpoint block17) ||| (mask endpoint block18))) ||| (((mask endpoint block19) ||| (mask endpoint block20)) ||| ((mask endpoint block21) ||| ((mask endpoint block22) ||| (mask endpoint block23))))) ||| ((((mask endpoint block24) ||| (mask endpoint block25)) ||| ((mask endpoint block26) ||| (mask endpoint block27))) ||| (((mask endpoint block28) ||| (mask endpoint block29)) ||| ((mask endpoint block30) ||| ((mask endpoint block31) ||| (mask endpoint block32))))))) ||| ((((((mask endpoint block33) ||| (mask endpoint block34)) ||| ((mask endpoint block35) ||| (mask endpoint block36))) ||| (((mask endpoint block37) ||| (mask endpoint block38)) ||| ((mask endpoint block39) ||| ((mask endpoint block40) ||| (mask endpoint block41))))) ||| ((((mask endpoint block42) ||| (mask endpoint block43)) ||| ((mask endpoint block44) ||| (mask endpoint block45))) ||| (((mask endpoint block46) ||| (mask endpoint block47)) ||| ((mask endpoint block48) ||| ((mask endpoint block49) ||| (mask endpoint block50)))))) ||| (((((mask endpoint block51) ||| (mask endpoint block52)) ||| ((mask endpoint block53) ||| (mask endpoint block54))) ||| (((mask endpoint block55) ||| (mask endpoint block56)) ||| ((mask endpoint block57) ||| ((mask endpoint block58) ||| (mask endpoint block59))))) ||| ((((mask endpoint block60) ||| (mask endpoint block61)) ||| ((mask endpoint block62) ||| (mask endpoint block63))) ||| (((mask endpoint block64) ||| (mask endpoint block65)) ||| ((mask endpoint block66) ||| ((mask endpoint block67) ||| (mask endpoint block68))))))))

theorem safety : Safe total :=
  (combine (combine (combine (combine (combine (combine remaining (composite ds)) (combine verified0 verified1)) (combine (combine verified2 verified3) (combine verified4 verified5))) (combine (combine (combine verified6 verified7) (combine verified8 verified9)) (combine (combine verified10 verified11) (combine verified12 (combine verified13 verified14))))) (combine (combine (combine (combine verified15 verified16) (combine verified17 verified18)) (combine (combine verified19 verified20) (combine verified21 (combine verified22 verified23)))) (combine (combine (combine verified24 verified25) (combine verified26 verified27)) (combine (combine verified28 verified29) (combine verified30 (combine verified31 verified32)))))) (combine (combine (combine (combine (combine verified33 verified34) (combine verified35 verified36)) (combine (combine verified37 verified38) (combine verified39 (combine verified40 verified41)))) (combine (combine (combine verified42 verified43) (combine verified44 verified45)) (combine (combine verified46 verified47) (combine verified48 (combine verified49 verified50))))) (combine (combine (combine (combine verified51 verified52) (combine verified53 verified54)) (combine (combine verified55 verified56) (combine verified57 (combine verified58 verified59)))) (combine (combine (combine verified60 verified61) (combine verified62 verified63)) (combine (combine verified64 verified65) (combine verified66 (combine verified67 verified68)))))))

theorem coverage : Nat.beq (total &&& allBits) allBits = true := by decide +kernel

end ShortUnits

open ShortUnits

theorem Conjectures.Cuts.Refutecfb85f61de4a1e86d3eb5578 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let U := fun p : ℕ => ∃ x y : ℕ, 0 < y ∧ x ≤ p^k ∧ x^2 = 1+p*y^2
      ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ p ∈ S,
        p ∈ P ∧ 2*p < n ∧ n-p ∈ P ∧ U p ∧ U (n-p)) := by
  intro h
  have hl : Nat.log 2 285632 = 18 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  obtain ⟨S,hS,hs⟩ := h 285632 (by omega) ⟨142816,rfl⟩
  rw [hl] at hS hs
  have hsub : S ⊆ keep.toFinset := by
    intro x hx
    obtain ⟨hp,ht,hq,hu,hv⟩ := hs x hx
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    exact List.mem_toFinset.mpr (finish safety coverage hp'.1 ht hp'.2 hq'.2 hu hv)
  have hle := (Finset.card_le_card hsub).trans keep.toFinset_card_le
  change S.card ≤ 17 at hle
  omega
