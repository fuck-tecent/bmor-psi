import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

namespace CubicPair

def collect (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i r => Nat.lor r (f i)) n

-- Bit i represents a putative first prime 6*i+1. The two masks run through
-- the coefficient classes forced by the residues of the two primes.
def left (c : ℕ) : ℕ :=
  collect (fun i =>
    let x := 2*i+1
    let off := (x+c+1) % 3 + 1
    let h := x^3+4*c^3
    let t := 6*x*c
    collect (fun j =>
      let y := 3*j+off
      let p := h+2*y^3-t*y
      (Nat.ble p 1169072).toNat <<< (p / 6)) 32) 60

def right (c : ℕ) : ℕ :=
  collect (fun i =>
    let u := 3*i+1
    let off := (u+c) % 2 + 1
    let h := u^3+9*c^3
    let t := 9*u*c
    collect (fun j =>
      let v := 2*j+off
      let q := h+3*v^3-t*v
      let p := 1169072-q
      (p % 2) <<< (p / 6)) 44) 42

def factor (n d : ℕ) : Prop := 2 ≤ d ∧ d < n ∧ n % d = 0

instance (n d : ℕ) : Decidable (factor n d) := by
  unfold factor
  infer_instance

-- Each entry gives a bit index and a proper divisor of one of the two terms.
-- Only entries with a valid divisor can contribute to the mask.
def marks : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i,d) :: l =>
    let p := 6*i+1
    if factor p d ∨ factor (1169072-p) d then
      ((1 : ℕ) <<< i) ||| marks l
    else marks l

theorem bitSingle (i : ℕ) : ((1 : ℕ) <<< i).testBit i = true := by
  simp [Nat.testBit_shiftLeft]

theorem unmarked (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hs : p+q = 1169072) (hr : p % 6 = 1) (l : List (ℕ × ℕ)) :
    (marks l).testBit (p / 6) = false := by
  induction l with
  | nil => simp [marks]
  | cons a l ih =>
    obtain ⟨i,d⟩ := a
    simp only [marks]
    split
    next h =>
      have hi : p / 6 ≠ i := by
        intro e
        have e₁ : 6*i+1 = p := by omega
        have e₂ : 1169072-p = q := by omega
        rw [e₁, e₂] at h
        rcases h with ⟨hd,hn,hm⟩ | ⟨hd,hn,hm⟩
        · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hn hp
        · exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero hm) hd hn hq
      rw [Nat.testBit_or, ih, Bool.or_false, Nat.testBit_shiftLeft]
      by_cases hlt : p / 6 < i
      · simp [show ¬ p / 6 ≥ i by omega]
      · have ht : 1 < 2 ^ (p / 6 - i) := Nat.one_lt_two_pow (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt ht]
        simp
    next => exact ih

def clear (c : ℕ) : Prop :=
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p+q = 1169072 → p % 6 = 1 →
    (left c &&& right c).testBit (p / 6) = false

theorem checkLayer (c : ℕ) (l : List (ℕ × ℕ)) (e : left c &&& right c = marks l) :
    clear c := by
  intro p q hp hq hs hr
  rw [e]
  exact unmarked p q hp hq hs hr l

theorem hit (f : ℕ → ℕ) {i n k : ℕ} (hi : i < n) (h : (f i).testBit k = true) :
    (collect f n).testBit k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (collect f n ||| f n).testBit k = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    by_cases e : i = n
    · exact Or.inr (e ▸ h)
    · exact Or.inl (ih (by omega))

-- Bound the cross term using squares, then bound the negative part of
-- each remaining cubic by its value at its positive stationary point.
theorem small (x y u v c : ℕ) (hc : c ≤ 20)
    (hl : x^3 + 2*y^3 + 4*c^3 ≤ 1169072 + 6*x*y*c)
    (hr : u^3 + 3*v^3 + 9*c^3 ≤ 1169072 + 9*u*v*c) :
    x < 120 ∧ y ≤ 96 ∧ u < 127 ∧ v ≤ 88 := by
  have hl' : x^3 + 2*y^3 ≤ 1169072 + 120*x*y := by
    nlinarith only [hl, Nat.mul_le_mul_left (6*x*y) hc, Nat.zero_le (4*c^3)]
  have hr' : u^3 + 3*v^3 ≤ 1169072 + 180*u*v := by
    nlinarith only [hr, Nat.mul_le_mul_left (9*u*v) hc, Nat.zero_le (9*c^3)]
  clear hl hr
  zify at hl' hr' ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! hx
    nlinarith only [hl', sq_nonneg ((x:ℤ) - 2*y),
      mul_nonneg (show 0 ≤ (x:ℤ)-120 by omega) (sq_nonneg (x:ℤ)),
      mul_nonneg (show 0 ≤ (y:ℤ)+20 by omega) (sq_nonneg ((y:ℤ)-40)),
      show (120:ℤ)^2 ≤ (x:ℤ)^2 by nlinarith]
  · by_contra! hy
    nlinarith only [hl', sq_nonneg ((x:ℤ) - y),
      mul_nonneg (show 0 ≤ (y:ℤ)-97 by omega) (sq_nonneg (y:ℤ)),
      mul_nonneg (show 0 ≤ (x:ℤ)+20 by omega) (sq_nonneg ((x:ℤ)-40)),
      show (97:ℤ)^2 ≤ (y:ℤ)^2 by nlinarith]
  · by_contra! hu
    nlinarith only [hr', sq_nonneg ((u:ℤ) - 2*v),
      mul_nonneg (show 0 ≤ (u:ℤ)-127 by omega) (sq_nonneg (u:ℤ)),
      mul_nonneg (show 0 ≤ (v:ℤ)+20 by omega) (sq_nonneg ((v:ℤ)-40)),
      show (127:ℤ)^2 ≤ (u:ℤ)^2 by nlinarith]
  · by_contra! hv
    nlinarith only [hr', sq_nonneg ((u:ℤ) - v),
      mul_nonneg (show 0 ≤ (v:ℤ)-89 by omega) (sq_nonneg (v:ℤ)),
      mul_nonneg (show 0 ≤ (u:ℤ)+30 by omega) (sq_nonneg ((u:ℤ)-60)),
      show (89:ℤ)^2 ≤ (v:ℤ)^2 by nlinarith]

theorem residues (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hs : p+q = 1169072) : p % 6 = 1 ∧ q % 6 = 1 := by
  have ht : ¬ Nat.Prime 1169069 :=
    Nat.not_prime_of_dvd_of_lt (m := 11) (Nat.dvd_of_mod_eq_zero rfl) (by omega) (by omega)
  have h : ∀ a b : ℕ, Nat.Prime a → Nat.Prime b → a+b = 1169072 → a % 3 ≠ 0 := by
    intro a b ha hb e e3
    have e' := ha.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero e3)
    exact ht ((show b = 1169069 by omega) ▸ hb)
  have h₁ := h p q hp hq hs
  have h₂ := h q p hq hp (by omega)
  have h₃ := hp.eq_two_or_odd
  have h₄ := hq.eq_two_or_odd
  have oddp : p % 2 = 1 := by omega
  have oddq : q % 2 = 1 := by omega
  have p3 : p % 3 = 1 := by omega
  have q3 : q % 3 = 1 := by omega
  have six : ∀ a : ℕ, a % 2 = 1 → a % 3 = 1 → a % 6 = 1 := by
    intro a ha hb
    rw [← Nat.mod_mod_of_dvd a (show 2 ∣ 6 from ⟨3,rfl⟩)] at ha
    rw [← Nat.mod_mod_of_dvd a (show 3 ∣ 6 from ⟨2,rfl⟩)] at hb
    omega
  exact ⟨six p oddp p3, six q oddq q3⟩

theorem cube3 (n : ℕ) : n^3 % 3 = n % 3 := by
  rw [Nat.pow_mod]
  have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases this with h | h | h <;> rw [h]

theorem cube2 (n : ℕ) : n^3 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h]

theorem parity (u v c : ℕ) (hpos : 0 < v) (h : (u^3 + 3*v^3 + 9*c^3) % 2 = (1+9*u*v*c) % 2) :
    (v-1) % 2 = (u+c) % 2 := by
  have a := cube2 u
  have b := cube2 v
  have d := cube2 c
  rw [show 9*u*v*c = 9*(u*v*c) by ring] at h
  have e : (u*v*c) % 2 = ((u % 2 * (v % 2)) % 2 * (c % 2)) % 2 := by
    rw [Nat.mul_mod (u*v) c, Nat.mul_mod u v]
  rcases Nat.mod_two_eq_zero_or_one u with hu|hu <;>
    rcases Nat.mod_two_eq_zero_or_one v with hv|hv <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc|hc <;>
    rw [hu,hv,hc] at e <;> norm_num at e <;> omega

theorem coversLeft (x y c p : ℕ) (hx : x < 120) (hy : y ≤ 96) (hy0 : 0 < y)
    (hp : p % 6 = 1) (hb : p ≤ 1169072)
    (he : x^3 + 2*y^3 + 4*c^3 = p + 6*x*y*c) :
    (left c).testBit (p / 6) = true := by
  have e : x^3 + 2*y^3 + 4*c^3 = p + 6*(x*y*c) := by rw [he]; ring
  have h2 := cube2 x
  have h3 := cube3 x
  have h4 := cube3 y
  have h5 := cube3 c
  have hp2 : p % 2 = 1 := by rw [← Nat.mod_mod_of_dvd p (show 2 ∣ 6 from ⟨3,rfl⟩), hp]
  have hp3 : p % 3 = 1 := by rw [← Nat.mod_mod_of_dvd p (show 3 ∣ 6 from ⟨2,rfl⟩), hp]
  have ex : 2*(x / 2)+1 = x := by omega
  have ey : 3*((y-1) / 3)+((x+c+1) % 3+1) = y := by omega
  unfold left
  refine hit _ (i := x / 2) (by omega) ?_
  dsimp only
  rw [ex]
  refine hit _ (i := (y-1) / 3) (by omega) ?_
  have ep : x^3+4*c^3+2*y^3-6*x*c*y = p := by
    rw [show 6*x*c*y = 6*x*y*c by ring]
    omega
  rw [ey, ep, Nat.ble_eq.mpr hb]
  exact bitSingle _

theorem coversRight (u v c p q : ℕ) (hu : u < 127) (hv : v ≤ 88) (hv0 : 0 < v)
    (hp : p % 6 = 1) (hq : q % 6 = 1) (hs : p+q = 1169072)
    (he : u^3 + 3*v^3 + 9*c^3 = q + 9*u*v*c) :
    (right c).testBit (p / 6) = true := by
  have h2 : q % 2 = 1 := by rw [← Nat.mod_mod_of_dvd q (show 2 ∣ 6 from ⟨3,rfl⟩), hq]
  have h3 : q % 3 = 1 := by rw [← Nat.mod_mod_of_dvd q (show 3 ∣ 6 from ⟨2,rfl⟩), hq]
  have hu3 := cube3 u
  have e : u^3 + 3*v^3 + 9*c^3 = q + 9*(u*v*c) := by rw [he]; ring
  have eu : 3*(u / 3)+1 = u := by omega
  have hv2 := parity u v c hv0 (by rw [he]; omega)
  have ev : 2*((v-1) / 2)+((u+c) % 2+1) = v := by omega
  unfold right
  refine hit _ (i := u / 3) (by omega) ?_
  dsimp only
  rw [eu]
  refine hit _ (i := (v-1) / 2) (by omega) ?_
  have eq : u^3+9*c^3+3*v^3-9*u*c*v = q := by
    rw [show 9*u*c*v = 9*u*v*c by ring]
    omega
  have hp2 : p % 2 = 1 := by rw [← Nat.mod_mod_of_dvd p (show 2 ∣ 6 from ⟨3,rfl⟩), hp]
  rw [ev, eq, show 1169072-q = p by omega, hp2]
  exact bitSingle _

theorem layer1 : clear 1 :=
  checkLayer 1 [(56621, 5), (190977, 107), (193515, 23)] rfl

theorem layer2 : clear 2 :=
  checkLayer 2 [(27517, 17), (35137, 23), (45329, 5), (163280, 197)] rfl

theorem layer3 : clear 3 :=
  checkLayer 3 [(1594, 5), (97648, 173), (188494, 5)] rfl

theorem layer4 : clear 4 :=
  checkLayer 4 [(4454, 5), (177797, 109), (178848, 53)] rfl

theorem layer5 : clear 5 :=
  checkLayer 5 [(12679, 5), (134083, 47)] rfl

theorem layer6 : clear 6 :=
  checkLayer 6 [(10596, 5), (55869, 5), (59538, 389), (100483, 11), (110079, 5), (145954, 5), (160480, 157), (163005, 73), (175017, 43), (175569, 5), (194241, 5)] rfl

theorem layer7 : clear 7 :=
  checkLayer 7 [(51048, 17), (100464, 5), (180266, 11)] rfl

theorem layer8 : clear 8 :=
  checkLayer 8 [(3059, 5), (8162, 857), (20144, 5), (33131, 137), (129194, 5), (130364, 5), (140966, 173), (148694, 5), (189124, 5)] rfl

theorem layer9 : clear 9 :=
  checkLayer 9 [(7837, 59), (90615, 157), (108391, 5), (150679, 5), (190617, 11)] rfl

theorem layer10 : clear 10 :=
  checkLayer 10 [(5801, 5), (25515, 29), (106164, 5), (117014, 5), (189206, 5)] rfl

theorem layer11 : clear 11 :=
  checkLayer 11 [(634, 5), (46504, 5), (156070, 311), (183166, 107)] rfl

theorem layer12 : clear 12 :=
  checkLayer 12 [(5274, 5), (11856, 11), (44322, 101), (52252, 23), (102690, 179), (149649, 5), (187702, 11)] rfl

theorem layer13 : clear 13 :=
  checkLayer 13 [(7571, 5), (61731, 5), (131219, 5), (157677, 47), (163959, 5), (177755, 41), (182247, 683), (186321, 83)] rfl

theorem layer14 : clear 14 :=
  checkLayer 14 [(31339, 5), (110891, 29), (150733, 17), (189814, 5)] rfl

theorem layer15 : clear 15 :=
  checkLayer 15 [(2028, 43), (23952, 137), (43104, 5), (44502, 137), (154164, 5)] rfl

theorem layer16 : clear 16 :=
  checkLayer 16 [(31136, 127), (41163, 23), (56595, 43), (77234, 5), (98774, 5), (116450, 11), (125286, 5), (134414, 5), (192845, 17), (194225, 11)] rfl

theorem layer17 : clear 17 :=
  checkLayer 17 [(86987, 61)] rfl

theorem layer18 : clear 18 :=
  checkLayer 18 [(1417, 11), (2331, 71), (14826, 11), (45049, 5), (77199, 5), (92626, 311), (96721, 11), (129351, 43), (170119, 5), (182166, 5)] rfl

theorem layer19 : clear 19 :=
  checkLayer 19 [(16098, 113), (48482, 191), (54266, 5), (117576, 197), (189774, 5)] rfl

theorem layer20 : clear 20 :=
  checkLayer 20 [(38575, 11), (81329, 5), (113344, 5), (116525, 311)] rfl

theorem allClear (c : ℕ) (h : 0 < c) (hc : c ≤ 20) : clear c := by
  have e : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 ∨ c = 16 ∨ c = 17 ∨ c = 18 ∨ c = 19 ∨ c = 20 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact layer1
  · exact layer2
  · exact layer3
  · exact layer4
  · exact layer5
  · exact layer6
  · exact layer7
  · exact layer8
  · exact layer9
  · exact layer10
  · exact layer11
  · exact layer12
  · exact layer13
  · exact layer14
  · exact layer15
  · exact layer16
  · exact layer17
  · exact layer18
  · exact layer19
  · exact layer20

theorem contradictionAt (x y u v c p q : ℕ) (hy : 0 < y) (hv : 0 < v) (_hc : 0 < c)
    (hc' : c ≤ 20) (hp : Nat.Prime p) (hq : Nat.Prime q) (hs : p+q = 1169072)
    (hl : x^3 + 2*y^3 + 4*c^3 - 6*x*y*c = p)
    (hr : u^3 + 3*v^3 + 9*c^3 - 9*u*v*c = q) (h : clear c) : False := by
  have hp' := hp.two_le
  have hq' := hq.two_le
  have el : x^3 + 2*y^3 + 4*c^3 = p + 6*x*y*c := by omega
  have er : u^3 + 3*v^3 + 9*c^3 = q + 9*u*v*c := by omega
  obtain ⟨hx,hy',hu,hv'⟩ := small x y u v c hc' (by omega) (by omega)
  obtain ⟨rp,rq⟩ := residues p q hp hq hs
  have l := coversLeft x y c p hx hy' hy rp (by omega) el
  have r := coversRight u v c p q hu hv' hv rp rq hs er
  have b := h p q hp hq hs rp
  rw [Nat.testBit_and, l, r] at b
  contradiction

end CubicPair

open CubicPair

theorem Conjectures.Cuts.Refute5f6f2691b765ed988f68af96 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let F := fun d a b c : ℕ => a^3+d*b^3+d^2*c^3-3*d*a*b*c
        ∃ x y u v c : ℕ, 0<x ∧ 0<y ∧ 0<u ∧ 0<v ∧ 0<c ∧ c≤k ∧
          x^3≤64*N ∧ y^3≤64*N ∧ u^3≤64*N ∧ v^3≤64*N ∧
          Nat.Prime (F 2 x y c) ∧ Nat.Prime (F 3 u v c) ∧ F 2 x y c + F 3 u v c = n) := by
  intro h
  obtain ⟨x,y,u,v,c,_,hy,_,hv,hc,hc',_,_,_,_,hp,hq,hs⟩ :=
    h 20 (by omega) 1169072 (by omega) (by omega) ⟨584536,rfl⟩
  exact contradictionAt x y u v c _ _ hy hv hc hc' hp hq hs rfl rfl (allClear c hc hc')
