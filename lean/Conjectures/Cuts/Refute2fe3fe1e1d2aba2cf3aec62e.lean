import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat

namespace Kepler
def f (x : ℕ) := Nat.sqrt (x^3*929206^4)

theorem tangent (b x : ℕ) :
    3*x*f b ≤ b*f b + 2*b*(f x+1) := by
  by_cases h : 3*x ≤ b
  · exact le_trans (Nat.mul_le_mul_right _ h) (Nat.le_add_right _ _)
  let z := 3*x-b
  have hz : z+b=3*x := by unfold z; omega
  have poly : z^2*b ≤ 4*x^3 := by
    have hh : (z:ℤ)+b=3*x := by omega
    have hp : (z:ℤ)^2*b ≤ 4*x^3 := by
      nlinarith only [mul_nonneg (sq_nonneg ((x:ℤ)-b)) (show (0:ℤ) ≤ 4*x-b by omega), congrArg (fun u : ℤ => u^2*b) hh, congrArg (fun u : ℤ => 2*u*b^2) hh]
    exact_mod_cast hp
  have hh : (z*f b)^2 ≤ (2*b*(f x+1))^2 := by
    calc
      _ = z^2 * f b^2 := by ring
      _ ≤ z^2 * (b^3*929206^4) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
      _ = (z^2*b)*(b^2*929206^4) := by ring
      _ ≤ (4*x^3)*(b^2*929206^4) := Nat.mul_le_mul_right _ poly
      _ = (2*b)^2*(x^3*929206^4) := by ring
      _ ≤ (2*b)^2*(f x+1)^2 := Nat.mul_le_mul_left _ (Nat.le_of_lt (Nat.lt_succ_sqrt' _))
      _ = _ := by ring
  have h1 : z*f b ≤ 2*b*(f x+1) := by exact le_of_not_gt (fun q => (not_lt_of_ge hh) (Nat.pow_lt_pow_left q (by decide)))
  rw [← hz, Nat.add_mul]
  omega

theorem lower (x y s : ℕ) (hx : 0 < x) (h : x ≤ y)
    (hs : s^2 ≤ x*929206^4) :
    2*f x + 3*s*(y-x) ≤ 2*f y+2 := by
  have hf : x*s ≤ f x := Nat.le_sqrt'.2 (by
    rw [mul_pow]; nlinarith only [Nat.mul_le_mul_left (x^2) hs])
  apply Nat.le_of_mul_le_mul_left _ hx
  have he : y-x+x=y := by omega
  have ht := tangent x y
  nth_rw 1 [← he] at ht
  nlinarith only [ht, Nat.mul_le_mul_left (y-x) hf]

theorem upper (x y s : ℕ) (hy : 0 < y) (h : x ≤ y)
    (hs : y*929206^4 ≤ s^2) :
    2*f y ≤ 2*f x+2+3*s*(y-x) := by
  have hf : f y ≤ y*s := by
    have hh : f y^2 ≤ (y*s)^2 := by
      unfold f
      nlinarith only [Nat.sqrt_le' (y^3*929206^4), Nat.mul_le_mul_left (y^2) hs]
    exact le_of_not_gt (fun q => (not_lt_of_ge hh) (Nat.pow_lt_pow_left q (by decide)))
  apply Nat.le_of_mul_le_mul_left _ hy
  have he : y-x+x=y := by omega
  have ht := tangent y x
  nlinarith only [ht, Nat.mul_le_mul_left (y-x) hf, congrArg (fun u => u*f y) he]
end Kepler






namespace FastBitmaskSieve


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
  (repMask d (B)) <<< (2 * d)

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
  (repMask d (B)) <<< (M % d)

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



def mark (l g : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (a,k)::as =>
    let d := a % 1000 + 2
    (compRow k d >>> l) ||| (compRow k d >>> (l+g)) |||
      shiftCompRow k (929206-l) d ||| shiftCompRow k (929212-l-g) d ||| mark l g as

theorem exclude (l g i : ℕ) (hi : l+g+i ≤ 310000)
    (ha : Nat.Prime (l+i)) (hb : Nat.Prime (l+g+i))
    (hc : Nat.Prime (929206-l-i)) (hd : Nat.Prime (929212-l-g-i))
    (as : List (ℕ × ℕ)) : (mark l g as).testBit i = false := by
  induction as with
  | nil => simp [mark]
  | cons a as ih =>
    obtain ⟨u,k⟩ := a
    have h : 2 ≤ u % 1000 + 2 := by omega
    by_contra! hn
    simp only [mark, Nat.testBit_or, Nat.testBit_shiftRight, ih, Bool.or_false,
      Bool.or_eq_true, Bool.not_eq_false] at hn
    rcases hn with ((h1|h2)|h3)|h4
    · exact not_prime_of_testBit_compRow h h1 ha
    · exact not_prime_of_testBit_compRow h h2 hb
    · exact not_prime_sub_of_testBit_shiftCompRow h (by omega) h3 hc
    · exact not_prime_sub_of_testBit_shiftCompRow h (by omega) h4 hd


def allMarks (l g : ℕ) : List (List (ℕ × ℕ)) → ℕ
  | [] => 0
  | a::as => mark l g a ||| allMarks l g as

theorem excludeAll (l g i : ℕ) (hi : l+g+i ≤ 310000)
    (ha : Nat.Prime (l+i)) (hb : Nat.Prime (l+g+i))
    (hc : Nat.Prime (929206-l-i)) (hd : Nat.Prime (929212-l-g-i))
    (as : List (List (ℕ × ℕ))) : (allMarks l g as).testBit i = false := by
  induction as with
  | nil => simp [allMarks]
  | cons a as ih => rw [allMarks, Nat.testBit_or, exclude l g i hi ha hb hc hd, ih]; rfl

def ds : List (List (ℕ × ℕ)) := [
[(0, 18), (1, 17), (3, 16), (5, 16), (9, 15), (11, 15), (15, 15), (17, 14), (21, 14), (27, 14), (29, 14), (35, 14), (39, 13), (41, 13)],
[(45, 13), (51, 13), (57, 13), (59, 13), (65, 13), (69, 13), (71, 13), (77, 12), (81, 12), (87, 12), (95, 12), (99, 12), (101, 12), (105, 12)],
[(107, 12), (111, 12), (125, 12), (129, 12), (135, 12), (137, 12), (147, 12), (149, 12), (155, 11), (161, 11), (165, 11), (171, 11), (177, 11), (179, 11)],
[(189, 11), (191, 11), (195, 11), (197, 11), (209, 11), (221, 11), (225, 11), (227, 11), (231, 11), (237, 11), (239, 11), (249, 11), (255, 11), (261, 11)],
[(267, 11), (269, 11), (275, 11), (279, 11), (281, 11), (291, 11), (305, 10), (309, 10), (311, 10), (315, 10), (329, 10), (335, 10), (345, 10), (347, 10)],
[(351, 10), (357, 10), (365, 10), (371, 10), (377, 10), (381, 10), (387, 10), (395, 10), (399, 10), (407, 10), (417, 10), (419, 10), (429, 10), (431, 10)],
[(437, 10), (441, 10), (447, 10), (455, 10), (459, 10), (461, 10), (465, 10), (477, 10), (485, 10), (489, 10), (497, 10), (501, 10), (507, 10), (519, 10)],
[(521, 10), (539, 10), (545, 10), (555, 10), (561, 10), (567, 10), (569, 10), (575, 10), (585, 10), (591, 10), (597, 10), (599, 10), (605, 9), (611, 9)],
[(615, 9), (617, 9), (629, 9), (639, 9), (641, 9), (645, 9), (651, 9), (657, 9), (659, 9), (671, 9), (675, 9), (681, 9), (689, 9), (699, 9)],
[(707, 9), (717, 9), (725, 9), (731, 9), (737, 9), (741, 9), (749, 9), (755, 9), (759, 9), (767, 9), (771, 9), (785, 9), (795, 9), (807, 9)],
[(809, 9), (819, 9), (821, 9), (825, 9), (827, 9), (837, 9), (851, 9), (855, 9), (857, 9), (861, 9), (875, 9), (879, 9), (881, 9), (885, 9)],
[(905, 9), (909, 9), (917, 9), (927, 9), (935, 9), (939, 9), (945, 9), (951, 9), (965, 9)]]
theorem cert12 : allMarks 175533 12 ds % (1 <<< 20823) = (1 <<< 20823)-1 := by rfl

theorem reject12 (p : ℕ) (hl : 175533 ≤ p) (hu : p ≤ 196355)
    (ha : Nat.Prime p) (hb : Nat.Prime (p+12))
    (hc : Nat.Prime (929206-p)) (hd : Nat.Prime (929212-(p+12))) : False := by
  have h := excludeAll 175533 12 (p-175533) (by omega)
    (by convert ha using 1; omega) (by convert hb using 1; omega)
    (by convert hc using 1; omega) (by convert hd using 1; omega) ds
  have e := congrArg (fun z : ℕ => z.testBit (p-175533)) cert12
  change Nat.testBit (_ % _) _ = Nat.testBit _ _ at e
  simp only [Nat.shiftLeft_eq, one_mul] at e
  rw [Nat.testBit_mod_two_pow, h, Nat.testBit_two_pow_sub_one, Bool.and_false] at e
  have hi : p-175533 < 20823 := by omega
  simp [hi] at e

theorem cert18 : allMarks 278471 18 ds % (1 <<< 14914) = (1 <<< 14914)-1 := by rfl

theorem reject18 (p : ℕ) (hl : 278471 ≤ p) (hu : p ≤ 293384)
    (ha : Nat.Prime p) (hb : Nat.Prime (p+18))
    (hc : Nat.Prime (929206-p)) (hd : Nat.Prime (929212-(p+18))) : False := by
  have h := excludeAll 278471 18 (p-278471) (by omega)
    (by convert ha using 1; omega) (by convert hb using 1; omega)
    (by convert hc using 1; omega) (by convert hd using 1; omega) ds
  have e := congrArg (fun z : ℕ => z.testBit (p-278471)) cert18
  change Nat.testBit (_ % _) _ = Nat.testBit _ _ at e
  simp only [Nat.shiftLeft_eq, one_mul] at e
  rw [Nat.testBit_mod_two_pow, h, Nat.testBit_two_pow_sub_one, Bool.and_false] at e
  have hi : p-278471 < 14914 := by omega
  simp [hi] at e

end FastBitmaskSieve

open Kepler FastBitmaskSieve

private theorem residue (x y : ℕ) (hx : 5 ≤ x) (hy : 5 ≤ y)
    (px : Nat.Prime x) (py : Nat.Prime y) (h : (x+y) % 3 = 1) : x % 6 = 5 := by
  have a : ¬ 2 ∣ x := fun e => Nat.not_prime_of_dvd_of_lt e (by omega) (by omega) px
  have b : ¬ 3 ∣ x := fun e => Nat.not_prime_of_dvd_of_lt e (by omega) (by omega) px
  have c : ¬ 3 ∣ y := fun e => Nat.not_prime_of_dvd_of_lt e (by omega) (by omega) py
  have q : x % 3 = 2 := by omega
  have z : x % 6 = 2 ∨ x % 6 = 5 := by omega
  rcases z with z | z <;> omega

private theorem apart (p r : ℕ) (hp : 5 ≤ p) (hr : 5 ≤ r)
    (lp : 3*p < 929206) (lr : 3*r < 929206)
    (a : Nat.Prime p) (b : Nat.Prime r)
    (c : Nat.Prime (929206-p)) (d : Nat.Prime (929212-r))
    (ne : 929206-p ≠ 929212-r)
    (h : Nat.dist (f p + f (929206-p)) (f r + f (929212-r)) ≤ 233459960454244) : False := by
  unfold Nat.dist at h
  by_cases e1 : r ≤ p
  · have h0 : True := trivial
    have ha := upper r p 480529277793467 (by omega) (by omega) (by omega)
    have hb := lower (929206-p) (929212-r) 679569924755456 (by omega) (by omega) (by omega)
    omega
  by_cases e0 : p+24 ≤ r
  · have h0 : True := trivial
    have ha := upper p r 480529277793467 (by omega) (by omega) (by omega)
    have hb := lower (929212-r) (929206-p) 679569924755456 (by omega) (by omega) (by omega)
    omega

  have mp := residue p (929206-p) hp (by omega) a c (by omega)
  have mr := residue r (929212-r) hr (by omega) b d (by omega)
  have cases : r = p+12 ∨ r = p+18 := by omega
  rcases cases with eq | eq
  · subst r
    by_cases t1 : p < 175533
    · have ha := upper p (p+12) 361757052011555 (by omega) (by omega) (by omega)
      have hb := lower (929212-(p+12)) (929206-p) 749573197074580 (by omega) (by omega) (by omega)
      omega
    by_cases t0 : 196355 < p
    · have ha := lower p (p+12) 382600998481608 (by omega) (by omega) (by omega)
      have hb := upper (929212-(p+12)) (929206-p) 739148256718315 (by omega) (by omega) (by omega)
      omega
    exact reject12 p (by omega) (by omega) a b c d
  · subst r
    by_cases t1 : p < 278471
    · have ha := upper p (p+18) 455645676769686 (by omega) (by omega) (by omega)
      have hb := lower (929212-(p+18)) (929206-p) 696502088793561 (by omega) (by omega) (by omega)
      omega
    by_cases t0 : 293384 < p
    · have ha := lower p (p+18) 467673717265737 (by omega) (by omega) (by omega)
      have hb := upper (929212-(p+18)) (929206-p) 688480183903426 (by omega) (by omega) (by omega)
      omega
    exact reject18 p (by omega) (by omega) a b c d

theorem Conjectures.Cuts.Refute2fe3fe1e1d2aba2cf3aec62e : ¬ (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let F := fun p : ℕ => Nat.sqrt (p^3*n^4)
      ∃ p ∈ P, ∃ r ∈ P, 3*p<n ∧ 3*r<n ∧ n-p ∈ P ∧ n+6-r ∈ P ∧
        p ≠ r ∧ n-p ≠ n+6-r ∧
        (Nat.dist (F p + F (n-p)) (F r + F (n+6-r)) + 2)^2 * n ≤ 4*k^8*n^4) := by
  intro H
  obtain ⟨p,hp,r,hr,lp,lr,hq,hs,_,ne,h⟩ := H 929206 (by omega) ⟨464603,rfl⟩
  simp only [Finset.mem_filter] at hp hr hq hs
  apply apart p r hp.2.1 hr.2.1 lp lr hp.2.2 hr.2.2 hq.2.2 hs.2.2 ne
  change (Nat.dist (f p + f (929206-p)) (f r + f (929212-r)) + 2)^2 * 929206 ≤
    4*19^8*929206^4 at h
  by_contra! hn
  have hh := Nat.mul_le_mul_right 929206 (Nat.pow_le_pow_left
    (show 233459960454247 ≤ Nat.dist (f p + f (929206-p)) (f r + f (929212-r)) + 2 by omega) 2)
  omega
