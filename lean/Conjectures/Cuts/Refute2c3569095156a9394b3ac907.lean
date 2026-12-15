import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat

namespace EdgeCert

def fs (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i s => Nat.add s (f i))
def fac : ℕ → ℕ := Nat.rec 1 (fun i s => Nat.mul (Nat.succ i) s)
def ch (n j : ℕ) : ℕ := Nat.div (fac n) (Nat.mul (fac j) (fac (Nat.sub n j)))
def mot (n : ℕ) : ℕ := fs (fun j => Nat.mul (ch n (Nat.mul 2 j)) (Nat.div (ch (Nat.mul 2 j) j) (Nat.succ j))) (Nat.succ (Nat.div n 2))
def mass (r : ℕ) : ℕ := Nat.mul (mot r) (mot (Nat.sub 398 r))
def left (n : ℕ) : ℕ := fs (fun r => Nat.mul (Nat.sub 399 r) (mass r)) n
def cnt (mask r : ℕ) : ℕ := fs (fun s => Nat.sub 1 (Nat.mod (Nat.shiftRight mask (Nat.add (Nat.mul (Nat.succ r) (Nat.succ s)) 2)) 2)) (Nat.sub 399 r)
def right (mask n : ℕ) : ℕ := fs (fun r => Nat.mul (cnt mask r) (mass r)) n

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


def mark (x : ℕ) : ℕ :=
  let d := x % 1040 + 2
  let k := x / 1040
  compRow k d ||| shiftCompRow k 1077422 d

def sieve (l : List ℕ) : ℕ := l.foldr (fun x a => mark x ||| a) 0

theorem clear (l : List ℕ) (t : ℕ) (ht : t ≤ 160002)
    (hp : t.Prime) (hq : Nat.Prime (1077422-t)) :
    (sieve l).testBit t = false := by
  induction l with
  | nil => simp [sieve]
  | cons x l ih =>
    change (mark x ||| sieve l).testBit t = false
    rw [Nat.testBit_or, ih, Bool.or_false]
    by_contra h
    have h' : (mark x).testBit t = true := Bool.eq_true_of_not_eq_false h
    simp only [mark, Nat.testBit_or, Bool.or_eq_true] at h'
    rcases h' with h₁ | h₂
    · exact not_prime_of_testBit_compRow (by omega) h₁ hp
    · exact not_prime_sub_of_testBit_shiftCompRow (by omega) (by omega) h₂ hq

def divs : List ℕ :=
  [15600, 14561, 13523, 13525, 12489, 12491, 12495, 12497, 11461, 11467, 11469, 11475,
   10439, 10441, 10445, 10451, 10457, 10459, 10465, 10469, 10471, 9437, 9441, 9447,
   9455, 9459, 9461, 9465, 9467, 9471, 9485, 9489, 9495, 9497, 9507, 9509,
   8475, 8481, 8485, 8491, 8497, 8499, 8509, 8511, 8515, 8517, 8529, 8541,
   8545, 8547, 8551, 8557, 8559, 8569, 8575, 8581, 8587, 8589, 8595, 8599,
   8601, 8611, 8625, 8629, 7591, 7595, 7609, 7615, 7625, 7627, 7631, 7637,
   7645, 7651, 7657, 7661, 7667, 7675, 7679, 7687, 7697, 7699, 7709, 7711,
   7717, 7721, 7727, 7735, 7739, 7741, 7745, 7757, 7765, 7769, 7777, 7781,
   7787, 7799, 7801, 7819, 7825, 7835, 7841, 7847, 7849, 7855, 7865, 7871,
   7877, 7879, 7885, 7891, 7895, 7897, 6869, 6879, 6881, 6885, 6891, 6897,
   6899, 6911, 6915, 6921, 6929, 6939, 6947, 6957, 6965, 6971, 6977, 6981,
   6989, 6995, 6999, 7007, 7011, 7025, 7035, 7047, 7049, 7059, 7061, 7065,
   7067, 7077, 7091, 7095, 7097, 7101, 7115, 7119, 7121, 7125, 7145, 7149,
   7157, 7167, 7175, 7179, 7185, 7191, 7205, 7209, 7215, 7221, 7229, 7235,
   7247, 7251, 7257, 7259, 7269, 7271, 7277]

theorem fs_spec (f : ℕ → ℕ) (n : ℕ) :
    fs f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [fs]
  | succ n ih =>
    change fs f n + f n = _
    rw [ih, Finset.sum_range_succ]

theorem fac_spec (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (n+1)*fac n = _
    rw [ih, Nat.factorial_succ]

theorem ch_spec (n j : ℕ) (hj : j ≤ n) : ch n j = n.choose j := by
  rw [Nat.choose_eq_factorial_div_factorial hj, ch, fac_spec, fac_spec, fac_spec]
  rfl

def orig (i : ℕ) := ∑ j ∈ Finset.range (i/2+1),
    Nat.choose i (2*j) * (Nat.choose (2*j) j / (j+1))

theorem mot_spec (i : ℕ) : mot i = orig i := by
  unfold mot orig
  rw [fs_spec]
  apply Finset.sum_congr rfl
  intro j hj
  change j ∈ Finset.range (i/2+1) at hj
  have hj' := Finset.mem_range.mp hj
  change ch i (2*j) * (ch (2*j) j / (j+1)) = _
  rw [ch_spec _ _ (by omega), ch_spec _ _ (by omega)]

def good (r s : ℕ) := Nat.Prime ((r+1)*(s+1)+2) ∧
    Nat.Prime (1077422-((r+1)*(s+1)+2))

theorem bound (r : ℕ) (hr : r ∈ Finset.range 399) [DecidablePred (good r)] :
    ((Finset.range (399-r)).filter (good r)).card ≤ cnt (sieve divs) r := by
  rw [Finset.card_filter, cnt, fs_spec]
  apply Finset.sum_le_sum
  intro s hs
  change s ∈ Finset.range (399-r) at hs
  have hs' := Finset.mem_range.mp hs
  have hr' := Finset.mem_range.mp hr
  by_cases h : good r s
  · rw [ite_eq_left h]
    let t := (r+1)*(s+1)+2
    have ht : t ≤ 160002 :=
      Nat.add_le_add_right (Nat.mul_le_mul (show r+1 ≤ 400 by omega)
        (show s+1 ≤ 400 by omega)) 2
    have he : ((sieve divs) >>> t) % 2 = 0 := by
      rw [Nat.mod_two_eq_zero_iff_testBit_zero, Nat.testBit_shiftRight, Nat.add_zero]
      exact clear divs t ht h.1 h.2
    change 1 ≤ 1 - (((sieve divs) >>> t) % 2)
    rw [he]
  · rw [ite_eq_right h]
    exact Nat.zero_le _

theorem left_spec :
    left 399 = ∑ r ∈ Finset.range 399, (400-r-1)*(orig r * orig (400-r-2)) := by
  rw [left, fs_spec]
  apply Finset.sum_congr rfl
  intro r _
  change (399-r)*(mot r * mot (398-r)) = _
  rw [mot_spec, mot_spec, show 400-r-1 = 399-r by omega, show 400-r-2 = 398-r by omega]

theorem right_spec [∀ r, DecidablePred (good r)] :
    (∑ r ∈ Finset.range 399, ((Finset.range (400-r-1)).filter (good r)).card *
      (orig r * orig (400-r-2))) ≤ right (sieve divs) 399 := by
  rw [right, fs_spec]
  apply Finset.sum_le_sum
  intro r hr
  change _ ≤ cnt (sieve divs) r * (mot r * mot (398-r))
  rw [mot_spec, mot_spec, show 400-r-1 = 399-r by omega, show 400-r-2 = 398-r by omega]
  exact Nat.mul_le_mul_right _ (bound r hr)


set_option maxRecDepth 32000 in
set_option maxHeartbeats 50000000 in
theorem residual : Nat.sub (left 399) (Nat.mul 400 (right (sieve divs) 399)) =
    727132325778067418167423916063749830338679222185242820344660413707620316171370771770742972712174893199898608348462022002319095220651661156534849733848288170954184357665712754854234478377800 := rfl

theorem contradicts (a b c : ℕ) (h : Nat.sub a (Nat.mul 400 b) = c.succ)
    (hle : a ≤ 400 * b) : False := by
  have hz : a - 400 * b = 0 := Nat.sub_eq_zero_of_le hle
  exact Nat.succ_ne_zero c (h.symm.trans hz)

theorem violation : ¬ left 399 ≤ 400 * right (sieve divs) 399 :=
  contradicts _ _ 727132325778067418167423916063749830338679222185242820344660413707620316171370771770742972712174893199898608348462022002319095220651661156534849733848288170954184357665712754854234478377799 residual

end EdgeCert

open EdgeCert

theorem Conjectures.Cuts.Refute2c3569095156a9394b3ac907 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 20 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let M := k*k
        let C := fun i : ℕ => ∑ j ∈ Finset.range (i/2+1), Nat.choose i (2*j) * (Nat.choose (2*j) j / (j+1))
        let R := Finset.range (M-1)
        let W := fun r : ℕ => C r * C (M-r-2)
        let F := fun r s : ℕ => (r+1)*(s+1)+2
        (∑ r ∈ R, (M-r-1)*W r) ≤ M * ∑ r ∈ R,
          ((Finset.range (M-r-1)).filter (fun s => Nat.Prime (F r s) ∧ Nat.Prime (n-F r s))).card * W r) := by
  intro h
  have hh := h 20 (by omega) 1077422 (by change 1048576 ≤ 1077422; omega)
    (by change 1077422 < 2097152; omega) ⟨538711, rfl⟩
  let inst : ∀ r, DecidablePred (good r) := fun r s => by unfold good; infer_instance
  have bad : left 399 ≤ 400 * right (sieve divs) 399 := by
    rw [left_spec]
    refine le_trans ?_ (Nat.mul_le_mul_left 400 right_spec)
    exact hh
  exact violation bad
