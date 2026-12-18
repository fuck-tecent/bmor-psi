import Conjectures.Goldbach.GmxRoughFifthMass.GeometricDomination
import Conjectures.Goldbach.GmxRoughFifthMass.DirectedReal

/-!
Simultaneous arithmetic on a finite distribution. In each 160-bit field
the low 80 bits store a numerator with denominator Q. The two weights in
a mixture are independently rounded down at denominator 2^40. All carries
stay inside their own field. The proofs include the zero extension at
either end, so a short array can only weaken a certificate.
-/
namespace Conjectures.Goldbach.GmxRoughFifthMass.Medium
open Real Products Atoms
open Conjectures.Goldbach.GmxRoughFifthMass.Directed

def rate := 2^40
def word (g i : ℕ) := (g >>> (160*i)) % 2^160
def ones (n : ℕ) := (2^(160*n)-1) / (2^160-1)
def mask (n : ℕ) := ones n * (2^80-1)

variable {n i j a b p q : ℕ}

@[simp] theorem word_zero (i : ℕ) : word 0 i = 0 := by simp [word]
@[simp] theorem word_first (x : ℕ) : word x 0 = x % 2^160 := by simp [word]

lemma word_succ (x i : ℕ) : word x (i+1) = word (x/2^160) i := by
  rw [word, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow x]
  rfl

lemma word_right (x i j : ℕ) : word (x >>> (160*j)) i = word x (j+i) := by
  rw [word, word, Nat.mul_add, Nat.shiftRight_add]

lemma word_left (x i j : ℕ) : word (x <<< (160*j)) i =
    if j ≤ i then word x (i-j) else 0 := by
  split
  · next h =>
    rw [word, word, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow, ← Nat.sub_add_cancel h, Nat.mul_add, pow_add,
      Nat.add_sub_cancel, Nat.mul_comm (2^(160*(i-j))), ← Nat.div_div_eq_div_mul,
      Nat.mul_div_left _ (Nat.two_pow_pos _)]
  · next h =>
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [word, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft]
    by_cases hk : k < 160
    · rw [decide_eq_false (by omega : ¬ 160*i+k ≥ 160*j)]
      simp
    · simp [hk]

lemma word_small {x : ℕ} (hx : x < 2^160) (i : ℕ) :
    word x i = if i = 0 then x else 0 := by
  cases i with
  | zero => rw [word_first, Nat.mod_eq_of_lt hx, ite_eq_left rfl]
  | succ i => rw [word_succ, Nat.div_eq_of_lt hx, word_zero, ite_eq_right (by omega)]

lemma word_and (x y i : ℕ) : word (x &&& y) i = word x i &&& word y i := by
  rw [word, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]
  rfl

/-- The split into low digit and high part commutes with a bounded
two-term linear combination. No assumption on fields above i is needed. -/
theorem word_linear (a b x y i : ℕ)
    (h : ∀ j ≤ i, a*word x j + b*word y j < 2^160) :
    word (a*x + b*y) i = a*word x i + b*word y i := by
  induction i generalizing x y with
  | zero =>
    have h0 := h 0 le_rfl
    simp only [word_first] at h0 ⊢
    rw [Nat.add_mod, ← Nat.mul_mod_mod a x, ← Nat.mul_mod_mod b y, ← Nat.add_mod, Nat.mod_eq_of_lt h0]
  | succ i ih =>
    have h0 := h 0 (Nat.zero_le _)
    simp only [word_first] at h0
    have he : a*x + b*y = 2^160*(a*(x/2^160) + b*(y/2^160)) +
        (a*(x % 2^160) + b*(y % 2^160)) := by
      calc
        _ = a*(2^160*(x/2^160) + x % 2^160) + b*(2^160*(y/2^160) + y % 2^160) := by
          rw [Nat.div_add_mod, Nat.div_add_mod]
        _ = _ := by ring
    rw [word_succ, he, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h0,
      Nat.add_zero, word_succ, word_succ]
    apply ih
    intro j hj
    simpa only [word_succ] using h (j+1) (Nat.succ_le_succ hj)

theorem word_add (x y i : ℕ) (h : ∀ j ≤ i, word x j + word y j < 2^160) :
    word (x+y) i = word x i + word y i := by
  simpa only [one_mul] using word_linear 1 1 x y i (by simpa only [one_mul])

theorem word_mul (r x i : ℕ) (h : ∀ j ≤ i, r*word x j < 2^160) :
    word (r*x) i = r*word x i := by
  simpa only [zero_mul, add_zero] using word_linear r 0 x 0 i (by simp only [zero_mul, add_zero]; exact h)

private lemma ones_succ (n : ℕ) : ones (n+1) = 2^160 * ones n + 1 := by
  have hn := Nat.two_pow_pos (160*n)
  have he : 2^(160*(n+1))-1 = (2^160-1) + (2^(160*n)-1)*2^160 := by
    rw [Nat.mul_succ, pow_add, Nat.sub_mul, one_mul]
    have hh := Nat.mul_le_mul_right (2^160) hn
    omega
  rw [ones, he, Nat.add_div_left _ (by decide), ones]
  have hdiv : (2^160-1) ∣ 2^(160*n)-1 := by
    rw [pow_mul]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  rw [Nat.mul_comm (2^(160*n)-1), Nat.mul_div_assoc _ hdiv]

theorem word_ones (n i : ℕ) : word (ones n) i = if i < n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones_succ]
    cases i with
    | zero => rw [word_first, Nat.mul_add_mod]; simp
    | succ i =>
      rw [word_succ, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt (by decide : 1 < 2^160),
        Nat.add_zero, ih]
      simp only [Nat.succ_lt_succ_iff]

theorem word_replicate (n i : ℕ) (hr : p < 2^160) :
    word (ones n * p) i = if i < n then p else 0 := by
  rw [Nat.mul_comm, word_mul]
  · rw [word_ones]; split <;> simp
  · intro j _
    rw [word_ones]
    split
    · rw [Nat.mul_one]; exact hr
    · rw [Nat.mul_zero]; exact Nat.two_pow_pos _

theorem word_scaled (n i x : ℕ) :
    word ((x >>> 40) &&& mask n) i ≤ word x i / rate := by
  rw [word_and, mask, word_replicate _ _ (by decide)]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod]
    have he : word (x >>> 40) i % 2^80 = (word x i / rate) % 2^80 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [rate, ← Nat.shiftRight_eq_div_pow]
      simp only [Nat.testBit_mod_two_pow, word, Nat.testBit_shiftRight]
      rw [show 40 + (160*i+j) = 160*i+(40+j) by omega]
      by_cases hj : j < 80
      · simp [hj, show j < 160 by omega, show 40+j < 160 by omega]
      · simp [hj]
    rw [he]
    exact Nat.mod_le _ _
  · rw [Nat.and_zero]; exact Nat.zero_le _

def mix (M A B k old prev : ℕ) :=
  ((A*rate/B * old + (B-A)*rate/B * (prev <<< (160*k))) >>> 40) &&& M

def repeatMix (M A B k old : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => mix M A B k old (repeatMix M A B k old j)

def startAux (f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, e => (Q-e)*(Q-e)/Q + (forceNat (up (e*f) Q) fun t => startAux f n t <<< 160)

def start (d n : ℕ) := startAux (expNeg d).hi n Q

def Fits (x : ℕ) : Prop := ∀ i, word x i ≤ Q

lemma fits_left {x : ℕ} (hx : Fits x) (k : ℕ) : Fits (x <<< (160*k)) := by
  intro i
  rw [word_left]
  split
  · exact hx _
  · exact Nat.zero_le _

private lemma lower_mix {A B x y z : ℕ}
    (h : z ≤ (A*rate/B * x + (B-A)*rate/B * y) / rate) :
    B*z ≤ A*x + (B-A)*y := by
  have hr : 0 < rate := by decide
  apply Nat.le_of_mul_le_mul_right _ hr
  calc
    B*z*rate = B*(z*rate) := by ring
    _ ≤ B*(A*rate/B * x + (B-A)*rate/B * y) :=
      Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hr).mp h)
    _ = (A*rate/B * B)*x + ((B-A)*rate/B * B)*y := by ring
    _ ≤ (A*rate)*x + ((B-A)*rate)*y :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
        (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _))
    _ = _ := by ring

theorem mix_spec {A B old prev : ℕ} (n k i : ℕ) (hB : 0 < B) (hab : A ≤ B)
    (ho : Fits old) (hp : Fits prev) :
    (B : ℝ)*val (word (mix (mask n) A B k old prev) i) ≤
      A*val (word old i) + ((B : ℝ)-A)*val (word (prev <<< (160*k)) i) := by
  have hc {x : ℕ} (hx : x ≤ B) : x*rate/B ≤ rate := by
    apply Nat.le_of_mul_le_mul_right _ hB
    exact (Nat.div_mul_le_self _ _).trans (by rw [Nat.mul_comm rate]; exact Nat.mul_le_mul_right _ hx)
  have hw := word_scaled n i (A*rate/B * old + (B-A)*rate/B * (prev <<< (160*k)))
  rw [word_linear] at hw
  · have hd := val_le_val.mpr (lower_mix hw)
    rw [val_mul_left, val_add, val_mul_left, val_mul_left, Nat.cast_sub hab] at hd
    exact hd
  · intro j _
    exact lt_of_le_of_lt
      (Nat.add_le_add (Nat.mul_le_mul (hc hab) (ho j))
        (Nat.mul_le_mul (hc (Nat.sub_le B A)) (fits_left hp k j))) (by decide)

/-- A word at index i is a lower bound at x = i d, including outside
the stored extent. -/
def Under (d g q : ℕ) : Prop := ∀ i, val (word g i) ≤ G q (val (i*d))

def Along (d g : ℕ) (a : ℝ) : Prop := ∀ i, Covers a (val (i*d)) (val (word g i))

variable {d k g f : ℕ} {x : ℝ}

lemma Under.fits (h : Under d g q) : Fits g := by
  intro i
  exact val_le_val.mp ((h i).trans ((G_le_one _ _).trans_eq val_Q.symm))

lemma Along.fits (h : Along d g x) : Fits g := by
  intro i
  exact val_le_val.mp ((h i).1.trans ((G_le_one _ _).trans_eq val_Q.symm))

lemma Under.shift (h : Under d g q) (i : ℕ) (hk : x ≤ val (k*d)) :
    val (word (g <<< (160*k)) i) ≤ G q (val (i*d)-x) := by
  rw [word_left]
  split
  · next hki =>
    apply (h _).trans
    apply G_mono
    rw [Nat.sub_mul, val_sub (Nat.mul_le_mul_right _ hki)]
    exact sub_le_sub le_rfl hk
  · rw [val_zero]; exact G_nonneg _ _

lemma Along.shift {a : ℝ} (h : Along d g a) (i : ℕ) (hk : x ≤ val (k*d)) :
    Covers a (val (i*d)-x) (val (word (g <<< (160*k)) i)) := by
  rw [word_left]
  split
  · next hki =>
    apply (h _).mono
    rw [Nat.sub_mul, val_sub (Nat.mul_le_mul_right _ hki)]
    exact sub_le_sub le_rfl hk
  · rw [val_zero]; exact covers_zero _ _

theorem Under.insert (h : Under d g q) (n : ℕ) (hq : 3 ≤ q) (hp : q.Prime)
    (hk : log ((q : ℝ)-2) ≤ val (k*d)) :
    Under d (mix (mask n) (q-2) (q-1) k g g) (q+1) := by
  intro i
  have h3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have hm := mix_spec (A := q-2) (B := q-1) n k i (by omega) (by omega) h.fits h.fits
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q),
    Nat.cast_one, Nat.cast_ofNat, show (q:ℝ)-1-(q-2) = 1 by ring, one_mul] at hm
  rw [G_succ hq hp]
  have he (y z : ℝ) : (1 - 1 / ((q : ℝ) - 1)) * y + 1 / ((q : ℝ) - 1) * z =
      (((q : ℝ)-2)*y + z) / ((q : ℝ)-1) := by field_simp; ring
  rw [he, le_div_iff₀' h1]
  exact hm.trans (add_le_add (mul_le_mul_of_nonneg_left (h i) (by linarith)) (h.shift i hk))

theorem rounded_G_lower (n j : ℕ) (ha : 0 < a) (hab : a ≤ b)
    (hk : b ≤ k*d) (ho : Along d g (val a)) :
    Along d (repeatMix (mask n) a b k g j) (val b) := by
  induction j with
  | zero =>
    intro i
    rw [repeatMix, word_zero, val_zero]
    exact covers_zero _ _
  | succ j ih =>
    intro i
    rw [repeatMix]
    have hm := mix_spec (A := a) (B := b) n k i (ha.trans_le hab) hab ho.fits ih.fits
    refine split_domination (val_pos ha) (val_le_val.mpr hab) (ho i)
      (ih.shift i (val_le_val.mpr hk)) ?_
    simp only [val, div_mul_eq_mul_div, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right hm Q_pos_real.le

private lemma first_bound (e : ℕ) : (Q-e)*(Q-e)/Q ≤ Q := by
  apply (Nat.div_le_iff_le_mul Q_pos).mpr
  have h := Nat.mul_le_mul (Nat.sub_le Q e) (Nat.sub_le Q e)
  have := Q_pos
  omega

private lemma startAux_word (f n e i : ℕ) :
    word (startAux f (n+1) e) i =
      if i = 0 then (Q-e)*(Q-e)/Q else word (startAux f n (up (e*f) Q)) (i-1) := by
  have h0 : (Q-e)*(Q-e)/Q < 2^160 := (first_bound e).trans_lt (by decide)
  rw [startAux, forceNat_eq, Nat.shiftLeft_eq, Nat.mul_comm _ (2^160), Nat.add_comm]
  cases i with
  | zero => rw [word_first, Nat.mul_add_mod, Nat.mod_eq_of_lt h0, ite_eq_left rfl]
  | succ i => rw [word_succ, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt h0,
      Nat.add_zero, ite_eq_right (by omega), Nat.add_sub_cancel]

private lemma startAux_le (n : ℕ) (hf : exp (-val d) ≤ val f) {e : ℕ}
    (he : exp (-x) ≤ val e) (i : ℕ) :
    val (word (startAux f n e) i) ≤ pulse (x + val (i*d)) := by
  induction n generalizing i e x with
  | zero =>
    rw [startAux, word_zero, val_zero]
    exact pulse_nonneg _
  | succ n ih =>
    rw [startAux_word]
    cases i with
    | zero =>
      rw [ite_eq_left rfl, Nat.zero_mul, val_zero, add_zero]
      refine (mul_lower _ _).trans ?_
      rw [val_tsub, val_Q, pulse, ← sq]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub le_rfl he) le_rfl) _
    | succ i =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, Nat.succ_mul, val_add,
        show x + (val (i*d) + val d) = x + val d + val (i*d) by ring]
      apply ih
      rw [neg_add, exp_add]
      exact (mul_le_mul he hf (exp_pos _).le (val_nonneg _)).trans (mul_upper _ _)

theorem start_under (d n : ℕ) : Under d (start d n) 3 := by
  intro i
  rw [G_initial (by decide)]
  simpa only [zero_add, start] using startAux_le n (expNeg_enclosed d).2
    (x := 0) (e := Q) (by rw [neg_zero,exp_zero,val_Q]) i

end Conjectures.Goldbach.GmxRoughFifthMass.Medium
