import Mathlib
import Conjectures.Cuts.Task3b988bfb9a3e2806b0548bb9.T08.CoreEval3


section
namespace O08DHistSwap
open O08DLanes

theorem bit_add_pow {x k : ℕ} (h : x.testBit k = false) (i : ℕ) :
    (x + 2^k).testBit i = (x.testBit i || decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + x % 2^(k+1) = x := Nat.div_add_mod x _
  have hr1 : x % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2^(k+1)).testBit k = false := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : x % 2^(k+1) < 2^k := by
    by_contra hc
    have := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hc) hr1
    rw [hrk] at this; exact Bool.false_ne_true this
  have hs : 2^k + x % 2^(k+1) < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x + 2^k = 2^(k+1) * (x / 2^(k+1)) + (2^k + x % 2^(k+1)) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs]
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_two_pow_add_eq, hrk]; simp
    · rw [Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]

theorem bit_sub_pow {x k : ℕ} (h : x.testBit k = true) (i : ℕ) :
    (x - 2^k).testBit i = (x.testBit i && !decide (i = k)) := by
  have hdec : 2^(k+1) * (x / 2^(k+1)) + x % 2^(k+1) = x := Nat.div_add_mod x _
  have hr1 : x % 2^(k+1) < 2^(k+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrk : (x % 2^(k+1)).testBit k = true := by
    rw [Nat.testBit_mod_two_pow]; simp [h]
  have hr : 2^k ≤ x % 2^(k+1) := Nat.ge_two_pow_of_testBit hrk
  have hs : x % 2^(k+1) - 2^k < 2^k := by have e := pow_succ 2 k; omega
  have hs' : x % 2^(k+1) - 2^k < 2^(k+1) := by have e := pow_succ 2 k; omega
  have ex : x - 2^k = 2^(k+1) * (x / 2^(k+1)) + (x % 2^(k+1) - 2^k) := by omega
  have er : x % 2^(k+1) = 2^k + (x % 2^(k+1) - 2^k) := by omega
  rw [ex, Nat.testBit_two_pow_mul_add _ hs']
  conv_rhs => rw [← hdec, Nat.testBit_two_pow_mul_add _ hr1]
  by_cases hi : i < k+1
  · simp only [hi, ite_true]
    by_cases hik : i = k
    · subst hik; rw [Nat.testBit_lt_two_pow hs]; simp
    · rw [er, Nat.testBit_two_pow_add_gt (by omega)]; simp [hik]
  · simp only [hi, ite_false]
    simp [show i ≠ k by omega]

theorem bit_mod_iff (j k : ℕ) : j.testBit k = decide (2^k ≤ j % 2^(k+1)) := by
  have hm : (j % 2^(k+1)).testBit k = j.testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp
  rw [← hm]
  by_cases h : 2^k ≤ j % 2^(k+1)
  · rw [Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [h]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]; simp [h]

theorem add_shuffle (j a b : ℕ) (hb : b ≤ j) (hab : b ≤ a) : j + (a - b) = (j - b) + a := by omega
theorem sub_shuffle (j a b : ℕ) (hab : b ≤ a) (ha : a ≤ j) : j - (a - b) = (j - a) + b := by omega

def tau (A B i : ℕ) : ℕ := if i = A then B else if i = B then A else i

def sw (A B j : ℕ) : ℕ :=
  if j.testBit A = j.testBit B then j else if j.testBit B then j + (2^A - 2^B) else j - (2^A - 2^B)

theorem sw_bit {A B : ℕ} (hBA : B < A) (j i : ℕ) : (sw A B j).testBit i = j.testBit (tau A B i) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  unfold sw tau
  by_cases he : j.testBit A = j.testBit B
  · rw [ite_eq_left he]
    by_cases hA : i = A
    · subst hA; simp [he]
    · by_cases hB : i = B
      · subst hB; simp [hA, he]
      · simp [hA, hB]
  · rw [ite_eq_right he]
    by_cases hb : j.testBit B = true
    · have ha : j.testBit A = false := by
        cases h : j.testBit A <;> simp_all
      rw [ite_eq_left hb]
      have le : 2^B ≤ j := Nat.ge_two_pow_of_testBit hb
      have ex : j + (2^A - 2^B) = (j - 2^B) + 2^A := add_shuffle j _ _ le p2.le
      have ha' : (j - 2^B).testBit A = false := by
        rw [bit_sub_pow hb]; simp [ha]
      rw [ex, bit_add_pow ha', bit_sub_pow hb]
      by_cases hA : i = A
      · subst hA; simp [hb, hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]
    · have hb' : j.testBit B = false := by simpa using hb
      have ha : j.testBit A = true := by
        cases h : j.testBit A <;> simp_all
      rw [ite_eq_right hb]
      have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit ha
      have ex : j - (2^A - 2^B) = (j - 2^A) + 2^B := sub_shuffle j _ _ p2.le le
      have hb2 : (j - 2^A).testBit B = false := by
        rw [bit_sub_pow ha]; simp [hb']
      rw [ex, bit_add_pow hb2, bit_sub_pow ha]
      by_cases hA : i = A
      · subst hA; simp [hb', hBA.ne']
      · by_cases hB : i = B
        · subst hB; simp [hA, ha]
        · simp [hA, hB]

-- periodic masks

def rep : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d+1, w, v => bindN (Nat.lor v (Nat.shiftLeft v w)) fun v' => rep d (2*w) v'

theorem rep_spec (d : ℕ) : ∀ (w v : ℕ), 0 < w → v < 2^w →
    rep d w v < 2^(w*2^d) ∧ ∀ j, (rep d w v).testBit j = (decide (j < w*2^d) && v.testBit (j % w)) := by
  induction d with
  | zero =>
    intro w v _ hv
    refine ⟨by simpa [rep] using hv, ?_⟩
    intro j
    simp only [rep, pow_zero, Nat.mul_one]
    by_cases hj : j < w
    · simp [hj, Nat.mod_eq_of_lt hj]
    · simp only [hj, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hj)))
  | succ d ih =>
    intro w v hw hv
    have hsh : Nat.shiftLeft v w < 2^(2*w) := by
      change v <<< w < _
      rw [Nat.shiftLeft_eq, two_mul, pow_add]
      exact Nat.mul_lt_mul_of_pos_right hv (Nat.two_pow_pos w)
    have hv2 : v < 2^(2*w) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hor : Nat.lor v (Nat.shiftLeft v w) < 2^(2*w) := Nat.or_lt_two_pow hv2 hsh
    obtain ⟨b1, b2⟩ := ih (2*w) _ (by omega) hor
    have e : 2*w*2^d = w*2^(d+1) := by rw [pow_succ]; ring
    refine ⟨by simpa [rep, bindN_eq, e] using b1, ?_⟩
    intro j
    rw [rep, bindN_eq]
    rw [b2 j, e]
    congr 1
    have hk : j % (2*w) < 2*w := Nat.mod_lt _ (by omega)
    have hmod : j % w = j % (2*w) % w := (Nat.mod_mod_of_dvd j (Dvd.intro_left 2 rfl)).symm
    change (v ||| (v <<< w)).testBit (j % (2*w)) = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmod]
    by_cases hlt : j % (2*w) < w
    · rw [Nat.mod_eq_of_lt hlt]; simp [Nat.not_le.mpr hlt]
    · have hge : w ≤ j % (2*w) := Nat.le_of_not_lt hlt
      have e2 : j % (2*w) % w = j % (2*w) - w := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [e2, Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) hge))]
      simp [hge]

-- bits j < 2^n with bit A of j clear and bit B of j set
def swapMask (n A B : ℕ) : ℕ :=
  rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1))
    (Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)))

theorem swapMask_bit {n A B : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) :
    (swapMask n A B).testBit j = (decide (j < 2^n) && !j.testBit A && j.testBit B) := by
  let v0 := Nat.shiftLeft (Nat.sub (Nat.shiftLeft 1 (2^B)) 1) (2^B)
  have v0e : v0 = (2^(2^B) - 1) * 2^(2^B) := by
    change ((1 <<< 2^B) - 1) <<< 2^B = _
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
  have v0lt : v0 < 2^(2^(B+1)) := by
    rw [v0e, pow_succ, pow_mul, sq]
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
  have v0bit (k : ℕ) (hk : k < 2^(B+1)) : v0.testBit k = decide (2^B ≤ k) := by
    change ((((1 <<< 2^B) - 1) <<< 2^B)).testBit k = _
    rw [Nat.testBit_shiftLeft, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h : 2^B ≤ k
    · have : k - 2^B < 2^B := by rw [pow_succ] at hk; omega
      simp [h, this]
    · simp [h]
  obtain ⟨i1, i2⟩ := rep_spec (A-B-1) (2^(B+1)) v0 (Nat.two_pow_pos _) v0lt
  have eA : 2^(B+1)*2^(A-B-1) = 2^A := by rw [← pow_add]; congr 1; omega
  rw [eA] at i1
  have i1' : rep (A-B-1) (2^(B+1)) v0 < 2^(2^(A+1)) :=
    i1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨_, o2⟩ := rep_spec (n-A-1) (2^(A+1)) _ (Nat.two_pow_pos _) i1'
  have eN : 2^(A+1)*2^(n-A-1) = 2^n := by rw [← pow_add]; congr 1; omega
  change (rep (n-A-1) (2^(A+1)) (rep (A-B-1) (2^(B+1)) v0)).testBit j = _
  rw [o2, eN, i2, eA]
  have dv : 2^(B+1) ∣ 2^(A+1) := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.mod_mod_of_dvd _ dv, v0bit _ (Nat.mod_lt _ (Nat.two_pow_pos _)), bit_mod_iff j A, bit_mod_iff j B]
  by_cases hlt : j % 2^(A+1) < 2^A
  · simp [hlt, Nat.not_le.mpr hlt]
  · simp [hlt, Nat.le_of_not_lt hlt]

def dswap (S M x : ℕ) : ℕ :=
  bindN x fun x =>
  bindN (Nat.land (Nat.xor (Nat.shiftRight x S) x) M) fun t =>
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t S)

theorem sw_ne {A B : ℕ} (_hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    sw A B k = k + (2^A - 2^B) := by
  unfold sw; simp [ha, hb]

theorem partner {A B : ℕ} (hBA : B < A) {k : ℕ} (ha : k.testBit A = false) (hb : k.testBit B = true) :
    (k + (2^A - 2^B)).testBit A = true ∧ (k + (2^A - 2^B)).testBit B = false := by
  have h1 := sw_bit hBA k A
  have h2 := sw_bit hBA k B
  rw [sw_ne hBA ha hb] at h1 h2
  simp only [tau, ite_true, hBA.ne, ite_false] at h1 h2
  exact ⟨h1.trans hb, h2.trans ha⟩

theorem dswap_bit {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) (j : ℕ) :
    (dswap (2^A - 2^B) (swapMask n A B) x).testBit j = x.testBit (sw A B j) := by
  have p2 : 2^B < 2^A := Nat.pow_lt_pow_right (by decide) hBA
  have xb : ∀ k, 2^n ≤ k → x.testBit k = false := fun k hk =>
    Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk))
  have noPrev : ∀ k, 2^A - 2^B ≤ k → (k - (2^A - 2^B)).testBit A = false →
      (k - (2^A - 2^B)).testBit B = true → k.testBit A = true ∧ k.testBit B = false := by
    intro k hk ha hb
    have := partner hBA ha hb
    rwa [Nat.sub_add_cancel hk] at this
  have Mb := swapMask_bit hBA hA
  have ex : ∀ a b : ℕ, Nat.xor a b = a ^^^ b := fun _ _ => rfl
  have ea : ∀ a b : ℕ, Nat.land a b = a &&& b := fun _ _ => rfl
  have er : ∀ a b : ℕ, Nat.shiftRight a b = a >>> b := fun _ _ => rfl
  have el : ∀ a b : ℕ, Nat.shiftLeft a b = a <<< b := fun _ _ => rfl
  simp only [dswap, bindN_eq, ex, ea, er, el, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Mb]
  cases hjA : j.testBit A <;> cases hjB : j.testBit B
  · -- 0 0
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]; simp
  · -- A = 0, B = 1
    rw [sw_ne hBA hjA hjB]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjA] at this; simp at this
      · simp [hs]
    rw [z]
    rw [Nat.add_comm (2^A - 2^B) j]
    by_cases hj : j < 2^n
    · simp only [hj, decide_true, Bool.not_false, Bool.and_true]
      cases x.testBit j <;> simp
    · have h1 := xb j (Nat.le_of_not_lt hj)
      have h2 := xb (j + (2^A - 2^B)) ((Nat.le_of_not_lt hj).trans (Nat.le_add_right _ _))
      simp [hj, h1, h2]
  · -- A = 1, B = 0
    have le : 2^A ≤ j := Nat.ge_two_pow_of_testBit hjA
    have hs : 2^A - 2^B ≤ j := (Nat.sub_le _ _).trans le
    have e : sw A B j = j - (2^A - 2^B) := by unfold sw; simp [hjA, hjB]
    have k1 := sw_bit hBA j A
    have k2 := sw_bit hBA j B
    rw [e] at k1 k2
    simp only [tau, ite_true, hBA.ne, ite_false, hjA, hjB] at k1 k2
    rw [e, Nat.add_sub_cancel' hs, k1, k2]
    by_cases hk : j - (2^A - 2^B) < 2^n
    · simp [hs, hk]
    · have h1 := xb j ((Nat.le_of_not_lt hk).trans (Nat.sub_le _ _))
      have h2 := xb (j - (2^A - 2^B)) (Nat.le_of_not_lt hk)
      simp [h1, h2]
  · -- 1 1
    have e : sw A B j = j := by unfold sw; simp [hjA, hjB]
    rw [e]
    have z : (decide (j ≥ 2^A - 2^B) && ((x.testBit (2^A - 2^B + (j - (2^A - 2^B))) ^^ x.testBit (j - (2^A - 2^B))) &&
        (decide (j - (2^A - 2^B) < 2^n) && !(j - (2^A - 2^B)).testBit A && (j - (2^A - 2^B)).testBit B))) = false := by
      by_cases hs : j ≥ 2^A - 2^B
      · cases h1 : (j - (2^A - 2^B)).testBit A <;> cases h2 : (j - (2^A - 2^B)).testBit B <;> simp
        have := noPrev j hs h1 h2; rw [hjB] at this; simp at this
      · simp [hs]
    rw [z]; simp

def swapAB (n A B x : ℕ) : ℕ := dswap (2^A - 2^B) (swapMask n A B) x

theorem sw_high {A B n : ℕ} (hBA : B < A) (hA : A < n) (j : ℕ) (hj : 2^n ≤ j) : 2^n ≤ sw A B j := by
  by_contra hc
  have small := Nat.lt_of_not_le hc
  have : j < 2^n := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have e := sw_bit hBA j i
    have t : tau A B i = i := by unfold tau; simp [show i ≠ A by omega, show i ≠ B by omega]
    rw [t] at e
    rw [← e]
    exact Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
  omega

theorem swapAB_spec {n A B x : ℕ} (hBA : B < A) (hA : A < n) (hx : x < 2^(2^n)) :
    swapAB n A B x < 2^(2^n) ∧ ∀ j, (swapAB n A B x).testBit j = x.testBit (sw A B j) := by
  refine ⟨?_, dswap_bit hBA hA hx⟩
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rw [swapAB, dswap_bit hBA hA hx]
  exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (sw_high hBA hA j hj)))

def applySwaps (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], x => x
  | p :: L, x => applySwaps n L (swapAB n p.1 p.2 x)

def perm : List (ℕ × ℕ) → ℕ → ℕ
  | [], j => j
  | p :: L, j => sw p.1 p.2 (perm L j)

def rho : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: L, i => rho L (tau p.1 p.2 i)

def ValidL (n : ℕ) (L : List (ℕ × ℕ)) : Prop := ∀ p ∈ L, p.2 < p.1 ∧ p.1 < n

theorem perm_bit (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (j i : ℕ) :
    (perm L j).testBit i = j.testBit (rho L i) := by
  induction L generalizing i with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [perm, rho]
    rw [sw_bit hp.1, ih hL']

theorem apply_spec (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (x : ℕ) (hx : x < 2^(2^n)) :
    applySwaps n L x < 2^(2^n) ∧ ∀ j, (applySwaps n L x).testBit j = x.testBit (perm L j) := by
  induction L generalizing x with
  | nil => exact ⟨hx, fun j => rfl⟩
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    obtain ⟨b1, b2⟩ := swapAB_spec hp.1 hp.2 hx
    obtain ⟨c1, c2⟩ := ih hL' _ b1
    refine ⟨c1, fun j => ?_⟩
    simp only [applySwaps, perm]
    rw [c2, b2]

theorem rho_high (n : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL n L) (i : ℕ) (hi : n ≤ i) : rho L i = i := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    have hp := hL p List.mem_cons_self
    have hL' : ValidL n L := fun q hq => hL q (List.mem_cons_of_mem _ hq)
    simp only [rho]
    have t : tau p.1 p.2 i = i := by unfold tau; simp [show i ≠ p.1 by omega, show i ≠ p.2 by omega]
    rw [t, ih hL']



def tgt (C B i : ℕ) : ℕ := if i < 3 then i else if i < 3 + C then i + B else i - C

theorem bits3 (u b r W k : ℕ) (hu : u < 8) (hb : b < 2 ^ W) :
    (2 ^ 3 * (b + 2 ^ W * r) + u).testBit k =
      if k < 3 then u.testBit k else if k - 3 < W then b.testBit (k - 3) else r.testBit (k - 3 - W) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases h1 : k < 3
  · simp [h1]
  · simp only [h1, ite_false]
    rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]

theorem transpose_eq (C B : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (3 + C + B) L)
    (hr : ∀ i < 3 + C + B, rho L i = tgt C B i) (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 256) :
    applySwaps (3 + C + B) L (packed (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (f b))) =
      packed (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => f b r)) := by
  have f8 : ∀ b r, f b r < 2 ^ 8 := fun b r => hf b r
  have gfit : Fits (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (f b)) := fun b _ =>
    packed_bound (f b) (fun r _ => f8 b r)
  have e1 : (8 * 2 ^ C) * 2 ^ B = 2 ^ (3 + C + B) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]
  have e2 : 8 * 2 ^ B = 2 ^ (3 + B) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
  have e3 : (8 * 2 ^ B) * 2 ^ C = 2 ^ (3 + C + B) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have Ylt : packed (8 * 2 ^ C) (2 ^ B) (fun b => packed 8 (2 ^ C) (f b)) < 2 ^ (2 ^ (3 + C + B)) := by
    rw [← e1]; exact packed_bound _ gfit
  have rfit : Fits (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => f b r)) := fun r _ =>
    packed_bound _ (fun b _ => f8 b r)
  have Rlt : packed (8 * 2 ^ B) (2 ^ C) (fun r => packed 8 (2 ^ B) (fun b => f b r)) < 2 ^ (2 ^ (3 + C + B)) := by
    rw [← e3]; exact packed_bound _ rfit
  obtain ⟨Alt, Abit⟩ := apply_spec (3 + C + B) L hL _ Ylt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ (3 + C + B)
  · rw [Abit]
    have hpB : (0 : ℕ) < 2 ^ B := Nat.two_pow_pos _
    have hpC : (0 : ℕ) < 2 ^ C := Nat.two_pow_pos _
    let u := j % 8
    let b := j / 8 % 2 ^ B
    let r := j / (8 * 2 ^ B)
    have hu : u < 8 := Nat.mod_lt _ (by decide)
    have hb : b < 2 ^ B := Nat.mod_lt _ hpB
    have hrC : r < 2 ^ C := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [Nat.mul_comm, e3]; exact hj
    have jdec : j = 2 ^ 3 * (b + 2 ^ B * r) + u := by
      have a1 := Nat.div_add_mod j 8
      have a2 := Nat.div_add_mod (j / 8) (2 ^ B)
      have a3 : j / 8 / 2 ^ B = r := by rw [Nat.div_div_eq_div_mul]
      rw [a3] at a2
      change j = 8 * (j / 8 % 2 ^ B + 2 ^ B * r) + j % 8
      omega
    have hperm : perm L j = 2 ^ 3 * (r + 2 ^ C * b) + u := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [perm_bit (3 + C + B) L hL, bits3 u r b C i hu hrC]
      conv_lhs => rw [jdec]
      by_cases hi : i < 3 + C + B
      · rw [hr i hi, bits3 u b r B _ hu hb]
        unfold tgt
        split_ifs <;> first | rfl | (congr 1 <;> omega)
      · rw [rho_high (3 + C + B) L hL i (by omega), bits3 u b r B _ hu hb]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [Nat.testBit_lt_two_pow (hrC.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : 2 ^ 3 * (r + 2 ^ C * b) + u = (8 * 2 ^ C) * b + (8 * r + u) := by ring
    have hru : 8 * r + u < 8 * 2 ^ C := by
      have := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hrC); rw [Nat.mul_succ] at this; omega
    have hbu : 8 * b + u < 8 * 2 ^ B := by
      have := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hb); rw [Nat.mul_succ] at this; omega
    rw [hperm, hT, bit_packed (by positivity) _ gfit]
    have q1 : ((8 * 2 ^ C) * b + (8 * r + u)) / (8 * 2 ^ C) = b := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hru, Nat.add_zero]
    have q2 : ((8 * 2 ^ C) * b + (8 * r + u)) % (8 * 2 ^ C) = 8 * r + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hru]
    rw [q1, q2, bit_packed (by decide) _ (fun r _ => f8 b r)]
    have q3 : (8 * r + u) / 8 = r := by omega
    have q4 : (8 * r + u) % 8 = u := by omega
    rw [q3, q4, bit_packed (by positivity) _ rfit]
    have q5 : j / (8 * 2 ^ B) = r := rfl
    have q6 : j % (8 * 2 ^ B) = 8 * b + u := by
      conv_lhs => rw [jdec]
      rw [show 2 ^ 3 * (b + 2 ^ B * r) + u = (8 * 2 ^ B) * r + (8 * b + u) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hbu]
    rw [q5, q6, bit_packed (by decide) _ (fun b _ => f8 b r)]
    have q7 : (8 * b + u) / 8 = b := by omega
    have q8 : (8 * b + u) % 8 = u := by omega
    rw [q7, q8]
    simp [hrC, hb]
  · have hj' : 2 ^ (3 + C + B) ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hj')),
      Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hj'))]


def tgt4 (C B i : ℕ) : ℕ := if i < 2 then i else if i < 2 + C then i + B else i - C

theorem bits2 (u b r W k : ℕ) (hu : u < 4) (hb : b < 2 ^ W) :
    (2 ^ 2 * (b + 2 ^ W * r) + u).testBit k =
      if k < 2 then u.testBit k else if k - 2 < W then b.testBit (k - 2) else r.testBit (k - 2 - W) := by
  rw [Nat.testBit_two_pow_mul_add _ (by simpa using hu)]
  by_cases h1 : k < 2
  · simp [h1]
  · simp only [h1, ite_false]
    rw [Nat.add_comm b, Nat.testBit_two_pow_mul_add _ hb]

theorem transpose4_eq (C B : ℕ) (L : List (ℕ × ℕ)) (hL : ValidL (2 + C + B) L)
    (hr : ∀ i < 2 + C + B, rho L i = tgt4 C B i) (f : ℕ → ℕ → ℕ) (hf : ∀ b r, f b r < 16) :
    applySwaps (2 + C + B) L (packed (4 * 2 ^ C) (2 ^ B) (fun b => packed 4 (2 ^ C) (f b))) =
      packed (4 * 2 ^ B) (2 ^ C) (fun r => packed 4 (2 ^ B) (fun b => f b r)) := by
  have f4 : ∀ b r, f b r < 2 ^ 4 := fun b r => hf b r
  have gfit : Fits (4 * 2 ^ C) (2 ^ B) (fun b => packed 4 (2 ^ C) (f b)) := fun b _ =>
    packed_bound (f b) (fun r _ => f4 b r)
  have e1 : (4 * 2 ^ C) * 2 ^ B = 2 ^ (2 + C + B) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  have e2 : 4 * 2 ^ B = 2 ^ (2 + B) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
  have e3 : (4 * 2 ^ B) * 2 ^ C = 2 ^ (2 + C + B) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
  have Ylt : packed (4 * 2 ^ C) (2 ^ B) (fun b => packed 4 (2 ^ C) (f b)) < 2 ^ (2 ^ (2 + C + B)) := by
    rw [← e1]; exact packed_bound _ gfit
  have rfit : Fits (4 * 2 ^ B) (2 ^ C) (fun r => packed 4 (2 ^ B) (fun b => f b r)) := fun r _ =>
    packed_bound _ (fun b _ => f4 b r)
  have Rlt : packed (4 * 2 ^ B) (2 ^ C) (fun r => packed 4 (2 ^ B) (fun b => f b r)) < 2 ^ (2 ^ (2 + C + B)) := by
    rw [← e3]; exact packed_bound _ rfit
  obtain ⟨Alt, Abit⟩ := apply_spec (2 + C + B) L hL _ Ylt
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 2 ^ (2 + C + B)
  · rw [Abit]
    have hpB : (0 : ℕ) < 2 ^ B := Nat.two_pow_pos _
    have hpC : (0 : ℕ) < 2 ^ C := Nat.two_pow_pos _
    let u := j % 4
    let b := j / 4 % 2 ^ B
    let r := j / (4 * 2 ^ B)
    have hu : u < 4 := Nat.mod_lt _ (by decide)
    have hb : b < 2 ^ B := Nat.mod_lt _ hpB
    have hrC : r < 2 ^ C := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [Nat.mul_comm, e3]; exact hj
    have jdec : j = 2 ^ 2 * (b + 2 ^ B * r) + u := by
      have a1 := Nat.div_add_mod j 4
      have a2 := Nat.div_add_mod (j / 4) (2 ^ B)
      have a3 : j / 4 / 2 ^ B = r := by dsimp [r]; rw [Nat.div_div_eq_div_mul]
      rw [a3] at a2; omega
    have hperm : perm L j = 2 ^ 2 * (r + 2 ^ C * b) + u := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [perm_bit (2 + C + B) L hL, bits2 u r b C _ hu hrC]
      conv_lhs => rw [jdec]
      by_cases hi : i < 2 + C + B
      · rw [hr i hi, bits2 u b r B _ hu hb]
        unfold tgt4
        split_ifs <;> first | rfl | (congr 1 <;> omega)
      · rw [rho_high (2 + C + B) L hL i (by omega), bits2 u b r B _ hu hb]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [Nat.testBit_lt_two_pow (hrC.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    have hT : 2 ^ 2 * (r + 2 ^ C * b) + u = (4 * 2 ^ C) * b + (4 * r + u) := by ring
    have hru : 4 * r + u < 4 * 2 ^ C := by
      have := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hrC); rw [Nat.mul_succ] at this; omega
    have hbu : 4 * b + u < 4 * 2 ^ B := by
      have := Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hb); rw [Nat.mul_succ] at this; omega
    rw [hperm, hT, bit_packed (by positivity) _ gfit]
    have q1 : ((4 * 2 ^ C) * b + (4 * r + u)) / (4 * 2 ^ C) = b := by
      rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hru, Nat.add_zero]
    have q2 : ((4 * 2 ^ C) * b + (4 * r + u)) % (4 * 2 ^ C) = 4 * r + u := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hru]
    rw [q1, q2, bit_packed (by decide) _ (fun r _ => f4 b r)]
    have q3 : (4 * r + u) / 4 = r := by omega
    have q4 : (4 * r + u) % 4 = u := by omega
    rw [q3, q4, bit_packed (by positivity) _ rfit]
    have q5 : j / (4 * 2 ^ B) = r := rfl
    have q6 : j % (4 * 2 ^ B) = 4 * b + u := by
      conv_lhs => rw [jdec]
      rw [show 2 ^ 2 * (b + 2 ^ B * r) + u = (4 * 2 ^ B) * r + (4 * b + u) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hbu]
    rw [q5, q6, bit_packed (by decide) _ (fun b _ => f4 b r)]
    have q7 : (4 * b + u) / 4 = b := by omega
    have q8 : (4 * b + u) % 4 = u := by omega
    rw [q7, q8]
    simp [hrC, hb]
  · have hj' : 2 ^ (2 + C + B) ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (Alt.trans_le (Nat.pow_le_pow_right (by decide) hj')),
      Nat.testBit_lt_two_pow (Rlt.trans_le (Nat.pow_le_pow_right (by decide) hj'))]

end O08DHistSwap
end

section
namespace O08DHistTile
open Finset O08DLanes O08DWords O08DLogShort O08DAtomTuples O08DBinTransfer

def strike (start size p : ℕ) :=
  ones (8 * p) ((size + p - 1) / p) <<< (8 * ((p - start % p) % p))

def ps : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

def sieved (start size : ℕ) :=
  bindN (ones 8 size) fun allBytes =>
  let hit := ps.foldl (fun acc p => acc ||| strike start size p) 0
  allBytes ^^^ (allBytes &&& hit)

private theorem phase_iff {start p i : ℕ} (hp : 0 < p) :
    (let phase := (p - start % p) % p
     phase ≤ i ∧ (i - phase) % p = 0) ↔ (start + i) % p = 0 := by
  let s := start % p
  have hs : s < p := Nat.mod_lt _ hp
  have startmod : (start + i) % p = (s + i) % p := (Nat.mod_add_mod ..).symm
  rw [startmod]
  by_cases sz : s = 0
  · change ((p - s) % p ≤ i ∧ (i - (p - s) % p) % p = 0) ↔ (s + i) % p = 0
    simp [sz]
  · have sp : p - s < p := by omega
    change ((p - s) % p ≤ i ∧ (i - (p - s) % p) % p = 0) ↔ (s + i) % p = 0
    rw [Nat.mod_eq_of_lt sp]
    by_cases enough : p - s ≤ i
    · rw [and_iff_right enough, show s + i = (i - (p - s)) + p by omega, Nat.add_mod_right]
    · have sumlt : s + i < p := by omega
      rw [Nat.mod_eq_of_lt sumlt]; omega

private theorem bit_strike {start size p i : ℕ} (hp : 0 < p) (hi : i < size) :
    (strike start size p).testBit (8 * i) = decide ((start + i) % p = 0) := by
  let phase := (p - start % p) % p
  have small : (i - phase) / p < (size + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (size + p - 1) p
    have hr := Nat.mod_lt (size + p - 1) hp
    rw [Nat.mul_comm p] at h
    omega
  have equivalence := phase_iff (start := start) (i := i) hp
  simp only [strike, Nat.testBit_shiftLeft, bit_ones (by omega : 0 < 8 * p),
    ← Nat.mul_sub, Nat.mul_div_mul_left _ _ (by decide : 0 < 8), Nat.mul_mod_mul_left]
  change (decide (8 * phase ≤ 8 * i) && decide ((i - phase) / p < (size + p - 1) / p ∧ 8 * ((i - phase) % p) = 0)) =
    decide ((start + i) % p = 0)
  simp only [small, true_and, (show (8 * phase ≤ 8 * i) ↔ phase ≤ i by omega), Nat.mul_eq_zero,
    show (8 : ℕ) ≠ 0 by decide, false_or, ← Bool.decide_and]
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using equivalence

private theorem folded_hit (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc start size i : ℕ) (hi : i < size) :
    (l.foldl (fun x p => x ||| strike start size p) acc).testBit (8 * i) =
      (acc.testBit (8 * i) || l.any (fun p => decide ((start + i) % p = 0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.any_cons, ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or, bit_strike (good p List.mem_cons_self) hi, Bool.or_assoc]

private theorem cop_of_primes (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (m : ℕ) :
    m.Coprime l.prod ↔ ∀ p ∈ l, m % p ≠ 0 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons, Nat.coprime_mul_iff_right, Nat.coprime_comm (n := m) (m := p),
      (pr p List.mem_cons_self).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero,
      ih (fun r h => pr r (List.mem_cons_of_mem p h))]
    simp only [List.forall_mem_cons]

def countBit (start i : ℕ) : ℕ := if (start + i).Coprime wheel then 1 else 0

theorem sieved_eq (start size : ℕ) : sieved start size = packed 8 size (countBit start) := by
  have primes : ∀ p ∈ ps, Nat.Prime p := by
    intro p hp
    simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have product : ps.prod = wheel := by decide
  have fit : Fits 8 size (countBit start) := fun i _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bit_packed (by decide) _ fit]
  unfold sieved
  rw [bindN_eq, Nat.testBit_xor, Nat.testBit_and, bit_ones (by decide)]
  by_cases live : j / 8 < size
  · by_cases atBit : j % 8 = 0
    · let i := j / 8
      have mul : 8 * i = j := by have h := Nat.div_add_mod j 8; omega
      have hit := folded_hit ps (fun p h => (primes p h).pos) 0 start size i live
      rw [mul] at hit
      have cop := cop_of_primes ps primes (start + i)
      rw [product] at cop
      have test : ps.any (fun p => decide ((start + i) % p = 0)) = !decide ((start + i).Coprime wheel) := by
        cases val : ps.any (fun p => decide ((start + i) % p = 0)) <;>
          simp [List.any_eq_false, List.any_eq_true, cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp only [i] at hit
      by_cases hc : (start + j / 8).Coprime wheel
      · simp [live, atBit, hit, countBit, Nat.testBit_zero]
        rw [ite_eq_left hc]; exact iff_of_true hc (by decide)
      · simp [live, atBit, hit, countBit, Nat.testBit_zero, hc]
    · have zero : (countBit start (j / 8)).testBit (j % 8) = false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j / 8) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr atBit)
      simp [live, atBit, zero]
  · simp [live]

theorem sieve_split (start l h : ℕ) :
    let s := sieved start (l + h)
    s % (1 <<< (8 * l)) = sieved start l ∧
    s >>> (8 * l) = sieved (start + l) h := by
  have fit : Fits 8 l (countBit start) := fun i _ => by unfold countBit; split <;> decide
  have H := splitWord 8 l h _ fit
  have shift : (fun j => countBit start (l + j)) = countBit (start + l) := by
    funext j; simp only [countBit, Nat.add_assoc]
  simpa only [sieved_eq, shift] using H

def foldCell (q start z : ℕ) : ℕ :=
  Nat.mod (Nat.shiftLeft z (Nat.mul 8 (Nat.mod start q))) (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 q)) 1)

def active (start size : ℕ) := (range size).filter fun i => (start + i).Coprime wheel

def cellCount (q start size a : ℕ) :=
  ((active start size).filter fun i => (start + i) % q = a).card

theorem count_cap {q start size a : ℕ} (hq : 9 ≤ q) (hs : size ≤ 2000) :
    cellCount q start size a ≤ 224 := by
  let S := (active start size).filter (fun i => (start + i) % q = a)
  have inside {i : ℕ} (hi : i ∈ S) : i < size ∧ (start + i) % q = a :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have card : S.card ≤ (range 224).card := by
    apply card_le_card_of_injOn (fun i => i / q)
    · intro i hi
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
      exact (inside hi).1.trans_le (hs.trans (by omega))
    · intro x hx y hy hqxy
      have modSum : start + x ≡ start + y [MOD q] := (inside hx).2.trans (inside hy).2.symm
      have rem : x % q = y % q := Nat.ModEq.add_left_cancel' start modSum
      have xe := Nat.div_add_mod x q
      have ye := Nat.div_add_mod y q
      change x / q = y / q at hqxy
      rw [hqxy, rem] at xe
      exact xe.symm.trans ye
  change S.card ≤ 224
  simpa only [card_range] using card

private theorem pow_wrap (q u : ℕ) : 256 ^ u ≡ 256 ^ (u % q) [MOD 256 ^ q - 1] := by
  have modbase : 256 ^ q ≡ 1 [MOD 256 ^ q - 1] := Nat.modEq_sub (show 1 ≤ 256 ^ q from Nat.one_le_pow _ _ (by decide))
  have power := (modbase.pow (u / q)).mul_left (256 ^ (u % q))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at power
  exact power

theorem fold_eq {q start size : ℕ} (hq : 9 ≤ q) (hs : size ≤ 2000) :
    foldCell q start (sieved start size) = packed 8 q (cellCount q start size) := by
  let modulus := 256 ^ q - 1
  let r := fun i => (start + i) % q
  let S := active start size
  have pos : 0 < q := by omega
  have lift : (sieved start size) <<< (8 * (start % q)) =
      ∑ i ∈ S, (256 : ℕ) ^ (i + start % q) := by
    rw [sieved_eq, Nat.shiftLeft_eq, Nat.pow_mul]
    change (∑ i ∈ range size, countBit start i * 256 ^ i) * 256 ^ (start % q) = _
    rw [sum_mul]
    unfold S active
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : (start + i).Coprime wheel <;> simp [countBit, h, pow_add]
  have per (i : ℕ) : (i + start % q) % q = r i := by
    unfold r; rw [Nat.add_comm i, Nat.mod_add_mod]
  have reduce : (∑ i ∈ S, (256 : ℕ) ^ (i + start % q)) ≡ ∑ i ∈ S, 256 ^ (r i) [MOD modulus] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap q (i + start % q)
  have organize : (∑ i ∈ S, (256 : ℕ) ^ (r i)) = packed 8 q (cellCount q start size) := by
    rw [← sum_fiberwise_of_maps_to' (t := range q) (fun i (_ : i ∈ S) => mem_range.mpr (Nat.mod_lt (start + i) pos)) (fun j => (256 : ℕ) ^ j)]
    simp only [Finset.sum_const, smul_eq_mul]
    rfl
  have cap (a : ℕ) : cellCount q start size a ≤ 224 := count_cap hq hs
  have low : packed 8 q (cellCount q start size) < modulus := by
    let f := cellCount q start size
    have fit : Fits 8 q (fun a => f a + if a = 0 then 1 else 0) := by
      intro a _; have h := cap a; change cellCount q start size a + _ < 256; split <;> omega
    have upper := word_bound (2 ^ 8) q _ (by decide) fit
    change packed 8 q (fun a => f a + if a = 0 then 1 else 0) < (2 ^ 8) ^ q at upper
    rw [← pack_add 8 q f (fun a => if a = 0 then 1 else 0)] at upper
    have one : packed 8 q (fun a => if a = 0 then 1 else 0) = 1 := by
      simp [packed, word, ite_mul, mem_range.mpr pos]
    rw [one] at upper
    change packed 8 q f + 1 < 256 ^ q at upper
    change packed 8 q f < 256 ^ q - 1
    omega
  unfold foldCell
  change ((sieved start size) <<< (8 * (start % q))) % ((1 <<< (8 * q)) - 1) = _
  rw [lift, Nat.one_shiftLeft, Nat.pow_mul]
  change (∑ i ∈ S, 256 ^ (i + start % q)) % modulus = _
  rw [reduce, organize, Nat.mod_eq_of_lt low]

def foldList : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | q :: qs, start, z => Nat.add (foldCell q start z) (Nat.shiftLeft (foldList qs start z) (Nat.mul 8 q))

def slotVal : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | q :: qs, start, size, r => if r < q then cellCount q start size r else slotVal qs start size (r - q)

theorem foldList_zero (qs : List ℕ) (start : ℕ) : foldList qs start 0 = 0 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    unfold foldList foldCell
    rw [ih]
    change (0 <<< _) % _ + (0 <<< _) = 0
    simp

theorem foldList_eq (qs : List ℕ) (hqs : ∀ q ∈ qs, 9 ≤ q) {start size : ℕ} (hs : size ≤ 2000) :
    foldList qs start (sieved start size) = packed 8 qs.sum (slotVal qs start size) := by
  induction qs with
  | nil => simp [foldList, packed, word]
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    have hqs' : ∀ p ∈ qs, 9 ≤ p := fun p hp => hqs p (List.mem_cons_of_mem _ hp)
    rw [foldList, fold_eq hq hs, ih hqs', List.sum_cons]
    have h1 : packed 8 q (cellCount q start size) = packed 8 q (slotVal (q :: qs) start size) :=
      same_pack fun r hr => by simp [slotVal, hr]
    have h2 : packed 8 qs.sum (slotVal qs start size) = packed 8 qs.sum (fun j => slotVal (q :: qs) start size (q + j)) :=
      same_pack fun j _ => by simp [slotVal, show ¬(q + j < q) by omega]
    rw [h1, h2]
    exact join_eq 8 q qs.sum (slotVal (q :: qs) start size)

def halves (cw : ℕ) (qs : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, _, z => foldList qs start z
  | d + 1, start, ends, z =>
    let n := 1 <<< d
    let upperEnds := ends >>> (96 * n)
    let mid := (upperEnds % (1 <<< 96)) + 1
    let bits := 8 * (mid - start)
    let lower := halves cw qs d start (ends % (1 <<< (96 * n))) (z % (1 <<< bits))
    let upper := halves cw qs d mid upperEnds (z >>> bits)
    lower + (upper <<< (cw * n))

theorem halves_zero (cw : ℕ) (qs : List ℕ) (d s e : ℕ) : halves cw qs d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => exact foldList_zero qs s
  | succ d ih => simp only [halves, Nat.zero_mod, Nat.zero_shiftRight, ih, Nat.zero_shiftLeft, Nat.add_zero]

def blockRow (qs : List ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  packed 8 qs.sum (slotVal qs (a i + 1) (a (i + 1) - a i))

theorem halves_eq (cw : ℕ) (qs : List ℕ) (hqs : ∀ q ∈ qs, 9 ≤ q) (d : ℕ) (a : ℕ → ℕ)
    (fit : Fits 96 (2 ^ d) a)
    (mon : ∀ i j, i ≤ j → j ≤ 2 ^ d → a i ≤ a j)
    (gap : ∀ i < 2 ^ d, a (i + 1) - a i ≤ 2000) :
    halves cw qs d (a 0 + 1) (packed 96 (2 ^ d) a) (sieved (a 0 + 1) (a (2 ^ d) - a 0)) =
      packed cw (2 ^ d) (blockRow qs a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, halves, packed, word, Finset.sum_range_one, mul_one]
    exact foldList_eq qs hqs (gap 0 (by decide))
  | succ d ih =>
    let n := 2 ^ d
    have np : 0 < n := Nat.two_pow_pos d
    have dim : 2 ^ (d + 1) = n + n := by rw [pow_succ]; change n * 2 = n + n; omega
    let b := fun i => a (n + i)
    have fl : Fits 96 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 96 n b := fun i hi => fit (n + i) (by rw [dim]; omega)
    have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h k => mon i j h (by rw [dim]; omega)
    have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j := fun i j h k => mon (n + i) (n + j) (by omega) (by rw [dim]; omega)
    have gl : ∀ i < n, a (i + 1) - a i ≤ 2000 := fun i hi => gap i (by rw [dim]; omega)
    have gr : ∀ i < n, b (i + 1) - b i ≤ 2000 := fun i hi => by
      dsimp only [b]; rw [← Nat.add_assoc]; exact gap (n + i) (by rw [dim]; omega)
    have lower := ih a fl ml gl
    have upper := ih b fr mr gr
    let l := a n - a 0
    let h := a (n + n) - a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n + n) (by omega) (by rw [dim])
    have len : a (n + n) - a 0 = l + h := by dsimp only [l, h]; omega
    have start : a 0 + 1 + l = a n + 1 := by dsimp only [l]; omega
    have es := splitWord 96 n n a fl
    have ss := sieve_split (a 0 + 1) l h
    have one := firstLane b fr np
    have at0 : b 0 = a n := by simp [b]
    have atN : b n = a (n + n) := rfl
    rw [at0, atN] at upper
    rw [start] at ss
    simp only [halves, Nat.one_shiftLeft (n := d), dim]
    change halves cw qs d (a 0 + 1) _ _ + (halves cw qs d _ _ _ <<< (cw * n)) = _
    rw [es.1, es.2, one, at0, len, show 8 * (a n + 1 - (a 0 + 1)) = 8 * l by dsimp [l]; omega, ss.1, ss.2, lower, upper]
    have shifted : blockRow qs b = fun i => blockRow qs a (n + i) := by
      funext i; simp only [blockRow, b, Nat.add_assoc]
    rw [shifted, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ cw) ^ n)]
    exact (O08DWords.split (2 ^ cw) n n _).symm

/-- Fast evaluator step using `bindN` (`Nat.casesOn`) to avoid recomputing `u`, `m`, `b`! -/
def stepRuns (cw n : ℕ) (rec : ℕ → ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  Nat.casesOn z 0 fun zm =>
  let z' := Nat.add zm 1
  bindN (Nat.shiftRight e (Nat.mul 96 n)) fun u =>
  bindN (Nat.add (Nat.land u 79228162514264337593543950335) 1) fun m =>
  bindN (Nat.mul 8 (Nat.sub m s)) fun b =>
  Nat.add
    (rec s (Nat.land e (Nat.sub (Nat.shiftLeft 1 (Nat.mul 96 n)) 1))
      (Nat.land z' (Nat.sub (Nat.shiftLeft 1 b) 1)))
    (Nat.shiftLeft (rec m u (Nat.shiftRight z' b)) (Nat.mul cw n))

theorem step_eq (cw : ℕ) (qs : List ℕ) (d n : ℕ) (hn : n = 2 ^ d) (rec : ℕ → ℕ → ℕ → ℕ)
    (hr : ∀ s e z, rec s e z = halves cw qs d s e z) (s e z : ℕ) :
    stepRuns cw n rec s e z = halves cw qs (d + 1) s e z := by
  have m96 : (79228162514264337593543950335 : ℕ) = Nat.sub (Nat.shiftLeft 1 96) 1 := by decide
  cases z with
  | zero => exact (halves_zero cw qs (d + 1) s e).symm
  | succ zm =>
    unfold stepRuns
    simp only [bindN_eq, hr, m96, mask_mod]
    simp only [halves, Nat.one_shiftLeft, hn]
    rfl

def r8Of (cw : ℕ) (r0 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  stepRuns cw 128 (stepRuns cw 64 (stepRuns cw 32 (stepRuns cw 16
    (stepRuns cw 8 (stepRuns cw 4 (stepRuns cw 2 (stepRuns cw 1 r0)))))))

theorem r8Of_eq (cw : ℕ) (qs : List ℕ) (r0 : ℕ → ℕ → ℕ → ℕ)
    (hr0 : ∀ s e z, r0 s e z = foldList qs s z) (s e z : ℕ) :
    r8Of cw r0 s e z = halves cw qs 8 s e z := by
  have h0 : ∀ s e z, r0 s e z = halves cw qs 0 s e z := hr0
  have h1 := step_eq cw qs 0 1 rfl _ h0
  have h2 := step_eq cw qs 1 2 rfl _ h1
  have h3 := step_eq cw qs 2 4 rfl _ h2
  have h4 := step_eq cw qs 3 8 rfl _ h3
  have h5 := step_eq cw qs 4 16 rfl _ h4
  have h6 := step_eq cw qs 5 32 rfl _ h5
  have h7 := step_eq cw qs 6 64 rfl _ h6
  exact step_eq cw qs 7 128 rfl _ h7 s e z

/-- One-atom counts equal rough integer counts in `[lo, hi)`, for ANY `bin : ℕ → ℕ`. -/
theorem row_count_of_edges (bin : ℕ → ℕ) (q B c j lo hi : ℕ)
    (left : ∀ m, 0 < m → (lo ≤ m ↔ j ≤ bin m))
    (right : ∀ m, 0 < m → (hi ≤ m ↔ j + 1 ≤ bin m)) :
    count q B bin 1 c j =
      ((Ico lo hi).filter (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime wheel ∧ m % q = c % q)).card := by
  classical
  have edges : ∀ m, 0 < m → (bin m = j ↔ m ∈ Ico lo hi) := by
    intro m hm
    rw [mem_Ico, left m hm, ← not_le, right m hm]
    omega
  rw [count_tuples]
  simp only [index, product, Fin.sum_univ_one, Fin.prod_univ_one]
  rw [← Finset.card_filter]
  apply Finset.card_bij (fun t _ => value (t 0))
  · intro t ht
    obtain ⟨hj, hc⟩ := (mem_filter.mp ht).2
    have mx : value (t 0) ≤ B := Nat.lt_succ_iff.mp (t 0).val.isLt
    exact mem_filter.mpr ⟨(edges _ (value_pos (t 0))).mp hj, (t 0).prop.1, mx, (t 0).prop.2, hc⟩
  · intro t _ u _ he
    funext i
    have ez : i = 0 := Subsingleton.elim _ _
    subst i
    exact Subtype.ext (Fin.ext he)
  · intro m hm
    obtain ⟨inCell, hm1, hmB, hmw, hmc⟩ := mem_filter.mp hm
    let a : Atom B := ⟨⟨m, by omega⟩, hm1, hmw⟩
    exact ⟨fun _ => a, mem_filter.mpr ⟨mem_univ _, (edges m (by omega)).mpr inCell, hmc⟩, rfl⟩

theorem cell_row_of_edges (bin : ℕ → ℕ) (q B a j lo hi : ℕ) (ha : a < q) (hlo : 1 < lo)
    (left : ∀ m, 0 < m → (lo ≤ m ↔ j ≤ bin m))
    (right : ∀ m, 0 < m → (hi ≤ m ↔ j + 1 ≤ bin m)) :
    let eLo := min B (lo - 1)
    let eHi := min B (hi - 1)
    cellCount q (eLo + 1) (eHi - eLo) a = count q B bin 1 a j := by
  dsimp only
  rw [row_count_of_edges bin q B a j lo hi left right]
  have char (m : ℕ) : min B (lo - 1) < m ∧ m ≤ min B (hi - 1) ↔
      lo ≤ m ∧ m < hi ∧ 1 < m ∧ m ≤ B := by omega
  let S := (active (min B (lo - 1) + 1) (min B (hi - 1) - min B (lo - 1))).filter
    (fun i => (min B (lo - 1) + 1 + i) % q = a)
  change S.card = _
  have domain (i : ℕ) : i ∈ S ↔ i < min B (hi - 1) - min B (lo - 1) ∧
      (min B (lo - 1) + 1 + i).Coprime wheel ∧ (min B (lo - 1) + 1 + i) % q = a := by
    simp only [S, active, mem_filter, mem_range, and_assoc]
  have codomain (m : ℕ) : m ∈ (Ico lo hi).filter
      (fun m => 1 < m ∧ m ≤ B ∧ m.Coprime wheel ∧ m % q = a % q) ↔
      (min B (lo - 1) < m ∧ m ≤ min B (hi - 1)) ∧ m.Coprime wheel ∧ m % q = a := by
    rw [char]; simp only [mem_filter, mem_Ico, Nat.mod_eq_of_lt ha, and_assoc]
  apply card_bij (fun i _ => min B (lo - 1) + 1 + i)
  · intro i h; obtain ⟨h1, h2, h3⟩ := (domain i).mp h
    exact (codomain _).mpr ⟨⟨by omega, by omega⟩, h2, h3⟩
  · intro i _ k _ eq; omega
  · intro m hm
    obtain ⟨⟨ml, mu⟩, mc, mr⟩ := (codomain m).mp hm
    have eq : min B (lo - 1) + 1 + (m - (min B (lo - 1) + 1)) = m := by omega
    refine ⟨m - (min B (lo - 1) + 1), (domain _).mpr ⟨by omega, ?_, ?_⟩, eq⟩ <;> rwa [eq]


theorem count_cap_gen {q start size a : ℕ} (hq : 0 < q) (hcap : size < 254 * q) :
    cellCount q start size a ≤ 254 := by
  let S := (active start size).filter (fun i => (start + i) % q = a)
  have inside {i : ℕ} (hi : i ∈ S) : i < size ∧ (start + i) % q = a :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have card : S.card ≤ (range 254).card := by
    apply card_le_card_of_injOn (fun i => i / q)
    · intro i hi
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      exact (inside hi).1.trans_le (by omega)
    · intro x hx y hy hqxy
      have modSum : start + x ≡ start + y [MOD q] := (inside hx).2.trans (inside hy).2.symm
      have rem : x % q = y % q := Nat.ModEq.add_left_cancel' start modSum
      have xe := Nat.div_add_mod x q
      have ye := Nat.div_add_mod y q
      change x / q = y / q at hqxy
      rw [hqxy, rem] at xe
      exact xe.symm.trans ye
  change S.card ≤ 254
  simpa only [card_range] using card

theorem fold_eq_gen {q start size : ℕ} (hq : 0 < q) (hcap : size < 254 * q) :
    foldCell q start (sieved start size) = packed 8 q (cellCount q start size) := by
  let modulus := 256 ^ q - 1
  let r := fun i => (start + i) % q
  let S := active start size
  have lift : (sieved start size) <<< (8 * (start % q)) =
      ∑ i ∈ S, (256 : ℕ) ^ (i + start % q) := by
    rw [sieved_eq, Nat.shiftLeft_eq, Nat.pow_mul]
    change (∑ i ∈ range size, countBit start i * 256 ^ i) * 256 ^ (start % q) = _
    rw [sum_mul]; unfold S active; rw [sum_filter]
    apply sum_congr rfl; intro i _
    by_cases h : (start + i).Coprime wheel <;> simp [countBit, h, pow_add]
  have per (i : ℕ) : (i + start % q) % q = r i := by unfold r; rw [Nat.add_comm i, Nat.mod_add_mod]
  have reduce : (∑ i ∈ S, (256 : ℕ) ^ (i + start % q)) ≡ ∑ i ∈ S, 256 ^ (r i) [MOD modulus] :=
    Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap q (i + start % q)
  have organize : (∑ i ∈ S, (256 : ℕ) ^ (r i)) = packed 8 q (cellCount q start size) := by
    rw [← sum_fiberwise_of_maps_to' (t := range q) (fun i (_ : i ∈ S) => mem_range.mpr (Nat.mod_lt (start + i) hq)) (fun j => (256 : ℕ) ^ j)]
    simp only [Finset.sum_const, smul_eq_mul]; rfl
  have cap (a : ℕ) : cellCount q start size a ≤ 254 := count_cap_gen hq hcap
  have low : packed 8 q (cellCount q start size) < modulus := by
    let f := cellCount q start size
    have fit : Fits 8 q (fun a => f a + if a = 0 then 1 else 0) := by
      intro a _; have h := cap a; change cellCount q start size a + _ < 256; split <;> omega
    have upper := word_bound (2 ^ 8) q _ (by decide) fit
    change packed 8 q (fun a => f a + if a = 0 then 1 else 0) < (2 ^ 8) ^ q at upper
    rw [← pack_add 8 q f (fun a => if a = 0 then 1 else 0)] at upper
    have one : packed 8 q (fun a => if a = 0 then 1 else 0) = 1 := by
      simp [packed, word, ite_mul, mem_range.mpr hq]
    rw [one] at upper
    change packed 8 q f + 1 < 256 ^ q at upper
    change packed 8 q f < 256 ^ q - 1; omega
  unfold foldCell
  change ((sieved start size) <<< (8 * (start % q))) % ((1 <<< (8 * q)) - 1) = _
  rw [lift, Nat.one_shiftLeft, Nat.pow_mul]
  change (∑ i ∈ S, 256 ^ (i + start % q)) % modulus = _
  rw [reduce, organize, Nat.mod_eq_of_lt low]

theorem foldList_eq_gen (qs : List ℕ) {maxGap : ℕ} (hqs : ∀ q ∈ qs, 0 < q ∧ maxGap < 254 * q)
    {start size : ℕ} (hs : size ≤ maxGap) :
    foldList qs start (sieved start size) = packed 8 qs.sum (slotVal qs start size) := by
  induction qs with
  | nil => simp [foldList, packed, word]
  | cons q qs ih =>
    have hq := hqs q List.mem_cons_self
    have hqs' : ∀ p ∈ qs, 0 < p ∧ maxGap < 254 * p := fun p hp => hqs p (List.mem_cons_of_mem _ hp)
    rw [foldList, fold_eq_gen hq.1 (hs.trans_lt hq.2), ih hqs', List.sum_cons]
    have h1 : packed 8 q (cellCount q start size) = packed 8 q (slotVal (q :: qs) start size) :=
      same_pack fun r hr => by simp [slotVal, hr]
    have h2 : packed 8 qs.sum (slotVal qs start size) = packed 8 qs.sum (fun j => slotVal (q :: qs) start size (q + j)) :=
      same_pack fun j _ => by simp [slotVal, show ¬(q + j < q) by omega]
    rw [h1, h2]
    exact join_eq 8 q qs.sum (slotVal (q :: qs) start size)

/-- 32-bit `e` version of `halves` (`e` has 32-bit lanes, 3x smaller than 96-bit!). -/
def halves32 (cw : ℕ) (qs : List ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, _, z => foldList qs start z
  | d + 1, start, ends, z =>
    let n := 1 <<< d
    let upperEnds := ends >>> (32 * n)
    let mid := (upperEnds % (1 <<< 32)) + 1
    let bits := 8 * (mid - start)
    let lower := halves32 cw qs d start (ends % (1 <<< (32 * n))) (z % (1 <<< bits))
    let upper := halves32 cw qs d mid upperEnds (z >>> bits)
    lower + (upper <<< (cw * n))

theorem halves32_zero (cw : ℕ) (qs : List ℕ) (d s e : ℕ) : halves32 cw qs d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => exact foldList_zero qs s
  | succ d ih => simp only [halves32, Nat.zero_mod, Nat.zero_shiftRight, ih, Nat.zero_shiftLeft, Nat.add_zero]

theorem halves32_eq (cw : ℕ) (qs : List ℕ) {maxGap : ℕ} (hqs : ∀ q ∈ qs, 0 < q ∧ maxGap < 254 * q)
    (d : ℕ) (a : ℕ → ℕ) (fit : Fits 32 (2 ^ d) a)
    (mon : ∀ i j, i ≤ j → j ≤ 2 ^ d → a i ≤ a j)
    (gap : ∀ i < 2 ^ d, a (i + 1) - a i ≤ maxGap) :
    halves32 cw qs d (a 0 + 1) (packed 32 (2 ^ d) a) (sieved (a 0 + 1) (a (2 ^ d) - a 0)) =
      packed cw (2 ^ d) (blockRow qs a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, halves32, packed, word, Finset.sum_range_one, mul_one]
    exact foldList_eq_gen qs hqs (gap 0 (by decide))
  | succ d ih =>
    let n := 2 ^ d
    have np : 0 < n := Nat.two_pow_pos d
    have dim : 2 ^ (d + 1) = n + n := by rw [pow_succ]; change n * 2 = n + n; omega
    let b := fun i => a (n + i)
    have fl : Fits 32 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 32 n b := fun i hi => fit (n + i) (by rw [dim]; omega)
    have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h k => mon i j h (by rw [dim]; omega)
    have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j := fun i j h k => mon (n + i) (n + j) (by omega) (by rw [dim]; omega)
    have gl : ∀ i < n, a (i + 1) - a i ≤ maxGap := fun i hi => gap i (by rw [dim]; omega)
    have gr : ∀ i < n, b (i + 1) - b i ≤ maxGap := fun i hi => by
      dsimp only [b]; rw [← Nat.add_assoc]; exact gap (n + i) (by rw [dim]; omega)
    have lower := ih a fl ml gl
    have upper := ih b fr mr gr
    let l := a n - a 0; let h := a (n + n) - a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n + n) (by omega) (by rw [dim])
    have len : a (n + n) - a 0 = l + h := by dsimp only [l, h]; omega
    have start : a 0 + 1 + l = a n + 1 := by dsimp only [l]; omega
    have es := splitWord 32 n n a fl
    have ss := sieve_split (a 0 + 1) l h
    have one := firstLane b fr np
    have at0 : b 0 = a n := by simp [b]
    have atN : b n = a (n + n) := rfl
    rw [at0, atN] at upper; rw [start] at ss
    simp only [halves32, Nat.one_shiftLeft (n := d), dim]
    change halves32 cw qs d (a 0 + 1) _ _ + (halves32 cw qs d _ _ _ <<< (cw * n)) = _
    rw [es.1, es.2, one, at0, len, show 8 * (a n + 1 - (a 0 + 1)) = 8 * l by dsimp [l]; omega, ss.1, ss.2, lower, upper]
    have shifted : blockRow qs b = fun i => blockRow qs a (n + i) := by funext i; simp only [blockRow, b, Nat.add_assoc]
    rw [shifted, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ cw) ^ n)]
    exact (O08DWords.split (2 ^ cw) n n _).symm

/-- `halves32` only inspects the low `32 * 2^d` bits of `e` (so `stepKF32` needs NO `Nat.land e mE`!). -/
theorem halves32_mod (cw : ℕ) (qs : List ℕ) : ∀ d s e z,
    halves32 cw qs d s (e % (1 <<< (32 * 2 ^ d))) z = halves32 cw qs d s e z
  | 0, _, _, _ => rfl
  | d + 1, s, e, z => by
    unfold halves32
    dsimp only
    have hsh : 1 <<< d = 2 ^ d := Nat.one_shiftLeft d
    have hpow : 32 * 2 ^ (d + 1) = 32 * 2 ^ d + 32 * 2 ^ d := by rw [pow_succ]; ring
    have hmod_mod : (e % (1 <<< (32 * 2 ^ (d + 1)))) % (1 <<< (32 * (1 <<< d))) = e % (1 <<< (32 * (1 <<< d))) := by
      rw [hsh, Nat.one_shiftLeft, Nat.one_shiftLeft, hpow, pow_add, Nat.mod_mul_left_mod]
    have hshr_mod : (e % (1 <<< (32 * 2 ^ (d + 1)))) >>> (32 * (1 <<< d)) =
        (e >>> (32 * (1 <<< d))) % (1 <<< (32 * 2 ^ d)) := by
      rw [hsh, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hpow, pow_add, Nat.mod_mul_right_div_self]
    have hlow32 : ((e >>> (32 * 2 ^ d)) % (1 <<< (32 * 2 ^ d))) % (1 <<< 32) =
        (e >>> (32 * 2 ^ d)) % (1 <<< 32) := by
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
      have h1 : 32 ≤ 32 * 2 ^ d := Nat.le_mul_of_pos_right 32 (Nat.two_pow_pos d)
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h1
      rw [hk, pow_add, Nat.mod_mul_right_mod]
    rw [hmod_mod, hshr_mod]
    simp only [hsh] at hlow32 ⊢
    simp only [hlow32, halves32_mod cw qs d]

/-- Fast sub-split: `z - ((z >>> b) <<< b) = z % (1 <<< b)`! -/
theorem sub_shiftLeft_eq_mod (z b : ℕ) :
    Nat.sub z (Nat.shiftLeft (Nat.shiftRight z b) b) = z % (1 <<< b) := by
  change z - (z >>> b <<< b) = z % (1 <<< b)
  rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.mul_comm]
  have h := Nat.div_add_mod z (2 ^ b)
  omega

/-- Fast 32-bit `stepKF32` (zero `mE`, zero `zm+1`, sub-split `zl`, `Bool.casesOn (Nat.beq z 0)`!). -/
def stepKF32 (shE shC : ℕ) (rec : ℕ → ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0) (
    let u := Nat.shiftRight e shE
    let m := Nat.add (Nat.land u 4294967295) 1
    let b := Nat.mul 8 (Nat.sub m s)
    let zr := Nat.shiftRight z b
    let zl := Nat.sub z (Nat.shiftLeft zr b)
    Nat.add (rec s e zl) (Nat.shiftLeft (rec m u zr) shC)
  ) 0

theorem stepKF32_eq (cw d n shE shC : ℕ) (qs : List ℕ)
    (hn : n = 2 ^ d) (hshE : shE = 32 * n) (hshC : shC = cw * n)
    (rec : ℕ → ℕ → ℕ → ℕ) (hr : ∀ s e z, rec s e z = halves32 cw qs d s e z) (s e z : ℕ) :
    stepKF32 shE shC rec s e z = halves32 cw qs (d + 1) s e z := by
  have hm32 : (4294967295 : ℕ) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold stepKF32; rw [hbz]; exact (halves32_zero cw qs (d + 1) s e).symm
  | false =>
    unfold stepKF32; rw [hbz]; dsimp only
    rw [hr, hr, sub_shiftLeft_eq_mod, ← halves32_mod cw qs d s e]
    simp only [halves32, Nat.one_shiftLeft, hn, hshE, hshC, hm32, mask_mod]
    rfl

def leaf4_32 (cw : ℕ) (r0 : ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0) (
    let m2 := Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1
    let b2 := Nat.mul 8 (Nat.sub m2 s)
    let zr := Nat.shiftRight z b2
    let zl := Nat.sub z (Nat.shiftLeft zr b2)
    Nat.add
      (Bool.casesOn (Nat.beq zl 0) (
        let m1 := Nat.add (Nat.land (Nat.shiftRight e 32) 4294967295) 1
        let b1 := Nat.mul 8 (Nat.sub m1 s)
        let zlr := Nat.shiftRight zl b1
        let zll := Nat.sub zl (Nat.shiftLeft zlr b1)
        Nat.add (r0 s zll) (Nat.shiftLeft (r0 m1 zlr) cw)
      ) 0)
      (Nat.shiftLeft (Bool.casesOn (Nat.beq zr 0) (
        let m3 := Nat.add (Nat.land (Nat.shiftRight e 96) 4294967295) 1
        let b3 := Nat.mul 8 (Nat.sub m3 m2)
        let zrr := Nat.shiftRight zr b3
        let zrl := Nat.sub zr (Nat.shiftLeft zrr b3)
        Nat.add (r0 m2 zrl) (Nat.shiftLeft (r0 m3 zrr) cw)
      ) 0) (Nat.mul 2 cw))
  ) 0

theorem leaf4_32_eq (cw : ℕ) (qs : List ℕ) (r0 : ℕ → ℕ → ℕ)
    (hr0 : ∀ s z, r0 s z = foldList qs s z) (s e z : ℕ) :
    leaf4_32 cw r0 s e z = halves32 cw qs 2 s e z := by
  have h1 := stepKF32_eq cw 0 1 32 cw qs rfl rfl (by ring) (fun s _ z => r0 s z) (fun s _ z => hr0 s z)
  have h2 := stepKF32_eq cw 1 2 64 (Nat.mul 2 cw) qs rfl rfl (by change 2 * cw = cw * 2; ring) _ h1 s e z
  rw [← h2]
  unfold leaf4_32 stepKF32
  have hsh96 : Nat.shiftRight (Nat.shiftRight e 64) 32 = Nat.shiftRight e 96 := by
    change (e >>> 64) >>> 32 = e >>> 96
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  cases hbz : Nat.beq z 0 with
  | true => rfl
  | false =>
    dsimp only
    rw [hsh96]

def r8_32 (cw : ℕ) (r0 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  stepKF32 4096 (Nat.mul 128 cw) (stepKF32 2048 (Nat.mul 64 cw) (stepKF32 1024 (Nat.mul 32 cw)
    (stepKF32 512 (Nat.mul 16 cw) (stepKF32 256 (Nat.mul 8 cw) (stepKF32 128 (Nat.mul 4 cw) (leaf4_32 cw r0))))))

theorem r8_32_eq (cw : ℕ) (qs : List ℕ) (r0 : ℕ → ℕ → ℕ)
    (hr0 : ∀ s z, r0 s z = foldList qs s z) (s e z : ℕ) :
    r8_32 cw r0 s e z = halves32 cw qs 8 s e z := by
  have h2 := leaf4_32_eq cw qs r0 hr0
  have h3 := stepKF32_eq cw 2 4 128 (4 * cw) qs rfl rfl (by ring) _ h2
  have h4 := stepKF32_eq cw 3 8 256 (8 * cw) qs rfl rfl (by ring) _ h3
  have h5 := stepKF32_eq cw 4 16 512 (16 * cw) qs rfl rfl (by ring) _ h4
  have h6 := stepKF32_eq cw 5 32 1024 (32 * cw) qs rfl rfl (by ring) _ h5
  have h7 := stepKF32_eq cw 6 64 2048 (64 * cw) qs rfl rfl (by ring) _ h6
  exact stepKF32_eq cw 7 128 4096 (128 * cw) qs rfl rfl (by ring) _ h7 s e z

/-! ### Fast 8-bit periodic sieve (`sieved0` + `sievedFast_eq`) -/

def sieved0 (l : List ℕ) (n : ℕ) : ℕ :=
  bindN (ones 8 n) fun allB =>
  let hit := l.foldl (fun acc p => acc ||| ones (8 * p) ((n + p - 1) / p)) 0
  allB ^^^ (allB &&& hit)

private theorem bit_ones0 {n p i : ℕ} (hp : 0 < p) (hi : i < n) :
    (ones (8 * p) ((n + p - 1) / p)).testBit (8 * i) = decide (i % p = 0) := by
  have small : i / p < (n + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (n + p - 1) p
    have hr := Nat.mod_lt (n + p - 1) hp
    rw [Nat.mul_comm p] at h; omega
  rw [bit_ones (by omega : 0 < 8 * p), Nat.mul_div_mul_left i p (by decide : 0 < 8), Nat.mul_mod_mul_left]
  simp only [small, true_and, Nat.mul_eq_zero, show (8 : ℕ) ≠ 0 by decide, false_or]

private theorem folded0 (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc n i : ℕ) (hi : i < n) :
    (l.foldl (fun x p => x ||| ones (8 * p) ((n + p - 1) / p)) acc).testBit (8 * i) =
      (acc.testBit (8 * i) || l.any (fun p => decide (i % p = 0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.any_cons, ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or, bit_ones0 (good p List.mem_cons_self) hi, Bool.or_assoc]

theorem sieved0_bit (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (n j : ℕ) :
    (sieved0 l n).testBit j =
      (decide (j / 8 < n) && decide (j % 8 = 0) && decide ((j / 8).Coprime l.prod)) := by
  unfold sieved0
  rw [bindN_eq, Nat.testBit_xor, Nat.testBit_and, bit_ones (by decide)]
  by_cases live : j / 8 < n
  · by_cases atBit : j % 8 = 0
    · let i := j / 8
      have mul : 8 * i = j := by have h := Nat.div_add_mod j 8; omega
      have hit := folded0 l (fun p h => (pr p h).pos) 0 n i live
      rw [mul] at hit
      have cop := cop_of_primes l pr i
      have test : l.any (fun p => decide (i % p = 0)) = !decide (i.Coprime l.prod) := by
        cases val : l.any (fun p => decide (i % p = 0)) <;>
          simp [List.any_eq_false, List.any_eq_true, cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp only [live, atBit, hit, Nat.zero_testBit, Bool.false_or, decide_true, Bool.true_and, and_self]
      cases decide (i.Coprime l.prod) <;> rfl
    · simp [live, atBit]
  · simp [live]

private theorem cop_mod_add' (a m d : ℕ) : (a % d + m).Coprime d ↔ (a + m).Coprime d := by
  rw [Nat.Coprime, Nat.Coprime, Nat.gcd_comm _ d, Nat.gcd_comm _ d,
      Nat.gcd_rec d, Nat.gcd_rec d, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem sievedFast_eq {maxSpan : ℕ} {bA bB : ℕ}
    (hA : bA = sieved0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030))
    (hB : bB = sieved0 [17, 19, 23] (maxSpan + 7429))
    {start size : ℕ} (hsz : size ≤ maxSpan) :
    Nat.land (Nat.land (Nat.shiftRight bA (Nat.mul 8 (Nat.mod start 30030)))
                       (Nat.shiftRight bB (Nat.mul 8 (Nat.mod start 7429))))
             (Nat.sub (Nat.shiftLeft 1 (Nat.mul 8 size)) 1) = sieved start size := by
  have prA : ∀ p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), Nat.Prime p := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have prB : ∀ p ∈ ([17, 19, 23] : List ℕ), Nat.Prime p := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  have pA : ([2, 3, 5, 7, 11, 13] : List ℕ).prod = 30030 := by decide
  have pB : ([17, 19, 23] : List ℕ).prod = 7429 := by decide
  have pW : (30030 : ℕ) * 7429 = wheel := by decide
  rw [hA, hB, sieved_eq]
  have fit : Fits 8 size (countBit start) := fun _ _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [bit_packed (by decide) _ fit]
  change (((sieved0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030) >>> (8 * (start % 30030))) &&&
           (sieved0 [17, 19, 23] (maxSpan + 7429) >>> (8 * (start % 7429)))) &&& ((1 <<< (8 * size)) - 1)).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, sieved0_bit _ prA, sieved0_bit _ prB, pA, pB]
  by_cases hlt : j < 8 * size
  · have hdiv : j / 8 < size := by omega
    have hmodA : start % 30030 < 30030 := Nat.mod_lt _ (by decide)
    have hmodB : start % 7429 < 7429 := Nat.mod_lt _ (by decide)
    have hdA : (8 * (start % 30030) + j) / 8 = start % 30030 + j / 8 := by
      rw [Nat.mul_add_div (by decide)]
    have hmA : (8 * (start % 30030) + j) % 8 = j % 8 := by rw [Nat.mul_add_mod]
    have hdB : (8 * (start % 7429) + j) / 8 = start % 7429 + j / 8 := by
      rw [Nat.mul_add_div (by decide)]
    have hmB : (8 * (start % 7429) + j) % 8 = j % 8 := by rw [Nat.mul_add_mod]
    rw [hdA, hmA, hdB, hmB]
    have hltA : start % 30030 + j / 8 < maxSpan + 30030 := by omega
    have hltB : start % 7429 + j / 8 < maxSpan + 7429 := by omega
    have hcA := cop_mod_add' start (j / 8) 30030
    have hcB := cop_mod_add' start (j / 8) 7429
    have hcW : (start + j / 8).Coprime wheel ↔ (start + j / 8).Coprime 30030 ∧ (start + j / 8).Coprime 7429 := by
      rw [← pW, Nat.coprime_mul_iff_right]
    by_cases hbit0 : j % 8 = 0
    · simp only [hlt, hdiv, hltA, hltB, hbit0, decide_true, Bool.true_and, Bool.and_true, countBit, hcW]
      simp only [hcA, hcB]
      by_cases h1 : (start + j / 8).Coprime 30030 <;> by_cases h2 : (start + j / 8).Coprime 7429
      · rw [decide_eq_true h1, decide_eq_true h2, ite_eq_left ⟨h1, h2⟩]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, ite_eq_right (fun h => h2 h.2)]; rfl
      · rw [decide_eq_false h1, ite_eq_right (fun h => h1 h.1)]; rfl
      · rw [decide_eq_false h1, ite_eq_right (fun h => h1 h.1)]; rfl
    · have hzero : (countBit start (j / 8)).testBit (j % 8) = false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j / 8) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr hbit0)
      simp [hlt, hdiv, hbit0, hzero]
  · have hge : ¬ j / 8 < size := by omega
    simp [hlt, hge]

/-! ### 4-bit Hist20 sieve + mod-15 folder (`q = 15`, 64-bit packed bin, `size < 225`) -/

def sieved4_0 (l : List ℕ) (n : ℕ) : ℕ :=
  bindN (ones 4 n) fun allB =>
  let hit := l.foldl (fun acc p => acc ||| ones (4 * p) ((n + p - 1) / p)) 0
  allB ^^^ (allB &&& hit)

private theorem bit_ones4_0 {n p i : ℕ} (hp : 0 < p) (hi : i < n) :
    (ones (4 * p) ((n + p - 1) / p)).testBit (4 * i) = decide (i % p = 0) := by
  have small : i / p < (n + p - 1) / p := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    have h := Nat.mod_add_div (n + p - 1) p
    have hr := Nat.mod_lt (n + p - 1) hp
    rw [Nat.mul_comm p] at h; omega
  rw [bit_ones (by omega : 0 < 4 * p), Nat.mul_div_mul_left i p (by decide : 0 < 4), Nat.mul_mod_mul_left]
  simp only [small, true_and, Nat.mul_eq_zero, show (4 : ℕ) ≠ 0 by decide, false_or]

private theorem folded4_0 (l : List ℕ) (good : ∀ p ∈ l, 0 < p) (acc n i : ℕ) (hi : i < n) :
    (l.foldl (fun x p => x ||| ones (4 * p) ((n + p - 1) / p)) acc).testBit (4 * i) =
      (acc.testBit (4 * i) || l.any (fun p => decide (i % p = 0))) := by
  induction l generalizing acc with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, List.any_cons, ih (fun r h => good r (List.mem_cons_of_mem _ h)),
      Nat.testBit_or, bit_ones4_0 (good p List.mem_cons_self) hi, Bool.or_assoc]

theorem sieved4_0_bit (l : List ℕ) (pr : ∀ p ∈ l, Nat.Prime p) (n j : ℕ) :
    (sieved4_0 l n).testBit j =
      (decide (j / 4 < n) && decide (j % 4 = 0) && decide ((j / 4).Coprime l.prod)) := by
  unfold sieved4_0
  rw [bindN_eq, Nat.testBit_xor, Nat.testBit_and, bit_ones (by decide)]
  by_cases live : j / 4 < n
  · by_cases atBit : j % 4 = 0
    · let i := j / 4
      have mul : 4 * i = j := by have h := Nat.div_add_mod j 4; omega
      have hit := folded4_0 l (fun p h => (pr p h).pos) 0 n i live
      rw [mul] at hit
      have cop := cop_of_primes l pr i
      have test : l.any (fun p => decide (i % p = 0)) = !decide (i.Coprime l.prod) := by
        cases val : l.any (fun p => decide (i % p = 0)) <;>
          simp [List.any_eq_false, List.any_eq_true, cop] at val ⊢ <;> tauto
      rw [test] at hit
      simp only [live, atBit, hit, Nat.zero_testBit, Bool.false_or, decide_true, Bool.true_and, and_self]
      cases decide (i.Coprime l.prod) <;> rfl
    · simp [live, atBit]
  · simp [live]

def sieved4 (start size : ℕ) : ℕ := packed 4 size (countBit start)

theorem sieved4_split (start l h : ℕ) :
    let s := sieved4 start (l + h)
    s % (1 <<< (4 * l)) = sieved4 start l ∧
    s >>> (4 * l) = sieved4 (start + l) h := by
  have fit : Fits 4 l (countBit start) := fun i _ => by unfold countBit; split <;> decide
  have H := splitWord 4 l h _ fit
  have shift : (fun j => countBit start (l + j)) = countBit (start + l) := by
    funext j; simp only [countBit, Nat.add_assoc]
  simpa only [sieved4, shift] using H

theorem sievedFast4_eq {maxSpan : ℕ} {bA bB : ℕ}
    (hA : bA = sieved4_0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030))
    (hB : bB = sieved4_0 [17, 19, 23] (maxSpan + 7429))
    {start size : ℕ} (hsz : size ≤ maxSpan) :
    Nat.land (Nat.land (Nat.shiftRight bA (Nat.mul 4 (Nat.mod start 30030)))
                       (Nat.shiftRight bB (Nat.mul 4 (Nat.mod start 7429))))
             (Nat.sub (Nat.shiftLeft 1 (Nat.mul 4 size)) 1) = sieved4 start size := by
  have prA : ∀ p ∈ ([2, 3, 5, 7, 11, 13] : List ℕ), Nat.Prime p := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have prB : ∀ p ∈ ([17, 19, 23] : List ℕ), Nat.Prime p := by
    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl <;> norm_num
  have pA : ([2, 3, 5, 7, 11, 13] : List ℕ).prod = 30030 := by decide
  have pB : ([17, 19, 23] : List ℕ).prod = 7429 := by decide
  have pW : (30030 : ℕ) * 7429 = wheel := by decide
  rw [hA, hB, sieved4]
  have fit : Fits 4 size (countBit start) := fun _ _ => by unfold countBit; split <;> decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [bit_packed (by decide) _ fit]
  change (((sieved4_0 [2, 3, 5, 7, 11, 13] (maxSpan + 30030) >>> (4 * (start % 30030))) &&&
           (sieved4_0 [17, 19, 23] (maxSpan + 7429) >>> (4 * (start % 7429)))) &&& ((1 <<< (4 * size)) - 1)).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, sieved4_0_bit _ prA, sieved4_0_bit _ prB, pA, pB]
  by_cases hlt : j < 4 * size
  · have hdiv : j / 4 < size := by omega
    have hmodA : start % 30030 < 30030 := Nat.mod_lt _ (by decide)
    have hmodB : start % 7429 < 7429 := Nat.mod_lt _ (by decide)
    have hdA : (4 * (start % 30030) + j) / 4 = start % 30030 + j / 4 := by rw [Nat.mul_add_div (by decide)]
    have hmA : (4 * (start % 30030) + j) % 4 = j % 4 := by rw [Nat.mul_add_mod]
    have hdB : (4 * (start % 7429) + j) / 4 = start % 7429 + j / 4 := by rw [Nat.mul_add_div (by decide)]
    have hmB : (4 * (start % 7429) + j) % 4 = j % 4 := by rw [Nat.mul_add_mod]
    rw [hdA, hmA, hdB, hmB]
    have hltA : start % 30030 + j / 4 < maxSpan + 30030 := by omega
    have hltB : start % 7429 + j / 4 < maxSpan + 7429 := by omega
    have hcA := cop_mod_add' start (j / 4) 30030
    have hcB := cop_mod_add' start (j / 4) 7429
    have hcW : (start + j / 4).Coprime wheel ↔ (start + j / 4).Coprime 30030 ∧ (start + j / 4).Coprime 7429 := by
      rw [← pW, Nat.coprime_mul_iff_right]
    by_cases hbit0 : j % 4 = 0
    · simp only [hlt, hdiv, hltA, hltB, hbit0, decide_true, Bool.true_and, Bool.and_true, countBit, hcW]
      simp only [hcA, hcB]
      by_cases h1 : (start + j / 4).Coprime 30030 <;> by_cases h2 : (start + j / 4).Coprime 7429
      · rw [decide_eq_true h1, decide_eq_true h2, ite_eq_left ⟨h1, h2⟩]; rfl
      · rw [decide_eq_true h1, decide_eq_false h2, ite_eq_right (fun h => h2 h.2)]; rfl
      · rw [decide_eq_false h1, ite_eq_right (fun h => h1 h.1)]; rfl
      · rw [decide_eq_false h1, ite_eq_right (fun h => h1 h.1)]; rfl
    · have hzero : (countBit start (j / 4)).testBit (j % 4) = false := by
        apply Nat.testBit_lt_two_pow
        have small : countBit start (j / 4) ≤ 1 := by unfold countBit; split <;> decide
        exact small.trans_lt (Nat.one_lt_two_pow_iff.mpr hbit0)
      simp [hlt, hdiv, hbit0, hzero]
  · have hge : ¬ j / 4 < size := by omega
    simp [hlt, hge]

def foldCell4 (start z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0)
    (Nat.mod (Nat.shiftLeft z (Nat.mul 4 (Nat.mod start 24))) 79228162514264337593543950335) 0

private theorem pow_wrap4 (u : ℕ) : 16 ^ u ≡ 16 ^ (u % 24) [MOD 16 ^ 24 - 1] := by
  have modbase : 16 ^ 24 ≡ 1 [MOD 16 ^ 24 - 1] := Nat.modEq_sub (by decide)
  have power := (modbase.pow (u / 24)).mul_left (16 ^ (u % 24))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at power
  exact power

theorem count_cap4 {start size a : ℕ} (hs : size < 336) :
    cellCount 24 start size a ≤ 14 := by
  let S := (active start size).filter (fun i => (start + i) % 24 = a)
  have inside {i : ℕ} (hi : i ∈ S) : i < size ∧ (start + i) % 24 = a :=
    ⟨mem_range.mp (mem_filter.mp (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
  have card : S.card ≤ (range 14).card := by
    apply card_le_card_of_injOn (fun i => i / 24)
    · intro i hi
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 24)).mpr
      exact (inside hi).1.trans_le (by omega)
    · intro x hx y hy hqxy
      have modSum : start + x ≡ start + y [MOD 24] := (inside hx).2.trans (inside hy).2.symm
      have rem : x % 24 = y % 24 := Nat.ModEq.add_left_cancel' start modSum
      have xe := Nat.div_add_mod x 24; have ye := Nat.div_add_mod y 24
      change x / 24 = y / 24 at hqxy; rw [hqxy, rem] at xe; exact xe.symm.trans ye
  change S.card ≤ 14
  simpa only [card_range] using card

theorem fold4_eq {start size : ℕ} (hs : size < 336) :
    foldCell4 start (sieved4 start size) = packed 4 24 (cellCount 24 start size) := by
  have hM : (79228162514264337593543950335 : ℕ) = 16 ^ 24 - 1 := by decide
  have hmain : ((sieved4 start size) <<< (4 * (start % 24))) % (16 ^ 24 - 1) =
      packed 4 24 (cellCount 24 start size) := by
    let S := active start size
    have lift : (sieved4 start size) <<< (4 * (start % 24)) = ∑ i ∈ S, (16 : ℕ) ^ (i + start % 24) := by
      rw [sieved4, Nat.shiftLeft_eq, Nat.pow_mul]
      change (∑ i ∈ range size, countBit start i * 16 ^ i) * 16 ^ (start % 24) = _
      rw [sum_mul]; unfold S active; rw [sum_filter]
      apply sum_congr rfl; intro i _
      by_cases h : (start + i).Coprime wheel <;> simp [countBit, h, pow_add]
    have per (i : ℕ) : (i + start % 24) % 24 = (start + i) % 24 := by rw [Nat.add_comm i, Nat.mod_add_mod]
    have reduce : (∑ i ∈ S, (16 : ℕ) ^ (i + start % 24)) ≡ ∑ i ∈ S, 16 ^ ((start + i) % 24) [MOD 16 ^ 24 - 1] :=
      Nat.ModEq.sum fun i _ => by simpa only [per i] using pow_wrap4 (i + start % 24)
    have organize : (∑ i ∈ S, (16 : ℕ) ^ ((start + i) % 24)) = packed 4 24 (cellCount 24 start size) := by
      rw [← sum_fiberwise_of_maps_to' (t := range 24) (fun i _ => mem_range.mpr (Nat.mod_lt _ (by decide))) (fun j => (16 : ℕ) ^ j)]
      simp only [Finset.sum_const, smul_eq_mul]; rfl
    have low : packed 4 24 (cellCount 24 start size) < 16 ^ 24 - 1 := by
      let f := cellCount 24 start size
      have fit : Fits 4 24 (fun a => f a + if a = 0 then 1 else 0) := by
        intro a _; have h := count_cap4 (start := start) (a := a) hs; change cellCount 24 start size a + _ < 16; split <;> omega
      have upper := word_bound (2 ^ 4) 24 _ (by decide) fit
      change packed 4 24 (fun a => f a + if a = 0 then 1 else 0) < (2 ^ 4) ^ 24 at upper
      rw [← pack_add 4 24 f (fun a => if a = 0 then 1 else 0)] at upper
      have one : packed 4 24 (fun a => if a = 0 then 1 else 0) = 1 := by simp [packed, word, ite_mul]
      rw [one] at upper; change packed 4 24 f + 1 < 16 ^ 24 at upper
      change packed 4 24 f < 16 ^ 24 - 1; omega
    rw [lift, reduce, organize, Nat.mod_eq_of_lt low]
  unfold foldCell4
  cases hbz : Nat.beq (sieved4 start size) 0 with
  | true =>
    have hz : sieved4 start size = 0 := Nat.eq_of_beq_eq_true hbz
    rw [hz] at hmain; simp at hmain; exact hmain
  | false => rw [hM]; exact hmain

def halves4_32 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, start, _, z => foldCell4 start z
  | d + 1, start, ends, z =>
    let n := 1 <<< d
    let upperEnds := ends >>> (32 * n)
    let mid := (upperEnds % (1 <<< 32)) + 1
    let bits := 4 * (mid - start)
    let lower := halves4_32 d start (ends % (1 <<< (32 * n))) (z % (1 <<< bits))
    let upper := halves4_32 d mid upperEnds (z >>> bits)
    lower + (upper <<< (128 * n))

theorem halves4_32_zero (d s e : ℕ) : halves4_32 d s e 0 = 0 := by
  induction d generalizing s e with
  | zero => simp [halves4_32, foldCell4]
  | succ d ih => simp only [halves4_32, Nat.zero_mod, Nat.zero_shiftRight, ih, Nat.zero_shiftLeft, Nat.add_zero]

def blockRow4 (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  packed 4 24 (cellCount 24 (a i + 1) (a (i + 1) - a i))

theorem halves4_32_eq (d : ℕ) (a : ℕ → ℕ) (fit : Fits 32 (2 ^ d) a)
    (mon : ∀ i j, i ≤ j → j ≤ 2 ^ d → a i ≤ a j)
    (gap : ∀ i < 2 ^ d, a (i + 1) - a i < 336) :
    halves4_32 d (a 0 + 1) (packed 32 (2 ^ d) a) (sieved4 (a 0 + 1) (a (2 ^ d) - a 0)) =
      packed 128 (2 ^ d) (blockRow4 a) := by
  induction d generalizing a with
  | zero =>
    simp only [pow_zero, halves4_32, packed, word, Finset.sum_range_one, mul_one]
    exact fold4_eq (gap 0 (by decide))
  | succ d ih =>
    let n := 2 ^ d
    have np : 0 < n := Nat.two_pow_pos d
    have dim : 2 ^ (d + 1) = n + n := by rw [pow_succ]; change n * 2 = n + n; omega
    let b := fun i => a (n + i)
    have fl : Fits 32 n a := fun i hi => fit i (by rw [dim]; omega)
    have fr : Fits 32 n b := fun i hi => fit (n + i) (by rw [dim]; omega)
    have ml : ∀ i j, i ≤ j → j ≤ n → a i ≤ a j := fun i j h k => mon i j h (by rw [dim]; omega)
    have mr : ∀ i j, i ≤ j → j ≤ n → b i ≤ b j := fun i j h k => mon (n + i) (n + j) (by omega) (by rw [dim]; omega)
    have gl : ∀ i < n, a (i + 1) - a i < 336 := fun i hi => gap i (by rw [dim]; omega)
    have gr : ∀ i < n, b (i + 1) - b i < 336 := fun i hi => by
      dsimp only [b]; rw [← Nat.add_assoc]; exact gap (n + i) (by rw [dim]; omega)
    have lower := ih a fl ml gl; have upper := ih b fr mr gr
    let l := a n - a 0; let h := a (n + n) - a n
    have before := ml 0 n (Nat.zero_le _) le_rfl
    have after := mon n (n + n) (by omega) (by rw [dim])
    have len : a (n + n) - a 0 = l + h := by dsimp only [l, h]; omega
    have start : a 0 + 1 + l = a n + 1 := by dsimp only [l]; omega
    have es := splitWord 32 n n a fl
    have ss := sieved4_split (a 0 + 1) l h
    have one := firstLane b fr np
    have at0 : b 0 = a n := by simp [b]
    have atN : b n = a (n + n) := rfl
    rw [at0, atN] at upper; rw [start] at ss
    simp only [halves4_32, Nat.one_shiftLeft (n := d), dim]
    change halves4_32 d (a 0 + 1) _ _ + (halves4_32 d _ _ _ <<< (128 * n)) = _
    rw [es.1, es.2, one, at0, len, show 4 * (a n + 1 - (a 0 + 1)) = 4 * l by dsimp [l]; omega, ss.1, ss.2, lower, upper]
    have shifted : blockRow4 b = fun i => blockRow4 a (n + i) := by funext i; simp only [blockRow4, b, Nat.add_assoc]
    rw [shifted, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm _ ((2 ^ 128) ^ n)]
    exact (O08DWords.split (2 ^ 128) n n _).symm

theorem halves4_32_mod : ∀ d s e z,
    halves4_32 d s (e % (1 <<< (32 * 2 ^ d))) z = halves4_32 d s e z
  | 0, _, _, _ => rfl
  | d + 1, s, e, z => by
    unfold halves4_32; dsimp only
    have hsh : 1 <<< d = 2 ^ d := Nat.one_shiftLeft d
    have hpow : 32 * 2 ^ (d + 1) = 32 * 2 ^ d + 32 * 2 ^ d := by rw [pow_succ]; ring
    have hmod_mod : (e % (1 <<< (32 * 2 ^ (d + 1)))) % (1 <<< (32 * (1 <<< d))) = e % (1 <<< (32 * (1 <<< d))) := by
      rw [hsh, Nat.one_shiftLeft, Nat.one_shiftLeft, hpow, pow_add, Nat.mod_mul_left_mod]
    have hshr_mod : (e % (1 <<< (32 * 2 ^ (d + 1)))) >>> (32 * (1 <<< d)) =
        (e >>> (32 * (1 <<< d))) % (1 <<< (32 * 2 ^ d)) := by
      rw [hsh, Nat.one_shiftLeft, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        hpow, pow_add, Nat.mod_mul_right_div_self]
    have hlow32 : ((e >>> (32 * 2 ^ d)) % (1 <<< (32 * 2 ^ d))) % (1 <<< 32) = (e >>> (32 * 2 ^ d)) % (1 <<< 32) := by
      rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_right 32 (Nat.two_pow_pos d))
      rw [hk, pow_add, Nat.mod_mul_right_mod]
    rw [hmod_mod, hshr_mod]; simp only [hsh] at hlow32 ⊢; simp only [hlow32, halves4_32_mod d]

def stepKF4_32 (shE shC : ℕ) (rec : ℕ → ℕ → ℕ → ℕ) (s e z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0) (
    let u := Nat.shiftRight e shE
    let m := Nat.add (Nat.land u 4294967295) 1
    let b := Nat.mul 4 (Nat.sub m s)
    let zr := Nat.shiftRight z b
    let zl := Nat.sub z (Nat.shiftLeft zr b)
    Nat.add (rec s e zl) (Nat.shiftLeft (rec m u zr) shC)
  ) 0

theorem stepKF4_32_eq (d n shE shC : ℕ) (hn : n = 2 ^ d) (hshE : shE = 32 * n) (hshC : shC = 128 * n)
    (rec : ℕ → ℕ → ℕ → ℕ) (hr : ∀ s e z, rec s e z = halves4_32 d s e z) (s e z : ℕ) :
    stepKF4_32 shE shC rec s e z = halves4_32 (d + 1) s e z := by
  have hm32 : (4294967295 : ℕ) = Nat.sub (Nat.shiftLeft 1 32) 1 := by decide
  cases hbz : Nat.beq z 0 with
  | true =>
    have hz : z = 0 := Nat.eq_of_beq_eq_true hbz
    subst hz; unfold stepKF4_32; rw [hbz]; exact (halves4_32_zero (d + 1) s e).symm
  | false =>
    unfold stepKF4_32; rw [hbz]; dsimp only
    rw [hr, hr, sub_shiftLeft_eq_mod, ← halves4_32_mod d s e]
    simp only [halves4_32, Nat.one_shiftLeft, hn, hshE, hshC, hm32, mask_mod]; rfl

def leaf4_4_32 (s e z : ℕ) : ℕ :=
  Bool.casesOn (Nat.beq z 0) (
    let m2 := Nat.add (Nat.land (Nat.shiftRight e 64) 4294967295) 1
    let b2 := Nat.mul 4 (Nat.sub m2 s)
    let zr := Nat.shiftRight z b2
    let zl := Nat.sub z (Nat.shiftLeft zr b2)
    Nat.add
      (Bool.casesOn (Nat.beq zl 0) (
        let m1 := Nat.add (Nat.land (Nat.shiftRight e 32) 4294967295) 1
        let b1 := Nat.mul 4 (Nat.sub m1 s)
        let zlr := Nat.shiftRight zl b1
        let zll := Nat.sub zl (Nat.shiftLeft zlr b1)
        Nat.add (foldCell4 s zll) (Nat.shiftLeft (foldCell4 m1 zlr) 128)
      ) 0)
      (Nat.shiftLeft (Bool.casesOn (Nat.beq zr 0) (
        let m3 := Nat.add (Nat.land (Nat.shiftRight e 96) 4294967295) 1
        let b3 := Nat.mul 4 (Nat.sub m3 m2)
        let zrr := Nat.shiftRight zr b3
        let zrl := Nat.sub zr (Nat.shiftLeft zrr b3)
        Nat.add (foldCell4 m2 zrl) (Nat.shiftLeft (foldCell4 m3 zrr) 128)
      ) 0) 256)
  ) 0

theorem leaf4_4_32_eq (s e z : ℕ) : leaf4_4_32 s e z = halves4_32 2 s e z := by
  have h1 := stepKF4_32_eq 0 1 32 128 rfl rfl rfl (fun s _ z => foldCell4 s z) (fun _ _ _ => rfl)
  have h2 := stepKF4_32_eq 1 2 64 256 rfl rfl rfl _ h1 s e z
  rw [← h2]; unfold leaf4_4_32 stepKF4_32
  have hsh96 : Nat.shiftRight (Nat.shiftRight e 64) 32 = Nat.shiftRight e 96 := by
    change (e >>> 64) >>> 32 = e >>> 96
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  cases hbz : Nat.beq z 0 with
  | true => rfl
  | false => dsimp only; rw [hsh96]

def r8_4_32 : ℕ → ℕ → ℕ → ℕ :=
  stepKF4_32 4096 16384 (stepKF4_32 2048 8192 (stepKF4_32 1024 4096
    (stepKF4_32 512 2048 (stepKF4_32 256 1024 (stepKF4_32 128 512 leaf4_4_32)))))

theorem r8_4_32_eq (s e z : ℕ) : r8_4_32 s e z = halves4_32 8 s e z := by
  have h2 := leaf4_4_32_eq
  have h3 := stepKF4_32_eq 2 4 128 512 rfl rfl rfl _ h2
  have h4 := stepKF4_32_eq 3 8 256 1024 rfl rfl rfl _ h3
  have h5 := stepKF4_32_eq 4 16 512 2048 rfl rfl rfl _ h4
  have h6 := stepKF4_32_eq 5 32 1024 4096 rfl rfl rfl _ h5
  have h7 := stepKF4_32_eq 6 64 2048 8192 rfl rfl rfl _ h6
  exact stepKF4_32_eq 7 128 4096 16384 rfl rfl rfl _ h7 s e z

/-- Combine coprime mod-15 rough counts into mod-3 and mod-5 rough counts! -/
theorem count_mod15_to_3 (bin : ℕ → ℕ) (B j : ℕ) :
    count 3 B bin 1 1 j = count 15 B bin 1 1 j + count 15 B bin 1 4 j + count 15 B bin 1 7 j + count 15 B bin 1 13 j ∧
    count 3 B bin 1 2 j = count 15 B bin 1 2 j + count 15 B bin 1 8 j + count 15 B bin 1 11 j + count 15 B bin 1 14 j := by
  have h5 : ∀ t : Tuple B 1, (product t) % 5 ≠ 0 := fun t => by
    have hc : (product t).Coprime wheel := by simp only [product, Fin.prod_univ_one]; exact (t 0).prop.2
    have h5d : (5 : ℕ) ∣ wheel := by decide
    have hc5 := hc.coprime_dvd_right h5d
    rw [Nat.coprime_comm, (by norm_num : Nat.Prime 5).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero] at hc5
    exact hc5
  simp only [count_tuples]
  constructor <;> (
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply sum_congr rfl; intro t _
    have h5t := h5 t
    have hm15 : product t % 15 < 15 := Nat.mod_lt _ (by decide)
    have hm3 : product t % 3 = (product t % 15) % 3 := by omega
    have hm5 : product t % 5 = (product t % 15) % 5 := by omega
    by_cases hi : index bin t = j
    · simp only [hi, true_and]; rw [hm3]; rw [hm5] at h5t; interval_cases (product t % 15) <;> simp at h5t ⊢
    · simp [hi])

theorem count_mod15_to_5 (bin : ℕ → ℕ) (B j : ℕ) :
    count 5 B bin 1 1 j = count 15 B bin 1 1 j + count 15 B bin 1 11 j ∧
    count 5 B bin 1 2 j = count 15 B bin 1 2 j + count 15 B bin 1 7 j ∧
    count 5 B bin 1 3 j = count 15 B bin 1 8 j + count 15 B bin 1 13 j ∧
    count 5 B bin 1 4 j = count 15 B bin 1 4 j + count 15 B bin 1 14 j := by
  have h3 : ∀ t : Tuple B 1, (product t) % 3 ≠ 0 := fun t => by
    have hc : (product t).Coprime wheel := by simp only [product, Fin.prod_univ_one]; exact (t 0).prop.2
    have h3d : (3 : ℕ) ∣ wheel := by decide
    have hc3 := hc.coprime_dvd_right h3d
    rw [Nat.coprime_comm, (by norm_num : Nat.Prime 3).coprime_iff_not_dvd, Nat.dvd_iff_mod_eq_zero] at hc3
    exact hc3
  simp only [count_tuples]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl; intro t _
    have h3t := h3 t
    have hm15 : product t % 15 < 15 := Nat.mod_lt _ (by decide)
    have hm3 : product t % 3 = (product t % 15) % 3 := by omega
    have hm5 : product t % 5 = (product t % 15) % 5 := by omega
    by_cases hi : index bin t = j
    · simp only [hi, true_and]; rw [hm5]; rw [hm3] at h3t; interval_cases (product t % 15) <;> simp at h3t ⊢
    · simp [hi])

end O08DHistTile
end

section
namespace O08DEdgeTable
open Finset O08DLanes O08DWords O08DCompact

abbrev K : ℕ := 2 ^ 112
abbrev K2 : ℕ := 2 ^ 224

def mulK (a b : ℕ × ℕ) : ℕ × ℕ := (a.1 * b.1 / K, (a.2 * b.2 + K - 1) / K)
def oneK : ℕ × ℕ := (K, K)

def CoversAt (R j : ℕ) (p : ℕ × ℕ) : Prop :=
  (p.1 : ℝ) ≤ (K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ)) ∧
  (K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ)) ≤ (p.2 : ℝ)

theorem oneK_covers (R : ℕ) : CoversAt R 0 oneK := by
  simp [CoversAt, oneK]

theorem mulK_covers {R i j : ℕ} {a b : ℕ × ℕ} (ha : CoversAt R i a) (hb : CoversAt R j b) :
    CoversAt R (i + j) (mulK a b) := by
  have hk : (0 : ℝ) < K := by norm_num [K]
  have e : Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) =
      Real.exp ((i : ℝ) / (R : ℝ)) * Real.exp ((j : ℝ) / (R : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have p1 : (a.1 * b.1 / K : ℕ) * K ≤ a.1 * b.1 := Nat.div_mul_le_self _ K
  have p2 : a.2 * b.2 ≤ ((a.2 * b.2 + K - 1) / K) * K := by
    have hk0 : 0 < K := by decide
    have hdm := Nat.div_add_mod (a.2 * b.2 + K - 1) K
    have hml := Nat.mod_lt (a.2 * b.2 + K - 1) hk0
    rw [Nat.mul_comm] at hdm
    omega
  constructor
  · apply le_of_mul_le_mul_right _ hk
    have h1 : ((a.1 * b.1 / K : ℕ) : ℝ) * K ≤ (a.1 : ℝ) * b.1 := by exact_mod_cast p1
    have h2 : (a.1 : ℝ) * b.1 ≤ ((K : ℝ) * Real.exp ((i : ℝ) / (R : ℝ))) * ((K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ))) :=
      mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg hk.le (Real.exp_nonneg _))
    change ((a.1 * b.1 / K : ℕ) : ℝ) * K ≤ _
    rw [e]; linarith [h1, h2, show ((K : ℝ) * Real.exp ((i : ℝ) / (R : ℝ))) * ((K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ))) =
      (K : ℝ) * (Real.exp ((i : ℝ) / (R : ℝ)) * Real.exp ((j : ℝ) / (R : ℝ))) * K by ring]
  · apply le_of_mul_le_mul_right _ hk
    have h1 : (a.2 : ℝ) * b.2 ≤ (((a.2 * b.2 + K - 1) / K : ℕ) : ℝ) * K := by exact_mod_cast p2
    have h2 : ((K : ℝ) * Real.exp ((i : ℝ) / (R : ℝ))) * ((K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ))) ≤ (a.2 : ℝ) * b.2 :=
      mul_le_mul ha.2 hb.2 (mul_nonneg hk.le (Real.exp_nonneg _)) (le_trans (mul_nonneg hk.le (Real.exp_nonneg _)) ha.2)
    change _ ≤ (((a.2 * b.2 + K - 1) / K : ℕ) : ℝ) * K
    rw [e]; linarith [h1, h2, show ((K : ℝ) * Real.exp ((i : ℝ) / (R : ℝ))) * ((K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ))) =
      (K : ℝ) * (Real.exp ((i : ℝ) / (R : ℝ)) * Real.exp ((j : ℝ) / (R : ℝ))) * K by ring]

def limb192 (w i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight w (Nat.mul 192 i)) 6277101735386680763835789423207666416102355444464034512895

def accepts (n : ℕ) (v : ℕ → ℕ × ℕ) (b : ℕ × ℕ) : Prop :=
  v 0 = oneK ∧ ∀ i : Fin n, i.val ≠ 0 →
    let z := v (i.val / 2)
    v i = if i.val % 2 = 0 then mulK z z else mulK (mulK z z) b

instance (n : ℕ) (v : ℕ → ℕ × ℕ) (b : ℕ × ℕ) : Decidable (accepts n v b) := by
  unfold accepts; infer_instance

theorem accepted_covers {R n d : ℕ} {v : ℕ → ℕ × ℕ} {b : ℕ × ℕ} (ok : accepts n v b)
    (hb : CoversAt R d b) {i : ℕ} (hi : i < n) : CoversAt R (d * i) (v i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hz : i = 0
    · subst i; simpa only [Nat.mul_zero, ok.1] using oneK_covers R
    · have h := ih (i / 2) (by omega) (by omega)
      have r := ok.2 ⟨i, hi⟩ hz
      change v i = (if i % 2 = 0 then _ else _) at r
      rw [r]
      split_ifs with he
      · have e : i / 2 + i / 2 = i := by omega
        simpa only [← Nat.mul_add, e] using mulK_covers h h
      · have e : i / 2 + i / 2 + 1 = i := by omega
        have e' : d * (i / 2) + d * (i / 2) + d = d * i := by
          calc _ = d * (i / 2 + i / 2 + 1) := by ring
            _ = _ := congrArg (d * ·) e
        exact e' ▸ mulK_covers (mulK_covers h h) hb

/-- Ceiling of `(a * b) / 2^224`, used for vectorized 256-lane tile edges! -/
def ceilProd (a b : ℕ) : ℕ := (a * b + (K2 - 1)) >>> 224

theorem ceilProd_le (a b n : ℕ) : ceilProd a b ≤ n ↔ a * b ≤ n * K2 := by
  unfold ceilProd K2
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem prod_cutoff {R i j : ℕ} {a b : ℕ × ℕ} (hR : 0 < R)
    (ha : CoversAt R i a) (hb : CoversAt R j b)
    (heq : ceilProd a.1 b.1 = ceilProd a.2 b.2) {n : ℕ} (hn : 0 < n) :
    i + j ≤ ⌊(R : ℝ) * Real.log (n : ℝ)⌋₊ ↔ ceilProd a.1 b.1 ≤ n := by
  have hk2 : (0 : ℝ) < K2 := by norm_num [K2]
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (R : ℝ) * Real.log (n : ℝ) := mul_nonneg hRr.le (Real.log_nonneg (by exact_mod_cast hn))
  have hexp_eq : Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) =
      Real.exp ((i : ℝ) / (R : ℝ)) * Real.exp ((j : ℝ) / (R : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hk2_eq : (K2 : ℝ) = (K : ℝ) * (K : ℝ) := by norm_num [K, K2]
  have e : (K2 : ℝ) * Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) =
      ((K : ℝ) * Real.exp ((i : ℝ) / (R : ℝ))) * ((K : ℝ) * Real.exp ((j : ℝ) / (R : ℝ))) := by
    rw [hk2_eq, hexp_eq]; ring
  have hlo : (a.1 : ℝ) * b.1 ≤ (K2 : ℝ) * Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) := by
    rw [e]; exact mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) (mul_nonneg (by norm_num [K]) (Real.exp_nonneg _))
  have hhi : (K2 : ℝ) * Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) ≤ (a.2 : ℝ) * b.2 := by
    rw [e]; exact mul_le_mul ha.2 hb.2 (mul_nonneg (by norm_num [K]) (Real.exp_nonneg _))
      (le_trans (mul_nonneg (by norm_num [K]) (Real.exp_nonneg _)) ha.2)
  rw [Nat.le_floor_iff hnonneg, ← div_le_iff₀' hRr, Real.le_log_iff_exp_le hnr]
  constructor
  · intro hexp
    rw [ceilProd_le]
    have h1 : (a.1 : ℝ) * b.1 ≤ (n : ℝ) * K2 := by
      have := mul_le_mul_of_nonneg_left hexp hk2.le
      rw [mul_comm (K2 : ℝ) (n : ℝ)] at this
      exact hlo.trans this
    exact_mod_cast h1
  · intro hle
    have h2 : a.2 * b.2 ≤ n * K2 := (ceilProd_le a.2 b.2 n).mp (heq ▸ hle)
    have h2r : (a.2 : ℝ) * b.2 ≤ (n : ℝ) * K2 := by exact_mod_cast h2
    have h3 : (K2 : ℝ) * Real.exp (((i + j : ℕ) : ℝ) / (R : ℝ)) ≤ (K2 : ℝ) * n := by
      rw [mul_comm (K2 : ℝ) (n : ℝ)]; exact hhi.trans h2r
    exact le_of_mul_le_mul_left h3 hk2

/-- Vectorized 256-lane `ceilProd` at 288-bit stride: `lane 288 i (packedEnds W s) = ceilProd s (f i)`. -/
def packedEnds (w288 s : ℕ) : ℕ :=
  bindN (ones 288 256) fun m =>
  (((w288 * s + ((1 <<< 224) - 1) * m) >>> 224) &&& (((1 <<< 48) - 1) * m))

private theorem mul_add_pow_lt {a b k s f : ℕ} (hk : k ≤ a + b) (hs : s < 2 ^ a) (hf : f < 2 ^ b) :
    s * f + (2 ^ k - 1) < 2 ^ (a + b + 1) := by
  have h1 : s * f < 2 ^ (a + b) := by rw [pow_add]; exact Nat.mul_lt_mul'' hs hf
  calc s * f + (2 ^ k - 1)
      < 2 ^ (a + b) + 2 ^ k := Nat.add_lt_add_of_lt_of_le h1 (Nat.sub_le _ _)
    _ ≤ 2 ^ (a + b) + 2 ^ (a + b) := Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _
    _ = 2 ^ (a + b + 1) := by rw [← two_mul, pow_succ']

theorem two_pow_le_of_le {a b : ℕ} (h : a ≤ b) : (2 : ℕ) ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem two_pow_lt_of_lt {a b : ℕ} (h : a < b) : (2 : ℕ) ^ a < 2 ^ b :=
  Nat.pow_lt_pow_right (by decide) h

theorem packedEnds_eq {f : ℕ → ℕ} {s : ℕ} (hs : s < 2 ^ 158) (hf : ∀ i < 256, f i < 2 ^ 113) :
    packedEnds (packed 288 256 f) s = packed 288 256 (fun i => ceilProd s (f i)) := by
  have hsum : ∀ i < 256, s * f i + (2 ^ 224 - 1) < 2 ^ (158 + 113 + 1) := fun i hi =>
    mul_add_pow_lt (by decide) hs (hf i hi)
  have hpow288 : 2 ^ (158 + 113 + 1) ≤ 2 ^ 288 := two_pow_le_of_le (by decide)
  have hpow272 : 2 ^ (158 + 113 + 1) ≤ 2 ^ (48 + 224) := two_pow_le_of_le (by decide)
  have hcap : ∀ i < 256, s * f i + (2 ^ 224 - 1) < 2 ^ 288 := fun i hi =>
    (hsum i hi).trans_le hpow288
  have hsmall : ∀ i < 256, (s * f i + (2 ^ 224 - 1)) / 2 ^ 224 < 2 ^ 48 := fun i hi => by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)).mpr
    rw [← pow_add]
    exact (hsum i hi).trans_le hpow272
  have hm1 : ((1 <<< 224) - 1) * ones 288 256 = word (2 ^ 288) 256 (fun _ => 2 ^ 224 - 1) := by
    rw [Nat.mul_comm, Nat.one_shiftLeft, constant_eq 288 256 _ (by decide)]
  have hm2 : ((1 <<< 48) - 1) * ones 288 256 = word (2 ^ 288) 256 (fun _ => 2 ^ 48 - 1) := by
    rw [Nat.mul_comm, Nat.one_shiftLeft, constant_eq 288 256 _ (by decide)]
  have h48_lt : 2 ^ 48 < 2 ^ 288 := two_pow_lt_of_lt (by decide)
  apply extWord (by decide)
  · unfold packedEnds; rw [bindN_eq]
    refine Nat.and_le_right.trans_lt ?_
    rw [hm2]
    exact word_bound (2 ^ 288) 256 _ ((by decide : 0 < 2 ^ 48).trans h48_lt) (fun _ _ => (Nat.sub_le _ _).trans_lt h48_lt)
  · intro i hi
    have hsi : ceilProd s (f i) < 2 ^ 48 := by simpa [ceilProd, K2, Nat.shiftRight_eq_div_pow] using hsmall i hi
    exact hsi.trans h48_lt
  · intro i hi
    unfold packedEnds; rw [bindN_eq]
    rw [hm1, hm2]
    simpa only [packed, ceilProd, K2, Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft] using
      O08DWords.rounded_digit (w := 288) (n := 256) (k := 48) (shift := 224) f hi (by decide) hcap (hsmall i hi) (by decide)

def boundsWord (lower288 s : ℕ) : ℕ := compact 8 288 96 (packedEnds lower288 s)

theorem boundsWord_eq {f : ℕ → ℕ} {s : ℕ} (hs : s < 2 ^ 158) (hf : ∀ i < 256, f i < 2 ^ 113) :
    boundsWord (packed 288 256 f) s = packed 96 256 (fun i => ceilProd s (f i)) := by
  have hsmall : Fits 96 256 (fun i => ceilProd s (f i)) := by
    intro i hi
    dsimp only [ceilProd, K2]; rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)).mpr
    rw [← pow_add]
    have hpow : 2 ^ (158 + 113 + 1) ≤ 2 ^ (96 + 224) := two_pow_le_of_le (by decide)
    exact (mul_add_pow_lt (by decide) hs (hf i hi)).trans_le hpow
  rw [boundsWord, packedEnds_eq hs hf]
  exact compact_eq 8 288 96 (by decide) (by decide) _ hsmall

def clipB (B n x : ℕ) : ℕ :=
  bindN (ones 96 n) fun o =>
  bindN (x - o) fun v =>
  let biased := v + o * (2 ^ 30 - 1 - B)
  select 96 n v (o * B) ((biased >>> 30) &&& o)

theorem clipB_eq {B n : ℕ} (hB : B < 2 ^ 30) (f : ℕ → ℕ)
    (fit : ∀ i < n, f i ≤ 2 ^ 30) (pos : ∀ i < n, 0 < f i) :
    clipB B n (packed 96 n f) = packed 96 n (fun i => min B (f i - 1)) := by
  let g := fun i => f i - 1
  let y := fun i => g i + (2 ^ 30 - 1 - B)
  have small (i : ℕ) (hi : i < n) : g i < 2 ^ 30 := by
    have h1 := fit i hi; have h2 := pos i hi; show f i - 1 < 2 ^ 30; omega
  have yfit (i : ℕ) (hi : i < n) : y i < 2 ^ 96 :=
    (Nat.add_le_add_right (small i hi).le _).trans_lt (by omega)
  have fl (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = if g i ≤ B then 0 else 1 := by
    have h := small i hi
    simp only [y, Nat.shiftRight_eq_div_pow]
    split_ifs with v <;> omega
  have flag (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = 0 ∨ (y i >>> 30) % 2 ^ 1 = 1 := by
    rw [fl i hi]; split <;> simp
  have fpos : ∀ i < n, 1 ≤ f i := fun i hi => pos i hi
  have off : packed 96 n f - ones 96 n = packed 96 n g := by
    rw [ones_eq 96 n (by decide), pack_sub _ _ _ _ fpos]
  have hm1 : ones 96 n = mask 96 n 1 := by simp [mask]
  rw [clipB, bindN_eq, bindN_eq, off, constant_eq 96 n B (by decide), constant_eq 96 n (2 ^ 30 - 1 - B) (by decide), pack_add]
  dsimp only
  have hsl : ((packed 96 n y >>> 30) &&& ones 96 n) = O08DLanes.slice 96 n 30 1 (packed 96 n y) := by
    simp only [O08DLanes.slice, hm1]
  rw [hsl, slice_eq (by decide) 30 1 y yfit (by decide), select_eq (by decide) g (fun _ => B) _
    (fun i hi => (small i hi).trans (by decide)) (fun _ _ => hB.trans (by decide)) flag]
  apply Finset.sum_congr rfl
  intro i hi
  have h := fl i (Finset.mem_range.mp hi)
  change (if ((y i >>> 30) % 2 ^ 1) = 0 then g i else B) * _ = min B (g i) * _
  rw [h]
  by_cases low : g i ≤ B
  · rw [ite_eq_left low, ite_eq_left rfl, min_eq_right low]
  · rw [ite_eq_right low, ite_eq_right (by decide : ¬ (1 : ℕ) = 0), min_eq_left (le_of_not_ge low)]


/-- Vectorized 32-bit `boundsWord32` + `clipB32` (3x smaller than 96-bit!). -/
def boundsWord32 (lower288 s : ℕ) : ℕ := compact 8 288 32 (packedEnds lower288 s)

theorem boundsWord32_eq {f : ℕ → ℕ} {s : ℕ} (hs : s < 2 ^ 142) (hf : ∀ i < 256, f i < 2 ^ 113) :
    boundsWord32 (packed 288 256 f) s = packed 32 256 (fun i => ceilProd s (f i)) := by
  have hs158 : s < 2 ^ 158 := hs.trans (two_pow_lt_of_lt (by decide))
  have hsmall : Fits 32 256 (fun i => ceilProd s (f i)) := by
    intro i hi
    dsimp only [ceilProd, K2]; rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 224)).mpr
    rw [← pow_add]
    have hpow : 2 ^ (142 + 113 + 1) ≤ 2 ^ (32 + 224) := two_pow_le_of_le (by decide)
    exact (mul_add_pow_lt (by decide) hs (hf i hi)).trans_le hpow
  rw [boundsWord32, packedEnds_eq hs158 hf]
  exact compact_eq 8 288 32 (by decide) (by decide) _ hsmall

def clipB32 (B n x : ℕ) : ℕ :=
  bindN (ones 32 n) fun o =>
  bindN (x - o) fun v =>
  let biased := v + o * (2 ^ 30 - 1 - B)
  select 32 n v (o * B) ((biased >>> 30) &&& o)

theorem clipB32_eq {B n : ℕ} (hB : B < 2 ^ 30) (f : ℕ → ℕ)
    (fit : ∀ i < n, f i ≤ 2 ^ 30) (pos : ∀ i < n, 0 < f i) :
    clipB32 B n (packed 32 n f) = packed 32 n (fun i => min B (f i - 1)) := by
  let g := fun i => f i - 1
  let y := fun i => g i + (2 ^ 30 - 1 - B)
  have small (i : ℕ) (hi : i < n) : g i < 2 ^ 30 := by
    have h1 := fit i hi; have h2 := pos i hi; show f i - 1 < 2 ^ 30; omega
  have yfit (i : ℕ) (hi : i < n) : y i < 2 ^ 32 :=
    (Nat.add_le_add_right (small i hi).le _).trans_lt (by omega)
  have fl (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = if g i ≤ B then 0 else 1 := by
    have h := small i hi; simp only [y, Nat.shiftRight_eq_div_pow]; split_ifs with v <;> omega
  have flag (i : ℕ) (hi : i < n) : (y i >>> 30) % 2 ^ 1 = 0 ∨ (y i >>> 30) % 2 ^ 1 = 1 := by
    rw [fl i hi]; split <;> simp
  have fpos : ∀ i < n, 1 ≤ f i := fun i hi => pos i hi
  have off : packed 32 n f - ones 32 n = packed 32 n g := by
    rw [ones_eq 32 n (by decide), pack_sub _ _ _ _ fpos]
  have hm1 : ones 32 n = mask 32 n 1 := by simp [mask]
  rw [clipB32, bindN_eq, bindN_eq, off, constant_eq 32 n B (by decide), constant_eq 32 n (2 ^ 30 - 1 - B) (by decide), pack_add]
  dsimp only
  have hsl : ((packed 32 n y >>> 30) &&& ones 32 n) = O08DLanes.slice 32 n 30 1 (packed 32 n y) := by
    simp only [O08DLanes.slice, hm1]
  rw [hsl, slice_eq (by decide) 30 1 y yfit (by decide), select_eq (by decide) g (fun _ => B) _
    (fun i hi => (small i hi).trans (by decide)) (fun _ _ => hB.trans (by decide)) flag]
  apply Finset.sum_congr rfl; intro i hi
  have h := fl i (Finset.mem_range.mp hi)
  change (if ((y i >>> 30) % 2 ^ 1) = 0 then g i else B) * _ = min B (g i) * _
  rw [h]
  by_cases low : g i ≤ B
  · rw [ite_eq_left low, ite_eq_left rfl, min_eq_right low]
  · rw [ite_eq_right low, ite_eq_right (by decide : ¬ (1 : ℕ) = 0), min_eq_left (le_of_not_ge low)]

/-- Precomputed-mask fast `boundsWord32` + `clipB32` helper theorems! -/
def cStepFast (m sh1 sh2 x : ℕ) : ℕ :=
  Nat.add (Nat.land x m) (Nat.shiftLeft (Nat.land (Nat.shiftRight x sh1) m) sh2)

theorem cStepFast_eq (w h m x mk : ℕ) (hm : mk = mask (2 * w) m h) :
    cStepFast mk w h x = O08DCompact.one w h m x := by
  rw [cStepFast, O08DCompact.one, bindN_eq, hm]

theorem select32_fast_eq (v b180 fl : ℕ) :
    let m := Nat.sub (Nat.shiftLeft fl 32) fl
    Nat.lor (Nat.land b180 m) (Nat.land v (Nat.xor v (Nat.land v m))) = select 32 256 v b180 fl := by
  dsimp only; unfold select; rw [bindN_eq]
  have hm : Nat.sub (Nat.shiftLeft fl 32) fl = fl * ((1 <<< 32) - 1) := by
    change (fl <<< 32) - fl = fl * ((1 <<< 32) - 1)
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft, Nat.mul_sub_left_distrib, Nat.mul_one]
  change (b180 &&& Nat.sub (Nat.shiftLeft fl 32) fl) ||| (v &&& (v ^^^ (v &&& Nat.sub (Nat.shiftLeft fl 32) fl))) = _
  rw [hm]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
  cases v.testBit j <;> cases b180.testBit j <;> cases (fl * ((1 <<< 32) - 1)).testBit j <;> rfl

end O08DEdgeTable
end
