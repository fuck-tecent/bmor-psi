import Mathlib

namespace BoostCert
-- Each row has one digit. The extra bits accommodate sums of 324 weights.
def B : ℕ := 2^336
def H : ℕ := 2^335
def d (x i : ℕ) := (x >>> (336*i)) % B
def pack (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, s => f s
  | h+1, s => pack f h s + B^(2^h) * pack f h (s+2^h)
def isp (x : ℕ) : Bool := Nat.gcd x (Nat.factorial 700) == 1
def label (q : ℕ) : Bool :=
  let p := 2*q+1
  decide (5 ≤ p ∧ p ≤ 5832) &&
    (if p ≤ 77 then decide (Nat.Prime p) else Nat.gcd p (Nat.factorial 77) == 1)
-- For p = 2q+1, digit q+323 of the product with P is the score.
-- M marks misses in the reverse order, Z selects the high bit for legal labels.
def P := pack (fun j => if isp (463667 - 2*j) then 1 else 0) 12 0
def M := pack (fun j => if isp (457191 + 2*j) then 0 else B-1) 12 0
def Z := pack (fun j => if 323 ≤ j ∧ label (j-323) = true then H else 0) 12 0
def ones := pack (fun _ => 1) 12 0
def start := pack (fun i => if i < 324 then 1 else 0) 9 0
-- The 324 indices q are stored in 12-bit blocks, earliest first.
def pick (t : ℕ) := (0x839B033DA6A70563F595A9FCA6A3F63AA4149A70157AC84316715973A060B1213B5547A7249A3AA8F3622CF9E165C0217A172B3A22816BC783A3A8E2B369C312B8FA5CC1B9A824A75A81AD362AB355A67807D13B05920DA0D7D1A6A8D39D719B6FE0A5083A173B914A7A94105407981944EC2AB22E6FE0A80861AF60309E5B211C5DC0634343E12AE00F0830A5A0D06F25428B059320ACB14A3E65402216ED28A04B9590A87A92310715DC18E0633F537E5C608D28A51C2219AE0E92D37A99C062014A6BC25E1FA4776448E258D22E5DB0A575B53D19D3033C5A5E267AB398362D40A21FAB20A528A08D2543E707232922152B48262D24E42FA0D09E2D36ED19D6123B68F77946DB9C888544F78377CA375DC1FA7BF6BC6FFA199D7AB36F9AE26446127834133E74283662D554992F4D435627F06244F51C5C6B34A0D84941920D3BC08D69E24932632927F62D1DC8AC64423192F6127616032602D30B02E522A9151DC87960809C0FE4923566786AAA1DB4B51C6E35100BFA73A9EAAF91573E0862070744A4A223786C549228416B7A30069382DF0B330F98CA2C9C83695F0AB3A0D47A00B5F467154F1949E13230E793C3FB33F6E363003597E6F231500EB4F6E96D502C9602C0A503119C9A5BA920239576FEA262270AD28A0E42819EA567A7171A2AE713 >>> (12*t)) % 4096
def w : ℕ → ℕ
  | 0 => start
  | t+1 => w t + (w t &&& (M >>> (336*(2915-pick t))))
-- Adding H-1-a sets the high bit exactly for scores strictly above a.
def check (t : ℕ) : Bool :=
  let x := w t
  let q := pick t
  let y := x*P
  let a := 2*d y (q+323)
  label q && decide (x < B^324) && decide (a < H) &&
    ((y + ones*(H-1-a)) &&& Z == 0)
def allOk : ℕ → Bool
  | 0 => true
  | t+1 => allOk t && check t
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem verified : allOk 324 = true ∧ d (w 324) 96 = 2^307 := by decide +kernel
theorem bp : 0 < B := Nat.two_pow_pos _
theorem de (x i : ℕ) : d x i = x / B^i % B := by
  rw [d, Nat.shiftRight_eq_div_pow, B, pow_mul]
theorem dl (x i : ℕ) : d x i < B := Nat.mod_lt _ bp

theorem da (x y k : ℕ) (h : ∀ i ≤ k, d x i + d y i < B) :
    d (x+y) k = d x k + d y k := by
  have e (n : ℕ) (hn : n ≤ k) : (x+y)/B^n = x/B^n + y/B^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div bp]
      have a := h n (by omega)
      rw [de, de] at a
      rw [ite_eq_right (by omega)]
      simp
  have a := h k le_rfl
  simp only [de] at a ⊢
  rw [e k le_rfl, Nat.add_mod, Nat.mod_eq_of_lt a]

theorem dm (x c k : ℕ) (h : ∀ i ≤ k, d x i * c < B) :
    d (x*c) k = d x k * c := by
  have e (n : ℕ) (hn : n ≤ k) : (x*c)/B^n = x/B^n * c := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih (by omega)]
      have a := h n (by omega)
      rw [de] at a
      generalize x / B^n = u at *
      refine ((Nat.div_mod_unique (c := u % B * c) bp).2 ?_).1
      exact ⟨by rw [← mul_assoc, ← add_mul, Nat.mod_add_div], a⟩
  have a := h k le_rfl
  simp only [de] at a ⊢
  rw [e k le_rfl, ← Nat.mod_mul_mod, Nat.mod_eq_of_lt a]

theorem dand (x y i : ℕ) : d (x &&& y) i = d x i &&& d y i := by
  simp only [d, B, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow]

theorem dshift (x i j : ℕ) : d (x >>> (336*j)) i = d x (j+i) := by
  simp only [d, mul_add, Nat.shiftRight_add]
theorem dmod (x i n : ℕ) (h : i < n) : d (x % B^n) i = d x i := by
  have e (y : ℕ) : d y i = y % B^(i+1) / B^i := by
    rw [de, pow_succ, Nat.mod_mul_right_div_self]
  rw [e, e x, Nat.mod_mod_of_dvd _ (pow_dvd_pow B h)]

theorem pack_lt (f : ℕ → ℕ) (hf : ∀ j, f j < B) (h s : ℕ) :
    pack f h s < B^(2^h) := by
  induction h generalizing s with
  | zero => simpa [pack] using hf s
  | succ h ih =>
    rw [pack, pow_succ 2, mul_two, pow_add]
    have a := ih s
    have b := Nat.mul_le_mul_left (B^(2^h)) (ih (s+2^h))
    rw [Nat.mul_succ] at b
    omega

theorem dp (f : ℕ → ℕ) (hf : ∀ j, f j < B) (h s i : ℕ) (hi : i < 2^h) :
    d (pack f h s) i = f (s+i) := by
  induction h generalizing s i with
  | zero =>
    have : i = 0 := by simpa using hi
    simp [this, pack, de, Nat.mod_eq_of_lt (hf s)]
  | succ h ih =>
    rw [pack]
    have ha := pack_lt f hf h s
    by_cases a : i < 2^h
    · rw [← dmod _ i _ a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      exact ih s i a
    · rw [pow_succ, mul_two] at hi
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a)
      rw [de, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (pow_pos bp _),
        Nat.div_eq_of_lt ha, zero_add, ← de, ih _ _ (by omega), Nat.add_assoc]
theorem primeTest {x n : ℕ} (hx : 2 ≤ x) (lo : n < x) (hi : x < (n+1)*(n+1)) :
    (Nat.gcd x (Nat.factorial n) == 1) = true ↔ Nat.Prime x := by
  rw [beq_iff_eq]
  constructor
  · intro e
    refine Nat.prime_def_le_sqrt.mpr ⟨hx, ?_⟩
    intro m hm hmn hd
    have h := Nat.sqrt_lt.mpr hi
    have u := Nat.dvd_gcd hd (Nat.dvd_factorial (by omega) (show m ≤ n by omega))
    rw [e, Nat.dvd_one] at u
    omega
  · intro hp
    rw [← Nat.coprime_iff_gcd_eq_one, hp.coprime_iff_not_dvd, hp.dvd_factorial]
    omega

theorem ispec (x : ℕ) (h : 450000 ≤ x) (g : x ≤ 470000) :
    isp x = true ↔ Nat.Prime x :=
  primeTest (by omega) (by omega) (by omega)

theorem lab (q : ℕ) :
    label q = true ↔ 5 ≤ 2*q+1 ∧ 2*q+1 ≤ 5832 ∧ Nat.Prime (2*q+1) := by
  simp only [label, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : 2*q+1 ≤ 77
  · rw [ite_eq_left h, decide_eq_true_eq, and_assoc]
  rw [ite_eq_right h]
  by_cases h' : 2*q+1 ≤ 5832
  · rw [primeTest (by omega) (by omega) (by omega), and_assoc]
  simp [h']

theorem b1 : 1 < B := by decide +kernel
theorem bh : B = H+H := by decide +kernel
theorem bh' : 324*2^324 < H := by decide +kernel

theorem pd (j : ℕ) (hj : j < 4096) :
    d P j = if Nat.Prime (463667-2*j) then 1 else 0 := by
  unfold P
  rw [dp _ (by intro i; split <;> have := b1 <;> omega) _ _ _ hj, zero_add,
    ite_congr (propext (ispec (463667-2*j) (by omega) (by omega))) (fun _ => rfl) (fun _ => rfl)]

theorem md (j : ℕ) (hj : j < 4096) :
    d M j = if Nat.Prime (457191+2*j) then 0 else B-1 := by
  unfold M
  rw [dp _ (by intro i; split <;> have := b1 <;> omega) _ _ _ hj, zero_add,
    ite_congr (propext (ispec (457191+2*j) (by omega) (by omega))) (fun _ => rfl) (fun _ => rfl)]

theorem zd (q : ℕ) (hq : label q = true) : d Z (q+323) = H := by
  have u := (lab q).mp hq
  have hj : q+323 < 4096 := by omega
  unfold Z
  rw [dp _ (by intro i; split <;> have := bh <;> have := b1 <;> omega) _ _ _ hj, zero_add,
    ite_eq_left (by simp [hq])]

theorem od (j : ℕ) (hj : j < 4096) : d ones j = 1 :=
  dp _ (fun _ => b1) _ _ _ hj

theorem sd (i : ℕ) (hi : i < 324) : d start i = 1 := by
  unfold start
  rw [dp _ (by intro i; split <;> have := b1 <;> omega) _ _ _ (show i < 512 by omega),
    zero_add, ite_eq_left hi]
theorem term (v n j : ℕ) (hv : v ≤ 2^324) (hj : j < 4096) :
    d (B^n * (P*v)) j = if n ≤ j then d P (j-n) * v else 0 := by
  split
  next h =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [de, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (pow_pos bp _),
      ← de, Nat.add_sub_cancel_left, dm]
    intro k hk
    rw [pd k (by omega)]
    split <;> simp only [one_mul, zero_mul] <;> have := bh <;> have := bh' <;> omega
  next h =>
    rw [← dmod _ j n (by omega), Nat.mul_mod_right]
    simp [de]

theorem conv (x n : ℕ) (hx : ∀ i < 324, d x i ≤ 2^324) (hn : n ≤ 324)
    (j : ℕ) (hj : j < 4096) :
    d (x % B^n * P) j ≤ n*2^324 ∧
    d (x % B^n * P) j =
      ∑ i ∈ Finset.range n, if i ≤ j then d P (j-i) * d x i else 0 := by
  induction n generalizing j with
  | zero => simp [de, Nat.mod_one]
  | succ n ih =>
    have ht (k : ℕ) (hk : k < 4096) : d (B^n * (P*d x n)) k ≤ 2^324 := by
      have a := hx n hn
      rw [term _ _ _ a hk, pd _ (by omega)]
      split_ifs <;> simp [a]
    have eq : x % B^(n+1) * P = x % B^n * P + B^n * (P*d x n) := by
      rw [pow_succ, Nat.mod_mul, de]
      ring
    have hi := ih (by omega) j hj
    rw [eq, da, Finset.sum_range_succ]
    · constructor
      · have u := ht j hj
        rw [Nat.succ_mul]
        omega
      · rw [hi.2, term _ _ _ (hx _ hn) hj]
    · intro i hi'
      have a := (ih (by omega) i (by omega)).1
      have b := ht i (by omega)
      have c := Nat.mul_le_mul_right (2^324) hn
      rw [Nat.succ_mul] at c
      have := bh
      have := bh'
      omega

theorem noHigh (z : ℕ) (hz : z < B) (e : z &&& H = 0) : z < H := by
  unfold H at e
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq] at e
  by_contra! h
  have a : z / H = 1 := Nat.div_eq_of_lt_le (by simpa using h) (by rw [bh] at hz; omega)
  unfold H at a
  rw [a] at e
  exact (by decide +kernel : (decide ((1:ℕ) % 2 = 1)).toNat * 2^335 ≠ 0) e

theorem compareDigits (y a q : ℕ) (hy : ∀ i < 4096, d y i < H)
    (ha : a < H) (hq : label q = true)
    (e : (y + ones*(H-1-a)) &&& Z = 0) : d y (q+323) ≤ a := by
  have h := (lab q).mp hq
  have hj : q+323 < 4096 := by omega
  have onesEq (i : ℕ) (hi : i < 4096) : d (ones*(H-1-a)) i = H-1-a := by
    rw [dm, od _ hi, one_mul]
    intro j hj'
    rw [od _ (by omega), one_mul]
    have := bh
    omega
  have e' := congrArg (fun z => d z (q+323)) e
  rw [dand, zd q hq, show d 0 (q+323) = 0 by simp [de]] at e'
  have u := noHigh _ (dl _ _) e'
  rw [da, onesEq _ hj] at u
  · omega
  · intro i hi
    rw [onesEq _ (by omega)]
    have := hy i (by omega)
    have := bh
    omega
theorem ok (t : ℕ) (ht : t < 324) :
    ((label (pick t) = true ∧ w t < B^324) ∧ 2*d (w t*P) (pick t+323) < H) ∧
      (w t*P + ones*(H-1-2*d (w t*P) (pick t+323))) &&& Z = 0 := by
  have aux (n : ℕ) (hn : allOk n = true) (h : t < n) : check t = true := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [allOk, Bool.and_eq_true] at hn
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e | l
      · exact e.symm ▸ hn.2
      · exact ih hn.1 l
  simpa only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using aux 324 verified.1 ht

def f (t : ℕ) := 2*pick t+1
abbrev hit (p i : ℕ) := Nat.Prime (463022+2*i-p)
def count (t i : ℕ) := ((Finset.range t).filter (fun j => hit (f j) i)).card
def score (t p : ℕ) :=
  ∑ i ∈ Finset.range 324, if hit p i then (2 : ℕ)^(t-count t i) else 0

theorem cnt (t i : ℕ) : count t i ≤ t :=
  (Finset.card_filter_le _ _).trans (by simp)

theorem cntStep (t i : ℕ) :
    count (t+1) i = count t i + if hit (f t) i then 1 else 0 := by
  unfold count
  rw [Finset.range_add_one, Finset.filter_insert]
  split <;> simp

theorem upd (t i : ℕ) (ht : t < 324) (hi : i < 324) :
    d (w t &&& (M >>> (336*(2915-pick t)))) i =
      if hit (f t) i then 0 else d (w t) i := by
  have hq := (lab _).mp (ok t ht).1.1.1
  rw [dand, dshift, md _ (by omega)]
  have e : 457191+2*(2915-pick t+i) = 463022+2*i-f t := by unfold f; omega
  rw [e]
  unfold hit
  split
  · exact Nat.and_zero _
  · rw [show B-1 = 2^336-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (dl _ _)

theorem weight (t : ℕ) (ht : t ≤ 324) (i : ℕ) (hi : i < 324) :
    d (w t) i = 2^(t-count t i) := by
  induction t generalizing i with
  | zero => rw [w, sd i hi, Nat.zero_sub, pow_zero]
  | succ t ih =>
    rw [w, da]
    · rw [upd t i ht hi, ih (by omega) i hi, cntStep]
      split
      · simp
      · have he : t+1-(count t i+0) = t-count t i+1 := by have := cnt t i; omega
        rw [he, pow_succ, mul_two]
    · intro j hj
      have hj' : j < 324 := by omega
      rw [upd t j ht hj', ih (by omega) j hj']
      have hb : (2:ℕ)^(t-count t j) ≤ 2^324 :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have := bh
      have := bh'
      split <;> omega

theorem wb (t : ℕ) (ht : t < 324) (i : ℕ) (hi : i < 324) :
    d (w t) i ≤ 2^324 := by
  rw [weight t ht.le i hi]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem scoreEq (t q : ℕ) (ht : t < 324) (hq : label q = true) :
    score t (2*q+1) = d (w t*P) (q+323) := by
  have u := (lab _).mp hq
  have e := (conv _ 324 (wb t ht) le_rfl (q+323) (by omega)).2
  rw [Nat.mod_eq_of_lt (ok t ht).1.1.2] at e
  rw [e, score]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [ite_eq_left (show i ≤ q+323 by omega), pd _ (by omega),
    weight t ht.le i hi, show 463667-2*(q+323-i) = 463022+2*i-(2*q+1) by omega]
  unfold hit
  split <;> simp

theorem legal (t : ℕ) (ht : t ∈ Finset.range 324) :
    f t ∈ (Finset.Icc 5 5832).filter Nat.Prime ∧
      ∀ p ∈ (Finset.Icc 5 5832).filter Nat.Prime, score t p ≤ 2*score t (f t) := by
  rw [Finset.mem_range] at ht
  obtain ⟨⟨⟨hl, hw⟩, ha⟩, hc⟩ := ok t ht
  obtain ⟨h1,h2,h3⟩ := (lab _).mp hl
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1,h2⟩,h3⟩, ?_⟩
  intro p hp
  obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hp1
  obtain ⟨q,rfl⟩ := hp2.odd_of_ne_two (by omega)
  have hq : label q = true := (lab q).mpr ⟨lo,hi,hp2⟩
  rw [scoreEq _ _ ht hq, f, scoreEq _ _ ht hl]
  refine compareDigits _ _ _ ?_ ha hq hc
  intro i hi
  have e := (conv _ 324 (wb t ht) le_rfl i hi).1
  rw [Nat.mod_eq_of_lt hw] at e
  exact e.trans_lt bh'

theorem small (c : ℕ) (e : (2:ℕ)^(324-c) = 2^307) : c < 18 := by
  have hh := Nat.pow_right_injective (by decide : 2 ≤ 2) e
  omega

theorem few : count 324 96 < 18 :=
  small _ ((weight 324 le_rfl 96 (by decide)).symm.trans verified.2)

end BoostCert

open BoostCert

theorem Conjectures.Cuts.Refute6d37844a9020e933af409212 : ¬ (by
  classical
  exact
    ∀ k : ℕ, 18 ≤ k →
      let N : ℕ := 2 ^ k
      ∀ n : ℕ, N ≤ n → n < 2*N → Even n →
        let I := Finset.range (k^2)
        let D := (Finset.Icc 5 (k^3)).filter Nat.Prime
        let hit := fun p i : ℕ => Nat.Prime (n+2*i-p)
        ∀ f : ℕ → ℕ,
          let count := fun t i : ℕ => ((Finset.range t).filter (fun j => hit (f j) i)).card
          let score := fun t p : ℕ => ∑ i ∈ I, if hit p i then (2 : ℕ)^(t-count t i) else 0
          (∀ t ∈ I, f t ∈ D ∧ ∀ q ∈ D, score t q ≤ 2 * score t (f t)) →
          ∀ i ∈ I, k ≤ count (k^2) i) := by
  intro h
  have hs := h 18 le_rfl 463022 (by decide) (by decide) (by exact ⟨231511, rfl⟩) f
  have bad : 18 ≤ count 324 96 := hs legal 96 (Finset.mem_range.mpr (by decide))
  exact (Nat.not_le.mpr few) bad
