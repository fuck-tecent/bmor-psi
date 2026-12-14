import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Binary
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Lifting

/-! Bitset translation for the additive group of binary words. -/

namespace PosSplit.Slab

private def lowBlocks (s j : ℕ) : ℕ :=
  Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 1 s)) 1)
    (Nat.add (Nat.shiftLeft 1 (Nat.shiftLeft 1 j)) 1)

private def exchange (s j T : ℕ) : ℕ :=
  let d := Nat.shiftLeft 1 j
  let l := lowBlocks s j
  Nat.lor (Nat.shiftLeft (Nat.land T l) d) (Nat.land (Nat.shiftRight T d) l)

private def stages (s p T : ℕ) : ℕ → ℕ :=
  Nat.rec T fun j x =>
    if Nat.beq (Nat.land p (Nat.shiftLeft 1 j)) 0 then x else exchange s j x

/-- Translate a bitset by XOR with p on the low 2^s positions. -/
def perm (s p T : ℕ) : ℕ := stages s p T s

private theorem mask_eq {s j : ℕ} (hj : j < s) :
    lowBlocks s j + (lowBlocks s j <<< 2^j) = 2^(2^s) - 1 := by
  have hdiv : (2^(2^j) + 1) ∣ 2^(2^s) - 1 := by
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one 2 (Nat.pow_dvd_pow 2 hj))
    rw [pow_succ, pow_mul]
    refine ⟨2^(2^j) - 1, ?_⟩
    have h : 0 < 2^(2^j) := by positivity
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]
    omega
  change ((1 <<< (1 <<< s)) - 1) / ((1 <<< (1 <<< j)) + 1) +
      ((((1 <<< (1 <<< s)) - 1) / ((1 <<< (1 <<< j)) + 1)) <<< 2^j) = _
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [add_comm, ← Nat.mul_succ, Nat.div_mul_cancel hdiv]

private theorem lowBlocks_bit {s j i : ℕ} (hj : j < s) (hi : i < 2^s) :
    (lowBlocks s j).testBit i = !i.testBit j := by
  have he := mask_eq hj
  have hs : 0 < 2^(2^s) := by positivity
  have hx : lowBlocks s j <<< 2^j < 2^(2^s) := by omega
  have hm : lowBlocks s j = 2^(2^s) - ((lowBlocks s j <<< 2^j)+1) := by omega
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [hm, Nat.testBit_two_pow_sub_succ hx, Nat.testBit_shiftLeft, decide_eq_true hi,
      Bool.true_and]
    by_cases h : i < 2^j
    · rw [decide_eq_false h.not_ge, Bool.false_and, Nat.testBit_lt_two_pow h]
    · have hp := Nat.two_pow_pos j
      have ha := Nat.testBit_two_pow_add_eq (i-2^j) j
      rw [Nat.add_sub_of_le (not_lt.mp h)] at ha
      rw [decide_eq_true (not_lt.mp h), Bool.true_and, ih _ (Nat.sub_lt (by omega) hp) (lt_of_le_of_lt (Nat.sub_le _ _) hi), ← ha]

private theorem xor_add {i j : ℕ} (h : i.testBit j = false) : i ^^^ (2^j) = 2^j + i := by
  have he : Even (i / 2^j) := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    rw [Nat.even_iff]
    have hn : ¬ i / 2^j % 2 = 1 := of_decide_eq_false h
    omega
  conv => lhs; rw [← Nat.div_add_mod (i ^^^ 2^j) (2^j)]
  rw [Nat.xor_div_two_pow, Nat.div_self (Nat.two_pow_pos j), Nat.xor_one_of_even he,
    Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero, Nat.mul_succ]
  have hq := Nat.div_add_mod i (2^j)
  omega

private theorem exchange_bit {s j i T : ℕ} (hj : j < s) (hi : i < 2^s) :
    (exchange s j T).testBit i = T.testBit (i ^^^ 2^j) := by
  change (((T &&& lowBlocks s j) <<< (1 <<< j)) |||
    ((T >>> (1 <<< j)) &&& lowBlocks s j)).testBit i = _
  rw [Nat.shiftLeft_eq 1 j, one_mul, Nat.testBit_or, Nat.testBit_shiftLeft,
    Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, lowBlocks_bit hj hi]
  by_cases hi' : i < 2^j
  · rw [decide_eq_false hi'.not_ge, Bool.false_and, Bool.false_or, Nat.testBit_lt_two_pow hi',
      xor_add (Nat.testBit_lt_two_pow hi')]
    simp
  have hl : 2^j ≤ i := not_lt.mp hi'
  have ha := Nat.testBit_two_pow_add_eq (i-2^j) j
  rw [Nat.add_sub_of_le hl] at ha
  rw [decide_eq_true hl, Bool.true_and, lowBlocks_bit hj (show i-2^j < 2^s from lt_of_le_of_lt (Nat.sub_le _ _) hi), ← ha]
  cases h : i.testBit j with
  | false => simp [xor_add h]
  | true =>
    have hbit : (i-2^j).testBit j = false := by
      rw [h] at ha
      simpa using ha.symm
    have hsub : i ^^^ 2^j = i-2^j := by
      have he := xor_add hbit
      rw [Nat.add_sub_of_le hl] at he
      conv => lhs; lhs; rw [← he]
      rw [Nat.xor_xor_cancel_right]
    simp [hsub]

private theorem mask_succ (p j : ℕ) :
    p % 2^(j+1) = if p.testBit j then (2^j ^^^ (p % 2^j)) else p % 2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rcases lt_trichotomy i j with h|rfl|h
  · split <;> simp [Nat.testBit_mod_two_pow, Nat.testBit_xor,
      h, h.ne', h.trans (Nat.lt_succ_self j)]
  · split <;> simp_all [Nat.testBit_mod_two_pow, Nat.testBit_xor]
  · split <;> simp [Nat.testBit_mod_two_pow, Nat.testBit_xor,
      not_lt.mpr h.le, h.ne, h.not_ge]

private theorem stages_bit {s k p T i : ℕ} (hk : k ≤ s) (hi : i < 2^s) :
    (stages s p T k).testBit i = T.testBit (i ^^^ (p % 2^k)) := by
  induction k generalizing i with
  | zero =>
    change T.testBit i = _
    rw [pow_zero, Nat.mod_one, Nat.xor_zero]
  | succ j ih =>
    change (if Nat.beq (p &&& (1 <<< j)) 0 then stages s p T j
      else exchange s j (stages s p T j)).testBit i = _
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow, mask_succ]
    cases h : p.testBit j with
    | false =>
      simp only [Bool.toNat_false, zero_mul, Bool.false_eq_true, ↓reduceIte,
        show Nat.beq 0 0 = true by rfl]
      exact ih (by omega) hi
    | true =>
      have nz : Nat.beq (2^j) 0 = false := by
        change (2^j == (0 : ℕ)) = false
        exact beq_eq_false_iff_ne.mpr (Nat.two_pow_pos j).ne'
      simp only [Bool.toNat_true, one_mul, nz, Bool.false_eq_true, ↓reduceIte]
      rw [exchange_bit hk hi, ih (by omega)
        (Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide) hk)), Nat.xor_assoc]

theorem perm_bit {s p T i : ℕ} (hp : p < 2^s) (hi : i < 2^s) :
    (perm s p T).testBit i = T.testBit (i ^^^ p) := by
  rw [perm, stages_bit le_rfl hi, Nat.mod_eq_of_lt hp]

end PosSplit.Slab

/-!
Bézout certificates for the small-degree exception. The interior word `w`
stores the parity of the coefficients, with bit zero for the coefficient
of X. The endpoint coefficients are supplied separately. A certificate
contains, in each successive byte, the two coefficients of the Bézout
multipliers at the corresponding index, reduced modulo 13.
-/

namespace PosSplit.Tiny
open Polynomial Finset

def digit (n a b w i : ℕ) : ℕ :=
  if i = 0 then a else if i = n then b else if i < n then
    if w.testBit (i-1) then 1 else 2
  else 0

noncomputable def lift (n a b w : ℕ) : Polynomial ℤ :=
  ofCoeffs n fun i => digit n a b w i

theorem coeff_lift (n a b w i : ℕ) : (lift n a b w).coeff i = (digit n a b w i:ℤ) := by
  by_cases hi : i ≤ n
  · exact coeff_ofCoeffs n _ hi
  · have h0 : digit n a b w i = 0 := by
      simp [digit, show i ≠ 0 by omega, show i ≠ n by omega, show ¬i < n by omega]
    simp [lift, ofCoeffs, Finsupp.single_apply, hi, h0]

theorem coeff_lift_zero (n a b w : ℕ) : (lift n a b w).coeff 0 = a := by
  rw [coeff_lift, digit, ite_eq_left rfl]

theorem coeff_lift_last {n : ℕ} (hn : 0 < n) (a b w : ℕ) :
    (lift n a b w).coeff n = b := by
  rw [coeff_lift, digit, ite_eq_right hn.ne', ite_eq_left rfl]

theorem degree_lift {n a b w : ℕ} (hn : 0 < n) (hb : 0 < b) :
    (lift n a b w).natDegree = n := by
  refine natDegree_ofCoeffs ?_
  simp [digit, hn.ne', hb.ne']

theorem binary_lift (n a b w : ℕ) : Binary (lift n a b w) n := by
  intro i hi hi'
  rw [coeff_lift, digit, ite_eq_right hi.ne', ite_eq_right hi'.ne, ite_eq_left hi']
  split <;> simp

private def revDigit (n a b w i : ℕ) : ℕ :=
  if i ≤ n then digit n a b w (n-i) else 0

private theorem coeff_rev {n a b w : ℕ} (hn : 0 < n) (hb : 0 < b) (i : ℕ) :
    (lift n a b w).reverse.coeff i = (revDigit n a b w i : ℤ) := by
  have hd : (lift n a b w).natDegree = n := degree_lift hn hb
  by_cases hi : i ≤ n
  · rw [coeff_reverse, hd, revAt_le hi, coeff_lift, revDigit, ite_eq_left hi]
  · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt
        (hd.trans_lt (lt_of_not_ge hi))), revDigit, ite_eq_right hi, Nat.cast_zero]

private def bytePart (n c s i : ℕ) : ℕ :=
  if i < n then (c >>> (8*i + 4*s)) % 16 else 0

private noncomputable def multiplier (n c s : ℕ) : Polynomial ℤ :=
  ofCoeffs (n-1) fun i => bytePart n c s i

private theorem coeff_multiplier {n : ℕ} (hn : 0 < n) (c s i : ℕ) :
    (multiplier n c s).coeff i = (bytePart n c s i : ℤ) := by
  by_cases hi : i ≤ n-1
  · exact coeff_ofCoeffs (n-1) _ hi
  · have h0 : bytePart n c s i = 0 := by simp [bytePart, show ¬i < n by omega]
    simp [multiplier, ofCoeffs, Finsupp.single_apply, hi, h0]

private theorem degree_multiplier {n : ℕ} (hn : 0 < n) (c s : ℕ) :
    (multiplier n c s).natDegree ≤ n-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_multiplier hn, bytePart, ite_eq_right (show ¬i < n by omega), Nat.cast_zero]

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => accum f i + f i

private theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum, ih, sum_range_succ]

private def convolution (n a b w c i : ℕ) : ℕ :=
  accum (fun j => bytePart n c 0 j * digit n a b w (i-j) +
    bytePart n c 1 j * revDigit n a b w (i-j)) (i+1)

private theorem coeff_convolution {n a b w : ℕ} (hn : 0 < n) (hb : 0 < b) (c i : ℕ) :
    (multiplier n c 0 * lift n a b w + multiplier n c 1 * (lift n a b w).reverse).coeff i =
      (convolution n a b w c i : ℤ) := by
  rw [coeff_add, coeff_mul, coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
      (multiplier n c 0).coeff j * (lift n a b w).coeff k),
    Nat.sum_antidiagonal_eq_sum_range_succ (fun j k =>
      (multiplier n c 1).coeff j * (lift n a b w).reverse.coeff k),
    ← sum_add_distrib, convolution, accum_eq, Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  rw [coeff_multiplier hn, coeff_multiplier hn, coeff_lift, coeff_rev hn hb]
  push_cast
  rfl

def checkBezout (n a b w c : ℕ) : Bool :=
  (List.range (2*n)).all fun i =>
    convolution n a b w c i % 13 == (if i = 0 then 1 else 0)

theorem checkBezout_sound {n a b w c : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hc : checkBezout n a b w c = true) :
    IsCoprime ((lift n a b w).map (Int.castRingHom (ZMod 13)))
      ((lift n a b w).reverse.map (Int.castRingHom (ZMod 13))) := by
  let φ := Int.castRingHom (ZMod 13)
  refine ⟨(multiplier n c 0).map φ, (multiplier n c 1).map φ, ?_⟩
  rw [← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add]
  ext i
  rw [coeff_map, coeff_one]
  by_cases hi : i < 2*n
  · rw [coeff_convolution hn hb]
    change ((↑(convolution n a b w c i) : ℤ) : ZMod 13) = _
    have h := beq_iff_eq.mp (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
    rw [Int.cast_natCast]
    split_ifs with he
    · rw [← Nat.cast_one (R := ZMod 13), ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      simpa only [ite_eq_left he] using h
    · rw [← Nat.cast_zero (R := ZMod 13), ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      simpa only [ite_eq_right he] using h
  · have hl : (lift n a b w).natDegree = n := degree_lift hn hb
    have hr : (lift n a b w).reverse.natDegree ≤ n := (reverse_natDegree_le _).trans_eq hl
    rw [coeff_eq_zero_of_natDegree_lt ((natDegree_add_le _ _).trans_lt
      (max_lt (natDegree_mul_le.trans_lt ?_) (natDegree_mul_le.trans_lt ?_))),
      map_zero, ite_eq_right (show i ≠ 0 by omega)]
    · have := degree_multiplier hn c 0
      omega
    · have := degree_multiplier hn c 1
      omega

def checkLift (n a b w c : ℕ) : Bool :=
  checkBezout n a b w c &&
  ((List.range (n+1)).any fun i => digit n a b w i != digit n a b w (n-i)) &&
  ((a != 2) || (b != 4) || ((List.range (n-1)).any fun i => digit n a b w (i+1) == 1))

theorem checkLift_sound {n a b w c : ℕ} (hn : 0 < n) (hb : 0 < b)
    (hc : checkLift n a b w c = true) :
    (lift n a b w).reverse ≠ lift n a b w ∧
    ((lift n a b w).coeff 0 = 2 → (lift n a b w).coeff n = 4 →
      ∃ i, 0 < i ∧ i < n ∧ (lift n a b w).coeff i = 1) ∧
    IsCoprime ((lift n a b w).map (Int.castRingHom (ZMod 13)))
      ((lift n a b w).reverse.map (Int.castRingHom (ZMod 13))) := by
  simp only [checkLift, Bool.and_eq_true] at hc
  refine ⟨?_, ?_, checkBezout_sound hn hb hc.1.1⟩
  · intro he
    obtain ⟨i, hi, hne⟩ := List.any_eq_true.mp hc.1.2
    have hi' : i ≤ n := Nat.le_of_lt_succ (List.mem_range.mp hi)
    have h := congrArg (fun p : Polynomial ℤ => p.coeff i) he
    rw [coeff_rev hn hb, revDigit, ite_eq_left hi', coeff_lift] at h
    exact (bne_iff_ne.mp hne) (Int.ofNat_inj.mp h.symm)
  · rw [coeff_lift_zero, coeff_lift_last hn]
    intro ha hb'
    have ha' : a = 2 := by omega
    have hb'' : b = 4 := by omega
    have h := hc.2
    simp only [ha', hb'', bne_self_eq_false, Bool.false_or] at h
    obtain ⟨i, hi, he⟩ := List.any_eq_true.mp h
    have hi' := List.mem_range.mp hi
    refine ⟨i+1, by omega, by omega, ?_⟩
    rw [coeff_lift, ha', hb'', beq_iff_eq.mp he, Nat.cast_one]

end PosSplit.Tiny

/-!
A finite covering of interior parity words gives a split for any heights.
The lists in a covering need not enumerate every binary irreducible or
every possible lift. Each entry used is checked independently.
-/

namespace PosSplit.Tiny
open Polynomial BitPoly

/-- The interior parity word of an arbitrary integer polynomial. -/
def Fits (f : Polynomial ℤ) (n m : ℕ) : Prop :=
  ∀ i : ℕ, 0 < i → i < n →
    (f.coeff i : F) = if m.testBit (i-1) then 1 else 0

private theorem bits_exist (s : ℕ → F) (k : ℕ) :
    ∃ m < 2^k, ∀ j < k, s j = if m.testBit j then 1 else 0 := by
  induction k generalizing s with
  | zero => exact ⟨0, by decide, by intro j hj; omega⟩
  | succ k ih =>
    obtain ⟨m, hm, h⟩ := ih (fun j => s (j+1))
    let b : Bool := decide (s 0 = 1)
    refine ⟨Nat.bit b m, ?_, ?_⟩
    · rw [Nat.bit_val, pow_succ]
      cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
    · rintro (_ | j) hj
      · rw [Nat.testBit_bit_zero]
        rcases binary_cases (s 0) with he | he <;> simp [b, he]
      · rw [Nat.testBit_bit_succ]
        exact h j (by omega)

theorem exists_fits (f : Polynomial ℤ) (n : ℕ) : ∃ m < 2^(n-1), Fits f n m := by
  obtain ⟨m, hm, h⟩ := bits_exist (fun j => (f.coeff (j+1) : F)) (n-1)
  refine ⟨m, hm, ?_⟩
  rintro (_ | i) hi hi'
  · omega
  · exact h i (by omega)

/-- The binary complementary polynomial has odd endpoints and the xor
of the two interior words. -/
def code (n m w : ℕ) : ℕ := Nat.bit true (2^(n-1) ^^^ (m ^^^ w))

theorem code_bit {i n : ℕ} (hi : 0 < i) (hi' : i < n) (m w : ℕ) :
    (code n m w).testBit i = (m.testBit (i-1) ^^ w.testBit (i-1)) := by
  obtain _ | i := i
  · omega
  rw [code, Nat.testBit_bit_succ, Nat.testBit_xor, Nat.testBit_two_pow,
    decide_eq_false (show n-1 ≠ i by omega), Bool.false_xor, Nat.testBit_xor]
  rfl

structure Ends (f : Polynomial ℤ) (n a b : ℕ) : Prop where
  edges : Edges (a : ℤ) b
  lo : (a : ℤ) < f.coeff 0
  hi : (b : ℤ) < f.coeff n
  first : (f.coeff 0 : F) - (a : F) = 1
  last : (f.coeff n : F) - (b : F) = 1

variable {f : Polynomial ℤ} {n a b m w : ℕ}

theorem Ends.pos (he : Ends f n a b) : 0 < a ∧ 0 < b := by
  have := he.edges
  unfold Edges at this
  omega

theorem red_complement (hn : 2 ≤ n) (hf : Good f n) (he : Ends f n a b)
    (hm : Fits f n m) (hp : decode (code n m w) ∈ primes n) :
    red (f - lift n a b w) = decode (code n m w) := by
  obtain ⟨hmon, hd⟩ := mem_monics.mp (mem_primes.mp hp).1
  have hn' : 0 < n := by omega
  ext i
  rw [coeff_red, coeff_sub, Int.cast_sub]
  by_cases hi : i ≤ n
  · by_cases hi0 : i = 0
    · rw [hi0, prime_zero hn hp, coeff_lift_zero, Int.cast_natCast]
      exact he.first
    by_cases hin : i = n
    · have htop : (decode (code n m w)).coeff n = 1 := by
        rw [Monic.def, leadingCoeff, hd] at hmon
        exact hmon
      rw [hin, htop, coeff_lift_last hn', Int.cast_natCast]
      exact he.last
    have hi' : i < n := lt_of_le_of_ne hi hin
    have hi₀ : 0 < i := Nat.pos_of_ne_zero hi0
    rw [hm i hi₀ hi', coeff_lift, digit, ite_eq_right hi0, ite_eq_right hin, ite_eq_left hi',
      coeff_decode, code_bit hi₀ hi']
    cases m.testBit (i-1) <;> cases w.testBit (i-1) <;> decide
  · rw [coeff_eq_zero_of_natDegree_lt (show f.natDegree < i by rw [hf.1]; omega),
      coeff_eq_zero_of_natDegree_lt (show (lift n a b w).natDegree < i by
        rw [degree_lift hn' he.pos.2]; omega),
      coeff_eq_zero_of_natDegree_lt (show (decode (code n m w)).natDegree < i by rw [hd]; omega)]
    simp

theorem candidate_of_word (hn : 2 ≤ n) (hf : Good f n) (he : Ends f n a b)
    (hm : Fits f n m) (hp : decode (code n m w) ∈ primes n)
    (hirr : Irreducible (lift n a b w)) : Candidate f n (lift n a b w) := by
  have hn' : 0 < n := by omega
  have hc := red_complement hn hf he hm hp
  refine ⟨degree_lift hn' he.pos.2, ?_, hirr, by rw [hc]; exact
    (mem_monics.mp (mem_primes.mp hp).1).2, by rw [hc]; exact (mem_primes.mp hp).2⟩
  intro i hi
  by_cases hi0 : i = 0
  · rw [hi0, coeff_lift_zero]
    exact ⟨by have := he.pos.1; omega, he.lo⟩
  by_cases hin : i = n
  · rw [hin, coeff_lift_last hn']
    exact ⟨by have := he.pos.2; omega, he.hi⟩
  have h1 := binary_lift n a b w i (by omega) (by omega)
  have h2 := hf.2 i hi
  omega

theorem distinct_words {t : ℕ} (hn : 2 ≤ n) (hf : Good f n) (he : Ends f n a b)
    (hm : Fits f n m) (hp : decode (code n m w) ∈ primes n)
    (hq : decode (code n m t) ∈ primes n) (hne : code n m w ≠ code n m t) :
    lift n a b w ≠ lift n a b t := by
  intro hh
  apply hne
  apply decode_injective
  rw [← red_complement hn hf he hm hp, hh, red_complement hn hf he hm hq]

theorem adjacent_words {t : ℕ} (hn : 0 < n) :
    ∀ i ≤ n, |(lift n a b w).coeff i - (lift n a b t).coeff i| ≤ 1 := by
  intro i hi
  by_cases hi0 : i = 0
  · simp [hi0, coeff_lift_zero]
  by_cases hin : i = n
  · simp [hin, coeff_lift_last hn]
  have h1 := binary_lift n a b w i (by omega) (by omega)
  have h2 := binary_lift n a b t i (by omega) (by omega)
  rw [abs_le]
  omega

theorem irreducible_of_checkLift {c : ℕ} (hn : 0 < n) (he : Ends f n a b)
    (h : checkLift n a b w c = true) : Irreducible (lift n a b w) := by
  obtain ⟨hr, hp, hc⟩ := checkLift_sound hn he.pos.2 h
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  refine irreducible_of_coprime_rev (K := ZMod 13) hn (degree_lift hn he.pos.2) ?_
    (binary_lift _ _ _ _) hr hp ?_ hc
  · rw [coeff_lift_zero, coeff_lift_last hn]
    exact he.edges
  · rw [coeff_lift_zero, Int.cast_natCast]
    have : a = 1 ∨ a = 2 := by have := he.edges; unfold Edges at this; omega
    rcases this with ha | ha <;> rw [ha] <;> decide

/-- Require a certified lift, and optionally a second one leading to a
different complementary polynomial, for every interior parity word. -/
def row (n a b : ℕ) (two : Bool) (gs : List ℕ) (ws : List (ℕ × ℕ)) : Bool :=
  (ws.all fun x => checkLift n a b x.1 x.2) &&
    ((List.range (2^(n-1))).all fun m => ws.any fun x =>
      gs.contains (code n m x.1) &&
      (!two || ws.any fun y =>
        code n m x.1 != code n m y.1 && gs.contains (code n m y.1)))

private theorem split_of_row {gs : List ℕ} {ws : List (ℕ × ℕ)} {two : Bool}
    (hn : 2 ≤ n) (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6) (he : Ends f n a b)
    (hone : two = false → f.coeff n - (b:ℤ) = 1)
    (hgs : ∀ g ∈ gs, decode g ∈ primes n) (hc : row n a b two gs ws = true) :
    Split f n := by
  have hn' : 0 < n := by omega
  obtain ⟨m, hm, hm'⟩ := exists_fits f n
  obtain ⟨hw, hr⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hr m (List.mem_range.mpr hm))
  obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
  have hp := hgs _ (List.contains_iff_mem.mp hg)
  have hc₁ := candidate_of_word hn hf he hm' hp
    (irreducible_of_checkLift hn' he (List.all_eq_true.mp hw x hx))
  rcases Bool.or_eq_true_iff.mp ht with ho | h₂
  · refine hc₁.split_one hf ⟨n, ?_⟩
    rw [coeff_lift_last hn']
    exact hone (by simpa using ho)
  · obtain ⟨y, hy, h⟩ := List.any_eq_true.mp h₂
    obtain ⟨hne, hg'⟩ := Bool.and_eq_true_iff.mp h
    have hq := hgs _ (List.contains_iff_mem.mp hg')
    have hc₂ := candidate_of_word hn hf he hm' hq
      (irreducible_of_checkLift hn' he (List.all_eq_true.mp hw y hy))
    exact hc₁.split_two hc₂ hf hs (distinct_words hn hf he hm' hp hq (bne_iff_ne.mp hne))
      (adjacent_words hn')

/-- Lists of compatible interior words, indexed by the endpoint coefficients. -/
structure Rows where
  r12 : List (ℕ × ℕ)
  r21 : List (ℕ × ℕ)
  r13 : List (ℕ × ℕ)
  r22 : List (ℕ × ℕ)
  r24 : List (ℕ × ℕ)

def rows (n : ℕ) (gs : List ℕ) (d : Rows) : Bool :=
  row n 1 2 true gs d.r12 && row n 2 1 true gs d.r21 &&
  row n 1 3 true gs d.r13 && row n 2 2 false gs d.r22 &&
  row n 2 4 true gs d.r24

theorem split_of_rows {gs : List ℕ} {d : Rows}
    (hn : 2 ≤ n) (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6)
    (hgs : ∀ g ∈ gs, decode g ∈ primes n) (hc : rows n gs d = true) : Split f n := by
  simp only [rows, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h12, h21⟩, h13⟩, h22⟩, h24⟩ := hc
  have h₀ := hf.2 0 (by omega)
  have h₁ := hf.2 n le_rfl
  rcases binary_cases (f.coeff 0 : F) with ha | ha <;>
    rcases binary_cases (f.coeff n : F) with hb | hb
  · have he := Int.even_iff.mp ((even_cast _).mpr hb)
    refine split_of_row hn hf hs ?_ (by simp) hgs h13
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine split_of_row hn hf hs ?_ (by simp) hgs h12
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine split_of_row hn hf hs ?_ (by simp) hgs h21
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · by_cases hk : f.coeff n = 3
    · refine split_of_row hn hf hs ?_ (by omega) hgs h22
      exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
    · have he : f.coeff n ≠ 4 := by
        intro h
        rw [h] at hb
        revert hb
        decide
      refine split_of_row hn hf hs ?_ (by simp) hgs h24
      exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩

end PosSplit.Tiny

/-!
A binary gcd certificate for the reciprocal-divisor obstruction. Each
cancellation is made after stripping off powers of X. The final gcd may
have degree one, since the forbidden reciprocal divisor has even degree.
-/

namespace PosSplit.Slab

open Polynomial BitPoly Tiny Finset

/-- Binary elimination. The budget is only a stopping rule. -/
def shortGcd : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ recFn x y =>
    bif Nat.beq y 0 then Nat.beq x 1 || Nat.beq x 3 else
      let z := trim y
      bif Nat.ble x z then recFn x (Nat.xor x z)
      else recFn z (Nat.xor x z))

private theorem dvd_trim {P : R} (hx : IsCoprime P X) {x : ℕ} (hd : P ∣ decode x) :
    P ∣ decode (trim x) := by
  by_cases h : x = 0
  · subst x
    rw [show trim 0 = 0 by decide, decode_zero]
    exact dvd_zero _
  obtain ⟨_, i, hi⟩ := trim_spec h
  rw [hi] at hd
  exact hx.pow_right.dvd_of_dvd_mul_left hd

private theorem shortGcd_sound {P : R} (hp : 2 ≤ P.natDegree) (hx : IsCoprime P X)
    (k x y : ℕ) (hu : P ∣ decode x) (hv : P ∣ decode y) (h : shortGcd k x y = true) :
    False := by
  induction k generalizing x y with
  | zero => contradiction
  | succ k ih =>
    change (bif Nat.beq y 0 then Nat.beq x 1 || Nat.beq x 3 else
      bif Nat.ble x (trim y) then shortGcd k x (x ^^^ trim y)
      else shortGcd k (trim y) (x ^^^ trim y)) = true at h
    cases he : Nat.beq y 0
    · rw [he, Bool.cond_false] at h
      have hz := dvd_trim hx hv
      have hs : P ∣ decode (x ^^^ trim y) := by rw [decode_xor]; exact dvd_add hu hz
      cases hle : Nat.ble x (trim y)
      · rw [hle, Bool.cond_false] at h
        exact ih _ _ hz hs h
      · rw [hle, Bool.cond_true] at h
        exact ih _ _ hu hs h
    · rw [he, Bool.cond_true] at h
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [Nat.eq_of_beq_eq_true h, decode_one] at hu
        have heq := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hu)
        omega
      · rw [Nat.eq_of_beq_eq_true h] at hu
        obtain ⟨hm, hd⟩ := decode_degree (w := 3) (n := 1) (by decide) (by decide)
        have := natDegree_le_of_dvd hu hm.ne_zero
        omega

theorem no_badRev_of_shortGcd {n w v : ℕ} (hd : (decode w).natDegree ≤ n)
    (he : reflect n (decode w) = decode v) (h : shortGcd (2*n+2) (trim w) v = true) :
    ¬badRev (decode w) := by
  rintro ⟨P, hp, hr, hpos, heven⟩
  have hn : P ≠ 0 := ne_zero_of_natDegree_gt hpos
  have hx : IsCoprime P X := by
    rw [isCoprime_comm, irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
    rw [← hr, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr hn
  have hv : P ∣ decode v := by
    rw [← he]
    by_cases hw : decode w = 0
    · simp [hw]
    obtain ⟨Q, hq⟩ := hp
    rw [hq, natDegree_mul hn (right_ne_zero_of_mul (hq ▸ hw))] at hd
    have hq' : Q.natDegree ≤ n - P.natDegree := by omega
    rw [hq, show n = P.natDegree + (n-P.natDegree) by omega,
      reflect_mul _ _ le_rfl hq', ← reverse, hr]
    exact dvd_mul_right _ _
  have hp' : 2 ≤ P.natDegree := by obtain ⟨t, ht⟩ := heven; omega
  exact shortGcd_sound hp' hx _ _ _ (dvd_trim hx hp) hv h

/-- Reverse the low k bits with no change in the chosen width. -/
def reverseBits (w k : ℕ) : ℕ :=
  Nat.rec 0 (fun i x => Nat.bit (w.testBit i) x) k

theorem reverseBits_bit (w k i : ℕ) :
    (reverseBits w k).testBit i = if i < k then w.testBit (k-1-i) else false := by
  induction k generalizing i with
  | zero => simp [reverseBits]
  | succ k ih =>
    change (Nat.bit (w.testBit k) (reverseBits w k)).testBit i = _
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_bit_succ, ih]
      simp [Nat.sub_sub, Nat.add_comm 1 i]

theorem reverseBits_eq {n w : ℕ} (hd : (decode w).natDegree ≤ n) :
    reflect n (decode w) = decode (reverseBits w (n+1)) := by
  ext i
  rw [coeff_reflect, coeff_decode (reverseBits _ _), reverseBits_bit]
  by_cases hi : i ≤ n
  · rw [revAt_le hi, coeff_decode, ite_eq_left (show i < n+1 by omega)]
    rfl
  · rw [ite_eq_right (show ¬i < n+1 by omega), revAt_eq_self_of_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))]
    rfl

/-- Word of the lifted polynomial modulo two. -/
def raw (n a b w : ℕ) := ((a % 2) ^^^ (w <<< 1)) ^^^ ((b % 2) <<< n)

private theorem decode_mod_two (a : ℕ) : decode (a % 2) = C (a : F) := by
  have he : ((a % 2 : ℕ) : F) = a :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)
  rw [← he]
  rcases show a % 2 = 0 ∨ a % 2 = 1 by omega with ha | ha <;> simp [ha]

theorem raw_eq {n w : ℕ} (a b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) (hw : w < 2^(n-1)) :
    decode (raw n a b w) = red (lift n a b w) := by
  have hn' : 0 < n := by omega
  rw [raw, decode_xor, decode_xor, decode_mod_two, decode_shiftLeft,
    decode_shiftLeft, decode_mod_two, mul_comm _ (C _)]
  ext i
  rw [coeff_add, coeff_add, coeff_C, coeff_X_pow_mul', coeff_C_mul_X_pow, coeff_red]
  rcases eq_or_ne i 0 with rfl | hi
  · simp [hn'.ne, coeff_lift_zero]
  rw [ite_eq_right hi, zero_add, ite_eq_left (show 1 ≤ i by omega), coeff_decode]
  by_cases hin : i < n
  · rw [ite_eq_right hin.ne, add_zero, coeff_lift, digit, ite_eq_right hi, ite_eq_right hin.ne,
      ite_eq_left hin]
    cases w.testBit (i-1) <;> decide
  · have hw' : w.testBit (i-1) = false :=
      Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hw']
    rcases eq_or_ne i n with rfl | hne
    · simp [coeff_lift_last hn']
    · rw [coeff_eq_zero_of_natDegree_lt (show (lift n a b w).natDegree < i by
        rw [degree_lift hn' hb]; omega)]
      simp [hne]

def flipCount (w : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i y => Nat.add y (Nat.land (Nat.xor (Nat.shiftRight w i) i) 1))

private theorem flipCount_succ (w i : ℕ) :
    flipCount w (i+1) = flipCount w i + (((w >>> i) % 2) ^^^ (i % 2)) := by
  change flipCount w i + (((w >>> i) ^^^ i) &&& 1) = _
  rw [Nat.and_one_is_mod]
  exact congrArg (Nat.add (flipCount w i)) (Nat.xor_mod_two_pow (n := 1))

private theorem count_eq {n w a b : ℕ} (k : ℕ) (hk : k < n) :
    (∑ i ∈ range k, (lift n a b w).coeff (i+1) * (-1)^(i+1)) =
      (flipCount w k : ℤ) - ↑(k/2 + 2*(k % 2)) := by
  induction k with
  | zero => simp [flipCount]
  | succ k ih =>
    have hle : k+1 < n := hk
    rw [sum_range_succ, ih (by omega), flipCount_succ, coeff_lift, digit,
      ite_eq_right (Nat.succ_ne_zero _), ite_eq_right hle.ne, ite_eq_left hle,
      Nat.add_sub_cancel, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hp : (-1 : ℤ)^(k+1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
      rw [hp]
      rcases Nat.mod_two_eq_zero_or_one (w/2^k) with h | h <;>
        norm_num [h, hk0] <;> omega
    · have hp : (-1 : ℤ)^(k+1) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
      rw [hp]
      rcases Nat.mod_two_eq_zero_or_one (w/2^k) with h | h <;>
        norm_num [h, hk1] <;> omega

def kept (n a b w : ℕ) : Bool :=
  let m := flipCount w (n-1)
  if Nat.beq (Nat.land n 1) 0 then (m+a+b != (n-1)/2+2)
    else (m+a != (n-1)/2+b)

theorem kept_sound {n a b w : ℕ} (hn : 0 < n) (hb : 0 < b)
    (h : kept n a b w = true) : (lift n a b w).eval (-1) ≠ 0 := by
  rw [eval_eq_sum_range' (n := n+1) (by rw [degree_lift hn hb]; omega), sum_range_succ,
    coeff_lift_last hn]
  have he : (∑ i ∈ range n, (lift n a b w).coeff i * (-1)^i) =
      (flipCount w (n-1) : ℤ) - ↑((n-1)/2 + 2*((n-1) % 2)) + a := by
    have he' := sum_range_succ' (fun i => (lift n a b w).coeff i * (-1)^i) (n-1)
    rw [Nat.sub_add_cancel hn, coeff_lift_zero, pow_zero, mul_one, count_eq _ (by omega)] at he'
    exact he'
  rw [he]
  change (if Nat.beq (n &&& 1) 0 then (flipCount w (n-1)+a+b != (n-1)/2+2)
    else (flipCount w (n-1)+a != (n-1)/2+b)) = true at h
  rw [Nat.and_one_is_mod] at h
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1
  · rw [(Nat.even_iff.mpr hn0).neg_one_pow, mul_one]
    rw [hn0, ite_eq_left (by decide)] at h
    have := bne_iff_ne.mp h
    omega
  · rw [(Nat.odd_iff.mpr hn1).neg_one_pow, mul_neg_one]
    rw [hn1, ite_eq_right (by decide)] at h
    have := bne_iff_ne.mp h
    omega

def fastReverse (w : ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i x => Nat.add (Nat.mul 2 x) (Nat.land (Nat.shiftRight w i) 1))

theorem fastReverse_eq (w k : ℕ) : fastReverse w k = reverseBits w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 2 * fastReverse w k + ((w >>> k) &&& 1) =
      Nat.bit (w.testBit k) (reverseBits w k)
    rw [ih, Nat.bit_val, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq,
      Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (w/2^k) with h | h <;> simp [h]

def accepted (n a b w : ℕ) : Bool :=
  kept n a b w &&
    let x := raw n a b w
    let y := fastReverse x (n+1)
    x != y && shortGcd (2*n+2) (trim x) y

theorem accepted_sound {n a b w : ℕ} (hn : 2 ≤ n) (he : Edges (a : ℤ) b)
    (h24 : a = 2 → b ≠ 4) (hw : w < 2^(n-1)) (h : accepted n a b w = true) :
    Irreducible (lift n a b w) := by
  let x := raw n a b w
  let y := reverseBits x (n+1)
  have hn' : 0 < n := by omega
  have hb : 0 < b := by unfold Edges at he; omega
  have hd : (lift n a b w).natDegree = n := degree_lift hn' hb
  have hx : decode x = red (lift n a b w) := raw_eq a b hn hb hw
  have hdx : (decode x).natDegree ≤ n := by
    rw [hx, red]
    exact natDegree_map_le.trans_eq hd
  have hy : reflect n (decode x) = decode y := reverseBits_eq hdx
  simp only [accepted, fastReverse_eq, Bool.and_eq_true, bne_iff_ne] at h
  refine irreducible_of_badRev_free hn' hd ?_ (binary_lift _ _ _ _) ?_ ?_ ?_ ?_
  · rw [coeff_lift_zero, coeff_lift_last hn']
    exact he
  · intro hrev
    apply h.2.1
    apply decode_injective
    rw [← hy, hx, red, reflect_map]
    rw [reverse, hd] at hrev
    rw [hrev]
  · rw [coeff_lift_zero, coeff_lift_last hn']
    omega
  · exact kept_sound hn' hb h.1
  · rw [← hx]
    exact no_badRev_of_shortGcd hdx hy h.2.2

end PosSplit.Slab

/-!
Small covers in degrees 4, 5 and 6. Each entry gives the interior word
and a pair of Bézout multipliers in the format checked by TinyBezout.
The coverage of *all* target words is verified by kernel reduction.
-/

namespace PosSplit
open Polynomial BitPoly
namespace Tiny

private def gs4 : List ℕ := [19, 25, 31]

private def data4 : Rows where
  r12 := [ (1, 0x924bb3a7), (3, 0x926a3699), (4, 0xc758338b), (5, 0x3566531c),
      (6, 0x35b24862), (7, 0x2c3b4a62) ]
  r21 := [ (1, 0x7c8533b8), (3, 0x532b8426), (4, 0x29b43b7a), (5, 0x536635c1),
      (6, 0x29a66399), (7, 0xc2b3a426) ]
  r13 := [ (0, 0x7236cac4), (2, 0x435b431b), (4, 0x57b8b076), (5, 0x3c37a55c),
      (6, 0x9a239a01), (7, 0xc935715c) ]
  r22 := [ (1, 0xb25746c8), (3, 0xb293938c), (4, 0x2b75648c), (6, 0x2b3939c8) ]
  r24 := [ (2, 0x54216392), (3, 0x6a929bbb), (4, 0x92652cbb), (5, 0x3587c984),
      (6, 0x73152b68), (7, 0x4b5a69a0) ]

private theorem check4 : rows 4 gs4 data4 = true := by decide +kernel

private def gs5 : List ℕ := [37, 41, 47, 55, 59, 61]

private def data5 : Rows where
  r12 := [ (8, 0x4b0a79122a), (9, 0xc732140670), (11, 0x2c44a45970), (12, 0x6a94cb042a),
      (14, 0x542542c7b5), (15, 0xb1a293848b) ]
  r21 := [ (1, 0xb4a09721a2), (7, 0x4552247c5b), (9, 0x7c23416007), (10, 0x6137213b26),
      (13, 0xc2444a9507), (15, 0x1b2a3948b8) ]
  r13 := [ (10, 0x284c384b5c), (11, 0xa10561aa1b), (12, 0x570359a935), (13, 0xc97840cc5c),
      (14, 0xc99c101b), (15, 0x4316b98cc4) ]
  r22 := [ (5, 0xa314640834), (10, 0x3a41468043), (11, 0xc1b2157943), (13, 0x1c2b519734) ]
  r24 := [ (10, 0x2c7c351b92), (11, 0xb1865747bb), (12, 0xa863722184), (13, 0x2cb475a55a),
      (14, 0xa81c3aa692), (15, 0x16b98c525a) ]

private theorem check5 : rows 5 gs5 data5 = true := by decide +kernel

private def gs6 : List ℕ := [67, 73, 87, 91, 97, 103, 109, 115, 117]

private def data6 : Rows where
  r12 := [ (21, 0xb13cb169b1b5), (22, 0xc7429a248b1c), (24, 0x89a285c12338), (25, 0xc751b2a3848b),
      (27, 0xb1a24cb1a2a7), (28, 0x73876340a28b), (29, 0xb15b0076ccb5), (30, 0x2c59767585c3),
      (31, 0x89c5317ab638) ]
  r21 := [ (19, 0x7c152b3a48b8), (21, 0x1bc31b961b5b), (22, 0x981bc37ac045), (24, 0x1b1b8aa8b7b8),
      (27, 0x1b2ac41b2a7a), (28, 0x53377cc79845), (29, 0x61671bb5b65b), (30, 0xa67cb115c05b),
      (31, 0x985c13a76b83) ]
  r13 := [ (20, 0xb58a558183), (23, 0x3c6643762c35), (24, 0x572bac695901), (25, 0x8618c35bb469),
      (26, 0x57b80c56a142), (27, 0x57b134750c01), (28, 0x861196c41190), (31, 0x57b148a23935) ]
  r22 := [ (24, 0xa326b5682407), (25, 0x94a3788c5b52), (26, 0x495605c6c59b), (28, 0x768831408634),
      (29, 0xc167c8851243), (30, 0x2b2a9a4248c8) ]
  r24 := [ (1, 0x163576cb48bb), (4, 0x89c547c53115), (8, 0xa8cb554b73bb), (16, 0x2cba87c03007),
      (17, 0xa83765822384), (18, 0x6a6b805b5c23), (24, 0x737284c67c92), (27, 0x92838a291a5a),
      (29, 0x890c262615), (31, 0x89a7c5133184) ]

private theorem check6 : rows 6 gs6 data6 = true := by decide +kernel

private theorem all_primes {gs : List ℕ} {n : ℕ}
    (h : gs.all (check n) = true) : ∀ g ∈ gs, decode g ∈ primes n :=
  fun g hg => check_sound (List.all_eq_true.mp h g hg)

theorem split4 {f : Polynomial ℤ} (hf : Good f 4) (hs : ∃ k ≤ 4, f.coeff k ≤ 6) :
    Split f 4 :=
  split_of_rows (by decide) hf hs (all_primes (gs := gs4) (by decide +kernel)) check4

theorem split5 {f : Polynomial ℤ} (hf : Good f 5) (hs : ∃ k ≤ 5, f.coeff k ≤ 6) :
    Split f 5 :=
  split_of_rows (by decide) hf hs (all_primes (gs := gs5) (by decide +kernel)) check5

theorem split6 {f : Polynomial ℤ} (hf : Good f 6) (hs : ∃ k ≤ 6, f.coeff k ≤ 6) :
    Split f 6 :=
  split_of_rows (by decide) hf hs (all_primes (gs := gs6) (by decide +kernel)) check6

end Tiny

theorem tiny_degree {f : Polynomial ℤ} {n : ℕ} (hn : 4 ≤ n) (hN : n ≤ 6)
    (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6) : Split f n := by
  interval_cases n
  · exact Tiny.split4 hf hs
  · exact Tiny.split5 hf hs
  · exact Tiny.split6 hf hs

end PosSplit

/-! Computing the acceptable low coefficient words as a packed set. -/
namespace PosSplit.Slab

def pack (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, i => (ok i).toNat
  | s+1, i =>
    let r := 2^s
    Nat.lor (pack ok s i % 2^r) (Nat.shiftLeft (pack ok s (i+r)) r)

theorem pack_bit (ok : ℕ → Bool) (s i j : ℕ) (hj : j < 2^s) :
    (pack ok s i).testBit j = ok (i+j) := by
  induction s generalizing i j with
  | zero =>
    have hj' : j = 0 := by simpa using hj
    rw [hj', pack, Nat.add_zero]
    cases ok i <;> decide
  | succ s ih =>
    rw [pow_succ] at hj
    change ((pack ok s i % 2^(2^s)) ||| (pack ok s (i+2^s) <<< 2^s)).testBit j = _
    rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases h : j < 2^s
    · simp [h, h.not_ge, ih i j h]
    · have h' : j - 2^s < 2^s := by omega
      simp only [h, decide_false, Bool.false_and, decide_eq_true (le_of_not_gt h),
        Bool.true_and, Bool.false_or, ih _ _ h', show i + 2^s + (j - 2^s) = i+j by omega]

/-- Four two-bit endpoint modes. -/
def left (k : ℕ) : ℕ := if k % 2 = 0 then 1 else 2

def right (k : ℕ) : ℕ := if k = 0 then 2 else if k = 1 then 1 else if k = 2 then 3 else 2

/-- Each of the four sections has length 2^s. A bit certifies that
the corresponding lift is irreducible, independently of the target. -/
def tab (n s : ℕ) : ℕ := pack (fun i =>
  let k := i >>> s
  accepted n (left k) (right k) (i % 2^s)) (s+2) 0

theorem tab_bit {n s i k p : ℕ} (hi : i < 2^s) (hk : k < 4) (hp : p < 2^s) :
    (tab n s).testBit ((k * 2^s + i) ^^^ p) =
      accepted n (left k) (right k) (i ^^^ p) := by
  have hj : k * 2^s + i < 2^(s+2) := by
    rw [pow_add, show 2^2 = 4 by decide, mul_comm (2^s)]
    exact (Nat.add_lt_add_left hi _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hk)
  have hp' : p < 2^(s+2) := hp.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd : (k * 2^s + i) / 2^s = k := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hi,
      Nat.zero_add]
  have hm : (k * 2^s + i) % 2^s = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [tab, pack_bit _ _ _ _ (Nat.xor_lt_two_pow hj hp'), Nat.zero_add]
  simp only [Nat.shiftRight_eq_div_pow, Nat.xor_div_two_pow, hd, Nat.div_eq_of_lt hp,
    Nat.xor_zero, Nat.xor_mod_two_pow, hm, Nat.mod_eq_of_lt hp]

/-- Increasing lists of low words, encoded as gaps. The terminating
digit is one, and words beyond the given budget are never used. -/
def shifts (s : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, lo, u =>
    if u ≤ 1 then [] else
      let p := lo + u % 2^s
      p :: shifts s k (p+1) (u >>> s)

private theorem shifts_spec (s k lo u : ℕ) :
    (shifts s k lo u).Nodup ∧ ∀ p ∈ shifts s k lo u, lo ≤ p := by
  induction k generalizing lo u with
  | zero => simp [shifts]
  | succ k ih =>
    rw [shifts]
    split
    · simp
    · let p := lo + u % 2^s
      obtain ⟨hn, hb⟩ := ih (p+1) (u >>> s)
      refine ⟨List.nodup_cons.mpr ⟨fun h => ?_, hn⟩, ?_⟩
      · exact (Nat.not_succ_le_self p) (hb _ h)
      · intro j hj
        rcases List.mem_cons.mp hj with h | h
        · omega
        · have := hb j h
          unfold p at this
          omega

/-- The first bitset records one or more hits and the second records
two or more hits. -/
def hits (b T : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | p::ps =>
    let v := hits b T ps
    let u := perm b p T
    (Nat.lor v.1 u, Nat.lor v.2 (Nat.land v.1 u))

private theorem hits_spec (b T i : ℕ) (hi : i < 2^b) (ps : List ℕ)
    (hn : ps.Nodup) (hl : ∀ p ∈ ps, p < 2^b) :
    ((hits b T ps).1.testBit i = true →
      ∃ p ∈ ps, T.testBit (i ^^^ p) = true) ∧
    ((hits b T ps).2.testBit i = true →
      ∃ p ∈ ps, ∃ q ∈ ps, p ≠ q ∧ T.testBit (i ^^^ p) = true ∧ T.testBit (i ^^^ q) = true) := by
  induction ps with
  | nil => simp [hits]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hn
    obtain ⟨h₁, h₂⟩ := ih hps (fun q hq => hl q (by simp [hq]))
    have he := perm_bit (T := T) (hl p (by simp)) hi
    constructor
    · intro h
      change ((hits b T ps).1 ||| perm b p T).testBit i = true at h
      rw [Nat.testBit_or, he, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨q, hq, hq'⟩ := h₁ h
        exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩
      · exact ⟨p, by simp, h⟩
    · intro h
      change ((hits b T ps).2 ||| ((hits b T ps).1 &&& perm b p T)).testBit i = true at h
      rw [Nat.testBit_or, Nat.testBit_and, he, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | h
      · obtain ⟨q, hq, r, hr, hne, hq', hr'⟩ := h₂ h
        exact ⟨q, List.mem_cons_of_mem _ hq, r, List.mem_cons_of_mem _ hr, hne, hq', hr'⟩
      · obtain ⟨q, hq, hq'⟩ := h₁ h.1
        exact ⟨p, by simp, q, List.mem_cons_of_mem _ hq, fun e => hp (e.symm ▸ hq), h.2, hq'⟩

open BitPoly Tiny

def row (n s t T u : ℕ) : Bool :=
  let ps := shifts s 64 0 u
  (ps.all fun p => p < 2^s && check n (code n (t <<< s) p)) &&
    ((hits (s+2) T ps).2 == 2^(2^(s+2)) - 1)

def valid (n s t k i p : ℕ) : Prop :=
  p < 2^s ∧ decode (code n (t <<< s) p) ∈ primes n ∧
  accepted n (left k) (right k) (i ^^^ p) = true

theorem row_sound {n s t u k i : ℕ} (hr : row n s t (tab n s) u = true)
    (hk : k < 4) (hi : i < 2^s) :
    ∃ p q : ℕ, p ≠ q ∧ valid n s t k i p ∧ valid n s t k i q := by
  let ps := shifts s 64 0 u
  obtain ⟨hg, h⟩ := Bool.and_eq_true_iff.mp hr
  have he := beq_iff_eq.mp h
  have hj : k * 2^s + i < 2^(s+2) := by
    rw [pow_add, show 2^2 = 4 by decide, mul_comm (2^s)]
    exact (Nat.add_lt_add_left hi _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hk)
  have hprim (p : ℕ) (hp : p ∈ ps) : p < 2^s ∧ decode (code n (t <<< s) p) ∈ primes n := by
    obtain ⟨hl, hcheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hg p hp)
    exact ⟨of_decide_eq_true hl, check_sound hcheck⟩
  have hl (p : ℕ) (hp : p ∈ ps) : p < 2^(s+2) :=
    (hprim p hp).1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hfull : (hits (s+2) (tab n s) ps).2.testBit (k * 2^s + i) = true := by
    rw [he, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
  obtain ⟨p, hp, q, hq, hne, hp', hq'⟩ :=
    (hits_spec _ _ _ hj ps (shifts_spec _ _ _ _).1 hl).2 hfull
  have hp₁ := hprim p hp
  have hq₁ := hprim q hq
  rw [tab_bit hi hk hp₁.1] at hp'
  rw [tab_bit hi hk hq₁.1] at hq'
  exact ⟨p, q, hne, ⟨hp₁.1, hp₁.2, hp'⟩, ⟨hq₁.1, hq₁.2, hq'⟩⟩

end PosSplit.Slab

/-!
From low-bit translations to a proof of positive splitting. For a fixed
high word t of the interior parity vector, the certified binary primes
have the same high word. Thus the interior of the complementary positive
polynomial is even above the chosen width s.
-/

namespace PosSplit.Slab
open Polynomial Tiny BitPoly

/-- Verify one row per high word. The final index checks completeness. -/
def lines (n s T : ℕ) : ℕ → List ℕ → Bool
  | t, [] => t == 2^(n-1-s)
  | t, u::us => row n s t T u && lines n s T (t+1) us

def covers (n s : ℕ) (data : List ℕ) : Bool :=
  lines n s (tab n s) 0 data

private theorem row_of_lines {n s T t j : ℕ} {us : List ℕ}
    (h : lines n s T t us = true) (hl : t ≤ j) (hu : j < 2^(n-1-s)) :
    ∃ u : ℕ, row n s j T u = true := by
  induction us generalizing t with
  | nil =>
    have := beq_iff_eq.mp h
    omega
  | cons u us ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp h
    rcases eq_or_ne t j with rfl | he
    · exact ⟨u,hx⟩
    · exact ih ht (by omega)

private theorem remove_low (m s : ℕ) :
    m ^^^ (m % 2^s) = (m >>> s) <<< s := by
  rw [← Nat.div_add_mod (m ^^^ (m % 2^s)) (2^s), Nat.xor_div_two_pow,
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.xor_zero, Nat.xor_mod_two_pow,
    Nat.mod_mod, Nat.xor_self, Nat.add_zero, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.mul_comm]

private theorem code_eq (n s m p : ℕ) :
    code n m ((m % 2^s) ^^^ p) = code n ((m >>> s) <<< s) p := by
  rw [Tiny.code, Tiny.code, ← Nat.xor_assoc m, remove_low]

private theorem code_ne {n t p q : ℕ} (h : p ≠ q) : code n t p ≠ code n t q := by
  intro he
  rw [Tiny.code, Tiny.code, Nat.bit_true_apply, Nat.bit_true_apply] at he
  have hx : 2^(n-1) ^^^ (t ^^^ p) = 2^(n-1) ^^^ (t ^^^ q) := by omega
  have hy := congrArg (fun w => t ^^^ ((2^(n-1)) ^^^ w)) hx
  simp only [Nat.xor_xor_cancel_left] at hy
  exact h hy

private theorem endpoint_mode {n : ℕ} {f : Polynomial ℤ} (hf : Good f n) :
    ∃ k < 4, Ends f n (left k) (right k) ∧ (left k = 2 → right k ≠ 4) := by
  have h₀ := hf.2 0 (by omega)
  have h₁ := hf.2 n le_rfl
  rcases binary_cases (f.coeff 0 : F) with ha | ha <;>
    rcases binary_cases (f.coeff n : F) with hb | hb
  · have he := Int.even_iff.mp ((even_cast _).mpr hb)
    refine ⟨2, by decide, ?_, by decide⟩
    change Ends f n 1 3
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨0, by decide, ?_, by decide⟩
    change Ends f n 1 2
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨1, by decide, ?_, by decide⟩
    change Ends f n 2 1
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩
  · refine ⟨3, by decide, ?_, by decide⟩
    change Ends f n 2 2
    exact ⟨by unfold Edges; decide, by omega, by omega, by rw [ha]; decide, by rw [hb]; decide⟩

theorem split_of_covers {n s : ℕ} {data : List ℕ} (hn : 2 ≤ n) (hs : s ≤ n-1)
    (hc : covers n s data = true) {f : Polynomial ℤ} (hf : Good f n)
    (hsmall : ∃ k ≤ n, f.coeff k ≤ 6) : Split f n := by
  obtain ⟨k, hk, he, h24⟩ := endpoint_mode hf
  obtain ⟨m, hm, hfits⟩ := exists_fits f n
  have hhi : m >>> s < 2^(n-1-s) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
      ← pow_add, Nat.sub_add_cancel hs]
    exact hm
  have hlo : m % 2^s < 2^s := Nat.mod_lt m (Nat.two_pow_pos _)
  obtain ⟨u,hu⟩ := row_of_lines hc (Nat.zero_le _) hhi
  obtain ⟨p, q, hne, hp, hq⟩ := row_sound hu hk hlo
  have hcp := hp.2.1
  have hcq := hq.2.1
  rw [← code_eq] at hcp hcq
  have hl : 2^s ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) hs
  have hP := candidate_of_word hn hf he hfits hcp
    (accepted_sound hn he.edges h24 ((Nat.xor_lt_two_pow hlo hp.1).trans_le hl) hp.2.2)
  have hQ := candidate_of_word hn hf he hfits hcq
    (accepted_sound hn he.edges h24 ((Nat.xor_lt_two_pow hlo hq.1).trans_le hl) hq.2.2)
  refine hP.split_two hQ hf hsmall (distinct_words hn hf he hfits hcp hcq ?_)
    (adjacent_words (by omega))
  rw [code_eq, code_eq]
  exact code_ne hne

end PosSplit.Slab
