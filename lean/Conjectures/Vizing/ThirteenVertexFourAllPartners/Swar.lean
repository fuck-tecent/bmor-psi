import Conjectures.Vizing.ThirteenVertexFourAllPartners.Transfer

section

open Finset

namespace Vizing13

/-! # Bit-parallel arithmetic primitives -/

def bpVal : List ℕ → ℕ → ℕ
  | [], _ => 0
  | b :: rest, h => (b.testBit h).toNat + 2 * bpVal rest h

def bpAdd1 (c : ℕ) : List ℕ → List ℕ
  | [] => if c == 0 then [] else [c]
  | a :: as => if c == 0 then a :: as else Nat.xor a c :: bpAdd1 (Nat.land a c) as

def bpAddAux (c : ℕ) : List ℕ → List ℕ → List ℕ
  | [], ys => bpAdd1 c ys
  | a :: as, ys =>
    match ys with
    | [] => Nat.xor a c :: bpAdd1 (Nat.land a c) as
    | b :: bs =>
      let s := Nat.xor a b
      Nat.xor s c :: bpAddAux (Nat.lor (Nat.land a b) (Nat.land s c)) as bs

def bpAdd (xs ys : List ℕ) : List ℕ := bpAddAux 0 xs ys

def bpZeroLe (le : ℕ) : List ℕ → ℕ
  | [] => le
  | b :: bs => bpZeroLe (Nat.lor b le) bs

def bpLeZero (full le : ℕ) : List ℕ → ℕ
  | [] => le
  | a :: as => bpLeZero full (Nat.land (Nat.xor full a) le) as

def bpLeAux (full le : ℕ) : List ℕ → List ℕ → ℕ
  | [], ys => bpZeroLe le ys
  | a :: as, ys =>
    match ys with
    | [] => bpLeZero full (Nat.land (Nat.xor full a) le) as
    | b :: bs =>
      let na := Nat.xor full a
      let eq := Nat.xor full (Nat.xor a b)
      bpLeAux full (Nat.lor (Nat.land na b) (Nat.land eq le)) as bs

def bpLe (full : ℕ) (xs ys : List ℕ) : ℕ := bpLeAux full full xs ys

def bpEq (full : ℕ) (xs ys : List ℕ) : ℕ :=
  Nat.land (bpLe full xs ys) (bpLe full ys xs)

def bpMask (m : ℕ) (xs : List ℕ) : List ℕ :=
  xs.map (Nat.land m)

def bpOrAll : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.lor x (bpOrAll xs)

def bpMulSmall (xs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | 1 => xs
  | 2 => 0 :: xs
  | 3 => bpAdd xs (0 :: xs)
  | _ => 0 :: 0 :: xs

def bpAddScaled (acc cBits : List ℕ) (r0 r1 r2 : ℕ) : List ℕ :=
  let a1 := bpAdd acc (bpMask r0 cBits)
  let a2 := bpAdd a1 (0 :: bpMask r1 cBits)
  bpAdd a2 (0 :: 0 :: bpMask r2 cBits)

private def bpPairNums : List (List ℕ) → List (List ℕ)
  | [] => []
  | [x] => [x]
  | a :: b :: rest => bpAdd a b :: bpPairNums rest

private def bpSumNumsGo : ℕ → List (List ℕ) → List ℕ
  | _, [] => []
  | _, [x] => x
  | 0, x :: xs => bpAdd x (bpSumNumsGo 0 xs)
  | k + 1, xs => bpSumNumsGo k (bpPairNums xs)

def bpSumNums (xs : List (List ℕ)) : List ℕ := bpSumNumsGo 8 xs

def bpSumBits (xs : List ℕ) : List ℕ := bpSumNums (xs.map fun x => [x])

theorem natLand_tb (a b h : ℕ) : (Nat.land a b).testBit h = (a.testBit h && b.testBit h) :=
  Nat.testBit_and a b h

theorem natLor_tb (a b h : ℕ) : (Nat.lor a b).testBit h = (a.testBit h || b.testBit h) :=
  Nat.testBit_or a b h

theorem natXor_tb (a b h : ℕ) : (Nat.xor a b).testBit h = xor (a.testBit h) (b.testBit h) :=
  Nat.testBit_xor a b h

theorem natShl_eq (a n : ℕ) : Nat.shiftLeft a n = a * 2 ^ n :=
  Nat.shiftLeft_eq a n

def bpPad : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | k + 1, [] => 0 :: bpPad k []
  | k + 1, x :: xs => x :: bpPad k xs

private theorem bpVal_bpAdd1 (c : ℕ) (xs : List ℕ) (h : ℕ) :
    bpVal (bpAdd1 c xs) h = (c.testBit h).toNat + bpVal xs h := by
  induction xs generalizing c with
  | nil =>
    by_cases hc : c = 0 <;> simp [bpAdd1, bpVal, hc]
  | cons a as ih =>
    by_cases hc : c = 0
    · simp [bpAdd1, bpVal, hc]
    · simp only [bpAdd1, beq_eq_false_iff_ne.mpr hc, Bool.false_eq_true, ite_false, bpVal, ih, natXor_tb, natLand_tb]
      cases c.testBit h <;> cases a.testBit h <;> simp ; omega

theorem bpVal_bpAddAux (c : ℕ) (xs ys : List ℕ) (h : ℕ) :
    bpVal (bpAddAux c xs ys) h = (c.testBit h).toNat + bpVal xs h + bpVal ys h := by
  induction xs generalizing c ys with
  | nil => simp [bpAddAux, bpVal_bpAdd1, bpVal]
  | cons a as ih =>
    cases ys with
    | nil =>
      simp only [bpAddAux, bpVal, bpVal_bpAdd1, natXor_tb, natLand_tb]
      cases c.testBit h <;> cases a.testBit h <;> simp ; omega
    | cons b bs =>
      simp only [bpAddAux, bpVal, ih, natXor_tb, natLand_tb, natLor_tb]
      cases a.testBit h <;> cases b.testBit h <;> cases c.testBit h <;> simp <;> omega

theorem bpVal_bpAdd (xs ys : List ℕ) (h : ℕ) :
    bpVal (bpAdd xs ys) h = bpVal xs h + bpVal ys h := by
  simp [bpAdd, bpVal_bpAddAux]

private theorem bpZeroLe_bit (le : ℕ) (ys : List ℕ) (h : ℕ) :
    (bpZeroLe le ys).testBit h = true ↔ 0 < bpVal ys h ∨ (0 = bpVal ys h ∧ le.testBit h = true) := by
  induction ys generalizing le with
  | nil => simp [bpZeroLe, bpVal]
  | cons b bs ih =>
    simp only [bpZeroLe, bpVal, ih, natLor_bit]
    cases hb : b.testBit h <;> cases hle : le.testBit h <;> simp <;> (try constructor <;> intro hh) <;> omega

private theorem bpLeZero_bit {full h : ℕ} (hf : full.testBit h = true) (le : ℕ) (xs : List ℕ) :
    (bpLeZero full le xs).testBit h = true ↔ bpVal xs h = 0 ∧ le.testBit h = true := by
  induction xs generalizing le with
  | nil => simp [bpLeZero, bpVal]
  | cons a as ih =>
    simp only [bpLeZero, bpVal, ih, natLand_bit, natNeg_bit hf]
    cases ha : a.testBit h <;> cases hle : le.testBit h <;> simp

theorem bpLeAux_bit {full h : ℕ} (hf : full.testBit h = true) (le : ℕ) (xs ys : List ℕ) :
    (bpLeAux full le xs ys).testBit h = true ↔
      bpVal xs h < bpVal ys h ∨ (bpVal xs h = bpVal ys h ∧ le.testBit h = true) := by
  induction xs generalizing le ys with
  | nil => simp only [bpLeAux, bpVal]; exact bpZeroLe_bit le ys h
  | cons a as ih =>
    cases ys with
    | nil =>
      simp only [bpLeAux, bpVal, bpLeZero_bit hf, natLand_bit, natNeg_bit hf]
      cases ha : a.testBit h <;> cases hle : le.testBit h <;> simp
    | cons b bs =>
      simp only [bpLeAux, bpVal, ih, natLor_bit, natLand_bit, natXor_tb, hf]
      cases ha : a.testBit h <;> cases hb : b.testBit h <;> cases hle : le.testBit h <;> simp <;> constructor <;> intro hh <;> omega

theorem bpLe_bit {full h : ℕ} (hf : full.testBit h = true) (xs ys : List ℕ) :
    (bpLe full xs ys).testBit h = true ↔ bpVal xs h ≤ bpVal ys h := by
  rw [bpLe, bpLeAux_bit hf, hf]
  simp only [and_true]
  constructor <;> intro hh <;> omega

theorem bpEq_bit {full h : ℕ} (hf : full.testBit h = true) (xs ys : List ℕ) :
    (bpEq full xs ys).testBit h = true ↔ bpVal xs h = bpVal ys h := by
  rw [bpEq, natLand_bit, bpLe_bit hf, bpLe_bit hf]
  constructor <;> intro hh <;> omega

theorem bpVal_bpMask (m : ℕ) (xs : List ℕ) (h : ℕ) :
    bpVal (bpMask m xs) h = if m.testBit h = true then bpVal xs h else 0 := by
  induction xs with
  | nil => simp [bpMask, bpVal]
  | cons x xs ih =>
    simp only [bpMask] at ih ⊢; simp only [List.map_cons, bpVal, ih, natLand_tb]
    cases m.testBit h <;> cases x.testBit h <;> simp

theorem bpOrAll_bit (xs : List ℕ) (h : ℕ) :
    (bpOrAll xs).testBit h = true ↔ 0 < bpVal xs h := by
  induction xs with
  | nil => simp [bpOrAll, bpVal]
  | cons x xs ih =>
    simp only [bpOrAll, natLor_bit, bpVal, ih]
    cases x.testBit h <;> simp

theorem bpVal_bpMulSmall (xs : List ℕ) (r h : ℕ) (hr : r < 4) :
    bpVal (bpMulSmall xs r) h = bpVal xs h * r := by
  interval_cases r <;> simp [bpMulSmall, bpVal, bpVal_bpAdd] <;> omega

theorem bpVal_bpAddScaled (acc cBits : List ℕ) (r0 r1 r2 h : ℕ) :
    bpVal (bpAddScaled acc cBits r0 r1 r2) h =
      bpVal acc h + bpVal cBits h *
        ((r0.testBit h).toNat + 2 * (r1.testBit h).toNat + 4 * (r2.testBit h).toNat) := by
  simp only [bpAddScaled, bpVal_bpAdd, bpVal, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add, bpVal_bpMask]
  cases r0.testBit h <;> cases r1.testBit h <;> cases r2.testBit h <;> simp <;> omega

private theorem bpPairNums_sum (xs : List (List ℕ)) (h : ℕ) :
    ((bpPairNums xs).map fun x => bpVal x h).sum = (xs.map fun x => bpVal x h).sum := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    simp only [bpPairNums, List.map_cons, List.sum_cons, bpVal_bpAdd]
    rw [bpPairNums_sum rest h, Nat.add_assoc]

private theorem bpSumNumsGo_val (k : ℕ) (xs : List (List ℕ)) (h : ℕ) :
    bpVal (bpSumNumsGo k xs) h = (xs.map fun x => bpVal x h).sum := by
  induction k generalizing xs with
  | zero =>
    induction xs with
    | nil => simp [bpSumNumsGo, bpVal]
    | cons x xs ih =>
      cases xs with
      | nil => simp [bpSumNumsGo]
      | cons y ys =>
        simp only [bpSumNumsGo, bpVal_bpAdd, ih, List.map_cons, List.sum_cons]
  | succ k ih =>
    cases xs with
    | nil => simp [bpSumNumsGo, bpVal]
    | cons x xs =>
      cases xs with
      | nil => simp [bpSumNumsGo]
      | cons y ys =>
        simp only [bpSumNumsGo]
        rw [ih, bpPairNums_sum]

theorem bpVal_bpSumNums (xs : List (List ℕ)) (h : ℕ) :
    bpVal (bpSumNums xs) h = (xs.map fun x => bpVal x h).sum :=
  bpSumNumsGo_val 8 xs h

theorem bpVal_bpSumBits (xs : List ℕ) (h : ℕ) :
    bpVal (bpSumBits xs) h = (xs.map fun x => (x.testBit h).toNat).sum := by
  rw [bpSumBits, bpVal_bpSumNums, List.map_map]
  congr 1

theorem bpVal_append (xs ys : List ℕ) (h : ℕ) :
    bpVal (xs ++ ys) h = bpVal xs h + 2 ^ xs.length * bpVal ys h := by
  induction xs with
  | nil => simp [bpVal]
  | cons x xs ih =>
    simp only [List.cons_append, bpVal, ih, List.length_cons, pow_succ]
    rw [mul_add, ← mul_assoc, mul_comm 2 (2 ^ xs.length), ← Nat.add_assoc]

theorem bpVal_bpPad (k : ℕ) (xs : List ℕ) (h : ℕ) (hlt : bpVal xs h < 2 ^ k) :
    bpVal (bpPad k xs) h = bpVal xs h := by
  induction k generalizing xs with
  | zero => simp [bpPad, bpVal]; omega
  | succ k ih =>
    cases xs with
    | nil =>
      simp only [bpPad, bpVal, Nat.zero_testBit, Bool.toNat_false, Nat.zero_add]
      have h0 : bpVal [] h < 2 ^ k := by simp [bpVal]
      rw [ih [] h0]; simp [bpVal]
    | cons x xs =>
      simp only [bpPad, bpVal] at hlt ⊢
      have hxs : bpVal xs h < 2 ^ k := by rw [pow_succ] at hlt; omega
      rw [ih xs hxs]

theorem bpPad_length (k : ℕ) (xs : List ℕ) : (bpPad k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih => cases xs <;> simp [bpPad, ih]

/-! # Replicating a G-bit mask across S slots -/

def repMul (G : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => 1 + Nat.shiftLeft (repMul G s) G

def repG (G S x : ℕ) : ℕ :=
  Nat.mul x (repMul G S)

private theorem testBit_add_mul_two_pow {a b G k : ℕ} (ha : a < 2 ^ G) :
    (a + b * 2 ^ G).testBit k = if k < G then a.testBit k else b.testBit (k - G) := by
  have hdiv : ∀ n m, n.testBit m = decide (Nat.mod (n / 2 ^ m) 2 = 1) := by
    intro n m; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    change (Nat.mod (n / 2 ^ m) 2 != 0) = decide (Nat.mod (n / 2 ^ m) 2 = 1)
    have hlt : Nat.mod (n / 2 ^ m) 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases (Nat.mod (n / 2 ^ m) 2) <;> decide
  rw [hdiv]
  by_cases hk : k < G
  · rw [ite_eq_left hk, hdiv]
    have hpow : 2 ^ G = 2 ^ k * 2 ^ (G - k) := by rw [← pow_add, Nat.add_sub_of_le hk.le]
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv1 : (a + b * 2 ^ G) / 2 ^ k = a / 2 ^ k + b * 2 ^ (G - k) := by
      rw [hpow, ← mul_assoc, mul_comm b (2 ^ k), mul_assoc, Nat.add_mul_div_left _ _ hpos]
    have heven : 2 ∣ 2 ^ (G - k) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨q, hq⟩
    rw [hdiv1, hq]
    have hmod : Nat.mod (a / 2 ^ k + b * (2 * q)) 2 = Nat.mod (a / 2 ^ k) 2 := by
      have : b * (2 * q) = (b * q) * 2 := by ac_rfl
      rw [this]; exact Nat.add_mul_mod_self_right _ _ _
    rw [hmod]
  · rw [ite_eq_right hk, hdiv]
    have hge : G ≤ k := by omega
    have hpow : 2 ^ k = 2 ^ G * 2 ^ (k - G) := by rw [← pow_add, Nat.add_sub_of_le hge]
    have hposG : 0 < 2 ^ G := Nat.two_pow_pos G
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hposG, Nat.div_eq_of_lt ha, Nat.zero_add]

theorem repG_testBit {G S x s g : ℕ} (hx : x < 2 ^ G) (hs : s < S) (hg : g < G) :
    (repG G S x).testBit (s * G + g) = x.testBit g := by
  induction S generalizing s with
  | zero => omega
  | succ S ih =>
    have hstep : repG G (S + 1) x = x + repG G S x * 2 ^ G := by
      simp only [repG, repMul, natShl_eq]
      change x * (1 + repMul G S * 2 ^ G) = x + x * repMul G S * 2 ^ G
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    rw [hstep, testBit_add_mul_two_pow hx]
    cases s with
    | zero => simp [hg]
    | succ s =>
      have hge : ¬ ((s + 1) * G + g < G) := by
        have : G ≤ (s + 1) * G := by rw [Nat.add_mul, one_mul]; omega
        omega
      rw [ite_eq_right hge]
      have hsub : (s + 1) * G + g - G = s * G + g := by rw [Nat.add_mul, one_mul]; omega
      rw [hsub]
      exact ih (by omega)

/-! # Bit-parallel weighted palette-transfer verifier (1..5 colors) -/

def EncodesRows (G : SimpleGraph V) (N : ℕ → ℕ) : Prop :=
  ∀ x y : V, (N x.val).testBit y.val = true ↔ Cvr G x y

def rowsBit (rows : List (List ℕ)) (i j : ℕ) : ℕ :=
  rows.foldr (fun r acc => Nat.lor (if (r[i]?.getD 0).testBit j then 1 else 0) (Nat.shiftLeft acc 1)) 0

private theorem rowsBit_cons (r : List ℕ) (rs : List (List ℕ)) (i j : ℕ) :
    rowsBit (r :: rs) i j = (if (r[i]?.getD 0).testBit j then 1 else 0) + rowsBit rs i j * 2 := by
  change Nat.lor (if (r[i]?.getD 0).testBit j then 1 else 0) (Nat.shiftLeft (rowsBit rs i j) 1) = _
  rw [natShl_eq, pow_one]
  apply Nat.eq_of_testBit_eq; intro k
  have hlt1 : (if (r[i]?.getD 0).testBit j = true then 1 else 0) < 2 ^ 1 := by split <;> decide
  have htb := testBit_add_mul_two_pow (G := 1) (b := rowsBit rs i j) (k := k) hlt1
  rw [pow_one] at htb
  rw [natLor_tb, htb]
  cases k with
  | zero =>
    have h0 : (rowsBit rs i j * 2).testBit 0 = false := by
      simp
    simp [h0]
  | succ k =>
    have h1 : (if (r[i]?.getD 0).testBit j = true then 1 else 0).testBit (k + 1) = false := by
      split
      · exact Nat.testBit_lt_two_pow (show 1 < 2 ^ (k + 1) from Nat.one_lt_two_pow (by omega))
      · exact Nat.zero_testBit _
    have h2 : (rowsBit rs i j * 2).testBit (k + 1) = (rowsBit rs i j).testBit k := by
      have := Nat.testBit_mul_two_pow (x := rowsBit rs i j) (i := 1) (j := k + 1)
      simpa using this
    simp [h1, h2]

theorem rowsBit_lt (rows : List (List ℕ)) (i j : ℕ) : rowsBit rows i j < 2 ^ rows.length := by
  induction rows with
  | nil => simp [rowsBit]
  | cons r rs ih =>
    rw [rowsBit_cons, List.length_cons, pow_succ]
    split <;> omega

theorem rowsBit_testBit (rows : List (List ℕ)) (i j g : ℕ) (hg : g < rows.length) :
    (rowsBit rows i j).testBit g = ((rows[g]'hg)[i]?.getD 0).testBit j := by
  induction rows generalizing g with
  | nil => simp at hg
  | cons r rs ih =>
    rw [rowsBit_cons]
    have hlt1 : (if (r[i]?.getD 0).testBit j = true then 1 else 0) < 2 ^ 1 := by split <;> decide
    have htb := testBit_add_mul_two_pow (G := 1) (b := rowsBit rs i j) (k := g) hlt1
    rw [pow_one] at htb
    rw [htb]
    cases g with
    | zero =>
      simp only [List.getElem_cons_zero, show (0 : ℕ) < 1 by decide, ite_true]
      cases ((r[i]?.getD 0).testBit j) <;> simp
    | succ g =>
      simp only [List.getElem_cons_succ, show ¬ (g + 1 < 1) by omega, ite_false, Nat.add_sub_cancel]
      exact ih g (by simpa using hg)


/-! # 32-bit SWAR bit-scatter and lane arithmetic (up to 128 graphs per batch) -/

theorem natMod_tb (a n j : ℕ) : (Nat.mod a (2 ^ n)).testBit j = (decide (j < n) && a.testBit j) :=
  Nat.testBit_mod_two_pow a n j

theorem natMod_add_mul (x y z : ℕ) : Nat.mod (x + y * z) z = Nat.mod x z :=
  Nat.add_mul_mod_self_right x y z

theorem natMod_eq_of_lt {x z : ℕ} (h : x < z) : Nat.mod x z = x :=
  Nat.mod_eq_of_lt h

theorem natDiv_add_mod (a b : ℕ) : b * (a / b) + Nat.mod a b = a :=
  Nat.div_add_mod a b

theorem natMod_lt (a b : ℕ) (hb : 0 < b) : Nat.mod a b < b :=
  Nat.mod_lt a hb

theorem natMod_zero (b : ℕ) : Nat.mod 0 b = 0 :=
  Nat.zero_mod b

theorem natShr_tb (z s g : ℕ) : (Nat.shiftRight z s).testBit g = z.testBit (s + g) := by
  change (z >>> s).testBit g = _; exact Nat.testBit_shiftRight z

def lane32 (v g : ℕ) : ℕ := Nat.land (Nat.shiftRight v (32 * g)) 0xFFFFFFFF

private theorem lane32_eq_div_mod (v g : ℕ) : lane32 v g = Nat.mod (v / 2 ^ (32 * g)) (2 ^ 32) := by
  unfold lane32
  have h1 : Nat.shiftRight v (32 * g) = v / 2 ^ (32 * g) := Nat.shiftRight_eq_div_pow v (32 * g)
  have h2 : ∀ a, Nat.land a 0xFFFFFFFF = Nat.mod a (2 ^ 32) := fun a => Nat.and_two_pow_sub_one_eq_mod a 32
  rw [h1, h2]

theorem lane32_lt (v g : ℕ) : lane32 v g < 2 ^ 32 := by
  rw [lane32_eq_div_mod]; exact natMod_lt _ _ (by decide)

theorem lane32_testBit (v g j : ℕ) :
    (lane32 v g).testBit j = if j < 32 then v.testBit (32 * g + j) else false := by
  rw [lane32_eq_div_mod, natMod_tb, Nat.testBit_div_two_pow]
  by_cases hj : j < 32 <;> simp [hj, Nat.add_comm]

private theorem lane32_zero_iff (v : ℕ) : lane32 v 0 = Nat.mod v (2 ^ 32) := by
  rw [lane32_eq_div_mod]; simp

private theorem lane32_succ (v g : ℕ) : lane32 v (g + 1) = lane32 (v / 2 ^ 32) g := by
  have hp : 2 ^ (32 * (g + 1)) = 2 ^ 32 * 2 ^ (32 * g) := by rw [← pow_add]; congr 1; omega
  rw [lane32_eq_div_mod, lane32_eq_div_mod, hp, Nat.div_div_eq_div_mul]

private theorem div_mod_split32 (v : ℕ) : v = Nat.mod v (2 ^ 32) + (v / 2 ^ 32) * 2 ^ 32 := by
  have := natDiv_add_mod v (2 ^ 32)
  omega

theorem lane32_add_of_lt {G a b : ℕ} (h : ∀ g < G, lane32 a g + lane32 b g < 2 ^ 32) :
    ∀ g < G, lane32 (a + b) g = lane32 a g + lane32 b g := by
  induction G generalizing a b with
  | zero => intro g hg; omega
  | succ G ih =>
    have h0 : Nat.mod a (2 ^ 32) + Nat.mod b (2 ^ 32) < 2 ^ 32 := by
      simpa [lane32_zero_iff] using h 0 (by omega)
    have hsum : a + b = (Nat.mod a (2 ^ 32) + Nat.mod b (2 ^ 32)) + (a / 2 ^ 32 + b / 2 ^ 32) * 2 ^ 32 := by
      have ha := div_mod_split32 a
      have hb := div_mod_split32 b
      rw [Nat.add_mul]; omega
    have hmod : Nat.mod (a + b) (2 ^ 32) = Nat.mod a (2 ^ 32) + Nat.mod b (2 ^ 32) := by
      rw [hsum, natMod_add_mul, natMod_eq_of_lt h0]
    have hdiv : (a + b) / 2 ^ 32 = a / 2 ^ 32 + b / 2 ^ 32 := by
      rw [hsum, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt h0, Nat.zero_add]
    intro g hg
    cases g with
    | zero => simpa [lane32_zero_iff] using hmod
    | succ g =>
      rw [lane32_succ, lane32_succ, lane32_succ, hdiv]
      exact ih (fun g' hg' => by simpa [lane32_succ] using h (g' + 1) (by omega)) g (by omega)

theorem lane32_mul_small {G a c : ℕ} (h : ∀ g < G, lane32 a g * c < 2 ^ 32) :
    ∀ g < G, lane32 (a * c) g = lane32 a g * c := by
  induction c with
  | zero => intro g _; simp [lane32]
  | succ c ih =>
    intro g hg
    rw [Nat.mul_succ]
    have h1 : ∀ g' < G, lane32 a g' * c < 2 ^ 32 := fun g' hg' => by
      have := h g' hg'; rw [Nat.mul_succ] at this; omega
    have h2 : ∀ g' < G, lane32 (a * c) g' + lane32 a g' < 2 ^ 32 := fun g' hg' => by
      rw [ih h1 g' hg']; have := h g' hg'; rw [Nat.mul_succ] at this; omega
    rw [lane32_add_of_lt h2 g hg, ih h1 g hg, ← Nat.mul_succ]

theorem lane32_land (a b g : ℕ) : lane32 (Nat.land a b) g = Nat.land (lane32 a g) (lane32 b g) := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [natLand_tb, lane32_testBit, lane32_testBit, lane32_testBit, natLand_tb]
  by_cases hj : j < 32 <;> simp [hj, Nat.add_comm]

theorem lane32_shl1_of_lt {G a : ℕ} (h : ∀ g < G, lane32 a g * 2 < 2 ^ 32) :
    ∀ g < G, lane32 (Nat.shiftLeft a 1) g = lane32 a g * 2 := by
  intro g hg
  rw [natShl_eq, pow_one]
  exact lane32_mul_small h g hg

theorem lane32_shl2_of_lt {G a : ℕ} (h : ∀ g < G, lane32 a g * 4 < 2 ^ 32) :
    ∀ g < G, lane32 (Nat.shiftLeft a 2) g = lane32 a g * 4 := by
  intro g hg
  rw [natShl_eq]
  exact lane32_mul_small h g hg

def guardMask32 : ℕ → ℕ
  | 0 => 0
  | G + 1 => 2 ^ 31 + guardMask32 G * 2 ^ 32

private theorem guardMask32_mod (G : ℕ) : Nat.mod (guardMask32 (G + 1)) (2 ^ 32) = 2 ^ 31 := by
  rw [guardMask32, natMod_add_mul, natMod_eq_of_lt (by decide)]

private theorem guardMask32_div (G : ℕ) : guardMask32 (G + 1) / 2 ^ 32 = guardMask32 G := by
  rw [guardMask32, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt (by decide), Nat.zero_add]

theorem lane32_guardMask {G g : ℕ} (hg : g < G) : lane32 (guardMask32 G) g = 2 ^ 31 := by
  induction G generalizing g with
  | zero => omega
  | succ G ih =>
    cases g with
    | zero => rw [lane32_zero_iff, guardMask32_mod]
    | succ g => rw [lane32_succ, guardMask32_div]; exact ih (by omega)

theorem swar_sub_guard {G limit acc : ℕ}
    (hlim : ∀ g < G, lane32 limit g < 2 ^ 31)
    (hacc : ∀ g < G, lane32 acc g < 2 ^ 31)
    (hok : Nat.land (Nat.sub (Nat.add (guardMask32 G) limit) acc) (guardMask32 G) = guardMask32 G) :
    ∀ g < G, lane32 acc g ≤ lane32 limit g := by
  induction G generalizing limit acc with
  | zero => intro g hg; omega
  | succ G ih =>
    have hlim0 : Nat.mod limit (2 ^ 32) < 2 ^ 31 := by simpa [lane32_zero_iff] using hlim 0 (by omega)
    have hacc0 : Nat.mod acc (2 ^ 32) < 2 ^ 31 := by simpa [lane32_zero_iff] using hacc 0 (by omega)
    have hgl_split : guardMask32 (G + 1) + limit =
        (2 ^ 31 + Nat.mod limit (2 ^ 32)) + (guardMask32 G + limit / 2 ^ 32) * 2 ^ 32 := by
      have hl := div_mod_split32 limit
      rw [guardMask32, Nat.add_mul]; omega
    have hacc_split := div_mod_split32 acc
    have hlt_low : 2 ^ 31 + Nat.mod limit (2 ^ 32) - Nat.mod acc (2 ^ 32) < 2 ^ 32 := by omega
    have hbit31 : (Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc).testBit 31 = true := by
      have htb := congrArg (fun n => n.testBit 31) hok
      rw [natLand_tb] at htb
      have hgm : (guardMask32 (G + 1)).testBit 31 = true := by
        have := lane32_testBit (guardMask32 (G + 1)) 0 31
        rw [lane32_guardMask (by omega)] at this
        simp only [Nat.mul_zero, Nat.zero_add, show 31 < 32 by decide, ite_true] at this
        rw [← this]; decide
      rw [hgm, Bool.and_true] at htb
      exact htb
    have hsub_ge : acc / 2 ^ 32 ≤ guardMask32 G + limit / 2 ^ 32 := by
      by_contra hlt
      have hbig : guardMask32 (G + 1) + limit < acc := by
        have : guardMask32 G + limit / 2 ^ 32 + 1 ≤ acc / 2 ^ 32 := by omega
        have : (guardMask32 G + limit / 2 ^ 32) * 2 ^ 32 + 2 ^ 32 ≤ (acc / 2 ^ 32) * 2 ^ 32 := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this
        omega
      have hzero : Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc = 0 := Nat.sub_eq_zero_of_le hbig.le
      rw [hzero] at hbit31
      simp at hbit31
    have hsub_split : Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc =
        (2 ^ 31 + Nat.mod limit (2 ^ 32) - Nat.mod acc (2 ^ 32)) +
        (guardMask32 G + limit / 2 ^ 32 - acc / 2 ^ 32) * 2 ^ 32 := by
      change (guardMask32 (G + 1) + limit) - acc = _
      have hmul_le : (acc / 2 ^ 32) * 2 ^ 32 ≤ (guardMask32 G + limit / 2 ^ 32) * 2 ^ 32 :=
        Nat.mul_le_mul_right _ hsub_ge
      rw [Nat.sub_mul]
      omega
    have hmod_sub : Nat.mod (Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc) (2 ^ 32) =
        2 ^ 31 + Nat.mod limit (2 ^ 32) - Nat.mod acc (2 ^ 32) := by
      rw [hsub_split, natMod_add_mul, natMod_eq_of_lt hlt_low]
    have hdiv_sub : Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc / 2 ^ 32 =
        Nat.sub (Nat.add (guardMask32 G) (limit / 2 ^ 32)) (acc / 2 ^ 32) := by
      rw [hsub_split, Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hlt_low, Nat.zero_add]; rfl
    have h0 : Nat.mod acc (2 ^ 32) ≤ Nat.mod limit (2 ^ 32) := by
      by_contra hgt
      have hlt31 : Nat.mod (Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc) (2 ^ 32) < 2 ^ 31 := by
        rw [hmod_sub]; omega
      have htb0 : (lane32 (Nat.sub (Nat.add (guardMask32 (G + 1)) limit) acc) 0).testBit 31 = false := by
        rw [lane32_zero_iff]; exact Nat.testBit_lt_two_pow hlt31
      rw [lane32_testBit] at htb0
      simp only [Nat.mul_zero, Nat.zero_add, show (31 : ℕ) < 32 by decide, ite_true] at htb0
      rw [hbit31] at htb0; exact Bool.noConfusion htb0
    have hok_hi : Nat.land (Nat.sub (Nat.add (guardMask32 G) (limit / 2 ^ 32)) (acc / 2 ^ 32)) (guardMask32 G) = guardMask32 G := by
      rw [← hdiv_sub, ← guardMask32_div G]
      apply Nat.eq_of_testBit_eq; intro k
      rw [natLand_tb, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      have htb := congrArg (fun n => n.testBit (32 + k)) hok
      rw [natLand_tb] at htb
      simpa [Nat.add_comm] using htb
    intro g hg
    cases g with
    | zero => simpa [lane32_zero_iff] using h0
    | succ g =>
      rw [lane32_succ, lane32_succ]
      exact ih (fun g' hg' => by simpa [lane32_succ] using hlim (g' + 1) (by omega))
        (fun g' hg' => by simpa [lane32_succ] using hacc (g' + 1) (by omega)) hok_hi g (by omega)

private def scML0 : ℕ := 0xffffffffffffffff
private def scMH0 : ℕ := 0xffffffffffffffff0000000000000000
private def scML1 : ℕ := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
private def scMH1 : ℕ := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff00000000
private def scML2 : ℕ := 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff
private def scMH2 : ℕ := 0xffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000
private def scML3 : ℕ := 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff
private def scMH3 : ℕ := 0xff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00
private def scML4 : ℕ := 0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f
private def scMH4 : ℕ := 0xf000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f000000000000000000000000000000000000000000000000000000000000000f0
private def scML5 : ℕ := 0x300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003000000000000000000000000000000030000000000000000000000000000000300000000000000000000000000000003
private def scMH5 : ℕ := 0xc0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c0000000000000000000000000000000c
private def scML6 : ℕ := 0x1000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001000000000000000100000000000000010000000000000001
private def scMH6 : ℕ := 0x2000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002
def scatter32 (x : ℕ) : ℕ :=
  let x1 := Nat.lor (Nat.land x scML0) (Nat.shiftLeft (Nat.land x scMH0) 1984)
  let x2 := Nat.lor (Nat.land x1 scML1) (Nat.shiftLeft (Nat.land x1 scMH1) 992)
  let x3 := Nat.lor (Nat.land x2 scML2) (Nat.shiftLeft (Nat.land x2 scMH2) 496)
  let x4 := Nat.lor (Nat.land x3 scML3) (Nat.shiftLeft (Nat.land x3 scMH3) 248)
  let x5 := Nat.lor (Nat.land x4 scML4) (Nat.shiftLeft (Nat.land x4 scMH4) 124)
  let x6 := Nat.lor (Nat.land x5 scML5) (Nat.shiftLeft (Nat.land x5 scMH5) 62)
  let x7 := Nat.lor (Nat.land x6 scML6) (Nat.shiftLeft (Nat.land x6 scMH6) 31)
  x7

private def scMaskCheck (ml mh B : ℕ) : Bool :=
  (List.range 64).all fun q => (List.range 64).all fun s =>
    let p := q * 64 + s
    let r := Nat.mod p (64 * B)
    (ml.testBit p == decide (r < B)) && (mh.testBit p == decide (B ≤ r ∧ r < 2 * B))

private theorem scM0_ok : scMaskCheck scML0 scMH0 64 = true := rfl
private theorem scM1_ok : scMaskCheck scML1 scMH1 32 = true := rfl
private theorem scM2_ok : scMaskCheck scML2 scMH2 16 = true := rfl
private theorem scM3_ok : scMaskCheck scML3 scMH3 8 = true := rfl
private theorem scM4_ok : scMaskCheck scML4 scMH4 4 = true := rfl
private theorem scM5_ok : scMaskCheck scML5 scMH5 2 = true := rfl
private theorem scM6_ok : scMaskCheck scML6 scMH6 1 = true := rfl

private theorem scatterStep_inv {ml mh B y x : ℕ} (hB : 0 < B)
    (hmask : scMaskCheck ml mh B = true)
    (hy : ∀ p < 4096, y.testBit p = if Nat.mod p (64 * B) < 2 * B then x.testBit (p / (64 * B) * (2 * B) + Nat.mod p (64 * B)) else false) :
    ∀ p < 4096,
      (Nat.lor (Nat.land y ml) (Nat.shiftLeft (Nat.land y mh) (31 * B))).testBit p =
        if Nat.mod p (32 * B) < B then x.testBit (p / (32 * B) * B + Nat.mod p (32 * B)) else false := by
  simp only [scMaskCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hmask
  have hall2 := hmask
  have hall : ∀ p < 4096, ml.testBit p = decide (Nat.mod p (64 * B) < B) ∧
      mh.testBit p = decide (B ≤ Nat.mod p (64 * B) ∧ Nat.mod p (64 * B) < 2 * B) := by
    intro p hp
    have hspec := hall2 (p / 64) (by omega) (Nat.mod p 64) (natMod_lt p 64 (by decide))
    have hrew : p / 64 * 64 + Nat.mod p 64 = p := by have := natDiv_add_mod p 64; omega
    simpa only [hrew] using hspec
  intro p hp
  have hp_spec := hall p hp
  have hshl : ∀ a k, (Nat.shiftLeft a (31 * B)).testBit k = (decide (31 * B ≤ k) && a.testBit (k - 31 * B)) := fun a k => by change (a <<< (31 * B)).testBit k = _; exact Nat.testBit_shiftLeft a
  rw [natLor_tb, natLand_tb, hshl, natLand_tb]
  have hr_mod : Nat.mod p (64 * B) < 64 * B := natMod_lt p (64 * B) (by omega)
  have hdiv64 : p = p / (64 * B) * (64 * B) + Nat.mod p (64 * B) := by
    have := natDiv_add_mod p (64 * B); rw [Nat.mul_comm] at this; omega
  have h2x32 : 2 * (p / (64 * B)) * (32 * B) = p / (64 * B) * (64 * B) := by
    rw [Nat.mul_comm 2, Nat.mul_assoc]; congr 1; omega
  have hsucc : ∀ q, 0 < q → q * (64 * B) = (q - 1) * (64 * B) + 64 * B := fun q hq => by
    cases q with | zero => omega | succ k => simp [Nat.succ_mul]
  by_cases hlow : Nat.mod p (64 * B) < B
  · have hml1 : ml.testBit p = true := by rw [hp_spec.1]; exact decide_eq_true hlow
    have hsh : ¬ (31 * B ≤ p ∧ (y.testBit (p - 31 * B) = true ∧ mh.testBit (p - 31 * B) = true)) := by
      rintro ⟨hge, _, hmh1⟩
      have hp' : p - 31 * B < 4096 := by omega
      have hspec' := (hall (p - 31 * B) hp').2
      rw [hmh1] at hspec'
      have hrb : B ≤ Nat.mod (p - 31 * B) (64 * B) ∧ Nat.mod (p - 31 * B) (64 * B) < 2 * B :=
        of_decide_eq_true hspec'.symm
      have hmod' : Nat.mod (p - 31 * B) (64 * B) = Nat.mod p (64 * B) + 33 * B := by
        have hpos : 0 < p / (64 * B) := by
          by_contra hz
          have h0 : p / (64 * B) = 0 := Nat.eq_zero_of_not_pos hz
          rw [h0, Nat.zero_mul, Nat.zero_add] at hdiv64; omega
        have hrew : p - 31 * B = (Nat.mod p (64 * B) + 33 * B) + (p / (64 * B) - 1) * (64 * B) := by
          have := hsucc (p / (64 * B)) hpos; omega
        rw [hrew, natMod_add_mul, natMod_eq_of_lt (by omega)]
      omega
    have hhi_f : (decide (31 * B ≤ p) && (y.testBit (p - 31 * B) && mh.testBit (p - 31 * B))) = false := by
      cases h1 : decide (31 * B ≤ p) <;> cases h2 : y.testBit (p - 31 * B) <;> cases h3 : mh.testBit (p - 31 * B) <;>
        try rfl
      exact absurd ⟨of_decide_eq_true h1, h2, h3⟩ hsh
    have hp32 : p = Nat.mod p (64 * B) + (2 * (p / (64 * B))) * (32 * B) := by omega
    have hmod32 : Nat.mod p (32 * B) = Nat.mod p (64 * B) := by
      conv_lhs => rw [hp32]
      rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
    have hdiv32 : p / (32 * B) = 2 * (p / (64 * B)) := by
      conv_lhs => rw [hp32]
      rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
    rw [hml1, Bool.and_true, hhi_f, Bool.or_false, hy p hp, ite_eq_left (by omega), ite_eq_left (by omega), hdiv32, hmod32]
    congr 1; rw [Nat.mul_assoc, Nat.mul_left_comm]
  · have hml0 : ml.testBit p = false := by rw [hp_spec.1]; exact decide_eq_false hlow
    rw [hml0, Bool.and_false, Bool.false_or]
    by_cases hmid : 32 * B ≤ Nat.mod p (64 * B) ∧ Nat.mod p (64 * B) < 33 * B
    · have hge : 31 * B ≤ p := by omega
      have hp' : p - 31 * B < 4096 := by omega
      have hrew' : p - 31 * B = (Nat.mod p (64 * B) - 31 * B) + p / (64 * B) * (64 * B) := by omega
      have hmod' : Nat.mod (p - 31 * B) (64 * B) = Nat.mod p (64 * B) - 31 * B := by
        conv_lhs => rw [hrew']
        rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
      have hdiv' : (p - 31 * B) / (64 * B) = p / (64 * B) := by
        conv_lhs => rw [hrew']
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hmh1 : mh.testBit (p - 31 * B) = true := by
        rw [(hall (p - 31 * B) hp').2]; exact decide_eq_true (by omega)
      have hp32 : p = (Nat.mod p (64 * B) - 32 * B) + (2 * (p / (64 * B)) + 1) * (32 * B) := by
        rw [Nat.add_mul, one_mul]; omega
      have hmod32 : Nat.mod p (32 * B) = Nat.mod p (64 * B) - 32 * B := by
        conv_lhs => rw [hp32]
        rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
      have hdiv32 : p / (32 * B) = 2 * (p / (64 * B)) + 1 := by
        conv_lhs => rw [hp32]
        rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [decide_eq_true hge, Bool.true_and, hmh1, Bool.and_true, hy (p - 31 * B) hp',
        ite_eq_left (by omega), ite_eq_left (by omega), hdiv', hmod', hdiv32, hmod32]
      congr 1; rw [Nat.add_mul, one_mul, Nat.mul_assoc, Nat.mul_left_comm]; omega
    · have hnot32 : ¬ (Nat.mod p (32 * B) < B) := by
        by_cases hlt32 : Nat.mod p (64 * B) < 32 * B
        · have hp32 : p = Nat.mod p (64 * B) + (2 * (p / (64 * B))) * (32 * B) := by omega
          have hmod32 : Nat.mod p (32 * B) = Nat.mod p (64 * B) := by
            conv_lhs => rw [hp32]
            rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
          omega
        · have hp32 : p = (Nat.mod p (64 * B) - 32 * B) + (2 * (p / (64 * B)) + 1) * (32 * B) := by
            rw [Nat.add_mul, one_mul]; omega
          have hmod32 : Nat.mod p (32 * B) = Nat.mod p (64 * B) - 32 * B := by
            conv_lhs => rw [hp32]
            rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
          omega
      rw [ite_eq_right hnot32]
      by_cases hge : 31 * B ≤ p
      · have hp' : p - 31 * B < 4096 := by omega
        have hmh0 : mh.testBit (p - 31 * B) = false := by
          rw [(hall (p - 31 * B) hp').2]
          by_cases hlt31 : Nat.mod p (64 * B) < 31 * B
          · have hpos : 0 < p / (64 * B) := by
              by_contra hz
              have h0 : p / (64 * B) = 0 := Nat.eq_zero_of_not_pos hz
              rw [h0, Nat.zero_mul, Nat.zero_add] at hdiv64; omega
            have hrew : p - 31 * B = (Nat.mod p (64 * B) + 33 * B) + (p / (64 * B) - 1) * (64 * B) := by
              have := hsucc (p / (64 * B)) hpos; omega
            have hmod' : Nat.mod (p - 31 * B) (64 * B) = Nat.mod p (64 * B) + 33 * B := by
              conv_lhs => rw [hrew]
              rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
            rw [hmod']; exact decide_eq_false (by omega)
          · have hrew : p - 31 * B = (Nat.mod p (64 * B) - 31 * B) + p / (64 * B) * (64 * B) := by omega
            have hmod' : Nat.mod (p - 31 * B) (64 * B) = Nat.mod p (64 * B) - 31 * B := by
              conv_lhs => rw [hrew]
              rw [natMod_add_mul, natMod_eq_of_lt (by omega)]
            rw [hmod']; exact decide_eq_false (by omega)
        simp [hge, hmh0]
      · simp [hge]

theorem scatter32_lane {x g : ℕ} (hx : x < 2 ^ 128) (hg : g < 128) :
    lane32 (scatter32 x) g = (x.testBit g).toNat := by
  have h0 := scM0_ok; have h1 := scM1_ok; have h2 := scM2_ok
  have h3 := scM3_ok; have h4 := scM4_ok; have h5 := scM5_ok; have h6 := scM6_ok
  have inv0 : ∀ p < 4096, x.testBit p = if Nat.mod p (64 * 64) < 2 * 64 then x.testBit (p / (64 * 64) * (2 * 64) + Nat.mod p (64 * 64)) else false := by
    intro p hp
    rw [natMod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    by_cases h128 : p < 128
    · simp [h128]
    · simp only [show ¬ (p < 2 * 64) by omega, ite_false]
      exact Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have inv1 := scatterStep_inv (B := 64) (by decide) h0 inv0
  have inv2 := scatterStep_inv (B := 32) (by decide) h1 inv1
  have inv3 := scatterStep_inv (B := 16) (by decide) h2 inv2
  have inv4 := scatterStep_inv (B := 8) (by decide) h3 inv3
  have inv5 := scatterStep_inv (B := 4) (by decide) h4 inv4
  have inv6 := scatterStep_inv (B := 2) (by decide) h5 inv5
  have inv7 := scatterStep_inv (B := 1) (by decide) h6 inv6
  apply Nat.eq_of_testBit_eq; intro j
  rw [lane32_testBit]
  by_cases hj : j < 32
  · rw [ite_eq_left hj]
    have hp : 32 * g + j < 4096 := by omega
    unfold scatter32
    dsimp only
    rw [inv7 (32 * g + j) hp]
    have hmod : Nat.mod (32 * g + j) 32 = j := by
      have : 32 * g + j = j + g * 32 := by omega
      rw [this, natMod_add_mul, natMod_eq_of_lt hj]
    have hdiv : (32 * g + j) / 32 = g := by
      have : 32 * g + j = j + g * 32 := by omega
      rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 32), Nat.div_eq_of_lt hj, Nat.zero_add]
    rw [show 32 * 1 = 32 from rfl, hmod, hdiv]
    cases j with
    | zero =>
      simp only [show (0 : ℕ) < 1 by decide, ite_true, Nat.mul_one, Nat.add_zero]
      cases x.testBit g <;> simp
    | succ j =>
      simp only [show ¬ (j + 1 < 1) by omega, ite_false]
      cases x.testBit g <;> simp
      exact Nat.testBit_lt_two_pow (show 1 < 2 ^ (j + 1) from Nat.one_lt_two_pow (by omega))
  · rw [ite_eq_right hj]
    cases x.testBit g <;> simp
    exact Nat.testBit_lt_two_pow (show 1 < 2 ^ j from Nat.one_lt_two_pow (by omega))

theorem lane32_scatter32_mask {G x g : ℕ} (hG : G ≤ 128) (hx : x < 2 ^ G) (hg : g < G) :
    lane32 (Nat.mul (scatter32 x) 0xFFFFFFFF) g = if x.testBit g = true then 0xFFFFFFFF else 0 := by
  have hx128 : x < 2 ^ 128 := hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hG)
  have hbound : ∀ g' < G, lane32 (scatter32 x) g' * 0xFFFFFFFF < 2 ^ 32 := by
    intro g' hg'
    rw [scatter32_lane hx128 (hg'.trans_le hG)]
    cases x.testBit g' <;> decide
  change lane32 (scatter32 x * 0xFFFFFFFF) g = _
  rw [lane32_mul_small hbound g hg, scatter32_lane hx128 (hg.trans_le hG)]
  cases x.testBit g <;> simp

theorem lane32_land_mask32 {G x cw g : ℕ} (hG : G ≤ 128) (hx : x < 2 ^ G) (hg : g < G) :
    lane32 (Nat.land (Nat.mul (scatter32 x) 0xFFFFFFFF) cw) g = if x.testBit g = true then lane32 cw g else 0 := by
  rw [lane32_land, lane32_scatter32_mask hG hx hg]
  cases x.testBit g
  · simp
  · simp only [ite_true]
    change (0xFFFFFFFF &&& lane32 cw g) = lane32 cw g
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 32) (lane32_lt cw g)

def swarAccum32 (G fullG : ℕ) (swarC : Array ℕ) (b0 b1 b2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 =>
    let sh := s * G
    let r0 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b0 sh) fullG)) 0xFFFFFFFF
    let r1 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 sh) fullG)) 0xFFFFFFFF
    let r2 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 sh) fullG)) 0xFFFFFFFF
    let cw := swarC.getD s 0
    let term := Nat.add (Nat.land r0 cw)
      (Nat.add (Nat.shiftLeft (Nat.land r1 cw) 1) (Nat.shiftLeft (Nat.land r2 cw) 2))
    Nat.add (swarAccum32 G fullG swarC b0 b1 b2 s) term

theorem lane32_swarAccum32 {G S : ℕ} (hG : G ≤ 128) (swarC : Array ℕ) (b0 b1 b2 : ℕ)
    (hsum : ∀ g < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * 7) < 2 ^ 32) :
    ∀ g < G, lane32 (swarAccum32 G (ones G) swarC b0 b1 b2 S) g =
      ∑ s : Fin S, lane32 (swarC.getD s.val 0) g *
        (((b0.testBit (s.val * G + g)).toNat) + 2 * ((b1.testBit (s.val * G + g)).toNat) +
          4 * ((b2.testBit (s.val * G + g)).toNat)) := by
  induction S with
  | zero => intro g _; simp [swarAccum32, lane32]
  | succ S ih =>
    have hsum_prev : ∀ g < G, (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * 7) < 2 ^ 32 := by
      intro g hg
      have hfull := hsum g hg
      rw [Fin.sum_univ_castSucc] at hfull; simp only [Fin.val_castSucc, Fin.val_last] at hfull
      omega
    have hlt_mask : ∀ z, Nat.land (Nat.shiftRight z (S * G)) (ones G) < 2 ^ G := by
      intro z
      have : Nat.land (Nat.shiftRight z (S * G)) (ones G) ≤ ones G := Nat.and_le_right
      have h1 : ones G < 2 ^ G := by rw [ones, Nat.shiftLeft_eq, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos G) (by decide : 0 < 1)
      omega
    have htb_mask : ∀ z g, g < G → (Nat.land (Nat.shiftRight z (S * G)) (ones G)).testBit g = z.testBit (S * G + g) := by
      intro z g hg
      rw [natLand_tb, ones_bit.mpr hg, Bool.and_true, natShr_tb]
    have hterm : ∀ g < G,
        let r0 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b0 (S * G)) (ones G))) 0xFFFFFFFF
        let r1 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 (S * G)) (ones G))) 0xFFFFFFFF
        let r2 := Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 (S * G)) (ones G))) 0xFFFFFFFF
        let cw := swarC.getD S 0
        lane32 (Nat.add (Nat.land r0 cw) (Nat.add (Nat.shiftLeft (Nat.land r1 cw) 1) (Nat.shiftLeft (Nat.land r2 cw) 2))) g =
          lane32 cw g * ((b0.testBit (S * G + g)).toNat + 2 * (b1.testBit (S * G + g)).toNat + 4 * (b2.testBit (S * G + g)).toNat) := by
      intro g hg
      dsimp only
      have hcw_le : ∀ g' < G, lane32 (swarC.getD S 0) g' * 7 < 2 ^ 32 := by
        intro g' hg'
        have hfull := hsum g' hg'
        rw [Fin.sum_univ_castSucc] at hfull; simp only [Fin.val_castSucc, Fin.val_last] at hfull
        simpa using (Nat.le_add_left _ _).trans_lt hfull
      have hl0 : ∀ g' < G, lane32 (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b0 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) g' =
          if b0.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0 := fun g' hg' => by
        rw [lane32_land_mask32 hG (hlt_mask b0) hg', htb_mask b0 g' hg']
      have hl1 : ∀ g' < G, lane32 (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) g' =
          if b1.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0 := fun g' hg' => by
        rw [lane32_land_mask32 hG (hlt_mask b1) hg', htb_mask b1 g' hg']
      have hl2 : ∀ g' < G, lane32 (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) g' =
          if b2.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0 := fun g' hg' => by
        rw [lane32_land_mask32 hG (hlt_mask b2) hg', htb_mask b2 g' hg']
      have hs1 : ∀ g' < G, lane32 (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 1) g' =
          (if b1.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0) * 2 := fun g' hg' => by
        rw [lane32_shl1_of_lt (fun k hk => by rw [hl1 k hk]; have := hcw_le k hk; split <;> omega) g' hg', hl1 g' hg']
      have hs2 : ∀ g' < G, lane32 (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 2) g' =
          (if b2.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0) * 4 := fun g' hg' => by
        rw [lane32_shl2_of_lt (fun k hk => by rw [hl2 k hk]; have := hcw_le k hk; split <;> omega) g' hg', hl2 g' hg']
      have h12 : ∀ g' < G, lane32 (Nat.add (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 1)
          (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 2)) g' =
          (if b1.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0) * 2 +
          (if b2.testBit (S * G + g') = true then lane32 (swarC.getD S 0) g' else 0) * 4 := fun g' hg' => by
        change lane32 (_ + _) g' = _
        rw [lane32_add_of_lt (fun k hk => by rw [hs1 k hk, hs2 k hk]; have := hcw_le k hk; split <;> split <;> omega) g' hg', hs1 g' hg', hs2 g' hg']
      change lane32 (_ + _) g = _
      rw [lane32_add_of_lt (fun k hk => by rw [hl0 k hk, h12 k hk]; have := hcw_le k hk; split <;> split <;> split <;> omega) g hg, hl0 g hg, h12 g hg]
      cases b0.testBit (S * G + g) <;> cases b1.testBit (S * G + g) <;> cases b2.testBit (S * G + g) <;> simp <;> omega
    intro g hg
    rw [swarAccum32, Fin.sum_univ_castSucc]
    change lane32 (_ + _) g = _
    have hlt_all : ∀ g' < G,
        lane32 (swarAccum32 G (ones G) swarC b0 b1 b2 S) g' +
        lane32 (Nat.add (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b0 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0))
          (Nat.add (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b1 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 1)
            (Nat.shiftLeft (Nat.land (Nat.mul (scatter32 (Nat.land (Nat.shiftRight b2 (S * G)) (ones G))) 0xFFFFFFFF) (swarC.getD S 0)) 2))) g' < 2 ^ 32 := by
      intro g' hg'
      rw [ih hsum_prev g' hg', hterm g' hg']
      have hfull := hsum g' hg'
      rw [Fin.sum_univ_castSucc] at hfull; simp only [Fin.val_castSucc, Fin.val_last] at hfull
      have hle1 : (∑ s : Fin S, lane32 (swarC.getD s.val 0) g' *
          ((b0.testBit (s.val * G + g')).toNat + 2 * (b1.testBit (s.val * G + g')).toNat + 4 * (b2.testBit (s.val * G + g')).toNat)) ≤
          ∑ s : Fin S, lane32 (swarC.getD s.val 0) g' * 7 := by
        apply Finset.sum_le_sum; intro s _
        apply Nat.mul_le_mul_left
        cases b0.testBit (s.val * G + g') <;> cases b1.testBit (s.val * G + g') <;> cases b2.testBit (s.val * G + g') <;> decide
      have hle2 : lane32 (swarC.getD S 0) g' *
          ((b0.testBit (S * G + g')).toNat + 2 * (b1.testBit (S * G + g')).toNat + 4 * (b2.testBit (S * G + g')).toNat) ≤
          lane32 (swarC.getD S 0) g' * 7 := by
        apply Nat.mul_le_mul_left
        cases b0.testBit (S * G + g') <;> cases b1.testBit (S * G + g') <;> cases b2.testBit (S * G + g') <;> decide
      omega
    rw [lane32_add_of_lt hlt_all g hg, ih hsum_prev g hg, hterm g hg]; rfl

/-! # Shared helpers for weighted batch verifiers -/

private def L := Nat.land
private def O := Nat.lor
private def X := Nat.xor

def sup13W (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ) (W : Matrix) (B : ℕ) : ℕ :=
  L (O c0 (W B 0)) (L (O c1 (W B 1)) (L (O c2 (W B 2))
  (L (O c3 (W B 3)) (L (O c4 (W B 4)) (L (O c5 (W B 5))
  (L (O c6 (W B 6)) (L (O c7 (W B 7)) (L (O c8 (W B 8))
  (L (O c9 (W B 9)) (L (O c10 (W B 10))
  (L (O c11 (W B 11)) (O c12 (W B 12)))))))))))))

theorem sup13W_bit {h B : ℕ} {W : Matrix} {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ} :
    (sup13W c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 W B).testBit h = true ↔
      (c0.testBit h = true ∨ (W B 0).testBit h = true) ∧
      (c1.testBit h = true ∨ (W B 1).testBit h = true) ∧
      (c2.testBit h = true ∨ (W B 2).testBit h = true) ∧
      (c3.testBit h = true ∨ (W B 3).testBit h = true) ∧
      (c4.testBit h = true ∨ (W B 4).testBit h = true) ∧
      (c5.testBit h = true ∨ (W B 5).testBit h = true) ∧
      (c6.testBit h = true ∨ (W B 6).testBit h = true) ∧
      (c7.testBit h = true ∨ (W B 7).testBit h = true) ∧
      (c8.testBit h = true ∨ (W B 8).testBit h = true) ∧
      (c9.testBit h = true ∨ (W B 9).testBit h = true) ∧
      (c10.testBit h = true ∨ (W B 10).testBit h = true) ∧
      (c11.testBit h = true ∨ (W B 11).testBit h = true) ∧
      (c12.testBit h = true ∨ (W B 12).testBit h = true) := by
  simp only [sup13W, L, O, natLand_bit, natLor_bit]

def monoPairW (fullT : ℕ) (W : Matrix) (A B : ℕ) : ℕ :=
  L (O (X fullT (W A 0)) (W B 0)) (L (O (X fullT (W A 1)) (W B 1)) (L (O (X fullT (W A 2)) (W B 2))
  (L (O (X fullT (W A 3)) (W B 3)) (L (O (X fullT (W A 4)) (W B 4)) (L (O (X fullT (W A 5)) (W B 5))
  (L (O (X fullT (W A 6)) (W B 6)) (L (O (X fullT (W A 7)) (W B 7)) (L (O (X fullT (W A 8)) (W B 8))
  (L (O (X fullT (W A 9)) (W B 9)) (L (O (X fullT (W A 10)) (W B 10))
  (L (O (X fullT (W A 11)) (W B 11)) (O (X fullT (W A 12)) (W B 12)))))))))))))

theorem monoPairW_bit {fullT h A B : ℕ} {W : Matrix} (hf : fullT.testBit h = true)
    (hm : (monoPairW fullT W A B).testBit h = true) :
    ∀ x : V, (W A x.val).testBit h = true → (W B x.val).testBit h = true := by
  rcases (by simpa only [monoPairW, L, O, X, natLand_bit, natLor_bit, natXor_tb, hf] using hm) with
    ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  intro x hx
  have imp : ∀ {p q : Bool}, (xor true p = true ∨ q = true) → p = true → q = true := by
    intro p q h hp; subst hp; simpa using h
  fin_cases x
  · exact imp h0 hx
  · exact imp h1 hx
  · exact imp h2 hx
  · exact imp h3 hx
  · exact imp h4 hx
  · exact imp h5 hx
  · exact imp h6 hx
  · exact imp h7 hx
  · exact imp h8 hx
  · exact imp h9 hx
  · exact imp h10 hx
  · exact imp h11 hx
  · exact imp h12 hx

def allL1 (f : ℕ → Bool) : ℕ → Bool | 0 => true | i + 1 => f i && allL1 f i
def allL2b (f : ℕ → ℕ → Bool) (j : ℕ) : ℕ → Bool | 0 => true | i + 1 => f i j && allL2b f j i
def allL2 (f : ℕ → ℕ → Bool) : ℕ → Bool | 0 => true | j + 1 => allL2b f j j && allL2 f j
def allL3c (f : ℕ → ℕ → ℕ → Bool) (j k : ℕ) : ℕ → Bool | 0 => true | i + 1 => f i j k && allL3c f j k i
def allL3b (f : ℕ → ℕ → ℕ → Bool) (k : ℕ) : ℕ → Bool | 0 => true | j + 1 => allL3c f j k j && allL3b f k j
def allL3 (f : ℕ → ℕ → ℕ → Bool) : ℕ → Bool | 0 => true | k + 1 => allL3b f k k && allL3 f k

theorem allL1_true {f : ℕ → Bool} {n : ℕ} (h : allL1 f n = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allL1, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

theorem allL2b_true {f : ℕ → ℕ → Bool} {j n : ℕ} (h : allL2b f j n = true) : ∀ i < n, f i j = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allL2b, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

theorem allL2_true {f : ℕ → ℕ → Bool} {n : ℕ} (h : allL2 f n = true) : ∀ i j, i < j → j < n → f i j = true := by
  induction n with
  | zero => intro i j _ hj; omega
  | succ n ih =>
    simp only [allL2, Bool.and_eq_true] at h
    intro i j hij hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 i j hij hlt
    · exact allL2b_true h.1 i hij

theorem allL3c_true {f : ℕ → ℕ → ℕ → Bool} {j k n : ℕ} (h : allL3c f j k n = true) : ∀ i < n, f i j k = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [allL3c, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact ih h.2 i hlt
    · exact h.1

theorem allL3b_true {f : ℕ → ℕ → ℕ → Bool} {k n : ℕ} (h : allL3b f k n = true) : ∀ i j, i < j → j < n → f i j k = true := by
  induction n with
  | zero => intro i j _ hj; omega
  | succ n ih =>
    simp only [allL3b, Bool.and_eq_true] at h
    intro i j hij hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 i j hij hlt
    · exact allL3c_true h.1 i hij

theorem allL3_true {f : ℕ → ℕ → ℕ → Bool} {n : ℕ} (h : allL3 f n = true) : ∀ i j k, i < j → j < k → k < n → f i j k = true := by
  induction n with
  | zero => intro i j k _ _ hk; omega
  | succ n ih =>
    simp only [allL3, Bool.and_eq_true] at h
    intro i j k hij hjk hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 i j k hij hjk hlt
    · exact allL3b_true h.1 i j hij hjk

def checkStaticSWAR (G S : ℕ) (swarC : Array ℕ) (swarM : ℕ) : Bool :=
  decide (G ≤ 128) &&
  (List.range G).all (fun g =>
    let mg := lane32 swarM g
    decide (0 < mg && mg < 2 ^ 25) &&
    decide (((List.range S).map fun s => lane32 (swarC.getD s 0) g * 7).sum < 2 ^ 31))

theorem checkStaticSWAR_true {G S : ℕ} {swarC : Array ℕ} {swarM : ℕ}
    (h : checkStaticSWAR G S swarC swarM = true) :
    G ≤ 128 ∧ ∀ g < G, 0 < lane32 swarM g ∧ lane32 swarM g < 2 ^ 25 ∧
      (∑ s : Fin S, lane32 (swarC.getD s.val 0) g * 7) < 2 ^ 31 := by
  unfold checkStaticSWAR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  refine ⟨h.1, fun g hg => ?_⟩
  have h1 := h.2 g hg
  refine ⟨h1.1.1, h1.1.2, ?_⟩
  have hsum_gen : ∀ n (f : ℕ → ℕ), ((List.range n).map f).sum = ∑ s : Fin n, f s.val := by
    intro n f; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp
  have hsum := hsum_gen S (fun s => lane32 (swarC.getD s 0) g * 7)
  exact hsum ▸ h1.2

def orList (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => f x
  | x :: y :: rest => Nat.lor (f x) (orList f (y :: rest))

def andList (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | [x] => f x
  | x :: y :: rest => Nat.land (f x) (andList f (y :: rest))

theorem orList_bit {f : ℕ → ℕ} {xs : List ℕ} {h : ℕ} :
    (orList f xs).testBit h = true → ∃ x ∈ xs, (f x).testBit h = true := by
  induction xs with
  | nil => simp [orList]
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro hx; exact ⟨x, by simp, hx⟩
    | cons y rest =>
      intro hx
      rw [orList, natLor_bit] at hx
      rcases hx with hx | hrest
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨z, hz, hzb⟩ := ih hrest
        exact ⟨z, List.mem_cons_of_mem x hz, hzb⟩

theorem andList_bit {f : ℕ → ℕ} {xs : List ℕ} {h : ℕ} (hne : xs ≠ []) :
    (andList f xs).testBit h = true → ∀ x ∈ xs, (f x).testBit h = true := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro hx z hz
      simp only [List.mem_singleton] at hz
      subst hz; exact hx
    | cons y rest =>
      intro hx z hz
      rw [andList, natLand_bit] at hx
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact hx.1
      · exact ih (by simp) hx.2 z (by simpa using hrest)

end Vizing13

end
