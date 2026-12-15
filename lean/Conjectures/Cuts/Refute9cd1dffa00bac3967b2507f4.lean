import Mathlib
namespace E8
open Finset
def low (n : ℕ) := (1 <<< n) - 1
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma lowbit (n i : ℕ) : (low n).testBit i = decide (i < n) := by
  simp [low, Nat.shiftLeft_eq]
def rep (d : ℕ) : ℕ → ℕ
| 0 => 1
| k+1 => let a := rep d k; a ||| (a <<< (min (d * 2^k) 106753) &&& low 106753)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma reps (d k i : ℕ) (hi : i ≤ 106752) : (rep d k).testBit i = true ↔ ∃ t < 2^k, i = d*t := by
  induction k generalizing i with
  | zero =>
    simp [rep]; rw [show (1 : ℕ) = low 1 by decide, lowbit]; simp
  | succ k ih =>
    simp only [rep, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, lowbit, show i < 106753 by omega, and_true, pow_succ]
    rw [ih i hi, ih _ (by omega)]
    have he : i ≥ min (d * 2^k) 106753 ↔ i ≥ d * 2^k := by omega
    rw [he, show i - min (d * 2^k) 106753 = i - d * 2^k by omega]
    constructor
    · rintro (⟨t,h,rfl⟩ | ⟨h, t, ht, e⟩)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨2^k+t, by omega, by rw [Nat.mul_add]; omega⟩
    · rintro ⟨t,h,rfl⟩
      by_cases ht : t < 2^k
      · exact .inl ⟨t,ht,rfl⟩
      · exact .inr ⟨Nat.mul_le_mul_left _ (by omega), t-2^k, by omega, (Nat.mul_sub ..).symm⟩
def bad (rev : Bool) (d : ℕ) :=
  if rev then (rep d 17 <<< (106752 % d)) &&& low (106752-d)
  else (rep d 17 >>> (d+1)) <<< (d+1)
def sieve (rev : Bool) : ℕ → ℕ
| 0 => 0
| k+1 => sieve rev k ||| bad rev (k+2)
def coord (r : Bool) (i : ℕ) := if r then 106752-i else i
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma badbit (r : Bool) (d i : ℕ) (hd : 2 ≤ d) (hi : i ≤ 106752) :
    (bad r d).testBit i = true ↔ d < coord r i ∧ d ∣ coord r i := by
  have aux (j : ℕ) (hj : j ≤ 106752) :
      (rep d 17).testBit j = true ↔ d ∣ j := by
    rw [reps _ _ _ hj]
    constructor
    · exact fun ⟨t,_,e⟩ => ⟨t,e⟩
    · rintro ⟨t, ht⟩
      have := Nat.le_mul_of_pos_left t (show 0 < d by omega)
      exact ⟨t, by norm_num; omega, ht⟩
  cases r
  · simp only [bad, coord, Bool.false_eq_true, ↓reduceIte, Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : d < i
    · rw [show d+1+(i-(d+1)) = i by omega, aux i hi]
      omega
    · simp [h, show ¬i ≥ d+1 by omega]
  · simp only [bad, coord, ↓reduceIte, Nat.testBit_and, Nat.testBit_shiftLeft,
      lowbit, Bool.and_eq_true, decide_eq_true_eq]
    rw [aux (i - 106752 % d) (by omega)]
    have H := Nat.mod_add_div 106752 d
    have L := Nat.mod_lt 106752 (show 0 < d by omega)
    constructor
    · rintro ⟨⟨h,t,ht⟩,h'⟩
      exact ⟨by omega, 106752/d-t, by rw [Nat.mul_sub]; omega⟩
    · rintro ⟨h,t,ht⟩
      have le : t ≤ 106752/d := (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; omega)
      have := Nat.mul_le_mul_left d le
      exact ⟨⟨by omega,106752/d-t, by rw [Nat.mul_sub]; omega⟩,by omega⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma sievebit (r : Bool) (k i : ℕ) (hi : i ≤ 106752) :
    (sieve r k).testBit i = true ↔ ∃ d, 2 ≤ d ∧ d ≤ k+1 ∧ d < coord r i ∧ d ∣ coord r i := by
  induction k with
  | zero => simp [sieve]; omega
  | succ k ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, badbit _ _ _ (by omega) hi]
    constructor
    · rintro (⟨d,h,l,g⟩|g)
      · exact ⟨d,h,by omega,g⟩
      · exact ⟨k+2,by omega,by omega,g⟩
    · rintro ⟨d,h,l,g⟩
      by_cases e : d = k+2
      · subst d; exact Or.inr g
      · exact Or.inl ⟨d,h,by omega,g⟩
def primes (r : Bool) := (sieve r 325 ^^^ low 106753) &&&
  (if r then low 106750 else low 106753 ^^^ 7)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma primebit (r : Bool) (i : ℕ) (hi : i ≤ 106752) :
    (primes r).testBit i = true ↔ 3 ≤ coord r i ∧ Nat.Prime (coord r i) := by
  have mask : (if r then low 106750 else low 106753 ^^^ 7).testBit i = true ↔
      3 ≤ coord r i := by
    cases r <;> simp [coord, show 7 = low 3 by decide, Nat.testBit_xor, lowbit, show i < 106753 by omega] <;> omega
  simp only [primes, Nat.testBit_and, Bool.and_eq_true, mask, Nat.testBit_xor, lowbit,
    show i < 106753 by omega, decide_true, Bool.xor_true, Bool.not_eq_true', ← Bool.not_eq_true, sievebit r 325 i hi]
  set x := coord r i
  have hx : x ≤ 106752 := by unfold x coord; split <;> omega
  constructor
  · rintro ⟨h,l⟩
    refine ⟨l, ?_⟩
    by_contra hn
    have sq := Nat.minFac_sq_le_self (by omega) hn
    have hp := Nat.minFac_prime (show x ≠ 1 by omega)
    have ub : x.minFac ≤ 326 := by nlinarith
    exact h ⟨_,hp.two_le,ub,lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun e => hn (e ▸ hp)),Nat.minFac_dvd x⟩
  · rintro ⟨h,p⟩
    refine ⟨?_,h⟩
    rintro ⟨d,l,_,g,f⟩
    have := p.eq_one_or_self_of_dvd d f
    omega
def scan (r : Bool) (x : ℕ) : ℕ → ℕ
| 0 => x
| k+1 => let a := scan r x k
         a ^^^ (if r then a >>> (2^k) else (a <<< (2^k)) &&& low 106753)
def prev (r : Bool) (x : ℕ) := if r then x >>> 1 else x <<< 1
def plane (r : Bool) (x : ℕ) := scan r (prev r x) 17 &&& low 106753
def u (r : Bool) := plane r (primes r)
def v (r : Bool) := plane r (primes r &&& u r)
def w (r : Bool) := plane r (primes r &&& u r &&& v r)
def val (r : Bool) (i : ℕ) := ((u r).testBit i).toNat + 2*((v r).testBit i).toNat + 4*((w r).testBit i).toNat
def step (r : Bool) (a b : ℕ) := (prev r (a ^^^ b)) &&& low 106753
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem cert (r : Bool) : u r = step r (u r) (primes r) ∧
    v r = step r (v r) (primes r &&& u r) ∧
    w r = step r (w r) (primes r &&& u r &&& v r) := by
  cases r <;> decide +kernel
def rank (x : ℕ) := ((Ico 3 x).filter Nat.Prime).card % 8
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma advance (a b c p : Bool) :
    (a ^^ p).toNat + 2*(b ^^ (p && a)).toNat + 4*(c ^^ (p && a && b)).toNat =
    (a.toNat + 2*b.toNat + 4*c.toNat + p.toNat) % 8 := by
  cases a <;> cases b <;> cases c <;> cases p <;> decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma nextbit (r : Bool) (x a b : ℕ) (h : x < 106752) :
    (step r a b).testBit (coord r (x+1)) =
    (a.testBit (coord r x) ^^ b.testBit (coord r x)) := by
  cases r
  · simp [step, prev, coord, lowbit, show x+1 < 106753 by omega]
  · simp [step, prev, coord, lowbit, show 106751-x < 106753 by omega,
      show 1+(106751-x) = 106752-x by omega]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma rankstep (x : ℕ) : rank (x+1) =
    (rank x + (decide (3 ≤ x ∧ Nat.Prime x)).toNat) % 8 := by
  by_cases h : 3 ≤ x
  · have he : Ico 3 (x+1) = insert x (Ico 3 x) := by ext; simp; omega
    unfold rank
    rw [he, filter_insert]
    by_cases hp : Nat.Prime x <;> simp [h,hp, Nat.mod_add_mod]
  · simp [rank, Ico_eq_empty_of_le (show x+1 ≤ 3 by omega), Ico_eq_empty_of_le (show x ≤ 3 by omega),h]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma vr (r : Bool) (x : ℕ) (h : x ≤ 106752) : val r (coord r x) = rank x := by
  induction x with
  | zero =>
    cases r <;> decide +kernel
  | succ x ih =>
    have hi : coord r x ≤ 106752 := by unfold coord; split <;> omega
    have hp : (primes r).testBit (coord r x) = decide (3 ≤ x ∧ Nat.Prime x) := by
      apply Bool.eq_iff_iff.mpr
      rw [primebit _ _ hi, decide_eq_true_eq, show coord r (coord r x) = x by cases r <;> simp [coord] <;> omega]
    obtain ⟨hu,hv,hw⟩ := cert r
    rw [rankstep, ← ih (by omega), ← hp]
    unfold val
    conv_lhs =>
      rw [hu, nextbit _ _ _ _ h]
    have bv := congrArg (fun n : ℕ => n.testBit (coord r (x+1))) hv
    have bw := congrArg (fun n : ℕ => n.testBit (coord r (x+1))) hw
    simp only [nextbit _ _ _ _ h, Nat.testBit_and] at bv bw
    rw [bv,bw,advance]
def bitMask (a : ℕ) (j m : ℕ) := if a.testBit j then m else m ^^^ low 106753
def color (r : Bool) (a : ℕ) :=
  primes r &&& bitMask a 0 (u r) &&& bitMask a 1 (v r) &&& bitMask a 2 (w r)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma decode (a : Fin 8) (x y z : Bool) :
    ((if a.val.testBit 0 then x else x ^^ true) = true ∧
    (if a.val.testBit 1 then y else y ^^ true) = true ∧
    (if a.val.testBit 2 then z else z ^^ true) = true) ↔
    x.toNat + 2*y.toNat + 4*z.toNat = a.val := by
  revert a x y z
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma colorbit (r : Bool) (a : Fin 8) (i : ℕ) (hi : i ≤ 106752) :
    (color r a.val).testBit i = true ↔ 3 ≤ coord r i ∧ Nat.Prime (coord r i) ∧ rank (coord r i) = a.val := by
  have bm (j m : ℕ) : (bitMask a.val j m).testBit i =
      if a.val.testBit j then m.testBit i else m.testBit i ^^ true := by
    unfold bitMask; split <;> simp [lowbit, show i < 106753 by omega]
  have hv := vr r (coord r i) (by unfold coord; split <;> omega)
  rw [show coord r (coord r i) = i by cases r <;> simp [coord] <;> omega] at hv
  simp only [color, Nat.testBit_and, Bool.and_eq_true, bm, primebit r i hi, and_assoc, decode, ← hv,val]
def pop : ℕ → ℕ → ℕ
| 0, x => if x = 0 then 0 else 1
| k+1, x => if x = 0 then 0 else pop k (x &&& low (2^k)) + pop k (x >>> (2^k))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma popspec (k x : ℕ) (hx : ∀ i ≥ 2^k, x.testBit i = false) :
    pop k x = ∑ i ∈ range (2^k), if x.testBit i then 1 else 0 := by
  induction k generalizing x with
  | zero =>
    have he : x = 0 ↔ x.testBit 0 = false := by
      constructor
      · rintro rfl; simp
      · intro e
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simpa using e
        | succ i => simpa using hx (i+1) (by simp)
    rw [pop, pow_zero, sum_range_one]
    by_cases h : x = 0
    · rw [if_pos h, he.mp h]; rfl
    · rw [if_neg h, if_pos (Bool.eq_true_of_not_eq_false (mt he.mpr h))]
  | succ k ih =>
    rw [pop]
    split
    · subst x; simp
    · rw [ih _ (by intro i h; simp [lowbit, Nat.not_lt.mpr h]),
          ih _ (by intro i h; rw [Nat.testBit_shiftRight]; apply hx; rw [pow_succ]; omega),
          pow_succ, Nat.mul_two, sum_range_add]
      congr 1
      · apply sum_congr rfl; intro i hi; simp [lowbit,mem_range.mp hi]
      · simp [Nat.testBit_shiftRight]
def joint (i a b : ℕ) := low 53373 &&& color false a &&& (color true b >>> (6-2*i))
def cnt (i a b : ℕ) := pop 16 (joint i a b)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma counts (i : Fin 4) (a b : Fin 8) :
    ((((Ico 3 53373).filter Nat.Prime).filter (fun p => Nat.Prime (106746+2*i.val-p) ∧
          rank p = a.val ∧ rank (106746+2*i.val-p) = b.val)).card) = cnt i.val a.val b.val := by
  unfold cnt
  rw [popspec _ _ (by intro j h; simp [joint,lowbit,show ¬j < 53373 by norm_num at h; omega]), ← card_filter]
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_Ico, mem_range, joint,Nat.testBit_and, Bool.and_eq_true,
    lowbit, decide_eq_true_eq, Nat.testBit_shiftRight]
  by_cases h : p < 53373
  · rw [colorbit _ a _ (by omega), colorbit _ b _ (by omega)]
    simp only [coord, Bool.false_eq_true, ↓reduceIte,
      show 106752-(6-2*i.val+p) = 106746+2*i.val-p by omega,
      show 3 ≤ 106746+2*i.val-p by omega, show p < 2^16 by norm_num; omega, h]
    tauto
  · simp [h]
def table (i a b : ℕ) := ((0x1210151814181a0e151015121f0d0f171414191d11151114121817100e0c0d1d16130f18151811180f13190f18100d170e11101d1113151813151311151714141010120e05150e0f0b1311190f1b1410160e0c0e16080f0d14110f140c08100f0b11120b0e0e1a0d120c0c0c14101509170d150f15130b0f0d0b0f0e11130e1a090a0a080c0d080c0d0804040a070606060c0c0b0b04070d0803060d0a0b080c0a080f0d0d0909120c0a08080b0c0d0b0a0717090b07040a0d08080a070a0b091511100c201a1d18131e14130f14131517160e10151111111217170d131713100f15130f1d1115180e110f1b0e1318151819180f15101312160e170f1b111317 : ℕ) >>> (8*(64*i+8*a+b))) % 256
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem verified : ∀ (i : Fin 4) (a b : Fin 8), cnt i.val a.val b.val = table i.val a.val b.val := by
  decide +kernel
open Equiv Equiv.Perm
noncomputable def alt {n : ℕ} (f : Fin n → ℕ) (g : (Fin n → ℕ) → ℤ) :=
  ∑ s : Perm (Fin n), (s.sign : ℤ) * g (fun i => f (s i))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma peel {n : ℕ} (f : Fin (n+2) → ℕ) (g : (Fin (n+2) → ℕ) → ℤ) :
    alt f g = ∑ i : Fin (n+2), (-1 : ℤ)^i.val *
      alt (fun j => f (i.succAbove j)) (fun v => g (Fin.cons (f i) v)) := by
  unfold alt
  rw [← Equiv.sum_comp (Equiv.Perm.decomposeFin').symm, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  rw [decomposeFin'_symm, sign_decomposeFin'Symm, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]
  have he : (fun j => f (decomposeFin'Symm i s j)) =
      (Fin.cons (f i) (fun j => f (i.succAbove (s j))) : Fin (n+2) → ℕ) := by
    funext j
    cases j using Fin.cases <;> simp
  rw [he]
  rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma out {n : ℕ} (f : Fin n → ℕ) (c : ℤ) (g : (Fin n → ℕ) → ℤ) :
    alt f (fun v => c * g v) = c * alt f g := by
  unfold alt
  rw [mul_sum]
  apply sum_congr rfl
  intros; ring
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma oneAlt (f : Fin 1 → ℕ) (g : (Fin 1 → ℕ) → ℤ) : alt f g = g f := by
  unfold alt
  rw [Fintype.sum_unique, show (default : Perm (Fin 1)) = 1 from Subsingleton.elim ..]
  simp
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma sgn {n : ℕ} (s : Perm (Fin n)) :
    (-1 : ℤ)^((univ : Finset (Fin n × Fin n)).filter (fun z => z.1 < z.2 ∧ s z.2 < s z.1)).card =
    (s.sign : ℤ) := by
  rw [← prod_const, prod_filter, ← univ_product_univ, prod_product, sign_eq_prod_prod_Ioi,
      Units.coe_prod]
  apply prod_congr rfl
  intro i _
  rw [Units.coe_prod, show Ioi i = univ.filter (fun j => i < j) by ext; simp, prod_filter]
  apply prod_congr rfl
  intro j _
  by_cases h : i < j
  · rcases lt_or_gt_of_ne (s.injective.ne h.ne) with l|l <;> simp [h,l,l.not_gt]
  · simp [h]
def calc1 (p : ℕ) (x0 : ℕ) : ℤ :=
  (table 3 p x0 : ℤ)
def g1 (p : ℕ) (v : Fin 1 → ℕ) : ℤ := (table 3 p (v 0) : ℤ)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a1 (p : ℕ) (f : Fin 1 → ℕ) : alt f (g1 p) = calc1 p (f 0) := by
  rw [oneAlt]; rfl
def calc2 (x0 x1 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * (calc1 x0 x1) + (
  (-1 : ℤ)^1 * (calc1 x1 x0) + 0)
def g2 (v : Fin 2 → ℕ) : ℤ := (table 3 (v 0) (v 1) : ℤ)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a2 (f : Fin 2 → ℕ) : alt f (g2 ) = calc2 (f 0) (f 1) := by
  rw [peel]
  have e (i : Fin 2) : (fun v : Fin 1 → ℕ => g2 (Fin.cons (f i) v)) =
      g1 (f i) := by rfl
  simp only [e, a1, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc3 (p : ℕ) (x0 x1 x2 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * ((table 2 p x0 : ℤ) * calc2 x1 x2) + (
  (-1 : ℤ)^1 * ((table 2 p x1 : ℤ) * calc2 x0 x2) + (
  (-1 : ℤ)^2 * ((table 2 p x2 : ℤ) * calc2 x0 x1) + 0))
def g3 (p : ℕ) (v : Fin 3 → ℕ) : ℤ := (table 2 p (v 0) : ℤ) * ((table 3 (v 1) (v 2) : ℤ))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a3 (p : ℕ) (f : Fin 3 → ℕ) : alt f (g3 p) = calc3 p (f 0) (f 1) (f 2) := by
  rw [peel]
  have e (i : Fin 3) : (fun v : Fin 2 → ℕ => g3 p (Fin.cons (f i) v)) =
      (fun v => (table 2 p (f i) : ℤ) * g2 v) := by rfl
  simp only [e, out, a2, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc4 (x0 x1 x2 x3 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * (calc3 x0 x1 x2 x3) + (
  (-1 : ℤ)^1 * (calc3 x1 x0 x2 x3) + (
  (-1 : ℤ)^2 * (calc3 x2 x0 x1 x3) + (
  (-1 : ℤ)^3 * (calc3 x3 x0 x1 x2) + 0)))
def g4 (v : Fin 4 → ℕ) : ℤ := (table 2 (v 0) (v 1) : ℤ) * ((table 3 (v 2) (v 3) : ℤ))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a4 (f : Fin 4 → ℕ) : alt f (g4 ) = calc4 (f 0) (f 1) (f 2) (f 3) := by
  rw [peel]
  have e (i : Fin 4) : (fun v : Fin 3 → ℕ => g4 (Fin.cons (f i) v)) =
      g3 (f i) := by rfl
  simp only [e, a3, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc5 (p : ℕ) (x0 x1 x2 x3 x4 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * ((table 1 p x0 : ℤ) * calc4 x1 x2 x3 x4) + (
  (-1 : ℤ)^1 * ((table 1 p x1 : ℤ) * calc4 x0 x2 x3 x4) + (
  (-1 : ℤ)^2 * ((table 1 p x2 : ℤ) * calc4 x0 x1 x3 x4) + (
  (-1 : ℤ)^3 * ((table 1 p x3 : ℤ) * calc4 x0 x1 x2 x4) + (
  (-1 : ℤ)^4 * ((table 1 p x4 : ℤ) * calc4 x0 x1 x2 x3) + 0))))
def g5 (p : ℕ) (v : Fin 5 → ℕ) : ℤ := (table 1 p (v 0) : ℤ) * ((table 2 (v 1) (v 2) : ℤ) * ((table 3 (v 3) (v 4) : ℤ)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a5 (p : ℕ) (f : Fin 5 → ℕ) : alt f (g5 p) = calc5 p (f 0) (f 1) (f 2) (f 3) (f 4) := by
  rw [peel]
  have e (i : Fin 5) : (fun v : Fin 4 → ℕ => g5 p (Fin.cons (f i) v)) =
      (fun v => (table 1 p (f i) : ℤ) * g4 v) := by rfl
  simp only [e, out, a4, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc6 (x0 x1 x2 x3 x4 x5 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * (calc5 x0 x1 x2 x3 x4 x5) + (
  (-1 : ℤ)^1 * (calc5 x1 x0 x2 x3 x4 x5) + (
  (-1 : ℤ)^2 * (calc5 x2 x0 x1 x3 x4 x5) + (
  (-1 : ℤ)^3 * (calc5 x3 x0 x1 x2 x4 x5) + (
  (-1 : ℤ)^4 * (calc5 x4 x0 x1 x2 x3 x5) + (
  (-1 : ℤ)^5 * (calc5 x5 x0 x1 x2 x3 x4) + 0)))))
def g6 (v : Fin 6 → ℕ) : ℤ := (table 1 (v 0) (v 1) : ℤ) * ((table 2 (v 2) (v 3) : ℤ) * ((table 3 (v 4) (v 5) : ℤ)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a6 (f : Fin 6 → ℕ) : alt f (g6 ) = calc6 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) := by
  rw [peel]
  have e (i : Fin 6) : (fun v : Fin 5 → ℕ => g6 (Fin.cons (f i) v)) =
      g5 (f i) := by rfl
  simp only [e, a5, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc7 (p : ℕ) (x0 x1 x2 x3 x4 x5 x6 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * ((table 0 p x0 : ℤ) * calc6 x1 x2 x3 x4 x5 x6) + (
  (-1 : ℤ)^1 * ((table 0 p x1 : ℤ) * calc6 x0 x2 x3 x4 x5 x6) + (
  (-1 : ℤ)^2 * ((table 0 p x2 : ℤ) * calc6 x0 x1 x3 x4 x5 x6) + (
  (-1 : ℤ)^3 * ((table 0 p x3 : ℤ) * calc6 x0 x1 x2 x4 x5 x6) + (
  (-1 : ℤ)^4 * ((table 0 p x4 : ℤ) * calc6 x0 x1 x2 x3 x5 x6) + (
  (-1 : ℤ)^5 * ((table 0 p x5 : ℤ) * calc6 x0 x1 x2 x3 x4 x6) + (
  (-1 : ℤ)^6 * ((table 0 p x6 : ℤ) * calc6 x0 x1 x2 x3 x4 x5) + 0))))))
def g7 (p : ℕ) (v : Fin 7 → ℕ) : ℤ := (table 0 p (v 0) : ℤ) * ((table 1 (v 1) (v 2) : ℤ) * ((table 2 (v 3) (v 4) : ℤ) * ((table 3 (v 5) (v 6) : ℤ))))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a7 (p : ℕ) (f : Fin 7 → ℕ) : alt f (g7 p) = calc7 p (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
  rw [peel]
  have e (i : Fin 7) : (fun v : Fin 6 → ℕ => g7 p (Fin.cons (f i) v)) =
      (fun v => (table 0 p (f i) : ℤ) * g6 v) := by rfl
  simp only [e, out, a6, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
def calc8 (x0 x1 x2 x3 x4 x5 x6 x7 : ℕ) : ℤ :=
  (-1 : ℤ)^0 * (calc7 x0 x1 x2 x3 x4 x5 x6 x7) + (
  (-1 : ℤ)^1 * (calc7 x1 x0 x2 x3 x4 x5 x6 x7) + (
  (-1 : ℤ)^2 * (calc7 x2 x0 x1 x3 x4 x5 x6 x7) + (
  (-1 : ℤ)^3 * (calc7 x3 x0 x1 x2 x4 x5 x6 x7) + (
  (-1 : ℤ)^4 * (calc7 x4 x0 x1 x2 x3 x5 x6 x7) + (
  (-1 : ℤ)^5 * (calc7 x5 x0 x1 x2 x3 x4 x6 x7) + (
  (-1 : ℤ)^6 * (calc7 x6 x0 x1 x2 x3 x4 x5 x7) + (
  (-1 : ℤ)^7 * (calc7 x7 x0 x1 x2 x3 x4 x5 x6) + 0)))))))
def g8 (v : Fin 8 → ℕ) : ℤ := (table 0 (v 0) (v 1) : ℤ) * ((table 1 (v 2) (v 3) : ℤ) * ((table 2 (v 4) (v 5) : ℤ) * ((table 3 (v 6) (v 7) : ℤ))))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma a8 (f : Fin 8 → ℕ) : alt f (g8 ) = calc8 (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) := by
  rw [peel]
  have e (i : Fin 8) : (fun v : Fin 7 → ℕ => g8 (Fin.cons (f i) v)) =
      g7 (f i) := by rfl
  simp only [e, a7, Fin.sum_univ_succ, Fin.sum_univ_zero]
  rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma result : calc8 0 1 2 3 4 5 6 7 = 0 := by decide +kernel
end E8
open E8
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
theorem Conjectures.Cuts.Refute9cd1dffa00bac3967b2507f4 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 (n/2)).filter Nat.Prime
      let rank := fun p : ℕ => ((Finset.Ico 3 p).filter Nat.Prime).card % 8
      let W := fun (i : Fin 4) (a b : Fin 8) =>
        ((P.filter (fun p => Nat.Prime (n+2*i.val-p) ∧
          rank p = a.val ∧ rank (n+2*i.val-p) = b.val)).card : ℤ)
      let inv := fun σ : Equiv.Perm (Fin 8) =>
        ((Finset.univ : Finset (Fin 8 × Fin 8)).filter (fun z => z.1 < z.2 ∧ σ z.2 < σ z.1)).card
      (∑ σ : Equiv.Perm (Fin 8), (-1:ℤ)^(inv σ) *
        (∏ i : Fin 4, W i (σ (2*(Fin.ofNat 8 i.val))) (σ (2*(Fin.ofNat 8 i.val)+1)))) ≠ 0) := by
  intro H
  apply H 106746 (by decide) ⟨53373, rfl⟩
  change (∑ s : Equiv.Perm (Fin 8), (-1 : ℤ)^((Finset.univ : Finset (Fin 8 × Fin 8)).filter
    (fun z => z.1 < z.2 ∧ s z.2 < s z.1)).card *
    (∏ i : Fin 4, (((((Finset.Ico 3 53373).filter Nat.Prime).filter
      (fun p => Nat.Prime (106746+2*i.val-p) ∧
        E8.rank p = (s (2*(Fin.ofNat 8 i.val))).val ∧
        E8.rank (106746+2*i.val-p) = (s (2*(Fin.ofNat 8 i.val)+1)).val)).card) : ℤ))) = 0
  trans alt (fun x : Fin 8 => x.val) g8
  · unfold alt
    apply Finset.sum_congr rfl
    intro s _
    rw [sgn]
    simp only [counts, verified, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    rfl
  · rw [a8]
    exact result
