import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped Classical

namespace TaggedTriangle
noncomputable section

variable {d m n r : ℕ}
abbrev Bits (d : ℕ) := Fin d → Bool
def value (x : Bits d) : ℕ := ∑ i, if x i then 2^i.val else 0

def sign (x : Bits d) : ℝ := (-1:ℝ)^(∑ i, (x i).toNat)

lemma value_cons (b : Bool) (h : Bits n) :
    value (Fin.cons b h : Bits (n+1)) = b.toNat + 2 * value h := by
  rw [value,Fin.sum_univ_succ,value,mul_sum]
  simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,Fin.val_succ,
    pow_succ',mul_ite,mul_zero]
  cases b <;> simp

lemma sign_cons (b : Bool) (h : Bits n) :
    sign (Fin.cons b h : Bits (n+1)) = (-1:ℝ)^b.toNat * sign h := by
  simp only [sign,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,pow_add]

lemma sign_sq (x : Bits d) : sign x * sign x = 1 := by
  rw [sign,← mul_pow]
  simp

lemma sign_abs (x : Bits d) : |sign x| = 1 := by simp [sign,abs_pow]


def ones (x : Bits d) := ∑ i, (x i).toNat
abbrev Hi := Bits 3
abbrev Word (n m : ℕ) := Bits (n+(m+3))

lemma value_lt (x : Bits n) : value x < 2^n := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [← Fin.cons_self_tail x,value_cons,pow_succ]
    have h := ih (Fin.tail x)
    cases x 0 <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

lemma value_append (x : Bits n) (y : Bits m) :
    value (Fin.append x y) = value x + 2^n * value y := by
  rw [value,Fin.sum_univ_add,value,value,mul_sum]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,pow_add,
    mul_ite,mul_zero]

lemma ones_append (x : Bits n) (y : Bits m) :
    ones (Fin.append x y) = ones x + ones y := by
  rw [ones,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ones]

lemma sum_succ (f : Bits (n+1) → ℝ) :
    (∑ x, f x) = ∑ y : Bits n, (f (Fin.cons true y) + f (Fin.cons false y)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type,sum_comm]
  simp only [Fintype.sum_bool,Fin.consEquiv_apply]

lemma sign_zero (n : ℕ) : (∑ x : Bits (n+1), sign x) = 0 := by
  rw [sum_succ]
  simp [sign_cons]

def tri (n : ℕ) (c : ℕ) : ℝ :=
  ∑ x : Bits n, ∑ y : Bits n,
    if value x + value y + c < 2^n then sign x * sign y else 0

lemma recurrence (n : ℕ) :
    tri (n+1) 0 = tri n 1 - tri n 0 ∧ tri (n+1) 1 = tri n 0 - tri n 1 := by
  constructor <;> unfold tri <;> rw [sum_succ,← sum_sub_distrib] <;>
    refine sum_congr rfl fun x _ => ?_ <;>
    rw [sum_succ,sum_succ,← sum_add_distrib,← sum_sub_distrib] <;>
    refine sum_congr rfl fun y _ => ?_ <;>
    simp only [value_cons,sign_cons,Bool.toNat_true,Bool.toNat_false,pow_zero,pow_succ] <;>
    split_ifs <;> first | omega | ring

lemma tri_formula (r : ℕ) :
    tri (r+1) 0 = (-1:ℝ)^(r+1)*2^r ∧ tri (r+1) 1 = -tri (r+1) 0 := by
  induction r with
  | zero =>
    have h0 : tri 0 0 = 1 := by simp [tri,value,sign]
    have h1 : tri 0 1 = 0 := by simp [tri,value]
    rw [(recurrence 0).1,(recurrence 0).2,h0,h1]
    norm_num
  | succ r ih =>
    rw [(recurrence (r+1)).1,(recurrence (r+1)).2,ih.2,ih.1,pow_succ _ (r+1),pow_succ (2:ℝ)]
    constructor <;> ring

def p0 : Hi := fun _ => false
def p1 : Hi := fun i => decide (i.val = 0)
def p3 : Hi := fun i => decide (i.val < 2)
def p4 : Hi := fun i => decide (i.val = 2)
def p6 : Hi := fun i => decide (0 < i.val)
def p7 : Hi := fun _ => true

def mask (a b : Hi) : ℝ :=
  (if a = p3 ∧ b = p4 then 1 else 0) -
    (if a = p0 ∧ b = p1 then 1/2 else 0) -
    (if a = p6 ∧ b = p7 then 1/2 else 0)

lemma mask_bound (a b : Hi) : |mask a b| ≤ 1 := by
  unfold mask
  split_ifs <;> norm_num

lemma mask_sum (f : Hi → Hi → ℝ) :
    ∑ a, ∑ b, mask a b * f a b =
      f p3 p4 - 1/2*f p0 p1 - 1/2*f p6 p7 := by
  simp only [mask,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  simp [ite_and]

def enc (a : Bits n) (x : Bits m) (u : Hi) : Word n m :=
  Fin.append a (Fin.append x u)

def dec (n m : ℕ) (z : Word n m) : Bits n × Bits m × Hi :=
  let p := (Fin.appendEquiv n (m+3)).symm z
  (p.1,(Fin.appendEquiv m 3).symm p.2)

@[simp] lemma dec_enc (a : Bits n) (x : Bits m) (u : Hi) :
    dec n m (enc a x u) = (a,x,u) := by simp [dec,enc]

lemma sum_blocks (f : Word n m → ℝ) :
    (∑ z, f z) = ∑ a : Bits n, ∑ x : Bits m, ∑ u : Hi, f (enc a x u) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv n (m+3)) f,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Fin.appendEquiv m 3)
    (fun z => f (Fin.appendEquiv n (m+3) (a,z))),Fintype.sum_prod_type]
  rfl

def carry (a b : Bits n) := if value a + value b < 2^n then (0:ℕ) else 1
def phase (a b : Bits n) : ℝ := if value a + value b < 2^n then 1 else -1

def wave (n m : ℕ) (z w : Word n m) :=
  let a := dec n m z
  let b := dec n m w
  phase a.1 b.1 * (sign a.2.1 * sign b.2.1) * mask a.2.2 b.2.2

lemma wave_bound (z w : Word n m) : |wave n m z w| ≤ 1 := by
  have hb (a b : Bits n) : |phase a b| = 1 := by unfold phase; split <;> simp
  simp only [wave,abs_mul,sign_abs,hb,one_mul]
  exact mask_bound _ _

lemma val_enc (a : Bits n) (x : Bits m) (u : Hi) :
    value (enc a x u) = value a + 2^n * (value x + 2^m * value u) := by
  rw [enc,value_append,value_append]

lemma wt_enc (a : Bits n) (x : Bits m) (u : Hi) :
    ones (enc a x u) = ones a + (ones x + ones u) := by
  rw [enc,ones_append,ones_append]

lemma code_values : value p0 = 0 ∧ value p1 = 1 ∧ value p3 = 3 ∧ value p4 = 4 ∧
    value p6 = 6 ∧ value p7 = 7 ∧ ones p0 = 0 ∧ ones p1 = 1 ∧ ones p3 = 2 ∧
      ones p4 = 1 ∧ ones p6 = 2 ∧ ones p7 = 3 := by decide

def stencil (a b : Bits n) (x y : Bits m) (F : Word n m → Word n m → ℝ) : ℝ :=
  F (enc a x p3) (enc b y p4) - 1/2 * F (enc a x p0) (enc b y p1) -
    1/2 * F (enc a x p6) (enc b y p7)

lemma wave_sum (n m : ℕ) (F : Word n m → Word n m → ℝ) :
    (∑ z, ∑ w, wave n m z w * F z w) =
    ∑ a : Bits n, ∑ b : Bits n, phase a b *
      ∑ x : Bits m, ∑ y : Bits m, sign x * sign y * stencil a b x y F := by
  rw [sum_blocks (n := n) (m := m)]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [sum_blocks (n := n) (m := m)]
  simp_rw [sum_comm (s := (univ : Finset Hi)) (t := (univ : Finset (Bits n)))]
  rw [sum_comm (s := (univ : Finset (Bits m))) (t := (univ : Finset (Bits n)))]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm (s := (univ : Finset Hi)) (t := (univ : Finset (Bits m))),mul_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [wave,dec_enc,mul_assoc,← mul_sum]
  have h := mask_sum (fun u v => F (enc a x u) (enc b y v))
  rw [h]
  unfold stencil
  ring

def obs (k : ℤ) (i j e : ℕ) (z w : Bits d) : ℝ :=
  if (value z:ℤ) - value w = k ∧ ones z % 2 = i ∧ ones w % 2 = j then
    ((value z:ℝ) + value w)^e else 0

lemma moments (n m : ℕ) (k : ℤ) (i j e : ℕ) (he : e ≤ 1) :
    (∑ z, ∑ w, wave n m z w * obs k i j e z w) = 0 := by
  rw [wave_sum]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  refine mul_eq_zero_of_right _ (sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_)
  apply mul_eq_zero_of_right
  obtain ⟨h0,h1,h3,h4,h6,h7,q0,q1,q3,q4,q6,q7⟩ := code_values
  have hdiff (s t : Hi) (hst : value t = value s + 1) :
      (value (enc a x s):ℤ) - value (enc b y t) =
      (value a:ℤ) - value b + 2^n * ((value x:ℤ) - value y - 2^m) := by
    rw [val_enc,val_enc,hst]
    push_cast
    ring
  simp only [stencil,obs,hdiff p0 p1 (by omega),hdiff p3 p4 (by omega),
    hdiff p6 p7 (by omega),wt_enc,q0,q1,q3,q4,q6,q7]
  have hA : (ones a + (ones x + 2)) % 2 = (ones a + (ones x + 0)) % 2 := by omega
  have hB : (ones b + (ones y + 3)) % 2 = (ones b + (ones y + 1)) % 2 := by omega
  rw [hA,hB]
  split
  · simp only [val_enc,h0,h1,h3,h4,h6,h7]
    push_cast
    rcases show e = 0 ∨ e = 1 by omega with rfl|rfl <;> ring
  · ring

lemma crossing (a b : Bits n) (x y : Bits m) (u v : Hi) :
    value (enc a x u) + value (enc b y v) < 2^(n+(m+3)) ↔
    value x + value y + carry a b + 2^m * (value u + value v) < 8*2^m := by
  have hp : 0 < 2^n := by positivity
  have hc : (value a + value b) / 2^n = carry a b := by
    unfold carry
    split
    · exact Nat.div_eq_of_lt (by assumption)
    · have hl : 1 ≤ (value a + value b) / 2^n := (Nat.le_div_iff_mul_le hp).mpr (by omega)
      have ht : (value a + value b) / 2^n < 2 :=
        (Nat.div_lt_iff_lt_mul hp).mpr (by have := value_lt a; have := value_lt b; omega)
      omega
  have h : value (enc a x u) + value (enc b y v) =
      value a + value b + 2^n * (value x + value y + 2^m * (value u + value v)) := by
    rw [val_enc,val_enc]
    ring
  rw [h,show 2^(n+(m+3)) = 8*2^m*2^n by ring,← Nat.div_lt_iff_lt_mul hp,
    Nat.add_mul_div_left _ _ hp,hc]
  omega

def inside (z w : Bits d) : ℝ := if value z + value w < 2^d then 1 else 0

lemma test_triangle (a b : Bits n) (x y : Bits m) :
    stencil a b x y inside =
      (if value x + value y + carry a b < 2^m then 1 else 0) - 1/2 := by
  obtain ⟨h0,h1,h3,h4,h6,h7,_⟩ := code_values
  have hx := value_lt x
  have hy := value_lt y
  have hc : carry a b ≤ 1 := by unfold carry; split <;> omega
  simp only [stencil,inside,crossing,h0,h1,h3,h4,h6,h7]
  split_ifs <;> first | omega | norm_num

lemma triangle_sum (n r : ℕ) :
    (∑ z, ∑ w, wave n (r+1) z w * inside z w) =
      ((2:ℝ)^n)^2 * ((-1:ℝ)^(r+1)*2^r) := by
  rw [wave_sum]
  have h (a b : Bits n) :
      phase a b * ∑ x : Bits (r+1), ∑ y : Bits (r+1),
        sign x * sign y * stencil a b x y inside = (-1:ℝ)^(r+1) * 2^r := by
    have ht : (∑ x : Bits (r+1), ∑ y : Bits (r+1),
        sign x * sign y * stencil a b x y inside) = tri (r+1) (carry a b) := by
      unfold tri
      refine sum_congr rfl fun x _ => ?_
      simp only [test_triangle,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,← sum_mul,
        ← mul_sum,sign_zero,zero_mul,sub_zero]
    rw [ht]
    unfold phase carry
    split
    · rw [(tri_formula r).1,one_mul]
    · rw [(tri_formula r).2,(tri_formula r).1,neg_one_mul,neg_neg]
  simp only [h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  ring

abbrev agrees (A : Finset (Fin d)) (u x : Bits d) := ∀ i ∈ A, x i = u i

def flipAt (i : Fin d) (x : Bits d) : Bits d := Function.update x i (!(x i))

lemma sign_flip (i : Fin d) (x : Bits d) : sign (flipAt i x) = -sign x := by
  have h : (∑ j ∈ univ.erase i, (flipAt i x j).toNat) =
      ∑ j ∈ univ.erase i, (x j).toNat := by
    refine sum_congr rfl fun j hj => ?_
    rw [flipAt,Function.update_of_ne (mem_erase.mp hj).1]
  unfold sign
  rw [← add_sum_erase _ _ (mem_univ i),h,← add_sum_erase univ
    (fun j => (x j).toNat) (mem_univ i),pow_add,pow_add,flipAt,Function.update_self]
  cases x i <;> simp


def idx (n : ℕ) (j : Fin m) : Fin (n+(m+3)) := Fin.natAdd n (j.castAdd 3)

lemma idx_inj (n m : ℕ) : Function.Injective (idx n (m := m)) := by
  intro j k he
  have h := congrArg Fin.val he
  simp only [idx,Fin.val_natAdd,Fin.val_castAdd] at h
  omega

lemma decode_flip (n m : ℕ) (j : Fin m) (z : Word n m) :
    dec n m (flipAt (idx n j) z) =
      ((dec n m z).1, flipAt j (dec n m z).2.1, (dec n m z).2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext i
    change flipAt (idx n j) z (i.castAdd (m+3)) = z _
    apply Function.update_of_ne
    intro eq
    have h := congrArg Fin.val eq
    simp only [idx,Fin.val_natAdd,Fin.val_castAdd] at h
    omega
  · funext k
    change flipAt (idx n j) z (idx n k) = flipAt j (dec n m z).2.1 k
    by_cases h : k = j
    · subst k
      rw [flipAt,flipAt,Function.update_self,Function.update_self]
      rfl
    · rw [flipAt,flipAt,Function.update_of_ne ((idx_inj n m).ne h),Function.update_of_ne h]
      rfl
  · funext i
    change flipAt (idx n j) z (Fin.natAdd n (Fin.natAdd m i)) = z _
    apply Function.update_of_ne
    intro eq
    have h := congrArg Fin.val eq
    simp only [idx,Fin.val_natAdd,Fin.val_castAdd] at h
    omega

lemma flip_wave (n m : ℕ) (j : Fin m) (z w : Word n m) :
    wave n m (flipAt (idx n j) z) w = -wave n m z w ∧
    wave n m z (flipAt (idx n j) w) = -wave n m z w := by
  simp only [wave,decode_flip,sign_flip,neg_mul,mul_neg]
  exact ⟨trivial,trivial⟩

lemma cancel (n m : ℕ) (A : Finset (Fin (n+(m+3)))) (u : Word n m) (ha : A.card < m)
    (f : Word n m → ℝ) (hf : ∀ j : Fin m, ∀ z, f (flipAt (idx n j) z) = -f z) :
    (∑ z, if agrees A u z then f z else 0) = 0 := by
  have hc : A.card < (univ.image (idx n (m := m))).card := by
    rw [card_image_of_injective _ (idx_inj n m),card_univ,Fintype.card_fin]
    exact ha
  obtain ⟨i,hi,hout⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  have he (z : Word n m) : agrees A u (flipAt (idx n j) z) ↔ agrees A u z := by
    unfold agrees
    refine forall_congr' fun k => forall_congr' fun hk => ?_
    have hki : k ≠ idx n j := fun h => hout (h ▸ hk)
    rw [flipAt,Function.update_of_ne hki]
  have inv : Function.Involutive (flipAt (idx n j)) := by
    intro z
    simp [flipAt,Function.update_idem]
  let g := fun z => if agrees A u z then f z else 0
  have hg (z) : g (flipAt (idx n j) z) = -g z := by
    simp only [g,he,hf]
    split <;> simp
  have hh : (∑ z, g (flipAt (idx n j) z)) = ∑ z, g z := Equiv.sum_comp inv.toPerm g
  simp only [hg,sum_neg_distrib] at hh
  change ∑ z, g z = 0
  linarith

lemma marginal (n m : ℕ) (hm : 0 < m) (x : Word n m) :
    (∑ y, wave n m x y) = 0 ∧ (∑ y, wave n m y x) = 0 := by
  constructor
  · simpa [agrees] using cancel n m ∅ x (by simpa using hm)
      (wave n m x) (fun j z => (flip_wave n m j x z).2)
  · simpa [agrees] using cancel n m ∅ x (by simpa using hm)
      (fun y => wave n m y x) (fun j z => (flip_wave n m j z x).1)

lemma rect (n m : ℕ) (A B : Finset (Fin (n+(m+3)))) (u v : Word n m)
    (hab : A.card < m ∨ B.card < m) :
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then wave n m x y else 0) = 0 := by
  rcases hab with ha|hb
  · rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    by_cases h : agrees B v y
    · convert cancel n m A u ha (fun x => wave n m x y) (fun j x => (flip_wave n m j x y).1) using 1
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> grind
    · exact sum_eq_zero fun x _ => ite_eq_right fun he => h he.2
  · refine sum_eq_zero fun x _ => ?_
    by_cases h : agrees A u x
    · convert cancel n m B v hb (wave n m x) (fun j y => (flip_wave n m j x y).2) using 1
      refine sum_congr rfl fun y _ => ?_
      split_ifs <;> grind
    · exact sum_eq_zero fun y _ => ite_eq_right fun he => h he.1

lemma mass (A : Finset (Fin d)) (u : Bits d) :
    (∑ x, if agrees A u x then (1:ℝ) else 0) = (2:ℝ)^d / 2^A.card := by
  let w := fun (i : Fin d) (b : Bool) => if i ∈ A then (if b = u i then (1:ℝ) else 0) else 1
  have hw (i : Fin d) : (∑ b, w i b) = 2 * (if i ∈ A then (2:ℝ)⁻¹ else 1) := by
    by_cases hi : i ∈ A <;> norm_num [w,hi,Fintype.sum_bool]
  have hp (x : Bits d) : (∏ i, w i (x i)) = if agrees A u x then (1:ℝ) else 0 := by
    unfold w agrees
    rw [Fintype.prod_ite_mem,Finset.prod_boole]
    congr 1
  simp_rw [← hp]
  rw [← Fintype.prod_sum]
  simp_rw [hw]
  rw [prod_mul_distrib,Fintype.prod_ite_mem,prod_const,prod_const,card_univ,Fintype.card_fin,
    inv_pow,div_eq_mul_inv]

def law (n m : ℕ) (t : ℝ) (x y : Word n m) :=
  (1 + t * wave n m x y) / ((2:ℝ)^(n+(m+3)))^2

lemma rect_one (A B : Finset (Fin d)) (u v : Bits d) :
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then (1:ℝ) else 0) =
    ((2:ℝ)^d / 2^A.card) * ((2:ℝ)^d / 2^B.card) := by
  rw [← mass A u,← mass B v,sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> first | norm_num1; done | grind

def good (r : ℕ) (P : Bits d → Bits d → ℝ) :=
  (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
  (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
  ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Bits d,
    (∑ x, ∑ y, if agrees A u x ∧ agrees B v y then P x y else 0) =
      1/(2:ℝ)^(A.card+B.card)

lemma law_good (n r : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    good r (law n (r+1) t) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    have hb : |t * wave n (r+1) x y| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul ht (wave_bound (m:=r+1) (n:=n) x y) (abs_nonneg _) zero_le_one).trans (by norm_num)
    obtain ⟨hl,hu⟩ := abs_le.mp hb
    exact ⟨div_nonneg (by linarith) (by positivity),div_le_div_of_nonneg_right
      (by linarith) (by positivity)⟩
  · intro x
    obtain ⟨ha,hb⟩ := marginal n (r+1) (by omega) x
    simp only [law,← sum_div,sum_add_distrib,← mul_sum,ha,hb,mul_zero,add_zero]
    simp
    field_simp
  · intro A B hab u v
    have he (x y : Bits (n+(r+1+3))) :
        (if agrees A u x ∧ agrees B v y then law n (r+1) t x y else 0) =
        ((if agrees A u x ∧ agrees B v y then 1 else 0) +
        t * (if agrees A u x ∧ agrees B v y then wave n (r+1) x y else 0)) / ((2:ℝ)^(n+(r+1+3)))^2 := by
      split <;> simp [law]
    simp only [he,← sum_div,sum_add_distrib,← mul_sum,rect_one,rect n (r+1) A B u v (by omega),
      mul_zero,add_zero,pow_add]
    field_simp

lemma compare_laws (n m : ℕ) (F : Bits (n+(m+3)) → Bits (n+(m+3)) → ℝ) :
    (∑ x, ∑ y, law n m 1 x y * F x y) - (∑ x, ∑ y, law n m 0 x y * F x y) =
      (∑ x, ∑ y, wave n m x y * F x y) / ((2:ℝ)^(n+(m+3)))^2 := by
  simp only [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold law
  ring

lemma contrast (n r : ℕ) :
    |(∑ x, ∑ y, law n (r+1) 1 x y * inside x y) -
      (∑ x, ∑ y, law n (r+1) 0 x y * inside x y)| = 1 / (256*(2:ℝ)^r) := by
  rw [compare_laws,triangle_sum,abs_div,abs_mul,abs_mul]
  simp only [abs_pow,abs_neg,abs_one,abs_of_pos (by norm_num : (0:ℝ) < 2),one_pow,one_mul]
  simp only [pow_add]
  field_simp
  ring

end
end TaggedTriangle
open TaggedTriangle

theorem Conjectures.TriangleLogSaving.X11 : (
open scoped Classical in
∀ r : ℕ, 1 ≤ r →
let d := 10*r
let val := fun x : Fin d → Bool => ∑ i : Fin d, if x i = true then (2:ℕ)^i.val else 0
let ok := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 (∀ x y, 0 ≤ P x y ∧ P x y ≤ 2/((2:ℝ)^d)^2) ∧
 (∀ x, (∑ y, P x y) = 1/(2:ℝ)^d ∧ (∑ y, P y x) = 1/(2:ℝ)^d) ∧
 ∀ A B : Finset (Fin d), A.card+B.card ≤ 2*r → ∀ u v : Fin d → Bool,
 (∑ x, ∑ y, if (∀ i ∈ A, x i = u i) ∧ (∀ j ∈ B, y j = v j) then P x y else 0) =
  1/(2:ℝ)^(A.card+B.card)
let F := fun P : (Fin d → Bool) → (Fin d → Bool) → ℝ =>
 ∑ x, ∑ y, if val x + val y < 2^d then P x y else 0
let wt := fun x : Fin d → Bool => (∑ i, (x i).toNat) % 2
let G := fun (P : (Fin d → Bool) → (Fin d → Bool) → ℝ) (k : ℤ) (a b j : ℕ) =>
 ∑ x, ∑ y, if (val x:ℤ)-val y=k ∧ wt x=a ∧ wt y=b then P x y*((val x:ℝ)+val y)^j else 0
∃ P Q, ok P ∧ ok Q ∧ (∀ k a b, ∀ j ≤ 1, G P k a b j = G Q k a b j) ∧
 1/(256*(2:ℝ)^r) ≤ |F P-F Q|) := by
  intro r hr
  generalize hd : 10*r = m
  obtain ⟨n,rfl⟩ : ∃ n, m = n+(r+1+3) := ⟨m-(r+1+3),by omega⟩
  intro d val ok F wt G
  refine ⟨law n (r+1) 1,law n (r+1) 0,law_good n r 1 (by norm_num),
    law_good n r 0 (by norm_num),?_,?_⟩
  · intro k a b j hj
    have h := compare_laws n (r+1) (obs k a b j)
    rw [moments n (r+1) k a b j hj,zero_div,sub_eq_zero] at h
    simp only [obs,mul_ite,mul_zero] at h
    exact h
  · have h := contrast n r
    simp only [inside,mul_ite,mul_one,mul_zero] at h
    exact le_of_eq h.symm
