import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Step 4.2 SplitCyclic polynomial convolution and packed-word core.
-/

section
namespace Bmor10797aConv

structure SignedNat where
  neg : Bool
  mag : ℕ
deriving DecidableEq


def SignedNat.toInt (s : SignedNat) : ℤ :=
  if s.neg then -(s.mag : ℤ) else (s.mag : ℤ)


def forceN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  if Nat.beq n 0 then f 0 else f n


theorem forceN_eq {α : Type} (n : ℕ) (f : ℕ → α) : forceN n f = f n := by
  unfold forceN
  cases n <;> rfl


def strictN {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match Nat.add 1 n with
  | 0 => f 0
  | k + 1 => f k


theorem strictN_eq {α : Type} (n : ℕ) (f : ℕ → α) : strictN n f = f n := by
  unfold strictN
  have h : Nat.add 1 n = n + 1 := Nat.add_comm 1 n
  rw [h]


def revListAux {α : Type} (xs acc : List ℕ) (f : List ℕ → α) : α :=
  @List.rec ℕ (fun _ => List ℕ → α) (fun a => f a) (fun x _ ih a => ih (x :: a)) xs acc


def forceListRevN {α : Type} (xs acc : List ℕ) (f : List ℕ → α) : α :=
  @List.rec ℕ (fun _ => List ℕ → α) (fun a => revListAux a [] f)
    (fun x _ ih a => forceN x fun x' => ih (x' :: a)) xs acc


def forceListN {α : Type} (xs : List ℕ) (f : List ℕ → α) : α :=
  forceListRevN xs [] f


private theorem revListAux_eq {α : Type} (xs acc : List ℕ) (f : List ℕ → α) :
    revListAux xs acc f = f (xs.reverseAux acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (x :: acc)


private theorem forceListRevN_eq {α : Type} (xs acc : List ℕ) (f : List ℕ → α) :
    forceListRevN xs acc f = f (acc.reverseAux xs) := by
  induction xs generalizing acc with
  | nil =>
    unfold forceListRevN
    exact revListAux_eq acc [] f
  | cons x xs ih =>
    change forceN x (fun x' => forceListRevN xs (x' :: acc) f) = f (acc.reverseAux (x :: xs))
    rw [forceN_eq]
    exact ih (x :: acc)


theorem forceListN_eq {α : Type} (xs : List ℕ) (f : List ℕ → α) : forceListN xs f = f xs :=
  forceListRevN_eq xs [] f


def forceS {α : Type} (x : SignedNat) (f : SignedNat → α) : α :=
  match x with
  | ⟨neg, mag⟩ =>
    forceN mag fun m =>
      if neg then f ⟨true, m⟩ else f ⟨false, m⟩


theorem forceS_eq {α : Type} (x : SignedNat) (f : SignedNat → α) : forceS x f = f x := by
  rcases x with ⟨_ | _, m⟩ <;> simp [forceS, forceN_eq]


def normS (neg : Bool) (mag : ℕ) : SignedNat :=
  if Nat.beq mag 0 then ⟨false, 0⟩ else ⟨neg, mag⟩


theorem normS_toInt (neg : Bool) (mag : ℕ) :
    (normS neg mag).toInt = if neg then -(mag : ℤ) else (mag : ℤ) := by
  unfold normS SignedNat.toInt
  cases mag with
  | zero => simp
  | succ m =>
    have hb : Nat.beq (m + 1) 0 = false := rfl
    simp [hb]


def negS (x : SignedNat) : SignedNat :=
  if Nat.beq x.mag 0 then ⟨false, 0⟩ else ⟨!x.neg, x.mag⟩


theorem negS_toInt (x : SignedNat) : (negS x).toInt = -x.toInt := by
  unfold negS SignedNat.toInt
  rcases x with ⟨_ | _, _ | m⟩ <;> simp [Nat.beq]


def addS (a b : SignedNat) : SignedNat :=
  if a.neg == b.neg then
    forceN (Nat.add a.mag b.mag) fun m => ⟨a.neg, m⟩
  else if Nat.ble b.mag a.mag then
    forceN (Nat.sub a.mag b.mag) fun m => normS a.neg m
  else
    forceN (Nat.sub b.mag a.mag) fun m => ⟨b.neg, m⟩


theorem addS_toInt (a b : SignedNat) : (addS a b).toInt = a.toInt + b.toInt := by
  unfold addS
  simp only [forceN_eq]
  by_cases hsign : (a.neg == b.neg) = true
  · have hns : a.neg = b.neg := beq_iff_eq.mp hsign
    simp only [SignedNat.toInt, hns]
    cases b.neg
    · simp
    · simp; omega
  · simp only [hsign, Bool.false_eq_true, ite_false]
    by_cases hle : b.mag ≤ a.mag
    · rw [ite_eq_left (by simp [Nat.ble_eq.mpr hle]), normS_toInt]
      simp only [SignedNat.toInt]
      rcases a with ⟨_ | _, ma⟩ <;> rcases b with ⟨_ | _, mb⟩ <;> simp_all <;> omega
    · have hbf : Nat.ble b.mag a.mag = false := by
        rw [Bool.eq_false_iff]; intro h; exact hle (Nat.ble_eq.mp h)
      rw [ite_eq_right (by simp [hbf])]
      simp only [SignedNat.toInt]
      rcases a with ⟨_ | _, ma⟩ <;> rcases b with ⟨_ | _, mb⟩ <;> simp_all <;> omega


def subS (a b : SignedNat) : SignedNat :=
  addS a (negS b)


theorem subS_toInt (a b : SignedNat) : (subS a b).toInt = a.toInt - b.toInt := by
  unfold subS
  rw [addS_toInt, negS_toInt, sub_eq_add_neg]


def mulS (a b : SignedNat) : SignedNat :=
  forceN (Nat.mul a.mag b.mag) fun m =>
  if Nat.beq m 0 then ⟨false, 0⟩ else ⟨xor a.neg b.neg, m⟩


theorem mulS_toInt (a b : SignedNat) : (mulS a b).toInt = a.toInt * b.toInt := by
  rcases a with ⟨na, ma⟩; rcases b with ⟨nb, mb⟩
  unfold mulS
  rw [forceN_eq]
  change SignedNat.toInt (if Nat.beq (ma * mb) 0 then ⟨false, 0⟩ else ⟨xor na nb, ma * mb⟩) = _
  by_cases hz : ma * mb = 0
  · have hbeq : Nat.beq (ma * mb) 0 = true := by rw [hz]; rfl
    simp only [hbeq, ite_true]
    rcases Nat.mul_eq_zero.mp hz with rfl | rfl <;> cases na <;> cases nb <;> simp [SignedNat.toInt]
  · have hbeq : Nat.beq (ma * mb) 0 = false := by
      cases h : ma * mb with | zero => exact absurd h hz | succ => rfl
    simp only [hbeq, Bool.false_eq_true, ite_false]
    cases na <;> cases nb <;> simp [SignedNat.toInt]


def div2S (a : SignedNat) : SignedNat :=
  forceN (Nat.shiftRight a.mag 1) fun m => normS a.neg m


theorem div2S_toInt (a : SignedNat) (heven : (2 : ℤ) ∣ a.toInt) :
    (div2S a).toInt * 2 = a.toInt := by
  unfold div2S
  rw [forceN_eq, normS_toInt]
  have hsh : Nat.shiftRight a.mag 1 = a.mag / 2 := by
    change a.mag >>> 1 = a.mag / 2
    rw [Nat.shiftRight_eq_div_pow, pow_one]
  rw [hsh]
  rcases a with ⟨_ | _, ma⟩
  · simp [SignedNat.toInt] at heven ⊢; omega
  · simp [SignedNat.toInt] at heven ⊢; omega


def div3S (a : SignedNat) : SignedNat :=
  forceN (Nat.div a.mag 3) fun m => normS a.neg m


theorem div3S_toInt (a : SignedNat) (hdiv : (3 : ℤ) ∣ a.toInt) :
    (div3S a).toInt * 3 = a.toInt := by
  unfold div3S
  rw [forceN_eq, normS_toInt]
  have hdv : Nat.div a.mag 3 = a.mag / 3 := rfl
  rw [hdv]
  rcases a with ⟨_ | _, ma⟩
  · simp [SignedNat.toInt] at hdiv ⊢; omega
  · simp [SignedNat.toInt] at hdiv ⊢; omega


inductive STree : Type
  | leaf (val : SignedNat)
  | n2 (c0 c1 : STree)
  | n3 (c0 c1 c2 : STree)
  | n4 (c0 c1 c2 c3 : STree)


def forceT {α : Type} : STree → (STree → α) → α
  | .leaf x, k => forceS x fun x' => k (.leaf x')
  | .n2 a0 a1, k => forceT a0 fun a0' => forceT a1 fun a1' => k (.n2 a0' a1')
  | .n3 a0 a1 a2, k => forceT a0 fun a0' => forceT a1 fun a1' => forceT a2 fun a2' => k (.n3 a0' a1' a2')
  | .n4 a0 a1 a2 a3, k => forceT a0 fun a0' => forceT a1 fun a1' => forceT a2 fun a2' => forceT a3 fun a3' => k (.n4 a0' a1' a2' a3')


theorem forceT_eq {α : Type} (t : STree) (k : STree → α) : forceT t k = k t := by
  induction t generalizing k with
  | leaf x => exact forceS_eq x _
  | n2 a0 a1 ih0 ih1 => unfold forceT; rw [ih0]; simp only [ih1]
  | n3 a0 a1 a2 ih0 ih1 ih2 => unfold forceT; rw [ih0]; simp only [ih1, ih2]
  | n4 a0 a1 a2 a3 ih0 ih1 ih2 ih3 => unfold forceT; rw [ih0]; simp only [ih1, ih2, ih3]


def addT : STree → STree → STree
  | .leaf a, .leaf b => .leaf (addS a b)
  | .n2 a0 a1, .n2 b0 b1 => .n2 (addT a0 b0) (addT a1 b1)
  | .n3 a0 a1 a2, .n3 b0 b1 b2 => .n3 (addT a0 b0) (addT a1 b1) (addT a2 b2)
  | .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 => .n4 (addT a0 b0) (addT a1 b1) (addT a2 b2) (addT a3 b3)
  | a, _ => a


def subT : STree → STree → STree
  | .leaf a, .leaf b => .leaf (subS a b)
  | .n2 a0 a1, .n2 b0 b1 => .n2 (subT a0 b0) (subT a1 b1)
  | .n3 a0 a1 a2, .n3 b0 b1 b2 => .n3 (subT a0 b0) (subT a1 b1) (subT a2 b2)
  | .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 => .n4 (subT a0 b0) (subT a1 b1) (subT a2 b2) (subT a3 b3)
  | a, _ => a


def div2T : STree → STree
  | .leaf a => .leaf (div2S a)
  | .n2 a0 a1 => .n2 (div2T a0) (div2T a1)
  | .n3 a0 a1 a2 => .n3 (div2T a0) (div2T a1) (div2T a2)
  | .n4 a0 a1 a2 a3 => .n4 (div2T a0) (div2T a1) (div2T a2) (div2T a3)


def div3T : STree → STree
  | .leaf a => .leaf (div3S a)
  | .n2 a0 a1 => .n2 (div3T a0) (div3T a1)
  | .n3 a0 a1 a2 => .n3 (div3T a0) (div3T a1) (div3T a2)
  | .n4 a0 a1 a2 a3 => .n4 (div3T a0) (div3T a1) (div3T a2) (div3T a3)


def mulT : List ℕ → STree → STree → STree
  | [], .leaf a, .leaf b => .leaf (mulS a b)
  | 2 :: ds, .n2 a0 a1, .n2 b0 b1 =>
    forceT (addT a0 a1) fun ap =>
    forceT (addT b0 b1) fun bp =>
    forceT (subT a0 a1) fun am =>
    forceT (subT b0 b1) fun bm =>
    forceT (mulT ds ap bp) fun p_plus =>
    forceT (mulT ds am bm) fun p_minus =>
    .n2 (div2T (addT p_plus p_minus)) (div2T (subT p_plus p_minus))
  | 3 :: ds, .n3 a0 a1 a2, .n3 b0 b1 b2 =>
    forceT (subT a0 a2) fun u0 =>
    forceT (subT a1 a2) fun u1 =>
    forceT (subT b0 b2) fun v0 =>
    forceT (subT b1 b2) fun v1 =>
    forceT (mulT ds u0 v0) fun m0 =>
    forceT (mulT ds u1 v1) fun m1 =>
    forceT (mulT ds (addT u0 u1) (addT v0 v1)) fun m2 =>
    forceT (mulT ds (addT (addT a0 a1) a2) (addT (addT b0 b1) b2)) fun p_sum =>
    forceT (subT m0 m1) fun d0 =>
    forceT (subT (subT m2 m0) (addT m1 m1)) fun d1 =>
    forceT (div3T (subT (subT p_sum d0) d1)) fun c2 =>
    .n3 (addT c2 d0) (addT c2 d1) c2
  | 4 :: ds, .n4 a0 a1 a2 a3, .n4 b0 b1 b2 b3 =>
    forceT (addT a0 a2) fun ea =>
    forceT (addT a1 a3) fun oa =>
    forceT (addT b0 b2) fun eb =>
    forceT (addT b1 b3) fun ob =>
    forceT (mulT ds (addT ea oa) (addT eb ob)) fun e_plus =>
    forceT (mulT ds (subT ea oa) (subT eb ob)) fun e_minus =>
    forceT (div2T (addT e_plus e_minus)) fun s0 =>
    forceT (div2T (subT e_plus e_minus)) fun s1 =>
    forceT (subT a0 a2) fun u0 =>
    forceT (subT a1 a3) fun u1 =>
    forceT (subT b0 b2) fun v0 =>
    forceT (subT b1 b3) fun v1 =>
    forceT (mulT ds u0 v0) fun m0 =>
    forceT (mulT ds u1 v1) fun m1 =>
    forceT (mulT ds (addT u0 u1) (addT v0 v1)) fun m2 =>
    forceT (subT m0 m1) fun d0 =>
    forceT (subT (subT m2 m0) m1) fun d1 =>
    .n4 (div2T (addT s0 d0)) (div2T (addT s1 d1)) (div2T (subT s0 d0)) (div2T (subT s1 d1))
  | _, a, _ => a


-- Dedicated squaring (halves tree builds & addT/subT evaluations; uses GMP mpn_sqr via mulS a a)
def sqT : List ℕ → STree → STree
  | [], .leaf a => .leaf (mulS a a)
  | 2 :: ds, .n2 a0 a1 =>
    forceT (addT a0 a1) fun ap =>
    forceT (subT a0 a1) fun am =>
    forceT (sqT ds ap) fun p_plus =>
    forceT (sqT ds am) fun p_minus =>
    .n2 (div2T (addT p_plus p_minus)) (div2T (subT p_plus p_minus))
  | 3 :: ds, .n3 a0 a1 a2 =>
    forceT (subT a0 a2) fun u0 =>
    forceT (subT a1 a2) fun u1 =>
    forceT (sqT ds u0) fun m0 =>
    forceT (sqT ds u1) fun m1 =>
    forceT (addT u0 u1) fun u01 =>
    forceT (sqT ds u01) fun m2 =>
    forceT (addT (addT a0 a1) a2) fun s =>
    forceT (sqT ds s) fun p_sum =>
    forceT (subT m0 m1) fun d0 =>
    forceT (subT (subT m2 m0) (addT m1 m1)) fun d1 =>
    forceT (div3T (subT (subT p_sum d0) d1)) fun c2 =>
    .n3 (addT c2 d0) (addT c2 d1) c2
  | 4 :: ds, .n4 a0 a1 a2 a3 =>
    forceT (addT a0 a2) fun ea =>
    forceT (addT a1 a3) fun oa =>
    forceT (sqT ds (addT ea oa)) fun e_plus =>
    forceT (sqT ds (subT ea oa)) fun e_minus =>
    forceT (div2T (addT e_plus e_minus)) fun s0 =>
    forceT (div2T (subT e_plus e_minus)) fun s1 =>
    forceT (subT a0 a2) fun u0 =>
    forceT (subT a1 a3) fun u1 =>
    forceT (sqT ds u0) fun m0 =>
    forceT (sqT ds u1) fun m1 =>
    forceT (sqT ds (addT u0 u1)) fun m2 =>
    forceT (subT m0 m1) fun d0 =>
    forceT (subT (subT m2 m0) m1) fun d1 =>
    .n4 (div2T (addT s0 d0)) (div2T (addT s1 d1)) (div2T (subT s0 d0)) (div2T (subT s1 d1))
  | _, a => a


inductive HasShape : List ℕ → STree → Prop
  | leaf (x : SignedNat) : HasShape [] (.leaf x)
  | n2 {ds a0 a1} : HasShape ds a0 → HasShape ds a1 → HasShape (2 :: ds) (.n2 a0 a1)
  | n3 {ds a0 a1 a2} : HasShape ds a0 → HasShape ds a1 → HasShape ds a2 → HasShape (3 :: ds) (.n3 a0 a1 a2)
  | n4 {ds a0 a1 a2 a3} : HasShape ds a0 → HasShape ds a1 → HasShape ds a2 → HasShape ds a3 → HasShape (4 :: ds) (.n4 a0 a1 a2 a3)


def coeff : STree → List ℕ → ℤ
  | .leaf s, [] => s.toInt
  | .n2 a0 a1, i :: rest => if i % 2 = 0 then coeff a0 rest else coeff a1 rest
  | .n3 a0 a1 a2, i :: rest => if i % 3 = 0 then coeff a0 rest else if i % 3 = 1 then coeff a1 rest else coeff a2 rest
  | .n4 a0 a1 a2 a3, i :: rest =>
    if i % 4 = 0 then coeff a0 rest else if i % 4 = 1 then coeff a1 rest else if i % 4 = 2 then coeff a2 rest else coeff a3 rest
  | _, _ => 0


def cycConv : List ℕ → (List ℕ → ℤ) → (List ℕ → ℤ) → List ℕ → ℤ
  | [], f, g, [] => f [] * g []
  | d :: ds, f, g, c :: cs =>
    ∑ a ∈ Finset.range d, ∑ b ∈ Finset.range d,
      if (a + b) % d = c % d then cycConv ds (fun xs => f (a :: xs)) (fun ys => g (b :: ys)) cs else 0
  | _, _, _, _ => 0


private lemma cycConv_add_left (ds : List ℕ) (f1 f2 g : List ℕ → ℤ) (cs : List ℕ) :
    cycConv ds (fun xs => f1 xs + f2 xs) g cs = cycConv ds f1 g cs + cycConv ds f2 g cs := by
  induction ds generalizing f1 f2 g cs with
  | nil => cases cs <;> simp [cycConv, add_mul]
  | cons d ds ih =>
    cases cs with
    | nil => simp [cycConv]
    | cons c cs =>
      simp only [cycConv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact ih (fun xs => f1 (a :: xs)) (fun xs => f2 (a :: xs)) (fun ys => g (b :: ys)) cs
      · ring


private lemma cycConv_add_right (ds : List ℕ) (f g1 g2 : List ℕ → ℤ) (cs : List ℕ) :
    cycConv ds f (fun ys => g1 ys + g2 ys) cs = cycConv ds f g1 cs + cycConv ds f g2 cs := by
  induction ds generalizing f g1 g2 cs with
  | nil => cases cs <;> simp [cycConv, mul_add]
  | cons d ds ih =>
    cases cs with
    | nil => simp [cycConv]
    | cons c cs =>
      simp only [cycConv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact ih (fun xs => f (a :: xs)) (fun ys => g1 (b :: ys)) (fun ys => g2 (b :: ys)) cs
      · ring


private lemma cycConv_sub_left (ds : List ℕ) (f1 f2 g : List ℕ → ℤ) (cs : List ℕ) :
    cycConv ds (fun xs => f1 xs - f2 xs) g cs = cycConv ds f1 g cs - cycConv ds f2 g cs := by
  induction ds generalizing f1 f2 g cs with
  | nil => cases cs <;> simp [cycConv, sub_mul]
  | cons d ds ih =>
    cases cs with
    | nil => simp [cycConv]
    | cons c cs =>
      simp only [cycConv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact ih (fun xs => f1 (a :: xs)) (fun xs => f2 (a :: xs)) (fun ys => g (b :: ys)) cs
      · ring


private lemma cycConv_sub_right (ds : List ℕ) (f g1 g2 : List ℕ → ℤ) (cs : List ℕ) :
    cycConv ds f (fun ys => g1 ys - g2 ys) cs = cycConv ds f g1 cs - cycConv ds f g2 cs := by
  induction ds generalizing f g1 g2 cs with
  | nil => cases cs <;> simp [cycConv, mul_sub]
  | cons d ds ih =>
    cases cs with
    | nil => simp [cycConv]
    | cons c cs =>
      simp only [cycConv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · exact ih (fun xs => f (a :: xs)) (fun ys => g1 (b :: ys)) (fun ys => g2 (b :: ys)) cs
      · ring


private lemma addT_shape {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) : HasShape ds (addT a b) := by
  induction ha generalizing b with
  | leaf => cases hb; exact .leaf _
  | n2 _ _ i0 i1 => cases hb with | n2 b0 b1 => exact .n2 (i0 b0) (i1 b1)
  | n3 _ _ _ i0 i1 i2 => cases hb with | n3 b0 b1 b2 => exact .n3 (i0 b0) (i1 b1) (i2 b2)
  | n4 _ _ _ _ i0 i1 i2 i3 => cases hb with | n4 b0 b1 b2 b3 => exact .n4 (i0 b0) (i1 b1) (i2 b2) (i3 b3)


private lemma subT_shape {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) : HasShape ds (subT a b) := by
  induction ha generalizing b with
  | leaf => cases hb; exact .leaf _
  | n2 _ _ i0 i1 => cases hb with | n2 b0 b1 => exact .n2 (i0 b0) (i1 b1)
  | n3 _ _ _ i0 i1 i2 => cases hb with | n3 b0 b1 b2 => exact .n3 (i0 b0) (i1 b1) (i2 b2)
  | n4 _ _ _ _ i0 i1 i2 i3 => cases hb with | n4 b0 b1 b2 b3 => exact .n4 (i0 b0) (i1 b1) (i2 b2) (i3 b3)


private lemma div2T_shape {ds a} (ha : HasShape ds a) : HasShape ds (div2T a) := by
  induction ha with
  | leaf => exact .leaf _
  | n2 _ _ i0 i1 => exact .n2 i0 i1
  | n3 _ _ _ i0 i1 i2 => exact .n3 i0 i1 i2
  | n4 _ _ _ _ i0 i1 i2 i3 => exact .n4 i0 i1 i2 i3


private lemma div3T_shape {ds a} (ha : HasShape ds a) : HasShape ds (div3T a) := by
  induction ha with
  | leaf => exact .leaf _
  | n2 _ _ i0 i1 => exact .n2 i0 i1
  | n3 _ _ _ i0 i1 i2 => exact .n3 i0 i1 i2
  | n4 _ _ _ _ i0 i1 i2 i3 => exact .n4 i0 i1 i2 i3


private lemma addT_coeff {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) (idx : List ℕ) :
    coeff (addT a b) idx = coeff a idx + coeff b idx := by
  induction ha generalizing b idx with
  | leaf => cases hb; cases idx <;> simp [addT, coeff, addS_toInt]
  | n2 _ _ i0 i1 =>
    cases hb with | n2 b0 b1 =>
    cases idx with | nil => simp [addT, coeff] | cons i rest =>
    simp only [addT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest]
  | n3 _ _ _ i0 i1 i2 =>
    cases hb with | n3 b0 b1 b2 =>
    cases idx with | nil => simp [addT, coeff] | cons i rest =>
    simp only [addT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest; exact i2 b2 rest]
  | n4 _ _ _ _ i0 i1 i2 i3 =>
    cases hb with | n4 b0 b1 b2 b3 =>
    cases idx with | nil => simp [addT, coeff] | cons i rest =>
    simp only [addT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest; exact i2 b2 rest; exact i3 b3 rest]


private lemma subT_coeff {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) (idx : List ℕ) :
    coeff (subT a b) idx = coeff a idx - coeff b idx := by
  induction ha generalizing b idx with
  | leaf => cases hb; cases idx <;> simp [subT, coeff, subS_toInt]
  | n2 _ _ i0 i1 =>
    cases hb with | n2 b0 b1 =>
    cases idx with | nil => simp [subT, coeff] | cons i rest =>
    simp only [subT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest]
  | n3 _ _ _ i0 i1 i2 =>
    cases hb with | n3 b0 b1 b2 =>
    cases idx with | nil => simp [subT, coeff] | cons i rest =>
    simp only [subT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest; exact i2 b2 rest]
  | n4 _ _ _ _ i0 i1 i2 i3 =>
    cases hb with | n4 b0 b1 b2 b3 =>
    cases idx with | nil => simp [subT, coeff] | cons i rest =>
    simp only [subT, coeff]; split_ifs <;> [exact i0 b0 rest; exact i1 b1 rest; exact i2 b2 rest; exact i3 b3 rest]


private lemma div2T_coeff {ds a} (ha : HasShape ds a) (hdiv : ∀ idx, (2 : ℤ) ∣ coeff a idx) (idx : List ℕ) :
    coeff (div2T a) idx * 2 = coeff a idx := by
  induction ha generalizing idx with
  | leaf =>
    cases idx with
    | nil => exact div2S_toInt _ (hdiv [])
    | cons => simp [div2T, coeff]
  | n2 _ _ i0 i1 =>
    cases idx with
    | nil => simp [div2T, coeff]
    | cons i rest =>
      simp only [div2T, coeff]
      split_ifs with h0
      · exact i0 (fun r => by simpa [coeff, h0] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
  | n3 _ _ _ i0 i1 i2 =>
    cases idx with
    | nil => simp [div2T, coeff]
    | cons i rest =>
      simp only [div2T, coeff]
      split_ifs
      · exact i0 (fun r => by simpa [coeff] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
      · exact i2 (fun r => by simpa [coeff] using hdiv (2 :: r)) rest
  | n4 _ _ _ _ i0 i1 i2 i3 =>
    cases idx with
    | nil => simp [div2T, coeff]
    | cons i rest =>
      simp only [div2T, coeff]
      split_ifs
      · exact i0 (fun r => by simpa [coeff] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
      · exact i2 (fun r => by simpa [coeff] using hdiv (2 :: r)) rest
      · exact i3 (fun r => by simpa [coeff] using hdiv (3 :: r)) rest


private lemma div3T_coeff {ds a} (ha : HasShape ds a) (hdiv : ∀ idx, (3 : ℤ) ∣ coeff a idx) (idx : List ℕ) :
    coeff (div3T a) idx * 3 = coeff a idx := by
  induction ha generalizing idx with
  | leaf =>
    cases idx with
    | nil => exact div3S_toInt _ (hdiv [])
    | cons => simp [div3T, coeff]
  | n2 _ _ i0 i1 =>
    cases idx with
    | nil => simp [div3T, coeff]
    | cons i rest =>
      simp only [div3T, coeff]
      split_ifs
      · exact i0 (fun r => by simpa [coeff] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
  | n3 _ _ _ i0 i1 i2 =>
    cases idx with
    | nil => simp [div3T, coeff]
    | cons i rest =>
      simp only [div3T, coeff]
      split_ifs
      · exact i0 (fun r => by simpa [coeff] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
      · exact i2 (fun r => by simpa [coeff] using hdiv (2 :: r)) rest
  | n4 _ _ _ _ i0 i1 i2 i3 =>
    cases idx with
    | nil => simp [div3T, coeff]
    | cons i rest =>
      simp only [div3T, coeff]
      split_ifs
      · exact i0 (fun r => by simpa [coeff] using hdiv (0 :: r)) rest
      · exact i1 (fun r => by simpa [coeff] using hdiv (1 :: r)) rest
      · exact i2 (fun r => by simpa [coeff] using hdiv (2 :: r)) rest
      · exact i3 (fun r => by simpa [coeff] using hdiv (3 :: r)) rest


theorem mulT_shape {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) :
    HasShape ds (mulT ds a b) := by
  induction ds generalizing a b with
  | nil =>
    cases ha; cases hb
    exact .leaf _
  | cons d ds ih =>
    cases ha with
    | @n2 _ a0 a1 ha0 ha1 =>
      cases hb with | @n2 _ b0 b1 hb0 hb1 =>
      unfold mulT; simp only [forceT_eq]
      exact .n2 (div2T_shape (addT_shape (ih (addT_shape ha0 ha1) (addT_shape hb0 hb1))
        (ih (subT_shape ha0 ha1) (subT_shape hb0 hb1))))
        (div2T_shape (subT_shape (ih (addT_shape ha0 ha1) (addT_shape hb0 hb1))
          (ih (subT_shape ha0 ha1) (subT_shape hb0 hb1))))
    | @n3 _ a0 a1 a2 ha0 ha1 ha2 =>
      cases hb with | @n3 _ b0 b1 b2 hb0 hb1 hb2 =>
      unfold mulT; simp only [forceT_eq]
      have hu0 := subT_shape ha0 ha2
      have hu1 := subT_shape ha1 ha2
      have hv0 := subT_shape hb0 hb2
      have hv1 := subT_shape hb1 hb2
      have hm0 := ih hu0 hv0
      have hm1 := ih hu1 hv1
      have hm2 := ih (addT_shape hu0 hu1) (addT_shape hv0 hv1)
      have hps := ih (addT_shape (addT_shape ha0 ha1) ha2) (addT_shape (addT_shape hb0 hb1) hb2)
      have hd0 := subT_shape hm0 hm1
      have hd1 := subT_shape (subT_shape hm2 hm0) (addT_shape hm1 hm1)
      have hc2 := div3T_shape (subT_shape (subT_shape hps hd0) hd1)
      exact .n3 (addT_shape hc2 hd0) (addT_shape hc2 hd1) hc2
    | @n4 _ a0 a1 a2 a3 ha0 ha1 ha2 ha3 =>
      cases hb with | @n4 _ b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
      unfold mulT; simp only [forceT_eq]
      have hea := addT_shape ha0 ha2
      have hoa := addT_shape ha1 ha3
      have heb := addT_shape hb0 hb2
      have hob := addT_shape hb1 hb3
      have hep := ih (addT_shape hea hoa) (addT_shape heb hob)
      have hem := ih (subT_shape hea hoa) (subT_shape heb hob)
      have hs0 := div2T_shape (addT_shape hep hem)
      have hs1 := div2T_shape (subT_shape hep hem)
      have hu0 := subT_shape ha0 ha2
      have hu1 := subT_shape ha1 ha3
      have hv0 := subT_shape hb0 hb2
      have hv1 := subT_shape hb1 hb3
      have hm0 := ih hu0 hv0
      have hm1 := ih hu1 hv1
      have hm2 := ih (addT_shape hu0 hu1) (addT_shape hv0 hv1)
      have hd0 := subT_shape hm0 hm1
      have hd1 := subT_shape (subT_shape hm2 hm0) hm1
      exact .n4 (div2T_shape (addT_shape hs0 hd0)) (div2T_shape (addT_shape hs1 hd1))
        (div2T_shape (subT_shape hs0 hd0)) (div2T_shape (subT_shape hs1 hd1))


theorem mulT_sound {ds a b} (ha : HasShape ds a) (hb : HasShape ds b) (idx : List ℕ) :
    coeff (mulT ds a b) idx = cycConv ds (coeff a) (coeff b) idx := by
  induction ds generalizing a b idx with
  | nil =>
    cases ha; cases hb
    cases idx with
    | nil => simp [mulT, coeff, cycConv, mulS_toInt]
    | cons => simp [mulT, coeff, cycConv]
  | cons d ds ih =>
    cases ha with
    | @n2 _ a0 a1 ha0 ha1 =>
      cases hb with | @n2 _ b0 b1 hb0 hb1 =>
      cases idx with
      | nil => unfold mulT; simp only [forceT_eq, coeff, cycConv]
      | cons c rest =>
        unfold mulT; simp only [forceT_eq]
        have hp_s := mulT_shape (addT_shape ha0 ha1) (addT_shape hb0 hb1)
        have hm_s := mulT_shape (subT_shape ha0 ha1) (subT_shape hb0 hb1)
        have hp_eq (cs) : coeff (mulT ds (addT a0 a1) (addT b0 b1)) cs =
            cycConv ds (coeff a0) (coeff b0) cs + cycConv ds (coeff a0) (coeff b1) cs +
            cycConv ds (coeff a1) (coeff b0) cs + cycConv ds (coeff a1) (coeff b1) cs := by
          rw [ih (addT_shape ha0 ha1) (addT_shape hb0 hb1)]
          have hf : coeff (addT a0 a1) = (fun xs => coeff a0 xs + coeff a1 xs) :=
            funext (addT_coeff ha0 ha1)
          have hg : coeff (addT b0 b1) = (fun ys => coeff b0 ys + coeff b1 ys) :=
            funext (addT_coeff hb0 hb1)
          rw [hf, hg, cycConv_add_left, cycConv_add_right, cycConv_add_right]; ring
        have hm_eq (cs) : coeff (mulT ds (subT a0 a1) (subT b0 b1)) cs =
            cycConv ds (coeff a0) (coeff b0) cs - cycConv ds (coeff a0) (coeff b1) cs -
            cycConv ds (coeff a1) (coeff b0) cs + cycConv ds (coeff a1) (coeff b1) cs := by
          rw [ih (subT_shape ha0 ha1) (subT_shape hb0 hb1)]
          have hf : coeff (subT a0 a1) = (fun xs => coeff a0 xs - coeff a1 xs) :=
            funext (subT_coeff ha0 ha1)
          have hg : coeff (subT b0 b1) = (fun ys => coeff b0 ys - coeff b1 ys) :=
            funext (subT_coeff hb0 hb1)
          rw [hf, hg, cycConv_sub_left, cycConv_sub_right, cycConv_sub_right]; ring
        have hdiv0 : ∀ cs, (2 : ℤ) ∣ coeff (addT (mulT ds (addT a0 a1) (addT b0 b1)) (mulT ds (subT a0 a1) (subT b0 b1))) cs := by
          intro cs; rw [addT_coeff hp_s hm_s, hp_eq cs, hm_eq cs]
          refine ⟨cycConv ds (coeff a0) (coeff b0) cs + cycConv ds (coeff a1) (coeff b1) cs, ?_⟩; ring
        have hdiv1 : ∀ cs, (2 : ℤ) ∣ coeff (subT (mulT ds (addT a0 a1) (addT b0 b1)) (mulT ds (subT a0 a1) (subT b0 b1))) cs := by
          intro cs; rw [subT_coeff hp_s hm_s, hp_eq cs, hm_eq cs]
          refine ⟨cycConv ds (coeff a0) (coeff b1) cs + cycConv ds (coeff a1) (coeff b0) cs, ?_⟩; ring
        have h0 := div2T_coeff (addT_shape hp_s hm_s) hdiv0 rest
        have h1 := div2T_coeff (subT_shape hp_s hm_s) hdiv1 rest
        rw [addT_coeff hp_s hm_s, hp_eq rest, hm_eq rest] at h0
        rw [subT_coeff hp_s hm_s, hp_eq rest, hm_eq rest] at h1
        have hcv : cycConv (2 :: ds) (coeff (.n2 a0 a1)) (coeff (.n2 b0 b1)) (c :: rest) =
            if c % 2 = 0 then cycConv ds (coeff a0) (coeff b0) rest + cycConv ds (coeff a1) (coeff b1) rest
            else cycConv ds (coeff a0) (coeff b1) rest + cycConv ds (coeff a1) (coeff b0) rest := by
          conv_lhs => unfold cycConv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff]
          rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;> simp [hc]
        rw [hcv]; simp only [coeff]; split_ifs <;> omega
    | @n3 _ a0 a1 a2 ha0 ha1 ha2 =>
      cases hb with | @n3 _ b0 b1 b2 hb0 hb1 hb2 =>
      cases idx with
      | nil => unfold mulT; simp only [forceT_eq, coeff, cycConv]
      | cons c rest =>
        unfold mulT; simp only [forceT_eq]
        have hu0 := subT_shape ha0 ha2; have hu1 := subT_shape ha1 ha2
        have hv0 := subT_shape hb0 hb2; have hv1 := subT_shape hb1 hb2
        have hm0 := mulT_shape hu0 hv0; have hm1 := mulT_shape hu1 hv1
        have hm2 := mulT_shape (addT_shape hu0 hu1) (addT_shape hv0 hv1)
        have hps := mulT_shape (addT_shape (addT_shape ha0 ha1) ha2) (addT_shape (addT_shape hb0 hb1) hb2)
        have hd0 := subT_shape hm0 hm1
        have hd1 := subT_shape (subT_shape hm2 hm0) (addT_shape hm1 hm1)
        have hs0 := subT_shape (subT_shape hps hd0) hd1
        have f_sub (x y : STree) (hx : HasShape ds x) (hy : HasShape ds y) :
            coeff (subT x y) = (fun xs => coeff x xs - coeff y xs) := funext (subT_coeff hx hy)
        have f_add (x y : STree) (hx : HasShape ds x) (hy : HasShape ds y) :
            coeff (addT x y) = (fun xs => coeff x xs + coeff y xs) := funext (addT_coeff hx hy)
        let P (i j : ℕ) (cs : List ℕ) :=
          cycConv ds (coeff (if i = 0 then a0 else if i = 1 then a1 else a2))
            (coeff (if j = 0 then b0 else if j = 1 then b1 else b2)) cs
        have e_m0 (cs) : coeff (mulT ds (subT a0 a2) (subT b0 b2)) cs = P 0 0 cs - P 0 2 cs - P 2 0 cs + P 2 2 cs := by
          rw [ih hu0 hv0, f_sub _ _ ha0 ha2, f_sub _ _ hb0 hb2, cycConv_sub_left, cycConv_sub_right, cycConv_sub_right]
          dsimp [P]; ring
        have e_m1 (cs) : coeff (mulT ds (subT a1 a2) (subT b1 b2)) cs = P 1 1 cs - P 1 2 cs - P 2 1 cs + P 2 2 cs := by
          rw [ih hu1 hv1, f_sub _ _ ha1 ha2, f_sub _ _ hb1 hb2, cycConv_sub_left, cycConv_sub_right, cycConv_sub_right]
          dsimp [P]; ring
        have e_m2 (cs) : coeff (mulT ds (addT (subT a0 a2) (subT a1 a2)) (addT (subT b0 b2) (subT b1 b2))) cs =
            (P 0 0 cs + P 0 1 cs - 2 * P 0 2 cs + P 1 0 cs + P 1 1 cs - 2 * P 1 2 cs - 2 * P 2 0 cs - 2 * P 2 1 cs + 4 * P 2 2 cs) := by
          rw [ih (addT_shape hu0 hu1) (addT_shape hv0 hv1), f_add _ _ hu0 hu1, f_add _ _ hv0 hv1,
            cycConv_add_left, cycConv_add_right, cycConv_add_right,
            f_sub _ _ ha0 ha2, f_sub _ _ ha1 ha2, f_sub _ _ hb0 hb2, f_sub _ _ hb1 hb2]
          simp only [cycConv_sub_left, cycConv_sub_right]; dsimp [P]; ring
        have e_ps (cs) : coeff (mulT ds (addT (addT a0 a1) a2) (addT (addT b0 b1) b2)) cs =
            P 0 0 cs + P 0 1 cs + P 0 2 cs + P 1 0 cs + P 1 1 cs + P 1 2 cs + P 2 0 cs + P 2 1 cs + P 2 2 cs := by
          rw [ih (addT_shape (addT_shape ha0 ha1) ha2) (addT_shape (addT_shape hb0 hb1) hb2),
            f_add _ _ (addT_shape ha0 ha1) ha2, f_add _ _ (addT_shape hb0 hb1) hb2,
            cycConv_add_left, cycConv_add_right, cycConv_add_right, f_add _ _ ha0 ha1, f_add _ _ hb0 hb1]
          simp only [cycConv_add_left, cycConv_add_right]; dsimp [P]; ring
        have e_d0 (cs) : coeff (subT (mulT ds (subT a0 a2) (subT b0 b2)) (mulT ds (subT a1 a2) (subT b1 b2))) cs =
            (P 0 0 cs + P 1 2 cs + P 2 1 cs) - (P 1 1 cs + P 0 2 cs + P 2 0 cs) := by
          rw [subT_coeff hm0 hm1, e_m0, e_m1]; ring
        have e_d1 (cs) : coeff (subT (subT (mulT ds (addT (subT a0 a2) (subT a1 a2)) (addT (subT b0 b2) (subT b1 b2))) (mulT ds (subT a0 a2) (subT b0 b2)))
              (addT (mulT ds (subT a1 a2) (subT b1 b2)) (mulT ds (subT a1 a2) (subT b1 b2)))) cs =
            (P 0 1 cs + P 1 0 cs + P 2 2 cs) - (P 1 1 cs + P 0 2 cs + P 2 0 cs) := by
          rw [subT_coeff (subT_shape hm2 hm0) (addT_shape hm1 hm1), subT_coeff hm2 hm0, addT_coeff hm1 hm1, e_m2, e_m0, e_m1]; ring
        have hdiv3 : ∀ cs, (3 : ℤ) ∣ coeff (subT (subT (mulT ds (addT (addT a0 a1) a2) (addT (addT b0 b1) b2))
              (subT (mulT ds (subT a0 a2) (subT b0 b2)) (mulT ds (subT a1 a2) (subT b1 b2))))
              (subT (subT (mulT ds (addT (subT a0 a2) (subT a1 a2)) (addT (subT b0 b2) (subT b1 b2))) (mulT ds (subT a0 a2) (subT b0 b2)))
                (addT (mulT ds (subT a1 a2) (subT b1 b2)) (mulT ds (subT a1 a2) (subT b1 b2))))) cs := by
          intro cs
          rw [subT_coeff (subT_shape hps hd0) hd1, subT_coeff hps hd0, e_ps, e_d0, e_d1]
          refine ⟨P 0 2 cs + P 1 1 cs + P 2 0 cs, ?_⟩; ring
        have hc2 := div3T_coeff hs0 hdiv3 rest
        rw [subT_coeff (subT_shape hps hd0) hd1, subT_coeff hps hd0, e_ps, e_d0, e_d1] at hc2
        have hc2_eq : coeff (div3T (subT (subT (mulT ds (addT (addT a0 a1) a2) (addT (addT b0 b1) b2))
              (subT (mulT ds (subT a0 a2) (subT b0 b2)) (mulT ds (subT a1 a2) (subT b1 b2))))
              (subT (subT (mulT ds (addT (subT a0 a2) (subT a1 a2)) (addT (subT b0 b2) (subT b1 b2))) (mulT ds (subT a0 a2) (subT b0 b2)))
                (addT (mulT ds (subT a1 a2) (subT b1 b2)) (mulT ds (subT a1 a2) (subT b1 b2)))))) rest =
            P 0 2 rest + P 1 1 rest + P 2 0 rest := by omega
        have hcv : cycConv (3 :: ds) (coeff (.n3 a0 a1 a2)) (coeff (.n3 b0 b1 b2)) (c :: rest) =
            if c % 3 = 0 then P 0 0 rest + P 1 2 rest + P 2 1 rest
            else if c % 3 = 1 then P 0 1 rest + P 1 0 rest + P 2 2 rest
            else P 0 2 rest + P 1 1 rest + P 2 0 rest := by
          conv_lhs => unfold cycConv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff, P]
          have hm : c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 := by omega
          rcases hm with hc | hc | hc <;> simp [hc]
        rw [hcv]
        have hc2_s := div3T_shape hs0
        simp only [coeff]
        split_ifs
        · rw [addT_coeff hc2_s hd0, hc2_eq, e_d0]; ring
        · rw [addT_coeff hc2_s hd1, hc2_eq, e_d1]; ring
        · exact hc2_eq
    | @n4 _ a0 a1 a2 a3 ha0 ha1 ha2 ha3 =>
      cases hb with | @n4 _ b0 b1 b2 b3 hb0 hb1 hb2 hb3 =>
      cases idx with
      | nil => unfold mulT; simp only [forceT_eq, coeff, cycConv]
      | cons c rest =>
        unfold mulT; simp only [forceT_eq]
        have hea := addT_shape ha0 ha2; have hoa := addT_shape ha1 ha3
        have heb := addT_shape hb0 hb2; have hob := addT_shape hb1 hb3
        have hep := mulT_shape (addT_shape hea hoa) (addT_shape heb hob)
        have hem := mulT_shape (subT_shape hea hoa) (subT_shape heb hob)
        have hs0 := div2T_shape (addT_shape hep hem)
        have hs1 := div2T_shape (subT_shape hep hem)
        have hu0 := subT_shape ha0 ha2; have hu1 := subT_shape ha1 ha3
        have hv0 := subT_shape hb0 hb2; have hv1 := subT_shape hb1 hb3
        have hm0 := mulT_shape hu0 hv0; have hm1 := mulT_shape hu1 hv1
        have hm2 := mulT_shape (addT_shape hu0 hu1) (addT_shape hv0 hv1)
        have hd0 := subT_shape hm0 hm1
        have hd1 := subT_shape (subT_shape hm2 hm0) hm1
        have f_sub (x y : STree) (hx : HasShape ds x) (hy : HasShape ds y) :
            coeff (subT x y) = (fun xs => coeff x xs - coeff y xs) := funext (subT_coeff hx hy)
        have f_add (x y : STree) (hx : HasShape ds x) (hy : HasShape ds y) :
            coeff (addT x y) = (fun xs => coeff x xs + coeff y xs) := funext (addT_coeff hx hy)
        let P (i j : ℕ) (cs : List ℕ) :=
          cycConv ds (coeff (if i = 0 then a0 else if i = 1 then a1 else if i = 2 then a2 else a3))
            (coeff (if j = 0 then b0 else if j = 1 then b1 else if j = 2 then b2 else b3)) cs
        have e_ep (cs) : coeff (mulT ds (addT (addT a0 a2) (addT a1 a3)) (addT (addT b0 b2) (addT b1 b3))) cs =
            (P 0 0 cs + P 0 1 cs + P 0 2 cs + P 0 3 cs +
             P 1 0 cs + P 1 1 cs + P 1 2 cs + P 1 3 cs +
             P 2 0 cs + P 2 1 cs + P 2 2 cs + P 2 3 cs +
             P 3 0 cs + P 3 1 cs + P 3 2 cs + P 3 3 cs) := by
          rw [ih (addT_shape hea hoa) (addT_shape heb hob), f_add _ _ hea hoa, f_add _ _ heb hob,
            cycConv_add_left, cycConv_add_right, cycConv_add_right,
            f_add _ _ ha0 ha2, f_add _ _ ha1 ha3, f_add _ _ hb0 hb2, f_add _ _ hb1 hb3]
          simp only [cycConv_add_left, cycConv_add_right]; dsimp [P]; ring
        have e_em (cs) : coeff (mulT ds (subT (addT a0 a2) (addT a1 a3)) (subT (addT b0 b2) (addT b1 b3))) cs =
            (P 0 0 cs - P 0 1 cs + P 0 2 cs - P 0 3 cs -
             P 1 0 cs + P 1 1 cs - P 1 2 cs + P 1 3 cs +
             P 2 0 cs - P 2 1 cs + P 2 2 cs - P 2 3 cs -
             P 3 0 cs + P 3 1 cs - P 3 2 cs + P 3 3 cs) := by
          rw [ih (subT_shape hea hoa) (subT_shape heb hob), f_sub _ _ hea hoa, f_sub _ _ heb hob,
            cycConv_sub_left, cycConv_sub_right, cycConv_sub_right,
            f_add _ _ ha0 ha2, f_add _ _ ha1 ha3, f_add _ _ hb0 hb2, f_add _ _ hb1 hb3]
          simp only [cycConv_add_left, cycConv_add_right]; dsimp [P]; ring
        have hdiv_s0 : ∀ cs, (2 : ℤ) ∣ coeff (addT (mulT ds (addT (addT a0 a2) (addT a1 a3)) (addT (addT b0 b2) (addT b1 b3)))
              (mulT ds (subT (addT a0 a2) (addT a1 a3)) (subT (addT b0 b2) (addT b1 b3)))) cs := by
          intro cs; rw [addT_coeff hep hem, e_ep, e_em]
          refine ⟨(P 0 0 cs + P 0 2 cs + P 2 0 cs + P 2 2 cs) + (P 1 1 cs + P 1 3 cs + P 3 1 cs + P 3 3 cs), ?_⟩; ring
        have hdiv_s1 : ∀ cs, (2 : ℤ) ∣ coeff (subT (mulT ds (addT (addT a0 a2) (addT a1 a3)) (addT (addT b0 b2) (addT b1 b3)))
              (mulT ds (subT (addT a0 a2) (addT a1 a3)) (subT (addT b0 b2) (addT b1 b3)))) cs := by
          intro cs; rw [subT_coeff hep hem, e_ep, e_em]
          refine ⟨(P 0 1 cs + P 0 3 cs + P 2 1 cs + P 2 3 cs) + (P 1 0 cs + P 1 2 cs + P 3 0 cs + P 3 2 cs), ?_⟩; ring
        have e_s0 (cs) : coeff (div2T (addT (mulT ds (addT (addT a0 a2) (addT a1 a3)) (addT (addT b0 b2) (addT b1 b3)))
              (mulT ds (subT (addT a0 a2) (addT a1 a3)) (subT (addT b0 b2) (addT b1 b3))))) cs =
            (P 0 0 cs + P 0 2 cs + P 2 0 cs + P 2 2 cs) + (P 1 1 cs + P 1 3 cs + P 3 1 cs + P 3 3 cs) := by
          have h := div2T_coeff (addT_shape hep hem) hdiv_s0 cs
          rw [addT_coeff hep hem, e_ep, e_em] at h; omega
        have e_s1 (cs) : coeff (div2T (subT (mulT ds (addT (addT a0 a2) (addT a1 a3)) (addT (addT b0 b2) (addT b1 b3)))
              (mulT ds (subT (addT a0 a2) (addT a1 a3)) (subT (addT b0 b2) (addT b1 b3))))) cs =
            (P 0 1 cs + P 0 3 cs + P 2 1 cs + P 2 3 cs) + (P 1 0 cs + P 1 2 cs + P 3 0 cs + P 3 2 cs) := by
          have h := div2T_coeff (subT_shape hep hem) hdiv_s1 cs
          rw [subT_coeff hep hem, e_ep, e_em] at h; omega
        have e_m0 (cs) : coeff (mulT ds (subT a0 a2) (subT b0 b2)) cs = P 0 0 cs - P 0 2 cs - P 2 0 cs + P 2 2 cs := by
          rw [ih hu0 hv0, f_sub _ _ ha0 ha2, f_sub _ _ hb0 hb2, cycConv_sub_left, cycConv_sub_right, cycConv_sub_right]
          dsimp [P]; ring
        have e_m1 (cs) : coeff (mulT ds (subT a1 a3) (subT b1 b3)) cs = P 1 1 cs - P 1 3 cs - P 3 1 cs + P 3 3 cs := by
          rw [ih hu1 hv1, f_sub _ _ ha1 ha3, f_sub _ _ hb1 hb3, cycConv_sub_left, cycConv_sub_right, cycConv_sub_right]
          dsimp [P]; ring
        have e_m2 (cs) : coeff (mulT ds (addT (subT a0 a2) (subT a1 a3)) (addT (subT b0 b2) (subT b1 b3))) cs =
            P 0 0 cs + P 0 1 cs - P 0 2 cs - P 0 3 cs + P 1 0 cs + P 1 1 cs - P 1 2 cs - P 1 3 cs -
            P 2 0 cs - P 2 1 cs + P 2 2 cs + P 2 3 cs - P 3 0 cs - P 3 1 cs + P 3 2 cs + P 3 3 cs := by
          rw [ih (addT_shape hu0 hu1) (addT_shape hv0 hv1), f_add _ _ hu0 hu1, f_add _ _ hv0 hv1,
            cycConv_add_left, cycConv_add_right, cycConv_add_right,
            f_sub _ _ ha0 ha2, f_sub _ _ ha1 ha3, f_sub _ _ hb0 hb2, f_sub _ _ hb1 hb3]
          simp only [cycConv_sub_left, cycConv_sub_right]; dsimp [P]; ring
        have e_d0 (cs) : coeff (subT (mulT ds (subT a0 a2) (subT b0 b2)) (mulT ds (subT a1 a3) (subT b1 b3))) cs =
            (P 0 0 cs + P 1 3 cs + P 2 2 cs + P 3 1 cs) - (P 0 2 cs + P 1 1 cs + P 2 0 cs + P 3 3 cs) := by
          rw [subT_coeff hm0 hm1, e_m0, e_m1]; ring
        have e_d1 (cs) : coeff (subT (subT (mulT ds (addT (subT a0 a2) (subT a1 a3)) (addT (subT b0 b2) (subT b1 b3))) (mulT ds (subT a0 a2) (subT b0 b2)))
              (mulT ds (subT a1 a3) (subT b1 b3))) cs =
            (P 0 1 cs + P 1 0 cs + P 2 3 cs + P 3 2 cs) - (P 0 3 cs + P 1 2 cs + P 2 1 cs + P 3 0 cs) := by
          rw [subT_coeff (subT_shape hm2 hm0) hm1, subT_coeff hm2 hm0, e_m2, e_m0, e_m1]; ring
        have hdiv_0 : ∀ cs, (2 : ℤ) ∣ coeff (addT _ _) cs := fun cs => by
          rw [addT_coeff hs0 hd0, e_s0, e_d0]
          refine ⟨P 0 0 cs + P 1 3 cs + P 2 2 cs + P 3 1 cs, ?_⟩; ring
        have hdiv_1 : ∀ cs, (2 : ℤ) ∣ coeff (addT _ _) cs := fun cs => by
          rw [addT_coeff hs1 hd1, e_s1, e_d1]
          refine ⟨P 0 1 cs + P 1 0 cs + P 2 3 cs + P 3 2 cs, ?_⟩; ring
        have hdiv_2 : ∀ cs, (2 : ℤ) ∣ coeff (subT _ _) cs := fun cs => by
          rw [subT_coeff hs0 hd0, e_s0, e_d0]
          refine ⟨P 0 2 cs + P 1 1 cs + P 2 0 cs + P 3 3 cs, ?_⟩; ring
        have hdiv_3 : ∀ cs, (2 : ℤ) ∣ coeff (subT _ _) cs := fun cs => by
          rw [subT_coeff hs1 hd1, e_s1, e_d1]
          refine ⟨P 0 3 cs + P 1 2 cs + P 2 1 cs + P 3 0 cs, ?_⟩; ring
        have hc0 := div2T_coeff (addT_shape hs0 hd0) hdiv_0 rest
        have hc1 := div2T_coeff (addT_shape hs1 hd1) hdiv_1 rest
        have hc2 := div2T_coeff (subT_shape hs0 hd0) hdiv_2 rest
        have hc3 := div2T_coeff (subT_shape hs1 hd1) hdiv_3 rest
        rw [addT_coeff hs0 hd0, e_s0, e_d0] at hc0
        rw [addT_coeff hs1 hd1, e_s1, e_d1] at hc1
        rw [subT_coeff hs0 hd0, e_s0, e_d0] at hc2
        rw [subT_coeff hs1 hd1, e_s1, e_d1] at hc3
        have hcv : cycConv (4 :: ds) (coeff (.n4 a0 a1 a2 a3)) (coeff (.n4 b0 b1 b2 b3)) (c :: rest) =
            if c % 4 = 0 then P 0 0 rest + P 1 3 rest + P 2 2 rest + P 3 1 rest
            else if c % 4 = 1 then P 0 1 rest + P 1 0 rest + P 2 3 rest + P 3 2 rest
            else if c % 4 = 2 then P 0 2 rest + P 1 1 rest + P 2 0 rest + P 3 3 rest
            else P 0 3 rest + P 1 2 rest + P 2 1 rest + P 3 0 rest := by
          conv_lhs => unfold cycConv
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff, P]
          have hm : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
          rcases hm with hc | hc | hc | hc <;> simp [hc]
        rw [hcv]; simp only [coeff]; split_ifs <;> omega


theorem sqT_eq_mulT {ds : List ℕ} {a : STree} (ha : HasShape ds a) :
    sqT ds a = mulT ds a a := by
  induction ds generalizing a with
  | nil => cases ha; rfl
  | cons d ds ih =>
    cases ha with
    | @n2 _ a0 a1 ha0 ha1 =>
      unfold sqT mulT
      simp only [forceT_eq, ih (addT_shape ha0 ha1), ih (subT_shape ha0 ha1)]
    | @n3 _ a0 a1 a2 ha0 ha1 ha2 =>
      unfold sqT mulT
      have hu0 := subT_shape ha0 ha2
      have hu1 := subT_shape ha1 ha2
      simp only [forceT_eq, ih hu0, ih hu1, ih (addT_shape hu0 hu1), ih (addT_shape (addT_shape ha0 ha1) ha2)]
    | @n4 _ a0 a1 a2 a3 ha0 ha1 ha2 ha3 =>
      unfold sqT mulT
      have hea := addT_shape ha0 ha2
      have hoa := addT_shape ha1 ha3
      have hu0 := subT_shape ha0 ha2
      have hu1 := subT_shape ha1 ha3
      simp only [forceT_eq, ih (addT_shape hea hoa), ih (subT_shape hea hoa), ih hu0, ih hu1, ih (addT_shape hu0 hu1)]


theorem sqT_sound {ds a} (ha : HasShape ds a) (idx : List ℕ) :
    coeff (sqT ds a) idx = cycConv ds (coeff a) (coeff a) idx := by
  rw [sqT_eq_mulT ha, mulT_sound ha ha]


-- Outer cyclic-2 wrap & balanced binary extraction / construction
def wrapCyc2 (shift mask : ℕ) (t : STree) : List ℕ :=
  match t with
  | .n2 (.leaf q0) (.leaf q1) =>
    let lo0 := Nat.land q0.mag mask
    let hi0 := Nat.shiftRight q0.mag shift
    let lo1 := Nat.land q1.mag mask
    let hi1 := Nat.shiftRight q1.mag shift
    [Nat.add lo0 hi1, Nat.add lo1 hi0]
  | _ => []


def unwrapLeaves (shift mask : ℕ) : STree → List ℕ
  | .n2 (.leaf q0) (.leaf q1) => wrapCyc2 shift mask (.n2 (.leaf q0) (.leaf q1))
  | .n2 a0 a1 => unwrapLeaves shift mask a0 ++ unwrapLeaves shift mask a1
  | .n3 a0 a1 a2 => unwrapLeaves shift mask a0 ++ unwrapLeaves shift mask a1 ++ unwrapLeaves shift mask a2
  | .n4 a0 a1 a2 a3 => unwrapLeaves shift mask a0 ++ unwrapLeaves shift mask a1 ++ unwrapLeaves shift mask a2 ++ unwrapLeaves shift mask a3
  | _ => []


def extractXTreeAux (S nMask : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel + 1, word, count =>
    if Nat.beq count 0 then []
    else if Nat.beq count 1 then [Nat.land word nMask]
    else
      strictN (Nat.div count 2) fun half =>
      strictN (Nat.sub count half) fun rem =>
      strictN (Nat.mul S half) fun sh =>
      let loWord := Nat.land word (Nat.sub (Nat.shiftLeft 1 sh) 1)
      let hiWord := Nat.shiftRight word sh
      forceN loWord fun lw =>
      forceN hiWord fun hw =>
      extractXTreeAux S nMask fuel lw half ++ extractXTreeAux S nMask fuel hw rem


def extractXTree (S nMask word count : ℕ) : List ℕ :=
  extractXTreeAux S nMask (Nat.log2 count + 2) word count


def unpackCycList (S nMask h : ℕ) : List ℕ → List ℕ
  | [] => []
  | w :: ws => extractXTree S nMask w h ++ unpackCycList S nMask h ws


def repeatSlots : ℕ → ℕ → ℕ → ℕ
  | 0, _, v => v
  | d + 1, w, v => forceN v fun v => repeatSlots d (2 * w) (Nat.add v (Nat.shiftLeft v w))


def blockMask (d w k : ℕ) : ℕ :=
  repeatSlots d w (Nat.sub (Nat.shiftLeft 1 k) 1)


def swarCheck (w halfConst maskOnes boundLo boundHi : ℕ) (z : ℕ) : Bool :=
  let ok1 := Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add halfConst boundHi) z) (Nat.sub w 1)) maskOnes) maskOnes
  let ok2 := Nat.beq (Nat.land (Nat.shiftRight (Nat.sub (Nat.add halfConst z) boundLo) (Nat.sub w 1)) maskOnes) maskOnes
  ok1 && ok2


def takeChunks (h : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, _ => []
  | c + 1, xs => xs.take h :: takeChunks h c (xs.drop h)


def joinBlocksAux (S : ℕ) : ℕ → List ℕ → ℕ
  | 0, xs => xs.headD 0
  | fuel + 1, xs =>
    if xs.length ≤ 1 then xs.headD 0
    else
      let k := Nat.div xs.length 2
      forceN (joinBlocksAux S fuel (xs.take k)) fun lo =>
      forceN (joinBlocksAux S fuel (xs.drop k)) fun hi =>
      Nat.add lo (Nat.shiftLeft hi (Nat.mul S k))


def joinBlocks (S : ℕ) (xs : List ℕ) : ℕ :=
  joinBlocksAux S (Nat.log2 xs.length + 2) xs


def buildSTree (S : ℕ) : List ℕ → List (List ℕ) → STree
  | [], xs =>
    match xs with
    | [x] => .leaf ⟨false, joinBlocks S x⟩
    | _ => .leaf ⟨false, 0⟩
  | 2 :: ds, xs =>
    let k := Nat.div xs.length 2
    .n2 (buildSTree S ds (xs.take k)) (buildSTree S ds (xs.drop k))
  | 3 :: ds, xs =>
    let k := Nat.div xs.length 3
    .n3 (buildSTree S ds (xs.take k)) (buildSTree S ds ((xs.drop k).take k)) (buildSTree S ds (xs.drop (Nat.mul 2 k)))
  | 4 :: ds, xs =>
    let k := Nat.div xs.length 4
    .n4 (buildSTree S ds (xs.take k)) (buildSTree S ds ((xs.drop k).take k))
        (buildSTree S ds ((xs.drop (Nat.mul 2 k)).take k)) (buildSTree S ds (xs.drop (Nat.mul 3 k)))
  | _, _ => .leaf ⟨false, 0⟩


-- Build synthetic dense nonzero vector of `len` lanes of width `w`
def makeSyntheticVec (w len idx : ℕ) : ℕ :=
  let v0 := Nat.add (Nat.mod idx 2) 1
  let pair := Nat.add v0 (Nat.shiftLeft 1 w)
  let d := Nat.log2 (Nat.add (Nat.div len 2) 1) + 1
  Nat.land (repeatSlots d (Nat.mul 2 w) pair) (Nat.sub (Nat.shiftLeft 1 (Nat.mul w len)) 1)


def runStep (dims : List ℕ) (h S wOut lenOut : ℕ) (vL vR : List ℕ) : List ℕ :=
  let fullDims := dims ++ [2]
  let nLeaves := Nat.div vL.length h
  forceT (buildSTree S fullDims (takeChunks h nLeaves vL)) fun tL =>
  forceT (buildSTree S fullDims (takeChunks h nLeaves vR)) fun tR =>
  forceT (mulT fullDims tL tR) fun prod =>
  let cycShift := Nat.mul h S
  let cycMask := Nat.sub (Nat.shiftLeft 1 cycShift) 1
  let outMask := Nat.sub (Nat.shiftLeft 1 (Nat.mul wOut lenOut)) 1
  forceN cycMask fun cm =>
  forceN outMask fun om =>
  forceListN (unwrapLeaves cycShift cm prod) fun packedOut =>
  unpackCycList S om h packedOut


def runStepSq (dims : List ℕ) (h S wOut lenOut : ℕ) (vL : List ℕ) : List ℕ :=
  let fullDims := dims ++ [2]
  let nLeaves := Nat.div vL.length h
  forceT (buildSTree S fullDims (takeChunks h nLeaves vL)) fun tL =>
  forceT (sqT fullDims tL) fun prod =>
  let cycShift := Nat.mul h S
  let cycMask := Nat.sub (Nat.shiftLeft 1 cycShift) 1
  let outMask := Nat.sub (Nat.shiftLeft 1 (Nat.mul wOut lenOut)) 1
  forceN cycMask fun cm =>
  forceN outMask fun om =>
  forceListN (unwrapLeaves cycShift cm prod) fun packedOut =>
  unpackCycList S om h packedOut



section Bridge
open Finset


private lemma nat_land_eq_and (a b : ℕ) : Nat.land a b = a &&& b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
private lemma nat_shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
private lemma ite_pos {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]
private lemma ite_neg {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]
private lemma dite_pos {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    (if hc : c then a hc else b hc) = a h := by simp [h]
private lemma testBit_false_of_le {x S b : ℕ} (hx : x < 2 ^ S) (hb : S ≤ b) : x.testBit b = false := by
  by_contra h
  have ht : x.testBit b = true := by cases hx : x.testBit b <;> simp_all
  have hlt : b < S := by
    have hp : 2 ^ S ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    have hbd : x < 2 ^ b := lt_of_lt_of_le hx hp
    have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt hbd
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at ht
  omega


-- Basic packed word definitions and lane arithmetic
def word (b n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * b ^ i


def lane (w i x : ℕ) : ℕ := (x >>> (w * i)) % 2 ^ w


noncomputable def packedWord (w n : ℕ) (p : Polynomial ℕ) : ℕ := word (2 ^ w) n p.coeff


theorem word_split (b l h : ℕ) (f : ℕ → ℕ) :
    word b (l + h) f = word b l f + b ^ l * word b h (fun j => f (l + j)) := by
  simp only [word, Finset.sum_range_add, Finset.mul_sum, pow_add]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring


theorem word_bound (b n : ℕ) (f : ℕ → ℕ) (_hb : 0 < b) (val : ∀ i < n, f i < b) :
    word b n f < b ^ n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have hn : f n < b := val n (Nat.lt_succ_self n)
    have hlt := ih (fun i hi => val i (Nat.lt_succ_of_lt hi))
    calc word b (n + 1) f
      _ = word b n f + f n * b ^ n := by simp [word, Finset.sum_range_succ]
      _ < b ^ n + f n * b ^ n := Nat.add_lt_add_right hlt _
      _ = (f n + 1) * b ^ n := by ring
      _ ≤ b * b ^ n := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hn)
      _ = b ^ (n + 1) := (pow_succ' b n).symm


theorem word_mod_div (b l n : ℕ) (f : ℕ → ℕ) (hb : 0 < b) (val : ∀ i < n, f i < b) (hl : l ≤ n) :
    word b n f % b ^ l = word b l f ∧ word b n f / b ^ l = word b (n - l) (fun j => f (l + j)) := by
  have h1 : word b n f = word b l f + b ^ l * word b (n - l) (fun j => f (l + j)) := by
    have hnl : l + (n - l) = n := Nat.add_sub_of_le hl
    conv_lhs => rw [← hnl]
    exact word_split b l (n - l) f
  have hlt : word b l f < b ^ l := word_bound b l f hb (fun i hi => val i (lt_of_lt_of_le hi hl))
  have hp : 0 < b ^ l := pow_pos hb l
  constructor
  · rw [h1, Nat.mul_comm (b ^ l), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  · rw [h1, Nat.mul_comm (b ^ l), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlt, zero_add]


theorem lane_word (w n : ℕ) (f : ℕ → ℕ) (val : ∀ i < n, f i < 2 ^ w) {i : ℕ} (hi : i < n) :
    lane w i (word (2 ^ w) n f) = f i := by
  have hb : 0 < 2 ^ w := Nat.two_pow_pos w
  have hd := (word_mod_div (2 ^ w) i n f hb val hi.le).2
  rw [← pow_mul] at hd
  have hm : n - i = 1 + (n - (i + 1)) := by omega
  have hw := word_split (2 ^ w) 1 (n - (i + 1)) (fun j => f (i + j))
  rw [← hm] at hw
  simp only [lane, Nat.shiftRight_eq_div_pow]
  rw [hd, hw]
  simp only [pow_one, word, Finset.sum_range_one, pow_zero, mul_one, Nat.add_zero]
  rw [Nat.mul_comm (2 ^ w), Nat.add_mul_mod_self_right]
  exact Nat.mod_eq_of_lt (val i hi)


theorem word_add (b n : ℕ) (f g : ℕ → ℕ) :
    word b n f + word b n g = word b n (fun i => f i + g i) := by
  simp only [word, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring


theorem word_congr (b n : ℕ) (f g : ℕ → ℕ) (h : ∀ i < n, f i = g i) :
    word b n f = word b n g := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]


theorem word_sub (b n : ℕ) (f g : ℕ → ℕ) (hle : ∀ i < n, g i ≤ f i) :
    word b n f - word b n g = word b n (fun i => f i - g i) := by
  have h1 : word b n g + word b n (fun i => f i - g i) = word b n f := by
    rw [word_add]
    exact word_congr b n _ _ (fun i hi => Nat.add_sub_of_le (hle i hi))
  omega


theorem word_eq_of_lt (w n x : ℕ) (hx : x < 2 ^ (w * n)) :
    word (2 ^ w) n (fun i => lane w i x) = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.lt_one_iff] at hx
    simp [hx, word]
  | succ n ih =>
    have hb : 0 < 2 ^ w := Nat.two_pow_pos w
    have hdiv : x / 2 ^ w < 2 ^ (w * n) := (Nat.div_lt_iff_lt_mul hb).mpr (by
      rw [Nat.mul_succ, pow_add] at hx; exact hx)
    have hrec := ih (x / 2 ^ w) hdiv
    have hsp : word (2 ^ w) (1 + n) (fun i => lane w i x) =
        word (2 ^ w) 1 (fun i => lane w i x) + (2 ^ w) ^ 1 * word (2 ^ w) n (fun j => lane w (1 + j) x) :=
      word_split (2 ^ w) 1 n (fun i => lane w i x)
    rw [Nat.add_comm 1 n] at hsp
    rw [hsp]
    have hlane0 : word (2 ^ w) 1 (fun i => lane w i x) = x % 2 ^ w := by
      simp [word, lane]
    have hshift : word (2 ^ w) n (fun j => lane w (1 + j) x) = word (2 ^ w) n (fun j => lane w j (x / 2 ^ w)) := by
      apply word_congr; intro j _
      simp only [lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_add, Nat.mul_one, add_comm]
    rw [hlane0, hshift, hrec, pow_one]
    exact Nat.mod_add_div x (2 ^ w)


theorem eval_prefix (w n : ℕ) (p : Polynomial ℕ) :
    p.eval (2 ^ w) ≡ packedWord w n p [MOD (2 ^ w) ^ n] := by
  have th := Polynomial.eval_eq_sum_range' (p := p) (n := n + (p.natDegree + 1)) (by omega) (2 ^ w)
  change p.eval (2 ^ w) = word (2 ^ w) (n + (p.natDegree + 1)) p.coeff at th
  rw [th, word_split]
  exact Nat.add_mul_mod_self_left _ _ _


theorem eval_enough {p : Polynomial ℕ} {n take w : ℕ} (h : n ≤ take ∨ p.natDegree < take) :
    p.eval (2 ^ w) ≡ packedWord w take p [MOD (2 ^ w) ^ n] := by
  rcases h with hn | hd
  · exact (eval_prefix w take p).of_dvd (pow_dvd_pow _ hn)
  · have v := Polynomial.eval_eq_sum_range' (p := p) hd (2 ^ w)
    change p.eval (2 ^ w) = packedWord w take p at v
    rw [v]


theorem multiply {p r : Polynomial ℕ} {w n left right : ℕ}
    (hp : n ≤ left ∨ p.natDegree < left) (hr : n ≤ right ∨ r.natDegree < right)
    (cap : ∀ i < n, (p * r).coeff i < 2 ^ w) :
    (packedWord w left p * packedWord w right r) % ((2 ^ w) ^ n) = packedWord w n (p * r) := by
  have eq := (eval_enough (w := w) hp).mul (eval_enough (w := w) hr)
  rw [← Polynomial.eval_mul] at eq
  have modEq := eq.symm.trans (eval_prefix w n (p * r))
  change _ % _ = packedWord w n (p * r) % _ at modEq
  exact modEq.trans (Nat.mod_eq_of_lt (word_bound (2 ^ w) n _ (Nat.two_pow_pos w) cap))


lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)


-- 1. evalBlocks and joinBlocks_eq
def evalBlocks (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + 2 ^ S * evalBlocks S xs


theorem evalBlocks_append (S : ℕ) (xs ys : List ℕ) :
    evalBlocks S (xs ++ ys) = evalBlocks S xs + 2 ^ (S * xs.length) * evalBlocks S ys := by
  induction xs with
  | nil => simp [evalBlocks]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, evalBlocks, ih, Nat.mul_add, Nat.mul_succ, pow_add]
    ring


theorem evalBlocks_lt (S : ℕ) (xs : List ℕ) (h : ∀ x ∈ xs, x < 2 ^ S) :
    evalBlocks S xs < 2 ^ (S * xs.length) := by
  induction xs with
  | nil => simp [evalBlocks]
  | cons x xs ih =>
    have hx : x < 2 ^ S := h x (by simp)
    have hxs : evalBlocks S xs < 2 ^ (S * xs.length) := ih (fun y hy => h y (by simp [hy]))
    simp only [evalBlocks, List.length_cons, Nat.mul_succ, pow_add]
    nlinarith only [hx, hxs, Nat.two_pow_pos S]


theorem evalBlocks_eq_sum (S : ℕ) (xs : List ℕ) :
    evalBlocks S xs = ∑ i ∈ Finset.range xs.length, xs.getD i 0 * 2 ^ (S * i) := by
  induction xs with
  | nil => simp [evalBlocks]
  | cons x xs ih =>
    simp only [evalBlocks, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
      List.getD_cons_succ, ih, Nat.mul_zero, pow_zero, Nat.mul_one, Finset.mul_sum]
    rw [Nat.add_comm x]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.mul_succ, pow_add]
    ring


theorem evalBlocks_eq_word (S n : ℕ) (xs : List ℕ) (hlen : xs.length = n) :
    evalBlocks S xs = word (2 ^ S) n (fun i => xs.getD i 0) := by
  rw [evalBlocks_eq_sum, word, hlen]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul]


theorem joinBlocksAux_eq (S : ℕ) : ∀ fuel xs, xs.length ≤ 2 ^ fuel → joinBlocksAux S fuel xs = evalBlocks S xs
  | 0, xs, hlen => by
    have h1 : xs.length ≤ 1 := by simpa using hlen
    cases xs with
    | nil => simp [joinBlocksAux, evalBlocks]
    | cons x xs =>
      cases xs with
      | nil => simp [joinBlocksAux, evalBlocks]
      | cons y ys => simp at h1
  | fuel + 1, xs, hlen => by
    unfold joinBlocksAux
    split_ifs with h1
    · cases xs with
      | nil => simp [evalBlocks]
      | cons x xs =>
        cases xs with
        | nil => simp [evalBlocks]
        | cons y ys => simp at h1
    · have hk_le : (xs.take (xs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_take, Nat.pow_succ] at *; omega
      have hdrop_le : (xs.drop (xs.length / 2)).length ≤ 2 ^ fuel := by
        rw [List.length_drop, Nat.pow_succ] at *; omega
      dsimp only
      simp only [nat_div_eq, nat_mul_eq, nat_add_eq, nat_shl_eq]
      rw [forceN_eq, forceN_eq, joinBlocksAux_eq S fuel _ hk_le, joinBlocksAux_eq S fuel _ hdrop_le, Nat.shiftLeft_eq]
      have htlen : (xs.take (xs.length / 2)).length = xs.length / 2 := List.length_take_of_le (Nat.div_le_self _ _)
      have hcat := evalBlocks_append S (xs.take (xs.length / 2)) (xs.drop (xs.length / 2))
      rw [List.take_append_drop, htlen] at hcat
      rw [hcat]
      ring


theorem joinBlocks_eq (S : ℕ) (xs : List ℕ) : joinBlocks S xs = evalBlocks S xs := by
  unfold joinBlocks
  apply joinBlocksAux_eq
  exact (lt_two_pow_log2_succ xs.length).le.trans (Nat.pow_le_pow_right (by decide) (by omega))


-- 2. extractXTree and unpackCycList soundness
def extractRef (S nMask word count : ℕ) : List ℕ :=
  (List.range count).map fun j => (word >>> (S * j)) &&& nMask


private lemma testBit_lt_of_lt_two_pow {x S b : ℕ} (hx : x < 2 ^ S) (hb : x.testBit b = true) : b < S := by
  by_contra hle
  have hge : S ≤ b := Nat.le_of_not_lt hle
  have hdiv : x / 2 ^ b = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hge))
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at hb


private lemma land_low_shift_land (word S half nMask j : ℕ) (hm : nMask < 2 ^ S) (hj : j < half) :
    ((word &&& (2 ^ (S * half) - 1)) >>> (S * j)) &&& nMask = (word >>> (S * j)) &&& nMask := by
  apply Nat.eq_of_testBit_eq
  intro b
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hnb : nMask.testBit b = true
  · have hbS : b < S := testBit_lt_of_lt_two_pow hm hnb
    have hlt : S * j + b < S * half := by
      have hle : S * j + S ≤ S * half := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left S hj
      omega
    simp [Nat.testBit_two_pow_sub_one, hlt, hnb]
  · simp [hnb]


private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (fun r => a + r) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append, List.map_singleton, List.append_assoc]


theorem extractXTreeAux_eq (S nMask : ℕ) (hm : nMask < 2 ^ S) :
    ∀ fuel count word, count ≤ 2 ^ fuel → extractXTreeAux S nMask (fuel + 1) word count = extractRef S nMask word count
  | 0, count, word, hc => by
    have h1 : count ≤ 1 := by simpa using hc
    unfold extractXTreeAux
    rcases (by omega : count = 0 ∨ count = 1) with rfl | rfl
    · simp [extractRef]
    · simp [extractRef, Nat.shiftRight_zero]
  | fuel + 1, count, word, hc => by
    unfold extractXTreeAux
    split_ifs with h0 h1
    · have hc0 : count = 0 := beq_iff_eq.mp h0
      subst hc0; simp [extractRef]
    · have hc1 : count = 1 := beq_iff_eq.mp h1
      subst hc1; simp [extractRef, Nat.shiftRight_zero]
    · have hne0 : count ≠ 0 := fun h => h0 (beq_iff_eq.mpr h)
      have hne1 : count ≠ 1 := fun h => h1 (beq_iff_eq.mpr h)
      have hgt1 : 1 < count := by omega
      have hhalf_le : count / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hc; omega
      have hrem_le : count - count / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at hc; omega
      dsimp only
      simp only [nat_div_eq, nat_mul_eq, nat_sub_eq, nat_shl_eq, nat_shr_eq, nat_land_eq_and]
      rw [strictN_eq, strictN_eq, strictN_eq, forceN_eq, forceN_eq, extractXTreeAux_eq S nMask hm fuel _ _ hhalf_le,
        extractXTreeAux_eq S nMask hm fuel _ _ hrem_le]
      have hsub : (1 <<< (S * (count / 2))) - 1 = 2 ^ (S * (count / 2)) - 1 := by
        simp [Nat.shiftLeft_eq]
      unfold extractRef
      conv_rhs => rw [show count = count / 2 + (count - count / 2) by omega, list_range_add]
      rw [List.map_append, List.map_map]
      congr 1
      · apply List.map_congr_left
        intro j hj
        rw [hsub]
        exact land_low_shift_land word S (count / 2) nMask j hm (List.mem_range.mp hj)
      · apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply]
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add, ← Nat.mul_add]


theorem extractXTree_eq (S nMask word count : ℕ) (hm : nMask < 2 ^ S) :
    extractXTree S nMask word count = extractRef S nMask word count := by
  unfold extractXTree
  rw [show Nat.log2 count + 2 = (Nat.log2 count + 1) + 1 by omega]
  exact extractXTreeAux_eq S nMask hm (Nat.log2 count + 1) count word (lt_two_pow_log2_succ count).le


theorem extractXTree_length (S nMask word count : ℕ) (hm : nMask < 2 ^ S) :
    (extractXTree S nMask word count).length = count := by
  simp [extractXTree_eq S nMask word count hm, extractRef]


theorem unpackCycList_length (S nMask h : ℕ) (hm : nMask < 2 ^ S) (ws : List ℕ) :
    (unpackCycList S nMask h ws).length = ws.length * h := by
  induction ws with
  | nil => simp [unpackCycList]
  | cons w ws ih =>
    simp [unpackCycList, extractXTree_length S nMask w h hm, ih, Nat.succ_mul, Nat.add_comm]


theorem unpackCycList_getD (S nMask h : ℕ) (hm : nMask < 2 ^ S) (ws : List ℕ) {l k : ℕ}
    (hl : l < ws.length) (hk : k < h) :
    (unpackCycList S nMask h ws).getD (l * h + k) 0 = (ws.getD l 0 >>> (S * k)) &&& nMask := by
  induction ws generalizing l with
  | nil => simp at hl
  | cons w ws ih =>
    have hex : extractXTree S nMask w h = extractRef S nMask w h := extractXTree_eq S nMask w h hm
    have hlen : (extractXTree S nMask w h).length = h := by simp [hex, extractRef]
    cases l with
    | zero =>
      simp only [unpackCycList, zero_mul, zero_add]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen]; exact hk),
        ← List.getD_eq_getElem?_getD, hex]
      simp [extractRef, List.getD_eq_getElem?_getD, hk]
    | succ l =>
      simp only [unpackCycList, Nat.succ_mul]
      rw [show l * h + h + k = h + (l * h + k) by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen]; omega),
        hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
      exact ih (by simpa using hl)


-- 3. ValidDims, linIdx, allCoords, takeChunks, buildSTree
def ValidDims : List ℕ → Prop
  | [] => True
  | d :: ds => (d = 2 ∨ d = 3 ∨ d = 4) ∧ ValidDims ds


def linIdx : List ℕ → List ℕ → ℕ
  | [], [] => 0
  | d :: ds, i :: rest => (i % d) * ds.prod + linIdx ds rest
  | _, _ => 0


def allCoords : List ℕ → List (List ℕ)
  | [] => [[]]
  | d :: ds => (List.range d).flatMap fun i => (allCoords ds).map (i :: ·)


def cycAdd : List ℕ → List ℕ → List ℕ → List ℕ
  | [], _, _ => []
  | d :: ds, a :: as, b :: bs => ((a + b) % d) :: cycAdd ds as bs
  | _, _, _ => []


lemma prod_pos_of_valid {ds : List ℕ} (hv : ValidDims ds) : 0 < ds.prod := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    obtain ⟨hd, hds⟩ := hv
    have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> omega
    simpa [List.prod_cons] using Nat.mul_pos hd0 (ih hds)


lemma linIdx_lt {ds : List ℕ} (hv : ValidDims ds) : ∀ idx, idx.length = ds.length → linIdx ds idx < ds.prod := by
  induction ds with
  | nil =>
    intro idx _
    cases idx <;> simp [linIdx]
  | cons d ds ih =>
    intro idx hlen
    cases idx with
    | nil => simp at hlen
    | cons i rest =>
      obtain ⟨hd, hds⟩ := hv
      have hd0 : 0 < d := by rcases hd with rfl | rfl | rfl <;> omega
      have h1 : i % d < d := Nat.mod_lt _ hd0
      have h2 : linIdx ds rest < ds.prod := ih hds rest (by simpa using hlen)
      simp only [linIdx, List.prod_cons]
      nlinarith only [h1, h2]


theorem takeChunks_length (h c : ℕ) (xs : List ℕ) : (takeChunks h c xs).length = c := by
  induction c generalizing xs with
  | zero => simp [takeChunks]
  | succ c ih => simp [takeChunks, ih]


theorem takeChunks_getD (h c : ℕ) (xs : List ℕ) {r : ℕ} (hr : r < c) :
    (takeChunks h c xs).getD r [] = (xs.drop (r * h)).take h := by
  induction c generalizing xs r with
  | zero => omega
  | succ c ih =>
    cases r with
    | zero => simp [takeChunks]
    | succ r =>
      simp only [takeChunks, List.getD_cons_succ, Nat.succ_mul]
      rw [ih (xs.drop h) (by omega), List.drop_drop, Nat.add_comm h (r * h)]


theorem takeChunks_getD_length (h c : ℕ) (xs : List ℕ) (hlen : xs.length = c * h) {r : ℕ} (hr : r < c) :
    ((takeChunks h c xs).getD r []).length = h := by
  rw [takeChunks_getD h c xs hr, List.length_take, List.length_drop, hlen]
  have h1 : r * h + h ≤ c * h := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right h hr
  omega


theorem takeChunks_getD_getD (h c : ℕ) (xs : List ℕ) {r t : ℕ} (hr : r < c) (ht : t < h) :
    ((takeChunks h c xs).getD r []).getD t 0 = xs.getD (r * h + t) 0 := by
  rw [takeChunks_getD h c xs hr]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ht, ite_eq_left, List.getElem?_drop]


private lemma list_getD_take_eq {α : Type} (xs : List α) (d : α) (k j : ℕ) (hj : j < k) :
    (xs.take k).getD j d = xs.getD j d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ite_eq_left]


private lemma list_getD_drop_eq {α : Type} (xs : List α) (d : α) (k j : ℕ) :
    (xs.drop k).getD j d = xs.getD (k + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]


theorem buildSTree_shape (S : ℕ) : ∀ {ds : List ℕ} {chunks : List (List ℕ)},
    ValidDims ds → chunks.length = ds.prod → HasShape ds (buildSTree S ds chunks)
  | [], chunks, _, hlen => by
    simp only [List.prod_nil] at hlen
    cases chunks with
    | nil => simp at hlen
    | cons c rest =>
      cases rest with
      | nil => exact HasShape.leaf _
      | cons _ _ => simp at hlen
  | d :: ds, chunks, hv, hlen => by
    obtain ⟨hd, hds⟩ := hv
    have hp : chunks.length = d * ds.prod := by simpa [List.prod_cons] using hlen
    rcases hd with rfl | rfl | rfl
    · have hk : chunks.length / 2 = ds.prod := by omega
      simp only [buildSTree, nat_div_eq, hk]
      apply HasShape.n2
      · exact buildSTree_shape S hds (by rw [List.length_take, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_drop]; omega)
    · have hk : chunks.length / 3 = ds.prod := by omega
      simp only [buildSTree, nat_div_eq, nat_mul_eq, hk]
      apply HasShape.n3
      · exact buildSTree_shape S hds (by rw [List.length_take, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_drop]; omega)
    · have hk : chunks.length / 4 = ds.prod := by omega
      simp only [buildSTree, nat_div_eq, nat_mul_eq, hk]
      apply HasShape.n4
      · exact buildSTree_shape S hds (by rw [List.length_take, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)])
      · exact buildSTree_shape S hds (by rw [List.length_drop]; omega)


theorem buildSTree_coeff (S : ℕ) : ∀ {ds : List ℕ} {chunks : List (List ℕ)} {idx : List ℕ},
    ValidDims ds → chunks.length = ds.prod → idx.length = ds.length →
    coeff (buildSTree S ds chunks) idx = (joinBlocks S (chunks.getD (linIdx ds idx) []) : ℤ)
  | [], chunks, idx, _, hlen, hilen => by
    cases idx with
    | cons _ _ => simp at hilen
    | nil =>
      simp only [List.prod_nil] at hlen
      cases chunks with
      | nil => simp at hlen
      | cons c rest =>
        cases rest with
        | nil => simp [buildSTree, coeff, linIdx, SignedNat.toInt]
        | cons _ _ => simp at hlen
  | d :: ds, chunks, idx, hv, hlen, hilen => by
    cases idx with
    | nil => simp at hilen
    | cons i rest =>
      obtain ⟨hd, hds⟩ := hv
      have hrlen : rest.length = ds.length := by simpa using hilen
      have hp : chunks.length = d * ds.prod := by simpa [List.prod_cons] using hlen
      have hlin : linIdx ds rest < ds.prod := linIdx_lt hds rest hrlen
      rcases hd with rfl | rfl | rfl
      · have hk : chunks.length / 2 = ds.prod := by omega
        simp only [buildSTree, nat_div_eq, hk, coeff, linIdx]
        by_cases hm : i % 2 = 0
        · rw [ite_eq_left hm, buildSTree_coeff S hds (by rw [List.length_take, Nat.min_eq_left (by omega)]) hrlen]
          rw [hm, zero_mul, zero_add, list_getD_take_eq _ _ _ _ hlin]
        · have hm1 : i % 2 = 1 := by omega
          rw [ite_eq_right hm, buildSTree_coeff S hds (by rw [List.length_drop]; omega) hrlen]
          rw [hm1, one_mul, list_getD_drop_eq]
      · have hk : chunks.length / 3 = ds.prod := by omega
        simp only [buildSTree, nat_div_eq, nat_mul_eq, hk, coeff, linIdx]
        by_cases hm0 : i % 3 = 0
        · rw [ite_eq_left hm0, buildSTree_coeff S hds (by rw [List.length_take, Nat.min_eq_left (by omega)]) hrlen]
          rw [hm0, zero_mul, zero_add, list_getD_take_eq _ _ _ _ hlin]
        · by_cases hm1 : i % 3 = 1
          · rw [ite_eq_right hm0, ite_eq_left hm1, buildSTree_coeff S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]) hrlen]
            rw [hm1, one_mul, list_getD_take_eq _ _ _ _ hlin, list_getD_drop_eq]
          · have hm2 : i % 3 = 2 := by omega
            rw [ite_eq_right hm0, ite_eq_right hm1, buildSTree_coeff S hds (by rw [List.length_drop]; omega) hrlen]
            rw [hm2, list_getD_drop_eq, Nat.mul_comm 2]
      · have hk : chunks.length / 4 = ds.prod := by omega
        simp only [buildSTree, nat_div_eq, nat_mul_eq, hk, coeff, linIdx]
        by_cases hm0 : i % 4 = 0
        · rw [ite_eq_left hm0, buildSTree_coeff S hds (by rw [List.length_take, Nat.min_eq_left (by omega)]) hrlen]
          rw [hm0, zero_mul, zero_add, list_getD_take_eq _ _ _ _ hlin]
        · by_cases hm1 : i % 4 = 1
          · rw [ite_eq_right hm0, ite_eq_left hm1, buildSTree_coeff S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]) hrlen]
            rw [hm1, one_mul, list_getD_take_eq _ _ _ _ hlin, list_getD_drop_eq]
          · by_cases hm2 : i % 4 = 2
            · rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2, buildSTree_coeff S hds (by rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]) hrlen]
              rw [hm2, list_getD_take_eq _ _ _ _ hlin, list_getD_drop_eq, Nat.mul_comm 2]
            · have hm3 : i % 4 = 3 := by omega
              rw [ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2, buildSTree_coeff S hds (by rw [List.length_drop]; omega) hrlen]
              rw [hm3, list_getD_drop_eq, Nat.mul_comm 3]


lemma SignedNat.mag_of_toInt_nonneg (s : SignedNat) (h : 0 ≤ s.toInt) : (s.mag : ℤ) = s.toInt := by
  cases hb : s.neg with
  | false => simp [SignedNat.toInt, hb]
  | true =>
    simp [SignedNat.toInt, hb] at h
    have hm : s.mag = 0 := by omega
    simp [SignedNat.toInt, hb, hm]


lemma cycConv_nonneg (f g : List ℕ → ℤ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    ∀ ds cs, 0 ≤ cycConv ds f g cs
  | [], [] => mul_nonneg (hf _) (hg _)
  | [], _ :: _ => le_rfl
  | d :: ds, [] => le_rfl
  | d :: ds, c :: cs => by
    unfold cycConv
    apply Finset.sum_nonneg
    intro a _
    apply Finset.sum_nonneg
    intro b _
    split_ifs
    · exact cycConv_nonneg _ _ (fun _ => hf _) (fun _ => hg _) ds cs
    · exact le_rfl


lemma allCoords_length (ds : List ℕ) : (allCoords ds).length = ds.prod := by
  induction ds with
  | nil => simp [allCoords]
  | cons d ds ih =>
    simp only [allCoords, List.length_flatMap, List.length_map, ih, List.map_const',
      List.sum_replicate, List.length_range, smul_eq_mul, List.prod_cons]


lemma mem_allCoords_iff {ds idx : List ℕ} :
    idx ∈ allCoords ds ↔ idx.length = ds.length ∧ ∀ t, t < ds.length → idx.getD t 0 < ds.getD t 0 := by
  induction ds generalizing idx with
  | nil =>
    cases idx with
    | nil => simp [allCoords]
    | cons _ _ => simp [allCoords]
  | cons d ds ih =>
    cases idx with
    | nil => simp [allCoords]
    | cons a rest =>
      simp only [allCoords, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq]
      constructor
      · rintro ⟨i, hi, rest', hmem, rfl, rfl⟩
        obtain ⟨hl, hb⟩ := (ih (idx := rest')).mp hmem
        refine ⟨by simp [hl], fun t ht => ?_⟩
        cases t with
        | zero => simpa using hi
        | succ t => exact hb t (by simpa using ht)
      · rintro ⟨hl, hb⟩
        have ha : a < d := hb 0 (by simp)
        have hrest : rest ∈ allCoords ds := (ih (idx := rest)).mpr ⟨by simpa using hl, fun t ht => hb (t + 1) (by simpa using ht)⟩
        exact ⟨a, ha, rest, hrest, rfl, rfl⟩


private lemma flatMap_constLen_getD {α β : Type} (g : α → List β) (m : ℕ) (dflt : β) (a0 : α) :
    ∀ (xs : List α), (∀ a ∈ xs, (g a).length = m) →
    ∀ (q r : ℕ), q < xs.length → r < m →
    (xs.flatMap g).getD (q * m + r) dflt = (g (xs.getD q a0)).getD r dflt
  | [], _, q, _, hq, _ => by simp at hq
  | x :: xs, hm, 0, r, _, hr => by
    have hgx : (g x).length = m := hm x (by simp)
    rw [zero_mul, zero_add]
    simp [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hgx]; exact hr)]
  | x :: xs, hm, q + 1, r, hq, hr => by
    have hgx : (g x).length = m := hm x (by simp)
    have hrec := flatMap_constLen_getD g m dflt a0 xs (fun a ha => hm a (by simp [ha])) q r (by simpa using hq) hr
    simp only [List.flatMap_cons, Nat.succ_mul, List.getD_eq_getElem?_getD]
    rw [show q * m + m + r = m + (q * m + r) by omega,
      List.getElem?_append_right (by rw [hgx]; omega), hgx, Nat.add_sub_cancel_left]
    rw [← List.getD_eq_getElem?_getD, hrec]
    simp [List.getD_eq_getElem?_getD]


lemma allCoords_getD_step (d : ℕ) (ds : List ℕ) (_hd : 0 < d) (hp : 0 < ds.prod)
    {l : ℕ} (hl : l < d * ds.prod) :
    (allCoords (d :: ds)).getD l [] = (l / ds.prod) :: (allCoords ds).getD (l % ds.prod) [] := by
  have hq : l / ds.prod < d := (Nat.div_lt_iff_lt_mul hp).mpr hl
  have hr : l % ds.prod < ds.prod := Nat.mod_lt l hp
  have hhm : ∀ i ∈ List.range d, ((allCoords ds).map (i :: ·)).length = ds.prod := fun i _ => by
    simp [allCoords_length]
  have hge := flatMap_constLen_getD (fun i => (allCoords ds).map (i :: ·)) ds.prod [] 0 (List.range d) hhm (l / ds.prod) (l % ds.prod) (by simpa using hq) hr
  rw [Nat.div_add_mod' l ds.prod] at hge
  rw [allCoords, hge]
  have hrng : (List.range d).getD (l / ds.prod) 0 = l / ds.prod := by
    simp [List.getD_eq_getElem?_getD, hq]
  rw [hrng]
  have hlt2 : l % ds.prod < (allCoords ds).length := by rw [allCoords_length]; exact hr
  simp [List.getD_eq_getElem?_getD, hlt2]


lemma allCoords_getD_mem {ds : List ℕ} {l : ℕ} (hl : l < ds.prod) :
    (allCoords ds).getD l [] ∈ allCoords ds := by
  rw [List.getD_eq_getElem?_getD]
  have hlt : l < (allCoords ds).length := by rw [allCoords_length]; exact hl
  simp [hlt, List.getElem_mem]


lemma linIdx_allCoords_getD {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    ∀ {l : ℕ}, l < ds.prod → linIdx ds ((allCoords ds).getD l []) = l := by
  induction ds with
  | nil =>
    intro l hl
    have : l = 0 := by simpa using hl
    subst this; simp [allCoords, linIdx]
  | cons d ds ih =>
    intro l hl
    have hd0 : 0 < d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hp : 0 < ds.prod := List.prod_pos hds
    have hl' : l < d * ds.prod := by simpa [List.prod_cons] using hl
    rw [allCoords_getD_step d ds hd0 hp hl', linIdx]
    have hq : l / ds.prod < d := (Nat.div_lt_iff_lt_mul hp).mpr hl'
    rw [Nat.mod_eq_of_lt hq, ih hds (Nat.mod_lt l hp), Nat.div_add_mod']


lemma linIdx_lt_of_mem_allCoords {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    ∀ {x : List ℕ}, x ∈ allCoords ds → linIdx ds x < ds.prod := by
  induction ds with
  | nil =>
    intro x hx
    have : x = [] := by simpa [allCoords] using hx
    subst this; simp [linIdx]
  | cons d ds ih =>
    intro x hx
    have hd0 := hpos d (by simp)
    have hds : ∀ u ∈ ds, 0 < u := fun u hu => hpos u (by simp [hu])
    cases x with
    | nil => simp [allCoords] at hx
    | cons a rest =>
      obtain ⟨hl, hb⟩ := mem_allCoords_iff.mp hx
      have ha : a < d := by simpa using hb 0 (by simp)
      have hr : rest ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hb (t + 1) (by simpa using ht)⟩
      have h1 : a % d < d := Nat.mod_lt _ hd0
      have h2 := ih hds hr
      simp only [linIdx, List.prod_cons]
      nlinarith only [h1, h2]


lemma allCoords_getD_linIdx {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    ∀ {x : List ℕ}, x ∈ allCoords ds → (allCoords ds).getD (linIdx ds x) [] = x := by
  induction ds with
  | nil =>
    intro x hx
    have : x = [] := by simpa [allCoords] using hx
    subst this; simp [allCoords, linIdx]
  | cons d ds ih =>
    intro x hx
    have hd0 : 0 < d := hpos d (by simp)
    have hds : ∀ x ∈ ds, 0 < x := fun x hx => hpos x (by simp [hx])
    have hp : 0 < ds.prod := List.prod_pos hds
    cases x with
    | nil => simp [allCoords] at hx
    | cons a rest =>
      obtain ⟨hl, hb⟩ := mem_allCoords_iff.mp hx
      have ha : a < d := by simpa using hb 0 (by simp)
      have hr : rest ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hb (t + 1) (by simpa using ht)⟩
      have hlin : linIdx ds rest < ds.prod := linIdx_lt_of_mem_allCoords hds hr
      have hlt : a * ds.prod + linIdx ds rest < d * ds.prod := by nlinarith only [ha, hlin]
      simp only [linIdx, Nat.mod_eq_of_lt ha]
      rw [allCoords_getD_step d ds hd0 hp hlt]
      have hdiv : (a * ds.prod + linIdx ds rest) / ds.prod = a := by
        rw [add_comm (a * ds.prod), Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hlin, zero_add]
      have hmod : (a * ds.prod + linIdx ds rest) % ds.prod = linIdx ds rest := by
        rw [Nat.mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hlin]
      rw [hdiv, hmod, ih hds hr]


lemma allCoords_nodup : ∀ ds : List ℕ, (allCoords ds).Nodup
  | [] => by simp [allCoords]
  | d :: ds => by
    rw [allCoords]
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => (allCoords_nodup ds).map List.cons_injective, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [Function.onFun, List.getElem_range]
    apply List.disjoint_left.mpr
    intro xs hx hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨r1, _, rfl⟩
    rcases hy with ⟨r2, _, heq⟩
    injection heq with h0
    exact (Nat.ne_of_lt hij) h0.symm


lemma ValidDims_pos {ds : List ℕ} (hv : ValidDims ds) : ∀ d ∈ ds, 0 < d := by
  induction ds with
  | nil => intro d hd; simp at hd
  | cons x xs ih =>
    intro d hd
    simp only [List.mem_cons] at hd
    rcases hd with rfl | hx
    · rcases hv.1 with rfl | rfl | rfl <;> omega
    · exact ih hv.2 d hx


lemma ValidDims_append_two {ds : List ℕ} (hv : ValidDims ds) : ValidDims (ds ++ [2]) := by
  induction ds with
  | nil => simp [ValidDims]
  | cons _ _ ih => exact ⟨hv.1, ih hv.2⟩


lemma linIdx_append_bit {ds : List ℕ} (hv : ValidDims ds) {z : List ℕ} (hz : z ∈ allCoords ds) {b : ℕ} (hb : b < 2) :
    linIdx (ds ++ [2]) (z ++ [b]) = 2 * linIdx ds z + b := by
  induction ds generalizing z with
  | nil =>
    have : z = [] := by simpa [allCoords] using hz
    subst this; simp [linIdx, Nat.mod_eq_of_lt hb]
  | cons d ds ih =>
    cases z with
    | nil => simp [allCoords] at hz
    | cons a rest =>
      obtain ⟨hl, hbd⟩ := mem_allCoords_iff.mp hz
      have hr : rest ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hbd (t + 1) (by simpa using ht)⟩
      simp only [List.cons_append, linIdx, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        ih hv.2 hr]
      ring


lemma linIdx_append_nat {ds : List ℕ} {z : List ℕ} (hz : z ∈ allCoords ds) {m M : ℕ} (hm : m < M) :
    linIdx (ds ++ [M]) (z ++ [m]) = M * linIdx ds z + m := by
  induction ds generalizing z with
  | nil =>
    have : z = [] := by simpa [allCoords] using hz
    subst this; simp [linIdx, Nat.mod_eq_of_lt hm]
  | cons d ds ih =>
    cases z with
    | nil => simp [allCoords] at hz
    | cons a rest =>
      obtain ⟨hl, hbd⟩ := mem_allCoords_iff.mp hz
      have hr : rest ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hbd (t + 1) (by simpa using ht)⟩
      simp only [List.cons_append, linIdx, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        ih hr]
      ring


lemma cycAdd_mem_allCoords {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) {x y : List ℕ}
    (hx : x ∈ allCoords ds) (hy : y ∈ allCoords ds) :
    cycAdd ds x y ∈ allCoords ds := by
  induction ds generalizing x y with
  | nil =>
    have hx0 : x = [] := by simpa [allCoords] using hx
    have hy0 : y = [] := by simpa [allCoords] using hy
    subst hx0; subst hy0; simp [cycAdd, allCoords]
  | cons d ds ih =>
    cases x with
    | nil => simp [allCoords] at hx
    | cons a as =>
      cases y with
      | nil => simp [allCoords] at hy
      | cons b bs =>
        have hd0 := hpos d (by simp)
        have hds : ∀ u ∈ ds, 0 < u := fun u hu => hpos u (by simp [hu])
        have hax := mem_allCoords_iff.mp hx
        have hby := mem_allCoords_iff.mp hy
        have has : as ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hax.1, fun t ht => hax.2 (t + 1) (by simpa using ht)⟩
        have hbs : bs ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hby.1, fun t ht => hby.2 (t + 1) (by simpa using ht)⟩
        have hrec := ih hds has hbs
        obtain ⟨hrl, hrb⟩ := mem_allCoords_iff.mp hrec
        refine mem_allCoords_iff.mpr ⟨by simp [cycAdd, hrl], fun t ht => ?_⟩
        cases t with
        | zero => simp only [cycAdd, List.getD_cons_zero]; exact Nat.mod_lt _ hd0
        | succ t => simp only [cycAdd, List.getD_cons_succ]; exact hrb t (by simpa using ht)


-- 4. cycConv decomposition on ds ++ [2] and unwrapLeaves soundness
private lemma list_sum_flatMap_map {α β M : Type} [AddCommMonoid M] (xs : List α) (g : α → List β) (f : β → M) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]


private lemma list_sum_comm {α β M : Type} [AddCommMonoid M] (xs : List α) (ys : List β) (F : α → β → M) :
    (xs.map fun a => (ys.map fun b => F a b).sum).sum =
      (ys.map fun b => (xs.map fun a => F a b).sum).sum := by
  induction xs with
  | nil =>
    induction ys with
    | nil => simp
    | cons y ys _ => simp [List.map_cons, List.sum_cons]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ihy]
      exact add_add_add_comm _ _ _ _


private lemma list_sum_add {α M : Type} [AddCommMonoid M] (xs : List α) (f g : α → M) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun x => f x + g x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ← ih]
    exact add_add_add_comm _ _ _ _


private lemma list_sum_map_zero {α M : Type} [AddCommMonoid M] (xs : List α) (f : α → M) (h : ∀ x ∈ xs, f x = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]


private lemma sum_range_eq_list_sum {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∑ a ∈ Finset.range n, f a) = ((List.range n).map f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]


lemma list_sum_eq_finset_sum_getD {α M : Type} [AddCommMonoid M] (dflt : α) (xs : List α) (f : α → M) :
    (xs.map f).sum = ∑ l ∈ Finset.range xs.length, f (xs.getD l dflt) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih]
    rw [add_comm]


theorem cycConv_split_tail (f g : List ℕ → ℤ) :
    ∀ ds z b, z ∈ allCoords ds → b < 2 →
    cycConv (ds ++ [2]) f g (z ++ [b]) =
      ((allCoords ds).map fun x => ((allCoords ds).map fun y =>
        if cycAdd ds x y = z then
          f (x ++ [0]) * g (y ++ [b]) + f (x ++ [1]) * g (y ++ [1 - b])
        else 0).sum).sum
  | [], z, b, hz, hb => by
    have hz0 : z = [] := by simpa [allCoords] using hz
    subst hz0
    simp only [List.nil_append, allCoords, cycAdd, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, ite_pos]
    unfold cycConv
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
      simp [Finset.sum_range_succ, cycConv]
  | d :: ds, z, b, hz, hb => by
    cases z with
    | nil => simp [allCoords] at hz
    | cons c cs =>
      obtain ⟨hl, hbd⟩ := mem_allCoords_iff.mp hz
      have hc : c < d := by simpa using hbd 0 (by simp)
      have hcs : cs ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hbd (t + 1) (by simpa using ht)⟩
      simp only [List.cons_append, cycConv, sum_range_eq_list_sum]
      conv_rhs =>
        rw [allCoords, list_sum_flatMap_map]
        simp only [List.map_map, Function.comp_def]
      symm
      calc
        ((List.range d).map fun a => ((allCoords ds).map fun x =>
          ((allCoords (d :: ds)).map fun y =>
            if cycAdd (d :: ds) (a :: x) y = c :: cs then
              f (a :: (x ++ [0])) * g (y ++ [b]) + f (a :: (x ++ [1])) * g (y ++ [1 - b])
            else 0).sum).sum).sum
          = ((List.range d).map fun a => ((allCoords ds).map fun x =>
              ((List.range d).map fun b0 => ((allCoords ds).map fun y =>
                if cycAdd (d :: ds) (a :: x) (b0 :: y) = c :: cs then
                  f (a :: (x ++ [0])) * g (b0 :: (y ++ [b])) + f (a :: (x ++ [1])) * g (b0 :: (y ++ [1 - b]))
                else 0).sum).sum).sum).sum := by
              congr 1; apply List.map_congr_left; intro a _
              congr 1; apply List.map_congr_left; intro x _
              rw [allCoords, list_sum_flatMap_map]
              simp only [List.map_map, Function.comp_def, List.cons_append]
        _ = ((List.range d).map fun a => ((List.range d).map fun b0 =>
              ((allCoords ds).map fun x => ((allCoords ds).map fun y =>
                if (a + b0) % d = c % d ∧ cycAdd ds x y = cs then
                  f (a :: (x ++ [0])) * g (b0 :: (y ++ [b])) + f (a :: (x ++ [1])) * g (b0 :: (y ++ [1 - b]))
                else 0).sum).sum).sum).sum := by
              congr 1; apply List.map_congr_left; intro a _
              rw [list_sum_comm (allCoords ds) (List.range d)]
              congr 1; apply List.map_congr_left; intro b0 _
              congr 1; apply List.map_congr_left; intro x _
              congr 1; apply List.map_congr_left; intro y _
              simp [cycAdd, Nat.mod_eq_of_lt hc]
        _ = ((List.range d).map fun a => ((List.range d).map fun b0 =>
              if (a + b0) % d = c % d then
                cycConv (ds ++ [2]) (fun xs => f (a :: xs)) (fun ys => g (b0 :: ys)) (cs ++ [b])
              else 0).sum).sum := by
              congr 1; apply List.map_congr_left; intro a _
              congr 1; apply List.map_congr_left; intro b0 _
              by_cases hm : (a + b0) % d = c % d
              · rw [ite_pos hm, cycConv_split_tail (fun xs => f (a :: xs)) (fun ys => g (b0 :: ys)) ds cs b hcs hb]
                simp [hm]
              · rw [ite_neg hm]
                apply list_sum_map_zero; intro x _
                apply list_sum_map_zero; intro y _
                simp [hm]


private lemma unwrapLeaves_n2_eq (sh mk : ℕ) {ds : List ℕ} {a0 a1 : STree} (h0 : HasShape (ds ++ [2]) a0) :
    unwrapLeaves sh mk (.n2 a0 a1) = unwrapLeaves sh mk a0 ++ unwrapLeaves sh mk a1 := by
  generalize heq : ds ++ [2] = L at h0
  cases h0 with
  | leaf => simp at heq
  | _ => rfl


theorem unwrapLeaves_length (sh mk : ℕ) : ∀ {ds : List ℕ} {t : STree},
    ValidDims ds → HasShape (ds ++ [2]) t → (unwrapLeaves sh mk t).length = 2 * ds.prod
  | [], t, _, hs => by
    simp only [List.nil_append] at hs
    cases hs with
    | n2 h0 h1 =>
      cases h0; cases h1
      simp [unwrapLeaves, wrapCyc2]
  | d :: ds, t, hv, hs => by
    obtain ⟨hd, hds⟩ := hv
    simp only [List.cons_append] at hs
    rcases hd with rfl | rfl | rfl
    · cases hs with
      | n2 h0 h1 =>
        rw [unwrapLeaves_n2_eq sh mk h0, List.length_append,
          unwrapLeaves_length sh mk hds h0, unwrapLeaves_length sh mk hds h1, List.prod_cons]
        ring
    · cases hs with
      | n3 h0 h1 h2 =>
        simp only [unwrapLeaves, List.length_append,
          unwrapLeaves_length sh mk hds h0, unwrapLeaves_length sh mk hds h1, unwrapLeaves_length sh mk hds h2, List.prod_cons]
        ring
    · cases hs with
      | n4 h0 h1 h2 h3 =>
        simp only [unwrapLeaves, List.length_append,
          unwrapLeaves_length sh mk hds h0, unwrapLeaves_length sh mk hds h1,
          unwrapLeaves_length sh mk hds h2, unwrapLeaves_length sh mk hds h3, List.prod_cons]
        ring


private lemma getD_append_idx {α : Type} (xs ys : List α) (d : α) (j : ℕ) :
    (xs ++ ys).getD j d = if j < xs.length then xs.getD j d else ys.getD (j - xs.length) d := by
  by_cases hj : j < xs.length
  · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hj)]


theorem unwrapLeaves_getD (sh mk : ℕ) : ∀ {ds : List ℕ} {t : STree},
    ValidDims ds → HasShape (ds ++ [2]) t →
    (∀ idx, idx.length = ds.length + 1 → 0 ≤ coeff t idx) →
    ∀ z b, z ∈ allCoords ds → b < 2 →
    (unwrapLeaves sh mk t).getD (2 * linIdx ds z + b) 0 =
      ((coeff t (z ++ [b])).toNat &&& mk) + ((coeff t (z ++ [1 - b])).toNat >>> sh)
  | [], t, _, hs, hnn, z, b, hz, hb => by
    have hz0 : z = [] := by simpa [allCoords] using hz
    subst hz0
    simp only [List.nil_append] at hs
    cases hs with
    | n2 h0 h1 =>
      cases h0 with | leaf q0 =>
      cases h1 with | leaf q1 =>
      have hq0 : 0 ≤ q0.toInt := by simpa [coeff] using hnn [0] (by decide)
      have hq1 : 0 ≤ q1.toInt := by simpa [coeff] using hnn [1] (by decide)
      have m0 : (coeff (.n2 (.leaf q0) (.leaf q1)) [0]).toNat = q0.mag := by
        simp [coeff, ← SignedNat.mag_of_toInt_nonneg q0 hq0]
      have m1 : (coeff (.n2 (.leaf q0) (.leaf q1)) [1]).toNat = q1.mag := by
        simp [coeff, ← SignedNat.mag_of_toInt_nonneg q1 hq1]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp [unwrapLeaves, wrapCyc2, linIdx, m0, m1]
  | d :: ds, t, hv, hs, hnn, z, b, hz, hb => by
    cases z with
    | nil => simp [allCoords] at hz
    | cons i rest =>
      obtain ⟨hd, hds⟩ := hv
      obtain ⟨hl, hbd⟩ := mem_allCoords_iff.mp hz
      have hi : i < d := by simpa using hbd 0 (by simp)
      have hr : rest ∈ allCoords ds := mem_allCoords_iff.mpr ⟨by simpa using hl, fun t ht => hbd (t + 1) (by simpa using ht)⟩
      have hrlen : rest.length = ds.length := (mem_allCoords_iff.mp hr).1
      have hlin : linIdx ds rest < ds.prod := linIdx_lt hds rest hrlen
      have hidx_lt : 2 * linIdx ds rest + b < 2 * ds.prod := by omega
      simp only [List.cons_append] at hs
      simp only [linIdx, Nat.mod_eq_of_lt hi, List.cons_append]
      rcases hd with rfl | rfl | rfl
      · cases hs with
        | n2 h0 h1 =>
          have l0 := unwrapLeaves_length sh mk hds h0
          rw [unwrapLeaves_n2_eq sh mk h0, getD_append_idx, l0]
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · rw [ite_pos (by omega)]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h0 (fun idx hidx => hnn (0 :: idx) (by simp [hidx])) rest b hr hb
          · rw [ite_neg (by omega), show 2 * (1 * ds.prod + linIdx ds rest) + b - 2 * ds.prod = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h1 (fun idx hidx => hnn (1 :: idx) (by simp [hidx])) rest b hr hb
      · cases hs with
        | n3 h0 h1 h2 =>
          have l0 := unwrapLeaves_length sh mk hds h0
          have l1 := unwrapLeaves_length sh mk hds h1
          simp only [unwrapLeaves]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
          · rw [getD_append_idx, ite_pos (by rw [List.length_append, l0, l1]; omega), getD_append_idx, ite_pos (by rw [l0]; omega)]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h0 (fun idx hidx => hnn (0 :: idx) (by simp [hidx])) rest b hr hb
          · rw [getD_append_idx, ite_pos (by rw [List.length_append, l0, l1]; omega), getD_append_idx, ite_neg (by rw [l0]; omega), l0]
            rw [show 2 * (1 * ds.prod + linIdx ds rest) + b - 2 * ds.prod = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h1 (fun idx hidx => hnn (1 :: idx) (by simp [hidx])) rest b hr hb
          · rw [getD_append_idx, ite_neg (by rw [List.length_append, l0, l1]; omega), List.length_append, l0, l1]
            rw [show 2 * (2 * ds.prod + linIdx ds rest) + b - (2 * ds.prod + 2 * ds.prod) = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h2 (fun idx hidx => hnn (2 :: idx) (by simp [hidx])) rest b hr hb
      · cases hs with
        | n4 h0 h1 h2 h3 =>
          have l0 := unwrapLeaves_length sh mk hds h0
          have l1 := unwrapLeaves_length sh mk hds h1
          have l2 := unwrapLeaves_length sh mk hds h2
          simp only [unwrapLeaves]
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
          · rw [getD_append_idx, ite_pos (by simp [List.length_append, l0, l1, l2]; omega)]
            rw [getD_append_idx, ite_pos (by simp [List.length_append, l0, l1]; omega)]
            rw [getD_append_idx, ite_pos (by rw [l0]; omega)]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h0 (fun idx hidx => hnn (0 :: idx) (by simp [hidx])) rest b hr hb
          · rw [getD_append_idx, ite_pos (by simp [List.length_append, l0, l1, l2]; omega)]
            rw [getD_append_idx, ite_pos (by simp [List.length_append, l0, l1]; omega)]
            rw [getD_append_idx, ite_neg (by rw [l0]; omega), l0]
            rw [show 2 * (1 * ds.prod + linIdx ds rest) + b - 2 * ds.prod = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h1 (fun idx hidx => hnn (1 :: idx) (by simp [hidx])) rest b hr hb
          · rw [getD_append_idx, ite_pos (by simp [List.length_append, l0, l1, l2]; omega)]
            rw [getD_append_idx, ite_neg (by simp [List.length_append, l0, l1]; omega), List.length_append, l0, l1]
            rw [show 2 * (2 * ds.prod + linIdx ds rest) + b - (2 * ds.prod + 2 * ds.prod) = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h2 (fun idx hidx => hnn (2 :: idx) (by simp [hidx])) rest b hr hb
          · rw [getD_append_idx, ite_neg (by simp [List.length_append, l0, l1, l2]; omega), List.length_append, List.length_append, l0, l1, l2]
            rw [show 2 * (3 * ds.prod + linIdx ds rest) + b - (2 * ds.prod + 2 * ds.prod + 2 * ds.prod) = 2 * linIdx ds rest + b by omega]
            simpa [coeff] using unwrapLeaves_getD sh mk hds h3 (fun idx hidx => hnn (3 :: idx) (by simp [hidx])) rest b hr hb


-- 5. runStep and runStepSq polynomial convolution soundness
noncomputable def leafPoly (h : ℕ) (v : List ℕ) (l : ℕ) : Polynomial ℕ :=
  ∑ r ∈ Finset.range h, Polynomial.C (v.getD (l * h + r) 0) * Polynomial.X ^ r


theorem leafPoly_eval (S h : ℕ) (v : List ℕ) (l : ℕ) :
    (leafPoly h v l).eval (2 ^ S) = ∑ r ∈ Finset.range h, v.getD (l * h + r) 0 * 2 ^ (S * r) := by
  simp only [leafPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]


theorem leafPoly_mul_coeff (h : ℕ) (vL vR : List ℕ) (l1 l2 m : ℕ) :
    (leafPoly h vL l1 * leafPoly h vR l2).coeff m =
      ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
        if r + s = m then vL.getD (l1 * h + r) 0 * vR.getD (l2 * h + s) 0 else 0 := by
  unfold leafPoly
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl; intro r _
  apply Finset.sum_congr rfl; intro s _
  rw [show (Polynomial.C (vL.getD (l1 * h + r) 0) * Polynomial.X ^ r) *
      (Polynomial.C (vR.getD (l2 * h + s) 0) * Polynomial.X ^ s) =
      Polynomial.C (vL.getD (l1 * h + r) 0 * vR.getD (l2 * h + s) 0) * Polynomial.X ^ (r + s) by
    rw [Polynomial.C_mul, pow_add]; ring]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hm : r + s = m <;> simp [hm, Ne.symm]


theorem leafPoly_mul_coeff_ge (h : ℕ) (vL vR : List ℕ) (l1 l2 m : ℕ) (hm : 2 * h ≤ m) :
    (leafPoly h vL l1 * leafPoly h vR l2).coeff m = 0 := by
  rw [leafPoly_mul_coeff]
  apply Finset.sum_eq_zero; intro r hr
  apply Finset.sum_eq_zero; intro s hs
  have hr' := Finset.mem_range.mp hr
  have hs' := Finset.mem_range.mp hs
  rw [ite_neg (by omega)]


noncomputable def qPoly (dims : List ℕ) (h : ℕ) (vL vR : List ℕ) (z : List ℕ) (b : ℕ) : Polynomial ℕ :=
  ((allCoords dims).map fun x => ((allCoords dims).map fun y =>
    if cycAdd dims x y = z then
      leafPoly h vL (2 * linIdx dims x) * leafPoly h vR (2 * linIdx dims y + b) +
      leafPoly h vL (2 * linIdx dims x + 1) * leafPoly h vR (2 * linIdx dims y + (1 - b))
    else 0).sum).sum


private lemma list_sum_poly_eval (t : ℕ) (ps : List (Polynomial ℕ)) :
    ps.sum.eval t = (ps.map fun p => p.eval t).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [Polynomial.eval_add, ih]


private lemma list_sum_poly_coeff (i : ℕ) (ps : List (Polynomial ℕ)) :
    ps.sum.coeff i = (ps.map fun p => p.coeff i).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]


theorem qPoly_coeff_ge (dims : List ℕ) (h : ℕ) (vL vR : List ℕ) (z : List ℕ) (b m : ℕ) (hm : 2 * h ≤ m) :
    (qPoly dims h vL vR z b).coeff m = 0 := by
  unfold qPoly
  rw [list_sum_poly_coeff]
  apply list_sum_map_zero
  simp only [List.mem_map]
  rintro _ ⟨x, _, rfl⟩
  rw [list_sum_poly_coeff]
  apply list_sum_map_zero
  simp only [List.mem_map]
  rintro _ ⟨y, _, rfl⟩
  split_ifs
  · simp [leafPoly_mul_coeff_ge h vL vR _ _ m hm]
  · simp


theorem qPoly_natDegree_lt (dims : List ℕ) (h : ℕ) (hh : 0 < h) (vL vR : List ℕ) (z : List ℕ) (b : ℕ) :
    (qPoly dims h vL vR z b).natDegree < 2 * h := by
  by_cases hz : qPoly dims h vL vR z b = 0
  · simp [hz, Nat.mul_pos (by decide : 0 < 2) hh]
  · by_contra hle
    have hge : 2 * h ≤ (qPoly dims h vL vR z b).natDegree := Nat.le_of_not_lt hle
    have hc0 := qPoly_coeff_ge dims h vL vR z b (qPoly dims h vL vR z b).natDegree hge
    have hlc : (qPoly dims h vL vR z b).leadingCoeff = 0 := hc0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hz) hlc


def convCoeff (vL vR : List ℕ) (dims : List ℕ) (h : ℕ) (z : List ℕ) (b k : ℕ) : ℕ :=
  ((allCoords dims).map fun x => ((allCoords dims).map fun y =>
    if cycAdd dims x y = z then
      ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2,
        ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
            vL.getD ((2 * linIdx dims x + b0) * h + r) 0 * vR.getD ((2 * linIdx dims y + b1) * h + s) 0
          else 0
    else 0).sum).sum


private lemma mod_two_mul_add_iff {h x k : ℕ} (hk : k < h) (hx : x < 2 * h) :
    (x + h) % (2 * h) = k ↔ x = h + k := by
  by_cases hxh : x < h
  · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
  · rw [show x + h = 2 * h + (x - h) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega


private lemma mod_two_mul_add_hk_iff {h x k : ℕ} (hk : k < h) (hx : x < 2 * h) :
    (x + h) % (2 * h) = h + k ↔ x = k := by
  by_cases hxh : x < h
  · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
  · rw [show x + h = 2 * h + (x - h) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    constructor <;> omega


private lemma conv_inner_eq (h : ℕ) (vL vR : List ℕ) (lx ly b k : ℕ) (hb : b < 2) (hk : k < h) :
    ((leafPoly h vL (2 * lx) * leafPoly h vR (2 * ly + b) +
      leafPoly h vL (2 * lx + 1) * leafPoly h vR (2 * ly + (1 - b))).coeff k) +
    ((leafPoly h vL (2 * lx) * leafPoly h vR (2 * ly + (1 - b)) +
      leafPoly h vL (2 * lx + 1) * leafPoly h vR (2 * ly + b)).coeff (h + k)) =
    ∑ b0 ∈ Finset.range 2, ∑ b1 ∈ Finset.range 2,
      ∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
        if (b0 * h + r + (b1 * h + s)) % (2 * h) = b * h + k then
          vL.getD ((2 * lx + b0) * h + r) 0 * vR.getD ((2 * ly + b1) * h + s) 0
        else 0 := by
  simp only [Polynomial.coeff_add, leafPoly_mul_coeff, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, one_mul]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp only [Nat.sub_zero, add_zero, zero_mul, zero_add]
    have h00 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = k then vL.getD (2 * lx * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (r + s) % (2 * h) = k then vL.getD (2 * lx * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      rw [Nat.mod_eq_of_lt (by omega)]
    have h11 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (h + r + (h + s)) % (2 * h) = k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hm : (h + r + (h + s)) % (2 * h) = (r + s) % (2 * h) := by
        rw [show h + r + (h + s) = 2 * h + (r + s) by omega, Nat.add_mod_left]
      rw [hm, Nat.mod_eq_of_lt (by omega)]
    have h01 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = h + k then vL.getD (2 * lx * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (r + (h + s)) % (2 * h) = k then vL.getD (2 * lx * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hiff : (r + (h + s)) % (2 * h) = k ↔ r + s = h + k := by
        rw [show r + (h + s) = (r + s) + h by omega]
        exact mod_two_mul_add_iff hk (by omega)
      by_cases h1 : r + s = h + k <;> simp [h1, hiff]
    have h10 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = h + k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (h + r + s) % (2 * h) = k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hiff : (h + r + s) % (2 * h) = k ↔ r + s = h + k := by
        rw [show h + r + s = (r + s) + h by omega]
        exact mod_two_mul_add_iff hk (by omega)
      by_cases h1 : r + s = h + k <;> simp [h1, hiff]
    rw [h00, h11, h01, h10]; ring
  · simp only [Nat.sub_self, add_zero, zero_mul, zero_add, one_mul]
    have h01 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = k then vL.getD (2 * lx * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (r + (h + s)) % (2 * h) = h + k then vL.getD (2 * lx * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hiff : (r + (h + s)) % (2 * h) = h + k ↔ r + s = k := by
        rw [show r + (h + s) = (r + s) + h by omega]
        exact mod_two_mul_add_hk_iff hk (by omega)
      by_cases h1 : r + s = k <;> simp [h1, hiff]
    have h10 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (h + r + s) % (2 * h) = h + k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hiff : (h + r + s) % (2 * h) = h + k ↔ r + s = k := by
        rw [show h + r + s = (r + s) + h by omega]
        exact mod_two_mul_add_hk_iff hk (by omega)
      by_cases h1 : r + s = k <;> simp [h1, hiff]
    have h00 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = h + k then vL.getD (2 * lx * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (r + s) % (2 * h) = h + k then vL.getD (2 * lx * h + r) 0 * vR.getD (2 * ly * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      rw [Nat.mod_eq_of_lt (by omega)]
    have h11 : (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if r + s = h + k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) =
        (∑ r ∈ Finset.range h, ∑ s ∈ Finset.range h,
          if (h + r + (h + s)) % (2 * h) = h + k then vL.getD ((2 * lx + 1) * h + r) 0 * vR.getD ((2 * ly + 1) * h + s) 0 else 0) := by
      apply Finset.sum_congr rfl; intro r hr; apply Finset.sum_congr rfl; intro s hs
      have := Finset.mem_range.mp hr; have := Finset.mem_range.mp hs
      have hm : (h + r + (h + s)) % (2 * h) = (r + s) % (2 * h) := by
        rw [show h + r + (h + s) = 2 * h + (r + s) by omega, Nat.add_mod_left]
      rw [hm, Nat.mod_eq_of_lt (by omega)]
    rw [h01, h10, h00, h11]; ring


theorem qPoly_coeff_sum_eq (dims : List ℕ) (h : ℕ) (vL vR : List ℕ) (z : List ℕ) (b k : ℕ)
    (hb : b < 2) (hk : k < h) :
    (qPoly dims h vL vR z b).coeff k + (qPoly dims h vL vR z (1 - b)).coeff (h + k) =
      convCoeff vL vR dims h z b k := by
  unfold qPoly convCoeff
  rw [list_sum_poly_coeff, list_sum_poly_coeff, List.map_map, List.map_map, list_sum_add]
  congr 1; apply List.map_congr_left; intro x _
  dsimp only [Function.comp_apply]
  rw [list_sum_poly_coeff, list_sum_poly_coeff, List.map_map, List.map_map, list_sum_add]
  congr 1; apply List.map_congr_left; intro y _
  dsimp only [Function.comp_apply]
  by_cases hxy : cycAdd dims x y = z
  · rw [ite_pos hxy, ite_pos hxy, ite_pos hxy]
    have h1b : 1 - (1 - b) = b := by omega
    rw [h1b]
    exact conv_inner_eq h vL vR (linIdx dims x) (linIdx dims y) b k hb hk
  · rw [ite_neg hxy, ite_neg hxy, ite_neg hxy]
    simp


private lemma nat_cast_list_sum_int (xs : List ℕ) : ((xs.sum : ℕ) : ℤ) = (xs.map fun n => (n : ℤ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]


private lemma int_eval_list_sum_poly (t : ℕ) (ps : List (Polynomial ℕ)) :
    ((ps.sum.eval t : ℕ) : ℤ) = (ps.map fun p => ((p.eval t : ℕ) : ℤ)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [Polynomial.eval_add, ih]


theorem buildSTree_leafPoly (S : ℕ) {dims : List ℕ} (hv : ValidDims dims) (h : ℕ)
    (v : List ℕ) (hlen : v.length = 2 * dims.prod * h) {x : List ℕ} (hx : x ∈ allCoords dims) {b : ℕ} (hb : b < 2) :
    coeff (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) v)) (x ++ [b]) =
      (((leafPoly h v (2 * linIdx dims x + b)).eval (2 ^ S) : ℕ) : ℤ) := by
  have hxlen := (mem_allCoords_iff.mp hx).1
  have hlin : linIdx dims x < dims.prod := linIdx_lt hv x hxlen
  have hblt : 2 * linIdx dims x + b < 2 * dims.prod := by omega
  have hchunklen : (takeChunks h (2 * dims.prod) v).length = (dims ++ [2]).prod := by
    rw [takeChunks_length, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_comm]
  rw [buildSTree_coeff S (ValidDims_append_two hv) hchunklen (by simp [hxlen])]
  rw [linIdx_append_bit hv hx hb, joinBlocks_eq, evalBlocks_eq_sum]
  rw [takeChunks_getD_length h (2 * dims.prod) v hlen hblt, leafPoly_eval]
  apply congrArg Nat.cast
  apply Finset.sum_congr rfl
  intro r hr
  rw [takeChunks_getD_getD h (2 * dims.prod) v hblt (Finset.mem_range.mp hr)]


theorem mulT_prod_coeff_eq (S : ℕ) {dims : List ℕ} (hv : ValidDims dims) (h : ℕ)
    (vL vR : List ℕ) (hvL : vL.length = 2 * dims.prod * h) (hvR : vR.length = 2 * dims.prod * h) :
    let fullDims := dims ++ [2]
    let tL := buildSTree S fullDims (takeChunks h (2 * dims.prod) vL)
    let tR := buildSTree S fullDims (takeChunks h (2 * dims.prod) vR)
    let prod := mulT fullDims tL tR
    ∀ z b, z ∈ allCoords dims → b < 2 →
    (coeff prod (z ++ [b])).toNat = (qPoly dims h vL vR z b).eval (2 ^ S) := by
  intro fullDims tL tR prod z b hz hb
  have hvF := ValidDims_append_two hv
  have hsL : HasShape fullDims tL := buildSTree_shape S hvF (by simp [fullDims, takeChunks_length, List.prod_append, mul_comm])
  have hsR : HasShape fullDims tR := buildSTree_shape S hvF (by simp [fullDims, takeChunks_length, List.prod_append, mul_comm])
  have hnn_aux : ∀ ds t, HasShape ds t → (∀ idx, idx.length = ds.length → 0 ≤ coeff t idx) → ∀ idx, 0 ≤ coeff t idx := by
    intro ds t hsh hle idx
    by_cases hl : idx.length = ds.length
    · exact hle idx hl
    · clear hle; revert idx hl
      induction hsh with
      | leaf => intro idx hi; cases idx with | nil => simp at hi | cons _ _ => simp [coeff]
      | n2 _ _ i0 i1 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;> [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi)]
      | n3 _ _ _ i0 i1 i2 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;> [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi); exact i2 _ (by simpa using hi)]
      | n4 _ _ _ _ i0 i1 i2 i3 =>
        intro idx hi; cases idx with | nil => simp [coeff] | cons i rest =>
        simp only [coeff]; split_ifs <;>
          [exact i0 _ (by simpa using hi); exact i1 _ (by simpa using hi); exact i2 _ (by simpa using hi); exact i3 _ (by simpa using hi)]
  have hnnL : ∀ idx, 0 ≤ coeff tL idx := hnn_aux fullDims tL hsL fun idx hilen => by
    rw [buildSTree_coeff S hvF (by simp [takeChunks_length, List.prod_append, mul_comm]) hilen]
    exact Int.natCast_nonneg _
  have hnnR : ∀ idx, 0 ≤ coeff tR idx := hnn_aux fullDims tR hsR fun idx hilen => by
    rw [buildSTree_coeff S hvF (by simp [takeChunks_length, List.prod_append, mul_comm]) hilen]
    exact Int.natCast_nonneg _
  have hm := mulT_sound hsL hsR (z ++ [b])
  change coeff prod (z ++ [b]) = cycConv (dims ++ [2]) (coeff tL) (coeff tR) (z ++ [b]) at hm
  rw [cycConv_split_tail (coeff tL) (coeff tR) dims z b hz hb] at hm
  have hcast : (((qPoly dims h vL vR z b).eval (2 ^ S) : ℕ) : ℤ) = coeff prod (z ++ [b]) := by
    rw [hm, qPoly, int_eval_list_sum_poly, List.map_map]
    congr 1; apply List.map_congr_left; intro x hx
    dsimp only [Function.comp_apply]
    rw [int_eval_list_sum_poly, List.map_map]
    congr 1; apply List.map_congr_left; intro y hy
    dsimp only [Function.comp_apply]
    by_cases hxy : cycAdd dims x y = z
    · rw [ite_pos hxy, ite_pos hxy]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Nat.cast_add, Nat.cast_mul]
      dsimp only [tL, tR, fullDims]
      rw [buildSTree_leafPoly S hv h vL hvL hx (by decide : 0 < 2)]
      rw [buildSTree_leafPoly S hv h vR hvR hy hb]
      rw [buildSTree_leafPoly S hv h vL hvL hx (by decide : 1 < 2)]
      rw [buildSTree_leafPoly S hv h vR hvR hy (by omega : 1 - b < 2)]
      simp only [Nat.add_zero]
    · rw [ite_neg hxy, ite_neg hxy]
      simp
  rw [← hcast, Int.toNat_natCast]


theorem runStep_length (dims : List ℕ) (hv : ValidDims dims) (h S wOut lenOut : ℕ)
    (hwS : wOut * lenOut ≤ S) (_hposS : 0 < S) (vL vR : List ℕ)
    (hvL : vL.length = 2 * dims.prod * h) (hvR : vR.length = 2 * dims.prod * h) :
    (runStep dims h S wOut lenOut vL vR).length = 2 * dims.prod * h := by
  have hvF := ValidDims_append_two hv
  have h1 : 2 ^ (wOut * lenOut) - 1 < 2 ^ S := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hwS
    have hp1 := Nat.two_pow_pos (wOut * lenOut)
    omega
  unfold runStep
  by_cases hh : h = 0
  · subst hh
    simp only [forceT_eq, forceN_eq, forceListN_eq, nat_sub_eq, nat_shl_eq, nat_mul_eq, Nat.shiftLeft_eq, one_mul]
    rw [unpackCycList_length S _ 0 (by simpa [Nat.shiftLeft_eq] using h1)]
    rfl
  · have hnl : vL.length / h = 2 * dims.prod := by rw [hvL, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hh)]
    simp only [forceT_eq, forceN_eq, forceListN_eq, nat_div_eq, nat_sub_eq, nat_shl_eq, nat_mul_eq, hnl, Nat.shiftLeft_eq, one_mul]
    have hsL : HasShape (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vL)) :=
      buildSTree_shape S hvF (by simp [takeChunks_length, List.prod_append, mul_comm])
    have hsR : HasShape (dims ++ [2]) (buildSTree S (dims ++ [2]) (takeChunks h (2 * dims.prod) vR)) :=
      buildSTree_shape S hvF (by simp [takeChunks_length, List.prod_append, mul_comm])
    have hsP := mulT_shape hsL hsR
    rw [unpackCycList_length S _ h h1, unwrapLeaves_length _ _ hv hsP]

end Bridge
end Bmor10797aConv
end
