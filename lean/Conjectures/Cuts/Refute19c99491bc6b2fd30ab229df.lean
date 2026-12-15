import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

namespace BandCert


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

def N : ℕ := 67830
def low (x : ℕ) := (1 <<< x) - 1
def region (v : Bool) (d : ℕ) :=
  if v then low (N + 1 - d) else (low (N+1) ^^^ low d)
def row (v : Bool) (d : ℕ) :=
  ((repMask d (Nat.log 2 (N / d) + 1)) <<< (if v then N % d else 0)) &&& region v (2*d)
def tree (v : Bool) (i : ℕ) : ℕ → ℕ
 | 0 => row v i
 | j+1 => tree v i j ||| tree v (i + 2^j) j
def sieve (v : Bool) := tree v 2 9
def mask (v : Bool) :=
  let m := region v 3 &&& (if v then low (N+1) ^^^ low 1 else low N)
  m ^^^ (m &&& sieve v)
def val (v : Bool) (x : ℕ) := if v then N-x else x

theorem lo (x i : ℕ) : (low x).testBit i = decide (i < x) := by
  simp [low, Nat.shiftLeft_eq]

theorem reg (v : Bool) (x d : ℕ) (hd : d ≤ N) :
    (region v d).testBit x = true ↔ x ≤ N ∧ d ≤ val v x := by
  cases v <;> simp [region, lo, val] <;> omega

theorem rowSpec (v : Bool) (x d : ℕ) (hd : 2 ≤ d) (he : d ≤ 513) (hx : x ≤ N) :
    (row v d).testBit x = true ↔ d ∣ val v x ∧ 2*d ≤ val v x := by
  have hb : N < d * 2 ^ (Nat.log 2 (N / d) + 1) := by
    rw [Nat.mul_comm, ← Nat.div_lt_iff_lt_mul (by omega : 0 < d)]
    exact Nat.lt_pow_succ_log_self (by omega) _
  simp only [row, Nat.testBit_and, Bool.and_eq_true, reg v x (2*d) (by unfold N; omega),
    Nat.testBit_shiftLeft, testBit_repMask d (by omega), decide_eq_true_eq, hx, true_and]
  cases v
  · simp [val, show x < d * 2 ^ (Nat.log 2 (N / d) + 1) by omega]
  · simp only [val, ite_true]
    have hm := Nat.div_add_mod N d
    constructor
    · rintro ⟨⟨h,⟨⟨k,hk⟩,_⟩⟩,ht⟩
      refine ⟨⟨N / d - k, ?_⟩,ht⟩
      rw [Nat.mul_sub]
      omega
    · rintro ⟨⟨k,hk⟩,ht⟩
      have hle : k ≤ N / d := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
      have := Nat.mul_le_mul_left d hle
      refine ⟨⟨by omega,⟨⟨N / d - k, ?_⟩,by omega⟩⟩,ht⟩
      rw [Nat.mul_sub]
      omega

theorem treeSpec (v : Bool) (x i k : ℕ) :
    (tree v i k).testBit x = true ↔ ∃ d, i ≤ d ∧ d < i + 2^k ∧ (row v d).testBit x = true := by
  induction k generalizing i with
  | zero =>
    simp only [tree, Nat.pow_zero]
    exact ⟨fun h => ⟨i,by omega,by omega,h⟩,fun ⟨d,h,g,t⟩ => by rwa [show d=i by omega] at t⟩
  | succ k ih =>
    rw [tree, Nat.testBit_or, Bool.or_eq_true, ih, ih, pow_succ]
    constructor
    · rintro (⟨d,h,g,t⟩|⟨d,h,g,t⟩) <;> exact ⟨d,by omega,by omega,t⟩
    · rintro ⟨d,h,g,t⟩
      by_cases e : d < i + 2^k
      · exact Or.inl ⟨d,h,e,t⟩
      · exact Or.inr ⟨d,by omega,by omega,t⟩

theorem sv (v : Bool) (x : ℕ) (hx : x ≤ N) (ht : 3 ≤ val v x) :
    (sieve v).testBit x = true ↔ ¬ Nat.Prime (val v x) := by
  rw [sieve, treeSpec]
  constructor
  · rintro ⟨d,h,g,t⟩
    obtain ⟨hd,he⟩ := (rowSpec v x d h (by omega) hx).mp t
    exact Nat.not_prime_of_dvd_of_lt hd h (by omega)
  · intro h
    let d := (val v x).minFac
    have h2 : 2 ≤ d := (Nat.minFac_prime (by omega : val v x ≠ 1)).two_le
    have hs : d*d ≤ val v x := by rw [← sq]; exact Nat.minFac_sq_le_self (by omega) h
    have hv : val v x ≤ N := by unfold val; split <;> omega
    have he : d ≤ 513 := by
      by_contra! hh
      have := Nat.mul_le_mul (show 514 ≤ d by omega) (show 514 ≤ d by omega)
      unfold N at hv
      omega
    exact ⟨d,h2,by omega,(rowSpec v x d h2 he hx).mpr
      ⟨Nat.minFac_dvd _,(Nat.mul_le_mul_right d h2).trans hs⟩⟩

theorem spec (v : Bool) (x : ℕ) :
    (mask v).testBit x = true ↔ 3 ≤ val v x ∧ val v x < N ∧ Nat.Prime (val v x) := by
  let m := region v 3 &&& (if v then low (N+1) ^^^ low 1 else low N)
  have hm : m.testBit x = true ↔ 3 ≤ val v x ∧ val v x < N := by
    unfold m
    rw [Nat.testBit_and, Bool.and_eq_true, reg v x 3 (by unfold N; omega)]
    cases v <;> simp [lo, val, N] <;> omega
  change (m ^^^ (m &&& sieve v)).testBit x = true ↔ _
  rw [Nat.testBit_xor, Nat.testBit_and m (sieve v)]
  by_cases e : m.testBit x = true
  · obtain ⟨h,g⟩ := hm.mp e
    have hx : x ≤ N := by cases v <;> simp [val] at h g <;> omega
    rw [e]; simp [h,g, ← Bool.not_eq_true, sv v x hx h]
  · rw [Bool.eq_false_iff.mpr e]; simp [← and_assoc, ← hm,e]
def rk (A : Finset ℕ) (x : ℕ) := (A.filter fun y => y < x).card

theorem step (A : Finset ℕ) (x : ℕ) : rk A (x+1) = rk A x + if x ∈ A then 1 else 0 := by
  unfold rk
  by_cases e : x ∈ A
  · have h : (A.filter fun y => y < x+1) = insert x (A.filter fun y => y < x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases g : y=x
      · subst y; simp [e]
      · simp [g,show y < x+1 ↔ y < x by omega]
    rw [h, Finset.card_insert_of_notMem (by simp), ite_eq_left e]
  · have h : (A.filter fun y => y < x+1) = (A.filter fun y => y < x) := by
      ext y
      simp only [Finset.mem_filter]
      by_cases g : y=x
      · subst y; simp [e]
      · simp [show y < x+1 ↔ y < x by omega]
    rw [h, ite_eq_right e, Nat.add_zero]

theorem monoR (A : Finset ℕ) {x y : ℕ} (h : x ≤ y) : rk A x ≤ rk A y :=
  Finset.card_le_card (fun _ g => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp g).1, lt_of_lt_of_le (Finset.mem_filter.mp g).2 h⟩)

def P := (Finset.Ico 3 N).filter Nat.Prime
def Q := P.image (fun p => N-p)
theorem pSpec (x : ℕ) : (mask false).testBit x = true ↔ x ∈ P := by
  simp [spec, val, P, and_assoc]
theorem qSpec (x : ℕ) : (mask true).testBit x = true ↔ x ∈ Q := by
  simp only [spec, val, ite_true, Q, P, Finset.mem_image, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨N-x,⟨⟨a,b⟩,c⟩,by omega⟩
  · rintro ⟨p,⟨⟨h,g⟩,t⟩,rfl⟩
    rw [Nat.sub_sub_self g.le]
    exact ⟨h,g,t⟩

def seeds (a b w : ℕ) := (a &&& b) ||| (w &&& a)

def wave (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 =>
    let h := low (N+1) ^^^ a
    (h + (seeds a b (wave a b k) <<< 1)) ^^^ h

def validate (a b : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let w := wave a b (k+1)
    let z := (w ^^^ (w &&& a)) ||| seeds a b (wave a b k)
    validate a b k && (w == (w &&& (z <<< 1)))

def roots : List ℕ := [3331,4651,5479,8597,21319,24373,29383,32713,
  35221,38543,43579,46619,59369,62417,63247,64577]

def flag : List ℕ → ℕ
  | [] => 0
  | i :: l => (1 <<< i) ||| flag l

def check (a b : ℕ) :=
  let c := a &&& b
  let d := (wave a b 8 &&& wave b a 8) ||| flag (11 :: roots)
  (c == (c &&& d))

theorem validP : validate (mask false) (mask true) 8 = true := by rfl
theorem validQ : validate (mask true) (mask false) 8 = true := by rfl
theorem checked : check (mask false) (mask true) = true := by rfl

theorem flag_spec (l : List ℕ) (x : ℕ) (h : (flag l).testBit x = true) : x ∈ l := by
  induction l with
  | nil => simp [flag] at h
  | cons y l ih =>
    simp only [flag, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1,h2⟩ | h
    · by_cases e : x = y
      · simp [e]
      · have he : 1 < 2 ^ (x-y) := Nat.one_lt_two_pow (by omega)
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt he] at h2
        contradiction
    · exact List.mem_cons_of_mem _ (ih h)

theorem reach {a b : ℕ} {A B : Finset ℕ}
    (ha : ∀ x, a.testBit x = true ↔ x ∈ A) (hb : ∀ x, b.testBit x = true ↔ x ∈ B)
    (k : ℕ) (hv : validate a b k = true) (x : ℕ) (hx : (wave a b k).testBit x = true) :
    ∃ y, y < x ∧ y ∈ A ∧ y ∈ B ∧ rk A x ≤ rk A y + k := by
  induction k generalizing x with
  | zero => simp [wave] at hx
  | succ k ih =>
    rw [validate, Bool.and_eq_true, beq_iff_eq] at hv
    let w := wave a b (k+1)
    let z := (w ^^^ (w &&& a)) ||| seeds a b (wave a b k)
    have give (t : ℕ) (ht : w.testBit t = true) : (z <<< 1).testBit t = true := by
      have e : w = w &&& (z <<< 1) := hv.2
      have e' := congrArg (fun m : ℕ => m.testBit t) e
      change w.testBit t = (w &&& (z <<< 1)).testBit t at e'
      rw [Nat.testBit_and, ht, Bool.true_and] at e'
      exact e'.symm
    induction x with
    | zero => have := give 0 hx; simp at this
    | succ x prev =>
      have h := give (x+1) hx
      simp only [Nat.testBit_shiftLeft, ge_iff_le, Nat.le_add_left, decide_true,
        Bool.true_and, Nat.add_sub_cancel, z, seeds, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_xor, Nat.testBit_and, Bool.and_eq_true] at h
      rw [step]
      rcases h with h | ⟨h,g⟩ | ⟨h,g⟩
      · have h1 : w.testBit x = true := by
          by_contra he
          simp [Bool.eq_false_iff.mpr he] at h
        have h2 : x ∉ A := by
          intro e
          simp [h1,(ha x).mpr e] at h
        obtain ⟨y,hy,ha',hb',hr⟩ := prev h1
        rw [ite_eq_right h2]
        exact ⟨y,by omega,ha',hb',by omega⟩
      · exact ⟨x,by omega,(ha x).mp h,(hb x).mp g,by split <;> omega⟩
      · obtain ⟨y,hy,ha',hb',hr⟩ := ih hv.1 x h
        exact ⟨y,by omega,ha',hb',by split <;> omega⟩

def E (A : Finset ℕ) (x y : ℕ) :=
  x ∈ A ∧ y ∈ A ∧ Nat.dist (rk A x) (rk A y) ≤ 8

theorem covered (x : ℕ) (p : x ∈ P) (q : x ∈ Q) :
    x ∈ 11 :: roots ∨ ∃ y, y < x ∧ E P y x ∧ E Q y x := by
  have eqn := checked
  simp only [check, beq_iff_eq] at eqn
  have e := congrArg (fun m : ℕ => m.testBit x) eqn
  replace e := e.symm
  simp only [Nat.testBit_and, Nat.testBit_or, (pSpec x).mpr p, (qSpec x).mpr q,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at e
  rcases e with ⟨h,g⟩|h
  · right
    obtain ⟨y,hy,yp,yq,yr⟩ := reach pSpec qSpec 8 validP x h
    obtain ⟨z,hz,zq,zp,zr⟩ := reach qSpec pSpec 8 validQ x g
    rcases le_total y z with l|l
    · refine ⟨z,hz,⟨zp,p,?_⟩,⟨zq,q,?_⟩⟩
      · rw [Nat.dist_eq_sub_of_le (monoR P hz.le)]
        have := monoR P l
        omega
      · rw [Nat.dist_eq_sub_of_le (monoR Q hz.le)]
        omega
    · refine ⟨y,hy,⟨yp,p,?_⟩,⟨yq,q,?_⟩⟩
      · rw [Nat.dist_eq_sub_of_le (monoR P hy.le)]
        omega
      · rw [Nat.dist_eq_sub_of_le (monoR Q hy.le)]
        have := monoR Q l
        omega
  · exact Or.inl (flag_spec _ _ h)

theorem twice (a : ZMod 2) : a + a = 0 := by
  exact (congrArg (a + ·) (ZMod.neg_eq_self_mod_two a).symm).trans (add_neg_cancel a)

theorem pair_zero (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rw [add_eq_zero_iff_eq_neg, ZMod.neg_eq_self_mod_two]

theorem same (a b c d : ZMod 2) : a + b = c + d ↔ a + c = b + d := by
  rw [← pair_zero (a+b), add_add_add_comm, pair_zero]

theorem propagate (f : ℕ → ZMod 2)
    (he : ∀ x y, E P x y → E Q x y → f x = f y)
    (hr : ∀ x ∈ roots, f x = f 11) (x : ℕ) (p : x ∈ P) (q : x ∈ Q) :
    f x = f 11 := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases covered x p q with g|⟨y,l,a,b⟩
    · rcases List.mem_cons.mp g with e|e
      · rw [e]
      · exact hr x e
    · exact (he y x a b).symm.trans (ih y l a.1 b.1)

theorem obstruction
    (u v : Finset (Fin 17) → ℕ → ZMod 2)
    (compat : ∀ s x y, E P x y → E Q x y → u s x + u s y = v s x + v s y)
    (sep : ∀ s t, (∃ w : ℕ → ZMod 2,
       (∀ x y, E P x y → (u s x + u t x) + (u s y + u t y) = w x + w y) ∧
       (∀ x y, E Q x y → (v s x + v t x) + (v s y + v t y) = w x + w y)) → s = t) :
    False := by
  let f := fun s x => u s x + v s x
  let code := fun s (i : Fin roots.length) => f s (roots.get i) + f s 11
  have inj : Function.Injective code := by
    intro s t he
    let g := fun x => f s x + f t x
    have edge (i : Finset (Fin 17)) (x y : ℕ) (a : E P x y) (b : E Q x y) :
        f i x = f i y := (same _ _ _ _).mp (compat i x y a b)
    have fixed (x : ℕ) (p : x ∈ P) (q : x ∈ Q) : g x = g 11 := by
      apply propagate g _ _ x p q
      · intro a b l r
        exact congrArg₂ (· + ·) (edge s a b l r) (edge t a b l r)
      · intro a h
        obtain ⟨i,rfl⟩ := List.get_of_mem h
        exact (same _ _ _ _).mp (congrFun he i)
    let w := fun x => if x ∈ P then u s x + u t x else v s x + v t x + g 11
    have wp (x : ℕ) (p : x ∈ P) : w x = u s x + u t x := ite_eq_left p
    have wq (x : ℕ) (q : x ∈ Q) : w x = v s x + v t x + g 11 := by
      by_cases p : x ∈ P
      · rw [wp x p, ← fixed x p q]
        change u s x + u t x = v s x + v t x + ((u s x + v s x) + (u t x + v t x))
        rw [add_add_add_comm (u s x), add_left_comm, twice, add_zero]
      · exact ite_eq_right p
    apply sep s t
    refine ⟨w, ?_, ?_⟩
    · intro x y e
      rw [wp x e.1, wp y e.2.1]
    · intro x y e
      rw [wq x e.1, wq y e.2.1, add_add_add_comm (v s x + v t x), twice, add_zero]
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, show roots.length = 16 by rfl] at h
  omega

end BandCert

open BandCert


theorem Conjectures.Cuts.Refute19c99491bc6b2fd30ab229df : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let Q := P.image (fun p => n-p)
      let k := Nat.log 2 n + 1
      let r := fun (A : Finset ℕ) (x : ℕ) => (A.filter (fun y => y < x)).card
      let E := fun (A : Finset ℕ) (x y : ℕ) =>
        x ∈ A ∧ y ∈ A ∧ Nat.dist (r A x) (r A y) ≤ k/2
      let eqv := fun (A : Finset ℕ) (f g : ℕ → ZMod 2) =>
        ∀ x y : ℕ, E A x y → f x + f y = g x + g y
      ∃ u v : Finset (Fin k) → ℕ → ZMod 2,
        (∀ s x y, E P x y → E Q x y → u s x + u s y = v s x + v s y) ∧
        ∀ s t, (∃ w : ℕ → ZMod 2,
          eqv P (fun x => u s x + u t x) w ∧ eqv Q (fun x => v s x + v t x) w) → s = t) := by
  intro h
  have e : Even N := ⟨33915, by unfold N; omega⟩
  have l : Nat.log 2 N = 16 := Nat.log_eq_of_pow_le_of_lt_pow
    (by unfold N; omega) (by unfold N; omega)
  specialize h N (by unfold N; omega) e
  rw [l] at h
  obtain ⟨u,v,c,d⟩ := h
  exact obstruction u v c d
