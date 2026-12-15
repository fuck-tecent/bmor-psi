import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat






import Mathlib.Data.Finset.Max
import Mathlib.Logic.Function.Iterate
namespace PairCheck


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

def N : ℕ := 75512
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
def spread (a : ℕ) : ℕ → ℕ
 | 0 => a
 | k+1 => let b := spread a k; b ^^^ (b <<< (2^k))
def parity (a : ℕ) := (spread a 17 <<< 1) &&& low (N+1)
def mark (a b : ℕ) :=
  let h := parity a
  let s := ((a ^^^ (a &&& h)) &&& b) <<< 1
  h &&& (h ^^^ (h+s))
def valid (a b z : ℕ) :=
  let h := parity a
  let u := mark a b
  let w := mark a (b &&& z)
  (h == ((h ^^^ a) <<< 1)) &&
  (u == (((u ^^^ (u &&& a)) ||| ((a ^^^ (a &&& h)) &&& b)) <<< 1)) &&
  (w == (((w ^^^ (w &&& a)) ||| ((a ^^^ (a &&& h)) &&& b &&& z)) <<< 1)) &&
  (u &&& a &&& b == u &&& a &&& b &&& w &&& z)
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

theorem strictR {A : Finset ℕ} {x y : ℕ} (h : x < y) (e : x ∈ A) : rk A x < rk A y := by
  have := monoR A h
  rw [step, ite_eq_left e] at this
  exact this

def mate (i : ℕ) := if i % 2 = 0 then i+1 else i-1
noncomputable def swapper (A : Finset ℕ) (x : ℕ) :=
  let B := A.filter (fun y => rk A y = mate (rk A x))
  if x ∈ A then (if h : B.Nonempty then B.min' h else x) else x

theorem moved {A : Finset ℕ} {x : ℕ} (e : swapper A x ≠ x) :
    x ∈ A ∧ swapper A x ∈ A ∧ rk A (swapper A x) = mate (rk A x) := by
  unfold swapper at *
  dsimp only at *
  split at e
  · rename_i h
    rw [ite_eq_left h]
    split at e
    · rename_i g
      rw [dite_eq_left g]
      exact ⟨h,Finset.mem_filter.mp (Finset.min'_mem _ g)⟩
    · contradiction
  · contradiction

theorem inv (A : Finset ℕ) (x : ℕ) : swapper A (swapper A x) = x := by
  by_cases e : swapper A x = x
  · rw [e,e]
  obtain ⟨h,g,t⟩ := moved e
  have u : rk A x = mate (rk A (swapper A x)) := by
    rw [t]; unfold mate; split_ifs <;> omega
  generalize swapper A x = y at g u ⊢
  let B := A.filter (fun z => rk A z = mate (rk A y))
  have b : B.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨h,u⟩⟩
  unfold swapper
  dsimp only
  rw [ite_eq_left g, dite_eq_left b]
  obtain ⟨hy,ht⟩ := Finset.mem_filter.mp (Finset.min'_mem B b)
  change B.min' b = x
  rcases lt_trichotomy (B.min' b) x with l|l|l
  · have := strictR l hy; omega
  · exact l
  · have := strictR l h; omega
variable {a b z u : ℕ} {A B : Finset ℕ}

theorem par (ha : ∀ x, a.testBit x = true ↔ x ∈ A)
    (e : parity a = ((parity a ^^^ a) <<< 1)) (x : ℕ) :
    (parity a).testBit x = decide (rk A x % 2 = 1) := by
  induction x with
  | zero => rw [e]; simp [rk]
  | succ x ih =>
    rw [e, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.succ_sub_one, ih, step]
    by_cases g : x ∈ A
    · rw [(ha x).mpr g,ite_eq_left g]
      by_cases t : rk A x % 2 = 1
      · simp [t,show (rk A x + 1) % 2 ≠ 1 by omega]
      · simp [t,show (rk A x + 1) % 2 = 1 by omega]
    · have f : a.testBit x = false := Bool.eq_false_iff.mpr (mt (ha x).mp g)
      simp [f,g]

theorem carry (ha : ∀ x, a.testBit x = true ↔ x ∈ A)
    (e : parity a = ((parity a ^^^ a) <<< 1))
    (hu : u = (((u ^^^ (u &&& a)) ||| ((a ^^^ (a &&& parity a)) &&& b)) <<< 1))
    {x y : ℕ} (h : x ∈ A) (ht : rk A y = rk A x + 1) (he : rk A x % 2 = 0) :
    u.testBit y = b.testBit x := by
  have l : x+1 ≤ y := by
    by_contra! g
    have := monoR A (show y ≤ x by omega)
    omega
  induction y, l using Nat.le_induction with
  | base =>
    rw [hu,Nat.testBit_shiftLeft,Nat.succ_sub_one,Nat.testBit_or,Nat.testBit_xor,
        Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,
        (ha x).mpr h, par ha e,he]
    simp
  | succ y l ih =>
    have m := monoR A l
    rw [step,ite_eq_left h] at m
    rw [step] at ht
    have g : y ∉ A := by intro hf; rw [ite_eq_left hf] at ht; omega
    rw [ite_eq_right g,Nat.add_zero] at ht
    have f : a.testBit y = false := Bool.eq_false_iff.mpr (mt (ha y).mp g)
    rw [hu,Nat.testBit_shiftLeft,Nat.succ_sub_one,Nat.testBit_or,Nat.testBit_xor,
        Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_and,f,ih ht]
    simp

theorem pair (ha : ∀ x, a.testBit x = true ↔ x ∈ A)
    (hb : ∀ x, b.testBit x = true ↔ x ∈ B)
    (v : valid a b z = true)
    {x y : ℕ} (h : x ∈ A) (g : y ∈ A) (i : x ∈ B) (j : y ∈ B)
    (ht : rk A y = rk A x + 1) (he : rk A x % 2 = 0) :
    z.testBit x = true ∧ z.testBit y = true := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨⟨⟨e,u⟩,w⟩,r⟩ := v
  have c := carry ha e u h ht he
  rw [Nat.and_assoc (a ^^^ (a &&& parity a)) b z] at w
  have d := carry ha e w h ht he
  have t := congrArg (fun n : ℕ => n.testBit y) r
  simp only [Nat.testBit_and,c,d,(ha y).mpr g,(hb x).mpr i,(hb y).mpr j] at t
  simpa using t

theorem edge (ha : ∀ x, a.testBit x = true ↔ x ∈ A)
    (hb : ∀ x, b.testBit x = true ↔ x ∈ B)
    (v : valid a b z = true)
    {x : ℕ} (hx : swapper A x ≠ x) (i : x ∈ B) (j : swapper A x ∈ B) :
    z.testBit x = true := by
  obtain ⟨h,g,t⟩ := moved hx
  unfold mate at t
  split at t
  · exact (pair ha hb v h g i j t (by assumption)).1
  · exact (pair ha hb v g h j i (by omega) (by omega)).2
theorem shortOrbit (f g : ℕ → ℕ) (F : ∀ x, f (f x) = x) (G : ∀ x, g (g x) = x)
    (rule : ∀ x, f x ≠ x → g x ≠ x → g (f x) = f x ∨ f (g x) = g x)
    (x : ℕ) (bad : ∀ i : ℕ, 0 < i → i < 5 → (fun y => f (g y))^[i] x ≠ x) : False := by
  have left (d : g x ≠ x) (a : f x ≠ x) (b : g (f x) ≠ f x) : f (g (f x)) = g (f x) := by
    have c : f (f x) ≠ f x := by rw [F]; exact Ne.symm a
    rcases rule (f x) c b with e|e
    · rw [F] at e
      exact (d e).elim
    · exact e
  have right (d : f x ≠ x) (a : g x ≠ x) (b : f (g x) ≠ g x) : g (f (g x)) = f (g x) := by
    have c : g (g x) ≠ g x := by rw [G]; exact Ne.symm a
    rcases rule (g x) b c with e|e
    · exact e
    · rw [G] at e
      exact (d e).elim
  by_cases a : f x = x
  · by_cases b : g x = x
    · apply bad 1 (by omega) (by omega)
      change f (g x) = x
      rw [b,a]
    by_cases c : f (g x) = g x
    · apply bad 2 (by omega) (by omega)
      change f (g (f (g x))) = x
      rw [c,G,a]
    by_cases d : g (f (g x)) = f (g x)
    · apply bad 3 (by omega) (by omega)
      change f (g (f (g (f (g x))))) = x
      rw [d,F,G,a]
    have t : f (f (g x)) ≠ f (g x) := by rw [F]; exact Ne.symm c
    have u := (rule (f (g x)) t d).resolve_left (by rw [F,G]; exact Ne.symm b)
    apply bad 4 (by omega) (by omega)
    change f (g (f (g (f (g (f (g x))))))) = x
    rw [u,G,F,G,a]
  by_cases b : g x = x
  · by_cases c : g (f x) = f x
    · apply bad 2 (by omega) (by omega)
      change f (g (f (g x))) = x
      rw [b,c,F]
    by_cases d : f (g (f x)) = g (f x)
    · apply bad 3 (by omega) (by omega)
      change f (g (f (g (f (g x))))) = x
      rw [b,d,G,F]
    have t : g (g (f x)) ≠ g (f x) := by rw [G]; exact Ne.symm c
    have u := (rule (g (f x)) d t).resolve_right (by rw [G,F]; exact Ne.symm a)
    apply bad 4 (by omega) (by omega)
    change f (g (f (g (f (g (f (g x))))))) = x
    rw [b,u,F,G,F]
  by_cases c : f (g x) = g x
  · by_cases d : g (f x) = f x
    · apply bad 3 (by omega) (by omega)
      change f (g (f (g (f (g x))))) = x
      rw [c,G,d,F]
    apply bad 4 (by omega) (by omega)
    change f (g (f (g (f (g (f (g x))))))) = x
    rw [c,G,left b a d,G,F]
  have d := (rule x a b).resolve_right c
  apply bad 4 (by omega) (by omega)
  change f (g (f (g (f (g (f (g x))))))) = x
  rw [right a b c,F,G,d,F]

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
def red : ℕ := (1 <<< 4093) ||| (1 <<< 4099) ||| (1 <<< 17191) ||| (1 <<< 17203) ||| (1 <<< 21943) ||| (1 <<< 21961) ||| (1 <<< 26053) ||| (1 <<< 26083) ||| (1 <<< 27241) ||| (1 <<< 27253) ||| (1 <<< 34369) ||| (1 <<< 34381) ||| (1 <<< 35083) ||| (1 <<< 35089) ||| (1 <<< 35803) ||| (1 <<< 35809) ||| (1 <<< 37549) ||| (1 <<< 37561) ||| (1 <<< 38569) ||| (1 <<< 38593) ||| (1 <<< 38791) ||| (1 <<< 38803) ||| (1 <<< 44953) ||| (1 <<< 44959) ||| (1 <<< 51031) ||| (1 <<< 51043) ||| (1 <<< 54121) ||| (1 <<< 54133) ||| (1 <<< 55399) ||| (1 <<< 55411) ||| (1 <<< 62533) ||| (1 <<< 62539) ||| (1 <<< 62773) ||| (1 <<< 62791) ||| (1 <<< 63781) ||| (1 <<< 63793) ||| (1 <<< 64381) ||| (1 <<< 64399) ||| (1 <<< 70729) ||| (1 <<< 70753) ||| (1 <<< 71353) ||| (1 <<< 71359) ||| (1 <<< 71971) ||| (1 <<< 71983)
def blue := low (N+1) ^^^ red
theorem checkP : valid (mask false) (mask true) red = true := by rfl
theorem checkQ : valid (mask true) (mask false) blue = true := by rfl
theorem ends (x : ℕ) (f : swapper P x ≠ x) (g : swapper Q x ≠ x) :
    swapper Q (swapper P x) = swapper P x ∨ swapper P (swapper Q x) = swapper Q x := by
  by_contra! h
  have r := edge pSpec qSpec checkP f (moved g).1 (moved h.1).1
  have s := edge qSpec pSpec checkQ g (moved f).1 (moved h.2).1
  have t := (Finset.mem_Ico.mp (Finset.mem_filter.mp (show x ∈ (Finset.Ico 3 N).filter Nat.Prime from (moved f).1)).1).2
  rw [blue,Nat.testBit_xor,lo,r,decide_eq_true (show x < N+1 by omega)] at s
  exact Bool.false_ne_true s

end PairCheck
open PairCheck
theorem Conjectures.Cuts.Refutebe0237b8bcb621a59c06c714 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let Q := P.image (fun p => n-p)
      let r := fun (A : Finset ℕ) (x : ℕ) => (A.filter (fun y => y < x)).card
      let T := fun (A : Finset ℕ) (x : ℕ) =>
        let i := r A x
        let j := if i % 2 = 0 then i+1 else i-1
        let B := A.filter (fun y => r A y = j)
        if x ∈ A then (if h : B.Nonempty then B.min' h else x) else x
      let L := fun x => T P (T Q x)
      ∀ d ∈ ({3,4,5} : Finset ℕ), ∃ x : ℕ, x < n ∧ (L^[d]) x = x ∧
        ∀ i : ℕ, 0 < i → i < d → (L^[i]) x ≠ x) := by
  intro h
  obtain ⟨x,_,_,bad⟩ := h N (by unfold N; omega) ⟨37756,rfl⟩ 5 (by simp)
  exact shortOrbit (swapper P) (swapper Q) (inv P) (inv Q) ends x bad
