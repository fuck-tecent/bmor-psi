import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
namespace FastBitmaskSieve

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

def N : ℕ := 65948
def sizeD (d : ℕ) := Nat.log 2 (N / d) + 1
def row (b : Bool) (d : ℕ) :=
  let m := repMask d (sizeD d)
  if b then m >>> (d * 2 ^ sizeD d + d - N) else m <<< (2*d)
def sieve (b : Bool) : ℕ → ℕ
  | 0 => if b then 7 <<< (N-2) else 7
  | j+1 => sieve b j ||| row b (j+2)
def full := 2 ^ N - 1
def bits (b : Bool) := (sieve b 255 &&& full) ^^^ full
def twice (m : ℕ) := m ||| (m <<< N)
def geM (m : ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => full
  | 0, _+1 => 0
  | _+1, 0 => full
  | t+1, i+1 => geM m t (i+1) ||| (geM m t i &&& (m >>> t))
def hit (m t : ℕ) := ((geM m t 9 ^^^ geM m t 10) &&& (m >>> t))
def bad (m a : ℕ) : ℕ → ℕ
  | 0 => hit m 0 &&& hit a 0
  | t+1 => bad m a t ||| (hit m (t+1) &&& hit a (t+1))
def mask (b : Bool) := twice (bits b)
def checked : Bool := ((bad (mask false) (mask true) 180 &&& (mask false) &&& (mask true)) == 0) &&
  ((geM (mask false) 181 10 &&& bits false) == bits false) &&
  ((geM (mask true) 181 10 &&& bits true) == bits true)
theorem checkBit : checked = true := by decide +kernel

def val (b : Bool) (x : ℕ) := if b then N-x else x

theorem row_ok (b : Bool) (d x : ℕ) (hd : 2 ≤ d) (hx : x < N) :
    (row b d).testBit x = true ↔ 2*d ≤ val b x ∧ d ∣ val b x := by
  have hl : N < d * 2 ^ sizeD d := by
    rw [mul_comm]
    exact Nat.lt_mul_of_div_lt (Nat.lt_pow_succ_log_self (by omega) _) (by omega)
  cases b
  · simp only [row, val, Bool.false_eq_true, ite_false, Nat.testBit_shiftLeft,
      testBit_repMask d (by omega), Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : 2*d ≤ x
    · rw [Nat.dvd_sub_iff_left h (dvd_mul_left d 2)]
      simp [h, show x-2*d < d * 2 ^ sizeD d by omega]
    · simp [h]
  · simp only [row, val, ite_true, Nat.testBit_shiftRight,
      testBit_repMask d (by omega), decide_eq_true_eq]
    let u := d * 2 ^ sizeD d + d - N + x
    have he : u + (N-x) = d * 2 ^ sizeD d + d := by unfold u; omega
    have hdv : d ∣ u ↔ d ∣ N-x := by
      have hh : d ∣ u + (N-x) := he.symm ▸ Nat.dvd_add (dvd_mul_right d _) (dvd_refl d)
      simpa using Nat.dvd_sub_iff_right (Nat.le_add_left (N-x) u) hh
    change d ∣ u ∧ u < _ ↔ _
    rw [hdv]
    constructor
    · rintro ⟨h,hu⟩
      refine ⟨?_,h⟩
      obtain ⟨k,hk⟩ := h
      have hk2 : 2 ≤ k := by
        by_contra! z
        have := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
        omega
      have := Nat.mul_le_mul_left d hk2
      omega
    · rintro ⟨h,h'⟩
      exact ⟨h', by omega⟩

theorem seven (x : ℕ) : (7:ℕ).testBit x = true ↔ x < 3 := by
  rw [show (7:ℕ) = 2^3-1 by rfl, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

theorem sieve_ok (b : Bool) (x : ℕ) (hx : x < N) (j : ℕ) :
    (sieve b j).testBit x = true ↔ val b x < 3 ∨
    ∃ d, 2 ≤ d ∧ d ≤ j+1 ∧ 2*d ≤ val b x ∧ d ∣ val b x := by
  induction j with
  | zero =>
    cases b <;> simp [sieve, val, Nat.testBit_shiftLeft, seven] <;> unfold N at * <;> omega
  | succ j ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, ih, row_ok b _ x (by omega) hx]
    constructor
    · rintro ((h|⟨d,h,l,p⟩)|p)
      · exact .inl h
      · exact .inr ⟨d,h,by omega,p⟩
      · exact .inr ⟨j+2,by omega,by omega,p⟩
    · rintro (h|⟨d,h,l,p⟩)
      · exact .inl (.inl h)
      by_cases e : d = j+2
      · subst d; exact .inr p
      · exact .inl (.inr ⟨d,h,by omega,p⟩)

theorem full_ok {x : ℕ} (hx : x < N) : full.testBit x = true := by
  simp [full, Nat.testBit_two_pow_sub_one, hx]

theorem bits_ok (b : Bool) (x : ℕ) (hx : x < N) :
    (bits b).testBit x = true ↔ 3 ≤ val b x ∧ Nat.Prime (val b x) := by
  rw [bits, Nat.testBit_xor, Nat.testBit_and, full_ok hx]
  rw [show ∀ q : Bool, ((q && true) ^^ true) = true ↔ ¬ q = true by intro q; cases q <;> simp,
    sieve_ok b x hx]
  let v := val b x
  have hv : v ≤ 65948 := by unfold v val; unfold N at *; split <;> omega
  constructor
  · intro h
    have h3 : 3 ≤ v := Nat.le_of_not_lt (fun l => h (.inl l))
    refine ⟨h3, Nat.prime_def_le_sqrt.mpr ⟨by change 2 ≤ v; omega, ?_⟩⟩
    intro d hd hl hdv
    have sq : d*d ≤ v := Nat.le_sqrt.mp hl
    have ub : d ≤ 256 := by
      by_contra! hn
      have := Nat.mul_le_mul hn hn
      omega
    exact h (.inr ⟨d,hd,ub,le_trans (Nat.mul_le_mul_right d hd) sq,hdv⟩)
  · rintro ⟨h,p⟩ (l|⟨d,hd,_,hl,dv⟩)
    · exact Nat.not_lt.mpr h l
    · exact Nat.not_prime_of_dvd_of_lt dv hd (by omega) p

def steps (m x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => steps m x t + if m.testBit (t+x) then 1 else 0

theorem ge_ok (m x : ℕ) (hx : x < N) (t i : ℕ) :
    (geM m t i).testBit x = true ↔ i ≤ steps m x t := by
  induction t generalizing i with
  | zero =>
    cases i <;> simp [geM, steps, full_ok hx]
  | succ t ih =>
    cases i with
    | zero => simp [geM, full_ok hx]
    | succ i =>
      rw [geM, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Bool.or_eq_true,
        Bool.and_eq_true, ih, ih, steps]
      cases m.testBit (t+x) <;> simp; omega

theorem hit_ok (m x : ℕ) (hx : x < N) (t : ℕ) (hs : steps m x t = 9)
    (hb : m.testBit (t+x) = true) : (hit m t).testBit x = true := by
  have h9 := (ge_ok m x hx t 9).mpr (by omega)
  have h10 : (geM m t 10).testBit x = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have := (ge_ok m x hx t 10).mp hh
    omega
  rw [hit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hb, h9, h10]
  rfl

theorem bad_ok (m a x t u : ℕ) (hu : t ≤ u) (hp : (hit m t).testBit x = true)
    (ha : (hit a t).testBit x = true) : (bad m a u).testBit x = true := by
  induction u with
  | zero =>
    have : t = 0 := by omega
    subst t
    simp [bad, Nat.testBit_and, hp, ha]
  | succ u ih =>
    rw [bad, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : t ≤ u
    · exact .inl (ih h)
    · have : t = u+1 := by omega
      subst t
      exact .inr (by rw [Nat.testBit_and,hp,ha]; rfl)

def group (b : Bool) := (Finset.Ico 0 N).filter (fun x => 3 ≤ val b x ∧ Nat.Prime (val b x))

theorem memG (b : Bool) (x : ℕ) :
    x ∈ group b ↔ x < N ∧ 3 ≤ val b x ∧ Nat.Prime (val b x) := by
  simp [group]

theorem mask_ok (b : Bool) (x : ℕ) (hx : x < 2*N) :
    (mask b).testBit x = true ↔ x % N ∈ group b := by
  rw [mask, twice, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, memG]
  by_cases h : x < N
  · rw [Nat.mod_eq_of_lt h, bits_ok b x h]
    simp [h, Nat.not_le.mpr h]
  · have l : N ≤ x := by omega
    have t : x-N < N := by omega
    have f : full.testBit x = false := by simp [full, Nat.testBit_two_pow_sub_one,h]
    have z : (bits b).testBit x = false := by rw [bits,Nat.testBit_xor,Nat.testBit_and,f]; simp
    rw [Nat.mod_eq_sub_mod l, Nat.mod_eq_of_lt t, bits_ok b _ t, z]
    simp [t,l]

theorem boundG (b : Bool) (x : ℕ) (h : x ∈ group b) : 10 ≤ steps (mask b) x 181 := by
  have ht := checkBit
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at ht
  have e : geM (mask b) 181 10 &&& bits b = bits b := by
    cases b
    · exact ht.1.2
    · exact ht.2
  obtain ⟨hx,hh⟩ := (memG b x).mp h
  have r := congrArg (fun m : ℕ => m.testBit x) e
  change (geM (mask b) 181 10 &&& bits b).testBit x = (bits b).testBit x at r
  rw [Nat.testBit_and,(bits_ok b x hx).mpr hh,Bool.and_true] at r
  exact (ge_ok _ x hx _ _).mp r

def rk (S : Finset ℕ) (x : ℕ) := (S.filter (fun p => p < x)).card

theorem rk_lt (S : Finset ℕ) {x : ℕ} (h : x ∈ S) : rk S x < S.card := by
  apply Finset.card_lt_card
  exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨x,h,by simp⟩

theorem rk_strict (S : Finset ℕ) {x y : ℕ} (h : x ∈ S) (l : x < y) :
    rk S x < rk S y := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · exact ⟨x,Finset.mem_filter.mpr ⟨h,l⟩,by simp⟩
  · intro z hz
    obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hs,lt_trans hl l⟩

theorem rk_succ (S : Finset ℕ) (x : ℕ) :
    rk S (x+1) = rk S x + if x ∈ S then 1 else 0 := by
  unfold rk
  by_cases h : x ∈ S
  · have e : S.filter (fun p => p < x+1) = insert x (S.filter (fun p => p < x)) := by
      ext p
      simp only [Finset.mem_filter,Finset.mem_insert]
      by_cases he : p = x
      · subst p; simp [h]
      · simp [he,show p < x+1 ↔ p < x by omega]
    rw [e,Finset.card_insert_of_notMem (by simp),ite_eq_left h]
  · have e : S.filter (fun p => p < x+1) = S.filter (fun p => p < x) := by
      ext p
      by_cases he : p = x
      · subst p; simp [h]
      · simp [show p < x+1 ↔ p < x by omega]
    rw [e,ite_eq_right h,Nat.add_zero]

theorem wrap (b : Bool) (z : ℕ) (hz : z ≤ N) :
    rk (group b) (z % N) % (group b).card = rk (group b) z % (group b).card := by
  rcases hz.eq_or_lt with h|h
  · subst z
    have e : (group b).filter (fun p => p < N) = group b :=
      Finset.filter_eq_self.mpr (fun p hp => ((memG b p).mp hp).1)
    simp [rk,e]
  · rw [Nat.mod_eq_of_lt h]

theorem advance (b : Bool) (x : ℕ) (hx : x < N) (t : ℕ) (ht : t ≤ 180) :
    (rk (group b) x + steps (mask b) x t) % (group b).card =
    rk (group b) ((t+x) % N) % (group b).card := by
  induction t with
  | zero => simp [steps,Nat.mod_eq_of_lt hx]
  | succ t ih =>
    have hn : 0 < N := by unfold N; omega
    have lt : t+x < 2*N := by unfold N at *; omega
    rw [steps, ← Nat.add_assoc, ← Nat.mod_add_mod, ih (by omega), Nat.mod_add_mod,
      show t+1+x = t+x+1 by omega,
      ← Nat.mod_add_mod (t+x) N 1,wrap b _ (Nat.mod_lt _ hn), rk_succ]
    simp only [mask_ok b _ lt]

theorem locate (b : Bool) (x y : ℕ) (hx : x ∈ group b) (hy : y ∈ group b)
    (he : (rk (group b) x + 9) % (group b).card = rk (group b) y) :
    ∃ t ≤ 180, (hit (mask b) t).testBit x = true ∧ (t+x) % N = y := by
  have h : ∃ u, 10 ≤ steps (mask b) x u := ⟨181,boundG b x hx⟩
  have le := Nat.find_min' h (boundG b x hx)
  have big := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e,steps] at big; omega
  | succ t =>
    have sm := Nat.find_min h (show t < Nat.find h by omega)
    rw [e,steps] at big
    have ht : t ≤ 180 := by omega
    have hb : (mask b).testBit (t+x) = true := by
      by_contra hn
      rw [ite_eq_right hn] at big
      omega
    rw [ite_eq_left hb] at big
    have eq : steps (mask b) x t = 9 := by omega
    have l := ((memG b x).mp hx).1
    refine ⟨t,ht,hit_ok _ _ l _ eq hb,?_⟩
    have hm := (mask_ok b (t+x) (by unfold N at *; omega)).mp hb
    have r := advance b x l t ht
    rw [eq,he,Nat.mod_eq_of_lt (rk_lt _ hm)] at r
    rcases lt_trichotomy ((t+x) % N) y with h'|h'|h'
    · exact False.elim ((rk_strict _ hm h').ne r.symm)
    · exact h'
    · exact False.elim ((rk_strict _ hy h').ne r)

def edges (S : Finset ℕ) := (S.product S).filter
  (fun z => (rk S z.1 + 9) % S.card = rk S z.2)

theorem prod_mem (S : Finset ℕ) (x y : ℕ) : (x,y) ∈ S.product S ↔ x ∈ S ∧ y ∈ S :=
  Finset.mem_product (s := S) (t := S) (p := (x,y))

theorem decomp (S : Finset ℕ) (x y : ℕ) (h : (x,y) ∈ edges S) :
    x ∈ S ∧ y ∈ S ∧ (rk S x + 9) % S.card = rk S y := by
  unfold edges at h
  rw [Finset.mem_filter,prod_mem] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem emptyAux (b c : Bool) (zero : bad (mask b) (mask c) 180 &&& mask b &&& mask c = 0) : edges (group b) ∩ edges (group c) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  rw [Finset.mem_inter] at h
  obtain ⟨p1,a1⟩ := h
  obtain ⟨px,py,p⟩ := decomp (group b) x y p1
  obtain ⟨ax,ay,a⟩ := decomp (group c) x y a1
  obtain ⟨t,ht,hp,ep⟩ := locate b x y px py p
  obtain ⟨u,hu,ha,ea⟩ := locate c x y ax ay a
  have hx := ((memG b x).mp px).1
  have e : u = t := by unfold N at *; omega
  subst u
  have hb := bad_ok _ _ _ _ _ ht hp ha
  have l : x < 2*N := by omega
  have bp := (mask_ok b x l).mpr (by rw [Nat.mod_eq_of_lt hx]; exact px)
  have ba := (mask_ok c x l).mpr (by rw [Nat.mod_eq_of_lt hx]; exact ax)
  have v : (bad (mask b) (mask c) 180 &&& mask b &&& mask c).testBit x = true := by
    rw [Nat.testBit_and,Nat.testBit_and,hb,bp,ba]; rfl
  rw [zero] at v
  simp at v

theorem empty : edges (group false) ∩ edges (group true) = ∅ := by
  have hc := checkBit
  simp only [checked,Bool.and_eq_true,beq_iff_eq] at hc
  exact emptyAux false true hc.1.1

theorem orig : (Finset.Ico 3 N).filter Nat.Prime = group false := by
  ext x
  simp [memG,val,and_left_comm,and_comm]

theorem reflG : (group false).image (fun p => N-p) = group true := by
  ext x
  simp only [Finset.mem_image,memG,val,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro ⟨p,⟨l,h,hp⟩,rfl⟩
    rw [Nat.sub_sub_self (by omega : p ≤ N)]
    exact ⟨by omega,h,hp⟩
  · rintro ⟨l,h,hp⟩
    have nz : x ≠ 0 := by
      intro e
      subst x
      rw [Nat.sub_zero] at hp
      exact Nat.not_prime_of_dvd_of_lt (show 2 ∣ N from ⟨32974,rfl⟩) (by omega)
        (by unfold N; omega) hp
    exact ⟨N-x,⟨by omega,h,hp⟩,by omega⟩

end FastBitmaskSieve
open FastBitmaskSieve


theorem Conjectures.Cuts.Refute9c3ef3a70ee64ecca66e1c93 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let A := P.image (fun p => n-p)
      let r := fun (S : Finset ℕ) (x : ℕ) => (S.filter (fun p => p < x)).card
      let E := fun (S : Finset ℕ) (d : ℕ) => (S.product S).filter
        (fun z => (r S z.1 + d) % S.card = r S z.2)
      ∀ d : ℕ, 1 ≤ d → d ≤ k →
        n ≤ k^4 * ((E P d ∩ E A d).card)) := by
  intro H
  have hl : Nat.log 2 N = 16 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by unfold N; omega) (by unfold N; omega)
  have h := H N (by unfold N; omega) ⟨32974,rfl⟩ 9 (by omega) (by rw [hl]; omega)
  have he := FastBitmaskSieve.empty
  unfold edges rk at he
  simp only [orig,reflG,he,Finset.card_empty,Nat.mul_zero] at h
  unfold N at h
  omega
