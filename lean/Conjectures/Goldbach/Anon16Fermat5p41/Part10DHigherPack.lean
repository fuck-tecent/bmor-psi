import Conjectures.Goldbach.Anon16Fermat5p41.Part7Norm

/- Bounded Kronecker substitution from Part7Norm, with the D radicand.
   The input is expanded as a sum of powers before multiplication to
   avoid charging a reduction by the radicand at every input degree. -/
namespace Fermat541.D41.HigherD
open Fermat541.CPack (val)
open Finset hiding val

def rad : ℕ := 2*5^23
def base : ℕ := (2^128)^64
def modulus : ℕ := Nat.succ (base^41-(rad+1))
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 41) :
     Enc b ((c:R)*b^i) ((c:Z)*(base:Z)^i) c.natAbs
 | add {x y : R} {u v : Z} {n m : ℕ} :
     Enc b x u n → Enc b y v m → Enc b (x+y) (u+v) (n+m)
 | weaken {x : R} {u : Z} {n m : ℕ} : Enc b x u n → n ≤ m → Enc b x u m

theorem Enc.num (b : R) (p : ℕ) : Enc b (p:R) (p:Z) p := by
  simpa using Enc.atom (b:=b) (p:ℤ) 0 (by decide)

theorem Enc.neg (h : Enc b x u n) : Enc b (-x) (-u) n := by
  induction h with
  | atom c i hi => simpa using Enc.atom (b:=b) (-c) i hi
  | add _ _ ha hb => rw [neg_add,neg_add]; exact ha.add hb
  | weaken _ h ih => exact ih.weaken h

theorem Enc.sub (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x-y) (u-v) (n+m) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem base_pow : (base:Z)^41 = rad := by
  rw [← Nat.cast_pow,show base^41 = modulus+rad by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^41 = rad) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (rad*n*m) := by
  induction h with
  | add _ _ ha hc =>
    rw [add_mul,add_mul,mul_add,add_mul]
    exact ha.add hc
  | weaken _ hl ih => exact ih.weaken (by gcongr)
  | atom c i hi =>
    induction k with
    | add _ _ ha hc =>
      rw [mul_add,mul_add,mul_add]
      exact ha.add hc
    | weaken _ hl ih => exact ih.weaken (by gcongr)
    | atom d j hj =>
      rw [mul_mul_mul_comm,←pow_add,mul_mul_mul_comm (c:Z),←pow_add,
        ← Int.cast_mul,← Int.cast_mul]
      by_cases ht : i+j < 41
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by decide)
      · rw [show i+j=41+(i+j-41) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*(rad:ℤ)) (i+j-41) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_natCast,Int.cast_natCast,Int.natAbs_natCast,
          show c.natAbs*d.natAbs*rad = rad*c.natAbs*d.natAbs by ring] at he
        exact he

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 41, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 41, (f i:Z)*(base:Z)^i) = u := by
  induction h with
  | atom c j hj =>
    refine ⟨fun i => if j=i then c else 0, fun i => ?_,?_,?_⟩
    · dsimp only; split <;> simp
    · simp [ite_mul, hj]
    · simp [ite_mul, hj]
  | add _ _ ha hk =>
    obtain ⟨f,hf,rfl,rfl⟩ := ha
    obtain ⟨g,hg,rfl,rfl⟩ := hk
    refine ⟨fun i => f i + g i,fun i =>
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hf i) (hg i)),?_,?_⟩ <;>
      simp [add_mul,Finset.sum_add_distrib]
  | weaken _ hl ih =>
    obtain ⟨f,hf,hx,hu⟩ := ih
    exact ⟨f,fun i => (hf i).trans hl,hx,hu⟩

def atBase (f : ℕ → ℤ) (n : ℕ) := ∑ i ∈ range n, f i * (base:ℤ)^i

theorem expand (f : ℕ → ℤ) (n : ℕ) :
    atBase f (n+1) = atBase (fun i => f (i+1)) n * base + f 0 := by
  simp [atBase,sum_range_succ',sum_mul,pow_succ,mul_assoc]

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ ((2^128)^63*2^125)) (n : ℕ) :
    2*(atBase f n).natAbs + 1 ≤ base^n := by
  induction n generalizing f with
  | zero => simp [atBase]
  | succ n ih =>
    rw [expand,pow_succ]
    have hl := Nat.mul_le_mul_right base (ih (fun i => f (i+1)) (fun i => hf _))
    apply le_trans _ hl
    have h := Int.natAbs_add_le (atBase (fun i => f (i+1)) n * base) (f 0)
    rw [Int.natAbs_mul,Int.natAbs_natCast] at h
    have := hf 0
    unfold base at *
    omega

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ ((2^128)^63*2^125)) (n : ℕ)
    (he : atBase f n = 0) : (∑ i ∈ range n, (f i:R)*b^i) = 0 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [expand,add_eq_zero_iff_eq_neg'] at he
    have hd : (base:ℤ) ∣ f 0 := by rw [he]; exact dvd_neg.mpr (dvd_mul_left _ _)
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
      (lt_of_le_of_lt (hf 0) (by decide))
    rw [hz,eq_neg_iff_add_eq_zero,zero_add] at he
    have hh := ih (fun i => f (i+1)) (fun i => hf _)
      ((mul_eq_zero.mp he).resolve_right (by decide))
    rw [sum_range_succ',hz,Int.cast_zero,zero_mul,add_zero]
    simpa only [sum_mul,pow_succ,mul_assoc,zero_mul] using congrArg (· * b) hh

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ ((2^128)^63*2^125)) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 41 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 41
  rw [show base^41 = modulus+rad by decide] at ht
  have hm : rad < modulus := by decide
  omega



def limit : ℕ := (2^128)^63*2^125

def test (u d : ℤ) : List ℤ → ℤ
  | [] => d
  | a::l => (a+u*test u d l) % (modulus:ℤ)

def size (n : ℕ) (d : ℤ) : List ℤ → ℕ
  | [] => d.natAbs
  | a::l => a.natAbs+n*size n d l

theorem encFlat (b : R) (d : ℤ) (l : List ℤ) (i : ℕ) (hi : i + l.length < 41) :
    Enc b (val b d l * b^i) ((test base d l : ℤ) * (base:Z)^i) (size 1 d l) := by
  induction l generalizing i with
  | nil => exact Enc.atom d i (by simpa using hi)
  | cons c l ih =>
    rw [List.length_cons] at hi
    rw [val,test,size,ZMod.intCast_mod,Int.cast_add,Int.cast_mul,Int.cast_natCast,add_mul,add_mul,
        mul_comm b,mul_assoc,←pow_succ',mul_comm (base:Z),mul_assoc,
        ←pow_succ',one_mul]
    exact (Enc.atom c i (by omega)).add (ih (i+1) (by omega))

theorem encInput (b : R) (d : ℤ) (l : List ℤ) (hl : l.length < 41) :
    Enc b (val b d l) ((test base d l : ℤ):Z) (size 1 d l) := by
  simpa only [pow_zero,mul_one] using encFlat b d l 0 (by omega)

theorem encVal {a : ℤ} (hb : b^41=rad) (ha : Enc b x (a:Z) n) (d : ℤ) (l : List ℤ) :
    Enc b (val x d l) ((test a d l : ℤ):Z) (size (rad*n) d l) := by
  induction l with
  | nil => simpa [val,test,size] using Enc.atom (b:=b) d 0 (by decide)
  | cons c l ih =>
    have h := Enc.atom (b:=b) c 0 (by decide)
    rw [pow_zero,pow_zero,mul_one,mul_one] at h
    rw [val,test,size,ZMod.intCast_mod,Int.cast_add,Int.cast_mul]
    exact h.add (ha.mul hb ih)

theorem cert (hb : b^41=rad) (c : ℤ) (e f : List ℤ) (he : e.length < 41)
    (h : test (test base c e) 1 f = 0) (hn : size (rad*size 1 c e) 1 f ≤ limit) :
    val (val b c e) 1 f = 0 := by
  have hc := encVal hb (encInput b c e he) 1 f
  rw [h,Int.cast_zero] at hc
  exact hc.sound hn

end Fermat541.D41.HigherD
