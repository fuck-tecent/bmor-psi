import Conjectures.Goldbach.Anon16Fermat5p47.Part7DUnits

/- Bounded evaluation, adapted from the C checker and quietsmile's exponent-29
   Part7CCodec. Here reduction across degree 47 costs a factor of 2 * 5^26.
   The larger radix also accommodates the denominators in the unit basis. -/
namespace Fermat547.D47.PivotCheck

def rad : ℕ := 2*5^26
def base : ℕ := ((2^225)^3*2^222)^4
def modulus : ℕ := base^47 - rad

open Finset
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 47) :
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

theorem base_pow : (base:Z)^47 = (rad : Z) := by
  rw [← Nat.cast_pow,show base^47 = modulus+rad by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^47 = (rad : R)) (h : Enc b x u n) (k : Enc b y v m) :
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
      by_cases ht : i+j < 47
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
      · rw [show i+j=47+(i+j-47) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*rad) (i+j-47) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_natCast,Int.cast_natCast,Int.natAbs_natCast,
          show c.natAbs*d.natAbs*rad = rad*c.natAbs*d.natAbs by ring] at he
        exact he

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 47, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 47, (f i:Z)*(base:Z)^i) = u := by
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

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ (2^225)^3*2^222) (n : ℕ) :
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

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ (2^225)^3*2^222) (n : ℕ)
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

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ (2^225)^3*2^222) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 47 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 47
  rw [show base^47 = modulus+rad by decide] at ht
  have hm : rad < modulus := by decide
  omega

def value (b : R) : List ℤ → R
  | [] => 0
  | a::as => a + b * value b as

def mass : List ℤ → ℕ
  | [] => 0
  | a::as => a.natAbs + mass as

theorem encList (b : R) (l : List ℤ) (i : ℕ) (hi : i+l.length ≤ 47) :
    Enc b (value b l * b^i) (((value (R:=ℤ) base l : ℤ):Z)*(base:Z)^i) (mass l) := by
  induction l generalizing i with
  | nil =>
    simp only [value,mass,Int.cast_zero,zero_mul]
    simpa using Enc.num b 0
  | cons a l ih =>
    rw [List.length_cons] at hi
    have h := (Enc.atom (b:=b) a i (by omega)).add (ih (i+1) (by omega))
    simp only [value,mass,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_id]
    convert h using 1 <;> ring

theorem enc (b : R) (l : List ℤ) (hl : l.length ≤ 47) :
    Enc b (value b l) ((value (R:=ℤ) base l : ℤ):Z) (mass l) := by
  simpa using encList b l 0 (by omega)

def scaled : ℕ → ℕ → List ℤ
  | 0, _ => []
  | n+1, u => ((↑(u % 2^129 : ℕ) - 2^128 : ℤ) * 5^(26-26*(46-n)/47)) ::
      scaled n (u / 2^129)

theorem scaled_len (n u : ℕ) : (scaled n u).length = n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => simp [scaled,ih]

open NumberField
theorem divisible (n u : ℕ) (hn : n ≤ 47) :
    (5:𝓞 K)^26 ∣ value lambda (scaled n u) * lambda^(47-n) := by
  induction n generalizing u with
  | zero => simp [scaled,value]
  | succ n ih =>
    rw [scaled,value,add_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,
      mul_assoc, mul_comm lambda, mul_assoc, ←pow_succ',
      show 47-(n+1)+1 = 47-n by omega]
    refine dvd_add (dvd_mul_of_dvd_right (scale_term _ _ ?_) _) (ih _ (by omega))
    omega

def code (l : List ℤ) := value (R:=ℤ) base l

theorem equal {a c : ℤ} (h : Enc b x a n) (k : Enc b y c m)
    (hl : n+m ≤ (2^225)^3*2^222) (he : (a-c) % (modulus:ℤ) = 0) : x = y := by
  have e : (a:Z)-(c:Z) = 0 := by
    rw [←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero he
  have hh := h.sub k
  rw [e] at hh
  exact sub_eq_zero.mp (hh.sound hl)

theorem encPower (b : R) (i : ℕ) (hi : i < 47) :
    Enc b (b^i) ((base:Z)^i) 1 := by
  simpa using Enc.atom (b:=b) 1 i hi

theorem encConst (b : R) (c : ℤ) : Enc b c c c.natAbs := by
  simpa using Enc.atom (b:=b) c 0 (by decide)

def limit := (2^200)^2

/-- Both polynomial identities are checked at the same integer point.
    The weight bounds make this evaluation faithful modulo the defining relation. -/
def valid (r : ℕ) (a c x t : List ℤ) (k : ℤ) : Bool :=
  decide (r < 46 ∧ x.length ≤ 47 ∧ t.length ≤ 47 ∧
    mass a ≤ limit ∧ mass c ≤ limit ∧ mass x ≤ limit ∧ mass t ≤ limit ∧
    (1+2*k).natAbs ≤ limit ∧
    (code a * code c - 5^52) % (modulus : ℤ) = 0 ∧
    (5^78 * code a - (code x * code x +
      (base:ℤ)^r * (base:ℤ)^(r+1) * (1+2*k+(base:ℤ)*code t))) % (modulus:ℤ) = 0)

set_option maxHeartbeats 2000000 in
theorem certify (r u v : ℕ) (x t : List ℤ) (k : ℤ)
    (ok : valid r (scaled 47 u) (scaled 47 v) x t k = true) : BasisGap r := by
  unfold valid at ok
  obtain ⟨hr,hx,ht,ha,hc,hx',ht',hk,hi,hg⟩ := of_decide_eq_true ok
  have hb : lambda^47 = (rad : 𝓞 K) := by
    rw [lambda_pow,rad,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat]
  have A := (enc lambda (scaled 47 u) (by rw [scaled_len])).weaken ha
  have C := (enc lambda (scaled 47 v) (by rw [scaled_len])).weaken hc
  have X := (enc lambda x hx).weaken hx'
  have T := (enc lambda t ht).weaken ht'
  have H := (encConst lambda (1+2*k)).weaken hk
  have E := encPower lambda 1 (by decide)
  rw [pow_one,pow_one] at E
  refine from_row (value lambda (scaled 47 u)) (value lambda (scaled 47 v))
    (value lambda x) (value lambda t) k ?_ ?_ ?_ ?_
  · simpa using divisible 47 u (by decide)
  · simpa using divisible 47 v (by decide)
  · have h := A.mul hb C
    have h' := encConst lambda (5^52)
    rw [←Int.cast_mul] at h
    have e := equal h h' (by decide) hi
    simpa only [Int.cast_pow,Int.cast_ofNat] using e
  · have hl := (encConst lambda (5^78)).mul hb A
    have hp := (encPower lambda r (by omega)).mul hb (encPower lambda (r+1) (by omega))
    have hs := (X.mul hb X).add (hp.mul hb (H.add (E.mul hb T)))
    have h₁ : Enc lambda ((5:𝓞 K)^78 * value lambda (scaled 47 u))
        ((↑((5:ℤ)^78 * code (scaled 47 u))) : Z) (rad * (5^78:ℤ).natAbs * limit) := by
      simpa only [code,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using hl
    have h₂ : Enc lambda (value lambda x ^ 2 +
        lambda^(2*r+1)*(1+2*(k:𝓞 K)+lambda*value lambda t))
        ((↑(code x * code x + (base:ℤ)^r * (base:ℤ)^(r+1) *
          (1+2*k+(base:ℤ)*code t))) : Z)
        (rad*limit*limit + rad*(rad*1*1)*(limit+rad*1*limit)) := by
      rw [show 2*r+1 = r+(r+1) by omega,pow_add,sq]
      simpa only [code,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_one,
        Int.cast_ofNat,Int.cast_natCast] using hs
    exact equal h₁ h₂ (by decide) hg

end Fermat547.D47.PivotCheck
