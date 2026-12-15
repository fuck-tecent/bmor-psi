import Conjectures.Goldbach.Anon16Fermat5p41.Part7Class
/- Bounded Kronecker substitution adapted from the exponent 29 working draft. -/
namespace Fermat541.CPack
open Finset
def base : ℕ := (2^128)^16
def modulus : ℕ := Nat.succ (base^41-3)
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

theorem base_pow : (base:Z)^41 = 2 := by
  rw [← Nat.cast_pow,show base^41 = modulus+2 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^41 = 2) (h : Enc b x u n) (k : Enc b y v m) :
    Enc b (x*y) (u*v) (2*n*m) := by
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
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=41+(i+j-41) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*2) (i+j-41) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_ofNat,Int.cast_ofNat,show (2:ℤ).natAbs = 2 by decide,
          show c.natAbs*d.natAbs*2 = 2*c.natAbs*d.natAbs by ring] at he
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

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ ((2^128)^15*2^125)) (n : ℕ) :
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

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ ((2^128)^15*2^125)) (n : ℕ)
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

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ ((2^128)^15*2^125)) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 41 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 41
  rw [show base^41 = modulus+2 by decide] at ht
  have hm : 2 < modulus := by decide
  omega


def val (x : R) (d : ℤ) : List ℤ → R
  | [] => d
  | a::l => a+x*val x d l

def test (u d : ℤ) : List ℤ → ℤ
  | [] => d
  | a::l => (a+u*test u d l) % (modulus:ℤ)

def size (n : ℕ) (d : ℤ) : List ℤ → ℕ
  | [] => d.natAbs
  | a::l => a.natAbs+2*n*size n d l

theorem encVal {a : ℤ} (hb : b^41=2) (ha : Enc b x (a:Z) n) (d : ℤ) (l : List ℤ) :
    Enc b (val x d l) ((test a d l : ℤ):Z) (size n d l) := by
  induction l with
  | nil => simpa [val,test,size] using Enc.atom (b:=b) d 0 (by decide)
  | cons c l ih =>
    have h := Enc.atom (b:=b) c 0 (by decide)
    rw [pow_zero,pow_zero,mul_one,mul_one] at h
    rw [val,test,size,ZMod.intCast_mod,Int.cast_add,Int.cast_mul]
    exact h.add (ha.mul hb ih)

theorem cert (hb : b^41=2) (c : ℤ) (e f : List ℤ)
    (h : test (test base c e) 1 f = 0) (hn : size (size 1 c e) 1 f ≤ ((2^128)^15*2^125)) :
    val (val b c e) 1 f = 0 := by
  have hc : Enc b b (((base:ℕ):ℤ):Z) 1 := by
    simpa using Enc.atom (b:=b) 1 1 (by decide)
  have he := encVal hb (encVal hb hc c e) 1 f
  rw [h,Int.cast_zero] at he
  exact he.sound hn

open Polynomial NumberField
variable {K : Type*} [Field K] [NumberField K]

noncomputable def pol (d : ℤ) : List ℤ → ℚ[X]
 | [] => C (d:ℚ)
 | a::l => C (a:ℚ)+X*pol d l

theorem eval_pol (x : K) (d : ℤ) (l : List ℤ) : aeval x (pol d l) = val x d l := by
  induction l <;> simp [pol,val,aeval_X, *]

theorem deg_pol (d : ℤ) (hd : d≠0) (l : List ℤ) : (pol d l).natDegree = l.length := by
  induction l with
  | nil => simp [pol]
  | cons a l ih =>
    have hn : pol d l ≠ 0 := by
      cases l with
      | nil => simp [pol,hd]
      | cons b l => intro h; simp [h] at ih
    rw [pol,natDegree_C_add,natDegree_mul X_ne_zero hn,natDegree_X,ih,List.length_cons,add_comm]

theorem monic_pol (l : List ℤ) : (pol 1 l).Monic := by
  induction l with
  | nil => simp [pol]
  | cons a l ih =>
    rw [pol,add_comm]
    apply (monic_X.mul ih).add_of_left
    rw [degree_mul,degree_X]
    exact lt_of_le_of_lt degree_C_le (by
      simpa only [degree_eq_natDegree ih.ne_zero] using
        (by norm_cast;omega : (0:WithBot ℕ) < 1 + ((pol 1 l).natDegree:WithBot ℕ)))

omit [NumberField K] in
theorem cast_val (x : 𝓞 K) (d : ℤ) (l : List ℤ) :
    ((val x d l : 𝓞 K):K) = val (x:K) d l := by
  simp only [RingOfIntegers.coe_eq_algebraMap]
  induction l <;> simp [val, *]

theorem norm_value (hd : Module.finrank ℚ K = 41) (b : 𝓞 K) (hb : b^41=2)
    (e f : List ℤ) (c d : ℤ) (he : e.length=40) (hc : c ≠ 0) (hf : f.length=40)
    (h : val (val b c e) 1 (d::f) = 0) :
    Algebra.norm ℤ (val b c e) = -d := by
  let z : K := (val b c e:𝓞 K)
  have hz : Algebra.adjoin ℚ ({z} : Set K) = ⊤ := by
    have hs := Subalgebra.isSimpleOrder_of_finrank_prime ℚ K (by rw [hd];decide)
    rcases hs.eq_bot_or_eq_top (Algebra.adjoin ℚ ({z} : Set K)) with h0|h0
    · have hm : z ∈ (⊥ : Subalgebra ℚ K) := h0 ▸ Algebra.subset_adjoin (Set.mem_singleton z)
      obtain ⟨q,hq⟩ := Algebra.mem_bot.mp hm
      have ht : (b:K)^41 = 2 := by rw [RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat]
      obtain ⟨pb,hpb,hg⟩ := Fermat541.Cert.has_power_basis hd ht
      have ha : minpoly ℚ pb.gen ∣ pol c e - C q := by
        apply minpoly.dvd
        rw [map_sub,aeval_C,hg,eval_pol,←cast_val,hq,sub_self]
      have hdeg : (pol c e - C q).natDegree = 40 := by rw [natDegree_sub_C,deg_pol c hc,he]
      have hn := natDegree_le_of_dvd ha (by intro h1;simp [h1] at hdeg)
      rw [pb.natDegree_minpoly,hpb,hdeg] at hn
      omega
    · exact h0
  let px := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ z) hz
  have pg : px.gen = z := PowerBasis.ofAdjoinEqTop'_gen _ _
  have pd := px.finrank.symm.trans hd
  have hh : minpoly ℚ px.gen = pol 1 (d::f) := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic px.isIntegral_gen) (monic_pol _)
    · apply minpoly.dvd
      rw [pg,eval_pol,←cast_val,h]
      simp
    · rw [px.natDegree_minpoly,pd,deg_pol 1 (by decide),List.length_cons,hf]
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  change Algebra.norm ℚ z = _
  rw [←pg,Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,hh,pd,coeff_zero_eq_eval_zero,pol]
  norm_num

end Fermat541.CPack
