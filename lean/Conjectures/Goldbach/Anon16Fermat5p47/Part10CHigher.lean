import Conjectures.Goldbach.Anon16Fermat5p47.Part10Tools

/- The packed product proofs are adapted from quietsmile's verified
   Anon16Fermat5p29, Part7CCodec, Part7CHighCheck and Part7CProof.
   The degree 47 generators and cofactor identities are checked below. -/
namespace Fermat547.CHigh

def base : Nat := 2^108
def modulus : Nat := base^47 - 2

def spread (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u % a + base * spread a n (u/a)

def series (p r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c * base^n + series p r n (c*r % p)

def offset (a : Nat) : Nat := a * ((base^47-1)/(base-1))

end Fermat547.CHigh


namespace Fermat547.CHigh
structure HighRow where
  degree : Nat
  coeff : Nat
  gen : Nat
  cofac : Nat
  quot : Nat
  weight : Nat

def radius : Nat := 2^40

def word (u : Nat) := spread (2*radius) 47 u + modulus - offset radius

def monicWord (d u : Nat) :=
  base^d + spread 1024 d u + modulus - 512*((base^d-1)/(base-1))

def HighRow.ok (p f : Nat) (r : HighRow) : Bool :=
  0 < r.degree && r.degree ≤ f &&
  word r.gen * word r.cofac % modulus == p % modulus &&
  monicWord r.degree r.coeff * word r.cofac % modulus == p*word r.quot % modulus

def dot : List HighRow → Nat
  | [] => 0
  | r::rs => word r.weight * word r.cofac + dot rs

def HasRows (p f : Nat) : Prop :=
  ∃ (rs : List HighRow) (u : Nat),
    (rs.length ≤ 24 && rs.all (HighRow.ok p f) &&
      dot rs % modulus == (1 + p*word u) % modulus) = true

end Fermat547.CHigh
namespace Fermat547.CHigh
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

theorem base_pow : (base:Z)^47 = 2 := by
  rw [← Nat.cast_pow,show base^47 = modulus+2 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^47 = 2) (h : Enc b x u n) (k : Enc b y v m) :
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
      by_cases ht : i+j < 47
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=47+(i+j-47) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*2) (i+j-47) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_ofNat,Int.cast_ofNat,show (2:ℤ).natAbs = 2 by decide,
          show c.natAbs*d.natAbs*2 = 2*c.natAbs*d.natAbs by ring] at he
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

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^105) (n : ℕ) :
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

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^105) (n : ℕ)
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

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^105) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 47 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 47
  rw [show base^47 = modulus+2 by decide] at ht
  have hm : 2 < modulus := by decide
  omega

end Fermat547.CHigh


namespace Fermat547.CHigh
variable {R : Type*} [CommRing R] {b : R} {n p a : ℕ}

def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * ones n

def digits (b : R) (a : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, u => ((u % (2*a):ℕ):R) - a + b * digits b a n (u/(2*a))

def packed (a n u : ℕ) : ℤ := (spread (2*a) n u:ℤ) - (a:ℤ)*ones n

theorem encDigits (b : R) (ha : 0 < a) (n i u : ℕ) (hi : i+n ≤ 47) :
    Enc b (digits b a n u * b^i) ((packed a n u:Z)*(base:Z)^i) (n*a) := by
  induction n generalizing u i with
  | zero =>
    simp only [digits,zero_mul,packed,spread,ones,Nat.cast_zero,mul_zero,sub_self,Int.cast_zero]
    simpa using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) ((u % (2*a):ℕ) - (a:ℤ)) i (by omega)
    have ht := Nat.mod_lt u (by omega : 0 < 2*a)
    have hh := (he.weaken (m:=a) (by omega)).add (ih (i+1) (u/(2*a)) (by omega))
    rw [digits,Nat.succ_mul,Nat.add_comm]
    simp only [packed,spread,ones,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Int.cast_sub,
      Int.cast_natCast,Int.cast_mul,Int.cast_add,Int.cast_one] at hh ⊢
    convert hh using 1 <;> ring_nf

theorem encVec (b : R) (ha : 0 < a) (u : ℕ) :
    Enc b (digits b a 47 u) ((spread (2*a) 47 u:Z) - (offset a:Z)) (47*a) := by
  have he := encDigits b ha 47 0 u (by decide)
  rw [packed,pow_zero,pow_zero,mul_one,mul_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,show ones 47 = ((base^47-1)/(base-1)) by decide] at he
  rwa [offset,Nat.cast_mul]

end Fermat547.CHigh


namespace Fermat547.CHigh
open NumberField Polynomial Ideal Fermat547.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}
variable {p f : ℕ} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem generated (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    {S : Type*} [CommRing S] [Nontrivial S] [Fact p.Prime] [CharP S p] [Algebra (ZMod p) S]
    (j : 𝓞 E →+* S) (hj : Function.Surjective j) (hp : p ≠ 2) (hq : p ≠ 47) :
    Algebra.adjoin (ZMod p) ({j b} : Set S) = ⊤ := by
  let A := Algebra.adjoin (ZMod p) ({j b} : Set S)
  have hx : b^47 = radicand 0 := by simpa [radicand] using hb
  obtain ⟨pb,he,hg⟩ := pureBasis hd hx
  have hi : IsIntegral ℤ pb.gen := hg.symm ▸ b.prop
  have he' : pb.gen^47 = (2:ℤ) := by
    rw [hg,RingOfIntegers.coe_eq_algebraMap,← map_pow,hb,map_ofNat,Int.cast_ofNat]
  have hmem {z : E} (hz : z ∈ Algebra.adjoin ℤ ({(b:E)} : Set E)) :
      ∃ t : 𝓞 E, (t:E) = z ∧ j t ∈ A := by
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨b,hx.symm,Algebra.subset_adjoin (Set.mem_singleton _)⟩
    | algebraMap r =>
      refine ⟨r,?_,?_⟩
      · rw [RingOfIntegers.coe_eq_algebraMap,map_intCast,eq_intCast]
      · rw [map_intCast]; exact intCast_mem A r
    | add _ _ _ _ ih ik =>
      obtain ⟨u,rfl,hu⟩ := ih
      obtain ⟨v,rfl,hv⟩ := ik
      exact ⟨u+v,rfl,by rw [map_add]; exact A.add_mem hu hv⟩
    | mul _ _ _ _ ih ik =>
      obtain ⟨u,rfl,hu⟩ := ih
      obtain ⟨v,rfl,hv⟩ := ik
      exact ⟨u*v,rfl,by rw [map_mul]; exact A.mul_mem hu hv⟩
  apply top_unique
  intro x _
  obtain ⟨y,rfl⟩ := hj x
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hi y.prop
  rw [pure_discr pb he he',hg,Algebra.smul_def,map_neg,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast,Int.cast_ofNat] at h
  obtain ⟨t,ht,hm⟩ := hmem h
  have ht' : t = -(47^47 * 2^46) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_neg,map_mul,map_pow,map_pow,
      map_ofNat,map_ofNat]
    rfl
  let k : ZMod p := -(47^47 * 2^46)
  have nz {q : ℕ} (h : q.Prime) (hn : p ≠ q) : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => hn ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp hh)
  have nk : k ≠ 0 := neg_ne_zero.mpr <| mul_ne_zero
    (pow_ne_zero _ (by simpa using nz (by decide : Nat.Prime 47) hq))
    (pow_ne_zero _ (by simpa using nz Nat.prime_two hp))
  have hm' : algebraMap (ZMod p) S k * j y ∈ A := by
    simpa only [k,ht',map_neg,map_mul,map_pow,map_ofNat] using hm
  have hh := A.mul_mem (A.algebraMap_mem k⁻¹) hm'
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nk,map_one,one_mul] at hh
  exact hh

set_option maxHeartbeats 1200000 in
theorem principal (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 47)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p^f)
    {g h : 𝓞 E} (he : g*h = p) (hh : h ∉ (P:Ideal (𝓞 E)))
    (A : ℤ[X]) (ha : A.Monic) (hf : A.natDegree ≤ f) (hg : g ∣ aeval b A) :
    Relation P := by
  let I := Ideal.span {g}
  have hi : I ≤ (P:Ideal (𝓞 E)) := (Ideal.span_singleton_le_iff_mem _).mpr
    (((Ideal.isPrime_of_prime hP).mem_or_mem (he.symm ▸ hm : g*h ∈ (P:Ideal (𝓞 E)))).resolve_right hh)
  have ip : (p:𝓞 E) ∈ I := Ideal.mem_span_singleton.mpr ⟨h,he.symm⟩
  have ine : I ≠ ⊥ := by
    intro h0
    rw [h0,Ideal.mem_bot] at ip
    exact hp.ne_zero (by exact_mod_cast ip)
  let S := 𝓞 E ⧸ I
  let j := Ideal.Quotient.mk I
  let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (fun e => (Ideal.isPrime_of_prime hP).ne_top (top_unique (e ▸ hi)))
  let : Fact p.Prime := ⟨hp⟩
  let : CharP S p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast j]; exact Ideal.Quotient.eq_zero_iff_mem.mpr ip)
  let : Algebra (ZMod p) S := ZMod.algebra _ _
  let : Finite S := Ring.HasFiniteQuotients.finiteQuotient ine
  have hgen := generated hd hb j Ideal.Quotient.mk_surjective h2 hq
  have hint := IsIntegral.of_finite (ZMod p) (j b)
  have hav : aeval (j b) (A.map (algebraMap ℤ (ZMod p))) = 0 := by
    have h0 : j (aeval b A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr hg)
    rw [aeval_def,eval₂_map]
    rw [aeval_def,hom_eval₂] at h0
    convert h0 using 2
    exact RingHom.ext_int _ _
  have hcard : absNorm I ≤ absNorm (P:Ideal (𝓞 E)) := by
    rw [hn,Ideal.absNorm_eq_natCard]
    change Nat.card S ≤ p^f
    rw [Module.natCard_eq_pow_finrank (K:=ZMod p),Nat.card_eq_fintype_card,ZMod.card,
      (PowerBasis.ofAdjoinEqTop hint hgen).finrank,PowerBasis.ofAdjoinEqTop_dim]
    exact Nat.pow_le_pow_right hp.pos ((natDegree_le_of_dvd (minpoly.dvd _ _ hav)
      (ha.map _).ne_zero).trans (natDegree_map_le.trans hf))
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hi
  have hj := congrArg absNorm hJ
  rw [map_mul] at hj
  have hpos : 0 < absNorm J := Nat.pos_of_mul_pos_left (hj ▸ Ideal.absNorm_pos_of_nonZeroDivisors
    (⟨I,mem_nonZeroDivisors_of_ne_zero ine⟩ : (Ideal (𝓞 E))⁰))
  have hle : absNorm J ≤ 1 := by
    apply Nat.le_of_mul_le_mul_left _ (absNorm_pos_of_nonZeroDivisors P)
    rw [← hj,mul_one]
    exact hcard
  rw [Ideal.absNorm_eq_one_iff.mp (show absNorm J = 1 by omega), Ideal.mul_top] at hJ
  left
  rw [(ClassGroup.mk0_eq_one_iff P.prop).mpr ⟨g,hJ.symm⟩]
  exact ⟨1,(one_mul 1).symm⟩

end Fermat547.CHigh


namespace Fermat547.CHigh
open Polynomial NumberField Ideal Fermat547.Certificate
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] {b x y : R} {n m p f u v : ℕ}

theorem Enc.eq (hx : Enc b x (u:Z) n) (hy : Enc b y (v:Z) m)
    (h : u % modulus = v % modulus) (hl : n+m ≤ 2^105) : x = y := by
  have hz := hx.sub hy
  rw [(ZMod.natCast_eq_natCast_iff _ _ modulus).mpr h, sub_self] at hz
  exact sub_eq_zero.mp (hz.sound hl)

def elem (b : R) := digits b radius 47

theorem encWord (b : R) (u : ℕ) : Enc b (elem b u) (word u:Z) (47*radius) := by
  rw [word,Nat.cast_sub ((show offset radius ≤ modulus by decide).trans (Nat.le_add_left _ _)),Nat.cast_add,ZMod.natCast_self,add_zero]
  exact encVec b (by decide : 0 < radius) _

theorem encMonic (b : R) (hn : n ≤ 4) (u : ℕ) :
    Enc b (b^n + digits b 512 n u) (monicWord n u:Z) (1+n*512) := by
  have hx := encDigits b (by decide : 0 < 512) n 0 u (by omega)
  rw [pow_zero,pow_zero,mul_one,mul_one,packed,Int.cast_sub,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,Int.cast_natCast] at hx
  have ha := Enc.atom (b:=b) 1 n (by omega)
  rw [Int.cast_one,Int.cast_one,one_mul,one_mul,Int.natAbs_one] at ha
  have he : (base^n-1)/(base-1) = ones n := by interval_cases n <;> decide
  have hl : 512 * ones n ≤ modulus := by interval_cases n <;> decide
  rw [monicWord,he,Nat.cast_sub (hl.trans (Nat.le_add_left _ _)),Nat.cast_add,
    ZMod.natCast_self,add_zero,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,add_sub_assoc]
  exact ha.add hx

noncomputable def poly : ℕ → ℕ → ℤ[X]
  | 0, _ => 0
  | n+1,u => C ((u % 1024:ℕ) - (512:ℤ)) + X * poly n (u/1024)

theorem poly_deg (n u : ℕ) : (poly n u).degree < n := by
  induction n generalizing u with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly]
    apply lt_of_le_of_lt (degree_add_le _ _)
    apply max_lt
    · exact lt_of_le_of_lt degree_C_le (by exact_mod_cast Nat.succ_pos n)
    · rw [degree_mul,degree_X,Nat.cast_succ,add_comm (1:WithBot ℕ)]
      exact WithBot.add_lt_add_right (by simp) (ih _)

theorem poly_val (b : R) (n u : ℕ) : aeval b (poly n u) = digits b 512 n u := by
  induction n generalizing u with
  | zero => simp [poly,digits]
  | succ n ih =>
    rw [poly,digits,map_add,aeval_C,map_mul,aeval_X,ih,algebraMap_int_eq,
      Int.coe_castRingHom]
    simp only [Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,Nat.cast_ofNat]

def dotAt (b : R) : List HighRow → R
  | [] => 0
  | r::rs => elem b r.weight * elem b r.cofac + dotAt b rs

theorem encDot (hb : b^47 = 2) (rs : List HighRow) :
    Enc b (dotAt b rs) (dot rs:Z) (rs.length * (2*(47*radius)*(47*radius))) := by
  induction rs with
  | nil => simpa [dot,dotAt] using Enc.num b 0
  | cons r rs ih =>
    rw [dotAt,dot,Nat.cast_add,Nat.cast_mul,List.length_cons,Nat.succ_mul,add_comm (rs.length*_)]
    exact ((encWord b _).mul hb (encWord b _)).add ih

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem highPrincipal (hd : Module.finrank ℚ E = 47) (hb : z^47 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 47) (hl : p ≤ 707) (hf : f ≤ 4)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p^f) (ok : HasRows p f) : Relation P := by
  obtain ⟨rs,t,hs⟩ := ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hs
  have hsum : dotAt z rs = 1 + p * elem z t := by
    have right := (Enc.num z 1).add ((Enc.num z p).mul hb (encWord z t))
    rw [Nat.cast_one,Nat.cast_one] at right
    refine (encDot hb rs).eq (m:=1+2*p*(47*radius)) (v:=1+p*word t) ?_ hs.2 ?_
    · rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]; exact right
    · have := hs.1.1; unfold radius; omega
  have hex : ∃ r ∈ rs, elem z r.cofac ∉ (P:Ideal (𝓞 E)) := by
    by_contra! hall
    have aux (s : List HighRow) (hs : ∀ r ∈ s, elem z r.cofac ∈ (P:Ideal (𝓞 E))) :
        dotAt z s ∈ (P:Ideal (𝓞 E)) := by
      induction s with
      | nil => exact zero_mem _
      | cons r s ih =>
        exact add_mem (Ideal.mul_mem_left _ _ (hs _ (by simp))) (ih fun r hr => hs r (by simp [hr]))
    have ha := aux rs hall
    rw [hsum] at ha
    exact (Ideal.isPrime_of_prime hP).ne_top ((Ideal.eq_top_iff_one _).mpr
      (by simpa using sub_mem ha (Ideal.mul_mem_right (elem z t) _ hm)))
  obtain ⟨r,hr,hh⟩ := hex
  have hv := hs.1.2 r hr
  simp only [HighRow.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
  have hdg := hv.1.1.2.trans hf
  have he : elem z r.gen * elem z r.cofac = (p:𝓞 E) := by
    have hx := (encWord z r.gen).mul hb (encWord z r.cofac)
    rw [← Nat.cast_mul] at hx
    exact hx.eq (Enc.num z p) hv.1.2 (by unfold radius; omega)
  have he' : (z^r.degree + digits z 512 r.degree r.coeff) * elem z r.cofac =
      (p:𝓞 E) * elem z r.quot := by
    have hx := (encMonic z hdg r.coeff).mul hb (encWord z r.cofac)
    have hy := (Enc.num z p).mul hb (encWord z r.quot)
    rw [← Nat.cast_mul] at hx hy
    exact hx.eq hy hv.2 (by unfold radius; omega)
  apply principal hd hb hp h2 hq hP hm hn he hh (X^r.degree + poly r.degree r.coeff)
    (monic_X_pow_add (poly_deg _ _))
  · apply le_trans (natDegree_add_le _ _)
    rw [natDegree_X_pow]
    exact max_le hv.1.1.2 ((natDegree_le_of_degree_le (poly_deg _ _).le).trans hv.1.1.2)
  · rw [map_add,aeval_X_pow,poly_val]
    refine ⟨elem z r.quot,mul_right_cancel₀ (show elem z r.cofac ≠ 0 from fun hz => hh (by rw [hz]; exact zero_mem _)) ?_⟩
    rw [he',mul_right_comm _ (elem z r.quot),he]

end Fermat547.CHigh

noncomputable section
namespace Fermat547.Cert
open NumberField Ideal Fermat547.Certificate
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem rows281 : CHigh.HasRows 281 2 := by
  refine ⟨[
    ⟨1,0x1f8,0x4000000019dffffffff4300000000557fffffffdd400000000cdffffffffc3000000000680000000093ffffffff5e000000007effffffffaa8000000033bfffffffe260000000102ffffffff7b80000000423fffffffdfe00000000eaffffffff9b8000000028bffffffff2a000000003700000000007ffffffff0c00000000fdffffffff4f00000000767fffffffbbc0000000261fffffffebb00000000ab7fffffffadc0000000281fffffffee900000000757fffffffd3400000000f9ffffffffd4fffffffff4800000001b3fffffffe9200000000faffffffff68800000005abfffffffcea00000001a6ffffffff29,0x3fffffffe8200000002c90000000026800000000bc00000002e1fffffffe54ffffffffe67fffffff983fffffffbf60000000160fffffffeea800000000c40000000302000000010700000000cd7fffffffe93fffffffea60000000126ffffffff1b7fffffffb73ffffffff51ffffffff7300000001138000000074c00000002ca000000048affffffff7f800000002e3fffffffe55fffffffb82fffffffe7f7ffffffe603fffffffcfe000000011cfffffffef380000001494000000079e0000000419000000021b7fffffffa440000000359fffffffe02fffffffd857ffffffff53fffffff8ddfffffffffb0000000101,0x40000000011ffffffffecffffffffff80000000003ffffffffea000000000d00000000008000000002c0000000021fffffffff5000000000880000000003ffffffffedfffffffffafffffffffa8000000000c000000000dfffffffff700000000068000000002400000000060000000006fffffffff97ffffffffd3fffffffff5ffffffffdf00000000047ffffffffec0000000006000000001f0000000008800000000bc0000000019fffffffff7000000000a7ffffffff7bffffffffd1ffffffffe6fffffffff080000000033ffffffffe6000000000b00000000127fffffffffc00000000360000000002fffffffff8,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000046⟩,
    ⟨2,0x62240,0x400000003e2000000020100000000f88000000082c0000000422000000022d0000000110800000008a40000000442000000023700000001248000000096400000004b6000000024f000000013280000000994000000050e000000027b000000014b80000000a24000000055200000002a3000000015b80000000abc000000059200000002d9000000017480000000bb400000005c200000002f3000000017f80000000ccc000000064a0000000335000000018d80000000d14000000068e000000037700000001b580000000dec00000006ea000000039300000001d280000000e9c000000077e00000003bf00000001f7,0x3fffffff229fffffffb82ffffffff2b80000000003fffffffdde000000034900000002d0800000018bc00000007f2000000061d000000015f80000000fb3fffffff921fffffffd4afffffffeef7ffffffe0d3ffffffe9fdffffffff1cfffffffcf57ffffffe843ffffffff6e000000050affffffffdc80000000f240000001116000000058cffffffff31800000010a3fffffffd15fffffffb8efffffffd5e7ffffffec63fffffff8a5fffffffd92fffffffe50800000014a40000000e3e00000003c7000000030c80000002cb40000000d49fffffffe75000000032180000000a33ffffffe919fffffff8c2fffffffeed,0x400000000adffffffffb0ffffffffcf800000001e3fffffffcc1fffffffe5effffffff547fffffffef3fffffffc9e000000003cffffffff788000000096c00000000be0000000045000000016780000000bb3fffffffbb6000000026100000000937fffffffb2bfffffffb920000000148ffffffff2d7fffffff4f3ffffffff2600000001f8fffffffeed8000000063c000000031a00000001390000000071800000001cc000000006200000000e8fffffffe877fffffff89c0000000011fffffffe4cfffffffe527fffffffed40000000465fffffffcfd0000000026800000015cc00000000f5ffffffff3900000002b2,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff31000000000a⟩,
    ⟨2,0x65240,0x4000000000a000000001affffffffff7ffffffffd3fffffffffe0000000018fffffffffe7ffffffff9c00000000260000000016fffffffffc7ffffffffa4000000000e0000000020fffffffffa7ffffffffac000000001e0000000012fffffffff97ffffffffac00000000320000000018fffffffff47ffffffff9c000000002a000000001afffffffff37ffffffffb4000000002a000000000cfffffffff37ffffffffa4000000004a000000000affffffffea7ffffffffcc000000002e0000000016ffffffffee7ffffffffbc0000000059fffffffff8fffffffff180000000004000000004e0000000010ffffffffe3,0x3fffffffcba000000059cfffffffeab7fffffffad400000003cdfffffff9dcfffffffd537fffffffdc3fffffff455fffffffa11000000023c7ffffffedec00000000d600000004ecfffffffef97fffffff23c000000062dfffffff7c8fffffffc63800000000c3ffffffee01fffffffd4f00000001f47fffffff503ffffffff4600000006d2fffffffcf77fffffffbebfffffffe55fffffff696fffffffcf87fffffff8fbffffffeb35ffffffff51000000005b7fffffff76400000009a60000000232fffffffe538000000010bfffffff48dfffffff480ffffffff1e7ffffffced3fffffff51e0000000154fffffffeff,0x3fffffffaee000000024cfffffffff37fffffffbd4000000058e00000000a8ffffffff7d8000000086400000001f1fffffffceb00000001617fffffffb53fffffffc6600000001e7000000006f7fffffff80400000007ae00000000e8ffffffff2080000000dfbfffffffe01fffffffde100000000f97fffffffe2bfffffffa8e00000003e2ffffffff818000000003c00000006d2000000002effffffffa180000000e63fffffffbcdffffffff9100000000817fffffff6ac000000007e00000001caffffffff8f800000008e40000000639fffffffe0500000002277fffffffd33fffffffc7e0000000111000000006c,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff7d000000006e⟩,
    ⟨2,0x66640,0x3fffffffffa00000000010000000000800000000140000000009fffffffffcfffffffffe7fffffffff3fffffffffe000000000700000000027fffffffffbfffffffff9fffffffff8fffffffffe8000000000c0000000006000000000500000000017ffffffffebfffffffff1fffffffffb000000000080000000024000000000a0000000000fffffffffe7ffffffffdbfffffffffe0000000002ffffffffff800000000140000000001fffffffffaffffffffff7fffffffff400000000020000000006ffffffffff7ffffffffebfffffffff9fffffffffd00000000028000000001bfffffffffdfffffffffafffffffffb,0x3fffffe6ade000000486b00000061c57fffffe9153fffffe72160000006661000000624e7fffffe0b8bfffffe81ea0000008c750000005ed57fffffd9103fffffe9026000000b3e50000005b5f7fffffd090bfffffeaea2000000d51100000054cb7fffffc8b3bfffffed9c2000000f52d000000489c7fffffc0473ffffff107200000118d3000000377e7fffffb7c93ffffff466200000138e9000000273d7fffffaeabbffffff8cba0000014cfd000000131c7fffffa88bbffffffd7fe00000162befffffff75e7fffffa350c0000003ca20000017406ffffffdbb97fffff9de74000000ab02000001821affffffc0fb,0x3ffffff7009ffffffc87f00000026b78000000d1abffffff5bb9ffffffcecf0000002cfb8000000a823ffffff435dffffffd9eb00000031d18000000825bffffff29a5ffffffe551000000374980000004d83ffffff182dfffffff1950000003b97800000011b3ffffff0a4a00000001b50000003f0a7ffffffcb6bfffffefc5e0000001641000000416a7ffffff8563fffffef0e6000000295900000044757ffffff30e3fffffef1ea0000003c97000000446e7fffffee3b3fffffef2b600000055cf00000042097fffffe871bfffffefc920000006def0000003fce7fffffe22abffffff0b0200000084b30000003c28,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffffb90000000026⟩,
    ⟨2,0x67a40,0x400004dbe0600001d3be0ffffeafdc67ffff92f67400005a3f8a00001903ccffffe7ea0e7ffffa6039c0000664742000013b39cffffe4ff337ffffbd7c6c000071806600000d46f6ffffe253327ffffd9670c00007b8ff2000005bf86ffffdffd617fffff9b00c0000841679fffffd2564ffffde161b800001e288c00008ab161fffff38808ffffdcb631800004683a400008efcc9ffffe8feb2ffffdbf6938000072540c00009095cdffffdda8c4ffffdbefad80000a10adc00008f1cc5ffffd1ae58ffffdcb8bd80000d1f6bc00008a379dffffc54030ffffde674f800010442bc0000819545ffffb897b4ffffe10e5b,0x3fffffff7f2000000008f00000001697fffffffda40000000136000000005cffffffff757ffffffeedbfffffffc75fffffffd8700000001427fffffffb9c000000022600000001f7000000005e7ffffffeb140000000412000000009b00000000b37ffffffff0c0000000aa1fffffffe47000000000e7fffffff05c00000004c5fffffffedb000000004b8000000059c0000000a4dfffffff98cfffffffeb97fffffff7fbfffffffaf1fffffff86700000002b2800000002340000000125fffffffcbf00000001097fffffffab3fffffffd2dffffffff1d00000003ce800000005bbfffffffb8e000000020900000000a5,0x3fffffffdcdffffffff25000000006d7fffffffea400000000060000000073000000009f7fffffffe8c00000000f1fffffffe8f000000007b7fffffffd8bffffffff22000000002d00000001007fffffff86c0000000085ffffffffa700000000367fffffff85c00000003a1ffffffff8f00000000b37fffffff91c00000001e5ffffffff8affffffffd57fffffffa0400000006d5ffffffff6b000000000e8000000019c0000000431fffffffc6500000000857ffffffffac000000028dfffffffe890000000077800000000c40000000009fffffffd27000000009d80000000473fffffffd95fffffffffd000000018e,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000130000000085⟩,
    ⟨2,0x69a40,0x40000000001fffffffff70000000003800000000040000000009fffffffff9000000000380000000023fffffffffdffffffffff00000000028000000003bfffffffffa000000000900000000038000000004c0000000002000000000100000000068000000001c0000000001fffffffff90000000008800000000040000000001fffffffffb000000000480000000013ffffffffea0000000001000000000280000000033ffffffffee000000000b000000000780000000033fffffffffe0000000005000000000b8000000000c000000000e0000000001000000000e8000000000bfffffffffa00000000070000000005,0x3fffffff8bdfffffffdb900000004d08000000126bfffffffbd60000000753000000021b7fffffff06bfffffffd720000000046fffffffd537ffffffeb3bfffffffbb9fffffffaf4ffffffff747fffffff9cbfffffffc46000000084b000000027a7fffffffad40000000f160000000ab8fffffffd6a7fffffff2bc000000100dfffffff8d2fffffffa3d800000007d3fffffffbadfffffff394ffffffffd28000000151bfffffffa2a00000005710000000480800000015840000000d16000000030900000000b380000000873fffffffa55fffffff35cffffffff677fffffffbb3ffffffdb55fffffffd330000000503,0x3ffffffffe1fffffffc6b000000005b800000006fbfffffffa66000000004f000000011a7fffffffe1bffffffff3600000001c300000000387fffffffdf40000000241ffffffff33000000001f8000000011bfffffff9e2000000004d00000000c97fffffff553fffffffc8a0000000416fffffffff57fffffff29c000000082e0000000210fffffffe5f8000000046400000006f9fffffffd4effffffff1c800000008a3fffffffb41fffffffe61000000002d7fffffffc94000000010e0000000040ffffffffd18000000056400000006cdfffffffd8100000000018000000167bfffffff985fffffffc21000000024c,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000001090000000043⟩,
    ⟨2,0x74a40,0x3ffffffffb9ffffffffe2fffffffff07ffffffff8bffffffffc9ffffffffdafffffffff07ffffffff73ffffffffb9ffffffffe2ffffffffed7ffffffff7bffffffffb1ffffffffd6fffffffff07ffffffff6bffffffffb1ffffffffdeffffffffe87ffffffff63ffffffffb9ffffffffd4ffffffffed7ffffffff53ffffffff9dffffffffd6ffffffffe97ffffffff5bffffffffa9ffffffffcaffffffffea7ffffffff2bffffffffa5ffffffffd4ffffffffe57ffffffff43ffffffff89ffffffffcaffffffffeb7ffffffff03ffffffffa1ffffffffc6ffffffffdd7ffffffff4bffffffff81ffffffffc8ffffffffe5,0x40000000c09fffffff0c6fffffff7d9800000013d400000030d20000000698fffffff6d57ffffffbebc0000000b52000000100afffffffce87ffffffaee3fffffff0460000001279000000080f7ffffffc523ffffffd74600000002eb0000000e14800000034ebffffffde39ffffffed4f00000002f0800000058f3fffffff58dffffffe87afffffffd38800000074240000003f91fffffff882fffffff35e7ffffffe5c400000034f60000000d64fffffff4b57ffffffab64000000169a00000021fd00000000d67ffffff8793ffffffda0e000000187b00000012c57ffffffdd0bffffffbbb1fffffff0fd0000000b1d,0x4000000079dffffffff38fffffffdc87fffffff4a400000008d60000000472ffffffff427ffffffedabfffffffd4a000000049900000000f17fffffff2f3fffffff67e000000018500000003017fffffffffbfffffff5f9fffffffc1b0000000218800000016dbfffffffe79fffffffadcfffffffed78000000175c0000000549fffffffba8fffffffd0c8000000058c00000010c20000000268fffffffdb57ffffffe8e4000000078600000006acffffffff2e7ffffffe5d3fffffffa0a000000075d000000029f7fffffff15bffffffef9dffffffff6700000004ee80000000e33fffffff585fffffff8fd000000017e,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000a8ffffffff75⟩,
    ⟨2,0x76e40,0x4000270487a00017d7f16ffff5251f57fffa3a91c40002fd9e0a000162737affff2ed8927fffabd3cac00038b54aa00013c002cffff0ba93d7fffb6ebbcc00041643b2000109963efffee998fb7fffc50e88c00049aed660000cada10fffec991037fffd64bd5c000515888e00007fabfcfffeac8bfa7fffeaa34d40005820ca2000028307efffe9392808000020296c0005dc41a1ffffc4d7c6fffe7fb6e680001c437ec00061fd239ffff5664e2fffe72102b8000392a57c0006486125fffeddf384fffe6bb45b80005864a44000651a1c5fffe5cfcbafffe6db20d800079881ec00063772f1fffdd55a48fffe79095f,0x40000000b660000000aa1000000046f8000000207c0000000a1e0000000368fffffffef57fffffffbfbffffffff3dffffffffd9000000009480000001abc000000083a000000058d000000063e800000017c40000001212000000090b00000000107fffffff3a3fffffffc8dfffffff99efffffffea38000000243c00000011fe00000010a7000000071380000002cdc0000000681ffffffffe100000000297ffffffeed3fffffffcae00000002af00000001d7800000010ac0000001e56000000092f000000063080000004ea40000000b12000000029b00000000a77ffffffde2bfffffff00a0000000499000000014f,0x3ffffffffde0000000149000000007c800000004cc0000000166000000010cffffffffd47ffffffff4bffffffffe1ffffffffd6ffffffffb3800000004040000000081ffffffffa5000000010c800000000cc00000001be000000020900000000377fffffffe0400000000e1fffffffef0ffffffff1c800000003c3ffffffffd200000001f900000000e1800000008840000000185ffffffffeb00000000517fffffffd03fffffffe920000000025000000002c7fffffffbf400000004960000000089000000002080000000f0c00000001da000000006500000000b17fffffffc93fffffffb2e00000000beffffffff96,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000f5000000002f⟩,
    ⟨2,0x7ce40,0x3fffffffff6000000000500000000007ffffffffec000000000a0000000000fffffffffd800000000140000000009fffffffffb000000000380000000023fffffffff6000000000100000000057ffffffffe3fffffffffa0000000008fffffffffe7ffffffffe40000000011fffffffffefffffffffd800000000140000000009fffffffffd000000000380000000013fffffffffa000000000300000000037ffffffffdc00000000060000000008fffffffffa7fffffffffc000000001dfffffffff2fffffffffe8000000004bfffffffff5fffffffffb000000000a7fffffffffbffffffffee000000000cffffffffff,0x4000013431dfffffe751cfffffb176680000090c84000013ed65fffffd0024fffffaf8f9800000f1d3c000014324dfffffb6ae8fffffaf36280000159e3400001412a1fffff9bfeefffffb0ab1800001c6f2400001379edfffff8052cfffffb41928000023748400001258a1fffff63e18fffffb997e800002a8734000010afadfffff47c1afffffc186580000318bc400000e69f1fffff2c252fffffcbc8f8000038524400000b8881fffff11cfcfffffd87e3800003e9c040000080831ffffef9c8afffffe7e5a80000445ce4000003e675ffffee4732ffffff994380000493a4bffffff27d5ffffed2dd5000000dbc7,0x400000475c20000001c64fffffed8f180000002cac000004be9dffffffcba4fffffec9188000001822c000004f3b9ffffff7158fffffebe2a8000002fa3c0000051459ffffff0f7efffffeb93f80000048f7c0000051b51fffffea72cfffffebb1880000063d2400000504c9fffffe3900fffffec4458000007fa74000004cf71fffffdc85efffffed6448000009c32c0000047629fffffd561afffffef0f8800000b8c74000003f815fffffce4c2ffffff152c800000d488c0000035305fffffc77b4ffffff43d9800000ef50400000285b9fffffc10e4ffffff7c0080000107d0c0000018fb5fffffbb3d6ffffffbe96,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffffbd0000000085⟩,
    ⟨2,0x7f240,0x40000000002000000000100000000028000000000c0000000002000000000500000000007fffffffff400000000020000000000fffffffffe7fffffffff3fffffffff9ffffffffff000000000480000000024000000000a0000000002ffffffffff7ffffffffebfffffffff9fffffffffd00000000008000000000bfffffffffa000000000100000000038000000001400000000060000000002ffffffffff800000000040000000009fffffffff8fffffffffd7fffffffff3fffffffffa000000000100000000068000000002c0000000011fffffffffefffffffffb7ffffffffebfffffffffdfffffffffcffffffffff,0x3ffff0b65e1ffffd2cd39000040838780000973383fffef118e1ffffe23fdd000046c31b80000542713fffed99f2dfffff450eb00004c31768000006cffbfffec5dd72000008e5e900005094fd7ffffaf9ff3fffeb6c32e00001fdc8d000053b1cf7ffff4f531bfffead304a000038fb810000554e947fffee6f5b3fffeaa193e000053f5270000552f027fffe77e7a3fffeae5772000070698500005321d07fffe03c06bfffebac31e00008de21900004eee4e7fffd8cabc3fffed016420000abd7490000486ca27fffd14c113fffeeef9ca0000c9a83300003f75e87fffc9ed4cbffff17e6ae0000e6a3b9000033f0db,0x3ffffca7ebdfffff400e900000e2ef88000029b9f3ffffc4276dfffff748cd00000fb47b800001b618bffffbe5ec9fffffb2cff0000110fe0800000a9f23ffffb958d5ffffffa935000012340b7fffff78553ffffb54c3e000004b77f00001313367ffffe237c3ffffb26cd200000a4cad000013a00f7ffffcaeb7bffffb0f39a0000105919000013cc6c7ffffb1e913ffffb11422000016c8ab0000138c8b7ffff978583ffffb3023a00001d8281000012d2b07ffff7c3823ffffb6eb8a000024695500001194fa7ffff6073cbffffbcfa9200002b5a4300000fc95f7ffff44d783ffffc54f8e0000322e4900000d68f8,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff0affffffff7c⟩,
    ⟨2,0x82e40,0x400000000020000000004fffffffffd800000000040000000005fffffffffd00000000038000000001bfffffffff6000000000500000000007fffffffff3fffffffff9ffffffffff00000000018000000000c00000000120000000000fffffffffd8000000001c0000000005fffffffff900000000037ffffffffebfffffffffa0000000006ffffffffff7fffffffffc000000000a0000000006ffffffffff7ffffffffec0000000005ffffffffff000000000080000000033ffffffffedfffffffffd00000000047ffffffffec00000000020000000006ffffffffff8000000001c0000000009fffffffffefffffffffb,0x3fffffffb0200000006f70000000233800000011d3fffffff4d9fffffffbe4fffffffabe7ffffffe133ffffffef26000000062b000000043e80000002a0c00000000060000000160fffffffec6800000001d3fffffff84e00000006c900000003a1800000019d3ffffffeec9fffffff50cfffffff9467ffffffec0bfffffff82a00000004cf00000005c68000000355400000006fdfffffffb7efffffffd908000000076c000000081a0000000607000000031e80000000a33fffffff4f9ffffffed18fffffff7cd7ffffffd71c0000000e860000000847000000068a80000001cc40000001055fffffffaa2fffffffc95,0x3ffffffff7200000001c7000000009480000000323fffffffd11fffffffea0fffffffea37fffffff7c3fffffffcb600000001c7000000012c8000000099c000000001a0000000038ffffffffb97ffffffffebfffffffed600000001db00000000f080000000463fffffffb21fffffffcf6fffffffe5d7fffffffaebfffffffeae0000000199000000019580000000ca40000000135fffffffecaffffffff7d8000000026c000000025e00000001a100000000c080000000133fffffffbe5fffffffb04fffffffdf27fffffff7f4000000040e000000026d00000001a5800000007c40000000341fffffffe7effffffff26,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffffa4ffffffff9d⟩,
    ⟨2,0x83a40,0x3fffffffffe000000000100000000008000000000bfffffffffa0000000001000000000280000000003fffffffffe000000000300000000008000000000bfffffffffe000000000300000000017fffffffff400000000060000000002ffffffffff80000000003fffffffffe0000000002ffffffffff7fffffffffc0000000005fffffffffefffffffffe8000000001400000000020000000000ffffffffff80000000004000000000dfffffffffd00000000018000000000bfffffffffe00000000010000000001800000000040000000001fffffffffd000000000280000000003fffffffff60000000004ffffffffff,0x3ffffffec11fffffff0750000000f1c7ffffffbe63ffffffe42a0000002118fffffff3ba7ffffffdac40000004645ffffffe008ffffffff9c80000008c3bffffffb1f600000008970000000f417ffffff519c000000260a00000017d2ffffffe9c080000006c7c0000001c01ffffffd4790000000fe180000001653ffffffb392000000235effffffff9d7ffffff7b2c00000047c1fffffffa54fffffff21180000008d1bfffffff07dffffffe82d00000010997ffffffdc9bffffffce6a0000001f24fffffffbf47ffffff94a400000046e5fffffff864fffffff0d78000000a893ffffffe67dffffffdeb5000000198b,0x3fffffffa21fffffffde900000003027ffffffeec3fffffffcca0000000648fffffffd097fffffffe140000000cd1fffffff8cf00000000b78000000184bffffffef4e0000000353000000026c7ffffffdc6c0000000aba000000034efffffffba280000001ae40000000245fffffff7b100000003b07fffffffdfbfffffff21e00000007e6ffffffff267ffffffe8d40000000f95fffffffd72fffffffdb180000001e43fffffffa55fffffffc3300000003847fffffff373fffffff7c20000000698fffffffe797ffffffee840000000f2dfffffffce8fffffffd9380000002363fffffff73dfffffffae50000000544,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000c50000000034⟩,
    ⟨2,0x85640,0x40000000009fffffffff6fffffffffd8000000001c0000000009ffffffffff00000000008000000000c0000000001ffffffffff00000000018000000001bfffffffffdfffffffff900000000028000000003c0000000001fffffffff50000000000800000000240000000001fffffffffd000000000180000000013fffffffffdfffffffffd000000000180000000013fffffffff5fffffffffb000000000680000000033ffffffffedfffffffff5000000000480000000033fffffffffdfffffffffd00000000028000000001400000000020000000001000000000380000000003ffffffffe60000000001000000000b,0x3ffffffeeb5fffffffc46fffffffea87ffffffe8bc00000008e6000000028b0000000021800000027a40000000bf5fffffffde100000001337ffffffee83ffffffee220000000016fffffffc6a7ffffffe68c0000000d22000000040f000000021580000002b9400000001e1fffffffefd000000029e7ffffffd8d3ffffffea91fffffffe1efffffffc277fffffffba400000010b5ffffffffff00000003f4800000039f3ffffffffcdffffffff5d00000000197ffffffc9a3fffffff455fffffffe14fffffff8e3800000009d400000012ce0000000379000000054c800000030a3fffffff6ae0000000714ffffffff31,0x3fffffffb7dfffffffeeeffffffff7c7fffffffc14000000026a00000000a3000000006980000000acc000000026dffffffffaf00000000187fffffff95bfffffffbe5ffffffff76fffffffef57fffffffc3c00000003a2000000014700000000e280000000a340000000052000000002100000000367fffffff3dbfffffffac9fffffffefeffffffff198000000018400000003de00000000a5000000017180000000d2bffffffffddffffffffd2ffffffff817fffffff1dbfffffffcf5fffffffe82fffffffe7d8000000051c00000004e200000001a100000001a7800000009cbfffffffeee000000016effffffff28,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff8b000000007e⟩,
    ⟨2,0x87a40,0x3fffffffff2000000000900000000037fffffffff40000000009fffffffffcfffffffffc800000000240000000001fffffffffb000000000480000000003fffffffffa0000000006fffffffffc7ffffffffe40000000016000000000100000000008000000002bfffffffff1fffffffff900000000037ffffffffec0000000002000000000afffffffffc800000000040000000015fffffffff4fffffffffd8000000001bfffffffff6000000000b00000000077ffffffffd400000000020000000006fffffffffa8000000001c0000000011fffffffff700000000058000000001bffffffffe20000000004ffffffffff,0x3fffffff51dfffffff8c0fffffffc837ffffffe303fffffff4ddfffffffa78fffffffdc87ffffffe4bbfffffff0f1fffffff6acfffffffba57ffffffe583fffffff4f5fffffffac6fffffffd337ffffffdc2bffffffed61fffffff61efffffffc347ffffffe4abfffffff1f1fffffff80afffffffb5c7ffffffdc2bffffffee95fffffff7d4fffffffc4b7ffffffe1bbffffffe845fffffff4bcfffffffa6b7ffffffdccbfffffff1e5fffffff99cfffffffb9b7ffffffcef3ffffffe4f9fffffff370fffffffa2d7ffffffe08bffffffeeddfffffff60efffffffa3f7ffffffcd0bffffffe3f9fffffff508fffffffb0d,0x3fffffffbedfffffffd94fffffffecf7fffffff6f3fffffffc41fffffffe3effffffff1e7fffffff673fffffffa85fffffffcecfffffffea57fffffff78bfffffffc55fffffffe2efffffffede7fffffff3bbfffffff999fffffffceafffffffec27fffffff6abfffffffb09fffffffd2afffffffe737fffffff403fffffffa3dfffffffd52fffffffebb7fffffff3e3fffffff81dfffffffc36fffffffe3f7fffffff4e3fffffffb5dfffffffd90fffffffe527ffffffeee3fffffff715fffffffbdefffffffe3d7fffffff50bfffffff9e5fffffffc76fffffffdfc7ffffffee43fffffff735fffffffc68fffffffe44,0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000110ffffffff77⟩,
    ⟨2,0x89240,0x3ffffffffda000000008f00000000187fffffffddbffffffff6a000000007f00000000367fffffffe53ffffffff020000000055000000004b7ffffffff23fffffffeae000000001700000000588000000002bfffffffe95ffffffffcf00000000588000000015bfffffffeb9ffffffff8b00000000488000000027bffffffff19ffffffff49000000002a80000000333ffffffffa5ffffffff2100000000008000000038c0000000055ffffffff1effffffffd280000000354000000011dffffffff40ffffffffa78000000028c00000001b9ffffffff86ffffffff828000000012c0000000219ffffffffeaffffffff71,0x40000000399fffffff91d00000000ac7ffffffdb8c0000000179fffffff6acffffffff847ffffffecf3fffffff48dffffffffa6fffffffb4b80000000583ffffffee02000000034cfffffffbf480000000563fffffff6e1fffffffd0700000000e77fffffff00c00000010edfffffffad100000004d67fffffff3f40000000f5200000000cd00000002ff80000001ecc00000000860000000becfffffffee28000000356bfffffffc760000000f0700000001788000000190c0000000c0dffffffff8b00000004587ffffffee3c00000018b9fffffff70b00000003fd7ffffffe0b400000003a5fffffffe9afffffffc8f,0x3ffffffff11fffffffe92ffffffff927fffffff7f3fffffffdf1fffffffdbcffffffff937fffffff8bbfffffffd3dfffffffeb8ffffffff007fffffffcb3fffffffcb1ffffffffb8ffffffff287fffffffedbfffffffd2dffffffff8afffffffff7800000000a4000000029a000000000d00000000ec8000000013400000003be00000000fb000000012d80000000754000000032a000000027b000000009980000000b7c000000031200000003d300000000bf800000008cc00000002b200000000ff00000000ba8000000022c0000000365fffffffef500000000697fffffff9cc000000006dfffffffed0ffffffff6c,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff850000000021⟩,
    ⟨2,0x8b240,0x3fffffffff9ffffffffff000000000080000000004000000000a000000000100000000018000000001c000000000e000000000700000000018000000001c000000000a000000000100000000007ffffffffebfffffffffe0000000000ffffffffff7fffffffff3ffffffffedfffffffffcfffffffffd7ffffffffe3fffffffffdffffffffff0000000002800000000140000000006000000000300000000018000000003400000000120000000005000000000380000000014000000000e000000000100000000007fffffffffbfffffffff60000000000fffffffffa7ffffffffcbfffffffff5fffffffffaffffffffff,0x3ffffffceba00000029f300000017c47ffffffacb3ffffffd31a00000030cb00000016bc7ffffff9993ffffffdbb200000037f700000015a07ffffff82a3ffffffe72e0000003ebd00000013417ffffff6d63fffffff326000000452d00000010867ffffff59e400000004520000004bd70000000d5f7ffffff4914000000161200000051ab000000097b7ffffff37f40000002a82000000560f00000005317ffffff2e8c00000041620000005b2500000000647ffffff274400000059160000005e80fffffffb147ffffff276c0000006ee6000000614afffffff5c17ffffff31340000008b1a0000006176fffffff0c3,0x4000000024200000010ed00000003be7ffffffdfac0000000562000000122500000003247ffffffde1c0000000992000000136900000002737ffffffdc940000000e46000000143100000001817ffffffdb9400000012fa00000014c900000000847ffffffdc9c00000018ee000000154cffffffff7c7ffffffde6c0000001ebe0000001564fffffffe487ffffffe0fc00000024b6000000150afffffffd247ffffffe6140000002b7200000014b0fffffffbed7ffffffebe400000031d200000013cafffffffabd7fffffff2cc000000379600000012c4fffffff9be7fffffffddc0000003dfe0000001140fffffff8d2,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff7effffffffbb⟩,
    ⟨2,0x8de40,0x3ffffffff62000000000f00000000287ffffffffcbffffffff5a000000001900000000297ffffffff9bffffffff56000000002500000000297ffffffff63ffffffff56000000003100000000287ffffffff2bffffffff5a000000003d00000000267fffffffeebffffffff62000000004b00000000237fffffffeabffffffff720000000059000000001f7fffffffe73ffffffff8a0000000069000000001b7fffffffe3bffffffffa6000000007900000000167fffffffe0bffffffffca0000000087000000000f7fffffffddbffffffffee000000009300000000077fffffffdac0000000012000000009afffffffffd,0x3fffffffb2200000003db00000001b87fffffffc740000000939fffffffedf00000000018000000074bfffffff7f5ffffffff6afffffffee07ffffffe9a4000000033dfffffffaa5000000002380000000c3bfffffffdce00000007c9000000002f800000008640000000815fffffffd4d00000001117fffffffa7bfffffff4e2000000017afffffffce57fffffff35c000000017dfffffff8a500000003027fffffffe9400000002c6000000086afffffffec780000001a14000000049dfffffffc4b00000001f57ffffffef8bfffffff76a000000017efffffffa627ffffffffa3fffffffb05fffffff9cb00000004ad,0x4000000006e000000018d0000000050800000002cc00000001a9ffffffffc1000000002c7fffffffe83fffffffdedffffffff68ffffffff337fffffffc1bfffffffea5fffffffed900000000548000000020c000000028e00000001db00000000418000000050c00000000cdffffffffcd00000000197fffffffa6bfffffffe01ffffffff1cfffffffefc7fffffffd9bfffffffd81ffffffff8100000000a7800000000e400000003ea0000000177000000005d800000007b3ffffffffa1ffffffffe900000000097fffffff8ebfffffffe8dfffffffe24fffffffeb57fffffffde3fffffffc820000000067000000009a,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff1f000000008b⟩,
    ⟨2,0x8ee40,0x4000e99baf20010db611efffbab42327ffbce7606c00141e39ee0010980ed2fffa41d8d77ffbec0d23c0019df17f6000fec3504fff8cc6f857ffc24f6914001fc292b6000ece9ffcfff751f80d7ffc7b5494c0025aae5a2000d3787a6fff5da60287ffcf0e3474002b7675da000b20ea30fff46e83157ffd86e1bc400310019c6000886e7b6fff31814117ffe3dfb23c00361f7e360005681d08fff1e181347fff1630664003aa9aa9a0001c5fb78fff0d5ce7080000ec2cac003e71a4f9fffda51b32fff000688a8001262049c004149362dfff90d85b0ffef6cf013800259d22f4004301cdc1fff40af582ffef26fc89,0x400000000c9fffffffe9d00000001158000000035bfffffff4c9fffffffc7500000003227ffffffee8bffffffed2a000000012d000000014c7ffffffe6cbfffffff67600000008fb00000001007ffffffea8c000000088600000006acfffffffe6c800000002d4000000167a0000000374fffffffc5b80000000acc00000011d5fffffffb4afffffffe9d8000000107c0000000549fffffff96cfffffffd98800000009c3fffffff64dfffffffc5500000000227ffffffff33fffffff195fffffff8cd00000001fc80000000bb3fffffffa9dfffffffe5f00000003cc8000000161bfffffff7fe000000018300000006ef,0x3ffffffff9e000000002500000000537fffffffc03fffffffc02000000007f000000003d7fffffff423fffffffc3a00000000caffffffffa07fffffff664000000019e0000000272ffffffffac7fffffffecc00000004ba00000000dcffffffffbc80000000a240000000685ffffffff44ffffffff78800000009e40000000211fffffffe5d000000001f800000005e3fffffffe69fffffffd80ffffffffb37fffffffe1bfffffffc41ffffffff38ffffffffff7fffffff9abfffffff9b9ffffffff3500000000c180000000063fffffffe26000000013f0000000170800000001b3fffffffeea000000034300000001a8,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000f000000001b⟩,
    ⟨2,0x92e40,0x40000000609fffffff68efffffffebf800000027c400000003d9fffffff598ffffffff5e80000002b640000000115fffffff4c5000000002180000002e33fffffffdd1fffffff43900000000fa80000002fdbfffffffa59fffffff3ed00000001da80000003093fffffff6d5fffffff3d100000002bf800000030dbfffffff321fffffff3d100000003b88000000307bffffffeefdfffffff40900000004d280000002ec3ffffffea69fffffff4bb00000005f980000002afbffffffe5e1fffffff5e9000000070e80000002573ffffffe1d5fffffff769000000080580000001f33ffffffde0dfffffff90f00000008f5,0x3fffffffdadfffffffb0efffffffec77fffffffd7c00000003fe000000053effffffffd07fffffff71bfffffffb9dfffffffd9cffffffffa480000000233fffffffccdffffffff8100000000d9800000005cbfffffffc7dfffffffda0fffffffd217fffffff21400000006560000000343000000019a8000000053bfffffff309fffffffa80ffffffffef7fffffffef40000000cf200000003d6ffffffff4e7fffffffd33fffffffe15fffffffe8700000000818000000056c00000001f600000004e9000000021a8000000034bfffffffd8dfffffffdc8fffffffd52800000006dc0000000c42000000041b00000003a3,0x3fffffffcd1fffffffe38ffffffffa4800000001a400000003b60000000116ffffffffa87fffffffb9bfffffffdb9ffffffff44fffffffffd7fffffffecbffffffff06000000005900000000627ffffffff6bfffffffde5fffffffdeafffffffee3800000000440000000336000000019b00000000877fffffffa33fffffffa1dfffffffeb6fffffffff6800000006bc00000004fe0000000080ffffffffbf7fffffffe53fffffffec9fffffffff1000000004c8000000025c000000031a000000023f00000000967ffffffff6bfffffffe39fffffffe12ffffffffa18000000082c000000050a00000002df0000000080,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff210000000077⟩,
    ⟨2,0x94240,0x3ffffffffaa0000000038ffffffffee800000000040000000071ffffffffcb000000000a8000000004bffffffff7e000000003300000000007ffffffff640000000095ffffffffd8fffffffff4800000000f3ffffffff660000000017000000001a7fffffffed4000000008e0000000004ffffffffd88000000014bffffffffa1ffffffffdd00000000317fffffffeec0000000022000000003effffffffcb800000000b40000000029ffffffffad00000000317ffffffffd3ffffffff8e0000000062ffffffffd77ffffffff9c00000000adffffffff9b000000001e800000000ebffffffff2a000000005cffffffffef,0x3d116be646e0e06a12da90b9a6cbd877bfebd6c6b3d25ee966a6120bed4da70b23059cbb7af9c301ccbd4d86c2ce216299b1f430a5c2bdf0979f13329843d89b2e7eb21a4ae230cb09406c3b9978ea9724153ddbaa3b69a1e584af47907cb90517a77ec1e5a5e3e444cb3a6e2237e09e6b05fadec36676fc8f5f913ec4130ce7e25cd77bcb103cd5abc977623339fde3f5aff1ff1a28fb0a44a7014401478e7567bd8a0340088cf22ea2ba12a0f48fe6202f43a74d2292bb2c0cba4f332a2d9f89de48fb2cf7f28d746a972aa8c1a28fd17aa2ed59c623af7ad0cb3d87439224156c28aec68e222f2348b7c4f3ed255677,0x3fd7790e27e09be8b95ed00525e1cb17d7ae6e7cdc000aaf9a8e0a61460a62ffa322f9087d56f1c4c4c02f01a21060adc4453b0fee010294c7d3de40e76c062158fe460b27c46094fe0b134bf67d31ac6a7e409956e432a0b3c1e7078fd26bf8b137d342d17b6c0d40b8a49a0b11f4b924fc365372977d472f7ae441114e259be0aa2675b98fb3dbb9d367d6c56a815c1500dd52ba09e74bea2cfa4191c02a7da51118f2418f0eecc2a08db67dc9af94717baea7df289d01241ccecbed56077aace912f8542e338a7e55992082c2081c89ea205c2760aeaf76f4667587eceb56c79423ef1a1ebe03b1c41bacf69f4eff88,0x400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000001ffffffff7b0000000015⟩,
    ⟨2,0x95a40,0x4000000002e000000001b00000000067fffffffffbffffffffe9ffffffffe6fffffffff67ffffffffec00000000060000000015000000000b800000000540000000025fffffffff6fffffffff17ffffffff9bffffffffd1ffffffffff000000000b80000000054000000003a0000000010fffffffffa7ffffffffbbffffffffcdffffffffe4fffffffffb80000000004000000002e000000002d000000000b8000000000bffffffffddffffffffd8fffffffff17ffffffffc40000000002000000001f00000000128000000006c0000000021fffffffff6fffffffff47ffffffff6bffffffffa9fffffffffb000000000d,0x3ff5d63035e0082edfdff00256e24177fdd04b7f0bff78c7135e0094b35931001dc660de7fd8b3ca80bff9aa8443200a555398900147cc7437fd4bc15b33ffc3127c4a00b44ed3a3000992cc487fd13fbe97bfff1ed1efe00c11444f0fffd137e887fce62679240026f751fe00cb15002affef1481837fcc489182c0061c41b4600d1be40faffdfb6cee57fcb16e280400a1b7ceae00d47e72aaffcf2782047fcaf15493400e604f0fe00d2c827d2ffbda035937fcbfa5aa14012dabbd4e00cc165e00ffab675f477fce51d094c017778459a00bff0015aff98d051c17fd2141338401c2045dee00adeca00eff863adb6d,0x4002ba36aa600343bbd26fff2fe16357ff2fdeaf14003ca53b7a00338897baffeea320327ff351da764004e69054e0031949250ffea2119867ff3f9bc72c0060a03aba002e42ceeeffe58d37f17ff4fc46d940072efc96200297ab7e8ffe0ffc12f7ff65efb4bc0084f0bfe600232924beffdc93e2177ff825dd75c009630ee6e001b415cbcffd86768a37ffa53306fc00a634688a0011be56dcffd49a717b7ffce72945c00b476a2060006a39d08ffd14ef7177fffdfb959400c06cf07dfff9fe78f6ffcea83fcc8003383eecc00c98844ddffebe6beecffccca50938006e96420c00cf387a7dffdc7f9fd8ffcbd91382,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000d6ffffffff83⟩,
    ⟨2,0xa0a40,0x3fffffffff20000000008fffffffffc80000000023fffffffff20000000008fffffffffd8000000001bfffffffff6000000000300000000007fffffffffc0000000009fffffffffd00000000047ffffffffec0000000011fffffffff700000000057ffffffffe40000000011fffffffff900000000037fffffffff400000000060000000000fffffffffe80000000023fffffffff2000000000afffffffffa8000000003bffffffffe2000000000efffffffff780000000043ffffffffea000000000efffffffffa8000000002bfffffffff6000000000300000000007ffffffffec0000000011fffffffff70000000005,0x4000001b99e000000b4b5000000702480000036b4c00000180ba000000f32b0000006b3780000034c2c000001fffe000000d3c5000000755a8000004149c000001aafa00000104d500000082688000003843c000002385a000000fefb0000007a758000004b804000001f68a0000010f470000009bad8000003f3dc0000025bf2000001371d000000836680000052f5c00000263b60000011bf3000000b0d28000004af44000002751e0000016fd300000095de800000578e4000002e59a0000013491000000c12a8000005b3dc000002948e0000019feb000000b3438000005b2e4000003629e000001621f000000cb25,0x40000010d6200000091b30000004c8080000022ecc0000013a260000009b5700000049b180000029d040000013a3a0000009dbf000000578480000027cb40000015472000000b4df00000052448000002de8c0000016f1e000000ac7500000062328000002e7fc0000016fae000000cebb0000005e82800000319b4000001ab4a000000c19f0000006b3b8000003685c0000019492000000e5590000006e2f80000035c7c000001e5c2000000dfb100000073ce8000003f1a4000001c92a000000fa4f00000081018000003b59c00000219d600000105e50000007df78000004732c0000020fee0000010e310000009510,0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000011000000005f⟩,
    ⟨2,0xa1240,0x3ffffffffb6000000001d00000000107ffffffff9bffffffffce000000002500000000107ffffffff83ffffffffe2000000002d000000000f7ffffffff5bffffffffda000000002b000000000b7ffffffff43ffffffffd6000000002900000000047ffffffff1bffffffffe2000000003300000000027ffffffff03fffffffff2000000003d00000000037ffffffff2400000000120000000042fffffffffe7ffffffff34000000002e000000004afffffffff87ffffffff14000000002a0000000044fffffffff37fffffffef4000000002e0000000034ffffffffea7fffffffed400000000520000000036ffffffffe5,0x40000004ea200000028ff00000015028000000ac6c0000005a060000002e9900000016468000000a804000000532e0000002c1b000000180a8000000c53c0000005fa20000002d8b00000018168000000d2040000006d6a000000377b00000019d68000000c7dc000000676a000000362d0000001bee8000000db9c000000705e0000003a530000001e308000000fabc0000007b460000003d1b0000002028800000104f40000007dea0000003d670000001d968000001000c000000922e0000004ba700000025058000001172c000000893a00000048a3000000270780000013e5c00000095ce000000492b000000259d,0x400000038ba0000001d3b0000000efd80000007c84000000409a0000001fb10000000f038000000750c0000003cba00000020cf00000011248000000876c00000040ea000000213100000011ea8000000976c0000004d6a000000251700000011b680000008f740000004ada00000026c7000000135b80000009c6c00000050d200000029df00000015b58000000adcc00000055f20000002c5d00000016c28000000b29c00000056ca0000002a0300000015e78000000c4bc00000068e6000000344300000018f28000000c18c000000640e000000357f0000001bb78000000d64c000000676600000034490000001b2e,0x4000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000114ffffffffac⟩,
    ⟨2,0xa1e40,0x4000000000a000000000700000000007fffffffffbfffffffff5fffffffffaffffffffff7fffffffff3fffffffff5fffffffff4fffffffffb7ffffffffd3ffffffffe5fffffffff8fffffffffc7ffffffffdbffffffffe1fffffffff4fffffffffa7ffffffffcbfffffffff9fffffffffefffffffffe7ffffffffd3fffffffff5ffffffffff00000000008000000002c0000000016000000000700000000008000000001c000000001a000000000d000000000b8000000004c0000000022000000000b00000000078000000004400000000220000000019000000000980000000034000000000a00000000050000000005,0x3fffffffe0dfffffffdf2fffffffeb57ffffffedc3fffffff709fffffff8ecfffffffcb57fffffff183fffffffb41ffffffff68fffffffea17fffffff6b3fffffff7b5fffffff95efffffffc837ffffffd783fffffff751fffffffc40ffffffff2a7fffffff86bfffffffdbdfffffffba0fffffffde07ffffffdbfbffffffedb5fffffff9d2fffffffc677fffffffcc3fffffff60a0000000070fffffffd277ffffffe9dbffffffecf1fffffff658fffffffb407ffffffe31bfffffff8c1fffffffceb000000007e7ffffffe973fffffff7f9fffffff5dcfffffffb3d7ffffffcdb3ffffffea99fffffff924fffffffebb,0x3fffffffd91fffffffe46fffffffe9a7fffffff323fffffff71dfffffffb36fffffffe607fffffff823fffffffe55fffffffe8affffffff1f7fffffff5d3fffffff7b1fffffffb1afffffffcc47ffffffee63fffffffa69fffffffe56ffffffff5a7fffffffc0bfffffffb41fffffffceefffffffd567ffffffe623fffffff5d9fffffffb22fffffffefa7fffffff5b3fffffffe1dfffffffd58fffffffe017ffffffe883fffffff251fffffff936fffffffd2d7fffffff26bfffffffb65ffffffffc0fffffffec07fffffff303fffffff45dfffffff912fffffffbe07ffffffdfe3fffffff485fffffffd36ffffffff3c,0x40000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000010000000000800000000040000000002000000000100000000008000000000400000000020000000001000000000080000000004000000000200000000e4ffffffffaa⟩], 0x3f67af17f05fb65f71889029b73e0008118b0f116bf4a9fa0ea1fbde0a2823030f1a1cfb80f5da2af33f2e06f045dfc7d15494f037f84c9aa80c916b8313f12998309dfd44611d4103e9c108fd80922bbca33ef91bb2f7dfe34753617044aa19bec805111bf3fbee25f1aa6dff4cff050f049ec988788005fb3825becf3fcb3c2008cb6e83f04e2b94fe97fb15b016ebec0a05551a01f148e9590512dff8187f53e95304beb765a80b20377423a7f052bac060a7eeea8a9103eb4722b22e0519fe87cd0529a16e177e82e91270beb8a01f8b206d39f4b1105096f7d697e124a45523ec4bbf82a6089d04c71b04c80a435a, ?_⟩
  decide +kernel

theorem higher_relations (hd : Module.finrank ℚ E = 47) (hb : b^47 = 2)
    (P : (Ideal (𝓞 E))⁰) (hc : Candidate 0 P)
    (hn : highNorm (absNorm (P : Ideal (𝓞 E)))) : Relation P := by
  obtain ⟨hp,_,_,p,f,hpr,hm,he,_,_⟩ := hc
  have hdv : p ∣ 281^2 := by
    rw [← show absNorm (P:Ideal (𝓞 E)) = 281^2 from hn, he]
    exact dvd_pow_self p (by rintro rfl; rw [pow_zero] at he; unfold highNorm at hn; omega)
  have h : p = 281 := (Nat.prime_dvd_prime_iff_eq hpr (by decide +kernel : Nat.Prime 281)).mp
    (hpr.dvd_of_dvd_pow hdv)
  subst p
  exact CHigh.highPrincipal hd hb (by decide +kernel : Nat.Prime 281) (by decide) (by decide)
    (by decide) (by decide) hp hm hn rows281

end Fermat547.Cert
end
