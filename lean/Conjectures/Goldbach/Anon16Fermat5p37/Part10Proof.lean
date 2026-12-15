import Conjectures.Goldbach.Anon16Fermat5p37.Part10HighRows
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Basis

/-!
Adapted from Anon16Fermat5p29.Part7CProof.
Principality certificates for the small primes in the pure field.

The data were obtained with PARI/GP on X^37 - 2. The only inputs used here
are integer vectors. We check products by substituting B = 2^230 and reducing
modulo B^37 - 2. The coefficient bound in Enc.sound makes this substitution
injective on the differences occurring in the checks.

Every record certifies g h = p and g dividing a monic polynomial in b.
For the selected record h lies outside the prime ideal, so g lies inside.
The discriminant calculation shows that b generates the quotient by g.
The degree bound on the monic polynomial then forces equality of ideals.

For a linear prime the cofactor reduces to a multiple of the geometric
sum at the specified root. For higher degrees a combination of the
cofactors equals one modulo p, ensuring coverage of every prime above p.
-/

namespace Fermat537.CPack
open Finset
abbrev Z := ZMod modulus
variable {R : Type*} [CommRing R] {b x y : R} {u v : Z} {n m : ℕ}

/-- A sum of monomials with bounded total absolute coefficient. -/
inductive Enc (b : R) : R → Z → ℕ → Prop
 | atom (c : ℤ) (i : ℕ) (hi : i < 37) :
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

theorem base_pow : (base:Z)^37 = 2 := by
  rw [← Nat.cast_pow,show base^37 = modulus+2 by decide,Nat.cast_add]
  simp [Z]

theorem Enc.mul (hb : b^37 = 2) (h : Enc b x u n) (k : Enc b y v m) :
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
      by_cases ht : i+j < 37
      · apply (Enc.atom (c*d) _ ht).weaken
        rw [Int.natAbs_mul,mul_assoc];omega
      · rw [show i+j=37+(i+j-37) by omega,pow_add,pow_add,hb,base_pow,
          ← mul_assoc,← mul_assoc]
        have he := Enc.atom (b:=b) (c*d*2) (i+j-37) (by omega)
        rw [Int.natAbs_mul,Int.natAbs_mul,Int.cast_mul (c*d),Int.cast_mul (c*d),
          Int.cast_ofNat,Int.cast_ofNat,show (2:ℤ).natAbs = 2 by decide,
          show c.natAbs*d.natAbs*2 = 2*c.natAbs*d.natAbs by ring] at he
        exact he

theorem Enc.repr (h : Enc b x u n) :
    ∃ f : ℕ → ℤ, (∀ i, (f i).natAbs ≤ n) ∧
      (∑ i ∈ range 37, (f i:R)*b^i) = x ∧
      (∑ i ∈ range 37, (f i:Z)*(base:Z)^i) = u := by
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

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^227) (n : ℕ) :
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

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^227) (n : ℕ)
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

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^227) : x = 0 := by
  obtain ⟨f,hf,rfl,he⟩ := h.repr
  have hl (i : ℕ) := (hf i).trans hn
  apply recover _ _ hl
  have hd : (modulus:ℤ) ∣ atBase f 37 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [atBase,Z] using he
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
  rw [Int.natAbs_natCast]
  have ht := tiny f hl 37
  rw [show base^37 = modulus+2 by decide] at ht
  have hm : 2 < modulus := by decide
  omega

end Fermat537.CPack


namespace Fermat537.CPack
variable {R : Type*} [CommRing R] {b : R} {n p a : ℕ}

def ones : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + base * ones n

def digits (b : R) (a : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, u => ((u % (2*a):ℕ):R) - a + b * digits b a n (u/(2*a))

def packed (a n u : ℕ) : ℤ := (spread (2*a) n u:ℤ) - (a:ℤ)*ones n

theorem encDigits (b : R) (ha : 0 < a) (n i u : ℕ) (hi : i+n ≤ 37) :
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
    Enc b (digits b a 37 u) ((spread (2*a) 37 u:Z) - (offset a:Z)) (37*a) := by
  have he := encDigits b ha 37 0 u (by decide)
  rw [packed,pow_zero,pow_zero,mul_one,mul_one,Int.cast_sub,Int.cast_natCast,Int.cast_mul,
    Int.cast_natCast,Int.cast_natCast,show ones 37 = ((base^37-1)/(base-1)) by decide] at he
  rwa [offset,Nat.cast_mul]

def geo (b : R) (p r : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, c => (c:R) * b^n + geo b p r n (c*r % p)

theorem encGeo (b : R) (r c : ℕ) (hn : n ≤ 37) (hc : c < p) :
    Enc b (geo b p r n c) ((series p r n c):Z) (n*p) := by
  induction n generalizing c with
  | zero => simpa [geo,series] using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) (c:ℤ) n (by omega)
    rw [Int.cast_natCast,Int.cast_natCast,Int.natAbs_natCast] at he
    rw [geo,series,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.succ_mul,add_comm (n*p)]
    exact (he.weaken hc.le).add (ih _ (by omega) (Nat.mod_lt _ (by omega)))

set_option maxHeartbeats 1500000 in
theorem line_identity (hb : b^37 = 2) {r c d u v : ℕ} (hp : p ≤ 500000) (hc : c < p)
    (ha : 0 < a) (ha' : a ≤ 2^95) (hd : 0 < d) (hd' : d ≤ 2^95)
    (ok : line p r c a d u v = true) :
    digits b a 37 u * (geo b p r 37 c + p * digits b d 37 v) = (p:R) := by
  have h := ((encVec b ha u).mul hb ((encGeo b r c (by decide : 37 ≤ 37) hc).add
    ((Enc.num b p).mul hb (encVec b hd v)))).sub (Enc.num b p)
  unfold line at ok
  simp only [beq_iff_eq] at ok
  have e := (ZMod.natCast_eq_natCast_iff _ _ modulus).mpr ok
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have he : ((spread (2*a) 37 u:Z) - (offset a:Z)) *
      ((series p r 37 c:Z) + p * ((spread (2*d) 37 v:Z) - (offset d:Z))) - (p:Z) = 0 := by
    linear_combination e
  rw [he] at h
  apply sub_eq_zero.mp (h.sound _)
  apply le_trans (b:=2*(37*2^95)*(37*500000 + 2*500000*(37*2^95)) + 500000)
  · gcongr
  · decide

end Fermat537.CPack


namespace Fermat537.CPack
open NumberField Polynomial Ideal Fermat537.Certificate
open Fermat529.Certificate (Relation)
open scoped nonZeroDivisors
variable {E : Type*} [Field E] [NumberField E] {b : 𝓞 E}
variable {p f : ℕ} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem generated (hd : Module.finrank ℚ E = 37) (hb : b^37 = 2)
    {S : Type*} [CommRing S] [Nontrivial S] [Fact p.Prime] [CharP S p] [Algebra (ZMod p) S]
    (j : 𝓞 E →+* S) (hj : Function.Surjective j) (hp : p ≠ 2) (hq : p ≠ 37) :
    Algebra.adjoin (ZMod p) ({j b} : Set S) = ⊤ := by
  let A := Algebra.adjoin (ZMod p) ({j b} : Set S)
  have hx : b^37 = radicand 0 := by simpa [radicand] using hb
  obtain ⟨pb,he,hg⟩ := pureBasis hd hx
  have hi : IsIntegral ℤ pb.gen := hg.symm ▸ b.prop
  have he' : pb.gen^37 = (2:ℤ) := by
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
  rw [pure_discr pb he he',hg,Algebra.smul_def,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast,Int.cast_ofNat] at h
  obtain ⟨t,ht,hm⟩ := hmem h
  have ht' : t = (37^37 * 2^36) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow,
      map_ofNat,map_ofNat]
    rfl
  let k : ZMod p := 37^37 * 2^36
  have nz {q : ℕ} (h : q.Prime) (hn : p ≠ q) : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hh => hn ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) h).mp hh)
  have nk : k ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (by simpa using nz (by decide : Nat.Prime 37) hq))
    (pow_ne_zero _ (by simpa using nz Nat.prime_two hp))
  have hm' : algebraMap (ZMod p) S k * j y ∈ A := by
    simpa only [k,ht',map_mul,map_pow,map_ofNat] using hm
  have hh := A.mul_mem (A.algebraMap_mem k⁻¹) hm'
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ nk,map_one,one_mul] at hh
  exact hh

set_option maxHeartbeats 1200000 in
theorem principal (hd : Module.finrank ℚ E = 37) (hb : b^37 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 37)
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

end Fermat537.CPack


namespace Fermat537.CPack
open Polynomial NumberField Ideal Fermat537.Certificate
open Fermat529.Certificate (Relation)
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] {b x y : R} {n m p f u v : ℕ}

theorem Enc.eq (hx : Enc b x (u:Z) n) (hy : Enc b y (v:Z) m)
    (h : u % modulus = v % modulus) (hl : n+m ≤ 2^227) : x = y := by
  have hz := hx.sub hy
  rw [(ZMod.natCast_eq_natCast_iff _ _ modulus).mpr h, sub_self] at hz
  exact sub_eq_zero.mp (hz.sound hl)

def elem (b : R) := digits b radius 37

theorem encWord (b : R) (u : ℕ) : Enc b (elem b u) (word u:Z) (37*radius) := by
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

theorem encDot (hb : b^37 = 2) (rs : List HighRow) :
    Enc b (dotAt b rs) (dot rs:Z) (rs.length * (2*(37*radius)*(37*radius))) := by
  induction rs with
  | nil => simpa [dot,dotAt] using Enc.num b 0
  | cons r rs ih =>
    rw [dotAt,dot,Nat.cast_add,Nat.cast_mul,List.length_cons,Nat.succ_mul,add_comm (rs.length*_)]
    exact ((encWord b _).mul hb (encWord b _)).add ih

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1200000 in
theorem highPrincipal (hd : Module.finrank ℚ E = 37) (hb : z^37 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 37) (hl : p ≤ 707) (hf : f ≤ 4)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p^f) (ok : HasRows p f) : Relation P := by
  obtain ⟨rs,t,hs⟩ := ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hs
  have hsum : dotAt z rs = 1 + p * elem z t := by
    have right := (Enc.num z 1).add ((Enc.num z p).mul hb (encWord z t))
    rw [Nat.cast_one,Nat.cast_one] at right
    refine (encDot hb rs).eq (m:=1+2*p*(37*radius)) (v:=1+p*word t) ?_ hs.2 ?_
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


set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem possibilities (p f : ℕ) (hp : p.Prime) (hb : p^f ≤ 500000)
    (hf : 2 ≤ f ∧ f ≤ 18) (hn : ¬ 37 ∣ p-1) (hi : 37 ∣ p^f-1) :
    p ≤ 707 ∧ f ≤ 4 ∧ HasRows p f := by
  have he : ∀ a : Fin 708, ∀ d : Fin 19,
      2 ≤ d.val → a.val^d.val ≤ 500000 → ¬ 37 ∣ a.val-1 → 37 ∣ a.val^d.val-1 → a.val.Prime →
      (a.val = 47 ∧ d.val = 3) ∨ ((a.val = 73 ∨ a.val = 443) ∧ d.val = 2) := by
    decide +kernel
  have hl : p < 708 := by
    by_contra! h
    have ha := Nat.pow_le_pow_left h 2
    have hh := Nat.pow_le_pow_right hp.pos hf.1
    omega
  rcases he ⟨p,hl⟩ ⟨f,by omega⟩ hf.1 hb hn hi hp with ⟨h,h'⟩|⟨h,h'⟩
  · change p = 47 at h
    change f = 3 at h'
    subst p f
    exact ⟨by decide,by decide,high47⟩
  · change f = 2 at h'
    change p = 73 ∨ p = 443 at h
    subst f
    refine ⟨by omega,by decide,?_⟩
    rcases h with rfl|rfl
    · exact high73
    · exact high443
end Fermat537.CPack


namespace Fermat537.CPack
open Polynomial Fermat537.Certificate
open Fermat529.Certificate (Relation)

variable {p r t lo : ℕ} {ts : List ℕ}

theorem nonresidue (hp : p.Prime) (h : possible 0 p p) (hd : (p-1) % 37 = 0) :
    2^((p-1)/37) % p = 1 := by
  have he := Int.dvd_of_emod_eq_zero (h ((p-1)/37)
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm)
  have hx : (1:ℤ) ≡ ((2:ℕ)^((p-1)/37):ℕ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa [radicand] using he
  have ha := Int.natCast_modEq_iff.mp hx
  change 1 % p = 2^((p-1)/37) % p at ha
  exact ha.symm.trans (Nat.mod_eq_of_lt hp.one_lt)

theorem asc (h : ascending p lo ts = true) :
    (ts.map (· % p)).Pairwise (· < ·) ∧
    ∀ r ∈ ts.map (· % p), lo < r ∧ ∃ t, row p r t = true := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    rw [ascending,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hw,hr⟩ := ih h.2
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨⟨fun r h => (hr r h).1,hw⟩,?_⟩
    intro r hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨h.1.1,_,h.1.2⟩
    · exact ⟨h.1.1.trans (hr _ hm).1,(hr _ hm).2⟩

variable {F : Type*} [Field F] [CharP F p] {x : F}

theorem row_root (hr : row p r t = true) : (r:F)^37 = 2 := by
  simp only [row,Bool.and_eq_true,beq_iff_eq] at hr
  rw [← Nat.cast_pow,CharP.cast_eq_mod F p,hr.1.1,Nat.cast_ofNat]

theorem split_coverage (hp : p.Prime) (hx : x^37 = 2)
    (ht : ts.length = 37) (ha : ascending p 0 ts = true) :
    ∃ r t, row p r t = true ∧ x = r := by
  classical
  let s := ts.map (· % p)
  obtain ⟨hpair,hr⟩ := asc ha
  let g : ℕ → F := fun a => (a:F)
  have hil : ∀ a ∈ s, a < p := by
    intro a ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp ha
    exact Nat.mod_lt _ hp.pos
  have hi : Set.InjOn g (↑s.toFinset) := by
    intro a ha c hc he
    exact ((CharP.natCast_eq_natCast F p).mp he).eq_of_lt_of_lt
      (hil a (List.mem_toFinset.mp ha)) (hil c (List.mem_toFinset.mp hc))
  let A := (X^37 - C 2 : F[X])
  have ha0 : A ≠ 0 := (monic_X_pow_sub_C (2:F) (by decide : 37 ≠ 0)).ne_zero
  have hm (a : F) : a ∈ A.roots.toFinset ↔ a^37 = 2 := by
    rw [Multiset.mem_toFinset,mem_roots ha0,IsRoot.def]
    simp [A,sub_eq_zero]
  have he : s.toFinset.image g = A.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro a hh
      obtain ⟨r,h,rfl⟩ := Finset.mem_image.mp hh
      obtain ⟨t,ht⟩ := (hr r (List.mem_toFinset.mp h)).2
      exact (hm _).mpr (row_root ht)
    · rw [Finset.card_image_of_injOn hi,List.toFinset_card_of_nodup hpair.nodup,
        List.length_map,ht]
      exact A.roots.toFinset_card_le.trans ((card_roots' A).trans
        (natDegree_X_pow_sub_C (2:F)).le)
  have hxm := (hm x).mpr hx
  rw [← he] at hxm
  obtain ⟨r,h,he⟩ := Finset.mem_image.mp hxm
  obtain ⟨t,ht⟩ := (hr r (List.mem_toFinset.mp h)).2
  exact ⟨r,t,ht,he.symm⟩

theorem coverage [Fintype F] (hp : p.Prime) (hq : p ≠ 37) (hx : x^37 = 2)
    (hn : Fintype.card F = p) (hpos : possible 0 p p) (hv : valid p ts = true) :
    ∃ r t, row p r t = true ∧ x = r := by
  cases ts with
  | nil =>
    simp only [valid,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hv
    obtain ⟨hd,hn⟩ := hv.resolve_left hq
    exact (hn (nonresidue hp hpos hd)).elim
  | cons d ts =>
    cases ts with
    | nil =>
      simp only [valid,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
        decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hl,hh⟩,hd⟩|⟨hd,hr⟩
      · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)
        omega
      · have hc : (Fintype.card F-1).Coprime 37 := by
          rw [hn,Nat.coprime_comm,(by decide : Nat.Prime 37).coprime_iff_not_dvd]
          exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
        exact ⟨_,_,hr,inj29 hc (hx.trans (row_root hr).symm)⟩
    | cons e ts =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
      exact split_coverage hp hx hv.1 hv.2

end Fermat537.CPack


namespace Fermat537.CPack
open Polynomial NumberField Ideal Fermat537.Certificate
open Fermat529.Certificate (Relation)
open scoped nonZeroDivisors
variable {R S : Type*} [CommRing R] [CommRing S] {p r c : ℕ} {b : R}

theorem cast_rem (hz : (p:S) = 0) (n : ℕ) : ((n % p:ℕ):S) = (n:S) := by
  have h := congrArg (Nat.cast : ℕ → S) (Nat.mod_add_div n p)
  simpa only [Nat.cast_add,Nat.cast_mul,hz,zero_mul,add_zero] using h

theorem geo_mul (j : R →+* S) (hz : (p:S) = 0) (n : ℕ) :
    (j b - r) * j (geo b p r n c) = (c:S) * (j b ^ n - (r:S)^n) := by
  induction n generalizing c with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,map_add,map_mul,map_natCast,map_pow,mul_add,ih,cast_rem hz,Nat.cast_mul]
    ring

theorem geo_eval (j : R →+* S) (hz : (p:S) = 0) (hr : j b = r) (n : ℕ) :
    j (geo b p r (n+1) c) = ((n:S)+1) * c * (r:S)^n := by
  induction n generalizing c with
  | zero => simp [geo]
  | succ n ih =>
    rw [geo,map_add,map_mul,map_natCast,map_pow,hr,ih,cast_rem hz,Nat.cast_mul,Nat.cast_succ]
    ring

theorem linear_dvd [IsDomain R] (hb : b^37 = 2) (hr : r^37 % p = 2)
    {g w : R} (h : g * (geo b p r 37 c + p*w) = (p:R)) (hn : (p:R) ≠ 0) :
    g ∣ b - r := by
  let I := Ideal.span {(p:R)}
  let j := Ideal.Quotient.mk I
  have hz : (p:R ⧸ I) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm : (p:R) ∣ (b-r)*(geo b p r 37 c + p*w) := by
    rw [← Ideal.mem_span_singleton]
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    rw [map_mul,map_sub,map_natCast,map_add,map_mul,map_natCast,hz,zero_mul,add_zero,
      geo_mul j hz,←map_pow,hb,map_ofNat,←Nat.cast_pow,←cast_rem hz (r^37),hr,Nat.cast_ofNat,
      sub_self,mul_zero]
  obtain ⟨t,ht⟩ := hm
  have hu : geo b p r 37 c + p*w ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact hn h.symm
  exact ⟨t,mul_right_cancel₀ hu (by rw [ht,mul_right_comm g t,h])⟩

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1500000 in
theorem linearPrincipal (allRows : Good 3 500001) (hd : Module.finrank ℚ E = 37) (hb : z^37 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 37) (hl : p ≤ 500000)
    (hP : Prime (P : Ideal (𝓞 E))) (hm : (p:𝓞 E) ∈ (P:Ideal (𝓞 E)))
    (hn : absNorm (P:Ideal (𝓞 E)) = p) (hpos : possible 0 p p) : Relation P := by
  let I := (P : Ideal (𝓞 E))
  let : I.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let F := 𝓞 E ⧸ I
  let : Field F := Ideal.Quotient.field I
  let : Finite F := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype F := Fintype.ofFinite _
  let j := Ideal.Quotient.mk I
  have hz : (p:F) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
  let : CharP F p := (CharP.charP_iff_prime_eq_zero hp).mpr hz
  have hcard : Fintype.card F = p := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
    exact hn
  have hx : (j z)^37 = 2 := by rw [← map_pow,hb,map_ofNat]
  have h3 := hp.two_le
  obtain ⟨ts,ht⟩ := allRows p (by omega) (by omega) (Nat.odd_iff.mp (hp.odd_of_ne_two h2))
  obtain ⟨r,t,hr,hzr⟩ := coverage hp hq hx hcard hpos ht
  have bounds (i : ℕ) : 0 < scale (i % 128) ∧ scale (i % 128) ≤ 2^95 := by
    unfold scale
    split
    · constructor <;> omega
    · exact ⟨by positivity, Nat.pow_le_pow_right (by decide) (by omega)⟩
  let a := scale ((t/p) % 128)
  let d := scale ((t/p/128) % 128)
  let c := t % p
  have hc : c < p := Nat.mod_lt _ hp.pos
  simp only [row,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at hr
  have he := line_identity (a:=a) (d:=d) hb hl hc
    (bounds (t/p)).1 (bounds (t/p)).2 (bounds (t/p/128)).1 (bounds (t/p/128)).2 hr.2
  have hne : (c:F) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff F p]
    exact fun h => (show c ≠ 0 from hr.1.2) (Nat.eq_zero_of_dvd_of_lt h hc)
  have h29 : (37:F) ≠ 0 := by
    have hn : ((37:ℕ):F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact fun h => hq ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 37)).mp h)
    simpa using hn
  have hzr0 : (r:F) ≠ 0 := by
    intro e
    have hz2 : (2:F) = 0 := by rw [←hx,hzr,e,zero_pow (by decide : 37 ≠ 0)]
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using hz2)))
  refine principal hd hb hp h2 hq hP hm (f:=1) (by simpa using hn) he ?_
    (X - C (r:ℤ)) (monic_X_sub_C _) (natDegree_X_sub_C _).le ?_
  · intro ha
    have hn' := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr ha
    rw [map_add,map_mul,map_natCast,hz,zero_mul,add_zero,geo_eval j hz hzr 36] at hn'
    have h29' : ((36:ℕ):F)+1 ≠ 0 := by norm_num; exact h29
    exact mul_ne_zero (mul_ne_zero h29' hne) (pow_ne_zero _ hzr0) hn'
  · rw [map_sub,aeval_X,aeval_C,map_natCast]
    exact linear_dvd hb hr.1.1 he (by exact_mod_cast hp.ne_zero)

end Fermat537.CPack

