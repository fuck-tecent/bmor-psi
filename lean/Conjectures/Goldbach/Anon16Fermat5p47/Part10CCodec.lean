import Conjectures.Goldbach.Anon16Fermat5p47.Part10CHigher

/- The degree-one argument uses the packed identities of quietsmile's
   Anon16Fermat5p29, Parts 7CCodec and 7CProof. The degree-two checker
   supplies the principality lemma. -/
namespace Fermat547.CPack

def base : Nat := 2^228
def modulus : Nat := base^47 - 2

def spread (a : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, u => u % a + base * spread a n (u/a)

def series (p r : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, c => c * base^n + series p r n (c*r % p)

def offset (a : Nat) : Nat := a * ((base^47-1)/(base-1))

def line (p r c a d u v : Nat) : Bool :=
  let z := spread (2*a) 47 u
  let w := spread (2*d) 47 v
  let y := series p r 47 c
  let j := offset a
  let k := p * offset d
  (z*(y+p*w) + j*k) % modulus == (p + j*(y+p*w) + z*k) % modulus

/-- The first 32 codes give small radii exactly. The other 96
codes give powers of two for the less frequent large coefficients. -/
def scale (code : Nat) := if code < 32 then code+1 else 2^(code-32)

/-- After the leading residue c the record contains two radix codes,
then the 47 centered digits of the generator and of the quotient.
The cofactor digits modulo p are recovered from the geometric sum. -/
def row (p r t : Nat) : Bool :=
  let c := t % p
  let a := scale ((t / p) % 128)
  let d := scale ((t / p / 128) % 128)
  let u := t / p / 128 / 128
  r^47 % p == 2 && c != 0 && line p r c a d (u % ((2*a)^47)) (u/((2*a)^47))

end Fermat547.CPack

namespace Fermat547.CPack

def ascending (p lo : Nat) : List Nat → Bool
  | [] => true
  | t::ts => lo < t % p && row p (t % p) (t / p) && ascending p (t % p) ts

def valid (p : Nat) (ts : List Nat) : Bool :=
  match ts with
  | [] => p == 47 || ((p-1) % 47 == 0 && 2^((p-1)/47) % p != 1)
  | [d] => (1 < d && d < p && p % d == 0) ||
      ((p-1) % 47 != 0 && row p (d % p) (d / p))
  | _ => ts.length == 47 && ascending p 0 ts

def Good (l h : Nat) : Prop :=
  ∀ p, l ≤ p → p < h → p % 2 = 1 → ∃ ts, valid p ts = true

theorem join {l m h : Nat} (h₁ : Good l m) (h₂ : Good m h) : Good l h := by
  intro p hp hq ho
  by_cases e : p < m
  · exact h₁ p hp e ho
  · exact h₂ p (Nat.le_of_not_gt e) hq ho

/-- One base-708 digit per odd integer. Nonzero digits are trial divisors.
A zero digit consumes a list of records, empty for a power-test exclusion.
Neither the completeness of a prime sieve nor any primality oracle is assumed. -/
def unpack (d : Nat) (s : List (List Nat)) :=
  if d = 0 then s.headD [] else [d]

def verify : Nat → Nat → Nat → List (List Nat) → Bool
  | 0, _, _, _ => true
  | n+1, p, tape, s =>
    let d := tape % 708
    valid p (unpack d s) &&
      verify n (p+2) (tape/708) (if d = 0 then s.tail else s)

theorem batch {l h : Nat} (n tape : Nat) (s : List (List Nat))
    (ok : (l % 2 == 1 && h == l+2*n && verify n l tape s) = true) : Good l h := by
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  induction n generalizing l tape s with
  | zero => intro p hp hq; omega
  | succ n ih =>
    simp only [verify,Bool.and_eq_true] at ok
    intro p hp hq ho
    by_cases e : p = l
    · exact ⟨_,e.symm ▸ ok.2.1⟩
    exact ih (l:=l+2) _ _ ⟨⟨by omega,by omega⟩,ok.2.2⟩ p (by omega) hq ho

end Fermat547.CPack

namespace Fermat547.CPack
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

theorem tiny (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^225) (n : ℕ) :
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

theorem recover (b : R) (f : ℕ → ℤ) (hf : ∀ i, (f i).natAbs ≤ 2^225) (n : ℕ)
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

theorem Enc.sound (h : Enc b x 0 n) (hn : n ≤ 2^225) : x = 0 := by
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

end Fermat547.CPack


namespace Fermat547.CPack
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

def geo (b : R) (p r : ℕ) : ℕ → ℕ → R
  | 0, _ => 0
  | n+1, c => (c:R) * b^n + geo b p r n (c*r % p)

theorem encGeo (b : R) (r c : ℕ) (hn : n ≤ 47) (hc : c < p) :
    Enc b (geo b p r n c) ((series p r n c):Z) (n*p) := by
  induction n generalizing c with
  | zero => simpa [geo,series] using Enc.num b 0
  | succ n ih =>
    have he := Enc.atom (b:=b) (c:ℤ) n (by omega)
    rw [Int.cast_natCast,Int.cast_natCast,Int.natAbs_natCast] at he
    rw [geo,series,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.succ_mul,add_comm (n*p)]
    exact (he.weaken hc.le).add (ih _ (by omega) (Nat.mod_lt _ (by omega)))

set_option maxHeartbeats 1140000 in
theorem line_identity (hb : b^47 = 2) {r c d u v : ℕ} (hp : p ≤ 140000) (hc : c < p)
    (ha : 0 < a) (ha' : a ≤ 2^95) (hd : 0 < d) (hd' : d ≤ 2^95)
    (ok : line p r c a d u v = true) :
    digits b a 47 u * (geo b p r 47 c + p * digits b d 47 v) = (p:R) := by
  have h := ((encVec b ha u).mul hb ((encGeo b r c (by decide : 47 ≤ 47) hc).add
    ((Enc.num b p).mul hb (encVec b hd v)))).sub (Enc.num b p)
  unfold line at ok
  simp only [beq_iff_eq] at ok
  have e := (ZMod.natCast_eq_natCast_iff _ _ modulus).mpr ok
  simp only [Nat.cast_add,Nat.cast_mul] at e
  have he : ((spread (2*a) 47 u:Z) - (offset a:Z)) *
      ((series p r 47 c:Z) + p * ((spread (2*d) 47 v:Z) - (offset d:Z))) - (p:Z) = 0 := by
    linear_combination e
  rw [he] at h
  apply sub_eq_zero.mp (h.sound _)
  apply le_trans (b:=2*(47*2^95)*(47*140000 + 2*140000*(47*2^95)) + 140000)
  · gcongr
  · decide

end Fermat547.CPack

namespace Fermat547.CPack
open Polynomial Fermat547.Certificate

variable {p r t lo : ℕ} {ts : List ℕ}

theorem nonresidue (hp : p.Prime) (h : possible 0 p p) (hd : (p-1) % 47 = 0) :
    2^((p-1)/47) % p = 1 := by
  have he := Int.dvd_of_emod_eq_zero (h ((p-1)/47)
    (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm)
  have hx : (1:ℤ) ≡ ((2:ℕ)^((p-1)/47):ℕ) [ZMOD (p:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    simpa [radicand] using he
  have ha := Int.natCast_modEq_iff.mp hx
  change 1 % p = 2^((p-1)/47) % p at ha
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

theorem row_root (hr : row p r t = true) : (r:F)^47 = 2 := by
  simp only [row,Bool.and_eq_true,beq_iff_eq] at hr
  rw [← Nat.cast_pow,CharP.cast_eq_mod F p,hr.1.1,Nat.cast_ofNat]

theorem split_coverage (hp : p.Prime) (hx : x^47 = 2)
    (ht : ts.length = 47) (ha : ascending p 0 ts = true) :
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
  let A := (X^47 - C 2 : F[X])
  have ha0 : A ≠ 0 := (monic_X_pow_sub_C (2:F) (by decide : 47 ≠ 0)).ne_zero
  have hm (a : F) : a ∈ A.roots.toFinset ↔ a^47 = 2 := by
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

theorem coverage [Fintype F] (hp : p.Prime) (hq : p ≠ 47) (hx : x^47 = 2)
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
      · have hc : (Fintype.card F-1).Coprime 47 := by
          rw [hn,Nat.coprime_comm,(by decide : Nat.Prime 47).coprime_iff_not_dvd]
          exact fun h => hd (Nat.mod_eq_zero_of_dvd h)
        exact ⟨_,_,hr,inj47 hc (hx.trans (row_root hr).symm)⟩
    | cons e ts =>
      simp only [valid,Bool.and_eq_true,beq_iff_eq] at hv
      exact split_coverage hp hx hv.1 hv.2

end Fermat547.CPack


namespace Fermat547.CPack
open Polynomial NumberField Ideal Fermat547.Certificate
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

theorem linear_dvd [IsDomain R] (hb : b^47 = 2) (hr : r^47 % p = 2)
    {g w : R} (h : g * (geo b p r 47 c + p*w) = (p:R)) (hn : (p:R) ≠ 0) :
    g ∣ b - r := by
  let I := Ideal.span {(p:R)}
  let j := Ideal.Quotient.mk I
  have hz : (p:R ⧸ I) = 0 := by
    rw [← map_natCast j]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hm : (p:R) ∣ (b-r)*(geo b p r 47 c + p*w) := by
    rw [← Ideal.mem_span_singleton]
    apply (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mp
    rw [map_mul,map_sub,map_natCast,map_add,map_mul,map_natCast,hz,zero_mul,add_zero,
      geo_mul j hz,←map_pow,hb,map_ofNat,←Nat.cast_pow,←cast_rem hz (r^47),hr,Nat.cast_ofNat,
      sub_self,mul_zero]
  obtain ⟨t,ht⟩ := hm
  have hu : geo b p r 47 c + p*w ≠ 0 := by
    intro he
    rw [he,mul_zero] at h
    exact hn h.symm
  exact ⟨t,mul_right_cancel₀ hu (by rw [ht,mul_right_comm g t,h])⟩

variable {E : Type*} [Field E] [NumberField E] {z : 𝓞 E} {P : (Ideal (𝓞 E))⁰}

set_option maxHeartbeats 1140000 in
theorem linearPrincipal (allRows : Good 3 140001) (hd : Module.finrank ℚ E = 47) (hb : z^47 = 2)
    (hp : p.Prime) (h2 : p ≠ 2) (hq : p ≠ 47) (hl : p ≤ 140000)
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
  have hx : (j z)^47 = 2 := by rw [← map_pow,hb,map_ofNat]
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
  have h47 : (47:F) ≠ 0 := by
    have hn : ((47:ℕ):F) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff F p]
      exact fun h => hq ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 47)).mp h)
    simpa using hn
  have hzr0 : (r:F) ≠ 0 := by
    intro e
    have hz2 : (2:F) = 0 := by rw [←hx,hzr,e,zero_pow (by decide : 47 ≠ 0)]
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((CharP.cast_eq_zero_iff F p 2).mp (by simpa using hz2)))
  refine CHigh.principal hd hb hp h2 hq hP hm (f:=1) (by simpa using hn) he ?_
    (X - C (r:ℤ)) (monic_X_sub_C _) (natDegree_X_sub_C _).le ?_
  · intro ha
    have hn' := (Ideal.Quotient.eq_zero_iff_mem (I:=I)).mpr ha
    rw [map_add,map_mul,map_natCast,hz,zero_mul,add_zero,geo_eval j hz hzr 46] at hn'
    have h47' : ((46:ℕ):F)+1 ≠ 0 := by norm_num; exact h47
    exact mul_ne_zero (mul_ne_zero h47' hne) (pow_ne_zero _ hzr0) hn'
  · rw [map_sub,aeval_X,aeval_C,map_natCast]
    exact linear_dvd hb hr.1.1 he (by exact_mod_cast hp.ne_zero)

end Fermat547.CPack
