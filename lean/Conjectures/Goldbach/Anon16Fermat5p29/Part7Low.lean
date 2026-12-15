import Conjectures.Goldbach.Anon16Fermat5p29.Part7HighCover

namespace Fermat529.Cert
open NumberField Ideal Fermat529.Certificate
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {b : 𝓞 K}
variable {R : Type*} [CommRing R] {p : ℕ}

/- After imposing a monic quadratic relation, two coordinates suffice. -/
omit [NumberField K] in
theorem two_coords (j : 𝓞 K →+* R) {s t : ℤ}
    (he : (j b)^2 = (s:R) * j b + (t:R)) {z : K}
    (hz : z ∈ Algebra.adjoin ℤ ({(b:K)} : Set K)) :
    ∃ (x : 𝓞 K) (u v : ℤ), (x:K) = z ∧ j x = (u:R) + (v:R) * j b := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    exact ⟨b,0,1,hx.symm,by simp⟩
  | algebraMap r =>
    refine ⟨r,r,0,?_,by simp⟩
    rw [RingOfIntegers.coe_eq_algebraMap,map_intCast,eq_intCast]
  | add _ _ _ _ ih ik =>
    obtain ⟨x,u,v,rfl,hx⟩ := ih
    obtain ⟨y,w,a,rfl,hy⟩ := ik
    refine ⟨x+y,u+w,v+a,?_,?_⟩
    · rw [RingOfIntegers.coe_eq_algebraMap,map_add]
    · rw [map_add,hx,hy,Int.cast_add,Int.cast_add]
      ring
  | mul _ _ _ _ ih ik =>
    obtain ⟨x,u,v,rfl,hx⟩ := ih
    obtain ⟨y,w,a,rfl,hy⟩ := ik
    refine ⟨x*y,u*w+v*a*t,u*a+v*w+v*a*s,?_,?_⟩
    · rw [RingOfIntegers.coe_eq_algebraMap,map_mul]
    · rw [map_mul,hx,hy]
      simp only [Int.cast_add,Int.cast_mul]
      linear_combination (v:R) * a * he

theorem discr_coords (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (j : 𝓞 K →+* R) {s t : ℤ} (he : (j b)^2 = (s:R) * j b + (t:R)) (y : 𝓞 K) :
    ∃ u v : ℤ, (29^29 * 2^28 : R) * j y = (u:R) + (v:R) * j b := by
  obtain ⟨pb,hpd,hpg⟩ := pureBasis hd (v:=0) (x:=b) (by simpa [radicand] using hb)
  have hint : IsIntegral ℤ pb.gen := hpg.symm ▸ b.prop
  have hx : pb.gen^29 = ((2:ℤ):K) := by
    rw [hpg,RingOfIntegers.coe_eq_algebraMap,←map_pow,hb,map_ofNat,Int.cast_ofNat]
  have h := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B:=pb) hint y.prop
  rw [pure_discr pb hpd hx, hpg, Algebra.smul_def,map_mul,map_pow,map_pow,map_ofNat,
    map_intCast, Int.cast_ofNat] at h
  obtain ⟨x,u,v,ht,hx'⟩ := two_coords j he h
  have ht' : x = (29^29 * 2^28) * y := by
    apply RingOfIntegers.ext
    rw [ht,RingOfIntegers.coe_eq_algebraMap,map_mul,map_mul,map_pow,map_pow,
      map_ofNat,map_ofNat]
    rfl
  refine ⟨u,v,?_⟩
  simpa only [ht',map_mul,map_pow,map_ofNat] using hx'

variable {F : Type*} [Field F] [CharP F p]

theorem fixed_scalar (hp : p.Prime) {x : F} (hx : x^p = x) :
    ∃ r : ℕ, r < p ∧ (r:F) = x := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hm := (Subfield.mem_bot_iff_pow_eq_self F p).mpr hx
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hm
  obtain ⟨r,hr⟩ := hm
  refine ⟨r.val, r.val_lt, ?_⟩
  rwa [←map_natCast (ZMod.castHom (dvd_refl p) F) r.val,ZMod.natCast_zmod_val]

theorem transfer_zero (hp : (p:R) = 0) {u : ℤ} (hu : (u:F) = 0) : (u:R) = 0 := by
  obtain ⟨a,ha⟩ := (CharP.intCast_eq_zero_iff F p u).mp hu
  rw [ha,Int.cast_mul,Int.cast_natCast,hp,zero_mul]

theorem discr_unit (hp : Nat.Prime p) (hp0 : (p:R) = 0) (h2 : (2:F) ≠ 0) (h29 : (29:F) ≠ 0) :
    IsUnit (29^29 * 2^28 : R) := by
  have hne : ¬ p ∣ 29^29 * 2^28 := by
    rw [← CharP.cast_eq_zero_iff F p, Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_ofNat,Nat.cast_ofNat]
    exact mul_ne_zero (pow_ne_zero _ h29) (pow_ne_zero _ h2)
  have h := (hp.coprime_iff_not_dvd.mpr hne).symm.isCoprime.map (Int.castRingHom R)
  simp only [map_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hp0] at h
  simpa only [map_mul,map_pow,map_ofNat] using h.isUnit_of_dvd (dvd_zero _)

variable {I J : Ideal (𝓞 K)}

theorem span_eq (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (hp : p.Prime) (hpJ : (p:𝓞 K) ∈ J) (hJI : J ≤ I)
    (h2 : (2:𝓞 K) ∉ I) (h29 : (29:𝓞 K) ∉ I)
    (j : 𝓞 K →+* F) (hj : ∀ x, j x = 0 ↔ x ∈ I)
    {s t : ℤ} (he : (Ideal.Quotient.mk J b)^2 = (s:𝓞 K ⧸ J) * Ideal.Quotient.mk J b + (t:𝓞 K ⧸ J))
    (hv : ∀ u v : ℤ, (u:F) + (v:F) * j b = 0 →
      (u:𝓞 K ⧸ J) + (v:𝓞 K ⧸ J) * Ideal.Quotient.mk J b = 0) :
    I = J := by
  have hp0 : (p:𝓞 K ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact hpJ
  have hh : (2:F) ≠ 0 := by rw [← map_ofNat j 2]; exact fun h => h2 ((hj _).mp h)
  have hk : (29:F) ≠ 0 := by rw [← map_ofNat j 29]; exact fun h => h29 ((hj _).mp h)
  refine le_antisymm (fun y hy => ?_) hJI
  obtain ⟨u,v,hu⟩ := discr_coords hd hb (Ideal.Quotient.mk J) he y
  have heq : (u:𝓞 K) + (v:𝓞 K) * b - (29^29 * 2^28) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [map_sub, map_add, map_mul, map_intCast, map_pow, map_ofNat, hu, sub_self]
  have hz := (hj _).mpr (hJI heq)
  simp only [map_sub, map_add, map_mul, map_intCast, (hj y).mpr hy, mul_zero, sub_zero] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact (discr_unit hp hp0 hh hk).mul_left_cancel (by rw [hu, hv u v hz, mul_zero])

theorem linear_span (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (hp : p.Prime) (hpI : (p:𝓞 K) ∈ I) (h2 : (2:𝓞 K) ∉ I) (h29 : (29:𝓞 K) ∉ I)
    (j : 𝓞 K →+* F) (hj : ∀ x, j x = 0 ↔ x ∈ I)
    {r : ℕ} (hr : (r:F) = j b) : I = span {(p:𝓞 K), b-r} := by
  let J := span {(p:𝓞 K), b-r}
  have h1 : (p:𝓞 K) ∈ J := subset_span (by simp)
  have hJI : J ≤ I := by
    have hm : b - r ∈ I := (hj _).mp (by rw [map_sub, map_natCast,hr,sub_self])
    exact span_le.mpr (by rintro z (rfl | hz); exact hpI; rw [Set.mem_singleton_iff] at hz; exact hz.symm ▸ hm)
  have hrJ : Ideal.Quotient.mk J b = r := by
    rw [←map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq]
    exact subset_span (by simp)
  apply span_eq hd hb hp h1 hJI h2 h29 j hj (s:=(r:ℤ)) (t:=0)
  · simp [hrJ,sq]
  · intro u v h
    rw [←hr] at h
    have h0 : (p:𝓞 K ⧸ J) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    rw [hrJ]
    have hz : ((u + v*r:ℤ):F) = 0 := by push_cast; exact h
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast] using transfer_zero h0 hz

theorem quadratic_span (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (hp : p.Prime) (hpI : (p:𝓞 K) ∈ I) (h2 : (2:𝓞 K) ∉ I) (h29 : (29:𝓞 K) ∉ I)
    (j : 𝓞 K →+* F) (hj : ∀ x, j x = 0 ↔ x ∈ I)
    (hne : (j b)^p ≠ j b) {s t : ℕ} (hr : (j b)^2 - s * j b + t = 0) :
    I = span {(p:𝓞 K), b^2 - s*b + t} := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  let J := span {(p:𝓞 K), b^2 - s*b + t}
  have h1 : (p:𝓞 K) ∈ J := subset_span (by simp)
  have hJI : J ≤ I := by
    have hm : b^2 - s*b + t ∈ I := (hj _).mp (by
      rw [map_add,map_sub,map_pow,map_mul,map_natCast,map_natCast,hr])
    exact span_le.mpr (by rintro z (rfl | hz); exact hpI; rw [Set.mem_singleton_iff] at hz; exact hz.symm ▸ hm)
  apply span_eq hd hb hp h1 hJI h2 h29 j hj (s:=(s:ℤ)) (t:=-(t:ℤ))
  · have hm : b^2 - s*b + t ∈ J := subset_span (by simp)
    have hg := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_add,map_sub,map_pow,map_mul,map_natCast,map_natCast] at hg
    rw [Int.cast_neg,Int.cast_natCast,Int.cast_natCast]
    linear_combination hg
  · intro u v h
    have h0 : (p:𝓞 K ⧸ J) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
      exact h1
    have hg := congrArg (frobenius F p) h
    rw [map_add,map_intCast,map_mul,map_intCast,map_zero] at hg
    have hv : (v:F) = 0 := by
      have hz : (v:F) * ((j b)^p - j b) = 0 := by
        rw [mul_sub,sub_eq_zero]
        exact add_left_cancel (hg.trans h.symm)
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hne)
    rw [hv,zero_mul,add_zero] at h
    rw [transfer_zero h0 h,transfer_zero h0 hv,zero_mul,add_zero]

/-- Coordinates of X^n modulo X² - sX + t, constant coefficient first. -/
def powerPair (s t : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 =>
    let a := powerPair s t n
    (-(t:ℤ)*a.2,a.1+s*a.2)

omit [CharP F p] in
theorem powerPair_eval {x : F} {s t : ℕ} (h : x^2 - s*x + t = 0) (n : ℕ) :
    x^n = ((powerPair s t n).1:F) + ((powerPair s t n).2:F) * x := by
  induction n with
  | zero => simp [powerPair]
  | succ n ih =>
    rw [pow_succ,ih,powerPair]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    linear_combination ((powerPair s t n).2:F) * h

def quadTest (p s t : ℕ) : Prop :=
  (powerPair s t 29).2 % (p:ℤ) = 0 ∧
  ((powerPair s t 29).1 - 2) % (p:ℤ) = 0 ∧
  ∀ u : ℕ, u < p → ((u:ℤ)^2 - s*u + t) % (p:ℤ) ≠ 0

theorem quadTest_of_root (hp : Nat.Prime p) {x : F} (hx : x^29 = 2) (hn : x^p ≠ x)
    {s t : ℕ} (h : x^2 - s*x + t = 0) : quadTest p s t := by
  have : Fact p.Prime := ⟨hp⟩
  have he := powerPair_eval h 29
  rw [hx] at he
  have hg := congrArg (frobenius F p) he
  rw [map_ofNat,map_add,map_intCast,map_mul,map_intCast] at hg
  have hv : ((powerPair s t 29).2:F) = 0 := by
    have hz : ((powerPair s t 29).2:F) * (x^p-x) = 0 := by
      rw [mul_sub,sub_eq_zero]
      exact add_left_cancel (hg.symm.trans he)
    exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hn)
  rw [hv,zero_mul,add_zero] at he
  refine ⟨Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff F p _).mp hv),
    Int.emod_eq_zero_of_dvd ((CharP.intCast_eq_zero_iff F p _).mp ?_),?_⟩
  · rw [Int.cast_sub,Int.cast_ofNat,he,sub_self]
  · intro u _ hu
    have hz := (CharP.intCast_eq_zero_iff F p _).mpr (Int.dvd_of_emod_eq_zero hu)
    push_cast at hz
    have hf : (x-u) * (x+(u:F)-s) = 0 := by linear_combination h - hz
    apply hn
    change frobenius F p x = x
    rcases mul_eq_zero.mp hf with h1|h1
    · rw [sub_eq_zero.mp h1,map_natCast]
    · rw [eq_sub_of_add_eq (sub_eq_zero.mp h1),map_sub,map_natCast,map_natCast]

/-- Explicit remaining cases. No general ideal enumeration is required. -/
def LowPrime (b : 𝓞 K) (P : (Ideal (𝓞 K))⁰) : Prop :=
  ∃ p : ℕ, p.Prime ∧
    ((500000 < p ∧ p ≤ 2660292872242386 ∧ absNorm (P:Ideal (𝓞 K)) = p ∧
      ∃ r : ℕ, r < p ∧ r^29 % p = 2 ∧
        (P:Ideal (𝓞 K)) = span {(p:𝓞 K), b-r}) ∨
     (708 ≤ p ∧ p ≤ 51578027 ∧ p % 29 = 28 ∧ absNorm (P:Ideal (𝓞 K)) = p^2 ∧
      ∃ s t : ℕ, s < p ∧ t = 2^((p+1)/29) % p ∧ quadTest p s t ∧
        (P:Ideal (𝓞 K)) = span {(p:𝓞 K), b^2 - s*b + t}))

set_option maxHeartbeats 1000000 in
theorem low_of_extremal (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (P : (Ideal (𝓞 K))⁰) (h : High.Extremal P) (hc : Candidate 0 P)
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ 2660292872242386)
    (hl : 500000 < absNorm (P : Ideal (𝓞 K))) : LowPrime b P := by
  obtain ⟨hP,h29,h2,p,f,hp,hm,he,hf,hdeg,hcop,_⟩ := hc
  rw [he] at hl hn
  have hr := High.reduced hd hb h hp hm he hf hdeg hcop hl hn
  simp only [radicand,pow_zero,mul_one,Int.cast_ofNat] at h2
  let I := (P:Ideal (𝓞 K))
  have : I.IsMaximal := (Ideal.isPrime_of_prime hP).isMaximal (nonZeroDivisors.coe_ne_zero P)
  let : Field (𝓞 K ⧸ I) := Ideal.Quotient.field I
  let : Finite (𝓞 K ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient (nonZeroDivisors.coe_ne_zero P)
  let : Fintype (𝓞 K ⧸ I) := Fintype.ofFinite _
  let j := Ideal.Quotient.mk I
  let : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [←map_natCast j,Ideal.Quotient.eq_zero_iff_mem]
    exact hm)
  have : Fact p.Prime := ⟨hp⟩
  have hj (x : 𝓞 K) : j x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have hcard : Fintype.card (𝓞 K ⧸ I) = p^f := by
    rw [← he,Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  have hx : (j b)^29 = 2 := by rw [←map_pow,hb,map_ofNat]
  have hpow := FiniteField.pow_card (j b)
  rw [hcard] at hpow
  refine ⟨p,hp,?_⟩
  rcases hr with rfl | ⟨rfl,hp28,hlo,hhi⟩
  · rw [pow_one] at hl hn he hpow
    obtain ⟨r,hlt,hr⟩ := fixed_scalar hp hpow
    refine Or.inl ⟨hl,hn,he,r,hlt,?_,linear_span hd hb hp hm h2 h29 j hj hr⟩
    have heq : ((r^29:ℕ):𝓞 K ⧸ I) = ((2:ℕ):𝓞 K ⧸ I) := by
      rw [Nat.cast_pow,hr,hx,Nat.cast_ofNat]
    exact ((CharP.cast_eq_iff_mod_eq (𝓞 K ⧸ I) p).mp heq).trans (Nat.mod_eq_of_lt (by omega))
  · have hne : (j b)^p ≠ j b := by
      intro hfix
      have h29' : (29:𝓞 K ⧸ I) ≠ 0 := by
        rw [← map_ofNat j 29]
        exact fun hz => h29 ((hj _).mp hz)
      have h2' : (radicand 0:𝓞 K ⧸ I) ≠ 0 := by
        simp only [radicand,pow_zero,mul_one,Int.cast_ofNat]
        rw [← map_ofNat j 2]
        exact fun hz => h2 ((hj _).mp hz)
      have hfull := fixes_quotient hd (b:=b) (v:=0) (by simpa [radicand] using hb)
        j Ideal.Quotient.mk_surjective h29' h2' (frobenius _ p) hfix
      exact (by decide : ¬ 2 ∣ 1) (degree_dvd hp hcard 1 (by rw [pow_one]; exact hfull))
    have htr : (j b + (j b)^p)^p = j b + (j b)^p := by
      rw [add_pow_char,←pow_mul,←sq,hpow,add_comm]
    obtain ⟨s,hs,hs'⟩ := fixed_scalar hp htr
    let t := 2^((p+1)/29) % p
    have ht : (t:𝓞 K ⧸ I) = (j b)^(p+1) := by
      have hz : (t:𝓞 K ⧸ I) = ((2^((p+1)/29):ℕ):𝓞 K ⧸ I) :=
        (CharP.cast_eq_iff_mod_eq (𝓞 K ⧸ I) p).mpr (Nat.mod_mod _ _)
      rw [hz,Nat.cast_pow,Nat.cast_ofNat,←hx,←pow_mul,Nat.mul_div_cancel' (by omega : 29 ∣ p+1)]
    have hq : (j b)^2 - s * j b + t = 0 := by
      rw [hs',ht,pow_succ]
      ring
    exact Or.inr ⟨hlo,hhi,hp28,he,s,t,hs,rfl,quadTest_of_root hp hx hne hq,
      quadratic_span hd hb hp hm h2 h29 j hj hne hq⟩

theorem low_of_large (hd : Module.finrank ℚ K = 29) (hb : b^29 = 2)
    (P : (Ideal (𝓞 K))⁰) (h : Obstruction P) (hc : Candidate 0 P)
    (hn : absNorm (P : Ideal (𝓞 K)) ≤ 2660292872242386)
    (hl : 500000 < absNorm (P : Ideal (𝓞 K))) : LowPrime b P := by
  apply low_of_extremal hd hb P ⟨h.prime,?_⟩ hc hn hl
  intro z hne hm
  have ht := h.norm_lower 1 z hne (by
    simpa only [OneMemClass.coe_one, one_pow, mul_one] using hm)
  simpa only [OneMemClass.coe_one, map_one, one_pow, mul_one] using ht

end Fermat529.Cert
