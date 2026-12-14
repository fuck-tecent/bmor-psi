import Conjectures.Goldbach.FctCube10.QR2
import Conjectures.Goldbach.FctCube10.QR3

section
-- C10RationalFiber
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
open FctCube10.PureCubic
theorem finsum_fibers {I J:Type} (f:I→ZMod 2) (g:I→J) (hf:Function.HasFiniteSupport f) :
    ∑ᶠ i, f i = ∑ᶠ j, ∑ᶠ (i) (_ : g i = j), f i := by
  let D := hf.toFinset
  let E := D.image g
  let F (j:J) := ∑ᶠ (i) (_ : g i = j), f i
  have hD {i:I} (hi:f i≠0) : i∈D := hf.mem_toFinset.mpr hi
  have h (j:J) : F j = ∑ i ∈ D with g i = j, f i := by
    apply finsum_cond_eq_sum_of_cond_iff
    intro i hi
    simp [hD hi]
  have hE : Function.support F ⊆ (E:Set J) := by
    intro j hj
    by_contra hh
    apply hj
    rw [h]
    have : D.filter (fun i => g i = j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hi',rfl⟩ := Finset.mem_filter.mp hi
      exact hh (Finset.mem_image_of_mem g hi')
    rw [this,Finset.sum_empty]
  rw [finsum_eq_sum _ hf, finsum_eq_sum_of_support_subset F hE]
  simp_rw [h]
  exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem g hi) f).symm
variable {L:Type} [Field L] [NumberField L]
def residualPrime (P:HeightOneSpectrum (𝓞 L)) : Nat.Primes :=
  let : Field (𝓞 L ⧸ P.asIdeal) := Ideal.Quotient.field _
  have : Infinite (𝓞 L) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 L) Nat.cast_injective
  let : Finite (𝓞 L ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  ⟨ringChar (𝓞 L ⧸ P.asIdeal), CharP.prime_ringChar _⟩
theorem residualPrime_iff (P:HeightOneSpectrum (𝓞 L)) (p:Nat.Primes) :
    residualPrime P=p ↔ (p.1:𝓞 L)∈P.asIdeal := by
  let : Field (𝓞 L ⧸ P.asIdeal) := Ideal.Quotient.field _
  rw [←Ideal.Quotient.eq_zero_iff_mem,map_natCast]
  constructor
  · rintro rfl
    change (ringChar (𝓞 L ⧸ P.asIdeal) : 𝓞 L ⧸ P.asIdeal) = 0
    exact (ringChar.spec _ _).mpr (dvd_refl _)
  · intro hh
    exact Subtype.ext (CharP.ringChar_of_prime_eq_zero p.2 hh)
theorem mem_two_iff (P:HeightOneSpectrum (𝓞 L)) :
    (2:𝓞 L)∈P.asIdeal ↔ (residualPrime P).1=2 := by
  have hh := residualPrime_iff P ⟨2,Nat.prime_two⟩
  have he : residualPrime P = ⟨2, Nat.prime_two⟩ ↔ (residualPrime P).1=2 :=
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact (show (2:𝓞 L) ∈ P.asIdeal ↔ residualPrime P = ⟨2, Nat.prime_two⟩ by simpa using hh.symm).trans he
theorem mem_two_ne {p:ℕ} [fp:Fact p.Prime] (ho:p≠2)
    (P:HeightOneSpectrum (𝓞 L)) (hp:(p:𝓞 L)∈P.asIdeal) :
    (2:𝓞 L)∉P.asIdeal := by
  rw [mem_two_iff,(residualPrime_iff P ⟨p,fp.out⟩).mpr hp]
  exact ho
def ratPlace (p:Nat.Primes) : HeightOneSpectrum (𝓞 ℚ) := @place p.1 ⟨p.2⟩
theorem ratPlace_bijective : Function.Bijective ratPlace := by
  constructor
  · rintro ⟨p,hp⟩ ⟨q,hq⟩ hh
    exact Subtype.ext ((@place_prime_iff p ⟨hp⟩ q ⟨hq⟩).mp hh)
  · intro P
    exact ⟨residualPrime P, (@place_unique _ ⟨(residualPrime P).2⟩ P
      ((residualPrime_iff P (residualPrime P)).mp rfl)).symm⟩
theorem cubic_fiber (p:ℕ) [fp:Fact p.Prime] (f:Tame.SpecK→ZMod 2) :
    ∑ᶠ (P) (_ : residualPrime P = ⟨p,fp.out⟩), f P =
      ∑ P:Tame.Over p, f P.point := by
  rw [←finsum_eq_sum_of_fintype]
  change _ = ∑ᶠ P : {P:Tame.SpecK // (p:𝓞 K) ∈ P.asIdeal}, f P.1
  rw [finsum_subtype_eq_finsum_cond]
  apply finsum_congr
  intro P
  have hh : residualPrime P=⟨p,fp.out⟩ ↔ (p:𝓞 K) ∈ P.asIdeal := residualPrime_iff P ⟨p,fp.out⟩
  simp only [finsum_eq_if,hh]
end FctCube10.CubicQR.Rational
end
end
section
-- C10RationalLiftBase
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
theorem rat_ind {C:ℚ→Prop} (hp:C p)
    (hu:∀ a:ℤ, ¬ (p:ℤ) ∣ a → C a)
    (hm:∀ x y:ℚ, x≠0 → y≠0 → C x → C y → C (x*y))
    (hd:∀ x y:ℚ, x≠0 → y≠0 → C x → C y → C (x/y))
    (q:ℚ) (hq:q≠0) : C q := by
  have hn : ∀ m:ℕ, m≠0 → C (m:ℚ) := by
    refine induction_on_primes (by simp) ?_ ?_
    · intro _
      simpa using hu _ (Nat.prime_iff_prime_int.mp fp.out).not_dvd_one
    · intro r a hr ha he
      have hn : a ≠ 0 := right_ne_zero_of_mul he
      rw [Nat.cast_mul]
      apply hm _ _ (Nat.cast_ne_zero.mpr hr.ne_zero) (Nat.cast_ne_zero.mpr hn) _ (ha hn)
      by_cases h:p=r
      · rw [←h]; exact hp
      · have hr' : ¬ (p:ℤ) ∣ (r:ℤ) := by
          exact_mod_cast mt (Nat.prime_dvd_prime_iff_eq fp.out hr).mp h
        simpa using hu _ hr'
  have hi (m:ℤ) (hm0:m≠0) : C (m:ℚ) := by
    rcases Int.eq_nat_or_neg m with ⟨n,rfl|rfl⟩
    · simpa using hn n (by omega)
    · have hn0 : n≠0 := by omega
      have hnu : ¬ (p:ℤ) ∣ -1 := by simpa using (Nat.prime_iff_prime_int.mp fp.out).not_dvd_one
      simpa using hm _ _ (show ((-1:ℤ):ℚ)≠0 by norm_num) (Nat.cast_ne_zero.mpr hn0) (hu _ hnu) (hn _ hn0)
  have he := Rat.num_div_den q
  have hn0 : q.num≠0 := by intro h; rw [h,Int.cast_zero,zero_div] at he; exact hq he.symm
  exact he ▸ hd _ _ (Int.cast_ne_zero.mpr hn0) (Nat.cast_ne_zero.mpr q.den_ne_zero)
    (hi _ hn0) (hn _ q.den_ne_zero)
theorem rat_unit (P:Over p) (m:ℤ) (hm:¬(p:ℤ) ∣ m) :
    P.point.valuation K (m:K)=1 := by
  have hu : (m:𝓞 K) ∉ P.point.asIdeal := by
    rw [←P.mk_zero,map_intCast,CharP.intCast_eq_zero_iff P.res p]
    exact hm
  have he := HeightOneSpectrum.intValuation_eq_one_iff.mpr hu
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=K)] at he
  simpa using he
theorem sq_bit_pow {F:Type} [Field F] [Finite F] {x:F} (hx:x≠0) (d:ℕ) :
    sqBit (x^d)=(d:ZMod 2)*sqBit x := by
  induction d with
  | zero => simp [sqBit,IsSquare.one]
  | succ d ih =>
    rw [pow_succ,sqBit_mul _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]
theorem norm_field_map {F E:Type} [Field F] [Field E] [Algebra F E] (x:F) :
    Algebra.norm F (algebraMap F E x)=x^Module.finrank F E := by
  rw [Algebra.norm_algebraMap]
theorem sq_bit_res (h2:p≠2) (P:Over p) (x:ZMod p) (hx:x≠0) :
    sqBit (algebraMap (ZMod p) P.res x) =
    (Module.finrank (ZMod p) P.res:ZMod 2)*sqBit x := by
  have hu := norm_square h2 (algebraMap (ZMod p) P.res x)
    ((map_ne_zero _).mpr hx)
  rw [norm_field_map] at hu
  rw [←sq_bit_pow hx]
  unfold sqBit
  simp only [hu]
theorem sq_bit_Q (h2:p≠2) (P:Over p) (m:ℤ) (hm:¬(p:ℤ) ∣ m) :
    sqBit (red P.point (m:K)) =
      (Module.finrank (ZMod p) P.res : ZMod 2)*sqBit (red (Rational.place p) (m:ℚ)) := by
  have hh : sqBit (red (Rational.place p) (m:ℚ)) = sqBit (m:ZMod p) := by
    simp only [sqBit,Rational.square_red]
    split <;> simp_all
  have he := sq_bit_res h2 P (m:ZMod p) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm)
  rw [map_intCast] at he
  have hr : red P.point (m:K)=P.mk (m:𝓞 K) := by
    change red P.point (m:K)=Ideal.Quotient.mk P.point.asIdeal (m:𝓞 K)
    simpa using red_int P.point (m:𝓞 K)
  rw [hr,map_intCast,hh]
  exact he
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10RationalOdd
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
variable {a b : ℤ}
theorem odd_int_ne (ha:a % 2=1) : (a:ℚ)≠0 := Int.cast_ne_zero.mpr (by omega)
theorem eps_mul (ha:a % 2=1) (hb:b % 2=1) : eps (a*b)=eps a+eps b := by
  have h1 : a % 4=1 ∨ a % 4=3 := by omega
  have h2 : b % 4=1 ∨ b % 4=3 := by omega
  unfold eps
  rw [Int.mul_emod]
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> decide
theorem omg_mul (ha:a % 2=1) (hb:b % 2=1) : omg (a*b)=omg a+omg b := by
  have h1 : a % 8=1 ∨ a % 8=3 ∨ a % 8=5 ∨ a % 8=7 := by omega
  have h2 : b % 8=1 ∨ b % 8=3 ∨ b % 8=5 ∨ b % 8=7 := by omega
  unfold omg
  rw [Int.mul_emod]
  rcases h1 with h1|h1|h1|h1 <;> rcases h2 with h2|h2|h2|h2 <;> rw [h1,h2] <;> decide
theorem odd_int_ind {P:ℤ → Prop} (hone:P 1) (hneg:P (-1))
    (hp:∀ p:ℕ, p.Prime → p≠2 → P p)
    (hm:∀ a b:ℤ, a % 2=1 → b % 2=1 → P a → P b → P (a*b))
    (x:ℤ) (hx:x % 2=1) : P x := by
  have hh : ∀ n:ℕ, (n:ℤ) % 2=1 → P n := by
    refine induction_on_primes (by norm_num) (by simpa using hone) ?_
    intro p m hP hM he
    rw [Nat.cast_mul, Int.mul_emod] at he
    have hp' : (p:ℤ) % 2=1 := by
      rcases Int.emod_two_eq_zero_or_one (p:ℤ) with hz|hz
      · rw [hz] at he; norm_num at he
      · exact hz
    have hm' : (m:ℤ) % 2=1 := by rw [hp',one_mul,Int.emod_emod] at he; exact he
    rw [Nat.cast_mul]
    exact hm p m hp' hm' (hp _ hP (by omega)) (hM hm')
  rcases le_or_gt 0 x with h|h
  · have he : (x.toNat:ℤ)=x := by omega
    exact he ▸ hh x.toNat (he.symm ▸ hx)
  · have he : (-1:ℤ)*(-x).toNat=x := by omega
    have hn : ((-x).toNat:ℤ) % 2=1 := by omega
    rw [← he]
    exact hm _ _ (by decide) hn hneg (hh _ hn)
theorem row_odd {r:ℚ} (hr:r≠0) {f:ℤ→ZMod 2}
    (hone:f 1=0)
    (hm:∀ {a b:ℤ}, a % 2=1 → b % 2=1 → f (a*b)=f a+f b)
    (hneg:h.bit r (-1)=f (-1))
    (hp:∀ p:ℕ, p.Prime → p≠2 → h.bit r (p:ℚ) = f p)
    (ha:a % 2=1) : h.bit r (a:ℚ) = f a := by
  refine odd_int_ind (P:=fun b => h.bit r (b:ℚ) = f b) ?_ ?_ ?_ ?_ a ha
  · rw [Int.cast_one,h.right_one hr,hone]
  · simpa using hneg
  · simpa using hp
  · intro b c hb hc h1 h2
    rw [Int.cast_mul,h.right_mul hr (odd_int_ne hb) (odd_int_ne hc),hm hb hc,h1,h2]
theorem h_neg_odd (ha:a % 2=1) : h.bit (-1) (a:ℚ) = eps a := by
  apply row_odd (by norm_num) (by decide) eps_mul _ _ ha
  · rw [h_neg_neg]; decide
  · intro p hp ho
    letI : Fact p.Prime := ⟨hp⟩
    exact h_neg_p _ ho
theorem h_two_odd (ha:a % 2=1) : h.bit 2 (a:ℚ) = omg a := by
  apply row_odd (by norm_num) (by decide) omg_mul _ _ ha
  · rw [h.symmetric (by norm_num) (by norm_num),h_neg_two]; decide
  · intro p hp ho
    letI : Fact p.Prime := ⟨hp⟩
    exact h_two_p _ ho
theorem h_odd_odd (ha:a % 2=1) (hb:b % 2=1) : h.bit (a:ℚ) (b:ℚ) = eps a * eps b := by
  have haa := odd_int_ne ha
  have hm (x:ℤ) {m n:ℤ} (hm:m % 2=1) (hn:n % 2=1) :
      eps x * eps (m*n) = eps x * eps m + eps x * eps n := by rw [eps_mul hm hn,mul_add]
  refine row_odd (f:=fun n => eps a * eps n) haa ?_ (hm a) ?_ ?_ hb
  · rw [show eps 1=0 by decide,mul_zero]
  · rw [h.symmetric haa (by norm_num),h_neg_odd ha,show eps (-1)=1 by decide,mul_one]
  · intro p hp ho
    have hp0 : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
    letI : Fact p.Prime := ⟨hp⟩
    rw [h.symmetric haa hp0,mul_comm]
    refine row_odd (f:=fun n => eps p * eps n) hp0 ?_ (hm p) ?_ ?_ ha
    · rw [show eps 1=0 by decide,mul_zero]
    · rw [h.symmetric hp0 (by norm_num),h_neg_p p ho,show eps (-1)=1 by decide,mul_one]
    · intro q hq hq'
      letI : Fact q.Prime := ⟨hq⟩
      exact h_p_q p q ho hq'
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicM1Finite
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
instance prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
def rho25 : ZMod 125 →+* ZMod 25 := ZMod.castHom (by decide : 25∣125) _
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
def rho5 : ZMod 125 →+* ZMod 5 := ZMod.castHom (by decide : 5∣125) _
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
def tau5 : ZMod 25 →+* ZMod 5 := ZMod.castHom (by decide : 5∣25) _
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
def t5 : ZMod 125 := 6+5*53+4*53^2
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
theorem rho5_comp (x:ZMod 125) : tau5 (rho25 x)=rho5 x := by revert x;decide +kernel
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
theorem unit125 (x:ZMod 125) (h:rho5 x≠0) : IsUnit x := by
  have hh : x^100=1 := (show ∀ x:ZMod 125,rho5 x≠0 → x^100=1 by decide +kernel) x h
  exact ⟨⟨x,x^99,by rw [←pow_succ',hh],by rw [←pow_succ,hh]⟩,rfl⟩
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
theorem linlift (x y:ZMod 125) (h:rho25 x= -5*rho25 y) :
    x^2=25*y^2 := by
  have hs : rho25 (x+5*y)=0 := by rw [map_add,map_mul,map_ofNat,h];ring
  have hh := (show ∀ g:ZMod 125,rho25 g=0 → g^2=0 ∧ 5*g=0 by decide +kernel) _ hs
  linear_combination hh.1 - 2*y*hh.2
set_option maxHeartbeats 1700000 in
set_option maxRecDepth 12000 in
theorem five_calc (u v x g:ZMod 125) (hv:rho5 v≠0)
    (hu:rho25 u=2*rho25 v ∨ rho25 u=5*rho25 v)
    (hg:g^5=(1-53)*(u-v*53))
    (hh:(u-v*53)^2*t5*x^5=((u-v*53)^2+3*(u+v*53)^2)*(g^3)^5) :
    rho5 g ≠ 0 ∧ (rho25 x=3*rho25 (g^3) ∨ rho5 x=2*rho5 (g^3)) := by
  have hb : rho5 u=2*rho5 v ∨ rho5 u=0 := by
    rcases hu with hu|hu
    · left
      have h := congrArg tau5 hu
      rwa [map_mul,map_ofNat,rho5_comp,rho5_comp] at h
    · right
      have h := congrArg tau5 hu
      rwa [map_mul,map_ofNat,rho5_comp,rho5_comp,show (5:ZMod 5)=0 by decide,zero_mul] at h
  have hf : rho5 (u-v*53)≠0 := by
    rw [map_sub,map_mul,map_ofNat]
    exact (show ∀ i j:ZMod 5,j≠0 → (i=2*j ∨ i=0) → i-j*53≠0 by decide) _ _ hv hb
  have hg5 : rho5 g≠0 := by
    intro h
    have h1 := congrArg rho5 hg
    rw [map_pow,h,zero_pow (by decide),map_mul,map_sub,map_one,map_ofNat] at h1
    exact (mul_ne_zero (by decide : (1:ZMod 5)-53≠0) hf) h1.symm
  refine ⟨hg5,?_⟩
  have hex : ∃ k:ZMod 125,x=k*g^3 := by
    obtain ⟨b,hb⟩ := (unit125 _ hg5).pow 3
    exact ⟨x*↑b⁻¹,by rw [←hb,mul_assoc,Units.inv_mul,mul_one]⟩
  obtain ⟨k,rfl⟩ := hex
  rw [mul_pow k] at hh
  have he := (unit125 _ hg5).pow 3 |>.pow 5
  have hff := (unit125 _ hf).pow 2
  have hx : (u-v*53)^2*(t5*k^5)=((u-v*53)^2+3*(u+v*53)^2) := by
    apply he.mul_right_cancel
    linear_combination hh
  rcases hu with h|h
  · left
    have hl : rho25 (u+v*53)= -5*rho25 (u-v*53) := by
      rw [map_add,map_mul,map_ofNat,map_sub,map_mul,map_ofNat,h]
      exact (show ∀ a:ZMod 25, 2*a+a*53= -5*(2*a-a*53) by decide) _
    rw [linlift _ _ hl] at hx
    have hk : t5*k^5=76 := by
      apply hff.mul_left_cancel
      linear_combination hx
    have h3 := (show ∀ k:ZMod 125,t5*k^5=76 → rho25 k=3 by decide +kernel) _ hk
    rw [map_mul,h3]
  · right
    have h0 : rho5 u=0 := by
      have h' := congrArg tau5 h
      rwa [map_mul,map_ofNat,rho5_comp,rho5_comp,show (5:ZMod 5)=0 by decide,zero_mul] at h'
    have hh' := congrArg rho5 hx
    simp only [map_mul,map_pow,map_add,map_sub,map_ofNat,h0] at hh'
    have h2 := (show ∀ i j:ZMod 5, i≠0 →
      (0-i*53)^2*(rho5 t5*j^5)=(0-i*53)^2+3*(0+i*53)^2 → j=2 by decide +kernel)
      _ _ hv hh'
    rw [map_mul,h2]
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicM1Three
open NumberField IsDedekindDomain FctCube10.CubicQR FctCube10.CubicQR.Tame
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1600000 in
theorem three_lift (φ:O →+* ZMod 3) (ha:φ A= -1) (y:O) (hy:φ y=0) :
    ∃ d:O, y=(1+A)*d := by
  obtain ⟨i,j,k,rfl⟩ := integralCoordinates y
  have he : ((i-j+k:ℤ):ZMod 3)=0 := by
    simp only [map_add,map_mul,map_pow,map_intCast,ha] at hy
    push_cast
    linear_combination hy
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp he
  have hh : (i:O)-j+k=3*m := by exact_mod_cast hm
  refine ⟨j+k*(A-1)+m*(A^2-A+1),?_⟩
  linear_combination hh - (m:O)*A_relation
set_option maxHeartbeats 1600000 in
theorem three_values (φ:O →+* ZMod 3) (ha:φ A= -1)
    {u v z:ℤ} (he:u^3-2*v^3=z^5) {γ:O} (hg:γ^5=(1-A)*(u-v*A)) :
    φ γ= -(z:ZMod 3) ∧ ∃ d:O, γ^3+(z:O)=(1+A)^2*d := by
  have h1 := congrArg φ hg
  simp only [map_pow,map_mul,map_sub,map_intCast,map_one,ha] at h1
  have h2 := congrArg (Int.cast : ℤ → ZMod 3) he
  push_cast at h2
  have h3 : φ γ= -(z:ZMod 3) := (show ∀ i j k x:ZMod 3,
     i^3-2*j^3=k^5 → x^5=(1-(-1))*(i-j*(-1)) → x= -k by decide +kernel) u v z (φ γ) h2 h1
  refine ⟨h3,?_⟩
  obtain ⟨d,hd⟩ := three_lift φ ha (γ+z) (by rw [map_add,map_intCast,h3,neg_add_cancel])
  have hz : ((z-z^3:ℤ):ZMod 3)=0 := by
    push_cast
    exact (show ∀ x:ZMod 3,x-x^3=0 by decide) _
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
  have hh : (z:O)-z^3=3*m := by exact_mod_cast hm
  have h4 : (1+A)^2*(-(1+A)*(1-A))=(3:O) := by
    linear_combination (A+2)*A_relation
  refine ⟨(1+A)*d^3+(-(1+A)*(1-A))*(m-(z:O)*γ*(γ+z)),?_⟩
  have h5 := congrArg (fun x:O => x^3) hd
  linear_combination h5+hh-((m:O)-(z:O)*γ*(γ+z))*h4
set_option maxHeartbeats 1600000 in
theorem at_three (P:Place) (h3:(3:O)∈P.asIdeal)
    {u v z:ℤ} {α:K} (hz:¬(3:ℤ)∣z) (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee:(u:K)-v*a=eps (-1)*α^5) :
    localBit P (D b1) (r1 z α)+localBit P (D b2) (r2 z α)=0 := by
  let ψ₀ := Ideal.Quotient.mk P.asIdeal
  have hp : (3:O ⧸ P.asIdeal)=0 := by
    have h : ψ₀ 3=0 := Ideal.Quotient.eq_zero_iff_mem.mpr h3
    rwa [map_ofNat] at h
  have ha₀ : ψ₀ A= -1 := by
    have h := congrArg ψ₀ A_relation
    simp only [map_sub,map_pow,map_ofNat,map_zero] at h
    have hh : (ψ₀ A+1)^3=0 := by
      linear_combination h+((ψ₀ A)^2+ψ₀ A+1)*hp
    exact eq_neg_of_add_eq_zero_left (by by_contra hn; exact (pow_ne_zero 3 hn) hh)
  letI : CharP (O ⧸ P.asIdeal) 3 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by simpa using hp)
  let ψ : ZMod 3 →+* (O ⧸ P.asIdeal) := ZMod.castHom (dvd_refl 3) _
  obtain ⟨φ,ha⟩ := specialise (t:=(-1:ZMod 3)) (by decide)
  have hc : ψ (φ A)=Ideal.Quotient.mk P.asIdeal A := by
    rw [ha,map_neg,map_one];exact ha₀.symm
  obtain ⟨γ,hg,h5⟩ := γexists ee
  obtain ⟨hg3,d,hd⟩ := three_values φ ha he h5
  have hz3 : (z:ZMod 3)≠0 := by rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd];exact hz
  have hγ : φ (γ^3)≠0 := by rw [map_pow,hg3];exact pow_ne_zero _ (neg_ne_zero.mpr hz3)
  have h6 : φ (γ^3)= - (z:ZMod 3) := by
    rw [map_pow,hg3]
    exact (show ∀ x:ZMod 3,(-x)^3= -x by decide) _
  obtain ⟨hv1,hv2⟩ := num_spec z hα hg
  have hf1 : φ (num z γ B1) = (-1)*φ (γ^3) := by
    unfold num Cc B1
    rw [map_sub,map_mul,map_mul,map_mul,map_sub,map_one,map_intCast,map_sub,map_pow,map_one,h6,ha]
    exact (show ∀ x:ZMod 3, (-1)*(1-(-1))*x-((-1)^2-1)*(-x)=(-1)*(-x) by decide) _
  have hR1 := frac_eval P φ ψ hc hv1 hγ (by decide : (-1:ZMod 3)≠0) hf1
  let g := A^2-A-1
  have hfg : φ g=1 := by
    unfold g;rw [map_sub,map_sub,map_pow,map_one,ha];decide
  let Y : O := (1-A)*(z-(1+A)*d)
  have hf2 : φ Y=1*φ (g*γ^3) := by
    unfold Y
    rw [map_mul,map_sub,map_one,map_sub,map_intCast,map_mul,map_add,map_one,ha,map_mul,h6,hfg]
    simp only [add_neg_cancel,zero_mul,sub_zero,one_mul]
    exact (show ∀ x:ZMod 3, (1-(-1))*x= -x by decide) _
  have hl : L=(1+a)*(g:K) := by
    have h : (g:K)=a^2-a-1 := by
      change algebraMap O K (A^2-A-1)=_
      rw [map_sub,map_sub,map_pow,map_one];rfl
    rw [L,h];linear_combination -a_relation
  have hy : num z γ B2=(1+A)*Y := by
    unfold num Cc B2 Y
    linear_combination -(1-A)*hd
  have hY : r2 z α/L*((g*γ^3:O):K)=(Y:K) := by
    rw [div_mul_eq_mul_div,div_eq_iff L_ne,hl]
    change r2 z α * algebraMap O K (γ^3) = algebraMap O K (num z γ B2) at hv2
    rw [hy,map_mul,map_add,map_one] at hv2
    change r2 z α * algebraMap O K (g*γ^3)=_
    rw [map_mul]
    rw [mul_left_comm,hv2]
    change (g:K)*((1+a)*(Y:K))=(Y:K)*((1+a)*(g:K))
    ring
  have hgg : φ (g*γ^3)≠0 := by rw [map_mul,hfg,one_mul];exact hγ
  have hR2 := frac_eval P φ ψ hc hY hgg (by decide : (1:ZMod 3)≠0) hf2
  have hr : Tame.red P (1-a)=Tame.red P (r1 z α) := by
    rw [hR1.2]
    have hm : 1-a = algebraMap O K (1-A) := by rw [map_sub,map_one];rfl
    rw [hm]
    rw [quotient_match P φ ψ hc,map_sub,map_one,ha]
    congr 1
  obtain ⟨h1,h2⟩ := r_ne he hα ee
  have hh : ord P (r2 z α)=ord P L := by
    have h0 := (ord_zero P (div_ne_zero h2 L_ne)).mpr hR2.1
    rw [ord_div P h2 L_ne] at h0
    exact sub_eq_zero.mp h0
  rw [join_bit P h1 h2,localBit_units P (e_val P) hR1.1,zero_add,
    localBit_unit_left P (e_val P) h2,localBit_symm P L,localBit_unit_left P hR1.1 L_ne,
    hh,hr,SteinbergSign.sum_self]
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusForce
open FctCube10.PureCubic NumberField IsDedekindDomain
namespace FctCube10.CubicQR.S2
open Tame
noncomputable section
set_option maxHeartbeats 1300000 in
theorem sum_two (F:W → ZMod 2) (h:∀ P:W, P≠P5 → P≠Q5 → F P=0) :
    ∑ᶠ P:W, F P = F P5 + F Q5 := by
  classical
  have ht : Function.support F ⊆ ({P5,Q5}:Finset W) := by
    intro P hP
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton]
    by_contra! hh
    exact hP (h P hh.1 hh.2)
  rw [finsum_eq_sum_of_support_subset _ ht,Finset.sum_pair sep]
variable {u v z:ℤ} {α:K}
set_option maxHeartbeats 1300000 in
theorem outside_bits (hz:¬3∣z) (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5)
    (P:W) (hp:P≠P5) (hq:P≠Q5) :
    oddBit P (D b1) (c z α-b1)=0 ∧ oddBit P (D b2) (c z α-b2)=0 := by
  by_cases h2:(2:𝓞 K)∈P.asIdeal
  · simp only [oddBit,ite_eq_left h2,and_self]
  simp only [oddBit,ite_eq_right h2]
  by_cases h3:(3:𝓞 K)∈P.asIdeal
  · exact three_bits P hz eq hα hee h3
  have h5 : (5:𝓞 K)∉P.asIdeal := fun h => (split_five P h).elim hp hq
  have hD := D_units P h3 h5
  have hs : IsSquare (D (c z α)) := by rw [D_point eq hα hee]; exact IsSquare.sq _
  exact ⟨good P t b1 (c z α) (V3 P h3) (v_t P h2) (Vb1 P) hD.1 (r_ne eq hα hee _ nonsq_one) hs,
    good P t b2 (c z α) (V3 P h3) (v_t P h2) (Vb2 P) hD.2 (r_ne eq hα hee _ nonsq_two) hs⟩
set_option maxHeartbeats 1300000 in
theorem force (σ:K →+* ℝ) (hc:IsCoprime u v) (hz:¬3∣z)
    (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5) :
    (Tame.H σ).bit (D b1) (c z α-b1)=0 ∧ (Tame.H σ).bit (D b2) (c z α-b2)=0 := by
  have h := outside_bits hz eq hα hee
  have hP := five_P_bits hc eq hα hee
  have hQ := five_Q_bits hc eq hα hee
  have eP := no_two_of_5 P5 (p_five P5 memP5)
  have eQ := no_two_of_5 Q5 (p'_five Q5 memQ5)
  obtain ⟨h1,h2,h3⟩ := real_signs σ eq hα hee
  constructor
  · change realBit σ _ _ + ∑ᶠ P:W, oddBit P (D b1) (c z α-b1) = 0
    rw [sum_two _ (fun P hp hq => (h P hp hq).1),oddBit,oddBit,
      ite_eq_right eP,ite_eq_right eQ,hP.1,hQ.1,realBit,ite_eq_left ⟨h1,h2⟩]
    decide
  · change realBit σ _ _ + ∑ᶠ P:W, oddBit P (D b2) (c z α-b2) = 0
    rw [sum_two _ (fun P hp hq => (h P hp hq).2),oddBit,oddBit,
      ite_eq_right eP,ite_eq_right eQ,hP.2,hQ.2,realBit,ite_eq_right (fun hh => h3.not_gt hh.1)]
    decide
end
end FctCube10.CubicQR.S2
end
section
-- C10ThreeBits
open NumberField IsDedekindDomain WithZero
open FctCube10.PureCubic
open scoped Classical nonZeroDivisors
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
private theorem localBit_self_aux {F : Type} [Field F] [NumberField F]
    (P:HeightOneSpectrum (𝓞 F)) {x:F} (hx:x≠0) :
    localBit P x x = localBit P (-1) x := by
  have h := localBit_neg_self P hx
  rw [localBit_symm, ← neg_one_mul x,localBit_mul P (neg_ne_zero.mpr one_ne_zero) hx] at h
  exact add_left_cancel (h.trans (SteinbergSign.sum_self _).symm)
private theorem W3_bit (n:ℤ) :
    sqBit (red P3.point (n:K)) = sqBit (red (Rational.place 3) (n:ℚ)) := by
  simpa using sq3_unit (n:𝓞 K) (map_intCast P3.mk n)
theorem three_symbol (y:K) (hy:y≠0) :
    localBit P3.point 3 y = localBit P3.point (s3:K) y := by
  let E : 𝓞 K := 1+A+A^2
  have hE : P3.mk E = 1 := by
    rw [show E=1+A+A^2 from rfl,map_add,map_add,map_pow,mk3_A,map_one];ring
  have hu := P3_unit E (by rw [hE];exact one_ne_zero)
  have hn : (E:K) ≠ 0 := by intro h;rw [h,map_zero] at hu;exact zero_ne_one hu
  have he : localBit P3.point (E:K) y = 0 := by
    rw [localBit_unit_left _ hu hy,red_int]
    change _ * sqBit (P3.mk E)=_
    rw [hE,sqBit,ite_eq_left IsSquare.one,mul_zero]
  have heq : (s3:K)^3 = 3*(E:K) := by
    have h := congrArg (algebraMap (𝓞 K) K) s3_cube
    rw [map_pow,map_mul,map_ofNat] at h
    exact h
  have hm := congrArg (fun x => localBit P3.point x y) heq
  change localBit P3.point ((s3:K)^3) y = localBit P3.point (3*(E:K)) y at hm
  rw [pow_succ,localBit_mul _ (pow_ne_zero 2 s3_K_ne) s3_K_ne, pow_two,
    localBit_mul _ s3_K_ne s3_K_ne,SteinbergSign.sum_self,zero_add,
    localBit_mul _ (by norm_num : (3:K)≠0) hn,he,add_zero] at hm
  exact hm.symm
private theorem three_ord_rat : ord (Rational.place 3) 3 = 1 := by
  simpa using Rational.place_ord 3
theorem s3_symbol (q:ℚ) (hq:q=3 ∨ ∃ n:ℤ, q=(n:ℚ) ∧ ¬(3:ℤ)∣n) :
    localBit P3.point (q:K) (s3:K) =
    localBit (Rational.place 3) q (Algebra.norm ℚ (s3:K)) := by
  rw [norm3_cast,s3_norm]
  rcases hq with rfl | ⟨n,rfl,hn⟩
  · push_cast
    rw [three_symbol _ s3_K_ne,localBit_self_aux _ s3_K_ne,
      localBit_self_aux _ (by norm_num : (3:ℚ)≠0),
      localBit_unit_left _ (by simp) s3_K_ne,
      localBit_unit_left _ (by simp) (by norm_num : (3:ℚ)≠0),
      ord_s3,three_ord_rat]
    simpa using W3_bit (-1)
  · have hmk : P3.mk (n:𝓞 K) ≠ 0 := by
      rw [map_intCast,Ne,CharP.intCast_eq_zero_iff _ 3]
      simpa using hn
    have hu : P3.point.valuation K (n:K) = 1 := by simpa using P3_unit _ hmk
    have hu' := Rational.place_unit 3 n (by simpa using hn)
    push_cast
    rw [localBit_unit_left _ hu s3_K_ne,
      localBit_unit_left _ hu' (by norm_num : (3:ℚ)≠0),ord_s3,three_ord_rat,W3_bit]
theorem W3_symbol (q:ℚ) (hq:q=3 ∨ ∃ n:ℤ, q=(n:ℚ) ∧ ¬(3:ℤ)∣n)
    (b:𝓞 K) (hb:¬s3 ∣ b) :
    localBit P3.point (q:K) (b:K) =
    localBit (Rational.place 3) q (Algebra.norm ℚ (b:K)) := by
  have hn : P3.mk b ≠ 0 := by
    rw [Ne,mk_zero];exact mt Ideal.mem_span_singleton.mp hb
  have hv := P3_unit b hn
  have hbn : (b:K) ≠ 0 := by intro h;rw [h,map_zero] at hv;exact zero_ne_one hv
  rw [mk3_norm, Ne,CharP.intCast_eq_zero_iff _ 3] at hn
  have hv' := Rational.place_unit 3 _ hn
  rw [norm3_cast]
  rcases hq with rfl | ⟨n,rfl,hn'⟩
  · rw [show ((3:ℚ):K)=3 by norm_num,three_symbol _ hbn,localBit_symm,
      localBit_symm (Rational.place 3),localBit_unit_left _ hv s3_K_ne,
      localBit_unit_left _ hv' (by norm_num : (3:ℚ)≠0),ord_s3,three_ord_rat,
      sq3_unit b (mk3_norm b)]
  · have hmk : P3.mk (n:𝓞 K) ≠ 0 := by
      rw [map_intCast,Ne,CharP.intCast_eq_zero_iff _ 3]
      simpa using hn'
    have hu : P3.point.valuation K (n:K) = 1 := by simpa using P3_unit _ hmk
    have hu' := Rational.place_unit 3 n (by simpa using hn')
    rw [Rat.cast_intCast,localBit_units _ hu hv,localBit_units _ hu' hv']
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10TameUnramified
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
open FctCube10.PureCubic
variable {p:ℕ} [fp:Fact p.Prime]
set_option maxHeartbeats 1500000 in
theorem card_norm (P:Over p) :
    Ideal.absNorm P.point.asIdeal = p ^ Module.finrank (ZMod p) P.res := by
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  rw [Ideal.absNorm_eq_natCard]
  change Nat.card P.res = _
  rw [embs_deg (ZMod p) P.res,Nat.card_zmod]
set_option maxHeartbeats 1500000 in
theorem ord_p (h2:p≠2) (h3:p≠3) (P:Over p) : ord P.point (p:K) = 1 := by
  have h0 : (p:𝓞 K)≠0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  have hfull : (∏ Q:Over p, Ideal.absNorm Q.point.asIdeal) = p^3 := by
    simp_rw [card_norm]
    rw [Finset.prod_pow_eq_pow_sum,degree_sum h2 h3]
  have he : ¬P.point.asIdeal^2 ∣ Ideal.span {(p:𝓞 K)} := by
    intro h
    let S := Finset.univ.erase P
    let A := fun Q:Over p => Q.point.asIdeal
    have hpair : ∀ {Q R:Over p}, Q≠R → IsCoprime (A Q) (A R) :=
      fun {Q R} h => Q.point.isCoprime_of_ne R.point (fun hh => h (Subtype.ext hh))
    have hd : (∏ Q ∈ S, A Q) ∣ Ideal.span {(p:𝓞 K)} :=
      Finset.prod_dvd_of_coprime (fun _ _ _ _ h => hpair h)
        (fun Q _ => Ideal.dvd_span_singleton.mpr Q.p_mem)
    have hc : IsCoprime (∏ Q ∈ S, A Q) (A P) :=
      IsCoprime.prod_left fun Q hQ => hpair (Finset.mem_erase.mp hQ).1
    have hx := map_dvd Ideal.absNorm (hc.pow_right.mul_dvd hd h)
    rw [map_mul,map_pow,map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank,degree,
      pow_two,←mul_assoc] at hx
    have hh : (∏ Q ∈ S, Ideal.absNorm (A Q)) * Ideal.absNorm (A P) = p^3 :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ P)).trans hfull
    rw [hh] at hx
    have h1 : Ideal.absNorm (A P) ∣ 1 :=
      Nat.dvd_of_mul_dvd_mul_left (pow_pos fp.out.pos 3) (by simpa using hx)
    exact P.point.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp (Nat.eq_one_of_dvd_one h1))
  rw [←P.point.intValuation_le_pow_iff_dvd,← P.point.valuation_of_algebraMap (K:=K),
    not_le] at he
  simp only [map_natCast] at he
  have hn : P.point.valuation K (p:K) ≠ 0 :=
    (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr fp.out.ne_zero)
  have hh : P.point.valuation K (p:K) < 1 := by
    simpa only [RingOfIntegers.coe_eq_algebraMap,map_natCast] using (P.point.valuation_lt_one_iff_mem (K:=K) _).mpr P.p_mem
  rw [←WithZero.log_lt_log WithZero.exp_ne_zero hn,WithZero.log_exp] at he
  rw [←WithZero.log_lt_log hn one_ne_zero,WithZero.log_one] at hh
  unfold ord
  norm_num at he
  omega
end FctCube10.CubicQR.Tame.Over
end
end
section
-- C10RationalProject
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
open FctCube10.PureCubic
theorem fiber_odd (p:ℕ) [fp:Fact p.Prime] (q:ℚ) (z:K)
    (hloc:p≠2 → ∑ P:Tame.Over p, Tame.localBit P.point (q:K) z =
        Tame.localBit (place p) q (Algebra.norm ℚ z)) :
    ∑ P:Tame.Over p, Tame.oddBit P.point (q:K) z =
      Tame.oddBit (place p) q (Algebra.norm ℚ z) := by
  by_cases hp:p=2
  · subst p
    have hz (P:Tame.Over 2) : (2:𝓞 K) ∈ P.point.asIdeal := by simpa using P.p_mem
    have hq : (2:𝓞 ℚ) ∈ (place 2).asIdeal := by simpa using (nat_mem_place 2 2).mpr (dvd_refl 2)
    simp [Tame.oddBit,hz,hq]
  · have hz (P:Tame.Over p) : (2:𝓞 K) ∉ P.point.asIdeal := mem_two_ne hp _ P.p_mem
    have hq : (2:𝓞 ℚ) ∉ (place p).asIdeal :=
      mem_two_ne hp _ ((nat_mem_place p p).mpr (dvd_refl p))
    simp only [Tame.oddBit,ite_eq_right (hz _),ite_eq_right hq]
    exact hloc hp
theorem project (σ:K →+* ℝ) (q:ℚ) (z:K) (hq:q≠0) (hz:z≠0)
    (hloc:∀ (p:ℕ) [fp:Fact p.Prime], p≠2 →
      ∑ P:Tame.Over p, Tame.localBit P.point (q:K) z =
        Tame.localBit (place p) q (Algebra.norm ℚ z)) :
    (Tame.H σ).bit (q:K) z=h.bit q (Algebra.norm ℚ z) := by
  change Tame.realBit σ (q:K) z + ∑ᶠ P, Tame.oddBit P (q:K) z =
    Tame.realBit (algebraMap ℚ ℝ) q (Algebra.norm ℚ z) +
      ∑ᶠ P, Tame.oddBit P q (Algebra.norm ℚ z)
  rw [real_project σ q hz,add_right_inj,
    finsum_fibers _ residualPrime (Tame.finite_oddBit (Rat.cast_ne_zero.mpr hq) hz),
    ←finsum_comp ratPlace ratPlace_bijective]
  apply finsum_congr
  rintro ⟨p,hp⟩
  letI : Fact p.Prime := ⟨hp⟩
  exact (cubic_fiber p (fun P => Tame.oddBit P (q:K) z)).trans (fiber_odd p q z (hloc p))
end FctCube10.CubicQR.Rational
end
end
section
-- C10RationalDyadic
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
variable {a b c d : ℤ} {x y : ℚ}
theorem decomp_int (u:ℤ) (hu:u≠0) : ∃ k:ℕ, ∃ r:ℤ, r % 2=1 ∧ u=2^k*r := by
  obtain ⟨k,n,hn,he⟩ := Nat.exists_eq_two_pow_mul_odd (show u.natAbs ≠ 0 by omega)
  have hn' := Nat.odd_iff.mp hn
  rcases le_or_gt 0 u with h|h
  · refine ⟨k,n,by omega,?_⟩
    rw [← show (u.natAbs:ℤ)=u by omega,he]; push_cast; rfl
  · refine ⟨k,-(n:ℤ),by omega,?_⟩
    rw [← show -(u.natAbs:ℤ)=u by omega,he]; push_cast; ring
theorem decomp (hx:x≠0) :
    ∃ i a b:ℤ, a % 2=1 ∧ b % 2=1 ∧ x=2^i*((a:ℚ)/b) := by
  have he : (x.num:ℚ)/(x.den:ℚ)=x := Rat.num_div_den x
  have hnum : x.num≠0 := by intro hn; rw [hn,Int.cast_zero,zero_div] at he; exact hx he.symm
  have hden : (x.den:ℤ)≠0 := Int.ofNat_ne_zero.mpr x.den_ne_zero
  obtain ⟨k,a,ha,hk⟩ := decomp_int x.num hnum
  obtain ⟨l,b,hb,hl⟩ := decomp_int x.den hden
  refine ⟨k-(l:ℤ),a,b,ha,hb,?_⟩
  rw [←he,← Int.cast_natCast (R:=ℚ) x.den,hk,hl,zpow_sub₀ (by norm_num : (2:ℚ)≠0)]
  push_cast
  rw [zpow_natCast,zpow_natCast,mul_div_mul_comm]
theorem h_pow (hx:x≠0) (hy:y≠0) (n:ℕ) :
    h.bit (x^n) y = (n:ZMod 2) * h.bit x y := by
  induction n with
  | zero => rw [pow_zero,h.symmetric one_ne_zero hy,h.right_one hy,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,h.left_mul (pow_ne_zero _ hx) hx hy,ih,Nat.cast_succ,add_mul,one_mul]
theorem h_zpow (hx:x≠0) (hy:y≠0) (i:ℤ) :
    h.bit (x^i) y = (i:ZMod 2) * h.bit x y := by
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · rw [zpow_natCast,h_pow hx hy,Int.cast_natCast]
  · rw [zpow_neg,zpow_natCast,h.left_inv (pow_ne_zero _ hx) hy,h_pow hx hy,Int.cast_neg,
      Int.cast_natCast,neg_mul]
    exact eq_neg_of_add_eq_zero_left (SteinbergSign.sum_self _)
theorem h_odd_div (ha:a % 2=1) (hb:b % 2=1) (hc:c % 2=1) (hd:d % 2=1) :
    h.bit ((a:ℚ)/b) ((c:ℚ)/d) = eps (a*b) * eps (c*d) := by
  have ha' := odd_int_ne ha
  have hb' := odd_int_ne hb
  have hc' := odd_int_ne hc
  have hd' := odd_int_ne hd
  rw [h.left_div ha' hb' (div_ne_zero hc' hd'),h.right_div ha' hc' hd',h.right_div hb' hc' hd',
    h_odd_odd ha hc,h_odd_odd ha hd,h_odd_odd hb hc,h_odd_odd hb hd,eps_mul ha hb,eps_mul hc hd]
  ring
theorem h_two_div (ha:a % 2=1) (hb:b % 2=1) :
    h.bit 2 ((a:ℚ)/b)=omg (a*b) := by
  rw [h.right_div (by norm_num) (odd_int_ne ha) (odd_int_ne hb),h_two_odd ha,h_two_odd hb,omg_mul ha hb]
theorem h_dyadic (i j:ℤ) (ha:a % 2=1) (hb:b % 2=1) (hc:c % 2=1) (hd:d % 2=1) :
    h.bit (2^i*((a:ℚ)/b)) (2^j*((c:ℚ)/d)) =
      eps (a*b)*eps (c*d)+(i:ZMod 2)*omg (c*d)+(j:ZMod 2)*omg (a*b) := by
  have h2 : (2:ℚ)≠0 := by norm_num
  have hi := zpow_ne_zero i h2
  have hj := zpow_ne_zero j h2
  have ha' := div_ne_zero (odd_int_ne ha) (odd_int_ne hb)
  have hc' := div_ne_zero (odd_int_ne hc) (odd_int_ne hd)
  rw [h.left_mul hi ha' (mul_ne_zero hj hc'),h.right_mul hi hj hc',
    h.right_mul ha' hj hc',h_zpow h2 hj,h.symmetric h2 hj,h_zpow h2 h2,h_two_two,
    h_zpow h2 hc',h_two_div hc hd,h.symmetric ha' hj,h_zpow h2 ha',
    h_two_div ha hb,h_odd_div ha hb hc hd]
  ring
theorem h_mod_one (hx:x≠0) (ha:a % 8=1) : h.bit x (a:ℚ) = 0 := by
  have ha' : a % 2=1 := by omega
  obtain ⟨i,b,c,hb,hc,rfl⟩ := decomp hx
  have hh := h_dyadic i 0 hb hc ha' (show (1:ℤ) % 2=1 by decide)
  have he : eps a = 0 := by rw [eps,ite_eq_right (by omega)]
  have hw : omg a = 0 := by rw [omg,ite_eq_right (by omega)]
  simpa [he,hw] using hh
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicM1FiveData
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1000000 in
theorem cleared {u v z:ℤ} {α:K} (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee:(u:K)-v*a=eps (-1)*α^5) {γ:O} (hg:(γ:K)=α) :
    (u-v*A:O)^2 * (6+5*A+4*A^2)*(Cc z)^5 =
    ((u-v*A:O)^2+3*(u+v*A)^2)*(γ^3)^5 := by
  apply RingOfIntegers.coe_injective
  change algebraMap O K _ = algebraMap O K _
  change algebraMap O K γ=α at hg
  simp only [Cc,map_mul,map_add,map_pow,map_sub,map_ofNat,map_intCast,map_one,hg]
  change ((u:K)-v*a)^2*t*(a*(1-a)*z)^5=(((u:K)-v*a)^2+3*(u+v*a)^2)*(α^3)^5
  have h0 := denom hα ee
  have hr : ((u:K)-v*a)^2 * (w u v)^2 = ((u:K)+v*a)^2 := by
    rw [← mul_pow,w,mul_div_cancel₀ _ h0]
  have hc : a*(1-a)*z=c z α*α^3 := by rw [c,div_mul_cancel₀ _ (pow_ne_zero 3 hα)]
  rw [hc,mul_pow,←mul_assoc,mul_assoc _ t,c_spec he hα ee]
  linear_combination 3*((α^3)^5)*hr
set_option maxHeartbeats 1000000 in
theorem five_values (φ : O →+* ZMod 125) (ha:φ A=53)
    {u v z:ℤ} {α:K} (hc:IsCoprime u v) (he:u^3-2*v^3=z^5) (hα:α≠0)
    (ee:(u:K)-v*a=eps (-1)*α^5) {γ:O} (hg:(γ:K)=α) (h5:γ^5=(1-A)*(u-v*A)) :
    rho5 (φ γ)≠0 ∧
    ((rho25 (φ (num z γ B1))=20*rho25 (φ (γ^3)) ∧
      rho25 (φ (num z γ B2))=5*rho25 (φ (γ^3))) ∨
     (rho5 (φ (num z γ B1))=4*rho5 (φ (γ^3)) ∧
      rho5 (φ (num z γ B2))=4*rho5 (φ (γ^3)))) := by
  obtain ⟨hu,hv⟩ := disks hc ee
  have hh := congrArg φ (cleared he hα ee hg)
  have hg' := congrArg φ h5
  simp only [map_mul,map_add,map_pow,map_sub,map_ofNat,map_intCast,map_one,ha] at hh hg'
  obtain ⟨h1,h2⟩ := five_calc u v (φ (Cc z)) (φ γ)
    (by rw [map_intCast];exact hv) (by rw [map_intCast,map_intCast];exact hu) hg' hh
  refine ⟨h1,?_⟩
  have hb1 : φ B1=53^2-1 := by unfold B1;rw [map_sub,map_pow,map_one,ha]
  have hb2 : φ B2=1-53 := by unfold B2;rw [map_sub,map_one,ha]
  rcases h2 with h|h
  · left
    rw [← map_pow] at h
    simp only [num,map_sub,map_mul,hb1,hb2,h]
    exact (show ∀ y : ZMod 25,
      3*y-rho25 (53^2-1)*y=20*y ∧ 3*y-rho25 (1-53)*y=5*y by decide +kernel) _
  · right
    rw [← map_pow] at h
    simp only [num,map_sub,map_mul,hb1,hb2,h]
    exact (show ∀ y : ZMod 5,
      2*y-rho5 (53^2-1)*y=4*y ∧ 2*y-rho5 (1-53)*y=4*y by decide +kernel) _
set_option maxHeartbeats 1000000 in
theorem lift25 (φ:O →+* ZMod 125) (ha:φ A=53)
    (Y:O) (hh:rho25 (φ Y)=0) : ∃ r:O, (A^2+3*A+9)*Y=25*r := by
  obtain ⟨i,j,k,rfl⟩ := integralCoordinates Y
  have h53 : rho25 (φ A)=3 := by rw [ha];decide
  have he : ((i+3*j+9*k:ℤ):ZMod 25)=0 := by
    simp only [map_add,map_mul,map_pow,map_intCast,h53] at hh
    push_cast
    linear_combination hh
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp he
  have hm' : (i:O)+3*j+9*k=25*m := by exact_mod_cast hm
  refine ⟨(A^2+3*A+9)*m-(j+k*(A+3)),?_⟩
  linear_combination (A^2+3*A+9)*hm' + ((j:O)+k*(A+3))*A_relation
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10TransportThree
open NumberField IsDedekindDomain WithZero
open FctCube10.PureCubic
open scoped Classical nonZeroDivisors
noncomputable section
namespace FctCube10.CubicQR.Tame.Over
private theorem fraction_bits {R F:Type} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    [Field F] [Algebra R F] [IsFractionRing R F] (s:R) (hs:Prime s)
    (f g : F → ZMod 2)
    (hf : ∀ x y:F,x≠0 → y≠0 → f (x*y) = f x + f y)
    (hg : ∀ x y:F,x≠0 → y≠0 → g (x*y) = g x + g y)
    (hsym : f (algebraMap R F s)=g (algebraMap R F s))
    (hu : ∀ w:R,¬s∣w → f (algebraMap R F w)=g (algebraMap R F w))
    (x:F) (hx:x≠0) : f x=g x := by
  let ι := algebraMap R F
  have hι {b:R} : ι b ≠ 0 ↔ b ≠ 0 :=
    map_ne_zero_iff ι (IsFractionRing.injective R F)
  have hi (b:R) (hb:b≠0) : f (ι b)=g (ι b) := by
    obtain ⟨w,e,hw⟩ :=
      (FiniteMultiplicity.of_not_isUnit hs.not_isUnit hb).exists_eq_pow_mul_and_not_dvd
    have hn : w ≠ 0 := by rintro rfl; exact hw (dvd_zero _)
    have h (n:ℕ) : f (ι (s^n*w))=g (ι (s^n*w)) := by
      induction n with
      | zero => rw [pow_zero,one_mul];exact hu w hw
      | succ n ih =>
        have ht := hι.mpr (mul_ne_zero (pow_ne_zero n hs.ne_zero) hn)
        rw [pow_succ',mul_assoc,map_mul ι s,hf _ _ (hι.mpr hs.ne_zero) ht,
            hg _ _ (hι.mpr hs.ne_zero) ht,ih]
        exact congrArg (· + g (ι (s^n*w))) hsym
    rw [e];exact h _
  obtain ⟨a,b,hb,eq⟩ := IsFractionRing.div_surjective R x
  have hb' := nonZeroDivisors.ne_zero hb
  have hb'' := hι.mpr hb'
  have he : x*ι b = ι a := by rw [←eq];exact div_mul_cancel₀ _ hb''
  have ha := hι.mp (show ι a≠0 by rw [←he];exact mul_ne_zero hx hb'')
  apply add_right_cancel (b:=f (ι b))
  rw [←hf x _ hx hb'',he,hi a ha,hi b hb',←hg x _ hx hb'',he]
theorem symbol_three_aux (q:ℚ) (hq:q=3 ∨ ∃ n:ℤ, q=(n:ℚ) ∧ ¬(3:ℤ)∣n)
    (z:K) (hz:z≠0) :
    localBit P3.point (q:K) z =
    localBit (Rational.place 3) q (Algebra.norm ℚ z) := by
  refine fraction_bits s3 s3_prime (localBit P3.point (q:K))
    (fun y => localBit (Rational.place 3) q (Algebra.norm ℚ y)) ?_ ?_
    (s3_symbol q hq) (W3_symbol q hq) z hz
  · intro x y hx hy
    rw [localBit_symm,localBit_mul _ hx hy,localBit_symm _ x,localBit_symm _ y]
  · intro x y hx hy
    rw [map_mul,localBit_symm,localBit_mul _ (Algebra.norm_ne_zero_iff.mpr hx)
      (Algebra.norm_ne_zero_iff.mpr hy),localBit_symm _ (Algebra.norm ℚ x),
      localBit_symm _ (Algebra.norm ℚ y)]
theorem symbol_three (q:ℚ) (z:K) (hq:q≠0) (hz:z≠0) :
    localBit P3.point (q:K) z =
    localBit (Rational.place 3) q (Algebra.norm ℚ z) := by
  refine fraction_bits (3:ℤ) (Int.prime_iff_natAbs_prime.mpr (by decide))
    (fun v:ℚ => localBit P3.point (v:K) z)
    (fun v:ℚ => localBit (Rational.place 3) v (Algebra.norm ℚ z)) ?_ ?_ ?_ ?_ q hq
  · intro x y hx hy
    rw [Rat.cast_mul,localBit_mul _ (Rat.cast_ne_zero.mpr hx) (Rat.cast_ne_zero.mpr hy)]
  · intro x y hx hy
    exact localBit_mul _ hx hy _
  · exact symbol_three_aux _ (Or.inl (by norm_num)) z hz
  · intro n hn
    exact symbol_three_aux _ (Or.inr ⟨n,by simp,hn⟩) z hz
theorem at_three (q:ℚ) (z:K) (hq:q≠0) (hz:z≠0) :
    ∑ P : Over 3, localBit P.point (q:K) z =
      localBit (Rational.place 3) q (Algebra.norm ℚ z) := by
  rw [Finset.sum_eq_single P3, symbol_three q z hq hz]
  · exact fun P _ h ↦ (h (P3_eq P)).elim
  · simp
end FctCube10.CubicQR.Tame.Over
end
end
