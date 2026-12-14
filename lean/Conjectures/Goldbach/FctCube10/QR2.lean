import Conjectures.Goldbach.FctCube10.QR1

section
-- C10CubicM1Coords
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1500000 in
theorem eighth_one {α : 𝓞 K} (φ : 𝓞 K →+* ZMod 2) (ha:φ A=0) (h:φ α=1) :
    ∃ d:𝓞 K, α^8=1+4*d := by
  obtain ⟨i,j,k,hi⟩ := integralCoordinates α
  have h1 : (i:ZMod 2)=1 := by simpa [hi,ha] using h
  have h2 : ((i-1:ℤ):ZMod 2)=0 := by simp [h1]
  obtain ⟨m,hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h2
  let x : 𝓞 K := m*A^2+j+k*A
  have ht : α=1+A*x := by
    have hm' : (i:𝓞 K)-1=2*m := by exact_mod_cast hm
    unfold x
    linear_combination hi + hm' - (m:𝓞 K)*A_relation
  refine ⟨2*A*x + 7*A^2*x^2 + 14*A^3*x^3 + 35*A*x^4 + 14*A^5*x^5 +
    7*A^6*x^6 + 2*A^7*x^7 + A^2*x^8, ?_⟩
  rw [ht]
  linear_combination (70*A*x^4 + A^2*(A^3+2)*x^8)*A_relation
set_option maxHeartbeats 1500000 in
theorem eighth {u v : ℤ} {α:K} (ho:u % 2=1) (ee : (u:K)-v*a=eps (-1)*α^5) :
    ∃ d:𝓞 K, α^8=1+4*(d:K) := by
  let B : 𝓞 K := (1-A)*(u-v*A)
  have hh : α^5=algebraMap (𝓞 K) K B := by
    unfold B
    rw [fifth_eq ee,map_mul,map_sub,map_sub,map_mul,map_one,map_intCast,map_intCast]
    rfl
  have hα : IsIntegral ℤ α := by
    apply IsIntegral.of_pow (n:=5) (by decide)
    rw [hh]
    exact RingOfIntegers.isIntegral_coe _
  let γ : 𝓞 K := ⟨α,hα⟩
  have hγ : γ^5=B := by
    apply RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (γ^5) = _
    rw [map_pow]
    exact hh
  obtain ⟨φ,ha⟩ := specialise (t:=(0:ZMod 2)) (by decide)
  have hu : (u:ZMod 2)=1 := by
    have hx : ((u-1:ℤ):ZMod 2)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by omega)
    apply sub_eq_zero.mp
    simpa using hx
  have h5 : φ γ^5=1 := by
    rw [← map_pow,hγ]
    simp [B,ha,hu]
  have h1 : φ γ=1 := (by decide : ∀ z:ZMod 2,z^5=1 → z=1) _ h5
  obtain ⟨d,hd⟩ := eighth_one φ ha h1
  refine ⟨d,?_⟩
  have h := congrArg (algebraMap (𝓞 K) K) hd
  rw [map_pow,map_add,map_one,map_mul,map_ofNat] at h
  exact h
set_option maxHeartbeats 1500000 in
theorem base_eq {u v z:ℤ} {α:K} (hα:α≠0) (ee : (u:K)-v*a=eps (-1)*α^5) :
    α^8*c z α = (z*(2*u+4*v):ℤ)+(z*(u-2*v):ℤ)*a+(z*(-2*u-v):ℤ)*a^2 := by
  have h : α^8*c z α=a*(1-a)*z*α^5 := by unfold c;field_simp
  rw [h,fifth_eq ee]
  push_cast
  linear_combination ((z:K)*(u+2*v-a*v))*a_relation
set_option maxHeartbeats 1500000 in
theorem coords {u v z:ℤ} {α:K} (ho:u % 2=1) (hα:α≠0) (ee : (u:K)-v*a=eps (-1)*α^5) :
    ∃ i j k l m n:ℤ,
    α^8*r1 z α = (z*(2*u+4*v)+1+4*i:ℤ) + (z*(u-2*v)+4*j:ℤ)*a +
      (z*(-2*u-v)-1+4*k:ℤ)*a^2 ∧
    α^8*r2 z α = (z*(2*u+4*v)-1+4*l:ℤ) + (z*(u-2*v)+1+4*m:ℤ)*a +
      (z*(-2*u-v)+4*n:ℤ)*a^2 := by
  obtain ⟨d,hd⟩ := eighth ho ee
  obtain ⟨i,j,k,hi⟩ := integralCoordinates (-(A^2-1)*d)
  obtain ⟨l,m,n,hl⟩ := integralCoordinates (-(1-A)*d)
  have hi' := congrArg (algebraMap (𝓞 K) K) hi
  have hl' := congrArg (algebraMap (𝓞 K) K) hl
  simp only [map_neg,map_mul,map_sub,map_add,map_one,map_intCast,map_pow] at hi' hl'
  change -(a^2-1)*(d:K)=(i:K)+j*a+k*a^2 at hi'
  change -(1-a)*(d:K)=(l:K)+m*a+n*a^2 at hl'
  refine ⟨i,j,k,l,m,n,?_,?_⟩
  · unfold r1 b1
    rw [mul_sub,base_eq hα ee,hd]
    push_cast
    linear_combination 4*hi'
  · unfold r2 b2
    rw [mul_sub,base_eq hα ee,hd]
    push_cast
    linear_combination 4*hl'
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusReduce
open FctCube10.PureCubic NumberField IsDedekindDomain
namespace FctCube10.CubicQR.S2
open Tame
noncomputable section
set_option maxHeartbeats 1350000 in
abbrev W := HeightOneSpectrum (𝓞 K)
set_option maxHeartbeats 1350000 in
abbrev k (P:W) := (𝓞 K) ⧸ P.asIdeal
set_option maxHeartbeats 1350000 in
abbrev ρ (P:W) := Ideal.Quotient.mk P.asIdeal
set_option maxHeartbeats 1350000 in
abbrev aP (P:W) := ρ P A
set_option maxHeartbeats 1350000 in
abbrev V (P:W) := P.valuation K
variable (P:W)
set_option maxHeartbeats 1350000 in
local instance kField : Field (k P) := Ideal.Quotient.field P.asIdeal
set_option maxHeartbeats 1350000 in
theorem V_int (i:ℤ) : V P (i:K)≤1 := by
  rw [← map_intCast (algebraMap (𝓞 K) K) i]; exact P.valuation_le_one _
set_option maxHeartbeats 1350000 in
theorem red_cast (i:ℤ) : red P (i:K)=(i:k P) := by simpa using red_int P (i:𝓞 K)
set_option maxHeartbeats 1350000 in
theorem VA : V P a≤1 := P.valuation_le_one A
set_option maxHeartbeats 1350000 in
theorem red_a : red P a=aP P := red_int P A
set_option maxHeartbeats 1350000 in
theorem aP3 : (aP P)^3=2 := by
  rw [aP,←map_pow,sub_eq_zero.mp A_relation,map_ofNat]
set_option maxHeartbeats 1350000 in
theorem Vsub {x y:K} (hx:V P x≤1) (hy:V P y≤1) : V P (x-y)≤1 :=
  (Valuation.map_sub ..).trans (max_le hx hy)
set_option maxHeartbeats 1350000 in
theorem Vmul {x y:K} (hx:V P x≤1) (hy:V P y≤1) : V P (x*y)≤1 := by
  rw [map_mul];exact (mul_le_of_le_one_right zero_le hy).trans hx
set_option maxHeartbeats 1350000 in
theorem Vpow {x:K} (hx:V P x≤1) (n:ℕ) : V P (x^n)≤1 := by
  rw [map_pow];exact pow_le_one₀ zero_le hx
set_option maxHeartbeats 1350000 in
theorem red_unit {x:K} (hx:V P x≤1) (hy:red P x≠0) : V P x=1 :=
  eq_of_le_of_not_lt hx (mt (red_eq_zero P hx).mpr hy)
set_option maxHeartbeats 1350000 in
theorem common_res {u v z:ℤ} {α:K}
    (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5)
    (hz:(z:k P)≠0) (hq:((u:k P)-v*aP P)^3=(z:k P)^5) :
    V P (c z α)≤1 ∧ (red P (c z α))^5=aP P^5*(1-aP P) := by
  have hq1 : V P (q u v)≤1 := Vsub P (V_int P u) (Vmul P (V_int P v) (VA P))
  have hqr : red P (q u v)=(u:k P)-v*aP P := by
    rw [q,red_sub P (V_int P u) (Vmul P (V_int P v) (VA P)),red_mul P (V_int P v) (VA P),
      red_cast,red_cast,red_a]
  have hqu : V P (q u v)=1 := red_unit P hq1 (by
    rw [hqr];intro h;rw [h,zero_pow (by decide: (3:ℕ)≠0)] at hq
    exact (pow_ne_zero 5 hz) hq.symm)
  have he := scaled_c eq hα hee
  have ht : V P (1-a)≤1 := Vsub P (map_one _).le (VA P)
  have hc : V P (c z α)≤1 := by
    have h := Vmul P (Vmul P (Vpow P (VA P) 5) ht) (Vpow P (V_int P z) 5)
    rw [←he,map_mul,map_pow,map_pow,hqu,one_pow,mul_one] at h
    by_contra! hbig
    exact h.not_gt (one_lt_pow₀ hbig (by decide))
  refine ⟨hc,?_⟩
  apply mul_right_cancel₀ (pow_ne_zero 5 hz)
  have hu := congrArg (red P) he
  rw [red_mul P (Vpow P hc 5) (Vpow P hq1 3),red_pow P hc,red_pow P hq1,hqr,hq,
    red_mul P (Vmul P (Vpow P (VA P) 5) ht) (Vpow P (V_int P z) 5),
    red_mul P (Vpow P (VA P) 5) ht,red_pow P (VA P),red_sub P (map_one _).le (VA P),
    red_pow P (V_int P z),red_one,red_a,red_cast] at hu
  exact hu
set_option maxHeartbeats 1350000 in
theorem cast_ne {n z:ℤ} (hn:Prime n) (h:(n:k P)=0) (hz:¬n∣z) : (z:k P)≠0 := by
  obtain ⟨i,j,e⟩ := hn.coprime_iff_not_dvd.mpr hz
  intro he
  have r := congrArg (Int.cast : ℤ → k P) e
  simp [h,he] at r
set_option maxHeartbeats 1350000 in
theorem aP_of_three (h3:(3:k P)=0) : aP P= -1 := by
  apply sub_eq_zero.mp
  by_contra h
  apply pow_ne_zero 3 h
  linear_combination aP3 P + (aP P^2+aP P+1)*h3
set_option maxHeartbeats 1350000 in
theorem every_three (h3:(3:k P)=0) (y:k P) : y^3=y := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : CharP (k P) 3 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h3)
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨i,j,l,rfl⟩ := integralCoordinates w
  simp only [map_add,map_mul,map_pow,map_intCast,show Ideal.Quotient.mk P.asIdeal A = -1 from aP_of_three P h3]
  change frobenius (k P) 3 _ = _
  simp
set_option maxHeartbeats 1350000 in
theorem at_three {u v z:ℤ} {α:K}
    (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5)
    (hz:¬3∣z) (h3:(3:k P)=0) :
    V P (c z α)≤1 ∧ red P (c z α)=1 := by
  have hz' := cast_ne P (n:=3) (Int.prime_iff_natAbs_prime.mpr (by decide)) (by exact_mod_cast h3) hz
  have hq:((u:k P)-v*aP P)^3=(z:k P)^5 := by
    rw [aP_of_three P h3]
    have he : (u:k P)^3-2*(v:k P)^3=(z:k P)^5 := by
      have he := congrArg (Int.cast : ℤ → k P) eq
      push_cast at he
      exact he
    linear_combination he+((u:k P)^2*v+u*(v:k P)^2+(v:k P)^3)*h3
  obtain ⟨hc,hc5⟩ := common_res P eq hα hee hz' hq
  refine ⟨hc,?_⟩
  rw [aP_of_three P h3,show (5:ℕ)=3+2 by decide,pow_add,every_three P h3,← pow_succ',every_three P h3] at hc5
  linear_combination hc5-h3
set_option maxHeartbeats 1350000 in
theorem at_five {u v z:ℤ} {α:K}
    (hc:IsCoprime u v) (eq:u^3-2*v^3=z^5) (hα:α≠0) (hee:q u v=eps 2*α^5)
    (h5:(5:k P)=0) :
    V P (c z α)≤1 ∧ red P (c z α)=1+aP P := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : CharP (k P) 5 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr (by exact_mod_cast h5)
  obtain ⟨hu,_,hz⟩ := disk5 hc eq hee
  have hz' := cast_ne P (n:=5) (Int.prime_iff_natAbs_prime.mpr (by decide)) (by exact_mod_cast h5) hz
  have hq:((u:k P)-v*aP P)^3=(z:k P)^5 := by
    obtain ⟨j,rfl⟩ := hu
    have he : ((5*j:ℤ):k P)^3-2*(v:k P)^3=(z:k P)^5 := by
      have he := congrArg (Int.cast : ℤ → k P) eq
      push_cast at he
      simpa using he
    rw [Int.cast_mul,Int.cast_ofNat,h5,zero_mul] at he ⊢
    rw [zero_sub,neg_pow,mul_pow,aP3]
    linear_combination he
  obtain ⟨hc',h5c⟩ := common_res P eq hα hee hz' hq
  refine ⟨hc',?_⟩
  apply frobenius_inj (k P) 5
  rw [map_add,map_one,frobenius_def,frobenius_def,h5c]
  linear_combination -(aP P^3+2)*aP3 P - h5
end
end FctCube10.CubicQR.S2
end
section
-- C10CubicTame
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame
variable {K : Type} [Field K] [NumberField K]
variable (P : HeightOneSpectrum (𝓞 K)) {x y z : K}
def sqBit {k : Type} [CommRing k] (a:k) : ZMod 2 := if IsSquare a then 0 else 1
theorem sqBit_mul {k : Type} [Field k] [Finite k] (a b:k) (ha:a≠0) (hb:b≠0) :
    sqBit (a*b) = sqBit a + sqBit b := by
  letI : Fintype k := Fintype.ofFinite _
  have h := map_mul (quadraticChar k) a b
  rw [quadraticChar_apply,quadraticChar_apply,quadraticChar_apply] at h
  simp only [quadraticCharFun,ha,hb,mul_ne_zero ha hb,ite_false] at h
  by_cases h1:IsSquare a <;> by_cases h2:IsSquare b <;> by_cases h3:IsSquare (a*b) <;>
    simp only [sqBit,h1,h2,h3,ite_true,ite_false] at h ⊢ <;> first | decide | norm_num at h
def pi : K := (P.valuation_exists_uniformizer K).choose
theorem pi_ne : pi P ≠ 0 := P.valuation_uniformizer_ne_zero K
theorem pi_ord : ord P (pi P) = 1 := by
  rw [ord,pi,(P.valuation_exists_uniformizer K).choose_spec,log_exp,neg_neg]
def angular (x:K) := x * pi P ^ (-ord P x)
theorem angular_unit (hx:x≠0) : P.valuation K (angular P x)=1 := by
  unfold angular
  have he := zpow_ne_zero (-ord P x) (pi_ne P)
  rw [←ord_zero P (mul_ne_zero hx he),ord_mul P hx he,ord_zpow,pi_ord,mul_one,add_neg_cancel]
theorem angular_mul (hx:x≠0) (hy:y≠0) :
    angular P (x*y) = angular P x * angular P y := by
  unfold angular
  rw [ord_mul P hx hy,neg_add,zpow_add₀ (pi_ne P)]
  ring
def angularBit (x:K) : ZMod 2 := sqBit (red P (angular P x))
theorem angularBit_mul (hx:x≠0) (hy:y≠0) :
    angularBit P (x*y) = angularBit P x + angularBit P y := by
  have ha := angular_unit P hx
  have hb := angular_unit P hy
  letI : Field (𝓞 K ⧸ P.asIdeal) := Ideal.Quotient.field _
  have : Infinite (𝓞 K) := Infinite.of_injective (Nat.cast : ℕ → 𝓞 K) Nat.cast_injective
  letI : Finite (𝓞 K ⧸ P.asIdeal) := (Ideal.absNorm_ne_zero_iff _).mp
    (mt Ideal.absNorm_eq_zero_iff.mp P.ne_bot)
  unfold angularBit
  rw [angular_mul P hx hy,red_mul P ha.le hb.le]
  exact sqBit_mul _ _ (red_ne_zero P ha) (red_ne_zero P hb)
theorem angularBit_unit (hx:P.valuation K x=1) :
    angularBit P x = sqBit (red P x) := by
  have h:x≠0 := by rintro rfl; simp at hx
  rw [angularBit,angular,(ord_zero P h).mpr hx,neg_zero,zpow_zero,mul_one]
def localBit (x y:K) : ZMod 2 := (ord P x: ZMod 2) * ord P y * angularBit P (-1)
    + (ord P x: ZMod 2)*angularBit P y + (ord P y: ZMod 2)*angularBit P x
theorem localBit_mul (hx:x≠0) (hy:y≠0) (z:K) :
    localBit P (x*y) z = localBit P x z + localBit P y z := by
  simp only [localBit,ord_mul P hx hy,angularBit_mul P hx hy,Int.cast_add]; ring
theorem localBit_symm (x y:K) : localBit P x y = localBit P y x := by
  unfold localBit; ring
theorem localBit_unit_left (hx:P.valuation K x=1) (_hy:y≠0) :
    localBit P x y=(ord P y:ZMod 2)*sqBit (red P x) := by
  have hx' : x ≠ 0 := by rintro rfl; simp at hx
  simp [localBit,angularBit_unit P hx,(ord_zero P hx').mpr hx]
theorem localBit_units (hx:P.valuation K x=1) (hy:P.valuation K y=1) :
    localBit P x y=0 := by
  have hy' : y ≠ 0 := by rintro rfl; simp at hy
  rw [localBit_unit_left P hx hy',(ord_zero P hy').mpr hy,Int.cast_zero,zero_mul]
theorem localBit_neg_self (hx:x≠0) : localBit P x (-x)=0 := by
  have hn := angularBit_mul P (neg_ne_zero.mpr one_ne_zero) hx
  rw [neg_one_mul] at hn
  rw [localBit,ord_neg,hn]
  generalize (ord P x:ZMod 2) = n
  generalize angularBit P x = a
  generalize angularBit P (-1) = b
  revert n a b
  decide
theorem localBit_small (hx:x≠0) (hs:P.valuation K x<1) : localBit P x (1-x)=0 := by
  have ho : P.valuation K (1-x)≤1 := ((P.valuation K).map_sub 1 x).trans (max_le (by simp) hs.le)
  have h1 : red P (1-x)=1 := by
    rw [red_sub P (by simp) hs.le,red_one,(red_eq_zero P hs.le).mpr hs,sub_zero]
  have hu : P.valuation K (1-x)=1 := ho.eq_or_lt.resolve_right (fun h =>
    one_ne_zero (h1.symm.trans ((red_eq_zero P ho).mpr h)))
  rw [localBit_symm,localBit_unit_left P hu hx,h1]
  simp [sqBit,IsSquare.one]
theorem localBit_steinberg (hx:x≠0) (hne:x≠1) : localBit P x (1-x)=0 := by
  have hy := sub_ne_zero.mpr (Ne.symm hne)
  rcases lt_trichotomy (P.valuation K x) 1 with hs|hs|hs
  · exact localBit_small P hx hs
  · have h : P.valuation K (1-x) ≤ 1 :=
      ((P.valuation K).map_sub 1 x).trans (max_le (by simp) hs.le)
    rcases h.eq_or_lt with h|h
    · exact localBit_units P hs h
    · rw [localBit_symm,←sub_sub_cancel 1 x]
      simpa only [sub_sub_cancel] using localBit_small P hy h
  · have hix := inv_ne_zero hx
    have hh : P.valuation K x⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hs
    have he : 1-x = (-x)*(1-x⁻¹) := by field_simp; ring
    have hh' : 1-x⁻¹ ≠ 0 := right_ne_zero_of_mul (he ▸ hy)
    have hi := localBit_mul P hx hix (1-x⁻¹)
    rw [mul_inv_cancel₀ hx,localBit_small P hix hh,add_zero,
        localBit_unit_left P (map_one _) hh',red_one,sqBit,ite_eq_left IsSquare.one,mul_zero] at hi
    rw [he,localBit_symm,localBit_mul P (neg_ne_zero.mpr hx) hh',
      localBit_symm P (-x) x,localBit_neg_self P hx,localBit_symm,← hi,add_zero]
theorem finite_int {a:𝓞 K} (ha:a≠0) :
    {v:HeightOneSpectrum (𝓞 K) | v.valuation K (a:K) ≠ 1}.Finite := by
  have h0:Ideal.span {a}≠(0:Ideal (𝓞 K)) := by
    simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using ha
  have hf : {v:HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {a}}.Finite := by
    rw [← Set.finite_coe_iff, Set.coe_ofPred]
    haveI := UniqueFactorizationMonoid.fintypeSubtypeDvd (Ideal.span {a}) h0
    refine Finite.of_injective (fun v => (⟨(v : HeightOneSpectrum (𝓞 K)).asIdeal, v.2⟩ :
      {x // x ∣ Ideal.span {a}})) ?_
    intro v w hvw
    exact Subtype.coe_injective (HeightOneSpectrum.ext (by simpa using hvw))
  apply hf.subset
  intro v hv
  exact (v.valuation_lt_one_iff_dvd (K:=K) a).mp ((v.valuation_le_one a).lt_of_ne hv)
theorem finite_val (hx:x≠0) : {v:HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1}.Finite := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have ha : a≠0 := by rintro rfl; simp at hx
  apply ((finite_int ha).union (finite_int (nonZeroDivisors.ne_zero hb))).subset
  intro v hv
  simp only [Set.mem_union,Set.mem_ofPred_eq] at hv ⊢
  by_contra! h
  apply hv
  change v.valuation K ((a:K) / (b:K))=1
  rw [map_div₀,h.1,h.2,div_one]
def oddBit (x y:K) : ZMod 2 := if (2:𝓞 K) ∈ P.asIdeal then 0 else localBit P x y
theorem finite_oddBit (hx:x≠0) (hy:y≠0) :
    Function.HasFiniteSupport (fun v:HeightOneSpectrum (𝓞 K) => oddBit v x y) := by
  apply ((finite_val hx).union (finite_val hy)).subset
  intro v hv
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! h
  apply hv
  simp [oddBit,localBit_units v h.1 h.2]
def realBit (σ:K →+* ℝ) (x y:K) : ZMod 2 := if σ x<0 ∧ σ y<0 then 1 else 0
theorem realBit_mul (σ:K →+* ℝ) (hx:x≠0) (hy:y≠0) (z:K) :
    realBit σ (x*y) z = realBit σ x z + realBit σ y z := by
  simp only [realBit,map_mul]
  have hx0 := (map_ne_zero σ).mpr hx
  have hy0 := (map_ne_zero σ).mpr hy
  by_cases hz:σ z<0
  · rcases lt_or_gt_of_ne hx0 with h|h <;> rcases lt_or_gt_of_ne hy0 with h'|h' <;>
      simp [mul_neg_iff,hz, h,h',not_lt.mpr h.le,not_lt.mpr h'.le,SteinbergSign.sum_self]
  · simp [hz]
def H (σ:K →+* ℝ) : SteinbergSign K where
  bit x y := realBit σ x y + ∑ᶠ v, oddBit v x y
  left_mul {x y z} hx hy hz := by
    rw [realBit_mul σ hx hy,add_add_add_comm (realBit σ x z) _ (realBit σ y z) _,
      ←finsum_add_distrib (finite_oddBit hx hz) (finite_oddBit hy hz)]
    congr 1
    refine finsum_congr fun v => ?_
    by_cases h:(2:𝓞 K)∈v.asIdeal <;> simp [oddBit,h,localBit_mul v hx hy]
  symmetric {x y} _ _ := by
    congr 1
    · simp [realBit,and_comm]
    · exact finsum_congr fun v => by rw [oddBit,oddBit,localBit_symm]
  steinberg {x} hx hn := by
    have hr : realBit σ x (1-x) = 0 := by
      rw [realBit,ite_eq_right]
      simp only [map_sub,map_one]; rintro ⟨h1,h2⟩; linarith
    simp [hr,oddBit,localBit_steinberg _ hx hn]
  neg_self {x} hx := by
    have hr : realBit σ x (-x) = 0 := by
      rw [realBit,ite_eq_right]
      simp only [map_neg]; rintro ⟨h1,h2⟩; linarith
    simp [hr,oddBit,localBit_neg_self _ hx]
end FctCube10.CubicQR.Tame
end
end
section
-- C10CubicSignResidues
open FctCube10.PureCubic
open FctCube10.PureCubic.Five
namespace FctCube10.CubicQR
open S2Residue
def linearE (x y : ℤ) : ZMod 2 :=
  S2Residue.eps (x:ZMod 4) + notZero (y:ZMod 4)
def linearL (_x y : ℤ) : ZMod 2 := (y:ZMod 2)
theorem coeff_ne {x y w : ℤ} (hx : x % 2=1) :
    (x:K)+y*a+w*a^2 ≠ 0 := by
  intro hz
  exact (by omega : x≠0) (coordinates_unique a_relation hz).1
theorem odd_cast {x : ℤ} (h : x % 2=1) : (x:ZMod 2)=1 := by
  have hd : (2:ℤ)∣(x-1) := by omega
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-1) 2).mpr hd
  push_cast at h0
  exact sub_eq_zero.mp h0
theorem linear_ne {x y : ℤ} (hx : x % 2=1) : (x:K)+y*a≠0 := by
  simpa using (coeff_ne (y:=y) (w:=0) hx)
variable (H : SteinbergSign K)
theorem cubicE (hE : ∀ x y : ℤ, x % 2=1 →
    H.bit (1-a) ((x:K)+y*a) = linearE x y)
    {x y w : ℤ} (hx : x % 2=1) (hy : y % 2=1) :
    H.bit (1-a) ((x:K)+y*a+w*a^2) = eBit ((x:ZMod 4),(y:ZMod 4),(w:ZMod 4)) := by
  have he : (1-a:K)≠0 := by
    simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-1) (by decide))
  have hq : (y:K)-(w:K)*a≠0 := by
    simpa [sub_eq_add_neg] using (linear_ne (y:=-w) hy)
  have hm : (x*y-2*w^2) % 2=1 := by
    rw [Int.sub_emod,Int.mul_emod x y 2,hx,hy,Int.mul_emod 2 (w^2) 2]
    simp
  rw [H.quadratic (sub_eq_zero.mp a_relation) _ he (coeff_ne hx) hq]
  have hxy : (x:K)*(y:K)-2*(w:K)^2+((y:K)^2-(x:K)*(w:K))*a =
      ((x*y-2*w^2:ℤ):K)+((y^2-x*w:ℤ):K)*a := by push_cast; ring
  rw [hxy,hE (x*y-2*w^2) (y^2-x*w) hm,
    show (y:K)-(w:K)*a=(y:K)+(-w:ℤ)*a by push_cast;ring,hE y (-w) hy]
  unfold linearE eBit
  push_cast
  simp only [notZero,neg_eq_zero,add_assoc]
theorem cubicL (hL : ∀ x y : ℤ, x % 2=1 →
    H.bit (1-2*a) ((x:K)+y*a) = linearL x y)
    {x y w : ℤ} (hx : x % 2=1) (hy : y % 2=1) :
    H.bit (1-2*a) ((x:K)+y*a+w*a^2) = 1 := by
  have hL0 : (1-2*a:K)≠0 := by
    simpa [sub_eq_add_neg] using (linear_ne (x:=1) (y:=-2) (by decide))
  have hq : (y:K)-(w:K)*a≠0 := by
    simpa [sub_eq_add_neg] using (linear_ne (y:=-w) hy)
  have hm : (x*y-2*w^2) % 2=1 := by
    rw [Int.sub_emod,Int.mul_emod x y 2,hx,hy,Int.mul_emod 2 (w^2) 2]
    simp
  rw [H.quadratic (sub_eq_zero.mp a_relation) _ hL0 (coeff_ne hx) hq,
    show (x:K)*(y:K)-2*(w:K)^2+((y:K)^2-(x:K)*(w:K))*a =
      ((x*y-2*w^2:ℤ):K)+((y^2-x*w:ℤ):K)*a by push_cast;ring,
    hL (x*y-2*w^2) (y^2-x*w) hm,
    show (y:K)-(w:K)*a=(y:K)+(-w:ℤ)*a by push_cast;ring,hL y (-w) hy]
  unfold linearL
  push_cast
  rw [odd_cast hx,odd_cast hy]
  have htwo : (2:ZMod 2)=0 := by decide
  linear_combination -(w:ZMod 2)*htwo
theorem cubic_zero_of_linear {D:K} (hD : D ≠ 0)
    (h : ∀ x y : ℤ, x % 2=1 → H.bit D ((x:K)+y*a)=0)
    {x y w : ℤ} (hx : x % 2=1) :
    H.bit D ((x:K)+y*a+w*a^2)=0 := by
  have odd_case {x y w : ℤ} (hx : x % 2=1) (hy : y % 2=1) :
      H.bit D ((x:K)+y*a+w*a^2)=0 := by
    have hq : (y:K)-(w:K)*a≠0 := by
      simpa [sub_eq_add_neg] using (linear_ne (y:=-w) hy)
    have hm : (x*y-2*w^2) % 2=1 := by
      rw [Int.sub_emod,Int.mul_emod x y 2,hx,hy,Int.mul_emod 2 (w^2) 2]
      simp
    rw [H.quadratic (sub_eq_zero.mp a_relation) _ hD (coeff_ne hx) hq,
      show (x:K)*(y:K)-2*(w:K)^2+((y:K)^2-(x:K)*(w:K))*a =
        ((x*y-2*w^2:ℤ):K)+((y^2-x*w:ℤ):K)*a by push_cast;ring,
      h (x*y-2*w^2) (y^2-x*w) hm,
      show (y:K)-(w:K)*a=(y:K)+(-w:ℤ)*a by push_cast;ring,h y (-w) hy,add_zero]
  by_cases hy : y % 2=1
  · exact odd_case hx hy
  have hqty : y % 2=0 := by omega
  have hMx : (x+2*w) % 2=1 := by omega
  have hMy : (x+y) % 2=1 := by omega
  have hh := odd_case (w:=y+w) hMx hMy
  have he : (1+a:K)≠0 := by simpa using (linear_ne (x:=1) (y:=1) (by decide))
  have hfact : ((x:K)+y*a+w*a^2)*(1+a) =
      ((x+2*w:ℤ):K)+(x+y:ℤ)*a+(y+w:ℤ)*a^2 := by
    push_cast
    linear_combination (w:K)*a_relation
  rw [← hfact,H.right_mul hD (coeff_ne hx) he,
    show H.bit D (1+a)=0 by simpa using h 1 1 (by decide),add_zero] at hh
  exact hh
end FctCube10.CubicQR
end
section
-- C10CubicM1Data
open NumberField
namespace FctCube10.PureCubic.Five.CubicM1
noncomputable section
set_option maxHeartbeats 1500000 in
abbrev Coeff := Tr (ZMod 4)
set_option maxHeartbeats 1500000 in
def row₁ (q : ZMod 4) : Coeff := (3,1,q+1)
set_option maxHeartbeats 1500000 in
def row₂ (q : ZMod 4) : Coeff := (1,2,q+2)
set_option maxHeartbeats 1500000 in
def red4 (f:Tr ℤ) : Coeff := (f.1,f.2.1,f.2.2)
set_option maxHeartbeats 1500000 in
theorem finite_rows : ∀ u v z : ZMod 4, u.val % 2=1 → u^3-2*v^3=z^5 →
    (z*(2*u+4*v)+1,z*(u-2*v),z*(-2*u-v)-1)=row₁ (u*v) ∧
    (z*(2*u+4*v)-1,z*(u-2*v)+1,z*(-2*u-v))=row₂ (u*v) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem product_rows : ∀ q : ZMod 4,
    mul (row₁ q) (row₂ q)=(3,3,1) ∨ mul (row₁ q) (row₂ q)=(1,3,1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem actual_rows {u v z:ℤ} {α:K} (ho:u % 2=1) (he:u^3-2*v^3=z^5)
    (hα:α≠0) (ee : (u:K)-v*a=eps (-1)*α^5) :
    ∃ f g : Tr ℤ,
    α^8*r1 z α = (f.1:K)+f.2.1*a+f.2.2*a^2 ∧
    α^8*r2 z α = (g.1:K)+g.2.1*a+g.2.2*a^2 ∧
    red4 f=row₁ ((u:ZMod 4)*v) ∧ red4 g=row₂ ((u:ZMod 4)*v) := by
  obtain ⟨i,j,k,l,m,n,h1,h2⟩ := coords (z:=z) ho hα ee
  have h := congrArg (Int.cast : ℤ → ZMod 4) he
  push_cast at h
  have hu : (u:ZMod 4).val % 2=1 := by have hval := ZMod.val_intCast (n:=4) u; omega
  have hh := finite_rows u v z hu h
  refine ⟨(z*(2*u+4*v)+1+4*i,z*(u-2*v)+4*j,z*(-2*u-v)-1+4*k),
    (z*(2*u+4*v)-1+4*l,z*(u-2*v)+1+4*m,z*(-2*u-v)+4*n),h1,h2,?_,?_⟩
  · simpa [red4,show (4:ZMod 4)=0 by decide] using hh.1
  · simpa [red4,show (4:ZMod 4)=0 by decide] using hh.2
set_option maxHeartbeats 1500000 in
theorem data {u v z : ℤ} {α : K} (hc : IsCoprime u v) (ho : u % 2=1)
    (he : u^3-2*v^3=z^5) (hα : α≠0) (ee : (u:K)-v*a=eps (-1)*α^5) :
    ((u:ZMod 25)=2*v ∨ (u:ZMod 25)=5*v) ∧ (v:ZMod 5)≠0 ∧
    D (c z α)=(3*w u v)^2 ∧
    ∃ x y w X Y W : ℤ,
    α^8*r1 z α = (x:K)+y*a+w*a^2 ∧
    α^8*r2 z α = (X:K)+Y*a+W*a^2 ∧
    ((x:ZMod 4),(y:ZMod 4),(w:ZMod 4))=row₁ ((u:ZMod 4)*v) ∧
    ((X:ZMod 4),(Y:ZMod 4),(W:ZMod 4))=row₂ ((u:ZMod 4)*v) := by
  obtain ⟨h1,h2⟩ := disks hc ee
  obtain ⟨f,g,h3,h4,h5,h6⟩ := actual_rows ho he hα ee
  exact ⟨h1,h2,square_eq he hα ee,f.1,f.2.1,f.2.2,g.1,g.2.1,g.2.2,h3,h4,h5,h6⟩
end
end FctCube10.PureCubic.Five.CubicM1
end
section
-- C10CubicQRPlusFive
open FctCube10.PureCubic NumberField IsDedekindDomain
namespace FctCube10.CubicQR.S2
open Tame
noncomputable section
variable (P:W)
set_option maxHeartbeats 1700000 in
local instance kFld : Field (k P) := Ideal.Quotient.field P.asIdeal
set_option maxHeartbeats 1700000 in
theorem char_five (h5 : (5:𝓞 K) ∈ P.asIdeal) : (5:k P)=0 := by
  rw [←map_ofNat (ρ P)];exact Ideal.Quotient.eq_zero_iff_mem.mpr h5
set_option maxHeartbeats 1700000 in
theorem char_three (h3 : (3:𝓞 K) ∈ P.asIdeal) : (3:k P)=0 := by
  rw [←map_ofNat (ρ P)];exact Ideal.Quotient.eq_zero_iff_mem.mpr h3
set_option maxHeartbeats 1700000 in
theorem p_five (hp:p∈P.asIdeal) : (5:k P)=0 :=
  char_five P (by rw [←p_prod];exact P.asIdeal.mul_mem_right _ hp)
set_option maxHeartbeats 1700000 in
theorem p'_five (hp:p'∈P.asIdeal) : (5:k P)=0 :=
  char_five P (by rw [←p_prod];exact P.asIdeal.mul_mem_left _ hp)
set_option maxHeartbeats 1700000 in
theorem aP_of_p (hp:p∈P.asIdeal) : aP P=3 := by
  have hp0 : aP P^2-aP P-1=0 := by
    rw [aP,←map_pow,←map_sub,←map_one (ρ P),←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  linear_combination 3*aP3 P - 3*(aP P+1)*hp0 - (aP P)*p_five P hp
set_option maxHeartbeats 1700000 in
theorem aP_of_p' (hp:p'∈P.asIdeal) : -2*aP P^2-aP P-3=0 := by
  have hp0 : ρ P p'=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp
  rw [p',map_sub,map_sub,map_mul,map_pow,map_neg,map_ofNat,map_ofNat] at hp0
  exact hp0
set_option maxHeartbeats 1700000 in
theorem p'_degree (hp:p'∈P.asIdeal) : Ideal.absNorm P.asIdeal=25 := by
  have hd : Ideal.absNorm P.asIdeal ∣ 25 := by
    rw [←p'_norm]
    exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hp)
  have hn : Ideal.absNorm P.asIdeal ≠ 1 := fun h => P.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hc : Ideal.absNorm P.asIdeal ≠ 5 := by
    intro hh
    rw [Ideal.absNorm_eq_natCard] at hh
    have : Finite (k P) := Nat.finite_of_card_ne_zero (by rw [show Nat.card (k P)=5 from hh];decide)
    letI : Fintype (k P) := Fintype.ofFinite _
    have hf : aP P ^ 5=aP P := by
      rw [← show Fintype.card (k P)=5 by rw [←Nat.card_eq_fintype_card];exact hh]
      exact FiniteField.pow_card _
    have he : aP P = 1 := by
      linear_combination 3*(aP P)^2*aP3 P - 3*hf - 3*aP_of_p' P hp - (aP P+2)*p'_five P hp
    have ha := aP3 P
    rw [he] at ha
    exact one_ne_zero (show (1:k P)=0 by linear_combination -ha)
  have hl := Nat.le_of_dvd (by decide : (0:ℕ)<25) hd
  exact (show ∀ n:Fin 26,n.val∣25 → n.val≠1 → n.val≠5 → n.val=25 by decide +kernel)
    ⟨_,by omega⟩ hd hn hc
set_option maxHeartbeats 1700000 in
theorem p'_max : (Ideal.span {p'}).IsMaximal := by
  have ht : Ideal.span {p'}≠⊤ := by rw [ne_eq,Ideal.absNorm_eq_one_iff.symm,p'_norm]; decide
  obtain ⟨J,hJ,hsub⟩ := Ideal.exists_le_maximal _ ht
  have hp : p'∈J := (Ideal.span_singleton_le_iff_mem _).mp hsub
  have hn : J≠⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at hp
    have ht := p'_norm
    rw [hp,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.absNorm_bot] at ht
    omega
  have h : Ideal.absNorm J=25 := p'_degree ⟨J,hJ.isPrime,hn⟩ hp
  obtain ⟨I,hI⟩ := Ideal.dvd_iff_le.mpr hsub
  have he := p'_norm
  rw [hI,map_mul,h] at he
  have ht : I=⊤ := Ideal.absNorm_eq_one_iff.mp (by omega)
  rw [hI,ht,Ideal.mul_top]
  exact hJ
set_option maxHeartbeats 1700000 in
theorem p'_ne : p'≠0 := by
  intro h
  have ht := p'_norm
  rw [h,Ideal.span_singleton_eq_bot.mpr rfl,Ideal.absNorm_bot] at ht
  omega
set_option maxHeartbeats 1700000 in
theorem p'_prime : Prime p' := (Ideal.span_singleton_prime p'_ne).mp p'_max.isPrime
set_option maxHeartbeats 1700000 in
def P5 : W := ⟨Ideal.span {p},(Ideal.span_singleton_prime p_prime.ne_zero).mpr p_prime,
  mt Ideal.span_singleton_eq_bot.mp p_prime.ne_zero⟩
set_option maxHeartbeats 1700000 in
def Q5 : W := ⟨Ideal.span {p'},p'_max.isPrime,mt Ideal.span_singleton_eq_bot.mp p'_ne⟩
set_option maxHeartbeats 1700000 in
theorem sep : P5 ≠ Q5 := by
  intro h
  have hn : Ideal.absNorm P5.asIdeal=5 := p_norm
  have hm : Ideal.absNorm Q5.asIdeal=25 := p'_norm
  rw [h,hm] at hn
  omega
set_option maxHeartbeats 1700000 in
theorem memP5 : p∈P5.asIdeal := Ideal.subset_span (Set.mem_singleton _)
set_option maxHeartbeats 1700000 in
theorem memQ5 : p'∈Q5.asIdeal := Ideal.subset_span (Set.mem_singleton _)
set_option maxHeartbeats 1700000 in
theorem eqP (hp:p∈P.asIdeal) : P=P5 := by
  apply HeightOneSpectrum.ext
  exact ((P5.isPrime.isMaximal P5.ne_bot).eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hp)).symm
set_option maxHeartbeats 1700000 in
theorem eqQ (hp:p'∈P.asIdeal) : P=Q5 := by
  apply HeightOneSpectrum.ext
  exact (p'_max.eq_of_le P.isPrime.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr hp)).symm
set_option maxHeartbeats 1700000 in
theorem split_five (h5:(5:𝓞 K)∈P.asIdeal) : P=P5 ∨ P=Q5 := by
  rw [←p_prod] at h5
  exact (P.isPrime.mem_or_mem h5).imp (eqP P) (eqQ P)
end
end FctCube10.CubicQR.S2
end
section
-- C10CubicTameGood
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Tame
variable {K : Type} [Field K] [NumberField K]
variable (P : HeightOneSpectrum (𝓞 K)) {x y : K}
theorem val_sub_of_lt (hy:P.valuation K y<P.valuation K x) :
    P.valuation K (x-y)=P.valuation K x := by
  refine le_antisymm (((P.valuation K).map_sub x y).trans (max_le le_rfl hy.le)) ?_
  have h := (P.valuation K).map_add (x-y) y
  rw [sub_add_cancel] at h
  exact (le_max_iff.mp h).resolve_right hy.not_ge
theorem val_one_sub_lt (hy:1<P.valuation K x) :
    P.valuation K (1-x)=P.valuation K x := by
  rw [Valuation.map_sub_swap]
  exact val_sub_of_lt P (by rwa [map_one])
theorem good (t b c:K) (h3:P.valuation K 3=1) (ht:P.valuation K t=1)
    (hb:P.valuation K b≤1) (hd:P.valuation K (-3*(1-t*b^5))=1)
    (hc:c-b≠0) (hs:IsSquare (-3*(1-t*c^5))) :
    localBit P (-3*(1-t*b^5)) (c-b)=0 := by
  obtain ⟨r,hr⟩ := hs
  rcases lt_trichotomy (P.valuation K (c-b)) 1 with hp|hu|hn
  · have hv : P.valuation K c≤1 := by
      have h := (P.valuation K).map_add (c-b) b
      rw [sub_add_cancel] at h
      exact h.trans (max_le hp.le hb)
    have he : red P c=red P b := by
      rw [←sub_eq_zero,←red_sub P hv hb]
      exact (red_eq_zero P hp.le).mpr hp
    have hc' : P.valuation K (c^5) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ zero_le hv
    have hb' : P.valuation K (b^5) ≤ 1 := by
      rw [map_pow]; exact pow_le_one₀ zero_le hb
    have hc'' : P.valuation K (t*c^5) ≤ 1 := by rw [map_mul,ht,one_mul];exact hc'
    have hb'' : P.valuation K (t*b^5) ≤ 1 := by rw [map_mul,ht,one_mul];exact hb'
    have h03 : P.valuation K (-3)≤1 := by rw [Valuation.map_neg,h3]
    have hs' : P.valuation K (1-t*c^5)≤1 :=
      ((P.valuation K).map_sub ..).trans (max_le (by simp) hc'')
    have ht' : P.valuation K (1-t*b^5)≤1 :=
      ((P.valuation K).map_sub ..).trans (max_le (by simp) hb'')
    have hh : P.valuation K r ≤ 1 := by
      have he' := congrArg (P.valuation K) hr
      rw [map_mul,map_mul,Valuation.map_neg,h3,one_mul] at he'
      by_contra! hp'
      exact (one_lt_mul_of_lt_of_le hp' hp'.le).not_ge (he' ▸ hs')
    have he' : IsSquare (red P (-3*(1-t*b^5))) := by
      refine ⟨red P r, ?_⟩
      rw [←red_mul P hh hh,←hr,red_mul P h03 ht',red_mul P h03 hs',
        red_sub P (by simp) hb'',red_sub P (by simp) hc'',red_mul P ht.le hc',
        red_mul P ht.le hb',red_pow P hb,red_pow P hv,he]
    rw [localBit_unit_left P hd hc,sqBit,ite_eq_left he',mul_zero]
  · exact localBit_units P hd hu
  · have hv : 1<P.valuation K c := by
      by_contra! hv
      exact hn.not_ge (((P.valuation K).map_sub ..).trans (max_le hv hb))
    have hv' : 1<P.valuation K (t*c^5) := by
      rw [map_mul,ht,one_mul,map_pow]
      exact one_lt_pow₀ hv (by decide)
    have hm := congrArg (P.valuation K) hr
    rw [map_mul,map_mul,Valuation.map_neg,h3,one_mul,
        val_one_sub_lt P hv',map_mul,ht,one_mul,map_pow] at hm
    have hm' := congrArg WithZero.log hm
    have hr0 : P.valuation K r ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at hm
      exact pow_ne_zero 5 (ne_of_gt (zero_lt_one.trans hv)) hm
    rw [log_pow,log_mul hr0 hr0,nsmul_eq_mul] at hm'
    have hp : (ord P (c-b):ZMod 2)=0 := by
      rw [ord,val_sub_of_lt P (hb.trans_lt hv)]
      let n : ℤ := 2 * log (P.valuation K c)-log (P.valuation K r)
      have hz : -log (P.valuation K c) = 2*n := by unfold n; norm_num at hm'; omega
      rw [hz]; push_cast
      rw [show (2:ZMod 2)=0 by decide,zero_mul]
    rw [localBit_unit_left P hd hc,hp,zero_mul]
end FctCube10.CubicQR.Tame
end
end
section
-- C10RationalPlace
open NumberField IsDedekindDomain WithZero
open scoped Classical
noncomputable section
namespace FctCube10.CubicQR.Rational
def h : SteinbergSign ℚ := Tame.H (algebraMap ℚ ℝ)
variable (p : ℕ) [fp : Fact p.Prime]
def place : HeightOneSpectrum (𝓞 ℚ) :=
  have h0 : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
  ⟨Ideal.span {(p:𝓞 ℚ)}, (Ideal.span_singleton_prime h0).mpr
    ((MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp (by
      rw [map_natCast]; exact Nat.prime_iff_prime_int.mp fp.out)),
    mt Ideal.span_singleton_eq_bot.mp h0⟩
theorem place_eq : (place p).asIdeal = Ideal.span {(p:𝓞 ℚ)} := rfl
theorem mem_place (a : ℤ) : (a:𝓞 ℚ) ∈ (place p).asIdeal ↔ (p:ℤ) ∣ a := by
  rw [place_eq, Ideal.mem_span_singleton]
  constructor
  · intro hh
    simpa using map_dvd Rat.ringOfIntegersEquiv hh
  · intro hh
    simpa using map_dvd Rat.ringOfIntegersEquiv.symm hh
theorem nat_mem_place (n : ℕ) : (n:𝓞 ℚ) ∈ (place p).asIdeal ↔ p ∣ n := by
  simpa only [Int.cast_natCast,Int.ofNat_dvd] using mem_place p n
theorem place_ord : Tame.ord (place p) (p:ℚ)=1 := by
  have he := (place p).intValuation_singleton (Nat.cast_ne_zero.mpr fp.out.ne_zero)
    (place_eq p)
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=ℚ)] at he
  have he' : (place p).valuation ℚ (p:ℚ) = exp (-1 : ℤ) := by simpa using he
  rw [Tame.ord,he',log_exp,neg_neg]
theorem place_unique (P : HeightOneSpectrum (𝓞 ℚ)) (hp : (p:𝓞 ℚ) ∈ P.asIdeal) :
    P = place p := by
  apply HeightOneSpectrum.ext
  exact ((place p).isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr hp)).symm
theorem place_prime_iff (q : ℕ) [fq : Fact q.Prime] :
    place p = place q ↔ p = q := by
  constructor
  · intro hh
    apply (Nat.prime_dvd_prime_iff_eq fp.out fq.out).mp
    rw [← nat_mem_place, hh, nat_mem_place]
  · rintro rfl; rfl
theorem prime_unit (P : HeightOneSpectrum (𝓞 ℚ)) (hp : P ≠ place p) :
    P.valuation ℚ (p:ℚ) = 1 := by
  have he := HeightOneSpectrum.intValuation_eq_one_iff.mpr
    (mt (place_unique p P) hp)
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=ℚ)] at he
  simpa using he
theorem int_cast_red (P : HeightOneSpectrum (𝓞 ℚ)) (a:ℤ) :
    Tame.red P (a:ℚ) = Ideal.Quotient.mk P.asIdeal (a:𝓞 ℚ) := by
  simpa using Tame.red_int P (a:𝓞 ℚ)
theorem square_red (a:ℤ) :
    IsSquare (Tame.red (place p) (a:ℚ)) ↔ IsSquare (a:ZMod p) := by
  have he (b:ℤ) :
      Ideal.Quotient.mk (place p).asIdeal (a:𝓞 ℚ) =
      Ideal.Quotient.mk (place p).asIdeal (b:𝓞 ℚ) *
      Ideal.Quotient.mk (place p).asIdeal (b:𝓞 ℚ) ↔
      (a:ZMod p)=(b:ZMod p)*(b:ZMod p) := by
    rw [eq_comm,← map_mul, Ideal.Quotient.eq, ← Int.cast_mul, ← Int.cast_sub,
      mem_place,← Int.cast_mul, ZMod.intCast_eq_intCast_iff_dvd_sub]
  rw [int_cast_red]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    have hr : ((Rat.ringOfIntegersEquiv r : ℤ):𝓞 ℚ) = r := by
      apply Rat.ringOfIntegersEquiv.injective
      rw [map_intCast,Int.cast_id]
    refine ⟨(Rat.ringOfIntegersEquiv r:ZMod p), (he _).mp ?_⟩
    rw [hr]
    exact hx
  · rintro ⟨x,hx⟩
    obtain ⟨r,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨_, (he r).mpr hx⟩
theorem sqBit_at (a:ℤ) :
    Tame.sqBit (Tame.red (place p) (a:ℚ)) =
      if jacobiSym a p = -1 then 1 else 0 := by
  simp only [Tame.sqBit, square_red, ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  split <;> simp_all
theorem place_unit (a:ℤ) (ha : ¬ (p:ℤ) ∣ a) :
    (place p).valuation ℚ (a:ℚ)=1 := by
  have he := HeightOneSpectrum.intValuation_eq_one_iff.mpr (mt (mem_place p a).mp ha)
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K:=ℚ)] at he
  simpa using he
theorem odd_at (ho : p ≠ 2) (a:ℤ) (ha : ¬ (p:ℤ) ∣ a) :
    Tame.oddBit (place p) (a:ℚ) (p:ℚ) =
      if jacobiSym a p = -1 then 1 else 0 := by
  have hn : (2:𝓞 ℚ) ∉ (place p).asIdeal := by
    simpa using mt ((nat_mem_place p 2).trans (Nat.prime_dvd_prime_iff_eq fp.out Nat.prime_two)).mp ho
  rw [Tame.oddBit, ite_eq_right hn, Tame.localBit_unit_left _ (place_unit p a ha)
    (Nat.cast_ne_zero.mpr fp.out.ne_zero), place_ord, Int.cast_one, one_mul, sqBit_at]
end FctCube10.CubicQR.Rational
end
end
section
-- C10CubicD2Bit
namespace FctCube10.CubicQR
open FctCube10.PureCubic
theorem d2_even_residues (x y : ZMod 8) :
    x.val % 2=1 → y.val % 2=0 → (x^3+2*y^3)*x^3=1 := by revert x y;decide +kernel
theorem d2_odd_residues (x y : ZMod 4) :
    x.val % 2=1 → y.val % 2=1 → (x^3+2*y^3)*x^3=3 ∧ (y+2*x)*y=3 := by
  revert x y
  decide +kernel
structure RationalBitInputs (h : SteinbergSign ℚ) where
  unit_one : ∀ {p q : ℤ}, p % 2=1 → q % 2=1 → p*q % 8=1 → ∀ {r:ℚ}, r≠0 →
    h.bit ((p:ℚ)/q) r=0
  unit_three : ∀ {p q u v : ℤ}, p % 2=1 → q % 2=1 → u % 2=1 → v % 2=1 →
    p*q % 4=3 → u*v % 4=3 → h.bit ((p:ℚ)/q) ((u:ℚ)/v)=1
theorem d2_linear_bit (H : SteinbergSign K) (h : SteinbergSign ℚ) (R : RationalBitInputs h)
    (project : ∀ {q X Y : ℚ}, q≠0 → ((X:K)+(Y:K)*a)≠0 →
      H.bit (q:K) ((X:K)+(Y:K)*a)=h.bit q (X^3+2*Y^3))
    {x y : ℤ} (hx : x % 2=1) :
    H.bit (1-2*a) ((x:K)+y*a) = (y:ZMod 2) := by
  let A := (1-2*a:K)
  have hA : A≠0 := by
    simpa [A,sub_eq_add_neg] using (linear_ne (x:=1) (y:=-2) (by decide))
  have hx0 : x≠0 := by omega
  have hxQ : (x:ℚ)≠0 := by exact_mod_cast hx0
  have hxK : (x:K)≠0 := by exact_mod_cast hx0
  have projectA {q:ℚ} (hq:q≠0) : H.bit (q:K) A = h.bit q (-15) := by
    have hA' : ((1:ℚ):K)+((-2:ℚ):K)*a ≠ 0 := by
      simpa [A,sub_eq_add_neg] using hA
    have H0 := project (X:=1) (Y:=-2) hq hA'
    norm_num at H0
    simpa [A,sub_eq_add_neg] using H0
  have neg15_all {r:ℚ} (hr : r≠0) : h.bit (-15) r=0 := by
    simpa using R.unit_one (p:=-15) (q:=1) (by decide) (by decide) (by decide) hr
  have hxsign : H.bit A (x:K)=0 := by
    have hhx := projectA hxQ
    have hxcast : ((x:ℚ):K)=(x:K) := by norm_cast
    rw [hxcast] at hhx
    rw [H.symmetric hA hxK,hhx,h.symmetric hxQ (by norm_num : (-15:ℚ)≠0),neg15_all hxQ]
  by_cases hy0 : y=0
  · subst y
    simpa [A] using hxsign
  let k : ℚ := -(y:ℚ)/(x:ℚ)
  have hyQ : (y:ℚ)≠0 := by exact_mod_cast hy0
  have hk : k≠0 := div_ne_zero (neg_ne_zero.mpr hyQ) hxQ
  let B : K := 1-(k:K)*a
  have hXB : (x:K)*B=(x:K)+y*a := by
    unfold B k
    push_cast
    field_simp [hxK]
    ring
  have hB : B≠0 := fun hB =>
    linear_ne hx (by rw [←hXB,hB,mul_zero])
  have hAB : H.bit A ((x:K)+y*a) = H.bit A B := by
    rw [←hXB,H.right_mul hA hxK hB,hxsign,zero_add]
  rw [← show A=1-2*a from rfl,hAB]
  by_cases hkd : k=2
  · have hBA : B=A := by simp [B,A,hkd]
    rw [hBA,H.diagonal hA,H.symmetric hA (by norm_num : (-1:K)≠0)]
    have hneg := projectA (q:= -1) (by norm_num)
    norm_num at hneg
    rw [hneg,h.symmetric (by norm_num : (-1:ℚ)≠0)
      (by norm_num : (-15:ℚ)≠0),neg15_all (by norm_num : (-1:ℚ)≠0)]
    have hxy : -y=2*x := by
      exact_mod_cast (show -(y:ℚ)=2*x from (div_eq_iff hxQ).mp hkd)
    have hye : 2∣y := by omega
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr hye).symm
  have hkdK : (k:K)≠(2:K) := by exact_mod_cast hkd
  have hkK : (k:K)≠0 := by exact_mod_cast hk
  have hS : 1-(2:ℚ)/k≠0 := by
    intro hzero
    have hh : (2:ℚ)/k=1 := by linear_combination -hzero
    apply hkd
    simpa using ((div_eq_iff hk).mp hh).symm
  have hT : 1-k/(2:ℚ)≠0 := by
    intro hzero
    have hh : k/(2:ℚ)=1 := by linear_combination -hzero
    exact hkd (by simpa using (div_eq_iff (by norm_num : (2:ℚ)≠0)).mp hh)
  have hh := H.linear (a:=a) (d:=2) (k:=(k:K))
    (by norm_num) hkK hkdK hA hB
  have hprojB : H.bit ((1-(2:ℚ)/k:ℚ):K) B =
      h.bit (1-2/k) (1+2*(-k)^3) := by
    have hB' : ((1:ℚ):K)+((-k:ℚ):K)*a ≠ 0 := by simpa [B,sub_eq_add_neg] using hB
    simpa [B,sub_eq_add_neg] using project (X:=1) (Y:=-k) hS hB'
  have hprojA := projectA hT
  have hTA : H.bit A (1-(k:K)/2)=0 := by
    have hT' : (1-(k:K)/2:K)≠0 := by exact_mod_cast hT
    rw [H.symmetric hA hT']
    have hTcast : (1-(k:K)/2:K)=((1-k/(2:ℚ):ℚ):K) := by push_cast; rfl
    rw [hTcast,hprojA,h.symmetric hT (by norm_num : (-15:ℚ)≠0),neg15_all hT]
  have hS' : (1-(2:K)/(k:K):K)=((1-(2:ℚ)/k:ℚ):K) := by push_cast; rfl
  change H.bit A B = H.bit A (1-(k:K)/2) + H.bit (1-(2:K)/(k:K)) B at hh
  rw [hTA,hS',hprojB,zero_add] at hh
  have hN : 1+2*(-k)^3 = ((x^3+2*y^3:ℤ):ℚ)/((x^3:ℤ):ℚ) := by
    unfold k
    push_cast
    field_simp [hxQ]
  have hS_rat : 1-2/k=((y+2*x:ℤ):ℚ)/(y:ℚ) := by
    unfold k
    push_cast
    field_simp [hxQ,hyQ]
    ring
  have mod2_one {u : ℤ} (hC : (u:ZMod 2)=1) : u % 2=1 := by
    have hV := ZMod.val_intCast (n:=2) u
    rw [hC] at hV
    exact hV.symm
  have hN_odd : (x^3+2*y^3) % 2=1 := by
    apply mod2_one
    push_cast
    rw [odd_cast hx,show (2:ZMod 2)=0 by decide,zero_mul,add_zero,one_pow]
  have hnz : (x^3+2*y^3:ℤ)≠0 := by omega
  have hNne : 1+2*(-k)^3 ≠ 0 := by
    rw [hN]
    exact div_ne_zero (by exact_mod_cast hnz) (by exact_mod_cast pow_ne_zero 3 hx0)
  rw [hh,h.symmetric hS hNne,hN,hS_rat]
  have hx3 : x^3 % 2=1 := by
    apply mod2_one
    push_cast
    rw [odd_cast hx,one_pow]
  by_cases hy : y % 2=1
  · have hyx : (y+2*x) % 2=1 := by omega
    have hvx := ZMod.val_intCast (n:=4) x
    have hvy := ZMod.val_intCast (n:=4) y
    obtain ⟨hM1,hM2⟩ := d2_odd_residues (x:ZMod 4) (y:ZMod 4) (by omega) (by omega)
    have hm1 : (x^3+2*y^3)*x^3 % 4=3 := by
      have hcast : (((x^3+2*y^3)*x^3:ℤ):ZMod 4)=3 := by simpa using hM1
      have hv := ZMod.val_intCast (n:=4) ((x^3+2*y^3)*x^3)
      rw [hcast] at hv
      exact hv.symm
    have hm2 : (y+2*x)*y % 4=3 := by
      have hcast : (((y+2*x)*y:ℤ):ZMod 4)=3 := by simpa using hM2
      have hv := ZMod.val_intCast (n:=4) ((y+2*x)*y)
      rw [hcast] at hv
      exact hv.symm
    rw [R.unit_three hN_odd hx3 hyx hy hm1 hm2,odd_cast hy]
  · have hy' : y % 2=0 := by omega
    have hx8 := ZMod.val_intCast (n:=8) x
    have hy8 := ZMod.val_intCast (n:=8) y
    have hM := d2_even_residues (x:ZMod 8) (y:ZMod 8) (by omega) (by omega)
    have hm : (x^3+2*y^3)*x^3 % 8=1 := by
      have hcast : (((x^3+2*y^3)*x^3:ℤ):ZMod 8)=1 := by simpa using hM
      have hv := ZMod.val_intCast (n:=8) ((x^3+2*y^3)*x^3)
      rw [hcast] at hv
      exact hv.symm
    rw [R.unit_one hN_odd hx3 hm (hS_rat ▸ hS)]
    exact ((ZMod.intCast_zmod_eq_zero_iff_dvd y 2).mpr (by omega)).symm
end FctCube10.CubicQR
end
