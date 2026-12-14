import Conjectures.Goldbach.FctCube10.OneTools
import Conjectures.Goldbach.FctCube10.OneData
import Mathlib.NumberTheory.Padics.PadicIntegers
import Conjectures.Goldbach.FctCube10.Cubic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Ramification
import Conjectures.Goldbach.FctCube10.Jacobian

section
-- C10MinusTwoData
open NumberField Module Polynomial IsDedekindDomain
namespace FctCube10.PureCubic.Five.MinusTwo
noncomputable section
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
abbrev L := AdjoinRoot (f (-2))
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
instance nfL : NumberField L := by
  let _ : Module.Finite K L := (AdjoinRoot.powerBasis (irreducible_f (-2)).ne_zero).finite
  exact NumberField.of_module_finite K _
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
def θ : L := AdjoinRoot.root (f (-2))
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
def tL : L := algebraMap K L a
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem t_cube : tL^3=2 := by rw [tL,←map_pow,sub_eq_zero.mp a_relation,map_ofNat]
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem theta5 : θ^5 = algebraMap K L (b (-2)) := root_X_pow_sub_C_pow 5 (b (-2))
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem theta_ne : θ≠0 := by
  intro h
  have hh:=theta5
  rw [h,zero_pow (by decide : (5:ℕ)≠0)] at hh
  exact (map_ne_zero_iff _ (algebraMap K L).injective).mpr (b_ne (-2)) hh.symm
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem norm_pi {p t:𝓞 L} (hp:p^5=t*(1-t)) (ht:t^3=2) : (Algebra.norm ℤ p).natAbs=2 := by
  have hu := (MinusOne.one_sub_unit ht).map (Algebra.norm ℤ)
  have he : (Algebra.norm ℤ (1-t)).natAbs=1 := by
    rcases Int.isUnit_iff.mp hu with hh|hh <;> rw [hh] <;> norm_num
  have hd : finrank ℚ L=15 := by
    rw [← Module.finrank_mul_finrank ℚ K L,PureCubic.degree,finrank_ext]
  have h2 : Algebra.norm ℤ (2:𝓞 L)=2^15 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank, hd] using
      (Algebra.norm_natCast (R:=ℤ) (S:=𝓞 L) 2)
  have hh : p^15=2*(1-t)^3 := by
    rw [show (15:ℕ)=5*3 by decide,pow_mul,hp,mul_pow,ht]
  have hn := congrArg (Algebra.norm ℤ) hh
  rw [map_pow,map_mul,map_pow,h2] at hn
  have ha := congrArg Int.natAbs hn
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,he,one_pow,mul_one] at ha
  exact Nat.pow_left_injective (by decide : (15:ℕ) ≠ 0) ha
set_option maxHeartbeats 2100000 in
set_option synthInstance.maxSize 2048 in
theorem uniformizer : ∃ p t:𝓞 L, (p:L)*θ=3*tL^5*(1-tL) ∧ (t:L)=tL ∧
    Prime p ∧ p^5=t*(1-t) ∧ t^3=2 := by
  let x:=3*tL^5*(1-tL)/θ
  have he : x^5=tL*(1-tL) := by
    unfold x
    rw [div_pow,div_eq_iff (pow_ne_zero _ theta_ne),theta5,tL]
    have h := Ramification.fifth_scaling (-2) 1
    rw [show (2:ℤ)*(-2)+5*1=1 by decide,eps_one] at h
    simpa only [map_mul,map_pow,map_ofNat,map_sub,map_one] using congrArg (algebraMap K L) h
  have hi : IsIntegral ℤ tL := integral_b (sub_eq_zero.mpr t_cube)
  have hj : IsIntegral ℤ x := IsIntegral.of_pow (n:=5) (by decide)
    (by rw [he]; exact hi.mul (isIntegral_one.sub hi))
  let p : 𝓞 L:=⟨x,hj⟩
  let t : 𝓞 L:=⟨tL,hi⟩
  have hp : p^5=t*(1-t) := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_mul,map_sub,map_one]
    exact he
  have ht : t^3=2 := by
    apply RingOfIntegers.coe_injective
    rw [map_pow,map_ofNat]
    exact t_cube
  refine ⟨p,t,div_mul_cancel₀ (3*tL^5*(1-tL)) theta_ne,rfl,?_,hp,ht⟩
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [Ideal.absNorm_span_singleton,norm_pi hp ht]
  exact (show Nat.Prime 2 by decide)
end
end FctCube10.PureCubic.Five.MinusTwo
end
section
-- C10MinusTwoValuation
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def pi : 𝓞 L := uniformizer.choose
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def t : 𝓞 L := uniformizer.choose_spec.choose
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_root : (pi:L)*θ=3*tL^5*(1-tL) := uniformizer.choose_spec.choose_spec.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem t_eq : (t:L)=tL := uniformizer.choose_spec.choose_spec.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_prime : Prime pi := uniformizer.choose_spec.choose_spec.2.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem pi_relation : pi^5=t*(1-t) := uniformizer.choose_spec.choose_spec.2.2.2.1
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem t_cube' : t^3=2 := uniformizer.choose_spec.choose_spec.2.2.2.2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def place : HeightOneSpectrum (𝓞 L) :=
  ⟨Ideal.span {pi},(Ideal.span_singleton_prime pi_prime.ne_zero).mpr pi_prime,
    mt Ideal.span_singleton_eq_bot.mp pi_prime.ne_zero⟩
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem place_def : place.asIdeal=Ideal.span {pi} := rfl
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
def v (x:L) : ℤ := -log (place.valuation L x)
variable {x y:L}
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_mul (hx:x≠0) (hy:y≠0) : v (x*y)=v x+v y := by
  rw [v,map_mul,log_mul ((place.valuation L).ne_zero_iff.mpr hx)
    ((place.valuation L).ne_zero_iff.mpr hy),neg_add,v,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_eq (hx:x≠0) (hy:y≠0) (h:v x<v y) : v (x+y)=v x := by
  rw [v,v,Valuation.map_add_eq_of_lt_left]
  exact (log_lt_log ((place.valuation L).ne_zero_iff.mpr hy)
    ((place.valuation L).ne_zero_iff.mpr hx)).mp (neg_lt_neg_iff.mp h)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_pow (x:L) (n:ℕ) : v (x^n) = n*v x := by
  rw [v,map_pow,log_pow,nsmul_eq_mul,v,mul_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_inv (x:L) : v x⁻¹ = - v x := by rw [v,map_inv₀,log_inv,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_neg (x:L) : v (-x) = v x := by rw [v,Valuation.map_neg,v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_pi : v (pi:L) = 1 := by
  rw [v,place.valuation_of_algebraMap pi,place.intValuation_singleton pi_prime.ne_zero rfl,log_exp,neg_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_t : v tL = 5 := by
  have hx : 1-t ∉ place.asIdeal := fun h =>
    place.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h (MinusOne.one_sub_unit t_cube'))
  have he := congrArg place.intValuation pi_relation
  rw [map_pow, place.intValuation_singleton pi_prime.ne_zero place_def,map_mul,
    place.intValuation_eq_one_iff.mpr hx,mul_one] at he
  rw [v,←t_eq,place.valuation_of_algebraMap t, ←he,log_pow,log_exp,nsmul_eq_mul]
  norm_num
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_two : v 2 = 15 := by rw [← t_cube,v_pow,v_t];norm_num
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_one : v 1 = 0 := by simp [v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_zero : v 0 = 0 := by simp [v]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem two_mem : (2:𝓞 L) ∈ place.asIdeal := by
  by_contra h
  have he := place.intValuation_eq_one_iff.mpr h
  have h2 := v_two
  rw [v,show (2:L)=algebraMap (𝓞 L) L (2:𝓞 L) by rw [map_ofNat],place.valuation_of_algebraMap,
    he,log_one] at h2
  norm_num at h2
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_div (hx:x≠0) (hy:y≠0) : v (x/y) = v x - v y := by
  rw [div_eq_mul_inv,v_mul hx (inv_ne_zero hy),v_inv,sub_eq_add_neg]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_odd {n:ℤ} (h:¬2 ∣ n) : v (n:L)=0 := by
  have he : Ideal.span {(2:ℤ)} = Ideal.comap (algebraMap ℤ (𝓞 L)) place.asIdeal := by
    have h1 := (Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by decide))
    apply (h1.isMaximal (mt Ideal.span_singleton_eq_bot.mp (by decide))).eq_of_le
      (place.isPrime.comap _).ne_top
    rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_ofNat]; exact two_mem
  have hn : (n:𝓞 L) ∉ place.asIdeal := by
    rw [← map_intCast (algebraMap ℤ (𝓞 L)) n,←Ideal.mem_comap,←he,Ideal.mem_span_singleton]
    exact h
  rw [v,show (n:L) = algebraMap (𝓞 L) L (n:𝓞 L) from (map_intCast _ _).symm,
      place.valuation_of_algebraMap,place.intValuation_eq_one_iff.mpr hn,log_one,neg_zero]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_int {n:ℤ} (hn:n≠0) : v (n:L)=15*(multiplicity (2:ℤ) n:ℤ) := by
  let k := multiplicity (2:ℤ) n
  obtain ⟨r,hr⟩ := pow_multiplicity_dvd (2:ℤ) n
  have hk : ¬2 ∣ r := by
    intro h
    have hm : FiniteMultiplicity (2:ℤ) n := Int.finiteMultiplicity_iff.mpr ⟨by decide,hn⟩
    apply hm.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
    rw [pow_succ]
    conv_rhs => rw [hr]
    exact mul_dvd_mul_left _ h
  have hr0 : r≠0 := fun h => hk (by rw [h];simp)
  have he : (n:L)=2^k*(r:L) := by
    conv_lhs => rw [hr]
    push_cast
    rfl
  rw [he,v_mul (pow_ne_zero k (by norm_num)) (Int.cast_ne_zero.mpr hr0),v_pow,
    v_two,v_odd hk,add_zero,mul_comm]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_rat {q:ℚ} (hq:q≠0) : v (q:L) = 15*padicValRat 2 q := by
  have hn : q.num≠0 := Rat.num_ne_zero.mpr hq
  have hd : (q.den:ℤ)≠0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def,← Int.cast_natCast,v_div (Int.cast_ne_zero.mpr hn) (Int.cast_ne_zero.mpr hd),
    v_int hn,v_int hd,padicValRat.multiplicity_sub_multiplicity, ←Int.natCast_multiplicity 2 q.den, Nat.cast_ofNat,mul_sub]
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ne (_hx:x≠0) (_hy:y≠0) (h:v x<v y) : x+y≠0 := by
  intro e
  have he := eq_neg_of_add_eq_zero_left e
  rw [he,v_neg] at h
  exact lt_irrefl _ h
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_add_ge (hx:x≠0) (hy:y≠0) (hs:x+y≠0) : min (v x) (v y) ≤ v (x+y) := by
  rw [v,v,v,min_le_iff,neg_le_neg_iff,neg_le_neg_iff]
  have h := (place.valuation L).map_add x y
  rcases le_max_iff.mp h with h|h
  · exact Or.inl ((log_le_log ((place.valuation L).ne_zero_iff.mpr hs)
      ((place.valuation L).ne_zero_iff.mpr hx)).mpr h)
  · exact Or.inr ((log_le_log ((place.valuation L).ne_zero_iff.mpr hs)
      ((place.valuation L).ne_zero_iff.mpr hy)).mpr h)
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 2048 in
theorem v_theta : v θ = 24 := by
  have ht : tL≠0 := by intro h; have hh:=v_t;rw [h,v_zero] at hh; contradiction
  have hp : (pi:L)≠0 := (map_ne_zero_iff _ RingOfIntegers.coe_injective).mpr pi_prime.ne_zero
  have hv3 : v 3=0 := by simpa using v_odd (n:=3) (by decide)
  have h1 : -(tL) ≠ 0 := neg_ne_zero.mpr ht
  have h2 : v 1 < v (-tL) := by rw [v_one,v_neg,v_t];decide
  have hn : 1-tL ≠ 0 := by simpa only [sub_eq_add_neg] using v_add_ne one_ne_zero h1 h2
  have hu : v (1-tL) = 0 := by simpa only [sub_eq_add_neg] using (v_add_eq one_ne_zero h1 h2).trans v_one
  have he := congrArg v pi_root
  rw [v_mul hp theta_ne,v_pi,v_mul (mul_ne_zero (by norm_num) (pow_ne_zero 5 ht)) hn,hu,
    v_mul (by norm_num) (pow_ne_zero 5 ht),hv3,v_pow,v_t] at he
  omega
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoDeep
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open NumberField
noncomputable section
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def At (x:L) (n:ℤ) : Prop := x≠0 ∧ v x=n
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def Ge (x:L) (n:ℤ) : Prop := x=0 ∨ n≤v x
variable {x y:L} {n m:ℤ}
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.mul (a:At x n) (b:At y m) : At (x*y) (n+m) :=
  ⟨mul_ne_zero a.1 b.1,by rw [v_mul a.1 b.1,a.2,b.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.neg (a:At x n) : At (-x) n := ⟨neg_ne_zero.mpr a.1,by rw [v_neg,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.square (a:At x n) : At (x^2) (n+n) := by rw [pow_two];exact a.mul a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.ge (a:At x n) : Ge x n := Or.inr a.2.ge
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.neg (a:Ge x n) : Ge (-x) n := by simp [Ge,v_neg] at *;exact a
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.weak (a:Ge x n) (h:m≤n) : Ge x m := a.imp_right (h.trans ·)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.mul (a:Ge x n) (b:Ge y m) : Ge (x*y) (n+m) := by
  by_cases hx:x=0
  · exact Or.inl (by rw [hx,zero_mul])
  by_cases hy:y=0
  · exact Or.inl (by rw [hy,mul_zero])
  exact Or.inr (by rw [v_mul hx hy]; exact add_le_add (a.resolve_left hx) (b.resolve_left hy))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.add (a:Ge x n) (b:Ge y n) : Ge (x+y) n := by
  by_cases hx:x=0
  · rwa [hx,zero_add]
  by_cases hy:y=0
  · rwa [hy,add_zero]
  by_cases h:x+y=0
  · exact Or.inl h
  exact Or.inr ((le_min (a.resolve_left hx) (b.resolve_left hy)).trans (v_add_ge hx hy h))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.add (a:At x n) (b:Ge y m) (h:n<m) : At (x+y) n := by
  by_cases hy:y=0
  · rwa [hy,add_zero]
  have l : v x < v y := a.2.trans_lt (h.trans_le (b.resolve_left hy))
  exact ⟨v_add_ne a.1 hy l,(v_add_eq a.1 hy l).trans a.2⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.sub (a:At x n) (b:Ge y m) (h:n<m) : At (x-y) n := by
  rw [sub_eq_add_neg]; exact a.add b.neg h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at2 : At 2 15 := ⟨by norm_num,v_two⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at1 : At 1 0 := ⟨one_ne_zero,v_one⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem no_nearby {z a:L} (ha:At a n) (hd:At (z-a^2) m) (ho:Odd m)
    (hl:m < 30+2*n) : ¬IsSquare z := by
  rintro ⟨b,rfl⟩
  have eq : b*b-a^2=(b-a)*(b+a) := by ring
  rw [eq] at hd
  have hm := hd.2
  have h1 := left_ne_zero_of_mul hd.1
  have h2 := right_ne_zero_of_mul hd.1
  rw [v_mul h1 h2] at hm
  have h3 : v ((b+a) + -(b-a)) = 15+n := by
    rw [show b+a+ -(b-a)=2*a by ring];exact (at2.mul ha).2
  obtain ⟨t,ht⟩ := ho
  rcases lt_trichotomy (v (b-a)) (v (b+a)) with h|h|h
  · rw [add_comm,v_add_eq (neg_ne_zero.mpr h1) h2 (by rwa [v_neg]),v_neg] at h3
    omega
  · omega
  · rw [v_add_eq h2 (neg_ne_zero.mpr h1) (by rwa [v_neg])] at h3
    omega
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.pow (a:At x n) (i:ℕ) : At (x^i) (i*n) := ⟨pow_ne_zero i a.1,by rw [v_pow,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.div (a:At x n) (b:At y m) : At (x/y) (n-m) := ⟨div_ne_zero a.1 b.1,by rw [v_div a.1 b.1,a.2,b.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.inv (a:At x n) : At x⁻¹ (-n) := ⟨inv_ne_zero a.1,by rw [v_inv,a.2]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem At.nonzero (a:At x n) : x≠0 := a.1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.sub (a:Ge x n) (b:Ge y n) : Ge (x-y) n := by rw [sub_eq_add_neg];exact a.add b.neg
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.raise (a:Ge x n) (i:ℕ) : Ge (x^i) (i*n) := by
  cases i with
  | zero => simpa using at1.ge
  | succ i =>
    by_cases hx:x=0
    · exact Or.inl (by rw [hx, zero_pow (Nat.succ_ne_zero _)])
    exact Or.inr (by rw [v_pow];exact mul_le_mul_of_nonneg_left (a.resolve_left hx) (by positivity))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem Ge.div (a:Ge x n) (b:At y m) : Ge (x/y) (n-m) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact a.mul b.inv.ge
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
abbrev P : L := (pi:L)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atP : At P 1 := ⟨by change (pi:L)≠0;exact_mod_cast pi_prime.ne_zero, v_pi⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atT : At tL 5 := by
  have h : tL≠0 := by intro h;have h' := t_cube;rw [h] at h';norm_num at h'
  exact ⟨h,v_t⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at3 : At 3 0 := by rw [show (3:L)=1+2 by norm_num];exact at1.add at2.ge (by decide)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem at4 : At 4 30 := by rw [show (4:L)=2^2 by norm_num];exact at2.square
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atTh : At (θ/4) (-6) := (show At θ 24 from ⟨theta_ne,v_theta⟩).div at4
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem P5 : P^5 = tL*(1-tL) := by
  have h := congrArg (algebraMap (𝓞 L) L) pi_relation
  simp only [map_pow,map_mul,map_sub,map_one,show algebraMap (𝓞 L) L t=tL from t_eq] at h
  exact h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem t_mod : Ge (tL-P^5) 10 := by
  rw [show tL-P^5=tL^2 by rw [P5];ring]
  exact atT.square.ge
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem two_mod : Ge (2-P^15) 20 := by
  rw [show 2-P^15=(tL-P^5)*(tL^2+tL*P^5+P^10) by rw [←t_cube];ring]
  exact t_mod.mul ((atT.square.ge.add (atT.ge.mul (atP.pow 5).ge)).add (atP.pow 10).ge)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
def lam (α:L) : L := (θ/4-α)⁻¹
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem atLam {α:L} (ha:Ge α 0) : At (lam α) 6 := (atTh.sub ha (by decide)).inv
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem lam_cong {α:L} (ha:Ge α 0) : Ge (lam α-P^6) 11 := by
  have h := atTh.sub ha (by decide)
  have hr : (θ/4)*P*tL=3*(1-tL) := by
    calc
      _ = (P*θ)*tL/4 := by ring
      _ = 3*(tL^3)^2*(1-tL)/4 := by rw [show P*θ=3*tL^5*(1-tL) from pi_root];ring
      _ = 3*(1-tL) := by rw [t_cube];ring
  have hh : 3*(1-tL)*lam α=P*tL*(1+α*lam α) := by
    have h1 : (θ/4-α)*lam α=1 := mul_inv_cancel₀ h.1
    linear_combination P*tL*h1-lam α*hr
  have hp : 3*(lam α-P^6)=P*(tL-P^5)+P*tL*(α*lam α)-2*P^6+3*tL*lam α := by linear_combination hh
  have hf : Ge (P*(tL-P^5)+P*tL*(α*lam α)-2*P^6+3*tL*lam α) 11 := by
    apply Ge.add _ ((at3.ge.mul atT.ge).mul (atLam ha).ge)
    exact (((atP.ge.mul t_mod).weak (by decide)).add
      (((atP.ge.mul atT.ge).mul (ha.mul (atLam ha).ge)).weak (by decide))).sub
      ((at2.ge.mul (atP.pow 6).ge).weak (by decide))
  rw [←hp] at hf
  have hu := hf.div at3
  rw [mul_div_cancel_left₀ _ at3.1] at hu
  exact hu
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoValuationK
open NumberField IsDedekindDomain WithZero
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
abbrev basePlace : HeightOneSpectrum (𝓞 K) := place.under (𝓞 K)
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem A_ne : A≠0 := by
  intro h;have H:=A_relation;rw [h] at H;norm_num at H
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem base_def : basePlace.asIdeal=Ideal.span {A} := by
  have hn : (Ideal.span {A}).absNorm=2 := by rw [Ideal.absNorm_span_singleton,norm_A];rfl
  have hp : (Ideal.span {A}).IsPrime :=
    Ideal.isPrime_of_irreducible_absNorm (by rw [hn];exact Nat.prime_two)
  symm
  apply (hp.isMaximal (mt Ideal.span_singleton_eq_bot.mp A_ne)).eq_of_le basePlace.isPrime.ne_top
  rw [Ideal.span_singleton_le_iff_mem]
  apply basePlace.isPrime.mem_of_pow_mem 3
  rw [sub_eq_zero.mp A_relation]
  change algebraMap (𝓞 K) (𝓞 L) (2:𝓞 K) ∈ place.asIdeal
  rw [map_ofNat];exact two_mem
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem ramification : place.asIdeal.ramificationIdx (𝓞 K) = 5 := by
  have he := v_t
  rw [tL,v,←basePlace.valuation_liesOver L place a,
    show a=(A:K) by rfl,basePlace.valuation_of_algebraMap A,
    basePlace.intValuation_singleton A_ne base_def,log_pow,log_exp,nsmul_eq_mul] at he
  omega
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem v_K_eq (x:K) :
    v (algebraMap K L x) = 5 * (-log (basePlace.valuation K x)) := by
  rw [v,←basePlace.valuation_liesOver L place x,ramification,log_pow,nsmul_eq_mul,mul_neg]
  norm_num
set_option maxHeartbeats 2700000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 140000 in
theorem v_K (x:K) : 5 ∣ v (algebraMap K L x) := ⟨_,v_K_eq x⟩
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoValuationTable
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
abbrev ι := algebraMap K L
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def Weight (x:L) (P:ℤ→Prop) := x≠0 → P (v x % 5)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem weight_add {x y:L} {P Q:ℤ→Prop} (a:Weight x P) (b:Weight y Q)
    (d:∀i, P i → Q i → False) :
    Weight (x+y) (fun z => P z ∨ Q z) ∧ (Ge (x+y) 50 → Ge x 50 ∧ Ge y 50) := by
  by_cases hx:x=0
  · subst x; rw [zero_add]
    exact ⟨fun h => Or.inr (b h),fun h => ⟨Or.inl rfl,h⟩⟩
  by_cases hy:y=0
  · subst y; rw [add_zero]
    exact ⟨fun h => Or.inl (a h),fun h => ⟨h,Or.inl rfl⟩⟩
  have h : v x≠v y := fun he => d _ (a hx) (by rw [he];exact b hy)
  rcases lt_or_gt_of_ne h with lt|gt
  · have he := v_add_eq hx hy lt
    refine ⟨fun _ => Or.inl (by rw [he];exact a hx),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hx hy lt)
    rw [he] at ht
    exact ⟨Or.inr ht,Or.inr (ht.trans lt.le)⟩
  · rw [add_comm]
    have he := v_add_eq hy hx gt
    refine ⟨fun _ => Or.inr (by rw [he];exact b hy),fun h => ?_⟩
    have ht := h.resolve_left (v_add_ne hy hx gt)
    rw [he] at ht
    exact ⟨Or.inr (ht.trans gt.le),Or.inr ht⟩
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem term {α:K} (ha:Ge (ι α) 0) (q:K) (i:ℕ) (hi:i≤4) :
    Weight (ι q*lam (ι α)^i) (fun t => t = (6*(i:ℤ)) % 5) ∧
    (Ge (ι q*lam (ι α)^i) 50 → Ge (ι q) 30) := by
  by_cases hz:ι q=0
  · rw [hz,zero_mul];simp [Weight,Ge]
  have hl := (atLam ha).pow i
  have he : v (ι q*lam (ι α)^i)=v (ι q)+i*6 := by rw [v_mul hz hl.1,hl.2]
  have h5 : 5 ∣ v (ι q) := v_K q
  constructor
  · intro _
    rw [he];omega
  · intro h
    have hv := h.resolve_left (mul_ne_zero hz hl.1)
    rw [he] at hv
    exact Or.inr (by omega)
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
theorem table {α:K} (ha:Ge (ι α) 0) (z0 z1 z2 z3 z4:K) {y:L}
    (h:y=ι z0+ι z1*lam (ι α)+ι z2*lam (ι α)^2+ι z3*lam (ι α)^3+ι z4*lam (ι α)^4)
    (hy:Ge y 50) :
    Ge (ι z0) 30 ∧ Ge (ι z1) 30 ∧ Ge (ι z2) 30 ∧ Ge (ι z3) 30 ∧ Ge (ι z4) 30 := by
  obtain ⟨a,ha'⟩ := term ha z0 0 (by decide)
  obtain ⟨b,hb'⟩ := term ha z1 1 (by decide)
  obtain ⟨c,hc'⟩ := term ha z2 2 (by decide)
  obtain ⟨d,hd'⟩ := term ha z3 3 (by decide)
  obtain ⟨e,he'⟩ := term ha z4 4 (by decide)
  obtain ⟨m1,s1⟩ := weight_add a b (by norm_num)
  obtain ⟨m2,s2⟩ := weight_add m1 c (by norm_num)
  obtain ⟨m3,s3⟩ := weight_add m2 d (by norm_num; omega)
  obtain ⟨_,s4⟩ := weight_add m3 e (by norm_num; omega)
  rw [h] at hy
  obtain ⟨p4,r4⟩ := s4 (by simp only [pow_zero,mul_one,pow_one]; exact hy)
  obtain ⟨p3,r3⟩ := s3 p4
  obtain ⟨p2,r2⟩ := s2 p3
  obtain ⟨r0,r1⟩ := s1 p2
  exact ⟨ha' r0,hb' r1,hc' r2,hd' r3,he' r4⟩
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def scale : K := 4*eps (-2)^2
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private def denom (α:K) := 3^5-scale*α^5
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem scale_at : At (ι scale) 30 := by
  have he : eps (-2)=((1-a)^2)⁻¹ := by
    have hh : eps (-2)*((1-a)^2)=1 := by
      rw [←eps_one,sq,←eps_add,←eps_add,show (-2:ℤ)+(1+1)=0 by decide,eps_zero]
    exact eq_inv_of_mul_eq_one_left hh
  rw [scale,he,map_mul,map_pow,map_ofNat,map_inv₀,map_pow,map_sub,map_one]
  exact at4.mul (at1.sub atT.ge (by decide)).square.inv.square
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem scaled : ι scale * (θ/4)^5 = 3^5 := by
  have h : scale*b (-2)=3^5*4^5 := by
    unfold scale b c
    field_simp [eps_ne (-2)]
    ring
  rw [div_pow,←mul_div_assoc,div_eq_iff (by norm_num : (4:L)^5≠0),theta5,←map_mul,h]
  rw [map_mul,map_pow,map_pow,map_ofNat,map_ofNat]
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
private theorem expansion {u x a:FctCube10.PureCubic.Five.MinusTwo.L} (h:u*x^5=3^5)
    (h0:x-a≠0) :
    (3^5-u*a^5)*(x-a)⁻¹^5 = u*(1+5*a*(x-a)⁻¹+10*a^2*(x-a)⁻¹^2+
       10*a^3*(x-a)⁻¹^3+5*a^4*(x-a)⁻¹^4) := by
  rw [←h]
  field_simp
  ring
set_option maxHeartbeats 2400000 in
set_option synthInstance.maxSize 2048 in
theorem lam5 {α:K} (ha:Ge (ι α) 0) :
    ∃ z0 z1 z2 z3 z4:K,
      lam (ι α)^5=ι z0+ι z1*lam (ι α)+ι z2*lam (ι α)^2+ι z3*lam (ι α)^3+ι z4*lam (ι α)^4 ∧
      Ge (ι z0) 30 ∧ Ge (ι z1) 30 ∧ Ge (ι z2) 30 ∧ Ge (ι z3) 30 ∧ Ge (ι z4) 30 := by
  have hd : At (ι (denom α)) 0 := by
    rw [denom,map_sub,map_pow,map_ofNat,map_mul,map_pow]
    exact (at3.pow 5).sub (scale_at.ge.mul (ha.raise 5)) (by decide)
  let r := scale / denom α
  have hr : Ge (ι r) 30 := by
    rw [show r = scale / denom α from rfl,map_div₀]
    exact (scale_at.div hd).ge
  have h5 : Ge (ι 5) 0 := by
    rw [map_ofNat,show (5:L)=1+4 by norm_num]
    exact (at1.add at4.ge (by decide)).ge
  have h10 : Ge (ι 10) 0 := by
    rw [show (10:K)=5+5 by norm_num,map_add];exact h5.add h5
  refine ⟨r, r*(5*α),r*(10*α^2),r*(10*α^3),r*(5*α^4),?_,hr,?_,?_,?_,?_⟩
  · have hh : ι (denom α)*lam (ι α)^5 = ι scale*(1+5*ι α*lam (ι α)+10*(ι α)^2*lam (ι α)^2+
        10*(ι α)^3*lam (ι α)^3+5*(ι α)^4*lam (ι α)^4) := by
      rw [denom,map_sub,map_pow,map_ofNat,map_mul,map_pow]
      exact expansion scaled (atTh.sub ha (by decide)).1
    dsimp only [r]
    simp only [map_div₀,map_mul,map_pow,map_ofNat]
    have h0 := hd.1
    field_simp
    linear_combination hh
  · rw [map_mul,map_mul];exact hr.mul (h5.mul ha)
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h10.mul (ha.raise 2))
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h10.mul (ha.raise 3))
  · rw [map_mul,map_mul,map_pow];exact hr.mul (h5.mul (ha.raise 4))
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoStartBase
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
open NumberField IsDedekindDomain WithZero
noncomputable section
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem residue_K {x:K} (hx:At (ι x) 0) : Ge (ι x-1) 5 := by
  have hx0 : x≠0 := fun h => hx.1 (by rw [h,map_zero])
  have he := hx.2
  change v (algebraMap K L x)=0 at he
  rw [v_K_eq] at he
  have h0 : log (basePlace.valuation K x)=0 := by omega
  have h1 : basePlace.valuation K x=1 := by
    rw [←WithZero.exp_log ((basePlace.valuation K).ne_zero_iff.mpr hx0),h0,WithZero.exp_zero]
  obtain ⟨a,d,h⟩ := basePlace.exists_primeCompl_mul_eq_of_integer x h1.le
  have hd : (d:𝓞 K)∉basePlace.asIdeal := d.2
  have hvd : basePlace.valuation K (algebraMap (𝓞 K) K (d:𝓞 K))=1 :=
    basePlace.valuation_eq_one_iff_notMem.mpr hd
  have ha : a∉basePlace.asIdeal := by
    apply (basePlace.valuation_eq_one_iff_notMem (K:=K)).mp
    rw [←h,map_mul,h1,hvd,one_mul]
  have hc : Nat.card ((𝓞 K) ⧸ basePlace.asIdeal)=2 := by
    rw [←Submodule.cardQuot_apply,←Ideal.absNorm_apply,base_def,Ideal.absNorm_span_singleton,norm_A]
    rfl
  have hm : a-(d:𝓞 K)∈basePlace.asIdeal := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ((Nat.card_eq_two_iff' 0).mp hc).unique
      (mt (Ideal.Quotient.eq_zero_iff_mem).mp ha) (mt (Ideal.Quotient.eq_zero_iff_mem).mp hd)
  have he' := (basePlace.valuation_lt_one_iff_mem (K:=K) _).mpr hm
  change basePlace.valuation K (algebraMap (𝓞 K) K (a-(d:𝓞 K))) < 1 at he'
  rw [map_sub,←h,←sub_one_mul,map_mul,hvd,mul_one] at he'
  rw [←map_one ι,←map_sub]
  by_cases hne : x-1=0
  · left;rw [hne,map_zero]
  right
  change 5≤v (algebraMap K L (x-1))
  rw [v_K_eq]
  have hlog := (log_lt_log ((basePlace.valuation K).ne_zero_iff.mpr hne) one_ne_zero).mpr he'
  rw [log_one] at hlog
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem initial_digit {x:K} (hx:At (ι x) 5) : Ge (ι x-P^5) 10 := by
  have ht : At (ι (x/a)) 0 := by
    rw [map_div₀];exact hx.div atT
  have h := (residue_K ht).mul atT.ge
  rw [map_div₀,show ι a=tL from rfl,sub_mul,div_mul_cancel₀ _ atT.1,one_mul] at h
  simpa using h.add t_mod
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_peel {x y:L} {n:ℤ} (h:At (x*y) n) (hy:At y 0) : At x n := by
  have hh := h.div hy
  rwa [mul_div_cancel_right₀ _ hy.1,sub_zero] at hh
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
private theorem v5_unit {x:L} (h:At (x^5) 0) : At x 0 := by
  refine ⟨fun e => h.1 (by rw [e];norm_num),?_⟩
  have hh:=h.2
  rw [v_pow] at hh
  omega
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem sum5 {x y:K} (hx:At (ι x) 0) (hy:At (ι y) 0) :
    At ((ι x)^4+(ι x)^3*ι y+(ι x)^2*(ι y)^2+ι x*(ι y)^3+(ι y)^4) 0 := by
  have hu (d:K) (hd:At (ι d) 0) : Ge (ι d-1) 5 := residue_K hd
  have h0 := hu (x^4) (by rw [map_pow];exact hx.pow 4)
  have h1 := hu (x^3*y) (by rw [map_mul,map_pow];exact (hx.pow 3).mul hy)
  have h2 := hu (x^2*y^2) (by rw [map_mul,map_pow,map_pow];exact hx.square.mul hy.square)
  have h3 := hu (x*y^3) (by rw [map_mul,map_pow];exact hx.mul (hy.pow 3))
  have h4 := hu (y^4) (by rw [map_pow];exact hy.pow 4)
  have h := (((h0.add h1).add h2).add h3).add h4
  simp only [map_mul,map_pow] at h
  have h5 : At (5:L) 0 := by rw [show (5:L)=1+4 by norm_num];exact at1.add at4.ge (by decide)
  convert h5.add h (by decide) using 1
  ring
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_val_x {x:K} {s E:L} (hs:Ge s 5) (hE:At E 0)
    (h:(ι x)^5*(1-s)^2=E^3*(1+s+s^2)) : At (ι x) 0 := by
  have hu : At (1-s) 0 := at1.sub hs (by decide)
  have hv : At (1+s+s^2) 0 := (at1.add hs (by decide)).add (hs.raise 2) (by decide)
  apply v5_unit
  apply start_peel _ hu.square
  rw [h]
  exact (hE.pow 3).mul hv
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 9500 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 150000 in
theorem start_diff_at {x z:K} {s t E:L} (hs:Ge s 5) (ht:Ge t 5) (hE:At E 0)
    (hx:(ι x)^5*(1-s)^2=E^3*(1+s+s^2))
    (hz:(ι z)^5*(1-t)^2=E^3*(1+t+t^2))
    {n:ℤ} (hd:At (s-t) n) : At (ι x-ι z) n := by
  have he : ((ι x)^5-(ι z)^5)*(1-s)^2*(1-t)^2=3*E^3*(s-t)*(1-s*t) := by
    linear_combination (1-t)^2*hx-(1-s)^2*hz
  have hg : At ((ι x)^5-(ι z)^5) n := by
    apply start_peel _ (at1.sub hs (by decide)).square
    apply start_peel _ (at1.sub ht (by decide)).square
    rw [he]
    simpa using (((at3.mul (hE.pow 3)).mul hd).mul (at1.sub (hs.mul ht) (by decide)))
  apply start_peel _ (sum5 (start_val_x hs hE hx) (start_val_x ht hE hz))
  convert hg using 1
  ring
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoNear
namespace FctCube10.PureCubic.Five.MinusTwo.Halve

noncomputable section
def Trivial18 : Prop := ∀ (j:ImageElt (-2)) (u:Lˣ),
  SignedImage.project (f (-2)) j=(u:Units.ModPow L 2) →
  Ge ((u:L)-1) 18 → (u:Units.ModPow L 2)=1
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoCritical21
namespace FctCube10.PureCubic.Five.MinusTwo.Halve

noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
def ref21 : L := 1+P^3+P^8+P^9
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
theorem odd21 {X:L} (h:Ge (X-(1+P^10)) 20) :
    At (-3*(1-P^6*X)-ref21^2) 21 ∧ At ref21 0 := by
  have hX : At X 0 := by
    simpa using (at1.add (atP.pow 10).ge (by decide)).add h (by decide)
  have hb : Ge (-3*(1-P^6*X)-(1-P^6-P^16)) 22 := by
    rw [show -3*(1-P^6*X)-(1-P^6-P^16)=
       -(4*(1-P^6*X))-P^6*(X-(1+P^10)) by ring]
    exact ((at4.mul (at1.sub ((atP.pow 6).mul hX).ge (by decide))).neg.ge.weak
      (by decide)).sub (((atP.pow 6).ge.mul h).weak (by decide))
  have h18 : Ge (2*P^3+P^18) 22 := by
    rw [show 2*P^3+P^18=(2-P^15)*P^3+2*P^18 by ring]
    exact ((two_mod.mul (atP.pow 3).ge).weak (by decide)).add
      ((at2.ge.mul (atP.pow 18).ge).weak (by decide))
  have hr : Ge (ref21^2-(1+P^6+P^16)) 22 := by
    rw [show ref21^2-(1+P^6+P^16)=
       2*P^3+P^18+2*P^8*(1+P+P^3+P^4+P^9) by unfold ref21; ring]
    have hu : At (1+P+P^3+P^4+P^9) 0 :=
      (((at1.add atP.ge (by decide)).add (atP.pow 3).ge (by decide)).add
      (atP.pow 4).ge (by decide)).add (atP.pow 9).ge (by decide)
    exact h18.add (((at2.mul (atP.pow 8)).mul hu).ge.weak (by decide))
  have h22 : Ge (-3*(1-P^6*X)-ref21^2+2*P^6) 22 := by
    rw [show -3*(1-P^6*X)-ref21^2+2*P^6=
      (-3*(1-P^6*X)-(1-P^6-P^16))-(ref21^2-(1+P^6+P^16))-2*P^16 by ring]
    exact (hb.sub hr).sub ((at2.mul (atP.pow 16)).ge.weak (by decide))
  constructor
  · simpa using (at2.mul (atP.pow 6)).neg.add h22 (by decide)
  · exact ((at1.add (atP.pow 3).ge (by decide)).add (atP.pow 8).ge (by decide)).add
      (atP.pow 9).ge (by decide)
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1500000 in
theorem even_reject (H:Trivial18) {X:L} (h:Ge (X-(1+P^10)) 20)
    (j:ImageElt (-2)) (u:Lˣ) (hu:(u:L)= -3*(1-P^6*X))
    (hm:SignedImage.project (f (-2)) j=(u:Units.ModPow L 2)) : False := by
  obtain ⟨hd,hr⟩ := odd21 h
  rw [←hu] at hd
  let r : Lˣ := Units.mk0 ref21 hr.1
  have he : SignedImage.project (f (-2)) j=((u/r^2:Lˣ):Units.ModPow L 2) := by
    rw [hm,QuotientGroup.mk_div,QuotientGroup.mk_pow,Units.ModPow.pow_eq_one,div_one]
  have hn : Ge (((u/r^2:Lˣ):L)-1) 18 := by
    rw [Units.val_div_eq_div_val,Units.val_pow_eq_pow_val,
      show (r:L)=ref21 from rfl, div_sub_one hr.square.1]
    exact (hd.div hr.square).ge.weak (by decide)
  have hμ := H j _ he hn
  rw [QuotientGroup.mk_div,QuotientGroup.mk_pow,Units.ModPow.pow_eq_one,div_one] at hμ
  obtain ⟨x,hx⟩ := Units.ModPow.mk_eq_one_iff_exists_val_eq_pow.mp hμ
  exact no_nearby hr hd (by decide) (by decide) ⟨x, by rw [hx,sq]⟩
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoEven
open Polynomial
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_cast (z:ℤ) : Ge (z:L) 0 := by
  by_cases hz:z=0
  · exact Or.inl (by rw [hz,Int.cast_zero])
  exact Or.inr (by rw [v_int hz];positivity)
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_eps : eps (-2)*((1-a)^2)=1 := by
  rw [←eps_one,sq,←eps_add,←eps_add,show (-2:ℤ)+(1+1)=0 by decide,eps_zero]
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
private theorem atE : At (ι (eps (-2))) 0 := by
  rw [eq_inv_of_mul_eq_one_left even_eps,map_inv₀,map_pow,map_sub,map_one]
  exact (at1.sub atT.ge (by decide)).square.inv
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eps_congruence : Ge ((ι (eps (-2)))^3-(1+tL^2)^5) 20 := by
  have e : (ι (eps (-2)))^3-(1+tL^2)^5=(260*tL^2+328*tL+415)*tL^4 := by
    rw [eps_minus_two,map_add,map_add,map_mul,map_mul,map_pow,map_ofNat,map_ofNat,map_ofNat,
      show ι a=tL from rfl]
    linear_combination (-tL^7-5*tL^5-2*tL^4-243*tL^3-230*tL^2-150*tL-62)*t_cube
  rw [e]
  have h260 : Ge (260:L) 0 := by simpa using even_cast 260
  have h328 : Ge (328:L) 0 := by simpa using even_cast 328
  have h415 : Ge (415:L) 0 := by simpa using even_cast 415
  have hT : Ge tL 0 := atT.ge.weak (by decide)
  exact (((h260.mul (hT.raise 2)).add (h328.mul hT)).add h415).mul (atT.pow 4).ge
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_x {x:K} {s:L} (hs:Ge s 20)
    (he:(ι x)^5*(1-s)^2=(ι (eps (-2)))^3*(1+s+s^2)) :
    At (ι x) 0 ∧ Ge (ι x-(1+P^10)) 20 := by
  have hx := start_val_x (hs.weak (by decide)) atE he
  have he' : (ι x)^5-(ι (eps (-2)))^3 =
      (ι (eps (-2)))^3*s*(1+s)+(ι x)^5*s*(2-s) := by linear_combination he
  have hg : Ge ((ι x)^5-(ι (eps (-2)))^3) 20 := by
    rw [he']
    have h0 : Ge s 0 := hs.weak (by decide)
    exact (((atE.pow 3).ge.mul hs).mul (at1.ge.add h0)).add
      (((hx.pow 5).ge.mul hs).mul ((at2.ge.weak (by decide)).sub h0))
  have hd : Ge ((ι x)^5-(1+tL^2)^5) 20 := by
    simpa only [sub_add_sub_cancel] using hg.add eps_congruence
  have hy : At (ι (1+a^2)) 0 := by
    rw [map_add,map_one,map_pow]
    exact at1.add atT.square.ge (by decide)
  have hh := sum5 hx hy
  rw [map_add,map_one,map_pow,show ι a=tL from rfl] at hh
  have hf : Ge (ι x-(1+tL^2)) 20 := by
    have hs' := hd.div hh
    rw [sub_zero] at hs'
    convert hs' using 1
    rw [eq_div_iff hh.1]
    ring
  have hu : Ge ((1+tL^2)-(1+P^10)) 20 := by
    rw [show 1+tL^2-(1+P^10)=tL^3*(2-tL) by
      rw [show (10:ℕ)=5*2 by decide,pow_mul,P5]; ring]
    exact (atT.pow 3).ge.mul ((at2.ge.weak (by decide)).sub atT.ge)
  exact ⟨hx, by simpa only [sub_add_sub_cancel] using hf.add hu⟩
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affine_value (x:K) :
    ι (c (-2)*x)-θ = (-3*(1-P^6*ι x))*(tL^2*P^2)^2 := by
  have hθ : θ=3*tL^4*P^4 := by
    apply mul_left_cancel₀ atP.1
    rw [show P*θ=3*tL^5*(1-tL) from pi_root]
    linear_combination -3*tL^4*P5
  have hc : ι (c (-2))=3*tL^4*P^10 := by
    rw [c,eq_inv_of_mul_eq_one_left even_eps,div_inv_eq_mul,map_mul,map_ofNat,
      map_pow,map_sub,map_one,show ι a=tL from rfl,
      show (10:ℕ)=5*2 by decide,pow_mul,P5]
    calc
      _ = 3*(2:L)^2*(1-tL)^2 := by ring
      _ = _ := by rw [←t_cube];ring
  rw [map_mul,hθ,hc];ring
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem affine_mu {x y:K} (ht:IsTwist (-2) x y) (hx:At (ι x) 0) :
    ∃ (j:ImageElt (-2)) (u:Lˣ), (u:L)= -3*(1-P^6*ι x) ∧
      SignedImage.project (f (-2)) j=(u:Units.ModPow L 2) := by
  have hb := at3.neg.mul (at1.sub ((atP.pow 6).mul hx).ge (by decide))
  let u : Lˣ := Units.mk0 _ hb.1
  have hv : X - C (c (-2)*x) ∣ (C ((c (-2))^2*y))^2 - f (-2) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_C, on_model ht, sub_self]
  have hval : (-1:L)^(X-C (c (-2)*x)).natDegree *
      AdjoinRoot.mk (f (-2)) (X-C (c (-2)*x)) = (u:L)*(tL^2*P^2)^2 := by
    rw [natDegree_X_sub_C, pow_one, ← AdjoinRoot.aeval_eq, map_sub, aeval_X, aeval_C,
      neg_one_mul, neg_sub]
    exact affine_value x
  obtain ⟨j,hj⟩ := SignedImage.lift_scaled (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; decide)
    hv (atT.square.mul atP.square).1 hval
  exact ⟨j,u,rfl,hj⟩
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 80000 in
theorem even_project (H:Trivial18) {x y t:K} (ht:IsTwist (-2) x y) (he:Ge (ι t) 15)
    (hp:x^5*(1-a*t)^2=(eps (-2))^3*(1+a*t+(a*t)^2)) : False := by
  have h := congrArg ι hp
  simp only [map_mul,map_pow,map_add,map_sub,map_one] at h
  obtain ⟨hx,hs⟩ := even_x (atT.ge.mul he) h
  obtain ⟨j,u,hu,hm⟩ := affine_mu ht hx
  exact even_reject H hs j u hu hm
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoCritical29
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
def ref (α s:L) := 1+s*lam α+P^13+P^14
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem odd_29 {α δ s:L} (ha:Ge α 0) (hs:Ge (s-P^5) 10) (hδ:Ge (δ-s^2) 40) :
    At (1-δ*(lam α)^2-(ref α s)^2) 29 ∧ At (ref α s) 0 := by
  have hs5 : At s 5 := by simpa using (atP.pow 5).add hs (by decide)
  have hl := atLam ha
  have hx : At (s*lam α) 11 := hs5.mul hl
  have hx' : Ge (s*lam α-P^11) 16 := by
    rw [show s*lam α-P^11=(s-P^5)*lam α+P^5*(lam α-P^6) by ring]
    exact (hs.mul hl.ge).add ((atP.pow 5).ge.mul (lam_cong ha))
  have h26 : Ge (2*(s*lam α)+P^26) 30 := by
    rw [show 2*(s*lam α)+P^26=2*(s*lam α-P^11)+(2-P^15)*P^11+2*P^26 by ring]
    exact (((at2.ge.mul hx').weak (by decide)).add
      ((two_mod.mul (atP.pow 11).ge).weak (by decide))).add
      ((at2.ge.mul (atP.pow 26).ge).weak (by decide))
  have h28 : Ge (2*P^13+P^28) 30 := by
    rw [show 2*P^13+P^28=(2-P^15)*P^13+2*P^28 by ring]
    exact ((two_mod.mul (atP.pow 13).ge).weak (by decide)).add
      ((at2.ge.mul (atP.pow 28).ge).weak (by decide))
  have h29 : Ge (2*P^14-P^29) 30 := by
    rw [show 2*P^14-P^29=(2-P^15)*P^14 by ring]
    exact (two_mod.mul (atP.pow 14).ge).weak (by decide)
  have h30 : Ge (1-δ*(lam α)^2-(ref α s)^2+P^29) 30 := by
    rw [show 1-δ*(lam α)^2-(ref α s)^2+P^29=
      -((δ-s^2)*(lam α)^2)-2*(s*lam α)^2-2*(s*lam α)*(P^13+P^14)-2*P^27-
      (2*(s*lam α)+P^26)-(2*P^13+P^28)-(2*P^14-P^29) by unfold ref;ring]
    apply Ge.sub _ h29
    apply Ge.sub _ h28
    apply Ge.sub _ h26
    apply Ge.sub _ ((at2.ge.mul (atP.pow 27).ge).weak (by decide))
    apply Ge.sub _ (((at2.ge.mul hx.ge).mul ((atP.pow 13).ge.add ((atP.pow 14).ge.weak (by decide)))).weak (by decide))
    exact ((hδ.mul hl.square.ge).neg.weak (by decide)).sub ((at2.ge.mul hx.square.ge).weak (by decide))
  constructor
  · simpa using (atP.pow 29).neg.add h30 (by decide)
  · exact ((at1.add hx.ge (by decide)).add (atP.pow 13).ge (by decide)).add (atP.pow 14).ge (by decide)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem critical_reject {α δ s:L} (ha:Ge α 0) (hs:Ge (s-P^5) 10) (hδ:Ge (δ-s^2) 40) :
    ¬ IsSquare (1-δ*lam α^2) := by
  obtain ⟨h,h'⟩ := odd_29 ha hs hδ
  exact no_nearby h' h (by decide) (by decide)
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem near22 {α δ:L} (ha:Ge α 0) (hδ:Ge δ 10) :
    Ge (1-δ*lam α^2-1) 22 := by
  rw [sub_right_comm,sub_self,zero_sub]
  exact (hδ.mul (atLam ha).square.ge).neg
set_option maxHeartbeats 2200000 in
set_option maxRecDepth 7000 in
theorem near52 {α δ:L} (ha:Ge α 0) (hδ:Ge δ 40) :
    Ge (1-δ*lam α^2-1) 52 := by
  rw [sub_right_comm,sub_self,zero_sub]
  exact (hδ.mul (atLam ha).square.ge).neg
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end
section
-- C10MinusTwoSmallRoot
namespace FctCube10.PureCubic.Five.MinusTwo.Halve
noncomputable section
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
theorem small_root {q l z:L} (hq:q≠0) (hv:10≤v q) (hl:v l=6) (hl0:l≠0)
    (hz:z^2=1-4*q*l^2) :
    ∃ S:L, v S=12 ∧ S=l^2+q*S^2 ∧ (1-2*q*S)^2=1-4*q*l^2 ∧
      Ge (S^2-l^4) 61 := by
  have hp : (1-z)*(1+z)=4*q*l^2 := by linear_combination -hz
  have h4 : v 4=30 := by rw [show (4:L)=2^2 by norm_num,v_pow,v_two];norm_num
  have hp0 : (1-z)*(1+z)≠0 := by rw [hp];exact mul_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hl0)
  have ha := left_ne_zero_of_mul hp0
  have hb := right_ne_zero_of_mul hp0
  have hsum : v (1-z)+v (1+z)=42+v q := by
    rw [←v_mul ha hb,hp,v_mul (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hl0),
      v_mul (by norm_num) hq,h4,v_pow,hl];ring
  have h2 : v ((1-z)+(1+z))=15 := by rw [show (1-z)+(1+z)=2 by ring,v_two]
  have hge := v_add_ge ha hb (by rw [show (1-z)+(1+z)=2 by ring];norm_num)
  have hi : v (1-z)=15 ∨ v (1+z)=15 := by
    rcases lt_trichotomy (v (1-z)) (v (1+z)) with h|h|h
    · exact Or.inl ((v_add_eq ha hb h).symm.trans h2)
    · omega
    · exact Or.inr ((v_add_eq hb ha h).symm.trans (by rw [add_comm];exact h2))
  obtain ⟨a,han,hav,hae⟩ : ∃ a:L, a≠0 ∧ v a=27+v q ∧ a*(2-a)=4*q*l^2 := by
    rcases hi with h|h
    · exact ⟨1+z,hb,by omega,by rw [←hp];ring⟩
    · exact ⟨1-z,ha,by omega,by rw [←hp];ring⟩
  let S := a/(2*q)
  have hs : v S=12 := by
    rw [show S=a/(2*q) from rfl,v_div han (mul_ne_zero (by norm_num) hq),hav,
      v_mul (by norm_num) hq,v_two];omega
  have he : S=l^2+q*S^2 := by
    unfold S
    field_simp
    linear_combination hae
  have hh : (1-2*q*S)^2=1-4*q*l^2 := by linear_combination -4*q*he
  have h0 : S≠0 := by intro h;rw [h,v_zero] at hs;contradiction
  have hS : At S 12 := ⟨h0,hs⟩
  have h₁ : Ge (q*S^2) 34 := (show Ge q 10 from Or.inr hv).mul hS.square.ge
  have h₂ : Ge (2*l^2) 27 := at2.ge.mul (show At l 6 from ⟨hl0,hl⟩).square.ge
  have eq : S^2-l^4=(q*S^2)*(2*l^2+q*S^2) := by linear_combination (S+l^2+q*S^2)*he
  refine ⟨S,hs,he,hh,?_⟩
  rw [eq]
  exact h₁.mul (h₂.add (h₁.weak (by decide)))
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 8000 in
theorem small_root_rat {α q:K} (ha:Ge (ι α) 0) (hq: q≠0) (hq':Ge (ι q) 10)
    (hz:IsSquare ((θ/4-ι α)^2-4*ι q)) :
    ∃ S:L, S=(lam (ι α))^2+ι q*S^2 ∧
      (1-2*ι q*S)^2=1-4*ι q*(lam (ι α))^2 ∧ Ge (S^2-(lam (ι α))^4) 50 := by
  obtain ⟨z,hz⟩ := hz
  let T := θ/4-ι α
  have hT : T≠0 := (atTh.sub ha (by decide)).1
  have hq0 : ι q≠0 := (map_ne_zero_iff _ ι.injective).mpr hq
  have hz' : (z*lam (ι α))^2=1-4*ι q*(lam (ι α))^2 := by
    change (z*T⁻¹)^2=1-4*ι q*(T⁻¹)^2
    change T^2-4*ι q=z*z at hz
    field_simp
    linear_combination -hz
  obtain ⟨S,_,hs,hz'',hr⟩ := small_root hq0 (hq'.resolve_left hq0) (atLam ha).2
    (atLam ha).1 hz'
  exact ⟨S,hs,hz'',hr.weak (by decide)⟩
end
end FctCube10.PureCubic.Five.MinusTwo.Halve
end

