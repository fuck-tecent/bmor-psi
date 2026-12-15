import Conjectures.Goldbach.Anon16Fermat5p37.Part8Support
import Conjectures.Goldbach.Anon16Fermat5p37.Part10Norm

noncomputable section
namespace F537Curve.Five
open NumberField IsDedekindDomain Polynomial
open scoped NumberField WithZero
local instance : Fact (Irreducible f) := ⟨irr⟩

def p : 𝓞 T := 1 + betaInt^2
def q : 𝓞 T := ∑ i ∈ Finset.range 37, (-(betaInt^2))^i

theorem bp2 : (β^2)^37 = 4 := by rw [← pow_mul, mul_comm, pow_mul, beta_pow]; norm_num

theorem p_cast : (p:T) = 1+β^2 := by
  rw [p, RingOfIntegers.coe_eq_algebraMap, map_add, map_one, map_pow]
  rfl

theorem pgen : Algebra.adjoin ℚ ({(p:T)} : Set T) = ⊤ := by
  apply PowerBasis.adjoin_eq_top_of_gen_mem_adjoin (B := AdjoinRoot.powerBasis monic.ne_zero)
  rw [AdjoinRoot.powerBasis_gen]
  have h : θ = algebraMap ℚ T (-5/4) * ((p:T)-1)^36 := by
    rw [map_div₀, map_neg, map_ofNat, map_ofNat, p_cast, add_sub_cancel_left,
      div_mul_eq_mul_div, eq_div_iff (by norm_num)]
    linear_combination (β^2)^36 * beta_theta - θ * bp2
  change θ ∈ _
  rw [h]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
    (Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
      (Subalgebra.one_mem _)) _)

theorem norm_p : Algebra.norm ℚ (p:T) = 5 := by
  let pb := PowerBasis.ofAdjoinEqTop' (IsIntegral.of_finite ℚ (p:T)) pgen
  have hg : pb.gen = (p:T) := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hd : pb.dim = 37 := pb.finrank.symm.trans dim
  have hp : (C (4:ℚ)).natDegree < ((X - C (1:ℚ))^37).natDegree := by
    rw [natDegree_C, natDegree_pow, natDegree_X_sub_C]; decide
  have hm : minpoly ℚ pb.gen = (X-C 1)^37-C 4 := by
    symm
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic pb.isIntegral_gen)
      (((monic_X_sub_C (1:ℚ)).pow 37).sub_of_left (by
        rw [degree_C (by norm_num : (4:ℚ) ≠ 0), degree_pow, degree_X_sub_C]
        norm_num))
    · apply minpoly.dvd
      rw [map_sub, map_pow, map_sub, aeval_X, aeval_C, aeval_C, hg, p_cast, map_one, add_sub_cancel_left,
        bp2, map_ofNat, sub_self]
    rw [natDegree_sub_eq_left_of_natDegree_lt hp, natDegree_pow, natDegree_X_sub_C,
      pb.natDegree_minpoly, hd, mul_one]
  rw [← hg, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hm, hd, coeff_zero_eq_eval_zero]
  norm_num

theorem p_abs : (Ideal.span {p}).absNorm = 5 := by
  have hn : Algebra.norm ℤ p = 5 := by
    apply Int.cast_injective (α := ℚ)
    rw [Algebra.coe_norm_int, norm_p]
    norm_num
  rw [Ideal.absNorm_span_singleton, hn]
  rfl

theorem p_prime : Prime p := by
  apply Ideal.prime_of_irreducible_absNorm_span
  rw [p_abs]
  exact (Nat.prime_iff.mp (by decide : Nat.Prime 5)).irreducible

theorem bp2int : (-(betaInt^2))^37 = -4 := by
  rw [Odd.neg_pow (by decide : Odd 37), ← pow_mul, mul_comm, pow_mul, betaInt_pow]
  norm_num

theorem pq : p*q = 5 := by
  rw [p,q,show 1 + betaInt^2 = - (-(betaInt^2) - 1) by ring, neg_mul,
    mul_geom_sum, bp2int]
  norm_num

theorem q_abs : (Ideal.span {q}).absNorm = 5^36 := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5)
  rw [← p_abs, ← map_mul, Ideal.span_singleton_mul_span_singleton, pq, p_abs]
  simpa only [Nat.cast_ofNat, RingOfIntegers.rank, dim, pow_succ', Nat.reduceAdd] using
    Ideal.absNorm_span_natCast (S := 𝓞 T) 5

theorem order37 {R : Type*} [Field R] (b : R) (h : b^37 = 1)
    (h5 : (5:R) = 0) (hs : ∑ i ∈ Finset.range 37, b^i = 0) :
    37 ∣ Nat.card R - 1 := by
  have hne : b ≠ 1 := by
    intro e
    simp [e] at hs
    apply one_ne_zero (α := R)
    linear_combination 15*h5 - 2*hs
  have h0 : b ≠ 0 := fun e => by simp [e] at h
  let t := Units.mk0 b h0
  let : Fact (Nat.Prime 37) := ⟨by decide⟩
  have ho : orderOf t = 37 := orderOf_eq_prime (Units.ext h) (fun e => hne (congrArg Units.val e))
  simpa only [ho, Nat.card_units] using orderOf_dvd_natCard t

theorem q_prime : Prime q := by
  let I := Ideal.span {q}
  have hq : I.absNorm = 5^36 := q_abs
  have hn : I ≠ ⊤ := fun e => by rw [e, Ideal.absNorm_top] at hq; norm_num at hq
  obtain ⟨M,hM,hIM⟩ := Ideal.exists_le_maximal I hn
  have hqM : q ∈ M := hIM (Ideal.subset_span (Set.mem_singleton q))
  have h5M : (5:𝓞 T) ∈ M := by rw [← pq]; exact M.mul_mem_left _ hqM
  let : M.IsMaximal := hM
  let R := 𝓞 T ⧸ M
  let : Field R := Ideal.Quotient.field M
  let i := Ideal.Quotient.mk M
  have h5 : (5:R) = 0 := by rw [← map_ofNat i 5]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h5M
  have h37 : i (-(betaInt^2)) ^ 37 = 1 := by
    rw [← map_pow, bp2int, map_neg, map_ofNat]
    linear_combination -h5
  have hs := Ideal.Quotient.eq_zero_iff_mem.mpr hqM
  rw [q, map_sum] at hs
  simp only [map_pow] at hs
  have horder := order37 _ h37 h5 hs
  change 37 ∣ Nat.card (𝓞 T ⧸ M) - 1 at horder
  rw [← Ideal.absNorm_eq_natCard] at horder
  obtain ⟨J,hJ⟩ := Ideal.dvd_iff_le.mpr hIM
  rw [hJ, map_mul] at hq
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (show M.absNorm ∣ 5^36 from ⟨J.absNorm,hq.symm⟩)
  have h0 : k ≠ 0 := fun h => hM.ne_top (Ideal.absNorm_eq_one_iff.mp (by rw [he,h,pow_zero]))
  rw [he] at horder hq
  have hk' : k = 36 := by
    interval_cases k <;> first | contradiction | rfl
  rw [hk'] at hq
  have hj : J.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 5^36)
    (by rw [hq, mul_one])
  rw [Ideal.absNorm_eq_one_iff.mp hj, Ideal.mul_top] at hJ
  have hq0 : q ≠ 0 := fun h => by have := pq; rw [h, mul_zero] at this; norm_num at this
  exact (Ideal.span_singleton_prime hq0).mp (show I.IsPrime by rw [hJ]; exact hM.isPrime)

theorem norm_q : Algebra.norm ℚ (q:T) = 5^36 := by
  apply mul_left_cancel₀ (by norm_num : (5:ℚ) ≠ 0)
  rw [← norm_p, ← map_mul, norm_p]
  have he : (p:T)*(q:T) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, pq, map_ofNat]
  rw [he]
  simpa only [Nat.cast_ofNat, dim, pow_succ'] using Algebra.norm_natCast (R := ℚ) (S := T) 5

def atPrime {r : 𝓞 T} (h : Prime r) : HeightOneSpectrum (𝓞 T) :=
  ⟨Ideal.span {r}, (Ideal.span_singleton_prime h.ne_zero).mpr h,
    Ideal.span_singleton_eq_bot.not.mpr h.ne_zero⟩

theorem val_self {r : 𝓞 T} (h : Prime r) :
    (atPrime h).valuation T (r:T) = WithZero.exp (-1 : ℤ) := by
  rw [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ h.ne_zero]
  have hm : multiplicity (atPrime h).asIdeal (Ideal.span {r}) = 1 :=
    multiplicity_self (FiniteMultiplicity.of_prime_left (atPrime h).prime (atPrime h).prime.ne_zero)
  rw [hm, Nat.cast_one]

theorem mem_prime {r : 𝓞 T} (h : Prime r) (v : HeightOneSpectrum (𝓞 T))
    (hv : r ∈ v.asIdeal) : atPrime h = v := by
  apply HeightOneSpectrum.ext
  apply (atPrime h).isMaximal.eq_of_le v.isPrime.ne_top
  change Ideal.span {r} ≤ v.asIdeal
  rw [Ideal.span_singleton_le_iff_mem]
  exact hv

theorem val_other {r : 𝓞 T} (h : Prime r) (v : HeightOneSpectrum (𝓞 T))
    (hv : atPrime h ≠ v) : v.valuation T (r:T) = 1 :=
  v.valuation_eq_one_iff_notMem.mpr (fun he => hv (mem_prime h v he))

theorem distinct : atPrime p_prime ≠ atPrime q_prime := by
  intro h
  have H := congrArg (fun v : HeightOneSpectrum (𝓞 T) => v.asIdeal.absNorm) h
  change (Ideal.span {p}).absNorm = (Ideal.span {q}).absNorm at H
  rw [p_abs,q_abs] at H
  norm_num at H

open WithZero in
theorem select {r : 𝓞 T} (h : Prime r) {x : T} (hx : x ≠ 0) :
    ∃ i : ℕ, i ≤ 1 ∧ IsSquare ((atPrime h).valuation T (x*(r:T)^i)) := by
  let v := (atPrime h).valuation T
  have hn := v.ne_zero_iff.mpr hx
  refine ⟨(log (v x) % 2).toNat, by omega, ?_⟩
  rw [map_mul, map_pow, val_self, ← exp_nsmul, nsmul_eq_mul]
  change IsSquare (v x * exp _)
  let i := (log (v x) % 2).toNat
  have he : v x * exp (i * (-1 : ℤ)) = exp (log (v x) / 2) * exp (log (v x) / 2) := by
    conv_lhs => lhs; rw [← exp_log hn]
    rw [← exp_add, ← exp_add, exp_inj]
    dsimp [i]
    omega
  exact ⟨_,he⟩

theorem pn : (p:T) ≠ 0 := fun h => p_prime.ne_zero (RingOfIntegers.ext h)
theorem qn : (q:T) ≠ 0 := fun h => q_prime.ne_zero (RingOfIntegers.ext h)

theorem adjust {x : T} (hx : x ≠ 0) (he : EvenOutside x) :
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧
    ∀ v : HeightOneSpectrum (𝓞 T), IsSquare (v.valuation T (x*(p:T)^i*(q:T)^j)) := by
  obtain ⟨i,hi,hp⟩ := select p_prime hx
  obtain ⟨j,hj,hq⟩ := select q_prime hx
  refine ⟨i,j,hi,hj,?_⟩
  intro v
  by_cases hv : atPrime p_prime = v
  · subst v
    rw [map_mul, map_pow, val_other q_prime _ distinct.symm, one_pow, mul_one]
    exact hp
  rw [map_mul, map_mul, map_pow, val_other p_prime _ hv, one_pow, mul_one]
  by_cases hw : atPrime q_prime = v
  · subst v
    rwa [← map_mul]
  rw [map_pow, val_other q_prime _ hw, one_pow, mul_one]
  apply he v
  rw [← pq]
  exact fun h => (v.isPrime.mem_or_mem h).elim
    (fun h' => hv (mem_prime p_prime _ h')) (fun h' => hw (mem_prime q_prime _ h'))

theorem cancel_p {x t : T} (hx : x ≠ 0) (hn : IsSquare (Algebra.norm ℚ x))
    (u : (𝓞 T)ˣ) (i j : ℕ) (hi : i ≤ 1) (he : x*(p:T)^i*(q:T)^j = (u:T)*t^2) :
    i = 0 := by
  have hh := congrArg (Algebra.norm ℚ) he
  rw [map_mul,map_mul,map_pow,map_pow,norm_p,norm_q,map_mul,map_pow] at hh
  have hab := congrArg abs hh
  simp only [abs_mul, abs_pow, NumberField.Units.norm, one_mul, abs_of_pos (by norm_num : (0:ℚ)<5)] at hab
  have hsq : IsSquare |Algebra.norm ℚ x| := by
    obtain ⟨r,hr⟩ := hn
    rw [hr, abs_mul]
    exact ⟨_,rfl⟩
  have hs : IsSquare ((5:ℚ)^36) := ⟨5^18,by ring⟩
  have hm := hsq.mul (hs.pow j)
  have hnz := mul_ne_zero (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hx))
    (pow_ne_zero j (pow_ne_zero 36 (by norm_num : (5:ℚ) ≠ 0)))
  by_contra h
  have hi' : i = 1 := by omega
  rw [hi',pow_one,mul_right_comm] at hab
  have h5 : IsSquare (5:ℚ) := by
    have hs' := (IsSquare.sq |Algebra.norm ℚ t|).div hm
    rw [← hab, mul_comm, mul_div_cancel_right₀ _ hnz] at hs'
    exact hs'
  norm_num at h5

def delta : T := 5*(1+β^2)

theorem delta_eq : delta = (q:T)*(p:T)^2 := by
  have h : (p:T)*(q:T) = 5 := by
    simp only [RingOfIntegers.coe_eq_algebraMap, ← map_mul, pq, map_ofNat]
  rw [delta, ← p_cast, ← h]; ring

theorem classify (hc : Odd (classNumber T)) {x : T} (hx : x ≠ 0)
    (he : EvenOutside x) (hn : IsSquare (Algebra.norm ℚ x)) :
    (∀ v : HeightOneSpectrum (𝓞 T), IsSquare (v.valuation T x)) ∨
    (∀ v : HeightOneSpectrum (𝓞 T), IsSquare (v.valuation T (x*delta))) := by
  obtain ⟨i,j,hi,hj,h⟩ := adjust hx he
  obtain ⟨u,t,ht⟩ := UnitDescent.split_unit hc
    (mul_ne_zero (mul_ne_zero hx (pow_ne_zero i pn)) (pow_ne_zero j qn)) h
  have hi' := cancel_p hx hn u i j hi ht
  rw [hi',pow_zero,mul_one] at h
  interval_cases j
  · simp only [pow_zero, mul_one] at h
    exact Or.inl h
  right
  rw [pow_one] at h
  intro v
  rw [delta_eq, ← mul_assoc, map_mul, map_pow]
  exact (h v).mul (IsSquare.sq _)

end F537Curve.Five

