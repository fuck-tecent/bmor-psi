import Conjectures.Goldbach.Anon16Fermat5p11.Part086

section
noncomputable section
namespace F511Quintic
open F511Field NumberField IsDedekindDomain
open scoped NumberField
local instance hirForBadPrimes : Fact (Irreducible F511Half.f) := F511Quintic.hir

private theorem span_norm (p : ℕ) : Ideal.absNorm (Ideal.span {(p : O)}) = p ^ 5 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,degree,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal O} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power {P : Ideal O} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:O) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩

private theorem lower5 {L : Type*} [Field L] (t : L)
    (h : g t = 0) (h5 : (5:L) = 0) (hf : t^25 = t) : False := by
  unfold g at h
  apply one_ne_zero (α:=L)
  linear_combination
    (t^24 - 2*t^23 + 2*t^21 - 2*t^19 + t^17 + t^16 - t^15 + t^13 + 2*t^12 - t^11 -
      2*t^10 + t^9 + t^8 - 2*t^7 + t^6 - 2*t^5 + t^4 - t^3 - 2*t^2 + t + 1)*h +
    (-t^4 + t^3 + t^2 - 2*t - 1)*hf +
    (t^27 - t^26 - 2*t^25 + 3*t^24 + 2*t^23 - 3*t^22 - 2*t^21 + 2*t^20 + 2*t^19 -
      t^18 - 2*t^17 + t^16 + 3*t^15 - 4*t^13 + 3*t^11 - t^10 - t^9 + t^6 - 3*t^5 +
      3*t^3 - t)*h5

private theorem norm5_lower {P : Ideal O} (hP : P.IsMaximal) (h : (5:O) ∈ P) :
    125 ≤ Ideal.absNorm P := by
  obtain ⟨k,hk,_,he⟩ := norm_power hP (p:=5) (by decide) (by simpa using h)
  by_contra! hx
  have hk' : k < 3 := by
    by_contra! hn
    exact hx.not_ge (he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 5) hn)
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := by rw [he]; positivity
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite (O ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card (O ⧸ P) = 5^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  apply lower5 (r theta)
  · simpa only [g,map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r theta_eq
  · simpa only [map_ofNat] using (show r (5:O) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · have hf := FiniteField.pow_card (r theta)
    rw [hcard] at hf
    rcases show k = 1 ∨ k = 2 by omega with hh|hh
    · rw [hh,pow_one] at hf
      rw [show 25 = (5:ℕ)*5 by decide,pow_mul,hf,hf]
    · rw [hh] at hf
      exact hf

private theorem mem_above {p : ℕ} {P : Ideal O}
    (hP : Ideal.under ℤ P = Ideal.span {(p:ℤ)}) : (p:O) ∈ P := by
  have ha : (p:ℤ) ∈ Ideal.under ℤ P := by rw [hP];exact Ideal.subset_span (Set.mem_singleton _)
  simpa using (Ideal.mem_under ℤ P).mp ha

theorem prime5 {P : Ideal O} (hP : P.IsMaximal) (h : (5:O) ∈ P) :
    P = Ideal.span {(5:O)} ∧ Ideal.absNorm P = 5^5 := by
  have hl := norm5_lower hP h
  have hs : Ideal.absNorm (Ideal.span {(5:O)}) = 5^5 := by simpa using span_norm 5
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)
  rw [hA,map_mul] at hs
  have hd := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (show Ideal.absNorm A ∣ 5^5 by rw [← hs];exact dvd_mul_left _ _)
  obtain ⟨k,_,hk⟩ := hd
  have h0 : k = 0 := by
    by_contra hn
    have hm : 5 ∣ Ideal.absNorm A := hk.symm ▸ dvd_pow_self _ hn
    obtain ⟨Q,hQ,hQ',hq⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' (by decide : Nat.Prime 5) A hm
    have hq5 := norm5_lower hQ (by simpa using mem_above hQ')
    have hu := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hq)
    have hv := Nat.le_of_dvd (show 0 < Ideal.absNorm A by rw [hk];positivity) hu
    have hw := Nat.mul_le_mul hl (hq5.trans hv)
    omega
  have ht : A = ⊤ := Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using hk)
  rw [ht,Ideal.mul_top] at hA
  rw [ht,Ideal.absNorm_top,mul_one] at hs
  exact ⟨hA.symm,hs⟩

theorem prime11 {P : Ideal O} (hP : P.IsMaximal) (h : (11:O) ∈ P) :
    P = Ideal.span {2-theta} ∧ Ideal.absNorm P = 11^1 := by
  have he : (2-theta)^5 = 11*(theta^4-4*theta^3+7*theta^2-7*theta+3) := by
    have ht := theta_eq
    unfold g at ht
    linear_combination -ht
  have hp : 2-theta ∈ P := hP.isPrime.mem_of_pow_mem 5 (by
    rw [he]; exact Ideal.mul_mem_right _ _ h)
  have hi := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hu := Ideal.absNorm_dvd_absNorm_of_le hi
  have hz : 2-theta ≠ 0 := by
    intro e
    have ht := theta_eq
    rw [← sub_eq_zero.mp e] at ht
    norm_num [g] at ht
  have hn : 0 < Ideal.absNorm (Ideal.span {2-theta}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hz)
  have hle := Nat.le_of_dvd hn hu
  have hb : Ideal.absNorm (Ideal.span {2-theta}) ≤ 11 := by
    rw [Ideal.absNorm_span_singleton]; exact norm_theta
  obtain ⟨k,hk,_,hpk⟩ := norm_power hP (p:=11) (by decide) (by simpa using h)
  have hl := Nat.pow_le_pow_right (by decide : 0 < 11) hk
  exact ⟨eq_of_absNorm hi (by omega) (by omega),by omega⟩

end F511Quintic

end
end

section
noncomputable section
namespace F511Quintic
open F511Field NumberField IsDedekindDomain
open scoped NumberField nonZeroDivisors
local instance hirForBadVal : Fact (Irreducible F511Half.f) := F511Quintic.hir

theorem multiplicity_norm {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (I : Ideal O) (hi : I ≠ 0) :
    multiplicity p (Ideal.absNorm I) = multiplicity v.asIdeal I * n := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,hc,hC⟩ := (FiniteMultiplicity.of_prime_left v.prime hi).exists_eq_pow_mul_and_not_dvd
  have hne : C ≠ 0 := right_ne_zero_of_mul (hc ▸ hi)
  have hnorm : Ideal.absNorm C ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hne
  have hnd : ¬p ∣ Ideal.absNorm C := by
    intro hd
    obtain ⟨P,hP,hQ,hD⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp C hd
    have h0 : (p:ℤ) ∈ Ideal.under ℤ P := by rw [hQ];exact Ideal.subset_span (Set.mem_singleton _)
    have he := hu P hP (by simpa using (Ideal.mem_under ℤ P).mp h0)
    exact hC (he ▸ hD)
  conv_lhs => rw [hc,map_mul,map_pow,hn]
  have hp0 := hp.ne_zero
  rw [Nat.multiplicity_mul (by positivity) hnorm, multiplicity_eq_zero_of_not_dvd hnd,add_zero,
    Nat.multiplicity_pow,multiplicity_pow_self hp0 (Nat.prime_iff.mp hp).not_isUnit]

private theorem bad_integer {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n)
    (a : O) (ha : a ≠ 0) (h : IsSquare (Algebra.norm ℚ (a:K))) :
    ∃ z : K, v.valuation K (a:K) = v.valuation K z ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := multiplicity_norm hp v hu hn (Ideal.span {a}) (Submodule.span_singleton_eq_bot.mp.mt ha)
  rw [Ideal.absNorm_span_singleton] at he
  have hi : IsSquare (Algebra.norm ℤ a) :=
    Rat.isSquare_intCast_iff.mp (by rw [Algebra.coe_norm_int];exact h)
  obtain ⟨c,hc⟩ := hi
  rw [hc,← sq,Int.natAbs_pow,Nat.multiplicity_pow] at he
  have hm : Even (multiplicity v.asIdeal (Ideal.span {a})) := by
    have hj : Even (multiplicity v.asIdeal (Ideal.span {a}) * n) := by
      rw [← he];exact even_two_mul _
    exact (Nat.even_mul.mp hj).resolve_right (by rw [Nat.even_iff]; obtain ⟨k,hk⟩ := ho; omega)
  obtain ⟨m,hm⟩ := hm
  obtain ⟨z,hz⟩ := v.valuation_surjective K (WithZero.exp (-(m:ℤ)))
  refine ⟨z,?_⟩
  change v.valuation K (algebraMap O K a) = _
  rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha,hm,hz,
    pow_two,← WithZero.exp_add,Nat.cast_add,neg_add]

theorem unique_odd_even {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n) {x : K}
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective O x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : (b:K) ≠ 0 := fun he => hb0 (Subtype.ext he)
  have ha : a ≠ 0 := by intro hg; rw [hg,map_zero,zero_div] at he; exact hx he.symm
  change (a:K) / (b:K) = x at he
  have he' : ((a*b : O):K) = x*(b:K)^2 := by rw [← he]; push_cast; field_simp
  have hs : IsSquare (Algebra.norm ℚ ((a*b : O):K)) := by
    rw [he',map_mul,map_pow]
    exact h.mul (IsSquare.sq _)
  obtain ⟨z,hz⟩ := bad_integer hp v hu hn ho (a*b) (mul_ne_zero ha hb0) hs
  refine ⟨z/(b:K),?_⟩
  rw [he',map_mul,map_pow] at hz
  rw [Valuation.map_div,div_pow,← hz,mul_div_cancel_right₀ _ (pow_ne_zero _ ((v.valuation K).ne_zero_iff.mpr hb1))]

theorem bad_even {x : K} (h : IsSquare (Algebra.norm ℚ x)) (v : HeightOneSpectrum O)
    (hp : (5:O)∈v.asIdeal ∨ (11:O)∈v.asIdeal) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  have hv := v.isPrime.isMaximal v.ne_bot
  rcases hp with hp|hp
  · obtain ⟨he,hn⟩ := prime5 hv hp
    apply unique_odd_even (p:=5) (n:=5) (by decide) v _ hn (by decide) h
    intro P hP hp
    exact (prime5 hP (by simpa using hp)).1.trans he.symm
  · obtain ⟨he,hn⟩ := prime11 hv hp
    apply unique_odd_even (p:=11) (n:=1) (by decide) v _ hn (by decide) h
    intro P hP hp
    exact (prime11 hP (by simpa using hp)).1.trans he.symm

end F511Quintic

end
end
