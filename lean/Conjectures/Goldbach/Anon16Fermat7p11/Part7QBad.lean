import Conjectures.Goldbach.Anon16Fermat7p11.Part7Prime

/- Adapted from bangbangcow, Anon16Fermat5p11.Part091 (55c73d3df).
The ramification indices here are 11, 33 and 11 respectively. -/
noncomputable section
namespace F711.D0
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
local instance : Fact (Irreducible d0) := ⟨Descent.d0_irreducible⟩
local instance : Module.Finite K L := (AdjoinRoot.powerBasis Descent.d0_irreducible.ne_zero).finite
local instance : NumberField L := NumberField.of_module_finite K L

private theorem span_norm (p : ℕ) : Ideal.absNorm (Ideal.span {(p : O)}) = p ^ 33 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,NumberField.RingOfIntegers.rank,absolute_degree,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal O} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power {P : Ideal O} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:O) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 33 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩


private theorem cubic_residue {F : Type} [Field F] {p : ℕ} (hp : p = 2 ∨ p = 11)
    (x : F) (h : x^3+x^2-2*x-1 = 0) (hq : (p:F) = 0) (hx : x^(p^2) = x) : False := by
  rw [sq,pow_mul] at hx
  rcases hp with rfl|rfl
  · norm_num at hq
    have he : x^2 + x + 1 = x := by
      linear_combination -(x-1)*h - (x^2-x-1)*hq + hx
    apply one_ne_zero (α := F)
    linear_combination (x^2+x+1)*he - x*h - (2*x^2+x)*hq
  · norm_num at hq
    have hy : x^11 = -x^2-x+1 := by
      linear_combination
        (x^8-x^7+3*x^6-4*x^5+9*x^4-14*x^3+28*x^2-47*x+89)*h +
        (-14*x^2+12*x+8)*hq
    rw [hy] at hx
    have he : x^2-2 = x := by
      linear_combination hx -
        (-x^19-10*x^18-36*x^17-40*x^16+68*x^15+179*x^14-50*x^13-382*x^12-
          34*x^11+485*x^10+11*x^9-484*x^8+45*x^7+263*x^6-162*x^5-125*x^4+
          31*x^3-80*x^2-93*x-91)*h - (-12*x^2-26*x-8)*hq
    apply one_ne_zero (α := F)
    linear_combination (5*x^2+3*x-4)*he - (5*x-7)*h + x*hq

private theorem residue_degree {p k : ℕ} (hp : p = 2 ∨ p = 11)
    (v : HeightOneSpectrum O) (h : (p:O) ∈ v.asIdeal)
    (hk : 1 ≤ k) (he : Ideal.absNorm v.asIdeal = p^k) : 3 ≤ k := by
  by_contra! hx
  let P := v.asIdeal
  have : P.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot
  let _ : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite (O ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card (O ⧸ P) = p^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  apply cubic_residue hp (r T)
  · simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using
      congrArg r cubic_T
  · simpa only [map_natCast] using (show r (p:O) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  · have hf := FiniteField.pow_card (r T)
    rw [hcard] at hf
    rcases show k = 1 ∨ k = 2 by omega with hh|hh
    · rw [hh,pow_one] at hf
      rw [sq,pow_mul,hf,hf]
    · rw [hh] at hf
      exact hf

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem factor_above (v : HeightOneSpectrum O) {p : ℕ} (hp : p = 2 ∨ p = 7 ∨ p = 11)
    (hv : (p:O) ∈ v.asIdeal) :
    v.asIdeal ^ (if p = 7 then 33 else 11) = Ideal.span {(p:O)} ∧
    ∃ k : ℕ, Ideal.absNorm v.asIdeal = p^k ∧ Odd k := by
  have hpr : p.Prime := by rcases hp with rfl|rfl|rfl <;> decide
  have hmax := v.isPrime.isMaximal v.ne_bot
  obtain ⟨k,hk,_,he⟩ := norm_power hmax hpr hv
  let e := if p = 7 then 33 else 11
  have hd : v.asIdeal^e ∣ Ideal.span {(p:O)} := by
    rcases hp with rfl|rfl|rfl
    · simpa [e] using (ramified_two_seven v).1 (by simpa using hv)
    · simpa [e] using (ramified_two_seven v).2 (by simpa using hv)
    · simpa [e] using ramified_eleven v (by simpa using hv)
  have hdu := map_dvd Ideal.absNorm hd
  rw [map_pow,he,← pow_mul,span_norm] at hdu
  have hle := (pow_le_pow_iff_right₀ hpr.one_lt).mp
    (Nat.le_of_dvd (pow_pos hpr.pos 33) hdu)
  have hke : k*e = 33 ∧ Odd k := by
    by_cases h7 : p = 7
    · simp only [e,ite_eq_left h7] at hle ⊢
      rw [show k = 1 by omega]
      decide
    have h3 := residue_degree (show p = 2 ∨ p = 11 by omega) v hv hk he
    simp only [e,ite_eq_right h7] at hle ⊢
    rw [show k = 3 by omega]
    decide
  have hP : v.asIdeal^e = Ideal.span {(p:O)} := by
    apply eq_of_absNorm (Ideal.dvd_iff_le.mp hd)
    · rw [map_pow,he,← pow_mul,hke.1,span_norm]
    · rw [map_pow,he]
      exact pow_ne_zero _ (pow_ne_zero _ hpr.ne_zero)
  exact ⟨hP, k, he, hke.2⟩

theorem unique_above (v : HeightOneSpectrum O) {p : ℕ} (hp : p = 2 ∨ p = 7 ∨ p = 11)
    (hv : (p:O) ∈ v.asIdeal) :
    (∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal) ∧
    ∃ k : ℕ, Ideal.absNorm v.asIdeal = p^k ∧ Odd k := by
  have hmax := v.isPrime.isMaximal v.ne_bot
  let e := if p = 7 then 33 else 11
  obtain ⟨hP, hk⟩ := factor_above v hp hv
  refine ⟨?_, hk⟩
  intro P hP' hm
  symm
  apply hmax.eq_of_le hP'.ne_top
  intro x hx
  apply hP'.isPrime.mem_of_pow_mem e
  exact (Ideal.span_singleton_le_iff_mem _ |>.mpr hm)
    (hP ▸ Ideal.pow_mem_pow hx e)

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
    (a : O) (ha : a ≠ 0) (h : IsSquare (Algebra.norm ℚ (a:L))) :
    ∃ z : L, v.valuation L (a:L) = v.valuation L z ^ 2 := by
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
  obtain ⟨z,hz⟩ := v.valuation_surjective L (WithZero.exp (-(m:ℤ)))
  refine ⟨z,?_⟩
  change v.valuation L (algebraMap O L a) = _
  rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha,hm,hz,
    pow_two,← WithZero.exp_add,Nat.cast_add,neg_add]

theorem unique_odd_even {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum O)
    (hu : ∀ P : Ideal O, P.IsMaximal → (p:O) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n) {x : L}
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : L, v.valuation L x = v.valuation L z ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective O x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : (b:L) ≠ 0 := fun he => hb0 (Subtype.ext he)
  have ha : a ≠ 0 := by intro hg; rw [hg,map_zero,zero_div] at he; exact hx he.symm
  change (a:L) / (b:L) = x at he
  have he' : ((a*b : O):L) = x*(b:L)^2 := by rw [← he]; push_cast; field_simp
  have hs : IsSquare (Algebra.norm ℚ ((a*b : O):L)) := by
    rw [he',map_mul,map_pow]
    exact h.mul (IsSquare.sq _)
  obtain ⟨z,hz⟩ := bad_integer hp v hu hn ho (a*b) (mul_ne_zero ha hb0) hs
  refine ⟨z/(b:L),?_⟩
  rw [he',map_mul,map_pow] at hz
  rw [Valuation.map_div,div_pow,← hz,mul_div_cancel_right₀ _ (pow_ne_zero _ ((v.valuation L).ne_zero_iff.mpr hb1))]


theorem parity_bad {x : L} (h : IsSquare (Algebra.norm K x))
    (v : HeightOneSpectrum O) (hp : (154:O) ∈ v.asIdeal) :
    ∃ z : L, v.valuation L x = v.valuation L z ^ 2 := by
  have hn : IsSquare (Algebra.norm ℚ x) := by
    rw [← Algebra.norm_norm (S := K)]
    exact h.map (Algebra.norm ℚ)
  obtain ⟨p,hr,hv⟩ : ∃ p : ℕ, (p = 2 ∨ p = 7 ∨ p = 11) ∧ (p:O) ∈ v.asIdeal := by
    rw [show (154:O) = 2*(7*11) by norm_num] at hp
    rcases v.isPrime.mem_or_mem hp with h₂|h'
    · exact ⟨2,by decide,by simpa using h₂⟩
    rcases v.isPrime.mem_or_mem h' with h₇|h₁₁
    · exact ⟨7,by decide,by simpa using h₇⟩
    · exact ⟨11,by decide,by simpa using h₁₁⟩
  obtain ⟨hu,k,hk,ho⟩ := unique_above v hr hv
  exact unique_odd_even (by rcases hr with rfl|rfl|rfl <;> decide) v hu hk ho hn

end F711.D0
end
