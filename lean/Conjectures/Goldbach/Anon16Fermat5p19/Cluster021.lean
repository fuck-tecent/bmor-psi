import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

section
namespace Fermat519.RealNine

def g {R : Type*} [CommRing R] (x : R) : R :=
  x^9+x^8-8*x^7-7*x^6+21*x^5+15*x^4-20*x^3-10*x^2+5*x+1

end Fermat519.RealNine
end

section
namespace Fermat519.RealNine
open Polynomial

private theorem aux_roots {E : Type*} [Field E] {z t : E} (h : g t = 0)
    (hz : z ^ 2 - t * z + 1 = 0) : z ^ 19 = 1 ∧ z ≠ 0 := by
  have hn : z ≠ 0 := by intro he; simp [he] at hz
  have ht : t = (z^2+1)/z := (eq_div_iff hn).mpr (by linear_combination -hz)
  rw [ht] at h
  unfold g at h
  field_simp [hn] at h
  exact ⟨by linear_combination (z-1)*h, hn⟩

theorem card_cong {L : Type*} [Field L] [Fintype L] (x : L) (hx : g x = 0) :
    (19:L) = 0 ∨ 19 ∣ Fintype.card L - 1 ∨ 19 ∣ Fintype.card L + 1 := by
  by_cases h19 : (19:L) = 0
  · exact Or.inl h19
  right
  let E := AlgebraicClosure L
  let t := algebraMap L E x
  let n := Fintype.card L
  let P : E[X] := X^2 - C t * X + 1
  have d : P.natDegree = 2 := by unfold P; compute_degree!
  have d' : P.degree ≠ 0 := by
    have hd : 0 < P.degree := natDegree_pos_iff_degree_pos.mp (by omega)
    exact ne_of_gt hd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P d'
  have hz' : z^2 - t*z + 1 = 0 := by simpa [Polynomial.IsRoot, P] using hz
  have ht : g t = 0 := by
    simpa only [g, t, map_pow, map_one, map_mul, map_add, map_sub, map_zero, map_ofNat] using
      congrArg (algebraMap L E) hx
  obtain ⟨hu, hn⟩ := aux_roots ht hz'
  have hne : z ≠ 1 := by
    intro e
    rw [e] at hz'
    have ht2 : t = 2 := by linear_combination -hz'
    rw [ht2] at ht
    apply h19
    apply (algebraMap L E).injective
    rw [map_ofNat, map_zero]
    unfold g at ht
    linear_combination ht
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have ho : orderOf z = 19 := orderOf_eq_prime hu hne
  let σ := FiniteField.frobeniusAlgHom L E
  have hσ : σ t = t := σ.commutes x
  have hzq : (z^n)^2 - t*(z^n) + 1 = 0 := by
    change (σ z)^2 - t*(σ z) + 1 = 0
    simpa only [map_add, map_sub, map_pow, map_mul, map_one, map_zero, hσ] using congrArg σ hz'
  have hfac : (z^n-z)*(z^n*z-1) = 0 := by linear_combination z*hzq - z^n*hz'
  rcases mul_eq_zero.mp hfac with he|he
  · left
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_sub₀ _ hn Fintype.card_pos, pow_one, show z^n = z from sub_eq_zero.mp he,
        mul_inv_cancel₀ hn]
  · right
    rw [← ho]
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_succ]
    exact sub_eq_zero.mp he

end Fermat519.RealNine
end

section
noncomputable section
namespace Fermat519.RealNine
open NumberField Module IsDedekindDomain
open scoped NumberField nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K] {t : 𝓞 K}

private theorem span_norm (hd : finrank ℚ K = 9) (p : ℕ) : Ideal.absNorm (Ideal.span {(p : (𝓞 K))}) = p ^ 9 := by
  rw [Ideal.absNorm_span_singleton,Algebra.norm_natCast,RingOfIntegers.rank,hd,
    Int.natAbs_pow,Int.natAbs_natCast]

private theorem eq_of_absNorm {P J : Ideal (𝓞 K)} (h : J ≤ P)
    (hn : Ideal.absNorm P = Ideal.absNorm J) (hp : Ideal.absNorm P ≠ 0) : P = J := by
  obtain ⟨A,hA⟩ := Ideal.dvd_iff_le.mpr h
  rw [hA,map_mul] at hn
  have he : A = ⊤ := Ideal.absNorm_eq_one_iff.mp <|
    mul_left_cancel₀ hp (hn.symm.trans (mul_one _).symm)
  rw [hA,he,Ideal.mul_top]

private theorem norm_power (hr : finrank ℚ K = 9) {P : Ideal (𝓞 K)} (hP : P.IsMaximal) {p:ℕ} (hp : p.Prime)
    (ha : (p:(𝓞 K)) ∈ P) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧ Ideal.absNorm P = p^k := by
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  rw [span_norm hr] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow hp).mp hd
  have hne : k ≠ 0 := by
    intro h0
    exact hP.ne_top (Ideal.absNorm_eq_one_iff.mp (by simpa [h0] using he))
  exact ⟨k,by omega,hk,he⟩

private theorem only_nine {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 9)
    (h : 19 ∣ 5^k - 1 ∨ 19 ∣ 5^k + 1) : k = 9 := by
  interval_cases k <;> first | rfl | norm_num at h

theorem prime5 (hd : finrank ℚ K = 9) (ht : g t = 0) {P : Ideal (𝓞 K)}
    (hP : P.IsMaximal) (h : (5:(𝓞 K)) ∈ P) :
    P = Ideal.span {(5:(𝓞 K))} ∧ Ideal.absNorm P = 5^9 := by
  obtain ⟨k,hk,hk',he⟩ := norm_power hd hP (p:=5) (by decide) (by simpa using h)
  let _ : Infinite (𝓞 K) := Infinite.of_injective (fun i : ℕ => (i:(𝓞 K))) Nat.cast_injective
  let _ := Ideal.Quotient.field P
  have hne : Ideal.absNorm P ≠ 0 := by rw [he]; positivity
  let _ : Finite ((𝓞 K) ⧸ P) := (Ideal.absNorm_ne_zero_iff _).mp hne
  let _ := Fintype.ofFinite ((𝓞 K) ⧸ P)
  let r := Ideal.Quotient.mk P
  have hcard : Fintype.card ((𝓞 K) ⧸ P) = 5^k := by
    rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard,he]
  have hx : g (r t) = 0 := by
    simpa only [g,map_add,map_mul,map_pow,map_sub,map_ofNat,map_one,map_zero] using congrArg r ht
  have h5 : (5 : (𝓞 K) ⧸ P) = 0 := by
    simpa only [map_ofNat] using (show r (5:(𝓞 K)) = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have hk9 : k = 9 := by
    have hc := card_cong _ hx
    rw [hcard] at hc
    rcases hc with h19|hm|hp
    · have h1 : (1 : (𝓞 K) ⧸ P) = 0 := by linear_combination 4 * h5 - h19
      exact False.elim (one_ne_zero h1)
    · exact only_nine hk hk' (Or.inl hm)
    · exact only_nine hk hk' (Or.inr hp)
  rw [hk9] at he
  refine ⟨eq_of_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr h) ?_ hne, he⟩
  rw [he]
  simpa using (span_norm hd 5).symm

omit [NumberField K] in
theorem ramified_nine (ht : g t = 0) : (2-t)^9 ∣ (19:(𝓞 K)) := by
  refine ⟨103735947*t^8 + 299967031*t^7 - 262458075*t^6 - 1222628686*t^5 -
    134319479*t^4 + 1301955923*t^3 + 388114751*t^2 - 303185823*t - 54839122, ?_⟩
  unfold g at ht
  linear_combination (103735947*t^8 - 1671015962*t^7 + 11777015273*t^6 - 47432678596*t^5 +
    119406092548*t^4 - 192389920055*t^3 + 193751830937*t^2 - 111506348127*t + 28077630483)*ht

theorem norm_theta (hd : finrank ℚ K = 9) (ht : g t = 0) :
    (Algebra.norm ℤ (2-t)).natAbs ≤ 19 := by
  have h19 : Algebra.norm ℤ (19:(𝓞 K)) = 19^9 := by
    simpa only [Nat.cast_ofNat, RingOfIntegers.rank,hd] using
      Algebra.norm_natCast (R:=ℤ) (S:=(𝓞 K)) 19
  have h := map_dvd (Algebra.norm ℤ (S:=(𝓞 K))) (ramified_nine ht)
  rw [map_pow,h19] at h
  have hdiv := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_pow,Int.natAbs_pow] at hdiv
  change _ ∣ 19^9 at hdiv
  by_contra! hc
  have hl := Nat.pow_le_pow_left (show 20 ≤ (Algebra.norm ℤ (2-t)).natAbs by omega) 9
  have hu := Nat.le_of_dvd (show 0 < 19^9 by decide) hdiv
  omega

theorem prime19 (hd : finrank ℚ K = 9) (ht : g t = 0) {P : Ideal (𝓞 K)}
    (hP : P.IsMaximal) (h : (19:(𝓞 K)) ∈ P) :
    P = Ideal.span {2-t} ∧ Ideal.absNorm P = 19^1 := by
  have he : (2-t)^9 = 19*(t^8-8*t^7+35*t^6-105*t^5+213*t^4-284*t^3+242*t^2-121*t+27) := by
    unfold g at ht
    linear_combination -ht
  have hp : 2-t ∈ P := hP.isPrime.mem_of_pow_mem 9 (by
    rw [he]; exact Ideal.mul_mem_right _ _ h)
  have hi := (Ideal.span_singleton_le_iff_mem _).mpr hp
  have hu := Ideal.absNorm_dvd_absNorm_of_le hi
  have hz : 2-t ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e] at ht
    norm_num [g] at ht
  have hn : 0 < Ideal.absNorm (Ideal.span {2-t}) := by
    rw [Ideal.absNorm_span_singleton]
    exact Int.natAbs_pos.mpr (mt Algebra.norm_eq_zero_iff.mp hz)
  have hle := Nat.le_of_dvd hn hu
  have hb : Ideal.absNorm (Ideal.span {2-t}) ≤ 19 := by
    rw [Ideal.absNorm_span_singleton]; exact norm_theta hd ht
  obtain ⟨k,hk,_,hpk⟩ := norm_power hd hP (p:=19) (by decide) (by simpa using h)
  have hl := Nat.pow_le_pow_right (by decide : 0 < 19) hk
  exact ⟨eq_of_absNorm hi (by omega) (by omega),by omega⟩

theorem multiplicity_norm {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hu : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p:(𝓞 K)) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (I : Ideal (𝓞 K)) (hi : I ≠ 0) :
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

private theorem bad_integer {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hu : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p:(𝓞 K)) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n)
    (a : (𝓞 K)) (ha : a ≠ 0) (h : IsSquare (Algebra.norm ℚ (a:K))) :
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
  change v.valuation K (algebraMap (𝓞 K) K a) = _
  rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity ha,hm,hz,
    pow_two,← WithZero.exp_add,Nat.cast_add,neg_add]

theorem unique_odd_even {p n : ℕ} (hp : p.Prime) (v : HeightOneSpectrum (𝓞 K))
    (hu : ∀ P : Ideal (𝓞 K), P.IsMaximal → (p:(𝓞 K)) ∈ P → P = v.asIdeal)
    (hn : Ideal.absNorm v.asIdeal = p^n) (ho : Odd n) {x : K}
    (h : IsSquare (Algebra.norm ℚ x)) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 K) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hb1 : (b:K) ≠ 0 := fun he => hb0 (Subtype.ext he)
  have ha : a ≠ 0 := by intro hg; rw [hg,map_zero,zero_div] at he; exact hx he.symm
  change (a:K) / (b:K) = x at he
  have he' : ((a*b : (𝓞 K)):K) = x*(b:K)^2 := by rw [← he]; push_cast; field_simp
  have hs : IsSquare (Algebra.norm ℚ ((a*b : (𝓞 K)):K)) := by
    rw [he',map_mul,map_pow]
    exact h.mul (IsSquare.sq _)
  obtain ⟨z,hz⟩ := bad_integer hp v hu hn ho (a*b) (mul_ne_zero ha hb0) hs
  refine ⟨z/(b:K),?_⟩
  rw [he',map_mul,map_pow] at hz
  rw [Valuation.map_div,div_pow,← hz,mul_div_cancel_right₀ _ (pow_ne_zero _ ((v.valuation K).ne_zero_iff.mpr hb1))]

theorem bad_even (hd : finrank ℚ K = 9) (ht : g t = 0) {x : K} (h : IsSquare (Algebra.norm ℚ x)) (v : HeightOneSpectrum (𝓞 K))
    (hp : (5:(𝓞 K))∈v.asIdeal ∨ (19:(𝓞 K))∈v.asIdeal) :
    ∃ z : K, v.valuation K x = v.valuation K z ^ 2 := by
  have hv := v.isPrime.isMaximal v.ne_bot
  rcases hp with hp|hp
  · obtain ⟨he,hn⟩ := prime5 hd ht hv hp
    apply unique_odd_even (p:=5) (n:=9) (by decide) v _ hn (by decide) h
    intro P hP hp
    exact (prime5 hd ht hP (by simpa using hp)).1.trans he.symm
  · obtain ⟨he,hn⟩ := prime19 hd ht hv hp
    apply unique_odd_even (p:=19) (n:=1) (by decide) v _ hn (by decide) h
    intro P hP hp
    exact (prime19 hd ht hP (by simpa using hp)).1.trans he.symm

end Fermat519.RealNine
end
end
