import Conjectures.Goldbach.AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture.Base
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Real.Pi.Bounds

/-
Adapted from @zhengjieji, AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part010
(108bb05fa, Apache License 2.0, http://www.apache.org/licenses/LICENSE-2.0).
For conductor 20, the primes over 5 have residue degree one. They fall below the
Minkowski bound, so we construct generators for both of them.
-/

open NumberField Ideal IsCyclotomicExtension.Rat

namespace Twenty

theorem twenty_absNorm_cases {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {20} ℚ K] (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ 0) :
    (P.absNorm = 5 ∧ P.LiesOver (span {(5 : ℤ)})) ∨ 16 ≤ P.absNorm := by
  let : P.IsPrime := hp
  let : P.IsMaximal := hp.isMaximal hne
  obtain ⟨q, n, hn, hm, hq, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  have hgt : 1 < P.absNorm := hnorm.symm ▸ one_lt_pow₀ hq.one_lt hn.ne'
  let : Fact q.Prime := ⟨hq⟩
  let hlie : P.LiesOver (span {(q : ℤ)}) := by
    have hmax : (span {(q : ℤ)}).IsMaximal := inferInstance
    refine ⟨hmax.eq_of_le (inferInstance : (under ℤ P).IsPrime).ne_top ?_⟩
    rw [span_singleton_le_iff_mem, mem_under, map_natCast]
    exact hm
  by_cases hd : q ∣ 20
  · rcases hq.dvd_mul.mp (show q ∣ 2 ^ 2 * 5 from hd) with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h)
      subst q
      have ho : orderOf ((2 : ℕ) : ZMod 5) = 4 :=
        orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
      right
      rw [← Ideal.pow_inertiaDeg 2 P, IsCyclotomicExtension.Rat.inertiaDeg_eq
        20 (p := 2) (k := 1) (m := 5) K P rfl (by decide), ho]
      decide
    · have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).mp h
      subst q
      have ho : orderOf ((5 : ℕ) : ZMod 4) = 1 := by
        rw [show ((5 : ℕ) : ZMod 4) = 1 by decide, orderOf_one]
      refine Or.inl ⟨?_, by simpa using hlie⟩
      rw [← Ideal.pow_inertiaDeg 5 P, IsCyclotomicExtension.Rat.inertiaDeg_eq
        20 (p := 5) (k := 0) (m := 4) K P rfl (by decide), ho]
      decide
  have hcast : (P.absNorm : ZMod 20) = 1 := by
    rw [← Ideal.pow_inertiaDeg q P, inertiaDeg_eq_of_not_dvd q K P hd,
      Nat.cast_pow, pow_orderOf_eq_one]
  have hmod : P.absNorm % 20 = 1 := by
    let : Fact (1 < (20 : ℕ)) := ⟨by decide⟩
    rw [← ZMod.val_natCast, hcast, ZMod.val_one]
  right
  omega

theorem twenty_absNorm_ge {K : Type} [Field K] [NumberField K]
    [IsCyclotomicExtension {20} ℚ K] (P : Ideal (𝓞 K)) (hp : P.IsPrime) (hne : P ≠ 0) :
    5 ≤ P.absNorm := by
  rcases twenty_absNorm_cases P hp hne with ⟨h,_⟩|h <;> omega

theorem twenty_discr (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {20} ℚ K] :
    NumberField.discr K = 4000000 := by
  have hpf : (20 : ℕ).primeFactors = {2,5} := by
    rw [show (20 : ℕ) = 2^2*5 by rfl, Nat.primeFactors_mul (by decide) (by decide),
      Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_five.primeFactors]
    simp
  rw [IsCyclotomicExtension.Rat.discr 20 K, hpf, show Nat.totient 20 = 8 by decide]
  norm_num

/-- Once the root reduces to an integer modulo a divisor of 5 in P, that divisor
generates P. This uses that every integer in the field is a polynomial in the root. -/
private theorem generator_of_five (P : Ideal O) [P.LiesOver (span {(5 : ℤ)})]
    (r : ℤ) (g : O) (hg : g ∈ P) (h₅ : g ∣ 5) (hr : g ∣ root20 - r) :
    P.IsPrincipal := by
  refine ⟨g, le_antisymm ?_ ((span_singleton_le_iff_mem P).mpr hg)⟩
  intro x hx
  change x ∈ Ideal.span {g}
  rw [Ideal.mem_span_singleton]
  obtain ⟨f, rfl⟩ := periodBasis.exists_eq_aeval' x
  rw [periodBasis_gen] at hx ⊢
  have hd := map_dvd (Polynomial.aeval root20)
    (Polynomial.X_sub_C_dvd_sub_C_eval (a := r) (p := f))
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, Polynomial.aeval_C] at hd
  have he := dvd_trans hr hd
  have hk : f.eval r ∈ span {(5 : ℤ)} := by
    rw [Ideal.over_def P (span {(5 : ℤ)}), mem_under]
    convert P.sub_mem hx (P.mem_of_dvd he hg) using 1
    ring
  rw [Ideal.mem_span_singleton] at hk
  have hcast := map_dvd (algebraMap ℤ O) hk
  rw [map_ofNat] at hcast
  exact (dvd_sub_left (h₅.trans hcast)).mp he

private theorem five_factor (P : Ideal O) [P.LiesOver (span {(5 : ℤ)})]
    (x : O) (hx : x^8 - x^6 + x^4 - x^2 + 1 = 0) (r : ℤ)
    (hr : x + 2 = root20 - r ∨ x + 2 = -(root20 - r)) (hm : x + 2 ∈ P) (h5 : (5 : O) ∈ P) :
    P.IsPrincipal := by
  let g := x^3 - x + 1
  have hg : g = (x^2 - 2*x + 3) * (x + 2) - 5 := by unfold g; ring
  have hd : g ∣ x + 2 := by
    refine ⟨-x^7 - 2*x^6 - x^5 + x^4 + x^3 + 1, ?_⟩
    unfold g
    linear_combination (x^2 + 2*x + 1) * hx
  apply generator_of_five P r g
  · rw [hg]
    exact P.sub_mem (P.mul_mem_left _ hm) h5
  · have h := dvd_sub (dvd_mul_of_dvd_right hd (x^2 - 2*x + 3)) (dvd_refl g)
    rwa [show (x^2 - 2*x + 3) * (x + 2) - g = 5 by rw [hg]; ring] at h
  · rcases hr with h|h
    · rwa [← h]
    · rwa [h, dvd_neg] at hd

theorem principal_over_five (P : Ideal O) (hp : P.IsPrime)
    [P.LiesOver (span {(5 : ℤ)})] : P.IsPrincipal := by
  have h5 : (5 : O) ∈ P := by
    have h : (5 : ℤ) ∈ span {(5 : ℤ)} := Ideal.subset_span (Set.mem_singleton _)
    rwa [Ideal.over_def P (span {(5 : ℤ)}), mem_under, map_ofNat] at h
  have hm : ((root20 + 2) * (-root20 + 2)) ^ 4 ∈ P := by
    rw [show ((root20 + 2) * (-root20 + 2)) ^ 4 =
        (-3*root20^6 + 19*root20^4 - 51*root20^2 + 51) * 5 by
      linear_combination root_equation]
    exact P.mul_mem_left _ h5
  rcases hp.mem_or_mem (hp.mem_of_pow_mem 4 hm) with h | h
  · exact five_factor P root20 root_equation (-2) (Or.inl (by norm_num)) h h5
  · exact five_factor P (-root20) (by linear_combination root_equation) 2
      (Or.inr (by norm_num; ring)) h h5

theorem twenty_pid : IsPrincipalIdealRing (𝓞 (CyclotomicField 20 ℚ)) := by
  let K := CyclotomicField 20 ℚ
  let : IsCyclotomicExtension {20} ℚ K := CyclotomicField.isCyclotomicExtension 20 ℚ
  change IsPrincipalIdealRing (𝓞 K)
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le_of_isPrime
  intro I hi hI
  rcases twenty_absNorm_cases (I : Ideal (𝓞 K)) hi (nonZeroDivisors.coe_ne_zero I) with
     ⟨_,h5⟩ | hlo
  · exact principal_over_five I hi
  have hf : Module.finrank ℚ K = 8 := by rw [IsCyclotomicExtension.Rat.finrank 20 K]; decide
  have hc : InfinitePlace.nrComplexPlaces K = 4 := by
    rw [nrComplexPlaces_eq_totient_div_two 20 (K := K)]; decide
  rw [hf, hc, twenty_discr K] at hI
  have hh : (absNorm (I : Ideal (𝓞 K)) : ℝ) < 16 := by
    refine lt_of_le_of_lt hI ?_
    norm_num [Nat.factorial]
    have hs : Real.sqrt 4000000 ≤ 2000 := by apply Real.sqrt_le_iff.mpr; norm_num
    calc
      _ ≤ (4 / (3 : ℝ)) ^ 4 * (315 / 131072 * 2000) := by
        gcongr
        exact Real.pi_gt_three.le
      _ < _ := by norm_num
  exact ((not_lt_of_ge hlo) (by exact_mod_cast hh)).elim

end Twenty
