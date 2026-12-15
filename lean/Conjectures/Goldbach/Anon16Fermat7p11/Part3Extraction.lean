import Conjectures.Goldbach.Anon16Fermat7p11.Part1Arithmetic

noncomputable section
namespace F711
namespace Extraction

open NumberField Polynomial Finset IsCyclotomicExtension.Rat
open scoped Real

private theorem minkowski (L : Type) [Field L] [NumberField L]
    [IsCyclotomicExtension {7} ℚ L] :
    ⌊(4 / π) ^ InfinitePlace.nrComplexPlaces L *
      ((Module.finrank ℚ L).factorial / (Module.finrank ℚ L : ℝ) ^ Module.finrank ℚ L *
        Real.sqrt |(NumberField.discr L : ℝ)|)⌋₊ < 5 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [discr_prime 7 L, IsCyclotomicExtension.finrank (n := 7) L
    (cyclotomic.irreducible_rat (by norm_num)), nrComplexPlaces_eq_totient_div_two 7,
    Nat.totient_prime (by decide : Nat.Prime 7)]
  apply (Nat.floor_lt (by positivity)).mpr
  norm_num [Nat.factorial]
  have hroot : Real.sqrt 16807 ≤ 130 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  calc
    _ ≤ (4 / (3 : ℝ)) ^ 3 * (5 / 324 * 130) := by
      gcongr
      exact Real.pi_gt_three.le
    _ < _ := by norm_num

/-- For conductor seven the only candidate rational primes are two and three.
Their residue degrees force norms at least eight and 729 respectively. -/
theorem seven_pid (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {7} ℚ L] :
    IsPrincipalIdealRing (𝓞 L) := by
  apply NumberField.RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_pow_le_of_mem_primesOver_of_mem_Icc
  intro p hp hprime P hP hsmall
  have hp5 := lt_of_le_of_lt (mem_Icc.mp hp).2 (minkowski L)
  have h5 := lt_of_le_of_lt hsmall (minkowski L)
  have hp23 : p = 2 ∨ p = 3 := by
    interval_cases p <;> first | decide | exact absurd hprime (by decide)
  have : Fact (Nat.Prime p) := ⟨hprime⟩
  have hnd : ¬ p ∣ 7 := by rcases hp23 with rfl | rfl <;> decide
  rw [inertiaDeg_eq_of_not_dvd p L P (hP₁ := hP.1) (hP₂ := hP.2) hnd] at h5
  exfalso
  rcases hp23 with rfl | rfl
  · have hord : orderOf ((2 : ℕ) : ZMod 7) = 3 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by decide, ?_⟩
      intro m hm hm0
      interval_cases m <;> decide
    rw [hord] at h5
    exact (by decide : ¬ 2 ^ 3 < 5) h5
  · have hord : orderOf ((3 : ℕ) : ZMod 7) = 6 := by
      rw [orderOf_eq_iff (by decide)]
      refine ⟨by decide, ?_⟩
      intro m hm hm0
      interval_cases m <;> decide
    rw [hord] at h5
    exact (by decide : ¬ 3 ^ 6 < 5) h5

theorem equiv_integers (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {7} ℚ L] :
    ∃ e : E ≃ₐ[ℤ] 𝓞 L, IsPrimitiveRoot (e zeta) 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hz := IsCyclotomicExtension.zeta_spec 7 ℚ L
  have hmin : minpoly ℤ hz.integralPowerBasis.gen = PhiZ := by
    rw [hz.integralPowerBasis_gen, ← RingOfIntegers.minpoly_coe]
    change minpoly ℤ (IsCyclotomicExtension.zeta 7 ℚ L) = PhiZ
    rw [← cyclotomic_eq_minpoly hz (by decide), cyclotomic_prime]
    simp only [PhiZ, Phi, sum_range_succ, sum_range_zero]
    ring
  have h₁ : aeval (AdjoinRoot.root PhiZ) (minpoly ℤ hz.integralPowerBasis.gen) = 0 := by
    rw [hmin, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have h₂ : aeval hz.integralPowerBasis.gen PhiZ = 0 := by
    rw [← hmin, minpoly.aeval]
  refine ⟨AdjoinRoot.equiv' PhiZ hz.integralPowerBasis h₁ h₂, ?_⟩
  rw [zeta, AdjoinRoot.equiv'_apply]
  erw [AdjoinRoot.liftAlgHom_root]
  rw [hz.integralPowerBasis_gen]
  exact hz.toInteger_isPrimitiveRoot

section Factors

variable {R : Type} [CommRing R] [IsDomain R] {r : R}

/-- Cancel the linear factor before evaluating, even when the sum is zero. -/
private theorem prod_H (hr : IsPrimitiveRoot r 7) (x y : ℤ) :
    ∏ i ∈ range 6, ((x : R) + r^(i+1)*y) = (H x y : R) := by
  let Y := C (y : R)
  have hp := X_pow_sub_C_eq_prod hr (by decide) (rfl : (-(y : R))^7 = _)
  rw [prod_range_succ' _ 6, pow_zero, one_mul] at hp
  have he : ∏ i ∈ range 6, (X - C (r^(i+1) * -(y : R))) =
      X^6 - X^5*Y + X^4*Y^2 - X^3*Y^3 + X^2*Y^4 - X*Y^5 + Y^6 := by
    apply mul_right_cancel₀ (X_sub_C_ne_zero (-(y : R)))
    rw [← hp, map_pow, map_neg]
    unfold Y
    ring
  apply_fun Polynomial.eval (x : R) at he
  simpa [Y, H, eval_prod] using he

private theorem prod_ram (hr : IsPrimitiveRoot r 7) :
    ∏ i ∈ range 6, (1 - r^(i+1)) = 7 := by
  rw [IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 6) hr]
  norm_num

private theorem ram_dvd (hr : IsPrimitiveRoot r 7) {i : ℕ} (hi : i ∈ range 6) :
    1 - r^(i+1) ∣ 7 := by
  rw [← prod_ram hr]
  exact dvd_prod_of_mem _ hi

private theorem diff_dvd (hr : IsPrimitiveRoot r 7) {i j : ℕ}
    (hj : j ∈ range 6) (hij : i < j) :
    r^(i+1) - r^(j+1) ∣ 7 := by
  have he : r^(i+1) - r^(j+1) = r^(i+1) * (1 - r^(j-i-1+1)) := by
    rw [mul_sub, mul_one, ← pow_add, show i+1+(j-i-1+1) = j+1 by omega]
  rw [he]
  have hu : r^(i+1) ∣ 1 := ((hr.isUnit (by decide)).pow (i+1)).dvd
  have hm : j-i-1 ∈ range 6 := by
    rw [mem_range] at hj ⊢
    omega
  exact (mul_dvd_mul hu (ram_dvd hr hm)).trans (by rw [one_mul])

/-- The product is prime to seven, whereas every common divisor of
two distinct factors divides seven. -/
private theorem separate [IsPrincipalIdealRing R] (hr : IsPrimitiveRoot r 7)
    {x y : R} (hc : IsCoprime x y) (q : ℕ → R)
    (hq : ∀ i ∈ range 6, q i ∣ x + r^(i+1)*y)
    (h7 : IsCoprime 7 (∏ i ∈ range 6, q i)) :
    ∀ i ∈ range 6, ∀ j ∈ range 6, i ≠ j → IsCoprime (q i) (q j) := by
  have step (i j : ℕ) (hi : i ∈ range 6) (hj : j ∈ range 6) (hij : i < j) :
      IsCoprime (q i) (q j) := by
    apply IsRelPrime.isCoprime
    intro a hai haj
    have hai' := hai.trans (hq i hi)
    have haj' := haj.trans (hq j hj)
    have hay := (hc.add_mul_right_left (r^(i+1))).of_isCoprime_of_dvd_left hai'
    have had : a ∣ r^(i+1) - r^(j+1) := by
      apply hay.dvd_of_dvd_mul_right
      simpa only [sub_mul, add_sub_add_left_eq_sub] using dvd_sub hai' haj'
    exact h7.isUnit_of_dvd' (had.trans (diff_dvd hr hj hij))
      (hai.trans (dvd_prod_of_mem q hi))
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact step i j hi hj h
  · exact (step j i hj hi h).symm

private theorem divide_factors [CharZero R] (hr : IsPrimitiveRoot r 7)
    {x y b : ℤ} {d : ℕ} (hd : d = 1 ∨ d = 7) (hb : H x y = (d : ℤ)*b^11) :
    ∃ q : ℕ → R, (∀ i ∈ range 6, (x : R) + r^(i+1)*y =
      (if d = 7 then 1 - r^(i+1) else 1) * q i) ∧
      ∏ i ∈ range 6, q i = (b : R)^11 := by
  have he : ∀ i ∈ range 6, (if d = 7 then 1 - r^(i+1) else 1) ∣
      (x : R) + r^(i+1)*y := by
    intro i hi
    split
    · next hd7 =>
        have hs : (7 : ℤ) ∣ x+y := by
          by_contra hn
          apply sevenH hn
          rw [hb, hd7]
          exact dvd_mul_right _ _
        have hs' : (7 : R) ∣ (x : R)+y := by
          simpa using map_dvd (Int.castRingHom R) hs
        rw [show (x : R) + r^(i+1)*y = (x+y) - (1-r^(i+1))*y by ring]
        exact dvd_sub ((ram_dvd hr hi).trans hs') (dvd_mul_right _ _)
    · exact one_dvd _
  choose! q hq using he
  refine ⟨q, hq, ?_⟩
  have hdprod : ∏ i ∈ range 6, (if d = 7 then 1 - r^(i+1) else 1) = (d : R) := by
    rcases hd with rfl | rfl
    · simp
    · simpa using prod_ram hr
  have hd0 : (d : R) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  apply mul_left_cancel₀ hd0
  calc
    _ = ∏ i ∈ range 6, ((x : R) + r^(i+1)*y) := by
      rw [← hdprod, ← prod_mul_distrib]
      exact prod_congr rfl (fun i hi => (hq i hi).symm)
    _ = _ := by rw [prod_H hr, hb]; push_cast; rfl

private theorem extract [CharZero R] [IsPrincipalIdealRing R] (hr : IsPrimitiveRoot r 7)
    {x y b : ℤ} {d : ℕ} (hd : d = 1 ∨ d = 7) (hc : IsCoprime x y)
    (hb : H x y = (d : ℤ)*b^11) (h7 : ¬ (7 : ℤ) ∣ b) :
    ∃ (u : Rˣ) (w : R), (x : R) + r*y =
      (if d = 7 then 1-r else 1) * (u : R) * w^11 := by
  obtain ⟨q, hq, hprod⟩ := divide_factors hr hd hb
  have hc' : IsCoprime (x : R) (y : R) := hc.map (Int.castRingHom R)
  have hq7 : IsCoprime 7 (∏ i ∈ range 6, q i) := by
    rw [hprod]
    apply IsCoprime.pow_right
    simpa using (prime_seven.coprime_iff_not_dvd.mpr h7).map (Int.castRingHom R)
  have hp := separate hr hc' q (fun i hi => by rw [hq i hi]; exact dvd_mul_left _ _) hq7
  have h0 : 0 ∈ range 6 := by decide
  have hcop : IsCoprime (q 0) (∏ i ∈ (range 6).erase 0, q i) := by
    apply IsCoprime.prod_right
    intro i hi
    exact hp 0 h0 i (mem_erase.mp hi).2 (mem_erase.mp hi).1.symm
  obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop
    ((mul_prod_erase _ q h0).trans hprod)
  refine ⟨u, w, ?_⟩
  have he := hq 0 h0
  rw [zero_add, pow_one, ← hu] at he
  rw [he, mul_comm (w^11), ← mul_assoc]

end Factors

theorem arithmetic : IsPrincipalIdealRing E ∧ IsDomain E ∧ CharZero E ∧
    IsPrimitiveRoot zeta 7 := by
  have : NeZero ((7 : ℕ) : ℚ) := ⟨by norm_num⟩
  have hL := CyclotomicField.isCyclotomicExtension 7 ℚ
  rw [Subsingleton.elim (CyclotomicField.algebra 7 ℚ)
    (DivisionRing.toRatAlgebra (R := CyclotomicField 7 ℚ))] at hL
  obtain ⟨e, he⟩ := equiv_integers (CyclotomicField 7 ℚ)
  have := seven_pid (CyclotomicField 7 ℚ)
  refine ⟨IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective,
    Function.Injective.isDomain e e.injective, ⟨?_⟩, ?_⟩
  · intro m n h
    simpa using congrArg e h
  · simpa using he.map_of_injective e.symm.injective

end Extraction

theorem extraction : PowerExtraction := by
  intro x y b d hd hc hb h7
  obtain ⟨hpid, hdom, hchar, hr⟩ := Extraction.arithmetic
  exact Extraction.extract hr hd hc hb h7

end F711
end
