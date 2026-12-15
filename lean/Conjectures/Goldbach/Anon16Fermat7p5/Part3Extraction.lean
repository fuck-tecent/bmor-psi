import Conjectures.Goldbach.Anon16Fermat7p5.Part1Arithmetic

namespace Fermat75
open Polynomial

theorem cyclo_spec : PhiZ = cyclotomic 7 ℤ := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [cyclotomic_prime]
  simp [PhiZ, Phi, Finset.sum_range_succ]
  ring

theorem cyclo_domain : IsDomain E := by
  apply AdjoinRoot.isDomain_of_prime
  rw [cyclo_spec]
  exact (cyclotomic.irreducible (by decide)).prime

/-- Minkowski bound below 5. The primes above 2 have norm 8 and 3 is inert. -/
theorem cyclo_pid : IsPrincipalIdealRing E := by
  let : IsCyclotomicExtension {7} ℚ CycloSeven := CyclotomicField.isCyclotomicExtension 7 ℚ
  let := pidSeven CycloSeven
  exact IsPrincipalIdealRing.of_surjective unitsIso.symm.toRingEquiv unitsIso.symm.surjective

private theorem zeta_primitive : IsPrimitiveRoot zeta 7 := by
  let := cyclo_domain
  let : CharZero E := unitsIso.toRingEquiv.toRingHom.charZero
  rw [← isRoot_cyclotomic_iff, ← map_cyclotomic 7 (AdjoinRoot.of PhiZ), ← cyclo_spec]
  exact AdjoinRoot.isRoot_root PhiZ

/-- Cancel in the polynomial ring so that specialization also covers x + y = 0. -/
private theorem conjugate_product (x y : ℤ) :
    (∏ k ∈ Finset.range 6, ((x : E) + zeta^(k+1)*y)) = (H x y : E) := by
  let := cyclo_domain
  let a : E := -(y : E)
  have h := X_pow_sub_C_eq_prod zeta_primitive (by decide) (rfl : a^7 = a^7)
  rw [Finset.prod_range_succ' _ 6, pow_zero, one_mul, map_pow] at h
  have hp : (∏ k ∈ Finset.range 6, (X - C (zeta^(k+1)*a))) =
      X^6 + X^5*C a + X^4*C a^2 + X^3*C a^3 + X^2*C a^4 + X*C a^5 + C a^6 := by
    apply mul_right_cancel₀ (X_sub_C_ne_zero a)
    rw [← h]
    ring
  have he := congrArg (eval (x : E)) hp
  simp only [eval_prod, eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C, a, mul_neg,
    sub_neg_eq_add] at he
  rw [he]
  unfold H
  push_cast
  ring

private theorem ramification_product :
    (∏ k ∈ Finset.range 6, (1 - zeta^(k+1))) = 7 := by
  let := cyclo_domain
  rw [IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 6) zeta_primitive]
  norm_num

private theorem ramification_dvd {k : ℕ} (hk : k ∈ Finset.range 6) :
    1 - zeta^(k+1) ∣ (7 : E) := by
  rw [← ramification_product]
  exact Finset.dvd_prod_of_mem _ hk

private theorem difference_dvd {k : ℕ} (hk : k ∈ (Finset.range 6).erase 0) :
    zeta - zeta^(k+1) ∣ (7 : E) := by
  obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hk
  rw [Finset.mem_range] at hlt
  have h : 1 - zeta^k ∣ (7 : E) := by
    have h' := ramification_dvd (k := k-1) (Finset.mem_range.mpr (by omega))
    rwa [Nat.sub_add_cancel (by omega)] at h'
  rw [show zeta - zeta^(k+1) = (1 - zeta^k)*zeta by ring]
  simpa using mul_dvd_mul h (show zeta ∣ (1 : E) from (zeta_primitive.isUnit (by decide)).dvd)

/-- A common divisor of two reduced factors divides the root difference,
and hence seven. It also divides the reduced product, which is prime to seven. -/
private theorem coprime_conjugates {x y b : ℤ} {A B : E} {k : ℕ}
    (hc : IsCoprime x y) (h7 : ¬ (7 : ℤ) ∣ b) (hk : k ∈ (Finset.range 6).erase 0)
    (ha : A ∣ (x : E) + zeta*y) (hb : B ∣ (x : E) + zeta^(k+1)*y)
    (hp : A ∣ (b : E)^5) : IsCoprime A B := by
  let := cyclo_domain
  let := cyclo_pid
  have h7b : IsCoprime (7 : E) (b : E) := by
    simpa using (prime_seven.coprime_iff_not_dvd.mpr h7).intCast (R := E)
  apply IsRelPrime.isCoprime
  intro c hca hcb
  have hx := hca.trans ha
  have hy := (hc.intCast.add_mul_right_left zeta).of_isCoprime_of_dvd_left hx
  have hd : c ∣ zeta - zeta^(k+1) := by
    apply hy.dvd_of_dvd_mul_right
    rw [sub_mul]
    simpa only [add_sub_add_left_eq_sub] using dvd_sub hx (hcb.trans hb)
  exact h7b.pow_right.isUnit_of_dvd' (hd.trans (difference_dvd hk)) (hca.trans hp)

/-- Remove one factor above seven in the ramified case, before separating
the linear factor from the other five conjugates. -/
theorem separate {x y b : ℤ} {d : ℕ} (hd : d = 1 ∨ d = 7) (hc : IsCoprime x y)
    (hb : H x y = (d : ℤ)*b^5) (h7 : ¬ (7 : ℤ) ∣ b) :
    ∃ A B : E, (x : E) + zeta*y = (if d=7 then 1-zeta else 1)*A ∧
      IsCoprime A B ∧ A*B = (b : E)^5 := by
  let := cyclo_domain
  let : CharZero E := unitsIso.toRingEquiv.toRingHom.charZero
  let r (k : ℕ) : E := if d = 7 then 1 - zeta^(k+1) else 1
  have hr : (∏ k ∈ Finset.range 6, r k) = (d : E) := by
    rcases hd with rfl | rfl
    · simp [r]
    · simpa [r] using ramification_product
  have hdiv (k : ℕ) (hk : k ∈ Finset.range 6) : r k ∣ (x : E) + zeta^(k+1)*y := by
    unfold r
    split
    · next he =>
      have hs : (7 : ℤ) ∣ x+y := by
        by_contra hn
        apply sevenH hn
        rw [hb, he]
        exact dvd_mul_right _ _
      have hsum : (7 : E) ∣ (x : E) + y := by
        simpa using (Int.cast_dvd_cast (α := E) _ _ hs)
      rw [show (x : E) + zeta^(k+1)*y = (x+y) - (1-zeta^(k+1))*y by ring]
      exact dvd_sub ((ramification_dvd hk).trans hsum) (dvd_mul_right _ _)
    · exact one_dvd _
  choose! q hq using hdiv
  have hprod : (∏ k ∈ Finset.range 6, q k) = (b : E)^5 := by
    have hd0 : (d : E) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
    apply mul_left_cancel₀ hd0
    calc
      _ = ∏ k ∈ Finset.range 6, r k * q k := by rw [Finset.prod_mul_distrib, hr]
      _ = (H x y : E) := (Finset.prod_congr rfl fun k hk => (hq k hk).symm).trans
        (conjugate_product x y)
      _ = _ := by rw [hb]; push_cast; rfl
  have hzero : 0 ∈ Finset.range 6 := by decide
  have hA : (x : E) + zeta*y = (if d=7 then 1-zeta else 1)*q 0 := by
    simpa [r] using hq 0 hzero
  have hmul := (Finset.mul_prod_erase _ q hzero).trans hprod
  refine ⟨q 0, ∏ k ∈ (Finset.range 6).erase 0, q k, hA, ?_, hmul⟩
  apply IsCoprime.prod_right
  intro k hk
  apply coprime_conjugates hc h7 hk
  · rw [hA]
    exact dvd_mul_left _ _
  · rw [hq k (Finset.mem_erase.mp hk).2]
    exact dvd_mul_left _ _
  · rw [← hmul]
    exact dvd_mul_right _ _

theorem extraction : PowerExtraction := by
  let := cyclo_domain
  let := cyclo_pid
  intro x y b d hd hc hb h7
  obtain ⟨A,B,ha,hab,h⟩ := separate hd hc hb h7
  obtain ⟨w,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hab h
  refine ⟨u,w,?_⟩
  rw [ha, ← hu]
  ring

end Fermat75
