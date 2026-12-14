import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums.SixthGeneral

namespace GoldbachBurgessPrimePower

open Polynomial

private theorem wronskian_stationary_jet {R : Type*} [CommRing R]
    (f g : R[X]) (x : R) (hf : IsUnit (f.eval x)) (hg : IsUnit (g.eval x))
    (hW : (criticalWronskian f g).eval x = 0)
    (hW' : (criticalWronskian f g).derivative.eval x = 0) :
    ∃ l : R, IsUnit l ∧ f.eval x + l * g.eval x = 0 ∧
      f.derivative.eval x + l * g.derivative.eval x = 0 ∧
      f.derivative.derivative.eval x + l * g.derivative.derivative.eval x = 0 ∧
      (criticalWronskian f g).derivative.derivative.eval x =
        (f.derivative.derivative.derivative.eval x + l * g.derivative.derivative.derivative.eval x) *
          g.eval x := by
  obtain ⟨fu, hfu⟩ := hf
  obtain ⟨gu, hgu⟩ := hg
  let l : R := -(↑(fu * gu⁻¹) : R)
  have hl : IsUnit l := (fu * gu⁻¹).isUnit.neg
  have hval : f.eval x + l * g.eval x = 0 := by
    rw [← hfu, ← hgu]
    simp [l, mul_assoc]
  have hdW : (criticalWronskian f g).derivative =
      f.derivative.derivative * g - g.derivative.derivative * f := by
    simp only [criticalWronskian, derivative_sub, derivative_mul]
    ring
  have hval₁ : f.derivative.eval x + l * g.derivative.eval x = 0 := by
    apply gu.isUnit.mul_right_cancel
    rw [hgu, zero_mul]
    simp only [criticalWronskian, eval_sub, eval_mul] at hW
    linear_combination hW + g.derivative.eval x * hval
  have hval₂ : f.derivative.derivative.eval x + l * g.derivative.derivative.eval x = 0 := by
    apply gu.isUnit.mul_right_cancel
    rw [hgu, zero_mul]
    simp only [hdW, eval_sub, eval_mul] at hW'
    linear_combination hW' + g.derivative.derivative.eval x * hval
  refine ⟨l, hl, hval, hval₁, hval₂, ?_⟩
  simp only [hdW, derivative_sub, derivative_mul, eval_add, eval_sub, eval_mul]
  linear_combination -g.derivative.derivative.eval x * hval₁ +
    g.derivative.eval x * hval₂ - g.derivative.derivative.derivative.eval x * hval

private noncomputable def monicCubicCoeffs {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  X ^ 3 + C a * X ^ 2 + C b * X + C c

private theorem monicCubicCoeffs_eval {R : Type*} [CommRing R] (a b c x : R) :
    (monicCubicCoeffs a b c).eval x = x ^ 3 + a * x ^ 2 + b * x + c := by
  simp [monicCubicCoeffs]

private theorem monicCubicCoeffs_derivative_eval {R : Type*} [CommRing R] (a b c x : R) :
    (monicCubicCoeffs a b c).derivative.eval x = 3 * x ^ 2 + 2 * a * x + b := by
  simp [monicCubicCoeffs, derivative_add, derivative_mul, derivative_pow]
  ring

private theorem monicCubicCoeffs_second_eval {R : Type*} [CommRing R] (a b c x : R) :
    (monicCubicCoeffs a b c).derivative.derivative.eval x = 6 * x + 2 * a := by
  simp [monicCubicCoeffs, derivative_add, derivative_mul, derivative_pow]
  ring

private theorem monicCubicCoeffs_third_eval {R : Type*} [CommRing R] (a b c x : R) :
    (monicCubicCoeffs a b c).derivative.derivative.derivative.eval x = 6 := by
  simp [monicCubicCoeffs, derivative_add, derivative_mul, derivative_pow]
  ring

noncomputable def stationaryQuotient {R : Type*} [CommRing R] (c A E : R) : R[X] :=
  C A * X ^ 3 - C (3 * E) * X ^ 2 + C (3 * c * E) * X - C (c ^ 2 * E)

theorem stationaryQuotient_natDegree_le {R : Type*} [CommRing R] (c A E : R) :
    (stationaryQuotient c A E).natDegree ≤ 3 := by
  unfold stationaryQuotient
  compute_degree

theorem stationaryQuotient_identity {R : Type*} [CommRing R] (c A E t : R) :
    t * (stationaryQuotient c A E).derivative.eval t -
      3 * (stationaryQuotient c A E).eval t = 3 * E * (t - c) ^ 2 := by
  simp [stationaryQuotient, derivative_add, derivative_sub, derivative_mul, derivative_pow]
  ring

/-- The cubic obtained by eliminating one shift from the two stationary congruences. -/
noncomputable def stationaryEliminant {R : Type*} [CommRing R] (c u v e : R) : R[X] :=
  stationaryQuotient c (c ^ 2 - u * c + v) e

theorem stationaryEliminant_natDegree_le {R : Type*} [CommRing R] (c u v e : R) :
    (stationaryEliminant c u v e).natDegree ≤ 3 :=
  stationaryQuotient_natDegree_le c _ e

lemma stationaryEliminant_derivative_identity {R : Type*} [CommRing R] (c u v e x : R) :
    x * (stationaryEliminant c u v e).derivative.eval x - 3 * (stationaryEliminant c u v e).eval x =
      3 * e * (x - c) ^ 2 :=
  stationaryQuotient_identity c _ e x

theorem stationaryEliminant_derivative_isUnit {R : Type*} [CommRing R] {c u v e t : R}
    (hThree : IsUnit (3 : R)) (he : IsUnit e) (ht : IsUnit (t - c))
    (hRoot : (stationaryEliminant c u v e).eval t = 0) :
    IsUnit ((stationaryEliminant c u v e).derivative.eval t) := by
  have h := stationaryEliminant_derivative_identity c u v e t
  rw [hRoot, mul_zero, sub_zero] at h
  exact isUnit_of_mul_isUnit_right (h.symm ▸ (hThree.mul he).mul (ht.pow 2))

/-- Coefficient elimination at a unit stationary point of a ratio of monic cubics. -/
theorem stationaryEliminant_of_wronskian {R : Type*} [CommRing R] (a c u v e t : R) :
    let f : R[X] := X * (X + C a) * (X + C c)
    let g : R[X] := X ^ 3 + C u * X ^ 2 + C v * X + C e
    IsUnit (f.eval (-t)) → IsUnit (g.eval (-t)) →
    (criticalWronskian f g).eval (-t) = 0 → (criticalWronskian f g).derivative.eval (-t) = 0 →
    ∃ l : R, IsUnit l ∧ 2 * l * (e - t ^ 3) = 2 * t ^ 3 ∧
      2 * (a + c + l * u) = 6 * (1 + l) * t ∧ 2 * (stationaryEliminant c u v e).eval t = 0 ∧
      (criticalWronskian f g).derivative.derivative.eval (-t) = 6 * (1 + l) * g.eval (-t) := by
  intro f g hf hg hW hW'
  have hfEq : f = monicCubicCoeffs (a + c) (a * c) 0 := by
    simp [f, monicCubicCoeffs]
    ring
  have hgEq : g = monicCubicCoeffs u v e := rfl
  rw [hfEq] at hf
  rw [hgEq] at hg
  rw [hfEq, hgEq] at hW hW' ⊢
  obtain ⟨l, hl, h₀, h₁, h₂, h₃⟩ := wronskian_stationary_jet _ _ (-t) hf hg hW hW'
  simp only [monicCubicCoeffs_eval, add_zero] at h₀
  simp only [monicCubicCoeffs_derivative_eval] at h₁
  simp only [monicCubicCoeffs_second_eval] at h₂
  have hConstant : 2 * l * (e - t ^ 3) = 2 * t ^ 3 := by
    linear_combination 2 * h₀ + 2 * t * h₁ + t ^ 2 * h₂
  have hLinear : 2 * (a * c + l * v) = 6 * (1 + l) * t ^ 2 := by
    linear_combination 2 * h₁ + 2 * t * h₂
  have hQuadratic : 2 * (a + c + l * u) = 6 * (1 + l) * t := by
    linear_combination h₂
  refine ⟨l, hl, hConstant, hQuadratic, ?_, ?_⟩
  · apply hl.mul_left_cancel
    rw [mul_zero]
    simp only [stationaryEliminant, stationaryQuotient, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linear_combination t ^ 3 * hLinear - t ^ 3 * c * hQuadratic +
      (-3 * t ^ 2 + 3 * c * t - c ^ 2) * hConstant
  · simp only [monicCubicCoeffs_third_eval] at h₃
    rw [h₃]
    ring

theorem stationaryEliminant_eliminated_shift_unique_unscaled {R : Type*} [CommRing R]
    {a a' c u e t t' l l' : R}
    (hd : IsUnit (e - t ^ 3)) (hd' : IsUnit (e - t' ^ 3)) (ht : e * (t - t') = 0)
    (h₀ : l * (e - t ^ 3) = t ^ 3)
    (h₀' : l' * (e - t' ^ 3) = t' ^ 3)
    (h₂ : a + c + l * u = 3 * (1 + l) * t)
    (h₂' : a' + c + l' * u = 3 * (1 + l') * t') : a = a' := by
  have hl : (1 + l) * (e - t ^ 3) = e := by
    linear_combination h₀
  have hl' : (1 + l') * (e - t' ^ 3) = e := by
    linear_combination h₀'
  have hEq : l = l' := by
    apply (hd.mul hd').mul_right_cancel
    linear_combination (e - t' ^ 3) * hl - (e - t ^ 3) * hl' +
      (t ^ 2 + t * t' + t' ^ 2) * ht
  have hprod : (1 + l) * (t - t') = 0 := by
    apply hd.mul_right_cancel
    rw [zero_mul]
    linear_combination (t - t') * hl + ht
  rw [hEq] at h₂ hprod
  linear_combination h₂ - h₂' + 3 * hprod

/-- After the common divisor is removed from the eliminant, its root residue still
fixes the eliminated shift. The hypothesis with `e` expresses this at the original modulus. -/
theorem stationaryEliminant_eliminated_shift_unique {R : Type*} [CommRing R]
    {a a' c u e t t' l l' : R} (hTwo : IsUnit (2 : R))
    (hd : IsUnit (e - t ^ 3)) (hd' : IsUnit (e - t' ^ 3)) (ht : e * (t - t') = 0)
    (h₀ : 2 * l * (e - t ^ 3) = 2 * t ^ 3)
    (h₀' : 2 * l' * (e - t' ^ 3) = 2 * t' ^ 3)
    (h₂ : 2 * (a + c + l * u) = 6 * (1 + l) * t)
    (h₂' : 2 * (a' + c + l' * u) = 6 * (1 + l') * t') : a = a' := by
  refine stationaryEliminant_eliminated_shift_unique_unscaled (c := c) (u := u)
    (l := l) (l' := l') hd hd' ht ?_ ?_ ?_ ?_
  · apply hTwo.mul_left_cancel
    simpa only [mul_assoc] using h₀
  · apply hTwo.mul_left_cancel
    simpa only [mul_assoc] using h₀'
  · apply hTwo.mul_left_cancel
    linear_combination h₂
  · apply hTwo.mul_left_cancel
    linear_combination h₂'

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset
open scoped Classical

/-- CRT expansion into simultaneous restrictions on the six shifts. A local
stratum can use any finite index, including cutoffs for several derivatives. -/
theorem sixth_moment_le_stratified_product {q B : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (Stratum : ℕ → ℕ → Type*) [∀ p k, Fintype (Stratum p k)]
    (weight : ∀ p k, Stratum p k → ℝ)
    (supported : ∀ p k, Stratum p k → (Fin 6 → Fin B) → Prop)
    (hnonneg : ∀ p k s, 0 ≤ weight p k s)
    (hlocal : ∀ p k : ℕ, p.Prime → 0 < k → ∀ [NeZero (p ^ k)]
      (ψ : DirichletCharacter ℂ (p ^ k)), ψ.IsPrimitive → ∀ w,
      ‖tupleCorrelation (r := 3) ψ w‖ ≤ ∑ s, if supported p k s w then weight p k s else 0) :
    (∑ x : ZMod q, ‖∑ b ∈ Icc 1 B, χ (x + (b : ZMod q))‖ ^ 6) ≤
      ∑ s : (∀ p : q.primeFactors, Stratum p (q.factorization p)),
        (∏ p : q.primeFactors, weight p (q.factorization p) (s p)) *
          ((univ : Finset (Fin 6 → Fin B)).filter
            (fun w => ∀ p : q.primeFactors, supported p (q.factorization p) (s p) w)).card := by
  classical
  let localWeight (w : Fin 6 → Fin B) (p k : ℕ) (s : Stratum p k) : ℝ :=
    if supported p k s w then weight p k s else 0
  have hsum := sixth_moment_le_sum_primePower_product χ hχ (fun w p k => ∑ s, localWeight w p k s)
    (fun w p k => sum_nonneg fun s _ => by unfold localWeight; split_ifs <;> simp [hnonneg]) hlocal
  refine hsum.trans (le_of_eq ?_)
  simp_rw [← Finset.prod_coe_sort q.primeFactors, Fintype.prod_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [localWeight, Fintype.prod_ite_zero, ← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- The three terms from simultaneous tuple counting fit the sixth-moment bound. -/
theorem sixth_moment_stratum_term_le {q b weight count localFactor countFactor first second : ℝ}
    (hq : 0 ≤ q) (hb : 0 ≤ b) (hShort : b ^ 6 ≤ q) (hWeight : 0 ≤ weight)
    (hLocalFactor : 0 ≤ localFactor) (hCountFactor : 0 ≤ countFactor)
    (hFirst : 0 < first) (hSecond : 0 < second)
    (hCount : count ≤ countFactor * (b ^ 6 / first + b ^ 5 / second + b ^ 3))
    (h₁ : weight ≤ localFactor * (Real.sqrt q * first))
    (h₂ : weight ≤ localFactor * (q ^ (2 / 3 : ℝ) * second))
    (h₃ : weight ≤ localFactor * q) :
    weight * count ≤ 3 * (localFactor * countFactor) * (q * b ^ 3) := by
  have hCube : b ^ 3 ≤ Real.sqrt q := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg q)).mp
    rw [Real.sq_sqrt hq, ← pow_mul]
    exact hShort
  have hThird : b ^ 2 ≤ q ^ (1 / 3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
    have hPower : (q ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = q := by
      rw [← Real.rpow_mul_natCast hq]
      norm_num
    rw [hPower, ← pow_mul]
    exact hShort
  have h₁' : Real.sqrt q * b ^ 6 ≤ q * b ^ 3 := by
    calc
      Real.sqrt q * b ^ 6 = b ^ 3 * (Real.sqrt q * b ^ 3) := by ring
      _ ≤ b ^ 3 * (Real.sqrt q * Real.sqrt q) := by gcongr
      _ = q * b ^ 3 := by rw [Real.mul_self_sqrt hq, mul_comm]
  have h₂' : q ^ (2 / 3 : ℝ) * b ^ 5 ≤ q * b ^ 3 := by
    calc
      q ^ (2 / 3 : ℝ) * b ^ 5 = b ^ 3 * (q ^ (2 / 3 : ℝ) * b ^ 2) := by ring
      _ ≤ b ^ 3 * (q ^ (2 / 3 : ℝ) * q ^ (1 / 3 : ℝ)) := by gcongr
      _ = q * b ^ 3 := by
        rw [← Real.rpow_add' hq (by norm_num), show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num,
          Real.rpow_one, mul_comm]
  have hFirstTerm : weight * (b ^ 6 / first) ≤ localFactor * (q * b ^ 3) := by
    calc
      _ ≤ (localFactor * (Real.sqrt q * first)) * (b ^ 6 / first) := by gcongr
      _ = localFactor * (Real.sqrt q * b ^ 6) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁' hLocalFactor
  have hSecondTerm : weight * (b ^ 5 / second) ≤ localFactor * (q * b ^ 3) := by
    calc
      _ ≤ (localFactor * (q ^ (2 / 3 : ℝ) * second)) * (b ^ 5 / second) := by gcongr
      _ = localFactor * (q ^ (2 / 3 : ℝ) * b ^ 5) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂' hLocalFactor
  have hThirdTerm : weight * b ^ 3 ≤ localFactor * (q * b ^ 3) := by
    calc
      _ ≤ (localFactor * q) * b ^ 3 := by gcongr
      _ = _ := mul_assoc _ _ _
  calc
    weight * count ≤ weight * (countFactor * (b ^ 6 / first + b ^ 5 / second + b ^ 3)) := by gcongr
    _ = countFactor * (weight * (b ^ 6 / first) + weight * (b ^ 5 / second) + weight * b ^ 3) := by ring
    _ ≤ countFactor * (localFactor * (q * b ^ 3) + localFactor * (q * b ^ 3) + localFactor * (q * b ^ 3)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hFirstTerm hSecondTerm) hThirdTerm) hCountFactor
    _ = _ := by ring

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset

def boundedNonzeroMultiples (B d : ℕ) : Finset ℤ :=
  (Icc (-(B : ℤ)) (B : ℤ)).filter (fun z => z ≠ 0 ∧ (d : ℤ) ∣ z)

private theorem card_boundedNonzeroMultiples_le (B : ℕ) {d : ℕ} (hd : 0 < d) :
    (boundedNonzeroMultiples B d).card ≤ 2 * (B / d) := by
  let target : Finset (Bool × ℕ) := univ ×ˢ Icc 1 (B / d)
  let encode (z : ℤ) := (decide (0 ≤ z), z.natAbs / d)
  have hmap : (boundedNonzeroMultiples B d : Set ℤ).MapsTo encode target := by
    intro z hz
    obtain ⟨hzB, hz0, hzd⟩ := mem_filter.mp hz
    have hzAbs : z.natAbs ≤ B := by
      rw [mem_Icc] at hzB
      omega
    have hdz : d ∣ z.natAbs := Int.natCast_dvd.mp hzd
    have hdle : d ≤ z.natAbs := Nat.le_of_dvd (by omega) hdz
    refine mem_product.mpr ⟨mem_univ _, mem_Icc.mpr ⟨?_, Nat.div_le_div_right hzAbs⟩⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hinj : (boundedNonzeroMultiples B d : Set ℤ).InjOn encode := by
    intro x hx y hy hxy
    have hxd : d ∣ x.natAbs := Int.natCast_dvd.mp (mem_filter.mp hx).2.2
    have hyd : d ∣ y.natAbs := Int.natCast_dvd.mp (mem_filter.mp hy).2.2
    have habs : x.natAbs = y.natAbs := by
      have h := congrArg (fun a : Bool × ℕ => a.2 * d) hxy
      simpa only [encode, Nat.div_mul_cancel hxd, Nat.div_mul_cancel hyd] using h
    have hsign : (0 ≤ x) ↔ (0 ≤ y) := decide_eq_decide.mp (congrArg Prod.fst hxy)
    omega
  have hc := card_le_card_of_injOn encode hmap hinj
  simpa [target] using hc

def boundedNonzeroTripleProducts (B m : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((boundedNonzeroMultiples B 1) ×ˢ (boundedNonzeroMultiples B 1) ×ˢ
    (boundedNonzeroMultiples B 1)).filter (fun a => (m : ℤ) ∣ a.1 * a.2.1 * a.2.2)

private def tripleDivisorPairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (m.divisors ×ˢ m.divisors).filter (fun a => a.1 * a.2 ∣ m)

private def allocatedTripleProducts (B m : ℕ) (d : ℕ × ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (boundedNonzeroMultiples B d.1) ×ˢ (boundedNonzeroMultiples B d.2) ×ˢ
    (boundedNonzeroMultiples B (m / (d.1 * d.2)))

theorem card_boundedNonzeroTripleProducts_mul_le (B : ℕ) {m : ℕ} (hm : 0 < m) :
    m * (boundedNonzeroTripleProducts B m).card ≤
      8 * m.divisors.card ^ 2 * B ^ 3 := by
  classical
  have hsubset : boundedNonzeroTripleProducts B m ⊆
      (tripleDivisorPairs m).biUnion (allocatedTripleProducts B m) := by
    intro z hz
    obtain ⟨hzB, hzD⟩ := mem_filter.mp hz
    obtain ⟨hx, hy, hz⟩ := mem_product.mp hzB
      |>.imp_right (fun h => mem_product.mp h)
    have hD : m ∣ z.1.natAbs * z.2.1.natAbs * z.2.2.natAbs := by
      simpa only [Int.natAbs_mul] using Int.natCast_dvd.mp hzD
    rw [mul_assoc] at hD
    obtain ⟨d, rest, hd, hrest, hmul⟩ := exists_dvd_and_dvd_of_dvd_mul hD
    obtain ⟨e, f, he, hf, hr⟩ := exists_dvd_and_dvd_of_dvd_mul hrest
    have hme : m = d * e * f := by rw [hmul, hr, mul_assoc]
    have hde : d * e ∣ m := ⟨f, hme⟩
    have hdM : d ∣ m := (dvd_mul_right d e).trans hde
    have heM : e ∣ m := (dvd_mul_left e d).trans hde
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdM hm
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos heM hm
    have hquot : m / (d * e) = f := by
      rw [hme, Nat.mul_div_cancel_left _ (Nat.mul_pos hdpos hepos)]
    refine mem_biUnion.mpr ⟨(d, e), mem_filter.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hdM, hm.ne'⟩, Nat.mem_divisors.mpr ⟨heM, hm.ne'⟩⟩, hde⟩, ?_⟩
    refine mem_product.mpr ⟨mem_filter.mpr
      ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1, Int.natCast_dvd.mpr hd⟩, ?_⟩
    exact mem_product.mpr ⟨mem_filter.mpr
      ⟨(mem_filter.mp hy).1, (mem_filter.mp hy).2.1, Int.natCast_dvd.mpr he⟩,
      mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1,
        Int.natCast_dvd.mpr (hquot ▸ hf)⟩⟩
  have hlocal (d : ℕ × ℕ) (hd : d ∈ tripleDivisorPairs m) :
      m * (allocatedTripleProducts B m d).card ≤ 8 * B ^ 3 := by
    obtain ⟨hd, hde⟩ := mem_filter.mp hd
    obtain ⟨hd, he⟩ := mem_product.mp hd
    let f := m / (d.1 * d.2)
    have hdpos := Nat.pos_of_mem_divisors hd
    have hepos := Nat.pos_of_mem_divisors he
    have hme : d.1 * d.2 * f = m := Nat.mul_div_cancel' hde
    have hfpos : 0 < f := by
      apply Nat.pos_of_ne_zero
      intro hz
      simp [hz] at hme
      omega
    have hc₁ := card_boundedNonzeroMultiples_le B hdpos
    have hc₂ := card_boundedNonzeroMultiples_le B hepos
    have hc₃ := card_boundedNonzeroMultiples_le B hfpos
    simp only [allocatedTripleProducts, card_product]
    calc
      _ ≤ m * ((2 * (B / d.1)) * ((2 * (B / d.2)) * (2 * (B / f)))) := by
        exact Nat.mul_le_mul_left m (Nat.mul_le_mul hc₁ (Nat.mul_le_mul hc₂ hc₃))
      _ = 8 * ((B / d.1 * d.1) * (B / d.2 * d.2) * (B / f * f)) := by rw [← hme]; ring
      _ ≤ 8 * B ^ 3 := by
        rw [pow_succ, pow_two]
        exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)) (Nat.div_mul_le_self _ _))
  calc
    _ ≤ m * ((tripleDivisorPairs m).biUnion (allocatedTripleProducts B m)).card :=
      Nat.mul_le_mul_left m (card_le_card hsubset)
    _ ≤ m * ∑ d ∈ tripleDivisorPairs m, (allocatedTripleProducts B m d).card :=
      Nat.mul_le_mul_left m (card_biUnion_le)
    _ = ∑ d ∈ tripleDivisorPairs m, m * (allocatedTripleProducts B m d).card := by
      rw [mul_sum]
    _ ≤ ∑ _ ∈ tripleDivisorPairs m, 8 * B ^ 3 := sum_le_sum hlocal
    _ = (tripleDivisorPairs m).card * (8 * B ^ 3) := by simp
    _ ≤ m.divisors.card ^ 2 * (8 * B ^ 3) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [pow_two, ← card_product]
      exact card_filter_le _ _
    _ = _ := by ring

theorem card_boundedNonzeroTripleProducts_le (B : ℕ) {m : ℕ} (hm : 0 < m) :
    ((boundedNonzeroTripleProducts B m).card : ℝ) ≤
      8 * (m.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 3 / (m : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
  rw [mul_comm]
  exact_mod_cast card_boundedNonzeroTripleProducts_mul_le B hm

def anchoredDifferenceTriples {B : ℕ} (a : Fin B) (m : ℕ) :
    Finset (Fin B × Fin B × Fin B) :=
  univ.filter (fun b => b.1 ≠ a ∧ b.2.1 ≠ a ∧ b.2.2 ≠ a ∧
    (m : ℤ) ∣ ((b.1.val : ℤ) - a.val) * ((b.2.1.val : ℤ) - a.val) *
      ((b.2.2.val : ℤ) - a.val))

theorem card_anchoredDifferenceTriples_le {B m : ℕ} (a : Fin B) (hm : 0 < m) :
    ((anchoredDifferenceTriples a m).card : ℝ) ≤
      8 * (m.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 3 / (m : ℝ) := by
  let diff (b : Fin B) : ℤ := (b.val : ℤ) - a.val
  let encode (b : Fin B × Fin B × Fin B) := (diff b.1, diff b.2.1, diff b.2.2)
  have hdiff (b : Fin B) (hb : b ≠ a) : diff b ∈ boundedNonzeroMultiples B 1 := by
    have hne : b.val ≠ a.val := fun h => hb (Fin.ext h)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_, by simp⟩
    all_goals
      dsimp [diff]
      have ha := a.isLt
      have hb := b.isLt
      omega
  have hmap : (anchoredDifferenceTriples a m : Set (Fin B × Fin B × Fin B)).MapsTo
      encode (boundedNonzeroTripleProducts B m) := by
    intro b hb
    obtain ⟨h₁, h₂, h₃, hd⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hdiff _ h₁,
      mem_product.mpr ⟨hdiff _ h₂, hdiff _ h₃⟩⟩, hd⟩
  have hdiffInj : Function.Injective diff := by
    intro b c h
    apply Fin.ext
    dsimp [diff] at h
    omega
  have hinj : Function.Injective encode := by
    intro b c h
    exact Prod.ext (hdiffInj (congrArg Prod.fst h)) (Prod.ext
      (hdiffInj (congrArg (fun z => z.2.1) h)) (hdiffInj (congrArg (fun z => z.2.2) h)))
  exact (by exact_mod_cast card_le_card_of_injOn encode hmap hinj.injOn :
    ((anchoredDifferenceTriples a m).card : ℝ) ≤ (boundedNonzeroTripleProducts B m).card).trans
      (card_boundedNonzeroTripleProducts_le B hm)

theorem card_fin_zmod_classes_le (B s : ℕ) (a : ZMod s) (T : Finset (ZMod s)) :
    ((univ : Finset (Fin B)).filter (fun b => a + (b.val : ZMod s) ∈ T)).card ≤
      T.card * (B / s + 1) := by
  let source := (univ : Finset (Fin B)).filter (fun b => a + (b.val : ZMod s) ∈ T)
  let target := T ×ˢ range (B / s + 1)
  let encode (b : Fin B) := (a + (b.val : ZMod s), b.val / s)
  have hmap : (source : Set (Fin B)).MapsTo encode target := by
    intro b hb
    exact mem_product.mpr ⟨(mem_filter.mp hb).2,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right b.isLt.le))⟩
  have hinj : Function.Injective encode := by
    intro b c he
    have hmod : b.val % s = c.val % s := by
      apply (ZMod.natCast_eq_natCast_iff' ..).mp
      exact add_left_cancel (congrArg Prod.fst he)
    have hdiv : b.val / s = c.val / s := congrArg Prod.snd he
    apply Fin.ext
    calc
      b.val = b.val % s + s * (b.val / s) := (Nat.mod_add_div _ _).symm
      _ = c.val % s + s * (c.val / s) := by rw [hmod, hdiv]
      _ = c.val := Nat.mod_add_div _ _
  simpa [source, target] using card_le_card_of_injOn encode hmap hinj.injOn

theorem card_fin_intTranslate_zmod_classes_le (B s : ℕ) (a : ℤ) (T : Finset (ZMod s)) :
    ((univ : Finset (Fin B)).filter (fun b => (((a + b.val : ℤ) : ZMod s) ∈ T))).card ≤
      T.card * (B / s + 1) := by
  simpa only [Int.cast_add, Int.cast_natCast] using card_fin_zmod_classes_le B s (a : ZMod s) T

theorem card_fin_zmod_class_le (B s : ℕ) (a c : ZMod s) :
    ((univ : Finset (Fin B)).filter (fun b => a + (b.val : ZMod s) = c)).card ≤ B / s + 1 := by
  simpa only [mem_singleton, card_singleton, one_mul] using
    card_fin_zmod_classes_le B s a {c}

theorem card_fin_zmod_classes_real_le (B : ℕ) {s : ℕ} (hs : 0 < s) (a : ZMod s)
    (T : Finset (ZMod s)) :
    (((univ : Finset (Fin B)).filter (fun b => a + (b.val : ZMod s) ∈ T)).card : ℝ) ≤
      (T.card : ℝ) * (1 + (B : ℝ) / s) := by
  have h := card_fin_zmod_classes_le B s a T
  have hdiv : (↑(B / s) : ℝ) ≤ (B : ℝ) / s := by
    apply (le_div_iff₀ (by exact_mod_cast hs)).mpr
    exact_mod_cast Nat.div_mul_le_self B s
  calc
    _ ≤ (T.card : ℝ) * ((↑(B / s) : ℝ) + 1) := by exact_mod_cast h
    _ ≤ (T.card : ℝ) * ((B : ℝ) / s + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [add_comm ((B : ℝ) / s)]

theorem card_int_Ico_zmod_classes_le (B s : ℕ) (a : ℤ) (T : Finset (ZMod s)) :
    ((Ico a (a + (B : ℤ))).filter (fun b : ℤ => (b : ZMod s) ∈ T)).card ≤
      T.card * (B / s + 1) := by
  by_cases hB : B = 0
  · simp [hB]
  let source := (Ico a (a + (B : ℤ))).filter (fun b : ℤ => (b : ZMod s) ∈ T)
  let target := (univ : Finset (Fin B)).filter (fun b => (((a + b.val : ℤ) : ZMod s) ∈ T))
  have hlim (z : ℤ) (hz : z ∈ source) : (z - a).toNat < B := by
    have hinterval := mem_Ico.mp (mem_filter.mp hz).1
    omega
  let encode (z : ℤ) : Fin B :=
    if h : (z - a).toNat < B then ⟨(z - a).toNat, h⟩ else ⟨0, by omega⟩
  have hshift (z : ℤ) (hz : z ∈ source) : a + ((encode z).val : ℤ) = z := by
    have hlo := (mem_Ico.mp (mem_filter.mp hz).1).1
    dsimp [encode]
    rw [dite_eq_left (hlim z hz)]
    change a + ((z - a).toNat : ℤ) = z
    omega
  have hc : source.card ≤ target.card := by
    apply card_le_card_of_injOn encode
    · intro z hz
      exact mem_filter.mpr ⟨mem_univ _, by rw [hshift z hz]; exact (mem_filter.mp hz).2⟩
    · intro z hz w hw he
      rw [← hshift z hz, ← hshift w hw, he]
  exact hc.trans (card_fin_intTranslate_zmod_classes_le B s a T)

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset

private theorem cubicPhase_digit_factor {R : Type*} [CommRing R]
    (p a b c v z : R) (ha : p * a ^ 2 = 0) (hb : p * b = 0) (hc : p * c = 0) :
    1 + a * (v + p * z) + b * (v + p * z) ^ 2 + c * (v + p * z) ^ 3 =
      (1 + a * v + b * v ^ 2 + c * v ^ 3) * (1 + (p * a) * z) := by
  have h₂ : b * (v + p * z) ^ 2 = b * v ^ 2 := by
    linear_combination (2 * v * z + p * z ^ 2) * hb
  have h₃ : c * (v + p * z) ^ 3 = c * v ^ 3 := by
    linear_combination (3 * v ^ 2 * z + 3 * v * p * z ^ 2 + p ^ 2 * z ^ 3) * hc
  rw [h₂, h₃]
  linear_combination -(v * z) * ha - (a * z * v ^ 2) * hb - (a * z * v ^ 3) * hc

private theorem cubicPhase_geom_fin_of_pow_eq_one {w : ℂ} {n : ℕ} (hw : w ^ n = 1) :
    (∑ j : Fin n, w ^ (j : ℕ)) = if w = 1 then (n : ℂ) else 0 := by
  classical
  by_cases h : w = 1
  · simp [h]
  · rw [ite_eq_right h, Fin.sum_univ_eq_sum_range]
    have he := geom_sum_mul w n
    rw [hw, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

theorem cubicPhase_primePower_inner {p k m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmk : m ≤ k) (hmn : m ≤ n) [NeZero (p ^ (k + m))]
    (χ : DirichletCharacter ℂ (p ^ (k + m))) (hχ : χ.IsPrimitive)
    (a b c d v : ZMod (p ^ (k + m))) (ha : (p : ZMod (p ^ (k + m))) * a ^ 2 = 0)
    (hb : (p : ZMod (p ^ (k + m))) * b = 0) (hc : (p : ZMod (p ^ (k + m))) * c = 0)
    (hd : (p : ZMod (p ^ (k + m))) * a = ((p ^ k : ℕ) : ZMod (p ^ (k + m))) * d) :
    (∑ z : Fin (p ^ n), χ
      (1 + a * (v + (p : ZMod (p ^ (k + m))) * z.val) +
        b * (v + (p : ZMod (p ^ (k + m))) * z.val) ^ 2 +
        c * (v + (p : ZMod (p ^ (k + m))) * z.val) ^ 3)) =
      if p ^ m ∣ d.val then ((p ^ n : ℕ) : ℂ) * χ (1 + a * v + b * v ^ 2 + c * v ^ 3) else 0 := by
  classical
  let R := ZMod (p ^ (k + m))
  let T : R := ((p ^ k : ℕ) : R) * d
  let w := χ (1 + T)
  have hT : T ^ 2 = 0 := by
    dsimp [T]
    rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
    have hj : (((p ^ (k * 2) : ℕ)) : R) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    rw [hj, zero_mul]
  have hw : w ^ (p ^ n) = 1 := by
    dsimp only [w]
    rw [← map_pow, linear_pow_of_square_zero T hT]
    have hzero : T * ((p ^ n : ℕ) : R) = 0 := by
      dsimp only [T, R]
      rw [mul_right_comm, ← Nat.cast_mul, ← pow_add]
      have hj : (((p ^ (k + n) : ℕ)) : R) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.pow_dvd_pow p (by omega)
      rw [hj, zero_mul]
    rw [hzero, add_zero, map_one]
  have hphase : w = 1 ↔ p ^ m ∣ d.val := primitive_sqzero_phase_eq_one_iff hp hm hmk χ hχ d
  have hf (z : Fin (p ^ n)) : χ (1 + a * (v + (p : R) * z.val) +
        b * (v + (p : R) * z.val) ^ 2 + c * (v + (p : R) * z.val) ^ 3) =
      w ^ (z : ℕ) * χ (1 + a * v + b * v ^ 2 + c * v ^ 3) := by
    rw [cubicPhase_digit_factor (p : R) a b c v (z.val : R) ha hb hc, hd, map_mul]
    dsimp only [w, T]
    rw [← map_pow, linear_pow_of_square_zero T hT]
    dsimp only [T]
    exact mul_comm _ _
  simp_rw [hf, ← sum_mul, cubicPhase_geom_fin_of_pow_eq_one hw, hphase]
  split <;> simp

theorem cubicPhase_primePower_filtered_block {p k m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmk : m ≤ k) (hmn : m ≤ n) [NeZero (p ^ (k + m))]
    (χ : DirichletCharacter ℂ (p ^ (k + m))) (hχ : χ.IsPrimitive)
    (a b c d : ZMod (p ^ (k + m))) (ha : (p : ZMod (p ^ (k + m))) * a ^ 2 = 0)
    (hb : (p : ZMod (p ^ (k + m))) * b = 0) (hc : (p : ZMod (p ^ (k + m))) * c = 0)
    (hd : (p : ZMod (p ^ (k + m))) * a = ((p ^ k : ℕ) : ZMod (p ^ (k + m))) * d)
    (P : ℕ → Prop) [DecidablePred P] :
    let f := fun y : ℕ => χ (1 + a * y + b * (y : ZMod (p ^ (k + m))) ^ 2 +
      c * (y : ZMod (p ^ (k + m))) ^ 3)
    (∑ y : Fin (p ^ (n + 1)), if P (y.val % p) then f y.val else 0) =
      if p ^ m ∣ d.val then ((p ^ n : ℕ) : ℂ) *
        ∑ v : Fin p, if P v.val then f v.val else 0
      else 0 := by
  intro f
  let F := fun y : ℕ => if P (y % p) then f y else 0
  change (∑ y : Fin (p ^ (n + 1)), F y.val) = _
  rw [sum_fin_digits_of_eq (pow_succ p n) F]
  have hinner (v : Fin p) :
      (∑ z : Fin (p ^ n), F (v.val + p * z.val)) =
        if p ^ m ∣ d.val then ((p ^ n : ℕ) : ℂ) * (if P v.val then f v.val else 0) else 0 := by
    simp only [F, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt v.isLt]
    by_cases hv : P v.val
    · simp only [hv, ite_true, f, Nat.cast_add, Nat.cast_mul]
      exact cubicPhase_primePower_inner hp hm hmk hmn χ hχ a b c d _ ha hb hc hd
    · simp [hv]
  simp_rw [hinner]
  split <;> simp [mul_sum]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

theorem eval_shift_digit_affine_dvd_iff {p k j : ℕ} (hp : p.Prime) (hj : 0 < j) (hjk : j + 1 ≤ k)
    [NeZero (p ^ k)] (W : (ZMod (p ^ k))[X]) (x y d : ZMod (p ^ k))
    (hd : W.eval x = ((p ^ j : ℕ) : ZMod (p ^ k)) * d) :
    p ^ (j + 1) ∣ (W.eval (x + ((p ^ j : ℕ) : ZMod (p ^ k)) * y)).val ↔
      p ∣ (d + W.derivative.eval x * y).val := by
  let R := ZMod (p ^ k)
  let S := ZMod (p ^ (j + 1))
  let D : p ^ (j + 1) ∣ p ^ k := Nat.pow_dvd_pow p hjk
  let E : R →+* S := ZMod.castHom D S
  have hnil : (E ((p ^ j : ℕ) : R) * E y) ^ 2 = 0 := by
    rw [mul_pow, map_natCast, ← Nat.cast_pow, ← pow_mul]
    have hz : ((p ^ (j * 2) : ℕ) : S) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    rw [hz, zero_mul]
  change p ^ (j + 1) ∣ (W.eval (x + ((p ^ j : ℕ) : R) * y)).val ↔ _
  rw [← zmod_castHom_eq_zero_iff_dvd_val D]
  change E (W.eval (x + ((p ^ j : ℕ) : R) * y)) = 0 ↔ _
  have he : E (W.eval (x + ((p ^ j : ℕ) : R) * y)) =
      E (((p ^ j : ℕ) : R) * (d + W.derivative.eval x * y)) := by
    conv_lhs =>
      rw [← Polynomial.eval_map_apply, map_add, map_mul, Polynomial.eval_add_of_sq_eq_zero _ _ _ hnil,
        Polynomial.eval_map_apply, derivative_map, Polynomial.eval_map_apply]
    rw [hd]
    simp only [map_add, map_mul]
    ring
  rw [he]
  conv_lhs =>
    rw [← ZMod.natCast_zmod_val (d + W.derivative.eval x * y), ← Nat.cast_mul, map_natCast,
      ZMod.natCast_eq_zero_iff, pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)]

theorem linearPhase_primePower_sum {p k m n : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmk : m ≤ k) (hmn : m ≤ n) [NeZero (p ^ (k + m))]
    (χ : DirichletCharacter ℂ (p ^ (k + m))) (hχ : χ.IsPrimitive)
    (d : ZMod (p ^ (k + m))) :
    (∑ y : Fin (p ^ n), χ (1 + ((p ^ k : ℕ) : ZMod (p ^ (k + m))) * d * y.val)) =
      if p ^ m ∣ d.val then ((p ^ n : ℕ) : ℂ) else 0 := by
  classical
  let R := ZMod (p ^ (k + m))
  let T : R := ((p ^ k : ℕ) : R) * d
  let w := χ (1 + T)
  have hT : T ^ 2 = 0 := by
    dsimp [T]
    rw [mul_pow, ← Nat.cast_pow, ← pow_mul]
    have hj : (((p ^ (k * 2) : ℕ)) : R) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.pow_dvd_pow p (by omega)
    rw [hj, zero_mul]
  have hw : w ^ (p ^ n) = 1 := by
    dsimp only [w]
    rw [← map_pow, linear_pow_of_square_zero T hT]
    have hzero : T * ((p ^ n : ℕ) : R) = 0 := by
      dsimp only [T, R]
      rw [mul_right_comm, ← Nat.cast_mul, ← pow_add]
      have hj : (((p ^ (k + n) : ℕ)) : R) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        exact Nat.pow_dvd_pow p (by omega)
      rw [hj, zero_mul]
    rw [hzero, add_zero, map_one]
  change (∑ y : Fin (p ^ n), χ (1 + T * y.val)) = _
  have hy (y : Fin (p ^ n)) : χ (1 + T * y.val) = w ^ (y : ℕ) := by
    rw [← linear_pow_of_square_zero T hT, map_pow]
  simp_rw [hy]
  have hphase : w = 1 ↔ p ^ m ∣ d.val := primitive_sqzero_phase_eq_one_iff hp hm hmk χ hχ d
  by_cases h : w = 1
  · simp [h, hphase.mp h]
  · rw [ite_eq_right (mt hphase.mpr h), Fin.sum_univ_eq_sum_range]
    have he := geom_sum_mul w (p ^ n)
    rw [hw, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr h)

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial
open scoped Classical

theorem norm_sum_of_bounded_derivative_root_reduction {p k h e : ℕ} [Fact p.Prime] [NeZero (p ^ k)]
    (hk : h ≤ k) (he : e < h) (P : ℤ[X])
    (f : ZMod (p ^ k) → ℂ) (support : ZMod (p ^ k) → Prop)
    (M : ℝ) (hM : 0 ≤ M) (hNorm : ∀ x, support x → ‖f x‖ ≤ M)
    (hSupport : ∀ x, support x →
      (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧ ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ)) :
    ‖∑ x : ZMod (p ^ k), if support x then f x else 0‖ ≤
      M * ((p : ℝ) ^ (k - (h - e)) * P.natDegree) := by
  classical
  let : NeZero (p ^ (h - e)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨roots, hcard, hcover⟩ := PetrowRootPacking.derivative_root_reduction (p := p) h e he P
  have hbound (x : ZMod (p ^ k)) : ‖if support x then f x else 0‖ ≤
      M * (if (x.val : ZMod (p ^ (h - e))) ∈ roots then (1 : ℝ) else 0) := by
    by_cases hx : support x
    · obtain ⟨hval, hder⟩ := hSupport x hx
      have hmem := hcover (x.val : ℤ) hval hder
      rw [Int.cast_natCast] at hmem
      simpa only [hx, hmem, ite_true, mul_one] using hNorm x hx
    · simp only [hx, ite_false, norm_zero]
      split <;> simp [hM]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hbound x).trans ?_)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hM
  rw [← cube_fin_sum (p ^ k)]
  have hfactor : p ^ k = p ^ (h - e) * p ^ (k - (h - e)) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : h - e ≤ k)]
  have hval (x : Fin (p ^ k)) : ((x.val : ℕ) : ZMod (p ^ k)).val = x.val :=
    ZMod.val_natCast_of_lt x.isLt
  simp_rw [hval, sum_fiber_natCast hfactor roots, Nat.cast_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

theorem norm_sum_digits_of_bounded_derivative_root_reduction {p k r h e : ℕ}
    [Fact p.Prime] [NeZero (p ^ k)] (hk : h ≤ k) (he : e < h) (P : ℤ[X])
    (F : ℕ → ℂ) (support : ℕ → Prop) (M : ℝ) (hM : 0 ≤ M)
    (hNorm : ∀ x : Fin (p ^ k), support x.val →
      ‖∑ y : Fin (p ^ r), F (x.val + p ^ k * y.val)‖ ≤ M)
    (hZero : ∀ x : Fin (p ^ k), ¬ support x.val →
      (∑ y : Fin (p ^ r), F (x.val + p ^ k * y.val)) = 0)
    (hSupport : ∀ x : Fin (p ^ k), support x.val →
      (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧ ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ)) :
    ‖∑ z : Fin (p ^ (r + k)), F z.val‖ ≤ M * ((p : ℝ) ^ (k - (h - e)) * P.natDegree) := by
  classical
  let f (x : ZMod (p ^ k)) := ∑ y : Fin (p ^ r), F (x.val + p ^ k * y.val)
  have heq :
      (∑ x : Fin (p ^ k), ∑ y : Fin (p ^ r), F (x.val + p ^ k * y.val)) =
        ∑ x : ZMod (p ^ k), if support x.val then f x else 0 := by
    rw [← cube_fin_sum (p ^ k)]
    apply sum_congr rfl
    intro x _
    have hval : ((x.val : ℕ) : ZMod (p ^ k)).val = x.val := ZMod.val_natCast_of_lt x.isLt
    change (∑ y : Fin (p ^ r), F (x.val + p ^ k * y.val)) =
      if support ((x.val : ℕ) : ZMod (p ^ k)).val then
        (∑ y : Fin (p ^ r), F (((x.val : ℕ) : ZMod (p ^ k)).val + p ^ k * y.val)) else 0
    rw [hval]
    by_cases hx : support x.val
    · simp [hx]
    · simp [hx, hZero x hx]
  rw [sum_fin_digits_of_eq (pow_add p r k) F, heq]
  apply norm_sum_of_bounded_derivative_root_reduction hk he P f (fun x => support x.val) M hM
  · intro x hx
    exact hNorm ⟨x.val, ZMod.val_lt x⟩ hx
  · intro x hx
    exact hSupport ⟨x.val, ZMod.val_lt x⟩ hx

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

set_option maxHeartbeats 800000 in
theorem stationaryEliminant_divide_gcd {s : ℕ} (hs : 0 < s) (c u v e t : ℤ)
    (ht : IsUnit (t : ZMod s)) (hroot : (s : ℤ) ∣ (stationaryEliminant c u v e).eval t) :
    let g := s.gcd e.natAbs
    ∃ A E : ℤ,
      c ^ 2 - u * c + v = (g : ℤ) * A ∧ e = (g : ℤ) * E ∧
      (s / g).Coprime E.natAbs ∧
      stationaryEliminant c u v e = C (g : ℤ) * stationaryQuotient c A E := by
  let g := s.gcd e.natAbs
  change ∃ A E : ℤ, c ^ 2 - u * c + v = (g : ℤ) * A ∧ e = (g : ℤ) * E ∧
    (s / g).Coprime E.natAbs ∧
    stationaryEliminant c u v e = C (g : ℤ) * stationaryQuotient c A E
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hge : g ∣ e.natAbs := Nat.gcd_dvd_right _ _
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hs
  have hged : (g : ℤ) ∣ e := Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 hge)
  have hd : (g : ℤ) ∣ (stationaryEliminant c u v e).eval t :=
    (Int.natCast_dvd_natCast.2 hgs).trans hroot
  have ht' : IsUnit (t : ZMod g) := by
    simpa using ht.map (ZMod.castHom hgs (ZMod g))
  have he0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hged
  have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  have hlead : ((c ^ 2 - u * c + v : ℤ) : ZMod g) * (t : ZMod g) ^ 3 = 0 := by
    simpa [stationaryEliminant, stationaryQuotient, he0] using hv
  have hlead0 : ((c ^ 2 - u * c + v : ℤ) : ZMod g) = 0 := by
    apply (ht'.pow 3).mul_right_cancel
    simpa only [zero_mul] using hlead
  obtain ⟨A, hA⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hlead0
  obtain ⟨E, hE⟩ := hged
  refine ⟨A, E, hA, hE, ?_, ?_⟩
  · have hEn : E.natAbs = e.natAbs / g := by
      apply Nat.eq_div_of_mul_eq_right hg.ne'
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hE.symm
    rw [hEn]
    exact Nat.coprime_div_gcd_div_gcd hg
  · unfold stationaryEliminant stationaryQuotient
    rw [hA, hE]
    simp only [map_mul]
    ring

theorem stationaryQuotient_dvd_of_eliminant {s : ℕ} (hs : 0 < s) {c u v e A E t : ℤ}
    (hfactor : stationaryEliminant c u v e =
      C (↑(s.gcd e.natAbs) : ℤ) * stationaryQuotient c A E)
    (hroot : (s : ℤ) ∣ (stationaryEliminant c u v e).eval t) :
    ((s / s.gcd e.natAbs : ℕ) : ℤ) ∣ (stationaryQuotient c A E).eval t := by
  let g := s.gcd e.natAbs
  have hg : (g : ℤ) ≠ 0 := by exact_mod_cast (Nat.gcd_pos_of_pos_left e.natAbs hs).ne'
  have hsv : (s : ℤ) = (g : ℤ) * ((s / g : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_left s e.natAbs)).symm
  change ((s / g : ℕ) : ℤ) ∣ _
  rw [hfactor, eval_mul, eval_C, hsv, mul_dvd_mul_iff_left hg] at hroot
  exact hroot

set_option maxHeartbeats 650000 in
theorem stationaryQuotient_derivative_not_dvd {p : ℕ} [Fact p.Prime] (hp3 : p ≠ 3)
    {c A E t : ℤ} (hE : p.Coprime E.natAbs) (ht : ¬ (p : ℤ) ∣ t - c)
    (hroot : (p : ℤ) ∣ (stationaryQuotient c A E).eval t) :
    ¬ (p : ℤ) ∣ (stationaryQuotient c A E).derivative.eval t := by
  intro hb
  have hfactor : (p : ℤ) ∣ 3 * E * (t - c) ^ 2 := by
    rw [← stationaryQuotient_identity c A E t]
    exact dvd_sub (dvd_mul_of_dvd_right hb _) (dvd_mul_of_dvd_right hroot _)
  have hne3 : (3 : ZMod p) ≠ 0 := by
    norm_cast
    intro h
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).1 (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h3
    · exact (Fact.out : p.Prime).ne_one h1
    · exact hp3 h3
  have hneE : (E : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.1 hE)
      (Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hd))
  have hneT : ((t - c : ℤ) : ZMod p) ≠ 0 := fun h =>
    ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hfactor
  exact mul_ne_zero (mul_ne_zero hne3 hneE) (pow_ne_zero 2 hneT) (by simpa only
    [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hz)

set_option maxHeartbeats 1000000 in
theorem stationaryEliminant_gcd_primePower_roots {s p n : ℕ} [Fact p.Prime]
    (hs : 0 < s) (hp3 : p ≠ 3) (hn : 0 < n) (c u v e : ℤ)
    (hpn : p ^ n ∣ s / s.gcd e.natAbs) :
    ∃ R : Finset (ZMod (p ^ n)), R.card ≤ 3 ∧
      ∀ t : ℤ, IsUnit (t : ZMod s) → (s : ℤ) ∣ (stationaryEliminant c u v e).eval t →
        ¬ (p : ℤ) ∣ t - c → (t : ZMod (p ^ n)) ∈ R := by
  classical
  by_cases hr : ∃ t : ℤ, IsUnit (t : ZMod s) ∧ (s : ℤ) ∣ (stationaryEliminant c u v e).eval t
  · obtain ⟨t, ht, htroot⟩ := hr
    obtain ⟨A, E, _, _, hcop, hfactor⟩ := stationaryEliminant_divide_gcd hs c u v e t ht htroot
    obtain ⟨R, hR, hRroot⟩ := PetrowRootPacking.derivative_root_reduction (p := p)
      n 0 hn (stationaryQuotient c A E)
    simp only [Nat.sub_zero] at R hR hRroot
    refine ⟨R, hR.trans (stationaryQuotient_natDegree_le c A E), ?_⟩
    intro b _ hb hbc
    have hbroot := stationaryQuotient_dvd_of_eliminant hs hfactor hb
    have hpdv : p ∣ p ^ n := by
      simpa only [pow_one] using (pow_dvd_pow p (show 1 ≤ n by omega))
    have hpE : p.Coprime E.natAbs := hcop.coprime_dvd_left (hpdv.trans hpn)
    have hbr' : (p : ℤ) ^ n ∣ (stationaryQuotient c A E).eval b := by
      exact (by exact_mod_cast hpn :
        (p : ℤ) ^ n ∣ ((s / s.gcd e.natAbs : ℕ) : ℤ)).trans hbroot
    have hpdv' : (p : ℤ) ∣ (p : ℤ) ^ n := by exact_mod_cast hpdv
    have hderiv := stationaryQuotient_derivative_not_dvd hp3 hpE hbc (hpdv'.trans hbr')
    exact hRroot b hbr' (by simpa using hderiv)
  · refine ⟨∅, by simp, ?_⟩
    intro b hb hbr _
    exact (hr ⟨b, hb, hbr⟩).elim

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

private theorem stationaryQuotient_derivative_not_nine_dvd {c A E t : ℤ}
    (hE : (3 : ℕ).Coprime E.natAbs) (ht : ¬ (3 : ℤ) ∣ t - c)
    (hroot : (3 : ℤ) ∣ (stationaryQuotient c A E).eval t) :
    ¬ (9 : ℤ) ∣ (stationaryQuotient c A E).derivative.eval t := by
  intro hder
  have h₁ : (9 : ℤ) ∣ t * (stationaryQuotient c A E).derivative.eval t :=
    dvd_mul_of_dvd_right hder _
  have h₂ : (9 : ℤ) ∣ 3 * (stationaryQuotient c A E).eval t := by
    exact mul_dvd_mul_left 3 hroot
  have hd := dvd_sub h₁ h₂
  rw [stationaryQuotient_identity, mul_assoc] at hd
  have hd' : (3 : ℤ) ∣ E * (t - c) ^ 2 := by
    have h : (3 : ℤ) * 3 ∣ 3 * (E * (t - c) ^ 2) := by
      simpa only [mul_assoc, show (3 : ℤ) * 3 = 9 by decide] using hd
    exact (mul_dvd_mul_iff_left (show (3 : ℤ) ≠ 0 by decide)).mp h
  have hE' : (E : ZMod 3) ≠ 0 := by
    intro h
    have hdE := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h
    exact (Nat.prime_three.coprime_iff_not_dvd.1 hE)
      (Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hdE))
  have ht' : ((t - c : ℤ) : ZMod 3) ≠ 0 := fun h =>
    ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd'
  exact mul_ne_zero hE' (pow_ne_zero 2 ht') (by simpa only [Int.cast_mul, Int.cast_pow] using hzero)

/-- The factor of three in the eliminant identity costs at most one digit. -/
theorem stationaryEliminant_gcd_threePower_roots {s n : ℕ}
    (hs : 0 < s) (hn : 0 < n) (c u v e : ℤ)
    (hpn : 3 ^ n ∣ s / s.gcd e.natAbs) :
    ∃ R : Finset (ZMod (3 ^ n)), R.card ≤ 9 ∧
      ∀ t : ℤ, IsUnit (t : ZMod s) → (s : ℤ) ∣ (stationaryEliminant c u v e).eval t →
        ¬ (3 : ℤ) ∣ t - c → (t : ZMod (3 ^ n)) ∈ R := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  by_cases hn₁ : n = 1
  · subst n
    exact ⟨univ, by simp, fun _ _ _ _ => mem_univ _⟩
  by_cases hr : ∃ t : ℤ, IsUnit (t : ZMod s) ∧ (s : ℤ) ∣ (stationaryEliminant c u v e).eval t
  · obtain ⟨t, ht, htroot⟩ := hr
    obtain ⟨A, E, _, _, hcop, hfactor⟩ := stationaryEliminant_divide_gcd hs c u v e t ht htroot
    obtain ⟨R, hR, hRroot⟩ := PetrowRootPacking.derivative_root_reduction (p := 3)
      n 1 (by omega) (stationaryQuotient c A E)
    let T : Finset (ZMod (3 ^ n)) := univ.filter (fun z => (z.val : ZMod (3 ^ (n - 1))) ∈ R)
    have hMod : 3 ^ n = 3 ^ (n - 1) * 3 := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hCard : (T.card : ℝ) = 3 * (R.card : ℝ) := by
      calc
        (T.card : ℝ) = ∑ z : ZMod (3 ^ n),
            if (z.val : ZMod (3 ^ (n - 1))) ∈ R then (1 : ℝ) else 0 := by
          rw [← sum_filter]
          simp [T]
        _ = ∑ z : Fin (3 ^ n), if (z.val : ZMod (3 ^ (n - 1))) ∈ R then (1 : ℝ) else 0 := by
          rw [← cube_fin_sum (3 ^ n)]
          simp only [ZMod.val_natCast_of_lt (Fin.isLt _)]
        _ = _ := by simpa using sum_fiber_natCast hMod R
    refine ⟨T, ?_, ?_⟩
    · have hR₁ : (R.card : ℝ) ≤ 3 := by exact_mod_cast hR.trans (stationaryQuotient_natDegree_le c A E)
      exact_mod_cast (show (T.card : ℝ) ≤ 9 by linarith)
    · intro y _ hy hyc
      have hyr : (3 : ℤ) ^ n ∣ (stationaryQuotient c A E).eval y :=
        (by exact_mod_cast hpn : (3 : ℤ) ^ n ∣ ((s / s.gcd e.natAbs : ℕ) : ℤ)).trans
          (stationaryQuotient_dvd_of_eliminant hs hfactor hy)
      have hThreeDvd : 3 ∣ (3 : ℕ) ^ n := dvd_pow_self _ hn.ne'
      have hThreeDvd' : (3 : ℤ) ∣ (3 : ℤ) ^ n := by exact_mod_cast hThreeDvd
      have hderiv := stationaryQuotient_derivative_not_nine_dvd
        (hcop.coprime_dvd_left (hThreeDvd.trans hpn)) hyc (hThreeDvd'.trans hyr)
      have hyR := hRroot y hyr (by simpa using hderiv)
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hcast := ZMod.castHom (pow_dvd_pow (3 : ℕ) (Nat.sub_le n 1)) (ZMod (3 ^ (n - 1)))
      have hEq : (((y : ZMod (3 ^ n)).val : ℕ) : ZMod (3 ^ (n - 1))) = (y : ZMod (3 ^ (n - 1))) := by
        simpa only [map_natCast, map_intCast] using congrArg hcast (ZMod.natCast_zmod_val (y : ZMod (3 ^ n)))
      exact hEq.symm ▸ hyR
  · refine ⟨∅, by simp, ?_⟩
    intro t ht hroot _
    exact (hr ⟨t, ht, hroot⟩).elim

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset

/-- A common integer constraint supported on local residue sets is supported on
at most the product of their cardinality bounds modulo the full modulus. -/
theorem residue_cover_of_primePower {m : ℕ} [NeZero m] (condition : ℤ → Prop)
    (limit : ℕ → ℕ → ℕ)
    (hLocal : ∀ p k : ℕ, p.Prime → 0 < k → p ^ k ∣ m →
      ∃ T : Finset (ZMod (p ^ k)), T.card ≤ limit p k ∧
        ∀ x : ℤ, condition x → (x : ZMod (p ^ k)) ∈ T) :
    ∃ T : Finset (ZMod m), T.card ≤ ∏ p ∈ m.primeFactors, limit p (m.factorization p) ∧
      ∀ x : ℤ, condition x → (x : ZMod m) ∈ T := by
  classical
  revert ‹NeZero m› hLocal
  refine @Nat.recOnPosPrimePosCoprime
    (fun m => ∀ [NeZero m], (∀ p k : ℕ, p.Prime → 0 < k → p ^ k ∣ m →
      ∃ T : Finset (ZMod (p ^ k)), T.card ≤ limit p k ∧
        ∀ x : ℤ, condition x → (x : ZMod (p ^ k)) ∈ T) →
      ∃ T : Finset (ZMod m), T.card ≤ ∏ p ∈ m.primeFactors, limit p (m.factorization p) ∧
        ∀ x : ℤ, condition x → (x : ZMod m) ∈ T) ?_ ?_ ?_ ?_ m
  · intro p k hp hk _ hlocal
    rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors, prod_singleton, Nat.factorization_pow_self hp]
    exact hlocal p k hp hk (dvd_refl _)
  · intro hzero _
    exact (NeZero.ne (0 : ℕ) rfl).elim
  · intro _ _
    exact ⟨univ, by simp, fun _ _ => mem_univ _⟩
  · intro a b ha hb hcop ha_ind hb_ind _ hlocal
    let : NeZero a := ⟨by omega⟩
    let : NeZero b := ⟨by omega⟩
    obtain ⟨A, hA, hcoverA⟩ := ha_ind (fun p k hp hk hd => hlocal p k hp hk (dvd_mul_of_dvd_left hd b))
    obtain ⟨B, hB, hcoverB⟩ := hb_ind (fun p k hp hk hd => hlocal p k hp hk (dvd_mul_of_dvd_right hd a))
    let crt := ZMod.chineseRemainder hcop
    refine ⟨(A ×ˢ B).map crt.symm.toEquiv.toEmbedding, ?_, ?_⟩
    · rw [card_map, card_product, ← Nat.prod_factorization_eq_prod_primeFactors,
        Nat.factorization_mul_of_coprime hcop,
        Finsupp.prod_add_index_of_disjoint (f1 := a.factorization) (f2 := b.factorization)
          hcop.disjoint_primeFactors limit]
      exact Nat.mul_le_mul hA hB
    · intro x hx
      apply mem_map.mpr
      refine ⟨((x : ZMod a), (x : ZMod b)), mem_product.mpr ⟨hcoverA x hx, hcoverB x hx⟩, ?_⟩
      change crt.symm ((x : ZMod a), (x : ZMod b)) = (x : ZMod (a * b))
      change crt.symm (x : ZMod a × ZMod b) = (x : ZMod (a * b))
      rw [map_intCast]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset

/-- Admissible stationary points lie in at most nine residue classes per prime factor
of the modulus left after removing the common divisor. -/
theorem stationaryEliminant_gcd_residue_cover {s : ℕ} (hs : 0 < s) (c u v e : ℤ) :
    let m := s / s.gcd e.natAbs
    ∃ T : Finset (ZMod m), T.card ≤ 9 ^ m.primeFactors.card ∧
      ∀ t : ℤ, IsUnit (t : ZMod s) → (s : ℤ) ∣ (stationaryEliminant c u v e).eval t →
        IsUnit ((t - c : ℤ) : ZMod m) → (t : ZMod m) ∈ T := by
  intro m
  have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hs (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hs)
  let : NeZero m := ⟨hm.ne'⟩
  let admissible (t : ℤ) : Prop := IsUnit (t : ZMod s) ∧ (s : ℤ) ∣ (stationaryEliminant c u v e).eval t ∧
    IsUnit ((t - c : ℤ) : ZMod m)
  have hLocal (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (hd : p ^ k ∣ m) :
      ∃ roots : Finset (ZMod (p ^ k)), roots.card ≤ 9 ∧ ∀ t : ℤ, admissible t → (t : ZMod (p ^ k)) ∈ roots := by
    let : Fact p.Prime := ⟨hp⟩
    have hpd : p ∣ m := (dvd_pow_self p hk.ne').trans hd
    have htc (t : ℤ) (ht : admissible t) : ¬ (p : ℤ) ∣ t - c := by
      have h := ht.2.2.map (ZMod.castHom hpd (ZMod p))
      rw [map_intCast] at h
      exact fun hz => h.ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hz)
    by_cases hp3 : p = 3
    · subst p
      obtain ⟨T, hT, hcover⟩ := stationaryEliminant_gcd_threePower_roots hs hk c u v e hd
      exact ⟨T, hT, fun t ht => hcover t ht.1 ht.2.1 (htc t ht)⟩
    · obtain ⟨T, hT, hcover⟩ := stationaryEliminant_gcd_primePower_roots hs hp3 hk c u v e hd
      exact ⟨T, hT.trans (by decide), fun t ht => hcover t ht.1 ht.2.1 (htc t ht)⟩
  obtain ⟨T, hT, hcover⟩ := residue_cover_of_primePower admissible (fun _ _ => 9) hLocal
  refine ⟨T, ?_, fun t ht hr hc => hcover t ⟨ht, hr, hc⟩⟩
  simpa only [prod_const] using hT

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

theorem stationaryEliminant_eliminated_shift_cover_unscaled {s : ℕ} (hs : 0 < s)
    (c u v e : ℤ) :
    ∃ T : Finset (ZMod s), T.card ≤ 9 ^ (s / s.gcd e.natAbs).primeFactors.card ∧
      ∀ (a : ZMod s) (t : ℤ) (l : ZMod s),
        IsUnit (t : ZMod s) → IsUnit ((t - c : ℤ) : ZMod s) →
        (s : ℤ) ∣ (stationaryEliminant c u v e).eval t →
        l * ((e : ZMod s) - (t : ZMod s) ^ 3) = (t : ZMod s) ^ 3 →
        a + (c : ZMod s) + l * (u : ZMod s) = 3 * (1 + l) * (t : ZMod s) → a ∈ T := by
  classical
  let : NeZero s := ⟨hs.ne'⟩
  let g := s.gcd e.natAbs
  let m := s / g
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hms : m ∣ s := Nat.div_dvd_of_dvd hgs
  obtain ⟨R, hR, hcover⟩ := stationaryEliminant_gcd_residue_cover hs c u v e
  let conditions (a : ZMod s) (t : ℤ) (l : ZMod s) : Prop :=
    IsUnit (t : ZMod s) ∧ IsUnit ((t - c : ℤ) : ZMod s) ∧
      (s : ℤ) ∣ (stationaryEliminant c u v e).eval t ∧
      l * ((e : ZMod s) - (t : ZMod s) ^ 3) = (t : ZMod s) ^ 3 ∧
      a + (c : ZMod s) + l * (u : ZMod s) = 3 * (1 + l) * (t : ZMod s)
  let supported (a : ZMod s) : Prop := ∃ t l, conditions a t l
  let T := (univ : Finset (ZMod s)).filter supported
  let enc (a : ZMod s) : ZMod m := if h : supported a then (h.choose : ZMod m) else 0
  have hs_map : (T : Set (ZMod s)).MapsTo enc R := by
    intro a ha
    change enc a ∈ R
    have h := (mem_filter.mp ha).2
    have ht := h.choose_spec.choose_spec
    have hc := ht.2.1.map (ZMod.castHom hms (ZMod m))
    rw [map_intCast] at hc
    simpa only [enc, dite_eq_left h] using hcover h.choose ht.1 ht.2.2.1 hc
  have hInject : (T : Set (ZMod s)).InjOn enc := by
    intro a ha b hb hab
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    let t : ℤ := ha'.choose
    let t' : ℤ := hb'.choose
    let l : ZMod s := ha'.choose_spec.choose
    let l' : ZMod s := hb'.choose_spec.choose
    have hA : conditions a t l := ha'.choose_spec.choose_spec
    have hB : conditions b t' l' := hb'.choose_spec.choose_spec
    have htEq : (t : ZMod m) = (t' : ZMod m) := by
      simpa only [enc, dite_eq_left ha', dite_eq_left hb'] using hab
    have hdiff := (ZMod.intCast_eq_intCast_iff_dvd_sub t' t m).mp htEq.symm
    have he : (g : ℤ) ∣ e := Int.dvd_natAbs.1 (Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right _ _))
    have hsEq : (s : ℤ) = (g : ℤ) * (m : ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgs).symm
    have hDiv : (s : ℤ) ∣ e * (t - t') := by
      rw [hsEq]
      exact mul_dvd_mul he hdiff
    have hZero : (e : ZMod s) * ((t : ZMod s) - (t' : ZMod s)) = 0 := by
      simpa only [Int.cast_mul, Int.cast_sub] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hDiv
    have hDen {x : ℤ} {z : ZMod s} (hx : IsUnit (x : ZMod s))
        (h : z * ((e : ZMod s) - (x : ZMod s) ^ 3) = (x : ZMod s) ^ 3) :
        IsUnit ((e : ZMod s) - (x : ZMod s) ^ 3) := by
      exact isUnit_of_mul_isUnit_right (h.symm ▸ hx.pow 3)
    exact stationaryEliminant_eliminated_shift_unique_unscaled (hDen hA.1 hA.2.2.2.1)
      (hDen hB.1 hB.2.2.2.1) hZero hA.2.2.2.1 hB.2.2.2.1 hA.2.2.2.2 hB.2.2.2.2
  refine ⟨T, (card_le_card_of_injOn enc hs_map hInject).trans hR, ?_⟩
  intro a t l ht hc hr h₀ h₂
  exact mem_filter.mpr ⟨mem_univ _, ⟨t, l, ht, hc, hr, h₀, h₂⟩⟩

/-- Fixing the four other differences leaves finitely many possible congruence
classes for the eliminated shift, uniformly over the eliminated variable. -/
theorem stationaryEliminant_eliminated_shift_cover {s : ℕ} (hs : 0 < s) (hTwo : IsUnit (2 : ZMod s))
    (c u v e : ℤ) :
    ∃ T : Finset (ZMod s), T.card ≤ 9 ^ (s / s.gcd e.natAbs).primeFactors.card ∧
      ∀ (a : ZMod s) (t : ℤ) (l : ZMod s),
        IsUnit (t : ZMod s) → IsUnit ((t - c : ℤ) : ZMod s) →
        (s : ℤ) ∣ (stationaryEliminant c u v e).eval t →
        2 * l * ((e : ZMod s) - (t : ZMod s) ^ 3) = 2 * (t : ZMod s) ^ 3 →
        2 * (a + (c : ZMod s) + l * (u : ZMod s)) = 6 * (1 + l) * (t : ZMod s) → a ∈ T := by
  obtain ⟨T, hT, hcover⟩ := stationaryEliminant_eliminated_shift_cover_unscaled hs c u v e
  refine ⟨T, hT, ?_⟩
  intro a t l ht hc hr h₀ h₂
  refine hcover a t l ht hc hr ?_ ?_
  · apply hTwo.mul_left_cancel
    simpa only [mul_assoc] using h₀
  · apply hTwo.mul_left_cancel
    linear_combination h₂

private theorem reduction_eq_of_two_mul_eq {s : ℕ} [NeZero (2 * s)]
    {x y : ZMod (2 * s)} (h : 2 * x = 2 * y) :
    ZMod.castHom (dvd_mul_left s 2) (ZMod s) x = ZMod.castHom (dvd_mul_left s 2) (ZMod s) y := by
  let z := x - y
  have hz : (2 : ZMod (2 * s)) * z = 0 := by
    dsimp only [z]
    rw [mul_sub, h, sub_self]
  have hd : 2 * s ∣ 2 * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] using hz
  rw [← sub_eq_zero, ← map_sub]
  exact (zmod_castHom_eq_zero_iff_dvd_val (dvd_mul_left s 2) z).mpr
    ((Nat.mul_dvd_mul_iff_left (by decide : 0 < (2 : ℕ))).mp hd)

set_option maxHeartbeats 400000 in
/-- A unit stationary witness modulo `2 * s` restricts the eliminated shift modulo `s`. -/
theorem stationary_shift_residue_cover_of_double {s : ℕ} (hs : 0 < s) (c u v e : ℤ) :
    ∃ T : Finset (ZMod s), T.card ≤ 9 ^ (s / s.gcd e.natAbs).primeFactors.card ∧
      ∀ (a t : ZMod (2 * s)),
        let R := ZMod (2 * s)
        let f : R[X] := X * (X + C a) * (X + C (c : R))
        let g : R[X] := X ^ 3 + C (u : R) * X ^ 2 + C (v : R) * X + C (e : R)
        IsUnit (f.eval (-t)) → IsUnit (g.eval (-t)) →
        (criticalWronskian f g).eval (-t) = 0 → (criticalWronskian f g).derivative.eval (-t) = 0 →
        ZMod.castHom (dvd_mul_left s 2) (ZMod s) a ∈ T := by
  let : NeZero s := ⟨hs.ne'⟩
  let : NeZero (2 * s) := ⟨by omega⟩
  let R := ZMod (2 * s)
  let E := ZMod.castHom (dvd_mul_left s 2) (ZMod s)
  obtain ⟨T, hT, hcover⟩ := stationaryEliminant_eliminated_shift_cover_unscaled hs c u v e
  refine ⟨T, hT, ?_⟩
  intro a t _ f g hf hg hW hW'
  obtain ⟨l, _, h₀, h₂, hroot, _⟩ := stationaryEliminant_of_wronskian
    a (c : R) (u : R) (v : R) (e : R) t hf hg hW hW'
  have hprod : IsUnit ((-t) * ((-t) + a) * ((-t) + (c : R))) := by
    simpa only [f, eval_mul, eval_add, eval_C, eval_X] using hf
  have ht : IsUnit t := by
    simpa only [neg_neg] using (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hprod)).neg
  have htc : IsUnit (t - (c : R)) := by
    simpa only [neg_add, neg_neg, sub_eq_add_neg] using (isUnit_of_mul_isUnit_right hprod).neg
  have hroot' : E ((stationaryEliminant (c : R) (u : R) (v : R) (e : R)).eval t) = 0 := by
    simpa only [map_zero, E] using reduction_eq_of_two_mul_eq (y := 0) (hroot.trans (mul_zero _).symm)
  have h₀' : E (l * ((e : R) - t ^ 3)) = E (t ^ 3) :=
    reduction_eq_of_two_mul_eq (by simpa only [mul_assoc] using h₀)
  have h₂' : E (a + (c : R) + l * (u : R)) = E (3 * (1 + l) * t) :=
    reduction_eq_of_two_mul_eq (by linear_combination h₂)
  have hcast : ((t.val : ℤ) : ZMod s) = E t := by
    rw [Int.cast_natCast, ← map_natCast E, ZMod.natCast_zmod_val]
  apply hcover (E a) (t.val : ℤ) (E l)
  · simpa only [hcast] using ht.map E
  · simpa only [Int.cast_sub, hcast, map_sub, map_intCast] using htc.map E
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [stationaryEliminant, stationaryQuotient, eval_add, eval_sub, eval_mul, eval_C, eval_pow,
      eval_X, eval_intCast, eval_ofNat, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
      map_add, map_sub, map_mul, map_pow, map_intCast, map_ofNat, hcast] at hroot' ⊢
    exact hroot'
  · simpa only [hcast, map_mul, map_sub, map_intCast, map_pow] using h₀'
  · simpa only [hcast, map_mul, map_add, map_intCast, map_ofNat, map_one] using h₂'

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial

/-- A unit common root of the Wronskian and its derivative restricts one shift
when the other four translated differences are fixed. -/
theorem stationary_shift_residue_cover {s : ℕ} (hs : 0 < s) (hTwo : IsUnit (2 : ZMod s))
    (c u v e : ℤ) :
    ∃ T : Finset (ZMod s), T.card ≤ 9 ^ (s / s.gcd e.natAbs).primeFactors.card ∧
      ∀ (a t : ZMod s),
        let f : (ZMod s)[X] := X * (X + C a) * (X + C (c : ZMod s))
        let g : (ZMod s)[X] := X ^ 3 + C (u : ZMod s) * X ^ 2 + C (v : ZMod s) * X + C (e : ZMod s)
        IsUnit (f.eval (-t)) → IsUnit (g.eval (-t)) →
        (criticalWronskian f g).eval (-t) = 0 → (criticalWronskian f g).derivative.eval (-t) = 0 →
        a ∈ T := by
  let : NeZero s := ⟨hs.ne'⟩
  obtain ⟨T, hT, hcover⟩ := stationaryEliminant_eliminated_shift_cover hs hTwo c u v e
  refine ⟨T, hT, ?_⟩
  intro a t f g hf hg hW hW'
  obtain ⟨l, _, h₀, h₂, hroot, _⟩ := stationaryEliminant_of_wronskian
    a (c : ZMod s) (u : ZMod s) (v : ZMod s) (e : ZMod s) t hf hg hW hW'
  have hprod : IsUnit ((-t) * ((-t) + a) * ((-t) + (c : ZMod s))) := by
    simpa only [f, eval_mul, eval_add, eval_C, eval_X] using hf
  have ht : IsUnit t := by
    simpa only [neg_neg] using (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hprod)).neg
  have htc : IsUnit (t - (c : ZMod s)) := by
    simpa only [neg_add, neg_neg, sub_eq_add_neg] using (isUnit_of_mul_isUnit_right hprod).neg
  have hEval : (stationaryEliminant (c : ZMod s) (u : ZMod s) (v : ZMod s) (e : ZMod s)).eval t = 0 := by
    apply hTwo.mul_left_cancel
    simpa only [mul_zero] using hroot
  have hcast : ((t.val : ℤ) : ZMod s) = t := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  apply hcover a (t.val : ℤ) l
  · simpa only [hcast] using ht
  · simpa only [Int.cast_sub, hcast] using htc
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
    simpa only [stationaryEliminant, stationaryQuotient, eval_add, eval_sub, eval_mul, eval_C, eval_pow,
      eval_X, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hcast] using hEval
  · simpa only [hcast] using h₀
  · simpa only [hcast] using h₂

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Polynomial

/-- At a unit zero of the first three Wronskian derivatives starting at order zero,
the product of the three translated shifts in the denominator vanishes up to the factor six. -/
theorem stationary_constant_mul_six_eq_zero {R : Type*} [CommRing R] (a c u v e t : R) :
    let f : R[X] := X * (X + C a) * (X + C c)
    let g : R[X] := X ^ 3 + C u * X ^ 2 + C v * X + C e
    IsUnit (f.eval (-t)) → IsUnit (g.eval (-t)) →
    (criticalWronskian f g).eval (-t) = 0 → (criticalWronskian f g).derivative.eval (-t) = 0 →
    (criticalWronskian f g).derivative.derivative.eval (-t) = 0 → 6 * e = 0 := by
  intro f g hf hg hW hW' hW''
  obtain ⟨l, hl, h₀, _, _, h₃⟩ := stationaryEliminant_of_wronskian a c u v e t hf hg hW hW'
  have hSix : 6 * (1 + l) = 0 := by
    apply hg.mul_right_cancel
    rw [zero_mul, ← h₃]
    exact hW''
  apply hl.mul_left_cancel
  rw [mul_zero]
  linear_combination 3 * h₀ + t ^ 3 * hSix

end GoldbachBurgessPrimePower

namespace Conjectures.Goldbach.PetrowYoungBurgessAux

open Finset Polynomial GoldbachBurgessPrimePower

def sixthDifference {B : ℕ} (w : Fin 6 → Fin B) (i : Fin 6) : ℤ :=
  (w i).val - (w 0).val

private noncomputable def sixthTranslatedF {B s : ℕ} (w : Fin 6 → Fin B) : (ZMod s)[X] :=
  X * (X + C ((sixthDifference w 1 : ℤ) : ZMod s)) *
    (X + C ((sixthDifference w 2 : ℤ) : ZMod s))

private noncomputable def sixthTranslatedG {B s : ℕ} (w : Fin 6 → Fin B) : (ZMod s)[X] :=
  (X + C ((sixthDifference w 3 : ℤ) : ZMod s)) *
    (X + C ((sixthDifference w 4 : ℤ) : ZMod s)) *
    (X + C ((sixthDifference w 5 : ℤ) : ZMod s))

def sixthStationaryAt {B : ℕ} (w : Fin 6 → Fin B) (s : ℕ) (deep : Bool) : Prop :=
  ∃ t : ZMod s,
    let f := sixthTranslatedF w (s := s)
    let g := sixthTranslatedG w (s := s)
    let W := criticalWronskian f g
    IsUnit (f.eval (-t)) ∧ IsUnit (g.eval (-t)) ∧ W.eval (-t) = 0 ∧
      W.derivative.eval (-t) = 0 ∧ (deep = true → W.derivative.derivative.eval (-t) = 0)

private theorem map_sixthTranslatedF {B m n : ℕ} (w : Fin 6 → Fin B) (φ : ZMod m →+* ZMod n) :
    (sixthTranslatedF w (s := m)).map φ = sixthTranslatedF w (s := n) := by
  simp [sixthTranslatedF, Polynomial.map_mul, Polynomial.map_add]

private theorem map_sixthTranslatedG {B m n : ℕ} (w : Fin 6 → Fin B) (φ : ZMod m →+* ZMod n) :
    (sixthTranslatedG w (s := m)).map φ = sixthTranslatedG w (s := n) := by
  simp [sixthTranslatedG, Polynomial.map_mul, Polynomial.map_add]

private theorem map_criticalWronskian {R S : Type*} [CommRing R] [CommRing S] (f g : R[X])
    (φ : R →+* S) :
    (criticalWronskian f g).map φ = criticalWronskian (f.map φ) (g.map φ) := by
  simp [criticalWronskian, Polynomial.map_sub, Polynomial.map_mul, derivative_map]

set_option maxHeartbeats 1000000 in
theorem sixthStationaryAt_of_dvd {B n m : ℕ} {w : Fin 6 → Fin B} {deep : Bool}
    (hd : m ∣ n) (h : sixthStationaryAt w n deep) : sixthStationaryAt w m deep := by
  obtain ⟨t, hf, hg, hW, hW', hW''⟩ := h
  let φ := ZMod.castHom hd (ZMod m)
  have heval (F : (ZMod n)[X]) :
      φ (F.eval (-t)) = (F.map φ).eval (-(φ t)) := by
    rw [← Polynomial.eval_map_apply, map_neg]
  refine ⟨φ t, ?_, ?_, ?_, ?_, fun hd => ?_⟩
  · simpa only [heval, map_sixthTranslatedF] using hf.map φ
  · simpa only [heval, map_sixthTranslatedG] using hg.map φ
  · simpa only [heval, map_criticalWronskian, map_sixthTranslatedF, map_sixthTranslatedG, map_zero] using
      congrArg φ hW
  · simpa only [heval, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG, map_zero] using congrArg φ hW'
  · simpa only [heval, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG, map_zero] using congrArg φ (hW'' hd)

set_option maxHeartbeats 1000000 in
private theorem sixthStationaryAt_coprime_mul {B m n : ℕ} {w : Fin 6 → Fin B} {deep : Bool}
    (hc : m.Coprime n) (hm : sixthStationaryAt w m deep) (hn : sixthStationaryAt w n deep) :
    sixthStationaryAt w (m * n) deep := by
  let crt := ZMod.chineseRemainder hc
  let φ := (RingHom.fst (ZMod m) (ZMod n)).comp crt.toRingHom
  let ψ := (RingHom.snd (ZMod m) (ZMod n)).comp crt.toRingHom
  obtain ⟨tm, hfm, hgm, hwm, hwm', hwm''⟩ := hm
  obtain ⟨tn, hfn, hgn, hwn, hwn', hwn''⟩ := hn
  let t := crt.symm (tm, tn)
  have hφ : φ t = tm := by simp [φ, t]
  have hψ : ψ t = tn := by simp [ψ, t]
  have hunits (x : ZMod (m * n)) (hx : IsUnit (φ x)) (hy : IsUnit (ψ x)) : IsUnit x := by
    have hz : IsUnit (crt x) := Prod.isUnit_iff.mpr ⟨hx, hy⟩
    simpa using hz.map crt.symm.toRingHom
  have hzero (x : ZMod (m * n)) (hx : φ x = 0) (hy : ψ x = 0) : x = 0 := by
    apply crt.injective
    rw [map_zero]
    exact Prod.ext hx hy
  have heval {a : ℕ} (σ : ZMod (m * n) →+* ZMod a) (x : ZMod a) (he : σ t = x)
      (F : (ZMod (m * n))[X]) :
      σ (F.eval (-t)) = (F.map σ).eval (-x) := by
    rw [← Polynomial.eval_map_apply, map_neg, he]
  refine ⟨t, hunits _ ?_ ?_, hunits _ ?_ ?_, hzero _ ?_ ?_, hzero _ ?_ ?_, fun hd => hzero _ ?_ ?_⟩
  · simpa only [heval φ tm hφ, map_sixthTranslatedF] using hfm
  · simpa only [heval ψ tn hψ, map_sixthTranslatedF] using hfn
  · simpa only [heval φ tm hφ, map_sixthTranslatedG] using hgm
  · simpa only [heval ψ tn hψ, map_sixthTranslatedG] using hgn
  · simpa only [heval φ tm hφ, map_criticalWronskian, map_sixthTranslatedF, map_sixthTranslatedG] using hwm
  · simpa only [heval ψ tn hψ, map_criticalWronskian, map_sixthTranslatedF, map_sixthTranslatedG] using hwn
  · simpa only [heval φ tm hφ, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG] using hwm'
  · simpa only [heval ψ tn hψ, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG] using hwn'
  · simpa only [heval φ tm hφ, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG] using hwm'' hd
  · simpa only [heval ψ tn hψ, ← derivative_map, map_criticalWronskian, map_sixthTranslatedF,
      map_sixthTranslatedG] using hwn'' hd

theorem sixthStationaryAt_of_primePowers {B s : ℕ} (hs : s ≠ 0) {w : Fin 6 → Fin B}
    {deep : Bool}
    (h : ∀ p k : ℕ, p.Prime → 0 < k → p ^ k ∣ s → sixthStationaryAt w (p ^ k) deep) :
    sixthStationaryAt w s deep := by
  revert hs h
  refine @Nat.recOnPosPrimePosCoprime
    (fun s => s ≠ 0 → (∀ p k : ℕ, p.Prime → 0 < k → p ^ k ∣ s →
      sixthStationaryAt w (p ^ k) deep) → sixthStationaryAt w s deep) ?_ ?_ ?_ ?_ s
  · intro p k hp hk _ h
    exact h p k hp hk (dvd_refl _)
  · intro hn _
    exact (hn rfl).elim
  · intro _ _
    exact ⟨0, by exact isUnit_of_subsingleton _, by exact isUnit_of_subsingleton _,
      Subsingleton.elim _ _, Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  · intro a b ha hb hc ha_ind hb_ind _ h
    exact sixthStationaryAt_coprime_mul hc
      (ha_ind (by omega) (fun p k hp hk hd => h p k hp hk (dvd_mul_of_dvd_left hd b)))
      (hb_ind (by omega) (fun p k hp hk hd => h p k hp hk (dvd_mul_of_dvd_right hd a)))

private theorem derivative_comp_X_sub_C {R : Type*} [CommRing R] (F : R[X]) (a : R) :
    (F.comp (X - C a)).derivative = F.derivative.comp (X - C a) := by
  rw [derivative_comp]
  simp

private theorem wronskian_comp_X_sub_C {R : Type*} [CommRing R] (F G : R[X]) (a : R) :
    criticalWronskian (F.comp (X - C a)) (G.comp (X - C a)) =
      (criticalWronskian F G).comp (X - C a) := by
  simp only [criticalWronskian, derivative_comp_X_sub_C, sub_comp, mul_comp]

theorem sixthStationaryAt_iff_splitCubic {B s : ℕ} (w : Fin 6 → Fin B) (deep : Bool) :
    sixthStationaryAt w s deep ↔
      ∃ x : ZMod s,
        let f : (ZMod s)[X] := splitCubic (w 0).val (w 1).val (w 2).val
        let g : (ZMod s)[X] := splitCubic (w 3).val (w 4).val (w 5).val
        let W := criticalWronskian f g
        IsUnit (f.eval x) ∧ IsUnit (g.eval x) ∧ W.eval x = 0 ∧
          W.derivative.eval x = 0 ∧ (deep = true → W.derivative.derivative.eval x = 0) := by
  let f : (ZMod s)[X] := splitCubic (w 0).val (w 1).val (w 2).val
  let g : (ZMod s)[X] := splitCubic (w 3).val (w 4).val (w 5).val
  let a : ZMod s := (w 0).val
  have hf : sixthTranslatedF w (s := s) = f.comp (X - C a) := by
    simp only [sixthTranslatedF, f, splitCubic, a, mul_comp, add_comp, C_comp, X_comp,
      sixthDifference, Int.cast_sub, Int.cast_natCast]
    simp only [sub_eq_add_neg, map_add, map_neg]
    ring
  have hg : sixthTranslatedG w (s := s) = g.comp (X - C a) := by
    simp only [sixthTranslatedG, g, splitCubic, a, mul_comp, add_comp, C_comp, X_comp,
      sixthDifference, Int.cast_sub, Int.cast_natCast]
    simp only [sub_eq_add_neg, map_add, map_neg]
    ring
  unfold sixthStationaryAt
  simp only [hf, hg, wronskian_comp_X_sub_C, derivative_comp_X_sub_C, eval_comp,
    eval_sub, eval_X, eval_C]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨-t - a, ht⟩
  · rintro ⟨x, hx⟩
    refine ⟨-(x + a), ?_⟩
    simpa only [neg_neg, add_sub_cancel_right] using hx

private def sixthAnchorKey {B : ℕ} (w : Fin 6 → Fin B) :
    Fin B × Fin B × (Fin B × Fin B × Fin B) :=
  (w 0, w 2, w 3, w 4, w 5)

private def sixthAnchorKeys (B m d : ℕ) : Finset (Fin B × Fin B × (Fin B × Fin B × Fin B)) :=
  univ.filter (fun key => key.2.2 ∈ anchoredDifferenceTriples key.1 m ∧
    key.2.1 ≠ key.1 ∧ (d : ℤ) ∣ (key.2.1.val : ℤ) - key.1.val)

private def anchorMultiples {B : ℕ} (a : Fin B) (d : ℕ) : Finset (Fin B) :=
  univ.filter fun b => -(a.val : ZMod d) + (b.val : ZMod d) = 0 ∧ b ≠ a

private theorem card_anchorMultiples_le {B d : ℕ} (a : Fin B) (hd : 0 < d) :
    ((anchorMultiples a d).card : ℝ) ≤ 2 * (B : ℝ) / d := by
  classical
  by_cases h : (anchorMultiples a d).Nonempty
  · obtain ⟨b, hb⟩ := h
    obtain ⟨hz, hne⟩ := (mem_filter.mp hb).2
    have hz' : (((b.val : ℤ) - a.val : ℤ) : ZMod d) = 0 := by
      simpa [sub_eq_neg_add] using hz
    have hdvd : d ∣ ((b.val : ℤ) - a.val).natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz')
    have hda : ((b.val : ℤ) - a.val).natAbs ≤ B := by
      have ha := a.isLt
      have hb' := b.isLt
      omega
    have hab : ((b.val : ℤ) - a.val).natAbs ≠ 0 := by
      intro h
      apply hne
      apply Fin.ext
      omega
    have hdB : d ≤ B := (Nat.le_of_dvd (Nat.pos_of_ne_zero hab) hdvd).trans hda
    have hc : (anchorMultiples a d).card ≤ B / d + 1 :=
      (card_le_card (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2.1⟩)).trans
        (card_fin_zmod_class_le B d (-(a.val : ZMod d)) 0)
    have hdiv : (↑(B / d) : ℝ) ≤ (B : ℝ) / d := by
      apply (le_div_iff₀ (by exact_mod_cast hd)).mpr
      exact_mod_cast Nat.div_mul_le_self B d
    have hOne : (1 : ℝ) ≤ (B : ℝ) / d := by
      exact (le_div_iff₀ (by exact_mod_cast hd)).mpr (by simpa using (show (d : ℝ) ≤ B by exact_mod_cast hdB))
    have hc' : ((anchorMultiples a d).card : ℝ) ≤ (↑(B / d) : ℝ) + 1 := by exact_mod_cast hc
    rw [mul_div_assoc]
    linarith only [hdiv, hOne, hc']
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty, Nat.cast_zero]
    positivity

private theorem card_sixthAnchorKeys_le (B : ℕ) {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    ((sixthAnchorKeys B m d).card : ℝ) ≤
      16 * (m.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 5 / ((m : ℝ) * d) := by
  classical
  let keySet := (univ : Finset (Fin B)).sigma
    (fun a => anchorMultiples a d ×ˢ anchoredDifferenceTriples a m)
  have hkey : (sixthAnchorKeys B m d).card ≤ keySet.card := by
    apply card_le_card_of_injOn (fun k => ⟨k.1, k.2⟩)
    · intro k hk
      obtain ⟨htriple, hne, hdvd⟩ := (mem_filter.mp hk).2
      have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      refine mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, hne⟩, htriple⟩⟩
      simpa [sub_eq_neg_add] using hzero
    · intro k _ l _ h
      cases k
      cases l
      cases h
      rfl
  have hsum : (keySet.card : ℝ) ≤ (B : ℝ) *
      ((2 * (B : ℝ) / d) * (8 * (m.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 3 / m)) := by
    simp only [keySet, card_sigma, card_product, Nat.cast_sum, Nat.cast_mul]
    calc
      _ ≤ ∑ _a : Fin B, (2 * (B : ℝ) / d) * (8 * (m.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 3 / m) :=
        sum_le_sum fun a _ => mul_le_mul (card_anchorMultiples_le a hd)
          (card_anchoredDifferenceTriples_le a hm) (by positivity) (by positivity)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (keySet.card : ℝ) := by exact_mod_cast hkey
    _ ≤ _ := hsum
    _ = _ := by ring

private theorem sixthAnchorKey_mem {B m d : ℕ} {w : Fin 6 → Fin B}
    (h₂ : w 2 ≠ w 0) (h₃ : w 3 ≠ w 0) (h₄ : w 4 ≠ w 0) (h₅ : w 5 ≠ w 0)
    (hd : (d : ℤ) ∣ sixthDifference w 2)
    (hm : (m : ℤ) ∣ sixthDifference w 3 * sixthDifference w 4 * sixthDifference w 5) :
    sixthAnchorKey w ∈ sixthAnchorKeys B m d := by
  classical
  exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h₃, h₄, h₅, hm⟩, h₂, hd⟩

private theorem sixthDifference_dvd_of_stationaryAt {B m : ℕ} {w : Fin 6 → Fin B}
    (h : sixthStationaryAt w m true) :
    (m : ℤ) ∣ 6 * (sixthDifference w 3 * sixthDifference w 4 * sixthDifference w 5) := by
  rcases h with ⟨t, hf, hg, hW, hW', hW''⟩
  let a : ZMod m := sixthDifference w 1
  let c : ZMod m := sixthDifference w 2
  let b₃ : ZMod m := sixthDifference w 3
  let b₄ : ZMod m := sixthDifference w 4
  let b₅ : ZMod m := sixthDifference w 5
  have heq : sixthTranslatedG w (s := m) =
      X ^ 3 + C (b₃ + b₄ + b₅) * X ^ 2 + C (b₃ * b₄ + b₃ * b₅ + b₄ * b₅) * X +
        C (b₃ * b₄ * b₅) := by
    change (X + C b₃) * (X + C b₄) * (X + C b₅) = _
    simp only [map_add, map_mul]
    ring
  rw [heq] at hg hW hW' hW''
  have hz := stationary_constant_mul_six_eq_zero a c (b₃ + b₄ + b₅)
    (b₃ * b₄ + b₃ * b₅ + b₄ * b₅) (b₃ * b₄ * b₅) t hf hg hW hW' (hW'' rfl)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  simpa only [Int.cast_mul, Int.cast_ofNat] using hz

private theorem sixthStationary_anchor_cover {B s : ℕ} (hs : 0 < s)
    (double : Bool) (hTwo : double = false → IsUnit (2 : ZMod s))
    (key : Fin B × Fin B × (Fin B × Fin B × Fin B)) :
    ∃ T : Finset (ZMod s), T.card ≤ 9 ^ s.primeFactors.card ∧
      ∀ w : Fin 6 → Fin B, sixthAnchorKey w = key →
        sixthStationaryAt w (if double then 2 * s else s) false →
        ((sixthDifference w 1 : ℤ) : ZMod s) ∈ T := by
  let n := if double then 2 * s else s
  have hns : s ∣ n := by cases double <;> simp [n, dvd_mul_left]
  let φ := ZMod.castHom hns (ZMod s)
  let difference (j : Fin B) : ℤ := (j.val : ℤ) - key.1.val
  let c := difference key.2.1
  let b₃ := difference key.2.2.1
  let b₄ := difference key.2.2.2.1
  let b₅ := difference key.2.2.2.2
  let u := b₃ + b₄ + b₅
  let v := b₃ * b₄ + b₃ * b₅ + b₄ * b₅
  let e := b₃ * b₄ * b₅
  have hRaw : ∃ T : Finset (ZMod s), T.card ≤ 9 ^ (s / s.gcd e.natAbs).primeFactors.card ∧
      ∀ (a t : ZMod n),
        let f : (ZMod n)[X] := X * (X + C a) * (X + C (c : ZMod n))
        let g : (ZMod n)[X] := X ^ 3 + C (u : ZMod n) * X ^ 2 + C (v : ZMod n) * X + C (e : ZMod n)
        IsUnit (f.eval (-t)) → IsUnit (g.eval (-t)) →
        (criticalWronskian f g).eval (-t) = 0 → (criticalWronskian f g).derivative.eval (-t) = 0 →
        φ a ∈ T := by
    cases double with
    | false =>
      have hφ : φ = RingHom.id (ZMod s) := ZMod.castHom_self
      rw [hφ]
      exact stationary_shift_residue_cover hs (hTwo rfl) c u v e
    | true =>
      exact stationary_shift_residue_cover_of_double hs c u v e
  obtain ⟨T, hT, hcover⟩ := hRaw
  have hd : s / s.gcd e.natAbs ∣ s := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hcard : (s / s.gcd e.natAbs).primeFactors.card ≤ s.primeFactors.card :=
    card_le_card (Nat.primeFactors_mono hd hs.ne')
  refine ⟨T, hT.trans (Nat.pow_le_pow_right (by decide) hcard), ?_⟩
  intro w hw h
  subst key
  change sixthStationaryAt w n false at h
  rcases h with ⟨t, hf, hg, hW, hW', _⟩
  let f : (ZMod n)[X] := X * (X + C (sixthDifference w 1 : ZMod n)) * (X + C (c : ZMod n))
  let g : (ZMod n)[X] := (X + C (sixthDifference w 3 : ZMod n)) *
      (X + C (sixthDifference w 4 : ZMod n)) * (X + C (sixthDifference w 5 : ZMod n))
  change IsUnit (f.eval (-t)) at hf
  change IsUnit (g.eval (-t)) at hg
  change (criticalWronskian f g).eval (-t) = 0 at hW
  change (criticalWronskian f g).derivative.eval (-t) = 0 at hW'
  have heq : g = X ^ 3 + C (u : ZMod n) * X ^ 2 + C (v : ZMod n) * X + C (e : ZMod n) := by
    dsimp [g, sixthDifference, u, v, e, b₃, b₄, b₅, difference, sixthAnchorKey]
    simp only [Int.cast_add, Int.cast_mul, map_add, map_mul]
    ring
  rw [heq] at hg hW hW'
  have hc := hcover (sixthDifference w 1 : ZMod n) t hf hg hW hW'
  simpa only [map_intCast] using hc

private theorem stationaryCoverCRT {s d : ℕ} (hc : s.Coprime d) (T : Finset (ZMod s)) :
    ∃ U : Finset (ZMod (s * d)), U.card = T.card ∧
      ∀ z : ℤ, (z : ZMod s) ∈ T → (d : ℤ) ∣ z → (z : ZMod (s * d)) ∈ U := by
  let crt := ZMod.chineseRemainder hc
  refine ⟨(T ×ˢ {0}).map crt.symm.toEquiv.toEmbedding, by simp, ?_⟩
  intro z hz hd
  have hz' : (z : ZMod d) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  refine mem_map.mpr ⟨((z : ZMod s), (z : ZMod d)), mem_product.mpr ⟨hz, by simpa⟩, ?_⟩
  change crt.symm (z : ZMod s × ZMod d) = (z : ZMod (s * d))
  rw [map_intCast]

private theorem deepModulus_dvd_of_dvd_six_mul {m : ℕ} (hm : 0 < m) {z : ℤ}
    (h : (m : ℤ) ∣ 6 * z) : ((m / m.gcd 6 : ℕ) : ℤ) ∣ z := by
  let g := m.gcd 6
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hgm : g * (m / g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hg6 : g * (6 / g) = 6 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hN : m ∣ 6 * z.natAbs := by
    have hN := Int.natCast_dvd.mp h
    norm_num [Int.natAbs_mul] at hN
    exact hN
  apply Int.natCast_dvd.mpr
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hg).mp
  rw [hgm, ← mul_assoc, hg6]
  exact hN

theorem card_sixthStationary_anchor_collisions_le {B s m d₁ d₂ d₃ d₄ d₅ : ℕ}
    (hs : 0 < s) (hm : 0 < m) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hd₃ : 0 < d₃) (hd₄ : 0 < d₄) (hd₅ : 0 < d₅)
    (hC₁ : s.Coprime d₁) (hC₂ : m.Coprime (d₃ * d₄ * d₅))
    (double : Bool) (hTwo : double = false → IsUnit (2 : ZMod s))
    (S : Finset (Fin 6 → Fin B))
    (hS : ∀ w ∈ S, w 2 ≠ w 0 ∧ w 3 ≠ w 0 ∧ w 4 ≠ w 0 ∧ w 5 ≠ w 0 ∧
      (d₁ : ℤ) ∣ sixthDifference w 1 ∧ (d₂ : ℤ) ∣ sixthDifference w 2 ∧
      (d₃ : ℤ) ∣ sixthDifference w 3 ∧ (d₄ : ℤ) ∣ sixthDifference w 4 ∧
      (d₅ : ℤ) ∣ sixthDifference w 5 ∧
      sixthStationaryAt w (if double then 2 * s else s) false ∧ sixthStationaryAt w m true) :
    let M := m * (d₃ * d₄ * d₅)
    let D := d₁ * d₂ * d₃ * d₄ * d₅
    (S.card : ℝ) ≤ 96 * (M.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ s.primeFactors.card *
      ((B : ℝ) ^ 6 / ((s : ℝ) * m * D) + (B : ℝ) ^ 5 * d₁ / ((m : ℝ) * D)) := by
  classical
  intro M D
  let g := m.gcd 6
  let m' := m / g
  let M' := m' * (d₃ * d₄ * d₅)
  have hgm : g * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hg6 : g ≤ 6 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hmd : m' ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
  have hC' : m'.Coprime (d₃ * d₄ * d₅) := hC₂.of_dvd_left hmd
  have hm' : 0 < m' := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hgm
    omega
  have hOpp := Nat.mul_pos (Nat.mul_pos hd₃ hd₄) hd₅
  have hM : 0 < M := Nat.mul_pos hm hOpp
  have hM' : 0 < M' := Nat.mul_pos hm' hOpp
  have hMM : M' ∣ M := mul_dvd_mul_right hmd _
  have hτ : M'.divisors.card ≤ M.divisors.card := by
    apply card_le_card
    intro a ha
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors ha).trans hMM, hM.ne'⟩
  have hsD : 0 < s * d₁ := Nat.mul_pos hs hd₁
  choose T hcard hcover using
    fun key : Fin B × Fin B × (Fin B × Fin B × Fin B) => sixthStationary_anchor_cover hs double hTwo key
  choose U hU hCRT using
    fun key : Fin B × Fin B × (Fin B × Fin B × Fin B) => stationaryCoverCRT hC₁ (T key)
  let fibres (key : Fin B × Fin B × (Fin B × Fin B × Fin B)) : Finset (Fin B) :=
    univ.filter (fun b => -(key.1.val : ZMod (s * d₁)) + (b.val : ZMod (s * d₁)) ∈ U key)
  let box := (sixthAnchorKeys B M' d₂).sigma fibres
  let encode (w : Fin 6 → Fin B) : (key : Fin B × Fin B × (Fin B × Fin B × Fin B)) × Fin B :=
    ⟨sixthAnchorKey w, w 1⟩
  have hmap : (S : Set (Fin 6 → Fin B)).MapsTo encode box := by
    intro w hw
    obtain ⟨h₂, h₃, h₄, h₅, hx₁, hx₂, hx₃, hx₄, hx₅, hstationary, hdeep⟩ := hS w hw
    have hDvd : (m' : ℤ) ∣ sixthDifference w 3 * sixthDifference w 4 * sixthDifference w 5 :=
      deepModulus_dvd_of_dvd_six_mul hm (sixthDifference_dvd_of_stationaryAt hdeep)
    have hDQ : ((d₃ * d₄ * d₅ : ℕ) : ℤ) ∣
        sixthDifference w 3 * sixthDifference w 4 * sixthDifference w 5 := by
      exact_mod_cast mul_dvd_mul (mul_dvd_mul hx₃ hx₄) hx₅
    have hDM : (M' : ℤ) ∣ sixthDifference w 3 * sixthDifference w 4 * sixthDifference w 5 := by
      exact Int.natCast_dvd.mpr (hC'.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hDvd)
        (Int.natCast_dvd.mp hDQ))
    have hkey := sixthAnchorKey_mem h₂ h₃ h₄ h₅ hx₂ hDM
    refine mem_sigma.mpr ⟨hkey, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    simpa [sixthDifference, sixthAnchorKey, encode, sub_eq_neg_add] using
      hCRT (sixthAnchorKey w) (sixthDifference w 1) (hcover (sixthAnchorKey w) w rfl hstationary) hx₁
  have hinj : Function.Injective encode := by
    intro w v h
    have hkey : sixthAnchorKey w = sixthAnchorKey v := congrArg Sigma.fst h
    have h₁ : w 1 = v 1 := by
      simpa only [encode] using congrArg (fun a => a.2) h
    have h₀ := congrArg Prod.fst hkey
    have h₂ := congrArg (fun a => a.2.1) hkey
    have h₃ := congrArg (fun a => a.2.2.1) hkey
    have h₄ := congrArg (fun a => a.2.2.2.1) hkey
    have h₅ := congrArg (fun a => a.2.2.2.2) hkey
    funext i
    fin_cases i <;> assumption
  have hfibre (key : Fin B × Fin B × (Fin B × Fin B × Fin B)) :
      ((fibres key).card : ℝ) ≤ (9 : ℝ) ^ s.primeFactors.card * (1 + (B : ℝ) / (s * d₁ : ℕ)) := by
    refine (card_fin_zmod_classes_real_le B hsD (-(key.1.val : ZMod (s * d₁))) (U key)).trans ?_
    gcongr
    rw [hU key]
    exact_mod_cast hcard key
  have hbox : (box.card : ℝ) ≤ ((sixthAnchorKeys B M' d₂).card : ℝ) *
      ((9 : ℝ) ^ s.primeFactors.card * (1 + (B : ℝ) / (s * d₁ : ℕ))) := by
    simp only [box, card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _key ∈ sixthAnchorKeys B M' d₂, (9 : ℝ) ^ s.primeFactors.card * (1 + (B : ℝ) / (s * d₁ : ℕ)) :=
        sum_le_sum fun key _ => hfibre key
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ (box.card : ℝ) := by exact_mod_cast card_le_card_of_injOn encode hmap hinj.injOn
    _ ≤ _ := hbox
    _ ≤ (16 * (M'.divisors.card : ℝ) ^ 2 * (B : ℝ) ^ 5 / ((M' : ℝ) * d₂)) *
        ((9 : ℝ) ^ s.primeFactors.card * (1 + (B : ℝ) / (s * d₁ : ℕ))) :=
      mul_le_mul_of_nonneg_right (card_sixthAnchorKeys_le B hM' hd₂) (by positivity)
    _ = (16 * (g : ℝ)) * (M'.divisors.card : ℝ) ^ 2 * (9 : ℝ) ^ s.primeFactors.card *
        ((B : ℝ) ^ 6 / ((s : ℝ) * m * D) + (B : ℝ) ^ 5 * d₁ / ((m : ℝ) * D)) := by
      have hmr : (m : ℝ) = (g : ℝ) * (m' : ℝ) := by exact_mod_cast hgm.symm
      dsimp only [M', D] 
      push_cast
      rw [hmr]
      have hs' : (s : ℝ) ≠ 0 := by positivity
      have hgr : (g : ℝ) ≠ 0 := by positivity
      have hmr' : (m' : ℝ) ≠ 0 := by positivity
      have hd₁' : (d₁ : ℝ) ≠ 0 := by positivity
      have hd₂' : (d₂ : ℝ) ≠ 0 := by positivity
      have hd₃' : (d₃ : ℝ) ≠ 0 := by positivity
      have hd₄' : (d₄ : ℝ) ≠ 0 := by positivity
      have hd₅' : (d₅ : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    _ ≤ _ := by
      have hτ' : (M'.divisors.card : ℝ) ≤ M.divisors.card := by exact_mod_cast hτ
      have hg' : 16 * (g : ℝ) ≤ 96 := by
        have : (g : ℝ) ≤ 6 := by exact_mod_cast hg6
        linarith
      gcongr

end Conjectures.Goldbach.PetrowYoungBurgessAux

namespace GoldbachBurgessPrimePower

open Finset Polynomial

private theorem petrow_card_derivative_centres {p j h e : ℕ} [Fact p.Prime]
    (hje : h - e ≤ j) (he : e < h) (P : ℤ[X])
    (C : Fin (p ^ j) → Prop) [DecidablePred C]
    (hC : ∀ x, C x → (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧
      ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ)) :
    ((univ.filter C).card : ℝ) ≤ (p : ℝ) ^ (j - (h - e)) * P.natDegree := by
  classical
  let _ : NeZero (p ^ (h - e)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨S, hcard, hcover⟩ := PetrowRootPacking.derivative_root_reduction (p := p) h e he P
  have hfactor : p ^ j = p ^ (h - e) * p ^ (j - (h - e)) := by
    rw [← pow_add, Nat.add_sub_of_le hje]
  have hsum : ((univ.filter C).card : ℝ) = ∑ x : Fin (p ^ j), if C x then (1 : ℝ) else 0 := by
    rw [← sum_filter]
    simp
  rw [hsum]
  calc
    _ ≤ ∑ x : Fin (p ^ j), if ((x.val : ℕ) : ZMod (p ^ (h - e))) ∈ S then (1 : ℝ) else 0 := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : C x
      · have hh := hcover (x.val : ℤ) (hC x hx).1 (hC x hx).2
        rw [Int.cast_natCast] at hh
        simp only [hx, hh, ite_true, le_refl]
      · simp only [hx, ite_false]
        split <;> norm_num
    _ = (p : ℝ) ^ (j - (h - e)) * S.card := by
      simpa only [Nat.cast_pow] using sum_fiber_natCast hfactor S
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

private theorem petrow_norm_sum_derivative_centres {p j h e : ℕ} [Fact p.Prime]
    (hje : h - e ≤ j) (he : e < h) (P : ℤ[X])
    (C : Fin (p ^ j) → Prop) [DecidablePred C]
    (hC : ∀ x, C x → (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧
      ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ))
    (F : Fin (p ^ j) → ℂ) (M : ℝ) (hM : 0 ≤ M) (hnorm : ∀ x, C x → ‖F x‖ ≤ M) :
    ‖∑ x : Fin (p ^ j), if C x then F x else 0‖ ≤
      M * ((p : ℝ) ^ (j - (h - e)) * P.natDegree) := by
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ univ.filter C, ‖F x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ univ.filter C, M := sum_le_sum fun x hx => hnorm x (mem_filter.mp hx).2
    _ = M * (univ.filter C).card := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (petrow_card_derivative_centres hje he P C hC) hM

private theorem petrow_filtered_digit_blocks {p k j : ℕ} (hj : j ≤ k)
    (F : ℕ → ℂ) (C : ℕ → Prop) [DecidablePred C]
    (hC : ∀ x : Fin (p ^ j), ∀ y : Fin (p ^ (k - j)),
      C (x.val + p ^ j * y.val) ↔ C x.val) :
    (∑ x : Fin (p ^ k), if C x.val then F x.val else 0) =
      ∑ x : Fin (p ^ j), if C x.val then ∑ y : Fin (p ^ (k - j)), F (x.val + p ^ j * y.val) else 0 := by
  have hfactor : p ^ k = p ^ (k - j) * p ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hj]
  rw [sum_fin_digits_of_eq hfactor (fun n => if C n then F n else 0)]
  apply sum_congr rfl
  intro x _
  simp_rw [hC x]
  split <;> simp_all

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

theorem petrow_norm_deep_derivative_stratum {p k j h : ℕ} [Fact p.Prime]
    (hjk : j ≤ k) (hj : (if p ≤ 3 then 1 else 0 : ℕ) + 1 ≤ j) (hhj : j ≤ h)
    (u g : ℤ[X]) (hu : u.natDegree ≤ 2) (hg : g.natDegree ≤ 3) (hg₃ : g.coeff 3 = 1)
    (humod : u.map (Int.castRingHom (ZMod p)) ≠ 0)
    (F : ℕ → ℂ) (C : ℕ → Prop) (hC : ∀ x, C x → ¬ (p : ℤ) ∣ g.eval (x : ℤ))
    (support : Prop) [Decidable support] (M : ℝ) (hM : 0 ≤ M) :
    let P := criticalWronskian u g
    let β := if p ≤ 3 then 1 else 0
    let block (x : Fin (p ^ j)) := ∑ y : Fin (p ^ (k - j)), F (x.val + p ^ j * y.val)
    (∀ x : Fin (p ^ j), (p : ℤ) ^ j ∣ P.derivative.eval (x.val : ℤ) →
      block x = 0 ∨ (C x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧ ‖block x‖ ≤ M)) →
    (∀ x : Fin (p ^ j), C x.val → (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) →
      (p : ℤ) ^ j ∣ P.derivative.eval (x.val : ℤ) → support) →
    ‖∑ x : Fin (p ^ k), if (p : ℤ) ^ j ∣ P.derivative.eval (x.val : ℤ) then F x.val else 0‖ ≤
      if support then M * ((p : ℝ) ^ β * P.derivative.natDegree) else 0 := by
  classical
  intro P β block hBlock hSupport
  let A (x : ℕ) : Prop := (p : ℤ) ^ j ∣ P.derivative.eval (x : ℤ)
  let S (x : Fin (p ^ j)) : Prop := A x.val ∧ C x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ)
  have hStable (x : Fin (p ^ j)) (y : Fin (p ^ (k - j))) :
      A (x.val + p ^ j * y.val) ↔ A x.val := by
    simpa only [A, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      petrow_eval_shift_dvd_iff_of_le (p := p) (le_refl j) P.derivative (x.val : ℤ) (y.val : ℤ)
  rw [petrow_filtered_digit_blocks hjk F A hStable]
  have heq : (∑ x : Fin (p ^ j), if A x.val then block x else 0) =
      ∑ x : Fin (p ^ j), if S x then block x else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases hx : A x.val
    · by_cases hs : S x
      · rw [ite_eq_left hx, ite_eq_left hs]
      · rw [ite_eq_left hx, ite_eq_right hs]
        exact (hBlock x hx).resolve_right (fun hb => hs ⟨hx, hb.1, hb.2.1⟩)
    · rw [ite_eq_right hx, ite_eq_right (fun hs : S x => hx hs.1)]
  rw [heq]
  by_cases hs : support
  · rw [ite_eq_left hs]
    have hp : p.Prime := Fact.out
    have hβj : β + 1 ≤ j := hj
    have hTwo : ¬ (p : ℤ) ^ (β + 1) ∣ (2 : ℤ) := by
      by_cases hps : p ≤ 3
      · have hp' := hp.two_le
        have hpe : p = 2 ∨ p = 3 := by omega
        rcases hpe with rfl | rfl <;> norm_num [β]
      · simp only [β, ite_eq_right hps, zero_add, pow_one]
        intro hd
        have hdp : p ∣ 2 := by exact_mod_cast hd
        exact hps ((Nat.le_of_dvd (by decide) hdp).trans (by decide))
    have hSix : ¬ (p : ℤ) ^ (β + 1) ∣ (6 : ℤ) := by
      by_cases hps : p ≤ 3
      · have hp' := hp.two_le
        have hpe : p = 2 ∨ p = 3 := by omega
        rcases hpe with rfl | rfl <;> norm_num [β]
      · simp only [β, ite_eq_right hps, zero_add, pow_one]
        intro hd
        have hdp : p ∣ 2 * 3 := by exact_mod_cast hd
        rcases hp.dvd_mul.mp hdp with h₂ | h₃
        · exact hps ((Nat.le_of_dvd (by decide) h₂).trans (by decide))
        · exact hps (Nat.le_of_dvd (by decide) h₃)
    have hCells (x : Fin (p ^ j)) (hx : S x) :
        (p : ℤ) ^ j ∣ P.derivative.eval (x.val : ℤ) ∧
          ¬ (p : ℤ) ^ (β + 1) ∣ P.derivative.derivative.eval (x.val : ℤ) := by
      refine ⟨hx.1, ?_⟩
      have heW := (pow_dvd_pow (p : ℤ) (show β + 1 ≤ h by omega)).trans hx.2.2
      have heW' := (pow_dvd_pow (p : ℤ) (show β + 1 ≤ j by omega)).trans hx.1
      have hprec := petrow_wronskian_second_precision u g (x.val : ℤ) hu hg hg₃ humod
        (hC x.val hx.2.1) (by omega : 0 < β + 1) hTwo heW heW'
      exact mt (hprec.2 (β + 1) le_rfl).mp hSix
    have hnorm (x : Fin (p ^ j)) (hx : S x) : ‖block x‖ ≤ M := by
      rcases hBlock x hx.1 with hz | hn
      · rw [hz, norm_zero]
        exact hM
      · exact hn.2.2
    have hh := petrow_norm_sum_derivative_centres (p := p) (j := j) (h := j) (e := β)
      (Nat.sub_le _ _) (by omega) P.derivative S hCells block M hM hnorm
    simpa only [Nat.sub_sub_self (show β ≤ j by omega)] using hh
  · rw [ite_eq_right hs]
    have hnone (x : Fin (p ^ j)) : ¬ S x := fun hx => hs (hSupport x hx.2.1 hx.2.2 hx.1)
    simp_rw [ite_eq_right (hnone _), sum_const_zero, norm_zero, le_refl]

end GoldbachBurgessPrimePower

namespace GoldbachBurgessPrimePower

open Finset Polynomial

theorem petrow_norm_low_derivative_stratum {p k K e : ℕ} [Fact p.Prime]
    (hK : 2 ≤ K) (hsmall : p ≤ 3 → 7 ≤ K) (hKk : K ≤ k) (he : e < (K + 1) / 3)
    (P : ℤ[X]) (F : ℕ → ℂ) (C : ℕ → Prop)
    (support : Prop) [Decidable support] (M : ℝ) (hM : 0 ≤ M) :
    let j := (K - e) / 2
    let r := (K - e) % 2
    let β := if p ≤ 3 then 1 else 0
    let h := K - j - r - β
    let A (x : ℕ) := (p : ℤ) ^ e ∣ P.derivative.eval (x : ℤ) ∧
      ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x : ℤ)
    let block (x : Fin (p ^ j)) := ∑ y : Fin (p ^ (k - j)), F (x.val + p ^ j * y.val)
    (∀ x : Fin (p ^ j), A x.val →
      block x = 0 ∨ (C x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧ ‖block x‖ ≤ M)) →
    (∀ x : Fin (p ^ j), C x.val → (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) → A x.val → support) →
    ‖∑ x : Fin (p ^ k), if A x.val then F x.val else 0‖ ≤
      if support then M * ((p : ℝ) ^ β * P.natDegree) else 0 := by
  classical
  intro j r β h A block hBlock hSupport
  have hej : e < j := by dsimp [j]; omega
  have hjk : j ≤ k := by dsimp [j]; omega
  have hpack : e < h ∧ h - e ≤ j ∧ j - (h - e) = β := by
    dsimp [h, j, r, β]
    by_cases hp' : p ≤ 3
    · rw [ite_eq_left hp']
      have := hsmall hp'
      omega
    · rw [ite_eq_right hp']
      omega
  obtain ⟨heh, hje, hβ⟩ := hpack
  let S (x : Fin (p ^ j)) : Prop := A x.val ∧ C x.val ∧ (p : ℤ) ^ h ∣ P.eval (x.val : ℤ)
  have hStable (x : Fin (p ^ j)) (y : Fin (p ^ (k - j))) :
      A (x.val + p ^ j * y.val) ↔ A x.val := by
    simpa only [A, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using
      petrow_exact_derivative_shift_iff (p := p) hej P (x.val : ℤ) (y.val : ℤ)
  rw [petrow_filtered_digit_blocks hjk F A hStable]
  have heq : (∑ x : Fin (p ^ j), if A x.val then block x else 0) =
      ∑ x : Fin (p ^ j), if S x then block x else 0 := by
    apply sum_congr rfl
    intro x _
    by_cases hx : A x.val
    · by_cases hs : S x
      · rw [ite_eq_left hx, ite_eq_left hs]
      · rw [ite_eq_left hx, ite_eq_right hs]
        exact (hBlock x hx).resolve_right (fun hb => hs ⟨hx, hb.1, hb.2.1⟩)
    · rw [ite_eq_right hx, ite_eq_right (fun hs : S x => hx hs.1)]
  rw [heq]
  by_cases hs : support
  · rw [ite_eq_left hs]
    have hCells (x : Fin (p ^ j)) (hx : S x) :
        (p : ℤ) ^ h ∣ P.eval (x.val : ℤ) ∧
          ¬ (p : ℤ) ^ (e + 1) ∣ P.derivative.eval (x.val : ℤ) :=
      ⟨hx.2.2, hx.1.2⟩
    have hnorm (x : Fin (p ^ j)) (hx : S x) : ‖block x‖ ≤ M := by
      rcases hBlock x hx.1 with hz | hn
      · rw [hz, norm_zero]
        exact hM
      · exact hn.2.2
    have hh := petrow_norm_sum_derivative_centres (p := p) (j := j) hje heh P S hCells block M hM hnorm
    simpa only [hβ] using hh
  · rw [ite_eq_right hs]
    have hnone (x : Fin (p ^ j)) : ¬ S x := fun hx => hs (hSupport x hx.2.1 hx.2.2 hx.1)
    simp_rw [ite_eq_right (hnone _), sum_const_zero, norm_zero, le_refl]

end GoldbachBurgessPrimePower
