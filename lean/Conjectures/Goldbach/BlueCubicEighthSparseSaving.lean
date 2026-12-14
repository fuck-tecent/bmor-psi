import Mathlib
import Conjectures.Goldbach.CubicFixedLinearDefect
import Conjectures.Goldbach.PolynomialTripleCollisions
/- The analytic step uses the verified PolynomialTripleCollisions, #10495
   (15638e9f7, BLComplete.six). Orthogonality turns its cardinality into the
   sixth moment; two sup norm factors then give the fifth power of |A|. -/
open Finset MeasureTheory
namespace CubicEightOrthogonal
noncomputable def ph (z : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (z:ℂ) * (t:ℂ))

lemma character_integral (i j : ℤ) :
    (∫ t in (0:ℝ)..1, ph (i-j) t) = if i = j then (1:ℂ) else 0 := by
  by_cases h : i = j
  · subst j; simp [ph]
  rw [ite_eq_right h]
  unfold ph
  have hz : ((i-j:ℤ):ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
  rw [integral_exp_mul_complex (by exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) hz)]
  rw [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    mul_comm (2 * (Real.pi : ℂ) * Complex.I), Complex.exp_int_mul_two_pi_mul_I]
  simp

lemma ph_sub (i j : ℤ) (t : ℝ) :
    ph (i-j) t = ph i t * (starRingEnd ℂ) (ph j t) := by
  unfold ph
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  simp [htwo]
  ring

lemma ortho {ι : Type} [Fintype ι] (w : ι → ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ i, ph (w i) t‖^2) =
    (((univ : Finset (ι × ι)).filter fun z => w z.1 = w z.2).card:ℝ) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hprod (t : ℝ) : ((‖∑ i, ph (w i) t‖^2 : ℝ):ℂ) =
     ∑ z : ι × ι, ph (w z.1 - w z.2) t := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Fintype.sum_prod_type, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ph_sub]
  simp_rw [hprod]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [character_integral]
    rw [sum_boole, Complex.ofReal_natCast]
  · intro i _
    exact (show Continuous fun t : ℝ => ph (w i.1 - w i.2) t by unfold ph;fun_prop).intervalIntegrable _ _

lemma cube {ι : Type} [Fintype ι] (w : ι → ℤ) (t : ℝ) :
    (∑ i, ph (w i) t)^3 = ∑ x : Fin 3 → ι, ph (∑ j, w (x j)) t := by
  classical
  have e := Fintype.prod_sum (κ:=fun _ : Fin 3 => ι) (fun (_ : Fin 3) i => ph (w i) t)
  simp only [Finset.prod_const,card_univ,Fintype.card_fin] at e
  rw [e]
  apply sum_congr rfl
  intro i _
  unfold ph
  rw [Int.cast_sum, Finset.mul_sum,Finset.sum_mul, Complex.exp_sum]

lemma sixth (A : Finset ℕ) (w : ℕ → ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ i ∈ A, ph (w i) t‖^6) =
    (((univ : Finset ((Fin 3 → ↥A) × (Fin 3 → ↥A))).filter fun z =>
      (∑ j, w (z.1 j)) = ∑ j, w (z.2 j)).card:ℝ) := by
  rw [← ortho (fun x : Fin 3 → ↥A => ∑ j, w (x j))]
  apply intervalIntegral.integral_congr
  intro t _
  change ‖∑ i ∈ A, ph (w i) t‖^6 = ‖∑ x : Fin 3 → ↥A, ph (∑ j, w (x j)) t‖^2
  rw [← cube (fun i : ↥A => w i), norm_pow, ← pow_mul]
  have h : (∑ i : ↥A, ph (w i) t) = ∑ i ∈ A, ph (w i) t := sum_attach A (fun i => ph (w i) t)
  rw [h]

lemma eighth (A : Finset ℕ) (w : ℕ → ℤ) :
    (∫ t in (0:ℝ)..1, ‖∑ i ∈ A, ph (w i) t‖^8) ≤
    (A.card:ℝ)^2 * (∫ t in (0:ℝ)..1, ‖∑ i ∈ A, ph (w i) t‖^6) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact Continuous.intervalIntegrable (by unfold ph;fun_prop) _ _
  · exact Continuous.intervalIntegrable (by unfold ph;fun_prop) _ _
  intro t _
  have h : ‖∑ i ∈ A, ph (w i) t‖ ≤ (A.card:ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 (i : ℕ) : ‖ph (w i) t‖ = 1 := by
      unfold ph
      rw [show 2 * (Real.pi:ℂ) * Complex.I * (w i:ℂ) * (t:ℂ) =
        ((2 * Real.pi * (w i:ℝ) * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [h1]
  rw [show (8:ℕ) = 2+6 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (by positivity)

end CubicEightOrthogonal
open CubicEightOrthogonal
theorem Conjectures.Goldbach.BlueCubicEighthSparseSaving : (by
  classical
  exact ∀ P : Polynomial ℤ, P.natDegree = 3 → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 M →
      let Z : ℝ := A.card
      let K := fun t : ℝ => ∑ n ∈ A, Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((P.eval (n : ℤ) : ℤ) : ℂ) * (t : ℂ))
      intervalIntegral (fun t : ℝ => ‖K t‖^8) 0 1 MeasureTheory.volume ≤
        C * (M : ℝ)^ε * ((M : ℝ)^(7/8 : ℝ) * Z^4 + Z^5)) := by
  classical
  intro P hp ε hε
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.PolynomialTripleCollisions P (le_of_eq hp.symm) ε hε
  refine ⟨C,hC,fun M hM A hA => ?_⟩
  intro Z K
  have bound := eighth A (fun n => P.eval (n:ℤ))
  rw [sixth] at bound
  refine bound.trans ?_
  calc
    _ ≤ (A.card:ℝ)^2 * (C*(M:ℝ)^ε*(A.card:ℝ)^3) :=
      mul_le_mul_of_nonneg_left (h M hM A hA) (by positivity)
    _ = C*(M:ℝ)^ε * Z^5 := by unfold Z;ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by unfold Z;positivity)) (by positivity)
