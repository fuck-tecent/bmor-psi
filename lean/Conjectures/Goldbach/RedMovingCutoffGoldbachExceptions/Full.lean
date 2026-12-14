import Mathlib
import Conjectures.Goldbach.FiniteCircleComplementPrimePowerError

/- Full-circle version of ComplementPowerError.bilinear from the verified
   FiniteCircleComplementPrimePowerError proof, with a variable cutoff and
   the Chebyshev difference instead of a fixed numerical bound. -/

open ArithmeticFunction Finset MeasureTheory ComplementPowerError Filter

namespace Sesame7.Moving

theorem full_expansion (W T : Finset ℕ) (n : ℕ) :
    (∫ t in unitI, F W t * F T t * E (-(n:ℝ)*t)) =
      ∑ l ∈ T, (vonMangoldt l:ℂ) * ∑ p ∈ W, if p+l=n then (vonMangoldt p:ℂ) else 0 := by
  have eq (t : ℝ) : F W t * F T t * E (-(n:ℝ)*t) =
      ∑ l ∈ T, (vonMangoldt l:ℂ) *
        (F W t * E ((l:ℝ)*t) * E (-(n:ℝ)*t)) := by
    unfold F
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun l _ => by ring
  simp_rw [eq]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, extract]
  · intro l _
    exact (continuous_const.mul (twist W l n)).integrableOn_Icc

theorem full_bound {W T : Finset ℕ} {X : ℕ} (hx : 1 ≤ X)
    (hW : W ⊆ Ioc 0 X) (hT : T ⊆ Ioc 0 X) (n : ℕ) :
    ‖∫ t in unitI, F W t * F (remnant T) t * E (-(n:ℝ)*t)‖ ≤
      2 * Real.sqrt X * Real.log X * Real.log X := by
  have hl : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have bs (l : ℕ) :
      ‖∑ p ∈ W, if p+l=n then (vonMangoldt p:ℂ) else 0‖ ≤ Real.log X := by
    by_cases h : n-l ∈ W
    · rw [sum_eq_single_of_mem (n-l) h]
      · split
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
          exact vonMangoldt_le_log.trans (Real.log_le_log
            (by exact_mod_cast (mem_Ioc.mp (hW h)).1)
            (by exact_mod_cast (mem_Ioc.mp (hW h)).2))
        · simpa using hl
      · intro i _ hi
        exact ite_eq_right (by omega)
    · rw [sum_eq_zero (fun i hi => ite_eq_right (by
        intro eq
        have he : n-l = i := by omega
        exact h (he.symm ▸ hi)))]
      simpa using hl
  rw [full_expansion]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ l ∈ remnant T, vonMangoldt l * Real.log X := by
      refine sum_le_sum fun l _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
      exact mul_le_mul_of_nonneg_left (bs l) vonMangoldt_nonneg
    _ ≤ _ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hl
      apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hT)
        (fun _ _ _ => vonMangoldt_nonneg))
      have h := Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ X by exact_mod_cast hx)
      rwa [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast] at h

theorem full_small {X t : ℕ} (hx : 1 ≤ X) (ht : t ≤ X) (n : ℕ)
    (miss : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n) :
    ‖∫ x in unitI, (F (Icc 1 t) x)^2 * E (-(n:ℝ)*x)‖ ≤
      4 * Real.sqrt X * (Real.log X)^2 := by
  let W := Icc 1 t
  let P := W.filter Nat.Prime
  have sub : W ⊆ Ioc 0 X := by
    intro j hj
    obtain ⟨a,b⟩ := mem_Icc.mp hj
    exact mem_Ioc.mpr ⟨a,b.trans ht⟩
  have eq (x : ℝ) : (F W x)^2 * E (-(n:ℝ)*x) =
      F W x * F (remnant W) x * E (-(n:ℝ)*x) +
      F P x * F (remnant W) x * E (-(n:ℝ)*x) +
      F P x * F P x * E (-(n:ℝ)*x) := by
    unfold P
    rw [← splitF W]
    ring
  have integ (A B : Finset ℕ) :
      IntegrableOn (fun x => F A x * F B x * E (-(n:ℝ)*x)) unitI :=
    (((Fcont A).mul (Fcont B)).mul (Econt.comp (by fun_prop))).integrableOn_Icc
  have van : (∫ x in unitI, F P x * F P x * E (-(n:ℝ)*x)) = 0 := by
    rw [full_expansion]
    refine sum_eq_zero fun l hl => ?_
    rw [sum_eq_zero, mul_zero]
    exact fun i hi => ite_eq_right fun h => miss ⟨i,l,(mem_filter.mp hi).2,(mem_filter.mp hl).2,h⟩
  change ‖∫ x in unitI, (F W x)^2 * E (-(n:ℝ)*x)‖ ≤ _
  simp_rw [eq]
  have ib : IntegrableOn (fun x => F W x * F (remnant W) x * E (-(n:ℝ)*x) +
      F P x * F (remnant W) x * E (-(n:ℝ)*x)) unitI :=
    (integ W (remnant W)).add (integ P (remnant W))
  rw [integral_add ib (integ P P), van, add_zero,
      integral_add (integ _ _) (integ _ _)]
  exact (norm_add_le _ _).trans ((add_le_add (full_bound hx sub sub n)
    (full_bound hx ((filter_subset Nat.Prime W).trans sub) sub n)).trans (by apply le_of_eq; ring))

end Sesame7.Moving
