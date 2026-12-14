import Mathlib

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace StepWindowRectangularMellin

def twist (t y : ℝ) : ℂ := Complex.exp (((-t*Real.log y : ℝ) : ℂ)*Complex.I)

theorem twist_prod {ι : Type*} [Fintype ι] (t : ℝ) (p : ι → ℝ) (hp : ∀ i, p i ≠ 0) :
    twist t (∏ i, p i) = ∏ i, twist t (p i) := by
  unfold twist
  rw [← Complex.exp_sum, Real.log_prod (fun i _ => hp i)]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

theorem atom_product {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ℕ) (χ : DirichletCharacter ℂ d)
    (t : ℝ) (P : ι → Finset ℕ) (hP : ∀ i p, p ∈ P i → p ≠ 0) :
    (∑ p ∈ Fintype.piFinset P, χ ((∏ i, p i : ℕ) : ZMod d) * twist t (∏ i, (p i : ℝ))) =
      ∏ i, ∑ p ∈ P i, χ (p : ZMod d) * twist t (p : ℝ) := by
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  push_cast
  rw [map_prod, twist_prod, Finset.prod_mul_distrib]
  intro i
  exact_mod_cast hP i (p i) (Fintype.mem_piFinset.mp hp i)

theorem density_product {ι : Type*} [Fintype ι] (t : ℝ) (J : ι → Set ℝ)
    (hJ : ∀ i, MeasurableSet (J i)) (hpos : ∀ i x, x ∈ J i → x ≠ 0)
    (hInt : ∀ i, IntegrableOn (fun x => twist t x / (Real.log x : ℂ)) (J i)) :
    (∫ p in {p : ι → ℝ | ∀ i, p i ∈ J i},
        twist t (∏ i, p i) * (∏ i, (Real.log (p i) : ℂ)⁻¹)) =
      ∏ i, ∫ x in J i, twist t x / (Real.log x : ℂ) := by
  classical
  let f (i : ι) (x : ℝ) : ℂ := (J i).indicator (fun x => twist t x/(Real.log x : ℂ)) x
  have hi (i) : Integrable (f i) := (integrable_indicator_iff (hJ i)).2 (hInt i)
  have hm : MeasurableSet {p : ι → ℝ | ∀ i, p i ∈ J i} := by
    have he : {p : ι → ℝ | ∀ i, p i ∈ J i} = Set.univ.pi J := by
      ext p
      exact Set.mem_univ_pi.symm
    rw [he]
    exact MeasurableSet.pi (Set.to_countable _) (fun i _ => hJ i)
  rw [← integral_indicator hm]
  calc
    _ = ∫ p : ι → ℝ, ∏ i, f i (p i) := by
      apply integral_congr_ae
      filter_upwards with p
      by_cases hp : ∀ i, p i ∈ J i
      · rw [Set.indicator_of_mem hp, twist_prod t p (fun i => hpos i _ (hp i)),
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [f]
        rw [Set.indicator_of_mem (hp i), div_eq_mul_inv]
      · rw [Set.indicator_of_notMem hp]
        push_neg at hp
        obtain ⟨i, hpi⟩ := hp
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        dsimp only [f]
        exact Set.indicator_of_notMem hpi _
    _ = ∏ i, ∫ x, f i x := integral_fintype_prod_volume_eq_prod f
    _ = _ := Finset.prod_congr rfl fun i _ => integral_indicator (hJ i)

end StepWindowRectangularMellin
end
