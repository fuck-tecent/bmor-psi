import Conjectures.Goldbach.PythagoreanShiftCubicMass.Defs

open Finset
namespace ShiftCube

/-- Uniform bound for the auxiliary Euler products with quadratic decay. -/
lemma product_sq_bound (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : Finset ℕ, (∏ p ∈ P, (1 + A / (p:ℝ)^2)) ≤ C := by
  let f : ℕ → ℝ := fun p => A / (p:ℝ)^2
  have hf : Summable f := by
    simpa only [f, div_eq_mul_inv] using
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by decide)).mul_left A
  have hn (p : ℕ) : 0 ≤ f p := by unfold f; positivity
  refine ⟨Real.exp (∑' p, f p), Real.exp_pos _, fun P => ?_⟩
  exact (Real.prod_one_add_le_exp_sum P hn).trans
    (Real.exp_le_exp.mpr (hf.sum_le_tsum P (fun p _ => hn p)))

/-- Each positive integer up to the cutoff divided by 30 gives a distinct shift. -/
lemma shifts_card (N : ℕ) (h : 60 ≤ ⌊(Real.log (N:ℝ))^(5/2:ℝ)⌋₊) :
    ⌊(Real.log (N:ℝ))^(5/2:ℝ)⌋₊ ≤ 60 * (shifts N).card := by
  let K := ⌊(Real.log (N:ℝ))^(5/2:ℝ)⌋₊
  change 60 ≤ K at h
  change K ≤ _
  have hcard : (Icc 1 (K/30)).card ≤ (shifts N).card := by
    apply card_le_card_of_injOn (fun j : ℕ => 30*j)
    · intro j hj
      have h1 : 1 ≤ j ∧ j ≤ K/30 := mem_Icc.mp hj
      exact mem_filter.mpr ⟨mem_Icc.mpr (show 1 ≤ 30*j ∧ 30*j ≤ K by omega), ⟨j, rfl⟩⟩
    · intro i _ j _ hij
      change 30*i = 30*j at hij
      omega
  rw [Nat.card_Icc] at hcard
  omega

end ShiftCube
