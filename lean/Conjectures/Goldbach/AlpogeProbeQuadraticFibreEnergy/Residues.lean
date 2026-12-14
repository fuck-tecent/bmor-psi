import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Period

/-! The discrepancy of any simultaneous residue test is at most one period. -/

open Finset
namespace ProbeSieve

private theorem periodic_error (f : ℕ → Prop) [DecidablePred f] {d : ℕ} (hd : 0 < d)
    (hper : ∀ x : ℕ, f (d + x) ↔ f x) (B : ℕ) :
    |(((range B).filter f).card : ℝ) -
      (B : ℝ) * (((range d).filter f).card / (d : ℝ))| ≤ (d : ℝ) := by
  have hcount (x : ℕ) : (((range x).filter f).card : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (card_filter_le (range x) f).trans_eq (card_range _)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hsplit (x : ℕ) : ((range (d + x)).filter f).card =
      ((range d).filter f).card + ((range x).filter f).card := by
    simp only [card_filter, sum_range_add, hper]
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases h : B < d
    · have h₁ : (B : ℝ) ≤ d := by exact_mod_cast h.le
      have h₂ : (B : ℝ) * (((range d).filter f).card / (d : ℝ)) ≤ (B : ℝ) :=
        mul_le_of_le_one_right (by positivity) ((div_le_one hd').mpr (hcount d))
      have h₃ : (0 : ℝ) ≤ (B : ℝ) * (((range d).filter f).card / (d : ℝ)) := by positivity
      rw [abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) ((range B).filter f).card]
      · linarith [hcount B]
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
      have hi := ih x (by omega)
      rw [hsplit, Nat.cast_add, Nat.cast_add, add_mul, mul_div_cancel₀ _ hd'.ne', add_sub_add_left_eq_sub]
      exact hi

theorem residues (B : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (k : ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hv : Valid P R k) :
    ∀ D ∈ P.powerset, |(((Finset.range B).filter fun x =>
      ∀ p ∈ D, x % p ∈ R p).card : ℝ) -
        B * ∏ p ∈ D, (k : ℝ) / p| ≤ ∏ p ∈ D, (p : ℝ) := by
  intro D hD
  have hs := mem_powerset.mp hD
  have hp' : ∀ p ∈ D, Nat.Prime p := fun p h => hp p (hs h)
  have hv' : Valid D R k := fun p h => hv p (hs h)
  have hd : 0 < ∏ p ∈ D, p := prod_pos fun p h => (hp' p h).pos
  have hper (x : ℕ) : (∀ p ∈ D, ((∏ p ∈ D, p) + x) % p ∈ R p) ↔
      ∀ p ∈ D, x % p ∈ R p := by
    have he (p : ℕ) (h : p ∈ D) : ((∏ q ∈ D, q) + x) % p = x % p := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd (dvd_prod_of_mem (fun q => q) h),
        zero_add]
    exact forall_congr' (fun p => forall_congr' (fun h => by rw [he p h]))
  have h := periodic_error (fun x => ∀ p ∈ D, x % p ∈ R p) hd hper B
  rw [period D R k hp' hv', Nat.cast_pow, Nat.cast_prod] at h
  rw [prod_div_distrib, prod_const]
  exact h

end ProbeSieve
