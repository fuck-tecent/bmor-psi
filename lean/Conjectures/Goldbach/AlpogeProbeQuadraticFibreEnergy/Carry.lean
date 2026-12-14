import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs

open Finset
namespace ProbeSieve

theorem carry (P : Finset ℕ) (m : ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ (p : ℝ) ≤ z) :
    (∑ D ∈ P.powerset.filter (fun D => D.card ≤ m), ∏ p ∈ D, (p : ℝ)) ≤ z ^ (2 * m) := by
  let S := P.powerset.filter (fun D => D.card ≤ m)
  have sub {D : Finset ℕ} (h : D ∈ S) : D ⊆ P := mem_powerset.mp (mem_filter.mp h).1
  have prod_le (D : Finset ℕ) (h : D ∈ S) : (∏ p ∈ D, (p : ℝ)) ≤ z ^ m := by
    calc
      _ ≤ ∏ _p ∈ D, z := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
        (fun p hD => (hp p (sub h hD)).2)
      _ ≤ _ := by rw [prod_const]; exact pow_le_pow_right₀ hz (mem_filter.mp h).2
  have recover (D : Finset ℕ) (h : D ∈ S) : Nat.primeFactors (∏ p ∈ D, p) = D :=
    Nat.primeFactors_prod (fun p hD => (hp p (sub h hD)).1)
  have count : S.card ≤ (Icc 1 ⌊z ^ m⌋₊).card := by
    refine card_le_card_of_injOn (fun D => ∏ p ∈ D, p) ?_ ?_
    · intro D h
      refine mem_Icc.mpr ⟨prod_pos (fun p hD => (hp p (sub h hD)).1.pos),
        Nat.le_floor ?_⟩
      rw [Nat.cast_prod]
      exact prod_le D h
    · intro D hD E hE he
      exact (recover D hD).symm.trans ((congrArg Nat.primeFactors he).trans (recover E hE))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at count
  have hcard : (S.card : ℝ) ≤ z ^ m :=
    (Nat.cast_le.mpr count).trans (Nat.floor_le (by positivity))
  calc
    _ ≤ ∑ _D ∈ S, z ^ m := sum_le_sum prod_le
    _ = (S.card : ℝ) * z ^ m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ z ^ m * z ^ m := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [two_mul, pow_add]

end ProbeSieve
