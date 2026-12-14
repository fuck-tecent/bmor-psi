import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part019

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveRare.lean, Apache-2.0. -/

/-!
# Large common prime factors of a moving shift

The roughness threshold and its prime factor estimate are from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 006 and 008 (Apache-2.0,
ff8607e35d06ec684a7780f05b7d294d93a72f90).
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

open scoped Classical in
def moveRare (H L N : ℕ) : Finset ℕ :=
  (Ioc 0 N).filter (fun t => ∃ p : ℕ, p.Prime ∧ p ∣ L ∧ ablRoughCutoff H < p ∧ p ∣ t)

/-- Count multiples of each large prime divisor of L. The estimate is
uniform in the length N of the interval. -/
theorem moveRare_card (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ L N : ℕ, 0 < L → L ≤ H →
      ((moveRare H L N).card : ℝ) ≤ (N : ℝ) / (Real.log H)^A := by
  classical
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (abl_eventually_roughPrime_omega_budget 1 A)] with H h L N hL hLH
  let z := ablRoughPrimeBound H
  let P := L.primeFactors.filter (z < ·)
  let V (p : ℕ) := (Ioc 0 N).filter (p ∣ ·)
  have hz : 0 < z := h.1
  have hbound : (L.primeFactors.card : ℝ) / z ≤ ((Real.log H)^A)⁻¹ :=
    h.2 L hL (by rw [pow_one]; exact_mod_cast hLH)
  have hsub : moveRare H L N ⊆ P.biUnion V := by
    intro t ht
    obtain ⟨ht', p, hp, hpL, hlarge, hpt⟩ := mem_filter.mp ht
    have hz' : z < p := (Nat.floor_lt (Real.exp_pos _).le).mpr hlarge
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpL, hL.ne'⟩, hz'⟩, mem_filter.mpr ⟨ht', hpt⟩⟩
  have hcard : (moveRare H L N).card ≤ L.primeFactors.card * (N / z) := by
    calc
      _ ≤ ∑ p ∈ P, (V p).card := (card_le_card hsub).trans card_biUnion_le
      _ ≤ ∑ _p ∈ P, N / z := by
        refine sum_le_sum fun p hp => ?_
        unfold V
        rw [Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.div_le_div_left (mem_filter.mp hp).2.le hz
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_filter_le _ _)
  have hdiv : ((N / z : ℕ) : ℝ) ≤ (N : ℝ) / z := by
    rw [le_div_iff₀ (by exact_mod_cast hz)]
    exact_mod_cast Nat.div_mul_le_self N z
  calc
    _ ≤ (L.primeFactors.card : ℝ) * ((N / z : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ (L.primeFactors.card : ℝ) * ((N : ℝ) / z) :=
      mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ = (N : ℝ) * ((L.primeFactors.card : ℝ) / z) := by ring
    _ ≤ _ := by
      rw [div_eq_mul_inv (N : ℝ)]
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

end FIGold
