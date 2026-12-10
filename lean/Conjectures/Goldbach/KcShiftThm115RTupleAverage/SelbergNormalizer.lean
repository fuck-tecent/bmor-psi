import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Bjs.Sieve.SelbergDiagonalization.OptimalBound

open Finset BuchstabSwitching

namespace KcShiftTuple

private theorem log_subset_moment (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P, g p < 1) :
    let h := fun p => g p / (1 - g p)
    ∑ S ∈ P.powerset, (∏ p ∈ S, h p) * (∑ p ∈ S, Real.log p) =
      (∏ p ∈ P, (1+h p)) * (∑ p ∈ P, g p * Real.log p) := by
  intro h
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hg' : ∀ q ∈ P, g q < 1 := fun q hq => hg q (mem_insert_of_mem hq)
    have he : (1 + h p) * g p = h p := by
      dsimp [h]; field_simp [(sub_pos.mpr (hg p (mem_insert_self _ _))).ne']; ring
    rw [sum_powerset_insert hp, ih hg', prod_insert hp, sum_insert hp]
    have hsum : (∑ S ∈ P.powerset, (∏ q ∈ insert p S, h q) * (∑ q ∈ insert p S, Real.log q)) =
        h p * Real.log p * (∏ q ∈ P, (1+h q)) +
        h p * ((∏ q ∈ P, (1+h q)) * (∑ q ∈ P, g q * Real.log q)) := by
      rw [← ih hg', prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro S hS
      have hpS : p ∉ S := fun hh => hp (mem_powerset.mp hS hh)
      rw [prod_insert hpS, sum_insert hpS]
      ring
    rw [hsum]
    linear_combination -((∏ q ∈ P, (1+h q)) * Real.log p) * he

/-- The truncated Selberg normalizer retains at least half its Euler product
when the mean of log d is at most half the logarithm of the cutoff. -/
theorem selberg_normalizer_lower {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) {ξ : ℕ} (hξ : 1 < ξ)
    (hm : 2 * ∑ p ∈ P, g p * Real.log p ≤ Real.log ξ) :
    (∏ p ∈ P, (1-g p)⁻¹) ≤ 2 * selbergJ g P ξ := by
  classical
  let h := fun p => g p / (1-g p)
  let d := fun (s : Finset ℕ) => ∏ p ∈ s, p
  let w := fun (s : Finset ℕ) => ∏ p ∈ s, h p
  let Z := ∏ p ∈ P, (1+h p)
  have hpS (s : Finset ℕ) (hs : s ∈ P.powerset) : ∀ p ∈ s, p.Prime :=
    fun p h => hP _ (mem_powerset.mp hs h)
  have hnn (s : Finset ℕ) (hs : s ∈ P.powerset) : 0 ≤ w s :=
    prod_nonneg fun p hp => div_nonneg (hg _ (mem_powerset.mp hs hp)).1.le
      (sub_nonneg.mpr (hg _ (mem_powerset.mp hs hp)).2.le)
  have hdpos (s : Finset ℕ) (hs : s ∈ P.powerset) : 0 < d s :=
    prod_pos (fun p hp => (hpS _ hs _ hp).pos)
  have hlog (s : Finset ℕ) (hs : s ∈ P.powerset) : Real.log (d s) = ∑ p ∈ s, Real.log p := by
    dsimp [d]; rw [Nat.cast_prod, Real.log_prod]; intro p hp; exact_mod_cast (hpS _ hs _ hp).ne_zero
  have hJ : selbergJ g P ξ = ∑ s ∈ P.powerset, if d s ≤ ξ then w s else 0 := by
    simp only [selbergJ,D_xi,sum_filter]
    rw [sum_image]
    · refine sum_congr rfl fun s hs => ?_
      dsimp [d,w,h]; rw [selbergH,Nat.primeFactors_prod (hpS _ hs)]
    · intro s hs t ht hst
      simpa only [Nat.primeFactors_prod (hpS s hs), Nat.primeFactors_prod (hpS t ht)]
        using congrArg Nat.primeFactors hst
  have hZ : Z = ∑ s ∈ P.powerset, w s := prod_one_add _
  have heuler : (∏ p ∈ P, (1-g p)⁻¹) = Z := by
    apply prod_congr rfl
    intro p hp
    dsimp [h]
    field_simp [(sub_pos.mpr (hg p hp).2).ne']; ring
  have hZ0 : 0 ≤ Z := hZ ▸ sum_nonneg hnn
  have hξ' : 0 < Real.log ξ := Real.log_pos (by exact_mod_cast hξ)
  have htail (s : Finset ℕ) (hs : s ∈ P.powerset) :
      (w s - (if d s ≤ ξ then w s else 0)) * Real.log ξ ≤ w s * Real.log (d s) := by
    split_ifs with hle
    · simp only [sub_self, zero_mul]
      exact mul_nonneg (hnn _ hs) (Real.log_nonneg (by exact_mod_cast hdpos _ hs))
    · simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (by omega : 0 < ξ))
        (by exact_mod_cast (Nat.le_of_not_ge hle))) (hnn _ hs)
  have hsum := sum_le_sum htail
  rw [← sum_mul, sum_sub_distrib, ← hJ, ← hZ] at hsum
  have hmom : (∑ s ∈ P.powerset, w s * Real.log (d s)) = Z * ∑ p ∈ P, g p * Real.log p := by
    convert log_subset_moment P g (fun p hp => (hg p hp).2) using 1
    exact sum_congr rfl (fun s hs => by rw [hlog s hs])
  rw [hmom] at hsum
  rw [heuler]
  apply le_of_mul_le_mul_right (a := Real.log ξ) _ hξ'
  linarith only [hsum,mul_le_mul_of_nonneg_left hm hZ0]

end KcShiftTuple
