import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCoef

/-!
Fourier coefficient estimates for the long coordinate of a divisor box.
Compare D. R. Heath-Brown, *The divisor function d₃(n) in arithmetic
progressions*, Acta Arith. 47 (1986), §6, pp. 45–47. The product of
the least absolute frequency and the middle variable is grouped by
its integer quotient by the modulus.
-/

noncomputable section
open Finset
namespace Dwork.Tau

/-- The sum of the nonzero Fourier weights. Intervals need not be shorter
than the modulus. -/
theorem total_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X q w W : ℕ, ∀ [NeZero q], 2 ≤ X → 2 ≤ q → q ≤ X →
      (∑ t ∈ (univ : Finset (ZMod q)).erase 0, ‖coef (Ioc w W) t‖) ≤
        C * (X : ℝ) ^ η * q := by
  obtain ⟨C,hC,hc⟩ := sum_norm_coef_gcd η hη
  refine ⟨C,hC,?_⟩
  intro X q w W _ _ _ hq
  have hc0 : 0 ≤ C := zero_le_one.trans hC
  refine le_trans ?_ ((hc q w W).trans ?_)
  · refine sum_le_sum fun t _ => le_mul_of_one_le_right (norm_nonneg _) ?_
    exact_mod_cast (show 1 ≤ t.val.gcd q from Nat.gcd_pos_of_pos_right _ (NeZero.pos q))
  · gcongr

namespace Recip

def cost (V W j : ℕ) : ℝ := if j = 0 then (W : ℝ) else (V : ℝ) / j

theorem cost_nonneg (V W j : ℕ) : 0 ≤ cost V W j := by
  unfold cost
  split <;> positivity

theorem norm_coef_le_cost {q : ℕ} [NeZero q] {w W y V : ℕ} {t : ZMod q}
    (hy : y ≤ V) (ht : t ≠ 0) :
    ‖coef (Ioc w W) t‖ ≤ cost V W (min t.val (-t).val * y / q) := by
  obtain ⟨hW,ht'⟩ := le_min_iff.mp (norm_coef_le w W ht)
  let s := min t.val (-t).val
  have hs : 0 < s := lt_min (ZMod.val_pos.mpr ht)
    (ZMod.val_pos.mpr (neg_ne_zero.mpr ht))
  rw [cost]
  split
  · exact hW
  · rename_i hj
    refine ht'.trans <| (div_le_div_iff₀ (by exact_mod_cast hs : (0 : ℝ) < s)
      (by exact_mod_cast Nat.pos_of_ne_zero hj)).mpr ?_
    exact_mod_cast ((Nat.mul_div_le (s*y) q).trans
      ((Nat.mul_le_mul_left s hy).trans_eq (Nat.mul_comm _ _)))

/-- The zeroth band costs W and all positive bands together cost at
most V times a harmonic sum. -/
theorem sum_cost_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ X V W : ℕ, 2 ≤ X → V ≤ X →
      (∑ j ∈ range V, cost V W j) ≤ C * (X : ℝ) ^ η * ((W : ℝ) + V) := by
  refine ⟨1+η⁻¹, le_add_of_nonneg_right (by positivity), ?_⟩
  intro X V W hX hV
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hr : range V ⊆ insert 0 (Icc 1 X) := by
    intro i hi
    have hi' := mem_range.mp hi
    simp only [mem_insert, mem_Icc]
    omega
  have hh : (∑ j ∈ Icc 1 X, (j:ℝ)⁻¹) ≤ 1 + Real.log X := by
    have h := harmonic_le_one_add_log X
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hl : 1 + Real.log X ≤ (1 + η⁻¹) * (X:ℝ)^η := by
    have h := add_le_add (Real.one_le_rpow hX' hη.le)
      (Real.log_le_rpow_div (Nat.cast_nonneg (α := ℝ) X) hη)
    exact h.trans_eq (by ring)
  have hb := (le_add_of_nonneg_right (Real.log_nonneg hX')).trans hl
  calc
    _ ≤ ∑ j ∈ insert 0 (Icc 1 X), cost V W j :=
      sum_le_sum_of_subset_of_nonneg hr fun _ _ _ => cost_nonneg _ _ _
    _ = (W:ℝ) + V * ∑ j ∈ Icc 1 X, (j:ℝ)⁻¹ := by
      rw [sum_insert (by simp : (0:ℕ) ∉ Icc 1 X), mul_sum]
      refine congrArg₂ (· + ·) (by simp [cost]) (sum_congr rfl fun j hj => ?_)
      have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
      simp [cost,hj0,div_eq_mul_inv]
    _ ≤ W * ((1 + η⁻¹) * (X:ℝ)^η) + V * ((1 + η⁻¹) * (X:ℝ)^η) :=
      by
        have hw := le_mul_of_one_le_right (Nat.cast_nonneg W : (0:ℝ) ≤ W) hb
        have hv := mul_le_mul_of_nonneg_left (hh.trans hl) (Nat.cast_nonneg V : (0:ℝ) ≤ V)
        linarith only [hw, hv]
    _ = _ := by ring

end Recip
end Dwork.Tau
