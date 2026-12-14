import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowTail
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RowBound
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.UnitPairs
import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RawTrunc

namespace GBDiag

noncomputable section
open Finset GreenTao Filter
open scoped BigOperators

namespace Row

theorem cut_of_energy_small (hs : EnergySmall) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (𝔼 r ∈ primeMods m,
      ∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) ≤ ε * (X m : ℝ) ^ 3 := by
  obtain ⟨η, hη, htol⟩ := choose_tolerance he
  obtain ⟨w, hw, hw'⟩ := ((eventually_ge_atTop 2).and (hs η hη)).exists
  refine cut_small he hη htol (sum_unitPairs_sq w hw) ?_
  filter_upwards [hw', eventually_ge_atTop 2, eventually_ge_atTop (gtW w)] with m hm hm' hwm
  obtain ⟨hR, hWR, hH⟩ := scales hm' hwm
  intro z hz S hS
  obtain ⟨hb, hc⟩ := mem_product.mp hz
  have hW : 0 < gtW w := TZPS.primorial_pos w
  apply (row_bound hη hR hW hWR hH hb hc hm S).trans
  unfold cost
  gcongr

end Row

theorem of_energy_small (hs : EnergySmall) :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      (∑ r ∈ primeMods m, ∑ n ∈ (Ioc (X m) (2 * X m)).filter
        (fun n => Even n ∧ ¬ r ∣ n), rawErr r n ^ 2) ≤
        ε * ((primeMods m).card : ℝ) * (X m : ℝ) ^ 3 := by
  intro ε he
  obtain ⟨m₀, h₀⟩ := eventually_atTop.mp
    ((Row.cut_of_energy_small hs (by positivity : 0 < ε / 4)).and
      (raw_trunc (ε / 2) (by positivity)))
  refine ⟨max 2 m₀, le_max_left _ _, fun m hm => ?_⟩
  obtain ⟨hcut, hraw⟩ := h₀ m ((le_max_right _ _).trans hm)
  have hu := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (primeMods m).card)
  rw [card_mul_expect] at hu
  calc
    _ ≤ _ := sum_le_sum hraw
    _ = 2 * (∑ r ∈ primeMods m, ∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) +
      ((primeMods m).card : ℝ) * (ε / 2 * (X m : ℝ) ^ 3) := by
        rw [sum_add_distrib, ← Finset.mul_sum, sum_const, nsmul_eq_mul]
    _ ≤ _ := by linarith only [hu]

end
end GBDiag
