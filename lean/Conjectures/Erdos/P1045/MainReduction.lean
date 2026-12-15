import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.Geometry
import Conjectures.Erdos.P1045.Transfer

namespace Conjectures.Erdos.P1045.MainReduction

private theorem frozen_product {n : ℕ} (z : Fin n → ℂ) :
    (letI := Classical.propDecidable;
      ∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else ‖z i - z j‖) = discProd n z := by
  unfold discProd
  refine Finset.prod_congr rfl fun ii _ => ?_
  refine Finset.prod_congr rfl fun jj _ => ?_
  split_ifs <;> rfl

theorem main_from_row_criterion
    (hcrit_all : ∀ n : ℕ, Odd n → 5 ≤ n → ∃ p H : ℕ → ℕ → ℝ,
      SymmetricSplittingLaw n ((n - 1) / 2) p ∧ RowMasses n ((n - 1) / 2) p H ∧
        RowCriterion n H 1) : (
letI := Classical.propDecidable;
∀ n : ℕ, Odd n → 3 ≤ n →
  ∀ z : Fin n → ℂ, (∀ i j : Fin n, ‖z i - z j‖ ≤ 2) →
    (∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else ‖z i - z j‖) ≤
      (1 / Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (n * (n - 1)) *
        ∏ i : Fin n, ∏ j : Fin n, if i = j then (1 : ℝ) else
          ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((i : ℕ) : ℂ) / (n : ℂ)) -
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) / (n : ℂ))‖
) := by
  refine fun n ho hn z hdiam => ?_
  have roots : discProd n (Geometry.unitRoot n) = (n : ℝ) ^ n := by
    exact Geometry.unit_roots_product (by omega)
  refine (frozen_product z).trans_le ?_
  refine le_trans ?_ (le_of_eq (congrArg (fun value : ℝ =>
    (1 / Real.cos (Real.pi / (2 * (n : ℝ)))) ^ (n * (n - 1)) * value)
    ((frozen_product (Geometry.unitRoot n)).trans roots).symm))
  have cases_n : n = 3 ∨ 5 ≤ n := by
    obtain ⟨index, hindex⟩ := ho
    omega
  rcases cases_n with rfl | h5
  · convert Geometry.triangle z hdiam using 1
    norm_num
  · obtain ⟨p, H, hp, hH, hcrit⟩ := hcrit_all n ho h5
    exact Geometry.diameter_reduction ho h5
      (fun _ hw => Transfer.polygon_perimeter_bound hp hH hcrit hw) z hdiam

end Conjectures.Erdos.P1045.MainReduction
