import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HomogeneousBounds
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.ShapeKernel

open NumberField

noncomputable section
namespace CMGoldNine

/-- Spatial derivatives of all orders have the expected homogeneous decay,
uniformly in bounded parts of the right half-plane. -/
theorem shapeKernel_deriv_bound (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 0 < s.re → ‖s‖ ≤ R → ∀ x : Arch K,
      ‖iteratedFDeriv ℝ k (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-((deg K : ℝ) * s.re + k)) :=
  homogeneous_deriv_bound (contDiff_uncurry_shapeKernel K) (deg K) k shapeKernel_scale R

/-- Taking as many spatial differences as the lattice dimension will
give a summable majorant throughout each compact part of the half-plane. -/
theorem shapeKernel_deriv_compact (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    (S : Set ℂ) (hS : IsCompact S) (hpos : ∀ s ∈ S, 0 < s.re) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
      ‖iteratedFDeriv ℝ (deg K) (shapeKernel s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ) :=
  compact_deriv_bound (deg_pos K) (shapeKernel_deriv_bound K (deg K)) S hS hpos

end CMGoldNine
end
