import Conjectures.QuantumProblems.SicAllDimensions.Bridge
import Conjectures.QuantumProblems.SicAllDimensions.P087
import Mathlib

/-!
Source: Independent 4.36.0 port of marozols/SIC-existence (commit 91e3a438beb8dd4f580fd56195479981f0db49bd, Apache-2.0, Maris Ozols, following Radchenko-Wheeler 2026 and Appleby-Flammia-Kopp 2025) together with rank-one projector-to-vector conversion adapted from Hertaspace/sic-povm-lean (commit e74571352233162adee70895903d82f8465fd054, Apache-2.0). Adapted for Goldbach Proofs.
-/

theorem Conjectures.QuantumProblems.SicAllDimensions : (by
  classical
  exact
    ∀ d : ℕ, 1 ≤ d →
    ∃ ψ : Fin (d^2) → EuclideanSpace ℂ (Fin d),
      (∀ i, ‖ψ i‖ = 1) ∧
      ∀ i j : Fin (d^2), i ≠ j →
        Complex.normSq (∑ a : Fin d, star ((ψ i) a) * (ψ j) a) = ((d:ℝ)+1)⁻¹) := by
  exact Conjectures.QuantumProblems.SicAllDimensions.sic_vectors_of_rank1_projectors SIC.exists_SIC
