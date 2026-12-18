import Conjectures.BenGreen.AffineZeroOneThree.A013Analysis
import Conjectures.BenGreen.AffineZeroOneThree.A013Continuous
import Conjectures.BenGreen.AffineZeroOneThree.A013Roots

theorem Conjectures.BenGreen.AffineZeroOneThree : (by
  classical
  exact
    Filter.limsup (fun n : ℕ => ((sSup {k : ℕ | ∃ A : Finset ℤ, A.card = n ∧ k = ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3*(p.2-p.1) ∈ A)).card} : ℕ) : ℝ) / (n : ℝ)^2) Filter.atTop = 1/3) := by
  exact Affine013.frozen_of_numbers
    (Affine013.Cert.parity_numbers_of_roots
      (Affine013.Cert.all_roots_of_seen Affine013.Cert.all_seen)
      (Affine013.cyclic_cap Affine013.tri_support)
      (Affine013.high_cap Affine013.tri_support))
