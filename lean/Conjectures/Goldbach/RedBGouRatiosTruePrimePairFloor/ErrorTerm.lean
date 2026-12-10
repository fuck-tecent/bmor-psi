import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermAux2
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermIntA2
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ErrorTermMainA2

/-!
Family ERROR TERM: paper Sections 3.2, 3.3 and 3.5. The parity-weighted logarithmic-derivative sum
`Lam` against the kernel `Wker`: error on the logarithmic box from the ratios formula, trivial
bound outside, and evaluation of the main-term integral.
-/

namespace GouB2

/-- Paper (3.3) + (3.9) + Cauchy, on the box `|Im s|, |Im t| ≤ 5 log 2q` (Section 3.5):
`|Lam - Mmain| ≪ q^(1-ω+ε) (1+|x|+|y|)^D exp((π/2)(|x|+|y|-|x+y|))`.
Proof: `Lam = mixCoeff(Rsgn)` (one-variable Cauchy for each character, GRH for `L(s,χ) ≠ 0`);
on the torus `Rsgn - Δ Z_q - Xdiff · Z_q^∨ = (2 E^∨ - (h_0+h_1) E)/(h_0 - h_1)` by
`parity_identity` and the algebra of (3.9) (needs `X_e(a) X_e(1-a) = 1`); `kernel_mix`;
`ratios_offline` for `E`, `E^∨`; `parity_coeff_bounds`; trivial bound of circle integrals. -/
theorem Lam_error_box (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 ≤ D ∧
        ∀ (q : ℕ) [NeZero q], 1 < q → ∀ x y : ℝ,
          |x| ≤ 5 * Real.log (2 * (q : ℝ)) → |y| ≤ 5 * Real.log (2 * (q : ℝ)) →
          ‖Lam q (sg η x) (sg η y) - Mmain η q (sg η x) (sg η y)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) * (1 + |x| + |y|) ^ D *
              Real.exp (Real.pi / 2 * (|x| + |y| - |x + y|)) :=
  Lam_error_box_aux ω hω hω' hRC hGRH

/-- The integrated error required in (3.12), paper (3.23) and the paragraph after it:
`∫∫ |Wker| |Lam - Mmain| ≪ q^(1-ω+ε)`. Proof: inside the box `Lam_error_box` times `Wker_bound`
leaves `exp(-(π/2 - 1/3)|x+y|)` and costs a power of `log 2q`; outside the box the trivial bounds
(`logDeriv_LFunction_bound`, `Zmix_bound`, `Xqe_line_bound`, `Cq_line_bound`) give `q^(1+ε)` and
the kernel gives `q^(-6)`. -/
theorem error_integral (ω : ℝ) (hω : 0 < ω) (hω' : ω ≤ 1 / 2) (hRC : RC ω) (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ ∀ η : ℝ, 0 < η → η < η₁ →
      ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
        MeasureTheory.Integrable (fun p : ℝ × ℝ => ‖Wker (sg η p.1) (sg η p.2)‖ *
          ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖) ∧
        ∫ p : ℝ × ℝ, ‖Wker (sg η p.1) (sg η p.2)‖ *
          ‖Lam q (sg η p.1) (sg η p.2) - Mmain η q (sg η p.1) (sg η p.2)‖ ≤
            C * (q : ℝ) ^ (1 - ω + ε) :=
  eti_error_integral_of_box Lam_error_box ω hω hω' hRC hGRH

/-- The main-term integral, paper (3.10), (3.11), (3.13): integrating `Mmain` against the kernel
gives `N φ*(q) Iq`, up to the two terms proportional to `Δ(q)`, which are `O(N^(1+2η) q^ε)`.
Proof: split `M_0 A - M_1 B = (φ*/2)(A - B) + (Δ/2)(A + B)`; (3.11) from `Xqe_closed_form` and the
zeta functional equation (`riemannZeta_one_sub`) turns the first part into
`φ* q^(-z) Γ(1-s) Γ(1-t)/Γ(1-z) · D_q(z)`; change variables `(x,y) ↦ (x, x+y)`, `barnes_special`;
the `Δ` parts by `Zmix_bound`, `Xqe_line_bound`, `Cq_line_bound`, `Wker_bound`, `|Δ| ≤ 2`. -/
theorem main_integral (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 1 < q → ∀ N : ℕ, 1 ≤ N →
      MeasureTheory.Integrable
          (fun p : ℝ × ℝ => kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) ∧
        ‖(1 / (2 * (Real.pi : ℂ))) ^ 2 *
              (∫ p : ℝ × ℝ, kerN η N p * Mmain η q (sg η p.1) (sg η p.2)) -
            (N : ℂ) * (((phiStar q : ℕ) : ℂ) * Iq η q N)‖ ≤
          C * (N : ℝ) ^ (2 * η) * (N : ℝ) * (q : ℝ) ^ ε :=
  etm_main_integral η hη hη'

end GouB2
