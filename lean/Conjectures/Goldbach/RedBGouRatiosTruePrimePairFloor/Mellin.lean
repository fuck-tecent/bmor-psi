import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux6

/-!
Family MELLIN: passage from the prime sums to integrals of logarithmic derivatives on the line
`Re = 1/2 + η` (double Mellin inversion in the proof of (3.12), kernel (3.22), identity (3.13)).
-/

namespace GouB2

/-- One-variable Mellin inversion with the contour moved to `Re s = 1/2 + η` under GRH:
`Ψ(χ,δ) = [q = 1]/δ - (1/2π) ∫ Γ(s) δ^(-s) L'/L(s,χ) dy`, `s = 1/2 + η + iy`, `Re δ > 0`.
Proof: `exp(-δ m) = (1/2πi) ∫_{(5/4)} Γ(s) (δ m)^(-s) ds` (Mathlib `mellin_inversion`), Dirichlet
series of `-L'/L` (`DirichletCharacter.LSeries_twist_vonMangoldt_eq`), `vertical_shift_pole`
(residue `1/δ` at `s = 1` only for `q = 1`), and `logDeriv_LFunction_bound`. -/
theorem Psi_mellin (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (δ : ℂ) (hδ : 0 < δ.re) :
    MeasureTheory.Integrable
        (fun y : ℝ => Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y)) ∧
      Psi χ δ = (if q = 1 then 1 / δ else 0) -
        (1 / (2 * (Real.pi : ℂ))) *
          ∫ y : ℝ, Complex.Gamma (sg η y) * δ ^ (-(sg η y)) * LD χ (sg η y) :=
  Psi_mellin_aux hGRH η hη hη' q χ hχ δ hδ

/-- Double Mellin representation of the conductor-`q` contribution (`q > 1`), proof of (3.12):
`Tq q N = (1/2π)^2 ∫∫ Wker(s,t) N^(s+t) Lam q s t` over the two lines `Re = 1/2 + η`.
Proof: `Psi_mellin` for `χ` and `star χ`, product of the two integrals, Fubini with the `ξ`-integral
(which produces `Efun(s+t)`), sum over the primitive characters. -/
theorem Tq_double_integral (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (q N : ℕ)
    [NeZero q] (hq : 1 < q) (hN : 1 ≤ N) :
    MeasureTheory.Integrable
        (fun p : ℝ × ℝ => kerN η N p * Lam q (sg η p.1) (sg η p.2)) ∧
      Tq q N = (1 / (2 * (Real.pi : ℂ))) ^ 2 *
        ∫ p : ℝ × ℝ, kerN η N p * Lam q (sg η p.1) (sg η p.2) :=
  Tq_double_integral_aux hGRH η hη hη' q N hq hN

/-- The principal (conductor 1) term of the proof of (3.12): under RH,
`Tq 1 N = N^2 Efun(2) + O_ε(N^(3/2+ε))` (double residue `N^2 W(1,1)`).
Proof: `Psi_mellin` with `q = 1` gives `Ψ(δ) = 1/δ + O(|δ|^(-1/2-ε))` for `δ = cxi ξ / N`;
square and integrate against the Fejer weight. -/
theorem q1_term (hGRH : GRH) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖Tq 1 N - (N : ℂ) ^ 2 * Efun 2‖ ≤ C * (N : ℝ) ^ (1 / 2 + ε) * (N : ℝ) :=
  q1_term_aux hGRH

/-- The inner integral (3.13) for the kernel `Wker` (a case of the first Barnes lemma):
`∫ Γ(s) Γ(1-s) Γ(s-z) Γ(1+z-s) dx = 2π Γ(1+z) Γ(1-z)`, `s = 1/2 + η + ix`, `Re z = 2η`.
Proof: reflection formula turns the integrand into `π^2 / (sin πs · sin π(s-z))`
`= π^2 (cot π(s-z) - cot πs) / sin πz`; or Mellin-Parseval for `1/(1+u)` and `u^z/(1+u)`. -/
theorem barnes_special (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) (w : ℝ) :
    ∫ x : ℝ, Complex.Gamma (sg η x) * Complex.Gamma (1 - sg η x) *
        (Complex.Gamma (sg η x - zl η w) * Complex.Gamma (1 + zl η w - sg η x)) =
      2 * (Real.pi : ℂ) * (Complex.Gamma (1 + zl η w) * Complex.Gamma (1 - zl η w)) :=
  barnes_special_aux η hη hη' w

/-- Decay of the kernel, paper (3.21)-(3.22) and the display after it:
`|Wker(s,t)| ≪ (1+|x|)^η (1+|y|)^η exp(-(π/2)(|x|+|y|) + |x+y|/3)`.
Proof: Stirling (library `norm_complex_gamma_strip_bounds`) and the trivial bound
`|Efun z| ≤ exp(20) exp(|Im z|/3)` for `Re z ≥ 0`, since `|arg (cxi ξ)| ≤ arctan(2π/20) < 1/3`. -/
theorem Wker_bound (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      ‖Wker (sg η x) (sg η y)‖ ≤ C * (1 + |x|) ^ η * (1 + |y|) ^ η *
        Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) :=
  Wker_bound_aux η hη

end GouB2
