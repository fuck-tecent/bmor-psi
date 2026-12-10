import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ArithmeticAux5

/-!
Family ARITHMETIC: the weight `wt`, character orthogonality grouped by conductor (paper (3.1) and
the first paragraph of the proof of (3.12)), and elementary divisor bounds. No GRH, no analysis
beyond dominated convergence.
-/

namespace GouB2

/-- The weight selects `m + n = N` exactly (paper (3.19)-(3.20)): `wt k = [k = 1]` for natural `k`,
and `|wt x| ≤ exp(20(1-x))`. Proof: Fourier coefficients of the triangle function; triangle inequality. -/
theorem wt_props :
    (∀ k : ℕ, wt (k : ℝ) = if k = 1 then 1 else 0) ∧
      (∀ x : ℝ, ‖wt x‖ ≤ Real.exp (20 * (1 - x))) := by
  exact wt_props_aux

/-- `Schi χ N` is the double sum of `Λ(m) χ(m) Λ(n) conj χ(n) wt((m+n)/N)`; left side of (3.20)
for one character. Proof: expand the two series `Psi`, integrate termwise (dominated convergence,
all terms bounded by `Λ(m) Λ(n) exp(20 - 20 (m+n)/N)`). -/
theorem Schi_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) (hN : 1 ≤ N) :
    HasSum (fun p : ℕ × ℕ =>
        ((ArithmeticFunction.vonMangoldt p.1 : ℝ) : ℂ) * χ (p.1 : ZMod q) *
          (((ArithmeticFunction.vonMangoldt p.2 : ℝ) : ℂ) * (star χ) (p.2 : ZMod q)) *
          wt (((p.1 + p.2 : ℕ) : ℝ) / (N : ℝ)))
      (Schi χ N) := by
  exact Schi_eq_tsum_aux χ N hN

/-- Orthogonality grouped by primitive conductor, paper (3.1): summing `χ(-1) χ(m) conj χ(n)` over
all primitive characters of all conductors `q ∣ N` gives `φ(M) [M ∣ m+n]`, where `M` is the largest
divisor of `N` coprime to `mn`. Proof: `Σ* χ(a) = Σ_{d ∣ q} μ(q/d) φ(d) [a ≡ 1 mod d]` (Moebius
inversion over conductors, Mathlib `DirichletCharacter.conductor`, `changeLevel`), then sum over `q`. -/
theorem detectSum_eq (N m n : ℕ) (hN : 0 < N) :
    detectSum N m n =
      if coprimePart N (m * n) ∣ m + n then ((Nat.totient (coprimePart N (m * n)) : ℕ) : ℂ) else 0 := by
  exact detectSum_eq_aux N m n hN

/-- The pairs with `(mn, N) > 1` are negligible (replaces the omitted Euler factor analysis in the
proof of (3.12)): their weighted contribution is `O_ε(φ(N) N^ε)`. Proof: such `m` or `n` is a power
of a prime `p ∣ N`; count the other variable in a progression modulo `N / p^v`; total `≪ φ(N) log^6 N`. -/
theorem discrepancy_bound :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      Summable (fun p : ℕ × ℕ => discTerm N p.1 p.2) ∧
        ∑' p : ℕ × ℕ, discTerm N p.1 p.2 ≤ C * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
  exact discrepancy_bound_aux

/-- Detection of `m + n = N` (paper (3.1), (3.20)): `φ(N)` times the Goldbach sum equals the sum of
`Tq q N` over the conductors `q ∣ N`, up to `O_ε(φ(N) N^ε)`.
Proof: `Schi_eq_tsum`, `detectSum_eq`, `wt_props`, `discrepancy_bound`, and the `O(log^4 N)` pairs
`m + n = N` with `(mn, N) > 1`. -/
theorem detection :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ‖((Nat.totient N : ℕ) : ℂ) * ((gsum N : ℝ) : ℂ) - ∑ q ∈ N.divisors, Tq q N‖ ≤
        C * (Nat.totient N : ℝ) * (N : ℝ) ^ ε := by
  exact detection_aux

/-- Divisor bound: `Σ_{q ∣ N} q^κ ≤ C_ε N^(κ+ε)`; used for the sum of the ratios errors over
conductors (after (3.13)). Proof: `q^κ ≤ N^κ` and `τ(N) ≪_ε N^ε`. -/
theorem divisor_sum_rpow_le :
    ∀ κ : ℝ, 0 ≤ κ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ q ∈ N.divisors, (q : ℝ) ^ κ ≤ C * (N : ℝ) ^ (κ + ε) := by
  exact divisor_sum_rpow_le_aux

/-- `N/φ(N) ≪_ε N^ε`, used when dividing by `φ(N)` in the proof of (3.12).
Proof: `N/φ(N) = Π_{p ∣ N} (1 - 1/p)^(-1) ≤ 2^ω(N) ≤ τ(N)`. -/
theorem totient_lower :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ≤ C * (N : ℝ) ^ ε * (Nat.totient N : ℝ) := by
  exact totient_lower_aux

end GouB2
