import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.TypeI.Vaughan

/-! Block (c) of the KC Section 10 cluster (owner KTc): statements.

* `Fcells`: the function `F` of the proof of (10.10)/(10.18), without the factor `V⁻¹`,
  with the weight `log q` already inserted (so `W(q) L = log q`).
* `TypeIStmt u w`: Proposition 8.3 in the form used in Sections 10.5-10.7 (one interval per
  multiplier, Steps 1-5 plus the prime number theorem of Corollary 10.6), for Vaughan
  cutoffs `U₀ = N^u`, `V₀ = N^w` with `u + w < 1/2`.
* `TypeIICellsStmt ζ u w`: the Type II part of the proof of Proposition 10.20 (all dyadic
  pairs together), the input expected from block (b) via Lemma 10.19.
* The assembly `prop1020_of_parts` (file `Assembly.lean`) derives `KcThm114.Prop1020Stmt`. -/

namespace KcSec10.TypeI

open Finset
open Classical

/-- `F(v) = ∑_{a ∈ S, a ∣ N - v, v ∈ J a, (N - v)/a prime} log((N - v)/a)`. -/
noncomputable def Fcells (N : ℕ) (S : Finset ℕ) (J : ℕ → ℝ × ℝ) (v : ℕ) : ℂ :=
  ∑ a ∈ S.filter (fun a => v ≤ N ∧ a ∣ N - v ∧ Nat.Prime ((N - v) / a) ∧
      (J a).1 ≤ (v : ℝ) ∧ (v : ℝ) ≤ (J a).2),
    ((Real.log (((N - v) / a : ℕ) : ℝ) : ℝ) : ℂ)

/-- Type I (Proposition 8.3 with Corollary 10.6's prime number theorem), per-multiplier
intervals, cutoffs `U₀ = N^u`, `V₀ = N^w`.  The intervals are only required to keep
`v = N - a q` above `V₀` and the prime `q` above `N^(1/2)` (remark (8.2)). -/
def TypeIStmt : Prop :=
  ∀ u w : ℝ, 0 < u → 0 < w → u + w < 1 / 2 →
  ∀ θ₂ ζ : ℝ, 0 < θ₂ → θ₂ < ζ → ζ < 1 → ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 2 ≤ B → ∀ A : ℝ, 0 < A →
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ S : Finset ℕ, S ⊆ (Finset.Icc 1 N).filter (KcThm26.InA N k lam) →
  ∀ J : ℕ → ℝ × ℝ, (∀ a ∈ S, (N : ℝ) ^ w < (J a).1 ∧
      (a : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) < (N : ℝ) - (J a).2) →
    ‖T1 (Real.exp (Real.log (N : ℝ) ^ ζ)) N ⌊(N : ℝ) ^ u⌋₊ (Fcells N S J) -
        T2 (Real.exp (Real.log (N : ℝ) ^ ζ)) N ⌊(N : ℝ) ^ u⌋₊ ⌊(N : ℝ) ^ w⌋₊ (Fcells N S J) -
        ((∑ a ∈ S, KcThm114.Sa N a * max 0 ((J a).2 - (J a).1) / (a : ℝ) : ℝ) : ℂ)‖ ≤
      C * (N : ℝ) * Real.log (N : ℝ) ^ (-A)

/-- Type II part of Proposition 10.20 for the standard family: for the cells of a segment
`T = [Pm, Pp]` with `w(T,l) ≤ l L^(γ+1/2)` and intervals kept in `[ηN, (1-η)N]`,
`η = L^(-(4γ+3))`, the sum `T₃(F)` is `O(w(T,l) L^(-γ))`.  The roughness exponent `ζ` of
the Vaughan identity depends on `γ, k` (the paper takes `ζ = 1 - C`); the cutoffs are
`U₀ = N^u`, `V₀ = N^w` (Section 8: `u = w = 1/10`). -/
def TypeIICellsStmt (u w : ℝ) : Prop :=
  KcThm114.Hyp11w → ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
    ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧ ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ∀ Pm Pp l : ℝ, 0 ≤ Pm → Pm < Pp → Pp ≤ (N : ℝ) → 1 ≤ l → l ≤ Pp - Pm →
        KcThm114.wTl N Pm Pp l ≤ l * Real.log (N : ℝ) ^ (γ + 1 / 2) →
        ∀ S : Finset ℕ, S ⊆ KcThm114.Aset N k (KcThm114.stdLam N B) →
        ∀ J : ℕ → ℝ × ℝ, KcThm114.CellChoice S Pm Pp l J →
          (∀ a ∈ S, (N : ℝ) * Real.log (N : ℝ) ^ (-(4 * γ + 3)) ≤ (J a).1 ∧
            (J a).2 ≤ (N : ℝ) - (N : ℝ) * Real.log (N : ℝ) ^ (-(4 * γ + 3))) →
          ‖T3 (Real.exp (Real.log (N : ℝ) ^ ζ)) N ⌊(N : ℝ) ^ u⌋₊ ⌊(N : ℝ) ^ w⌋₊ ((N : ℝ) ^ w)
              (Fcells N S J)‖ ≤
            C₀ * Real.log (N : ℝ) ^ (-γ) * KcThm114.wTl N Pm Pp l

end KcSec10.TypeI
