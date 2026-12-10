import Mathlib

/-!
# Main assembly of KcShiftProp71WeightedCount: interface (KSH)

Karalis--Cleveland, fixed-shift paper v4, Proposition 7.1 (p. 36) and its proof (p. 37 to 38),
which follows Section I.8 of the target paper (Vaughan's identity on rough integers (I.8.1),
Proposition I.8.3 for the Type I part).

The objects `markSet71`, `Aset71`, `Vmass71`, `Ser`, `Sa`, `lhs71`, `main71` are those of the
frozen statement, written as definitions.  The rough parameter of the proof is a number
`ζ'` chosen inside the proof (see scratch/KSH/plan.md, section 8), so the roughness cut `z` is a
free real parameter here.
-/

namespace KcShiftP71

open Finset

section Defs

open Classical

/-! ## The objects of the frozen statement -/

/-- The mark sets `P i` of the frozen statement (up to `⌈exp (2 λ_k)⌉`). -/
noncomputable def markSet71 (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * lam k)))).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

def InA71 (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet71 k lam i)).card = 1)

/-- The set `A` of the frozen statement. -/
noncomputable def Aset71 (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.ceil (Real.exp (2 * ∑ i ∈ Finset.Icc 1 k, lam i)))).filter (InA71 k lam)

/-- `V = ∏ V_i`. -/
noncomputable def Vmass71 (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet71 k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- The number of scales `S ≤ Σ λ_i / log 2 + 3`. -/
noncomputable def Scl71 (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3

noncomputable def Ser (N : ℤ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.natAbs.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

noncomputable def Sa (N : ℤ) (a : ℕ) : ℝ :=
  Ser N * (∏ p ∈ a.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

/-- The range of `p` and `q` in the frozen statement. -/
noncomputable def rng (x : ℝ) (N : ℤ) : Finset ℕ := Finset.range (Nat.floor (x + (N.natAbs : ℝ)) + 1)

/-- The left side of Proposition 7.1. -/
noncomputable def lhs71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71 k lam, ∑ p ∈ rng x N, ∑ q ∈ rng x N,
    if (Nat.Prime p ∧ Nat.Prime q ∧ u a ≤ (p : ℝ) ∧ (p : ℝ) ≤ v a ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    then Real.log (p : ℝ) * W (q : ℝ) else 0

/-- The main term of Proposition 7.1. -/
noncomputable def main71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : ℝ :=
  ∑ a ∈ Aset71 k lam, Sa N a * ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧ (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-! ## Rough integers and the sums of Vaughan's identity (I.8.1) -/

/-- `R_z(v)`: the indicator of the integers all of whose prime factors exceed `z`. -/
noncomputable def Rz (z : ℝ) (v : ℕ) : ℝ := if v = 1 ∨ z < (v.minFac : ℝ) then 1 else 0

/-- `ν(d) = μ(d) R_z(d)`. -/
noncomputable def nuz (z : ℝ) (d : ℕ) : ℝ := (ArithmeticFunction.moebius d : ℝ) * Rz z d

/-- `c_V(r) = Σ_(ℓ ∣ r, ℓ > V) Λ(ℓ)`. -/
noncomputable def cV (V : ℝ) (r : ℕ) : ℝ :=
  ∑ ℓ ∈ r.divisors.filter (fun ℓ : ℕ => V < (ℓ : ℝ)), ArithmeticFunction.vonMangoldt ℓ

/-- `T₁(F)` of (I.8.1), for `F` supported on `[1, X]`. -/
noncomputable def T1 (X : ℕ) (z U : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor U), nuz z d *
    ∑ g ∈ Finset.Icc 1 X, Rz z g * Real.log (g : ℝ) * F (d * g)

/-- `T₂(F)` of (I.8.1). -/
noncomputable def T2 (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 (Nat.floor U), ∑ ℓ ∈ Finset.Icc 1 (Nat.floor V),
    (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt ℓ * Rz z (d * ℓ) *
      ∑ g ∈ Finset.Icc 1 X, Rz z g * F (d * ℓ * g)

/-- `T₃(F)` of (I.8.1). -/
noncomputable def T3 (X : ℕ) (z U V : ℝ) (F : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 X).filter (fun d : ℕ => U < (d : ℝ)),
    ∑ r ∈ (Finset.Icc 1 X).filter (fun r : ℕ => V < (r : ℝ)),
      nuz z d * cV V r * Rz z r * F (d * r)

/-- The function `F` of the proof of Proposition 7.1 (p. 37):
`F(v) = V⁻¹ Σ_(a ∈ A, q prime, a q = v - N) W(q) 1_(J_a)(v)`. -/
noncomputable def F71 (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ)
    (n : ℕ) : ℝ :=
  (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
    if (Nat.Prime q ∧ ((a : ℤ) * (q : ℤ) = (n : ℤ) - N) ∧ u a ≤ (n : ℝ) ∧ (n : ℝ) ≤ v a)
    then W (q : ℝ) else 0

/-! ## Parameters of the frozen statement -/

noncomputable def B071 (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : ℝ :=
  let F := E + 4 * C - 2 * ζ
  let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F))
  let A₀ := t + 1
  let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3))
    (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / (1 / 11 : ℝ) ^ 3)

/-- The hypotheses of the frozen statement on the parameters. -/
def Hyp71 (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧ 0 < C ∧ 0 < E ∧
    0 < E + 4 * C - 2 * ζ ∧ 1 ≤ k ∧ ι * (k : ℝ) > 2 * (E + 4 * C - 2 * ζ) + ϱ

/-- The family conditions of the frozen statement. -/
def Fam71 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ Real.log x ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- The conditions on `W` and the intervals in the frozen statement. -/
def WJ71 (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (W : ℝ → ℝ) (u v : ℕ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ W t ∧ W t ≤ 1) ∧ (∀ s t : ℝ, s ≤ t → W s ≤ W t) ∧
    (∀ a ∈ Aset71 k lam, 4 * x ^ (3 / 4 : ℝ) ≤ u a ∧ u a ≤ v a ∧ v a ≤ x)

end Defs

/-! ## Block statements -/

/-- (I.8.1): Vaughan's identity on rough integers with cutoffs `U, V ≥ 1`, for every `F`
supported on the integers `v` with `V < v ≤ X`.  This is `VaughanCutoffIdentity` multiplied by
`R_z(v)`, using that `R_z` is completely multiplicative on positive integers. -/
def VaughanRoughStmt : Prop :=
  ∀ (X : ℕ) (z U V : ℝ), 1 ≤ U → 1 ≤ V → ∀ F : ℕ → ℝ,
    (∀ n, F n ≠ 0 → V < (n : ℝ) ∧ 1 ≤ n ∧ n ≤ X) →
    ∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n * Rz z n * F n =
      T1 X z U F - T2 X z U V F + T3 X z U V F

/-- The left side of (I.8.1) is `V⁻¹` times the left side of Proposition 7.1 up to `O(x^(2/3))`:
the prime powers and the primes `p ≤ z` contribute little (p. 37). -/
def LhsStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < ζ' → ζ' < 1 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |Vmass71 k lam * (∑ n ∈ Finset.Icc 1 (Nat.floor x),
        ArithmeticFunction.vonMangoldt n * Rz (Real.exp (Real.log x ^ ζ')) n *
          F71 x N k lam W u v n) - lhs71 x N k lam W u v| ≤ x ^ (2 / 3 : ℝ)

/-- The Type II part (p. 37): `T₃(F) ≪ S x L^(3/2 - C - E/2) log L`, with `U₀ = V₀ = x^(1/10)`
and the rough parameter `ζ' > 1/2`, from Corollary 6.2 (blockII) with `ζβ = ζ'`, `δ = 1/11`. -/
def TypeIIPartStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ), Hyp71 θ₂ ζ ι ϱ C E k →
    max (1 / 2) (max θ₂ ζ) < ζ' → ζ' < 1 → 0 < E + 4 * C - 2 * ζ' →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B071 θ₂ ζ ι ϱ C E k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

/-- The Type I part (7.2) (p. 37 to 38; Proposition I.8.3 at the shift): for every fixed `A`,
`T₁(F) - T₂(F) = V⁻¹ Σ_a S_a(N) Σ_(q prime, a q + N ∈ J_a) W(q) + O(x L^(-A))`. -/
def TypeIPartStmt : Prop :=
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (F71 x N k lam W u v) -
        T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
          (F71 x N k lam W u v) -
        (1 / Vmass71 k lam) * main71 x N k lam W u v| ≤ C₀ * x * Real.log x ^ (-A)

/-- The trivial case `E + 4C ≤ 1` (plan.md section 8): both sides are `O(x L)` and the error term
is at least `S x L log L`. -/
def TrivialCaseStmt : Prop :=
  ∀ (θ₂ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ → ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |lhs71 x N k lam W u v - main71 x N k lam W u v| ≤ C₀ * x * Real.log x

end KcShiftP71
