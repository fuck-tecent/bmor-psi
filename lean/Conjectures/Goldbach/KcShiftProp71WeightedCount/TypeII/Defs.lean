import Mathlib

/-!
# Block II of KcShiftProp71WeightedCount: interface (draft by KSHa, to be frozen by KSH)

Karalis--Cleveland, fixed-shift paper v4 (Zenodo 24925514), Sections 2 to 6.
Safe form of the Type II estimate: only the bound for c with norm at most 1 is used, so the
quantity sup over Q of the mean of the square of c (paper p. 17) never enters, and the
quantifier pitfall of the refuted frozen statements (thm23 v1, thm112, thm144, prop61 v2)
is avoided.  Forked from KcTargetThm26BilinearV2/Defs.lean, with:
* the shift N is an integer, nonzero, of either sign; the equation is m n - N = a q;
* no Hypothesis P; condition (d*) of Definition 2.1 instead (CondMStar);
* every block carries a weight h on the multipliers, norm at most 1 (Proposition 6.1);
  the indicator of a subset U of A is the special case h = indicator of U;
* the marks are the primes in (exp lam_i, exp (2 lam_i)] up to floor (5x) + natAbs N, exactly as
  in the blockII statement of the skeleton (no primes are removed: they exceed natAbs N).
-/

namespace KcShiftTII

open Finset Complex

section Defs

open Classical

/-! ## Families, multipliers, weights -/

/-- The mark sets `P i` (paper p. 17, Section 2.1), as in the blockII statement. -/
noncomputable def markSet (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

/-- Membership in `A`: one mark from each `P i`. -/
def InA (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet x N k lam i)).card = 1)

/-- `V = ∏ V_i`. -/
noncomputable def Vmass (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet x N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- The set `A`, as `Aset` of the blockII statement. -/
noncomputable def Aset (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (InA x N k lam)

/-- The elements of `A` in `[Y, 4Y]`. -/
noncomputable def AY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InA x N k lam)

/-- The function `G^h_c` of Section 6 (paper p. 34), with `G^h_c(u) = 0` for `u ≤ 0`. -/
noncomputable def Gh (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (h c : ℕ → ℂ) (u : ℤ) : ℂ :=
  if 0 < u then
    (1 / (Vmass x N k lam : ℂ)) *
      ∑ a ∈ (Aset x N k lam).filter (fun a => a ∣ u.toNat), h a * c (u.toNat / a)
  else 0

/-- The bound `S ≤ Σ λ_i / log 2 + 3` for the number of scales. -/
noncomputable def Sbound (k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3

/-! ## Parameters of Theorem 2.3 (paper p. 19) -/

noncomputable def Fpar (C E ζ ζβ : ℝ) : ℝ := E + 4 * C - ζ - ζβ

noncomputable def tpar (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  Fpar C E ζ ζβ + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - Fpar C E ζ ζβ))

noncomputable def A0par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ := tpar C E ζ ζβ ι ϱ k + 1

noncomputable def A1par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 + 2 * C + 2) / 2

noncomputable def A2par (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0par C E ζ ζβ ι ϱ k + 1 + A0par C E ζ ζβ ι ϱ k + 4 * C + 4) / 2

noncomputable def B0par (δ C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A0par C E ζ ζβ ι ϱ k + 3))
      (10 * (2 * (k : ℝ) + 3 * A0par C E ζ ζβ ι ϱ k + 1 + tpar C E ζ ζβ ι ϱ k + 2)))
    (600 * (4 * A2par C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3)

/-- The parameter conditions: (I.2.2) with `1/2 < ζ`, `δ ∈ (0, 1/2]`, `C, E > 0`,
`ζβ ∈ {0, ζ}`, `F > 0`, `ι k > 2F + ϱ` (paper p. 19). -/
def ParamHyp (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 1 / 2 < ζ ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ 0 < E ∧ (ζβ = 0 ∨ ζβ = ζ) ∧ 0 < Fpar C E ζ ζβ ∧ 1 ≤ k ∧
    ι * (k : ℝ) > 2 * Fpar C E ζ ζβ + ϱ

/-! ## Data of Theorem 2.3 -/

/-- Admissible family at `x` with mark exponent `B₀` (paper p. 17). -/
def Family (x : ℝ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log x) ≤ lam 1 ∧ lam k ≤ Real.log x ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- Ranges: `M₁, M₂ ≥ x^δ`, `x^(3/4) ≤ X = M₁ M₂ ≤ x`, `(a, b] ⊆ (M₁, 2M₁]`,
`(c₂, d₂] ⊆ (M₂, 2M₂]`. -/
def Ranges (x δ : ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ δ ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    M₁ ≤ a ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ d₂ ≤ 2 * M₂

/-- Conditions (a) and (b) of Theorem 2.3 (paper p. 19). -/
def Coeffs (x : ℝ) (N : ℤ) (C ζ ζβ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  (∀ m, ‖α m‖ ≤ Real.log x ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log x ^ C) ∧
    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ))) →
      α m = 0) ∧
    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0)

/-- All data of Theorem 2.3 except (d*). -/
def TIIData (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ δ C ζ ζβ : ℝ)
    (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  Family x k lam B₀ θ₂ ∧ Ranges x δ M₁ M₂ a b c₂ d₂ ∧ Coeffs x N C ζ ζβ a b c₂ d₂ α β

/-- Condition (d*) = `M*(α; A₀, A₁)` of Definition 2.1 (paper p. 17): moduli up to
`natAbs N * L^A₀`, twists up to `x^3`.  KcShiftLem22 gives it for the twisted Moebius
coefficients with a constant in front, which is absorbed by enlarging `A₁`. -/
def CondMStar (x : ℝ) (N : ℤ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q),
    (q : ℝ) ≤ (N.natAbs : ℝ) * Real.log x ^ A₀ →
    ∀ t : ℝ, |t| ≤ x ^ 3 → ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log x ^ (-A₁)

/-! ## The square and the kernels (Section 3, paper p. 21 to 23) -/

/-- `S_Y(q)` of Section 3.1 with the weight `h`, without the factor `V⁻¹`. -/
noncomputable def SY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y q : ℕ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ m ∈ I₁,
    ∑ n ∈ I₂.filter (fun n => ((m * n : ℕ) : ℤ) - N = (a : ℤ) * (q : ℤ)),
      ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n

/-- `Q_Y` of (3.1), without `V⁻²`; the cofactors satisfy `q ≤ 5X/Y ≤ 5x`. -/
noncomputable def QY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (h : ℕ → ℂ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 (Nat.floor (5 * x)), ‖SY x N k lam η h I₁ I₂ α β Y q‖ ^ 2

/-- The major arcs `M` (Section I.3, unchanged at the shift, paper p. 22). -/
noncomputable def majorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}

/-- The kernel `H^maj_N(t'; a, b)` of (3.4) (paper p. 22), `t' = b m n - a r s`. -/
noncomputable def Hmaj (x : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if N ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (majorArcs (Real.log x) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- `Q^maj_Y` of (3.4) with the weight `h(a) conj(h(b))`, without `V⁻²`. -/
noncomputable def QmajY (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * star (h b) *
      α m * star (α r) * β n * star (β s) *
      Hmaj x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

/-- The terms of `Q_Y` for one pair `a, b`, with absolute values on the coefficients:
the tuples with `(m n - N)/a = (r s - N)/b` a positive integer. -/
noncomputable def QpairAbs (N : ℤ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (a b : ℕ) : ℝ :=
  ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    if 0 < ((m * n : ℕ) : ℤ) - N ∧ (a : ℤ) ∣ ((m * n : ℕ) : ℤ) - N ∧
        (b : ℤ) ∣ ((r * s : ℕ) : ℤ) - N ∧
        (((m * n : ℕ) : ℤ) - N) / (a : ℤ) = (((r * s : ℕ) : ℤ) - N) / (b : ℤ)
    then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0

/-- The terms of `Q^maj_Y` with absolute values on coefficients and kernel, restricted to the
tuples `(a, b, m, r, n, s)` satisfying `sel`. -/
noncomputable def QmajAbsSel (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ) (Y : ℕ) (sel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) : ℝ :=
  ∑ a ∈ AY x N k lam Y, ∑ b ∈ AY x N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    if sel a b m r n s then
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) *
        ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ *
        ‖Hmaj x N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b‖
    else 0

end Defs

/-! ## Bumps and cutoffs (copied from KcTargetThm26BilinearV2/Defs.lean) -/

/-- The smooth bump `ϕ`. -/
def IsBump (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1)

/-- The cutoff `ψ₁`. -/
def IsCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
    (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)

/-- The weight `ρ` of Section 4.1 (paper p. 24): smooth, values in `[0, 1]`, equal to 1 on
`[1, 16]`, supported in `[1/2, 32]`. -/
def IsRho (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧ (∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1) ∧ (∀ w, 1 ≤ w → w ≤ 16 → ρ w = 1) ∧
    (∀ w, w ≤ 1 / 2 ∨ 32 ≤ w → ρ w = 0)

/-- Smooth step. -/
noncomputable def rho (y : ℝ) : ℝ := Real.smoothTransition (y - 1)

/-- The bump `ϕ(y) = ρ(y) - ρ(y/2)`; its dilates by powers of 2 telescope to 1 on `[2, ∞)`. -/
noncomputable def bump0 (y : ℝ) : ℝ := rho y - rho (y / 2)

/-- `e(u) = exp(2 π i u)`. -/
noncomputable def ee (u : ℝ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (u : ℂ))

/-! ## Block statements -/

/-- Theorem 2.3 with the weight `h` (paper p. 19, and Proposition 6.1 on p. 34), safe form:
`|Σ α_m β_n G^h_c(mn - N)| ≪ S X L^(-E/2)` for every `c` with norm at most 1. -/
def Thm23hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2))

/-- Section 3.1, (3.1) and (3.2) (paper p. 21): Cauchy's inequality in `q` with
`Σ_{q ≤ 5X/Y} |c(q)|² ≤ 5X/Y` and the decomposition into the scales `Y = 2^j` with the bump
`bump0`; the number of scales with `A ∩ [Y, 4Y]` nonempty is at most `Sbound`. -/
def SquareStmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ))

/-- Lemma 3.2 (common marks, diagonal included; paper p. 21 to 22): if `B₀ ≥ E + 4C + 3`,
the pairs `a, b` with a common prime factor contribute `O(X Y L^(-E))` to `V⁻² Q_Y`. -/
def Lem32Stmt : Prop :=
  ∀ (θ₂ ζ δ C E ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 2 ≤ B₀ → E + 4 * C + 3 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    (∑ a' ∈ AY x N k lam Y, ∑ b' ∈ (AY x N k lam Y).filter (fun b' => ¬ Nat.Coprime a' b'),
        QpairAbs N (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β a' b') ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Lemma 3.5 (fixed pair; paper p. 22 to 23): (i) if `b u - a l = t N` is solvable then
`gcd(a, b) ∣ t`; (ii) the tuples with `b m n - a r s = t N` contribute
`≪ gcd(a, b) (X/Y) L^(4C+3)`, the constant depending on `k` only (and on the fixed data). -/
def Lem35Stmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → ∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, ∀ t : ℤ,
    ((∃ u l : ℤ, (b' : ℤ) * u - (a' : ℤ) * l = t * N) → ((Nat.gcd a' b' : ℕ) : ℤ) ∣ t) ∧
    (∑ m ∈ Finset.Ioc a b, ∑ r ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
        if (b' : ℤ) * m * n - (a' : ℤ) * r * s = t * N
        then ‖α m‖ * ‖α r‖ * ‖β n‖ * ‖β s‖ else 0) ≤
      C' * (Nat.gcd a' b' : ℝ) * ((M₁ : ℝ) * (M₂ : ℝ)) / (Y : ℝ) * Real.log x ^ (4 * C + 3)

/-- Lemma 3.6 (exceptional endpoints; paper p. 23), with (3.5): for coprime `a, b` and `m, r`
rough, (i) `b m n - a r s = (b - a) N` forces `gcd(b, s) = gcd(a, n) = 1`; (iii) `b m n = a r s`
forces `b ∣ s` and `a ∣ n`; (ii) the terms with `gcd(b, s) > 1` or `gcd(a, n) > 1` contribute
`O(X Y L^(4C+3+3A₀-B₀))` to `Q^maj,abs_Y`. -/
def Lem36Stmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ A₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < A₀ → 3 * A₀ + 2 ≤ B₀ → 1 ≤ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y →
    (∀ a' ∈ AY x N k lam Y, ∀ b' ∈ AY x N k lam Y, Nat.Coprime a' b' →
      ∀ m ∈ Finset.Ioc a b, ∀ r ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, ∀ s ∈ Finset.Ioc c₂ d₂,
        α m ≠ 0 → α r ≠ 0 → β n ≠ 0 → β s ≠ 0 →
        ((b' : ℤ) * m * n - (a' : ℤ) * r * s = ((b' : ℤ) - (a' : ℤ)) * N →
          Nat.gcd b' s = 1 ∧ Nat.gcd a' n = 1) ∧
        (b' * m * n = a' * r * s → b' ∣ s ∧ a' ∣ n)) ∧
    QmajAbsSel x N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y
        (fun a' b' _ _ n s => Nat.Coprime a' b' ∧ (1 < Nat.gcd b' s ∨ 1 < Nat.gcd a' n)) ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (4 * C + 3 + 3 * A₀ - B₀)

/-- Lemma 4.1 (frequencies of the archimedean factor; paper p. 24 to 25):
`K_λ(w, w') = ψ₁(Ξ(w - w')) e(λ Ξ (w - w')) ρ(w) ρ(w')` is a Fourier integral in
`w^(iτ₁) w'^(iτ₂)` with density bounded by
`C_ρ/|Ξ| (1 + |τ₁+τ₂|/Λ)^(-4) (1 + |τ₁-τ₂|/(Λ|Ξ|))^(-4)`, `Λ = 1 + |λ|`. -/
def Lem41Stmt : Prop :=
  ∀ (ψ ρ : ℝ → ℝ), IsCutoff ψ → IsRho ρ →
  ∃ Cρ : ℝ, 0 < Cρ ∧ ∀ Ξ : ℝ, 10 ≤ |Ξ| → ∀ lamv : ℝ,
    ∃ F : ℝ × ℝ → ℂ, Continuous F ∧ MeasureTheory.Integrable F ∧
      (∀ w w' : ℝ, 0 < w → 0 < w' →
        ((ψ (Ξ * (w - w')) * ρ w * ρ w' : ℝ) : ℂ) * ee (lamv * Ξ * (w - w')) =
          ∫ p : ℝ × ℝ, F p * ((w : ℂ) ^ (Complex.I * (p.1 : ℂ))) *
            ((w' : ℂ) ^ (Complex.I * (p.2 : ℂ)))) ∧
      ∀ τ₁ τ₂ : ℝ, ‖F (τ₁, τ₂)‖ ≤
        Cρ / |Ξ| * ((1 + |τ₁ + τ₂| / (1 + |lamv|)) ^ 4)⁻¹ *
          ((1 + |τ₁ - τ₂| / ((1 + |lamv|) * |Ξ|)) ^ 4)⁻¹

/-- Proposition 3.3 with the weight `h` (major arcs; statement p. 22, proof Section 4,
p. 24 to 29, and Proposition 6.1 p. 34): under (d*), `|V⁻² Q^maj_Y| ≪ X Y L^(-E)`. -/
def Prop33hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Proposition 3.4 with the weight `h` (minor arcs; statement p. 22, proof Section 5,
p. 29 to 34, and Proposition 6.1 p. 34 to 35): `|V⁻² (Q_Y - Q^maj_Y)| ≪ X Y L^(-E)`,
from (a) and (b) only.  Internal split to be fixed later by KSH. -/
def Prop34hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0par C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-! ## Section 5 (minor arcs): objects of the split of Prop34h

Forked from KcTargetThm26BilinearV2/Minor/Interface.lean (namespace KcThm26) with:
the shift `N : ℤ`; `L = log x`; the marks `markSet x N`; the fibres `g` run over
`range (natAbs N)`; the target conditions `x₂ y₂ < N`, `N ≤ Y M₁ M₂` are replaced by the ranges
of Theorem 2.3; the position box of the model has the radius `Wbox` (paper: `2^18 R H`,
`H = D Y`) and the second position condition is the one of (5.4), with `+ N w₂ / x₁`. -/

section Minor

open Classical

/-- `J = ⌊L^ι⌋` (Section I.5.1). -/
noncomputable def Jpar (x ι : ℝ) : ℕ := ⌊Real.log x ^ ι⌋₊

/-- `R`, a power of 2 of size about `L^ϱ` (as in the target fork; the paper has `⌈L^ϱ/2⌉`). -/
noncomputable def Rpar (x ϱ : ℝ) : ℕ := 2 ^ ⌊(ϱ * Real.log (Real.log x) / Real.log 2)⌋₊

/-- The paper radius `2^18 R H` of the position box, `H = D Y` (Definition 5.3, p. 32). -/
def Wpar (R D Y : ℕ) : ℤ := 2 ^ 18 * (R : ℤ) * (D : ℤ) * (Y : ℤ)

/-- Products of `m` marks from each `P i`. -/
def isProdCard (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (m c : ℕ) : Prop :=
  ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (markSet x N k lam i).powersetCard m) ∧
    c = ∏ i, ∏ p ∈ S i, p

/-- Products of one mark from each `P i`, `i ∈ U`. -/
def isProdOn (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (U : Finset (Fin k)) (n : ℕ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ markSet x N k lam i) ∧ n = ∏ i ∈ U, f i

/-- Distance to the nearest integer. -/
noncomputable def distInt (u : ℝ) : ℝ := |u - (round u : ℝ)|

/-- The minor arcs. -/
noncomputable def minorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ := Set.Icc (0 : ℝ) 1 \ majorArcs L A₀ Y

/-- The kernel `H^min_N`. -/
noncomputable def Hmin (x : ℝ) (N : ℤ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if N ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / N - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- The kernel in relative coordinates (no shift). -/
noncomputable def HminRel (x : ℝ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (u : ℤ) (a b : ℕ) : ℂ :=
  ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
    MeasureTheory.integral (MeasureTheory.volume.restrict (minorArcs (Real.log x) A₀ Y))
      (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
        (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))

/-- `κ_J = ((J+1)!)^k / V^(J+1)`. -/
noncomputable def kappaJ (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J : ℕ) : ℝ :=
  ((Nat.factorial (J + 1) : ℝ) ^ k) / (Vmass x N k lam ^ (J + 1))

/-- The box `B = [U, 16U] × [M₂, 2M₂]`, `U = H M₁`, `H = D Y` (Section 5.1, p. 30). -/
def boxD (D Y M₁ M₂ : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc (D * Y * M₁) (16 * D * Y * M₁) ×ˢ Finset.Icc M₂ (2 * M₂)

/-- The class of `v` modulo the shift: `y ≡ g x (mod N)` and the completion is primitive. -/
def inFiber (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : Prop :=
  N ∣ (v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ) ∧
    Int.gcd (v.1 : ℤ) (((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N) = 1

/-- The states of the fibre `g`: positions in the box with a product of `J+1` marks
dividing the first coordinate. -/
noncomputable def stateSet (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ g : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  ((boxD D Y M₁ M₂).filter (inFiber N g)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c)).image
      (fun c => (v, c)))

/-- The phase of a position in the fibre `g`. -/
noncomputable def rFib (N : ℤ) (g : ℕ) (v : ℕ × ℕ) : ℝ :=
  (((((v.2 : ℤ) - (g : ℤ) * (v.1 : ℤ)) / N : ZMod v.1)⁻¹).val : ℝ) / (v.1 : ℝ)

/-- The good states, tests (G1) and (G2) of Section I.5.3. -/
def goodState (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AY x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      (Y : ℝ) ^ (-(7 : ℝ) / 10) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOn x N k lam (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOn x N k lam (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSet x N k lam i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter
      (fun b => b ∈ AY x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

/-- The transition `T` of (I.5.7) with the weight `h(a) conj(h(b))` (Proposition 6.1). -/
noncomputable def KT (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ AY x N k lam Y ∧ a ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass x N k lam) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
      Hmin x N ψ A₀ Y (detv / (d : ℤ)) a b
  else 0

/-- The operator `A = G T G` (good-state projection). -/
noncomputable def KA (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodState x N k lam D Y u.2 (rFib N g u.1) ∧ goodState x N k lam D Y u'.2 (rFib N g u'.1)
  then KT x N k lam η ψ A₀ h J D Y u u' else 0

/-- The endpoint vector `f_D`. -/
noncomputable def fD (x ζ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) (u : (ℕ × ℕ) × ℕ) : ℂ :=
  if (u.1.1 / u.2) ∈ (Finset.Ioc a b).filter
        (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)) ∧
      u.1.2 ∈ Finset.Ioc c₂ d₂
  then α (u.1.1 / u.2) * β u.1.2 else 0

/-- Powers of the operator `A` on the fibre `g`. -/
noncomputable def Apow (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
      KA x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

/-- The moment `T_R` of (I.5.10). -/
noncomputable def TR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJ x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
        Apow x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

/-- The relative phase of a relative vector `w`. -/
noncomputable def rRel (w : ℤ × ℤ) (r : ℝ) : ℝ :=
  (-(Int.gcdB w.1 w.2 : ℝ) + r * (Int.gcdA w.1 w.2 : ℝ)) / ((w.1 : ℝ) + r * (w.2 : ℝ))

/-- The relative states of the model `Z♯₀` (Definition 5.3, p. 32), box radius `Wbox`,
with the position conditions (5.4) in the variables `x₁ = U s`, `y₁ = M₂ t₀`, written in the
convention of `rFib` and `HminRel` (base of determinant `-N`, as in the target fork; v3),
so that the second coordinate is `y τ - N w₂ / x`. -/
noncomputable def relStates (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCard x N k lam (J + 1)))).filter
    (fun sc => goodState x N k lam D Y sc.2 (rRel sc.1 r))

/-- Closed relative paths of length `2R`. -/
def validLoop (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (R D Y : ℕ)
    (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * R),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ AY x N k lam Y ∧ (u'.2 / d) ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- The model moment `M_R(x₁, y₁, r)` (Definition 5.3 and Definition I.7.1), with the weight
`h(a) conj(h(b))` on each edge. -/
noncomputable def MR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      relStates x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoop x N k lam R D Y),
    (kappaJ x N k lam J : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * R),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass x N k lam) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
          HminRel x ψ A₀ Y ((-detw) / (d : ℤ)) a b)

/-- The scale data of Section 5: `M₁, M₂ ≥ x^δ`, `x^(3/4) ≤ M₁ M₂ ≤ x`, `A ∩ [Y, 4Y]`
nonempty, `exp(J λ₁)/2 ≤ D ≤ (4Y)^(2J)`. -/
def MinorRanges (x δ : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J M₁ M₂ Y D : ℕ) : Prop :=
  x ^ δ ≤ (M₁ : ℝ) ∧ x ^ δ ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    1 ≤ Y ∧ (AY x N k lam Y).Nonempty ∧
    1 ≤ D ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) ∧ D ≤ (4 * Y) ^ (2 * J)

/-- The parameter conditions (I.2.2) used in Section 5. -/
def MinorParamHyp (θ₂ ζ ι ϱ : ℝ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂

/-- The matrices `((x, c), (y, d))` of the fibre count, as in ChowlaFiber.region and
ChowlaFiber.primitiveLineRegion: `x ∈ [A a₁, A a₂]`, `y ∈ [B b₁, B b₂]`,
`c ∈ [c₁ x, c₂ x]`, determinant `x d - c y = D`, primitive top row, and the line conditions
`p ∣ ap p x + bp p c` for `p ∣ S`. -/
noncomputable def fiberRegion (Dt : ℤ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (S : ℕ) (ap bp : ℕ → ℤ)
    (Wd : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  ((Finset.Icc (⌈A * a₁⌉) (⌊A * a₂⌋) ×ˢ Finset.Icc (-Wd) Wd) ×ˢ
      (Finset.Icc (⌈B * b₁⌉) (⌊B * b₂⌋) ×ˢ Finset.Icc (-Wd) Wd)).filter (fun M =>
    M.1.1 ≠ 0 ∧ c₁ * (M.1.1 : ℝ) ≤ (M.1.2 : ℝ) ∧ (M.1.2 : ℝ) ≤ c₂ * (M.1.1 : ℝ) ∧
    M.1.1 * M.2.2 - M.1.2 * M.2.1 = Dt ∧ IsCoprime M.1.1 M.1.2 ∧
    ∀ p ∈ S.primeFactors, (p : ℤ) ∣ ap p * M.1.1 + bp p * M.1.2)

end Minor

/-! ### The split of Prop34h -/

/-- Proposition I.6.1 / Corollary I.6.3 at the shift (Section 5.3, p. 31), in the form of
ChowlaFiber.primitive_matrix_estimate, for a determinant of either sign.  The entry `d` is
determined by the other three entries, so the window `[-Wd, Wd]` with `Wd` large only
makes the set finite; the statement is for every `Wd ≥ 32 (A + 1) (B + 1)`. -/
def FiberEquiShiftStmt : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (Dt : ℤ) (S : ℕ) (A B a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) (ap bp : ℕ → ℤ) (Wd : ℤ),
    Dt ≠ 0 → 0 < S → 0 < A → 0 < B → (Dt.natAbs : ℝ) ≤ A * B →
    Squarefree S → S.Coprime Dt.natAbs → (S : ℝ) ≤ min A B ^ (1 / 64 : ℝ) →
    (∀ p ∈ S.primeFactors, ¬ ((p : ℤ) ∣ ap p ∧ (p : ℤ) ∣ bp p)) →
    1 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ 16 → 1 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ 16 →
    0 ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ 1 → 32 * (A + 1) * (B + 1) ≤ (Wd : ℝ) →
    |((fiberRegion Dt A B a₁ a₂ b₁ b₂ c₁ c₂ S ap bp Wd).card : ℝ) -
      A * B * ((6 / Real.pi ^ 2) * (a₂ - a₁) * (b₂ - b₁) * (c₂ - c₁) *
        (∏ p ∈ S.primeFactors, (1 : ℝ) / ((p : ℝ) + 1)))| ≤
      C * (S : ℝ) ^ 4 * A * B * (Dt.natAbs.divisors.card : ℝ) ^ 3 * min A B ^ (-1 / 8 : ℝ)

/-- Lemma I.5.4 at the shift (removal of the bad states, Section 5.5, p. 33), forked from
KcThm26.MinBadStmt, with the weight `h`.  Stated with the parameters of Theorem 2.3
(`A₀ = A0par`, marks `B0par ≥ 12 (2kι + E + 4C + 3A₀ + 3)`), as used in the paper.
v3: the bound for each scale `D` carries `L^(-(E+1))`, so that the sum over the at most
`L^(θ₂ + ι) ≤ L` dyadic scales `D` gives the paper's `O(X Y L^(-E))`; the bad states have mass
at most `exp(-λ₁/4) ≤ L^(-B0par/4)`, which leaves room for the extra factor. -/
def MinBadShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let pairT : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α β u) * KT x N k lam η ψ A₀ h J D Y u u' *
          fD x ζ a b c₂ d₂ α β u'
    let pairA : ℂ := ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam J : ℂ) *
      ∑ u ∈ stateSet x N k lam J D Y M₁ M₂ g, ∑ u' ∈ stateSet x N k lam J D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ α β u) * KA x N k lam η ψ A₀ h J D Y g u u' *
          fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

/-- Proposition 5.4 (averaging at a fixed shift, p. 31 to 33, including the faces with
`|∂F/∂r| ≤ 2^19 R H`), forked from KcThm26.MinTransferStmt, with the paper box
`Wpar R D Y = 2^18 R H` and the weight `h`.  Frozen in the upper-bound form used by the
reduction (paper p. 34: `T_R/(U M₂) ≤ 15 κ_N/ζ(2) sup |M_R| + O(L^(-2E'R))`); the paper's
asymptotic with main term `κ_N/ζ(2) ∫∫∫ M_R`, `κ_N = ∏_(ℓ ∣ N) (1 + 1/ℓ)⁻¹ ≤ 1`, implies it,
and the constant `C'` may depend on `N`, which absorbs the normalisation of the fibres. -/
def MinTransferShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0par C E ζ ζβ ι ϱ k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖MR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖TR x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))

/-- Proposition 5.5 (model bound at a fixed shift, p. 33; Appendix I.A), forked from
KcThm26.MinContrStmt, with the explicit hypotheses of the paper: `F = E₀ > 0`, `t > F`,
`A₀ ≥ t + 1`, `ι k > 2t + ϱ`, marks `λ₁ ≥ B_m log L` with `B_m = 10 (c₀ + t + 2)`,
`c₀ = 2k + 3A₀ + 1`; uniform in the weight `h` and in every box radius `Wbox ≤ 2^18 R H + 20`
(the paper notes that the length bound of the positions is not used in Appendix I.A). -/
def MinContrShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k → ι * (k : ℝ) > 2 * t + ϱ →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2)) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MR x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

/-- Lemma 5.1 (neighbours, p. 30 to 31), in relative coordinates: along a chain of primitive
vectors starting at `(1, 0)` with `τ(w) = w₁ + r w₂ ∈ [1/16, 16]` and consecutive
determinants of modulus `< 10 H`, one has `|w_{i,2}| ≤ 2^16 i H` and
`|w_{i,1}| ≤ 16 + |w_{i,2}|`; and there are at most `2^23 R H` primitive `w` with
`|w₂| ≤ 2^17 R H` and `τ(w) ∈ [1/16, 16]`. -/
def Lem51Stmt : Prop :=
  (∀ (H : ℕ) (r : ℝ), 1 ≤ H → 0 ≤ r → r < 1 →
    ∀ (j : ℕ) (w : ℕ → ℤ × ℤ), w 0 = (1, 0) →
      (∀ i, i ≤ j → 1 / 16 ≤ (w i).1 + r * (w i).2 ∧ (w i).1 + r * (w i).2 ≤ (16 : ℝ)) →
      (∀ i, i < j → |(w i).1 * (w (i + 1)).2 - (w i).2 * (w (i + 1)).1| < 10 * (H : ℤ)) →
      ∀ i, i ≤ j → |(w i).2| ≤ 2 ^ 16 * (i : ℤ) * (H : ℤ) ∧ |(w i).1| ≤ 16 + |(w i).2|) ∧
  (∀ (H R : ℕ) (r : ℝ), 1 ≤ H → 1 ≤ R → 0 ≤ r → r < 1 →
    (((Finset.Icc (-(2 ^ 18 * (R : ℤ) * (H : ℤ))) (2 ^ 18 * (R : ℤ) * (H : ℤ)) ×ˢ
        Finset.Icc (-(2 ^ 17 * (R : ℤ) * (H : ℤ))) (2 ^ 17 * (R : ℤ) * (H : ℤ))).filter
          (fun w : ℤ × ℤ => (1 : ℝ) / 16 ≤ ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ∧
            ((w.1 : ℤ) : ℝ) + r * ((w.2 : ℤ) : ℝ) ≤ 16)).card : ℝ) ≤
      2 ^ 23 * (R : ℝ) * (H : ℝ))

/-- Lemma 5.2 (interpolation, p. 31), abstract form: for a Hermitian matrix `A` on the states,
a vector `f` supported on a set `Sset` of positions, and at most `K` positions `v'` in `Sset`
interacting with a given `v` (`⟨A^R e_v, A^R e_v'⟩ ≠ 0`),
`|⟨f, A f⟩| ≤ ‖f‖^(2 - 1/R) (K (sup |f|)² T_R)^(1/(2R))`, `T_R = Σ_{v ∈ Sset} ‖A^R e_v‖²`. -/
def Lem52Stmt : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ), A.IsHermitian →
  ∀ (R : ℕ), 1 ≤ R → ∀ (Sset : Finset ι) (f : ι → ℂ), (∀ v, v ∉ Sset → f v = 0) →
  ∀ (K s : ℝ), 0 ≤ s → (∀ v, ‖f v‖ ≤ s) →
    (∀ v ∈ Sset, ((Sset.filter (fun v' =>
        dotProduct (star (Matrix.mulVec (A ^ R) (Pi.single v 1))) (Matrix.mulVec (A ^ R) (Pi.single v' 1)) ≠ 0)).card : ℝ) ≤ K) →
    ‖dotProduct (star f) (Matrix.mulVec A f)‖ ≤
      (∑ v, ‖f v‖ ^ 2) ^ (1 - 1 / (2 * (R : ℝ))) *
        (K * s ^ 2 * ∑ v ∈ Sset, ∑ w, ‖(Matrix.mulVec (A ^ R) (Pi.single v 1)) w‖ ^ 2) ^ (1 / (2 * (R : ℝ)))

/-- Corollary 6.2 (intervals depending on the multiplier; paper p. 35 to 36), safe form with
`ν(m) = μ(m) 1_(m rough)` on `(a, b]`, `β` on `(M₂, 2M₂]`, and the intervals `[u a', v a']`. -/
def Cor62Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * Real.log (Real.log x)

/-- The Perron step (proof of Corollaries 2.4 and 6.2, paper p. 19 to 20 and 35 to 36):
Theorem 2.3 with weights, applied to the twisted sequences (condition (d*) from
KcShiftLem22), gives Corollary 6.2.  To be forked from KcTargetCor28Bilinear/Perron. -/
def PerronStmt : Prop := Thm23hStmt → Cor62Stmt

/-- The blockII statement of the skeleton KcShiftProp71WeightedCount (verbatim). -/
def BlockIIStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 1 / 2 < ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₁ := (E + 10 * A₀ + 1 + 2 * C + 2) / 2;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
        ∀ N : ℤ, N ≠ 0 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
            let L := Real.log x;
            let z := Real.exp (L ^ ζ);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let Aset := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter inA;
              let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
                    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                        ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'), c ((uval m n).toNat / a')‖ ≤
                            C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * Real.log L


/-! ## v4: the forms with the factor `ς(c)` (hypothesis on all initial-segment means, as in the paper) -/

/-- Theorem 2.3 with the weight `h` and the factor `ς(c)` (paper p. 19): if the initial-segment means
`Q⁻¹ Σ_(q ≤ Q) |c(q)|²` are at most `ς²` for every `Q ≥ x^(1/2)` (that is, `ς(c) ≤ ς`), then
`|Σ α_m β_n G^h_c(mn - N)| ≪ S X L^(-E/2) ς`.  With `ς = 1` this is `Thm23hStmt`. -/
def Thm23hSigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0par C E ζ ζβ ι ϱ k) (A1par C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

/-- Section 3.1 with the factor `ς(c)`: Cauchy's inequality uses
`Σ_(q ≤ 5X/Y) |c(q)|² ≤ ς² 5X/Y`, valid since `5X/Y ≥ x^(1/2)` for large `x` (paper p. 19). -/
def SquareSigmaStmt : Prop :=
  ∀ (θ₂ ζ δ C ζβ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
    0 < δ → δ ≤ 1 / 2 → 0 < C → 2 ≤ B₀ → 1 ≤ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam B₀ θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
  ∀ K : ℝ, 0 ≤ K →
    (∀ j : ℕ, (AY x N k lam (2 ^ j)).Nonempty →
      QY x N k lam bump0 h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β (2 ^ j) ≤
        K * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (2 : ℝ) ^ j) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      Real.sqrt 5 * Real.sqrt K * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * ς

/-- Corollary 6.2 with the factor `ς(c) + L⁻¹` (paper p. 35 to 36), the hypothesis on `c` as in
`Thm23hSigmaStmt`. -/
def Cor62SigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (B0par δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ : ℕ, Ranges x δ M₁ M₂ M₁ (2 * M₁) M₂ (2 * M₂) →
  ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
  ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
    (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧
      (ζβ = 0 ∨ n = 1 ∨ Real.exp (Real.log x ^ ζ) < (n.minFac : ℝ))) → β n = 0) →
  ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b,
        (if m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)
          then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
          β n * (1 / (Vmass x N k lam : ℂ)) *
            ∑ a' ∈ (Aset x N k lam).filter (fun a' => 0 < ((m * n : ℕ) : ℤ) - N ∧
                a' ∣ (((m * n : ℕ) : ℤ) - N).toNat ∧
                u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'),
              c ((((m * n : ℕ) : ℤ) - N).toNat / a')‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) *
        (ς + 1 / Real.log x) * Real.log (Real.log x)

/-- The blockII statement with the factor `ς(c) + L⁻¹` (v4): used for the Type II part of
Proposition 7.1 with `c = W 1_primes`, `ς = 2 L^(-1/2)`. -/
def BlockIISigmaStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 1 / 2 < ζ → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E →
    ∀ ζβ : ℝ, (ζβ = 0 ∨ ζβ = ζ) →
      let F := E + 4 * C - ζ - ζβ;
      F > 0 →
      ∀ k : ℕ, 1 ≤ k →
        ι * (k : ℝ) > 2 * F + ϱ →
        let t := F + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ) - ϱ) - F));
        let A₀ := t + 1;
        let A₁ := (E + 10 * A₀ + 1 + 2 * C + 2) / 2;
        let A₂ := (E + 10 * A₀ + 1 + A₀ + 4 * C + 4) / 2;
        let B₀ := max (max (12 * (2 * (k : ℝ) * ι + E + 4 * C + 3 * A₀ + 3)) (10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2))) (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3);
        ∀ N : ℤ, N ≠ 0 →
          ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
            let L := Real.log x;
            let z := Real.exp (L ^ ζ);
            ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
              let P := fun i : Fin k => (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
              let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧ ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
              let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
              let Aset := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter inA;
              let uval := fun (m n : ℕ) => ((m * n : ℕ) : ℤ) - N;
              ∀ M₁ M₂ : ℕ, x ^ δ ≤ (M₁ : ℝ) → x ^ δ ≤ (M₂ : ℝ) → x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ x →
                ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
                  ∀ u v : ℕ → ℝ, (∀ a', 0 < u a' ∧ u a' ≤ v a' ∧ v a' ≤ 5 * x) →
                    ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
                      (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N.natAbs ∧ (ζβ = 0 ∨ n = 1 ∨ z < (n.minFac : ℝ))) → β n = 0) →
                      ∀ c : ℕ → ℂ, (∀ w, ‖c w‖ ≤ 1) →
                      ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
                        ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                              ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N.natAbs),
                                β n * (1 / (V : ℂ)) * ∑ a' ∈ Aset.filter (fun a' => 0 < uval m n ∧ a' ∣ (uval m n).toNat ∧ u a' ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ v a'), c ((uval m n).toNat / a')‖ ≤
                            C₀ * ((∑ i ∈ Finset.Icc 1 k, lam i) / Real.log 2 + 3) * ((M₁ : ℝ) * (M₂ : ℝ)) * L ^ (-(E / 2)) * (ς + 1 / L) * Real.log L

/-- The Perron step with the factor `ς(c)`. -/
def PerronSigmaStmt : Prop := Thm23hSigmaStmt → Cor62SigmaStmt

end KcShiftTII
