import Mathlib

/- Original component Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs.
Source SHA256 675c045279bfe342cbfc7f1922f8d7a2eb8d611946a9b74c00e6d0ede039663c; Git blob 38be5c5260609d1e9d7e50bc8db0fd742a22bc0a.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Definitions and block statements for L-goldbach-kc-target-thm26-bilinear-v2
(Karalis-Cleveland, Theorem 2.6). Frozen interface: do not change without T26. -/

namespace KcThm26

open Finset Complex

/-- The frozen statement, verbatim. -/
def Thm26Stmt : Prop :=
  (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    ∀ (C A : ℝ), 0 < C → 0 < A →
      ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∃ B₀ : ℝ, 2 ≤ B₀ ∧
          ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 →
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    let L := Real.log (N : ℝ);
    let z := Real.exp (L ^ ζ);
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
    let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
    let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
    let G := fun (c : ℕ → ℂ) (u : ℕ) => (1 / (V : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ u), c (u / a);
      ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
        η * (N : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
        ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ → ∀ c₂ d₂ : ℕ, M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
          (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, m * n ≤ (1 - η) * N) →
          ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
            (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) →
            (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N) → β n = 0) →
            (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t : ℝ, |t| ≤ L ^ A₁ →
              ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) →
            (∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
              ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P₀ : ℝ, Real.exp (lam 1) / 2 ≤ P₀ → P₀ ≤ Real.exp (2 * lam 1) →
                ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
                  ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
                    P₀ * L ^ (-A₁)) →
            ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
              ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-A)

section Defs

open Classical

/-- The mark sets `P i`, exactly as in the frozen statement. -/
noncomputable def markSet (N k : ℕ) (lam : ℕ → ℝ) (i : Fin k) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
    Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)))

/-- Membership in the set `A` of products of one mark from each `P i`. -/
def InA (N k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : Prop :=
  Squarefree a ∧ a.primeFactors.card = k ∧
    ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ markSet N k lam i)).card = 1)

/-- `V = ∏ V_i`. -/
noncomputable def Vmass (N k : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∏ i : Fin k, ∑ ℓ ∈ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-- The elements of `A` in `[Y, 4Y]`. -/
noncomputable def AY (N k : ℕ) (lam : ℕ → ℝ) (Y : ℕ) : Finset ℕ :=
  (Finset.Icc Y (4 * Y)).filter (InA N k lam)

/-- `S_Y(q)` of (3.2), without the factor `V⁻¹` (convention of ChowlaMinorArcDeterminantForm). -/
noncomputable def SY (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y q : ℕ) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ n ∈ I₂.filter (fun n => N - m * n = a * q),
    ((η ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * α m * β n

/-- `Q_Y` of (3.2), without `V⁻²`. -/
noncomputable def QY (N k : ℕ) (lam : ℕ → ℝ) (η : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (Y : ℕ) : ℝ :=
  ∑ q ∈ Finset.Icc 1 N, ‖SY N k lam η I₁ I₂ α β Y q‖ ^ 2

/-- The major arcs `M` of Section 3.3 (same set as in ChowlaMinorArcDeterminantForm). -/
noncomputable def majorArcs (L A₀ : ℝ) (Y : ℕ) : Set ℝ :=
  {θ : ℝ | 0 ≤ θ ∧ θ ≤ 1 ∧
    ∃ q ∈ Finset.Icc 1 ⌊L ^ A₀⌋₊, ∃ j ∈ Finset.Icc (-(q : ℤ)) (2 * (q : ℤ)),
      Int.gcd j q = 1 ∧ |θ - (j : ℝ) / (q : ℝ)| ≤ 2 * L ^ A₀ / (Y : ℝ)}

/-- The major-arc kernel at the target, (3.5) and (3.7). -/
noncomputable def Hmaj (N : ℕ) (ψ : ℝ → ℝ) (A₀ : ℝ) (Y : ℕ) (t : ℤ) (a b : ℕ) : ℂ :=
  if (N : ℤ) ∣ t then
    ((ψ ((t : ℝ) / ((N : ℝ) * (Y : ℝ))) : ℝ) : ℂ) *
      MeasureTheory.integral (MeasureTheory.volume.restrict (majorArcs (Real.log N) A₀ Y))
        (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
          (((t / (N : ℤ) - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
  else 0

/-- `Q^maj_Y` of (3.8), without `V⁻²`. -/
noncomputable def QmajY (N k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ) (I₁ I₂ : Finset ℕ)
    (α β : ℕ → ℂ) (Y : ℕ) : ℂ :=
  ∑ a ∈ AY N k lam Y, ∑ b ∈ AY N k lam Y, ∑ m ∈ I₁, ∑ r ∈ I₁, ∑ n ∈ I₂, ∑ s ∈ I₂,
    ((η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
      α m * star (α r) * β n * star (β s) *
      Hmaj N ψ A₀ Y ((b : ℤ) * m * n - (a : ℤ) * r * s) a b

end Defs

/-- The smooth bump `ϕ` (named `η` in the Chowla modules). -/
def IsBump (η : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0) ∧ (∀ u, 0 ≤ η u ∧ η u ≤ 1)

/-- The cutoff `ψ₁` of (3.5). -/
def IsCutoff (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ u, |u| ≤ 4 → ψ u = 1) ∧ (∀ u, 5 ≤ |u| → ψ u = 0) ∧
    (∀ u, ψ (-u) = ψ u) ∧ (∀ u, 0 ≤ ψ u ∧ ψ u ≤ 1)

/-- Admissible family with mark exponent `B₀` (Definition 2.1 with `N* = N`). -/
def Family (N k : ℕ) (lam : ℕ → ℝ) (B₀ θ₂ : ℝ) : Prop :=
  B₀ * Real.log (Real.log (N : ℝ)) ≤ lam 1 ∧ lam k ≤ Real.log (N : ℝ) ^ θ₂ ∧
    (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1))

/-- Ranges: `M₁, M₂ ≥ N^δ`, `ηN ≤ M₁M₂ ≤ N`, the intervals, and condition (c). -/
def Ranges (N : ℕ) (δ η : ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) : Prop :=
  (N : ℝ) ^ δ ≤ (M₁ : ℝ) ∧ (N : ℝ) ^ δ ≤ (M₂ : ℝ) ∧
    η * (N : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) ∧
    M₁ ≤ a ∧ b ≤ 2 * M₁ ∧ M₂ ≤ c₂ ∧ d₂ ≤ 2 * M₂ ∧
    (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, m * n ≤ (1 - η) * N)

/-- Conditions (a) and (b). -/
def Coeffs (N : ℕ) (C ζ : ℝ) (a b c₂ d₂ : ℕ) (α β : ℕ → ℂ) : Prop :=
  (∀ m, ‖α m‖ ≤ Real.log (N : ℝ) ^ C) ∧ (∀ n, ‖β n‖ ≤ Real.log (N : ℝ) ^ C) ∧
    (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (m.minFac : ℝ)) ∧
      Nat.Coprime m N) → α m = 0) ∧
    (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N) → β n = 0)

/-- Condition (d): `M(α; A₀, A₁)`. -/
def CondM (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.log (N : ℝ) ^ A₀ →
    ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ A₁ → ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
      ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
        (M₁ : ℝ) * Real.log (N : ℝ) ^ (-A₁)

/-- Hypothesis `P(N; A₀, A₁; λ₁)` (v2 form, modulus `N * κ`). -/
def HypP (N : ℕ) (A₀ A₁ lam₁ : ℝ) : Prop :=
  ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ Real.log (N : ℝ) ^ A₀ → ∀ [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
    ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ A₁ → ∀ P₀ : ℝ, Real.exp lam₁ / 2 ≤ P₀ →
      P₀ ≤ Real.exp (2 * lam₁) → ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
        ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime,
            χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
          P₀ * Real.log (N : ℝ) ^ (-A₁)

/-- Block B-Maj: Proposition 3.3 (Section 4). -/
def Prop33Stmt : Prop :=
  ∀ (θ₂ ζ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 →
  ∀ (C E A₀ : ℝ), 0 < C → 0 < E → 0 < A₀ →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 1 ≤ k → ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, Coeffs N C ζ a b c₂ d₂ α β → CondM N A₀ A₁ M₁ α → HypP N A₀ A₁ (lam 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Block B-Min: Proposition 3.4 (Sections 5 to 7 and Appendix A). Uses (a), (b), (c) only. -/
def Prop34Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ A₀ : ℝ, 0 < A₀ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
  ∃ B₁ : ℝ, ∀ B₀ : ℝ, 2 ≤ B₀ → B₁ ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, Coeffs N C ζ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY N k lam Y).Nonempty →
    ‖((QY N k lam η (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Block B-V: `V_i ≥ 1/2` (Mertens, (2.3)), from the zero-free half-plane via
KcTargetLem105MertensShort. -/
def VLowerStmt : Prop :=
  (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re →
    DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ θ₂ : ℝ, 0 < θ₂ → θ₂ < 1 / 2 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
  ∀ (k : ℕ) (lam : ℕ → ℝ), Family N k lam 2 θ₂ →
    ∀ i : Fin k, (1 : ℝ) / 2 ≤ ∑ ℓ ∈ markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)

/-! ## Assembly (T26): elementary parts of Section 3 -/

/-- Smooth step. -/
noncomputable def rho (y : ℝ) : ℝ := Real.smoothTransition (y - 1)

/-- The bump `ϕ(y) = ρ(y) - ρ(y/2)`. -/
noncomputable def bump0 (y : ℝ) : ℝ := rho y - rho (y / 2)

/-- The cutoff `ψ₁(u) = smoothTransition ((25 - u²)/9)`. -/
noncomputable def cutoff0 (u : ℝ) : ℝ := Real.smoothTransition ((25 - u ^ 2) / 9)

end KcThm26

end SourcePart001

