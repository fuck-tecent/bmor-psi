import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs

/-! Definitions and frozen block statements for the Section 10 cluster of
Karalis-Cleveland (Theorem 1.14 and its consequences).  Owner: KT.
Frozen interface: do not change a definition or a statement without KT.

Shared foundation: submitted as part of L-goldbach-kc-target-thm114-sup-short-intervals;
the tasks thm114-part-i and cor115-one-multiplier use it once it is on main.
Notation follows KcThm26 (markSet, InA, AY, Vmass, Family, Coeffs, HypP, bump0). -/

namespace KcThm114

open Finset Complex
open Classical

/-- Hypothesis 1.1 (zero-free half-plane), verbatim as in the frozen statements. -/
def Hyp11 : Prop :=
  ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re →
    DirichletCharacter.LFunction χ s ≠ 0

/-- Hypothesis 1.1 in the GRH shape: the point `(χ, s) = (1, 1)` is excluded (the value of
`LFunction 1 1` for `q > 1` is a Mathlib convention).  All internal statements use this weak form;
`Hyp11 → Hyp11w` is `hyp11w_of_hyp11`.  Note: main's KcTargetLem23CharacterSumsV2 and
KcTargetLem105MertensShort do not use their zero-free premise in the proof (they go through the
GRH of Main), so forks without that premise are available. -/
def Hyp11w : Prop :=
  ∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re →
    (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

/-- The same at a given `β₀` (KUN's `Hyp11'`): `Hyp11w ↔ ∃ β₀ < 1, Hyp11wAt β₀`. -/
def Hyp11wAt (β₀ : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re →
    (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem hyp11w_of_hyp11 (h : Hyp11) : Hyp11w := by
  obtain ⟨β₀, hβ, hL⟩ := h
  exact ⟨β₀, hβ, fun q _ χ s hs _ => hL q χ s hs⟩

/-- The standard family of the theorems: `lam (i+1) = 7^i * B * log L`, so that
`exp (lam (i+1)) = L ^ (7^i * B)`. `lam 0` is irrelevant and set to `B log L`. -/
noncomputable def stdLam (N : ℕ) (B : ℝ) : ℕ → ℝ := fun i =>
  (7 : ℝ) ^ ((i : ℝ) - 1) * B * Real.log (Real.log (N : ℝ))

/-- The set `A♭_N` of the frozen statements for the family `lam`. -/
noncomputable def Aset (N k : ℕ) (lam : ℕ → ℝ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (KcThm26.InA N k lam)

/-- The singular series `S(N)`, verbatim. -/
noncomputable def Sing (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) *
    (∏ p ∈ N.primeFactors, if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1)

/-- `S_a(N)`, verbatim. -/
noncomputable def Sa (N a : ℕ) : ℝ := Sing N * ∏ p ∈ a.primeFactors, ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- `R_a([x,y])`, verbatim. -/
noncomputable def Rsum (N a : ℕ) (x y : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ x ≤ (p : ℝ) ∧
      (p : ℝ) ≤ y ∧ a ∣ (N - p) ∧ Nat.Prime ((N - p) / a)),
    Real.log (p : ℝ) * Real.log (((N - p) / a : ℕ) : ℝ)

/-- `Δ_a([x,y]) = R_a - S_a |J| / a`. -/
noncomputable def Delta (N a : ℕ) (x y : ℝ) : ℝ := Rsum N a x y - Sa N a * (y - x) / (a : ℝ)

/-- `w(T,l)` of (10.12). -/
noncomputable def wTl (N : ℕ) (Pm Pp l : ℝ) : ℝ := Real.sqrt l * (Pp * ((N : ℝ) - Pm)) ^ ((1 : ℝ) / 4)

/-- A choice of one subinterval `J a ⊂ [Pm,Pp]` of length at most `l` per multiplier. -/
def CellChoice (As : Finset ℕ) (Pm Pp l : ℝ) (J : ℕ → ℝ × ℝ) : Prop :=
  ∀ a ∈ As, Pm ≤ (J a).1 ∧ (J a).1 ≤ (J a).2 ∧ (J a).2 ≤ Pp ∧ (J a).2 - (J a).1 ≤ l

/-! ## Top-level statements -/

/-- The internal strong form of the first assertion of Theorem 1.14: monotone in the mark
exponent (every `B ≥ B₁` works).  Both thm114-sup-short-intervals (take `B = B₁`) and
the consequences (which need `B` large for Lemma 10.5) are derived from it. -/
def SupStrongStmt : Prop :=
  Hyp11w → ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
    ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ∀ Pm Pp l : ℝ, 0 ≤ Pm → Pm < Pp → Pp ≤ (N : ℝ) → 1 ≤ l → l ≤ Pp - Pm →
        ∀ J : ℕ → ℝ × ℝ, CellChoice (Aset N k (stdLam N B)) Pm Pp l J →
          ∑ a ∈ Aset N k (stdLam N B), |Delta N a (J a).1 (J a).2| ≤
            C₀ * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l

/-- Block (e3): case (1) of the proof of Theorem 1.14, i.e. Proposition 10.20 for the
long cells `w(T,l) ≤ l L^(γ+1/2)`. -/
def Prop1020Stmt : Prop :=
  Hyp11w → ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, 7 + 4 * γ < (k : ℝ) →
    ∃ B₁ : ℝ, 2 ≤ B₁ ∧ ∀ B : ℝ, B₁ ≤ B →
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
        ∀ Pm Pp l : ℝ, 0 ≤ Pm → Pm < Pp → Pp ≤ (N : ℝ) → 1 ≤ l → l ≤ Pp - Pm →
        wTl N Pm Pp l ≤ l * Real.log (N : ℝ) ^ (γ + 1 / 2) →
        ∀ J : ℕ → ℝ × ℝ, CellChoice (Aset N k (stdLam N B)) Pm Pp l J →
          ∑ a ∈ Aset N k (stdLam N B), |Delta N a (J a).1 (J a).2| ≤
            C₀ * Real.log (N : ℝ) ^ (-γ) * wTl N Pm Pp l

/-- Block (d1): the upper-bound sieve of Proposition 8.5, in the form used in case (2):
`R_a(J) ≪ S_a(N) |J| / a` for `|J| ≥ N^(4/5)` (no zero hypothesis needed). -/
def SieveUpperStmt : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, 2 ≤ B →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      ∀ a ∈ Aset N k (stdLam N B), ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (N : ℝ) →
        (N : ℝ) ^ ((4 : ℝ) / 5) ≤ y - x →
          Rsum N a x y ≤ C * Sa N a * (y - x) / (a : ℝ)

/-! ## The square with the cells inside (Proposition 10.17) -/

/-- The weight `ϖ(a) = ∏_{p ∣ a} 1 / (V_i (p+1))` of (A.3). -/
noncomputable def varpi (N k : ℕ) (lam : ℕ → ℝ) (a : ℕ) : ℝ :=
  ∏ i : Fin k, ∏ p ∈ a.primeFactors.filter (fun p => p ∈ KcThm26.markSet N k lam i),
    (1 : ℝ) / ((∑ ℓ ∈ KcThm26.markSet N k lam i, (1 : ℝ) / (ℓ : ℝ)) * ((p : ℝ) + 1))

/-- A system of cells: cell `[T a].1, (T a).2` of length at most `l`. -/
def IsCells (N : ℕ) (l : ℝ) (T : ℕ → ℝ × ℝ) : Prop :=
  0 < l ∧ l ≤ (N : ℝ) ∧ ∀ a, 0 ≤ (T a).1 ∧ (T a).1 ≤ (T a).2 ∧ (T a).2 ≤ (N : ℝ) ∧
    (T a).2 - (T a).1 ≤ l

/-- The windows `Q_a = (N - T_a)/a` and `Q_b` meet. -/
def WindowsMeet (N : ℕ) (T : ℕ → ℝ × ℝ) (a b : ℕ) : Prop :=
  max (((N : ℝ) - (T a).2) / (a : ℝ)) (((N : ℝ) - (T b).2) / (b : ℝ)) ≤
    min (((N : ℝ) - (T a).1) / (a : ℝ)) (((N : ℝ) - (T b).1) / (b : ℝ))

/-- `ν_Y(a)`: the `ϖ`-mass of the multipliers of the scale whose windows meet that of `a`. -/
noncomputable def nuY (N k : ℕ) (lam : ℕ → ℝ) (T : ℕ → ℝ × ℝ) (Y a : ℕ) : ℝ :=
  ∑ b ∈ (KcThm26.AY N k lam Y).filter (fun b => WindowsMeet N T a b),
    varpi N k lam b

/-- `S^h_{Y,T}(q)` without the factor `V⁻¹`, for cofactors `q` of both signs. -/
noncomputable def SYT (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (h : ℕ → ℂ) (T : ℕ → ℝ × ℝ) (Y : ℕ) (q : ℤ) : ℂ :=
  ∑ a ∈ KcThm26.AY N k lam Y, ∑ m ∈ I₁,
    ∑ n ∈ I₂.filter (fun n : ℕ => (N : ℤ) - (m : ℤ) * (n : ℤ) = (a : ℤ) * q ∧
        (T a).1 ≤ ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) ≤ (T a).2),
      ((ϕ ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a * α m * β n

/-- Condition `M+(α; A₀, A₁)` (Definition 10.8) for the twisted sequence `α_m (m/M₁)^(-s)`. -/
def MPlus (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ Real.log (N : ℝ) ^ A₀ → ∀ [NeZero (N * κ)]
    (χ : DirichletCharacter ℂ (N * κ)), ∀ t : ℝ, |t| ≤ Real.log (N : ℝ) ^ A₁ →
      ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
        ‖∑ m ∈ Finset.Ioc u v, α m * χ (m : ZMod (N * κ)) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
          (M₁ : ℝ) * Real.log (N : ℝ) ^ (-A₁)

/-- Condition `M+_tw(α; A₀, A₁)` (Definition 10.15). -/
def MPlusTw (N : ℕ) (A₀ A₁ : ℝ) (M₁ : ℕ) (α : ℕ → ℂ) : Prop :=
  ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1 / Real.log (N : ℝ) → |s.im| ≤ (N : ℝ) ^ (10 : ℝ) →
    MPlus N A₀ A₁ M₁ (fun m => α m * (((m : ℂ) / (M₁ : ℂ)) ^ (-s)))

/-- Rough integers: `n = 1` or least prime factor above `z = exp(L^ζ)`. -/
def Rough (N : ℕ) (ζ : ℝ) (n : ℕ) : Prop :=
  n = 1 ∨ Real.exp (Real.log (N : ℝ) ^ ζ) < (n.minFac : ℝ)

/-- Block (b2): Proposition 10.17 (the square with the cells inside).  With `T a = [0,N]`,
`h = 1`, `υ₁ = 1`, `d₁ = 0` it contains Proposition 10.1 and 10.3(i) (square of both signs).
`ζβ` is encoded by `roughβ : Bool` (`true` means `ζβ = ζ`). -/
def Prop1017Stmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E d₁ : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → 0 ≤ d₁ →
  ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ k : ℕ, 2 * F + ϱ < ι * k → F + d₁ + ϱ < ι * k →
  ∃ A₀ A₁ B₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ 2 ≤ B₁ ∧
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * A₀ - 1 → ∀ B : ℝ, B₁ ≤ B →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
    (roughβ = true → ∀ n, ¬ Rough N ζ n → β n = 0) →
    MPlusTw N A₀ A₁ M₁ α → KcThm26.HypP N A₀ A₁ (lam 1) →
  ∀ (l : ℝ) (T : ℕ → ℝ × ℝ), IsCells N l T →
  ∀ (Y : ℕ), 1 ≤ Y → ∀ υ₁ : ℝ, 0 < υ₁ → υ₁ ≤ 1 →
    Real.log (N : ℝ) ^ (-(2 * d₁)) ≤ υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))) →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
    (∀ a ∈ KcThm26.AY N k lam Y, υ₁ < nuY N k lam T Y a → h a = 0) →
    ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) α β h T Y q‖ ^ 2 ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) *
        Real.sqrt (υ₁ * min 1 (l / ((M₁ : ℝ) * (M₂ : ℝ))))

end KcThm114
