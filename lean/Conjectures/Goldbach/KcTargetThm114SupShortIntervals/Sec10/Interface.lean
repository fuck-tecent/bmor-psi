import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs

/-! Section 10 frozen interface (owner KT).  Prop 10.1 with explicit exponents,
parameterised (agreement with K17) by the exponents `(g₁, g₂)` of the first test (G1)
(paper: `(1/5, 7/10)`; Section 17: `(49/100, 51/100)`), by the condition `kcond ι ϱ k t` on the
number of prime factors (A.10: `2t + ϱ < ιk`; C.7: `2t < ιk ∧ t + ϱ < ιk`) and by the
mark-exponent function `Bfun k t A₀` of the model bound (A.10: `10 (c₀ + t + 2)`). -/

namespace KcSec10

open Finset Complex

/-- `A₁ = E + 17 A₀ + 4C + 5`. -/
noncomputable def A1of (E C A₀ : ℝ) : ℝ := E + 17 * A₀ + 4 * C + 5

/-- `c₀ = 2k + 3A₀ + 1`. -/
noncomputable def c0of (k : ℕ) (A₀ : ℝ) : ℝ := 2 * k + 3 * A₀ + 1

/-- Model-bound mark exponent of Proposition A.10: `B₁ = 10 (c₀ + t + 2)`. -/
noncomputable def BfunA10 (k : ℕ) (t A₀ : ℝ) : ℝ := 10 * (c0of k A₀ + t + 2)

/-- The condition of Proposition A.10. -/
def kcondA10 (ι ϱ : ℝ) (k : ℕ) (t : ℝ) : Prop := 2 * t + ϱ < ι * k

/-- The mark exponent `B₀` of Proposition 10.1 (with the model exponent `Bfun`). -/
noncomputable def B0of (ι E C : ℝ) (k : ℕ) (t A₀ : ℝ) (Bfun : ℕ → ℝ → ℝ → ℝ) : ℝ :=
  max (12 * (2 * k * ι + E + 4 * C + 3 * A₀ + 3)) (max (A1of E C A₀ + 2) (Bfun k t A₀))

/-- Block (a1): the model bound (Proposition A.10, and C.7 for other `g, kcond, Bfun`),
in the conventions of `KcThm26.MinContrStmt`, with the bound `L^(-2RF)`. -/
def ModelStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  by
    classical
    exact ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ →
      ϱ < 1 - θ₂ →
      ∀ F t A₀ : ℝ, 0 < F → F < t → t + 1 ≤ A₀ → ∀ k : ℕ, 1 ≤ k → kcond ι ϱ k t →
      ∀ η ψ : ℝ → ℝ, KcThm26.IsBump η → KcThm26.IsCutoff ψ →
      ∀ B₀ : ℝ, 2 ≤ B₀ → Bfun k t A₀ ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
        let L := Real.log (N : ℝ)
        let J := ⌊L ^ ι⌋₊
        let R := 2 ^ ⌊(ϱ * Real.log L / Real.log 2)⌋₊
        let P := KcThm26.markSet N k lam
        let V_i := fun i : Fin k => ∑ p ∈ P i, (1 : ℝ) / (p : ℝ)
        let V := KcThm26.Vmass N k lam
        let isProdCard := fun (m c : ℕ) =>
          ∃ S : Fin k → Finset ℕ, (∀ i, S i ∈ (P i).powersetCard m) ∧
            c = ∏ i, ∏ p ∈ S i, p
        ∀ M₁ M₂ Y D : ℕ,
          (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
          M₁ * M₂ < N →
          1 ≤ Y → (N : ℝ) ≤ (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) →
          (KcThm26.AY N k lam Y).Nonempty →
          1 ≤ D → Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) →
          D ≤ (4 * Y) ^ (2 * J) →
        ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r_tilde ∈ Set.Icc (0 : ℝ) 1,
          let A_Y := KcThm26.AY N k lam Y
          let m_arc : Set ℝ := Set.Icc (0 : ℝ) 1 \ KcThm26.majorArcs L A₀ Y
          let H_min_rel := fun (u : ℤ) (a b : ℕ) =>
            ((ψ ((u : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
              MeasureTheory.integral (MeasureTheory.volume.restrict m_arc)
                (fun θ : ℝ => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) *
                  (((u - (b : ℤ) + (a : ℤ)) : ℤ) : ℂ)))
          let κ_J : ℝ := ((Nat.factorial (J + 1) : ℝ) ^ k) / (V ^ (J + 1))
          let distInt := fun (u : ℝ) => |u - (round u : ℝ)|
          let isProdOn := fun (U : Finset (Fin k)) (n : ℕ) =>
            ∃ f : Fin k → ℕ, (∀ i ∈ U, f i ∈ P i) ∧ n = ∏ i ∈ U, f i
          let goodState := fun (c : ℕ) (r : ℝ) =>
            (∀ b ∈ c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D),
              ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ g₁⌋₊,
                (Y : ℝ) ^ (-g₂) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
            (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
              let i_star := I.max' hI
              let lam_star := lam ((i_star : ℕ) + 1)
              let Z_set := (Finset.Icc 1 N).filter (isProdOn (I.erase i_star))
              let T_set := (Finset.Icc 1 N).filter (isProdOn (Finset.univ \ I))
              let V_out := ∏ i ∈ Finset.univ \ I, V_i i
              let D_sub := (c.divisors.filter (fun b => b ∈ A_Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image
                (fun b => c / b)
              let badT := fun (Tf : ℕ) =>
                ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
                  d₁ * Z₁ ≠ d₂ * Z₂ ∧
                  distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
                    100 * Real.exp (-lam_star)
              ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))
          let W_bound : ℤ := 520 * (D : ℤ) * (Y : ℤ) + 20
          let C_set := (Finset.Icc 1 (8 * D * Y)).filter (isProdCard (J + 1))
          let r_rel := fun (w : ℤ × ℤ) =>
            ((-(Int.gcdB w.1 w.2 : ℝ) + r_tilde * (Int.gcdA w.1 w.2 : ℝ)) /
              ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)))
          let W_box :=
            ((Finset.Icc (-W_bound) W_bound) ×ˢ (Finset.Icc (-W_bound) W_bound)).filter
              (fun w =>
                Int.gcd w.1 w.2 = 1 ∧
                1 ≤ s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ∧
                s * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) ≤ 16 ∧
                1 ≤ t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
                t₀ * ((w.1 : ℝ) + r_tilde * (w.2 : ℝ)) -
                  ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)
          let relStates := (W_box ×ˢ C_set).filter (fun sc => goodState sc.2 (r_rel sc.1))
          let validLoop := fun (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) =>
            (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
            (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
            (∀ j : Fin (2 * R),
              let u := γ j.castSucc
              let u' := γ j.succ
              let d := Nat.gcd u.2 u'.2
              (u.2 / d) ∈ A_Y ∧ (u'.2 / d) ∈ A_Y ∧ D ≤ d ∧ d < 2 * D ∧
              (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
            (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
              ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
                (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))
          let M_R : ℂ :=
            ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) => relStates)).filter validLoop,
              (κ_J : ℂ) *
                (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
                  (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
                (∏ j : Fin (2 * R),
                  let u := γ j.castSucc
                  let u' := γ j.succ
                  let d := Nat.gcd u.2 u'.2
                  let b := u.2 / d
                  let a := u'.2 / d
                  let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
                  (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * V) * ((D : ℝ) / (d : ℝ)) *
                    η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) *
                    H_min_rel ((-detw) / (d : ℤ)) a b)
          ‖M_R‖ ≤ C' * L ^ (-(2 * (R : ℝ)) * F)

/-- Block (a2), pluggable minor-arc core: Proposition 3.4 with explicit exponents
(proof of Proposition 10.1, minor arcs), one-sign square, condition (c).
Uses (a), (b) (and roughness of `β` if `roughβ`) only; the major arcs are added by
`KcThm26.prop33` (or by Proposition 16.3 for KUN). -/
def MinorSqStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t →
  ∀ (η ψ : ℝ → ℝ), KcThm26.IsBump η → KcThm26.IsCutoff ψ →
  ∀ B₀ : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm26.Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ a b c₂ d₂ α β →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
  ∀ Y : ℕ, 1 ≤ Y → (KcThm26.AY N k lam Y).Nonempty →
    ‖((KcThm26.QY N k lam η (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        KcThm26.QmajY N k lam η ψ (t + 1) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Proposition 10.1 proper (square form (10.4)): one-sign square `Q_Y` of `KcThm26`, `h = 1`,
ranges with condition (c), conditions (d) and `P` with the explicit `A₁ = A1of E C A₀`.
Major arcs: Section 4 of the paper (the box version `KcThm26.prop33` only gives an
existential `A₁`, see `Prop101cExStmt`). -/
def Prop101cStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t →
  ∀ B₀ : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm26.Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ a b c₂ d₂ α β →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
    KcThm26.CondM N (t + 1) (A1of E C (t + 1)) M₁ α →
    KcThm26.HypP N (t + 1) (A1of E C (t + 1)) (lam 1) →
  ∀ Y : ℕ, 1 ≤ Y →
    KcThm26.QY N k lam KcThm26.bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- `Prop101cStmt` with an existential `A₁` (box major arcs `KcThm26.prop33`). -/
def Prop101cExStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (C E : ℝ), 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t →
  ∃ A₁ : ℝ, 0 < A₁ ∧
  ∀ B₀ : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B₀ → A₁ + 2 ≤ B₀ →
  ∀ (δ ηc : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < ηc → ηc ≤ 1 / 2 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm26.Ranges N δ ηc M₁ M₂ a b c₂ d₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ a b c₂ d₂ α β →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
    KcThm26.CondM N (t + 1) A₁ M₁ α → KcThm26.HypP N (t + 1) A₁ (lam 1) →
  ∀ Y : ℕ, 1 ≤ Y →
    KcThm26.QY N k lam KcThm26.bump0 (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Block (a2), full form used downstream: Propositions 10.1, 10.3(i) and 10.10(i) /
Lemma 10.12(i): the square over the cofactors of both signs (`q ∈ [-4N, 4N]`), with a weight
`h` on the multipliers, products down to `N L^(-γ₀-1)`, no condition (c), under `M+` and `P`.
The bump is `KcThm26.bump0`; the cells are the whole range `[0, 4N]`. -/
def Prop101SqStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t →
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * (t + 1) - 1 →
  ∀ B₀ : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B₀ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
    KcThm114.MPlus N (t + 1) (KcSec10.A1of E C (t + 1)) M₁ α →
    KcThm26.HypP N (t + 1) (KcSec10.A1of E C (t + 1)) (lam 1) →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y →
    ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) α β h
          (fun _ => ((0 : ℝ), 4 * (N : ℝ))) Y q‖ ^ 2 ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- Variant of `Prop101SqStmt` with an existential `A₁` (enough for the thm114 trio, whose
constants are all existential); provable with the box major arcs `KcThm26.prop33`.
Original doc: Propositions 10.1, 10.3(i) and 10.10(i) /
Lemma 10.12(i): the square over the cofactors of both signs (`q ∈ [-4N, 4N]`), with a weight
`h` on the multipliers, products down to `N L^(-γ₀-1)`, no condition (c), under `M+` and `P`.
The bump is `KcThm26.bump0`; the cells are the whole range `[0, 4N]`. -/
def Prop101SqExStmt (g₁ g₂ : ℝ) (kcond : ℝ → ℝ → ℕ → ℝ → Prop) (Bfun : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
  ∀ (δ C E : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < C → 0 < E → ∀ roughβ : Bool,
    let F := E + 4 * C - ζ - (if roughβ then ζ else 0)
  0 < F → ∀ (k : ℕ) (t : ℝ), F < t → t ≤ F + 1 → kcond ι ϱ k t →
  ∀ γ₀ : ℝ, 1 ≤ γ₀ → γ₀ ≤ 3 * (t + 1) - 1 →
  ∃ A₁ : ℝ, 0 < A₁ ∧
  ∀ B₀ : ℝ, B0of ι E C k t (t + 1) Bfun ≤ B₀ → A₁ + 2 ≤ B₀ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
  ∀ lam : ℕ → ℝ, KcThm26.Family N k lam B₀ θ₂ →
  ∀ M₁ M₂ x₁ x₂ y₁ y₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
    (N : ℝ) * Real.log (N : ℝ) ^ (-γ₀ - 1) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
    M₁ ≤ x₁ → x₂ ≤ 2 * M₁ → M₂ ≤ y₁ → y₂ ≤ 2 * M₂ →
  ∀ α β : ℕ → ℂ, KcThm26.Coeffs N C ζ x₁ x₂ y₁ y₂ α β →
    (roughβ = true → ∀ n, ¬ KcThm114.Rough N ζ n → β n = 0) →
    KcThm114.MPlus N (t + 1) A₁ M₁ α →
    KcThm26.HypP N (t + 1) A₁ (lam 1) →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ Y : ℕ, 1 ≤ Y →
    ∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam KcThm26.bump0 (Finset.Ioc x₁ x₂) (Finset.Ioc y₁ y₂) α β h
          (fun _ => ((0 : ℝ), 4 * (N : ℝ))) Y q‖ ^ 2 ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E)

/-- The instance used for Section 10 (Theorem 1.14 and Theorems 1.6–1.11). -/
def Prop101SqA10 : Prop := Prop101SqStmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- Existential-`A₁` instance (thm114 trio). -/
def Prop101SqExA10 : Prop := Prop101SqExStmt (1 / 5) (7 / 10) kcondA10 BfunA10

/-- The model bound A.10 (block a1). -/
def ModelA10 : Prop := ModelStmt (1 / 5) (7 / 10) kcondA10 BfunA10

end KcSec10
