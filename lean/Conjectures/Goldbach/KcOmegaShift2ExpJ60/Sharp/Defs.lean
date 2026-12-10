import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface93

/-!
# Sharp parameter regime and strengthened good-state definitions for fixed-shift Type II

Forked from `KcShiftProp71WeightedCount.TypeII.Defs` with two changes from Karalis--Cleveland
Section 17 / Appendix C:
1. The exponent hypothesis drops `+ ϱ`: `ι * k > 2 * Fpar C E ζ ζβ` (with `7 ≤ k`).
2. The first good-state cutoff is strengthened from `(Y^(1/5), Y^(-7/10))` to
   `(Y^(49/100), Y^(-51/100))`, with `B₀` carrying the factor `50` instead of `12`.
-/

namespace Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp

open Finset Complex KcShiftTII
open scoped BigOperators

noncomputable section

open Classical

/-! ### 1. Sharp parameters (no `+ ϱ` loss) -/

def sharpTpar (C E ζ ζβ ι : ℝ) (k : ℕ) : ℝ :=
  Fpar C E ζ ζβ + min 1 ((1 / 2) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ))

def sharpA0par (C E ζ ζβ ι : ℝ) (k : ℕ) : ℝ :=
  sharpTpar C E ζ ζβ ι k + 1

def sharpA1par (C E ζ ζβ ι : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * sharpA0par C E ζ ζβ ι k + 1 + 2 * C + 2) / 2

def sharpA2par (C E ζ ζβ ι : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * sharpA0par C E ζ ζβ ι k + 1 + sharpA0par C E ζ ζβ ι k + 4 * C + 4) / 2

def sharpB0par (δ C E ζ ζβ ι : ℝ) (k : ℕ) : ℝ :=
  max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * sharpA0par C E ζ ζβ ι k + 3))
      (max (10 * (2 * (k : ℝ) + 3 * sharpA0par C E ζ ζβ ι k + 1 + sharpTpar C E ζ ζβ ι k + 2))
        (max (400 * (k : ℝ) + 20 * (ι * (k : ℝ) / 2) + 300)
          (5 * (2 * (ι * (k : ℝ) / 2 + 2) + 2 * (1 + 3 * sharpA0par C E ζ ζβ ι k + 2 * (k : ℝ)) + 5) + 10))))
    (600 * (4 * sharpA2par C E ζ ζβ ι k + 2 * (k : ℝ) + 3) / δ ^ 3)

/-- Sharp parameter conditions: `ι * k > 2 * F` (without `+ ϱ`) and `7 ≤ k`. -/
def SharpParamHyp (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 1 / 2 < ζ ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ 0 < E ∧ (ζβ = 0 ∨ ζβ = ζ) ∧ 0 < Fpar C E ζ ζβ ∧ 7 ≤ k ∧
    ι * (k : ℝ) > 2 * Fpar C E ζ ζβ

/-! ### 2. Strengthened good states (`Y^(49/100)`, `Y^(-51/100)`) and operators -/

def sharpGoodState (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AY x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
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

def sharpKA (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if sharpGoodState x N k lam D Y u.2 (rFib N g u.1) ∧
      sharpGoodState x N k lam D Y u'.2 (rFib N g u'.1)
  then KT x N k lam η ψ A₀ h J D Y u u' else 0

def sharpApow (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
      sharpKA x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

def sharpTR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJ x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
        sharpApow x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

def sharpRelStates (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCard x N k lam (J + 1)))).filter
    (fun sc => sharpGoodState x N k lam D Y sc.2 (rRel sc.1 r))

def sharpMR (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      sharpRelStates x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoop x N k lam R D Y),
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

/-! ### 3. Sharp component statements -/

def SharpProp33hStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (sharpA0par C E ζ ζβ ι k) (sharpA1par C E ζ ζβ ι k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (sharpA0par C E ζ ζβ ι k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def SharpMinBadShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := sharpA0par C E ζ ζβ ι k
  ∀ lam : ℕ → ℝ, Family x k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ →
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
        star (fD x ζ a b c₂ d₂ α β u) * sharpKA x N k lam η ψ A₀ h J D Y g u u' *
          fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

def SharpMinTransferShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := sharpA0par C E ζ ζβ ι k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖sharpMR x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖sharpTR x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))

/-- Sharp model contraction for `h = fun _ => 1` and `ι * k > 2 * t` (no `+ ϱ`). -/
def SharpMinContrShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ B₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 7 ≤ k → ι * (k : ℝ) > 2 * t →
    400 * (k : ℝ) + 20 * (ι * (k : ℝ) / 2) + 300 ≤ B₀ →
    5 * (2 * (ι * (k : ℝ) / 2 + 2) + 2 * (1 + 3 * A₀ + 2 * (k : ℝ)) + 5) + 10 ≤ B₀ →
    10 * (2 * (k : ℝ) + 3 * A₀ + 1 + t + 2) ≤ B₀ →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖sharpMR x N k lam η ψ A₀ (fun _ => 1) (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

/-- Sharp Block 1 (excision). -/
def SharpExciseShiftStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (sharpA0par C E ζ ζβ ι k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        C2Red.SminPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

/-- Sharp Block 2a (Lemma 9.3 dyadic bound). -/
def SharpLem93ShiftAbsStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖C2Red.SminPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ C2Red.DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            C2Red.pairTD x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        C2Red.SabsPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β

/-- Sharp Block 2b (absolute primitive sum bound). -/
def SharpSabsPrimStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    C2Red.SabsPrim x N k lam η ψ (sharpA0par C E ζ ζβ ι k) ζ h a b c₂ d₂ Y α β ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * sharpA0par C E ζ ζβ ι k + 8)

/-- Sharp Proposition 3.4 for constant multiplier weight `h = fun _ => 1`. -/
def SharpProp34OneStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), SharpParamHyp θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (sharpB0par δ C E ζ ζβ ι k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η (fun _ => 1) (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (sharpA0par C E ζ ζβ ι k) (fun _ => 1)
          (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

end

end Conjectures.Goldbach.KcOmegaShift2ExpJ60.Sharp
