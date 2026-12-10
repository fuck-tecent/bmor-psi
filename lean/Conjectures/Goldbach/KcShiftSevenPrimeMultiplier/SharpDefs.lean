import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.Defs
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface93

/-!
Sharp parameter definitions and block statements for the fixed-shift bilinear
estimate under `2 * F < ι * k ∧ F + ϱ < ι * k` (using the stronger test `(G1#)`
and Appendix C raw operator bound).
-/

namespace KcShiftSharp

open Finset Complex KcShiftTII KcShiftP71

section Defs

open Classical

/-! ## Sharp parameters -/

noncomputable def tparS (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  Fpar C E ζ ζβ + min 1 ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
    (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))

noncomputable def A0parS (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ := tparS C E ζ ζβ ι ϱ k + 1

noncomputable def A1parS (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0parS C E ζ ζβ ι ϱ k + 1 + 2 * C + 2) / 2

noncomputable def A2parS (C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  (E + 10 * A0parS C E ζ ζβ ι ϱ k + 1 + A0parS C E ζ ζβ ι ϱ k + 4 * C + 4) / 2

noncomputable def B0parS (δ C E ζ ζβ ι ϱ : ℝ) (k : ℕ) : ℝ :=
  let t := tparS C E ζ ζβ ι ϱ k
  let A₀ := A0parS C E ζ ζβ ι ϱ k
  let A₂ := A2parS C E ζ ζβ ι ϱ k
  let c := 1 + 3 * A₀ + 2 * (k : ℝ)
  max (max (50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A₀ + 3))
      (200 * (2 * t + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)))
    (600 * (4 * A₂ + 2 * (k : ℝ) + 3) / δ ^ 3)

/-- Sharp parameter conditions: `2 * F < ι * k` and `F + ϱ < ι * k`. -/
def ParamHypS (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 1 / 2 < ζ ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧
    0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧ 0 < E ∧ (ζβ = 0 ∨ ζβ = ζ) ∧ 0 < Fpar C E ζ ζβ ∧ 1 ≤ k ∧
    2 * Fpar C E ζ ζβ < ι * (k : ℝ) ∧ Fpar C E ζ ζβ + ϱ < ι * (k : ℝ)

/-! ## Good states with test `(G1#)` -/

def goodStateS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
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

noncomputable def KAS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodStateS x N k lam D Y u.2 (rFib N g u.1) ∧ goodStateS x N k lam D Y u'.2 (rFib N g u'.1)
  then KT x N k lam η ψ A₀ h J D Y u u' else 0

noncomputable def ApowS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSet x N k lam J D Y M₁ M₂ g,
      KAS x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

noncomputable def TRS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJ x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCard x N k lam (J + 1) c),
        ApowS x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

noncomputable def relStatesS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCard x N k lam (J + 1)))).filter
    (fun sc => goodStateS x N k lam D Y sc.2 (rRel sc.1 r))

noncomputable def MRS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      relStatesS x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoop x N k lam R D Y),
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

noncomputable def pairADS (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KAS x N k lam η ψ A₀ h (Jpar x ι) D Y g u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

/-! ## Sharp block statements -/

def Prop33hSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def ExciseShiftSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        C2Red.SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Lem93ShiftSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖C2Red.SminPrim x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ C2Red.DyadicR x ι lam Y,
          ((Vmass x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            C2Red.pairTD x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def MinBadShiftSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0parS C E ζ ζβ ι ϱ k
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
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
        star (fD x ζ a b c₂ d₂ α β u) * KAS x N k lam η ψ A₀ h J D Y g u u' *
          fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤ C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

def MinTransferShiftSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let A₀ := A0parS C E ζ ζβ ι ϱ k
  let Eacc := Fpar C E ζ ζβ
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    ∀ Msup : ℝ, 0 ≤ Msup →
      (∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
        ‖MRS x N k lam η ψ A₀ h J R D Y M₁ M₂ (Wpar R D Y) s t₀ r‖ ≤ Msup) →
      ‖TRS x N k lam η ψ A₀ h J R D Y M₁ M₂ / (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        C' * (Msup + Real.log x ^ (-(2 * (R : ℝ)) * Eacc))

def MinContrShiftSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ : ℝ), MinorParamHyp θ₂ ζ ι ϱ →
  ∀ (E₀ t A₀ : ℝ) (k : ℕ), 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k →
    2 * t < ι * (k : ℝ) → t + ϱ < ι * (k : ℝ) →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  let c := 1 + 3 * A₀ + 2 * (k : ℝ)
  ∀ lam : ℕ → ℝ, Family x k lam (200 * (2 * t + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) θ₂ →
  ∀ M₁ M₂ Y D : ℕ, MinorRanges x δ N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Wbox : ℤ, 0 ≤ Wbox → Wbox ≤ Wpar (Rpar x ϱ) D Y + 20 →
  ∀ s ∈ Set.Icc (1 : ℝ) 16, ∀ t₀ ∈ Set.Icc (1 : ℝ) 2, ∀ r ∈ Set.Icc (0 : ℝ) 1,
    ‖MRS x N k lam η ψ A₀ h (Jpar x ι) (Rpar x ϱ) D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (Rpar x ϱ : ℝ)) * E₀)

def Prop34hSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AY x N k lam Y).Nonempty →
    ‖((QY x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajY x N k lam η ψ (A0parS C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * Vmass x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Thm23hSigmaSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIData x N k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ δ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
    CondMStar x N (A0parS C E ζ ζβ ι ϱ k) (A1parS C E ζ ζβ ι ϱ k) M₁ α →
  ∀ h : ℕ → ℂ, (∀ a, ‖h a‖ ≤ 1) → ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
  ∀ ς : ℝ, 0 ≤ ς → (∀ Q : ℝ, x ^ (1 / 2 : ℝ) ≤ Q → ∑ q ∈ Finset.Icc 1 (Nat.floor Q), ‖c q‖ ^ 2 ≤ ς ^ 2 * Q) →
    ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂,
        α m * β n * Gh x N k lam h c (((m * n : ℕ) : ℤ) - N)‖ ≤
      C₀ * Sbound k lam * ((M₁ : ℝ) * (M₂ : ℝ)) * Real.log x ^ (-(E / 2)) * ς

def Cor62SigmaSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ δ C E ζβ : ℝ) (k : ℕ), ParamHypS θ₂ ζ ι ϱ δ C E ζβ k →
  ∀ N : ℤ, N ≠ 0 →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam (B0parS δ C E ζ ζβ ι ϱ k) θ₂ →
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

noncomputable def B071S (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : ℝ :=
  B0parS (1 / 11) C E ζ ζ ι ϱ k

def Hyp71S (θ₂ ζ ι ϱ C E : ℝ) (k : ℕ) : Prop :=
  0 < θ₂ ∧ θ₂ < 1 / 2 ∧ θ₂ < ζ ∧ ζ < 1 ∧ 0 < ι ∧ θ₂ + ι < ϱ ∧ ϱ < 1 - θ₂ ∧ 0 < C ∧ 0 < E ∧
    0 < E + 4 * C - 2 * ζ ∧ 1 ≤ k ∧
    2 * (E + 4 * C - 2 * ζ) < ι * (k : ℝ) ∧ (E + 4 * C - 2 * ζ) + ϱ < ι * (k : ℝ)

def TypeIIPartSharpStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζ' : ℝ) (k : ℕ), Hyp71S θ₂ ζ ι ϱ C E k →
    max (1 / 2) (max θ₂ ζ) < ζ' → ζ' < 1 → 0 < E + 4 * C - 2 * ζ' →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ lam : ℕ → ℝ, Fam71 x k lam (B071S θ₂ ζ ι ϱ C E k) θ₂ →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T3 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v)| ≤
      C₀ * Scl71 k lam * x * Real.log x ^ (3 / 2 - C - E / 2) * Real.log (Real.log x)

end Defs

/-! ## Parameter helper facts -/

lemma paramHypS_facts {θ₂ ζ ι ϱ δ C E ζβ : ℝ} {k : ℕ}
    (hP : ParamHypS θ₂ ζ ι ϱ δ C E ζβ k) :
    MinorParamHyp θ₂ ζ ι ϱ ∧
    0 < Fpar C E ζ ζβ ∧
    Fpar C E ζ ζβ < tparS C E ζ ζβ ι ϱ k ∧
    tparS C E ζ ζβ ι ϱ k + 1 ≤ A0parS C E ζ ζβ ι ϱ k ∧
    0 < A0parS C E ζ ζβ ι ϱ k ∧
    2 * tparS C E ζ ζβ ι ϱ k < ι * (k : ℝ) ∧
    tparS C E ζ ζβ ι ϱ k + ϱ < ι * (k : ℝ) ∧
    50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 3) ≤
      B0parS δ C E ζ ζβ ι ϱ k ∧
    200 * (2 * tparS C E ζ ζβ ι ϱ k + 2 * (1 + 3 * A0parS C E ζ ζβ ι ϱ k + 2 * (k : ℝ)) +
      (k : ℝ) * (ϱ + ι) + 20 * A0parS C E ζ ζβ ι ϱ k + 20) ≤
      B0parS δ C E ζ ζβ ι ϱ k ∧
    600 * (4 * A2parS C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3 ≤
      B0parS δ C E ζ ζβ ι ϱ k ∧
    2 ≤ B0parS δ C E ζ ζβ ι ϱ k := by
  obtain ⟨hθ0, hθ2, hθζ, hζ1, _, hι, hθιϱ, hϱ1, _, _, hC, hE, _, hF, hk, h2F, hFϱ⟩ := hP
  have hmin_pos : 0 < min 1 ((1 / 2 : ℝ) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)) :=
    lt_min one_pos (mul_pos (by norm_num) (lt_min (by linarith) (by linarith)))
  have hFt : Fpar C E ζ ζβ < tparS C E ζ ζβ ι ϱ k := by unfold tparS; linarith
  have ht_hi1 : tparS C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2 : ℝ) * ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ) := by
    unfold tparS
    have h1 := min_le_right (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))
    have h2 := min_le_left ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)
    linarith
  have ht_hi2 : tparS C E ζ ζβ ι ϱ k ≤
      Fpar C E ζ ζβ + (1 / 2 : ℝ) * (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ) := by
    unfold tparS
    have h1 := min_le_right (1 : ℝ) ((1 / 2) * min ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ))
    have h2 := min_le_right ((1 / 2) * (ι * (k : ℝ)) - Fpar C E ζ ζβ)
      (ι * (k : ℝ) - ϱ - Fpar C E ζ ζβ)
    linarith
  have hA0 : 0 < A0parS C E ζ ζβ ι ϱ k := by unfold A0parS; linarith
  have hB1 : 50 * (2 * (k : ℝ) * ι + (E + 1) + 4 * C + 3 * A0parS C E ζ ζβ ι ϱ k + 3) ≤
      B0parS δ C E ζ ζβ ι ϱ k := by
    unfold B0parS; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hB2 : 200 * (2 * tparS C E ζ ζβ ι ϱ k + 2 * (1 + 3 * A0parS C E ζ ζβ ι ϱ k + 2 * (k : ℝ)) +
      (k : ℝ) * (ϱ + ι) + 20 * A0parS C E ζ ζβ ι ϱ k + 20) ≤
      B0parS δ C E ζ ζβ ι ϱ k := by
    unfold B0parS; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hB3 : 600 * (4 * A2parS C E ζ ζβ ι ϱ k + 2 * (k : ℝ) + 3) / δ ^ 3 ≤
      B0parS δ C E ζ ζβ ι ϱ k := by
    unfold B0parS; exact le_max_right _ _
  have hkι : 0 ≤ 2 * (k : ℝ) * ι := by positivity
  refine ⟨⟨hθ0, hθ2, hθζ, hζ1, hι, hθιϱ, hϱ1⟩, hF, hFt, by unfold A0parS; exact le_rfl,
    hA0, by linarith, by linarith, hB1, hB2, hB3, by linarith⟩

end KcShiftSharp
