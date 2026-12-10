import Mathlib
import Conjectures.Goldbach.KcShiftLargeShiftSmallRadical.Basic
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C2.Red.Interface

/-!
# Minor-arc definitions and uniform-in-N block interfaces for `Prop34XStmt`

Mirrors `KcShiftTII`'s minor-arc objects (`stateSetX`, `goodStateX`, `KTX`, `KAX`, `ApowX`,
`TRX`, `relStatesX`, `validLoopX`, `MRX`, `pairTDX`, `SminPrimRoughX`, `SabsPrimX`, `CsetDX`)
using the N-coprime mark sets `markSetX`, `AYX`, `VmassX`, `isProdCardX`, `isProdOnX`, `kappaJX`.
Every statement quantifies `N : ℤ, N ≠ 0` INSIDE the uniform constant and threshold `x₀`.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace KcShift148.Minor

open KcShiftTII KcShiftTII.C2Red
open Classical

/-- States of the fiber `g` using `isProdCardX`. -/
def stateSetX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ g : ℕ) :
    Finset ((ℕ × ℕ) × ℕ) :=
  ((boxD D Y M₁ M₂).filter (inFiber N g)).biUnion (fun v =>
    (v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) c)).image
      (fun c => (v, c)))

/-- Good states `(G1#)` and `(G2)` using `AYX`, `isProdOnX`, `markSetX`. -/
def goodStateX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (D Y : ℕ) (c : ℕ) (r : ℝ) : Prop :=
  (∀ b ∈ c.divisors.filter (fun b => b ∈ AYX x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D),
    ∀ l ∈ Finset.Icc 1 ⌊(Y : ℝ) ^ ((49 : ℝ) / 100)⌋₊,
      (Y : ℝ) ^ (-(51 : ℝ) / 100) < distInt ((l : ℝ) * ((c / b : ℕ) : ℝ) * r)) ∧
  (∀ I : Finset (Fin k), ∀ hI : I.Nonempty,
    let i_star := I.max' hI
    let lam_star := lam ((i_star : ℕ) + 1)
    let Z_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOnX x N k lam (I.erase i_star))
    let T_set := (Finset.Icc 1 (Nat.floor (5 * x) + N.natAbs)).filter
      (isProdOnX x N k lam (Finset.univ \ I))
    let V_out := ∏ i ∈ Finset.univ \ I, ∑ p ∈ markSetX x N k lam i, (1 : ℝ) / (p : ℝ)
    let D_sub := (c.divisors.filter
      (fun b => b ∈ AYX x N k lam Y ∧ D ≤ c / b ∧ c / b < 2 * D)).image (fun b => c / b)
    let badT := fun (Tf : ℕ) =>
      ∃ d₁ ∈ D_sub, ∃ d₂ ∈ D_sub, ∃ Z₁ ∈ Z_set, ∃ Z₂ ∈ Z_set,
        d₁ * Z₁ ≠ d₂ * Z₂ ∧
        distInt ((((d₁ * Z₁ : ℕ) : ℤ) - ((d₂ * Z₂ : ℕ) : ℤ)) * (Tf : ℝ) * r) <
          100 * Real.exp (-lam_star)
    ∑ Tf ∈ T_set.filter badT, (1 : ℝ) / ((Tf : ℝ) * V_out) ≤ Real.exp (-lam_star / 4))

/-- Transition kernel `KTX` using `AYX` and `VmassX`. -/
def KTX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ AYX x N k lam Y ∧ a ∈ AYX x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * VmassX x N k lam) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
      Hmin x N ψ A₀ Y (detv / (d : ℤ)) a b
  else 0

/-- Good-state projected operator `KAX`. -/
def KAX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y : ℕ) (g : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  if goodStateX x N k lam D Y u.2 (rFib N g u.1) ∧ goodStateX x N k lam D Y u'.2 (rFib N g u'.1)
  then KTX x N k lam η ψ A₀ h J D Y u u' else 0

/-- Powers of `KAX` on fiber `g`. -/
def ApowX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J D Y M₁ M₂ g : ℕ) : ℕ → ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) → ℂ := fun m =>
  Nat.rec
    (fun u u' => if u = u' then (1 : ℂ) else 0)
    (fun _ prev u u' => ∑ w ∈ stateSetX x N k lam J D Y M₁ M₂ g,
      KAX x N k lam η ψ A₀ h J D Y g u w * prev w u')
    m

/-- Moment `TRX`. -/
def TRX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, ∑ v ∈ (boxD D Y M₁ M₂).filter (inFiber N g),
    (kappaJX x N k lam J : ℂ) *
    ∑ c ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) c),
      ∑ c' ∈ v.1.divisors.filter (fun c => c ≤ 8 * D * Y ∧ isProdCardX x N k lam (J + 1) c),
        ApowX x N k lam η ψ A₀ h J D Y M₁ M₂ g (2 * R) (v, c) (v, c')

/-- Relative states `relStatesX`. -/
def relStatesX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ M₂ : ℕ)
    (Wbox : ℤ) (s t₀ r : ℝ) : Finset ((ℤ × ℤ) × ℕ) :=
  (((Finset.Icc (-Wbox) Wbox ×ˢ Finset.Icc (-Wbox) Wbox).filter (fun w =>
      Int.gcd w.1 w.2 = 1 ∧
      1 ≤ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ∧ s * ((w.1 : ℝ) + r * (w.2 : ℝ)) ≤ 16 ∧
      1 ≤ t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ∧
      t₀ * ((w.1 : ℝ) + r * (w.2 : ℝ)) -
        ((N : ℝ) / (((D * Y * M₁ : ℕ) : ℝ) * (M₂ : ℝ) * s)) * (w.2 : ℝ) ≤ 2)) ×ˢ
    ((Finset.Icc 1 (8 * D * Y)).filter (isProdCardX x N k lam (J + 1)))).filter
    (fun sc => goodStateX x N k lam D Y sc.2 (rRel sc.1 r))

/-- Valid closed relative loops `validLoopX`. -/
def validLoopX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (R D Y : ℕ)
    (γ : Fin (2 * R + 1) → (ℤ × ℤ) × ℕ) : Prop :=
  (γ ⟨0, Nat.succ_pos _⟩).1 = (1, 0) ∧
  (γ ⟨2 * R, Nat.lt_succ_self _⟩).1 = (1, 0) ∧
  (∀ j : Fin (2 * R),
    let u := γ j.castSucc
    let u' := γ j.succ
    let d := Nat.gcd u.2 u'.2
    (u.2 / d) ∈ AYX x N k lam Y ∧ (u'.2 / d) ∈ AYX x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧
    (d : ℤ) ∣ (u.1.1 * u'.1.2 - u.1.2 * u'.1.1)) ∧
  (∀ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
    ∀ j₁ j₂ : Fin (2 * R + 1), p ∣ (γ j₁).2 → p ∣ (γ j₂).2 →
      (p : ℤ) ∣ ((γ j₁).1.1 * (γ j₂).1.2 - (γ j₁).1.2 * (γ j₂).1.1))

/-- Model moment `MRX`. -/
def MRX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (h : ℕ → ℂ) (J R D Y M₁ M₂ : ℕ) (Wbox : ℤ) (s t₀ r : ℝ) : ℂ :=
  ∑ γ ∈ (Fintype.piFinset (fun _ : Fin (2 * R + 1) =>
      relStatesX x N k lam J D Y M₁ M₂ Wbox s t₀ r)).filter (validLoopX x N k lam R D Y),
    (kappaJX x N k lam J : ℂ) *
      (∏ p ∈ Finset.univ.biUnion (fun j : Fin (2 * R + 1) => (γ j).2.primeFactors),
        (((1 : ℝ) / ((p : ℝ) + 1)) : ℂ)) *
      (∏ j : Fin (2 * R),
        let u := γ j.castSucc
        let u' := γ j.succ
        let d := Nat.gcd u.2 u'.2
        let b := u.2 / d
        let a := u'.2 / d
        let detw : ℤ := u.1.1 * u'.1.2 - u.1.2 * u'.1.1
        (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * VmassX x N k lam) * ((D : ℝ) / (d : ℝ)) *
          η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * h a * star (h b) *
          HminRel x ψ A₀ Y ((-detw) / (d : ℤ)) a b)

/-- Rough-filtered primitive minor-arc sum `SminPrimRoughX`. -/
def SminPrimRoughX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℂ :=
  ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'
      else 0

/-- Absolute primitive minor-arc sum `SabsPrimX`. -/
def SabsPrimX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (h : ℕ → ℂ) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℝ :=
  ∑ a' ∈ AYX x N k lam Y, ∑ b' ∈ AYX x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * h a' * star (h b') *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0

/-- `pairTDX` at dyadic scale `D`. -/
def pairTDX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (h : ℕ → ℂ) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSetX x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KTX x N k lam η ψ A₀ h (Jpar x ι) D Y u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

/-- `CsetDX` of products of `J + 1` marks from `markSetX`. -/
def CsetDX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J D Y M₁ b : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (8 * D * Y)).filter (fun c => isProdCardX x N k lam (J + 1) c ∧ D * Y * M₁ ≤ c * b)

/-- Scale hypotheses `MinorRangesX` uniformly for `|N| <= M₁ M₂ / 250`. -/
def MinorRangesX (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (J M₁ M₂ Y D : ℕ) : Prop :=
  x ^ (1 / 20 : ℝ) ≤ (M₁ : ℝ) ∧ x ^ (39 / 100 : ℝ) ≤ (M₂ : ℝ) ∧
    x ^ (3 / 4 : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) ∧ (M₁ : ℝ) * (M₂ : ℝ) ≤ x ∧
    (N.natAbs : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) / 250 ∧
    1 ≤ Y ∧ (AYX x N k lam Y).Nonempty ∧
    1 ≤ D ∧ Real.exp ((J : ℝ) * lam 1) / 2 ≤ (D : ℝ) ∧ D ≤ (4 * Y) ^ (2 * J)

/-! ## Uniform-in-N block statements -/

def ExciseXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    ‖((QYX x N k lam η h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y : ℝ) : ℂ) -
        QmajYX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) h (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y -
        SminPrimRoughX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β‖ ≤
      C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log x ^ (-E)

def Lem93AbsXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    ‖SminPrimRoughX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β -
        ∑ r ∈ DyadicR x ι lam Y,
          ((VmassX x N k lam ^ 2 / ((2 ^ r : ℕ) : ℝ) : ℝ) : ℂ) *
            pairTDX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) ζ ι h M₁ M₂ a b c₂ d₂ Y α β (2 ^ r)‖ ≤
      30 * (k : ℝ) * ((Jpar x ι : ℝ) ^ 2 + (Jpar x ι : ℝ) * (8 * Real.log x + 6)) *
        Real.exp (-(lam 1)) *
        SabsPrimX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β

def SabsPrimXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (lam : ℕ → ℝ) (M₁ M₂ a b c₂ d₂ : ℕ) (α β : ℕ → ℂ),
    TIIDataX x N k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ C ζ ζβ M₁ M₂ a b c₂ d₂ α β →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ Y : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty →
    SabsPrimX x N k lam η ψ (A0parX C E ζ ζβ ι ϱ k) ζ h a b c₂ d₂ Y α β ≤
      C' * VmassX x N k lam ^ 2 * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) *
        Real.log x ^ (4 * C + 3 * A0parX C E ζ ζβ ι ϱ k + 8)

def SDSumXStmt : Prop :=
  ∀ (θ₂ ι ϱ B₀ : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    2 ≤ B₀ → 1 ≤ k →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → (N.natAbs : ℝ) ≤ x →
  ∀ lam : ℕ → ℝ, Family x k lam B₀ θ₂ →
  ∀ Y M₁ b : ℕ, 1 ≤ Y → (AYX x N k lam Y).Nonempty → 1 ≤ M₁ → b ≤ 2 * M₁ →
    ∑ r ∈ DyadicR x ι lam Y,
      (kappaJX x N k lam (Jpar x ι) *
          ((CsetDX x N k lam (Jpar x ι) (2 ^ r) Y M₁ b).card : ℝ) /
          (((2 ^ r : ℕ) : ℝ) * (Y : ℝ))) ^ (1 - 1 / (2 * (Rpar x ϱ : ℝ))) ≤ C'

def MinBadXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ C E ζβ : ℝ) (k : ℕ), ParamHypX θ₂ ζ ι ϱ C E ζβ k →
  ∀ η ψ : ℝ → ℝ, IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  let A₀ := A0parX C E ζ ζβ ι ϱ k
  ∀ (lam : ℕ → ℝ), Family x k lam (B0parX C E ζ ζβ ι ϱ k) θ₂ →
  ∀ (M₁ M₂ a b c₂ d₂ Y D : ℕ), MinorRangesX x N k lam (Jpar x ι) M₁ M₂ Y D →
    M₁ ≤ a → b ≤ 2 * M₁ → M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
  ∀ (α β : ℕ → ℂ), (∀ m, ‖α m‖ ≤ Real.log x ^ C) → (∀ n, ‖β n‖ ≤ Real.log x ^ C) →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let pairT := ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam J : ℂ) *
      ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        ∑ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          star (fD x ζ a b c₂ d₂ α β u) * KTX x N k lam η ψ A₀ h J D Y u u' *
            fD x ζ a b c₂ d₂ α β u'
    let pairA := ∑ g ∈ Finset.range N.natAbs, (kappaJX x N k lam J : ℂ) *
      ∑ u ∈ stateSetX x N k lam J D Y M₁ M₂ g,
        ∑ u' ∈ stateSetX x N k lam J D Y M₁ M₂ g,
          star (fD x ζ a b c₂ d₂ α β u) * KAX x N k lam η ψ A₀ h J D Y g u u' *
            fD x ζ a b c₂ d₂ α β u'
    ‖pairT - pairA‖ ≤
      C' * (D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ) * Real.log x ^ (-(E + 1))

def MinTransferXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ B₀ E : ℝ) (k : ℕ),
    MinorParamHyp θ₂ ζ ι ϱ → 2 ≤ B₀ → 1 ≤ k → 0 < E →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  ∀ (A₀ : ℝ) (lam : ℕ → ℝ), 0 < A₀ → Family x k lam B₀ θ₂ →
  ∀ (M₁ M₂ Y D : ℕ), MinorRangesX x N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
    let J := Jpar x ι
    let R := Rpar x ϱ
    let Wbox : ℤ := KcShiftTII.Wpar R D Y
    ∀ Mbound : ℝ, 0 ≤ Mbound →
      (∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
        ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ Wbox s t₀ r‖ ≤ Mbound) →
      ‖TRX x N k lam η ψ A₀ h J R D Y M₁ M₂ /
          (((D : ℝ) * (Y : ℝ) * (M₁ : ℝ) * (M₂ : ℝ)) : ℂ)‖ ≤
        15 * Mbound + C' * Real.log x ^ (-(2 * (R : ℝ)) * E)

def MinContrXStmt : Prop :=
  ∀ (θ₂ ζ ι ϱ t E₀ A₀ : ℝ) (k : ℕ),
    MinorParamHyp θ₂ ζ ι ϱ → 0 < E₀ → E₀ < t → t + 1 ≤ A₀ → 1 ≤ k →
    2 * t < ι * (k : ℝ) → t + ϱ < ι * (k : ℝ) →
  ∀ (η ψ : ℝ → ℝ), IsBump η → IsCutoff ψ →
  ∃ C' : ℝ, 0 < C' ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 →
  let c := 1 + 3 * A₀ + 2 * (k : ℝ)
  ∀ (lam : ℕ → ℝ),
    Family x k lam (200 * (2 * t + 2 * c + (k : ℝ) * (ϱ + ι) + 20 * A₀ + 20)) θ₂ →
  ∀ (M₁ M₂ Y D : ℕ), MinorRangesX x N k lam (Jpar x ι) M₁ M₂ Y D →
  ∀ h : ℕ → ℂ, (∀ a', ‖h a'‖ ≤ 1) →
  ∀ s t₀ r : ℝ, 1 ≤ s → s ≤ 16 → 1 ≤ t₀ → t₀ ≤ 2 → 0 ≤ r → r < 1 →
    let J := Jpar x ι
    let R := Rpar x ϱ
    let Wbox : ℤ := KcShiftTII.Wpar R D Y
    ‖MRX x N k lam η ψ A₀ h J R D Y M₁ M₂ Wbox s t₀ r‖ ≤
      C' * Real.log x ^ (-(2 * (R : ℝ)) * E₀)

end KcShift148.Minor
