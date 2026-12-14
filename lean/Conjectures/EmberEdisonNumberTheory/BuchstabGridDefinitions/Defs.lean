import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA

open scoped Classical
open MeasureTheory intervalIntegral

noncomputable section

section Constants

noncomputable def gammaEM : ℝ := Real.eulerMascheroniConstant

noncomputable def eGamma : ℝ := Real.exp gammaEM

noncomputable def eNegGamma : ℝ := Real.exp (-gammaEM)

noncomputable def cBuchstab : ℝ := 2 * eGamma

noncomputable def twoENegGamma : ℝ := 2 * eNegGamma

end Constants

section BuchstabODE

noncomputable def buchstabPairAux (c : ℝ) : ℕ → ℝ → ℝ × ℝ
  | 0, s =>
      if s ≤ 0 then (0, 0) else (c / s, 0)
  | n + 1, s =>
      if s ≤ (n : ℝ) + 2 then
        buchstabPairAux c n s
      else if n = 0 then
        (c / s, (∫ t in (2 : ℝ)..s, (buchstabPairAux c 0 (t - 1)).1) / s)
      else
        let prev := buchstabPairAux c n ((n : ℝ) + 2)
        ( (((n : ℝ) + 2) * prev.1 + ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).2) / s,
          (((n : ℝ) + 2) * prev.2 + ∫ t in ((n : ℝ) + 2)..s, (buchstabPairAux c n (t - 1)).1) / s )

noncomputable def buchstabPair (c s : ℝ) : ℝ × ℝ :=
  buchstabPairAux c (Nat.ceil s) s

noncomputable def buchstabF (c s : ℝ) : ℝ := (buchstabPair c s).1

noncomputable def buchstabf (c s : ℝ) : ℝ := (buchstabPair c s).2

noncomputable def buchstabWAux : ℕ → ℝ → ℝ
  | 0, u => 1 / u
  | k + 1, u =>
      if u ≤ (k : ℝ) + 2 then
        buchstabWAux k u
      else
        (((k : ℝ) + 2) * buchstabWAux k ((k : ℝ) + 2) +
          ∫ t in ((k : ℝ) + 2)..u, buchstabWAux k (t - 1)) / u

noncomputable def buchstabW (u : ℝ) : ℝ :=
  if u ≤ 1 then 0 else buchstabWAux ⌊u - 1⌋₊ u

end BuchstabODE

section ContinuousIntegrals

noncomputable def oneDDirectF (k1 : ℚ) (θ a b : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) * ∫ t in a..b, buchstabF cBuchstab ((θ - t) / (k1 : ℝ)) / t

noncomputable def twoDTriDirectf (k1 : ℚ) (θ a b : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) *
    ∫ t1 in a..b, ∫ t2 in t1..b, buchstabf cBuchstab ((θ - t1 - t2) / (k1 : ℝ)) / (t1 * t2)

noncomputable def twoDDirectf (k1 : ℚ) (θ a1 b1 a2 b2 : ℝ) : ℝ :=
  (twoENegGamma / (k1 : ℝ)) *
    ∫ t1 in a1..b1, ∫ t2 in a2..b2, buchstabf cBuchstab ((θ - t1 - t2) / (k1 : ℝ)) / (t1 * t2)

noncomputable def threePrimeU (a1 b1 : ℝ) (lo2 : ℝ → ℝ) : ℝ :=
  ∫ t1 in a1..b1, ∫ t2 in lo2 t1..((1 - t1) / 2), 1 / (t1 * t2 * (1 - t1 - t2))

noncomputable def track1Kernel4 (K_sw t1 t2 t3 t4 : ℝ) : ℝ :=
  let sw := K_sw * buchstabW ((1 - (t1 + t2 + t3 + t4)) / t2)
  let θ := (249 / 448 : ℝ)
  if 2 * t4 ≤ θ ∧ t4 + 2 * t3 ≤ θ ∧ t4 + t3 + 2 * t2 ≤ θ ∧ t4 + t3 + t2 + 2 * t1 ≤ θ then
    min (twoENegGamma * buchstabF cBuchstab ((θ - (t1 + t2 + t3 + t4)) / t2)) sw
  else sw

noncomputable def wuTermIntegralTrack1 (k1 k2 σ : ℚ) (K_sw : ℝ) : Fin 15 → ℝ
  | ⟨0, _⟩ => (twoENegGamma / (k1 : ℝ)) * buchstabf cBuchstab (((249 / 448 : ℝ)) / (k1 : ℝ))
  | ⟨1, _⟩ => (twoENegGamma / (k2 : ℝ)) * buchstabf cBuchstab (((249 / 448 : ℝ)) / (k2 : ℝ))
  | ⟨2, _⟩ => oneDDirectF k1 (249 / 448) (k1 : ℝ) (25 / 128)
  | ⟨3, _⟩ => oneDDirectF k1 (249 / 448) (25 / 128) (1 / 4)
  | ⟨4, _⟩ => oneDDirectF k1 (249 / 448) (1 / 4) (57 / 224)
  | ⟨5, _⟩ => oneDDirectF k1 (249 / 448) (57 / 224) (1 / 3)
  | ⟨6, _⟩ => oneDDirectF k1 (249 / 448) (25 / 128) (σ : ℝ)
  | ⟨7, _⟩ => twoDTriDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ)
  | ⟨8, _⟩ => twoDDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ) (k2 : ℝ) (25 / 128)
  | ⟨9, _⟩ => twoDDirectf k1 (249 / 448) (k1 : ℝ) (k2 : ℝ) (25 / 128) (σ : ℝ)
  | ⟨10, _⟩ => K_sw * threePrimeU (σ : ℝ) (1 / 3) (fun t1 => t1)
  | ⟨11, _⟩ => K_sw * threePrimeU (k1 : ℝ) (1 / 3) (fun _ => 1 / 3)
  | ⟨12, _⟩ => K_sw * threePrimeU (k2 : ℝ) (σ : ℝ) (fun _ => (σ : ℝ))
  | ⟨13, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in t3..(k2 : ℝ),
          track1Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)
  | ⟨14, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in (k2 : ℝ)..(σ : ℝ),
          track1Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)

noncomputable def lichtmanThetaDir (w α : ℝ) : ℝ :=
  if w ≤ 25 / 128 - (3 / 4) * α then 153 / 256 - (3 / 8) * α
  else if w ≤ 25 / 128 then max (153 / 256 - (3 / 8) * α) ((1 + w) / 2)
  else if w ≤ 57 / 224 then (57 / 64 - (3 / 2) * w)
  else 1 / 2

noncomputable def lichtmanThPiece (z : ℝ) : ℝ :=
  if z ≤ 25 / 128 then (1 + z) / 2 else 57 / 64 - (3 / 2) * z

noncomputable def lichtmanTheta3Raw (x y z : ℝ) : ℝ :=
  let b1 := (1 + x) / 2
  let b2 := (1 + y) / 2
  let b3 := lichtmanThPiece (x + y)
  let b4 := lichtmanThPiece (x + y + z)
  let x5 := min (153 / 256 - (3 / 8) * z) (1 - 2 * y)
  let b5 := if b1 ≤ x5 then x5 else 1 / 2
  let x6 := min (153 / 256 - (3 / 8) * y) (1 - 2 * z)
  let b6 := if b1 ≤ x6 then x6 else 1 / 2
  let v7 := lichtmanThPiece (x + z)
  let b7 := if x + 2 * y + z ≤ v7 then v7 else 1 / 2
  let v8 := lichtmanThPiece (y + z)
  let b8 := if 2 * x + y + z ≤ v8 then v8 else 1 / 2
  max (max (max b1 b2) (max b3 b4)) (max (max b5 b6) (max b7 b8))

noncomputable def lichtmanTheta3 (x y z : ℝ) : ℝ :=
  max (1 / 2) (lichtmanTheta3Raw x y z)

noncomputable def gEffKernel3D (G_sw t u v : ℝ) : ℝ :=
  let th := lichtmanTheta3 v u t
  let s := (th - t - u - v) / v
  let sw := G_sw * buchstabW ((1 - t - u - v) / v)
  if 2 * t < th ∧ t + 2 * u < th ∧ t + u + 2 * v < th then
    min (buchstabF cBuchstab s) sw - 1
  else sw - 1

noncomputable def g1Integral3D (G_sw ℓ eps : ℝ) : ℝ :=
  1 / ℓ -
    ∫ t in eps..ℓ, ∫ u in eps..t, ∫ v in eps..u, gEffKernel3D G_sw t u v / (t * u * v ^ 2)

noncomputable def deltaExIntegral : ℝ :=
  ∫ t in (25 / 128 : ℝ)..(19 / 96 : ℝ),
    buchstabf cBuchstab ((57 / 64 - (5 / 2) * t) / t) / t ^ 2

noncomputable def track2Kernel4 (K_sw t1 t2 t3 t4 : ℝ) : ℝ :=
  let sw := K_sw * buchstabW ((1 - (t1 + t2 + t3 + t4)) / t2)
  let th := lichtmanTheta3 t4 t3 t2
  if t4 ≤ 25 / 128 ∧ 2 * t4 < th ∧ t4 + 2 * t3 < th ∧ t4 + t3 + 2 * t2 < th ∧ t4 + t3 + t2 + 2 * t1 < th then
    min (twoENegGamma * buchstabF cBuchstab ((th - (t1 + t2 + t3 + t4)) / t2)) sw
  else sw

noncomputable def wuTermIntegralTrack2 (k1 k2 σ : ℚ) (_G_sw K_sw : ℝ) : Fin 15 → ℝ
  | ⟨0, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 0
  | ⟨1, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 1
  | ⟨2, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (k1 : ℝ)..(25 / 128), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨3, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (25 / 128 : ℝ)..(1 / 4), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨4, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 4
  | ⟨5, _⟩ => wuTermIntegralTrack1 k1 k2 σ K_sw 5
  | ⟨6, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t in (25 / 128 : ℝ)..(σ : ℝ), buchstabF cBuchstab ((max (lichtmanThetaDir t (k1 : ℝ)) (249 / 448) - t) / (k1 : ℝ)) / t
  | ⟨7, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨8, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in (k2 : ℝ)..(25 / 128),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨9, _⟩ => (twoENegGamma / (k1 : ℝ)) *
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in (25 / 128 : ℝ)..(σ : ℝ),
        let th := max (max (lichtmanThetaDir (t1 + t2) (k1 : ℝ))
          (if t2 ≤ 107 / 480 ∧ t2 + 2 * t1 ≤ lichtmanThetaDir t2 (k1 : ℝ) then lichtmanThetaDir t2 (k1 : ℝ) else 1 / 2))
          (if t2 < 1 / 3 ∧ t2 + 2 * t1 ≤ 249 / 448 then (249 / 448 : ℝ) else 1 / 2)
        buchstabf cBuchstab ((th - t1 - t2) / (k1 : ℝ)) / (t1 * t2)
  | ⟨10, _⟩ => K_sw * threePrimeU (σ : ℝ) (1 / 3) (fun t1 => t1)
  | ⟨11, _⟩ => K_sw * threePrimeU (k1 : ℝ) (1 / 3) (fun _ => 1 / 3)
  | ⟨12, _⟩ => K_sw * threePrimeU (k2 : ℝ) (σ : ℝ) (fun _ => (σ : ℝ))
  | ⟨13, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in t3..(k2 : ℝ),
          track2Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)
  | ⟨14, _⟩ =>
      ∫ t1 in (k1 : ℝ)..(k2 : ℝ), ∫ t2 in t1..(k2 : ℝ),
        ∫ t3 in t2..(k2 : ℝ), ∫ t4 in (k2 : ℝ)..(σ : ℝ),
          track2Kernel4 K_sw t1 t2 t3 t4 / (t1 * t2 ^ 2 * t3 * t4)

end ContinuousIntegrals

end

end OnePlusA
