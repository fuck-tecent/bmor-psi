import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.Excision
import Conjectures.Goldbach.KcShiftProp95ShortIntervalPerMultiplier.Reduction.L93
noncomputable section
open Finset Classical
namespace KcShift95.Reduction
open KcShiftTII KcShiftTII.C2Red
set_option maxHeartbeats 4000000 in
noncomputable def KTw (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ : ℝ)
    (W : KcSec10.W.TW) (J D Y : ℕ) (u u' : (ℕ × ℕ) × ℕ) : ℂ :=
  let d := Nat.gcd u.2 u'.2
  let b := u.2 / d
  let a := u'.2 / d
  let detv : ℤ := (u.1.1 : ℤ) * (u'.1.2 : ℤ) - (u.1.2 : ℤ) * (u'.1.1 : ℤ)
  if b ∈ AY x N k lam Y ∧ a ∈ AY x N k lam Y ∧ D ≤ d ∧ d < 2 * D ∧ (d : ℤ) ∣ detv then
    (((1 : ℝ) / (((J + 1 : ℝ) ^ k) * Vmass x N k lam) * ((D : ℝ) / (d : ℝ)) *
      η ((a : ℝ) / (Y : ℝ)) * η ((b : ℝ) / (Y : ℝ))) : ℂ) * ((W.w a b ((u.1.1/u.2)*u'.1.2) ((u'.1.1/u'.2)*u.1.2) : ℝ) : ℂ) *
      Hmin x N ψ A₀ Y (detv / (d : ℤ)) a b
  else 0

set_option maxHeartbeats 4000000 in
noncomputable def pairTDw (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ ι : ℝ)
    (W : KcSec10.W.TW) (M₁ M₂ a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) (D : ℕ) : ℂ :=
  ∑ g ∈ Finset.range N.natAbs, (kappaJ x N k lam (Jpar x ι) : ℂ) *
    ∑ u ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
      ∑ u' ∈ stateSet x N k lam (Jpar x ι) D Y M₁ M₂ g,
        star (fD x ζ a b c₂ d₂ (fun m => star (α m)) β u) *
          KTw x N k lam η ψ A₀ W (Jpar x ι) D Y u u' *
          fD x ζ a b c₂ d₂ (fun m => star (α m)) β u'

set_option maxHeartbeats 4000000 in
noncomputable def SabsPrimW (x : ℝ) (N : ℤ) (k : ℕ) (lam : ℕ → ℝ) (η ψ : ℝ → ℝ) (A₀ ζ : ℝ)
    (W : KcSec10.W.TW) (a b c₂ d₂ Y : ℕ) (α β : ℕ → ℂ) : ℝ :=
  ∑ a' ∈ AY x N k lam Y, ∑ b' ∈ AY x N k lam Y,
    ∑ m ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ r ∈ (Finset.Ioc a b).filter (fun m => m = 1 ∨ Real.exp (Real.log x ^ ζ) < (m.minFac : ℝ)),
    ∑ n ∈ Finset.Ioc c₂ d₂, ∑ s ∈ Finset.Ioc c₂ d₂,
      if Nat.Coprime a' b' ∧ Nat.Coprime b' s ∧ Nat.Coprime a' n ∧ Nat.Coprime m s ∧
          Nat.Coprime r n then
        ‖((η ((a' : ℝ) / (Y : ℝ)) * η ((b' : ℝ) / (Y : ℝ)) : ℝ) : ℂ) * ((W.w a' b' (m*n) (r*s) : ℝ) : ℂ) *
          α m * star (α r) * β n * star (β s) *
          Hmin x N ψ A₀ Y ((b' : ℤ) * m * n - (a' : ℤ) * r * s) a' b'‖
      else 0


end KcShift95.Reduction
