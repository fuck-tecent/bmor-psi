import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.TaperDefs
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubic

/-! Low frequencies in the truncated Fourier transform of a cyclic box.
Both the coefficients and the rank-three sum are unnormalized. -/

noncomputable section
open Finset Filter Dwork.Tau

namespace Dwork.FKM

def freqScale (X p U : ℕ) : ℝ := (p : ℝ) / U * (X : ℝ) ^ (4 / 10000 : ℝ)

def bandNZ (P : ℝ) : Finset ℤ := (band P).erase 0

def tapered3 {p : ℕ} [NeZero p] (a : ZMod p) (P R T : ℝ) (x y z : ℤ) : ℂ :=
  ∑ i ∈ bandNZ P, ∑ j ∈ bandNZ R, ∑ k ∈ bandNZ T,
    ((chi P i : ℂ) * expo (-(i:ℝ) * x / p)) *
    ((chi R j : ℂ) * expo (-(j:ℝ) * y / p)) *
    ((chi T k : ℂ) * expo (-(k:ℝ) * z / p)) * K3 (a * (i : ZMod p) * (j : ZMod p) * (k : ZMod p))

def TaperedBound : Prop :=
  ∀ᶠ X : ℕ in atTop, ∀ (p U V W : ℕ) [NeZero p],
    HardRange X p U V W → ∀ a : ZMod p, IsUnit a → ∀ x y z : ℤ,
      |x| ≤ 5 * (U:ℤ) → |y| ≤ 5 * (V:ℤ) → |z| ≤ 5 * (W:ℤ) →
        ‖tapered3 a (freqScale X p U) (freqScale X p V) (freqScale X p W) x y z‖ ≤
          (p:ℝ)^2 * (X:ℝ)^(-(1/1000:ℝ))

end Dwork.FKM
