import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.EnergyDefs
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.MeanBasic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.LargeFourier

/-!
We smooth the longest interval by taking m independent positive shifts
in {1,...,L}. Only elementary finite Fourier inversion is needed.
-/
noncomputable section
open Finset
namespace Dwork.Tau.Mean

def main (q u U v V : ℕ) (I : Finset ℕ) : ℝ :=
  ((Recip.units q u U).card : ℝ) * (Recip.units q v V).card * I.card / q

def osc (a : ℤ) (q u U v V w W : ℕ) : ℝ :=
  |N q (res a q) (Ioc u U) (Ioc v V) (Ioc w W) - main q u U v V (Ioc w W)|

def weight {q : ℕ} [NeZero q] (I : Finset ℕ) (L m : ℕ) (t : ZMod q) : ℂ :=
  coef I t * (coef (Icc 1 L) (-t) / (L : ℂ)) ^ m

def full (a : ℤ) (q u U v V : ℕ) [NeZero q] (I : Finset ℕ) (L m : ℕ) : ℂ :=
  (q : ℂ)⁻¹ * ∑ t ∈ (univ : Finset (ZMod q)).erase 0,
    weight I L m t * Recip.block u U v V (res a q) t

def coeffAt (q : ℕ) (I : Finset ℕ) (L m t : ℕ) : ℂ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    (q : ℂ)⁻¹ * weight I L m (t : ZMod q)

def low (a : ℤ) (q u U v V : ℕ) (I : Finset ℕ) (L m H : ℕ) : ℝ :=
  ‖∑ t ∈ Icc 1 H, coeffAt q I L m t * row a q u U v V t‖

end Dwork.Tau.Mean
