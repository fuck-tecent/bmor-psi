import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.LargeFourier

/-!
The frequency multiplicities of D. R. Heath-Brown, *The divisor function d₃(n)
in arithmetic progressions*, Acta Arith. 47 (1986), §6, (6.1)–(6.2).
https://matwbn.icm.edu.pl/ksiazki/aa/aa47/aa4713.pdf
-/

noncomputable section
open Finset

namespace Dwork.Tau
open Recip

variable {q : ℕ} [NeZero q]

/-- Collect the absolute Fourier weights at the quotient frequency. -/
def freqMass (a v V w W : ℕ) (k : ZMod q) : ℝ :=
  ∑ t ∈ (univ : Finset (ZMod q)).erase 0, ∑ y ∈ units q v V,
    if freq a t y = k then ‖coef (Ioc w W) t‖ else 0

theorem freqMass_nonneg (a v V w W : ℕ) (k : ZMod q) : 0 ≤ freqMass a v V w W k := by
  unfold freqMass
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (norm_nonneg _) le_rfl

end Dwork.Tau
