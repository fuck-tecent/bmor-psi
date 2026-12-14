import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterExponents
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.OuterSandwich
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauPrincipal
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.CubicFinal
import Conjectures.Goldbach.HeathBrown1986Tau3Ap21over41.HBLarge

/-!
Prime-modulus specialization of the geometric partition argument from
FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer. Its endpoint and
cell lemmas hold unchanged for a fixed prime modulus. Here we apply them
after removing all boxes outside the residual range, so the exponent
survives the passage to a sharp cutoff and an exact progression average.
-/

noncomputable section
open Finset Dwork.Tau Dwork.Tau.Partition
open private Dwork.Tau.pay_cells Dwork.Tau.pay_fringe from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauTransfer

namespace Dwork.FKM

theorem primeBox_of_hardBox (h : HardBox) : PrimeBox :=
  primeBox_of_branches (principal_of_cubic cubic) small large_hb h

theorem primeSaving_of_primeBox (h : PrimeBox) : PrimeSaving := by
  obtain ⟨C,hC,hbox⟩ := h
  let η := (1 / 800000 : ℝ)
  have he : 8 * η = (1 / 100000 : ℝ) := by unfold η; norm_num
  have he0 : 0 < η := by unfold η; norm_num
  have he1 : η ≤ 1 / 4 := by unfold η; norm_num
  obtain ⟨D,hD,hd⟩ := tau3_le_rpow (η / 2) (by positivity)
  refine ⟨(2 / η + 2) ^ 3 * C + 16 * D, by positivity, ?_⟩
  intro X q a hX hq ha hqX
  apply error_of_classes hq.pos
  intro b hb
  have hx : 1 ≤ X := by omega
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx
  have hq' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx'
    (by norm_num : (522 / 1000 : ℝ) ≤ 3 / 4))
  have hR : 1 ≤ 1 + (X : ℝ) ^ (-η) := le_add_of_nonneg_right (by positivity)
  obtain ⟨L,hL,hcost⟩ := cover hx he0
  have hgrid := comparison hR hL (q := q) (a := a) (b := b)
    (B := C * ((X : ℝ) / q) * (X : ℝ) ^ (-(1 / 100000 : ℝ))) (by positivity)
    (fun u U v V w W hP => hbox X q u U v V w W hX hq hqX hP a b ha hb)
  refine hgrid.trans ?_
  have hp := Dwork.Tau.pay_fringe hx hq.pos hq' he0 he1 hD hd
  refine (add_le_add (add_le_add (Dwork.Tau.pay_cells hx hC he0 he hcost) (hp a)) (hp b)).trans ?_
  rw [show (1 / 1600000 : ℝ) = η / 2 by unfold η; norm_num]
  exact le_of_eq (by ring)

theorem prime_saving (h : HardBox) : PrimeSaving :=
  primeSaving_of_primeBox (primeBox_of_hardBox h)

theorem prime_saving_of_smoothBox (h : SmoothBox) : PrimeSaving :=
  prime_saving (hardBox_of_smoothBox h)

end Dwork.FKM
