import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic
import Conjectures.NegMoments.ZetaHadamardVerticalDeriv

/-!
Reindex the Hadamard zero sum from ZetaHadamardVerticalDeriv by the imaginary
parts of the zeros. The imported formula uses the factorization of Andrew
V. Sutherland and the Prime Number Theorem And project. The equivalence and
the multiplicity identity are from NegMomentVertical in the same source.
-/

noncomputable section
namespace CesOsc

def zeroMass : ℝ := 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi)

open private
  Complex.riemannXi
  SchoenfeldRH.riemannXi_zero_re_of_RH
  SchoenfeldRH.hasSum_zero_inv_norm_sq
  SchoenfeldRH.xiConst
  NegMomentVertical.Z NegMomentVertical.eqv NegMomentVertical.orders
  from Conjectures.NegMoments.ZetaHadamardVerticalDeriv

theorem hasSum_zeroMass (hRH : RiemannHypothesis) :
    HasSum (fun u : ℝ => (mult u : ℝ) / ‖rho u‖ ^ 2) zeroMass := by
  let ordinate : NegMomentVertical.Z → ℝ := fun z => z.val.im
  have recovers (z : NegMomentVertical.Z) : rho (ordinate z) = z.val := by
    have h : z.val.re = 1 / 2 :=
      SchoenfeldRH.riemannXi_zero_re_of_RH hRH (NegMomentVertical.eqv z).property
    apply Complex.ext <;> simp [rho, ordinate, h]
  have hinj : Function.Injective ordinate := by
    intro z w he
    exact Subtype.ext ((recovers z).symm.trans ((congrArg rho he).trans (recovers w)))
  have hvan (u : ℝ) (hu : u ∉ Set.range ordinate) : (mult u : ℝ) / ‖rho u‖ ^ 2 = 0 := by
    have hm : mult u = 0 := by
      by_contra hn
      have hz : riemannZeta (rho u) = 0 := apply_eq_zero_of_analyticOrderNatAt_ne_zero hn
      have hr : (rho u).re = 1 / 2 := by simp [rho]
      apply hu
      exact ⟨⟨rho u, by rw [hr]; norm_num, by rw [hr]; norm_num, hz⟩, by simp [ordinate, rho]⟩
    rw [hm, Nat.cast_zero, zero_div]
  rw [show zeroMass = 2 * SchoenfeldRH.xiConst by unfold zeroMass SchoenfeldRH.xiConst; ring]
  apply (hinj.hasSum_iff hvan).mp
  apply (NegMomentVertical.eqv.hasSum_iff.mpr
    (SchoenfeldRH.hasSum_zero_inv_norm_sq hRH)).congr_fun
  intro z
  change (analyticOrderNatAt riemannZeta (rho (ordinate z)) : ℝ) / ‖rho (ordinate z)‖ ^ 2 =
    (analyticOrderNatAt Complex.riemannXi z.val : ℝ) / ‖z.val‖ ^ 2
  rw [recovers, NegMomentVertical.orders]

end CesOsc
