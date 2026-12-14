import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.CertTypes
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CitedPremisesK2
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic.BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge

/-
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Adapted from BuchstabSwitchingK2.FiniteSlabs.SwitchedAnalyticBridge (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators Classical Topology
open Complex MeasureTheory Set Filter ArithmeticFunction

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedAnalytic :
    (∀ (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    {grids : BuchstabSwitchingK2.FiniteSlabs.SharedPrimeGrids} {envTab : BuchstabSwitchingK2.FiniteSlabs.EnvTab} {qrTab : BuchstabSwitchingK2.FiniteSlabs.QrTab} {c : BuchstabSwitchingK2.FiniteSlabs.FiniteCellCert}
    {totMainHi totRemHi totEndHi : ℤ} {N : ℕ}
    (hsw : BuchstabSwitchingK2.FiniteSlabs.foldSwitchGroups grids envTab qrTab c c.switchGroups 0 0 0 = some (totMainHi, totRemHi, totEndHi))
    (heven : Even N) (hN_pos : 0 < N)
    (hstep : 0 < c.stepInv) (hzy : c.zBin ≤ c.yBin)
    (hlo : (c.aNum : ℝ) / (c.aDen : ℝ) ≤ Real.log (N : ℝ))
    (hhi : Real.log (N : ℝ) ≤ (c.bNum : ℝ) / (c.bDen : ℝ))
    (qLo qHi : BuchstabSwitchingK2.FiniteSlabs.SwitchGroupCert → ℝ) (incZero : BuchstabSwitchingK2.FiniteSlabs.SwitchGroupCert → Bool)
    (hCoverOne : ∀ t ∈ BuchstabSwitchingK2.FiniteSlabs.oneMedTriples N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
        (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))),
        ∃ g ∈ c.switchGroups, qLo g < (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ qHi g)
    (hCoverZero : (BuchstabSwitchingK2.FiniteSlabs.zeroMedTriples N (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ)))).Nonempty →
        ∃ g ∈ c.switchGroups, incZero g = true)
    (hGroups : ∀ g ∈ c.switchGroups,
        BuchstabSwitchingK2.FiniteSlabs.SwitchGroupAnalyticHyp grids envTab qrTab c g N
          (BuchstabSwitchingK2.FiniteSlabs.sieveVolume N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))))
          (BuchstabSwitchingK2.FiniteSlabs.groupTripleSum c.mode N (Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ)))
            (Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))) (qLo g) (qHi g) (incZero g))),
let Z := Real.exp ((c.zBin : ℝ) / (c.stepInv : ℝ))
    let Y := Real.exp ((c.yBin : ℝ) / (c.stepInv : ℝ))
    BuchstabSwitchingK2.FiniteSlabs.switchedTripleSum c.mode N Z Y ≤
      (((totMainHi + totRemHi + totEndHi : ℤ) : ℝ) / (BuchstabSwitchingK2.FiniteSlabs.SCALE : ℝ)) *
        (BuchstabSwitchingK2.FiniteSlabs.modeVolumeX c.mode (N : ℝ) * BuchstabSwitchingK2.FiniteSlabs.sieveVolume N Z)) := by
  exact BuchstabSwitchingK2.FiniteSlabs.switchedTripleSum_le_of_certs
