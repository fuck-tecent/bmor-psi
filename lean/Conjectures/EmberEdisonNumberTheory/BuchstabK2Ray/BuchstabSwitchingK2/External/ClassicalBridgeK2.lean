import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.NumericalConstants.ExplicitConstants
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.SchoenfeldRH.PrimeCountingRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.RobinOmega.PrimeFactorCount
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.MertensSums.ReciprocalPrimeSums
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.EulerProductV.ProductAsymptotic
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.External.BuchstabSeries.DelayDiffEqIdentity
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.PreSieveBonferroni
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.BSetSieveBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.BilinearRBBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.LargeSieve.MultiplicativeLargeSieve
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.Bridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Main

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/ClassicalBridgeK2.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.External

def SlabListEnclosurePremiseK2 (slabs : List BuchstabSwitchingK2.SlabCert) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ c ∈ slabs, ∀ N : ℕ,
      Even N → c.X_lo ≤ N → N < c.X_hi →
      ∃ scale : ℚ, 0 < scale ∧
        1 + (c.main_lb - c.err_ub) * scale ≤ BuchstabSwitchingK2.switchingBalance1p2 N c.z c.y

def LowRangeGapPremiseK2 (X_split : ℕ) : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ N : ℕ, Even N → 4 * 10 ^ 18 ≤ N → N < X_split →
      ∃ (z y : ℕ) (scale margin : ℚ),
        2 ≤ z ∧ z ≤ y ∧ N ≤ y ^ 3 ∧ 0 < margin ∧ 0 < scale ∧
        1 + margin * scale ≤ BuchstabSwitchingK2.switchingBalance1p2 N z y

theorem lowDecadeGapPremiseK2_of_splitChain
    {X_split : ℕ} {slabs : List BuchstabSwitchingK2.SlabCert}
    (hLow : LowRangeGapPremiseK2 X_split)
    (hchain :
      BuchstabSwitchingK2.checkSlabChain
        X_split BuchstabSwitchingK2.asymptoticCert.X_LS slabs = true)
    (hSlabs : SlabListEnclosurePremiseK2 slabs) :
    LowDecadeGapPremiseK2 := by
  intro hGRH N hN hlo hhi
  by_cases hlt : N < X_split
  · exact hLow hGRH N hN hlo hlt
  · have hge : X_split ≤ N := le_of_not_gt hlt
    have hmem := BuchstabSwitchingK2.checkSlabChainAux_mem_valid
      slabs X_split BuchstabSwitchingK2.asymptoticCert.X_LS hchain
    rcases hmem.2 N hge hhi with ⟨c, hc_mem, hc_lo, hc_hi⟩
    rcases BuchstabSwitchingK2.SlabCert.valid_sound (hmem.1 c hc_mem) with
      ⟨_, hz2, hzy, hy3, hnet_pos, hnet_le⟩
    rcases hSlabs hGRH c hc_mem N hN hc_lo hc_hi with ⟨scale, hscale_pos, hbal⟩
    refine ⟨c.z, c.y, scale, c.main_lb - c.err_ub, hz2, hzy, ?_, ?_, hscale_pos, hbal⟩
    · exact Nat.le_of_lt (lt_of_lt_of_le hc_hi hy3)
    · exact lt_of_lt_of_le hnet_pos hnet_le

def RaySieveBridgePremiseK2 (consts : BuchstabSwitching.External.CertifiedConstants) : Prop :=
  MultiplicativeLargeSievePremise →
  JSLemma51Premise consts.li2 →
  BuchstabSwitchingK2.BilinearRBLargeSievePremiseK2 consts →
  BuchstabSwitching.External.SchoenfeldPrimePremise consts.li2 →
  BuchstabSwitching.External.RobinOmegaBound →
  BuchstabSwitching.External.MertensPrimeSumPremise consts.M0 →
  BuchstabSwitching.External.EulerProductVGRHPremise consts.U_c consts.eNegGamma →
  BuchstabSwitching.External.BuchstabSeriesPremise →
    AsymptoticRayEnclosurePremiseK2

structure ClassicalBasicLemmasK2
    (consts : BuchstabSwitching.External.CertifiedConstants)
    (X_split : ℕ) (slabs : List BuchstabSwitchingK2.SlabCert) : Prop where
  small_even : SmallEvenPremise
  js_ap : JSLemma51Premise consts.li2
  bilinear_rb : BuchstabSwitchingK2.BilinearRBLargeSievePremiseK2 consts
  schoenfeld : BuchstabSwitching.External.SchoenfeldPrimePremise consts.li2
  robin : BuchstabSwitching.External.RobinOmegaBound
  mertens : BuchstabSwitching.External.MertensPrimeSumPremise consts.M0
  euler_v_grh : BuchstabSwitching.External.EulerProductVGRHPremise consts.U_c consts.eNegGamma
  buchstab_series : BuchstabSwitching.External.BuchstabSeriesPremise
  low_gap : LowRangeGapPremiseK2 X_split
  chain_ok :
    BuchstabSwitchingK2.checkSlabChain
      X_split BuchstabSwitchingK2.asymptoticCert.X_LS slabs = true
  high_slabs : SlabListEnclosurePremiseK2 slabs
  ray_bridge : RaySieveBridgePremiseK2 consts

theorem externalPremisesK2_of_classical
    {consts : BuchstabSwitching.External.CertifiedConstants}
    {X_split : ℕ} {slabs : List BuchstabSwitchingK2.SlabCert}
    (hCls : ClassicalBasicLemmasK2 consts X_split slabs) :
    ExternalPremisesK2 where
  small_even := hCls.small_even
  slab_gap_enclosure :=
    lowDecadeGapPremiseK2_of_splitChain hCls.low_gap hCls.chain_ok hCls.high_slabs
  ray_enclosure :=
    hCls.ray_bridge multiplicativeLargeSieve hCls.js_ap hCls.bilinear_rb hCls.schoenfeld
      hCls.robin hCls.mertens hCls.euler_v_grh hCls.buchstab_series

theorem even_eq_prime_add_omegaMult_le_two_of_classical
    {consts : BuchstabSwitching.External.CertifiedConstants}
    {X_split : ℕ} {slabs : List BuchstabSwitchingK2.SlabCert}
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalBasicLemmasK2 consts X_split slabs)
    (N : ℕ) (hEven : Even N) (hN : 4 ≤ N) :
    ∃ p m : ℕ, Nat.Prime p ∧ 1 < m ∧ BuchstabSwitchingK2.omegaMult m ≤ 2 ∧ p + m = N :=
  BuchstabSwitchingK2.even_eq_prime_add_omegaMult_le_two
    hGRH (externalPremisesK2_of_classical hCls) N hEven hN

theorem all_even_one_plus_two_of_classical
    {consts : BuchstabSwitching.External.CertifiedConstants}
    {X_split : ℕ} {slabs : List BuchstabSwitchingK2.SlabCert}
    (hGRH : DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalBasicLemmasK2 consts X_split slabs) :
    BuchstabSwitchingK2.AllEvenPrimePlusAlmostPrime 2 :=
  BuchstabSwitchingK2.all_even_one_plus_two_of_premises
    hGRH (externalPremisesK2_of_classical hCls)

end BuchstabSwitchingK2.External
