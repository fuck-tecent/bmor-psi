import Mathlib
import Conjectures.Goldbach.BinaryShiftShortMixedEnergy
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SevenBlocks
import Conjectures.Goldbach.KcTargetThm113Powers.SevenMoment
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.SmallTwists
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BoxModes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.TwistedPrimes
import Conjectures.Goldbach.KcTargetThm113Powers.PowersSharp.BoxHeight
import Conjectures.Goldbach.KcTargetThm113Powers.TypeIIRanges
import Conjectures.Goldbach.KcTargetThm113Powers.TypeICenter
import Conjectures.Goldbach.KcOmegaTargetLowerJ8.TypeIChain

namespace KcOmegaLowerJ8.Glue

open Finset Filter

noncomputable section

private theorem glue_mertens : KcOmegaLowerJ8.mertensWindowStmt := by
  obtain ⟨C, hC, hM⟩ := ErdosStraus.PrimeEstimates.Mertens.mertensSecond
  refine ⟨C, ErdosStraus.PrimeEstimates.Mertens.mertensSecondConstant, hC, fun x hx => ?_⟩
  have hset : (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime =
      ErdosStraus.PrimeEstimates.Mertens.primesUpTo ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, ErdosStraus.PrimeEstimates.Mertens.mem_primesUpTo]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.one_le, h.2⟩, h.1⟩⟩
  rw [hset]
  exact hM x hx

private theorem glue_sevenBlocks : KcOmegaLowerJ8.SevenBlocksStmt := by
  have hA : GoldbachPowers113.sevenTwist = KcOmegaLowerJ8.sevenTwistVal := by
    norm_num [GoldbachPowers113.sevenTwist, KcThm26.majorTwist, KcOmegaLowerJ8.sevenTwistVal]
  have h := GoldbachPowers113.seven_blocks GoldbachAppendixC.seven_moment
    (δ := 3 / 100) (ηc := 1 / 32) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  unfold KcOmegaLowerJ8.SevenBlocksStmt
  rw [← hA]
  exact h

private theorem glue_smallTwists : KcOmegaLowerJ8.SmallTwistsStmt := by
  have hA : GoldbachPowers113.sevenTwist = KcOmegaLowerJ8.sevenTwistVal := by
    norm_num [GoldbachPowers113.sevenTwist, KcThm26.majorTwist, KcOmegaLowerJ8.sevenTwistVal]
  have hApos : 0 < GoldbachPowers113.sevenTwist := by
    rw [hA, KcOmegaLowerJ8.sevenTwistVal]; norm_num
  have hs := GoldbachPowers113.small_twists (δ := 3 / 100) (A₀ := 869 / 200)
    (A₁ := GoldbachPowers113.sevenTwist) (G₀ := 34) (ζ := 99 / 100)
    (by norm_num) (by norm_num) (by norm_num) hApos (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hs] with N hN
  intro M a b hM hMN hMa hbM t ht
  have hc := hN M a b hM hMN hMa hbM t 0 ht le_rfl zero_le_one
  rw [hA] at hc
  have hfun : GoldbachPowers113.roughMobiusCoeff N M a b
      (Real.exp ((Real.log (N : ℝ)) ^ (99 / 100 : ℝ))) 0 t =
      KcOmegaLowerJ8.alphaMode N a b t := by
    funext m
    change GoldbachPowers113.roughMobiusCoeff N M a b (GoldbachPowers113.sharpCut N) 0 t m = _
    rw [GoldbachPowers113.rough_alpha]
    unfold GoldbachPowers113.clipped KcOmegaLowerJ8.alphaMode KcOmegaLowerJ8.clipped
    have hiff : GoldbachPowers113.supported N a b m ↔ KcOmegaLowerJ8.supported N a b m := Iff.rfl
    by_cases hh : KcOmegaLowerJ8.supported N a b m
    · simp [hh, hiff.mpr hh]; rfl
    · simp [hh, mt hiff.mp hh]
  rw [← hfun]
  exact hc

private theorem glue_primeTwist : KcOmegaLowerJ8.PrimeTwistStmt := by
  obtain ⟨C, hC, h⟩ := GoldbachPowers113.Twist.prime_twist_interval
  refine ⟨C, hC, fun {q} _ χ t a b hχ ha hab hl => ?_⟩
  refine le_trans (le_of_eq ?_) (h χ t a b hχ ha hab hl)
  refine congrArg (‖·‖) ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext p
  exact Finset.mem_filter.trans Finset.mem_filter.symm

private theorem glue_boxHeight : KcOmegaLowerJ8.BoxHeight2Stmt := by
  filter_upwards [GoldbachPowers113.PerronBoundary.box_with_height (d := 2) (by norm_num)]
    with N h
  intro L s r f B hB hs hr hprod hcard hsup hmode
  refine le_trans (le_of_eq ?_) (h s r f B hB hs hr hprod hcard hsup hmode)
  refine congrArg (‖·‖) ?_
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases hmn : N ≤ 4 * (m * n) ∧ 4 * (m * n) ≤ 3 * N <;> simp [hmn]

private theorem glue_spectralCover : KcOmegaLowerJ8.SpectralCoverStmt := by
  filter_upwards [GoldbachPreparation.TypeIIBoxes.spectral_ranges,
    Filter.eventually_ge_atTop (1 : ℕ)] with N hs hN
  intro f E hE hsupp hbox
  refine GoldbachPreparation.TypeIIBoxes.sum_norm_le hN f hsupp hE fun b hb => ?_
  obtain ⟨hd, hr, hrng⟩ := hs b hb
  rw [hd, hr]
  exact hbox _ _ _ _ (le_max_left _ _) (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) hrng

private theorem glue_typeI : KcOmegaLowerJ8.TypeIRowStmt := by
  obtain ⟨C, hC, hcent⟩ := GoldbachPreparation.TypeICombined.central_typeI
    (99 / 100) 1 (by norm_num) (by norm_num) zero_lt_one
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcent, GoldbachPreparation.TypeICombined.vaughan_cutoffs,
    Filter.eventually_ge_atTop (1 : ℕ)] with N hrow hcut hN
  dsimp only
  intro fam hEven hfam
  let L := Real.log (N : ℝ)
  let Z := ⌊Real.exp (L ^ (99 / 100 : ℝ))⌋₊
  have hbound := hrow (GoldbachPreparation.TypeICombined.Ucut N)
    (GoldbachPreparation.TypeICombined.Vcut N) fam
    (GoldbachPreparation.TypeICombined.loCenter N)
    (GoldbachPreparation.TypeICombined.hiCenter N)
    hEven hcut.1 hcut.2.1 hcut.2.2.1 hcut.2.2.2.1 (fun a ha => by
      have h := hfam a ha
      have hc := hcut.2.2.2.2 a h.1
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hc.1, hc.2⟩)
  have hraw_eq : (∑ a ∈ fam,
      GoldbachPreparation.TypeICombined.rawI N a Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N)
        (GoldbachPreparation.TypeICombined.loCenter N a)
        (GoldbachPreparation.TypeICombined.hiCenter N a)) =
      ∑ v ∈ Finset.Icc 1 N,
        GoldbachPreparation.TypeICenter.primeCenterF N fam v *
          (GoldbachPreparation.TypeICenter.roughInd Z v *
            GoldbachPreparation.TypeICenter.rowValue N Z
              (GoldbachPreparation.TypeICombined.Ucut N)
              (GoldbachPreparation.TypeICombined.Vcut N) v) := by
    rw [GoldbachPreparation.TypeICenter.transpose_center N hN fam (fun a ha => (hfam a ha).1)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hfa := hfam a ha
    rw [GoldbachPreparation.TypeICenter.raw_sample (hcut.2.2.2.2 a hfa.1).1]
    refine Finset.sum_congr rfl fun q hq => ?_
    have inc := (GoldbachPreparation.TypeICombined.central_sample hfa.1 hN).mp hq
    have hqZ : Z < q := hfa.2.2.2.2 q inc.2.1
    have hax : a * q ≤ N := by omega
    rw [GoldbachPreparation.TypeICenter.exact_sieve hfa.2.2.1 inc.1 hqZ hax]
    ring
  rw [hraw_eq] at hbound
  have hdom : ∀ W, KcOmegaLowerJ8.domain N Z W = GoldbachPreparation.TypeIMain.domain N Z W := by
    classical
    intro W
    unfold KcOmegaLowerJ8.domain GoldbachPreparation.TypeIMain.domain
    ext d
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
           fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  have hpair : KcOmegaLowerJ8.pairSet N Z (KcOmegaLowerJ8.Ucut N) (KcOmegaLowerJ8.Vcut N) =
      GoldbachPreparation.TypeIWeights.pairSet N Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N) := by
    unfold KcOmegaLowerJ8.pairSet GoldbachPreparation.TypeIWeights.pairSet
    ext t
    simp only [Finset.mem_filter, Finset.mem_product, hdom]
    rfl
  have hhit : ∀ v h, KcOmegaLowerJ8.hit v h = GoldbachPreparation.TypeIBrun.hit v h := by
    intro v h
    unfold KcOmegaLowerJ8.hit GoldbachPreparation.TypeIBrun.hit
    by_cases hd : h ∣ v <;> simp [hd]
  have hrowVal : ∀ v, KcOmegaLowerJ8.rowValue N Z (KcOmegaLowerJ8.Ucut N) (KcOmegaLowerJ8.Vcut N) v =
      GoldbachPreparation.TypeICenter.rowValue N Z
        (GoldbachPreparation.TypeICombined.Ucut N) (GoldbachPreparation.TypeICombined.Vcut N) v := by
    intro v
    unfold KcOmegaLowerJ8.rowValue GoldbachPreparation.TypeICenter.rowValue
    rw [hdom, hpair]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact Finset.sum_congr rfl fun d _ => by rw [hhit]
    · exact Finset.sum_congr rfl fun t _ => by
        unfold GoldbachPreparation.TypeIWeights.product
        rw [hhit]
  have hrough : ∀ v, KcOmegaLowerJ8.roughInd Z v = GoldbachPreparation.TypeICenter.roughInd Z v := by
    intro v
    unfold KcOmegaLowerJ8.roughInd GoldbachPreparation.TypeICenter.roughInd
    have hiff : KcOmegaLowerJ8.Rough Z v ↔ GoldbachPreparation.TypeIBrun.Rough Z v := Iff.rfl
    by_cases hr : KcOmegaLowerJ8.Rough Z v
    · simp [hr, hiff.mp hr]
    · simp [hr, mt hiff.mpr hr]
  have hpcf : ∀ v, KcOmegaLowerJ8.primeCenterF N fam v =
      GoldbachPreparation.TypeICenter.primeCenterF N fam v := by
    intro v
    unfold KcOmegaLowerJ8.primeCenterF GoldbachPreparation.TypeICenter.primeCenterF
    by_cases hwin : N ≤ 4 * v ∧ 4 * v ≤ 3 * N
    · refine Eq.trans (ite_eq_left hwin)
        (Eq.trans ?_ (ite_eq_left hwin).symm)
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hc : a ∣ N - v ∧ ((N - v) / a).Prime <;> simp [hc]
    · simp [hwin]
  have hsamp : ∀ a, KcOmegaLowerJ8.sample (N / a) (KcOmegaLowerJ8.loCenter N a) (KcOmegaLowerJ8.hiCenter N a) =
      GoldbachPreparation.TypeICombined.sample (N / a)
        (GoldbachPreparation.TypeICombined.loCenter N a)
        (GoldbachPreparation.TypeICombined.hiCenter N a) := by
    intro a
    unfold KcOmegaLowerJ8.sample GoldbachPreparation.TypeICombined.sample
      KcOmegaLowerJ8.loCenter GoldbachPreparation.TypeICombined.loCenter
      KcOmegaLowerJ8.hiCenter GoldbachPreparation.TypeICombined.hiCenter
    ext q
    simp only [Finset.mem_filter]
  have hlhs : (∑ v ∈ Finset.Icc 1 N,
        KcOmegaLowerJ8.primeCenterF N fam v *
          (KcOmegaLowerJ8.roughInd Z v *
            KcOmegaLowerJ8.rowValue N Z (KcOmegaLowerJ8.Ucut N) (KcOmegaLowerJ8.Vcut N) v)) =
      ∑ v ∈ Finset.Icc 1 N,
        GoldbachPreparation.TypeICenter.primeCenterF N fam v *
          (GoldbachPreparation.TypeICenter.roughInd Z v *
            GoldbachPreparation.TypeICenter.rowValue N Z
              (GoldbachPreparation.TypeICombined.Ucut N)
              (GoldbachPreparation.TypeICombined.Vcut N) v) :=
    Finset.sum_congr rfl fun v _ => by rw [hpcf, hrough, hrowVal]
  have hC2_eq : KcOmegaLowerJ8.C2 = KcOmegaTargetModmV2.PrincipalMuPhi.C2 := by
    unfold KcOmegaLowerJ8.C2 KcOmegaTargetModmV2.PrincipalMuPhi.C2
    refine tprod_congr fun p => ?_
    by_cases hp : Nat.Prime p ∧ 2 < p <;> simp [hp]
  have hS0_eq : ∀ K, KcOmegaLowerJ8.S0 K = KcOmegaTargetModmV2.PrincipalMuPhi.S0 K := by
    intro K
    unfold KcOmegaLowerJ8.S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0
    refine congrArg₂ (fun x y => 2 * x * y) hC2_eq ?_
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext p
    exact Finset.mem_filter.trans Finset.mem_filter.symm
  have hrhs : (∑ a ∈ fam, KcOmegaLowerJ8.S0 (N * a) *
        ∑ q ∈ KcOmegaLowerJ8.sample (N / a) (KcOmegaLowerJ8.loCenter N a) (KcOmegaLowerJ8.hiCenter N a),
          Real.log (q : ℝ)) =
      ∑ a ∈ fam, KcOmegaTargetModmV2.PrincipalMuPhi.S0 (N * a) *
        ∑ q ∈ GoldbachPreparation.TypeICombined.sample (N / a)
          (GoldbachPreparation.TypeICombined.loCenter N a)
          (GoldbachPreparation.TypeICombined.hiCenter N a), Real.log (q : ℝ) :=
    Finset.sum_congr rfl fun a _ => by rw [hS0_eq, hsamp]
  rw [hlhs, hrhs]
  exact hbound

end
end KcOmegaLowerJ8.Glue

theorem Conjectures.Goldbach.KcOmegaTargetLowerJ8 : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let S : ℕ → ℝ := fun N => 2 * C₂ * ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let H : ℕ → ℕ → ℝ := fun j N => S N * (N:ℝ) * (Real.log (Real.log (N:ℝ)))^(j-1) / (((Nat.factorial (j-1)):ℝ) * (Real.log (N:ℝ))^2)
    let piJ : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j)).card
    let piJb : ℕ → ℕ → ℕ := fun j N => ((Finset.range N).filter (fun p => Nat.Prime p ∧ Squarefree (N - p) ∧ (N - p).primeFactors.card = j)).card
    (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (s : ℂ), 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re ≤ β₀) →
    ∀ j : ℕ, 8 ≤ j → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N → c * H j N ≤ (piJb j N : ℝ)) :=
  KcOmegaLowerJ8.frozen_target_of_inputs
    KcOmegaLowerJ8.Glue.glue_mertens
    KcOmegaLowerJ8.Glue.glue_sevenBlocks
    KcOmegaLowerJ8.Glue.glue_smallTwists
    KcOmegaLowerJ8.Glue.glue_primeTwist
    KcOmegaLowerJ8.Glue.glue_boxHeight
    KcOmegaLowerJ8.Glue.glue_spectralCover
    KcOmegaLowerJ8.Glue.glue_typeI
