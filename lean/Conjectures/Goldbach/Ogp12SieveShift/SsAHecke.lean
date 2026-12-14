import Conjectures.Goldbach.Ogp12SieveShift.SsABridge
import Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing

/- Uses the Hecke models and continuation results of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0.
The Euler comparison is adapted from
Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation. -/

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open scoped Topology

theorem ss_hecke : SsHecke := by
  classical
  intro K _ _ _ M hM χ hχ
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨a, ψ, S, ha, haNorm, haZero, haEuler⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler K M hM χ hχ
  have hProd (s : ℂ) (hs : 1 < s.re) : HasProd
      (fun v : FinPlace K => (1 - a v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (ψ.L S s) := by
    convert ψ.L_hasProd S hs using 1
    funext v
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv, haZero v hv, zero_mul, sub_zero, inv_one]
    · rw [ite_eq_right hv, CFT.Hecke.eulerDen, haEuler v hv]
  have hSum (s : ℂ) (hs : 1 < s.re) :
      HasSum (fun I : Ideal (𝓞 K) => a I * (I.absNorm : ℂ) ^ (-s)) (ψ.L S s) := by
    have he := (Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
      K a haNorm s hs).2.1.unique (hProd s hs)
    rw [← he]
    apply Summable.hasSum
    refine (OAI.NumberTheory.Transcendence.Artin.Dedekind.weight_sum K hs).summable.norm.of_norm_bounded ?_
    intro I
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (haNorm I)
  refine ⟨a, ψ.L S, ha, ψ.L_meromorphicNFOn S, hSum, ?_⟩
  intro s hs han
  apply Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
    Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing K ψ S s hs
  by_cases he : s = 1
  · subst s
    right
    intro hp
    have hOrder := han.meromorphicOrderAt_nonneg
    rw [ψ.L_order_one, ite_eq_left hp] at hOrder
    exact (by norm_num : ¬ 0 ≤ (-1 : ℤ)) (WithTop.coe_nonneg.mp hOrder)
  · exact Or.inl he

theorem ss_zeroFree : SsZeroFree := ss_zeroFree_of_hecke ss_hecke

end Conjectures.Goldbach.Ogp12SieveShift_aux
