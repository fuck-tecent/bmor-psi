import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdealContinuation
import Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler

/- Uses the Eisenstein Hecke and ERH theories of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open scoped Topology

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation :
    let K := CyclotomicField 3 ℚ
      let O := NumberField.RingOfIntegers K
      ∀ (M : Ideal O), M ≠ ⊥ → ∀ (χ : MulChar (O ⧸ M) ℂ),
      (∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) →
      ∃ (a : Ideal O →*₀ ℂ) (ψ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke K) (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace K)),
        (∀ z : O, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
        (χ ≠ 1 → ψ ≠ 1) ∧
        ∀ s : ℂ, 1 < s.re → HasSum
          (fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)) (ψ.L S s) := by
  classical
  intro K O M hM χ hχ
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨a, ψ, S, ha, haNorm, haZero, haEuler⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiResidueIdelicHeckeEuler K M hM χ hχ
  have hProd (s : ℂ) (hs : 1 < s.re) : HasProd
      (fun v : FinPlace K => (1 - a v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹)
      (ψ.L S s) := by
    convert ψ.L_hasProd S hs using 1
    funext v
    by_cases hv : v ∈ S
    · rw [if_pos hv, haZero v hv, zero_mul, sub_zero, inv_one]
    · rw [if_neg hv, CFT.Hecke.eulerDen, haEuler v hv]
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
  have hNonprincipal (h : χ ≠ 1) : ψ ≠ 1 := by
    obtain ⟨b, G, hb, _, hEntire, hSeries⟩ :=
      Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdealContinuation M hM χ hχ
    have hab : a = b := by
      apply DFunLike.ext
      intro I
      by_cases hI : I = ⊥
      · rw [hI, ← Ideal.zero_eq_bot, map_zero, map_zero]
      · let z := Submodule.IsPrincipal.generator I
        have hz : z ≠ 0 := fun h' => hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr h')
        have hspan : Ideal.span {z} = I := Ideal.span_singleton_generator I
        rw [← hspan, ha z hz, hb z hz]
    have hAnalytic (s : ℂ) : AnalyticAt ℂ G s :=
      (hEntire h).differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    have hG : MeromorphicNFOn G Set.univ := fun s _ => (hAnalytic s).meromorphicNFAt
    have hAgree : G = ψ.L S := by
      apply Thesis.meroNF_ext (x := 2) hG (ψ.L_meromorphicNFOn S)
      apply eventually_nhdsWithin_of_eventually_nhds
      have hr : ∀ᶠ s : ℂ in 𝓝 2, 1 < s.re :=
        Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
      filter_upwards [hr] with s hs
      rw [(hSeries s hs).1, ← hab]
      exact (hSum s hs).tsum_eq
    intro hp
    have hOrder := (hAnalytic 1).meromorphicOrderAt_nonneg
    rw [hAgree, ψ.L_order_one, if_pos hp] at hOrder
    exact (by norm_num : ¬ 0 ≤ (-1 : ℤ)) (WithTop.coe_nonneg.mp hOrder)
  exact ⟨a, ψ, S, ha, hNonprincipal, hSum⟩
