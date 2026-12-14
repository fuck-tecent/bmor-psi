import Conjectures.Goldbach.Ogp12SmallPrimes.Ideles
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ray

open Filter NumberField OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open CMGold MaynardFiniteRay MaynardOrbitSeries MaynardIdealAnalytic MaynardClassOrbit IsDedekindDomain
open Conjectures.EmberEdisonNumberTheory
open scoped RestrictedProduct Classical nonZeroDivisors Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] {d : Ideal (𝓞 K)}
  {χ : MulChar (𝓞 K ⧸ d) ℂ} {ξ : Ideal (𝓞 K) →*₀ ℂ}

lemma series (hξ : ∀ I, ‖ξ I‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    qLFunction ξ s = ∑' I : Ideal (𝓞 K), ξ I * (I.absNorm : ℂ) ^ (-s) := by
  have hf : Summable fun I : Ideal (𝓞 K) => ξ I * (I.absNorm : ℂ) ^ (-s) := by
    refine (Artin.Dedekind.weight_sum K hs).summable.norm.of_norm_bounded ?_
    intro I
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hξ I)
  rw [qLFunction_eq_LSeries hξ hs, class_decomposition ξ hξ s hs,
    ← (hf.hasSum.tsum_fiberwise idealClass).tsum_eq,tsum_fintype]
  rfl

lemma ray_continuation (hd : d ≠ 0) (hξ : Realizes χ ξ) :
    ∃ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)),
      ∀ s : ℂ, 1 < s.re → qLFunction ξ s = ψ.L S s := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨ψ,S,hz,he⟩ := ray_euler hd hξ
  refine ⟨ψ,S,fun s hs => ?_⟩
  have hprod : HasProd
      (fun v : FinPlace K => (1 - ξ v.asIdeal * (v.asIdeal.absNorm : ℂ)^(-s))⁻¹)
      (ψ.L S s) := by
    convert! ψ.L_hasProd S hs using 1
    funext v
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv,hz v hv,zero_mul,sub_zero,inv_one]
    · rw [ite_eq_right hv,CFT.Hecke.eulerDen,he v hv]
  rw [series (hξ.norm_le hd) hs]
  exact (OaiHeckeIdealSeriesEulerProduct K ξ (hξ.norm_le hd) s hs).2.1.unique hprod

theorem nonzero (hd : d ≠ 0) (hξ : Realizes χ ξ) {δ P : ℝ}
    (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hp : 1 ≤ P) (hb : DirBound ξ δ P)
    (s : ℂ) (hs : 1 - δ < s.re) : qLFunction ξ s ≠ 0 := by
  let : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨ψ,S,ha⟩ := ray_continuation hd hξ
  let domain := {z : ℂ | 1 - δ < z.re}
  have hc : IsPreconnected domain := (convex_halfSpace_re_gt (1-δ)).isPreconnected
  have hq {z : ℂ} (hz : z ∈ domain) := qLFunction_analyticAt hδ hu hp hb (s := z) hz
  have hg : MeromorphicOn (qLFunction ξ) domain := fun _ hz => (hq hz).meromorphicAt
  have hL : MeromorphicOn (ψ.L S) domain := fun z _ => ψ.L_meromorphicAt S z
  have h2 : (2 : ℂ) ∈ domain := by simp [domain]; linarith
  have heq : qLFunction ξ =ᶠ[𝓝[≠] (2:ℂ)] ψ.L S := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have hr : ∀ᶠ z : ℂ in 𝓝 (2:ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hr] with z hz
    exact ha z hz
  have hall {z : ℂ} (hz : z ∈ domain) := Thesis.mero_eq_on hc hg hL h2 heq hz
  have hψ : ψ ≠ 1 := by
    intro hψ
    have h1 : (1:ℂ) ∈ domain := by simp [domain,hδ]
    have ho := (hq h1).meromorphicOrderAt_nonneg
    rw [meromorphicOrderAt_congr (hall h1),ψ.L_order_one,ite_eq_left hψ] at ho
    exact (by norm_num : ¬ 0 ≤ (-1 : ℤ)) (WithTop.coe_nonneg.mp ho)
  rw [Thesis.mero_eval (hq (z := s) hs).meromorphicNFAt (ψ.L_meromorphicNFAt S s) (hall hs)]
  exact OaiHeckeRightHalfFromOpenStrip OaiErhHeckeOpenStripNonvanishing K ψ S s
    (by linarith) (.inr hψ)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ray
