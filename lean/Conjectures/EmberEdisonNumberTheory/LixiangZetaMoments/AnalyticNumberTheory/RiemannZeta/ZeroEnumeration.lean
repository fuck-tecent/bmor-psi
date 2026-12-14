import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.CenteredPartialFractions

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.RiemannZeta.ZeroEnumeration (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section

open Filter Set
open scoped Topology
open LixiangAnalyticNumberTheory.AnalyticTools.EntireFunctions

namespace LixiangAnalyticNumberTheory.RiemannZeta

theorem ZetaZeroEnumeration.hasSum_distinct (Z : ZetaZeroEnumeration) {f : ℂ → ℂ} {s : ℂ}
    (h : HasSum (fun n => f (Z.zero n)) s) :
    HasSum (fun ρ : CriticalStripZeros => (analyticOrderNatAt riemannZeta (ρ:ℂ) : ℂ)*f ρ) s := by
  classical
  let g (n : ℕ) : CriticalStripZeros := ⟨Z.zero n, Z.mem_strip n⟩
  apply (h.tsum_fiberwise g).congr_fun
  intro ρ
  have hset : g ⁻¹' {ρ} = {n | Z.zero n = (ρ : ℂ)} :=
    Set.ext fun n => Subtype.ext_iff
  have hfin : (g ⁻¹' {ρ}).Finite := by
    rw [hset]
    exact (Z.finite_norm_le ‖(ρ:ℂ)‖).subset fun n hn => by
      change ‖Z.zero n‖ ≤ ‖(ρ:ℂ)‖
      rw [show Z.zero n = (ρ:ℂ) from hn]
  let := hfin.fintype
  have he (n : g ⁻¹' {ρ}) : Z.zero n = (ρ:ℂ) := congrArg Subtype.val (show g n = ρ from n.property)
  simp_rw [he]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Set.fintypeCard_eq_ncard, hset, Z.count_fiber ρ ρ.property]

theorem neg_logDeriv_riemannZeta_eq_distinct_centered {s : ℂ} (hs : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -deriv riemannZeta s / riemannZeta s = -Complex.log (2*(Real.pi:ℂ)) + centeredPole 1 s -
      (∑' ρ : CriticalStripZeros, (analyticOrderNatAt riemannZeta (ρ:ℂ) : ℂ)*centeredPole ρ s) -
      ∑' n, centeredPole (trivialZetaZero n) s := by
  obtain ⟨Z,H⟩ := exists_centered_logDeriv_riemannZeta
  rw [H hs hζ, (Z.hasSum_distinct (f := fun ρ => centeredPole ρ s) (Z.summable_centered s).hasSum).tsum_eq]

end LixiangAnalyticNumberTheory.RiemannZeta
