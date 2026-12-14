import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.GoodPage
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPrimeNumberTheorem
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.PageScaleFit

open Filter
open Finset Real AnalyticNumberTheory.PrimeDistribution
namespace SignedArcs

theorem cofinal_common_page_partial_bounds :
    ∃ c A b : ℝ, 0<c ∧ c≤1/4 ∧ 0<A ∧ 0<b ∧ ∀ K₀ : ℝ,
    ∃ K : ℝ, 2≤K ∧ K₀≤K ∧
      ∀ {N : ℕ}, Real.exp 16≤sqrt N → K+2≤exp (sqrt (log (sqrt N))) →
        let U := max (7*sqrt N) (A*N*exp (-b*sqrt (log (sqrt N))))
        (∀ k∈Icc 1 N, ∀ {q : ℕ} [NeZero q], (q:ℝ)≤K →
          ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤U) ∧
        ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤U := by
  obtain ⟨c,Z,hc,hc4,hZ,HP⟩ := page_arbitrarily_large_full_partial
  obtain ⟨A₀,hA₀,b₀,hb₀,hpnt⟩ := abs_psi_sub_id_le_exp
  let A := max A₀ (2*pageCharacterConstant c Z)
  let b := min b₀ (c/256)
  have hA : 0<A := hA₀.trans_le (le_max_left ..)
  have hb : 0<b := lt_min hb₀ (by positivity)
  refine ⟨c,A,b,hc,hc4,hA,hb,fun K₀ => ?_⟩
  obtain ⟨K,hK,hK₀,H⟩ := HP K₀
  refine ⟨K,hK,hK₀,fun {N} hY hKY => ?_⟩
  let Y := sqrt (N:ℝ)
  let u := sqrt (log Y)
  let U := max (7*Y) (A*N*exp (-b*u))
  have hu : 0≤u := sqrt_nonneg _
  have hY2 : 2≤Y := by dsimp [Y]; linarith [Real.add_one_le_exp (16:ℝ)]
  have hY0 : 0<Y := by linarith
  have hec (y : ℝ) (hy : b≤y) : exp (-y*u)≤exp (-b*u) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hy) hu)
  constructor
  · intro k hk q _ hq χ hχ
    apply (H hq hχ hY hKY hk).trans
    apply max_le (le_max_left ..) (le_trans _ (le_max_right ..))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg N))
      (hec _ (min_le_right ..)) (exp_pos _).le (by positivity)
  · intro k hk
    have hkN : (k:ℝ)≤N := by exact_mod_cast (mem_Icc.mp hk).2
    by_cases hsmall : (k:ℝ)≤Y
    · apply le_trans _ (le_max_left ..)
      have hc' := psi_le_const_mul_self (Nat.cast_nonneg k)
      have hl := log_le_sub_one_of_pos (by norm_num : 0<(4:ℝ))
      exact abs_le.mpr ⟨by linarith [Chebyshev.psi_nonneg (x:=(k:ℝ))],
        by nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) k)]⟩
    · have hYk := le_of_not_ge hsmall
      apply le_trans _ (le_max_right ..)
      apply (hpnt k (hY2.trans hYk)).trans
      have hstep := sqrt_le_sqrt (log_le_log hY0 hYk)
      have ht := mul_le_mul_of_nonpos_left hstep (neg_nonpos.mpr hb₀.le)
      exact mul_le_mul (mul_le_mul (le_max_left ..) hkN (Nat.cast_nonneg _) hA.le)
        ((exp_le_exp.mpr ht).trans (hec b₀ (min_le_left ..))) (exp_pos _).le (by positivity)

end SignedArcs

namespace SignedArcs
theorem cofinal_integer_page_choice :
    ∃ c A b : ℝ, 0<c ∧ c≤1/4 ∧ 0<A ∧ 0<b ∧
    ∃ᶠ N : ℕ in atTop, ∃ K : ℝ,
      2≤K ∧ 2≤N ∧
      Real.exp ((Real.log N)^(1/5:ℝ)/2)≤K ∧ K≤Real.exp ((Real.log N)^(1/5:ℝ)) ∧
      let U := max (7*sqrt N) (A*N*exp (-b*sqrt (log (sqrt N))))
      (∀ k∈Icc 1 N, ∀ {q : ℕ} [NeZero q], (q:ℝ)≤K →
        ∀ χ : DirichletCharacter ℂ q, χ≠1 → ‖psiChar k χ‖≤U) ∧
      ∀ k∈Icc 1 N, |Chebyshev.psi k-k|≤U := by
  obtain ⟨c,A,b,hc,hc4,hA,hb,hh⟩ := cofinal_common_page_partial_bounds
  refine ⟨c,A,b,hc,hc4,hA,hb,?_⟩
  apply Filter.frequently_atTop.2
  intro N₀
  have hscale := cutoff_scale_tendsto
  have hKN := hscale.eventually_ge_atTop N₀
  have hlim : Tendsto (fun K : ℝ => (scaleAboveCutoff K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hscale
  have hgood := hlim.eventually eventually_page_constraints
  have hhK := (Filter.eventually_ge_atTop (Real.exp 1)).and (hKN.and hgood)
  obtain ⟨K₀,hK₀⟩ := Filter.eventually_atTop.1 hhK
  obtain ⟨K,hK,hKge, h⟩ := hh K₀
  have ho := hK₀ K hKge
  obtain ⟨hL,hU⟩ := cutoff_scale_fits ho.1
  have hN : 2≤scaleAboveCutoff K := by exact_mod_cast ho.2.2.1
  exact ⟨scaleAboveCutoff K,ho.2.1,K,hK,hN,hL,hU,h ho.2.2.2.1 (ho.2.2.2.2 K hU)⟩

end SignedArcs
