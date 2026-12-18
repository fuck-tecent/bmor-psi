import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesShared
import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesRayBridge

open Polynomial FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

namespace FHayes

private theorem coprime_of_ap (m a F : Poly) (ha : IsCoprime a m)
    (hF : m ∣ F - a) : IsCoprime F m := by
  obtain ⟨b, hb⟩ := hF
  have hEq : F = a + m * b := by
    linear_combination hb
  rw [hEq]
  exact ha.add_mul_left_left b

theorem coprime_ap_sum_complex (n : ℕ) (m a : Poly) (hn : 0 < n)
    (ha : IsCoprime a m) :
    ((∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F : ℝ) : ℂ) =
      3 * ∑ p ∈ goodDegree K m n,
        if mixedRayAt K 1 m p = (residueUnit K a m ha, 1) then
          (polyMangoldt K p.val : ℂ) else 0 := by
  classical
  let W : Poly → ℂ := fun F =>
    if m ∣ F - a ∧ F.coeff (n - 1) = 0 then (polyMangoldt K F : ℂ) else 0
  have hAP :
      ((∑ F ∈ (monicSet3 n).filter (fun F => m ∣ F - a), lamFake n F : ℝ) : ℂ) =
        3 * ∑ F ∈ monicSet3 n, W F := by
    rw [Complex.ofReal_sum, Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    have hm : F.Monic := (HayesSets.mem_monicSet3_iff n F).mp hF |>.1
    by_cases hdiv : m ∣ F - a
    · by_cases hc : F.coeff (n - 1) = 0
      · simp [W, hdiv, lamFake, hc, vonM3_eq F hm]
      · simp [W, hdiv, lamFake, hc]
    · simp [W, hdiv]
  have hgood : (∑ p ∈ goodDegree K m n, W p.val) = ∑ F ∈ monicSet3 n, W F := by
    rw [sum_good_degree K m n W, ← monicSet3_eq n]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro F hF hnot
    have hnc : ¬IsCoprime F m := by
      intro hc
      exact hnot (Finset.mem_filter.mpr ⟨hF, hc⟩)
    have hdiv : ¬m ∣ F - a := fun h => hnc (coprime_of_ap m a F ha h)
    simp only [W, hdiv, false_and, ite_false]
  have hclass :
      (∑ p ∈ goodDegree K m n, W p.val) =
        ∑ p ∈ goodDegree K m n,
          if mixedRayAt K 1 m p = (residueUnit K a m ha, 1) then
            (polyMangoldt K p.val : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro p hp
    have hd := (mem_goodDegree_iff K m n p).mp hp
    simp only [W, mixedRayAt_one_eq_iff K m a ha p n hn hd]
  calc
    _ = 3 * ∑ F ∈ monicSet3 n, W F := hAP
    _ = 3 * ∑ p ∈ goodDegree K m n, W p.val := congrArg (3 * ·) hgood.symm
    _ = _ := congrArg (3 * ·) hclass


end FHayes
