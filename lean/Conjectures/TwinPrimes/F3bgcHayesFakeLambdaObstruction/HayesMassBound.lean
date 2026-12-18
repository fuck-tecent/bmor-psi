import Conjectures.TwinPrimes.F3bgcHayesFakeLambdaObstruction.HayesClassBound
import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart2

open Polynomial
open FqMonicThree.Jet FqMonicThree.TracePolynomial
open scoped BigOperators Classical

namespace FHayes
noncomputable section

variable (K : Type*) [Field K] [Fintype K] [DecidableEq K]

set_option maxHeartbeats 1200000 in
theorem good_mass_error (g : K[X]) (hg : g.Monic) (n : ℕ) (hn : 0 < n) :
    ‖(∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ)) -
      (Fintype.card K : ℂ) ^ n‖ ≤ g.natDegree := by
  rw [sum_good_degree K g n (fun p => (polyMangoldt K p : ℂ))]
  have htotal :
      (∑ f ∈ (monicDegreePolys K n).filter (fun f => IsCoprime f g),
        (polyMangoldt K f : ℂ)) +
      (∑ f ∈ (monicDegreePolys K n).filter (fun f => ¬ IsCoprime f g),
        (polyMangoldt K f : ℂ)) = (Fintype.card K : ℂ) ^ n := by
    rw [Finset.sum_filter_add_sum_filter_not]
    simpa only [Nat.card_eq_fintype_card, Nat.cast_sum, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : ℂ)) (monic_mangoldt_mass K n hn)
  have hbad := nonunit_lambda_norm K g hg.ne_zero n hn (fun _ => (1 : ℂ)) (by simp)
  simp only [mul_one] at hbad
  rw [← htotal, sub_add_cancel_left, norm_neg]
  exact hbad

set_option maxHeartbeats 1200000 in
theorem ray_class_mass_bound (g : K[X]) (hg : g.Monic)
    [Fintype (AdjoinRoot g)ˣ] (ℓ n : ℕ) (hn : 0 < n)
    (x : (AdjoinRoot g)ˣ × unitsAt K ℓ) (E : ℝ) (hE : 0 ≤ E)
    (ha : ∀ χ : ((AdjoinRoot g)ˣ × unitsAt K ℓ) →* ℂˣ, χ ≠ 1 →
      ‖mixedLambdaAt K g ℓ n χ‖ ≤ E) :
    ‖(∑ p ∈ goodDegree K g n,
        if mixedRayAt K ℓ g p = x then (polyMangoldt K p.1 : ℂ) else 0) -
      (Fintype.card K : ℂ) ^ n /
        (Fintype.card ((AdjoinRoot g)ˣ × unitsAt K ℓ) : ℂ)‖ ≤ E + g.natDegree := by
  classical
  let H := (AdjoinRoot g)ˣ × unitsAt K ℓ
  let A : ℂ := ∑ p ∈ goodDegree K g n,
    if mixedRayAt K ℓ g p = x then (polyMangoldt K p.1 : ℂ) else 0
  let S : ℂ := ∑ p ∈ goodDegree K g n, (polyMangoldt K p.1 : ℂ)
  let P : ℂ := (Fintype.card K : ℂ) ^ n
  let N : ℂ := Fintype.card H
  have hclass : ‖A - S / N‖ ≤ E := by
    have hraw := weighted_class_bound (goodDegree K g n) (mixedRayAt K ℓ g)
      (fun p => (polyMangoldt K p.1 : ℂ)) x E hE ha
    have hsum : A = ∑ p ∈ goodDegree K g n,
        @ite ℂ (mixedRayAt K ℓ g p = x) (Classical.propDecidable _)
          (polyMangoldt K p.1 : ℂ) 0 := by
      dsimp only [A]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> rfl
    rw [← hsum] at hraw
    exact hraw
  have hmass : ‖S - P‖ ≤ g.natDegree := good_mass_error K g hg n hn
  have hcard : (1 : ℝ) ≤ Fintype.card H := by
    exact_mod_cast Fintype.card_pos (α := H)
  have hcorr : ‖(S - P) / N‖ ≤ g.natDegree := by
    rw [norm_div]
    change ‖S - P‖ / ‖(Fintype.card H : ℂ)‖ ≤ _
    rw [Complex.norm_natCast]
    exact (div_le_self (norm_nonneg _) hcard).trans hmass
  change ‖A - P / N‖ ≤ _
  calc
    _ = ‖(A - S / N) + (S - P) / N‖ := by congr 1; ring
    _ ≤ ‖A - S / N‖ + ‖(S - P) / N‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hclass hcorr

end
end FHayes
