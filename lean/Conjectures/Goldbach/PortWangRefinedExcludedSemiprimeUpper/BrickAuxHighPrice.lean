import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighRatio

/- BrickAuxHighPrice -/
section

/-! Combining the Brun weight and the truncated upper Rosser weight.
The convolution and density comparison follow WangSieve.repairWeight_mass_eq
and WangSieve.repairWeight_density from the Goldbach-Proofs contributors,
PortWangSieveS1BaseCountLowerPremise/MainTerm.lean (Apache-2.0). -/

open Finset Filter Dyadic2k.RI WangSieve
noncomputable section

namespace EXBrick.High

private lemma factor_price {k L : ℕ} {η : ℝ} {aU : ArithmeticFunction ℝ}
    (hD : smallLevel L * level L ≤ 2^k) (hs : Seed η L aU) (test : Multiset ℝ → Prop) :
    BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) =
      oddTotientMass (smallLevel L) aU *
        oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) := by
  let w := Sort.outer test k (level L) (ps η L)
  have hp (p : ℕ) (h : p ∈ ps η L) : p.Prime ∧ Odd p := band_info h
  have hprime : HasPrimeSupport (ps η L) w := fun _ hn =>
    (Cut.weight_support (Sort.allow k test) (ps η L) (level L) hp hn).2.2.2
  have hw (n : ℕ) (h : ¬ (Odd n ∧ n ≤ level L)) : w n = 0 := by
    by_contra hn
    obtain ⟨_, ho, hlt, _⟩ := Cut.weight_support (Sort.allow k test) (ps η L) (level L) hp hn
    exact h ⟨ho,hlt.le⟩
  exact oddTotientMass_convolution hD hs.support hw (fun _ _ =>
    coprime_of_disjoint_prime_support (band_disjoint η z L) hs.prime hprime)

private lemma outer_price :
    ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ} {k : ℕ} {test : Multiset ℝ → Prop}, FeeOK k L η test →
      oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) ≤
        rosserDensityProduct (ps η L) * (upperThree + 1/10^7 + 0.052 / densityLimit z) := by
  filter_upwards [band_upper_mass (by norm_num [z] : 0 < z)
    (by norm_num [θ,z] : z*3 < θ) (by norm_num : (0:ℝ) < 1/10^7)] with L h η k test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have he : oddTotientMass (level L) (Sort.outer test k (level L) (ps η L)) -
      oddTotientMass (level L) (rosserArithmeticWeight (ps η L) (level L) true) =
        ∑ F ∈ stops k L η test, Cut.lost (ps η L) (level L) F :=
    Cut.mass_eq (Sort.allow k test) (ps η L) (level L) (fun _ hp => band_info hp)
  rw [mul_add, ← mul_div_assoc, ← sub_le_iff_le_add']
  refine (sub_le_sub_left (h η) _).trans ?_
  exact he.le.trans ((le_div_iff₀ hd).mpr hf)

theorem price : ∀ᶠ L : ℕ in atTop, ∀ {η : ℝ}, 0 < η → η < 1/10^10 →
    ∀ {k : ℕ}, smallLevel L * level L ≤ 2^k →
    ∀ {aU aL : ArithmeticFunction ℝ}, SeedPair η (1/10^7) L aL aU →
    ∀ {test : Multiset ℝ → Prop}, FeeOK k L η test →
      BB.Count.Price k (aU * Sort.outer test k (level L) (ps η L)) ≤ 6.777 * brPrice L := by
  filter_upwards [outer_price, cost_ratio, eventually_gt_atTop 1] with
    L hu hr hL η _ hη k hD aU aL hs test hf
  have hd : 0 < densityLimit z := by unfold densityLimit z; positivity
  have hc : 0 ≤ upperThree + 1/10^7 + 0.052 / densityLimit z := by
    have := upperThree_pos
    positivity
  have hx : 0 ≤ rosserDensityProduct (ps η L) := density_band_nonneg η z L
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hsing : 0 < sing L := by linarith [sing_half L]
  have he : densityRatio z L * brPrice L = rosserDensityProduct (primeSet z L) := by
    unfold densityRatio brPrice
    field_simp
  have hsplit : rosserDensityProduct (primeSet η L) * rosserDensityProduct (ps η L) =
      rosserDensityProduct (primeSet z L) :=
    density_split hL.le (hη.le.trans (by norm_num [z]))
  rw [factor_price hD hs.upper]
  refine (mul_le_mul_of_nonneg_left (hu hf) ((density_nonneg η L).trans hs.massV)).trans ?_
  refine (mul_le_mul_of_nonneg_right hs.massU (mul_nonneg hx hc)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr (div_nonneg hsing.le hlog.le))
  rw [← he] at hsplit
  rw [mul_right_comm (densityRatio z L * _), mul_right_comm (densityRatio z L),
    ← hsplit]
  ring

end EXBrick.High
end

end
