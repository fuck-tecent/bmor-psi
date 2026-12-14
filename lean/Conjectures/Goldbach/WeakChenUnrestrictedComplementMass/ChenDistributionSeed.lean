import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenDistributionLocal
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenRate

/-!
An admissible cell has a seed and a concrete upper weight before
applying the high-modulus distribution theorem. Adapted from the
single_mark_counts proof in CGandGameEngineLearner/goldbach-proofs,
PortWangSieveS7ThirdBandSingleMarkUpper/Distribution.lean, Apache-2.0,
commit c6a5a42cd0b842eec733443a0beacaa839792dba. The seed may depend
on the tolerance, while the cutoff exponent is fixed for all large N.
-/
noncomputable section
namespace ChenMass
open Filter WangSieve Dyadic2k.RI

variable {z x y d t : ℝ}

theorem cell_seed (h : Cell z x y d t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ z ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ, N ≤ 2^k →
      ∃ w : ArithmeticFunction ℝ, Seed η N w ∧
        targetSum N z x y ≤ FIGold.upperSum N (upperWeight η z x y d N w) ∧
        (N:ℝ) * oddTotientMass (ChenMass.totalLevel k) (upperWeight η z x y d N w) ≤
          (rate0 z x y t + δ) * base N := by
  obtain ⟨e,he,ht⟩ := ordinary_bound h hδ
  obtain ⟨η,hη,hη',hseed⟩ := exists_seed_pair he
  have hη'' : η ≤ z := by linarith only [hη',h.pos]
  refine ⟨η,hη,hη'',?_⟩
  have hmain := ht e he le_rfl η hη hη'
  obtain ⟨hz,_,hzd⟩ := cell_levels h
  filter_upwards [hseed, hmain, Point.level_ready hz.le hzd, eventually_gt_atTop 1]
    with N hseed' hmass hr hN k hu
  obtain ⟨aL,aU,hpair⟩ := hseed'
  obtain ⟨h2,hcut⟩ := hr η d le_rfl
  exact ⟨aU,hpair.upper,Point.ordinary hN hη'' hpair h.low h2 hcut,hmass k hu aL aU hpair⟩

end ChenMass
end
