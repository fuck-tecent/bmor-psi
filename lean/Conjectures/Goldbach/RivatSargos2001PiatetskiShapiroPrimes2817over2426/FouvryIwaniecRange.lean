import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.FouvryIwaniecCells
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankLongTwists
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.RankFreeRanges

namespace RivatSargos2001
noncomputable section
open Finset

/-- The fixed-shift estimate and the long Type I argument cover the larger
    free-factor option of the five-rank decomposition. -/
theorem hb_large_free_saving {g α : ℝ} (hg : 2426/2817 < g) (hg1 : g≤9/10)
    (ha : 1/10≤α) (ha' : α≤1/6) : hbRangeSaving g α true := by
  let d := (g-31/36)/1000
  have hd : 0<d := by dsimp [d]; linarith
  obtain ⟨A,hA,N,hmid⟩ := hb_middle_free_cells hg hg1 ha ha'
  obtain ⟨B,hB,N',hlong⟩ := hb_long_free_cells (by linarith : 6/7<g) hg1 hd
    (by dsimp [d]; linarith only [hg])
  refine ⟨d/4,d/2,max A B,by positivity,by positivity,hA.le.trans (le_max_left ..),max N N',?_⟩
  intro X hX r hr H hH hf e he M _ hlow hhigh a ha₀ w
  have hZ : 0≤((X:ℝ)+1)^(1-d/2) := by positivity
  rcases le_or_gt ((max 1 M:ℕ):ℝ) (((X:ℝ)/2)^(1-4*(1-g)-20*d)) with hML | hML
  · exact (hlong X ((le_max_right ..).trans hX) r hr H hH hf M hML e a ha₀ w).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hZ)
  · exact (hmid X ((le_max_left ..).trans hX) r (mem_Ioc.mp hr).2 H hH hf e M he hlow hhigh
      (by simpa only [Nat.cast_max,Nat.cast_one] using hML) a ha₀ w).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) hZ)

/-- All large-free and Type II cells have been eliminated from the
    cancellation implication. -/
theorem mangoldt_of_short_free_cells {g η : ℝ} (hg : 2426/2817 < g) (hg1 : g≤9/10)
    (hη : 0<η) (ha : 1-g+η≤1/6) (hmarg : 5*η<2*(7*g-6))
    (hs : hbRangeSaving g (1-g+η) false) : mangoldtBlockCancellation g :=
  mangoldt_of_free_ranges (by linarith) hg1 hη ha hmarg hs
    (hb_large_free_saving hg hg1 (by linarith) ha)

/-- With the short cells for the remaining open interval, the count satisfies
    the exact quantified frozen statement. -/
theorem frozen_of_short_free_cells
    (hshort : ∀ g : ℝ, 2426/2817 < g → g < 9/10 →
      ∃ η : ℝ, 0<η ∧ 1-g+η≤1/6 ∧ 5*η<2*(7*g-6) ∧ hbRangeSaving g (1-g+η) false) :
    (letI := Classical.propDecidable;
     ∀ c : ℝ, 1 < c → c < (2817 : ℝ) / 2426 → ∀ ε : ℝ, 0 < ε →
       ∃ X₀ : ℝ, 4 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
         |((((Finset.Icc 2 ⌊x⌋₊).filter (fun p : ℕ => p.Prime ∧
            ∃ n ∈ Finset.Icc 2 ⌊x⌋₊, ⌊(n : ℝ)^c⌋₊ = p)).card : ℝ)) -
             x^(1/c)/Real.log x| ≤ ε*(x^(1/c)/Real.log x)) := by
  apply frozen_of_block_cancellation
  intro g hg hg1
  obtain ⟨η,hη,ha,hm,hs⟩ := hshort g hg hg1
  exact mangoldt_of_short_free_cells hg hg1.le hη ha hm hs

end
end RivatSargos2001
