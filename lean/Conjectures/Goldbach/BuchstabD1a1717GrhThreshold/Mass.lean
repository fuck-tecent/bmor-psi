import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.MeshBound

open Finset OC OC.Grid MeasureTheory
open private OC.Grid.rect_measure from Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCellIntegral
noncomputable section
namespace Wedge717.Pack

theorem grid_bound {n d : ℕ} (hn : 100 ≤ n) (hu : n ≤ 3000)
    {g : Fin (d+1) → ℕ} (hg : ∀ i, g i ≤ 4) :
    mass g ≤ (extract d n (packed n g) : ℝ) / (S:ℝ)^(d+1) := by
  have hp : 0 < n := by omega
  let F := fun i : Fin d → ℕ => (rect n i).indicator (fun _ => height n g i)
  have hf (i) : Integrable (F i) :=
    (integrable_indicator_iff (OC.Grid.rect_measure hp i).1).mpr
      (integrableOn_const (OC.Grid.rect_measure hp i).2.1)
  have hnneg (t : Fin d → ℝ) (i) : 0 ≤ F i t := by
    unfold F Set.indicator height
    split <;> positivity
  rw [mass,← integral_indicator (measurableSet_region g)]
  calc
    _ ≤ ∫ t, ∑ i ∈ cells d n, F i t := by
      refine integral_mono ((integrableOn_density hg).integrable_indicator
        (measurableSet_region g)) (integrable_finsetSum _ (fun i _ => hf i)) ?_
      intro t
      by_cases ht : t ∈ region g
      · have hcube : InCube t := fun j => ⟨(by norm_num : (0:ℝ) ≤ 0.09).trans
          (region_coord_bounds hg ht j).1,(region_coord_bounds hg ht j).2⟩
        have h := mem_boxIndex_rect hp hcube
        refine le_trans ?_ (single_le_sum (f:=fun i => F i t) (fun i _ => hnneg t i)
          (boxIndex_mem hp hcube))
        rw [Set.indicator_of_mem ht]; dsimp only [F]; rw [Set.indicator_of_mem h]
        exact covers hn hg ht h
      · rw [Set.indicator_of_notMem ht]
        exact sum_nonneg (fun i _ => hnneg t i)
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hf i),← packed_spec hp hu,Nat.cast_sum,
        Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      obtain ⟨hm,_,hv⟩ := OC.Grid.rect_measure hp i
      dsimp only [F]; rw [integral_indicator hm,setIntegral_const,hv,smul_eq_mul]
      have he (j : Fin d) : right n i j - left n i j = 1/(n:ℝ) := by
        unfold right left; ring
      simp only [he,prod_const,card_univ,Fintype.card_fin,height,one_div,inv_pow]
      have hn' : (n:ℝ) ≠ 0 := by positivity
      field_simp

end Wedge717.Pack
end
