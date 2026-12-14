import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshGridDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTileBins

/-! Sum the retained boxes by the rectangular bound. For the other boxes
take a single union before applying the estimate at the two endpoints. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh
open Tile

private theorem tile_cost {x : ℕ} (hl : 4 ≤ L x) :
    L x ^ 2840 * ((x:ℝ) / L x ^ 3800) + 2 * ((x:ℝ) / L x ^ 299) ≤
      (x:ℝ) / L x ^ 270 := by
  have h₁ : 1 ≤ L x := le_trans (by norm_num) hl
  have h₀ := zero_lt_one.trans_le h₁
  have hb : (x:ℝ) / L x ^ 960 ≤ (x:ℝ) / L x ^ 299 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ h₁ (by decide))
  have hg : 3 ≤ L x ^ 29 :=
    le_trans (by norm_num : (3:ℝ) ≤ 4) (hl.trans (le_self_pow₀ h₁ (by decide)))
  calc
    _ = (x:ℝ) / L x ^ 960 + 2 * ((x:ℝ) / L x ^ 299) := by
      rw [show 3800 = 960 + 2840 from rfl,pow_add,div_mul_eq_div_div,
        mul_div_cancel₀ _ (by positivity)]
    _ ≤ 3 * ((x:ℝ) / L x ^ 299) := by linarith
    _ ≤ L x ^ 29 * ((x:ℝ) / L x ^ 299) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by
      rw [show 299 = 270 + 29 from rfl,pow_add,div_mul_eq_div_div,
        mul_div_cancel₀ _ (by positivity)]

set_option maxRecDepth 16000 in
theorem all_boxes : AllBoxes := by
  filter_upwards [tendsto_L.eventually (eventually_ge_atTop 4),
    grid_facts, cell_cover, edge_sum] with x hl hgrid hcov hedge
  intro D K he hr ι _ u w hι hu hux hw y _hy
  have h₁ : 1 ≤ L x := le_trans (by norm_num) hl
  have h₀ := zero_lt_one.trans_le h₁
  let f (p : ι → ℕ) := prodWt w p *
    (if (∏ i, p i) ∈ Ioc y x then K (∏ i, p i) else 0)
  let retain (k : ι → ℕ) := keep x y (∏ i, hi x u k i)
  let A := (labels x ι).filter retain
  let B := (labels x ι).filter fun k => ¬retain k
  have hsplit : (∑ p ∈ rect D (fun _ => 0) u, f p) =
      (∑ k ∈ A, ∑ p ∈ tile x D u k, f p) +
      ∑ p ∈ B.biUnion (tile x D u), f p := by
    rw [cover_tiles hcov hux,sum_biUnion (disjoint_tiles h₁ D u _),
      sum_biUnion (disjoint_tiles h₁ D u B)]
    exact (sum_filter_add_sum_filter_not (labels x ι) retain
      (fun k => ∑ p ∈ tile x D u k, f p)).symm
  have hb : |∑ p ∈ B.biUnion (tile x D u), f p| ≤ 2 * ((x:ℝ) / L x ^ 299) := by
    apply hedge he w _ y hι
    intro p hp ht
    obtain ⟨k,hk,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hpu,hupr⟩ := tile_products h₁ hι hp
    exact outside hl hgrid.2.1 (mem_filter.mp hk).2 hpu hupr ht
  have ha : |∑ k ∈ A, ∑ p ∈ tile x D u k, f p| ≤
      L x ^ 2840 * ((x:ℝ) / L x ^ 3800) := by
    have hcard : (A.card:ℝ) ≤ L x ^ 2840 :=
      (Nat.cast_le.mpr (card_filter_le _ _)).trans (card_labels h₁ hgrid.2.2.1 hι)
    calc
      _ ≤ ∑ k ∈ A, |∑ p ∈ tile x D u k, f p| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ A, (x:ℝ) / L x ^ 3800 := by
        refine sum_le_sum fun k hk => ?_
        have hkeep : keep x y (∏ i, hi x u k i) := (mem_filter.mp hk).2
        have heq : (∑ p ∈ tile x D u k, f p) = total D (lo x u k) (hi x u k) w K := by
          refine sum_congr rfl fun p hp => ?_
          obtain ⟨hpu,hupr⟩ := tile_products h₁ hι (show p ∈ tile x D u k from hp)
          unfold f
          rw [ite_eq_left (inside hkeep hpu hupr)]
        rw [heq]
        exact hr _ _ _ (good_tile h₁ hι hu hw hkeep)
      _ = (A.card:ℝ) * ((x:ℝ) / L x ^ 3800) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  change |∑ p ∈ rect D (fun _ => 0) u, f p| ≤ _
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add ha hb).trans (tile_cost hl))

end TDAP.Mesh
end
