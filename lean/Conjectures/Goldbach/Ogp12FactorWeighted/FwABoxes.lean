import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

lemma fwBoxes_sum {ι ν : Type} {U : Finset ι} {V : Finset ν}
    {f : ι → ℕ} {g : ν → ℕ} {I J : Finset ℕ}
    (hf : ∀ u ∈ U, f u ∈ I) (hg : ∀ v ∈ V, g v ∈ J) (F : ι → ν → ℝ) :
    (∑ u ∈ U, ∑ v ∈ V, F u v) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ u ∈ U with f u = i, ∑ v ∈ V with g v = j, F u v := by
  rw [← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := J)]
  exact sum_congr rfl fun u _ => (sum_fiberwise_of_maps_to hg (F u)).symm

lemma fwBoxes_drop {ν : Type} {Q : Finset ℕ} {V : Finset ν}
    {f : ℕ → ℕ} {g : ν → ℕ} {I J : Finset ℕ}
    (hf : ∀ q ∈ Q, f q ∈ I) (hg : ∀ v ∈ V, g v ∈ J)
    (F : ℕ → ℕ → ν → ℝ) (hF : ∀ q t v, 0 ≤ F q t v) :
    (∑ i ∈ I, ∑ j ∈ J, ∑ q ∈ Q with f q = i, ∑ t ∈ Q with f t = i,
      ∑ v ∈ V with g v = j, F q t v) ≤ ∑ q ∈ Q, ∑ t ∈ Q, ∑ v ∈ V, F q t v := by
  have he : (∑ q ∈ Q, ∑ t ∈ Q, ∑ v ∈ V, F q t v) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ q ∈ Q with f q = i, ∑ v ∈ V with g v = j, ∑ t ∈ Q, F q t v := by
    rw [← fwBoxes_sum hf hg (fun q v => ∑ t ∈ Q, F q t v)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun q _ => ?_
  rw [sum_comm]
  exact sum_le_sum fun v _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _ => hF q t v)

lemma fwBoxes_count {X L G : ℝ} (hx : 1 ≤ X) (hL : 0 < L) (hg : 2 ≤ G)
    {I J : Finset ℕ} (hi : (I.card : ℝ) ≤ 2 * G ^ 9) (hj : (J.card : ℝ) ≤ 2 * (G^24)^9) :
    (∑ _i ∈ I, ∑ _j ∈ J, 8*G^2*(X/L)) ≤ G^300*(X/L) := by
  have hg' : 1 ≤ G := by linarith
  have hs : 32 ≤ G^5 := (show (32:ℝ) ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hg _)
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ ≤ (2*G^9) * ((2*(G^24)^9) * (8*G^2*(X/L))) := by gcongr
    _ = 32 * G^227 * (X/L) := by ring
    _ ≤ G^5 * G^227 * (X/L) := by gcongr
    _ ≤ _ := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg' (by decide)) (by positivity)

lemma fwBoxes_image (Q : Finset ℕ) (d f : ℕ → ℕ) (i : ℕ) :
    (Q.filter (fun q => f (d q) = i)).image d = (Q.image d).filter (fun r => f r = i) := by
  ext r
  constructor
  · intro h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  · intro h
    obtain ⟨hr,he⟩ := mem_filter.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hq,he⟩)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
