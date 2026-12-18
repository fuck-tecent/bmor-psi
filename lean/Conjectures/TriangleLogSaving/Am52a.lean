import Mathlib

namespace Root52
open Filter Topology
noncomputable section

lemma right_sinh (w : ℝ) : Tendsto (fun y : ℝ => Real.sinh (w*y)/y) (𝓝[>] 0) (𝓝 w) := by
  have hw := ((hasDerivAt_id' (0:ℝ)).const_mul w).sinh
  have ht := hw.tendsto_slope_zero_right
  simpa [div_eq_mul_inv,smul_eq_mul,mul_comm] using ht

lemma id_sum {n : ℕ} (a w : Fin n → ℝ) (y : ℝ) :
    (∑ i, a i * Real.cosh (2*w i*y)) - (∑ i, a i) =
      2 * ∑ i, a i * Real.sinh (w i*y)^2 := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc (2:ℝ),Real.cosh_two_mul]
  rw [Real.cosh_sq]
  ring

lemma sqrt_right (S : ℝ → ℝ) (M Q : ℝ) (h0 : S 0 = M)
    (hS : HasDerivAt S 0 0)
    (hR : Tendsto (fun y => (S y-M)/y^2) (𝓝[>] 0) (𝓝 (2*Q))) :
    HasDerivWithinAt (fun y => Real.sqrt ((S y)^2-M^2))
      (Real.sqrt (2*Q*(M+M))) (Set.Ici 0) 0 := by
  have hs : Tendsto S (𝓝[>] 0) (𝓝 M) := h0 ▸ hS.continuousAt.continuousWithinAt
  have hi : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by
    ext x
    simp only [Set.mem_sdiff,Set.mem_Ici,Set.mem_singleton_iff,Set.mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),fun h => ⟨h.le,h.ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,hi]
  refine (hR.mul (hs.add_const M)).sqrt.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy' : 0 < y := hy
  rw [slope_def_field,h0,sub_self,Real.sqrt_zero,sub_zero,sub_zero]
  rw [div_mul_eq_mul_div,mul_comm (S y - M),← sq_sub_sq, Real.sqrt_div' _ (sq_nonneg y),
    Real.sqrt_sq hy'.le]

lemma value (M Q : ℝ) (hm : 0 < M) (hq : 0 < Q) :
    (0 + Real.sqrt (2*Q*(M+M))) / M / 2 = Real.sqrt (Q/M) := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [zero_add,div_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

end
end Root52

open Filter Topology in

theorem Conjectures.TriangleLogSaving.Am52a : (open MeasureTheory in
open scoped Classical in
∀ (n : ℕ) (a w : Fin n → ℝ), (∀ i, 0 ≤ a i) →
let M := ∑ i, a i
let Q := ∑ i, a i*(w i)^2
0 < M → 0 < Q →
let S := fun y => ∑ i, a i*Real.cosh (2*w i*y)
let L := fun y => Real.log (S y+Real.sqrt ((S y)^2-M^2))/2
HasDerivWithinAt L (Real.sqrt (Q/M)) (Set.Ici 0) 0) := by
  intro n a w _ M Q hm hq S L
  have h0 : S 0 = M := by simp [S,M]
  have hS : HasDerivAt S 0 0 := by
    have hh (i : Fin n) (_ : i ∈ Finset.univ) :
        HasDerivAt (fun y : ℝ => a i * Real.cosh (2*w i*y)) 0 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (2*w i)).cosh.const_mul (a i))
    simpa [S] using HasDerivAt.fun_sum hh
  have hR : Tendsto (fun y => (S y-M)/y^2) (𝓝[>] 0) (𝓝 (2*Q)) := by
    have hh (i : Fin n) (_ : i ∈ Finset.univ) :
        Tendsto (fun y : ℝ => a i * (Real.sinh (w i*y)/y)^2)
          (𝓝[>] 0) (𝓝 (a i*(w i)^2)) := ((Root52.right_sinh (w i)).pow 2).const_mul _
    refine ((tendsto_finsetSum _ hh).const_mul 2).congr' (Eventually.of_forall ?_)
    intro y
    dsimp only [S,M]
    rw [Root52.id_sum,mul_div_assoc,Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [div_pow,mul_div_assoc])
  have hv := hS.hasDerivWithinAt.add (Root52.sqrt_right S M Q h0 hS hR)
  have ha : S 0 + Real.sqrt ((S 0)^2-M^2) ≠ 0 := by simpa [h0] using hm.ne'
  have hl := (hv.log ha).div_const 2
  change HasDerivWithinAt L ((0 + Real.sqrt (2*Q*(M+M))) /
      (S 0 + Real.sqrt ((S 0)^2-M^2)) / 2) (Set.Ici 0) 0 at hl
  rw [h0, sub_self, Real.sqrt_zero, add_zero, Root52.value M Q hm hq] at hl
  exact hl
