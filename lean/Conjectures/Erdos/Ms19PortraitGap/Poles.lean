import Conjectures.Erdos.Ms19PortraitGap.Area

/-!
A nontrivial finite sum of principal parts is nonzero arbitrarily far out.
Clearing denominators separately for simple and double poles avoids any
appeal to a meromorphic continuation theorem.
-/

noncomputable section
namespace Portrait.Area
open MeasureTheory Set Filter Topology Metric Polynomial
variable {ι : Type} [Fintype ι] (x a : ι → ℂ) (b : ℂ)

def part (u a b z : ℂ) := a / (z-u) + b / (z-u)^2

def coeff (z : ℂ) := ∑ i, part (x i) (a i) b z

lemma continuous_coeff (z : ℂ) (hz : ∀ i, z ≠ x i) :
    ContinuousAt (fun t => ‖coeff x a b t‖) z := by
  apply ContinuousAt.norm
  unfold coeff part
  fun_prop (disch := simp [sub_eq_zero,hz])

lemma coeff_bound (r : ι → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 →
      ∀ z, (∀ i, t*r i ≤ ‖z-x i‖) → ‖coeff x a b z‖ ≤ M/t^2 := by
  refine ⟨∑ i, (‖a i‖ / r i + ‖b‖ / (r i)^2), Finset.sum_nonneg
    (fun i _ => by have := hr i; positivity), ?_⟩
  intro t ht ht1 z hz
  rw [Finset.sum_div]
  apply le_trans (norm_sum_le _ _)
  apply Finset.sum_le_sum
  intro i _
  have hp := hr i
  have h := hz i
  unfold part
  apply le_trans (norm_add_le _ _)
  rw [norm_div,norm_div,norm_pow,add_div,div_div,div_div]
  apply add_le_add
  · apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact le_trans (by nlinarith [mul_nonneg (show 0 ≤ t-t^2 by nlinarith) hp.le]) h
  · rw [← mul_pow, mul_comm (r i)]
    gcongr

lemma rational_far {n : ι → Polynomial ℂ} {e : ℕ} (he : 0 < e)
    (inj : Function.Injective x) (j : ι) (hn : (n j).eval (x j) ≠ 0) (L : ℝ) :
    ∃ z : ℂ, L < ‖z‖ ∧ (∀ i, z ≠ x i) ∧
      (∑ i, (n i).eval z / (z-x i)^e) ≠ 0 := by
  classical
  let D (i : ι) := (X-C (x i))^e
  let N : Polynomial ℂ :=
    ∑ i, n i * (∏ k ∈ Finset.univ.erase i, D k)
  have d (z : ℂ) (i : ι) : (D i).eval z = (z-x i)^e := by simp [D]
  have hN : N ≠ 0 := by
    have hx : N.eval (x j) ≠ 0 := by
      unfold N
      rw [eval_finsetSum, Finset.sum_eq_single j]
      · rw [eval_mul,eval_prod]
        apply mul_ne_zero hn
        apply Finset.prod_ne_zero_iff.mpr
        intro i hi
        rw [d]
        exact pow_ne_zero _ (sub_ne_zero.mpr (inj.ne (Finset.mem_erase.mp hi).1.symm))
      · intro i _ hij
        rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.mpr
          ⟨Ne.symm hij,Finset.mem_univ j⟩) (by rw [d,sub_self,zero_pow he.ne']),mul_zero]
      · simp
    exact fun h => hx (by rw [h,eval_zero])
  obtain ⟨B,hB⟩ := ((N.roots.toFinset.finite_toSet.union (finite_range x)).image
    (fun z : ℂ => ‖z‖)).bddAbove
  let z : ℂ := (max L B + 1 : ℝ)
  have hl : max L B < ‖z‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [le_abs_self (max L B + 1)]
  have nh : z ∉ ↑N.roots.toFinset ∪ Set.range x :=
    fun h => ((le_max_right L B).trans_lt hl).not_ge (hB (Set.mem_image_of_mem _ h))
  have nz (i : ι) : z ≠ x i := fun h => nh (Or.inr ⟨i,h.symm⟩)
  refine ⟨z, (le_max_left L B).trans_lt hl, nz, fun h => nh (Or.inl ?_)⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hN, IsRoot.def]
  unfold N
  rw [eval_finsetSum, ← zero_mul (∏ i, (D i).eval z), ← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_mul,eval_prod,← Finset.mul_prod_erase _ _ hi,← mul_assoc,d z i,
    div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (nz i)))]

lemma coeff_far (inj : Function.Injective x) (j : ι) (hj : b ≠ 0 ∨ a j ≠ 0) :
    ∀ L : ℝ, ∃ z, L < ‖z‖ ∧ 0 < ‖coeff x a b z‖ := by
  intro L
  by_cases h : b = 0
  · have h' := hj.resolve_left (not_not.mpr h)
    obtain ⟨z,hz,_,hn⟩ := rational_far x (n := fun i => C (a i)) (e := 1)
      one_pos inj j (by simpa using h') L
    exact ⟨z,hz,norm_pos_iff.mpr (by simpa [coeff,part,h] using hn)⟩
  obtain ⟨z,hz,hx,hn⟩ := rational_far x (n := fun i => C (a i) * (X - C (x i)) + C b)
    (e := 2) (by decide) inj j (by simpa using h) L
  refine ⟨z,hz,norm_pos_iff.mpr fun eq => hn (Eq.trans ?_ eq)⟩
  apply Finset.sum_congr rfl
  intro i _
  have hne := sub_ne_zero.mpr (hx i)
  simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,part]
  field_simp

end Portrait.Area
end
