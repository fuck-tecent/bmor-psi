import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow

/-
SPDX-License-Identifier: Apache-2.0
Integrate the cell estimate over one complete layer of the signed tree.
The cutoff for each path is retained before the layer is summed.
-/

noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Finset MeasureTheory
open scoped Classical

theorem layer_integral {n j : ℕ} {a b : ℝ} (f : List ℕ → ℝ → ℝ)
    (hf : ∀ xs, IntervalIntegrable (f xs) volume a b) :
    IntervalIntegrable (fun u => layer n (wt n) j fun xs => f xs u) volume a b ∧
      (layer n (wt n) j fun xs => ∫ u in a..b, f xs u) =
        ∫ u in a..b, layer n (wt n) j fun xs => f xs u := by
  induction j generalizing f with
  | zero => exact ⟨hf [], rfl⟩
  | succ j ih =>
    let g := fun (xs : List ℕ) (i : ℕ) (u : ℝ) =>
      (wt n i * rate n xs i) * f (xs ++ [i]) u
    let G := fun xs u => ∑ i ∈ live n xs, g xs i u
    have hgi (xs : List ℕ) : ∀ i ∈ live n xs, IntervalIntegrable (g xs i) volume a b :=
      fun i _ => (hf (xs ++ [i])).const_mul (wt n i * rate n xs i)
    have hGi (xs : List ℕ) : IntervalIntegrable (G xs) volume a b := by
      have he : G xs = ∑ i ∈ live n xs, g xs i := by
        funext u
        simp only [G, Finset.sum_apply]
      rw [he]
      exact IntervalIntegrable.sum _ (hgi xs)
    obtain ⟨hi, he⟩ := ih G hGi
    refine ⟨hi, Eq.trans ?_ he⟩
    rw [layer]
    apply congrArg (layer n (wt n) j)
    funext xs
    unfold G
    rw [intervalIntegral.integral_finsetSum (hgi xs)]
    apply sum_congr rfl
    intro i _
    unfold g
    rw [intervalIntegral.integral_const_mul]

theorem slice_integrable {n r : ℕ} {a b : ℝ} {B : ℝ → ℝ}
    (q : List ℕ → Prop) (xs : List ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hf : Tail.Regular a B) :
    IntervalIntegrable (fun u => slice n r q xs u / (u - 1 + r) * B u) volume a b := by
  let c := left n xs / cut n xs
  let f := fun u : ℝ => mult n r xs / (u - 1 + r) * B u
  have hc : ContinuousOn f (Set.Ici a) := (Tail.weight_cont ha (Nat.cast_nonneg r)
    (continuousOn_const (c := mult n r xs))).mul hf.cont
  have hi : IntervalIntegrable f volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc hab (hc.mono fun _ hu => hu.1)
  by_cases hq : q xs
  · have he : (fun u => slice n r q xs u / (u - 1 + r) * B u) =
        (Set.Ici c).indicator f := by
      funext u
      by_cases hu : c ≤ u
      · rw [Set.indicator_of_mem (show u ∈ Set.Ici c from hu), slice,
          ite_eq_left (show q xs ∧ left n xs / cut n xs ≤ u from ⟨hq, hu⟩)]
      rw [Set.indicator_of_notMem (show u ∉ Set.Ici c from hu), slice,
        ite_eq_right (show ¬(q xs ∧ left n xs / cut n xs ≤ u) from fun h => hu h.2),
        zero_div, zero_mul]
    rw [he, intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hi.1.indicator measurableSet_Ici
  simp [slice, hq]

private theorem layer_at {n r j : ℕ} (q : List ℕ → Prop) (B : ℝ → ℝ) (u : ℝ) :
    (layer n (wt n) j fun xs => slice n r q xs u / (u - 1 + r) * B u) =
      dist n r j q u / (u - 1 + r) * B u := by
  calc
    _ = layer n (wt n) j (fun xs => (B u / (u - 1 + r)) * slice n r q xs u) := by
      apply congrArg (layer n (wt n) j)
      funext xs
      ring
    _ = (B u / (u - 1 + r)) * dist n r j q u := layer_mul _ _ _ _ _
    _ = _ := by ring

theorem layer_slices_le {n r j : ℕ} {a b : ℝ} {B F : ℝ → ℝ}
    {q : List ℕ → Prop} (ha : 2 ≤ a) (hab : a ≤ b)
    (hf : Tail.Regular a B) (hg : Tail.Regular a F)
    (hbound : ∀ u, a ≤ u → dist n r j q u ≤ F u) :
    (layer n (wt n) j fun xs => ∫ u in a..b, slice n r q xs u / (u - 1 + r) * B u) ≤
      ∫ u in a..b, F u / (u - 1 + r) * B u := by
  obtain ⟨hi, he⟩ := layer_integral (n := n) (j := j)
    (fun xs u => slice n r q xs u / (u - 1 + r) * B u)
    (fun xs => slice_integrable q xs ha hab hf)
  rw [he]
  have hc := (Tail.weight_cont ha (Nat.cast_nonneg r) hg.cont).mul hf.cont
  refine intervalIntegral.integral_mono_on hab hi
    (ContinuousOn.intervalIntegrable_of_Icc hab (hc.mono fun _ hu => hu.1)) ?_
  intro u hu
  rw [layer_at q B]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (hbound u hu.1) (Tail.weight_pos ha (Nat.cast_nonneg r) hu.1).le)
    (hf.nn u hu.1)

theorem slice_weight_nonneg {n r : ℕ} {a u : ℝ} {B : ℝ → ℝ}
    {xs : List ℕ} {q : List ℕ → Prop} (s : State n xs)
    (ha : 2 ≤ a) (hf : Tail.Regular a B) (hu : a ≤ u) :
    0 ≤ slice n r q xs u / (u - 1 + r) * B u := by
  have h₁ : 0 ≤ mult n r xs := by
    unfold mult
    split
    · exact div_nonneg (by norm_num [D]) s.drop_pos.le
    exact zero_le_one
  have h₂ : 0 ≤ slice n r q xs u := by
    unfold slice
    split
    · exact h₁
    exact le_rfl
  exact mul_nonneg (div_nonneg h₂ (Tail.weight_pos ha (Nat.cast_nonneg r) hu).le) (hf.nn _ hu)

theorem slice_integral_le {n r : ℕ} {a b c : ℝ} {B : ℝ → ℝ}
    {xs : List ℕ} {q : List ℕ → Prop} (s : State n xs)
    (ha : 2 ≤ a) (hac : a ≤ c) (hcb : c ≤ b)
    (hf : Tail.Regular a B) (hq : q xs) (hc : left n xs / cut n xs ≤ c) :
    (∫ u in c..b, mult n r xs / (u - 1 + r) * B u) ≤
      ∫ u in a..b, slice n r q xs u / (u - 1 + r) * B u := by
  calc
    _ = ∫ u in c..b, slice n r q xs u / (u - 1 + r) * B u := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hcb]
      intro u hu
      simp only [slice, ite_eq_left (show q xs ∧ left n xs / cut n xs ≤ u from ⟨hq, hc.trans hu.1⟩)]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_interval hac hcb le_rfl _
        (slice_integrable q xs ha (hac.trans hcb) hf)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with u hu
      exact slice_weight_nonneg s ha hf hu.1.le

end WuChen.Flow
end
