import Conjectures.Goldbach.PcSphericalMeanSquare.ShiftPrice

namespace SphMS.SpherePC
noncomputable section
open Finset Function UniformPC
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

theorem av_sum (t : ι → Finset α) (w) (V : Finset ι) (f : ι → (ι → α) → ℝ) :
    av t w (fun z => ∑ i ∈ V, f i z) = ∑ i ∈ V, av t w (f i) := by
  simp only [av,mul_sum]
  exact sum_comm

theorem av_mark {t : ι → Finset ℕ} {w : ι → ℕ → ℝ} {i : ι} {o : ℕ} {P : Prop}
    [Decidable P] {c : ℝ} (hc : 0 ≤ c) (ho : o ∈ t i)
    (hn : ∀ i, ∀ x ∈ t i, 0 ≤ w i x)
    (hw : ∑ x ∈ t i, w i x = 1)
    (h : P → ∀ u ∈ t i, u ≠ o → w i u ≤ c * w i o)
    {F : Plan ι → ℝ} (hf : ∀ r, 0 ≤ F r) :
    av t w (fun r => if P ∧ r i ≠ o then F r else 0) ≤
      av t w (fun r => c * ∑ u ∈ (t i).erase (r i), F (update r i u)) := by
  refine av_slice (fun _ => wt_nn hn) hw ?_
  intro r hr
  refine le_trans ?_ (single_le_sum (f := fun u =>
    w i u * (c * ∑ a ∈ (t i).erase (update r i u i), F (update (update r i u) i a)))
    (fun x hx => mul_nonneg (hn _ x hx) (mul_nonneg hc (sum_nonneg fun _ _ => hf _))) ho)
  simp only [update_self,update_idem]
  rw [← sum_erase_add _ _ ho]
  simp only [ne_eq,not_true_eq_false,and_false,ite_false,mul_zero,add_zero]
  rw [← mul_assoc,mul_sum]
  apply sum_le_sum
  intro u hu
  obtain ⟨hne,hu⟩ := mem_erase.mp hu
  by_cases hp : P
  · rw [ite_eq_left ⟨hp,hne⟩,mul_comm (w i o)]
    exact mul_le_mul_of_nonneg_right (h hp u hu hne) (hf _)
  · simp only [hp,false_and,ite_false,mul_zero]
    exact mul_nonneg (mul_nonneg (hn _ _ ho) hc) (hf _)

theorem av_agree {t : ι → Finset ℕ} {w : ι → ℕ → ℝ}
    (hn : ∀ i, ∀ x ∈ t i, 0 ≤ w i x) (hw : ∀ i, ∑ x ∈ t i, w i x = 1)
    {r : Plan ι} (hr : r ∈ grid t) {V : Finset ι} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ V, w i (r i) ≤ c) {H}
    (h1 : ∀ s ∈ grid t, H s ≤ 1)
    (h0 : ∀ s ∈ grid t, 0 < H s → ∀ i ∈ V, s i = r i) :
    av t w H ≤ c^V.card := by
  let g := fun (i : ι) (a : ℕ) => if i ∈ V then if a = r i then (1:ℝ) else 0 else 1
  have hg (i u) : 0 ≤ g i u := by unfold g; split_ifs <;> norm_num
  calc
    _ ≤ av t w (fun s => ∏ i, g i (s i)) := by
      refine av_le (fun _ => wt_nn hn) ?_
      intro s hs
      by_cases hp : 0 < H s
      · refine (h1 s hs).trans_eq (prod_eq_one ?_).symm
        intro i _
        by_cases hi : i ∈ V
        · simp [g,hi,h0 s hs hp i hi]
        · simp [g,hi]
      · exact (le_of_not_gt hp).trans (prod_nonneg fun i _ => hg i _)
    _ = ∏ i ∈ V, ∑ u ∈ t i, w i u * g i u := by
      rw [av_prod]
      symm
      exact prod_subset (subset_univ _) fun i _ hi => by simp [g,hi,hw]
    _ ≤ _ := by
      rw [← prod_const]
      apply prod_le_prod₀ (fun i _ => sum_nonneg (fun x hx => mul_nonneg (hn _ _ hx) (hg _ _)))
      intro i hi
      simpa [g,hi,mem.mp hr i] using h i hi

namespace Cfg
variable {h : ℕ} (a : Cfg h) {S : Finset (Fin h)}
variable {w : Fin h → ℕ → ℝ}

theorem marked_price {F} (hf : a.Shift S F) {B : ℕ} {M : ℝ}
    (hc : Suitable a.b a.d a.K B) (hm : Prices B M) (hh : 1 ≤ h) (hs : h ≤ 1000000*S.card)
    (P : Fin h → Prop) [DecidablePred P]
    (hn : ∀ i u, 0 ≤ w i u) (hw : ∀ i, ∑ u ∈ a.mdl.plans i, w i u = 1)
    (hw' : ∀ i ∈ S, P i → ∀ u ∈ a.mdl.plans i, u ≠ a.o i → w i u ≤ 8*a.p/a.K * w i (a.o i))
    {H : Plan (Fin h) → ℝ}
    (h1 : ∀ s ∈ grid a.mdl.plans, H s ≤ sing (F s)^4)
    (h0 : ∀ s ∈ grid a.mdl.plans, 0 < H s → ∃ i ∈ S, P i ∧ s i ≠ a.o i) :
    av a.mdl.plans w H ≤ 8*(a.p*h)*M := by
  have hp := a.hp
  have hk := a.hk
  let c := 8*a.p/a.K
  have hcw : 0 ≤ c := by unfold c; positivity
  let W := fun s => sing (F s)^4
  have hw0 (s) : 0 ≤ W s := by unfold W; positivity
  let D := fun i s => if P i ∧ s i ≠ a.o i then W s else 0
  let E := fun i (s : Plan (Fin h)) => c * ∑ u ∈ (a.mdl.plans i).erase (s i), W (update s i u)
  have hd (i s) : 0 ≤ D i s := by unfold D; split; exact hw0 _; exact le_rfl
  have hn' (s) (_ : s ∈ grid a.mdl.plans) : 0 ≤ wt w s := prod_nonneg fun i _ => hn i _
  calc
    _ ≤ av a.mdl.plans w (fun s => ∑ i ∈ S, D i s) := by
      refine av_le hn' fun s hmem => ?_
      by_cases hs' : 0 < H s
      · obtain ⟨i,hi,hpi⟩ := h0 s hmem hs'
        exact (h1 s hmem).trans ((show W s = D i s from (ite_eq_left hpi).symm).trans_le
          (single_le_sum (f := fun j => D j s) (fun _ _ => hd ..) hi))
      · exact (le_of_not_gt hs').trans (sum_nonneg fun _ _ => hd ..)
    _ ≤ av a.mdl.plans w (fun s => ∑ i ∈ S, E i s) := by
      rw [av_sum,av_sum]
      exact sum_le_sum fun i hi => av_mark hcw (a.mdl.center_mem i)
        (fun j u _ => hn j u) (hw i) (hw' i hi) hw0
    _ ≤ av a.mdl.plans w (fun _ => 8*(a.p*h)*M) := by
      refine av_le hn' fun r hr => ?_
      unfold E W
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (a.shift_sum hf hc hm hh hs hr) hcw).trans_eq ?_
      unfold c
      field_simp
    _ = _ := av_const (weight_one hw) _

end Cfg
end
end SphMS.SpherePC
