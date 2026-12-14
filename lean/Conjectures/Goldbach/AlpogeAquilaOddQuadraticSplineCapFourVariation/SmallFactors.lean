import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.Strata

section

noncomputable section

open Set MeasureTheory Finset
open scoped ENNReal

namespace AquilaSpline

variable {α : Type*} [MeasurableSpace α]

theorem slice_family {k : ℕ} {R : α → ℝ} (hR : Measurable R) {F : α → (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hF : Measurable (fun p : α × (Fin (k+1) → ℝ) ↦ F p.1 p.2)) :
    Measurable (fun a ↦ slice (R a) (F a)) := by
  let s := {p : α × (Fin k → ℝ) | p.2 ∈ simplex k (R p.1)}
  have hs : MeasurableSet s := by
    have he : s = (⋂ i : Fin k, {p : α × (Fin k → ℝ) | 0 < p.2 i}) ∩
        {p : α × (Fin k → ℝ) | ∑ i, p.2 i < R p.1} := by ext p; simp [s,simplex]
    rw [he]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i ↦ ?_) ?_
    · exact measurableSet_lt (measurable_const (a := (0:ℝ))) ((measurable_pi_apply i).comp
        (measurable_snd (α := α) (β := Fin k → ℝ)))
    · exact measurableSet_lt (by fun_prop) (hR.comp measurable_fst)
  let G := s.indicator (fun p : α × (Fin k → ℝ) ↦ F p.1 (coord (R p.1) p.2))
  have hm : Measurable G := (hF.comp (measurable_fst.prodMk ((coord_joint_measurable k).comp
    ((hR.comp measurable_fst).prodMk measurable_snd)))).indicator hs
  have he (a : α) : slice (R a) (F a) = ∫⁻ u, G (a,u) := by
    rw [slice, ← lintegral_indicator (simplex_measurable _ _)]
    rfl
  simpa only [he] using hm.lintegral_prod_right'

theorem rankMass_family {k : ℕ} {R : α → ℝ} (hR : Measurable R) {F : α → (Fin (k+1) → ℝ) → ℝ≥0∞}
    (hF : Measurable (fun p : α × (Fin (k+1) → ℝ) ↦ F p.1 p.2)) :
    Measurable (fun a ↦ rankMass (R a) (F a)) := by
  apply slice_family hR
  change Measurable (fun p : α × (Fin (k+1) → ℝ) ↦
    ENNReal.ofReal (1/((↑(k+1).factorial:ℝ)*∏ i, p.2 i))*F p.1 p.2)
  exact Measurable.mul (by fun_prop) hF

theorem diff_family (n : ℕ) {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ ↦ f p.1 p.2)) :
    Measurable (fun p : α × (Fin n → ℝ) ↦ diff (f p.1) p.2) := by
  have hj (J : Finset (Fin n)) : Measurable (fun p : α × (Fin n → ℝ) ↦ f p.1 (∑ j ∈ J, p.2 j)) :=
    hf.comp (measurable_fst.prodMk (Finset.measurable_fun_sum J
      (fun i _ ↦ (measurable_pi_apply i).comp measurable_snd)))
  unfold diff
  fun_prop

theorem floorMass_family (k : ℕ) {c R : α → ℝ} (hc : Measurable c) (hR : Measurable R)
    {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ ↦ f p.1 p.2)) :
    Measurable (fun x ↦ floorMass k (c x) (R x) (f x)) := by
  apply rankMass_family hR
  let s := {p : α × (Fin (k+1) → ℝ) | p.2 ∈ above (c p.1)}
  have hs : MeasurableSet s := by
    have he : s = ⋂ i, {p : α × (Fin (k+1) → ℝ) | c p.1 ≤ p.2 i} := by ext p; simp [s,above]
    rw [he]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_le (hc.comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
  change Measurable (s.indicator (fun p : α × (Fin (k+1) → ℝ) ↦ ENNReal.ofReal |diff (f p.1) p.2|))
  exact (ENNReal.measurable_ofReal.comp (diff_family _ hf).abs).indicator hs

theorem floorTotal_family {c R : α → ℝ} (hc : Measurable c) (hR : Measurable R)
    {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ ↦ f p.1 p.2)) :
    Measurable (fun x ↦ floorTotal (c x) (R x) (f x)) := Measurable.tsum (fun k ↦ floorMass_family k hc hR hf)

theorem step_family {f : α → ℝ → ℝ} (hf : Measurable (fun p : α × ℝ ↦ f p.1 p.2))
    {h : α → ℝ} (hh : Measurable h) : Measurable (fun p : α × ℝ ↦ stepDiff (h p.1) (f p.1) p.2) :=
  hf.sub (hf.comp (measurable_fst.prodMk (measurable_snd.add (hh.comp measurable_fst))))

end AquilaSpline

end
end

section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace AquilaSpline

theorem floorMass_zero_rank {c R : ℝ} (h : c ≤ R) (f : ℝ → ℝ) :
    floorMass 0 c R f = absMass 0 R f := by
  apply setLIntegral_congr_fun (simplex_measurable _ _)
  intro u _
  have hm : coord R u ∈ above c := by
    intro i
    obtain rfl : i = Fin.last 0 := Fin.ext (by have := i.isLt; simp at *)
    rw [coord, Fin.snoc_last]
    simpa using h
  simp only [divided, Set.indicator_of_mem hm]

theorem floorMass_step_lim (k : ℕ) (R c d : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    floorMass (k+1) c R f ≤ floorMass (k+1) d R f +
      ∫⁻ a in Ioo c d, ENNReal.ofReal a⁻¹ * floorMass k a (R-a) (stepDiff a f) := by
  apply (floorMass_raise k R c d hf).trans
  apply add_le_add_right
  rw [setLIntegral_indicator measurableSet_Ico, restrict_Ioo_eq_restrict_Ico (a := c) (b := d)]
  exact lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) (fun _ ↦ le_rfl)

theorem floorTotal_raise {R c d : ℝ} (hcd : c ≤ d) (hdR : d ≤ R) {f : ℝ → ℝ} (hf : Measurable f) :
    floorTotal c R f ≤ floorTotal d R f +
      ∫⁻ a in Ioo c d, ENNReal.ofReal a⁻¹ * floorTotal a (R-a) (stepDiff a f) := by
  let K := fun (k : ℕ) a ↦ ENNReal.ofReal a⁻¹ * floorMass k a (R-a) (stepDiff a f)
  have hm (k : ℕ) : Measurable (K k) := by
    exact (ENNReal.measurable_ofReal.comp measurable_inv).mul (floorMass_family _ measurable_id
      (measurable_const.sub measurable_id) (step_family (f := fun _ : ℝ ↦ f) (hf.comp measurable_snd) measurable_id))
  have he : (∑' k, ∫⁻ a in Ioo c d, K k a) =
      ∫⁻ a in Ioo c d, ENNReal.ofReal a⁻¹*floorTotal a (R-a) (stepDiff a f) := by
    rw [← lintegral_tsum (fun k ↦ (hm k).aemeasurable)]
    exact lintegral_congr (fun _ ↦ ENNReal.tsum_mul_left)
  have h₀ : floorMass 0 c R f = floorMass 0 d R f :=
    (floorMass_zero_rank (hcd.trans hdR) f).trans (floorMass_zero_rank hdR f).symm
  have hh := tsum_le_tsum (fun k ↦ floorMass_step_lim k R c d hf)
  change (∑' k, floorMass (k+1) c R f) ≤ ∑' k, (floorMass (k+1) d R f + ∫⁻ a in Ioo c d, K k a) at hh
  rw [tsum_add,he] at hh
  change (∑' k, floorMass k c R f) ≤ (∑' k, floorMass k d R f) + _
  rw [tsum_eq_zero_add' (f := fun k ↦ floorMass k c R f) CompleteLattice.summable,
    tsum_eq_zero_add' (f := fun k ↦ floorMass k d R f) CompleteLattice.summable,h₀,add_assoc]
  exact add_le_add_right hh _

theorem switch_small_integrals {W : ℝ} {F : ℝ → ℝ → ℝ≥0∞}
    (hF : Measurable (fun p : ℝ × ℝ ↦ F p.1 p.2)) :
    (∫⁻ v in Ioo 0 W, ∫⁻ w in Ioo v W, F v w) =
      ∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, F v w := by
  let s := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < W}
  have hs : MeasurableSet s := (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter (measurableSet_lt measurable_snd (measurable_const (a := W))))
  let G := s.indicator (fun p : ℝ × ℝ ↦ F p.1 p.2)
  have hg : Measurable G := hF.indicator hs
  have h₁ : (∫⁻ v in Ioo 0 W, ∫⁻ w in Ioo v W, F v w) = ∫⁻ v, ∫⁻ w, G (v,w) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro v
    by_cases hv : v ∈ Ioo 0 W
    · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ Ioo v W
      · simp only [G,Set.indicator_of_mem hw,Set.indicator_of_mem (show (v,w) ∈ s from ⟨hv.1,hw⟩)]
      · simp only [G,Set.indicator_of_notMem hw,Set.indicator_of_notMem (show (v,w) ∉ s from fun h ↦ hw h.2)]
    · rw [Set.indicator_of_notMem hv]
      have hs' (w : ℝ) : (v,w) ∉ s := fun h ↦ hv ⟨h.1,h.2.1.trans h.2.2⟩
      simp [G,hs']
  have h₂ : (∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, F v w) = ∫⁻ w, ∫⁻ v, G (v,w) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ Ioo 0 W
    · rw [Set.indicator_of_mem hw, ← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ Ioo 0 w
      · simp only [G,Set.indicator_of_mem hv,Set.indicator_of_mem (show (v,w) ∈ s from ⟨hv.1,hv.2,hw.2⟩)]
      · simp only [G,Set.indicator_of_notMem hv,Set.indicator_of_notMem (show (v,w) ∉ s from fun h ↦ hv ⟨h.1,h.2.1⟩)]
    · rw [Set.indicator_of_notMem hw]
      have hs' (v : ℝ) : (v,w) ∉ s := fun h ↦ hw ⟨h.1.trans h.2.1,h.2.2⟩
      simp [G,hs']
  rw [h₁,h₂]
  exact lintegral_lintegral_swap hg.aemeasurable

theorem floorTotal_two_small {W : ℝ} (hW : 0 ≤ W) (hw : 2*W ≤ 1) {f : ℝ → ℝ} (hf : Measurable f) :
    floorTotal 0 1 f ≤ floorTotal W 1 f +
      (∫⁻ v in Ioo 0 W, ENNReal.ofReal v⁻¹*floorTotal W (1-v) (stepDiff v f)) +
      ∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, ENNReal.ofReal v⁻¹*ENNReal.ofReal w⁻¹*
        floorTotal w (1-v-w) (stepDiff w (stepDiff v f)) := by
  let L := fun v ↦ ENNReal.ofReal v⁻¹*floorTotal W (1-v) (stepDiff v f)
  let H := fun v w ↦ ENNReal.ofReal v⁻¹*ENNReal.ofReal w⁻¹*floorTotal w (1-v-w) (stepDiff w (stepDiff v f))
  have hL : Measurable L := (ENNReal.measurable_ofReal.comp measurable_inv).mul
    (floorTotal_family measurable_const (measurable_const.sub measurable_id)
      (step_family (f := fun _ : ℝ ↦ f) (hf.comp measurable_snd) measurable_id))
  have hH : Measurable (fun p : ℝ × ℝ ↦ H p.1 p.2) := by
    dsimp only [H]
    refine Measurable.mul ((ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_fst)).mul
      (ENNReal.measurable_ofReal.comp (measurable_inv.comp measurable_snd))) ?_
    exact floorTotal_family measurable_snd ((measurable_const.sub measurable_fst).sub measurable_snd)
      (step_family (f := fun z : ℝ × ℝ ↦ stepDiff z.1 f) (step_family (f := fun _ : ℝ × ℝ ↦ f) (hf.comp measurable_snd) measurable_fst) measurable_snd)
  apply (floorTotal_raise hW (by linarith) hf).trans
  rw [add_assoc]
  apply add_le_add_right
  change _ ≤ (∫⁻ v in Ioo 0 W, L v)+ ∫⁻ w in Ioo 0 W, ∫⁻ v in Ioo 0 w, H v w
  rw [← switch_small_integrals hH,← lintegral_add_left hL]
  apply setLIntegral_mono' measurableSet_Ioo
  intro v hv
  have h := floorTotal_raise hv.2.le (by linarith [hv.2] : W ≤ 1-v)
    (f := stepDiff v f) (hf.sub (hf.comp (measurable_id.add measurable_const)))
  have hh := mul_le_mul_right h (ENNReal.ofReal v⁻¹)
  rw [mul_add, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hh
  simpa only [L,H,mul_assoc] using hh

end AquilaSpline

end
end
