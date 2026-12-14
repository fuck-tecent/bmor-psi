import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDotDef
import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomMeasure

/-!
A test on a coordinate box is bounded on a matrix box. Unlike coordinate
bounds, matrix bounds are preserved by translation across the chart.
-/

noncomputable section
namespace Dwork.Tau.Mean.Geom
open MeasureTheory

theorem seed_support {T : ℝ} (hT : 0 < T) {β : Beta} (hβ : GoodBeta β)
    {φ : ℝ → ℂ} {w : Point} (hw : seed T φ β w ≠ 0) :
    Real.sqrt T / 8 ≤ w.1 ∧ w.1 ≤ 8 * Real.sqrt T ∧ |w.2.1| ≤ 1000 ∧
    0 ≤ w.2.2 ∧ w.2.2 < 1 := by
  unfold seed at hw
  split_ifs at hw with hx
  · obtain ⟨hu, hu', hy⟩ := hβ.support _ (right_ne_zero_of_mul hw)
    change 1 / 8 ≤ w.1 / Real.sqrt T at hu
    change w.1 / Real.sqrt T ≤ 8 at hu'
    have ht := Real.sqrt_pos.mpr hT
    exact ⟨by linarith [(le_div_iff₀ ht).mp hu], (div_le_iff₀ ht).mp hu', hy, hx⟩
  · contradiction

theorem norm_seed_le {β : Beta} (hβ : GoodBeta β) (T : ℝ) (φ : ℝ → ℂ) (w : Point) :
    ‖seed T φ β w‖ ≤ ‖φ w.2.2‖ := by
  unfold seed
  split
  · rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hβ.bound _)
  · rw [norm_zero]
    exact norm_nonneg _

theorem chartTest_seed {T : ℝ} (hT : 0 < T) {β : Beta} (hβ : GoodBeta β)
    {φ : ℝ → ℂ} (hφ : Measurable φ) (hbound : ∃ B : ℝ, ∀ x, ‖φ x‖ ≤ B) :
    ChartTest (seed T φ β) := by
  constructor
  · apply Measurable.stronglyMeasurable
    unfold seed
    apply Measurable.ite _ _ measurable_const
    · exact (measurableSet_le (measurable_const (a := (0 : ℝ))) (show Measurable (fun w : Point => w.2.2) by fun_prop)).inter
        (measurableSet_lt (show Measurable (fun w : Point => w.2.2) by fun_prop) (measurable_const (a := (1 : ℝ))))
    · exact Measurable.mul (hφ.comp (show Measurable (fun w : Point => w.2.2) by fun_prop))
        (hβ.measurable.comp
          (show Measurable (fun w : Point => (w.1 / Real.sqrt T, w.2.1)) by fun_prop))
  · obtain ⟨B,hB⟩ := hbound
    let C := max 1000 (max B (max (8 * Real.sqrt T) (8 / Real.sqrt T)))
    have hc : 1000 ≤ C := le_max_left _ _
    have hc' : max B (max (8 * Real.sqrt T) (8 / Real.sqrt T)) ≤ C := le_max_right _ _
    have hcB := (le_max_left _ _).trans hc'
    have hcU := max_le_iff.mp ((le_max_right _ _).trans hc')
    have ht := Real.sqrt_pos.mpr hT
    refine ⟨C, by linarith, fun w hw => ?_⟩
    obtain ⟨hu,hu',hy,hx,hx'⟩ := seed_support hT hβ hw
    rw [abs_of_nonneg (show 0 ≤ w.1 by linarith), abs_of_nonneg hx]
    refine ⟨(norm_seed_le hβ _ _ _).trans ((hB _).trans hcB), ?_, hu'.trans hcU.1,
      hy.trans hc, by linarith⟩
    apply le_trans _ hu
    rw [div_le_iff₀ (show 0 < C by linarith)]
    linarith [(div_le_iff₀ ht).mp hcU.2]

structure MatTest (F : Point → ℂ) : Prop where
  measurable : StronglyMeasurable F
  finite : μ (Function.support F) ≠ ⊤
  bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Point, F w ≠ 0 →
    ‖F w‖ ≤ C ∧ w.1 ≠ 0 ∧ ∀ i j : Fin 2, |pointMat w i j| ≤ C

variable {F G : Point → ℂ}

theorem ChartTest.mat (hF : ChartTest F) : MatTest F := by
  obtain ⟨C,hC,hs⟩ := hF.bounds
  have hc : 0 < C := by linarith
  refine ⟨hF.measurable, measure_ne_top_of_subset ?_ (μ_box_ne_top C), ?_⟩
  · intro w hw
    exact (hs w hw).2.2
  · have h2 : C ≤ C * C := le_mul_of_one_le_right hc.le hC
    have h3 : C * C ≤ C * C * C := le_mul_of_one_le_right (by positivity) hC
    let A := C * C * C + C
    have ha : C * C ≤ A := h3.trans (le_add_of_nonneg_right hc.le)
    refine ⟨A, hC.trans (h2.trans ha), fun w hw => ?_⟩
    obtain ⟨hf,hu,hu',hy,hx⟩ := hs w hw
    have hp : 0 < |w.1| := lt_of_lt_of_le (by positivity) hu
    have hinv : |1 / w.1| ≤ C := by
      rw [abs_div, abs_one, div_le_iff₀ hp, mul_comm]
      exact (div_le_iff₀ hc).mp hu
    have hxu : |w.2.2 * w.1| ≤ C * C := by rw [abs_mul]; gcongr
    have huy : |w.1 * w.2.1| ≤ C * C := by rw [abs_mul]; gcongr
    have hxuy : |w.2.2 * w.1 * w.2.1| ≤ C * C * C := by rw [abs_mul]; gcongr
    refine ⟨hf.trans (h2.trans ha), abs_pos.mp hp, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact hxu.trans ha
    · exact (abs_sub _ _).trans (add_le_add hxuy hinv)
    · exact hu'.trans (h2.trans ha)
    · exact huy.trans ha

theorem MatTest.uniform (hF : MatTest F) : ∃ B : ℝ, 1 ≤ B ∧ ∀ w, ‖F w‖ ≤ B := by
  obtain ⟨C,hC,hs⟩ := hF.bounds
  refine ⟨C,hC,fun w => ?_⟩
  by_cases hw : F w = 0
  · rw [hw, norm_zero]
    linarith
  · exact (hs w hw).1

theorem MatTest.integrable (hF : MatTest F) : Integrable F μ := by
  obtain ⟨B,_,hB⟩ := hF.uniform
  have hm := measurableSet_support hF.measurable.measurable
  have hi : Integrable ((Function.support F).indicator (fun _ => B)) μ :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hF.finite)
  refine hi.mono' hF.measurable.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  by_cases hw : w ∈ Function.support F
  · rw [Set.indicator_of_mem hw]
    exact hB w
  · rw [Set.indicator_of_notMem hw, not_not.mp hw, norm_zero]

theorem mat_two_bound {A B : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (ha : ∀ i j, |A i j| ≤ a) (hb : ∀ i j, |B i j| ≤ b) (i j : Fin 2) :
    |(A * B) i j| ≤ 2 * (a * b) := by
  have h k : |A i k * B k j| ≤ a * b := by
    rw [abs_mul]
    exact mul_le_mul (ha i k) (hb k j) (abs_nonneg _) ((abs_nonneg _).trans (ha i k))
  rw [Matrix.mul_apply, Fin.sum_univ_two, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (h 0) (h 1))

theorem MatTest.translate (hF : MatTest F) (g : SL) : MatTest (F ∘ act g) := by
  obtain ⟨C,hC,hf⟩ := hF.bounds
  obtain ⟨A,hA⟩ := Set.finite_range (fun t : Fin 2 × Fin 2 => |g⁻¹ t.1 t.2|) |>.bddAbove
  refine ⟨hF.measurable.comp_measurable (measurable_act _), ?_, ?_⟩
  · change μ (act g ⁻¹' Function.support F) ≠ ⊤
    rw [(measurePreserving_act g).measure_preimage
      (measurableSet_support hF.measurable.measurable).nullMeasurableSet]
    exact hF.finite
  · refine ⟨max C (2 * (A * C)), hC.trans (le_max_left _ _), fun w hw => ?_⟩
    obtain ⟨h,hg,hb⟩ := hf (act g w) hw
    have hu : w.1 ≠ 0 := right_ne_zero_of_mul hg
    refine ⟨h.trans (le_max_left _ _),hu,fun i j => ?_⟩
    have he : ((g⁻¹ : SL) : Matrix (Fin 2) (Fin 2) ℝ) * pointMat (act g w) = pointMat w := by
      rw [← act_image g w hu hg, ← Matrix.mul_assoc,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_mul]
    rw [← he]
    apply le_trans _ (le_max_right _ _)
    exact mat_two_bound (fun u v => hA ⟨(u,v),rfl⟩) hb i j

end Dwork.Tau.Mean.Geom
