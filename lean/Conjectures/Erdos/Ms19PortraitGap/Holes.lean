import Conjectures.Erdos.Ms19PortraitGap.Area

/-!
Area control near finitely many marked poles. The area swept out when
all radii are multiplied by k is at most (k²-1) t² times a fixed sum.
-/

noncomputable section
namespace Portrait.Area
open MeasureTheory Set Filter Topology Metric

variable {ι : Type} (x : ι → ℂ) (r : ι → ℝ)

def cut (R t : ℝ) : Set ℂ := {z | ‖z‖ ≤ R ∧ ∀ i, t * r i ≤ ‖z-x i‖}

lemma compact_cut (R t : ℝ) : IsCompact (cut x r R t) := by
  have cl : IsClosed {z : ℂ | ∀ i, t * r i ≤ ‖z-x i‖} := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  simpa only [cut, closedBall, dist_zero_right, ofPred_and] using
    (isCompact_closedBall (0 : ℂ) R).inter_right cl

lemma cut_mono {R B t u : ℝ} (hr : ∀ i, 0 < r i) (hb : R ≤ B) (hu : u ≤ t) :
    cut x r R t ⊆ cut x r B u :=
  fun _ h => ⟨h.1.trans hb, fun i =>
    (mul_le_mul_of_nonneg_right hu (hr i).le).trans (h.2 i)⟩

lemma cut_avoids {z : ℂ} {R t : ℝ} (hr : ∀ i, 0 < r i) (ht : 0 < t)
    (hz : z ∈ cut x r R t) (i : ι) : z ≠ x i := by
  intro e
  have hp := lt_of_lt_of_le (mul_pos ht (hr i)) (hz.2 i)
  simp [e] at hp

lemma integ_cut {Q : ℂ → ℝ} (hc : ∀ z, (∀ i, z ≠ x i) → ContinuousAt Q z)
    (hr : ∀ i, 0 < r i) (R : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn Q (cut x r R t) :=
  ContinuousOn.integrableOn_compact (compact_cut x r R t)
    fun z hz => (hc z (cut_avoids x r hr ht hz)).continuousWithinAt

lemma ball_real (a : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume.real (ball a r) = r^2 * Real.pi := by
  simp [Measure.real,Complex.volume_ball,ENNReal.toReal_ofReal hr]

variable [Fintype ι]

def weight (r : ι → ℝ) := ∑ i, r i ^ 2 * Real.pi

lemma rings {k t : ℝ} (hr : ∀ i, 0 < r i) (hk : 1 ≤ k) (ht : 0 < t) (R : ℝ) :
    volume.real (cut x r R t \ cut x r R (k*t)) ≤ (k^2-1) * t^2 * weight r := by
  let A := fun i => ball (x i) (k*t*r i) \ ball (x i) (t*r i)
  have kt : t ≤ k*t := le_mul_of_one_le_left ht.le hk
  have sub : cut x r R t \ cut x r R (k*t) ⊆ ⋃ i, A i := by
    rintro z ⟨hz,he⟩
    have : ¬ ∀ i, k*t*r i ≤ ‖z-x i‖ := fun h => he ⟨hz.1,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp this
    exact mem_iUnion.mpr ⟨i,by simpa [A,mem_ball,dist_eq_norm] using (And.intro (not_le.mp hi) (hz.2 i))⟩
  have fin : volume (⋃ i, A i) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (measure_iUnion_fintype_le volume A) ?_
    apply ENNReal.sum_lt_top.mpr
    exact fun i _ => (measure_mono sdiff_subset).trans_lt (measure_ball_lt_top)
  apply (measureReal_mono sub fin).trans
  apply (measureReal_iUnion_fintype_le A).trans
  unfold weight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have p := mul_pos ht (hr i)
  have b := mul_le_mul_of_nonneg_right kt (hr i).le
  dsimp only [A]
  rw [measureReal_sdiff (ball_subset_ball b) measurableSet_ball,ball_real _ (p.le.trans b),
    ball_real _ p.le]
  exact le_of_eq (by ring)

lemma lost_mass {Q : ℂ → ℝ} {k t M R : ℝ} (hr : ∀ i, 0 < r i)
    (hk : 1 ≤ k) (ht : 0 < t) (hM : 0 ≤ M) (hQ : ∀ z, 0 ≤ Q z)
    (hi : IntegrableOn Q (cut x r R t))
    (bound : ∀ z ∈ cut x r R t, Q z ≤ M / t^2) :
    (∫ z in cut x r R t, Q z) - (∫ z in cut x r R (k*t), Q z) ≤
      (k^2-1) * weight r * M := by
  have kt : t ≤ k*t := le_mul_of_one_le_left ht.le hk
  rw [← setIntegral_sdiff (compact_cut x r R (k*t)).measurableSet hi
    (cut_mono x r hr le_rfl kt)]
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs]
  have f : volume (cut x r R t \ cut x r R (k*t)) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt (compact_cut x r R t).measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const f
    (fun z hz => (Real.norm_of_nonneg (hQ z)).le.trans (bound z hz.1))).trans ?_
  have m := rings x r hr hk ht R
  calc
    _ ≤ (M / t^2) * ((k^2-1)*t^2*weight r) := by gcongr
    _ = _ := by field_simp

end Portrait.Area
end
