import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BCRecurrence
open MeasureTheory Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace MarkerConst
variable {j k : ℕ}

def join (j k : ℕ) : ((Fin j → ℝ) × (Fin k → ℝ)) ≃ᵐ (Fin (j+k) → ℝ) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin j ⊕ Fin k => ℝ)).symm.trans
    (MeasurableEquiv.arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ))

lemma join_mp (j k : ℕ) : MeasurePreserving (join j k) :=
  (volume_preserving_arrowCongr' finSumFinEquiv (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin j ⊕ Fin k => ℝ))

lemma join_left (p : Fin j → ℝ) (q : Fin k → ℝ) (i : Fin j) :
    join j k (p,q) (Fin.castAdd k i) = p i := by
  change Sum.elim p q (finSumFinEquiv.symm (Fin.castAdd k i)) = p i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma join_right (p : Fin j → ℝ) (q : Fin k → ℝ) (i : Fin k) :
    join j k (p,q) (Fin.natAdd j i) = q i := by
  change Sum.elim p q (finSumFinEquiv.symm (Fin.natAdd j i)) = q i
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma mass_join (p : Fin j → ℝ) (q : Fin k → ℝ) :
    mass (join j k (p,q)) = mass p * mass q := by
  unfold mass
  rw [Fin.prod_univ_add]
  simp only [join_left,join_right]

lemma total_join (p : Fin j → ℝ) (q : Fin k → ℝ) :
    totalVar (join j k (p,q)) = totalVar p + totalVar q := by
  unfold totalVar
  rw [Fin.sum_univ_add]
  simp only [join_left,join_right]

def takeSum (j k : ℕ) (w : Fin (j+k) → ℝ) := ∑ i : Fin j, w (Fin.castAdd k i)
def segment (j k : ℕ) (b : ℝ) (w : Fin (j+k) → ℝ) :=
  mass w * (if takeSum j k w ≤ b then rho (1-totalVar w) else 0)
def outer (k : ℕ) (b s : ℝ) := if s ≤ b then kernel k (1-s) else 0

lemma segment_int (j k : ℕ) (b : ℝ) : Integrable (segment j k b) := by
  have ht : Measurable (takeSum j k) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply _)
  apply product_int ((rho_meas.comp (measurable_const.sub sum_meas)).ite
    (measurableSet_le ht measurable_const) measurable_const) (C:=ν⁻¹)
  intro w
  split
  · exact rho_abs _
  rw [abs_zero]
  exact inv_nonneg.mpr nu_pos.le

lemma split (j k : ℕ) (b : ℝ) :
    (∫ w, segment j k b w) =
      ∫ p : Fin j → ℝ, mass p * outer k b (totalVar p) := by
  have h := join_mp j k
  rw [← h.integral_comp' (segment j k b)]
  have hh := h.integrable_comp_of_integrable (segment_int j k b)
  apply (integral_prod _ hh).trans
  apply integral_congr_ae
  filter_upwards with p
  have he (q : Fin k → ℝ) : takeSum j k (join j k (p,q)) = totalVar p := by
    simp [takeSum,totalVar,join_left]
  simp only [Function.comp_apply,segment,mass_join,he,total_join,outer]
  by_cases hpb : totalVar p ≤ b
  · simp only [hpb,ite_true,kernel,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with q
    rw [←sub_sub,mul_assoc]
  simp [hpb]

lemma regroup (j k : ℕ) (b : ℝ) :
    (∫ w, segment (j+1) k b w) =
      ∫ s, kernel j s * outer k b s := by
  have hi : Integrable (outer k b) := by
    have hh := (volume : Measure ℝ).measurePreserving_sub_left 1 |>.integrable_comp_of_integrable
      (kernel_integrable k)
    have he : outer k b = (Set.Iic b).indicator (fun s => kernel k (1-s)) := by
      funext s
      by_cases hs : s ≤ b <;> simp [outer, Set.indicator, hs]
    rw [he]
    exact hh.indicator measurableSet_Iic
  have hm : Measurable (outer k b) :=
    ((kernel_meas k).comp (measurable_const.sub measurable_id)).ite (measurableSet_le measurable_id measurable_const) measurable_const
  have hb : ∀ s, |outer k b s| ≤ bound k := by
    intro s
    unfold outer
    split
    · exact kernel_bound _ _
    rw [abs_zero]
    exact (abs_nonneg _).trans (kernel_bound _ 0)
  rw [split]
  exact push j hi hm hb

end MarkerConst
end
