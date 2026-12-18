import Conjectures.Goldbach.BuchstabD1a1717GrhThreshold.OccCore

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs contributors, PortWangRefinedOccupationAsymptoticUpperPremise/VolumeBasic.lean.
The last cut has moved to one third.
-/

/-! Measurability and null boundary of the region in the logarithmic coordinates. -/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace OC

variable {d : ℕ} {g : Fin (d+1) → ℕ}

theorem continuous_lastExp : Continuous (lastExp (d:=d)) := by
  unfold lastExp
  fun_prop

theorem measurable_density : Measurable (density (d:=d)) := by
  unfold density lastExp
  fun_prop

theorem measurableSet_region (g : Fin (d+1) → ℕ) : MeasurableSet (region g) := by
  have h : region g =
      (⋂ i : Fin d, (fun t : Fin d → ℝ => t i) ⁻¹' band (g i.castSucc)) ∩
        lastExp ⁻¹' band (g (Fin.last d)) := by
    ext t
    simp [region]
  rw [h]
  exact (MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)).inter
    (measurableSet_Ico.preimage continuous_lastExp.measurable)

theorem volume_lastExp_eq_zero (hd : 0 < d) (x : ℝ) :
    volume {t : Fin d → ℝ | lastExp t = x} = 0 := by
  let V : AffineSubspace ℝ (Fin d → ℝ) :=
    { carrier := {t | lastExp t = x}
      smul_vsub_vadd_mem' := by
        intro a u v w hu hv hw
        simp only [Set.mem_ofPred_eq, lastExp, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
          Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, Finset.sum_sub_distrib] at hu hv hw ⊢
        linear_combination a * hu - a * hv + hw }
  refine Measure.addHaar_affineSubspace volume V fun h => ?_
  have hz : (0 : Fin d → ℝ) ∈ V := by rw [h]; trivial
  have ho : (fun _ => (1:ℝ)) ∈ V := by rw [h]; trivial
  change lastExp (0 : Fin d → ℝ) = x at hz
  change lastExp (fun _ : Fin d => 1) = x at ho
  simp [lastExp] at hz ho
  have : 0 < (d:ℝ) := by exact_mod_cast hd
  linarith

theorem ae_ne_lastExp (hd : 0 < d) (x : ℝ) :
    ∀ᵐ t : Fin d → ℝ, lastExp t ≠ x :=
  compl_mem_ae_iff.mpr (volume_lastExp_eq_zero hd x)

theorem ae_ne_coord (i : Fin d) (x : ℝ) :
    ∀ᵐ t : Fin d → ℝ, t i ≠ x := by
  exact Measure.ae_eval_ne (α:=fun _ : Fin d => ℝ) (fun _ => volume) i x

theorem edge_bounds {j : ℕ} (hj : j ≤ 4) :
    0.09 ≤ edge j ∧ edge j < edge (j+1) ∧ edge (j+1) ≤ 1 := by
  interval_cases j <;> norm_num [edge,endpoints]

theorem band_bounds {j : ℕ} {x : ℝ} (hj : j ≤ 4) (hx : x ∈ band j) :
    0.09 ≤ x ∧ x ≤ 1 :=
  ⟨(edge_bounds hj).1.trans hx.1, hx.2.le.trans (edge_bounds hj).2.2⟩

theorem region_coord_bounds (hg : ∀ i, g i ≤ 4) {t : Fin d → ℝ} (ht : t ∈ region g)
    (i : Fin d) : 0.09 ≤ t i ∧ t i < 1 :=
  ⟨(band_bounds (hg i.castSucc) (ht.1 i)).1, (ht.1 i).2.trans_le (edge_bounds (hg i.castSucc)).2.2⟩

theorem region_subset_unit (hg : ∀ i, g i ≤ 4) :
    region g ⊆ Set.Icc (fun _ => 0) (fun _ => 1) := by
  intro t ht
  exact ⟨fun i => (by norm_num : (0:ℝ) ≤ 0.09).trans (region_coord_bounds hg ht i).1,
    fun i => (region_coord_bounds hg ht i).2.le⟩

theorem density_pos (hg : ∀ i, g i ≤ 4) {t : Fin d → ℝ} (ht : t ∈ region g) :
    0 < density t := by
  have hp (i : Fin d) : 0 < t i :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.09) (region_coord_bounds hg ht i).1
  have hf : 0 < lastExp t :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.09) (band_bounds (hg (Fin.last d)) ht.2).1
  exact mul_pos (Finset.prod_pos fun i _ => one_div_pos.mpr (hp i)) (one_div_pos.mpr hf)

theorem mass_nonneg (hg : ∀ i, g i ≤ 4) : 0 ≤ mass g :=
  setIntegral_nonneg (measurableSet_region g) fun _ ht => (density_pos hg ht).le

theorem weight_bound {t : Fin d → ℝ} {r : ℝ} (ht : ∀ i, 0.08 ≤ t i) (hr : 0.08 ≤ r) :
    ‖(∏ i, 1 / t i) * (1 / r)‖ ≤ (13 : ℝ) ^ (d+1) := by
  have h (y : ℝ) (hy : 0.08 ≤ y) : 0 ≤ 1 / y ∧ 1 / y ≤ 13 := by
    have hy' : 0 < y := by linarith
    exact ⟨(one_div_pos.mpr hy').le, (div_le_iff₀ hy').mpr (by linarith)⟩
  have hprod : (∏ i, 1 / t i) ≤ ∏ _i : Fin d, (13:ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => (h _ (ht i)).1) (fun i _ => (h _ (ht i)).2)
  have h0 : 0 ≤ ∏ i, 1 / t i := Finset.prod_nonneg fun i _ => (h _ (ht i)).1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [Real.norm_of_nonneg (mul_nonneg h0 (h _ hr).1), pow_succ]
  exact mul_le_mul hprod (h _ hr).2 (h _ hr).1 (by positivity)

theorem density_bound (hg : ∀ i, g i ≤ 4) {t : Fin d → ℝ} (ht : t ∈ region g) :
    ‖density t‖ ≤ (13 : ℝ) ^ (d+1) := by
  have h : (0.08:ℝ) ≤ 0.09 := by norm_num
  exact weight_bound (fun i => h.trans (region_coord_bounds hg ht i).1)
    (h.trans (band_bounds (hg (Fin.last d)) ht.2).1)

theorem integrableOn_density (hg : ∀ i, g i ≤ 4) : IntegrableOn density (region g) := by
  have hv : volume (region g) ≠ ⊤ :=
    ((measure_mono (region_subset_unit hg)).trans_lt measure_Icc_lt_top).ne
  exact (integrableOn_const (C:=(13:ℝ)^(d+1)) hv).mono' measurable_density.aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_region g)).mono fun _ ht => density_bound hg ht)

theorem continuousAt_density (hg : ∀ i, g i ≤ 4) {t : Fin d → ℝ} (ht : t ∈ region g) :
    ContinuousAt density t := by
  have hp (i : Fin d) : t i ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.09).trans_le (region_coord_bounds hg ht i).1).ne'
  have hf : lastExp t ≠ 0 :=
    ((by norm_num : (0:ℝ) < 0.09).trans_le (band_bounds (hg (Fin.last d)) ht.2).1).ne'
  unfold density
  refine ContinuousAt.mul ?_ (continuousAt_const.div continuous_lastExp.continuousAt hf)
  exact tendsto_finsetProd (f := fun i (x : Fin d → ℝ) => 1 / x i) (a := fun i => 1 / t i) Finset.univ fun i _ =>
    tendsto_const_nhds.div (continuous_apply i).continuousAt (hp i)

end OC
end
