import Conjectures.Goldbach.Ogp12SieveShift.SsSFSeven
import Conjectures.Goldbach.Ogp12SieveShift.SsRough

namespace Conjectures.Goldbach.Ogp12SieveShift_aux

open Finset Filter Topology Ogp12ErdosTotal_aux
noncomputable section

open GaussianChen

lemma ssChoose : ∃ θ : ℝ, 0.124 ≤ θ ∧ θ < 1/8 ∧
    0.99949 ≤ sievef (θ*56) ∧ ∀ t ∈ Set.Icc (1/56:ℝ) 0.102,
      sieveF ((θ-t)*56) ≤ sieveF ((1/8-t)*56) + 0.00001 := by
  have hf := sievef_continuousOn.mono (show Set.Icc (1:ℝ) 7 ⊆ Set.Ici 1 from fun _ hx => hx.1)
  have hF := sieveF_continuousOn.mono (show Set.Icc (1:ℝ) 7 ⊆ Set.Ici 1 from fun _ hx => hx.1)
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) 0.00001 (by norm_num)
  obtain ⟨γ,hγ,hg⟩ := Metric.uniformContinuousOn_iff_le.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hF) 0.00001 (by norm_num)
  simp_rw [Real.dist_eq] at hd hg
  let w := min 0.01 (min δ γ)
  let θ := (7-w)/56
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 0.01 := min_le_left _ _
  have hd' : w ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hg' : w ≤ γ := (min_le_right _ _).trans (min_le_right _ _)
  have hθ : 0.124 ≤ θ := by unfold θ; linarith
  have hθ' : θ < 1/8 := by unfold θ; linarith
  have hdiff : θ * 56 = 7-w := by unfold θ; ring
  refine ⟨θ,hθ,hθ',?_,?_⟩
  · have h := hd 7 ⟨by norm_num,le_rfl⟩ (θ*56) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [ss_sievef_seven,(abs_le.mp h).2]
  · intro t ht
    obtain ⟨ht1,ht2⟩ := ht
    have h := hg ((θ-t)*56) ⟨by linarith,by linarith⟩ ((1/8-t)*56) ⟨by linarith,by linarith⟩
      (abs_le.mpr ⟨by linarith,by linarith⟩)
    linarith only [(abs_le.mp h).2]

lemma ssLogRatio {X : ℕ} (hx : 1 < X) {θ : ℝ} :
    Real.log ((X:ℝ)^θ) / Real.log (ssZ X) = θ * 56 := by
  have h0 : 0 < (X:ℝ) := by positivity
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [ssZ, Real.log_rpow h0, Real.log_rpow h0]
  field_simp

lemma ssLogRatioQ {X q : ℕ} (hx : 1 < X) (hq : q.Prime) {θ : ℝ} :
    Real.log ((X:ℝ)^θ / q) / Real.log (ssZ X) = (θ - ssT X q) * 56 := by
  have h0 : 0 < (X:ℝ) := by positivity
  have h1 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq.pos
  have hl : 0 < Real.log X := Real.log_pos (Nat.one_lt_cast.mpr hx)
  rw [ssZ,Real.log_div (by positivity) h1.ne', Real.log_rpow h0, Real.log_rpow h0, ssT]
  field_simp
  <;> ring

lemma ssLevelQ {X q : ℕ} (hx : 1 < X) {θ : ℝ} (ht : 0.124 ≤ θ)
    (hq : q ∈ ssBlock X (1/56) 0.102) :
    ssZ X ≤ (X:ℝ)^θ / q := by
  obtain ⟨hp,_,hu⟩ := ssBlock_mem.mp hq
  have hx0 : 0 < (X:ℝ) := by positivity
  have hx1 : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr hx.le
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos : 0 < (q:ℝ))]
  refine (mul_le_mul_of_nonneg_left hu.le (by unfold ssZ; positivity)).trans ?_
  rw [ssZ, ← Real.rpow_add hx0]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)

lemma ssLevelTiny (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ X : ℕ in atTop, ∀ D : ℝ, ssZ X ≤ D →
    C * (Real.log D)^(-(1/10:ℝ)) * sieveHPlus (Real.log D / Real.log (ssZ X)) ≤ 0.00001 ∧
    C * (Real.log D)^(-(1/10:ℝ)) * sieveHMinus (Real.log D / Real.log (ssZ X)) ≤ 0.00001 := by
  have hC : 0 < C := by linarith
  have hg (v : ℝ) : ∀ᶠ X : ℕ in atTop,
      C * (Real.log (ssZ X))^(-(1/10:ℝ)) * v < 0.00001 := by
    have ht := (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/10)).comp
      (Real.tendsto_log_atTop.comp ssZ_top)).const_mul C).mul_const v
    rw [mul_zero,zero_mul] at ht
    exact (tendsto_order.mp ht).2 _ (by norm_num)
  filter_upwards [hg (sieveHPlus 1),hg (sieveHMinus 1),ssZ_top.eventually (eventually_gt_atTop 1)]
    with X hp hm hz
  intro D hd
  have h1 := Real.log_pos hz
  have h2 := Real.log_le_log (by linarith) hd
  have h3 := h1.trans_le h2
  have hs : 1 ≤ Real.log D / Real.log (ssZ X) := (one_le_div h1).mpr h2
  have h4 : (Real.log D)^(-(1/10:ℝ)) ≤ (Real.log (ssZ X))^(-(1/10:ℝ)) := by
    rw [Real.rpow_neg h3.le, Real.rpow_neg h1.le]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow h1.le h2 (by norm_num))
  constructor
  · refine le_trans ?_ hp.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le)
      (sieveHPlus_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs)
        (sieveHPlus_pos hs).le (by positivity)
  · refine le_trans ?_ hm.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC.le)
      (sieveHMinus_antitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs)
        (sieveHMinus_pos _).le (by positivity)

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
