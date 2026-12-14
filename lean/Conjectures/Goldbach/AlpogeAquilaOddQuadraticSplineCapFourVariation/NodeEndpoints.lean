import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeIndices
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeEnvelope

noncomputable section

namespace AquilaSpline
namespace NodeCert

open Fit KernelCert

theorem tickShift_position (t : ℤ) : tickShift t = position t := by norm_num [tickShift,position,latticeP,posUnit]

theorem tickDifferences_node (u : RealL2) (s v : ℤ) {m : ℕ} (hm : m ≤ 2) :
    tickDifferences u s v m = nodeField s v m u := by
  interval_cases m <;> simp [tickDifferences,nodeField,tickShift_position]

theorem sampleTick_bound {q : ℕ} (hq : q=1 ∨ q=5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (m : ℕ) (spec : Bool) : ‖rawNormVector q l s v m spec‖ ≤ tickValue (sampleTick q l s v m spec) :=
  value_le_rootTick (norm_nonneg _) (rawNormDen_pos _ _) (rawNorm_sq hq hl h16 s v m spec)

theorem sample_B2_projected {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) :
    ‖projected (position l) B2vec‖ ≤ tickValue (sampleTick 1 l 0 0 3 true) := by
  simpa only [rawNormVector,tickDifferences,gramProfile,tickShift_position,show ¬(1:ℕ)=5 by decide,
    or_true,ite_true,ite_false] using sampleTick_bound (q := 1) (Or.inl rfl) hl h16 0 0 3 true

theorem fieldTick_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (h16 : 16 ∣ l) {m : ℕ} (hm : m ≤ 2) (hmiss : 1-retained ≤ 26834/1000000) :
    nodeSize (position l) (position h) (nodeField s v m Bvec) ≤ tickValue (fieldTick l h s v m) := by
  have h₁ := sampleTick_bound (q := 5) (Or.inr rfl) hl h16 s v m false
  have h₂ := sampleTick_bound (q := 1) (Or.inl rfl) hl h16 s v m false
  have h₃ := sampleTick_bound (q := 5) (Or.inr rfl) hl h16 s v m true
  simp only [rawNormVector,gramProfile,show ¬(1:ℕ)=5 by decide,ite_true,ite_false,Bool.false_eq_true,
    tickDifferences_node _ _ _ hm,tickShift_position] at h₁ h₂ h₃
  exact sizeTick_bound hl hh hs hv _ _ _ _ _ hmiss h₁ h₂ h₃ (fun _ ↦ curvatureTick_spectral hl _ hmiss
    (sample_B2_projected hl h16))

theorem calcNone_bound (hmiss : 1-retained ≤ 26834/1000000) : nodeSize 5 5 Bvec ≤ rowValue calcNone := by
  have H := fieldTick_bound (l := wide) (h := wide) (s := wide) (v := 0) (by decide) (by decide)
    (by decide) (by decide) (by decide) (m := 0) (by decide) hmiss
  simp only [nodeField,show ¬(0:ℕ)=1 by decide,show ¬(0:ℕ)=2 by decide,ite_false,wide_position] at H
  exact H.trans (displayTick_bound _)

theorem calcOne_bound (hmiss : 1-retained ≤ 26834/1000000) : oneNodes 31 5 ≤ rowValue calcOne := by
  apply hatTick_bound (fun j ↦ fieldTick wide wide wide (sampleV wide j) 1)
  intro j _
  have H := fieldTick_bound (l := wide) (h := wide) (s := wide) (v := sampleV wide j) (by decide) (by decide)
    (by decide) (sampleV_nonneg (by decide) _) (by decide) (m := 1) (by decide) hmiss
  simpa only [nodeField,ite_true,sampleV_position (by decide : (32:ℤ) ∣ wide),wide_position,
    show (31:ℝ)+1=32 by norm_num,Nat.cast_ofNat] using H

theorem sideTick_bound {l h s : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (hs : 0 ≤ s) (h16 : 16 ∣ l) (h32 : 32 ∣ s)
    (hmiss : 1-retained ≤ 26834/1000000) : innerNodes 31 (position l) (position h) (position s) ≤ rowValue (sideTick l h s) := by
  apply hatTick_bound (fun j ↦ fieldTick l h s (sampleV s j) 2)
  intro j _
  have H := fieldTick_bound hl hh hs (sampleV_nonneg hs j) h16 (m := 2) (by decide) hmiss
  simpa only [nodeField,show ¬(2:ℕ)=1 by decide,ite_false,ite_true,sampleV_position h32,
    show (31:ℝ)+1=32 by norm_num,Nat.cast_ofNat] using H

theorem calcShort_bound (k : ℕ) (hmiss : 1-retained ≤ 26834/1000000) :
    nodeSize (Mesh.gridReal k) (Mesh.gridReal (k+1)) B2vec ≤ rowValue (calcShort k) := by
  have h16 : (16:ℤ) ∣ gridInt k := dvd_trans (by decide : (16:ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position,calcShort] using shortTickCalc_bound (gridInt_positive k) (gridInt_positive (k+1)).le
    _ hmiss (sample_B2_projected (gridInt_positive k) h16)

theorem calcLeft_bound (k : ℕ) (hmiss : 1-retained ≤ 26834/1000000) :
    innerNodes 31 (Mesh.gridReal k) (Mesh.gridReal (k+1)) (Mesh.gridReal k) ≤ rowValue (calcLeft k) := by
  have h16 : (16:ℤ) ∣ gridInt k := dvd_trans (by decide : (16:ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position,calcLeft,calcRight] using sideTick_bound (gridInt_positive k) (gridInt_positive (k+1)).le
    (gridInt_positive k).le h16 (gridInt_dvd k) hmiss

theorem calcRight_bound (k : ℕ) (hmiss : 1-retained ≤ 26834/1000000) :
    innerNodes 31 (Mesh.gridReal k) (Mesh.gridReal (k+1)) (Mesh.gridReal (k+1)) ≤ rowValue (calcRight k) := by
  have h16 : (16:ℤ) ∣ gridInt k := dvd_trans (by decide : (16:ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position,calcLeft,calcRight] using sideTick_bound (gridInt_positive k) (gridInt_positive (k+1)).le
    (gridInt_positive (k+1)).le h16 (gridInt_dvd (k+1)) hmiss

theorem endpointBounds_of_ticks (b : EndpointTicks) (hmiss : 1-retained ≤ 26834/1000000) : Mesh.EndpointBounds := by
  constructor
  · rw [tickQ_value]
    exact (calcNone_bound hmiss).trans (rowValue_mono b.none)
  · rw [tickQ_value]
    exact (calcOne_bound hmiss).trans (rowValue_mono b.one)
  · intro k hk
    rw [tickQ_value]
    exact (calcShort_bound k hmiss).trans (rowValue_mono (b.short k hk))
  · intro k hk hk'
    rw [tickQ_value]
    exact (calcLeft_bound k hmiss).trans (rowValue_mono (b.left k hk hk'))
  · intro k hk hk'
    rw [tickQ_value]
    exact (calcRight_bound k hmiss).trans (rowValue_mono (b.right k hk hk'))

end NodeCert
end AquilaSpline
