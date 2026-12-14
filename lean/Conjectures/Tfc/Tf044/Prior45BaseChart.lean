import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45BaseScalar
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BaseChart (Apache-2.0).
section Prior45BaseChart
section PartChart
/- Adapted from Goldbach Proofs Tf008.Pack41 and Pack42, Apache-2.0,
   in turn ported from the TFC reference 243c7a8980cd5688cb28803d8a461ec88d290945.
   Here the parameter can vary in a general metric space and the user
   prescribes an arbitrarily small upper bound on the chart radius. -/
open Set Filter Topology

namespace TF45Base

private theorem uniform_local_fixedPoint
    {A X : Type*} [MetricSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (R : A → X → X) (D : A → X → (X →L[ℝ] X))
    (hR : Continuous (fun z : A × X => R z.1 z.2))
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (hderiv : ∀ alpha V, HasFDerivAt (R alpha) (D alpha V) V)
    (alpha0 : A) (V0 : X) (r : ℝ) (hr : 0 < r)
    (hR0 : R alpha0 V0 = V0) (hD0 : D alpha0 V0 = 0) :
    ∃ delta radius : ℝ, 0 < delta ∧ 0 < radius ∧ radius < r ∧
      ∀ alpha : A, dist alpha alpha0 < delta →
        ∃! V : X, ‖V - V0‖ ≤ radius ∧ R alpha V = V := by
  have hDsmall : {z : A × X | ‖D z.1 z.2‖ < (1 : ℝ) / 2} ∈ 𝓝 (alpha0, V0) :=
    hD.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (by simp only [hD0, norm_zero]; norm_num))
  obtain ⟨eta, heta, hetaD⟩ := Metric.mem_nhds_iff.mp hDsmall
  let radius : ℝ := min (eta / 2) (r / 2)
  have hradius : 0 < radius := lt_min (by positivity) (by positivity)
  have hrEta : radius < eta := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hrNorm : radius < r := lt_of_le_of_lt (min_le_right _ _) (by nlinarith)
  have hbase : Continuous (fun alpha : A => R alpha V0 - V0) :=
    (hR.comp (continuous_id.prodMk continuous_const)).sub continuous_const
  have hRsmall : {alpha : A | ‖R alpha V0 - V0‖ < radius / 2} ∈ 𝓝 alpha0 :=
    hbase.continuousAt.norm.tendsto.eventually
      (gt_mem_nhds (by simp only [hR0, sub_self, norm_zero]; positivity))
  obtain ⟨epsilon, hepsilon, hepsilonR⟩ := Metric.mem_nhds_iff.mp hRsmall
  refine ⟨min eta epsilon, radius, lt_min heta hepsilon, hradius, hrNorm, ?_⟩
  intro alpha halpha
  have haEta : dist alpha alpha0 < eta := halpha.trans_le (min_le_left _ _)
  have haEpsilon : dist alpha alpha0 < epsilon := halpha.trans_le (min_le_right _ _)
  have hbaseBound : ‖R alpha V0 - V0‖ ≤ radius / 2 :=
    (hepsilonR (Metric.mem_ball.mpr haEpsilon)).le
  let S : Set X := Metric.closedBall V0 radius
  have hV0S : V0 ∈ S := Metric.mem_closedBall.mpr (by simpa using hradius.le)
  have hDBound : ∀ V ∈ S, ‖D alpha V‖ ≤ (1 : ℝ) / 2 := by
    intro V hV
    apply le_of_lt
    change (alpha, V) ∈ {z : A × X | ‖D z.1 z.2‖ < (1 : ℝ) / 2}
    apply hetaD
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨haEta, (Metric.mem_closedBall.mp hV).trans_lt hrEta⟩
  have hLip : ∀ V ∈ S, ∀ W ∈ S,
      ‖R alpha V - R alpha W‖ ≤ ((1 : ℝ) / 2) * ‖V - W‖ := by
    intro V hV W hW
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun Z _hZ => (hderiv alpha Z).hasFDerivWithinAt) hDBound
      (convex_closedBall V0 radius) hW hV
  have hMaps : MapsTo (R alpha) S S := by
    intro V hV
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    calc
      ‖R alpha V - V0‖ ≤ ‖R alpha V - R alpha V0‖ + ‖R alpha V0 - V0‖ :=
        by
          calc
            ‖R alpha V - V0‖ = ‖(R alpha V - R alpha V0) + (R alpha V0 - V0)‖ := by
              congr 1
              abel
            _ ≤ _ := norm_add_le _ _
      _ ≤ ((1 : ℝ) / 2) * ‖V - V0‖ + radius / 2 :=
        (add_le_add (hLip V hV V0 hV0S) hbaseBound)
      _ ≤ radius := by
        have hnorm : ‖V - V0‖ ≤ radius := by
          simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hV
        nlinarith
  let coefficient : NNReal := NNReal.mk ((1 : ℝ) / 2) (by norm_num)
  have hContract : ContractingWith coefficient (hMaps.restrict (R alpha) S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · apply NNReal.coe_lt_one.mp
      change ((1 : ℝ) / 2) < 1
      norm_num
    · intro V W
      change dist (R alpha V.1) (R alpha W.1) ≤ (coefficient : ℝ) * dist V.1 W.1
      simpa only [dist_eq_norm, coefficient, NNReal.coe_mk] using hLip V.1 V.2 W.1 W.2
  obtain ⟨V, hVS, hfixed, _htendsto, _hestimate⟩ := hContract.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hV0S (edist_ne_top _ _)
  refine ⟨V, ⟨?_, hfixed.eq⟩, ?_⟩
  · simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hVS
  · intro W hW
    have hWS : W ∈ S := Metric.mem_closedBall.mpr (by
      simpa only [dist_eq_norm] using hW.1)
    have hbound := hLip W hWS V hVS
    rw [hW.2, hfixed.eq] at hbound
    have hnorm : ‖W - V‖ = 0 := by nlinarith [norm_nonneg (W - V)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

variable {A X : Type*} [MetricSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

theorem resolvent (K : X →L[ℝ] X) (hc : IsCompactOperator K)
    (hk : ∀ y, K y = y → y = 0) :
    ∃ E : X ≃L[ℝ] X, ∀ y, E y = y - K y := by
  have hu : IsUnit (1 - K) := by
    rcases hc.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1:ℝ) ≠ 0) with h|h
    · obtain ⟨v,hv⟩ := h.exists_hasEigenvector
      have heq : K v = (1:ℝ) • v := hv.apply_eq_smul
      rw [one_smul] at heq
      exact (hv.2 (hk v heq)).elim
    · simpa only [map_one] using spectrum.mem_resolventSet_iff.mp h
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  refine ⟨ContinuousLinearEquiv.ofBijective (1 - K)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2),?_⟩
  intro y
  rfl

theorem chartInv (F : A → X → X) (D : A → X → X →L[ℝ] X)
    (hF : Continuous (fun z : A × X => F z.1 z.2))
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (hd : ∀ a x, HasFDerivAt (F a) (D a x) x)
    (a : A) (x : X) (hx : F a x = x)
    (hi : ∃ E : X ≃L[ℝ] X, ∀ y, E y = y - D a x y)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < ε ∧ ∀ b, dist b a < δ →
      ∃! y, ‖y-x‖ ≤ r ∧ F b y = y := by
  obtain ⟨E,hE⟩ := hi
  let R := fun b y => y - E.symm (y - F b y)
  let RD := fun b y => (1 : X →L[ℝ] X) - E.symm.toContinuousLinearMap.comp (1 - D b y)
  have hr : Continuous (fun z : A × X => R z.1 z.2) :=
    continuous_snd.sub (E.symm.continuous.comp (continuous_snd.sub hF))
  have hj : Continuous (fun z : A × X => RD z.1 z.2) :=
    continuous_const.sub (continuous_const.clm_comp (continuous_const.sub hD))
  have hdiff (b : A) (y : X) : HasFDerivAt (R b) (RD b y) y := by
    have hI : HasFDerivAt (fun x : X => x) (1 : X →L[ℝ] X) y := hasFDerivAt_id _
    exact hI.sub (E.symm.toContinuousLinearMap.hasFDerivAt.comp y (hI.sub (hd b y)))
  have hh (b : A) (y : X) : R b y = y ↔ F b y = y := by
    unfold R
    rw [sub_eq_self, map_eq_zero_iff _ E.symm.injective, sub_eq_zero, eq_comm]
  have h0 : RD a x = 0 := by
    ext y
    change y - E.symm (y - D a x y) = 0
    rw [← hE, E.symm_apply_apply, sub_self]
  obtain ⟨δ,r,hδ,hr',hu,hb⟩ :=
    uniform_local_fixedPoint R RD hr hj hdiff a x ε he ((hh a x).mpr hx) h0
  refine ⟨δ,r,hδ,hr',hu,fun b h => ?_⟩
  simpa only [hh] using hb b h

theorem chart (F : A → X → X) (D : A → X → X →L[ℝ] X)
    (hF : Continuous (fun z : A × X => F z.1 z.2))
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (hd : ∀ a x, HasFDerivAt (F a) (D a x) x)
    (a : A) (x : X) (hx : F a x = x)
    (hc : IsCompactOperator (D a x)) (hk : ∀ y, D a x y = y → y = 0)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < ε ∧ ∀ b, dist b a < δ →
      ∃! y, ‖y-x‖ ≤ r ∧ F b y = y :=
  chartInv F D hF hD hd a x hx (resolvent _ hc hk) ε he

end TF45Base
end PartChart

section PartJoint
noncomputable section
open MeasureTheory Set Filter Topology TfcTf000
open TfcTf000.BoundaryScalar TfcTf000.OriginalPositiveInverse
open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive
open TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.Sub45NewtonKernelCoefficient
open TfcTf000.Sub45NearNewtonScalar
namespace TF45Base
variable {A : Type} [MetricSpace A] {N : ℕ} {α : ℝ} {p q : A → ℝ}
def param (N : ℕ) (α : ℝ) {X : Type} (p q : X → ℝ) (a : X) : Parameters := ⟨N,α,p a,q a⟩

theorem ampJoint (hP : ∀ a,(param N α p q a).IsAdmissible) (hp : ∀ a,p a<2)
    (cp : Continuous p) (cq : Continuous q) :
    Continuous (fun z : A × ℝ => sourceAmplitude (param N α p q z.1) (max z.2 0)) := by
  let t (z : A × ℝ) := max z.2 0
  let r (z : A × ℝ) := sourceAmplitude (param N α p q z.1) (t z)
  let f (z : A × ℝ) := boundaryNonlinearity (p z.1) (q z.1)
  have eq (z) : 0 ≤ r z ∧ f z (r z) = t z := by
    rcases (le_max_right z.2 (0:ℝ)).eq_or_lt with h|h
    · have h0 : t z = 0 := h.symm
      unfold r f
      rw [h0,sourceAmplitude_zero (hP z.1) (hp z.1),
        boundary_zero_p_lt_two (hp z.1) (show p z.1 < q z.1 from (hP z.1).q_gt_p)]
      exact ⟨le_rfl,rfl⟩
    have hl : sourceLevel (param N α p q z.1) < t z := by
      simpa only [sourceLevel,ite_eq_left (show (param N α p q z.1).p < 2 from hp z.1)] using h
    have hs := sourceAmplitude_branch_properties (hP z.1) hl
    exact ⟨hs.1.le,hs.2.1⟩
  have fs (z) : StrictMonoOn (f z) (Ici 0) :=
    boundary_strictMonoOn_le_two (hp z.1).le (hP z.1).q_gt_p
  have fc (b : ℝ) : Continuous (fun z => f z b) := by
    unfold f boundaryNonlinearity
    exact (continuous_const.rpow (continuous_const.sub (cp.comp continuous_fst))
      (fun z => Or.inr (sub_pos.mpr (hp z.1)))).add
      (continuous_const.rpow ((cq.comp continuous_fst).sub (cp.comp continuous_fst))
        (fun z => Or.inr (sub_pos.mpr (hP z.1).q_gt_p)))
  have tc : Continuous t := continuous_snd.max continuous_const
  apply continuous_iff_continuousAt.mpr
  intro z
  change Tendsto r (𝓝 z) (𝓝 (r z))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases h : b < 0
    · exact .of_forall fun y => h.trans_le (eq y).1
    have h0 := le_of_not_gt h
    have ht' := fs z h0 (eq z).1 hb
    rw [(eq z).2] at ht'
    filter_upwards [((fc b).tendsto z).eventually_lt (tc.tendsto z) ht'] with y hy
    exact (fs y).lt_iff_lt h0 (eq y).1 |>.mp (by rw [(eq y).2];exact hy)
  intro b hb
  have h0 := (eq z).1.trans hb.le
  have ht' := fs z (eq z).1 h0 hb
  rw [(eq z).2] at ht'
  filter_upwards [(tc.tendsto z).eventually_lt ((fc b).tendsto z) ht'] with y hy
  exact (fs y).lt_iff_lt (eq y).1 h0 |>.mp (by rw [(eq y).2];exact hy)

theorem factorJoint (hP : ∀ a,(param N α p q a).IsAdmissible) (hp : ∀ a,p a<2)
    (cp : Continuous p) (cq : Continuous q) :
    Continuous (fun a => sourceDensityExponent (param N α p q a)) ∧
    Continuous (fun z : A × ℝ => derivativeFactor (param N α p q z.1) z.2) := by
  have ck : Continuous (fun a => sourceDensityExponent (param N α p q a)) :=
    cp.div (continuous_const.sub cp) (fun a => (sub_pos.mpr (hp a)).ne')
  let d (z : A × ℝ) := sourceAmplitude (param N α p q z.1) (max z.2 0) ^ (q z.1 - 2)
  have cd : Continuous d := (ampJoint hP hp cp cq).rpow ((cq.comp continuous_fst).sub
    continuous_const) (fun z => Or.inr (sub_pos.mpr (hP z.1).q_gt_two))
  have dn (z) : 0≤d z := by
    unfold d
    apply Real.rpow_nonneg
    rcases le_total z.2 0 with h|h
    · rw [max_eq_right h,sourceAmplitude_zero (hP z.1) (hp z.1)]
    rw [max_eq_left h]
    rcases h.eq_or_lt with h'|h'
    · rw [← h',sourceAmplitude_zero (hP z.1) (hp z.1)]
    exact (sourceAmplitude_branch_properties (hP z.1)
      (show sourceLevel (param N α p q z.1)<z.2 by
        simpa only [sourceLevel,ite_eq_left (show (param N α p q z.1).p < 2 from hp z.1)]
          using h')).1.le
  have c1 := cp.comp (continuous_fst (Y:=ℝ))
  have c2 := cq.comp (continuous_fst (Y:=ℝ))
  have hh := c1.div (((continuous_const.sub c1).add ((c2.sub c1).mul cd)).mul
    ((continuous_const.add cd).rpow ((ck.comp continuous_fst).sub continuous_const)
      (fun z => Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (dn z)).ne'))) (fun z =>
      (mul_pos (add_pos_of_pos_of_nonneg (sub_pos.mpr (hp z.1))
        (mul_nonneg (sub_pos.mpr (show p z.1<q z.1 from (hP z.1).q_gt_p)).le (dn z)))
        (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (dn z))
          (sourceDensityExponent (param N α p q z.1)-1))).ne')
  refine ⟨ck,hh.congr fun z => ?_⟩
  change _ = if 0 < z.2 then deriv (sourceReaction (param N α p q z.1)) z.2 /
    z.2 ^ (sourceDensityExponent (param N α p q z.1) - 1)
    else sourceDensityExponent (param N α p q z.1)
  simp only [Pi.div_apply,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Function.comp_apply,d]
  split_ifs with ht
  · rw [max_eq_left ht.le,sourceReaction_deriv_scaled_eq (hP z.1) (hp z.1) ht]
    rfl
  rw [max_eq_right (le_of_not_gt ht),sourceAmplitude_zero (hP z.1) (hp z.1),
    Real.zero_rpow (sub_pos.mpr (show 2<q z.1 from (hP z.1).q_gt_two)).ne',
    mul_zero,add_zero,add_zero,Real.one_rpow,mul_one]
  rfl
end TF45Base
end
end PartJoint

section PartChartJoint
/- Joint continuity in the weighted chart. The varying reaction exponent is
   compensated by a smaller fixed source weight d, so the compactified scalar
   derivative extends continuously even at infinite radius. -/
open Set Filter MeasureTheory TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonNemytskii TfcTf000.Sub45NearNewtonRieszMap
open TfcTf000.Sub45NearNewtonNonlinearMap TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NewtonSourceAsymptotics
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace TF45Base

variable {N : ℕ} {σ d α : ℝ} {A : Type} [MetricSpace A] [CompactSpace A]

private def damp (N : ℕ) (r : ℝ) (hr : 0 < r) : WeightedRadial N 0 :=
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup (inverseWeight r)
    (inverseWeight_continuous r) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (inverseWeight_pos r x)]
      exact (inverseWeight_mem hr.le x).2), by
    intro x y h
    change inverseWeight r x = inverseWeight r y
    rw [inverseWeight, inverseWeight, weight, weight, h]⟩

private theorem damp_phys (k : ℝ) (hk : d < k)
    (b Z : WeightedRadial N 0) :
    physical d (radialMul (radialMul (damp N (k-d) (sub_pos.mpr hk)) b) Z) =
    physical k (radialMul b Z) := by
  funext x
  change ((weight (k-d) x)⁻¹ * (b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x) /
    weight d x = ((b : Space N →ᵇ ℝ) x * (Z : Space N →ᵇ ℝ) x) / weight k x
  have h : weight k x = weight (k-d) x * weight d x := by
    rw [weight,weight,weight,← Real.rpow_add (by positivity),sub_add_cancel]
  rw [h]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem coords (V : WeightedRadial N σ) {M : ℝ} (h : ‖V‖ ≤ M) (x : Space N) :
    (V : Space N →ᵇ ℝ) x ∈ Icc (-M) M := by
  apply abs_le.mp
  rw [← Real.norm_eq_abs]
  exact ((V : Space N →ᵇ ℝ).norm_coe_le_norm x).trans h

private theorem multiplier_cont {F : A × WeightedRadial N σ → WeightedRadial N 0}
    (f : A × ℝ × ℝ × ℝ → ℝ) (hc : Continuous f) (hs : 0 ≤ σ)
    (he : ∀ z x, (F z : Space N →ᵇ ℝ) x =
      f (z.1,inverseWeight 1 x,inverseWeight σ x,(z.2 : Space N →ᵇ ℝ) x)) :
    Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let M := ‖z.2‖+1
  have hu := (isCompact_univ.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) :
    IsCompact ((Set.univ : Set A) ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Icc (-M) M))
    |>.uniformContinuousOn_of_continuous hc.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu _ (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds z (lt_min hd zero_lt_one)] with w hw
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,dist_eq_norm w.2] at hw
  have hW : ‖w.2‖ ≤ M := by
    have t := norm_sub_norm_le w.2 z.2
    unfold M
    linarith [(lt_min_iff.mp hw.2).2]
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change ‖(F w : Space N →ᵇ ℝ) - (F z : Space N →ᵇ ℝ)‖ ≤ _
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  intro x
  have ht : dist ((w.2 : Space N →ᵇ ℝ) x) ((z.2 : Space N →ᵇ ℝ) x) < δ := by
    rw [dist_eq_norm]
    exact ((w.2 - z.2 : Space N →ᵇ ℝ).norm_coe_le_norm x).trans_lt (lt_min_iff.mp hw.2).1
  rw [sub_apply,he,he,← dist_eq_norm]
  apply le_of_lt
  apply hδ _ ⟨mem_univ _,inverseWeight_mem zero_le_one x,inverseWeight_mem hs x,coords w.2 hW x⟩ _
    ⟨mem_univ _,inverseWeight_mem zero_le_one x,inverseWeight_mem hs x,coords z.2
      (show ‖z.2‖ ≤ M by unfold M; linarith) x⟩
  rw [Prod.dist_eq,dist_prod_same_left,dist_prod_same_left]
  exact max_lt (lt_min_iff.mp hw.1).1 ht

omit [CompactSpace A] in
private theorem op_cont {b : A × WeightedRadial N σ → WeightedRadial N 0}
    (hb : Continuous b) : Continuous (fun z => radialMul (b z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (hb.tendsto z) ε hε] with w hw
  rw [dist_eq_norm] at hw ⊢
  rw [radialMul_sub]
  exact (radialMul_norm_le _).trans_lt hw

omit [CompactSpace A] in
private theorem map_cont {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (T : A → X → X) (D : A → X → X →L[ℝ] X)
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (ht : ∀ a x, HasFDerivAt (T a) (D a x) x) (hz : ∀ a, T a 0 = 0) :
    Continuous (fun z : A × X => T z.1 z.2) := by
  let f (z : A × X) (t : ℝ) := D z.1 (t • z.2) z.2
  have hf : Continuous (Function.uncurry f) := by
    let g (w : (A × X) × ℝ) := (w.1.1,w.2 • w.1.2)
    have hg : Continuous g := by unfold g; fun_prop
    exact (hD.comp hg).clm_apply continuous_fst.snd
  apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := f) hf 0 1).congr
  intro z
  have hi : Continuous (f z) := hf.comp (continuous_const.prodMk continuous_id)
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => T z.1 (s • z.2)) (f z t) t := by
    have hs : HasDerivAt (fun s : ℝ => s • z.2) z.2 t := by
      simpa using (hasDerivAt_id' t).smul_const z.2
    exact (ht z.1 _).comp_hasDerivAt t hs
  simpa only [one_smul,zero_smul,hz,sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hd t) (hi.intervalIntegrable 0 1)

set_option maxHeartbeats 750000 in
theorem joint (p q : A → ℝ)
    (hP : ∀ a, (⟨N,α,p a,q a⟩ : Parameters).IsAdmissible)
    (hp : ∀ a, p a < 2)
    (hk : Continuous (fun a => sourceDensityExponent ⟨N,α,p a,q a⟩))
    (hf : Continuous (fun z : A × ℝ => derivativeFactor ⟨N,α,p z.1,q z.1⟩ z.2))
    (hs : 0 ≤ σ) (ha : 0 < α) (haN : α < N) (hd : (N:ℝ) < d) (hσ : σ+α ≤ N)
    (hsl : ∀ a, d < sourceDensityExponent ⟨N,α,p a,q a⟩ * σ) :
    Continuous (fun z : A × WeightedRadial N σ =>
      show WeightedRadial N σ from nonlinearMap (hP z.1) (hp z.1) σ hs ha haN (hd.trans (hsl z.1)) hσ z.2) ∧
    Continuous (fun z : A × WeightedRadial N σ =>
      show WeightedRadial N σ →L[ℝ] WeightedRadial N σ from nonlinearDerivative (hP z.1) (hp z.1) σ hs ha haN (hd.trans (hsl z.1)) hσ z.2) := by
  let P (a : A) : Parameters := ⟨N,α,p a,q a⟩
  let k (a : A) := sourceDensityExponent (P a)
  let T (a : A) : WeightedRadial N σ → WeightedRadial N σ := nonlinearMap (hP a) (hp a) σ hs ha haN (hd.trans (hsl a)) hσ
  let D (a : A) : WeightedRadial N σ → WeightedRadial N σ →L[ℝ] WeightedRadial N σ := nonlinearDerivative (hP a) (hp a) σ hs ha haN (hd.trans (hsl a)) hσ
  suffices h : Continuous (fun z : A × WeightedRadial N σ => D z.1 z.2) by
    refine ⟨map_cont T D h (fun a => nonlinearMap_hasFDerivAt (hP a) (hp a)
      σ hs ha haN (hd.trans (hsl a)) hσ) ?_,h⟩
    intro a
    have hz : nemytskii (P a) (hP a) (hp a) σ hs 0 = 0 := by
      apply physical_injective (k a * σ)
      funext x
      rw [physical_zero]
      change physical (sourceDensityExponent (P a) * σ) _ x = 0
      rw [physical_nemytskii, physical_zero, Pi.zero_apply]
      exact signedReaction_of_nonpos _ le_rfl
    unfold T nonlinearMap
    rw [hz,map_zero]
  let b (z : A × WeightedRadial N σ) :=
    radialMul (damp N (k z.1 * σ - d) (sub_pos.mpr (hsl z.1)))
      (derivativeMultiplier (P z.1) (hP z.1) (hp z.1) σ hs z.2)
  let f (z : A × ℝ × ℝ × ℝ) :=
    z.2.1 ^ (k z.1 * σ - d) * coefficient (P z.1) z.2.2.1 z.2.2.2
  have hc : Continuous f := by
    have g : Continuous (fun z : A × ℝ × ℝ × ℝ => max z.2.2.2 0) := by fun_prop
    have c : Continuous (fun z : A × ℝ × ℝ × ℝ => k z.1) := hk.comp continuous_fst
    have b₁ : Continuous (fun z : A × ℝ × ℝ × ℝ => z.2.1 ^ (k z.1 * σ - d)) :=
      continuous_snd.fst.rpow ((c.mul continuous_const).sub continuous_const)
        (fun z => Or.inr (sub_pos.mpr (hsl z.1)))
    have b₂ : Continuous (fun z : A × ℝ × ℝ × ℝ => (max z.2.2.2 0) ^ (k z.1 - 1)) :=
      g.rpow (c.sub continuous_const) (fun z => Or.inr
        (sub_pos.mpr (densityExponent_gt_one (hP z.1) (hp z.1))))
    have b₃ : Continuous (fun z : A × ℝ × ℝ × ℝ => (z.1,z.2.2.1*max z.2.2.2 0)) :=
      continuous_fst.prodMk (continuous_snd.snd.fst.mul g)
    have b₄ := hf.comp b₃
    simp only [Function.comp_def] at b₄
    unfold f coefficient k P
    exact b₁.mul (b₂.mul b₄)
  have hb : Continuous b := by
    apply multiplier_cont f hc hs
    intro z x
    change inverseWeight (k z.1 * σ - d) x * _ = _
    unfold f
    dsimp only
    congr 1
    simp only [inverseWeight,weight,Real.rpow_one,
      Real.inv_rpow (show 0 ≤ 1 + ‖x‖ by positivity)]
  have hN : 1 ≤ N := Nat.succ_le_of_lt (show 0 < N by exact_mod_cast ha.trans haN)
  apply (continuous_const (y := rieszMap hN ha haN hd hσ) |>.clm_comp (op_cont hb)).congr
  intro z
  apply ContinuousLinearMap.ext
  intro Z
  apply physical_injective σ
  change physical σ (rieszMap hN ha haN hd hσ (radialMul (b z) Z)) =
    physical σ (rieszMap hN ha haN (hd.trans (hsl z.1)) hσ
      (derivativeMap (P z.1) (hP z.1) (hp z.1) σ hs z.2 Z))
  rw [physical_rieszMap, physical_rieszMap]
  exact congrArg _ (damp_phys _ (hsl z.1) _ Z)

end TF45Base
end
end PartChartJoint

section PartChartCoeff
open Filter Topology MeasureTheory Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar TfcTf000.Sub45NewtonReaction
open TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.Sub45NewtonKernelCoefficient
open TfcTf000.Sub45NewtonPrimitive
open scoped BoundedContinuousFunction
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ p q : ℝ}

theorem factorBounds {R : Parameters} (h : R.IsAdmissible) (hp : R.p < 2) (t : ℝ) :
    0 ≤ derivativeFactor R t ∧ derivativeFactor R t ≤ sourceDensityExponent R := by
  have hK := densityExponent_gt_one h hp
  have h0 := sub_pos.mpr hp
  change 0 ≤ (if 0 < t then deriv (sourceReaction R) t /
    t ^ (sourceDensityExponent R-1) else sourceDensityExponent R) ∧
    (if 0 < t then deriv (sourceReaction R) t /
    t ^ (sourceDensityExponent R-1) else sourceDensityExponent R) ≤ sourceDensityExponent R
  split_ifs with ht
  · have hy := (sourceAmplitude_branch_properties h
      (show sourceLevel R < t by simpa only [sourceLevel,ite_eq_left hp] using ht)).1
    have hd := (Real.rpow_pos_of_pos hy (R.q-2)).le
    have hl := add_nonneg h0.le (mul_nonneg (sub_pos.mpr h.q_gt_p).le hd)
    have he := Real.one_le_rpow (le_add_of_nonneg_right hd) (sub_pos.mpr hK).le
    rw [sourceReaction_deriv_scaled_eq h hp ht]
    have hP := zero_le_one.trans h.p_gt_one.le
    exact ⟨div_nonneg hP (mul_nonneg hl (zero_le_one.trans he)),
      div_le_div_of_nonneg_left hP h0
        ((le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr h.q_gt_p).le hd)).trans
          (le_mul_of_one_le_right hl he))⟩
  · exact ⟨zero_le_one.trans hK.le, le_rfl⟩

theorem coeffPower (h : Domain N α p q) (V : WeightedRadial N σ)
    (x : Space N) :
    let k := sourceDensityExponent ⟨N,α,p,q⟩
    0 ≤ coeff N α p q (physical σ V) x ∧
    coeff N α p q (physical σ V) x ≤
      ((‖V‖+1)^(k-1)*k) * (1+‖x‖)^(-(σ*(k-1))) := by
  let R : Parameters := ⟨N,α,p,q⟩
  let k := sourceDensityExponent R
  have hk := sub_pos.mpr (densityExponent_gt_one h.adm h.hp)
  have hd := factorBounds h.adm h.hp (max (physical σ V x) 0)
  have hx : max (physical σ V x) 0 ≤ (‖V‖+1)*(1+‖x‖)^(-σ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (show ‖V‖ ≤ ‖V‖+1 by linarith)
      (Real.rpow_nonneg (by positivity) (-σ)))
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (physical_abs_le_rpow σ V x)
  dsimp only [coeff]
  rw [signedReactionDerivative_eq_factor h.adm h.hp]
  refine ⟨mul_nonneg (Real.rpow_nonneg (le_max_right _ _) _) hd.1,
    (mul_le_mul (Real.rpow_le_rpow (le_max_right _ _) hx hk.le) hd.2 hd.1
      (Real.rpow_nonneg (by positivity) _)).trans_eq ?_⟩
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by positivity),neg_mul]
  ring

private theorem powerGap (h : Domain N α p q) (hs : 0<σ) (hsl : (N:ℝ)*(2-p)/p<σ) :
    α < σ * (sourceDensityExponent ⟨N,α,p,q⟩ - 1) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.adm.1
  have ha : 0 < α := h.adm.2.1
  have hp : 0 < p := zero_lt_one.trans h.adm.p_gt_one
  have he := (div_lt_iff₀ hp).mp hsl
  have hb : (N:ℝ)+α < p*N := (div_lt_iff₀ hn).mp h.adm.2.2.2.1
  change α < σ * (p/(2-p) - 1)
  rw [mul_sub,mul_one,← mul_div_assoc,lt_sub_iff_add_lt,lt_div_iff₀ (sub_pos.mpr h.hp)]
  by_cases h' : σ+α < N
  · nlinarith [mul_lt_mul_of_pos_right h' (sub_pos.mpr h.hp)]
  · have h1 : 1 < p := h.adm.p_gt_one
    nlinarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp h')) (sub_nonneg.mpr h1.le),h.hp]

private theorem phys_limit {U : ℕ → WeightedRadial N σ} {V : WeightedRadial N σ}
    (hu : Tendsto U atTop (𝓝 V)) (x : Space N) :
    Tendsto (fun n => physical σ (U n) x) atTop (𝓝 (physical σ V x)) := by
  have h : Continuous (fun W : WeightedRadial N σ => (W : Space N →ᵇ ℝ) x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp continuous_subtype_val
  exact ((h.tendsto _).comp hu).div_const _

set_option maxHeartbeats 750000 in
theorem coeffLimit {P Q : ℕ → ℝ} {U : ℕ → WeightedRadial N σ} {V : WeightedRadial N σ}
    (hd : ∀ j, Domain N α (P j) (Q j)) (h : Domain N α p q)
    (hs : 0<σ) (hsl : (N:ℝ)*(2-p)/p<σ)
    (hp : Tendsto P atTop (𝓝 p)) (hq : Tendsto Q atTop (𝓝 q))
    (hu : Tendsto U atTop (𝓝 V)) :
    (∀ x, Tendsto (fun j => coeff N α (P j) (Q j) (physical σ (U j)) x)
      atTop (𝓝 (coeff N α p q (physical σ V) x))) ∧
    ∃ γ C : ℝ, α < γ ∧ 0 < C ∧
      (∀ᶠ j in atTop, ∀ x, 0 ≤ coeff N α (P j) (Q j) (physical σ (U j)) x ∧
        coeff N α (P j) (Q j) (physical σ (U j)) x ≤ C*(1+‖x‖)^(-γ)) ∧
      ∀ x, 0 ≤ coeff N α p q (physical σ V) x ∧
        coeff N α p q (physical σ V) x ≤ C*(1+‖x‖)^(-γ) := by
  let R : Parameters := ⟨N,α,p,q⟩
  let D (j : ℕ) : Parameters := ⟨N,α,P j,Q j⟩
  let k := sourceDensityExponent R
  let K (j : ℕ) := sourceDensityExponent (D j)
  have hk : Tendsto K atTop (𝓝 k) :=
    hp.div (tendsto_const_nhds.sub hp) (sub_pos.mpr h.hp).ne'
  have hpos : 0 < k-1 := sub_pos.mpr (densityExponent_gt_one h.adm h.hp)
  have hl (x : Space N) : Tendsto (fun j => coeff N α (P j) (Q j) (physical σ (U j)) x)
      atTop (𝓝 (coeff N α p q (physical σ V) x)) := by
    let A := {z : ℝ × ℝ // Domain N α z.1 z.2}
    let a : A := ⟨(p,q),h⟩
    let asq (j : ℕ) : A := ⟨(P j,Q j),hd j⟩
    have ht : Tendsto asq atTop (𝓝 a) := tendsto_subtype_rng.mpr (hp.prodMk_nhds hq)
    have hf := (factorJoint (N:=N) (α:=α) (p:=fun w : A => w.val.1)
      (q:=fun w : A => w.val.2) (fun w => w.property.adm)
      (fun w => w.property.hp) continuous_subtype_val.fst continuous_subtype_val.snd).2
    have hv := (phys_limit hu x).max (tendsto_const_nhds (x := (0:ℝ)))
    have hw := (hf.tendsto _).comp (ht.prodMk_nhds hv)
    have hw' := (hv.rpow (hk.sub_const 1) (Or.inr hpos)).mul hw
    unfold coeff
    rw [signedReactionDerivative_eq_factor h.adm h.hp]
    exact hw'.congr' (Eventually.of_forall fun j =>
      (signedReactionDerivative_eq_factor (hd j).adm (hd j).hp (physical σ (U j) x)).symm)
  obtain ⟨γ,hγ,hkγ⟩ := exists_between (powerGap h hs hsl)
  let C := (‖V‖+1)^(k-1)*k + 1
  have hc : 0 < C := by
    have hk0 : 0 < k := by linarith
    unfold C
    positivity
  have hh := ((hu.norm.add_const 1).rpow (hk.sub_const 1) (Or.inr hpos)).mul hk
  have hm : ∀ᶠ j in atTop, ∀ x, 0 ≤ coeff N α (P j) (Q j) (physical σ (U j)) x ∧
      coeff N α (P j) (Q j) (physical σ (U j)) x ≤ C*(1+‖x‖)^(-γ) := by
    filter_upwards [hh.eventually (gt_mem_nhds (show (‖V‖+1)^(k-1)*k < C by unfold C; linarith)),
      ((hk.sub_const 1).const_mul σ).eventually (lt_mem_nhds hkγ)] with j hj he x
    obtain ⟨hl',hu'⟩ := coeffPower (hd j) (U j) x
    exact ⟨hl',hu'.trans (mul_le_mul hj.le (Real.rpow_le_rpow_of_exponent_le
      (by simp) (neg_le_neg he.le)) (by positivity) hc.le)⟩
  exact ⟨hl,γ,C,hγ,hc,hm,fun x => ⟨ge_of_tendsto (hl x) (hm.mono fun _ hj => (hj x).1),
    le_of_tendsto (hl x) (hm.mono fun _ hj => (hj x).2)⟩⟩
end TF45Base
end
end PartChartCoeff

section PartChartGlobal
/- Metric version of the clopen-fibre argument of Goldbach Proofs
   SingleFibreContinuation, also allowing an empty initial fibre. -/
open Set Filter Topology
namespace TF45Base

variable {A X : Type*} [MetricSpace A] [NormedAddCommGroup X]

def Charts (S : Set (A × X)) : Prop :=
  ∀ a x, (a,x) ∈ S → ∀ ε : ℝ, 0 < ε → ∃ δ r : ℝ, 0 < δ ∧ 0 < r ∧ r < ε ∧
    ∀ b, dist b a < δ → ∃! y, ‖y-x‖ ≤ r ∧ (b,y) ∈ S

theorem Charts.lift {S : Set (A × X)} (hc : Charts S) {a : A} {x : X} (h : (a,x) ∈ S)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ b in 𝓝 a, ∃ y, dist y x < ε ∧ (b,y) ∈ S := by
  obtain ⟨δ,r,hδ,_,hr,hb⟩ := hc a x h ε he
  filter_upwards [Metric.ball_mem_nhds a hδ] with b h
  obtain ⟨y,⟨hy,hy'⟩,_⟩ := hb b h
  exact ⟨y, by rw [dist_eq_norm]; exact hy.trans_lt hr,hy'⟩

theorem continuationCore [ConnectedSpace A] (S : Set (A × X)) (hs : IsCompact S)
    (hc : Charts S) (a : A) (ha : ∀ x y, (a,x) ∈ S → (a,y) ∈ S → x=y) :
    ∀ b x y, (b,x) ∈ S → (b,y) ∈ S → x=y := by
  let U := {b : A | ∀ x y, (b,x) ∈ S → (b,y) ∈ S → x=y}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    change ∀ x y, (b,x) ∈ S → (b,y) ∈ S → x=y at hb
    change ∀ᶠ c in 𝓝 b, c ∈ U
    by_cases h : ∃ x, (b,x) ∈ S
    · obtain ⟨x,hx⟩ := h
      obtain ⟨δ,r,hδ,hr,_,hδr⟩ := hc b x hx 1 one_pos
      let V := S ∩ {z : A × X | r ≤ dist z.2 x}
      have hv : IsCompact V :=
        hs.inter_right (isClosed_le continuous_const (continuous_snd.dist continuous_const))
      have hn : b ∉ Prod.fst '' V := by
        rintro ⟨⟨b,y⟩,⟨hy,hy'⟩,rfl⟩
        change r ≤ dist y x at hy'
        rw [hb y x hy hx,dist_self] at hy'
        exact hr.not_ge hy'
      filter_upwards [Metric.ball_mem_nhds b hδ,
        (hv.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn] with c h1 h2
      have near (y : X) (hy : (c,y) ∈ S) : ‖y-x‖ ≤ r := by
        rw [← dist_eq_norm]
        exact le_of_not_ge (fun h => h2 ⟨(c,y),⟨hy,h⟩,rfl⟩)
      intro y z hy hz
      exact (hδr c h1).unique ⟨near y hy,hy⟩ ⟨near z hz,hz⟩
    · have hn : b ∉ Prod.fst '' S := by
        rintro ⟨⟨_,x⟩,hx,rfl⟩
        exact h ⟨x,hx⟩
      filter_upwards [(hs.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn] with c h1
      intro y _ hy _
      exact (h1 ⟨(c,y),hy,rfl⟩).elim
  have hclosed : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro b hb
    change ¬ ∀ x y, (b,x) ∈ S → (b,y) ∈ S → x=y at hb
    push Not at hb
    obtain ⟨x,y,hx,hy,hxy⟩ := hb
    have hd := half_pos (dist_pos.mpr hxy)
    change ∀ᶠ c in 𝓝 b, c ∉ U
    filter_upwards [hc.lift hx hd,hc.lift hy hd] with c h1 h2
    obtain ⟨z,hz,hz'⟩ := h1
    obtain ⟨w,hw,hw'⟩ := h2
    intro h
    rw [show w=z from h w z hw' hz'] at hw
    linarith [dist_triangle x z y,dist_comm x z]
  have hu := (isClopen_iff.mp ⟨hclosed,ho⟩).resolve_left (Set.Nonempty.ne_empty ⟨a,ha⟩)
  intro b
  exact show b ∈ U from hu ▸ Set.mem_univ b

variable [NormedSpace ℝ X] [CompleteSpace X]
variable {F : A → X → X} {D : A → X → X →L[ℝ] X}
    (hF : Continuous (fun z : A × X => F z.1 z.2))
    (hD : Continuous (fun z : A × X => D z.1 z.2))
    (hd : ∀ a x, HasFDerivAt (F a) (D a x) x)
    (S : Set (A × X)) (hs : IsCompact S)
    (hf : ∀ z ∈ S, F z.1 z.2 = z.2)
    (hc : ∀ z ∈ S, IsCompactOperator (D z.1 z.2))
    (hk : ∀ z ∈ S, ∀ y, D z.1 z.2 y = y → y = 0)
    (ho : ∀ z ∈ S, ∀ᶠ w in 𝓝 z, F w.1 w.2 = w.2 → w ∈ S)

include hF hD hd hf hc hk ho in
theorem makeCharts : Charts S := by
  intro a x hx ε he
  obtain ⟨η,hη,hv⟩ := Metric.mem_nhds_iff.mp (ho _ hx)
  obtain ⟨δ,r,hδ,hr,hu,hb⟩ := chart F D hF hD hd a x (hf _ hx) (hc _ hx) (hk _ hx)
    (min η ε) (lt_min hη he)
  refine ⟨min δ η,r,lt_min hδ hη,hr,hu.trans_le (min_le_right _ _),?_⟩
  intro b h
  obtain ⟨y,⟨hy,hy'⟩,huniq⟩ := hb b (lt_min_iff.mp h).1
  have hmem : (b,y) ∈ Metric.ball (a,x) η := by
    rw [Metric.mem_ball,Prod.dist_eq,dist_eq_norm y]
    exact max_lt_iff.mpr ⟨(lt_min_iff.mp h).2,hy.trans_lt (hu.trans_le (min_le_left _ _))⟩
  refine ⟨y,⟨hy,hv hmem hy'⟩,?_⟩
  exact fun z hz => huniq z ⟨hz.1,hf _ hz.2⟩

include hF hD hd hs hf hc hk ho in
theorem continuationAtMost [ConnectedSpace A] (a : A)
    (ha : ∀ x y, (a,x) ∈ S → (a,y) ∈ S → x=y) :
    ∀ b x y, (b,x) ∈ S → (b,y) ∈ S → x=y :=
  continuationCore S hs (makeCharts hF hD hd S hf hc hk ho) a ha

include hF hD hd hs hf hc hk ho in
theorem continuation [ConnectedSpace A] (a : A) (ha : ∃! x, (a,x) ∈ S) :
    ∀ b, ∃! x, (b,x) ∈ S := by
  have hh := makeCharts hF hD hd S hf hc hk ho
  have ho' : IsOpen (Prod.fst '' S) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro b ⟨⟨_,x⟩,hx,rfl⟩
    exact (hh.lift hx one_pos).mono fun c ⟨y,_,hy⟩ => ⟨(c,y),hy,rfl⟩
  obtain ⟨x,hx⟩ := ha.exists
  have hn : (Prod.fst '' S).Nonempty := ⟨a,(a,x),hx,rfl⟩
  have hu := (isClopen_iff.mp ⟨(hs.image continuous_fst).isClosed,ho'⟩).resolve_left hn.ne_empty
  have uniq := continuationCore S hs hh a (fun _ _ h1 h2 => ha.unique h1 h2)
  intro b
  obtain ⟨⟨_,y⟩,hy,rfl⟩ := show b ∈ Prod.fst '' S from hu ▸ Set.mem_univ b
  exact ⟨y,hy,fun z hz => uniq _ z _ hz hy⟩

end TF45Base
end PartChartGlobal

section PartChartPath
namespace TF45Base
open MeasureTheory Set TfcTf000 TfcTf000.Sub45NearNewtonSpace
noncomputable section

def familySet (N : ℕ) (α σ : ℝ) {A : Type} (p q : A → ℝ) :
    Set (A × WeightedRadial N σ) :=
  {z | Good N α (p z.1) (q z.1) (physical σ z.2)}

variable {N : ℕ} {α p q p₁ σ : ℝ}

theorem scaleChoice (hd : Domain N α p q) :
    ∃ σ : ℝ, 0 < σ ∧ σ+α < N ∧ (N:ℝ)*(2-p)/p < σ := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hd.adm.1
  have ha : 0 < α := hd.adm.2.1
  have hp : 0 < p := zero_lt_one.trans hd.adm.p_gt_one
  have h : (N:ℝ)+α < p*N := (div_lt_iff₀ hn).mp hd.adm.2.2.2.1
  have h1 : (N:ℝ)*(2-p)/p < N-α := by
    rw [div_lt_iff₀ hp]
    nlinarith [hd.hp]
  obtain ⟨σ,hσ,hσ'⟩ := exists_between h1
  exact ⟨σ, lt_trans (div_pos (mul_pos hn (sub_pos.mpr hd.hp)) hp) hσ, by linarith,hσ⟩

private lemma edgeBlend {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (t : unitInterval) : 0 < (1-t.val)*a + t.val*b := by
  rcases t.property.1.eq_or_lt with h|h
  · simp [← h,ha]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
    (mul_pos h hb)

theorem linePath (hd : Domain N α p q) (hsl : (N:ℝ)*(2-p)/p < σ)
    (hp : p < p₁) (hp' : p₁ < 2) :
    ∃ f g : unitInterval → ℝ, Continuous f ∧ Continuous g ∧ f 0=p ∧ g 0=q ∧
      f 1=p₁ ∧ g 1=2*p₁ ∧ (∀ a, Domain N α (f a) (g a)) ∧
      ∀ a, (N:ℝ)*(2-f a)/f a < σ := by
  let f (a : unitInterval) := (1-a.val)*p + a.val*p₁
  let g (a : unitInterval) := (1-a.val)*q + a.val*(2*p₁)
  have hn : 0 < (N:ℝ) := by exact_mod_cast hd.adm.1
  have ha : 0 < α := hd.adm.2.1
  have pp : 0 < p := zero_lt_one.trans hd.adm.p_gt_one
  have hlo (a : unitInterval) : p ≤ f a := by
    unfold f
    nlinarith [a.property.1]
  refine ⟨f,g,by unfold f; fun_prop,by unfold g; fun_prop,by simp [f],by simp [g],
    by simp [f],by simp [g],?_,?_⟩
  · intro a
    refine ⟨⟨hd.adm.1,ha,hd.adm.2.2.1,lt_of_lt_of_le hd.adm.2.2.2.1 (hlo a),?_⟩,
      hd.low,?_,?_⟩
    · have hh := sub_pos.mpr ((div_lt_iff₀ (add_pos hn ha)).mp
        (show 2*(N:ℝ)*p/(N+α) < q from hd.adm.2.2.2.2))
      have hh' : 0 < 2*p₁*(N+α) - 2*N*p₁ := by nlinarith [mul_pos ha (pp.trans hp)]
      rw [div_lt_iff₀ (add_pos hn ha)]
      unfold f g
      linarith only [edgeBlend hh hh' a]
    · unfold f
      nlinarith [a.property.2]
    · unfold f g
      linarith only [mul_nonneg (sub_nonneg.mpr a.property.2)
        (sub_nonneg.mpr hd.hq)]
  · intro a
    apply lt_of_le_of_lt _ hsl
    rw [div_le_div_iff₀ (pp.trans_le (hlo a)) pp]
    nlinarith [mul_le_mul_of_nonneg_left (hlo a) hn.le]
end
end TF45Base
end PartChartPath

section PartChartParam
namespace TF45Base
open Set Filter Topology MeasureTheory TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonNonlinearMap
open TfcTf000.Sub45NewtonSourceAsymptotics TfcTf000.Sub45NearNewtonLinearization
noncomputable section
variable {N : ℕ} {α σ : ℝ}

private theorem fixedMap {p q : ℝ} (hd : Domain N α p q) (hs : 0 < σ)
    (hσ : σ + α < N)
    (hsl : (N:ℝ) < sourceDensityExponent ⟨N,α,p,q⟩ * σ)
    (V : WeightedRadial N σ) :
    nonlinearMap hd.adm hd.hp σ hs.le hd.adm.2.1 hd.adm.2.2.1 hsl hσ.le V = V ↔
      Fixed N α p q (physical σ V) := by
  rw [← (physical_injective (N := N) σ).eq_iff, physical_nonlinearMap]
  exact ⟨fun h x => congrFun h.symm x, fun h => (funext h).symm⟩

private theorem fixedDeriv {p q : ℝ} (hd : Domain N α p q) (hs : 0 < σ)
    (hσ : σ + α < N)
    (hsl : (N:ℝ) < sourceDensityExponent ⟨N,α,p,q⟩ * σ)
    (V Z : WeightedRadial N σ)
    (he : nonlinearDerivative hd.adm hd.hp σ hs.le hd.adm.2.1 hd.adm.2.2.1 hsl hσ.le V Z = Z) :
    ∀ x, physical σ Z x = ∫ y, rieszKernel N α (x-y) *
      coeff N α p q (physical σ V) y * physical σ Z y := by
  have h := congrArg (physical σ) he
  rw [physical_nonlinearDerivative] at h
  intro x
  refine (congrFun h.symm x).trans ?_
  apply integral_congr_ae
  exact Eventually.of_forall fun y => (mul_assoc _ _ _).symm

set_option maxHeartbeats 800000 in
theorem pathUnique {A : Type} [MetricSpace A] [CompactSpace A] [ConnectedSpace A]
    (p q : A → ℝ) (cp : Continuous p) (cq : Continuous q)
    (hd : ∀ a, Domain N α (p a) (q a)) (hs : 0 < σ) (hs' : σ+α<N)
    (hsl : ∀ a, (N:ℝ)*(2-p a)/p a<σ)
    (hc : IsCompact (familySet N α σ p q))
    (hf : ∀ z ∈ familySet N α σ p q, Fixed N α (p z.1) (q z.1) (physical σ z.2))
    (hk : ∀ z ∈ familySet N α σ p q, ∀ Z : WeightedRadial N σ,
      (∀ x, physical σ Z x = ∫ y, rieszKernel N α (x-y) *
        coeff N α (p z.1) (q z.1) (physical σ z.2) y * physical σ Z y) → Z=0)
    (ho : ∀ z ∈ familySet N α σ p q, ∀ᶠ w in 𝓝 z,
      Fixed N α (p w.1) (q w.1) (physical σ w.2) → w ∈ familySet N α σ p q)
    (a : A) (ha : ∀ x y, (a,x) ∈ familySet N α σ p q → (a,y) ∈ familySet N α σ p q → x=y) :
    ∀ b x y, (b,x) ∈ familySet N α σ p q → (b,y) ∈ familySet N α σ p q → x=y := by
  have hP : ∀ a, (param N α p q a).IsAdmissible := fun a => (hd a).adm
  have hp : ∀ a, p a < 2 := fun a => (hd a).hp
  obtain ⟨ck,cf⟩ := factorJoint hP hp cp cq
  let k (a : A) := sourceDensityExponent (param N α p q a)
  have hgap (a : A) : (N:ℝ) < k a * σ := by
    have pp : 0 < p a := zero_lt_one.trans (hP a).p_gt_one
    change (N:ℝ) < p a/(2-p a)*σ
    rw [div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (hp a)),mul_comm (p a)]
    exact (div_lt_iff₀ pp).mp (hsl a)
  obtain ⟨a₀,_,hm⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty)
    (show ContinuousOn (fun a => k a * σ) Set.univ from (ck.mul continuous_const).continuousOn)
  obtain ⟨d,hNd,hda⟩ := exists_between (hgap a₀)
  have hδ (a : A) : d < k a * σ := hda.trans_le (hm (mem_univ a))
  have hα : 0 < α := (hd a).adm.2.1
  have hN : α < N := (hd a).adm.2.2.1
  let T (a : A) : WeightedRadial N σ → WeightedRadial N σ :=
    nonlinearMap (hP a) (hp a) σ hs.le hα hN (hgap a) hs'.le
  let D (a : A) : WeightedRadial N σ → WeightedRadial N σ →L[ℝ] WeightedRadial N σ :=
    nonlinearDerivative (hP a) (hp a) σ hs.le hα hN (hgap a) hs'.le
  obtain ⟨hT,hD⟩ := joint p q hP hp ck cf hs.le hα hN hNd hs'.le hδ
  refine continuationAtMost (F := T) (D := D) hT hD ?_ (familySet N α σ p q) hc ?_ ?_ ?_ ?_ a ha
  · exact fun b => nonlinearMap_hasFDerivAt (hP b) (hp b) σ hs.le hα hN (hgap b) hs'.le
  · exact fun z hz => (fixedMap (hd z.1) hs hs' (hgap z.1) z.2).mpr (hf z hz)
  · exact fun z _ => nonlinearDerivative_isCompactOperator (hP z.1) (hp z.1)
      σ hs.le hα hN (hgap z.1) hs' z.2
  · exact fun z hz Z h => hk z hz Z (fixedDeriv (hd z.1) hs hs' (hgap z.1) z.2 Z h)
  · intro z hz
    filter_upwards [ho z hz] with w hw
    exact fun h => hw ((fixedMap (hd w.1) hs hs' (hgap w.1) w.2).mp h)

open TfcTf000.Sub45NearNewtonScalar
theorem fixedCont {A X : Type} [MetricSpace A] [MetricSpace X]
    (T : A → X → X) (ht : Continuous (fun z : A × X => T z.1 z.2))
    {b : ℕ → A} {U : ℕ → X} {a : A} {W : X}
    (tb : Tendsto b atTop (𝓝 a)) (tu : Tendsto U atTop (𝓝 W))
    (he : ∀ j, T (b j) (U j) = U j) : T a W = W := by
  have ht' := (ht.tendsto (a,W)).comp (tb.prodMk_nhds tu)
  exact tendsto_nhds_unique (ht'.congr' (Eventually.of_forall he)) tu


set_option maxHeartbeats 800000 in
theorem fixedLimit {A : Type} [MetricSpace A] [CompactSpace A] [ConnectedSpace A]
    (p q : A → ℝ) (cp : Continuous p) (cq : Continuous q)
    (hd : ∀ a, Domain N α (p a) (q a)) (hs : 0 < σ) (hs' : σ+α<N)
    (hsl : ∀ a, (N:ℝ)*(2-p a)/p a<σ)
    (a : A) (b : ℕ → A) (tb : Tendsto b atTop (𝓝 a))
    (U : ℕ → WeightedRadial N σ) (W : WeightedRadial N σ) (tu : Tendsto U atTop (𝓝 W))
    (he : ∀ j, Fixed N α (p (b j)) (q (b j)) (physical σ (U j))) (hn : ∀ j, U j ≠ 0) :
    Fixed N α (p a) (q a) (physical σ W) ∧ W≠0 := by
  have hP : ∀ a, (param N α p q a).IsAdmissible := fun a => (hd a).adm
  have hp : ∀ a, p a < 2 := fun a => (hd a).hp
  obtain ⟨ck,cf⟩ := factorJoint hP hp cp cq
  let k (a : A) := sourceDensityExponent (param N α p q a)
  have hgap (a : A) : (N:ℝ) < k a * σ := by
    have pp : 0 < p a := zero_lt_one.trans (hP a).p_gt_one
    change (N:ℝ) < p a/(2-p a)*σ
    rw [div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr (hp a)),mul_comm (p a)]
    exact (div_lt_iff₀ pp).mp (hsl a)
  obtain ⟨a₀,_,hm⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty)
    (show ContinuousOn (fun a => k a * σ) Set.univ from (ck.mul continuous_const).continuousOn)
  obtain ⟨d,hNd,hda⟩ := exists_between (hgap a₀)
  have hδ (a : A) : d < k a * σ := hda.trans_le (hm (mem_univ a))
  have hα : 0 < α := (hd a).adm.2.1
  have hN : α < N := (hd a).adm.2.2.1
  let T (a : A) : WeightedRadial N σ → WeightedRadial N σ :=
    nonlinearMap (hP a) (hp a) σ hs.le hα hN (hgap a) hs'.le
  let D (a : A) : WeightedRadial N σ → WeightedRadial N σ →L[ℝ] WeightedRadial N σ :=
    nonlinearDerivative (hP a) (hp a) σ hs.le hα hN (hgap a) hs'.le
  obtain ⟨hT,hD⟩ := joint p q hP hp ck cf hs.le hα hN hNd hs'.le hδ

  change Continuous (fun z : A × WeightedRadial N σ => T z.1 z.2) at hT
  change Continuous (fun z : A × WeightedRadial N σ => D z.1 z.2) at hD
  have hu j : T (b j) (U j) = U j :=
    (fixedMap (hd _) hs hs' (hgap _) _).mpr (he j)
  constructor
  · apply (fixedMap (hd _) hs hs' (hgap _) _).mp
    exact fixedCont T hT tb tu hu
  · intro hz
    subst W
    have hz (c : A) : T c 0 = 0 := by
      apply (fixedMap (hd c) hs hs' (hgap c) _).mpr
      intro x
      simp [physical_zero,signedReaction_of_nonpos _ (le_refl (0:ℝ))]
    have hk : ∀ y, D a 0 y = y → y = 0 := by
      intro y hy
      have hh := fixedDeriv (hd a) hs hs' (hgap a) 0 y hy
      apply physical_injective σ
      funext x
      rw [hh]
      simp [physical_zero,coeff,signedReactionDerivative_of_nonpos _ (le_refl (0:ℝ))]
    obtain ⟨δ,r,hδ',hr,_,he'⟩ := chart T D hT hD
      (fun c => nonlinearMap_hasFDerivAt (hP c) (hp c) σ hs.le hα hN (hgap c) hs'.le)
      a 0 (hz a) (nonlinearDerivative_isCompactOperator (hP a) (hp a)
        σ hs.le hα hN (hgap a) hs' 0) hk 1 one_pos
    obtain ⟨j,hj,hj'⟩ := ((Metric.tendsto_nhds.mp tb δ hδ').and
      (Metric.tendsto_nhds.mp tu r hr)).exists
    rw [dist_eq_norm] at hj'
    exact hn j ((he' _ hj).unique ⟨hj'.le,hu j⟩ ⟨by simpa using hr.le,hz _⟩)
end
end TF45Base
end PartChartParam
end Prior45BaseChart
