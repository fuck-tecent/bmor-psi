import Conjectures.Tfc.Tf044.Prior45BaseCore
import Conjectures.Tfc.Tf044.Prior45BasePeak
import Conjectures.Tfc.Tf044.Prior45BasePlasma
import Conjectures.Tfc.Tf044.Prior45BaseIndex
import Conjectures.Tfc.Tf039.P2MassPotentialOrder

-- Adapted from Goldbach Proofs Tf045.BaseEdge (Apache-2.0).
section Prior45BaseEdge
section PartCaptureLimit
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000

theorem reactLim {N : ℕ} {α : ℝ} {p v x : ℕ → ℝ} {w : ℝ}
    (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hv : Tendsto v atTop (𝓝 w)) (hx : ∀ j, 0 < x j)
    (he : ∀ j, v j = x j ^ (2/p j-1) + x j) :
    Tendsto x atTop (𝓝 (max (w-1) 0)) := by
  have ht : Tendsto (fun j => 2/p j-1) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).div hp (by norm_num)).sub_const 1
  have hl (a : ℝ) (ha : 0 < a) :
      Tendsto (fun j => a ^ (2/p j-1) + a) atTop (𝓝 (1+a)) := by
    simpa using ((tendsto_const_nhds (x:=a)).rpow ht (.inl ha.ne')).add_const a
  have hs (j) : 0 < 2/p j-1 :=
    sub_pos.mpr ((one_lt_div (zero_lt_one.trans (hd j).adm.p_gt_one)).mpr (hd j).hp)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases h : a < 0
    · exact .of_forall fun j => h.trans (hx j)
    have ha' : a < w-1 := (lt_max_iff.mp ha).resolve_right h
    obtain ⟨b,hb,hb'⟩ := exists_between ha'
    have hb0 : 0<b := (le_of_not_gt h).trans_lt hb
    filter_upwards [Filter.Tendsto.eventually_lt (hl b hb0) hv (by linarith)] with j hj
    rw [he] at hj
    by_contra! hle
    exact hj.not_ge (add_le_add (Real.rpow_le_rpow (hx j).le (hle.trans hb.le) (hs j).le)
      (hle.trans hb.le))
  · intro b hb
    have hb0 : 0<b := (le_max_right _ _).trans_lt hb
    have hw : w-1 < b := (le_max_left _ _).trans_lt hb
    filter_upwards [Filter.Tendsto.eventually_lt hv (hl b hb0) (by linarith)] with j hj
    rw [he] at hj
    by_contra! hle
    exact hj.not_ge (add_le_add (Real.rpow_le_rpow hb0.le hle (hs j).le) hle)
end TF45Base
end
end PartCaptureLimit

section PartCapturePositive
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonRieszDecay
noncomputable section
namespace TF45Base

theorem capturePositive {N : ℕ} {α : ℝ} {p : ℕ → ℝ}
    (hd : ∀ i, Domain N α (p i) (2*p i)) (tp : Tendsto p atTop (𝓝 2))
    (ρ : ℕ → Profile N) (hp : ∀ i x, 0 < ρ i x)
    (hr : ∀ i x y, ‖x‖ ≤ ‖y‖ → ρ i y ≤ ρ i x) (hc : ∀ i,Continuous (ρ i))
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C*(1+‖x‖)^(-d))
    (he : ∀ i x, (∫ y, rieszKernel N α (x-y)*ρ i y) = ρ i x^(2/p i-1)+ρ i x) :
    ¬ Tendsto (fun i => ρ i 0) atTop (𝓝 0) := by
  intro hz
  obtain ⟨d,C,hd',_,hb'⟩ := hb
  have hN : 1 ≤ N := (hd 0).adm.1
  have ha : 0<α := (hd 0).adm.2.1
  have han : α < N := (hd 0).adm.2.2.1
  let m (i : ℕ) := 2 / p i
  have tm : Tendsto m atTop (𝓝 1) := by
    simpa using! (tendsto_const_nhds (x:=(2:ℝ))).div tp (by norm_num)
  have te : Tendsto (fun i => ρ i 0 ^ (2-m i)) atTop (𝓝 0) := by
    simpa [show (2:ℝ)-1=1 by norm_num] using hz.rpow (tm.const_sub 2) (.inr (by norm_num))
  let k := ((N:ℝ)+α)/2
  have hk : 0<k := by unfold k; positivity
  have hl : Tendsto (fun i => k*(1+ρ i 0^(2-m i))) atTop (𝓝 k) := by
    simpa using (te.const_add 1).const_mul k
  have hu : Tendsto (fun i => (N:ℝ)/m i) atTop (𝓝 (N:ℝ)) := by
    simpa using! (tendsto_const_nhds (x:=(N:ℝ))).div tm one_ne_zero
  obtain ⟨i,hi,hi'⟩ := (hb'.and (hl.eventually_lt hu (by unfold k; linarith))).exists
  have hI : Integrable (ρ i) volume := by
    apply ((decay_integrable hN hd').const_mul C).mono' (hc i).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (hp i x).le]
    exact hi x
  have hm : 1 < m i := (one_lt_div (zero_lt_one.trans (hd i).adm.p_gt_one)).mpr (hd i).hp
  have h2 : m i < 2 := by
    have h : 1 < p i := (hd i).adm.p_gt_one
    exact (div_lt_iff₀ (by linarith : 0<p i)).mpr (by linarith)
  have hP := pohoz ha han hm (by norm_num : (1:ℝ)<2) (hp i) (hc i) (hr i) hI
    (fun x => by simpa [m,show (2:ℝ)-1=1 by norm_num] using he i x)
  let A := ∫ x,ρ i x ^ m i
  let B := ∫ x,ρ i x ^ (2:ℝ)
  have hiA := pInt hm (hp i) (hc i) (hr i) hI
  have hiB := pInt (by norm_num : (1:ℝ)<2) (hp i) (hc i) (hr i) hI
  have hA : 0 < A := by
    apply (integral_pos_iff_support_of_nonneg (fun x => (Real.rpow_pos_of_pos (hp i x) (m i)).le) hiA).mpr
    have hs : Function.support (fun x => ρ i x ^ m i) = univ :=
      eq_univ_of_forall fun x => (Real.rpow_pos_of_pos (hp i x) _).ne'
    rw [hs]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have hB : 0 ≤ B := integral_nonneg fun x => (Real.rpow_pos_of_pos (hp i x) _).le
  have hBA : B ≤ (ρ i 0)^(2-m i)*A := by
    unfold A B
    rw [← integral_const_mul]
    apply integral_mono hiB (hiA.const_mul _)
    intro x
    have hx := Real.rpow_le_rpow (hp i x).le (hr i 0 x (by simp)) (sub_pos.mpr h2).le
    have hy := mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (hp i x).le (m i))
    rw [← Real.rpow_add (hp i x),sub_add_cancel] at hy
    exact hy
  change ((N:ℝ)+α)*(A+B)/2 = (N:ℝ)*(A/m i+B/2) at hP
  have hQ : (N:ℝ)*(A/m i) = (N:ℝ)/m i*A := by ring
  have hl' := mul_lt_mul_of_pos_right hi' hA
  have hg := mul_le_mul_of_nonneg_left hBA hk.le
  unfold k at hl' hg
  linarith only [hl',hg,hP,hQ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) hB]
end TF45Base
end
end PartCapturePositive

section PartCaptureStrict
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open HalfspacePolarization PolarizationOrbit PolarizationAlgebra RadialBoundary
open TfcTf000.Sub45NearNewtonSpace
open scoped InnerProductSpace

variable {N : ℕ} {α p q σ : ℝ}

-- The reflection calculation follows Tf039.P2MassPotentialOrder, adapting it
-- to the compactly supported limit density instead of a ground state.
private lemma captureRadial (hd : Domain N α p q) {f : Profile N}
    (hc : Continuous f) (hs : HasCompactSupport f)
    (hp : 0 < ∫ z, f z) (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → f y ≤ f x)
    {e : Space N} (hE : ‖e‖ = 1) :
    StrictAntiOn (fun r : ℝ => volPot α f (r • e)) (Ici 0) := by
  have hi := volInt hd.adm.1 hd.adm.2.1 hd.adm.2.2.1 hc hs
  intro a ha b _ hab
  let t : ℝ := (a+b)/2
  have ha0 : 0 ≤ a := ha
  have ht : 0 < t := by unfold t; linarith
  have hbs : b • e ∈ side e t := by
    change t < ⟪e,b • e⟫_ℝ
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hE]
    unfold t
    linarith
  have hre : reflection e t (b • e) = a • e := by
    rw [reflection_apply hE,real_inner_smul_right,real_inner_self_eq_norm_sq,hE]
    unfold t
    module
  have hcen : f =ᵐ[volume] f ∘ reflection e 0 := by
    filter_upwards with z
    have he : ‖reflection e 0 z‖ = ‖z‖ := by
      simpa only [reflection,zero_smul,sub_zero,map_zero,add_zero] using reflection_sub_norm e 0 z 0
    exact le_antisymm (hr _ _ he.le) (hr _ _ he.ge)
  have hord : ∀ᵐ z ∂volume, z ∈ side e t → f z ≤ f (reflection e t z) := by
    filter_upwards with z hz
    have hgap := cross_distance_sq_gap hE t (0:Space N) z
    simp only [zero_sub,norm_neg,inner_zero_right] at hgap
    apply hr
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    have hprod : 0 < 4*t*(⟪e,z⟫_ℝ-t) := mul_pos (by positivity) (sub_pos.mpr hz)
    nlinarith
  have hh := P2Mass.riesz_potential_reflection_strict hd.adm (show Integrable f volume from hc.integrable_of_hasCompactSupport hs)
    hp hE ht hbs hcen hord (hi _) (hi _)
  rw [hre] at hh
  exact hh

set_option maxHeartbeats 1000000 in
theorem captureStrict (hd : Domain N α p q) (hs : 0 < σ) (W : WeightedRadial N σ)
    (h0 : 1 < physical σ W 0)
    (h : ∀ x, physical σ W x = volPot α (fun y => max (physical σ W y-1) 0) x)
    (hr : ∀ x y, ‖x‖ ≤ ‖y‖ → max (physical σ W y-1) 0 ≤ max (physical σ W x-1) 0) :
    ∃ R f, Plasma α R f ∧ ∀ x, physical σ W x = volPot α f x := by
  let f := fun y => max (physical σ W y-1) 0
  have hc : Continuous f := ((physical_continuous σ W).sub continuous_const).max continuous_const
  have hf : 0 < f 0 := lt_max_of_lt_left (sub_pos.mpr h0)
  obtain ⟨A,hA,hA'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_rpow_atTop hs).eventually (eventually_gt_atTop ‖W‖))).exists
  have hfar (x : Space N) (hx : A ≤ ‖x‖) : physical σ W x < 1 := by
    have hw : ‖W‖ < weight σ x := hA'.trans_le
      (Real.rpow_le_rpow hA.le (by linarith : A ≤ 1+‖x‖) hs.le)
    have hk := (weighted_abs_le_norm σ W x).trans_lt hw
    exact (le_abs_self _).trans_lt ((mul_lt_mul_iff_right₀ (weight_pos σ x)).mp (by simpa using hk))
  have hcomp : HasCompactSupport f := by
    apply HasCompactSupport.intro' (isCompact_closedBall (0:Space N) A)
    · exact Metric.isClosed_closedBall
    intro x hx
    have hx' : A ≤ ‖x‖ := (show A < ‖x‖ by simpa using hx).le
    exact max_eq_right (sub_nonpos.mpr (hfar x hx').le)
  have hm : 0 < ∫ z, f z := by
    apply (integral_pos_iff_support_of_nonneg (fun x => le_max_right _ _)
      (hc.integrable_of_hasCompactSupport hcomp)).mpr
    exact hc.isOpen_support.measure_pos volume ⟨0,hf.ne'⟩
  let e : Space N := EuclideanSpace.single (⟨0,hd.adm.1⟩ : Fin N) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let V := fun r : ℝ => physical σ W (r • e)
  have hv : Continuous V := (physical_continuous σ W).comp (continuous_id.smul continuous_const)
  have heq (x : Space N) : physical σ W x = V ‖x‖ :=
    physical_radial σ W (by simp [norm_smul,he])
  have hv0 : 1 < V 0 := by simpa [V] using h0
  have hvA : V A < 1 := hfar _ (by simp [norm_smul,he,abs_of_pos hA])
  obtain ⟨R,hR,h1⟩ := intermediate_value_Icc' hA.le hv.continuousOn
    (show (1:ℝ) ∈ Icc (V A) (V 0) from ⟨hvA.le,hv0.le⟩)
  have hR0 : 0 < R := lt_of_le_of_ne hR.1 (by intro h'; rw [← h'] at h1; linarith)
  have hanti : StrictAntiOn V (Ici 0) := by
    intro a ha b hb hab
    unfold V
    rw [h,h]
    exact captureRadial hd hc hcomp hm hr he ha hb hab
  refine ⟨R,f,⟨hR0,hc,?_,?_,?_,?_,?_⟩,h⟩
  · intro x hx
    unfold f
    rw [heq]
    exact lt_max_of_lt_left (sub_pos.mpr (h1.ge.trans_lt (hanti (norm_nonneg x) hR0.le hx)))
  · intro x hx
    apply max_eq_right
    rw [heq]
    exact sub_nonpos.mpr ((hanti.antitoneOn hR0.le (norm_nonneg x) hx).trans h1.le)
  · intro x y hxy
    exact le_antisymm (hr _ _ hxy.ge) (hr _ _ hxy.le)
  · intro x y hx hxy
    unfold f
    rw [heq,heq]
    apply max_lt
    · exact lt_max_of_lt_left (sub_lt_sub_right (hanti (norm_nonneg x) (norm_nonneg y) hxy) 1)
    · exact lt_max_of_lt_left (sub_pos.mpr (h1.ge.trans_lt (hanti (norm_nonneg x) hR0.le hx)))
  · intro x
    exact congrArg (fun a : ℝ => max (a-1) 0) (h x)
end TF45Base
end
end PartCaptureStrict

section PartSecantCompact
open MeasureTheory TfcTf000 Filter Topology Set Metric
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open TfcTf000.Sub45NearNewtonRieszDecay
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ R : ℝ} {ρ : ℕ → Profile N} {f : Profile N}

lemma dominatedPotential (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hc : ∀ j, Continuous (ρ j))
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, |ρ i x| ≤ C*(1+‖x‖)^(-d))
    (hf : ∀ᵐ x ∂volume, Tendsto (fun j => ρ j x) atTop (𝓝 (f x))) (x : Space N) :
    Tendsto (fun j => volPot α (ρ j) x) atTop (𝓝 (volPot α f x)) := by
  obtain ⟨d,C,hd,hC,hb⟩ := hb
  have hk : Measurable (fun y : Space N => rieszKernel N α (x-y)) :=
    (rieszKernel_measurable _ _).comp (measurable_const.sub measurable_id)
  unfold volPot
  apply tendsto_integral_filter_of_dominated_convergence
    (fun y : Space N => rieszKernel N α (x-y) * (C * decay d y))
  · exact .of_forall fun j => (hk.mul (hc j).measurable).aestronglyMeasurable
  · filter_upwards [hb] with i hi
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (rieszKernel_nonneg ha han _)]
    exact mul_le_mul_of_nonneg_left (hi y) (rieszKernel_nonneg ha han _)
  · exact (densityPotential_decay hn ha han hd hC.le (rho := fun y => C * decay d y)
      (continuous_const.mul (decay_continuous d)).aestronglyMeasurable
      (fun y => by rw [Real.norm_of_nonneg (mul_nonneg hC.le (decay_pos d y).le)]) x).1
  · filter_upwards [hf] with y hy
    exact hy.const_mul _

lemma secCompact (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hs : σ+α < N) (hc : ∀ i, Continuous (ρ i))
    (hr : ∀ i x y, ‖x‖ = ‖y‖ → ρ i x = ρ i y)
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, |ρ i x| ≤ C*(1+‖x‖)^(-d))
    (U : ℕ → WeightedRadial N σ)
    (he : ∀ᶠ j in atTop, physical σ (U j) = volPot α (ρ j)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : WeightedRadial N σ, Tendsto (U ∘ φ) atTop (𝓝 V) := by
  obtain ⟨d,C,hd,hC,hb⟩ := hb
  obtain ⟨k,hk,he'⟩ := extraction_of_frequently_atTop (hb.and he).frequently
  have e (i : ℕ) : ∃ W : WeightedRadial N d, physical d W = ρ (k i) ∧ ‖W‖ ≤ C := by
    have hh (x) : weight d x * |ρ (k i) x| ≤ C := by
      rw [mul_comm]
      have hx := (he' i).1 x
      rw [Real.rpow_neg (by positivity : 0≤1+‖x‖), ← div_eq_mul_inv] at hx
      exact (le_div_iff₀ (weight_pos d x)).mp hx
    obtain ⟨W,hw⟩ := (exists_physical_iff d _).mpr ⟨hc _,hr _,C,hC.le,hh⟩
    refine ⟨W,hw,(norm_le_iff_weighted d W hC.le).mpr ?_⟩
    rw [hw]
    exact hh
  choose W hw hnorm using e
  let L := rieszMap hn ha han hd hs.le
  obtain ⟨S,hS,hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f:=L.toLinearMap) (rieszMap_isCompactOperator hn ha han hd hs) C
  obtain ⟨V,_,φ,hφ,hlim⟩ := hS.tendsto_subseq (x:=U ∘ k) (fun i => by
    refine hsub ⟨W i,by simpa using hnorm i,?_⟩
    apply physical_injective σ
    change physical σ (rieszMap hn ha han hd hs.le (W i)) = physical σ (U (k i))
    rw [physical_rieszMap,hw,(he' i).2]
    rfl)
  exact ⟨k ∘ φ,hk.comp hφ,V,hlim⟩

lemma secSub (σ : ℝ) (U V : WeightedRadial N σ) :
    physical σ (U - V) = physical σ U - physical σ V := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ V,physical_add,physical_smul,neg_one_smul,sub_eq_add_neg]

lemma secPoint {U : ℕ → WeightedRadial N σ} {W : WeightedRadial N σ}
    (hu : Tendsto U atTop (𝓝 W)) (x : Space N) :
    Tendsto (fun j => physical σ (U j) x) atTop (𝓝 (physical σ W x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun i => show ‖physical σ (U i) x - physical σ W x‖ ≤
      ‖U i-W‖ * (1 + ‖x‖)^(-σ) by
      simpa only [secSub,Pi.sub_apply,Real.norm_eq_abs] using physical_abs_le_rpow σ (U i-W) x)
  simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hu).mul_const ((1+‖x‖)^(-σ))

end TF45Base
end
end PartSecantCompact

section PartCapture
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace

theorem capture {N : ℕ} {α σ : ℝ} {p : ℕ → ℝ}
    (hd : ∀ j, Domain N α (p j) (2*p j)) (hs : 0 < σ) (tp : Tendsto p atTop (𝓝 2))
    (U : ℕ → WeightedRadial N σ) (W : WeightedRadial N σ) (hU : Tendsto U atTop (𝓝 W))
    (ρ : ℕ → Profile N) (hp : ∀ i x, 0 < ρ i x)
    (hr : ∀ i x y, ‖x‖ ≤ ‖y‖ → ρ i y ≤ ρ i x) (hc : ∀ i,Continuous (ρ i))
    (hb : ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ i in atTop, ∀ x, ρ i x ≤ C*(1+‖x‖)^(-d))
    (hl : ∀ i x, physical σ (U i) x = ρ i x^(2/p i-1)+ρ i x)
    (he : ∀ i x, physical σ (U i) x = volPot α (ρ i) x) :
    ∃ R f, Plasma α R f ∧ ∀ x, physical σ W x = volPot α f x := by
  let f := fun y => max (physical σ W y-1) 0
  have hf (x) : Tendsto (fun i => ρ i x) atTop (𝓝 (f x)) :=
    reactLim hd tp (secPoint hU x) (fun i => hp i x) (fun i => hl i x)
  apply captureStrict (hd 0) hs W
  · by_contra! h
    have h0 : f 0 = 0 := max_eq_right (sub_nonpos.mpr h)
    exact capturePositive hd tp ρ hp hr hc hb (fun i x => (he i x).symm.trans (hl i x))
      (by simpa only [h0] using hf 0)
  · intro x
    have ha := (hd 0).adm
    have hlim := dominatedPotential (ρ:=ρ) (f:=f) ha.1 ha.2.1 ha.2.2.1 hc
      (by simpa [abs_of_pos (hp _ _)] using hb) (.of_forall hf) x
    exact tendsto_nhds_unique ((secPoint hU x).congr (fun i => he i x)) hlim
  · intro x y hxy
    exact le_of_tendsto_of_tendsto (hf y) (hf x) (.of_forall fun i => hr i _ _ hxy)
end TF45Base
end
end PartCapture

section PartSequence
noncomputable section
namespace TF45Base
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonScalar
variable {N : ℕ} {α p q σ : ℝ}

variable {P Q : ℕ → ℝ} {V : ℕ → Profile N}

set_option maxHeartbeats 900000 in
theorem goodDecay
    (hd : ∀ j, Domain N α (P j) (Q j))
    (hp : 0<p) (hm : 2/p < 2*(N:ℝ)/(N+α)) (hn : 2*(N:ℝ)/(N+α) < q/p)
    (tp : Tendsto P atTop (𝓝 p)) (tq : Tendsto Q atTop (𝓝 q))
    (hg : ∀ j, Good N α (P j) (Q j) (V j)) :
    ∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ j in atTop, ∀ x,
      source N α (P j) (Q j) (V j) x ≤ C*(1+‖x‖)^(-d) := by
  let ρ j := source N α (P j) (Q j) (V j)
  have h (j) : Density N α (P j) (Q j) (V j) (ρ j) := (hg j).regular.density (hd j)
  have hb : ∀ η : ℝ, 0<η → ∃ R : ℝ, 1≤R ∧ ∀ᶠ i in atTop, ∀ x, R≤‖x‖ → ρ i x≤η := by
    intro η hη
    obtain ⟨R,hR,hr⟩ := uniformRadius (hd 0).adm.1 (hd 0).adm.2.1 (hd 0).low hη
    refine ⟨R,hR,.of_forall ?_⟩
    intro j x hx
    obtain ⟨u,v,T,hu,hv,ht,hneg⟩ := hg j
    unfold ρ
    rw [source_eq (hd j) hu hv]
    exact hr ⟨N,α,P j,Q j⟩ rfl rfl (hd j).adm (hd j).hp (hd j).hq u v T hu
      (N11.weight (hd j).adm (hd j).hp (hd j).hq (hd j).low hu) ht hneg x hx
  have he j x := ((h j).eqn x).symm.trans ((h j).law x)
  have tm : Tendsto (fun j => 2/P j) atTop (𝓝 (2/p)) := tendsto_const_nhds.div tp hp.ne'
  have tn : Tendsto (fun j => Q j/P j) atTop (𝓝 (q/p)) := tq.div tp hp.ne'
  have e j := (hd j).exp
  have h1 j := (h j).moment (e j).1
  have h2 j := (h j).moment ((e j).1.trans (e j).2.1)
  obtain ⟨B,hB,hb'⟩ := allBounds (hd 0).adm.1 (hd 0).adm.2.1 (hd 0).adm.2.2.1 hm hn tm tn
    e ρ (fun i => (h i).pos) (fun i => (h i).anti) (fun i => (h i).cont)
    (fun i => (h i).mass) h1 h2 (fun i => (h i).row) he hb
  exact peakDecay (hd 0).adm.1 (hd 0).adm.2.1 (hd 0).adm.2.2.1 hm tm
    (n:=fun j => Q j/P j) e ρ (fun i => (h i).pos) (fun i => (h i).anti)
    h1 (fun i => (h i).row) he ⟨B,hB,hb'.mono fun _ hi => ⟨hi.1,hi.2.2⟩⟩

theorem goodCompact
    (hd : ∀ j, Domain N α (P j) (Q j))
    (hp : 0<p) (hm : 2/p < 2*(N:ℝ)/(N+α)) (hn : 2*(N:ℝ)/(N+α) < q/p)
    (tp : Tendsto P atTop (𝓝 p)) (tq : Tendsto Q atTop (𝓝 q))
    (hs : σ+α<N) (U : ℕ → WeightedRadial N σ)
    (hg : ∀ j, Good N α (P j) (Q j) (physical σ (U j))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : WeightedRadial N σ, Tendsto (U ∘ φ) atTop (𝓝 W) := by
  have h i := (hg i).regular.density (hd i)
  exact compactExisting (hd 0).adm.1 (hd 0).adm.2.1 (hd 0).adm.2.2.1 hs _
    (fun i => (h i).cont) (fun i x y e => le_antisymm ((h i).anti y x e.ge) ((h i).anti x y e.le))
    (fun i x => ((h i).pos x).le) (goodDecay hd hp hm hn tp tq hg) U (fun i => (h i).eqn)

theorem Good.weighted {W : Profile N} (d : Domain N α p q) (hs : σ+α<N)
    (hg : Good N α p q W) : ∃ U : WeightedRadial N σ, physical σ U = W := by
  have h := hg.regular.density d
  obtain ⟨k,C,hk,hC,hb⟩ := goodDecay (fun _ => d) (zero_lt_one.trans d.adm.p_gt_one)
    d.critical.1 d.critical.2 tendsto_const_nhds tendsto_const_nhds (V:=fun _ => W) (fun _ => hg)
  obtain ⟨U,hu⟩ := singlePotential d.adm.1 d.adm.2.1 d.adm.2.2.1 hs hk hC _ h.cont
    (fun x y e => le_antisymm (h.anti y x e.ge) (h.anti x y e.le)) (fun x => (h.pos x).le)
    hb.exists.choose_spec
  exact ⟨U,funext fun x => (hu x).trans (h.eqn x).symm⟩
end TF45Base
end
end PartSequence

section PartEdgeLimit
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace
namespace TF45Base
variable {N : ℕ} {α σ : ℝ}

theorem edgeDomain {p q t : ℝ} (d : Domain N α p q) (ht : t ∈ Ioo p 2) :
    Domain N α t (2*t) := by
  have hn : 1 ≤ N := d.adm.1
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have ha : 0 < α := d.adm.2.1
  have han : α < N := d.adm.2.2.1
  have hp : 0 < t := (zero_lt_one.trans d.adm.p_gt_one).trans ht.1
  refine ⟨⟨hn,ha,han,lt_trans d.adm.2.2.2.1 ht.1,?_⟩,d.low,ht.2,le_rfl⟩
  change 2*(N:ℝ)*t / (N+α) < 2*t
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

theorem edgeLimit {p : ℕ → ℝ} (hd : ∀ j, Domain N α (p j) (2*p j))
    (hs : 0 < σ) (hs' : σ+α<N) (tp : Tendsto p atTop (𝓝 2))
    (U : ℕ → WeightedRadial N σ) (hg : ∀ i, Good N α (p i) (2*p i) (physical σ (U i))) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : WeightedRadial N σ, Tendsto (U ∘ φ) atTop (𝓝 W) ∧
      ∃ R f, Plasma α R f ∧ ∀ x, physical σ W x = volPot α f x := by
  have ha : 0 < α := (hd 0).adm.2.1
  have han : α < N := (hd 0).adm.2.2.1
  have hsum : 0 < (N:ℝ)+α := by positivity
  have hm : (2:ℝ)/2 < 2*N/(N+α) := (lt_div_iff₀ hsum).mpr (by linarith)
  have hn : 2*(N:ℝ)/(N+α) < 2*2/2 := (div_lt_iff₀ hsum).mpr (by linarith)
  have tq := tp.const_mul 2
  obtain ⟨φ,hφ,W,hW⟩ := goodCompact hd (by norm_num) hm hn tp tq hs' U hg
  refine ⟨φ,hφ,W,hW,?_⟩
  let ρ (i : ℕ) := source N α (p (φ i)) (2*p (φ i)) (physical σ (U (φ i)))
  have hd' (i) := hd (φ i)
  have hg' (i) := hg (φ i)
  have t := tp.comp hφ.tendsto_atTop
  have hh i := (hg' i).regular.density (hd' i)
  refine capture hd' hs t (U ∘ φ) W hW ρ (fun i => (hh i).pos)
    (fun i => (hh i).anti) (fun i => (hh i).cont)
    (goodDecay hd' (by norm_num) hm hn t (t.const_mul 2) hg') ?_ (fun i => (hh i).eqn)
  intro i x
  have hi : 0 < p (φ i) := zero_lt_one.trans (hd' i).adm.p_gt_one
  have h := (hh i).law x
  rw [mul_div_cancel_right₀ _ hi.ne',show (2:ℝ)-1=1 by norm_num,Real.rpow_one] at h
  exact h
end TF45Base
end
end PartEdgeLimit

section PartSecantScalar
open MeasureTheory TfcTf000 Filter Topology Set
open TfcTf000.Sub45NearNewtonScalar
noncomputable section
namespace TF45Base
variable {N : ℕ} {α p x : ℝ}

open TfcTf000.Sub45NewtonReaction TfcTf000.Sub45NewtonPrimitive TfcTf000.Sub45NewtonSourceAsymptotics
  TfcTf000.Sub45NewtonKernelCoefficient TfcTf000.BoundaryScalar

lemma secLaw (hd : Domain N α p (2*p)) (hx : 0 < x) :
    let a := signedReaction ⟨N,α,p,2*p⟩ x
    0 < a ∧ x = a^(2/p-1) + a := by
  have hh : sourceLevel ⟨N,α,p,2*p⟩ < x := by simpa [sourceLevel,hd.hp] using hx
  obtain ⟨hs,he,_⟩ := sourceAmplitude_branch_properties hd.adm hh
  have hp : 0 < p := hd.adm.p_pos
  dsimp only
  rw [signedReaction_of_pos _ hx,sourceReaction_eq_amplitude_power]
  simp only [boundaryNonlinearity,show 2*p-p=p by ring] at he
  refine ⟨Real.rpow_pos_of_pos hs _,?_⟩
  rw [← Real.rpow_mul hs.le,show p*(2/p-1)=2-p by field_simp]
  exact he.symm

lemma secDeriv (hd : Domain N α p (2*p)) (hx : 0 < x) :
    let a := signedReaction ⟨N,α,p,2*p⟩ x
    signedReactionDerivative ⟨N,α,p,2*p⟩ x =
      (1 + (2/p-1)*a^(2/p-1-1))⁻¹ := by
  let a := signedReaction ⟨N,α,p,2*p⟩
  let b := signedReactionDerivative ⟨N,α,p,2*p⟩ x
  have hb : HasDerivAt a b x := signedReaction_hasDerivAt hd.adm hd.hp x
  have hy : 0 < a x := (secLaw hd hx).1
  have hh : HasDerivAt (fun x : ℝ => x) (b*(2/p-1)*a x^(2/p-1-1)+b) x := by
    apply ((hb.rpow_const (p := 2/p-1) (Or.inl hy.ne')).add hb).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy'
    exact (secLaw hd hy').2
  have he := hh.unique (hasDerivAt_id' x)
  change b = (1 + (2/p-1)*a x^(2/p-1-1))⁻¹
  exact eq_inv_of_mul_eq_one_left (by rw [mul_add,mul_one,← mul_assoc,add_comm]; exact he)

lemma secUnit (hd : Domain N α p (2*p)) (x : ℝ) :
    |signedReactionDerivative ⟨N,α,p,2*p⟩ x| ≤ 1 := by
  by_cases hx : 0 < x
  · rw [secDeriv hd hx]
    have h₀ : 0 < p := hd.adm.p_pos
    have h₁ := sub_pos.mpr ((one_lt_div h₀).mpr hd.hp)
    have h₂ := (secLaw hd hx).1
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  rw [signedReactionDerivative_of_nonpos _ (not_lt.mp hx),abs_zero]
  exact zero_le_one

lemma secPower (hd : Domain N α p (2*p)) (hx : 0 < x) :
    |signedReactionDerivative ⟨N,α,p,2*p⟩ x| ≤ p/(2-p)*x^(p/(2-p)-1) := by
  have h₀ : 0 < p := hd.adm.p_pos
  have h₁ := sub_pos.mpr hd.hp
  let b := sourceAmplitude ⟨N,α,p,2*p⟩ x
  have h₂ : 0 < b := (sourceAmplitude_branch_properties hd.adm
    (show sourceLevel ⟨N,α,p,2*p⟩ < x by simpa [sourceLevel,hd.hp] using hx)).1
  have h₃ := sub_nonneg.mpr (densityExponent_gt_one hd.adm hd.hp).le
  simp only [sourceDensityExponent] at h₃
  have e := sourceReaction_deriv_scaled_eq hd.adm hd.hp hx
  simp only [sourceDensityExponent,show 2*p-p=p by ring] at e
  rw [signedReactionDerivative_of_pos _ hx,(div_eq_iff (Real.rpow_pos_of_pos hx _).ne').mp e]
  rw [← show b = sourceAmplitude ⟨N,α,p,2*p⟩ x from rfl]
  rw [abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left h₀.le h₁ ?_) (by positivity)
  exact (le_add_of_nonneg_right (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow
      (le_add_of_nonneg_right (by positivity)) h₃))

end TF45Base
end
end PartSecantScalar

section PartSecantSlope
open MeasureTheory TfcTf000 Filter Topology Set
open TfcTf000.Sub45NearNewtonScalar
noncomputable section
namespace TF45Base
variable {N : ℕ} {α : ℝ} {p v : ℕ → ℝ} {w : ℝ}

private lemma powTop (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2)) :
    Tendsto (fun j => p j/(2-p j)) atTop atTop := by
  have ht : Tendsto (fun j => 2-p j) atTop (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hp.const_sub 2,?_⟩
    exact .of_forall fun j => sub_pos.mpr (hd j).hp
  apply tendsto_atTop_mono _ (tendsto_inv_nhdsGT_zero.comp ht)
  intro j
  simp only [Function.comp_apply]
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (sub_nonneg.mpr (hd j).hp.le)) (hd j).adm.p_gt_one.le

private lemma powDecay {b : ℝ} (hb : 0 < b) (hu : b < 1) (hl : Tendsto v atTop atTop) :
    Tendsto (fun n => v n * b^(v n - 1)) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log b)
    (neg_pos.mpr (Real.log_neg hb hu))).comp hl).div_const b
  simpa only [Function.comp_def,Real.rpow_one,neg_neg,Real.rpow_sub_one hb.ne',
    Real.rpow_def_of_pos hb,zero_div,mul_div_assoc] using h

lemma secBound (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    {k : ℝ} (hk : 0 < k) :
    ∀ᶠ j in atTop, ∀ x : ℝ, |signedReactionDerivative ⟨N,α,p j,2*p j⟩ x| ≤ (2*|x|)^k := by
  have ht := powTop hd hp
  have lim := powDecay (b:=1/2) (by norm_num) (by norm_num) ht
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one),ht.eventually_ge_atTop (k+1)]
    with j hj he x
  by_cases hx : 0 < x
  · rw [abs_of_pos hx]
    by_cases hl : x ≤ 1/2
    · apply (secPower (hd j) hx).trans
      have hu : 0 < p j := (hd j).adm.p_pos
      have hn := (hd j).hp
      let y := p j / (2-p j) - 1
      have h₁ : 0 ≤ y-k := by unfold y; linarith
      have h₂ : 2*x ≤ 1 := by linarith
      have h₃ : (2*x)^y ≤ (2*x)^k := Real.rpow_le_rpow_of_exponent_ge
        (by positivity) h₂ (sub_nonneg.mp h₁)
      calc
        _ = p j / (2-p j) * (1/2:ℝ)^y * (2*x)^y := by
          rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ)≤1/2) (by positivity),
            show 1/2*(2*x)=x by ring]
        _ ≤ 1 * (2*x)^k := mul_le_mul hj.le h₃ (by positivity) zero_le_one
        _ = _ := one_mul _
    exact (secUnit (hd j) x).trans (Real.one_le_rpow (by linarith) hk.le)
  rw [signedReactionDerivative_of_nonpos _ (not_lt.mp hx),abs_zero]
  positivity

lemma secBelow (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hv : Tendsto v atTop (𝓝 w)) (hw : w < 1) :
    Tendsto (fun j => signedReactionDerivative ⟨N,α,p j,2*p j⟩ (v j)) atTop (𝓝 0) := by
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hw zero_lt_one)
  have ht := powTop hd hp
  have lim := powDecay (lt_of_le_of_lt (le_max_right _ _) hb) hb' ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [hv.eventually (gt_mem_nhds ((le_max_left _ _).trans_lt hb)),
    ht.eventually_ge_atTop 1] with j hj he
  have hu : 0 < p j := (hd j).adm.p_pos
  have hn := (hd j).hp
  have hb₀ := (le_max_right _ _).trans_lt hb
  rw [Real.norm_eq_abs]
  by_cases hx : 0 < v j
  · exact (secPower (hd j) hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.le hj.le (sub_nonneg.mpr he)) (by positivity))
  rw [signedReactionDerivative_of_nonpos _ (not_lt.mp hx),abs_zero]
  positivity

lemma secAbove (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hv : Tendsto v atTop (𝓝 w)) (hw : 1 < w) :
    Tendsto (fun j => signedReactionDerivative ⟨N,α,p j,2*p j⟩ (v j)) atTop (𝓝 1) := by
  let b := min (w-1) 1 / 2
  have hb : 0 < b := by unfold b; have := sub_pos.mpr hw; positivity
  have hb' : b < 1 := by unfold b; linarith [min_le_right (w-1) 1]
  have hb'' : 1+b < w := by unfold b; linarith [min_le_left (w-1) 1]
  let d := fun j => 2/p j-1
  have ht : Tendsto d atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(2:ℝ))).div hp (by norm_num)).sub_const 1
  have lim := ht.mul ((tendsto_const_nhds (x:=b)).rpow (ht.sub_const 1) (.inl hb.ne'))
  rw [zero_mul] at lim
  have ll := (lim.const_add 1).inv₀ (by norm_num)
  rw [add_zero,inv_one] at ll
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ll tendsto_const_nhds ?_
    (.of_forall fun j => (le_abs_self _).trans (secUnit (hd j) _))
  filter_upwards [hv.eventually (lt_mem_nhds hb''),ht.eventually (gt_mem_nhds zero_lt_one)]
    with j hj hj'
  have hx : 0 < v j := by linarith
  obtain ⟨ha,he⟩ := secLaw (hd j) hx
  have h₀ : 0 < p j := (hd j).adm.p_pos
  have h₁ : 0 < d j := sub_pos.mpr ((one_lt_div h₀).mpr (hd j).hp)
  have h₂ : b ≤ signedReaction ⟨N,α,p j,2*p j⟩ (v j) := by
    by_contra! hh
    have hs := Real.rpow_le_one ha.le (hh.trans hb').le h₁.le
    unfold d at hs
    linarith
  rw [secDeriv (hd j) hx]
  unfold d at *
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hb h₂ (sub_nonpos.mpr hj'.le)) h₁.le) _

end TF45Base
end
end PartSecantSlope

section PartSecantRows
open MeasureTheory TfcTf000 Filter Topology Set Metric
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open TfcTf000.Sub45NearNewtonRieszDecay
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ R : ℝ} {ρ : ℕ → Profile N} {f : Profile N}

open TfcTf000.Sub45NearNewtonScalar
variable {p : ℝ} {U V : WeightedRadial N σ}
lemma secMid (hd : Domain N α p (2*p)) (u v : ℝ) :
    let P : Parameters := ⟨N,α,p,2*p⟩
    ∃ r, (min u v ≤ r ∧ r ≤ max u v) ∧
      signedReaction P u - signedReaction P v = signedReactionDerivative P r * (u-v) := by
  intro P
  have h (a b : ℝ) (hab : a < b) :
      ∃ r ∈ Ioo a b, signedReaction P b - signedReaction P a =
        signedReactionDerivative P r * (b-a) := by
    have hh : ∀ x, HasDerivAt (signedReaction P) (signedReactionDerivative P x) x :=
      signedReaction_hasDerivAt hd.adm hd.hp
    obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope (signedReaction P)
      (signedReactionDerivative P) hab (continuous_iff_continuousAt.mpr
        (fun x => (hh x).continuousAt)).continuousOn (fun x _ => hh x)
    exact ⟨r,hr,((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp he).symm⟩
  rcases lt_trichotomy u v with h₁|h₁|h₁
  · obtain ⟨r,hr,he⟩ := h u v h₁
    exact ⟨r,⟨(min_le_left _ _).trans hr.1.le,hr.2.le.trans (le_max_right _ _)⟩,
      by rw [← neg_sub v u,mul_neg,← he,neg_sub]⟩
  · exact ⟨u,⟨min_le_left _ _,le_max_left _ _⟩,by simp [h₁]⟩
  obtain ⟨r,hr,he⟩ := h v u h₁
  exact ⟨r,⟨(min_le_right _ _).trans hr.1.le,hr.2.le.trans (le_max_left _ _)⟩,he⟩

def secD (U V : WeightedRadial N σ) : WeightedRadial N σ := ‖U-V‖⁻¹ • (U-V)
def secF (α p : ℝ) (U V : WeightedRadial N σ) (x : Space N) :=
  ‖U-V‖⁻¹ * (signedReaction ⟨N,α,p,2*p⟩ (physical σ U x) -
    signedReaction ⟨N,α,p,2*p⟩ (physical σ V x))

lemma secId (hd : Domain N α p (2*p)) (U V : WeightedRadial N σ) (x : Space N) :
    ∃ r, (min (physical σ U x) (physical σ V x) ≤ r ∧
      r ≤ max (physical σ U x) (physical σ V x)) ∧
    secF α p U V x = signedReactionDerivative ⟨N,α,p,2*p⟩ r * physical σ (secD U V) x := by
  obtain ⟨r,hr,he⟩ := secMid hd (physical σ U x) (physical σ V x)
  refine ⟨r,hr,?_⟩
  simp only [secF,secD,he,physical_smul,secSub,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma secNorm (h : U ≠ V) : ‖secD U V‖ = 1 := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [secD,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']

lemma secCont (hd : Domain N α p (2*p)) (U : WeightedRadial N σ) :
    Continuous (fun x => signedReaction ⟨N,α,p,2*p⟩ (physical σ U x)) :=
  (continuous_iff_continuousAt.mpr fun x =>
    (signedReaction_hasDerivAt hd.adm hd.hp x).continuousAt).comp (physical_continuous σ U)

lemma secRow {k M r : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hb : ∀ x : ℝ, |signedReactionDerivative ⟨N,α,p,2*p⟩ x| ≤ (2*|x|)^k)
    (x : Space N) (hu : ‖U‖ ≤ M) (hv : ‖V‖ ≤ M)
    (hr : min (physical σ U x) (physical σ V x) ≤ r ∧
      r ≤ max (physical σ U x) (physical σ V x)) :
    |signedReactionDerivative ⟨N,α,p,2*p⟩ r| ≤ (2*M)^k * (1+‖x‖)^(-(σ*k)) := by
  have le {W : WeightedRadial N σ} (h : ‖W‖ ≤ M) := abs_le.mp
    ((physical_abs_le_rpow σ W x).trans (mul_le_mul_of_nonneg_right h (by positivity)))
  have hr' := abs_le.mpr ⟨(le_min (le hu).1 (le hv).1).trans hr.1,
    hr.2.trans (max_le (le hu).2 (le hv).2)⟩
  refine (hb r).trans ((Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hr' (show 0 ≤ (2:ℝ) by norm_num)) hk.le).trans_eq ?_)
  rw [← mul_assoc,Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity),neg_mul]

lemma secRowInt (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hd : Domain N α p (2*p)) {k M : ℝ} (hk : 0 < k) (hM : 0 < M)
    (hs : 0 < σ) (hd' : (N:ℝ) < σ*k)
    (hb : ∀ x : ℝ, |signedReactionDerivative ⟨N,α,p,2*p⟩ x| ≤ (2*|x|)^k)
    (hu : ‖U‖ ≤ M) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y) *
      signedReaction ⟨N,α,p,2*p⟩ (physical σ U y)) volume := by
  refine (densityPotential_decay hn ha han hd' (M := (2*M)^k*M) (by positivity)
    (secCont hd U).aestronglyMeasurable ?_ x).1
  intro y
  obtain ⟨r,hr,he⟩ := secMid hd (physical σ U y) (physical σ (0 : WeightedRadial N σ) y)
  have h := secRow hk hM hb y hu (show ‖(0:WeightedRadial N σ)‖ ≤ M by simpa using hM.le) hr
  have h' := (physical_abs_le_rpow σ U y).trans
    (mul_le_of_le_one_right (norm_nonneg U) (decay_le_one hs.le y))
  simp only [physical_zero,Pi.zero_apply,signedReaction_of_nonpos _ le_rfl,sub_zero] at he
  rw [Real.norm_eq_abs,he,abs_mul,mul_right_comm ((2*M)^k) M]
  exact mul_le_mul h (h'.trans hu) (abs_nonneg _) ((abs_nonneg _).trans h)

end TF45Base
end
end PartSecantRows

section PartSecantBounds
open MeasureTheory TfcTf000 Filter Topology Set Metric
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open TfcTf000.Sub45NearNewtonRieszDecay
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ R : ℝ} {ρ : ℕ → Profile N} {f : Profile N}

open TfcTf000.Sub45NearNewtonScalar
variable {p : ℕ → ℝ} {U V : ℕ → WeightedRadial N σ} {W : WeightedRadial N σ}

lemma secData (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (hs : 0 < σ)
    (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hu : Tendsto U atTop (𝓝 W)) (hv : Tendsto V atTop (𝓝 W))
    (fu : ∀ j, Fixed N α (p j) (2*p j) (physical σ (U j)))
    (fv : ∀ j, Fixed N α (p j) (2*p j) (physical σ (V j))) (ne : ∀ j, U j ≠ V j) :
    let S := fun j => secF α (p j) (U j) (V j)
    (∀ j, Continuous (S j)) ∧ (∀ j x y, ‖x‖=‖y‖ → S j x = S j y) ∧
      (∃ d C : ℝ, (N:ℝ)<d ∧ 0<C ∧ ∀ᶠ j in atTop, ∀ x, |S j x| ≤ C*(1+‖x‖)^(-d)) ∧
      (∀ᶠ j in atTop, physical σ (secD (U j) (V j)) = volPot α (S j)) := by
  intro S
  let M := ‖W‖+1
  have hM : 0<M := by unfold M; positivity
  let k := ((N:ℝ)+1)/σ
  have hk : 0<k := by unfold k; positivity
  have hg : (N:ℝ)<σ*k := by
    unfold k
    rw [mul_div_cancel₀ _ hs.ne']
    linarith
  have uu := hu.norm.eventually (gt_mem_nhds (show ‖W‖ < M by unfold M; linarith))
  have vv := hv.norm.eventually (gt_mem_nhds (show ‖W‖ < M by unfold M; linarith))
  refine ⟨fun j => continuous_const.mul ((secCont (hd j) (U j)).sub (secCont (hd j) (V j))),
    ?_, ⟨σ*k,(2*M)^k,hg,by positivity,?_⟩,?_⟩
  · intro j x y hxy
    simp only [S,secF,physical_radial σ (U j) hxy,physical_radial σ (V j) hxy]
  · filter_upwards [secBound hd hp hk,uu,vv] with j hb a b
    intro x
    obtain ⟨r,hr,he⟩ := secId (hd j) (U j) (V j) x
    have hh := (physical_abs_le_rpow σ (secD (U j) (V j)) x).trans
      (mul_le_of_le_one_right (norm_nonneg _) (decay_le_one hs.le x))
    rw [secNorm (ne j)] at hh
    unfold S
    rw [he,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans (secRow hk hM hb x a.le b.le hr)
  · filter_upwards [secBound hd hp hk,uu,vv] with j hb a b
    funext x
    have ii := secRowInt hn ha han (hd j) hk hM hs hg hb a.le x
    have ii' := secRowInt hn ha han (hd j) hk hM hs hg hb b.le x
    simp only [secD,physical_smul,secSub,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,S,volPot,secF]
    rw [fu j x,fv j x,← integral_sub ii ii',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    ring

end TF45Base
end
end PartSecantBounds

section PartSecant
open MeasureTheory TfcTf000 Filter Topology Set Metric
open TfcTf000.Sub45NearNewtonSpace TfcTf000.Sub45NearNewtonRieszMap TfcTf000.Sub45NearNewtonRieszCompact
open TfcTf000.Sub45NearNewtonRieszDecay
noncomputable section
namespace TF45Base
variable {N : ℕ} {α σ R : ℝ} {ρ : Profile N}

open TfcTf000.Sub45NearNewtonScalar
variable {p : ℕ → ℝ} {U V : ℕ → WeightedRadial N σ} {W : WeightedRadial N σ}

lemma secantPoint (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hu : Tendsto U atTop (𝓝 W)) (hv : Tendsto V atTop (𝓝 W))
    (hw : physical σ W = volPot α ρ) (h : Plasma α R ρ)
    {D : WeightedRadial N σ} (ht : Tendsto (fun j => secD (U j) (V j)) atTop (𝓝 D)) :
    ∀ᵐ x ∂volume, Tendsto (fun j => secF α (p j) (U j) (V j) x) atTop
      (𝓝 ((ball (0 : Space N) R).indicator (physical σ D) x)) := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hr : ∀ᵐ x : Space N ∂volume, ‖x‖ ≠ R := by
    rw [ae_iff]
    refine measure_mono_null ?_ (Measure.addHaar_sphere volume (0:Space N) R)
    intro x hx
    rw [mem_sphere,dist_zero_right]
    exact not_not.mp hx
  filter_upwards [hr] with x hx
  choose r h₁ h₂ using fun j => secId (hd j) (U j) (V j) x
  have hl := (secPoint hu x).min (secPoint hv x)
  have hh := (secPoint hu x).max (secPoint hv x)
  rw [min_self] at hl
  rw [max_self] at hh
  have tr := tendsto_of_tendsto_of_tendsto_of_le_of_le hl hh (fun i => (h₁ i).1)
    (fun i => (h₁ i).2)
  simp_rw [h₂]
  rcases lt_or_gt_of_ne hx with h₀|h₀
  · have hp' : 1 < physical σ W x := by rw [hw]; linarith [h.inside h₀,h.pos x h₀]
    rw [indicator_of_mem (by simpa using h₀ : x ∈ ball (0:Space N) R)]
    simpa only [one_mul] using (secAbove hd hp tr hp').mul (secPoint ht x)
  have hp' : physical σ W x < 1 := by
    rw [hw]
    simpa only [h.out x h₀.le,sub_zero] using h.outer hn ha han x h₀
  rw [indicator_of_notMem (by simpa using not_lt.mpr h₀.le : x ∉ ball (0:Space N) R)]
  simpa only [zero_mul] using (secBelow hd hp tr hp').mul (secPoint ht x)

theorem secantExit (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (hs : 0 < σ)
    (hst : σ+α<N) (hd : ∀ j, Domain N α (p j) (2*p j)) (hp : Tendsto p atTop (𝓝 2))
    (hu : Tendsto U atTop (𝓝 W)) (hv : Tendsto V atTop (𝓝 W))
    (fu : ∀ j, Fixed N α (p j) (2*p j) (physical σ (U j)))
    (fv : ∀ j, Fixed N α (p j) (2*p j) (physical σ (V j)))
    (ne : ∀ j, U j ≠ V j) (hw : physical σ W = volPot α ρ) (h : Plasma α R ρ) : False := by
  obtain ⟨hc,hr,hb,he⟩ := secData hn ha han hs hd hp hu hv fu fv ne
  obtain ⟨φ,hφ,D,ht⟩ := secCompact hn ha han hst hc hr hb (fun j => secD (U j) (V j)) he
  have pt := hφ.tendsto_atTop
  have lim := secantPoint hn ha han (fun j => hd (φ j)) (hp.comp pt) (hu.comp pt) (hv.comp pt)
    hw h ht
  obtain ⟨d,C,hg,hC,hb⟩ := hb
  have eqn (x : Space N) : physical σ D x =
      volPot α ((ball (0 : Space N) R).indicator (physical σ D)) x := by
    have kl := dominatedPotential hn ha han (fun j => hc (φ j))
      ⟨d,C,hg,hC,pt.eventually hb⟩ lim x
    apply tendsto_nhds_unique (secPoint ht x)
    refine kl.congr' ?_
    filter_upwards [pt.eventually he] with j hj
    exact (congrFun hj x).symm
  have e := anchorMode hn ha han h (physical_continuous σ D)
    (fun _ _ hh => physical_radial σ D hh) eqn
  have hz : D = 0 := physical_injective σ (e.trans (physical_zero σ).symm)
  have o : ‖D‖ = 1 := tendsto_nhds_unique ht.norm
    (tendsto_const_nhds.congr' (.of_forall fun j => (secNorm (ne (φ j))).symm))
  simp [hz] at o

end TF45Base
end
end PartSecant

section PartEdge
noncomputable section
open MeasureTheory Filter Topology Set TfcTf000
open TfcTf000.Sub45NearNewtonSpace
namespace TF45Base

theorem edge {N : ℕ} {α p q σ : ℝ}
    (d : Domain N α p q) (hs : 0 < σ) (hs' : σ+α<N) :
    ∃ t : ℝ, p<t ∧ t<2 ∧ ∀ X Y : WeightedRadial N σ,
      Good N α t (2*t) (physical σ X) → Good N α t (2*t) (physical σ Y) → X=Y := by
  by_contra! hn
  obtain ⟨P,_,hP,tp⟩ := exists_seq_strictMono_tendsto' d.hp
  have hd (j) := edgeDomain d (hP j)
  choose X Y hx hy hne using fun j => hn (P j) (hP j).1 (hP j).2
  obtain ⟨φ,hφ,V,hv,R,f,hf,hV⟩ := edgeLimit hd hs hs' tp X hx
  obtain ⟨ψ,hψ,W,hw,S,g,hg,hW⟩ := edgeLimit (fun j => hd (φ j)) hs hs'
    (tp.comp hφ.tendsto_atTop) (Y ∘ φ) (fun j => hy (φ j))
  have hfg := anchor d.adm.1 d.adm.2.1 d.adm.2.2.1 hf hg
  subst g
  have hVW : W = V := physical_injective σ ((funext hW).trans (funext hV).symm)
  subst W
  let k := φ ∘ ψ
  exact secantExit d.adm.1 d.adm.2.1 d.adm.2.2.1 hs hs' (p:=P ∘ k)
    (U:=X ∘ k) (V:=Y ∘ k) (fun i => hd (k i)) (tp.comp (hφ.comp hψ).tendsto_atTop)
    (hv.comp hψ.tendsto_atTop) hw
    (fun i => (hx (k i)).regular.fixed (hd (k i)))
    (fun i => (hy (k i)).regular.fixed (hd (k i)))
    (fun i => hne (k i)) (funext hV) hf
end TF45Base
end
end PartEdge
end Prior45BaseEdge
