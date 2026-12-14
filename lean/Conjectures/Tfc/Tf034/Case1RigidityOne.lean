import Conjectures.Tfc.Tf031.Rigidity

namespace Tf034Case1

section
open MeasureTheory Metric Set Filter Function Topology Real
open TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open TfcTf000.NewtonRepresentation
open TfcTf000.HalfspacePolarization TfcTf000.PolarizationOrbit
open TfcTf000.PolarizationAlgebra TfcTf000.P2Mass
open Tf031Proof.Height035 Tf031Proof.Transfer031
open scoped ENNReal RealInnerProductSpace
noncomputable section

private def equivOne : Space 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private theorem equivOne_measurePreserving :
    MeasurePreserving equivOne (volume : Measure (Space 1)) (volume : Measure ℝ) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
    (volume_preserving_funUnique (Fin 1) ℝ)

private theorem equivOne_apply (y : Space 1) : equivOne y = y 0 := rfl

private theorem norm_spaceOne (y : Space 1) : ‖y‖ = |y 0| := by
  have hsq : ‖y‖ ^ 2 = |y 0| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg y) (abs_nonneg _)).mp hsq

private theorem pot_one_eq_interval {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    {e : Space 1} (he : ‖e‖ = 1) (x : ℝ) :
    IntegrableOn (fun t : ℝ => |x * e 0 - t| ^ (α - 1)) (Ioc (-R) R) ∧
      pot 1 α R (x • e) = rieszConstant 1 α * ∫ t in (-R)..R, |x - t| ^ (α - 1) := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  have hc : 0 < rieszConstant 1 α := rieszConstant_pos hα hαN
  let g : ℝ → ℝ :=
    (Ioo (-R) R).indicator (fun t => rieszConstant 1 α * |x * e 0 - t| ^ (α - 1))
  have hcomp : potTerm 1 α R (x • e) = g ∘ equivOne := by
    funext y
    change rieszKernel 1 α (x • e - y) * ballIndicator 1 R y = g (y 0)
    have hmem : y ∈ Metric.ball (0 : Space 1) R ↔ y 0 ∈ Ioo (-R) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_spaceOne, abs_lt, mem_Ioo]
    dsimp only [g, ballIndicator]
    by_cases hy : y 0 ∈ Ioo (-R) R
    · rw [indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, mul_one,
        rieszKernel_eq_norm_rpow hαN]
      dsimp only
      rw [norm_spaceOne]
      have hcoord : (x • e - y) 0 = x * e 0 - y 0 := rfl
      rw [hcoord]
      norm_num
    · rw [indicator_of_notMem (mt hmem.mp hy), indicator_of_notMem hy, mul_zero]
  have hint_pot : Integrable (potTerm 1 α R (x • e)) volume :=
    potTerm_int le_rfl hα hαN R (x • e)
  rw [hcomp] at hint_pot
  have hint_g : Integrable g volume :=
    (equivOne_measurePreserving.integrable_comp_emb equivOne.measurableEmbedding).mp hint_pot
  have hint_ioo :
      IntegrableOn (fun t : ℝ => rieszConstant 1 α * |x * e 0 - t| ^ (α - 1)) (Ioo (-R) R) :=
    (integrable_indicator_iff measurableSet_Ioo).mp hint_g
  have hint_ioc : IntegrableOn (fun t : ℝ => |x * e 0 - t| ^ (α - 1)) (Ioc (-R) R) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hmul : IntegrableOn
        (fun t : ℝ => (rieszConstant 1 α)⁻¹ * (rieszConstant 1 α * |x * e 0 - t| ^ (α - 1)))
        (Ioo (-R) R) := hint_ioo.const_mul (rieszConstant 1 α)⁻¹
    exact hmul.congr_fun
      (fun t _ => by simp [← mul_assoc, inv_mul_cancel₀ hc.ne']) measurableSet_Ioo
  have hpot_val :
      pot 1 α R (x • e) = rieszConstant 1 α * ∫ t in (-R)..R, |x * e 0 - t| ^ (α - 1) := by
    unfold pot
    rw [hcomp]
    simp only [Function.comp_apply]
    rw [equivOne_measurePreserving.integral_comp equivOne.measurableEmbedding g]
    dsimp only [g]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_const_mul]
  have habs : |e 0| = 1 := by rw [← norm_spaceOne, he]
  refine ⟨hint_ioc, ?_⟩
  rw [hpot_val]
  rcases (abs_eq zero_le_one).mp habs with he1 | hem1
  · simp [he1]
  · congr 1
    have hrew : (fun t : ℝ => |x * e 0 - t| ^ (α - 1)) = fun t : ℝ => |x - (-t)| ^ (α - 1) := by
      funext t
      rw [hem1]
      congr 1
      have hsub : x * (-1) - t = -(x - (-t)) := by ring
      rw [hsub, abs_neg]
    rw [hrew, intervalIntegral.integral_comp_neg (f := fun t : ℝ => |x - t| ^ (α - 1)), neg_neg]

private theorem rpow_abs_sub_integrable {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R)
    (x : ℝ) :
    IntegrableOn (fun t : ℝ => |x - t| ^ (α - 1)) (Ioc (-R) R) := by
  let e1 : Space 1 := equivOne.symm 1
  have he1_coord : e1 0 = 1 := rfl
  have he1_norm : ‖e1‖ = 1 := by rw [norm_spaceOne, he1_coord, abs_one]
  simpa [he1_coord] using (pot_one_eq_interval hα hα1 hR he1_norm x).1

private theorem intervalIntegral_abs_sub_inner {α R x : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (hR : 0 < R) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    (∫ t in (-R)..R, |x - t| ^ (α - 1)) = ((x + R) ^ α + (R - x) ^ α) / α := by
  have hint := rpow_abs_sub_integrable hα hα1 hR x
  have hL : IntervalIntegrable (fun t : ℝ => |x - t| ^ (α - 1)) volume (-R) x :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
      (hint.mono_set (Ioc_subset_Ioc_right hxR))
  have hR' : IntervalIntegrable (fun t : ℝ => |x - t| ^ (α - 1)) volume x R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hxR).mpr
      (hint.mono_set (Ioc_subset_Ioc_left (by linarith)))
  rw [← intervalIntegral.integral_add_adjacent_intervals hL hR']
  have hleft : (∫ t in (-R)..x, |x - t| ^ (α - 1)) = (x + R) ^ α / α := by
    have hcongr :
        (∫ t in (-R)..x, |x - t| ^ (α - 1)) = ∫ t in (-R)..x, (x - t) ^ (α - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      dsimp only
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (α - 1)) x,
      sub_self, sub_neg_eq_add, integral_rpow (Or.inl (by linarith : -1 < α - 1)),
      sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
  have hright : (∫ t in x..R, |x - t| ^ (α - 1)) = (R - x) ^ α / α := by
    have hcongr :
        (∫ t in x..R, |x - t| ^ (α - 1)) = ∫ t in x..R, (t - x) ^ (α - 1) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hxR] at ht
      dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ (α - 1)) x,
      sub_self, integral_rpow (Or.inl (by linarith : -1 < α - 1)),
      sub_add_cancel, Real.zero_rpow hα.ne', sub_zero]
  rw [hleft, hright, add_div]

private theorem intervalIntegral_abs_sub_outer {α R x : ℝ} (hα : 0 < α)
    (hR : 0 < R) (hRx : R ≤ x) :
    (∫ t in (-R)..R, |x - t| ^ (α - 1)) = ((x + R) ^ α - (x - R) ^ α) / α := by
  have hcongr :
      (∫ t in (-R)..R, |x - t| ^ (α - 1)) = ∫ t in (-R)..R, (x - t) ^ (α - 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    dsimp only
    rw [abs_of_nonneg (by linarith [ht.2, hRx])]
  rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (α - 1)) x,
    sub_neg_eq_add, integral_rpow (Or.inl (by linarith : -1 < α - 1)), sub_add_cancel]

private theorem pot_one_zero {α R : ℝ} (hα : 0 < α) (hα1 : α < 1) (hR : 0 < R) :
    pot 1 α R 0 = rieszConstant 1 α * (2 * R ^ α / α) := by
  let e1 : Space 1 := equivOne.symm 1
  have he1_norm : ‖e1‖ = 1 := by rw [norm_spaceOne]; exact abs_one
  have h0 := (pot_one_eq_interval hα hα1 hR he1_norm 0).2
  rw [zero_smul] at h0
  rw [h0, intervalIntegral_abs_sub_inner hα hα1 hR le_rfl hR.le, zero_add, sub_zero, ← two_mul]

private theorem dropBall_one_symm_eq {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {e : Space 1} (he : ‖e‖ = 1) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    dropBall 1 α e x y + dropBall 1 α e y x =
      (2 * rieszConstant 1 α / α) * (x ^ α + y ^ α - (x + y) ^ α) := by
  have hle_case : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      dropBall 1 α e a b + dropBall 1 α e b a =
        (2 * rieszConstant 1 α / α) * (a ^ α + b ^ α - (a + b) ^ α) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_le hab
    unfold dropBall
    rw [pot_one_zero hα hα1 hb, pot_one_zero hα hα1 ha,
      (pot_one_eq_interval hα hα1 hb he a).2,
      (pot_one_eq_interval hα hα1 ha he b).2,
      intervalIntegral_abs_sub_inner hα hα1 hb ha.le hab,
      intervalIntegral_abs_sub_outer hα ha hab, add_comm b a]
    ring
  rcases le_total x y with hxy | hyx
  · exact hle_case hx hxy
  · rw [add_comm (dropBall 1 α e x y), hle_case hy hyx, add_comm y x, add_comm (y ^ α)]

private def lapBase (α u z : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun z => (1 - Real.exp (-(u * z))) * z ^ (-(1 + α))) z

private def lapConst (α : ℝ) : ℝ :=
  ∫ z, lapBase α 1 z

private def lapG (α x z : ℝ) : ℝ :=
  if 0 < x ∧ 0 < z then (1 - Real.exp (-(x * z))) * z ^ (-(1 + α) / 2) else 0

private theorem lapBase_one_integrable {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    Integrable (lapBase α 1) volume := by
  let f : ℝ → ℝ := fun z => (1 - Real.exp (-z)) * z ^ (-(1 + α))
  have hf_eq : lapBase α 1 = (Ioi (0 : ℝ)).indicator f := by
    funext z
    simp only [lapBase, f, one_mul]
  rw [hf_eq, integrable_indicator_iff measurableSet_Ioi]
  have hcont : ContinuousOn f (Ioi 0) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact continuousOn_id.rpow_const fun z hz => Or.inl (ne_of_gt hz)
  have hnear : IntegrableOn f (Ioc 0 1) := by
    have hdom : IntegrableOn (fun z : ℝ => z ^ (-α)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith : -1 < -α)).1
    refine hdom.mono' ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    have hz0 : 0 < z := hz.1
    have h1 : 0 ≤ 1 - Real.exp (-z) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0.le))
    have h2 : 1 - Real.exp (-z) ≤ z := by linarith [Real.add_one_le_exp (-z)]
    have hzpow_nn : 0 ≤ z ^ (-(1 + α)) := Real.rpow_nonneg hz0.le _
    rw [Real.norm_of_nonneg (mul_nonneg h1 hzpow_nn)]
    calc
      (1 - Real.exp (-z)) * z ^ (-(1 + α)) ≤ z * z ^ (-(1 + α)) :=
        mul_le_mul_of_nonneg_right h2 hzpow_nn
      _ = z ^ (1 : ℝ) * z ^ (-(1 + α)) := by rw [Real.rpow_one]
      _ = z ^ (-α) := by
        rw [← Real.rpow_add hz0]
        congr 1
        ring
  have hfar : IntegrableOn f (Ioi 1) := by
    have hdom : IntegrableOn (fun z : ℝ => z ^ (-(1 + α))) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + α) < -1) zero_lt_one
    refine hdom.mono'
      ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hz0 : 0 < z := zero_lt_one.trans hz
    have h1 : 0 ≤ 1 - Real.exp (-z) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hz0.le))
    have h2 : 1 - Real.exp (-z) ≤ 1 := by linarith [Real.exp_pos (-z)]
    have hzpow_nn : 0 ≤ z ^ (-(1 + α)) := Real.rpow_nonneg hz0.le _
    rw [Real.norm_of_nonneg (mul_nonneg h1 hzpow_nn)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h2 hzpow_nn
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hnear.union hfar

private theorem lapConst_pos {α : ℝ} (hα : 0 < α) (hα1 : α < 1) : 0 < lapConst α := by
  let f : ℝ → ℝ := fun z => (1 - Real.exp (-z)) * z ^ (-(1 + α))
  have hint : IntegrableOn f (Ioi 0) := by
    have h := lapBase_one_integrable hα hα1
    have heq : lapBase α 1 = (Ioi (0 : ℝ)).indicator f := by
      funext z
      simp only [lapBase, f, one_mul]
    rw [heq, integrable_indicator_iff measurableSet_Ioi] at h
    exact h
  have hval : lapConst α = ∫ z in Ioi (0 : ℝ), f z := by
    unfold lapConst
    have heq : lapBase α 1 = (Ioi (0 : ℝ)).indicator f := by
      funext z
      simp only [lapBase, f, one_mul]
    rw [heq, integral_indicator measurableSet_Ioi]
  rw [hval]
  have hpos : ∀ z ∈ Ioi (0 : ℝ), 0 < f z := by
    intro z hz
    have hz0 : 0 < z := hz
    have h1 : 0 < 1 - Real.exp (-z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz0))
    exact mul_pos h1 (Real.rpow_pos_of_pos hz0 _)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f :=
    (ae_restrict_mem measurableSet_Ioi).mono fun z hz => (hpos z hz).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 :=
    fun z hz => ⟨(hpos z hz).ne', hz⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)

private theorem lapBase_scaling {α u : ℝ} (hα : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    Integrable (lapBase α u) volume ∧ (∫ z, lapBase α u z) = lapConst α * u ^ α := by
  have h1 := lapBase_one_integrable hα hα1
  have hrel : lapBase α u = fun z => u ^ (1 + α) * lapBase α 1 (u * z) := by
    funext z
    dsimp only [lapBase]
    by_cases hz : 0 < z
    · have huz : 0 < u * z := mul_pos hu hz
      rw [indicator_of_mem (show z ∈ Ioi 0 from hz),
        indicator_of_mem (show u * z ∈ Ioi 0 from huz), one_mul,
        Real.mul_rpow hu.le hz.le]
      have hcancel : u ^ (1 + α) * u ^ (-(1 + α)) = 1 := by
        rw [← Real.rpow_add hu, add_neg_cancel, Real.rpow_zero]
      calc
        (1 - Real.exp (-(u * z))) * z ^ (-(1 + α)) =
            (u ^ (1 + α) * u ^ (-(1 + α))) * ((1 - Real.exp (-(u * z))) * z ^ (-(1 + α))) := by
          rw [hcancel, one_mul]
        _ = u ^ (1 + α) * ((1 - Real.exp (-(u * z))) * (u ^ (-(1 + α)) * z ^ (-(1 + α)))) := by
          ring
    · have huz : u * z ∉ Ioi (0 : ℝ) := by
        intro hmem
        exact hz (pos_of_mul_pos_right hmem hu.le)
      rw [indicator_of_notMem hz, indicator_of_notMem huz, mul_zero]
  rw [hrel]
  refine ⟨(h1.comp_mul_left' hu.ne').const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    abs_of_pos (inv_pos.mpr hu)]
  change u ^ (1 + α) * (u⁻¹ * lapConst α) = lapConst α * u ^ α
  have hpow : u ^ (1 + α) * u⁻¹ = u ^ α := by
    rw [Real.rpow_add hu, Real.rpow_one]
    field_simp [hu.ne']
  rw [← mul_assoc, hpow, mul_comm]

private theorem lapG_gram {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    (∀ x y : ℝ, Integrable (fun z => lapG α x z * lapG α y z) volume) ∧
      ∀ x y : ℝ, 0 < x → 0 < y →
        (∫ z, lapG α x z * lapG α y z) = lapConst α * (x ^ α + y ^ α - (x + y) ^ α) := by
  have hpos_pair : ∀ x y : ℝ, 0 < x → 0 < y →
      (fun z => lapG α x z * lapG α y z) =
        fun z => lapBase α x z + lapBase α y z - lapBase α (x + y) z := by
    intro x y hx hy
    funext z
    dsimp only [lapG, lapBase]
    by_cases hz : 0 < z
    · simp only [hx, hy, hz, and_self, ↓reduceIte, mem_Ioi, indicator_of_mem]
      have hpow : z ^ (-(1 + α) / 2) * z ^ (-(1 + α) / 2) = z ^ (-(1 + α)) := by
        rw [← Real.rpow_add hz]
        congr 1
        ring
      have hexp : Real.exp (-(x * z)) * Real.exp (-(y * z)) = Real.exp (-((x + y) * z)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        (1 - Real.exp (-(x * z))) * z ^ (-(1 + α) / 2) *
            ((1 - Real.exp (-(y * z))) * z ^ (-(1 + α) / 2)) =
            ((1 - Real.exp (-(x * z))) * (1 - Real.exp (-(y * z)))) *
              (z ^ (-(1 + α) / 2) * z ^ (-(1 + α) / 2)) := by ring
        _ = (1 - Real.exp (-(x * z)) - Real.exp (-(y * z)) +
              Real.exp (-(x * z)) * Real.exp (-(y * z))) * z ^ (-(1 + α)) := by
          rw [hpow]; ring
        _ = ((1 - Real.exp (-(x * z))) + (1 - Real.exp (-(y * z))) -
              (1 - Real.exp (-((x + y) * z)))) * z ^ (-(1 + α)) := by
          rw [hexp]; ring
        _ = _ := by ring
    · have hz' : z ∉ Ioi (0 : ℝ) := hz
      simp only [hz, and_false, ↓reduceIte, mul_zero, indicator_of_notMem hz', add_zero, sub_zero]
  constructor
  · intro x y
    by_cases hxy : 0 < x ∧ 0 < y
    · rw [hpos_pair x y hxy.1 hxy.2]
      exact ((lapBase_scaling hα hα1 hxy.1).1.add (lapBase_scaling hα hα1 hxy.2).1).sub
        (lapBase_scaling hα hα1 (add_pos hxy.1 hxy.2)).1
    · have hzero : (fun z => lapG α x z * lapG α y z) = fun _ => 0 := by
        funext z
        dsimp only [lapG]
        by_cases hx : 0 < x
        · have hy : ¬ 0 < y := fun hy => hxy ⟨hx, hy⟩
          simp [hy]
        · simp [hx]
      rw [hzero]
      exact integrable_zero _ _ _
  · intro x y hx hy
    rw [hpos_pair x y hx hy]
    have hix := lapBase_scaling hα hα1 hx
    have hiy := lapBase_scaling hα hα1 hy
    have hixy := lapBase_scaling hα hα1 (add_pos hx hy)
    have hadd : Integrable (fun z => lapBase α x z + lapBase α y z) volume := hix.1.add hiy.1
    rw [integral_sub hadd hixy.1, integral_add hix.1 hiy.1, hix.2, hiy.2, hixy.2]
    ring

private theorem ball_psd_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {e : Space 1} (he : ‖e‖ = 1) :
    PSD (fun x y => dropBall 1 α e x y + dropBall 1 α e y x) := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  have hA : 0 < rieszConstant 1 α := rieszConstant_pos hα hαN
  have hC : 0 < lapConst α := lapConst_pos hα hα1
  have hgram : PSD (fun x y => ∫ z, lapG α x z * lapG α y z) :=
    PSD.gram (lapG α) (lapG_gram hα hα1).1 (fun _ _ => rfl)
  have hscale : 0 ≤ 2 * rieszConstant 1 α / (α * lapConst α) := by positivity
  refine (hgram.scale hscale).replace ?_
  intro x y hx hy
  rw [(lapG_gram hα hα1).2 x y hx hy, dropBall_one_symm_eq hα hα1 he hx hy]
  field_simp [hα.ne', hC.ne']

private theorem ball_energy_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    {e : Space 1} (he : ‖e‖ = 1) {ι : Type} (s : Finset ι) (w r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    0 ≤ ∑ i ∈ s, w i * (∑ j ∈ s, w j * dropBall 1 α e (r i) (r j)) := by
  have hp := ball_psd_one hα hα1 he s w r hr
  simp only [mul_add, Finset.sum_add_distrib] at hp
  have hm : (∑ i ∈ s, ∑ j ∈ s, w i * w j * dropBall 1 α e (r j) (r i)) =
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * dropBall 1 α e (r i) (r j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm (w j)]
  rw [hm] at hp
  simp only [Finset.mul_sum, ← mul_assoc]
  linarith only [hp]

private theorem center_pot_eq_one {α a : ℝ} (hα : 0 < α) (hα1 : α < 1) (ha : 0 < a) :
    pot 1 α a 0 = potMass 1 α * a ^ α := by
  have h := pot_bounds le_rfl hα (by linarith) (by simpa using hα1)
    (show ‖(0 : Space 1)‖ < a by simpa)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    sub_zero, add_zero] at h
  exact le_antisymm h.2 h.1

private theorem inward_bound_one {α δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    {y : Space 1} (hy : y ≠ 0) : ‖inward 1 α δ y‖ ≤ potTerm 1 α δ 0 y := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  have hy' := norm_pos_iff.mpr hy
  rw [inward, potTerm, zero_sub, rieszKernel_neg, ballIndicator,
    rieszKernel_eq_norm_rpow hαN, capK]
  by_cases h : ‖y‖ < δ
  · rw [indicator_of_mem (show y ∈ Metric.ball (0 : Space 1) δ by simpa only
        [Metric.mem_ball, dist_zero_right] using h), mul_one, max_eq_left h.le,
      Real.norm_of_nonneg (sub_nonneg.mpr
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hy' h.le (sub_nonpos.mpr hαN.le))
          (rieszConstant_pos hα hαN).le))]
    exact sub_le_self _ (mul_nonneg (rieszConstant_pos hα hαN).le (Real.rpow_nonneg hδ.le _))
  · rw [indicator_of_notMem (show y ∉ Metric.ball (0 : Space 1) δ by simpa only
        [Metric.mem_ball, dist_zero_right] using h), max_eq_right (le_of_not_gt h), sub_self,
      norm_zero, mul_zero]

private theorem inward_small_one {α δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) :
    Integrable (inward 1 α δ) ∧ (∫ y, ‖inward 1 α δ y‖) ≤ potMass 1 α * δ ^ α := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  have hm : Measurable (inward 1 α δ) :=
    (rieszKernel_measurable 1 α).sub ((capK_cont hδ 1 α).measurable.comp measurable_norm)
  have hi : Integrable (potTerm 1 α δ 0) := potTerm_int le_rfl hα hαN _ _
  have hs : ∀ᵐ y ∂volume, ‖inward 1 α δ y‖ ≤ potTerm 1 α δ 0 y := by
    have hne : ∀ᵐ y : Space 1 ∂volume, y ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with y hy
    exact inward_bound_one hα hα1 hδ hy
  have hg := hi.mono' hm.aestronglyMeasurable hs
  refine ⟨hg, ?_⟩
  rw [← center_pot_eq_one hα hα1 hδ]
  exact integral_mono_ae hg.norm hi hs

private theorem hot_int_one {α δ : ℝ} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ) (w : E)
    (e : Space 1) (r : Segment) : Integrable (hot 1 α δ e w r) := by
  have hc : Continuous (fun y => w (sweep e y r)) :=
    w.continuous.comp ((coord_continuous 1).comp (continuous_const.sub continuous_id))
  exact (inward_small_one hα hα1 hδ).1.mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall fun y => w.norm_coe_le_norm _)

private theorem decompose_one {α δ : ℝ} {e : Space 1} {T : E →L[ℝ] E} {w : E}
    (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (hT : Samples 1 α e T) (hw : w edge = 0) (r : Segment) :
    T w r = (∫ y, hot 1 α δ e w r y) +
      ∫ y in Metric.ball (0 : Space 1) 1, cold 1 α δ e w r y := by
  let f := fun y => inward 1 α δ ((r : ℝ) • e - y) * w (coord y)
  have hf : Integrable f := by
    have hk : Integrable (fun y => inward 1 α δ ((r : ℝ) • e - y)) :=
      (inward_small_one hα hα1 hδ).1.comp_sub_left _
    exact hk.mul_bdd (w.continuous.comp (coord_continuous 1)).aestronglyMeasurable
      (Eventually.of_forall fun y => w.norm_coe_le_norm _)
  have he : (∫ y in Metric.ball (0 : Space 1) 1, f y) = ∫ y, hot 1 α δ e w r y := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (show ∀ y, y ∉ Metric.ball (0 : Space 1) 1 → f y = 0 from
          fun y hy => by unfold f; rw [from_edge hw hy, mul_zero]),
      ← integral_sub_left_eq_self _ volume ((r : ℝ) • e)]
    simp only [f, sub_sub_cancel, hot, sweep]
  rw [hT, ← he, ← integral_add hf.integrableOn (cold_int hδ w e r)]
  apply setIntegral_congr_fun measurableSet_ball
  intro y _
  dsimp only [cold, f, inward]
  ring

private theorem hot_var_one {α δ : ℝ} {e : Space 1} (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (w : E) (he : ‖e‖ = 1) (n : ℕ) {p : ℕ → Segment} (hp : chain p) :
    stepVar n p (fun r => ∫ y, hot 1 α δ e w r y) ≤
      potMass 1 α * δ ^ α * (2 * totalVar n w) := by
  have hi := inward_small_one hα hα1 hδ
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi.2
    (mul_nonneg zero_le_two (total_nonneg _ _)))
  rw [← integral_mul_const]
  refine step_integral (hot_int_one hα hα1 hδ w e) (hi.1.norm.mul_const _) ?_
  intro y
  unfold hot
  rw [step_const_mul]
  exact mul_le_mul_of_nonneg_left (hp.sweep_bound n he y w) (norm_nonneg _)

private theorem trace_var_one {α δ h : ℝ} {e : Space 1} {T : E →L[ℝ] E} {z₀ w : E}
    (hα : 0 < α) (hα1 : α < 1) (hδ : 0 < δ)
    (he : ‖e‖ = 1) (hT : Samples 1 α e T) (hw : w edge = 0)
    (heq : ∀ r, z₀ r = T w r - h) (n : ℕ) :
    totalVar n z₀ ≤ potMass 1 α * δ ^ α * (2 * totalVar n w) + farPrice 1 α δ w := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  apply total_le
  intro p hp
  refine le_trans ?_ (add_le_add (hot_var_one hα hα1 hδ w he n hp)
    (cold_var hα hαN hδ w he n hp))
  exact step_add n p (a := h) fun r => by rw [heq, decompose_one hα hα1 hδ hT hw]

private theorem source_bv_one {α h : ℝ} {e : Space 1} {T : E →L[ℝ] E} {V z₀ w : E}
    (hα : 0 < α) (hα1 : α < 1) (he : ‖e‖ = 1)
    (hT : Samples 1 α e T) (hV : Antitone V) (hVe : V edge = 0)
    (hw : ∀ r, w r = V r * z₀ r) (heq : ∀ r, z₀ r = T w r - h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ p : ℕ → Segment, chain p → stepVar n p w ≤ C := by
  have hc : Continuous (fun t : ℝ => 2 * ‖V‖ * (potMass 1 α * t ^ α)) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_rpow_const hα.le))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 2 * ‖V‖ * (potMass 1 α * t ^ α) < 1 := by
    apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds _)
    simp [Real.zero_rpow hα.ne']
  obtain ⟨δ, hδ, hδ'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)).and hs).exists
  let D := ‖V‖ * farPrice 1 α δ w + ‖z₀‖ * (‖V‖ + ‖V‖)
  let k := 2 * ‖V‖ * (potMass 1 α * δ ^ α)
  have hk : 0 < 1 - k := sub_pos.mpr hδ'
  refine ⟨max 1 (D / (1 - k)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro n p hp
  have hw₁ : w edge = 0 := by rw [hw, hVe, zero_mul]
  have hy := trace_var_one hα hα1 hδ he hT hw₁ heq n
  have ht := (total_mul hV hw n).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hy (norm_nonneg V)) _)
  refine (hp.bound n w).trans (le_trans ((le_div_iff₀ hk).mpr ?_) (le_max_right _ _))
  unfold k D
  linarith only [ht]

private theorem tiles_int_one {α : ℝ} (hα : 0 < α) (hα1 : α < 1)
    (e : Space 1) (p : ℕ → Segment) (n : ℕ) (w : E) (r : Segment) :
    IntegrableOn (fun y => rieszKernel 1 α ((r : ℝ) • e - y) * tiles p n w y)
        (Metric.ball (0 : Space 1) 1) ∧
      (∫ y in Metric.ball (0 : Space 1) 1, rieszKernel 1 α ((r : ℝ) • e - y) * tiles p n w y) =
        tilesAt e α p n w r := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  let f := fun (i : ℕ) (y : Space 1) => jump p w i * potTerm 1 α (p i) ((r : ℝ) • e) y
  have hi (i : ℕ) : Integrable (f i) :=
    (potTerm_int le_rfl hα hαN _ _).const_mul _
  have he : (fun y => rieszKernel 1 α ((r : ℝ) • e - y) * tiles p n w y) =
      fun y => ∑ i ∈ Finset.range n, f i y := by
    funext y
    rw [tiles, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f potTerm
    ring
  rw [he]
  refine ⟨(integrable_finsetSum _ (fun i _ => hi i)).integrableOn, ?_⟩
  rw [integral_finsetSum _ (fun i _ => (hi i).integrableOn)]
  apply Finset.sum_congr rfl
  intro i _
  have hs (y : Space 1) (hy : y ∉ Metric.ball (0 : Space 1) 1) : f i y = 0 := by
    have hh : y ∉ Metric.ball (0 : Space 1) (p i) := fun h => hy (ball_subset_ball (p i).2.2 h)
    rw [show f i y = jump p w i * potTerm 1 α (p i) ((r : ℝ) • e) y from rfl,
      potTerm, ballIndicator, indicator_of_notMem hh, mul_zero, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  unfold f
  rw [integral_const_mul]
  rfl

private theorem tiles_energy_one {α ε : ℝ} {e : Space 1} {p : ℕ → Segment} {n : ℕ}
    (hα : 0 < α) (hα1 : α < 1) (he : ‖e‖ = 1) (hm : Mesh p n ε) (w : E) :
    0 ≤ ∑ i ∈ Finset.range n, jump p w i *
      (tilesAt e α p n w axis - tilesAt e α p n w (p i)) := by
  have hi := ball_energy_one hα hα1 he (Finset.range n) (jump p w)
    (fun i => (p i : ℝ)) (fun i _ => hm.pos i)
  simpa only [tilesAt, axis, zero_smul, dropBall, mul_sub, Finset.sum_sub_distrib] using hi

private theorem pot_close_one {α ε δ : ℝ} {e : Space 1} {T : E →L[ℝ] E} {w : E}
    {p : ℕ → Segment} {n : ℕ}
    (hm : Mesh p n ε) (hα : 0 < α) (hα1 : α < 1)
    (hT : Samples 1 α e T) (hw : w edge = 0) (hδ : 0 < δ)
    (hc : ∀ r t : Segment, dist r t < ε → dist (w r) (w t) < δ)
    (r : Segment) :
    |tilesAt e α p n w r - T w r| ≤ δ * ‖T (1 : E)‖ := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  let K := fun y => rieszKernel 1 α ((r : ℝ) • e - y)
  let B := Metric.ball (0 : Space 1) 1
  have hi : IntegrableOn K B := by
    apply (potTerm_int le_rfl hα hαN 1 ((r : ℝ) • e)).integrableOn.congr_fun _
      measurableSet_ball
    intro y hy
    rw [potTerm, ballIndicator, indicator_of_mem hy, mul_one]
  have hj : IntegrableOn (fun y => K y * w (coord y)) B :=
    hi.mul_bdd (w.continuous.comp (coord_continuous 1)).aestronglyMeasurable
      (Eventually.of_forall fun y => w.norm_coe_le_norm _)
  have hk : (∫ y in B, K y) ≤ ‖T (1 : E)‖ := by
    refine le_trans (b := T (1 : E) r) ?_ ((le_abs_self _).trans (bound_eval _ _))
    rw [hT]
    simp [B, K]
  obtain ⟨ht, ht'⟩ := tiles_int_one hα hα1 e p n w r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk hδ.le)
  rw [← ht', hT, ← integral_sub ht hj, ← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (ht.sub hj).norm (hi.const_mul δ)
  intro y
  change ‖K y * tiles p n w y - K y * w (coord y)‖ ≤ δ * K y
  have hk₀ : 0 ≤ K y := rieszKernel_nonneg hα hαN _
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk₀, mul_comm]
  exact mul_le_mul_of_nonneg_right (hm.close hw hδ hc y) hk₀

private theorem mesh_upper_one {α ε δ h C : ℝ} {e : Space 1} {T : E →L[ℝ] E} {w Z : E}
    {p : ℕ → Segment} {n : ℕ}
    (hm : Mesh p n ε) (hα : 0 < α) (hα1 : α < 1) (he : ‖e‖ = 1)
    (hT : Samples 1 α e T) (hw : w edge = 0) (hz : Z axis = 0) (heq : ∀ r, Z r = T w r - h)
    (hv : stepVar n p w ≤ C) (hδ : 0 < δ)
    (hc : ∀ r t : Segment, dist r t < ε → dist (w r) (w t) < δ) :
    2 * (∑ i ∈ Finset.range n, jump p w i * Z (p i)) ≤
      4 * C * δ * ‖T (1 : E)‖ := by
  let D := fun r => tilesAt e α p n w r - T w r
  have hd (r) : |D r| ≤ δ * ‖T (1 : E)‖ := pot_close_one hm hα hα1 hT hw hδ hc r
  have he' (r) : Z r + (tilesAt e α p n w axis - tilesAt e α p n w r) = D axis - D r := by
    unfold D
    rw [heq]
    linarith only [heq axis, hz]
  have hb (i : ℕ) :
      jump p w i * Z (p i) + jump p w i *
        (tilesAt e α p n w axis - tilesAt e α p n w (p i)) ≤
      |jump p w i| * (δ * ‖T (1 : E)‖ + δ * ‖T (1 : E)‖) := by
    rw [← mul_add, he']
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hd _) (hd _)))
      (abs_nonneg _)
  have h' := Finset.sum_le_sum (s := Finset.range n) (fun i _ => hb i)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h'
  have hn := (le_add_of_nonneg_right (tiles_energy_one hα hα1 he hm w)).trans h'
  have hv' : ∑ i ∈ Finset.range n, |jump p w i| ≤ C := by
    refine le_trans (le_of_eq ?_) hv
    exact Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  have ht := hn.trans (mul_le_mul_of_nonneg_right hv' (by positivity))
  linarith only [ht]

private theorem center_zero_one {α h : ℝ} {e : Space 1} {T : E →L[ℝ] E} {V z w : E}
    (hα : 0 < α) (hα1 : α < 1)
    (he : ‖e‖ = 1) (hT : Samples 1 α e T) (hV : StrictAnti V) (hn : ∀ r, 0 ≤ V r)
    (hVe : V edge = 0) (hz : z axis = 0) (hw : ∀ r, w r = V r * z r)
    (heq : ∀ r, z r = T w r - h) : z = 0 ∧ h = 0 := by
  have hwe : w edge = 0 := by rw [hw, hVe, zero_mul]
  have hwa : w axis = 0 := by rw [hw, hz, mul_zero]
  obtain ⟨C, hC, ht⟩ := source_bv_one hα hα1 he hT hV.antitone hVe hw heq
  have hzero : w = 0 := by
    ext r
    change w r = 0
    by_contra hwr
    have hr : z r ≠ 0 := fun hh => hwr (by rw [hw, hh, mul_zero])
    have hr₀ : (0 : ℝ) < r := lt_of_le_of_ne r.2.1 (fun h =>
      hwr ((congrArg w (show r = axis from Subtype.ext h.symm)).trans hwa))
    have hr₁ : (r : ℝ) < 1 := lt_of_le_of_ne r.2.2 (fun h =>
      hwr ((congrArg w (show r = edge from Subtype.ext h)).trans hwe))
    obtain ⟨s, d, b, hrs, hd, hb, hs, hnear⟩ := near_anchor hr hr₁
    have hpos := sub_pos.mpr (hV hrs)
    let δ := b ^ 2 * (V r - V s) / (4 * C * (‖T (1 : E)‖ + 1))
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨m, hm, hU⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous w.continuous) _ hδ
    let ε := min m (min d (r : ℝ))
    have hε : 0 < ε := lt_min hm (lt_min hd hr₀)
    have hεm : ε ≤ m := min_le_left _ _
    obtain ⟨hεd, hεr⟩ := le_min_iff.mp (show ε ≤ min d (r : ℝ) from min_le_right _ _)
    obtain ⟨p, n, hp⟩ := mesh_exists hε
    have hl := mesh_lower hV.antitone hn hVe hw hrs hnear hb hs hp hεd hεr
    have hu := mesh_upper_one hp hα hα1 he hT hwe hz heq (ht n p (Or.inl hp.mono))
      hδ (fun i j hij => hU (hij.trans_le hεm))
    have he' : b ^ 2 * (V r - V s) = 4 * C * δ * (‖T (1 : E)‖ + 1) := by
      unfold δ
      field_simp
    linarith only [hl, hu, he', mul_pos hC hδ]
  have hh := heq axis
  rw [hzero, map_zero, ContinuousMap.zero_apply, hz, zero_sub] at hh
  have hh' : h = 0 := neg_eq_zero.mp hh.symm
  refine ⟨?_, hh'⟩
  ext r
  rw [heq, hzero, map_zero, ContinuousMap.zero_apply, hh', sub_zero]

private theorem steep_one {α n : ℝ} {e : Space 1} {T : E →L[ℝ] E}
    (hα : 0 < α) (hα1 : α < 1) (hn : 1 < n) (he : ‖e‖ = 1) (hT : Samples 1 α e T) :
    Lens.Steep T n := by
  intro c u f hu
  have hn0 := zero_lt_one.trans hn
  have hp : Parameters.IsAdmissible ⟨1, α, 2, 4⟩ := by
    change 1 ≤ 1 ∧ 0 < α ∧ α < (1 : ℝ) ∧ ((1 : ℝ) + α) / (1 : ℝ) < 2 ∧
      2 * (1 : ℝ) * 2 / ((1 : ℝ) + α) < 4
    refine ⟨le_rfl, hα, hα1, by linarith, ?_⟩
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hf : Antitone f := by
    intro x y hxy
    rw [hu.pow, hu.pow]
    exact Real.rpow_le_rpow (hu.nn y) (hu.anti hxy) hn0.le
  let F : Profile 1 := fun y => f (coord y)
  have hcont : Continuous F :=
    f.continuous.comp ((continuous_norm.min continuous_const).subtype_mk _)
  have hpos (y : Space 1) : 0 ≤ F y := by
    rw [show F y = f (coord y) from rfl, hu.pow]
    exact Real.rpow_nonneg (hu.nn _) _
  have hzero (y : Space 1) (hy : y ∉ Metric.ball 0 1) : F y = 0 := by
    have ht : 1 ≤ ‖y‖ := not_lt.mp (fun hy' =>
      hy (by simpa only [Metric.mem_ball, dist_zero_right] using hy'))
    have hco : coord y = edge := Subtype.ext (min_eq_right ht)
    dsimp only [F]
    rw [hco, hu.pow, hu.tip, Real.zero_rpow hn0.ne']
  have hs : HasCompactSupport F := HasCompactSupport.intro
    (isCompact_closedBall (0 : Space 1) 1)
    (fun y hy => hzero y (fun hz => hy (Metric.ball_subset_closedBall hz)))
  have hi : Integrable F volume := hcont.integrable_of_hasCompactSupport hs
  let K (r : Segment) (y : Space 1) := rieszKernel 1 α ((r : ℝ) • e - y) * F y
  have hpot (r : Segment) : (∫ y, K r y) = u r + c := by
    rw [hu.eq, sub_add_cancel, hT]
    apply (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Metric.ball 0 1)
      (f := K r) (fun y hy => by unfold K; rw [hzero y hy, mul_zero])).symm
  have hmass : 0 < ∫ y, F y := by
    refine lt_of_le_of_ne (integral_nonneg hpos) ?_
    intro hm
    have hz := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hpos) hi).mp hm.symm
    have hk : (∫ y, K edge y) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with y hy
      change F y = 0 at hy
      unfold K
      rw [hy, mul_zero]
      rfl
    rw [hpot, hu.tip, zero_add] at hk
    exact hu.pos.ne' hk
  have hrow (r : Segment) : Integrable (K r) volume := by
    by_contra hj
    exact (add_pos_of_nonneg_of_pos (hu.nn r) hu.pos).ne'
      ((hpot r).symm.trans (integral_undef hj))
  intro r s hrs
  let t := ((r : ℝ) + (s : ℝ)) / 2
  have hr0 := r.property.1
  have hrs' : (r : ℝ) < (s : ℝ) := hrs
  have ht : 0 < t := by unfold t; linarith
  have hside : (s : ℝ) • e ∈ side e t := by
    change t < inner ℝ e ((s : ℝ) • e)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    unfold t
    linarith
  have href : reflection e t ((s : ℝ) • e) = (r : ℝ) • e := by
    rw [reflection_apply he, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
    unfold t
    module
  have hcenter : F =ᵐ[volume] F ∘ reflection e 0 := by
    filter_upwards with y
    have hh : ‖reflection e 0 y‖ = ‖y‖ := by
      simpa only [reflection, zero_smul, sub_zero, map_zero, add_zero] using
        reflection_sub_norm e 0 y 0
    exact congrArg f (Subtype.ext (congrArg (fun v : ℝ => min v 1) hh.symm))
  have horder : ∀ᵐ z ∂volume, z ∈ side e t → F z ≤ F (reflection e t z) := by
    filter_upwards with z hz
    have hgap := cross_distance_sq_gap he t (0 : Space 1) z
    simp only [zero_sub, norm_neg, inner_zero_right] at hgap
    have hnorm : ‖reflection e t z‖ ≤ ‖z‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hprod : 0 < 4 * t * (inner ℝ e z - t) :=
        mul_pos (mul_pos (by norm_num) ht) (sub_pos.mpr hz)
      nlinarith
    exact hf (show coord (reflection e t z) ≤ coord z from min_le_min hnorm le_rfl)
  have hrow' : Integrable (fun y => rieszKernel 1 α (reflection e t ((s : ℝ) • e) - y) * F y)
      volume := by rw [href]; exact hrow r
  have hlt := riesz_potential_reflection_strict hp hi hmass he ht hside hcenter horder
    (hrow s) hrow'
  change (∫ y, K s y) < ∫ y, rieszKernel 1 α (reflection e t ((s : ℝ) • e) - y) * F y at hlt
  rw [href] at hlt
  change (∫ y, K s y) < ∫ y, K r y at hlt
  rw [hpot, hpot] at hlt
  exact lt_of_add_lt_add_right hlt

private theorem shrink_one {α n c L : ℝ} {e : Space 1} {T : E →L[ℝ] E} {u f : E}
    (hα : 0 < α) (hα1 : α < 1) (hn : 1 < n) (he : ‖e‖ = 1)
    (hT : Samples 1 α e T) (hu : ProfileLimit T n c u f) (hL : 1 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 < k → k ≤ L → ∃ v g : E,
      (∀ r, g r = (max (v r) 0) ^ n) ∧
      Antitone v ∧ Antitone (fun r => max (v r) 0) ∧
      v axis = k * u axis ∧ (∀ r, v r = T g r - k * c) ∧
      v edge ≤ -C * (k - 1) ∧ (∀ r, max (v r) 0 ≤ k * u axis) := by
  have hαN : α < (1 : ℕ) := by simpa using hα1
  have hn0 : 0 < n := zero_lt_one.trans hn
  have hf (r : Segment) : 0 ≤ f r := by
    rw [hu.pow]
    exact Real.rpow_nonneg (hu.nn r) n
  have hfa : Antitone f := by
    intro r s hrs
    rw [hu.pow r, hu.pow s]
    exact Real.rpow_le_rpow (hu.nn s) (hu.anti hrs) hn0.le
  have hf0 : 0 < f axis := by
    by_contra! hv
    have hz : ∀ r, f r = 0 := fun r =>
      le_antisymm ((hfa (show axis ≤ r from r.property.1)).trans hv) (hf r)
    have h := hu.eq axis
    rw [hT f axis] at h
    simp_rw [hz, mul_zero, integral_zero, zero_sub] at h
    linarith [hu.nn axis, hu.pos]
  have hfe : f edge = 0 := by
    rw [hu.pow, hu.tip, Real.zero_rpow hn0.ne']
  have hbe : ballPotential 1 α e f 1 = c := by
    have h := hu.eq edge
    rw [hu.tip, hT f edge] at h
    change 0 = ballPotential 1 α e f 1 - c at h
    linarith
  let β := (n - 1) / α
  have hβ : 0 < β := div_pos (sub_pos.mpr hn) hα
  let M := L ^ β
  have hM : 1 ≤ M := by
    simpa only [M, one_rpow] using Real.rpow_le_rpow zero_le_one hL.le hβ.le
  obtain ⟨A, hA, Aprop⟩ := ballPotential_gap le_rfl hα hαN he hf hf0 hM
  let B := β * min 1 (L ^ (β - 1))
  have hLL : 0 < L := zero_lt_one.trans hL
  have hB : 0 < B := mul_pos hβ (lt_min zero_lt_one (Real.rpow_pos_of_pos hLL _))
  refine ⟨A * B, mul_pos hA hB, ?_⟩
  intro k hk hkL
  have hkp : 0 < k := zero_lt_one.trans hk
  let t := k ^ β
  have ht : 1 ≤ t := by
    simpa only [t, one_rpow] using Real.rpow_le_rpow zero_le_one hk.le hβ.le
  have htp := zero_lt_one.trans_le ht
  have htM : t ≤ M := Real.rpow_le_rpow hkp.le hkL hβ.le
  have htpow : t ^ α = k ^ (n - 1) := by
    unfold t
    rw [← Real.rpow_mul hkp.le]
    congr 1
    dsimp [β]
    field_simp
  have hquot : k ^ n * (t ^ α)⁻¹ = k := by
    rw [htpow, ← div_eq_mul_inv, ← Real.rpow_sub hkp]
    rw [show n - (n - 1) = 1 by ring, Real.rpow_one]
  let g := compProfile f t (k ^ n)
  let v : E := ⟨fun r => T g r - k * c, (T g).continuous.sub continuous_const⟩
  have hv_eq (r : Segment) : v r = T g r - k * c := rfl
  have hv_cov (r : Segment) :
      v r = k * (ballPotential 1 α e f (t * (r : ℝ)) - c) := by
    rw [hv_eq, hT g r]
    change ballPotential 1 α e g (r : ℝ) - k * c = _
    rw [show ballPotential 1 α e g (r : ℝ) = k ^ n * (t ^ α)⁻¹ *
      ballPotential 1 α e f (t * (r : ℝ)) from capped_ball_covariance f hfe ht]
    rw [hquot, mul_sub]
  have hinner (r : Segment) (hr : t * (r : ℝ) ≤ 1) :
      v r = k * u (clamp (t * (r : ℝ))) := by
    have hx : (clamp (t * (r : ℝ)) : ℝ) = t * (r : ℝ) := by
      rw [clamp_pos (mul_nonneg htp.le r.property.1), min_eq_left hr]
    have hs : T f (clamp (t * (r : ℝ))) = ballPotential 1 α e f (t * (r : ℝ)) := by
      rw [hT f (clamp (t * (r : ℝ)))]
      change ballPotential 1 α e f (clamp (t * (r : ℝ)) : ℝ) = _
      rw [hx]
    rw [hv_cov, ← hs, ← hu.eq]
  have houter (r : Segment) (hr : 1 ≤ t * (r : ℝ)) : v r ≤ 0 := by
    have h := outside_ballPotential_le le_rfl hα hαN he hf le_rfl hr
    rw [hbe] at h
    rw [hv_cov]
    exact mul_nonpos_of_nonneg_of_nonpos hkp.le (sub_nonpos.mpr h)
  have hvaxis : v axis = k * u axis := by
    have h : t * (axis : ℝ) ≤ 1 := by change t * 0 ≤ 1; simpa only [mul_zero] using zero_le_one
    rw [hinner axis h]
    change k * u (clamp (t * 0)) = _
    rw [mul_zero, clamp_zero]
  have hva : Antitone v := by
    intro r s hrs
    have hrr : t * (r : ℝ) ≤ t * (s : ℝ) := mul_le_mul_of_nonneg_left hrs htp.le
    by_cases hs : t * (s : ℝ) ≤ 1
    · rw [hinner s hs, hinner r (hrr.trans hs)]
      exact mul_le_mul_of_nonneg_left (clamp_anti_comp hu.anti htp.le hrs) hkp.le
    · by_cases hr : t * (r : ℝ) ≤ 1
      · refine (houter s (le_of_not_ge hs)).trans ?_
        rw [hinner r hr]
        exact mul_nonneg hkp.le (hu.nn _)
      · rw [hv_cov s, hv_cov r]
        have h := outside_ballPotential_le le_rfl hα hαN he hf (le_of_not_ge hr) hrr
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hkp.le
  have hgp (r : Segment) : g r = (max (v r) 0) ^ n := by
    change k ^ n * f (clamp (t * (r : ℝ))) = _
    by_cases hr : t * (r : ℝ) ≤ 1
    · rw [hinner r hr, max_eq_left (mul_nonneg hkp.le (hu.nn _)), hu.pow,
        Real.mul_rpow hkp.le (hu.nn _)]
    · rw [clamp_edge (le_of_not_ge hr), hfe, mul_zero,
        max_eq_right (houter r (le_of_not_ge hr)), Real.zero_rpow hn0.ne']
  have hvedge : v edge ≤ -(A * B) * (k - 1) := by
    have h1 : B * (k - 1) ≤ t - 1 := positive_power_gain hβ hk hkL
    have h2 := (mul_le_mul_of_nonneg_left h1 hA.le).trans (Aprop t ht htM)
    rw [hbe] at h2
    have h3 : 0 ≤ c - ballPotential 1 α e f t :=
      (mul_nonneg hA.le (mul_nonneg hB.le (sub_nonneg.mpr hk.le))).trans h2
    have h4 := le_mul_of_one_le_left h3 hk.le
    rw [hv_cov]
    change k * (ballPotential 1 α e f (t * 1) - c) ≤ _
    rw [mul_one]
    calc
      _ = -(k * (c - ballPotential 1 α e f t)) := by ring
      _ ≤ -(c - ballPotential 1 α e f t) := neg_le_neg h4
      _ ≤ -(A * (B * (k - 1))) := neg_le_neg h2
      _ = _ := by ring
  refine ⟨v, g, hgp, hva, (fun _ _ h => max_le_max (hva h) le_rfl), hvaxis, hv_eq, hvedge, ?_⟩
  intro r
  have h := hva (show axis ≤ r from r.property.1)
  rw [hvaxis] at h
  exact max_le h (mul_nonneg hkp.le (hu.nn axis))

private theorem p2_rigidity_one {α n : ℝ} (hα : 0 < α) (hα1 : α < 1) (hn : 1 < n) :
    Rigid 1 α n := by
  intro e T he hT hk
  have hst : Lens.Steep T n := steep_one hα hα1 hn he hT
  have hcenter : Lens.Center T := fun hV hn' hVe hz hw heq =>
    center_zero_one hα hα1 he hT hV hn' hVe hz hw heq
  have hsh : Lens.Compression T n := by
    intro c L u f hu hL
    obtain ⟨C, hC, hr⟩ := shrink_one hα hα1 hn he hT hu hL
    refine ⟨C, hC, ?_⟩
    intro k hk hk'
    obtain ⟨v, g, hg, hv, _, ha', heq, hd, _⟩ := hr k hk hk'
    have ht : v edge ≤ 0 :=
      hd.trans (mul_neg_of_neg_of_pos (neg_neg_of_pos hC) (sub_pos.mpr hk)).le
    exact ⟨v, g, ⟨hg, hv, heq, ht⟩, ha', hd⟩
  exact ⟨Lens.unique hn hcenter hst hsh, Lens.jacobi hn hk hcenter hst hsh⟩

theorem p2_rigidity_allN {N : ℕ} {α n : ℝ}
    (hN : 1 ≤ N) (hα : 0 < α) (ha : α < min 2 (N : ℝ)) (hn : 1 < n) :
    Tf031Proof.Transfer031.Rigid N α n := by
  by_cases hN2 : 2 ≤ N
  · exact Tf031Proof.Transfer031.p2_rigidity hN2 hα (lt_min_iff.mp ha).1 hn
  · have hN1 : N = 1 := by omega
    subst hN1
    have hα1 : α < 1 := by simpa using (lt_min_iff.mp ha).2
    exact p2_rigidity_one hα hα1 hn

end
end

end Tf034Case1
