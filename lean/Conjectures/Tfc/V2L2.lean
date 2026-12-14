import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped Topology

private theorem v2l2_low_scalar {r a b p q s : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hab : a ≤ b) (hp : 1 < p) (hq : 1 < q)
    (hpq : p.HolderConjugate q) (hs : 2 * q = s) (z : ℝ) :
    ((r ^ (-a) - 1) / a) * z ^ 2 ≤ (r ^ (-(b*p)) + |z| ^ s) / b := by
  have hb := ha.trans_le hab
  have hc := (convexOn_rpow_left hr).2 (mem_univ (-b)) (mem_univ 0)
    (div_nonneg ha.le hb.le) (sub_nonneg.mpr ((div_le_one hb).2 hab))
    (show a / b + (1 - a / b) = 1 by ring)
  have he : a / b * -b = -a := by field_simp
  simp only [smul_eq_mul, mul_zero, add_zero, he, Real.rpow_zero, mul_one] at hc
  have hw : (r ^ (-a) - 1) / a ≤ r ^ (-b) / b := by
    rw [div_le_iff₀ ha]
    linarith only [hc, div_nonneg ha.le hb.le,
      show a / b * r ^ (-b) = r ^ (-b) / b * a by ring]
  have hy := Real.young_inequality_of_nonneg (Real.rpow_nonneg hr.le (-b)) (sq_nonneg z) hpq
  have hz : (z^2) ^ q = |z| ^ s := by
    rw [← sq_abs z, ← Real.rpow_natCast_mul (abs_nonneg z)]
    norm_num [hs]
  rw [← Real.rpow_mul hr.le, neg_mul, hz] at hy
  calc
    _ ≤ r ^ (-b) / b * z^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg z)
    _ = (r ^ (-b) * z^2) / b := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hy.trans (add_le_add
      (div_le_self (Real.rpow_nonneg hr.le _) hp.le)
      (div_le_self (Real.rpow_nonneg (abs_nonneg z) _) hq.le))) hb.le

private theorem v2l2_high_scalar {r R a : ℝ} (hR : 1 < R) (hr : R < r) (ha : 0 < a) :
    1 ≤ (1 / Real.log R + a) * ((1 - r ^ (-a)) / a) := by
  have hL := Real.log_pos hR
  have hR0 : 0 < R := by linarith
  have hr0 := hR0.trans hr
  have hpow : 0 < r ^ a := Real.rpow_pos_of_pos hr0 _
  have h : Real.log R * a + 1 ≤ r ^ a := by
    rw [Real.rpow_def_of_pos hr0]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right
      (Real.log_le_log hR0 hr.le) ha.le) 1).trans (Real.add_one_le_exp _)
  rw [Real.rpow_neg hr0.le]
  field_simp
  nlinarith only [h]

set_option maxHeartbeats 800000 in
private theorem v2l2_low {n : ℕ} {m b B : ℝ} (hn : 0 < n) (hm : 1 < m) (hm' : m < 2)
    (hb : 0 < b) (hb' : b < n * (2-m) / m) :
    ∃ D : ℝ, ∀ (a : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℝ), 0 < a → a ≤ b →
      MemLp g (ENNReal.ofReal (m/(m-1))) volume →
      (∫ x, |g x| ^ (m/(m-1))) ≤ B →
      (∫ x in Metric.ball 0 1, ((‖x‖ ^ (-a) - 1)/a) * g x ^ 2) ≤ D := by
  let X := EuclideanSpace ℝ (Fin n)
  let p := m / (2-m)
  let q := m / (2*(m-1))
  let s := m / (m-1)
  have hm0 : 0 < m := by linarith
  have h1 : 0 < m-1 := by linarith
  have h2 : 0 < 2-m := by linarith
  have hs : 0 < s := div_pos hm0 h1
  have hp : 1 < p := (one_lt_div h2).2 (by linarith)
  have hq : 1 < q := (one_lt_div (by positivity : 0 < 2*(m-1))).2 (by linarith)
  have hpq : p.HolderConjugate q := by
    refine Real.holderConjugate_iff.mpr ⟨hp, ?_⟩
    dsimp [p,q]
    rw [inv_div, inv_div]
    field_simp
    ring
  have hsq : 2*q = s := by
    dsimp [q,s]
    field_simp
  have hdim : Module.finrank ℝ X = n := by simp [X]
  have hd : 1 ≤ Module.finrank ℝ X := hdim.symm ▸ hn
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (R := ℝ) hd
  have hbp : b*p < Module.finrank ℝ X := by
    rw [hdim]
    dsimp [p]
    rw [← mul_div_assoc, div_lt_iff₀ h2]
    exact (lt_div_iff₀ hm0).mp hb'
  let U := Metric.ball (0:X) 1
  let w (x : X) := ‖x‖ ^ (-(b*p))
  have hw : IntegrableOn w U := by
    refine integrableOn_ball_of_norm_le_rpow hd (C := 1) hbp ?_ ?_
    · filter_upwards with x
      rw [Real.norm_of_nonneg (show 0 ≤ w x from Real.rpow_nonneg (norm_nonneg x) _), one_mul]
    · exact (measurable_id.norm.pow measurable_const).aestronglyMeasurable
  refine ⟨((∫ x in U, w x) + B) / b, ?_⟩
  intro a g ha hab hg hB
  let G (x : X) := |g x| ^ s
  have hi : Integrable G := by
    have h := hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hs.le, Real.norm_eq_abs, G, s] using h
  have hne : ∀ᵐ x ∂volume.restrict U, x ≠ (0:X) :=
    ae_restrict_of_ae (volume.ae_ne _)
  calc
    _ ≤ ∫ x in U, (w x + G x) / b := by
      refine integral_mono_of_nonneg ?_ ((hw.add hi.integrableOn).div_const b) ?_
      · filter_upwards [hne, ae_restrict_mem (μ := volume) (show MeasurableSet U from measurableSet_ball)] with x hx hxU
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hx)
            (mem_ball_zero_iff.mp hxU).le (neg_nonpos.mpr ha.le))) ha.le) (sq_nonneg _)
      · filter_upwards [hne] with x hx
        exact v2l2_low_scalar (norm_pos_iff.mpr hx) ha hab hp hq hpq hsq (g x)
    _ = ((∫ x in U, w x) + ∫ x in U, G x) / b := by
      rw [integral_div, integral_add hw hi.integrableOn]
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl
      ((setIntegral_le_integral hi (ae_of_all _ fun x =>
        Real.rpow_nonneg (abs_nonneg (g x)) s)).trans hB)) hb.le

private theorem v2l2_tail {n : ℕ} {a R : ℝ} (ha : 0 < a) (hR : 1 < R)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) (hg : Integrable (fun x => g x ^ 2)) :
    (∫ x in {x | R < ‖x‖}, g x ^ 2) ≤ (1 / Real.log R + a) *
      ∫ x in {x | 1 < ‖x‖}, ((1 - ‖x‖ ^ (-a)) / a) * g x ^ 2 := by
  let X := EuclideanSpace ℝ (Fin n)
  let W (x : X) := (1 - ‖x‖ ^ (-a)) / a
  let F (x : X) := W x * g x ^ 2
  let S (t : ℝ) := {x : X | t < ‖x‖}
  have hS (t : ℝ) : MeasurableSet (S t) := measurableSet_lt measurable_const measurable_id.norm
  have hsub : S R ⊆ S 1 := fun _ hx => hR.trans hx
  have hW (x : X) (hx : x ∈ S 1) : 0 ≤ W x :=
    div_nonneg (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos
      (le_of_lt (show 1 < ‖x‖ from hx)) (neg_nonpos.2 ha.le))) ha.le
  have hn : 0 ≤ᵐ[volume.restrict (S 1)] F := by
    filter_upwards [ae_restrict_mem (μ := volume) (hS 1)] with x hx
    exact mul_nonneg (hW x hx) (sq_nonneg _)
  have hi : IntegrableOn F (S 1) := by
    have hw : Measurable W :=
      (measurable_const.sub (measurable_id.norm.pow measurable_const)).div_const _
    refine (hg.integrableOn.div_const a).mono'
      (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem (μ := volume) (hS 1), hn] with x hx hx'
    change ‖F x‖ ≤ g x ^ 2 / a
    rw [Real.norm_of_nonneg hx']
    have hu : W x ≤ 1 / a := div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (norm_nonneg x) _)) ha.le
    exact (mul_le_mul_of_nonneg_right hu (sq_nonneg (g x))).trans_eq (by ring)
  let d := 1 / Real.log R + a
  have hd : 0 ≤ d := add_nonneg (one_div_nonneg.2 (Real.log_pos hR).le) ha.le
  calc
    _ ≤ ∫ x in S R, d * F x := by
      apply setIntegral_mono_on hg.integrableOn ((hi.mono_set hsub).const_mul d) (hS R)
      intro x hx
      change g x ^ 2 ≤ d * (W x * g x ^ 2)
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (v2l2_high_scalar hR hx ha)
    _ = d * ∫ x in S R, F x := integral_const_mul d F
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hi hn (ae_of_all _ fun _ => @hsub _)) hd

set_option maxHeartbeats 800000 in
theorem Conjectures.Tfc.V2L2 : (by
    classical
    exact
      ∀ (n : ℕ) (m a₀ : ℝ), 0 < n → 1 < m → m < 2 → 0 < a₀ → a₀ < n*(2-m)/m →
        let X := EuclideanSpace ℝ (Fin n)
        ∀ (a : ℕ → ℝ) (g : ℕ → X → ℝ) (B C : ℝ),
          (∀ j, 0 < a j ∧ a j ≤ a₀) → Filter.Tendsto a Filter.atTop (nhds 0) →
          (∀ j, MeasureTheory.MemLp (g j) 2 MeasureTheory.volume ∧ MeasureTheory.MemLp (g j) (ENNReal.ofReal (m/(m-1))) MeasureTheory.volume ∧
            (∫ ξ, |g j ξ| ^ (m/(m-1))) ≤ B) →
          let low := fun j => ∫ ξ in Metric.ball (0:X) 1, ((‖ξ‖ ^ (-a j) - 1)/a j) * (g j ξ)^2
          let high := fun j => ∫ ξ in {x : X | 1 < ‖x‖}, ((1 - ‖ξ‖ ^ (-a j))/a j) * (g j ξ)^2
          (∀ j, -C ≤ low j - high j) →
          (∃ K : ℝ, (∀ j, low j ≤ K ∧ high j ≤ K) ∧
            ∀ R : ℝ, 1 < R → ∀ η : ℝ, 0 < η → ∀ᶠ j in Filter.atTop,
              (∫ ξ in {x : X | R < ‖x‖}, (g j ξ)^2) ≤ K/Real.log R + η) ∧
          (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 < R ∧ ∀ j,
            (∫ ξ in {x : X | R < ‖x‖}, (g j ξ)^2) < ε)) := by
  classical
  intro n m a₀ hn hm hm' ha₀ hb X a g B C ha hlim hg low high hC
  obtain ⟨D, hD⟩ := v2l2_low (B := B) hn hm hm' ha₀ hb
  let K := max D (D + C)
  have hK (j : ℕ) : low j ≤ K ∧ high j ≤ K := by
    have hl : low j ≤ D := hD (a j) (g j) (ha j).1 (ha j).2 (hg j).2.1 (hg j).2.2
    exact ⟨hl.trans (le_max_left _ _),
      (show high j ≤ D + C by linarith only [hl, hC j]).trans (le_max_right _ _)⟩
  have hsq (j : ℕ) : Integrable (fun x => g j x ^ 2) := by
    have h : MemLp (g j) (↑(2:ℕ)) volume := by simpa using (hg j).1
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrable_norm_pow (by decide)
  let S (R : ℝ) := {x : X | R < ‖x‖}
  let T (R : ℝ) (j : ℕ) := ∫ x in S R, g j x ^ 2
  have hev (R : ℝ) (hR : 1 < R) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ j in atTop, T R j ≤ K / Real.log R + η := by
    have ht : Tendsto (fun j => K * a j) atTop (𝓝 0) := by
      simpa using hlim.const_mul K
    filter_upwards [ht.eventually (gt_mem_nhds hη)] with j hj
    have hd : 0 ≤ 1 / Real.log R + a j := by
      have hlog := Real.log_pos hR
      have haj := (ha j).1
      positivity
    calc
      T R j ≤ (1 / Real.log R + a j) * high j :=
        v2l2_tail (ha j).1 hR (g j) (hsq j)
      _ ≤ (1 / Real.log R + a j) * K := mul_le_mul_of_nonneg_left (hK j).2 hd
      _ = K / Real.log R + K * a j := by ring
      _ ≤ _ := add_le_add le_rfl (le_of_lt hj)
  refine ⟨⟨K, hK, hev⟩, ?_⟩
  intro ε hε
  have half := half_pos hε
  have hzero : Tendsto (fun R => K / Real.log R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (hzero.eventually (gt_mem_nhds half))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev R hR (ε/2) half)
  have hanti : Antitone S := fun _ _ h _ hx => lt_of_le_of_lt h hx
  have hempty : (⋂ r : ℝ, S r) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    exact lt_irrefl ‖x‖ (mem_iInter.mp hx ‖x‖)
  have hfirst : ∀ᶠ r in atTop, ∀ j ∈ Iio N, T r j < ε := by
    apply (finite_Iio N).eventually_all.mpr
    intro j _
    have ht : Tendsto (fun r => T r j) atTop (𝓝 0) := by
      have h := tendsto_setIntegral_of_antitone
        (fun r => (show MeasurableSet (S r) from measurableSet_lt measurable_const measurable_id.norm))
        hanti ⟨0, (hsq j).integrableOn⟩
      rw [hempty, setIntegral_empty] at h
      exact h
    exact ht.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr, hpre⟩ := ((eventually_ge_atTop R).and hfirst).exists
  refine ⟨r, hR.trans_le hr, ?_⟩
  intro j
  rcases lt_or_ge j N with hj | hj
  · exact hpre j hj
  · have hmono : T r j ≤ T R j := setIntegral_mono_set (hsq j).integrableOn
      (ae_of_all _ fun x => sq_nonneg (g j x)) (ae_of_all _ fun _ => @hanti R r hr _)
    exact (hmono.trans (hN j hj)).trans_lt (by linarith only [show K / Real.log R < ε / 2 from hsmall])
