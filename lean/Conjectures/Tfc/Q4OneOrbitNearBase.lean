import Mathlib
import Conjectures.Tfc.Tf076
import Conjectures.Tfc.Tf004
import Conjectures.Tfc.Q4PotentialCover

/- A two-state estimate at the certified quartic field.
   Goldbach Proofs (Apache-2.0), revision 92af6268852726c109aeed85f3b52c4ec0a26776.
   The Hilbert space estimate adapts the high-mode argument for the derivative in
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/92af6268852726c109aeed85f3b52c4ec0a26776/lean/Conjectures/Tfc/Route255/Linearize.lean
   Here the inhomogeneity is the difference of two varying-exponent sources
   minus the certified linearization of their field difference.
   The sphere normalization follows
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/92af6268852726c109aeed85f3b52c4ec0a26776/lean/Conjectures/Tfc/Route251/Part4Ground.lean
   The reference identification and kernel conversion follow
   https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/92af6268852726c109aeed85f3b52c4ec0a26776/lean/Conjectures/Tfc/Tf076.lean
   The bridge from the original constraints follows Q4OrbitEntrance. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal InnerProductSpace
open Route255Helpers Route255Cert Route255Linearize
namespace Nearby

/- Natural variable y = sqrt(u) / v on the sphere. -/
def valAt (t : ISet) (q y : ℝ) : ℝ :=
  y + (vFun t)^(2*q-4) * y^(2*q-3)
def srcAt (t : ISet) (y : ℝ) : ℝ := 5 * vFun t * y^3
def defect (t : ISet) (q y : ℝ) : ℝ :=
  15 * vFun t * y^2 -
    phiStar t * (1 + (vFun t)^(2*q-4) * ((2*q-3) * y^(2*q-3-1)))

lemma nonneg_v (t : ISet) : 0 ≤ vFun t := by
  unfold vFun
  linarith [t.property.1]

lemma val_ge (t : ISet) (q : ℝ) {y : ℝ} (hy : 0 ≤ y) : y ≤ valAt t q y :=
  le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg (nonneg_v t) _)
    (Real.rpow_nonneg hy _))

lemma val_inc (t : ISet) {q y z : ℝ} (hq : 3 ≤ q) (hy : 0 ≤ y) (hyz : y ≤ z) :
    z-y ≤ valAt t q z - valAt t q y := by
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy hyz
    (show 0 ≤ 2*q-3 by linarith)) (Real.rpow_nonneg (nonneg_v t) (2*q-4))
  unfold valAt
  linarith

lemma val_id (t : ISet) {q y z : ℝ} (hq : 3 ≤ q) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : valAt t q y = valAt t q z) : y = z := by
  rcases le_total y z with h|h
  · linarith [val_inc t hq hy h]
  · linarith [val_inc t hq hz h]

lemma val_ref (t : ISet) : valAt t 4 (yStarField t) = WStarField t := by
  rw [WStar_eq]
  unfold valAt
  rw [show (2:ℝ)*4-4 = ((4:ℕ):ℝ) by norm_num,
      show (2:ℝ)*4-3 = ((5:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]

lemma defect_ref (t : ISet) : defect t 4 (yStarField t) = 0 := by
  unfold defect phiStar
  rw [show (2:ℝ)*4-4 = ((4:ℕ):ℝ) by norm_num,
      show (2:ℝ)*4-3-1 = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hn : 1 + 5 * (vFun t)^4 * (yStarField t)^4 ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 1700000 in
lemma defect_small {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧
     ∀ (t : ISet) (q y : ℝ), |q-4| < d → 0 ≤ y →
       |valAt t q y - WStarField t| < d → |defect t q y| ≤ e := by
  by_contra h
  push Not at h
  let a (n : ℕ) := 1/((n : ℝ)+1)/2
  have ha (n) : 0 < a n := by unfold a; positivity
  have ha' (n) : a n < 1 := by
    have hh : 1/((n:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
    unfold a
    linarith
  choose t q y hq hy hW herr using (fun n => h (a n) (ha n) (ha' n))
  have hat : Tendsto a atTop (𝓝 0) := by
    simpa [a] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const 2
  have hqt : Tendsto q atTop (𝓝 4) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hat.eventually (gt_mem_nhds hr)] with n hn
    rw [Real.dist_eq]
    exact (hq n).trans hn
  have hw0 : Tendsto (fun n => valAt (t n) (q n) (y n) - WStarField (t n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [hat.eventually (gt_mem_nhds hr)] with n hn
    rw [Real.dist_eq, sub_zero]
    exact (hW n).trans hn
  let B := ‖WStarField‖ + 1
  have hmem (n : ℕ) : (t n,y n) ∈ (univ : Set ISet) ×ˢ Icc (0:ℝ) B := by
    refine ⟨mem_univ _, hy n, ?_⟩
    have hw : WStarField (t n) ≤ ‖WStarField‖ :=
      (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm WStarField (t n))
    change y n ≤ ‖WStarField‖ + 1
    linarith [val_ge (t n) (q n) (hy n), (abs_lt.mp (hW n)).2, ha' n]
  obtain ⟨⟨s,z⟩,hmem',σ,hσ,hl⟩ := (isCompact_univ.prod isCompact_Icc).tendsto_subseq hmem
  have ht : Tendsto (t ∘ σ) atTop (𝓝 s) := hl.fst_nhds
  have hz : Tendsto (y ∘ σ) atTop (𝓝 z) := hl.snd_nhds
  have hQ := hqt.comp hσ.tendsto_atTop
  have hv : Tendsto (fun j => vFun (t (σ j))) atTop (𝓝 (vFun s)) :=
    (((continuous_const.add continuous_subtype_val).div_const (2:ℝ) : Continuous vFun).tendsto s).comp ht
  have hx := (hQ.const_mul 2).sub_const 3
  have hu := hv.rpow ((hQ.const_mul 2).sub_const 4) (Or.inr (by norm_num))
  have hval : valAt s 4 z - WStarField s = 0 := by
    have hw := (WStarField.continuous.tendsto s).comp ht
    exact tendsto_nhds_unique
      ((hz.add (hu.mul (hz.rpow hx (Or.inr (by norm_num))))).sub hw)
      (hw0.comp hσ.tendsto_atTop)
  have heq := val_id s (show (3:ℝ) ≤ 4 by norm_num) (show 0 ≤ z from hmem'.2.1)
    (yStar_pos s).le ((sub_eq_zero.mp hval).trans (val_ref s).symm)
  have hp : Tendsto (fun j => phiStar (t (σ j))) atTop (𝓝 (phiStar s)) := by
    have hY := (yStarField.continuous.tendsto s).comp ht
    exact (((hv.const_mul 15).mul (hY.pow 2)).div
      ((((hv.pow 4).const_mul 5).mul (hY.pow 4)).const_add 1) (by positivity))
  have hlim : Tendsto (fun j => defect (t (σ j)) (q (σ j)) (y (σ j))) atTop
      (𝓝 (defect s 4 z)) :=
    ((hv.const_mul 15).mul (hz.pow 2)).sub
      (hp.mul ((hu.mul (hx.mul (hz.rpow (hx.sub_const 1) (Or.inr (by norm_num))))).const_add 1))
  rw [heq, defect_ref] at hlim
  have hle := ge_of_tendsto hlim.abs (Eventually.of_forall (fun j => (herr (σ j)).le))
  rw [abs_zero] at hle
  exact he.not_ge hle

lemma secant_aux {t : ISet} {q y z e d : ℝ} (hq : 3 ≤ q) (he : 0 < e)
    (hsmall : ∀ a : ℝ, 0 ≤ a → |valAt t q a - WStarField t| < d → |defect t q a| ≤ e)
    (hy : 0 < y) (hyz : y < z)
    (h1 : |valAt t q y - WStarField t| < d)
    (h2 : |valAt t q z - WStarField t| < d) :
    |srcAt t z - srcAt t y - phiStar t * (valAt t q z - valAt t q y)| ≤
      e * |valAt t q z - valAt t q y| := by
  let f (a : ℝ) := srcAt t a - phiStar t * valAt t q a
  have hf (a : ℝ) (ha : 0 < a) : HasDerivAt f (defect t q a) a := by
    have h₁ : HasDerivAt (srcAt t) (15 * vFun t * a^2) a := by
      have h := (hasDerivAt_pow 3 a).const_mul (5 * vFun t)
      have heq : 5 * vFun t * (((3:ℕ):ℝ) * a ^ (3 - 1 : ℕ)) =
          15 * vFun t * a ^ 2 := by norm_num; ring
      rw [heq] at h
      exact h
    exact h₁.sub (((hasDerivAt_id' a).add ((Real.hasDerivAt_rpow_const
      (p:=2*q-3) (.inl ha.ne')).const_mul (vFun t ^ (2*q-4)))).const_mul (phiStar t))
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f (defect t q) hyz
    (fun a ha => (hf a (hy.trans_le ha.1)).continuousAt.continuousWithinAt)
    (fun a ha => hf a (hy.trans ha.1))
  have hcy := val_inc t hq hy.le hc.1.le
  have hcz := val_inc t hq (hy.trans hc.1).le hc.2.le
  have hbound := hsmall c (hy.trans hc.1).le (abs_lt.mpr
    ⟨by linarith [(abs_lt.mp h1).1, hc.1], by linarith [(abs_lt.mp h2).2, hc.2]⟩)
  have heq : srcAt t z - srcAt t y - phiStar t * (valAt t q z - valAt t q y)
      = defect t q c * (z-y) := by
    rw [hc', div_mul_cancel₀ _ (sub_pos.mpr hyz).ne']
    unfold f
    ring
  rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hyz)]
  exact mul_le_mul hbound ((val_inc t hq hy.le hyz.le).trans (le_abs_self _))
    (sub_pos.mpr hyz).le he.le

lemma secant {t : ISet} {q y z e d : ℝ} (hq : 3 ≤ q) (he : 0 < e)
    (hsmall : ∀ a : ℝ, 0 ≤ a → |valAt t q a - WStarField t| < d → |defect t q a| ≤ e)
    (hy : 0 < y) (hz : 0 < z)
    (h1 : |valAt t q y - WStarField t| < d)
    (h2 : |valAt t q z - WStarField t| < d) :
    |srcAt t y - srcAt t z - phiStar t * (valAt t q y - valAt t q z)| ≤
      e * |valAt t q y - valAt t q z| := by
  rcases lt_trichotomy y z with h|h|h
  · have H := secant_aux hq he hsmall hy h h1 h2
    rw [abs_sub_comm (valAt t q y)]
    rw [← abs_neg (srcAt t y - _ - _), show
      -(srcAt t y - srcAt t z - phiStar t * (valAt t q y - valAt t q z)) =
      srcAt t z - srcAt t y - phiStar t * (valAt t q z - valAt t q y) by ring]
    exact H
  · simp [h]
  · exact secant_aux hq he hsmall hz h h2 h1

/- The high modes have eigenvalues at most 1/6. For the low modes
   we use the certified inverse of the five dimensional residual. -/
private lemma seq_norm_sq (a : lp (fun _ : ℕ => ℝ) 2) : ‖a‖ ^ 2 = ∑' j : ℕ, (a j) ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum hp a
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  have hrhs : (∑' j : ℕ, ‖a j‖ ^ (2 : ℝ)) = ∑' j : ℕ, (a j) ^ 2 := by
    refine tsum_congr fun j => ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [Real.rpow_two] at h
  rw [h, hrhs]

def mult : FieldT := ⟨phiStar, continuous_phiStar⟩

set_option maxHeartbeats 2400000 in
lemma modes_bound (D R : FieldT)
    (hd : ∀ j : ℕ, cfFun D j =
      ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D)⟫_ℝ / ((j : ℝ) + 1)) :
    ∃ h : Fin 5 → ℝ, ‖toH D - linH h‖ ≤ 3 * ‖toLpC R‖ ∧
      ‖linJ h‖ ≤ 18 * ‖toLpC R‖ := by
  let h : Fin 5 → ℝ := fun i => cfFun D i.val
  set E : HSpace := toH D - linH h
  have hE_norm : ‖E‖ ≤ 3 * ‖toLpC R‖ := by
    have hrepr : ‖E‖ ^ 2 = ∑' j : ℕ, (hBasis.repr E j) ^ 2 := by
      rw [← LinearIsometryEquiv.norm_map hBasis.repr, seq_norm_sq]
    have hlow_zero : ∀ j : ℕ, j < 5 → hBasis.repr E j = 0 := fun j hj => by
      dsimp only [E]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hBasis_repr_apply, hBasis_repr_apply]
      change ⟪U_Lp j, toLpC D⟫_ℝ - ⟪U_Lp j, (linH h).val⟫_ℝ = 0
      rw [inner_toLpC_U, linH_low h ⟨j, hj⟩]
      exact sub_self _
    have hhi_eq : ∀ j : ℕ, 5 ≤ j → hBasis.repr E j =
        ⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ / ((j : ℝ) + 1) := fun j hj => by
      dsimp only [E]
      rw [map_sub, lp.coeFn_sub, Pi.sub_apply, hBasis_repr_apply, hBasis_repr_apply]
      change ⟪U_Lp j, toLpC D⟫_ℝ - ⟪U_Lp j, (linH h).val⟫_ℝ = _
      rw [inner_toLpC_U, linH_high h j hj]
      have hcfD := hd j
      rw [hcfD, ← sub_div, real_inner_comm (U_Lp j) (mulPhiLp (linH h).val), ← inner_sub_right]
      congr 1
      change ⟪U_Lp j, (toLpC R + mulPhiLp (toLpC D)) - mulPhiLp (linH h).val⟫_ℝ =
        ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D - (linH h).val)⟫_ℝ
      rw [mulPhiLp_sub, add_sub_assoc]
    have hsE : Summable (fun j : ℕ => (hBasis.repr E j) ^ 2) := by
      have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h1 := (lp.memℓp (hBasis.repr E)).summable hp
      have h2 : (2 : ENNReal).toReal = 2 := by norm_num
      rw [h2] at h1
      exact h1.congr fun j => by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hbu := orthonormal_U_Lp.inner_products_summable (toLpC R + mulPhiLp E.val)
    have hsq_le : ‖E‖ ^ 2 ≤ ((1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖) ^ 2 := by
      calc ‖E‖ ^ 2
          ≤ ∑' j : ℕ, (1 / 36 : ℝ) * ‖⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ‖ ^ 2 := by
            rw [hrepr]
            refine hsE.tsum_le_tsum (fun j => ?_) (hbu.mul_left _)
            by_cases hj : j < 5
            · rw [hlow_zero j hj]; norm_num; positivity
            · rw [hhi_eq j (not_lt.mp hj), div_pow, Real.norm_eq_abs, sq_abs]
              have hge : (36 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
                have : (6 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 6 ≤ j + 1)
                nlinarith
              rw [div_le_iff₀ (by positivity)]
              nlinarith [sq_nonneg ⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ]
        _ = (1 / 36 : ℝ) * ∑' j : ℕ, ‖⟪U_Lp j, toLpC R + mulPhiLp E.val⟫_ℝ‖ ^ 2 := tsum_mul_left
        _ ≤ (1 / 36 : ℝ) * ‖toLpC R + mulPhiLp E.val‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (orthonormal_U_Lp.tsum_inner_products_le _) (by norm_num)
        _ = ((1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖) ^ 2 := by ring
    have hE1 : ‖E‖ ≤ (1 / 6 : ℝ) * ‖toLpC R + mulPhiLp E.val‖ := by
      nlinarith [norm_nonneg E, norm_nonneg (toLpC R + mulPhiLp E.val)]
    have htri := norm_add_le (toLpC R) (mulPhiLp E.val)
    have hmp := norm_mulPhiLp_le E.val
    have hEv : ‖E.val‖ = ‖E‖ := rfl
    linarith
  refine ⟨h,hE_norm,?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 18 * ‖toLpC R‖)]
  intro i
  rw [Real.norm_eq_abs]
  have hcomp : -(linJ h i) =
      ⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ / ((i.val : ℝ) + 1) := by
    have happ : linJ h i =
      ⟪mulPhiLp (linH h).val, U_Lp i.val⟫_ℝ / ((i.val : ℝ) + 1) - h i :=
      linJ_apply h i
    rw [happ, neg_sub, show h i = cfFun D i.val from rfl, hd, ← sub_div,
      real_inner_comm (U_Lp i.val) (mulPhiLp (linH h).val), ← inner_sub_right]
    congr 1
    change ⟪U_Lp i.val, toLpC R + mulPhiLp (toLpC D) - mulPhiLp (linH h).val⟫_ℝ =
      ⟪U_Lp i.val, toLpC R + mulPhiLp (toLpC D - (linH h).val)⟫_ℝ
    rw [mulPhiLp_sub, add_sub_assoc]
  rw [← abs_neg (linJ h i)]
  rw [hcomp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
  have hdiv : |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| / ((i.val : ℝ) + 1) ≤
      |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| := div_le_self (abs_nonneg _) (by linarith)
  have hcs : |⟪U_Lp i.val, toLpC R + mulPhiLp E.val⟫_ℝ| ≤ ‖toLpC R + mulPhiLp E.val‖ := by
    have := abs_real_inner_le_norm (U_Lp i.val) (toLpC R + mulPhiLp E.val)
    have hu1 : ‖U_Lp i.val‖ = 1 := orthonormal_U_Lp.1 i.val
    rw [hu1, one_mul] at this
    exact this
  have htri := norm_add_le (toLpC R) (mulPhiLp E.val)
  have hmp := norm_mulPhiLp_le E.val
  have hEv : ‖E.val‖ = ‖E‖ := rfl
  have htot : ‖toLpC R + mulPhiLp E.val‖ ≤ 18 * ‖toLpC R‖ := by linarith
  exact hdiv.trans (hcs.trans htot)

lemma inverse_estimate :
    ∃ C : ℝ, 0 < C ∧ ∀ D S : FieldT,
      (∀ j : ℕ, cfFun D j = cfFun S j / ((j:ℝ)+1)) →
      ‖toLpC D‖ ≤ C * ‖toLpC (S - mult * D)‖ := by
  let J := (LinearEquiv.ofInjectiveEndo linJ_lm linJ_injective).toContinuousLinearEquiv
  let L : (Fin 5 → ℝ) →ₗ[ℝ] HSpace :=
    { toFun := linH
      map_add' := linH_add
      map_smul' := linH_smul }
  let T := L.toContinuousLinearMap.comp J.symm.toContinuousLinearMap
  refine ⟨3 + ‖T‖ * 18, by positivity, ?_⟩
  intro D S hd
  let R := S - mult * D
  have hS : S = R + (⟨phiStar, continuous_phiStar⟩ : FieldT) * D :=
    (sub_add_cancel S (mult * D)).symm
  have hmode (j : ℕ) : cfFun D j =
      ⟪U_Lp j, toLpC R + mulPhiLp (toLpC D)⟫_ℝ / ((j:ℝ)+1) := by
    have hs := inner_toLpC_U S j
    conv_lhs at hs => rw [hS, toLpC_add, ← mulPhiLp_toLpC]
    rw [hd,hs]
  obtain ⟨h,hE,hJ⟩ := modes_bound D R hmode
  have hl : ‖linH h‖ ≤ ‖T‖ * (18 * ‖toLpC R‖) := by
    have hT : T (linJ h) = linH h := by
      change L (J.symm (J h)) = L h
      rw [J.symm_apply_apply]
    rw [← hT]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
  have htri := norm_add_le (toH D - linH h) (linH h)
  rw [sub_add_cancel, show ‖toH D‖ = ‖toLpC D‖ from rfl] at htri
  change ‖toLpC D‖ ≤ (3 + ‖T‖ * 18) * ‖toLpC R‖
  linarith

set_option maxHeartbeats 900000 in
lemma spectral_gap :
    ∃ e : ℝ, 0 < e ∧ ∀ D S : FieldT,
      (∀ j : ℕ, cfFun D j = cfFun S j / ((j:ℝ)+1)) →
      (∀ t : ISet, |S t - phiStar t * D t| ≤ e * |D t|) → D = 0 := by
  obtain ⟨C,hC,hinv⟩ := inverse_estimate
  let e := 1/(2*C)
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,?_⟩
  intro D S hmode hpoint
  let R := S - mult * D
  have hr : ‖toLpC R‖ ^ 2 ≤ (e * ‖toLpC D‖) ^ 2 := by
    rw [norm_toLpC_sq, mul_pow, norm_toLpC_sq, ← integral_const_mul]
    refine integral_mono (integrable_mu_of_continuous (R.continuous.pow 2))
      (integrable_mu_of_continuous (continuous_const.mul (D.continuous.pow 2))) fun t => ?_
    have h := pow_le_pow_left₀ (abs_nonneg _) (hpoint t) 2
    rw [sq_abs, mul_pow, sq_abs] at h
    exact h
  have hb : ‖toLpC R‖ ≤ e * ‖toLpC D‖ := by
    nlinarith [show 0 ≤ e * ‖toLpC D‖ by positivity]
  have h := (hinv D S hmode).trans (mul_le_mul_of_nonneg_left hb hC.le)
  rw [← mul_assoc, show C * e = 1 / 2 by unfold e; field_simp] at h
  have hz : toLpC D = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (toLpC D)])
  apply TfcRoute251.eq_of_toLp_eq
  change toLpC D = toLpC 0
  rw [hz]
  exact (map_zero (ContinuousMap.toLp 2 mu ℝ)).symm

def Window (q d : ℝ) (W S : FieldT) : Prop :=
  (∀ j, cfFun W j = cfFun S j / ((j:ℝ)+1)) ∧
  (∀ t, vFun t = 0 → S t = 0) ∧
  ∀ t, 0 < vFun t → ∃ y : ℝ, 0 < y ∧ W t = valAt t q y ∧ S t = srcAt t y ∧
    |valAt t q y - WStarField t| < d

lemma agreement :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ q : ℝ, |q-4| < d →
      ∀ U S V T, Window q d U S → Window q d V T → U = V := by
  obtain ⟨e,he,hgap⟩ := spectral_gap
  obtain ⟨d,hd,hd1,hs⟩ := defect_small he
  refine ⟨d,hd,hd1,?_⟩
  intro q hq U S V T hu hv
  have h3 : 3 ≤ q := by linarith [(abs_lt.mp hq).1]
  apply sub_eq_zero.mp
  apply hgap (U-V) (S-T)
  · intro j
    change cfFun (fun t => U t - V t) j = cfFun (fun t => S t - T t) j / _
    rw [cf_sub U.continuous V.continuous, cf_sub S.continuous T.continuous,
      hu.1, hv.1, sub_div]
  intro t
  change |S t - T t - phiStar t * (U t - V t)| ≤ e * |U t - V t|
  rcases (nonneg_v t).eq_or_lt with ht|ht
  · have hp : phiStar t = 0 := by simp [phiStar, ← ht]
    rw [hu.2.1 t ht.symm, hv.2.1 t ht.symm, hp]
    simpa only [zero_mul, sub_zero, abs_zero] using mul_nonneg he.le (abs_nonneg (U t - V t))
  obtain ⟨y,hy,hU,hS,h1⟩ := hu.2.2 t ht
  obtain ⟨z,hz,hV,hT,h2⟩ := hv.2.2 t ht
  rw [hU,hS,hV,hT]
  exact secant h3 he (fun a => hs t q a hq) hy hz h1 h2

open TfcRoute251 (X3 Y4 potentialFun vfFun tpFun decFun groundFun KFun KFun_eq embedFun
  clampI SFun KzonalCLM)
open TfcTf000 (Parameters IsGroundState IsPohozaevCompetitor NonnegativeAE
  SatisfiesEquation energy interaction localEnergy pohozaev_eq_localEnergy
  potential_translate isGroundState_translate_iff)

abbrev par (q : ℝ) : Parameters := ⟨3,1,3/2,q⟩
abbrev State (q : ℝ) (u : X3 → ℝ) := IsGroundState (par q) u
abbrev move (a : X3) (u : X3 → ℝ) := TfcTf000.translate (-a) u
abbrev profile (q : ℝ) (u : X3 → ℝ) :=
  TfcTf000.OriginalPositiveInverse.positiveGroundRepresentative (par q) u

def ScalarLaw (q : ℝ) (u f : X3 → ℝ) : Prop :=
  u =ᵐ[volume] f ∧ Continuous f ∧ (∀ x, 0 < f x) ∧
    (∀ x, (f x) ^ ((1:ℝ)/2) + (f x) ^ (q-3/2) = potentialFun u x) ∧
    ∀ x z, ‖x‖ = ‖z‖ → f x = f z

lemma law {q : ℝ} {u : X3 → ℝ} (hu : State q u) (hc : Q4C.Center u) :
    ScalarLaw q u (profile q u) := by
  obtain ⟨w,hw,he⟩ := hc
  let g : ℝ → ℝ := fun r => max (w r.toNNReal) 0
  have hwit : Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness u) := by
    refine ⟨⟨g,fun a _ b _ hab => max_le_max (hw (Real.toNNReal_le_toNNReal hab)) le_rfl,
      fun _ _ => le_max_right _ _, ?_⟩⟩
    filter_upwards [he,hu.2.1.2.1] with x hx hn
    change u x = w ‖x‖₊ at hx
    change u x = max (w (‖x‖).toNNReal) 0
    rw [show (‖x‖).toNNReal = ‖x‖₊ from NNReal.eq (by simp), ← hx, max_eq_left hn]
  obtain ⟨W⟩ := hwit
  obtain ⟨ha,hb,hp,hv⟩ :=
    TfcTf000.OriginalPositiveInverse.ground_canonical_p_lt_two W hu (by norm_num [par])
  refine ⟨ha,hb,hp,?_,?_⟩
  · intro x
    have hs := hv x
    change (profile q u x) ^ ((2:ℝ)-3/2) + (profile q u x) ^ (q-3/2) = potentialFun u x at hs
    rw [show (2:ℝ)-3/2 = 1/2 by norm_num] at hs
    exact hs
  · intro x z h
    have hh : TfcTf000.potential (par q) u x = TfcTf000.potential (par q) u z :=
      Q4C.round ⟨w,hw,he⟩ h
    exact congrArg (TfcTf000.OriginalPositiveInverse.branchInverse (3/2) q 0) hh

lemma vf_pos (x : X3) : 0 < vfFun x := by unfold vfFun; positivity

lemma vf_le (x : X3) : vfFun x ≤ 1 := by
  unfold vfFun
  exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖x‖])

lemma tp_val (x : X3) : (tpFun x).val = 2 * vfFun x - 1 := by
  change max (-1) (min 1 (2 * vfFun x - 1)) = _
  rw [min_eq_right (by linarith [vf_le x]), max_eq_right (by linarith [vf_pos x])]

lemma vt (x : X3) : vFun (tpFun x) = vfFun x := by
  unfold vFun
  rw [tp_val]
  ring

def pole (t : ISet) : X3 :=
  (10 * Real.sqrt ((1 - vFun t) / vFun t)) • EuclideanSpace.single (0 : Fin 3) (1:ℝ)

lemma pole_norm (t : ISet) : ‖pole t‖ = 10 * Real.sqrt ((1-vFun t) / vFun t) := by
  simp [pole, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma pole_vf {t : ISet} (ht : 0 < vFun t) : vfFun (pole t) = vFun t := by
  have hle : vFun t ≤ 1 := by unfold vFun; linarith [t.property.2]
  unfold vfFun
  rw [pole_norm, mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hle) ht.le)]
  have h : 1 + 10^2 * ((1-vFun t) / vFun t) / 100 = (vFun t)⁻¹ := by
    generalize vFun t = v at ht ⊢
    field_simp
    ring
  rw [h, inv_inv]

lemma pole_tp {t : ISet} (ht : 0 < vFun t) : tpFun (pole t) = t := by
  apply Subtype.ext
  rw [tp_val, pole_vf ht]
  unfold vFun
  ring

lemma tp_pole_norm (x : X3) : ‖pole (tpFun x)‖ = ‖x‖ := by
  rw [pole_norm, vt]
  have hh : (1 - vfFun x) / vfFun x = ‖x‖^2 / 100 := by
    unfold vfFun
    field_simp
    ring
  rw [hh, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    show (100:ℝ) = 10^2 by norm_num, Real.sqrt_sq (by norm_num)]
  ring

def amp (f : X3 → ℝ) (t : ISet) : ℝ := (f (pole t))^((1:ℝ)/2) / vFun t
def charge (f : X3 → ℝ) (t : ISet) := srcAt t (amp f t)

lemma amp_pos {f : X3 → ℝ} (hf : ∀ x, 0 < f x) {t : ISet} (ht : 0 < vFun t) :
    0 < amp f t := div_pos (Real.rpow_pos_of_pos (hf _) _) ht

lemma amp_at {u f : X3 → ℝ} {q : ℝ} (hf : ScalarLaw q u f) (x : X3) :
    amp f (tpFun x) = (f x)^((1:ℝ)/2) / vfFun x := by
  unfold amp
  rw [vt,hf.2.2.2.2 _ _ (tp_pole_norm x)]

lemma law_val {u f : X3 → ℝ} {q : ℝ} (hf : ScalarLaw q u f) (x : X3) :
    valAt (tpFun x) q (amp f (tpFun x)) = potentialFun u x / vfFun x := by
  have hx := hf.2.2.1 x
  have hv := vf_pos x
  unfold valAt
  rw [amp_at hf, vt, ← hf.2.2.2.1 x, add_div]
  congr 1
  have hpow : (vfFun x)^(2*q-3) = (vfFun x)^(2*q-4) * vfFun x := by
    rw [show 2*q-3 = (2*q-4)+1 by ring, Real.rpow_add hv, Real.rpow_one]
  rw [Real.div_rpow (Real.rpow_nonneg hx.le _) hv.le,
    ← Real.rpow_mul hx.le, show (1:ℝ)/2 * (2*q-3) = q-3/2 by ring, hpow]
  have hp := Real.rpow_pos_of_pos hv (2*q-4)
  field_simp

lemma charge_at {u f : X3 → ℝ} {q : ℝ} (hf : ScalarLaw q u f) (x : X3) :
    (vfFun x)^2 * charge f (tpFun x) / 5 = (f x)^((3:ℝ)/2) := by
  have hx := hf.2.2.1 x
  have hv := vf_pos x
  unfold charge srcAt
  have hc : ((f x)^((1:ℝ)/2))^3 = (f x)^((3:ℝ)/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    congr 1
    norm_num
  rw [amp_at hf, vt, div_pow, hc]
  field_simp

def Close (u : X3 → ℝ) (d : ℝ) : Prop :=
  ∀ x : X3, |potentialFun u x / vfFun x - WStarField (tpFun x)| < d

lemma amp_close {u f : X3 → ℝ} {q d : ℝ} (hf : ScalarLaw q u f)
    (hu : Close u d) {t : ISet} (ht : 0 < vFun t) :
    |valAt t q (amp f t) - WStarField t| < d := by
  have he := law_val hf (pole t)
  have h := hu (pole t)
  rw [← he, pole_tp ht] at h
  exact h

lemma charge_zero (f : X3 → ℝ) {t : ISet} (ht : vFun t = 0) : charge f t = 0 := by
  simp [charge, srcAt, ht]

lemma charge_cont {u f : X3 → ℝ} {q d : ℝ} (hf : ScalarLaw q u f)
    (hu : Close u d) (hd : d < 1) : Continuous (charge f) := by
  have hv : Continuous vFun := (continuous_const.add continuous_subtype_val).div_const 2
  apply continuous_iff_continuousAt.mpr
  intro t
  rcases (nonneg_v t).eq_or_lt with h|h
  · let C := ‖WStarField‖ + 1
    have bound (s : ISet) : 0 ≤ charge f s ∧ charge f s ≤ 5 * vFun s * C^3 := by
      rcases (nonneg_v s).eq_or_lt with hs|hs
      · rw [charge_zero f hs.symm, ← hs]
        simp
      have ha := amp_pos hf.2.2.1 hs
      have ham : amp f s ≤ C := by
        have hb : WStarField s ≤ ‖WStarField‖ :=
          (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm WStarField s)
        unfold C
        linarith [(abs_lt.mp (amp_close hf hu hs)).2, val_ge s q ha.le]
      exact ⟨show 0 ≤ 5 * vFun s * (amp f s)^3 by positivity,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ham 3) (by positivity)⟩
    change Tendsto (charge f) (𝓝 t) (𝓝 (charge f t))
    rw [charge_zero f h.symm]
    have he : Tendsto (fun s => 5 * vFun s * C^3) (𝓝 t) (𝓝 0) := by
      simpa only [← h, mul_zero, zero_mul] using ((hv.tendsto t).const_mul 5).mul_const (C^3)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun s => (bound s).1) (fun s => (bound s).2)
  · have hp : ContinuousAt pole t :=
      (continuousAt_const.mul (((continuousAt_const.sub hv.continuousAt).div
        hv.continuousAt h.ne').sqrt)).smul continuousAt_const
    have ha : ContinuousAt (amp f) t :=
      (((hf.2.1.continuousAt.comp hp).rpow_const (Or.inr (by norm_num))).div
        hv.continuousAt h.ne')
    exact (continuousAt_const.mul hv.continuousAt).mul (ha.pow 3)

/- Stereographic transport. The physical field has the factor vfFun x,
   while its source has the factor (vfFun x)^2 / 5. -/
lemma transport {q : ℝ} {u f : X3 → ℝ} (hf : ScalarLaw q u f)
    (S : FieldT) (hS : ∀ t, S t = charge f t) (x : X3) :
    potentialFun u x = vfFun x * KzonalCLM S (tpFun x) := by
  have hcongr : (fun y : X3 => KFun (x-y) * |u y|^((3:ℝ)/2)) =ᵐ[volume]
      fun y => (TfcRoute251.vFun y ^ 2 * S (clampI (SFun y 3)) / 5) /
        (2 * Real.pi ^ 2 * ‖x-y‖^2) := by
    filter_upwards [hf.1] with y hy
    rw [hy, abs_of_pos (hf.2.2.1 y), KFun_eq, ← TfcRoute251.tpFun_eq_clampI,
      ← TfcRoute251.vfFun_eq_vFun, hS, charge_at hf]
    ring
  let H : Y4 → ℝ := fun s => S (clampI (s 3))
  have hm : Measurable H :=
    S.continuous.measurable.comp (TfcRoute251.continuous_clampI.measurable.comp
      (EuclideanSpace.proj (3 : Fin 4)).continuous.measurable)
  unfold potentialFun
  rw [integral_congr_ae hcongr, TfcRoute251.V2F3_potential_eq hm x]
  have hK : (∫ s : Y4, H s / (2 * Real.pi ^ 2 * ‖SFun x - s‖ ^ 2) ∂TfcRoute251.μS3) =
      KzonalCLM S (clampI (SFun x 3)) :=
    TfcRoute251.sphere_zonal_eq_Kzonal S (TfcRoute251.SFun_mem_sphere x)
  rw [hK, TfcRoute251.vfFun_eq_vFun, TfcRoute251.tpFun_eq_clampI]

lemma represent {q d : ℝ} {u f : X3 → ℝ} (hf : ScalarLaw q u f)
    (hu : Close u d) (hd : d < 1) :
    ∃ W S : FieldT, Window q d W S ∧ ∀ x, W (tpFun x) = potentialFun u x / vfFun x := by
  let S : FieldT := ⟨charge f,charge_cont hf hu hd⟩
  let W : FieldT := KzonalCLM S
  have hw (x : X3) : W (tpFun x) = potentialFun u x / vfFun x := by
    rw [transport hf S (fun _ => rfl), mul_div_cancel_left₀ _ (vf_pos x).ne']
  refine ⟨W,S,⟨fun j => TfcRoute251.cf_Kzonal S j, fun _ h => charge_zero f h, ?_⟩,hw⟩
  intro t ht
  refine ⟨amp f t, amp_pos hf.2.2.1 ht, ?_, rfl, amp_close hf hu ht⟩
  have h := (hw (pole t)).trans (law_val hf (pole t)).symm
  rw [pole_tp ht] at h
  exact h

lemma equals_of_close {q d : ℝ} (hq : 3 ≤ q) (hd : d < 1)
    (h : ∀ U S V T, Window q d U S → Window q d V T → U = V)
    {u w : X3 → ℝ} (hu : State q u) (hc : Q4C.Center u) (ha : Close u d)
    (hw : State q w) (hk : Q4C.Center w) (hb : Close w d) :
    u =ᵐ[volume] w := by
  have hu' := law hu hc
  have hw' := law hw hk
  obtain ⟨U,S,hUS,hU⟩ := represent hu' ha hd
  obtain ⟨V,T,hVT,hV⟩ := represent hw' hb hd
  have he := h U S V T hUS hVT
  have haeq (x : X3) : amp (profile q u) (tpFun x) = amp (profile q w) (tpFun x) := by
    have hv : 0 < vFun (tpFun x) := by rw [vt]; exact vf_pos x
    apply val_id _ hq (amp_pos hu'.2.2.1 hv).le (amp_pos hw'.2.2.1 hv).le
    rw [law_val hu', law_val hw', ← hU, ← hV, he]
  filter_upwards [hu'.1,hw'.1] with x hx hy
  have ht := haeq x
  rw [amp_at hu', amp_at hw'] at ht
  have hr := congrArg (fun z : ℝ => z * vfFun x) ht
  simp only [div_mul_cancel₀ _ (vf_pos x).ne'] at hr
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hr
  change u x = w x
  rw [hx,hy,← Real.sq_sqrt (hu'.2.2.1 x).le,hr,Real.sq_sqrt (hw'.2.2.1 x).le]

abbrev PF := X3 → ℝ

lemma valid {q : ℝ} (hq : 3 ≤ q) : (par q).IsAdmissible := by
  norm_num [TfcTf000.Parameters.IsAdmissible, par]
  linarith

def Legal (q : ℝ) (w : PF) : Prop :=
  MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal q) volume ∧
  ¬ (w =ᵐ[volume] (fun _ => 0)) ∧
  (↑(3:ℕ):ℝ) * localEnergy (par q) w -
    ((↑(3:ℕ):ℝ)+1) * interaction (par q) w / (2*(3/2)) = 0

def Raw (q : ℝ) (u : PF) : Prop :=
  Legal q u ∧ NonnegativeAE u ∧ SatisfiesEquation (par q) u ∧
    ∀ w, Legal q w → energy (par q) u ≤ energy (par q) w

theorem leg (q : ℝ) (w : PF) : Legal q w ↔ IsPohozaevCompetitor (par q) w := by
  unfold Legal IsPohozaevCompetitor
  rw [pohozaev_eq_localEnergy]
  constructor
  · rintro ⟨h,j,k,l⟩
    exact ⟨⟨h,j⟩,k,l⟩
  · rintro ⟨⟨h,j⟩,k,l⟩
    exact ⟨h,j,k,l⟩

theorem raw_eq {q : ℝ} (hq : 3 ≤ q) (u : PF) : Raw q u ↔ State q u := by
  simp only [Raw, leg]
  constructor
  · rintro ⟨hc,hn,he,hm⟩
    exact ⟨valid hq,⟨hc.1,hn,hc.2.1,he⟩,hc,hm⟩
  · intro h
    exact ⟨h.2.2.1,h.2.1.2.1,h.2.1.2.2.2,h.2.2.2⟩


/- Identify every centered reference using the verified quartic certificate. -/
set_option maxHeartbeats 1200000 in
lemma reference {u : PF} (h : State 4 u) (hc : Q4C.Center u) (x : X3) :
    potentialFun u x = vfFun x * WStarField (tpFun x) := by
  have hu : groundFun u := (raw_eq (by norm_num : (3:ℝ) ≤ 4) u).mpr h
  have hd : decFun 0 u := by
    obtain ⟨w,hw,hu'⟩ := hc
    refine ⟨fun r => w r.toNNReal,
      fun _ _ _ _ hle => hw (Real.toNNReal_le_toNNReal hle), ?_⟩
    filter_upwards [hu'] with y hy
    rw [hy,sub_zero,show (‖y‖).toNNReal = ‖y‖₊ from NNReal.eq (by simp)]
  obtain ⟨c,hlegal,hem,hA⟩ := Tf076GroundEmbed.ground_legal hu hd
  have hE := Tf076GroundEmbed.ground_eq_minimum hu
  have hc' : c ∈ Tf076GroundEmbed.candSet := by
    apply Tf076GroundEmbed.mem_candSet_of_legal hlegal
    rw [hA,hE]
    exact Tf076RefBoost.minimumEnergy_le_41827
  rw [Tf076.minSet_eq_cStar c hc',
    show TfcRoute251.field 5 cStar = WStarField from field5_cStar] at hem
  have hl := law h hc
  have hpot : Continuous (potentialFun u) := by
    have hf := hl.2.1
    have he : potentialFun u = fun z => (profile 4 u z) ^ ((1:ℝ)/2) +
        (profile 4 u z) ^ ((4:ℝ)-3/2) := funext (fun z => (hl.2.2.2.1 z).symm)
    rw [he]
    exact (hf.rpow_const (fun _ => .inr (by norm_num))).add
      (hf.rpow_const (fun _ => .inr (by norm_num)))
  have hv : Continuous vfFun :=
    (continuous_const.add ((continuous_norm.pow 2).div_const 100)).inv₀
      (fun z => by change (1:ℝ) + ‖z‖^2 / 100 ≠ 0; positivity)
  have ht : Continuous tpFun :=
    (continuous_const.max (continuous_const.min
      ((continuous_const.mul hv).sub continuous_const))).subtype_mk _
  have heq : potentialFun u = fun z => vfFun z * WStarField (tpFun z) :=
    MeasureTheory.Measure.eq_of_ae_eq hem hpot (hv.mul (WStarField.continuous.comp ht))
  exact congrFun heq x

lemma move_state {q : ℝ} {u : PF} (h : State q u) (a : X3) : State q (move a u) :=
  (isGroundState_translate_iff (par q) (-a) u).mpr h

lemma shift_field (u : PF) (a x : X3) :
    potentialFun (move a u) x = potentialFun u (x+a) := by
  rw [← sub_neg_eq_add x a]
  exact potential_translate (par 4) (-a) u x

lemma centered {u : PF} {a : X3}
    (h : ∃ w : NNReal → ℝ, Antitone w ∧ ∀ᵐ x ∂volume, u (x+a) = w ‖x‖₊) :
    Q4C.Center (move a u) := by
  obtain ⟨w,hw,he⟩ := h
  refine ⟨w,hw,?_⟩
  filter_upwards [he] with x hx
  change u (x - -a) = w ‖x‖₊
  rw [sub_neg_eq_add]
  exact hx

lemma close_of_weight {u v : PF} {d : ℝ} (hv : State 4 v) (hc : Q4C.Center v)
    (hw : ∀ x : X3, (1+‖x‖^2) * |potentialFun u x - potentialFun v x| < d) :
    Close u d := by
  intro x
  have hh := hw x
  rw [reference hv hc x] at hh
  rw [div_sub' (vf_pos x).ne', abs_div, abs_of_pos (vf_pos x)]
  rw [div_eq_mul_inv, vfFun, inv_inv, mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (by linarith [sq_nonneg ‖x‖] : 1 + ‖x‖^2/100 ≤ 1 + ‖x‖^2) (abs_nonneg _)) hh

lemma translated {u w : PF} {a b : X3} (h : move a u =ᵐ[volume] move b w) :
    ∃ z : X3, ∀ᵐ x ∂volume, u x = w (x-z) := by
  refine ⟨a-b,?_⟩
  have he := (measurePreserving_add_right (volume : Measure X3) (-a)).quasiMeasurePreserving.ae h
  filter_upwards [he] with x hx
  change u (x + -a - -a) = w (x + -a - -b) at hx
  rw [add_sub_cancel_right, show x + -a - -b = x - (a-b) by abel] at hx
  exact hx

private lemma K_eq_KFun (x : TfcRoute251.X3) :
    (if x = 0 then (0 : ℝ) else (2 * Real.pi ^ 2 * ‖x‖ ^ 2)⁻¹) = TfcRoute251.KFun x := by
  rw [TfcRoute251.KFun_eq x]
  by_cases hx : x = 0
  · subst hx; simp
  · rw [ite_eq_right hx, one_div]

end Nearby
open Nearby
open TfcRoute251 (X3 KFun potentialFun)

set_option maxHeartbeats 2300000 in
theorem Conjectures.Tfc.Q4OneOrbitNearBase : (by
    classical
    exact
    let N : ℕ := 3;
    let α : ℝ := 1;
    let p : ℝ := 3/2;
    let X := EuclideanSpace ℝ (Fin N);
    let G := fun (q : ℝ) =>
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    let tr := fun (u v : X → ℝ) => ∃ a : X, ∀ᵐ x ∂MeasureTheory.volume, u x = v (x-a);
    let center := fun (u : X → ℝ) (a : X) => ∃ w : NNReal → ℝ, Antitone w ∧
      ∀ᵐ x ∂MeasureTheory.volume, u (x+a) = w ‖x‖₊;
    let V := fun (u : X → ℝ) (x : X) =>
      ∫ y : X, (if x = y then (0:ℝ) else (2 * Real.pi^2 * ‖x-y‖^2)⁻¹) * |u y|^p;
    let near := fun (ε : ℝ) (u v : X → ℝ) =>
      ∃ a b : X, center u a ∧ center v b ∧
        ∀ x : X, (1+‖x‖^2) * |V u (x+a) - V v (x+b)| < ε;
    ∀ v, G 4 v → ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      ∀ q : ℝ, |q-4| < δ →
        ∀ u w, G q u → G q w → near ε u v → near ε w v → tr u w) := by
  intro N α p X G tr center V near v hv
  have hg (q : ℝ) (h : 3 ≤ q) (u : PF) : G q u ↔ State q u := raw_eq h u
  have hpot (u : PF) (x : X3) : V u x = potentialFun u x := by
    apply integral_congr_ae
    refine ae_of_all _ (fun y => ?_)
    change (if x=y then 0 else (2*Real.pi^2*‖x-y‖^2)⁻¹) * |u y|^((3:ℝ)/2) =
      KFun (x-y) * |u y|^((3:ℝ)/2)
    simp only [← K_eq_KFun, sub_eq_zero]
  obtain ⟨d,hd,hd1,huniq⟩ := agreement
  refine ⟨d,d,hd,hd,hd1,?_⟩
  intro q hq u w hu hw hnu hnw
  have h3 : 3 ≤ q := by linarith [(abs_lt.mp hq).1]
  have shift (f : PF) (h : near d f v) :
      ∃ a : X3, Q4C.Center (move a f) ∧ Close (move a f) d := by
    obtain ⟨a,b,hf,hv',hs⟩ := h
    refine ⟨a,centered hf,close_of_weight
      (move_state ((hg 4 (by norm_num) v).mp hv) b) (centered hv') ?_⟩
    intro x
    rw [shift_field,shift_field,← hpot,← hpot]
    exact hs x
  obtain ⟨a,hca,ha⟩ := shift u hnu
  obtain ⟨b,hcb,hb⟩ := shift w hnw
  exact translated (equals_of_close h3 hd1 (huniq q hq)
    (move_state ((hg q h3 u).mp hu) a) hca ha
    (move_state ((hg q h3 w).mp hw) b) hcb hb)
