import Conjectures.Tfc.Route254.Regularity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Real Set Filter Topology
open scoped ENNReal Polynomial

namespace Route254Helpers

/-! ### Section 1: Exact Spectral-Physical Intertwining Identity for Ground States -/

lemma cf_W_eq_integral_u32 {u : X3 → ℝ} (hu32 : Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)))
    {W : FieldT} (hembed : ∀ x : X3, potentialFun u x = vfFun x * W (tpFun x)) (l : ℕ) :
    ((l : ℝ) + 1) * cfFun W l =
      (5 / (250 * Real.pi ^ 2)) * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
  have h1 := (integral_vf3_comp_tp (W.continuous.mul (continuous_U l))).2
  change ∫ x : X3, (vfFun x) ^ 3 * (W (tpFun x) * UFun l (tpFun x)) = 250 * Real.pi ^ 2 * cfFun W l at h1
  have hrew : (fun x : X3 => (vfFun x) ^ 3 * (W (tpFun x) * UFun l (tpFun x))) =
      fun x => (vfFun x) ^ 2 * UFun l (tpFun x) * potentialFun u x := by
    ext x; rw [hembed x]; ring
  rw [hrew] at h1
  -- Set up Fubini on F(x, y) = (vfFun x)^2 * UFun l (tpFun x) * KFun (x - y) * |u y|^(3/2)
  let F : X3 × X3 → ℝ := fun p =>
    (vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2) * |u p.2| ^ (3 / 2 : ℝ)
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
    have h1m : AEStronglyMeasurable (fun p : X3 × X3 => (vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2))
        (volume.prod volume) :=
      ((((continuous_vfFun.pow 2).comp continuous_fst).mul
        ((continuous_U l).comp (continuous_tpFun.comp continuous_fst))).measurable.mul
        (measurable_KFun.comp (measurable_fst.sub measurable_snd))).aestronglyMeasurable
    have h2m : AEStronglyMeasurable (fun p : X3 × X3 => |u p.2| ^ (3 / 2 : ℝ)) (volume.prod volume) :=
      hu32.aestronglyMeasurable.comp_snd
    exact h1m.mul h2m
  have hF_int : Integrable F (volume.prod volume) := by
    have hFx_meas : ∀ y : X3, Measurable (fun x : X3 => F (x, y)) := fun y =>
      ((((continuous_vfFun.pow 2).mul ((continuous_U l).comp continuous_tpFun)).measurable.mul
        (measurable_KFun.comp (measurable_id.sub (measurable_const (a := y))))).mul
        (measurable_const (a := |u y| ^ (3 / 2 : ℝ))))
    rw [integrable_prod_iff' hF_meas]
    refine ⟨?_, ?_⟩
    · filter_upwards with y
      have hinty := (integral_K_vf2 y).1
      have hsym : Integrable (fun x : X3 => KFun (x - y) * (vfFun x) ^ 2) := by
        refine hinty.congr (Filter.Eventually.of_forall (fun x => ?_))
        dsimp only
        rw [← KFun_symm (y - x), neg_sub]
      refine ((hsym.const_mul (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)))).mono' ?_ ?_
      · exact (hFx_meas y).aestronglyMeasurable
      · filter_upwards with x
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg (vfFun x)), abs_of_nonneg (KFun_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hU := abs_U_le l (tpFun x)
        have hnn : 0 ≤ (vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ) := by
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (KFun_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
        have hmul := mul_le_mul_of_nonneg_right hU hnn
        linarith [show |UFun l (tpFun x)| * ((vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ)) =
            (vfFun x) ^ 2 * |UFun l (tpFun x)| * KFun (x - y) * |u y| ^ (3 / 2 : ℝ) by ring,
          show ((l : ℝ) + 1) * ((vfFun x) ^ 2 * KFun (x - y) * |u y| ^ (3 / 2 : ℝ)) =
            ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) * (KFun (x - y) * (vfFun x) ^ 2) by ring]
    · -- Integrability of y ↦ ∫ x, ‖F (x, y)‖ <= 5 * (l + 1) * |u y|^(3/2)
      have haesm_int : AEStronglyMeasurable (fun y : X3 => ∫ x : X3, ‖F (x, y)‖) volume := by
        have hG_sm : StronglyMeasurable (fun p : X3 × X3 =>
            ‖(vfFun p.1) ^ 2 * UFun l (tpFun p.1) * KFun (p.1 - p.2)‖) :=
          (((((continuous_vfFun.pow 2).comp continuous_fst).mul
            ((continuous_U l).comp (continuous_tpFun.comp continuous_fst))).measurable.mul
            (measurable_KFun.comp (measurable_fst.sub measurable_snd))).norm).stronglyMeasurable
        have hfact : (fun y : X3 => ∫ x : X3, ‖F (x, y)‖) =
            fun y => (∫ x : X3, ‖(vfFun x) ^ 2 * UFun l (tpFun x) * KFun (x - y)‖) * |u y| ^ (3 / 2 : ℝ) := by
          ext y
          have hpt_n : (fun x : X3 => ‖F (x, y)‖) =
              fun x => ‖(vfFun x) ^ 2 * UFun l (tpFun x) * KFun (x - y)‖ * |u y| ^ (3 / 2 : ℝ) := by
            ext x; dsimp only [F]
            rw [norm_mul, Real.norm_eq_abs (|u y| ^ (3 / 2 : ℝ)),
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          rw [hpt_n, integral_mul_const]
        rw [hfact]
        exact hG_sm.integral_prod_left'.aestronglyMeasurable.mul hu32.aestronglyMeasurable
      refine (hu32.const_mul (5 * ((l : ℝ) + 1))).mono' haesm_int ?_
      filter_upwards with y
      have hnn_int : 0 ≤ ∫ x : X3, ‖F (x, y)‖ := integral_nonneg (fun _ => norm_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn_int]
      have hpt : ∀ x : X3, ‖F (x, y)‖ ≤ (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (KFun (y - x) * (vfFun x) ^ 2) := by
        intro x
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg _), abs_of_nonneg (KFun_nonneg _),
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← KFun_symm (x - y), neg_sub]
        have hU := abs_U_le l (tpFun x)
        have hnn : 0 ≤ KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ) :=
          mul_nonneg (mul_nonneg (KFun_nonneg _) (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)
        have hmul := mul_le_mul_of_nonneg_right hU hnn
        linarith [show |UFun l (tpFun x)| * (KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ)) =
            (vfFun x) ^ 2 * |UFun l (tpFun x)| * KFun (y - x) * |u y| ^ (3 / 2 : ℝ) by ring,
          show ((l : ℝ) + 1) * (KFun (y - x) * (vfFun x) ^ 2 * |u y| ^ (3 / 2 : ℝ)) =
            ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) * (KFun (y - x) * (vfFun x) ^ 2) by ring]
      have hint_x : Integrable (fun x : X3 => ‖F (x, y)‖) := by
        refine ((integral_K_vf2 y).1.const_mul (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ))).mono'
          (hFx_meas y).norm.aestronglyMeasurable ?_
        filter_upwards with x
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt x
      calc
        ∫ x : X3, ‖F (x, y)‖
          ≤ ∫ x : X3, (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (KFun (y - x) * (vfFun x) ^ 2) :=
            integral_mono hint_x ((integral_K_vf2 y).1.const_mul _) hpt
        _ = (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (5 * vfFun y) := by
            rw [integral_const_mul, (integral_K_vf2 y).2]
        _ ≤ 5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) := by
            have hle1 := vfFun_le_one y
            have hnn : 0 ≤ 5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ) :=
              mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
            nlinarith [show (((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * (5 * vfFun y) =
              (5 * ((l : ℝ) + 1) * |u y| ^ (3 / 2 : ℝ)) * vfFun y by ring]
  have hpull : ∫ x : X3, (vfFun x) ^ 2 * UFun l (tpFun x) * potentialFun u x =
      ∫ x : X3, ∫ y : X3, F (x, y) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    dsimp only [potentialFun, F]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun y => by ring))
  rw [hpull, integral_integral_swap hF_int] at h1
  -- Evaluate inner x-integral for a.e. y (y ≠ 0) via integral_K_vf2_U
  have heval_y : ∀ᵐ y : X3 ∂volume,
      ∫ x : X3, F (x, y) = (5 / ((l : ℝ) + 1)) * (vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ)) := by
    have hne0 : ∀ᵐ y : X3 ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with y hy0
    have hrew_x : (fun x : X3 => F (x, y)) =
        fun x => (KFun (y - x) * (vfFun x) ^ 2 * UFun l (tpFun x)) * |u y| ^ (3 / 2 : ℝ) := by
      ext x; dsimp only [F]; rw [← KFun_symm (x - y), neg_sub]; ring
    rw [hrew_x, integral_mul_const, (integral_K_vf2_U l hy0).2]
    ring
  rw [integral_congr_ae heval_y, integral_const_mul] at h1
  have hl_ne : (l : ℝ) + 1 ≠ 0 := by positivity
  have hpi_ne : 250 * Real.pi ^ 2 ≠ 0 := by positivity
  have hmul : ((l : ℝ) + 1) * (250 * Real.pi ^ 2 * cfFun W l) =
      5 * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
    rw [← h1]; field_simp [hl_ne]
  calc
    ((l : ℝ) + 1) * cfFun W l
      = ((l : ℝ) + 1) * (250 * Real.pi ^ 2 * cfFun W l) / (250 * Real.pi ^ 2) := by
        field_simp [hpi_ne]
    _ = (5 * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ)) / (250 * Real.pi ^ 2) := by
        rw [hmul]
    _ = 5 / (250 * Real.pi ^ 2) * ∫ y : X3, vfFun y * UFun l (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
        ring

/-! ### Section 2: Elementary Real Holder (4/3, 4) Bound on ℝ³ -/

lemma young_3_1 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ 3 * y ≤ (3 / 4 : ℝ) * x ^ 4 + (1 / 4 : ℝ) * y ^ 4 := by
  have h : 0 ≤ (x - y) ^ 2 * (3 * x ^ 2 + 2 * x * y + y ^ 2) :=
    mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg x, sq_nonneg y])
  nlinarith

lemma conjunct1_holder {u : X3 → ℝ} (hu2 : MemLp u 2 volume)
    (hu32 : Integrable (fun y : X3 => |u y| ^ (3 / 2 : ℝ)))
    {W : FieldT} (hembed : ∀ x : X3, potentialFun u x = vfFun x * W (tpFun x))
    (m : ℕ) (p : Fin m → ℝ) :
    let P := fun t : ISet => ∑ i : Fin m, p i * UFun i t
    (∑ i : Fin m, p i * ((i : ℝ) + 1) * cfFun W i) ≤
      5 * ((∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2)) ^ (3 / 4 : ℝ) *
        (∫ t, vFun t * (max (P t) 0) ^ 4 ∂mu) ^ (1 / 4 : ℝ) := by
  intro P
  have hP_cont : Continuous P :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_U i.val))
  have hint_term : ∀ i : Fin m, Integrable (fun y : X3 => p i * (vfFun y * UFun i (tpFun y) * |u y| ^ (3 / 2 : ℝ))) := by
    intro i
    have haesm_i : AEStronglyMeasurable (fun y : X3 => p i * (vfFun y * UFun i (tpFun y) * |u y| ^ (3 / 2 : ℝ))) volume := by
      have hm1 : Continuous (fun y : X3 => p i * (vfFun y * UFun i (tpFun y))) :=
        continuous_const.mul (continuous_vfFun.mul ((continuous_U i.val).comp continuous_tpFun))
      exact (hm1.aestronglyMeasurable.mul hu32.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall (fun y => by simp only [Pi.mul_apply]; ring))
    refine (hu32.const_mul (|p i| * ((i.val : ℝ) + 1))).mono' haesm_i ?_
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
        abs_of_pos (vfFun_pos y), abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hv1 := vfFun_le_one y
      have hU := abs_U_le i.val (tpFun y)
      have h1 : vfFun y * |UFun i (tpFun y)| ≤ (i.val : ℝ) + 1 := by
        nlinarith [vfFun_pos y, abs_nonneg (UFun i (tpFun y))]
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (p i))
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (abs_nonneg (u y)) (3 / 2 : ℝ))
      linarith [show |p i| * (vfFun y * |UFun i (tpFun y)|) * |u y| ^ (3 / 2 : ℝ) =
        |p i| * (vfFun y * |UFun i (tpFun y)| * |u y| ^ (3 / 2 : ℝ)) by ring]
  have hsum_eq : (∑ i : Fin m, p i * ((i : ℝ) + 1) * cfFun W i) =
      (5 / (250 * Real.pi ^ 2)) * ∫ y : X3, vfFun y * P (tpFun y) * |u y| ^ (3 / 2 : ℝ) := by
    have hrew : ∀ i : Fin m, p i * ((i : ℝ) + 1) * cfFun W i =
        (5 / (250 * Real.pi ^ 2)) * ∫ y : X3, p i * (vfFun y * UFun i (tpFun y) * |u y| ^ (3 / 2 : ℝ)) := by
      intro i
      rw [integral_const_mul, mul_assoc, cf_W_eq_integral_u32 hu32 hembed i.val]; ring
    simp_rw [hrew, ← Finset.mul_sum, ← integral_finsetSum _ (fun i _ => hint_term i)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall (fun y => ?_))
    dsimp only [P]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsum_eq]
  -- Bound P <= max P 0
  have hint_P : Integrable (fun y : X3 => vfFun y * P (tpFun y) * |u y| ^ (3 / 2 : ℝ)) := by
    have hrew : (fun y : X3 => vfFun y * P (tpFun y) * |u y| ^ (3 / 2 : ℝ)) =
        fun y => ∑ i : Fin m, p i * (vfFun y * UFun i (tpFun y) * |u y| ^ (3 / 2 : ℝ)) := by
      ext y; dsimp only [P]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew]; exact integrable_finsetSum _ (fun i _ => hint_term i)
  obtain ⟨MP, hMP⟩ : ∃ MP : ℝ, ∀ t : ISet, max (P t) 0 ≤ MP := by
    obtain ⟨t₀, _, ht₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set ISet)).exists_isMaxOn
      ⟨⟨0, by norm_num⟩, Set.mem_univ _⟩ (hP_cont.max continuous_const).continuousOn
    exact ⟨max (P t₀) 0, fun t => ht₀ (Set.mem_univ t)⟩
  have hMP_nn : 0 ≤ MP := le_trans (le_max_right _ _) (hMP ⟨0, by norm_num⟩)
  have hint_Ppos : Integrable (fun y : X3 => vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ)) := by
    refine (hu32.const_mul MP).mono' ?_ ?_
    · exact ((continuous_vfFun.mul ((hP_cont.max continuous_const).comp continuous_tpFun)).aestronglyMeasurable).mul
        hu32.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (vfFun_pos y).le (le_max_right _ _))
        (Real.rpow_nonneg (abs_nonneg _) _))]
      have h1 : vfFun y * max (P (tpFun y)) 0 ≤ MP := by
        nlinarith [vfFun_pos y, vfFun_le_one y, le_max_right (P (tpFun y)) 0, hMP (tpFun y)]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (abs_nonneg _) _)
  have hle_pos : ∫ y : X3, vfFun y * P (tpFun y) * |u y| ^ (3 / 2 : ℝ) ≤
      ∫ y : X3, vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ) :=
    integral_mono hint_P hint_Ppos (fun y =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (vfFun_pos y).le)
        (Real.rpow_nonneg (abs_nonneg _) _))
  -- Apply elementary Holder (4/3, 4) via young_3_1!
  set A : ℝ := ∫ x : X3, (u x) ^ 2
  set Q : ℝ := ∫ t, vFun t * (max (P t) 0) ^ 4 ∂mu
  set B : ℝ := ∫ y : X3, (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4
  have hA_int : Integrable (fun x : X3 => (u x) ^ 2) := by
    have h2 := hu2.integrable_norm_rpow (by norm_num) (by norm_num)
    refine h2.congr (Filter.Eventually.of_forall (fun x => ?_))
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hB_pull := integral_vf3_comp_tp (F := fun t : ISet => vFun t * (max (P t) 0) ^ 4)
    (continuous_vFun.mul ((hP_cont.max continuous_const).pow 4))
  have hB_eq_fn : (fun y : X3 => (vfFun y) ^ 3 * (vFun (tpFun y) * (max (P (tpFun y)) 0) ^ 4)) =
      fun y => (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4 := by
    ext y; rw [vFun_tpFun y]; ring
  have hB_int : Integrable (fun y : X3 => (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4) := by
    rw [← hB_eq_fn]; exact hB_pull.1
  have hB_val : B = 250 * Real.pi ^ 2 * Q := by
    dsimp only [B, Q]; rw [← hB_eq_fn]; exact hB_pull.2
  have hA_nn : 0 ≤ A := integral_nonneg (fun _ => sq_nonneg _)
  have hQ_nn : 0 ≤ Q := integral_nonneg (fun t => mul_nonneg (vFun_nonneg t) (by positivity))
  have hB_nn : 0 ≤ B := by rw [hB_val]; positivity
  have hholder : ∫ y : X3, vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ) ≤
      A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by
    by_cases hA0 : A = 0
    · have hae0 : ∀ᵐ y : X3 ∂volume, (u y) ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hA_int).mp hA0
      have hint0 : ∫ y : X3, vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae0] with y hy
        have hu0 : u y = 0 := sq_eq_zero_iff.mp hy
        simp [hu0]
      rw [hint0]; positivity
    · by_cases hB0 : B = 0
      · have hae0 : ∀ᵐ y : X3 ∂volume, (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4 = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) hB_int).mp hB0
        have hint0 : ∫ y : X3, vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ) = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae0] with y hy
          have hmul0 : vfFun y * max (P (tpFun y)) 0 = 0 := by
            have h4 : (vfFun y * max (P (tpFun y)) 0) ^ 4 = 0 := by linarith [show (vfFun y * max (P (tpFun y)) 0) ^ 4 = (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4 by ring]
            exact eq_zero_of_pow_eq_zero h4
          simp [hmul0]
        rw [hint0]; positivity
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hpt : ∀ y : X3,
            (vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ)) / (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) ≤
            (3 / 4 : ℝ) * ((u y) ^ 2 / A) + (1 / 4 : ℝ) * ((vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4 / B) := by
          intro y
          set a : ℝ := |u y| ^ (1 / 2 : ℝ) / A ^ (1 / 4 : ℝ)
          set b : ℝ := (vfFun y * max (P (tpFun y)) 0) / B ^ (1 / 4 : ℝ)
          have ha_nn : 0 ≤ a := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hA_pos.le _)
          have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg (vfFun_pos y).le (le_max_right _ _)) (Real.rpow_nonneg hB_pos.le _)
          have hy := young_3_1 ha_nn hb_nn
          have ha3 : a ^ 3 = |u y| ^ (3 / 2 : ℝ) / A ^ (3 / 4 : ℝ) := by
            dsimp only [a]; rw [div_pow]
            have h1 : (|u y| ^ (1 / 2 : ℝ)) ^ 3 = |u y| ^ (3 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (abs_nonneg _)]; norm_num
            have h2 : (A ^ (1 / 4 : ℝ)) ^ 3 = A ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hA_pos.le]; norm_num
            rw [h1, h2]
          have ha4 : a ^ 4 = (u y) ^ 2 / A := by
            dsimp only [a]; rw [div_pow]
            have h1 : (|u y| ^ (1 / 2 : ℝ)) ^ 4 = (u y) ^ 2 := by
              rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _)]
              norm_num
            have h2 : (A ^ (1 / 4 : ℝ)) ^ 4 = A := by
              rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hA_pos.le]; norm_num
            rw [h1, h2]
          have hb4 : b ^ 4 = (vfFun y) ^ 4 * (max (P (tpFun y)) 0) ^ 4 / B := by
            dsimp only [b]; rw [div_pow, mul_pow]
            have h2 : (B ^ (1 / 4 : ℝ)) ^ 4 = B := by
              rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hB_pos.le]; norm_num
            rw [h2]
          rw [ha3, ha4, hb4] at hy
          dsimp only [b] at hy
          have hL : (vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ)) / (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) =
              |u y| ^ (3 / 2 : ℝ) / A ^ (3 / 4 : ℝ) * (vfFun y * max (P (tpFun y)) 0 / B ^ (1 / 4 : ℝ)) := by ring
          linarith
        have hdom_int := ((hA_int.div_const A).const_mul (3 / 4 : ℝ)).add ((hB_int.div_const B).const_mul (1 / 4 : ℝ))
        have hint_div := integral_mono (hint_Ppos.div_const _) hdom_int hpt
        simp only [Pi.add_apply] at hint_div
        rw [integral_div, integral_add ((hA_int.div_const A).const_mul _) ((hB_int.div_const B).const_mul _),
          integral_const_mul, integral_const_mul, integral_div, integral_div,
          div_self hA_pos.ne', div_self hB_pos.ne'] at hint_div
        have h1 : (3 / 4 : ℝ) * 1 + (1 / 4 : ℝ) * 1 = 1 := by norm_num
        rw [h1] at hint_div
        have hden_pos : 0 < A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ) := by positivity
        exact (div_le_one hden_pos).mp hint_div
  -- Simplify (5 / (250 π^2)) * A^(3/4) * (250 π^2 * Q)^(1/4) = 5 * (A / (250 π^2))^(3/4) * Q^(1/4)
  have hpi_pos : 0 < 250 * Real.pi ^ 2 := by positivity
  have halg : (5 / (250 * Real.pi ^ 2)) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) =
      5 * (A / (250 * Real.pi ^ 2)) ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by
    rw [hB_val, Real.mul_rpow hpi_pos.le hQ_nn, Real.div_rpow hA_nn hpi_pos.le]
    have hpow : (250 * Real.pi ^ 2) ^ (3 / 4 : ℝ) * (250 * Real.pi ^ 2) ^ (1 / 4 : ℝ) = 250 * Real.pi ^ 2 := by
      rw [← Real.rpow_add hpi_pos]; norm_num
    field_simp [hpi_pos.ne', (Real.rpow_pos_of_pos hpi_pos _).ne']
    calc A ^ (3 / 4 : ℝ) * (250 * Real.pi ^ 2) ^ (1 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) * (250 * Real.pi ^ 2) ^ (3 / 4 : ℝ)
        = ((250 * Real.pi ^ 2) ^ (3 / 4 : ℝ) * (250 * Real.pi ^ 2) ^ (1 / 4 : ℝ)) * A ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by ring
      _ = 250 * Real.pi ^ 2 * A ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := by rw [hpow]
  calc
    5 / (250 * Real.pi ^ 2) * ∫ y : X3, vfFun y * P (tpFun y) * |u y| ^ (3 / 2 : ℝ)
      ≤ 5 / (250 * Real.pi ^ 2) * ∫ y : X3, vfFun y * max (P (tpFun y)) 0 * |u y| ^ (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hle_pos (by positivity)
    _ ≤ 5 / (250 * Real.pi ^ 2) * (A ^ (3 / 4 : ℝ) * B ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hholder (by positivity)
    _ = 5 * (A / (250 * Real.pi ^ 2)) ^ (3 / 4 : ℝ) * Q ^ (1 / 4 : ℝ) := halg

/-! ### Section 3: Explicit Trial Function w(x) = (vfFun (lam⁻¹ • x))^4 and Upper Bound on E u -/

lemma UFun_two (t : ISet) : UFun 2 t = 4 * t.val ^ 2 - 1 := by
  dsimp only [UFun]
  have h := Polynomial.Chebyshev.U_add_two ℝ (0 : ℤ)
  have h0 : (0 : ℤ) + 2 = (2 : ℕ) := rfl
  have h1 : (0 : ℤ) + 1 = (1 : ℕ) := rfl
  rw [← h0, h, h1]
  simp [Polynomial.Chebyshev.U_zero, Polynomial.Chebyshev.U_one]
  ring

lemma UFun_succ_succ (n : ℕ) (t : ISet) :
    UFun (n + 2) t = 2 * t.val * UFun (n + 1) t - UFun n t := by
  dsimp only [UFun]
  have h := Polynomial.Chebyshev.U_add_two ℝ (n : ℤ)
  have h2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have h1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  rw [h2, h1, h]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]

lemma UFun_three (t : ISet) : UFun 3 t = 8 * t.val ^ 3 - 4 * t.val := by
  rw [UFun_succ_succ 1, UFun_two, UFun_one]; ring

lemma UFun_four (t : ISet) : UFun 4 t = 16 * t.val ^ 4 - 12 * t.val ^ 2 + 1 := by
  rw [UFun_succ_succ 2, UFun_three, UFun_two]; ring

lemma UFun_five (t : ISet) : UFun 5 t = 32 * t.val ^ 5 - 32 * t.val ^ 3 + 6 * t.val := by
  rw [UFun_succ_succ 3, UFun_four, UFun_three]; ring

lemma UFun_six (t : ISet) : UFun 6 t = 64 * t.val ^ 6 - 80 * t.val ^ 4 + 24 * t.val ^ 2 - 1 := by
  rw [UFun_succ_succ 4, UFun_five, UFun_four]; ring

lemma UFun_seven (t : ISet) : UFun 7 t = 128 * t.val ^ 7 - 192 * t.val ^ 5 + 80 * t.val ^ 3 - 8 * t.val := by
  rw [UFun_succ_succ 5, UFun_six, UFun_five]; ring

lemma vFun_pow4_cheb (t : ISet) :
    (vFun t) ^ 4 =
      (21 / 128 : ℝ) * UFun 0 t + (3 / 16 : ℝ) * UFun 1 t + (27 / 256 : ℝ) * UFun 2 t +
      (1 / 32 : ℝ) * UFun 3 t + (1 / 256 : ℝ) * UFun 4 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four]
  dsimp only [vFun]; ring

lemma vFun_pow6_cheb (t : ISet) :
    (vFun t) ^ 6 =
      (429 / 4096 : ℝ) * UFun 0 t + (143 / 1024 : ℝ) * UFun 1 t + (429 / 4096 : ℝ) * UFun 2 t +
      (13 / 256 : ℝ) * UFun 3 t + (65 / 4096 : ℝ) * UFun 4 t + (3 / 1024 : ℝ) * UFun 5 t +
      (1 / 4096 : ℝ) * UFun 6 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four, UFun_five, UFun_six]
  dsimp only [vFun]; ring

lemma vFun_pow7_cheb (t : ISet) :
    (vFun t) ^ 7 =
      (715 / 8192 : ℝ) * UFun 0 t + (1001 / 8192 : ℝ) * UFun 1 t + (819 / 8192 : ℝ) * UFun 2 t +
      (455 / 8192 : ℝ) * UFun 3 t + (175 / 8192 : ℝ) * UFun 4 t + (45 / 8192 : ℝ) * UFun 5 t +
      (7 / 8192 : ℝ) * UFun 6 t + (1 / 16384 : ℝ) * UFun 7 t := by
  rw [UFun_zero, UFun_one, UFun_two, UFun_three, UFun_four, UFun_five, UFun_six, UFun_seven]
  dsimp only [vFun]; ring

lemma inner_cheb_poly {N : ℕ} (a b : Fin N → ℝ) :
    ∫ t, (∑ i : Fin N, a i * UFun i t) * (∑ j : Fin N, b j * UFun j t) ∂mu =
      ∑ i : Fin N, a i * b i := by
  have hrew : (fun t => (∑ i : Fin N, a i * UFun i t) * (∑ j : Fin N, b j * UFun j t)) =
      fun t => ∑ i : Fin N, ∑ j : Fin N, (a i * b j) * (UFun i t * UFun j t) := by
    ext t; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
  have hcont_ij : ∀ i j : Fin N, Continuous (fun t : ISet => (a i * b j) * (UFun i t * UFun j t)) :=
    fun i j => continuous_const.mul ((continuous_U i.val).mul (continuous_U j.val))
  rw [hrew, integral_finsetSum _ (fun i _ => integrable_mu_of_continuous (continuous_finsetSum _ (fun j _ => hcont_ij i j)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => integrable_mu_of_continuous (hcont_ij i j))]
  have hterm : ∀ j : Fin N, ∫ t, (a i * b j) * (UFun i t * UFun j t) ∂mu =
      if j = i then a i * b i else 0 := by
    intro j
    rw [integral_const_mul]
    change (a i * b j) * cfFun (UFun i.val) j.val = _
    rw [cf_U i.val j.val]
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp [hji, hne]
  simp_rw [hterm]
  simp

lemma integral_vFun_pow5 : ∫ t, (vFun t) ^ 5 ∂mu = 33 / 256 := by
  let a : Fin 5 → ℝ := ![1 / 2, 1 / 4, 0, 0, 0]
  let b : Fin 5 → ℝ := ![21 / 128, 3 / 16, 27 / 256, 1 / 32, 1 / 256]
  have hfn : (fun t => (vFun t) ^ 5) =
      fun t => (∑ i : Fin 5, a i * UFun i t) * (∑ j : Fin 5, b j * UFun j t) := by
    ext t
    have hv1 : ∑ i : Fin 5, a i * UFun i t = vFun t := by
      rw [Fin.sum_univ_five]; dsimp only [a]; simp [vFun_eq_cheb]
    have hv4 : ∑ j : Fin 5, b j * UFun j t = (vFun t) ^ 4 := by
      rw [Fin.sum_univ_five]; dsimp only [b]; simp [vFun_pow4_cheb]
    rw [hv1, hv4]; ring
  rw [hfn, inner_cheb_poly, Fin.sum_univ_five]
  dsimp only [a, b]; norm_num

lemma integral_vFun_pow13 : ∫ t, (vFun t) ^ 13 ∂mu = 334305 / 8388608 := by
  let a : Fin 8 → ℝ := ![429 / 4096, 143 / 1024, 429 / 4096, 13 / 256, 65 / 4096, 3 / 1024, 1 / 4096, 0]
  let b : Fin 8 → ℝ := ![715 / 8192, 1001 / 8192, 819 / 8192, 455 / 8192, 175 / 8192, 45 / 8192, 7 / 8192, 1 / 16384]
  have hfn : (fun t => (vFun t) ^ 13) =
      fun t => (∑ i : Fin 8, a i * UFun i t) * (∑ j : Fin 8, b j * UFun j t) := by
    ext t
    have hv6 : ∑ i : Fin 8, a i * UFun i t = (vFun t) ^ 6 := by
      rw [Fin.sum_univ_eight]; dsimp only [a]; simp [vFun_pow6_cheb]
    have hv7 : ∑ j : Fin 8, b j * UFun j t = (vFun t) ^ 7 := by
      rw [Fin.sum_univ_eight]; dsimp only [b]; simp [vFun_pow7_cheb]
    rw [hv6, hv7]; ring
  rw [hfn, inner_cheb_poly, Fin.sum_univ_eight]
  dsimp only [a, b]; norm_num

/-- Explicit admissible trial function w(x) = (vfFun (lam⁻¹ • x))^4 with P w = 0 and
    7 * E w / (250 π^2) < 431 / 10000 < capVal. -/
theorem exists_admissible_trial_le :
    ∃ w : X3 → ℝ,
      MemLp w 2 volume ∧ MemLp w (ENNReal.ofReal 4) volume ∧
      ¬ (w =ᵐ[volume] (fun _ => 0)) ∧
      ((3 : ℝ) * ((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        ((3 : ℝ) + 1) * (∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ)) / (2 * (3 / 2 : ℝ)) = 0) ∧
      (7 : ℝ) * (((∫ x : X3, |w x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |w x| ^ (4 : ℝ)) / 4) -
        (∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ)) / (2 * (3 / 2 : ℝ))) / (250 * Real.pi ^ 2) <
        431 / 10000 := by
  let w0 : X3 → ℝ := fun x => (vfFun x) ^ 4
  -- Step 1: Compute A(w0), B(w0), potentialFun w0, D(w0)
  have hw0_A : Integrable (fun x : X3 => |w0 x| ^ (2 : ℕ)) ∧
      ∫ x : X3, |w0 x| ^ (2 : ℕ) = 250 * Real.pi ^ 2 * (33 / 256 : ℝ) := by
    have hpull := integral_vf3_comp_tp (F := fun t : ISet => (vFun t) ^ 5) (continuous_vFun.pow 5)
    have hrew : (fun x : X3 => |w0 x| ^ (2 : ℕ)) = fun x => (vfFun x) ^ 3 * (vFun (tpFun x)) ^ 5 := by
      ext x; dsimp only [w0]
      rw [abs_of_pos (pow_pos (vfFun_pos x) 4), vFun_tpFun x]; ring
    rw [hrew, hpull.2, integral_vFun_pow5]
    exact ⟨hpull.1, rfl⟩
  have hw0_B : Integrable (fun x : X3 => |w0 x| ^ (4 : ℝ)) ∧
      ∫ x : X3, |w0 x| ^ (4 : ℝ) = 250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ) := by
    have hpull := integral_vf3_comp_tp (F := fun t : ISet => (vFun t) ^ 13) (continuous_vFun.pow 13)
    have hrew : (fun x : X3 => |w0 x| ^ (4 : ℝ)) = fun x => (vfFun x) ^ 3 * (vFun (tpFun x)) ^ 13 := by
      ext x; dsimp only [w0]
      rw [abs_of_pos (pow_pos (vfFun_pos x) 4), vFun_tpFun x,
        show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    rw [hrew, hpull.2, integral_vFun_pow13]
    exact ⟨hpull.1, rfl⟩
  let c4 : Fin 5 → ℝ := ![21 / 128, 3 / 16, 27 / 256, 1 / 32, 1 / 256]
  have hw0_pot : ∀ x : X3, x ≠ 0 →
      potentialFun w0 x = vfFun x * ∑ i : Fin 5, (5 / ((i.val : ℝ) + 1) * c4 i) * UFun i (tpFun x) := by
    intro x hx
    dsimp only [potentialFun]
    have hrew : (fun y : X3 => KFun (x - y) * |w0 y| ^ (3 / 2 : ℝ)) =
        fun y => ∑ i : Fin 5, c4 i * (KFun (x - y) * (vfFun y) ^ 2 * UFun i (tpFun y)) := by
      ext y; dsimp only [w0]
      have h32 : |(vfFun y) ^ 4| ^ (3 / 2 : ℝ) = (vfFun y) ^ 6 := by
        rw [abs_of_pos (pow_pos (vfFun_pos y) 4), ← Real.rpow_natCast (vfFun y) 4,
          ← Real.rpow_mul (vfFun_pos y).le]
        norm_num
      rw [h32]
      have hv4 : (vfFun y) ^ 4 = ∑ i : Fin 5, c4 i * UFun i (tpFun y) := by
        rw [Fin.sum_univ_five, ← vFun_tpFun y]; dsimp only [c4]; simp [vFun_pow4_cheb]
      calc KFun (x - y) * (vfFun y) ^ 6
          = KFun (x - y) * (vfFun y) ^ 2 * (vfFun y) ^ 4 := by ring
        _ = KFun (x - y) * (vfFun y) ^ 2 * ∑ i : Fin 5, c4 i * UFun i (tpFun y) := by rw [hv4]
        _ = ∑ i : Fin 5, c4 i * (KFun (x - y) * (vfFun y) ^ 2 * UFun i (tpFun y)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [hrew, integral_finsetSum _ (fun i _ => (integral_K_vf2_U i.val hx).1.const_mul _)]
    simp_rw [integral_const_mul, (integral_K_vf2_U _ hx).2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hw0_D : ∫ x : X3, potentialFun w0 x * |w0 x| ^ (3 / 2 : ℝ) = 250 * Real.pi ^ 2 * (3969 / 16384 : ℝ) := by
    let G : ISet → ℝ := fun t => (∑ i : Fin 5, (5 / ((i.val : ℝ) + 1) * c4 i) * UFun i t) * (∑ j : Fin 5, c4 j * UFun j t)
    have hG_cont : Continuous G :=
      (continuous_finsetSum _ (fun (i : Fin 5) _ => continuous_const.mul (continuous_U i.val))).mul
        (continuous_finsetSum _ (fun (j : Fin 5) _ => continuous_const.mul (continuous_U j.val)))
    have hpull := (integral_vf3_comp_tp hG_cont).2
    have hae : ∀ᵐ x : X3 ∂volume,
        potentialFun w0 x * |w0 x| ^ (3 / 2 : ℝ) = (vfFun x) ^ 3 * G (tpFun x) := by
      have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      rw [hw0_pot x hx]
      have h32 : |w0 x| ^ (3 / 2 : ℝ) = (vfFun x) ^ 6 := by
        dsimp only [w0]
        rw [abs_of_pos (pow_pos (vfFun_pos x) 4), ← Real.rpow_natCast (vfFun x) 4,
          ← Real.rpow_mul (vfFun_pos x).le]
        norm_num
      have hv4 : (vfFun x) ^ 4 = ∑ j : Fin 5, c4 j * UFun j (tpFun x) := by
        rw [Fin.sum_univ_five, ← vFun_tpFun x]; dsimp only [c4]; simp [vFun_pow4_cheb]
      rw [h32]
      dsimp only [G]
      calc vfFun x * (∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) * (vfFun x) ^ 6
          = (vfFun x) ^ 3 * ((∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) * (vfFun x) ^ 4) := by ring
        _ = (vfFun x) ^ 3 * ((∑ i : Fin 5, 5 / ((i.val : ℝ) + 1) * c4 i * UFun i (tpFun x)) *
            ∑ j : Fin 5, c4 j * UFun j (tpFun x)) := by rw [hv4]
    rw [integral_congr_ae hae, hpull]
    have hG_int : ∫ t, G t ∂mu = 3969 / 16384 := by
      dsimp only [G]
      rw [inner_cheb_poly, Fin.sum_univ_five]
      dsimp only [c4]; norm_num
    rw [hG_int]
  -- Step 2: Scale w(x) = w0 (lam⁻¹ • x) with lam = 832331 / 1204224
  set lam : ℝ := 832331 / 1204224
  have hlam_pos : 0 < lam := by dsimp only [lam]; norm_num
  let w : X3 → ℝ := fun x => w0 (lam⁻¹ • x)
  have hfinrank : Module.finrank ℝ X3 = 3 := by
    simp [X3]
  have hw_A : ∫ x : X3, |w x| ^ (2 : ℕ) = lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) := by
    change ∫ x : X3, (fun z => |w0 z| ^ (2 : ℕ)) (lam⁻¹ • x) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => |w0 z| ^ (2 : ℕ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_A.2]
  have hw_B : ∫ x : X3, |w x| ^ (4 : ℝ) = lam ^ 3 * (250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ)) := by
    change ∫ x : X3, (fun z => |w0 z| ^ (4 : ℝ)) (lam⁻¹ • x) = _
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun z => |w0 z| ^ (4 : ℝ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_B.2]
  have hw_pot : ∀ x : X3, potentialFun w x = lam * potentialFun w0 (lam⁻¹ • x) := by
    intro x
    dsimp only [potentialFun, w]
    have hrew : (fun y : X3 => KFun (x - y) * |w0 (lam⁻¹ • y)| ^ (3 / 2 : ℝ)) =
        fun y => (fun z : X3 => lam ^ (-2 : ℝ) * (KFun (lam⁻¹ • x - z) * |w0 z| ^ (3 / 2 : ℝ))) (lam⁻¹ • y) := by
      ext y
      have hK_sc : KFun (x - y) = lam ^ (-2 : ℝ) * KFun (lam⁻¹ • x - lam⁻¹ • y) := by
        have hsub : lam⁻¹ • x - lam⁻¹ • y = lam⁻¹ • (x - y) := (smul_sub _ _ _).symm
        rw [hsub]
        by_cases hxy : x - y = 0
        · simp [hxy, KFun]
        · have hne : lam⁻¹ • (x - y) ≠ 0 := smul_ne_zero (inv_ne_zero hlam_pos.ne') hxy
          rw [KFun_eq hxy, KFun_eq hne, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos),
            Real.rpow_neg hlam_pos.le]
          norm_cast
          field_simp [hlam_pos.ne', Real.pi_pos.ne', (norm_pos_iff.mpr hxy).ne']
      rw [hK_sc]; ring
    rw [hrew, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun z : X3 => lam ^ (-2 : ℝ) * (KFun (lam⁻¹ • x - z) * |w0 z| ^ (3 / 2 : ℝ))) hlam_pos.le,
      hfinrank, smul_eq_mul, integral_const_mul, ← mul_assoc]
    congr 1
    rw [Real.rpow_neg hlam_pos.le]
    norm_cast; field_simp [hlam_pos.ne']
  have hw_D : ∫ x : X3, potentialFun w x * |w x| ^ (3 / 2 : ℝ) = lam ^ 4 * (250 * Real.pi ^ 2 * (3969 / 16384 : ℝ)) := by
    have hrew : (fun x : X3 => potentialFun w x * |w x| ^ (3 / 2 : ℝ)) =
        fun x => lam * (fun z : X3 => potentialFun w0 z * |w0 z| ^ (3 / 2 : ℝ)) (lam⁻¹ • x) := by
      ext x; rw [hw_pot x]; dsimp only [w]; ring
    rw [hrew, integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume
        (fun z : X3 => potentialFun w0 z * |w0 z| ^ (3 / 2 : ℝ)) hlam_pos.le,
      hfinrank, smul_eq_mul, hw0_D]
    ring
  -- Check MemLp w 2, MemLp w 4, w ≠ 0 a.e., P w = 0, and 7 * E w / (250 π^2) < 431 / 10000
  have hw_cont : Continuous w := (continuous_vfFun.pow 4).comp (continuous_const_smul lam⁻¹)
  have hw_mem2 : MemLp w 2 volume := by
    have hcomp : Integrable (fun x : X3 => (fun z => |w0 z| ^ (2 : ℕ)) (lam⁻¹ • x)) :=
      hw0_A.1.comp_smul (inv_ne_zero hlam_pos.ne')
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hw_cont.aestronglyMeasurable,
      ENNReal.toReal_ofNat]
    have hlt : ∫⁻ x : X3, ‖w x‖ₑ ^ (2 : ℝ) < ∞ := by
      have heq : ∫⁻ x : X3, ‖w x‖ₑ ^ (2 : ℝ) = ∫⁻ x : X3, ‖|w x| ^ (2 : ℕ)‖ₑ := by
        refine lintegral_congr (fun x => ?_)
        have hwx_nn : 0 ≤ w x := pow_nonneg (vfFun_pos _).le 4
        rw [Real.eNorm_eq_ofReal hwx_nn, ENNReal.ofReal_rpow_of_nonneg hwx_nn (by norm_num),
          Real.rpow_two, abs_of_nonneg hwx_nn, Real.eNorm_eq_ofReal (sq_nonneg _)]
      rw [heq]; exact hcomp.2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hw_mem4 : MemLp w (ENNReal.ofReal 4) volume := by
    have hcomp : Integrable (fun x : X3 => (fun z => |w0 z| ^ (4 : ℝ)) (lam⁻¹ • x)) :=
      hw0_B.1.comp_smul (inv_ne_zero hlam_pos.ne')
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top hw_cont.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)]
    have hlt : ∫⁻ x : X3, ‖w x‖ₑ ^ (4 : ℝ) < ∞ := by
      have heq : ∫⁻ x : X3, ‖w x‖ₑ ^ (4 : ℝ) = ∫⁻ x : X3, ‖|w x| ^ (4 : ℝ)‖ₑ := by
        refine lintegral_congr (fun x => ?_)
        have hwx_nn : 0 ≤ w x := pow_nonneg (vfFun_pos _).le 4
        rw [Real.eNorm_eq_ofReal hwx_nn, ENNReal.ofReal_rpow_of_nonneg hwx_nn (by norm_num),
          abs_of_nonneg hwx_nn, Real.eNorm_eq_ofReal (Real.rpow_nonneg hwx_nn _)]
      rw [heq]; exact hcomp.2
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt.ne
  have hw_nz : ¬ (w =ᵐ[volume] (fun _ => 0)) := by
    intro h0
    have hA0 : ∫ x : X3, |w x| ^ (2 : ℕ) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [h0] with x hx; simp [hx]
    rw [hw_A] at hA0
    have hpos : 0 < lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) := by positivity
    linarith
  refine ⟨w, hw_mem2, hw_mem4, hw_nz, ?_, ?_⟩
  · rw [hw_A, hw_B, hw_D]
    dsimp only [lam]
    ring
  · rw [hw_A, hw_B, hw_D]
    have hpi_ne : 250 * Real.pi ^ 2 ≠ 0 := by positivity
    have hsimp : (7 : ℝ) * ((lam ^ 3 * (250 * Real.pi ^ 2 * (33 / 256 : ℝ)) / 2 +
        lam ^ 3 * (250 * Real.pi ^ 2 * (334305 / 8388608 : ℝ)) / 4) -
        lam ^ 4 * (250 * Real.pi ^ 2 * (3969 / 16384 : ℝ)) / (2 * (3 / 2 : ℝ))) / (250 * Real.pi ^ 2) =
        7 * ((lam ^ 3 * (33 / 256 : ℝ) / 2 + lam ^ 3 * (334305 / 8388608 : ℝ) / 4) -
          lam ^ 4 * (3969 / 16384 : ℝ) / (2 * (3 / 2 : ℝ))) := by
      field_simp [hpi_ne]
    rw [hsimp]
    dsimp only [lam]
    norm_num

/-! ### Section 4: Complete Conjunct 1 of Route 254 -/

theorem route254_conjunct1 :
    let D := fun u : X3 → ℝ => ∫ x : X3, potentialFun u x * |u x| ^ (3 / 2 : ℝ)
    let C := fun u : X3 → ℝ => (∫ x : X3, |u x| ^ (2 : ℕ)) / 2 + (∫ x : X3, |u x| ^ (4 : ℝ)) / 4
    let E := fun u : X3 → ℝ => C u - D u / (2 * (3 / 2 : ℝ))
    let P := fun u : X3 → ℝ => (3 : ℝ) * C u - ((3 : ℝ) + 1) * D u / (2 * (3 / 2 : ℝ))
    let admissible := fun u : X3 → ℝ =>
      MemLp u 2 volume ∧ MemLp u (ENNReal.ofReal 4) volume ∧ ¬ (u =ᵐ[volume] (fun _ => 0)) ∧ P u = 0
    let ground := fun u : X3 → ℝ =>
      admissible u ∧ (∀ᵐ x ∂volume, 0 ≤ u x) ∧
      (∀ᵐ x ∂volume, u x + (u x) ^ ((4 : ℝ) - 1) = potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1)) ∧
      (∀ w, admissible w → E u ≤ E w)
    let dec := fun (a : X3) (f : X3 → ℝ) =>
      ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, f x = g ‖x - a‖
    ∀ u : X3 → ℝ, ground u → dec 0 u →
      ∃ W : FieldT, (∀ᵐ x ∂volume, potentialFun u x = vfFun x * W (tpFun x)) ∧
        0 < cfFun W 0 ∧ cfFun W 0 < 41 / 100 ∧
        ∀ (m : ℕ) (p : Fin m → ℝ), let Q := fun t : ISet => ∑ i : Fin m, p i * UFun i t
          (∑ i : Fin m, p i * ((i : ℝ) + 1) * cfFun W i) ≤
            5 * ((∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2)) ^ (3 / 4 : ℝ) *
              (∫ t, vFun t * (max (Q t) 0) ^ 4 ∂mu) ^ (1 / 4 : ℝ) := by
  intro D C E P admissible ground dec u hgr hdec
  rcases hgr with ⟨⟨hu2, hu4, hunz, hPu⟩, hunn, huel, hmin⟩
  have hdec0 : ∃ g : ℝ → ℝ, AntitoneOn g (Set.Ici 0) ∧ ∀ᵐ x ∂volume, u x = g ‖x‖ := by
    obtain ⟨g, hg, hgx⟩ := hdec
    exact ⟨g, hg, by simpa only [sub_zero] using hgx⟩
  obtain ⟨hu32, W, hembed⟩ := ground_regularity_and_embed u hu2 hu4 hunn huel hdec0
  refine ⟨W, Filter.Eventually.of_forall hembed, ?_, ?_, fun m p => conjunct1_holder hu2 hu32 hembed m p⟩
  · -- 0 < cfFun W 0
    have hcf0 := cf_W_eq_integral_u32 hu32 hembed 0
    simp only [Nat.cast_zero, zero_add, one_mul, UFun_zero, mul_one] at hcf0
    rw [hcf0]
    refine mul_pos (by positivity) ?_
    have hint_vf : Integrable (fun y : X3 => vfFun y * |u y| ^ (3 / 2 : ℝ)) := by
      refine hu32.mono' (continuous_vfFun.aestronglyMeasurable.mul hu32.aestronglyMeasurable) ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (vfFun_pos y).le (Real.rpow_nonneg (abs_nonneg _) _))]
      have := mul_le_mul_of_nonneg_right (vfFun_le_one y) (Real.rpow_nonneg (abs_nonneg (u y)) (3 / 2 : ℝ))
      linarith
    have hnn : 0 ≤ ∫ y : X3, vfFun y * |u y| ^ (3 / 2 : ℝ) :=
      integral_nonneg (fun y => mul_nonneg (vfFun_pos y).le (Real.rpow_nonneg (abs_nonneg _) _))
    refine lt_of_le_of_ne hnn (Ne.symm ?_)
    intro h0
    have hae0 := (integral_eq_zero_iff_of_nonneg
      (fun y => mul_nonneg (vfFun_pos y).le (Real.rpow_nonneg (abs_nonneg _) _)) hint_vf).mp h0
    apply hunz
    filter_upwards [hae0] with y hy
    have hpow0 : |u y| ^ (3 / 2 : ℝ) = 0 := (mul_eq_zero.mp hy).resolve_left (vfFun_pos y).ne'
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (by norm_num)).mp hpow0)
  · -- cfFun W 0 < 41 / 100
    -- Step A: Prove ∫ (u x)^2 = 7 * E u from Euler-Lagrange + P u = 0
    have hu2_int : Integrable (fun x : X3 => |u x| ^ (2 : ℕ)) := by
      have h2 := hu2.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h2.congr (Filter.Eventually.of_forall (fun x => ?_))
      simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two]
    have hu4_int : Integrable (fun x : X3 => |u x| ^ (4 : ℝ)) := by
      have h4 := hu4.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4), Real.norm_eq_abs] using h4
    have hD_eq : D u = (∫ x : X3, |u x| ^ (2 : ℕ)) + (∫ x : X3, |u x| ^ (4 : ℝ)) := by
      dsimp only [D]
      have hae : ∀ᵐ x : X3 ∂volume,
          potentialFun u x * |u x| ^ (3 / 2 : ℝ) = |u x| ^ (2 : ℕ) + |u x| ^ (4 : ℝ) := by
        filter_upwards [hunn, huel] with x hxnn hxel
        rw [abs_of_nonneg hxnn]
        by_cases hx0 : u x = 0
        · simp [hx0]
        · have hxpos : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
          have hmul := congrArg (fun z => u x * z) hxel
          have hL : u x * (u x + (u x) ^ ((4 : ℝ) - 1)) = (u x) ^ (2 : ℕ) + (u x) ^ (4 : ℝ) := by
            rw [mul_add, ← sq]
            congr 1
            calc u x * (u x) ^ ((4 : ℝ) - 1) = (u x) ^ (1 : ℝ) * (u x) ^ ((4 : ℝ) - 1) := by rw [Real.rpow_one]
              _ = (u x) ^ (1 + ((4 : ℝ) - 1)) := by rw [← Real.rpow_add hxpos]
              _ = (u x) ^ (4 : ℝ) := by congr 1; ring
          have hR : u x * (potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1)) =
              potentialFun u x * (u x) ^ (3 / 2 : ℝ) := by
            calc u x * (potentialFun u x * (u x) ^ ((3 / 2 : ℝ) - 1))
                = potentialFun u x * ((u x) ^ (1 : ℝ) * (u x) ^ ((3 / 2 : ℝ) - 1)) := by rw [Real.rpow_one]; ring
              _ = potentialFun u x * (u x) ^ (1 + ((3 / 2 : ℝ) - 1)) := by rw [← Real.rpow_add hxpos]
              _ = potentialFun u x * (u x) ^ (3 / 2 : ℝ) := by congr 2; ring
          rw [hL, hR] at hmul
          exact hmul.symm
      rw [integral_congr_ae hae, integral_add hu2_int hu4_int]
    have hA_eq_7E : (∫ x : X3, (u x) ^ 2) = 7 * E u := by
      have hsq : (∫ x : X3, (u x) ^ 2) = ∫ x : X3, |u x| ^ (2 : ℕ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall (fun x => by dsimp only; rw [sq_abs]))
      rw [hsq]
      dsimp only [E, C, P] at hPu ⊢
      linarith [hD_eq, hPu]
    -- Step B: Bound (∫ u^2) / (250 π^2) < 431 / 10000 via trial function
    obtain ⟨w, hw2, hw4, hwnz, hwP, hwE⟩ := exists_admissible_trial_le
    have hEu_le : E u ≤ E w := hmin w ⟨hw2, hw4, hwnz, hwP⟩
    have hA_lt : (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) < 431 / 10000 := by
      rw [hA_eq_7E]
      have h1 : 7 * E u / (250 * Real.pi ^ 2) ≤ 7 * E w / (250 * Real.pi ^ 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEu_le (by norm_num)) (by positivity)
      exact lt_of_le_of_lt h1 hwE
    -- Step C: Apply conjunct1_holder with m = 1, p = ![1] (so Q ≡ 1, ∫ v Q^4 dmu = 1/2)
    have hh := conjunct1_holder hu2 hu32 hembed 1 ![1]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, zero_add, one_mul,
      Matrix.cons_val_zero, UFun_zero, mul_one, show max (1 : ℝ) 0 = 1 by norm_num,
      one_pow, integral_vFun_mu] at hh
    have hA_nn : 0 ≤ (∫ x : X3, (u x) ^ 2) / (250 * Real.pi ^ 2) :=
      div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)
    have hle : cfFun W 0 ≤ 5 * (431 / 10000 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) :=
      le_trans hh (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hA_nn hA_lt.le (by norm_num)) (by norm_num))
        (by positivity))
    have hnum_lt : 5 * (431 / 10000 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ) < 41 / 100 := by
      have h4_lt : (5 * (431 / 10000 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < (41 / 100 : ℝ) ^ 4 := by
        have h1 : ((431 / 10000 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (431 / 10000 : ℝ) ^ 3 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        have h2 : ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 1 / 2 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (5 * (431 / 10000 : ℝ) ^ (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4
            = 5 ^ 4 * ((431 / 10000 : ℝ) ^ (3 / 4 : ℝ)) ^ 4 * ((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by ring
          _ = 5 ^ 4 * (431 / 10000 : ℝ) ^ 3 * (1 / 2 : ℝ) := by rw [h1, h2]
          _ < (41 / 100 : ℝ) ^ 4 := by norm_num
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 41 / 100) hge 4
      linarith
    exact lt_of_le_of_lt hle hnum_lt

end Route254Helpers
