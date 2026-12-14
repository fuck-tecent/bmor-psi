import Mathlib

open MeasureTheory

private lemma integrable_pow_of_memLp_nat {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f (k : ENNReal) μ) :
    Integrable (fun x => f x ^ k) μ := by
  have hnorm : Integrable (fun x => ‖f x‖ ^ k) μ := hf.integrable_norm_pow hk
  refine hnorm.mono' (hf.aestronglyMeasurable.pow k) ?_
  filter_upwards with x
  rw [norm_pow]

private lemma integrable_rpow_of_memLp_nat {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} {k : ℕ} (hk : k ≠ 0) (hf : MemLp f (ENNReal.ofReal (k : ℝ)) μ) :
    Integrable (fun x => |f x| ^ (k : ℝ)) μ := by
  have hk_en : ENNReal.ofReal (k : ℝ) = (k : ENNReal) := by simp
  rw [hk_en] at hf
  have hnorm : Integrable (fun x => ‖f x‖ ^ k) μ := hf.integrable_norm_pow hk
  refine hnorm.congr ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.rpow_natCast]

private lemma sphere_volume_zero {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [Nontrivial X] [MeasurableSpace X] [BorelSpace X]
    (c : X) (r : ℝ) : (volume : Measure X) (Metric.sphere c r) = 0 :=
  Measure.addHaar_sphere volume c r

theorem Conjectures.Tfc.RadiusThreeSignRegions : (by
    classical
    exact
    let N : ℕ := 3;
    let α : ℝ := 1;
    let p : ℝ := 6;
    let q : ℝ := 10;
    let X := EuclideanSpace ℝ (Fin N);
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
    let occupies : (X → ℝ) → X → ℝ → Prop := fun u c R =>
      0 < R ∧ (∀ᵐ x ∂MeasureTheory.volume, (0 < u x) ↔ ‖x-c‖ < R);
    let centered : (X → ℝ) → Prop := fun u =>
      ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x = f ‖x‖)
    ∀ (u v : X → ℝ) (R S : ℝ), ground u → ground v →
      centered u → centered v → occupies u 0 R → occupies v 0 S → R < S →
      ∃ r : ℝ, 0 < r ∧ r < R ∧
        0 < MeasureTheory.volume {x : X | ‖x‖ < r ∧ (u x)^(2:ℕ) < (v x)^(2:ℕ)} ∧
        0 < MeasureTheory.volume {x : X | r < ‖x‖ ∧ ‖x‖ < R ∧ (v x)^(2:ℕ) < (u x)^(2:ℕ)} ∧
        0 < MeasureTheory.volume {x : X | R < ‖x‖ ∧ ‖x‖ < S ∧ (u x)^(2:ℕ) < (v x)^(2:ℕ)}) := by
  classical
  intro N α p q X K potential D C E P admissible ground occupies centered u v R S hgu hgv hcu hcv hou hov hRS
  have hground_moments : ∀ w : X → ℝ, ground w →
      Integrable (fun x => w x ^ (2 : ℕ)) volume ∧
      Integrable (fun x => w x ^ (10 : ℕ)) volume ∧
      (∫ x, w x ^ (10 : ℕ)) = 35 * (∫ x, w x ^ (2 : ℕ)) ∧
      E w = ∫ x, w x ^ (2 : ℕ) := by
    intro w hgw
    rcases hgw with ⟨⟨hw2, hw10, _, hPw⟩, hw_nonneg, hw_euler, _⟩
    have hi2_abs : Integrable (fun x => |w x| ^ (2 : ℕ)) volume := by
      have h := integrable_pow_of_memLp_nat (k := 2) (by norm_num) hw2
      refine h.congr ?_
      filter_upwards with x
      rw [sq_abs]
    have hi2 : Integrable (fun x => w x ^ (2 : ℕ)) volume :=
      integrable_pow_of_memLp_nat (k := 2) (by norm_num) hw2
    have hi10_rpow : Integrable (fun x => |w x| ^ (10 : ℝ)) volume := by
      have h := integrable_rpow_of_memLp_nat (k := 10) (by norm_num) (by simpa [q] using hw10)
      exact h
    have hi10 : Integrable (fun x => w x ^ (10 : ℕ)) volume := by
      refine hi10_rpow.congr ?_
      filter_upwards [hw_nonneg] with x hx
      rw [abs_of_nonneg hx]
      simp
    have hD_ae : (fun x => potential w x * |w x| ^ p) =ᵐ[volume]
        (fun x => w x ^ (2 : ℕ) + w x ^ (10 : ℕ)) := by
      filter_upwards [hw_nonneg, hw_euler] with x hx hxe
      have h1 : (w x) ^ (q - 1) * w x = w x ^ (10 : ℕ) := by
        have hq1 : q - 1 = ((9 : ℕ) : ℝ) := by norm_num [q]
        rw [hq1, Real.rpow_natCast (w x) 9]
        ring
      have hp1 : (w x) ^ (p - 1) * w x = |w x| ^ p := by
        have hp_sub : p - 1 = ((5 : ℕ) : ℝ) := by norm_num [p]
        have hp_val : p = ((6 : ℕ) : ℝ) := by norm_num [p]
        rw [hp_sub, hp_val, abs_of_nonneg hx, Real.rpow_natCast (w x) 5, Real.rpow_natCast (w x) 6]
        ring
      have hmul := congrArg (fun t => t * w x) hxe
      rw [add_mul, h1, mul_assoc, hp1] at hmul
      linarith [show w x * w x = w x ^ (2 : ℕ) by ring]
    have hD_eq : D w = (∫ x, w x ^ (2 : ℕ)) + (∫ x, w x ^ (10 : ℕ)) := by
      dsimp only [D]
      rw [integral_congr_ae hD_ae, integral_add hi2 hi10]
    have hC_eq : C w = (∫ x, w x ^ (2 : ℕ)) / 2 + (∫ x, w x ^ (10 : ℕ)) / 10 := by
      dsimp only [C]
      have h2_eq : (∫ x, |w x| ^ (2 : ℕ)) = ∫ x, w x ^ (2 : ℕ) := by
        refine integral_congr_ae ?_
        filter_upwards with x
        rw [sq_abs]
      have h10_eq : (∫ x, |w x| ^ q) = ∫ x, w x ^ (10 : ℕ) := by
        refine integral_congr_ae ?_
        filter_upwards [hw_nonneg] with x hx
        rw [abs_of_nonneg hx]
        have hq10 : q = ((10 : ℕ) : ℝ) := by norm_num [q]
        rw [hq10]
        exact Real.rpow_natCast (w x) 10
      rw [h2_eq, h10_eq]
    dsimp only [P, N, α, p] at hPw
    have hE_eq : E w = C w - D w / 12 := by
      dsimp only [E]
      norm_num [p]
    have hI10 : (∫ x, w x ^ (10 : ℕ)) = 35 * (∫ x, w x ^ (2 : ℕ)) := by linarith
    have hEw : E w = ∫ x, w x ^ (2 : ℕ) := by linarith
    exact ⟨hi2, hi10, hI10, hEw⟩
  rcases hground_moments u hgu with ⟨hu2_int, hu10_int, hu10_eq, hEu⟩
  rcases hground_moments v hgv with ⟨hv2_int, hv10_int, hv10_eq, hEv⟩
  have hE_eq : E u = E v := le_antisymm (hgu.2.2.2 v hgv.1) (hgv.2.2.2 u hgu.1)
  have hI2_eq : (∫ x, u x ^ (2 : ℕ)) = ∫ x, v x ^ (2 : ℕ) := by linarith
  have hI10_eq : (∫ x, u x ^ (10 : ℕ)) = ∫ x, v x ^ (10 : ℕ) := by linarith
  have h_int2 : (∫ x, (u x ^ (2 : ℕ) - v x ^ (2 : ℕ))) = 0 := by
    rw [integral_sub hu2_int hv2_int, hI2_eq, sub_self]
  have h_int10 : (∫ x, (u x ^ (10 : ℕ) - v x ^ (10 : ℕ))) = 0 := by
    rw [integral_sub hu10_int hv10_int, hI10_eq, sub_self]
  have hR_pos : 0 < R := hou.1
  have hS_pos : 0 < S := hov.1
  have hu_nonneg : ∀ᵐ x ∂volume, 0 ≤ u x := hgu.2.1
  have hv_nonneg : ∀ᵐ x ∂volume, 0 ≤ v x := hgv.2.1
  have hu_occ : ∀ᵐ x ∂volume, (0 < u x) ↔ ‖x‖ < R := by
    simpa [sub_zero] using hou.2
  have hv_occ : ∀ᵐ x ∂volume, (0 < v x) ↔ ‖x‖ < S := by
    simpa [sub_zero] using hov.2
  let U_out : Set X := {x : X | R < ‖x‖ ∧ ‖x‖ < S}
  have hU_open : IsOpen U_out :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_nonempty : U_out.Nonempty := by
    let e0 : X := WithLp.toLp 2 (Pi.single (0 : Fin N) (1 : ℝ))
    have he0_norm : ‖e0‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      simp [e0, Finset.sum_eq_single (0 : Fin N)]
    let y0 : X := ((R + S) / 2) • e0
    refine ⟨y0, ?_⟩
    have hy0_norm : ‖y0‖ = (R + S) / 2 := by
      rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by linarith)]
    change R < ‖y0‖ ∧ ‖y0‖ < S
    exact ⟨by linarith, by linarith⟩
  have hU_pos : 0 < volume U_out := hU_open.measure_pos volume hU_nonempty
  have h_outer_ae : ∀ᵐ x ∂volume, x ∈ U_out → (u x ^ (2 : ℕ) < v x ^ (2 : ℕ)) := by
    filter_upwards [hu_nonneg, hv_nonneg, hu_occ, hv_occ] with x hux hvx huo hvo hxU
    have hxR : ¬ (‖x‖ < R) := not_lt.mpr hxU.1.le
    have hux0 : u x = 0 := le_antisymm (not_lt.mp (fun h => hxR (huo.mp h))) hux
    have hvx_pos : 0 < v x := hvo.mpr hxU.2
    rw [hux0, zero_pow (by norm_num)]
    exact sq_pos_of_pos hvx_pos
  have h_outer_eq : volume {x : X | R < ‖x‖ ∧ ‖x‖ < S ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = volume U_out := by
    have h_eq : ({x : X | R < ‖x‖ ∧ ‖x‖ < S ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} : Set X) =ᵐ[volume] U_out := by
      filter_upwards [h_outer_ae] with x hx
      exact Iff.intro
        (fun (h : R < ‖x‖ ∧ ‖x‖ < S ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)) => ⟨h.1, h.2.1⟩)
        (fun (h : R < ‖x‖ ∧ ‖x‖ < S) => ⟨h.1, h.2, hx h⟩)
    exact measure_congr h_eq
  have h_outer_pos : 0 < volume {x : X | R < ‖x‖ ∧ ‖x‖ < S ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} := by
    rw [h_outer_eq]
    exact hU_pos
  by_contra h_neg
  push Not at h_neg
  have hno : ∀ r : ℝ, 0 < r → r < R →
      volume {x : X | ‖x‖ < r ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = 0 ∨
      volume {x : X | r < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} = 0 := by
    intro r hr0 hrR
    by_cases h1 : volume {x : X | ‖x‖ < r ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = 0
    · exact Or.inl h1
    · have h1_pos : 0 < volume {x : X | ‖x‖ < r ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} :=
        pos_iff_ne_zero.mpr h1
      refine Or.inr ?_
      by_contra h2_ne
      have h2_pos : 0 < volume {x : X | r < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} :=
        pos_iff_ne_zero.mpr h2_ne
      exact not_lt.mpr (h_neg r hr0 hrR h1_pos h2_pos) h_outer_pos
  let h : X → ℝ := fun x => u x ^ (2 : ℕ) - v x ^ (2 : ℕ)
  let S0 : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ R ∧ volume {x : X | ‖x‖ < t ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = 0}
  have h0_mem : (0 : ℝ) ∈ S0 := by
    refine ⟨le_refl 0, hR_pos.le, ?_⟩
    have hempty : {x : X | ‖x‖ < 0 ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = ∅ := by
      ext x; simp [not_lt.mpr (norm_nonneg x)]
    rw [hempty, measure_empty]
  have hS0_bdd : BddAbove S0 := ⟨R, fun t ht => ht.2.1⟩
  let rStar : ℝ := sSup S0
  have hrStar_nonneg : 0 ≤ rStar := le_csSup hS0_bdd h0_mem
  have hrStar_le_R : rStar ≤ R := csSup_le ⟨0, h0_mem⟩ (fun t ht => ht.2.1)
  have h_left_null : volume {x : X | ‖x‖ < rStar ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} = 0 := by
    have hcov : {x : X | ‖x‖ < rStar ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} ⊆
        ⋃ q : {q : ℚ // (q : ℝ) < rStar}, {x : X | ‖x‖ < (q.1 : ℝ) ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} := by
      intro x ⟨hxr, hxlt⟩
      obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn hxr
      exact Set.mem_iUnion.mpr ⟨⟨q, hqr⟩, ⟨hxq, hxlt⟩⟩
    refine measure_mono_null hcov (measure_iUnion_null fun q => ?_)
    obtain ⟨t, htS, hqt⟩ := exists_lt_of_lt_csSup ⟨0, h0_mem⟩ q.2
    have hsub : {x : X | ‖x‖ < (q.1 : ℝ) ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} ⊆
        {x : X | ‖x‖ < t ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} :=
      fun x ⟨hxq, hxlt⟩ => ⟨hxq.trans hqt, hxlt⟩
    exact measure_mono_null hsub htS.2.2
  have h_mid_null : volume {x : X | rStar < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} = 0 := by
    have hcov : {x : X | rStar < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} ⊆
        ⋃ q : {q : ℚ // rStar < (q : ℝ) ∧ (q : ℝ) < R},
          {x : X | (q.1 : ℝ) < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} := by
      intro x ⟨hrx, hxR, hxlt⟩
      obtain ⟨q, hrq, hqx⟩ := exists_rat_btwn hrx
      exact Set.mem_iUnion.mpr ⟨⟨q, hrq, hqx.trans hxR⟩, ⟨hqx, hxR, hxlt⟩⟩
    refine measure_mono_null hcov (measure_iUnion_null fun q => ?_)
    have hq_pos : 0 < (q.1 : ℝ) := lt_of_le_of_lt hrStar_nonneg q.2.1
    have hq_not_mem : (q.1 : ℝ) ∉ S0 := fun hmem =>
      not_lt.mpr (le_csSup hS0_bdd hmem) q.2.1
    have hq_ne0 : volume {x : X | ‖x‖ < (q.1 : ℝ) ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)} ≠ 0 := by
      intro hz
      exact hq_not_mem ⟨hq_pos.le, q.2.2.le, hz⟩
    exact (hno (q.1 : ℝ) hq_pos q.2.2).resolve_left hq_ne0
  have h_right_null : volume {x : X | rStar < ‖x‖ ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} = 0 := by
    have h_gt_R_ae : ∀ᵐ x ∂volume, R < ‖x‖ → ¬ (v x ^ (2 : ℕ) < u x ^ (2 : ℕ)) := by
      filter_upwards [hu_nonneg, hu_occ] with x hux huo hxR
      have hux0 : u x = 0 := le_antisymm (not_lt.mp (fun hlt => (not_lt.mpr hxR.le) (huo.mp hlt))) hux
      rw [hux0, zero_pow (by norm_num)]
      exact not_lt.mpr (sq_nonneg _)
    have h_gt_R_null : volume {x : X | R < ‖x‖ ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} = 0 := by
      refine measure_mono_null (fun x hx => ?_) h_gt_R_ae
      exact fun h_imp => h_imp hx.1 hx.2
    have h_eq_R_null : volume {x : X | ‖x‖ = R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} = 0 := by
      have hsub : {x : X | ‖x‖ = R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} ⊆ Metric.sphere (0 : X) R := by
        intro x hx; simpa [Metric.mem_sphere, dist_zero_right] using hx.1
      exact measure_mono_null hsub (sphere_volume_zero (0 : X) R)
    have hsub_all : {x : X | rStar < ‖x‖ ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} ⊆
        {x : X | rStar < ‖x‖ ∧ ‖x‖ < R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} ∪
        ({x : X | ‖x‖ = R ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)} ∪
         {x : X | R < ‖x‖ ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)}) := by
      intro x ⟨hrx, hxlt⟩
      rcases lt_trichotomy ‖x‖ R with hlt | heq | hgt
      · exact Or.inl ⟨hrx, hlt, hxlt⟩
      · exact Or.inr (Or.inl ⟨heq, hxlt⟩)
      · exact Or.inr (Or.inr ⟨hgt, hxlt⟩)
    refine measure_mono_null hsub_all ?_
    refine measure_union_null h_mid_null (measure_union_null h_eq_R_null h_gt_R_null)
  rcases hcu with ⟨f0, hf0_anti, huf0⟩
  rcases hcv with ⟨g0, hg0_anti, hvg0⟩
  let fP : ℝ → ℝ := fun t => max (f0 t) 0
  let gP : ℝ → ℝ := fun t => max (g0 t) 0
  have hfP_anti : AntitoneOn fP (Set.Ici 0) := by
    intro a ha b hb hab
    exact max_le_max (hf0_anti ha hb hab) (le_refl 0)
  have hgP_anti : AntitoneOn gP (Set.Ici 0) := by
    intro a ha b hb hab
    exact max_le_max (hg0_anti ha hb hab) (le_refl 0)
  have hfP_nonneg : ∀ t, 0 ≤ fP t := fun t => le_max_right _ _
  have hgP_nonneg : ∀ t, 0 ≤ gP t := fun t => le_max_right _ _
  have hufP : ∀ᵐ x ∂volume, u x = fP ‖x‖ := by
    filter_upwards [hu_nonneg, huf0] with x hux hfx
    dsimp only [fP]
    rw [← hfx, max_eq_left hux]
  have hvgP : ∀ᵐ x ∂volume, v x = gP ‖x‖ := by
    filter_upwards [hv_nonneg, hvg0] with x hvx hgx
    dsimp only [gP]
    rw [← hgx, max_eq_left hvx]
  let M : ℝ → ℝ := fun t =>
    fP t ^ 8 + fP t ^ 6 * gP t ^ 2 + fP t ^ 4 * gP t ^ 4 + fP t ^ 2 * gP t ^ 6 + gP t ^ 8
  have hM_nonneg : ∀ t, 0 ≤ M t := fun t => by
    dsimp only [M]
    have hf := hfP_nonneg t
    have hg := hgP_nonneg t
    positivity
  have hM_anti : AntitoneOn M (Set.Ici 0) := by
    intro a ha b hb hab
    have hfa : fP b ≤ fP a := hfP_anti ha hb hab
    have hga : gP b ≤ gP a := hgP_anti ha hb hab
    have hfb : 0 ≤ fP b := hfP_nonneg b
    have hgb : 0 ≤ gP b := hgP_nonneg b
    have hp : ∀ k : ℕ, fP b ^ k ≤ fP a ^ k := fun k => pow_le_pow_left₀ hfb hfa k
    have hq : ∀ k : ℕ, gP b ^ k ≤ gP a ^ k := fun k => pow_le_pow_left₀ hgb hga k
    have hm : ∀ k l : ℕ, fP b ^ k * gP b ^ l ≤ fP a ^ k * gP a ^ l := fun k l =>
      mul_le_mul (hp k) (hq l) (pow_nonneg hgb l) (pow_nonneg (hfP_nonneg a) k)
    dsimp only [M]
    exact add_le_add (add_le_add (add_le_add (add_le_add (hp 8) (hm 6 2)) (hm 4 4)) (hm 2 6)) (hq 8)
  have hM_bdd : BddAbove (M '' Set.Ioi rStar) := by
    refine ⟨M rStar, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hM_anti hrStar_nonneg (hrStar_nonneg.trans ht.le) ht.le
  have hM_ne : (M '' Set.Ioi rStar).Nonempty := ⟨M (rStar + 1), rStar + 1, lt_add_one rStar, rfl⟩
  let c : ℝ := sSup (M '' Set.Ioi rStar)
  have hc_le : ∀ t : ℝ, 0 ≤ t → t < rStar → c ≤ M t := by
    intro t ht0 htr
    refine csSup_le hM_ne ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hM_anti ht0 (ht0.trans (htr.trans hs).le) (htr.trans hs).le
  have hc_ge : ∀ t : ℝ, rStar < t → M t ≤ c := by
    intro t hrt
    exact le_csSup hM_bdd ⟨t, hrt, rfl⟩
  have h_sph_rStar : volume (Metric.sphere (0 : X) rStar) = 0 := sphere_volume_zero (0 : X) rStar
  have h_not_sph : ∀ᵐ (x : X) ∂(volume : Measure X), ‖x‖ ≠ rStar := by
    rw [ae_iff]
    have hsub : {x : X | ¬ ‖x‖ ≠ rStar} ⊆ Metric.sphere (0 : X) rStar := fun x hx => by
      rw [Metric.mem_sphere, dist_zero_right]
      exact not_not.mp hx
    exact measure_mono_null hsub h_sph_rStar
  have h_left_ae : ∀ᵐ (x : X) ∂(volume : Measure X), ¬ (‖x‖ < rStar ∧ u x ^ (2 : ℕ) < v x ^ (2 : ℕ)) :=
    ae_iff.mpr (by simpa only [not_not] using h_left_null)
  have h_right_ae : ∀ᵐ (x : X) ∂(volume : Measure X), ¬ (rStar < ‖x‖ ∧ v x ^ (2 : ℕ) < u x ^ (2 : ℕ)) :=
    ae_iff.mpr (by simpa only [not_not] using h_right_null)
  have h_prod_ae : ∀ᵐ x ∂volume, 0 ≤ (M ‖x‖ - c) * h x := by
    filter_upwards [h_not_sph, h_left_ae, h_right_ae] with x hne hln hrn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcM : 0 ≤ M ‖x‖ - c := sub_nonneg.mpr (hc_le ‖x‖ (norm_nonneg x) hlt)
      have hh0 : 0 ≤ h x := by
        dsimp only [h]
        by_contra hbad
        apply hln
        exact ⟨hlt, sub_lt_zero.mp (not_le.mp hbad)⟩
      exact mul_nonneg hcM hh0
    · have hMc : M ‖x‖ - c ≤ 0 := sub_nonpos.mpr (hc_ge ‖x‖ hgt)
      have hh0 : h x ≤ 0 := by
        dsimp only [h]
        by_contra hbad
        apply hrn
        exact ⟨hgt, sub_pos.mp (not_le.mp hbad)⟩
      exact mul_nonneg_of_nonpos_of_nonpos hMc hh0
  have h_prod_eq_ae : (fun x => (M ‖x‖ - c) * h x) =ᵐ[volume]
      (fun x => (u x ^ (10 : ℕ) - v x ^ (10 : ℕ)) - c * (u x ^ (2 : ℕ) - v x ^ (2 : ℕ))) := by
    filter_upwards [hufP, hvgP] with x hux hvx
    dsimp only [M, h]
    rw [← hux, ← hvx]
    ring
  have h_rhs_int : Integrable (fun x => (u x ^ (10 : ℕ) - v x ^ (10 : ℕ)) - c * (u x ^ (2 : ℕ) - v x ^ (2 : ℕ))) volume :=
    (hu10_int.sub hv10_int).sub ((hu2_int.sub hv2_int).const_mul c)
  have h_prod_int : Integrable (fun x => (M ‖x‖ - c) * h x) volume :=
    h_rhs_int.congr h_prod_eq_ae.symm
  have h_prod_integral_zero : (∫ x, (M ‖x‖ - c) * h x) = 0 := by
    rw [integral_congr_ae h_prod_eq_ae]
    have hsub_int : (∫ x, (u x ^ (10 : ℕ) - v x ^ (10 : ℕ)) - c * (u x ^ (2 : ℕ) - v x ^ (2 : ℕ))) =
        (∫ x, (u x ^ (10 : ℕ) - v x ^ (10 : ℕ))) - c * (∫ x, (u x ^ (2 : ℕ) - v x ^ (2 : ℕ))) := by
      rw [← integral_const_mul]
      exact integral_sub (hu10_int.sub hv10_int) ((hu2_int.sub hv2_int).const_mul c)
    rw [hsub_int, h_int10, h_int2]
    ring
  have h_prod_zero_ae : (fun x => (M ‖x‖ - c) * h x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae h_prod_ae h_prod_int).mp h_prod_integral_zero
  have hy_exists : ∃ y : X, R < ‖y‖ ∧ ‖y‖ < S ∧ u y = 0 ∧ 0 < v y ∧
      u y = fP ‖y‖ ∧ v y = gP ‖y‖ ∧ (M ‖y‖ - c) * h y = 0 := by
    have hae : ∀ᵐ x ∂volume, x ∈ U_out → (R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧
        u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0) := by
      filter_upwards [hu_nonneg, hv_nonneg, hu_occ, hv_occ, hufP, hvgP, h_prod_zero_ae] with
        x hux hvx huo hvo hfx hgx hpz hxU
      have hxR : ¬ (‖x‖ < R) := not_lt.mpr hxU.1.le
      have hux0 : u x = 0 := le_antisymm (not_lt.mp (fun hlt => hxR (huo.mp hlt))) hux
      have hvx_pos : 0 < v x := hvo.mpr hxU.2
      exact ⟨hxU.1, hxU.2, hux0, hvx_pos, hfx, hgx, hpz⟩
    have h_meas_ne : volume U_out ≠ 0 := hU_pos.ne'
    have h_good_pos : volume {x : X | x ∈ U_out ∧ R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧
        u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0} ≠ 0 := by
      intro hzero
      apply h_meas_ne
      have hsub : U_out ⊆ {x : X | ¬ (x ∈ U_out → R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧
          u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0)} ∪
          {x : X | x ∈ U_out ∧ R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧
          u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0} := by
        intro x hxU
        by_cases hg : R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧ u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0
        · exact Or.inr ⟨hxU, hg⟩
        · exact Or.inl (fun himp => hg (himp hxU))
      exact measure_mono_null hsub (measure_union_null hae hzero)
    have hne_set : ({x : X | x ∈ U_out ∧ R < ‖x‖ ∧ ‖x‖ < S ∧ u x = 0 ∧ 0 < v x ∧
        u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply h_good_pos
      rw [hempty, measure_empty]
    rcases hne_set with ⟨y, _, hy⟩
    exact ⟨y, hy⟩
  rcases hy_exists with ⟨y, hyR, _, hyu0, hyv_pos, hyf, hyg, hypz⟩
  have hy_h_neg : h y < 0 := by
    dsimp only [h]
    rw [hyu0, zero_pow (by norm_num)]
    linarith [sq_pos_of_pos hyv_pos]
  have hy_M_eq : M ‖y‖ = c := by
    have := mul_eq_zero.mp hypz
    exact sub_eq_zero.mp (this.resolve_right hy_h_neg.ne)
  have hc_val : c = gP ‖y‖ ^ 8 := by
    have hf0_y : fP ‖y‖ = 0 := by rw [← hyf, hyu0]
    rw [← hy_M_eq]
    dsimp only [M]
    rw [hf0_y]
    ring
  have h_left_pos_ne : volume {x : X | ‖x‖ < rStar ∧ 0 < h x} ≠ 0 := by
    intro h_zero
    have h_zero_ae : ∀ᵐ (x : X) ∂(volume : Measure X), ¬ (‖x‖ < rStar ∧ 0 < h x) :=
      ae_iff.mpr (by simpa only [not_not] using h_zero)
    have h_le_zero_ae : ∀ᵐ x ∂volume, h x ≤ 0 := by
      filter_upwards [h_not_sph, h_zero_ae, h_right_ae] with x hne hlz hrn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · by_contra hbad
        exact hlz ⟨hlt, not_le.mp hbad⟩
      · by_contra hbad
        exact hrn ⟨hgt, sub_pos.mp (not_le.mp hbad)⟩
    have h_neg_ae : ∀ᵐ x ∂volume, 0 ≤ -h x := by
      filter_upwards [h_le_zero_ae] with x hx
      linarith
    have h_neg_int : Integrable (fun x => -h x) volume := (hu2_int.sub hv2_int).neg
    have h_neg_integral : (∫ x, -h x) = 0 := by
      rw [integral_neg, h_int2, neg_zero]
    have h_zero_ae : (fun x => -h x) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_neg_ae h_neg_int).mp h_neg_integral
    have h_absurd : volume U_out = 0 := by
      have hsub : U_out ⊆ {x : X | ¬ (x ∈ U_out → u x ^ (2 : ℕ) < v x ^ (2 : ℕ))} ∪
          {x : X | -h x ≠ 0} := by
        intro x hxU
        by_cases h0 : -h x = 0
        · refine Or.inl (fun himp => ?_)
          have hlt := himp hxU
          dsimp only [h] at h0
          linarith
        · exact Or.inr h0
      exact measure_mono_null hsub (measure_union_null h_outer_ae h_zero_ae)
    exact hU_pos.ne' h_absurd
  have hx_exists : ∃ x : X, ‖x‖ < rStar ∧ 0 < h x ∧
      u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0 := by
    have h_good_pos : volume {x : X | ‖x‖ < rStar ∧ 0 < h x ∧
        u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0} ≠ 0 := by
      intro hzero
      apply h_left_pos_ne
      have hsub : {x : X | ‖x‖ < rStar ∧ 0 < h x} ⊆
          {x : X | ¬ (u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0)} ∪
          {x : X | ‖x‖ < rStar ∧ 0 < h x ∧ u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0} := by
        intro x hx
        by_cases hg : u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0
        · exact Or.inr ⟨hx.1, hx.2, hg⟩
        · exact Or.inl hg
      have hae_good : ∀ᵐ x ∂volume, u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0 := by
        filter_upwards [hufP, hvgP, h_prod_zero_ae] with x hfx hgx hpz
        exact ⟨hfx, hgx, hpz⟩
      exact measure_mono_null hsub (measure_union_null hae_good hzero)
    have hne_set : ({x : X | ‖x‖ < rStar ∧ 0 < h x ∧
        u x = fP ‖x‖ ∧ v x = gP ‖x‖ ∧ (M ‖x‖ - c) * h x = 0}).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply h_good_pos
      rw [hempty, measure_empty]
    exact hne_set
  rcases hx_exists with ⟨x, hxr, hx_h_pos, hxf, hxg, hxpz⟩
  have hx_M_eq : M ‖x‖ = c := sub_eq_zero.mp ((mul_eq_zero.mp hxpz).resolve_right hx_h_pos.ne')
  have hfg_x : gP ‖x‖ < fP ‖x‖ := by
    have hsq : gP ‖x‖ ^ (2 : ℕ) < fP ‖x‖ ^ (2 : ℕ) := by
      dsimp only [h] at hx_h_pos
      rw [hxf, hxg] at hx_h_pos
      linarith
    have h_le : ¬ fP ‖x‖ ≤ gP ‖x‖ := fun hle =>
      not_lt.mpr (pow_le_pow_left₀ (hfP_nonneg ‖x‖) hle 2) hsq
    exact not_le.mp h_le
  have hxy_norm : ‖x‖ < ‖y‖ := hxr.trans (hrStar_le_R.trans_lt hyR)
  have hgy_le_gx : gP ‖y‖ ≤ gP ‖x‖ := hgP_anti (norm_nonneg x) (norm_nonneg y) hxy_norm.le
  have hgy_lt_fx : gP ‖y‖ < fP ‖x‖ := lt_of_le_of_lt hgy_le_gx hfg_x
  have hpow8 : gP ‖y‖ ^ 8 < fP ‖x‖ ^ 8 :=
    pow_lt_pow_left₀ hgy_lt_fx (hgP_nonneg ‖y‖) (by norm_num)
  have hfx8_le_Mx : fP ‖x‖ ^ 8 ≤ M ‖x‖ := by
    dsimp only [M]
    have hf := hfP_nonneg ‖x‖
    have hg := hgP_nonneg ‖x‖
    have hrest : 0 ≤ fP ‖x‖ ^ 6 * gP ‖x‖ ^ 2 + fP ‖x‖ ^ 4 * gP ‖x‖ ^ 4 +
        fP ‖x‖ ^ 2 * gP ‖x‖ ^ 6 + gP ‖x‖ ^ 8 := by positivity
    linarith
  linarith
