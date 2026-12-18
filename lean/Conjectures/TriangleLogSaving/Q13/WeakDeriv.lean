import Conjectures.TriangleLogSaving.Q13.Mollify

namespace TriangleLogSavingQ13

open MeasureTheory Filter
open scoped Topology

noncomputable section

def partialD {n : ℕ} (H : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (p : Fin n) : ℝ :=
  deriv (fun a : ℝ => H (Function.update x p a)) (x p)

lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (p : Fin n) (t : ℝ) :
    HasDerivAt (fun a : ℝ => Function.update x p a) (Pi.single p (1 : ℝ)) t := by
  have hfun : (fun a : ℝ => Function.update x p a) =
      fun a => (a - x p) • Pi.single p (1 : ℝ) + Function.update x p (x p) := by
    ext a q
    by_cases hqp : q = p
    · subst hqp; simp [Function.update_self]
    · simp [Function.update_of_ne hqp, Pi.single_eq_of_ne hqp]
  let v : Fin n → ℝ := Pi.single p (1 : ℝ)
  have hid : HasDerivAt (fun a : ℝ => (a - x p) • v + Function.update x p (x p)) ((1 : ℝ) • v) t :=
    (((hasDerivAt_id t).sub_const (x p)).smul_const v).add_const (Function.update x p (x p))
  rw [one_smul] at hid
  exact hid.congr_of_eventuallyEq (Eventually.of_forall fun a => by
    change Function.update x p a = (a - x p) • v + Function.update x p (x p)
    exact congrFun hfun a)

lemma contDiff_partialD_eq {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H)
    (x : Fin n → ℝ) (p : Fin n) :
    HasDerivAt (fun a : ℝ => H (Function.update x p a)) ((fderiv ℝ H x) (Pi.single p 1)) (x p) ∧
    partialD H x p = (fderiv ℝ H x) (Pi.single p 1) := by
  have hf : HasFDerivAt H (fderiv ℝ H x) (Function.update x p (x p)) := by
    rw [Function.update_eq_self]
    exact (hH.differentiable (by norm_num) x).hasFDerivAt
  have hc : HasDerivAt (H ∘ fun a : ℝ => Function.update x p a)
      ((fderiv ℝ H x) (Pi.single p 1)) (x p) :=
    hf.comp_hasDerivAt (x p) (hasDerivAt_update x p (x p))
  exact ⟨hc, hc.deriv⟩

lemma contDiff_continuous_partialD {n : ℕ} {H : (Fin n → ℝ) → ℝ} (hH : ContDiff ℝ 1 H) (p : Fin n) :
    Continuous (fun x => partialD H x p) := by
  have heq : (fun x : Fin n → ℝ => partialD H x p) =
      fun x => (fderiv ℝ H x) (Pi.single p 1) :=
    funext fun x => (contDiff_partialD_eq hH x p).2
  rw [heq]
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single p 1)).continuous).comp
    (hH.continuous_fderiv (by norm_num))

lemma periodicCoord_fderiv_update {n : ℕ} {F : (Fin n → ℝ) → ℝ}
    (hF_per : PeriodicCoord F) (hF_diff : Differentiable ℝ F) (u : Fin n → ℝ) (q : Fin n) :
    fderiv ℝ F (Function.update u q (u q + 1)) = fderiv ℝ F u := by
  let c : Fin n → ℝ := Pi.single q (1 : ℝ)
  have hshift_eq : ∀ y : Fin n → ℝ, F (y + c) = F y := fun y => by
    have hupd : y + c = Function.update y q (y q + 1) := by
      ext p; by_cases hpq : p = q
      · subst hpq; simp [c, Function.update_self]
      · simp [c, Pi.single_eq_of_ne hpq, Function.update_of_ne hpq]
    rw [hupd, hF_per y q]
  have hdiff_c : HasFDerivAt (fun y => F (y + c)) (fderiv ℝ F (u + c)) u := by
    have h1 : HasFDerivAt (fun y : Fin n → ℝ => y + c) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) u :=
      (hasFDerivAt_id u).add_const c
    exact (hF_diff (u + c)).hasFDerivAt.comp u h1
  have hdiff_F : HasFDerivAt F (fderiv ℝ F (u + c)) u :=
    hdiff_c.congr_of_eventuallyEq (Eventually.of_forall fun y => (hshift_eq y).symm)
  have hupd_u : Function.update u q (u q + 1) = u + c := by
    ext p; by_cases hpq : p = q
    · subst hpq; simp [c, Function.update_self]
    · simp [c, Pi.single_eq_of_ne hpq, Function.update_of_ne hpq]
  rw [hupd_u, hdiff_F.fderiv]

lemma fderiv_kern_global_bound (n m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Fin n → ℝ, ‖fderiv ℝ (kern n m) u‖ ≤ K := by
  have hcont_fd : Continuous (fun u : Fin n → ℝ => fderiv ℝ (kern n m) u) :=
    (kern_contDiff n m).continuous_fderiv (by norm_num)
  obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fd.continuousOn
  have hper_norm : PeriodicCoord (fun u : Fin n → ℝ => ‖fderiv ℝ (kern n m) u‖) := fun u q => by
    dsimp only
    rw [periodicCoord_fderiv_update (kern_periodic n m) ((kern_contDiff n m).differentiable (by norm_num)) u q]
  refine ⟨max K0 0, le_max_right _ _, fun u => ?_⟩
  rw [← periodicCoord_fractVec hper_norm u]
  have hmem : fractVec u ∈ cube n := ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  exact (hK0 (fractVec u) hmem).trans (le_max_left _ _)

private lemma kern_global_bound_w (n m : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u : Fin n → ℝ, kern n m u ≤ M := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (kern_contDiff n m).continuous.continuousOn
  refine ⟨max M0 0, le_max_right _ _, fun u => ?_⟩
  rw [← periodicCoord_fractVec (kern_periodic n m) u]
  have hmem : fractVec u ∈ cube n := ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  have h1 := hM0 (fractVec u) hmem
  rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)] at h1
  exact h1.trans (le_max_left _ _)

lemma conv_hasFDerivAt {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (μCube n))
    (x₀ : Fin n → ℝ) :
    HasFDerivAt (conv n m g)
      (∫ z, g z • fderiv ℝ (kern n m) (x₀ - z) ∂(μCube n)) x₀ := by
  obtain ⟨K, _, hK⟩ := fderiv_kern_global_bound n m
  let F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun x z => kern n m (x - z) * g z
  let F' : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun x z => g z • fderiv ℝ (kern n m) (x - z)
  have hF_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (F x) (μCube n) :=
    Eventually.of_forall fun x =>
      ((kern_contDiff n m).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        hg.aestronglyMeasurable
  obtain ⟨M, _, hM⟩ := kern_global_bound_w n m
  have hF_int : Integrable (F x₀) (μCube n) :=
    hg.bdd_mul (c := M) ((kern_contDiff n m).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (kern_nonneg n m _)]; exact hM _)
  have hF'_meas : AEStronglyMeasurable (F' x₀) (μCube n) := by
    have h1 : Continuous (fun z => fderiv ℝ (kern n m) (x₀ - z)) :=
      ((kern_contDiff n m).continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)
    exact hg.aestronglyMeasurable.smul h1.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂(μCube n), ∀ x ∈ (Set.univ : Set (Fin n → ℝ)), ‖F' x z‖ ≤ K * |g z| :=
    Eventually.of_forall fun z x _ => by
      dsimp only [F']
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK (x - z)) (abs_nonneg _)
  have bound_int : Integrable (fun z => K * |g z|) (μCube n) := hg.abs.const_mul K
  have h_diff : ∀ᵐ z ∂(μCube n), ∀ x ∈ (Set.univ : Set (Fin n → ℝ)),
      HasFDerivAt (fun y => F y z) (F' x z) x :=
    Eventually.of_forall fun z x _ => by
      have hsub : HasFDerivAt (fun y : Fin n → ℝ => y - z) (ContinuousLinearMap.id ℝ (Fin n → ℝ)) x :=
        (hasFDerivAt_id x).sub_const z
      have hk : HasFDerivAt (fun y : Fin n → ℝ => kern n m (y - z))
          (fderiv ℝ (kern n m) (x - z)) x := by
        have hk1 := ((kern_contDiff n m).differentiable (by norm_num) (x - z)).hasFDerivAt.comp x hsub
        rw [ContinuousLinearMap.comp_id] at hk1
        exact hk1
      simpa only [F, F', mul_comm _ (g z), smul_eq_mul] using hk.const_mul (g z)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem hF_meas hF_int hF'_meas
    h_bound bound_int h_diff

lemma conv_contDiff {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (μCube n)) :
    ContDiff ℝ 1 (conv n m g) := by
  rw [contDiff_one_iff_hasFDerivAt]
  refine ⟨fun x => ∫ z, g z • fderiv ℝ (kern n m) (x - z) ∂(μCube n), ?_, fun x => conv_hasFDerivAt hg x⟩
  obtain ⟨K, _, hK⟩ := fderiv_kern_global_bound n m
  refine continuous_iff_seqContinuous.mpr fun x_seq x_lim hx => ?_
  refine tendsto_integral_of_dominated_convergence (fun z => K * |g z|) ?_ (hg.abs.const_mul K) ?_ ?_
  · intro k
    have hc : Continuous (fun z => fderiv ℝ (kern n m) (x_seq k - z)) :=
      ((kern_contDiff n m).continuous_fderiv (by norm_num)).comp (continuous_const.sub continuous_id)
    exact hg.aestronglyMeasurable.smul hc.aestronglyMeasurable
  · intro k
    filter_upwards with z
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  · filter_upwards with z
    have hfk : Continuous (fun x : Fin n → ℝ => fderiv ℝ (kern n m) (x - z)) :=
      ((kern_contDiff n m).continuous_fderiv (by norm_num)).comp (continuous_id.sub continuous_const)
    have hc : Continuous (fun x : Fin n → ℝ => g z • fderiv ℝ (kern n m) (x - z)) :=
      (continuous_const : Continuous fun _ : Fin n → ℝ => g z).smul hfk
    exact (hc.tendsto x_lim).comp hx

lemma conv_partialD {n m : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : Integrable g (μCube n))
    (x : Fin n → ℝ) (p : Fin n) :
    partialD (conv n m g) x p =
      ∫ z, g z * (fderiv ℝ (kern n m) (x - z)) (Pi.single p 1) ∂(μCube n) := by
  have hf := conv_hasFDerivAt (m := m) hg x
  have hupd : HasDerivAt (fun a : ℝ => Function.update x p a) (Pi.single p (1 : ℝ)) (x p) :=
    hasDerivAt_update x p (x p)
  have hcomp : HasDerivAt (fun a : ℝ => conv n m g (Function.update x p a))
      ((∫ z, g z • fderiv ℝ (kern n m) (x - z) ∂(μCube n)) (Pi.single p 1)) (x p) :=
    hf.comp_hasDerivAt_of_eq (x p) hupd (Function.update_eq_self p x).symm
  have hderiv : partialD (conv n m g) x p =
      (∫ z, g z • fderiv ℝ (kern n m) (x - z) ∂(μCube n)) (Pi.single p 1) := hcomp.deriv
  rw [hderiv]
  obtain ⟨K, _, hK⟩ := fderiv_kern_global_bound n m
  have hint_fn : Integrable (fun z => g z • fderiv ℝ (kern n m) (x - z)) (μCube n) := by
    have hmeas : AEStronglyMeasurable (fun z => g z • fderiv ℝ (kern n m) (x - z)) (μCube n) :=
      hg.aestronglyMeasurable.smul
        (((kern_contDiff n m).continuous_fderiv (by norm_num)).comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable
    refine Integrable.mono' (hg.abs.const_mul K) hmeas (Eventually.of_forall fun z => ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK _) (abs_nonneg _)
  have hcomm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single p (1 : ℝ))).integral_comp_comm hint_fn
  simpa only [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul] using hcomm.symm

private lemma continuous_insertNth_prod {k : ℕ} (p : Fin (k + 1)) :
    Continuous (fun q : ℝ × (Fin k → ℝ) => p.insertNth (α := fun _ => ℝ) q.1 q.2) := by
  rw [continuous_pi_iff]
  intro j
  refine Fin.succAboveCases (α := fun i => Continuous fun q : ℝ × (Fin k → ℝ) =>
      p.insertNth (α := fun _ => ℝ) q.1 q.2 i) p ?_ ?_ j
  · simpa only [Fin.insertNth_apply_same] using continuous_fst
  · intro i
    simp_rw [Fin.insertNth_apply_succAbove]
    exact (continuous_apply i).comp continuous_snd

private lemma integrable_prod_unit_cube_of_continuous {k : ℕ} {G : ℝ × (Fin k → ℝ) → ℝ}
    (hG : Continuous G) : Integrable G (μUnit.prod (μCube k)) := by
  rw [μUnit, μCube, Measure.prod_restrict]
  have hcmp : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ cube k) := isCompact_Icc.prod isCompact_Icc
  exact hG.continuousOn.integrableOn_compact hcmp

lemma periodic_ibp {n : ℕ} {u H : (Fin n → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hH : ContDiff ℝ 1 H)
    (hu_per : PeriodicCoord u) (hH_per : PeriodicCoord H) (p : Fin n) :
    ∫ x, u x * partialD H x p ∂(μCube n) = - ∫ x, partialD u x p * H x ∂(μCube n) := by
  cases n with
  | zero => exact p.elim0
  | succ k =>
      have hu_cont := hu.continuous
      have hH_cont := hH.continuous
      have hDu_cont := contDiff_continuous_partialD hu p
      have hDH_cont := contDiff_continuous_partialD hH p
      have h1_int : Integrable (fun x => u x * partialD H x p) (μCube (k + 1)) :=
        integrable_cube_of_continuousOn (hu_cont.mul hDH_cont).continuousOn
      have h2_int : Integrable (fun x => partialD u x p * H x) (μCube (k + 1)) :=
        integrable_cube_of_continuousOn (hDu_cont.mul hH_cont).continuousOn
      have hsum_int : Integrable (fun x => partialD u x p * H x + u x * partialD H x p) (μCube (k + 1)) :=
        h2_int.add h1_int
      have hsum_cont : Continuous (fun x => partialD u x p * H x + u x * partialD H x p) :=
        (hDu_cont.mul hH_cont).add (hu_cont.mul hDH_cont)
      have hzero : ∫ x, (partialD u x p * H x + u x * partialD H x p) ∂(μCube (k + 1)) = 0 := by
        rw [integral_cube_succ_eq p hsum_int]
        have hprod_int : Integrable (fun q : ℝ × (Fin k → ℝ) =>
            partialD u (p.insertNth (α := fun _ => ℝ) q.1 q.2) p *
              H (p.insertNth (α := fun _ => ℝ) q.1 q.2) +
            u (p.insertNth (α := fun _ => ℝ) q.1 q.2) *
              partialD H (p.insertNth (α := fun _ => ℝ) q.1 q.2) p) (μUnit.prod (μCube k)) :=
          integrable_prod_unit_cube_of_continuous (hsum_cont.comp (continuous_insertNth_prod p))
        have hslice : ∀ y : Fin k → ℝ,
            ∫ t : ℝ, (partialD u (p.insertNth (α := fun _ => ℝ) t y) p *
                H (p.insertNth (α := fun _ => ℝ) t y) +
              u (p.insertNth (α := fun _ => ℝ) t y) *
                partialD H (p.insertNth (α := fun _ => ℝ) t y) p) ∂μUnit = 0 := fun y => by
          rw [integral_μUnit_eq_interval]
          let u₁ : ℝ → ℝ := fun t => u (p.insertNth (α := fun _ => ℝ) t y)
          let H₁ : ℝ → ℝ := fun t => H (p.insertNth (α := fun _ => ℝ) t y)
          have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun t => u₁ t * H₁ t)
                (partialD u (p.insertNth (α := fun _ => ℝ) t y) p * H₁ t +
                  u₁ t * partialD H (p.insertNth (α := fun _ => ℝ) t y) p) t := fun t _ => by
            let ins := p.insertNth (α := fun _ => ℝ) t y
            have hins : (fun a : ℝ => p.insertNth (α := fun _ => ℝ) a y) =
                fun a => Function.update ins p a := by
              ext a q
              refine Fin.succAboveCases (α := fun i => p.insertNth (α := fun _ => ℝ) a y i =
                  Function.update ins p a i) p ?_ ?_ q
              · simp [Fin.insertNth_apply_same, Function.update_self]
              · intro j
                simp [ins, Fin.insertNth_apply_succAbove]
            have hins_t : ins p = t := by
              dsimp only [ins]; exact Fin.insertNth_apply_same (α := fun _ => ℝ) p t y
            have hu_d : HasDerivAt u₁ (partialD u ins p) t := by
              have hd := (contDiff_partialD_eq hu ins p).1
              rw [hins_t, ← (contDiff_partialD_eq hu ins p).2] at hd
              exact hd.congr_of_eventuallyEq (Eventually.of_forall fun a => by
                dsimp only [u₁]; rw [congrFun hins a])
            have hH_d : HasDerivAt H₁ (partialD H ins p) t := by
              have hd := (contDiff_partialD_eq hH ins p).1
              rw [hins_t, ← (contDiff_partialD_eq hH ins p).2] at hd
              exact hd.congr_of_eventuallyEq (Eventually.of_forall fun a => by
                dsimp only [H₁]; rw [congrFun hins a])
            exact hu_d.mul hH_d
          have hint_iv : IntervalIntegrable
              (fun t => partialD u (p.insertNth (α := fun _ => ℝ) t y) p * H₁ t +
                u₁ t * partialD H (p.insertNth (α := fun _ => ℝ) t y) p) volume 0 1 := by
            have hc1 : Continuous (fun t : ℝ => p.insertNth (α := fun _ => ℝ) t y) :=
              (continuous_insertNth_prod p).comp (continuous_id.prodMk continuous_const)
            exact (hsum_cont.comp hc1).intervalIntegrable 0 1
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
          have hupd_eq : p.insertNth (α := fun _ => ℝ) 1 y =
              Function.update (p.insertNth (α := fun _ => ℝ) 0 y) p
                (p.insertNth (α := fun _ => ℝ) 0 y p + 1) := by
            ext q
            refine Fin.succAboveCases (α := fun i => p.insertNth (α := fun _ => ℝ) 1 y i =
                Function.update (p.insertNth (α := fun _ => ℝ) 0 y) p
                  (p.insertNth (α := fun _ => ℝ) 0 y p + 1) i) p ?_ ?_ q
            · simp [Fin.insertNth_apply_same, Function.update_self]
            · intro j
              simp [Fin.insertNth_apply_succAbove]
          have hu10 : u₁ 1 = u₁ 0 := by dsimp only [u₁]; rw [hupd_eq, hu_per]
          have hH10 : H₁ 1 = H₁ 0 := by dsimp only [H₁]; rw [hupd_eq, hH_per]
          rw [hu10, hH10, sub_self]
        rw [integral_integral_swap hprod_int]
        simp_rw [hslice, integral_zero]
      rw [integral_add h2_int h1_int] at hzero
      linarith

lemma conv_weak_deriv {n m : ℕ} {g V : (Fin n → ℝ) → ℝ}
    (hg : MemLp g 2 (μCube n)) (_hV : MemLp V 2 (μCube n)) (p : Fin n)
    (hweak : ∀ H : (Fin n → ℝ) → ℝ, ContDiff ℝ 1 H → PeriodicCoord H →
      (∫ z, g z * partialD H z p ∂(μCube n)) = -(∫ z, V z * H z ∂(μCube n)))
    (x : Fin n → ℝ) :
    partialD (conv n m g) x p = conv n m V x := by
  let H : (Fin n → ℝ) → ℝ := fun z => kern n m (x - z)
  have hH_cd : ContDiff ℝ 1 H := (kern_contDiff n m).comp (contDiff_const.sub contDiff_id)
  have hH_per : PeriodicCoord H := fun z q => by
    dsimp only [H]
    have hupd : x - Function.update z q (z q + 1) =
        Function.update (x - z) q ((x - z) q - 1) := by
      ext i; by_cases hiq : i = q
      · subst hiq; simp; ring
      · simp [hiq]
    have hper1 := kern_periodic n m (Function.update (x - z) q ((x - z) q - 1)) q
    have hupd2 : Function.update (Function.update (x - z) q ((x - z) q - 1)) q
        (Function.update (x - z) q ((x - z) q - 1) q + 1) = x - z := by
      ext i; by_cases hiq : i = q
      · subst hiq; simp
      · simp [hiq]
    rw [hupd2] at hper1
    rw [hupd, hper1]
  have hDH : ∀ z : Fin n → ℝ,
      partialD H z p = -((fderiv ℝ (kern n m) (x - z)) (Pi.single p 1)) := fun z => by
    have hf : HasFDerivAt (kern n m) (fderiv ℝ (kern n m) (x - z)) (x - Function.update z p (z p)) := by
      rw [Function.update_eq_self]
      exact ((kern_contDiff n m).differentiable (by norm_num) (x - z)).hasFDerivAt
    have hsub : HasDerivAt (fun a : ℝ => x - Function.update z p a) (-Pi.single p (1 : ℝ)) (z p) :=
      (hasDerivAt_update z p (z p)).const_sub x
    have hc : HasDerivAt (kern n m ∘ fun a : ℝ => x - Function.update z p a)
        ((fderiv ℝ (kern n m) (x - z)) (-Pi.single p (1 : ℝ))) (z p) :=
      hf.comp_hasDerivAt (z p) hsub
    rw [ContinuousLinearMap.map_neg] at hc
    exact hc.deriv
  have hw := hweak H hH_cd hH_per
  have hlhs : ∫ z, g z * partialD H z p ∂(μCube n) =
      -(∫ z, g z * (fderiv ℝ (kern n m) (x - z)) (Pi.single p 1) ∂(μCube n)) := by
    have hpt : (fun z => g z * partialD H z p) =
        fun z => -(g z * (fderiv ℝ (kern n m) (x - z)) (Pi.single p 1)) :=
      funext fun z => by rw [hDH z, mul_neg]
    rw [hpt, integral_neg]
  have hrhs : ∫ z, V z * H z ∂(μCube n) = conv n m V x := by
    dsimp only [H, conv]
    refine integral_congr_ae (Eventually.of_forall fun z => by dsimp only; rw [mul_comm])
  rw [hlhs, hrhs] at hw
  rw [conv_partialD (hg.integrable one_le_two) x p]
  linarith

lemma conv_exists_seq_tendsto_ae {n : ℕ} {g : (Fin n → ℝ) → ℝ} (hg : MemLp g 2 (μCube n)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ x ∂(μCube n), Tendsto (fun i => conv n (ns i) g x) atTop (𝓝 (g x)) := by
  have htend_sq := conv_tendsto_L2 hg
  have htend_norm : Tendsto (fun m : ℕ => eLpNorm (fun x => conv n m g x - g x) 2 (μCube n))
      atTop (𝓝 0) := by
    have heq : ∀ m : ℕ, eLpNorm (fun x => conv n m g x - g x) 2 (μCube n) =
        (ENNReal.ofReal (∫ x, (conv n m g x - g x) ^ 2 ∂(μCube n))) ^ (1 / 2 : ℝ) := fun m => by
      have hm_sub : MemLp (fun x => conv n m g x - g x) 2 (μCube n) :=
        (conv_memLp_two (m := m) hg).1.sub hg
      have hsq_int : Integrable (fun x => (conv n m g x - g x) ^ 2) (μCube n) :=
        (memLp_two_iff_integrable_sq hm_sub.aestronglyMeasurable).mp hm_sub
      have h2 : ENNReal.toReal 2 = 2 := by norm_num
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        hm_sub.aestronglyMeasurable, h2, one_div]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hsq_int (Eventually.of_forall fun x => sq_nonneg _)]
      refine lintegral_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    simp_rw [heq]
    have h0 : (ENNReal.ofReal 0) ^ (1 / 2 : ℝ) = 0 := by simp
    rw [← h0]
    exact (ENNReal.continuous_rpow_const.tendsto 0).comp
      (ENNReal.continuous_ofReal.tendsto 0 |>.comp htend_sq)
  have hmeas : TendstoInMeasure (μCube n) (fun m => conv n m g) atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top two_ne_zero ENNReal.ofNat_ne_top htend_norm
  exact hmeas.exists_seq_tendsto_ae

end

end TriangleLogSavingQ13