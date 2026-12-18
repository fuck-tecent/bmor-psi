import Conjectures.TriangleLogSaving.Mbr04.Fejer

namespace Conjectures.TriangleLogSaving.Mbr04Proof

open scoped Classical BigOperators
open MeasureTheory intervalIntegral

noncomputable section

/-! ### Geometric series decomposition and L2 bounds for K_mid -/

def wFn (T : ℕ) (t : ℝ) : ℂ :=
  (-Complex.I * ((t - (3 / 2 : ℝ) * (T : ℝ) : ℝ) : ℂ)) /
    (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)

def S_r (T : ℕ) (r : ℕ) {n : ℕ} (X : Fin n → ℝ) (u : ℝ) : ℂ :=
  ∑ j : Fin n, (wFn T (X j)) ^ r * E (X j * (3 * Real.log (T : ℝ) + Real.log u))

lemma norm_wFn_le {T : ℕ} (hT : 100 ≤ T) {t R : ℝ}
    (ht : |t - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ)) :
    ‖wFn T t‖ ≤ R / 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  unfold wFn
  rw [norm_div, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
    rw [abs_of_nonneg (by positivity)] at h
    exact h
  have hden_pos : 0 < ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  have hRnn : 0 ≤ R := by
    have : 0 ≤ R * (T : ℝ) := le_trans (abs_nonneg _) ht
    exact nonneg_of_mul_nonneg_left this hTpos
  nlinarith

lemma S_r_l2_bound {T n : ℕ} (hT : 100 ≤ T) {X : Fin n → ℝ} {R : ℝ}
    (_hR : 0 ≤ R)
    (hX_rad : ∀ j, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun k => X k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (r : ℕ) :
    (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u‖ ^ 2) ≤
      1920 * Real.log (T : ℝ) * (n : ℝ) * (R / 3) ^ (2 * r) := by
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  let c : Fin n → ℂ := fun j => (wFn T (X j)) ^ r * E (X j * (3 * Real.log (T : ℝ)))
  have heq : ∀ u : ℝ, S_r T r X u = ∑ j : Fin n, c j * E (X j * Real.log u) := by
    intro u
    unfold S_r
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [c]
    rw [mul_assoc, ← E_add]
    congr 2; ring
  simp_rw [heq]
  have hfe := fejer_l2_bound (by positivity : 0 ≤ 10 * Real.log (T : ℝ)) hX_den (c := c)
  refine hfe.trans ?_
  have hc_le : (∑ j : Fin n, ‖c j‖ ^ 2) ≤ (n : ℝ) * (R / 3) ^ (2 * r) := by
    calc
      (∑ j : Fin n, ‖c j‖ ^ 2) ≤ ∑ _j : Fin n, (R / 3) ^ (2 * r) := by
        refine Finset.sum_le_sum fun j _ => ?_
        dsimp only [c]
        rw [norm_mul, norm_E, mul_one, norm_pow, ← pow_mul, mul_comm r 2]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_wFn_le hT (hX_rad j)) (2 * r)
      _ = (n : ℝ) * (R / 3) ^ (2 * r) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ 192 * (10 * Real.log (T : ℝ)))
  linarith [show 192 * (10 * Real.log (T : ℝ)) * ((n : ℝ) * (R / 3) ^ (2 * r)) =
    1920 * Real.log (T : ℝ) * (n : ℝ) * (R / 3) ^ (2 * r) by ring]

lemma S_r_diff_l2_bound {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {R h : ℝ}
    (hR_lo : 1 / (T : ℝ) ≤ R) (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hX_rad : ∀ j, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hY_rad : ∀ j, |Y j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hY_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hXY : ∀ j, |X j - Y j| ≤ h)
    (r : ℕ) :
    (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ ^ 2) ≤
      11520 * Real.log (T : ℝ) ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r) := by
  have hT_r : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < (T : ℝ) := by linarith
  have hRnn : 0 ≤ R := le_trans (by positivity) hR_lo
  have hL_ge : (4 : ℝ) ≤ Real.log (T : ℝ) := by
    have h1 : Real.exp 4 ≤ (T : ℝ) := by
      have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      have h34 : (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le hexp1 4
      linarith [show (3 : ℝ) ^ 4 = 81 by norm_num]
    calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
      _ ≤ Real.log (T : ℝ) := Real.log_le_log (Real.exp_pos 4) h1
  set L := Real.log (T : ℝ)
  have hh1 : h ≤ 1 := by
    have : 1 / L ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  let Z : ℝ → Fin n → ℝ := fun θ j => Y j + θ * (X j - Y j)
  let c1 : ℝ → Fin n → ℂ := fun θ j =>
    ((X j - Y j : ℝ) : ℂ) *
      (if r = 0 then 0 else (r : ℂ) * (wFn T (Z θ j)) ^ (r - 1) *
        (-Complex.I / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I))) *
      E (Z θ j * (3 * L))
  let c2 : ℝ → Fin n → ℂ := fun θ j =>
    ((X j - Y j : ℝ) : ℂ) * Complex.I * (wFn T (Z θ j)) ^ r * E (Z θ j * (3 * L))
  let F : ℝ → ℝ → ℂ := fun θ u =>
    (∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)) +
    (((3 * L + Real.log u : ℝ) : ℂ) * ∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u))
  have hZ_cont : ∀ j : Fin n, Continuous fun θ : ℝ => Z θ j := fun j =>
    continuous_const.add (continuous_id.mul continuous_const)
  have hw_cont : ∀ j : Fin n, Continuous fun θ : ℝ => wFn T (Z θ j) := fun j =>
    (continuous_const.mul (Complex.continuous_ofReal.comp ((hZ_cont j).sub continuous_const))).div_const _
  have hc1_cont : ∀ j : Fin n, Continuous fun θ : ℝ => c1 θ j := fun j => by
    dsimp only [c1]
    have hmid : Continuous fun θ : ℝ =>
        if r = 0 then (0 : ℂ) else (r : ℂ) * (wFn T (Z θ j)) ^ (r - 1) *
          (-Complex.I / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]; exact continuous_const
      · simp only [hr0, ↓reduceIte]
        exact (continuous_const.mul ((hw_cont j).pow (r - 1))).mul continuous_const
    have hE3 : Continuous fun θ : ℝ => E (Z θ j * (3 * L)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ((hZ_cont j).mul continuous_const)))
    exact (continuous_const.mul hmid).mul hE3
  have hc2_cont : ∀ j : Fin n, Continuous fun θ : ℝ => c2 θ j := fun j => by
    dsimp only [c2]
    have hE3 : Continuous fun θ : ℝ => E (Z θ j * (3 * L)) :=
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp ((hZ_cont j).mul continuous_const)))
    exact ((continuous_const.mul continuous_const).mul ((hw_cont j).pow r)).mul hE3
  have hE_θ : ∀ (u : ℝ) (j : Fin n), Continuous fun θ : ℝ => E (Z θ j * Real.log u) := fun u j =>
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp ((hZ_cont j).mul continuous_const)))
  -- FTC in θ ∈ [0, 1] for each u ∈ [1/8, 7/8]
  have hFTC : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
      S_r T r X u - S_r T r Y u = ∫ θ in (0 : ℝ)..1, F θ u := by
    intro u _
    unfold S_r
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ j : Fin n,
        (wFn T (X j)) ^ r * E (X j * (3 * L + Real.log u)) -
        (wFn T (Y j)) ^ r * E (Y j * (3 * L + Real.log u)) =
        ∫ θ in (0 : ℝ)..1,
          (c1 θ j * E (Z θ j * Real.log u) +
            ((3 * L + Real.log u : ℝ) : ℂ) * (c2 θ j * E (Z θ j * Real.log u))) := by
      intro j
      set α : ℝ := 3 * L + Real.log u
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => (wFn T (Z s j)) ^ r * E (Z s j * α))
            (c1 θ j * E (Z θ j * Real.log u) + (α : ℂ) * (c2 θ j * E (Z θ j * Real.log u))) θ := by
        intro θ _
        have hZ_d : HasDerivAt (fun s : ℝ => Z s j) (X j - Y j) θ := by
          dsimp only [Z]
          exact ((hasDerivAt_const θ (Y j)).add ((hasDerivAt_id' θ).mul_const (X j - Y j))).congr_deriv
            (by ring)
        have hw_d : HasDerivAt (fun s : ℝ => wFn T (Z s j))
            (((X j - Y j : ℝ) : ℂ) * (-Complex.I / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I))) θ := by
          unfold wFn
          have h1 : HasDerivAt (fun s : ℝ => Z s j - (3 / 2 : ℝ) * (T : ℝ)) (X j - Y j) θ :=
            (hZ_d.sub_const _).congr_deriv (by ring)
          have h2 := ((h1.ofReal_comp).const_mul (-Complex.I)).div_const
            (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)
          exact h2.congr_deriv (by ring)
        have hpow_d : HasDerivAt (fun s : ℝ => (wFn T (Z s j)) ^ r)
            ((if r = 0 then 0 else (r : ℂ) * (wFn T (Z θ j)) ^ (r - 1) *
              (((X j - Y j : ℝ) : ℂ) * (-Complex.I / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I))))) θ := by
          cases r with
          | zero => simp [hasDerivAt_const]
          | succ k =>
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            exact (hw_d.pow (k + 1)).congr_deriv (by push_cast; ring)
        have hE_d : HasDerivAt (fun s : ℝ => E (Z s j * α))
            (Complex.I * (((X j - Y j) * α : ℝ) : ℂ) * E (Z θ j * α)) θ := by
          unfold E
          have h1 := ((hZ_d.mul_const α).ofReal_comp).const_mul Complex.I
          exact h1.cexp.congr_deriv (by ring)
        refine (hpow_d.mul hE_d).congr_deriv ?_
        have hEsplit : E (Z θ j * α) = E (Z θ j * (3 * L)) * E (Z θ j * Real.log u) := by
          rw [← E_add]; congr 1; dsimp only [α]; ring
        dsimp only [c1, c2]
        rw [hEsplit]
        by_cases hr0 : r = 0
        · subst hr0; simp; ring
        · simp only [hr0, ↓reduceIte]; push_cast; ring
      have hcont : Continuous (fun θ : ℝ =>
          c1 θ j * E (Z θ j * Real.log u) + (α : ℂ) * (c2 θ j * E (Z θ j * Real.log u))) :=
        ((hc1_cont j).mul (hE_θ u j)).add (continuous_const.mul ((hc2_cont j).mul (hE_θ u j)))
      have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
      have hZ1 : Z 1 j = X j := by dsimp only [Z]; ring
      have hZ0 : Z 0 j = Y j := by dsimp only [Z]; ring
      rw [hZ1, hZ0] at hEq
      exact hEq.symm
    rw [Finset.sum_congr rfl fun j _ => hterm j]
    have hint_j : ∀ j : Fin n, IntervalIntegrable
        (fun θ => c1 θ j * E (Z θ j * Real.log u) +
          ((3 * L + Real.log u : ℝ) : ℂ) * (c2 θ j * E (Z θ j * Real.log u))) volume 0 1 := fun j =>
      (((hc1_cont j).mul (hE_θ u j)).add
        (continuous_const.mul ((hc2_cont j).mul (hE_θ u j)))).intervalIntegrable 0 1
    rw [← integral_finset_sum' Finset.univ fun j _ => hint_j j]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    dsimp only [F]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- Pointwise norm^2 <= integral in θ of norm^2
  have hpt : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
      ‖S_r T r X u - S_r T r Y u‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..1, ‖F θ u‖ ^ 2 := by
    intro u hu
    rw [hFTC u hu]
    have hcontF : ContinuousOn (fun θ => ‖F θ u‖) (Set.Icc 0 1) := by
      refine ContinuousOn.norm ?_
      refine (continuousOn_finset_sum' Finset.univ fun j _ =>
        ((hc1_cont j).mul (hE_θ u j)).continuousOn).add ?_
      exact continuousOn_const.mul (continuousOn_finset_sum' Finset.univ fun j _ =>
        ((hc2_cont j).mul (hE_θ u j)).continuousOn)
    have hnorm : ‖∫ θ in (0 : ℝ)..1, F θ u‖ ≤ ∫ θ in (0 : ℝ)..1, ‖F θ u‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have hcs := intervalIntegral_cauchy_schwarz (by norm_num : (0 : ℝ) ≤ 1)
      hcontF continuousOn_const (g := fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hcs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    linarith
  -- Swap integrals via Fubini on [1/8, 7/8] x [0, 1]
  have hF_cont2 : ContinuousOn (Function.uncurry fun u θ : ℝ => ‖F θ u‖ ^ 2)
      (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) := by
    have hlog : ContinuousOn (fun p : ℝ × ℝ => Real.log p.1)
        (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) :=
      Real.continuousOn_log.comp continuousOn_fst fun p hp => ne_of_gt (by linarith [hp.1.1])
    have hE_u : ∀ j : Fin n, ContinuousOn (fun p : ℝ × ℝ => E (Z p.2 j * Real.log p.1))
        (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) := by
      intro j
      unfold E
      refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact ((hZ_cont j).comp continuous_snd).continuousOn.mul hlog
    have hc1_c : ∀ j : Fin n, ContinuousOn (fun p : ℝ × ℝ => c1 p.2 j)
        (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) := fun j =>
      ((hc1_cont j).comp continuous_snd).continuousOn
    have hc2_c : ∀ j : Fin n, ContinuousOn (fun p : ℝ × ℝ => c2 p.2 j)
        (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) := fun j =>
      ((hc2_cont j).comp continuous_snd).continuousOn
    have hF_u : ContinuousOn (fun p : ℝ × ℝ => F p.2 p.1)
        (Set.Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Set.Icc 0 1) := by
      refine (continuousOn_finset_sum' Finset.univ fun j _ => (hc1_c j).mul (hE_u j)).add ?_
      refine (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.add hlog)).mul ?_
      exact continuousOn_finset_sum' Finset.univ fun j _ => (hc2_c j).mul (hE_u j)
    exact (hF_u.norm).pow 2
  have hswap : (∫ u in (1 / 8 : ℝ)..(7 / 8), ∫ θ in (0 : ℝ)..1, ‖F θ u‖ ^ 2) =
      ∫ θ in (0 : ℝ)..1, ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2 := by
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hint : Integrable (Function.uncurry fun u θ : ℝ => ‖F θ u‖ ^ 2)
        ((volume.restrict (Set.Ioc (1 / 8 : ℝ) (7 / 8))).prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      have hcomp := hF_cont2.integrableOn_compact (μ := volume.prod volume) (isCompact_Icc.prod isCompact_Icc)
      exact hcomp.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint
  -- Step 1: bound ∫ u, ‖S_r X - S_r Y‖^2 ≤ ∫ θ, ∫ u, ‖F θ u‖^2
  have hstep1 : (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ ^ 2) ≤
      ∫ θ in (0 : ℝ)..1, ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2 := by
    rw [← hswap]
    have hcontL : ContinuousOn (fun u => ‖S_r T r X u - S_r T r Y u‖ ^ 2) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
      have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
        Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
      have hS : ∀ (W : Fin n → ℝ), ContinuousOn (S_r T r W) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        intro W
        refine continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_
        unfold E
        exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog))))
      exact (((hS X).sub (hS Y)).norm).pow 2
    have hint2 : Integrable (Function.uncurry fun u θ : ℝ => ‖F θ u‖ ^ 2)
        ((volume.restrict (Set.Ioc (1 / 8 : ℝ) (7 / 8))).prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      exact (hF_cont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hintR : IntervalIntegrable (fun u => ∫ θ in (0 : ℝ)..1, ‖F θ u‖ ^ 2) volume (1 / 8) (7 / 8) := by
      have h1 := hint2.integral_prod_left
      have h2 : IntegrableOn (fun u => ∫ θ in (0 : ℝ)..1, ‖F θ u‖ ^ 2) (Set.Ioc (1 / 8 : ℝ) (7 / 8)) volume := by
        simpa only [IntegrableOn, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          Function.uncurry_apply_pair] using h1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)).mpr h2
    exact intervalIntegral.integral_mono_on (by norm_num) (hcontL.intervalIntegrable_of_Icc (by norm_num))
      hintR hpt
  -- Step 2: for each θ ∈ [0, 1], bound ∫ u, ‖F θ u‖^2 via Fejer L2 bound
  have hθ_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2) ≤
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r) := by
    intro θ hθ
    have hZ_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Z θ k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 30 * L := by
      intro a
      have hsub : Finset.univ.filter (fun k => Z θ k ∈ Set.Ico a (a + 1)) ⊆
          (Finset.univ.filter fun k => Y k ∈ Set.Ico (a - 1) a) ∪
          ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)) ∪
            (Finset.univ.filter fun k => Y k ∈ Set.Ico (a + 1) (a + 2))) := by
        intro k hk
        have hZk := (Finset.mem_filter.mp hk).2
        have hdiff : |Z θ k - Y k| ≤ 1 := by
          dsimp only [Z]
          rw [show Y k + θ * (X k - Y k) - Y k = θ * (X k - Y k) by ring, abs_mul,
              abs_of_nonneg hθ.1]
          have h1 := hXY k
          nlinarith [hθ.2, abs_nonneg (X k - Y k)]
        have hYlo : a - 1 ≤ Y k := by linarith [(abs_le.mp hdiff).2, hZk.1]
        have hYhi : Y k < a + 2 := by linarith [(abs_le.mp hdiff).1, hZk.2]
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_Ico]
        by_cases h1 : Y k < a
        · left; exact ⟨hYlo, h1⟩
        · by_cases h2 : Y k < a + 1
          · right; left; exact ⟨not_lt.mp h1, h2⟩
          · right; right; exact ⟨not_lt.mp h2, hYhi⟩
      have hcard : ((Finset.univ.filter fun k => Z θ k ∈ Set.Ico a (a + 1)).card : ℝ) ≤
          ((Finset.univ.filter fun k => Y k ∈ Set.Ico (a - 1) a).card : ℝ) +
          ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) +
          ((Finset.univ.filter fun k => Y k ∈ Set.Ico (a + 1) (a + 2)).card : ℝ) := by
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_union_le (Finset.univ.filter fun k => Y k ∈ Set.Ico (a - 1) a)
            ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)) ∪
              (Finset.univ.filter fun k => Y k ∈ Set.Ico (a + 1) (a + 2)))
        have h3 := Finset.card_union_le (Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1))
            (Finset.univ.filter fun k => Y k ∈ Set.Ico (a + 1) (a + 2))
        have htot : (Finset.univ.filter fun k => Z θ k ∈ Set.Ico a (a + 1)).card ≤
            (Finset.univ.filter fun k => Y k ∈ Set.Ico (a - 1) a).card +
            (Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card +
            (Finset.univ.filter fun k => Y k ∈ Set.Ico (a + 1) (a + 2)).card := by omega
        exact_mod_cast htot
      have ha1 := hY_den (a - 1)
      rw [show a - 1 + 1 = a by ring] at ha1
      have ha2 := hY_den a
      have ha3 := hY_den (a + 1)
      rw [show a + 1 + 1 = a + 2 by ring] at ha3
      linarith
    have hZ_rad : ∀ j : Fin n, |Z θ j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ) := by
      intro j
      dsimp only [Z]
      rw [show Y j + θ * (X j - Y j) - 3 / 2 * (T : ℝ) =
          (1 - θ) * (Y j - 3 / 2 * (T : ℝ)) + θ * (X j - 3 / 2 * (T : ℝ)) by ring]
      have htri := abs_add_le ((1 - θ) * (Y j - 3 / 2 * (T : ℝ))) (θ * (X j - 3 / 2 * (T : ℝ)))
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - θ by linarith [hθ.2]), abs_of_nonneg hθ.1] at htri
      nlinarith [hX_rad j, hY_rad j, hθ.1, hθ.2]
    have hptF : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8),
        ‖F θ u‖ ^ 2 ≤ 2 * ‖∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)‖ ^ 2 +
          2 * (9 * L ^ 2) * ‖∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u)‖ ^ 2 := by
      intro u hu
      dsimp only [F]
      have hα : |3 * L + Real.log u| ≤ 3 * L := by
        have hlog_le0 : Real.log u ≤ 0 := Real.log_nonpos (by linarith [hu.1]) (by linarith [hu.2])
        have hlog_ge : -3 ≤ Real.log u := by
          have hexp3 : Real.exp (-3) ≤ u := by
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have he3 : (8 : ℝ) ≤ Real.exp 3 := by
              have : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
              rw [this]; have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he1 3
              linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
            have : Real.exp (-3) ≤ 1 / 8 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he3
            linarith [hu.1]
          calc (-3 : ℝ) = Real.log (Real.exp (-3)) := (Real.log_exp (-3)).symm
            _ ≤ Real.log u := Real.log_le_log (Real.exp_pos (-3)) hexp3
        rw [abs_le]; constructor <;> linarith
      set A := ‖∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)‖
      set B := ‖∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u)‖
      have hnorm : ‖(∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)) +
            (((3 * L + Real.log u : ℝ) : ℂ) * ∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u))‖ ≤
          A + 3 * L * B := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := mul_le_mul_of_nonneg_right hα (norm_nonneg (∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u)))
        linarith
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hsq2 : (A + 3 * L * B) ^ 2 ≤ 2 * A ^ 2 + 2 * (9 * L ^ 2) * B ^ 2 := by
        nlinarith [sq_nonneg (A - 3 * L * B)]
      linarith
    have hcont_c1 : ContinuousOn (fun u => ‖∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)‖ ^ 2)
        (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
      have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
        Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
      refine ((continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_).norm).pow 2
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)))
    have hcont_c2 : ContinuousOn (fun u => ‖∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u)‖ ^ 2)
        (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
      have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
        Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
      refine ((continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_).norm).pow 2
      unfold E
      exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog)))
    have hint_Fθ : IntervalIntegrable (fun u => ‖F θ u‖ ^ 2) volume (1 / 8) (7 / 8) :=
      (hF_cont2.comp (continuousOn_id.prodMk continuousOn_const)
        fun u hu => ⟨hu, hθ⟩).intervalIntegrable_of_Icc (by norm_num)
    have hint_1 := (hcont_c1.intervalIntegrable_of_Icc (μ := volume) (by norm_num)).const_mul 2
    have hint_2 := (hcont_c2.intervalIntegrable_of_Icc (μ := volume) (by norm_num)).const_mul (2 * (9 * L ^ 2))
    have hint_le := intervalIntegral.integral_mono_on (by norm_num) hint_Fθ (hint_1.add hint_2) hptF
    rw [intervalIntegral.integral_add hint_1 hint_2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint_le
    have hfe1 := fejer_l2_bound (by positivity : 0 ≤ 30 * L) hZ_den (c := c1 θ)
    have hfe2 := fejer_l2_bound (by positivity : 0 ≤ 30 * L) hZ_den (c := c2 θ)
    have hc1_bd : (∑ j : Fin n, ‖c1 θ j‖ ^ 2) ≤
        (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * L ^ 2 * (R / 3) ^ (2 * r) := by
      calc
        (∑ j : Fin n, ‖c1 θ j‖ ^ 2) ≤ ∑ _j : Fin n, h ^ 2 * (r : ℝ) ^ 2 * L ^ 2 * (R / 3) ^ (2 * r) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [c1]
          by_cases hr0 : r = 0
          · subst hr0; simp
          · simp only [hr0, ↓reduceIte]
            rw [norm_mul, norm_mul, norm_E, mul_one, Complex.norm_real, Real.norm_eq_abs,
                norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_div, norm_neg, Complex.norm_I]
            have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
              have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
              rw [abs_of_nonneg (by positivity)] at h; exact h
            have hinv : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ (R / 3) * L := by
              have h1 : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (3 * (T : ℝ)) :=
                one_div_le_one_div_of_le (by positivity) hden
              have h2 : 1 / (3 * (T : ℝ)) ≤ R / 3 := by
                rw [show 1 / (3 * (T : ℝ)) = (1 / (T : ℝ)) / 3 by ring]
                exact div_le_div_of_nonneg_right hR_lo (by norm_num)
              nlinarith
            have hwj := norm_wFn_le hT (hZ_rad j)
            have hnorm_le : |X j - Y j| * ((r : ℝ) * ‖wFn T (Z θ j)‖ ^ (r - 1) *
                (1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖)) ≤
                h * (r : ℝ) * L * (R / 3) ^ r := by
              have hp1 : ‖wFn T (Z θ j)‖ ^ (r - 1) ≤ (R / 3) ^ (r - 1) :=
                pow_le_pow_left₀ (norm_nonneg _) hwj (r - 1)
              have hp2 : ‖wFn T (Z θ j)‖ ^ (r - 1) * (1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖) ≤
                  (R / 3) ^ (r - 1) * ((R / 3) * L) :=
                mul_le_mul hp1 hinv (by positivity) (by positivity)
              have hpow_r : (R / 3) ^ (r - 1) * (R / 3) = (R / 3) ^ r := by
                conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
              have hp3 : (r : ℝ) * (‖wFn T (Z θ j)‖ ^ (r - 1) *
                  (1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖)) ≤ (r : ℝ) * L * (R / 3) ^ r := by
                have := mul_le_mul_of_nonneg_left hp2 (Nat.cast_nonneg r)
                have hrew : (r : ℝ) * ((R / 3) ^ (r - 1) * ((R / 3) * L)) =
                    (r : ℝ) * L * (R / 3) ^ r := by rw [← hpow_r]; ring
                linarith
              have hmul := mul_le_mul (hXY j) hp3 (by positivity) hh.le
              linarith [show |X j - Y j| * ((r : ℝ) * ‖wFn T (Z θ j)‖ ^ (r - 1) *
                (1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖)) =
                |X j - Y j| * ((r : ℝ) * (‖wFn T (Z θ j)‖ ^ (r - 1) *
                (1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖))) by ring]
            have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
            have hrw : (h * (r : ℝ) * L * (R / 3) ^ r) ^ 2 =
                h ^ 2 * (r : ℝ) ^ 2 * L ^ 2 * (R / 3) ^ (2 * r) := by
              rw [mul_pow, mul_pow, mul_pow, ← pow_mul, mul_comm r 2]
            linarith
        _ = (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * L ^ 2 * (R / 3) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hc2_bd : (∑ j : Fin n, ‖c2 θ j‖ ^ 2) ≤ (n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r) := by
      calc
        (∑ j : Fin n, ‖c2 θ j‖ ^ 2) ≤ ∑ _j : Fin n, h ^ 2 * (R / 3) ^ (2 * r) := by
          refine Finset.sum_le_sum fun j _ => ?_
          dsimp only [c2]
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
              mul_one, norm_E, mul_one, norm_pow, mul_pow, ← pow_mul, mul_comm r 2]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hXY j) 2)
            (pow_le_pow_left₀ (norm_nonneg _) (norm_wFn_le hT (hZ_rad j)) (2 * r))
            (by positivity) (by positivity)
        _ = (n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have h1 := mul_le_mul_of_nonneg_left hc1_bd (by positivity : 0 ≤ 192 * (30 * L))
    have h2 := mul_le_mul_of_nonneg_left hc2_bd (by positivity : 0 ≤ 192 * (30 * L))
    have hcomb1 : 2 * (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖∑ j : Fin n, c1 θ j * E (Z θ j * Real.log u)‖ ^ 2) ≤
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * (R / 3) ^ (2 * r) := by
      linarith [show 2 * (192 * (30 * L) * ((n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * L ^ 2 * (R / 3) ^ (2 * r))) =
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * (R / 3) ^ (2 * r) by ring]
    have hcomb2 : 2 * (9 * L ^ 2) * (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ‖∑ j : Fin n, c2 θ j * E (Z θ j * Real.log u)‖ ^ 2) ≤
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * 9 * (R / 3) ^ (2 * r) := by
      have hm := mul_le_mul_of_nonneg_left (hfe2.trans h2) (by positivity : 0 ≤ 2 * (9 * L ^ 2))
      linarith [show 2 * (9 * L ^ 2) * (192 * (30 * L) * ((n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r))) =
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * 9 * (R / 3) ^ (2 * r) by ring]
    have hsq_le : (r : ℝ) ^ 2 + 9 ≤ ((r : ℝ) + 3) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
    have hfinal : 11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * (R / 3) ^ (2 * r) +
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * 9 * (R / 3) ^ (2 * r) ≤
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r) := by
      have hm := mul_le_mul_of_nonneg_left hsq_le
        (by positivity : 0 ≤ 11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r))
      linarith [show 11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r) * ((r : ℝ) ^ 2 + 9) =
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (r : ℝ) ^ 2 * (R / 3) ^ (2 * r) +
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * 9 * (R / 3) ^ (2 * r) by ring,
        show 11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (R / 3) ^ (2 * r) * ((r : ℝ) + 3) ^ 2 =
        11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r) by ring]
    linarith
  -- Integrate hθ_bd over θ ∈ [0, 1]
  have hint_θ : IntervalIntegrable (fun θ => ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2) volume 0 1 := by
    have hint2 : Integrable (Function.uncurry fun u θ : ℝ => ‖F θ u‖ ^ 2)
        ((volume.restrict (Set.Ioc (1 / 8 : ℝ) (7 / 8))).prod (volume.restrict (Set.Ioc 0 1))) := by
      rw [Measure.prod_restrict]
      exact (hF_cont2.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have h1 := hint2.integral_prod_right
    have h2 : IntegrableOn (fun θ => ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2) (Set.Ioc 0 1) volume := by
      simpa only [IntegrableOn, intervalIntegral.integral_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8),
        Function.uncurry_apply_pair] using h1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr h2
  have hstep2 : (∫ θ in (0 : ℝ)..1, ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖F θ u‖ ^ 2) ≤
      11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r) := by
    have hm := intervalIntegral.integral_mono_on (by norm_num) hint_θ
      intervalIntegrable_const hθ_bd
    simpa using hm
  exact hstep1.trans hstep2

/-! ### Unified geometric series bound for K_mid (m_start = 0 or 1) -/

def midTerm (T m : ℕ) {n : ℕ} (X : Fin n → ℝ) : ℂ :=
  (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
    ∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℂ) *
      ∫ u in (1 / 8 : ℝ)..(7 / 8),
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)

lemma midTerm_diff_bound {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {R h : ℝ}
    (hR_lo : 1 / (T : ℝ) ≤ R) (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hX_rad : ∀ j, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hY_rad : ∀ j, |Y j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun k => X k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hY_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hXY : ∀ j, |X j - Y j| ≤ h)
    (m : ℕ) :
    ‖midTerm T m X - midTerm T m Y‖ ≤
      7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hRnn : 0 ≤ R := le_trans (by positivity) hR_lo
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  set L := Real.log (T : ℝ)
  unfold midTerm
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_div, norm_one]
  have hden : 3 * (T : ℝ) ≤ ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ := by
    have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
    rw [abs_of_nonneg (by positivity)] at h; exact h
  have hinv_den : 1 / ‖(1 : ℂ) + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I‖ ≤ 1 / (3 * (T : ℝ)) :=
    one_div_le_one_div_of_le (by positivity) hden
  have hS_cont : ∀ (k : ℕ) (W : Fin n → ℝ), ContinuousOn (S_r T k W) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
    intro k W
    have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
      Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
    refine continuousOn_finset_sum' Finset.univ fun j _ => continuousOn_const.mul ?_
    unfold E
    exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog))))
  have hS_cont_rev : ∀ (k : ℕ) (W : Fin n → ℝ),
      ContinuousOn (fun u => S_r T k W (1 - u)) (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
    intro k W
    exact (hS_cont k W).comp (continuous_const.sub continuous_id).continuousOn
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hwt_cont : ContinuousOn (fun u : ℝ => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ))
      (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
    refine Complex.continuous_ofReal.comp_continuousOn (continuous_χ.continuousOn.div ?_ ?_)
    · exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
    · intro u hu
      exact (Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))).ne'
  have hwt_bd : ∀ u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8), |χ u / Real.sqrt (u * (1 - u))| ≤ 4 := by
    intro u hu
    have hpos : 0 < Real.sqrt (u * (1 - u)) := Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))
    have hge : 1 / 4 ≤ Real.sqrt (u * (1 - u)) := by
      rw [Real.le_sqrt (by norm_num) (by nlinarith [hu.1, hu.2])]
      nlinarith [hu.1, hu.2]
    rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds u).1, div_le_iff₀ hpos]
    linarith [(χ_bounds u).2]
  have hsub_rev : ∀ (k : ℕ) (f : ℝ → ℝ),
      (∫ u in (1 / 8 : ℝ)..(7 / 8), f (1 - u)) = ∫ u in (1 / 8 : ℝ)..(7 / 8), f u := by
    intro _ f
    have h := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := 1 / 8) (b := 7 / 8)
    have h1 : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
    have h2 : (1 : ℝ) - 1 / 8 = 7 / 8 := by norm_num
    rw [h1, h2] at h
    exact h
  have hterm_le : ∀ r ∈ Finset.range (m + 1),
      ‖(Nat.choose m r : ℂ) * (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)) -
        (Nat.choose m r : ℂ) * (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u))‖ ≤
      (Nat.choose m r : ℝ) * (20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (R / 3) ^ m) := by
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← mul_sub, norm_mul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hintX : IntervalIntegrable (fun u =>
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u))
        volume (1 / 8) (7 / 8) :=
      ((hwt_cont.mul (hS_cont r X)).mul (hS_cont_rev (m - r) X)).intervalIntegrable_of_Icc (by norm_num)
    have hintY : IntervalIntegrable (fun u =>
        ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u))
        volume (1 / 8) (7 / 8) :=
      ((hwt_cont.mul (hS_cont r Y)).mul (hS_cont_rev (m - r) Y)).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hintX hintY]
    have hnorm_int : ‖∫ u in (1 / 8 : ℝ)..(7 / 8),
          (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u) -
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u))‖ ≤
        4 * (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u)‖) +
        4 * (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u) - S_r T (m - r) Y (1 - u)‖) := by
      have hint_A : IntervalIntegrable (fun u =>
          4 * (‖S_r T r X u - S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u)‖)) volume (1 / 8) (7 / 8) :=
        ((((((hS_cont r X).sub (hS_cont r Y)).norm).mul
          ((hS_cont_rev (m - r) X).norm)).const_mul 4).intervalIntegrable_of_Icc (by norm_num))
      have hint_B : IntervalIntegrable (fun u =>
          4 * (‖S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u) - S_r T (m - r) Y (1 - u)‖)) volume (1 / 8) (7 / 8) :=
        ((((((hS_cont r Y).norm).mul
          (((hS_cont_rev (m - r) X).sub (hS_cont_rev (m - r) Y)).norm)).const_mul 4).intervalIntegrable_of_Icc
          (by norm_num)))
      refine (intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)
        (Filter.Eventually.of_forall fun u hu => by
          have huI : u ∈ Set.Icc (1 / 8 : ℝ) (7 / 8) := ⟨hu.1.le, hu.2⟩
          have hrew : ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u) -
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u) =
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                ((S_r T r X u - S_r T r Y u) * S_r T (m - r) X (1 - u) +
                  S_r T r Y u * (S_r T (m - r) X (1 - u) - S_r T (m - r) Y (1 - u))) := by ring
          rw [hrew, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have htri := norm_add_le ((S_r T r X u - S_r T r Y u) * S_r T (m - r) X (1 - u))
              (S_r T r Y u * (S_r T (m - r) X (1 - u) - S_r T (m - r) Y (1 - u)))
          rw [norm_mul, norm_mul] at htri
          have hm := mul_le_mul (hwt_bd u huI) htri (norm_nonneg _) (by norm_num)
          linarith) (hint_A.add hint_B)).trans_eq ?_
      rw [intervalIntegral.integral_add hint_A hint_B, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    -- Apply Cauchy-Schwarz to both integrals!
    have hA_cs : (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u)‖) ≤
        5000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m := by
      have hcs := intervalIntegral_cauchy_schwarz (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)
        (((hS_cont r X).sub (hS_cont r Y)).norm) ((hS_cont_rev (m - r) X).norm)
      simp only [Pi.sub_apply] at hcs
      rw [hsub_rev (m - r) (fun u => ‖S_r T (m - r) X u‖ ^ 2)] at hcs
      have hb1 := S_r_diff_l2_bound hT hR_lo hh hhL hX_rad hY_rad hY_den hXY r
      have hb2 := S_r_l2_bound hT hRnn hX_rad hX_den (m - r)
      have hnn1 : 0 ≤ ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hnn2 : 0 ≤ ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T (m - r) X u‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hprod := mul_le_mul hb1 hb2 hnn2 (by positivity)
      have hpow_comb : (R / 3) ^ (2 * r) * (R / 3) ^ (2 * (m - r)) = ((R / 3) ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul, mul_comm m 2]
        congr 1; omega
      have hrhs_eq : (11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r)) *
          (1920 * L * (n : ℝ) * (R / 3) ^ (2 * (m - r))) ≤
          (5000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by
        have h1 : (11520 * L ^ 3 * (n : ℝ) * h ^ 2 * ((r : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * r)) *
            (1920 * L * (n : ℝ) * (R / 3) ^ (2 * (m - r))) =
            22118400 * ((n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by
          have : ((n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 =
              (n : ℝ) ^ 2 * h ^ 2 * L ^ 4 * ((r : ℝ) + 3) ^ 2 * ((R / 3) ^ m) ^ 2 := by ring
          rw [this, ← hpow_comb]; ring
        rw [h1]
        have h2 : (5000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 =
            25000000 * ((n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by ring
        rw [h2]
        nlinarith [sq_nonneg ((n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m)]
      have hsq : (∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T r X u - S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u)‖) ^ 2 ≤
          (5000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) ^ 2 := le_trans hcs (hprod.trans hrhs_eq)
      exact le_of_sq_le_sq hsq (by positivity)
    have hB_cs : (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ‖S_r T r Y u‖ * ‖S_r T (m - r) X (1 - u) - S_r T (m - r) Y (1 - u)‖) ≤
        5000 * (n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m := by
      have hcs := intervalIntegral_cauchy_schwarz (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)
        ((hS_cont r Y).norm) (((hS_cont_rev (m - r) X).sub (hS_cont_rev (m - r) Y)).norm)
      simp only [Pi.sub_apply] at hcs
      rw [hsub_rev (m - r) (fun u => ‖S_r T (m - r) X u - S_r T (m - r) Y u‖ ^ 2)] at hcs
      have hb1 := S_r_l2_bound hT hRnn hY_rad hY_den r
      have hb2 := S_r_diff_l2_bound hT hR_lo hh hhL hX_rad hY_rad hY_den hXY (m - r)
      have hnn2 : 0 ≤ ∫ u in (1 / 8 : ℝ)..(7 / 8), ‖S_r T (m - r) X u - S_r T (m - r) Y u‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
      have hprod := mul_le_mul hb1 hb2 hnn2 (by positivity)
      have hpow_comb : (R / 3) ^ (2 * r) * (R / 3) ^ (2 * (m - r)) = ((R / 3) ^ m) ^ 2 := by
        rw [← pow_add, ← pow_mul, mul_comm m 2]
        congr 1; omega
      have hrhs_eq : (1920 * L * (n : ℝ) * (R / 3) ^ (2 * r)) *
          (11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (((m - r : ℕ) : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * (m - r))) ≤
          (5000 * (n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by
        have h1 : (1920 * L * (n : ℝ) * (R / 3) ^ (2 * r)) *
            (11520 * L ^ 3 * (n : ℝ) * h ^ 2 * (((m - r : ℕ) : ℝ) + 3) ^ 2 * (R / 3) ^ (2 * (m - r))) =
            22118400 * ((n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by
          have : ((n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) ^ 2 =
              (n : ℝ) ^ 2 * h ^ 2 * L ^ 4 * (((m - r : ℕ) : ℝ) + 3) ^ 2 * ((R / 3) ^ m) ^ 2 := by ring
          rw [this, ← hpow_comb]; ring
        rw [h1]
        have h2 : (5000 * (n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) ^ 2 =
            25000000 * ((n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) ^ 2 := by ring
        rw [h2]
        nlinarith [sq_nonneg ((n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m)]
      have hsq := le_trans hcs (hprod.trans hrhs_eq)
      exact le_of_sq_le_sq hsq (by positivity)
    have hrm_cast : (r : ℝ) + ((m - r : ℕ) : ℝ) = (m : ℝ) := by
      rw [Nat.cast_sub hrm]; ring
    calc
      ‖∫ u in (1 / 8 : ℝ)..(7 / 8),
          (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u) -
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u))‖
        ≤ 4 * (5000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + 3) * (R / 3) ^ m) +
          4 * (5000 * (n : ℝ) * h * L ^ 2 * (((m - r : ℕ) : ℝ) + 3) * (R / 3) ^ m) := by linarith
      _ = 20000 * (n : ℝ) * h * L ^ 2 * ((r : ℝ) + ((m - r : ℕ) : ℝ) + 6) * (R / 3) ^ m := by ring
      _ = 20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (R / 3) ^ m := by rw [hrm_cast]
  have hsum_bd : ‖∑ r ∈ Finset.range (m + 1),
      ((Nat.choose m r : ℂ) * (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r X u * S_r T (m - r) X (1 - u)) -
        (Nat.choose m r : ℂ) * (∫ u in (1 / 8 : ℝ)..(7 / 8),
          ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) * S_r T r Y u * S_r T (m - r) Y (1 - u)))‖ ≤
      20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm_le).trans ?_)
    rw [← Finset.sum_mul]
    have hch : (∑ r ∈ Finset.range (m + 1), (Nat.choose m r : ℝ)) = (2 : ℝ) ^ m := by
      exact_mod_cast Nat.sum_range_choose m
    rw [hch]
    have hpow : (2 : ℝ) ^ m * (R / 3) ^ m = (2 * R / 3) ^ m := by
      rw [← mul_pow]; congr 1; ring
    have heq2 : (2 : ℝ) ^ m * (20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (R / 3) ^ m) =
        20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m := by
      rw [← hpow]; ring
    linarith
  have hmul := mul_le_mul hinv_den hsum_bd (norm_nonneg _) (by positivity)
  have hconst : 1 / (3 * (T : ℝ)) * (20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m) ≤
      7000 * ((n : ℝ) / (T : ℝ)) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m := by
    have hnn : 0 ≤ ((n : ℝ) / (T : ℝ)) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m := by positivity
    linarith [show 1 / (3 * (T : ℝ)) * (20000 * (n : ℝ) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m) =
      (20000 / 3) * (((n : ℝ) / (T : ℝ)) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m) by ring,
      show 7000 * ((n : ℝ) / (T : ℝ)) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m =
      7000 * (((n : ℝ) / (T : ℝ)) * h * L ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m) by ring]
  exact hmul.trans hconst

lemma sum_K_mid_eq_tendsto {T n : ℕ} (hT : 100 ≤ T) {X : Fin n → ℝ}
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T)) :
    Filter.Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M, midTerm T m X)
      Filter.atTop (nhds (∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j))) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hgeom : ∀ (y v : ℝ), y ∈ Set.Ico (T : ℝ) (2 * T) → v ∈ Set.Ico (T : ℝ) (2 * T) →
      ∀ M : ℕ,
        (1 : ℂ) / (1 + ((y + v : ℝ) : ℂ) * Complex.I) -
          (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
            ∑ m ∈ Finset.range M, (wFn T y + wFn T v) ^ m =
        (1 / (1 + ((y + v : ℝ) : ℂ) * Complex.I)) * (wFn T y + wFn T v) ^ M := by
    intro y v hy hv M
    set D0 : ℂ := 1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I
    set D : ℂ := 1 + ((y + v : ℝ) : ℂ) * Complex.I
    set z : ℂ := wFn T y + wFn T v
    have hD0_ne : D0 ≠ 0 := by
      intro h0
      have h := norm_one_add_mul_I_ge (3 * (T : ℝ))
      change |3 * (T : ℝ)| ≤ ‖D0‖ at h
      rw [h0, norm_zero] at h
      have : 0 < |3 * (T : ℝ)| := abs_pos.mpr (by positivity)
      linarith
    have hD_ne : D ≠ 0 := by
      intro h0
      have h := norm_one_add_mul_I_ge (y + v)
      change |y + v| ≤ ‖D‖ at h
      rw [h0, norm_zero] at h
      have : 0 < |y + v| := abs_pos.mpr (by linarith [hy.1, hv.1])
      linarith
    have h1mz : 1 - z = D / D0 := by
      rw [eq_div_iff hD0_ne]
      dsimp only [z, D, D0, wFn]
      rw [sub_mul, one_mul, add_mul, div_mul_cancel₀ _ hD0_ne, div_mul_cancel₀ _ hD0_ne]
      push_cast; ring
    have h1mz_ne : 1 - z ≠ 0 := by rw [h1mz]; exact div_ne_zero hD_ne hD0_ne
    have hgs : (1 - z) * ∑ m ∈ Finset.range M, z ^ m = 1 - z ^ M := by
      have h := geom_sum_mul z M
      linear_combination -h
    have hinv : 1 / D = (1 / D0) / (1 - z) := by
      rw [h1mz]; field_simp [hD_ne, hD0_ne]
    rw [hinv]
    field_simp [hD0_ne, h1mz_ne]
    linear_combination -hgs
  have hM_eq : ∀ M : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) - (∑ m ∈ Finset.range M, midTerm T m X) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((1 / (1 + ((X i + X j : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
    intro M
    have hmid_exp : ∀ m : ℕ, midTerm T m X =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      intro m
      unfold midTerm S_r
      have hcont_wt : ContinuousOn (fun u : ℝ => ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        refine Complex.continuous_ofReal.comp_continuousOn (continuous_χ.continuousOn.div ?_ ?_)
        · exact (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))).continuousOn
        · intro u hu; exact (Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))).ne'
      have hcont_E : ∀ (a : ℝ), ContinuousOn (fun u : ℝ => E (a * (3 * Real.log (T : ℝ) + Real.log u)))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        intro a
        have hlog : ContinuousOn Real.log (Set.Icc (1 / 8 : ℝ) (7 / 8)) :=
          Real.continuousOn_log.mono fun u hu => ne_of_gt (by linarith [hu.1])
        unfold E
        exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add hlog))))
      have hcont_Erev : ∀ (a : ℝ), ContinuousOn (fun u : ℝ => E (a * (3 * Real.log (T : ℝ) + Real.log (1 - u))))
          (Set.Icc (1 / 8 : ℝ) (7 / 8)) := by
        intro a
        exact (hcont_E a).comp (continuous_const.sub continuous_id).continuousOn
          fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hterm_int : ∀ r : ℕ,
          (∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              (∑ i : Fin n, (wFn T (X i)) ^ r * E (X i * (3 * Real.log (T : ℝ) + Real.log u))) *
              (∑ j : Fin n, (wFn T (X j)) ^ (m - r) * E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))))) =
          ∑ i : Fin n, ∑ j : Fin n, (wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
        intro r
        have hrew : ∀ u : ℝ,
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              (∑ i : Fin n, (wFn T (X i)) ^ r * E (X i * (3 * Real.log (T : ℝ) + Real.log u))) *
              (∑ j : Fin n, (wFn T (X j)) ^ (m - r) * E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) =
            ∑ i : Fin n, ∑ j : Fin n,
              ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r)) *
                (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                  E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                  E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) := by
          intro u
          conv_lhs => arg 1; rw [Finset.mul_sum]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hrew]
        have hint_ij : ∀ i j : Fin n,
            IntervalIntegrable (fun u => ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r)) *
              (((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))))
              volume (1 / 8) (7 / 8) := fun i j =>
          (continuousOn_const.mul ((hcont_wt.mul (hcont_E (X i))).mul (hcont_Erev (X j)))).intervalIntegrable_of_Icc
            (by norm_num)
        rw [integral_finset_sum' Finset.univ fun i _ =>
          intervalIntegrable_finset_sum' Finset.univ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum' Finset.univ fun j _ => hint_ij i j]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact intervalIntegral.integral_const_mul _ _
      simp_rw [hterm_int]
      rw [Finset.mul_sum]
      calc
        (∑ r ∈ Finset.range (m + 1),
            1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I) *
              ((Nat.choose m r : ℂ) * ∑ i : Fin n, ∑ j : Fin n,
                (wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) *
                  ∫ u in (1 / 8 : ℝ)..(7 / 8),
                    ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                      E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                      E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))))
          = ∑ r ∈ Finset.range (m + 1), ∑ i : Fin n, ∑ j : Fin n,
              (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
                ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) * (Nat.choose m r : ℂ)) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.range (m + 1),
              (1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
                ((wFn T (X i)) ^ r * (wFn T (X j)) ^ (m - r) * (Nat.choose m r : ℂ)) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
                ∫ u in (1 / 8 : ℝ)..(7 / 8),
                  ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                    E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                    E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum, add_pow]
    simp_rw [hmid_exp]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    have hswap2 : (∑ i : Fin n, ∑ m ∈ Finset.range M, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))) =
        ∑ i : Fin n, ∑ j : Fin n,
          ((1 / (1 + ((3 * (T : ℝ) : ℝ) : ℂ) * Complex.I)) *
            ∑ m ∈ Finset.range M, (wFn T (X i) + wFn T (X j)) ^ m) *
            ∫ u in (1 / 8 : ℝ)..(7 / 8),
              ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
                E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
                E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hswap2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold K_mid
    rw [← sub_mul, hgeom (X i) (X j) (hX_mem i) (hX_mem j) M]
  -- Bound the remainder norm by C * (1/3)^M -> 0
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrem_bd : ∀ M : ℕ,
      ‖(∑ m ∈ Finset.range M, midTerm T m X) - ∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)‖ ≤
      ((n : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M) := by
    intro M
    rw [norm_sub_rev, hM_eq M]
    have hpt_ij : ∀ i j : Fin n,
        ‖((1 / (1 + ((X i + X j : ℝ) : ℂ) * Complex.I)) * (wFn T (X i) + wFn T (X j)) ^ M) *
          ∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))‖ ≤ 4 * (1 / 3 : ℝ) ^ M := by
      intro i j
      rw [norm_mul, norm_mul, norm_div, norm_one, norm_pow]
      have hden : (1 : ℝ) ≤ ‖(1 : ℂ) + ((X i + X j : ℝ) : ℂ) * Complex.I‖ := by
        have h := norm_one_add_mul_I_ge (X i + X j)
        rw [abs_of_nonneg (by linarith [(hX_mem i).1, (hX_mem j).1])] at h
        have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
        linarith [(hX_mem i).1, (hX_mem j).1]
      have hinv1 : 1 / ‖(1 : ℂ) + ((X i + X j : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
        rw [div_le_one (by linarith)]; exact hden
      have hw_sum : ‖wFn T (X i) + wFn T (X j)‖ ≤ 1 / 3 := by
        have hi : |X i - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          rw [abs_le]; constructor <;> linarith [(hX_mem i).1, (hX_mem i).2]
        have hj : |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := by
          rw [abs_le]; constructor <;> linarith [(hX_mem j).1, (hX_mem j).2]
        have h1 := norm_wFn_le hT hi
        have h2 := norm_wFn_le hT hj
        linarith [norm_add_le (wFn T (X i)) (wFn T (X j))]
      have hint_bd : ‖∫ u in (1 / 8 : ℝ)..(7 / 8),
            ((χ u / Real.sqrt (u * (1 - u)) : ℝ) : ℂ) *
              E (X i * (3 * Real.log (T : ℝ) + Real.log u)) *
              E (X j * (3 * Real.log (T : ℝ) + Real.log (1 - u)))‖ ≤ 4 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4) (fun u hu => by
          rw [Set.uIoc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at hu
          rw [norm_mul, norm_mul, norm_E, norm_E, mul_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
          have hpos : 0 < Real.sqrt (u * (1 - u)) :=
            Real.sqrt_pos.mpr (mul_pos (by linarith [hu.1]) (by linarith [hu.2]))
          have hge : 1 / 4 ≤ Real.sqrt (u * (1 - u)) := by
            rw [Real.le_sqrt (by norm_num) (by nlinarith [hu.1, hu.2])]; nlinarith [hu.1, hu.2]
          rw [abs_div, abs_of_pos hpos, abs_of_nonneg (χ_bounds u).1, div_le_iff₀ hpos]
          linarith [(χ_bounds u).2])).trans ?_
        have : |(7 / 8 : ℝ) - 1 / 8| ≤ 1 := by norm_num
        nlinarith
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hw_sum M
      have hm1 := mul_le_mul hinv1 hpow (by positivity) (by norm_num)
      rw [one_mul] at hm1
      have hm2 := mul_le_mul hm1 hint_bd (norm_nonneg _) (by positivity)
      linarith [show (1 / 3 : ℝ) ^ M * 4 = 4 * (1 / 3 : ℝ) ^ M by ring]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => hpt_ij i j)).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [show (n : ℝ) * ((n : ℝ) * (4 * (1 / 3 : ℝ) ^ M)) = ((n : ℝ) ^ 2 * 4) * (1 / 3 : ℝ) ^ M by ring]
  have hzero : Filter.Tendsto (fun M : ℕ => ((n : ℝ) ^ 2 * 4) * ((1 / 3 : ℝ) ^ M)) Filter.atTop (nhds 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
    simpa using h1.const_mul ((n : ℝ) ^ 2 * 4)
  exact squeeze_zero (fun _ => norm_nonneg _) hrem_bd hzero

lemma sum_m_plus_6_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 3) (M : ℕ) :
    (∑ m ∈ Finset.range M, ((m : ℝ) + 6) * q ^ m) ≤ 15 := by
  have hle : ∀ m : ℕ, ((m : ℝ) + 6) * q ^ m ≤ ((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m := fun m =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq1 m) (by positivity)
  refine (Finset.sum_le_sum fun m _ => hle m).trans ?_
  have hind : ∀ K : ℕ, (∑ m ∈ Finset.range K, ((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m) ≤
      (39 / 4 : ℝ) - (3 / 2 * (K : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hpow : (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k * (1 / 3) := pow_succ (1 / 3 : ℝ) k
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [hpow, hcast]
      have hid : ((39 / 4 : ℝ) - (3 / 2 * (k : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ k) + ((k : ℝ) + 6) * (1 / 3 : ℝ) ^ k =
          (39 / 4 : ℝ) - (3 / 2 * ((k : ℝ) + 1) + 39 / 4) * ((1 / 3 : ℝ) ^ k * (1 / 3)) := by ring
      linarith
  have h := hind M
  have hnn : 0 ≤ (3 / 2 * (M : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ M := by positivity
  linarith

lemma sum_m_ge1_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 3) (M : ℕ) :
    (∑ m ∈ Finset.Ico 1 M, ((m : ℝ) + 6) * q ^ m) ≤ 15 * q := by
  by_cases hM : M ≤ 1
  · have hemp : Finset.Ico 1 M = ∅ := by ext x; simp; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hbij : (∑ m ∈ Finset.Ico 1 M, ((m : ℝ) + 6) * q ^ m) =
        q * ∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 7) * q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico, Finset.mem_range] at hm ⊢; omega
      · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
      · intro k hk; simp only [Finset.mem_range] at hk
        exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hcast : ((m - 1 : ℕ) : ℝ) + 7 = (m : ℝ) + 6 := by rw [Nat.cast_sub hm1]; push_cast; ring
        have hpm : q ^ m = q ^ (m - 1) * q := by rw [← pow_succ]; congr 1; omega
        rw [hcast, hpm]; ring
    rw [hbij, mul_comm 15 q]
    refine mul_le_mul_of_nonneg_left ?_ hq0
    have h7 : ∀ k : ℕ, ((k : ℝ) + 7) * q ^ k ≤ ((k : ℝ) + 7) * (1 / 3 : ℝ) ^ k := fun k =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq1 k) (by positivity)
    refine (Finset.sum_le_sum fun k _ => h7 k).trans ?_
    have hsplit : (∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 7) * (1 / 3 : ℝ) ^ k) =
        (∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 6) * (1 / 3 : ℝ) ^ k) +
        (∑ k ∈ Finset.range (M - 1), (1 / 3 : ℝ) ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have h2 : (∑ k ∈ Finset.range (M - 1), (1 / 3 : ℝ) ^ k) ≤ 3 / 2 := by
      have hgs := geom_sum_eq (by norm_num : (1 / 3 : ℝ) ≠ 1) (M - 1)
      rw [hgs]
      have hdiv : ((1 / 3 : ℝ) ^ (M - 1) - 1) / (1 / 3 - 1) = (3 / 2) * (1 - (1 / 3 : ℝ) ^ (M - 1)) := by ring
      have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ (M - 1) := by positivity
      linarith
    have h1_tight : (∑ k ∈ Finset.range (M - 1), ((k : ℝ) + 6) * (1 / 3 : ℝ) ^ k) ≤ 39 / 4 := by
      have hind : ∀ K : ℕ, (∑ m ∈ Finset.range K, ((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m) ≤
          (39 / 4 : ℝ) - (3 / 2 * (K : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ K := by
        intro K
        induction K with
        | zero => norm_num
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have hpow : (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k * (1 / 3) := pow_succ (1 / 3 : ℝ) k
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hpow, hcast]
          have hid : ((39 / 4 : ℝ) - (3 / 2 * (k : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ k) + ((k : ℝ) + 6) * (1 / 3 : ℝ) ^ k =
              (39 / 4 : ℝ) - (3 / 2 * ((k : ℝ) + 1) + 39 / 4) * ((1 / 3 : ℝ) ^ k * (1 / 3)) := by ring
          linarith
      have hnn : 0 ≤ (3 / 2 * ((M - 1 : ℕ) : ℝ) + 39 / 4) * (1 / 3 : ℝ) ^ (M - 1) := by positivity
      linarith [hind (M - 1)]
    linarith

lemma sum_K_mid_diff_le {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T))
    (hY_mem : ∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun k => X k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hY_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hXY : ∀ j, |X j - Y j| ≤ h) :
    ‖(∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) -
      (∑ i : Fin n, ∑ j : Fin n, K_mid T (Y i) (Y j))‖ ≤
      1050000 * h * Real.log (T : ℝ) ^ 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hRlo : 1 / (T : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hTpos (by norm_num)]
    have : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  have hX_rad : ∀ j, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := fun j => by
    rw [abs_le]; constructor <;> linarith [(hX_mem j).1, (hX_mem j).2]
  have hY_rad : ∀ j, |Y j - (3 / 2 : ℝ) * (T : ℝ)| ≤ (1 / 2 : ℝ) * (T : ℝ) := fun j => by
    rw [abs_le]; constructor <;> linarith [(hY_mem j).1, (hY_mem j).2]
  have hn : (n : ℝ) / (T : ℝ) ≤ 10 * Real.log (T : ℝ) := by
    rw [div_le_iff₀ hTpos]
    linarith [good_card_le hX_mem hX_den]
  have htend := (sum_K_mid_eq_tendsto hT hX_mem).sub (sum_K_mid_eq_tendsto hT hY_mem)
  refine le_of_tendsto htend.norm (Filter.Eventually.of_forall fun M => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : (∑ m ∈ Finset.range M, ‖midTerm T m X - midTerm T m Y‖) ≤
      (7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2) *
        ∑ m ∈ Finset.range M, ((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hbd := midTerm_diff_bound hT hRlo hh hhL hX_rad hY_rad hX_den hY_den hXY m
    rw [show 2 * (1 / 2 : ℝ) / 3 = 1 / 3 by norm_num] at hbd
    linarith [show 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * (((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m) =
      7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * ((m : ℝ) + 6) * (1 / 3 : ℝ) ^ m by ring]
  have h2 := sum_m_plus_6_geom_le (by norm_num : (0 : ℝ) ≤ 1 / 3) le_rfl M
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2)
  have h4 := mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ 7000 * 15 * h * Real.log (T : ℝ) ^ 2)
  linarith [show 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * 15 =
    ((n : ℝ) / (T : ℝ)) * (7000 * 15 * h * Real.log (T : ℝ) ^ 2) by ring,
    show 10 * Real.log (T : ℝ) * (7000 * 15 * h * Real.log (T : ℝ) ^ 2) =
    1050000 * h * Real.log (T : ℝ) ^ 3 by ring]

lemma sum_K_mid_mge1_diff_le {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {R h : ℝ}
    (hR_lo : 1 / (T : ℝ) ≤ R) (hR_hi : R ≤ 1 / 2)
    (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T))
    (hY_mem : ∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_rad : ∀ j, |X j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hY_rad : ∀ j, |Y j - (3 / 2 : ℝ) * (T : ℝ)| ≤ R * (T : ℝ))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun k => X k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hY_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hXY : ∀ j, |X j - Y j| ≤ h)
    (hn : (n : ℝ) ≤ R * (T : ℝ) * Real.log (T : ℝ)) :
    ‖((∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) - midTerm T 0 X) -
      ((∑ i : Fin n, ∑ j : Fin n, K_mid T (Y i) (Y j)) - midTerm T 0 Y)‖ ≤
      70000 * R ^ 2 * h * Real.log (T : ℝ) ^ 3 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hRnn : 0 ≤ R := le_trans (by positivity) hR_lo
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have htend : Filter.Tendsto
      (fun M : ℕ => ((∑ m ∈ Finset.range M, midTerm T m X) - midTerm T 0 X) -
        ((∑ m ∈ Finset.range M, midTerm T m Y) - midTerm T 0 Y))
      Filter.atTop
      (nhds (((∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) - midTerm T 0 X) -
        ((∑ i : Fin n, ∑ j : Fin n, K_mid T (Y i) (Y j)) - midTerm T 0 Y))) :=
    ((sum_K_mid_eq_tendsto hT hX_mem).sub tendsto_const_nhds).sub
      ((sum_K_mid_eq_tendsto hT hY_mem).sub tendsto_const_nhds)
  refine le_of_tendsto htend.norm (Filter.eventually_atTop.mpr ⟨1, fun M hM => ?_⟩)
  have hsplit : ∀ (W : Fin n → ℝ), (∑ m ∈ Finset.range M, midTerm T m W) - midTerm T 0 W =
      ∑ m ∈ Finset.Ico 1 M, midTerm T m W := by
    intro W
    have hIco : Finset.range M = insert 0 (Finset.Ico 1 M) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hIco, Finset.sum_insert (by simp), add_sub_cancel_left]
  rw [hsplit X, hsplit Y, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h1 : (∑ m ∈ Finset.Ico 1 M, ‖midTerm T m X - midTerm T m Y‖) ≤
      (7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2) *
        ∑ m ∈ Finset.Ico 1 M, ((m : ℝ) + 6) * (2 * R / 3) ^ m := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hbd := midTerm_diff_bound hT hR_lo hh hhL hX_rad hY_rad hX_den hY_den hXY m
    linarith [show 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * (((m : ℝ) + 6) * (2 * R / 3) ^ m) =
      7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * ((m : ℝ) + 6) * (2 * R / 3) ^ m by ring]
  have h2 := sum_m_ge1_geom_le (by positivity : 0 ≤ 2 * R / 3) (by linarith : 2 * R / 3 ≤ 1 / 3) M
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2)
  have hn_div : (n : ℝ) / (T : ℝ) ≤ R * Real.log (T : ℝ) := by
    rw [div_le_iff₀ hTpos]; linarith
  have h4 := mul_le_mul_of_nonneg_right hn_div (by positivity : 0 ≤ 7000 * (15 * (2 * R / 3)) * h * Real.log (T : ℝ) ^ 2)
  linarith [show 7000 * ((n : ℝ) / (T : ℝ)) * h * Real.log (T : ℝ) ^ 2 * (15 * (2 * R / 3)) =
    ((n : ℝ) / (T : ℝ)) * (7000 * (15 * (2 * R / 3)) * h * Real.log (T : ℝ) ^ 2) by ring,
    show R * Real.log (T : ℝ) * (7000 * (15 * (2 * R / 3)) * h * Real.log (T : ℝ) ^ 2) =
    70000 * R ^ 2 * h * Real.log (T : ℝ) ^ 3 by ring]

lemma mbr04_upper {T n : ℕ} (hT : 100 ≤ T) {X Y : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (hhL : h ≤ 1 / Real.log (T : ℝ))
    (hX_mem : ∀ j, X j ∈ Set.Ico (T : ℝ) (2 * T))
    (hY_mem : ∀ j, Y j ∈ Set.Ico (T : ℝ) (2 * T))
    (hX_den : ∀ a : ℝ, ((Finset.univ.filter fun k => X k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hY_den : ∀ a : ℝ, ((Finset.univ.filter fun k => Y k ∈ Set.Ico a (a + 1)).card : ℝ) ≤ 10 * Real.log T)
    (hXY : ∀ j, |X j - Y j| ≤ h) :
    |G T n X - G T n Y| ≤ 4000000 * h * Real.log (T : ℝ) ^ 3 := by
  have hT_r : (100 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hLnn : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  unfold G
  rw [show 2 * (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (X i) (X j)).re -
      2 * (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (Y i) (Y j)).re =
      2 * ((∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (X i) (X j)) -
        (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (Y i) (Y j))).re by simp; ring]
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hre_le := Complex.abs_re_le_norm ((∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (X i) (X j)) -
    (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (Y i) (Y j)))
  have hsplit : (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (X i) (X j)) -
      (∑ i : Fin n, ∑ j : Fin n, K ((T : ℝ) ^ 3) (Y i) (Y j)) =
      (∑ i : Fin n, ∑ j : Fin n, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j))) +
      ((∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) -
        (∑ i : Fin n, ∑ j : Fin n, K_mid T (Y i) (Y j))) := by
    simp_rw [K_eq_tail_add_mid hT, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit] at hre_le
  rw [hsplit]
  have htail := sum_K_tail_diff_le hT hh.le hX_mem hX_den hY_mem hXY
  have hmid := sum_K_mid_diff_le hT hh hhL hX_mem hY_mem hX_den hY_den hXY
  have htail_100 : 70000000 * h * Real.log (T : ℝ) ^ 3 / (T : ℝ) ≤ 700000 * h * Real.log (T : ℝ) ^ 3 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (T : ℝ))]
    have hnn : 0 ≤ h * Real.log (T : ℝ) ^ 3 := by positivity
    nlinarith
  have htri := norm_add_le (∑ i : Fin n, ∑ j : Fin n, (K_tail T (X i) (X j) - K_tail T (Y i) (Y j)))
      ((∑ i : Fin n, ∑ j : Fin n, K_mid T (X i) (X j)) - (∑ i : Fin n, ∑ j : Fin n, K_mid T (Y i) (Y j)))
  have hnn : 0 ≤ h * Real.log (T : ℝ) ^ 3 := by positivity
  linarith

end

end Conjectures.TriangleLogSaving.Mbr04Proof


