import Mathlib
open MeasureTheory Filter
open scoped Topology
set_option maxHeartbeats 1400000 in
theorem Conjectures.Tfc.V2V1 : (by
    classical
    exact
      ∀ (n : ℕ) (α p : ℝ), 2 ≤ n → 0 < α → α < min 2 (n:ℝ) →
        1 + α/n < p → p < 2 →
        let X := EuclideanSpace ℝ (Fin n)
        let c := Real.Gamma (((n:ℝ)-α)/2) /
          (2^α * Real.pi^((n:ℝ)/2) * Real.Gamma (α/2))
        let A := fun f : X → ℝ => ∫ x, |f x| ^ 2
        let B := fun (q : ℝ) (f : X → ℝ) => ∫ x, |f x| ^ q
        let D := fun f : X → ℝ => ∫ x, ∫ y, c * ‖x-y‖ ^ (α-(n:ℝ)) * |f x| ^ p * |f y| ^ p
        let finiteEnergy := fun f : X → ℝ => MeasureTheory.Integrable
          (fun xy : X × X => c * ‖xy.1-xy.2‖ ^ (α-(n:ℝ)) * |f xy.1| ^ p * |f xy.2| ^ p)
          ((MeasureTheory.volume : MeasureTheory.Measure X).prod MeasureTheory.volume)
        let C := fun q f => A f / 2 + B q f / q
        let P := fun q f => n * C q f - (n + α) * D f / (2*p)
        let E := fun q f => C q f - D f / (2*p)
        ∀ (q : ℕ → ℝ) (z : X → ℝ), (∀ j, 2 ≤ q j) → Filter.Tendsto q Filter.atTop Filter.atTop →
          MeasureTheory.MemLp z 2 MeasureTheory.volume → (∀ᵐ x, |z x| ≤ 1) → 0 < A z →
          ((n:ℝ)/2) * A z = (n + α) * D z / (2*p) →
          (∀ s : ℝ, 0 < s → D (fun x => z (s⁻¹ • x)) = s ^ ((n:ℝ)+α) * D z) →
          let s := fun j => (1 + 2 * B (q j) z / (q j * A z)) ^ (1/α)
          let w := fun j (x : X) => z ((s j)⁻¹ • x)
          finiteEnergy z ∧ (∀ j, 0 < s j ∧ 0 < A (w j) ∧ (∀ᵐ x, |w j x| ≤ 1) ∧
            MeasureTheory.MemLp (w j) 2 MeasureTheory.volume ∧ MeasureTheory.MemLp (w j) (ENNReal.ofReal (q j)) MeasureTheory.volume ∧
            finiteEnergy (w j) ∧ P (q j) (w j) = 0) ∧
          Filter.Tendsto s Filter.atTop (nhds 1) ∧
          Filter.Tendsto (fun j => E (q j) (w j)) Filter.atTop (nhds (A z / 2 - D z / (2*p))) ∧
          (∀ (e : ℕ → ℝ) (e₀ : ℝ), (∀ j, e j ≤ E (q j) (w j)) →
            Filter.Tendsto e Filter.atTop (nhds e₀) → e₀ ≤ A z / 2 - D z / (2*p))) := by
  classical
  intro n α p hn hα hαn hp hp2 X c A B D finiteEnergy C P E q z hq hqt hz hb hA hbal hD s w
  have nn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have powerInt (f : X → ℝ) (hf : MemLp f 2 volume) (bound : ∀ᵐ x, |f x| ≤ 1)
      (u : ℝ) (hu : 2 ≤ u) : Integrable (fun x => |f x|^u) volume := by
    refine (hf.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)).mono' ((hf.aestronglyMeasurable.aemeasurable.abs.pow_const u).aestronglyMeasurable) ?_
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_eq_abs]
    simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (f x)) hx (by norm_num : (0:ℝ) ≤ 2) hu
  have powerMem (f : X → ℝ) (hf : MemLp f 2 volume) (bound : ∀ᵐ x, |f x| ≤ 1) (u : ℝ) (hu : 2 ≤ u) :
      MemLp f (ENNReal.ofReal u) volume := by
    apply (integrable_norm_rpow_iff hf.aestronglyMeasurable (by simp [show 0 < u by linarith]) ENNReal.ofReal_ne_top).mp
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (show 0 ≤ u by linarith)] using powerInt f hf bound u hu
  have hαlt := lt_of_lt_of_le hαn (min_le_right _ _)
  have hpp : 0 < p := by have := div_pos hα nn; linarith
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos Real.pi_pos _)) (Real.Gamma_pos_of_pos (by linarith)))
  have dne : D z ≠ 0 := by intro hz0; rw [hz0, mul_zero,zero_div] at hbal; exact (mul_pos (half_pos nn) hA).ne' hbal
  have energy (f : X → ℝ) (hf : MemLp f 2 volume) (bound : ∀ᵐ x, |f x| ≤ 1) (hnz : D f ≠ 0) : finiteEnergy f := by
    let e := α-(n:ℝ)
    let k := fun x : X => ‖x‖ ^ e
    let v := fun x => |f x| ^ p
    let F := fun xy : X × X => (c*v xy.1) * (k (xy.1-xy.2)*v xy.2)
    have hv : AEStronglyMeasurable v volume := (hf.aestronglyMeasurable.aemeasurable.abs.pow_const p).aestronglyMeasurable
    have hk : Measurable k := by dsimp [k]; fun_prop
    have vk x : 0 ≤ v x := Real.rpow_nonneg (abs_nonneg _) _
    have kk x : 0 ≤ k x := Real.rpow_nonneg (norm_nonneg _) _
    have hF : AEStronglyMeasurable F (volume.prod volume) :=
      (aestronglyMeasurable_const.mul hv.comp_fst).mul (((hk.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul hv.comp_snd)
    have fe x y : c*‖x-y‖^(α-(n:ℝ))*|f x|^p*|f y|^p = F (x,y) := by dsimp [F,k,e,v]; ring
    have hDnz : (∫ x, ∫ y, F (x,y)) ≠ 0 := by simpa only [D,fe] using hnz
    obtain ⟨x₀,h₀⟩ := exists_ne_zero_of_integral_ne_zero hDnz
    change (∫ y, (c*v x₀)*(k (x₀-y)*v y)) ≠ 0 at h₀
    rw [integral_const_mul] at h₀
    have refInt := Integrable.of_integral_ne_zero (right_ne_zero_of_mul h₀)
    have dimX : Module.finrank ℝ X = n := by simp [X]
    have loc : LocallyIntegrable k volume := by
      apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := (n:ℝ)-α) (by rw [dimX]; omega) (by rw [dimX]; linarith) _ hk.aestronglyMeasurable
      filter_upwards with x
      simp [Real.norm_eq_abs,abs_of_nonneg (kk x),k,e,neg_sub]
    dsimp only [finiteEnergy]
    simp_rw [fe]
    apply (integrable_prod_iff hF).mpr
    constructor
    · apply Filter.Eventually.of_forall
      intro x
      let R := 2*‖x₀-x‖+1
      let K := (1/2:ℝ)^e
      have kp : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
      have small : Integrable (fun y : X => if ‖x-y‖ < R then k (x-y) else 0) volume := by
        have l := (loc.integrableOn_isCompact (isCompact_closedBall (0:X) R)).mono_set Metric.ball_subset_closedBall
        simpa [Set.indicator,Metric.mem_ball,dist_zero_right] using (l.integrable_indicator Metric.isOpen_ball.measurableSet).comp_sub_left x
      apply Integrable.const_mul _ (c*v x)
      apply (small.add (refInt.const_mul K)).mono' (((hk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).mul hv)
      filter_upwards [bound] with y hy
      change ‖k (x-y)*v y‖ ≤ (if ‖x-y‖ < R then k (x-y) else 0) + K*(k (x₀-y)*v y)
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (kk _) (vk _))]
      by_cases h : ‖x-y‖ < R
      · rw [if_pos h]
        have hl := mul_le_of_le_one_right (kk (x-y)) (Real.rpow_le_one (abs_nonneg _) hy hpp.le)
        exact hl.trans (le_add_of_nonneg_right (mul_nonneg kp.le (mul_nonneg (kk _) (vk _))))
      · rw [if_neg h,zero_add,← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (vk _)
        have tri : ‖x₀-y‖ ≤ ‖x₀-x‖+‖x-y‖ := norm_sub_le_norm_sub_add_norm_sub ..
        have tri' : ‖x-y‖ ≤ ‖x-x₀‖+‖x₀-y‖ := norm_sub_le_norm_sub_add_norm_sub ..
        rw [norm_sub_rev x x₀] at tri'
        have hr := le_of_not_gt h
        dsimp [R] at hr
        have pos : 0 < (1/2:ℝ)*‖x₀-y‖ := by linarith [norm_nonneg (x₀-x)]
        dsimp only [k,K]
        rw [← Real.mul_rpow (by norm_num : 0 ≤ (1/2:ℝ)) (norm_nonneg _)]
        exact Real.rpow_le_rpow_of_nonpos pos (by linarith [norm_nonneg (x₀-x)]) (by dsimp [e]; linarith)
    · have hpos (x y : X) : 0 ≤ F (x,y) := mul_nonneg (mul_nonneg hc.le (vk _)) (mul_nonneg (kk _) (vk _))
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hpos _ _)] using Integrable.of_integral_ne_zero hDnz
  have i2 := hz.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have bnon j : 0 ≤ B (q j) z := integral_nonneg (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  have bmax j : B (q j) z ≤ A z := by
    apply integral_mono_ae (powerInt z hz hb _ (hq j)) (by simpa [Real.norm_eq_abs] using i2)
    filter_upwards [hb] with x hx
    simpa using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (z x)) hx (by norm_num : (0:ℝ) ≤ 2) (hq j)
  have qpos j : 0 < q j := by linarith [hq j]
  have bqlim : Tendsto (fun j => B (q j) z / q j) atTop (𝓝 0) :=
    squeeze_zero (fun j => div_nonneg (bnon j) (qpos j).le) (fun j => div_le_div_of_nonneg_right (bmax j) (qpos j).le)
      (by simpa using (tendsto_const_nhds (x := A z)).div_atTop hqt)
  let base := fun j => 1 + 2 * B (q j) z / (q j * A z)
  have basepos j : 0 < base j := by have hb0 := bnon j; have hq0 := qpos j; dsimp [base]; positivity
  have spos j : 0 < s j := Real.rpow_pos_of_pos (basepos j) _
  have slim : Tendsto s atTop (𝓝 1) := by
    have ht : Tendsto base atTop (𝓝 1) := by
      simpa [base,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using (tendsto_const_nhds (x := (1:ℝ))).add ((bqlim.const_mul 2).div_const (A z))
    simpa [s,base] using ht.rpow_const (p := 1/α) (Or.inl one_ne_zero)
  have volScale (f : X → ℝ) j : (∫ x, f ((s j)⁻¹ • x)) = s j ^ n * ∫ x, f x := by
    simpa [X,smul_eq_mul] using Measure.integral_comp_inv_smul_of_nonneg volume f (spos j).le
  have aw j : A (w j) = s j ^ n * A z := volScale (fun x => |z x|^2) j
  have bw j : B (q j) (w j) = s j ^ n * B (q j) z := volScale (fun x => |z x|^q j) j
  have dw j : D (w j) = s j ^ ((n:ℝ)+α) * D z := hD _ (spos j)
  have pw j : P (q j) (w j) = 0 := by
    have hpw : s j ^ ((n:ℝ)+α) = s j ^ n * base j := by
      rw [Real.rpow_add (spos j),Real.rpow_natCast]
      congr 1
      change (base j ^ (1/α)) ^ α = base j
      rw [← Real.rpow_mul (basepos j).le, one_div_mul_cancel hα.ne', Real.rpow_one]
    dsimp only [P,C]
    rw [aw,bw,dw,hpw]
    have hterm : ((n:ℝ) + α) * (s j ^ n * base j * D z) / (2*p) = s j ^ n * base j * ((n:ℝ)/2*A z) := by rw [hbal]; ring
    rw [hterm]
    dsimp [base]
    field_simp [hA.ne', (qpos j).ne'] <;> ring
  have el j : E (q j) (w j) = s j^n * (A z/2 + B (q j) z / q j) - s j^((n:ℝ)+α)*D z/(2*p) := by
    dsimp only [E,C]; rw [aw,bw,dw]; ring
  have elim : Tendsto (fun j => E (q j) (w j)) atTop (𝓝 (A z/2-D z/(2*p))) := by
    simp_rw [el]
    simpa using ((slim.pow n).mul ((tendsto_const_nhds (x := A z/2)).add bqlim)).sub (((slim.rpow_const (p := (n:ℝ)+α) (Or.inl one_ne_zero)).mul_const (D z)).div_const (2*p))
  refine ⟨energy z hz hb dne, fun j => ?_, slim, elim, fun e e₀ he hel => le_of_tendsto_of_tendsto' hel elim he⟩
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure X) (inv_ne_zero (spos j).ne')
  have wbd : ∀ᵐ x, |w j x| ≤ 1 := hm.ae hb
  have wm : MemLp (w j) 2 volume := by
    apply (integrable_norm_rpow_iff (hz.aestronglyMeasurable.comp_quasiMeasurePreserving hm) (by norm_num : (2:ENNReal) ≠ 0) (by norm_num)).mp
    apply Integrable.of_integral_ne_zero
    simpa [A,w,Real.norm_eq_abs] using (show A (w j) ≠ 0 by rw [aw]; exact (mul_pos (pow_pos (spos j) _) hA).ne')
  exact ⟨spos j, (aw j).symm ▸ mul_pos (pow_pos (spos j) _) hA, wbd, wm, powerMem _ wm wbd _ (hq j), energy _ wm wbd (by rw [dw]; exact mul_ne_zero (Real.rpow_pos_of_pos (spos j) _).ne' dne), pw j⟩
