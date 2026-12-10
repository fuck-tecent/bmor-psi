import Mathlib



open Set MeasureTheory

private theorem tubeVolume : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (d : ℕ) (w : ℝ), 0 < d → 0 ≤ w → w ≤ 1/2 →
      MeasurableSet (tube d w) ∧ MeasureTheory.volume (tube d w) = ENNReal.ofReal (2*w)) := by
  intro e Fhat tube d w hd hw hw'
  let f (x : ℝ) : UnitAddCircle := (d:ℤ) • (x : UnitAddCircle)
  let ball := Metric.closedBall (0:UnitAddCircle) w
  have hp : MeasurePreserving f (volume.restrict (Ico (0:ℝ) 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    have hmk := AddCircle.measurePreserving_mk (1:ℝ) 0
    have hd' : (d:ℤ) ≠ 0 := by exact_mod_cast hd.ne'
    have hmul := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle) hd'
    simpa only [zero_add,f,Function.comp_def] using hmul.comp hmk
  have cont : Continuous f := (AddCircle.continuous_mk' (1:ℝ)).zsmul _
  have mb : MeasurableSet ball := Metric.isClosed_closedBall.measurableSet
  have eqn : tube d w = (f ⁻¹' ball) ∩ Ico (0:ℝ) 1 := by
    ext x
    change (x ∈ Ico 0 1 ∧ ∃ j : ℤ, |(d:ℝ)*x-(j:ℝ)| ≤ w) ↔ (f x ∈ ball ∧ x ∈ Ico 0 1)
    rw [and_comm]
    apply and_congr_left
    intro _
    have hf : f x = (((d:ℝ)*x:ℝ):UnitAddCircle) := by
      change (d:ℤ) • (x:UnitAddCircle) = _
      rw [← AddCircle.coe_zsmul,zsmul_eq_mul]
      norm_cast
    change _ ↔ dist (f x) 0 ≤ w
    rw [dist_zero_right,hf,AddCircle.norm_eq]
    simp only [inv_one,one_mul,mul_one]
    exact ⟨fun ⟨j,hj⟩ => (round_le _ j).trans hj,fun h => ⟨_,h⟩⟩
  rw [eqn]
  refine ⟨(cont.measurable mb).inter measurableSet_Ico,?_⟩
  rw [← Measure.restrict_apply (cont.measurable mb),hp.measure_preimage mb.nullMeasurableSet]
  exact (AddCircle.volume_closedBall 1 w).trans (by rw [min_eq_right (by linarith : 2*w ≤ 1)])

theorem Conjectures.Goldbach.AlpogeWangPrimeBoxLowFareyEnergyAssembly : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (Q : ℕ) (w A E : ℝ) (F : ℝ → ℂ) (G : ℕ → ℝ → ℂ)
        (q : ℝ → ℕ) (L : Set ℝ),
      Continuous F → (∀ d, Continuous (G d)) → Measurable q →
      MeasurableSet L → L ⊆ Set.Ico (0 : ℝ) 1 → 0 ≤ w → w ≤ 1/2 →
      0 ≤ A → 0 ≤ E →
      (∀ α ∈ L, q α ∈ Finset.Icc 1 Q ∧ α ∈ tube (q α) w ∧ ‖F α-G (q α) α‖ ≤ E) →
      (∀ d ∈ Finset.Icc 1 Q, (∫ α in tube d w, ‖G d α‖^2) ≤ A) →
      (∫ α in L, ‖F α‖^2) ≤ 2*(Q : ℝ)*(A+2*w*E^2)) := by
  classical
  intro e Fhat tube Q w A E F G q L hF hG hq hL hLI hw hw' hA hE hlocal hbound
  let S := Finset.Icc 1 Q
  let g (d : ℕ) (x : ℝ) := 2*(‖G d x‖^2+E^2)
  let k (d : ℕ) := (tube d w).indicator (g d)
  have inc (d : ℕ) : tube d w ⊆ Icc (0:ℝ) 1 := fun x hx => Ico_subset_Icc_self hx.1
  have vol (d : ℕ) (hd : d ∈ S) : MeasurableSet (tube d w) ∧ volume (tube d w) = ENNReal.ofReal (2*w) :=
    tubeVolume d w (Finset.mem_Icc.mp hd).1 hw hw'
  have gi (d : ℕ) : IntegrableOn (g d) (tube d w) := by
    apply IntegrableOn.mono_set _ (inc d)
    exact (by fun_prop : Continuous (g d)).continuousOn.integrableOn_compact isCompact_Icc
  have ki (d : ℕ) (hd : d ∈ S) : Integrable (k d) := (integrable_indicator_iff (vol d hd).1).mpr (gi d)
  have kn (d : ℕ) (x : ℝ) : 0 ≤ k d x := by
    apply Set.indicator_nonneg
    intro y _
    dsimp [g]; positivity
  have li : Integrable (L.indicator (fun x => ‖F x‖^2)) :=
    (integrable_indicator_iff hL).mpr (((hF.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      (hLI.trans Ico_subset_Icc_self))
  have pt (x : ℝ) : L.indicator (fun x => ‖F x‖^2) x ≤ ∑ d ∈ S, k d x := by
    by_cases hx : x ∈ L
    · rw [indicator_of_mem hx]
      have hh := hlocal x hx
      apply le_trans _ (Finset.single_le_sum (fun i _ => kn i x) hh.1)
      change _ ≤ (tube (q x) w).indicator (g (q x)) x
      rw [indicator_of_mem hh.2.1]
      have h : ‖F x‖ ≤ ‖G (q x) x‖+E := by
        have hr := norm_add_le (F x-G (q x) x) (G (q x) x)
        rw [sub_add_cancel] at hr; linarith [hh.2.2]
      dsimp [g]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖G (q x) x‖-E)]
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun d _ => kn d x
  have term (d : ℕ) (hd : d ∈ S) : (∫ x, k d x) ≤ 2*(A+2*w*E^2) := by
    have h₁ : IntegrableOn (fun x => ‖G d x‖^2) (tube d w) :=
      (((hG d).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set (inc d)
    have hfin : volume (tube d w) ≠ ⊤ := by rw [(vol d hd).2]; exact ENNReal.ofReal_ne_top
    have h₂ : IntegrableOn (fun _ : ℝ => E^2) (tube d w) := integrableOn_const hfin
    dsimp only [k,g]
    rw [integral_indicator (vol d hd).1,integral_const_mul,integral_add h₁ h₂,setIntegral_const,
      Measure.real,(vol d hd).2,ENNReal.toReal_ofReal (by positivity),smul_eq_mul]
    linarith [hbound d hd]
  rw [← integral_indicator hL]
  calc
    _ ≤ _ := integral_mono li (integrable_finsetSum S ki) pt
    _ = ∑ d ∈ S, ∫ x, k d x := integral_finsetSum S ki
    _ ≤ ∑ _d ∈ S, 2*(A+2*w*E^2) := Finset.sum_le_sum term
    _ = _ := by simp [S]; ring
