import Mathlib

theorem Conjectures.Erdos.SmoothTriplesDyadicFourierTail : (by
  classical
  exact ∀ (d : ℕ), 0 < d →
    let G := UnitAddTorus (Fin d)
    ∀ (μ : MeasureTheory.Measure G), μ.IsAddHaarMeasure → MeasureTheory.IsProbabilityMeasure μ →
    ∀ (roots : ℕ → G → Finset G),
    (∀ k z x, x ∈ roots k z ↔ ((2:ℕ)^k) • x = z) →
    (∀ k z, (roots k z).Nonempty) →
    let avg := fun (E : Set G) (k : ℕ) (z : G) =>
      (((roots k z).filter (fun x => x ∈ E)).card : ℝ) / (roots k z).card
    ∀ A : Set G, MeasurableSet A →
    let s := (μ A).toReal
    let ind := fun x : G => if x ∈ A then (1 : ℝ) else 0
    let coeff := fun (g : G → ℝ) (n : Fin d → ℤ) =>
      ∫ x, UnitAddTorus.mFourier (-n) x * (g x : ℂ) ∂μ
    (∀ k, Measurable (avg A k)) →
    Summable (fun n : Fin d → ℤ => ‖coeff ind n‖ ^ 2) →
    (∀ k n, coeff (avg A k) n = coeff ind (((2 : ℕ)^k) • n)) →
    (∀ k, (∫ x, (avg A k x - s)^2 ∂μ) =
      ∑' n : Fin d → ℤ, if n = 0 then 0 else ‖coeff (avg A k) n‖ ^ 2) →
    Filter.Tendsto (fun k => ∫ x, (avg A k x - s)^2 ∂μ) Filter.atTop (nhds 0) ∧
    (0 < s → ¬ ∀ k, (μ {x | 0 < avg A k x}).toReal ≤ 1-2*s)) := by
  classical
  intro d hd G μ hμ hprob roots hroots hne avg A hA s ind coeff hmeas hsum hcoeff hpars
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnn : ∀ k x, 0 ≤ avg A k x := fun k x => by
    show 0 ≤ (((roots k x).filter (fun y => y ∈ A)).card : ℝ) / ((roots k x).card : ℝ)
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle1 : ∀ k x, avg A k x ≤ 1 := fun k x => by
    show (((roots k x).filter (fun y => y ∈ A)).card : ℝ) / ((roots k x).card : ℝ) ≤ 1
    have hden : (0 : ℝ) < ((roots k x).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne k x))
    exact (div_le_one hden).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_le : s ≤ 1 := by
    have h1 : μ A ≤ μ Set.univ := MeasureTheory.measure_mono (Set.subset_univ A)
    have h2 := ENNReal.toReal_mono (MeasureTheory.measure_ne_top μ Set.univ) h1
    rwa [MeasureTheory.measure_univ, ENNReal.toReal_one] at h2
  let g : (Fin d → ℤ) → ℝ := fun n => if n = 0 then 0 else ‖coeff ind n‖ ^ 2
  have hgnn : ∀ n, 0 ≤ g n := fun n => by
    dsimp [g]; split_ifs <;> positivity
  have hgsum : Summable g := Summable.of_nonneg_of_le hgnn (fun n => by
    dsimp [g]; split_ifs
    · exact sq_nonneg _
    · exact le_rfl) hsum
  have hg0 : g 0 = 0 := by simp [g]
  have hinj : ∀ k, Function.Injective (fun n : Fin d → ℤ => (2^k : ℕ) • n) := fun k a b hab => by
    ext i
    have h := congr_fun hab i
    simp only [Pi.smul_apply, nsmul_eq_mul] at h
    exact mul_left_cancel₀ (by positivity) h
  have hsmul0 : ∀ k (n : Fin d → ℤ), ((2^k : ℕ) • n = 0) ↔ n = 0 := fun k n =>
    ⟨fun h => hinj k (h.trans (by simp)), fun h => by simp [h]⟩
  have hpar : ∀ k, (∫ x, (avg A k x - s)^2 ∂μ) = ∑' n, g ((2^k : ℕ) • n) := fun k => by
    rw [hpars k]
    refine tsum_congr fun n => ?_
    have h1 : ‖coeff (avg A k) n‖ ^ 2 = ‖coeff ind ((2^k : ℕ) • n)‖ ^ 2 := by rw [hcoeff k n]
    rw [h1]
    dsimp only [g]
    simp only [hsmul0 k n]
  have hconv : Filter.Tendsto (fun k => ∑' n, g ((2^k : ℕ) • n)) Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨F, hF⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.1 (tendsto_tsum_compl_atTop_zero g)).2 ε hε)
    have hFt : ∑' a : {x // x ∉ F}, g a < ε := hF F le_rfl
    let h : (Fin d → ℤ) → ℝ := fun m => if m ∈ F then 0 else g m
    have hhnn : ∀ m, 0 ≤ h m := fun m => by
      dsimp [h]; split_ifs with hm
      · exact le_rfl
      · exact hgnn m
    have hhle : ∀ m, h m ≤ g m := fun m => by
      dsimp [h]; split_ifs with hm
      · exact hgnn m
      · exact le_rfl
    have hhsum : Summable h := Summable.of_nonneg_of_le hhnn hhle hgsum
    have hhtail : ∑' m, h m < ε := by
      have hht : ∑' m, h m = ∑' a : {x // x ∉ F}, g a := by
        have h1 : ∑' a : {x // x ∉ F}, g a =
            ∑' m, ({x : Fin d → ℤ | x ∉ F}).indicator g m :=
          tsum_subtype ({x : Fin d → ℤ | x ∉ F}) g
        rw [h1]
        refine tsum_congr fun m => ?_
        by_cases hm : m ∈ F <;> simp [h, hm, Set.indicator]
      rwa [hht]
    let B : ℕ := F.sup fun m => Finset.univ.sup fun i => (m i).natAbs
    have hK1 : B < 2 ^ B := Nat.lt_pow_self (by norm_num : 1 < 2)
    have hK2 : 2 ^ B ≤ 2 ^ (B + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ B)
    have hK : B < 2 ^ (B + 1) := lt_of_lt_of_le hK1 hK2
    refine ⟨B + 1, fun k hk => ?_⟩
    have hpoint : ∀ n, g ((2^k : ℕ) • n) ≤ h ((2^k : ℕ) • n) := by
      intro n
      dsimp [h]
      split_ifs with hm
      · have hz : (2^k : ℕ) • n = 0 := by
          by_contra hne
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
          have hmul : ((2^k : ℕ) • n) i = (2^k : ℤ) * n i := by simp
          have hdvd : (2^k : ℤ) ∣ ((2^k : ℕ) • n) i := ⟨n i, hmul.symm⟩
          have h1 : 2^k ≤ (((2^k : ℕ) • n) i).natAbs := by
            have := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natAbs_dvd_natAbs.mpr hdvd)
            simpa using this
          have h2 : (((2^k : ℕ) • n) i).natAbs ≤ B := by
            have ha : (((2^k : ℕ) • n) i).natAbs ≤
                Finset.univ.sup (fun j => (((2^k : ℕ) • n) j).natAbs) :=
              Finset.le_sup (f := fun j : Fin d => (((2^k : ℕ) • n) j).natAbs) (Finset.mem_univ i)
            have hb : Finset.univ.sup (fun j => (((2^k : ℕ) • n) j).natAbs) ≤ B :=
              Finset.le_sup (f := fun m : Fin d → ℤ =>
                Finset.univ.sup (fun j => (m j).natAbs)) hm
            exact ha.trans hb
          have h3 : B < 2^k := lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) hk)
          omega
        rw [hz, hg0]
      · exact le_rfl
    have hle1' : ∑' n, g ((2^k : ℕ) • n) ≤ ∑' n, h ((2^k : ℕ) • n) :=
      (hgsum.comp_injective (hinj k)).tsum_le_tsum hpoint (hhsum.comp_injective (hinj k))
    have hle2' : ∑' n, h ((2^k : ℕ) • n) ≤ ∑' m, h m :=
      tsum_comp_le_tsum_of_inj hhsum hhnn (hinj k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => hgnn _)]
    exact lt_of_le_of_lt (le_trans hle1' hle2') hhtail
  have hconvI : Filter.Tendsto (fun k => ∫ x, (avg A k x - s)^2 ∂μ) Filter.atTop (nhds 0) := by
    simp_rw [hpar]
    exact hconv
  refine ⟨hconvI, ?_⟩
  intro hs hbound
  have hint : ∀ k, MeasureTheory.Integrable (fun x => (avg A k x - s)^2) μ := fun k => by
    refine MeasureTheory.Integrable.of_bound
      (((continuous_pow 2).measurable.comp ((hmeas k).sub measurable_const)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x => ?_)
    have habs : |avg A k x - s| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hnn k x, hs_le], by linarith [hle1 k x, hs_nn]⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_le.mp habs]
  have hB : ∀ k, MeasurableSet {x | 0 < avg A k x} := fun k => by
    have heq : {x | 0 < avg A k x} = avg A k ⁻¹' Set.Ioi (0 : ℝ) := rfl
    rw [heq]
    exact measurableSet_Ioi.preimage (hmeas k)
  have hmark : ∀ k, s ^ 2 * μ.real {x | s ^ 2 ≤ (avg A k x - s) ^ 2} ≤
      ∫ x, (avg A k x - s)^2 ∂μ := fun k =>
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun x => sq_nonneg _) (hint k) (s ^ 2)
  have hsub : ∀ k, {x | 0 < avg A k x}ᶜ ⊆ {x | s ^ 2 ≤ (avg A k x - s) ^ 2} := fun k x hx => by
    have hle : avg A k x ≤ 0 := not_lt.mp hx
    show s ^ 2 ≤ (avg A k x - s) ^ 2
    nlinarith [sq_nonneg (avg A k x)]
  have hcompl : ∀ k, 2 * s ≤ μ.real {x | 0 < avg A k x}ᶜ := fun k => by
    have h1 : μ.real {x | 0 < avg A k x}ᶜ = μ.real Set.univ - μ.real {x | 0 < avg A k x} :=
      MeasureTheory.measureReal_compl (hB k)
    have h2 : μ.real Set.univ = 1 := by simp [MeasureTheory.measureReal_def]
    have h3 : μ.real {x | 0 < avg A k x} ≤ 1 - 2 * s := hbound k
    linarith
  have hlow : ∀ k, 2 * s ^ 3 ≤ ∫ x, (avg A k x - s)^2 ∂μ := fun k => by
    have h4 : μ.real {x | 0 < avg A k x}ᶜ ≤ μ.real {x | s ^ 2 ≤ (avg A k x - s) ^ 2} :=
      MeasureTheory.measureReal_mono (hsub k)
    have h5 : s ^ 2 * (2 * s) ≤ s ^ 2 * μ.real {x | s ^ 2 ≤ (avg A k x - s) ^ 2} :=
      mul_le_mul_of_nonneg_left (le_trans (hcompl k) h4) (sq_nonneg s)
    have h6 : s ^ 2 * (2 * s) ≤ ∫ x, (avg A k x - s)^2 ∂μ := le_trans h5 (hmark k)
    linarith [show 2 * s ^ 3 = s ^ 2 * (2 * s) by ring]
  have hpos : 0 < 2 * s ^ 3 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconvI (2 * s ^ 3) hpos
  have hN' : (∫ x, (avg A N x - s)^2 ∂μ) < 2 * s ^ 3 := by
    have h0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (MeasureTheory.integral_nonneg fun x => sq_nonneg (avg A N x - s))] at h0
  linarith [hlow N]
