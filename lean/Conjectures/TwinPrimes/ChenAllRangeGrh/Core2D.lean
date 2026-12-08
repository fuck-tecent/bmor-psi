import Conjectures.TwinPrimes.ChenAllRangeGrh.Core2C

namespace SwitchedMasterGlueProto
open Real Complex Finset MeasureTheory Set Filter Topology
open BuchstabSwitchingK2.SmoothExplicitFormula BuchstabSwitchingK2.FiniteSlabs
open SwitchedContourProto
open scoped BigOperators Classical
theorem norm_smoothPrimeSum_le_zeroSum_explicit {f : ℕ} [NeZero f]
    (ψ : DirichletCharacter ℂ f) (hprim : ψ.IsPrimitive) (hψ : ψ ≠ 1)
    (hPrimLine : BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine)
    {lo a b hi t : ℝ} (h0 : 0 < lo) (h1 : lo < a) (h2 : a ≤ b) (h3 : b < hi)
    {ε : ℝ} (hε : 0 < ε)
    {E : ℝ → ℝ} {I0 V2 : ℝ} (hI0_nn : 0 ≤ I0) (hV2 : 0 ≤ V2)
    (hEnv : ∀ s : ℂ, ‖smoothH lo a b hi s‖ ≤ E ‖s‖ * max (Real.exp (s.re * lo)) (Real.exp (s.re * hi)))
    (hEnv_V2 : ∀ τ : ℝ, 0 < τ → E τ ≤ V2 / τ ^ 2)
    (hI0_bd : ∀ τ : ℝ, 0 ≤ τ → E τ ≤ I0)
    (hHoriz : ∀ M : ℕ, 2 ≤ M → ∃ T' : ℝ, (M : ℝ) ≤ T' ∧ T' ≤ (M : ℝ) + 1 ∧
      ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
        DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
        ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
            DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
          3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2)
    (hZeroPole : ψ (-1) = 1 → ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
      ∀ᶠ s in 𝓝[≠] (0 : ℂ),
        deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s =
          (1 : ℂ) / (s - 0) + g s) :
    ∃ S : Finset ℂ,
      (∀ ρ ∈ S, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0) ∧
      ‖smoothPrimeSum lo a b hi t ψ‖ ≤
        (∑ ρ ∈ S, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * E |ρ.im - t|) +
        (if ψ (-1) = 1 then ‖smoothH lo a b hi (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ else 0) +
        (1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo) *
          ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) +
           5 * (2 * (I0 * Real.log 3 + 3 * V2))) + ε := by
  classical
  have hf1 : f ≠ 1 := fun h1' => hψ (by subst h1'; exact Subsingleton.elim _ _)
  have hlogf_nn : 0 ≤ Real.log (f : ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ f))
  let W : ℂ → ℂ := fun s => smoothH lo a b hi (s - ((1 / 2 : ℂ) + (t : ℂ) * I))
  let FL : ℂ → ℂ := fun s =>
    (-(deriv (DirichletCharacter.LFunction ψ) s / DirichletCharacter.LFunction ψ s)) * W s
  have hW_an : AnalyticOnNhd ℂ W Set.univ := fun s _ =>
    (analyticOnNhd_smoothH h0 h1 h2 h3 _ (Set.mem_univ _)).comp
      (analyticAt_id.sub analyticAt_const)
  have hdecay32 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ,
      ‖smoothH lo a b hi ((1 : ℂ) + ((y - t : ℝ) : ℂ) * I)‖ ≤ C * (1 + (y - t) ^ 2)⁻¹ := by
    refine ⟨(2 * (I0 + V2)) * Real.exp hi, by positivity, fun y => ?_⟩
    have h := hEnv ((1 : ℂ) + ((y - t : ℝ) : ℂ) * I)
    have hre : ((1 : ℂ) + ((y - t : ℝ) : ℂ) * I).re = 1 := by simp
    rw [hre, one_mul, one_mul, max_eq_right (Real.exp_le_exp.mpr (h1.le.trans (h2.trans h3.le)))] at h
    refine h.trans ?_
    have hE_le : E ‖(1 : ℂ) + ((y - t : ℝ) : ℂ) * I‖ ≤ 2 * (I0 + V2) * (1 + (y - t) ^ 2)⁻¹ := by
      have hnorm_sq : ‖(1 : ℂ) + ((y - t : ℝ) : ℂ) * I‖ ^ 2 = 1 + (y - t) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      have hnorm_pos : 0 < ‖(1 : ℂ) + ((y - t : ℝ) : ℂ) * I‖ := by
        refine norm_pos_iff.mpr fun h0z => ?_
        rw [h0z, norm_zero, zero_pow two_ne_zero] at hnorm_sq
        nlinarith [sq_nonneg (y - t)]
      by_cases hy : |y - t| ≤ 1
      · have h12 : 1 + (y - t) ^ 2 ≤ 2 := by
          have : (y - t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (y - t)]
          linarith
        have hinv : (1 / 2 : ℝ) ≤ (1 + (y - t) ^ 2)⁻¹ := by
          rw [one_div]; exact inv_anti₀ (by positivity) h12
        have hE := hI0_bd _ (norm_nonneg ((1 : ℂ) + ((y - t : ℝ) : ℂ) * I))
        nlinarith
      · have hE := hEnv_V2 _ hnorm_pos
        rw [hnorm_sq, div_eq_mul_inv] at hE
        have hle : V2 ≤ 2 * (I0 + V2) := by linarith
        exact hE.trans (mul_le_mul_of_nonneg_right hle (by positivity))
    exact (mul_le_mul_of_nonneg_right hE_le (Real.exp_pos hi).le).trans_eq (by ring)
  have hv_id := smoothPrimeSum_eq_vertical_integral h0 h1 h2 h3 ψ hdecay32
  have hFL_int : Integrable (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
    rcases hdecay32 with ⟨C, hC_nn, hC_bd⟩
    have hsum_norm : Summable (fun n : ℕ =>
        ‖LSeries.term ((fun n : ℕ => ψ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (3 / 2 : ℂ) n‖) :=
      summable_norm_iff.mpr (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ (by simp; norm_num))
    set B_L : ℝ := ∑' n : ℕ,
        ‖LSeries.term ((fun n : ℕ => ψ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) (3 / 2 : ℂ) n‖
    have hB_nn : 0 ≤ B_L := tsum_nonneg fun _ => norm_nonneg _
    have hcont_FL : Continuous (fun y : ℝ => FL ((3 / 2 : ℂ) + (y : ℂ) * I)) := by
      have hs : Continuous (fun y : ℝ => (3 / 2 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hL_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
        (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
      have hL_cont : Continuous (fun y : ℝ => -(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))) :=
        ((((continuousOn_univ.mp hL_an.deriv.continuousOn).comp hs).div
          ((continuousOn_univ.mp hL_an.continuousOn).comp hs) fun y =>
          DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by simp; norm_num))).neg
      exact hL_cont.mul ((continuousOn_univ.mp hW_an.continuousOn).comp hs)
    refine ((integrable_inv_one_add_sq_shift t).const_mul (B_L * C)).mono' hcont_FL.aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    have hre : 1 < ((3 / 2 : ℂ) + (y : ℂ) * I).re := by simp; norm_num
    have hL := DirichletCharacter.LSeries_twist_vonMangoldt_eq ψ hre
    rw [← DirichletCharacter.LFunction_eq_LSeries ψ hre,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries ψ hre] at hL
    have hL_bd : ‖-(deriv (DirichletCharacter.LFunction ψ) ((3 / 2 : ℂ) + (y : ℂ) * I) /
        DirichletCharacter.LFunction ψ ((3 / 2 : ℂ) + (y : ℂ) * I))‖ ≤ B_L := by
      rw [← neg_div, ← hL]
      have hsm := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt ψ hre).norm
      refine (norm_tsum_le_tsum_norm hsm).trans ?_
      refine le_of_eq (tsum_congr fun n => ?_)
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · simp only [LSeries.term_of_ne_zero hn0, norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp
    have hW_bd : ‖W ((3 / 2 : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + (y - t) ^ 2)⁻¹ := by
      dsimp [W]
      have hsh : ((3 / 2 : ℂ) + (y : ℂ) * I) - ((1 / 2 : ℂ) + (t : ℂ) * I) =
          (1 : ℂ) + ((y - t : ℝ) : ℂ) * I := by push_cast; ring
      rw [hsh]; exact hC_bd y
    dsimp [FL]
    rw [norm_mul]
    exact (mul_le_mul hL_bd hW_bd (norm_nonneg _) hB_nn).trans_eq (by ring)
  let Tseq : ℕ → ℝ := fun M => if hM : 2 ≤ M then Classical.choose (hHoriz M hM) else (M : ℝ)
  have hTseq_ge : ∀ M : ℕ, (M : ℝ) ≤ Tseq M := fun M => by
    dsimp [Tseq]; split_ifs with hM
    · exact (Classical.choose_spec (hHoriz M hM)).1
    · exact le_rfl
  have hTseq_top : Tendsto Tseq atTop atTop :=
    tendsto_atTop_mono hTseq_ge tendsto_natCast_atTop_atTop
  have hTseq_bot : Tendsto (fun M : ℕ => -Tseq M) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hTseq_top
  have htend_V1 : Tendsto (fun M : ℕ =>
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -Tseq M..Tseq M, FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖)
      atTop (𝓝 ‖smoothPrimeSum lo a b hi t ψ‖) := by
    have ht := ((intervalIntegral_tendsto_integral hFL_int hTseq_bot hTseq_top).const_mul
      (1 / (2 * (Real.pi : ℂ)))).norm
    rwa [← hv_id] at ht
  set C_hor : ℝ := (7 / Real.pi) * 3050 * (Real.log (f : ℝ) + 16) ^ 2 * V2 * Real.exp hi
  let errSeq : ℕ → ℝ := fun M => C_hor / (M : ℝ)
  have htend_err : Tendsto errSeq atTop (𝓝 0) := by
    dsimp [errSeq]
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul C_hor
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp htend_V1) (ε / 2) (by linarith)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htend_err) (ε / 2) (by linarith)
  let M0 : ℕ := max 2 (Nat.ceil (2 * |t| + 4))
  let M : ℕ := max M0 (max M₁ M₂)
  have hM : 2 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_ge_t : 2 * |t| + 4 ≤ (M : ℝ) := by
    have h1' : 2 * |t| + 4 ≤ (Nat.ceil (2 * |t| + 4) : ℝ) := Nat.le_ceil _
    have h2' : Nat.ceil (2 * |t| + 4) ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    exact h1'.trans (by exact_mod_cast h2')
  set T' : ℝ := Tseq M
  have hT'_eq : T' = Classical.choose (hHoriz M hM) := by dsimp [T', Tseq]; rw [dite_eq_left hM]
  have hTM1 : (M : ℝ) ≤ T' := by rw [hT'_eq]; exact (Classical.choose_spec (hHoriz M hM)).1
  have hTM2 : T' ≤ (M : ℝ) + 1 := by rw [hT'_eq]; exact (Classical.choose_spec (hHoriz M hM)).2.1
  have hTM_hor : ∀ xr yr : ℝ, -1 / 4 ≤ xr → xr ≤ 3 / 2 → (yr = T' ∨ yr = -T') →
      DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I) ≠ 0 ∧
      ‖deriv (DirichletCharacter.LFunction ψ) ((xr : ℂ) + (yr : ℂ) * I) /
          DirichletCharacter.LFunction ψ ((xr : ℂ) + (yr : ℂ) * I)‖ ≤
        3050 * (Real.log (f : ℝ) + Real.log (680 * ((M : ℝ) + 3))) ^ 2 := by
    rw [hT'_eq]; exact (Classical.choose_spec (hHoriz M hM)).2.2
  have hT'_pos : 0 < T' := by linarith [abs_nonneg t]
  have hV1_close : ‖smoothPrimeSum lo a b hi t ψ‖ ≤
      ‖(1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((3 / 2 : ℂ) + (y : ℂ) * I)‖ + ε / 2 := by
    have h := hM₁ M (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have herr_small : errSeq M ≤ ε / 2 := by
    have h := hM₂ M (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by dsimp [errSeq, C_hor]; positivity)] at h
    exact h.le
  let stripSpec := fun n : ℤ => local_expansion_LFunction_at_height ψ hψ ((n : ℝ) + 1 / 2)
  let Z_strip : ℤ → Finset ℂ := fun n =>
    (Classical.choose (stripSpec n)).filter
      (fun ρ => ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8))
  have hZ_strip_mem : ∀ (n : ℤ) (ρ : ℂ),
      ρ ∈ Metric.closedBall ((2 : ℂ) + (((n : ℝ) + 1 / 2 : ℝ) : ℂ) * I) (13 / 8) →
      DirichletCharacter.LFunction ψ ρ = 0 → ρ ∈ Z_strip n := fun n ρ hb hz => by
    refine Finset.mem_filter.mpr ⟨?_, hb⟩
    exact ((Classical.choose_spec (stripSpec n)).1 ρ).mpr
      ⟨Metric.closedBall_subset_closedBall (by norm_num) hb, hz⟩
  let S_zeros : Finset ℂ :=
    ((Finset.Icc (-(M : ℤ) - 1) (M : ℤ)).biUnion Z_strip).filter
      (fun ρ => ρ.re = 1 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ DirichletCharacter.LFunction ψ ρ = 0)
  have hS_crit : ∀ ρ ∈ S_zeros, ρ.re = 1 / 2 ∧ DirichletCharacter.LFunction ψ ρ = 0 := fun ρ hρ => by
    have h := (Finset.mem_filter.mp hρ).2; exact ⟨h.1, h.2.2.2⟩
  have hgamma_ne : ∀ s : ℂ, -1 / 2 ≤ s.re → s ≠ 0 → DirichletCharacter.gammaFactor ψ s ≠ 0 := by
    intro s hs hs0
    rcases ψ.even_or_odd with hev | hodd
    · rw [hev.gammaFactor_def]
      have hG2 := Complex.Gammaℝ_ne_zero_of_re_pos (s := s + 2) (by simp; linarith)
      have hrel := Complex.Gammaℝ_add_two hs0
      intro h0; simp [h0] at hrel; exact hG2 hrel
    · rw [hodd.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
  have hS_iff : ∀ ρ : ℂ, ρ ∈ S_zeros ↔
      (-1 / 4 < ρ.re ∧ ρ.re < 3 / 2 ∧ -T' < ρ.im ∧ ρ.im < T' ∧ ρ ≠ 0 ∧
        DirichletCharacter.LFunction ψ ρ = 0) := fun ρ => by
    constructor
    · intro hρ
      have h := (Finset.mem_filter.mp hρ).2
      have hne0 : ρ ≠ 0 := fun h0 => by rw [h0] at h; norm_num at h
      exact ⟨by linarith [h.1], by linarith [h.1], h.2.1, h.2.2.1, hne0, h.2.2.2⟩
    · rintro ⟨hre1, _, him1, him2, hne0, hz⟩
      have hre_pos : 0 < ρ.re := by
        by_contra hnp
        have hcomp_ne : DirichletCharacter.completedLFunction ψ ρ ≠ 0 := fun h0 => by
          have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine ρ).mp h0).1; linarith
        have hg_ne := hgamma_ne ρ (by linarith) hne0
        have hL_ne : DirichletCharacter.LFunction ψ ρ ≠ 0 := by
          rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ ρ (Or.inr hf1)]
          exact div_ne_zero hcomp_ne hg_ne
        exact hL_ne hz
      have hre_lt1 : ρ.re < 1 := by
        by_contra hge1
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (not_lt.mp hge1) hz
      have hhalf : ρ.re = 1 / 2 := hPrimLine f ψ hprim ρ hre_pos hre_lt1 hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Int.floor ρ.im, ?_, ?_⟩, hhalf, him1, him2, hz⟩
      · simp only [Finset.mem_Icc]
        have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
        constructor
        · have : (-(M : ℤ) - 2 : ℝ) < (Int.floor ρ.im : ℝ) := by push_cast; linarith
          have hgtZ : -(M : ℤ) - 2 < Int.floor ρ.im := by exact_mod_cast this
          omega
        · have : (Int.floor ρ.im : ℝ) < ((M : ℤ) + 1 : ℝ) := by push_cast; linarith
          have hltZ : Int.floor ρ.im < (M : ℤ) + 1 := by exact_mod_cast this
          omega
      · refine hZ_strip_mem (Int.floor ρ.im) ρ ?_ hz
        rw [Metric.mem_closedBall, Complex.dist_eq]
        have hre_sub : (ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).re = -(3 / 2 : ℝ) := by
          simp [hhalf]; norm_num
        have him_sub : |(ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im| ≤ 1 / 2 := by
          simp only [sub_im, add_im, Complex.im_ofNat, zero_add, mul_im, ofReal_re, I_im, mul_one,
            ofReal_im, I_re, mul_zero, add_zero]
          have hfl := Int.floor_le ρ.im; have hlt := Int.lt_floor_add_one ρ.im
          rw [abs_le]; constructor <;> linarith
        have hsq : ‖ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)‖ ^ 2 ≤ (13 / 8 : ℝ) ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre_sub]
          have : ((ρ - ((2 : ℂ) + (((Int.floor ρ.im : ℝ) + 1 / 2 : ℝ) : ℂ) * I)).im) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
            nlinarith [abs_le.mp him_sub]
          nlinarith
        exact le_of_sq_le_sq hsq (by norm_num)
  have h0_notS : (0 : ℂ) ∉ S_zeros := fun h => ((hS_iff 0).mp h).2.2.2.2.1 rfl
  let S_poles : Finset ℂ := if ψ (-1) = 1 then insert 0 S_zeros else S_zeros
  let res : ℂ → ℂ := fun p =>
    if p = 0 then -(W 0)
    else -((analyticOrderNatAt (DirichletCharacter.LFunction ψ) p : ℂ) * W p)
  have hrect_ne0 : ∀ s ∈ (Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ),
      DirichletCharacter.LFunction ψ s ≠ 0 := by
    rintro s ⟨hsR, hsP⟩ h0L
    rw [mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hsR
    rcases hsR with ⟨⟨hx1', hx2'⟩, ⟨hy1, hy2⟩⟩
    rcases eq_or_lt_of_le hx1' with hxeq1 | hxlt1
    · have hq := (norm_logDeriv_LFunction_neg_quarter_le ψ hprim hψ hPrimLine s.im).1
      have hs_eq : s = (-1 / 4 : ℂ) + (s.im : ℂ) * I := by
        apply Complex.ext <;> simp [hxeq1.symm]
      rw [← hs_eq] at hq; exact hq h0L
    rcases eq_or_lt_of_le hx2' with hxeq2 | hxlt2
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by linarith) h0L
    rcases eq_or_lt_of_le hy1 with hyeq1 | hylt1
    · have hhor := (hTM_hor s.re (-T') hx1' hx2' (Or.inr rfl)).1
      have hs_eq : s = (s.re : ℂ) + ((-T' : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hyeq1.symm]
      rw [← hs_eq] at hhor; exact hhor h0L
    rcases eq_or_lt_of_le hy2 with hyeq2 | hylt2
    · have hhor := (hTM_hor s.re T' hx1' hx2' (Or.inl rfl)).1
      have hs_eq : s = (s.re : ℂ) + (T' : ℂ) * I := by
        apply Complex.ext <;> simp [hyeq2]
      rw [← hs_eq] at hhor; exact hhor h0L
    by_cases hs0 : s = 0
    · subst hs0
      have hcomp0 : DirichletCharacter.completedLFunction ψ 0 ≠ 0 := fun h0 => by
        have := ((completedLFunction_eq_zero_iff_crit' ψ hprim hψ hPrimLine 0).mp h0).1; simp at this
      rcases ψ.even_or_odd with hev | hodd
      · have hev1 : ψ (-1) = 1 := hev
        have h0_in : (0 : ℂ) ∈ S_poles := by dsimp [S_poles]; rw [ite_eq_left hev1]; exact Finset.mem_insert_self _ _
        exact hsP (Finset.mem_coe.mpr h0_in)
      · have hg0 : DirichletCharacter.gammaFactor ψ 0 ≠ 0 := by
          rw [hodd.gammaFactor_def]; exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp)
        rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor ψ 0 (Or.inr hf1)] at h0L
        exact div_ne_zero hcomp0 hg0 h0L
    · have hs_in : s ∈ S_zeros := (hS_iff s).mpr ⟨hxlt1, hxlt2, hylt1, hylt2, hs0, h0L⟩
      have hs_p : s ∈ S_poles := by
        dsimp [S_poles]; split_ifs
        · exact Finset.mem_insert_of_mem hs_in
        · exact hs_in
      exact hsP (Finset.mem_coe.mpr hs_p)
  have hFL_diff : DifferentiableOn ℂ FL ((Set.Icc (-1 / 4 : ℝ) (3 / 2) ×ℂ Set.Icc (-T') T') \ (S_poles : Set ℂ)) := by
    intro s hs
    have hne0 := hrect_ne0 s hs
    have hanL : AnalyticAt ℂ (DirichletCharacter.LFunction ψ) s :=
      (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd
        isOpen_univ s (Set.mem_univ s)
    exact (((hanL.deriv.differentiableAt.fun_div hanL.differentiableAt hne0).fun_neg).fun_mul
      (hW_an s (Set.mem_univ s)).differentiableAt).differentiableWithinAt
  have hpoles : ∀ p ∈ S_poles, ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧
      ∀ᶠ s in 𝓝[≠] p, FL s = res p / (s - p) + g s := fun p hp => by
    by_cases hp0 : p = 0
    · subst hp0
      have hev : ψ (-1) = 1 := by
        by_contra hne
        simp only [S_poles, hne, ↓reduceIte] at hp
        exact h0_notS hp
      obtain ⟨g0, hg0, hld_L⟩ := hZeroPole hev
      obtain ⟨G, hG, hevG⟩ := neg_mul_eq_residue_div_add_analytic hg0 (hW_an 0 (Set.mem_univ 0)) hld_L
      refine ⟨G, hG, hevG.mono fun s hs => ?_⟩
      simpa [FL, res] using hs
    · have hpZ : p ∈ S_zeros := by
        dsimp [S_poles] at hp; split_ifs at hp
        · exact (Finset.mem_insert.mp hp).resolve_left hp0
        · exact hp
      have hanL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction ψ) Set.univ :=
        (DirichletCharacter.differentiable_LFunction hψ).differentiableOn.analyticOnNhd isOpen_univ
      have hnot_zero : ¬ ∀ᶠ z in 𝓝 p, DirichletCharacter.LFunction ψ z = 0 := fun hev => by
        have hzero2 := hanL.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ p) hev (Set.mem_univ 2)
        have hL2 : DirichletCharacter.LFunction ψ 2 ≠ 0 :=
          DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inl hψ) (by norm_num)
        exact hL2 hzero2
      obtain ⟨g₀, hg₀, hld⟩ := logDeriv_eq_order_div_add_analytic _ p (hanL p (Set.mem_univ p)) hnot_zero
      obtain ⟨G, hG, hev⟩ := neg_mul_eq_residue_div_add_analytic hg₀ (hW_an p (Set.mem_univ p))
        (hld.mono fun _ hs => hs.2)
      refine ⟨G, hG, hev.mono fun s hs => ?_⟩
      simpa [FL, res, hp0] using hs
  have hres_eq := residue_rectangle_simple_poles FL (-1 / 4) (3 / 2) (-T') T' S_poles res
    (by norm_num) (by linarith)
    (fun p hp => by
      dsimp [S_poles] at hp; split_ifs at hp
      · rcases Finset.mem_insert.mp hp with rfl | hpZ
        · exact ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
        · rcases (hS_iff p).mp hpZ with ⟨h1', h2', h3', h4', _, _⟩; exact ⟨h1', h2', h3', h4'⟩
      · rcases (hS_iff p).mp hp with ⟨h1', h2', h3', h4', _, _⟩; exact ⟨h1', h2', h3', h4'⟩)
    hFL_diff hpoles
  have hshift := contour_vertical_shift_identity (-1 / 4) (3 / 2) (-T') T' FL
    (∑ p ∈ S_poles, res p) hres_eq
  have hR_bound := residue_sum_bound_smoothH (t := t) ψ hEnv S_zeros h0_notS hS_crit
  have hV0_bound := left_edge_bound_smoothH (lo := lo) (a := a) (b := b) (hi := hi) (t := t) (T' := T')
    ψ hprim hψ hPrimLine (h1.le.trans (h2.trans h3.le)) hT'_pos.le
    hI0_nn hV2 hEnv hEnv_V2 hI0_bd
  have hH_tot : ‖(I / (2 * (Real.pi : ℂ))) *
      ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
       (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))‖ ≤ errSeq M :=
    (horiz_edge_bound_smoothH (lo := lo) (a := a) (b := b) (hi := hi) (t := t) (T' := T')
      ψ h0 (h1.le.trans (h2.trans h3.le)) hM hTM1 (by linarith) hV2 hEnv hEnv_V2 hTM_hor).trans_eq
      (by dsimp [errSeq, C_hor]; ring)
  have hneg14_cast : (((-1 / 4 : ℝ) : ℂ)) = (-1 / 4 : ℂ) := by norm_num
  have h32_cast : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by norm_num
  rw [hneg14_cast, h32_cast] at hshift
  refine ⟨S_zeros, hS_crit, ?_⟩
  rw [hshift] at hV1_close
  set R_t : ℂ := ∑ p ∈ S_poles, res p
  set V0_t : ℂ := (1 / (2 * (Real.pi : ℂ))) * ∫ y : ℝ in -T'..T', FL ((-1 / 4 : ℂ) + (y : ℂ) * I)
  set H_t : ℂ := (I / (2 * (Real.pi : ℂ))) *
    ((∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + ((-T' : ℝ) : ℂ) * I)) -
     (∫ xr : ℝ in (-1 / 4 : ℝ)..(3 / 2), FL ((xr : ℂ) + (T' : ℂ) * I)))
  have hcomb : ‖R_t + V0_t + H_t‖ ≤
      ((∑ ρ ∈ S_zeros, (analyticOrderNatAt (DirichletCharacter.LFunction ψ) ρ : ℝ) * E |ρ.im - t|) +
        (if ψ (-1) = 1 then ‖smoothH lo a b hi (-(1 / 2 : ℂ) - (t : ℂ) * I)‖ else 0)) +
      ((1 / (2 * Real.pi)) * Real.exp (-(3 / 4 : ℝ) * lo) *
        ((Real.log (f : ℝ) + 90 + 5 * Real.log (4 + |t|)) * (2 * (I0 + V2)) +
         5 * (2 * (I0 * Real.log 3 + 3 * V2)))) + errSeq M :=
    (norm_add_le (R_t + V0_t) H_t).trans
      ((add_le_add (norm_add_le R_t V0_t) hH_tot).trans
        (add_le_add (add_le_add hR_bound hV0_bound) le_rfl))
  have hstep1 : ‖smoothPrimeSum lo a b hi t ψ‖ ≤ ‖R_t + V0_t + H_t‖ + ε / 2 := hV1_close
  have hstep2 := hstep1.trans (add_le_add hcomb le_rfl)
  rw [add_assoc] at hstep2
  have hsum_eps : errSeq M + ε / 2 ≤ ε := by linarith [herr_small]
  exact hstep2.trans (add_le_add le_rfl hsum_eps)
theorem smoothPurePrimeSum_induce_eq_of_smooth {lo a b hi t : ℝ}
    {r d : ℕ} [NeZero r] [NeZero d] (hrd : r ∣ d) (ξ : DirichletCharacter ℂ r)
    (hsmooth : ∀ p ∈ d.primeFactors, (p : ℝ) ≤ Real.exp lo) :
    SwitchedSpectralCoreProto.smoothPurePrimeSum lo a b hi t (ChenSections.TailConductor.induce r d ξ) =
    SwitchedSpectralCoreProto.smoothPurePrimeSum lo a b hi t ξ := by
  unfold SwitchedSpectralCoreProto.smoothPurePrimeSum
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hpr : n.Prime
  · rw [ite_eq_left hpr, ite_eq_left hpr]
    by_cases hlo : Real.log (n : ℝ) ≤ lo
    · have hw0 : SwitchedSpectralCoreProto.trapW lo a b hi (Real.log (n : ℝ)) = 0 := by
        unfold SwitchedSpectralCoreProto.trapW; rw [ite_eq_left hlo]
      simp [hw0]
    · have hgt : Real.exp lo < (n : ℝ) :=
        (Real.lt_log_iff_exp_lt (by exact_mod_cast hpr.pos)).mp (not_le.mp hlo)
      have hndvd : ¬ n ∣ d := fun hdvd => by
        have hmem : n ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, NeZero.ne d⟩
        linarith [hsmooth n hmem]
      have hcop : n.Coprime d := hpr.coprime_iff_not_dvd.mpr hndvd
      rw [SwitchedSpectralCoreProto.induce_apply_of_coprime_nat hrd ξ n hcop]
  · rw [ite_eq_right hpr, ite_eq_right hpr]
end SwitchedMasterGlueProto
namespace SwitchedCertCoreProto
open Real Complex Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
private theorem trialDivs_mem_of_prime_le36 {q : ℕ} (hq : q.Prime) (hle : q ≤ 36) :
    q ∈ trialDivs := by
  have hall : (List.range 37).all (fun n => decide (n.Prime → n ∈ trialDivs)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp hall q (List.mem_range.mpr (by omega)))) hq
theorem trialPrime_iff {n : ℕ} (hn : n ≤ 1368) : trialPrime n = true ↔ n.Prime := by
  unfold trialPrime
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    by_contra hnp
    have hq_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hq_sq : n.minFac * n.minFac ≤ n := by
      have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      simpa [sq] using this
    have hq_le36 : n.minFac ≤ 36 := by
      by_contra hgt
      have h37 : 37 ≤ n.minFac := by omega
      have : 37 * 37 ≤ n.minFac * n.minFac := Nat.mul_le_mul h37 h37
      omega
    have hq_mem : n.minFac ∈ trialDivs := trialDivs_mem_of_prime_le36 hq_pr hq_le36
    have hq_lt : n.minFac < n := by
      have h2 := hq_pr.two_le
      nlinarith
    rcases hall n.minFac hq_mem with hle | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hq_dvd)
  · intro hpr
    refine ⟨hpr.two_le, fun p hp => ?_⟩
    by_cases hle : n ≤ p
    · exact Or.inl hle
    · right
      have hp_pr : p.Prime := by
        have h : trialDivs.all (fun q => decide q.Prime) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp h p hp)
      intro hmod
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hmod
      have heq := (Nat.prime_dvd_prime_iff_eq hp_pr hpr).mp hdvd
      omega
theorem sievePrimes_eq_fast {z : ℕ} (hz : z ≤ 1368) : sievePrimes z = fastSievePrimes z := by
  unfold sievePrimes fastSievePrimes
  congr 1
  refine List.filter_congr fun p hp => ?_
  have hle : p ≤ 1368 := by have := List.mem_range.mp hp; omega
  by_cases h2 : 2 < p
  · by_cases hpr : p.Prime
    · simp [h2, hpr, (trialPrime_iff hle).mpr hpr]
    · have htf : trialPrime p = false := Bool.eq_false_iff.mpr fun ht => hpr ((trialPrime_iff hle).mp ht)
      simp [h2, hpr, htf]
  · simp [h2]
theorem sum_all_div_density_le_one (d : ℕ) (hd_sq : Squarefree d) (_hd_odd : Odd d) :
    (∑ r ∈ d.divisors, ((r.totient : ℝ) / (d.totient : ℝ)) * ChenSections.SharedWindows.density r) ≤ 1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hterm : ∀ r ∈ d.divisors,
      (r.totient : ℝ) * ChenSections.SharedWindows.density r = ∏ p ∈ r.primeFactors, ((p : ℝ) - 2) := fun r hr => by
    have hr_sq := hd_sq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hr)
    rw [SwitchedSourceAndSieveProto.totient_eq_prod_sub_one_of_squarefree hr_sq,
      ChenSections.SharedWindows.density, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
  have hfull : (∑ r ∈ d.divisors, (r.totient : ℝ) * ChenSections.SharedWindows.density r) = (d.totient : ℝ) := by
    rw [Finset.sum_congr rfl hterm, SwitchedSourceAndSieveProto.sum_divisors_prod_primeFactors hd_sq,
      SwitchedSourceAndSieveProto.totient_eq_prod_sub_one_of_squarefree hd_sq]
    refine Finset.prod_congr rfl fun p _ => by ring
  have hrew : (∑ r ∈ d.divisors, ((r.totient : ℝ) / (d.totient : ℝ)) * ChenSections.SharedWindows.density r) =
      (∑ r ∈ d.divisors, (r.totient : ℝ) * ChenSections.SharedWindows.density r) / (d.totient : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, hfull, div_self hphi_pos.ne']
theorem sum_all_div_sqrt_density_corr_le_prod (d : ℕ) (hd_sq : Squarefree d) (hd_odd : Odd d) :
    (∑ r ∈ d.divisors, ((r.totient : ℝ) / (d.totient : ℝ)) *
      Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r)) ≤
      ∏ p ∈ d.primeFactors, SwitchedFold19Proto.g_q1 p := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
  have hphi_pos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hterm : ∀ r ∈ d.divisors,
      (r.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) =
        ∏ p ∈ r.primeFactors, Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) := fun r hr => by
    have hr_dvd := Nat.dvd_of_mem_divisors hr
    have hr_sq := hd_sq.squarefree_of_dvd hr_dvd
    have hr_odd : Odd r := hd_odd.of_dvd_nat hr_dvd
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_sq.ne_zero
    have hr_phi_pos : (0 : ℝ) < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr_pos
    have hprod_ge3 : ∀ p ∈ r.primeFactors, (3 : ℝ) ≤ (p : ℝ) := fun p hp => by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hp_odd := hr_odd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨k, hk⟩ := hp_odd; have := hpr.two_le; exact_mod_cast (by omega : 3 ≤ p)
    have hfac_nn : ∀ p ∈ r.primeFactors, 0 ≤ ((p : ℝ) - 2) * (2 - 3 / (p : ℝ)) := fun p hp => by
      have hp3 := hprod_ge3 p hp
      have h3p : 3 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp3
      exact mul_nonneg (by linarith) (by linarith)
    have hdc_nn : 0 ≤ ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r := by
      unfold ChenSections.SharedWindows.density ChenSections.SharedWindows.correction
      refine mul_nonneg (Finset.prod_nonneg fun p hp => ?_) (div_nonneg (Finset.prod_nonneg fun p hp => ?_) hr_phi_pos.le)
      · have hp3 := hprod_ge3 p hp; exact div_nonneg (by linarith) (by linarith)
      · have hp3 := hprod_ge3 p hp; have h3p : 3 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hp3; linarith
    have hlhs_nn : 0 ≤ (r.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) :=
      mul_nonneg hr_phi_pos.le (Real.sqrt_nonneg _)
    have hrhs_nn : 0 ≤ ∏ p ∈ r.primeFactors, Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))) :=
      Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hsq_eq : ((r.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r)) ^ 2 =
        (∏ p ∈ r.primeFactors, Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ)))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hdc_nn, ← Finset.prod_pow]
      rw [Finset.prod_congr rfl fun p hp => Real.sq_sqrt (hfac_nn p hp)]
      unfold ChenSections.SharedWindows.density ChenSections.SharedWindows.correction
      have hcancel : (r.totient : ℝ) ^ 2 *
          ((∏ p ∈ r.primeFactors, ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
            ((∏ p ∈ r.primeFactors, (2 - 3 / (p : ℝ))) / (r.totient : ℝ))) =
          (r.totient : ℝ) *
          ((∏ p ∈ r.primeFactors, ((p : ℝ) - 2) / ((p : ℝ) - 1)) *
            ∏ p ∈ r.primeFactors, (2 - 3 / (p : ℝ))) := by field_simp [hr_phi_pos.ne']
      rw [hcancel, SwitchedSourceAndSieveProto.totient_eq_prod_sub_one_of_squarefree hr_sq,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp3 := hprod_ge3 p hp
      field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]
    nlinarith [sq_nonneg ((r.totient : ℝ) * Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r) -
      ∏ p ∈ r.primeFactors, Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ))))]
  have hfull : (∑ r ∈ d.divisors, (r.totient : ℝ) *
      Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r)) =
      ∏ p ∈ d.primeFactors, (1 + Real.sqrt (((p : ℝ) - 2) * (2 - 3 / (p : ℝ)))) := by
    rw [Finset.sum_congr rfl hterm, SwitchedSourceAndSieveProto.sum_divisors_prod_primeFactors hd_sq]
  have hrew : (∑ r ∈ d.divisors, ((r.totient : ℝ) / (d.totient : ℝ)) *
        Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r)) =
      (∑ r ∈ d.divisors, (r.totient : ℝ) *
        Real.sqrt (ChenSections.SharedWindows.density r * ChenSections.SharedWindows.correction r)) / (d.totient : ℝ) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun r _ => by ring
  rw [hrew, hfull, SwitchedSourceAndSieveProto.totient_eq_prod_sub_one_of_squarefree hd_sq,
    ← Finset.prod_div_distrib]
  exact le_rfl
end SwitchedCertCoreProto
namespace SwitchedPrincipalBridgeProto
open Real Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
theorem fam_principal_le_dropFac {x z_cut : ℕ} {b : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b)
    (passes : List ℕ → ℕ → Bool)
    (F : SwitchedSourceAndSieveProto.SmoothTripleFam)
    (hF_valid : F.Valid)
    (hP2_gt : ∀ p ∈ F.P2, F.lo2 < Real.log (p : ℝ) → z_cut < p)
    (hP3_gt : ∀ p ∈ F.P3, F.lo3 < Real.log (p : ℝ) → z_cut < p)
    (hQ_pr : ∀ q ∈ F.Q_set, q.Prime ∧ 3 ≤ q) :
    let R := stoppedRow passes true z_cut
    (∑ d ∈ R.divisors, R.coefficient d * SwitchedSourceAndSieveProto.famPrincipal x b F d) ≤
      R.mass *
        ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
          (SwitchedPrincipalAssemblyProto.dropFac z_cut q * F.c1 q) *
            SwitchedSourceAndSieveProto.trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
            SwitchedSourceAndSieveProto.trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3) := by
  intro R
  let W : ℕ → ℕ → ℕ → ℝ := fun q p2 p3 =>
    F.c1 q * SwitchedSourceAndSieveProto.trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
      SwitchedSourceAndSieveProto.trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
      ChenMidRange.profile x b (q * p2 * p3)
  have hW_nn : ∀ q ∈ F.Q_set, ∀ p2 ∈ F.P2, ∀ p3 ∈ F.P3, 0 ≤ W q p2 p3 := fun q hq p2 hp2 p3 hp3 => by
    have hq0 : 0 < q := (hQ_pr q hq).1.pos
    have hp20 : 0 < p2 := (Finset.mem_filter.mp hp2).2.pos
    have hp30 : 0 < p3 := (Finset.mem_filter.mp hp3).2.pos
    exact mul_nonneg (mul_nonneg (mul_nonneg (hF_valid.2.1 q hq).1
      (SwitchedSourceAndSieveProto.trapW_nonneg hF_valid.2.2.1 hF_valid.2.2.2.1 hF_valid.2.2.2.2.1 _))
      (SwitchedSourceAndSieveProto.trapW_nonneg hF_valid.2.2.2.2.2.2.1 hF_valid.2.2.2.2.2.2.2.1 hF_valid.2.2.2.2.2.2.2.2.1 _))
      (ChenMidRange.SwitchedRows.profile_nonneg hx (Nat.mul_pos (Nat.mul_pos hq0 hp20) hp30) hb)
  have hswap : (∑ d ∈ R.divisors, R.coefficient d * SwitchedSourceAndSieveProto.famPrincipal x b F d) =
      ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
        W q p2 p3 * (∑ d ∈ R.divisors, if (q * p2 * p3).Coprime d then R.coefficient d / (d.totient : ℝ) else 0) := by
    unfold SwitchedSourceAndSieveProto.famPrincipal
    have h1 : ∀ d ∈ R.divisors,
        R.coefficient d * ((∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
          if (q * p2 * p3).Coprime d then W q p2 p3 else 0) / (d.totient : ℝ)) =
        ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
          W q p2 p3 * (if (q * p2 * p3).Coprime d then R.coefficient d / (d.totient : ℝ) else 0) := fun d _ => by
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p2 _ => ?_
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun p3 _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p3 _ => ?_
    rw [← Finset.mul_sum]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p2 hp2 => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p3 hp3 => ?_
  by_cases h2le : Real.log (p2 : ℝ) ≤ F.lo2
  · have hw0 : W q p2 p3 = 0 := by
      dsimp only [W]; rw [SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h2le]; ring
    rw [hw0, zero_mul, SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h2le]; norm_num
  · by_cases h3le : Real.log (p3 : ℝ) ≤ F.lo3
    · have hw0 : W q p2 p3 = 0 := by
        dsimp only [W]; rw [SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h3le]; ring
      rw [hw0, zero_mul, SwitchedSourceAndSieveProto.trapW_eq_zero_of_le h3le]; norm_num
    · have hp2_gt : z_cut < p2 := hP2_gt p2 hp2 (not_le.mp h2le)
      have hp3_gt : z_cut < p3 := hP3_gt p3 hp3 (not_le.mp h3le)
      have hp2_pr : p2.Prime := (Finset.mem_filter.mp hp2).2
      have hp3_pr : p3.Prime := (Finset.mem_filter.mp hp3).2
      have hq_p := hQ_pr q hq
      have hcop_iff : ∀ d ∈ R.divisors, (q * p2 * p3).Coprime d ↔ ¬ q ∣ d := fun d hd => by
        have har := stoppedRow_arithmetic passes true hd
        have hp2_cop : p2.Coprime d := hp2_pr.coprime_iff_not_dvd.mpr fun hdiv => by
          have := har.2 p2 hp2_pr hdiv; omega
        have hp3_cop : p3.Coprime d := hp3_pr.coprime_iff_not_dvd.mpr fun hdiv => by
          have := har.2 p3 hp3_pr hdiv; omega
        rw [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_left, hq_p.1.coprime_iff_not_dvd]
        exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hp2_cop⟩, hp3_cop⟩⟩
      have hsum_eq : (∑ d ∈ R.divisors, if (q * p2 * p3).Coprime d then R.coefficient d / (d.totient : ℝ) else 0) =
          ∑ d ∈ R.divisors, if ¬ q ∣ d then R.coefficient d / (d.totient : ℝ) else 0 :=
        Finset.sum_congr rfl fun d hd => by simp only [hcop_iff d hd]
      rw [hsum_eq]
      have hnoq := SwitchedSourceAndSieveProto.stoppedRow_noq_mass_le passes z_cut q hq_p.1 hq_p.2
      have hle := mul_le_mul_of_nonneg_left hnoq (hW_nn q hq p2 hp2 p3 hp3)
      refine hle.trans_eq ?_
      dsimp only [W, SwitchedPrincipalAssemblyProto.dropFac, R]
      ring
theorem fam_principal_le_of_all_gt {x z_cut : ℕ} {b : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b)
    (passes : List ℕ → ℕ → Bool)
    (F : SwitchedSourceAndSieveProto.SmoothTripleFam)
    (hF_valid : F.Valid)
    (hP2_gt : ∀ p ∈ F.P2, F.lo2 < Real.log (p : ℝ) → z_cut < p)
    (hP3_gt : ∀ p ∈ F.P3, F.lo3 < Real.log (p : ℝ) → z_cut < p)
    (hQ_pr : ∀ q ∈ F.Q_set, q.Prime ∧ 3 ≤ q ∧ z_cut < q) :
    let R := stoppedRow passes true z_cut
    (∑ d ∈ R.divisors, R.coefficient d * SwitchedSourceAndSieveProto.famPrincipal x b F d) ≤
      R.mass *
        ∑ q ∈ F.Q_set, ∑ p2 ∈ F.P2, ∑ p3 ∈ F.P3,
          F.c1 q *
            SwitchedSourceAndSieveProto.trapW F.lo2 F.a2 F.b2 F.hi2 (Real.log (p2 : ℝ)) *
            SwitchedSourceAndSieveProto.trapW F.lo3 F.a3 F.b3 F.hi3 (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3) := by
  intro R
  have h1 := fam_principal_le_dropFac hx hb passes F hF_valid hP2_gt hP3_gt
    (fun q hq => ⟨(hQ_pr q hq).1, (hQ_pr q hq).2.1⟩)
  refine h1.trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => ?_
  have hgt : ¬ q ≤ z_cut := by have := (hQ_pr q hq).2.2; omega
  unfold SwitchedPrincipalAssemblyProto.dropFac
  rw [ite_eq_right hgt, one_mul]
theorem sieveProduct_nonneg_of_le_one {ps : List ℕ}
    (h1 : ∀ p ∈ ps, primeDensity p ≤ 1) :
    0 ≤ ChenSections.UpperMass.sieveProduct primeDensity ps := by
  induction ps with
  | nil => simp [ChenSections.UpperMass.sieveProduct]
  | cons a t ih =>
    simp only [ChenSections.UpperMass.sieveProduct]
    exact mul_nonneg (sub_nonneg.mpr (h1 a List.mem_cons_self))
      (ih fun u hu => h1 u (List.mem_cons_of_mem _ hu))
theorem stoppedRow_true_mass_nonneg (passes : List ℕ → ℕ → Bool) (z_cut : ℕ) :
    0 ≤ (stoppedRow passes true z_cut).mass := by
  rw [stoppedRow_mass]; simp only [ite_true]
  have hdecomp := (ChenSections.UpperMass.firstRejectionDecomposition primeDensity passes (sievePrimes z_cut) []).1
  have hg0 : ∀ p ∈ sievePrimes z_cut, 0 ≤ primeDensity p := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; exact div_nonneg zero_le_one (by linarith)
  have hg1 : ∀ p ∈ sievePrimes z_cut, primeDensity p ≤ 1 := fun p hp => by
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (mem_sievePrimes.mp hp).1.1; omega)
    unfold primeDensity; rw [div_le_one (by linarith)]; linarith
  have hsp : 0 ≤ ChenSections.UpperMass.sieveProduct primeDensity (sievePrimes z_cut) :=
    sieveProduct_nonneg_of_le_one hg1
  have hrej : 0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes (sievePrimes z_cut) []).1 := by
    have haux : ∀ (ps : List ℕ), (∀ p ∈ ps, 0 ≤ primeDensity p) → (∀ p ∈ ps, primeDensity p ≤ 1) →
        ∀ sel, 0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).1 ∧
          0 ≤ (ChenSections.UpperMass.rejectedMass primeDensity passes ps sel).2 := by
      intro ps
      induction ps with
      | nil => intro _ _ _; simp [ChenSections.UpperMass.rejectedMass]
      | cons a t ih =>
        intro h0 h1 sel
        have ht0 : ∀ p ∈ t, 0 ≤ primeDensity p := fun p hp => h0 p (List.mem_cons_of_mem _ hp)
        have ht1 : ∀ p ∈ t, primeDensity p ≤ 1 := fun p hp => h1 p (List.mem_cons_of_mem _ hp)
        simp only [ChenSections.UpperMass.rejectedMass]
        constructor
        · refine add_nonneg (ih ht0 ht1 sel).1 ?_
          split_ifs
          · exact mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).2
          · exact mul_nonneg (h0 a List.mem_cons_self) (sieveProduct_nonneg_of_le_one ht1)
        · exact add_nonneg (ih ht0 ht1 sel).2 (mul_nonneg (h0 a List.mem_cons_self) (ih ht0 ht1 (a :: sel)).1)
    exact (haux (sievePrimes z_cut) hg0 hg1 []).1
  linarith
theorem makeMedPair_principal_le {x y z_cut : ℕ} {b yl Delta W_cap U ql qr : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b) (hy2 : 2 ≤ y)
    (hyl_lo : Real.log (y : ℝ) ≤ yl) (hyl_hi : yl ≤ Real.log ((y + 1 : ℕ) : ℝ))
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U)
    (hyl2 : Real.log 2 + Delta < yl) (hM : yl < (b - ql) / 2)
    (hz_y : Real.log (z_cut : ℝ) < yl - Delta)
    (passes : List ℕ → ℕ → Bool) :
    let R := stoppedRow passes true z_cut
    let fams := SwitchedSourceAndSieveProto.makeMedPair yl b Delta W_cap U ql qr
    let Qs := SwitchedSourceAndSieveProto.primeLogBand ql qr
    let Strip := (Finset.Icc (2 : ℕ) ⌊Real.exp yl⌋₊).filter fun p : ℕ =>
      p.Prime ∧ yl - Delta < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ yl
    (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * SwitchedSourceAndSieveProto.famPrincipal x b F d).sum ≤
      R.mass *
        ((1 / 2 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
         (1 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
         (3 / 4 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r))) := by
  intro R fams Qs Strip
  have hval := SwitchedSourceAndSieveProto.makeMedPair_valid (qr := qr) hD hW hU hyl2 hM
  have hF1_val := hval _ List.mem_cons_self
  have hF2_val := hval _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp_gt : ∀ p : ℕ, p.Prime → yl - Delta < Real.log (p : ℝ) → z_cut < p := fun p hp hlp => by
    by_cases hz0 : z_cut = 0
    · rw [hz0]; exact hp.pos
    · have hz_pos : (0 : ℝ) < (z_cut : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz0
      have hlt : (z_cut : ℝ) < (p : ℝ) :=
        (Real.log_lt_log_iff hz_pos (by exact_mod_cast hp.pos)).mp (hz_y.trans hlp)
      exact_mod_cast hlt
  have hQ_pr : ∀ q ∈ Qs, q.Prime ∧ 3 ≤ q := fun q hq => by
    simp only [Qs, SwitchedSourceAndSieveProto.primeLogBand, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨hq.2.1, hq.1.1⟩
  have hQ_ql : ∀ q ∈ Qs, q.Prime ∧ ql < Real.log (q : ℝ) := fun q hq => by
    simp only [Qs, SwitchedSourceAndSieveProto.primeLogBand, Finset.mem_filter] at hq
    exact ⟨hq.2.1, hq.2.2.1⟩
  have hM_gt : yl - Delta < (b - ql) / 2 := by linarith
  have h1 := fam_principal_le_dropFac hx hb passes _ hF1_val
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp)
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp) hQ_pr
  have h2 := fam_principal_le_dropFac hx hb passes _ hF2_val
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp)
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 (hM_gt.trans hlp)) hQ_pr
  have hcol := SwitchedPrincipalAssemblyProto.medPair_principal_collapse
    hx hb hy2 hyl_lo hyl_hi hD hW hU hM Qs hQ_ql
    (SwitchedPrincipalAssemblyProto.dropFac z_cut)
    (fun q hq => SwitchedPrincipalAssemblyProto.dropFac_nonneg (hQ_pr q hq).2)
  have hR_nn : 0 ≤ R.mass := stoppedRow_true_mass_nonneg passes z_cut
  have htrap_eq : SwitchedSourceAndSieveProto.trapW = SwitchedPrincipalAssemblyProto.trapW := rfl
  simp only [fams, SwitchedSourceAndSieveProto.makeMedPair, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hs1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hs2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcomb :
      (1 / 4 : ℝ) * (R.mass * ∑ q ∈ Qs, ∑ p2 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2))⌋₊).filter Nat.Prime,
        ∑ p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2))⌋₊).filter Nat.Prime,
          (SwitchedPrincipalAssemblyProto.dropFac z_cut q * 1) *
            SwitchedSourceAndSieveProto.trapW (yl - Delta) yl ((b - ql) / 2) ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2)) (Real.log (p2 : ℝ)) *
            SwitchedSourceAndSieveProto.trapW (yl - Delta) yl ((b - ql) / 2) ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2)) (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3)) +
      (1 / 2 : ℝ) * (R.mass * ∑ q ∈ Qs, ∑ p2 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2))⌋₊).filter Nat.Prime,
        ∑ p3 ∈ (Finset.Icc (2 : ℕ) ⌊Real.exp (b - ql - yl + U)⌋₊).filter Nat.Prime,
          (SwitchedPrincipalAssemblyProto.dropFac z_cut q * 1) *
            SwitchedSourceAndSieveProto.trapW (yl - Delta) yl ((b - ql) / 2) ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2)) (Real.log (p2 : ℝ)) *
            SwitchedSourceAndSieveProto.trapW ((b - ql) / 2) ((b - ql) / 2 + min W_cap (((b - ql) / 2 - yl) / 2)) (b - ql - yl) (b - ql - yl + U) (Real.log (p3 : ℝ)) *
            ChenMidRange.profile x b (q * p2 * p3)) ≤
      R.mass *
        ((1 / 2 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ p2 ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ p3 ∈ (Finset.Ioc p2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
         (1 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ p2 ∈ Strip, ∑ p3 ∈ (Finset.Icc 2 (x / (q * p2))).filter Nat.Prime, ChenMidRange.profile x b (q * p2 * p3)) +
         (3 / 4 : ℝ) * (∑ q ∈ Qs, SwitchedPrincipalAssemblyProto.dropFac z_cut q *
          ∑ r ∈ (Finset.Ioc y x).filter Nat.Prime, ChenMidRange.profile x b (q * r * r))) := by
    have hmul_col := mul_le_mul_of_nonneg_left hcol hR_nn
    refine (le_of_eq ?_).trans hmul_col
    simp only [mul_one, htrap_eq]; ring
  exact (add_le_add hs1 hs2).trans hcomb
theorem makeZeroMedPair_principal_le {x y z_cut : ℕ} {b yl Delta W_cap U : ℝ}
    (hx : 1 < x) (hb : Real.log (x : ℝ) ≤ b) (hy2 : 2 ≤ y)
    (hyl_lo : Real.log (y : ℝ) ≤ yl) (hyl_hi : yl ≤ Real.log ((y + 1 : ℕ) : ℝ))
    (hD : 0 < Delta) (hW : 0 < W_cap) (hU : 0 < U)
    (hyl2 : Real.log 2 + Delta < yl) (h3y : 3 * yl < b)
    (hz_y : Real.log (z_cut : ℝ) < yl - Delta)
    (passes : List ℕ → ℕ → Bool) :
    let R := stoppedRow passes true z_cut
    let fams := SwitchedSourceAndSieveProto.makeZeroMedPair yl b Delta W_cap U
    let large0 := b - 2 * yl
    let P_eff := ((Finset.Icc (2 : ℕ) ⌊Real.exp (large0 + U)⌋₊).filter Nat.Prime).filter fun p : ℕ =>
      yl - Delta < Real.log (p : ℝ)
    let Strip := (Finset.Icc (2 : ℕ) ⌊Real.exp yl⌋₊).filter fun p : ℕ =>
      p.Prime ∧ yl - Delta < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ yl
    (fams.map fun F => F.fac * ∑ d ∈ R.divisors, R.coefficient d * SwitchedSourceAndSieveProto.famPrincipal x b F d).sum ≤
      R.mass *
        ((∑ p1 ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ p2 ∈ (Finset.Ioc p1 x).filter Nat.Prime,
              ∑ p3 ∈ (Finset.Ioc p2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)) +
         (3 / 2 : ℝ) * (∑ p1 ∈ Strip, ∑ p2 ∈ P_eff,
            ∑ p3 ∈ (Finset.Icc 2 (x / (p1 * p2))).filter Nat.Prime, ChenMidRange.profile x b (p1 * p2 * p3)) +
         (2 : ℝ) * (∑ r ∈ (Finset.Ioc y x).filter Nat.Prime,
            ∑ s ∈ (Finset.Icc 2 (x / r ^ 2)).filter Nat.Prime, ChenMidRange.profile x b (r * r * s))) := by
  intro R fams large0 P_eff Strip
  set M0 := (b - yl) / 2
  have hval := SwitchedSourceAndSieveProto.makeZeroMedPair_valid hD hW hU hyl2 h3y
  have hF1_val := hval _ List.mem_cons_self
  have hF2_val := hval _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp_gt : ∀ p : ℕ, p.Prime → yl - Delta < Real.log (p : ℝ) → z_cut < p := fun p hp hlp => by
    by_cases hz0 : z_cut = 0
    · rw [hz0]; exact hp.pos
    · have hz_pos : (0 : ℝ) < (z_cut : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz0
      have hlt : (z_cut : ℝ) < (p : ℝ) :=
        (Real.log_lt_log_iff hz_pos (by exact_mod_cast hp.pos)).mp (hz_y.trans hlp)
      exact_mod_cast hlt
  have hM0_gt : yl - Delta < M0 := by dsimp [M0]; linarith
  have hQ_pr : ∀ q ∈ SwitchedSourceAndSieveProto.primeLogOpen (yl - Delta)
      (M0 + min W_cap ((M0 - yl) / 2)), q.Prime ∧ 3 ≤ q ∧ z_cut < q := fun q hq => by
    simp only [SwitchedSourceAndSieveProto.primeLogOpen, Finset.mem_filter, Finset.mem_Icc] at hq
    exact ⟨hq.2.1, hq.1.1, hp_gt q hq.2.1 hq.2.2.1⟩
  have h1 := fam_principal_le_of_all_gt hx hb passes _ hF1_val
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp)
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp) hQ_pr
  have h2 := fam_principal_le_of_all_gt hx hb passes _ hF2_val
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 hlp)
    (fun p hp hlp => hp_gt p (Finset.mem_filter.mp hp).2 (hM0_gt.trans hlp)) hQ_pr
  have hcol := SwitchedPrincipalAssemblyProto.zeroMedPair_principal_collapse
    hx hb hy2 hyl_lo hyl_hi hD hW hU hyl2 h3y
  have hR_nn : 0 ≤ R.mass := stoppedRow_true_mass_nonneg passes z_cut
  have htrap_eq : SwitchedSourceAndSieveProto.trapW = SwitchedPrincipalAssemblyProto.trapW := rfl
  simp only [fams, SwitchedSourceAndSieveProto.makeZeroMedPair, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  have hs1 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hs2 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hmul_col := mul_le_mul_of_nonneg_left hcol hR_nn
  refine (add_le_add hs1 hs2).trans ((le_of_eq ?_).trans hmul_col)
  dsimp only [R, M0, large0, SwitchedSourceAndSieveProto.primeLogOpen,
    SwitchedSourceAndSieveProto.SmoothTripleFam.Q_set,
    SwitchedSourceAndSieveProto.SmoothTripleFam.P2, SwitchedSourceAndSieveProto.SmoothTripleFam.P3,
    SwitchedSourceAndSieveProto.SmoothTripleFam.c1, SwitchedSourceAndSieveProto.SmoothTripleFam.lo2,
    SwitchedSourceAndSieveProto.SmoothTripleFam.a2, SwitchedSourceAndSieveProto.SmoothTripleFam.b2,
    SwitchedSourceAndSieveProto.SmoothTripleFam.hi2, SwitchedSourceAndSieveProto.SmoothTripleFam.lo3,
    SwitchedSourceAndSieveProto.SmoothTripleFam.a3, SwitchedSourceAndSieveProto.SmoothTripleFam.b3,
    SwitchedSourceAndSieveProto.SmoothTripleFam.hi3]
  simp only [htrap_eq]; ring
theorem cut_log_bounds {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) / 16 - 2 / Real.exp ((k : ℝ) / 16) ≤ Real.log (CellSpec.cut k : ℝ) ∧
    Real.log (CellSpec.cut k : ℝ) ≤ (k : ℝ) / 16 := by
  have hkR : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have he : Real.exp 1 ≤ Real.exp ((k : ℝ) / 16) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : (2 : ℝ) < Real.exp ((k : ℝ) / 16) := by linarith [Real.exp_one_gt_d9]
  have hfl_le : (CellSpec.cut k : ℝ) ≤ Real.exp ((k : ℝ) / 16) := by
    unfold CellSpec.cut; exact Nat.floor_le (Real.exp_pos _).le
  have hfl_gt : Real.exp ((k : ℝ) / 16) - 1 < (CellSpec.cut k : ℝ) := by
    unfold CellSpec.cut
    have := Nat.lt_floor_add_one (Real.exp ((k : ℝ) / 16)); linarith
  have hcut_pos : (0 : ℝ) < (CellSpec.cut k : ℝ) := by linarith
  constructor
  · have hratio : (1 : ℝ) - 1 / Real.exp ((k : ℝ) / 16) < (CellSpec.cut k : ℝ) / Real.exp ((k : ℝ) / 16) := by
      rw [one_sub_div (Real.exp_pos _).ne', div_lt_div_iff_of_pos_right (Real.exp_pos _)]
      exact hfl_gt
    have hlog_ge : -2 / Real.exp ((k : ℝ) / 16) ≤ Real.log (1 - 1 / Real.exp ((k : ℝ) / 16)) := by
      have ht_pos : 0 < 1 - 1 / Real.exp ((k : ℝ) / 16) := by
        rw [sub_pos, div_lt_one (Real.exp_pos _)]; linarith
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr ht_pos)
      rw [Real.log_inv] at h1
      have hsub : (1 - 1 / Real.exp ((k : ℝ) / 16))⁻¹ - 1 =
          1 / (Real.exp ((k : ℝ) / 16) - 1) := by
        have hne1 : Real.exp ((k : ℝ) / 16) - 1 ≠ 0 := by linarith
        have hne2 : Real.exp ((k : ℝ) / 16) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne1, hne2]; ring
      rw [hsub] at h1
      have h2 : 1 / (Real.exp ((k : ℝ) / 16) - 1) ≤ 2 / Real.exp ((k : ℝ) / 16) := by
        rw [div_le_div_iff₀ (by linarith) (Real.exp_pos _)]; linarith
      rw [neg_div]; linarith
    have hlog_lt := Real.log_lt_log (by rw [sub_pos, div_lt_one (Real.exp_pos _)]; linarith) hratio
    rw [Real.log_div hcut_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_lt
    rw [neg_div] at hlog_ge
    linarith
  · exact (Real.log_le_iff_le_exp hcut_pos).mpr hfl_le
theorem cut_ge_24M {k : ℕ} (hk : 272 ≤ k) : 24154952 ≤ CellSpec.cut k := by
  have h272 : CellSpec.cut 272 = SmallArithmetic.gridCut 272 :=
    SmallArithmetic.gridCut_eq (by decide) (by decide)
  have hval : SmallArithmetic.gridCut 272 = 24154952 := by decide +kernel
  have hkR : (272 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmono : CellSpec.cut 272 ≤ CellSpec.cut k := by
    unfold CellSpec.cut
    exact Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))
  omega
end SwitchedPrincipalBridgeProto
namespace Low25NatLibProto
open Real Finset
open ChenSections.UpperSupportProof ChenSections.UpperMassProof ChenSections.UpperMass
open ChenMidRange ChenMidRange.OrdinaryRows
open scoped BigOperators Classical
def eStepLB : ℕ := 984496437005
theorem expStep_sound :
    (eStepLB : ℝ) / (S12 : ℝ) ≤ Real.exp (-(1 / 64 : ℝ)) ∧
    Real.exp (-(1 / 64 : ℝ)) ≤ (eStepUB : ℝ) / (S12 : ℝ) := by
  have hu0 : (0 : ℝ) ≤ 1 / 64 := by norm_num
  have hu1 : (1 / 64 : ℝ) ≤ 1 := by norm_num
  have hlo := Real.sum_le_exp_of_nonneg hu0 6
  have hhi := Real.exp_bound' hu0 hu1 (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hlo hhi
  have hexp_pos : (0 : ℝ) < Real.exp (1 / 64 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, ← one_div]
  unfold eStepLB eStepUB S12
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hexp_pos]; push_cast; linarith
  · rw [div_le_div_iff₀ hexp_pos (by norm_num)]; push_cast; linarith
private theorem nat_le_divCeil_mul {a b : ℕ} (hb : 0 < b) :
    a ≤ ((a + b - 1) / b) * b := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega
def expPowLB : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, d, acc =>
    if d = 0 then acc
    else
      let acc' := if Nat.mod d 2 = 1 then (acc * base) / S12 else acc
      expPowLB fuel ((base * base) / S12) (d / 2) acc'
def expLB64Pow (d : ℕ) : ℕ :=
  if d < 4096 then expPowLB 12 eStepLB d S12 else 0
private theorem expPowLB_sound : ∀ (fuel base d acc : ℕ) (e A : ℝ),
    0 ≤ e → 0 ≤ A →
    (base : ℝ) / (S12 : ℝ) ≤ e →
    (acc : ℝ) / (S12 : ℝ) ≤ A →
    d < 2 ^ fuel →
    (expPowLB fuel base d acc : ℝ) / (S12 : ℝ) ≤ A * e ^ d := by
  intro fuel
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  induction fuel with
  | zero =>
    intro base d acc e A _ _ _ hA hd
    have hd0 : d = 0 := by omega
    subst hd0; simpa [expPowLB] using hA
  | succ fuel ih =>
    intro base d acc e A he hA0 hbase hacc hd
    unfold expPowLB
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]; simpa using hacc
    · rw [ite_eq_right hd0]
      have hd2 : d / 2 < 2 ^ fuel := by rw [pow_succ'] at hd; omega
      have hdm : 2 * (d / 2) + Nat.mod d 2 = d := Nat.div_add_mod d 2
      have hmlt : Nat.mod d 2 < 2 := Nat.mod_lt d (by decide)
      have hbase2 : (((base * base) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ e ^ 2 := by
        have hfl : (((base * base) / S12 : ℕ) : ℝ) ≤ ((base * base : ℕ) : ℝ) / (S12 : ℝ) := by
          rw [le_div_iff₀ hS12]; exact_mod_cast Nat.div_mul_le_self _ S12
        have h1 : (((base * base) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ ((base : ℝ) / (S12 : ℝ)) * ((base : ℝ) / (S12 : ℝ)) := by
          have h := div_le_div_of_nonneg_right hfl hS12.le; push_cast at h; refine h.trans_eq ?_; ring
        exact h1.trans ((mul_le_mul hbase hbase (by positivity) he).trans_eq (sq e).symm)
      by_cases hmod : Nat.mod d 2 = 1
      · rw [ite_eq_left hmod]
        have hacc' : (((acc * base) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ A * e := by
          have hfl : (((acc * base) / S12 : ℕ) : ℝ) ≤ ((acc * base : ℕ) : ℝ) / (S12 : ℝ) := by
            rw [le_div_iff₀ hS12]; exact_mod_cast Nat.div_mul_le_self _ S12
          have h1 : (((acc * base) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ ((acc : ℝ) / (S12 : ℝ)) * ((base : ℝ) / (S12 : ℝ)) := by
            have h := div_le_div_of_nonneg_right hfl hS12.le; push_cast at h; refine h.trans_eq ?_; ring
          exact h1.trans (mul_le_mul hacc hbase (by positivity) hA0)
        refine (ih ((base * base) / S12) (d / 2) ((acc * base) / S12) (e ^ 2) (A * e)
          (sq_nonneg e) (mul_nonneg hA0 he) hbase2 hacc' hd2).trans_eq ?_
        rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (d / 2) + 1 = d by omega]
      · rw [ite_eq_right hmod]
        refine (ih ((base * base) / S12) (d / 2) acc (e ^ 2) A
          (sq_nonneg e) hA0 hbase2 hacc hd2).trans_eq ?_
        rw [← pow_mul, show 2 * (d / 2) = d by omega]
private theorem expPowUB_sound : ∀ (fuel base d acc : ℕ) (e A : ℝ),
    0 ≤ e → 0 ≤ A →
    e ≤ (base : ℝ) / (S12 : ℝ) →
    A ≤ (acc : ℝ) / (S12 : ℝ) →
    d < 2 ^ fuel →
    A * e ^ d ≤ (expPowUB fuel base d acc : ℝ) / (S12 : ℝ) := by
  intro fuel
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  induction fuel with
  | zero =>
    intro base d acc e A _ _ _ hA hd
    have hd0 : d = 0 := by omega
    subst hd0; simpa [expPowUB] using hA
  | succ fuel ih =>
    intro base d acc e A he hA0 hbase hacc hd
    unfold expPowUB
    by_cases hd0 : d = 0
    · subst hd0; rw [ite_eq_left rfl]; simpa using hacc
    · rw [ite_eq_right hd0]
      have hd2 : d / 2 < 2 ^ fuel := by rw [pow_succ'] at hd; omega
      have hdm : 2 * (d / 2) + Nat.mod d 2 = d := Nat.div_add_mod d 2
      have hmlt : Nat.mod d 2 < 2 := Nat.mod_lt d (by decide)
      have hbase2 : e ^ 2 ≤ (((base * base + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := by
        have hcl : ((base * base : ℕ) : ℝ) / (S12 : ℝ) ≤ (((base * base + S12 - 1) / S12 : ℕ) : ℝ) := by
          rw [div_le_iff₀ hS12]; exact_mod_cast nat_le_divCeil_mul (a := base * base) (b := S12) (by decide)
        have h1 : ((base : ℝ) / (S12 : ℝ)) * ((base : ℝ) / (S12 : ℝ)) ≤ (((base * base + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := by
          have h := div_le_div_of_nonneg_right hcl hS12.le; push_cast at h; refine (le_of_eq ?_).trans h; ring
        exact ((sq e).trans_le (mul_le_mul hbase hbase he (by positivity))).trans h1
      by_cases hmod : Nat.mod d 2 = 1
      · rw [ite_eq_left hmod]
        have hacc' : A * e ≤ (((acc * base + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := by
          have hcl : ((acc * base : ℕ) : ℝ) / (S12 : ℝ) ≤ (((acc * base + S12 - 1) / S12 : ℕ) : ℝ) := by
            rw [div_le_iff₀ hS12]; exact_mod_cast nat_le_divCeil_mul (a := acc * base) (b := S12) (by decide)
          have h1 : ((acc : ℝ) / (S12 : ℝ)) * ((base : ℝ) / (S12 : ℝ)) ≤ (((acc * base + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := by
            have h := div_le_div_of_nonneg_right hcl hS12.le; push_cast at h; refine (le_of_eq ?_).trans h; ring
          exact (mul_le_mul hacc hbase he (by positivity)).trans h1
        have hrew : A * e ^ d = (A * e) * (e ^ 2) ^ (d / 2) := by
          rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (d / 2) + 1 = d by omega]
        rw [hrew]
        exact ih ((base * base + S12 - 1) / S12) (d / 2) ((acc * base + S12 - 1) / S12) (e ^ 2) (A * e)
          (sq_nonneg e) (mul_nonneg hA0 he) hbase2 hacc' hd2
      · rw [ite_eq_right hmod]
        have hrew : A * e ^ d = A * (e ^ 2) ^ (d / 2) := by
          rw [← pow_mul, show 2 * (d / 2) = d by omega]
        rw [hrew]
        exact ih ((base * base + S12 - 1) / S12) (d / 2) acc (e ^ 2) A
          (sq_nonneg e) hA0 hbase2 hacc hd2
theorem expLB64Pow_sound (d : ℕ) :
    (expLB64Pow d : ℝ) / (S12 : ℝ) ≤ Real.exp (-(d : ℝ) / 64) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold expLB64Pow
  by_cases hd : d < 4096
  · rw [ite_eq_left hd]
    have h := expPowLB_sound 12 eStepLB d S12 (Real.exp (-(1 / 64 : ℝ))) 1
      (Real.exp_pos _).le zero_le_one expStep_sound.1 (by rw [div_self hS12.ne']) (by omega)
    refine h.trans_eq ?_
    rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring
  · rw [ite_eq_right hd]; simp [(Real.exp_pos _).le]
theorem expUB64Pow_sound (d : ℕ) :
    Real.exp (-(d : ℝ) / 64) ≤ (expUB64Pow d : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold expUB64Pow
  have hmin : min d 4095 ≤ d := Nat.min_le_left d 4095
  have hlt : min d 4095 < 2 ^ 12 := by omega
  have hle : Real.exp (-(d : ℝ) / 64) ≤ Real.exp (-((min d 4095 : ℕ) : ℝ) / 64) := by
    apply Real.exp_le_exp.mpr
    have : ((min d 4095 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmin
    linarith
  refine hle.trans ?_
  have h := expPowUB_sound 12 eStepUB (min d 4095) S12 (Real.exp (-(1 / 64 : ℝ))) 1
    (Real.exp_pos _).le zero_le_one expStep_sound.2 (by rw [div_self hS12.ne']) hlt
  refine (le_of_eq ?_).trans h
  rw [one_mul, ← Real.exp_nat_mul]; congr 1; ring
private theorem expLuts_ok :
    (List.range 16).all (fun r =>
      decide (eLB0 r ≤ expLB64Pow r ∧ eLB1 r ≤ expLB64Pow (16 * r) ∧ eLB2 r ≤ expLB64Pow (256 * r) ∧
        expUB64Pow r ≤ eUB0 r ∧ expUB64Pow (16 * r) ≤ eUB1 r ∧ expUB64Pow (256 * r) ≤ eUB2 r)) = true := by
  decide +kernel
theorem expLB64_sound (d : ℕ) :
    (expLB64 d : ℝ) / (S12 : ℝ) ≤ Real.exp (-(d : ℝ) / 64) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold expLB64
  by_cases hd : d < 4096
  · rw [ite_eq_left hd]
    set r0 := Nat.mod d 16
    set q1 := d / 16
    set r1 := Nat.mod q1 16
    set r2 := q1 / 16
    have hr0 : r0 < 16 := Nat.mod_lt d (by decide)
    have hr1 : r1 < 16 := Nat.mod_lt q1 (by decide)
    have hr2 : r2 < 16 := by
      have h1 : 16 * q1 + r0 = d := Nat.div_add_mod d 16
      have h2 : 16 * r2 + r1 = q1 := Nat.div_add_mod q1 16
      omega
    have hd_eq : d = r0 + 16 * r1 + 256 * r2 := by
      have h1 : 16 * q1 + r0 = d := Nat.div_add_mod d 16
      have h2 : 16 * r2 + r1 = q1 := Nat.div_add_mod q1 16
      omega
    have h0 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r0 (List.mem_range.mpr hr0))
    have h1 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r1 (List.mem_range.mpr hr1))
    have h2 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r2 (List.mem_range.mpr hr2))
    have hl0 : (eLB0 r0 : ℝ) / (S12 : ℝ) ≤ Real.exp (-(r0 : ℝ) / 64) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast h0.1) hS12.le).trans (expLB64Pow_sound r0)
    have hl1 : (eLB1 r1 : ℝ) / (S12 : ℝ) ≤ Real.exp (-((16 * r1 : ℕ) : ℝ) / 64) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast h1.2.1) hS12.le).trans (expLB64Pow_sound (16 * r1))
    have hl2 : (eLB2 r2 : ℝ) / (S12 : ℝ) ≤ Real.exp (-((256 * r2 : ℕ) : ℝ) / 64) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast h2.2.2.1) hS12.le).trans (expLB64Pow_sound (256 * r2))
    have hfl : ∀ a b : ℕ, (((a * b) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤ ((a : ℝ) / (S12 : ℝ)) * ((b : ℝ) / (S12 : ℝ)) := fun a b => by
      have h' : (((a * b) / S12 : ℕ) : ℝ) ≤ ((a * b : ℕ) : ℝ) / (S12 : ℝ) := by
        rw [le_div_iff₀ hS12]; exact_mod_cast Nat.div_mul_le_self _ S12
      have hd' := div_le_div_of_nonneg_right h' hS12.le
      push_cast at hd'; refine hd'.trans_eq ?_; ring
    have hp01 : (((eLB0 r0 * eLB1 r1) / S12 : ℕ) : ℝ) / (S12 : ℝ) ≤
        Real.exp (-((r0 + 16 * r1 : ℕ) : ℝ) / 64) := by
      refine (hfl _ _).trans ((mul_le_mul hl0 hl1 (by positivity) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]; congr 1; push_cast; ring
    by_cases hz : r2 = 0
    · rw [ite_eq_left hz]
      refine hp01.trans_eq ?_; congr 1
      have : d = r0 + 16 * r1 := by omega
      rw [this]
    · rw [ite_eq_right hz]
      refine (hfl _ _).trans ((mul_le_mul hp01 hl2 (by positivity) (Real.exp_pos _).le).trans_eq ?_)
      rw [← Real.exp_add]; congr 1; rw [hd_eq]; push_cast; ring
  · rw [ite_eq_right hd]; simp [(Real.exp_pos _).le]
theorem expUB64_sound (d : ℕ) :
    Real.exp (-(d : ℝ) / 64) ≤ (expUB64 d : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  unfold expUB64
  set m := min d 4095
  have hmd : m ≤ d := Nat.min_le_left d 4095
  have hmlt : m < 4096 := by have := Nat.min_le_right d 4095; omega
  have hle : Real.exp (-(d : ℝ) / 64) ≤ Real.exp (-(m : ℝ) / 64) := by
    apply Real.exp_le_exp.mpr
    have : (m : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
    linarith
  refine hle.trans ?_
  set r0 := Nat.mod m 16
  set q1 := m / 16
  set r1 := Nat.mod q1 16
  set r2 := q1 / 16
  have hr0 : r0 < 16 := Nat.mod_lt m (by decide)
  have hr1 : r1 < 16 := Nat.mod_lt q1 (by decide)
  have hr2 : r2 < 16 := by
    have h1 : 16 * q1 + r0 = m := Nat.div_add_mod m 16
    have h2 : 16 * r2 + r1 = q1 := Nat.div_add_mod q1 16
    omega
  have hm_eq : m = r0 + 16 * r1 + 256 * r2 := by
    have h1 : 16 * q1 + r0 = m := Nat.div_add_mod m 16
    have h2 : 16 * r2 + r1 = q1 := Nat.div_add_mod q1 16
    omega
  have h0 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r0 (List.mem_range.mpr hr0))
  have h1 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r1 (List.mem_range.mpr hr1))
  have h2 := of_decide_eq_true (List.all_eq_true.mp expLuts_ok r2 (List.mem_range.mpr hr2))
  have hu0 : Real.exp (-(r0 : ℝ) / 64) ≤ (eUB0 r0 : ℝ) / (S12 : ℝ) :=
    (expUB64Pow_sound r0).trans (div_le_div_of_nonneg_right (by exact_mod_cast h0.2.2.2.1) hS12.le)
  have hu1 : Real.exp (-((16 * r1 : ℕ) : ℝ) / 64) ≤ (eUB1 r1 : ℝ) / (S12 : ℝ) :=
    (expUB64Pow_sound (16 * r1)).trans (div_le_div_of_nonneg_right (by exact_mod_cast h1.2.2.2.2.1) hS12.le)
  have hu2 : Real.exp (-((256 * r2 : ℕ) : ℝ) / 64) ≤ (eUB2 r2 : ℝ) / (S12 : ℝ) :=
    (expUB64Pow_sound (256 * r2)).trans (div_le_div_of_nonneg_right (by exact_mod_cast h2.2.2.2.2.2) hS12.le)
  have hcl : ∀ a b : ℕ, ((a : ℝ) / (S12 : ℝ)) * ((b : ℝ) / (S12 : ℝ)) ≤ (((a * b + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := fun a b => by
    have h' : ((a * b : ℕ) : ℝ) / (S12 : ℝ) ≤ (((a * b + S12 - 1) / S12 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hS12]; exact_mod_cast nat_le_divCeil_mul (a := a * b) (b := S12) (by decide)
    have hd' := div_le_div_of_nonneg_right h' hS12.le
    push_cast at hd'; refine (le_of_eq ?_).trans hd'; ring
  have hp01 : Real.exp (-((r0 + 16 * r1 : ℕ) : ℝ) / 64) ≤
      (((eUB0 r0 * eUB1 r1 + S12 - 1) / S12 : ℕ) : ℝ) / (S12 : ℝ) := by
    have hrew : Real.exp (-((r0 + 16 * r1 : ℕ) : ℝ) / 64) =
        Real.exp (-(r0 : ℝ) / 64) * Real.exp (-((16 * r1 : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hrew]
    exact (mul_le_mul hu0 hu1 (Real.exp_pos _).le (by positivity)).trans (hcl _ _)
  by_cases hz : r2 = 0
  · rw [ite_eq_left hz]
    refine (le_of_eq ?_).trans hp01
    congr 1; congr 1; congr 1
    exact_mod_cast (show m = r0 + 16 * r1 by omega)
  · rw [ite_eq_right hz]
    have hrew : Real.exp (-(m : ℝ) / 64) =
        Real.exp (-((r0 + 16 * r1 : ℕ) : ℝ) / 64) * Real.exp (-((256 * r2 : ℕ) : ℝ) / 64) := by
      rw [← Real.exp_add]; congr 1; rw [hm_eq]; push_cast; ring
    rw [hrew]
    exact (mul_le_mul hp01 hu2 (Real.exp_pos _).le (by positivity)).trans (hcl _ _)
theorem divCeil_sound {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (divCeil a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast nat_le_divCeil_mul hb
theorem divFloor_sound {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b
private theorem errLuts_ok :
    (List.range 33).all (fun m =>
      let u := 1024 + 32 * m
      decide (errPkNat12Raw u 1 ≤ ep1Lut m ∧ errPkNat12Raw u 2 ≤ ep2Lut m ∧
        errQkNat12Raw u 1 ≤ eq1Lut m ∧ errQkNat12Raw u 2 ≤ eq2Lut m)) = true := by
  decide +kernel
private theorem mul_exp_neg_half_anti' {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * Real.exp (-(1 / 2 : ℝ) * b) ≤ a * Real.exp (-(1 / 2 : ℝ) * a) := by
  have ha0 : 0 < a := by linarith
  have hexp : 1 + (b - a) / 2 ≤ Real.exp ((b - a) / 2) := by linarith [Real.add_one_le_exp ((b - a) / 2)]
  have hstep : b ≤ a * Real.exp ((b - a) / 2) :=
    (by nlinarith : b ≤ a * (1 + (b - a) / 2)).trans (mul_le_mul_of_nonneg_left hexp ha0.le)
  refine (mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(1 / 2 : ℝ) * b)).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]; congr 2; ring
private theorem sq_mul_exp_neg_half_anti' {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) :
    b ^ 2 * Real.exp (-(1 / 2 : ℝ) * b) ≤ a ^ 2 * Real.exp (-(1 / 2 : ℝ) * a) := by
  have h1 : b * Real.exp (-(1 / 4 : ℝ) * b) ≤ a * Real.exp (-(1 / 4 : ℝ) * a) := by
    have ha0 : 0 < a := by linarith
    have hexp : 1 + (b - a) / 4 ≤ Real.exp ((b - a) / 4) := by linarith [Real.add_one_le_exp ((b - a) / 4)]
    have hstep : b ≤ a * Real.exp ((b - a) / 4) :=
      (by nlinarith : b ≤ a * (1 + (b - a) / 4)).trans (mul_le_mul_of_nonneg_left hexp ha0.le)
    refine (mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(1 / 4 : ℝ) * b)).le).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsq := pow_le_pow_left₀ (mul_nonneg (by linarith) (Real.exp_pos _).le) h1 2
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hsq
  convert hsq using 2 <;> congr 1 <;> ring
private theorem errPk_errQk_Raw_sound {u64 : ℕ} {u : ℝ} (hu16 : 1024 ≤ u64)
    (hlo : (u64 : ℝ) / 64 ≤ u) (k : ℕ) :
    (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * u / 25 * Real.exp (-(1 / 2 : ℝ) * u) +
      2 * Real.exp (-((k : ℝ) + 1) * (u - 8)) ≤ (errPkNat12Raw u64 k : ℝ) / (S12 : ℝ) ∧
    (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * u ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * u) +
      2 * Real.exp (-((k : ℝ) + 1) * (u - 8)) ≤ (errQkNat12Raw u64 k : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  have hu64R : (1024 : ℝ) ≤ (u64 : ℝ) := by exact_mod_cast hu16
  have hu_lo_ge16 : (16 : ℝ) ≤ (u64 : ℝ) / 64 := by linarith
  have he1 : Real.exp (-(1 / 2 : ℝ) * ((u64 : ℝ) / 64)) ≤ (expUB64Pow (u64 / 2) : ℝ) / (S12 : ℝ) := by
    have hdiv : ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) / 2 := by
      have : 2 * (u64 / 2) ≤ u64 := Nat.mul_div_le u64 2
      have : (2 : ℝ) * ((u64 / 2 : ℕ) : ℝ) ≤ (u64 : ℝ) := by exact_mod_cast this
      linarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans (expUB64Pow_sound (u64 / 2))
  have he2 : Real.exp (-((k : ℝ) + 1) * (u - 8)) ≤ (expUB64Pow ((k + 1) * (u64 - 512)) : ℝ) / (S12 : ℝ) := by
    have hsub : (((k + 1) * (u64 - 512) : ℕ) : ℝ) / 64 = ((k : ℝ) + 1) * ((u64 : ℝ) / 64 - 8) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 512 ≤ u64)]; push_cast; ring
    have hle : -((k : ℝ) + 1) * (u - 8) ≤ -(((k + 1) * (u64 - 512) : ℕ) : ℝ) / 64 := by
      rw [neg_div, hsub]; nlinarith
    exact (Real.exp_le_exp.mpr hle).trans (expUB64Pow_sound _)
  have hk2 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  constructor
  · have h1 := mul_exp_neg_half_anti' (by linarith) hlo
    have h2 : u * Real.exp (-(1 / 2 : ℝ) * u) ≤ ((u64 : ℝ) / 64) * ((expUB64Pow (u64 / 2) : ℝ) / (S12 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left he1 (by linarith))
    have hc : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25 = (4 * (k : ℝ) + 1) / ((2 * (k : ℝ) + 1) * 25) := by
      field_simp [hk2.ne']; ring
    have ht1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * u / 25 * Real.exp (-(1 / 2 : ℝ) * u) ≤
        ((divCeil ((4 * k + 1) * u64 * expUB64Pow (u64 / 2)) ((2 * k + 1) * 1600) : ℕ) : ℝ) / (S12 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25)
      have hrew : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * u / 25 * Real.exp (-(1 / 2 : ℝ) * u) =
          (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) / 25 * (u * Real.exp (-(1 / 2 : ℝ) * u)) := by ring
      rw [hrew]; refine hm.trans ?_
      rw [hc]
      have hceil := divCeil_sound (a := (4 * k + 1) * u64 * expUB64Pow (u64 / 2)) (b := (2 * k + 1) * 1600) (by positivity)
      have h3 := div_le_div_of_nonneg_right hceil hS12.le
      refine (le_of_eq ?_).trans h3
      push_cast; field_simp [hk2.ne', hS12.ne']; ring
    unfold errPkNat12Raw; dsimp only; rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add ht1 (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he2 (by norm_num))
  · have h1 := sq_mul_exp_neg_half_anti' (by linarith) hlo
    have h2 : u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u) ≤ ((u64 : ℝ) / 64) ^ 2 * ((expUB64Pow (u64 / 2) : ℝ) / (S12 : ℝ)) :=
      h1.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
    have hc : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25 =
        (82 * (k : ℝ) + 21) / (20 * (2 * (k : ℝ) + 1) * 25) := by
      field_simp [hk2.ne']; ring
    have ht1 : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * u ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * u) ≤
        ((divCeil ((82 * k + 21) * u64 * u64 * expUB64Pow (u64 / 2)) (20 * (2 * k + 1) * 4096 * 25) : ℕ) : ℝ) / (S12 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25)
      have hrew : (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * u ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * u) =
          (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) / 25 * (u ^ 2 * Real.exp (-(1 / 2 : ℝ) * u)) := by ring
      rw [hrew]; refine hm.trans ?_
      rw [hc]
      have hceil := divCeil_sound (a := (82 * k + 21) * u64 * u64 * expUB64Pow (u64 / 2))
        (b := 20 * (2 * k + 1) * 4096 * 25) (by positivity)
      have h3 := div_le_div_of_nonneg_right hceil hS12.le
      refine (le_of_eq ?_).trans h3
      push_cast; field_simp [hk2.ne', hS12.ne']; ring
    unfold errQkNat12Raw; dsimp only; rw [Nat.cast_add, add_div, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add ht1 (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he2 (by norm_num))
theorem errPk_errQk_Nat12_sound {u64 : ℕ} {u : ℝ} (hu16 : 1024 ≤ u64)
    (hlo : (u64 : ℝ) / 64 ≤ u) (k : ℕ) :
    (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1)) * u / 25 * Real.exp (-(1 / 2 : ℝ) * u) +
      2 * Real.exp (-((k : ℝ) + 1) * (u - 8)) ≤ (errPkNat12 u64 k : ℝ) / (S12 : ℝ) ∧
    (1 + 2 * (k : ℝ) / (2 * (k : ℝ) + 1) + 1 / 20) * u ^ 2 / 25 * Real.exp (-(1 / 2 : ℝ) * u) +
      2 * Real.exp (-((k : ℝ) + 1) * (u - 8)) ≤ (errQkNat12 u64 k : ℝ) / (S12 : ℝ) := by
  have hS12 : (0 : ℝ) < (S12 : ℝ) := by unfold S12; norm_num
  set m := min 32 ((u64 - 1024) / 32)
  have hm33 : m < 33 := by have := Nat.min_le_left 32 ((u64 - 1024) / 32); omega
  set u0 := 1024 + 32 * m
  have hu0_le : u0 ≤ u64 := by
    have h1 : m ≤ (u64 - 1024) / 32 := Nat.min_le_right 32 _
    have h2 : 32 * ((u64 - 1024) / 32) ≤ u64 - 1024 := Nat.mul_div_le _ 32
    omega
  have hlo0 : (u0 : ℝ) / 64 ≤ u := by
    have : (u0 : ℝ) ≤ (u64 : ℝ) := by exact_mod_cast hu0_le
    linarith
  have hraw0 := errPk_errQk_Raw_sound (u64 := u0) (by omega) hlo0 k
  have hok := of_decide_eq_true (List.all_eq_true.mp errLuts_ok m (List.mem_range.mpr hm33))
  unfold errPkNat12 errQkNat12
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte]
    exact ⟨hraw0.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.1) hS12.le),
      hraw0.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2.2.1) hS12.le)⟩
  · by_cases hk2 : k = 2
    · subst hk2
      simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
      exact ⟨hraw0.1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2.1) hS12.le),
        hraw0.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hok.2.2.2) hS12.le)⟩
    · simp only [hk1, hk2, ↓reduceIte]
      exact errPk_errQk_Raw_sound hu16 hlo k
end Low25NatLibProto
namespace MidZoneSwarDp
open Real Finset
open ChenMidRange ChenMidRange.OrdinaryRows ChenSections.UpperSupportProof
open SwitchedFold19Proto SwitchedHead19TableProto
def slot (x k : ℕ) : ℕ := (x / B ^ k) % B
private theorem add_mul_lt_mul_of_lt {u v m n : ℕ} (hu : u < m) (hv : v < n) :
    u + m * v < m * n :=
  calc u + m * v < m + m * v := Nat.add_lt_add_right hu (m * v)
    _ = m * (v + 1) := by ring
    _ ≤ m * n := Nat.mul_le_mul_left m hv
theorem B_pos : 0 < B := by unfold B; positivity
theorem S_pos : 0 < S := by unfold S; decide
theorem S_ge_one : 1 ≤ S := by unfold S; decide
theorem S_eq_pow2 : S = 2 ^ 32 := by unfold S; norm_num
theorem S_TAIL_eq_pow2 : S_TAIL = 2 ^ 64 := rfl
theorem B_eq_pow2 : B = 2 ^ 128 := rfl
theorem B_eq_S_mul : B = S * 2 ^ 96 := by rw [B_eq_pow2, S_eq_pow2, ← pow_add]
theorem KEEP_MASK_eq : KEEP_MASK = 2 ^ 96 - 1 := rfl
theorem KEEP_MASK_lt_B : KEEP_MASK < B := by
  rw [KEEP_MASK_eq, B_eq_pow2]
  exact lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by decide))
theorem pow96_lt_B : 2 ^ 96 < B := by
  rw [B_eq_pow2]; exact Nat.pow_lt_pow_right (by decide) (by decide)
theorem one_lt_B : 1 < B := by
  rw [B_eq_pow2]; exact Nat.one_lt_pow (by decide) (by decide)
theorem shiftRight_128_eq_div_B_pow (x d : ℕ) : x >>> (d * 128) = x / B ^ d := by
  rw [Nat.shiftRight_eq_div_pow, B_eq_pow2, ← pow_mul, mul_comm]
theorem shiftLeft_128_eq_mul_B_pow (x d : ℕ) : x <<< (d * 128) = x * B ^ d := by
  rw [Nat.shiftLeft_eq, B_eq_pow2, ← pow_mul, mul_comm d 128]
theorem shiftLeft_128_one (x : ℕ) : x <<< 128 = x * B := by
  rw [Nat.shiftLeft_eq, B_eq_pow2]
theorem shiftRight_32_eq_div_S (x : ℕ) : x >>> 32 = x / S := by
  rw [Nat.shiftRight_eq_div_pow, S_eq_pow2]
theorem shiftRight_64_eq_div_STAIL (x : ℕ) : x >>> 64 = x / S_TAIL := by
  rw [Nat.shiftRight_eq_div_pow, S_TAIL_eq_pow2]
theorem slotShift_eq_slot (x k : ℕ) : slotShift x k = slot x k := by
  unfold slotShift slot
  rw [shiftRight_128_eq_div_B_pow]
theorem slot_zero (x : ℕ) : slot x 0 = x % B := by
  simp [slot]
theorem slot_succ (x k : ℕ) : slot x (k + 1) = slot (x / B) k := by
  unfold slot
  rw [pow_succ', Nat.div_div_eq_div_mul]
theorem slot_of_lt_B_pow {K x k : ℕ} (hx : x < B ^ (K + 1)) (hk : K < k) :
    slot x k = 0 := by
  unfold slot
  have hpow : B ^ (K + 1) ≤ B ^ k := Nat.pow_le_pow_right B_pos (by omega)
  rw [Nat.div_eq_of_lt (hx.trans_le hpow), Nat.zero_mod]
private theorem div_B_lt {K x : ℕ} (hx : x < B ^ (K + 1)) : x / B < B ^ K := by
  rw [Nat.div_lt_iff_lt_mul B_pos, ← pow_succ]
  exact hx
private theorem eq_mod_add_B_mul_div (x : ℕ) : x = x % B + B * (x / B) := by
  rw [add_comm]; exact (Nat.div_add_mod x B).symm
private theorem mkMaskAux_spec (val n acc : ℕ) :
    mkMaskAux val n acc = acc * B ^ n + mkMaskAux val n 0 := by
  induction n generalizing acc with
  | zero => simp [mkMaskAux]
  | succ m ih =>
    simp only [mkMaskAux, shiftLeft_128_one, zero_mul, zero_add]
    rw [ih (acc * B + val), ih val, pow_succ']
    ring
theorem mkMaskAux_succ_zero (val n : ℕ) :
    mkMaskAux val (n + 1) 0 = val + B * mkMaskAux val n 0 := by
  induction n with
  | zero => simp [mkMaskAux, shiftLeft_128_one]
  | succ m ih =>
    have hstep : ∀ k, mkMaskAux val (k + 1) 0 = val * B ^ k + mkMaskAux val k 0 := fun k => by
      simp only [mkMaskAux, shiftLeft_128_one, zero_mul, zero_add]
      exact mkMaskAux_spec val k val
    calc mkMaskAux val (m + 2) 0
        = val * B ^ (m + 1) + mkMaskAux val (m + 1) 0 := hstep (m + 1)
      _ = val * B ^ (m + 1) + (val + B * mkMaskAux val m 0) := by rw [ih]
      _ = val + B * (val * B ^ m + mkMaskAux val m 0) := by rw [pow_succ']; ring
      _ = val + B * mkMaskAux val (m + 1) 0 := by rw [← hstep m]
theorem mkMask_eq_mul_ones (K val : ℕ) : mkMask K val = val * mkOnes K := by
  unfold mkOnes mkMask
  induction K with
  | zero => simp [mkMaskAux, shiftLeft_128_one]
  | succ m ih =>
    rw [mkMaskAux_succ_zero val (m + 1), mkMaskAux_succ_zero 1 (m + 1), ih]
    ring
theorem mkMask_lt {K val : ℕ} (hv : val < B) : mkMask K val < B ^ (K + 1) := by
  unfold mkMask
  induction K with
  | zero => simp [mkMaskAux, shiftLeft_128_one, hv]
  | succ m ih =>
    rw [mkMaskAux_succ_zero, pow_succ']
    exact add_mul_lt_mul_of_lt hv ih
theorem slot_mkMask {K val : ℕ} (hv : val < B) (k : ℕ) :
    slot (mkMask K val) k = if k ≤ K then val else 0 := by
  unfold mkMask
  induction K generalizing k with
  | zero =>
    simp only [mkMaskAux, shiftLeft_128_one, zero_mul, zero_add]
    cases k with
    | zero => simp [slot, Nat.mod_eq_of_lt hv]
    | succ k' =>
      rw [ite_eq_right (by omega : ¬ (k' + 1 ≤ 0))]
      have h1 : val < B ^ (k' + 1) := hv.trans_le (Nat.le_self_pow (by omega) B)
      simp [slot, Nat.div_eq_of_lt h1]
  | succ m ih =>
    rw [mkMaskAux_succ_zero]
    cases k with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, slot_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
    | succ k' =>
      rw [slot_succ, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hv, zero_add]
      have h := ih k'
      have hiff : k' + 1 ≤ m + 1 ↔ k' ≤ m := by omega
      by_cases hc : k' ≤ m
      · rw [ite_eq_left hc] at h; rw [ite_eq_left (hiff.mpr hc)]; exact h
      · rw [ite_eq_right hc] at h; rw [ite_eq_right (mt hiff.mp hc)]; exact h
theorem slot_add_no_carry {K a b : ℕ}
    (ha : a < B ^ (K + 1)) (hb : b < B ^ (K + 1))
    (hnc : ∀ k ≤ K, slot a k + slot b k < B) :
    a + b < B ^ (K + 1) ∧ ∀ k, slot (a + b) k = slot a k + slot b k := by
  induction K generalizing a b with
  | zero =>
    rw [pow_one] at ha hb
    have h0 := hnc 0 le_rfl
    rw [slot_zero, slot_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h0
    refine ⟨by rw [pow_one]; exact h0, fun k => ?_⟩
    cases k with
    | zero =>
      rw [slot_zero, slot_zero, slot_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt h0]
    | succ k' =>
      have hB : B ≤ B ^ (k' + 1) := Nat.le_self_pow (by omega) B
      simp [slot, Nat.div_eq_of_lt (ha.trans_le hB), Nat.div_eq_of_lt (hb.trans_le hB),
        Nat.div_eq_of_lt (h0.trans_le hB)]
  | succ m ih =>
    have h0 := hnc 0 (Nat.zero_le _)
    rw [slot_zero, slot_zero] at h0
    have hda : a / B < B ^ (m + 1) := div_B_lt ha
    have hdb : b / B < B ^ (m + 1) := div_B_lt hb
    have hnc' : ∀ k ≤ m, slot (a / B) k + slot (b / B) k < B := fun k hk => by
      rw [← slot_succ, ← slot_succ]; exact hnc (k + 1) (by omega)
    obtain ⟨hsum_lt, hslot_d⟩ := ih hda hdb hnc'
    have hrew : a + b = (a % B + b % B) + B * (a / B + b / B) := by
      have hae := eq_mod_add_B_mul_div a
      have hbe := eq_mod_add_B_mul_div b
      calc a + b = (a % B + B * (a / B)) + (b % B + B * (b / B)) := by rw [← hae, ← hbe]
        _ = (a % B + b % B) + B * (a / B + b / B) := by ring
    have hmod : (a + b) % B = a % B + b % B := by
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (a + b) / B = a / B + b / B := by
      rw [hrew, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt h0, zero_add]
    refine ⟨?_, fun k => ?_⟩
    · rw [hrew, pow_succ']; exact add_mul_lt_mul_of_lt h0 hsum_lt
    · cases k with
      | zero => rw [slot_zero, slot_zero, slot_zero, hmod]
      | succ k' => rw [slot_succ, slot_succ, slot_succ, hdiv]; exact hslot_d k'
theorem slot_sub_no_borrow {K a b : ℕ}
    (ha : a < B ^ (K + 1)) (hb : b < B ^ (K + 1))
    (hle : ∀ k ≤ K, slot b k ≤ slot a k) :
    b ≤ a ∧ a - b < B ^ (K + 1) ∧ ∀ k, slot (a - b) k = slot a k - slot b k := by
  induction K generalizing a b with
  | zero =>
    rw [pow_one] at ha hb
    have h0 := hle 0 le_rfl
    rw [slot_zero, slot_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h0
    have hlt : a - b < B := lt_of_le_of_lt (Nat.sub_le a b) ha
    refine ⟨h0, by rw [pow_one]; exact hlt, fun k => ?_⟩
    cases k with
    | zero =>
      rw [slot_zero, slot_zero, slot_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlt]
    | succ k' =>
      have hB : B ≤ B ^ (k' + 1) := Nat.le_self_pow (by omega) B
      simp [slot, Nat.div_eq_of_lt (ha.trans_le hB), Nat.div_eq_of_lt (hb.trans_le hB),
        Nat.div_eq_of_lt (hlt.trans_le hB)]
  | succ m ih =>
    have h0 := hle 0 (Nat.zero_le _)
    rw [slot_zero, slot_zero] at h0
    have hda : a / B < B ^ (m + 1) := div_B_lt ha
    have hdb : b / B < B ^ (m + 1) := div_B_lt hb
    have hle' : ∀ k ≤ m, slot (b / B) k ≤ slot (a / B) k := fun k hk => by
      rw [← slot_succ, ← slot_succ]; exact hle (k + 1) (by omega)
    obtain ⟨hbd, hsub_lt, hslot_d⟩ := ih hda hdb hle'
    have hae := eq_mod_add_B_mul_div a
    have hbe := eq_mod_add_B_mul_div b
    have hba : b ≤ a := by
      rw [hae, hbe]
      exact Nat.add_le_add h0 (Nat.mul_le_mul_left B hbd)
    have hrew : a - b = (a % B - b % B) + B * (a / B - b / B) := by
      have hm : B * (a / B - b / B) + B * (b / B) = B * (a / B) := by
        rw [← mul_add, Nat.sub_add_cancel hbd]
      have hr : (a % B - b % B) + b % B = a % B := Nat.sub_add_cancel h0
      have hsum : ((a % B - b % B) + B * (a / B - b / B)) + b = a := by
        calc ((a % B - b % B) + B * (a / B - b / B)) + b
            = ((a % B - b % B) + B * (a / B - b / B)) + (b % B + B * (b / B)) := by rw [← hbe]
          _ = ((a % B - b % B) + b % B) + (B * (a / B - b / B) + B * (b / B)) := by ring
          _ = a % B + B * (a / B) := by rw [hr, hm]
          _ = a := hae.symm
      exact (Nat.eq_sub_of_add_eq hsum).symm
    have hmod_lt : a % B - b % B < B := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt a B_pos)
    have hmod : (a - b) % B = a % B - b % B := by
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
    have hdiv : (a - b) / B = a / B - b / B := by
      rw [hrew, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hmod_lt, zero_add]
    refine ⟨hba, ?_, fun k => ?_⟩
    · rw [hrew, pow_succ']; exact add_mul_lt_mul_of_lt hmod_lt hsub_lt
    · cases k with
      | zero => rw [slot_zero, slot_zero, slot_zero, hmod]
      | succ k' => rw [slot_succ, slot_succ, slot_succ, hdiv]; exact hslot_d k'
theorem slot_mul_scalar_no_carry {K c a : ℕ}
    (ha : a < B ^ (K + 1)) (hnc : ∀ k ≤ K, c * slot a k < B) :
    c * a < B ^ (K + 1) ∧ ∀ k, slot (c * a) k = c * slot a k := by
  induction K generalizing a with
  | zero =>
    rw [pow_one] at ha
    have h0 := hnc 0 le_rfl
    rw [slot_zero, Nat.mod_eq_of_lt ha] at h0
    refine ⟨by rw [pow_one]; exact h0, fun k => ?_⟩
    cases k with
    | zero =>
      rw [slot_zero, slot_zero, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h0]
    | succ k' =>
      have hB : B ≤ B ^ (k' + 1) := Nat.le_self_pow (by omega) B
      simp [slot, Nat.div_eq_of_lt (ha.trans_le hB), Nat.div_eq_of_lt (h0.trans_le hB)]
  | succ m ih =>
    have h0 := hnc 0 (Nat.zero_le _)
    rw [slot_zero] at h0
    have hda : a / B < B ^ (m + 1) := div_B_lt ha
    have hnc' : ∀ k ≤ m, c * slot (a / B) k < B := fun k hk => by
      rw [← slot_succ]; exact hnc (k + 1) (by omega)
    obtain ⟨hmul_lt, hslot_d⟩ := ih hda hnc'
    have hrew : c * a = c * (a % B) + B * (c * (a / B)) := by
      have hae := eq_mod_add_B_mul_div a
      calc c * a = c * (a % B + B * (a / B)) := congrArg (c * ·) hae
        _ = c * (a % B) + B * (c * (a / B)) := by ring
    have hmod : (c * a) % B = c * (a % B) := by
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    have hdiv : (c * a) / B = c * (a / B) := by
      rw [hrew, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt h0, zero_add]
    refine ⟨?_, fun k => ?_⟩
    · rw [hrew, pow_succ']; exact add_mul_lt_mul_of_lt h0 hmul_lt
    · cases k with
      | zero => rw [slot_zero, slot_zero, hmod]
      | succ k' => rw [slot_succ, slot_succ, hdiv]; exact hslot_d k'
theorem slot_div_pow_B (x d k : ℕ) : slot (x / B ^ d) k = slot x (k + d) := by
  unfold slot
  rw [Nat.div_div_eq_div_mul, ← pow_add, add_comm]
theorem slot_mul_pow_B (x d k : ℕ) :
    slot (x * B ^ d) k = if d ≤ k then slot x (k - d) else 0 := by
  unfold slot
  by_cases h : d ≤ k
  · rw [ite_eq_left h]
    have hpow : B ^ k = B ^ d * B ^ (k - d) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (pow_pos B_pos d)]
  · rw [ite_eq_right h]
    have hpow : B ^ d = B ^ k * B ^ (d - k) := by rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, mul_comm x (B ^ k), mul_assoc,
      Nat.mul_div_cancel_left _ (pow_pos B_pos k)]
    have hpow2 : B ^ (d - k) = B * B ^ (d - k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hpow2, ← mul_assoc, mul_comm x B, mul_assoc, Nat.mul_mod_right]
private theorem testBit_add_mul_pow2 {n a b i : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n * b).testBit i = if i < n then a.testBit i else b.testBit (i - n) := by
  by_cases hi : i < n
  · rw [ite_eq_left hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by rw [← pow_add]; congr 1; omega
    have hp2 : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by rw [← pow_succ']; congr 1; omega
    have hdiv : (a + 2 ^ n * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (n - i - 1) * b) := by
      rw [hp, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), hp2]; ring
    rw [hdiv, Nat.add_mul_mod_self_left]
  · rw [ite_eq_right hi, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ i = 2 ^ n * 2 ^ (i - n) := by rw [← pow_add]; congr 1; omega
    rw [hp, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]
private theorem land_split_pow2 {n a b c d : ℕ} (ha : a < 2 ^ n) (hc : c < 2 ^ n) :
    Nat.land (a + 2 ^ n * b) (c + 2 ^ n * d) = Nat.land a c + 2 ^ n * Nat.land b d := by
  have hac : (a &&& c) < 2 ^ n := lt_of_le_of_lt (Nat.and_le_left (n := a) (m := c)) ha
  apply Nat.eq_of_testBit_eq; intro i
  change ((a + 2 ^ n * b) &&& (c + 2 ^ n * d)).testBit i = ((a &&& c) + 2 ^ n * (b &&& d)).testBit i
  rw [Nat.testBit_and, testBit_add_mul_pow2 ha, testBit_add_mul_pow2 hc, testBit_add_mul_pow2 hac]
  split_ifs <;> simp [Nat.testBit_and]
theorem land_lt_pow2_mask (x m : ℕ) : Nat.land x (2 ^ m - 1) = x % 2 ^ m :=
  Nat.and_two_pow_sub_one_eq_mod x m
theorem land_maskAll_lt (K x : ℕ) : Nat.land x (B ^ (K + 1) - 1) < B ^ (K + 1) := by
  have hBpow : B ^ (K + 1) = 2 ^ ((K + 1) * 128) := by
    rw [B_eq_pow2, ← pow_mul, mul_comm]
  rw [hBpow, land_lt_pow2_mask]
  exact Nat.mod_lt x (by positivity)
theorem slot_land_maskAll {K x : ℕ} (k : ℕ) :
    slot (Nat.land x (B ^ (K + 1) - 1)) k = if k ≤ K then slot x k else 0 := by
  have hBpow : B ^ (K + 1) = 2 ^ ((K + 1) * 128) := by
    rw [B_eq_pow2, ← pow_mul, mul_comm]
  rw [hBpow, land_lt_pow2_mask, ← hBpow]
  by_cases hk : k ≤ K
  · rw [ite_eq_left hk]
    unfold slot
    have hsplit : B ^ (K + 1) = B ^ (k + 1) * B ^ (K - k) := by rw [← pow_add]; congr 1; omega
    have hmod_mod : (x % B ^ (K + 1)) % B ^ (k + 1) = x % B ^ (k + 1) := by
      rw [hsplit, Nat.mod_mul_right_mod]
    have hdiv_mod : ∀ y : ℕ, (y / B ^ k) % B = (y % B ^ (k + 1)) / B ^ k := fun y => by
      have hp : B ^ (k + 1) = B ^ k * B := pow_succ B k
      rw [hp, Nat.mod_mul_right_div_self]
    rw [hdiv_mod (x % B ^ (K + 1)), hmod_mod, ← hdiv_mod x]
  · rw [ite_eq_right hk]
    exact slot_of_lt_B_pow (Nat.mod_lt x (pow_pos B_pos (K + 1))) (by omega)
theorem land_maskKeep_div_S {K x : ℕ} (hx : x < B ^ (K + 1))
    (hnc : ∀ k ≤ K, slot x k + (S - 1) < B) :
    Nat.land ((x + mkMask K (S - 1)) / S) (mkMask K KEEP_MASK) < B ^ (K + 1) ∧
    ∀ k, slot (Nat.land ((x + mkMask K (S - 1)) / S) (mkMask K KEEP_MASK)) k =
      if k ≤ K then (slot x k + S - 1) / S else 0 := by
  have hKM : KEEP_MASK < B := KEEP_MASK_lt_B
  induction K generalizing x with
  | zero =>
    rw [pow_one] at hx
    have h0 := hnc 0 le_rfl
    rw [slot_zero, Nat.mod_eq_of_lt hx] at h0
    have hmk1 : mkMask 0 (S - 1) = S - 1 := by simp [mkMask, mkMaskAux, shiftLeft_128_one]
    have hmk2 : mkMask 0 KEEP_MASK = KEEP_MASK := by simp [mkMask, mkMaskAux, shiftLeft_128_one]
    rw [hmk1, hmk2, KEEP_MASK_eq, land_lt_pow2_mask]
    have hq_lt : (x + (S - 1)) / S < 2 ^ 96 := by
      rw [Nat.div_lt_iff_lt_mul S_pos, mul_comm, ← B_eq_S_mul]; exact h0
    rw [Nat.mod_eq_of_lt hq_lt]
    have hq_lt_B : (x + (S - 1)) / S < B := hq_lt.trans pow96_lt_B
    refine ⟨by rw [pow_one]; exact hq_lt_B, fun k => ?_⟩
    cases k with
    | zero =>
      simp only [le_refl, ↓reduceIte, slot_zero, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hq_lt_B]
      rw [Nat.add_sub_assoc S_ge_one]
    | succ k' =>
      rw [ite_eq_right (by omega : ¬ (k' + 1 ≤ 0))]
      exact slot_of_lt_B_pow (K := 0) (by rw [pow_one]; exact hq_lt_B) (Nat.succ_pos k')
  | succ m ih =>
    have h0 := hnc 0 (Nat.zero_le _)
    rw [slot_zero] at h0
    have hdx : x / B < B ^ (m + 1) := div_B_lt hx
    have hnc' : ∀ k ≤ m, slot (x / B) k + (S - 1) < B := fun k hk => by
      rw [← slot_succ]; exact hnc (k + 1) (by omega)
    obtain ⟨hih_lt, hih_slot⟩ := ih hdx hnc'
    have hmkL : mkMask (m + 1) (S - 1) = (S - 1) + B * mkMask m (S - 1) := mkMaskAux_succ_zero (S - 1) (m + 1)
    have hmkK : mkMask (m + 1) KEEP_MASK = KEEP_MASK + B * mkMask m KEEP_MASK := mkMaskAux_succ_zero KEEP_MASK (m + 1)
    set x0 := x % B
    set x1 := x / B
    set y1 := x1 + mkMask m (S - 1)
    have hx_add : x + mkMask (m + 1) (S - 1) = (x0 + (S - 1)) + B * y1 := by
      have hae := eq_mod_add_B_mul_div x
      rw [hmkL]
      calc x + ((S - 1) + B * mkMask m (S - 1))
          = (x0 + B * x1) + ((S - 1) + B * mkMask m (S - 1)) := by dsimp [x0, x1]; rw [← hae]
        _ = (x0 + (S - 1)) + B * y1 := by dsimp [y1]; ring
    have hdivS : (x + mkMask (m + 1) (S - 1)) / S =
        ((x0 + (S - 1)) / S + 2 ^ 96 * (y1 % S)) + B * (y1 / S) := by
      rw [hx_add, B_eq_S_mul, mul_assoc, Nat.add_mul_div_left _ _ S_pos]
      have hy1 : y1 = y1 % S + S * (y1 / S) := by rw [add_comm]; exact (Nat.div_add_mod y1 S).symm
      conv_lhs => rw [hy1]
      rw [mul_add, ← mul_assoc, mul_comm (2 ^ 96) S, ← B_eq_S_mul]
      ring
    have hq0_lt : (x0 + (S - 1)) / S < 2 ^ 96 := by
      rw [Nat.div_lt_iff_lt_mul S_pos, mul_comm, ← B_eq_S_mul]; exact h0
    have hlow_lt_B : (x0 + (S - 1)) / S + 2 ^ 96 * (y1 % S) < B := by
      rw [B_eq_S_mul, mul_comm S (2 ^ 96)]
      exact add_mul_lt_mul_of_lt hq0_lt (Nat.mod_lt y1 S_pos)
    have hland_eq : Nat.land ((x + mkMask (m + 1) (S - 1)) / S) (mkMask (m + 1) KEEP_MASK) =
        (x0 + (S - 1)) / S + B * Nat.land (y1 / S) (mkMask m KEEP_MASK) := by
      rw [hdivS, hmkK, B_eq_pow2, land_split_pow2 hlow_lt_B hKM]
      congr 1
      rw [KEEP_MASK_eq, land_lt_pow2_mask]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0_lt]
    rw [hland_eq]
    have hq0_lt_B : (x0 + (S - 1)) / S < B := hq0_lt.trans pow96_lt_B
    refine ⟨?_, fun k => ?_⟩
    · rw [pow_succ']; exact add_mul_lt_mul_of_lt hq0_lt_B hih_lt
    · cases k with
      | zero =>
        simp only [Nat.zero_le, ↓reduceIte, slot_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq0_lt_B]
        rw [Nat.add_sub_assoc S_ge_one]
      | succ k' =>
        rw [slot_succ, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hq0_lt_B, zero_add]
        have h := hih_slot k'
        have hiff : k' + 1 ≤ m + 1 ↔ k' ≤ m := by omega
        by_cases hc : k' ≤ m
        · rw [ite_eq_left hc] at h; rw [ite_eq_left (hiff.mpr hc), slot_succ]; exact h
        · rw [ite_eq_right hc] at h; rw [ite_eq_right (mt hiff.mp hc)]; exact h
theorem slot_swarDivCeil {K x : ℕ} (hx : x < B ^ (K + 1))
    (hnc : ∀ k ≤ K, slot x k + (S - 1) < B) :
    swarDivCeil (mkMask K (S - 1)) (mkMask K KEEP_MASK) (B ^ (K + 1) - 1) x < B ^ (K + 1) ∧
    ∀ k, slot (swarDivCeil (mkMask K (S - 1)) (mkMask K KEEP_MASK) (B ^ (K + 1) - 1) x) k =
      if k ≤ K then (slot x k + S - 1) / S else 0 := by
  unfold swarDivCeil
  rw [shiftRight_32_eq_div_S]
  obtain ⟨_, hslot⟩ := land_maskKeep_div_S hx hnc
  refine ⟨land_maskAll_lt K _, fun k => ?_⟩
  rw [slot_land_maskAll, hslot]
  by_cases hk : k ≤ K <;> simp [hk]
theorem slot_lt_pow2_of_guard {p K x : ℕ} (hp : p ≤ 128) (hx : x < B ^ (K + 1))
    (hg : Nat.land x (mkMask K (guardSlot p)) = 0) :
    ∀ k ≤ K, slot x k < 2 ^ p := by
  have hpow_prod : 2 ^ (128 - p) * 2 ^ p = B := by
    rw [B_eq_pow2, ← pow_add]; congr 1; omega
  have hGS : guardSlot p < B := by
    unfold guardSlot
    have h1 : 2 ^ (128 - p) - 1 < 2 ^ (128 - p) := Nat.sub_lt (by positivity) (by decide)
    calc (2 ^ (128 - p) - 1) * 2 ^ p < 2 ^ (128 - p) * 2 ^ p :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = B := hpow_prod
  have hsingle : ∀ y : ℕ, y < B → Nat.land y (guardSlot p) = 0 → y < 2 ^ p := fun y hy hland => by
    by_contra! hge
    have hy_sp : y = y % 2 ^ p + 2 ^ p * (y / 2 ^ p) := by
      rw [add_comm]; exact (Nat.div_add_mod y (2 ^ p)).symm
    have hq_pos : 0 < y / 2 ^ p := Nat.div_pos hge (by positivity)
    have hq_lt : y / 2 ^ p < 2 ^ (128 - p) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), hpow_prod]; exact hy
    have hGS_eq : guardSlot p = 0 + 2 ^ p * (2 ^ (128 - p) - 1) := by unfold guardSlot; ring
    rw [hy_sp, hGS_eq, land_split_pow2 (Nat.mod_lt y (by positivity)) (by positivity)] at hland
    rw [show Nat.land (y % 2 ^ p) 0 = 0 from Nat.and_zero _, zero_add,
      land_lt_pow2_mask, Nat.mod_eq_of_lt hq_lt] at hland
    have hpos : 0 < 2 ^ p * (y / 2 ^ p) := Nat.mul_pos (by positivity) hq_pos
    exact hpos.ne' hland
  induction K generalizing x with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rw [pow_one] at hx
    rw [slot_zero, Nat.mod_eq_of_lt hx]
    have hmk : mkMask 0 (guardSlot p) = guardSlot p := by simp [mkMask, mkMaskAux, shiftLeft_128_one]
    rw [hmk] at hg
    exact hsingle x hx hg
  | succ m ih =>
    have hmk : mkMask (m + 1) (guardSlot p) = guardSlot p + B * mkMask m (guardSlot p) :=
      mkMaskAux_succ_zero (guardSlot p) (m + 1)
    have hx_split := eq_mod_add_B_mul_div x
    rw [hx_split, hmk, B_eq_pow2, land_split_pow2 (Nat.mod_lt x B_pos) hGS] at hg
    have hlo0 : Nat.land (x % B) (guardSlot p) = 0 := Nat.eq_zero_of_add_eq_zero_right hg
    have hhi0 : Nat.land (x / B) (mkMask m (guardSlot p)) = 0 := by
      have : B * Nat.land (x / B) (mkMask m (guardSlot p)) = 0 := by
        rw [B_eq_pow2]; exact Nat.eq_zero_of_add_eq_zero_left hg
      exact (Nat.mul_eq_zero.mp this).resolve_left B_pos.ne'
    intro k hk
    cases k with
    | zero =>
      rw [slot_zero]; exact hsingle (x % B) (Nat.mod_lt x B_pos) hlo0
    | succ k' =>
      rw [slot_succ]; exact ih (div_B_lt hx) hhi0 k' (by omega)
private theorem shifted_ones_spec {K d : ℕ} :
    ((mkOnes K >>> (d * 128)) <<< (d * 128)) < B ^ (K + 1) ∧
    ∀ k, slot ((mkOnes K >>> (d * 128)) <<< (d * 128)) k = if d ≤ k ∧ k ≤ K then 1 else 0 := by
  rw [shiftRight_128_eq_div_B_pow, shiftLeft_128_eq_mul_B_pow]
  have h1 : mkOnes K < B ^ (K + 1) := mkMask_lt one_lt_B
  have hlt : (mkOnes K / B ^ d) * B ^ d < B ^ (K + 1) :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) h1
  refine ⟨hlt, fun k => ?_⟩
  rw [slot_mul_pow_B, slot_div_pow_B]
  by_cases hdk : d ≤ k
  · rw [ite_eq_left hdk]
    have heq : k - d + d = k := Nat.sub_add_cancel hdk
    rw [heq]
    unfold mkOnes
    rw [slot_mkMask one_lt_B]
    by_cases hkK : k ≤ K <;> simp [hdk, hkK]
  · rw [ite_eq_right hdk]; simp [hdk]
theorem slot_tailMask {K skipTail tVal : ℕ} (ht : tVal < B) :
    tailMask K (mkOnes K) skipTail tVal < B ^ (K + 1) ∧
    ∀ k, slot (tailMask K (mkOnes K) skipTail tVal) k =
      if skipTail ≤ k ∧ k ≤ K then tVal else 0 := by
  unfold tailMask
  by_cases hzero : tVal == 0 || K < skipTail
  · rw [ite_eq_left hzero]
    refine ⟨pow_pos B_pos _, fun k => ?_⟩
    simp only [slot, Nat.zero_div, Nat.zero_mod]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hzero
    rcases hzero with rfl | hlt
    · simp
    · rw [ite_eq_right]; omega
  · rw [ite_eq_right hzero]
    have hnot : ¬ (tVal = 0 ∨ K < skipTail) := by
      simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hzero
    obtain ⟨hlt1, hsl1⟩ := shifted_ones_spec (K := K) (d := skipTail)
    obtain ⟨hlt2, hsl2⟩ := slot_mul_scalar_no_carry (K := K) (c := tVal) hlt1 (fun k _ => by
      rw [hsl1]; split_ifs <;> simp [ht, B_pos])
    refine ⟨hlt2, fun k => ?_⟩
    rw [hsl2, hsl1]
    split_ifs <;> simp
theorem slot_rangeMask {K lo hi cVal : ℕ} (hc : cVal < B) :
    rangeMask K (mkOnes K) lo hi cVal < B ^ (K + 1) ∧
    ∀ k, slot (rangeMask K (mkOnes K) lo hi cVal) k =
      if lo ≤ k ∧ k < hi ∧ k ≤ K then cVal else 0 := by
  unfold rangeMask
  by_cases hzero : cVal == 0 || hi ≤ lo || K < lo
  · rw [ite_eq_left hzero]
    refine ⟨pow_pos B_pos _, fun k => ?_⟩
    simp only [slot, Nat.zero_div, Nat.zero_mod]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hzero
    rcases hzero with (rfl | hhl) | hkl
    · simp
    · rw [ite_eq_right]; omega
    · rw [ite_eq_right]; omega
  · rw [ite_eq_right hzero]
    have hnot : ¬ ((cVal = 0 ∨ hi ≤ lo) ∨ K < lo) := by
      simpa only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] using hzero
    have hlt_lh : lo < hi := by omega
    obtain ⟨ha_lt, ha_sl⟩ := shifted_ones_spec (K := K) (d := lo)
    set a := (mkOnes K >>> (lo * 128)) <<< (lo * 128)
    by_cases hKhi : K < hi
    · simp only [hKhi, ↓reduceIte, Nat.sub_zero]
      obtain ⟨hlt2, hsl2⟩ := slot_mul_scalar_no_carry (K := K) (c := cVal) ha_lt (fun k _ => by
        rw [ha_sl]; split_ifs <;> simp [hc, B_pos])
      refine ⟨hlt2, fun k => ?_⟩
      rw [hsl2, ha_sl]
      by_cases h1 : lo ≤ k ∧ k ≤ K
      · have hkhi : k < hi := by omega
        simp [h1.1, h1.2, hkhi]
      · simp only [h1, ↓reduceIte, mul_zero]
        rw [ite_eq_right]; rintro ⟨h2, _, h3⟩; exact h1 ⟨h2, h3⟩
    · simp only [hKhi, ↓reduceIte]
      obtain ⟨hb_lt, hb_sl⟩ := shifted_ones_spec (K := K) (d := hi)
      have hle_sl : ∀ k ≤ K, slot ((mkOnes K >>> (hi * 128)) <<< (hi * 128)) k ≤ slot a k := fun k hk => by
        rw [hb_sl, ha_sl]
        by_cases hhi : hi ≤ k
        · have hlo : lo ≤ k := by omega
          simp [hhi, hlo, hk]
        · simp [hhi]
      obtain ⟨_, hsub_lt, hsub_sl⟩ := slot_sub_no_borrow ha_lt hb_lt hle_sl
      have hdiff_sl : ∀ k, slot (a - (mkOnes K >>> (hi * 128)) <<< (hi * 128)) k =
          if lo ≤ k ∧ k < hi ∧ k ≤ K then 1 else 0 := fun k => by
        rw [hsub_sl, ha_sl, hb_sl]
        by_cases hkK : k ≤ K
        · by_cases hlo : lo ≤ k
          · by_cases hhi : k < hi
            · have hnhi : ¬ hi ≤ k := by omega
              simp [hlo, hhi, hnhi, hkK]
            · have hge : hi ≤ k := by omega
              simp [hlo, hhi, hge, hkK]
          · have hnhi : ¬ hi ≤ k := by omega
            simp [hlo, hnhi, hkK]
        · simp [hkK]
      obtain ⟨hlt2, hsl2⟩ := slot_mul_scalar_no_carry (K := K) (c := cVal) hsub_lt (fun k _ => by
        rw [hdiff_sl]; split_ifs <;> simp [hc, B_pos])
      refine ⟨hlt2, fun k => ?_⟩
      rw [hsl2, hdiff_sl]
      split_ifs <;> simp
def SwarMDMasks.Valid (M : SwarMDMasks) : Prop :=
  M.limMPow ≤ 64 ∧ M.limDPow ≤ 64 ∧ M.K < 2 ^ 12 ∧
  M.maskOnes = mkOnes M.K ∧
  M.maskLow = mkMask M.K (S - 1) ∧
  M.maskKeep = mkMask M.K KEEP_MASK ∧
  M.maskAll = B ^ (M.K + 1) - 1 ∧
  M.maskLimM = mkMask M.K (guardSlot M.limMPow) ∧
  M.maskLimD = mkMask M.K (guardSlot M.limDPow)
theorem mkSwarMDMasks_valid {K limMPow limDPow : ℕ}
    (hM : limMPow ≤ 64) (hD : limDPow ≤ 64) (hK : K < 2 ^ 12) :
    (mkSwarMDMasks K limMPow limDPow).Valid := by
  refine ⟨hM, hD, hK, rfl, (mkMask_eq_mul_ones K _).symm, (mkMask_eq_mul_ones K _).symm, ?_,
    (mkMask_eq_mul_ones K _).symm, (mkMask_eq_mul_ones K _).symm⟩
  dsimp [mkSwarMDMasks]
  rw [shiftLeft_128_eq_mul_B_pow, one_mul]
def swarMDStepLoop (K maskAll mT mF dT dF j : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | _, [], aMT, aMF, aDT, aDF => (aMT, aMF, aDT, aDF)
  | r, c :: rest, aMT, aMF, aDT, aDF =>
    if c == 0 then swarMDStepLoop K maskAll mT mF dT dF j (r + 1) rest aMT aMF aDT aDF
    else
      let rj := r * j
      let reqT := binReqU true j r
      let reqF := binReqU false j r
      let uT := binNextU true r
      let uF := binNextU false r
      let mSrcT := if uT then mT else mF
      let dSrcT := if uT then dT else dF
      let mSrcF := if uF then mT else mF
      let dSrcF := if uF then dT else dF
      let pMT := if reqT ≤ K then
        Nat.land ((c * (mSrcT >>> ((reqT - rj) * 128))) <<< (reqT * 128)) maskAll else 0
      let pMF := if reqF ≤ K then
        Nat.land ((c * (mSrcF >>> ((reqF - rj) * 128))) <<< (reqF * 128)) maskAll else 0
      let pDT := if reqT ≤ K then
        let sh := (reqT - rj) * 128
        Nat.land ((c * ((dSrcT >>> sh) + rj * (mSrcT >>> sh))) <<< (reqT * 128)) maskAll else 0
      let pDF := if reqF ≤ K then
        let sh := (reqF - rj) * 128
        Nat.land ((c * ((dSrcF >>> sh) + rj * (mSrcF >>> sh))) <<< (reqF * 128)) maskAll else 0
      swarMDStepLoop K maskAll mT mF dT dF j (r + 1) rest (aMT + pMT) (aMF + pMF) (aDT + pDT) (aDF + pDF)
def runMDStream (M : SwarMDMasks) :
    List (SwarMDSpec × List MDQuery) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | (sp, qs) :: rest, mT, mF, dT, dF =>
    if !((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0) then
      false
    else
      let (rMT, rMF, rDT, rDF) := swarMDStepLoop M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0
      let maxM := 1 <<< M.limMPow
      let maxD := 1 <<< M.limDPow
      let tailM := (sp.tailC * maxM + S_TAIL - 1) >>> 64
      let tailD := (sp.tailC * (maxD + M.K * maxM) + S_TAIL - 1) >>> 64
      let skipTail := (sp.rCap + 1) * sp.j
      let tm := tailMask M.K M.maskOnes skipTail tailM
      let td := tailMask M.K M.maskOnes skipTail tailD
      let nMT := swarDivCeil M.maskLow M.maskKeep M.maskAll rMT + tm
      let nMF := swarDivCeil M.maskLow M.maskKeep M.maskAll rMF + tm
      let nDT := swarDivCeil M.maskLow M.maskKeep M.maskAll rDT + td
      let nDF := swarDivCeil M.maskLow M.maskKeep M.maskAll rDF + td
      if (Nat.land nMT M.maskLimM == 0) && (Nat.land nMF M.maskLimM == 0) &&
         (Nat.land nDT M.maskLimD == 0) && (Nat.land nDF M.maskLimD == 0) &&
         checkMDQueries nMT nMF nDT nDF qs then
        runMDStream M rest nMT nMF nDT nDF
      else false
theorem land_maskAll_eq_mod (K x : ℕ) :
    Nat.land x (B ^ (K + 1) - 1) = x % 2 ^ ((K + 1) * 128) := by
  have hB : B ^ (K + 1) = 2 ^ ((K + 1) * 128) := by rw [B_eq_pow2, ← pow_mul, mul_comm]
  rw [hB]; exact Nat.and_two_pow_sub_one_eq_mod x ((K + 1) * 128)
private theorem maskAll_shiftRight_eq (K req : ℕ) (hreq : req ≤ K) :
    (B ^ (K + 1) - 1) >>> (req * 128) = 2 ^ ((K + 1) * 128 - req * 128) - 1 := by
  have hB : B ^ (K + 1) = 2 ^ ((K + 1) * 128) := by rw [B_eq_pow2, ← pow_mul, mul_comm]
  rw [hB, Nat.shiftRight_eq_div_pow]
  set m := (K + 1) * 128 - req * 128
  set s := req * 128
  have hms : (K + 1) * 128 = m + s := by omega
  have hpow : 2 ^ ((K + 1) * 128) = 2 ^ m * 2 ^ s := by rw [hms, pow_add]
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have hs1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
  have hsub : 2 ^ ((K + 1) * 128) - 1 = (2 ^ s - 1) + (2 ^ m - 1) * 2 ^ s := by
    rw [hpow, Nat.sub_mul, Nat.one_mul]
    have hle : 2 ^ s ≤ 2 ^ m * 2 ^ s := Nat.le_mul_of_pos_left _ (by omega)
    omega
  rw [hsub, Nat.add_mul_div_right _ _ (by omega : 0 < 2 ^ s), Nat.div_eq_of_lt (by omega : 2 ^ s - 1 < 2 ^ s), Nat.zero_add]
private theorem land_cap_eq_mod (K req x : ℕ) (hreq : req ≤ K) :
    Nat.land x ((B ^ (K + 1) - 1) >>> (req * 128)) = x % 2 ^ ((K + 1) * 128 - req * 128) := by
  rw [maskAll_shiftRight_eq K req hreq]
  exact Nat.and_two_pow_sub_one_eq_mod x ((K + 1) * 128 - req * 128)
private theorem shiftLeft_mod_of_mod_sub {N s x y : ℕ} (hs : s ≤ N)
    (hxy : x % 2 ^ (N - s) = y % 2 ^ (N - s)) :
    (x <<< s) % 2 ^ N = (y <<< s) % 2 ^ N := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, show N = (N - s) + s by omega, pow_add,
    Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hxy]
theorem mul_land_cap_shiftLeft_mod (K req c x : ℕ) (hreq : req ≤ K) :
    ((c * Nat.land x ((B ^ (K + 1) - 1) >>> (req * 128))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
      ((c * x) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
  apply shiftLeft_mod_of_mod_sub (by omega : req * 128 ≤ (K + 1) * 128)
  rw [land_cap_eq_mod K req x hreq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
private theorem comb_land_cap_shiftLeft_mod (K req rj c y x : ℕ) (hreq : req ≤ K) :
    ((c * Nat.land y ((B ^ (K + 1) - 1) >>> (req * 128)) + rj * (c * Nat.land x ((B ^ (K + 1) - 1) >>> (req * 128)))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
      ((c * (y + rj * x)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
  rw [show c * (y + rj * x) = c * y + rj * (c * x) by ring]
  apply shiftLeft_mod_of_mod_sub (by omega : req * 128 ≤ (K + 1) * 128)
  rw [Nat.add_mod, Nat.add_mod (c * y), Nat.mul_mod c, Nat.mul_mod c y,
    Nat.mul_mod rj, Nat.mul_mod rj (c * x), Nat.mul_mod c, Nat.mul_mod c x,
    land_cap_eq_mod K req y hreq, land_cap_eq_mod K req x hreq, Nat.mod_mod, Nat.mod_mod]
theorem swarDivCeil_mod_eq_raw (K maskLow maskKeep maskAll : ℕ)
    (hkeep : maskKeep = mkMask K KEEP_MASK) {x y : ℕ}
    (hxy : x % 2 ^ ((K + 1) * 128) = y % 2 ^ ((K + 1) * 128)) :
    swarDivCeil maskLow maskKeep maskAll x = swarDivCeil maskLow maskKeep maskAll y := by
  unfold swarDivCeil
  have hkeep_lt : maskKeep < 2 ^ ((K + 1) * 128 - 32) := by
    rw [hkeep]
    have hlt_K : ∀ K : ℕ, mkMask K KEEP_MASK < 2 ^ ((K + 1) * 128 - 32) := fun K => by
      induction K with
      | zero => change KEEP_MASK < 2 ^ 96; rw [KEEP_MASK_eq]; exact Nat.sub_lt (by positivity) (by decide)
      | succ m ih =>
        unfold mkMask at ih ⊢; rw [mkMaskAux_succ_zero]
        rw [show (m + 1 + 1) * 128 - 32 = 128 + ((m + 1) * 128 - 32) by omega, pow_add, ← B_eq_pow2]
        exact add_mul_lt_mul_of_lt KEEP_MASK_lt_B ih
    exact hlt_K K
  have hsub : ∀ z : ℕ, ((z + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32) =
      (((z % 2 ^ ((K + 1) * 128)) + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32) := fun z => by
    set N := (K + 1) * 128
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hq : z = z % 2 ^ N + 2 ^ N * (z / 2 ^ N) := by have := (Nat.div_add_mod z (2 ^ N)).symm; omega
    have hpow : 2 ^ N = 2 ^ 32 * 2 ^ (N - 32) := by rw [← pow_add, Nat.add_sub_cancel' (by omega : 32 ≤ N)]
    have hrew : z + maskLow = (z % 2 ^ N + maskLow) + 2 ^ 32 * (2 ^ (N - 32) * (z / 2 ^ N)) := by
      calc z + maskLow = z % 2 ^ N + 2 ^ N * (z / 2 ^ N) + maskLow := by rw [← hq]
        _ = (z % 2 ^ N + maskLow) + 2 ^ N * (z / 2 ^ N) := by omega
        _ = (z % 2 ^ N + maskLow) + 2 ^ 32 * (2 ^ (N - 32) * (z / 2 ^ N)) := by rw [hpow, mul_assoc]
    rw [hrew, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ 32), Nat.add_mul_mod_self_left]
  suffices h : Nat.land ((x + maskLow) >>> 32) maskKeep = Nat.land ((y + maskLow) >>> 32) maskKeep by rw [h]
  have hab : ((x + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32) = ((y + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32) := by
    rw [hsub x, hsub y, hxy]
  apply Nat.eq_of_testBit_eq; intro i
  change (((x + maskLow) >>> 32) &&& maskKeep).testBit i = (((y + maskLow) >>> 32) &&& maskKeep).testBit i
  rw [Nat.testBit_and, Nat.testBit_and]
  by_cases hi : i < (K + 1) * 128 - 32
  · have ha : ((x + maskLow) >>> 32).testBit i = (((x + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32)).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    have hb : ((y + maskLow) >>> 32).testBit i = (((y + maskLow) >>> 32) % 2 ^ ((K + 1) * 128 - 32)).testBit i := by
      rw [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
    rw [ha, hb, hab]
  · have hmk : maskKeep.testBit i = false :=
      Nat.testBit_lt_two_pow (hkeep_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hmk, Bool.and_false, Bool.and_false]
theorem add_land_mod (K x y p : ℕ) (hxy : x % 2 ^ ((K + 1) * 128) = y % 2 ^ ((K + 1) * 128)) :
    (x + p) % 2 ^ ((K + 1) * 128) = (y + Nat.land p (B ^ (K + 1) - 1)) % 2 ^ ((K + 1) * 128) := by
  rw [land_maskAll_eq_mod, Nat.add_mod x, Nat.add_mod y, Nat.mod_mod, hxy]
theorem add_land_mod_eq (K x y p q : ℕ)
    (hxy : x % 2 ^ ((K + 1) * 128) = y % 2 ^ ((K + 1) * 128))
    (hpq : p % 2 ^ ((K + 1) * 128) = q % 2 ^ ((K + 1) * 128)) :
    (x + p) % 2 ^ ((K + 1) * 128) = (y + Nat.land q (B ^ (K + 1) - 1)) % 2 ^ ((K + 1) * 128) := by
  rw [land_maskAll_eq_mod, Nat.add_mod x, Nat.add_mod y, Nat.mod_mod, hxy, hpq]
theorem add_mod_right (M x y z : ℕ) (hxy : x % M = y % M) :
    (x + z) % M = (y + z) % M := by
  rw [Nat.add_mod, hxy, ← Nat.add_mod]
theorem odd_mux_T (r x y : ℕ) :
    (if Nat.beq (Nat.mod r 2) 1 then y else x) = (if binNextU true r then x else y) := by
  unfold binNextU; cases hr2 : Nat.mod r 2 with
  | zero => simp
  | succ m =>
    have hlt : Nat.mod r 2 < 2 := Nat.mod_lt r (by decide)
    have hm0 : m = 0 := by omega
    subst hm0; simp
theorem odd_mux_F (r x y : ℕ) :
    (if Nat.beq (Nat.mod r 2) 1 then x else y) = (if binNextU false r then x else y) := by
  unfold binNextU; cases hr2 : Nat.mod r 2 with
  | zero => simp
  | succ m =>
    have hlt : Nat.mod r 2 < 2 := Nat.mod_lt r (by decide)
    have hm0 : m = 0 := by omega
    subst hm0; simp
theorem swarMDLane_mod (K rj c mS dS req aM aD bM bD : ℕ)
    (hM' : aM % 2 ^ ((K + 1) * 128) = bM % 2 ^ ((K + 1) * 128))
    (hD' : aD % 2 ^ ((K + 1) * 128) = bD % 2 ^ ((K + 1) * 128)) :
    let pr := swarMDLane K (B ^ (K + 1) - 1) rj c mS dS req aM aD
    let M := 2 ^ ((K + 1) * 128)
    pr.1 % M = (bM + if req ≤ K then Nat.land ((c * (mS >>> ((req - rj) * 128))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0) % M ∧
    pr.2 % M = (bD + if req ≤ K then Nat.land ((c * ((dS >>> ((req - rj) * 128)) + rj * (mS >>> ((req - rj) * 128)))) <<< (req * 128)) (B ^ (K + 1) - 1) else 0) % M := by
  unfold swarMDLane
  by_cases hreq : req ≤ K
  · rw [Nat.ble_eq.mpr hreq, if_pos hreq, if_pos hreq]; dsimp only
    set sh := (req - rj) * 128
    set cap := (B ^ (K + 1) - 1) >>> (req * 128)
    have hsh : Nat.mul (Nat.sub req rj) 128 = sh := rfl
    have hshL : Nat.mul req 128 = req * 128 := rfl
    rw [hsh, hshL]
    have hmulM := mul_land_cap_shiftLeft_mod K req c (mS >>> sh) hreq
    have hcombD := comb_land_cap_shiftLeft_mod K req rj c (dS >>> sh) (mS >>> sh) hreq
    cases hms : Nat.land (mS >>> sh) cap with
    | zero =>
      dsimp only
      have hM0 : (0 : ℕ) % 2 ^ ((K + 1) * 128) = ((c * (mS >>> sh)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
        rw [← hmulM, hms, mul_zero, Nat.zero_shiftLeft]
      cases hds : Nat.land (dS >>> sh) cap with
      | zero =>
        dsimp only
        have hD0 : (0 : ℕ) % 2 ^ ((K + 1) * 128) = ((c * ((dS >>> sh) + rj * (mS >>> sh))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
          rw [← hcombD, hms, hds, mul_zero, mul_zero, add_zero, Nat.zero_shiftLeft]
        exact ⟨by rw [← Nat.add_zero aM]; exact add_land_mod_eq K aM bM 0 _ hM' hM0,
               by rw [← Nat.add_zero aD]; exact add_land_mod_eq K aD bD 0 _ hD' hD0⟩
      | succ dmm =>
        dsimp only
        have hD1 : ((c * (dmm + 1)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
            ((c * ((dS >>> sh) + rj * (mS >>> sh))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
          rw [← hcombD, hms, hds, mul_zero, mul_zero, add_zero]
        exact ⟨by rw [← Nat.add_zero aM]; exact add_land_mod_eq K aM bM 0 _ hM' hM0, add_land_mod_eq K aD bD _ _ hD' hD1⟩
    | succ mm =>
      dsimp only
      have hM1 : ((c * (mm + 1)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
          ((c * (mS >>> sh)) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
        rw [← hmulM, hms]
      have hD1 : ((c * Nat.land (dS >>> sh) cap + rj * (c * (mm + 1))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) =
          ((c * ((dS >>> sh) + rj * (mS >>> sh))) <<< (req * 128)) % 2 ^ ((K + 1) * 128) := by
        rw [← hcombD, hms]
      exact ⟨add_land_mod_eq K aM bM _ _ hM' hM1, add_land_mod_eq K aD bD _ _ hD' hD1⟩
  · have hbf : Nat.ble req K = false := by
      cases h : Nat.ble req K with
      | false => rfl
      | true => exact absurd (Nat.ble_eq.mp h) hreq
    rw [hbf, if_neg hreq, if_neg hreq]; simp [hM', hD']
end MidZoneSwarDp
