import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPV09

/- Adapted from project 12 of Alpöge–Anonymous–Claude, readable edition.
Original code copyright 2026 Levent Alpöge. Readable edition copyright 2026 Andrew V. Sutherland.
https://github.com/AndrewVSutherland/alpoge-anon-claude/tree/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/12-four-term-equation
Apache License 2.0. Modified for v4.36. Specialized, reorganized and with source abbreviations expanded. -/

/- Source module PadicValuationGraphs.Ideal -/
section
noncomputable section
namespace Arithmetic.PadicValuationGraphs
open Classical Arithmetic.FourTermSeventhPowers Polynomial IntermediateField Module
namespace valuationIdentityEqAlgebraMap_2
namespace algebraMapMemDetLog_10

theorem mvPolynomialEqCoeff_43 (p : ℕ) [Fact p.Prime] (L : Subfield (PadicAlgCl p)) (Φ A : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hΦ : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1) (h0 : ‖Φ.coeff 0‖ < 1)
    (h2 : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1) (hA : ∀ m, A.coeff m ∈ L ∧ ‖A.coeff m‖ ≤ 1) :
    (∃ h M N W : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, N.coeff m ∈ L ∧ ‖N.coeff m‖ ≤ 1) ∧ (∀ m, W.coeff m ∈ L ∧ ‖W.coeff m‖ < 1) ∧
      A * h = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * MvPolynomial.X 1 * N + W) ∨
    (∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) ∨
    ∃ (d : ℕ) (h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)), (∀ m, ‖h.coeff m‖ ≤ 1) ∧ ‖h.coeff 0‖ = 1 ∧
      (∀ m, ‖g.coeff m‖ ≤ 1) ∧ ‖g.coeff 0‖ = 1 ∧ (∀ m, ‖N.coeff m‖ ≤ 1) ∧ (∀ m, ‖W.coeff m‖ < 1) ∧
      A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W := by
  obtain ⟨O, k, _, r, hO, hsurj, hkerImpl⟩ := padicAlgClIff_4 p L
  obtain ⟨matrixIntegralClosure, hPrimrecSuccEqZero_5⟩ := mvPolynomialEqP_14 O A fun m => (hO _).2 (hA m)
  obtain ⟨mvPowerSeries_55, hHeval_2⟩ := mvPolynomialEqP_14 O Φ fun m => (hO _).2 (hΦ m)
  have hred : ∀ m, ‖Φ.coeff m‖ < 1 → (MvPolynomial.map r mvPowerSeries_55).coeff m = 0 := by
    intro m hm
    rw [MvPolynomial.coeff_map]
    refine (hkerImpl _).2 ?_
    have h := congrArg (fun Q => Q.coeff m) hHeval_2
    simp only [MvPolynomial.coeff_map] at h
    rw [← h] at hm
    exact hm
  rcases mvPolynomialNeCoeff_2 k (MvPolynomial.map r mvPowerSeries_55) (MvPolynomial.map r matrixIntegralClosure) (hred 0 h0)
      (hred _ h2) with ⟨hb, hb0Impl, hmem⟩ | ⟨d, hb, gb, hb0Impl, swapApplyEqIff_2, hmem⟩ | ⟨d, hb, gb, hb0Impl, swapApplyEqIff_2, hmem⟩
  · obtain ⟨ho, go, subringInProof_17, mvPolynomialInProof_1028, Wo, hAddNonneg_2, -, isOpenInProof_31, hrel⟩ :=
      mvPolynomialIdentity_495 r hsurj matrixIntegralClosure mvPowerSeries_55 0 (MvPolynomial.X 0 * MvPolynomial.X 1) hb 0
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, MvPolynomial.map_X, hPrimrecSuccEqZero_5, hHeval_2, zero_mul,
      sub_zero] at e
    refine Or.inl ⟨_, _, _, _, mvPolynomialLeOne_38 hO ho, mvPolynomialEqOne_17 hO hkerImpl ho
      (by rw [hAddNonneg_2]; exact hb0Impl), mvPolynomialLeOne_38 hO mvPolynomialInProof_1028, mvPolynomialLtOne_21 hO hkerImpl Wo isOpenInProof_31, e⟩
  · obtain ⟨ho, go, subringInProof_17, mvPolynomialInProof_1028, Wo, hAddNonneg_2, evalEvalInProof_15, isOpenInProof_31, hrel⟩ :=
      mvPolynomialIdentity_495 r hsurj matrixIntegralClosure mvPowerSeries_55 (MvPolynomial.X 0 ^ d) (MvPolynomial.X 1) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, hPrimrecSuccEqZero_5, hHeval_2] at e
    exact Or.inr (Or.inl ⟨d, _, _, _, _, _, fun m => (mvPolynomialLeOne_38 hO ho m).2,
      mvPolynomialEqOne_17 hO hkerImpl ho (by rw [hAddNonneg_2]; exact hb0Impl),
      fun m => (mvPolynomialLeOne_38 hO go m).2,
      mvPolynomialEqOne_17 hO hkerImpl go (by rw [evalEvalInProof_15]; exact swapApplyEqIff_2),
      fun m => (mvPolynomialLeOne_38 hO mvPolynomialInProof_1028 m).2, fun m => (mvPolynomialLtOne_21 hO hkerImpl Wo isOpenInProof_31 m).2, e⟩)
  · obtain ⟨ho, go, subringInProof_17, mvPolynomialInProof_1028, Wo, hAddNonneg_2, evalEvalInProof_15, isOpenInProof_31, hrel⟩ :=
      mvPolynomialIdentity_495 r hsurj matrixIntegralClosure mvPowerSeries_55 (MvPolynomial.X 1 ^ d) (MvPolynomial.X 0) hb gb
        (by simpa using hmem)
    have e := congrArg (MvPolynomial.map O.subtype) hrel
    simp only [map_sub, map_mul, map_add, map_pow, MvPolynomial.map_X, hPrimrecSuccEqZero_5, hHeval_2] at e
    exact Or.inr (Or.inr ⟨d, _, _, _, _, _, fun m => (mvPolynomialLeOne_38 hO ho m).2,
      mvPolynomialEqOne_17 hO hkerImpl ho (by rw [hAddNonneg_2]; exact hb0Impl),
      fun m => (mvPolynomialLeOne_38 hO go m).2,
      mvPolynomialEqOne_17 hO hkerImpl go (by rw [evalEvalInProof_15]; exact swapApplyEqIff_2),
      fun m => (mvPolynomialLeOne_38 hO mvPolynomialInProof_1028 m).2, fun m => (mvPolynomialLtOne_21 hO hkerImpl Wo isOpenInProof_31 m).2, e⟩)

theorem normBoundInProof_237 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (listHeightLog : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 0 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 1 * N + W) {γ μ : PadicAlgCl p}
    (hvImpl : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hlt
    exact (not_lt.mpr (norm_nonneg μ)) hlt
  have hLtOfLtOfLeIdentity_11 : 0 < ‖γ‖ := norm_pos_iff.mpr hγ
  obtain ⟨e, he1, heW⟩ : ∃ e : PadicAlgCl p, ‖e‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖e‖ := by
    rcases W.support.eq_empty_or_nonempty with hs | hs
    · refine ⟨0, by simp, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · simp [hm]
      · have hm' := MvPolynomial.mem_support_iff.mpr hm
        simp [hs] at hm'
    · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) hs
      refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
      by_cases hm : W.coeff m = 0
      · rw [hm, norm_zero]; exact norm_nonneg _
      · exact hm0 m (MvPolynomial.mem_support_iff.mpr hm)
  have hM0Impl : 0 ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_left (norm_nonneg c)
  have hM1 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < 1 :=
    max_lt hE.thin (max_lt he1 ((div_lt_one hLtOfLtOfLeIdentity_11).mpr hlt))
  obtain ⟨ρ, hTsupportEqBallSubsetBall, algebraMapInProof_148⟩ := aLtNorm p (Real.rpow_nonneg hM0Impl (((d + 1 : ℕ) : ℝ)⁻¹))
    (Real.rpow_lt_one hM0Impl hM1 (by positivity))
  have kInProof : 0 ≤ ‖ρ‖ := norm_nonneg ρ
  have hMaxEqBy_26 : max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) < ‖ρ‖ ^ (d + 1) := by
    have hp := pow_lt_pow_left₀ hTsupportEqBallSubsetBall (Real.rpow_nonneg hM0Impl _) (Nat.succ_ne_zero d)
    rwa [Real.rpow_inv_natCast_pow hM0Impl (Nat.succ_ne_zero d)] at hp
  have hNatDegreeStrictBound_2 : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ ^ d := pow_le_pow_of_le_one kInProof algebraMapInProof_148.le (Nat.le_succ d)
  have hExpEqMinLeRight : ‖ρ‖ ^ (d + 1) ≤ ‖ρ‖ := pow_le_of_le_one kInProof algebraMapInProof_148.le (Nat.succ_ne_zero d)
  have hcM : ‖c‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_left _ _
  have hOneLeMul_6 : ‖e‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) := le_max_of_le_right (le_max_left _ _)
  have hEvalIffNeMulNeZero : ‖μ‖ / ‖γ‖ ≤ max ‖c‖ (max ‖e‖ (‖μ‖ / ‖γ‖)) :=
    le_max_of_le_right (le_max_right _ _)
  have hDominantModulusEqLtOfLeOfNe : 0 < ‖ρ‖ := by linarith
  have hPowNeZeroDistinct_2 : ρ ≠ 0 := norm_pos_iff.mp hDominantModulusEqLtOfLeOfNe
  have hA : IntegralIdentityLogCondition c 0 ρ := by
    unfold IntegralIdentityLogCondition
    exact ⟨Or.inr rfl, hPowNeZeroDistinct_2, algebraMapInProof_148, by rw [norm_zero, max_eq_right kInProof]; linarith⟩
  obtain ⟨hcmp, -, hzvImpl⟩ := algebraMapIdentity_536 p H
  obtain ⟨hbdImpl, hunImpl⟩ := coeffEqMvPolynomial_15 p hE H hF hA
  have hlt' : ∀ s t : PadicAlgCl p, ‖s‖ < ‖t‖ →
      H.v 0 ρ (algebraMap (PadicAlgCl p) F s) < H.v 0 ρ (algebraMap (PadicAlgCl p) F t) :=
    fun s t hst => not_le.mp fun hle => absurd ((hcmp 0 ρ t s).mp hle) (not_le.mpr hst)
  obtain ⟨ev, logHeightLeFinrank⟩ : ∃ ev : MvPolynomial (Fin 3) (PadicAlgCl p) →ₐ[PadicAlgCl p] F,
      MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] = ev := ⟨_, rfl⟩
  simp only [logHeightLeFinrank] at hbdImpl hunImpl hvImpl
  have oneLeExpExp : ev Φ = η := by rw [← logHeightLeFinrank]; exact hE.root.symm
  have hClosedBallMembership : ev (MvPolynomial.X 0) = z := by rw [← logHeightLeFinrank]; simp
  have hX1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by rw [← logHeightLeFinrank]; simp
  have hX2 : ev (MvPolynomial.X 2) = η := by rw [← logHeightLeFinrank]; simp
  have key : ev A * ev h = z ^ d * ev g +
      (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) := by
    have hr := congrArg ev hrel
    simp only [map_sub, map_mul, map_add, map_pow, hClosedBallMembership, hX1, hX2, oneLeExpExp, sub_self, zero_mul,
      zero_add] at hr
    linear_combination hr
  have hDegIdentity_2 : H.v 0 ρ (ev h) = 1 := hunImpl h hh listHeightLog
  have hValuationIdentity_4 : H.v 0 ρ (ev g) = 1 := hunImpl g hg hg0
  have hNMembership : H.v 0 ρ (ev N) ≤ 1 := by
    have hb := hbdImpl N 1 (fun m => by simpa using hN m)
    simpa using hb
  have hvW : H.v 0 ρ (ev W) ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F e) := hbdImpl W e heW
  have hValuationEqOne_3 := hzvImpl ρ hA
  have hT : H.v 0 ρ (z ^ d * ev g) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    rw [Valuation.map_mul, hValuationIdentity_4, mul_one, Valuation.map_pow, hValuationEqOne_3, map_pow, Valuation.map_pow]
  have hR1 : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N) <
      H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    calc H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N)
        = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * H.v 0 ρ (ev N) := by
          rw [Valuation.map_mul, Valuation.map_div, hValuationEqOne_3, map_div₀, Valuation.map_div]
      _ ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) * 1 := by gcongr
      _ = H.v 0 ρ (algebraMap (PadicAlgCl p) F (c / ρ)) := mul_one _
      _ < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := hlt' _ _ (by
          rw [norm_div, norm_pow, div_lt_iff₀ hDominantModulusEqLtOfLeOfNe, ← pow_succ]; linarith)
  have hR2Impl : H.v 0 ρ (ev W) < H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) :=
    lt_of_le_of_lt hvW (hlt' _ _ (by rw [norm_pow]; linarith))
  have hy : H.v 0 ρ (algebraMap (PadicAlgCl p) F c / z * ev N + ev W) <
      H.v 0 ρ (z ^ d * ev g) := by
    rw [hT]; exact Valuation.map_add_lt _ hR1 hR2Impl
  have hAv : H.v 0 ρ (ev A) = H.v 0 ρ (algebraMap (PadicAlgCl p) F (ρ ^ d)) := by
    have hk := congrArg (H.v 0 ρ) key
    rw [Valuation.map_mul, hDegIdentity_2, mul_one, Valuation.map_add_eq_of_lt_left _ hy, hT] at hk
    exact hk
  have hfin := hvImpl ρ hA
  rw [Valuation.map_mul, hAv, ← Valuation.map_mul, ← map_mul] at hfin
  have hn := (hcmp 0 ρ _ _).mp hfin
  rw [norm_mul, norm_pow] at hn
  have hq : ‖μ‖ / ‖γ‖ < ‖ρ‖ ^ d := by linarith
  rw [div_lt_iff₀ hLtOfLtOfLeIdentity_11] at hq
  linarith

theorem normLtCoeff (p : ℕ) [Fact p.Prime] (W : MvPolynomial (Fin 3) (PadicAlgCl p))
    (hW : ∀ m, ‖W.coeff m‖ < 1) : ∃ w : PadicAlgCl p, ‖w‖ < 1 ∧ ∀ m, ‖W.coeff m‖ ≤ ‖w‖ := by
  rcases W.support.eq_empty_or_nonempty with h | h
  · refine ⟨0, by simp, fun m => ?_⟩
    have : W.coeff m = 0 := by
      rw [← MvPolynomial.notMem_support_iff, h]
      simp
    simp [this]
  · obtain ⟨m0, -, hm0⟩ := W.support.exists_max_image (fun m => ‖W.coeff m‖) h
    refine ⟨W.coeff m0, hW m0, fun m => ?_⟩
    by_cases hm : m ∈ W.support
    · exact hm0 m hm
    · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]
      exact norm_nonneg _

theorem xLtNorm_2 (p : ℕ) [Fact p.Prime] {x u : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hu : u < 1) (d : ℕ) :
    ∃ ρ : PadicAlgCl p, x < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧ ‖ρ‖ < (x / ‖ρ‖) ^ d ∧ u < (x / ‖ρ‖) ^ d := by
  set u' := max u ((1 + x) / 2) with maxInProof_126
  have hu' : u' < 1 := max_lt hu (by linarith)
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hMatrixBound : 0 < x * (1 - u') / (d + 1) := div_pos (mul_pos hx (by linarith)) hd
  obtain ⟨ρ, h1, h2⟩ := aLtNorm p hx.le
    (lt_min (by linarith : x < (1 + x) / 2) (by linarith : x < x + x * (1 - u') / (d + 1)))
  set r := ‖ρ‖ with maxInProof_116
  have hr : 0 < r := lt_trans hx h1
  have hb1 : r < (1 + x) / 2 := lt_of_lt_of_le h2 (min_le_left _ _)
  have hb2 : r < x + x * (1 - u') / (d + 1) := lt_of_lt_of_le h2 (min_le_right _ _)
  have hb2' : (r - x) * (d + 1) < x * (1 - u') := by
    have : r - x < x * (1 - u') / (d + 1) := by linarith
    exact (lt_div_iff₀ hd).mp this
  have hxr : x / r ≤ 1 := (div_le_one hr).mpr h1.le
  have hDivNonnegIdentity_6 : 0 ≤ x / r := div_nonneg hx.le hr.le
  have powBoundInProof_354 := one_add_mul_le_pow (a := x / r - 1) (by linarith) d
  rw [add_sub_cancel] at powBoundInProof_354
  have hkeyImpl : u' < 1 + (d : ℝ) * (x / r - 1) := by
    have e1 : (d : ℝ) * (x / r - 1) = -((d : ℝ) * (r - x) / r) := by
      field_simp
      ring
    rw [e1]
    have e2 : (d : ℝ) * (r - x) / r < 1 - u' := by
      rw [div_lt_iff₀ hr]
      have hd0Impl : (0 : ℝ) ≤ d := by positivity
      have hrx : 0 ≤ r - x := by linarith
      nlinarith
    linarith
  have hle1 : (1 + x) / 2 ≤ u' := le_max_right _ _
  have hle2 : u ≤ u' := le_max_left _ _
  refine ⟨ρ, h1, by linarith, ?_, ?_⟩ <;> linarith

theorem normBoundInProof_143 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (hc : c ≠ 0)
    {A h g M N W : MvPolynomial (Fin 3) (PadicAlgCl p)} {d : ℕ}
    (hh : ∀ m, ‖h.coeff m‖ ≤ 1) (listHeightLog : ‖h.coeff 0‖ = 1) (hg : ∀ m, ‖g.coeff m‖ ≤ 1)
    (hg0 : ‖g.coeff 0‖ = 1) (hN : ∀ m, ‖N.coeff m‖ ≤ 1) (hW : ∀ m, ‖W.coeff m‖ < 1)
    (hrel : A * h - MvPolynomial.X 1 ^ d * g = (MvPolynomial.X 2 - Φ) * M + MvPolynomial.X 0 * N + W) {γ μ : PadicAlgCl p}
    (hvImpl : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A) ≤
      H.v 0 ρ (algebraMap (PadicAlgCl p) F μ)) :
    ‖γ‖ ≤ ‖μ‖ := by
  by_contra hlt
  rw [not_le] at hlt
  have hγ : 0 < ‖γ‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  obtain ⟨w, hw1, hWBound⟩ := normLtCoeff p W hW
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨ρ, algebraMapInProof_148, algebraMapInProof_151, hLe_69, hLe_106⟩ := xLtNorm_2 p (u := max ‖w‖ (‖μ‖ / ‖γ‖)) hcpos
    hE.thin (max_lt hw1 ((div_lt_one hγ).mpr hlt)) d
  have hAdm : IntegralIdentityLogCondition c 0 ρ := by
    refine ⟨Or.inr rfl, ?_, algebraMapInProof_151, ?_⟩
    · rintro rfl
      rw [norm_zero] at algebraMapInProof_148
      linarith
    · rw [norm_zero, max_eq_right (norm_nonneg _)]
      exact algebraMapInProof_148
  obtain ⟨hPadicAlgCl_28, -, hPadicAlgCl_21⟩ := algebraMapIdentity_536 p H
  obtain ⟨hArg_9, hPadicAlgCl_40⟩ := coeffEqMvPolynomial_15 p hE H hF hAdm
  set ι := algebraMap (PadicAlgCl p) F with hι
  set e := MvPolynomial.aeval (R := PadicAlgCl p) ![z, ι c / z, η] with he
  set V := H.v 0 ρ with hV
  have hz : V z = V (ι ρ) := hPadicAlgCl_21 ρ hAdm
  have logHeightLeFinrank : e A * e h = (ι c / z) ^ d * e g + (z * e N + e W) := by
    have h1 := congrArg e hrel
    have hClosedBallMembership : e (MvPolynomial.X 0) = z := by simp [he]
    have hX1 : e (MvPolynomial.X 1) = ι c / z := by simp [he]
    have hX2 : e (MvPolynomial.X 2) = η := by simp [he]
    have hΦ : e Φ = η := hE.root.symm
    simp only [map_sub, map_mul, map_add, map_pow, hClosedBallMembership, hX1, hX2, hΦ, sub_self, zero_mul,
      zero_add] at h1
    rw [sub_eq_iff_eq_add] at h1
    rw [h1]
    ring
  have hDegIdentity_2 : V (e h) = 1 := hPadicAlgCl_40 h hh listHeightLog
  have hValuationIdentity_4 : V (e g) = 1 := hPadicAlgCl_40 g hg hg0
  have hNMembership : V (e N) ≤ 1 := by
    have := hArg_9 N 1 (by simpa using hN)
    simpa using this
  have hvW : V (e W) ≤ V (ι w) := hArg_9 W w hWBound
  set q : PadicAlgCl p := (c / ρ) ^ d with hq
  have hnq : ‖q‖ = (‖c‖ / ‖ρ‖) ^ d := by rw [hq, norm_pow, norm_div]
  have polynomialAeval_26 : V ((ι c / z) ^ d) = V (ι q) := by
    rw [map_pow, map_div₀, hz, hq]
    simp only [map_pow, map_div₀]
  have hlt' : ∀ s : PadicAlgCl p, ‖s‖ < ‖q‖ → V (ι s) < V (ι q) := fun s hs =>
    lt_of_not_ge fun h' => (not_le.mpr hs) ((hPadicAlgCl_28 0 ρ q s).mp h')
  have finsuppSingle_53 : V (z * e N + e W) < V (ι q) := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      calc V z * V (e N) ≤ V z * 1 := by gcongr
        _ = V (ι ρ) := by rw [mul_one, hz]
        _ < V (ι q) := hlt' ρ (by rw [hnq]; exact hLe_69)
    · exact lt_of_le_of_lt hvW (hlt' w (by rw [hnq]; exact lt_of_le_of_lt (le_max_left _ _) hLe_106))
  have hbig : V ((ι c / z) ^ d * e g) = V (ι q) := by rw [map_mul, hValuationIdentity_4, mul_one, polynomialAeval_26]
  have hA : V (e A) = V (ι q) := by
    have := congrArg V logHeightLeFinrank
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hbig]; exact finsuppSingle_53), hbig, map_mul, hDegIdentity_2,
      mul_one] at this
    exact this
  have h2 := hvImpl ρ hAdm
  rw [map_mul, hA, ← map_mul, ← map_mul] at h2
  have h3 := (hPadicAlgCl_28 0 ρ (γ * q) μ).mp h2
  rw [norm_mul, hnq] at h3
  have h4 : ‖μ‖ / ‖γ‖ < (‖c‖ / ‖ρ‖) ^ d := lt_of_le_of_lt (le_max_right _ _) hLe_106
  rw [div_lt_iff₀ hγ] at h4
  linarith

theorem detLogMembership_3 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) : (0 : F) ∈ detLog z c η := by
  refine ⟨0, 1, ?_, ?_, ?_, ?_⟩
  · intro m; simp
  · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  · simp
  · simp

theorem mvPolynomialMemDetLog_4 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (L : Subfield (PadicAlgCl p)) (ϖ : PadicAlgCl p) (hϖ : ‖ϖ‖ < 1)
    (hdisc : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖ϖ‖) (hAlgebraMapLeT : c ∈ L) (hCoeffMemL_2 : ∀ m, Φ.coeff m ∈ L)
    (A B : MvPolynomial (Fin 3) (PadicAlgCl p)) (hCoeffMemL : ∀ m, A.coeff m ∈ L) (hA : ∀ m, ‖A.coeff m‖ ≤ 1)
    (hB : ∀ m, ‖B.coeff m‖ ≤ 1) (hB0 : ‖B.coeff 0‖ = 1) {μ : PadicAlgCl p} (hμ : μ ≠ 0)
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B) ≤
      H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A / MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] B / algebraMap (PadicAlgCl p) F μ ∈ detLog z c η := by
  have hz : z ≠ 0 := fun h => X_ne_zero (transcendental_iff.mp hE.free X (by simp [h]))
  set ev := MvPolynomial.aeval (R := PadicAlgCl p) ![z, algebraMap (PadicAlgCl p) F c / z, η]
    with logHeightLeFinrank
  have e0 : ev (MvPolynomial.X 0) = z := by simp [logHeightLeFinrank]
  have e1 : ev (MvPolynomial.X 1) = algebraMap (PadicAlgCl p) F c / z := by simp [logHeightLeFinrank]
  have e2 : ev (MvPolynomial.X 2) = η := by simp [logHeightLeFinrank]
  have hConeEquivFrame : ev Φ = η := hE.root.symm
  obtain ⟨ackBound_4, kInProof⟩ := valuationIdentityEqAlgebraMap_2.existsPadicAlgCl_3 p c hE.thin
  obtain ⟨hPadicAlgCl_28, hPadicAlgCl_34, -⟩ := algebraMapIdentity_536 p H
  have integralClosureAdjoin : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ (ev P) = 1 :=
    fun P h1 h0 a ρ hA => (coeffEqMvPolynomial_15 p hE H hF hA).2 P h1 h0
  have hinv : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖P.coeff m‖ ≤ 1) →
      ‖P.coeff 0‖ = 1 → (ev P)⁻¹ ∈ detLog z c η := by
    intro P h1 h0
    refine ⟨1, P, ?_, h1, h0, ?_⟩
    · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
    · rw [map_one, one_div]
  have hNeInProof : ∀ g : F, H.v 0 ackBound_4 g = 1 → g ≠ 0 := by
    intro g hg h0
    rw [h0, map_zero] at hg
    exact zero_ne_one hg
  set t := ev A / ev B with htdef
  by_cases ht0Impl : t = 0
  · rw [ht0Impl, zero_div]; exact detLogMembership_3 p z η c
  obtain ⟨x0, hx0, hInlEqAeval⟩ := hPadicAlgCl_34 0 ackBound_4 t ht0Impl
  have key : ∀ n : ℕ, ∀ (γ : PadicAlgCl p) (A' : MvPolynomial (Fin 3) (PadicAlgCl p)) (w : F),
      γ ∈ L → (∀ m, A'.coeff m ∈ L ∧ ‖A'.coeff m‖ ≤ 1) → w⁻¹ ∈ detLog z c η →
      (∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ w = 1) → t = algebraMap (PadicAlgCl p) F γ * ev A' / w →
      ‖γ * ϖ ^ n‖ < ‖x0‖ → t / algebraMap (PadicAlgCl p) F μ ∈ detLog z c η := by
    intro n
    induction n with
    | zero =>
      intro γ A' w hγ hA' hw hvw htwImpl hn
      exfalso
      have hA1 := (coeffEqMvPolynomial_15 p hE H hF kInProof).1 A' 1 (fun m => by simpa using (hA' m).2)
      simp only [map_one] at hA1
      have hγx : H.v 0 ackBound_4 (algebraMap (PadicAlgCl p) F γ) ≤
          H.v 0 ackBound_4 (algebraMap (PadicAlgCl p) F x0) :=
        (hPadicAlgCl_28 0 ackBound_4 γ x0).2 (by simpa using hn.le)
      have h1 : H.v 0 ackBound_4 t ≤ H.v 0 ackBound_4 (algebraMap (PadicAlgCl p) F x0) := by
        rw [htwImpl, map_div₀, hvw 0 ackBound_4 kInProof, div_one, map_mul]
        calc H.v 0 ackBound_4 (algebraMap (PadicAlgCl p) F γ) * H.v 0 ackBound_4 (ev A')
            ≤ H.v 0 ackBound_4 (algebraMap (PadicAlgCl p) F γ) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact hγx
      exact absurd hInlEqAeval (not_lt.mpr h1)
    | succ n ih =>
      intro γ A' w hγ hA' hw hvw htwImpl hn
      have hw0 : w ≠ 0 := hNeInProof w (hvw 0 ackBound_4 kInProof)
      have latticeInProof_18 : ∀ m, Φ.coeff m ∈ L ∧ ‖Φ.coeff m‖ ≤ 1 := fun m => ⟨hCoeffMemL_2 m, hE.int m⟩
      have hLogEqBy_54 : algebraMap (PadicAlgCl p) F γ * ev A' = t * w := by
        rw [htwImpl]; field_simp
      have hv' : ∀ ρ, IntegralIdentityLogCondition c 0 ρ → H.v 0 ρ (algebraMap (PadicAlgCl p) F γ *
          MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F c / z, η] A') ≤
          H.v 0 ρ (algebraMap (PadicAlgCl p) F μ) := by
        intro ρ hA
        change H.v 0 ρ (algebraMap (PadicAlgCl p) F γ * ev A') ≤ _
        rw [hLogEqBy_54, map_mul, hvw 0 ρ hA, mul_one]
        exact hvImpl 0 ρ hA
      have fin : ‖γ‖ ≤ ‖μ‖ → t / algebraMap (PadicAlgCl p) F μ ∈ detLog z c η := by
        intro hCardIdentity_23
        have hmem : ev (MvPolynomial.C (γ / μ) * A') ∈ detLog z c η := by
          refine ⟨MvPolynomial.C (γ / μ) * A', 1, ?_, ?_, ?_, ?_⟩
          · intro m
            rw [MvPolynomial.coeff_C_mul, norm_mul, norm_div]
            have h1 : ‖γ‖ / ‖μ‖ ≤ 1 := div_le_one_of_le₀ hCardIdentity_23 (norm_nonneg _)
            calc ‖γ‖ / ‖μ‖ * ‖A'.coeff m‖ ≤ 1 * 1 :=
                mul_le_mul h1 (hA' m).2 (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          · intro m; rw [MvPolynomial.coeff_one]; split_ifs <;> simp
          · simp
          · rw [map_one, div_one]
        convert valuationIdentityEqAlgebraMap_2.mulMemDetLog p hmem hw using 1
        have hAlgebraMapDistinct_28 : algebraMap (PadicAlgCl p) F μ ≠ 0 := by simpa using hμ
        rw [htwImpl, map_mul, MvPolynomial.aeval_C, map_div₀]
        field_simp
      have zc : ∀ h N' : MvPolynomial (Fin 3) (PadicAlgCl p),
          (∀ m, h.coeff m ∈ L ∧ ‖h.coeff m‖ ≤ 1) → ‖h.coeff 0‖ = 1 →
          (∀ m, N'.coeff m ∈ L ∧ ‖N'.coeff m‖ < 1) → ev A' * ev h = ev N' →
          t / algebraMap (PadicAlgCl p) F μ ∈ detLog z c η := by
        intro h N' hh listHeightLog hN' hrel
        have hDegIdentity_2 := integralClosureAdjoin h (fun m => (hh m).2) listHeightLog
        have hFractionRing : ev h ≠ 0 := hNeInProof _ (hDegIdentity_2 0 ackBound_4 kInProof)
        have inlInr : N' ≠ 0 := by
          rintro rfl
          rw [map_zero, mul_eq_zero] at hrel
          rcases hrel with h1 | h1
          · exact ht0Impl (by rw [htwImpl, h1, mul_zero, zero_div])
          · exact hFractionRing h1
        have hsupp : N'.support.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty])
        obtain ⟨m0, hm0, hmax⟩ := N'.support.exists_max_image (fun m => ‖N'.coeff m‖) hsupp
        set e := N'.coeff m0 with hedef
        have he0 : e ≠ 0 := MvPolynomial.mem_support_iff.mp hm0
        have hle : ∀ m, ‖N'.coeff m‖ ≤ ‖e‖ := by
          intro m
          by_cases hm : m ∈ N'.support
          · exact hmax m hm
          · rw [MvPolynomial.notMem_support_iff.mp hm, norm_zero]; exact norm_nonneg _
        have hNormEqHdisc : ‖e‖ ≤ ‖ϖ‖ := hdisc e (hN' m0).1 (hN' m0).2
        have hAEqLeTrans : ∀ m, (MvPolynomial.C e⁻¹ * N').coeff m ∈ L ∧
            ‖(MvPolynomial.C e⁻¹ * N').coeff m‖ ≤ 1 := by
          intro m
          rw [MvPolynomial.coeff_C_mul]
          refine ⟨L.mul_mem (L.inv_mem (hN' m0).1) (hN' m).1, ?_⟩
          rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr he0), mul_one]
          exact hle m
        have hNe : ev N' = algebraMap (PadicAlgCl p) F e * ev (MvPolynomial.C e⁻¹ * N') := by
          rw [map_mul, MvPolynomial.aeval_C, ← mul_assoc, ← map_mul, mul_inv_cancel₀ he0,
            map_one, one_mul]
        refine ih (γ * e) (MvPolynomial.C e⁻¹ * N') (w * ev h) (L.mul_mem hγ (hN' m0).1) hAEqLeTrans
          ?_ ?_ ?_ ?_
        · rw [mul_inv]; exact valuationIdentityEqAlgebraMap_2.mulMemDetLog p hw (hinv h (fun m => (hh m).2) listHeightLog)
        · intro a ρ hA; rw [map_mul, hvw a ρ hA, hDegIdentity_2 a ρ hA, mul_one]
        · rw [htwImpl, map_mul, div_eq_div_iff hw0 (mul_ne_zero hw0 hFractionRing)]
          calc algebraMap (PadicAlgCl p) F γ * ev A' * (w * ev h)
              = algebraMap (PadicAlgCl p) F γ * (ev A' * ev h) * w := by ring
            _ = _ := by rw [hrel, hNe]; ring
        · calc ‖γ * e * ϖ ^ n‖ = ‖γ‖ * ‖e‖ * ‖ϖ‖ ^ n := by rw [norm_mul, norm_mul, norm_pow]
            _ ≤ ‖γ‖ * ‖ϖ‖ * ‖ϖ‖ ^ n := by gcongr
            _ = ‖γ * ϖ ^ (n + 1)‖ := by rw [norm_mul, norm_pow, pow_succ]; ring
            _ < ‖x0‖ := hn
      by_cases hc : c = 0
      · rcases mvPolynomialEqCoeff_25 p L Φ A' latticeInProof_18 hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, listHeightLog, hN, hW, hrel⟩ | ⟨d, h, g, M, N, W, hh, listHeightLog, hg, hg0, hN, hW, hrel⟩
        · refine zc h W hh listHeightLog hW ?_
          have h1 := congrArg ev hrel
          rw [hc, map_zero, zero_div] at e1
          simp only [map_add, map_mul, map_sub, e1, e2, hConeEquivFrame, sub_self, zero_mul, zero_add] at h1
          exact h1
        · exact fin (normBoundInProof_237 p hE H hF hh listHeightLog hg hg0 hN hW hrel hv')
      · rcases mvPolynomialEqCoeff_43 p L Φ A' latticeInProof_18 hE.zero hE.one hA' with
          ⟨h, M, N, W, hh, listHeightLog, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, listHeightLog, hg, hg0, hN, hW, hrel⟩ |
          ⟨d, h, g, M, N, W, hh, listHeightLog, hg, hg0, hN, hW, hrel⟩
        · refine zc h (MvPolynomial.C c * N + W) hh listHeightLog ?_ ?_
          · intro m
            rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul]
            refine ⟨L.add_mem (L.mul_mem hAlgebraMapLeT (hN m).1) (hW m).1, ?_⟩
            have cardInProof_126 : ‖c * N.coeff m‖ < 1 := by
              rw [norm_mul]
              exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hN m).2) hE.thin
            exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt cardInProof_126 (hW m).2)
          · have h1 := congrArg ev hrel
            simp only [map_add, map_mul, map_sub, e0, e1, e2, hConeEquivFrame, sub_self, zero_mul,
              zero_add] at h1
            rw [h1, map_add, map_mul, MvPolynomial.aeval_C]
            congr 1
            field_simp
        · exact fin (normBoundInProof_237 p hE H hF hh listHeightLog hg hg0 hN hW hrel hv')
        · exact fin (normBoundInProof_143 p hE H hF hc hh listHeightLog hg hg0 hN hW hrel hv')
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx0) hϖ
  refine key n 1 A (ev B) L.one_mem (fun m => ⟨hCoeffMemL m, hA m⟩) (hinv B hB hB0) (integralClosureAdjoin B hB hB0)
    ?_ ?_
  · rw [map_one, one_mul]
  · rw [one_mul, norm_pow]; exact hn

end algebraMapMemDetLog_10

theorem algebraMapMemDetLog (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η) (t : F) (μ : PadicAlgCl p)
    (ht : t ∈ detLog z c η) (hμ : μ ≠ 0)
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ t ≤ H.v a ρ (algebraMap (PadicAlgCl p) F μ)) :
    t / algebraMap (PadicAlgCl p) F μ ∈ detLog z c η := by
  obtain ⟨A, B, hA, hB, hB0, rfl⟩ := ht
  obtain ⟨L, ϖ, hϖ, hT, hdisc⟩ :=
    algebraMapMemDetLog_10.normBoundInProof_133 p (insert c (A.support.image A.coeff ∪ Φ.support.image Φ.coeff))
  have hmem : ∀ P : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m ∈ P.support, P.coeff m ∈ L) → ∀ m, P.coeff m ∈ L := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · exact hP m hm
    · have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
      rw [h0]
      exact L.zero_mem
  exact algebraMapMemDetLog_10.mvPolynomialMemDetLog_4 p hE H hF L ϖ hϖ hdisc (hT c (Finset.mem_insert_self _ _))
    (hmem Φ fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm))))
    A B (hmem A fun m hm => hT _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)))) hA hB hB0 hμ hvImpl

theorem algebraMapMemDetLog_10 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (hs : s ∈ detLog z c η) {ν : PadicAlgCl p} (hν : ν ≠ 0) {k : ℕ} (hk : c = 0 → k = 0)
    (hvImpl : ∀ a ρ, IntegralIdentityLogCondition c a ρ → H.v a ρ s ≤ H.v a ρ (algebraMap (PadicAlgCl p) F ν * z ^ k)) :
    s / (algebraMap (PadicAlgCl p) F ν * z ^ k) ∈ detLog z c η := by
  exact algebraMapMemDetLog_6 p hE H
    (fun t μ ht hμ hv' => algebraMapMemDetLog p hE H hF t μ ht hμ hv') hs hν hk hvImpl

theorem primrecSucc_5 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    (primrecSucc γ = 0 → γ = 1) ∧ (0 < primrecSucc γ → γ < 1) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hx : x = Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd x)).1,
      (ofLex (Multiplicative.toAdd x)).2)) := rfl
  simp only [logLeNatAbs, primrecSucc, h0, ↓reduceDIte, WithZero.unzero_coe] at hl ⊢
  constructor
  · intro ho
    rw [hx, hl, show (ofLex (Multiplicative.toAdd x)).2 = 0 by omega]
    rfl
  · intro ho
    rw [hx, hl, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      show (0 : ℝ ×ₗ ℤ) = toLex (0, 0) from rfl, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨rfl, by simp only; omega⟩

theorem algebraMapIdentity_625 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {a : PadicAlgCl p} (ha : subalgebraInProof c a) :
    (∀ t : PadicAlgCl p, t ≠ 0 → H.u a (algebraMap (PadicAlgCl p) F t) = 1) ∧
      H.u a (z - algebraMap (PadicAlgCl p) F a) < 1 := by
  obtain ⟨⟨hlg, subgroupZMod_3⟩, h1⟩ := H.place a ha
  refine ⟨fun t ht => (primrecSucc_5 ?_ (hlg _)).1 (subgroupZMod_3 t),
    (primrecSucc_5 ?_ (hlg _)).2 (by omega)⟩
  · rw [Ne, Valuation.zero_iff]
    exact (octic_map_nonzero (algebraMap (PadicAlgCl p) F)).mpr ht
  · intro h
    rw [h] at h1
    simp [primrecSucc] at h1

theorem aevalIdentity_524 {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {a : PadicAlgCl p} (ha : subalgebraInProof c a) (R : (PadicAlgCl p)[X]) :
    H.u a (aeval z R) ≤ 1 ∧ (R.eval a = 0 → H.u a (aeval z R) < 1) ∧
      (R.eval a ≠ 0 → H.u a (aeval z R) = 1) := by
  obtain ⟨hc, hza⟩ := algebraMapIdentity_625 H ha
  have hclImpl : ∀ t, H.u a (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t => by
    by_cases ht : t = 0
    · simp [ht]
    · exact (hc t ht).le
  have hz1Impl : H.u a z ≤ 1 := by
    calc H.u a z = H.u a ((z - algebraMap (PadicAlgCl p) F a) + algebraMap (PadicAlgCl p) F a) := by
          rw [sub_add_cancel]
      _ ≤ 1 := (Valuation.map_add _ _ _).trans (max_le hza.le (hclImpl a))
  have hle : ∀ S : (PadicAlgCl p)[X], H.u a (aeval z S) ≤ 1 := fun S => by
    induction S using Polynomial.induction_on' with
    | add S T hS hT => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hS hT)
    | monomial n t =>
      rw [aeval_monomial, map_mul, map_pow]
      exact mul_le_one' (hclImpl t) (pow_le_one' hz1Impl n)
  have hlt : ∀ S : (PadicAlgCl p)[X],
      H.u a ((z - algebraMap (PadicAlgCl p) F a) * aeval z S) < 1 := fun S => by
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le hza (hle S)
  refine ⟨hle R, fun hr => ?_, fun hr => ?_⟩
  · have e := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hr)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e
    rw [← e]
    exact hlt _
  · have hS : (R - C (R.eval a)).IsRoot a := by simp [IsRoot]
    have e0 := congrArg (aeval z) (mul_divByMonic_eq_iff_isRoot.mpr hS)
    simp only [map_mul, map_sub, aeval_X, aeval_C] at e0
    have e : aeval z R = algebraMap (PadicAlgCl p) F (R.eval a) +
        (z - algebraMap (PadicAlgCl p) F a) * aeval z ((R - C (R.eval a)) /ₘ (X - C a)) := by
      rw [e0]; ring
    rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hc _ hr]
    rw [hc _ hr]
    exact hlt _

theorem isCoprimeNeAeval {K F : Type} [Field K] [Field F] [Algebra K F] {z : F}
    (hz : Transcendental K z) {P Q : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ P' Q' : K[X], IsCoprime P' Q' ∧ P' ≠ 0 ∧ Q' ≠ 0 ∧
      aeval z Q' / aeval z P' = aeval z Q / aeval z P := by
  have hd0Impl : GCDMonoid.gcd P Q ≠ 0 := gcd_ne_zero_of_right hQ
  have ePImpl := EuclideanDomain.mul_div_cancel' hd0Impl (gcd_dvd_left P Q)
  have eQImpl := EuclideanDomain.mul_div_cancel' hd0Impl (gcd_dvd_right P Q)
  have hP' : P / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at ePImpl; exact hP ePImpl.symm
  have hQ' : Q / GCDMonoid.gcd P Q ≠ 0 := by
    intro h; rw [h, mul_zero] at eQImpl; exact hQ eQImpl.symm
  have ha : aeval z (GCDMonoid.gcd P Q) ≠ 0 := fun h => hd0Impl (transcendental_iff.mp hz _ h)
  refine ⟨_, _, isCoprime_div_gcd_div_gcd hQ, hP', hQ', ?_⟩
  have e1 := congrArg (aeval z) ePImpl
  have e2 := congrArg (aeval z) eQImpl
  rw [map_mul] at e1 e2
  rw [← e1, ← e2, mul_div_mul_left _ _ ha]

theorem powMemDetLog {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (z η : F) (c : PadicAlgCl p) (n : ℕ) : z ^ n ∈ detLog z c η := by
  refine ⟨MvPolynomial.X 0 ^ n, 1, fun m => ?_, fun m => ?_, by simp, by simp⟩
  · rw [MvPolynomial.coeff_X_pow]; split_ifs <;> simp
  · rw [MvPolynomial.coeff_one]; split_ifs <;> simp

theorem algebraMapDistinct_23 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (hs : s ∈ detLog z c η) (h0 : s ≠ 0) (hu : ∀ a, subalgebraInProof c a → H.u a s = 1) :
    ∃ (ν : PadicAlgCl p) (k m : ℕ), ν ≠ 0 ∧
      s * z ^ k / (algebraMap (PadicAlgCl p) F ν * z ^ m) ∈ detLog z c η ∧
      algebraMap (PadicAlgCl p) F ν * z ^ m / (s * z ^ k) ∈ detLog z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hz0Impl : z ≠ 0 := by simpa using hz X X_ne_zero
  obtain ⟨ρ, hρ⟩ := existsPadicAlgCl_3 p c hE.thin
  obtain ⟨P0, LatticeSubmoduleCondition, hv0Impl, hu0⟩ := H.split s h0
  have hClosedBallMembership : s * aeval z LatticeSubmoduleCondition / aeval z P0 ≠ 0 := by
    intro h
    have h1 := hv0Impl 0 ρ hρ
    rw [h, zero_sub, Valuation.map_neg, Valuation.map_one] at h1
    exact lt_irrefl _ h1
  have hP0 : P0 ≠ 0 := by rintro rfl; simp at hClosedBallMembership
  have hAevalGtElim : LatticeSubmoduleCondition ≠ 0 := by rintro rfl; simp at hClosedBallMembership
  obtain ⟨P, Q, hPQ, hP, hQ, he⟩ := isCoprimeNeAeval hE.free hP0 hAevalGtElim
  have hX : s * aeval z Q / aeval z P = s * aeval z LatticeSubmoduleCondition / aeval z P0 := by
    rw [mul_div_assoc, mul_div_assoc, he]
  rw [← hX] at hv0Impl hu0
  have hzPImpl := hz P hP
  have hzQ := hz Q hQ
  have hAevalIdentity_118 : ∀ a, subalgebraInProof c a → H.u a (aeval z Q) = H.u a (aeval z P) := by
    intro a ha
    obtain ⟨t, ht, h1⟩ := hu0 a ha
    have ht1Impl : (1 + t : PadicAlgCl p) ≠ 0 := by
      intro h
      have h2 : t = -1 := by linear_combination h
      rw [h2, norm_neg, norm_one] at ht
      exact lt_irrefl _ ht
    have hX1 : H.u a (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = algebraMap (PadicAlgCl p) F (1 + t) +
          (s * aeval z Q / aeval z P - 1 - algebraMap (PadicAlgCl p) F t) := by
        rw [map_add, map_one]; ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_]
      · exact (algebraMapIdentity_625 H ha).1 _ ht1Impl
      · rwa [(algebraMapIdentity_625 H ha).1 _ ht1Impl]
    rw [map_div₀, map_mul, hu a ha, one_mul, div_eq_one_iff_eq] at hX1
    · exact hX1
    · rwa [Ne, Valuation.zero_iff]
  have oneLeExpExp : ∀ a, subalgebraInProof c a → P.eval a = 0 → Q.eval a = 0 → False := by
    intro a _ hPa hQa
    obtain ⟨A, B, hAB⟩ := hPQ
    have h2 := congrArg (eval a) hAB
    simp [hPa, hQa] at h2
  have asIdealInProof_4 : ∀ a, subalgebraInProof c a → P.eval a ≠ 0 := by
    intro a ha hPa
    have h1 := (aevalIdentity_524 H ha P).2.1 hPa
    rw [← hAevalIdentity_118 a ha] at h1
    refine oneLeExpExp a ha hPa (by_contra fun hQa => ?_)
    rw [(aevalIdentity_524 H ha Q).2.2 hQa] at h1
    exact lt_irrefl _ h1
  have hLeTransIdentity_23 : ∀ a, subalgebraInProof c a → Q.eval a ≠ 0 := by
    intro a ha hQa
    have h1 := (aevalIdentity_524 H ha Q).2.1 hQa
    rw [hAevalIdentity_118 a ha] at h1
    refine oneLeExpExp a ha (by_contra fun hPa => ?_) hQa
    rw [(aevalIdentity_524 H ha P).2.2 hPa] at h1
    exact lt_irrefl _ h1
  obtain ⟨hPadicAlgCl_48, endInProof_4, hPadicAlgCl_25, hMStrictBound_2, hP1, hP2⟩ := mEqAeval p hE hP asIdealInProof_4
  obtain ⟨hPadicAlgCl_20, mQ, hPowIdentity_74, hMLeIntermediateField, hQ1Impl, hQ2Impl⟩ := mEqAeval p hE hQ hLeTransIdentity_23
  have wittVector_115 : algebraMap (PadicAlgCl p) F hPadicAlgCl_48 * z ^ endInProof_4 ≠ 0 :=
    mul_ne_zero ((octic_map_nonzero _).mpr hPadicAlgCl_25) (pow_ne_zero _ hz0Impl)
  have idealAbsNorm_17 : algebraMap (PadicAlgCl p) F hPadicAlgCl_20 * z ^ mQ ≠ 0 :=
    mul_ne_zero ((octic_map_nonzero _).mpr hPowIdentity_74) (pow_ne_zero _ hz0Impl)
  have hν : hPadicAlgCl_48 / hPadicAlgCl_20 ≠ 0 := div_ne_zero hPadicAlgCl_25 hPowIdentity_74
  have hN : algebraMap (PadicAlgCl p) F (hPadicAlgCl_48 / hPadicAlgCl_20) * z ^ endInProof_4 ≠ 0 :=
    mul_ne_zero ((octic_map_nonzero _).mpr hν) (pow_ne_zero _ hz0Impl)
  have hv1 : ∀ g, g ≠ 0 → g ∈ detLog z c η → g⁻¹ ∈ detLog z c η → ∀ a ρ, IntegralIdentityLogCondition c a ρ →
      H.v a ρ g = 1 := by
    intro g hg h1 h2 a ρ hA
    have a1 := (oneBound_414 p hE H hF h1).1 a ρ hA
    have a2 := (oneBound_414 p hE H hF h2).1 a ρ hA
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg))).mp a2)
  have hY : s * z ^ mQ / (algebraMap (PadicAlgCl p) F (hPadicAlgCl_48 / hPadicAlgCl_20) * z ^ endInProof_4) =
      s * aeval z Q / aeval z P * (aeval z P / (algebraMap (PadicAlgCl p) F hPadicAlgCl_48 * z ^ endInProof_4)) *
        (algebraMap (PadicAlgCl p) F hPadicAlgCl_20 * z ^ mQ / aeval z Q) := by
    have hAlgebraMapNeRoot_11 : algebraMap (PadicAlgCl p) F hPadicAlgCl_20 ≠ 0 := (octic_map_nonzero _).mpr hPowIdentity_74
    have hAlgebraMapNeRoot_9 : algebraMap (PadicAlgCl p) F hPadicAlgCl_48 ≠ 0 := (octic_map_nonzero _).mpr hPadicAlgCl_25
    rw [map_div₀]
    field_simp
  have hHahnSeriesIdentity : ∀ a ρ, IntegralIdentityLogCondition c a ρ →
      H.v a ρ (s * z ^ mQ / (algebraMap (PadicAlgCl p) F (hPadicAlgCl_48 / hPadicAlgCl_20) * z ^ endInProof_4)) = 1 := by
    intro a ρ hA
    have hX1 : H.v a ρ (s * aeval z Q / aeval z P) = 1 := by
      have e : s * aeval z Q / aeval z P = (s * aeval z Q / aeval z P - 1) + 1 := by ring
      rw [e, Valuation.map_add_eq_of_lt_right _ ?_, Valuation.map_one]
      rw [Valuation.map_one]
      exact hv0Impl a ρ hA
    rw [hY, map_mul, map_mul, hX1,
      hv1 _ (div_ne_zero hzPImpl wittVector_115) hP1 (by rw [inv_div]; exact hP2) a ρ hA,
      hv1 _ (div_ne_zero idealAbsNorm_17 hzQ) hQ2Impl (by rw [inv_div]; exact hQ1Impl) a ρ hA, one_mul, one_mul]
  have hs' : s * z ^ mQ ∈ detLog z c η := mulMemDetLog p hs (powMemDetLog z η c mQ)
  have hinImpl := algebraMapMemDetLog_10 p hE H hF hs' hν hMStrictBound_2 (fun a ρ hA => by
    rw [show s * z ^ mQ = s * z ^ mQ / (algebraMap (PadicAlgCl p) F (hPadicAlgCl_48 / hPadicAlgCl_20) * z ^ endInProof_4) *
        (algebraMap (PadicAlgCl p) F (hPadicAlgCl_48 / hPadicAlgCl_20) * z ^ endInProof_4) from (div_mul_cancel₀ _ hN).symm,
      map_mul, hHahnSeriesIdentity a ρ hA, one_mul])
  refine ⟨hPadicAlgCl_48 / hPadicAlgCl_20, mQ, endInProof_4, hν, hinImpl, ?_⟩
  have hinv := detLogMembership_8 p hE H hF hinImpl hρ (hHahnSeriesIdentity 0 ρ hρ)
  rwa [inv_div] at hinv

theorem primrecSuccIdentity_214 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ * δ) = primrecSucc γ + primrecSucc δ := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero hγ⟩
  obtain ⟨y, rfl⟩ : ∃ y : Multiplicative (ℝ ×ₗ ℤ), (y : Γ) = δ := ⟨_, WithZero.coe_unzero hδ⟩
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add]
  ring

theorem primrecSuccIdentity_21 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : primrecSucc (γ / δ) = primrecSucc γ - primrecSucc δ := by
  have h := primrecSuccIdentity_214 (div_ne_zero hγ hδ) hδ
  rw [div_mul_cancel₀ γ hδ] at h
  omega

theorem primrecSuccIff_52 {γ : Γ} (h0 : γ ≠ 0) (hl : logLeNatAbs γ = 0) :
    (γ ≤ 1 ↔ 0 ≤ primrecSucc γ) ∧ (γ = 1 ↔ primrecSucc γ = 0) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), (x : Γ) = γ := ⟨_, WithZero.coe_unzero h0⟩
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, WithZero.coe_inj, ← Multiplicative.toAdd_le,
    toAdd_one, ← toAdd_eq_zero]
  generalize Multiplicative.toAdd x = q at hl ⊢
  rw [Prod.Lex.le_iff]
  obtain ⟨⟨r, n⟩, rfl⟩ : ∃ w : ℝ × ℤ, toLex w = q := ⟨ofLex q, rfl⟩
  simp only [ofLex_toLex] at hl ⊢
  subst hl
  constructor
  · simp
  · constructor
    · intro h
      have h2 := congrArg (fun q => (ofLex q).2) h
      simp only [ofLex_toLex, ofLex_zero, Prod.snd_zero] at h2
      simp [h2]
    · intro h
      have : n = 0 := by omega
      subst this; rfl

theorem algebraMapEqOne_46 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : submoduleInProof_22 D z c)
    {b t : PadicAlgCl p} (hb : subalgebraInProof c b) (ht : t ≠ b) :
    H.u b (z - algebraMap (PadicAlgCl p) F t) = 1 := by
  have hP := H.place b hb
  have h1 : H.u b (algebraMap (PadicAlgCl p) F (b - t)) = 1 := by
    have hNeInProof : algebraMap (PadicAlgCl p) F (b - t) ≠ 0 := by
      simpa [sub_eq_zero] using ht.symm
    exact (primrecSuccIff_52 ((Valuation.ne_zero_iff _).mpr hNeInProof) (hP.1.1 _)).2.mpr (hP.1.2 _)
  have h2 : H.u b (z - algebraMap (PadicAlgCl p) F b) < 1 := by
    have subgroupZMod_3 := hP.2
    have hNeInProof : H.u b (z - algebraMap (PadicAlgCl p) F b) ≠ 0 := by
      intro h; rw [h] at subgroupZMod_3; simp [primrecSucc] at subgroupZMod_3
    have hl := primrecSuccIff_52 hNeInProof (hP.1.1 _)
    refine lt_of_le_of_ne (hl.1.mpr (by omega)) ?_
    intro h; have := hl.2.mp h; omega
  have e : z - algebraMap (PadicAlgCl p) F t =
      (z - algebraMap (PadicAlgCl p) F b) + algebraMap (PadicAlgCl p) F (b - t) := by
    rw [map_sub]; ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]

theorem primrecSuccEqPadicAlgCl (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (n : ℕ) : ∀ (s : F) (T : Finset (PadicAlgCl p)), s ∈ detLog z c η → s ≠ 0 → (∀ b ∈ T, subalgebraInProof c b) →
      (∀ b, subalgebraInProof c b → primrecSucc (H.u b s) ≠ 0 → b ∈ T) → ∑ b ∈ T, (primrecSucc (H.u b s)).toNat = n →
      ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ detLog z c η ∧
        aeval z P / (s * z ^ k) ∈ detLog z c η := by
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hz0Impl : z ≠ 0 := by simpa using hz X X_ne_zero
  induction n with
  | zero =>
    intro s T hs h0 _ hT hn
    have hu : ∀ a, subalgebraInProof c a → H.u a s = 1 := by
      intro a ha
      have hl := primrecSuccIff_52 ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
      have hle := hl.1.mp ((oneBound_414 p hE H hF hs).2 a ha)
      refine hl.2.mpr ?_
      by_contra subgroupZMod_3
      have := (Finset.sum_eq_zero_iff.mp hn) a (hT a ha subgroupZMod_3)
      omega
    obtain ⟨ν, k, m, hν, h1, h2⟩ := algebraMapDistinct_23 p hE H hF hs h0 hu
    have e : aeval z (C ν * X ^ m) = algebraMap (PadicAlgCl p) F ν * z ^ m := by simp
    refine ⟨C ν * X ^ m, k, by simp [hν], ?_, ?_⟩
    · rw [e]; exact h1
    · rw [e]; exact h2
  | succ n ih =>
    intro s T hs h0 hTi hT hn
    obtain ⟨a, haTImpl, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hn]; omega : ∑ b ∈ T, (primrecSucc (H.u b s)).toNat ≠ 0)
    have ha := hTi a haTImpl
    have hla := primrecSuccIff_52 ((Valuation.ne_zero_iff _).mpr h0) ((H.place a ha).1.1 s)
    have subgroupZMod_3 : 0 < primrecSucc (H.u a s) := by
      have := hla.1.mp ((oneBound_414 p hE H hF hs).2 a ha); omega
    have hlt : H.u a s < 1 := lt_of_le_of_ne ((oneBound_414 p hE H hF hs).2 a ha)
      (fun h => by have := hla.2.mp h; omega)
    have hza : z - algebraMap (PadicAlgCl p) F a ≠ 0 := by
      simpa using hz (X - C a) (X_sub_C_ne_zero a)
    set e : ℕ := if c = 0 then 0 else 1 with he
    have hwe : (if c = 0 then 1 else z) = z ^ e := by
      rw [he]; split_ifs <;> simp
    set s' := s * (if c = 0 then 1 else z) / (z - algebraMap (PadicAlgCl p) F a) with hs'
    have hDetLogIdentity_3 : s' ∈ detLog z c η := algebraMapMemDetLog_2 p hE H hF hs ha hlt
    have hFinitePlaceIdentity_2 : s' ≠ 0 := by
      rw [hs', hwe]; exact div_ne_zero (mul_ne_zero h0 (pow_ne_zero _ hz0Impl)) hza
    have hw : ∀ b, subalgebraInProof c b → H.u b (if c = 0 then 1 else z) = 1 := by
      intro b hb
      split_ifs with hc
      · exact map_one _
      · have hb0Impl : (0 : PadicAlgCl p) ≠ b := by
          rintro rfl; rcases hb.2 with h | h
          · exact hc h
          · rw [norm_zero] at h; linarith [norm_nonneg c]
        simpa using algebraMapEqOne_46 p H hb hb0Impl
    have hu' : ∀ b, subalgebraInProof c b → H.u b s' =
        H.u b s / H.u b (z - algebraMap (PadicAlgCl p) F a) := by
      intro b hb; rw [hs', map_div₀, map_mul, hw b hb, mul_one]
    have hotherImpl : ∀ b, subalgebraInProof c b → b ≠ a → primrecSucc (H.u b s') = primrecSucc (H.u b s) := by
      intro b hb hba
      rw [hu' b hb, algebraMapEqOne_46 p H hb (Ne.symm hba), div_one]
    have hat : primrecSucc (H.u a s') = primrecSucc (H.u a s) - 1 := by
      rw [hu' a ha, primrecSuccIdentity_21 ((Valuation.ne_zero_iff _).mpr h0)
        ((Valuation.ne_zero_iff _).mpr hza), (H.place a ha).2]
    obtain ⟨P', k', hP', h1, h2⟩ := ih s' T hDetLogIdentity_3 hFinitePlaceIdentity_2 hTi (by
      intro b hb hb0Impl
      by_cases hba : b = a
      · rw [hba]; exact haTImpl
      · exact hT b hb (by rwa [hotherImpl b hb hba] at hb0Impl)) (by
      have hsum := Finset.add_sum_erase T (fun b => (primrecSucc (H.u b s)).toNat) haTImpl
      have hsum' := Finset.add_sum_erase T (fun b => (primrecSucc (H.u b s')).toNat) haTImpl
      have hcong : ∑ b ∈ T.erase a, (primrecSucc (H.u b s')).toNat =
          ∑ b ∈ T.erase a, (primrecSucc (H.u b s)).toNat := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [hotherImpl b (hTi b (Finset.mem_of_mem_erase hb)) (Finset.ne_of_mem_erase hb)]
      rw [hat] at hsum'
      omega)
    have hHPIdentity_2 := hz P' hP'
    refine ⟨(X - C a) * P', k' + e, mul_ne_zero (X_sub_C_ne_zero a) hP', ?_, ?_⟩
    · convert h1 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring
    · convert h2 using 1
      rw [hs', hwe, map_mul, map_sub, aeval_X, aeval_C]
      field_simp
      ring

theorem pNeAeval_5 (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z η s : F} {c : PadicAlgCl p}
    {Φ : MvPolynomial (Fin 3) (PadicAlgCl p)} (hE : CharZeroMvPolynomialCondition_2 z c η Φ) (H : submoduleInProof_22 D z c) (hF : H.SignIdentityWittVectorCondition η)
    (hs : s ∈ detLog z c η) (h0 : s ≠ 0) :
    ∃ (P : (PadicAlgCl p)[X]) (k : ℕ), P ≠ 0 ∧ s * z ^ k / aeval z P ∈ detLog z c η ∧
      aeval z P / (s * z ^ k) ∈ detLog z c η := by
  exact primrecSuccEqPadicAlgCl p hE H hF _ s (subalgebraDistinct_7 p hE H hF h0).toFinset hs h0
    (fun b hb => ((Set.Finite.mem_toFinset _).mp hb).1)
    (fun b hb subgroupZMod_3 => (Set.Finite.mem_toFinset _).mpr ⟨hb, subgroupZMod_3⟩) rfl

end valuationIdentityEqAlgebraMap_2

theorem unfoldOver : OverSubmoduleCondition := by
  unfold OverSubmoduleCondition Over
  intro p _ F _ _ D z c η Φ hE H hF
  unfold SubElimCondition
  intro g hg
  obtain ⟨κ, s, t, hs, ht, ht0Impl, rfl⟩ := valuationIdentityEqAlgebraMap_2.detLogNeAlgebraMap p hE g
  have hκ : κ ≠ 0 := by rintro rfl; simp at hg
  have hs0 : s ≠ 0 := by rintro rfl; simp at hg
  have hAlgebraMapNeRoot_2 : algebraMap (PadicAlgCl p) F κ ≠ 0 := by simpa using hκ
  obtain ⟨Ps, flipCondition, hPs, h1, h2⟩ := valuationIdentityEqAlgebraMap_2.pNeAeval_5 p hE H hF hs hs0
  obtain ⟨Pt, kt, hEvalGtElim, h3, h4⟩ := valuationIdentityEqAlgebraMap_2.pNeAeval_5 p hE H hF ht ht0Impl
  have hz : ∀ P : (PadicAlgCl p)[X], P ≠ 0 → aeval z P ≠ 0 := fun P hP h0 =>
    hP (transcendental_iff.mp hE.free P h0)
  have hz0Impl : z ≠ 0 := by simpa using hz X X_ne_zero
  have hzs : aeval z Ps ≠ 0 := hz Ps hPs
  have hzt : aeval z Pt ≠ 0 := hz Pt hEvalGtElim
  set P0 : (PadicAlgCl p)[X] := C κ * Ps * X ^ kt with hP0
  set LatticeSubmoduleCondition : (PadicAlgCl p)[X] := Pt * X ^ flipCondition with hAevalGtElim
  have hAevalDistinct_10 : P0 ≠ 0 := by simp [hP0, hκ, hPs]
  have hAevalDistinct_13 : LatticeSubmoduleCondition ≠ 0 := by simp [hAevalGtElim, hEvalGtElim]
  have hd0Impl : GCDMonoid.gcd P0 LatticeSubmoduleCondition ≠ 0 := gcd_ne_zero_of_right hAevalDistinct_13
  have ePImpl := EuclideanDomain.mul_div_cancel' hd0Impl (gcd_dvd_left P0 LatticeSubmoduleCondition)
  have eQImpl := EuclideanDomain.mul_div_cancel' hd0Impl (gcd_dvd_right P0 LatticeSubmoduleCondition)
  have hP : P0 / GCDMonoid.gcd P0 LatticeSubmoduleCondition ≠ 0 := by
    intro h; rw [h, mul_zero] at ePImpl; exact hAevalDistinct_10 ePImpl.symm
  have hQ : LatticeSubmoduleCondition / GCDMonoid.gcd P0 LatticeSubmoduleCondition ≠ 0 := by
    intro h; rw [h, mul_zero] at eQImpl; exact hAevalDistinct_13 eQImpl.symm
  have ha := hz _ hd0Impl
  have e1 := congrArg (aeval z) ePImpl
  have e2 := congrArg (aeval z) eQImpl
  simp only [map_mul, hP0, hAevalGtElim, aeval_C, map_pow, aeval_X] at e1 e2
  have maxWronskianRatio : aeval z (P0 / GCDMonoid.gcd P0 LatticeSubmoduleCondition) = algebraMap (PadicAlgCl p) F κ * aeval z Ps * z ^ kt /
      aeval z (GCDMonoid.gcd P0 LatticeSubmoduleCondition) := by
    rw [eq_div_iff ha, mul_comm]; exact e1
  have eq : aeval z (LatticeSubmoduleCondition / GCDMonoid.gcd P0 LatticeSubmoduleCondition) = aeval z Pt * z ^ flipCondition / aeval z (GCDMonoid.gcd P0 LatticeSubmoduleCondition) := by
    rw [eq_div_iff ha, mul_comm]; exact e2
  refine ⟨P0 / GCDMonoid.gcd P0 LatticeSubmoduleCondition, LatticeSubmoduleCondition / GCDMonoid.gcd P0 LatticeSubmoduleCondition, isCoprime_div_gcd_div_gcd hAevalDistinct_13, hP, hQ,
    ?_, ?_⟩
  · convert valuationIdentityEqAlgebraMap_2.mulMemDetLog p h1 h4 using 1
    rw [maxWronskianRatio, eq]
    field_simp
  · convert valuationIdentityEqAlgebraMap_2.mulMemDetLog p h2 h3 using 1
    rw [maxWronskianRatio, eq]
    field_simp

end Arithmetic.PadicValuationGraphs
end
end
