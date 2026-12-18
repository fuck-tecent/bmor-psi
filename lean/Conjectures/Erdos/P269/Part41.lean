import Conjectures.Erdos.P269.Part40
noncomputable section
/- Inlined local module OrdinaryWallUniformHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Fixed powers for the height, chart, and jump estimates in the canonical coefficient. -/
namespace Erdos269Proof

private theorem wall_const_mul_rpow_le {R c h : ℝ} (hR : 0 < R) {a : ℕ}
    (hc : c ≤ R ^ (a : ℝ)) : c * R ^ h ≤ R ^ (h + (a : ℝ)) := by
  rw [Real.rpow_add hR, mul_comm (R ^ h)]
  exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hR.le _)

/-- The bounds depend only on the fixed ordinate, dimension, roster ceiling, and chart distortion. -/
theorem exists_clockWall_uniform_height_powers
    (r d N : ℕ) {h Q : ℝ} (m : ℝ) {V : ℝ} (P : ℝ) (hh : 0 ≤ h) (hQ : 1 ≤ Q)
    (hV : 0 ≤ V) :
    ∃ dirHeight basisHeight chartHeight dualHeight : ℝ,
      0 ≤ dirHeight ∧ 0 ≤ basisHeight ∧ 0 ≤ chartHeight ∧ 0 ≤ dualHeight ∧
      ∀ R ≥ (2 : ℝ),
        let H := R ^ h
        let M := wallIntegerBasisCoordinateBound r d H * Q
        let coordBound := (Nat.factorial d : ℝ) * ((r : ℝ) * H ^ 2) ^ d
        Q * (Real.sqrt r * H) ≤ R ^ dirHeight ∧ M ≤ R ^ basisHeight ∧
        coordBound ≤ R ^ chartHeight ∧ coordBound ^ d ≤ R ^ chartHeight ∧
        P * (Nat.factorial d : ℝ) * coordBound ^ d ≤ R ^ chartHeight ∧
        (2 / m) * (2 * V) ≤ R ^ dualHeight ∧
        (d : ℝ) * M * (N : ℝ) * (2 * V) ≤ R ^ dualHeight := by
  let f := (Nat.factorial d : ℝ)
  let k := h * 2 * (d : ℝ)
  let Cdir := Q * Real.sqrt r
  let Cbasis := f * (1 + (r : ℝ)) ^ d * Q
  let Cden := f * (r : ℝ) ^ d
  let Cweight := P * f * Cden ^ d
  let Cchart := max Cden (max (Cden ^ d) Cweight)
  let Cdual := max ((2 / m) * (2 * V)) ((d : ℝ) * Cbasis * (N : ℝ) * (2 * V))
  obtain ⟨aDir, hDir⟩ := exists_wall_height_constant_exponent Cdir
  obtain ⟨aBasis, hBasis⟩ := exists_wall_height_constant_exponent Cbasis
  obtain ⟨aChart, hChart⟩ := exists_wall_height_constant_exponent Cchart
  obtain ⟨aDual, hDual⟩ := exists_wall_height_constant_exponent Cdual
  have hk : 0 ≤ k := by dsimp [k]; positivity
  refine ⟨h + aDir, k + aBasis, k + k * (d : ℝ) + aChart, k + aDual,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro R hR H M coordBound
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hH : 1 ≤ H := Real.one_le_rpow hR₁ hh
  have hf : 0 ≤ f := Nat.cast_nonneg (Nat.factorial d)
  have hH2 : 1 ≤ H ^ 2 := one_le_pow₀ hH
  have hHpow : (H ^ 2) ^ d = R ^ k := by
    dsimp only [H, k]
    rw [← Real.rpow_mul_natCast hR₀.le h 2]
    push_cast
    exact (Real.rpow_mul_natCast hR₀.le (h * 2) d).symm
  have hM : M ≤ Cbasis * R ^ k := by
    have hsum : 1 + (r : ℝ) * H ^ 2 ≤ (1 + (r : ℝ)) * H ^ 2 := by
      calc
        _ ≤ H ^ 2 + (r : ℝ) * H ^ 2 := add_le_add hH2 le_rfl
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1 + (r : ℝ) * H ^ 2 by positivity) hsum d
    calc
      M ≤ f * ((1 + (r : ℝ)) * H ^ 2) ^ d * Q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hf)
          (zero_le_one.trans hQ)
      _ = _ := by rw [mul_pow, hHpow]; dsimp [Cbasis]; ring
  have hDen : coordBound = Cden * R ^ k := by
    dsimp only [coordBound, Cden, f]
    rw [mul_pow, hHpow]
    ring
  have hDenPow : coordBound ^ d = Cden ^ d * R ^ (k * (d : ℝ)) := by
    rw [hDen, mul_pow, ← Real.rpow_mul_natCast hR₀.le]
  have hChartHeight (C t : ℝ) (hC : C ≤ Cchart) (ht : t ≤ k + k * (d : ℝ)) :
      C * R ^ t ≤ R ^ (k + k * (d : ℝ) + (aChart : ℝ)) :=
    (wall_const_mul_rpow_le hR₀ (hC.trans (hChart R hR))).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (add_le_add ht le_rfl))
  refine ⟨?_, hM.trans (wall_const_mul_rpow_le hR₀ (hBasis R hR)), ?_, ?_, ?_, ?_, ?_⟩
  · change Q * (Real.sqrt r * R ^ h) ≤ _
    rw [← mul_assoc]
    exact wall_const_mul_rpow_le hR₀ (hDir R hR)
  · rw [hDen]
    exact hChartHeight _ _ (le_max_left _ _) (le_add_of_nonneg_right (mul_nonneg hk (Nat.cast_nonneg _)))
  · rw [hDenPow]
    exact hChartHeight _ _ ((le_max_left _ _).trans (le_max_right _ _)) (le_add_of_nonneg_left hk)
  · rw [hDenPow]
    change P * f * (Cden ^ d * R ^ (k * (d : ℝ))) ≤ _
    rw [← mul_assoc]
    exact hChartHeight _ _ ((le_max_right _ _).trans (le_max_right _ _)) (le_add_of_nonneg_left hk)
  · exact ((le_max_left _ _).trans (hDual R hR)).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (le_add_of_nonneg_left hk))
  · calc
      _ ≤ (d : ℝ) * (Cbasis * R ^ k) * (N : ℝ) * (2 * V) := by gcongr
      _ = ((d : ℝ) * Cbasis * (N : ℝ) * (2 * V)) * R ^ k := by ring
      _ ≤ _ := wall_const_mul_rpow_le hR₀ ((le_max_right _ _).trans (hDual R hR))

/-- Lower powers for the ordinary gap and the common volume-times-jump scale. -/
theorem exists_clockWall_uniform_scale_powers (d : ℕ) {c h κ dirHeight basisHeight : ℝ}
    (hc : 0 < c) (hh : 0 ≤ h) (hκ : 0 ≤ κ)
    (hDir : 0 ≤ dirHeight) (hBasis : 0 ≤ basisHeight) :
    ∃ gapDepth scaleDepth : ℝ, 0 ≤ gapDepth ∧ 0 ≤ scaleDepth ∧
      ∀ R ≥ (2 : ℝ), ∀ {rayBound M : ℝ}, 0 < rayBound → 0 < M →
        rayBound ≤ R ^ dirHeight → M ≤ R ^ basisHeight →
        let gap := min 1 (c / 2) * R ^ (-(h * κ))
        R ^ (-gapDepth) ≤ gap ∧ R ^ (-scaleDepth) ≤
          ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * (gap / rayBound) := by
  let g := min 1 (c / 2)
  have hg : 0 < g := lt_min (by norm_num) (half_pos hc)
  obtain ⟨aGap, hGap⟩ := exists_wall_height_constant_inverse_exponent hg
  obtain ⟨aFact, hFact⟩ := exists_wall_height_constant_exponent (Nat.factorial d : ℝ)
  let gapDepth := h * κ + (aGap : ℝ)
  let volumeDepth := basisHeight * (d : ℝ) + (aFact : ℝ)
  have hGapNonneg : 0 ≤ gapDepth := by dsimp [gapDepth]; positivity
  have hVolNonneg : 0 ≤ volumeDepth := by dsimp [volumeDepth]; positivity
  refine ⟨gapDepth, volumeDepth + (gapDepth + dirHeight), hGapNonneg, by positivity, ?_⟩
  intro R hR rayBound M hray hM hRayBound hMBound gap
  have hR₀ : 0 < R := (by norm_num : (0 : ℝ) < 2).trans_le hR
  have hgap : R ^ (-gapDepth) ≤ gap := by
    dsimp only [gapDepth, gap]
    rw [neg_add, Real.rpow_add hR₀, mul_comm (g : ℝ)]
    exact mul_le_mul_of_nonneg_left (hGap R hR) (Real.rpow_nonneg hR₀.le _)
  have hgapPos : 0 < gap := (Real.rpow_pos_of_pos hR₀ _).trans_le hgap
  have hmass : (Nat.factorial d : ℝ) * M ^ d ≤ R ^ volumeDepth := by
    calc
      _ ≤ (Nat.factorial d : ℝ) * (R ^ basisHeight) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le hMBound d) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hR₀.le]
        exact wall_const_mul_rpow_le hR₀ (hFact R hR)
  have hmassPos : 0 < (Nat.factorial d : ℝ) * M ^ d :=
    mul_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hM _)
  have hInvMass : R ^ (-volumeDepth) ≤ ((Nat.factorial d : ℝ) * M ^ d)⁻¹ := by
    rw [Real.rpow_neg hR₀.le]
    exact inv_anti₀ hmassPos hmass
  have hjump : R ^ (-(gapDepth + dirHeight)) ≤ gap / rayBound := by
    rw [neg_add, Real.rpow_add hR₀, Real.rpow_neg hR₀.le dirHeight, div_eq_mul_inv]
    exact mul_le_mul hgap (inv_anti₀ hray hRayBound) (inv_nonneg.mpr (Real.rpow_nonneg hR₀.le _)) hgapPos.le
  refine ⟨hgap, ?_⟩
  rw [neg_add, Real.rpow_add hR₀]
  exact mul_le_mul hInvMass hjump (Real.rpow_nonneg hR₀.le _) (inv_nonneg.mpr hmassPos.le)

theorem wall_point_coefficient_floor_le {R exponent exponentCap cost costCap : ℝ}
    (hR : 1 ≤ R) (hcost : 0 < cost) (hcostCap : cost ≤ costCap) (hexponent : exponent ≤ exponentCap) :
    R ^ (-exponentCap) / costCap ≤ R ^ (-exponent) / cost := by
  have hp := Real.rpow_le_rpow_of_exponent_le hR (neg_le_neg hexponent)
  gcongr

/-- The exponent and interpolation cost can be chosen before the actual ray and cone roster. -/
theorem exists_wallPoint_uniform_coefficient_floor (coneMax rayMax ambientDim wallDim : ℕ)
    {scaleDepth chartHeight gapDepth dualHeight : ℝ}
    (hscale : 0 ≤ scaleDepth) (hchart : 0 ≤ chartHeight) (hgap : 0 ≤ gapDepth) (hdual : 0 ≤ dualHeight) :
    ∃ exponentCap costCap : ℝ, 0 ≤ exponentCap ∧ 0 < costCap ∧
      ∀ {R : ℝ}, 1 ≤ R → ∀ {nWallCones nWallRays nRays kWall : ℕ},
        nWallCones ≤ coneMax → nWallRays ≤ nRays → nRays ≤ rayMax → kWall ≤ nWallRays →
      let exponent := scaleDepth + chartHeight * ((nWallCones + nWallRays * wallDim * kWall : ℕ) : ℝ) +
        (gapDepth + dualHeight) * (nRays : ℝ)
      R ^ (-exponentCap) / costCap ≤ R ^ (-exponent) / wallPointCoefficientCost nRays ambientDim := by
  obtain ⟨costCap, hcostPos, hcost⟩ := exists_wallPointCoefficientCost_cap rayMax ambientDim
  let exponentCap := scaleDepth + chartHeight * ((coneMax + rayMax * wallDim * rayMax : ℕ) : ℝ) +
    (gapDepth + dualHeight) * (rayMax : ℝ)
  have hcap : 0 ≤ exponentCap := by dsimp only [exponentCap]; positivity
  refine ⟨exponentCap, costCap, hcap, hcostPos, ?_⟩
  intro R hR nWallCones nWallRays nRays kWall hCones hWallRays hRays hK exponent
  exact wall_point_coefficient_floor_le hR (wallPointCoefficientCost_pos _ _) (hcost _ hRays)
    (wall_point_coefficient_exponent_le (d := wallDim) hCones hWallRays hRays hK hchart hgap hdual)

end Erdos269Proof

end

/- Inlined local module SpectralClockPointBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Uniform power bounds for the point coefficient and operator of the actual frame. -/
namespace Erdos269Proof

open Matrix MeasureTheory
open scoped Classical




private theorem clockPointBudget_cones_nonempty {E σ C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype σ] [Fintype C]
    {k : ℕ} (cones : Finset C) (amp : Unit × C → ℝ)
    (chart : E ≃L[ℝ] (σ → ℝ)) (dirs : Unit × C → Fin k → E)
    {lower : ℝ} (hLower : 0 < lower) {α : σ →₀ ℕ}
    (hCoeff : lower ≤ |(pointDistributionCoordinateSymbol (({()} : Finset Unit) ×ˢ cones)
      amp chart dirs).coeff α|) : Nonempty C := by
  by_contra h
  have hz : cones = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun c _ => h ⟨c⟩
  rw [hz, Finset.product_empty] at hCoeff
  exact hLower.not_ge (by
    simpa only [pointDistributionCoordinateSymbol, Finset.sum_empty, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply, abs_zero] using hCoeff)

/-- Fix the powers before the frame, for a given wall rank. -/
theorem exists_spectralClock_point_budget_at_rank {r d : ℕ} (hd : d ≤ r)
    (prime : Fin r → ℕ) (hprime : ∀ i, (prime i).Prime) (hprimeInj : Function.Injective prime)
    {c cL κ hR : ℝ} (hc : 0 < c) (hcL : 0 < cL) (hκ : 0 ≤ κ) (hhR : 0 ≤ hR)
    (hsep : PrimeLogSeparation prime cL κ) (hprimeMin : ∀ i, c ≤ spectralReciprocals prime i) :
    ∃ dirDepth opDepth pointDepth cost : ℝ,
      0 ≤ dirDepth ∧ 0 ≤ opDepth ∧ 0 ≤ pointDepth ∧ 0 < cost ∧
      ∀ {ref : Fin r} {X h H τ ℓ μ g : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals prime) ref X h H τ ℓ μ g c),
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      ∀ (p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0),
      let split := clockWallTargetSplit W u ref p q hwall
      let K := clockWallTargetBase W u ref p q
      let wallInner : InnerProductSpace ℝ K := Submodule.innerProductSpace (clockReferenceWall W u ref p q)
      letI wallSpace : NormedSpace ℝ K := wallInner.toNormedSpace
      letI wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
      let a := clockGraphSlope (E := K) (wallNormed := wallSpace) W u ref split
      let b := clockGraphOffset (E := K) (wallNormed := wallSpace) W u ref split
      let target := clockWallTargetBlockIndex W u ref p q hwall Finset.univ
        (Finset.mem_univ p) (Finset.mem_univ q)
      let hs := fun i => hc.trans_le (frame.speed_ge i)
      ∀ (A : Matrix (Fin r) (Fin d) ℤ) (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
        {height : ℝ} (D : WeightedMinClockRosterData (E := K) (wallNormed := wallSpace)
          W u ref split Finset.univ height),
      let base := basis.map (clockWallTargetSliceEquiv W u ref p q frame.speed.property hs).toLinearEquiv
      let wallVolume := @volume (clockWallTargetBase W u ref p q) _
      let chart := @clockCurvatureBasisChart K _ wallInner (Module.Finite.of_basis base) d base
      let Cones := WeightedMinClockCones (E := K) (wallNormed := wallSpace) D d
      let cones : Finset Cones := Finset.univ
      let rays : Finset (Cones × Fin d) := Finset.univ
      let own (k : Cones) := Finset.univ.image (Prod.mk k)
      let direction := @weightedMinClockDirection witnessLatticeDiscrete columnSpaceLatticeFull r d K _ wallSpace W u ref split Finset.univ height
        D frame.speed.property hs
      let pair := WeightedMinClockRosterData.pair (E := K) (wallNormed := wallSpace) D target
      p ≠ q → @transverseWallPhaseBlocks (Fin r) K _ wallSpace Finset.univ a b 0 = {b p} →
      @wallBlockLabels (Fin r) K _ wallSpace Finset.univ a b 0 (b p) = {p, q} →
      WeightedMinClockBlockPair.p (E := K) (wallNormed := wallSpace) pair = p →
      WeightedMinClockBlockPair.q (E := K) (wallNormed := wallSpace) pair = q →
      Function.Injective A.mulVec →
      (∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j)) →
      ∀ {R : ℝ}, 2 ≤ R → 0 ≤ height → height ≤ R ^ hR → (∀ i j, |(A i j : ℝ)| ≤ R ^ hR) →
      (∀ i j, |(frame.columns i j : ℝ)| ≤ R ^ hR) →
      2 * R ^ hR * (X ^ (g - τ - ℓ) / c ^ 2) ≤ cL * (R ^ hR) ^ (-κ) / 2 →
      Nonempty Cones ∧ (∀ i, ‖direction i‖ ≤ R ^ dirDepth) ∧
        (R ^ dirDepth) ^ rays.card ≤ R ^ opDepth ∧
        ∃ α, R ^ (-pointDepth) / cost ≤
          |(@pointDistributionCoordinateSymbol (K × ℝ) (Fin d ⊕ Unit) _ wallProduct _ _
          (rays.card - d) (({()} : Finset Unit) ×ˢ cones)
          (fun jc => (1 : ℝ) * @weightedMinClockConeWeight witnessLatticeDiscrete columnSpaceLatticeFull r d K _ wallSpace _
            W u ref split Finset.univ height D frame.speed.property hs base wallVolume
            (fun i => (prime i : ℝ)) jc.2)
          chart (fun jc => pointDirectionTuple (rays.card - d) ((rays \ own jc.2).toList.map direction))).coeff α| := by
  let Ncones := r ^ 3 * (2 ^ r * 2 ^ (2 * 2 ^ r))
  let N := Ncones * r
  let v₀ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (spectralReciprocals prime)
  let Q := 1 + (‖v₀‖ + (r : ℝ) * c) / c
  let V := (d : ℝ) + 1
  have hQ : 1 ≤ Q := le_add_of_nonneg_right (by positivity)
  obtain ⟨dirDepth, basisDepth, chartDepth, dualDepth, hDir, hBasis, hChart, hDual, hheight⟩ :=
    exists_clockWall_uniform_height_powers r d N c (V := V) (∏ i, (prime i : ℝ))
      hhR hQ (by positivity)
  obtain ⟨gapDepth, scaleDepth, hGap, hScale, hscale⟩ :=
    exists_clockWall_uniform_scale_powers d hcL hhR hκ hDir hBasis
  obtain ⟨pointDepth, cost, hPoint, hCost, hfloor⟩ := exists_wallPoint_uniform_coefficient_floor
    Ncones N (Fintype.card (Fin d ⊕ Unit)) d hScale hChart hGap hDual
  let opDepth := dirDepth * (N : ℝ)
  refine ⟨dirDepth, opDepth, pointDepth, cost, hDir, by positivity, hPoint, hCost, ?_⟩
  intro ref X h H τ ℓ μ g frame W u p q hwall split K wallInner a b target hs A basis height D
    base wallVolume chart Cones cones rays own direction pair hpq hlevels hlabels hpick hqick
    hAinj hAcast R hR₂ hheight₀ hheightR hA hcolumns hbudget
  let wallSpace : NormedSpace ℝ K := wallInner.toNormedSpace
  let wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
  let wallFinite : FiniteDimensional ℝ K := Module.Finite.of_basis base
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR₂
  have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
  have hnear (i : Fin r) : |u i - spectralReciprocals prime i| ≤ X ^ (g - τ - ℓ) := by
    rw [abs_sub_comm]
    exact frame.speed_close i
  have hQ' (i : Fin r) : 1 + ‖u‖ / |u i| ≤ Q := by
    rw [abs_of_pos (hs i)]
    exact add_le_add le_rfl (le_trans
      (div_le_div_of_nonneg_right (frame.uniform_reference_bounds hc).2.1 (hs i).le)
      (div_le_div_of_nonneg_left (by positivity) hc (frame.speed_ge i)))
  let M := wallIntegerBasisCoordinateBound r d (R ^ hR) * (1 + ‖u‖ / |u p|)
  let rayBound := (1 + ‖u‖ / |u ref|) * (Real.sqrt r * R ^ hR)
  have hM : 0 < M := mul_pos (wallIntegerBasisCoordinateBound_pos _ _ _) (by positivity)
  have hRay : 0 < rayBound := by
    have hr : 0 < (r : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt p.isLt
    exact mul_pos (by positivity) (mul_pos (Real.sqrt_pos.2 hr) (Real.rpow_pos_of_pos hR₀ _))
  obtain ⟨hDir', hBasis', hChart', hChartD, hWeights, hNormal, hLifts⟩ := hheight R hR₂
  have hM' : M ≤ wallIntegerBasisCoordinateBound r d (R ^ hR) * Q :=
    mul_le_mul_of_nonneg_left (hQ' p) (wallIntegerBasisCoordinateBound_pos _ _ _).le
  have hRay' : rayBound ≤ R ^ dirDepth :=
    (mul_le_mul_of_nonneg_right (hQ' ref) (by positivity)).trans hDir'
  obtain ⟨hGap', hScale'⟩ := hscale R hR₂ hRay hM hRay' (hM'.trans hBasis')
  obtain ⟨ambBasis, hAmbBasis⟩ := integer_column_real_basis frame.columns frame.columns_injective
  obtain ⟨hG, hjump⟩ := clockWallTargetJump_lower W u ref p q hwall frame.speed.property hpq
    (hprime p) (hprime q) ambBasis frame.columns hAmbBasis hsep hcL hκ hR₁ hhR hc
    frame.speed_ge hprimeMin hnear hbudget hcolumns
  have hchart : ‖chart.symm.toContinuousLinearMap‖ ≤ V :=
    @clockCurvatureProductChart_inverse_norm witnessLatticeDiscrete columnSpaceLatticeFull
      K _ wallInner wallFinite d
      ((Module.finrank_eq_card_basis base).trans (Fintype.card_fin d))
  have hNrays : rays.card ≤ N :=
    @weightedMinClockDirection_count_le witnessLatticeDiscrete columnSpaceLatticeFull
      r d K _ wallSpace W u ref split Finset.univ height D hd
  have hNcones : cones.card ≤ Ncones := by
    rw [Finset.card_univ]
    exact @weightedMinClockCones_card_le witnessLatticeDiscrete columnSpaceLatticeFull
      r d K _ wallSpace W u ref split Finset.univ height D
  let normal := wallCovectorCoordinates (split.trans chart) (clockWallTargetForm W u ref p q)
  let wallRays := ordinarySymbolWallRays rays (fun i => chart (direction i)) normal
  let wallCones := ordinarySymbolWallCones cones own (fun i => chart (direction i)) normal
  have hWallRays : wallRays.card ≤ rays.card := Finset.card_filter_le _ _
  have hWallCones : wallCones.card ≤ cones.card := by
    apply Finset.card_le_card
    intro k hk
    simp only [wallCones, ordinarySymbolWallCones, Finset.mem_filter] at hk
    exact hk.1
  have hNormal' : (2 / c) * (2 * ‖chart.symm.toContinuousLinearMap‖) ≤ R ^ dualDepth := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hchart (by norm_num)) (by positivity)).trans hNormal
  have hLifts' : (d : ℝ) * M * (((wallRays).card - d : ℕ) : ℝ) *
      (2 * ‖chart.symm.toContinuousLinearMap‖) ≤ R ^ dualDepth := by
    have hN : (((wallRays).card - d : ℕ) : ℝ) ≤ N := by exact_mod_cast (Nat.sub_le _ _).trans (hWallRays.trans hNrays)
    have hMQ : 0 < wallIntegerBasisCoordinateBound r d (R ^ hR) * Q :=
      mul_pos (wallIntegerBasisCoordinateBound_pos _ _ _) (zero_lt_one.trans_le hQ)
    refine le_trans ?_ hLifts
    gcongr <;> positivity
  obtain ⟨α, _, hα⟩ := exists_weightedMinClock_canonical_point_coefficient
    W u ref p q hwall D frame.speed.property hs basis A hAinj hAcast chart hpq hlevels hlabels hpick hqick
    prime hprime hprimeInj hsep hcL hκ hR₁ hhR hc frame.speed_ge hprimeMin hnear hbudget hA hheightR
    hChart hDual hGap hG hjump hGap' hScale' hChart' hChartD hWeights hNormal' hLifts'
  have hcoeffLower := hfloor (R := R) hR₁ (hWallCones.trans hNcones) hWallRays hNrays
    (Nat.sub_le wallRays.card d)
  unfold wallPointCoefficientCost at hcoeffLower
  simp only [Fintype.card_fin] at hα
  have hCoeff := hcoeffLower.trans hα
  have hCoe : Nonempty Cones :=
    @clockPointBudget_cones_nonempty witnessLatticeDiscrete columnSpaceLatticeFull
      (K × ℝ) (Fin d ⊕ Unit) Cones _ wallProduct _ _
      (rays.card - d) cones _ chart _ _ (div_pos (Real.rpow_pos_of_pos hR₀ (-pointDepth)) hCost) α hCoeff
  refine ⟨hCoe, ?_, ?_, α, hCoeff⟩
  · intro i
    have h := @weightedMinClockDirection_norm_le witnessLatticeDiscrete columnSpaceLatticeFull
      r d K _ wallSpace W u ref split Finset.univ height
      D frame.speed.property hs 1 hheight₀ (clockWallTargetSplit_norm_le W u ref p q hwall) i
    have h' := mul_le_mul_of_nonneg_left hheightR (Real.sqrt_nonneg (r : ℝ))
    have hstep : (1 : ℝ) * ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * height)) ≤ rayBound := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    exact h.trans (hstep.trans hRay')
  · calc
      _ ≤ (R ^ dirDepth) ^ N := pow_le_pow_right₀ (Real.one_le_rpow hR₁ hDir) hNrays
      _ = _ := by rw [← Real.rpow_mul_natCast hR₀.le]

end Erdos269Proof

end

/- Inlined local module SpectralClockOrdinaryPair. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Select the ordinary clock pair in the actual bounded integer spectral frame. -/
namespace Erdos269Proof

open Matrix




theorem PrimeSpectralMeshFrame.speed_pair_ne_zero {r : ℕ} {v : Fin r → ℝ} {ref : Fin r}
    {X h H τ ℓ μ g c cR κ M : ℝ} (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (hsep : TwoCoordinateSeparation v cR κ) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    (hmargin : M * X ^ (g - τ - ℓ) < cR * M ^ (-κ))
    (i j : Fin r) (hij : i ≠ j) (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0)
    (hM : 1 + |(a : ℝ)| + |(b : ℝ)| ≤ M) :
    (a : ℝ) * (frame.speed : EuclideanSpace ℝ (Fin r)) i +
      (b : ℝ) * (frame.speed : EuclideanSpace ℝ (Fin r)) j ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin r) := frame.speed
  let ε := X ^ (g - τ - ℓ)
  intro hz
  have hε : 0 ≤ ε := (abs_nonneg _).trans (frame.speed_close i)
  have hpos : 0 < 1 + |(a : ℝ)| + |(b : ℝ)| := by linarith [abs_nonneg (a : ℝ), abs_nonneg (b : ℝ)]
  have hbound : |(a : ℝ) * v i + (b : ℝ) * v j| ≤ M * ε := by
    rw [show (a : ℝ) * v i + (b : ℝ) * v j =
      (a : ℝ) * (v i - u i) + (b : ℝ) * (v j - u j) by
        change (a : ℝ) * u i + (b : ℝ) * u j = 0 at hz
        linear_combination hz]
    calc
      _ ≤ |(a : ℝ) * (v i - u i)| + |(b : ℝ) * (v j - u j)| := abs_add_le _ _
      _ ≤ |(a : ℝ)| * ε + |(b : ℝ)| * ε := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (frame.speed_close i) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (frame.speed_close j) (abs_nonneg _))
      _ = (|(a : ℝ)| + |(b : ℝ)|) * ε := by rw [add_mul]
      _ ≤ M * ε := mul_le_mul_of_nonneg_right (by linarith) hε
  have hlo := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hpos hM (neg_nonpos.mpr hκ)) hcR.le).trans (hsep i j hij a b hn)
  exact (hmargin.trans_le hlo).not_ge hbound

/-- The separation threshold is chosen for all possible ranks before the actual frame. -/
theorem exists_uniform_spectralClock_ordinary_pair {r : ℕ} (hr : 3 ≤ r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ degree : ℕ,
    ∀ {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c cR κ M : ℝ}
      (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (hc : 0 < c),
      TwoCoordinateSeparation v cR κ → 0 < cR → 0 ≤ κ →
      1 + 2 * frame.columnHeight ≤ M → 1 + 2 * (C * (frame.columnHeight + 1) ^ degree) ≤ M →
      M * X ^ (g - τ - ℓ) < cR * M ^ (-κ) →
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      ∃ p q : Fin r, p ≠ q ∧ ∃ hwall : clockWallTargetForm W u ref p q ≠ 0,
        let K := clockWallTargetBase W u ref p q
        let wallSpace : NormedSpace ℝ K := clockReferenceWallNormedSpace W u ref p q
        let a := clockWallTargetSlope W u ref p q hwall
        let b := clockWallTargetOffset W u ref p q hwall
        @transverseWallPhaseBlocks (Fin r) K _ wallSpace Finset.univ a b 0 = {b p} ∧
          @wallBlockLabels (Fin r) K _ wallSpace Finset.univ a b 0 (b p) = {p, q} := by
  classical
  let I := {s : Fin (r + 1) // 3 ≤ s.val}
  have hselect (i : I) := clockCovector_exists_unique_wall (s := i.val.val) (by omega : 2 ≤ r) i.property
  choose C hC k hselect using hselect
  let Csum := ∑ i, C i
  let degree := Finset.univ.sup k
  have hCsum (i : I) : C i ≤ Csum := Finset.single_le_sum
    (fun j _ => zero_le_one.trans (hC j)) (Finset.mem_univ i)
  have hCsum₁ : 1 ≤ Csum := by
    let i : I := ⟨⟨r, Nat.lt_succ_self r⟩, hr⟩
    exact (hC i).trans (hCsum i)
  refine ⟨Csum, hCsum₁, degree, ?_⟩
  intro v ref X h H τ ℓ μ g c cR κ M frame hc hsep hcR hκ hheight hdegree hmargin W u
  let i : I := ⟨⟨frame.dimension, Nat.lt_succ_of_le frame.dimension_le⟩, frame.dimension_ge⟩
  have hle : k i ≤ degree := Finset.le_sup (f := k) (Finset.mem_univ i)
  have hcap : 1 + 2 * (C i * (frame.columnHeight + 1) ^ k i) ≤ M := by
    have hb : 1 ≤ frame.columnHeight + 1 := by linarith [frame.columnHeight_nonneg]
    have hh := mul_le_mul (hCsum i) (pow_le_pow_right₀ hb hle) (by positivity)
      (zero_le_one.trans hCsum₁)
    linarith only [hh, hdegree]
  obtain ⟨basis, hbasis⟩ := integer_column_real_basis frame.columns frame.columns_injective
  let w := basis.equivFunL frame.speed
  have hw (j : Fin r) : u j = clockCovectorEvaluation w (clockCoordinateCovector frame.columns j) := by
    rw [clockCovectorEvaluation_coordinate]
    exact (congrFun (wall_integer_basis_mulVec basis frame.columns hbasis frame.speed) j).symm
  have hs (j : Fin r) : 0 < u j := hc.trans_le (frame.speed_ge j)
  have hpos (j : Fin r) : 0 < clockCovectorEvaluation w (clockCoordinateCovector frame.columns j) :=
    hw j ▸ hs j
  have hrows (i j : Fin r) (hij : i ≠ j) (a b : ℤ) (hn : a ≠ 0 ∨ b ≠ 0)
      (hM : 1 + |(a : ℝ)| + |(b : ℝ)| ≤ M) :
      (a : ℝ) * clockCovectorEvaluation w (clockCoordinateCovector frame.columns i) +
        (b : ℝ) * clockCovectorEvaluation w (clockCoordinateCovector frame.columns j) ≠ 0 := by
    rw [← hw i, ← hw j]
    exact frame.speed_pair_ne_zero hsep hcR hκ hmargin i j hij a b hn hM
  obtain ⟨p, q, hpq, hD, _, hunique⟩ := hselect i frame.columns w frame.columnHeight M
    frame.columnHeight_nonneg frame.columnHeight_bound frame.columns_injective hheight hcap hpos hrows
  have hwall := clockReferenceWall_covector_ne_zero_of_ordinary_pair W u ref p q frame.speed.property
    (hs ref).ne' (hs p).ne' (hs q).ne' frame.columns basis hbasis w hw hD
  have hne (i j : Fin r) (hij : i ≠ j) : normalizedClockCovectorDiff frame.columns w i j ≠ 0 :=
    normalizedClockCovector_sub_ne_zero frame.columns w (hpos i)
      (clockCoordinateCovector_pair_independent frame.columns w frame.columnHeight_bound hheight hpos hrows hij)
  exact ⟨p, q, hpq, hwall, clockWallTarget_blocks W u ref p q hwall frame.speed.property hs basis
    frame.columns hbasis w hw hne hunique Finset.univ (Finset.mem_univ _) (Finset.mem_univ _)⟩

end Erdos269Proof

end

/- Inlined local module OrdinaryWallCoordinateBasis. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A common bounded integral basis for a rational coordinate slice. -/

namespace Erdos269Proof

open Matrix

private def coordinateSliceConstraintMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (J : Finset (Fin r)) : Matrix (Fin (m + r)) (Fin r) ℤ :=
  fun i j => Fin.addCases (fun l => A l j) (fun l => if l ∈ J ∧ j = l then 1 else 0) i

private theorem coordinateSliceConstraintMatrix_bound {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (J : Finset (Fin r)) {B : ℝ} (hB : 1 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∀ i j, |(coordinateSliceConstraintMatrix A J i j : ℝ)| ≤ B := by
  intro i j
  refine Fin.addCases ?_ ?_ i
  · intro l
    simpa [coordinateSliceConstraintMatrix] using hA l j
  · intro l
    simp only [coordinateSliceConstraintMatrix, Fin.addCases_right]
    split_ifs
    · norm_num
      exact hB
    · norm_num
      linarith

private theorem meshModeKernel_coordinateSliceConstraintMatrix {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (J : Finset (Fin r)) :
    meshModeKernel (coordinateSliceConstraintMatrix A J) = coordinateZeroSubspace (meshModeKernel A) J := by
  ext x
  rw [mem_coordinateZeroSubspace, mem_meshModeKernel, mem_meshModeKernel]
  have hrow (i : Fin r) :
      (∑ j, (coordinateSliceConstraintMatrix A J (Fin.natAdd m i) j : ℝ) * x j) =
        if i ∈ J then x i else 0 := by
    by_cases hi : i ∈ J <;> simp [coordinateSliceConstraintMatrix, Fin.addCases_right, hi, apply_ite, ite_mul]
  constructor
  · intro h
    refine ⟨fun l => ?_, fun i hi => ?_⟩
    · simpa [coordinateSliceConstraintMatrix] using h (Fin.castAdd r l)
    · simpa [hrow i, hi] using h (Fin.natAdd m i)
  · rintro ⟨hA, hJ⟩ i
    refine Fin.addCases ?_ ?_ i
    · intro l
      simpa [coordinateSliceConstraintMatrix] using hA l
    · intro l
      rw [hrow]
      split_ifs with hi
      · exact hJ l hi
      · rfl

/-- Choose a bounded integral chart of the coordinate-zero slice before choosing any sign cell.
All cones on that slice can use this same basis and Haar conversion. -/
theorem coordinateZeroSubspace_bounded_integer_basis (m r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (A : Matrix (Fin m) (Fin r) ℤ) (B : ℝ),
      1 ≤ B → (∀ i j, |(A i j : ℝ)| ≤ B) →
      ∀ J : Finset (Fin r),
        let W := coordinateZeroSubspace (meshModeKernel A) J
        ∃ s ≤ r, ∃ D : Matrix (Fin r) (Fin s) ℤ, ∃ b : Module.Basis (Fin s) ℝ W,
          Function.Injective D.mulVec ∧ integerColumnSpace D = W ∧
          (∀ i j, |(D i j : ℝ)| ≤ C * (B + 1) ^ k) ∧
          (∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (D.col j)) ∧
          (∀ j, 1 ≤ ‖b j‖ ∧ ‖b j‖ ≤ Real.sqrt r * (C * (B + 1) ^ k)) := by
  let g (q : Fin (m + r + 1)) := meshKernelHeight (m + r) r q
  obtain ⟨C, hC, k, hCbound⟩ := polynomialUpperBound_finite_sup g
    (fun q => meshKernelHeight_polynomial (m + r) r q)
  refine ⟨C, hC, k, fun A B hB hA J => ?_⟩
  have hB₀ : 0 ≤ B := by linarith
  let M := coordinateSliceConstraintMatrix A J
  obtain ⟨q, hq, s, D, hD, hspace, hdim, hheight⟩ :=
    mesh_mode_kernel_integer_columns M hB₀ (coordinateSliceConstraintMatrix_bound A J hB hA)
  have hS : s ≤ r := by omega
  let W := coordinateZeroSubspace (meshModeKernel A) J
  have hW : integerColumnSpace D = W := hspace.trans (meshModeKernel_coordinateSliceConstraintMatrix A J)
  have hbnd (i : Fin r) (j : Fin s) : |(D i j : ℝ)| ≤ C * (B + 1) ^ k := by
    let q' : Fin (m + r + 1) := ⟨q, by omega⟩
    exact (hheight i j).trans ((Finset.le_sup' (fun l => g l B) (Finset.mem_univ q')).trans
      (hCbound B hB₀).2)
  obtain ⟨a, ha⟩ := integer_column_real_basis D hD
  let e := LinearEquiv.ofEq (integerColumnSpace D) W hW
  let b := a.map e
  have hb (j : Fin s) : (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (D.col j) := by
    simpa only [b, Module.Basis.map_apply, e, LinearEquiv.coe_ofEq_apply] using ha j
  refine ⟨s, hS, D, b, hD, hW, hbnd, hb, fun j => ?_⟩
  have hne : D.col j ≠ 0 := by
    intro hz
    have h := hb j
    rw [hz, map_zero] at h
    exact b.ne_zero j (Subtype.ext h)
  have hn := integerEuclideanCast_norm_bounds (D.col j) hne
    (by positivity : 0 ≤ C * (B + 1) ^ k) (fun i => hbnd i j)
  rw [← hb j] at hn
  exact hn

end Erdos269Proof

end

/- Inlined local module SpectralClockOrdinaryRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One bounded integer basis and the ordered cone roster from the actual spectral modes. -/
namespace Erdos269Proof

open Matrix
open scoped Classical




theorem exists_uniform_spectralClock_ordinary_roster (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ degree : ℕ,
    ∀ {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
      (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (p q : Fin r),
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      ∀ (hwall : clockWallTargetForm W u ref p q ≠ 0) (B : ℝ),
      1 ≤ B → (∀ i j, |(frame.modes i j : ℝ)| ≤ B) →
      let height := C * (B + 1) ^ degree
      let K := clockWallTargetBase W u ref p q
      let wallSpace : NormedSpace ℝ K := clockReferenceWallNormedSpace W u ref p q
      let split := clockWallTargetSplit W u ref p q hwall
      let target := clockWallTargetBlockIndex W u ref p q hwall Finset.univ
        (Finset.mem_univ p) (Finset.mem_univ q)
      ∃ d ≤ r, ∃ A : Matrix (Fin r) (Fin d) ℤ,
        ∃ basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}),
        ∃ D : WeightedMinClockRosterData (E := K) (wallNormed := wallSpace) W u ref split Finset.univ height,
          Function.Injective A.mulVec ∧
          (∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j)) ∧
          (∀ i j, |(A i j : ℝ)| ≤ height) ∧
          let pair := WeightedMinClockRosterData.pair (E := K) (wallNormed := wallSpace) D target
          WeightedMinClockBlockPair.p (E := K) (wallNormed := wallSpace) pair = p ∧
            WeightedMinClockBlockPair.q (E := K) (wallNormed := wallSpace) pair = q := by
  have hbasis (k : Fin (r + 1)) := coordinateZeroSubspace_bounded_integer_basis k.val r
  have hcone (k : Fin (r + 1)) := bounded_coordinateSignSet_hull k.val r
  choose Cb hCb db hbasis using hbasis
  choose Cc hCc dc hcone using hcone
  let C := ∑ k, (Cb k + Cc k)
  let degree := Finset.univ.sup (fun k => max (db k) (dc k))
  have hC : 0 < C := Finset.sum_pos (fun i _ => add_pos (hCb i) (hCc i)) Finset.univ_nonempty
  have hupper (k : Fin (r + 1)) {B : ℝ} (hB : 1 ≤ B) :
      Cb k * (B + 1) ^ db k ≤ C * (B + 1) ^ degree ∧
      Cc k * (B + 1) ^ dc k ≤ C * (B + 1) ^ degree := by
    have hCk : Cb k + Cc k ≤ C :=
      Finset.single_le_sum (fun i _ => (add_pos (hCb i) (hCc i)).le) (Finset.mem_univ k)
    have hd : max (db k) (dc k) ≤ degree :=
      Finset.le_sup (f := fun j => max (db j) (dc j)) (Finset.mem_univ k)
    have hb : 1 ≤ B + 1 := by linarith
    have hb' : 0 ≤ B + 1 := zero_le_one.trans hb
    exact ⟨mul_le_mul ((le_add_of_nonneg_right (hCc k).le).trans hCk)
      (pow_le_pow_right₀ hb ((le_max_left _ _).trans hd)) (pow_nonneg hb' _) hC.le,
      mul_le_mul ((le_add_of_nonneg_left (hCb k).le).trans hCk)
        (pow_le_pow_right₀ hb ((le_max_right _ _).trans hd)) (pow_nonneg hb' _) hC.le⟩
  refine ⟨C, hC, degree, ?_⟩
  intro v ref X h H τ ℓ μ g c frame p q W u hwall B hB hmodes height K wallSpace split target
  let k : Fin (r + 1) := ⟨frame.modeCount, Nat.lt_succ_of_le (frame.modeCount_le.trans (Nat.sub_le _ _))⟩
  have hBasis := hbasis k frame.modes B hB hmodes {p, q}
  dsimp only at hBasis
  rw [← frame.columns_span] at hBasis
  obtain ⟨d, hd, A, basis, hA, _, hAheight, hAcast, _⟩ := hBasis
  let P := clockWallTargetPairSelector W u ref p q hwall Finset.univ
    (Finset.mem_univ p) (Finset.mem_univ q)
  let Blocks := WeightedMinClockBlocks (E := K) (wallNormed := wallSpace) W u ref split Finset.univ
  let slice (b : Blocks) :=
    WeightedMinClockWallSlice (E := K) (wallNormed := wallSpace) W u ref split Finset.univ (P b)
  have hcell (b : Blocks)
      (sign : wallCoordinateActive (slice b) → Bool) :
      Nonempty (WeightedMinClockCell (R := slice b) (wallCoordinateSign sign) height) := by
    let j := WeightedMinClockBlockPair.p (E := K) (wallNormed := wallSpace) (P b)
    let l := WeightedMinClockBlockPair.q (E := K) (wallNormed := wallSpace) (P b)
    let J : Finset (Fin r) := {j, l}
    have hr := hcone k frame.modes B hB hmodes J (wallCoordinateSign sign) (wallCoordinateSign_ne_zero sign)
    dsimp only at hr
    rw [← frame.columns_span] at hr
    obtain ⟨n, hn, z, ray, hcast, hheight, hnorm, hsection, hhull⟩ := hr
    have hc := (hupper k hB).2
    exact ⟨{
      n := n
      ray := ray
      section_pos := hsection
      hull_eq := hhull
      generator_count := hn
      z := z
      ray_cast := hcast
      height := fun i j => (hheight i j).trans hc
      ray_norm := fun i => ⟨(hnorm i).1,
        (hnorm i).2.trans (mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _))⟩ }⟩
  let D : WeightedMinClockRosterData (E := K) (wallNormed := wallSpace) W u ref split Finset.univ height :=
    WeightedMinClockRosterData.mk (E := K) (wallNormed := wallSpace) P
      (fun b sign => Classical.choice (hcell b sign))
  exact ⟨d, hd, A, basis, D, hA, hAcast, (fun i j => (hAheight i j).trans (hupper k hB).1),
    clockWallTargetPairSelector_at_target W u ref p q hwall Finset.univ
      (Finset.mem_univ p) (Finset.mem_univ q)⟩

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockPointPowerTransfer. -/
section



/-! Transfer the relative point coefficient and operator norm to the block height. -/
namespace Erdos269Proof

open Filter

/-- The fixed interpolation cost can be absorbed into any positive exponent margin. -/
theorem eventually_wall_point_operator_ratio {costCap exponent dirExponent μ ε : ℝ}
    (hC : 0 < costCap) (hexponent : 0 ≤ exponent) (hdir : 0 ≤ dirExponent) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ {R M : ℝ}, 1 ≤ R → R ≤ Y ^ μ → M ≤ R ^ dirExponent →
      M * Y ^ (-(μ * (exponent + dirExponent) + ε)) ≤ R ^ (-exponent) / costCap := by
  have hcost : ∀ᶠ Y : ℝ in atTop, costCap ≤ Y ^ ε :=
    tendsto_atTop.mp (tendsto_rpow_atTop hε) costCap
  filter_upwards [eventually_ge_atTop (1 : ℝ), hcost] with Y hY hCY
  intro R M hR hheight hM
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hpositivePower : R ^ (exponent + dirExponent) ≤ Y ^ (μ * (exponent + dirExponent)) := by
    rw [Real.rpow_mul hY₀.le]
    exact Real.rpow_le_rpow hR₀.le hheight (add_nonneg hexponent hdir)
  have hnegativePower : Y ^ (-(μ * (exponent + dirExponent))) ≤ R ^ (-(exponent + dirExponent)) := by
    rw [Real.rpow_neg hY₀.le, Real.rpow_neg hR₀.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hR₀ _) hpositivePower
  have hcostInv : Y ^ (-ε) ≤ costCap⁻¹ := by
    rw [Real.rpow_neg hY₀.le]
    exact inv_anti₀ hC hCY
  have hnorm : Y ^ (-(μ * (exponent + dirExponent) + ε)) ≤
      R ^ (-(exponent + dirExponent)) * costCap⁻¹ := by
    rw [neg_add, Real.rpow_add hY₀]
    exact mul_le_mul hnegativePower hcostInv (Real.rpow_nonneg hY₀.le _) (Real.rpow_nonneg hR₀.le _)
  calc
    _ ≤ R ^ dirExponent * Y ^ (-(μ * (exponent + dirExponent) + ε)) :=
      mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hY₀.le _)
    _ ≤ R ^ dirExponent * (R ^ (-(exponent + dirExponent)) * costCap⁻¹) :=
      mul_le_mul_of_nonneg_left hnorm (Real.rpow_nonneg hR₀.le _)
    _ = _ := by
      rw [← mul_assoc, ← Real.rpow_add hR₀, div_eq_mul_inv]
      rw [show dirExponent + -(exponent + dirExponent) = -exponent by ring]

end Erdos269Proof

end

/- Inlined local module SpectralClockForcingBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The ordinary pair, cones, and point coefficient supply signed curvature on the actual frame. -/
namespace Erdos269Proof

open Filter MeasureTheory Set
open scoped Classical




/-- All constants precede the frame. The remaining local premises concern the shifted clock copies. -/
theorem exists_uniform_spectralClock_forcingBlocks.{v} {r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) (labels : Fin r ≃ P) (ref : Fin r)
    {c cL cR κ : ℝ} (hc : 0 < c) (hcL : 0 < cL) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    (hsep : PrimeLogSeparation (fun i => (labels i : ℕ)) cL κ)
    (hrec : TwoCoordinateSeparation (spectralReciprocals (fun i => (labels i : ℕ))) cR κ)
    (hprimeMin : ∀ i, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) i) :
    ∃ pairC : ℝ, 1 ≤ pairC ∧ ∃ pairDegree : ℕ, ∃ rosterC : ℝ, 0 < rosterC ∧
      ∃ rosterDegree : ℕ, ∀ {hR : ℝ}, 0 ≤ hR → ∃ depth : ℝ, 0 ≤ depth ∧
      ∀ {ν U S L B₀ a θ ω β cT cW : ℝ}, 0 ≤ ν → ν * depth < β →
      1 ≤ U → 0 ≤ S → 0 ≤ L → 0 ≤ B₀ →
      4 * a < 1 → 0 ≤ θ → 0 ≤ ω → 0 ≤ β → θ + ω + β < a → 0 < cT → 0 < cW →
      ∃ cB cq : ℝ, 0 < cB ∧ 0 < cq ∧ ∀ᶠ Y : ℝ in atTop,
        ∀ {X h H τ ℓ μ g : ℝ}
          (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
            ref X h H τ ℓ μ g c) (R N : ℝ),
        1 ≤ X → 0 ≤ h → 2 ≤ R → R ≤ Y ^ ν →
        1 + 2 * frame.columnHeight ≤ N → 1 + 2 * (pairC * (frame.columnHeight + 1) ^ pairDegree) ≤ N →
        N * X ^ (g - τ - ℓ) < cR * N ^ (-κ) →
        rosterC * (X ^ h + 1) ^ rosterDegree ≤ R ^ hR → frame.columnHeight ≤ R ^ hR →
        2 * R ^ hR * (X ^ (g - τ - ℓ) / c ^ 2) ≤ cL * (R ^ hR) ^ (-κ) / 2 →
        let W := integerColumnSpace frame.columns
        let u : EuclideanSpace ℝ (Fin r) := frame.speed
        ∃ p q : Fin r, p ≠ q ∧ ∃ hwall : clockWallTargetForm W u ref p q ≠ 0,
        let K := clockWallTargetBase W u ref p q
        letI wallSpace : NormedSpace ℝ K := clockReferenceWallNormedSpace W u ref p q
        let split := clockWallTargetSplit W u ref p q hwall
        let physical := frame.clockCurvaturePhaseSplit hc p q hwall
        let minimum := verticalWeightedMinimum Finset.univ (fun i => ((labels i : ℕ) : ℝ))
          (clockGraphSlope (E := K) (wallNormed := wallSpace) W u ref split)
          (fun y i => clockGraphOffset (E := K) (wallNormed := wallSpace) W u ref split i y)
        ∀ {I : Type v} [Fintype I] [DecidableEq I]
          (shift : I → ℝ) (sign : I → ℤ) (phase : I → K × ℝ → ℝ)
          (main : Finset I) (empty : I) (offset : I → K × ℝ) (T w : ℝ),
        let T₀ := Y ^ (1 - 2 * a)
        let b := cB * w * Y ^ (-β)
        let q₀ := cq * w * Y ^ (-β) * T ^ (P.card - 3)
        cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w →
        empty ∈ main → shift empty = 0 → |(sign empty : ℝ)| = 1 → offset empty = 0 →
        (∑ i, |(sign i : ℝ)|) ≤ S →
        (∀ t ∈ Icc (T / 2) T, ∀ i, 1 ≤ t + shift i ∧ t + shift i ≤ U * T) →
        (∀ i, Continuous (phase i)) →
        (∀ i x y, |phase i x - phase i y| ≤ L * dist x y) →
        (∀ i y, y ∈ Metric.closedBall 0 (2 * w) → |phase i y| ≤ B₀) →
        (∀ i ∈ main, ∃ k : ℝ, ∃ l : (K × ℝ) →L[ℝ] ℝ,
          EqOn (phase i) (fun y => minimum (y + offset i) + (k + l y)) (Metric.closedBall 0 (w / 2))) →
        (∀ i ∈ main, i ≠ empty → -offset i ∉ Metric.closedBall 0 (w / 2)) →
        (∀ i ∉ main, ∃ k : ℝ, ∃ l : (K × ℝ) →L[ℝ] ℝ,
          EqOn (phase i) (fun y => k + l y) (Metric.closedBall 0 (w / 2))) →
        0 < b ∧ b ≤ w ∧ 0 < q₀ ∧
          ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
            center i ∈ Metric.closedBall (0 : frame.time.toLinearMap.ker) w ∧
            ‖center i‖ + b ≤ w ∧
            ForcingBlockCurvature
              (forcingProjectedCurvature P shift sign (fun j y => phase j (physical y)))
              (forcingFullBlock T T₀ i) (center i) b q₀ := by
  let prime (i : Fin r) : ℕ := labels i
  have hprime (i : Fin r) : (prime i).Prime := hP _ (labels i).property
  have hprimeInj : Function.Injective prime := Subtype.val_injective.comp labels.injective
  have hr' : 3 ≤ r := by
    have he := Fintype.card_congr labels
    rw [Fintype.card_fin, Fintype.card_coe] at he
    exact hr.trans_eq he.symm
  obtain ⟨pairC, hPair, pairDegree, choosePair⟩ := exists_uniform_spectralClock_ordinary_pair hr'
  obtain ⟨rosterC, hRoster, rosterDegree, chooseRoster⟩ := exists_uniform_spectralClock_ordinary_roster r
  refine ⟨pairC, hPair, pairDegree, rosterC, hRoster, rosterDegree, ?_⟩
  intro hR hhR
  have point (k : Fin (r + 1)) := exists_spectralClock_point_budget_at_rank (d := k.val)
    (Nat.le_of_lt_succ k.isLt) prime hprime hprimeInj hc hcL hκ hhR hsep hprimeMin
  choose dirDepth opDepth pointDepth cost hDir hOp hPoint hCost point using point
  let depth := ∑ k, (pointDepth k + opDepth k)
  have hdepth : 0 ≤ depth := Finset.sum_nonneg fun j _ => add_nonneg (hPoint j) (hOp j)
  have hdepth' (k : Fin (r + 1)) : pointDepth k + opDepth k ≤ depth :=
    Finset.single_le_sum (fun j _ => add_nonneg (hPoint j) (hOp j)) (Finset.mem_univ k)
  refine ⟨depth, hdepth, ?_⟩
  intro ν U S L B₀ a θ ω β cT cW hν hβmargin hU hS hL hB₀ ha hθ hω hβ hloss hcT hcW
  obtain ⟨cB', cq', hcB, hcq, signed⟩ := eventually_spectralClock_signedCurvature.{v}
    hP hr labels ref hU hS hL hB₀ ha hθ hω hβ hloss hcT (half_pos hcW)
  let cB := cB' / 2
  let cq := cq' / 2
  have hratio (k : Fin (r + 1)) : ∀ᶠ Y : ℝ in atTop, ∀ {R M : ℝ},
      1 ≤ R → R ≤ Y ^ ν → M ≤ R ^ opDepth k →
        M * Y ^ (-β) ≤ R ^ (-pointDepth k) / cost k := by
    let ε := β - ν * (pointDepth k + opDepth k)
    have hε : 0 < ε := sub_pos.mpr ((mul_le_mul_of_nonneg_left (hdepth' k) hν).trans_lt hβmargin)
    have ht := eventually_wall_point_operator_ratio (μ := ν) (hCost k) (hPoint k) (hOp k) hε
    simpa only [show ν * (pointDepth k + opDepth k) + ε = β by dsimp only [ε]; ring] using ht
  refine ⟨cB, cq, half_pos hcB, half_pos hcq, ?_⟩
  refine ((eventually_ge_atTop (1 : ℝ)).and (signed.and (Filter.eventually_all.mpr hratio))).mono ?_
  rintro Y ⟨hY, hsign, hratio⟩
  intro X h H τ ℓ μ g frame R N hX hh hR₀ hRY hCol hPairBound hsepBound hRosterBound hColBound hLogBudget W u
  obtain ⟨p, q, hpq, hwall, hlevels, hlabels⟩ := choosePair frame hc hrec hcR hκ hCol hPairBound hsepBound
  let B := X ^ h
  have hB : 1 ≤ B := Real.one_le_rpow hX hh
  have hModes (i : Fin frame.modeCount) (j : Fin r) : |(frame.modes i j : ℝ)| ≤ B :=
    (frame.mode_small i).1 j
  obtain ⟨d, hd, A, basis, D, hAinj, hAcast, hAheight, hpick, hqick⟩ :=
    chooseRoster frame p q hwall B hB hModes
  let k : Fin (r + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  have hheight₀ : 0 ≤ rosterC * (B + 1) ^ rosterDegree := by positivity
  obtain ⟨hnonempty, hdirs, hopower, α, hα⟩ := point k frame p q hwall A basis D
    hpq hlevels hlabels hpick hqick hAinj hAcast hR₀ hheight₀ hRosterBound
    (fun i j => (hAheight i j).trans hRosterBound)
    (fun i j => (frame.columnHeight_bound i j).trans hColBound) hLogBudget
  refine ⟨p, q, hpq, hwall, ?_⟩
  intro K split physical minimum I _ _ shift sign phase main empty offset T w T₀ b q₀
    hT hW hempty hshift₀ hsign₀ hoffset₀ hmass hshift hcont hLip hbound hmain hgap haux
  let base := basis.map (clockWallTargetSliceEquiv W u ref p q frame.speed.property
    (fun i => hc.trans_le (frame.speed_ge i))).toLinearEquiv
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 2).trans hR₀
  have hRPos : 0 < R := zero_lt_one.trans_le hR₁
  have hw₀ : 0 ≤ w := (mul_nonneg hcW.le (Real.rpow_nonneg (zero_le_one.trans hY) _)).trans hW
  have hWsmall : cW / 2 * Y ^ (-a - ω) ≤ w / 2 := by linarith only [hW]
  have hrestrict : Metric.closedBall (0 : K × ℝ) (w / 2 / 2) ⊆ Metric.closedBall 0 (w / 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hsmall := hsign frame hc p q hwall hd base D hnonempty (Real.rpow_nonneg hRPos.le _)
    (Real.rpow_pos_of_pos hRPos _) hopower hdirs (hratio k hR₁ hRY le_rfl) ⟨α, hα⟩
    shift sign phase main empty offset T (w / 2) hT hWsmall hempty hshift₀ hsign₀ hoffset₀
    hmass hshift hcont hLip
      (fun i y hy => hbound i y (Metric.closedBall_subset_closedBall (by linarith : 2 * (w / 2) ≤ 2 * w) hy))
      (fun i hi => by
        obtain ⟨u, l, hu⟩ := hmain i hi
        exact ⟨u, l, hu.mono hrestrict⟩)
      (fun i hi hine hy => hgap i hi hine (hrestrict hy))
      (fun i hi => by
        obtain ⟨u, l, hu⟩ := haux i hi
        exact ⟨u, l, hu.mono hrestrict⟩)
  have hb : cB' * (w / 2) * Y ^ (-β) = b := by
    dsimp only [b, cB]
    ring
  have hq : cq' * (w / 2) * Y ^ (-β) * T ^ (P.card - 3) = q₀ := by
    dsimp only [q₀, cq]
    ring
  rw [hb, hq] at hsmall
  obtain ⟨hb₀, hbw, hq₀, center, hcenter⟩ := hsmall
  refine ⟨hb₀, hbw.trans (by linarith), hq₀, center, fun i => ⟨?_, ?_, (hcenter i).2⟩⟩
  · exact Metric.closedBall_subset_closedBall (by linarith : w / 2 ≤ w) (hcenter i).1
  · have hci : ‖center i‖ ≤ w / 2 := mem_closedBall_zero_iff.mp (hcenter i).1
    exact (add_le_add hci hbw).trans (le_of_eq (by ring))

end Erdos269Proof

end

/- Inlined local module SpectralClockActualForcingBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Signed full blocks for the realized initial, short, and recursive long clocks. -/

namespace Erdos269Proof

open Filter MeasureTheory Set
open scoped Classical




theorem exists_uniform_spectralClock_actualForcingBlocks {r : ℕ} {P : Finset ℕ} {ι : Type*}
    (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) (labels : Fin r ≃ P) (ref : Fin r)
    (order : List P) (hn : order.Nodup) (hall : ∀ p, p ∈ order)
    {c cL cR κ C : ℝ} (hc : 0 < c) (hcL : 0 < cL) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    (hsep : PrimeLogSeparation (fun i => (labels i : ℕ)) cL κ)
    (hrec : TwoCoordinateSeparation (spectralReciprocals (fun i => (labels i : ℕ))) cR κ)
    (hprimeMin : ∀ i, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) i)
    (hC : 0 ≤ C)
    (hcost : (let primes := order.map (fun p => (p, (0 : ℤ)))
      let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
      primes.toFinset.prod prime + (primes.map prime).prod - 1) ≤ C) :
    ∃ pairC : ℝ, 1 ≤ pairC ∧ ∃ pairDegree : ℕ, ∃ rosterC : ℝ, 0 < rosterC ∧
      ∃ rosterDegree : ℕ, ∀ {hR : ℝ}, 0 ≤ hR → ∃ depth : ℝ, 0 ≤ depth ∧
      ∀ {ν U B₀ a θ ω β cT cW : ℝ} (maxFactors : ℕ), 0 ≤ ν → ν * depth < β →
      1 ≤ U → 0 ≤ B₀ →
      4 * a < 1 → 0 ≤ θ → 0 ≤ ω → 0 ≤ β → θ + ω + β < a → 0 < cT → 0 < cW →
      ∃ cB cq : ℝ, 0 < cB ∧ 0 < cq ∧ ∀ᶠ Y : ℝ in atTop,
        ∀ {X h H τ ℓ μ g : ℝ}
          (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
            ref X h H τ ℓ μ g c) (R N : ℝ),
        1 ≤ X → 0 ≤ h → 2 ≤ R → R ≤ Y ^ ν →
        1 + 2 * frame.columnHeight ≤ N → 1 + 2 * (pairC * (frame.columnHeight + 1) ^ pairDegree) ≤ N →
        N * X ^ (g - τ - ℓ) < cR * N ^ (-κ) →
        rosterC * (X ^ h + 1) ^ rosterDegree ≤ R ^ hR → frame.columnHeight ≤ R ^ hR →
        2 * R ^ hR * (X ^ (g - τ - ℓ) / c ^ 2) ≤ cL * (R ^ hR) ^ (-κ) / 2 →
        let W := integerColumnSpace frame.columns
        let u : EuclideanSpace ℝ (Fin r) := frame.speed
        ∃ p q : Fin r, p ≠ q ∧ ∃ hwall : clockWallTargetForm W u ref p q ≠ 0,
        ∀ {A Q γ ε c₀ a₀ ν₀ b₀ : ℝ} {bands : ℕ}
          (G : MainPrimeOrientedRoster labels ref W A Q Y γ ε c₀ a₀ ν₀ b₀ bands)
          (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
          (steps : ℕ) (μ₀ : ℤ) (short : P → ℤ)
          (T w : ℝ) {B A₀ δA δshort : ℝ},
        let long := sourceStageScaledClocks slots clock amp steps μ₀
        let m := sourceStageInitialScale amp steps μ₀
        let mainClock := spectralClockOrientedMainClock G m
        let J := r * mainPrimeRosterBound r bands
        let low := (m : ℝ) * (Y ^ (-a₀) / (2 * (r : ℝ) * (J + 1)))
        let η := 2 * ((m : ℝ) * (2 * Q * (J : ℝ) * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2)
        let δM := (m : ℝ) * (J : ℝ) * Y ^ (-c₀) + η
        let L := (2 / c) * 2
        let shiftCap := A₀ * |Real.log (labels ref : ℕ)| +
          (m : ℝ) * (2 * (J : ℝ) * Y ^ (1 - ε)) + B * |Real.log (labels ref : ℕ)|
        let Wd := forcingClockRosterWord mainClock long.get short
        cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w →
        0 ≤ Q → Y ^ (-c₀) ≤ Y ^ (1 - ε) →
        (∀ k < steps, 0 < amp k) → 0 < μ₀ →
        (∀ k < steps, ∀ j ∈ slots k, ∀ p, clock k j p < 0) →
        long.length + 1 + G.clocks.length ≤ maxFactors →
        1 ≤ B → 1 ≤ A₀ →
        (∀ (V : Finset (Fin long.length)) p, |((∑ k ∈ V, long.get k) p : ℝ)| ≤ B) →
        (∀ (V : Finset (Fin long.length)) p,
          |forcingClockRelativePhase (labels ref) (∑ k ∈ V, long.get k) p| ≤ δA) →
        (∀ p, short p < 0 ∧ |(short p : ℝ)| ≤ A₀) →
        (∀ p, |forcingClockRelativePhase (labels ref) short p| ≤ δshort) →
        L * (w / 2) + η < low →
        2 * (L * (w / 2)) + 2 * δM ≤ cL * B ^ (-κ) →
        2 * (L * (w / 2)) + 2 * (δM + δA) ≤ cL * A₀ ^ (-κ) →
        C * (δM + δA + δshort + L * (2 * w)) ≤ B₀ →
        1 + shiftCap ≤ T / 2 → T + shiftCap ≤ U * T →
        let T₀ := Y ^ (1 - 2 * a)
        let b := cB * w * Y ^ (-β)
        let q₀ := cq * w * Y ^ (-β) * T ^ (P.card - 3)
        let K := clockWallTargetBase W u ref p q
        let wallSpace : NormedSpace ℝ K := clockReferenceWallNormedSpace W u ref p q
        let wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
        let chart := @forcingClockProductChart r P K _ wallSpace labels W u ref
          (clockWallTargetSplit W u ref p q hwall)
        let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
        let phase (i : ForcingClockRosterIndex mainClock long.get short) (y : frame.time.toLinearMap.ker) :=
          @forcingClockRosterPhase P _ _ mainClock long.get short (K × ℝ) _ wallProduct
            order (labels ref) chart mainPoint i
            (frame.clockCurvaturePhaseSplit hc p q hwall y)
        Wd = forcingSourcePhysicalFactors slots clock amp steps μ₀ short
          (G.physical.word.map (fun z j => z (labels.symm j))) ∧
        0 < b ∧ b ≤ w ∧ 0 < q₀ ∧
          ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
            ‖center i‖ + b ≤ w ∧
            ForcingBlockCurvature
              (forcingProjectedCurvature P
                (fun j => forcingClockTime (labels ref) (forcingPacketShift Wd j))
                (forcingPacketSign Wd) phase)
              (forcingFullBlock T T₀ i) (center i) b q₀ := by
  obtain ⟨pairC, hPair, pairDegree, rosterC, hRoster, rosterDegree, init⟩ :=
    exists_uniform_spectralClock_forcingBlocks.{0} hP hr labels ref hc hcL hcR hκ hsep hrec hprimeMin
  refine ⟨pairC, hPair, pairDegree, rosterC, hRoster, rosterDegree, ?_⟩
  intro hR hhR
  obtain ⟨depth, hdepth, setup⟩ := init hhR
  refine ⟨depth, hdepth, ?_⟩
  intro ν U B₀ a θ ω β cT cW maxFactors hν hβdepth hU hB₀ ha hθ hω hβ hloss hcT hcW
  let L := (2 / c) * 2
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨cB, cq, hcB, hcq, blocks⟩ := setup
    (S := (2 : ℝ) ^ maxFactors) (L := C * L)
    hν hβdepth hU (by positivity) (mul_nonneg hC hL) hB₀ ha hθ hω hβ hloss hcT hcW
  refine ⟨cB, cq, hcB, hcq, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), blocks] with Y hY hblocks
  intro X h H τ ℓ μ g frame R N hX hh hR₀ hRY hcol hPairHeight hsepHeight hRosterHeight hColHeight
    hLogHeight W u
  obtain ⟨p, q, hpq, hwall, hcurv⟩ := hblocks frame R N hX hh hR₀ hRY hcol hPairHeight
    hsepHeight hRosterHeight hColHeight hLogHeight
  refine ⟨p, q, hpq, hwall, ?_⟩
  intro A Q γ ε c₀ a₀ ν₀ b₀ bands G slots clock amp steps μ₀ short T w B A₀ δA δshort
    long m mainClock J low η δM L' shiftCap Wd hT hw hQ hHigh hamp hμ hnegative
    hFactors hB hA₀ hlongCap hlongSpread hshort hshortSpread hmainMargin hlongMargin
    hshortMargin hphaseBound hshiftLeft hshiftRight T₀ b q₀ K wallSpace wallProduct chart mainPoint phase
  let split := clockWallTargetSplit W u ref p q hwall
  let f := @forcingClockRosterPhase P _ _ mainClock long.get short (K × ℝ) _ wallProduct
    order (labels ref) chart mainPoint
  let shift (j : ForcingClockRosterIndex mainClock long.get short) :=
    forcingClockTime (labels ref) (forcingPacketShift Wd j)
  have hword : Wd = forcingSourcePhysicalFactors slots clock amp steps μ₀ short
      (G.physical.word.map (fun z j => z (labels.symm j))) :=
    spectralClockOrientedMainClock_actual_word G slots clock amp steps μ₀ short
  have hchart (j : P) : ‖chart j‖ ≤ L :=
    @forcingClockProductChart_norm_le witnessLatticeDiscrete columnSpaceLatticeFull r P K _ wallSpace labels W u ref split _ _ hc frame.speed_ge
      (clockWallTargetSplit_symm_norm_le W u ref p q hwall) j
  have hsep' : PrimeLogSeparation (fun j : P => (j : ℕ)) cL κ := by
    intro height hheight z hz hnz
    obtain ⟨j, hj⟩ := hnz
    have ht := hsep height hheight (z ∘ labels) (fun i => hz (labels i))
      ⟨labels.symm j, by simpa only [Function.comp_apply, labels.apply_symm_apply] using hj⟩
    unfold primeLogForm at ht ⊢
    exact ht.trans_eq (congrArg abs (labels.sum_comp (fun k : P => (z k : ℝ) * Real.log (k : ℕ))))
  obtain ⟨hmainSpread, hmainApprox, hmainCap, hmainTime⟩ :=
    spectralClockOrientedMainPoint_controls labels frame p q hwall G hc hprimeMin hY hQ hHigh
      m (sourceStageInitialScale_pos amp hamp hμ)
  have hlongNegative (k : Fin long.length) (j : P) : long.get k j < 0 :=
    sourceStageScaledClocks_negative slots clock amp hamp hμ hnegative (List.get_mem _ _) j
  have hgeom := @forcing_clock_roster_local_geometry P (K × ℝ) _ _ _ wallProduct _ _ _ _
    order hn (labels ref) chart mainPoint mainClock
    long.get short (forcingClockRosterTags long.length G.clocks.length)
    (forcingClockRosterTags_nodup long.length G.clocks.length)
    L (w / 2) low η δM δA B A₀ cL κ
    hL hchart hsep' hB hA₀ hmainSpread hmainApprox hmainCap hlongNegative hlongCap hlongSpread hshort
    hmainMargin hlongMargin hshortMargin
  obtain ⟨empty, hempty, hoffset, hzeroShift, hzeroSign, hmain, hgap, haux⟩ := hgeom
  let selected := forcingClockRosterSelected mainClock long.get short
  let onlyMain := Finset.univ.filter fun j =>
    none ∉ selected j ∧ forcingClockLongTags (selected j) = ∅
  let offset := fun j => ∑ k ∈ forcingClockMainTags (selected j), mainPoint k
  have hmass : (∑ j, |(forcingPacketSign Wd j : ℝ)|) ≤ (2 : ℝ) ^ maxFactors := by
    rw [forcingPacketSign_mass]
    apply pow_le_pow_right₀ (by norm_num)
    simpa [Wd, forcingClockRosterWord, forcingClockRosterTags, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hFactors
  have hlongTime (V : Finset (Fin long.length)) :
      |forcingClockTime (labels ref) (∑ k ∈ V, long.get k)| ≤ B * |Real.log (labels ref : ℕ)| := by
    change |(((∑ k ∈ V, long.get k) (labels ref) : ℤ) : ℝ) * Real.log (labels ref : ℕ)| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hlongCap V (labels ref)) (abs_nonneg _)
  have hshortTime : |forcingClockTime (labels ref) short| ≤ A₀ * |Real.log (labels ref : ℕ)| := by
    change |(short (labels ref) : ℝ) * Real.log (labels ref : ℕ)| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hshort (labels ref)).2 (abs_nonneg _)
  have htime (t : ℝ) (ht : t ∈ Icc (T / 2) T) (j : ForcingClockRosterIndex mainClock long.get short) :
      1 ≤ t + shift j ∧ t + shift j ≤ U * T := by
    have hb : |shift j| ≤ shiftCap :=
      forcingClockRoster_shift_bound mainClock long.get short (labels ref)
        hmainTime hlongTime hshortTime j
    exact ⟨by linarith only [ht.1, hshiftLeft, (abs_le.mp hb).1],
      by linarith only [ht.2, hshiftRight, (abs_le.mp hb).2]⟩
  have hcontrols (j : ForcingClockRosterIndex mainClock long.get short) :=
    @forcingClockRosterPhase_controls P _ _ mainClock long.get short (K × ℝ) _ wallProduct
      hP order hn (labels ref)
      chart mainPoint C L δM δA δshort hC hL hchart hcost hmainCap hlongSpread hshortSpread j
  have hpBound (j : ForcingClockRosterIndex mainClock long.get short) (y : K × ℝ)
      (hy : y ∈ Metric.closedBall 0 (2 * w)) : |f j y| ≤ B₀ := by
    have hy' := mem_closedBall_zero_iff.mp hy
    exact ((hcontrols j).2.2 y).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (δM + δA + δshort)) (mul_le_mul_of_nonneg_left hy' hL)) hC).trans hphaseBound)
  have hnshift : shift empty = 0 := by
    change forcingClockTime (labels ref) (forcingPacketShift Wd empty) = 0
    rw [hzeroShift, map_zero]
  have hsign : |(forcingPacketSign Wd empty : ℝ)| = 1 := by exact_mod_cast hzeroSign
  have hmin := @forcingClockProductChart_minimum witnessLatticeDiscrete columnSpaceLatticeFull r P K _ wallSpace labels W u ref split order hall
  obtain ⟨hb, hbw, hq, center, hcenter⟩ := hcurv shift (forcingPacketSign Wd) f
    onlyMain empty offset T w hT hw hempty hnshift hsign hoffset hmass htime
    (fun j => (hcontrols j).1) (fun j => (hcontrols j).2.1) hpBound
    (fun j hj => by
      obtain ⟨k, l, hk⟩ := hmain j hj
      refine ⟨k, l, fun x hx => ?_⟩
      exact (hk hx).trans (congrArg (fun t : ℝ => t + (k + l x)) (hmin (x + offset j)).symm))
    hgap haux
  exact ⟨hword, hb, hbw, hq, center, fun j => (hcenter j).2⟩

end Erdos269Proof



end

/- Inlined local module SpectralClockFrameHeightTests. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The reserved lower height makes every curvature-frame arithmetic test uniform. -/

namespace Erdos269Proof

open Filter
open scoped Topology

theorem PrimeSpectralMeshFrame.columnHeight_le_reserved_power
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (hr : 1 ≤ r) (hX : 1 ≤ X) (hg : 0 ≤ g) :
    frame.columnHeight ≤ X ^ g := by
  by_cases hB : 1 ≤ frame.columnHeight
  · let B := frame.columnHeight
    let s := frame.dimension
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hB₀ : 0 ≤ B := frame.columnHeight_nonneg
    have hsq : B ≤ B ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_right hB hB₀
    have hbase : B ≤ (r : ℝ) * B ^ 2 := hsq.trans (le_mul_of_one_le_left (sq_nonneg _) hr')
    have hbase₁ : 1 ≤ (r : ℝ) * B ^ 2 := hB.trans hbase
    have hs : 1 ≤ s := (by decide : 1 ≤ 3).trans frame.dimension_ge
    have hfactor : (1 : ℝ) ≤ s.factorial := by exact_mod_cast Nat.factorial_pos s
    calc
      B ≤ (r : ℝ) * B ^ 2 := hbase
      _ ≤ ((r : ℝ) * B ^ 2) ^ s := by
        simpa only [pow_one] using pow_le_pow_right₀ hbase₁ hs
      _ ≤ meshGramDetBound r s B := by
        unfold meshGramDetBound
        exact le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hbase₁) _) hfactor
      _ ≤ X ^ g := frame.gramBound
  · exact (le_of_not_ge hB).trans (Real.one_le_rpow hX hg)

private theorem eventually_spectral_correction_separation
    {g τ ℓ κ k C : ℝ} (hC : 0 < C) (hgap : g + (1 + κ) * (g * k) < τ + ℓ) :
    ∀ᶠ X : ℝ in atTop,
      X ^ (g * k) * X ^ (g - τ - ℓ) < C * (X ^ (g * k)) ^ (-κ) := by
  let e := g + (1 + κ) * (g * k) - τ - ℓ
  have he : 0 < -e := by dsimp only [e]; linarith only [hgap]
  have hlim : Tendsto (fun X : ℝ => X ^ e) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop he
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (eventually_lt_nhds hC)] with X hX hs
  rw [← Real.rpow_mul hX.le]
  calc
    _ = X ^ e * X ^ (g * k * -κ) := by
      rw [← Real.rpow_add hX, ← Real.rpow_add hX]
      congr 1
      dsimp only [e]
      ring
    _ < _ := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hX _)

theorem eventually_spectralClock_frame_height_tests
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {h H τ ℓ μ g c cL cR κ : ℝ}
    (hr : 1 ≤ r) (hh : h ≤ g) (hg : 0 < g) (hc : 0 < c)
    (hcL : 0 < cL) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    {pairC rosterC : ℝ} (hPair : 1 ≤ pairC) (hRoster : 0 < rosterC)
    (pairDegree rosterDegree heightExponent : ℕ) (hrank : rosterDegree < heightExponent)
    (hPairExp : (1 + (1 + κ) * ((pairDegree : ℝ) + 2)) * g < τ + ℓ)
    (hRosterExp : (1 + (1 + κ) * (heightExponent : ℝ)) * g < τ + ℓ) :
    ∀ᶠ X : ℝ in atTop, ∀ frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c,
      let R := X ^ g
      let N := R ^ (pairDegree + 2)
      1 ≤ X ∧ 2 ≤ R ∧
      1 + 2 * frame.columnHeight ≤ N ∧
      1 + 2 * (pairC * (frame.columnHeight + 1) ^ pairDegree) ≤ N ∧
      N * X ^ (g - τ - ℓ) < cR * N ^ (-κ) ∧
      rosterC * (X ^ h + 1) ^ rosterDegree ≤ R ^ (heightExponent : ℝ) ∧
      frame.columnHeight ≤ R ^ (heightExponent : ℝ) ∧
      2 * R ^ (heightExponent : ℝ) * (X ^ (g - τ - ℓ) / c ^ 2) ≤
        cL * (R ^ (heightExponent : ℝ)) ^ (-κ) / 2 := by
  let A := pairC * (2 : ℝ) ^ pairDegree
  let B := rosterC * (2 : ℝ) ^ rosterDegree
  let kN : ℝ := ((pairDegree + 2 : ℕ) : ℝ)
  let C := cL * c ^ 2 / 4
  have hkN : g + (1 + κ) * (g * kN) < τ + ℓ := by
    have he : g + (1 + κ) * (g * kN) = (1 + (1 + κ) * ((pairDegree : ℝ) + 2)) * g := by
      dsimp only [kN]
      push_cast
      ring
    rwa [he]
  have hkR : g + (1 + κ) * (g * heightExponent) < τ + ℓ := by
    linarith only [hRosterExp, show g + (1 + κ) * (g * heightExponent) =
      (1 + (1 + κ) * (heightExponent : ℝ)) * g by ring]
  have hC : 0 < C := by dsimp [C]; positivity
  have hlarge := (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop (max 3 (max (1 + 2 * A) B)))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlarge,
    eventually_spectral_correction_separation hcR hkN, eventually_spectral_correction_separation hC hkR]
    with X hX hR hNsep hRsep
  intro frame
  dsimp only
  let R := X ^ g
  let N := R ^ (pairDegree + 2)
  have hR₀ : 3 ≤ R := (le_max_left _ _).trans hR
  have hR₁ : 1 ≤ R := (by norm_num : (1 : ℝ) ≤ 3).trans hR₀
  have hR₂ : 2 ≤ R := (by norm_num : (2 : ℝ) ≤ 3).trans hR₀
  have hRpos : 0 ≤ R := zero_le_one.trans hR₁
  have hA : 1 + 2 * A ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hB : B ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hFrame := frame.columnHeight_le_reserved_power hr hX hg.le
  have hFrame₀ := frame.columnHeight_nonneg
  have hR2 : R ≤ R ^ 2 := by
    simpa [pow_two] using mul_le_mul_of_nonneg_right hR₁ hRpos
  have hN2 : R ^ 2 ≤ N := pow_le_pow_right₀ hR₁ (by omega)
  have hbasic : 1 + 2 * frame.columnHeight ≤ N := by
    have hh' : 1 + 2 * R ≤ R ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hR₀) hRpos]
    linarith only [hFrame, hh', hN2]
  have hApow : pairC * (frame.columnHeight + 1) ^ pairDegree ≤ A * R ^ pairDegree := by
    calc
      _ ≤ pairC * (2 * R) ^ pairDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hFrame₀])
          (by linarith only [hFrame, hR₁]) _) (zero_le_one.trans hPair)
      _ = _ := by dsimp only [A]; rw [mul_pow, mul_assoc]
  have hpair : 1 + 2 * (pairC * (frame.columnHeight + 1) ^ pairDegree) ≤ N := by
    have hn : 1 ≤ R ^ pairDegree := one_le_pow₀ hR₁
    calc
      _ ≤ (1 + 2 * A) * R ^ pairDegree := by linarith only [hApow, hn]
      _ ≤ R ^ 2 * R ^ pairDegree := mul_le_mul_of_nonneg_right (hA.trans hR2) (pow_nonneg hRpos _)
      _ = N := by dsimp [N]; rw [← pow_add]; congr 1; omega
  have hNdef : N = X ^ (g * kN) := by
    dsimp only [N, R, kN]
    rw [Real.rpow_mul (zero_le_one.trans hX), Real.rpow_natCast]
  have hRdef : R ^ (heightExponent : ℝ) = X ^ (g * heightExponent) := by
    dsimp only [R]
    rw [Real.rpow_mul (zero_le_one.trans hX)]
  have hRosterHeight : rosterC * (X ^ h + 1) ^ rosterDegree ≤ R ^ (heightExponent : ℝ) := by
    have hx : X ^ h ≤ R := Real.rpow_le_rpow_of_exponent_le hX hh
    rw [Real.rpow_natCast]
    calc
      _ ≤ rosterC * (2 * R) ^ rosterDegree :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith only [hx, hR₁]) _) hRoster.le
      _ = B * R ^ rosterDegree := by dsimp only [B]; rw [mul_pow, mul_assoc]
      _ ≤ R * R ^ rosterDegree := mul_le_mul_of_nonneg_right hB (pow_nonneg hRpos _)
      _ = R ^ (rosterDegree + 1) := by rw [pow_succ']
      _ ≤ _ := pow_le_pow_right₀ hR₁ hrank
  have hFrameHeight : frame.columnHeight ≤ R ^ (heightExponent : ℝ) := by
    rw [Real.rpow_natCast]
    have hp : 1 ≤ heightExponent := by omega
    exact hFrame.trans (by simpa only [pow_one] using pow_le_pow_right₀ hR₁ hp)
  refine ⟨hX, hR₂, hbasic, hpair, ?_, hRosterHeight, hFrameHeight, ?_⟩
  · change N * X ^ (g - τ - ℓ) < cR * N ^ (-κ)
    rwa [← hNdef] at hNsep
  · change 2 * R ^ (heightExponent : ℝ) * (X ^ (g - τ - ℓ) / c ^ 2) ≤
      cL * (R ^ (heightExponent : ℝ)) ^ (-κ) / 2
    rw [hRdef]
    calc
      _ = (X ^ (g * heightExponent) * X ^ (g - τ - ℓ)) * (2 / c ^ 2) := by ring
      _ ≤ (C * (X ^ (g * heightExponent)) ^ (-κ)) * (2 / c ^ 2) :=
        mul_le_mul_of_nonneg_right hRsep.le (div_nonneg (by norm_num) (sq_nonneg c))
      _ = _ := by
        dsimp only [C]
        field_simp [hc.ne'] <;> ring


theorem PrimeForcingBudget.eventually_dyadic_clock_height_tests
    {r d : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r d C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c cL cR κ depth pairC rosterC : ℝ}
    (hr : 1 ≤ r) (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hh : 0 ≤ h)
    (hcap : h ≤ budget.lowerHeightCap) (hμ : h ≤ budget.μ)
    (hc : 0 < c) (hcL : 0 < cL) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    (hPair : 1 ≤ pairC) (hRoster : 0 < rosterC) (_hdepth : 0 ≤ depth) (hDepthL : depth ≤ L)
    (pairDegree rosterDegree heightExponent : ℕ) (hrank : rosterDegree < heightExponent)
    (hPairL : 1 + (1 + κ) * ((pairDegree : ℝ) + 2) ≤ L)
    (hRosterL : 1 + (1 + κ) * (heightExponent : ℝ) ≤ L) :
    let g := h * d + budget.μ
    let ν := g / τ
    0 ≤ ν ∧ ν * depth < budget.β ∧
    ∀ᶠ n : ℕ in atTop, ∀ frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ budget.μ g c,
      let X := spectralDyadic n
      let R := X ^ g
      let N := R ^ (pairDegree + 2)
      1 ≤ X ∧ 2 ≤ R ∧ R ≤ (X ^ τ) ^ ν ∧
      1 + 2 * frame.columnHeight ≤ N ∧
      1 + 2 * (pairC * (frame.columnHeight + 1) ^ pairDegree) ≤ N ∧
      N * X ^ (g - τ - ℓ) < cR * N ^ (-κ) ∧
      rosterC * (X ^ h + 1) ^ rosterDegree ≤ R ^ (heightExponent : ℝ) ∧
      frame.columnHeight ≤ R ^ (heightExponent : ℝ) ∧
      2 * R ^ (heightExponent : ℝ) * (X ^ (g - τ - ℓ) / c ^ 2) ≤
        cL * (R ^ (heightExponent : ℝ)) ^ (-κ) / 2 := by
  let g := h * (d : ℝ) + budget.μ
  let ν := g / τ
  have hg₀ : 0 ≤ h * (d : ℝ) := mul_nonneg hh (Nat.cast_nonneg _)
  have hg : 0 < g := add_pos_of_nonneg_of_pos hg₀ budget.μ_pos
  have hhg : h ≤ g := hμ.trans (by dsimp only [g]; linarith only [hg₀])
  have hLg : L * g < τ * budget.β := (budget.margins h hh hcap).2.2.2.2.2
  have hdg : depth * g < τ * budget.β :=
    (mul_le_mul_of_nonneg_right hDepthL hg.le).trans_lt hLg
  have hνdepth : ν * depth < budget.β := by
    dsimp only [ν]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hτ, mul_comm g depth, mul_comm budget.β τ]
    exact hdg
  have ha : budget.a < 1 := by
    have hCoef : (300 : ℝ) ≤ 100 * (10 * (r : ℝ) + 3) := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hprod := mul_le_mul_of_nonneg_right hCoef budget.a_pos.le
    linarith only [hprod, budget.dimension_margin]
  have hβ : budget.β < 1 := by linarith [ha, budget.a_pos, budget.aperture_margin]
  have hmargin (l : ℝ) (hl : l ≤ L) : l * g < τ + ℓ := by
    calc
      _ ≤ L * g := mul_le_mul_of_nonneg_right hl hg.le
      _ < τ * budget.β := hLg
      _ < τ * 1 := mul_lt_mul_of_pos_left hβ hτ
      _ ≤ τ + ℓ := by linarith only [hℓ]
  refine ⟨div_nonneg hg.le hτ.le, hνdepth, ?_⟩
  have ht := eventually_spectralClock_frame_height_tests (v := v) (ref := ref)
    (H := H) (μ := budget.μ) hr hhg hg hc hcL hcR hκ hPair hRoster pairDegree rosterDegree
    heightExponent hrank (hmargin _ hPairL) (hmargin _ hRosterL)
  filter_upwards [spectralDyadic_tendsto.eventually ht] with n htests
  intro frame
  obtain ⟨hX, hR, hcol, hPairHeight, hNsep, hroster, hcol', hlog⟩ := htests frame
  refine ⟨hX, hR, ?_, hcol, hPairHeight, hNsep, hroster, hcol', hlog⟩
  have he : τ * ν = g := by
    dsimp only [ν]
    rw [mul_comm, div_mul_cancel₀ _ hτ.ne']
  rw [← Real.rpow_mul (zero_le_one.trans hX), he]

end Erdos269Proof


end

/- Inlined local module ForcingClockBandRooms. -/
section


/-! The real reference of every signed copy stays in the common positive time range. -/
namespace Erdos269Proof

open Filter

theorem eventually_forcing_copy_shift_room {P : Finset ℕ} (ref : P)
    {B ℓ D c κ M CU CB boost ε eLong θ cT V : ℝ} {J : ℕ}
    (hM : 1 ≤ M) (hlog : |Real.log (ref : ℕ)| ≤ M) (hℓM : ℓ ≤ M)
    (hCU : 0 ≤ CU) (hCB : 0 ≤ CB)
    (hBoost : 1 - ε + boost < 1 - θ) (hLong : eLong < 1 - θ)
    (hθ : 0 ≤ θ) (hθ₁ : θ < 1) (hcT : 0 < cT) :
    ∀ᶠ Y : ℝ in atTop, ∀ (setup : ForcingClockPreband P ref Y B ℓ D c κ),
      (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
      ∀ {s BLong T : ℝ}, 0 ≤ s → s ≤ Y ^ boost → 1 ≤ BLong → BLong ≤ CB * Y ^ eLong →
      cT * Y ^ (1 - θ) ≤ T → T ≤ V * Y →
      let shiftCap := (setup.U : ℝ) * |Real.log (ref : ℕ)| +
        s * (2 * (J : ℝ) * Y ^ (1 - ε)) + BLong * |Real.log (ref : ℕ)|
      1 + shiftCap ≤ T / 2 ∧ T + shiftCap ≤ 2 * T := by
  let exp := max (1 - ε + boost) eLong
  have hexp : exp < 1 - θ := max_lt hBoost hLong
  have hm : 0 ≤ M := (zero_le_one.trans hM)
  have h := eventually_forcing_actual_clock_rooms (B := B) (D := D) (c := c) (κ := κ)
    (eW := 1) (eH := exp)
    (CW := 0) (CH := 2 * (J : ℝ) + CB) (V₀ := V)
    ref hm hℓM hCU (by positivity) le_rfl hexp zero_lt_one hθ hθ₁ hcT
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with Y hY hroom
  intro setup hU s BLong T hs hscale hB₀ hB hT hV shiftCap
  let main := s * (2 * (J : ℝ) * Y ^ (1 - ε))
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hm₀ : 0 ≤ main := by dsimp only [main]; positivity
  have hmain : main ≤ 2 * (J : ℝ) * Y ^ exp := calc
    _ ≤ Y ^ boost * (2 * (J : ℝ) * Y ^ (1 - ε)) :=
      mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = (2 * (J : ℝ)) * Y ^ (1 - ε + boost) := by rw [Real.rpow_add hy]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hY (le_max_left _ _)) (by positivity)
  have hlong : BLong ≤ CB * Y ^ exp := hB.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (le_max_right _ _)) hCB)
  have hother : main + BLong ≤ (2 * (J : ℝ) + CB) * Y ^ exp := by
    rw [add_mul]
    exact add_le_add hmain hlong
  have hrooms := hroom setup hU (main + BLong) 0 0 T hother le_rfl (by simp) hT hV
  have hshift : shiftCap ≤ M * ((setup.U : ℝ) + (main + BLong)) := calc
    _ ≤ (setup.U : ℝ) * M + main * M + BLong * M := by
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
          (le_mul_of_one_le_right hm₀ hM))
        (mul_le_mul_of_nonneg_left hlog (zero_le_one.trans hB₀))
    _ = _ := by ring
  have hleft : 1 + shiftCap ≤ T / 2 := by linarith only [hrooms.2.2.1, hshift, setup.buffer]
  have hT₀ : 0 ≤ T := (mul_nonneg hcT.le (Real.rpow_nonneg hy.le _)).trans hT
  exact ⟨hleft, by linarith only [hleft, hT₀]⟩

theorem forcing_copy_phase_cap {Y w a ω CW C cL L δM δA κ A₀ : ℝ}
    (hY : 1 ≤ Y) (hw : 0 ≤ w) (hwcap : w ≤ CW * Y ^ (-a + ω))
    (hCW : 0 ≤ CW) (hω : ω ≤ a) (hC : 0 ≤ C) (hcL : 0 ≤ cL) (hL : 0 ≤ L)
    (hκ : 0 ≤ κ) (hA₀ : 1 ≤ A₀)
    (hmargin : 2 * (L * (w / 2)) + 2 * (δM + δA) ≤ cL * A₀ ^ (-κ)) :
    C * (δM + δA + 1 / 4 + L * (2 * w)) ≤ C * (cL / 2 + 1 / 4 + L * (2 * CW)) := by
  have hmain : δM + δA ≤ cL / 2 := by
    have hsmall := mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos hA₀ (neg_nonpos.mpr hκ)) hcL
    have hwidth : 0 ≤ L * (w / 2) := by positivity
    linarith only [hsmall, hwidth, hmargin, mul_one cL]
  have hexp : -a + ω ≤ 0 := by linarith only [hω]
  have hpow : Y ^ (-a + ω) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY hexp
  have hw' : w ≤ CW := by
    have hb := mul_le_mul_of_nonneg_left hpow hCW
    rw [mul_one] at hb
    exact hwcap.trans hb
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hmain (le_refl (1 / 4)))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by norm_num)) hL)) hC

end Erdos269Proof





end

/- Inlined local module SpectralClockDyadicSignedBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Signed curvature for every complete block of a prospective dyadic time and phase window. -/
namespace Erdos269Proof

open Filter MeasureTheory Set
open scoped Classical




theorem exists_dyadic_spectralClock_signedBlocks {r : ℕ} {P : Finset ℕ} {ι : Type*}
    (hP : ∀ p ∈ P, p.Prime) (hr : 3 ≤ P.card) (labels : Fin r ≃ P) (ref : Fin r)
    (order : List P) (hn : order.Nodup) (hall : ∀ p, p ∈ order)
    {c cL cR κ Ccost : ℝ} (hc : 0 < c) (hcL : 0 < cL) (hcR : 0 < cR) (hκ : 0 ≤ κ)
    (hsep : PrimeLogSeparation (fun i => (labels i : ℕ)) cL κ)
    (hrec : TwoCoordinateSeparation (spectralReciprocals (fun i => (labels i : ℕ))) cR κ)
    (hprimeMin : ∀ i, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) i)
    (hCcost : 0 ≤ Ccost)
    (hcost : (let primes := order.map (fun p => (p, (0 : ℤ)))
      let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
      primes.toFinset.prod prime + (primes.map prime).prod - 1) ≤ Ccost) :
    ∃ pairDegree rosterDegree : ℕ, ∃ depth : ℝ, 0 ≤ depth ∧
      ∀ {heightDegree d : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
        (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
        {lo hi : List ℝ → ℝ} (rank : PrimeForcingRankNumerics r d κ budget.a lo hi)
        {h Q θ ω boost eLong longDecay cT cW CW V Bs ℓs D M CU CH CA : ℝ}
        (maxLong : ℕ),
      1 ≤ d → d ≤ r → rank.ε < sourceForcingOrbitalCap r κ budget.a →
      0 < τ → 0 ≤ ℓ → 0 ≤ h → h ≤ budget.lowerHeightCap → h ≤ budget.μ → 10 < C →
      depth ≤ L → 1 + (1 + κ) * ((pairDegree : ℝ) + 2) ≤ L →
      1 + (1 + κ) * ((rosterDegree + 1 : ℕ) : ℝ) ≤ L →
      0 ≤ Q → 0 ≤ θ → 0 ≤ ω →
      θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1)) → θ + ω ≤ rank.ε / 4 →
      boost ≤ rank.ε / 2 → 0 ≤ eLong → eLong ≤ rank.ε → 0 < longDecay →
      0 < cT → 0 < cW → 0 ≤ CW → 1 ≤ M → |Real.log (labels ref : ℕ)| ≤ M → ℓs ≤ M →
      0 < CU → 0 ≤ CH → 0 ≤ CA →
      ∃ cB cq : ℝ, 0 < cB ∧ 0 < cq ∧ ∀ᶠ n : ℕ in atTop,
        let X := spectralDyadic n
        let Y := X ^ τ
        let g := h * (heightDegree : ℝ) + budget.μ
        let grid := budget.a / (100 * (κ + 1))
        let c₀ := grid / (100 * (r : ℝ))
        let a₀ := budget.a - grid / (4 * (d : ℝ))
        ∀ frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
          ref X h H τ ℓ budget.μ g c,
        let W := integerColumnSpace frame.columns
        let u : EuclideanSpace ℝ (Fin r) := frame.speed
        ∃ p q : Fin r, p ≠ q ∧ ∃ hwall : clockWallTargetForm W u ref p q ≠ 0,
        ∀ (setup : ForcingClockPreband P (labels ref) Y Bs ℓs D cL κ),
        (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
        ∀ {A γ ν₀ b₀ : ℝ}
          (G : MainPrimeOrientedRoster labels ref W A Q Y γ rank.ε c₀ a₀ ν₀ b₀ rank.bands)
          (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
          (steps : ℕ) (μ₀ : ℤ) (height spread : ℕ → ℝ) (T w : ℝ),
        let long := sourceStageScaledClocks slots clock amp steps μ₀
        let m := sourceStageInitialScale amp steps μ₀
        let mainClock := spectralClockOrientedMainClock G m
        (∀ k < steps, 0 < amp k) → 0 < μ₀ →
        (m : ℝ) ≤ Y ^ boost →
        (∑ k ∈ Finset.range steps, (slots k).card) ≤ maxLong →
        (∀ k < steps, ∀ j ∈ slots k, ∀ p, clock k j p < 0) →
        (∀ k < steps, ∀ j ∈ slots k, ∀ p, |(clock k j p : ℝ)| ≤ height k) →
        (∀ k < steps, ∀ j ∈ slots k, ∀ p,
          |forcingClockRelativePhase (labels ref) (clock k j) p| ≤ spread k) →
        (∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * height k ≤ CH * Y ^ eLong) →
        (∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * spread k ≤ CA * Y ^ (-longDecay)) →
        cT * Y ^ (1 - θ) ≤ T → T ≤ V * Y →
        cW * Y ^ (-budget.a - ω) ≤ w → w ≤ CW * Y ^ (-budget.a + ω) →
        let T₀ := Y ^ (1 - 2 * budget.a)
        let b := cB * w * Y ^ (-budget.β)
        let q₀ := cq * w * Y ^ (-budget.β) * T ^ (P.card - 3)
        let wd := forcingClockRosterWord mainClock long.get setup.short
        let K := clockWallTargetBase W u ref p q
        let wallSpace : NormedSpace ℝ K := clockReferenceWallNormedSpace W u ref p q
        let wallProduct : NormedSpace ℝ (K × ℝ) := @Prod.normedSpace ℝ K ℝ _ _ _ wallSpace _
        let chart := @forcingClockProductChart r P K _ wallSpace labels W u ref
          (clockWallTargetSplit W u ref p q hwall)
        let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
        let phase (i : ForcingClockRosterIndex mainClock long.get setup.short) (y : frame.time.toLinearMap.ker) :=
          @forcingClockRosterPhase P _ _ mainClock long.get setup.short (K × ℝ) _ wallProduct
            order (labels ref) chart mainPoint i
            (frame.clockCurvaturePhaseSplit hc p q hwall y)
        wd = forcingSourcePhysicalFactors slots clock amp steps μ₀ setup.short
          (G.physical.word.map (fun z j => z (labels.symm j))) ∧
        0 < b ∧ b ≤ w ∧ 0 < q₀ ∧
          ∃ center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker, ∀ i,
            ‖center i‖ + b ≤ w ∧
            ForcingBlockCurvature
              (forcingProjectedCurvature P
                (fun j => forcingClockTime (labels ref) (forcingPacketShift wd j))
                (forcingPacketSign wd) phase)
              (forcingFullBlock T T₀ i) (center i) b q₀ := by
  obtain ⟨pairC, hPairC, pairDegree, rosterC, hRosterC, rosterDegree, init⟩ :=
    exists_uniform_spectralClock_actualForcingBlocks (ι := ι)
      hP hr labels ref order hn hall hc hcL hcR hκ hsep hrec hprimeMin hCcost hcost
  let heightExp := rosterDegree + 1
  obtain ⟨depth, hdepth, choose⟩ := init (hR := (heightExp : ℝ)) (by positivity)
  refine ⟨pairDegree, rosterDegree, depth, hdepth, ?_⟩
  have hr' : 1 ≤ r := by
    have he := Fintype.card_congr labels
    rw [Fintype.card_fin, Fintype.card_coe] at he
    omega
  intro heightDegree d C Cp L aCap H τ ℓ pCap budget lo hi rank h Q θ ω boost eLong longDecay
    cT cW CW V Bs ℓs D M CU CH CA maxLong hd hdr hOrb hτ hℓ hh hcap hμ hC
    hDepthL hPairL hRosterL hQ hθ hω hsuffix happ hboost hLong₀ hLong hDecay hcT hcW hCW hM hlog hℓM
    hCU hCH hCA
  let grid := budget.a / (100 * (κ + 1))
  let c₀ := grid / (100 * (r : ℝ))
  let a₀ := budget.a - grid / (4 * (d : ℝ))
  let J := r * mainPrimeRosterBound r rank.bands
  let Bcoef := 1 + (maxLong : ℝ) * CH
  let Acoef := (maxLong : ℝ) * CA
  let Lchart := (2 / c) * 2
  let g := h * (heightDegree : ℝ) + budget.μ
  obtain ⟨hc₀, hc₀a, hε, hεorb, ha₀, ha₀₂⟩ := rank.orbital_band_margins hd hdr hκ budget.a_pos hOrb
  obtain ⟨_, _, _, _, _, _, _, hεc₀, _, _, hεa, _⟩ := rank.main
  have hεa' : rank.ε ≤ budget.a := hεc₀.le.trans hc₀a
  have hωε : ω ≤ rank.ε := by linarith only [happ, hθ, hε]
  have hboostε : boost ≤ rank.ε := by linarith only [hboost, hε]
  have hha₀ : a₀ + ω < budget.a := by linarith only [ha₀, hωε]
  have hωa : ω ≤ budget.a := hωε.trans hεa'
  have hθ₁ : θ < 1 := by linarith only [happ, hω, hεa, budget.ten_a_lt_one]
  have hLongTime : eLong < 1 - θ := by
    linarith only [hLong, hεa, happ, hω, budget.ten_a_lt_one]
  have hMainTime : 1 - rank.ε + boost < 1 - θ := by
    linarith only [hε, hω, happ, hboost]
  have hLchart : 0 ≤ Lchart := by dsimp [Lchart]; positivity
  have hBcoef : 0 < Bcoef := by dsimp [Bcoef]; positivity
  have hAcoef : 0 ≤ Acoef := by dsimp [Acoef]; positivity
  have hClow : 0 < 1 / (2 * (r : ℝ) * ((J : ℝ) + 1)) := by
    have hrR : (0 : ℝ) < r := by exact_mod_cast zero_lt_one.trans_le hr'
    positivity
  have hroom := eventually_forcing_copy_shift_room (labels ref) (B := Bs)
    (ℓ := ℓs) (D := D) (c := cL) (κ := κ) (J := J) (CB := Bcoef) (V := V)
    hM hlog hℓM hCU.le hBcoef.le hMainTime hLongTime hθ hθ₁ hcT
  have hmargins := eventually_forcing_orbital_phase_margins
    (boost := boost) (ω := ω) (longPower := eLong) (longDecay := longDecay) (L := Lchart)
    (Cw := CW) (Cm := (J : ℝ)) (Caux := Acoef) (Cmodel := 4 * Q * (J : ℝ) / c ^ 2)
    (Clow := 1 / (2 * (r : ℝ) * ((J : ℝ) + 1))) (Cshort := CU)
    (shortPower := (P.card : ℝ) * (D + 1)) (Clong := Bcoef)
    hcL hκ budget.a_pos hc₀ hc₀a hε.le hεorb hboostε hωε hLong hha₀ ha₀₂ hDecay
      hLchart hCW (Nat.cast_nonneg _) hAcoef (by positivity) hClow hCU hBcoef
  obtain ⟨hν, hνdepth, heightFlags⟩ := budget.eventually_dyadic_clock_height_tests
    (v := spectralReciprocals (fun i => (labels i : ℕ))) (ref := ref)
    hr' hτ hℓ hh hcap hμ hc hcL hcR hκ hPairC hRosterC hdepth hDepthL
      pairDegree rosterDegree heightExp (by dsimp [heightExp]; omega) hPairL hRosterL
  let B₀ := Ccost * (cL / 2 + 1 / 4 + Lchart * (2 * CW))
  have hB₀ : 0 ≤ B₀ := by dsimp [B₀]; positivity
  obtain ⟨cB, cq, hcB, hcq, blocks⟩ := choose
    (ν := g / τ) (U := 2) (B₀ := B₀) (θ := θ) (ω := ω) (β := budget.β) (a := budget.a)
      (maxLong + 1 + J) hν hνdepth (by norm_num) hB₀ budget.time_exponent_margin hθ hω
      budget.β_pos.le (budget.suffix_time_phase_loss hθ hω hsuffix).1 hcT hcW
  refine ⟨cB, cq, hcB, hcq, ?_⟩
  have hy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hy.eventually blocks, heightFlags, hy.eventually hroom, hy.eventually hmargins]
    with n hblocks hflags hroom hmargins
  intro X Y g' grid' c₀' a₀' frame W u
  obtain ⟨hX, hR, hRY, hcol, hPairHeight, hNsep, hroster, hcol', hlogsep⟩ := hflags frame
  let R := X ^ g'
  let N := R ^ (pairDegree + 2)
  obtain ⟨p, q, hpq, hwall, hlocal⟩ :=
    hblocks frame R N hX hh hR hRY hcol hPairHeight hNsep hroster hcol' hlogsep
  refine ⟨p, q, hpq, hwall, ?_⟩
  intro setup hU A γ ν₀ b₀ G slots clock amp steps μ₀ height spread T w long m mainClock
    hamp hμ₀ hscale hcount hnegative hheight hspread hLongHeight hLongSpread hT hV hw hwcap
  have hY : 1 ≤ Y := Real.one_le_rpow hX hτ.le
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hm : 1 ≤ m := sourceStageInitialScale_pos amp hamp hμ₀
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) ≤ m := zero_le_one.trans hm'
  have hHigh : Y ^ (-c₀') ≤ Y ^ (1 - rank.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by change -c₀ ≤ 1 - rank.ε; linarith only [hεc₀])
  obtain ⟨hShort₁, hShortHeight, hShortSpread⟩ := setup.short_controls
  obtain ⟨hlen, hLongCaps⟩ := sourceStageScaledClocks_subset_controls (labels ref)
    slots clock amp steps μ₀ hamp hμ₀ height spread hheight hspread hcount
    (mul_nonneg hCH (Real.rpow_nonneg hY₀.le _))
    (mul_nonneg hCA (Real.rpow_nonneg hY₀.le _)) hLongHeight hLongSpread
  let BLong := Bcoef * Y ^ eLong
  let δA := Acoef * Y ^ (-longDecay)
  have hBLong : 1 ≤ BLong := by
    have hB₁ : 1 ≤ Bcoef := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hCH)
    exact hB₁.trans (le_mul_of_one_le_right hBcoef.le (Real.one_le_rpow hY hLong₀))
  have hLongCap (S : Finset (Fin long.length)) (j : P) :
      |((∑ k ∈ S, long.get k) j : ℝ)| ≤ BLong := calc
    _ ≤ (maxLong : ℝ) * (CH * Y ^ eLong) := (hLongCaps S j).1
    _ = ((maxLong : ℝ) * CH) * Y ^ eLong := by ring
    _ ≤ BLong := by
      dsimp only [BLong, Bcoef]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg hY₀.le _)
  have hLongSpread' (S : Finset (Fin long.length)) (j : P) :
      |forcingClockRelativePhase (labels ref) (∑ k ∈ S, long.get k) j| ≤ δA :=
    (hLongCaps S j).2.trans_eq (by dsimp [δA, Acoef]; ring)
  let low := (m : ℝ) * (Y ^ (-a₀') / (2 * (r : ℝ) * ((J : ℝ) + 1)))
  let η := 2 * ((m : ℝ) * (2 * Q * (J : ℝ) * Y ^ (1 - rank.ε)) * X ^ (g' - τ - ℓ) / c ^ 2)
  let δM := (m : ℝ) * (J : ℝ) * Y ^ (-c₀') + η
  have hlow : 1 / (2 * (r : ℝ) * ((J : ℝ) + 1)) * Y ^ (-a₀') ≤ low := by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) hm'
  have hη : η ≤ (4 * Q * (J : ℝ) / c ^ 2) * Y ^ (-2 * budget.a) :=
    forcing_main_orbital_chart_error hX hτ budget.a_pos hε.le (hboostε.trans hεa')
      (budget.phase_saving_gt hh hcap hτ hC) (Nat.cast_nonneg _) hQ hscale
  have hδM : δM ≤ (J : ℝ) * Y ^ (-c₀' + boost) + η := by
    apply add_le_add _ (le_refl η)
    calc
      (m : ℝ) * (J : ℝ) * Y ^ (-c₀') ≤ Y ^ boost * (J : ℝ) * Y ^ (-c₀') :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg _))
          (Real.rpow_nonneg hY₀.le _)
      _ = _ := by rw [Real.rpow_add hY₀]; ring
  obtain ⟨hmainMargin, hlongMargin, hshortMargin⟩ :=
    hmargins (setup.U : ℝ) BLong w low δM δA η hShort₁ hU hBLong le_rfl hwcap hlow hη hδM le_rfl
  obtain ⟨hshiftLeft, hshiftRight⟩ := hroom setup hU hm₀ hscale hBLong le_rfl hT hV
  have hw₀ : 0 ≤ w := (mul_nonneg hcW.le (Real.rpow_nonneg hY₀.le _)).trans hw
  have hphaseBound := forcing_copy_phase_cap hY hw₀ hwcap hCW hωa hCcost hcL.le hLchart hκ
    hShort₁ hshortMargin
  have hFactors : long.length + 1 + G.clocks.length ≤ maxLong + 1 + J :=
    Nat.add_le_add (Nat.add_le_add_right hlen 1) G.clock_count
  exact hlocal G slots clock amp steps μ₀ setup.short T w
    hT hw hQ hHigh hamp hμ₀ hnegative hFactors hBLong hShort₁ hLongCap hLongSpread'
      hShortHeight hShortSpread hmainMargin hlongMargin hshortMargin hphaseBound hshiftLeft hshiftRight

end Erdos269Proof



end

/- Inlined local module SpectralClockActualSampleReady. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Instantiate the actual sample on a signed dyadic block with constants fixed before the corners. -/
namespace Erdos269Proof

open Filter Set
open scoped Classical

noncomputable section





theorem exists_dyadic_actual_source_sample_of_signed_corners
    {r : ℕ} {P : Finset ℕ} (hP : ∀ j ∈ P, j.Prime) (hr : 3 ≤ P.card)
    (labels : Fin r ≃ P) (ref : Fin r) {p₀ : ℕ} (hp₀ : p₀ ∈ P)
    (denominator : ℤ) (order : List P) (hn : order.Nodup) (hall : ∀ j, j ∈ order)
    {c cgap κ Q ℓ₀ D M CU K : ℝ} (hc : 0 < c)
    (hprime : ∀ j, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) j)
    (hκ : 0 ≤ κ) (hQ : 0 ≤ Q) (hℓ₀ : 0 < ℓ₀)
    (hperiod : ∀ j : P, ℓ₀ ≤ Real.log (j : ℕ) ∧ Real.log (j : ℕ) ≤ M)
    (hsep : PrimeLogSeparation (fun j : P => (j : ℕ)) cgap κ)
    (hπ : ∀ i, (mainRowPeriods (fun k => (labels k : ℕ)) i)⁻¹ ≤ Q)
    (hCU : 0 ≤ CU) (hK : 0 ≤ K)
    (hcost : (let primes := order.map (fun p => (p, (0 : ℤ)))
      let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
      primes.toFinset.prod prime + (primes.map prime).prod - 1) ≤ K) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 / 2 ∧
      ∀ {heightDegree d : ℕ} {C Cprofile Lbudget aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
        (budget : PrimeForcingBudget r heightDegree C Cprofile Lbudget aCap pCap H τ ℓ)
        {lo hi : List ℝ → ℝ} (rank : PrimeForcingRankNumerics r d κ budget.a lo hi)
        (maxLong : ℕ) {h θ ω boost eLong longDecay cT cW cq CH CA Ccross crossPower : ℝ},
      1 ≤ d → d ≤ r → rank.ε < sourceForcingOrbitalCap r κ budget.a →
      10 * aCap ≤ σ → 0 < τ → 0 ≤ h → h ≤ budget.lowerHeightCap → 10 < C →
      0 ≤ θ → 0 ≤ ω → θ + ω ≤ budget.a / (16 * ((r : ℝ) + 1)) →
      θ + ω ≤ rank.ε / 4 → boost ≤ rank.ε / 2 → eLong ≤ rank.ε → 0 < longDecay →
      0 < cT → 0 < cW → 0 < cq → 0 ≤ CH → 0 ≤ CA → 0 ≤ Ccross →
      crossPower < (P.card : ℝ) - 3 + 1 →
      ∀ᶠ n : ℕ in atTop,
        let X := spectralDyadic n
        let Y := X ^ τ
        let g := h * (heightDegree : ℝ) + budget.μ
        let grid := budget.a / (100 * (κ + 1))
        let c₀ := grid / (100 * (r : ℝ))
        let a₀ := budget.a - grid / (4 * (d : ℝ))
        let b₀ := ((d : ℝ) + 1) * budget.a
        ∀ (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
          ref X h H τ ℓ budget.μ g c) (p q : Fin r)
          (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
            (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
          (setup : ForcingClockPreband P (labels ref) Y 2 ℓ₀ D cgap κ),
        (setup.U : ℝ) ≤ CU * (Real.log Y) ^ ((P.card : ℝ) * (D + 1)) →
        ∀ {A γ ν₀ : ℝ}
          (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns)
            A Q Y γ rank.ε c₀ a₀ ν₀ b₀ rank.bands),
        0 ≤ A →
        ∀ {ι Profile : Type*} {steps bandStart arity : ℕ}
          {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
          (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps bandStart setup.U arity
            scaleCap shiftCap ampCap stepCap)
          (μ : ℤ) (spread : ℕ → ℝ),
        0 < μ →
        (∀ k < steps, ∀ z ∈ run.slots k, ∀ j,
          |forcingClockRelativePhase (labels ref) (run.forcingPrimeClock labels k z) j| ≤ spread k) →
        (∑ k ∈ Finset.range steps, (run.slots k).card) ≤ maxLong →
        (∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
          (stepCap k : ℝ) ≤ CH * Y ^ eLong) →
        (∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
          spread k ≤ CA * Y ^ (-longDecay)) →
        (sourceStageInitialScale run.amplifier steps μ : ℝ) ≤ Y ^ boost →
        ∀ (bad : Finset frame.lattice) (profile : frame.lattice → Profile)
          {T w radius : ℝ},
        cT * Y ^ (1 - θ) ≤ T → T ≤ Y →
        cW * Y ^ (-budget.a - ω) ≤ w → w ≤ Y ^ (-budget.a) →
        let T₀ := Y ^ (1 - 2 * budget.a)
        let q₀ := cq * w * Y ^ (-budget.β) * T ^ (P.card - 3)
        ∀ (block : Fin ⌊T / (2 * T₀)⌋₊) (phaseCenter : frame.time.toLinearMap.ker)
          (x : Fin 4 → frame.lattice) {crossingBound : ℝ},
        ‖phaseCenter‖ + radius ≤ w →
        0 ≤ crossingBound → crossingBound ≤ Ccross * Y ^ crossPower →
        let W := integerColumnSpace frame.columns
        let u : EuclideanSpace ℝ (Fin r) := frame.speed
        let chartWall := clockWallTargetBase W u ref p q
        let wallSpace : NormedSpace ℝ chartWall := clockReferenceWallNormedSpace W u ref p q
        let wallProduct : NormedSpace ℝ (chartWall × ℝ) :=
          @Prod.normedSpace ℝ chartWall ℝ _ _ _ wallSpace _
        let chart := @forcingClockProductChart r P chartWall _ wallSpace labels W u ref
          (clockWallTargetSplit W u ref p q hwall)
        let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock labels) run.amplifier steps μ
        let m := sourceStageInitialScale run.amplifier steps μ
        let mainClock := spectralClockOrientedMainClock G m
        let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
        let word := forcingClockRosterWord mainClock long.get setup.short
        let Copies := ForcingClockRosterIndex mainClock long.get setup.short
        let phase (j : Copies) (z : frame.time.toLinearMap.ker) :=
          @forcingClockRosterPhase P _ _ mainClock long.get setup.short (chartWall × ℝ) _ wallProduct
            order (labels ref) chart mainPoint j
            (frame.clockCurvaturePhaseSplit hc p q hwall z)
        let shift (j : Copies) := forcingClockTime (labels ref) (forcingPacketShift word j)
        let width := (Real.log Y) ^ (-D)
        let Hword := ⌈(2 * Real.log Y + 2) / ℓ₀⌉₊
        let events := forcingCommonLiteralEvents P Hword setup.cuts.left (2 * width) setup.cuts.right
        let base (x : frame.lattice) (j : P) := frame.integralCoordinates x (labels.symm j)
        ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad profile
          (forcingFullBlock T T₀ block) phaseCenter
          (forcingProjectedCurvature P shift (forcingPacketSign word) phase) T T₀
          (T / 2 + ((block.val : ℝ) + 1 / 2) * T₀) radius
          (Y ^ (-10 * budget.a)) (Y ^ (1 - 3 * budget.a)) q₀ x →
        (∀ (row : Fin r) (v : ℤ), -(setup.U : ℤ) ≤ v → v ≤ -1 →
          let j := labels row
          let root := fun (z : frame.lattice) h m => ownClockPacket
            ((G.literalOrientedWord.map (forcingOwnClock j)).map (fun e => m * e))
            (forcingSmoothOwnCount (P.erase (j : ℕ)) (j : ℕ)) (base z j + h)
          let value := fun i => recursiveSourceWord run.slots (fun k z => run.clock k z row)
            run.amplifier root steps (x i) v μ
          value 0 + value 3 = value 1 + value 2) →
        (∀ i key, key ∈ G.literalAllKeys events long setup.short →
          let j := labels.symm key.1.1
          let period := mainRowPeriods (fun k => (labels k : ℕ))
          letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
          mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
            rank.bands (mainFundedBandCap A Y γ rank.ε rank.bands)
            ((G.returns j key.2.2.2.2.1).clock j) m
            (frame.integralCoordinates (x i) j + G.literalOffset m key)) →
        (∀ i key, key ∈ G.literalArcKeys events long setup.short →
          frame.mainArcAt (mainRowPeriods (fun k => (labels k : ℕ))) (fun i e => e i)
            (G.literalArc m key) (x i) = 0) →
        ∀ (sparse : Finset (MainPrimeOrientedRoster.LiteralArcKey (p := labels) (A := A)
          (Y := Y) (γ := γ) (ε := rank.ε) (bands := rank.bands))),
        (∀ i key, key ∈ sparse → G.literalCrossingAt frame m key (x i) = 0) →
        (∀ i key, key ∈ G.literalCrossingKeys events long setup.short → key ∉ sparse →
          ((G.literalCrossingSet frame m key (x i)).ncard : ℝ) ≤ crossingBound) →
        Nonempty (PrefixForcingSample (P : Set ℕ) (Fin 4 × Copies) denominator) := by
  obtain ⟨σ, hσ, hσhalf, principal⟩ := forcing_smooth_principal_bounds_of_primes hP hr
  obtain ⟨C₀, C₁, C₂, hC₀, hC₁, hC₂, hwindow⟩ := principal 2 (by norm_num)
  refine ⟨σ, hσ, hσhalf, ?_⟩
  have hcard : r = P.card := by simpa using Fintype.card_congr labels
  have hrR : (3 : ℝ) ≤ P.card := by exact_mod_cast hr
  intro heightDegree d C Cprofile Lbudget aCap H τ ℓ pCap budget lo hi rank maxLong
    h θ ω boost eLong longDecay cT cW cq CH CA Ccross crossPower
    hd hdr hOrb hcount hτ hh hcap hC hθ hω hsuffix hθω hboost hLongPower hDecay
    hcT hcW hcq hCH hCA hCross hCrossPower
  let g := h * (heightDegree : ℝ) + budget.μ
  let grid := budget.a / (100 * (κ + 1))
  let c₀ := grid / (100 * (r : ℝ))
  let a₀ := budget.a - grid / (4 * (d : ℝ))
  let b₀ := ((d : ℝ) + 1) * budget.a
  let saving := (ℓ - g) / τ
  let loss := ((r : ℝ) - 3) * θ + ω + budget.β
  let cForce := cq * cW * cT ^ (P.card - 3)
  let J := r * mainPrimeRosterBound r rank.bands
  let speed := ‖WithLp.toLp 2 (spectralReciprocals (fun i => (labels i : ℕ)))‖ + (r : ℝ) * c
  let S := (2 : ℝ) ^ (maxLong + (1 + J))
  let L := K * ((2 / c) * 2)
  let Cp := K * (1 * speed + 1 + 2 * (J : ℝ) * (2 * (J : ℝ) * Q)) / c ^ 2
  have hM : 0 ≤ M := hℓ₀.le.trans ((hperiod (labels ref)).1.trans (hperiod (labels ref)).2)
  obtain ⟨hc₀, hc₀a, hε, _, ha₀, _⟩ := rank.orbital_band_margins hd hdr hκ budget.a_pos hOrb
  obtain ⟨_, hc₀a₀, _, _, _, _, _, hεc₀, _, _, hε2a, _⟩ := rank.main
  have hB : (P.card : ℝ) + 1 < (P.card : ℝ) * 2 := by linarith only [hrR]
  have h0a := budget.a_pos
  have hwidth : 0 < budget.a - ω := by
    change a₀ + rank.ε < budget.a at ha₀
    change c₀ < a₀ at hc₀a₀
    linarith only [ha₀, hc₀a₀, hc₀, hθω, hθ, hε]
  have hSave : budget.a - ω ≤ saving := by
    have hs := budget.phase_saving_gt hh hcap hτ hC
    change 10 * budget.a < saving at hs
    linarith only [hs, hω, h0a]
  have hSaving : τ * saving ≤ ℓ - g := by
    dsimp only [saving]
    rw [mul_comm τ, div_mul_cancel₀ _ hτ.ne']
  have hs₀ : θ < 1 := by linarith only [hθω, hω, hε2a, budget.ten_a_lt_one]
  have hMainTime : 1 - rank.ε + boost < 1 - θ := by linarith only [hθω, hω, hboost, hε]
  have hLongTime : eLong < 1 - θ := by
    linarith only [hLongPower, hθω, hω, hε2a, budget.ten_a_lt_one]
  have hboostε : boost ≤ rank.ε := by linarith only [hboost, hε]
  have hboostc₀ : boost < c₀ := hboostε.trans_lt hεc₀
  have hsmallPower : -(b₀ - boost) < 0 := by
    have hle : budget.a ≤ b₀ := by
      dsimp only [b₀]
      exact le_mul_of_one_le_left budget.a_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith only [hle, hc₀a, hboostc₀]
  have hsmall : ∀ᶠ Y : ℝ in atTop, 4 * Q * Y ^ (-(b₀ - boost)) < 1 := by
    simpa only [Real.rpow_zero] using
      eventually_const_mul_rpow_lt (4 * Q) hsmallPower
  obtain ⟨hLoss, hTaylor, hCount, hReplace, hFiber⟩ :=
    budget.endgame_margins (s := 3) (fiberSlack := 1) (by norm_num) hh hcap hτ hC hθ hω
      hsuffix hcount (le_refl _)
  have hrooms := eventually_forcing_source_band_sample_rooms (labels ref)
    (B := 2) (D := D) (cgap := cgap) (κ := κ) (ε := rank.ε) (CW := 1) (V₀ := 1)
    (K := K) (speed := speed) (τ := τ) (c₀ := c₀) J maxLong hM
    ((hperiod (labels ref)).1.trans (hperiod (labels ref)).2) hCU hCH hCA (by dsimp [speed]; positivity)
    hc hK zero_le_one zero_le_one hwidth hSave hθ hs₀ hcT hMainTime hLongTime hboostc₀ hDecay hboostε hQ
  have hCp : 0 ≤ Cp := hrooms.1
  have hsample := eventually_forcing_actual_source_prefix_sample hP hr hp₀ denominator order hn hall
    (B := 2) (V := 2) (S := S) (L := L) (Cp := Cp) (Cf := 1)
    (cForce := cForce) (s := 3) (a := budget.a) (phaseSaving := saving) (loss := loss)
    (fiberSlack := 1) (by dsimp [cForce]; positivity)
    hLoss hTaylor hCount hReplace hFiber hB (by norm_num) (by dsimp [S]; positivity)
    (by dsimp [L]; positivity) hC₀ hC₁ hC₂ hCp zero_le_one hwindow
  have hdigit := eventually_forcing_literal_digit_budget
    (r := r) (bands := rank.bands) (maxLong := maxLong) (d := (P.card : ℝ) * (D + 1)) hCU hCross hCrossPower
  have hy := spectralDyadic_rpow_tendsto hτ
  filter_upwards [hy.eventually hrooms.2, hy.eventually hsample, hy.eventually hdigit,
    hy.eventually hsmall] with n hroom hsample hdigit hsmall
  intro X Y g' grid' c₀' a₀' b₀' frame p q hwall setup hU A γ ν₀ G hA ι Profile steps bandStart arity
    scaleCap shiftCap ampCap stepCap run μ spread hμ hspread hslots hLongHeight hLongSpread hscale
    bad profile T w radius hT hTupper hw hwupper T₀ q₀ block phaseCenter x crossingBound hball hcross₀
    hcross W u chartWall wallSpace wallProduct chart long m mainClock mainPoint word Copies phase shift width Hword events base
    selected hbalance hcut hzero sparse hsparse hdense
  have hX : 1 ≤ X := by change 1 ≤ (2 : ℝ) ^ n; exact one_le_pow₀ (by norm_num)
  have hY : 1 ≤ Y := Real.one_le_rpow hX hτ.le
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hHigh : Y ^ (-c₀') ≤ Y ^ (1 - rank.ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by change -c₀ ≤ 1 - rank.ε; linarith only [hεc₀])
  have hamp (k : ℕ) (hk : k < steps) : 0 < run.amplifier k := by
    rw [run.amplifier_on ⟨k, hk⟩]
    exact (run.link ⟨k, hk⟩).amplifier_bounds.1
  have hm : 0 ≤ m := (sourceStageInitialScale_pos run.amplifier hamp hμ).le
  have hmR : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hlong : long.length ≤ maxLong :=
    (sourceStageScaledClocks_length run.slots (run.forcingPrimeClock labels) run.amplifier steps μ).le.trans hslots
  have hw' : w ≤ 1 * Y ^ (-budget.a + ω) := by
    rw [one_mul]
    exact hwupper.trans (Real.rpow_le_rpow_of_exponent_le hY (le_add_of_nonneg_right hω))
  have hT₀ : 0 ≤ T := (mul_nonneg hcT.le (Real.rpow_nonneg hY₀.le _)).trans hT
  have hSpread₀ : 0 ≤ CA * Y ^ (-longDecay) := by positivity
  have ⟨hWidthRoom, hBaseRoom, hLeftRoom, hRightRoom, hError⟩ :=
    hroom setup hU hX rfl hSaving hmR hscale hHigh G.clock_count hlong le_rfl hSpread₀ le_rfl hT
      (by simpa only [one_mul] using hTupper) hw'
  have hqFloor : cForce * Y ^ ((P.card : ℝ) - 3 - budget.a - loss) ≤ q₀ := by
    have hqFloor := forcing_curvature_scale_lower hr (β := budget.β) hY₀ hcq.le hcT.le hcW.le hT hw
    simpa only [cForce, q₀, loss, hcard] using hqFloor
  have hDigits := hdigit setup.U crossingBound hU hcross
  have hcost' : ((order.map (fun j => (j, (0 : ℤ)))).toFinset.prod fun e => ((e.1 : ℕ) : ℝ)) +
      (order.map fun j : P => ((j : ℕ) : ℝ)).prod - 1 ≤ K := by
    simpa only [List.map_map, Function.comp_def] using hcost
  exact hsample labels frame hc p q hwall hprime G hA hQ hHigh hℓ₀ hperiod hsep
    setup run μ hμ spread hspread hslots hSpread₀ hLongHeight hLongSpread bad profile block
    phaseCenter x hT₀ hball hK hcost' le_rfl hcross₀ hπ hsmall selected hqFloor le_rfl
    hWidthRoom hBaseRoom hLeftRoom (by simpa only [one_add_one_eq_two] using hRightRoom) hError hscale
    (by simpa only [one_mul, Nat.cast_ofNat] using hDigits) hbalance hcut hzero sparse hsparse hdense

end

end Erdos269Proof



end

/- Inlined local module SpectralPrimeOrientedMainReady. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The reserved scalar margins give the actual signed main roster
    on every sufficiently large frame of the recurrent phase rank. -/
namespace Erdos269Proof

open Filter

namespace PrimeForcingRankNumerics

theorem eventual_dyadic_oriented_main {r d heightDegree : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (labels : Fin r ≃ P) (ref : Fin r)
    {κ C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ budget.a low high)
    (hr : 1 < r) (hd : 1 ≤ d) (hdr : d ≤ r)
    (hκ : 0 ≤ κ) (hC : (r : ℝ) + 1 ≤ C) (hτ : 0 < τ) (hℓ : 0 < ℓ)
    {h cFrame A Q : ℝ}
    (hh : 0 ≤ h) (hLower : h ≤ budget.lowerHeightCap) (hmode : h < τ * budget.p)
    (hp : budget.p ≤ R.densityLimit) (hcFrame : 0 < cFrame)
    (hprimeMin : ∀ i, cFrame ≤ spectralReciprocals (fun j => (labels j : ℕ)) i)
    (hQ : 1 ≤ Q) (hA : 16 * ((r : ℝ) + 1) * Q ^ 2 ≤ A)
    (hperiod : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q ∧
      mainRowPeriods (fun j => (labels j : ℕ)) i ≤ Q) :
    let a := budget.a
    let η := a / (100 * (κ + 1))
    let c₀ := η / (100 * (r : ℝ))
    let a₀ := a - η / (4 * (d : ℝ))
    let ν := (d : ℝ) * a - η
    let b := ((d : ℝ) + 1) * a
    let g := h * (heightDegree : ℝ) + budget.μ
    ∀ᶠ n : ℕ in atTop,
      ∀ F : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref
        (spectralDyadic n) h H τ ℓ budget.μ g cFrame,
      F.phaseRank = d →
      Nonempty (MainPrimeOrientedRoster labels ref (integerColumnSpace F.columns)
        A Q (spectralDyadic n ^ τ) R.ε R.ε c₀ a₀ ν b R.bands) := by
  intro a η c₀ a₀ ν b g
  obtain ⟨hc₀, hca₀, hcb, ha₀, _, ha₂, hε, hεc, _, _, hεa, hν, hν₁, hrem, htop, _⟩ := R.main
  have hmode' : h < τ * c₀ :=
    hmode.trans_le (mul_le_mul_of_nonneg_left (hp.trans R.density_mode) hτ.le)
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hdd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hdr' : (d : ℝ) ≤ r := by exact_mod_cast hdr
  have heta : 0 < η := by
    dsimp only [η, a]
    exact div_pos budget.a_pos (by positivity)
  have hbalance : (r : ℝ) * c₀ = η / 100 := by
    dsimp only [c₀]
    field_simp [show (r : ℝ) ≠ 0 by linarith only [hrr]]
    <;> ring
  have hwidthGap : (d : ℝ) * a₀ - ν = 3 * η / 4 := by
    dsimp only [a₀, ν]
    field_simp [hdd.ne']
    <;> ring
  have hreturns : R.ε + (r : ℝ) * (R.ε + R.ε) + (r : ℝ) * c₀ < (d : ℝ) * a₀ - ν := by
    change R.ε < c₀ at hεc
    rw [hwidthGap]
    nlinarith only [hbalance, heta, hεc, hc₀, hrr, mul_le_mul_of_nonneg_left hεc.le (zero_le_one.trans hrr),
      mul_le_mul_of_nonneg_right hrr hc₀.le]
  have hwideMesh : a₀ ≤ C * a := by
    have hC₁ : 1 ≤ C := by linarith only [hC, hrr]
    exact ha₀.trans (le_mul_of_one_le_left budget.a_pos.le hC₁)
  have htightMesh : b ≤ C * a :=
    mul_le_mul_of_nonneg_right (by linarith only [hdr', hC]) budget.a_pos.le
  obtain ⟨_, hheight, htime, herr, hclose, _⟩ := budget.margins h hh hLower
  have hwideError : g + τ * a₀ < ℓ :=
    (add_le_add (le_refl g) (mul_le_mul_of_nonneg_left hwideMesh hτ.le)).trans_lt
      (by simpa only [mul_assoc] using hclose)
  have htightError : g + τ * b < ℓ :=
    (add_le_add (le_refl g) (mul_le_mul_of_nonneg_left htightMesh hτ.le)).trans_lt
      (by simpa only [mul_assoc] using hclose)
  let p : Fin r → ℕ := fun i => (labels i : ℕ)
  have hp' : ∀ i, (p i).Prime := fun i => hP (labels i) (labels i).property
  have hinj : Function.Injective p := Subtype.val_injective.comp labels.injective
  let c := cFrame / 2
  have hc : 0 < c := half_pos hcFrame
  have hcf : c ≤ cFrame := (half_lt_self hcFrame).le
  have hv : ∀ i, 2 * c ≤ (mainRowPeriods p i)⁻¹ := by
    intro i
    have he : 2 * c = cFrame := by dsimp only [c]; ring
    rw [he]
    exact hprimeMin i
  have hmain := main_eventual_prime_returns p hp' hinj ref R.bands d hτ hℓ
    hε hεa ha₂ hc₀ hca₀ hcb hc hcf hv hε.le ⟨hν.le, hν₁⟩ hQ hA hperiod htop hmode'
    hwideError htightError hwideMesh htightMesh hheight.le htime.le herr.le hrem.le hreturns
  filter_upwards [spectralDyadic_tendsto.eventually hmain,
    (spectralDyadic_rpow_tendsto hτ).eventually (eventually_gt_atTop (0 : ℝ))]
    with n hmain hY
  intro F hRank
  exact main_prime_oriented_roster hP labels ref hr (integerColumnSpace F.columns)
    hY (fun i => (hperiod i).1) (hmain F hRank)

end PrimeForcingRankNumerics

end Erdos269Proof

end

/- Inlined local module SpectralPrimeSpeedFloor. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The speed floor can be fixed before the budgets which use it. -/

namespace Erdos269Proof

open Filter
open scoped Topology

private theorem spectral_recurrent_speed_floor {r : ℕ} {v : Fin r → ℝ} {ref : Fin r}
    {h H τ ℓ μ g c : ℝ} (hneg : g - τ - ℓ < 0)
    (frames : ∃ᶠ n : ℕ in atTop,
      Nonempty (PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ μ g c)) :
    ∀ i, c ≤ v i := by
  intro i
  by_contra! hv
  have hlim : Tendsto (fun X : ℝ => X ^ (g - τ - ℓ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hneg)
  have hsmall : ∀ᶠ n : ℕ in atTop, spectralDyadic n ^ (g - τ - ℓ) < c - v i :=
    (hlim.comp spectralDyadic_tendsto).eventually (eventually_lt_nhds (sub_pos.mpr hv))
  obtain ⟨n, ⟨frame⟩, herr⟩ := (frames.and_eventually hsmall).exists
  have hbound := (abs_le.mp (frame.speed_close i)).1
  linarith only [frame.speed_ge i, hbound, herr]

theorem spectral_reservation_speed_floor {r d : ℕ} {v : Fin r → ℝ}
    {ref : Fin r} {c : ℝ}
    (reserve : ∀ cap : ℝ → Fin (r * r + 1) → ℝ, (∀ H > 0, ∀ j, 0 < cap H j) →
      ∃ (height : ℕ → ℝ) (i : Fin (r - 1)) (j : Fin (r * r + 1)),
        StrictMono height ∧ 0 < height 0 ∧
        (∀ k < r - 1, ∀ j', height k ≤ cap (height (k + 1)) j') ∧
        let h := height i
        let H := height (i + 1)
        let τ := spectralGridCenter r j
        let ℓ := spectralGridHalfWidth r
        1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
        ∀ μ : ℝ, 0 < μ → h * d + μ - τ - ℓ < 0 →
          ∃ᶠ n : ℕ in atTop,
            Nonempty (PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ μ (h * d + μ) c)) :
    ∀ i, c ≤ v i := by
  let B : ℝ := 8 * ((d : ℝ) + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨height, i, j, hmono, hfirst, hcap, hτlo, -, hframes⟩ :=
    reserve (fun _ _ => 1 / B) (fun _ _ _ => one_div_pos.mpr hB)
  let h := height i
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  have hh : 0 ≤ h := hfirst.le.trans (hmono.monotone (Nat.zero_le _))
  have hsmall : h ≤ 1 / B := hcap i i.isLt j
  have hhd : h * (d : ℝ) ≤ 1 / 8 := by
    have ht := (le_div_iff₀ hB).mp hsmall
    dsimp [B] at ht
    linarith only [ht, hh]
  have hneg : h * d + (1 / 16 : ℝ) - τ - ℓ < 0 := by
    change 1 / 4 ≤ τ - ℓ at hτlo
    have hℓ : 0 < ℓ := spectralGridHalfWidth_pos r
    linarith only [hτlo, hℓ, hhd]
  exact spectral_recurrent_speed_floor hneg (hframes (1 / 16) (by norm_num) hneg)

end Erdos269Proof


end

/- Inlined local module SpectralPrimeForcingMainFrames. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Reserve the profile and spectral budgets before realizing the main word.
    Recurrence retains both the actual signed roster and the mesh. -/
namespace Erdos269Proof

open Filter

theorem frequently_prime_forcing_main_frames {r degree : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) (labels : Fin r ≃ P) (ref : Fin r) (hr : 1 < r)
    {cSpeed cLog κ C L aCap A Q : ℝ}
    (hreserve : PrimeSpectralReservation (fun i => (labels i : ℕ)) ref cSpeed degree)
    (hsep : PrimeLogSeparation (fun i => (labels i : ℕ)) cLog κ) (hκ : 0 ≤ κ)
    (hcSpeed : 0 < cSpeed)
    (hC : 10 < C) (hCr : (r : ℝ) + 1 ≤ C) (hL : (r : ℝ) + 1 ≤ L) (haCap : 0 < aCap)
    (hQ : 1 ≤ Q) (hA : 16 * ((r : ℝ) + 1) * Q ^ 2 ≤ A)
    (hperiod : ∀ i, (mainRowPeriods (fun j => (labels j : ℕ)) i)⁻¹ ≤ Q ∧
      mainRowPeriods (fun j => (labels j : ℕ)) i ≤ Q)
    (low high : List ℝ → ℝ) :
    ∃ (h H : ℝ) (j : Fin (r * r + 1)),
      let τ := spectralGridCenter r j
      let ℓ := spectralGridHalfWidth r
      0 < h ∧ h < H ∧ 1 / 4 ≤ τ - ℓ ∧ τ + ℓ ≤ 3 / 4 ∧
      ∃ run : PrimeForcingForecast r degree C L aCap H τ ℓ
          (fun a Cp pLimit => PrimeLogSeparation (fun i => (labels i : ℕ)) cLog κ ∧
            PrimeForcingSourceOrbitalReady r low high κ a Cp pLimit),
        run.budget.p ≤ run.budget.a / 8 ∧
        h ≤ run.budget.lowerHeightCap ∧ h ≤ run.budget.μ ∧ h < τ * run.budget.p ∧
        ∃ d : ℕ, 2 ≤ d ∧ d + 1 ≤ r ∧
        ∃ R : PrimeForcingRankNumerics r d κ run.budget.a low high,
          R.profileCost ≤ run.profileCost ∧ run.densityLimit ≤ R.densityLimit ∧
          R.ε < sourceForcingOrbitalCap r κ run.budget.a ∧
          let a := run.budget.a
          let η := a / (100 * (κ + 1))
          let c₀ := η / (100 * (r : ℝ))
          let a₀ := a - η / (4 * (d : ℝ))
          let ν := (d : ℝ) * a - η
          let b := ((d : ℝ) + 1) * a
          ∃ᶠ n : ℕ in atTop,
            ∃ F : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref
              (spectralDyadic n) h H τ ℓ run.budget.μ (h * degree + run.budget.μ) cSpeed,
              F.phaseRank = d ∧ F.ForcingMesh a C run.budget.β ∧
              Nonempty (MainPrimeOrientedRoster labels ref (integerColumnSpace F.columns)
                A Q (spectralDyadic n ^ τ) R.ε R.ε c₀ a₀ ν b R.bands) := by
  have hL₀ : 0 ≤ L := (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1).trans hL
  let p : Fin r → ℕ := fun i => (labels i : ℕ)
  obtain ⟨h, H, j, hh, hhH, hgrid₀, hgrid₁, run, hpA, hhCap, hhμ, hm, hframes⟩ :=
    prime_spectral_forcing_selection_of_source_orbital_ready (show 1 ≤ r by omega) p ref
      hreserve hsep hκ hC hL₀ haCap low high
  let τ := spectralGridCenter r j
  let ℓ := spectralGridHalfWidth r
  have hℓ : 0 < ℓ := spectralGridHalfWidth_pos r
  have hτ : 0 < τ := by
    change 1 / 4 ≤ τ - ℓ at hgrid₀
    linarith only [hgrid₀, hℓ]
  have hspeed : ∀ i, cSpeed ≤ spectralReciprocals p i :=
    spectral_reservation_speed_floor hreserve
  obtain ⟨d, hd, hdr, hrec⟩ := frequently_prime_frame_phase_rank
    (spectralReciprocals p) ref spectralDyadic hframes
  have hd₁ : 1 ≤ d := by omega
  have hdr' : d ≤ r := by omega
  obtain ⟨R, hcost, hp, horb⟩ := run.ready_at_a.2.at_rank hd₁ hdr'
  have hmesh := run.budget.eventually_dyadic_mesh (v := spectralReciprocals p) (ref := ref)
    (c := cSpeed) hτ hh.le hhCap hL
  have hword := R.eventual_dyadic_oriented_main hP labels ref run.budget hr hd₁ hdr' hκ hCr hτ hℓ
    hh.le hhCap hm (run.budget.p_cap.trans hp) hcSpeed hspeed hQ hA hperiod
  refine ⟨h, H, j, hh, hhH, hgrid₀, hgrid₁, run, hpA, hhCap, hhμ, hm,
    d, hd, hdr, R, hcost, hp, horb, ?_⟩
  refine (hrec.and_eventually (hmesh.and hword)).mono ?_
  rintro n ⟨⟨F, hrank⟩, hmesh, hword⟩
  exact ⟨F, hrank, hmesh F, hword F hrank⟩

end Erdos269Proof

end
