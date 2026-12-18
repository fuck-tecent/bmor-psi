import Conjectures.Erdos.P269.Part44
noncomputable section
/- Inlined local module SourceStageFiniteProspectiveBases. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The full prospective physical tube meets the pure lattice in a finite set before clock selection. -/
namespace Erdos269Proof

theorem sourceStage_finite_prospective_bases {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (T P : ℝ) :
    ∃ bases : Finset Γ, ∀ x : Γ,
      |time (x : E)| ≤ T → ‖sourceChamberPhaseCoordinate time direction hdir (x : E)‖ ≤ P →
      x ∈ bases := by
  classical
  let B := Metric.closedBall (0 : E) (T * ‖direction‖ + P)
  obtain ⟨bases, hcover⟩ := sourceRoot_outer_base_clip Γ B Metric.isBounded_closedBall
  refine ⟨bases, fun x ht hp => (hcover x).mpr ?_⟩
  have hx : (x : E) = time (x : E) • direction +
      (sourceChamberPhaseCoordinate time direction hdir (x : E) : E) := by
    change (x : E) = time (x : E) • direction + ((x : E) - time (x : E) • direction)
    abel
  have hb : ‖(x : E)‖ ≤ T * ‖direction‖ + P := by
    conv_lhs => rw [hx]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) hp
  simpa only [B, Metric.mem_closedBall, dist_zero_right] using hb

end Erdos269Proof

end

/- Inlined local module SourceStagePhysicalHeights. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Integral normalized rows give the actual physical inverse, floor and parent width caps. -/
namespace Erdos269Proof

open Matrix Filter
open scoped BigOperators Classical

theorem SourceStageArithmeticGate.normalized_integer_normal {X P : Type*} [Fintype P] {k : ℕ}
    (a : SourceStageArithmeticGate X P k) (D : ℕ) (n : P → ℤ) (logs : P → ℝ) :
    ∃ N : Fin k → ℤ, ∀ j, ((a.normalized D n).gate logs).row (Pi.single j 1) = (N j : ℝ) := by
  cases h : a.normalized D n with
  | rational data =>
    refine ⟨data.row (), fun j => ?_⟩
    simp [SourceStageArithmeticGate.gate, SourceStageRationalLogData.gate, logSourceFunctional_apply,
      logRow, Pi.single_apply, mul_ite]
  | logarithmic data =>
    cases a <;> simp [SourceStageArithmeticGate.normalized] at h

theorem sourceLinearEquiv_inverse_entry_bound {k : ℕ}
    (e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (N : Matrix (Fin k) (Fin k) ℤ)
    {B : ℝ} (hB : 1 ≤ B)
    (hN : ∀ i j, e (Pi.single j 1) i = (N i j : ℝ))
    (hheight : ∀ i j, |e (Pi.single j 1) i| ≤ B) (i j : Fin k) :
    |e.symm (Pi.single i 1) j| ≤ (Nat.factorial k : ℝ) * B ^ k := by
  let A := LinearMap.toMatrix' e.toLinearMap
  have hA : A = N.map (Int.castRingHom ℝ) := by
    ext a b
    change (LinearMap.toMatrix' e.toLinearMap) a b = (N a b : ℝ)
    rw [LinearMap.toMatrix'_apply]
    exact hN a b
  have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.symm_apply_apply x
  have hdet : A.det ≠ 0 := by
    apply Matrix.det_ne_zero_of_left_inverse (B := LinearMap.toMatrix' e.symm.toLinearMap)
    change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_id]
  have hdetN : N.det ≠ 0 := by
    intro hzero
    apply hdet
    rw [hA, ← integer_matrix_det_cast, hzero, Int.cast_zero]
  have hlower : 1 ≤ |A.det| := by
    rw [hA]
    exact integer_matrix_det_abs_lower N hdetN
  have hentries (a b : Fin k) : |A a b| ≤ B := by
    change |LinearMap.toMatrix' e.toLinearMap a b| ≤ B
    rw [LinearMap.toMatrix'_apply]
    exact hheight a b
  have hvec : A *ᵥ e.symm (Pi.single i 1) = Pi.single i 1 := by
    change LinearMap.toMatrix' e.toLinearMap *ᵥ e.symm (Pi.single i 1) = _
    rw [LinearMap.toMatrix'_mulVec]
    exact e.apply_symm_apply _
  have hb (j : Fin k) : |(Pi.single i 1 : Fin k → ℝ) j| ≤ B := by
    by_cases hij : j = i <;> simp [Pi.single_apply, hij, hB, zero_le_one.trans hB]
  simpa only [Fintype.card_fin, div_one] using source_cramer_coordinate_bound A _ _ hvec
    (by norm_num : (0 : ℝ) < 1) hlower hentries hb j

private theorem sourceIntegralRow_apply {k : ℕ} (row : (Fin k → ℝ) →ₗ[ℝ] ℝ) (N z : Fin k → ℤ)
    (hN : ∀ j, row (Pi.single j 1) = (N j : ℝ)) :
    row (integerVectorCast (Fin k) z) = ((∑ j, z j * N j : ℤ) : ℝ) := by
  have hz : integerVectorCast (Fin k) z = ∑ j, (z j : ℝ) • Pi.single j (1 : ℝ) := by
    funext j
    simp [integerVectorCast_apply, Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  rw [hz, map_sum]
  simp only [map_smul, smul_eq_mul, hN, Int.cast_sum, Int.cast_mul]

theorem sourceIntegralRows_short_floor {X : Type*} {k n : ℕ}
    (rows : SourceStageRows X k n) (N : Fin n → Fin k → ℤ)
    (hN : ∀ i j, rows.row i (Pi.single j 1) = (N i j : ℝ))
    (hne : ∀ i, rows.row i ≠ 0)
    {Y η : ℝ} {w : Fin n → ℝ} (hs : SourceStageShort rows Y η w) :
    ∀ i, (1 : ℝ) ≤ w i * Y ^ η := by
  obtain ⟨z,basis,hbasis,hshort⟩ := hs
  intro i
  have hw : ∃ j, rows.row i (basis j) ≠ 0 := by
    by_contra! hzero
    apply hne i
    apply basis.ext
    intro j
    exact hzero j
  obtain ⟨j,hj⟩ := hw
  have hu : rows.row i (basis j) = ((∑ t, z j t * N i t : ℤ) : ℝ) := by
    rw [hbasis]
    exact sourceIntegralRow_apply (rows.row i) (N i) (z j) (hN i)
  have hu0 : (∑ t, z j t * N i t : ℤ) ≠ 0 := by
    intro h
    rw [hu, h, Int.cast_zero] at hj
    exact hj rfl
  have hone : (1 : ℤ) ≤ |(∑ t, z j t * N i t : ℤ)| := by
    have hp := abs_pos.mpr hu0
    omega
  have hcast : (1 : ℝ) ≤ |rows.row i (basis j)| := by rw [hu]; exact_mod_cast hone
  exact hcast.trans (hshort i j)

theorem sourceStageBoxRowRadius_bound {k : ℕ} (row : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (low high : Fin k → ℤ) {B H : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ j, |row (Pi.single j 1)| ≤ B)
    (hlow : ∀ j, |(low j : ℝ)| ≤ H) (hhigh : ∀ j, |(high j : ℝ)| ≤ H) :
    sourceStageBoxRowRadius row low high ≤ (k : ℝ) * B * H := by
  unfold sourceStageBoxRowRadius
  calc
    _ ≤ ∑ _j : Fin k, B * H := Finset.sum_le_sum (fun j _ => by
      apply mul_le_mul (hrow j) _ (by positivity) hB
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact (abs_sub _ _).trans (by linarith only [hlow j, hhigh j]))
    _ = _ := by simp [mul_assoc]

namespace SourceFrozenPolarData

variable {X F P R : Type*} {k : ℕ} [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
theorem polarNormal_inverse_entry_bound (D : SourceFrozenPolarData X F P R k)
    (N : R → Fin k → ℤ) {B : ℝ} (hB : 1 ≤ B)
    (hN : ∀ l j, D.normals l (Pi.single j 1) = (N l j : ℝ))
    (hheight : ∀ l j, |D.normals l (Pi.single j 1)| ≤ B)
    (I : D.Basis) (i j : Fin k) :
    |(D.polarNormal I).symm (Pi.single i 1) j| ≤ (Nat.factorial k : ℝ) * B ^ k := by
  apply sourceLinearEquiv_inverse_entry_bound (D.polarNormal I) (fun l => N (D.basisIndex I l)) hB
  · exact fun l a => hN _ a
  · exact fun l a => hheight _ a

theorem PreclockGrid.integral_floor {D : SourceFrozenPolarData X F P R k} {Y η L envelope : ℝ} {top : ℕ}
    (grid : D.PreclockGrid Y η L envelope top) (hY : 1 ≤ Y) (hL : 0 ≤ L)
    (N : R → Fin k → ℤ) (hN : ∀ l j, D.normals l (Pi.single j 1) = (N l j : ℝ))
    (I : D.Basis) (t : Fin k → ℕ) (hs : grid.short I t) :
    ∀ j, Y ^ (-L) ≤ grid.width (t j) * Y ^ η := by
  have hne (i : Fin k) : (D.polarRows I (fun _ _ => ∅)).row i ≠ 0 := by
    intro hz
    have he := congrFun ((D.polarNormal I).apply_symm_apply (Pi.single i (1 : ℝ))) i
    rw [D.polarNormal_apply I (fun _ _ => ∅), hz, LinearMap.zero_apply, Pi.single_eq_same] at he
    exact zero_ne_one he
  have hfit := sourceIntegralRows_short_floor (D.polarRows I (fun _ _ => ∅))
    (fun i => N (D.basisIndex I i)) (fun i j => hN _ j) hne hs
  intro i
  have hfloor : Y ^ (-L) ≤ (1 : ℝ) := by simpa only [Real.rpow_zero] using
    (Real.rpow_le_rpow_of_exponent_le hY (show -L ≤ 0 by linarith))
  exact hfloor.trans (hfit i)

theorem rowRadius_bound (D : SourceFrozenPolarData X F P R k)
    {B H : ℝ} (hB : 0 ≤ B) (hrow : ∀ l j, |D.normals l (Pi.single j 1)| ≤ B)
    (hlow : ∀ j, |(D.low j : ℝ)| ≤ H) (hhigh : ∀ j, |(D.high j : ℝ)| ≤ H) (I : D.Basis) (j : Fin k) :
    D.rowRadius I j ≤ (k : ℝ) * B * ((D.amplifier : ℝ) * H) := by
  apply sourceStageBoxRowRadius_bound _ _ _ hB (hrow _)
  · intro i
    simp only [lowScaled, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D.amplifier)]
    exact mul_le_mul_of_nonneg_left (hlow i) (Nat.cast_nonneg _)
  · intro i
    simp only [highScaled, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) D.amplifier)]
    exact mul_le_mul_of_nonneg_left (hhigh i) (Nat.cast_nonneg _)

theorem forecast_preclock_grid_of_parent_height (D : SourceFrozenPolarData X F P R k)
    {Y η L F A ε envelope : ℝ} (hY : 1 ≤ Y) (hη : 0 < η)
    (hkr : (k : ℝ) ≤ Y ^ ε) (henv : 0 ≤ envelope)
    (hrow : ∀ l j, |D.normals l (Pi.single j 1)| ≤ Y ^ F)
    (hlow : ∀ j, |(D.low j : ℝ)| ≤ Y ^ F) (hhigh : ∀ j, |(D.high j : ℝ)| ≤ Y ^ F)
    (hamp : envelope * (D.amplifier : ℝ) ≤ Y ^ A) :
    Nonempty (D.PreclockGrid Y η L envelope (sourceForcingWidthBands L (2 * F + A + ε) η)) := by
  apply D.forecast_preclock_grid hY hη
  intro I j
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hF : 0 ≤ Y ^ F := Real.rpow_nonneg hYp.le _
  have hbound := mul_le_mul_of_nonneg_left (D.rowRadius_bound hF hrow hlow hhigh I j) henv
  calc
    _ ≤ ((k : ℝ) * (envelope * (D.amplifier : ℝ))) * (Y ^ F * Y ^ F) := by
      convert hbound using 1
      ring
    _ ≤ (Y ^ ε * Y ^ A) * (Y ^ F * Y ^ F) := mul_le_mul_of_nonneg_right
      (mul_le_mul hkr hamp (mul_nonneg henv (Nat.cast_nonneg _)) (Real.rpow_nonneg hYp.le _)) (by positivity)
    _ = Y ^ (2 * F + A + ε) := by
      rw [← Real.rpow_add hYp, ← Real.rpow_add hYp, ← Real.rpow_add hYp]
      congr 1
      ring

end SourceFrozenPolarData






end Erdos269Proof
end

/- Inlined local module SourceStagePreclockPowers. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The current width grid uses only the incoming coordinate height and the reserved label cap. -/
namespace Erdos269Proof

theorem SourceFrozenPolarData.rowRadius_scaled_power
    {X F P R : Type*} {k : ℕ} [AddCommGroup F] [Module ℝ F]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
    (D : SourceFrozenPolarData X F P R k) {Y F₀ A ε envelope : ℝ} (hY : 1 ≤ Y)
    (hkr : (k : ℝ) ≤ Y ^ ε) (henv : 0 ≤ envelope)
    (hrow : ∀ l j, |D.normals l (Pi.single j 1)| ≤ Y ^ F₀)
    (hlow : ∀ j, |(D.low j : ℝ)| ≤ Y ^ F₀) (hhigh : ∀ j, |(D.high j : ℝ)| ≤ Y ^ F₀)
    (hamp : envelope * (D.amplifier : ℝ) ≤ Y ^ A) (I : D.Basis) (j : Fin k) :
    envelope * D.rowRadius I j ≤ Y ^ (2 * F₀ + A + ε) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hF : 0 ≤ Y ^ F₀ := Real.rpow_nonneg hYp.le _
  have hbound := mul_le_mul_of_nonneg_left (D.rowRadius_bound hF hrow hlow hhigh I j) henv
  calc
    _ ≤ ((k : ℝ) * (envelope * (D.amplifier : ℝ))) * (Y ^ F₀ * Y ^ F₀) := by
      convert hbound using 1
      ring
    _ ≤ (Y ^ ε * Y ^ A) * (Y ^ F₀ * Y ^ F₀) := mul_le_mul_of_nonneg_right
      (mul_le_mul hkr hamp (mul_nonneg henv (Nat.cast_nonneg _)) (Real.rpow_nonneg hYp.le _)) (by positivity)
    _ = Y ^ (2 * F₀ + A + ε) := by
      rw [← Real.rpow_add hYp, ← Real.rpow_add hYp, ← Real.rpow_add hYp]
      congr 1
      ring

theorem PrimeForcingRankNumerics.planned_amplifier_envelope {r d : ℕ} {κ a : ℝ}
    {low high : List ℝ → ℝ} (R : PrimeForcingRankNumerics r d κ a low high)
    {p η Y : ℝ} (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit)
    (pre post : List ℝ) (hstage : R.stages = pre ++ η :: post)
    (hY : 1 ≤ Y) (htwo : 2 ≤ Y ^ η) (amplifier : ℕ) :
    let B := sourceForcingCapacity r R.bands low high
    let cost := fun pre => (B pre).stageCost r
    let suffix := adaptiveScheduleCost cost (pre ++ [η]) post
    (amplifier : ℝ) ≤ (⌈Y ^ ((B pre).radiusCost r * η)⌉ : ℤ) →
    Y ^ (suffix + p) * (amplifier : ℝ) ≤ Y ^ (2 : ℝ) := by
  intro B cost suffix hAmp
  obtain ⟨hη, hs₀, _, _, hsmall, _, _⟩ := R.stopped_label_exponents hp₀ hp pre post hstage
  have hYp := zero_lt_one.trans_le hY
  have hε : R.ε < 1 := by
    obtain ⟨_, _, _, _, _, ha, _, _, _, _, hε, _⟩ := R.main
    exact hε.trans ha
  have hR : 0 ≤ (B pre).radiusCost r := by unfold SourceForcingPrefixCapacity.radiusCost; positivity
  have hcost : (B pre).radiusCost r + 1 ≤ cost pre := by
    dsimp only [cost]
    unfold SourceForcingPrefixCapacity.stageCost
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hprefix : 0 ≤ adaptiveScheduleCost cost [] pre := by
    have hP (history l : List ℝ) (hL : ∀ x ∈ l, 0 ≤ x) : 0 ≤ adaptiveScheduleCost cost history l := by
      induction l generalizing history with
      | nil => simp [adaptiveScheduleCost]
      | cons x tail ih =>
        exact add_nonneg (mul_nonneg (zero_le_one.trans ((B history).stageCost_one_le r))
          (hL x List.mem_cons_self)) (ih _ (fun y hy => hL y (List.mem_cons_of_mem x hy)))
    apply hP
    intro x hx
    apply (R.precision_pos x ?_).le
    rw [hstage]
    exact List.mem_append.mpr (Or.inl hx)
  have hbudget : adaptiveScheduleCost cost [] pre + (cost pre * η + suffix) < R.ε / 4 := by
    have hB := R.source.2.1
    rw [hstage, adaptiveScheduleCost_append, List.nil_append, adaptiveScheduleCost] at hB
    exact hB
  have hηCost : η ≤ cost pre * η := by
    exact le_mul_of_one_le_left hη.le ((B pre).stageCost_one_le r)
  have hsum : suffix + p + ((B pre).radiusCost r + 1) * η ≤ 2 := by
    have hRcost := mul_le_mul_of_nonneg_right hcost hη.le
    linarith only [hsmall, hs₀, hbudget, hprefix, hε, hηCost, hRcost]
  have hOne : 1 ≤ Y ^ ((B pre).radiusCost r * η) := Real.one_le_rpow hY (mul_nonneg hR hη.le)
  have hCeil := (Int.ceil_lt_add_one (Y ^ ((B pre).radiusCost r * η))).le
  have hA : (amplifier : ℝ) ≤ Y ^ (((B pre).radiusCost r + 1) * η) := by
    calc
      _ ≤ 2 * Y ^ ((B pre).radiusCost r * η) := by linarith only [hAmp, hCeil, hOne]
      _ ≤ Y ^ η * Y ^ ((B pre).radiusCost r * η) :=
        mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hYp.le _)
      _ = _ := by rw [← Real.rpow_add hYp]; congr 1; ring
  calc
    _ ≤ Y ^ (suffix + p) * Y ^ (((B pre).radiusCost r + 1) * η) :=
      mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hYp.le _)
    _ ≤ _ := by
      rw [← Real.rpow_add hYp]
      exact Real.rpow_le_rpow_of_exponent_le hY hsum

end Erdos269Proof

end

/- Inlined local module SourceStageLivePointwiseChoice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! Choose all active charts' actual clocks and certified corners at a fixed scale. -/
namespace Erdos269Proof

open scoped BigOperators

noncomputable def sourceStageLiveWidthTop (F η : ℝ) := sourceForcingWidthBands 0 (2 * F + 3) η

def sourceStageLiveScaleCap (M : ℕ) (later : ℤ × ℤ) : ℤ := 2 * (M : ℤ) * later.1

def sourceStageLiveBeforeCap (M U : ℕ) (later : ℤ × ℤ) : ℤ := (U : ℤ) + 2 * (M : ℤ) * later.2

def sourceStageLiveOwnCap (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds) : ℤ :=
  sourceStageLiveBeforeCap M U later + sourceStageLiveScaleCap M later * ((f.slots : ℤ) * f.step)

noncomputable def sourceStageLiveBoxCap (Y F : ℝ) (f : SourceStageStepBounds) : ℤ :=
  ⌈(f.amp : ℝ) * Y ^ F⌉

noncomputable def sourceStageLiveReindexCap (r : ℕ) (Y F : ℝ) (f : SourceStageStepBounds) : ℤ :=
  ⌈(r : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) * (Y ^ F * (f.step : ℝ) + Y ^ (2 * F + 3))⌉

noncomputable def sourceStageLiveLeafBox (r : ℕ) (Y F : ℝ) (f : SourceStageStepBounds) : ℤ :=
  sourceStageLiveBoxCap Y F f + (f.slots : ℤ) * sourceStageLiveReindexCap r Y F f

private theorem sourceStage_live_width_contraction_cap {Y F η : ℝ} (hY : 1 ≤ Y) (hF : 0 ≤ F)
    (hη : 0 < η) {b : ℕ} (hb : b ≤ sourceStageLiveWidthTop F η) :
    sourceStageWidth Y η (-0 - 2 * η) b * Y ^ (-2 * η) ≤ Y ^ (2 * F + 3) := by
  have htop := sourceForcingWidthBands_overshoot (L := 0) (W := 2 * F + 3) hη (by norm_num)
    (by positivity)
  have hb' : (b : ℝ) ≤ (sourceForcingWidthBands 0 (2 * F + 3) η : ℝ) := by exact_mod_cast hb
  rw [sourceStageWidth, ← Real.rpow_add (zero_lt_one.trans_le hY)]
  apply Real.rpow_le_rpow_of_exponent_le hY
  linarith only [mul_le_mul_of_nonneg_left hb' hη.le, htop, hη]

section Choice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
  (old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W))
  [DecidableEq (SourceStageLiveOccurrence old)]
  (data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))

noncomputable abbrev sourceStageLiveSeed :=
  sourceStageLivePolarData time direction hdir data 1 (fun _ => 0) (fun _ => 0)

structure SourceStageLivePointwiseChoice (period : Fin r → ℝ) (Y η F s T P : ℝ)
    (budget : SourceForcingPrefixCapacity) (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds) where
  chamber : SourceStageCommonChamber
    (sourceStageLiveGuards old (sourceStageLiveSeed time direction hdir old data))
    T P (sourceStageLiveOwnCap M U later f : ℝ) (sourceStageLiveScaleCap M later : ℝ) (Y ^ η)
  shift : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → ℝ
  height : ∀ e : SourceStageLiveOccurrence old, (Fin e.rank → ℝ) →L[ℝ] ℝ
  grid : ∀ e, (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height e).PreclockGrid
    Y η 0 (Y ^ s) (sourceStageLiveWidthTop F η)
  schedule : SourceStageVectorSchedule SourceStageLiveOccurrence.row period
    (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height)
    (fun e => (data e).period) Y η 0 s (sourceStageLiveWidthTop F η) grid
  outer_subset : chamber.tube (fun x : witnessIntegerLattice W => time x)
    (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x) ⊆ old.outer
  radius_loss : (2048 * (sourceStageLiveOwnCap M U later f : ℝ) * Y ^ η) ^
    (sourceStageLiveGuards old (sourceStageLiveSeed time direction hdir old data)).card ≤
      Y ^ (budget.radiusCost r * η)
  amplifier_bounds : 0 < (chamber.amplifier : ℤ) ∧ (chamber.amplifier : ℤ) ≤ f.amp
  rank_bound : ∀ e : SourceStageLiveOccurrence old, e.rank ≤ r
  row_bound : ∀ e : SourceStageLiveOccurrence old, e.chart.gates.length ≤ budget.rows
  later_nonneg : 0 ≤ later.1
  slots_planned : f.slots = budget.slots r (sourceStageLiveWidthTop F η)
  slots_bound : (sourceStageLiveVectorSlots old
    (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height) (sourceStageLiveWidthTop F η)).card
      ≤ f.slots
  clock_bounds : ∀ a i, -f.step ≤ schedule.clock a i ∧ schedule.clock a i < 0
  box_bounds : ∀ e, ∀ S ⊆ sourceStageLiveVectorSlots old
      (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height) (sourceStageLiveWidthTop F η), ∀ j,
    -(sourceStageLiveLeafBox r Y F f) ≤
      (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height e).lowScaled j -
        sourceStageOffset (schedule.reindex e) S j ∧
      (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height e).highScaled j -
        sourceStageOffset (schedule.reindex e) S j ≤ sourceStageLiveLeafBox r Y F f
  floor : ∀ e I t, (grid e).short I t → ∀ i, Y ^ (-(0 : ℝ)) ≤ (grid e).width (t i) * Y ^ η
  label_allowed : ∀ h m, sourceStageForecastLabelAt M U later.1 later.2 h m → 0 ≤ m ∧ (m : ℝ) ≤ Y ^ s
  corner : ∀ e, ∀ S ⊆ sourceStageLiveVectorSlots old
      (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height) (sourceStageLiveWidthTop F η),
    ∀ x h m,
    sourceStageForecastDomain
      (chamber.tube (fun x : witnessIntegerLattice W => time x)
        (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x))
      M U later.1 later.2 x h m →
    chamber.survives (fun x : witnessIntegerLattice W => time x)
      (fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir x) x m →
    (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height e).Corner
      (sourceStageLiveVectorSlots old
        (sourceStageLivePolarData time direction hdir data chamber.amplifier shift height) (sourceStageLiveWidthTop F η))
      (fun a => schedule.clock a e.row) (schedule.reindex e) S x h m

theorem sourceStage_choose_live_pointwise
    (period : Fin r → ℝ) (hperiod : ∀ i, 0 < period i)
    (budget : SourceForcingPrefixCapacity) (Y η F s p T P : ℝ)
    (hY : 1 < Y) (hη : 0 < η) (hF : 0 ≤ F) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hsmall : s + p ≤ η) (hlarge : 2048 ≤ Y ^ η) (hrY : (r : ℝ) ≤ Y)
    (hT : 0 < T) (hP : 0 < P)
    (htube : {x : witnessIntegerLattice W | |time x| ≤ T ∧
      ‖sourceChamberPhaseCoordinate time direction hdir x‖ ≤ P} ⊆ old.outer)
    (M U : ℕ) (hM : 1 ≤ M) (hU : 1 ≤ U) (hMY : (2 * M : ℝ) ≤ Y ^ p) (hUY : (U : ℝ) ≤ Y ^ p)
    (later : ℤ × ℤ) (hA : 1 ≤ later.1) (hH : 0 ≤ later.2)
    (hLater : ((later.1 + later.2 : ℤ) : ℝ) ≤ Y ^ s)
    (hslotsPower : (budget.slots r (sourceStageLiveWidthTop F η) : ℝ) ≤ Y ^ η)
    (hAmpPower : Y ^ (s + p) *
      ((budget.plannedStep r (sourceStageLiveWidthTop F η) Y η hY.le hη.le).amp : ℝ) ≤ Y ^ (2 : ℝ))
    (returns : SourceStageGridReturns period Y η (s + p))
    (hClockCap : ∀ e : SourceStageLiveOccurrence old, ∀ i,
      (period e.row * (((data e).period : ℝ) ^ r * Y ^ ((5 * (r : ℝ) + 1) * η)) + Y ^ (-η)) / period i ≤
        (⌊Y ^ ((6 * (r : ℝ) + 1) * η)⌋ : ℤ))
    (hcount : (∑ i : Fin r, (old.roster i).length) ≤ budget.occurrences)
    (hrank : ∀ e : SourceStageLiveOccurrence old, 0 < e.rank ∧ e.rank ≤ r)
    (hrows : ∀ e : SourceStageLiveOccurrence old, e.chart.gates.length ≤ budget.rows)
    (axes : ∀ e, SourceStageCapAxes e.chart (data e).low (data e).high)
    (normals : ∀ e : SourceStageLiveOccurrence old, Fin e.chart.gates.length → Fin e.rank → ℤ)
    (hNormals : ∀ e j i, (sourceStageLiveSeed time direction hdir old data e).normals j (Pi.single i 1) =
      (normals e j i : ℝ))
    (hRowHeight : ∀ e j i, |(sourceStageLiveSeed time direction hdir old data e).normals j (Pi.single i 1)| ≤ Y ^ F)
    (hOwnHeight : ∀ (e : SourceStageLiveOccurrence old) (j : Fin e.chart.gates.length),
      |(e.chart.gates.get j).own| ≤ Y ^ F)
    (hLow : ∀ e i, |((data e).low i : ℝ)| ≤ Y ^ F)
    (hHigh : ∀ e i, |((data e).high i : ℝ)| ≤ Y ^ F) :
    Nonempty (SourceStageLivePointwiseChoice time direction hdir old data period Y η F (s + p) T P budget M U later
      (budget.plannedStep r (sourceStageLiveWidthTop F η) Y η hY.le hη.le)) := by
  classical
  letI := SourceStageLiveOccurrence.fintype old
  let top := sourceStageLiveWidthTop F η
  let f := budget.plannedStep r top Y η hY.le hη.le
  let own := sourceStageLiveOwnCap M U later f
  let scale := sourceStageLiveScaleCap M later
  let box := sourceStageLiveBoxCap Y F f
  let reindex := sourceStageLiveReindexCap r Y F f
  let point := scale * (box + 2 * (f.slots : ℤ) * reindex)
  let seed := sourceStageLiveSeed time direction hdir old data
  let guards := sourceStageLiveGuards old seed
  let phase := fun x : witnessIntegerLattice W => sourceChamberPhaseCoordinate time direction hdir (x : W)
  let t := fun x : witnessIntegerLattice W => time (x : W)
  have hguard : guards.card ≤ budget.guards := by
    refine (sourceStage_live_guard_count old seed budget.occurrences budget.rows hcount
      (fun e => by simpa only [Fintype.card_fin] using hrows e)).trans ?_
    apply Nat.mul_le_mul_left
    unfold SourceForcingPrefixCapacity.bases
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (budget.rows) (2 ^ budget.rows)]
    omega
  obtain ⟨hV, hE, hEcap, hAmpV, hLoss⟩ := budget.plannedStep_guard_parameters r top hY.le hη.le hp hs hsmall hlarge
    hM hU hMY hUY later hA hH hLater hslotsPower hguard
  have hOwnCast : (own : ℝ) = (U : ℝ) + 2 * M * ((later.2 : ℝ) + (later.1 : ℝ) * f.slots * f.step) := by
    simp only [own, sourceStageLiveOwnCap, sourceStageLiveBeforeCap, sourceStageLiveScaleCap, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    ring
  have hV' : 1 ≤ (own : ℝ) := hOwnCast.symm ▸ hV
  have hE' : 1 ≤ (scale : ℝ) := by
    simpa only [scale, sourceStageLiveScaleCap, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using hE
  have hEcap' : (scale : ℝ) ≤ Y ^ (s + p) := by
    simpa only [scale, sourceStageLiveScaleCap, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using hEcap
  have hAmpV' : (129 * (scale : ℝ) * (own : ℝ)) ^ guards.card ≤ (f.amp : ℝ) := by
    rw [hOwnCast]
    simpa only [scale, sourceStageLiveScaleCap, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] using hAmpV
  have hYpos : 0 < Y := zero_lt_one.trans hY
  have hK : 1 ≤ Y ^ η := Real.one_le_rpow hY.le hη.le
  have hFone : 1 ≤ Y ^ F := Real.one_le_rpow hY.le hF
  have hSuffix : 1 ≤ Y ^ (s + p) := Real.one_le_rpow hY.le (add_nonneg hs hp)
  obtain ⟨bases, hbase⟩ := sourceStage_finite_prospective_bases (witnessIntegerLattice W) time direction hdir T P
  have hpick (e : SourceStageLiveOccurrence old) :
      Nonempty (SourceStageProspectivePerturbation (seed e).normals (seed e).tag (seed e).cornerRhs bases
        (fun z j => (z j : ℝ)) own (f.amp * scale) point) :=
    (data e).choose_prospective_corner_perturbation time direction hdir (axes e) (hrank e).1 bases own
      (f.amp * scale) point
  let cert := fun e => Classical.choice (hpick e)
  let shift := fun e j => ((cert e).perturb j : ℝ)
  let height := fun e => (cert e).height
  let D := fun amp => sourceStageLivePolarData time direction hdir data amp shift height
  have hWidth (amp : ℕ) (ha : (amp : ℝ) ≤ (129 * (scale : ℝ) * (own : ℝ)) ^ guards.card)
      (e : SourceStageLiveOccurrence old) (I : (D amp e).Basis) (j : Fin e.rank) :
      Y ^ (s + p) * (D amp e).rowRadius I j ≤ Y ^ (2 * F + 3) := by
    have hk : (e.rank : ℝ) ≤ Y ^ (1 : ℝ) := by
      simpa only [Real.rpow_one] using (show (e.rank : ℝ) ≤ (r : ℝ) by exact_mod_cast (hrank e).2).trans hrY
    have hAmp := (mul_le_mul_of_nonneg_left (ha.trans hAmpV') (Real.rpow_nonneg hYpos.le _)).trans hAmpPower
    convert (D amp e).rowRadius_scaled_power (F₀ := F) (A := 2) (ε := 1) hY.le hk
      (Real.rpow_nonneg hYpos.le _) (hRowHeight e) (hLow e) (hHigh e) hAmp I j using 2 <;> ring
  obtain ⟨chamber, grid, schedule, hOuter, hAmp, hGuards, hClock⟩ :=
    sourceStage_choose_live_schedule old period hperiod t phase D (fun e => (data e).period)
      (fun e => (data e).positive_period) (fun e => (hrank e).2)
      (L := 0) (W := 2 * F + 3) hY hη returns hT hP hV' hE' hK htube
      (fun _ _ => rfl) (fun _ => rfl) (fun amp _ ha => hWidth amp ha) f.amp f.step hAmpV' hClockCap
  let A := chamber.amplifier
  let slots := sourceStageLiveVectorSlots old (D A) top
  have hSlot : slots.card ≤ f.slots := by
    simpa only [slots, f, SourceForcingPrefixCapacity.plannedStep, SourceForcingPrefixCapacity.slots,
      SourceForcingPrefixCapacity.bases, mul_assoc] using
        (sourceStage_vector_slots_card (D A) top budget.rows r
          (fun e => by simpa only [Fintype.card_fin] using hrows e) (fun e => (hrank e).2)).trans
        (Nat.mul_le_mul_right _ ((SourceStageLiveOccurrence.card_le old).trans hcount))
  have hClocks (a : SourceStageVectorSlot (D A) top) (i : Fin r) :
      -f.step ≤ schedule.clock a i ∧ schedule.clock a i < 0 :=
    hClock a (Finset.mem_univ _) i
  have hBoxNonneg : 0 ≤ box := Int.ceil_nonneg
    (mul_nonneg (by exact_mod_cast f.amp_pos.le) (Real.rpow_nonneg hYpos.le _))
  have hStepNonneg : (0 : ℝ) ≤ f.step := by exact_mod_cast f.step_nonneg
  have hReindexNonneg : 0 ≤ reindex := Int.ceil_nonneg (by
    have hYF : 0 ≤ Y ^ F := Real.rpow_nonneg hYpos.le _
    positivity)
  have hLocal (a : SourceStageVectorSlot (D A) top) (j : Fin a.1.rank) :
      |(schedule.localReindex a j : ℝ)| ≤ (reindex : ℝ) := by
    let inv := (r.factorial : ℝ) * (Y ^ F) ^ r
    let w := Y ^ (2 * F + 3)
    have hinv (i j : Fin a.1.rank) :
        |((D A a.1).polarNormal a.2.1).symm (Pi.single i 1) j| ≤ inv := by
      apply ((D A a.1).polarNormal_inverse_entry_bound (normals a.1) hFone
        (hNormals a.1) (hRowHeight a.1) a.2.1 i j).trans
      exact mul_le_mul
        (by exact_mod_cast Nat.factorial_le (hrank a.1).2)
        (pow_le_pow_right₀ hFone (hrank a.1).2) (by positivity) (by positivity)
    have hClockAbs : |(schedule.clock a a.1.row : ℝ)| ≤ (f.step : ℝ) := by
      have hc := hClocks a a.1.row
      rw [abs_of_nonpos (by exact_mod_cast hc.2.le)]
      exact_mod_cast (neg_le.mp hc.1)
    have hw (i : Fin a.1.rank) : (grid a.1).width (a.2.2 i).val * Y ^ (-2 * η) ≤ w :=
      sourceStage_live_width_contraction_cap hY.le hF hη (Nat.le_of_lt_succ (a.2.2 i).isLt)
    have hr : (a.1.rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast (hrank a.1).2
    have h := schedule.local_reindex_bound a hSuffix (f.step : ℝ) (Y ^ F) w inv
      hStepNonneg (Real.rpow_nonneg hYpos.le _) (by positivity) (by positivity)
      hClockAbs (fun i => hOwnHeight a.1 _) hw hinv j
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity))
      (by positivity)).trans ?_)
    exact Int.le_ceil _
  have hReindex (e : SourceStageLiveOccurrence old) (a : SourceStageVectorSlot (D A) top) (i : Fin e.rank) :
      |schedule.reindex e a i| ≤ reindex := by
    exact_mod_cast schedule.reindex_coordinate_cap (reindex : ℝ) (by exact_mod_cast hReindexNonneg) hLocal e a i
  have hBox (e : SourceStageLiveOccurrence old) (i : Fin e.rank) :
      -box ≤ (A : ℤ) * (data e).low i ∧ (A : ℤ) * (data e).high i ≤ box := by
    have hAmp' : (A : ℝ) ≤ (f.amp : ℝ) := by exact_mod_cast hAmp.2
    have hcoord (z : ℤ) (hz : |(z : ℝ)| ≤ Y ^ F) : |(A : ℤ) * z| ≤ box := by
      have h : |(A : ℝ) * (z : ℝ)| ≤ (box : ℝ) := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact (mul_le_mul hAmp' hz (abs_nonneg _) (by exact_mod_cast f.amp_pos.le)).trans (Int.le_ceil _)
      exact_mod_cast h
    exact ⟨(abs_le.mp (hcoord _ (hLow e i))).1, (abs_le.mp (hcoord _ (hHigh e i))).2⟩
  have hSlotsInt : (slots.card : ℤ) ≤ f.slots := by exact_mod_cast hSlot
  refine ⟨⟨chamber, shift, height, grid, schedule, hOuter, ?_, hAmp, (fun e => (hrank e).2), hrows,
    zero_le_one.trans hA, rfl, hSlot, hClocks, ?_, ?_, ?_, ?_⟩⟩
  · change (2048 * (own : ℝ) * Y ^ η) ^ guards.card ≤ _
    rw [hOwnCast]
    exact hLoss
  · intro e S hS i
    have h := sourceStage_translated_box_cap slots (schedule.reindex e) (D A e).lowScaled (D A e).highScaled
      box reindex hReindexNonneg (hBox e) (fun a _ i => hReindex e a i) S hS i
    have hbig : box + (slots.card : ℤ) * reindex ≤ sourceStageLiveLeafBox r Y F f :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_right hSlotsInt hReindexNonneg)
    exact ⟨(neg_le_neg hbig).trans h.1, h.2.trans hbig⟩
  · intro e I t hs
    exact (grid e).integral_floor hY.le le_rfl (normals e) (hNormals e) I t hs
  · intro h m hlabel
    have h := sourceStageForecastDomain_bounds (zero_lt_one.trans_le hM) hlabel
    exact ⟨h.2.2.1.le, (show (m : ℝ) ≤ (scale : ℝ) by exact_mod_cast h.2.2.2).trans hEcap'⟩
  · intro e S hS x h m hd hg
    let good : SourceStageDomain (witnessIntegerLattice W) := fun x h m =>
      sourceStageForecastDomain (chamber.tube t phase) M U later.1 later.2 x h m ∧ chamber.survives t phase x m
    have hCapOwn : sourceStageLiveBeforeCap M U later + scale * ((slots.card : ℤ) * f.step) ≤ own :=
      (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSlotsInt f.step_nonneg)
        (by exact_mod_cast (zero_le_one.trans hE')))
    have hCapPoint : scale * (box + 2 * (slots.card : ℤ) * reindex) ≤ point := by
      apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast (zero_le_one.trans hE'))
      exact add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSlotsInt (by norm_num)) hReindexNonneg)
    have hScaleCap : (A : ℤ) * scale ≤ f.amp * scale :=
      mul_le_mul_of_nonneg_right hAmp.2 (by exact_mod_cast (zero_le_one.trans hE'))
    have hCorner := (data e).corner_of_prospective_perturbation time direction hdir (axes e) chamber hV' hE'
      (hGuards e).2 bases own (f.amp * scale) point (cert e) slots (fun a => schedule.clock a e.row)
      (schedule.reindex e) f.step (sourceStageLiveBeforeCap M U later) scale box reindex
      f.step_nonneg hBoxNonneg hReindexNonneg (fun a _ => ⟨(hClocks a e.row).1, (hClocks a e.row).2.le⟩)
      (fun a _ i => hReindex e a i) (hBox e) hCapOwn hScaleCap hCapPoint le_rfl le_rfl good (fun _ => True)
      (fun x h m hx _ => by
        obtain ⟨bounds, hm, hm'⟩ := sourceStage_forecast_before_corner_bounds (zero_lt_one.trans_le hM) hx.1
        have ht := chamber.tube_subset t phase hx.1.1
        exact ⟨hbase x ht.1 ht.2, hx.1.1, hx.2, bounds, hm, hm'⟩)
    exact hCorner S hS x h m ⟨hd, hg⟩ trivial

end Choice

end Erdos269Proof

end

/- Inlined local module SourceStageSuffixLabelsFromPlan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The complete forecast covers every reached suffix and the end of the word. -/
namespace Erdos269Proof

def sourceStageStepAt (forecast : List SourceStageStepBounds) (i : ℕ) : SourceStageStepBounds :=
  if hi : i < forecast.length then forecast[i] else ⟨1, 0, 0, zero_lt_one, le_rfl⟩

theorem sourceStageStepAt_lt (forecast : List SourceStageStepBounds) {i : ℕ}
    (hi : i < forecast.length) : sourceStageStepAt forecast i = forecast[i] := by
  simp [sourceStageStepAt, hi]

theorem sourceStage_suffix_caps_step_all (forecast : List SourceStageStepBounds) (i : ℕ) :
    let f := sourceStageStepAt forecast i
    let old := sourceStageSuffixCaps (forecast.drop i)
    let next := sourceStageSuffixCaps (forecast.drop (i + 1))
    f.amp * next.1 = old.1 ∧ next.2 + next.1 * ((f.slots : ℤ) * f.step) = old.2 := by
  by_cases hi : i < forecast.length
  · simpa only [sourceStageStepAt_lt forecast hi] using sourceStage_suffix_caps_step forecast hi
  · have hi₀ : forecast.length ≤ i := le_of_not_gt hi
    have hi₁ : forecast.length ≤ i + 1 := hi₀.trans (Nat.le_succ _)
    simp only [sourceStageStepAt, dite_eq_right hi, List.drop_eq_nil_of_le hi₀, List.drop_eq_nil_of_le hi₁,
      sourceStageSuffixCaps, Nat.cast_zero, mul_zero, mul_one, add_zero, and_self]

theorem sourceStage_actual_suffix_within_plan {ι : Type*} (forecast : List SourceStageStepBounds)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → ℤ) (amp : ℕ → ℤ)
    (hAmp : ∀ i, 0 < amp i ∧ amp i ≤ (sourceStageStepAt forecast i).amp)
    (hSlots : ∀ i, (slots i).card ≤ (sourceStageStepAt forecast i).slots)
    (hStep : ∀ i j, j ∈ slots i → -(sourceStageStepAt forecast i).step ≤ clock i j ∧ clock i j ≤ 0) :
    ∀ depth i (L : SourceStageLongLabel), L ∈ sourceStageActualSuffixLabels slots clock amp depth i →
      L.bounded (sourceStageSuffixCaps (forecast.drop i)).1 (sourceStageSuffixCaps (forecast.drop i)).2 := by
  let C := fun i => sourceStageSuffixCaps (forecast.drop i)
  let f := fun i => sourceStageStepAt forecast i
  have hpos (i : ℕ) : 1 ≤ (C i).1 ∧ 0 ≤ (C i).2 := sourceStage_suffix_caps_pos _
  have hAmpCap (i : ℕ) : amp i * (C (i + 1)).1 ≤ (C i).1 := by
    rw [← (sourceStage_suffix_caps_step_all forecast i).1]
    exact mul_le_mul_of_nonneg_right (hAmp i).2 (zero_le_one.trans (hpos (i + 1)).1)
  have hShiftCap (i : ℕ) : (C (i + 1)).2 + (C (i + 1)).1 * ((slots i).card : ℤ) * (f i).step ≤ (C i).2 := by
    rw [← (sourceStage_suffix_caps_step_all forecast i).2, mul_assoc]
    have hcast : ((slots i).card : ℤ) ≤ (f i).slots := by exact_mod_cast hSlots i
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcast (f i).step_nonneg) (zero_le_one.trans (hpos (i + 1)).1))
  intro depth i L hL
  exact sourceStage_actual_suffix_labels_bounded slots clock amp (fun j => (C j).1) (fun j => (C j).2)
    (fun j => (f j).step) hpos (fun j => (hAmp j).1) hStep (fun j => (f j).step_nonneg)
    hAmpCap hShiftCap depth i hL

end Erdos269Proof

end

/- Inlined local module SourceStageForwardPlannedInputs. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Each planned physical stage can consume the fixed forward profile at its literal initial segment. -/
namespace Erdos269Proof

open Filter

structure SourceStagePlannedForwardBounds (r : ℕ) (Y F η p T nextF : ℝ)
    (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds) : Prop where
  one_le : 1 ≤ T
  incoming : Y ^ F ≤ T
  leafBox : |(sourceStageLiveLeafBox r Y F f : ℝ)| ≤ T
  endpoints : max (Y ^ F) ((f.amp : ℝ) * Y ^ F + (f.slots : ℝ) *
    (Y ^ F * (f.step : ℝ) + (r : ℝ) * Y ^ F * (sourceStageLiveReindexCap r Y F f : ℝ))) ≤ T
  own : (U : ℝ) + 2 * (M : ℝ) * (later.2 : ℝ) ≤ T
  scale : 2 * (M : ℝ) * (later.1 : ℝ) ≤ T
  trainingIndex : ∀ dim ≤ r, sourceStageIndexCap dim (Y ^ p) ≤ T
  fit : ∀ k ≤ r,
    let CQ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) *
      ((k : ℝ) * (Y ^ F * Y ^ (2 * η)))
    0 ≤ CQ ∧ CQ ≤ T ∧
      (∀ q ≤ r, integerMatrixRepresentativeBound k q CQ 1 ≤ T) ∧
      (∀ q ≤ r, (integerKernelBasisBound k q CQ : ℝ) ≤ T) ∧
      (k : ℝ) * CQ * ((k : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) * Y ^ F) + 1 ≤ T
  child : ∀ k ≤ r, ∀ q ≤ r, ∀ l ≤ r, sourceStageChildHeight k q l T ≤ Y ^ nextF


theorem exists_sourceStagePlannedForwardBounds (r : ℕ) :
    ∃ dIn dOut : ℕ, ∀ F₀ : ℝ, 0 ≤ F₀ →
      let F := sourceStagePhysicalForwardExponent r dIn dOut F₀
      ∀ {d : ℕ} {κ a : ℝ}
        (R : PrimeForcingRankNumerics r d κ a (fun _ => 0) (fun pre => 2 * F pre + 3))
        {p : ℝ}, 0 ≤ p → p ≤ R.densityLimit →
      ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i : Fin R.stages.length,
        let pre := R.stages.take i.val
        let η := R.stages[i.val]?.getD 0
        let later := sourceStageSuffixCaps ((R.labelPlan Y hY).drop (i.val + 1))
        let f := sourceStageStepAt (R.labelPlan Y hY) i.val
        let T := Y ^ ((dIn : ℝ) * (F pre + 8 * ((r : ℝ) + 1) * η + 3) + 1)
        ∀ M U : ℕ, (2 * (M : ℝ)) ≤ Y ^ p → (U : ℝ) ≤ Y ^ p →
        SourceStagePlannedForwardBounds r Y (F pre) η p T (F (R.stages.take (i.val + 1))) M U later f := by
  obtain ⟨dIn,dOut,hProfile⟩ := exists_sourceStagePhysicalForwardProfile r
  refine ⟨dIn,dOut,?_⟩
  intro F₀ hF₀ F d κ a R p hp₀ hp
  let B := sourceForcingCapacity r R.bands (fun _ => 0) (fun pre => 2 * F pre + 3)
  filter_upwards [hProfile F₀ hF₀, R.eventually_labelPlan_suffix,
    eventually_sourceStage_forecast_index_input_bound r,
    eventually_sourceStage_stopped_quotient_threshold r, eventually_ge_atTop (2 : ℝ)]
    with Y hProfile hLabel hIndex hConst hY₂
  intro hY i
  dsimp only
  intro M U hM hU
  let pre := R.stages.take i.val
  let post := R.stages.drop (i.val + 1)
  let η := R.stages[i.val]?.getD 0
  let f := sourceStageStepAt (R.labelPlan Y hY) i.val
  let later := sourceStageSuffixCaps ((R.labelPlan Y hY).drop (i.val + 1))
  let suffix := adaptiveScheduleCost (fun pre => (B pre).stageCost r) (pre ++ [η]) post
  have hEtaEq : η = R.stages[i.val] := by simp [η]
  have hStage : R.stages = pre ++ η :: post := by
    calc
      _ = pre ++ R.stages.drop i.val := (List.take_append_drop i.val R.stages).symm
      _ = _ := by rw [List.drop_eq_getElem_cons i.isLt,hEtaEq]
  have hLen : pre.length = i.val := by simp [pre,Nat.min_eq_left i.isLt.le]
  have hPlan : i.val < (R.labelPlan Y hY).length := by
    simpa only [R.labelPlan_length,R.stages_length] using i.isLt
  have hAt : pre.length < (R.labelPlan Y hY).length := by rw [hLen]; exact hPlan
  obtain ⟨hη,hSuffix₀,_,_,hMargin,_,_⟩ := R.stopped_label_exponents hp₀ hp pre post hStage
  have hMargin' : suffix + p ≤ η := by
    change suffix + p < η / 40 at hMargin
    linarith only [hη,hMargin]
  have hPη : p ≤ η := by
    change 0 ≤ suffix at hSuffix₀
    linarith only [hSuffix₀,hMargin']
  have hFc : 0 ≤ F pre := sourceStagePhysicalForwardExponent_nonneg hF₀ pre
  have hPos : 1 ≤ later.1 ∧ 0 ≤ later.2 := sourceStage_suffix_caps_pos _
  have hLater : ((later.1 + later.2 : ℤ) : ℝ) ≤ Y ^ suffix := by
    have hs : R.stages = (pre ++ [η]) ++ post := by rw [List.append_assoc]; exact hStage
    simpa only [List.length_append,List.length_cons,List.length_nil,zero_add,hLen,suffix,later,B] using
      (hLabel hY).2 (pre ++ [η]) post hs
  obtain ⟨hLarge,hSlots⟩ := (hLabel hY).1 pre η post hStage
  have hFPlan : f = (B pre).plannedStep r (sourceStageLiveWidthTop (F pre) η) Y η hY hη.le := by
    unfold f
    rw [sourceStageStepAt_lt _ hPlan]
    simpa only [hLen,sourceStageLiveWidthTop] using R.labelPlan_at hY pre post hStage hAt
  have hFS : (f.slots : ℝ) ≤ Y ^ η := by rw [hFPlan]; exact hSlots
  have hFStep : (f.step : ℝ) ≤ Y ^ ((6 * (r : ℝ) + 1) * η) := by rw [hFPlan]; exact Int.floor_le _
  have hFA : (f.amp : ℝ) ≤ Y ^ (2 : ℝ) := by
    have hAmpCast : (f.amp.toNat : ℝ) = (f.amp : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg f.amp_pos.le
    have he := R.planned_amplifier_envelope hp₀ hp pre post hStage hY
      (by linarith only [hLarge]) f.amp.toNat (by rw [hAmpCast,hFPlan]; exact le_rfl)
    rw [hAmpCast] at he
    change Y ^ (suffix + p) * (f.amp : ℝ) ≤ Y ^ (2 : ℝ) at he
    exact (le_mul_of_one_le_left (by exact_mod_cast f.amp_pos.le)
      (Real.one_le_rpow hY (add_nonneg hSuffix₀ hp₀))).trans he
  obtain ⟨hT,hXT,hBox,hEnd,_,_,_,hChild⟩ :=
    hProfile pre η hη.le f hFA hFS hFStep 0 le_rfl (Real.rpow_nonneg (zero_le_one.trans hY) _)
  obtain ⟨hX₁,hParent,_,_,_,_⟩ := sourceStage_live_scalar_input (r := r) hY hFc hη.le f hFA hFS hFStep
  have hB : 0 ≤ sourceStageLiveLeafBox r Y (F pre) f := by
    unfold sourceStageLiveLeafBox sourceStageLiveBoxCap sourceStageLiveReindexCap
    have hA0 : 0 ≤ (f.amp : ℝ) := by exact_mod_cast f.amp_pos.le
    have hS0 : 0 ≤ (f.step : ℝ) := by exact_mod_cast f.step_nonneg
    have hY0 := zero_le_one.trans hY
    exact add_nonneg (Int.ceil_nonneg (by positivity)) (mul_nonneg (Int.natCast_nonneg _)
      (Int.ceil_nonneg (by positivity)))
  obtain ⟨hOwn,hScale⟩ :=
    sourceStage_forecast_label_input_bound (r := r) hY₂ hFc hSuffix₀ hp₀ hMargin'
      (zero_le_one.trans hPos.1) hPos.2 hLater hU hM
  have hNext : R.stages.take (i.val + 1) = pre ++ [η] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, hEtaEq]
  refine ⟨hT,hParent.trans hXT,?_,hEnd,hOwn.trans hXT,hScale.trans hXT,?_,?_,?_⟩
  · rw [abs_of_nonneg (by exact_mod_cast hB)]
    exact hBox
  · intro dim hDim
    exact (hIndex dim hDim hFc hη.le hPη (Real.rpow_nonneg (zero_le_one.trans hY) _) le_rfl).trans hXT
  · intro k hk
    obtain ⟨hQ₀,hQX⟩ := sourceStage_stopped_quotient_input_bound (r := r) (F := F pre) hY hη.le (hConst k hk)
    obtain ⟨_,_,_,_,hSection,hKernel,hBase,_⟩ := hProfile pre η hη.le f hFA hFS hFStep _ hQ₀ hQX
    refine ⟨hQ₀,hQX.trans hXT,hSection k hk,hKernel k hk,?_⟩
    apply le_trans _ (hBase k hk)
    have hQp := Real.rpow_nonneg (zero_le_one.trans hY) (F pre)
    have hPow := pow_le_pow_left₀ hQp hParent r
    have hFactorial := mul_le_mul_of_nonneg_left hPow (Nat.cast_nonneg (α := ℝ) r.factorial)
    have hRank : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hInv := mul_le_mul_of_nonneg_left hFactorial hRank
    have hBase' := mul_le_mul_of_nonneg_right hInv hQp
    exact add_le_add_left (mul_le_mul_of_nonneg_left hBase' (mul_nonneg hRank hQ₀)) 1
  · simpa only [hNext] using hChild



end Erdos269Proof

end

/- Inlined local module DependentTripleRelation. -/
section



/-! Primitive reciprocal relations and their affine clock ratios. -/

namespace Erdos269Proof.DependentTriple

theorem pair_log_coefficients_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {u v : ℤ} (h : (u : ℝ) * Real.log p + (v : ℝ) * Real.log q = 0) : u = 0 ∧ v = 0 := by
  let primes : Bool → ℕ := fun i => if i then p else q
  let coeff : Bool → ℤ := fun i => if i then u else v
  have hprime : ∀ i, (primes i).Prime := by intro i; cases i <;> simp [primes, hp, hq]
  have hinj : Function.Injective primes := by
    intro i j
    cases i <;> cases j <;> simp [primes, hpq, hpq.symm]
  have hsum : (∑ i, (coeff i : ℝ) * Real.log (primes i)) = 0 := by
    simpa [Fintype.sum_bool, primes, coeff, add_comm] using h
  have he := prime_log_int_relation primes hprime hinj coeff hsum
  exact ⟨he true, he false⟩

theorem pair_log_ratio_irrational {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.log (p : ℕ) / Real.log (q : ℕ)) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have hqlog : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  field_simp at he
  have h : (b : ℝ) * Real.log p + ((-a : ℤ) : ℝ) * Real.log q = 0 := by
    push_cast
    linear_combination he
  exact hb (pair_log_coefficients_zero hp hq hpq h).1

theorem reciprocal_pair_coefficients_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {a b : ℤ} (h : (a : ℝ) / Real.log p + (b : ℝ) / Real.log q = 0) : a = 0 ∧ b = 0 := by
  have hlp : 0 < Real.log (p : ℕ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast hq.one_lt)
  have he : (b : ℝ) * Real.log p + (a : ℝ) * Real.log q = 0 := by
    field_simp at h
    linear_combination h
  exact (pair_log_coefficients_zero hp hq hpq he).symm

theorem reciprocal_triple_coefficients_nonzero {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b c : ℤ} (hnz : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (h : (a : ℝ) / Real.log p + (b : ℝ) / Real.log q + (c : ℝ) / Real.log r = 0) :
    a * b * c ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · intro ha
    obtain ⟨hb, hc⟩ := reciprocal_pair_coefficients_zero hq hr hqr
      (show (b : ℝ) / Real.log q + (c : ℝ) / Real.log r = 0 by simpa only [ha, Int.cast_zero, zero_div, zero_add] using h)
    simp [ha, hb, hc] at hnz
  · intro hb
    obtain ⟨ha, hc⟩ := reciprocal_pair_coefficients_zero hp hr hpr
      (show (a : ℝ) / Real.log p + (c : ℝ) / Real.log r = 0 by simpa only [hb, Int.cast_zero, zero_div, add_zero] using h)
    simp [ha, hb, hc] at hnz
  · intro hc
    obtain ⟨ha, hb⟩ := reciprocal_pair_coefficients_zero hp hq hpq
      (show (a : ℝ) / Real.log p + (b : ℝ) / Real.log q = 0 by simpa only [hc, Int.cast_zero, zero_div, add_zero] using h)
    simp [ha, hb, hc] at hnz

theorem primitive_triple_relation_coefficients {a b c : ℤ} (ha : a ≠ 0) :
    ∃ k : ℕ, 0 < k ∧ ∃ a' b' c' : ℤ,
      Int.gcd (Int.gcd a' b' : ℤ) c' = 1 ∧ a = a' * k ∧ b = b' * k ∧ c = c' * k := by
  have hpos (x y : ℤ) (hx : x ≠ 0) : 0 < Int.gcd x y := by
    apply Nat.pos_of_ne_zero
    intro h
    have h' := Int.gcd_dvd_left x y
    rw [h, Nat.cast_zero, zero_dvd_iff] at h'
    exact hx h'
  obtain ⟨g, x, y, hg, hxy, hx, hy⟩ := Int.exists_gcd_one' (hpos a b ha)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  obtain ⟨k, v, c', hk, hco, hv, hc⟩ := Int.exists_gcd_one' (hpos (g : ℤ) c hg0)
  refine ⟨k, hk, x * v, y * v, c', ?_, ?_, ?_, hc⟩
  · have hgv : (0 : ℤ) < g := by exact_mod_cast hg
    have hkv : (0 : ℤ) < k := by exact_mod_cast hk
    have hvpos : 0 < v := by
      by_contra! hneg
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg hneg hkv.le
      omega
    rw [Int.gcd_mul_right, hxy, one_mul, Int.natCast_natAbs, abs_of_pos hvpos]
    exact hco
  · rw [hx, hv]
    ring
  · rw [hy, hv]
    ring

theorem reciprocal_relation_primitive {l₀ l₁ l₂ : ℝ} {a b c : ℤ} (hprod : a * b * c ≠ 0)
    (h : (a : ℝ) / l₀ + (b : ℝ) / l₁ + (c : ℝ) / l₂ = 0) :
    ∃ a' b' c' : ℤ, Int.gcd (Int.gcd a' b' : ℤ) c' = 1 ∧ a' * b' * c' ≠ 0 ∧
      (a' : ℝ) / l₀ + (b' : ℝ) / l₁ + (c' : ℝ) / l₂ = 0 := by
  obtain ⟨k, hk, a', b', c', hg, ha, hb, hc⟩ := primitive_triple_relation_coefficients (a := a) (b := b) (c := c)
    (fun hz => hprod (by simp [hz]))
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine ⟨a', b', c', hg, ?_, ?_⟩
  · intro hz
    apply hprod
    rw [ha, hb, hc]
    linear_combination (k : ℤ)^3 * hz
  · rw [ha, hb, hc] at h
    push_cast at h
    apply (mul_eq_zero.mp (show (k : ℝ) * ((a' : ℝ) / l₀ + (b' : ℝ) / l₁ + (c' : ℝ) / l₂) = 0 by
      convert h using 1 <;> ring)).resolve_left hkR

theorem reciprocal_affine_clock_ratios (l : Fin 3 → ℝ) (hl : ∀ i, 0 < l i)
    {a b c : ℤ} (h : (a : ℝ) / l 0 + (b : ℝ) / l 1 + (c : ℝ) / l 2 = 0) :
    ∃ r s : Fin 3 → ℤ, ∀ i, (c : ℝ) * (l 0 / l i) = (r i : ℝ) + (s i : ℝ) * (l 0 / l 1) := by
  refine ⟨![c, 0, -a], ![0, c, -b], ?_⟩
  intro i
  fin_cases i
  · simp [div_self (hl 0).ne']
  · simp
  · simpa [Int.cast_neg, neg_mul, sub_eq_add_neg] using reference_ratio_affine (hl 0).ne' (hl 1).ne' (hl 2).ne' h

theorem all_unit_reciprocal_relation {a b c : ℤ} {l₁ l₂ l₃ : ℝ}
    (h₁ : 0 < l₁) (h₂ : 0 < l₂) (h₃ : 0 < l₃)
    (ha : |a| = 1) (hb : |b| = 1) (hc : |c| = 1)
    (h : (a : ℝ) / l₁ + (b : ℝ) / l₂ + (c : ℝ) / l₃ = 0) :
    1 / l₁ = 1 / l₂ + 1 / l₃ ∨ 1 / l₂ = 1 / l₁ + 1 / l₃ ∨ 1 / l₃ = 1 / l₁ + 1 / l₂ := by
  have hsign (x : ℤ) (hx : |x| = 1) : x = 1 ∨ x = -1 := by
    rcases le_or_gt 0 x with hle | hlt
    · exact Or.inl (by simpa [abs_of_nonneg hle] using hx)
    · exact Or.inr (by rw [abs_of_neg hlt] at hx; omega)
  have hp₁ := one_div_pos.mpr h₁
  have hp₂ := one_div_pos.mpr h₂
  have hp₃ := one_div_pos.mpr h₃
  rcases hsign a ha with rfl | rfl <;> rcases hsign b hb with rfl | rfl <;>
    rcases hsign c hc with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg, neg_div] at h
  · exact (by linarith only [h, hp₁, hp₂, hp₃] : False).elim
  · exact Or.inr (Or.inr (by linarith only [h]))
  · exact Or.inr (Or.inl (by linarith only [h]))
  · exact Or.inl (by linarith only [h])
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (Or.inl (by linarith only [h]))
  · exact Or.inr (Or.inr (by linarith only [h]))
  · exact (by linarith only [h, hp₁, hp₂, hp₃] : False).elim

end Erdos269Proof.DependentTriple

end

/- Inlined local module PrimeReciprocalRelation. -/
section




/-! The dependent reciprocal triple branch starts with an actual primitive integer relation. -/

namespace Erdos269Proof

theorem exists_integer_relation_of_not_linearIndependent_rat {r : ℕ} (v : Fin r → ℝ)
    (h : ¬LinearIndependent ℚ v) :
    ∃ a : Fin r → ℤ, a ≠ 0 ∧ ∑ i, (a i : ℝ) * v i = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨b, hb, i, hbi⟩ := h
  let D : ℕ := ∏ j, (b j).den
  have hD : 0 < D := Finset.prod_pos (fun j _ => (b j).den_pos)
  have hD₀ : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hmultiple (j : Fin r) : ∃ z : ℤ, ((D : ℤ) : ℚ) * b j = z := by
    apply rational_denominator_clears
    have hdiv : (b j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact_mod_cast hdiv
  choose a ha using hmultiple
  have hreal (j : Fin r) : (a j : ℝ) = (D : ℝ) * (b j : ℝ) := by
    exact_mod_cast (ha j).symm
  refine ⟨a, ?_, ?_⟩
  · intro haz
    have hz := congrFun haz i
    have hzero : (a i : ℝ) = 0 := by exact_mod_cast (show a i = 0 from hz)
    rw [hreal] at hzero
    exact hbi (by exact_mod_cast (mul_eq_zero.mp hzero).resolve_left hD₀)
  · have hbReal : ∑ j, (b j : ℝ) * v j = 0 := by simpa only [Rat.smul_def] using hb
    simp_rw [hreal, mul_assoc, ← Finset.mul_sum, hbReal, mul_zero]

theorem exists_primitive_reciprocal_triple_relation (p : Fin 3 → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (h : ¬LinearIndependent ℚ (spectralReciprocals p)) :
    ∃ a b c : ℤ, Int.gcd (Int.gcd a b : ℤ) c = 1 ∧ a * b * c ≠ 0 ∧
      (a : ℝ) / Real.log (p 0) + (b : ℝ) / Real.log (p 1) + (c : ℝ) / Real.log (p 2) = 0 := by
  obtain ⟨a, hnonzero, hsum⟩ := exists_integer_relation_of_not_linearIndependent_rat _ h
  have hsome : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    by_contra! hzero
    apply hnonzero
    funext i
    fin_cases i
    · exact hzero.1
    · exact hzero.2.1
    · exact hzero.2.2
  have heq : (a 0 : ℝ) / Real.log (p 0) + (a 1 : ℝ) / Real.log (p 1) +
      (a 2 : ℝ) / Real.log (p 2) = 0 := by
    simpa only [Fin.sum_univ_three, spectralReciprocals, div_eq_mul_inv, add_assoc] using hsum
  exact DependentTriple.reciprocal_relation_primitive (DependentTriple.reciprocal_triple_coefficients_nonzero
    (hp 0) (hp 1) (hp 2) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) hsome heq) heq

end Erdos269Proof

end

/- Inlined local module FloorSeries. -/
section








/-! The floor-coded series used in the elementary two-prime argument. -/

namespace Erdos269Proof

noncomputable def floorSeriesTerm (p q : ℕ) (θ t : ℝ) (n : ℕ) : ℝ :=
  ((p : ℝ)⁻¹) ^ n * ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * θ + t⌋₊

noncomputable def floorSeriesValue (p q : ℕ) (θ t : ℝ) : ℝ :=
  ∑' n, floorSeriesTerm p q θ t n

noncomputable def floorSeriesDenominator (p q : ℕ) (θ : ℝ) (n : ℕ) : ℕ :=
  p ^ n * q ^ ⌊(n : ℝ) * θ⌋₊

theorem floorSeriesTerm_nonneg (p q : ℕ) (θ t : ℝ) (n : ℕ) :
    0 ≤ floorSeriesTerm p q θ t n := by
  unfold floorSeriesTerm
  positivity

theorem floorSeriesTerm_le_geometric {p q : ℕ} (hq : 1 < q) (θ t : ℝ) (n : ℕ) :
    floorSeriesTerm p q θ t n ≤ ((p : ℝ)⁻¹) ^ n := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hpower : ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * θ + t⌋₊ ≤ 1 :=
    pow_le_one₀ (by positivity) ((inv_le_one₀ (by positivity)).mpr hq1)
  exact (mul_le_mul_of_nonneg_left hpower (by positivity)).trans_eq (mul_one _)

theorem floorSeries_summable {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (θ t : ℝ) :
    Summable (floorSeriesTerm p q θ t) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hpinv : ((p : ℝ)⁻¹) < 1 := (inv_lt_one₀ (by positivity)).mpr hp1
  exact Summable.of_nonneg_of_le (floorSeriesTerm_nonneg p q θ t)
    (floorSeriesTerm_le_geometric hq θ t)
    (summable_geometric_of_lt_one (by positivity) hpinv)

theorem floorSeriesDenominator_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (θ : ℝ) (n : ℕ) : 0 < floorSeriesDenominator p q θ n := by
  exact mul_pos (pow_pos hp _) (pow_pos hq _)

theorem floorSeriesTerm_zero_eq_inv (p q : ℕ) (θ : ℝ) (n : ℕ) :
    floorSeriesTerm p q θ 0 n = ((floorSeriesDenominator p q θ n : ℕ) : ℝ)⁻¹ := by
  simp only [floorSeriesTerm, floorSeriesDenominator, add_zero, Nat.cast_mul,
    Nat.cast_pow, mul_inv, inv_pow]

theorem floorSeriesDenominator_dvd {p q : ℕ} {θ : ℝ} (hθ : 0 ≤ θ)
    {m n : ℕ} (hmn : m ≤ n) :
    floorSeriesDenominator p q θ m ∣ floorSeriesDenominator p q θ n := by
  have hf : ⌊(m : ℝ) * θ⌋₊ ≤ ⌊(n : ℝ) * θ⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hθ)
  exact Nat.mul_dvd_mul (pow_dvd_pow p hmn) (pow_dvd_pow q hf)

theorem floor_tail_index {θ : ℝ} (hθ : 0 ≤ θ) (n k : ℕ) :
    ⌊((n + k : ℕ) : ℝ) * θ⌋₊ = ⌊(n : ℝ) * θ⌋₊ +
      ⌊(k : ℝ) * θ + ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊)⌋₊ := by
  have hnθ : 0 ≤ (n : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ
  have he : 0 ≤ (n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊ := sub_nonneg.mpr (Nat.floor_le hnθ)
  have harg : 0 ≤ (k : ℝ) * θ + ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊) := by positivity
  have heq : ((n + k : ℕ) : ℝ) * θ =
      ((k : ℝ) * θ + ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊)) + ⌊(n : ℝ) * θ⌋₊ := by
    push_cast
    ring
  rw [heq, Nat.floor_add_natCast harg]
  omega

theorem floorSeriesTerm_scaled_tail {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (n k : ℕ) :
    (floorSeriesDenominator p q θ n : ℝ) * floorSeriesTerm p q θ 0 (n + k) =
      floorSeriesTerm p q θ ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊) k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpunit : (p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hp0, one_pow]
  have hqunit : (q : ℝ) ^ ⌊(n : ℝ) * θ⌋₊ * ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * θ⌋₊ = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow]
  simp only [floorSeriesDenominator, floorSeriesTerm, Nat.cast_mul, Nat.cast_pow, add_zero]
  rw [floor_tail_index hθ n k, pow_add, pow_add]
  calc
    _ = ((p : ℝ) ^ n * ((p : ℝ)⁻¹) ^ n) *
        ((q : ℝ) ^ ⌊(n : ℝ) * θ⌋₊ * ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * θ⌋₊) *
        (((p : ℝ)⁻¹) ^ k * ((q : ℝ)⁻¹) ^
          ⌊(k : ℝ) * θ + ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊)⌋₊) := by ring
    _ = _ := by rw [hpunit, hqunit]; ring

theorem floorSeries_prefix_integer {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    ∃ z : ℤ, (floorSeriesDenominator p q θ n : ℝ) *
      (∑ k ∈ Finset.range n, floorSeriesTerm p q θ 0 k) = z := by
  have hterm : ∀ k ∈ Finset.range n, ∃ z : ℤ,
      (floorSeriesDenominator p q θ n : ℝ) * floorSeriesTerm p q θ 0 k = z := by
    intro k hk
    obtain ⟨c, hc⟩ := floorSeriesDenominator_dvd (p := p) (q := q) hθ
      (Finset.mem_range.mp hk).le
    refine ⟨c, ?_⟩
    rw [floorSeriesTerm_zero_eq_inv, hc]
    have hD : (floorSeriesDenominator p q θ k : ℝ) ≠ 0 := by
      exact_mod_cast (floorSeriesDenominator_pos hp hq θ k).ne'
    push_cast
    field_simp
  classical
  let value : ℕ → ℤ := fun k => if hk : k ∈ Finset.range n then (hterm k hk).choose else 0
  refine ⟨∑ k ∈ Finset.range n, value k, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  simpa only [value, dite_eq_left hk] using (hterm k hk).choose_spec

theorem floorSeries_scaled_value {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    ∃ z : ℤ, (floorSeriesDenominator p q θ n : ℝ) * floorSeriesValue p q θ 0 =
      z + floorSeriesValue p q θ ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊) := by
  obtain ⟨z, hz⟩ := floorSeries_prefix_integer (by omega : 0 < p) (by omega : 0 < q) hθ n
  refine ⟨z, ?_⟩
  have hsplit := (floorSeries_summable hp hq θ 0).sum_add_tsum_nat_add n
  have htail : (floorSeriesDenominator p q θ n : ℝ) *
      (∑' k, floorSeriesTerm p q θ 0 (k + n)) =
      floorSeriesValue p q θ ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    simpa only [Nat.add_comm] using
      floorSeriesTerm_scaled_tail (by omega : 0 < p) (by omega : 0 < q) hθ n k
  change (floorSeriesDenominator p q θ n : ℝ) *
    (∑' k, floorSeriesTerm p q θ 0 k) = _
  rw [← hsplit, mul_add, hz, htail]

end Erdos269Proof

end

/- Inlined local module FloorSeriesBounds. -/
section



/-! Uniform geometric bounds for changes in a floor-coded series. -/

namespace Erdos269Proof

theorem floorSeriesTerm_antitone {p q : ℕ} (hq : 1 < q) (θ : ℝ) (n : ℕ)
    {s t : ℝ} (hst : s ≤ t) :
    floorSeriesTerm p q θ t n ≤ floorSeriesTerm p q θ s n := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hbase : (q : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (by positivity)).mpr hq1
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact pow_le_pow_of_le_one (by positivity) hbase
    (Nat.floor_mono (by linarith))

theorem floorSeriesTerm_lt_of_jump {p q : ℕ} (hp : 0 < p) (hq : 1 < q)
    (θ t : ℝ) (n : ℕ)
    (hjump : ⌊(n : ℝ) * θ + t⌋₊ = ⌊(n : ℝ) * θ⌋₊ + 1) :
    floorSeriesTerm p q θ t n < floorSeriesTerm p q θ 0 n := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hbase : (q : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hqR
  unfold floorSeriesTerm
  rw [hjump, add_zero, pow_succ]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  exact mul_lt_of_lt_one_right (by positivity) hbase

theorem floorSeriesValue_lt_of_jump {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    (θ : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ)
    (hjump : ⌊(n : ℝ) * θ + t⌋₊ = ⌊(n : ℝ) * θ⌋₊ + 1) :
    floorSeriesValue p q θ t < floorSeriesValue p q θ 0 := by
  exact (floorSeries_summable hp hq θ t).tsum_lt_tsum
    (fun k => floorSeriesTerm_antitone hq θ k ht)
    (floorSeriesTerm_lt_of_jump (by omega : 0 < p) hq θ t n hjump)
    (floorSeries_summable hp hq θ 0)

theorem floorSeriesTerm_le_offset {p q : ℕ} (hq : 1 < q) {θ : ℝ}
    (hθ : 0 ≤ θ) (n k : ℕ) :
    floorSeriesTerm p q θ 0 (k + n) ≤
      floorSeriesTerm p q θ 0 n * ((p : ℝ)⁻¹) ^ k := by
  have hfloor : ⌊(n : ℝ) * θ⌋₊ ≤ ⌊((k + n : ℕ) : ℝ) * θ⌋₊ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left n k)) hθ)
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq.le
  have hqpow := pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ (q : ℝ)⁻¹)
    ((inv_le_one₀ (by positivity)).mpr hqR) hfloor
  unfold floorSeriesTerm
  simp only [add_zero, pow_add]
  calc
    _ ≤ (((p : ℝ)⁻¹) ^ k * ((p : ℝ)⁻¹) ^ n) *
        ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * θ⌋₊ :=
      mul_le_mul_of_nonneg_left hqpow (by positivity)
    _ = _ := by ring

theorem floorSeries_tail_bound {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (n : ℕ) :
    (∑' k, floorSeriesTerm p q θ 0 (k + n)) ≤
      floorSeriesTerm p q θ 0 n * (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hbase : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hpR
  have hgeom := summable_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹) hbase
  have htail := (summable_nat_add_iff n).mpr (floorSeries_summable hp hq θ 0)
  calc
    _ ≤ (∑' k, floorSeriesTerm p q θ 0 n * ((p : ℝ)⁻¹) ^ k) :=
      htail.tsum_le_tsum (floorSeriesTerm_le_offset hq hθ n) (hgeom.mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbase]

theorem floorSeries_difference_bound {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ t : ℝ} (hθ : 0 ≤ θ) (ht : 0 ≤ t) (n : ℕ)
    (hblock : ∀ k < n, ⌊(k : ℝ) * θ + t⌋₊ = ⌊(k : ℝ) * θ⌋₊) :
    0 ≤ floorSeriesValue p q θ 0 - floorSeriesValue p q θ t ∧
      floorSeriesValue p q θ 0 - floorSeriesValue p q θ t ≤
        floorSeriesTerm p q θ 0 n * (1 - (p : ℝ)⁻¹)⁻¹ := by
  have hsum0 := floorSeries_summable hp hq θ 0
  have hsumt := floorSeries_summable hp hq θ t
  have hdiff := hsum0.sub hsumt
  have hnonneg : ∀ k, 0 ≤ floorSeriesTerm p q θ 0 k - floorSeriesTerm p q θ t k :=
    fun k => sub_nonneg.mpr (floorSeriesTerm_antitone hq θ k ht)
  have hseries : (∑' k, (floorSeriesTerm p q θ 0 k - floorSeriesTerm p q θ t k)) =
      floorSeriesValue p q θ 0 - floorSeriesValue p q θ t := hsum0.tsum_sub hsumt
  constructor
  · rw [← hseries]
    exact tsum_nonneg hnonneg
  have hprefix : ∑ k ∈ Finset.range n,
      (floorSeriesTerm p q θ 0 k - floorSeriesTerm p q θ t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp only [floorSeriesTerm, add_zero, hblock k (Finset.mem_range.mp hk), sub_self]
  have hsplit := hdiff.sum_add_tsum_nat_add n
  rw [hprefix, zero_add, hseries] at hsplit
  rw [← hsplit]
  have hdiffTail := (summable_nat_add_iff n).mpr hdiff
  have htail := (summable_nat_add_iff n).mpr hsum0
  exact (hdiffTail.tsum_le_tsum
    (fun k => sub_le_self _ (floorSeriesTerm_nonneg p q θ t (k + n))) htail).trans
    (floorSeries_tail_bound hp hq hθ n)

theorem floorSeriesDenominator_mul_term_le {p q : ℕ} (hp : 0 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) {n N : ℕ} (hnN : n ≤ N) :
    (floorSeriesDenominator p q θ n : ℝ) * floorSeriesTerm p q θ 0 N ≤
      ((p : ℝ)⁻¹) ^ (N - n) := by
  have hsum : n + (N - n) = N := Nat.add_sub_of_le hnN
  rw [← hsum, floorSeriesTerm_scaled_tail hp (by omega : 0 < q) hθ]
  simpa only [hsum] using floorSeriesTerm_le_geometric hq
    θ ((n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊) (N - n)

end Erdos269Proof

end

/- Inlined local module UnimodularFloors. -/
section





/-! Exact floor blocks from adjacent rational approximants. -/

namespace Erdos269Proof

theorem unimodular_upper_error {θ : ℝ} {num den num' den' k l : ℤ}
    (hden : 0 < den) (hden' : 0 < den')
    (hdet : den * num' - num * den' = 1)
    (hleft : 0 < (den : ℝ) * θ - num)
    (hright : 0 < (num' : ℝ) - den' * θ)
    (hk : 0 < k) (hkcap : k < den') (herror : 0 < (l : ℝ) - k * θ) :
    (den : ℝ) * θ - num < (l : ℝ) - k * θ := by
  let u : ℤ := num' * k - den' * l
  let v : ℤ := den * l - num * k
  have hkrep : k = u * den + v * den' := by
    calc
      k = k * (den * num' - num * den') := by rw [hdet]; ring
      _ = u * den + v * den' := by dsimp [u, v]; ring
  have hlrep : l = u * num + v * num' := by
    calc
      l = l * (den * num' - num * den') := by rw [hdet]; ring
      _ = u * num + v * num' := by dsimp [u, v]; ring
  have herrrep : (l : ℝ) - k * θ =
      -(u : ℝ) * ((den : ℝ) * θ - num) + (v : ℝ) * ((num' : ℝ) - den' * θ) := by
    have hkR : (k : ℝ) = (u : ℝ) * den + (v : ℝ) * den' := by exact_mod_cast hkrep
    have hlR : (l : ℝ) = (u : ℝ) * num + (v : ℝ) * num' := by exact_mod_cast hlrep
    rw [hkR, hlR]
    ring
  have hvpos : 0 < v := by
    by_contra hv
    have hv0 : v ≤ 0 := le_of_not_gt hv
    have hup : 0 < u := by
      by_contra hu
      have hu0 : u ≤ 0 := le_of_not_gt hu
      have hfirst := mul_nonpos_of_nonpos_of_nonneg hu0 hden.le
      have hsecond := mul_nonpos_of_nonpos_of_nonneg hv0 hden'.le
      omega
    have huR : -(u : ℝ) < 0 := by exact_mod_cast (neg_neg_of_pos hup)
    have hvR : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
    have hfirst := mul_neg_of_neg_of_pos huR hleft
    have hsecond := mul_nonpos_of_nonpos_of_nonneg hvR hright.le
    nlinarith [herrrep]
  have huneg : u < 0 := by
    by_contra hu
    have hu0 : 0 ≤ u := le_of_not_gt hu
    have hv1 : 1 ≤ v := by omega
    have hfirst := mul_nonneg hu0 hden.le
    have hsecond : den' ≤ v * den' := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hv1 hden'.le
    omega
  have hu1 : (1 : ℝ) ≤ -(u : ℝ) := by exact_mod_cast (show 1 ≤ -u by omega)
  have hv1 : (1 : ℝ) ≤ v := by exact_mod_cast (show 1 ≤ v by omega)
  have hfirst := mul_le_mul_of_nonneg_right hu1 hleft.le
  have hsecond := mul_le_mul_of_nonneg_right hv1 hright.le
  nlinarith [herrrep]

theorem unimodular_floor_block {θ : ℝ} {num den num' den' k : ℤ}
    (hden : 0 < den) (hden' : 0 < den')
    (hdet : den * num' - num * den' = 1)
    (hleft : 0 < (den : ℝ) * θ - num)
    (hsmall : (den : ℝ) * θ - num < 1)
    (hright : 0 < (num' : ℝ) - den' * θ)
    (hk : 0 ≤ k) (hkcap : k < den') :
    ⌊(k : ℝ) * θ + ((den : ℝ) * θ - num)⌋ = ⌊(k : ℝ) * θ⌋ := by
  by_cases hkzero : k = 0
  · subst k
    simp only [Int.cast_zero, zero_mul, zero_add, Int.floor_zero]
    apply Int.floor_eq_iff.mpr
    simpa using And.intro hleft.le hsmall
  have hkpos : 0 < k := by omega
  let l : ℤ := ⌊(k : ℝ) * θ⌋ + 1
  have herr : 0 < (l : ℝ) - k * θ := by
    have h := Int.lt_floor_add_one ((k : ℝ) * θ)
    dsimp [l]
    push_cast
    linarith
  have hgap := unimodular_upper_error hden hden' hdet hleft hright hkpos hkcap herr
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (Int.floor_le _).trans (le_add_of_nonneg_right hleft.le)
  · dsimp [l] at hgap
    push_cast at hgap
    linarith

theorem unimodular_floor_jump {θ : ℝ} {num den num' den' : ℤ}
    (hleft : 0 < (den : ℝ) * θ - num)
    (hsmall : (den : ℝ) * θ - num < 1)
    (hright : 0 < (num' : ℝ) - den' * θ)
    (hdecrease : (num' : ℝ) - den' * θ < (den : ℝ) * θ - num) :
    ⌊(den' : ℝ) * θ + ((den : ℝ) * θ - num)⌋ = ⌊(den' : ℝ) * θ⌋ + 1 := by
  have hbefore : ⌊(den' : ℝ) * θ⌋ = num' - 1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have hafter : ⌊(den' : ℝ) * θ + ((den : ℝ) * θ - num)⌋ = num' := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  rw [hbefore, hafter]
  omega

end Erdos269Proof

end

/- Inlined local module FloorApproximations. -/
section



/-! Integer approximations obtained from an adjacent lower and upper pair. -/

namespace Erdos269Proof

theorem floorSeries_integer_approximation {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N)
    {num num' : ℤ} (hdet : (n : ℤ) * num' - num * N = 1)
    (hleft : 0 < (n : ℝ) * θ - num) (hsmall : (n : ℝ) * θ - num < 1)
    (hright : 0 < (num' : ℝ) - N * θ)
    (hdecrease : (num' : ℝ) - N * θ < (n : ℝ) * θ - num) :
    ∃ u v : ℤ,
      0 < (v : ℝ) - u * floorSeriesValue p q θ 0 ∧
      |(v : ℝ) - u * floorSeriesValue p q θ 0| ≤
        ((p : ℝ)⁻¹) ^ (N - n) * (1 - (p : ℝ)⁻¹)⁻¹ ∧
      |(u : ℝ) * ((v : ℝ) - u * floorSeriesValue p q θ 0)| ≤
        ((p : ℝ)⁻¹) ^ (N - n) * (1 - (p : ℝ)⁻¹)⁻¹ := by
  let t : ℝ := (n : ℝ) * θ - num
  have ht : 0 ≤ t := hleft.le
  have hfloorInt : ⌊(n : ℝ) * θ⌋ = num := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  have hfloorNat : ((⌊(n : ℝ) * θ⌋₊ : ℕ) : ℝ) = num := by
    have h := Int.natCast_floor_eq_floor (mul_nonneg (Nat.cast_nonneg n) hθ)
    rw [hfloorInt] at h
    exact_mod_cast h
  have htEq : (n : ℝ) * θ - ⌊(n : ℝ) * θ⌋₊ = t := by rw [hfloorNat]
  have hN : 0 < N := lt_of_lt_of_le hn hnN
  have hblock : ∀ k < N, ⌊(k : ℝ) * θ + t⌋₊ = ⌊(k : ℝ) * θ⌋₊ := by
    intro k hk
    have h := unimodular_floor_block (θ := θ)
      (num := num) (den := (n : ℤ)) (num' := num') (den' := (N : ℤ))
      (k := (k : ℤ)) (by exact_mod_cast hn) (by exact_mod_cast hN)
      hdet (by simpa using hleft) (by simpa using hsmall) (by simpa using hright)
      (by exact_mod_cast (Nat.zero_le k)) (by exact_mod_cast hk)
    have hbase : 0 ≤ (k : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ
    have hshift : 0 ≤ (k : ℝ) * θ + t := add_nonneg hbase ht
    have hcast : (⌊(k : ℝ) * θ + t⌋₊ : ℤ) = (⌊(k : ℝ) * θ⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor hshift, Int.natCast_floor_eq_floor hbase]
      simpa only [Int.cast_natCast] using h
    exact_mod_cast hcast
  have hjump : ⌊(N : ℝ) * θ + t⌋₊ = ⌊(N : ℝ) * θ⌋₊ + 1 := by
    have h := unimodular_floor_jump (θ := θ) (num := num) (den := (n : ℤ))
      (num' := num') (den' := (N : ℤ))
      (by simpa using hleft) (by simpa using hsmall)
      (by simpa using hright) (by simpa using hdecrease)
    have hbase : 0 ≤ (N : ℝ) * θ := mul_nonneg (Nat.cast_nonneg _) hθ
    have hshift : 0 ≤ (N : ℝ) * θ + t := add_nonneg hbase ht
    have hcast : (⌊(N : ℝ) * θ + t⌋₊ : ℤ) = (⌊(N : ℝ) * θ⌋₊ : ℤ) + 1 := by
      rw [Int.natCast_floor_eq_floor hshift, Int.natCast_floor_eq_floor hbase]
      simpa only [Int.cast_natCast] using h
    exact_mod_cast hcast
  have hstrict := floorSeriesValue_lt_of_jump hp hq θ ht N hjump
  have hbound := (floorSeries_difference_bound hp hq hθ ht N hblock).2
  obtain ⟨z, hz⟩ := floorSeries_scaled_value hp hq hθ n
  rw [htEq] at hz
  let D : ℕ := floorSeriesDenominator p q θ n
  let u : ℤ := (D : ℤ) - 1
  have hD : 0 < D := floorSeriesDenominator_pos (by omega) (by omega) θ n
  have hu : 0 ≤ u := by change 0 ≤ (D : ℤ) - 1; omega
  have huD : (u : ℝ) ≤ D := by dsimp [u]; push_cast; linarith
  have herror : (z : ℝ) - u * floorSeriesValue p q θ 0 =
      floorSeriesValue p q θ 0 - floorSeriesValue p q θ t := by
    dsimp [u, D]
    push_cast
    linarith [hz]
  have herrorPos : 0 < (z : ℝ) - u * floorSeriesValue p q θ 0 := by
    rw [herror]
    exact sub_pos.mpr hstrict
  have hconstant : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := by
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp
    exact (inv_pos.mpr (sub_pos.mpr ((inv_lt_one₀ (by positivity)).mpr hpR))).le
  have hscaled : (D : ℝ) * ((z : ℝ) - u * floorSeriesValue p q θ 0) ≤
      ((p : ℝ)⁻¹) ^ (N - n) * (1 - (p : ℝ)⁻¹)⁻¹ := by
    calc
      _ ≤ (D : ℝ) * (floorSeriesTerm p q θ 0 N * (1 - (p : ℝ)⁻¹)⁻¹) := by
        rw [herror]
        exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
      _ = ((D : ℝ) * floorSeriesTerm p q θ 0 N) * (1 - (p : ℝ)⁻¹)⁻¹ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (floorSeriesDenominator_mul_term_le (by omega : 0 < p) hq hθ hnN) hconstant
  refine ⟨u, z, herrorPos, ?_, ?_⟩
  · rw [abs_of_pos herrorPos]
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    exact (le_mul_of_one_le_left herrorPos.le hD1).trans hscaled
  · rw [abs_of_nonneg (mul_nonneg (by exact_mod_cast hu) herrorPos.le)]
    exact (mul_le_mul_of_nonneg_right huD herrorPos.le).trans hscaled

end Erdos269Proof

end

/- Inlined local module QuadraticApproximation. -/
section






/-! An elementary quadratic obstruction from integer linear approximations. -/

namespace Erdos269Proof

theorem quadratic_small_error_impossible {x : ℝ} {a b c u v : ℤ}
    (ha : a ≠ 0) (hquadratic : (a : ℝ) * x ^ 2 + b * x + c = 0)
    (hne : (v : ℝ) - u * x ≠ 0)
    (hnorm : |(a : ℝ) * ((v : ℝ) - u * x) ^ 2 +
      (u : ℝ) * (2 * a * x + b) * ((v : ℝ) - u * x)| < 1)
    (hsmall : |(a : ℝ) * ((v : ℝ) - u * x)| < 1) : False := by
  let N : ℤ := a * v ^ 2 + b * u * v + c * u ^ 2
  have hN : (N : ℝ) = (a : ℝ) * ((v : ℝ) - u * x) ^ 2 +
      (u : ℝ) * (2 * a * x + b) * ((v : ℝ) - u * x) := by
    have hscaled : (u : ℝ) ^ 2 * ((a : ℝ) * x ^ 2 + b * x + c) = 0 := by
      rw [hquadratic, mul_zero]
    dsimp [N]
    push_cast
    nlinarith [hscaled]
  have hNsmall : |N| < 1 := by
    exact_mod_cast (show |(N : ℝ)| < 1 by rw [hN]; exact hnorm)
  have hNzero : N = 0 := by have h := abs_lt.mp hNsmall; omega
  have hfactor : ((v : ℝ) - u * x) *
      ((a : ℝ) * ((v : ℝ) - u * x) + (u : ℝ) * (2 * a * x + b)) = 0 := by
    have hz : (N : ℝ) = 0 := by simp [hNzero]
    rw [hN] at hz
    convert hz using 1
    ring
  have hsecond := (mul_eq_zero.mp hfactor).resolve_left hne
  let M : ℤ := 2 * a * v + b * u
  have hM : (M : ℝ) = (a : ℝ) * ((v : ℝ) - u * x) := by
    dsimp [M]
    push_cast
    nlinarith [hsecond]
  have hMsmall : |M| < 1 := by
    exact_mod_cast (show |(M : ℝ)| < 1 by rw [hM]; exact hsmall)
  have hMzero : M = 0 := by have h := abs_lt.mp hMsmall; omega
  have hazero : (a : ℝ) * ((v : ℝ) - u * x) = 0 := by
    rw [← hM, hMzero]
    simp
  exact hne ((mul_eq_zero.mp hazero).resolve_left (by exact_mod_cast ha))

theorem no_quadratic_of_integer_linear_approximations {x : ℝ}
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ u v : ℤ,
      (v : ℝ) - u * x ≠ 0 ∧ |(v : ℝ) - u * x| < ε ∧
        |(u : ℝ) * ((v : ℝ) - u * x)| < ε)
    {a b c : ℤ} (ha : a ≠ 0) : (a : ℝ) * x ^ 2 + b * x + c ≠ 0 := by
  intro hquadratic
  let B : ℝ := 2 * a * x + b
  let C : ℝ := |(a : ℝ)| + |B| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg (a : ℝ), abs_nonneg B]
  let ε : ℝ := 1 / (2 * C)
  have hε : 0 < ε := div_pos zero_lt_one (mul_pos (by norm_num) hC)
  have hε1 : ε ≤ 1 := by
    apply (div_le_one (mul_pos (by norm_num) hC)).mpr
    linarith
  have hCε : C * ε = 1 / 2 := by
    dsimp [ε]
    field_simp [ne_of_gt hC]
  obtain ⟨u, v, hne, hδ, huδ⟩ := happrox ε hε
  let δ : ℝ := (v : ℝ) - u * x
  have hδ1 : |δ| ≤ 1 := hδ.le.trans hε1
  have hδsquare : |δ| ^ 2 ≤ |δ| := by nlinarith [abs_nonneg δ]
  have hsum : |(a : ℝ)| * |δ| ^ 2 + |B| * |(u : ℝ) * δ| ≤ 1 / 2 := by
    calc
      _ ≤ |(a : ℝ)| * ε + |B| * ε :=
        (add_le_add)
          (mul_le_mul_of_nonneg_left (hδsquare.trans hδ.le) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left huδ.le (abs_nonneg _))
      _ = (|(a : ℝ)| + |B|) * ε := by ring
      _ ≤ C * ε := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hε.le
      _ = 1 / 2 := hCε
  have hnorm : |(a : ℝ) * δ ^ 2 + (u : ℝ) * B * δ| < 1 := by
    have htriangle : |(a : ℝ) * δ ^ 2 + (u : ℝ) * B * δ| ≤
        |(a : ℝ)| * |δ| ^ 2 + |B| * |(u : ℝ) * δ| := by
      calc
        _ ≤ |(a : ℝ) * δ ^ 2| + |(u : ℝ) * B * δ| := abs_add_le _ _
        _ = _ := by simp only [abs_mul, abs_pow]; ring
    exact (htriangle.trans hsum).trans_lt (by norm_num)
  have hsmall : |(a : ℝ) * δ| < 1 := by
    rw [abs_mul]
    have hbound : |(a : ℝ)| * |δ| ≤ C * ε := by
      calc
        _ ≤ |(a : ℝ)| * ε := mul_le_mul_of_nonneg_left hδ.le (abs_nonneg _)
        _ ≤ C * ε := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [abs_nonneg B]) hε.le
    rw [hCε] at hbound
    exact hbound.trans_lt (by norm_num)
  exact quadratic_small_error_impossible ha hquadratic hne hnorm hsmall

end Erdos269Proof

end

/- Inlined local module FloorSeriesNonquadratic. -/
section




/-! Excluding quadratic relations for the floor-coded series at an irrational slope. -/

namespace Erdos269Proof

theorem floorSeries_integer_approximations {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (hirr : Irrational θ) :
    ∀ ε : ℝ, 0 < ε → ∃ u v : ℤ,
      (v : ℝ) - u * floorSeriesValue p q θ 0 ≠ 0 ∧
      |(v : ℝ) - u * floorSeriesValue p q θ 0| < ε ∧
      |(u : ℝ) * ((v : ℝ) - u * floorSeriesValue p q θ 0)| < ε := by
  intro ε hε
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp
  have hbase : (p : ℝ)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr hpR
  let C : ℝ := (1 - (p : ℝ)⁻¹)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr hbase)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hbase
  have hsmall : ((p : ℝ)⁻¹) ^ M * C < ε := (lt_div_iff₀ hC).mp hM
  obtain ⟨n, N, num, num', hn, hnM, hdet, hleft, hleftSmall, hright, hdecrease⟩ :=
    continuedFraction_large_gap_pair hirr M
  have hnN : n ≤ N := by omega
  obtain ⟨u, v, hpos, herr, huerr⟩ := floorSeries_integer_approximation hp hq hθ
    hn hnN hdet hleft hleftSmall hright hdecrease
  have hdecay : ((p : ℝ)⁻¹) ^ (N - n) * C ≤ ((p : ℝ)⁻¹) ^ M * C :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) hbase.le (by omega)) hC.le
  exact ⟨u, v, ne_of_gt hpos, (herr.trans hdecay).trans_lt hsmall,
    (huerr.trans hdecay).trans_lt hsmall⟩

theorem floorSeries_no_quadratic {p q : ℕ} (hp : 1 < p) (hq : 1 < q)
    {θ : ℝ} (hθ : 0 ≤ θ) (hirr : Irrational θ) {a b c : ℤ} (ha : a ≠ 0) :
    (a : ℝ) * (floorSeriesValue p q θ 0) ^ 2 + b * floorSeriesValue p q θ 0 + c ≠ 0 :=
  no_quadratic_of_integer_linear_approximations
    (floorSeries_integer_approximations hp hq hθ hirr) ha

end Erdos269Proof

end

/- Inlined local module ScaledSeries. -/
section


/-! Reindexing the exact target series by all positive smooth integers. -/

namespace Erdos269Proof

theorem series_eq_smooth_tsum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hcard : 2 ≤ P.card) :
    Erdos269.series (P : Set ℕ) = 1 +
      ∑' n : {n : ℕ // Erdos269.HasPrimeFactorsIn (P : Set ℕ) n},
        (1 : ℝ) / clockProduct P n.val := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
  have hp' := hP p hp
  let f : ℕ → {n : ℕ // Erdos269.HasPrimeFactorsIn (P : Set ℕ) n} :=
    fun k => ⟨Erdos269.a (P : Set ℕ) k, sequence_smooth hp' hp k⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact (sequence_strictMono hp' hp).injective (congrArg Subtype.val hij)
    · intro n
      obtain ⟨k, hk⟩ := Nat.subset_range_nth (p := Erdos269.HasPrimeFactorsIn (P : Set ℕ)) n.property
      exact ⟨k, Subtype.ext hk⟩
  let e := Equiv.ofBijective f hf
  rw [series_empty_prefix hP hcard]
  congr 1
  have hterms : (fun k : ℕ => (1 : ℝ) / Erdos269.partialLcm (P : Set ℕ) (k + 1)) =
      (fun k : ℕ => (1 : ℝ) / clockProduct P (f k).val) := by
    funext k
    rw [partialLcm_at_sequence_eq_clockProduct hP hp]
  rw [hterms]
  exact e.tsum_eq (fun n => (1 : ℝ) / clockProduct P n.val)

end Erdos269Proof

end

/- Inlined local module PrivateTwoPrime. -/
section


/- Public two-prime algebra. Locally replayed from wcook04/plectis-erdos,
revision a25cb360bef8dd818dde14b5fb752244304af354. The Hecke-Mahler
transcendence theorem remains an explicit hypothesis. -/
section
namespace ErdosProblems.Erdos269.PaperR7

open Polynomial

/-- Exact value named `A` on the page; this definition makes no arithmetic assertion. -/
noncomputable def twoPrimeHeckeValue (p q : ℕ) : ℝ :=
  ∑' n : ℕ, ((p : ℝ)⁻¹) ^ n *
    ((q : ℝ)⁻¹) ^ ⌊(n : ℝ) * Real.logb q p⌋₊

private theorem transcendental_polynomial_image_of_coeff
    {A : ℝ} (hA : Transcendental ℚ A) (f : ℚ[X])
    (n : ℕ) (hn : 0 < n) (hcoeff : f.coeff n ≠ 0) :
    Transcendental ℚ (Polynomial.aeval A f) := by
  have hf : f ≠ 0 := by
    intro h
    apply hcoeff
    simp [h]
  have hdeg : f.natDegree ≠ 0 := by
    intro h
    apply hcoeff
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  exact hA.aeval f hdeg
    (mem_nonZeroDivisors_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf))

noncomputable def distinctValuePolynomial (p q : ℚ) : ℚ[X] :=
  C ((q - p) / (q - 1)) * X + C (p / (q - 1))

noncomputable def repeatedValuePolynomial (p q : ℚ) : ℚ[X] :=
  C ((p + q - 1) / (q - 1)) * X - C ((p - 1) / (q - 1)) * X ^ 2

/-- Algebraic reduction only. In particular `hA`, `hD`, `hR` are not discharged. -/
theorem two_prime_transcendence_from_analytic_inputs
    (p q : ℚ) (hp : 1 < p) (hq : 1 < q) (hpq : p ≠ q)
    (A D R : ℝ) (hA : Transcendental ℚ A)
    (hD : D = (((q : ℝ) - p) * A + p) / ((q : ℝ) - 1))
    (hR : R = (((p : ℝ) + q - 1) * A - ((p : ℝ) - 1) * A ^ 2) /
      ((q : ℝ) - 1)) :
    Transcendental ℚ D ∧ Transcendental ℚ R := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hp)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hq)
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hDc : (distinctValuePolynomial p q).coeff 1 ≠ 0 := by
    simpa [distinctValuePolynomial] using div_ne_zero hqp hq1
  have hRc : (repeatedValuePolynomial p q).coeff 2 ≠ 0 := by
    simpa [repeatedValuePolynomial] using neg_ne_zero.mpr (div_ne_zero hp1 hq1)
  have hDt := transcendental_polynomial_image_of_coeff hA
    (distinctValuePolynomial p q) 1 (by norm_num) hDc
  have hRt := transcendental_polynomial_image_of_coeff hA
    (repeatedValuePolynomial p q) 2 (by norm_num) hRc
  have heD : Polynomial.aeval A (distinctValuePolynomial p q) = D := by
    rw [hD]
    simp [distinctValuePolynomial]
    push_cast
    ring
  have heR : Polynomial.aeval A (repeatedValuePolynomial p q) = R := by
    rw [hR]
    simp [repeatedValuePolynomial]
    push_cast
    ring
  exact ⟨heD ▸ hDt, heR ▸ hRt⟩


end ErdosProblems.Erdos269.PaperR7

end
section

/-!
# Erdős #269: both two-prime running-LCM sums

This file transcribes the two-prime objects of the short paper's
`res:two-prime-transcendence` and of the long paper's `long269:res:lead-two-prime`
and proves everything those statements assert except one outerWord value theorem.

* `runningLcm p q x` is the literal least common multiple of the `{p,q}`-smooth
  numbers not exceeding `x`; `runningLcm_eq_twoPrimeHeight` identifies it with the
  product of the two maximal pure prime powers.
* `repeatedSum p q` is `R_{p,q}`: the reciprocal running LCM summed at every
  positive `{p,q}`-smooth integer.  `distinctSum p q` is `D_{p,q}`: each distinct
  running LCM counted once.
* `two_prime_affine_and_quadratic` proves the paper's displayed identities
  `eq:two-prime-affine`, with `A` the paper's boundary value
  `ErdosProblems.Erdos269.PaperR7.twoPrimeHeckeValue`.
* `two_prime_sums_transcendental` and `two_prime_transcendence` conclude that both
  values are transcendental.

The only undischarged input is `BugeaudLaurentTranscendence`, the theorem of
Bugeaud and Laurent (Theorem 1.1) in the case `ρ = 0` due to Loxton and van der
Poorten (Theorem 8, p. 40), that the Hecke--Mahler series takes transcendental
values.  It is carried as one explicit named hypothesis, stated in the generality
in which the paper cites it; all of its side conditions for the pair `(1/p, 1/q)`,
including irrationality of the slope `θ = log p / log q`, are proved here.
-/

namespace ErdosProblems.Erdos269.PaperCompleteR21

open Polynomial
open scoped BigOperators

noncomputable section

/-! ## The `{p,q}`-smooth numbers and their running least common multiple -/

/-- The positive `{p,q}`-smooth integers. -/
def SmoothSet (p q : ℕ) : Set ℕ := {n : ℕ | 0 < n ∧ ∃ i j : ℕ, n = p ^ i * q ^ j}

/-- The product of the two maximal pure prime powers not exceeding `x`. -/
def twoPrimeHeight (p q x : ℕ) : ℕ := p ^ Nat.log p x * q ^ Nat.log q x

/-- The exponent pairs of the actual `{p,q}`-smooth initial segment up to `x`. -/
def smoothPrefixPairs (p q x : ℕ) : Finset (ℕ × ℕ) :=
  (((Finset.range (Nat.log p x + 1)) ×ˢ (Finset.range (Nat.log q x + 1))).filter
    fun e => p ^ e.1 * q ^ e.2 ≤ x)

/-- The literal running least common multiple of the `{p,q}`-smooth numbers `≤ x`. -/
def runningLcm (p q x : ℕ) : ℕ :=
  (smoothPrefixPairs p q x).lcm fun e => p ^ e.1 * q ^ e.2

private theorem pow_le_of_smooth_le {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {i j x : ℕ}
    (h : p ^ i * q ^ j ≤ x) : p ^ i ≤ x ∧ q ^ j ≤ x := by
  have h1 : (1 : ℕ) ≤ p ^ i := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne')
  have h2 : (1 : ℕ) ≤ q ^ j := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hq.ne')
  constructor
  · calc p ^ i = p ^ i * 1 := (mul_one _).symm
      _ ≤ p ^ i * q ^ j := Nat.mul_le_mul le_rfl h2
      _ ≤ x := h
  · calc q ^ j = 1 * q ^ j := (one_mul _).symm
      _ ≤ p ^ i * q ^ j := Nat.mul_le_mul h1 le_rfl
      _ ≤ x := h

theorem mem_smoothPrefixPairs {p q x : ℕ} (hp : 1 < p) (hq : 1 < q) {e : ℕ × ℕ} :
    e ∈ smoothPrefixPairs p q x ↔ p ^ e.1 * q ^ e.2 ≤ x := by
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2
  · intro hle
    obtain ⟨h1, h2⟩ := pow_le_of_smooth_le (by omega : 0 < p) (by omega : 0 < q) hle
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hle⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp h1))
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq h2))

/-- The paper's running-LCM identity in the two-prime case: the running least
common multiple of the smooth initial segment is the product of the two maximal pure
prime powers. -/
theorem runningLcm_eq_twoPrimeHeight {p q x : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hx : x ≠ 0) :
    runningLcm p q x = twoPrimeHeight p q x := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  refine Nat.dvd_antisymm ?_ ?_
  · apply Finset.lcm_dvd
    intro e he
    have hle := (mem_smoothPrefixPairs hp1 hq1).mp he
    obtain ⟨h1, h2⟩ := pow_le_of_smooth_le (by omega : 0 < p) (by omega : 0 < q) hle
    exact mul_dvd_mul (pow_dvd_pow p (Nat.le_log_of_pow_le hp1 h1))
      (pow_dvd_pow q (Nat.le_log_of_pow_le hq1 h2))
  · have hpmem : (Nat.log p x, 0) ∈ smoothPrefixPairs p q x := by
      rw [mem_smoothPrefixPairs hp1 hq1]
      simpa using Nat.pow_log_le_self p hx
    have hqmem : (0, Nat.log q x) ∈ smoothPrefixPairs p q x := by
      rw [mem_smoothPrefixPairs hp1 hq1]
      simpa using Nat.pow_log_le_self q hx
    have hpd : p ^ Nat.log p x ∣ runningLcm p q x := by
      simpa [runningLcm] using
        Finset.dvd_lcm (f := fun e : ℕ × ℕ => p ^ e.1 * q ^ e.2) hpmem
    have hqd : q ^ Nat.log q x ∣ runningLcm p q x := by
      simpa [runningLcm] using
        Finset.dvd_lcm (f := fun e : ℕ × ℕ => p ^ e.1 * q ^ e.2) hqmem
    exact (Nat.coprime_pow_primes _ _ hp hq hpq).mul_dvd_of_dvd_of_dvd hpd hqd

/-! ## Integer logarithms at smooth points -/

theorem log_mul_pow {b : ℕ} (hb : 1 < b) {m : ℕ} (hm : m ≠ 0) (i : ℕ) :
    Nat.log b (m * b ^ i) = Nat.log b m + i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hmi : m * b ^ i ≠ 0 := Nat.mul_ne_zero hm (pow_ne_zero _ (by omega))
    calc Nat.log b (m * b ^ (i + 1)) = Nat.log b (m * b ^ i * b) := by
          congr 1
          ring
      _ = Nat.log b (m * b ^ i) + 1 := Nat.log_mul_base hb hmi
      _ = Nat.log b m + i + 1 := by rw [ih]
      _ = Nat.log b m + (i + 1) := by omega

theorem log_left_smooth {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (i j : ℕ) :
    Nat.log p (p ^ i * q ^ j) = i + Nat.log p (q ^ j) := by
  have h : p ^ i * q ^ j = q ^ j * p ^ i := by ring
  rw [h, log_mul_pow hp (pow_ne_zero _ (by omega : q ≠ 0)) i]
  omega

theorem log_right_smooth {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (i j : ℕ) :
    Nat.log q (p ^ i * q ^ j) = Nat.log q (p ^ i) + j :=
  log_mul_pow hq (pow_ne_zero _ (by omega : p ≠ 0)) j

/-- `m_n = ⌊n θ⌋`: the exponent of the largest power of `q` not exceeding `p ^ n`. -/
def qExp (p q n : ℕ) : ℕ := Nat.log q (p ^ n)

/-- `⌊j / θ⌋`: the exponent of the largest power of `p` not exceeding `q ^ j`. -/
def pExp (p q j : ℕ) : ℕ := Nat.log p (q ^ j)

theorem qExp_zero (p q : ℕ) : qExp p q 0 = 0 := by simp [qExp]

theorem pExp_zero (p q : ℕ) : pExp p q 0 = 0 := by simp [pExp]

theorem qExp_mono {p q : ℕ} (hp : 0 < p) {m n : ℕ} (h : m ≤ n) :
    qExp p q m ≤ qExp p q n :=
  Nat.log_mono_right (Nat.pow_le_pow_right hp h)

theorem pExp_mono {q : ℕ} (hq : 0 < q) {p m n : ℕ} (h : m ≤ n) :
    pExp p q m ≤ pExp p q n :=
  Nat.log_mono_right (Nat.pow_le_pow_right hq h)

/-- The outer-product form of the two-prime kernel: the reciprocal running value
at `p ^ i q ^ j` splits into a factor depending on `i` and one depending on `j`. -/
theorem twoPrimeHeight_smooth {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (i j : ℕ) :
    twoPrimeHeight p q (p ^ i * q ^ j)
      = (p ^ i * q ^ qExp p q i) * (p ^ pExp p q j * q ^ j) := by
  simp only [twoPrimeHeight, qExp, pExp, log_left_smooth hp hq, log_right_smooth hp hq,
    pow_add]
  ring

theorem twoPrimeHeight_pow_left {p q : ℕ} (hp : 1 < p) (a : ℕ) :
    twoPrimeHeight p q (p ^ a) = p ^ a * q ^ qExp p q a := by
  simp [twoPrimeHeight, qExp, Nat.log_pow hp]

theorem twoPrimeHeight_pow_right {p q : ℕ} (hq : 1 < q) (b : ℕ) :
    twoPrimeHeight p q (q ^ b) = p ^ pExp p q b * q ^ b := by
  simp [twoPrimeHeight, pExp, Nat.log_pow hq]

/-! ## The exact combinatorics of the jump indices -/

private theorem mul_lt_mul_nat {a b c d : ℕ} (h1 : a < c) (h2 : b < d) : a * b < c * d := by
  nlinarith

private theorem mul_lt_mul_nat' {a b c d : ℕ} (h1 : a < c) (h2 : b ≤ d) (hb : 0 < b) :
    a * b < c * d := by
  nlinarith

theorem pow_ne_pow_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) : p ^ a ≠ q ^ b := fun h =>
  hpq (Nat.Prime.pow_inj' hp hq ha hb h).1

/-- Both halves of the paper's statement that exactly one power of `q` lies
strictly between `p ^ n` and `p ^ (n+1)` when `n = ⌊j/θ⌋`: with `j = b + 1`,
`m_n = b` and `δ_n = 1`. -/
theorem qExp_pExp_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (b : ℕ) :
    qExp p q (pExp p q (b + 1)) = b ∧ qExp p q (pExp p q (b + 1) + 1) = b + 1 := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  simp only [qExp, pExp]
  set n := Nat.log p (q ^ (b + 1)) with hn
  have hqpow : q ^ (b + 1) ≠ 0 := pow_ne_zero _ (by omega)
  have hle : p ^ n ≤ q ^ (b + 1) := by
    rw [hn]
    exact Nat.pow_log_le_self p hqpow
  have hlt : q ^ (b + 1) < p ^ (n + 1) := by
    rw [hn]
    exact Nat.lt_pow_succ_log_self hp1 _
  have hppos : 0 < p ^ n := pow_pos (by omega) _
  have hstrict : p ^ n < q ^ (b + 1) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, pow_zero]
      calc (1 : ℕ) < q := hq1
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    · exact lt_of_le_of_ne hle (pow_ne_pow_of_ne hp hq hne (by omega) (by omega))
  have hlow : q ^ b ≤ p ^ n := by
    by_contra hcon
    push_neg at hcon
    have hkey : p ^ (n + 1) < q ^ (b + 1) := by
      calc p ^ (n + 1) = p * p ^ n := by ring
        _ < q * q ^ b := mul_lt_mul_nat hpq hcon
        _ = q ^ (b + 1) := by ring
    omega
  refine ⟨Nat.log_eq_of_pow_le_of_lt_pow hlow hstrict, ?_⟩
  refine Nat.log_eq_of_pow_le_of_lt_pow (le_of_lt hlt) ?_
  calc p ^ (n + 1) = p * p ^ n := by ring
    _ < q * q ^ (b + 1) := mul_lt_mul_nat' hpq (le_of_lt hstrict) hppos
    _ = q ^ (b + 1 + 1) := by ring

/-- The converse selection: whenever the `q`-exponent jumps between `p ^ n` and
`p ^ (n+1)`, the power `q ^ (m_n + 1)` is the one lying in that gap. -/
theorem pExp_qExp_succ {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) {n : ℕ}
    (hjump : qExp p q (n + 1) ≠ qExp p q n) :
    pExp p q (qExp p q n + 1) = n := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  simp only [qExp, pExp] at hjump ⊢
  set b := Nat.log q (p ^ n) with hb
  have hppow : p ^ n ≠ 0 := pow_ne_zero _ (by omega)
  have hppow' : p ^ (n + 1) ≠ 0 := pow_ne_zero _ (by omega)
  have hple : q ^ b ≤ p ^ n := by
    rw [hb]
    exact Nat.pow_log_le_self q hppow
  have hplt : p ^ n < q ^ (b + 1) := by
    rw [hb]
    exact Nat.lt_pow_succ_log_self hq1 _
  have hmono : b ≤ Nat.log q (p ^ (n + 1)) := by
    rw [hb]
    exact Nat.log_mono_right (Nat.pow_le_pow_right (by omega) (by omega))
  have hge : b + 1 ≤ Nat.log q (p ^ (n + 1)) := by omega
  have hqle : q ^ (b + 1) ≤ p ^ (n + 1) :=
    le_trans (Nat.pow_le_pow_right (by omega) hge) (Nat.pow_log_le_self q hppow')
  have hqlt : q ^ (b + 1) < p ^ (n + 1) :=
    lt_of_le_of_ne hqle (pow_ne_pow_of_ne hq hp (Ne.symm hne) (by omega) (by omega))
  exact Nat.log_eq_of_pow_le_of_lt_pow (le_of_lt hplt) hqlt

/-! ## Unique factorisation of the smooth monoid -/

theorem smoothVal_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Function.Injective (fun e : ℕ × ℕ => p ^ e.1 * q ^ e.2) := by
  have hexp : ∀ i i' j j' : ℕ, p ^ i * q ^ j = p ^ i' * q ^ j' → i ≤ i' → i = i' := by
    intro i i' j j' h hle
    by_contra hne
    have hlt : i < i' := lt_of_le_of_ne hle hne
    have hdvd : p ^ i * p ∣ p ^ i * q ^ j := by
      rw [h]
      calc p ^ i * p = p ^ (i + 1) := by ring
        _ ∣ p ^ i' := pow_dvd_pow p hlt
        _ ∣ p ^ i' * q ^ j' := Dvd.intro _ rfl
    have hpi : (0 : ℕ) < p ^ i := pow_pos hp.pos i
    have hpdvd : p ∣ q ^ j := (mul_dvd_mul_iff_left (a := p ^ i) (by omega)).mp hdvd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hpdvd))
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only at h
  have hii : i = i' := by
    rcases le_total i i' with hle | hle
    · exact hexp i i' j j' h hle
    · exact (hexp i' i j' j h.symm hle).symm
  subst hii
  have hqq : q ^ j = q ^ j' := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h
  have hjj := Nat.pow_right_injective hq.two_le hqq
  simp [hjj]

theorem smoothSet_eq_range {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    SmoothSet p q = Set.range (fun e : ℕ × ℕ => p ^ e.1 * q ^ e.2) := by
  ext n
  constructor
  · rintro ⟨-, i, j, rfl⟩
    exact ⟨(i, j), rfl⟩
  · rintro ⟨⟨i, j⟩, rfl⟩
    exact ⟨Nat.mul_pos (pow_pos hp i) (pow_pos hq j), i, j, rfl⟩

theorem smoothSet_comm (p q : ℕ) : SmoothSet p q = SmoothSet q p := by
  ext n
  constructor
  · rintro ⟨hn, i, j, rfl⟩
    exact ⟨hn, j, i, by ring⟩
  · rintro ⟨hn, i, j, rfl⟩
    exact ⟨hn, j, i, by ring⟩

/-! ## The two sums of the paper -/

/-- `R_{p,q}`: the reciprocal running LCM summed at every positive
`{p,q}`-smooth integer. -/
def repeatedSum (p q : ℕ) : ℝ :=
  ∑' n : SmoothSet p q, ((runningLcm p q (n : ℕ) : ℝ))⁻¹

/-- The distinct values taken by the running LCM on the positive smooth integers. -/
def runningLcmValues (p q : ℕ) : Set ℕ := (runningLcm p q) '' SmoothSet p q

/-- `D_{p,q}`: each distinct running LCM counted once. -/
def distinctSum (p q : ℕ) : ℝ :=
  ∑' H : runningLcmValues p q, (((H : ℕ) : ℝ))⁻¹

/-! ## The two component series -/

/-- The reciprocal running value at the pure power `p ^ n`, that is `x^n y^{m_n}`. -/
def aTerm (p q n : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ n * ((q : ℝ)⁻¹) ^ qExp p q n

/-- The reciprocal running value at the pure power `q ^ j`, that is
`x^{⌊j/θ⌋} y^j`. -/
def cTerm (p q j : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ pExp p q j * ((q : ℝ)⁻¹) ^ j

theorem aTerm_nonneg (p q n : ℕ) : 0 ≤ aTerm p q n := by
  unfold aTerm
  positivity

theorem cTerm_nonneg (p q j : ℕ) : 0 ≤ cTerm p q j := by
  unfold cTerm
  positivity

theorem aTerm_zero (p q : ℕ) : aTerm p q 0 = 1 := by simp [aTerm, qExp_zero]

theorem cTerm_zero (p q : ℕ) : cTerm p q 0 = 1 := by simp [cTerm, pExp_zero]

theorem aTerm_eq_inv {p q : ℕ} (n : ℕ) :
    aTerm p q n = (((p : ℝ) ^ n * (q : ℝ) ^ qExp p q n))⁻¹ := by
  rw [aTerm, mul_inv, inv_pow, inv_pow]

theorem cTerm_eq_inv {p q : ℕ} (j : ℕ) :
    cTerm p q j = (((p : ℝ) ^ pExp p q j * (q : ℝ) ^ j))⁻¹ := by
  rw [cTerm, mul_inv, inv_pow, inv_pow]

private theorem inv_lt_one_nat {p : ℕ} (hp : 1 < p) : ((p : ℝ))⁻¹ < 1 := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h : (1 : ℝ) / (p : ℝ) < 1 := by
    rw [div_lt_one hp0]
    exact hp1
  simpa [one_div] using h

private theorem inv_nonneg_nat (p : ℕ) : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := by positivity

theorem summable_aTerm {p q : ℕ} (hp : 1 < p) (hq : 1 < q) : Summable (aTerm p q) := by
  refine Summable.of_nonneg_of_le (fun n => aTerm_nonneg p q n) (fun n => ?_)
    (summable_geometric_of_lt_one (inv_nonneg_nat p) (inv_lt_one_nat hp))
  have hle : ((q : ℝ)⁻¹) ^ qExp p q n ≤ 1 :=
    pow_le_one₀ (inv_nonneg_nat q) (le_of_lt (inv_lt_one_nat hq))
  calc aTerm p q n = ((p : ℝ)⁻¹) ^ n * ((q : ℝ)⁻¹) ^ qExp p q n := rfl
    _ ≤ ((p : ℝ)⁻¹) ^ n * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((p : ℝ)⁻¹) ^ n := mul_one _

theorem summable_cTerm {p q : ℕ} (hp : 1 < p) (hq : 1 < q) : Summable (cTerm p q) := by
  refine Summable.of_nonneg_of_le (fun j => cTerm_nonneg p q j) (fun j => ?_)
    (summable_geometric_of_lt_one (inv_nonneg_nat q) (inv_lt_one_nat hq))
  have hle : ((p : ℝ)⁻¹) ^ pExp p q j ≤ 1 :=
    pow_le_one₀ (inv_nonneg_nat p) (le_of_lt (inv_lt_one_nat hp))
  calc cTerm p q j = ((p : ℝ)⁻¹) ^ pExp p q j * ((q : ℝ)⁻¹) ^ j := rfl
    _ ≤ 1 * ((q : ℝ)⁻¹) ^ j := mul_le_mul_of_nonneg_right hle (by positivity)
    _ = ((q : ℝ)⁻¹) ^ j := one_mul _

theorem summable_cTerm_succ {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    Summable (fun b : ℕ => cTerm p q (b + 1)) :=
  (summable_nat_add_iff 1).mpr (summable_cTerm hp hq)

/-! ## `R = A (1 + B)` -/

theorem repeatedSum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    repeatedSum p q = (∑' n : ℕ, aTerm p q n) * (∑' j : ℕ, cTerm p q j) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hset := smoothSet_eq_range (p := p) (q := q) (by omega) (by omega)
  have hinj := smoothVal_injective hp hq hpq
  have hstep : repeatedSum p q = ∑' e : ℕ × ℕ, aTerm p q e.1 * cTerm p q e.2 := by
    unfold repeatedSum
    rw [hset, tsum_range (fun n : ℕ => ((runningLcm p q n : ℝ))⁻¹) hinj]
    refine tsum_congr fun e => ?_
    show ((runningLcm p q (p ^ e.1 * q ^ e.2) : ℝ))⁻¹ = aTerm p q e.1 * cTerm p q e.2
    have hne : p ^ e.1 * q ^ e.2 ≠ 0 :=
      (Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) _)).ne'
    rw [runningLcm_eq_twoPrimeHeight hp hq hpq hne, twoPrimeHeight_smooth hp1 hq1,
      aTerm_eq_inv, cTerm_eq_inv]
    push_cast
    rw [← mul_inv]
  rw [hstep]
  exact (Summable.tsum_mul_tsum (summable_aTerm hp1 hq1) (summable_cTerm hp1 hq1)
    (Summable.mul_of_nonneg (summable_aTerm hp1 hq1) (summable_cTerm hp1 hq1)
      (fun n => aTerm_nonneg p q n) (fun j => cTerm_nonneg p q j))).symm

theorem cSum_eq_one_add {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    (∑' j : ℕ, cTerm p q j) = 1 + ∑' b : ℕ, cTerm p q (b + 1) := by
  rw [(summable_cTerm hp hq).tsum_eq_zero_add, cTerm_zero]

/-! ## `D = A + B` -/

/-- The running value at the `a`-th pure power of `p`. -/
def jumpLeft (p q a : ℕ) : ℕ := twoPrimeHeight p q (p ^ a)

/-- The running value at the `(b+1)`-st pure power of `q`. -/
def jumpRight (p q b : ℕ) : ℕ := twoPrimeHeight p q (q ^ (b + 1))

theorem jumpLeft_injective {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    Function.Injective (jumpLeft p q) := by
  have hmono : StrictMono (jumpLeft p q) := by
    apply strictMono_nat_of_lt_succ
    intro a
    simp only [jumpLeft, twoPrimeHeight_pow_left hp]
    have h1 : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp (by omega)
    have h2 : q ^ qExp p q a ≤ q ^ qExp p q (a + 1) :=
      Nat.pow_le_pow_right (by omega) (qExp_mono (by omega) (by omega))
    have h3 : 0 < q ^ qExp p q a := pow_pos (by omega) _
    exact mul_lt_mul_nat' h1 h2 h3
  exact hmono.injective

theorem jumpRight_injective {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    Function.Injective (jumpRight p q) := by
  have hmono : StrictMono (jumpRight p q) := by
    apply strictMono_nat_of_lt_succ
    intro b
    simp only [jumpRight, twoPrimeHeight_pow_right hq]
    have h1 : q ^ (b + 1) < q ^ (b + 1 + 1) := Nat.pow_lt_pow_right hq (by omega)
    have h2 : p ^ pExp p q (b + 1) ≤ p ^ pExp p q (b + 1 + 1) :=
      Nat.pow_le_pow_right (by omega) (pExp_mono (by omega) (by omega))
    have h3 : 0 < p ^ pExp p q (b + 1) := pow_pos (by omega) _
    calc p ^ pExp p q (b + 1) * q ^ (b + 1)
        = q ^ (b + 1) * p ^ pExp p q (b + 1) := by ring
      _ < q ^ (b + 1 + 1) * p ^ pExp p q (b + 1 + 1) := mul_lt_mul_nat' h1 h2 h3
      _ = p ^ pExp p q (b + 1 + 1) * q ^ (b + 1 + 1) := by ring
  exact hmono.injective

/-- The paper's identification of the distinct running values: they are exactly
the values at `1` and the positive powers of the two primes. -/
theorem runningLcmValues_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    runningLcmValues p q =
      Set.range (jumpLeft p q) ∪ Set.range (jumpRight p q) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  ext H
  constructor
  · rintro ⟨n, hn, rfl⟩
    have hnpos : 0 < n := hn.1
    have hne : n ≠ 0 := by omega
    rw [runningLcm_eq_twoPrimeHeight hp hq hpq hne]
    have hpa : p ^ Nat.log p n ≤ n := Nat.pow_log_le_self p hne
    have hqb : q ^ Nat.log q n ≤ n := Nat.pow_log_le_self q hne
    rcases Nat.lt_or_ge (p ^ Nat.log p n) (q ^ Nat.log q n) with hcase | hcase
    · right
      have hbpos : 0 < Nat.log q n := by
        by_contra hb0
        have hb : Nat.log q n = 0 := by omega
        rw [hb, pow_zero] at hcase
        have h1 : (1 : ℕ) ≤ p ^ Nat.log p n :=
          Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
        omega
      refine ⟨Nat.log q n - 1, ?_⟩
      have hbb : Nat.log q n - 1 + 1 = Nat.log q n := by omega
      have hlog : Nat.log p (q ^ Nat.log q n) = Nat.log p n :=
        le_antisymm (Nat.log_mono_right hqb) (Nat.le_log_of_pow_le hp1 (le_of_lt hcase))
      simp only [jumpRight, hbb, twoPrimeHeight, Nat.log_pow hq1, hlog]
    · left
      refine ⟨Nat.log p n, ?_⟩
      have hlog : Nat.log q (p ^ Nat.log p n) = Nat.log q n :=
        le_antisymm (Nat.log_mono_right hpa) (Nat.le_log_of_pow_le hq1 hcase)
      simp only [jumpLeft, twoPrimeHeight, Nat.log_pow hp1, hlog]
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨p ^ a, ⟨pow_pos (by omega) a, a, 0, by ring⟩,
        runningLcm_eq_twoPrimeHeight hp hq hpq (pow_ne_zero _ (by omega))⟩
    · exact ⟨q ^ (b + 1), ⟨pow_pos (by omega) _, 0, b + 1, by ring⟩,
        runningLcm_eq_twoPrimeHeight hp hq hpq (pow_ne_zero _ (by omega))⟩

private theorem summable_on_range {g : ℕ → ℕ} (hg : Function.Injective g)
    (h : Summable fun a : ℕ => ((g a : ℝ))⁻¹) :
    Summable ((fun n : ℕ => ((n : ℝ))⁻¹) ∘ ((↑) : Set.range g → ℕ)) := by
  refine ((Equiv.ofInjective g hg).summable_iff
    (f := (fun n : ℕ => ((n : ℝ))⁻¹) ∘ ((↑) : Set.range g → ℕ))).mp ?_
  simpa [Function.comp_def] using h

theorem jumpLeft_inv {p q : ℕ} (hp : 1 < p) (a : ℕ) :
    ((jumpLeft p q a : ℝ))⁻¹ = aTerm p q a := by
  rw [jumpLeft, twoPrimeHeight_pow_left hp, aTerm_eq_inv]
  push_cast
  ring

theorem jumpRight_inv {p q : ℕ} (hq : 1 < q) (b : ℕ) :
    ((jumpRight p q b : ℝ))⁻¹ = cTerm p q (b + 1) := by
  rw [jumpRight, twoPrimeHeight_pow_right hq, cTerm_eq_inv]
  push_cast
  ring

theorem distinctSum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    distinctSum p q = (∑' n : ℕ, aTerm p q n) + ∑' b : ℕ, cTerm p q (b + 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  have hLinj : Function.Injective (jumpLeft p q) := jumpLeft_injective hp1 hq1
  have hRinj : Function.Injective (jumpRight p q) := jumpRight_injective hp1 hq1
  have hdisj : Disjoint (Set.range (jumpLeft p q)) (Set.range (jumpRight p q)) := by
    rw [Set.disjoint_left]
    rintro H ⟨a, rfl⟩ ⟨b, hb⟩
    rw [jumpLeft, jumpRight, twoPrimeHeight_pow_left hp1,
      twoPrimeHeight_pow_right hq1] at hb
    have hpair := smoothVal_injective hp hq hne (a₁ := (pExp p q (b + 1), b + 1))
      (a₂ := (a, qExp p q a)) (by simpa using hb)
    have h2 : b + 1 = qExp p q a := congrArg Prod.snd hpair
    have h1 : pExp p q (b + 1) = a := congrArg Prod.fst hpair
    have h3 := (qExp_pExp_succ hp hq hpq b).1
    rw [h1] at h3
    omega
  have hsA : Summable ((fun n : ℕ => ((n : ℝ))⁻¹) ∘
      ((↑) : Set.range (jumpLeft p q) → ℕ)) := by
    refine summable_on_range hLinj ?_
    exact (summable_aTerm hp1 hq1).congr fun a => (jumpLeft_inv hp1 a).symm
  have hsB : Summable ((fun n : ℕ => ((n : ℝ))⁻¹) ∘
      ((↑) : Set.range (jumpRight p q) → ℕ)) := by
    refine summable_on_range hRinj ?_
    exact (summable_cTerm_succ hp1 hq1).congr fun b => (jumpRight_inv hq1 b).symm
  unfold distinctSum
  rw [runningLcmValues_eq hp hq hne, Summable.tsum_union_disjoint hdisj hsA hsB,
    tsum_range (fun n : ℕ => ((n : ℝ))⁻¹) hLinj,
    tsum_range (fun n : ℕ => ((n : ℝ))⁻¹) hRinj]
  congr 1
  · exact tsum_congr fun a => jumpLeft_inv hp1 a
  · exact tsum_congr fun b => jumpRight_inv hq1 b

/-! ## The telescoping identity `A - 1 - x A = x (y-1) B / y` -/

/-- The shifted series `x^n y^{m_{n+1}}`. -/
def sTerm (p q n : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ n * ((q : ℝ)⁻¹) ^ qExp p q (n + 1)

/-- The telescoping difference `x^n (y^{m_n} - y^{m_{n+1}})`. -/
def dTerm (p q n : ℕ) : ℝ := aTerm p q n - sTerm p q n

theorem summable_sTerm {p q : ℕ} (hp : 1 < p) (hq : 1 < q) : Summable (sTerm p q) := by
  refine Summable.of_nonneg_of_le (fun n => by unfold sTerm; positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (inv_nonneg_nat p) (inv_lt_one_nat hp))
  have hle : ((q : ℝ)⁻¹) ^ qExp p q (n + 1) ≤ 1 :=
    pow_le_one₀ (inv_nonneg_nat q) (le_of_lt (inv_lt_one_nat hq))
  calc sTerm p q n = ((p : ℝ)⁻¹) ^ n * ((q : ℝ)⁻¹) ^ qExp p q (n + 1) := rfl
    _ ≤ ((p : ℝ)⁻¹) ^ n * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = ((p : ℝ)⁻¹) ^ n := mul_one _

theorem sSum_eq {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    (∑' n : ℕ, sTerm p q n) = (p : ℝ) * ((∑' n : ℕ, aTerm p q n) - 1) := by
  have hp0 : ((p : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    exact ne_of_gt h
  have hshift : (∑' n : ℕ, aTerm p q (n + 1))
      = ((p : ℝ)⁻¹) * ∑' n : ℕ, sTerm p q n := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    unfold aTerm sTerm
    ring
  have hsplit : (∑' n : ℕ, aTerm p q n)
      = 1 + ((p : ℝ)⁻¹) * ∑' n : ℕ, sTerm p q n := by
    rw [(summable_aTerm hp hq).tsum_eq_zero_add, aTerm_zero, hshift]
  rw [hsplit, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]

theorem dTerm_support {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Function.support (dTerm p q) ⊆ Set.range (fun b : ℕ => pExp p q (b + 1)) := by
  intro n hn
  simp only [Function.mem_support] at hn
  have hjump : qExp p q (n + 1) ≠ qExp p q n := by
    intro heq
    apply hn
    unfold dTerm aTerm sTerm
    rw [heq]
    ring
  exact ⟨qExp p q n, pExp_qExp_succ hp hq hpq hjump⟩

theorem dSum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∑' n : ℕ, dTerm p q n) = ((q : ℝ) - 1) * ∑' b : ℕ, cTerm p q (b + 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hq0 : ((q : ℝ)) ≠ 0 := by
    have h : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    exact ne_of_gt h
  have hginj : Function.Injective (fun b : ℕ => pExp p q (b + 1)) := by
    intro a b hab
    have ha := (qExp_pExp_succ hp hq hpq a).1
    have hb := (qExp_pExp_succ hp hq hpq b).1
    simp only at hab
    rw [hab] at ha
    omega
  have hreindex := hginj.tsum_eq (f := dTerm p q) (dTerm_support hp hq hpq)
  rw [← hreindex, ← tsum_mul_left]
  refine tsum_congr fun b => ?_
  have h1 := (qExp_pExp_succ hp hq hpq b).1
  have h2 := (qExp_pExp_succ hp hq hpq b).2
  show dTerm p q (pExp p q (b + 1)) = ((q : ℝ) - 1) * cTerm p q (b + 1)
  unfold dTerm aTerm sTerm cTerm
  rw [h1, h2, pow_succ]
  generalize ((q : ℝ))⁻¹ ^ b = Y
  generalize ((p : ℝ))⁻¹ ^ pExp p q (b + 1) = X
  field_simp

theorem bSum_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (∑' b : ℕ, cTerm p q (b + 1))
      = ((p : ℝ) - ((p : ℝ) - 1) * (∑' n : ℕ, aTerm p q n)) / ((q : ℝ) - 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1' : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hsub : (∑' n : ℕ, dTerm p q n)
      = (∑' n : ℕ, aTerm p q n) - ∑' n : ℕ, sTerm p q n := by
    have h := (summable_aTerm hp1 hq1).tsum_sub (summable_sTerm hp1 hq1)
    simpa [dTerm] using h
  have hd := dSum_eq hp hq hpq
  rw [hsub, sSum_eq hp1 hq1] at hd
  field_simp
  linarith

/-! ## The Hecke--Mahler boundary value -/

/-- The Hecke--Mahler series `F_θ(β,α) = ∑_{n≥1} ∑_{k=1}^{⌊nθ⌋} β^n α^k`.  The
outer index runs over all `n ≥ 0`; the inner sum is empty at `n = 0`. -/
def heckeMahlerSeries (θ β α : ℝ) : ℝ :=
  ∑' n : ℕ, ∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) * θ⌋₊, β ^ n * α ^ k

/-- Bugeaud and Laurent, Theorem 1.1, in the case `ρ = 0` due to Loxton and van der
Poorten, Theorem 8, p. 40: the Hecke--Mahler series takes transcendental values at
nonzero algebraic arguments inside the stated region.  This is the one outerWord
input of the two-prime theorem. -/
def BugeaudLaurentTranscendence : Prop :=
  ∀ θ β α : ℝ, Irrational θ → 0 < θ → θ < 1 →
    IsAlgebraic ℚ β → IsAlgebraic ℚ α → β ≠ 0 → α ≠ 0 →
    |β| < 1 → |β| * |α| ^ θ < 1 →
    Transcendental ℚ (heckeMahlerSeries θ β α)

theorem sum_Icc_pow {y : ℝ} (hy : y ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, y ^ k = (y - y ^ (m + 1)) / (1 - y) := by
  have h1y : (1 : ℝ) - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    field_simp
    ring

theorem qExp_eq_floor {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (n : ℕ) :
    qExp p q n = ⌊(n : ℝ) * Real.logb q p⌋₊ := by
  rw [qExp, ← Real.natFloor_logb_natCast q (p ^ n)]
  congr 1
  rw [Nat.cast_pow, Real.logb_pow]

/-- The paper's `A`: the series over the pure powers of `p` is the boundary value
already recorded in the tree. -/
theorem aSum_eq_heckeValue {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    (∑' n : ℕ, aTerm p q n) = PaperR7.twoPrimeHeckeValue p q := by
  refine tsum_congr fun n => ?_
  simp only [aTerm]
  rw [qExp_eq_floor hp hq]

/-- The paper's boundary identity `A = 1/(1-x) - ((1-y)/y) F_θ(x,y)`, in the
normalised form `A = p/(p-1) - (q-1) F`. -/
theorem heckeValue_boundary {p q : ℕ} (hp : 1 < p) (hq : 1 < q) :
    (∑' n : ℕ, aTerm p q n)
      = (p : ℝ) / ((p : ℝ) - 1)
        - ((q : ℝ) - 1) *
          heckeMahlerSeries (Real.logb q p) ((p : ℝ)⁻¹) ((q : ℝ)⁻¹) := by
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp0 : ((p : ℝ)) ≠ 0 := by
    intro h
    rw [h] at hpR
    linarith
  have hq0 : ((q : ℝ)) ≠ 0 := by
    intro h
    rw [h] at hqR
    linarith
  have hp1ne : ((p : ℝ) - 1) ≠ 0 := by
    intro h
    have : (p : ℝ) = 1 := by linarith
    linarith [this]
  have hq1ne : ((q : ℝ) - 1) ≠ 0 := by
    intro h
    have : (q : ℝ) = 1 := by linarith
    linarith [this]
  have hxlt : ((p : ℝ))⁻¹ < 1 := inv_lt_one_nat hp
  have hylt : ((q : ℝ))⁻¹ < 1 := inv_lt_one_nat hq
  have hxnn : (0 : ℝ) ≤ ((p : ℝ))⁻¹ := inv_nonneg_nat p
  have hyne : ((q : ℝ))⁻¹ ≠ 1 := ne_of_lt hylt
  have hgeoS : Summable (fun n : ℕ => ((p : ℝ))⁻¹ ^ n) :=
    summable_geometric_of_lt_one hxnn hxlt
  have hgeo : (∑' n : ℕ, ((p : ℝ))⁻¹ ^ n) = (1 - ((p : ℝ))⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one hxnn hxlt
  have hinner : ∀ n : ℕ,
      (∑ k ∈ Finset.Icc 1 ⌊(n : ℝ) * Real.logb q p⌋₊,
        ((p : ℝ))⁻¹ ^ n * ((q : ℝ))⁻¹ ^ k)
        = ((q : ℝ) - 1)⁻¹ * (((p : ℝ))⁻¹ ^ n - aTerm p q n) := by
    intro n
    rw [← Finset.mul_sum, ← qExp_eq_floor hp hq, sum_Icc_pow hyne]
    unfold aTerm
    rw [pow_succ]
    generalize ((q : ℝ))⁻¹ ^ qExp p q n = Y
    generalize ((p : ℝ))⁻¹ ^ n = X
    have h1y : (1 : ℝ) - ((q : ℝ))⁻¹ ≠ 0 := by
      intro h
      have : ((q : ℝ))⁻¹ = 1 := by linarith
      exact hyne this
    field_simp
  have hF : heckeMahlerSeries (Real.logb q p) ((p : ℝ))⁻¹ ((q : ℝ))⁻¹
      = ((q : ℝ) - 1)⁻¹ * ((1 - ((p : ℝ))⁻¹)⁻¹ - ∑' n : ℕ, aTerm p q n) := by
    unfold heckeMahlerSeries
    rw [tsum_congr hinner, tsum_mul_left]
    congr 1
    rw [hgeoS.tsum_sub (summable_aTerm hp hq), hgeo]
  have hxv : (1 - ((p : ℝ))⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  rw [hF, ← mul_assoc, mul_inv_cancel₀ hq1ne, one_mul, hxv]
  ring

/-! ## Irrationality of the slope -/

theorem irrational_logb_of_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.logb q p) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR
  rintro ⟨r, hr⟩
  have hrv : Real.log (p : ℝ) = (r : ℝ) * Real.log (q : ℝ) := by
    have hrl : (r : ℝ) = Real.log (p : ℝ) / Real.log (q : ℝ) := by
      rw [hr, Real.logb]
    rw [hrl]
    field_simp
  have hrpos : 0 < r := by
    have h : (0 : ℝ) < (r : ℝ) := by nlinarith
    exact_mod_cast h
  have hnumpos : 0 < r.num := Rat.num_pos.mpr hrpos
  have hane : r.num.toNat ≠ 0 := by omega
  have hbne : r.den ≠ 0 := r.den_nz
  have hrq : (r : ℝ) = ((r.num.toNat : ℕ) : ℝ) / ((r.den : ℕ) : ℝ) := by
    rw [show ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) by
      exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_of_nonneg hnumpos.le)]
    rw [← Rat.cast_def]
  have hbR : (0 : ℝ) < ((r.den : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hbne
  have hlogeq : Real.log ((p : ℝ) ^ r.den) = Real.log ((q : ℝ) ^ r.num.toNat) := by
    rw [Real.log_pow, Real.log_pow, hrv, hrq]
    field_simp
  have hppos : (0 : ℝ) < (p : ℝ) ^ r.den := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) ^ r.num.toNat := by positivity
  have hpow : ((p : ℝ)) ^ r.den = ((q : ℝ)) ^ r.num.toNat := by
    calc ((p : ℝ)) ^ r.den = Real.exp (Real.log ((p : ℝ) ^ r.den)) := (Real.exp_log hppos).symm
      _ = Real.exp (Real.log ((q : ℝ) ^ r.num.toNat)) := by rw [hlogeq]
      _ = ((q : ℝ)) ^ r.num.toNat := Real.exp_log hqpos
  have hnat : p ^ r.den = q ^ r.num.toNat := by exact_mod_cast hpow
  exact hpq (Nat.Prime.pow_inj' hp hq hbne hane hnat).1

/-! ## Transcendence -/

private theorem isAlgebraic_ratCast (r : ℚ) : IsAlgebraic ℚ ((r : ℝ)) := by
  refine ⟨Polynomial.X - Polynomial.C r, Polynomial.X_sub_C_ne_zero r, ?_⟩
  simp

private theorem transcendental_affine {F : ℝ} (hF : Transcendental ℚ F) (c d : ℚ)
    (hd : d ≠ 0) : Transcendental ℚ ((d : ℝ) * F + (c : ℝ)) := by
  have h := hF.aeval (Polynomial.C d * Polynomial.X + Polynomial.C c)
    (by rw [Polynomial.natDegree_linear hd]; omega)
    (by
      rw [Polynomial.leadingCoeff_linear hd]
      exact mem_nonZeroDivisors_of_ne_zero hd)
  simpa using h

/-- Transcendence of the paper's `A`, granted the cited value theorem. -/
theorem transcendental_heckeValue (hBL : BugeaudLaurentTranscendence)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Transcendental ℚ (PaperR7.twoPrimeHeckeValue p q) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  have hpR : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hpqR : ((p : ℝ)) < (q : ℝ) := by exact_mod_cast hpq
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hirr : Irrational (Real.logb q p) := irrational_logb_of_primes hp hq hne
  have hθpos : 0 < Real.logb q p := by
    rw [Real.logb]
    exact div_pos (Real.log_pos hpR) (Real.log_pos hqR)
  have hθlt : Real.logb q p < 1 := by
    rw [Real.logb, div_lt_one (Real.log_pos hqR)]
    exact Real.log_lt_log hp0 hpqR
  have halgβ : IsAlgebraic ℚ ((p : ℝ))⁻¹ := by
    have h : ((p : ℝ))⁻¹ = (((p : ℚ))⁻¹ : ℚ) := by push_cast; ring
    rw [h]
    exact isAlgebraic_ratCast _
  have halgα : IsAlgebraic ℚ ((q : ℝ))⁻¹ := by
    have h : ((q : ℝ))⁻¹ = (((q : ℚ))⁻¹ : ℚ) := by push_cast; ring
    rw [h]
    exact isAlgebraic_ratCast _
  have hβne : ((p : ℝ))⁻¹ ≠ 0 := by positivity
  have hαne : ((q : ℝ))⁻¹ ≠ 0 := by positivity
  have hβabs : |((p : ℝ))⁻¹| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_nat hp1
  have hrpow : |((q : ℝ))⁻¹| ^ (Real.logb q p) = ((p : ℝ))⁻¹ := by
    rw [abs_of_pos (by positivity), Real.inv_rpow (le_of_lt hq0),
      Real.rpow_logb hq0 (by linarith) hp0]
  have hsize : |((p : ℝ))⁻¹| * |((q : ℝ))⁻¹| ^ (Real.logb q p) < 1 := by
    rw [hrpow, abs_of_pos (by positivity)]
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hmul : ((p : ℝ))⁻¹ * ((p : ℝ))⁻¹ = ((p : ℝ) * (p : ℝ))⁻¹ := by
      rw [mul_inv]
    rw [hmul, inv_lt_one_iff₀]
    right
    nlinarith
  have hFtr := hBL (Real.logb q p) ((p : ℝ))⁻¹ ((q : ℝ))⁻¹ hirr hθpos hθlt halgβ halgα
    hβne hαne hβabs hsize
  have hbd := heckeValue_boundary (p := p) (q := q) hp1 hq1
  rw [← aSum_eq_heckeValue hp1 hq1]
  have hkey : (∑' n : ℕ, aTerm p q n)
      = ((-(((q : ℚ)) - 1) : ℚ) : ℝ) *
          heckeMahlerSeries (Real.logb q p) ((p : ℝ))⁻¹ ((q : ℝ))⁻¹
        + ((((p : ℚ)) / (((p : ℚ)) - 1) : ℚ) : ℝ) := by
    rw [hbd]
    push_cast
    ring
  rw [hkey]
  refine transcendental_affine hFtr _ _ ?_
  have hqQ : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
  intro hcon
  have hzero : ((q : ℚ)) - 1 = 0 := by
    have := neg_eq_zero.mp hcon
    linarith
  linarith

/-! ## The paper's theorems -/

/-- The short paper's displayed identities `eq:two-prime-affine`: both two-prime
sums are explicit polynomials over `ℚ` in the single boundary value `A`. -/
theorem two_prime_affine_and_quadratic {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    distinctSum p q
        = (((q : ℝ) - (p : ℝ)) * PaperR7.twoPrimeHeckeValue p q + (p : ℝ))
          / ((q : ℝ) - 1) ∧
      repeatedSum p q
        = (((p : ℝ) + (q : ℝ) - 1) * PaperR7.twoPrimeHeckeValue p q
            - ((p : ℝ) - 1) * (PaperR7.twoPrimeHeckeValue p q) ^ 2)
          / ((q : ℝ) - 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1' : ((q : ℝ) - 1) ≠ 0 := by linarith
  have hA := aSum_eq_heckeValue (p := p) (q := q) hp1 hq1
  have hB := bSum_eq hp hq hpq
  have hD := distinctSum_eq hp hq hpq
  have hR := repeatedSum_eq hp hq hne
  rw [cSum_eq_one_add hp1 hq1] at hR
  rw [hB] at hD hR
  rw [hA] at hD hR
  constructor
  · rw [hD]
    field_simp
    ring
  · rw [hR]
    field_simp
    ring

/-- The short paper's theorem: for `p < q` both two-prime sums are transcendental,
granted the cited Hecke--Mahler value theorem. -/
theorem two_prime_sums_transcendental (hBL : BugeaudLaurentTranscendence)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Transcendental ℚ (distinctSum p q) ∧ Transcendental ℚ (repeatedSum p q) := by
  have hp1 : 1 < p := hp.one_lt
  have hq1 : 1 < q := hq.one_lt
  have hne : p ≠ q := Nat.ne_of_lt hpq
  obtain ⟨hD, hR⟩ := two_prime_affine_and_quadratic hp hq hpq
  have hA := transcendental_heckeValue hBL hp hq hpq
  have hpQ : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp1
  have hqQ : (1 : ℚ) < (q : ℚ) := by exact_mod_cast hq1
  have hpqQ : ((p : ℚ)) ≠ (q : ℚ) := by exact_mod_cast hne
  refine PaperR7.two_prime_transcendence_from_analytic_inputs (p : ℚ) (q : ℚ)
    hpQ hqQ hpqQ (PaperR7.twoPrimeHeckeValue p q) (distinctSum p q) (repeatedSum p q)
    hA ?_ ?_
  · rw [hD]
    push_cast
    ring
  · rw [hR]
    push_cast
    ring

theorem repeatedSum_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    repeatedSum p q = repeatedSum q p := by
  unfold repeatedSum
  rw [smoothSet_comm p q]
  refine tsum_congr fun n => ?_
  have hnpos : 0 < (n : ℕ) := n.2.1
  have hne : (n : ℕ) ≠ 0 := by omega
  rw [runningLcm_eq_twoPrimeHeight hp hq hpq hne,
    runningLcm_eq_twoPrimeHeight hq hp (Ne.symm hpq) hne]
  unfold twoPrimeHeight
  push_cast
  ring

theorem distinctSum_comm {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    distinctSum p q = distinctSum q p := by
  have hset : runningLcmValues p q = runningLcmValues q p := by
    unfold runningLcmValues
    rw [smoothSet_comm p q]
    apply Set.image_congr
    intro n hn
    have hnpos : 0 < n := hn.1
    have hne : n ≠ 0 := by omega
    rw [runningLcm_eq_twoPrimeHeight hp hq hpq hne,
      runningLcm_eq_twoPrimeHeight hq hp (Ne.symm hpq) hne]
    unfold twoPrimeHeight
    ring
  unfold distinctSum
  rw [hset]

/-- The long paper's lead theorem: for distinct primes `p` and `q`, both
`R_{p,q}` and `D_{p,q}` are transcendental, granted the cited value theorem. -/
theorem two_prime_transcendence (hBL : BugeaudLaurentTranscendence)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Transcendental ℚ (repeatedSum p q) ∧ Transcendental ℚ (distinctSum p q) := by
  rcases lt_or_gt_of_ne hpq with h | h
  · obtain ⟨hD, hR⟩ := two_prime_sums_transcendental hBL hp hq h
    exact ⟨hR, hD⟩
  · obtain ⟨hD, hR⟩ := two_prime_sums_transcendental hBL hq hp h
    rw [repeatedSum_comm hp hq hpq, distinctSum_comm hp hq hpq]
    exact ⟨hR, hD⟩
















end

end ErdosProblems.Erdos269.PaperCompleteR21

end


end
