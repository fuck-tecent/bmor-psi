import Conjectures.Erdos.P269.Part49
noncomputable section
/- Inlined local module SourceStageForecastGeometryClient. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Train on every allowed future tube, using the current chamber and the reserved suffix. -/
namespace Erdos269Proof

open Filter


theorem eventually_compressed_sourceStageForecastGeometry (r k : ℕ)
    {a p η loss suffix : ℝ} (ha : 0 < a) (hp₀ : 0 ≤ p) (hpMesh : p < 2 * a)
    (hloss₀ : 0 ≤ loss) (hloss : loss ≤ suffix) (hfund : suffix + p < η / 40) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (_hk : k ≤ r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (T P : ℝ)
        {M U : ℕ} {A H : ℤ}, 0 < M → 0 ≤ A → 0 ≤ H →
        (U : ℝ) ≤ Y ^ p → 2 * (M : ℝ) ≤ Y ^ p → ((A + H : ℤ) : ℝ) ≤ Y ^ suffix →
        ∃ G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U A H,
          G.family = sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir
            Y T P loss loss (latticeCoordinateConstantSum r / Y ^ (2 * a)) ∧
          G.density = Y ^ p ∧ G.timeRadius = T ∧ G.phaseRadius = P ∧ G.dilation = 2 * Y ^ loss := by
  let Cσ := (2 * latticeCoordinateConstantSum k) * (k : ℝ)
  let CD (s : Fin (r + 1)) := (2 + (s.val : ℝ)) ^ s.val * (2 : ℝ) ^ s.val
  let c (q s : Fin (r + 1)) := 6 * (q.val : ℝ) * (2 : ℝ) ^ s.val
  have hsuffix : 0 ≤ suffix := hloss₀.trans hloss
  have hσ₀ : 0 ≤ Cσ := by dsimp [Cσ]; positivity [latticeCoordinateConstantSum_pos k]
  have hfit :
      ∀ᶠ Y : ℝ in atTop, ∀ q s : Fin (r + 1), ∀ D σ K A B : ℝ,
        0 ≤ D → D ≤ CD s * Y ^ p → 0 ≤ σ → σ ≤ Cσ * Y ^ (-(η / 2)) →
        0 ≤ K → K ≤ 2 * Y ^ loss → 0 ≤ A → A ≤ 2 * Y ^ (p + suffix) →
        0 ≤ B → B ≤ Y ^ (p + suffix) →
        let error := D * σ * (1 + c q s * K)
        error < 1 / 2 ∧ 6 * error * A * B < 1 := by
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro s
    simpa only [one_mul] using eventually_sourceStage_label_fit_margins
      (p := p) (a := p + suffix) (b := p + suffix) (t := η / 2)
      (CD := CD s) (Cσ := Cσ) (CK := 2) (CA := 2) (CB := 1) (c := c q s)
      hloss₀ (add_nonneg hp₀ hsuffix) (add_nonneg hp₀ hsuffix) (by linarith)
      (by dsimp [CD]; positivity) hσ₀ (by norm_num) (by norm_num) (by norm_num)
      (by dsimp [c]; positivity)
  have htrain := eventually_sourceStage_common_training_margins ({()} : Finset Unit) r
    (fun _ => 2 * a) (fun _ => η / 2) (fun _ => latticeCoordinateConstantSum r) (fun _ => Cσ)
    hp₀ (fun _ _ => hpMesh) (fun _ _ => by linarith)
    (fun _ _ => (latticeCoordinateConstantSum_pos r).le) (fun _ _ => hσ₀)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_forcing_forecast_mesh r ha hpMesh,
    htrain, hfit] with Y hY hmesh htraining hlabel
  intro hk W time direction hdir T P M U A H hM hA hH hU hMp hAH
  let ε := latticeCoordinateConstantSum r / Y ^ (2 * a)
  let K := 2 * Y ^ loss
  let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hDpos : 0 < Y ^ p := Real.rpow_pos_of_pos hY₀ _
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hσeq : σ = Cσ * Y ^ (-(η / 2)) := by dsimp [σ, Cσ]; ring
  have hσ : 0 ≤ σ := hσeq.symm ▸ mul_nonneg hσ₀ (Real.rpow_nonneg hY₀.le _)
  have hW : Module.finrank ℝ W ≤ r := by
    simpa using W.finrank_le
  let s : Fin (r + 1) := ⟨Module.finrank ℝ W, Nat.lt_succ_of_le hW⟩
  have hA₀ : 0 ≤ (A : ℝ) := by exact_mod_cast hA
  have hH₀ : 0 ≤ (H : ℝ) := by exact_mod_cast hH
  have hMp₀ : 0 ≤ 2 * (M : ℝ) := by positivity
  have hA' : (A : ℝ) ≤ Y ^ suffix := by
    rw [Int.cast_add] at hAH
    linarith
  have hH' : (H : ℝ) ≤ Y ^ suffix := by
    rw [Int.cast_add] at hAH
    linarith
  have hAprod : 2 * (M : ℝ) * (A : ℝ) ≤ Y ^ (p + suffix) := by
    rw [Real.rpow_add hY₀]
    exact mul_le_mul hMp hA' hA₀ hDpos.le
  have hHprod : 2 * (M : ℝ) * (H : ℝ) ≤ Y ^ (p + suffix) := by
    rw [Real.rpow_add hY₀]
    exact mul_le_mul hMp hH' hH₀ hDpos.le
  have hshift : (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) ≤ 2 * Y ^ (p + suffix) := by
    have hUp := hU.trans (Real.rpow_le_rpow_of_exponent_le hY (by linarith : p ≤ p + suffix))
    linarith
  let G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U A H :=
    { family := sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir Y T P loss loss ε
      density := Y ^ p
      timeRadius := T
      phaseRadius := P
      dilation := K
      positiveM := hM
      nonnegativeAmp := hA
      nonnegativeShift := hH
      positiveDensity := hDpos
      positiveDilation := hKpos
      radii := by
        intro tube htube
        simpa only [K, max_self] using sourceStageCompressedTubes_difference_radii hY htube
      mesh := by
        intro tube htube
        have he : tube.ε = ε := htube.2.2.2.2.2
        have hrank := tube.coordinates.toLinearEquiv.finrank_eq
        rw [he, ← hrank]
        exact hmesh.2 _ hW _ le_rfl
      margins := by
        dsimp only
        intro q _ hq
        let q' : Fin (r + 1) := ⟨q, Nat.lt_succ_of_le (hq.trans hk)⟩
        obtain ⟨_, hsmall, hgraph⟩ := htraining () (Finset.mem_singleton_self _) q' s 0 σ (Y ^ p)
          le_rfl (by positivity [latticeCoordinateConstantSum_pos r]) hσ hσeq.le hDpos.le le_rfl
        have hDb : sourceStageIndexCap s.val (Y ^ p) ≤ CD s * Y ^ p := by
          unfold sourceStageIndexCap CD
          rw [mul_assoc]
        have herror : sourceStageIndexCap s.val (Y ^ p) * σ +
            K * sourceStageSlopeCap s.val q (Y ^ p) σ =
            sourceStageIndexCap s.val (Y ^ p) * σ * (1 + c q' s * K) := by
          simp only [sourceStageSlopeCap, c, q']
          ring
        obtain ⟨hterm, hCramer⟩ := hlabel q' s (sourceStageIndexCap s.val (Y ^ p)) σ K
          ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) (2 * (M : ℝ) * (A : ℝ))
          (by unfold sourceStageIndexCap; positivity) hDb hσ hσeq.le hKpos.le le_rfl
          (by positivity) hshift (by positivity) hAprod
        change _ ∧ _ ∧ (sourceStageIndexCap s.val (Y ^ p) * σ +
          K * sourceStageSlopeCap s.val q (Y ^ p) σ < 1 / 2) ∧ _
        rw [herror]
        exact ⟨hsmall, hgraph, hterm, hCramer⟩ }
  exact ⟨G, rfl, rfl, rfl, rfl, rfl⟩


theorem PrimeForcingRankNumerics.eventually_sourceStageForecastGeometry
    {r d : ℕ} {κ a p : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high) (ha : 0 < a)
    (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    ∀ᶠ Y : ℝ in atTop, ∀ i : Fin R.stages.length,
      let η := R.stages[i.val]?.getD 0
      let loss := R.radiusLossFrom (i + 1)
      let suffix := adaptiveScheduleCost (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r)
        (R.stages.take (i + 1)) (R.stages.drop (i + 1))
      ∀ {k : ℕ} (_hk : k ≤ r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) (T P : ℝ)
        {M U : ℕ} {A H : ℤ}, 0 < M → 0 ≤ A → 0 ≤ H →
        (U : ℝ) ≤ Y ^ p → 2 * (M : ℝ) ≤ Y ^ p → ((A + H : ℤ) : ℝ) ≤ Y ^ suffix →
        ∃ G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U A H,
          G.family = sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir
            Y T P loss loss (latticeCoordinateConstantSum r / Y ^ (2 * a)) ∧
          G.density = Y ^ p ∧ G.timeRadius = T ∧ G.phaseRadius = P ∧ G.dilation = 2 * Y ^ loss := by
  apply eventually_all.mpr
  intro i
  let η := R.stages[i.val]?.getD 0
  let pre := R.stages.take i
  let post := R.stages.drop (i + 1)
  let loss := R.radiusLossFrom (i + 1)
  let suffix := adaptiveScheduleCost (fun pre => (sourceForcingCapacity r R.bands low high pre).stageCost r)
    (R.stages.take (i + 1)) post
  have hη : η = R.stages[i.val] := by simp [η]
  have hstages : R.stages = pre ++ η :: post := by
    calc
      _ = pre ++ R.stages.drop i := (List.take_append_drop i R.stages).symm
      _ = _ := by rw [List.drop_eq_getElem_cons i.isLt, hη]
  have hpre : R.stages.take (i + 1) = pre ++ [η] := by
    rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, hη]
  have hfund : suffix + p < η / 40 := by
    unfold suffix
    rw [hpre]
    exact (R.stopped_label_exponents hp₀ hp pre post hstages).2.2.2.2.1
  have hloss₀ : 0 ≤ loss := R.radiusLossFrom_nonneg _
  have hloss : loss ≤ suffix := (le_add_of_nonneg_right hloss₀).trans (R.radiusLossFrom_two_le _)
  have hpMesh : p < 2 * a := by linarith [R.density_aperture]
  have hAll := eventually_all.mpr fun k : Fin (r + 1) =>
    eventually_compressed_sourceStageForecastGeometry r k.val ha hp₀ hpMesh hloss₀ hloss hfund
  filter_upwards [hAll] with Y hY
  dsimp only
  intro k hk
  exact hY ⟨k, Nat.lt_succ_of_le hk⟩ hk

end Erdos269Proof

end

/- Inlined local module SourceStageChosenForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The spectral forecast on the chosen chamber, with the actual reserved suffix labels. -/
namespace Erdos269Proof

open Filter

namespace SourceStageLivePointwiseChoice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
  [DecidableEq (SourceStageLiveOccurrence old)]
  {data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
  {period : Fin r → ℝ} {Y η F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
  {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)

theorem outer_eq_forecast {k : ℕ}
    (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U later.1 later.2)
    (hT : G.timeRadius = choice.chamber.timeRadius)
    (hP : G.phaseRadius = choice.chamber.phaseRadius) :
    G.outer = choice.outer := by
  simp only [SourceStageForecastGeometry.outer, outer, SourceStageCommonChamber.tube,
    sourceChamberPhysicalTube, Set.mem_setOf_eq, sub_zero, hT, hP]

/-- The exact forecast tube, reference family and lattice density for a chosen occurrence. -/
structure ChosenForecast (e : SourceStageLiveOccurrence old) (a p loss : ℝ) where
  geometry : SourceStageForecastGeometry (k := e.rank) W time direction hdir Y η M U later.1 later.2
  family : geometry.family = sourceStageCompressedTubes (witnessIntegerLattice W) time direction hdir
    Y choice.chamber.timeRadius choice.chamber.phaseRadius loss loss (latticeCoordinateConstantSum r / Y ^ (2 * a))
  density : geometry.density = Y ^ p
  timeRadius : geometry.timeRadius = choice.chamber.timeRadius
  phaseRadius : geometry.phaseRadius = choice.chamber.phaseRadius
  dilation : geometry.dilation = 2 * Y ^ loss

theorem ChosenForecast.outer_eq {e : SourceStageLiveOccurrence old} {a p loss : ℝ}
    (current : choice.ChosenForecast e a p loss) :
    current.geometry.outer = choice.outer :=
  choice.outer_eq_forecast current.geometry current.timeRadius current.phaseRadius

end SourceStageLivePointwiseChoice


theorem PrimeForcingRankNumerics.eventually_sourceStage_chosen_forecast
    {r d : ℕ} {κ a p : ℝ} {low high : List ℝ → ℝ}
    (R : PrimeForcingRankNumerics r d κ a low high)
    (ha : 0 < a) (hp₀ : 0 ≤ p) (hp : p ≤ R.densityLimit) :
    ∀ᶠ Y : ℝ in atTop, ∀ hY : 1 ≤ Y, ∀ i : Fin R.stages.length,
      let η := R.stages[i.val]?.getD 0
      let later := sourceStageSuffixCaps ((R.labelPlan Y hY).drop (i.val + 1))
      ∀ {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
        {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
        {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
        [DecidableEq (SourceStageLiveOccurrence old)]
        {data : ∀ e : SourceStageLiveOccurrence old,
          SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
        {period : Fin r → ℝ} {F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
        {M U : ℕ} {f : SourceStageStepBounds},
      0 < M → (U : ℝ) ≤ Y ^ p → 2 * (M : ℝ) ≤ Y ^ p →
      ∀ (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)
        (e : SourceStageLiveOccurrence old),
      Nonempty (choice.ChosenForecast e a p (R.radiusLossFrom (i.val + 1))) := by
  filter_upwards [R.eventually_labelPlan_suffix, R.eventually_sourceStageForecastGeometry ha hp₀ hp]
    with Y hLabel hGeometry
  intro hY i
  dsimp only
  intro W time direction hdir old _ data period F s T P budget M U f hM hU hScale choice e
  let pre := R.stages.take (i.val + 1)
  let post := R.stages.drop (i.val + 1)
  have hlen : pre.length = i.val + 1 := by
    simp [pre, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
  have hstages : R.stages = pre ++ post := (List.take_append_drop _ _).symm
  have hSuffix := (hLabel hY).2 pre post hstages
  simp only [hlen] at hSuffix
  have hLater := sourceStage_suffix_caps_pos ((R.labelPlan Y hY).drop (i.val + 1))
  obtain ⟨G, hFamily, hDensity, hT, hP, hDilation⟩ := hGeometry i
    (choice.rank_bound e) W time direction hdir choice.chamber.timeRadius choice.chamber.phaseRadius
    hM (zero_le_one.trans hLater.1) hLater.2 hU hScale hSuffix
  exact ⟨⟨G, hFamily, hDensity, hT, hP, hDilation⟩⟩

end Erdos269Proof

end

/- Inlined local module SourceStageChosenReindexHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Bound the actual selected integral reindex on every source occurrence. -/
namespace Erdos269Proof

theorem sourceStageLiveReindexCap_nonneg (r : ℕ) {Y F : ℝ} (hY : 0 ≤ Y) (f : SourceStageStepBounds) :
    0 ≤ sourceStageLiveReindexCap r Y F f := by
  unfold sourceStageLiveReindexCap
  have hStep : (0 : ℝ) ≤ f.step := by exact_mod_cast f.step_nonneg
  have hB := Real.rpow_nonneg hY F
  have hW := Real.rpow_nonneg hY (2 * F + 3)
  exact Int.ceil_nonneg (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hB _)))
    (add_nonneg (mul_nonneg hB hStep) hW))

namespace SourceStageLivePointwiseChoice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
  [DecidableEq (SourceStageLiveOccurrence old)]
  {data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
  {period : Fin r → ℝ} {Y η F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
  {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)

theorem abs_clock (a : SourceStageVectorSlot choice.D (sourceStageLiveWidthTop F η)) (i : Fin r) :
    |(choice.schedule.clock a i : ℝ)| ≤ (f.step : ℝ) := by
  have hc := choice.clock_bounds a i
  rw [abs_of_nonpos (by exact_mod_cast hc.2.le)]
  exact_mod_cast (neg_le.mp hc.1)


theorem abs_reindex (hY : 1 ≤ Y) (hη : 0 < η) (hF : 0 ≤ F) (hs : 0 ≤ s)
    (hOwn : ∀ (e : SourceStageLiveOccurrence old) (i : Fin e.chart.gates.length),
      |(e.chart.gates.get i).own| ≤ Y ^ F)
    (hInv : ∀ (e : SourceStageLiveOccurrence old) (I : (choice.D e).Basis) i j,
      |((choice.D e).polarNormal I).symm (Pi.single i 1) j| ≤ (r.factorial : ℝ) * (Y ^ F) ^ r)
    (e : SourceStageLiveOccurrence old) (a : SourceStageVectorSlot choice.D (sourceStageLiveWidthTop F η))
    (i : Fin e.rank) :
    |(choice.schedule.reindex e a i : ℝ)| ≤ (sourceStageLiveReindexCap r Y F f : ℝ) := by
  let inv := (r.factorial : ℝ) * (Y ^ F) ^ r
  let w := Y ^ (2 * F + 3)
  let high := sourceStageLiveReindexCap r Y F f
  have hYn : 0 ≤ Y := zero_le_one.trans hY
  have hFn := Real.rpow_nonneg hYn F
  have hStep : (0 : ℝ) ≤ f.step := by exact_mod_cast f.step_nonneg
  have hHigh : 0 ≤ high := sourceStageLiveReindexCap_nonneg r hYn f
  letI := SourceStageLiveOccurrence.fintype old
  apply choice.schedule.reindex_coordinate_cap (high : ℝ) (by exact_mod_cast hHigh) _ e a i
  intro j coord
  have hwidth (i : Fin j.1.rank) : (choice.grid j.1).width (j.2.2 i).val * Y ^ (-2 * η) ≤ w := by
    have htop := sourceForcingWidthBands_overshoot (L := 0) (W := 2 * F + 3) hη (by norm_num) (by positivity)
    have hi : ((j.2.2 i).val : ℝ) ≤ (sourceForcingWidthBands 0 (2 * F + 3) η : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ (j.2.2 i).isLt
    change sourceStageWidth Y η (-0 - 2 * η) _ * _ ≤ _
    rw [sourceStageWidth, ← Real.rpow_add (zero_lt_one.trans_le hY)]
    apply Real.rpow_le_rpow_of_exponent_le hY
    dsimp [w]
    linarith only [mul_le_mul_of_nonneg_left hi hη.le, htop, hη]
  have hr : (j.1.rank : ℝ) ≤ (r : ℝ) := by exact_mod_cast choice.rank_bound j.1
  have hLocal := choice.schedule.local_reindex_bound j (Real.one_le_rpow hY hs)
    (f.step : ℝ) (Y ^ F) w inv hStep hFn (by unfold w; positivity) (by unfold inv; positivity)
    (choice.abs_clock j j.1.row) (fun i => hOwn j.1 _) hwidth (hInv j.1 j.2.1) coord
  exact hLocal.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (by unfold inv; positivity)) (by unfold w; positivity)).trans (Int.le_ceil _))

end SourceStageLivePointwiseChoice
end Erdos269Proof

end

/- Inlined local module SourceStageForwardBandHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The saved stopped bands inherit rational coefficients from their actual parent rows. -/
namespace Erdos269Proof

open scoped BigOperators

private theorem sourceStageRational_sum_den {J : Type*} (T : Finset J) (u : J → ℚ) (D : ℕ)
    (hu : ∀ j ∈ T, (u j).den ∣ D) : (∑ j ∈ T, u j).den ∣ D := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    rw [Finset.sum_insert hj]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd (hu j (Finset.mem_insert_self _ _))
      (ih (fun i hi => hu i (Finset.mem_insert_of_mem hi))))

theorem SourceStageBandOrigins.rational_endpoint_bound {ι : Type*} {n : ℕ}
    {initial final : SourceStageBands n} {slots : Finset ι} {increment : ι → Fin n → ℝ}
    (o : SourceStageBandOrigins initial final slots increment) (D : ℕ) {B J : ℝ} (hJ : 0 ≤ J)
    (hInitial : ∀ i a, a ∈ initial i → ∃ q : ℚ, (q : ℝ) = a.scale ∧ q.den ∣ D ∧ |(q : ℝ)| ≤ B)
    (hInc : ∀ slot ∈ slots, ∀ i, ∃ q : ℚ, (q : ℝ) = increment slot i ∧ q.den ∣ D ∧ |(q : ℝ)| ≤ J) :
    ∀ i a, a ∈ final i →
      ∃ q : ℚ, (q : ℝ) = a.scale ∧ q.den ∣ D ∧ |(q : ℝ)| ≤ B + (slots.card : ℝ) * J := by
  classical
  intro i a ha
  obtain ⟨b,hb,S,hS,heq⟩ := o i a ha
  obtain ⟨q,hq,hqD,hqB⟩ := hInitial i b hb
  have hchoose (s : ι) : ∃ u : ℚ, s ∈ slots →
      (u : ℝ) = increment s i ∧ u.den ∣ D ∧ |(u : ℝ)| ≤ J := by
    by_cases hs : s ∈ slots
    · obtain ⟨u,hu⟩ := hInc s hs i
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose u hu using hchoose
  refine ⟨q + ∑ s ∈ S, u s, ?_, ?_, ?_⟩
  · rw [Rat.cast_add, hq, Rat.cast_sum, heq]
    congr 1
    exact Finset.sum_congr rfl (fun s hs => (hu s (hS hs)).1)
  · exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hqD
      (sourceStageRational_sum_den S u D (fun s hs => (hu s (hS hs)).2.1)))
  · rw [Rat.cast_add, Rat.cast_sum]
    refine (abs_add_le _ _).trans (add_le_add hqB ?_)
    calc
      _ ≤ ∑ s ∈ S, |(u s : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ S, J := Finset.sum_le_sum (fun s hs => (hu s (hS hs)).2.2)
      _ ≤ (slots.card : ℝ) * J := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS) hJ

private def sourceStageEndpointData {X : Type*} {k : ℕ}
    (d : SourceStageRationalLogData X Unit k) (a : SourceStageEndpoint) (q : ℚ) :
    SourceStageRationalLogData X Unit k :=
  if a.lower then ⟨-d.row, fun x => -d.base x, -d.own, fun _ => -q, a.boundary⟩
  else ⟨d.row, d.base, d.own, fun _ => q, a.boundary⟩

private theorem sourceStageEndpointData_gate {X : Type*} {k n : ℕ} (rows : SourceStageRows X k n)
    (i : Fin n) (d : SourceStageRationalLogData X Unit k) (a : SourceStageEndpoint) {q : ℚ}
    (hq : (q : ℝ) = a.scale) (hrow : (d.gate (fun _ => 1)).row = rows.row i)
    (hbase : (d.gate (fun _ => 1)).base = rows.base i)
    (hown : (d.gate (fun _ => 1)).own = rows.own i) :
    (sourceStageEndpointData d a q).gate (fun _ => 1) = rows.endpointGate i a := by
  cases h : a.lower
  · simp only [sourceStageEndpointData, SourceStageRows.endpointGate, h, Bool.false_eq_true, ite_false]
    change (⟨(d.gate (fun _ => 1)).row, (d.gate (fun _ => 1)).base, (d.gate (fun _ => 1)).own,
      _, a.boundary⟩ : SourceStageGate X k) = _
    rw [hrow,hbase,hown]
    simp [sourceStageLogCombination_apply, hq]
  · simp only [sourceStageEndpointData, SourceStageRows.endpointGate, h, ite_true]
    have hr : logSourceFunctional (fun _ : Unit => 1) (-d.row) =
        -logSourceFunctional (fun _ : Unit => 1) d.row := by
      apply LinearMap.ext
      intro z
      simp only [logSourceFunctional_apply, LinearMap.neg_apply, logRow, Pi.neg_apply, Int.cast_neg,
        neg_mul, Finset.sum_neg_distrib]
    simp only [SourceStageRationalLogData.gate] at hrow hbase hown ⊢
    have hb (x : X) := congrFun hbase x
    simp only [hr, map_neg, hrow, hb, hown]
    simp [sourceStageLogCombination_apply, hq]

private theorem sourceStageEndpointData_bound {X : Type*} {k : ℕ}
    (d : SourceStageRationalLogData X Unit k) (a : SourceStageEndpoint) (q : ℚ)
    {samples : Set X} {D : ℕ} {H S : ℝ}
    (hd : d.Bounded samples D H) (hq : q.den ∣ D) (hqB : |(q : ℝ)| ≤ S) :
    (sourceStageEndpointData d a q).Bounded samples D (max H S) := by
  have hl := le_max_left H S
  have hr := le_max_right H S
  cases h : a.lower
  · simp only [sourceStageEndpointData, h, Bool.false_eq_true, ite_false, SourceStageRationalLogData.Bounded]
    exact ⟨fun p j => (hd.1 p j).trans hl,
      fun x hx p => ⟨(hd.2.1 x hx p).1.trans hl,(hd.2.1 x hx p).2⟩,
      fun p => ⟨(hd.2.2.1 p).1.trans hl,(hd.2.2.1 p).2⟩,
      fun _ => ⟨hqB.trans hr,hq⟩⟩
  · simp only [sourceStageEndpointData, h, ite_true, SourceStageRationalLogData.Bounded,
      Pi.neg_apply, Rat.cast_neg, Int.cast_neg, abs_neg, Rat.neg_den]
    exact ⟨fun p j => (hd.1 p j).trans hl,
      fun x hx p => ⟨(hd.2.1 x hx p).1.trans hl,(hd.2.1 x hx p).2⟩,
      fun p => ⟨(hd.2.2.1 p).1.trans hl,(hd.2.2.1 p).2⟩,
      fun _ => ⟨hqB.trans hr,hq⟩⟩

theorem sourceStage_endpointGates_arithmetic {X P : Type*} [Fintype P] {k n : ℕ}
    (rows : SourceStageRows X k n) (B : SourceStageBands n)
    (data : Fin n → SourceStageRationalLogData X Unit k) (logs : P → ℝ)
    {samples : Set X} {D : ℕ} {H S : ℝ}
    (hdata : ∀ i, (data i).Bounded samples D H)
    (hrow : ∀ i, ((data i).gate (fun _ => 1)).row = rows.row i)
    (hbase : ∀ i, ((data i).gate (fun _ => 1)).base = rows.base i)
    (hown : ∀ i, ((data i).gate (fun _ => 1)).own = rows.own i)
    (hEndpoint : ∀ i a, a ∈ B i → ∃ q : ℚ, (q : ℝ) = a.scale ∧ q.den ∣ D ∧ |(q : ℝ)| ≤ S) :
    ∃ saved : List (SourceStageArithmeticGate X P k),
      saved.map (SourceStageArithmeticGate.gate logs) = rows.endpointGates B ∧
        ∀ a ∈ saved, a.IsRational ∧ a.Bounded samples D (max H S) := by
  have hc (g : SourceStageGate X k) (hg : g ∈ rows.endpointGates B) :
      ∃ a : SourceStageArithmeticGate X P k, a.gate logs = g ∧
        a.IsRational ∧ a.Bounded samples D (max H S) := by
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hg
    obtain ⟨endpt,he,rfl⟩ := List.mem_map.mp hi
    obtain ⟨q,hq,hqD,hqS⟩ := hEndpoint i endpt he
    exact ⟨.rational (sourceStageEndpointData (data i) endpt q),
      sourceStageEndpointData_gate rows i (data i) endpt hq (hrow i) (hbase i) (hown i),
      trivial, sourceStageEndpointData_bound (data i) endpt q (hdata i) hqD hqS⟩
  generalize hlist : rows.endpointGates B = gates at hc ⊢
  clear hlist
  induction gates with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons g gates ih =>
    obtain ⟨a,ha,hcert⟩ := hc g List.mem_cons_self
    obtain ⟨saved,hs,hAll⟩ := ih (fun t ht => hc t (List.mem_cons_of_mem _ ht))
    refine ⟨a :: saved, by simp [ha,hs],?_⟩
    intro old hOld
    rcases List.mem_cons.mp hOld with rfl | hOld
    · exact hcert
    · exact hAll old hOld




theorem SourceFrozenPolarData.stopped_endpoint_arithmetic {X F Phase R ι P : Type*}
    [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup Phase] [NormedSpace ℝ Phase]
    [Fintype R] [DecidableEq R] [Fintype P] {k : ℕ}
    (polar : SourceFrozenPolarData X F Phase R k) (I : polar.Basis) {U : Finset ι}
    (cell : SourceStageClipCell U) (clock : ι → ℤ) (reindex : ι → Fin k → ℤ)
    (bands : SourceStageBands k) (logs : P → ℝ) (samples : Set X)
    (data : R → SourceStageRationalLogData X Unit k)
    {D : ℕ} {H E J : ℝ} (hH : 0 ≤ H) (hE : 0 ≤ E) (hJ : 0 ≤ J)
    (hdata : ∀ l, (data l).Bounded samples D H)
    (hgate : ∀ l, (data l).gate (fun _ => 1) = polar.parentGate l)
    (hclock : ∀ s ∈ U, |(clock s : ℝ)| ≤ E)
    (hcoord : ∀ s ∈ U, ∀ j, |(reindex s j : ℝ)| ≤ J)
    (hOrigin : SourceStageBandOrigins (polar.polarBands I) bands U
      (fun s => (polar.polarRows I (fun _ _ => ∅)).increment (clock s) (reindex s))) :
    let rows := polar.clippedRows I cell reindex
    let S := (polar.amplifier : ℝ) * H + (U.card : ℝ) * (H * E + (k : ℝ) * H * J)
    ∃ saved : List (SourceStageArithmeticGate X P k),
      saved.map (SourceStageArithmeticGate.gate logs) = rows.endpointGates bands ∧
      ∀ a ∈ saved, a.IsRational ∧ a.Bounded samples D (max H S) := by
  classical
  let rows := polar.clippedRows I cell reindex
  let datum := fun i : Fin k => data (polar.basisIndex I i)
  have hrow (i : Fin k) : ((datum i).gate (fun _ => 1)).row = rows.row i :=
    congrArg SourceStageGate.row (hgate _)
  have hbase (i : Fin k) : ((datum i).gate (fun _ => 1)).base = rows.base i :=
    congrArg SourceStageGate.base (hgate _)
  have hown (i : Fin k) : ((datum i).gate (fun _ => 1)).own = rows.own i :=
    congrArg SourceStageGate.own (hgate _)
  have hownCast (i : Fin k) : ((datum i).own () : ℝ) = rows.own i := by
    simpa [SourceStageRationalLogData.gate, sourceStageLogCombination_apply] using hown i
  have hscale (i : Fin k) : ((datum i).scale () : ℝ) = (polar.forms (polar.basisIndex I i)).scale := by
    have h := congrArg SourceStageGate.scale (hgate (polar.basisIndex I i))
    simpa [datum, SourceStageRationalLogData.gate, sourceStageLogCombination_apply,
      SourceFrozenPolarData.parentGate] using h
  have hN (i j : Fin k) : rows.row i (Pi.single j 1) = ((datum i).row () j : ℝ) := by
    rw [← hrow]
    simp [SourceStageRationalLogData.gate, logSourceFunctional_apply, logRow, Pi.single_apply, mul_ite]
  have hInitial (i : Fin k) (a : SourceStageEndpoint) (ha : a ∈ polar.polarBands I i) :
      ∃ q : ℚ, (q : ℝ) = a.scale ∧ q.den ∣ D ∧ |(q : ℝ)| ≤ (polar.amplifier : ℝ) * H := by
    have ha' : a.scale = (polar.forms (polar.basisIndex I i)).scale * (polar.amplifier : ℝ) := by
      simp only [SourceFrozenPolarData.polarBands, sourceStagePolarBands, List.mem_singleton] at ha
      split at ha
      · rw [ha]
      · rw [ha]
        rfl
    let q := (polar.amplifier : ℚ) * (datum i).scale ()
    have hcast : (q : ℝ) = (polar.amplifier : ℝ) * ((datum i).scale () : ℝ) := by simp [q]
    refine ⟨q,?_, (Rat.mul_den_dvd _ _).trans (by simpa using ((hdata (polar.basisIndex I i)).2.2.2 ()).2), ?_⟩
    · rw [hcast, hscale, ha', mul_comm]
    · rw [hcast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) polar.amplifier)]
      exact mul_le_mul_of_nonneg_left ((hdata (polar.basisIndex I i)).2.2.2 ()).1 (Nat.cast_nonneg _)
  have hInc (s : ι) (hs : s ∈ U) (i : Fin k) :
      ∃ q : ℚ, (q : ℝ) = (polar.polarRows I (fun _ _ => ∅)).increment (clock s) (reindex s) i ∧
        q.den ∣ D ∧ |(q : ℝ)| ≤ H * E + (k : ℝ) * H * J := by
    have hOwnH : |rows.own i| ≤ H := by
      rw [← hownCast]
      exact ((hdata (polar.basisIndex I i)).2.2.1 ()).1
    exact rows.increment_arithmetic i ((datum i).row ()) ((datum i).own ()) D (hownCast i)
      ((hdata (polar.basisIndex I i)).2.2.1 ()).2 (hN i) (clock s) (reindex s)
      hH hOwnH ((hdata (polar.basisIndex I i)).1 ()) (hclock s hs) (hcoord s hs)
  exact sourceStage_endpointGates_arithmetic rows bands datum logs (fun i => hdata _)
    hrow hbase hown (hOrigin.rational_endpoint_bound D (by positivity) hInitial hInc)



end Erdos269Proof
end

/- Inlined local module SourceStageChosenLeafArithmetic. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Recover the rational gates at the actual endpoints and aligned boxes of the chosen packet. -/
namespace Erdos269Proof.SourceStageLivePointwiseChoice

open scoped BigOperators

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
  [DecidableEq (SourceStageLiveOccurrence old)]
  {data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
  {period : Fin r → ℝ} {Y η F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
  {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)

abbrev Arithmetic (e : SourceStageLiveOccurrence old) :=
  SourceStageRationalChartBounds e.chart (data e) choice.outer (Y ^ F)


theorem trained_row_base_inverse (hY : 1 ≤ Y) (hF : 0 ≤ F)
    (e : SourceStageLiveOccurrence old) (parent : choice.Arithmetic e) :
    (∀ I (C : SourceStageClipCell choice.slots) i j,
      |((choice.D e).realClippedRows I C (choice.schedule.reindex e)).row i (Pi.single j 1)| ≤ Y ^ F) ∧
    (∀ I (C : SourceStageClipCell choice.slots) x, x ∈ choice.outer → ∀ i,
      |((choice.D e).realClippedRows I C (choice.schedule.reindex e)).base i (x : W)| ≤ Y ^ F) ∧
    ∀ I i j, |((choice.D e).polarNormal I).symm (Pi.single i 1) j| ≤ (r.factorial : ℝ) * (Y ^ F) ^ r := by
  let D := choice.D e
  have hParent (l : Fin e.chart.gates.length) : D.parentGate l = e.chart.gates.get l :=
    (parent.polarData_gate_eq time direction hdir choice.chamber.amplifier
      (choice.shift e) (choice.height e) l).symm.trans (parent.gate_eq l)
  have hRow (l : Fin e.chart.gates.length) (j : Fin e.rank) :
      |D.normals l (Pi.single j 1)| ≤ Y ^ F := by
    change |(D.parentGate l).row (Pi.single j 1)| ≤ _
    rw [hParent]
    exact parent.row_bound l j
  refine ⟨fun I C i j => hRow (D.basisIndex I i) j, ?_, ?_⟩
  · intro I C x hx i
    change |(D.parentGate (D.basisIndex I i)).base x| ≤ _
    rw [hParent]
    exact parent.base_bound _ x hx
  · intro I i j
    have hOne := Real.one_le_rpow hY hF
    have hNorm (l : Fin e.chart.gates.length) (j : Fin e.rank) :
        D.normals l (Pi.single j 1) = (parent.integerNormal l j : ℝ) := by
      change (D.parentGate l).row (Pi.single j 1) = _
      rw [hParent]
      exact parent.integerNormal_eq l j
    apply (D.polarNormal_inverse_entry_bound parent.integerNormal hOne hNorm hRow I i j).trans
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le (choice.rank_bound e))
      (pow_le_pow_right₀ hOne (choice.rank_bound e)) (by positivity) (by positivity)

theorem translated_edge_bound (hY : 1 ≤ Y) (hF : 0 ≤ F) (hη : 0 < η) (hs : 0 ≤ s)
    (parent : ∀ e : SourceStageLiveOccurrence old, choice.Arithmetic e)
    (e : SourceStageLiveOccurrence old) (edge : Fin e.rank → ℤ) (hEdge : ∀ j, |(edge j : ℝ)| ≤ Y ^ F)
    (S : Finset (SourceStageVectorSlot choice.D (sourceStageLiveWidthTop F η))) (hS : S ⊆ choice.slots)
    (j : Fin e.rank) :
    |(((choice.chamber.amplifier : ℤ) * edge j - sourceStageOffset (choice.schedule.reindex e) S j : ℤ) : ℝ)|
      ≤ (sourceStageLiveLeafBox r Y F f : ℝ) := by
  let B := sourceStageLiveBoxCap Y F f
  let J := sourceStageLiveReindexCap r Y F f
  have hJ : 0 ≤ J := sourceStageLiveReindexCap_nonneg r (zero_le_one.trans hY) f
  have hReindex a i : |choice.schedule.reindex e a i| ≤ J := by
    exact_mod_cast choice.abs_reindex hY hη hF hs (fun p l => (parent p).own_bound l)
      (fun p => (choice.trained_row_base_inverse hY hF p (parent p)).2.2) e a i
  have hAmp : (choice.chamber.amplifier : ℝ) ≤ (f.amp : ℝ) := by
    exact_mod_cast choice.amplifier_bounds.2
  have hEdge' i : |(choice.chamber.amplifier : ℤ) * edge i| ≤ B := by
    have hn : (0 : ℝ) ≤ f.amp := by exact_mod_cast f.amp_pos.le
    have z : |(choice.chamber.amplifier : ℝ) * (edge i : ℝ)| ≤ (B : ℝ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul hAmp (hEdge i) (abs_nonneg _) hn).trans (Int.le_ceil _)
    exact_mod_cast z
  obtain ⟨hLow, hHigh⟩ := sourceStage_translated_box_cap choice.slots (choice.schedule.reindex e)
    (fun i => (choice.chamber.amplifier : ℤ) * edge i) (fun i => (choice.chamber.amplifier : ℤ) * edge i)
    B J hJ (fun i => abs_le.mp (hEdge' i)) (fun a _ i => hReindex a i) S hS j
  have hSlot : (choice.slots.card : ℤ) ≤ (f.slots : ℤ) := by exact_mod_cast choice.slots_bound
  have hAbs :
      |(choice.chamber.amplifier : ℤ) * edge j - sourceStageOffset (choice.schedule.reindex e) S j| ≤
        sourceStageLiveLeafBox r Y F f :=
    (abs_le.mpr ⟨hLow, hHigh⟩).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hSlot hJ))
  exact_mod_cast hAbs


theorem stopped_rational_gates (hY : 1 ≤ Y) (hF : 0 ≤ F) (hη : 0 < η) (hs : 0 ≤ s)
    (parent : ∀ e : SourceStageLiveOccurrence old, choice.Arithmetic e)
    (e : SourceStageLiveOccurrence old) (I : (choice.D e).Basis)
    (C : SourceStageClipCell choice.slots) (bands : SourceStageBands e.rank)
    (origin : SourceStageBandOrigins ((choice.D e).polarBands I) bands choice.slots
      (fun a => ((choice.D e).polarRows I (fun _ _ => ∅)).increment
        (choice.schedule.clock a e.row) (choice.schedule.reindex e a)))
    {N : ℝ} (hN : 1 ≤ N) (hBox : (sourceStageLiveLeafBox r Y F f : ℝ) ≤ N)
    (hEnd : max (Y ^ F) ((f.amp : ℝ) * Y ^ F +
      (f.slots : ℝ) * (Y ^ F * (f.step : ℝ) +
        (r : ℝ) * Y ^ F * (sourceStageLiveReindexCap r Y F f : ℝ))) ≤ N) :
    ∃ saved caps : List (SourceStageArithmeticGate (witnessIntegerLattice W) Unit e.rank),
      saved.map (SourceStageArithmeticGate.gate (fun _ => 1)) =
        ((choice.D e).clippedRows I C (choice.schedule.reindex e)).endpointGates bands ∧
      caps.map (SourceStageArithmeticGate.gate (fun _ => 1)) =
        (choice.D e).leafCap C (choice.schedule.reindex e) ∧
      ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded choice.outer (parent e).denominator N := by
  let D := choice.D e
  let J := sourceStageLiveReindexCap r Y F f
  let reindex := choice.schedule.reindex e
  let clock := fun a => choice.schedule.clock a e.row
  let logs : Unit → ℝ := fun _ => 1
  have hJ : 0 ≤ J := sourceStageLiveReindexCap_nonneg r (zero_le_one.trans hY) f
  have hJr : (0 : ℝ) ≤ J := by exact_mod_cast hJ
  have hStep : (0 : ℝ) ≤ f.step := by exact_mod_cast f.step_nonneg
  have hRf : 0 ≤ Y ^ F := Real.rpow_nonneg (zero_le_one.trans hY) F
  have hd a i := choice.abs_reindex hY hη hF hs (fun p l => (parent p).own_bound l)
    (fun p => (choice.trained_row_base_inverse hY hF p (parent p)).2.2) e a i
  obtain ⟨saved, hSaved, hsaved⟩ := D.stopped_endpoint_arithmetic I C clock reindex bands logs choice.outer
    (parent e).coefficients hRf hStep hJr (parent e).coefficient_bounds
    ((parent e).polarData_gate_eq time direction hdir choice.chamber.amplifier (choice.shift e) (choice.height e))
    (fun a _ => choice.abs_clock a e.row) (fun a _ i => hd a i) origin
  let lo := fun S => D.lowScaled - sourceStageOffset reindex S
  let hi := fun S => D.highScaled - sourceStageOffset reindex S
  let caps : List (SourceStageArithmeticGate (witnessIntegerLattice W) Unit e.rank) :=
    sourceStageArithmeticCellGates C.val lo hi
  obtain ⟨hCap, hcaps⟩ := D.leafCap_arithmetic C reindex logs (fun _ _ => 0)
    choice.outer (parent e).denominator hN
    (fun S hS j => by
      simp only [Pi.sub_apply, SourceFrozenPolarData.lowScaled, Pi.smul_apply, zsmul_eq_mul]
      exact (choice.translated_edge_bound hY hF hη hs parent e (data e).low
        (parent e).low_le S (sourceStageClipCell_subset C hS) j).trans hBox)
    (fun S hS j => by
      simp only [Pi.sub_apply, SourceFrozenPolarData.highScaled, Pi.smul_apply, zsmul_eq_mul]
      exact (choice.translated_edge_bound hY hF hη hs parent e (data e).high
        (parent e).high_le S (sourceStageClipCell_subset C hS) j).trans hBox)
  have hAmp : (D.amplifier : ℝ) ≤ (f.amp : ℝ) := by exact_mod_cast choice.amplifier_bounds.2
  have hSlots : (choice.slots.card : ℝ) ≤ (f.slots : ℝ) := by exact_mod_cast choice.slots_bound
  have hRank : (e.rank : ℝ) ≤ r := by exact_mod_cast choice.rank_bound e
  have hHeight : max (Y ^ F) ((D.amplifier : ℝ) * Y ^ F +
      (choice.slots.card : ℝ) * (Y ^ F * (f.step : ℝ) + (e.rank : ℝ) * Y ^ F * (J : ℝ))) ≤ N := by
    apply le_trans _ hEnd
    apply max_le_max le_rfl
    refine add_le_add (mul_le_mul_of_nonneg_right hAmp hRf) ?_
    refine mul_le_mul hSlots (add_le_add le_rfl ?_) ?_ (Nat.cast_nonneg _)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRank hRf) hJr
    · positivity
  refine ⟨saved, caps, hSaved, hCap, ?_⟩
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨hr, hb⟩ := hsaved g hg
    exact ⟨hr, hb.mono_height hHeight⟩
  · exact ⟨sourceStageArithmeticCellGates_isRational C.val lo hi g hg, (hcaps g hg).2⟩

end Erdos269Proof.SourceStageLivePointwiseChoice

end

/- Inlined local module SourceStagePreparedTrainedLeaf. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Retain the selected arithmetic fit at the literal stopped leaf. -/
namespace Erdos269Proof

inductive SourceStagePreparedTrainedLeaf {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (chart : SourceStageRawChart X k) (outer : Set X) (M U : ℕ) (A H : ℤ)
    (embed : X → F) (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    (Q : ℕ) (Dmax : ℝ) (sparse : Prop) (CQ CS CK CB : ℝ) : RecursiveSourceChart X → Prop
  | deferred {l : ℕ} {out : SourceStageRawChart X l}
      (prepared : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
        (.deferred l out)) :
      SourceStagePreparedTrainedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse CQ CS CK CB
        (.deferred l out)
  | terminal {l : ℕ} {small : l ≤ 1} {out : ℤ → ℤ → SourceStageRawChart X l}
      (prepared : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
        (.terminal l small out)) :
      SourceStagePreparedTrainedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse CQ CS CK CB
        (.terminal l small out)
  | continued (fit : SourceStageAffineFit chart (sourceStageForecastDomain outer M U A H))
      (D : ℕ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
      (height : SourceStageAffineHeightData fit outer D CQ CS CK CB)
      (prepared : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
        (.continued fit.rank (fit.clippedChild cap B))) :
      SourceStagePreparedTrainedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse CQ CS CK CB
        (.continued fit.rank (fit.clippedChild cap B))

theorem sourceStage_prepare_trained_forecast_leaf {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (chart : SourceStageRawChart X k) (outer : Set X) (M U : ℕ) (A H : ℤ)
    (embed : X → F) (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    (Q : ℕ) (hQ : 0 < Q) (hp : integrality.HasOwnPeriod Q) (Dmax : ℝ) (sparse : Prop)
    (hmasks : chart.masks = sourceStageSeparateMasks embed integrality frozen)
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase embed)
    (hcap : ∀ x h m, sourceStageForecastDomain outer M U A H x h m →
      (∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m) ∧
      (chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m))
    (CQ CS CK CB : ℝ) :
    let domain := sourceStageForecastDomain outer M U A H
    (sparse ∨ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Dmax ∧
      ((∃ fit : SourceStageTerminalFit chart domain,
        (∃ P : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        ∀ x j, (fit.base x j).den ∣ D) ∨
      (∃ fit : SourceStageAffineFit chart domain,
        (∃ P : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        SourceStageAffineHeightData fit outer D CQ CS CK CB ∧
        ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ f : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness chart outer M U A H,
        (w.short : ℚ) = f w.long * (w.μ : ℚ)))) →
    ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧
      SourceStagePreparedTrainedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse CQ CS CK CB out ∧
      ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
  dsimp only
  intro hcase
  let domain := sourceStageForecastDomain outer M U A H
  let prepared := SourceStagePreparedTrainedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse CQ CS CK CB
  have emit (fit : SourceStageTerminalFit chart domain) (D : ℕ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
      (P : F →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
      (hden : ∀ x j, (fit.base x j).den ∣ D) :
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ prepared out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
    refine ⟨.terminal fit.rank fit.small (fit.frozenChildAt cap B embed integrality frozen), trivial, ?_, ?_⟩
    · exact .terminal (.terminal fit D hD hDmax P hP hden
        (fun h m => fit.frozenChildAt_gate_affine cap B embed integrality frozen h m P hP hrow))
    · intro x h m hd
      exact (fit.frozenChildAt_count cap B embed integrality frozen hmasks x h m hd
        (hcap x h m hd).1 (hcap x h m hd).2).symm
  rcases hcase with hs | ⟨D, hD, hDmax, (⟨fit, ⟨P, hP⟩, hden⟩ | ⟨fit, ⟨P, hP⟩, hHeight, per, hper, hbound, hown⟩ | ⟨f, hf⟩)⟩
  · exact ⟨.deferred k chart, trivial, .deferred (.sparse hs), fun _ _ _ _ => rfl⟩
  · exact emit fit D hD hDmax P hP hden
  · by_cases hsmall : fit.rank ≤ 1
    · exact emit (fit.asTerminal hsmall) D hD hDmax P hP hHeight.base_den
    have hp' : chart.masks.HasOwnPeriod Q := by
      rw [hmasks]
      exact sourceStage_separate_masks_own_period embed integrality frozen hp
    have hlinear := fit.clipped_child_linear_base cap B embed P hP
      (fun g hg => hrow g (List.mem_append.mpr (Or.inl hg)))
      (fun g hg => hrow g (List.mem_append.mpr (Or.inr hg)))
    have hsplit := sourceStage_quotient_retains_frozen_masks chart embed integrality frozen hmasks
      fit.quotientMap fit.sectionMap fit.sectionRight fit.basis fit.base fit.own fit.scale
    refine ⟨.continued fit.rank (fit.clippedChild cap B), fit.fewer, ?_, ?_⟩
    · exact .continued fit D hD hDmax hHeight
        (.continued fit (lt_of_not_ge hsmall) D hD hDmax P hP hHeight.base_den per hper hbound hown
          (Nat.mul_pos hQ hper) (fit.clipped_child_period cap B hp' hown) hlinear hsplit)
    · intro x h m hd
      exact (fit.clipped_child_count cap B x h m hd (hcap x h m hd).1 (hcap x h m hd).2).symm
  · exact ⟨.deferred k chart, trivial, .deferred (.ratio f hf), fun _ _ _ _ => rfl⟩

end Erdos269Proof

end

/- Inlined local module SourceStageTrainedStopped. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Restore the exact shifted integrality and frozen masks before retaining the fit. -/
namespace Erdos269Proof

open Filter


theorem eventually_sourceStage_prepare_stopped_leaf_trained {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
      ∀ (R : SourceStageRows W k k) (allowed : ℤ → Prop) (bands : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ j, 0 < width j) →
      ∀ centerTwice : Fin k → ℤ,
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ base : Fin k → W →ₗ[ℝ] ℝ, (∀ x i, base i x = R.base i x) →
      ∀ normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ), (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (bands i) (width i)) → ¬ SourceStageShort R Y η width →
      ∀ B : ℝ, 0 ≤ B → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * B) →
      ∀ (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
        (M U : ℕ) (A H : ℤ) (density T₀ P₀ K : ℝ),
      0 < M → 0 ≤ A → 0 ≤ H → 0 < density → 0 < K →
      (∀ h m, sourceStageForecastLabelAt M U A H h m → allowed m) →
      (∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P) →
      ∀ Hbase Inv sectionCap kernelCap : ℝ, 0 ≤ Hbase → 0 ≤ Inv →
      (∀ (x : witnessIntegerLattice W), (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀ →
        ∀ i, |R.base i (x : W)| ≤ Hbase) →
      (∀ i j, |normal.symm (Pi.single i 1) j| ≤ Inv) →
      let Qcap := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * B)
      (∀ q ≤ k, integerMatrixRepresentativeBound k q Qcap 1 ≤ sectionCap) →
      (∀ q ≤ k, (integerKernelBasisBound k q Qcap : ℝ) ≤ kernelCap) →
      (∀ v ∈ family, v.ε *
        (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
          Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1) →
      let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
      (∀ q : ℕ, 0 < q → q ≤ k →
        let error := sourceStageIndexCap (Module.finrank ℝ W) density * σ +
          K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
        4 * (2 * (q : ℝ) * σ) ≤ 1 ∧
          (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
            ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1 ∧
          error < 1 / 2 ∧
          6 * error * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) →
      let embed := fun x : witnessIntegerLattice W => (x : W)
      let outer := {x : witnessIntegerLattice W |
        embed x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
      let domain := sourceStageForecastDomain outer M U A H
      ∀ (cap : List (SourceStageGate (witnessIntegerLattice W) k)) (box : ℤ)
        (integrality : SourceStageMasks (witnessIntegerLattice W))
        (frozen : List (SourceStageFrozenGuard W)) (Q : ℕ),
      0 < Q → integrality.HasOwnPeriod Q →
      (∀ g ∈ cap, g.HasLinearBase embed) →
      (∀ x h m, domain x h m →
        (∀ z, z ∈ R.clip (embed x) m ↔ ∀ g ∈ cap, g.holds x z h m) ∧
        R.clip (embed x) m ⊆ sourceStageIntegerBox (fun _ => -box) (fun _ => box) m) →
      let masks := sourceStageSeparateMasks embed integrality frozen
      let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
        ⟨(R.restrictBase embed).endpointGates bands, masks, fun x _ m => R.clip (embed x) m⟩
      let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
      let sparse := ∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
        ((sourceStageFixedLabelOccupied W ambient v.bases h m).card : ℝ) < v.nominalPopulation / density
      ∃ out : RecursiveSourceChart (witnessIntegerLattice W), out.continuedRanksBelow k ∧
        SourceStagePreparedTrainedLeaf chart outer M U A H embed cap box integrality frozen Q
          (sourceStageIndexCap (Module.finrank ℝ W) density) sparse Qcap sectionCap kernelCap
          ((k : ℝ) * Qcap * ((k : ℝ) * Inv * Hbase) + 1) out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
  filter_upwards [eventually_sourceStage_resolve_lifted_stopped_forecast_height (r := r) (k := k) hη]
    with Y hY
  intro W _ time direction hdir R allowed bands width hwidth centerTwice hreflect base hbase normal hnormal hwide hstop
    B hB hcoeff family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii
    Hbase Inv CS CK hHbase hInv hBaseHeight hInverse
  dsimp only
  intro hCS hCK hmesh hmargins cap box integrality frozen Q hQ hperiod hcapRow hcap
  let embed := fun x : witnessIntegerLattice W => (x : W)
  let masks := sourceStageSeparateMasks embed integrality frozen
  let lifted := sourceStageExtendMasks embed masks
  let outer := {x : witnessIntegerLattice W |
    embed x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
  let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
    ⟨(R.restrictBase embed).endpointGates bands, masks, fun x _ m => R.clip (embed x) m⟩
  let realChart : SourceStageRawChart W k := ⟨R.endpointGates bands, lifted, fun x _ m => R.clip x m⟩
  let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
  let sparse := ∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
    ((sourceStageFixedLabelOccupied W ambient v.bases h m).card : ℝ) < v.nominalPopulation / density
  have hrestrict : realChart.restrictBase embed = chart := by
    rw [show realChart.restrictBase embed = _ from R.restrictBase_raw_leaf embed bands lifted,
      sourceStage_extend_masks_restrict embed Subtype.val_injective masks]
    rfl
  have hforecast := hY W time direction hdir R allowed bands width lifted hwidth centerTwice hreflect base hbase normal hnormal
    hwide hstop B hB hcoeff family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii
    Hbase Inv CS CK hHbase hInv hBaseHeight hInverse hCS hCK hmesh hmargins
  change sparse ∨ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ _ ∧ _ at hforecast
  have hlinear : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase embed := by
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact (R.restrictBase embed).endpointGates_linear_base bands embed base (fun x i => hbase (embed x) i) g hg
    · exact hcapRow g hg
  apply sourceStage_prepare_trained_forecast_leaf chart outer M U A H embed cap box
    integrality frozen Q hQ hperiod _ sparse rfl hlinear hcap _ _ _ _
  let result (c : SourceStageRawChart (witnessIntegerLattice W) k) : Prop :=
    sparse ∨ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) density ∧
      ((∃ fit : SourceStageTerminalFit c (sourceStageForecastDomain outer M U A H),
        (∃ P : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        ∀ x j, (fit.base x j).den ∣ D) ∨
      (∃ fit : SourceStageAffineFit c (sourceStageForecastDomain outer M U A H),
        (∃ P : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        SourceStageAffineHeightData fit outer D ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * B)) CS CK
          ((k : ℝ) * ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * B)) * ((k : ℝ) * Inv * Hbase) + 1) ∧
        ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ f : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness c outer M U A H,
        (w.short : ℚ) = f w.long * (w.μ : ℚ)))
  change result (realChart.restrictBase embed) at hforecast
  change result chart
  rwa [hrestrict] at hforecast

end Erdos269Proof

end

/- Inlined local module SourceStageTrainedPolarLeaf. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Prepare frozen polar leaves uniformly over the spectral frame and internal row types. -/
namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u v w

namespace SourceFrozenPolarData

section Trained
variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y η : ℝ} {M U₀ : ℕ} {A H : ℤ}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {P R ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
  (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
  {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ) (Q : ℕ)
  (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)

def PreparedTrainedStopped (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (S : Finset ι) (CQ CS CK CB : ℝ) (out : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
  let rows := D.clippedRows I C d
  let masks := sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)
  let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
    ⟨rows.endpointGates bands, masks, fun x _ m => rows.clip x m⟩
  let R := D.realClippedRows I C d
  let ambient : SourceStageRawChart W k := ⟨R.endpointGates bands, [], fun x _ m => R.clip x m⟩
  SourceStagePreparedTrainedLeaf chart G.outer M U₀ A H D.embed (D.leafCap C d) B
    (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I) Q
    (sourceStageIndexCap (Module.finrank ℝ W) G.density) (G.sparse ambient) CQ CS CK CB out

end Trained


theorem eventually_prepare_frozen_polar_leaf_trained {r k : ℕ}
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1),
      ∀ {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R]
        {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (allowed : ℤ → Prop) (hnonneg : ∀ m, allowed m → 0 ≤ m)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (I : D.Basis) (C : SourceStageClipCell U)
        (Hrow Hbase Inv CS CK : ℝ) (hL : L ≤ 0) (hRow : 0 ≤ Hrow) (hBase : 0 ≤ Hbase) (hInv : 0 ≤ Inv)
        (hRowBound : ∀ i j, |(D.realClippedRows I C d).row i (Pi.single j 1)| ≤ Hrow)
        (hBaseBound : ∀ x ∈ G.outer, ∀ i, |(D.realClippedRows I C d).base i (x : W)| ≤ Hbase)
        (hInverse : ∀ i j, |(D.polarNormal I).symm (Pi.single i 1) j| ≤ Inv)
        (hCS : ∀ q ≤ k, integerMatrixRepresentativeBound k q
          ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))) 1 ≤ CS)
        (hCK : ∀ q ≤ k, (integerKernelBasisBound k q
          ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))) : ℝ) ≤ CK)
        (leaf : SourceStageLeaf (witnessIntegerLattice W) k)
        (hstop : ¬ grid.short I leaf.tuple)
        (hwidth : ∀ j, (D.clippedRows I C d).hasWidth allowed j (leaf.bands j) (grid.width (leaf.tuple j)))
        (S : Finset ι) (hMasks : leaf.masks = sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)),
      let chart : SourceStageRawChart (witnessIntegerLattice W) k :=
        ⟨(D.clippedRows I C d).endpointGates leaf.bands, leaf.masks, fun x _ m => (D.clippedRows I C d).clip x m⟩
      let CQ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))
      ∃ out, out.continuedRanksBelow k ∧
        D.PreparedTrainedStopped e d B Q G I C leaf.bands S CQ CS CK ((k : ℝ) * CQ * ((k : ℝ) * Inv * Hbase) + 1) out ∧
        ∀ x h m, G.domain x h m → chart.count x h m = out.count x h m := by
  filter_upwards [eventually_sourceStage_prepare_stopped_leaf_trained (r := r) (k := k) hη,
    eventually_ge_atTop (1 : ℝ)] with Y hY hY₁
  intro W _ time direction hdir P R ι _ _ _ _ M U₀ A H L envelope top D hEmbed grid G allowed hnonneg hLabel Q hQ hPeriod U e d B hBox
    I C Hrow Hbase Inv CS CK hL hRow hBase hInv hRowBound hBaseBound hInverse hCS hCK
    leaf hstop hwidth S hMasks
  have hpos := zero_lt_one.trans_le hY₁
  let rows := D.realClippedRows I C d
  let width : Fin k → ℝ := fun j => grid.width (leaf.tuple j)
  have hposWidth (j : Fin k) : 0 < width j := sourceStageWidth_positive hpos _
  have hactualWidth (j : Fin k) : rows.hasWidth allowed j (leaf.bands j) (width j) :=
    D.realClippedRows_width I C d (hwidth j)
  obtain ⟨centerTwice, hreflect⟩ := sourceStage_aligned_box_cell_reflection C D.lowScaled D.highScaled d
    rows allowed hnonneg
  let coeff := Hrow * Y ^ (2 * η)
  have hCoeff : 0 ≤ coeff := mul_nonneg hRow (Real.rpow_nonneg hpos.le _)
  have hW₁ (i : Fin k) : Y ^ (-2 * η) ≤ width i := by
    apply Real.rpow_le_rpow_of_exponent_le hY₁
    have hi := mul_nonneg hη.le (Nat.cast_nonneg (α := ℝ) (leaf.tuple i))
    linarith only [hL, hi]
  have hcoef (i j : Fin k) : |rows.row i (Pi.single j 1)| ≤ width i * coeff := by
    refine (hRowBound i j).trans ?_
    calc
      Hrow = Y ^ (-2 * η) * coeff := by
        unfold coeff
        rw [mul_left_comm, ← Real.rpow_add hpos]
        simp only [neg_mul, neg_add_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hW₁ i) hCoeff
  have hbox (x : witnessIntegerLattice W) (h m : ℤ) (hd : G.domain x h m) :
      (∀ z, z ∈ rows.clip (x : W) m ↔ ∀ g ∈ D.leafCap C d, g.holds x z h m) ∧
      rows.clip (x : W) m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m := by
    refine ⟨fun z => ?_, D.leafCap_box I C d B ?_ (x : W) (hnonneg m (hLabel h m hd.label))⟩
    · simpa only [hEmbed] using D.leafCap_mem I C d x h m z
    · intro T hT j
      exact hBox T (sourceStageClipCell_subset C hT) j
  have hcapLinear : ∀ g ∈ D.leafCap C d, g.HasLinearBase (fun x : witnessIntegerLattice W => (x : W)) := by
    simpa only [hEmbed] using D.leafCap_linear_base C d
  obtain ⟨out, hRank, hPrepared, hCount⟩ :=
    hY W time direction hdir rows allowed leaf.bands width hposWidth centerTwice hreflect
      (fun j => D.baseLinear (D.basisIndex I j)) (fun _ _ => rfl) (D.polarNormal I) (fun _ _ => rfl)
      hactualWidth hstop coeff hCoeff hcoef G.family M U₀ A H G.density G.timeRadius G.phaseRadius G.dilation
      G.positiveM G.nonnegativeAmp G.nonnegativeShift G.positiveDensity G.positiveDilation hLabel G.radii
      Hbase Inv CS CK hBase hInv hBaseBound hInverse hCS hCK G.mesh G.margins (D.leafCap C d) B (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S))
      (D.polarGuards I) Q hQ (D.shifted_amplified_integrality_period hPeriod _) hcapLinear hbox
  let masks := sourceStageShiftMasks (D.polarMasks I) (sourceStageOffset e S)
  have hm : sourceStageSeparateMasks (fun x : witnessIntegerLattice W => (x : W))
      (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I) = masks := by
    simpa only [hEmbed] using (D.polarMasks_shift I (sourceStageOffset e S)).symm
  have hRows : rows.restrictBase (fun x : witnessIntegerLattice W => (x : W)) = D.clippedRows I C d := by
    simpa only [hEmbed] using D.realClippedRows_restrict I C d
  refine ⟨out, hRank, ?_, ?_⟩
  · let pureRows := rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))
    change SourceStagePreparedTrainedLeaf ⟨pureRows.endpointGates leaf.bands,
      sourceStageSeparateMasks (fun z : witnessIntegerLattice W => (z : W))
        (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I),
      fun z _ m => pureRows.clip z m⟩ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out at hPrepared
    dsimp only [pureRows] at hPrepared
    rw [hm, hRows] at hPrepared
    dsimp only [PreparedTrainedStopped]
    rw [hEmbed]
    exact hPrepared
  · intro x h m hd
    have hh := hCount x h m hd
    change SourceStageRawChart.count ⟨(rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))).endpointGates leaf.bands,
      sourceStageSeparateMasks (fun z : witnessIntegerLattice W => (z : W))
        (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)) (D.polarGuards I),
      fun z _ m => (rows.restrictBase (fun z : witnessIntegerLattice W => (z : W))).clip z m⟩ x h m = _ at hh
    rw [hm, hRows] at hh
    simpa only [hMasks] using hh

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageTrainedPolarPacket. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A common packet threshold before the spectral span and physical tube are chosen. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u v w

namespace SourceFrozenPolarData


theorem eventually_prepare_frozen_polar_packet_trained {r k : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype R] [DecidableEq R] [DecidableEq ι]
        {M U₀ : ℕ} {A H : ℤ} {L envelope : ℝ} {top : ℕ}
        (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
        (hEmbed : D.embed = fun x : witnessIntegerLattice W => (x : W))
        (grid : D.PreclockGrid Y η L envelope top)
        (G : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
        (good : SourceStageDomain (witnessIntegerLattice W))
        (hGood : ∀ x h m, good x h m → G.domain x h m)
        (allowed : ℤ → Prop) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
        (hLabel : ∀ h m, sourceStageForecastLabelAt M U₀ A H h m → allowed m)
        (Q : ℕ) (hQ : 0 < Q) (hPeriod : D.integrality.HasOwnPeriod Q)
        (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ)
        (hBox : ∀ S ⊆ U, ∀ j, -B ≤ D.lowScaled j - sourceStageOffset d S j ∧
          D.highScaled j - sourceStageOffset d S j ≤ B)
        (clocks : grid.ClockSlots allowed U e d Q)
        (corner : ∀ S ⊆ U, ∀ x h m, good x h m → allowed m → D.Corner U e d S x h m)
        (Hrow Hbase Inv CS CK : ℝ) (hL : L ≤ 0) (hRow : 0 ≤ Hrow) (hBase : 0 ≤ Hbase) (hInv : 0 ≤ Inv)
        (hRowBound : ∀ I (C : SourceStageClipCell U) i j, |(D.realClippedRows I C d).row i (Pi.single j 1)| ≤ Hrow)
        (hBaseBound : ∀ I (C : SourceStageClipCell U) x, x ∈ G.outer →
          ∀ i, |(D.realClippedRows I C d).base i (x : W)| ≤ Hbase)
        (hInverse : ∀ I i j, |(D.polarNormal I).symm (Pi.single i 1) j| ≤ Inv)
        (hCS : ∀ q ≤ k, integerMatrixRepresentativeBound k q
          ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))) 1 ≤ CS)
        (hCK : ∀ q ≤ k, (integerKernelBasisBound k q
          ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))) : ℝ) ≤ CK)
        (cones endpoints widths slots : ℕ)
        (hCones : 2 ^ Fintype.card R * 2 ^ (2 ^ U.card) ≤ cones)
        (hEndpoints : k ≤ endpoints) (hWidths : k * top ≤ widths) (hSlots : U.card ≤ slots),
      let CQ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))
      let CB := (k : ℝ) * CQ * ((k : ℝ) * Inv * Hbase) + 1
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ sourceStagePacketArity cones endpoints widths slots ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧
          ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedTrainedStopped e d B Q G I C bands S CQ CS CK CB t.2) ∧
        ∀ x h m, good x h m → allowed m →
          sourceStagePacketSum U (fun S => D.parentChart.count x
            (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
  filter_upwards [eventually_prepare_frozen_polar_leaf_trained.{u, v, w} (r := r) (k := k) hη, eventually_gt_atTop (1 : ℝ)] with Y hY hpos
  intro W _ time direction hdir P R ι _ _ _ _ _ M U₀ A H L envelope top D hEmbed grid G good hGood allowed hm hLabel Q hQ hPeriod U e d B hBox
    clocks corner Hrow Hbase Inv CS CK hL hRow hBase hInv hRowBound hBaseBound hInverse hCS hCK cones endpoints widths slots hCones hEndpoints hWidths hSlots
  classical
  let CQ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * (k * (Hrow * Y ^ (2 * η)))
  let CB := (k : ℝ) * CQ * ((k : ℝ) * Inv * Hbase) + 1
  let geometry (I : D.Basis) (C : SourceStageClipCell U) : grid.StopResolver good allowed U e d I C :=
    ⟨fun _ => True, fun _ _ _ _ _ => Or.inl trivial⟩
  let pieces := grid.prepareSignedCones hpos hη hm hPeriod clocks geometry
  let valid (out : RecursiveSourceChart (witnessIntegerLattice W)) : Prop :=
    ∃ I : D.Basis, ∃ C : SourceStageClipCell U, ∃ bands, sourceStageEndpointCount bands ≤ endpoints + widths ∧
            SourceStageBandOrigins (D.polarBands I) bands U
              (fun j => (D.polarRows I (fun _ _ => ∅)).increment (e j) (d j)) ∧ ∃ S ⊆ U, D.PreparedTrainedStopped e d B Q G I C bands S CQ CS CK CB out
  have hBounds := grid.prepareSignedCones_bounds hpos hη hm hPeriod clocks geometry
  apply sourceStage_full_bounded_packet pieces valid (D.amplifier : ℤ) D.parentChart.count
    cones endpoints widths slots (hBounds.1.trans hCones) hSlots
  · intro t ht
    exact ⟨(hBounds.2 t ht).1.trans hEndpoints, (hBounds.2 t ht).2.trans hWidths⟩
  · intro S hS x h m hg ha
    exact grid.prepareSignedCones_count hpos hη hm hPeriod clocks geometry S x h m (corner S hS x h m hg ha)
  · intro t ht
    change t ∈ grid.prepareSignedCones hpos hη hm hPeriod clocks geometry at ht
    obtain ⟨⟨I,C⟩, _, rfl⟩ := List.mem_map.mp ht
    intro leaf _ hstop hends horigin hwidth hmasks
    obtain ⟨S, hS, hMasks⟩ := hmasks
    obtain ⟨out, hRank, hPrepared, hCount⟩ :=
      hY W time direction hdir D hEmbed grid G allowed (fun m h => (hm m h).1) hLabel Q hQ hPeriod U e d B hBox
        I C Hrow Hbase Inv CS CK hL hRow hBase hInv (hRowBound I C) (hBaseBound I C) (hInverse I) hCS hCK
        leaf hstop hwidth S hMasks
    exact ⟨out, hRank, ⟨I, C, leaf.bands, hends, horigin, S, hS, hPrepared⟩, fun x h m hg _ => hCount x h m (hGood x h m hg)⟩

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageChosenTrainedPacket. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Numbered source links can consume a physical packet with the selected arithmetic fit intact. -/
namespace Erdos269Proof

open Filter

namespace SourceStageLivePointwiseChoice

variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)}
  [DecidableEq (SourceStageLiveOccurrence old)]
  {data : ∀ e : SourceStageLiveOccurrence old,
    SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W))}
  {period : Fin r → ℝ} {Y η F s T P : ℝ} {budget : SourceForcingPrefixCapacity}
  {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
  (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)

noncomputable def forecastPlan (e : SourceStageLiveOccurrence old) {a p loss : ℝ}
    (current : choice.ChosenForecast e a p loss) :
    SourceStagePhysicalPacketPlan W time direction hdir e.chart Y η M U later.1 later.2 choice.chamber.amplifier
      choice.slots (fun a => choice.schedule.clock a e.row) choice.good
      (budget.pieces r (sourceStageLiveWidthTop F η)) r (r * sourceStageLiveWidthTop F η)
      (budget.slots r (sourceStageLiveWidthTop F η)) (fun _ => True) :=
  choice.physicalPlan e (fun _ => True) ⟨current.geometry, current.outer_eq.ge,
    fun _ _ _ _ _ _ _ out _ hr => ⟨out, hr, trivial, fun _ _ _ _ => rfl⟩⟩

noncomputable def quotientCap (Y η F : ℝ) (e : SourceStageLiveOccurrence old) : ℝ :=
  (2 * latticeCoordinateConstantSum e.rank) * Y ^ (-(η / 2)) * ((e.rank : ℝ) * (Y ^ F * Y ^ (2 * η)))

noncomputable def baseCap (Y η F : ℝ) (e : SourceStageLiveOccurrence old) (inv : ℝ) : ℝ :=
  (e.rank : ℝ) * quotientCap Y η F e * ((e.rank : ℝ) * inv * Y ^ F) + 1

structure TrainedPacketClient (e : SourceStageLiveOccurrence old) {a p loss : ℝ}
    (current : choice.ChosenForecast e a p loss) (inv height : ℝ)
    (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop) : Prop where
  inverse_nonnegative : 0 ≤ inv
  row : ∀ I (C : SourceStageClipCell choice.slots) i j,
    |((choice.D e).realClippedRows I C (choice.schedule.reindex e)).row i (Pi.single j 1)| ≤ Y ^ F
  base : ∀ I (C : SourceStageClipCell choice.slots) x, x ∈ choice.outer → ∀ i,
    |((choice.D e).realClippedRows I C (choice.schedule.reindex e)).base i (x : W)| ≤ Y ^ F
  inverse : ∀ I i j, |((choice.D e).polarNormal I).symm (Pi.single i 1) j| ≤ inv
  section_bound : ∀ q ≤ e.rank, integerMatrixRepresentativeBound e.rank q (quotientCap Y η F e) 1 ≤ height
  kernel_bound : ∀ q ≤ e.rank, (integerKernelBasisBound e.rank q (quotientCap Y η F e) : ℝ) ≤ height
  replace : ∀ I (C : SourceStageClipCell choice.slots) bands S,
    sourceStageEndpointCount bands ≤ r + r * sourceStageLiveWidthTop F η →
    SourceStageBandOrigins ((choice.D e).polarBands I) bands choice.slots
      (fun a => ((choice.D e).polarRows I (fun _ _ => ∅)).increment
        (choice.schedule.clock a e.row) (choice.schedule.reindex e a)) →
    S ⊆ choice.slots → ∀ out,
    (choice.D e).PreparedTrainedStopped (fun a => choice.schedule.clock a e.row) (choice.schedule.reindex e)
      (sourceStageLiveLeafBox r Y F f) (data e).period current.geometry I C bands S
      (quotientCap Y η F e) height height (baseCap Y η F e inv) out →
    out.continuedRanksBelow e.rank →
    ∃ child : RecursiveSourceChart (witnessIntegerLattice W), child.continuedRanksBelow e.rank ∧ valid child ∧
      ∀ x h m, choice.good x h m → out.count x h m = child.count x h m


theorem number_packets (valid : Fin r → RecursiveSourceChart (witnessIntegerLattice W) → Prop)
    (passive : choice.PassiveClient valid)
    (active : ∀ e : SourceStageLiveOccurrence old,
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ budget.arity r (sourceStageLiveWidthTop F η) ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow e.rank ∧ valid e.row t.2) ∧
        ∀ x h m, choice.good x h m →
          sourceStagePacketSum choice.slots (fun S => e.chart.count x
            (h + m * sourceStageOffset (fun a => choice.schedule.clock a e.row) S)
            ((choice.chamber.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m) :
    let top := sourceStageLiveWidthTop F η
    ∃ link : SourceStageAdaptiveLink (ι := ℕ) old M U (budget.arity r top)
        (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step,
      link.outer = choice.outer ∧ link.guard = choice.guard ∧ link.amplifier = (choice.chamber.amplifier : ℤ) ∧
      link.slots.card = choice.slots.card ∧
      (∃ encode : SourceStageVectorSlot choice.D top ↪ ℕ, link.slots = choice.slots.map encode ∧
        ∀ a, link.clock (encode a) = choice.schedule.clock a) ∧
      ∀ row t, t ∈ link.roster row → valid row t.2 := by
  let top := sourceStageLiveWidthTop F η
  have hSlots : (choice.slots.card : ℤ) ≤ f.slots := by exact_mod_cast choice.slots_bound
  have hShift : later.2 + later.1 * ((choice.slots.card : ℤ) * f.step) ≤
      later.2 + later.1 * ((f.slots : ℤ) * f.step) :=
    (add_le_add) le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSlots f.step_nonneg) choice.later_nonneg)
  have hActive := SourceStageLiveOccurrence.forall_continued (old := old)
    (fun row k chart =>
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W), roster.length ≤ budget.arity r top ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow k ∧ valid row t.2) ∧
        ∀ x h m, choice.good x h m →
          sourceStagePacketSum choice.slots (fun S => chart.count x
            (h + m * sourceStageOffset (fun a => choice.schedule.clock a row) S)
            ((choice.chamber.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m) active
  obtain ⟨link, hOuter, hGuard, hAmp, hSlot, hClock, hValid⟩ :=
    sourceStage_adaptive_link_from_packets old M U _ _ later.1 later.2 f.amp f.step choice.outer choice.guard
      (choice.chamber.amplifier : ℤ) choice.slots choice.schedule.clock (budget.pieces r top) r (r * top)
      (budget.slots r top) valid choice.outer_subset choice.amplifier_bounds f.step_nonneg
      (fun a _ i => choice.clock_bounds a i) le_rfl hShift choice.slots_within_budget passive hActive
  letI := SourceStageLiveOccurrence.fintype old
  let encode := (Fintype.equivFin (SourceStageVectorSlot choice.D top)).toEmbedding.trans Fin.valEmbedding
  let numbered := link.relabelSlots encode
  refine ⟨numbered, hOuter, hGuard, hAmp, ?_, ⟨encode, ?_, ?_⟩, hValid⟩
  · exact (link.relabelSlots_card encode).trans (congrArg Finset.card hSlot)
  · exact congrArg (fun s => s.map encode) hSlot
  · intro a
    exact (link.relabelSlots_clock encode a).trans (congrFun hClock a)

end SourceStageLivePointwiseChoice


theorem eventually_sourceStage_chosen_trained_packet {r : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        (old : SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W)),
      ∀ [DecidableEq (SourceStageLiveOccurrence old)]
        (data : ∀ e : SourceStageLiveOccurrence old,
          SourceStageContinuedData e.chart (fun x : witnessIntegerLattice W => (x : W)))
        (period : Fin r → ℝ) (F s T P : ℝ) (budget : SourceForcingPrefixCapacity)
        (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds)
        (choice : SourceStageLivePointwiseChoice time direction hdir old data period Y η F s T P budget M U later f)
        (e : SourceStageLiveOccurrence old) (a p loss inv height : ℝ)
        (current : choice.ChosenForecast e a p loss)
        (valid : RecursiveSourceChart (witnessIntegerLattice W) → Prop),
      choice.TrainedPacketClient e current inv height valid →
      let top := sourceStageLiveWidthTop F η
      ∃ roster : RecursiveSourceRoster (witnessIntegerLattice W),
        roster.length ≤ budget.arity r top ∧
        (∀ t ∈ roster, t.2.continuedRanksBelow e.rank ∧ valid t.2) ∧
        ∀ x h m, choice.good x h m →
          sourceStagePacketSum choice.slots (fun S => e.chart.count x
            (h + m * sourceStageOffset (fun a => choice.schedule.clock a e.row) S)
            ((choice.chamber.amplifier : ℤ) * m)) = recursiveSourceRosterCount roster x h m := by
  have hRanks := (eventually_all (ι := Fin (r + 1))).mpr fun k =>
    SourceFrozenPolarData.eventually_prepare_frozen_polar_packet_trained.{0, 0, 0} (r := r) (k := k.val) hη
  filter_upwards [hRanks, eventually_ge_atTop (1 : ℝ)] with Y hRanks hY
  intro W _ time direction hdir old _ data period F s T P budget M U later f choice e a p loss inv height current valid client
  let top := sourceStageLiveWidthTop F η
  let plan := choice.forecastPlan e current
  let D := choice.D e
  let clock := fun a => choice.schedule.clock a e.row
  let reindex := choice.schedule.reindex e
  let slots := choice.slots
  have hCones : 2 ^ Fintype.card (Fin e.chart.gates.length) * 2 ^ (2 ^ slots.card) ≤ budget.pieces r top := by
    simpa only [Fintype.card_fin] using plan.cone_bound
  obtain ⟨out, hb, hv, hc⟩ := hRanks ⟨e.rank, Nat.lt_succ_of_le (choice.rank_bound e)⟩
    W time direction hdir D rfl plan.grid current.geometry choice.good plan.forecast_cover plan.allowed plan.allowed_bounds
    plan.label_allowed plan.period plan.positive_period (data e).own_period slots clock reindex plan.box plan.box_bounds
    plan.clocks plan.corner (Y ^ F) (Y ^ F) inv height height (show (0 : ℝ) ≤ 0 from le_rfl)
    (Real.rpow_nonneg (zero_le_one.trans hY) _) (Real.rpow_nonneg (zero_le_one.trans hY) _)
    client.inverse_nonnegative client.row (fun I C x hx => client.base I C x (current.outer_eq ▸ hx))
    client.inverse client.section_bound client.kernel_bound (budget.pieces r top) r (r * top) (budget.slots r top)
    hCones plan.endpoint_bound plan.width_bound plan.slot_bound
  obtain ⟨next, hn, hValid, hCount⟩ := sourceStage_replace_roster out choice.good
    (fun t => t.continuedRanksBelow e.rank ∧ valid t) (fun term ht => by
      obtain ⟨hr, I, C, bands, hEnds, hOrigin, S, hS, h⟩ := hv term ht
      obtain ⟨child, hRank, hChild, hEq⟩ := client.replace I C bands S hEnds hOrigin hS term.2 h hr
      exact ⟨child, ⟨hRank, hChild⟩, hEq⟩)
  refine ⟨next, hn.le.trans hb, hValid, ?_⟩
  intro x h m hg
  refine Eq.trans ?_ (hCount x h m hg)
  refine (sourceStagePacketSum_congr slots _ _ (fun S _ => ?_)).trans (hc x h m hg (plan.label_allowed h m hg.1.label))
  exact ((data e).polarData_parent_count time direction hdir choice.chamber.amplifier (choice.shift e) (choice.height e)
    x (h + m * sourceStageOffset clock S) ((choice.chamber.amplifier : ℤ) * m)).symm

end Erdos269Proof

end

/- Inlined local module SourceStageAnnotatedChosenLink. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Certify the actual physical replacement and deferred ancestry before numbering. -/

namespace Erdos269Proof

open Filter
open scoped BigOperators

universe u

section Output

variable {r : ℕ} {P ι : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y : ℝ}
  {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}

structure SourceStageAnnotatedOutput
    (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (outer : Set (witnessIntegerLattice W)) (exponent periodCap : ℝ)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (budget : SourceForcingPrefixCapacity) (Dmax : ℝ) (M U : ℕ) (A H : ℤ)
    (slots : Finset ι) (clock : ι → Fin r → ℤ) (amp : ℤ)
    (row : Fin r) (child : RecursiveSourceChart (witnessIntegerLattice W)) : Prop where
  entry : ∃ extra : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)),
    extra.card ≤ 1 ∧ (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
      SourceStageAnnotatedEntry root arithmetic outer (Y ^ exponent) periodCap budget (old.saved ∪ extra) child
  deferred : SourceStageDeferredStep
    (fun chart => ∃ b : SourceStageDeferredBirth W time direction hdir M U,
      b.entry = chart ∧ b.inStage outer A H family density)
    (old.state.roster row) slots (fun a => clock a row) amp child

theorem SourceStageAnnotatedOutput.passive
    (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    (outer : Set (witnessIntegerLattice W)) (exponent periodCap : ℝ)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (budget : SourceForcingPrefixCapacity) (Dmax : ℝ) (M U : ℕ) (A H : ℤ)
    (slots : Finset ι) (clock : ι → Fin r → ℤ) (amp : ℤ)
    (hGate : old.budget.gateCap ≤ budget.gateCap)
    (row : Fin r) (head : ℤ × RecursiveSourceChart (witnessIntegerLattice W))
    (hHead : head ∈ old.state.roster row) (hPassive : head.2.continuedRanksBelow 0)
    (S : Finset ι) (hS : S ⊆ slots) :
    SourceStageAnnotatedOutput old outer exponent periodCap family density budget Dmax M U A H slots clock amp
      row (head.2.translateLabels (sourceStageOffset (fun a => clock a row) S) amp) := by
  refine ⟨⟨∅, by simp, by simp, ?_⟩, SourceStageDeferredStep.passive head hHead S hS⟩
  simpa only [Finset.union_empty] using
    (SourceStageAnnotatedEntry.passive (old.entries row head hHead) hPassive
      (sourceStageOffset (fun a => clock a row) S) amp outer (Y ^ exponent) periodCap budget hGate)

end Output


theorem SourceStageLivePointwiseChoice.annotateLink
    {r : ℕ} {P : Type*} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    [IsZLattice ℝ (witnessIntegerLattice W)]
    [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
    {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y η : ℝ}
    {root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {arithmetic : SourceStageLiveArithmetic W}
    (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
    [DecidableEq (SourceStageLiveOccurrence old.state)]
    (hY : 0 < Y) (period : Fin r → ℝ) {s : ℝ} {M U : ℕ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
    (choice : SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
      period Y η old.exponent s old.timeRadius old.phaseRadius old.budget M U later f)
    (hOwn : 0 < sourceStageLiveOwnCap M U later f) (hScale : 0 < sourceStageLiveScaleCap M later)
    (exponent periodCap Dmax : ℝ) (hExponent : 0 ≤ exponent)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (density : ℝ) (hDensity : 0 < density) (hDen : ∀ b ∈ old.saved, (b.denominator : ℝ) ≤ Dmax) :
    let top := sourceStageLiveWidthTop old.exponent η
    let budget := old.budget.extend r top
    let valid := SourceStageAnnotatedOutput old choice.outer exponent periodCap family density budget Dmax
      M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ)
    ∀ (link : SourceStageAdaptiveLink (ι := ℕ) old.state M U (old.budget.arity r top)
      (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step),
      link.outer = choice.outer →
      link.guard = choice.guard →
      link.amplifier = (choice.chamber.amplifier : ℤ) →
      link.slots.card = choice.slots.card →
      (∃ encode : SourceStageVectorSlot choice.D top ↪ ℕ, link.slots = choice.slots.map encode ∧
        ∀ a, link.clock (encode a) = choice.schedule.clock a) →
      (∀ row t, t ∈ link.roster row → valid row t.2) →
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        next.state = link.next ∧ next.budget = budget ∧ next.exponent = exponent ∧
        next.periodCap = periodCap ∧ next.family = family ∧ next.density = density ∧
        SourceStageAnnotatedLinkCertificate old next period η (old.budget.radiusCost r * η) Dmax f.slots link ∧
        Nonempty (SourceStagePlannedGuardCertificate old next η later f link) := by
  dsimp only
  intro link hOuter hGuard hAmp hSlotsCard hEncoding hValid
  obtain ⟨encode, hSlots, hClock⟩ := hEncoding
  let top := sourceStageLiveWidthTop old.exponent η
  let budget := old.budget.extend r top
  have hRef : ∀ b ∈ link.slots, ∃ ref : Fin r, ∀ i,
      |period i * (link.clock b i : ℝ) - period ref * (link.clock b ref : ℝ)| < Y ^ (-η) := by
    rw [hSlots]
    exact sourceStage_numbered_clock_reference period choice.slots choice.schedule.clock
      (fun a => a.1.row) encode hClock (fun a _ i => choice.schedule.phase_error a i)
  have hRoster : (sourceStageJointTerminalRoster link.roster).length ≤ budget.occurrences := by
    rw [sourceStageJointTerminalRoster_length]
    calc
      _ ≤ ∑ row : Fin r, (old.state.roster row).length * old.budget.arity r top :=
        Finset.sum_le_sum (fun row _ => link.length_bound row)
      _ = (sourceStageJointTerminalRoster old.state.roster).length * old.budget.arity r top := by
        rw [sourceStageJointTerminalRoster_length, Finset.sum_mul]
      _ ≤ budget.occurrences := Nat.mul_le_mul_right _ old.roster_bound
  obtain ⟨next, hState, hBudget, hExp, hPeriod, hFamily, hDensityEq, hTime, hPhase, hCert⟩ :=
    sourceStage_annotate_numbered_link old hY period η (old.budget.radiusCost r * η) Dmax f.slots
      link (by exact_mod_cast hOwn) choice.chamber hOuter hGuard hAmp choice.radius_loss
      (by rw [hSlotsCard]; exact choice.slots_bound) hRef budget hRoster exponent periodCap
      hExponent family density hDensity hDen
      (fun row t ht => by simpa only [hOuter] using (hValid row t ht).entry)
      (fun row t ht => by
        rw [hSlots, hOuter, hAmp]
        exact SourceStageDeferredStep.of_clockEncoding (hValid row t ht).deferred encode
          (fun a => congrFun (hClock a) row))
  let forms := sourceStageLiveGuards old.state (sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data))
  have hCount : (∑ row : Fin r, (old.state.roster row).length) ≤ old.budget.occurrences := by
    simpa only [sourceStageJointTerminalRoster_length] using old.roster_bound
  have hRows := sourceStage_live_guard_count old.state
    (sourceStageLiveSeed time direction hdir old.state (fun e => (old.live e).data))
    old.budget.occurrences old.budget.rows hCount
    (fun e => by simpa only [Fintype.card_fin] using (old.live e).row_bound)
  have hForms : forms.card ≤ old.budget.guards := by
    apply hRows.trans
    unfold SourceForcingPrefixCapacity.guards SourceForcingPrefixCapacity.bases
    apply Nat.mul_le_mul_left
    rw [mul_comm (2 ^ old.budget.rows) old.budget.rows, Nat.mul_add, mul_one]
    omega
  exact ⟨next, hState, hBudget, hExp, hPeriod, hFamily, hDensityEq, hCert,
    ⟨⟨forms, rfl, hForms, by omega, by omega, choice.chamber, hTime, hPhase, hOuter, hGuard, hAmp, choice.radius_loss⟩⟩⟩


theorem eventually_sourceStage_annotate_chosen_link {r : ℕ} {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
        (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
        {P : Type u} (root : P → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ))
        (arithmetic : SourceStageLiveArithmetic W)
        [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
        (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic),
      ∀ [DecidableEq (SourceStageLiveOccurrence old.state)]
        (period : Fin r → ℝ) (s : ℝ) (M U : ℕ) (later : ℤ × ℤ) (f : SourceStageStepBounds)
        (choice : SourceStageLivePointwiseChoice time direction hdir old.state (fun e => (old.live e).data)
          period Y η old.exponent s old.timeRadius old.phaseRadius old.budget M U later f)
        (_hOwn : 0 < sourceStageLiveOwnCap M U later f) (_hScale : 0 < sourceStageLiveScaleCap M later)
        (exponent periodCap Dmax : ℝ) (hExponent : 0 ≤ exponent)
        (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
        (density : ℝ) (hDensity : 0 < density) (hDen : ∀ b ∈ old.saved, (b.denominator : ℝ) ≤ Dmax),
      let top := sourceStageLiveWidthTop old.exponent η
      let budget := old.budget.extend r top
      let valid := SourceStageAnnotatedOutput old choice.outer exponent periodCap family density budget Dmax
        M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ)
      (∀ e : SourceStageLiveOccurrence old.state, Nonempty (choice.ActiveClient e (valid e.row))) →
      ∃ link : SourceStageAdaptiveLink (ι := ℕ) old.state M U (old.budget.arity r top)
        (f.amp * later.1) (later.2 + later.1 * ((f.slots : ℤ) * f.step)) later.1 later.2 f.amp f.step,
      ∃ next : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        next.state = link.next ∧ next.budget = budget ∧ next.exponent = exponent ∧
        next.periodCap = periodCap ∧ next.family = family ∧ next.density = density ∧
        SourceStageAnnotatedLinkCertificate old next period η (old.budget.radiusCost r * η) Dmax f.slots link ∧
        Nonempty (SourceStagePlannedGuardCertificate old next η later f link) := by
  filter_upwards [eventually_sourceStage_chosen_live_physical_link (r := r) hη,
    eventually_gt_atTop (0 : ℝ)] with Y hPhysical hY
  intro W _ time direction hdir P root arithmetic _ old _ period s M U later f choice hOwn hScale exponent periodCap Dmax
    hExponent family density hDensity hDen
  dsimp only
  intro active
  let top := sourceStageLiveWidthTop old.exponent η
  let budget := old.budget.extend r top
  let valid := SourceStageAnnotatedOutput old choice.outer exponent periodCap family density budget Dmax
    M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ)
  have hGate : old.budget.gateCap ≤ budget.gateCap := by
    unfold budget SourceForcingPrefixCapacity.extend SourceForcingPrefixCapacity.gateCap
    dsimp only
    omega
  have passive : choice.PassiveClient valid :=
    SourceStageAnnotatedOutput.passive old choice.outer exponent periodCap family density budget Dmax
      M U later.1 later.2 choice.slots choice.schedule.clock (choice.chamber.amplifier : ℤ) hGate
  obtain ⟨link, hOuter, hGuard, hAmp, hSlotsCard, ⟨encode, hSlots, hClock⟩, hValid⟩ :=
    hPhysical W time direction hdir old.state (fun e => (old.live e).data) period old.exponent s
      old.timeRadius old.phaseRadius old.budget M U later f choice valid passive active
  exact ⟨link, SourceStageLivePointwiseChoice.annotateLink old hY period choice hOwn hScale exponent periodCap Dmax
    hExponent family density hDensity hDen link hOuter hGuard hAmp hSlotsCard ⟨encode, hSlots, hClock⟩ hValid⟩

end Erdos269Proof
end

/- Inlined local module SourceStageProfilePolarRegistry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! In the actual frozen polar step, only the fitted graph adds a new horizontal mask period. -/
namespace Erdos269Proof.SourceFrozenPolarData

universe u v w
variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y η : ℝ} {M U₀ : ℕ} {A H : ℤ}
  {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R] [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
  (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
  {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ) (B : ℤ) (Q : ℕ)
  (forecast : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)


theorem preparedStopped_profile_registry_delta_withFrozen
    {J : Type*} {point : witnessIntegerLattice W →+ W} (hEmbed : D.embed = point)
    {root : J → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))}
    (hInherited : D.integrality.HasTerminalForms root (fun j : saved => j.1))
    {p : ℝ} (hDensity : forecast.density ≤ Y ^ p)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (S : Finset ι) {out : RecursiveSourceChart (witnessIntegerLattice W)}
    (hleaf : D.PreparedStopped e d B Q forecast I C bands S out) :
    ∃ extra : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)), extra.card ≤ 1 ∧
      (∀ b ∈ extra, (b.denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)) ∧
        out.HasProfileRegistryWithFrozen point root (saved ∪ extra) (D.polarGuards I) := by
  have hInt : (sourceStageShiftMasks D.amplifiedIntegrality (sourceStageOffset e S)).HasTerminalForms
      root (fun j : saved => j.1) :=
    SourceStageMasks.HasTerminalForms.shift
      (SourceStageMasks.HasTerminalForms.relabel hInherited (fun h _ => h)
        (fun _ m => (D.amplifier : ℤ) * m)) _
  have hRow : ∀ g ∈ (D.clippedRows I C d).endpointGates bands ++ D.leafCap C d, g.HasLinearBase point := by
    rw [← hEmbed]
    intro g hg
    rcases List.mem_append.mp hg with hBand | hCap
    · exact (D.clippedRows I C d).endpointGates_linear_base bands D.embed
        (fun j => D.baseLinear (D.basisIndex I j)) (fun _ _ => rfl) g hBand
    · exact D.leafCap_linear_base C d g hCap
  dsimp only [PreparedStopped] at hleaf
  rw [hEmbed] at hleaf
  obtain ⟨extra, hCard, hDen, hValid⟩ := SourceStagePreparedLeaf.profile_registry_delta_withFrozen hleaf hInt hRow
  have hCap : sourceStageIndexCap (Module.finrank ℝ W) forecast.density ≤
      sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p) := by
    unfold sourceStageIndexCap
    gcongr
  exact ⟨extra, hCard, fun b hb => (hDen b hb).trans hCap, hValid⟩

theorem preparedStopped_profile_registry_delta
    {J : Type*} {point : witnessIntegerLattice W →+ W} (hEmbed : D.embed = point)
    {root : J → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
    {saved : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W))}
    (hInherited : D.integrality.HasTerminalForms root (fun j : saved => j.1))
    {p : ℝ} (hDensity : forecast.density ≤ Y ^ p)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (S : Finset ι) {out : RecursiveSourceChart (witnessIntegerLattice W)}
    (hleaf : D.PreparedStopped e d B Q forecast I C bands S out) :
    ∃ extra : Finset (SourceStageSavedMaskBase (witnessIntegerLattice W)), extra.card ≤ 1 ∧
      (∀ b ∈ extra, (b.denominator : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p)) ∧
        out.HasProfileRegistry point root (saved ∪ extra) := by
  obtain ⟨extra, hCard, hDen, hValid⟩ :=
    D.preparedStopped_profile_registry_delta_withFrozen e d B Q forecast hEmbed hInherited hDensity I C bands S hleaf
  exact ⟨extra, hCard, hDen, RecursiveSourceChart.HasProfileRegistryWithFrozen.base hValid⟩

end Erdos269Proof.SourceFrozenPolarData

end

/- Inlined local module SourceStageProfileGateBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The exact stopped leaves fit the numerical gate and frozen-guard capacities. -/
namespace Erdos269Proof.SourceFrozenPolarData

open scoped BigOperators

universe u v w
variable {r k : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  [IsZLattice ℝ (witnessIntegerLattice W)]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1}
  {Y η : ℝ} {M U₀ : ℕ} {A H : ℤ}
  {P : Type u} {R : Type v} {ι : Type w} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R]
  (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
  {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ) (box : ℤ) (Q : ℕ)
  (forecast : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U₀ A H)
  (cap : SourceForcingPrefixCapacity) (top : ℕ)

private theorem leaf_clipped_gate_budget (hrank : k ≤ r) (hslots : U.card ≤ cap.slots r top)
    (C : SourceStageClipCell U) :
    (D.leafCap C d).length ≤ 2 * r * 2 ^ cap.slots r top :=
  (D.leafCap_length_le C d).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hrank)
    (Nat.pow_le_pow_right (by decide) hslots))


theorem preparedStopped_terminal_gate_cap (hr : 0 < r) (hrank : k ≤ r)
    (hrows : Fintype.card R ≤ cap.rows) (hfrozen : D.inherited.length ≤ cap.frozen)
    (hslots : U.card ≤ cap.slots r top)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (hEnd : sourceStageEndpointCount bands ≤ r + r * top)
    (S : Finset ι) {l : ℕ} {small : l ≤ 1} {table : ℤ → ℤ → SourceStageRawChart (witnessIntegerLattice W) l}
    (leaf : D.PreparedStopped e d box Q forecast I C bands S (.terminal l small table)) :
    ∀ h m, (table h m).gates.length ≤ (cap.extend r top).gateCap := by
  intro h m
  dsimp only [PreparedStopped] at leaf
  have hLen := (SourceStagePreparedLeaf.terminal_lengths leaf h m).1
  have hEnd' : ((D.clippedRows I C d).endpointGates bands).length ≤ r * (top + 1) := by
    rw [SourceStageRows.endpointGates_length, Nat.mul_succ]
    omega
  have hClip := leaf_clipped_gate_budget D d cap top hrank hslots C
  have hFrozen := (D.polarGuards_length_le I).trans (Nat.add_le_add hfrozen hrows)
  have hBox : 2 * l ≤ 2 * r := Nat.mul_le_mul_left 2 (small.trans hr)
  rw [hLen]
  unfold SourceForcingPrefixCapacity.gateCap SourceForcingPrefixCapacity.extend
  dsimp only
  omega


theorem preparedStopped_continued_caps (hrank : k ≤ r)
    (hrows : Fintype.card R ≤ cap.rows) (hfrozen : D.inherited.length ≤ cap.frozen)
    (hslots : U.card ≤ cap.slots r top)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (hEnd : sourceStageEndpointCount bands ≤ r + r * top)
    (S : Finset ι) {l : ℕ} {raw : SourceStageRawChart (witnessIntegerLattice W) l}
    (leaf : D.PreparedStopped e d box Q forecast I C bands S (.continued l raw)) :
    raw.gates.length ≤ (cap.extend r top).rows ∧
      ∃ data : SourceStageContinuedData raw D.embed, data.frozen.length ≤ (cap.extend r top).frozen := by
  dsimp only [PreparedStopped] at leaf
  have hLen := SourceStagePreparedLeaf.continued_gate_length leaf
  have hEnd' : ((D.clippedRows I C d).endpointGates bands).length ≤ r * (top + 1) := by
    rw [SourceStageRows.endpointGates_length, Nat.mul_succ]
    omega
  have hClip := leaf_clipped_gate_budget D d cap top hrank hslots C
  have hFrozen := (D.polarGuards_length_le I).trans (Nat.add_le_add hfrozen hrows)
  obtain ⟨data, _, hEq, _, _⟩ := SourceStagePreparedLeaf.continued_data leaf
  refine ⟨?_, data, ?_⟩
  · rw [hLen]
    unfold SourceForcingPrefixCapacity.extend
    dsimp only
    omega
  · rw [hEq]
    exact hFrozen


theorem preparedStopped_continued_boxed_gate_cap (hrank : k ≤ r)
    (hslots : U.card ≤ cap.slots r top)
    (I : D.Basis) (C : SourceStageClipCell U) (bands : SourceStageBands k)
    (hEnd : sourceStageEndpointCount bands ≤ r + r * top)
    (S : Finset ι) {l : ℕ} {raw : SourceStageRawChart (witnessIntegerLattice W) l}
    (leaf : D.PreparedStopped e d box Q forecast I C bands S (.continued l raw)) :
    raw.gates.length + 2 * l ≤ (cap.extend r top).rows := by
  dsimp only [PreparedStopped] at leaf
  have hLen := SourceStagePreparedLeaf.continued_gate_length leaf
  have hEnd' : ((D.clippedRows I C d).endpointGates bands).length ≤ r * (top + 1) := by
    rw [SourceStageRows.endpointGates_length, Nat.mul_succ]
    omega
  have hClip := leaf_clipped_gate_budget D d cap top hrank hslots C
  have hl : l < k := by cases leaf with | continued fit => exact fit.fewer
  have hBox : 2 * l ≤ 2 * r := Nat.mul_le_mul_left 2 (hl.le.trans hrank)
  rw [hLen]
  unfold SourceForcingPrefixCapacity.extend
  dsimp only
  omega

end Erdos269Proof.SourceFrozenPolarData

end

/- Inlined local module SourceStageAnnotatedLeafPassives. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Save exact deferred births and terminal tables at the stopped chart's own forecast labels. -/

namespace Erdos269Proof.SourceFrozenPolarData

variable {r k : ℕ} {P R J ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R]
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  [DecidableEq (SourceStageSavedMaskBase (witnessIntegerLattice W))]
  {time : W →L[ℝ] ℝ} {direction : W} {hdir : time direction = 1} {Y η : ℝ}
  {root : J → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ)}
  {arithmetic : SourceStageLiveArithmetic W}
  (old : SourceStageAnnotatedState W time direction hdir Y root arithmetic)
  (D : SourceFrozenPolarData (witnessIntegerLattice W) W P R k)
  {slots : Finset ι} (clock : ι → Fin r → ℤ) (row : Fin r) (d : ι → Fin k → ℤ) (B : ℤ) (Q : ℕ)
  {M U : ℕ} {A H : ℤ}
  (forecast : SourceStageForecastGeometry (k := k) W time direction hdir Y η M U A H)
  (exponent periodCap Dmax : ℝ) (top : ℕ)
  (I : D.Basis) (C : SourceStageClipCell slots) (bands : SourceStageBands k) (S : Finset ι)

theorem annotated_deferred_of_prepared
    (hEmbed : D.embed = sourceStageLatticePoint W)
    {l : ℕ} {chart : SourceStageRawChart (witnessIntegerLattice W) l}
    (leaf : D.PreparedStopped (fun a => clock a row) d B Q forecast I C bands S (.deferred l chart)) :
    SourceStageAnnotatedOutput old forecast.outer exponent periodCap forecast.family forecast.density
      (old.budget.extend r top) Dmax M U A H slots clock (D.amplifier : ℤ) row (.deferred l chart) := by
  refine ⟨⟨∅, by simp, by simp, trivial⟩, SourceStageDeferredStep.birth (fun _ => ?_)⟩
  obtain ⟨born, hEntry, hOuter, hA, hH, hFamily, hDensity⟩ :=
    D.deferred_birth_of_prepared hEmbed (fun a => clock a row) d B Q forecast I C bands S leaf
  exact ⟨born, hEntry, hOuter, hA, hH, hFamily, hDensity⟩


theorem annotated_terminal_of_prepared
    (hEmbed : D.embed = sourceStageLatticePoint W)
    (hInt : D.integrality.HasTerminalForms root (fun j : old.saved => j.1))
    {p : ℝ} (hDensity : forecast.density ≤ Y ^ p)
    (hDmax : sourceStageIndexCap (Module.finrank ℝ W) (Y ^ p) ≤ Dmax)
    (hr : 0 < r) (hrank : k ≤ r)
    (hRows : Fintype.card R ≤ old.budget.rows) (hFrozen : D.inherited.length ≤ old.budget.frozen)
    (hSlots : slots.card ≤ old.budget.slots r top)
    (hEnd : sourceStageEndpointCount bands ≤ r + r * top)
    {l : ℕ} {small : l ≤ 1} {table : ℤ → ℤ → SourceStageRawChart (witnessIntegerLattice W) l}
    (leaf : D.PreparedStopped (fun a => clock a row) d B Q forecast I C bands S (.terminal l small table)) :
    SourceStageAnnotatedOutput old forecast.outer exponent periodCap forecast.family forecast.density
      (old.budget.extend r top) Dmax M U A H slots clock (D.amplifier : ℤ) row (.terminal l small table) := by
  obtain ⟨extra, hCard, hDen, hValid⟩ := D.preparedStopped_profile_registry_delta
    (fun a => clock a row) d B Q forecast hEmbed hInt hDensity I C bands S leaf
  have hGate := D.preparedStopped_terminal_gate_cap (fun a => clock a row) d B Q forecast
    old.budget top hr hrank hRows hFrozen hSlots I C bands hEnd S leaf 0 0
  exact ⟨⟨extra, hCard, (fun b hb => (hDen b hb).trans hDmax), hValid, hGate⟩, fun hd => hd.elim⟩

end Erdos269Proof.SourceFrozenPolarData

end

/- Inlined local module SourceStageContinuedRegistryPeriod. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Keep the registry and the saved period on the same continued-data witness. -/
namespace Erdos269Proof

theorem SourceStagePreparedLeaf.continued_registry_period
    {G E P : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    [DecidableEq (SourceStageSavedMaskBase G)]
    {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)}
    {k l : ℕ} {chart : SourceStageRawChart G k} {outer : Set G} {M U : ℕ} {A H : ℤ}
    {cap : List (SourceStageGate G k)} {B : ℤ}
    {integrality : SourceStageMasks G} {frozen : List (SourceStageFrozenGuard E)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {child : SourceStageRawChart G l}
    (leaf : SourceStagePreparedLeaf chart outer M U A H point cap B integrality frozen Q Dmax sparse (.continued l child))
    {saved : Finset (SourceStageSavedMaskBase G)}
    (hIntegral : integrality.HasTerminalForms root (fun j : saved => j.1)) :
    ∃ extra : Finset (SourceStageSavedMaskBase G), extra.card ≤ 1 ∧
      (∀ b ∈ extra, (b.denominator : ℝ) ≤ Dmax) ∧
      ∃ data : SourceStageContinuedData child point,
        data.frozen = frozen ∧ 1 < l ∧
        (data.period : ℝ) ≤ (Q : ℝ) * (Dmax * (4 * M * U)) ∧
        data.integrality.HasTerminalForms root (fun j : ↥(saved ∪ extra) => j.1) := by
  cases leaf with
  | continued fit large D hD hDmax P hP hden period hp hbound hownDen hnewPeriod hnewOwn hlinear hmasks =>
    let b := fit.savedMaskBase point P hP D hD hden
    let extra : Finset (SourceStageSavedMaskBase G) := {b}
    let i : ↥(saved ∪ extra) := ⟨b, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    let T := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    let radius := sourceStageBoxImageRadius T B
    let tests : SourceStageMasks G :=
      (fun x (h m : ℤ) => integralRationalVector (fit.base x + h • fit.own + m • fit.scale)) :: integrality
    let data : SourceStageContinuedData (fit.clippedChild cap B) point :=
      ⟨-radius, radius, fun _ _ _ => rfl, hlinear, tests, frozen, hmasks, Q * period, hnewPeriod, by
        apply SourceStageMasks.HasOwnPeriod.left (b := frozen.map (fun guard x _ m => guard.holds (point x) m))
        rw [← show (fit.clippedChild cap B).masks = tests ++ _ from hmasks]
        exact hnewOwn⟩
    refine ⟨extra, by simp [extra], ?_, data, rfl, large, ?_, ?_⟩
    · intro p hp
      rw [show p = b from Finset.mem_singleton.mp hp]
      exact hDmax
    · have hp' : (period : ℝ) ≤ (D : ℝ) * (4 * M * U) := by exact_mod_cast hbound
      change ((Q * period : ℕ) : ℝ) ≤ _
      push_cast
      exact mul_le_mul_of_nonneg_left
        (hp'.trans (mul_le_mul_of_nonneg_right hDmax (by positivity))) (by positivity)
    · have hOld : integrality.HasTerminalForms root (fun j : ↥(saved ∪ extra) => j.1) :=
        SourceStageMasks.HasTerminalForms.monoSavedFinset hIntegral Finset.subset_union_left
      apply SourceStageMasks.HasTerminalForms.consIntegral hOld i
      intro h m
      refine ⟨h • fit.own + m • fit.scale, fun x => ?_⟩
      change integralRationalVector (fit.base x + h • fit.own + m • fit.scale) ↔
        integralRationalVector (fit.base x + (h • fit.own + m • fit.scale))
      rw [add_assoc]

end Erdos269Proof

end

/- Inlined local module SourceStageBoxedRationalFit. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Box the actual fitted child while retaining its mask and period witnesses. -/
namespace Erdos269Proof

noncomputable def SourceStageAffineFit.boxRadius {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (B : ℤ) : Fin fit.rank → ℤ :=
  sourceStageBoxImageRadius
    (sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis) B

noncomputable def SourceStageAffineFit.clippedChildBoxData {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ)
    {embed : X → F} (data : SourceStageContinuedData (fit.clippedChild cap B) embed) :
    SourceStageContinuedData (fit.clippedChild cap B) embed :=
  { data with
    low := -fit.boxRadius B
    high := fit.boxRadius B
    points := fun _ _ _ => rfl }

theorem SourceStageAffineHeightData.boxedClippedChild_bound {X F P : Type*}
    [AddCommGroup F] [Module ℝ F] [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    (fit : SourceStageAffineFit chart (sourceStageForecastDomain outer M U A H))
    {Dfit : ℕ} {CQ CS CK CB : ℝ} (heightData : SourceStageAffineHeightData fit outer Dfit CQ CS CK CB)
    (saved caps : List (SourceStageArithmeticGate X P k)) (logs : P → ℝ) (B : ℤ)
    (hrows : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    (cap : List (SourceStageGate X k)) (hcaps : caps.map (SourceStageArithmeticGate.gate logs) = cap)
    {embed : X → F} (data : SourceStageContinuedData (fit.clippedChild cap B) embed)
    {D : ℕ} (hD : 0 < D) (hDf : 0 < Dfit) (hM : 0 < M) {T J : ℝ} (hT : 1 ≤ T)
    (hDcap : (D : ℝ) ≤ T) (hDfit : (Dfit : ℝ) ≤ T) (hB : |(B : ℝ)| ≤ T)
    (hCQ : CQ ≤ T) (hCS : CS ≤ T) (hCK : CK ≤ T) (hCB : CB ≤ T)
    (hOwn : (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) ≤ T)
    (hScale : 2 * (M : ℝ) * (A : ℝ) ≤ T)
    (hsaved : ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded outer D T)
    (hbox : ∀ x h m, sourceStageForecastDomain outer M U A H x h m →
      chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m)
    (hJ : sourceStageChildHeight k fit.q fit.rank T ≤ J) :
    let canonical := fit.clippedChildBoxData cap B data
    Nonempty (SourceStageRationalChartBounds canonical.boxedChart canonical.boxedData outer J) := by
  subst cap
  let canonical := fit.clippedChildBoxData (caps.map (SourceStageArithmeticGate.gate logs)) B data
  obtain ⟨hGates,_,hRadius,Dnext,hDnext,hDnextCap,hRoster⟩ :=
    heightData.clippedChild_bound fit saved caps logs B hrows hD hDf hM hT
      hDcap hDfit hB hCQ hCS hCK hCB hOwn hScale hsaved hbox
  let V := sourceStageChildHeight k fit.q fit.rank T
  have hLow (i : Fin fit.rank) : |(canonical.low i : ℝ)| ≤ V := by
    change |((-fit.boxRadius B) i : ℝ)| ≤ V
    simpa only [Pi.neg_apply,Int.cast_neg,abs_neg,SourceStageAffineFit.boxRadius] using hRadius i
  have hHigh (i : Fin fit.rank) : |(canonical.high i : ℝ)| ≤ V := hRadius i
  let cert : SourceStageRationalChartBounds _ canonical outer V :=
    SourceStageRationalChartBounds.of_saved _ logs hDnext hDnextCap hGates hRoster hLow hHigh
  obtain ⟨boxed⟩ := cert.boxed (sourceStageChildHeight_one_le _ _ _ (zero_le_one.trans hT))
  exact ⟨boxed.mono_height hJ⟩




end Erdos269Proof

end

/- Inlined local module SourceStageForwardFittedOutput. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A continued fitted leaf consumes the planned numerical profile at its actual ranks. -/
namespace Erdos269Proof

theorem SourceStagePlannedForwardBounds.boxed_fitted_output
    {X E P : Type*} [AddCommGroup E] [Module ℝ E] [Fintype P]
    {r k dim M U : ℕ} {Y F η p T nextF : ℝ} {later : ℤ × ℤ} {f : SourceStageStepBounds}
    (planned : SourceStagePlannedForwardBounds r Y F η p T nextF M U later f)
    (hk : k ≤ r) (hdim : dim ≤ r) {chart : SourceStageRawChart X k} {outer : Set X}
    (fit : SourceStageAffineFit chart (sourceStageForecastDomain outer M U later.1 later.2))
    {Dfit : ℕ} (hDfit : 0 < Dfit) (hDfitCap : (Dfit : ℝ) ≤ sourceStageIndexCap dim (Y ^ p))
    (heightData : SourceStageAffineHeightData fit outer Dfit
      ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * ((k : ℝ) * (Y ^ F * Y ^ (2 * η))))
      T T
      ((k : ℝ) * ((2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) *
        ((k : ℝ) * (Y ^ F * Y ^ (2 * η)))) *
        ((k : ℝ) * ((r.factorial : ℝ) * (Y ^ F) ^ r) * Y ^ F) + 1))
    {D : ℕ} (hD : 0 < D) (hDcap : (D : ℝ) ≤ Y ^ F) (hM : 0 < M)
    (saved caps : List (SourceStageArithmeticGate X P k)) (logs : P → ℝ)
    (hRows : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    (cap : List (SourceStageGate X k)) (hCaps : caps.map (SourceStageArithmeticGate.gate logs) = cap)
    (hSaved : ∀ g ∈ saved ++ caps, g.IsRational ∧ g.Bounded outer D T)
    {embed : X → E}
    (data : SourceStageContinuedData (fit.clippedChild cap (sourceStageLiveLeafBox r Y F f)) embed)
    (hBox : ∀ x h m, sourceStageForecastDomain outer M U later.1 later.2 x h m →
      chart.points x h m ⊆ sourceStageIntegerBox
        (fun _ => -sourceStageLiveLeafBox r Y F f) (fun _ => sourceStageLiveLeafBox r Y F f) m) :
    let canonical := fit.clippedChildBoxData cap (sourceStageLiveLeafBox r Y F f) data
    Nonempty (SourceStageRationalChartBounds canonical.boxedChart canonical.boxedData outer (Y ^ nextF)) := by
  obtain ⟨_,hCQ,_,_,hCB⟩ := planned.fit k hk
  exact heightData.boxedClippedChild_bound fit saved caps logs _ hRows cap hCaps data
    hD hDfit hM planned.one_le (hDcap.trans planned.incoming)
    (hDfitCap.trans (planned.trainingIndex dim hdim)) planned.leafBox hCQ le_rfl le_rfl hCB
    planned.own planned.scale hSaved hBox
    (planned.child k hk fit.q (fit.quotient_rank_le.trans hk) fit.rank (fit.fewer.le.trans hk))



end Erdos269Proof

end
