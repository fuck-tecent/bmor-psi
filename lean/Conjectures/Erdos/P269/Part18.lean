import Conjectures.Erdos.P269.Part17
noncomputable section
/- Inlined local module SpectralMeshForcingSelectionWindow. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The forcing selection from the scale window, deletion budget, and profile bound. -/

namespace Erdos269Proof

open Filter

theorem eventually_forcing_complete_block_parallelogram (s d : ℕ)
    {a C₀ θ ω β p ξ γ k cT cW cB CW CΔ Cprofile Cbad : ℝ}
    (ha : 0 < a) (ha' : 4 * a < 1) (hC₀ : 10 < C₀)
    (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (hβ : 0 ≤ β) (hloss : θ + ω + β < a)
    (hcT : 0 < cT) (hcW : 0 < cW) (hcB : 0 < cB) (hCW : 0 ≤ CW)
    (hCΔ : 0 < CΔ) (hCprofile : 0 < Cprofile)
    (hdelete : (d : ℝ) * β + ξ < p)
    (hmass : 1 - (10 * (d : ℝ) + 3) * a - γ > 0) (hprofile : 2 * k < a) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
        (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (T w b q : ℝ),
        let T₀ := Y ^ (1 - 2 * a)
        let ρ := Y ^ (-10 * a)
        let m := Y ^ (1 - 3 * a)
        let Δ := forcingTimePhaseCovolume Γ t u hu
        ∀ (center : Fin ⌊T / (2 * T₀)⌋₊ → t.toLinearMap.ker) (bad : Finset Γ)
          (Profile : Fin ⌊T / (2 * T₀)⌋₊ → Type*)
          [∀ i, Fintype (Profile i)] [∀ i, Nonempty (Profile i)]
          (profile : ∀ i, Γ → Profile i) (curvature : ℝ → t.toLinearMap.ker → ℝ),
          Module.finrank ℝ E = s → Module.finrank ℝ t.toLinearMap.ker = d →
          cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-a - ω) ≤ w → w ≤ CW * Y ^ (-a + ω) →
          cB * w * Y ^ (-β) ≤ b → b ≤ w → Δ ≤ CΔ * Y ^ γ →
          (bad.card : ℝ) ≤ Cbad * (T * w ^ d / Δ) * Y ^ (-p + ξ) →
          (∀ i, (Fintype.card (Profile i) : ℝ) ≤ Cprofile * Y ^ k) →
          (∀ L P : ℝ, Y ^ (1 - 4 * a) ≤ L → Y ^ (-C₀ * a) ≤ P → P ≤ L →
            ForcingTubeMesh Γ t u hu L P) →
          (∀ i, ForcingBlockCurvature curvature (forcingFullBlock T T₀ i) (center i) b q) →
          ∃ i, ∃ x : Fin 4 → Γ,
            ForcingSelectedCorners t u hu bad (profile i) (forcingFullBlock T T₀ i) (center i)
              curvature T T₀ (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) b ρ m q x := by
  have hcCell : 0 < forcingCellCoefficient s d := by
    dsimp [forcingCellCoefficient, forcingRetainedCoefficient]
    positivity
  have hcFav : 0 < (1 / 2 : ℝ) ^ s / 16 := by positivity
  have hCd : 0 ≤ forcingSumCoefficient s d := by dsimp [forcingSumCoefficient]; positivity
  have hCs : 0 ≤ forcingShortCoefficient s d := by dsimp [forcingShortCoefficient]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_forcing_box_family_in_mesh_window ha ha' hC₀ hθ hω hβ hloss hcT hcW hcB hCW,
    eventually_forcing_deletion_fraction (Cbad := Cbad) hcB hcFav hdelete,
    eventually_forcing_profile_mass hcCell hCΔ hCprofile hmass hprofile,
    eventually_forcing_energy_integer ha (half_pos hcCell) hCΔ hCprofile hCd hCs hmass hprofile]
    with Y hY hwindow hdel hpop henergy
  intro E _ _ _ _ _ Γ _ _ t u hu T w b q
  dsimp only
  intro center bad Profile _ _ profile curvature hs hd hT hw hwupper hb hbupper hΔupper
    hbad hcard hmesh hcurvature
  let T₀ := Y ^ (1 - 2 * a)
  let ρ := Y ^ (-10 * a)
  let m := Y ^ (1 - 3 * a)
  let Δ := forcingTimePhaseCovolume Γ t u hu
  have hΔ := forcing_time_phase_covolume_pos Γ t u hu
  have hpow (e : ℝ) : 0 < Y ^ e := Real.rpow_pos_of_pos hY e
  have ht₀ : 0 < T₀ := hpow _
  have hρ : 0 < ρ := hpow _
  have hm : 0 < m := hpow _
  have ht : 0 < T := (mul_pos hcT (hpow _)).trans_le hT
  have hw₀ : 0 < w := (mul_pos hcW (hpow _)).trans_le hw
  obtain ⟨hT', hρb, hradii⟩ := hwindow T w b hT hw hwupper hb hbupper
  have hmesh' (L P : ℝ)
      (hL : L = T / 4 ∨ L = T₀ / 4 ∨ L = T₀ ∨ L = 2 * T₀ ∨ L = m)
      (hP : P = w ∨ P = b ∨ P = ρ ∨ P = 2 * ρ) : ForcingTubeMesh Γ t u hu L P := by
    obtain ⟨hL', hP', hPL⟩ := hradii L P hL hP
    exact hmesh L P hL' hP' hPL
  have hretain := hmesh' (T₀ / 4) b (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  have hsum := hmesh' (2 * T₀) (2 * ρ) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inr (Or.inr (Or.inr rfl)))
  have hshort := hmesh' m (2 * ρ) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    (Or.inr (Or.inr (Or.inr rfl)))
  have hdeletion : (bad.card : ℝ) ≤ ((1 / 2 : ℝ) ^ s / 32) * (T * b ^ d / Δ) := by
    have h := hdel T w b Δ (bad.card : ℝ) ht hw₀ hΔ hb hbad
    convert h.le using 1
    ring
  have hcard₁ (i : Fin ⌊T / (2 * T₀)⌋₊) : (1 : ℝ) ≤ Fintype.card (Profile i) := by
    have h : 1 ≤ Fintype.card (Profile i) := Nat.succ_le_iff.mpr Fintype.card_pos
    exact_mod_cast h
  apply forcing_complete_block_parallelogram Γ t u hu center bad Profile profile curvature
    ht₀ hT' hρ hρb hm hretain hsum hshort hcurvature
  · simpa only [hs, hd] using hdeletion
  · rw [hs, hd]
    intro i
    exact hpop Δ _ hΔ hΔupper (hcard₁ i) (hcard i)
  · rw [hs, hd]
    intro i double short n hdouble hshort' hn
    apply henergy Δ (Fintype.card (Profile i) : ℝ) hΔ hΔupper
      (zero_lt_one.trans_le (hcard₁ i)) (hcard i) double short n hdouble _ hn
    change (short : ℝ) ≤ forcingShortCoefficient s d * (T₀ * ρ ^ d / Δ) * Y ^ (-a)
    rw [mul_assoc, ← forcing_short_edge_scale hY d]
    exact hshort'

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingCorners. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! At large dyadic scales the actual frame discharges the geometric selection inputs. -/

namespace Erdos269Proof

open Filter

theorem PrimeForcingBudget.eventually_dyadic_corners
    {r heightDegree : ℕ} {C Cp L aCap H τ ℓ : ℝ} {pCap : ℝ → ℝ}
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ)
    {v : Fin r → ℝ} {ref : Fin r} {h c θ ω cT cW cB CW Cprofile Cbad : ℝ}
    (hτ : 0 < τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap) (hL : (r : ℝ) + 1 ≤ L)
    (hC : 10 < C) (hθ : 0 ≤ θ) (hω : 0 ≤ ω) (haperture : θ + ω ≤ budget.a / 8)
    (hcT : 0 < cT) (hcW : 0 < cW) (hcB : 0 < cB) (hCW : 0 ≤ CW) (hCprofile : 0 < Cprofile) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
        budget.μ (h * heightDegree + budget.μ) c) (T w b q : ℝ),
        let Y := spectralDyadic n ^ τ
        let T₀ := Y ^ (1 - 2 * budget.a)
        let ρ := Y ^ (-10 * budget.a)
        let m := Y ^ (1 - 3 * budget.a)
        ∀ (center : Fin ⌊T / (2 * T₀)⌋₊ → frame.time.toLinearMap.ker)
          (bad : Finset frame.lattice) (Profile : Fin ⌊T / (2 * T₀)⌋₊ → Type*)
          [∀ i, Fintype (Profile i)]
          (profile : ∀ i, frame.lattice → Profile i) (curvature : ℝ → frame.time.toLinearMap.ker → ℝ),
          cT * Y ^ (1 - θ) ≤ T → cW * Y ^ (-budget.a - ω) ≤ w → w ≤ CW * Y ^ (-budget.a + ω) →
          cB * w * Y ^ (-budget.β) ≤ b → b ≤ w →
          (bad.card : ℝ) ≤ Cbad * (T * w ^ frame.phaseRank / frame.timePhaseCovolume) *
            Y ^ (-budget.p + budget.ξ) →
          (∀ i, (Fintype.card (Profile i) : ℝ) ≤ Cprofile * Y ^ budget.profileExponent) →
          (∀ i, ForcingBlockCurvature curvature (forcingFullBlock T T₀ i) (center i) b q) →
          ∃ i, ∃ x : Fin 4 → frame.lattice,
            ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad (profile i)
              (forcingFullBlock T T₀ i) (center i) curvature T T₀
              (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀) b ρ m q x := by
  have hloss : θ + ω + budget.β < budget.a :=
    (add_le_add haperture le_rfl).trans_lt budget.aperture_margin
  have hselect (s d : Fin (r + 1)) :=
    eventually_forcing_complete_block_parallelogram s.val d.val (Cbad := Cbad)
      budget.a_pos budget.time_exponent_margin hC hθ hω budget.β_pos.le hloss
      hcT hcW hcB hCW (forcing_covolume_coefficient_pos d.val) hCprofile
      (budget.deletion_margin_at_rank (Nat.le_of_lt_succ d.isLt))
      (budget.cell_margin_at_rank (Nat.le_of_lt_succ d.isLt)) budget.energy_margin
  have hall := Filter.eventually_all.mpr (fun s : Fin (r + 1) =>
    Filter.eventually_all.mpr (fun d : Fin (r + 1) => hselect s d))
  filter_upwards [budget.eventually_dyadic_mesh (v := v) (ref := ref) (c := c) hτ hh hcap hL,
    (spectralDyadic_rpow_tendsto hτ).eventually hall] with n hmesh hcorners
  intro frame T w b q
  dsimp only
  intro center bad Profile _ profile curvature hT hw hwupper hb hbupper
    hbad hprof hsign
  letI : ∀ i, Nonempty (Profile i) := fun i => ⟨profile i 0⟩
  let s : Fin (r + 1) := ⟨frame.dimension, Nat.lt_succ_of_le frame.dimension_le⟩
  let d : Fin (r + 1) := ⟨frame.phaseRank, Nat.lt_succ_of_le frame.phase_rank_le⟩
  exact hcorners s d frame.lattice frame.time frame.speed frame.reference_time_speed T w b q
    center bad Profile profile curvature frame.ambient_rank rfl hT hw hwupper hb hbupper
    (hmesh frame).covolume_le hbad hprof (hmesh frame).mesh hsign

end Erdos269Proof

end

/- Inlined local module SourceStageSpectralCoverage. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Apply the graph training and slope transfer to the physical time-phase tubes. -/

namespace Erdos269Proof

open scoped Pointwise

theorem sourceStage_timePhaseBody_closedBall_geometry {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] :
    let B := meshTimePhaseBody (Metric.closedBall (0 : F) 1)
    Convex ℝ B ∧ Metric.closedBall (0 : WithLp 2 (ℝ × F)) 1 ⊆ B ∧
      (∀ x ∈ B, -x ∈ B) ∧ Bornology.IsBounded B ∧ MeasurableSet B := by
  dsimp only
  refine ⟨meshTimePhaseBody_convex (convex_closedBall _ _),
    closedBall_subset_meshTimePhaseBody le_rfl, ?_,
    meshTimePhaseBody_bounded Metric.isBounded_closedBall, ?_⟩
  · intro x hx
    change x.fst ∈ Metric.closedBall 0 1 ∧ x.snd ∈ Metric.closedBall 0 1 at hx
    change -x.fst ∈ Metric.closedBall 0 1 ∧ -x.snd ∈ Metric.closedBall 0 1
    simpa only [mem_closedBall_zero_iff, norm_neg] using hx
  · apply (Metric.isClosed_closedBall.measurableSet.prod Metric.isClosed_closedBall.measurableSet).preimage
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ F).continuous.measurable

theorem sourceStage_physical_difference_cover {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (time : E →L[ℝ] ℝ) (direction : E) (hdirection : time direction = 1)
    {T W T₀ W₀ K : ℝ} (hT : 0 < T) (hW : 0 < W) (hK : 0 < K)
    (htime : T₀ ≤ 2 * K * T) (hphase : W₀ ≤ 2 * K * W)
    (x : E) (hx : x ∈ sourceChamberPhysicalTube time direction hdirection 0 T₀ W₀) :
    let e := meshNormalizedCoordinates time direction hdirection hT.ne' hW.ne'
    ∃ y ∈ e.symm '' ((2 : ℝ) • meshTimePhaseBody
      (Metric.closedBall (0 : time.toLinearMap.ker) 1)), x = K • y := by
  let e := meshNormalizedCoordinates time direction hdirection hT.ne' hW.ne'
  let y₀ := (2 * K)⁻¹ • x
  let phase := sourceChamberPhaseCoordinate time direction hdirection
  have hnormx : |time x| ≤ T₀ ∧ ‖phase x‖ ≤ W₀ := by
    simpa only [sourceChamberPhysicalTube, Set.mem_ofPred_eq, sub_zero, phase] using hx
  have h2K : 0 < 2 * K := by positivity
  have hy₀ : y₀ ∈ sourceChamberPhysicalTube time direction hdirection 0 T W := by
    simp only [sourceChamberPhysicalTube, Set.mem_ofPred_eq, sub_zero]
    change |time y₀| ≤ T ∧ ‖phase y₀‖ ≤ W
    dsimp only [y₀]
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr h2K.le),
      map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr h2K.le)]
    constructor
    · apply (inv_mul_le_iff₀ h2K).mpr
      exact hnormx.1.trans htime
    · apply (inv_mul_le_iff₀ h2K).mpr
      exact hnormx.2.trans hphase
  have hye := (sourceChamber_actual_tube_coordinates time direction hdirection 0
    (T := T) (W := W) hT hW y₀).mpr hy₀
  have hunit : e y₀ ∈ meshTimePhaseBody (Metric.closedBall (0 : time.toLinearMap.ker) 1) := by
    simpa only [e, map_zero, zero_vadd, div_self hT.ne', div_self hW.ne',
      sourceChamber_scaled_body_unit] using hye
  refine ⟨e.symm ((2 : ℝ) • e y₀), ⟨_, ⟨e y₀, hunit, rfl⟩, rfl⟩, ?_⟩
  rw [map_smul, e.symm_apply_apply]
  dsimp only [y₀]
  rw [smul_smul, smul_smul, show K * 2 * (2 * K)⁻¹ = (1 : ℝ) by field_simp [hK.ne'], one_smul]

end Erdos269Proof

end

/- Inlined local module SourceStageProspectiveTube. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! All admissible future comparison tubes use the same physical pure lattice. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

structure SourceStageProspectiveTube (Γ : Submodule ℤ E)
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) where
  center : E
  T : ℝ
  P : ℝ
  Tpos : 0 < T
  Ppos : 0 < P
  bases : Finset Γ
  physical : ∀ x : Γ, x ∈ bases ↔ (x : E) ∈ sourceChamberPhysicalTube time direction hdir center T P
  ε : ℝ
  εpos : 0 < ε
  basis : Module.Basis
    (Fin (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)))) ℝ
      (WithLp 2 (ℝ × time.toLinearMap.ker))
  basisSpan : Submodule.span ℤ (Set.range basis) =
    ZLattice.comap ℝ Γ (meshNormalizedCoordinates time direction hdir Tpos.ne' Ppos.ne').symm.toLinearMap
  basisShort : ∀ j, ‖basis j‖ ≤ ε

namespace SourceStageProspectiveTube

variable {Γ : Submodule ℤ E} {time : E →L[ℝ] ℝ} {direction : E} {hdir : time direction = 1}
  (v : SourceStageProspectiveTube Γ time direction hdir)

noncomputable def coordinates : E ≃L[ℝ] WithLp 2 (ℝ × time.toLinearMap.ker) :=
  meshNormalizedCoordinates time direction hdir v.Tpos.ne' v.Ppos.ne'

def unitBody (time : E →L[ℝ] ℝ) : Set (WithLp 2 (ℝ × time.toLinearMap.ker)) :=
  meshTimePhaseBody (Metric.closedBall 0 1)

noncomputable def nominalPopulation [DiscreteTopology Γ] [IsZLattice ℝ Γ] : ℝ :=
  volume.real (v.coordinates.symm '' unitBody time) / ZLattice.covolume Γ

theorem mem_normalized (x : Γ) (hx : x ∈ v.bases) :
    v.coordinates (x : E) ∈ v.coordinates v.center +ᵥ unitBody time := by
  have h := (sourceChamber_actual_tube_coordinates time direction hdir v.center
    (T := v.T) (W := v.P) v.Tpos v.Ppos (x : E)).mpr ((v.physical x).mp hx)
  simpa only [coordinates, unitBody, div_self v.Tpos.ne', div_self v.Ppos.ne',
    sourceChamber_scaled_body_unit] using h

theorem difference_cover {T₀ P₀ K : ℝ} (hK : 0 < K) (hT : T₀ ≤ 2 * K * v.T)
    (hP : P₀ ≤ 2 * K * v.P) (x : E)
    (hx : x ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀) :
    ∃ y ∈ v.coordinates.symm '' ((2 : ℝ) • unitBody time), x = K • y :=
  sourceStage_physical_difference_cover time direction hdir v.Tpos v.Ppos hK hT hP x hx

end SourceStageProspectiveTube

theorem sourceStage_prospective_tube_from_mesh (Γ : Submodule ℤ E)
    [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (center : E) {T P ε : ℝ} (hT : 0 < T) (hP : 0 < P) (hε : 0 < ε)
    (basis : Module.Basis
      (Fin (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)))) ℝ
        (WithLp 2 (ℝ × time.toLinearMap.ker)))
    (hspan : Submodule.span ℤ (Set.range basis) =
      ZLattice.comap ℝ Γ (meshNormalizedCoordinates time direction hdir hT.ne' hP.ne').symm.toLinearMap)
    (hshort : ∀ j, ‖basis j‖ ≤ ε)
    (hsmall : (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * ε ≤ 1) :
    ∃ v : SourceStageProspectiveTube Γ time direction hdir,
      v.center = center ∧ v.T = T ∧ v.P = P ∧ v.ε = ε := by
  let e := meshNormalizedCoordinates time direction hdir hT.ne' hP.ne'
  let B := SourceStageProspectiveTube.unitBody time
  obtain ⟨hconv, hball, _, hbounded, hmeas⟩ :=
    sourceStage_timePhaseBody_closedBall_geometry (F := time.toLinearMap.ker)
  obtain ⟨bases, hbases, _, _⟩ := physical_lattice_translated_mesh
    Γ e.symm basis hspan hε hshort hconv hball hbounded hmeas (e center) hsmall
  refine ⟨⟨center, T, P, hT, hP, bases, ?_, ε, hε, basis, hspan, hshort⟩, rfl, rfl, rfl, rfl⟩
  intro x
  rw [hbases]
  have hcoord := sourceChamber_actual_tube_coordinates time direction hdir center
    (T := T) (W := P) hT hP (x : E)
  have hbody : e (x : E) ∈ e center +ᵥ B ↔
      (x : E) ∈ sourceChamberPhysicalTube time direction hdir center T P := by
    simpa only [e, B, SourceStageProspectiveTube.unitBody, div_self hT.ne', div_self hP.ne',
      sourceChamber_scaled_body_unit] using hcoord
  rw [← hbody]
  constructor
  · rintro ⟨y, hy, heq⟩
    simpa only [B, SourceStageProspectiveTube.unitBody, ← heq, e.apply_symm_apply] using hy
  · intro hx
    exact ⟨e (x : E), hx, e.symm_apply_apply _⟩

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingFinalTube. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The prospective source tube and the forcing window use the same finite lattice sample. -/

namespace Erdos269Proof

open scoped Pointwise

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {Γ : Submodule ℤ E} {t : E →L[ℝ] ℝ} {u : E} {hu : t u = 1}

theorem SourceStageProspectiveTube.nominal_eq_tube_population
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] (tube : SourceStageProspectiveTube Γ t u hu) :
    tube.nominalPopulation = sourceChamberTubePopulation Γ t u hu tube.center tube.T tube.P := by
  have hmem (x : E) : tube.coordinates x ∈ SourceStageProspectiveTube.unitBody t ↔
      x ∈ sourceChamberPhysicalTube t u hu 0 tube.T tube.P := by
    simpa only [SourceStageProspectiveTube.coordinates, SourceStageProspectiveTube.unitBody,
      map_zero, zero_vadd, div_self tube.Tpos.ne', div_self tube.Ppos.ne',
      sourceChamber_scaled_body_unit] using
      (sourceChamber_actual_tube_coordinates t u hu 0 (T := tube.T) (W := tube.P)
        tube.Tpos tube.Ppos x)
  have hbody : tube.coordinates.symm '' SourceStageProspectiveTube.unitBody t =
      sourceChamberPhysicalTube t u hu 0 tube.T tube.P := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply (hmem _).mp
      rwa [tube.coordinates.apply_symm_apply]
    · intro hx
      exact ⟨tube.coordinates x, (hmem x).mpr hx, tube.coordinates.symm_apply_apply x⟩
  unfold SourceStageProspectiveTube.nominalPopulation
  rw [hbody]
  change sourceChamberTubePopulation Γ t u hu 0 tube.T tube.P = _
  simpa only [div_self tube.Tpos.ne', div_self tube.Ppos.ne', one_pow, mul_one, one_mul] using
    sourceChamber_tube_population_transfer Γ t u hu 0 tube.center tube.Tpos tube.Ppos tube.Tpos tube.Ppos

theorem SourceStageProspectiveTube.mem_of_final_forcing_window
    (tube : SourceStageProspectiveTube Γ t u hu) {T b : ℝ} {center : t.toLinearMap.ker}
    (htime : t tube.center = 3 * T / 4) (hT : tube.T = T / 4)
    (hphase : b + ‖center - sourceChamberPhaseCoordinate t u hu tube.center‖ ≤ tube.P)
    {x : Γ} (hx : t (x : E) ∈ Set.Icc (T / 2) T)
    (hy : sourceChamberPhaseCoordinate t u hu (x : E) ∈ Metric.closedBall center b) :
    x ∈ tube.bases := by
  apply (tube.physical x).mpr
  refine ⟨?_, ?_⟩
  · rw [map_sub, htime, hT, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rw [map_sub]
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    rw [show sourceChamberPhaseCoordinate t u hu (x : E) - sourceChamberPhaseCoordinate t u hu tube.center =
      (sourceChamberPhaseCoordinate t u hu (x : E) - center) +
        (center - sourceChamberPhaseCoordinate t u hu tube.center) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hy le_rfl).trans hphase)

theorem SourceStageProspectiveTube.selected_corners_mem
    {Profile : Type*} (tube : SourceStageProspectiveTube Γ t u hu) (bad : Finset Γ)
    (profile : Γ → Profile) (times : Set ℝ) (center : t.toLinearMap.ker)
    (curvature : ℝ → t.toLinearMap.ker → ℝ) {T T₀ t₀ b ρ m q : ℝ} {x : Fin 4 → Γ}
    (htime : t tube.center = 3 * T / 4) (hT : tube.T = T / 4)
    (hphase : b + ‖center - sourceChamberPhaseCoordinate t u hu tube.center‖ ≤ tube.P)
    (h : ForcingSelectedCorners t u hu bad profile times center curvature T T₀ t₀ b ρ m q x) :
    ∀ j, x j ∈ tube.bases ∧ x j ∉ bad :=
  fun j => ⟨tube.mem_of_final_forcing_window htime hT hphase (h.window_mem j) (h.phase_mem j),
    h.outside_bad j⟩

end

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}

theorem prospective_forcing_tube (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    {a C γ : ℝ} (mesh : frame.ForcingMesh a C γ) (center : integerColumnSpace frame.columns)
    {T P : ℝ} (hT : (X ^ τ) ^ (1 - 4 * a) ≤ T) (hP : (X ^ τ) ^ (-C * a) ≤ P) (hPT : P ≤ T) :
    ∃ tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed,
      tube.center = center ∧ tube.T = T ∧ tube.P = P ∧
      tube.nominalPopulation = T * P ^ frame.phaseRank / frame.timePhaseCovolume := by
  obtain ⟨hT₀, hP₀, ε, hε, hsmall, basis, hspan, hshort⟩ := mesh.mesh T P hT hP hPT
  let e := meshNormalizedCoordinates frame.time frame.speed frame.reference_time_speed hT₀.ne' hP₀.ne'
  have hd := e.toLinearEquiv.finrank_eq.symm
  obtain ⟨tube, hcenter, ht, hp, _⟩ := sourceStage_prospective_tube_from_mesh
    frame.lattice frame.time frame.speed frame.reference_time_speed center
    hT₀ hP₀ hε basis hspan hshort (by rw [hd]; exact hsmall.trans (by norm_num))
  refine ⟨tube, hcenter, ht, hp, ?_⟩
  rw [tube.nominal_eq_tube_population, hcenter, ht, hp]
  exact frame.forcing_tube_population center hT₀ hP₀

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module SlabVolume. -/
section


/-! Explicit volume loss for an affine slab in product coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem real_affine_slab_volume {a δ : ℝ} (ha : a ≠ 0) (hδ : 0 ≤ δ) (b : ℝ) :
    volume {t : ℝ | |a * t + b| ≤ δ} = ENNReal.ofReal (2 * δ / |a|) := by
  have hset : {t : ℝ | |a * t + b| ≤ δ} =
      (fun t : ℝ => a * t) ⁻¹' ((fun t : ℝ => t + b) ⁻¹' Set.Icc (-δ) δ) := by
    ext t
    change |a * t + b| ≤ δ ↔ -δ ≤ a * t + b ∧ a * t + b ≤ δ
    exact abs_le
  rw [hset, Real.volume_preimage_mul_left ha, measure_preimage_add_right,
    Real.volume_Icc, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [abs_inv]
  ring

theorem product_affine_slab_volume {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (linear : E →L[ℝ] ℝ) {a R δ : ℝ} (ha : a ≠ 0)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (intercept : ℝ) :
    (volume.prod volume).real
        {p : E × ℝ | ‖p.1‖ ≤ R ∧ |a * p.2 + linear p.1 - intercept| ≤ δ} ≤
      (2 * R) ^ Module.finrank ℝ E * (2 * δ / |a|) := by
  let S : Set (E × ℝ) :=
    {p | ‖p.1‖ ≤ R ∧ |a * p.2 + linear p.1 - intercept| ≤ δ}
  let T : Set E := Metric.closedBall 0 R
  have hS : MeasurableSet S := by
    change MeasurableSet ({p : E × ℝ | ‖p.1‖ ≤ R} ∩
      {p : E × ℝ | |a * p.2 + linear p.1 - intercept| ≤ δ})
    apply MeasurableSet.inter
    · exact measurableSet_le (show Measurable (fun p : E × ℝ => ‖p.1‖) by fun_prop)
        measurable_const
    · exact measurableSet_le
        (show Measurable (fun p : E × ℝ => |a * p.2 + linear p.1 - intercept|) by fun_prop)
        measurable_const
  have hT : MeasurableSet T := Metric.isClosed_closedBall.measurableSet
  have hTfinite : volume T ≠ ∞ := isCompact_closedBall (0 : E) R |>.measure_lt_top.ne
  have hfiber (x : E) (hx : x ∈ T) :
      volume (Prod.mk x ⁻¹' S) = ENNReal.ofReal (2 * δ / |a|) := by
    have hxR : ‖x‖ ≤ R := by
      simpa only [T, Metric.mem_closedBall, dist_zero_right] using hx
    change volume {t : ℝ | ‖x‖ ≤ R ∧ |a * t + linear x - intercept| ≤ δ} = _
    simpa only [hxR, true_and, sub_eq_add_neg, add_assoc] using
      real_affine_slab_volume ha hδ (linear x - intercept)
  have hbound := product_fiber_volume_real_bound volume volume hS hT hTfinite
    (fun p hp => by simpa only [T, Metric.mem_closedBall, dist_zero_right] using hp.1)
    (show 0 ≤ 2 * δ / |a| by positivity)
    (fun x hx => (hfiber x hx).le)
  have hball := small_ball_volume_bound (0 : E) hR
  have hreal : volume.real T ≤ (2 * R) ^ Module.finrank ℝ E := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hball
    have hp : 0 ≤ (2 * R) ^ Module.finrank ℝ E := pow_nonneg (by positivity) _
    simpa only [T, measureReal_def, ENNReal.toReal_ofReal hp] using h
  exact hbound.trans (mul_le_mul_of_nonneg_right hreal (by positivity))

end Erdos269Proof

end

/- Inlined local module CubeSlab. -/
section


/-! Uniform affine-slab volume on a cube, by integrating one nonzero coefficient. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

theorem cube_affine_slab_volume {n : ℕ} (coefficients : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hj : coefficients j ≠ 0) {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) (intercept : ℝ) :
    volume.real {x : Fin (n + 1) → ℝ |
      (∀ i, |x i| ≤ R) ∧ |(∑ i, coefficients i * x i) - intercept| ≤ δ} ≤
      (2 * R) ^ n * (2 * δ / |coefficients j|) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  let S : Set (Fin (n + 1) → ℝ) := {x |
    (∀ i, |x i| ≤ R) ∧ |(∑ i, coefficients i * x i) - intercept| ≤ δ}
  let T : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (-R) R)
  let U : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ T ∧
    |coefficients j * p.2 + (∑ i, coefficients (j.succAbove i) * p.1 i) - intercept| ≤ δ}
  have hT : MeasurableSet T := MeasurableSet.pi Set.countable_univ
    (fun _ _ => measurableSet_Icc)
  have hU : MeasurableSet U := by
    exact (hT.preimage measurable_fst).inter
      (measurableSet_le
        (show Measurable (fun p : (Fin n → ℝ) × ℝ =>
          |coefficients j * p.2 + (∑ i, coefficients (j.succAbove i) * p.1 i) - intercept|)
          by fun_prop) measurable_const)
  have hsub : S ⊆ (fun x => ((e x).2, (e x).1)) ⁻¹' U := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change ∀ i ∈ Set.univ, (e x).2 i ∈ Set.Icc (-R) R
      intro i _
      exact abs_le.mp (hx.1 (j.succAbove i))
    · have hsum := j.sum_univ_succAbove (fun i => coefficients i * x i)
      change |coefficients j * x j +
        (∑ i, coefficients (j.succAbove i) * x (j.succAbove i)) - intercept| ≤ δ
      rw [← hsum]
      exact hx.2
  have hpreserve : MeasurePreserving (fun x => ((e x).2, (e x).1)) volume
      ((volume : Measure (Fin n → ℝ)).prod volume) :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove _ j)
  have hTvolume : volume T = ENNReal.ofReal ((2 * R) ^ n) := by
    rw [volume_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) n).symm
  have hTfinite : volume T ≠ ∞ := by rw [hTvolume]; exact ENNReal.ofReal_ne_top
  have hfiber (x : Fin n → ℝ) (hx : x ∈ T) :
      volume (Prod.mk x ⁻¹' U) ≤ ENNReal.ofReal (2 * δ / |coefficients j|) := by
    change volume {t : ℝ | x ∈ T ∧
      |coefficients j * t + (∑ i, coefficients (j.succAbove i) * x i) - intercept| ≤ δ} ≤ _
    simpa only [hx, true_and, sub_eq_add_neg, add_assoc] using
      (real_affine_slab_volume hj hδ
        ((∑ i, coefficients (j.succAbove i) * x i) - intercept)).le
  have hUbound := product_fiber_volume_bound volume volume hU hT
    (fun _ h => h.1) hfiber
  have hbound : volume S ≤ ENNReal.ofReal
      ((2 * R) ^ n * (2 * δ / |coefficients j|)) := by
    calc
      volume S ≤ volume ((fun x => ((e x).2, (e x).1)) ⁻¹' U) := measure_mono hsub
      _ = (volume.prod volume) U := hpreserve.measure_preimage hU.nullMeasurableSet
      _ ≤ volume T * ENNReal.ofReal (2 * δ / |coefficients j|) := hUbound
      _ = _ := by rw [hTvolume, ← ENNReal.ofReal_mul (by positivity)]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hnonneg : 0 ≤ (2 * R) ^ n * (2 * δ / |coefficients j|) := by positivity
  simpa only [S, measureReal_def, ENNReal.toReal_ofReal hnonneg] using h

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberSlab. -/
section



/-! Affine chamber slab counts in normalized lattice coordinates. -/

open MeasureTheory
open scoped Pointwise ENNReal BigOperators

namespace Erdos269Proof

theorem translated_normalized_cube_slab_volume {n : ℕ}
    (coefficients : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : coefficients j ≠ 0)
    (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hf : ∀ x, f x = ∑ i, coefficients i * x i)
    (c : Fin (n + 1) → ℝ) (z : ℝ) {R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) :
    volume.real ((c +ᵥ (R • Metric.closedBall (0 : Fin (n + 1) → ℝ) 1)) ∩
      {x | |f x - z| ≤ w}) ≤ (2 * R) ^ n * (2 * w / |coefficients j|) := by
  let S : Set (Fin (n + 1) → ℝ) :=
    {x | (∀ i, |x i| ≤ R) ∧ |(∑ i, coefficients i * x i) - (z - f c)| ≤ w}
  let T := (c +ᵥ (R • Metric.closedBall (0 : Fin (n + 1) → ℝ) 1)) ∩
      {x | |f x - z| ≤ w}
  have hsub : T ⊆ c +ᵥ S := by
    intro x hx
    obtain ⟨⟨y, ⟨v, hv, rfl⟩, rfl⟩, hx⟩ := hx
    refine ⟨R • v, ⟨?_, ?_⟩, rfl⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hv
      intro i
      change |R * v i| ≤ R
      rw [abs_mul, abs_of_nonneg hR]
      have hi : |v i| ≤ 1 := by simpa only [Real.norm_eq_abs] using hv i
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hi hR
    · change |f (c + R • v) - z| ≤ w at hx
      rw [map_add] at hx
      rw [← hf]
      rwa [show f (R • v) - (z - f c) = f c + f (R • v) - z by ring]
  have hSbounded : Bornology.IsBounded S := by
    apply (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := R)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa only [Real.norm_eq_abs] using hx.1 i
  have hmeasure : volume T ≤ volume S := (measure_mono hsub).trans_eq (measure_vadd _ _ _)
  have hreal : volume.real T ≤ volume.real S := ENNReal.toReal_mono hSbounded.measure_lt_top.ne hmeasure
  exact hreal.trans (cube_affine_slab_volume coefficients j hj hR hw (z - f c))

theorem normalized_cube_lattice_slab_count {ι : Type*} {n : ℕ} [Fintype ι]
    (basis : Module.Basis ι ℝ (Fin (n + 1) → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    (coefficients : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : coefficients j ≠ 0)
    (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hf : ∀ x, f x = ∑ i, coefficients i * x i)
    (c : Fin (n + 1) → ℝ) (z : ℝ) {w : ℝ} (hw : 0 ≤ w)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ points, (x : Fin (n + 1) → ℝ) ∈
      c +ᵥ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1)
    (hslab : ∀ x ∈ points, |f (x : Fin (n + 1) → ℝ) - z| ≤ w) :
    let η := (Fintype.card ι : ℝ) * δ
    (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) ≤
      (2 * (1 + η)) ^ n * (2 * (w + ‖f‖ * η) / |coefficients j|) := by
  let η := (Fintype.card ι : ℝ) * δ
  have hη : 0 ≤ η := by positivity
  have hpack := translated_basis_lattice_slab_count basis hδ hshort (convex_closedBall _ _)
    Set.Subset.rfl Metric.isBounded_closedBall c f z w points hpoints hslab
  exact hpack.trans (translated_normalized_cube_slab_volume coefficients j hj f hf c z
    (show 0 ≤ 1 + η by positivity) (show 0 ≤ w + ‖f‖ * η by positivity))

theorem sourceChamber_cube_linear_norm {n : ℕ} (coefficients : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) (hmax : ∀ i, |coefficients i| ≤ |coefficients j|)
    (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hf : ∀ x, f x = ∑ i, coefficients i * x i) :
    ‖f‖ ≤ ((n : ℝ) + 1) * |coefficients j| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Real.norm_eq_abs, hf]
  calc
    _ ≤ ∑ i, |coefficients i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (n + 1), |coefficients j| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hxi : |x i| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
      exact mul_le_mul (hmax i) hxi (abs_nonneg _) (abs_nonneg _)
    _ = ((n : ℝ) + 1) * |coefficients j| * ‖x‖ := by simp [Nat.cast_succ, mul_assoc]

theorem normalized_cube_lattice_slab_count_of_ratio {ι : Type*} {n : ℕ} [Fintype ι]
    (basis : Module.Basis ι ℝ (Fin (n + 1) → ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    (coefficients : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hj : coefficients j ≠ 0)
    (hmax : ∀ i, |coefficients i| ≤ |coefficients j|)
    (f : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (hf : ∀ x, f x = ∑ i, coefficients i * x i)
    (c : Fin (n + 1) → ℝ) (z : ℝ) {w ratio : ℝ} (hw : 0 ≤ w) (hratio : w / |coefficients j| ≤ ratio)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ points, (x : Fin (n + 1) → ℝ) ∈
      c +ᵥ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1)
    (hslab : ∀ x ∈ points, |f (x : Fin (n + 1) → ℝ) - z| ≤ w) :
    let η := (Fintype.card ι : ℝ) * δ
    (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) ≤
      (2 * (1 + η)) ^ n * (2 * (ratio + ((n : ℝ) + 1) * η)) := by
  let η := (Fintype.card ι : ℝ) * δ
  have hη : 0 ≤ η := by positivity
  have hnorm := sourceChamber_cube_linear_norm coefficients j hmax f hf
  have hp : 0 < |coefficients j| := abs_pos.mpr hj
  refine (normalized_cube_lattice_slab_count basis hδ hshort coefficients j hj f hf c z hw
    points hpoints hslab).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnorm' : ‖f‖ * η / |coefficients j| ≤ ((n : ℝ) + 1) * η := by
    apply (div_le_iff₀ hp).mpr
    have ht := mul_le_mul_of_nonneg_right hnorm hη
    convert ht using 1 <;> ring
  rw [mul_div_assoc, add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add hratio hnorm') (by norm_num)

theorem sourceChamber_coordinate_width_ratio {w amplitude a C K : ℝ}
    (hamp : 0 < amplitude) (ha : 0 < |a|) (hK : 0 < K)
    (hw : w / amplitude ≤ 1 / (32 * K)) (hcomparison : amplitude ≤ C * |a|) :
    w / |a| ≤ C / (32 * K) := by
  have hK' : 0 < 32 * K := by positivity
  apply (div_le_iff₀ ha).mpr
  calc
    w ≤ (1 / (32 * K)) * amplitude := (div_le_iff₀ hamp).mp hw
    _ ≤ (1 / (32 * K)) * (C * |a|) := mul_le_mul_of_nonneg_left hcomparison (by positivity)
    _ = (C / (32 * K)) * |a| := by field_simp [hK'.ne']

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberHilbertSlab. -/
section



/-! The slab-volume estimate in orthonormal coordinates of the spectral mesh. -/

open MeasureTheory
open scoped Pointwise BigOperators ENNReal

namespace Erdos269Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem chamber_ortho_linear_value {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (f : E →L[ℝ] ℝ) (x : E) : f x = ∑ i, f (b i) * b.repr x i := by
  calc
    f x = f (∑ i, b.repr x i • b i) := congrArg f (b.sum_repr x).symm
    _ = _ := by simp [map_sum, smul_eq_mul, mul_comm]

theorem chamber_orthonormal_slab_volume {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (f : E →L[ℝ] ℝ) (j : Fin (n + 1)) (hj : f (b j) ≠ 0)
    {R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (z : ℝ) :
    volume.real {x : E | ‖x‖ ≤ R ∧ |f x - z| ≤ w} ≤
      (2 * R) ^ n * (2 * w / |f (b j)|) := by
  let coordinates (x : E) : Fin (n + 1) → ℝ := WithLp.ofLp (b.repr x)
  let S : Set (Fin (n + 1) → ℝ) :=
    {x | (∀ i, |x i| ≤ R) ∧ |(∑ i, f (b i) * x i) - z| ≤ w}
  have hS : MeasurableSet S := by
    change MeasurableSet ({x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ R} ∩
      {x : Fin (n + 1) → ℝ | |(∑ i, f (b i) * x i) - z| ≤ w})
    apply MeasurableSet.inter
    · rw [show {x : Fin (n + 1) → ℝ | ∀ i, |x i| ≤ R} = ⋂ i, {x | |x i| ≤ R} by ext x; simp]
      exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) measurable_const)
    · exact measurableSet_le (by fun_prop) measurable_const
  have hSbounded : Bornology.IsBounded S := by
    apply (Metric.isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := R)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
    intro i
    simpa only [Real.norm_eq_abs] using hx.1 i
  have hpres : MeasurePreserving coordinates :=
    (PiLp.volume_preserving_ofLp (Fin (n + 1))).comp b.repr.measurePreserving
  have hsub : {x : E | ‖x‖ ≤ R ∧ |f x - z| ≤ w} ⊆ coordinates ⁻¹' S := by
    rintro x ⟨hx, hz⟩
    refine ⟨fun i => ?_, ?_⟩
    · have hc := PiLp.norm_apply_le (b.repr x) i
      rw [b.repr.norm_map] at hc
      simpa only [Real.norm_eq_abs] using hc.trans hx
    · change |(∑ i, f (b i) * b.repr x i) - z| ≤ w
      rwa [← chamber_ortho_linear_value b f x]
  have hmeasure : volume {x : E | ‖x‖ ≤ R ∧ |f x - z| ≤ w} ≤ volume S :=
    (measure_mono hsub).trans_eq (hpres.measure_preimage hS.nullMeasurableSet)
  exact (ENNReal.toReal_mono hSbounded.measure_lt_top.ne hmeasure).trans
    (cube_affine_slab_volume (fun i => f (b i)) j hj hR hw z)

private theorem chamber_ortho_max_coefficient {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (f : E →L[ℝ] ℝ) (hf : 0 < ‖f‖) :
    ∃ j : Fin (n + 1), 0 < |f (b j)| ∧ ‖f‖ ≤ ((n : ℝ) + 1) * |f (b j)| := by
  obtain ⟨j, _, hj⟩ := (Finset.univ : Finset (Fin (n + 1))).exists_max_image
    (fun i => |f (b i)|) ⟨0, Finset.mem_univ _⟩
  have hupper : ‖f‖ ≤ ((n : ℝ) + 1) * |f (b j)| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [Real.norm_eq_abs, chamber_ortho_linear_value b f x]
    calc
      _ ≤ ∑ i, |f (b i) * b.repr x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), |f (b j)| * ‖x‖ := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have hx := PiLp.norm_apply_le (b.repr x) i
        rw [b.repr.norm_map, Real.norm_eq_abs] at hx
        exact mul_le_mul (hj i hi) hx (abs_nonneg _) (abs_nonneg _)
      _ = ((n : ℝ) + 1) * |f (b j)| * ‖x‖ := by simp [Nat.cast_succ, mul_assoc]
  refine ⟨j, ?_, hupper⟩
  by_contra h
  have hz : |f (b j)| = 0 := le_antisymm (le_of_not_gt h) (abs_nonneg _)
  rw [hz, mul_zero] at hupper
  exact (not_le_of_gt hf) hupper

theorem chamber_hilbert_mesh_slab_count {ι : Type*} [Fintype ι] {n : ℕ}
    (orthonormal : OrthonormalBasis (Fin (n + 1)) ℝ E)
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    {B : Set E} (hconv : Convex ℝ B) (hB : Metric.closedBall 0 1 ⊆ B)
    {R : ℝ} (hR : 0 ≤ R) (hBound : ∀ x ∈ B, ‖x‖ ≤ R) (c : E)
    (f : E →L[ℝ] ℝ) (hf : 0 < ‖f‖) (z : ℝ) {w ratio : ℝ} (hw : 0 ≤ w)
    (hratio : w / ‖f‖ ≤ ratio)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ points, (x : E) ∈ c +ᵥ B)
    (hslab : ∀ x ∈ points, |f (x : E) - z| ≤ w) :
    let η := (Fintype.card ι : ℝ) * δ
    (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) ≤
      (2 * ((1 + η) * R)) ^ n * (2 * (((n : ℝ) + 1) * (ratio + η))) := by
  let η := (Fintype.card ι : ℝ) * δ
  let S : Set E := {x | ‖x‖ ≤ (1 + η) * R ∧ |f x - (z - f c)| ≤ w + ‖f‖ * η}
  have hη : 0 ≤ η := by positivity
  have hbounded : Bornology.IsBounded B := Metric.isBounded_closedBall.subset
    (fun x hx => mem_closedBall_zero_iff.mpr (hBound x hx))
  have hpack := translated_basis_lattice_slab_count basis hδ hshort hconv hB hbounded
    c f z w points hpoints hslab
  have hsub : ((c +ᵥ ((1 + η) • B)) ∩ {x : E | |f x - z| ≤ w + ‖f‖ * η}) ⊆ c +ᵥ S := by
    intro x hx
    obtain ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hx⟩ := hx
    refine ⟨(1 + η) • y, ⟨?_, ?_⟩, rfl⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + η)]
      exact mul_le_mul_of_nonneg_left (hBound y hy) (by positivity)
    · change |f (c + (1 + η) • y) - z| ≤ w + ‖f‖ * η at hx
      rw [map_add] at hx
      rwa [show f ((1 + η) • y) - (z - f c) = f c + f ((1 + η) • y) - z by ring]
  have hSbounded : Bornology.IsBounded S := Metric.isBounded_closedBall.subset
    (fun x hx => mem_closedBall_zero_iff.mpr hx.1)
  have hmeasure := (measure_mono (μ := volume) hsub).trans_eq (measure_vadd _ _ _)
  have hupper := ENNReal.toReal_mono hSbounded.measure_lt_top.ne hmeasure
  obtain ⟨j, hj, hnorm⟩ := chamber_ortho_max_coefficient orthonormal f hf
  have hvol := chamber_orthonormal_slab_volume orthonormal f j (abs_pos.mp hj)
    (show 0 ≤ (1 + η) * R by positivity) (show 0 ≤ w + ‖f‖ * η by positivity) (z - f c)
  refine (hpack.trans (hupper.trans hvol)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hwr : w + ‖f‖ * η ≤ (ratio + η) * ‖f‖ := by
    have hw' := (div_le_iff₀ hf).mp hratio
    linarith
  have hr0 : 0 ≤ ratio := (div_nonneg hw hf.le).trans hratio
  apply (div_le_iff₀ hj).mpr
  exact hwr.trans (by
    have hmul := mul_le_mul_of_nonneg_left hnorm (add_nonneg hr0 hη)
    convert hmul using 1
    ring)

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberPhysicalCount. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Count deleted chamber labels in the physical reference-time lattice. -/

open MeasureTheory
open scoped Pointwise BigOperators

namespace Erdos269Proof

noncomputable def sourceChamberSlabConstant (d : ℕ) : ℝ :=
  (8 : ℝ) ^ d * ((d : ℝ) + 1) / sourceChamberUnitPhaseVolume d

theorem sourceChamberSlabConstant_pos (d : ℕ) : 0 < sourceChamberSlabConstant d :=
  div_pos (by positivity) (sourceChamberUnitPhaseVolume_pos d)

theorem sourceChamber_time_phase_finrank {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Module.finrank ℝ (WithLp 2 (ℝ × P)) = Module.finrank ℝ P + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × P)).finrank_eq, Module.finrank_prod, Module.finrank_self, add_comm]

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem sourceChamber_physical_deleted_count {ι : Type*} [Fintype ι]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c : E)
    (g : SourceChamberForm t.toLinearMap.ker) (amp : ℕ) (q : ℤ)
    {T W V K δ : ℝ} (hT : 0 < T) (hW : 0 < W) (hV : 1 ≤ V) (hK : 1 ≤ K)
    (hchoices : g.own ≠ 0 →
      (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T) ∧
      (g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W))
    (basis : Module.Basis ι ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)))
    (hb : Submodule.span ℤ (Set.range basis) =
      ZLattice.comap ℝ Γ (meshNormalizedCoordinates t u hu hT.ne' hW.ne').symm.toLinearMap)
    (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    (hη : (Fintype.card ι : ℝ) * δ ≤ 1)
    (points : Finset Γ) (htube : ∀ x ∈ points, (x : E) ∈ sourceChamberPhysicalTube t u hu c T W)
    (hbad : ∀ x ∈ points, ¬ g.clear T W V amp (t x) (sourceChamberPhaseCoordinate t u hu x) q) :
    let d := Module.finrank ℝ t.toLinearMap.ker
    let η := (Fintype.card ι : ℝ) * δ
    (points.card : ℝ) ≤ sourceChamberSlabConstant d * (1 / (32 * K) + η) *
      sourceChamberTubePopulation Γ t u hu c T W := by
  classical
  let P := t.toLinearMap.ker
  let e := meshNormalizedCoordinates t u hu hT.ne' hW.ne'
  let d := Module.finrank ℝ P
  let η := (Fintype.card ι : ℝ) * δ
  let normLattice := Submodule.span ℤ (Set.range basis)
  let f := sourceChamberNormalizedForm g T W
  let B := meshTimePhaseBody (Metric.closedBall (0 : P) 1)
  have hη₀ : 0 ≤ η := by positivity
  have hpop : sourceChamberTubePopulation Γ t u hu c T W =
      (2 * sourceChamberUnitPhaseVolume d) / ZLattice.covolume normLattice := by
    have h := sourceChamber_tube_population_in_coordinates Γ t u hu c hT hW hT hW
    dsimp only at h
    rw [← hb] at h
    simpa only [div_self hT.ne', div_self hW.ne', one_pow, mul_one] using h
  change (points.card : ℝ) ≤ sourceChamberSlabConstant d * (1 / (32 * K) + η) * _
  rw [hpop, ← mul_div_assoc]
  apply (le_div_iff₀ (ZLattice.covolume_pos normLattice volume)).mpr
  by_cases hne : points.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hfacts (z : Γ) (hz : z ∈ points) : g.own ≠ 0 ∧
        ¬ (g.timeAmplitude T ≤ |g.own| / 32 ∧ g.phaseAmplitude W ≤ |g.own| / 32) ∧
        |g.horizontal (t z) (sourceChamberPhaseCoordinate t u hu z) + g.scale * ((amp : ℝ) * (q : ℝ))|
          ≤ 2 * |g.own| * V := by
      simpa only [SourceChamberForm.clear, not_imp, not_or, not_lt] using hbad z hz
    obtain ⟨hβ, hlarge, _⟩ := hfacts x hx
    obtain ⟨hamp_pos, hratio⟩ := sourceChamber_nonsmall_has_thin_slab g hV hK hβ
      (hchoices hβ).1 (hchoices hβ).2 hlarge
    have hfnorm : max (g.timeAmplitude T) (g.phaseAmplitude W) ≤ ‖f‖ :=
      sourceChamberNormalizedForm_amplitude g hT.le hW.le
    have hfpos : 0 < ‖f‖ := hamp_pos.trans_le hfnorm
    have hw : 0 ≤ 2 * |g.own| * V := by positivity
    have hratio' : 2 * |g.own| * V / ‖f‖ ≤ 1 / (32 * K) :=
      (div_le_div_of_nonneg_left hw hamp_pos hfnorm).trans hratio
    let embed : Γ ↪ normLattice :=
      ⟨fun z => ⟨e z, by
        change e (z : E) ∈ Submodule.span ℤ (Set.range basis)
        rw [hb]
        change e.symm (e (z : E)) ∈ Γ
        rw [e.symm_apply_apply]
        exact z.property⟩,
        fun z w heq => Subtype.ext (e.injective (congrArg (fun y : normLattice => (y : WithLp 2 (ℝ × P))) heq))⟩
    let pts := points.map embed
    have hpts : ∀ z ∈ pts, (z : WithLp 2 (ℝ × P)) ∈ e c +ᵥ B := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      change e (y : E) ∈ e c +ᵥ B
      have h := (sourceChamber_actual_tube_coordinates t u hu c hT hW (y : E)).mpr (htube y hy)
      simpa only [e, B, div_self hT.ne', div_self hW.ne', sourceChamber_scaled_body_unit] using h
    let center := -(g.scale * ((amp : ℝ) * (q : ℝ)))
    have hslab : ∀ z ∈ pts, |f (z : WithLp 2 (ℝ × P)) - center| ≤ 2 * |g.own| * V := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
      change |sourceChamberNormalizedForm g T W (meshNormalizedCoordinates t u hu hT.ne' hW.ne' (y : E))
        - center| ≤ _
      dsimp only [center]
      rw [sourceChamber_mesh_form_actual t u hu g hT hW, sub_neg_eq_add]
      exact (hfacts y hy).2.2
    let ob := (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × P))).reindex
      (finCongr (sourceChamber_time_phase_finrank (P := P)))
    have hcount := chamber_hilbert_mesh_slab_count ob basis hδ hshort
      (meshTimePhaseBody_convex (convex_closedBall _ _))
      (closedBall_subset_meshTimePhaseBody Set.Subset.rfl)
      (show (0 : ℝ) ≤ 2 by norm_num) (fun _ hz => chamber_time_phase_unit_body_norm hz)
      (e c) f hfpos center hw hratio' pts hpts hslab
    change (pts.card : ℝ) * ZLattice.covolume normLattice ≤
      (2 * ((1 + η) * 2)) ^ d * (2 * (((d : ℝ) + 1) * (1 / (32 * K) + η))) at hcount
    dsimp only [pts] at hcount
    rw [Finset.card_map] at hcount
    refine hcount.trans ?_
    have hpower : (2 * ((1 + η) * 2)) ^ d ≤ (8 : ℝ) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    calc
      _ ≤ (8 : ℝ) ^ d * (2 * (((d : ℝ) + 1) * (1 / (32 * K) + η))) :=
        mul_le_mul_of_nonneg_right hpower (by positivity)
      _ = _ := by
        unfold sourceChamberSlabConstant
        field_simp [(sourceChamberUnitPhaseVolume_pos d).ne'] <;> ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (sourceChamberSlabConstant_pos d).le (by positivity))
      (mul_nonneg (by norm_num) (sourceChamberUnitPhaseVolume_pos d).le)

end Physical

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberBudget. -/
section



/-! The chamber radii, actual suffix loss, and total finite deletion budget. -/

open scoped BigOperators

namespace Erdos269Proof

theorem sourceChamber_ladder_exponent_limits (F : ℕ) {Y V M K c v m ξ : ℝ}
    (hY : 1 ≤ Y) (hV : 0 ≤ V) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hconst : (2048 : ℝ) ≤ Y ^ c) (hVexp : V ≤ Y ^ v) (hMexp : M ≤ Y ^ m)
    (hKexp : K ≤ Y ^ ξ) :
    (2048 * V * K) ^ F ≤ Y ^ ((c + v + ξ) * F) ∧
      (129 * M * V) ^ F ≤ Y ^ ((c + m + v) * F) := by
  have hp : 0 < Y := zero_lt_one.trans_le hY
  have h129 : (129 : ℝ) ≤ Y ^ c := (by norm_num : (129 : ℝ) ≤ 2048).trans hconst
  constructor
  · rw [Real.rpow_mul_natCast hp.le]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.rpow_add hp, Real.rpow_add hp]
    exact mul_le_mul (mul_le_mul hconst hVexp hV (by positivity)) hKexp hK (by positivity)
  · rw [Real.rpow_mul_natCast hp.le]
    apply pow_le_pow_left₀ (by positivity)
    rw [Real.rpow_add hp, Real.rpow_add hp]
    exact mul_le_mul (mul_le_mul h129 hMexp hM (by positivity)) hVexp hV (by positivity)

theorem sourceChamber_suffix_radius_bound {I : Type*} (suffix : Finset I)
    (factor budget : I → ℝ) {Y : ℝ} (hY : 0 < Y)
    (hnonneg : ∀ i ∈ suffix, 0 ≤ factor i)
    (hbound : ∀ i ∈ suffix, factor i ≤ Y ^ budget i) :
    (∏ i ∈ suffix, factor i) ≤ Y ^ (∑ i ∈ suffix, budget i) := by
  rw [Real.rpow_sum_of_pos hY]
  exact Finset.prod_le_prod₀ hnonneg hbound

theorem sourceChamber_volume_loss_bound (d : ℕ) {Y rt rp τ : ℝ} (hY : 1 ≤ Y)
    (hrp : 0 ≤ rp) (ht : rt ≤ Y ^ τ) (hp : rp ≤ Y ^ τ) :
    rt * rp ^ d ≤ Y ^ (((d : ℝ) + 1) * τ) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  calc
    _ ≤ Y ^ τ * (Y ^ τ) ^ d := mul_le_mul ht (pow_le_pow_left₀ hrp hp _) (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hYp.le, ← Real.rpow_add hYp]
      congr 1
      ring

theorem sourceChamber_mesh_error_budget {Y ξ a η C : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (hη : η ≤ C / Y ^ (2 * a)) (hξ : ξ ≤ 2 * a) :
    1 / (32 * Y ^ ξ) + η ≤ (1 + C) * Y ^ (-ξ) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hpow : 0 < Y ^ ξ := Real.rpow_pos_of_pos hYp _
  have h₁ : 1 / (32 * Y ^ ξ) ≤ Y ^ (-ξ) := by
    rw [Real.rpow_neg hYp.le, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one hpow (by linarith)
  have h₂ : η ≤ C * Y ^ (-ξ) := by
    calc
      _ ≤ C / Y ^ (2 * a) := hη
      _ ≤ C / Y ^ ξ := div_le_div_of_nonneg_left hC hpow
        (Real.rpow_le_rpow_of_exponent_le hY hξ)
      _ = _ := by rw [Real.rpow_neg hYp.le, div_eq_mul_inv]
  linarith

theorem sourceChamber_after_transfer_power (d : ℕ) {Y C N η ξ a τ labels labelCost saving : ℝ}
    (hY : 1 ≤ Y) (hC : 0 ≤ C) (hN : 0 ≤ N) (hη₀ : 0 ≤ η)
    (hη : η ≤ C / Y ^ (2 * a)) (hξ : ξ ≤ 2 * a) (hlabelCost : labels ≤ Y ^ labelCost)
    (hsaving : saving + ((d : ℝ) + 1) * τ + labelCost ≤ ξ) :
    labels * (1 / (32 * Y ^ ξ) + η) * Y ^ (((d : ℝ) + 1) * τ) * N ≤
      (1 + C) * Y ^ (-saving) * N := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hpow (u : ℝ) : 0 ≤ Y ^ u := Real.rpow_nonneg hYp.le _
  have herror := sourceChamber_mesh_error_budget hY hC hη hξ
  have hprod : labels * (1 / (32 * Y ^ ξ) + η) ≤ Y ^ labelCost * ((1 + C) * Y ^ (-ξ)) :=
    mul_le_mul hlabelCost herror (by positivity) (hpow _)
  apply mul_le_mul_of_nonneg_right _ hN
  calc
    _ ≤ (Y ^ labelCost * ((1 + C) * Y ^ (-ξ))) * Y ^ (((d : ℝ) + 1) * τ) :=
      mul_le_mul_of_nonneg_right hprod (hpow _)
    _ = (1 + C) * Y ^ (labelCost - ξ + ((d : ℝ) + 1) * τ) := by
      rw [show labelCost - ξ + ((d : ℝ) + 1) * τ = labelCost + (-ξ) + ((d : ℝ) + 1) * τ by ring,
        Real.rpow_add hYp, Real.rpow_add hYp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) (by positivity)

theorem sourceChamber_suffix_reserves_half_saving {d r : ℕ} {ξ τ labelCost : ℝ}
    (hξ : 0 < ξ) (hτ : 0 ≤ τ) (hr : 1 ≤ r) (hd : d + 1 ≤ r)
    (hτcap : τ ≤ ξ / (1000 * (r : ℝ))) (hlabel : labelCost ≤ ξ / 4) :
    ξ / 2 + ((d : ℝ) + 1) * τ + labelCost ≤ ξ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hd' : (d : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hd
  have hcost : ((d : ℝ) + 1) * τ ≤ ξ / 1000 := by
    refine (mul_le_mul_of_nonneg_right hd' hτ).trans ?_
    have hmul := (le_div_iff₀ (show 0 < 1000 * (r : ℝ) by positivity)).mp hτcap
    linarith
  linarith

theorem sourceChamber_union_count_real {I L : Type*} (roster : Finset I) (bad : I → Finset L)
    (bound : I → ℝ) (hbound : ∀ i ∈ roster, ((bad i).card : ℝ) ≤ bound i) :
    (((by classical exact roster.biUnion bad) : Finset L).card : ℝ) ≤ ∑ i ∈ roster, bound i := by
  classical
  calc
    _ ≤ ∑ i ∈ roster, ((bad i).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum hbound

theorem sourceChamber_total_deletions_power {I L : Type*} (stages : Finset I) (bad : I → Finset L)
    (coefficient : I → ℝ) {N Y saving : ℝ}
    (hstage : ∀ i ∈ stages, ((bad i).card : ℝ) ≤ coefficient i * Y ^ (-saving) * N) :
    (((by classical exact stages.biUnion bad) : Finset L).card : ℝ) ≤
      (∑ i ∈ stages, coefficient i) * Y ^ (-saving) * N := by
  refine (sourceChamber_union_count_real stages bad _ hstage).trans_eq ?_
  rw [Finset.sum_mul, Finset.sum_mul]

theorem sourceChamber_relative_to_forcing_scale {Y R N C ρ saving loss D : ℝ}
    (hY : 1 ≤ Y) (hR : 0 < R) (hN : 0 < N) (hC : 0 ≤ C) (hloss : 0 ≤ loss)
    (hRcap : R ≤ Y ^ ρ) (hD : D ≤ C * Y ^ (-saving) * N) :
    D / (N * R ^ (-loss)) ≤ C * Y ^ (-(saving - ρ * loss)) := by
  have hYp : 0 < Y := zero_lt_one.trans_le hY
  have hRpow := Real.rpow_le_rpow hR.le hRcap hloss
  rw [← Real.rpow_mul hYp.le] at hRpow
  apply (div_le_iff₀ (by positivity : 0 < N * R ^ (-loss))).mpr
  refine hD.trans ?_
  rw [show -(saving - ρ * loss) = -saving + ρ * loss by ring, Real.rpow_add hYp]
  have hRinv : R ^ (-loss) = (R ^ loss)⁻¹ := Real.rpow_neg hR.le loss
  rw [hRinv]
  have hratio : 1 ≤ Y ^ (ρ * loss) * (R ^ loss)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hRpow)
  calc
    _ ≤ (C * Y ^ (-saving) * N) * (Y ^ (ρ * loss) * (R ^ loss)⁻¹) :=
      le_mul_of_one_le_right (by positivity) hratio
    _ = _ := by ring

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberFinalDeletions. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Transfer the complete roster of actual chamber deletions to the final tube. -/

open MeasureTheory Filter Asymptotics
open scoped BigOperators Pointwise Topology

namespace Erdos269Proof

noncomputable def sourceChamberBadSamples {X P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (samples : Finset X) (guards : Finset (SourceChamberForm P))
    (time : X → ℝ) (phase : X → P) (m : X → ℤ) (T W V : ℝ) (amp : ℕ) : Finset X := by
  classical
  exact samples.filter (fun x => ∃ g ∈ guards, ¬ g.clear T W V amp (time x) (phase x) (m x))

section Physical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem sourceChamber_physical_stage_deletions {ι : Type*} [Fintype ι]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c : E)
    (guards : Finset (SourceChamberForm t.toLinearMap.ker)) (amp : ℕ)
    (multipliers : Finset ℤ) (m : Γ → ℤ)
    {T W V K δ : ℝ} (hT : 0 < T) (hW : 0 < W) (hV : 1 ≤ V) (hK : 1 ≤ K)
    (hchoices : ∀ g ∈ guards, g.own ≠ 0 →
      (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.timeAmplitude T) ∧
      (g.phaseAmplitude W ≤ |g.own| / 32 ∨ 64 * |g.own| * V * K ≤ g.phaseAmplitude W))
    (basis : Module.Basis ι ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)))
    (hb : Submodule.span ℤ (Set.range basis) =
      ZLattice.comap ℝ Γ (meshNormalizedCoordinates t u hu hT.ne' hW.ne').symm.toLinearMap)
    (hδ : 0 < δ) (hshort : ∀ i, ‖basis i‖ ≤ δ)
    (hη : (Fintype.card ι : ℝ) * δ ≤ 1)
    (samples : Finset Γ) (htube : ∀ x ∈ samples, (x : E) ∈ sourceChamberPhysicalTube t u hu c T W)
    (hactual : ∀ x ∈ samples, m x ∈ multipliers) :
    let d := Module.finrank ℝ t.toLinearMap.ker
    let η := (Fintype.card ι : ℝ) * δ
    (↑(sourceChamberBadSamples samples guards (fun x => t x)
      (fun x => sourceChamberPhaseCoordinate t u hu x) m T W V amp).card : ℝ) ≤
      ((guards.card : ℝ) * (multipliers.card : ℝ)) * sourceChamberSlabConstant d *
        (1 / (32 * K) + η) * sourceChamberTubePopulation Γ t u hu c T W := by
  classical
  let d := Module.finrank ℝ t.toLinearMap.ker
  let η := (Fintype.card ι : ℝ) * δ
  let loss := sourceChamberSlabConstant d * (1 / (32 * K) + η) * sourceChamberTubePopulation Γ t u hu c T W
  let deleted := fun p : SourceChamberForm t.toLinearMap.ker × ℤ =>
    sourceChamberDeletedAt samples (fun x => t x) (fun x => sourceChamberPhaseCoordinate t u hu x) m T W V amp p.1 p.2
  have hsub : sourceChamberBadSamples samples guards (fun x => t x)
      (fun x => sourceChamberPhaseCoordinate t u hu x) m T W V amp ⊆ (guards ×ˢ multipliers).biUnion deleted := by
    intro x hx
    obtain ⟨hxs, g, hg, hbad⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨(g, m x), Finset.mem_product.mpr ⟨hg, hactual x hxs⟩,
      Finset.mem_filter.mpr ⟨hxs, rfl, hbad⟩⟩
  have hpoint (p : SourceChamberForm t.toLinearMap.ker × ℤ) (hp : p ∈ guards ×ˢ multipliers) :
      ((deleted p).card : ℝ) ≤ loss := by
    apply sourceChamber_physical_deleted_count Γ t u hu c p.1 amp p.2 hT hW hV hK
      (hchoices p.1 (Finset.mem_product.mp hp).1) basis hb hδ hshort hη
    · intro x hx
      exact htube x (Finset.mem_filter.mp hx).1
    · intro x hx
      exact (Finset.mem_filter.mp hx).2.2
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by
    calc
      _ ≤ ∑ p ∈ guards ×ˢ multipliers, ((deleted p).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ guards ×ˢ multipliers, loss := Finset.sum_le_sum hpoint
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Nat.cast_mul, loss]
        ring)

theorem sourceChamber_stage_transfer_to_final_power
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c cFinal : E)
    {T W TFinal WFinal Y ξ a τ η meshC labels labelCost saving deleted : ℝ}
    (hT : 0 < T) (hW : 0 < W) (hTF : 0 < TFinal) (hWF : 0 < WFinal)
    (hY : 1 ≤ Y) (hmeshC : 0 ≤ meshC) (hη₀ : 0 ≤ η) (hlabels : 0 ≤ labels)
    (hη : η ≤ meshC / Y ^ (2 * a)) (hξ : ξ ≤ 2 * a) (hlabelCost : labels ≤ Y ^ labelCost)
    (hTl : T / TFinal ≤ Y ^ τ) (hWl : W / WFinal ≤ Y ^ τ)
    (hsaving : saving + ((Module.finrank ℝ t.toLinearMap.ker : ℝ) + 1) * τ + labelCost ≤ ξ)
    (hbound : deleted ≤ labels * sourceChamberSlabConstant (Module.finrank ℝ t.toLinearMap.ker) *
      (1 / (32 * Y ^ ξ) + η) * sourceChamberTubePopulation Γ t u hu c T W) :
    deleted ≤ sourceChamberSlabConstant (Module.finrank ℝ t.toLinearMap.ker) * (1 + meshC) *
      Y ^ (-saving) * sourceChamberTubePopulation Γ t u hu cFinal TFinal WFinal := by
  let d := Module.finrank ℝ t.toLinearMap.ker
  let N := sourceChamberTubePopulation Γ t u hu cFinal TFinal WFinal
  have hN : 0 ≤ N := div_nonneg (measureReal_nonneg) (ZLattice.covolume_pos Γ).le
  have hSlab : 0 ≤ sourceChamberSlabConstant d := (sourceChamberSlabConstant_pos d).le
  have hP := sourceChamber_tube_population_transfer Γ t u hu c cFinal hT hW hTF hWF
  have hV := sourceChamber_volume_loss_bound d hY (div_nonneg hW.le hWF.le) hTl hWl
  have hpop : sourceChamberTubePopulation Γ t u hu c T W ≤ Y ^ (((d : ℝ) + 1) * τ) * N := by
    rw [hP]
    exact mul_le_mul_of_nonneg_right hV hN
  have hstage := hbound.trans (mul_le_mul_of_nonneg_left hpop (by positivity))
  have hp := sourceChamber_after_transfer_power d hY hmeshC hN hη₀ hη hξ hlabelCost hsaving
  refine hstage.trans ?_
  change _ ≤ sourceChamberSlabConstant d * (1 + meshC) * Y ^ (-saving) * N
  calc
    _ = sourceChamberSlabConstant d *
        (labels * (1 / (32 * Y ^ ξ) + η) * Y ^ (((d : ℝ) + 1) * τ) * N) := by ring
    _ ≤ sourceChamberSlabConstant d * ((1 + meshC) * Y ^ (-saving) * N) :=
      mul_le_mul_of_nonneg_left hp hSlab
    _ = _ := by ring

end Physical

theorem sourceChamber_deletions_negligible {D N R : ℝ → ℝ} {C ρ saving loss : ℝ}
    (hC : 0 ≤ C) (hloss : 0 ≤ loss) (hsaving : ρ * loss < saving)
    (hdata : ∀ᶠ Y in atTop, 0 < R Y ∧ 0 < N Y ∧ 0 ≤ D Y ∧ R Y ≤ Y ^ ρ ∧
      D Y ≤ C * Y ^ (-saving) * N Y) :
    D =o[atTop] (fun Y => N Y * R Y ^ (-loss)) := by
  refine isLittleO_iff.mpr (fun ε hε => ?_)
  have hlimit : Tendsto (fun Y : ℝ => C * Y ^ (-(saving - ρ * loss))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul
      (tendsto_rpow_neg_atTop (sub_pos.mpr hsaving))
  have hsmall : ∀ᶠ Y in atTop, C * Y ^ (-(saving - ρ * loss)) ≤ ε :=
    hlimit.eventually (eventually_le_nhds hε)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hdata, hsmall] with Y hY hd hYSmall
  obtain ⟨hR, hN, hD₀, hRcap, hD⟩ := hd
  have hd' := sourceChamber_relative_to_forcing_scale hY hR hN hC hloss hRcap hD
  rw [Real.norm_eq_abs, abs_of_nonneg hD₀, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by positivity)).mp (hd'.trans hYSmall)

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberProspective. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Radius containment and the uniform constants for prospective final tubes. -/

open Filter Asymptotics
open scoped BigOperators Topology

namespace Erdos269Proof

theorem sourceChamber_translated_final_tube_subset {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c cFinal : E)
    {T W Tf Wf : ℝ} (hT : Tf + |t (cFinal - c)| ≤ T)
    (hW : Wf + ‖sourceChamberPhaseCoordinate t u hu (cFinal - c)‖ ≤ W) :
    sourceChamberPhysicalTube t u hu cFinal Tf Wf ⊆ sourceChamberPhysicalTube t u hu c T W := by
  intro x hx
  have heq : x - c = (x - cFinal) + (cFinal - c) := by abel
  refine ⟨?_, ?_⟩
  · rw [heq, map_add]
    exact (abs_add_le _ _).trans ((add_le_add hx.1 le_rfl).trans hT)
  · rw [heq, map_add]
    exact (norm_add_le _ _).trans ((add_le_add hx.2 le_rfl).trans hW)

theorem sourceChamber_accumulated_radius_loss (radius budget : ℕ → ℝ) (n : ℕ)
    {Y : ℝ} (hY : 0 < Y) (hpos : ∀ i, 0 < radius i)
    (hstep : ∀ i, radius i / radius (i + 1) ≤ Y ^ budget i) :
    radius 0 / radius n ≤ Y ^ (∑ i ∈ Finset.range n, budget i) := by
  induction n with
  | zero => simp [div_self (hpos 0).ne']
  | succ n ih =>
    rw [Finset.sum_range_succ, Real.rpow_add hY]
    calc
      _ = (radius 0 / radius n) * (radius n / radius (n + 1)) := by
        field_simp [(hpos n).ne', (hpos (n + 1)).ne']
      _ ≤ _ := mul_le_mul ih (hstep n) (div_nonneg (hpos n).le (hpos (n + 1)).le)
        (Real.rpow_nonneg hY.le _)

theorem sourceChamber_uniform_slab_constant {d r : ℕ} (hdr : d ≤ r) :
    sourceChamberSlabConstant d ≤ ∑ j ∈ Finset.range (r + 1), sourceChamberSlabConstant j :=
  Finset.single_le_sum (fun j _ => (sourceChamberSlabConstant_pos j).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hdr))

theorem sourceChamber_volume_population_le_actual (s : ℕ) {N actual η : ℝ}
    (hN : 0 ≤ N) (hη : η ≤ 1 / 2) (hlower : (1 - η) ^ s * N ≤ actual) :
    N ≤ (2 : ℝ) ^ s * actual := by
  have hp : (1 / 2 : ℝ) ^ s ≤ (1 - η) ^ s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hprod := (mul_le_mul_of_nonneg_right hp hN).trans hlower
  have htwo : 0 < (2 : ℝ) ^ s := by positivity
  rw [div_pow, one_pow, one_div, inv_mul_eq_div] at hprod
  rw [mul_comm]
  exact (div_le_iff₀ htwo).mp hprod

theorem sourceChamber_deleted_and_surviving_card {X P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (samples : Finset X)
    (guards : Finset (SourceChamberForm P)) (time : X → ℝ) (phase : X → P) (m : X → ℤ)
    (T W V : ℝ) (amp : ℕ) :
    (sourceChamberBadSamples samples guards time phase m T W V amp).card +
      (sourceChamberSurvivors samples guards time phase m T W V amp).card = samples.card := by
  classical
  let bad := fun x => ∃ g ∈ guards, ¬ g.clear T W V amp (time x) (phase x) (m x)
  have hclean : samples.filter (fun x => ¬ bad x) =
      sourceChamberSurvivors samples guards time phase m T W V amp := by
    ext x
    simp [bad, sourceChamberSurvivors]
  have h := Finset.card_filter_add_card_filter_not (s := samples) bad
  rw [hclean] at h
  exact h

theorem sourceChamber_total_deletions_uniform {I L : Type*} (stages : Finset I)
    (saving coefficient : I → ℝ) (hSaving : ∀ i ∈ stages, 0 < saving i)
    (hC : ∀ i ∈ stages, 0 ≤ coefficient i) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ (bad : I → Finset L) {Y N : ℝ}, 1 ≤ Y → 0 ≤ N →
      (∀ i ∈ stages, ((bad i).card : ℝ) ≤ coefficient i * Y ^ (-saving i) * N) →
      (((by classical exact stages.biUnion bad) : Finset L).card : ℝ) ≤
        (∑ i ∈ stages, coefficient i) * Y ^ (-gap) * N := by
  classical
  obtain ⟨gap, hg, hsep⟩ := finite_source_positive_gap (stages.image saving)
  refine ⟨gap, hg, ?_⟩
  intro bad Y N hY hN hcount
  apply sourceChamber_total_deletions_power
  intro i hi
  obtain hzero | h := hsep (saving i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  · exact False.elim ((hSaving i hi).ne' hzero)
  · rw [abs_of_pos (hSaving i hi)] at h
    exact (hcount i hi).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (neg_le_neg h))
        (hC i hi)) hN)

theorem sourceChamber_spectral_mesh_small_eventually (r : ℕ) {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) :
    ∀ᶠ X : ℝ in atTop, (r : ℝ) * latticeCoordinateConstantSum r ≤ (X ^ τ) ^ (2 * a) := by
  have hlimit := tendsto_rpow_atTop (show 0 < τ * (2 * a) by positivity)
  filter_upwards [hlimit.eventually (eventually_ge_atTop ((r : ℝ) * latticeCoordinateConstantSum r)),
    eventually_ge_atTop (0 : ℝ)] with X hX hX0
  simpa only [Real.rpow_mul hX0] using hX

theorem sourceChamber_polylog_roster_absorbed {C p ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, C * (Real.log Y) ^ p ≤ Y ^ ε := by
  have hpos : 0 < C + 1 := by linarith
  have ho := (isLittleO_log_rpow_rpow_atTop p hε).bound (one_div_pos.mpr hpos)
  filter_upwards [ho, eventually_gt_atTop (1 : ℝ)] with Y hY hY1
  have hYpos : 0 < Y := zero_lt_one.trans hY1
  have hlog : 0 < Real.log Y := Real.log_pos hY1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog _),
    abs_of_pos (Real.rpow_pos_of_pos hYpos _)] at hY
  have hcoef : C * (1 / (C + 1)) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    apply (div_le_iff₀ hpos).mpr
    linarith
  calc
    _ ≤ C * ((1 / (C + 1)) * Y ^ ε) := mul_le_mul_of_nonneg_left hY hC
    _ = (C * (1 / (C + 1))) * Y ^ ε := by ring
    _ ≤ _ := by simpa using (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hYpos.le ε))

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberSpectralStage. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual spectral chamber deletions on a prospective final tube. -/

open Matrix MeasureTheory
open scoped BigOperators

namespace Erdos269Proof


theorem sourceChamber_spectral_stage_deletions_on_final {r m s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (A : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin s) ℤ)
    (hD : Function.Injective D.mulVec) (hW : integerColumnSpace D = meshModeKernel A)
    (columns : integerColumnSpace D ≃ₗᵢ[ℝ] E)
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hΓ : Γ = ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D))
      columns.symm.toLinearEquiv.toLinearMap)
    (u : E) (v : EuclideanSpace ℝ (Fin r)) (t : E →L[ℝ] ℝ) (href : t u = 1)
    {X B T P Tf Pf g H τ ℓ a C μ ξ suffixLoss labelCost saving V : ℝ}
    (hX : 1 ≤ X) (hτ : 0 ≤ τ) (hξ₀ : 0 ≤ ξ) (hξ : ξ ≤ 2 * a)
    (hB : 0 ≤ B) (hDheight : ∀ i j, |(D i j : ℝ)| ≤ B)
    (hT : 0 < T) (hP : 0 < P) (hPT : P ≤ T) (hTf : 0 < Tf) (hPf : 0 < Pf)
    (hTscale : X ^ (τ * (1 - 4 * a)) ≤ T) (hPscale : X ^ (-(τ * C * a)) ≤ P)
    (hrX : (r : ℝ) ≤ X ^ μ) (htwoX : (2 : ℝ) ≤ X ^ μ)
    (hGram : meshGramDetBound r s B ≤ X ^ g) (hExtend : meshExtensionBound r s B ≤ X ^ g)
    (hK : ‖t‖ + 1 + ‖t‖ * ‖u‖ ≤ X ^ μ)
    (hclose : ∀ i, |v i - (columns.symm u : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ))
    (hspan : spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) =
      Submodule.span ℚ (Set.range (fun j => spectralIntCast (A.row j))))
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hmeshSmall : ((r : ℝ) * latticeCoordinateConstantSum r) ≤ (X ^ τ) ^ (2 * a))
    (hTloss : T / Tf ≤ (X ^ τ) ^ suffixLoss) (hPloss : P / Pf ≤ (X ^ τ) ^ suffixLoss)
    (c cFinal : E) (amp : ℕ)
    (guards : Finset (SourceChamberForm t.toLinearMap.ker))
    (multipliers : Finset ℤ) (multiplier : Γ → ℤ)
    (samples : Finset Γ)
    (hV : 1 ≤ V)
    (hguard : ∀ g ∈ guards, g.own ≠ 0 →
      (g.timeAmplitude T ≤ |g.own| / 32 ∨ 64 * |g.own| * V * (X ^ τ) ^ ξ ≤ g.timeAmplitude T) ∧
      (g.phaseAmplitude P ≤ |g.own| / 32 ∨ 64 * |g.own| * V * (X ^ τ) ^ ξ ≤ g.phaseAmplitude P))
    (htube : ∀ x ∈ samples, (x : E) ∈
      sourceChamberPhysicalTube t u href c T P)
    (hactual : ∀ x ∈ samples, multiplier x ∈ multipliers)
    (hlabel : (guards.card : ℝ) * multipliers.card ≤ (X ^ τ) ^ labelCost)
    (hmargin : saving + ((Module.finrank ℝ t.toLinearMap.ker : ℝ) + 1) * suffixLoss + labelCost ≤ ξ) :
    let d := Module.finrank ℝ t.toLinearMap.ker
    (↑(sourceChamberBadSamples samples guards (fun x => t x)
      (fun x => sourceChamberPhaseCoordinate t u href x) multiplier T P V amp).card : ℝ) ≤
      sourceChamberSlabConstant d * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
        (X ^ τ) ^ (-saving) * sourceChamberTubePopulation Γ t u href cFinal Tf Pf := by
  let F := WithLp 2 (ℝ × t.toLinearMap.ker)
  let e := meshNormalizedCoordinates t u href hT.ne' hP.ne'
  let spectralCoordinates := columns.toContinuousLinearEquiv.trans e
  let K := ‖t‖ + 1 + ‖t‖ * ‖u‖
  let δ := latticeCoordinateConstantSum r / (X ^ τ) ^ (2 * a)
  let η := (Module.finrank ℝ F : ℝ) * δ
  let meshC := (r : ℝ) * latticeCoordinateConstantSum r
  have hY : (1 : ℝ) ≤ X ^ τ := Real.one_le_rpow hX hτ
  have hpow : 0 < (X ^ τ) ^ (2 * a) := by positivity
  have hthin : 1 ≤ (X ^ τ) ^ ξ := Real.one_le_rpow hY hξ₀
  have he : ‖e.toContinuousLinearMap‖ ≤ K / P :=
    meshNormalizedCoordinates_opNorm_le t u href hT hP hPT
  have heu : ‖e u‖ ≤ T⁻¹ := (meshNormalizedCoordinates_time_norm t u href hT hP).le
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  have hspectral : ‖spectralCoordinates.toContinuousLinearMap‖ ≤ K / P := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK₀ hP.le)
    intro x
    change ‖e (columns x)‖ ≤ (K / P) * ‖x‖
    rw [← columns.norm_map x]
    exact (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hspectralU : ‖spectralCoordinates (columns.symm u)‖ ≤ T⁻¹ := by
    change ‖e (columns (columns.symm u))‖ ≤ T⁻¹
    rwa [columns.apply_symm_apply]
  obtain ⟨basis, hb, hδ, hshort, heta⟩ := sourceChamber_spectral_basis_at_radii A D hD hW
    spectralCoordinates (columns.symm u) v hX hB hDheight hP hK₀ hspectral hspectralU hTscale hPscale
    hrX htwoX hGram hExtend hK hclose hspan hheight htime herr
  have hb' : Submodule.span ℤ (Set.range basis) = ZLattice.comap ℝ Γ e.symm.toLinearMap := by
    rw [hΓ, ZLattice.comap_comp]
    exact hb
  have hη₀ : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hη : η ≤ 1 := heta.trans ((div_le_iff₀ hpow).mpr (by simpa only [one_mul] using hmeshSmall))
  have hcount := sourceChamber_physical_stage_deletions Γ t u href c guards amp multipliers multiplier
    hT hP hV hthin hguard basis hb' hδ hshort
    (by simpa only [Fintype.card_fin] using hη) samples htube hactual
  simp only [Fintype.card_fin] at hcount
  exact sourceChamber_stage_transfer_to_final_power Γ t u href c cFinal hT hP hTf hPf hY
    (show 0 ≤ meshC from mul_nonneg (Nat.cast_nonneg _) (latticeCoordinateConstantSum_pos r).le)
    hη₀ (by positivity) heta hξ hlabel hTloss hPloss hmargin hcount

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingSlabBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Transfer the actual labeled slab exclusions past later time and phase cuts. -/

namespace Erdos269Proof

open MeasureTheory Filter

theorem forcing_ratio_of_radius_loss {Y initial final loss : ℝ}
    (hY : 0 < Y) (hfinal : 0 < final) (hloss : initial * Y ^ (-loss) ≤ final) :
    initial / final ≤ Y ^ loss := by
  apply (div_le_iff₀ hfinal).mpr
  rw [Real.rpow_neg hY.le] at hloss
  have h := mul_le_mul_of_nonneg_right hloss (Real.rpow_nonneg hY.le loss)
  rw [mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hY loss).ne', mul_one] at h
  simpa only [mul_comm final] using h

theorem forcing_tube_population_before_cuts {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c cFinal : E)
    {Y T P TFinal PFinal a b : ℝ} (hY : 0 < Y) (hT : 0 < T) (hP : 0 < P)
    (hTF : 0 < TFinal) (hPF : 0 < PFinal)
    (htime : T * Y ^ (-a) ≤ TFinal) (hphase : P * Y ^ (-b) ≤ PFinal) :
    sourceChamberTubePopulation Γ t u hu c T P ≤
      Y ^ (a + (Module.finrank ℝ t.toLinearMap.ker : ℝ) * b) *
        sourceChamberTubePopulation Γ t u hu cFinal TFinal PFinal := by
  rw [sourceChamber_tube_population_transfer Γ t u hu c cFinal hT hP hTF hPF]
  have hR : 0 ≤ sourceChamberTubePopulation Γ t u hu cFinal TFinal PFinal :=
    div_nonneg measureReal_nonneg (ZLattice.covolume_pos Γ).le
  have ht := forcing_ratio_of_radius_loss hY hTF htime
  have hp := forcing_ratio_of_radius_loss hY hPF hphase
  refine mul_le_mul_of_nonneg_right ?_ hR
  rw [Real.rpow_add hY, mul_comm (Module.finrank ℝ t.toLinearMap.ker : ℝ) b,
    Real.rpow_mul_natCast hY.le]
  exact mul_le_mul ht (pow_le_pow_left₀ (div_nonneg hP.le hPF.le) hp _)
    (pow_nonneg (div_nonneg hP.le hPF.le) _) (Real.rpow_nonneg hY.le _)

theorem forcing_actual_labels_union_bound {I G : Type*} [DecidableEq G]
    (labels : Finset I) (excluded : I → Finset G)
    {Y N C R p ξ : ℝ} (hY : 0 < Y) (hN : 0 ≤ N) (hC : 0 ≤ C)
    (hlabels : (labels.card : ℝ) ≤ R * Y ^ ξ)
    (heach : ∀ i ∈ labels, ((excluded i).card : ℝ) ≤ C * N * Y ^ (-p)) :
    ((labels.biUnion excluded).card : ℝ) ≤ (R * C) * N * Y ^ (-p + ξ) := by
  calc
    _ ≤ (∑ i ∈ labels, ((excluded i).card : ℝ)) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ labels, C * N * Y ^ (-p) := Finset.sum_le_sum heach
    _ = (labels.card : ℝ) * (C * N * Y ^ (-p)) := by simp
    _ ≤ (R * Y ^ ξ) * (C * N * Y ^ (-p)) := mul_le_mul_of_nonneg_right hlabels
      (mul_nonneg (mul_nonneg hC hN) (Real.rpow_nonneg hY.le _))
    _ = _ := by rw [Real.rpow_add hY]; ring

theorem eventually_forcing_transferred_slab_deletion
    {a p width loss labels C₁ C₂ c : ℝ} (hC₂ : 0 ≤ C₂) (hc : 0 < c)
    (hwidth : p + loss + labels < width) (hmesh : p + loss + labels < 2 * a) :
    ∀ᶠ Y : ℝ in atTop, ∀ N Nold D : ℝ, 0 < N →
      Nold ≤ C₁ * N * Y ^ loss →
      D ≤ C₂ * Nold * (Y ^ (-width) + Y ^ (-2 * a)) * Y ^ labels →
      D < c * N * Y ^ (-p) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_lt_mul (C₁ * C₂) (c / 2) (half_pos hc)
      (show loss - width + labels < -p by linarith),
    eventually_mul_rpow_lt_mul (C₁ * C₂) (c / 2) (half_pos hc)
      (show loss - 2 * a + labels < -p by linarith)] with Y hY h₁ h₂
  intro N Nold D hN hNold hD
  have hp (b : ℝ) : 0 ≤ Y ^ b := Real.rpow_nonneg hY.le _
  calc
    D ≤ C₂ * Nold * (Y ^ (-width) + Y ^ (-2 * a)) * Y ^ labels := hD
    _ ≤ C₂ * (C₁ * N * Y ^ loss) * (Y ^ (-width) + Y ^ (-2 * a)) * Y ^ labels :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hNold hC₂) (add_nonneg (hp _) (hp _))) (hp _)
    _ = N * ((C₁ * C₂) * Y ^ (loss - width + labels) +
        (C₁ * C₂) * Y ^ (loss - 2 * a + labels)) := by
      simp only [sub_eq_add_neg, Real.rpow_add hY, neg_mul]
      ring
    _ < N * ((c / 2) * Y ^ (-p) + (c / 2) * Y ^ (-p)) :=
      mul_lt_mul_of_pos_left (add_lt_add h₁ h₂) hN
    _ = _ := by ring

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingGuard. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Count all actual guard multipliers on the common final tube at once. -/

namespace Erdos269Proof

theorem sourceStage_joint_guard_choices_exact {I P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (roster : Finset I) (guards : I → Finset (SourceChamberForm P)) (F : ℕ)
    (hcount : (∑ i ∈ roster, (guards i).card) ≤ F)
    {time phase V M K : ℝ} (htime : 0 < time) (hphase : 0 < phase)
    (hV : 1 ≤ V) (hM : 1 ≤ M) (hK : 1 ≤ K) :
    let q := 2048 * V * K
    ∃ T W : ℝ, ∃ amp : ℕ,
      (time / q ^ F ≤ T ∧ T ≤ time) ∧ (phase / q ^ F ≤ W ∧ W ≤ phase) ∧
      (1 ≤ amp ∧ (amp : ℝ) ≤ (129 * M * V) ^ F) ∧
      ∀ i ∈ roster, ∀ f ∈ guards i, f.own ≠ 0 →
        (f.timeAmplitude T ≤ |f.own| / 32 ∨ 64 * |f.own| * V * K ≤ f.timeAmplitude T) ∧
        (f.phaseAmplitude W ≤ |f.own| / 32 ∨ 64 * |f.own| * V * K ≤ f.phaseAmplitude W) ∧
        ((amp : ℝ) * |f.scale| ≤ |f.own| / (8 * M) ∨ 4 * |f.own| * V ≤ (amp : ℝ) * |f.scale|) := by
  classical
  dsimp only
  let all := roster.biUnion guards
  have hall : all.card ≤ F := Finset.card_biUnion_le.trans hcount
  obtain ⟨T, W, amp, hT, hW, hamp, hchoice⟩ :=
    sourceChamber_forms_choices_bounded all htime hphase hV hM hK
  have hq : 1 ≤ 2048 * V * K :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hV) hK
  have hAV : 1 ≤ 129 * M * V :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hM) hV
  have hpow := pow_le_pow_right₀ hq hall
  have hqpos : 0 < (2048 * V * K) ^ all.card := by positivity
  exact ⟨T, W, amp,
    ⟨(div_le_div_of_nonneg_left htime.le hqpos hpow).trans hT.1, hT.2⟩,
    ⟨(div_le_div_of_nonneg_left hphase.le hqpos hpow).trans hW.1, hW.2⟩,
    ⟨hamp.1, hamp.2.trans (pow_le_pow_right₀ hAV hall)⟩,
    fun i hi f hf => hchoice f (Finset.mem_biUnion.mpr ⟨i, hi, hf⟩)⟩

noncomputable def sourceChamberBadAtMultipliers {G P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (samples : Finset G)
    (guards : Finset (SourceChamberForm P)) (multipliers : Finset ℤ)
    (time : G → ℝ) (phase : G → P) (T W V : ℝ) (amp : ℕ) : Finset G := by
  classical
  exact samples.filter (fun x => ∃ q ∈ multipliers, ∃ f ∈ guards,
    ¬ f.clear T W V amp (time x) (phase x) (q : ℝ))

theorem mem_sourceChamberBadAtMultipliers {G P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {samples : Finset G}
    {guards : Finset (SourceChamberForm P)} {multipliers : Finset ℤ}
    {time : G → ℝ} {phase : G → P} {T W V : ℝ} {amp : ℕ} {x : G} :
    x ∈ sourceChamberBadAtMultipliers samples guards multipliers time phase T W V amp ↔
      x ∈ samples ∧ ∃ q ∈ multipliers, ∃ f ∈ guards,
        ¬ f.clear T W V amp (time x) (phase x) (q : ℝ) := by
  classical
  exact Finset.mem_filter

private theorem sourceChamber_choose_bad_multiplier {G P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (samples : Finset G)
    (guards : Finset (SourceChamberForm P)) (multipliers : Finset ℤ) (hM : multipliers.Nonempty)
    (time : G → ℝ) (phase : G → P) (T W V : ℝ) (amp : ℕ) :
    ∃ m : G → ℤ, (∀ x ∈ samples, m x ∈ multipliers) ∧
      sourceChamberBadAtMultipliers samples guards multipliers time phase T W V amp =
        sourceChamberBadSamples samples guards time phase m T W V amp := by
  classical
  obtain ⟨q₀, hq₀⟩ := hM
  let BadAt (x : G) (q : ℤ) := q ∈ multipliers ∧ ∃ f ∈ guards,
    ¬ f.clear T W V amp (time x) (phase x) (q : ℝ)
  let m (x : G) := if h : ∃ q, BadAt x q then Classical.choose h else q₀
  have hm (x : G) : m x ∈ multipliers := by
    by_cases hx : ∃ q, BadAt x q
    · simpa only [m, dite_eq_left hx] using (Classical.choose_spec hx).1
    · simpa only [m, dite_eq_right hx] using hq₀
  refine ⟨m, fun x _ => hm x, ?_⟩
  ext x
  rw [mem_sourceChamberBadAtMultipliers]
  change (x ∈ samples ∧ ∃ q, BadAt x q) ↔
    x ∈ samples.filter (fun x => ∃ f ∈ guards, ¬ f.clear T W V amp (time x) (phase x) (m x : ℝ))
  rw [Finset.mem_filter]
  refine and_congr_right' ⟨?_, fun hx => ⟨m x, hm x, hx⟩⟩
  intro hx
  simpa only [m, dite_eq_left hx] using (Classical.choose_spec hx).2

namespace PrimeSpectralMeshFrame

variable {r heightDegree : ℕ} {v : Fin r → ℝ} {ref : Fin r}
variable {h H τ ℓ c C Cp L aCap : ℝ} {pCap : ℝ → ℝ}

theorem guard_deletions_at_actual_multipliers
    (budget : PrimeForcingBudget r heightDegree C Cp L aCap pCap H τ ℓ) {n : ℕ}
    (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ
      budget.μ (h * heightDegree + budget.μ) c)
    (final : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (oldCenter : integerColumnSpace frame.columns)
    {T P V width suffixLoss labelCost saving : ℝ}
    (hτ : 0 ≤ τ) (hh : 0 ≤ h) (hcap : h ≤ budget.lowerHeightCap)
    (hwidth₀ : 0 ≤ width) (hwidth : width ≤ 2 * budget.a)
    (hV : 1 ≤ V) (hPT : P ≤ T)
    (htime : final.T + |frame.time (final.center - oldCenter)| ≤ T)
    (hphase : final.P + ‖sourceChamberPhaseCoordinate frame.time frame.speed
      frame.reference_time_speed (final.center - oldCenter)‖ ≤ P)
    (amp : ℕ) (guards : Finset (SourceChamberForm frame.time.toLinearMap.ker))
    (multipliers : Finset ℤ) :
    let Y := spectralDyadic n ^ τ
    Y ^ (1 - 4 * budget.a) ≤ final.T → Y ^ (-C * budget.a) ≤ final.P →
    ((r : ℝ) * latticeCoordinateConstantSum r) ≤ Y ^ (2 * budget.a) →
    T * Y ^ (-suffixLoss) ≤ final.T → P * Y ^ (-suffixLoss) ≤ final.P →
    (∀ f ∈ guards, f.own ≠ 0 →
      (f.timeAmplitude T ≤ |f.own| / 32 ∨ 64 * |f.own| * V * Y ^ width ≤ f.timeAmplitude T) ∧
      (f.phaseAmplitude P ≤ |f.own| / 32 ∨ 64 * |f.own| * V * Y ^ width ≤ f.phaseAmplitude P)) →
    (guards.card : ℝ) * multipliers.card ≤ Y ^ labelCost →
    saving + ((frame.phaseRank : ℝ) + 1) * suffixLoss + labelCost ≤ width →
    ((sourceChamberBadAtMultipliers final.bases guards multipliers
      (fun x => frame.time x)
      (fun x => sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x)
      T P V amp).card : ℝ) ≤
      sourceChamberSlabConstant frame.phaseRank * (1 + (r : ℝ) * latticeCoordinateConstantSum r) *
        Y ^ (-saving) * final.nominalPopulation := by
  classical
  dsimp only
  intro ht hp hmesh htLoss hpLoss hguards hlabel hmargin
  let X := spectralDyadic n
  let Y := X ^ τ
  have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hY : 0 < Y := Real.rpow_pos_of_pos hX₀ _
  have ht' : final.T ≤ T := (le_add_of_nonneg_right (abs_nonneg _)).trans htime
  have hp' : final.P ≤ P := (le_add_of_nonneg_right (norm_nonneg _)).trans hphase
  have hT : 0 < T := final.Tpos.trans_le ht'
  have hP : 0 < P := final.Ppos.trans_le hp'
  obtain ⟨hTscale, hPscale⟩ := forcing_mesh_scales_at_spectral_parameter hX₀
    (ht.trans ht') (hp.trans hp')
  rw [final.nominal_eq_tube_population]
  by_cases hMs : multipliers.Nonempty
  · obtain ⟨m, hm, hbad⟩ := sourceChamber_choose_bad_multiplier final.bases guards multipliers hMs
      (fun x => frame.time x)
      (fun x => sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x)
      T P V amp
    rw [hbad]
    let W := integerColumnSpace frame.columns
    let columns := LinearIsometryEquiv.refl ℝ W
    have hΓ : frame.lattice = ZLattice.comap ℝ frame.lattice columns.symm.toLinearEquiv.toLinearMap := by
      ext z
      rfl
    obtain ⟨_, hheight, hclock, herr, _, _⟩ := budget.margins h hh hcap
    exact sourceChamber_spectral_stage_deletions_on_final frame.modes frame.columns
      frame.columns_injective frame.columns_span columns frame.lattice hΓ frame.speed (WithLp.toLp 2 v)
      frame.time frame.reference_time_speed hX hτ hwidth₀ hwidth frame.columnHeight_nonneg
      frame.columnHeight_bound hT hP hPT final.Tpos final.Ppos hTscale hPscale frame.card_bound
      frame.two_bound frame.gramBound frame.extensionBound frame.reference_time_bound frame.speed_close
      frame.mode_span hheight.le hclock.le herr.le hmesh
      (forcing_ratio_of_radius_loss hY final.Tpos htLoss) (forcing_ratio_of_radius_loss hY final.Ppos hpLoss)
      oldCenter final.center amp guards multipliers m final.bases hV hguards
      (fun x hx => sourceChamber_translated_final_tube_subset frame.time frame.speed
        frame.reference_time_speed oldCenter final.center htime hphase ((final.physical x).mp hx))
      hm hlabel hmargin
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hMs
    rw [hempty]
    simp only [sourceChamberBadAtMultipliers, Finset.notMem_empty, false_and, exists_false,
      Finset.filter_false, Finset.card_empty, Nat.cast_zero]
    rw [frame.forcing_tube_population final.center final.Tpos final.Ppos]
    have hslab := sourceChamberSlabConstant_pos frame.phaseRank
    have hΔ := frame.forcing_covolume_pos
    have hT₀ := final.Tpos
    have hP₀ := final.Ppos
    exact mul_nonneg (mul_nonneg (mul_nonneg hslab.le
      (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (latticeCoordinateConstantSum_pos r).le)))
      (Real.rpow_nonneg hY.le _)) (div_nonneg (mul_nonneg hT₀.le (pow_nonneg hP₀.le _)) hΔ.le)

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingOwnIndex. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Each original own index determines at most one base in the final thin tube. -/

namespace Erdos269Proof

open Filter

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

noncomputable abbrev integralCoordinates (x : frame.lattice) : Fin r → ℤ :=
  (integerColumnLatticeEquiv frame.columns).symm x

theorem integral_coordinates_apply (x : frame.lattice) (i : Fin r) :
    (frame.integralCoordinates x i : ℝ) =
      ((x : integerColumnSpace frame.columns) : EuclideanSpace ℝ (Fin r)) i := by
  have h := integerColumnLatticeEquiv_apply frame.columns
    ((integerColumnLatticeEquiv frame.columns).symm x)
  rw [LinearEquiv.apply_symm_apply] at h
  exact congrArg (fun z : EuclideanSpace ℝ (Fin r) => z i) h.symm

theorem own_index_injective_on_tube
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (i : Fin r) (hc : 0 < c)
    (hthin : 2 * tube.P * (1 + (‖WithLp.toLp 2 v‖ + (r : ℝ) * c) / c) < 1) :
    Set.InjOn (fun x : frame.lattice => frame.integralCoordinates x i) (tube.bases : Set frame.lattice) := by
  intro x hx y hy heq
  change frame.integralCoordinates x i = frame.integralCoordinates y i at heq
  let W := integerColumnSpace frame.columns
  let P := frame.time.toLinearMap.ker
  let phase := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
  let z : W := (x : W) - (y : W)
  let u := frame.speed
  let M := ‖WithLp.toLp 2 v‖ + (r : ℝ) * c
  have hM : ‖u‖ ≤ M := (frame.uniform_reference_bounds hc).2.1
  have hxP : ‖phase (x : W) - phase tube.center‖ ≤ tube.P := by
    simpa only [map_sub] using ((tube.physical x).mp hx).2
  have hyP : ‖phase (y : W) - phase tube.center‖ ≤ tube.P := by
    simpa only [map_sub] using ((tube.physical y).mp hy).2
  have hzP : ‖phase z‖ ≤ 2 * tube.P := by
    rw [show phase z = (phase (x : W) - phase tube.center) -
      (phase (y : W) - phase tube.center) by simp only [z, map_sub]; abel]
    exact (norm_sub_le _ _).trans ((add_le_add hxP hyP).trans_eq (by ring))
  have hdecomp : z = frame.time z • u + (phase z : W) := by
    change z = frame.time z • u + (z - frame.time z • u)
    abel
  have hown : ((z : W) : EuclideanSpace ℝ (Fin r)) i = 0 := by
    change ((x : W) : EuclideanSpace ℝ (Fin r)) i - ((y : W) : EuclideanSpace ℝ (Fin r)) i = 0
    rw [← frame.integral_coordinates_apply x i, ← frame.integral_coordinates_apply y i, heq, sub_self]
  have hu : c ≤ (u : EuclideanSpace ℝ (Fin r)) i := frame.speed_ge i
  have hcoord : frame.time z * (u : EuclideanSpace ℝ (Fin r)) i =
      -(((phase z : P) : W) : EuclideanSpace ℝ (Fin r)) i := by
    have he := congrArg (fun w : W => (w : EuclideanSpace ℝ (Fin r)) i) hdecomp
    change ((z : W) : EuclideanSpace ℝ (Fin r)) i = frame.time z * (u : EuclideanSpace ℝ (Fin r)) i +
      (((phase z : P) : W) : EuclideanSpace ℝ (Fin r)) i at he
    linarith
  have ht : |frame.time z| ≤ 2 * tube.P / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ ≤ |frame.time z| * (u : EuclideanSpace ℝ (Fin r)) i :=
        mul_le_mul_of_nonneg_left hu (abs_nonneg _)
      _ = |(((phase z : P) : W) : EuclideanSpace ℝ (Fin r)) i| := by
        rw [← abs_of_pos (hc.trans_le hu), ← abs_mul, hcoord, abs_neg]
      _ ≤ ‖phase z‖ := by
        change |(((phase z : P) : W) : EuclideanSpace ℝ (Fin r)) i| ≤
          ‖(((phase z : P) : W) : EuclideanSpace ℝ (Fin r))‖
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le _ i
      _ ≤ _ := hzP
  have hz : ‖z‖ < 1 := by
    calc
      ‖z‖ ≤ |frame.time z| * ‖u‖ + ‖phase z‖ := by
        have hn := norm_add_le (frame.time z • u) (phase z : W)
        rw [norm_smul, Real.norm_eq_abs, ← hdecomp] at hn
        exact hn
      _ ≤ (2 * tube.P / c) * M + 2 * tube.P :=
        (add_le_add) (mul_le_mul ht hM (norm_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) tube.Ppos.le) hc.le)) hzP
      _ = 2 * tube.P * (1 + M / c) := by ring
      _ < 1 := hthin
  apply (integerColumnLatticeEquiv frame.columns).symm.injective
  apply Subtype.ext
  funext j
  apply sub_eq_zero.mp
  apply Int.abs_lt_one_iff.mp
  have hcj : |((z : W) : EuclideanSpace ℝ (Fin r)) j| < 1 := by
    have hj : |((z : W) : EuclideanSpace ℝ (Fin r)) j| ≤ ‖z‖ := by
      change |(z : EuclideanSpace ℝ (Fin r)) j| ≤ ‖(z : EuclideanSpace ℝ (Fin r))‖
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ j
    exact hj.trans_lt hz
  change |((x : W) : EuclideanSpace ℝ (Fin r)) j - ((y : W) : EuclideanSpace ℝ (Fin r)) j| < 1 at hcj
  rw [← frame.integral_coordinates_apply x j, ← frame.integral_coordinates_apply y j] at hcj
  change |frame.integralCoordinates x j - frame.integralCoordinates y j| < (1 : ℤ)
  have hcast : ((|frame.integralCoordinates x j - frame.integralCoordinates y j| : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    rw [Int.cast_abs, Int.cast_sub, Int.cast_one]
    exact hcj
  exact Int.cast_lt.mp hcast

end PrimeSpectralMeshFrame

theorem eventually_forcing_thin_own_tube {a ω CW M c : ℝ}
    (hωa : ω < a) (hM : 0 ≤ M) (hc : 0 < c) :
    ∀ᶠ Y : ℝ in atTop, ∀ w ≤ CW * Y ^ (-a + ω), 2 * w * (1 + M / c) < 1 := by
  have hK : 0 ≤ 2 * (1 + M / c) := by positivity
  filter_upwards [eventually_const_mul_rpow_lt (2 * (1 + M / c) * CW)
    (show -a + ω < (0 : ℝ) by linarith)] with Y hY
  intro w hw
  rw [Real.rpow_zero] at hY
  calc
    2 * w * (1 + M / c) = (2 * (1 + M / c)) * w := by ring
    _ ≤ (2 * (1 + M / c)) * (CW * Y ^ (-a + ω)) := mul_le_mul_of_nonneg_left hw hK
    _ < 1 := by simpa only [mul_assoc] using hY

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingOwnBlock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The actual shifted own indices lie in a short translated integer block. -/

namespace Erdos269Proof.PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

theorem own_index_block
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (i : Fin r) (shift : ℤ) :
    ∃ start : ℤ, ∃ N : ℕ,
      (N : ℝ) ≤ 2 * (‖frame.speed‖ * tube.T + tube.P) + 2 ∧
      ∀ x ∈ tube.bases, 0 ≤ frame.integralCoordinates x i + shift - start ∧
        frame.integralCoordinates x i + shift - start < (N : ℤ) := by
  let W := integerColumnSpace frame.columns
  let center := (tube.center : EuclideanSpace ℝ (Fin r)) i + (shift : ℝ)
  let radius := ‖frame.speed‖ * tube.T + tube.P
  let start : ℤ := ⌊center - radius⌋
  let finish : ℤ := ⌊center + radius⌋ + 1
  let N := (finish - start).toNat
  have hR : 0 ≤ radius := add_nonneg (mul_nonneg (norm_nonneg _) tube.Tpos.le) tube.Ppos.le
  have hSF : start ≤ finish := by
    have hle : center - radius ≤ center + radius := by linarith
    exact (Int.floor_mono hle).trans (by dsimp only [finish]; omega)
  have hN : (N : ℤ) = finish - start := Int.toNat_of_nonneg (sub_nonneg.mpr hSF)
  refine ⟨start, N, ?_, ?_⟩
  · have hN' : (N : ℝ) = (finish : ℝ) - (start : ℝ) := by exact_mod_cast hN
    have hs := Int.lt_floor_add_one (center - radius)
    have hf := Int.floor_le (center + radius)
    rw [hN']
    change (finish : ℝ) - (start : ℝ) ≤ 2 * radius + 2
    dsimp only [finish, start]
    push_cast
    linarith
  intro x hx
  let z : W := (x : W) - tube.center
  let phase := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
  have hxT : |frame.time z| ≤ tube.T := ((tube.physical x).mp hx).1
  have hxP : ‖phase z‖ ≤ tube.P := ((tube.physical x).mp hx).2
  have hdecomp : z = frame.time z • frame.speed + (phase z : W) := by
    change z = frame.time z • frame.speed + (z - frame.time z • frame.speed)
    abel
  have hz : ‖z‖ ≤ radius := by
    have hn := norm_add_le (frame.time z • frame.speed) (phase z : W)
    rw [norm_smul, Real.norm_eq_abs, ← hdecomp] at hn
    exact hn.trans ((add_le_add (mul_le_mul_of_nonneg_right hxT (norm_nonneg _)) hxP).trans_eq (by
      dsimp only [radius]; ring))
  have hcoord : |((z : W) : EuclideanSpace ℝ (Fin r)) i| ≤ radius := by
    have h : |((z : W) : EuclideanSpace ℝ (Fin r)) i| ≤ ‖z‖ := by
      change |(z : EuclideanSpace ℝ (Fin r)) i| ≤ ‖(z : EuclideanSpace ℝ (Fin r))‖
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ i
    exact h.trans hz
  change |((x : W) : EuclideanSpace ℝ (Fin r)) i - (tube.center : EuclideanSpace ℝ (Fin r)) i| ≤ radius at hcoord
  rw [← frame.integral_coordinates_apply x i] at hcoord
  obtain ⟨hl, hu⟩ := abs_le.mp hcoord
  have hlo : start ≤ frame.integralCoordinates x i + shift := by
    have hstart := Int.floor_le (center - radius)
    exact_mod_cast (show (start : ℝ) ≤ (frame.integralCoordinates x i : ℝ) + (shift : ℝ) by
      change (⌊center - radius⌋ : ℝ) ≤ _
      dsimp only [center] at hstart
      linarith)
  have hhi : frame.integralCoordinates x i + shift < finish := by
    have hfinish := Int.lt_floor_add_one (center + radius)
    exact_mod_cast (show (frame.integralCoordinates x i : ℝ) + (shift : ℝ) < (finish : ℝ) by
      dsimp only [finish]
      push_cast
      dsimp only [center] at hfinish
      linarith)
  rw [hN]
  omega

theorem own_index_exclusion_card
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (i : Fin r) (shift start : ℤ) (N : ℕ) (predicate : ℤ → Prop)
    (hc : 0 < c) (hthin : 2 * tube.P * (1 + (‖WithLp.toLp 2 v‖ + (r : ℝ) * c) / c) < 1)
    (hblock : ∀ x ∈ tube.bases, 0 ≤ frame.integralCoordinates x i + shift - start ∧
      frame.integralCoordinates x i + shift - start < (N : ℤ)) :
    (by classical exact (tube.bases.filter (fun x => predicate (frame.integralCoordinates x i + shift))).card) ≤
      (by classical exact ((Finset.range N).filter (fun k : ℕ => predicate (start + (k : ℤ)))).card) := by
  classical
  let k (x : frame.lattice) := (frame.integralCoordinates x i + shift - start).toNat
  have hk (x : frame.lattice) (hx : x ∈ tube.bases) :
      (k x : ℤ) = frame.integralCoordinates x i + shift - start :=
    Int.toNat_of_nonneg (hblock x hx).1
  apply Finset.card_le_card_of_injOn k
  · intro x hx
    obtain ⟨hx, hp⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have h := (hblock x hx).2
      rw [← hk x hx] at h
      exact_mod_cast h
    · rwa [hk x hx, show start + (frame.integralCoordinates x i + shift - start) =
        frame.integralCoordinates x i + shift by abel]
  · intro x hx y hy heq
    have hx := (Finset.mem_filter.mp hx).1
    have hy := (Finset.mem_filter.mp hy).1
    have he := congrArg (fun n : ℕ => (n : ℤ)) heq
    rw [hk x hx, hk y hy] at he
    have he' : frame.integralCoordinates x i = frame.integralCoordinates y i := by omega
    exact frame.own_index_injective_on_tube tube i hc hthin hx hy he'

theorem own_index_lower_on_tube
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (i : Fin r) (shift : ℤ) (hc : 0 < c) (hleft : 0 ≤ frame.time tube.center - tube.T)
    (x : frame.lattice) (hx : x ∈ tube.bases) :
    c * (frame.time tube.center - tube.T) -
        (‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed tube.center‖ +
          tube.P + |(shift : ℝ)|) ≤ (frame.integralCoordinates x i : ℝ) + (shift : ℝ) := by
  let W := integerColumnSpace frame.columns
  let phase := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
  have ht : |frame.time (x : W) - frame.time tube.center| ≤ tube.T := by
    simpa only [map_sub] using ((tube.physical x).mp hx).1
  have ht' : frame.time tube.center - tube.T ≤ frame.time (x : W) := by
    linarith [(abs_le.mp ht).1]
  have hp : ‖phase (x : W) - phase tube.center‖ ≤ tube.P := by
    simpa only [map_sub] using ((tube.physical x).mp hx).2
  have hp' : ‖phase (x : W)‖ ≤ ‖phase tube.center‖ + tube.P := by
    calc
      _ = ‖(phase (x : W) - phase tube.center) + phase tube.center‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans ((add_le_add hp le_rfl).trans_eq (add_comm _ _))
  have hyCoord : |(((phase (x : W) : W) : EuclideanSpace ℝ (Fin r)) i)| ≤
      ‖phase tube.center‖ + tube.P := by
    have hb : |(((phase (x : W) : W) : EuclideanSpace ℝ (Fin r)) i)| ≤ ‖phase (x : W)‖ := by
      change |(((phase (x : W) : W) : EuclideanSpace ℝ (Fin r)) i)| ≤
        ‖((phase (x : W) : W) : EuclideanSpace ℝ (Fin r))‖
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ i
    exact hb.trans hp'
  have hcoord : (frame.integralCoordinates x i : ℝ) =
      frame.time (x : W) * ((frame.speed : EuclideanSpace ℝ (Fin r)) i) +
      (((phase (x : W) : W) : EuclideanSpace ℝ (Fin r)) i) := by
    rw [frame.integral_coordinates_apply]
    have he : (x : W) = frame.time (x : W) • frame.speed + ((phase (x : W)) : W) := by
      change (x : W) = frame.time (x : W) • frame.speed + ((x : W) - frame.time (x : W) • frame.speed)
      abel
    exact congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin r)) i) he
  have hspeed : c * (frame.time tube.center - tube.T) ≤
      frame.time (x : W) * ((frame.speed : EuclideanSpace ℝ (Fin r)) i) := by
    rw [mul_comm c]
    exact mul_le_mul ht' (frame.speed_ge i) hc.le (hleft.trans ht')
  rw [hcoord]
  linarith [(abs_le.mp hyCoord).1, neg_abs_le (shift : ℝ)]

end Erdos269Proof.PrimeSpectralMeshFrame

namespace Erdos269Proof

open Filter

theorem eventually_forcing_shifted_cutoff_lower {C lower cutoffPower errorPower : ℝ}
    (hL : 0 < lower) (herr : errorPower < cutoffPower) :
    ∀ᶠ Y : ℝ in atTop, ∀ n : ℝ,
      lower * Y ^ cutoffPower - C * Y ^ errorPower ≤ n → (lower / 2) * Y ^ cutoffPower ≤ n := by
  filter_upwards [eventually_mul_rpow_lt_mul C (lower / 2) (half_pos hL) herr] with Y hY
  intro n hn
  linarith

end Erdos269Proof

end

/- Inlined local module MainFilterRowArcBudget. -/
section


/-! Terminal exceptional indices on an actual translated block. -/
namespace Erdos269Proof

open scoped Classical

theorem main_row_terminal_arc_block {ι Clock : Type*} [Fintype ι]
    (period : ι → ℝ) (ownPeriod : ℝ) (own : Clock → ℤ)
    (r : MainRowReturn ι Clock) (B : ι → MainFilterAxis) (j : ι)
    (m start : ℤ) (N : ℕ) {c : ℝ} {κ : ℕ}
    (htype : RotationFiniteType (ownPeriod / period j) κ c) (hκ : 0 < κ)
    (hε : |(m : ℝ) * (ownPeriod * own r.clock - period j * r.source j) / period j| ≤ 1) :
    let δ := (m : ℝ) * (ownPeriod * own r.clock - period j * r.source j) / period j
    (((Finset.range N).filter (fun k : ℕ => mainRowTerminalArc period ownPeriod own r B j m
        (start + (k : ℤ)) ≠ 0)).card : ℝ) ≤
      (mainRowTerminalOffsets B j m).card * (2 * (N : ℝ) * |δ| +
        3 * (1 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ))) := by
  dsimp only
  let V (a : {k : ι // k ≠ j} → ℤ) :=
    (ownPeriod * (start : ℝ) - (m : ℝ) * (B j).lower * period j -
      mainLogRow (fun k : {k : ι // k ≠ j} => period k) a) / period j
  have heq (k : ℕ) (a : {k : ι // k ≠ j} → ℤ) :
      (ownPeriod * ((start + (k : ℤ) : ℤ) : ℝ) - (m : ℝ) * (B j).lower * period j -
        mainLogRow (fun k : {k : ι // k ≠ j} => period k) a) / period j =
          V a + (k : ℝ) * (ownPeriod / period j) := by
    simp only [V, Int.cast_add, Int.cast_natCast, mul_add]
    ring
  let δ := (m : ℝ) * (ownPeriod * own r.clock - period j * r.source j) / period j
  have hArc (k : ℕ) : mainRowTerminalArc period ownPeriod own r B j m (start + (k : ℤ)) =
      ∑ a ∈ mainRowTerminalOffsets B j m,
        mainCeilingCrossing (V a + (k : ℝ) * (ownPeriod / period j)) δ := by
    simp only [mainRowTerminalArc, heq, δ]
  have hF : ((Finset.range N).filter (fun k : ℕ =>
      mainRowTerminalArc period ownPeriod own r B j m (start + (k : ℤ)) ≠ 0)) =
      (Finset.range N).filter (fun k : ℕ =>
        (∑ a ∈ mainRowTerminalOffsets B j m,
          mainCeilingCrossing (V a + (k : ℝ) * (ownPeriod / period j)) δ) ≠ 0) := by
    ext k
    simp only [Finset.mem_filter, hArc]
  rw [hF]
  exact main_terminal_rotation_bound (mainRowTerminalOffsets B j m) V htype hκ N δ hε

theorem main_row_terminal_offsets_cap {ι : Type*} [Fintype ι]
    {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (s : MainRowChart ι cap bands stepCap) (j : ι) (hb : ∀ k, k ≠ j → s.band k = some 0)
    (m : ℤ) (hm : 0 ≤ m) (hC : 0 ≤ cap 0) :
    ((mainRowTerminalOffsets s.box j m).card : ℤ) ≤
      (m * cap 0) ^ Fintype.card {k : ι // k ≠ j} := by
  letI : DecidableEq {k : ι // k ≠ j} := Classical.decEq _
  let L (k : {k : ι // k ≠ j}) := (s.box k).lower
  let U (k : {k : ι // k ≠ j}) := (s.box k).upper.getD (s.box k).lower
  have hwidth (k : {k : ι // k ≠ j}) : U k - L k ≤ cap 0 := by
    have hw := ((s.valid k).2 0 (hb k k.property)).2
    exact (le_max_left _ 0).trans hw
  change ((mainTerminalOffsets L U m).card : ℤ) ≤ _
  rw [mainTerminalOffsets, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod₀
  · intro k _
    positivity
  · intro k _
    by_cases h : L k ≤ U k
    · rw [Int.card_Ico_of_le _ _ (mul_le_mul_of_nonneg_left h hm), ← mul_sub]
      exact mul_le_mul_of_nonneg_left (hwidth k) hm
    · have hzero : Finset.Ico (m * L k) (m * U k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) hm
        obtain ⟨hz₁,hz₂⟩ := Finset.mem_Ico.mp hz
        omega
      simpa [hzero] using mul_nonneg hm hC

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingMainArc. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Count the actual terminal crossings on the common final tube. -/

namespace Erdos269Proof

open scoped Classical

noncomputable def forcingMainArcCoefficient (κ : ℕ) (c A B Coffset : ℝ) : ℝ :=
  Coffset * (2 * A * B + 3 * (1 / c ^ (1 / (κ : ℝ)) + 1) * (1 + A) ^ (1 - 1 / (κ : ℝ)))

theorem forcing_main_terminal_scaled_width {Y m period residual C M Q w α : ℝ}
    (hY : 0 < Y) (hp : 0 < period) (hm₀ : 0 ≤ m) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hm : m ≤ M * Y ^ α) (hR : |residual| ≤ C * Y ^ (-w)) (hpInv : period⁻¹ ≤ Q) :
    |m * residual / period| ≤ M * C * Q * Y ^ (-(w - α)) := by
  rw [abs_div, abs_of_pos hp, abs_mul, abs_of_nonneg hm₀, div_eq_mul_inv]
  calc
    _ ≤ ((M * Y ^ α) * (C * Y ^ (-w))) * period⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm hR (abs_nonneg _) (by positivity)) (by positivity)
    _ ≤ ((M * Y ^ α) * (C * Y ^ (-w))) * Q := mul_le_mul_of_nonneg_left hpInv (by positivity)
    _ = _ := by
      rw [show -(w - α) = α + -w by ring, Real.rpow_add hY]
      ring

theorem forcing_main_arc_power_bound {κ N offsets : ℕ} {Y c A B Coffset δ width loss saving : ℝ}
    (hY : 1 ≤ Y) (hκ : 0 < κ) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ Coffset)
    (hN : (N : ℝ) ≤ A * Y) (hδ : |δ| ≤ B * Y ^ (-width))
    (hoffset : (offsets : ℝ) ≤ Coffset * Y ^ loss)
    (hwidth : saving + loss ≤ width) (hrotation : saving + loss ≤ 1 / (κ : ℝ)) :
    (offsets : ℝ) * (2 * (N : ℝ) * |δ| +
       3 * (1 / c ^ (1 / (κ : ℝ)) + 1) * (1 + (N : ℝ)) ^ (1 - 1 / (κ : ℝ))) ≤
      forcingMainArcCoefficient κ c A B Coffset * Y ^ (1 - saving) := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hκ' : (1 : ℝ) ≤ κ := by exact_mod_cast (show 1 ≤ κ from hκ)
  let e : ℝ := 1 - 1 / (κ : ℝ)
  have he : 0 ≤ e := sub_nonneg.mpr ((div_le_one₀ (zero_lt_one.trans_le hκ')).mpr hκ')
  let K : ℝ := 3 * (1 / c ^ (1 / (κ : ℝ)) + 1)
  let A₁ := 2 * A * B
  let A₂ := K * (1 + A) ^ e
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA₁ : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have h₁ : 2 * (N : ℝ) * |δ| ≤ A₁ * Y ^ (1 - width) := by
    calc
      _ ≤ (2 * (A * Y)) * (B * Y ^ (-width)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hN (by norm_num)) hδ (abs_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [A₁]
        rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one]
        ring
  have h₂ : K * (1 + (N : ℝ)) ^ e ≤ A₂ * Y ^ e := by
    have hNY : 1 + (N : ℝ) ≤ (1 + A) * Y := by
      calc
        _ ≤ Y + A * Y := add_le_add hY hN
        _ = _ := by ring
    calc
      _ ≤ K * ((1 + A) * Y) ^ e :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hNY he) hK
      _ = _ := by rw [Real.mul_rpow (by positivity) hy.le]; dsimp only [A₂]; ring
  have hPow (b : ℝ) (hb : b ≤ 1 - saving) : Y ^ b ≤ Y ^ (1 - saving) :=
    Real.rpow_le_rpow_of_exponent_le hY hb
  calc
    _ ≤ (Coffset * Y ^ loss) * (A₁ * Y ^ (1 - width) + A₂ * Y ^ e) :=
      mul_le_mul hoffset (add_le_add h₁ h₂) (by positivity) (by positivity)
    _ = Coffset * (A₁ * Y ^ (1 - width + loss) + A₂ * Y ^ (e + loss)) := by
      rw [Real.rpow_add hy, Real.rpow_add hy]
      ring
    _ ≤ Coffset * (A₁ * Y ^ (1 - saving) + A₂ * Y ^ (1 - saving)) := by
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (hPow _ (by linarith)) hA₁)
        (mul_le_mul_of_nonneg_left (hPow _ (by dsimp only [e]; linarith)) hA₂)) hC
    _ = _ := by dsimp only [forcingMainArcCoefficient, A₁, A₂, e, K]; ring

theorem forcing_main_funded_terminal_offsets {ι : Type*} [Fintype ι]
    {A Y γ ε mExponent M : ℝ} {bands : ℕ} {stepCap : ℤ}
    (s : MainRowChart ι (mainFundedBandCap A Y γ ε) bands stepCap)
    (j : ι) (hb : ∀ k, k ≠ j → s.band k = some 0) (m : ℤ)
    (hY : 1 ≤ Y) (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hm : 0 ≤ m) (hmupper : (m : ℝ) ≤ M * Y ^ mExponent) :
    let d := Fintype.card {k : ι // k ≠ j}
    ((mainRowTerminalOffsets s.box j m).card : ℝ) ≤
      (M * (A + 1)) ^ d * Y ^ ((mExponent + γ) * (d : ℝ)) := by
  dsimp only
  let d := Fintype.card {k : ι // k ≠ j}
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hg : 1 ≤ Y ^ γ := Real.one_le_rpow hY hγ
  have hcap₀ : 0 ≤ mainFundedBandCap A Y γ ε 0 := Int.ceil_nonneg (by positivity)
  have hcap : (mainFundedBandCap A Y γ ε 0 : ℝ) ≤ (A + 1) * Y ^ γ := by
    simp only [mainFundedBandCap, mainRowBandExponent, Nat.cast_zero, zero_mul, add_zero]
    exact (Int.ceil_lt_add_one _).le.trans (by linarith)
  have hm₀ : (0 : ℝ) ≤ m := by exact_mod_cast hm
  have hb₀ : (0 : ℝ) ≤ mainFundedBandCap A Y γ ε 0 := by exact_mod_cast hcap₀
  have hcount : ((mainRowTerminalOffsets s.box j m).card : ℝ) ≤
      ((m : ℝ) * (mainFundedBandCap A Y γ ε 0 : ℝ)) ^ d := by
    exact_mod_cast main_row_terminal_offsets_cap s j hb m hm hcap₀
  calc
    _ ≤ _ := hcount
    _ ≤ ((M * Y ^ mExponent) * ((A + 1) * Y ^ γ)) ^ d :=
      pow_le_pow_left₀ (mul_nonneg hm₀ hb₀) (mul_le_mul hmupper hcap hb₀ (by positivity)) _
    _ = _ := by
      rw [show (M * Y ^ mExponent) * ((A + 1) * Y ^ γ) =
        (M * (A + 1)) * Y ^ (mExponent + γ) by rw [Real.rpow_add hY₀]; ring]
      rw [mul_pow, Real.rpow_mul_natCast hY₀.le]

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
variable (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)

theorem original_terminal_arc_bound {ι Clock : Type*} [Fintype ι]
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (row : Fin r) (eventOffset longOffset shortIndex unused : ℤ)
    (period : ι → ℝ) (ownPeriod : ℝ) (own : Clock → ℤ) (ret : MainRowReturn ι Clock)
    (B : ι → MainFilterAxis) (j : ι) (m : ℤ)
    {Y cf Atime Aphase Aerr Aoffset width loss σ : ℝ} {κ : ℕ}
    (hY : 1 ≤ Y) (hc : 0 < c) (hκ : 0 < κ)
    (hrotation : RotationFiniteType (ownPeriod / period j) κ cf)
    (hAt : 0 ≤ Atime) (hAp : 0 ≤ Aphase) (hAe : 0 ≤ Aerr) (hAo : 0 ≤ Aoffset)
    (hT : tube.T ≤ Atime * Y) (hP : tube.P ≤ Aphase * Y)
    (hthin : 2 * tube.P * (1 + (‖WithLp.toLp 2 v‖ + (r : ℝ) * c) / c) < 1) :
    let shift := eventOffset + longOffset - shortIndex + m * unused
    let δ := (m : ℝ) * (ownPeriod * own ret.clock - period j * ret.source j) / period j
    let A := 2 * ((‖WithLp.toLp 2 v‖ + (r : ℝ) * c) * Atime + Aphase) + 2
    |δ| ≤ 1 → |δ| ≤ Aerr * Y ^ (-width) →
    ((mainRowTerminalOffsets B j m).card : ℝ) ≤ Aoffset * Y ^ loss →
    σ + loss ≤ width → σ + loss ≤ 1 / (κ : ℝ) →
    ((tube.bases.filter (fun x => mainRowTerminalArc period ownPeriod own ret B j m
      (frame.integralCoordinates x row + shift) ≠ 0)).card : ℝ) ≤
      forcingMainArcCoefficient κ cf A Aerr Aoffset * Y ^ (1 - σ) := by
  dsimp only
  intro hδ hδ' hOff hw hr
  let shift := eventOffset + longOffset - shortIndex + m * unused
  let M := ‖WithLp.toLp 2 v‖ + (r : ℝ) * c
  let A := 2 * (M * Atime + Aphase) + 2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨start, N, hN, hblock⟩ := frame.own_index_block tube row shift
  have hN' : (N : ℝ) ≤ A * Y := calc
    _ ≤ _ := hN
    _ ≤ 2 * (M * (Atime * Y) + Aphase * Y) + 2 := by
      have hmt := mul_le_mul (frame.uniform_reference_bounds hc).2.1 hT tube.Tpos.le hM
      linarith only [hmt, hP]
    _ ≤ _ := by dsimp only [A]; nlinarith only [hY]
  have hcount := frame.own_index_exclusion_card tube row shift start N
    (fun n => mainRowTerminalArc period ownPeriod own ret B j m n ≠ 0) hc hthin hblock
  calc
    _ ≤ (((Finset.range N).filter (fun k : ℕ => mainRowTerminalArc period ownPeriod own ret B j m
        (start + (k : ℤ)) ≠ 0)).card : ℝ) := by
      apply Nat.cast_le.mpr
      convert hcount using 1 <;> apply congrArg Finset.card <;> ext k <;>
        simp only [Finset.mem_filter, shift]
    _ ≤ _ := (main_row_terminal_arc_block period ownPeriod own ret B j m start N hrotation hκ hδ).trans
      (forcing_main_arc_power_bound hY hκ hrotation.1 hA hAe hAo hN' hδ' hOff hw hr)

end PrimeSpectralMeshFrame

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingCombinedBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Normalize the original, slab, and deferred exclusions to one forcing population. -/

namespace Erdos269Proof

theorem forcing_original_exclusion_bound_in_volume {d : ℕ}
    {Y T w Δ a θ ω γ σ p cT cW CΔ C : ℝ}
    (hY : 1 ≤ Y) (hcT : 0 < cT) (hcW : 0 < cW) (hCΔ : 0 < CΔ) (hC : 0 ≤ C)
    (hT : cT * Y ^ (1 - θ) ≤ T) (hw : cW * Y ^ (-a - ω) ≤ w)
    (hΔ : 0 < Δ) (hΔupper : Δ ≤ CΔ * Y ^ γ)
    (hsaving : p + θ + (a + ω) * (d : ℝ) + γ ≤ σ) :
    C * Y ^ (1 - σ) ≤ (C * CΔ / (cT * cW ^ d)) * (T * w ^ d / Δ) * Y ^ (-p) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hw₀ : 0 < w := (mul_pos hcW (Real.rpow_pos_of_pos hY₀ _)).trans_le hw
  have hN : (cT * cW ^ d / CΔ) * Y ^ (1 - θ + (-a - ω) * (d : ℝ) - γ) ≤ T * w ^ d / Δ := by
    calc
      _ = (cT * Y ^ (1 - θ) * (cW * Y ^ (-a - ω)) ^ d) / (CΔ * Y ^ γ) := by
        rw [mul_pow, ← Real.rpow_mul_natCast hY₀.le, Real.rpow_sub hY₀, Real.rpow_add hY₀]
        field_simp [hCΔ.ne', (Real.rpow_pos_of_pos hY₀ γ).ne']
        <;> ring
      _ ≤ _ := by
        have hT₀ : 0 ≤ cT * Y ^ (1 - θ) := by positivity
        have hw' : 0 ≤ cW * Y ^ (-a - ω) := by positivity
        have hnum := mul_le_mul hT (pow_le_pow_left₀ hw' hw d) (pow_nonneg hw' d) (hT₀.trans hT)
        exact div_le_div₀ (mul_nonneg (hT₀.trans hT) (pow_nonneg hw₀.le d)) hnum hΔ hΔupper
  calc
    _ ≤ C * Y ^ (1 - θ + (-a - ω) * (d : ℝ) - γ + -p) := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY _) hC
      nlinarith only [hsaving]
    _ = (C * CΔ / (cT * cW ^ d)) *
        ((cT * cW ^ d / CΔ) * Y ^ (1 - θ + (-a - ω) * (d : ℝ) - γ)) * Y ^ (-p) := by
      rw [Real.rpow_add hY₀]
      field_simp [hCΔ.ne', hcT.ne', (pow_pos hcW d).ne']
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by positivity)) (by positivity)

theorem forcing_deferred_support_budget {G : Type*} (deleted : Finset G) (labels : ℕ)
    {Y N Cd p ξ : ℝ} (hY : 0 < Y) (hN : 0 ≤ N)
    (hlabels : (labels : ℝ) ≤ Cd * Y ^ ξ)
    (hdeleted : deleted.card ≤ labels * ⌊N / Y ^ p⌋₊) :
    (deleted.card : ℝ) ≤ Cd * N * Y ^ (-p + ξ) := by
  have hpow : 0 < Y ^ p := Real.rpow_pos_of_pos hY _
  have hfloor : (⌊N / Y ^ p⌋₊ : ℝ) ≤ N / Y ^ p := Nat.floor_le (div_nonneg hN hpow.le)
  have hcount : (deleted.card : ℝ) ≤ (labels : ℝ) * (⌊N / Y ^ p⌋₊ : ℝ) := by exact_mod_cast hdeleted
  calc
    _ ≤ (labels : ℝ) * (N / Y ^ p) := hcount.trans (mul_le_mul_of_nonneg_left hfloor (by positivity))
    _ ≤ (Cd * Y ^ ξ) * (N / Y ^ p) := mul_le_mul_of_nonneg_right hlabels (div_nonneg hN hpow.le)
    _ = _ := by rw [Real.rpow_add hY, Real.rpow_neg hY.le, div_eq_mul_inv]; ring

noncomputable def forcingActualBad {I G : Type*} (stages : Finset I)
    (guards : I → Finset G) (deferred original : Finset G) : Finset G := by
  classical
  exact (stages.biUnion guards) ∪ deferred ∪ original

theorem mem_forcingActualBad {I G : Type*} {stages : Finset I}
    {guards : I → Finset G} {deferred original : Finset G} {x : G} :
    x ∈ forcingActualBad stages guards deferred original ↔
      (∃ i ∈ stages, x ∈ guards i) ∨ x ∈ deferred ∨ x ∈ original := by
  classical
  simp only [forcingActualBad, Finset.mem_union, Finset.mem_biUnion, or_assoc]

theorem forcing_actual_bad_union_budget {I J G : Type*}
    (stages : Finset I) (guards : I → Finset G) (guardCoefficient : I → ℝ)
    (deferred : Finset G) (labels : Finset J) (originalAt : J → Finset G)
    {Y N p ξ Cd Co Clabels : ℝ} (hY : 1 ≤ Y) (hN : 0 ≤ N) (hξ : 0 ≤ ξ)
    (hg₀ : ∀ i ∈ stages, 0 ≤ guardCoefficient i) (hCo : 0 ≤ Co)
    (hg : ∀ i ∈ stages, ((guards i).card : ℝ) ≤ guardCoefficient i * Y ^ (-p) * N)
    (hd : (deferred.card : ℝ) ≤ Cd * N * Y ^ (-p + ξ))
    (hl : (labels.card : ℝ) ≤ Clabels * Y ^ ξ)
    (ho : ∀ j ∈ labels, ((originalAt j).card : ℝ) ≤ Co * N * Y ^ (-p)) :
    let original := (by classical exact labels.biUnion originalAt : Finset G)
    ((forcingActualBad stages guards deferred original).card : ℝ) ≤
      ((∑ i ∈ stages, guardCoefficient i) + Cd + Clabels * Co) * N * Y ^ (-p + ξ) := by
  classical
  dsimp only
  let original := labels.biUnion originalAt
  let guardSet := stages.biUnion guards
  let Cg := ∑ i ∈ stages, guardCoefficient i
  have hCg : 0 ≤ Cg := Finset.sum_nonneg hg₀
  have hguards : (guardSet.card : ℝ) ≤ Cg * Y ^ (-p) * N :=
    sourceChamber_total_deletions_power stages guards guardCoefficient hg
  have hy := Real.rpow_le_rpow_of_exponent_le hY (show -p ≤ -p + ξ by linarith)
  have hguards' : (guardSet.card : ℝ) ≤ Cg * N * Y ^ (-p + ξ) :=
    (hguards.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy hCg) hN)).trans_eq (by ring)
  have hOriginal : (original.card : ℝ) ≤ (Clabels * Co) * N * Y ^ (-p + ξ) :=
    forcing_actual_labels_union_bound labels originalAt (zero_lt_one.trans_le hY) hN hCo hl ho
  have hcard : (forcingActualBad stages guards deferred original).card ≤
      guardSet.card + deferred.card + original.card := by
    unfold forcingActualBad
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  calc
    _ ≤ (guardSet.card : ℝ) + deferred.card + original.card := by exact_mod_cast hcard
    _ ≤ Cg * N * Y ^ (-p + ξ) + Cd * N * Y ^ (-p + ξ) + (Clabels * Co) * N * Y ^ (-p + ξ) :=
      (add_le_add) (add_le_add hguards' hd) hOriginal
    _ = _ := by dsimp only [Cg]; ring

end Erdos269Proof

end
