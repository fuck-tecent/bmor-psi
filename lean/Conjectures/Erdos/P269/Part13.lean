import Conjectures.Erdos.P269.Part12
noncomputable section
/- Inlined local module SpectralMeshForcingPopulation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Turn the scale budgets into the integer inequalities used by the forcing selection. -/

namespace Erdos269Proof

open Filter

theorem forcing_floor_half_le {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) :=
  by linarith [Nat.lt_floor_add_one x]

theorem forcing_full_block_count {T T₀ : ℝ} (hT₀ : 0 < T₀) (hT : 4 * T₀ ≤ T) :
    T / (4 * T₀) ≤ (⌊T / (2 * T₀)⌋₊ : ℝ) ∧
      (⌊T / (2 * T₀)⌋₊ : ℝ) ≤ T / (2 * T₀) := by
  have hP : 0 < 2 * T₀ := by positivity
  have hQ : 2 ≤ T / (2 * T₀) := (le_div_iff₀ hP).mpr (by linarith)
  refine ⟨?_, Nat.floor_le (by linarith : 0 ≤ T / (2 * T₀))⟩
  rw [show T / (4 * T₀) = (T / (2 * T₀)) / 2 by ring]
  exact forcing_floor_half_le hQ

theorem forcing_block_retains_population {G I : Type*} [DecidableEq G]
    (blocks : Finset I) (sample : I → Finset G) (bad : Finset G)
    (hblocks : blocks.Nonempty)
    (hdisjoint : (blocks : Set I).PairwiseDisjoint sample)
    {M : ℝ} (hM : 0 ≤ M) (hpop : ∀ i ∈ blocks, M ≤ ((sample i).card : ℝ))
    (hbad : (bad.card : ℝ) ≤ (blocks.card : ℝ) * (M / 2)) :
    ∃ i ∈ blocks, M / 2 ≤ (((sample i) \ bad).card : ℝ) := by
  classical
  let removed := fun i => sample i ∩ bad
  have hdis : (blocks : Set I).PairwiseDisjoint removed := by
    intro i hi j hj hij
    exact (hdisjoint hi hj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum : (∑ i ∈ blocks, ((removed i).card : ℝ)) ≤ (bad.card : ℝ) := by
    rw [← Nat.cast_sum, ← Finset.card_biUnion hdis]
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro x hx
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hi).2
  by_contra! h
  have hremoved (i : I) (hi : i ∈ blocks) : M / 2 < ((removed i).card : ℝ) := by
    have heq : (((sample i) \ bad).card : ℝ) + ((removed i).card : ℝ) = ((sample i).card : ℝ) :=
      by exact_mod_cast (Finset.card_sdiff_add_card_inter (sample i) bad)
    linarith [h i hi, hpop i hi]
  have hstrict := Finset.sum_lt_sum_of_nonempty hblocks hremoved
  have hmono : (∑ _i ∈ blocks, M / 2) < (bad.card : ℝ) := hstrict.trans_le hsum
  exact hmono.not_ge (by simpa only [Finset.sum_const, nsmul_eq_mul] using hbad)

theorem eventually_forcing_energy_integer {d : ℕ}
    {a γ k CΓ CK c Cdouble Cshort : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hCΓ : 0 < CΓ) (hCK : 0 < CK)
    (hCd : 0 ≤ Cdouble) (hCs : 0 ≤ Cshort)
    (hmass : 1 - (10 * (d : ℝ) + 3) * a - γ > 0) (hprofile : 2 * k < a) :
    ∀ᶠ Y : ℝ in atTop, ∀ Γ K : ℝ, 0 < Γ → Γ ≤ CΓ * Y ^ γ → 0 < K → K ≤ CK * Y ^ k →
      let B₀ := Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Γ
      ∀ double short n : ℕ,
        (double : ℝ) ≤ Cdouble * B₀ → (short : ℝ) ≤ Cshort * B₀ * Y ^ (-a) →
        c * B₀ / K ≤ (n : ℝ) → double * (2 * (short + 1)) < n ^ 2 := by
  let C : ℝ := 2 * Cdouble * (Cshort + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_forcing_cell_mass (d := d) (a := a) (M := 1) hCΓ hmass,
    eventually_forcing_profile_square (M := C / c ^ 2) hCK hprofile] with Y hY hmassY hprof
  intro Γ K hΓ hΓub hK hKub
  dsimp only
  intro double short n hdouble hshort hn
  let B₀ := Y ^ (1 - 2 * a) * (Y ^ (-10 * a)) ^ d / Γ
  have hB : 0 < B₀ := div_pos (mul_pos (Real.rpow_pos_of_pos hY _)
    (pow_pos (Real.rpow_pos_of_pos hY _) d)) hΓ
  have ha' : 0 < Y ^ (-a) := Real.rpow_pos_of_pos hY _
  have hunit : 1 ≤ B₀ * Y ^ (-a) := (hmassY Γ hΓ hΓub).le
  have hleft : (short : ℝ) + 1 ≤ (Cshort + 1) * B₀ * Y ^ (-a) := by
    nlinarith [hunit, hshort]
  have hcoef := hprof K hK.le hKub
  have hcoef' : C * Y ^ (-a) < c ^ 2 / K ^ 2 := by
    have hpowC : 0 < c ^ 2 := sq_pos_of_pos hc
    have hpowK : 0 < K ^ 2 := sq_pos_of_pos hK
    apply (lt_div_iff₀ hpowK).mpr
    apply (div_lt_one₀ hpowC).mp
    convert hcoef using 1
    ring
  have hreal : (double : ℝ) * (2 * ((short : ℝ) + 1)) < (n : ℝ) ^ 2 := calc
    _ ≤ (Cdouble * B₀) * (2 * ((Cshort + 1) * B₀ * Y ^ (-a))) := by
      exact mul_le_mul hdouble
        (mul_le_mul_of_nonneg_left hleft (by norm_num)) (by positivity) (by positivity)
    _ = (C * Y ^ (-a)) * B₀ ^ 2 := by dsimp [C]; ring
    _ < (c ^ 2 / K ^ 2) * B₀ ^ 2 := mul_lt_mul_of_pos_right hcoef' (sq_pos_of_pos hB)
    _ = (c * B₀ / K) ^ 2 := by rw [div_pow, mul_pow]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hn _
  exact_mod_cast hreal

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingBlocks. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Disjoint interior tubes in all complete forcing time blocks. -/

namespace Erdos269Proof

theorem forcing_radius_after_finite_cuts {I : Type*}
    (cuts : Finset I) (loss factor : I → ℝ) {Y initial c exponent : ℝ}
    (hY : 0 < Y) (hc : 0 ≤ c)
    (hinitial : c * Y ^ exponent ≤ initial)
    (hlower : ∀ i ∈ cuts, Y ^ (-loss i) ≤ factor i)
    (hupper : ∀ i ∈ cuts, factor i ≤ 1) :
    c * Y ^ (exponent - ∑ i ∈ cuts, loss i) ≤ initial * ∏ i ∈ cuts, factor i ∧
      initial * ∏ i ∈ cuts, factor i ≤ initial := by
  have hinitial₀ : 0 ≤ initial := (mul_nonneg hc (Real.rpow_nonneg hY.le _)).trans hinitial
  have hf₀ (i) (hi : i ∈ cuts) : 0 ≤ factor i :=
    (Real.rpow_nonneg hY.le _).trans (hlower i hi)
  have hprod : Y ^ (-(∑ i ∈ cuts, loss i)) ≤ ∏ i ∈ cuts, factor i := by
    rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hY]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hY.le _) hlower
  constructor
  · rw [sub_eq_add_neg, Real.rpow_add hY, ← mul_assoc]
    exact mul_le_mul hinitial hprod (Real.rpow_nonneg hY.le _) hinitial₀
  · calc
      initial * (∏ i ∈ cuts, factor i) ≤ initial * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ hf₀ hupper) hinitial₀
      _ = initial := mul_one _

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def forcingBlockCenter (t : E →L[ℝ] ℝ) (u : E) (start T₀ : ℝ)
    {n : ℕ} (center : Fin n → t.toLinearMap.ker) (i : Fin n) : E :=
  (start + ((i.val : ℝ) + 1 / 2) * T₀) • u + (center i : E)

omit [FiniteDimensional ℝ E] in
theorem forcing_block_center_time (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (start T₀ : ℝ) {n : ℕ} (center : Fin n → t.toLinearMap.ker) (i : Fin n) :
    t (forcingBlockCenter t u start T₀ center i) =
      start + ((i.val : ℝ) + 1 / 2) * T₀ := by
  have hz : t (center i : E) = 0 := LinearMap.mem_ker.mp (center i).property
  simp [forcingBlockCenter, hu, hz]

theorem forcing_inner_block_tubes_disjoint (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (start : ℝ) {T₀ b : ℝ} (hT₀ : 0 < T₀) {n : ℕ}
    (center : Fin n → t.toLinearMap.ker) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint
      (fun i => sourceChamberPhysicalTube t u hu (forcingBlockCenter t u start T₀ center i)
        (T₀ / 4) b) := by
  intro i _ j _ hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi : |t x - t (forcingBlockCenter t u start T₀ center i)| ≤ T₀ / 4 := by
    simpa only [map_sub] using hx.1
  have hj : |t x - t (forcingBlockCenter t u start T₀ center j)| ≤ T₀ / 4 := by
    simpa only [map_sub] using hy.1
  rw [forcing_block_center_time t u hu] at hi hj
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hind : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr hlt
    have hdist := mul_le_mul_of_nonneg_right hind hT₀.le
    have hi' := (abs_le.mp hi).2
    have hj' := (abs_le.mp hj).1
    linarith
  · have hind : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by
      exact_mod_cast Nat.succ_le_iff.mpr hgt
    have hdist := mul_le_mul_of_nonneg_right hind hT₀.le
    have hi' := (abs_le.mp hi).1
    have hj' := (abs_le.mp hj).2
    linarith

theorem forcing_inner_block_tubes_in_window (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T T₀ b : ℝ} (hT : 0 ≤ T) (hT₀ : 0 < T₀)
    (center : Fin ⌊T / (2 * T₀)⌋₊ → t.toLinearMap.ker)
    (i : Fin ⌊T / (2 * T₀)⌋₊) (x : E)
    (hx : x ∈ sourceChamberPhysicalTube t u hu (forcingBlockCenter t u (T / 2) T₀ center i)
      (T₀ / 4) b) :
    T / 2 + (i.val : ℝ) * T₀ ≤ t x ∧ t x ≤ T / 2 + ((i.val : ℝ) + 1) * T₀ ∧
      T / 2 ≤ t x ∧ t x ≤ T := by
  have hi : |t x - (T / 2 + ((i.val : ℝ) + 1 / 2) * T₀)| ≤ T₀ / 4 := by
    simpa only [map_sub, forcing_block_center_time t u hu] using hx.1
  have hin : (i.val : ℝ) + 1 ≤ (⌊T / (2 * T₀)⌋₊ : ℝ) := by
    exact_mod_cast Nat.succ_le_iff.mpr i.isLt
  have hF : (⌊T / (2 * T₀)⌋₊ : ℝ) ≤ T / (2 * T₀) :=
    Nat.floor_le (div_nonneg hT (by positivity))
  have hplace : ((i.val : ℝ) + 1) * T₀ ≤ T / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * T₀ by positivity)).mp (hin.trans hF)
    linarith
  have h₀ := mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) hT₀.le
  obtain ⟨hlo, hhi⟩ := abs_le.mp hi
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingTubeMesh. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Uniform enumeration of translated forcing tubes in fixed time and phase coordinates. -/

open MeasureTheory

namespace Erdos269Proof

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

noncomputable def forcingTimePhaseCovolume (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) : ℝ :=
  let e := meshNormalizedCoordinates t u hu one_ne_zero one_ne_zero
  ZLattice.covolume (ZLattice.comap ℝ Γ e.symm.toLinearMap) /
    (2 * sourceChamberUnitPhaseVolume (Module.finrank ℝ t.toLinearMap.ker))

theorem forcing_time_phase_covolume_pos (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    0 < forcingTimePhaseCovolume Γ t u hu := by
  unfold forcingTimePhaseCovolume
  apply div_pos
  · exact ZLattice.covolume_pos _ volume
  · exact mul_pos (by norm_num) (sourceChamberUnitPhaseVolume_pos _)

theorem forcing_tube_population_eq (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (c : E)
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P) :
    sourceChamberTubePopulation Γ t u hu c T P =
      T * P ^ Module.finrank ℝ t.toLinearMap.ker / forcingTimePhaseCovolume Γ t u hu := by
  rw [sourceChamber_tube_population_in_coordinates Γ t u hu c hT hP zero_lt_one zero_lt_one]
  unfold forcingTimePhaseCovolume
  dsimp only
  simp only [div_one, div_div_eq_mul_div]
  ring

def ForcingTubeMesh (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) (T P : ℝ) : Prop :=
  ∃ (hT : 0 < T) (hP : 0 < P) (δ : ℝ),
    0 < δ ∧ (Module.finrank ℝ E : ℝ) * δ ≤ 1 / 2 ∧
      ∃ basis : Module.Basis (Fin (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)))) ℝ
        (WithLp 2 (ℝ × t.toLinearMap.ker)),
        Submodule.span ℤ (Set.range basis) =
          ZLattice.comap ℝ Γ (meshNormalizedCoordinates t u hu hT.ne' hP.ne').symm.toLinearMap ∧
        ∀ i, ‖basis i‖ ≤ δ

theorem forcing_tube_mesh_population (Γ : Submodule ℤ E) [DiscreteTopology Γ]
    [IsZLattice ℝ Γ] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T P : ℝ}
    (mesh : ForcingTubeMesh Γ t u hu T P) (c : E) :
    let d := Module.finrank ℝ t.toLinearMap.ker
    let s := Module.finrank ℝ E
    let N := T * P ^ d / forcingTimePhaseCovolume Γ t u hu
    ∃ points : Finset Γ,
      (∀ x : Γ, x ∈ points ↔ (x : E) ∈ sourceChamberPhysicalTube t u hu c T P) ∧
      (1 / 2 : ℝ) ^ s * N ≤ (points.card : ℝ) ∧
      (points.card : ℝ) ≤ (3 / 2 : ℝ) ^ s * N := by
  dsimp only
  obtain ⟨hT, hP, δ, hδ, hsmall, basis, hbasis, hshort⟩ := mesh
  obtain ⟨points, hmem, hlower, hupper⟩ := forcing_translated_lattice_box_mesh Γ t u hu hT hP
    basis hbasis hδ hshort (hsmall.trans (by norm_num)) c
  rw [forcing_tube_population_eq Γ t u hu c hT hP] at hlower hupper
  have hN : 0 ≤ T * P ^ Module.finrank ℝ t.toLinearMap.ker / forcingTimePhaseCovolume Γ t u hu :=
    div_nonneg (mul_nonneg hT.le (pow_nonneg hP.le _)) (forcing_time_phase_covolume_pos Γ t u hu).le
  refine ⟨points, hmem, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by linarith) _) hN).trans hlower
  · refine hupper.trans (mul_le_mul_of_nonneg_right ?_ hN)
    apply pow_le_pow_left₀
    · positivity
    · linarith

theorem forcing_phase_coordinate_on_direction (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    sourceChamberPhaseCoordinate t u hu u = 0 := by
  apply Subtype.ext
  change u - t u • u = 0
  simp [hu]

theorem forcing_phase_coordinate_on_kernel (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (y : t.toLinearMap.ker) :
    sourceChamberPhaseCoordinate t u hu (y : E) = y := by
  apply Subtype.ext
  change (y : E) - t (y : E) • u = y
  simp [show t (y : E) = 0 from LinearMap.mem_ker.mp y.property]

theorem forcing_phase_coordinate_center (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (a : ℝ) (y : t.toLinearMap.ker) :
    sourceChamberPhaseCoordinate t u hu (a • u + (y : E)) = y := by
  rw [map_add, map_smul, forcing_phase_coordinate_on_direction, smul_zero, zero_add,
    forcing_phase_coordinate_on_kernel]

theorem forcing_physical_tube_iff (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    (a : ℝ) (y : t.toLinearMap.ker) (T P : ℝ) (x : E) :
    x ∈ sourceChamberPhysicalTube t u hu (a • u + (y : E)) T P ↔
      |t x - a| ≤ T ∧ ‖sourceChamberPhaseCoordinate t u hu x - y‖ ≤ P := by
  have hy : t (y : E) = 0 := LinearMap.mem_ker.mp y.property
  simp only [sourceChamberPhysicalTube, Set.mem_ofPred_eq, map_sub, map_add, map_smul,
    hu, smul_eq_mul, mul_one, hy, add_zero, forcing_phase_coordinate_on_direction,
    forcing_phase_coordinate_on_kernel, smul_zero, zero_add]


end

end Erdos269Proof

end

/- Inlined local module SpectralMeshCovolume. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Polynomial control on the covolume of the integral lattice in a spectral subspace. -/

namespace Erdos269Proof

open Matrix
open scoped RealInnerProductSpace

set_option maxHeartbeats 2000000 in
theorem integer_column_lattice_covolume_bounds {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℤ) (hAi : Function.Injective A.mulVec)
    [MeasurableSpace (integerColumnSpace A)] [BorelSpace (integerColumnSpace A)]
    {B : ℝ} (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    let L := witnessIntegerLattice (integerColumnSpace A)
    1 ≤ ZLattice.covolume L ∧ ZLattice.covolume L ^ 2 ≤ meshGramDetBound r s B := by
  dsimp only
  let W := integerColumnSpace A
  let L := witnessIntegerLattice W
  have hlower : 1 ≤ ZLattice.covolume L := by
    apply covolume_ge_one_of_integral_isometry L W.subtypeₗᵢ
    intro x
    exact (mem_integerEuclideanLattice _).mp x.property
  refine ⟨hlower, ?_⟩
  obtain ⟨c, hc⟩ := integer_column_real_basis A hAi
  let L₀ := Submodule.span ℤ (Set.range c)
  let b : Module.Basis (Fin s) ℤ L₀ := c.restrictScalars ℤ
  let o := (stdOrthonormalBasis ℝ W).reindex (finCongr (integerColumnSpace_finrank A hAi))
  have hsub : L₀ ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change ((c j : W) : EuclideanSpace ℝ (Fin r)) ∈ integerEuclideanLattice (Fin r)
    rw [hc]
    exact (mem_integerEuclideanLattice _).mpr ⟨A.col j, rfl⟩
  have hvol := sublattice_covolume_ge L₀ L hsub
  let G := Aᵀ * A
  have hb (i : Fin s) : (b i : W) = c i := c.restrictScalars_apply ℤ i
  have hgram : Matrix.gram ℝ (fun i => (b i : W)) = G.map (Int.castRingHom ℝ) := by
    ext j k
    rw [Matrix.gram_apply, hb j, hb k]
    change ⟪((c j : W) : EuclideanSpace ℝ (Fin r)), ((c k : W) : EuclideanSpace ℝ (Fin r))⟫ =
      ((G j k : ℤ) : ℝ)
    rw [hc, hc, PiLp.inner_apply]
    simp only [Real.inner_apply, integerEuclideanCast_apply, PiLp.toLp_apply, Matrix.col_apply,
      G, Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
  have hbound : |(G.det : ℝ)| ≤ meshGramDetBound r s B := by
    have hentries (i j : Fin s) : |(G i j : ℝ)| ≤ (r : ℝ) * B ^ 2 := by
      simpa only [G, Matrix.transpose_transpose, Fintype.card_fin] using
        integer_gram_entry_bound Aᵀ (fun i j => hA j i) i j
    simpa only [meshGramDetBound, Fintype.card_fin] using integer_matrix_det_abs_upper G hentries
  calc
    ZLattice.covolume L ^ 2 ≤ ZLattice.covolume L₀ ^ 2 :=
      pow_le_pow_left₀ (ZLattice.covolume_pos L).le hvol _
    _ = (G.det : ℝ) := by rw [covolume_sq_eq_gram L₀ b o, hgram, ← integer_matrix_det_cast]
    _ ≤ _ := (le_abs_self _).trans hbound

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingCovolume. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Transfer the spectral covolume bound to the fixed forcing coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal NNReal

theorem lattice_covolume_comap_le_of_lipschitz {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : F ≃L[ℝ] E) (K : ℝ≥0) (hK : LipschitzWith K e.symm) :
    ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) ≤
      (K : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume L := by
  let b := Module.Free.chooseBasis ℤ L
  let Γ := ZLattice.comap ℝ L e.toLinearMap
  let bF := b.ofZLatticeComap ℝ L e.toLinearEquiv
  let D := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)
  let DF := ZSpan.fundamentalDomain (bF.ofZLatticeBasis ℝ Γ)
  have hfd : DF = e.symm '' D := by
    have hmap := Module.Basis.ofZLatticeBasis_comap ℝ L e b
    dsimp only [DF, D, bF, Γ]
    rw [hmap, ← ZSpan.map_fundamentalDomain]
    rfl
  have hc : ZLattice.covolume L = volume.real D :=
    ZLattice.covolume_eq_measure_fundamentalDomain L volume (ZLattice.isAddFundamentalDomain b volume)
  have hcf : ZLattice.covolume Γ = volume.real DF :=
    ZLattice.covolume_eq_measure_fundamentalDomain Γ volume (ZLattice.isAddFundamentalDomain bF volume)
  have hV := lipschitz_volume_image_le hK e.toLinearEquiv.finrank_eq.symm D
  have hD : volume D ≠ ∞ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have hfin : (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume D ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hD
  have hr := ENNReal.toReal_mono hfin hV
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal] at hr
  change ZLattice.covolume Γ ≤ (K : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume L
  rw [hcf, hc, hfd]
  exact hr

set_option maxHeartbeats 2000000 in
theorem forcing_coordinate_covolume_power {r s : ℕ}
    (A : Matrix (Fin r) (Fin s) ℤ) (hAi : Function.Injective A.mulVec)
    [MeasurableSpace (integerColumnSpace A)] [BorelSpace (integerColumnSpace A)]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : F ≃L[ℝ] integerColumnSpace A) (K : ℝ≥0) (hK : LipschitzWith K e.symm)
    {X B g μ τ γ : ℝ} (hX : 1 ≤ X)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (hGram : meshGramDetBound r s B ≤ X ^ g)
    (hKbound : (K : ℝ) ≤ X ^ μ) (hsmall : g + μ * (s : ℝ) ≤ τ * γ) :
    ZLattice.covolume (ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace A))
      e.toLinearMap) ≤ (X ^ τ) ^ γ := by
  let L := witnessIntegerLattice (integerColumnSpace A)
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  obtain ⟨hlow, hupp⟩ := integer_column_lattice_covolume_bounds A hAi hA
  have hvol : ZLattice.covolume L ≤ X ^ g := by
    calc
      _ ≤ ZLattice.covolume L ^ 2 := by
        rw [pow_two]
        exact le_mul_of_one_le_right (ZLattice.covolume_pos L).le hlow
      _ ≤ _ := hupp.trans hGram
  calc
    _ ≤ (K : ℝ) ^ s * ZLattice.covolume L := by
      have h := lattice_covolume_comap_le_of_lipschitz L e K hK
      rw [integerColumnSpace_finrank A hAi] at h
      exact h
    _ ≤ (X ^ μ) ^ s * X ^ g := mul_le_mul
      (pow_le_pow_left₀ K.coe_nonneg hKbound _) hvol (ZLattice.covolume_pos L).le
      (pow_nonneg (Real.rpow_nonneg hX₀.le _) _)
    _ = X ^ (g + μ * (s : ℝ)) := by
      rw [← Real.rpow_mul_natCast hX₀.le μ s, mul_comm, ← Real.rpow_add hX₀]
    _ ≤ X ^ (τ * γ) := Real.rpow_le_rpow_of_exponent_le hX hsmall
    _ = (X ^ τ) ^ γ := Real.rpow_mul hX₀.le _ _

end Erdos269Proof

end

/- Inlined local module SourcePolarityChamberSpectralBasis. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The chamber short basis in the actual spectral reference-time coordinates. -/

open Matrix

namespace Erdos269Proof

theorem sourceChamber_spectral_basis_at_radii {r m s : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (A : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin s) ℤ)
    (hD : Function.Injective D.mulVec) (hW : integerColumnSpace D = meshModeKernel A)
    (e : integerColumnSpace D ≃L[ℝ] F)
    (u : integerColumnSpace D) (v : EuclideanSpace ℝ (Fin r))
    {X B T P g H τ ℓ a C μ K : ℝ}
    (hX : 1 ≤ X) (hB : 0 ≤ B) (hDheight : ∀ i j, |(D i j : ℝ)| ≤ B)
    (hP : 0 < P) (hK₀ : 0 ≤ K) (he : ‖e.toContinuousLinearMap‖ ≤ K / P) (heu : ‖e u‖ ≤ T⁻¹)
    (hTscale : X ^ (τ * (1 - 4 * a)) ≤ T) (hPscale : X ^ (-(τ * C * a)) ≤ P)
    (hrX : (r : ℝ) ≤ X ^ μ) (htwoX : (2 : ℝ) ≤ X ^ μ)
    (hGram : meshGramDetBound r s B ≤ X ^ g) (hExtend : meshExtensionBound r s B ≤ X ^ g)
    (hK : K ≤ X ^ μ)
    (hclose : ∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ))
    (hspan : spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) =
      Submodule.span ℚ (Set.range (fun j => spectralIntCast (A.row j))))
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ) :
    let Y := X ^ τ
    let δ := latticeCoordinateConstantSum r / Y ^ (2 * a)
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F,
      Submodule.span ℤ (Set.range basis) =
        ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D)) e.symm.toLinearMap ∧
      0 < δ ∧ (∀ i, ‖basis i‖ ≤ δ) ∧
      (Module.finrank ℝ F : ℝ) * δ ≤ ((r : ℝ) * latticeCoordinateConstantSum r) / Y ^ (2 * a) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  obtain ⟨basis, hb, hshort⟩ := normalized_short_basis_on_spectral_scale A D hD hW e u v hX hB hDheight
    hP hK₀ he heu hTscale hPscale hrX htwoX hGram hExtend
    hK hclose hspan hheight htime herr
  have hdim : Module.finrank ℝ F ≤ r := by
    rw [← e.toLinearEquiv.finrank_eq]
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (integerColumnSpace D)
  have hp : 0 < (X ^ τ) ^ (2 * a) := by positivity
  have hpEq : X ^ (τ * (2 * a)) = (X ^ τ) ^ (2 * a) := Real.rpow_mul hXp.le _ _
  refine ⟨basis, hb, div_pos (latticeCoordinateConstantSum_pos r) hp, ?_, ?_⟩
  · intro i
    refine (hshort i).trans ?_
    rw [hpEq]
    exact div_le_div_of_nonneg_right (latticeCoordinateConstant_le_sum hdim) hp.le
  · rw [mul_div_assoc]
    have hdim' : (Module.finrank ℝ F : ℝ) ≤ (r : ℝ) := by exact_mod_cast hdim
    exact mul_le_mul_of_nonneg_right hdim'
      (div_nonneg (latticeCoordinateConstantSum_pos r).le hp.le)

end Erdos269Proof

end

/- Inlined local module SpectralMeshForcingSpectralData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The uniformly short forcing meshes and covolume of the actual spectral lattice. -/

namespace Erdos269Proof

open Filter Matrix MeasureTheory
open scoped NNReal

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

theorem eventually_forcing_spectral_mesh_small (r : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ Y : ℝ in atTop, ((r : ℝ) * latticeCoordinateConstantSum r) / Y ^ (2 * a) ≤ 1 / 2 := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_const_mul_rpow_lt (2 * ((r : ℝ) * latticeCoordinateConstantSum r))
      (show (0 : ℝ) < 2 * a by positivity)] with Y hY hsmall
  rw [Real.rpow_zero, mul_one] at hsmall
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hY _)).mpr (by linarith)

theorem forcing_spectral_mesh_in_window {r m s : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin s) ℤ)
    (hD : Function.Injective D.mulVec) (hW : integerColumnSpace D = meshModeKernel A)
    (columns : integerColumnSpace D ≃ₗᵢ[ℝ] E)
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hΓ : Γ = ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D))
      columns.symm.toLinearEquiv.toLinearMap)
    (v : EuclideanSpace ℝ (Fin r)) (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {X B g H τ ℓ a C μ : ℝ}
    (hX : 1 ≤ X) (hB : 0 ≤ B) (hDheight : ∀ i j, |(D i j : ℝ)| ≤ B)
    (hrX : (r : ℝ) ≤ X ^ μ) (htwoX : (2 : ℝ) ≤ X ^ μ)
    (hGram : meshGramDetBound r s B ≤ X ^ g) (hExtend : meshExtensionBound r s B ≤ X ^ g)
    (hK : ‖t‖ + 1 + ‖t‖ * ‖u‖ ≤ X ^ μ)
    (hclose : ∀ i, |v i - (columns.symm u : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ))
    (hspan : spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) =
      Submodule.span ℚ (Set.range (fun j => spectralIntCast (A.row j))))
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) / (X ^ τ) ^ (2 * a) ≤ 1 / 2) :
    ∀ T P : ℝ, (X ^ τ) ^ (1 - 4 * a) ≤ T → (X ^ τ) ^ (-C * a) ≤ P → P ≤ T →
      ForcingTubeMesh Γ t u hu T P := by
  intro T P hTscale hPscale hPT
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hY : 0 < X ^ τ := Real.rpow_pos_of_pos hX₀ _
  have hT : 0 < T := (Real.rpow_pos_of_pos hY _).trans_le hTscale
  have hP : 0 < P := (Real.rpow_pos_of_pos hY _).trans_le hPscale
  obtain ⟨hTscale', hPscale'⟩ := forcing_mesh_scales_at_spectral_parameter hX₀ hTscale hPscale
  let e := meshNormalizedCoordinates t u hu hT.ne' hP.ne'
  let spectralCoordinates := columns.toContinuousLinearEquiv.trans e
  let K := ‖t‖ + 1 + ‖t‖ * ‖u‖
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have he : ‖e.toContinuousLinearMap‖ ≤ K / P :=
    meshNormalizedCoordinates_opNorm_le t u hu hT hP hPT
  have hnorm : ‖spectralCoordinates.toContinuousLinearMap‖ ≤ K / P := by
    apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK₀ hP.le)
    intro x
    change ‖e (columns x)‖ ≤ (K / P) * ‖x‖
    rw [← columns.norm_map x]
    exact (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have heu : ‖spectralCoordinates (columns.symm u)‖ ≤ T⁻¹ := by
    change ‖e (columns (columns.symm u))‖ ≤ T⁻¹
    rw [columns.apply_symm_apply]
    exact (meshNormalizedCoordinates_time_norm t u hu hT hP).le
  obtain ⟨basis, hb, hδ, hshort, hη⟩ := sourceChamber_spectral_basis_at_radii A D hD hW
    spectralCoordinates (columns.symm u) v hX hB hDheight hP hK₀ hnorm heu hTscale' hPscale'
    hrX htwoX hGram hExtend hK hclose hspan hheight htime herr
  have hb' : Submodule.span ℤ (Set.range basis) = ZLattice.comap ℝ Γ e.symm.toLinearMap := by
    rw [hΓ, ZLattice.comap_comp]
    exact hb
  rw [← e.toLinearEquiv.finrank_eq] at hη
  exact ⟨hT, hP, _, hδ, hη.trans hsmall, basis, hb', hshort⟩

theorem forcing_spectral_normalized_covolume {r s : ℕ}
    (D : Matrix (Fin r) (Fin s) ℤ) (hD : Function.Injective D.mulVec)
    [MeasurableSpace (integerColumnSpace D)] [BorelSpace (integerColumnSpace D)]
    (columns : integerColumnSpace D ≃ₗᵢ[ℝ] E)
    (Γ : Submodule ℤ E) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (hΓ : Γ = ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D))
      columns.symm.toLinearEquiv.toLinearMap)
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {X B g μ τ γ : ℝ} (hX : 1 ≤ X) (hDheight : ∀ i j, |(D i j : ℝ)| ≤ B)
    (hGram : meshGramDetBound r s B ≤ X ^ g)
    (hK : ‖t‖ + 1 + ‖t‖ * ‖u‖ ≤ X ^ μ) (hsmall : g + μ * (s : ℝ) ≤ τ * γ) :
    forcingTimePhaseCovolume Γ t u hu ≤
      (2 * sourceChamberUnitPhaseVolume (Module.finrank ℝ t.toLinearMap.ker))⁻¹ * (X ^ τ) ^ γ := by
  let e := meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero
  let spectralCoordinates := columns.toContinuousLinearEquiv.trans e
  let K : ℝ≥0 := ⟨X ^ μ, Real.rpow_nonneg (zero_le_one.trans hX) _⟩
  have he : ‖e.toContinuousLinearMap‖ ≤ (K : ℝ) := by
    have h := meshNormalizedCoordinates_opNorm_le t u hu (T := 1) (P := 1)
      zero_lt_one zero_lt_one le_rfl
    exact (by simpa only [div_one] using h : ‖e.toContinuousLinearMap‖ ≤ ‖t‖ + 1 + ‖t‖ * ‖u‖).trans hK
  have hnorm : ‖spectralCoordinates.toContinuousLinearMap‖ ≤ (K : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
    intro x
    change ‖e (columns x)‖ ≤ (K : ℝ) * ‖x‖
    rw [← columns.norm_map x]
    exact (e.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
  have hLip : LipschitzWith K spectralCoordinates :=
    spectralCoordinates.toContinuousLinearMap.lipschitzWith_of_opNorm_le hnorm
  have hvol := forcing_coordinate_covolume_power D hD spectralCoordinates.symm K
    (by simpa only [ContinuousLinearEquiv.symm_symm] using hLip) hX hDheight hGram
    (show (K : ℝ) ≤ X ^ μ from le_rfl) hsmall
  have hcomap : ZLattice.comap ℝ Γ e.symm.toLinearMap =
      ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D))
        spectralCoordinates.symm.toLinearMap := by
    rw [hΓ, ZLattice.comap_comp] <;> rfl
  have hmass : 0 < 2 * sourceChamberUnitPhaseVolume (Module.finrank ℝ t.toLinearMap.ker) :=
    mul_pos (by norm_num) (sourceChamberUnitPhaseVolume_pos _)
  change ZLattice.covolume (ZLattice.comap ℝ Γ e.symm.toLinearMap) / _ ≤ _
  rw [← div_eq_inv_mul, hcomap]
  exact div_le_div_of_nonneg_right hvol hmass.le

end

end Erdos269Proof

end

/- Inlined local module SpectralPrimeForcingMesh. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The forcing lattice, reference clock, and tube normalization of a prime spectral frame. -/

namespace Erdos269Proof

open Filter

noncomputable def forcingCovolumeCoefficient (d : ℕ) : ℝ :=
  (2 * sourceChamberUnitPhaseVolume d)⁻¹

theorem forcing_covolume_coefficient_pos (d : ℕ) : 0 < forcingCovolumeCoefficient d :=
  inv_pos.mpr (mul_pos (by norm_num) (sourceChamberUnitPhaseVolume_pos d))

namespace PrimeSpectralMeshFrame

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}

noncomputable abbrev lattice (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    Submodule ℤ (integerColumnSpace frame.columns) :=
  witnessIntegerLattice (integerColumnSpace frame.columns)

noncomputable abbrev time (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    integerColumnSpace frame.columns →L[ℝ] ℝ :=
  meshReferenceTime (integerColumnSpace frame.columns) frame.speed ref

noncomputable abbrev phaseRank (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) : ℕ :=
  Module.finrank ℝ frame.time.toLinearMap.ker

noncomputable abbrev timePhaseCovolume (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) : ℝ :=
  forcingTimePhaseCovolume frame.lattice frame.time frame.speed frame.reference_time_speed

theorem ambient_rank (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    Module.finrank ℝ (integerColumnSpace frame.columns) = frame.dimension :=
  integerColumnSpace_finrank frame.columns frame.columns_injective

theorem dimension_le (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    frame.dimension ≤ r := by
  rw [← frame.ambient_rank]
  simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (integerColumnSpace frame.columns)

theorem phase_rank_succ (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    frame.phaseRank + 1 = frame.dimension := by
  let e := meshNormalizedCoordinates frame.time frame.speed frame.reference_time_speed
    (T := 1) (P := 1) one_ne_zero one_ne_zero
  have h := e.toLinearEquiv.finrank_eq
  rw [frame.ambient_rank, (WithLp.linearEquiv 2 ℝ (ℝ × frame.time.toLinearMap.ker)).finrank_eq,
    Module.finrank_prod, Module.finrank_self, add_comm] at h
  exact h.symm

theorem phase_rank_le (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    frame.phaseRank ≤ r := by
  have hd := frame.phase_rank_succ
  have hr := frame.dimension_le
  omega

theorem forcing_covolume_pos (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) :
    0 < frame.timePhaseCovolume :=
  forcing_time_phase_covolume_pos frame.lattice frame.time frame.speed frame.reference_time_speed

theorem forcing_tube_population (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (center : integerColumnSpace frame.columns) {T P : ℝ} (hT : 0 < T) (hP : 0 < P) :
    sourceChamberTubePopulation frame.lattice frame.time frame.speed frame.reference_time_speed center T P =
      T * P ^ frame.phaseRank / frame.timePhaseCovolume :=
  forcing_tube_population_eq frame.lattice frame.time frame.speed frame.reference_time_speed center hT hP

structure ForcingMesh (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (a C γ : ℝ) : Prop where
  covolume_le : frame.timePhaseCovolume ≤ forcingCovolumeCoefficient frame.phaseRank * (X ^ τ) ^ γ
  mesh : ∀ T P : ℝ, (X ^ τ) ^ (1 - 4 * a) ≤ T → (X ^ τ) ^ (-C * a) ≤ P → P ≤ T →
    ForcingTubeMesh frame.lattice frame.time frame.speed frame.reference_time_speed T P

theorem forcing_mesh (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    {a C γ : ℝ} (hX : 1 ≤ X)
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hcovolume : g + μ * (frame.dimension : ℝ) ≤ τ * γ)
    (hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) / (X ^ τ) ^ (2 * a) ≤ 1 / 2) :
    frame.ForcingMesh a C γ := by
  let W := integerColumnSpace frame.columns
  let columns := LinearIsometryEquiv.refl ℝ W
  have hΓ : frame.lattice = ZLattice.comap ℝ frame.lattice columns.symm.toLinearEquiv.toLinearMap := by
    ext z
    rfl
  refine ⟨?_, ?_⟩
  · exact forcing_spectral_normalized_covolume frame.columns frame.columns_injective
      columns frame.lattice hΓ frame.time frame.speed frame.reference_time_speed
      hX frame.columnHeight_bound frame.gramBound frame.reference_time_bound hcovolume
  · exact forcing_spectral_mesh_in_window frame.modes frame.columns frame.columns_injective
      frame.columns_span columns frame.lattice hΓ (WithLp.toLp 2 v) frame.time frame.speed
      frame.reference_time_speed hX frame.columnHeight_nonneg frame.columnHeight_bound frame.card_bound
      frame.two_bound frame.gramBound frame.extensionBound frame.reference_time_bound frame.speed_close
      frame.mode_span hheight htime herr hsmall

theorem forcing_mesh_at_dyadic {n : ℕ}
    (frame : PrimeSpectralMeshFrame v ref (spectralDyadic n) h H τ ℓ μ g c)
    {a C γ : ℝ}
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ)
    (hcovolume : g + μ * (frame.dimension : ℝ) ≤ τ * γ)
    (hsmall : ((r : ℝ) * latticeCoordinateConstantSum r) / (spectralDyadic n ^ τ) ^ (2 * a) ≤ 1 / 2) :
    frame.ForcingMesh a C γ :=
  frame.forcing_mesh (one_le_pow₀ (by norm_num)) hheight htime herr hcovolume hsmall

end PrimeSpectralMeshFrame

theorem spectralDyadic_rpow_tendsto {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun n => spectralDyadic n ^ τ) atTop atTop :=
  (tendsto_rpow_atTop hτ).comp spectralDyadic_tendsto

end Erdos269Proof

end

/- Inlined local module MainFilterPrimeFrame. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The normalized main mesh and terminal equality directions of a prime spectral frame. -/
namespace Erdos269Proof.PrimeSpectralMeshFrame

open scoped Classical

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}

noncomputable def mainMesh (F : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P) (hPT : P ≤ T) :
    MainMeshFrame (integerColumnSpace F.columns) F.time F.speed T P :=
  mainMeshFrameOf F.time F.speed F.reference_time_speed hT hP hPT

theorem mainMesh_hasBasis (F : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    {T P a C : ℝ} (hT : 0 < T) (hP : 0 < P) (hPT : P ≤ T)
    (hX : 1 ≤ X) (hTscale : (X ^ τ) ^ (1 - 4 * a) ≤ T)
    (hPscale : (X ^ τ) ^ (-C * a) ≤ P)
    (hheight : g + τ * (C + 2) * a + μ ≤ H) (htime : g + 6 * τ * a + μ ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * μ ≤ 2 * ℓ) :
    (F.mainMesh hT hP hPT).HasBasis F.lattice (X ^ (τ * (2 * a))) := by
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  rw [← Real.rpow_mul hX₀] at hTscale hPscale
  have hPscale' : X ^ (-(τ * C * a)) ≤ P := by
    convert hPscale using 2 <;> ring
  exact main_mesh_frame_short_basis_on_scale F.modes F.columns F.columns_injective F.columns_span
    F.speed (WithLp.toLp 2 v) ref (F.mainMesh hT hP hPT) hX F.columnHeight_nonneg
    F.columnHeight_bound hP hTscale hPscale' F.card_bound F.two_bound F.gramBound
    F.extensionBound F.reference_time_bound F.speed_close F.mode_span hheight htime herr

theorem mainTerminalDirection (F : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (hc : 0 < c) (i j : Fin r) :
    ∃ y : integerColumnSpace F.columns, ‖y‖ = 1 ∧ F.time y = 0 ∧
      mainModelPhase (integerColumnSpace F.columns) F.speed ref i y =
        mainModelPhase (integerColumnSpace F.columns) F.speed ref j y ∧
      ∃ k, mainModelPhase (integerColumnSpace F.columns) F.speed ref k y ≠ 0 := by
  let phase (k : Fin r) := mainModelPhase (integerColumnSpace F.columns) F.speed ref k
  have hsep : ∀ x, F.time x = 0 → (∀ k, phase k x = 0) → x = 0 := by
    intro x ht hp
    exact mainModelPhase_separates _ F.speed x ref
      (fun k => (hc.trans_le (F.speed_ge k)).ne') ht hp
  have hdim : 3 ≤ Module.finrank ℝ (integerColumnSpace F.columns) := by
    rw [F.ambient_rank]
    exact F.dimension_ge
  obtain ⟨y,hy,he,k,hk⟩ := main_pair_wall_direction F.time.toLinearMap
    (fun k => (phase k).toLinearMap) i j hsep hdim
  change F.time y = 0 at hy
  change phase i y = phase j y at he
  change phase k y ≠ 0 at hk
  have hy0 : y ≠ 0 := by
    intro hzero
    exact hk (by simp [hzero])
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨‖y‖⁻¹ • y, ?_, ?_, ?_, k, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · simp [map_smul, hy]
  · change phase i (‖y‖⁻¹ • y) = phase j (‖y‖⁻¹ • y)
    simp [map_smul, he]
  · change phase k (‖y‖⁻¹ • y) ≠ 0
    rw [map_smul, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hn.ne') hk

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module MainFilterPartitionBudget. -/
section


/-! The main clock partition fits the actual reference sample for large scales. -/
namespace Erdos269Proof

open Filter

theorem main_eventual_clock_partition_fits {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hp : ∀ i, 0 ≤ period i)
    (reference : ℝ) (href : 0 < reference)
    (container : ℝ → Finset ℤ) (bad threshold : ℝ → ℕ) (cells : ℝ → ℝ)
    {CU CM CB ε loss c₀ ν a₀ d : ℝ} (hε : 0 ≤ ε) (hc₀ : 0 ≤ c₀)
    (hcontainer : ∀ᶠ Y : ℝ in atTop, (container Y).card ≤ CU * Y)
    (hbad : ∀ᶠ Y : ℝ in atTop, (bad Y : ℝ) ≤ CM * Y ^ (1 - d * a₀))
    (hcells : ∀ᶠ Y : ℝ in atTop, 0 ≤ cells Y ∧ cells Y ≤ CB * Y ^ loss)
    (hthreshold : ∀ᶠ Y : ℝ in atTop, Y ^ (1 - ν) ≤ (threshold Y : ℝ))
    (hmargin : ε + loss + (Fintype.card ι : ℝ) * c₀ < d * a₀ - ν) :
    ∀ᶠ Y : ℝ in atTop,
      ((container Y).card : ℝ) * ((Y - Y / 2) / Y ^ (1 - ε) + 2) *
          (∏ i, (period i / Y ^ (-c₀) + 2)) * (bad Y : ℝ) * cells Y <
        ((mainReferenceSection reference Y).card : ℝ) * (threshold Y : ℝ) := by
  let Cphase := ∏ i, (period i + 2)
  let C := CU * 3 * Cphase * CM * CB
  let D := 1 / (4 * reference)
  have hD : 0 < D := div_pos zero_lt_one (mul_pos (by norm_num) href)
  have hlarge := main_eventual_quantile_budget (C := C) hD (Fintype.card ι) hmargin
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (4 * reference),
    hcontainer, hbad, hcells, hthreshold, hlarge] with Y hY hYref hU hM hB hK hstrict
  have hYpos : 0 < Y := zero_lt_one.trans_le hY
  have ht := main_time_partition_power (L := Y / 2) (U := Y) hY hε (by linarith)
  have hφ := main_phase_partition_power period hp hY hc₀
  have htime0 : 0 ≤ (Y - Y / 2) / Y ^ (1 - ε) + 2 :=
    (add_nonneg) (div_nonneg (by linarith) (Real.rpow_nonneg hYpos.le _)) (by norm_num)
  have hphase0 : 0 ≤ ∏ i, (period i / Y ^ (-c₀) + 2) :=
    Finset.prod_nonneg (fun i _ => add_nonneg
      (div_nonneg (hp i) (Real.rpow_nonneg hYpos.le _)) (by norm_num))
  have hpowers : Y * Y ^ ε * Y ^ (c₀ * (Fintype.card ι : ℝ)) *
      Y ^ (1 - d * a₀) * Y ^ loss =
        Y ^ (2 - d * a₀ + ε + loss + (Fintype.card ι : ℝ) * c₀) := by
    calc
      _ = Y ^ (1 : ℝ) * Y ^ ε * Y ^ (c₀ * (Fintype.card ι : ℝ)) *
            Y ^ (1 - d * a₀) * Y ^ loss := by simp
      _ = _ := by simp_rw [← Real.rpow_add hYpos]; ring_nf
  calc
    _ ≤ (CU * Y) * (3 * Y ^ ε) * (Cphase * Y ^ (c₀ * (Fintype.card ι : ℝ))) *
          (CM * Y ^ (1 - d * a₀)) * (CB * Y ^ loss) := by
      have h₁₀ := mul_nonneg ((Nat.cast_nonneg _).trans hU) (htime0.trans ht)
      have h₂₀ := mul_nonneg h₁₀ (hphase0.trans hφ)
      have h₃₀ := mul_nonneg h₂₀ ((Nat.cast_nonneg _).trans hM)
      have h₁ := mul_le_mul hU ht htime0 ((Nat.cast_nonneg _).trans hU)
      have h₂ := mul_le_mul h₁ hφ hphase0 h₁₀
      have h₃ := mul_le_mul h₂ hM (Nat.cast_nonneg _) h₂₀
      exact mul_le_mul h₃ hB.2 hB.1 h₃₀
    _ = C * Y ^ (2 - d * a₀ + ε + loss + (Fintype.card ι : ℝ) * c₀) := by
      rw [← hpowers]
      dsimp [C]
      ring
    _ < D * Y ^ (2 - ν) := hstrict
    _ ≤ _ := by
      have hS := main_reference_section_lower href hYref
      have hb : D * Y ^ (2 - ν) = (Y / (4 * reference)) * Y ^ (1 - ν) := by
        rw [show 2 - ν = 1 + (1 - ν) by ring, Real.rpow_add hYpos, Real.rpow_one]
        dsimp [D]
        ring
      rw [hb]
      exact mul_le_mul hS hK (Real.rpow_nonneg hYpos.le _) (Nat.cast_nonneg _)

end Erdos269Proof


end

/- Inlined local module MainFilterSourceWitness. -/
section



/-! Turning the signed slab witness into the complementary source displacement. -/
namespace Erdos269Proof

open scoped Classical

theorem main_log_row_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (z : ι → ℤ) (i : ι) :
    mainLogRow period z = (z i : ℝ) * period i +
      ∑ j ∈ Finset.univ.erase i, (z j : ℝ) * period j := by
  change (∑ j, (z j : ℝ) * period j) = _
  rw [add_comm, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

theorem main_signed_source_clock_residual {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (z clock : ι → ℤ) (i : ι) (hown : z i = clock i) :
    period i * (clock i : ℝ) -
        mainLogRow (fun j : {j : ι // j ≠ i} => period j) (fun j => -z j) =
      mainLogRow period z := by
  have hsum : (∑ j : {j : ι // j ≠ i}, (z j : ℝ) * period j) =
      ∑ j ∈ Finset.univ.erase i, (z j : ℝ) * period j := by
    apply Finset.sum_bij (fun j _ => j.val)
    · intro j hj
      exact Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩
    · intro a ha b hb hab
      exact Subtype.ext hab
    · intro j hj
      refine ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩
    · intro j hj
      rfl
  rw [main_log_row_split period z i, hown]
  change _ - (∑ j : {j : ι // j ≠ i}, ((-z j : ℤ) : ℝ) * period j) = _
  rw [mul_comm (clock i : ℝ) (period i)]
  simp only [Int.cast_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, hsum]

theorem main_eliminated_log_coefficient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (z : ι → ℤ) (i : ι) (hp : 0 < period i) :
    |(z i : ℝ)| ≤
      (|mainLogRow period z| + ∑ j ∈ Finset.univ.erase i, |(z j : ℝ) * period j|) / period i := by
  apply (le_div_iff₀ hp).mpr
  have heq : (z i : ℝ) * period i =
      mainLogRow period z - ∑ j ∈ Finset.univ.erase i, (z j : ℝ) * period j := by
    rw [main_log_row_split period z i, add_sub_cancel_right]
  calc
    _ = |(z i : ℝ) * period i| := by rw [abs_mul, abs_of_pos hp]
    _ ≤ _ := by
      rw [heq]
      exact (abs_sub _ _).trans (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)

end Erdos269Proof



end

/- Inlined local module MainFilterBands. -/
section


/-! The finite offset exponent grid and the strict margin for the main clock search. -/
namespace Erdos269Proof

noncomputable def mainOffsetExponent (b γ ε : ℝ) (k : ℕ) : ℝ :=
  max γ (b - (k : ℝ) * ε)

theorem main_offset_grid_start (b γ ε : ℝ) (h : γ ≤ b) :
    mainOffsetExponent b γ ε 0 = b := by
  simp [mainOffsetExponent, h]

theorem main_offset_grid_next (b γ ε : ℝ) (hε : 0 < ε) (k : ℕ) :
    mainOffsetExponent b γ ε (k + 1) = max γ (mainOffsetExponent b γ ε k - ε) := by
  by_cases h : γ ≤ b - (k : ℝ) * ε
  · have heq : b - ((k + 1 : ℕ) : ℝ) * ε = b - (k : ℝ) * ε - ε := by
      push_cast
      ring
    simp only [mainOffsetExponent, max_eq_right h, heq]
  · have hk : b - (k : ℝ) * ε ≤ γ := le_of_not_ge h
    have hnext : b - ((k + 1 : ℕ) : ℝ) * ε ≤ γ := by
      push_cast
      nlinarith
    rw [mainOffsetExponent, max_eq_left hnext, mainOffsetExponent, max_eq_left hk,
      max_eq_left (by linarith)]

theorem main_offset_grid_decreases (b γ ε : ℝ) (hε : 0 < ε) (k : ℕ)
    (hk : γ < mainOffsetExponent b γ ε k) :
    mainOffsetExponent b γ ε (k + 1) < mainOffsetExponent b γ ε k := by
  rw [main_offset_grid_next b γ ε hε k]
  exact max_lt_iff.mpr ⟨hk, sub_lt_self _ hε⟩

theorem main_offset_grid_bottom (b γ ε : ℝ) (hε : 0 < ε) :
    mainOffsetExponent b γ ε ⌈(b - γ) / ε⌉₊ = γ := by
  unfold mainOffsetExponent
  have h := (div_le_iff₀ hε).mp (Nat.le_ceil ((b - γ) / ε))
  exact max_eq_left (by linarith)

theorem main_filter_wide_margin (r : ℕ) {d a η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    let ν := d * a - η
    let a₀ := a - η / (4 * d)
    let ε := η / (100 * ((r : ℝ) + 1))
    0 < ε ∧ ∀ c ≤ (r : ℝ) * (ε + ε),
      ε + c + (r : ℝ) * ε < d * a₀ - ν := by
  dsimp
  let ε := η / (100 * ((r : ℝ) + 1))
  have hden : 0 < 100 * ((r : ℝ) + 1) := by positivity
  have hε : 0 < ε := div_pos hη hden
  refine ⟨hε, ?_⟩
  intro c hc
  change c ≤ (r : ℝ) * (ε + ε) at hc
  change ε + c + (r : ℝ) * ε < d * (a - η / (4 * d)) - (d * a - η)
  have heq : (100 * ((r : ℝ) + 1)) * ε = η := by
    dsimp [ε]
    rw [mul_div_cancel₀ _ (ne_of_gt hden)]
  have hbound : ε + c + (r : ℝ) * ε < 3 * η / 4 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hε.le]
  have hgap : d * (a - η / (4 * d)) - (d * a - η) = 3 * η / 4 := by
    field_simp [(ne_of_gt hd)]
    <;> ring
  rwa [hgap]

end Erdos269Proof

end

/- Inlined local module MainFilterRoster. -/
section



/-! One finite commuting clock roster for the entire signed shortening tree. -/
namespace Erdos269Proof

open scoped Classical

structure MainRosterTerm (Clock State : Type*) where
  source : State
  weight : ℤ
  outerWord : List Clock

def mainRosterOperator {Clock : Type*} (own : Clock → ℤ) (m : ℤ) (E : List Clock) :
    (ℤ → ℤ) →+ (ℤ → ℤ) where
  toFun := ownClockPacket (E.map (fun e => m * own e))
  map_zero' := by
    induction E with
    | nil => rfl
    | cons e E ih =>
      simp only [List.map_cons, ownClockPacket, ih]
      funext n
      simp [ownClockDifference]
  map_add' := ownClockPacket_add _

theorem main_roster_operator_append {Clock : Type*} (own : Clock → ℤ) (m : ℤ)
    (E F : List Clock) (f : ℤ → ℤ) :
    mainRosterOperator own m (E ++ F) f = mainRosterOperator own m E (mainRosterOperator own m F f) := by
  change ownClockPacket ((E ++ F).map _) f = _
  rw [List.map_append, ownClockPacket_append]
  rfl

theorem main_roster_operator_perm {Clock : Type*} (own : Clock → ℤ) (m : ℤ)
    {E F : List Clock} (h : E.Perm F) (f : ℤ → ℤ) :
    mainRosterOperator own m E f = mainRosterOperator own m F f :=
  ownClockPacket_perm (h.map (fun e => m * own e)) f

def mainRosterValue {Clock State : Type*} (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (m : ℤ) : List (MainRosterTerm Clock State) → ℤ → ℤ
  | [] => 0
  | a :: rest => a.weight • mainRosterOperator own m a.outerWord (err a.source m) +
      mainRosterValue own err m rest

def mainExtendTerms {Clock State : Type*} (E : List Clock) (w : ℤ) :
    List (MainRosterTerm Clock State) → List (MainRosterTerm Clock State) :=
  List.map (fun a => ⟨a.source, w * a.weight, E ++ a.outerWord⟩)

theorem main_roster_value_append {Clock State : Type*} (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (m : ℤ) (A B : List (MainRosterTerm Clock State)) :
    mainRosterValue own err m (A ++ B) =
      mainRosterValue own err m A + mainRosterValue own err m B := by
  induction A with
  | nil => simp [mainRosterValue]
  | cons a A ih => simp only [List.cons_append, mainRosterValue, ih, add_assoc]

theorem main_roster_value_extend {Clock State : Type*} (own : Clock → ℤ)
    (err : State → ℤ → ℤ → ℤ) (m w : ℤ) (E : List Clock) (A : List (MainRosterTerm Clock State)) :
    mainRosterValue own err m (mainExtendTerms E w A) =
      w • mainRosterOperator own m E (mainRosterValue own err m A) := by
  induction A with
  | nil => simp [mainExtendTerms, mainRosterValue]
  | cons a A ih =>
    simp only [mainExtendTerms, List.map_cons, mainRosterValue] at *
    rw [main_roster_operator_append, ih, map_add, map_zsmul, smul_add, mul_smul]

def mainChildrenValue {State : Type*} (f : State → ℤ → ℤ → ℤ) (m : ℤ) :
    List (ℤ × State) → ℤ → ℤ
  | [] => 0
  | a :: rest => a.1 • f a.2 m + mainChildrenValue f m rest

theorem main_merge_child_rosters {Clock State : Type*} (own : Clock → ℤ)
    (f err : State → ℤ → ℤ → ℤ) (children : List (ℤ × State)) (D : ℕ)
    (h : ∀ c ∈ children, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ D ∧ ∀ m : ℤ, 0 < m →
      mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ children.length * D ∧ ∀ m : ℤ, 0 < m →
      mainRosterOperator own m E (mainChildrenValue f m children) = mainRosterValue own err m A := by
  induction children with
  | nil => refine ⟨[], [], by simp, fun m _ => rfl⟩
  | cons c children ih =>
    obtain ⟨Ec, Ac, hEc, hc⟩ := h c List.mem_cons_self
    obtain ⟨Et, At, hEt, ht⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨Ec ++ Et, mainExtendTerms Et c.1 Ac ++ mainExtendTerms Ec 1 At, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro m hm
      rw [mainChildrenValue, map_add, map_zsmul, main_roster_value_append,
        main_roster_value_extend, main_roster_value_extend, one_smul]
      have hperm : (Ec ++ Et).Perm (Et ++ Ec) := List.perm_append_comm
      rw [main_roster_operator_perm own m hperm (f c.2 m),
        main_roster_operator_append, hc m hm, main_roster_operator_append, ht m hm]

theorem main_finite_clock_roster {Clock State : Type*}
    (own : Clock → ℤ) (f err : State → ℤ → ℤ → ℤ)
    (clock : State → Clock) (child : State → List (ℤ × State)) (rank : State → ℕ) (B : ℕ)
    (hchildren : ∀ s, (child s).length ≤ B ∧ ∀ c ∈ child s, rank c.2 < rank s)
    (hexact : ∀ s (m : ℤ), 0 < m →
      ownClockDifference (m * own (clock s)) (f s m) =
        err s m + mainChildrenValue f m (child s)) :
    ∀ s, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ (B + 1) ^ (rank s + 1) ∧ ∀ m : ℤ, 0 < m →
      mainRosterOperator own m E (f s m) = mainRosterValue own err m A := by
  intro s
  generalize hk : rank s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    have hc (c : ℤ × State) (hc : c ∈ child s) :
        ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
          E.length ≤ (B + 1) ^ k ∧ ∀ m : ℤ, 0 < m →
          mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A := by
      have hr : rank c.2 < k := hk ▸ (hchildren s).2 c hc
      obtain ⟨E, A, hE, hval⟩ := ih (rank c.2) hr c.2 rfl
      exact ⟨E, A, hE.trans (Nat.pow_le_pow_right (by omega) (by omega)), hval⟩
    obtain ⟨E, A, hE, hval⟩ := main_merge_child_rosters own f err (child s) ((B + 1) ^ k) hc
    refine ⟨E ++ [clock s], ⟨s, 1, E⟩ :: A, ?_, ?_⟩
    · have hd := hE.trans (Nat.mul_le_mul_right ((B + 1) ^ k) (hchildren s).1)
      have hpos : 0 < (B + 1) ^ k := Nat.pow_pos (by omega)
      rw [List.length_append, List.length_singleton, pow_succ', Nat.add_mul, Nat.one_mul]
      omega
    · intro m hm
      rw [main_roster_operator_append]
      have hstep : mainRosterOperator own m [clock s] (f s m) =
          err s m + mainChildrenValue f m (child s) := hexact s m hm
      rw [hstep, map_add, hval m hm]
      simp [mainRosterValue]

theorem main_banded_clock_roster {Clock State ι : Type*} [Fintype ι]
    (own : Clock → ℤ) (f err : State → ℤ → ℤ → ℤ)
    (clock : State → Clock) (child : State → List (ℤ × State))
    (band : State → ι → Option ℕ) (bands B : ℕ)
    (hcount : ∀ s, (child s).length ≤ B)
    (hstep : ∀ s, ∀ c ∈ child s, ∃ j : ι,
      (∀ k, k ≠ j → band c.2 k = band s k) ∧
      ((band s j = none ∧ band c.2 j = some bands) ∨
        ∃ v w, band s j = some v ∧ band c.2 j = some w ∧ w < v))
    (hexact : ∀ s (m : ℤ), 0 < m →
      ownClockDifference (m * own (clock s)) (f s m) =
        err s m + mainChildrenValue f m (child s)) :
    ∀ s, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ (B + 1) ^ ((∑ i, (band s i).getD (bands + 1)) + 1) ∧
      ∀ m : ℤ, 0 < m →
        mainRosterOperator own m E (f s m) = mainRosterValue own err m A := by
  let rank s := ∑ i, (band s i).getD (bands + 1)
  apply main_finite_clock_roster own f err clock child rank B _ hexact
  intro s
  refine ⟨hcount s, fun c hc => ?_⟩
  obtain ⟨j, hkeep, hdrop⟩ := hstep s c hc
  exact main_bands_descend bands (band s) (band c.2) j hkeep hdrop
end Erdos269Proof


end

/- Inlined local module MainFilterChildBands. -/
section


/-! Each exact axis child retains every other cap and fits the selected shorter band. -/
namespace Erdos269Proof

open scoped Classical

theorem main_axis_shift_keeps_cap (B : MainFilterAxis) (d : ℤ) :
    (B.shift d).upper.isSome = B.upper.isSome ∧ (B.shift d).width = B.width := by
  rcases B with ⟨l, _ | r⟩
  · simp [MainFilterAxis.shift, MainFilterAxis.width]
  · simp only [MainFilterAxis.shift, MainFilterAxis.width, Option.map_some, Option.getD_some,
      Option.isSome_some, true_and]
    congr 1
    omega

theorem main_axis_children_caps {ι : Type*} [DecidableEq ι]
    (d : ι → ℤ) (L : List ι) (hL : L.Nodup) (B : ι → MainFilterAxis)
    (child : ℤ × (ι → MainFilterAxis)) (hm : child ∈ mainAxisChildren d L B) :
    ∃ j ∈ L, (child.2 j).upper.isSome ∧ (child.2 j).width ≤ |d j| ∧
      ((B j).upper.isSome → (child.2 j).width ≤ (B j).width) ∧
      ∀ k, k ≠ j → (child.2 k).upper.isSome = (B k).upper.isSome ∧
        (child.2 k).width = (B k).width := by
  induction L generalizing B with
  | nil => simp [mainAxisChildren] at hm
  | cons a L ih =>
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hL
    have hstrip := main_axis_strip_width (B a) (d a)
    simp only [mainAxisChildren, List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · refine ⟨a, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · simpa only [Function.update_self] using hstrip.1
      · simpa only [Function.update_self] using hstrip.2.2.1
      · intro h
        simpa only [Function.update_self] using (hstrip.2.2.2.2 h).1
      · intro k hk
        simp [Function.update_of_ne hk]
    · refine ⟨a, List.mem_cons_self, ?_, ?_, ?_, ?_⟩
      · simpa only [Function.update_self] using hstrip.2.1
      · simpa only [Function.update_self] using hstrip.2.2.2.1
      · intro h
        simpa only [Function.update_self] using (hstrip.2.2.2.2 h).2
      · intro k hk
        simp [Function.update_of_ne hk]
    · let B' := Function.update B a ((B a).shift (d a))
      obtain ⟨j, hj, hjupper, hjwidth, hjold, hkeep⟩ := ih htail B' hm
      have hja : j ≠ a := by
        rintro rfl
        exact ha hj
      refine ⟨j, List.mem_cons_of_mem _ hj, hjupper, hjwidth, ?_, ?_⟩
      · simpa [B', Function.update_of_ne hja] using hjold
      · intro k hk
        have h₁ := hkeep k hk
        have h₂ : (B' k).upper.isSome = (B k).upper.isSome ∧
            (B' k).width = (B k).width := by
          by_cases hka : k = a
          · subst k
            simpa [B'] using main_axis_shift_keeps_cap (B a) (d a)
          · simp [B', Function.update_of_ne hka]
        exact ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem main_zero_axis_width_vanishes {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (B : ι → MainFilterAxis) (m : ℤ) (hm : 0 ≤ m) (t : ℝ)
    (j : ι) (r : ℤ) (hr : (B j).upper = some r) (hwidth : (B j).width = 0) :
    mainSourceCount period B m t = 0 := by
  have hrl : r ≤ (B j).lower := by
    unfold MainFilterAxis.width at hwidth
    rw [hr, Option.getD_some] at hwidth
    omega
  have hset : mainSourceSet period B m t = ∅ := by
    ext z
    constructor
    · intro hz
      have ha := hz.1 j
      have hu := ha.2 r (by simp [hr])
      have hb := mul_le_mul_of_nonneg_left hrl hm
      exact ((not_lt_of_ge (hb.trans ha.1)) hu).elim
    · simp
  simp [mainSourceCount, hset]

end Erdos269Proof

end

/- Inlined local module MainFilterRosterValid. -/
section


/-! The roster bounds every term's outerWord word and retains only selected clocks. -/
namespace Erdos269Proof

open scoped Classical

def mainRosterSupported {Clock State : Type*} (clock : State → Clock)
    (E : List Clock) (A : List (MainRosterTerm Clock State)) : Prop :=
  A.length = E.length ∧
    (∀ e ∈ E, ∃ s, clock s = e) ∧
    ∀ a ∈ A, a.outerWord.length ≤ E.length ∧ ∀ e ∈ a.outerWord, e ∈ E

theorem main_roster_supported_merge {Clock State : Type*} (clock : State → Clock)
    (E F : List Clock) (A B : List (MainRosterTerm Clock State)) (w : ℤ)
    (hA : mainRosterSupported clock E A) (hB : mainRosterSupported clock F B) :
    mainRosterSupported clock (E ++ F) (mainExtendTerms F w A ++ mainExtendTerms E 1 B) := by
  obtain ⟨hAcard, hE, hAterms⟩ := hA
  obtain ⟨hBcard, hF, hBterms⟩ := hB
  refine ⟨?_, ?_, ?_⟩
  · simp [mainExtendTerms, hAcard, hBcard]
  · intro e he
    exact (List.mem_append.mp he).elim (hE e) (hF e)
  · intro term ht
    rcases List.mem_append.mp ht with h | h
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨hh, hmem⟩ := hAterms a ha
      refine ⟨by simp only [List.length_append]; omega, ?_⟩
      intro e he
      exact List.mem_append.mpr ((List.mem_append.mp he).elim Or.inr (fun hx => Or.inl (hmem e hx)))
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      obtain ⟨hh, hmem⟩ := hBterms a ha
      refine ⟨by simp only [List.length_append]; omega, ?_⟩
      intro e he
      exact List.mem_append.mpr ((List.mem_append.mp he).elim Or.inl (fun hx => Or.inr (hmem e hx)))

theorem main_merge_supported_child_rosters {Clock State : Type*}
    (own : Clock → ℤ) (clock : State → Clock)
    (f err : State → ℤ → ℤ → ℤ) (children : List (ℤ × State)) (D : ℕ)
    (h : ∀ c ∈ children, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ D ∧ mainRosterSupported clock E A ∧ ∀ m : ℤ, 0 < m →
      mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A) :
    ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ children.length * D ∧ mainRosterSupported clock E A ∧
      ∀ m : ℤ, 0 < m →
      mainRosterOperator own m E (mainChildrenValue f m children) = mainRosterValue own err m A := by
  induction children with
  | nil => refine ⟨[], [], by simp, by simp [mainRosterSupported], fun m _ => rfl⟩
  | cons c children ih =>
    obtain ⟨Ec, Ac, hEc, hAc, hc⟩ := h c List.mem_cons_self
    obtain ⟨Et, At, hEt, hAt, ht⟩ := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    refine ⟨Ec ++ Et, mainExtendTerms Et c.1 Ac ++ mainExtendTerms Ec 1 At, ?_,
      main_roster_supported_merge clock Ec Et Ac At c.1 hAc hAt, ?_⟩
    · simp only [List.length_append, List.length_cons, Nat.add_mul, one_mul]
      omega
    · intro m hm
      rw [mainChildrenValue, map_add, map_zsmul, main_roster_value_append,
        main_roster_value_extend, main_roster_value_extend, one_smul]
      have hperm : (Ec ++ Et).Perm (Et ++ Ec) := List.perm_append_comm
      rw [main_roster_operator_perm own m hperm (f c.2 m),
        main_roster_operator_append, hc m hm, main_roster_operator_append, ht m hm]

theorem main_supported_clock_roster {Clock State : Type*}
    (own : Clock → ℤ) (f err : State → ℤ → ℤ → ℤ)
    (clock : State → Clock) (child : State → List (ℤ × State)) (rank : State → ℕ) (B : ℕ)
    (hchildren : ∀ s, (child s).length ≤ B ∧ ∀ c ∈ child s, rank c.2 < rank s)
    (hexact : ∀ s (m : ℤ), 0 < m →
      ownClockDifference (m * own (clock s)) (f s m) =
        err s m + mainChildrenValue f m (child s)) :
    ∀ s, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ (B + 1) ^ (rank s + 1) ∧ mainRosterSupported clock E A ∧
      ∀ m : ℤ, 0 < m →
        mainRosterOperator own m E (f s m) = mainRosterValue own err m A := by
  intro s
  generalize hk : rank s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    have hc (c : ℤ × State) (hc : c ∈ child s) :
        ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
          E.length ≤ (B + 1) ^ k ∧ mainRosterSupported clock E A ∧ ∀ m : ℤ, 0 < m →
          mainRosterOperator own m E (f c.2 m) = mainRosterValue own err m A := by
      have hr : rank c.2 < k := hk ▸ (hchildren s).2 c hc
      obtain ⟨E, A, hE, ht, hval⟩ := ih (rank c.2) hr c.2 rfl
      exact ⟨E, A, hE.trans (Nat.pow_le_pow_right (by omega) (by omega)), ht, hval⟩
    obtain ⟨E, A, hE, hA, hval⟩ :=
      main_merge_supported_child_rosters own clock f err (child s) ((B + 1) ^ k) hc
    refine ⟨E ++ [clock s], ⟨s, 1, E⟩ :: A, ?_, ?_, ?_⟩
    · have hd := hE.trans (Nat.mul_le_mul_right ((B + 1) ^ k) (hchildren s).1)
      have hpos : 0 < (B + 1) ^ k := Nat.pow_pos (by omega)
      rw [List.length_append, List.length_singleton, pow_succ', Nat.add_mul, Nat.one_mul]
      omega
    · obtain ⟨hcard, hclock, hterm⟩ := hA
      refine ⟨by simp [hcard], ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hclock e he
        · exact ⟨s, (List.mem_singleton.mp he).symm⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨by simp, fun e he => List.mem_append.mpr (Or.inl he)⟩
        · refine ⟨(hterm a ha).1.trans (by simp), fun e he =>
            List.mem_append.mpr (Or.inl ((hterm a ha).2 e he))⟩
    · intro m hm
      rw [main_roster_operator_append]
      have hstep : mainRosterOperator own m [clock s] (f s m) =
          err s m + mainChildrenValue f m (child s) := hexact s m hm
      rw [hstep, map_add, hval m hm]
      simp [mainRosterValue]

theorem main_supported_banded_clock_roster {Clock State ι : Type*} [Fintype ι]
    (own : Clock → ℤ) (f err : State → ℤ → ℤ → ℤ)
    (clock : State → Clock) (child : State → List (ℤ × State))
    (band : State → ι → Option ℕ) (bands B : ℕ)
    (hcount : ∀ s, (child s).length ≤ B)
    (hstep : ∀ s, ∀ c ∈ child s, ∃ j : ι,
      (∀ k, k ≠ j → band c.2 k = band s k) ∧
      ((band s j = none ∧ band c.2 j = some bands) ∨
        ∃ v w, band s j = some v ∧ band c.2 j = some w ∧ w < v))
    (hexact : ∀ s (m : ℤ), 0 < m →
      ownClockDifference (m * own (clock s)) (f s m) =
        err s m + mainChildrenValue f m (child s)) :
    ∀ s, ∃ E : List Clock, ∃ A : List (MainRosterTerm Clock State),
      E.length ≤ (B + 1) ^ ((∑ i, (band s i).getD (bands + 1)) + 1) ∧
      mainRosterSupported clock E A ∧ ∀ m : ℤ, 0 < m →
        mainRosterOperator own m E (f s m) = mainRosterValue own err m A := by
  let rank s := ∑ i, (band s i).getD (bands + 1)
  apply main_supported_clock_roster own f err clock child rank B _ hexact
  intro s
  refine ⟨hcount s, fun c hc => ?_⟩
  obtain ⟨j, hkeep, hdrop⟩ := hstep s c hc
  exact main_bands_descend bands (band s) (band c.2) j hkeep hdrop
end Erdos269Proof


end

/- Inlined local module MainFilterBandSelection. -/
section


/-! Assigning each actual shorter strip its next nominal cap. -/
namespace Erdos269Proof

open scoped Classical

def mainBandBoxValid {ι : Type*} (cap : ℕ → ℤ) (bands : ℕ)
    (box : ι → MainFilterAxis) (band : ι → Option ℕ) : Prop :=
  ∀ j, (box j).upper.isSome = (band j).isSome ∧
    ∀ v, band j = some v → v ≤ bands ∧ (box j).width ≤ cap v

def mainBandNext (bands : ℕ) (v : Option ℕ) : ℕ :=
  v.elim bands (fun k => k - 1)

theorem main_axis_child_assign_band {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cap : ℕ → ℤ) (bands : ℕ) (B : ι → MainFilterAxis) (band : ι → Option ℕ)
    (hvalid : mainBandBoxValid cap bands B band)
    (d : ι → ℤ) (hshift : ∀ j, |d j| ≤ cap (mainBandNext bands (band j)))
    (hbottom : ∀ j, band j = some 0 → d j = 0)
    (L : List ι) (hL : L.Nodup) (child : ℤ × (ι → MainFilterAxis))
    (hm : child ∈ mainAxisChildren d L B) :
    (∀ (period : ι → ℝ) (m : ℤ), 0 ≤ m → ∀ t : ℝ, mainSourceCount period child.2 m t = 0) ∨
    ∃ band' : ι → Option ℕ, mainBandBoxValid cap bands child.2 band' ∧
      (∑ j, (band' j).getD (bands + 1)) < ∑ j, (band j).getD (bands + 1) := by
  obtain ⟨j, _, hu, hw, _, hother⟩ := main_axis_children_caps d L hL B child hm
  let next := mainBandNext bands (band j)
  let band' := Function.update band j (some next)
  have hkeep k (hk : k ≠ j) : band' k = band k := Function.update_of_ne hk _ _
  have hband' : band' j = some next := Function.update_self _ _ _
  have hvalid' (hn : next ≤ bands) : mainBandBoxValid cap bands child.2 band' := by
    intro k
    by_cases hk : k = j
    · subst k
      refine ⟨by simpa [hband'] using hu, fun v h => ?_⟩
      have he : next = v := Option.some.inj (hband'.symm.trans h)
      subst v
      exact ⟨hn, hw.trans (hshift j)⟩
    · refine ⟨(hother k hk).1.trans ?_, ?_⟩
      · rw [hkeep k hk]
        exact (hvalid k).1
      · intro v hv
        have hbox := (hvalid k).2 v ((hkeep k hk).symm.trans hv)
        exact ⟨hbox.1, (hother k hk).2.trans_le hbox.2⟩
  cases hj : band j with
  | none =>
    have hn : next = bands := by simp [next, mainBandNext, hj]
    refine Or.inr ⟨band', hvalid' hn.le, ?_⟩
    exact main_bands_descend bands band band' j hkeep (Or.inl ⟨hj, hband'.trans (congrArg some hn)⟩)
  | some i =>
    cases i with
    | zero =>
      refine Or.inl (fun period m hm t => ?_)
      have hw0 : (child.2 j).width = 0 := by
        rw [hbottom j hj, abs_zero] at hw
        exact le_antisymm hw (le_max_right _ _)
      cases hupper : (child.2 j).upper with
      | none => simp [hupper] at hu
      | some r => exact main_zero_axis_width_vanishes period child.2 m hm t j r hupper hw0
    | succ i =>
      have hn : next = i := by simp [next, mainBandNext, hj]
      have hi := ((hvalid j).2 _ hj).1
      refine Or.inr ⟨band', hvalid' (hn.le.trans (Nat.le_of_succ_le hi)), ?_⟩
      apply main_bands_descend bands band band' j hkeep
      exact Or.inr ⟨i + 1, i, hj, hband'.trans (congrArg some hn), Nat.lt_succ_self i⟩

end Erdos269Proof


end

/- Inlined local module MainFilterRowBandFunding. -/
section




/-! Explicit power caps and bin funding for every nominal band of the original row. -/
namespace Erdos269Proof

open scoped Classical

def mainRowBandExponent (γ ε : ℝ) (k : ℕ) : ℝ := γ + k * ε

noncomputable def mainFundedBandCap (A Y γ ε : ℝ) (k : ℕ) : ℤ :=
  ⌈A * Y ^ mainRowBandExponent γ ε k⌉

noncomputable def mainFundedSlabRadius (A Y γ ε : ℝ) (v : Option ℕ) : ℤ :=
  v.elim ⌈A * Y⌉ (mainFundedBandCap A Y γ ε)

noncomputable def mainFundedBinWidth (Y γ ε : ℝ) (bands : ℕ) (v : Option ℕ) : ℝ :=
  if v = some 0 then 1 / 4
  else Y ^ mainRowBandExponent γ ε (mainBandNext bands v)

theorem main_funded_slab_nonneg {A Y γ ε : ℝ} (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (v : Option ℕ) : 0 ≤ mainFundedSlabRadius A Y γ ε v := by
  cases v with
  | none => exact Int.ceil_nonneg (mul_nonneg hA hY)
  | some k => exact Int.ceil_nonneg (mul_nonneg hA (Real.rpow_nonneg hY _))

theorem main_funded_bin_pos {Y γ ε : ℝ} (hY : 0 < Y) (bands : ℕ) (v : Option ℕ) :
    0 < mainFundedBinWidth Y γ ε bands v := by
  unfold mainFundedBinWidth
  split
  · norm_num
  · exact Real.rpow_pos_of_pos hY _

theorem main_funded_bin_cost {A Y γ ε : ℝ} (hA : 0 ≤ A) (hY : 1 ≤ Y)
    (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (bands : ℕ)
    (htop : mainRowBandExponent γ ε bands = 1 - ε) (v : Option ℕ) :
    (2 * (mainFundedSlabRadius A Y γ ε v : ℝ)) / mainFundedBinWidth Y γ ε bands v + 2 ≤
      (8 * A + 10) * Y ^ (γ + ε) := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hB : 0 ≤ 8 * A + 10 := by linarith
  have hεpow : 1 ≤ Y ^ ε := Real.one_le_rpow hY hε
  have hγpow : 1 ≤ Y ^ γ := Real.one_le_rpow hY hγ
  have hupper₁ : Y ^ ε ≤ Y ^ (γ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hupper₂ : Y ^ γ ≤ Y ^ (γ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hbound (X Z : ℝ) (hX : 0 < X) (hZ : 1 ≤ Z) (hXZ : X / Z = Y ^ ε) :
      (2 * (⌈A * X⌉ : ℝ)) / Z + 2 ≤ (8 * A + 10) * Y ^ (γ + ε) := by
    have hceil := (Int.ceil_lt_add_one (A * X)).le
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hceil
      (by norm_num : (0 : ℝ) ≤ 2)) (zero_le_one.trans hZ)
    have hZinv : (2 : ℝ) / Z ≤ 2 :=
      (div_le_iff₀ (zero_lt_one.trans_le hZ)).mpr (by linarith)
    have heq : 2 * (A * X + 1) / Z = 2 * A * (X / Z) + 2 / Z := by ring
    rw [heq, hXZ] at hdiv
    calc
      _ ≤ (2 * A + 4) * Y ^ ε := by nlinarith
      _ ≤ (8 * A + 10) * Y ^ ε := by
        exact mul_le_mul_of_nonneg_right (by linarith) (le_trans zero_le_one hεpow)
      _ ≤ _ := mul_le_mul_of_nonneg_left hupper₁ hB
  cases v with
  | none =>
    change 2 * (⌈A * Y⌉ : ℝ) / (Y ^ mainRowBandExponent γ ε bands) + 2 ≤ _
    rw [htop]
    apply hbound Y _ hY₀
    · exact Real.one_le_rpow hY (by
        have h : 0 ≤ mainRowBandExponent γ ε bands := by
          exact add_nonneg hγ (mul_nonneg (Nat.cast_nonneg _) hε)
        rwa [htop] at h)
    · calc
        _ = Y ^ (1 : ℝ) / Y ^ (1 - ε) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hY₀]; congr 1 <;> ring
  | some k =>
    cases k with
    | zero =>
      simp only [mainFundedBinWidth, ite_true, mainFundedSlabRadius, Option.elim_some,
        mainFundedBandCap, mainRowBandExponent, Nat.cast_zero, zero_mul, add_zero]
      have hceil := (Int.ceil_lt_add_one (A * Y ^ γ)).le
      calc
        _ ≤ (8 * A + 10) * Y ^ γ := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hupper₂ hB
    | succ k =>
      simp only [mainFundedSlabRadius, Option.elim_some, mainFundedBinWidth, Option.some.injEq,
        Nat.succ_ne_zero, ite_false, mainBandNext, Nat.add_one_sub_one, mainFundedBandCap]
      apply hbound (Y ^ mainRowBandExponent γ ε (k + 1)) (Y ^ mainRowBandExponent γ ε k)
      · exact Real.rpow_pos_of_pos hY₀ _
      · exact Real.one_le_rpow hY (add_nonneg hγ (mul_nonneg (Nat.cast_nonneg _) hε))
      · rw [← Real.rpow_sub hY₀]
        congr 1
        simp only [mainRowBandExponent, Nat.cast_succ]
        ring

theorem main_funded_bin_step {A Y γ ε : ℝ} (hA : 2 ≤ A) (hY : 1 ≤ Y)
    (bands : ℕ) (v : Option ℕ) (z : ℤ)
    (hz : |(z : ℝ)| ≤ 2 * mainFundedBinWidth Y γ ε bands v) :
    |z| ≤ mainFundedBandCap A Y γ ε (mainBandNext bands v) ∧
      (v = some 0 → z = 0) := by
  by_cases h : v = some 0
  · have hz' : |(z : ℝ)| < 1 := by
      simp [mainFundedBinWidth, h] at hz
      linarith
    have hz0 : z = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hz')
    simp [hz0, mainFundedBandCap, Int.ceil_nonneg
      (mul_nonneg (by linarith : 0 ≤ A) (Real.rpow_nonneg (zero_le_one.trans hY) _))]
  · refine ⟨?_, fun h' => (h h').elim⟩
    unfold mainFundedBandCap
    rw [mainFundedBinWidth, ite_eq_right h] at hz
    have hb := hz.trans (mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (zero_le_one.trans hY) _))
    exact_mod_cast hb.trans (Int.le_ceil _)

end Erdos269Proof



end

/- Inlined local module MainFilterRowOrigins. -/
section


/-! The chart bounds propagate along actual free-axis and strip changes. -/
namespace Erdos269Proof

def MainFilterAxis.EndpointsWithin (B : MainFilterAxis) (H : ℤ) : Prop :=
  |B.lower| ≤ H ∧ ∀ u ∈ B.upper, |u| ≤ H

theorem main_endpoints_mono {B : MainFilterAxis} {H K : ℤ}
    (hB : B.EndpointsWithin H) (h : H ≤ K) : B.EndpointsWithin K :=
  ⟨hB.1.trans h, fun u hu => (hB.2 u hu).trans h⟩

theorem main_axis_step_endpoints (B : MainFilterAxis) (d : ℤ) {H D : ℤ}
    (hB : B.EndpointsWithin H) (hd : |d| ≤ D) :
    (B.shift d).EndpointsWithin (H + D) ∧
      (B.gained d).EndpointsWithin (H + D) ∧ (B.lost d).EndpointsWithin (H + D) := by
  have hD : 0 ≤ D := (abs_nonneg d).trans hd
  rcases B with ⟨l, r⟩
  have hl : |l| ≤ H := hB.1
  have hld := (abs_sub l d).trans (add_le_add hl hd)
  have hls : |l| ≤ H + D := hl.trans (by omega)
  cases r with
  | none =>
    have hm : |l - min d 0| ≤ H + D := by
      by_cases h : 0 ≤ d
      · simpa [min_eq_right h] using hls
      · simpa [min_eq_left (le_of_not_ge h)] using hld
    simp [MainFilterAxis.shift, MainFilterAxis.gained, MainFilterAxis.lost,
      MainFilterAxis.EndpointsWithin, hld, hls, hm]
  | some r =>
    have hr : |r| ≤ H := hB.2 r (by simp)
    have hrs : |r| ≤ H + D := hr.trans (by omega)
    have hrd := (abs_sub r d).trans (add_le_add hr hd)
    have habs (a b : ℤ) (ha : |a| ≤ H + D) (hb : |b| ≤ H + D) :
        |min a b| ≤ H + D ∧ |max a b| ≤ H + D := by
      rcases le_total a b with h | h
      · simpa [min_eq_left h, max_eq_right h] using And.intro ha hb
      · simpa [min_eq_right h, max_eq_left h] using And.intro hb ha
    by_cases h : 0 ≤ d
    · simp [MainFilterAxis.shift, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.EndpointsWithin, h, hld, hrs, hrd, habs l (r - d) hls hrd]
    · simp [MainFilterAxis.shift, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.EndpointsWithin, h, hls, hld, hrd,
        (habs (l - d) r hld hrs).2, (habs r (l - d) hrs hld).1]

private theorem axisChildren_endpoints_aux {ι : Type*} [DecidableEq ι]
    (d : ι → ℤ) (L : List ι) (hL : L.Nodup) (K : ι → MainFilterAxis)
    {H D : ℤ} (hd : ∀ j, |d j| ≤ D)
    (hK : ∀ j ∈ L, (K j).EndpointsWithin H)
    (hK' : ∀ j, (K j).EndpointsWithin (H + D))
    (child : ℤ × (ι → MainFilterAxis)) (hm : child ∈ mainAxisChildren d L K) :
    ∀ j, (child.2 j).EndpointsWithin (H + D) := by
  induction L generalizing K child with
  | nil => simp [mainAxisChildren] at hm
  | cons a tail ih =>
    obtain ⟨hanot, htail⟩ := List.nodup_cons.mp hL
    have hh := main_axis_step_endpoints (K a) (d a) (hK a List.mem_cons_self) (hd a)
    simp only [mainAxisChildren, List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · intro j
      by_cases h : j = a
      · subst j
        simpa using hh.2.1
      · simpa [Function.update_of_ne h] using hK' j
    · intro j
      by_cases h : j = a
      · subst j
        simpa using hh.2.2
      · simpa [Function.update_of_ne h] using hK' j
    · apply ih htail (Function.update K a ((K a).shift (d a))) ?_ ?_ child hm
      · intro j hj
        have h : j ≠ a := fun e => hanot (e ▸ hj)
        simpa [Function.update_of_ne h] using hK j (List.mem_cons_of_mem _ hj)
      · intro j
        by_cases h : j = a
        · subst j
          simpa using hh.1
        · simpa [Function.update_of_ne h] using hK' j

theorem main_axis_children_endpoints {ι : Type*} [DecidableEq ι]
    (d : ι → ℤ) (L : List ι) (hL : L.Nodup) (B : ι → MainFilterAxis)
    {H D : ℤ} (hD : 0 ≤ D) (hB : ∀ j, (B j).EndpointsWithin H)
    (hd : ∀ j, |d j| ≤ D) (child : ℤ × (ι → MainFilterAxis))
    (hm : child ∈ mainAxisChildren d L B) : ∀ j, (child.2 j).EndpointsWithin (H + D) :=
  axisChildren_endpoints_aux d L hL B hd (fun j _ => hB j)
    (fun j => main_endpoints_mono (hB j) (by omega)) child hm

end Erdos269Proof

end

/- Inlined local module MainFilterOriginal. -/
section


/-! Compatibility with the original smooth count and homogeneous centered witness bounds. -/
namespace Erdos269Proof

open scoped Classical

theorem main_smooth_count_is_free_source {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (m : ℤ) (t : ℝ) :
    (smoothLogCount P t : ℤ) =
      mainSourceCount (fun p : P => Real.log (p : ℕ)) (fun _ => ⟨0, none⟩) m t := by
  let cast (e : P → ℕ) : P → ℤ := fun j => e j
  have hinj : Function.Injective cast := by
    intro a b h
    funext j
    have hj := congrFun h j
    change (a j : ℤ) = (b j : ℤ) at hj
    exact_mod_cast hj
  have hmem (e : P → ℕ) :
      cast e ∈ mainSourceSet (fun p : P => Real.log (p : ℕ)) (fun _ => ⟨0, none⟩) m t ↔
        e ∈ logarithmicExponentPoints P t := by
    rw [mem_logarithmicExponentPoints hP]
    simp [mainSourceSet, MainFilterAxis.Allows, mainLogRow, primeLogRow_apply, cast]
  have himg : cast '' (logarithmicExponentPoints P t : Set (P → ℕ)) =
      mainSourceSet (fun p : P => Real.log (p : ℕ)) (fun _ => ⟨0, none⟩) m t := by
    ext z
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (hmem e).mpr he
    · intro hz
      let e : P → ℕ := fun j => (z j).toNat
      have heq : cast e = z := by
        funext j
        have hn : 0 ≤ z j := by
          have hj := (show (∀ j, (MainFilterAxis.mk 0 none).Allows m (z j)) ∧
              mainLogRow (fun p : P => Real.log (p : ℕ)) z < t from hz).1 j
          simpa [MainFilterAxis.Allows] using hj.1
        exact Int.toNat_of_nonneg hn
      refine ⟨e, (hmem e).mp ?_, heq⟩
      rwa [heq]
  rw [smoothLogCount_eq_exponent_card hP, mainSourceCount, ← himg,
    Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

theorem main_rescaled_interval_difference
    {l r x y m m' : ℝ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    (hx : m * l ≤ x ∧ x ≤ m * r) (hy : m' * l ≤ y ∧ y ≤ m' * r) :
    |m' * x - m * y| ≤ m * m' * (r - l) := by
  rw [abs_le]
  have hxl := mul_le_mul_of_nonneg_left hx.1 hm'
  have hxr := mul_le_mul_of_nonneg_left hx.2 hm'
  have hyl := mul_le_mul_of_nonneg_left hy.1 hm
  have hyr := mul_le_mul_of_nonneg_left hy.2 hm
  constructor <;> nlinarith

theorem main_crossing_log_crossscale {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e : ℤ) {m m' n n' : ℤ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    {z z' : ι → ℤ}
    (hz : z ∈ mainCrossingSet period box ownPeriod θ d e m n)
    (hz' : z' ∈ mainCrossingSet period box ownPeriod θ d e m' n') :
    |mainLogRow period (fun j => m' * z j - m * z' j) -
      ownPeriod * ((m' * n - m * n' : ℤ) : ℝ)| ≤
      (m : ℝ) * (m' : ℝ) * |ownPeriod * e - mainLogRow period d| := by
  have hmR : 0 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm'R : 0 ≤ (m' : ℝ) := by exact_mod_cast hm'
  have hb := main_rescaled_interval_difference hmR hm'R ⟨hz.2.1, hz.2.2.le⟩
    ⟨hz'.2.1, hz'.2.2.le⟩
  have hwidth : max (θ + mainLogRow period d) (θ + ownPeriod * e) -
      min (θ + mainLogRow period d) (θ + ownPeriod * e) =
        |ownPeriod * e - mainLogRow period d| := by
    rcases le_total (mainLogRow period d) (ownPeriod * e) with h | h
    · rw [max_eq_right (add_le_add_right h θ), min_eq_left (add_le_add_right h θ),
        abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (add_le_add_right h θ), min_eq_right (add_le_add_right h θ),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
  rw [hwidth] at hb
  have heq : mainLogRow period (fun j => m' * z j - m * z' j) =
      (m' : ℝ) * mainLogRow period z - (m : ℝ) * mainLogRow period z' := by
    exact (map_sub (mainLogRow period) (fun j => m' * z j) (fun j => m * z' j)).trans
      (by rw [main_log_row_mul, main_log_row_mul])
  rw [heq]
  push_cast
  convert hb using 2 <;> ring

theorem main_crossing_offset_crossscale {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e : ℤ) {m m' n n' : ℤ} (hm : 0 ≤ m) (hm' : 0 ≤ m')
    {z z' : ι → ℤ}
    (hz : z ∈ mainCrossingSet period box ownPeriod θ d e m n)
    (hz' : z' ∈ mainCrossingSet period box ownPeriod θ d e m' n')
    (j : ι) (r : ℤ) (hr : (box j).upper = some r) :
    |((m' * z j - m * z' j : ℤ) : ℝ)| ≤
      (m : ℝ) * (m' : ℝ) * ((r - (box j).lower : ℤ) : ℝ) := by
  have hx := hz.1 j
  have hy := hz'.1 j
  have hxr := (hx.2 r (by simp [hr])).le
  have hyr := (hy.2 r (by simp [hr])).le
  push_cast
  apply main_rescaled_interval_difference (by exact_mod_cast hm) (by exact_mod_cast hm')
  · exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hxr⟩
  · exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hyr⟩

end Erdos269Proof



end

/- Inlined local module StrictPrefixCount. -/
section


/-! The strict real-log count is the actual index immediately before a smooth event. -/

namespace Erdos269Proof

open scoped Classical

theorem smoothLogPoints_eq_range_filter {P : Finset ℕ} {N : ℕ} (hN : 0 < N) :
    smoothLogPoints P (Real.log N) =
      (Finset.range N).filter (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) := by
  ext n
  rw [mem_smoothLogPoints, Finset.mem_filter, Finset.mem_range]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · rintro ⟨hn, hlt⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact ⟨by exact_mod_cast (Real.log_lt_log_iff hnR hNR).mp hlt, hn⟩
  · rintro ⟨hlt, hn⟩
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn.1
    exact ⟨hn, (Real.log_lt_log_iff hnR hNR).mpr (by exact_mod_cast hlt)⟩

theorem smoothLogCount_eq_nat_count {P : Finset ℕ} {N : ℕ} (hN : 0 < N) :
    smoothLogCount P (Real.log N) = Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) N := by
  rw [smoothLogCount, smoothLogPoints_eq_range_filter hN, Nat.count_eq_card_filter_range]

theorem smoothLogCount_at_sequence {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (n : ℕ) : smoothLogCount P (Real.log (Erdos269.a (P : Set ℕ) n)) = n := by
  rw [smoothLogCount_eq_nat_count (sequence_smooth hp hpP n).1]
  exact Nat.count_nth_of_infinite (smooth_infinite hp hpP) n

theorem smoothLogCount_at_prime_power {P : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (k : ℕ) : Erdos269.a (P : Set ℕ) (smoothLogCount P ((k : ℝ) * Real.log p)) = p ^ k := by
  obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := Erdos269.HasPrimeFactorsIn (P : Set ℕ))
    (smooth_prime_power hp hpP k)
  change Erdos269.a (P : Set ℕ) n = p ^ k at hn
  have htime : Real.log (Erdos269.a (P : Set ℕ) n : ℕ) = (k : ℝ) * Real.log p := by
    rw [hn, Nat.cast_pow, Real.log_pow]
  rw [← htime, smoothLogCount_at_sequence hp hpP]
  exact hn

end Erdos269Proof

end

/- Inlined local module ExactState. -/
section







namespace Erdos269Proof

def state (count denominator total prefixSum : ℝ) : ℝ :=
  count + denominator * (total - prefixSum)

theorem ordinary_state_unchanged (count denominator total prefixSum : ℝ)
    (hdenominator : denominator ≠ 0) :
    state (count + 1) denominator total (prefixSum + 1 / denominator) =
      state count denominator total prefixSum := by
  unfold state
  field_simp
  ring

theorem clock_state_update (count denominator total prefixSum prime : ℝ)
    (hdenominator : denominator ≠ 0) (hprime : prime ≠ 0) :
    state (count + 1) (prime * denominator) total (prefixSum + 1 / (prime * denominator)) =
      prime * state count denominator total prefixSum - (prime - 1) * count := by
  unfold state
  field_simp
  ring

def chronologicalWeightSum : List ℝ → ℝ
  | [] => 0
  | prime :: rest => (prime - 1) * rest.prod + chronologicalWeightSum rest

theorem chronologicalWeightSum_eq (primes : List ℝ) :
    chronologicalWeightSum primes = primes.prod - 1 := by
  induction primes with
  | nil => simp [chronologicalWeightSum]
  | cons prime rest ih =>
    simp only [chronologicalWeightSum, List.prod_cons, ih]
    ring

theorem integer_rounding_parallelogram {x₀ x₁ x₂ x₃ : ℝ}
    {z₀ z₁ z₂ z₃ : ℤ} {a b : ℝ}
    (hlinear : x₀ + x₃ = x₁ + x₂)
    (hwidth : b - a < 1 / 2)
    (h₀ : x₀ - z₀ ∈ Set.Icc a b) (h₁ : x₁ - z₁ ∈ Set.Icc a b)
    (h₂ : x₂ - z₂ ∈ Set.Icc a b) (h₃ : x₃ - z₃ ∈ Set.Icc a b) :
    z₀ + z₃ = z₁ + z₂ := by
  have hsmall : |((z₀ + z₃ - z₁ - z₂ : ℤ) : ℝ)| < 1 := by
    push_cast
    rw [abs_lt]
    constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have hsmall' : |z₀ + z₃ - z₁ - z₂| < 1 := by exact_mod_cast hsmall
  have hb := abs_lt.mp hsmall'
  omega

end Erdos269Proof

end

/- Inlined local module PrefixState. -/
section



/-! Exact rational-state arithmetic at the normal running-LCM entry point. -/

namespace Erdos269Proof

noncomputable def prefixState (P : Set ℕ) (n : ℕ) : ℝ :=
  n + (Erdos269.partialLcm P n : ℝ) *
    (Erdos269.series P - 1 - ∑ i ∈ Finset.range n, (1 : ℝ) / Erdos269.partialLcm P (i + 1))

theorem scaled_prefix_is_integer {P : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) :
    ∃ z : ℤ, (Erdos269.partialLcm P n : ℝ) *
      (∑ i ∈ Finset.range n, (1 : ℝ) / Erdos269.partialLcm P (i + 1)) = z := by
  have hterm : ∀ i ∈ Finset.range n, ∃ z : ℤ,
      (Erdos269.partialLcm P n : ℝ) * (1 / (Erdos269.partialLcm P (i + 1) : ℝ)) = z := by
    intro i hi
    have hdiv := partialLcm_dvd_partialLcm P (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k, ?_⟩
    have hne : (Erdos269.partialLcm P (i + 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (partialLcm_pos hp hpP (i + 1)))
    rw [hk]
    push_cast
    field_simp
  classical
  let values : ℕ → ℤ := fun i =>
    if hi : i ∈ Finset.range n then (hterm i hi).choose else 0
  refine ⟨∑ i ∈ Finset.range n, values i, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [values, dite_eq_left hi]
  exact (hterm i hi).choose_spec

theorem rational_state_discrete {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {a b : ℤ} (hseries : (b : ℝ) * Erdos269.series P = a) (n : ℕ) :
    ∃ z : ℤ, (b : ℝ) * prefixState P n = z := by
  obtain ⟨z, hz⟩ := scaled_prefix_is_integer hp hpP n
  refine ⟨b * n + (Erdos269.partialLcm P n : ℤ) * a -
    b * (Erdos269.partialLcm P n : ℤ) - b * z, ?_⟩
  unfold prefixState
  push_cast
  calc
    _ = (b : ℝ) * n + (Erdos269.partialLcm P n : ℝ) *
        ((b : ℝ) * Erdos269.series P) - b * Erdos269.partialLcm P n -
        b * ((Erdos269.partialLcm P n : ℝ) *
          (∑ i ∈ Finset.range n, (1 : ℝ) / Erdos269.partialLcm P (i + 1))) := by ring
    _ = _ := by rw [hseries, hz]

theorem discrete_state_small_zero {u : ℝ} {b z : ℤ} (hb : b ≠ 0)
    (hz : (b : ℝ) * u = z) (hsmall : |(b : ℝ) * u| < 1) : u = 0 := by
  have hzsmall : |z| < 1 := by exact_mod_cast (hz ▸ hsmall)
  have habs := abs_lt.mp hzsmall
  have hz0 : z = 0 := by omega
  rw [hz0, Int.cast_zero] at hz
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exact (mul_eq_zero.mp hz).resolve_left hb0

theorem prefixState_clock_update {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (n : ℕ) {c : ℝ} (hc : c ≠ 0)
    (hjump : (Erdos269.partialLcm P (n + 1) : ℝ) = c * Erdos269.partialLcm P n) :
    prefixState P (n + 1) = c * prefixState P n - (c - 1) * n := by
  have hL : (Erdos269.partialLcm P n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (partialLcm_pos hp hpP n))
  unfold prefixState
  rw [Finset.sum_range_succ, hjump]
  simp only [Nat.cast_add, Nat.cast_one]
  have heq := clock_state_update (n : ℝ) (Erdos269.partialLcm P n : ℝ)
    (Erdos269.series P - 1)
    (∑ i ∈ Finset.range n, (1 : ℝ) / Erdos269.partialLcm P (i + 1)) c hL hc
  simpa [state, sub_sub] using heq

end Erdos269Proof

end

/- Inlined local module PrimeClockJump. -/
section



/-! The exact state recurrence at a genuine positive prime-power clock event. -/

namespace Erdos269Proof

open scoped Classical

theorem nat_log_pred_of_not_power {q N : ℕ} (hq : 1 < q) (hN : 1 < N)
    (hpower : ∀ k : ℕ, 0 < k → q ^ k ≠ N) : Nat.log q (N - 1) = Nat.log q N := by
  apply le_antisymm (Nat.log_mono_right (Nat.sub_le N 1))
  apply Nat.le_log_of_pow_le hq
  have hle := Nat.pow_log_le_self q (by omega : N ≠ 0)
  have hne : q ^ Nat.log q N ≠ N := by
    by_cases hk : 0 < Nat.log q N
    · exact hpower _ hk
    · have hz : Nat.log q N = 0 := by omega
      simp only [hz, pow_zero]
      omega
  omega

theorem nat_log_pred_prime_power {p k : ℕ} (hp : 1 < p) (hk : 0 < k) :
    Nat.log p (p ^ k - 1) = k - 1 := by
  have hpow : 1 < p ^ k := by simpa only [pow_zero] using Nat.pow_lt_pow_right hp hk
  have hin : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp (by omega)
  have hlow := Nat.le_log_of_pow_le hp (show p ^ (k - 1) ≤ p ^ k - 1 by omega)
  have hhigh := Nat.log_lt_of_lt_pow (show p ^ k - 1 ≠ 0 by omega)
    (show p ^ k - 1 < p ^ k by omega)
  omega

theorem distinct_prime_powers_ne {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hl : 0 < l) : q ^ l ≠ p ^ k := by
  intro heq
  have hdiv : q ∣ q ^ l := dvd_pow_self q (Nat.ne_of_gt hl)
  rw [heq] at hdiv
  exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv))

theorem clockProduct_at_prime_power {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p k : ℕ} (hpP : p ∈ P) (hk : 0 < k) :
    clockProduct P (p ^ k) = p * clockProduct P (p ^ k - 1) := by
  let N := p ^ k
  have hp := hP p hpP
  have hN : 1 < N := by
    simpa only [pow_zero, N] using Nat.pow_lt_pow_right hp.one_lt hk
  have hrow (q : ℕ) (hqP : q ∈ P) (hne : q ≠ p) :
      Nat.log q (N - 1) = Nat.log q N := by
    apply nat_log_pred_of_not_power (hP q hqP).one_lt hN
    exact fun l hl => distinct_prime_powers_ne hp (hP q hqP) hne hl
  have hrest : (∏ q ∈ P.erase p, q ^ Nat.log q (N - 1)) =
      ∏ q ∈ P.erase p, q ^ Nat.log q N := by
    apply Finset.prod_congr rfl
    intro q hq
    obtain ⟨hne, hqP⟩ := Finset.mem_erase.mp hq
    rw [hrow q hqP hne]
  have hown : p ^ Nat.log p N = p * p ^ Nat.log p (N - 1) := by
    change p ^ Nat.log p (p ^ k) = p * p ^ Nat.log p (p ^ k - 1)
    rw [Nat.log_pow hp.one_lt k, nat_log_pred_prime_power hp.one_lt hk]
    have heq : k - 1 + 1 = k := by omega
    calc
      p ^ k = p ^ (k - 1 + 1) := by rw [heq]
      _ = p * p ^ (k - 1) := pow_succ' _ _
  unfold clockProduct
  change (∏ q ∈ P, q ^ Nat.log q N) = p * ∏ q ∈ P, q ^ Nat.log q (N - 1)
  rw [← Finset.prod_erase_mul P (fun q => q ^ Nat.log q N) hpP,
    ← Finset.prod_erase_mul P (fun q => q ^ Nat.log q (N - 1)) hpP, hrest, hown]
  ring

theorem prefixState_at_prime_clock {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p k : ℕ} (hpP : p ∈ P) (hk : 0 < k) :
    let n := smoothLogCount P ((k : ℝ) * Real.log p)
    prefixState (P : Set ℕ) (n + 1) =
      (p : ℝ) * prefixState (P : Set ℕ) n - ((p : ℝ) - 1) * n := by
  let N := p ^ k
  let n := smoothLogCount P ((k : ℝ) * Real.log p)
  have hp := hP p hpP
  have hN : 1 < N := by
    simpa only [pow_zero, N] using Nat.pow_lt_pow_right hp.one_lt hk
  have htime : Real.log (N : ℝ) = (k : ℝ) * Real.log p := by
    simp only [N, Nat.cast_pow, Real.log_pow]
  have hstrict : Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) (N - 1 + 1) = n := by
    rw [show N - 1 + 1 = N by omega, ← smoothLogCount_eq_nat_count (by omega : 0 < N), htime]
  have hbefore : Erdos269.partialLcm (P : Set ℕ) n = clockProduct P (N - 1) := by
    rw [← lcmBelow_eq_clockProduct hP (by omega : N - 1 ≠ 0),
      lcmBelow_eq_partialLcm hp hpP, hstrict]
  have hafter : Erdos269.partialLcm (P : Set ℕ) (n + 1) = clockProduct P N := by
    rw [partialLcm_at_sequence_eq_clockProduct hP hpP, smoothLogCount_at_prime_power hp hpP]
  have hjump : (Erdos269.partialLcm (P : Set ℕ) (n + 1) : ℝ) =
      (p : ℝ) * Erdos269.partialLcm (P : Set ℕ) n := by
    rw [hafter, hbefore]
    exact_mod_cast clockProduct_at_prime_power hP hpP hk
  exact prefixState_clock_update hp hpP n (by exact_mod_cast hp.ne_zero) hjump

end Erdos269Proof

end

/- Inlined local module StateRecurrence. -/
section






/-! Exact forward and backward estimates for the matched clock word. -/

namespace Erdos269Proof

def clockWord (events : List (ℝ × ℝ)) (u : ℝ) : ℝ :=
  events.foldl (fun v event => event.1 * v - (event.1 - 1) * event.2) u

theorem clockWord_zero_digits (primes : List ℝ) (u : ℝ) :
    clockWord (primes.map (fun p => (p, 0))) u = primes.prod * u := by
  induction primes generalizing u with
  | nil => simp [clockWord]
  | cons p rest ih =>
    simp only [List.map_cons, clockWord, List.foldl_cons, mul_zero, sub_zero]
    change clockWord (rest.map fun p => (p, 0)) (p * u) = (p :: rest).prod * u
    rw [ih, List.prod_cons]
    ring

theorem clock_step_backward_bound {p u v d D ε : ℝ}
    (hp : 1 ≤ p) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hstep : v = p * u - (p - 1) * d)
    (hd : |d| ≤ D) (hv : |v| ≤ D + p * ε) :
    |u| ≤ D + ε := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have heq : p * u = v + (p - 1) * d := by linarith
  have hbound : |p * u| ≤ p * (D + ε) := by
    rw [heq]
    calc
      |v + (p - 1) * d| ≤ |v| + |(p - 1) * d| := abs_add_le _ _
      _ = |v| + (p - 1) * |d| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hp)]
      _ ≤ (D + p * ε) + (p - 1) * D := by gcongr
      _ = p * (D + ε) := by ring
  rw [abs_mul, abs_of_pos hp0] at hbound
  exact (mul_le_mul_iff_right₀ hp0).mp hbound

theorem clockWord_backward_bound (events : List (ℝ × ℝ))
    (hprime : ∀ e ∈ events, 1 ≤ e.1) {D ε : ℝ}
    (hD : 0 ≤ D) (hε : 0 ≤ ε) (hdigit : ∀ e ∈ events, |e.2| ≤ D) (u : ℝ)
    (hfinal : |clockWord events u| ≤ D + (events.map Prod.fst).prod * ε) :
    |u| ≤ D + ε := by
  induction events generalizing u ε with
  | nil => simpa [clockWord] using hfinal
  | cons e events ih =>
    have he := hprime e (by simp)
    have hε' : 0 ≤ e.1 * ε := mul_nonneg (by linarith) hε
    have htail : |clockWord events (e.1 * u - (e.1 - 1) * e.2)| ≤
        D + (events.map Prod.fst).prod * (e.1 * ε) := by
      simpa only [clockWord, List.foldl_cons, List.map_cons, List.prod_cons,
        mul_assoc, mul_comm, mul_left_comm] using hfinal
    have hstep := ih (fun d hd => hprime d (by simp [hd])) hε'
      (fun d hd => hdigit d (by simp [hd])) _ htail
    exact clock_step_backward_bound he hD hε rfl (hdigit e (by simp)) hstep

theorem zero_digit_word_discrete_zero (primes : List ℝ) (u : ℝ) {b z : ℤ}
    (hb : b ≠ 0) (hz : (b : ℝ) * u = z)
    (hsmall : |(b : ℝ) * clockWord (primes.map (fun p => (p, 0))) u| <
      |primes.prod|) : u = 0 := by
  rw [clockWord_zero_digits] at hsmall
  have hp : 0 < |primes.prod| := lt_of_le_of_lt (abs_nonneg _) hsmall
  have hproduct : |primes.prod| * |(b : ℝ) * u| < |primes.prod| * 1 := by
    simpa only [mul_one, abs_mul, mul_assoc, mul_comm, mul_left_comm] using hsmall
  have hs : |(b : ℝ) * u| < 1 := (mul_lt_mul_iff_right₀ hp).mp hproduct
  have hzsmall : |z| < 1 := by exact_mod_cast (hz ▸ hs)
  have hz0 : z = 0 := by have h := abs_lt.mp hzsmall; omega
  rw [hz0, Int.cast_zero] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hb)

end Erdos269Proof

end

/- Inlined local module WordComparison. -/
section



/-! Signed packet evolution and the exact central order-correction bound. -/

namespace Erdos269Proof

noncomputable def clockDigitSum : List (ℝ × ℝ) → ℝ
  | [] => 0
  | event :: rest =>
      (event.1 - 1) * event.2 * (rest.map Prod.fst).prod + clockDigitSum rest

theorem clockWord_affine (events : List (ℝ × ℝ)) (u : ℝ) :
    clockWord events u = (events.map Prod.fst).prod * u - clockDigitSum events := by
  induction events generalizing u with
  | nil => simp [clockWord, clockDigitSum]
  | cons event rest ih =>
      change clockWord rest (event.1 * u - (event.1 - 1) * event.2) = _
      rw [ih]
      simp only [List.map_cons, List.prod_cons, clockDigitSum]
      ring

theorem clockWord_weighted_sum {ι : Type*} [Fintype ι]
    (events : List (ℝ × (ι → ℝ))) (weight initial : ι → ℝ) :
    (∑ i, weight i * clockWord (events.map (fun e => (e.1, e.2 i))) (initial i)) =
      clockWord (events.map (fun e => (e.1, ∑ i, weight i * e.2 i)))
        (∑ i, weight i * initial i) := by
  induction events generalizing initial with
  | nil => simp [clockWord]
  | cons event rest ih =>
      change (∑ i, weight i *
        clockWord (rest.map (fun e => (e.1, e.2 i)))
          (event.1 * initial i - (event.1 - 1) * event.2 i)) =
        clockWord (rest.map (fun e => (e.1, ∑ i, weight i * e.2 i)))
          (event.1 * (∑ i, weight i * initial i) -
            (event.1 - 1) * (∑ i, weight i * event.2 i))
      rw [ih]
      congr 1
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring

theorem central_order_correction_bound {ι : Type*} [Fintype ι]
    (events : ι → List (ℝ × ℝ)) (weight initial referenceDigits : ι → ℝ)
    {product Dpost Dreference : ℝ}
    (hproduct : ∀ i, ((events i).map Prod.fst).prod = product)
    (hzero : (∑ i, weight i * initial i) = 0)
    (hpost : |∑ i, weight i * clockWord (events i) (initial i)| ≤ Dpost)
    (hreference : |∑ i, weight i * referenceDigits i| ≤ Dreference) :
    |∑ i, weight i * (clockDigitSum (events i) - referenceDigits i)| ≤
      Dpost + Dreference := by
  have hsum : (∑ i, weight i * clockWord (events i) (initial i)) =
      -(∑ i, weight i * clockDigitSum (events i)) := by
    simp_rw [clockWord_affine, hproduct, mul_sub]
    rw [Finset.sum_sub_distrib]
    have hfirst : (∑ i, weight i * (product * initial i)) =
        product * (∑ i, weight i * initial i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hfirst, hzero, mul_zero, zero_sub]
  rw [hsum, abs_neg] at hpost
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add hpost hreference)

theorem integer_weighted_discrete {ι : Type*} [Fintype ι]
    (weight : ι → ℤ) (state : ι → ℝ) {b : ℤ}
    (hstate : ∀ i, ∃ z : ℤ, (b : ℝ) * state i = z) :
    ∃ z : ℤ, (b : ℝ) * (∑ i, (weight i : ℝ) * state i) = z := by
  classical
  choose value hvalue using hstate
  refine ⟨∑ i, weight i * value i, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hvalue i]
  ring

end Erdos269Proof

end

/- Inlined local module TargetForcingState. -/
section




/-! A surviving signed clock packet forces irrationality of the pinned series. -/

namespace Erdos269Proof

/-- Each step tracks a genuine initial segment jump. Ordinary indices can be passed with no clock event. -/
inductive PrefixClockSteps (P : Set ℕ) : ℕ → List (ℝ × ℝ) → ℕ → Prop
  | nil (n : ℕ) : PrefixClockSteps P n [] n
  | ordinary {n m : ℕ} {events : List (ℝ × ℝ)}
      (hL : Erdos269.partialLcm P (n + 1) = Erdos269.partialLcm P n)
      (tail : PrefixClockSteps P (n + 1) events m) : PrefixClockSteps P n events m
  | clock {n m : ℕ} {events : List (ℝ × ℝ)} {p : ℕ}
      (hp : p.Prime) (hpP : p ∈ P)
      (hL : Erdos269.partialLcm P (n + 1) = p * Erdos269.partialLcm P n)
      (tail : PrefixClockSteps P (n + 1) events m) :
      PrefixClockSteps P n ((p, n) :: events) m

theorem PrefixClockSteps.state_eq {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    {n m : ℕ} {events : List (ℝ × ℝ)} (h : PrefixClockSteps P n events m) :
    prefixState P m = clockWord events (prefixState P n) := by
  induction h with
  | nil n => rfl
  | @ordinary n _ _ hL _ ih =>
      have h := prefixState_clock_update hp hpP n (c := 1) one_ne_zero
        (by rw [one_mul]; exact_mod_cast hL)
      exact ih.trans (congrArg (clockWord _) (by simpa using h))
  | clock hq hqP hL _ ih =>
      have h := prefixState_clock_update hq hqP _ (c := (_ : ℕ))
        (by exact_mod_cast hq.ne_zero) (by exact_mod_cast hL)
      rw [ih]
      exact congrArg (clockWord _) h

noncomputable def combinedClockWord {ι : Type*} [Fintype ι]
    (weight : ι → ℤ) (word : List (ℝ × (ι → ℝ))) : List (ℝ × ℝ) :=
  word.map (fun e => (e.1, ∑ i, (weight i : ℝ) * e.2 i))

theorem combinedClockWord_multipliers {ι : Type*} [Fintype ι] (weight : ι → ℤ)
    (word : List (ℝ × (ι → ℝ))) :
    (combinedClockWord weight word).map Prod.fst = word.map Prod.fst := by
  simp [combinedClockWord, List.map_map, Function.comp_def]

theorem combined_prefixState_eq_clockWord {ι : Type*} [Fintype ι]
    {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (weight : ι → ℤ) (word : List (ℝ × (ι → ℝ))) (first last : ι → ℕ)
    (hsteps : ∀ i, PrefixClockSteps P (first i)
      (word.map (fun e => (e.1, e.2 i))) (last i)) :
    (∑ i, (weight i : ℝ) * prefixState P (last i)) =
      clockWord (combinedClockWord weight word) (∑ i, (weight i : ℝ) * prefixState P (first i)) := by
  simp_rw [fun i => (hsteps i).state_eq hp hpP]
  exact clockWord_weighted_sum word (fun i => (weight i : ℝ)) (fun i => prefixState P (first i))

/-- The four observations on every translated copy may be indexed by the same finite type. -/
structure PrefixForcingSample (P : Set ℕ) (ι : Type*) [Fintype ι] (b : ℤ) where
  weight : ι → ℤ
  start : ι → ℕ
  precentral : ι → ℕ
  postcentral : ι → ℕ
  finish : ι → ℕ
  left : List (ℝ × (ι → ℝ))
  center : ι → List (ℝ × ℝ)
  right : List (ℝ × (ι → ℝ))
  reference : ι → ℝ
  centralProduct : ℝ
  rightDigits : ℝ
  rightError : ℝ
  referenceBound : ℝ
  leftSteps : ∀ i, PrefixClockSteps P (start i)
    (left.map (fun e => (e.1, e.2 i))) (precentral i)
  centerSteps : ∀ i, PrefixClockSteps P (precentral i) (center i) (postcentral i)
  rightSteps : ∀ i, PrefixClockSteps P (postcentral i)
    (right.map (fun e => (e.1, e.2 i))) (finish i)
  leftZero : ∀ e ∈ left, (∑ i, (weight i : ℝ) * e.2 i) = 0
  leftContraction : |(b : ℝ) * (∑ i, (weight i : ℝ) * prefixState P (precentral i))| <
    |(left.map Prod.fst).prod|
  centerMultiplier : ∀ i, ((center i).map Prod.fst).prod = centralProduct
  rightMultiplier : ∀ e ∈ right, 1 ≤ e.1
  rightDigitsNonneg : 0 ≤ rightDigits
  rightErrorNonneg : 0 ≤ rightError
  rightDigitBound : ∀ e ∈ right, |∑ i, (weight i : ℝ) * e.2 i| ≤ rightDigits
  finishBound : |∑ i, (weight i : ℝ) * prefixState P (finish i)| ≤
    rightDigits + (right.map Prod.fst).prod * rightError
  referenceSmall : |∑ i, (weight i : ℝ) * reference i| ≤ referenceBound
  orderLarge : rightDigits + rightError + referenceBound <
    |∑ i, (weight i : ℝ) * (clockDigitSum (center i) - reference i)|

theorem PrefixForcingSample.impossible_of_rational {P : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) {ι : Type*} [Fintype ι] {a b : ℤ}
    (sample : PrefixForcingSample P ι b) (hb : b ≠ 0)
    (hseries : (b : ℝ) * Erdos269.series P = a) : False := by
  have hleft := combined_prefixState_eq_clockWord hp hpP sample.weight sample.left
    sample.start sample.precentral sample.leftSteps
  have hleftWord : combinedClockWord sample.weight sample.left =
      (sample.left.map Prod.fst).map (fun q => (q, 0)) := by
    rw [combinedClockWord, List.map_map]
    apply List.map_congr_left
    intro e he
    rw [sample.leftZero e he]
    rfl
  rw [hleftWord] at hleft
  obtain ⟨z, hz⟩ := integer_weighted_discrete sample.weight (fun i => prefixState P (sample.start i))
    (fun i => rational_state_discrete hp hpP hseries (sample.start i))
  have hzero := zero_digit_word_discrete_zero _ _ hb hz (hleft ▸ sample.leftContraction)
  have hpre : (∑ i, (sample.weight i : ℝ) * prefixState P (sample.precentral i)) = 0 := by
    rw [hleft, hzero, clockWord_zero_digits, mul_zero]
  have hright := combined_prefixState_eq_clockWord hp hpP sample.weight sample.right
    sample.postcentral sample.finish sample.rightSteps
  have hpost := clockWord_backward_bound (combinedClockWord sample.weight sample.right)
    (by
      intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact sample.rightMultiplier f hf)
    sample.rightDigitsNonneg sample.rightErrorNonneg
    (by
      intro e he
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
      exact sample.rightDigitBound f hf)
    (∑ i, (sample.weight i : ℝ) * prefixState P (sample.postcentral i))
    (by rw [← hright, combinedClockWord_multipliers]; exact sample.finishBound)
  have hpostWord : |∑ i, (sample.weight i : ℝ) *
      clockWord (sample.center i) (prefixState P (sample.precentral i))| ≤
      sample.rightDigits + sample.rightError := by
    simp_rw [← fun i => (sample.centerSteps i).state_eq hp hpP]
    exact hpost
  have horder := central_order_correction_bound sample.center (fun i => (sample.weight i : ℝ))
    (fun i => prefixState P (sample.precentral i)) sample.reference sample.centerMultiplier
    hpre hpostWord sample.referenceSmall
  exact (not_lt_of_ge horder) sample.orderLarge

theorem target_irrational_of_prefix_forcing_samples {P : Set ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P)
    (hsample : ∀ b : ℤ, b ≠ 0 → ∃ n : ℕ, Nonempty (PrefixForcingSample P (Fin n) b)) :
    Irrational (Erdos269.series P) := by
  rw [irrational_iff_ne_rational]
  intro a b hb heq
  obtain ⟨n, ⟨sample⟩⟩ := hsample b hb
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  exact sample.impossible_of_rational hp hpP hb
    (by simpa [mul_comm] using (eq_div_iff hb').mp heq)

end Erdos269Proof



end

/- Inlined local module ActualClockWord. -/
section



/-! A finite word of actual initial segment steps, retaining precisely the prime-power clock events. -/

namespace Erdos269Proof

open scoped Classical

theorem partialLcm_before_sequence_eq_clockProduct {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime) {p : ℕ} (hpP : p ∈ P) (n : ℕ)
    (hlarge : 1 < Erdos269.a (P : Set ℕ) n) :
    Erdos269.partialLcm (P : Set ℕ) n = clockProduct P (Erdos269.a (P : Set ℕ) n - 1) := by
  let N := Erdos269.a (P : Set ℕ) n
  have hN : 1 < N := hlarge
  have hsum : N - 1 + 1 = N := by omega
  have hcount : Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) N = n :=
    Nat.count_nth_of_infinite (smooth_infinite (hP p hpP) hpP) n
  change Erdos269.partialLcm (P : Set ℕ) n = clockProduct P (N - 1)
  rw [← lcmBelow_eq_clockProduct hP (by omega : N - 1 ≠ 0),
    lcmBelow_eq_partialLcm (hP p hpP) hpP, hsum, hcount]

theorem partialLcm_prime_event {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {p k n : ℕ}
    (hpP : p ∈ P) (hk : 0 < k) (hevent : Erdos269.a (P : Set ℕ) n = p ^ k) :
    Erdos269.partialLcm (P : Set ℕ) (n + 1) = p * Erdos269.partialLcm (P : Set ℕ) n := by
  have hlarge : 1 < Erdos269.a (P : Set ℕ) n := by
    rw [hevent]
    simpa only [pow_zero] using Nat.pow_lt_pow_right (hP p hpP).one_lt hk
  rw [partialLcm_at_sequence_eq_clockProduct hP hpP,
    partialLcm_before_sequence_eq_clockProduct hP hpP n hlarge, hevent]
  exact clockProduct_at_prime_power hP hpP hk

theorem partialLcm_ordinary_event {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) (n : ℕ)
    (hordinary : ∀ q ∈ P, ∀ k : ℕ, 0 < k → q ^ k ≠ Erdos269.a (P : Set ℕ) n) :
    Erdos269.partialLcm (P : Set ℕ) (n + 1) = Erdos269.partialLcm (P : Set ℕ) n := by
  by_cases hn : n = 0
  · subst n
    rw [partialLcm_one (hP p hpP) hpP, partialLcm_zero]
  · have hlarge : 1 < Erdos269.a (P : Set ℕ) n := by
      rw [← sequence_zero (hP p hpP) hpP]
      exact sequence_strictMono (hP p hpP) hpP (Nat.pos_of_ne_zero hn)
    rw [partialLcm_at_sequence_eq_clockProduct hP hpP,
      partialLcm_before_sequence_eq_clockProduct hP hpP n hlarge]
    unfold clockProduct
    apply Finset.prod_congr rfl
    intro q hq
    rw [nat_log_pred_of_not_power (hP q hq).one_lt hlarge (hordinary q hq)]

def IsPrimeClockEvent (P : Finset ℕ) (n p : ℕ) : Prop :=
  p ∈ P ∧ ∃ k : ℕ, 0 < k ∧ Erdos269.a (P : Set ℕ) n = p ^ k

theorem primeClockEvent_unique {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime) {n p q : ℕ}
    (hp : IsPrimeClockEvent P n p) (hq : IsPrimeClockEvent P n q) : p = q := by
  obtain ⟨hpP, k, hk, heq⟩ := hp
  obtain ⟨hqP, l, hl, heq'⟩ := hq
  by_contra hne
  exact distinct_prime_powers_ne (hP q hqP) (hP p hpP) hne hk (heq.symm.trans heq')

noncomputable def actualClockEvent (P : Finset ℕ) (n : ℕ) : Option (ℝ × ℝ) :=
  if h : ∃ p : ℕ, IsPrimeClockEvent P n p then some (h.choose, n) else none

theorem actualClockEvent_eq_some {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {n p : ℕ} (hp : IsPrimeClockEvent P n p) : actualClockEvent P n = some ((p : ℝ), (n : ℝ)) := by
  have hex : ∃ q : ℕ, IsPrimeClockEvent P n q := ⟨p, hp⟩
  unfold actualClockEvent
  rw [dite_eq_left hex, primeClockEvent_unique hP hex.choose_spec hp]

noncomputable def actualClockWord (P : Finset ℕ) (n : ℕ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | k + 1 => (actualClockEvent P n).toList ++ actualClockWord P (n + 1) k

theorem prefixClockSteps_actualClockWord {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) (n k : ℕ) :
    PrefixClockSteps (P : Set ℕ) n (actualClockWord P n k) (n + k) := by
  induction k generalizing n with
  | zero => exact PrefixClockSteps.nil n
  | succ k ih =>
    have hlast : n + (k + 1) = n + 1 + k := by omega
    rw [actualClockWord, hlast]
    by_cases hex : ∃ q : ℕ, IsPrimeClockEvent P n q
    · obtain ⟨q, hq⟩ := hex
      rw [actualClockEvent_eq_some hP hq]
      obtain ⟨hqP, l, hl, hevent⟩ := hq
      exact PrefixClockSteps.clock (hP q hqP) hqP
        (partialLcm_prime_event hP hqP hl hevent) (ih (n + 1))
    · have hordinary : ∀ q ∈ P, ∀ l : ℕ, 0 < l → q ^ l ≠ Erdos269.a (P : Set ℕ) n := by
        intro q hq l hl hevent
        exact hex ⟨q, hq, l, hl, hevent.symm⟩
      rw [actualClockEvent, dite_eq_right hex]
      exact PrefixClockSteps.ordinary (partialLcm_ordinary_event hP hpP n hordinary) (ih (n + 1))

theorem prefixState_actualClockWord {P : Finset ℕ} (hP : ∀ q ∈ P, q.Prime)
    {p : ℕ} (hpP : p ∈ P) (n k : ℕ) :
    prefixState (P : Set ℕ) (n + k) = clockWord (actualClockWord P n k) (prefixState (P : Set ℕ) n) :=
  (prefixClockSteps_actualClockWord hP hpP n k).state_eq (hP p hpP) hpP

end Erdos269Proof

end

/- Inlined local module ForcingCalculus. -/
section




/-! The second time-difference estimate on a fixed forcing phase. -/

namespace Erdos269Proof

theorem second_difference_lower_bound
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    {A B c t h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k)
    (ht : A ≤ t) (hend : t + h + k ≤ B)
    (hcurv : ∀ x ∈ Set.Icc A B, c ≤ deriv (deriv f) x) :
    c * h * k ≤ f (t + h + k) - f (t + h) - f (t + k) + f t := by
  let g : ℝ → ℝ := fun x => f (x + k) - f x
  have hg : Differentiable ℝ g := (hf.comp (differentiable_id.add_const k)).sub hf
  have hderiv (x : ℝ) : deriv g x = deriv f (x + k) - deriv f x := by
    have hfun : (f ∘ (fun y => id y + k)) - f = g := by
      funext y
      rfl
    have hd := (((hf (x + k)).hasDerivAt.comp x ((hasDerivAt_id x).add_const k)).sub
      (hf x).hasDerivAt).deriv
    rw [hfun, mul_one] at hd
    exact hd
  have hg_bound : ∀ x ∈ Set.Ioo t (t + h), c * k ≤ deriv g x := by
    intro x hx
    rw [hderiv]
    have hxA : A ≤ x := by linarith [hx.1]
    have hxkB : x + k ≤ B := by linarith [hx.2]
    have hc' : ∀ z ∈ Set.Ioo x (x + k), c ≤ deriv (deriv f) z := by
      intro z hz
      exact hcurv z ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h := (convex_Icc x (x + k)).mul_sub_le_image_sub_of_le_deriv
      hf'.continuous.continuousOn hf'.differentiableOn
      (by simpa only [interior_Icc] using hc') x ⟨le_rfl, by linarith⟩
      (x + k) ⟨by linarith, le_rfl⟩ (by linarith)
    simpa only [add_sub_cancel_left] using h
  have hmain := (convex_Icc t (t + h)).mul_sub_le_image_sub_of_le_deriv
    hg.continuous.continuousOn hg.differentiableOn
    (by simpa only [interior_Icc] using hg_bound) t ⟨le_rfl, by linarith⟩
    (t + h) ⟨by linarith, le_rfl⟩ (by linarith)
  dsimp [g] at hmain
  nlinarith

end Erdos269Proof

end

/- Inlined local module ForcingSampleOrder. -/
section





/-! The chronological weighted minimum and comparison with a sign-constant time difference. -/

namespace Erdos269Proof

noncomputable def forcingSubsetMinimum {ι : Type*} (phase : ι → ℝ) (S : Finset ι) : ℝ := by
  classical
  exact if h : (S.image phase).Nonempty then (S.image phase).min' h else 0

noncomputable def forcingWeightedMinimum {ι : Type*}
    (prime phase : ι → ℝ) (labels : Finset ι) : ℝ :=
  ∑ S ∈ labels.powerset, (∏ i ∈ S, (prime i - 1)) * forcingSubsetMinimum phase S

private theorem forcingSubsetMinimum_insert {ι : Type*} [DecidableEq ι]
    (phase : ι → ℝ) {a : ι} {S : Finset ι}
    (h : ∀ i ∈ S, phase a ≤ phase i) :
    forcingSubsetMinimum phase (insert a S) = phase a := by
  classical
  have ha : phase a ∈ (insert a S).image phase :=
    Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  rw [forcingSubsetMinimum, dite_eq_left ⟨_, ha⟩]
  apply le_antisymm (Finset.min'_le _ _ ha)
  apply Finset.le_min'
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  rcases Finset.mem_insert.mp hi with rfl | hi
  · exact le_rfl
  · exact h _ hi

theorem chronological_clockDigitSum_eq_weightedMinimum {ι : Type*} [DecidableEq ι]
    (prime phase : ι → ℝ) (order : List ι) (hn : order.Nodup)
    (hs : order.Pairwise fun i j => phase i ≤ phase j) :
    clockDigitSum (order.map (fun i => (prime i, phase i))) =
      forcingWeightedMinimum prime phase order.toFinset := by
  induction order with
  | nil => simp [clockDigitSum, forcingWeightedMinimum, forcingSubsetMinimum]
  | cons a tail ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    obtain ⟨has, hts⟩ := List.pairwise_cons.mp hs
    have ha' : a ∉ tail.toFinset := by simpa using ha
    rw [List.map_cons, clockDigitSum, ih ht hts, List.toFinset_cons]
    change _ = ∑ S ∈ (insert a tail.toFinset).powerset,
      (∏ i ∈ S, (prime i - 1)) * forcingSubsetMinimum phase S
    rw [Finset.sum_powerset_insert ha']
    have hprod : (tail.toFinset.prod prime) =
        ((tail.map fun i => (prime i, phase i)).map Prod.fst).prod := by
      simpa [List.map_map, Function.comp_def] using List.prod_toFinset prime ht
    have hsum : (∑ S ∈ tail.toFinset.powerset,
        (∏ i ∈ insert a S, (prime i - 1)) * forcingSubsetMinimum phase (insert a S)) =
        (prime a - 1) * phase a * tail.toFinset.prod prime := by
      have hscale : tail.toFinset.prod prime =
          ∑ S ∈ tail.toFinset.powerset, ∏ i ∈ S, (prime i - 1) := by
        simpa only [sub_add_cancel] using
          (Finset.prod_add_one (f := fun i => prime i - 1) tail.toFinset)
      rw [hscale, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hsub := Finset.mem_powerset.mp hS
      rw [Finset.prod_insert (fun h => ha' (hsub h)),
        forcingSubsetMinimum_insert phase (fun i hi => has i (List.mem_toFinset.mp (hsub hi)))]
      ring
    rw [hsum, hprod]
    unfold forcingWeightedMinimum
    ring

theorem clockDigitSum_map_affine {ι : Type*}
    (order : List ι) (prime digit : ι → ℝ) (c m : ℝ) :
    clockDigitSum (order.map (fun i => (prime i, c + m * digit i))) =
      c * ((order.map prime).prod - 1) +
        m * clockDigitSum (order.map (fun i => (prime i, digit i))) := by
  induction order with
  | nil => simp [clockDigitSum]
  | cons a tail ih =>
    simp only [List.map_cons, clockDigitSum, ih, List.prod_cons, List.map_map,
      Function.comp_def]
    ring

theorem clockDigitSum_map_error {ι : Type*}
    (order : List ι) (prime actual model : ι → ℝ) {ε : ℝ}
    (hp : ∀ i ∈ order, 1 ≤ prime i)
    (happrox : ∀ i ∈ order, |actual i - model i| ≤ ε) :
    |clockDigitSum (order.map (fun i => (prime i, actual i))) -
        clockDigitSum (order.map (fun i => (prime i, model i)))| ≤
      ((order.map prime).prod - 1) * ε := by
  induction order with
  | nil => simp [clockDigitSum]
  | cons a tail ih =>
    have ht : ∀ i ∈ tail, 1 ≤ prime i := fun i hi => hp i (by simp [hi])
    have hprod : 0 ≤ (tail.map prime).prod := by
      apply List.prod_nonneg
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
      exact zero_le_one.trans (ht i hi)
    have ha : 0 ≤ prime a - 1 := sub_nonneg.mpr (hp a (by simp))
    have hsplit : clockDigitSum ((a :: tail).map (fun i => (prime i, actual i))) -
        clockDigitSum ((a :: tail).map (fun i => (prime i, model i))) =
      (prime a - 1) * (tail.map prime).prod * (actual a - model a) +
        (clockDigitSum (tail.map (fun i => (prime i, actual i))) -
          clockDigitSum (tail.map (fun i => (prime i, model i)))) := by
      simp only [List.map_cons, clockDigitSum, List.map_map, Function.comp_def]
      ring
    rw [hsplit]
    calc
      _ ≤ |(prime a - 1) * (tail.map prime).prod * (actual a - model a)| +
          |clockDigitSum (tail.map (fun i => (prime i, actual i))) -
            clockDigitSum (tail.map (fun i => (prime i, model i)))| := abs_add_le _ _
      _ ≤ (prime a - 1) * (tail.map prime).prod * ε + ((tail.map prime).prod - 1) * ε := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg ha hprod)]
        exact add_le_add (mul_le_mul_of_nonneg_left (happrox a (by simp)) (mul_nonneg ha hprod))
          (ih ht (fun i hi => happrox i (by simp [hi])))
      _ = _ := by simp only [List.map_cons, List.prod_cons]; ring

theorem strict_count_order_correction_approx {ι : Type*} [DecidableEq ι]
    (P : Finset ℕ) (order reference : List ι) (prime phase : ι → ℝ)
    (hperm : order.Perm reference) (hn : order.Nodup)
    (horder : order.Pairwise fun i j => phase i ≤ phase j)
    {t c m ε : ℝ}
    (hp : ∀ i ∈ order, 1 ≤ prime i)
    (happrox : ∀ i ∈ order, |(smoothLogCount P (t + phase i) : ℝ) - (c + m * phase i)| ≤ ε) :
    |(clockDigitSum (order.map (fun i => (prime i, smoothLogCount P (t + phase i)))) -
        clockDigitSum (reference.map (fun i => (prime i, smoothLogCount P (t + phase i))))) -
      m * (forcingWeightedMinimum prime phase order.toFinset -
        clockDigitSum (reference.map (fun i => (prime i, phase i))))| ≤
      2 * ((order.map prime).prod - 1) * ε := by
  let actual : ι → ℝ := fun i => smoothLogCount P (t + phase i)
  let approx : ι → ℝ := fun i => c + m * phase i
  have hd := clockDigitSum_map_error order prime actual approx hp happrox
  have hd' := clockDigitSum_map_error reference prime actual approx
    (fun i hi => hp i (hperm.mem_iff.mpr hi)) (fun i hi => happrox i (hperm.mem_iff.mpr hi))
  have hprod : (order.map prime).prod = (reference.map prime).prod :=
    (hperm.map prime).prod_eq
  rw [← hprod] at hd'
  have hdiff := abs_sub
    (clockDigitSum (order.map (fun i => (prime i, actual i))) -
      clockDigitSum (order.map (fun i => (prime i, approx i))))
    (clockDigitSum (reference.map (fun i => (prime i, actual i))) -
      clockDigitSum (reference.map (fun i => (prime i, approx i))))
  have hbound := hdiff.trans (add_le_add hd hd')
  have hmodel :
      clockDigitSum (order.map (fun i => (prime i, approx i))) -
        clockDigitSum (reference.map (fun i => (prime i, approx i))) =
      m * (forcingWeightedMinimum prime phase order.toFinset -
        clockDigitSum (reference.map (fun i => (prime i, phase i)))) := by
    dsimp [approx]
    rw [clockDigitSum_map_affine, clockDigitSum_map_affine, ← hprod,
      chronological_clockDigitSum_eq_weightedMinimum prime phase order hn horder]
    ring
  convert hbound using 2
  · rw [← hmodel]
    dsimp [actual]
    ring
  · ring

theorem forcing_correction_large_of_curvature {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    {A B c t h k u₀ u₁ u₂ u₃ ε threshold : ℝ}
    (hh : 0 ≤ h) (hk : 0 ≤ k) (ht : A ≤ t) (hend : t + h + k ≤ B)
    (hcurv : (∀ x ∈ Set.Icc A B, c ≤ deriv (deriv f) x) ∨
      (∀ x ∈ Set.Icc A B, deriv (deriv f) x ≤ -c))
    (h₀ : |u₀ - f t| ≤ ε) (h₁ : |u₁ - f (t + h)| ≤ ε)
    (h₂ : |u₂ - f (t + k)| ≤ ε) (h₃ : |u₃ - f (t + h + k)| ≤ ε)
    (hmargin : threshold + 4 * ε < c * h * k) :
    threshold < |u₃ - u₁ - u₂ + u₀| := by
  have herr : |(u₃ - u₁ - u₂ + u₀) -
      (f (t + h + k) - f (t + h) - f (t + k) + f t)| ≤ 4 * ε := by
    rw [show (u₃ - u₁ - u₂ + u₀) - (f (t + h + k) - f (t + h) - f (t + k) + f t) =
      ((u₃ - f (t + h + k)) - (u₁ - f (t + h))) - (u₂ - f (t + k)) +
        (u₀ - f t) by ring]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h₃ h₁)) h₂))
      h₀).trans (by ring_nf; exact le_rfl))
  have hlower : c * h * k ≤ |f (t + h + k) - f (t + h) - f (t + k) + f t| := by
    rcases hcurv with hpos | hneg
    · exact (second_difference_lower_bound hf hf' hh hk ht hend hpos).trans (le_abs_self _)
    · have hf'' : Differentiable ℝ (deriv (-f)) := by
        rw [deriv.neg']
        exact hf'.neg
      have hn : ∀ x ∈ Set.Icc A B, c ≤ deriv (deriv (-f)) x := by
        intro x hx
        rw [deriv.neg']
        change c ≤ deriv (-deriv f) x
        rw [deriv.neg]
        linarith [hneg x hx]
      have hb := second_difference_lower_bound hf.neg hf'' hh hk ht hend hn
      exact (show c * h * k ≤ -(f (t + h + k) - f (t + h) - f (t + k) + f t) by
        simp only [Pi.neg_apply] at hb
        linarith).trans (neg_le_abs _)
  have habs := abs_sub_abs_le_abs_sub
    (f (t + h + k) - f (t + h) - f (t + k) + f t) (u₃ - u₁ - u₂ + u₀)
  rw [abs_sub_comm] at habs
  linarith

end Erdos269Proof

end
