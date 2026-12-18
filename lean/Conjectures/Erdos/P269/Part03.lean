import Conjectures.Erdos.P269.Part02
noncomputable section
/- Inlined local module MainFilterSpectralTube. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Every sufficiently close genuine clock lies in the physical spectral tube. -/
namespace Erdos269Proof

open Matrix

theorem main_section_reference_difference_bound {r : ℕ}
    (period : Fin r → ℝ) (ref : Fin r) (hp : 0 < period ref)
    (n n' : ℤ) {L U : ℝ} (hn : L ≤ (n : ℝ) * period ref ∧ (n : ℝ) * period ref ≤ U)
    (hn' : L ≤ (n' : ℝ) * period ref ∧ (n' : ℝ) * period ref ≤ U) :
    |period ref * (((mainNearestClock period ref n' - mainNearestClock period ref n) ref : ℤ) : ℝ)| ≤
      U - L := by
  simp only [Pi.sub_apply, main_nearest_clock_ref period ref _ hp, Int.cast_sub, mul_sub]
  rw [abs_le]
  constructor <;> nlinarith [hn.1, hn.2, hn'.1, hn'.2]

theorem main_close_clock_in_spectral_tube {r m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W)
    (A : Matrix (Fin m) (Fin r) ℤ) (hW : W = meshModeKernel A)
    (v : Fin r → ℝ) (ref : Fin r) (z : Fin r → ℤ)
    {B E R low ε c M : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε) (hc : 0 < c) (hM : 0 ≤ M)
    (hR : 0 ≤ R) (hlow : 0 ≤ low)
    (hmodes : ∀ j, spectralMode v B E (A.row j))
    (hu : ∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j) ∧
      ((u : EuclideanSpace ℝ (Fin r)) j) ≤ M)
    (hv : ∀ j, c ≤ v j ∧ v j ≤ M)
    (hnear : ∀ j, |v j - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε)
    (htime : |(v ref)⁻¹ * (z ref : ℝ)| ≤ R)
    (hspread : ∀ j, |mainClockPhase (fun i => (v i)⁻¹) ref z j| ≤ low)
    (hsmall : R * E + (r : ℝ) * (B * (M * low)) < 1) :
    ∃ x : W, (x : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r z ∧
      x ∈ witnessIntegerLattice W ∧
      |meshReferenceTime W u ref x| ≤ M / c * R ∧
      ‖x - (meshReferenceTime W u ref x) • u‖ ≤
        (r : ℝ) * (M * (low + 2 * ((M * (R + low)) * ε / c ^ 2))) := by
  let time := (v ref)⁻¹ * (z ref : ℝ)
  let phase := mainClockPhase (fun i => (v i)⁻¹) ref z
  have hfactor (j : Fin r) : (z j : ℝ) - time * v j = v j * phase j := by
    dsimp [time, phase, mainClockPhase]
    field_simp [(hc.trans_le (hv j).1).ne', (hc.trans_le (hv ref).1).ne']
    <;> ring
  have hclose (j : Fin r) : |(z j : ℝ) - time * v j| ≤ M * low := by
    rw [hfactor, abs_mul, abs_of_pos (hc.trans_le (hv j).1)]
    exact mul_le_mul (hv j).2 (hspread j) (abs_nonneg _) hM
  have hmember : integerEuclideanCast r z ∈ W := by
    rw [hW]
    apply small_integer_clock_tuple_mem_meshKernel A v z time hB hmodes hclose
    exact (add_le_add (mul_le_mul_of_nonneg_right htime hE) le_rfl).trans_lt hsmall
  let x : W := ⟨integerEuclideanCast r z, hmember⟩
  have hx : x ∈ witnessIntegerLattice W :=
    (mem_integerEuclideanLattice _).mpr ⟨z, rfl⟩
  have hheight (j : Fin r) : |(z j : ℝ)| ≤ M * (R + low) := by
    calc
      _ = |((z j : ℝ) - time * v j) + time * v j| := by rw [sub_add_cancel]
      _ ≤ |(z j : ℝ) - time * v j| + |time * v j| := abs_add_le _ _
      _ ≤ M * low + R * M := by
        apply add_le_add (hclose j)
        rw [abs_mul, abs_of_pos (hc.trans_le (hv j).1)]
        exact mul_le_mul htime (hv j).2 (hc.trans_le (hv j).1).le hR
      _ = _ := by ring
  let t := meshReferenceTime W u ref
  have ht : |t x| ≤ M / c * R := by
    have heq : t x = (v ref / ((u : EuclideanSpace ℝ (Fin r)) ref)) * time := by
      rw [meshReferenceTime_apply]
      change (z ref : ℝ) / ((u : EuclideanSpace ℝ (Fin r)) ref) = _
      dsimp [time]
      field_simp [(hc.trans_le (hv ref).1).ne', (hc.trans_le (hu ref).1).ne']
    rw [heq, abs_mul, abs_of_pos (div_pos (hc.trans_le (hv ref).1) (hc.trans_le (hu ref).1))]
    exact mul_le_mul (div_le_div₀ hM (hv ref).2 hc (hu ref).1)
      htime (abs_nonneg _) (div_nonneg hM hc.le)
  let err := 2 * ((M * (R + low)) * ε / c ^ 2)
  have herr' (j : Fin r) : |mainModelPhase W u ref j x - phase j| ≤ err :=
    main_physical_model_phase_bound W u x v z ref rfl hc hε
      (mul_nonneg hM (add_nonneg hR hlow)) (fun j => (hu j).1)
      (fun j => (hv j).1) hnear hheight j
  have hphase (j : Fin r) : |mainModelPhase W u ref j x| ≤ low + err := by
    have h := abs_add_le (mainModelPhase W u ref j x - phase j) (phase j)
    rw [sub_add_cancel] at h
    linarith [herr' j, hspread j]
  have hcoord (j : Fin r) :
      |((x - t x • u : W) : EuclideanSpace ℝ (Fin r)) j| ≤ M * (low + err) := by
    rw [← mainModelPhase_residual W u x ref j (hc.trans_le (hu j).1).ne',
      abs_mul, abs_of_pos (hc.trans_le (hu j).1)]
    exact mul_le_mul (hu j).2 (hphase j) (abs_nonneg _) hM
  refine ⟨x, rfl, hx, ht, ?_⟩
  exact meshIntegerBasis_norm_le _ (mul_nonneg hM (add_nonneg hlow (by positivity))) hcoord

theorem main_spectral_norm_body {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref : Fin r)
    (hut : meshReferenceTime W u ref u = 1) {T P : ℝ}
    (hT : 0 < T) (hP : 0 < P)
    (ht : |meshReferenceTime W u ref x| ≤ T)
    (hp : ‖x - meshReferenceTime W u ref x • u‖ ≤ P) :
    meshNormalizedCoordinates (meshReferenceTime W u ref) u hut hT.ne' hP.ne' x ∈
      meshTimePhaseBody (Metric.closedBall 0 1) := by
  apply (meshNormalizedCoordinates_body_mem _ u hut hT hP x _).mpr
  refine ⟨ht, ?_⟩
  rw [mem_closedBall_zero_iff]
  change ‖(P⁻¹ • (x - meshReferenceTime W u ref x • u) : W)‖ ≤ 1
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), mul_comm, ← div_eq_mul_inv]
  exact (div_le_one₀ hP).mpr hp

end Erdos269Proof



end

/- Inlined local module MainFilterSpectralBad. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The exceptional set for one anchor is bounded by the physical spectral mesh count. -/
namespace Erdos269Proof

open MeasureTheory Matrix
open scoped Classical Pointwise

theorem main_bad_reference_sample_bound {r m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (u : W) (A : Matrix (Fin m) (Fin r) ℤ) (hW : W = meshModeKernel A)
    (v : Fin r → ℝ) (ref : Fin r) (S : Finset ℤ) (anchor : ℤ) (ha : anchor ∈ S)
    {B E ε c M L U T P low δ : ℝ}
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε) (hc : 0 < c) (hM : 0 ≤ M)
    (hLU : L ≤ U) (hlow : 0 ≤ low)
    (hmodes : ∀ j, spectralMode v B E (A.row j))
    (hu : ∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j) ∧
      ((u : EuclideanSpace ℝ (Fin r)) j) ≤ M)
    (hv : ∀ j, c ≤ v j ∧ v j ≤ M)
    (hnear : ∀ j, |v j - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε)
    (hsection : ∀ n ∈ S, L ≤ (n : ℝ) * (v ref)⁻¹ ∧ (n : ℝ) * (v ref)⁻¹ ≤ U)
    (hsmall : (U - L) * E + (r : ℝ) * (B * (M * low)) < 1)
    (hT : M / c * (U - L) ≤ T)
    (hP : (r : ℝ) * (M * (low + 2 * ((M * (U - L + low)) * ε / c ^ 2))) ≤ P)
    (e : W ≃L[ℝ] F) (body : Set F) (hconv : Convex ℝ body)
    (hball : Metric.closedBall 0 1 ⊆ body) (hbounded : Bornology.IsBounded body)
    (hmeasure : MeasurableSet body)
    (he : ∀ x : W, |meshReferenceTime W u ref x| ≤ T →
      ‖x - meshReferenceTime W u ref x • u‖ ≤ P → e x ∈ body)
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (hb : Submodule.span ℤ (Set.range b) = ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap)
    (hδ : 0 < δ) (hshort : ∀ j, ‖b j‖ ≤ δ) (hsmallBasis : (Module.finrank ℝ F : ℝ) * δ ≤ 1) :
    (((S.filter (fun n =>
      ∀ j, |mainClockPhase (fun i => (v i)⁻¹) ref
        (mainNearestClock (fun i => (v i)⁻¹) ref n -
          mainNearestClock (fun i => (v i)⁻¹) ref anchor) j| < low)).card : ℝ)) ≤
      (1 + (Module.finrank ℝ F : ℝ) * δ) ^ Module.finrank ℝ F *
        (volume.real (e.symm '' body) / ZLattice.covolume (witnessIntegerLattice W)) := by
  classical
  let period := fun i => (v i)⁻¹
  have hper : 0 < period ref := inv_pos.mpr (hc.trans_le (hv ref).1)
  let clock := mainNearestClock period ref
  let z (n : ℤ) := clock n - clock anchor
  let bad (n : ℤ) := ∀ j, |mainClockPhase period ref (z n) j| < low
  let Bad := S.filter bad
  let lattice := witnessIntegerLattice W
  obtain ⟨points, hpoints, _, hcount⟩ := physical_lattice_translated_mesh
    lattice e.symm b hb hδ hshort hconv hball hbounded hmeasure 0 hsmallBasis
  have hactual (n : ℤ) (hn : n ∈ Bad) :
      ∃ x ∈ points, (((x : lattice) : W) : EuclideanSpace ℝ (Fin r)) =
        integerEuclideanCast r (z n) := by
    obtain ⟨hns, hnbad⟩ := Finset.mem_filter.mp hn
    have ht : |period ref * (((z n) ref : ℤ) : ℝ)| ≤ U - L :=
      main_section_reference_difference_bound period ref hper anchor n (hsection anchor ha) (hsection n hns)
    obtain ⟨x, hcast, hx, hxt, hxp⟩ := main_close_clock_in_spectral_tube
      W u A hW v ref (z n) hB hE hε hc hM (sub_nonneg.mpr hLU) hlow hmodes hu hv
      hnear ht (fun j => (hnbad j).le) hsmall
    have hnorm : e x ∈ body := he x (hxt.trans hT) (hxp.trans hP)
    refine ⟨⟨x, hx⟩, (hpoints _).mpr ?_, hcast⟩
    exact ⟨e x, by simpa only [zero_vadd] using hnorm, e.symm_apply_apply x⟩
  let embed (n : ℤ) : lattice := if h : n ∈ Bad then Classical.choose (hactual n h) else 0
  have hembed (n : ℤ) (hn : n ∈ Bad) :
      embed n ∈ points ∧ ((embed n : W) : EuclideanSpace ℝ (Fin r)) =
        integerEuclideanCast r (z n) := by
    simp only [embed, dite_eq_left hn]
    exact Classical.choose_spec (hactual n hn)
  have hle : Bad.card ≤ points.card := by
    apply Finset.card_le_card_of_injOn embed (fun n hn => (hembed n hn).1)
    intro a ha b hb heq
    have hz : z a = z b := integerEuclideanCast_injective r
      ((hembed a ha).2.symm.trans ((congrArg (fun x : lattice =>
        ((x : W) : EuclideanSpace ℝ (Fin r))) heq).trans (hembed b hb).2))
    have hr := congrFun hz ref
    change clock a ref - clock anchor ref = clock b ref - clock anchor ref at hr
    simp only [clock, main_nearest_clock_ref period ref _ hper] at hr
    omega
  change (Bad.card : ℝ) ≤ _
  exact (Nat.cast_le.mpr hle).trans hcount

end Erdos269Proof

end

/- Inlined local module MainFilterSpectralPair. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A terminal clock pair from the physical normalization of the spectral lattice. -/
namespace Erdos269Proof

open scoped Classical

theorem main_terminal_pair_from_spectral_basis {r : ℕ} {β F : Type*} [Fintype β] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref i j : Fin r)
    (hut : meshReferenceTime W u ref u = 1) (hdim : 3 ≤ Module.finrank ℝ W)
    {T P c δ ρ : ℝ} (hT : 0 < T) (hP : 0 < P) (hc : 0 < c) (hρ : 0 < ρ)
    (hu : ∀ k, c ≤ ((u : EuclideanSpace ℝ (Fin r)) k))
    (hsmall : (Fintype.card β : ℝ) * δ / 2 ≤ min 1 c)
    (e : W ≃L[ℝ] F)
    (he : ∀ x, |meshReferenceTime W u ref x| ≤ T * ‖e x‖ ∧
      ∀ k, |mainModelPhase W u ref k x| ≤ P * ‖e x‖ / c)
    (b : Module.Basis β ℝ F)
    (hb : Submodule.span ℤ (Set.range b) = ZLattice.comap ℝ (witnessIntegerLattice W)
      e.symm.toLinearMap)
    (hshort : ∀ k, ‖b k‖ ≤ δ) :
    ∃ x ∈ witnessIntegerLattice W,
      T ≤ meshReferenceTime W u ref x ∧ meshReferenceTime W u ref x ≤ 3 * T ∧
      (∀ k, |mainModelPhase W u ref k x| ≤ ρ + P) ∧
      (∃ k, ρ - P ≤ |mainModelPhase W u ref k x|) ∧
      |mainModelPhase W u ref i x - mainModelPhase W u ref j x| ≤ 2 * P := by
  let t := meshReferenceTime W u ref
  let bp := b.map e.symm.toLinearEquiv
  have hbp (k : β) : bp k ∈ witnessIntegerLattice W := by
    have hmem : b k ∈ Submodule.span ℤ (Set.range b) :=
      Submodule.subset_span ⟨k, rfl⟩
    exact (show b k ∈ ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap from
      hb ▸ hmem)
  have hnorm (k : β) : ‖e (bp k)‖ ≤ δ := by
    have h : e (bp k) = b k := e.apply_symm_apply (b k)
    rw [h]
    exact hshort k
  have hbound (k : β) : |t (bp k)| ≤ T * δ ∧
      ∀ l, |mainModelPhase W u ref l (bp k)| ≤ P * δ / c := by
    obtain ⟨htime, hphase⟩ := he (bp k)
    exact ⟨htime.trans (mul_le_mul_of_nonneg_left (hnorm k) hT.le),
      fun l => (hphase l).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hnorm k) hP.le) hc.le)⟩
  apply main_terminal_pair_from_short_basis bp (witnessIntegerLattice W) hbp
    t.toLinearMap (fun k => (mainModelPhase W u ref k).toLinearMap) i j
    (fun x hx hp => mainModelPhase_separates W u x ref (fun k => (hc.trans_le (hu k)).ne') hx hp)
    hdim u hut
    (fun k => mainModelPhase_on_direction W u ref k (hc.trans_le (hu k)).ne' hut) T ρ P hρ
  · have hsum : (∑ k : β, |t (bp k)|) ≤ (Fintype.card β : ℝ) * (T * δ) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hbound k).1))
    change (1 / 2 : ℝ) * (∑ k, |t (bp k)|) ≤ T
    calc
      _ ≤ (1 / 2 : ℝ) * ((Fintype.card β : ℝ) * (T * δ)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = T * ((Fintype.card β : ℝ) * δ / 2) := by ring
      _ ≤ T := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (hsmall.trans (min_le_left _ _)) hT.le
  · intro l
    have hsum : (∑ k : β, |mainModelPhase W u ref l (bp k)|) ≤
        (Fintype.card β : ℝ) * (P * δ / c) := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
        (Finset.sum_le_sum (s := Finset.univ) (fun k _ => (hbound k).2 l))
    change (1 / 2 : ℝ) * (∑ k, |mainModelPhase W u ref l (bp k)|) ≤ P
    calc
      _ ≤ (1 / 2 : ℝ) * ((Fintype.card β : ℝ) * (P * δ / c)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = P / c * ((Fintype.card β : ℝ) * δ / 2) := by ring
      _ ≤ P / c * c := mul_le_mul_of_nonneg_left
        (hsmall.trans (min_le_right _ _)) (div_nonneg hP.le hc.le)
      _ = P := div_mul_cancel₀ _ hc.ne'

end Erdos269Proof


end

/- Inlined local module MainFilterSpectralActual. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The model terminal pair gives genuine integer clock times and physical gaps. -/
namespace Erdos269Proof

open Matrix

theorem main_model_terminal_to_genuine {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (v : Fin r → ℝ)
    (ref i j : Fin r) {T P ρ c M ε : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hu : ∀ k, c ≤ ((u : EuclideanSpace ℝ (Fin r)) k) ∧
      ((u : EuclideanSpace ℝ (Fin r)) k) ≤ M)
    (hv : ∀ k, c ≤ v k)
    (herr : ∀ k, |v k - ((u : EuclideanSpace ℝ (Fin r)) k)| ≤ ε)
    (hx : x ∈ witnessIntegerLattice W)
    (ht : T ≤ meshReferenceTime W u ref x ∧ meshReferenceTime W u ref x ≤ 3 * T)
    (hphase : ∀ k, |mainModelPhase W u ref k x| ≤ ρ + P)
    (hwide : ∃ k, ρ - P ≤ |mainModelPhase W u ref k x|)
    (hpair : |mainModelPhase W u ref i x - mainModelPhase W u ref j x| ≤ 2 * P) :
    let E := 2 * ((M * (3 * T + ρ + P)) * ε / c ^ 2)
    let R := ((u : EuclideanSpace ℝ (Fin r)) ref) / v ref
    ∃ z : Fin r → ℤ, integerEuclideanCast r z ∈ W ∧
      R * T ≤ (v ref)⁻¹ * (z ref : ℝ) ∧
      (v ref)⁻¹ * (z ref : ℝ) ≤ R * (3 * T) ∧
      (∀ k, |mainClockPhase (fun k => (v k)⁻¹) ref z k| ≤ ρ + P + E) ∧
      (∃ k, ρ - P - E ≤ |mainClockPhase (fun k => (v k)⁻¹) ref z k|) ∧
      |(v i)⁻¹ * (z i : ℝ) - (v j)⁻¹ * (z j : ℝ)| ≤ 2 * P + 2 * E := by
  dsimp only
  obtain ⟨z, hz⟩ := (mem_integerEuclideanLattice (x : EuclideanSpace ℝ (Fin r))).mp hx
  have hcast : (x : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r z := hz
  have hcoord (k : Fin r) : ((x : EuclideanSpace ℝ (Fin r)) k) = (z k : ℝ) := by
    rw [hz]
  let E := 2 * ((M * (3 * T + ρ + P)) * ε / c ^ 2)
  let R := ((u : EuclideanSpace ℝ (Fin r)) ref) / v ref
  let t := meshReferenceTime W u ref
  let φ := mainModelPhase W u ref
  let ψ := mainClockPhase (fun k => (v k)⁻¹) ref z
  have hR : 0 ≤ R := div_nonneg (hc.trans_le (hu ref).1).le (hc.trans_le (hv ref)).le
  have hnorm (k : Fin r) : |(z k : ℝ)| ≤ M * (3 * T + ρ + P) := by
    have hkPos := hc.trans_le (hu k).1
    have heq : (z k : ℝ) =
        ((u : EuclideanSpace ℝ (Fin r)) k) * (t x + φ k x) := by
      simp only [t, φ, mainModelPhase_apply]
      rw [← hcoord]
      field_simp [hkPos.ne'] <;> ring
    have hs : |t x + φ k x| ≤ 3 * T + ρ + P := by
      have hxpos : 0 ≤ t x := hT.le.trans ht.1
      have ht' : |t x| ≤ 3 * T := by
        rw [abs_of_nonneg hxpos]
        exact ht.2
      have h := (abs_add_le (t x) (φ k x)).trans (add_le_add ht' (hphase k))
      linarith
    rw [heq, abs_mul, abs_of_pos hkPos]
    exact mul_le_mul (hu k).2 hs (abs_nonneg _) hM
  have herr' (k : Fin r) : |φ k x - ψ k| ≤ E := by
    have h := main_physical_model_phase_bound W u x v z ref hcast hc hε
      (by
        apply mul_nonneg hM
        obtain ⟨k, hk⟩ := hwide
        linarith [(abs_nonneg (φ k x)), hphase k])
      (fun k => (hu k).1) hv herr hnorm k
    exact h
  have htime : (v ref)⁻¹ * (z ref : ℝ) = R * t x := by
    have h := physical_clock_time_eq_model_multiple W u x
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin r)) ref
      (hc.trans_le (hu ref).1).ne' (hc.trans_le (hv ref)).ne'
    change ((x : EuclideanSpace ℝ (Fin r)) ref) / v ref = R * t x at h
    simpa only [hcoord, div_eq_mul_inv, mul_comm] using h
  refine ⟨z, hcast ▸ x.property, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htime]
    exact mul_le_mul_of_nonneg_left ht.1 hR
  · rw [htime]
    exact mul_le_mul_of_nonneg_left ht.2 hR
  · intro k
    have ha := abs_add_le (ψ k - φ k x) (φ k x)
    rw [sub_add_cancel, abs_sub_comm] at ha
    change |ψ k| ≤ ρ + P + E
    linarith [herr' k, hphase k]
  · obtain ⟨k, hk⟩ := hwide
    refine ⟨k, ?_⟩
    have ha := abs_add_le (φ k x - ψ k) (ψ k)
    rw [sub_add_cancel] at ha
    change ρ - P - E ≤ |ψ k|
    linarith [herr' k]
  · have heq : (v i)⁻¹ * (z i : ℝ) - (v j)⁻¹ * (z j : ℝ) =
        (ψ i - φ i x) + (φ i x - φ j x) + (φ j x - ψ j) := by
      dsimp [ψ, mainClockPhase]
      ring
    rw [heq]
    have hab := (abs_add_le (ψ i - φ i x + (φ i x - φ j x)) (φ j x - ψ j)).trans
      (add_le_add_left (abs_add_le (ψ i - φ i x) (φ i x - φ j x)) _)
    rw [abs_sub_comm (ψ i) (φ i x)] at hab
    change _ ≤ 2 * P + 2 * E
    linarith [herr' i, herr' j]

end Erdos269Proof


end

/- Inlined local module SpectralMeshProjection. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Quantitative projection onto the common kernel of the short modes. -/

namespace Erdos269Proof

open Matrix

noncomputable def meshProjectionBound (r m : ℕ) (B : ℝ) : ℝ :=
  (m : ℝ) * ((m : ℝ) * B * ((Nat.factorial m : ℝ) *
    ((r : ℝ) * B ^ 2 + meshGramDetBound r m B) ^ m))

theorem meshModeKernel_near_vector {r m : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (hAi : Function.Injective Aᵀ.mulVec) (v : EuclideanSpace ℝ (Fin r))
    {B ε : ℝ} (hB : 0 ≤ B)
    (hA : ∀ j i, |(A j i : ℝ)| ≤ B)
    (hε : 0 ≤ ε) (hAv : ∀ j, |∑ i, (A j i : ℝ) * v i| ≤ ε) :
    ∃ u : meshModeKernel A, ∀ i,
      |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ meshProjectionBound r m B * ε := by
  let G := A * Aᵀ
  let d := G.det
  let F := Aᵀ * G.adjugate
  let H : ℝ := (r : ℝ) * B ^ 2
  let C : ℝ := (Nat.factorial m : ℝ) * (H + meshGramDetBound r m B) ^ m
  let A' := A.map (Int.castRingHom ℝ)
  let F' := F.map (Int.castRingHom ℝ)
  let b := A' *ᵥ (fun i => v i)
  let w := (d : ℝ)⁻¹ • (F' *ᵥ b)
  let u := v - WithLp.toLp 2 w
  have hG (i j : Fin m) : |(G i j : ℝ)| ≤ H := by
    simpa only [G, H, Fintype.card_fin] using integer_gram_entry_bound A hA i j
  have hd : d ≠ 0 := by
    simpa only [d, G, Matrix.transpose_transpose] using integer_injection_gram_det_ne_zero Aᵀ hAi
  have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hAdj (i j : Fin m) : |(G.adjugate i j : ℝ)| ≤ C := by
    simpa only [C, H, meshGramDetBound, Fintype.card_fin] using
      integer_adjugate_entry_bound G hd (by dsimp [H]; positivity) hG i j
  have hf (i : Fin r) (j : Fin m) : |F' i j| ≤ (m : ℝ) * B * C := by
    change |(F i j : ℝ)| ≤ _
    simpa only [F, Fintype.card_fin] using
      integer_matrix_product_entry_bound Aᵀ G.adjugate (fun i j => hA j i) hAdj i j
  have hb (j : Fin m) : |b j| ≤ ε := hAv j
  have hw (i : Fin r) : |w i| ≤ meshProjectionBound r m B * ε := by
    have hsum : |(F' *ᵥ b) i| ≤ (m : ℝ) * ((m : ℝ) * B * C * ε) := by
      change |∑ j, F' i j * b j| ≤ _
      calc
        _ ≤ ∑ j, |F' i j * b j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin m, (m : ℝ) * B * C * ε := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul]
          exact mul_le_mul (hf i j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hf i j))
        _ = _ := by simp
    have hi : |(d : ℝ)⁻¹| ≤ 1 := by
      rw [abs_inv, inv_le_one₀ (abs_pos.mpr hdr)]
      simpa only [← integer_matrix_det_cast, d] using integer_matrix_det_abs_lower G hd
    change |(d : ℝ)⁻¹ * (F' *ᵥ b) i| ≤ _
    rw [abs_mul]
    calc
      _ ≤ 1 * ((m : ℝ) * ((m : ℝ) * B * C * ε)) :=
        mul_le_mul hi hsum (abs_nonneg _) (by norm_num)
      _ = _ := by unfold meshProjectionBound; dsimp [C, H]; ring
  have hAF : A * F = d • 1 := by
    rw [show A * F = G * G.adjugate by simp only [F, G, Matrix.mul_assoc],
      Matrix.mul_adjugate]
  have hAF' : A' * F' = (d : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℤ => M.map (Int.castRingHom ℝ)) hAF
    rw [Matrix.map_mul] at h
    change A' * F' = _ at h ⊢
    rw [h]
    ext i j
    change (((d • (1 : Matrix (Fin m) (Fin m) ℤ)) i j : ℤ) : ℝ) =
      (d : ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ) i j
    by_cases hij : i = j <;> simp [Matrix.smul_apply, zsmul_eq_mul, Matrix.one_apply, hij]
  have hsolve : A' *ᵥ w = b := by
    rw [show w = (d : ℝ)⁻¹ • (F' *ᵥ b) from rfl,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAF', Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hdr, one_smul]
  have hu : u ∈ meshModeKernel A := by
    apply (mem_meshModeKernel A _).mpr
    intro j
    have h : A' *ᵥ ((fun i => v i) - w) = 0 := by
      rw [Matrix.mulVec_sub, show A' *ᵥ (fun i => v i) = b from rfl, hsolve, sub_self]
    exact congrFun h j
  refine ⟨⟨u, hu⟩, ?_⟩
  intro i
  have heq : v i - (u : EuclideanSpace ℝ (Fin r)) i = w i := by
    change v i - (v i - w i) = w i
    ring
  rw [heq]
  exact hw i

end Erdos269Proof

end

/- Inlined local module SpectralMeshData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The rational kernel, its lattice, and the model direction on a spectral plateau. -/

namespace Erdos269Proof

open Matrix

theorem spectral_plateau_mesh_data {r : ℕ}
    (v : EuclideanSpace ℝ (Fin r)) {R E H Q : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hplateau : spectralSpan (fun i => v i) R E = spectralSpan (fun i => v i) H Q) :
    let m := Module.finrank ℚ (spectralSpan (fun i => v i) R E)
    ∃ A : Matrix (Fin m) (Fin r) ℤ,
      (∀ j, spectralMode (fun i => v i) R E (A.row j)) ∧
      Function.Injective Aᵀ.mulVec ∧
      spectralSpan (fun i => v i) H Q = Submodule.span ℚ
        (Set.range (fun j => spectralIntCast (A.row j))) ∧
      ∃ q ≤ m, ∃ s : ℕ, ∃ C : Matrix (Fin r) (Fin s) ℤ, ∃ u : integerColumnSpace C,
        Function.Injective C.mulVec ∧ integerColumnSpace C = meshModeKernel A ∧ s + q = r ∧
        (∀ i j, |(C i j : ℝ)| ≤ meshKernelHeight m r q R) ∧
        (∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ meshProjectionBound r m R * E) := by
  dsimp only
  let m := Module.finrank ℚ (spectralSpan (fun i => v i) R E)
  obtain ⟨a, ha, hli, hspan⟩ := spectralSpan_integer_basis (fun i => v i) R E
  let A : Matrix (Fin m) (Fin r) ℤ := fun j i => a j i
  have hAq : Function.Injective ((Aᵀ).map (Int.castRingHom ℚ)).mulVec :=
    Matrix.mulVec_injective_iff.mpr hli
  have hA : Function.Injective Aᵀ.mulVec := by
    intro x y hxy
    have hxyQ : (Aᵀ.map (Int.castRingHom ℚ)) *ᵥ ((Int.castRingHom ℚ) ∘ x) =
        (Aᵀ.map (Int.castRingHom ℚ)) *ᵥ ((Int.castRingHom ℚ) ∘ y) := by
      funext i
      rw [← (Int.castRingHom ℚ).map_mulVec, ← (Int.castRingHom ℚ).map_mulVec, hxy]
    have heq := hAq hxyQ
    funext i
    have hi : (x i : ℚ) = (y i : ℚ) := congrFun heq i
    exact_mod_cast hi
  have hrow (j : Fin m) : spectralMode (fun i => v i) R E (A.row j) := ha j
  have hAheight : ∀ j i, |(A j i : ℝ)| ≤ R := fun j i => (hrow j).1 i
  have hAeval : ∀ j, |∑ i, (A j i : ℝ) * v i| ≤ E := by
    intro j
    simpa only [spectralEval_intCast, Matrix.row_apply] using (hrow j).2
  obtain ⟨q, hq, s, C, hC, hW, hdim, hCbound⟩ := mesh_mode_kernel_integer_columns A hR hAheight
  obtain ⟨u, hu⟩ := meshModeKernel_near_vector A hA v hR hAheight hE hAeval
  let u' : integerColumnSpace C := ⟨u, hW.symm ▸ u.property⟩
  refine ⟨A, hrow, hA, ?_, q, hq, s, C, u', hC, hW, hdim, hCbound, hu⟩
  exact hplateau.symm.trans hspan.symm

end Erdos269Proof

end

/- Inlined local module SpectralMeshScales. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Polynomial dependence of the rational data and exponent budgets for the mesh. -/

namespace Erdos269Proof

theorem meshGramDetBound_polynomial (r s : ℕ) :
    PolynomialUpperBound (meshGramDetBound r s) := by
  have hG := (polynomialUpperBound_const r (by positivity)).mul (polynomialUpperBound_id.pow 2)
  exact (polynomialUpperBound_const s.factorial (by positivity)).mul (hG.pow s)

theorem meshExtensionBound_polynomial (r s : ℕ) :
    PolynomialUpperBound (meshExtensionBound r s) := by
  have hs := polynomialUpperBound_const s (by positivity)
  have hr := polynomialUpperBound_const r (by positivity)
  have hG := hr.mul (polynomialUpperBound_id.pow 2)
  have hC := (polynomialUpperBound_const s.factorial (by positivity)).mul
    ((hG.add (meshGramDetBound_polynomial r s)).pow s)
  exact (hs.mul polynomialUpperBound_id).mul
    ((hs.mul hC).mul (hr.mul polynomialUpperBound_id))

theorem meshProjectionBound_polynomial (r m : ℕ) :
    PolynomialUpperBound (meshProjectionBound r m) := by
  have hm := polynomialUpperBound_const m (by positivity)
  have hG := (polynomialUpperBound_const r (by positivity)).mul (polynomialUpperBound_id.pow 2)
  have hC := (polynomialUpperBound_const m.factorial (by positivity)).mul
    ((hG.add (meshGramDetBound_polynomial r m)).pow m)
  exact hm.mul ((hm.mul polynomialUpperBound_id).mul hC)

theorem eventually_mesh_rational_data (r : ℕ) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ h : ℝ, 0 ≤ h → ∀ m q s : ℕ, m ≤ r → q ≤ r → s ≤ r →
        meshProjectionBound r m (X ^ h) ≤ X ^ (h * d + ε) ∧
        meshGramDetBound r s (meshKernelHeight m r q (X ^ h)) ≤ X ^ (h * d + ε) ∧
        meshExtensionBound r s (meshKernelHeight m r q (X ^ h)) ≤ X ^ (h * d + ε) := by
  classical
  let ι := Fin (r + 1) × Fin (r + 1) × Fin (r + 1)
  let projection : ι → ℝ → ℝ := fun i => meshProjectionBound r i.1
  let gram : ι → ℝ → ℝ := fun i B =>
    meshGramDetBound r i.2.2 (meshKernelHeight i.1 r i.2.1 B)
  let extend : ι → ℝ → ℝ := fun i B =>
    meshExtensionBound r i.2.2 (meshKernelHeight i.1 r i.2.1 B)
  let f : ι → ℝ → ℝ := fun i B => projection i B + gram i B + extend i B
  have hp (i : ι) : PolynomialUpperBound (projection i) := meshProjectionBound_polynomial r i.1
  have hg (i : ι) : PolynomialUpperBound (gram i) :=
    (meshGramDetBound_polynomial r i.2.2).comp (meshKernelHeight_polynomial i.1 r i.2.1)
  have he (i : ι) : PolynomialUpperBound (extend i) :=
    (meshExtensionBound_polynomial r i.2.2).comp (meshKernelHeight_polynomial i.1 r i.2.1)
  have hsup := polynomialUpperBound_finite_sup f (fun i => ((hp i).add (hg i)).add (he i))
  obtain ⟨d, hd⟩ := hsup.eventually_uniform_power
  refine ⟨d, ?_⟩
  intro ε hε
  filter_upwards [hd ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with X hX hpos
  intro h hh m q s hm hq hs
  let i : ι := (⟨m, by omega⟩, ⟨q, by omega⟩, ⟨s, by omega⟩)
  let B := X ^ h
  have hbound : f i B ≤ X ^ (h * d + ε) :=
    (Finset.le_sup' (fun i => f i B) (Finset.mem_univ i)).trans (hX h hh)
  obtain ⟨_, _, _, hp0⟩ := hp i
  obtain ⟨_, _, _, hg0⟩ := hg i
  obtain ⟨_, _, _, he0⟩ := he i
  have hB : 0 ≤ B := Real.rpow_nonneg hpos.le _
  have hP := (hp0 _ hB).1
  have hG := (hg0 _ hB).1
  have hE := (he0 _ hB).1
  change projection i B ≤ _ ∧ gram i B ≤ _ ∧ extend i B ≤ _
  dsimp only [f] at hbound
  exact ⟨by linarith, by linarith, by linarith⟩

theorem spectral_mesh_power_budget {r : ℕ} {X R A D b T ε g ρ β ζ ξ H Q margin : ℝ}
    (hX : 1 ≤ X) (hR : 0 ≤ R) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hb : 0 ≤ b) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hRexp : R ≤ X ^ ρ) (hAexp : A ≤ X ^ g) (hDexp : D ≤ X ^ g)
    (hbexp : b ≤ X ^ β) (hTexp : T ≤ X ^ ζ) (hεexp : ε ≤ X ^ ξ)
    (hconstant : (r : ℝ) ≤ X ^ margin) (hsum : (2 : ℝ) ≤ X ^ margin)
    (hheight : g + (ρ + β) ≤ H) (htime : g + (ρ + ζ) ≤ Q - margin)
    (herr : margin + (g + (ρ + β)) + ξ ≤ Q - margin) :
    A * (R * b) ≤ X ^ H ∧ D * (R * T) + (r : ℝ) * (A * (R * b)) * ε ≤ X ^ Q := by
  have hx : 0 < X := by linarith
  have hA' : A * (R * b) ≤ X ^ (g + (ρ + β)) := by
    rw [Real.rpow_add hx, Real.rpow_add hx]
    exact mul_le_mul hAexp (mul_le_mul hRexp hbexp hb (Real.rpow_nonneg hx.le _))
      (mul_nonneg hR hb) (Real.rpow_nonneg hx.le _)
  have hD' : D * (R * T) ≤ X ^ (Q - margin) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hX htime)
    rw [Real.rpow_add hx, Real.rpow_add hx]
    exact mul_le_mul hDexp (mul_le_mul hRexp hTexp hT (Real.rpow_nonneg hx.le _))
      (mul_nonneg hR hT) (Real.rpow_nonneg hx.le _)
  have hε' : (r : ℝ) * (A * (R * b)) * ε ≤ X ^ (Q - margin) := by
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hX herr)
    rw [Real.rpow_add hx, Real.rpow_add hx]
    exact mul_le_mul
      (mul_le_mul hconstant hA' (mul_nonneg hA (mul_nonneg hR hb)) (Real.rpow_nonneg hx.le _))
      hεexp hε (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _))
  refine ⟨hA'.trans (Real.rpow_le_rpow_of_exponent_le hX hheight), ?_⟩
  calc
    _ ≤ X ^ (Q - margin) + X ^ (Q - margin) := add_le_add hD' hε'
    _ = 2 * X ^ (Q - margin) := by ring
    _ ≤ X ^ margin * X ^ (Q - margin) :=
      mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hx.le _)
    _ = X ^ Q := by rw [← Real.rpow_add hx]; congr 1; ring

theorem spectral_mesh_time_phase_budget {r : ℕ}
    {X A D K ε L P τ ℓ a C g H margin : ℝ}
    (hX : 1 ≤ X) (hA : 0 ≤ A) (hD : 0 ≤ D) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hAexp : A ≤ X ^ g) (hDexp : D ≤ X ^ g) (hKexp : K ≤ X ^ margin)
    (hεexp : ε ≤ X ^ (g - τ - ℓ))
    (hL : X ^ (τ * (1 - 4 * a)) ≤ L) (hP : X ^ (-(τ * C * a)) ≤ P)
    (hconstant : (r : ℝ) ≤ X ^ margin) (hsum : (2 : ℝ) ≤ X ^ margin)
    (hheight : g + τ * (C + 2) * a + margin ≤ H)
    (htime : g + 6 * τ * a + margin ≤ ℓ)
    (herr : 2 * g + τ * (C + 2) * a + 3 * margin ≤ 2 * ℓ) :
    A * (X ^ (τ * (2 * a)) * (K / P)) ≤ X ^ H ∧
      D * (X ^ (τ * (2 * a)) * L⁻¹) +
        (r : ℝ) * (A * (X ^ (τ * (2 * a)) * (K / P))) * ε ≤ X ^ (-τ + ℓ) := by
  have hx : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hLp : 0 < L := (Real.rpow_pos_of_pos hx _).trans_le hL
  have hPp : 0 < P := (Real.rpow_pos_of_pos hx _).trans_le hP
  have hTop : L⁻¹ ≤ X ^ (-(τ * (1 - 4 * a))) := by
    rw [Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) hL
  have hphase : K / P ≤ X ^ (margin + τ * C * a) := by
    rw [div_eq_mul_inv, Real.rpow_add hx]
    refine mul_le_mul hKexp ?_ (inv_nonneg.mpr hPp.le) (Real.rpow_nonneg hx.le _)
    rw [← neg_neg (τ * C * a), Real.rpow_neg hx.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx _) hP
  exact spectral_mesh_power_budget hX (Real.rpow_nonneg hx.le _) hA hD
    (div_nonneg hK hPp.le) (inv_nonneg.mpr hLp.le) hε le_rfl hAexp hDexp hphase hTop
    hεexp hconstant hsum (by linarith) (by linarith) (by linarith)

end Erdos269Proof

end

/- Inlined local module SpectralMeshUniform. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! One normalized basis bound for all time and phase radii on the spectral scales. -/

namespace Erdos269Proof

open Filter Matrix
open scoped Topology

theorem eventually_uniform_spectral_mesh_data {r : ℕ} (hr : 3 ≤ r)
    (v : EuclideanSpace ℝ (Fin r)) (ref : Fin r) {c : ℝ} (hc : 0 < c) (hv : 2 * c ≤ v ref) :
    ∃ d : ℕ, ∀ h H τ ℓ μ : ℝ, 0 ≤ h → 0 < μ →
      let g := h * d + μ
      g - τ - ℓ < 0 →
      ∀ᶠ X : ℝ in atTop,
        spectralSpan (fun i => v i) (X ^ h) (X ^ (-τ - ℓ)) =
          spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) →
        Module.finrank ℚ (spectralSpan (fun i => v i) (X ^ h) (X ^ (-τ - ℓ))) ≤ r - 3 →
        ∃ m ≤ r - 3, ∃ A : Matrix (Fin m) (Fin r) ℤ,
          (∀ j, spectralMode (fun i => v i) (X ^ h) (X ^ (-τ - ℓ)) (A.row j)) ∧
          spectralSpan (fun i => v i) (X ^ H) (X ^ (-τ + ℓ)) =
            Submodule.span ℚ (Set.range (fun j => spectralIntCast (A.row j))) ∧
          ∃ s ≥ 3, ∃ D : Matrix (Fin r) (Fin s) ℤ, Function.Injective D.mulVec ∧
            integerColumnSpace D = meshModeKernel A ∧
            ∃ B ≥ 0, (∀ i j, |(D i j : ℝ)| ≤ B) ∧
              meshGramDetBound r s B ≤ X ^ g ∧ meshExtensionBound r s B ≤ X ^ g ∧
              ∃ u : integerColumnSpace D,
                (∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ X ^ (g - τ - ℓ)) ∧
                X ^ (g - τ - ℓ) ≤ c ∧ meshReferenceTime (integerColumnSpace D) u ref u = 1 ∧
                ‖meshReferenceTime (integerColumnSpace D) u ref‖ + 1 +
                  ‖meshReferenceTime (integerColumnSpace D) u ref‖ * ‖u‖ ≤ X ^ μ ∧
                (r : ℝ) ≤ X ^ μ ∧ (2 : ℝ) ≤ X ^ μ := by
  obtain ⟨d, hd⟩ := eventually_mesh_rational_data r
  refine ⟨d, ?_⟩
  intro h H τ ℓ μ hh hμ
  dsimp only
  let g := h * (d : ℝ) + μ
  intro hErr
  let K : ℝ := c⁻¹ + 1 + c⁻¹ * (‖v‖ + (r : ℝ))
  have hnear :
      Tendsto (fun X : ℝ => X ^ (g - τ - ℓ)) atTop (𝓝 0) := by
    have hn : 0 < -(g - τ - ℓ) := neg_pos.mpr hErr
    simpa only [neg_neg] using tendsto_rpow_neg_atTop hn
  have hmin : 0 < min c 1 := lt_min hc zero_lt_one
  have hεsmall := hnear.eventually (eventually_le_nhds hmin)
  have hpower := tendsto_rpow_atTop hμ
  filter_upwards [eventually_ge_atTop (1 : ℝ), hd μ hμ, hεsmall,
    hpower.eventually (eventually_ge_atTop K),
    hpower.eventually (eventually_ge_atTop (r : ℝ)),
    hpower.eventually (eventually_ge_atTop (2 : ℝ))] with X hX hdata hnear' hKX hrX htwoX
  intro hplateau hrank
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hR : 0 ≤ X ^ h := Real.rpow_nonneg hXp.le _
  have hE : 0 ≤ X ^ (-τ - ℓ) := Real.rpow_nonneg hXp.le _
  obtain ⟨A, hrows, _, hspan, q, hq, s, D, u, hD, hW, hdim, hDheight, huclose⟩ :=
    spectral_plateau_mesh_data v hR hE hplateau
  let m := Module.finrank ℚ (spectralSpan (fun i => v i) (X ^ h) (X ^ (-τ - ℓ)))
  have hm : m ≤ r := by omega
  have hqs : q ≤ r := by omega
  have hsr : s ≤ r := by omega
  have hs : 3 ≤ s := by omega
  let B := meshKernelHeight m r q (X ^ h)
  have hB : 0 ≤ B := by
    obtain ⟨_, _, _, hp⟩ := meshKernelHeight_polynomial m r q
    exact (hp (X ^ h) hR).1
  obtain ⟨hProj, hGram, hExtend⟩ := hdata h hh m q s hm hqs hsr
  let ε := X ^ (g - τ - ℓ)
  have hε : 0 ≤ ε := Real.rpow_nonneg hXp.le _
  have hclose (i : Fin r) : |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ ε := by
    apply (huclose i).trans
    dsimp only [ε]
    rw [show g - τ - ℓ = g + (-τ - ℓ) by ring, Real.rpow_add hXp]
    exact mul_le_mul_of_nonneg_right hProj hE
  have hεc : ε ≤ c := hnear'.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hnear'.trans (min_le_right _ _)
  let t := meshReferenceTime (integerColumnSpace D) u ref
  obtain ⟨huRef, hKbound⟩ := meshReferenceTime_condition_bound (integerColumnSpace D) u v ref
    hc hε hεc hv hclose
  have hut : t u = 1 := meshReferenceTime_on_direction _ u ref (hc.trans_le huRef).ne'
  have hKL : ‖t‖ + 1 + ‖t‖ * ‖u‖ ≤ K := by
    apply hKbound.trans
    dsimp only [K]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_right (Nat.cast_nonneg _) hε1))
      (inv_nonneg.mpr hc.le))
  exact ⟨m, hrank, A, hrows, hspan, s, hs, D, hD, hW, B, hB, hDheight, hGram,
    hExtend, u, hclose, hεc, hut, hKL.trans hKX, hrX, htwoX⟩

theorem normalized_short_basis_on_spectral_scale {r m s : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ) (D : Matrix (Fin r) (Fin s) ℤ)
    (hD : Function.Injective D.mulVec) (hW : integerColumnSpace D = meshModeKernel A)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : integerColumnSpace D ≃L[ℝ] F) (u : integerColumnSpace D)
    (v : EuclideanSpace ℝ (Fin r)) {X B T P g H τ ℓ a C μ K : ℝ}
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
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F,
      Submodule.span ℤ (Set.range basis) =
        ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace D)) e.symm.toLinearMap ∧
      ∀ i, ‖basis i‖ ≤ latticeCoordinateConstant (Module.finrank ℝ F) / X ^ (τ * (2 * a)) := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hε := Real.rpow_nonneg hXp.le (g - τ - ℓ)
  have hA₀ : 0 ≤ meshExtensionBound r s B := by unfold meshExtensionBound meshGramDetBound; positivity
  have hD₀ : 0 ≤ meshGramDetBound r s B := by unfold meshGramDetBound; positivity
  obtain ⟨hh', he'⟩ := spectral_mesh_time_phase_budget hX hA₀ hD₀ hK₀ hε
    hExtend hGram hK le_rfl hTscale hPscale hrX htwoX hheight htime herr
  exact short_normalized_basis_of_spectral_modes A D hD hW e u v hB hDheight
    (div_nonneg hK₀ hP.le) hε (Real.rpow_pos_of_pos hXp _) he heu hclose hspan hh' he'

end Erdos269Proof

end

/- Inlined local module SpectralMeshBoxVolume. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Uniform physical volume bounds for an anisotropically normalized clock box. -/

namespace Erdos269Proof

open MeasureTheory Measure
open scoped Pointwise ENNReal NNReal

theorem lipschitz_volume_image_le {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hfin : Module.finrank ℝ E = Module.finrank ℝ F) (B : Set E) :
    volume (f '' B) ≤ (K : ℝ≥0∞) ^ Module.finrank ℝ E * volume B := by
  rw [← (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := F)),
    ← (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := E)), ← hfin]
  simp only [euclideanHausdorffMeasure_def, Measure.smul_apply, nnreal_smul_coe_apply]
  have h := hf.hausdorffMeasure_image_le
    (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ)) B
  rw [ENNReal.rpow_natCast] at h
  exact (mul_le_mul_of_nonneg_left h zero_le).trans_eq (by ac_rfl)

theorem mesh_unscaled_inverse_norm_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    ‖(meshNormalizedCoordinates t u hu (T := 1) (P := 1)
      one_ne_zero one_ne_zero).symm.toContinuousLinearMap‖ ≤ 1 + ‖u‖ := by
  let e := meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let x := e.symm z
  have hf : t x = z.fst := by
    have ht := meshNormalizedCoordinates_fst t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero x
    change (e x).fst = 1⁻¹ * t x at ht
    rw [show e x = z from e.apply_symm_apply z, inv_one, one_mul] at ht
    exact ht.symm
  have hs : (z.snd : E) = x - t x • u := by
    have h := meshNormalizedCoordinates_snd t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero x
    change ((e x).snd : E) = 1⁻¹ • (x - t x • u) at h
    rw [show e x = z from e.apply_symm_apply z, inv_one, one_smul] at h
    exact h
  change ‖x‖ ≤ _
  calc
    _ = ‖(z.snd : E) + z.fst • u‖ := by rw [hs, ← hf, sub_add_cancel]
    _ ≤ ‖(z.snd : E)‖ + ‖z.fst • u‖ := norm_add_le _ _
    _ = ‖z.snd‖ + ‖z.fst‖ * ‖u‖ := by rw [norm_smul]; rfl
    _ ≤ ‖z‖ + ‖z‖ * ‖u‖ := add_le_add (WithLp.norm_snd_le ℝ z)
      (mul_le_mul_of_nonneg_right (WithLp.norm_fst_le ℝ z) (norm_nonneg u))
    _ = _ := by ring

theorem meshNormalizedCoordinates_box_image {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T P : ℝ}
    (hT : 0 < T) (hP : 0 < P) (B : Set t.toLinearMap.ker) :
    (meshNormalizedCoordinates t u hu hT.ne' hP.ne').symm '' meshTimePhaseBody B =
      (meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero).symm ''
        ((WithLp.ofLp : WithLp 2 (ℝ × t.toLinearMap.ker) → ℝ × t.toLinearMap.ker) ⁻¹'
          (Metric.closedBall (0 : ℝ) T ×ˢ (P • B))) := by
  let e := meshNormalizedCoordinates t u hu hT.ne' hP.ne'
  let e₁ := meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero
  let V := (WithLp.ofLp : WithLp 2 (ℝ × t.toLinearMap.ker) → ℝ × t.toLinearMap.ker) ⁻¹'
    (Metric.closedBall (0 : ℝ) T ×ˢ (P • B))
  change e.symm '' meshTimePhaseBody B = e₁.symm '' V
  ext x
  rw [e.symm.image_eq_preimage_symm, e₁.symm.image_eq_preimage_symm]
  change e x ∈ meshTimePhaseBody B ↔ e₁ x ∈ V
  rw [meshNormalizedCoordinates_body_mem t u hu hT hP]
  change _ ↔ (e₁ x).fst ∈ Metric.closedBall (0 : ℝ) T ∧ (e₁ x).snd ∈ P • B
  have hf : (e₁ x).fst = t x := by
    change (meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero x).fst = _
    rw [meshNormalizedCoordinates_fst, inv_one, one_mul]
  have hs : (e₁ x).snd = kernelProjection t.toLinearMap (meshTimeSection u)
      (meshTimeSection_right_inverse t u hu) x := by
    apply Subtype.ext
    have heq := meshNormalizedCoordinates_snd t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero x
    rw [inv_one, one_smul] at heq
    exact heq
  rw [hf, hs, mem_closedBall_zero_iff, Real.norm_eq_abs, Set.mem_smul_set_iff_inv_smul_mem₀ hP.ne']

theorem mesh_physical_box_volume_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    [MeasurableSpace t.toLinearMap.ker] [BorelSpace t.toLinearMap.ker]
    {T P M : ℝ} (hT : 0 < T) (hP : 0 < P) (hM : ‖u‖ ≤ M)
    {B : Set t.toLinearMap.ker} (hB : MeasurableSet B) (hbounded : Bornology.IsBounded B) :
    volume.real ((meshNormalizedCoordinates t u hu hT.ne' hP.ne').symm '' meshTimePhaseBody B) ≤
      (1 + M) ^ Module.finrank ℝ E * ((2 * T) * P ^ Module.finrank ℝ t.toLinearMap.ker * volume.real B) := by
  let F := WithLp 2 (ℝ × t.toLinearMap.ker)
  let e₁ := meshNormalizedCoordinates t u hu (T := 1) (P := 1) one_ne_zero one_ne_zero
  let V := (WithLp.ofLp : F → ℝ × t.toLinearMap.ker) ⁻¹'
    (Metric.closedBall (0 : ℝ) T ×ˢ (P • B))
  rw [meshNormalizedCoordinates_box_image t u hu hT hP]
  change volume.real (e₁.symm '' V) ≤ _
  let K : ℝ≥0 := ⟨1 + M, by linarith [norm_nonneg u]⟩
  have hLip : LipschitzWith K e₁.symm :=
    e₁.symm.toContinuousLinearMap.lipschitzWith_of_opNorm_le
      ((mesh_unscaled_inverse_norm_le t u hu).trans (add_le_add le_rfl hM))
  have hfin := e₁.symm.toLinearEquiv.finrank_eq
  have hVol := lipschitz_volume_image_le hLip hfin V
  have hVbounded : Bornology.IsBounded V := by
    have heq : V = WithLp.toLp 2 '' (Metric.closedBall (0 : ℝ) T ×ˢ (P • B)) := by
      ext x
      constructor
      · intro hx
        exact ⟨WithLp.ofLp x, hx, WithLp.toLp_ofLp 2 x⟩
      · rintro ⟨y, hy, rfl⟩
        exact hy
    rw [heq]
    exact (WithLp.prod_lipschitzWith_toLp 2 ℝ t.toLinearMap.ker).isBounded_image
      (Metric.isBounded_closedBall.prod (hbounded.smul₀ P))
  have hcalc := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.coe_ne_top) hVbounded.measure_lt_top.ne) hVol
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, hfin] at hcalc
  have hV : volume.real V =
      (2 * T) * P ^ Module.finrank ℝ t.toLinearMap.ker * volume.real B := by
    simpa only [zero_vadd] using mesh_time_phase_volume (0 : F) hB hT.le hP
  change volume.real (e₁.symm '' V) ≤ (1 + M) ^ Module.finrank ℝ E * volume.real V at hcalc
  rw [hV] at hcalc
  exact hcalc

theorem inner_product_unit_ball_volume_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    volume.real (Metric.closedBall (0 : E) 1) ≤ (2 : ℝ) ^ Module.finrank ℝ E := by
  let n := Module.finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let f : E → Fin n → ℝ := WithLp.ofLp ∘ b.repr
  have hf : MeasurePreserving f :=
    (PiLp.volume_preserving_ofLp (ι := Fin n)).comp b.measurePreserving_repr
  let Q := Metric.closedBall (0 : Fin n → ℝ) 1
  have hQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  have hsub : Metric.closedBall (0 : E) 1 ⊆ f ⁻¹' Q := by
    intro x hx
    apply mem_closedBall_zero_iff.mpr
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    change ‖b.repr x i‖ ≤ 1
    exact (PiLp.norm_apply_le (b.repr x) i).trans (by
      rw [b.repr.norm_map]
      exact mem_closedBall_zero_iff.mp hx)
  have hfinite : volume (f ⁻¹' Q) ≠ ∞ := by
    rw [hf.measure_preimage hQ.nullMeasurableSet]
    exact Metric.isBounded_closedBall.measure_lt_top.ne
  calc
    _ ≤ volume.real (f ⁻¹' Q) := measureReal_mono hsub hfinite
    _ = volume.real Q := hf.measureReal_preimage hQ.nullMeasurableSet
    _ = _ := by
      change (volume (Metric.closedBall (0 : Fin n → ℝ) 1)).toReal = (2 : ℝ) ^ n
      simp

theorem mesh_physical_unit_phase_box_volume_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    [MeasurableSpace t.toLinearMap.ker] [BorelSpace t.toLinearMap.ker]
    {T P M : ℝ} (hT : 0 < T) (hP : 0 < P) (hM : ‖u‖ ≤ M) :
    volume.real ((meshNormalizedCoordinates t u hu hT.ne' hP.ne').symm ''
      meshTimePhaseBody (Metric.closedBall 0 1)) ≤
      ((1 + M) ^ Module.finrank ℝ E * (2 : ℝ) ^ (Module.finrank ℝ t.toLinearMap.ker + 1)) *
        T * P ^ Module.finrank ℝ t.toLinearMap.ker := by
  refine (mesh_physical_box_volume_le t u hu hT hP hM
    Metric.isClosed_closedBall.measurableSet Metric.isBounded_closedBall).trans ?_
  have hvol := inner_product_unit_ball_volume_le (E := t.toLinearMap.ker)
  have hM₀ := (norm_nonneg _).trans hM
  calc
    _ ≤ (1 + M) ^ Module.finrank ℝ E *
        ((2 * T) * P ^ Module.finrank ℝ t.toLinearMap.ker *
          (2 : ℝ) ^ Module.finrank ℝ t.toLinearMap.ker) := by gcongr
    _ = _ := by rw [pow_succ (2 : ℝ)]; ring

end Erdos269Proof

end

/- Inlined local module MainFilterSpectralNormalized. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! A normalized physical time-phase box with its coordinate and volume bounds. -/
namespace Erdos269Proof

open MeasureTheory Matrix
open scoped Classical Pointwise

universe u

structure MainMeshFrame (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : E →L[ℝ] ℝ) (u₀ : E) (T P : ℝ) where
  Normalized : Type u
  [normed : NormedAddCommGroup Normalized]
  [hilbert : InnerProductSpace ℝ Normalized]
  [finite : FiniteDimensional ℝ Normalized]
  [measurable : MeasurableSpace Normalized]
  [borel : BorelSpace Normalized]
  equiv : E ≃L[ℝ] Normalized
  body : Set Normalized
  convex : Convex ℝ body
  containsBall : Metric.closedBall 0 1 ⊆ body
  bounded : Bornology.IsBounded body
  measurableBody : MeasurableSet body
  memBody : ∀ x : E, |t x| ≤ T → ‖x - t x • u₀‖ ≤ P → equiv x ∈ body
  timeBound : ∀ x : E, |t x| ≤ T * ‖equiv x‖
  transverseBound : ∀ x : E, ‖x - t x • u₀‖ ≤ P * ‖equiv x‖
  equivNorm : ‖equiv.toContinuousLinearMap‖ ≤ (‖t‖ + 1 + ‖t‖ * ‖u₀‖) / P
  directionNorm : ‖equiv u₀‖ ≤ T⁻¹
  volumeBound : ∀ M : ℝ, ‖u₀‖ ≤ M →
    volume.real (equiv.symm '' body) ≤
      ((1 + M) ^ Module.finrank ℝ E * (2 : ℝ) ^ (Module.finrank ℝ t.toLinearMap.ker + 1)) *
        T * P ^ Module.finrank ℝ t.toLinearMap.ker

noncomputable def mainMeshFrameOf {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (t : E →L[ℝ] ℝ) (u₀ : E) (hu : t u₀ = 1) {T P : ℝ}
    (hT : 0 < T) (hP : 0 < P) (hPT : P ≤ T) : MainMeshFrame E t u₀ T P := by
  let F := WithLp 2 (ℝ × t.toLinearMap.ker)
  let e := meshNormalizedCoordinates t u₀ hu hT.ne' hP.ne'
  let B := meshTimePhaseBody (Metric.closedBall (0 : t.toLinearMap.ker) 1)
  refine { Normalized := F
           equiv := e
           body := B
           convex := meshTimePhaseBody_convex (convex_closedBall _ _)
           containsBall := closedBall_subset_meshTimePhaseBody (fun _ h => h)
           bounded := meshTimePhaseBody_bounded Metric.isBounded_closedBall
           measurableBody := ?_
           memBody := ?_
           timeBound := ?_
           transverseBound := ?_
           equivNorm := meshNormalizedCoordinates_opNorm_le t u₀ hu hT hP hPT
           directionNorm := (meshNormalizedCoordinates_time_norm t u₀ hu hT hP).le
           volumeBound := fun M hM => mesh_physical_unit_phase_box_volume_le t u₀ hu hT hP hM }
  · change MeasurableSet ((WithLp.ofLp : F → ℝ × t.toLinearMap.ker) ⁻¹'
      (Metric.closedBall (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : t.toLinearMap.ker) 1))
    exact (Metric.isClosed_closedBall.measurableSet.prod
      Metric.isClosed_closedBall.measurableSet).preimage (by fun_prop)
  · intro x ht hx
    apply (meshNormalizedCoordinates_body_mem t u₀ hu hT hP x _).mpr
    refine ⟨ht, ?_⟩
    rw [mem_closedBall_zero_iff]
    change ‖(P⁻¹ • (x - t x • u₀) : E)‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), mul_comm, ← div_eq_mul_inv]
    exact (div_le_one₀ hP).mpr hx
  · intro x
    have h := WithLp.norm_fst_le ℝ (e x)
    rw [meshNormalizedCoordinates_fst, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT),
      mul_comm, ← div_eq_mul_inv] at h
    exact ((div_le_iff₀ hT).mp h).trans_eq (mul_comm _ _)
  · intro x
    have h := WithLp.norm_snd_le ℝ (e x)
    change ‖((e x).snd : E)‖ ≤ ‖e x‖ at h
    rw [meshNormalizedCoordinates_snd, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP),
      mul_comm, ← div_eq_mul_inv] at h
    exact ((div_le_iff₀ hP).mp h).trans_eq (mul_comm _ _)

theorem main_witness_covolume_lower {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)] :
    1 ≤ ZLattice.covolume (witnessIntegerLattice W) := by
  apply covolume_ge_one_of_integral_isometry (witnessIntegerLattice W) W.subtypeₗᵢ
  intro x
  exact (mem_integerEuclideanLattice _).mp x.property

theorem main_spectral_time_phase_rank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    Module.finrank ℝ t.toLinearMap.ker + 1 = Module.finrank ℝ E := by
  have hs : Function.Surjective t.toLinearMap := by
    intro a
    exact ⟨a • u, by change t (a • u) = a; simp [hu]⟩
  have h := t.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self] at h
  omega

def MainMeshFrame.HasBasis {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {t : E →L[ℝ] ℝ} {u₀ : E} {T P : ℝ} (g : MainMeshFrame E t u₀ T P)
    (L : Submodule ℤ E) (D : ℝ) : Prop :=
  letI := g.normed
  letI := g.hilbert
  letI := g.finite
  letI := g.measurable
  letI := g.borel
  ∃ b : Module.Basis (Fin (Module.finrank ℝ g.Normalized)) ℝ g.Normalized,
    Submodule.span ℤ (Set.range b) = ZLattice.comap ℝ L g.equiv.symm.toLinearMap ∧
      ∀ j, ‖b j‖ ≤ latticeCoordinateConstant (Module.finrank ℝ g.Normalized) / D

end Erdos269Proof

end

/- Inlined local module MainFilterNormalizedBad. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The exceptional sample count in the actual normalized time-phase box. -/
namespace Erdos269Proof

open MeasureTheory Matrix
open scoped Classical Pointwise

theorem main_normalized_spectral_bad_bound {r m : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (u : W) (A : Matrix (Fin m) (Fin r) ℤ) (hW : W = meshModeKernel A)
    (v : Fin r → ℝ) (ref : Fin r) (S : Finset ℤ) (anchor : ℤ) (ha : anchor ∈ S)
    {B E ε c M Mu L U T P low D : ℝ}
    (g : MainMeshFrame W (meshReferenceTime W u ref) u T P)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hε : 0 ≤ ε) (hc : 0 < c) (hM : 0 ≤ M)
    (hLU : L ≤ U) (hlow : 0 ≤ low) (hT : 0 < T) (hP : 0 < P) (hMu : ‖u‖ ≤ Mu)
    (hmodes : ∀ j, spectralMode v B E (A.row j))
    (hu : ∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j) ∧
      ((u : EuclideanSpace ℝ (Fin r)) j) ≤ M)
    (hv : ∀ j, c ≤ v j ∧ v j ≤ M)
    (hnear : ∀ j, |v j - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε)
    (hsection : ∀ n ∈ S, L ≤ (n : ℝ) * (v ref)⁻¹ ∧ (n : ℝ) * (v ref)⁻¹ ≤ U)
    (hsmall : (U - L) * E + (r : ℝ) * (B * (M * low)) < 1)
    (htime : M / c * (U - L) ≤ T)
    (hphase : (r : ℝ) * (M * (low + 2 * ((M * (U - L + low)) * ε / c ^ 2))) ≤ P)
    (hmesh : g.HasBasis (witnessIntegerLattice W) D)
    (hδ : 0 < latticeCoordinateConstant (Module.finrank ℝ W) / D)
    (hδsmall : (Module.finrank ℝ W : ℝ) *
      (latticeCoordinateConstant (Module.finrank ℝ W) / D) ≤ 1) :
    let d := Module.finrank ℝ (meshReferenceTime W u ref).toLinearMap.ker
    (((S.filter (fun n =>
      ∀ j, |mainClockPhase (fun i => (v i)⁻¹) ref
        (mainNearestClock (fun i => (v i)⁻¹) ref n -
          mainNearestClock (fun i => (v i)⁻¹) ref anchor) j| < low)).card : ℝ)) ≤
      ((2 : ℝ) ^ Module.finrank ℝ W) *
        (((1 + Mu) ^ Module.finrank ℝ W * (2 : ℝ) ^ (d + 1)) * T * P ^ d) := by
  letI := g.normed
  letI := g.hilbert
  letI := g.finite
  letI := g.measurable
  letI := g.borel
  dsimp only
  obtain ⟨b, hb, hshort⟩ := hmesh
  have hdim := g.equiv.toLinearEquiv.finrank_eq.symm
  have hδ' : 0 < latticeCoordinateConstant (Module.finrank ℝ g.Normalized) / D := by
    rwa [hdim]
  have hs' : (Module.finrank ℝ g.Normalized : ℝ) *
        (latticeCoordinateConstant (Module.finrank ℝ g.Normalized) / D) ≤ 1 := by
    rwa [hdim]
  have hbcount := main_bad_reference_sample_bound W u A hW v ref S anchor ha hB hE hε hc hM
    hLU hlow hmodes hu hv hnear hsection hsmall htime hphase g.equiv g.body
    g.convex g.containsBall g.bounded g.measurableBody g.memBody b hb hδ' hshort hs'
  rw [hdim] at hbcount
  have hvol := g.volumeBound Mu hMu
  have hcov := main_witness_covolume_lower W
  have hMu₀ : 0 ≤ Mu := (norm_nonneg _).trans hMu
  refine hbcount.trans ?_
  apply mul_le_mul
  · apply pow_le_pow_left₀
    · positivity
    · linarith [hδsmall]
  · exact (div_le_self measureReal_nonneg hcov).trans hvol
  · positivity
  · positivity

end Erdos269Proof

end

/- Inlined local module MainFilterNormalizedTerminal. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The actual terminal pair selected from the normalized basis on a spectral scale. -/
namespace Erdos269Proof

theorem main_normalized_terminal_pair {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (v : Fin r → ℝ)
    (ref i j : Fin r) (hut : meshReferenceTime W u ref u = 1)
    (hdimW : 3 ≤ Module.finrank ℝ W)
    {T P ρ c M ε D : ℝ} (g : MainMeshFrame W (meshReferenceTime W u ref) u T P)
    (hT : 0 < T) (hP : 0 < P) (hc : 0 < c) (hρ : 0 < ρ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hu : ∀ k, c ≤ ((u : EuclideanSpace ℝ (Fin r)) k) ∧
      ((u : EuclideanSpace ℝ (Fin r)) k) ≤ M)
    (hv : ∀ k, c ≤ v k)
    (herr : ∀ k, |v k - ((u : EuclideanSpace ℝ (Fin r)) k)| ≤ ε)
    (hmesh : g.HasBasis (witnessIntegerLattice W) D)
    (hδsmall : (Module.finrank ℝ W : ℝ) *
        (latticeCoordinateConstant (Module.finrank ℝ W) / D) / 2 ≤ min 1 c) :
    let E := 2 * ((M * (3 * T + ρ + P)) * ε / c ^ 2)
    let R := ((u : EuclideanSpace ℝ (Fin r)) ref) / v ref
    ∃ z : Fin r → ℤ, integerEuclideanCast r z ∈ W ∧
      R * T ≤ (v ref)⁻¹ * (z ref : ℝ) ∧
      (v ref)⁻¹ * (z ref : ℝ) ≤ R * (3 * T) ∧
      (∀ k, |mainClockPhase (fun k => (v k)⁻¹) ref z k| ≤ ρ + P + E) ∧
      (∃ k, ρ - P - E ≤ |mainClockPhase (fun k => (v k)⁻¹) ref z k|) ∧
      |(v i)⁻¹ * (z i : ℝ) - (v j)⁻¹ * (z j : ℝ)| ≤ 2 * P + 2 * E := by
  letI := g.normed
  letI := g.hilbert
  letI := g.finite
  letI := g.measurable
  letI := g.borel
  let t := meshReferenceTime W u ref
  obtain ⟨b, hb, hs⟩ := hmesh
  have hdim := g.equiv.toLinearEquiv.finrank_eq.symm
  have hsmall : (Fintype.card (Fin (Module.finrank ℝ g.Normalized)) : ℝ) *
      (latticeCoordinateConstant (Module.finrank ℝ g.Normalized) / D) / 2 ≤ min 1 c := by
    rwa [Fintype.card_fin, hdim]
  have he (x : W) : |t x| ≤ T * ‖g.equiv x‖ ∧
      ∀ k, |mainModelPhase W u ref k x| ≤ P * ‖g.equiv x‖ / c := by
    refine ⟨g.timeBound x, ?_⟩
    intro k
    have hupos := hc.trans_le (hu k).1
    have hcoord := PiLp.norm_apply_le ((x - t x • u : W) : EuclideanSpace ℝ (Fin r)) k
    rw [Real.norm_eq_abs, ← mainModelPhase_residual W u x ref k hupos.ne',
      abs_mul, abs_of_pos hupos] at hcoord
    exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans
      ((mul_le_mul_of_nonneg_right (hu k).1 (abs_nonneg _)).trans
        (hcoord.trans (g.transverseBound x))))
  obtain ⟨x, hx, h₁, h₂, h₃, h₄, h₅⟩ :=
    main_terminal_pair_from_spectral_basis W u ref i j hut hdimW hT hP hc hρ
      (fun k => (hu k).1) hsmall g.equiv he b hb hs
  exact main_model_terminal_to_genuine W u x v ref i j hT hc hε hM hu hv herr hx ⟨h₁,h₂⟩ h₃ h₄ h₅

end Erdos269Proof

end

/- Inlined local module Erdos269Foundations. -/
section



/-! Basic facts about the exact smooth enumeration and repeated running LCM. -/

namespace Erdos269Proof

theorem smooth_one (P : Set ℕ) : Erdos269.HasPrimeFactorsIn P 1 := by
  refine ⟨by omega, ?_⟩
  intro p hp hdiv
  exact False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))

theorem smooth_prime_power {P : Set ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∈ P) (n : ℕ) : Erdos269.HasPrimeFactorsIn P (p ^ n) := by
  refine ⟨pow_pos hp.pos n, ?_⟩
  intro q hq hdiv
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdiv)
  simpa [hqp] using hpP

theorem smooth_infinite {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    (Set.ofPred (Erdos269.HasPrimeFactorsIn P)).Infinite := by
  have hinj : Function.Injective (fun n : ℕ => p ^ n) := by
    exact (pow_right_strictMono₀ hp.one_lt).injective
  apply (Set.infinite_range_of_injective hinj).mono
  rintro x ⟨n, rfl⟩
  exact smooth_prime_power hp hpP n

theorem sequence_smooth {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) :
    Erdos269.HasPrimeFactorsIn P (Erdos269.a P n) := by
  exact Nat.nth_mem_of_infinite (smooth_infinite hp hpP) n

theorem sequence_strictMono {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    StrictMono (Erdos269.a P) := by
  exact Nat.nth_strictMono (smooth_infinite hp hpP)

theorem sequence_zero {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    Erdos269.a P 0 = 1 := by
  have hleast := Nat.isLeast_nth_of_infinite (smooth_infinite hp hpP) 0
  apply Nat.le_antisymm
  · exact hleast.2 ⟨smooth_one P, by simp⟩
  · exact (sequence_smooth hp hpP 0).1

theorem index_lt_sequence {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P)
    (n : ℕ) : n < Erdos269.a P n := by
  induction n with
  | zero => exact (sequence_smooth hp hpP 0).1
  | succ n ih =>
    exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (sequence_strictMono hp hpP (Nat.lt_succ_self n))

theorem partialLcm_zero (P : Set ℕ) : Erdos269.partialLcm P 0 = 1 := by
  simp [Erdos269.partialLcm]

theorem partialLcm_succ (P : Set ℕ) (n : ℕ) :
    Erdos269.partialLcm P (n + 1) = Nat.lcm (Erdos269.a P n) (Erdos269.partialLcm P n) := by
  simp only [Erdos269.partialLcm, Finset.range_add_one, Finset.lcm_insert]
  rfl

theorem partialLcm_pos {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (n : ℕ) :
    0 < Erdos269.partialLcm P n := by
  induction n with
  | zero => simp [partialLcm_zero]
  | succ n ih =>
    rw [partialLcm_succ]
    exact Nat.lcm_pos (sequence_smooth hp hpP n).1 ih

theorem prefix_divides {P : Set ℕ} {i n : ℕ} (hin : i < n) :
    Erdos269.a P i ∣ Erdos269.partialLcm P n := by
  exact Finset.dvd_lcm (Finset.mem_range.mpr hin)

theorem partialLcm_dvd_partialLcm (P : Set ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Erdos269.partialLcm P m ∣ Erdos269.partialLcm P n := by
  exact Finset.lcm_mono (Finset.range_mono hmn)

theorem partialLcm_one {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) :
    Erdos269.partialLcm P 1 = 1 := by
  rw [show (1 : ℕ) = 0 + 1 by omega, partialLcm_succ, sequence_zero hp hpP,
    partialLcm_zero]
  simp

theorem small_smooth_dvd_partialLcm {P : Set ℕ} {p k n : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (hk : Erdos269.HasPrimeFactorsIn P k)
    (hkn : k ≤ n) : k ∣ Erdos269.partialLcm P n := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Erdos269.HasPrimeFactorsIn P) hk
  have hin : i < n := by
    by_contra h
    have hni : n ≤ i := Nat.le_of_not_gt h
    have hlt := index_lt_sequence hp hpP i
    change i < Nat.nth (Erdos269.HasPrimeFactorsIn P) i at hlt
    omega
  simpa [Erdos269.a, hi] using (prefix_divides (P := P) hin)

theorem prime_power_dvd_partialLcm {P : Set ℕ} {p n : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (hn : n ≠ 0) :
    p ^ Nat.log p n ∣ Erdos269.partialLcm P n := by
  exact small_smooth_dvd_partialLcm hp hpP (smooth_prime_power hp hpP _)
    (Nat.pow_log_le_self p hn)

theorem two_prime_prefix_bound {P : Set ℕ} {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpP : p ∈ P) (hqP : q ∈ P)
    (hpq : p ≠ q) (hn : n ≠ 0) :
    n ^ 2 < p * q * Erdos269.partialLcm P n := by
  have hpdiv := prime_power_dvd_partialLcm hp hpP hn
  have hqdiv := prime_power_dvd_partialLcm hq hqP hn
  have hcop := Nat.coprime_pow_primes (Nat.log p n) (Nat.log q n) hp hq hpq
  have hdiv := hcop.mul_dvd_of_dvd_of_dvd hpdiv hqdiv
  have hle : p ^ Nat.log p n * q ^ Nat.log q n ≤ Erdos269.partialLcm P n :=
    Nat.le_of_dvd (partialLcm_pos hp hpP n) hdiv
  have hpbound := Nat.lt_pow_succ_log_self hp.one_lt n
  have hqbound := Nat.lt_pow_succ_log_self hq.one_lt n
  calc
    n ^ 2 = n * n := by ring
    _ < p ^ (Nat.log p n + 1) * q ^ (Nat.log q n + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt hpbound hqbound
    _ = p * q * (p ^ Nat.log p n * q ^ Nat.log q n) := by
      simp only [pow_succ]
      ring
    _ ≤ p * q * Erdos269.partialLcm P n := Nat.mul_le_mul_left _ hle

theorem reciprocal_prefix_bound {P : Set ℕ} {p q n : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpP : p ∈ P) (hqP : q ∈ P)
    (hpq : p ≠ q) (hn : n ≠ 0) :
    (1 : ℝ) / Erdos269.partialLcm P n ≤ (p * q : ℕ) / (n : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < Erdos269.partialLcm P n := by
    exact_mod_cast partialLcm_pos hp hpP n
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hb : (n : ℝ) ^ 2 < (p * q : ℕ) * (Erdos269.partialLcm P n : ℝ) := by
    exact_mod_cast two_prime_prefix_bound hp hq hpP hqP hpq hn
  apply (div_le_div_iff₀ hL hn2).mpr
  nlinarith

theorem series_summable {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card) :
    Summable (fun n => (1 : ℝ) / Erdos269.partialLcm (P : Set ℕ) n) := by
  obtain ⟨p, hpP, q, hqP, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hp := hP p hpP
  have hq := hP q hqP
  have majorant : Summable (fun n : ℕ => (p * q : ℕ) * ((1 : ℝ) / (n + 1 : ℝ) ^ 2)) := by
    apply Summable.mul_left
    have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  have tail : Summable (fun n : ℕ => (1 : ℝ) / Erdos269.partialLcm (P : Set ℕ) (n + 1)) := by
    apply Summable.of_nonneg_of_le (fun n => by positivity) _ majorant
    intro n
    have hb := reciprocal_prefix_bound hp hq hpP hqP hpq (Nat.succ_ne_zero n)
    simpa [div_eq_mul_inv] using hb
  exact (summable_nat_add_iff 1).mp tail

theorem series_empty_prefix {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hcard : 2 ≤ P.card) :
    Erdos269.series (P : Set ℕ) =
      1 + ∑' n, (1 : ℝ) / Erdos269.partialLcm (P : Set ℕ) (n + 1) := by
  simpa [Erdos269.series, partialLcm_zero] using (series_summable hP hcard).tsum_eq_zero_add

end Erdos269Proof

end

/- Inlined local module ClockLcm. -/
section


/-! The running LCM at an integer cutoff, with all smooth indices retained. -/

namespace Erdos269Proof

noncomputable def smoothBelow (P : Finset ℕ) (N : ℕ) : Finset ℕ := by
  classical exact (Finset.range (N + 1)).filter (Erdos269.HasPrimeFactorsIn (P : Set ℕ))

noncomputable def lcmBelow (P : Finset ℕ) (N : ℕ) : ℕ :=
  (smoothBelow P N).lcm id

noncomputable def clockProduct (P : Finset ℕ) (N : ℕ) : ℕ :=
  ∏ p ∈ P, p ^ Nat.log p N

theorem mem_smoothBelow {P : Finset ℕ} {N k : ℕ} :
    k ∈ smoothBelow P N ↔ k ≤ N ∧ Erdos269.HasPrimeFactorsIn (P : Set ℕ) k := by
  classical
  simp [smoothBelow]

theorem smoothBelow_pos {P : Finset ℕ} {N k : ℕ} (hk : k ∈ smoothBelow P N) :
    0 < k := (mem_smoothBelow.mp hk).2.1

theorem lcmBelow_pos (P : Finset ℕ) (N : ℕ) : 0 < lcmBelow P N := by
  apply Nat.pos_of_ne_zero
  apply Finset.lcm_ne_zero_iff.mpr
  intro k hk
  exact Nat.ne_of_gt (smoothBelow_pos hk)

theorem clockProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    0 < clockProduct P N := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hP p hp).pos _

theorem smooth_dvd_clockProduct {P : Finset ℕ}
    {N k : ℕ} (hk : Erdos269.HasPrimeFactorsIn (P : Set ℕ) k) (hkN : k ≤ N) :
    k ∣ clockProduct P N := by
  classical
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (clockProduct P N) k).mpr
  intro p e hp hpe
  by_cases he : e = 0
  · simp [he]
  have hpk : p ∣ k := dvd_trans (dvd_pow_self p he) hpe
  have hpP : p ∈ P := hk.2 p hp hpk
  have hpow : p ^ e ≤ N := (Nat.le_of_dvd hk.1 hpe).trans hkN
  have hlog : e ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hpow
  exact dvd_trans (pow_dvd_pow p hlog) (Finset.dvd_prod_of_mem _ hpP)

theorem lcmBelow_dvd_clockProduct {P : Finset ℕ} (N : ℕ) :
    lcmBelow P N ∣ clockProduct P N := by
  apply Finset.lcm_dvd
  intro k hk
  exact smooth_dvd_clockProduct (mem_smoothBelow.mp hk).2 (mem_smoothBelow.mp hk).1

theorem clockProduct_dvd_lcmBelow {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {N : ℕ} (hN : N ≠ 0) : clockProduct P N ∣ lcmBelow P N := by
  classical
  have hprime : ∀ p ∈ P, p ^ Nat.log p N ∣ lcmBelow P N := by
    intro p hp
    apply Finset.dvd_lcm
    apply mem_smoothBelow.mpr
    exact ⟨Nat.pow_log_le_self p hN, smooth_prime_power (hP p hp) hp _⟩
  have combine : ∀ S : Finset ℕ, S ⊆ P → (∏ p ∈ S, p ^ Nat.log p N) ∣ lcmBelow P N := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hpS ih =>
      intro hSP
      have hpP : p ∈ P := hSP (Finset.mem_insert_self p S)
      have hSP' : S ⊆ P := fun q hq => hSP (Finset.mem_insert_of_mem hq)
      rw [Finset.prod_insert hpS]
      have hcop : Nat.Coprime (p ^ Nat.log p N) (∏ q ∈ S, q ^ Nat.log q N) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact Nat.coprime_pow_primes _ _ (hP p hpP) (hP q (hSP' hq))
          (fun hpq => hpS (hpq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (hprime p hpP) (ih hSP')
  exact combine P (fun _ h => h)

theorem lcmBelow_eq_clockProduct {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {N : ℕ} (hN : N ≠ 0) : lcmBelow P N = clockProduct P N := by
  exact Nat.dvd_antisymm (lcmBelow_dvd_clockProduct N) (clockProduct_dvd_lcmBelow hP hN)

theorem smoothBelow_eq_image_range_count {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (N : ℕ)
    [DecidablePred (Erdos269.HasPrimeFactorsIn (P : Set ℕ))] :
    smoothBelow P N =
      (Finset.range (Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) (N + 1))).image
        (Erdos269.a (P : Set ℕ)) := by
  classical
  have hinf := smooth_infinite hp hpP
  ext k
  constructor
  · intro hk
    obtain ⟨hkN, hks⟩ := mem_smoothBelow.mp hk
    obtain ⟨i, hi⟩ := Nat.subset_range_nth
      (p := Erdos269.HasPrimeFactorsIn (P : Set ℕ)) hks
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_range.mpr ?_, hi⟩
    apply (Nat.lt_nth_iff_count_lt hinf).mpr
    rw [hi]
    omega
  · intro hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    apply mem_smoothBelow.mpr
    refine ⟨?_, sequence_smooth hp hpP i⟩
    have hlt := (Nat.lt_nth_iff_count_lt hinf).mp (Finset.mem_range.mp hi)
    change Erdos269.a (P : Set ℕ) i < N + 1 at hlt
    omega

theorem lcmBelow_eq_partialLcm {P : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpP : p ∈ P) (N : ℕ)
    [DecidablePred (Erdos269.HasPrimeFactorsIn (P : Set ℕ))] :
    lcmBelow P N = Erdos269.partialLcm (P : Set ℕ)
      (Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ)) (N + 1)) := by
  classical
  unfold lcmBelow
  rw [smoothBelow_eq_image_range_count hp hpP, Finset.lcm_image]
  rfl

theorem partialLcm_at_sequence_eq_clockProduct {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) (n : ℕ) :
    Erdos269.partialLcm (P : Set ℕ) (n + 1) =
      clockProduct P (Erdos269.a (P : Set ℕ) n) := by
  classical
  have hp := hP p hpP
  have hcount := Nat.count_nth_succ_of_infinite (smooth_infinite hp hpP) n
  change Nat.count (Erdos269.HasPrimeFactorsIn (P : Set ℕ))
    (Erdos269.a (P : Set ℕ) n + 1) = n + 1 at hcount
  rw [← hcount, ← lcmBelow_eq_partialLcm hp hpP]
  exact lcmBelow_eq_clockProduct hP (Nat.ne_of_gt (sequence_smooth hp hpP n).1)

theorem partialLcm_at_sequence_eq_log_product {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {p : ℕ} (hpP : p ∈ P) (n : ℕ) :
    Erdos269.partialLcm (P : Set ℕ) (n + 1) =
      ∏ q ∈ P, q ^ ⌊Real.log (Erdos269.a (P : Set ℕ) n) / Real.log q⌋₊ := by
  rw [partialLcm_at_sequence_eq_clockProduct hP hpP]
  unfold clockProduct
  apply Finset.prod_congr rfl
  intro q hq
  congr 1
  rw [Real.log_div_log, Real.natFloor_logb_natCast]

end Erdos269Proof

end

/- Inlined local module SmoothExponentCoordinates. -/
section


/-! Exact prime-exponent coordinates for the smooth integers in the target. -/

namespace Erdos269Proof

def smoothExponentValue (P : Finset ℕ) (exponent : P → ℕ) : ℕ :=
  ∏ p : P, (p : ℕ) ^ exponent p

theorem smoothExponentValue_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) : 0 < smoothExponentValue P exponent := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (hP p p.property).pos _

theorem smoothExponentValue_smooth {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) :
    Erdos269.HasPrimeFactorsIn (P : Set ℕ) (smoothExponentValue P exponent) := by
  refine ⟨smoothExponentValue_pos hP exponent, ?_⟩
  intro q hq hdiv
  obtain ⟨p, hp, hpow⟩ := hq.prime.exists_mem_finset_dvd hdiv
  have hqp : q = (p : ℕ) :=
    (Nat.prime_dvd_prime_iff_eq hq (hP p p.property)).mp (hq.dvd_of_dvd_pow hpow)
  simpa only [hqp, Finset.mem_coe] using p.property

theorem smoothExponentValue_factorization {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) (p : P) :
    (smoothExponentValue P exponent).factorization p = exponent p := by
  classical
  unfold smoothExponentValue
  rw [Nat.factorization_prod_apply (S := Finset.univ)
    (g := fun q : P => (q : ℕ) ^ exponent q)
    (fun (q : P) _ => pow_ne_zero _ (hP q q.property).ne_zero)]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (hP p p.property)
  · intro q hq hqp
    rw [(hP q q.property).factorization_pow, Finsupp.single_apply]
    split_ifs with heq
    · exact False.elim (hqp (Subtype.ext heq))
    · rfl
  · simp

theorem smoothExponentValue_injective {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Function.Injective (smoothExponentValue P) := by
  intro a b hab
  funext p
  have h := congrArg (fun n : ℕ => n.factorization (p : ℕ)) hab
  simpa only [smoothExponentValue_factorization hP] using h

theorem smoothExponentValue_reconstruct {P : Finset ℕ} {n : ℕ}
    (hn : Erdos269.HasPrimeFactorsIn (P : Set ℕ) n) :
    smoothExponentValue P (fun p => n.factorization (p : ℕ)) = n := by
  classical
  have hsub : n.primeFactors ⊆ P := by
    intro p hp
    exact hn.2 p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hproduct : (∏ p ∈ n.primeFactors, p ^ n.factorization p) =
      ∏ p ∈ P, p ^ n.factorization p := by
    apply Finset.prod_subset hsub
    intro p hpP hpnot
    have hzero : n.factorization p = 0 := by
      exact n.factorization.notMem_support_iff.mp hpnot
    simp only [hzero, pow_zero]
  calc
    _ = ∏ p ∈ P, p ^ n.factorization p :=
      Finset.prod_coe_sort P (fun p : ℕ => p ^ n.factorization p)
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := hproduct.symm
    _ = n := Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hn.1)

noncomputable def smoothExponentEquiv {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (P → ℕ) ≃ {n : ℕ // Erdos269.HasPrimeFactorsIn (P : Set ℕ) n} where
  toFun exponent := ⟨smoothExponentValue P exponent, smoothExponentValue_smooth hP exponent⟩
  invFun n p := n.val.factorization (p : ℕ)
  left_inv exponent := by
    funext p
    exact smoothExponentValue_factorization hP exponent p
  right_inv n := by
    apply Subtype.ext
    exact smoothExponentValue_reconstruct n.property

theorem smoothExponentValue_log {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) :
    Real.log (smoothExponentValue P exponent) =
      ∑ p : P, (exponent p : ℝ) * Real.log (p : ℕ) := by
  unfold smoothExponentValue
  rw [Nat.cast_prod, Real.log_prod (fun p _ => by
    exact_mod_cast pow_ne_zero (exponent p) (hP p p.property).ne_zero)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_pow, Real.log_pow]

theorem smoothExponentValue_coordinate_lt {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) (p : P) : exponent p < smoothExponentValue P exponent := by
  rw [← smoothExponentValue_factorization hP exponent p]
  exact Nat.factorization_lt _ (Nat.ne_of_gt (smoothExponentValue_pos hP exponent))

end Erdos269Proof

end

/- Inlined local module SmoothLogCount. -/
section


/-! The exact strict smooth count as a finite logarithmic source count. -/

namespace Erdos269Proof

open scoped Classical

noncomputable def smoothLogPoints (P : Finset ℕ) (t : ℝ) : Finset ℕ :=
  (smoothBelow P ⌈Real.exp t⌉₊).filter (fun n => Real.log n < t)

noncomputable def smoothLogCount (P : Finset ℕ) (t : ℝ) : ℕ :=
  (smoothLogPoints P t).card

theorem mem_smoothLogPoints {P : Finset ℕ} {t : ℝ} {n : ℕ} :
    n ∈ smoothLogPoints P t ↔
      Erdos269.HasPrimeFactorsIn (P : Set ℕ) n ∧ Real.log n < t := by
  rw [smoothLogPoints, Finset.mem_filter, mem_smoothBelow]
  constructor
  · rintro ⟨⟨hbound, hsmooth⟩, hlog⟩
    exact ⟨hsmooth, hlog⟩
  · rintro ⟨hsmooth, hlog⟩
    have hn : (0 : ℝ) < n := by exact_mod_cast hsmooth.1
    have hbound : (n : ℝ) ≤ (⌈Real.exp t⌉₊ : ℕ) :=
      ((Real.log_lt_iff_lt_exp hn).mp hlog).le.trans (Nat.le_ceil _)
    exact ⟨⟨by exact_mod_cast hbound, hsmooth⟩, hlog⟩

noncomputable def primeLogRow (P : Finset ℕ) : (P → ℝ) →ₗ[ℝ] ℝ :=
  ∑ p : P, Real.log (p : ℕ) • LinearMap.proj p

theorem primeLogRow_apply (P : Finset ℕ) (x : P → ℝ) :
    primeLogRow P x = ∑ p : P, x p * Real.log (p : ℕ) := by
  simp [primeLogRow, mul_comm]

theorem primeLogRow_natCast {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) :
    primeLogRow P (fun p => (exponent p : ℝ)) = Real.log (smoothExponentValue P exponent) := by
  rw [primeLogRow_apply, smoothExponentValue_log hP]

theorem primeLogRow_coordinate_bound {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (exponent : P → ℕ) {t : ℝ}
    (hlog : primeLogRow P (fun p => (exponent p : ℝ)) < t) (p : P) :
    exponent p ≤ ⌈max t 0 / Real.log 2⌉₊ := by
  have htwo : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs (q : P) : Real.log 2 ≤ Real.log (q : ℕ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast (hP q q.property).two_le
  have hnonnegative (q : P) : 0 ≤ (exponent q : ℝ) * Real.log (q : ℕ) :=
    mul_nonneg (Nat.cast_nonneg _) (htwo.le.trans (hlogs q))
  have hterm : (exponent p : ℝ) * Real.log (p : ℕ) ≤
      primeLogRow P (fun q => (exponent q : ℝ)) := by
    rw [primeLogRow_apply]
    exact Finset.single_le_sum (fun q _ => hnonnegative q) (Finset.mem_univ p)
  have hsmall : (exponent p : ℝ) * Real.log 2 ≤ max t 0 :=
    ((mul_le_mul_of_nonneg_left (hlogs p) (Nat.cast_nonneg _)).trans
      (hterm.trans hlog.le)).trans (le_max_left _ _)
  have hcoordinate : (exponent p : ℝ) ≤ max t 0 / Real.log 2 :=
    (le_div_iff₀ htwo).mpr hsmall
  exact_mod_cast hcoordinate.trans (Nat.le_ceil _)

noncomputable def logarithmicExponentPoints (P : Finset ℕ) (t : ℝ) : Finset (P → ℕ) :=
  (Fintype.piFinset (fun _ : P => Finset.range (⌈max t 0 / Real.log 2⌉₊ + 1))).filter
    (fun exponent => primeLogRow P (fun p => (exponent p : ℝ)) < t)

theorem mem_logarithmicExponentPoints {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {t : ℝ} {exponent : P → ℕ} :
    exponent ∈ logarithmicExponentPoints P t ↔
      primeLogRow P (fun p => (exponent p : ℝ)) < t := by
  rw [logarithmicExponentPoints, Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro hlog
    refine ⟨Fintype.mem_piFinset.mpr (fun p => ?_), hlog⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (primeLogRow_coordinate_bound hP exponent hlog p))

theorem smoothLogPoints_eq_exponent_image {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (t : ℝ) :
    smoothLogPoints P t = (logarithmicExponentPoints P t).image (smoothExponentValue P) := by
  ext n
  constructor
  · intro hn
    obtain ⟨hsmooth, hlog⟩ := mem_smoothLogPoints.mp hn
    let exponent : P → ℕ := fun p => n.factorization (p : ℕ)
    have hvalue : smoothExponentValue P exponent = n := smoothExponentValue_reconstruct hsmooth
    apply Finset.mem_image.mpr
    refine ⟨exponent, (mem_logarithmicExponentPoints hP).mpr ?_, hvalue⟩
    rw [primeLogRow_natCast hP, hvalue]
    exact hlog
  · intro hn
    obtain ⟨exponent, he, rfl⟩ := Finset.mem_image.mp hn
    apply mem_smoothLogPoints.mpr
    refine ⟨smoothExponentValue_smooth hP exponent, ?_⟩
    rw [← primeLogRow_natCast hP]
    exact (mem_logarithmicExponentPoints hP).mp he

theorem smoothLogCount_eq_exponent_card {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (t : ℝ) : smoothLogCount P t = (logarithmicExponentPoints P t).card := by
  rw [smoothLogCount, smoothLogPoints_eq_exponent_image hP]
  exact Finset.card_image_of_injective _ (smoothExponentValue_injective hP)

end Erdos269Proof

end

/- Inlined local module MainFilterCrossing. -/
section



/-! Integer source coordinates and exact homogeneous strict-count crossings. -/
namespace Erdos269Proof

open scoped Classical

structure MainFilterAxis where
  lower : ℤ
  upper : Option ℤ

def MainFilterAxis.decEq : DecidableEq MainFilterAxis := fun x y =>
  decidable_of_iff (x.lower = y.lower ∧ x.upper = y.upper) (by
    cases x
    cases y
    simp only [MainFilterAxis.mk.injEq])

def MainFilterAxis.Allows (B : MainFilterAxis) (m z : ℤ) : Prop :=
  m * B.lower ≤ z ∧ ∀ r ∈ B.upper, z < m * r

def MainFilterAxis.shift (B : MainFilterAxis) (d : ℤ) : MainFilterAxis :=
  ⟨B.lower - d, B.upper.map (· - d)⟩

theorem main_axis_shift_iff (B : MainFilterAxis) (m z d : ℤ) :
    (B.shift d).Allows m z ↔ B.Allows m (z + m * d) := by
  cases B with
  | mk l r =>
    cases r <;> simp [MainFilterAxis.shift, MainFilterAxis.Allows, mul_sub] <;> omega

noncomputable def mainLogRow {ι : Type*} [Fintype ι] (period : ι → ℝ) :
    (ι → ℤ) →+ ℝ where
  toFun z := ∑ j, (z j : ℝ) * period j
  map_zero' := by simp
  map_add' x z := by
    simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem main_log_row_mul {ι : Type*} [Fintype ι] (period : ι → ℝ) (m : ℤ)
    (d : ι → ℤ) :
    mainLogRow period (fun j => m * d j) = (m : ℝ) * mainLogRow period d := by
  change (∑ j, ((m * d j : ℤ) : ℝ) * period j) =
    (m : ℝ) * ∑ j, (d j : ℝ) * period j
  simp only [Int.cast_mul, mul_assoc, Finset.mul_sum]

def mainSourceSet {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (m : ℤ) (t : ℝ) : Set (ι → ℤ) :=
  {z | (∀ j, (box j).Allows m (z j)) ∧ mainLogRow period z < t}

theorem main_source_coordinate_bound {ι : Type*} [Fintype ι] (period : ι → ℝ)
    (hperiod : ∀ j, 0 < period j) (box : ι → MainFilterAxis) (m : ℤ) (t : ℝ)
    {z : ι → ℤ} (hz : z ∈ mainSourceSet period box m t) (j : ι) :
    m * (box j).lower ≤ z j ∧
      (z j : ℝ) < ((t - mainLogRow period (fun k => m * (box k).lower)) / period j) +
        ((m * (box j).lower : ℤ) : ℝ) := by
  classical
  obtain ⟨haxes, hlog⟩ := hz
  let l : ι → ℤ := fun k => m * (box k).lower
  have h0 (i : ι) : (0 : ℝ) ≤ ((z - l) i : ℤ) := by
    exact_mod_cast (sub_nonneg.mpr ((haxes i).1))
  have hsum : ((z - l) j : ℝ) * period j ≤ mainLogRow period (z - l) :=
    Finset.single_le_sum (fun k _ => mul_nonneg (h0 k) (hperiod k).le) (Finset.mem_univ j)
  rw [map_sub] at hsum
  have hlt := hsum.trans_lt (sub_lt_sub_right hlog (mainLogRow period l))
  have hdiv := (lt_div_iff₀ (hperiod j)).mpr hlt
  simp only [Pi.sub_apply, Int.cast_sub, l] at hdiv
  exact ⟨(haxes j).1, by linarith⟩

theorem main_source_finite {ι : Type*} [Fintype ι] (period : ι → ℝ)
    (hperiod : ∀ j, 0 < period j) (box : ι → MainFilterAxis) (m : ℤ) (t : ℝ) :
    (mainSourceSet period box m t).Finite := by
  classical
  let upper j := ⌈(t - mainLogRow period (fun k => m * (box k).lower)) / period j +
    ((m * (box j).lower : ℤ) : ℝ)⌉
  apply (Fintype.piFinset (fun j => Finset.Ico (m * (box j).lower) (upper j))).finite_toSet.subset
  intro z hz
  apply Fintype.mem_piFinset.mpr
  intro j
  obtain ⟨hl, hr⟩ := main_source_coordinate_bound period hperiod box m t hz j
  exact Finset.mem_Ico.mpr ⟨hl, Int.lt_ceil.mpr hr⟩

noncomputable def mainSourceCount {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (m : ℤ) (t : ℝ) : ℤ :=
  (mainSourceSet period box m t).ncard

theorem main_source_count_reindex {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (m : ℤ) (t : ℝ) (d : ι → ℤ) :
    mainSourceCount period box m (t + (m : ℝ) * mainLogRow period d) =
      mainSourceCount period (fun j => (box j).shift (d j)) m t := by
  let D : ι → ℤ := fun j => m * d j
  let oldSet := mainSourceSet period box m (t + (m : ℝ) * mainLogRow period d)
  let newSet := mainSourceSet period (fun j => (box j).shift (d j)) m t
  have hlogD : mainLogRow period D = (m : ℝ) * mainLogRow period d :=
    main_log_row_mul period m d
  have hmem (z : ι → ℤ) : z ∈ newSet ↔ z + D ∈ oldSet := by
    change ((∀ j, ((box j).shift (d j)).Allows m (z j)) ∧ mainLogRow period z < t) ↔
      ((∀ j, (box j).Allows m (z j + m * d j)) ∧
        mainLogRow period (z + D) < t + (m : ℝ) * mainLogRow period d)
    simp only [main_axis_shift_iff, map_add, hlogD, add_lt_add_iff_right]
  have himage : (fun z => z + D) '' newSet = oldSet := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hmem x).mp hx
    · intro hz
      refine ⟨z - D, (hmem _).mpr ?_, sub_add_cancel _ _⟩
      simpa only [sub_add_cancel] using hz
  change (oldSet.ncard : ℤ) = newSet.ncard
  rw [← himage, Set.ncard_image_of_injective _ (fun x y h => add_right_cancel h)]

noncomputable def mainCrossingSet {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m n : ℤ) : Set (ι → ℤ) :=
  {z | (∀ j, (box j).Allows m (z j)) ∧
    (m : ℝ) * min (θ + mainLogRow period d) (θ + ownPeriod * e) ≤
      mainLogRow period z - ownPeriod * n ∧
    mainLogRow period z - ownPeriod * n <
      (m : ℝ) * max (θ + mainLogRow period d) (θ + ownPeriod * e)}

theorem main_oriented_crossing_difference {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (box : ι → MainFilterAxis) (m : ℤ) (a b : ℝ) :
    mainSourceCount period box m b - mainSourceCount period box m a =
      (if a ≤ b then 1 else -1) *
        ({z | (∀ j, (box j).Allows m (z j)) ∧
          min a b ≤ mainLogRow period z ∧ mainLogRow period z < max a b} :
          Set (ι → ℤ)).ncard := by
  classical
  have hsdiff (a b : ℝ) (hab : a ≤ b) :
      (mainSourceSet period box m b \ mainSourceSet period box m a) =
        {z | (∀ j, (box j).Allows m (z j)) ∧
          a ≤ mainLogRow period z ∧ mainLogRow period z < b} := by
    ext z
    simp only [mainSourceSet, Set.mem_sdiff, Set.mem_ofPred_eq]
    rw [← not_lt]
    tauto
  have hordered (a b : ℝ) (hab : a ≤ b) :
      mainSourceCount period box m b - mainSourceCount period box m a =
        ((mainSourceSet period box m b \ mainSourceSet period box m a).ncard : ℤ) := by
    have hsub : mainSourceSet period box m a ⊆ mainSourceSet period box m b :=
      fun z hz => ⟨hz.1, hz.2.trans_le hab⟩
    exact (Set.cast_ncard_sdiff hsub (main_source_finite period hperiod box m b)).symm
  by_cases hab : a ≤ b
  · simp [hab, hordered a b hab, hsdiff a b hab]
  · have hba := (lt_of_not_ge hab).le
    have heq := hordered b a hba
    rw [hsdiff b a hba] at heq
    rw [ite_eq_right hab, min_eq_right hba, max_eq_left hba]
    omega

theorem main_actual_source_difference {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e m n : ℤ) (hm : 0 < m) :
    mainSourceCount period box m (ownPeriod * ((n + m * e : ℤ) : ℝ) + (m : ℝ) * θ) -
        mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ) =
      mainSourceCount period (fun j => (box j).shift (d j)) m
          (ownPeriod * n + (m : ℝ) * θ) -
        mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ) +
      (if mainLogRow period d ≤ ownPeriod * e then 1 else -1) *
        (mainCrossingSet period box ownPeriod θ d e m n).ncard := by
  classical
  let t := ownPeriod * n + (m : ℝ) * θ
  let l := ownPeriod * n + (m : ℝ) * (θ + mainLogRow period d)
  let r := ownPeriod * n + (m : ℝ) * (θ + ownPeriod * e)
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have htest : l ≤ r ↔ mainLogRow period d ≤ ownPeriod * e := by
    dsimp [l, r]
    rw [add_le_add_iff_left, mul_le_mul_iff_right₀ hmR, add_le_add_iff_left]
  have hl : l = t + (m : ℝ) * mainLogRow period d := by dsimp [l, t]; ring
  have hr : r = ownPeriod * ((n + m * e : ℤ) : ℝ) + (m : ℝ) * θ := by
    dsimp [r]
    push_cast
    ring
  have hmin : min l r =
      ownPeriod * n + (m : ℝ) * min (θ + mainLogRow period d) (θ + ownPeriod * e) := by
    rcases le_total (mainLogRow period d) (ownPeriod * e) with h | h
    · rw [min_eq_left (htest.mpr h), min_eq_left (add_le_add_right h _)]
    · have h' : r ≤ l := by
        dsimp [r, l]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) hmR.le) _
      rw [min_eq_right h', min_eq_right (add_le_add_right h _)]
  have hmax : max l r =
      ownPeriod * n + (m : ℝ) * max (θ + mainLogRow period d) (θ + ownPeriod * e) := by
    rcases le_total (mainLogRow period d) (ownPeriod * e) with h | h
    · rw [max_eq_right (htest.mpr h), max_eq_right (add_le_add_right h _)]
    · have h' : r ≤ l := by
        dsimp [r, l]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right h _) hmR.le) _
      rw [max_eq_left h', max_eq_left (add_le_add_right h _)]
  have hset : ({z | (∀ j, (box j).Allows m (z j)) ∧
      min l r ≤ mainLogRow period z ∧ mainLogRow period z < max l r} : Set (ι → ℤ)) =
        mainCrossingSet period box ownPeriod θ d e m n := by
    ext z
    simp only [mainCrossingSet, Set.mem_ofPred_eq, hmin, hmax, le_sub_iff_add_le,
      sub_lt_iff_lt_add, add_comm (ownPeriod * (n : ℝ))]
  have hcross := main_oriented_crossing_difference period hperiod box m l r
  simp only [hset, htest] at hcross
  rw [← hr]
  change mainSourceCount period box m r - mainSourceCount period box m t = _
  rw [← main_source_count_reindex period box m t d, ← hl]
  linarith

end Erdos269Proof




end

/- Inlined local module UniformAnalytic. -/
section







namespace Erdos269Proof

/-- The width estimate quantifies over every remaining multiplier. -/
theorem uniform_width_contraction {Y η s C : ℝ}
    (hY : 1 < Y) (hη : 0 < η) (hs : s < η / 20)
    (hC : C ≤ Y ^ (η / 2)) {m W e : ℝ}
    (hm0 : 0 ≤ m) (hm : m ≤ Y ^ s) (hW : 0 < W)
    (he : |e| ≤ C * W * Y ^ (-3 * η)) :
    |m * e| < W * Y ^ (-2 * η) := by
  have hY0 : 0 < Y := lt_trans (by norm_num) hY
  have hp : 0 < Y ^ (-3 * η) := Real.rpow_pos_of_pos hY0 _
  calc
    |m * e| = m * |e| := by rw [abs_mul, abs_of_nonneg hm0]
    _ ≤ m * (C * W * Y ^ (-3 * η)) := mul_le_mul_of_nonneg_left he hm0
    _ ≤ m * (Y ^ (η / 2) * W * Y ^ (-3 * η)) := by gcongr
    _ ≤ Y ^ s * (Y ^ (η / 2) * W * Y ^ (-3 * η)) := by gcongr
    _ = W * Y ^ (s + η / 2 - 3 * η) := by
      rw [show s + η / 2 - 3 * η = s + η / 2 + (-3 * η) by ring]
      rw [Real.rpow_add hY0, Real.rpow_add hY0]
      ring
    _ < W * Y ^ (-2 * η) := by
      apply mul_lt_mul_of_pos_left _ hW
      exact (Real.rpow_lt_rpow_left_iff hY).mpr (by linarith)

theorem cramer_integer_zero {E Bh Bm : ℝ} {h₁ h₂ h₃ m₁ m₂ m₃ : ℤ}
    {w₁ w₂ w₃ : ℤ} {β C : ℝ}
    (hh₁ : |(h₁ : ℝ)| ≤ Bh) (hh₂ : |(h₂ : ℝ)| ≤ Bh)
    (hh₃ : |(h₃ : ℝ)| ≤ Bh)
    (hm₁ : |(m₁ : ℝ)| ≤ Bm) (hm₂ : |(m₂ : ℝ)| ≤ Bm)
    (hm₃ : |(m₃ : ℝ)| ≤ Bm)
    (hw₁ : |(w₁ : ℝ) - β * h₁ - C * m₁| ≤ E)
    (hw₂ : |(w₂ : ℝ) - β * h₂ - C * m₂| ≤ E)
    (hw₃ : |(w₃ : ℝ) - β * h₃ - C * m₃| ≤ E)
    (hsmall : 6 * E * Bh * Bm < 1) :
    w₁ * (h₂ * m₃ - h₃ * m₂) +
      w₂ * (h₃ * m₁ - h₁ * m₃) +
      w₃ * (h₁ * m₂ - h₂ * m₁) = 0 := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hw₁
  have hBh : 0 ≤ Bh := (abs_nonneg _).trans hh₁
  have hBm : 0 ≤ Bm := (abs_nonneg _).trans hm₁
  have minor_bound (a b c d : ℝ) (ha : |a| ≤ Bh) (hb : |b| ≤ Bm)
      (hc : |c| ≤ Bh) (hd : |d| ≤ Bm) : |a * b - c * d| ≤ 2 * Bh * Bm := by
    calc
      |a * b - c * d| ≤ |a * b| + |c * d| := abs_sub _ _
      _ = |a| * |b| + |c| * |d| := by rw [abs_mul, abs_mul]
      _ ≤ Bh * Bm + Bh * Bm := by gcongr
      _ = 2 * Bh * Bm := by ring
  let z : ℤ := w₁ * (h₂ * m₃ - h₃ * m₂) +
      w₂ * (h₃ * m₁ - h₁ * m₃) + w₃ * (h₁ * m₂ - h₂ * m₁)
  have hz : (z : ℝ) =
      ((w₁ : ℝ) - β * h₁ - C * m₁) * (h₂ * m₃ - h₃ * m₂) +
      ((w₂ : ℝ) - β * h₂ - C * m₂) * (h₃ * m₁ - h₁ * m₃) +
      ((w₃ : ℝ) - β * h₃ - C * m₃) * (h₁ * m₂ - h₂ * m₁) := by
    dsimp [z]
    push_cast
    ring
  have habs : |(z : ℝ)| ≤ 6 * E * Bh * Bm := by
    rw [hz]
    have term_bound (e a b c d : ℝ) (he : |e| ≤ E)
        (ha : |a| ≤ Bh) (hb : |b| ≤ Bm) (hc : |c| ≤ Bh) (hd : |d| ≤ Bm) :
        |e * (a * b - c * d)| ≤ E * (2 * Bh * Bm) := by
      rw [abs_mul]
      exact mul_le_mul he (minor_bound a b c d ha hb hc hd) (abs_nonneg _) hE
    have bound₁ := term_bound _ _ _ _ _ hw₁ hh₂ hm₃ hh₃ hm₂
    have bound₂ := term_bound _ _ _ _ _ hw₂ hh₃ hm₁ hh₁ hm₃
    have bound₃ := term_bound _ _ _ _ _ hw₃ hh₁ hm₂ hh₂ hm₁
    have triangle₁ := abs_add_le
      (((w₁ : ℝ) - β * h₁ - C * m₁) * (h₂ * m₃ - h₃ * m₂))
      (((w₂ : ℝ) - β * h₂ - C * m₂) * (h₃ * m₁ - h₁ * m₃))
    have triangle₂ := abs_add_le
      (((w₁ : ℝ) - β * h₁ - C * m₁) * (h₂ * m₃ - h₃ * m₂) +
       ((w₂ : ℝ) - β * h₂ - C * m₂) * (h₃ * m₁ - h₁ * m₃))
      (((w₃ : ℝ) - β * h₃ - C * m₃) * (h₁ * m₂ - h₂ * m₁))
    nlinarith
  have hzsmall : |z| < 1 := by exact_mod_cast (habs.trans_lt hsmall)
  change z = 0
  have := abs_lt.mp hzsmall
  omega

end Erdos269Proof

end

/- Inlined local module UniformLimits. -/
section



namespace Erdos269Proof

open Filter

theorem eventually_uniform_width_contraction {η s : ℝ} (hη : 0 < η)
    (hs : s < η / 20) (C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ m W e : ℝ, 0 ≤ m → m ≤ Y ^ s → 0 < W →
      |e| ≤ C * W * Y ^ (-3 * η) → |m * e| < W * Y ^ (-2 * η) := by
  have hC : ∀ᶠ Y : ℝ in atTop, C ≤ Y ^ (η / 2) :=
    (tendsto_rpow_atTop (half_pos hη)).eventually (eventually_ge_atTop C)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hC] with Y hY hCY
  intro m W e hm0 hm hW he
  exact uniform_width_contraction hY hη hs hCY hm0 hm hW he

theorem grid_rounding_descends {Y η : ℝ} {k j : ℤ}
    (hY : 1 < Y) (hη : 0 < η)
    (hbelow : Y ^ (((j - 1 : ℤ) : ℝ) * η) < Y ^ (((k : ℝ) - 2) * η)) :
    j < k := by
  have hexponent := (Real.rpow_lt_rpow_left_iff hY).mp hbelow
  push_cast at hexponent
  have hreal : (j : ℝ) < (k : ℝ) := by nlinarith
  exact_mod_cast hreal

end Erdos269Proof

end

/- Inlined local module WidthDescent. -/
section



/-! A finite ordinal bound for simultaneous nominal-width descent. -/

namespace Erdos269Proof

theorem width_potential_strictly_decreases {ι : Type*} [Fintype ι]
    (parent child : ι → ℕ) (selected : ι)
    (hle : ∀ i, child i ≤ parent i) (hlt : child selected < parent selected) :
    ∑ i, child i < ∑ i, parent i := by
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨selected, Finset.mem_univ _, hlt⟩

theorem width_descent_length_bound {ι : Type*} [Fintype ι]
    (states : ℕ → ι → ℕ) (steps : ℕ)
    (hstep : ∀ t < steps, ∃ selected,
      (∀ i, states (t + 1) i ≤ states t i) ∧ states (t + 1) selected < states t selected) :
    steps + (∑ i, states steps i) ≤ ∑ i, states 0 i := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    have hprior := ih (fun t ht => hstep t (Nat.lt_trans ht (Nat.lt_succ_self _)))
    obtain ⟨selected, hle, hlt⟩ := hstep steps (Nat.lt_succ_self _)
    have hdrop := width_potential_strictly_decreases (states steps) (states (steps + 1))
      selected hle hlt
    omega

theorem bounded_width_grid_steps {ι : Type*} [Fintype ι]
    (states : ℕ → ι → ℕ) (steps bands : ℕ)
    (hstart : ∀ i, states 0 i ≤ bands)
    (hstep : ∀ t < steps, ∃ selected,
      (∀ i, states (t + 1) i ≤ states t i) ∧ states (t + 1) selected < states t selected) :
    steps ≤ Fintype.card ι * bands := by
  have hlength := width_descent_length_bound states steps hstep
  have hsum : (∑ i, states 0 i) ≤ Fintype.card ι * bands := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstart i))
  omega

theorem width_descent_reaches_stop {ι : Type*} [Fintype ι]
    (states : ℕ → ι → ℕ) (stopped : ℕ → Prop)
    (hstep : ∀ t, ¬ stopped t → ∃ selected,
      (∀ i, states (t + 1) i ≤ states t i) ∧ states (t + 1) selected < states t selected) :
    ∃ t ≤ (∑ i, states 0 i), stopped t := by
  classical
  by_contra hnone
  push_neg at hnone
  let bound := ∑ i, states 0 i
  have hlength := width_descent_length_bound states (bound + 1) (by
    intro t ht
    exact hstep t (hnone t (by omega)))
  omega

end Erdos269Proof

end

/- Inlined local module MainFilterShortening. -/
section



/-! Exact signed coordinate strips and the finite offset-band descent. -/
namespace Erdos269Proof

open scoped Classical

def MainFilterAxis.gained (B : MainFilterAxis) (d : ℤ) : MainFilterAxis :=
  match B.upper with
  | none => ⟨B.lower - d, some (B.lower - min d 0)⟩
  | some r =>
    if 0 ≤ d then ⟨B.lower - d, some (min B.lower (r - d))⟩
    else ⟨max (B.lower - d) r, some (r - d)⟩

def MainFilterAxis.lost (B : MainFilterAxis) (d : ℤ) : MainFilterAxis :=
  match B.upper with
  | none => ⟨B.lower, some (B.lower - min d 0)⟩
  | some r =>
    if 0 ≤ d then ⟨max B.lower (r - d), some r⟩
    else ⟨B.lower, some (min r (B.lower - d))⟩

theorem main_axis_strip_membership (B : MainFilterAxis) (d m z : ℤ) (hm : 0 < m) :
    ((B.gained d).Allows m z ↔ (B.shift d).Allows m z ∧ ¬ B.Allows m z) ∧
    ((B.lost d).Allows m z ↔ B.Allows m z ∧ ¬ (B.shift d).Allows m z) := by
  rcases B with ⟨l, _ | r⟩
  · by_cases hd : 0 ≤ d
    · have hmul := mul_nonneg hm.le hd
      simp [MainFilterAxis.Allows, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.shift, min_eq_right hd, mul_sub]
      omega
    · have hd' := (lt_of_not_ge hd).le
      have hmul := mul_nonpos_of_nonneg_of_nonpos hm.le hd'
      simp [MainFilterAxis.Allows, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.shift, min_eq_left hd', mul_sub]
      omega
  · by_cases hd : 0 ≤ d
    · have hmul := mul_nonneg hm.le hd
      simp [MainFilterAxis.Allows, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.shift, hd, mul_min_of_nonneg _ _ hm.le,
        mul_max_of_nonneg _ _ hm.le, mul_sub]
      omega
    · have hmul := mul_nonpos_of_nonneg_of_nonpos hm.le (lt_of_not_ge hd).le
      simp [MainFilterAxis.Allows, MainFilterAxis.gained, MainFilterAxis.lost,
        MainFilterAxis.shift, hd, mul_min_of_nonneg _ _ hm.le,
        mul_max_of_nonneg _ _ hm.le, mul_sub]
      omega
def MainFilterAxis.width (B : MainFilterAxis) : ℤ :=
  max ((B.upper.getD B.lower) - B.lower) 0

theorem main_axis_strip_width (B : MainFilterAxis) (d : ℤ) :
    (B.gained d).upper.isSome ∧ (B.lost d).upper.isSome ∧
      (B.gained d).width ≤ |d| ∧ (B.lost d).width ≤ |d| ∧
      (B.upper.isSome → (B.gained d).width ≤ B.width ∧ (B.lost d).width ≤ B.width) := by
  rcases B with ⟨l, _ | r⟩ <;> by_cases hd : 0 ≤ d
  · simp [MainFilterAxis.gained, MainFilterAxis.lost, MainFilterAxis.width,
      min_eq_right hd, abs_of_nonneg hd, hd]
  · have hd' := (lt_of_not_ge hd).le
    simp [MainFilterAxis.gained, MainFilterAxis.lost, MainFilterAxis.width,
      abs_of_nonpos hd', hd']
  · simp only [MainFilterAxis.gained, MainFilterAxis.lost, MainFilterAxis.width,
      ite_eq_left hd, Option.isSome_some, Option.getD_some, abs_of_nonneg hd, true_and, true_implies]
    omega
  · have hd' := (lt_of_not_ge hd).le
    simp only [MainFilterAxis.gained, MainFilterAxis.lost, MainFilterAxis.width,
      ite_eq_right hd, Option.isSome_some, Option.getD_some, abs_of_nonpos hd', true_and, true_implies]
    omega

theorem main_axis_count_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (hperiod : ∀ i, 0 < period i)
    (B : ι → MainFilterAxis) (j : ι) (d m : ℤ) (hm : 0 < m) (t : ℝ) :
    mainSourceCount period (Function.update B j ((B j).shift d)) m t -
        mainSourceCount period B m t =
      mainSourceCount period (Function.update B j ((B j).gained d)) m t -
        mainSourceCount period (Function.update B j ((B j).lost d)) m t := by
  let O := mainSourceSet period B m t
  let N := mainSourceSet period (Function.update B j ((B j).shift d)) m t
  have hset (A : MainFilterAxis) (z : ι → ℤ) :
      z ∈ mainSourceSet period (Function.update B j A) m t ↔
        (∀ i, i ≠ j → (B i).Allows m (z i)) ∧ mainLogRow period z < t ∧
          A.Allows m (z j) := by
    change ((∀ i, (Function.update B j A i).Allows m (z i)) ∧ mainLogRow period z < t) ↔ _
    constructor
    · rintro ⟨hz, hlog⟩
      exact ⟨fun i hi => by simpa [Function.update_of_ne hi] using hz i, hlog, by simpa using hz j⟩
    · rintro ⟨hz, hlog, hj⟩
      refine ⟨fun i => ?_, hlog⟩
      by_cases hi : i = j
      · simpa [hi] using hj
      · simpa [Function.update_of_ne hi] using hz i hi
  have hsetOld (z : ι → ℤ) : z ∈ O ↔
      (∀ i, i ≠ j → (B i).Allows m (z i)) ∧ mainLogRow period z < t ∧
        (B j).Allows m (z j) := by
    simpa [O] using hset (B j) z
  have hgain : mainSourceSet period (Function.update B j ((B j).gained d)) m t = N \ O := by
    ext z
    rw [hset, Set.mem_sdiff, show z ∈ N ↔ _ from hset _ _, hsetOld,
      (main_axis_strip_membership (B j) d m (z j) hm).1]
    tauto
  have hlost : mainSourceSet period (Function.update B j ((B j).lost d)) m t = O \ N := by
    ext z
    rw [hset, Set.mem_sdiff, show z ∈ N ↔ _ from hset _ _, hsetOld,
      (main_axis_strip_membership (B j) d m (z j) hm).2]
    tauto
  have hOf : O.Finite := main_source_finite period hperiod B m t
  have hNf : N.Finite := main_source_finite period hperiod _ m t
  have hN := Set.ncard_inter_add_ncard_sdiff_eq_ncard N O hNf
  have hO := Set.ncard_inter_add_ncard_sdiff_eq_ncard O N hOf
  rw [Set.inter_comm O N] at hO
  unfold mainSourceCount
  rw [hgain, hlost]
  change (N.ncard : ℤ) - O.ncard = ((N \ O).ncard : ℤ) - (O \ N).ncard
  omega

noncomputable def mainAxisTelescoping {ι : Type*}
    [Fintype ι] [DecidableEq ι] (period : ι → ℝ) (d : ι → ℤ) (m : ℤ) (t : ℝ) :
    List ι → (ι → MainFilterAxis) → ℤ
  | [], _ => 0
  | j :: tail, box =>
    mainSourceCount period (Function.update box j ((box j).gained (d j))) m t -
      mainSourceCount period (Function.update box j ((box j).lost (d j))) m t +
      mainAxisTelescoping period d m t tail
        (Function.update box j ((box j).shift (d j)))

theorem main_axis_telescoping {ι : Type*} [Fintype ι] [DecidableEq ι]
    (period : ι → ℝ) (hperiod : ∀ i, 0 < period i) (d : ι → ℤ)
    (m : ℤ) (hm : 0 < m) (t : ℝ) (L : List ι) (hL : L.Nodup)
    (box : ι → MainFilterAxis) :
    mainSourceCount period (fun j => if j ∈ L then (box j).shift (d j) else box j) m t -
        mainSourceCount period box m t = mainAxisTelescoping period d m t L box := by
  induction L generalizing box with
  | nil => simp [mainAxisTelescoping]
  | cons j tail ih =>
    obtain ⟨hj, htail⟩ := List.nodup_cons.mp hL
    let B := Function.update box j ((box j).shift (d j))
    have heq : (fun i => if i ∈ j :: tail then (box i).shift (d i) else box i) =
        (fun i => if i ∈ tail then (B i).shift (d i) else B i) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [hj, B]
      · simp [hi, B]
    rw [heq]
    have haxis := main_axis_count_difference period hperiod box j (d j) m hm t
    have hrest := ih htail B
    simp only [mainAxisTelescoping]
    change mainSourceCount period B m t - _ = _ at haxis
    linarith

theorem main_bands_descend {ι : Type*} [Fintype ι]
    (bands : ℕ) (parent child : ι → Option ℕ) (j : ι)
    (hkeep : ∀ k, k ≠ j → child k = parent k)
    (hchange : (parent j = none ∧ child j = some bands) ∨
      ∃ v w, parent j = some v ∧ child j = some w ∧ w < v) :
    (∑ i, (child i).getD (bands + 1)) < ∑ i, (parent i).getD (bands + 1) := by
  have hdrop : (child j).getD (bands + 1) < (parent j).getD (bands + 1) := by
    rcases hchange with ⟨h, h'⟩ | ⟨v, w, h, h', hlt⟩
    · simp [h, h']
    · simpa [h, h'] using hlt
  apply width_potential_strictly_decreases _ _ j _ hdrop
  intro i
  by_cases hi : i = j
  · simpa [hi] using hdrop.le
  · rw [hkeep i hi]

end Erdos269Proof



end

/- Inlined local module FirstLayerCounts. -/
section


/-! Removing one prime-exponent layer gives the exact strict complementary count. -/

namespace Erdos269Proof

open scoped Classical

def incrementPrimeExponent {P : Finset ℕ} (p : P) (exponent : P → ℕ) : P → ℕ :=
  exponent + Pi.single p 1

def decrementPrimeExponent {P : Finset ℕ} (p : P) (exponent : P → ℕ) : P → ℕ :=
  exponent - Pi.single p 1

theorem incrementPrimeExponent_injective {P : Finset ℕ} (p : P) :
    Function.Injective (incrementPrimeExponent p) := by
  intro a b hab
  exact add_right_cancel hab

theorem increment_decrementPrimeExponent {P : Finset ℕ} (p : P) (exponent : P → ℕ)
    (hpositive : exponent p ≠ 0) :
    incrementPrimeExponent p (decrementPrimeExponent p exponent) = exponent := by
  ext q
  by_cases hqp : q = p
  · subst q
    simp only [incrementPrimeExponent, decrementPrimeExponent, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_same]
    omega
  · simp [incrementPrimeExponent, decrementPrimeExponent, Pi.single_eq_of_ne hqp]

theorem primeLogRow_increment {P : Finset ℕ} (p : P) (exponent : P → ℕ) :
    primeLogRow P (fun q => (incrementPrimeExponent p exponent q : ℝ)) =
      primeLogRow P (fun q => (exponent q : ℝ)) + Real.log (p : ℕ) := by
  have hcast : (fun q => (incrementPrimeExponent p exponent q : ℝ)) =
      (fun q => (exponent q : ℝ)) + Pi.single p 1 := by
    ext q
    by_cases hqp : q = p
    · subst q
      simp [incrementPrimeExponent]
    · simp [incrementPrimeExponent, Pi.single_eq_of_ne hqp]
  rw [hcast, map_add]
  congr 1
  simp [primeLogRow_apply, Pi.single_apply]

theorem increment_mem_logarithmicExponentPoints {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) (exponent : P → ℕ) (t : ℝ) :
    incrementPrimeExponent p exponent ∈ logarithmicExponentPoints P t ↔
      exponent ∈ logarithmicExponentPoints P (t - Real.log (p : ℕ)) := by
  rw [mem_logarithmicExponentPoints hP, mem_logarithmicExponentPoints hP,
    primeLogRow_increment]
  constructor <;> intro h <;> linarith

theorem positive_exponent_points_eq_image {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) (t : ℝ) :
    (logarithmicExponentPoints P t).filter (fun exponent => exponent p ≠ 0) =
      (logarithmicExponentPoints P (t - Real.log (p : ℕ))).image (incrementPrimeExponent p) := by
  ext exponent
  constructor
  · intro he
    obtain ⟨he, hp⟩ := Finset.mem_filter.mp he
    let previous := decrementPrimeExponent p exponent
    have hrestore : incrementPrimeExponent p previous = exponent :=
      increment_decrementPrimeExponent p exponent hp
    refine Finset.mem_image.mpr ⟨previous, ?_, hrestore⟩
    apply (increment_mem_logarithmicExponentPoints hP p previous t).mp
    simpa only [hrestore] using he
  · intro he
    obtain ⟨previous, hp, rfl⟩ := Finset.mem_image.mp he
    apply Finset.mem_filter.mpr
    refine ⟨(increment_mem_logarithmicExponentPoints hP p previous t).mpr hp, ?_⟩
    simp [incrementPrimeExponent]

noncomputable def strictComplementCount (P : Finset ℕ) (p : P) (t : ℝ) : ℕ :=
  ((logarithmicExponentPoints P t).filter (fun exponent => exponent p = 0)).card

theorem strict_count_first_layer {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (t : ℝ) :
    smoothLogCount P t = smoothLogCount P (t - Real.log (p : ℕ)) + strictComplementCount P p t := by
  have hpositive :
      ((logarithmicExponentPoints P t).filter (fun exponent => exponent p ≠ 0)).card =
        (logarithmicExponentPoints P (t - Real.log (p : ℕ))).card := by
    rw [positive_exponent_points_eq_image hP p t]
    exact Finset.card_image_of_injective _ (incrementPrimeExponent_injective p)
  have hpartition := (logarithmicExponentPoints P t).card_filter_add_card_filter_not
    (fun exponent => exponent p = 0)
  rw [smoothLogCount_eq_exponent_card hP, smoothLogCount_eq_exponent_card hP]
  change _ = _ + ((logarithmicExponentPoints P t).filter (fun exponent => exponent p = 0)).card
  rw [← hpositive]
  simpa only [Nat.add_comm] using hpartition.symm

theorem strict_count_first_difference {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (t : ℝ) :
    (smoothLogCount P t : ℤ) - smoothLogCount P (t - Real.log (p : ℕ)) =
      strictComplementCount P p t := by
  have h := strict_count_first_layer hP p t
  omega

theorem strict_count_own_clock_difference {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (n : ℤ) :
    (smoothLogCount P ((n : ℝ) * Real.log (p : ℕ)) : ℤ) -
      smoothLogCount P (((n - 1 : ℤ) : ℝ) * Real.log (p : ℕ)) =
        strictComplementCount P p ((n : ℝ) * Real.log (p : ℕ)) := by
  have htime : (((n - 1 : ℤ) : ℝ) * Real.log (p : ℕ)) =
      (n : ℝ) * Real.log (p : ℕ) - Real.log (p : ℕ) := by
    push_cast
    ring
  rw [htime]
  exact strict_count_first_difference hP p ((n : ℝ) * Real.log (p : ℕ))

end Erdos269Proof

end

/- Inlined local module ComplementaryLogCount. -/
section


/-! The zero exponent layer is the strict count for the complementary prime set. -/

namespace Erdos269Proof

open scoped Classical

theorem hasPrimeFactorsIn_erase_iff {P : Finset ℕ} {p n : ℕ} (hp : p.Prime) :
    Erdos269.HasPrimeFactorsIn (P.erase p : Set ℕ) n ↔
      Erdos269.HasPrimeFactorsIn (P : Set ℕ) n ∧ ¬ p ∣ n := by
  constructor
  · intro h
    refine ⟨⟨h.1, ?_⟩, ?_⟩
    · intro q hq hdiv
      exact (Finset.mem_erase.mp (h.2 q hq hdiv)).2
    · intro hdiv
      have hmem := h.2 p hp hdiv
      exact (Finset.mem_erase.mp hmem).1 rfl
  · rintro ⟨h, hnot⟩
    refine ⟨h.1, ?_⟩
    intro q hq hdiv
    apply Finset.mem_erase.mpr
    refine ⟨?_, h.2 q hq hdiv⟩
    rintro rfl
    exact hnot hdiv

theorem smoothLogPoints_erase_exponent_image {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) (t : ℝ) :
    smoothLogPoints (P.erase (p : ℕ)) t =
      ((logarithmicExponentPoints P t).filter (fun exponent => exponent p = 0)).image
        (smoothExponentValue P) := by
  ext n
  constructor
  · intro hn
    obtain ⟨herase, hlog⟩ := mem_smoothLogPoints.mp hn
    obtain ⟨hsmooth, hnot⟩ := (hasPrimeFactorsIn_erase_iff (hP p p.property)).mp herase
    let exponent : P → ℕ := fun q => n.factorization (q : ℕ)
    have hvalue : smoothExponentValue P exponent = n := smoothExponentValue_reconstruct hsmooth
    refine Finset.mem_image.mpr ⟨exponent, Finset.mem_filter.mpr ⟨?_, ?_⟩, hvalue⟩
    · apply (mem_logarithmicExponentPoints hP).mpr
      rw [primeLogRow_natCast hP, hvalue]
      exact hlog
    · change n.factorization (p : ℕ) = 0
      by_contra hnonzero
      exact hnot (Nat.dvd_of_factorization_pos hnonzero)
  · intro hn
    obtain ⟨exponent, he, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨he, hpzero⟩ := Finset.mem_filter.mp he
    apply mem_smoothLogPoints.mpr
    refine ⟨(hasPrimeFactorsIn_erase_iff (hP p p.property)).mpr ⟨?_, ?_⟩, ?_⟩
    · exact smoothExponentValue_smooth hP exponent
    · intro hdiv
      have hpositive := (hP p p.property).factorization_pos_of_dvd
        (Nat.ne_of_gt (smoothExponentValue_pos hP exponent)) hdiv
      rw [smoothExponentValue_factorization hP, hpzero] at hpositive
      omega
    · rw [← primeLogRow_natCast hP]
      exact (mem_logarithmicExponentPoints hP).mp he

theorem strictComplementCount_eq_smoothLogCount_erase {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) (t : ℝ) :
    strictComplementCount P p t = smoothLogCount (P.erase (p : ℕ)) t := by
  rw [smoothLogCount, smoothLogPoints_erase_exponent_image hP]
  exact (Finset.card_image_of_injective _ (smoothExponentValue_injective hP)).symm

theorem strict_smooth_count_complement_difference {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (p : P) (t : ℝ) :
    (smoothLogCount P t : ℤ) - smoothLogCount P (t - Real.log (p : ℕ)) =
      smoothLogCount (P.erase (p : ℕ)) t := by
  rw [← strictComplementCount_eq_smoothLogCount_erase hP p t]
  exact strict_count_first_difference hP p t

end Erdos269Proof

end

/- Inlined local module FilteredCountDigits. -/
section


/-! Exact filtered complementary counts and short own-clock telescopes. -/

namespace Erdos269Proof

def ownClockDifference (e : ℤ) (f : ℤ → ℤ) (n : ℤ) : ℤ := f (n + e) - f n

def ownClockPacket : List ℤ → (ℤ → ℤ) → (ℤ → ℤ)
  | [], f => f
  | e :: rest, f => ownClockDifference e (ownClockPacket rest f)

def ownBackwardDifference (f : ℤ → ℤ) (n : ℤ) : ℤ := f n - f (n - 1)

theorem ownBackwardDifference_clockDifference (e : ℤ) (f : ℤ → ℤ) :
    ownBackwardDifference (ownClockDifference e f) =
      ownClockDifference e (ownBackwardDifference f) := by
  funext n
  unfold ownBackwardDifference ownClockDifference
  rw [show n - 1 + e = n + e - 1 by ring]
  ring

theorem ownBackwardDifference_clockPacket (shifts : List ℤ) (f : ℤ → ℤ) :
    ownBackwardDifference (ownClockPacket shifts f) =
      ownClockPacket shifts (ownBackwardDifference f) := by
  induction shifts with
  | nil => rfl
  | cons e rest ih =>
    simp only [ownClockPacket, ownBackwardDifference_clockDifference, ih]

theorem ownBackwardDifference_telescope (f : ℤ → ℤ) (n : ℤ) (k : ℕ) :
    f n - f (n - (k : ℤ)) =
      ∑ j ∈ Finset.range k, ownBackwardDifference f (n - (j : ℤ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold ownBackwardDifference
    rw [show n - ((k + 1 : ℕ) : ℤ) = n - (k : ℤ) - 1 by push_cast; ring]
    ring

theorem strict_smooth_clock_digit {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (p : P) (shifts : List ℤ) (n : ℤ) (k : ℕ) :
    let F := ownClockPacket shifts
      (fun h => (smoothLogCount P ((h : ℝ) * Real.log (p : ℕ)) : ℤ))
    let G := ownClockPacket shifts
      (fun h => (smoothLogCount (P.erase (p : ℕ)) ((h : ℝ) * Real.log (p : ℕ)) : ℤ))
    F n - F (n - (k : ℤ)) = ∑ j ∈ Finset.range k, G (n - (j : ℤ)) := by
  let f : ℤ → ℤ := fun h => (smoothLogCount P ((h : ℝ) * Real.log (p : ℕ)) : ℤ)
  let g : ℤ → ℤ := fun h =>
    (smoothLogCount (P.erase (p : ℕ)) ((h : ℝ) * Real.log (p : ℕ)) : ℤ)
  have hfirst : ownBackwardDifference f = g := by
    funext h
    exact (strict_count_own_clock_difference hP p h).trans
      (congrArg (fun c : ℕ => (c : ℤ)) (strictComplementCount_eq_smoothLogCount_erase hP p _))
  change ownClockPacket shifts f n - ownClockPacket shifts f (n - (k : ℤ)) =
    ∑ j ∈ Finset.range k, ownClockPacket shifts g (n - (j : ℤ))
  rw [ownBackwardDifference_telescope, ownBackwardDifference_clockPacket, hfirst]

end Erdos269Proof

end

/- Inlined local module MainFilterExternal. -/
section



/-! Applying unused main factors outerWordly to each exact signed count identity. -/
namespace Erdos269Proof

theorem ownClockDifference_comm (e f : ℤ) (g : ℤ → ℤ) :
    ownClockDifference e (ownClockDifference f g) =
      ownClockDifference f (ownClockDifference e g) := by
  funext n
  unfold ownClockDifference
  rw [show n + e + f = n + f + e by ring]
  ring

theorem ownClockPacket_perm {E F : List ℤ} (h : E.Perm F) (g : ℤ → ℤ) :
    ownClockPacket E g = ownClockPacket F g := by
  induction h with
  | nil => rfl
  | cons e h ih =>
    simp only [ownClockPacket, ih]
  | swap e f t =>
    exact ownClockDifference_comm _ _ _
  | trans h h' ih ih' =>
    exact ih.trans ih'

theorem ownClockPacket_append (E F : List ℤ) (g : ℤ → ℤ) :
    ownClockPacket (E ++ F) g = ownClockPacket E (ownClockPacket F g) := by
  induction E with
  | nil => rfl
  | cons e E ih => simp only [List.cons_append, ownClockPacket, ih]

theorem ownClockPacket_add (E : List ℤ) (f g : ℤ → ℤ) :
    ownClockPacket E (f + g) = ownClockPacket E f + ownClockPacket E g := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    funext n
    simp only [ownClockPacket, ih, ownClockDifference, Pi.add_apply]
    ring

theorem ownClockPacket_sub (E : List ℤ) (f g : ℤ → ℤ) :
    ownClockPacket E (f - g) = ownClockPacket E f - ownClockPacket E g := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    funext n
    simp only [ownClockPacket, ih, ownClockDifference, Pi.sub_apply]
    ring

theorem ownClockPacket_constant (E : List ℤ) (hE : E ≠ []) (c : ℤ) :
    ownClockPacket E (fun _ => c) = 0 := by
  induction E with
  | nil => exact (hE rfl).elim
  | cons e E ih =>
    by_cases h : E = []
    · subst E
      funext n
      simp [ownClockPacket, ownClockDifference]
    · funext n
      simp [ownClockPacket, ownClockDifference, ih h]

theorem main_crossing_translate_origin {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (box : ι → MainFilterAxis) (ownPeriod θ : ℝ)
    (d : ι → ℤ) (e f m n : ℤ) :
    mainCrossingSet period box ownPeriod θ d e m (n + m * f) =
      mainCrossingSet period box ownPeriod (θ + ownPeriod * f) d e m n := by
  have hmin : min (θ + ownPeriod * f + mainLogRow period d)
      (θ + ownPeriod * f + ownPeriod * e) =
      ownPeriod * f + min (θ + mainLogRow period d) (θ + ownPeriod * e) := by
    rw [add_comm θ (ownPeriod * (f : ℝ))]
    simp only [add_assoc, min_add_add_left]
  have hmax : max (θ + ownPeriod * f + mainLogRow period d)
      (θ + ownPeriod * f + ownPeriod * e) =
      ownPeriod * f + max (θ + mainLogRow period d) (θ + ownPeriod * e) := by
    rw [add_comm θ (ownPeriod * (f : ℝ))]
    simp only [add_assoc, max_add_add_left]
  ext z
  simp only [mainCrossingSet, Set.mem_ofPred_eq, hmin, hmax]
  push_cast
  constructor
  · rintro ⟨ha, hl, hu⟩
    exact ⟨ha, by linarith, by linarith⟩
  · rintro ⟨ha, hl, hu⟩
    exact ⟨ha, by linarith, by linarith⟩

theorem main_clock_packet_one_exact_stage {ι : Type*} [Fintype ι]
    (period : ι → ℝ) (hperiod : ∀ j, 0 < period j)
    (box : ι → MainFilterAxis) (ownPeriod θ : ℝ) (d : ι → ℤ)
    (e m : ℤ) (hm : 0 < m) (E F : List ℤ) (hF : F.Perm (E ++ [m * e])) :
    let G := fun n : ℤ => mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ)
    let R := fun n : ℤ => (if mainLogRow period d ≤ ownPeriod * e then (1 : ℤ) else -1) *
      (mainCrossingSet period box ownPeriod θ d e m n).ncard
    let H := fun n : ℤ => mainSourceCount period (fun j => (box j).shift (d j)) m
      (ownPeriod * n + (m : ℝ) * θ)
    ownClockPacket F G = ownClockPacket E H - ownClockPacket E G + ownClockPacket E R := by
  dsimp
  rw [ownClockPacket_perm hF, ownClockPacket_append]
  have hs : ownClockPacket [m * e]
      (fun n : ℤ => mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ)) =
      (fun n : ℤ => mainSourceCount period (fun j => (box j).shift (d j)) m
        (ownPeriod * n + (m : ℝ) * θ)) -
      (fun n : ℤ => mainSourceCount period box m (ownPeriod * n + (m : ℝ) * θ)) +
      (fun n : ℤ => (if mainLogRow period d ≤ ownPeriod * e then (1 : ℤ) else -1) *
        (mainCrossingSet period box ownPeriod θ d e m n).ncard) := by
    funext n
    exact main_actual_source_difference period hperiod box ownPeriod θ d e m n hm
  rw [hs, ownClockPacket_add, ownClockPacket_sub]

end Erdos269Proof


end
