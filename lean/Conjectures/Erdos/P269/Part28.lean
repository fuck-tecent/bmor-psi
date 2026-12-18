import Conjectures.Erdos.P269.Part27
noncomputable section
/- Inlined local module SourceRootNativeAugmented. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The intrinsic signed tuple lattice is exactly the saturated augmented witness lattice. -/
namespace Erdos269Proof

noncomputable section

def sourceRootAppendLinear {Z : Type*} [AddCommGroup Z] {n : ℕ}
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) : (Z × ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ) where
  toFun z := sourceRootAppend (encode z.1) z.2
  map_add' z w := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [sourceRootAppend]
    | cast k => simp [sourceRootAppend, map_add]
  map_smul' m z := by
    funext k
    induction k using Fin.lastCases with
    | last => simp [sourceRootAppend]
    | cast k => simp [sourceRootAppend, map_smul]

theorem sourceRootAppendLinear_castSucc {Z : Type*} [AddCommGroup Z] {n : ℕ}
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) (a : Z × ℤ) (k : Fin n) :
    sourceRootAppendLinear encode a k.castSucc = encode a.1 k := by
  simp [sourceRootAppendLinear, sourceRootAppend]

theorem sourceRootAppendLinear_last {Z : Type*} [AddCommGroup Z] {n : ℕ}
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) (a : Z × ℤ) :
    sourceRootAppendLinear encode a (Fin.last n) = a.2 := by
  simp [sourceRootAppendLinear, sourceRootAppend]

theorem sourceRootAppendLinear_injective {Z : Type*} [AddCommGroup Z] {n : ℕ}
    (encode : Z →ₗ[ℤ] (Fin n → ℤ)) (h : Function.Injective encode) :
    Function.Injective (sourceRootAppendLinear encode) := by
  intro a b he
  apply Prod.ext
  · apply h
    funext j
    have hj := congrFun he j.castSucc
    simpa [sourceRootAppendLinear, sourceRootAppend] using hj
  · have hj := congrFun he (Fin.last n)
    simpa [sourceRootAppendLinear, sourceRootAppend] using hj

theorem sourceRoot_flat_cast_compatible {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : (((MainComplement (Fin r) i → ℤ) × ℤ) ×
      witnessIntegerLattice W)) :
    sourceRootFlatEmbedding W (sourceRootSignedLift i W z) =
      integerEuclideanCast (r + r) (sourceRootFlatCoordinates i W z) :=
  sourceRootFlatEmbedding_compatible i W z.1.1 z.1.2 z.2


theorem sourceRoot_flat_coordinates_complete {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : Fin (r + r) → ℤ)
    (hz : integerEuclideanCast (r + r) z ∈ (sourceRootFlatEmbedding W).toLinearMap.range) :
    ∃ w, sourceRootFlatCoordinates i W w = z := by
  obtain ⟨w, hw⟩ := hz
  let u (j : Fin r) := z (finSumFinEquiv (.inl j : Fin r ⊕ Fin r))
  let v (j : Fin r) := z (finSumFinEquiv (.inr j : Fin r ⊕ Fin r))
  have hv (j : Fin r) : ((WithLp.snd w : W) : EuclideanSpace ℝ (Fin r)) j = (v j : ℝ) := by
    have h := congrArg (fun a : EuclideanSpace ℝ (Fin (r+r)) =>
      a (finSumFinEquiv (.inr j : Fin r ⊕ Fin r))) hw
    change (sourceRootFlatEmbedding W w) (finSumFinEquiv (.inr j : Fin r ⊕ Fin r)) = _ at h
    rw [sourceRootFlatEmbedding] at h
    change (sourceRootIntegralEmbedding W w)
      ((finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)).symm (finSumFinEquiv (.inr j))) =
      (v j : ℝ) at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  let x : witnessIntegerLattice W :=
    ⟨WithLp.snd w, (mem_integerEuclideanLattice _).mpr ⟨v, by ext j; exact hv j⟩⟩
  refine ⟨((fun j => u j, -u i), x), ?_⟩
  funext j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)).surjective j
  cases j with
  | inl j =>
    rw [sourceRootFlatCoordinates_inl, sourceRoot_protect_signed]
  | inr j =>
    rw [sourceRootFlatCoordinates_inr]
    apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℝ)))
    rw [SourceRootOwnReal.integerOwn_cast]
    exact hv j


theorem sourceRoot_saturated_augmented_equiv
    {Z E : Type*} [AddCommGroup Z] [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (V : Submodule ℝ E) (j : Z →ₗ[ℤ] E) (reference : E)
    (embedding : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hinj : Function.Injective embedding)
    (encode : Z →ₗ[ℤ] (Fin n → ℤ))
    (hencodeInj : Function.Injective encode)
    (hencode : ∀ z, embedding (j z) = integerEuclideanCast n (encode z))
    (hcomplete : ∀ y, integerEuclideanCast n y ∈ embedding.range → ∃ z, encode z = y)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin (n+1))))
    (hU : U.map (sourceRootAppendEquiv n).toLinearMap =
      sourceRootRealAffineSpace (V.map embedding) (embedding reference)) :
    let L := sourceRootAffineLattice V j reference
    ∃ e : L ≃ₗ[ℤ] witnessIntegerLattice U, ∀ z : L,
      (((e z : witnessIntegerLattice U) : U) : EuclideanSpace ℝ (Fin (n+1))) =
        integerEuclideanCast (n+1) (sourceRootAppendLinear encode (z : Z × ℤ)) := by
  dsimp only
  let L := sourceRootAffineLattice V j reference
  let f := (integerEuclideanCast (n+1)).comp ((sourceRootAppendLinear encode).comp L.subtype)
  have hmem (z : Z) (m : ℤ) :
      integerEuclideanCast (n+1) (sourceRootAppend (encode z) m) ∈ U ↔ (z,m) ∈ L := by
    let v := integerEuclideanCast (n+1) (sourceRootAppend (encode z) m)
    have he : v ∈ U ↔ sourceRootAppendEquiv n v ∈ U.map (sourceRootAppendEquiv n).toLinearMap := by
      constructor
      · exact fun h => ⟨v,h,rfl⟩
      · rintro ⟨w, hw, he⟩
        exact (sourceRootAppendEquiv n).injective he ▸ hw
    rw [he, hU]
    change sourceRootAppendEquiv n (integerEuclideanCast (n+1) (sourceRootAppend (encode z) m)) ∈ _ ↔ _
    rw [sourceRootAppendEquiv_cast, sourceRootAffineLattice_mem]
    change integerEuclideanCast n (encode z) - (m : ℝ) • embedding reference ∈ V.map embedding ↔
      j z - m • reference ∈ V
    rw [← hencode, ← map_smul, ← map_sub, Int.cast_smul_eq_zsmul]
    exact ⟨fun ⟨x,hx,hx'⟩ => (hinj hx') ▸ hx, fun hx => ⟨_, hx, rfl⟩⟩
  let g := (f.codRestrict (U.restrictScalars ℤ) (fun z => (hmem z.1.1 z.1.2).mpr z.property)).codRestrict
    (witnessIntegerLattice U) (fun z => (mem_integerEuclideanLattice _).mpr ⟨_,rfl⟩)
  have hb : Function.Bijective g := by
    constructor
    · intro a b he
      apply Subtype.ext
      apply sourceRootAppendLinear_injective encode hencodeInj
      apply integerEuclideanCast_injective (n+1)
      exact congrArg (fun y : witnessIntegerLattice U => ((y : U) :
        EuclideanSpace ℝ (Fin (n+1)))) he
    · intro w
      obtain ⟨z, hz⟩ := (mem_integerEuclideanLattice _).mp w.property
      let u := Fin.init z
      let m := z (Fin.last n)
      have hvec : sourceRootAppend u m = z := Fin.snoc_init_self z
      have hc : ((w : U) : EuclideanSpace ℝ (Fin (n+1))) =
          integerEuclideanCast (n+1) (sourceRootAppend u m) := by
        rw [hvec, integerEuclideanCast_apply]
        exact hz
      have hw : ((w : U) : EuclideanSpace ℝ (Fin (n+1))) ∈ U := (w : U).property
      have h := Submodule.mem_map_of_mem (f := (sourceRootAppendEquiv n).toLinearMap) hw
      rw [hU, hc] at h
      change sourceRootAppendEquiv n (integerEuclideanCast (n+1) (sourceRootAppend u m)) ∈ _ at h
      rw [sourceRootAppendEquiv_cast] at h
      change integerEuclideanCast n u - (m : ℝ) • embedding reference ∈ V.map embedding at h
      obtain ⟨b, _, hb⟩ := Submodule.mem_map.mp h
      have hu : integerEuclideanCast n u ∈ embedding.range := by
        refine ⟨b + (m : ℝ) • reference, ?_⟩
        rw [map_add, map_smul, hb, sub_add_cancel]
      obtain ⟨a, ha⟩ := hcomplete u hu
      have hav : integerEuclideanCast (n+1) (sourceRootAppend (encode a) m) ∈ U := by
        rw [ha, ← hc]
        exact hw
      refine ⟨⟨(a,m), (hmem a m).mp hav⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change integerEuclideanCast (n+1) (sourceRootAppend (encode a) m) = _
      rw [ha, hc]
  exact ⟨LinearEquiv.ofBijective g hb, fun z => rfl⟩


theorem sourceRoot_intrinsic_augmented_witness_basis {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (S : Set ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)))
    (a : (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W))
    {m : ℤ} (hm : m ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, ∀ k, |(sourceRootFlatCoordinates i W z k : ℝ)| ≤ H)
    (ha : ∀ k, |(sourceRootFlatCoordinates i W a k : ℝ)| ≤ H) (hmHeight : |(m : ℝ)| ≤ H) :
    let j := sourceRootSignedLift i W
    let V := Submodule.span ℝ (j '' S)
    let L := sourceRootAffineLattice V j ((m : ℝ)⁻¹ • j a)
    ∃ k ≤ r + r + 1, ∃ basis : Module.Basis (Fin k) ℤ L,
      ∀ s b, |(sourceRootAppendLinear (sourceRootFlatCoordinates i W) (basis s : _ × ℤ) b : ℝ)| ≤
        (witnessLatticeBasisBound (r + r + 1) H : ℝ) := by
  dsimp only
  let j := sourceRootSignedLift i W
  let encode := sourceRootFlatCoordinates i W
  let V := Submodule.span ℝ (j '' S)
  let L := sourceRootAffineLattice V j ((m : ℝ)⁻¹ • j a)
  let f := (sourceRootFlatEmbedding W).toLinearMap
  let U := integerWitnessSpace
    ((fun z => sourceRootAppend z (0 : ℤ)) '' (encode '' S) ∪ {sourceRootAppend (encode a) m})
  have hV : V.map f = integerWitnessSpace (encode '' S) := by
    unfold V integerWitnessSpace
    rw [Submodule.map_span, Set.image_image, Set.image_image]
    have hF : (fun x => f (j x)) = (fun x => integerEuclideanCast (r+r) (encode x)) :=
      funext (sourceRoot_flat_cast_compatible i W)
    rw [hF]
  have hE : f ((m : ℝ)⁻¹ • j a) = (m : ℝ)⁻¹ • integerEuclideanCast (r+r) (encode a) := by
    rw [map_smul]
    exact congrArg (fun x : EuclideanSpace ℝ (Fin (r+r)) => (m : ℝ)⁻¹ • x)
      (sourceRoot_flat_cast_compatible i W a)
  have hWitness : ∀ z ∈ encode '' S, ∀ k, |(z k : ℝ)| ≤ H := by
    rintro _ ⟨z,hz,rfl⟩
    exact hS z hz
  obtain ⟨hUf,k,hk,basis,_,hb⟩ := sourceRoot_augmented_witness_height (encode '' S)
    (encode a) hm hH hWitness ha hmHeight
  have hU : U.map (sourceRootAppendEquiv (r+r)).toLinearMap =
      sourceRootRealAffineSpace (V.map f) (f ((m : ℝ)⁻¹ • j a)) := by
    rw [hV, hE]
    exact hUf
  obtain ⟨e, he⟩ := sourceRoot_saturated_augmented_equiv V j ((m : ℝ)⁻¹ • j a)
    f (sourceRootFlatEmbedding W).injective encode (sourceRootFlatCoordinates_injective i W)
    (sourceRoot_flat_cast_compatible i W) (sourceRoot_flat_coordinates_complete i W) U hU
  refine ⟨k,hk,basis.map e.symm,?_⟩
  intro s b
  have hs := he (e.symm (basis s))
  rw [e.apply_symm_apply] at hs
  have hs' := congrArg (fun x : EuclideanSpace ℝ (Fin (r+r+1)) => x b) hs
  change (((basis s : U) : EuclideanSpace ℝ (Fin (r+r+1))) b) =
    (sourceRootAppendLinear encode (e.symm (basis s) : L) b : ℝ) at hs'
  change |(sourceRootAppendLinear encode (e.symm (basis s) : L) b : ℝ)| ≤ _
  exact (congrArg abs hs'.symm).trans_le (hb s b)

end
end Erdos269Proof

end

/- Inlined local module SourceRootNativeWitnessHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The actual root body bounds all signed integral witness coordinates. -/
namespace Erdos269Proof


theorem sourceRoot_body_flat_witness_height {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (period : Fin r → ℝ)
    (time : W →ₗ[ℝ] ℝ) (direction : W)
    (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (radius : SourceRootLiftRow r → ℝ) {H : ℝ}
    (hOrd : ∀ j, radius (.ordinary j) ≤ H)
    (hPure : ∀ j, radius .time * ‖direction‖ + radius (.phase j) ≤ H) :
    ∀ z ∈ sourceRootWitnesses (sourceRootSignedLift i W)
      (sourceRootBody (sourceRootLiftRow W period time direction ownTime) radius),
      ∀ k, |(sourceRootFlatCoordinates i W z k : ℝ)| ≤ H := by
  rintro ⟨⟨z,n⟩,x⟩ hx k
  change sourceRootSignedLift i W ((z,n),x) ∈
    sourceRootBody (sourceRootLiftRow W period time direction ownTime) radius at hx
  rw [sourceRootSignedLift_apply] at hx
  obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)).surjective k
  cases k with
  | inl k =>
    rw [sourceRootFlatCoordinates_inl]
    exact (hx (.ordinary k)).trans (hOrd k)
  | inr k =>
    rw [sourceRootFlatCoordinates_inr, SourceRootOwnReal.integerOwn_cast]
    let y : W := x
    let w : W := y - time y • direction
    have hTime : |time y| ≤ radius .time := hx .time
    have hPhase : |(w : EuclideanSpace ℝ (Fin r)) k| ≤ radius (.phase k) := hx (.phase k)
    have hDir : |(direction : EuclideanSpace ℝ (Fin r)) k| ≤ ‖direction‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (direction : EuclideanSpace ℝ (Fin r)) k
    have he : y = time y • direction + w := by dsimp [w]; abel
    have he' : (y : EuclideanSpace ℝ (Fin r)) k =
        time y * (direction : EuclideanSpace ℝ (Fin r)) k + (w : EuclideanSpace ℝ (Fin r)) k :=
      congrArg (fun v : W => (v : EuclideanSpace ℝ (Fin r)) k) he
    change |(y : EuclideanSpace ℝ (Fin r)) k| ≤ H
    rw [he']
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact (add_le_add (mul_le_mul hTime hDir (abs_nonneg _) ((abs_nonneg _).trans hTime))
      hPhase).trans (hPure k)

end Erdos269Proof

end

/- Inlined local module MainFilterInitialFundedCertificate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Actual early return rows instantiate the common funded density theorem. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section
namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)

theorem initialOccupied_fixed (bases : Finset (witnessIntegerLattice W)) (h m : ℤ) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    G.initialOccupied i a bases h m =
      sourceRootFixedLabelOccupied bases (SourceRootOwnReal.integerOwn i W)
        (fun j : MainComplement (Fin r) i => mainRowPeriods (fun k => (p k : ℕ)) j)
        a.2.1.box (mainRowPeriods (fun k => (p k : ℕ)) i)
        (mainRowPeriods (fun k => (p k : ℕ)) i * G.initialTermLogOffset i a)
        (G.returns i a.2.1).source ((G.returns i a.2.1).clock i) h m := rfl



theorem initial_funded_dense_data [IsZLattice ℝ (witnessIntegerLattice W)]
    (hr : 2 ≤ r) {c κ : ℝ} (hc : 0 < c)
    (hsep : PrimeLogSeparation (fun j => (p j : ℕ)) c κ)
    (early : ¬mainRowTerminal (mainFundedChartBand a.2.1))
    (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht)
    (bases : Finset (witnessIntegerLattice W)) (htube : tube.bases ⊆ bases)
    (labels : Finset (ℤ × ℤ)) {label : ℤ × ℤ} (hl : label ∈ labels)
    {envelope loss freeCap timeCap phaseCap relativeCap R Λ err Hmax : ℝ}
    (hEnvelope : 1 ≤ envelope) (hLoss : 0 < loss)
    (hFreeNonneg : 0 ≤ freeCap) (hTimeNonneg : 0 ≤ timeCap) (hPhasePos : 0 < phaseCap)
    (hRelativeNonneg : 0 ≤ relativeCap) (hR : 0 ≤ R) (hΛ : 0 ≤ Λ) (hErr : 0 ≤ err)
    (hdir : ‖direction‖ ≤ R)
    (hlabels : ∀ l ∈ labels, 0 < l.2 ∧ (l.2 : ℝ) ≤ envelope)
    (hdense : tube.nominalPopulation / loss ≤ (G.initialOccupied i a tube.bases label.1 label.2).card)
    (hmesh : tube.ε * (2 + (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) : ℝ) * tube.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) * loss < 1)
    {k : ℕ} (hk : 0 < k) (hkScale : 4 * (envelope^2 + 2 * envelope * freeCap + 2) ≤ k) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let own := SourceRootOwnReal.integerOwn i W
    let s := a.2.1
    let δ := (r+1 : ℝ) * (2 * envelope * phaseCap)
    let Broad := 2 * envelope * relativeCap
    let Height := R * Broad + δ
    let Gap := 2 * envelope * timeCap * err + 2 * Λ * δ
    let O := (k : ℝ)^r * (mainFundedThreshold Y ν + 1)
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    (∀ j, |period j| ≤ Λ) →
    (∀ j l, |period j * (direction : EuclideanSpace ℝ (Fin r)) j -
      period l * (direction : EuclideanSpace ℝ (Fin r)) l| ≤ err) →
    (∀ x ∈ bases, |t (x : W)| ≤ timeCap ∧
      ∀ j, |(((x : W) - t (x : W) • direction : W) : EuclideanSpace ℝ (Fin r)) j| ≤ phaseCap) →
    (∀ x ∈ bases, ∀ l ∈ labels, |t (x : W) - period i * ((own x + l.1 : ℤ) : ℝ)| ≤ relativeCap) →
    (∀ x ∈ bases, ∀ l ∈ labels, ∀ z ∈ G.initialTermCrossing i a l.2 (own x + l.1),
      ∀ j, sourceRootCappedAxis s j = none →
        |(mainSignedOrdinaryLift i z (own x + l.1) j : ℝ)| ≤
          freeCap * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)) →
    δ ≤ 1 →
    (∀ n : ℕ, n ≤ 2*r →
      let Pack := (2+n : ℝ)^n
      Pack * O * ((2 * Broad + 2 * δ) * (4 * R + 4)^n * δ) < tube.nominalPopulation / loss ∧
      (∀ H g : ℝ, 0 < H → c / H^κ ≤ g →
        H ≤ (Pack * O) * (2 * Height) / (tube.nominalPopulation / loss) →
        g ≤ (Pack * O) * (2 * Gap) / (tube.nominalPopulation / loss) → False)) →
    (∀ j, (envelope^2 + 2*envelope*freeCap + 2) *
      mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) ≤ Hmax) →
    2*envelope*timeCap*‖direction‖ + 2*envelope*phaseCap ≤ Hmax →
    ∃ data : G.InitialDenseData i a bases labels loss, InitialDenseData.witnessBound G i a data Hmax := by
  dsimp only
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let period := mainRowPeriods (fun j => (p j : ℕ))
  let own := SourceRootOwnReal.integerOwn i W
  let s := a.2.1
  let step := G.returns i s
  let θ := period i * G.initialTermLogOffset i a
  let origin := sourceRootCrossingCenter period s step θ
  let scaled := sourceRootCrossingScaledRadius s step.width
  let physical := sourceRootCrossingPhysicalRadius s freeCap timeCap phaseCap relativeCap
  let protectedRadius := sourceRootProtectedRadius i s step.width
  let radius : SourceRootLiftRow r → ℝ := fun l =>
    2*envelope^2*scaled l + 2*envelope*physical l + protectedRadius l
  let row := sourceRootLiftRow W period t.toLinearMap direction (SourceRootOwnReal.ordinaryTime i (period i))
  let V := sourceRootSpan (sourceRootSignedLift i W) (sourceRootBody row radius)
  intro hπ hDirection hTube hRel hFree hδ₁ hMargins hBodyOrd hBodyPure
  have hret := (G.returns_valid i s).1
  have hquantile := (G.returns_valid i s).2.2.1 early
  obtain ⟨hScaled,hPhysical,hCoord,hResidual,hTimeEq,hPhaseEq,hRelativeEq⟩ :=
    sourceRoot_actual_enclosure_radii i s hA hY hquantile.1.le hFreeNonneg hTimeNonneg hPhasePos.le
      hRelativeNonneg hEnvelope
  have hdim : Module.finrank ℝ V ≤ 2*r := by
    have hW : Module.finrank ℝ W ≤ r := by
      simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le W
    have h := Submodule.finrank_le V
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin r) × W)).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin] at h
    omega
  have hNum := hMargins _ hdim
  have hRelativeExact : radius .relative = 2*envelope*relativeCap := hRelativeEq
  have hTimeExact : radius .time = 2*envelope*timeCap := hTimeEq
  have hPhaseExact (j : Fin r) : radius (.phase j) = 2*envelope*phaseCap := hPhaseEq j
  have hEnvelope0 := zero_lt_one.trans_le hEnvelope
  have hδ : 0 < 2*envelope*phaseCap := by positivity
  have hdilation : 0 < envelope^2+2*envelope*freeCap+2 := by positivity
  have hH : 0≤ R*(2*envelope*relativeCap)+(r+1:ℝ)*(2*envelope*phaseCap) := by positivity
  have hg : 0≤ 2*envelope*timeCap*err+2*Λ*((r+1:ℝ)*(2*envelope*phaseCap)) := by positivity
  obtain ⟨hOrd,hD,hDcap,hHoriz,anchor,ha,z₀,hz₀,hInclude⟩ :=
    sourceRoot_funded_fixed_slice hr (fun j => (p j:ℕ)) hc hsep i W t direction ht tube bases htube
      s hA hY hquantile θ step.source (step.clock i) labels hl origin scaled physical hScaled hPhysical
      hEnvelope hLoss hlabels hdilation hk hkScale hδ hR hH hg hdir hπ hDirection hmesh
      (fun l hl x hx z hz => sourceRoot_actual_enclosure_rows W period ref i s step hret t.toLinearMap
        direction θ l.2 (own x+l.1) (hlabels l hl).1.le x z hz (hFree x hx l hl z hz)
        (hTube x hx).1 (hTube x hx).2 (hRel x hx l hl))
      (by simpa only [initialOccupied_fixed, mainRowPeriods, s, θ, step, period] using hdense) hCoord hResidual
      (fun j => (hPhaseEq j).le) hδ₁ (by rw [hRelativeEq]) (by rw [hTimeEq])
      (by
        change (2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V *
          ((k : ℝ)^r * (mainFundedThreshold Y ν + 1)) *
          ((2*radius .relative + 2*((r+1 : ℝ)*(2*envelope*phaseCap))) *
            (4*R+4)^Module.finrank ℝ V * ((r+1 : ℝ)*(2*envelope*phaseCap))) < _
        rw [hRelativeExact]
        exact hNum.1) (by exact hNum.2)
  have ha' := ((mem_sourceRootFixedLabelOccupied.mp ha).1)
  refine ⟨⟨V,sourceRootWitnesses (sourceRootSignedLift i W) (sourceRootBody row radius),rfl,
    hOrd,hHoriz,sourceRootFixedWitness own label.1 anchor z₀,label.2,
    (hlabels label hl).1,⟨anchor,htube ha',label,hl,z₀,hz₀,rfl,rfl⟩,hD,hDcap,
    (fun x hx l hl z hz => hInclude l hl x hx z hz)⟩,?_⟩
  exact sourceRoot_body_flat_witness_height i W period t.toLinearMap direction
    (SourceRootOwnReal.ordinaryTime i (period i)) radius (fun j => (hCoord j).trans (hBodyOrd j))
    (fun j => by rw [hTimeExact, hPhaseExact j]; exact hBodyPure)

end MainPrimeOrientedRoster
end
end Erdos269Proof



end

/- Inlined local module MainFilterInitialCertifiedRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Initial classification data for each occurrence of the signed main roster. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section
namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht))
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    (loss : ℝ) (M U : ℤ) (cap : Finset ℤ)

def InitialChoiceCertified [IsZLattice ℝ (witnessIntegerLattice W)] (i : Fin r)
    (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)
    (choice : G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a) : Prop :=
  match choice with
  | .originalTerminal _ => True
  | .sparse _ => ∀ tube ∈ allowed, ∀ l ∈ labels,
      ((G.initialOccupied i a tube.bases l.1 l.2).card : ℝ) ≤ tube.nominalPopulation / loss
  | .ratio _ => G.InitialDenseFiber i a bases labels cap ∧ G.InitialRatio i a bases labels M U
  | .retained _ root => G.InitialDenseFiber i a bases labels cap ∧
      (root.data.period : ℝ) ≤ InitialIndexBound (W := W) loss * (4 * M * U) ∧
      root.raw.gates.length = 2 + 4 * (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
        Fintype.card (MainComplement (Fin r) i)) ∧
      ∃ R : G.InitialDenseData i a bases labels loss,
        root.data.integrality = [InitialDenseData.rangeMask G i a R] ∧
        InitialDenseData.verticalPeriod G i a R root.data.period



theorem exists_initial_source_choices [IsZLattice ℝ (witnessIntegerLattice W)]
    (hP : ∀ q ∈ P, q.Prime) {B MaxM : ℤ} (hM : 0 < M) (hU : 0 < U) (hB : 0 ≤ B)
    (hLabels : ∀ l ∈ labels, 0 < l.2 ∧ l.2 ≤ MaxM) (hCap : 0 < cap.card)
    (hBox : ∀ i a, ¬mainRowTerminal (mainFundedChartBand a.2.1) →
      ∀ x ∈ bases, ∀ l ∈ labels, ∀ z ∈
        G.initialTermCrossing i a l.2 (SourceRootOwnReal.integerOwn i W x + l.1),
        (∀ k, |z k| ≤ B * l.2) ∧
        ∀ k, mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) k ∈ cap)
    (hDense : ∀ i a, ¬mainRowTerminal (mainFundedChartBand a.2.1) → ∀ tube ∈ allowed, ∀ l ∈ labels,
      tube.nominalPopulation / loss ≤ (G.initialOccupied i a tube.bases l.1 l.2).card →
        Nonempty (G.InitialDenseData i a bases labels loss)) :
    ∃ choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a,
      ∀ i a, G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a (choices i a) := by
  classical
  have each (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) :
      ∃ choice, G.InitialChoiceCertified t direction ht allowed bases labels loss M U cap i a choice := by
    by_cases hEarly : mainRowTerminal (mainFundedChartBand a.2.1)
    · exact ⟨.originalTerminal hEarly, trivial⟩
    rcases G.initial_root_classification i a hP t direction ht allowed bases labels loss hM hU hB
      hLabels cap hCap (hBox i a hEarly) (fun _ => True)
      (fun tube hT l hl hd => let ⟨R⟩ := hDense i a hEarly tube hT l hl hd; ⟨R,trivial⟩)
      with sparse | ⟨fiber, ratio | retained⟩
    · exact ⟨.sparse hEarly, sparse⟩
    · exact ⟨.ratio hEarly, fiber, ratio⟩
    · obtain ⟨root,hPeriod,hGates,R,hMask,hVert,_⟩ := retained
      exact ⟨.retained hEarly root, fiber, hPeriod, hGates, R, hMask, hVert⟩
  choose choices hChoices using each
  exact ⟨choices, hChoices⟩

end MainPrimeOrientedRoster
end
end Erdos269Proof



end

/- Inlined local module MainFilterInitialReachedLabels. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Train the retained roster on the wide domain and substitute the genuine count at a reached label. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (domain : SourceStageDomain (witnessIntegerLattice W))
    (choices : ∀ i a, G.InitialChoice domain i a)

def initialSourceTrainingState (outer : Set (witnessIntegerLattice W)) :
    SourceStageAdaptiveState (Fin r) (witnessIntegerLattice W) :=
  ⟨G.initialSourceRoster domain choices, outer, fun _ _ => True, fun _ _ => True⟩

theorem initialSourceTrainingState_continued (outer : Set (witnessIntegerLattice W))
    (i : Fin r) (w : ℤ) (k : ℕ) (raw : SourceStageRawChart (witnessIntegerLattice W) k)
    (hm : (w, .continued k raw) ∈ (G.initialSourceTrainingState domain choices outer).roster i) :
    1 < k ∧ k ≤ r - Module.finrank ℝ W - 1 ∧
      ∃ data : SourceStageContinuedData raw (fun x : witnessIntegerLattice W => (x : W)), data.frozen = [] :=
  G.initialSourceState_continued domain choices outer i w k raw hm

/-- The omitted terms need to vanish at this one label. The remaining drift depends only on the scale. -/
theorem initialSourceTrainingState_exact_at_label (hP : ∀ q ∈ P, q.Prime) (hA : 0 ≤ A) (hY : 0 < Y)
    (outer : Set (witnessIntegerLattice W)) (i : Fin r) (x : witnessIntegerLattice W) (h m : ℤ)
    (hm : 0 < m) (hx : domain x h m)
    (hsurvive : ∀ a ∈ G.initialTerms i, (choices i a).survives x h m) :
    let n := SourceRootOwnReal.integerOwn i W x + h
    let period := mainRowPeriods (fun j => (p j : ℕ))
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    (∀ a ∈ G.initialTerms i, mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j)
      (period i) bands (mainFundedBandCap A Y γ ε bands) ((G.returns i a.2.1).clock i) m
      (n + m * G.initialTermLogOffset i a)) →
    (∀ a ∈ G.initialTerms i, mainRowTerminal a.2.1.band →
      (m : ℝ) * (4 * Y ^ (-b)) / period (G.literalArcFree i a.2.1) < 1) →
    mainRosterOperator (fun e => e i) m G.physical.word
      (forcingSmoothOwnCount (P.erase (p i : ℕ)) (p i : ℕ)) n =
      recursiveSourceRosterCount ((G.initialSourceTrainingState domain choices outer).roster i) x h m +
        G.initialSourceDrift i m := by
  intro n period hCut hSmall
  rw [G.reflected_exact i m hm n, forcing_main_roster_at_actual_labels, ← List.sum_map_mul_left]
  let term (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) :=
    (-1 : ℤ) ^ G.physical.reversed.length *
      (a.1 * mainPrimeRowError (fun j => (p j : ℕ)) G.returns i a.2.1 m
        (n - m * G.literalReflection i + m * a.2.2))
  let entry a := (choices i a).entry
  let drift (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i) :=
    (-1 : ℤ) ^ G.physical.reversed.length * a.1 * G.initialRowDrift i a.2.1 m
  let evaluate (t : ℤ × RecursiveSourceChart (witnessIntegerLattice W)) := t.1 * t.2.count x h m
  change ((G.initialTerms i).map term).sum =
    (((G.initialTerms i).filterMap entry).map evaluate).sum + ((G.initialTerms i).map drift).sum
  have hterm (a) (ha : a ∈ G.initialTerms i) :
      term a = ((entry a).map evaluate).getD 0 + drift a := by
    have hentry := (choices i a).entry_exact x h m hx (hsurvive a ha)
    change ((entry a).map evaluate).getD 0 = _ at hentry
    unfold term drift
    rw [show n - m * G.literalReflection i + m * a.2.2 = n + m * G.initialTermLogOffset i a by
      unfold initialTermLogOffset
      ring, G.initialTermError_exact hP hA hY i a m n hm.le (hCut a ha) (hSmall a ha), hentry]
    ring
  have sum_terms (lst : List (InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i))
      (correct : ∀ a ∈ lst, term a = ((entry a).map evaluate).getD 0 + drift a) :
      (lst.map term).sum = ((lst.filterMap entry).map evaluate).sum + (lst.map drift).sum := by
    induction lst with
    | nil => simp
    | cons a rest ih =>
      have ha := correct a List.mem_cons_self
      have hrest := ih (fun t ht => correct t (List.mem_cons_of_mem a ht))
      cases he : entry a with
      | none =>
        simp only [he, Option.map_none, Option.getD_none, zero_add] at ha
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons, he, ha, hrest]
        ring
      | some retained =>
        simp only [he, Option.map_some, Option.getD_some] at ha
        simp only [List.map_cons, List.sum_cons, List.filterMap_cons, he, ha, hrest]
        ring
  exact sum_terms _ hterm

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module MainFilterAnnotatedInitial. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The actual retained initial entries supply the root registry and the annotated roster. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

open scoped BigOperators Classical

noncomputable section

private theorem initialRootGateCount_transport {r : ℕ} (i : Fin r)
    {len : ℕ} {s t : Fintype (MainComplement (Fin r) i)}
    (h : len = 2 + 4 * @Fintype.card _ s) : len = 2 + 4 * @Fintype.card _ t := by
  rw [h, @Fintype.card_congr _ _ s t (Equiv.refl _)]

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} [IsZLattice ℝ (witnessIntegerLattice W)]
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
  (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
  (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
  (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
  (loss : ℝ) (M U : ℤ) (cap : Finset ℤ)
  (choices : ∀ i a, G.InitialChoice (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) i a)


theorem exists_annotatedInitial_of_replacement
    (hChoices : ∀ i a, a ∈ G.initialTerms i →
      G.InitialChoiceCertified time direction hdir family bases labels loss M U cap i a (choices i a))
    {pExp timeRadius phaseRadius exponent periodCap : ℝ}
    (hRank : Module.finrank ℝ W ≤ r) (hLoss : 0 < loss) (hDensity : loss ≤ Y ^ pExp)
    (hTime : 0 < timeRadius) (hPhase : 0 < phaseRadius) (hExp : 0 ≤ exponent)
    (hPeriodCap : InitialIndexBound (W := W) loss * (4 * M * U) ≤ periodCap)
    (arithmetic : SourceStageLiveArithmetic W)
    (replace : ∀ i a, a ∈ G.initialTerms i →
      ∀ (early : ¬mainRowTerminal (mainFundedChartBand a.2.1))
        (root : SourceRootRetainedChart (sourceStageLatticePoint W)
          (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (G.initialCount i a) (r - Module.finrank ℝ W - 1)),
      choices i a = .retained early root → 1 < root.rank →
      ∃ child : SourceStageRawChart (witnessIntegerLattice W) root.rank,
        ∃ cert : SourceStageContinuedData child (sourceStageLatticePoint W),
        Nonempty (SourceStageCapAxes child cert.low cert.high) ∧
        arithmetic root.rank child cert
          (sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius)
          (Y ^ exponent) ∧
        child.gates.length = root.raw.gates.length + 2 * root.rank ∧
        cert.period = root.data.period ∧ cert.integrality = root.data.integrality ∧ cert.frozen = [] ∧
        ∀ x ∈ bases, ∀ l ∈ labels, child.count x l.1 l.2 = G.initialCount i a x l.1 l.2) :
    let domain : SourceStageDomain (witnessIntegerLattice W) := fun x h m => x ∈ bases ∧ (h,m) ∈ labels
    let outer := sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius
    let initial := G.initialSourceTrainingState domain choices outer
    let Cdensity : ℝ := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
    ∃ root : G.InitialRootProfileIndex domain choices → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
      Fintype.card (G.InitialRootProfileIndex domain choices) ≤ sourceForcingRootCap r bands ∧
      (∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i))) ∧
      (∀ i, (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ Cdensity * Y ^ pExp) ∧
      ∃ start : SourceStageAnnotatedState W time direction hdir Y root arithmetic,
        start.state.outer = outer ∧ start.state.guard = initial.guard ∧ start.state.allGuards = initial.allGuards ∧
        start.timeRadius = timeRadius ∧ start.phaseRadius = phaseRadius ∧ start.exponent = exponent ∧
        start.density = loss ∧ start.periodCap = periodCap ∧ start.family = family ∧
        start.budget = SourceForcingPrefixCapacity.root r bands ∧ start.saved = ∅ ∧ start.processed = 0 ∧
        (∀ row, (start.state.roster row).length = (initial.roster row).length) ∧
        (∀ row c k (chart : SourceStageRawChart (witnessIntegerLattice W) k),
          (c, .continued k chart) ∈ start.state.roster row → k ≤ r - Module.finrank ℝ W - 1) ∧
        (∀ row t, t ∈ start.state.roster row → ¬t.2.IsDeferred) ∧
        ∀ row x h m, domain x h m →
          recursiveSourceRosterCount (initial.roster row) x h m =
            recursiveSourceRosterCount (start.state.roster row) x h m := by
  classical
  dsimp only
  let domain : SourceStageDomain (witnessIntegerLattice W) := fun x h m => x ∈ bases ∧ (h,m) ∈ labels
  let outer := sourceStageTubeOuter (witnessIntegerLattice W) time direction hdir timeRadius phaseRadius
  let initial := G.initialSourceTrainingState domain choices outer
  let Cdensity : ℝ := (2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r
  let budget := SourceForcingPrefixCapacity.root r bands
  let rankBound := r - Module.finrank ℝ W - 1
  obtain ⟨root, hFinite, hIndex, hRegistry⟩ :=
    G.exists_initialRootProfileRegistry_withFrozen domain choices (Cdensity := Cdensity) (density := Y ^ pExp) (by
      intro i a ha
      have h := hChoices i a ha
      cases he : choices i a with
      | sparse | ratio | originalTerminal => trivial
      | retained early chart =>
        rw [he] at h
        obtain ⟨_, _, hGates, R, hMask, _⟩ := h
        apply R.retained_profile_evidence G chart hMask _ hRank hLoss.le hDensity
        exact initialRootGateCount_transport i hGates)
  have hCard := G.initialRootProfileIndex_card domain choices
  have hSize : (sourceStageJointTerminalRoster initial.roster).length ≤ budget.occurrences := by
    rw [sourceStageJointTerminalRoster_length]
    rw [Fintype.card_sigma] at hCard
    change (∑ row, (G.initialSourceRoster domain choices row).length) ≤ sourceForcingRootCap r bands
    simpa only [Fintype.card_fin] using hCard
  refine ⟨root, hCard, hFinite, hIndex, ?_⟩
  apply exists_sourceStage_rechart_annotated_initial root arithmetic initial domain
    timeRadius phaseRadius exponent loss periodCap hTime hPhase hExp hLoss family budget rfl hSize rankBound
  intro i term hm
  have hOrig := hRegistry i term hm
  obtain ⟨a, ha, hEntry⟩ := List.mem_filterMap.mp hm
  cases hc : choices i a with
  | sparse | ratio | originalTerminal => simp [InitialChoice.entry, hc] at hEntry
  | retained early chart =>
    have hPair : some ((-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a, chart.recursive) =
        some term := by simpa only [hc, InitialChoice.entry] using hEntry
    have hEq : chart.recursive = term.2 := congrArg Prod.snd (Option.some.inj hPair)
    by_cases hsmall : chart.rank ≤ 1
    · have hTerm : term.2 = .terminal chart.rank hsmall (fun _ _ => chart.terminalChart) := by
        simpa only [SourceRootRetainedChart.recursive, dite_eq_left hsmall] using hEq.symm
      refine ⟨term.2, ?_, ?_, ?_, fun _ _ _ _ => rfl⟩
      · rw [hTerm]
        rw [hTerm] at hOrig
        exact ⟨hOrig.1, (hOrig.2 0 0).trans (by
          change 4 * r + 2 ≤ 6 * r + 2 + 0
          omega)⟩
      · rw [hTerm]
        trivial
      · rw [hTerm]
        exact not_false
    · have hTerm : term.2 = .continued chart.rank chart.raw := by
        simpa only [SourceRootRetainedChart.recursive, dite_eq_right hsmall] using hEq.symm
      have hCert := hChoices i a ha
      rw [hc] at hCert
      obtain ⟨_, hPeriod, hRaw, _, _, _⟩ := hCert
      rw [hTerm] at hOrig
      obtain ⟨old, hFrozen, hOldMask⟩ := hOrig.1
      have hRawMask : chart.raw.masks = chart.data.integrality := by
        simpa only [sourceStageSeparateMasks, chart.frozen_empty, List.map_nil, List.append_nil] using chart.data.masks
      have hMaskOld : chart.raw.masks = old.integrality := by
        simpa only [sourceStageSeparateMasks, hFrozen, List.map_nil, List.append_nil] using old.masks
      obtain ⟨child, cert, ⟨axes⟩, harith, hLen, hPer, hInt, hFreeze, hCount⟩ :=
        replace i a ha early chart hc (lt_of_not_ge hsmall)
      have hRank' : chart.rank ≤ r := chart.rank_le.trans (by omega)
      have hRow : chart.raw.gates.length ≤ 4 * r := by
        apply SourceRootRetainedChart.raw_length_le_of_root_rows (point := sourceStageLatticePoint W) chart i
        exact initialRootGateCount_transport i hRaw
      have hLive : Nonempty (SourceStageCarriedLiveData root arithmetic child outer (Y ^ exponent) periodCap budget ∅) :=
        ⟨{
          data := cert
          axes := axes
          coefficients := harith
          rank_pos := zero_lt_one.trans (lt_of_not_ge hsmall)
          rank_bound := hRank'
          row_bound := by
            rw [hLen]
            change chart.raw.gates.length + 2 * chart.rank ≤ 6 * r + 2
            omega
          frozen_bound := by rw [hFreeze]; exact Nat.zero_le _
          period_bound := by rw [hPer]; exact hPeriod.trans hPeriodCap
          integrality := by
            rw [hInt, ← hRawMask, hMaskOld]
            exact hOldMask
        }⟩
      refine ⟨.continued chart.rank child, hLive, Nat.lt_succ_of_le chart.rank_le, not_false, ?_⟩
      intro x h m hx
      rw [hTerm]
      exact (chart.exact_count x h m hx).trans (hCount x hx.1 (h,m) hx.2).symm

end

end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module SourceStageGraphArithmetic. -/
section


/-! The fitted scale slope has the full two-label Cramer denominator. -/
namespace Erdos269Proof

theorem sourceStage_scale_cramer {own scale : ℚ} {D h₁ h₂ m₁ m₂ w₁ w₂ : ℤ}
    (hD : D ≠ 0) (hminor : h₁ * m₂ - h₂ * m₁ ≠ 0)
    (hf₁ : (w₁ : ℚ) = D * ((h₁ : ℚ) * own + (m₁ : ℚ) * scale))
    (hf₂ : (w₂ : ℚ) = D * ((h₂ : ℚ) * own + (m₂ : ℚ) * scale)) :
    scale = Rat.divInt (h₁ * w₂ - h₂ * w₁) (D * (h₁ * m₂ - h₂ * m₁)) := by
  rw [Rat.divInt_eq_div]
  apply (eq_div_iff (show ((D * (h₁ * m₂ - h₂ * m₁) : ℤ) : ℚ) ≠ 0 by
    exact_mod_cast mul_ne_zero hD hminor)).mpr
  push_cast
  linear_combination (h₂ : ℚ) * hf₁ - (h₁ : ℚ) * hf₂

theorem sourceStage_fitted_scale_height {base₁ base₂ own scale : ℚ}
    {D h₁ h₂ m₁ m₂ v₁ v₂ : ℤ} (hD : 0 < D) (hminor : h₁ * m₂ - h₂ * m₁ ≠ 0)
    (hden₁ : (base₁.den : ℤ) ∣ D) (hden₂ : (base₂.den : ℤ) ∣ D)
    (hf₁ : (v₁ : ℚ) = base₁ + (h₁ : ℚ) * own + (m₁ : ℚ) * scale)
    (hf₂ : (v₂ : ℚ) = base₂ + (h₂ : ℚ) * own + (m₂ : ℚ) * scale)
    {H W : ℝ} (hH : 0 ≤ H) (hW : 0 ≤ W) (hh₁ : |(h₁ : ℝ)| ≤ H) (hh₂ : |(h₂ : ℝ)| ≤ H)
    (hv₁ : |(v₁ : ℝ) - (base₁ : ℝ)| ≤ W) (hv₂ : |(v₂ : ℝ) - (base₂ : ℝ)| ≤ W) :
    (scale.den : ℤ) ∣ D * (h₁ * m₂ - h₂ * m₁) ∧ |(scale : ℝ)| ≤ 2 * H * W := by
  obtain ⟨a₁, ha₁⟩ := rational_denominator_clears hden₁
  obtain ⟨a₂, ha₂⟩ := rational_denominator_clears hden₂
  let w₁ : ℤ := D * v₁ - a₁
  let w₂ : ℤ := D * v₂ - a₂
  let Δ : ℤ := h₁ * m₂ - h₂ * m₁
  let N : ℤ := h₁ * w₂ - h₂ * w₁
  have hw₁ : (w₁ : ℚ) = D * ((h₁ : ℚ) * own + (m₁ : ℚ) * scale) := by
    simp only [w₁, Int.cast_sub, Int.cast_mul, ← ha₁, hf₁]
    ring
  have hw₂ : (w₂ : ℚ) = D * ((h₂ : ℚ) * own + (m₂ : ℚ) * scale) := by
    simp only [w₂, Int.cast_sub, Int.cast_mul, ← ha₂, hf₂]
    ring
  have hformula : scale = Rat.divInt N (D * Δ) := sourceStage_scale_cramer hD.ne' hminor hw₁ hw₂
  refine ⟨by rw [hformula]; exact Rat.den_dvd _ _, ?_⟩
  have hDreal : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hwreal₁ : (w₁ : ℝ) = (D : ℝ) * ((v₁ : ℝ) - (base₁ : ℝ)) := by
    have hc := congrArg (fun t : ℚ => (t : ℝ)) ha₁
    simp only [Rat.cast_mul, Rat.cast_intCast] at hc
    simp only [w₁, Int.cast_sub, Int.cast_mul, ← hc, mul_sub]
  have hwreal₂ : (w₂ : ℝ) = (D : ℝ) * ((v₂ : ℝ) - (base₂ : ℝ)) := by
    have hc := congrArg (fun t : ℚ => (t : ℝ)) ha₂
    simp only [Rat.cast_mul, Rat.cast_intCast] at hc
    simp only [w₂, Int.cast_sub, Int.cast_mul, ← hc, mul_sub]
  have hwbound₁ : |(w₁ : ℝ)| ≤ D * W := by
    rw [hwreal₁, abs_mul, abs_of_pos hDreal]
    exact mul_le_mul_of_nonneg_left hv₁ hDreal.le
  have hwbound₂ : |(w₂ : ℝ)| ≤ D * W := by
    rw [hwreal₂, abs_mul, abs_of_pos hDreal]
    exact mul_le_mul_of_nonneg_left hv₂ hDreal.le
  have hnum : |(N : ℝ)| ≤ 2 * H * W * D := by
    simp only [N, Int.cast_sub, Int.cast_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    have hb₁ := mul_le_mul hh₁ hwbound₂ (abs_nonneg _) hH
    have hb₂ := mul_le_mul hh₂ hwbound₁ (abs_nonneg _) hH
    nlinarith only [hb₁, hb₂]
  have hΔ : (1 : ℝ) ≤ |(Δ : ℝ)| := by
    have hn : 1 ≤ Δ.natAbs := Int.natAbs_pos.mpr hminor
    have hc : (1 : ℝ) ≤ (Δ.natAbs : ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hc
  rw [hformula, Rat.divInt_eq_div, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_div,
    Int.cast_mul, abs_mul, abs_of_pos hDreal]
  apply (div_le_iff₀ (mul_pos hDreal (zero_lt_one.trans_le hΔ))).mpr
  exact hnum.trans (by
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hΔ)

theorem sourceStage_fitted_scale_den_bound {scale : ℚ} {D h₁ h₂ m₁ m₂ : ℤ}
    (hD : 0 < D) (hminor : h₁ * m₂ - h₂ * m₁ ≠ 0)
    (hdiv : (scale.den : ℤ) ∣ D * (h₁ * m₂ - h₂ * m₁))
    {H M : ℝ} (hH : 0 ≤ H) (hh₁ : |(h₁ : ℝ)| ≤ H) (hh₂ : |(h₂ : ℝ)| ≤ H)
    (hm₁ : |(m₁ : ℝ)| ≤ M) (hm₂ : |(m₂ : ℝ)| ≤ M) :
    (scale.den : ℝ) ≤ (D : ℝ) * (2 * H * M) := by
  have hb := Int.natAbs_le_of_dvd_ne_zero hdiv (mul_ne_zero hD.ne' hminor)
  have hb' : ((scale.den : ℤ).natAbs : ℝ) ≤ ((D * (h₁ * m₂ - h₂ * m₁) : ℤ).natAbs : ℝ) := by
    exact_mod_cast hb
  have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
  simp only [Int.natAbs_natCast, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_sub,
    abs_mul, abs_of_pos hDreal] at hb'
  refine hb'.trans (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) hDreal.le)
  have ha := mul_le_mul hh₁ hm₂ (abs_nonneg _) hH
  have hb₂ := mul_le_mul hh₂ hm₁ (abs_nonneg _) hH
  rw [abs_mul, abs_mul]
  linarith only [ha, hb₂]




end Erdos269Proof

end

/- Inlined local module SourceStageClippedArithmetic. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Arithmetic retained by the actual clipped affine fit, including its box caps. -/
namespace Erdos269Proof

open scoped BigOperators Classical

inductive SourceStageArithmeticGate (X P : Type*) (k : ℕ)
  | rational (data : SourceStageRationalLogData X Unit k)
  | logarithmic (data : SourceStageRationalLogData X P k)

namespace SourceStageArithmeticGate

noncomputable def gate {X P : Type*} [Fintype P] {k : ℕ} (logs : P → ℝ) :
    SourceStageArithmeticGate X P k → SourceStageGate X k
  | .rational data => data.gate (fun _ => 1)
  | .logarithmic data => data.gate logs

noncomputable def pullback {X P : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) :
    SourceStageArithmeticGate X P k → SourceStageArithmeticGate X P fit.rank
  | .rational data => .rational (data.pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale)
  | .logarithmic data =>
      .logarithmic (data.pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale)

theorem gate_pullback {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (logs : P → ℝ) (a : SourceStageArithmeticGate X P k) :
    gate logs (pullback fit a) =
      (gate logs a).pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale := by
  cases a <;> exact SourceStageRationalLogData.gate_pullback _ _ _ _ _ _ _ _

def ordinaryNormal {X P : Type*} {k : ℕ} (row : P → Fin k → ℤ) :
    SourceStageArithmeticGate X P k → Prop
  | .rational _ => True
  | .logarithmic data => data.row = row ∨ data.row = -row

theorem ordinaryNormal_pullback {X P : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (a : SourceStageArithmeticGate X P k)
    (row : P → Fin k → ℤ) (ha : ordinaryNormal row a) :
    ordinaryNormal (fun p j => ∑ i, row p i * (fit.basis j : Fin k → ℤ) i) (pullback fit a) := by
  cases a with
  | rational => trivial
  | logarithmic data =>
    rcases ha with h | h
    · exact Or.inl (by simp only [SourceStageRationalLogData.pullback, h])
    · right
      funext p j
      simp only [SourceStageRationalLogData.pullback, h, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

end SourceStageArithmeticGate

def SourceStageRationalLogData.Bounded {X P : Type*} {k : ℕ}
    (data : SourceStageRationalLogData X P k) (samples : Set X) (D : ℕ) (H : ℝ) : Prop :=
  (∀ p j, |(data.row p j : ℝ)| ≤ H) ∧
    (∀ x ∈ samples, ∀ p, |(data.base x p : ℝ)| ≤ H ∧ (data.base x p).den ∣ D) ∧
    (∀ p, |(data.own p : ℝ)| ≤ H ∧ (data.own p).den ∣ D) ∧
    ∀ p, |(data.scale p : ℝ)| ≤ H ∧ (data.scale p).den ∣ D

def SourceStageArithmeticGate.Bounded {X P : Type*} {k : ℕ}
    (samples : Set X) (D : ℕ) (H : ℝ) : SourceStageArithmeticGate X P k → Prop
  | .rational data => data.Bounded samples D H
  | .logarithmic data => data.Bounded samples D H

private theorem sourceArithmetic_sum_den_dvd {J : Type*} (I : Finset J) (a : J → ℚ) {D : ℕ}
    (ha : ∀ j ∈ I, (a j).den ∣ D) : (∑ j ∈ I, a j).den ∣ D := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert j I hj ih =>
    rw [Finset.sum_insert hj]
    exact (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd
      (ha j (Finset.mem_insert_self _ _)) (ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))))

private theorem sourceArithmetic_intDot_bound {k : ℕ} (u v : Fin k → ℤ) {H : ℝ} (hH : 0 ≤ H)
    (hu : ∀ j, |(u j : ℝ)| ≤ H) (hv : ∀ j, |(v j : ℝ)| ≤ H) :
    |((∑ j, u j * v j : ℤ) : ℝ)| ≤ (k : ℝ) * H ^ 2 := by
  push_cast
  calc
    _ ≤ ∑ j, |(u j : ℝ) * (v j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin k, H ^ 2 := Finset.sum_le_sum (fun j _ => by
      rw [abs_mul, pow_two]
      exact mul_le_mul (hu j) (hv j) (abs_nonneg _) hH)
    _ = _ := by simp

private theorem sourceArithmetic_section_bound {P : Type*} {k q : ℕ}
    (row : P → Fin k → ℤ) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (a : Fin q → ℚ) {D : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hrow : ∀ p j, |(row p j : ℝ)| ≤ H) (ha : ∀ j, |(a j : ℝ)| ≤ H ∧ (a j).den ∣ D)
    (hsec : ∀ i j, |(sectionMap (Pi.basisFun ℤ (Fin q) i) j : ℝ)| ≤ H) (p : P) :
    |(sourceStageLogSection row sectionMap a p : ℝ)| ≤ (q : ℝ) * k * H ^ 3 ∧
      (sourceStageLogSection row sectionMap a p).den ∣ D := by
  let jac (j : Fin q) := ∑ i, row p i * sectionMap (Pi.basisFun ℤ (Fin q) j) i
  have hsum : sourceStageLogSection row sectionMap a p = ∑ j, a j * (jac j : ℚ) := by
    simp only [sourceStageLogSection, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, jac]
  rw [hsum]
  constructor
  · push_cast
    calc
      _ ≤ ∑ j, |(a j : ℝ) * (jac j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin q, (k : ℝ) * H ^ 3 := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        have h := mul_le_mul (ha j).1 (sourceArithmetic_intDot_bound (row p)
          (sectionMap (Pi.basisFun ℤ (Fin q) j)) hH (hrow p) (hsec j)) (abs_nonneg _) hH
        exact h.trans_eq (by ring))
      _ = _ := by simp [mul_assoc]
  · apply sourceArithmetic_sum_den_dvd
    intro j _
    exact (Rat.mul_den_dvd _ _).trans (by simpa using (ha j).2)

private theorem sourceArithmetic_pullback_bound {X P : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (data : SourceStageRationalLogData X P k)
    {samples : Set X} {D E : ℕ} {H : ℝ} (hH : 1 ≤ H) (hdata : data.Bounded samples D H)
    (hsec : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ H)
    (hker : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ H)
    (hbase : ∀ x ∈ samples, ∀ j, |(fit.base x j : ℝ)| ≤ H ∧ (fit.base x j).den ∣ E)
    (hown : ∀ j, |(fit.own j : ℝ)| ≤ H ∧ (fit.own j).den ∣ E)
    (hscale : ∀ j, |(fit.scale j : ℝ)| ≤ H ∧ (fit.scale j).den ∣ E) :
    (data.pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale).Bounded
      samples (D * E) (max ((k : ℝ) * H ^ 2) (H + (fit.q : ℝ) * k * H ^ 3)) := by
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hsubtract (a : ℚ) (v : Fin fit.q → ℚ) (p : P) (ha : |(a : ℝ)| ≤ H ∧ a.den ∣ D)
      (hv : ∀ j, |(v j : ℝ)| ≤ H ∧ (v j).den ∣ E) :
      |((a - sourceStageLogSection data.row fit.sectionMap v p : ℚ) : ℝ)| ≤
          max ((k : ℝ) * H ^ 2) (H + (fit.q : ℝ) * k * H ^ 3) ∧
        (a - sourceStageLogSection data.row fit.sectionMap v p).den ∣ D * E := by
    obtain ⟨hh, hden⟩ := sourceArithmetic_section_bound data.row fit.sectionMap v hH0 hdata.1 hv hsec p
    refine ⟨?_, (Rat.sub_den_dvd _ _).trans (Nat.mul_dvd_mul ha.2 hden)⟩
    rw [Rat.cast_sub]
    exact ((abs_sub _ _).trans (add_le_add ha.1 hh)).trans (le_max_right _ _)
  exact ⟨fun p j => (sourceArithmetic_intDot_bound (data.row p) _ hH0 (hdata.1 p) (hker j)).trans
        (le_max_left _ _),
    fun x hx p => hsubtract _ _ p (hdata.2.1 x hx p) (hbase x hx),
    fun p => hsubtract _ _ p (hdata.2.2.1 p) hown,
    fun p => hsubtract _ _ p (hdata.2.2.2 p) hscale⟩

theorem sourceStage_fit_cramer_budget {X : Type*} {k : ℕ} {chart : SourceStageRawChart X k}
    {domain : SourceStageDomain X} (fit : SourceStageAffineFit chart domain)
    (a b : SourceStageFitWitness chart domain) {D : ℕ} (hD : 0 < D)
    (hden : ∀ x j, (fit.base x j).den ∣ D)
    (hminor : a.h * b.m - b.h * a.m ≠ 0) {H M V : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hV : 0 ≤ V)
    (haH : |(a.h : ℝ)| ≤ H) (hbH : |(b.h : ℝ)| ≤ H)
    (haM : |(a.m : ℝ)| ≤ M) (hbM : |(b.m : ℝ)| ≤ M)
    (haV : ∀ j, |(fit.quotientMap a.z j : ℝ) - (fit.base a.x j : ℝ)| ≤ V)
    (hbV : ∀ j, |(fit.quotientMap b.z j : ℝ) - (fit.base b.x j : ℝ)| ≤ V) :
    let E := D * (a.h * b.m - b.h * a.m).natAbs
    0 < E ∧ (E : ℝ) ≤ (D : ℝ) * (2 * H * M) ∧ D ∣ E ∧
      (∀ j, |(fit.own j : ℝ)| ≤ 2 * M * V ∧ (fit.own j).den ∣ E) ∧
      (∀ j, |(fit.scale j : ℝ)| ≤ 2 * H * V ∧ (fit.scale j).den ∣ E) := by
  let minor := a.h * b.m - b.h * a.m
  let E := D * minor.natAbs
  have hDint : (0 : ℤ) < D := by exact_mod_cast hD
  have hpos : 0 < E := Nat.mul_pos hD (Int.natAbs_pos.mpr hminor)
  have hEq (w : SourceStageFitWitness chart domain) (j : Fin fit.q) :
      (fit.quotientMap w.z j : ℚ) = fit.base w.x j + (w.h : ℚ) * fit.own j + (w.m : ℚ) * fit.scale j := by
    have e := congrFun (fit.exactGraph w.x w.h w.m w.inDomain w.z w.inPoints w.gatesHold) j
    change (fit.quotientMap w.z j : ℚ) = (fit.base w.x + w.h • fit.own + w.m • fit.scale) j at e
    simp only [Pi.add_apply, Pi.smul_apply] at e
    simpa only [zsmul_eq_mul] using e
  have hBase (x : X) (j : Fin fit.q) : ((fit.base x j).den : ℤ) ∣ (D : ℤ) := by
    exact_mod_cast hden x j
  have hEabs : ((E : ℕ) : ℤ) = |(D : ℤ) * minor| := by
    change ((D * minor.natAbs : ℕ) : ℤ) = _
    rw [Nat.cast_mul, Int.natCast_natAbs, abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
  have hminorUpper : |(minor : ℝ)| ≤ 2 * H * M := by
    simp only [minor, Int.cast_sub, Int.cast_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith only [mul_le_mul haH hbM (abs_nonneg _) hH, mul_le_mul hbH haM (abs_nonneg _) hH]
  have hEupper : (E : ℝ) ≤ (D : ℝ) * (2 * H * M) := by
    simp only [E, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    exact mul_le_mul_of_nonneg_left hminorUpper (Nat.cast_nonneg D)
  refine ⟨hpos, hEupper, dvd_mul_right _ _, ?_, ?_⟩
  · intro j
    have hOpp : a.m * b.h - b.m * a.h = -minor := by dsimp [minor]; ring
    have hOpp0 : a.m * b.h - b.m * a.h ≠ 0 := by rw [hOpp]; exact neg_ne_zero.mpr hminor
    have ha : (fit.quotientMap a.z j : ℚ) =
        fit.base a.x j + (a.m : ℚ) * fit.scale j + (a.h : ℚ) * fit.own j := by linarith only [hEq a j]
    have hb : (fit.quotientMap b.z j : ℚ) =
        fit.base b.x j + (b.m : ℚ) * fit.scale j + (b.h : ℚ) * fit.own j := by linarith only [hEq b j]
    obtain ⟨hd, hh⟩ := sourceStage_fitted_scale_height hDint hOpp0 (hBase a.x j) (hBase b.x j)
      ha hb hM hV haM hbM (haV j) (hbV j)
    refine ⟨hh, ?_⟩
    rw [hOpp, mul_neg, dvd_neg] at hd
    have hd' := (dvd_abs _ _).mpr hd
    rw [← hEabs] at hd'
    exact_mod_cast hd'
  · intro j
    obtain ⟨hd, hh⟩ := sourceStage_fitted_scale_height hDint hminor (hBase a.x j) (hBase b.x j)
      (hEq a j) (hEq b j) hH hV haH hbH (haV j) (hbV j)
    have hd' := (dvd_abs _ _).mpr hd
    rw [← hEabs] at hd'
    exact ⟨hh, by exact_mod_cast hd'⟩

theorem sourceStage_clippedChild_arithmetic {X P : Type*} [Fintype P] {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (logs : P → ℝ)
    (saved caps : List (SourceStageArithmeticGate X P k)) (B : ℤ)
    (hchart : saved.map (SourceStageArithmeticGate.gate logs) = chart.gates)
    (row : P → Fin k → ℤ) {samples : Set X} {D E : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hsaved : ∀ a ∈ saved ++ caps, SourceStageArithmeticGate.ordinaryNormal row a ∧
      SourceStageArithmeticGate.Bounded samples D H a)
    (hsec : ∀ i j, |(fit.sectionMap (Pi.basisFun ℤ (Fin fit.q) i) j : ℝ)| ≤ H)
    (hker : ∀ i j, |((fit.basis i : Fin k → ℤ) j : ℝ)| ≤ H)
    (hbase : ∀ x ∈ samples, ∀ j, |(fit.base x j : ℝ)| ≤ H ∧ (fit.base x j).den ∣ E)
    (hown : ∀ j, |(fit.own j : ℝ)| ≤ H ∧ (fit.own j).den ∣ E)
    (hscale : ∀ j, |(fit.scale j : ℝ)| ≤ H ∧ (fit.scale j).den ∣ E) :
    let cap := caps.map (SourceStageArithmeticGate.gate logs)
    let child := (saved ++ caps).map (SourceStageArithmeticGate.pullback fit)
    let newRow (p : P) (j : Fin fit.rank) := ∑ i, row p i * (fit.basis j : Fin k → ℤ) i
    child.map (SourceStageArithmeticGate.gate logs) = (fit.clippedChild cap B).gates ∧
      ∀ a ∈ child, SourceStageArithmeticGate.ordinaryNormal newRow a ∧
        SourceStageArithmeticGate.Bounded samples (D * E)
          (max ((k : ℝ) * H ^ 2) (H + (fit.q : ℝ) * k * H ^ 3)) a := by
  dsimp only
  constructor
  · change ((saved ++ caps).map (SourceStageArithmeticGate.pullback fit)).map
      (SourceStageArithmeticGate.gate logs) =
        chart.gates.map _ ++ (caps.map (SourceStageArithmeticGate.gate logs)).map _
    rw [← hchart, List.map_append, List.map_append]
    simp only [List.map_map, Function.comp_def, SourceStageArithmeticGate.gate_pullback]
    rfl
  · intro a ha
    obtain ⟨old,hOld,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hshape,hbound⟩ := hsaved old hOld
    refine ⟨SourceStageArithmeticGate.ordinaryNormal_pullback fit old row hshape, ?_⟩
    cases old <;> exact sourceArithmetic_pullback_bound fit _ hH hbound hsec hker hbase hown hscale




end Erdos269Proof
end

/- Inlined local module SourceRootInitialArithmeticRoster. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Each original crossing and clip gate retains its rational or prime-log coefficients. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

abbrev SourceRootOrdinaryTuple (ι X : Type*) (i : ι) := (((({j : ι // j ≠ i} → ℤ) × ℤ) × X) × ℤ)

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
  (logs : ι → ℝ) (i : ι)

section Arithmetic
variable {L : Submodule ℤ (SourceRootOrdinaryTuple ι X i)} (own : X →ₗ[ℤ] ℤ)
  {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
  (basis : Module.Basis (Fin k) ℤ
    (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.ker)
  {D : ℤ} (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈
    (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
  (box : {j : ι // j ≠ i} → MainFilterAxis) (d : {j : ι // j ≠ i} → ℤ) (e f : ℤ)

def sourceRootCrossingArithmetic (row : SourceRootCrossingRow {j : ι // j ≠ i}) :
    SourceStageArithmeticGate X ι k :=
  let logCode (a : SourceRootOrdinaryTuple ι X i) :=
    mainRootCrossingLogValue logs i d a.1.1.1 e f a.1.1.2 a.2 row
  let axisCode (a : SourceRootOrdinaryTuple ι X i) (_ : Unit) :=
    mainRootCrossingAxisValue box a.1.1.1 a.2 row
  let tag := sourceRootCrossingBoundary box row
  match row with
  | .logLower | .logUpper =>
    .logarithmic (sourceRootStageLogData sectionMap basis logCode D hD tag)
  | .axisLower _ | .axisUpper _ =>
    .rational (sourceRootStageLogData sectionMap basis axisCode D hD tag)

theorem sourceRootCrossingArithmetic_gate (row : SourceRootCrossingRow {j : ι // j ≠ i}) :
    (sourceRootCrossingArithmetic logs i own sectionMap basis hD box d e f row).gate logs =
      sourceRootStageGate sectionMap basis
        (sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X row)
        D hD (sourceRootCrossingBoundary box row) := by
  cases row with
  | logLower => exact mainInitialRoot_crossing_log_gate logs i own sectionMap basis box d e f D hD _ (Or.inl rfl)
  | logUpper => exact mainInitialRoot_crossing_log_gate logs i own sectionMap basis box d e f D hD _ (Or.inr rfl)
  | axisLower j =>
    simp only [sourceRootCrossingArithmetic, SourceStageArithmeticGate.gate]
    apply sourceRootStageLogData_gate
    rintro ⟨⟨⟨z, n⟩, x⟩, m⟩
    rw [mainRootCrossingRaw_value logs i box d z e f n m x]
    simp [mainRootCrossingLogValue, mainLogRow]
  | axisUpper j =>
    simp only [sourceRootCrossingArithmetic, SourceStageArithmeticGate.gate]
    apply sourceRootStageLogData_gate
    rintro ⟨⟨⟨z, n⟩, x⟩, m⟩
    rw [mainRootCrossingRaw_value logs i box d z e f n m x]
    simp [mainRootCrossingLogValue, mainLogRow]

def sourceRootClipArithmetic (B : ℤ) (l : {j : ι // j ≠ i} × Bool) :
    SourceStageArithmeticGate X ι k :=
  .rational (sourceRootStageLogData sectionMap basis
    (fun (v : SourceRootOrdinaryTuple ι X i) (_ : Unit) =>
      (if l.2 then v.1.1.1 l.1 else -v.1.1.1 l.1) - v.2 * B) D hD .weak)

theorem sourceRootClipArithmetic_gate (B : ℤ) (l : {j : ι // j ≠ i} × Bool) :
    (sourceRootClipArithmetic i own sectionMap basis hD B l).gate logs =
      sourceRootStageGate sectionMap basis (sourceRootOriginalCapRow B l) D hD .weak := by
  simp only [sourceRootClipArithmetic, SourceStageArithmeticGate.gate]
  apply sourceRootStageLogData_gate
  rintro ⟨⟨⟨z, n⟩, x⟩, m⟩
  rcases l with ⟨j, b⟩
  cases b <;> simp [sourceRootOriginalCapRow, mainLogRow, zsmul_eq_mul]

def sourceRootInitialArithmeticRoster (B : ℤ) : List (SourceStageArithmeticGate X ι k) :=
  ((sourceRootOriginalRows {j : ι // j ≠ i}).map (sourceRootCrossingArithmetic logs i own sectionMap basis hD box d e f)) ++
    ((Finset.univ : Finset ({j : ι // j ≠ i} × Bool)).toList.map (sourceRootClipArithmetic i own sectionMap basis hD B))

theorem sourceRootInitialArithmeticRoster_exact (B : ℤ) :
    (sourceRootInitialArithmeticRoster logs i own sectionMap basis hD box d e f B).map
        (SourceStageArithmeticGate.gate logs) =
      ((sourceRootOriginalRows {j : ι // j ≠ i}).map (fun l =>
        sourceRootStageGate sectionMap basis
          (sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X l)
          D hD (sourceRootCrossingBoundary box l))) ++
        ((Finset.univ : Finset ({j : ι // j ≠ i} × Bool)).toList.map
          (fun l => sourceRootStageGate sectionMap basis (sourceRootOriginalCapRow B l) D hD .weak)) := by
  simp only [sourceRootInitialArithmeticRoster, List.map_append, List.map_map, Function.comp_def,
    sourceRootCrossingArithmetic_gate, sourceRootClipArithmetic_gate]

end Arithmetic
end

end Erdos269Proof

end

/- Inlined local module SourceRootInitialArithmeticBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! A uniform polynomial bounds the saved denominator and every initial row coefficient. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def SourceRootOrdinaryTuple.Bounded {ι X : Type*} {i : ι} (v : SourceRootOrdinaryTuple ι X i) (H : ℝ) : Prop :=
  (∀ j, |(v.1.1.1 j : ℝ)| ≤ H) ∧ |(v.1.1.2 : ℝ)| ≤ H ∧ |(v.2 : ℝ)| ≤ H

private theorem sourceRootSectionCoefficients_bounded {X Z P : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {k : ℕ} {p : L →ₗ[ℤ] ((X × ℤ) × ℤ)}
    (sectionMap : p.range →ₗ[ℤ] L) (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (code : (Z × ℤ) → P → ℤ) {D : ℤ} (hD₀ : 0 < D)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range) (tag : GateBoundary)
    (samples : Set X) {H : ℝ}
    (hbasis : ∀ t j, |(code ((basis j : L) : Z × ℤ) t : ℝ)| ≤ H)
    (hbase : ∀ x ∈ samples, ∀ t, |(code (sectionMap ⟨D • ((x,0),0), hD _⟩ : Z × ℤ) t : ℝ)| ≤ H)
    (hown : ∀ t, |(code (sectionMap ⟨D • ((0,1),0), hD _⟩ : Z × ℤ) t : ℝ)| ≤ H)
    (hscale : ∀ t, |(code (sectionMap ⟨D • ((0,0),1), hD _⟩ : Z × ℤ) t : ℝ)| ≤ H) :
    (sourceRootStageLogData sectionMap basis code D hD tag).Bounded samples D.toNat H := by
  have hD₁ : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDr : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans_le hD₁
  have hdvd (n : ℤ) : (-((n : ℚ) / (D : ℚ))).den ∣ D.toNat := by
    have heq : -((n : ℚ) / (D : ℚ)) = Rat.divInt (-n) D := by rw [Rat.divInt_eq_div, Int.cast_neg, neg_div]
    rw [heq]
    have hn := Rat.den_dvd (-n) D
    have he : (D.toNat : ℤ) = D := Int.toNat_of_nonneg hD₀.le
    exact_mod_cast (show (↑(Rat.divInt (-n) D).den : ℤ) ∣ (D.toNat : ℤ) by rwa [he])
  have hval (n : ℤ) (hn : |(n : ℝ)| ≤ H) : |(((-((n : ℚ) / (D : ℚ)) : ℚ) : ℝ))| ≤ H ∧
      (-((n : ℚ) / (D : ℚ))).den ∣ D.toNat := by
    refine ⟨?_, hdvd _⟩
    rw [Rat.cast_neg, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, abs_neg, abs_div, abs_of_pos hDr]
    exact (div_le_self (abs_nonneg _) hD₁).trans hn
  exact ⟨hbasis, fun x hx t => hval _ (hbase x hx t), fun t => hval _ (hown t), fun t => hval _ (hscale t)⟩

private theorem sourceRoot_abs_int_subMul {z m b : ℤ} {H : ℝ}
    (hz : |(z : ℝ)| ≤ H) (hm : |(m : ℝ)| ≤ H) (hb : |(b : ℝ)| ≤ H) :
    |((z - m * b : ℤ) : ℝ)| ≤ H + H ^ 2 := by
  push_cast
  apply (abs_sub _ _).trans
  rw [abs_mul, pow_two]
  exact add_le_add hz (mul_le_mul hm hb (abs_nonneg _) ((abs_nonneg _).trans hm))

theorem sourceRootInitialArithmeticRoster_bounded {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X]
    (logs : ι → ℝ) (i : ι)
    {L : Submodule ℤ (SourceRootOrdinaryTuple ι X i)} (own : X →ₗ[ℤ] ℤ)
    {k : ℕ} (sectionMap : (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range →ₗ[ℤ] L)
    (basis : Module.Basis (Fin k) ℤ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).rangeRestrict.ker)
    {D : ℤ} (hD₀ : 0 < D)
    (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ (sourceRootAugmentProjection L (sourceRootOwnProjection own)).range)
    (box : {j : ι // j ≠ i} → MainFilterAxis) (d : {j : ι // j ≠ i} → ℤ) (e f B : ℤ)
    {H : ℝ} (hH : 0 ≤ H) (samples : Set X)
    (hB : |(B : ℝ)| ≤ H) (hd : ∀ j, |(d j : ℝ)| ≤ H) (he : |(e : ℝ)| ≤ H) (hf : |(f : ℝ)| ≤ H)
    (hLower : ∀ j, |((box j).lower : ℝ)| ≤ H)
    (hUpper : ∀ j u, (box j).upper = some u → |(u : ℝ)| ≤ H)
    (hBasis : ∀ j, SourceRootOrdinaryTuple.Bounded (((basis j : L) : SourceRootOrdinaryTuple ι X i)) H)
    (hBase : ∀ x ∈ samples, SourceRootOrdinaryTuple.Bounded
      ((sectionMap ⟨D • ((x,0),0), hD _⟩ : L) : SourceRootOrdinaryTuple ι X i) H)
    (hOwn : SourceRootOrdinaryTuple.Bounded
      ((sectionMap ⟨D • ((0,1),0), hD _⟩ : L) : SourceRootOrdinaryTuple ι X i) H)
    (hScale : SourceRootOrdinaryTuple.Bounded
      ((sectionMap ⟨D • ((0,0),1), hD _⟩ : L) : SourceRootOrdinaryTuple ι X i) H) :
    ∀ a ∈ sourceRootInitialArithmeticRoster logs i own sectionMap basis hD box d e f B,
      a.Bounded samples D.toNat (mainGlobalCrossingHeight (Fintype.card ι) H) := by
  let T := mainGlobalCrossingHeight (Fintype.card ι) H
  have hT₀ : 0 ≤ T := by unfold T mainGlobalCrossingHeight; positivity
  have hT : H + H ^ 2 ≤ T := by
    dsimp only [T, mainGlobalCrossingHeight]
    have hcard := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
    nlinarith only [hH, sq_nonneg H, mul_nonneg hcard (sq_nonneg (H + 1))]
  have hlog (row : SourceRootCrossingRow {j : ι // j ≠ i}) (v : SourceRootOrdinaryTuple ι X i)
      (hv : SourceRootOrdinaryTuple.Bounded v H) (t : ι) :
      |(mainRootCrossingLogValue logs i d v.1.1.1 e f v.1.1.2 v.2 row t : ℝ)| ≤ T :=
    mainRootCrossingLogValue_height logs i d v.1.1.1 e f v.1.1.2 v.2 hH hd hv.1 he hf hv.2.1 hv.2.2 row t
  have haxis (row : SourceRootCrossingRow {j : ι // j ≠ i}) (v : SourceRootOrdinaryTuple ι X i)
      (hv : SourceRootOrdinaryTuple.Bounded v H) (_ : Unit) :
      |(mainRootCrossingAxisValue box v.1.1.1 v.2 row : ℝ)| ≤ T := by
    cases row with
    | axisLower j =>
      have heq : v.2 * (box j).lower - v.1.1.1 j = -(v.1.1.1 j - v.2 * (box j).lower) := by ring
      simp only [mainRootCrossingAxisValue, heq, Int.cast_neg, abs_neg]
      exact (sourceRoot_abs_int_subMul (hv.1 j) hv.2.2 (hLower j)).trans hT
    | axisUpper j =>
      cases hu : (box j).upper with
      | none => simpa only [mainRootCrossingAxisValue, hu, Option.map_none, Option.getD_none, Int.cast_zero, abs_zero]
          using hT₀
      | some u =>
        simp only [mainRootCrossingAxisValue, hu, Option.map_some, Option.getD_some]
        exact (sourceRoot_abs_int_subMul (hv.1 j) hv.2.2 (hUpper j u hu)).trans hT
    | logLower => simpa only [mainRootCrossingAxisValue, Int.cast_zero, abs_zero] using hT₀
    | logUpper => simpa only [mainRootCrossingAxisValue, Int.cast_zero, abs_zero] using hT₀
  have hcap (l : {j : ι // j ≠ i} × Bool) (v : SourceRootOrdinaryTuple ι X i)
      (hv : SourceRootOrdinaryTuple.Bounded v H) (_ : Unit) :
      |(((if l.2 then v.1.1.1 l.1 else -v.1.1.1 l.1) - v.2 * B : ℤ) : ℝ)| ≤ T := by
    have hm : |(((if l.2 then v.1.1.1 l.1 else -v.1.1.1 l.1) : ℤ) : ℝ)| ≤ H := by
      split <;> simpa only [Int.cast_neg, abs_neg] using hv.1 l.1
    exact (sourceRoot_abs_int_subMul hm hv.2.2 hB).trans hT
  intro a ha
  simp only [sourceRootInitialArithmeticRoster, List.mem_append, List.mem_map] at ha
  rcases ha with ⟨row, _, rfl⟩ | ⟨l, _, rfl⟩
  · cases row <;> simp only [sourceRootCrossingArithmetic, SourceStageArithmeticGate.Bounded]
    all_goals
      apply sourceRootSectionCoefficients_bounded sectionMap basis _ hD₀ hD _ samples
      · exact fun t j => by first | exact hlog _ _ (hBasis j) t | exact haxis _ _ (hBasis j) t
      · exact fun x hx t => by first | exact hlog _ _ (hBase x hx) t | exact haxis _ _ (hBase x hx) t
      · exact fun t => by first | exact hlog _ _ hOwn t | exact haxis _ _ hOwn t
      · exact fun t => by first | exact hlog _ _ hScale t | exact haxis _ _ hScale t
  · simp only [sourceRootClipArithmetic, SourceStageArithmeticGate.Bounded]
    exact sourceRootSectionCoefficients_bounded sectionMap basis _ hD₀ hD _ samples
      (fun t j => hcap l _ (hBasis j) t) (fun x hx t => hcap l _ (hBase x hx) t)
      (fun t => hcap l _ hOwn t) (fun t => hcap l _ hScale t)

end
end Erdos269Proof

end

/- Inlined local module SourceRootNativeMatrix. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Transport bounded integer sections and kernels along intrinsic coordinate maps. -/
namespace Erdos269Proof

open scoped Classical
open Matrix

noncomputable section

theorem encoded_basis_linearCombination_bound {G : Type*} [AddCommGroup G] {n d : ℕ}
    (encode : G →ₗ[ℤ] (Fin d → ℤ)) (b : Module.Basis (Fin n) ℤ G)
    (c : Fin n → ℤ) {B C : ℝ} (hB : 0 ≤ B)
    (hb : ∀ i j, |(encode (b i) j : ℝ)| ≤ B) (hc : ∀ i, |(c i : ℝ)| ≤ C)
    (j : Fin d) :
    |(encode (b.equivFun.symm c) j : ℝ)| ≤ (n : ℝ) * B * C := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, Int.cast_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i : Fin n, B * C := by
      apply Finset.sum_le_sum
      intro i _
      rw [zsmul_eq_mul, Int.cast_mul, abs_mul, mul_comm]
      exact mul_le_mul (hb i j) (hc i) (abs_nonneg _) hB
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring


theorem sourceRoot_intrinsic_bounded_section
    {Z P : Type*} [AddCommGroup Z] [AddCommGroup P] {L : Submodule ℤ Z}
    {n d e : ℕ} (p : L →ₗ[ℤ] P)
    (encodeL : L →ₗ[ℤ] (Fin d → ℤ)) (encodeP : P →ₗ[ℤ] (Fin e → ℤ))
    (hEnP : Function.Injective encodeP) (b : Module.Basis (Fin n) ℤ L)
    {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hL : ∀ i j, |(encodeL (b i) j : ℝ)| ≤ B)
    (hP : ∀ i j, |(encodeP (p (b i)) j : ℝ)| ≤ H) :
    ∃ q ≤ e, ∃ bp : Module.Basis (Fin q) ℤ p.range, ∃ S : SourceRootInitialSection p,
      S.rank + q = n ∧
      (∀ i j, |(encodeP (bp i : P) j : ℝ)| ≤ integerImageBasisBound e n H) ∧
      (∀ i j, |(encodeL (S.sectionMap (bp i)) j : ℝ)| ≤ (n : ℝ) * B *
        integerMatrixRepresentativeBound n q (integerImageMatrixBound e n q H) 1) ∧
      ∀ i j, |(encodeL (S.basis i : L) j : ℝ)| ≤ (n : ℝ) * B *
        (integerKernelBasisBound n q (integerImageMatrixBound e n q H) : ℝ) := by
  let f := encodeP.comp (p.comp b.equivFun.symm.toLinearMap)
  let A := LinearMap.toMatrix' f
  have hA (x : Fin n → ℤ) : A.mulVecLin x = encodeP (p (b.equivFun.symm x)) := by
    simp only [A, Matrix.mulVecLin_apply, LinearMap.toMatrix'_mulVec, f,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hu (j : Fin n) : b.equivFun.symm (Pi.single j 1) = b j := by
    apply b.equivFun.injective
    simp [Pi.single_apply, eq_comm]
  have hAHeight (i : Fin e) (j : Fin n) : |(A i j : ℝ)| ≤ H := by
    have he : A i j = f (Pi.single j 1) i := LinearMap.toMatrix'_apply f i j
    rw [he]
    change |(encodeP (p (b.equivFun.symm (Pi.single j 1))) i : ℝ)| ≤ H
    rw [hu]
    exact hP j i
  obtain ⟨q,hq,bA,sec,hsec,hsecA,hbA⟩ := sourceRoot_bounded_image_section A hH hAHeight
  obtain ⟨q',_,k,bK,hq',hrank,hbK⟩ := arbitrary_integer_matrix_kernel_basis A hH hAHeight
  have hqq : q' = q := hq'.symm.trans (by simpa using Module.finrank_eq_card_basis bA)
  rw [hqq] at hrank hbK
  have hM (x : p.range) : encodeP (x : P) ∈ A.mulVecLin.range := by
    obtain ⟨y, hy⟩ := x.property
    refine ⟨b.equivFun y, ?_⟩
    rw [hA, LinearEquiv.symm_apply_apply, hy]
  let epMap := (encodeP.comp p.range.subtype).codRestrict A.mulVecLin.range hM
  have hPB : Function.Bijective epMap := by
    constructor
    · intro x y he
      exact Subtype.ext (hEnP (congrArg Subtype.val he))
    · intro x
      obtain ⟨y, hy⟩ := x.property
      rw [hA] at hy
      refine ⟨p.rangeRestrict (b.equivFun.symm y), ?_⟩
      exact Subtype.ext hy
  let ep := LinearEquiv.ofBijective epMap hPB
  have heP (x : p.range) : (ep x : Fin e → ℤ) = encodeP (x : P) := rfl
  have hKMap (x : A.mulVecLin.ker) : b.equivFun.symm (x : Fin n → ℤ) ∈ p.rangeRestrict.ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply hEnP
    have hx := LinearMap.mem_ker.mp x.property
    rw [hA] at hx
    change encodeP (p (b.equivFun.symm (x : Fin n → ℤ))) = encodeP 0
    rwa [map_zero]
  let ekMap := (b.equivFun.symm.toLinearMap.comp A.mulVecLin.ker.subtype).codRestrict
    p.rangeRestrict.ker hKMap
  have hKB : Function.Bijective ekMap := by
    constructor
    · intro x y he
      apply Subtype.ext
      apply b.equivFun.symm.injective
      exact congrArg Subtype.val he
    · intro x
      have hx : p (x : L) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
      have hz : b.equivFun (x : L) ∈ A.mulVecLin.ker := by
        rw [LinearMap.mem_ker, hA, LinearEquiv.symm_apply_apply, hx, map_zero]
      refine ⟨⟨_,hz⟩, Subtype.ext (b.equivFun.symm_apply_apply _ )⟩
  let ek := LinearEquiv.ofBijective ekMap hKB
  let Smap := b.equivFun.symm.toLinearMap.comp (sec.comp ep.toLinearMap)
  have hS : p.rangeRestrict.comp Smap = LinearMap.id := by
    ext x : 1
    apply ep.injective
    apply Subtype.ext
    change encodeP (p (b.equivFun.symm (sec (ep x)))) = encodeP (x : P)
    rw [← hA, ← heP]
    exact congrArg Subtype.val (LinearMap.congr_fun hsec (ep x))
  let S : SourceRootInitialSection p := ⟨k,Smap,hS,bK.map ek⟩
  refine ⟨q,hq,bA.map ep.symm,S,hrank,?_,?_,?_⟩
  · intro i j
    rw [Module.Basis.map_apply, ← heP, ep.apply_symm_apply]
    exact hbA i j
  · intro i j
    change |(encodeL (b.equivFun.symm (sec (ep (ep.symm (bA i))))) j : ℝ)| ≤ _
    rw [ep.apply_symm_apply]
    exact encoded_basis_linearCombination_bound encodeL b _ hB hL (hsecA i) j
  · intro i j
    change |(encodeL (b.equivFun.symm (bK i : Fin n → ℤ)) j : ℝ)| ≤ _
    exact encoded_basis_linearCombination_bound encodeL b _ hB hL
      (fun l => by exact_mod_cast hbK i l) j

end
end Erdos269Proof

end

/- Inlined local module SourceRootNativeHeights. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One polynomial height bound for the intrinsic data of every initial root. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def sourceRootNativeProjectionCoordinates {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    ((witnessIntegerLattice W × ℤ) × ℤ) →ₗ[ℤ] (Fin (r+1+1) → ℤ) :=
  sourceRootAppendLinear (sourceRootAppendLinear (LinearMap.pi fun i => SourceRootOwnReal.integerOwn i W))

theorem sourceRootNativeProjectionCoordinates_injective {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    Function.Injective (sourceRootNativeProjectionCoordinates W) := by
  apply sourceRootAppendLinear_injective
  apply sourceRootAppendLinear_injective
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  ext i
  rw [← SourceRootOwnReal.integerOwn_cast i W x, ← SourceRootOwnReal.integerOwn_cast i W y]
  exact congrArg (fun a : ℤ => (a : ℝ)) (congrFun h i)

def sourceRootNativeEncode {r : ℕ} (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ)) :
    L →ₗ[ℤ] (Fin (r+r+1) → ℤ) :=
  (sourceRootAppendLinear (sourceRootFlatCoordinates i W)).comp L.subtype

theorem sourceRootNativeEncode_injective {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ)) :
    Function.Injective (sourceRootNativeEncode i W L) :=
  (sourceRootAppendLinear_injective _ (sourceRootFlatCoordinates_injective i W)).comp Subtype.coe_injective


theorem sourceRoot_intrinsic_projection_height {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ))
    (v : L) {B : ℝ} (hB : 0 ≤ B) (h : ∀ j, |(sourceRootNativeEncode i W L v j : ℝ)| ≤ B) :
    let p := sourceRootAugmentProjection L
      (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
    ∀ j, |(sourceRootNativeProjectionCoordinates W (p v) j : ℝ)| ≤ 2 * B := by
  dsimp only
  obtain ⟨⟨⟨⟨z,n⟩,x⟩,m⟩,hv⟩ := v
  change ∀ j, |(sourceRootNativeProjectionCoordinates W ((x,n - SourceRootOwnReal.integerOwn i W x),m) j : ℝ)| ≤ _
  have hp (j : Fin r) : |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ B := by
    simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_castSucc, sourceRootFlatCoordinates_inr] using
      h (finSumFinEquiv (.inr j : Fin r ⊕ Fin r)).castSucc
  have hn : |(n : ℝ)| ≤ B := by
    simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_castSucc, sourceRootFlatCoordinates_inl,
      main_signed_ordinary_lift_own, Int.cast_neg, abs_neg] using
      h (finSumFinEquiv (.inl i : Fin r ⊕ Fin r)).castSucc
  intro j
  induction j using Fin.lastCases with
  | last =>
    simp only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_last]
    exact (by simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_last] using h (Fin.last (r+r)) : |(m : ℝ)| ≤ B).trans (by linarith)
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      simp only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_castSucc,
        sourceRootAppendLinear_last, Int.cast_sub]
      exact (abs_sub _ _).trans (by linarith only [hn, hp i])
    | cast j =>
      simpa only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_castSucc,
        LinearMap.pi_apply] using (hp j).trans (show B ≤ 2 * B by linarith)

def sourceRootNativeHeightTerm (r n q : ℕ) (H : ℝ) : ℝ :=
  let B : ℝ := witnessLatticeBasisBound (r+r+1) H
  let Q := integerImageMatrixBound (r+1+1) n q (2*B)
  B + integerImageBasisBound (r+1+1) n (2*B) +
    (n : ℝ) * B * integerMatrixRepresentativeBound n q Q 1 +
    (n : ℝ) * B * (integerKernelBasisBound n q Q : ℝ)

theorem sourceRootNativeHeightTerm_polynomial (r n q : ℕ) :
    PolynomialUpperBound (sourceRootNativeHeightTerm r n q) := by
  have hB := witnessLatticeBasisBound_polynomial (r+r+1)
  have hA := (polynomialUpperBound_const 2 (by norm_num)).mul hB
  have hN := (polynomialUpperBound_const n (by positivity)).mul hB
  have hI := (integerImageBasisBound_polynomial (r+1+1) n).comp hA
  have hQ := (integerImageMatrixBound_polynomial (r+1+1) n q).comp hA
  have hS := hN.mul ((integerMatrixRepresentativeBound_polynomial n q).comp hQ)
  have hK := hN.mul ((integerKernelBasisBound_polynomial n q).comp hQ)
  exact ((hB.add hI).add hS).add hK

def sourceRootNativeHeight (r : ℕ) (H : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (r+r+2) × Fin (r+3))).sup' Finset.univ_nonempty
    (fun u => sourceRootNativeHeightTerm r u.1 u.2 H)

theorem sourceRootNativeHeight_polynomial (r : ℕ) : PolynomialUpperBound (sourceRootNativeHeight r) :=
  polynomialUpperBound_finite_sup
    (fun u : Fin (r+r+2) × Fin (r+3) => sourceRootNativeHeightTerm r u.1 u.2)
    (fun u => sourceRootNativeHeightTerm_polynomial r u.1 u.2)

theorem sourceRootNativeHeightTerm_le (r n q : ℕ) (hn : n ≤ r+r+1) (hq : q ≤ r+1+1) (H : ℝ) :
    sourceRootNativeHeightTerm r n q H ≤ sourceRootNativeHeight r H :=
  Finset.le_sup' (fun u : Fin (r+r+2) × Fin (r+3) => sourceRootNativeHeightTerm r u.1 u.2 H)
    (Finset.mem_univ (⟨⟨n, by omega⟩, ⟨q,by omega⟩⟩ : Fin (r+r+2) × Fin (r+3)))


private theorem sourceRoot_intrinsic_height_summands {b i s k cap : ℝ}
    (hb : 0 ≤ b) (hi : 0 ≤ i) (hs : 0 ≤ s) (hk : 0 ≤ k)
    (h : b + i + s + k ≤ cap) :
    0 ≤ cap ∧ b ≤ cap ∧ i ≤ cap ∧ s ≤ cap ∧ k ≤ cap := by
  exact ⟨by linarith only [hb, hi, hs, hk, h], by linarith only [hi, hs, hk, h],
    by linarith only [hb, hs, hk, h], by linarith only [hb, hi, hk, h],
    by linarith only [hb, hi, hs, h]⟩

private theorem sourceRoot_intrinsic_capped_section
    {Z P : Type*} [AddCommGroup Z] [AddCommGroup P] {L : Submodule ℤ Z}
    {r n : ℕ} {H : ℝ} (hH : 0 ≤ H) (hn : n ≤ r+r+1)
    (p : L →ₗ[ℤ] P) (E : L →ₗ[ℤ] (Fin (r+r+1) → ℤ))
    (Pcoord : P →ₗ[ℤ] (Fin (r+1+1) → ℤ)) (hInjective : Function.Injective Pcoord)
    (basis : Module.Basis (Fin n) ℤ L)
    (hbasis : ∀ j k, |(E (basis j) k : ℝ)| ≤ witnessLatticeBasisBound (r+r+1) H)
    (hproj : ∀ j k, |(Pcoord (p (basis j)) k : ℝ)| ≤ 2 * witnessLatticeBasisBound (r+r+1) H) :
    let cap := sourceRootNativeHeight r H
    ∃ q ≤ r+1+1, ∃ bp : Module.Basis (Fin q) ℤ p.range, ∃ N : SourceRootInitialSection p,
      N.rank + q = n ∧ 0 ≤ cap ∧
      (∀ j k, |(E (basis j) k : ℝ)| ≤ cap) ∧
      (∀ j k, |(Pcoord (bp j : P) k : ℝ)| ≤ cap) ∧
      (∀ j k, |(E (N.sectionMap (bp j)) k : ℝ)| ≤ cap) ∧
      ∀ j k, |(E (N.basis j : L) k : ℝ)| ≤ cap := by
  intro cap
  let B : ℝ := witnessLatticeBasisBound (r+r+1) H
  have hB : 0 ≤ B := by
    obtain ⟨_,_,_,h⟩ := witnessLatticeBasisBound_polynomial (r+r+1)
    exact (h H hH).1
  have hDouble : 0 ≤ 2 * B := mul_nonneg (by norm_num) hB
  obtain ⟨q,hq,bp,N,hrank,hImage,hSection,hKernel⟩ := sourceRoot_intrinsic_bounded_section p E Pcoord
    hInjective basis hB hDouble hbasis hproj
  let Q := integerImageMatrixBound (r+1+1) n q (2*B)
  have hQ : 0 ≤ Q := by
    obtain ⟨_,_,_,h⟩ := integerImageMatrixBound_polynomial (r+1+1) n q
    exact (h _ hDouble).1
  have hI : 0 ≤ (integerImageBasisBound (r+1+1) n (2*B) : ℝ) := by
    obtain ⟨_,_,_,h⟩ := integerImageBasisBound_polynomial (r+1+1) n
    exact (h _ hDouble).1
  have hSec : 0 ≤ integerMatrixRepresentativeBound n q Q 1 := by
    obtain ⟨_,_,_,h⟩ := integerMatrixRepresentativeBound_polynomial n q
    exact (h Q hQ).1
  have hKer : 0 ≤ (integerKernelBasisBound n q Q : ℝ) := by
    obtain ⟨_,_,_,h⟩ := integerKernelBasisBound_polynomial n q
    exact (h Q hQ).1
  have hTop := sourceRootNativeHeightTerm_le r n q hn hq H
  change B + integerImageBasisBound (r+1+1) n (2*B) + (n : ℝ) * B *
    integerMatrixRepresentativeBound n q Q 1 + (n : ℝ) * B *
    (integerKernelBasisBound n q Q : ℝ) ≤ cap at hTop
  have hSP : 0 ≤ (n : ℝ) * B * integerMatrixRepresentativeBound n q Q 1 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB) hSec
  have hKP : 0 ≤ (n : ℝ) * B * (integerKernelBasisBound n q Q : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hB) hKer
  obtain ⟨hcap, hbcap, hicap, hscap, hkcap⟩ :=
    sourceRoot_intrinsic_height_summands hB hI hSP hKP hTop
  exact ⟨q, hq, bp, N, hrank, hcap,
    fun j k => (hbasis j k).trans hbcap,
    fun j k => (hImage j k).trans hicap,
    fun j k => (hSection j k).trans hscap,
    fun j k => (hKernel j k).trans hkcap⟩

theorem sourceRoot_intrinsic_bounded_data {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (S : Set (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W))
    (a : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)
    {m : ℤ} (hm : m ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, ∀ k, |(sourceRootFlatCoordinates i W z k : ℝ)| ≤ H)
    (ha : ∀ k, |(sourceRootFlatCoordinates i W a k : ℝ)| ≤ H) (hmHeight : |(m : ℝ)| ≤ H) :
    let j := sourceRootSignedLift i W
    let V := Submodule.span ℝ (j '' S)
    let L := sourceRootAffineLattice V j ((m : ℝ)⁻¹ • j a)
    let p := sourceRootAugmentProjection L (sourceRootOwnProjection (ι := MainComplement (Fin r) i)
      (SourceRootOwnReal.integerOwn i W))
    let E := sourceRootNativeEncode i W L
    let P := sourceRootNativeProjectionCoordinates W
    let B := sourceRootNativeHeight r H
    ∃ n ≤ r+r+1, ∃ basis : Module.Basis (Fin n) ℤ L,
    ∃ q ≤ r+1+1, ∃ bp : Module.Basis (Fin q) ℤ p.range, ∃ N : SourceRootInitialSection p,
      N.rank + q = n ∧ 0 ≤ B ∧
      (∀ j k, |(E (basis j) k : ℝ)| ≤ B) ∧
      (∀ j k, |(P (bp j : _) k : ℝ)| ≤ B) ∧
      (∀ j k, |(E (N.sectionMap (bp j)) k : ℝ)| ≤ B) ∧
      ∀ j k, |(E (N.basis j : L) k : ℝ)| ≤ B := by
  intro j V L p E P cap
  let B : ℝ := witnessLatticeBasisBound (r+r+1) H
  have hB : 0 ≤ B := by
    obtain ⟨_,_,_,h⟩ := witnessLatticeBasisBound_polynomial (r+r+1)
    exact (h H hH).1
  obtain ⟨n,hn,basis,hbasis⟩ := sourceRoot_intrinsic_augmented_witness_basis i W S a hm hH hS ha hmHeight
  have hproj : ∀ j k, |(P (p (basis j)) k : ℝ)| ≤ 2 * B :=
    fun j k => sourceRoot_intrinsic_projection_height i W L (basis j) hB (hbasis j) k
  have hInjective : Function.Injective P := sourceRootNativeProjectionCoordinates_injective W
  refine ⟨n, hn, basis, ?_⟩
  exact sourceRoot_intrinsic_capped_section hH hn p E P hInjective basis hbasis hproj

end
end Erdos269Proof

end

/- Inlined local module SourceRootInitialBoxBound. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Polynomial bounds for intrinsic section values and finite inverse-fiber coordinates. -/
namespace Erdos269Proof

open scoped Classical

noncomputable def sourceRootCoordinateBound (n k : ℕ) (K H : ℝ) : ℝ :=
  (Nat.factorial k : ℝ) * ((n : ℝ) * K^2 + n * K * H)^k

theorem sourceRoot_encoded_basis_coordinates {G : Type*} [AddCommGroup G] {n k : ℕ}
    (encode : G →ₗ[ℤ] (Fin n → ℤ)) (hinj : Function.Injective encode)
    (basis : Module.Basis (Fin k) ℤ G) (x : G) {K H : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hBasis : ∀ j a, |(encode (basis j) a : ℝ)| ≤ K)
    (hX : ∀ a, |(encode x a : ℝ)| ≤ H) (j : Fin k) :
    |(basis.equivFun x j : ℝ)| ≤ sourceRootCoordinateBound n k K H := by
  let e := LinearEquiv.ofInjective encode hinj
  let b := basis.map e
  have hc : b.equivFun (e x) = basis.equivFun x := by
    apply b.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply, Module.Basis.equivFun_symm_apply]
    calc
      _ = e (∑ j, basis.equivFun x j • basis j) := congrArg e (basis.sum_repr x).symm
      _ = _ := by simp only [b, map_sum, map_smul, Module.Basis.map_apply]
  have hb (j : Fin k) (a : Fin n) : |((b j : Fin n → ℤ) a : ℝ)| ≤ K := by
    simpa [b, e, LinearEquiv.ofInjective_apply] using hBasis j a
  have hx (a : Fin n) : |((e x : Fin n → ℤ) a : ℝ)| ≤ H := hX a
  have h := integer_basis_coordinate_bound b (e x) hK hH hb hx j
  rw [hc] at h
  exact h

theorem sourceRoot_intrinsic_section_value_bound {P L : Type*} [AddCommGroup P] [AddCommGroup L]
    {n z q : ℕ}
    (encode : P →ₗ[ℤ] (Fin n → ℤ)) (hinj : Function.Injective encode)
    (encodeSection : L →ₗ[ℤ] (Fin z → ℤ))
    (basis : Module.Basis (Fin q) ℤ P) (sectionMap : P →ₗ[ℤ] L) (x : P)
    {K H S : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hBasis : ∀ j a, |(encode (basis j) a : ℝ)| ≤ K)
    (hX : ∀ a, |(encode x a : ℝ)| ≤ H)
    (hSection : ∀ j a, |(encodeSection (sectionMap (basis j)) a : ℝ)| ≤ S)
    (hS : 0 ≤ S) (a : Fin z) :
    |(encodeSection (sectionMap x) a : ℝ)| ≤ (q : ℝ) * sourceRootCoordinateBound n q K H * S := by
  let c := basis.equivFun x
  have hsum : ∑ j, c j • basis j = x := basis.sum_repr x
  nth_rw 1 [← hsum]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin q, sourceRootCoordinateBound n q K H * S := by
      apply Finset.sum_le_sum
      intro j _
      change |((c j * encodeSection (sectionMap (basis j)) a : ℤ) : ℝ)| ≤ _
      rw [Int.cast_mul, abs_mul]
      exact mul_le_mul (sourceRoot_encoded_basis_coordinates encode hinj basis x hK hH hBasis hX j)
        (hSection j a) (abs_nonneg _) (by unfold sourceRootCoordinateBound; positivity)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem sourceRoot_inverse_fiber_coordinate_bound {G P : Type*} [AddCommGroup G] [AddCommGroup P]
    {n k : ℕ} (p : G →ₗ[ℤ] P) (sectionMap : P →ₗ[ℤ] G)
    (hsec : p.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin k) ℤ p.ker)
    (encode : G →ₗ[ℤ] (Fin n → ℤ)) (hinj : Function.Injective encode)
    (parameter : P) (x : {a // p a = parameter}) {K H S : ℝ}
    (hK : 0 ≤ K) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hBasis : ∀ j a, |(encode (basis j : G) a : ℝ)| ≤ K)
    (hX : ∀ a, |(encode (x : G) a : ℝ)| ≤ H)
    (hSection : ∀ a, |(encode (sectionMap parameter) a : ℝ)| ≤ S) (j : Fin k) :
    |(integerFiberCoordinates p sectionMap hsec parameter basis x j : ℝ)| ≤
      sourceRootCoordinateBound n k K (H + S) := by
  let f := encode.comp (p.ker.subtype : p.ker →ₗ[ℤ] G)
  let z := integerKernelProjection p sectionMap hsec (x : G)
  have hz (a : Fin n) : |(f z a : ℝ)| ≤ H + S := by
    change |(encode (z : G) a : ℝ)| ≤ _
    rw [integerKernelProjection_coe, x.property, map_sub, Pi.sub_apply, Int.cast_sub]
    exact (abs_sub _ _).trans (add_le_add (hX a) (hSection a))
  exact sourceRoot_encoded_basis_coordinates f (hinj.comp Subtype.coe_injective)
    basis z hK (add_nonneg hH hS) hBasis hz j

theorem sourceRoot_raw_points_box_of_height {X Z J : Type*} [AddCommGroup X] [AddCommGroup Z]
    {L : Submodule ℤ (Z × ℤ)} {n k : ℕ}
    (p : L →ₗ[ℤ] ((X × ℤ) × ℤ))
    (sectionMap : p.range →ₗ[ℤ] L) (hsec : p.rangeRestrict.comp sectionMap = LinearMap.id)
    (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
    (encode : L →ₗ[ℤ] (Fin n → ℤ)) (hinj : Function.Injective encode)
    (raw : J → (Z × ℤ) →ₗ[ℤ] ℝ) (tag : J → GateBoundary) (rows : List J)
    (clip : Finset L) (D : ℤ) (hD : ∀ v : (X × ℤ) × ℤ, D • v ∈ p.range)
    (bases : Finset X) (labels : Finset (ℤ × ℤ)) (hPos : ∀ a ∈ labels, 0 < a.2)
    {K H S : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hBasis : ∀ j a, |(encode (basis j : L) a : ℝ)| ≤ K)
    (hClip : ∀ y ∈ clip, ∀ a, |(encode y a : ℝ)| ≤ H)
    (hSection : ∀ x ∈ bases, ∀ a ∈ labels, ∀ h : ((x,a.1),a.2) ∈ p.range,
      ∀ j, |(encode (sectionMap ⟨_,h⟩) j : ℝ)| ≤ S) :
    let B : ℤ := ⌈sourceRootCoordinateBound n k K (H + S)⌉
    let early := sourceRootStageChart p sectionMap hsec basis raw tag rows clip D hD
    ∀ x ∈ bases, ∀ a ∈ labels,
      early.points x a.1 a.2 ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) a.2 := by
  classical
  dsimp only
  let B : ℤ := ⌈sourceRootCoordinateBound n k K (H + S)⌉
  intro x hx a ha z hz
  by_cases hm : ((x,a.1),a.2) ∈ p.range
  · let v : p.range := ⟨((x,a.1),a.2),hm⟩
    let e := integerFiberCoordinates p.rangeRestrict sectionMap hsec v basis
    let y := e.symm z
    have hy : (y : L) ∈ clip :=
      (sourceRootStageChart_mem_fiber p sectionMap hsec basis raw tag rows clip D hD x a.1 a.2 z hm).mp hz
    have hB : 0 ≤ B := Int.ceil_nonneg (by unfold sourceRootCoordinateBound; positivity)
    apply (mem_sourceStageIntegerBox _ _ _ _).mpr
    intro j
    have h := sourceRoot_inverse_fiber_coordinate_bound p.rangeRestrict sectionMap hsec basis encode hinj
      v y hK hH hS hBasis (hClip _ hy) (hSection x hx a ha hm) j
    change |(e (e.symm z) j : ℝ)| ≤ _ at h
    rw [e.apply_symm_apply] at h
    have hAbs : |z j| ≤ B := by
      exact_mod_cast h.trans (Int.le_ceil _)
    have hm' : 1 ≤ a.2 := by have := hPos a ha; omega
    have hBound : B ≤ a.2 * B := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hm' hB
    simpa only [mul_neg] using abs_le.mp (hAbs.trans hBound)
  · simp only [sourceRootStageChart, dite_eq_right hm, Finset.notMem_empty] at hz

end Erdos269Proof

end

/- Inlined local module SourceRootNativeBox. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A polynomial homogeneous box for the actual original initial chart. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

theorem sourceRoot_intrinsic_parameter_height {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (x : witnessIntegerLattice W)
    (a : ℤ × ℤ) {H : ℝ}
    (hx : ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hh : |(a.1 : ℝ)| ≤ H) (hm : |(a.2 : ℝ)| ≤ H) (j : Fin (r+1+1)) :
    |(sourceRootNativeProjectionCoordinates W ((x,a.1),a.2) j : ℝ)| ≤ H := by
  induction j using Fin.lastCases with
  | last => simpa only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_last] using hm
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      simpa only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_castSucc,
        sourceRootAppendLinear_last] using hh
    | cast j =>
      simpa only [sourceRootNativeProjectionCoordinates, sourceRootAppendLinear_castSucc,
        LinearMap.pi_apply] using hx j


theorem sourceRoot_intrinsic_clip_height {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ ((((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) × ℤ))
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ))
    {B Mcap : ℤ} (hB : 0 ≤ B) {H : ℝ} (hH : 0 ≤ H)
    (hBH : (B : ℝ) ≤ H) (hMH : (Mcap : ℝ) ≤ H)
    (hBase : ∀ x ∈ bases, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hLabel : ∀ a ∈ labels, |(a.1 : ℝ)| ≤ H ∧ 0 < a.2 ∧ a.2 ≤ Mcap) :
    let own := SourceRootOwnReal.integerOwn i W
    let p := sourceRootAugmentProjection L (sourceRootOwnProjection (ι := MainComplement (Fin r) i) own)
    ∃ clip : Finset L,
      (∀ x ∈ bases, ∀ a ∈ labels, ∀ v : L, p v = ((x,a.1),a.2) →
        (v ∈ clip ↔ ∀ k, |v.val.1.1.1 k| ≤ B * a.2)) ∧
      ∀ v ∈ clip, ∀ j, |(sourceRootNativeEncode i W L v j : ℝ)| ≤ H^2 + 2*H := by
  dsimp only
  let own := SourceRootOwnReal.integerOwn i W
  let p := sourceRootAugmentProjection L (sourceRootOwnProjection (ι := MainComplement (Fin r) i) own)
  obtain ⟨clip,hclip⟩ := sourceRoot_uniform_homogeneous_clip L own bases labels hB
    (fun a ha => ⟨(hLabel a ha).2.1.le, (hLabel a ha).2.2⟩)
  let points := clip.filter fun v => ∃ x ∈ bases, ∃ a ∈ labels, p v = ((x,a.1),a.2)
  refine ⟨points, ?_, ?_⟩
  · intro x hx a ha v hv
    exact (show v ∈ points ↔ v ∈ clip from
      ⟨fun h => (Finset.mem_filter.mp h).1,
        fun h => Finset.mem_filter.mpr ⟨h,x,hx,a,ha,hv⟩⟩).trans (hclip x hx a ha v hv)
  · intro v hv j
    obtain ⟨hv',x,hx,a,ha,he⟩ := Finset.mem_filter.mp hv
    have hcap := (hclip x hx a ha v he).mp hv'
    have ht := sourceRootAugmentProjection_fiber_tuple own v x a.1 a.2 he
    let z := v.val.1.1.1
    have hm : 0 ≤ (a.2 : ℝ) := by exact_mod_cast (hLabel a ha).2.1.le
    have hmH : (a.2 : ℝ) ≤ H :=
      (by exact_mod_cast (hLabel a ha).2.2 : (a.2 : ℝ) ≤ (Mcap : ℝ)).trans hMH
    have hz (k : MainComplement (Fin r) i) : |(z k : ℝ)| ≤ H^2 := by
      have hl : |(z k : ℝ)| ≤ (B : ℝ) * (a.2 : ℝ) := by exact_mod_cast hcap k
      exact hl.trans ((mul_le_mul hBH hmH hm hH).trans_eq (by ring))
    have hn : |((own x + a.1 : ℤ) : ℝ)| ≤ 2 * H := by
      rw [Int.cast_add]
      exact (abs_add_le _ _).trans ((add_le_add (hBase x hx i) (hLabel a ha).1).trans_eq (by ring))
    change |(sourceRootAppendLinear (sourceRootFlatCoordinates i W) (v : _ × ℤ) j : ℝ)| ≤ _
    rw [ht]
    induction j using Fin.lastCases with
    | last =>
      rw [sourceRootAppendLinear_last, abs_of_nonneg hm]
      exact hmH.trans (by nlinarith)
    | cast j =>
      rw [sourceRootAppendLinear_castSucc]
      obtain ⟨k,rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r+r)).surjective j
      cases k with
      | inr k =>
        rw [sourceRootFlatCoordinates_inr]
        exact (hBase x hx k).trans (by nlinarith)
      | inl k =>
        rw [sourceRootFlatCoordinates_inl]
        by_cases hk : k = i
        · subst k
          rw [main_signed_ordinary_lift_own, Int.cast_neg, abs_neg]
          exact hn.trans (by nlinarith [sq_nonneg H])
        · have hu := main_signed_ordinary_lift_source i z (own x + a.1) ⟨k,hk⟩
          change mainSignedOrdinaryLift i z (own x + a.1) k = z ⟨k,hk⟩ at hu
          rw [hu]
          exact (hz ⟨k,hk⟩).trans (by linarith)

theorem sourceRootCoordinateBound_polynomial (n k : ℕ) {f g : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (hg : PolynomialUpperBound g) :
    PolynomialUpperBound (fun H => sourceRootCoordinateBound n k (f H) (g H)) := by
  unfold sourceRootCoordinateBound
  have hn := polynomialUpperBound_const (n : ℝ) (by positivity)
  exact (polynomialUpperBound_const (Nat.factorial k) (by positivity)).mul
    (((hn.mul (hf.pow 2)).add ((hn.mul hf).mul hg)).pow k)

def sourceRootNativeBoxTerm (r k q : ℕ) (H : ℝ) : ℤ :=
  let B := sourceRootNativeHeight r H
  let value := (q : ℝ) * sourceRootCoordinateBound (r+1+1) q B H * B
  ⌈sourceRootCoordinateBound (r+r+1) k B (H^2 + 2*H + value)⌉

theorem sourceRootNativeBoxTerm_polynomial (r k q : ℕ) :
    PolynomialUpperBound (fun H => (sourceRootNativeBoxTerm r k q H : ℝ)) := by
  have hB := sourceRootNativeHeight_polynomial r
  have hI := polynomialUpperBound_id
  have hV := ((polynomialUpperBound_const (q : ℝ) (by positivity)).mul
    (sourceRootCoordinateBound_polynomial (r+1+1) q hB hI)).mul hB
  have hF := ((hI.pow 2).add ((polynomialUpperBound_const 2 (by norm_num)).mul hI)).add hV
  exact (sourceRootCoordinateBound_polynomial (r+r+1) k hB hF).ceil

def sourceRootNativeBoxHeight (r : ℕ) (H : ℝ) : ℤ :=
  (Finset.univ : Finset (Fin (r+r+2) × Fin (r+3))).sup' Finset.univ_nonempty
    (fun u => sourceRootNativeBoxTerm r u.1 u.2 H)

theorem sourceRootNativeBoxHeight_polynomial (r : ℕ) :
    PolynomialUpperBound (fun H => (sourceRootNativeBoxHeight r H : ℝ)) := by
  have h := polynomialUpperBound_finite_sup
    (fun u : Fin (r+r+2) × Fin (r+3) => fun H => (sourceRootNativeBoxTerm r u.1 u.2 H : ℝ))
    (fun u => sourceRootNativeBoxTerm_polynomial r u.1 u.2)
  convert h using 1
  funext H
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
    (fun z : ℤ => (z : ℝ)) (fun _ _ => Int.cast_max)

theorem sourceRootNativeCommonHeight_polynomial (r : ℕ) :
    PolynomialUpperBound (fun H => sourceRootNativeHeight r H + (sourceRootNativeBoxHeight r H : ℝ)) :=
  (sourceRootNativeHeight_polynomial r).add (sourceRootNativeBoxHeight_polynomial r)

theorem sourceRootNativeBoxTerm_le (r k q : ℕ) (hk : k ≤ r+r+1) (hq : q ≤ r+1+1) (H : ℝ) :
    sourceRootNativeBoxTerm r k q H ≤ sourceRootNativeBoxHeight r H :=
  Finset.le_sup' (fun u : Fin (r+r+2) × Fin (r+3) => sourceRootNativeBoxTerm r u.1 u.2 H)
    (Finset.mem_univ (⟨⟨k, by omega⟩, ⟨q,by omega⟩⟩ : Fin (r+r+2) × Fin (r+3)))

end
end Erdos269Proof

end

/- Inlined local module SourceRootNativeArithmeticHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The intrinsic bounded section also bounds each coefficient used by the initial arithmetic list. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

def sourceRootNativeSectionValue (r q : ℕ) (H : ℝ) : ℝ :=
  let A := sourceRootNativeHeight r H
  (q : ℝ) * sourceRootCoordinateBound (r+1+1) q A (H ^ 2) * A

theorem sourceRootNativeSectionValue_polynomial (r q : ℕ) :
    PolynomialUpperBound (sourceRootNativeSectionValue r q) := by
  let hA := sourceRootNativeHeight_polynomial r
  exact ((polynomialUpperBound_const (q : ℝ) (Nat.cast_nonneg q)).mul
    (sourceRootCoordinateBound_polynomial (r+1+1) q hA (polynomialUpperBound_id.pow 2))).mul hA

def sourceRootNativeSectionCap (r : ℕ) (H : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin (r+3))).sup' Finset.univ_nonempty
    (fun q => sourceRootNativeSectionValue r q H)

theorem sourceRootNativeSectionCap_polynomial (r : ℕ) :
    PolynomialUpperBound (sourceRootNativeSectionCap r) :=
  polynomialUpperBound_finite_sup (fun q : Fin (r+3) => sourceRootNativeSectionValue r q)
    (fun q => sourceRootNativeSectionValue_polynomial r q)

def sourceRootNativeArithmeticCap (r : ℕ) (H : ℝ) : ℝ :=
  1 + H + sourceRootNativeHeight r H + sourceRootNativeSectionCap r H

theorem sourceRootNativeArithmeticCap_polynomial (r : ℕ) :
    PolynomialUpperBound (sourceRootNativeArithmeticCap r) :=
  (((polynomialUpperBound_const 1 zero_le_one).add polynomialUpperBound_id).add
      (sourceRootNativeHeight_polynomial r)).add (sourceRootNativeSectionCap_polynomial r)

private theorem sourceRoot_intrinsic_tuple_bound {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {L : Submodule ℤ (SourceRootOrdinaryTuple (Fin r) (witnessIntegerLattice W) i)}
    (v : L) {A : ℝ} (h : ∀ j, |(sourceRootNativeEncode i W L v j : ℝ)| ≤ A) :
    SourceRootOrdinaryTuple.Bounded (v : SourceRootOrdinaryTuple (Fin r) (witnessIntegerLattice W) i) A := by
  obtain ⟨⟨⟨⟨z,n⟩,x⟩,m⟩,hv⟩ := v
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have h' := h (finSumFinEquiv (.inl (j : Fin r) : Fin r ⊕ Fin r)).castSucc
    simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_castSucc, sourceRootFlatCoordinates_inl, main_signed_ordinary_lift_source i _ _ j]
      using h'
  · simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_castSucc, sourceRootFlatCoordinates_inl, main_signed_ordinary_lift_own,
      Int.cast_neg, abs_neg] using h (finSumFinEquiv (.inl i : Fin r ⊕ Fin r)).castSucc
  · simpa only [sourceRootNativeEncode, LinearMap.comp_apply, Submodule.subtype_apply,
      sourceRootAppendLinear_last] using h (Fin.last (r+r))


theorem sourceRootNativeInitialArithmetic_bounded {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (L : Submodule ℤ (SourceRootOrdinaryTuple (Fin r) (witnessIntegerLattice W) i))
    (logs : Fin r → ℝ)
    (box : MainComplement (Fin r) i → MainFilterAxis) (d : MainComplement (Fin r) i → ℤ)
    (e f B : ℤ) {k q : ℕ} (hq : q ≤ r+1+1) {D : ℤ} (hD : 0 < D)
    {H : ℝ} (hH : 1 ≤ H) (hDH : (D : ℝ) ≤ H)
    (samples : Set (witnessIntegerLattice W))
    (hBase : ∀ x ∈ samples, ∀ j, |(SourceRootOwnReal.integerOwn j W x : ℝ)| ≤ H)
    (hB : |(B : ℝ)| ≤ H) (hd : ∀ j, |(d j : ℝ)| ≤ H)
    (he : |(e : ℝ)| ≤ H) (hf : |(f : ℝ)| ≤ H)
    (hLower : ∀ j, |((box j).lower : ℝ)| ≤ H)
    (hUpper : ∀ j u, (box j).upper = some u → |(u : ℝ)| ≤ H) :
    let Γ := witnessIntegerLattice W
    let own := SourceRootOwnReal.integerOwn i W
    let p := sourceRootAugmentProjection L (sourceRootOwnProjection own)
    ∀ (grid : ∀ v : (Γ × ℤ) × ℤ, D • v ∈ p.range)
      (sectionMap : p.range →ₗ[ℤ] L)
      (basis : Module.Basis (Fin k) ℤ p.rangeRestrict.ker)
      (imageBasis : Module.Basis (Fin q) ℤ p.range),
      (∀ j l, |(sourceRootNativeProjectionCoordinates W (imageBasis j : _) l : ℝ)| ≤ sourceRootNativeHeight r H) →
      (∀ j l, |(sourceRootNativeEncode i W L (sectionMap (imageBasis j)) l : ℝ)| ≤ sourceRootNativeHeight r H) →
      (∀ j l, |(sourceRootNativeEncode i W L (basis j : L) l : ℝ)| ≤ sourceRootNativeHeight r H) →
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      ∀ a ∈ sourceRootInitialArithmeticRoster logs i own sectionMap basis grid box d e f B,
        a.Bounded samples D.toNat (mainGlobalCrossingHeight r (sourceRootNativeArithmeticCap r H)) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  intro Γ own p grid sectionMap basis imageBasis hImage hSection hKernel
  let A := sourceRootNativeHeight r H
  let S := sourceRootNativeSectionCap r H
  let K := sourceRootNativeArithmeticCap r H
  have hH₀ := zero_le_one.trans hH
  have hA : 0 ≤ A := by
    obtain ⟨_,_,_,h⟩ := sourceRootNativeHeight_polynomial r
    exact (h H hH₀).1
  have hS : 0 ≤ S := by
    obtain ⟨_,_,_,h⟩ := sourceRootNativeSectionCap_polynomial r
    exact (h H hH₀).1
  have hHK : H ≤ K := by change H ≤ 1 + H + A + S; linarith only [hA, hS]
  have hAK : A ≤ K := by change A ≤ 1 + H + A + S; linarith only [hH, hS]
  have hSK : S ≤ K := by change S ≤ 1 + H + A + S; linarith only [hH, hA]
  have hDp : (0 : ℝ) < D := by exact_mod_cast hD
  let ep := (sourceRootNativeProjectionCoordinates W).comp p.range.subtype
  have hep : Function.Injective ep :=
    (sourceRootNativeProjectionCoordinates_injective W).comp Subtype.coe_injective
  have hCap : sourceRootNativeSectionValue r q H ≤ S :=
    Finset.le_sup' (fun u : Fin (r+3) => sourceRootNativeSectionValue r u H)
      (Finset.mem_univ (⟨q, by omega⟩ : Fin (r+3)))
  have hEval (v : (Γ × ℤ) × ℤ)
      (hv : ∀ l, |(sourceRootNativeProjectionCoordinates W v l : ℝ)| ≤ H) :
      SourceRootOrdinaryTuple.Bounded (sectionMap ⟨D • v, grid v⟩ : L).val K := by
    apply sourceRoot_intrinsic_tuple_bound i W
    intro l
    have hV (j : Fin (r+1+1)) : |(ep ⟨D • v, grid v⟩ j : ℝ)| ≤ H ^ 2 := by
      change |(sourceRootNativeProjectionCoordinates W (D • v) j : ℝ)| ≤ H ^ 2
      simp only [map_smul, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, abs_mul, pow_two, Int.cast_id]
      exact mul_le_mul (by simpa only [abs_of_pos hDp] using hDH) (hv j) (abs_nonneg _) hH₀
    exact (sourceRoot_intrinsic_section_value_bound ep hep (sourceRootNativeEncode i W L)
      imageBasis sectionMap ⟨_, grid v⟩ hA (sq_nonneg H) hImage hV hSection hA l).trans
      (hCap.trans hSK)
  have hZero (j : Fin r) : |(SourceRootOwnReal.integerOwn j W 0 : ℝ)| ≤ H := by
    simpa only [map_zero, Int.cast_zero, abs_zero] using hH₀
  have hCoeff := sourceRootInitialArithmeticRoster_bounded logs i own sectionMap basis hD grid box d e f B
    (hH₀.trans hHK) samples (hB.trans hHK) (fun j => (hd j).trans hHK) (he.trans hHK) (hf.trans hHK)
    (fun j => (hLower j).trans hHK) (fun j u hu => (hUpper j u hu).trans hHK)
    (fun j => sourceRoot_intrinsic_tuple_bound i W _ (fun l => (hKernel j l).trans hAK))
    (fun x hx => hEval ((x,0),0) (sourceRoot_intrinsic_parameter_height W x (0,0)
      (hBase x hx) (by simpa using hH₀) (by simpa using hH₀)))
    (hEval ((0,1),0) (sourceRoot_intrinsic_parameter_height W 0 (1,0) hZero
      (by simpa using hH) (by simpa using hH₀)))
    (hEval ((0,0),1) (sourceRoot_intrinsic_parameter_height W 0 (0,1) hZero
      (by simpa using hH₀) (by simpa using hH)))
  simpa only [Fintype.card_fin] using hCoeff

end
end Erdos269Proof

end

/- Inlined local module MainFilterGlobalGateCertificate. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A common bounded-denominator family for the complete checked roster. -/
namespace Erdos269Proof

open scoped BigOperators Classical

private theorem upperCondition_neg_left (tag : GateBoundary) (u : ℝ) :
    upperCondition tag 0 u ↔ upperCondition tag (-u) 0 := by
  cases tag <;> simp only [upperCondition] <;> constructor <;> intro h <;> linarith

private theorem exact_bounded_integer_gate (tag : GateBoundary) (u : ℤ) {g shift : ℝ}
    (hg : 0 < g) (hg1 : g ≤ 1) (hs : |shift| ≤ g / 2)
    (htag : match tag with | .strict => shift < 0 | .weak => 0 < shift) :
    upperCondition tag 0 (u : ℝ) ↔ (u : ℝ) ≤ shift := by
  have hsep : (0 : ℝ) - (u : ℝ) = 0 ∨ g ≤ |(0 : ℝ) - (u : ℝ)| := by
    by_cases hu : u = 0
    · left
      simp [hu]
    · right
      have h : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu
      have h' : (1 : ℝ) ≤ (u.natAbs : ℝ) := by exact_mod_cast h
      simpa only [zero_sub, abs_neg, Nat.cast_natAbs, Int.cast_abs] using hg1.trans h'
  simpa only [zero_add] using sourcePerturbation_exact_gate tag hg hs hsep htag

private theorem exact_bounded_log_gate {ι : Type*} [Fintype ι] {primes : ι → ℕ}
    {approximation : ι → ℚ} {B gap g shift : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap) (hgap : 0 < gap)
    (hg : g ≤ gap / 2) (z : ι → ℤ) (hz : ∀ i, |(z i : ℝ)| ≤ B) (tag : GateBoundary)
    (hs : |shift| ≤ g / 2)
    (htag : match tag with | .strict => shift < 0 | .weak => 0 < shift) :
    upperCondition tag 0 (mainLogRow (fun i => Real.log (primes i)) z) ↔
      mainLogRow (fun i => (approximation i : ℝ)) z ≤ shift := by
  have hneg : ∀ i, |((-z) i : ℝ)| ≤ B := by
    intro i
    simpa only [Pi.neg_apply, Int.cast_neg, abs_neg] using hz i
  have hs' : |shift| ≤ gap / 2 / 2 := hs.trans (div_le_div_of_nonneg_right hg (by norm_num))
  have h := hagree.exact_signed_gate hgap (-z) hneg tag hs' htag
  change upperCondition tag (mainLogRow (fun i => Real.log (primes i)) (-z)) 0 ↔
    0 ≤ mainLogRow (fun i => (approximation i : ℝ)) (-z) + shift at h
  rw [map_neg, map_neg] at h
  exact (upperCondition_neg_left _ _).trans (h.trans (by constructor <;> intro h <;> linarith))

theorem PrimeLogSignAgreement.mainRootCrossing_exact_signed_gate {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [AddCommGroup X] {primes : ι → ℕ}
    {approximation : ι → ℚ} {B gap g shift : ℝ}
    (hagree : PrimeLogSignAgreement primes approximation B gap) (hgap : 0 < gap)
    (hg : 0 < g) (hg1 : g ≤ 1) (hgg : g ≤ gap / 2)
    (i : ι) (box : {j : ι // j ≠ i} → MainFilterAxis)
    (d z : {j : ι // j ≠ i} → ℤ) (e f n m : ℤ) (x : X)
    (label : SourceRootCrossingRow {j : ι // j ≠ i}) :
    let logs := fun j => Real.log (primes j)
    let code := mainRootCrossingLogValue logs i d z e f n m label
    let tag := sourceRootCrossingBoundary box label
    (∀ j, |(code j : ℝ)| ≤ B) →
    |shift| ≤ g / 2 → (match tag with | .strict => shift < 0 | .weak => 0 < shift) →
    (upperCondition tag 0
      (sourceRootCrossingRaw (logs ∘ Subtype.val) box (logs i) (logs i * f) d e X label
        (((z,n),x),m)) ↔
      (mainRootCrossingAxisValue box z m label : ℝ) +
        mainLogRow (fun j => (approximation j : ℝ)) code ≤ shift) := by
  dsimp only
  intro hcode hs ht
  rw [mainRootCrossingRaw_value]
  cases label with
  | axisLower j =>
    simp only [mainRootCrossingLogValue, map_zero, add_zero] at ⊢
    exact exact_bounded_integer_gate _ _ hg hg1 hs ht
  | axisUpper j =>
    simp only [mainRootCrossingLogValue, map_zero, add_zero] at ⊢
    exact exact_bounded_integer_gate _ _ hg hg1 hs ht
  | logLower =>
    simp only [mainRootCrossingAxisValue, Int.cast_zero, zero_add]
    exact exact_bounded_log_gate hagree hgap hgg _ hcode _ hs ht
  | logUpper =>
    simp only [mainRootCrossingAxisValue, Int.cast_zero, zero_add]
    exact exact_bounded_log_gate hagree hgap hgg _ hcode _ hs ht

theorem main_global_roster_initial_gate_certificate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Finset ℕ} (hp : ∀ j ∈ P, j.Prime) (p : ι ≃ P)
    {Clock : Type*} {cap : ℕ → ℤ} {bands : ℕ} {stepCap : ℤ}
    (own : ι → Clock → ℤ)
    (R : (i : ι) → MainRowChart {j : ι // j ≠ i} cap bands stepCap →
      MainRowReturn {j : ι // j ≠ i} Clock)
    (E : List Clock) (A : (i : ι) → List
      (MainRosterTerm Clock (MainRowChart {j : ι // j ≠ i} cap bands stepCap)))
    (hsupport : ∀ i, ∀ a ∈ A i, a.outerWord.length ≤ E.length ∧ ∀ e ∈ a.outerWord, e ∈ E) :
    let primes := fun j => (p j : ℕ)
    let logs := fun j => Real.log (primes j)
    ∃ c κ : ℝ, 0 < c ∧ 0 < κ ∧ ∀ {H tolerance : ℝ}, 1 ≤ H → 0 < tolerance →
    (∀ i e, e ∈ E → |(own i e : ℝ)| ≤ H) →
    (∀ i s j, |((R i s).source j : ℝ)| ≤ H) →
    (∀ i s, |(own i (R i s).clock : ℝ)| ≤ H) →
    let C : ℝ := ((E.length : ℝ) + 2) * H
    let B := mainGlobalCrossingHeight (Fintype.card ι) C
    ∃ (D : ℕ) (numerator : ι → ℤ), 0 < D ∧
      let gap := c * B ^ (-κ)
      let g := min 1 (gap / 2)
      let approximation := fun j => (numerator j : ℚ) / (D : ℚ)
      0 < g ∧ (D : ℝ) ≤ 1 + max 1 (max tolerance⁻¹ (2 * Fintype.card ι * B / gap)) ∧
      (∀ j, |logs j - (approximation j : ℝ)| ≤ tolerance) ∧
      PrimeLogSignAgreement primes approximation B gap ∧
      ∀ i, ∀ t ∈ forcingRosterActualTerms (own i) (A i),
        ∀ {X : Type*} [AddCommGroup X] (ownIndex : X → ℤ) (x : X) (h m : ℤ)
          (z : {j : ι // j ≠ i} → ℤ), |(ownIndex x : ℝ)| ≤ H → |(h : ℝ)| ≤ H →
          |(m : ℝ)| ≤ H → (∀ j, |(z j : ℝ)| ≤ H) →
          let s := t.2.1
          let d := (R i s).source
          let e := own i (R i s).clock
          let f := t.2.2
          let n := ownIndex x + h
          ∀ label : SourceRootCrossingRow {j : ι // j ≠ i}, ∀ shift : ℝ,
            |shift| ≤ g / 2 →
            (match sourceRootCrossingBoundary s.box label with
              | .strict => shift < 0 | .weak => 0 < shift) →
            ((upperCondition (sourceRootCrossingBoundary s.box label) 0
              (sourceRootCrossingRaw (logs ∘ Subtype.val) s.box (logs i) (logs i * f) d e X label
                (((z,n),x),m))) ↔
              (mainRootCrossingAxisValue s.box z m label : ℝ) +
                mainLogRow (fun j => (approximation j : ℝ))
                   (mainRootCrossingLogValue logs i d z e f n m label) ≤ shift) := by
  let primes := fun j => (p j : ℕ)
  obtain ⟨c,κ,hc,hκ,hsep⟩ := exists_primeLogSeparation
    (p := primes) (fun j => hp _ (p j).property) (Subtype.val_injective.comp p.injective)
  refine ⟨c,κ,hc,hκ,?_⟩
  intro H tolerance hH htol hclock hsrc hown
  let C : ℝ := ((E.length : ℝ) + 2) * H
  let B := mainGlobalCrossingHeight (Fintype.card ι) C
  have hH0 := zero_le_one.trans hH
  have hC2 : 2 * H ≤ C := by
    dsimp [C]
    nlinarith only [mul_nonneg (Nat.cast_nonneg E.length) hH0]
  have hHC : H ≤ C := by linarith only [hC2, hH]
  have hC : 0 ≤ C := hH0.trans hHC
  have hB : 1 ≤ B := by
    unfold B mainGlobalCrossingHeight
    exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)])
      (one_le_pow₀ (by linarith))
  obtain ⟨D,hD,hdup,numerator,happrox,hagree⟩ := hsep.exists_uniform_rationalization hc hB htol
  have hgap : 0 < c * B ^ (-κ) := mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hB) _)
  refine ⟨D,numerator,hD,lt_min zero_lt_one (half_pos hgap),hdup,happrox,hagree,?_⟩
  intro i t ht X _ ownIndex x h m z hx hh hm hz
  dsimp only
  intro label shift hshtag ht'
  have hf := forcingRosterActualTerms_offset_abs_le (own i) E (A i) hH0
    (fun e he => hclock i e he) (hsupport i) t ht
  have hfC : |(t.2.2 : ℝ)| ≤ C := hf.trans (by
    dsimp [C]
    nlinarith only [hH])
  have hn : |((ownIndex x + h : ℤ) : ℝ)| ≤ C := by
    rw [Int.cast_add]
    exact ((abs_add_le _ _).trans (add_le_add hx hh)).trans (by linarith only [hC2])
  apply hagree.mainRootCrossing_exact_signed_gate hgap (lt_min zero_lt_one (half_pos hgap))
    (min_le_left _ _) (min_le_right _ _) i _ _ _ _ _ _ _ x label _ hshtag ht'
  intro j
  exact mainRootCrossingLogValue_height _ i _ z _ _ _ _ hC
    (fun b => (hsrc i t.2.1 b).trans hHC) (fun b => (hz b).trans hHC)
    ((hown i t.2.1).trans hHC) hfC hn (hm.trans hHC) label j



end Erdos269Proof

end
