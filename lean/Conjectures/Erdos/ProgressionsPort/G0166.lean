import Conjectures.Erdos.ProgressionsPort.G0163

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedPhysicalCertifiedRankWitnessLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include bW hC hV in

theorem exists_allocated_physical_certified_rank_witness_law
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (cap : ℕ) (hcap : 0 < cap)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hcapP : (cap : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hcapPs : (cap : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * cap : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (rankC : ℝ)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      (∀ z, Dphysical z ≠ 0 →
        ∀ (primes : Finset ℕ) (hprimes : ∀ p : primes, NeZero p.val), letI := hprimes
          ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
            ∀ hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q,
              coefficientDeckChartEvent U bW b hb o q
                (allocatedChartResiduePrimePowerWitness inactive rankC primes depth q hdiv
                  (fun v => (z v : ZMod q)))
                (affineCoefficientCoverSample U poly hm q (fun k x => (z (k,x) : ℝ))) ↔
              ∀ p : primes, allocatedActualModulusBad inactive spatial kernel block rankC
                (p.val ^ depth p.val) (read z)) ∧
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      ∀ (primes : Finset ℕ) (hprimes : ∀ p : primes, NeZero p.val), letI := hprimes
        ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
        ∀ (_hqcap : q ≤ cap) (_hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q),
        |(∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
            (if ∀ p : primes, allocatedActualModulusBad inactive spatial kernel block
              rankC (p.val ^ depth p.val) (read z) then (1 : ℝ) else 0)) -
          (((selectedResidueSmoothPMF stride cells width hwidth hZ).bind fun z =>
            (allocatedCoefficientIntegerPMF B U b hR hσ S).bind fun a =>
              (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).map
                fun r => decide (∀ p : primes, allocatedActualModulusBad inactive spatial kernel block
                  rankC (p.val ^ depth p.val) (allocatedMixedFullArray (Sum.elim z a)
                    (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)))) true).toReal| ≤
          12 * (2 * δ + ε) := by
  dsimp only
  let : NeZero cap := ⟨hcap.ne'⟩
  let emptyPrimes : Finset ℕ := ∅
  let : ∀ p : emptyPrimes, NeZero p.val := fun p =>
    False.elim (Finset.notMem_empty p.val p.property)
  obtain ⟨hD0, hZ, hDpos, hmass, hlower, hupper, _⟩ :=
    exists_allocated_physical_rank_witness_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall cap hcap hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hcapP hδ hδP μ ν poly hp hm hPs hX hframe hcapPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC emptyPrimes (fun _ => 0) (fun p => False.elim (Finset.notMem_empty p.val p.property))
      width hwidth hwide hfreqPs hmassPs hsmallError
  obtain ⟨read, hread⟩ := exists_allocatedPhysical_integer_rank_read
    B U bW b hb o S hR hσ poly hm inactive spatial kernel block rankC
  refine ⟨hD0, hZ, hDpos, read, fun z => (hread z).1,
    fun z hz => (hread z).2 hz, hmass, hlower, hupper, ?_⟩
  intro primes hprimes
  let := hprimes
  intro depth q hq
  let : NeZero q := ⟨hq.ne'⟩
  intro hqcap hdiv
  have hqP : (q : ℝ) ≤ Real.exp P := (Nat.cast_le.mpr hqcap).trans hcapP
  have hqPs : (q : ℝ) ≤ Real.exp Ps := (Nat.cast_le.mpr hqcap).trans hcapPs
  have hstrideq : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax := fun x =>
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (stride x) hqcap)).trans (hstrideMax x)
  obtain ⟨_, _, _, _, _, _, he⟩ :=
    exists_allocated_physical_rank_witness_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideq H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC primes depth hdiv width hwidth hwide hfreqPs hmassPs hsmallError
  have hevent := selectedResidueDensityPMF_event_congr_of_density_ne_zero
    stride cells width hwidth hZ _ hD0 hDpos _ _
    (fun z hz => (hread z).2 hz primes hprimes depth q hq hdiv)
  rw [hevent] at he
  exact he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedPhysicalRankWitnessLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include bW hC hV in

theorem exists_allocated_physical_rank_witness_law
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (cap : ℕ) (hcap : 0 < cap)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hcapP : (cap : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hcapPs : (cap : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * cap : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (rankC : ℝ)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      ∀ (primes : Finset ℕ) (hprimes : ∀ p : primes, NeZero p.val), letI := hprimes
        ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
        ∀ (_hqcap : q ≤ cap) (_hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q),
        |(∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
            (if ∀ p : primes, allocatedActualModulusBad inactive spatial kernel block
              rankC (p.val ^ depth p.val) (read z) then (1 : ℝ) else 0)) -
          (((selectedResidueSmoothPMF stride cells width hwidth hZ).bind fun z =>
            (allocatedCoefficientIntegerPMF B U b hR hσ S).bind fun a =>
              (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).map
                fun r => decide (∀ p : primes, allocatedActualModulusBad inactive spatial kernel block
                  rankC (p.val ^ depth p.val) (allocatedMixedFullArray (Sum.elim z a)
                    (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)))) true).toReal| ≤
          12 * (2 * δ + ε) := by
  dsimp only
  let : NeZero cap := ⟨hcap.ne'⟩
  let emptyPrimes : Finset ℕ := ∅
  let : ∀ p : emptyPrimes, NeZero p.val := fun p =>
    False.elim (Finset.notMem_empty p.val p.property)
  obtain ⟨hD0, hZ, hDpos, hmass, hlower, hupper, _⟩ :=
    exists_allocated_physical_rank_witness_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall cap hcap hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hcapP hδ hδP μ ν poly hp hm hPs hX hframe hcapPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC emptyPrimes (fun _ => 0) (fun p => False.elim (Finset.notMem_empty p.val p.property))
      width hwidth hwide hfreqPs hmassPs hsmallError
  obtain ⟨read, hnoise, hread⟩ := exists_allocatedPhysical_integer_rank_law
    B U bW b hb o S hR hσ poly hm inactive spatial kernel block rankC stride cells width hwidth
      hZ hD0 hDpos
  refine ⟨hD0, hZ, hDpos, read, hnoise, hmass, hlower, hupper, ?_⟩
  intro primes hprimes
  let := hprimes
  intro depth q hq
  let : NeZero q := ⟨hq.ne'⟩
  intro hqcap hdiv
  have hqP : (q : ℝ) ≤ Real.exp P := (Nat.cast_le.mpr hqcap).trans hcapP
  have hqPs : (q : ℝ) ≤ Real.exp Ps := (Nat.cast_le.mpr hqcap).trans hcapPs
  have hstrideq : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax := fun x =>
    (Nat.cast_le.mpr (Nat.mul_le_mul_left (stride x) hqcap)).trans (hstrideMax x)
  obtain ⟨_, _, _, _, _, _, he⟩ :=
    exists_allocated_physical_rank_witness_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideq H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC primes depth hdiv width hwidth hwide hfreqPs hmassPs hsmallError
  rw [hread primes hprimes depth q hq hdiv] at he
  exact he

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedCertifiedPhysicalBadProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators Classical

theorem selectedResidueDensityPMF_stride_quantitative_badPrimeProduct
    {K I : Type*} [Fintype K] [Fintype I]
    (modulus : I → ℕ) (G : Finset (ColumnResiduePattern K I modulus))
    (V : K × I → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' x, selectedResidueSmoothWeight modulus G V x)
    (D : (K × I → ℤ) → ℝ) (hD0 : ∀ x, 0 ≤ D x)
    (hD : 0 < selectedResidueDensityMass modulus G V D)
    (S : Finset ℕ) (A : ℕ → ℕ) (bad : ℕ → ℕ → (K × I → ℤ) → Prop)
    {stride Qs Q : ℕ} (hstride : 0 < stride)
    (hprime : ∀ p ∈ S, p.Prime) (hQs : 2 ≤ Qs)
    (hQ : 1 ≤ Q) (hdepth : ∀ p ∈ S, p ^ A p ≤ Q)
    {E Vlog : ℝ} (hE : 0 ≤ E) (hVlog : 0 ≤ Vlog) (hQexp : (Q : ℝ) ≤ Real.exp Vlog)
    (hjoint :
      let R := quantitativeBadPrimeRadius E
      let η := Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))
      ∀ (T : Finset ℕ), T ⊆ S → ∀ a : ℕ → ℕ,
        (∀ p ∈ T, 0 < a p ∧ a p ≤ A p ∧ Qs ≤ p ^ a p ∧
          2 * stride.factorization p < a p) →
        (∏ p ∈ T, p ^ a p) ≤ max Q (R ^ 2) →
        (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
          (if ∀ p ∈ T, bad p (a p) x then 1 else 0)) ≤
          1 / ((∏ p ∈ T, p ^ a p : ℕ) : ℝ) ^ 10 + η) :
    let R := quantitativeBadPrimeRadius E
    let η := Real.exp (-E) / (2 * ((Q : ℝ) + (R : ℝ) ^ 2))
    0 < R ∧ (R : ℝ) ≤ Real.exp (E + 3) ∧ 0 < η ∧
      ((max Q (R ^ 2) : ℕ) : ℝ) ≤ Real.exp (Vlog + 2 * E + 6) ∧
      η⁻¹ ≤ Real.exp (Vlog + 3 * E + 8) ∧
      (∑' x, (selectedResidueDensityPMF modulus G V hV hZ D hD0 hD x).toReal *
        (if stride ^ 2 * (smallPrimePowerCorrection Qs * R) <
          ∏ p ∈ S, p ^ largestTestedBadDepth A bad p x then 1 else 0)) ≤ Real.exp (-E) := by
  obtain ⟨hR, hRexp, _⟩ := quantitativeBadPrimeRadius_bounds hE
  obtain ⟨hη, herror⟩ := quantitativeBadPrimeRadius_error hE Q hQ
  obtain ⟨hwitness, haccuracy⟩ := quantitativeBadPrimeRadius_witness_budget hE hVlog Q hQexp
  refine ⟨hR, hRexp, hη, hwitness, ?_, ?_⟩
  · simpa only [one_div] using haccuracy
  · exact (selectedResidueDensityPMF_stride_badPrimeProduct
      modulus G V hV hZ D hD0 hD S A bad hstride hprime hQs hQ hR hdepth hη.le hjoint).trans herror

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

variable (Elog Vlog : ℝ) (Q : ℕ)
local notation "κ" => physicalBadProductAccuracy Elog Vlog
local notation "Rbad" => quantitativeBadPrimeRadius Elog
local notation "cap" => (max Q (Rbad ^ 2) : ℕ)
local notation "inactive" => allocatedGridAxis (I := I) U b S.value

include bW hC hV in

theorem exists_allocated_physical_certified_bad_product
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog)
    (hmpos : 0 < m)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    {P : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hbudgetP : Vlog + 3 * Elog + 16 ≤ P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hbudgetPs : Vlog + 3 * Elog + 16 ≤ Ps)
    (hρ : 0 < ρ) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * cap : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    {L D : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (rankC : ℝ) (hrankC : 0 ≤ rankC)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    (hL : ⌈2 * (rankC + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride width z)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ) ≤
      allocatedSpatialRankSelectedWidth B U b S spatial stride width j)
    (hresidueError : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ) /
      allocatedSpatialRankSelectedWidth B U b S spatial stride width j) ≤ κ) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      (∀ z, Dphysical z ≠ 0 →
        ∀ (primes : Finset ℕ) (hne : ∀ p : primes, NeZero p.val),
          letI := hne
          ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q),
            letI : NeZero q := ⟨hq.ne'⟩
            ∀ hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q,
              coefficientDeckChartEvent U bW b hb o q
                (allocatedChartResiduePrimePowerWitness inactive rankC primes depth q hdiv
                  (fun v => (z v : ZMod q)))
                (affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))) ↔
              ∀ p : primes, allocatedActualModulusBad inactive spatial kernel block rankC
                (p.val ^ depth p.val) (read z)) ∧
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 3 * κ ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      0 < Rbad ∧ (Rbad : ℝ) ≤ Real.exp (Elog + 3) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
          (∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
            (if (∏ x, stride x) ^ 2 *
              (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * Rbad) <
                ∏ p ∈ primes, p ^ largestTestedBadDepth depth
                  (fun p a z => allocatedActualPrimeBad inactive spatial kernel block primes rankC p a (read z)) p z
              then (1 : ℝ) else 0)) ≤ Real.exp (-Elog) := by
  dsimp only
  obtain ⟨hκ, hκinv, hsmallError, _, herrors⟩ :=
    physicalBadProductAccuracy_budget hElog hVlog Q hQ hQexp
  obtain ⟨hcapexp, _⟩ := quantitativeBadPrimeRadius_witness_budget hElog hVlog Q hQexp
  have hcap : 0 < cap := lt_of_lt_of_le (by omega : 0 < Q) (le_max_left _ _)
  have hcapP : (cap : ℝ) ≤ Real.exp P := hcapexp.trans
    (Real.exp_le_exp.mpr (by linarith))
  have hcapPs : (cap : ℝ) ≤ Real.exp Ps := hcapexp.trans
    (Real.exp_le_exp.mpr (by linarith))
  have hκP : κ⁻¹ ≤ Real.exp P := by rw [hκinv]; exact Real.exp_le_exp.mpr hbudgetP
  have hκPs : 1 / κ ≤ Real.exp Ps := by
    rw [one_div, hκinv]; exact Real.exp_le_exp.mpr hbudgetPs
  obtain ⟨hD0, hZ, hDpos, read, hnoise, hread, hmass, hlower, hupper, hcompare⟩ :=
    exists_allocated_physical_certified_rank_witness_law B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall cap hcap hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hcapP hκ hκP μ ν poly hp hm hPs hX hframe hcapPs hκ hρ hκPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC width hwidth hwide hfreqPs hmassPs hsmallError
  have hRbad := quantitativeBadPrimeRadius_bounds hElog
  refine ⟨hD0, hZ, hDpos, read, hnoise, hread, ?_, hlower, hupper, hRbad.1, hRbad.2.1, ?_⟩
  · linarith
  intro primes hprime
  let : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
  intro depth hdepth
  let bad := fun p a z => allocatedActualPrimeBad inactive spatial kernel block primes rankC p a (read z)
  have hstrideprod : 0 < ∏ x, stride x := Finset.prod_pos (fun x _ => hstride x)
  apply (selectedResidueDensityPMF_stride_quantitative_badPrimeProduct stride cells width hwidth
    hZ _ hD0 hDpos primes depth bad hstrideprod hprime
    (modularCoefficientPrimeThreshold_two_le m) hQ hdepth hElog hVlog hQexp ?_).2.2.2.2.2
  dsimp only
  intro T hT a ha hbound
  let hTprime : ∀ p ∈ T, p.Prime := fun p hp => hprime p (hT hp)
  let hTne : ∀ p : T, NeZero p.val := fun p => ⟨(hTprime p.val p.property).ne_zero⟩
  let := hTne
  let M : ℕ := ∏ p ∈ T, p ^ a p
  have hM : 0 < M := Finset.prod_pos (fun p hp => pow_pos (hTprime p hp).pos _)
  let : NeZero M := ⟨hM.ne'⟩
  have hdiv : ∀ p : T, p.val ^ a p.val ∣ M :=
    fun p => Finset.dvd_prod_of_mem (fun p => p ^ a p) p.property
  have hprod : (∏ p : T, p.val ^ a p.val) = M := by
    exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => p ^ a p)).symm
  have hMbound : (M : ℝ) ≤ cap := Nat.cast_le.mpr hbound
  have hlargeM : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p.val) ≤ allocatedSpatialRankSelectedWidth B U b S spatial stride width j := by
    intro j
    rw [hprod]
    exact (mul_le_mul_of_nonneg_left hMbound (by positivity)).trans (hlarge j)
  have hreference := allocatedSpatialRank_reference_event (N := M) B U b hR hσ S spatial kernel block
    hmpos stride hstride cells width hwidth hZ hscale T a hTprime
    (fun p hp => hdiv ⟨p,hp⟩) (fun p hp => (ha p hp).1)
    (fun p hp x => column_stride_depth_le_of_product_stride stride hstride (ha p hp).2.2.2 x)
    hD hrankC hL (fun p hp => (ha p hp).2.2.1) hlargeM
  have hsum : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p.val) / allocatedSpatialRankSelectedWidth B U b S spatial stride width j) ≤ κ := by
    apply le_trans (Finset.sum_le_sum (fun j _ => ?_)) hresidueError
    rw [hprod]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMbound (by positivity))
      ((by positivity : (0 : ℝ) ≤ 8 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ)).trans (hlarge j))
  have hc := hcompare T hTne a M hM hbound hdiv
  have hevent (z) : (∀ p ∈ T, bad p (a p) z) ↔
      ∀ p : T, allocatedActualModulusBad inactive spatial kernel block rankC (p.val ^ a p.val) (read z) := by
    constructor
    · intro h p
      obtain ⟨_, hh⟩ := h p.val p.property
      exact hh
    · intro h p hp
      exact ⟨hT hp, h ⟨p,hp⟩⟩
  simp_rw [hevent]
  rw [hprod] at hreference hsum
  have hup := (abs_le.mp hc).2
  dsimp only [M] at hreference
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

variable (Elog Vlog : ℝ) (Q : ℕ)
local notation "κ" => physicalBadProductAccuracy Elog Vlog
local notation "Rbad" => quantitativeBadPrimeRadius Elog
local notation "cap" => (max Q (Rbad ^ 2) : ℕ)
local notation "inactive" => allocatedShortAxis (I := I) U b S.value

include bW hC hV in

theorem exists_allocated_short_physical_certified_bad_product
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog)
    (hmpos : 0 < m)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    {P : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hbudgetP : Vlog + 3 * Elog + 16 ≤ P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hbudgetPs : Vlog + 3 * Elog + 16 ≤ Ps)
    (hρ : 0 < ρ) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * cap : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    {L D : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (rankC : ℝ) (hrankC : 0 ≤ rankC)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    (hL : ⌈2 * (rankC + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride width z)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ) ≤
      allocatedShortRankSelectedWidth B U b S spatial stride width j)
    (hresidueError : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ) /
      allocatedShortRankSelectedWidth B U b S spatial stride width j) ≤ κ) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
    ∃ read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I E n B → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      (∀ z, Dphysical z ≠ 0 →
        ∀ (primes : Finset ℕ) (hne : ∀ p : primes, NeZero p.val),
          letI := hne
          ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q),
            letI : NeZero q := ⟨hq.ne'⟩
            ∀ hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q,
              coefficientDeckChartEvent U bW b hb o q
                (allocatedChartResiduePrimePowerWitness inactive rankC primes depth q hdiv
                  (fun v => (z v : ZMod q)))
                (affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))) ↔
              ∀ p : primes, allocatedActualModulusBad inactive spatial kernel block rankC
                (p.val ^ depth p.val) (read z)) ∧
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 3 * κ ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      0 < Rbad ∧ (Rbad : ℝ) ≤ Real.exp (Elog + 3) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
          (∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
            (if (∏ x, stride x) ^ 2 *
              (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * Rbad) <
                ∏ p ∈ primes, p ^ largestTestedBadDepth depth
                  (fun p a z => allocatedActualPrimeBad inactive spatial kernel block primes rankC p a (read z)) p z
              then (1 : ℝ) else 0)) ≤ Real.exp (-Elog) := by
  dsimp only
  obtain ⟨hκ, hκinv, hsmallError, _, herrors⟩ :=
    physicalBadProductAccuracy_budget hElog hVlog Q hQ hQexp
  obtain ⟨hcapexp, _⟩ := quantitativeBadPrimeRadius_witness_budget hElog hVlog Q hQexp
  have hcap : 0 < cap := lt_of_lt_of_le (by omega : 0 < Q) (le_max_left _ _)
  have hcapP : (cap : ℝ) ≤ Real.exp P := hcapexp.trans
    (Real.exp_le_exp.mpr (by linarith))
  have hcapPs : (cap : ℝ) ≤ Real.exp Ps := hcapexp.trans
    (Real.exp_le_exp.mpr (by linarith))
  have hκP : κ⁻¹ ≤ Real.exp P := by rw [hκinv]; exact Real.exp_le_exp.mpr hbudgetP
  have hκPs : 1 / κ ≤ Real.exp Ps := by
    rw [one_div, hκinv]; exact Real.exp_le_exp.mpr hbudgetPs
  obtain ⟨hD0, hZ, hDpos, read, hnoise, hread, hmass, hlower, hupper, hcompare⟩ :=
    exists_allocated_physical_certified_rank_witness_law B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall cap hcap hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hcapP hκ hκP μ ν poly hp hm hPs hX hframe hcapPs hκ hρ hκPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells inactive spatial kernel block
      rankC width hwidth hwide hfreqPs hmassPs hsmallError
  have hRbad := quantitativeBadPrimeRadius_bounds hElog
  refine ⟨hD0, hZ, hDpos, read, hnoise, hread, ?_, hlower, hupper, hRbad.1, hRbad.2.1, ?_⟩
  · linarith
  intro primes hprime
  let : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
  intro depth hdepth
  let bad := fun p a z => allocatedActualPrimeBad inactive spatial kernel block primes rankC p a (read z)
  have hstrideprod : 0 < ∏ x, stride x := Finset.prod_pos (fun x _ => hstride x)
  apply (selectedResidueDensityPMF_stride_quantitative_badPrimeProduct stride cells width hwidth
    hZ _ hD0 hDpos primes depth bad hstrideprod hprime
    (modularCoefficientPrimeThreshold_two_le m) hQ hdepth hElog hVlog hQexp ?_).2.2.2.2.2
  dsimp only
  intro T hT a ha hbound
  let hTprime : ∀ p ∈ T, p.Prime := fun p hp => hprime p (hT hp)
  let hTne : ∀ p : T, NeZero p.val := fun p => ⟨(hTprime p.val p.property).ne_zero⟩
  let := hTne
  let M : ℕ := ∏ p ∈ T, p ^ a p
  have hM : 0 < M := Finset.prod_pos (fun p hp => pow_pos (hTprime p hp).pos _)
  let : NeZero M := ⟨hM.ne'⟩
  have hdiv : ∀ p : T, p.val ^ a p.val ∣ M :=
    fun p => Finset.dvd_prod_of_mem (fun p => p ^ a p) p.property
  have hprod : (∏ p : T, p.val ^ a p.val) = M := by
    exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => p ^ a p)).symm
  have hMbound : (M : ℝ) ≤ cap := Nat.cast_le.mpr hbound
  have hlargeM : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p.val) ≤ allocatedShortRankSelectedWidth B U b S spatial stride width j := by
    intro j
    rw [hprod]
    exact (mul_le_mul_of_nonneg_left hMbound (by positivity)).trans (hlarge j)
  have hreference := allocatedShortRank_reference_event (N := M) B U b hR hσ S spatial kernel block
    hmpos stride hstride cells width hwidth hZ hscale T a hTprime
    (fun p hp => hdiv ⟨p,hp⟩) (fun p hp => (ha p hp).1)
    (fun p hp x => column_stride_depth_le_of_product_stride stride hstride (ha p hp).2.2.2 x)
    hD hrankC hL (fun p hp => (ha p hp).2.2.1) hlargeM
  have hsum : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : T, p.val ^ a p.val) / allocatedShortRankSelectedWidth B U b S spatial stride width j) ≤ κ := by
    apply le_trans (Finset.sum_le_sum (fun j _ => ?_)) hresidueError
    rw [hprod]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMbound (by positivity))
      ((by positivity : (0 : ℝ) ≤ 8 * (probabilityProfileLipschitz : ℝ) * (cap : ℝ)).trans (hlarge j))
  have hc := hcompare T hTne a M hM hbound hdiv
  have hevent (z) : (∀ p ∈ T, bad p (a p) z) ↔
      ∀ p : T, allocatedActualModulusBad inactive spatial kernel block rankC (p.val ^ a p.val) (read z) := by
    constructor
    · intro h p
      obtain ⟨_, hh⟩ := h p.val p.property
      exact hh
    · intro h p hp
      exact ⟨hT hp, h ⟨p,hp⟩⟩
  simp_rw [hevent]
  rw [hprod] at hreference hsum
  have hup := (abs_le.mp hc).2
  dsimp only [M] at hreference
  linarith

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m nX M : ℕ} {X₀ J₀ : Type} (prep : RankPreparationFamily X₀ J₀ m)
variable {E : Fin m → Type} [∀ j, Fintype (E j)]
variable [∀ j : Fin m, DecidableEq (RankPreparationLayer.Coord (prep j))]
variable (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale
  (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
  (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
  (J := fun j : Fin m => RankPreparationLayer.Coord (prep j))
  (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

variable (Elog Vlog : ℝ) (Q : ℕ)

include bW hC hV in

theorem exists_prepared_certified_physical_bad_product
    (hElog : 0 ≤ Elog) (hVlog : 0 ≤ Vlog) (hQ : 1 ≤ Q)
    (hQexp : (Q : ℝ) ≤ Real.exp Vlog)
    (hmpos : 0 < m) (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card ((PreparedSamplerContinuous prep) j) : ℝ) + 1) * R j ≤ 1/4)
    {P : ℝ} (hP : 0 ≤ P)
    (hprimitive : (((((m + 1) * ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) + 1) ^ m : ℕ)) + (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) : ℕ) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hbudgetP : Vlog + 3 * Elog + 16 ≤ P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (((fun j : Fin m => RankPreparationLayer.Coord (prep j))) j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (((fun j : Fin m => RankPreparationLayer.Coord (prep j))) j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (((fun j : Fin m => RankPreparationLayer.Coord (prep j))) j → ℝ))
    (hp : ∀ j, DegreeLE (1 : Fin nX → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hframePrimitive : ((((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) + 1) * nX : ℕ) : ℝ) ≤ Ps)
    (hbudgetPs : Vlog + 3 * Elog + 16 ≤ Ps)
    (hρ : 0 < ρ) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : Fin nX → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * ((max Q ((quantitativeBadPrimeRadius Elog) ^ 2) : ℕ)) : ℕ) : ℝ) ≤ Smax)
    (H : Fin nX → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))))) (Fin nX) stride))
    (hcells : cells.Nonempty)
    (width : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (b j) i →
      8 * (probabilityProfileLipschitz : ℝ) * (physicalBadProductGap (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) Elog Vlog Q) ≤
        (layerSamplerGapWidth (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) R ⟨j,i⟩ / 2) *
          ((basisAxisScale (b j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hPPS : P ≤ Ps) (hWlog : 2 * P + 2 * Vlog + 5 * Elog + 24 ≤ Ps) :
    let Dphysical := fun z : Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ =>
      allocatedCoefficientDensity (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
    ∃ read : (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX → ℤ) →
        AllocatedActualCoefficientIndex (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (Fin nX) (PreparedSamplerContinuous prep) E (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) → ℤ,
      (∀ z, allocatedReadNoise (read z) = z) ∧
      (∀ z, Dphysical z ≠ 0 →
        ∀ (primes : Finset ℕ) (hne : ∀ p : primes, NeZero p.val),
          letI := hne
          ∀ (depth : ℕ → ℕ) (q : ℕ) (hq : 0 < q),
            letI : NeZero q := ⟨hq.ne'⟩
            ∀ hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q,
              coefficientDeckChartEvent U bW b hb o q
                (allocatedChartResiduePrimePowerWitness (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value) ((modularInitialRankStrength m (nX + m * M) : ℝ)) primes depth q hdiv
                  (fun v => (z v : ZMod q)))
                (affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))) ↔
              ∀ p : primes, allocatedActualModulusBad (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value)) ((modularInitialRankStrength m (nX + m * M) : ℝ))
                (p.val ^ depth p.val) (read z)) ∧
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 3 * (physicalBadProductAccuracy Elog Vlog) ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      0 < (quantitativeBadPrimeRadius Elog) ∧ ((quantitativeBadPrimeRadius Elog) : ℝ) ≤ Real.exp (Elog + 3) ∧
      ∀ (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime),
        letI : ∀ p : primes, NeZero p.val := fun p => ⟨(hprime p.val p.property).ne_zero⟩
        ∀ (depth : ℕ → ℕ), (∀ p ∈ primes, p ^ depth p ≤ Q) →
          (∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
            (if (∏ x, stride x) ^ 2 *
              (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * (quantitativeBadPrimeRadius Elog)) <
                ∏ p ∈ primes, p ^ largestTestedBadDepth depth
                  (fun p a z => allocatedActualPrimeBad (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value) (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value)) primes ((modularInitialRankStrength m ((nX + m * M : ℕ)) : ℝ)) p a (read z)) p z
              then (1 : ℝ) else 0)) ≤ Real.exp (-Elog) := by
  obtain ⟨hmCount, _, hAllocCount, _, hvCount, hIcount, hnCount, hJcount, hcoeffCount, hframeCount⟩ :=
    preparedBadProduct_input_counts prep (modularInitialBlockCount m (nX + m * M)) nX hCoord
  have hpnum : ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.le_add_left (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) (((m + 1) * ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) + 1) ^ m : ℕ)))).trans hprimitive
  have hcoeff : ((((m + 1) * ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) + 1) ^ m : ℕ)) : ℝ) ≤ P := (Nat.cast_le.mpr (Nat.le_add_right (((m + 1) * ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) + 1) ^ m : ℕ)) (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))))).trans hprimitive
  have hmP : (m : ℝ) ≤ P := (Nat.cast_le.mpr hmCount).trans hpnum
  have hK : (Fintype.card (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) : ℝ) ≤ P :=
    (Nat.cast_le.mpr hvCount).trans hpnum
  have hI : ∀ j, (Fintype.card ((PreparedSamplerContinuous prep) j) : ℝ) ≤ P := fun j => (Nat.cast_le.mpr (hIcount j)).trans hpnum
  have hn : ∀ j, ((preparedSamplerTransverse prep) j : ℝ) ≤ P := fun j => (Nat.cast_le.mpr (hnCount j)).trans hpnum
  have hJ : ∀ j, (Fintype.card (((fun j : Fin m => RankPreparationLayer.Coord (prep j))) j) : ℝ) ≤ P := fun j => (Nat.cast_le.mpr (hJcount j)).trans hpnum
  have hcount : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (j.val+1)) : ℝ) ≤ P :=
    fun j => (Nat.cast_le.mpr (hcoeffCount j)).trans hcoeff
  have hframe : (Fintype.card (Option (LayerSamplerVariables (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))) (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) × Fin nX) : ℝ) ≤ Ps :=
    (Nat.cast_le.mpr hframeCount).trans hframePrimitive
  have hX : (Fintype.card (Fin nX) : ℝ) ≤ Ps := by
    simp only [Fintype.card_fin]
    apply le_trans (Nat.cast_le.mpr ?_) hframePrimitive
    nlinarith
  obtain ⟨hrankC, hD, hL⟩ := preparedInitialRank_parameters prep U o bW nX M hCoord hmpos
  obtain ⟨hWone, hcapW, hWbudget⟩ := physicalBadProductGap_budget (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) hElog hVlog Q hQ hQexp
  have hκ := physicalBadProductAccuracy_pos Elog Vlog
  have hDalloc : ((nX + m * M : ℕ)) ≤ (modularInitialBlockCount m (nX + m * M)) := by
    unfold modularInitialBlockCount
    have hpow : 0 < (2 : ℕ) ^ m := pow_pos (by norm_num) m
    calc
      nX + m * M ≤ modularInitialRankStrength m (nX + m * M) + (nX + m * M) + 10 := by omega
      _ ≤ 2 ^ m * (modularInitialRankStrength m (nX + m * M) + (nX + m * M) + 10) :=
        Nat.le_mul_of_pos_left _ hpow
      _ ≤ _ := Nat.le_succ _
  have hNsq : (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) ≤ (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) * (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) := Nat.mul_le_mul hAllocCount (hDalloc.trans hAllocCount)
  have hpnumExp : ((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) : ℝ) ≤ Real.exp P := hpnum.trans (by linarith [Real.add_one_le_exp P])
  have hNexp : ((((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) : ℝ) ≤ Real.exp (2 * P) := by
    have hh := mul_le_mul hpnumExp hpnumExp (Nat.cast_nonneg (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M)))) (Real.exp_nonneg P)
    rw [← Real.exp_add] at hh
    have hs : (((enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) * (enlargedPreparedCommonSamplerDimension m M (modularInitialBlockCount m (nX + m * M))) : ℕ) : ℝ) ≤ Real.exp (2 * P) := by
      simpa only [Nat.cast_mul, two_mul] using hh
    exact (Nat.cast_le.mpr hNsq).trans hs
  have hWPs : (physicalBadProductGap (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) Elog Vlog Q) ≤ Real.exp Ps :=
    (physicalBadProductGap_exp_bound (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) hElog hVlog (by positivity : 0 ≤ 2 * P) Q hQexp hNexp).trans
      (Real.exp_le_exp.mpr hWlog)
  have hstrideExp : ∀ x, (stride x : ℝ) ≤ Real.exp Ps := by
    intro x
    apply le_trans _ (hSmaxPs)
    apply le_trans (Nat.cast_le.mpr ?_) (hstrideMax x)
    have hc : 1 ≤ ((max Q ((quantitativeBadPrimeRadius Elog) ^ 2) : ℕ)) := hQ.trans (le_max_left _ _)
    nlinarith
  have hnoiseGap : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) * (physicalBadProductGap (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) Elog Vlog Q) ≤ residueProfileWidth stride width z := by
    intro z
    exact spatial_witness_width_of_exp_size hPs (allocatedMaskedTiltedConstant_ge_two m)
      hρ hρPs (hsize z.2) (hwide z) (by exact_mod_cast hstride z.2) (hstrideExp z.2)
      (hAP.trans (Real.exp_le_exp.mpr hPPS)) (le_trans zero_le_one hWone) hWPs
  have hcap : (0 : ℝ) < (((max Q ((quantitativeBadPrimeRadius Elog) ^ 2) : ℕ)) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < Q) (le_max_left Q ((quantitativeBadPrimeRadius Elog) ^ 2))
  have hcountSmooth := preparedInitialRank_smooth_card_le prep nX M hCoord hmpos (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value)
  have hactualBudget : 2 * (Fintype.card (AllocatedSmoothRankCoefficientIndex (Fin nX) (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value) (modularInitialBlockCount m (nX + m * M))) : ℝ) *
      (((max Q ((quantitativeBadPrimeRadius Elog) ^ 2) : ℕ)) : ℝ) / (physicalBadProductAccuracy Elog Vlog) ≤ (physicalBadProductGap (((modularInitialBlockCount m (nX + m * M)) * ((nX + m * M : ℕ)) : ℕ)) Elog Vlog Q) := by
    apply le_trans _ hWbudget
    apply div_le_div_of_nonneg_right _ hκ.le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcountSmooth) (by norm_num)) hcap.le
  obtain ⟨hlarge, hresidueError⟩ := allocatedSpatialRankSelectedWidth_budget (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b S (preparedInitialRankSpatialEmbedding (m := m) nX M) stride width
    hcap hκ hcapW hprincipal (fun l x => hnoiseGap _) hactualBudget
  have hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride width z := by
    intro z
    calc
      _ = 8 * (probabilityProfileLipschitz : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWone (by positivity)).trans (hnoiseGap z)
  exact exists_allocated_physical_certified_bad_product (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U bW b hb o S C V hC hV Elog Vlog Q
    hElog hVlog hQ hQexp hmpos hR hσ hσ1 Cinv hCinv hchart hsmall hP hmP hK hRP hσP hcount hI hn hJ
    hAP hLP hCP hVP hbudgetP μ ν poly hp hm hPs hX hframe hbudgetPs hρ hρPs stride hstride
    hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells (preparedInitialRankSpatialEmbedding (m := m) nX M) (preparedInitialRankKernelEmbedding (m := m) nX M) (preparedInitialRankPrincipalEmbedding prep nX M (allocatedGridAxis (I := (PreparedSamplerContinuous prep)) U b S.value))
    ((modularInitialRankStrength m ((nX + m * M : ℕ)) : ℝ)) hrankC hD hL width hwidth hwide hfreqPs hmassPs hscale hlarge hresidueError

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedFiberSlicedSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "degree" => layerSamplerDegree I n
local notation "sides" => allocatedPrincipalSides B U basis S
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Input" => PrincipalTupleIndex B degree
local notation "ActiveInput" => PrincipalTupleIndex (fun a : Active => B (Subtype.val a))
  (fun a : Active => degree (Subtype.val a))

variable {keep : G ⊕ PrincipalTupleIndex B (layerSamplerDegree I n) → Prop} [DecidablePred keep]
variable {q : ℕ}
variable (slice : ResidueBoxSlice
  (fun k : {k // keep k} => Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val) q)
variable (hlen : ∀ k, 0 < slice.length k) (fixed : {k // ¬keep k} → ℤ)
variable (hfixed : ∀ k, 0 ≤ fixed k ∧
  fixed k < ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S) k.val : ℕ) : ℤ))
variable (hkernel : ∀ g, keep (Sum.inl g))

include hlen hfixed in
theorem allocatedFiberActiveProgression_contained (j : ActiveInput) :
    integerProgressionSupport (slice.fiberParameterStart fixed (Sum.inr ⟨j.1.val, j.2⟩))
      (ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q) (Sum.inr ⟨j.1.val, j.2⟩) : ℤ)
      (slice.fiberParameterLength (Sum.inr ⟨j.1.val, j.2⟩)) ⊆
        Finset.Ico (0 : ℤ) (S.value : ℤ) := by
  apply integerProgressionSupport_subset_of_fin
  intro t
  have hi := slice.fiberPrincipalParameter_inside hlen fixed hfixed ⟨j.1.val, j.2⟩ t
  simpa only [allocatedPrincipalSides_not_short B U basis S j.1 j.2] using hi

theorem allocatedFiberSliceLaw_sliced_source_complexMean
    (φ : (G → IntegerScalarCubeBox Empty S.value) →
      PrincipalIntegerTuples B degree Empty sides → ℂ) :
    let H := fun j : Input => slice.fiberParameterLength (Sum.inr j)
    let step := fun j : Input => ResidueBoxSlice.fiberParameterStride (keep := keep) (q := q) (Sum.inr j)
    let start := fun j : Input => slice.fiberParameterStart fixed (Sum.inr j)
    let inside := slice.fiberPrincipalParameter_inside hlen fixed hfixed
    let pos := fun j : Input => slice.fiberParameterLength_pos hlen (Sum.inr j)
    let Hactive := principalAxisLength (fun a => ¬short a) H
    let stepActive := principalAxisLength (fun a => ¬short a) step
    let cActive := fun j : ActiveInput => start ⟨j.1.val, j.2⟩
    let hsubset := allocatedFiberActiveProgression_contained B U basis S slice hlen fixed hfixed
    let kernel := FiniteProbabilityWeights.pi (fun g => integerScalarCubeWeights Empty
      (slice.length ⟨Sum.inl g, hkernel g⟩) (hlen ⟨Sum.inl g, hkernel g⟩))
    let active := FiniteProbabilityWeights.pi (fun j : ActiveInput =>
      integerScalarCubeWeights Empty (Hactive j) (pos ⟨j.1.val, j.2⟩))
    let embed := fun (x : ∀ g, IntegerScalarCubeBox Empty (slice.length ⟨Sum.inl g, hkernel g⟩)) g =>
      containedProgressionCubeMap Empty S.value (slice.length ⟨Sum.inl g, hkernel g⟩)
        q (slice.start ⟨Sum.inl g, hkernel g⟩) S.positive
        (slice.fiberKernelProgression_contained hkernel g) (x g)
    (slice.fiberSliceLaw hlen fixed hfixed).complexMean (fun z =>
      φ (kernelZeroTupleFromSumIntegerBox B degree (fun _ : G => S.value) sides z)
        (principalZeroTupleFromSumIntegerBox B degree (fun _ : G => S.value) sides z)) =
      (allocatedInactiveAffineIntervalLaw B U basis S H step start inside pos).complexMean (fun u =>
        kernel.complexMean (fun x => active.complexMean (fun v =>
          φ (embed x) (principalAxisJoin short u
            (allocatedActiveContainedProgression B U basis S stepActive Hactive cActive hsubset v))))) := by
  intro H step start inside pos Hactive stepActive cActive hsubset kernel active embed
  rw [slice.fiberSliceLaw_kernel_principal_source_complexMean hlen fixed hfixed hkernel
    (fun _ => S.positive)]
  have hsubset' (j : ActiveInput) : integerProgressionSupport (cActive j) (stepActive j : ℤ)
      (Hactive j) ⊆ Finset.Ico (0 : ℤ) (principalAxisLength (fun a => ¬short a) sides j : ℤ) := by
    simpa only [cActive, stepActive, Hactive, start, step, H, principalAxisLength,
      allocatedPrincipalSides_not_short B U basis S j.1 j.2]
      using hsubset j
  have hfactor (x : ∀ g, IntegerScalarCubeBox Empty (slice.length ⟨Sum.inl g, hkernel g⟩)) :
      (principalAffineIntervalLaw B degree sides H step start inside pos).complexMean (φ (embed x)) =
      (allocatedInactiveAffineIntervalLaw B U basis S H step start inside pos).complexMean (fun u =>
        active.complexMean (fun v => φ (embed x) (principalAxisJoin short u
          (allocatedActiveContainedProgression B U basis S stepActive Hactive cActive hsubset v)))) := by
    have hh := principalAffineIntervalLaw_axis_contained_complexMean B degree sides H step start
      inside pos short (fun j => allocatedPrincipalSides_pos B U basis S ⟨j.1.val, j.2⟩)
      hsubset' (φ (embed x))
    rw [allocatedActiveContainedTupleMap_eq B U basis S stepActive Hactive cActive hsubset] at hh
    exact hh
  change kernel.complexMean (fun x =>
    (principalAffineIntervalLaw B degree sides H step start inside pos).complexMean (φ (embed x))) = _
  simp_rw [hfactor]
  exact FiniteProbabilityWeights.complexMean_commute kernel
    (allocatedInactiveAffineIntervalLaw B U basis S H step start inside pos) _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.NormalizedLayerScoreStep
noncomputable section
namespace OAI

section

namespace Erdos3.FiniteProgressionPartition

open scoped BigOperators

theorem exists_large_score_cell {N H : ℕ} (P : FiniteProgressionPartition N)
    (hN : 0 < N) (hH : 0 < H) (f B : ℕ → ℝ) (V : P.Label → ℕ → ℝ)
    {b σ ε C : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ) (hC : 0 < C)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ n < N, B n ∈ Set.Icc (0 : ℝ) 1)
    (hsmall : 4 * ε ≤ σ) (hcount : (Fintype.card P.Label : ℝ) * H ≤ C * N)
    (hclose : ∀ i n, n < P.length i → dist (B (P.start i + P.step i * n)) (V i n) ≤ ε)
    (hscore : σ ≤ 𝔼 n : Fin N, (f n.val - b) * B n.val) :
    ∃ i, σ * H / (8 * C) ≤ P.length i ∧
      σ / 2 < 𝔼 n : Fin (P.length i), (f (P.start i + P.step i * n.val) - b) * V i n.val := by
  let : NeZero N := ⟨hN.ne'⟩
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hcost : (Fintype.card P.Label : ℝ) * (σ * H / (8 * C)) / N ≤ σ / 8 := by
    apply (div_le_iff₀ hNR).mpr
    rw [show (Fintype.card P.Label : ℝ) * (σ * H / (8 * C)) =
      ((Fintype.card P.Label : ℝ) * H * σ) / (8 * C) by ring]
    apply (div_le_iff₀ (by positivity : 0 < 8 * C)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hcount hσ.le]
  have hg (n : Fin N) : (f n.val - b) * B n.val ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show f n.val - b ≤ 1 by linarith [(hf n.val n.isLt).2, hb.1])
      (hB n.val n.isLt).1
    nlinarith [(hB n.val n.isLt).2]
  obtain ⟨i, hlarge, hcell⟩ := exists_large_cell_score P.cell
    (fun n => (f n.val - b) * B n.val) (L := σ * H / (8 * C)) (τ := 3 * σ / 4)
    (by positivity) (by positivity) hg hscore (by simp only [Fintype.card_fin]; linarith)
  rw [P.card_cell] at hlarge
  have hlen : 0 < P.length i := by
    have hpos : (0 : ℝ) < σ * H / (8 * C) := by positivity
    have hlenR : (0 : ℝ) < P.length i := hpos.trans_le hlarge
    exact_mod_cast hlenR
  let : NeZero (P.length i) := ⟨hlen.ne'⟩
  have hcell' : 3 * σ / 4 < 𝔼 n : Fin (P.length i),
      (f (P.start i + P.step i * n.val) - b) * B (P.start i + P.step i * n.val) := by
    rw [P.expect_cell i (fun n => (f n - b) * B n)] at hcell
    exact hcell
  have hpoint (n : Fin (P.length i)) := weighted_score_le_of_close
    (hf _ (P.point_lt i n.isLt)) hb (hclose i n.val n.isLt)
  have hmean : (𝔼 n : Fin (P.length i),
      (f (P.start i + P.step i * n.val) - b) * B (P.start i + P.step i * n.val)) ≤
      (𝔼 n : Fin (P.length i), (f (P.start i + P.step i * n.val) - b) * V i n.val) + ε := by
    calc
      _ ≤ 𝔼 n : Fin (P.length i), ((f (P.start i + P.step i * n.val) - b) * V i n.val + ε) :=
        Finset.expect_le_expect fun n _ => hpoint n
      _ = _ := by rw [Finset.expect_add_distrib]; simp
  exact ⟨i, hlarge, by linarith⟩

end Erdos3.FiniteProgressionPartition

end

section

namespace Erdos3

open scoped BigOperators

theorem PolynomialCoordinatePartitionBound.layer_score_step {h p : ℕ} {K : ℝ}
    (hpartition : PolynomialCoordinatePartitionBound.{0} h K p)
    {s D E N H : ℕ} (A : PolynomialPatch Unit s (D + E)) (L : A.LowestLayerModel h)
    (hH : 0 < H) (hscale : K * ((D : ℝ) + 1) ≤ H)
    (hsize : H ^ (p * (D + 1) ^ (2 * h)) ≤ N)
    (hsmall : (2 : ℝ) ^ (h + 1) * ((h : ℝ) / H) < 1)
    (hfreeze : (D : ℝ) * (2 * ((h : ℝ) / H)) < 1 / 12)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b σ : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hσ : 0 < σ)
    (hroom : 8 * (A.kernel.lip : ℝ) * D * h ≤ σ * H)
    (hscore : σ ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ (q a len : ℕ) (F : PolynomialPatch Unit s E), 0 < q ∧
      σ * H / (2 : ℝ) ^ (h + 3) ≤ len ∧ (∀ n < len, a + q * n < N) ∧
      F.kernel.lip = A.kernel.lip ∧ (∀ j, F.weight j = A.weight (j.natAdd D)) ∧
      σ / 2 < 𝔼 n : Fin len, (f (a + q * n.val) - b) * F.value (fun _ => (n.val : ℝ)) := by
  obtain ⟨Q, F, hcount, hproperties⟩ := hpartition.freeze_layer A L hH hscale hsize hsmall hfreeze
  have hN : 0 < N := (pow_pos hH _).trans_le hsize
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  have hcountR : (Fintype.card Q.Label : ℝ) * H ≤ (2 : ℝ) ^ h * N := by exact_mod_cast hcount
  have hroom' : 4 * ((A.kernel.lip : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) ≤ σ := by
    rw [show 4 * ((A.kernel.lip : ℝ) * ((D : ℝ) * (2 * ((h : ℝ) / H)))) =
      (8 * (A.kernel.lip : ℝ) * D * h) / H by ring]
    exact (div_le_iff₀ hHR).mpr hroom
  obtain ⟨i, hlarge, hretained⟩ := Q.exists_large_score_cell hN hH f
    (fun n => A.value (fun _ => (n : ℝ))) (fun i n => (F i).value (fun _ => (n : ℝ)))
    hb hσ (by positivity : 0 < (2 : ℝ) ^ h) hf (fun n _ => A.value_mem_Icc _)
    hroom' hcountR (fun i => (hproperties i).2.2) hscore
  refine ⟨Q.step i, Q.start i, Q.length i, F i, Q.step_pos i, ?_,
    (fun n hn => Q.point_lt i hn), (hproperties i).1, (hproperties i).2.1, hretained⟩
  have heq : (2 : ℝ) ^ (h + 3) = 8 * (2 : ℝ) ^ h := by rw [pow_add]; ring
  simpa only [heq] using hlarge

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ConstructLayerResetScales
noncomputable section
namespace OAI

section

namespace Erdos3

structure LayerResetScales (s r : ℕ) (L : ℝ) where
  threshold : ℕ → ℕ
  cellScale : ℕ → ℕ
  score : ℕ → ℝ
  constant : ℕ → ℝ
  exponent : ℕ → ℕ
  score_pos : ∀ h ≤ s + 1, 0 < score h
  constant_nonneg : ∀ h ≤ s, 0 ≤ constant h
  partition : ∀ h ≤ s, PolynomialCoordinatePartitionBound.{0} h (constant h) (exponent h)
  cell_pos : ∀ h ≤ s, 0 < cellScale h
  scale_bound : ∀ h ≤ s, constant h * ((r : ℝ) + 1) ≤ cellScale h
  power_bound : ∀ h ≤ s, cellScale h ^ (exponent h * (r + 1) ^ (2 * h)) ≤ threshold h
  lift_error : ∀ h ≤ s, (2 : ℝ) ^ (h + 1) * ((h : ℝ) / cellScale h) < 1
  freeze_error : ∀ h ≤ s, (r : ℝ) * (2 * ((h : ℝ) / cellScale h)) < 1 / 12
  score_error : ∀ h ≤ s, 8 * L * r * h ≤ score h * cellScale h
  score_next : ∀ h ≤ s, score (h + 1) ≤ score h / 2
  length_bound : ∀ h ≤ s, (threshold (h + 1) : ℝ) ≤
    score h * cellScale h / (2 : ℝ) ^ (h + 3)

end Erdos3

end

section

namespace Erdos3

def layerResetThreshold (s B T h : ℕ) : ℕ := T ^ ((2 * B) ^ (s + 1 - h))

def layerResetCellScale (s B T h : ℕ) : ℕ := T ^ (2 * (2 * B) ^ (s - h))

@[simp] theorem layerResetThreshold_terminal (s B T : ℕ) :
    layerResetThreshold s B T (s + 1) = T := by simp [layerResetThreshold]

@[simp] theorem layerResetThreshold_initial (s B T : ℕ) :
    layerResetThreshold s B T 1 = T ^ ((2 * B) ^ s) := by simp [layerResetThreshold]

theorem layerResetThreshold_pos {s B T h : ℕ} (hT : 0 < T) :
    0 < layerResetThreshold s B T h := pow_pos hT _

theorem layerResetThreshold_ge {s B T h : ℕ} (hB : 0 < B) (hT : 0 < T) :
    T ≤ layerResetThreshold s B T h := by
  exact (Nat.pow_one T).symm.trans_le
    (Nat.pow_le_pow_right hT (by exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (pow_pos (by omega) _))))

theorem layerResetCellScale_sq {s B T h : ℕ} :
    layerResetCellScale s B T h = (layerResetThreshold s B T (h + 1)) ^ 2 := by
  have heq : s + 1 - (h + 1) = s - h := by omega
  simp only [layerResetCellScale, layerResetThreshold, heq, ← pow_mul]
  congr 1
  omega

theorem layerResetCellScale_ge {s B T h : ℕ} (hB : 0 < B) (hT : 0 < T) :
    T ≤ layerResetCellScale s B T h := by
  rw [layerResetCellScale_sq]
  exact (layerResetThreshold_ge hB hT).trans
    ((Nat.pow_one _).symm.trans_le (Nat.pow_le_pow_right (layerResetThreshold_pos hT) (by omega)))

theorem layerResetCellScale_power {s B T h : ℕ} (hh : h ≤ s) :
    layerResetCellScale s B T h ^ B = layerResetThreshold s B T h := by
  have heq : s + 1 - h = (s - h) + 1 := by omega
  simp only [layerResetCellScale, layerResetThreshold, heq, ← pow_mul, pow_succ]
  congr 1
  ring

theorem layerReset_exponent_polynomial (s p r : ℕ) :
    (2 * (p * (r + 1) ^ (2 * s))) ^ s = (2 * p) ^ s * (r + 1) ^ (2 * s * s) := by
  rw [← mul_assoc, mul_pow, ← pow_mul]

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

namespace LayerResetScales

theorem reset_from {s r : ℕ} {L : ℝ} (S : LayerResetScales s r L)
    (m h : ℕ) (hh : 0 < h) (hlevel : h + m = s + 1)
    {d N : ℕ} (A : PolynomialPatch Unit s d) (hrank : d ≤ r)
    (hlip : (A.kernel.lip : ℝ) ≤ L) (hweight : ∀ i, h ≤ A.weight i)
    (hN : S.threshold h ≤ N) (f : ℕ → ℝ)
    (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hscore : S.score h ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ q a len : ℕ, 0 < q ∧ S.threshold (s + 1) ≤ len ∧
      (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  induction m generalizing h d N f with
  | zero =>
    have heq : h = s + 1 := by omega
    have hd : d = 0 := by
      by_contra hn
      have hi : 0 < d := Nat.pos_of_ne_zero hn
      have hlo := hweight ⟨0, hi⟩
      have hhi := A.weight_le ⟨0, hi⟩
      omega
    subst d
    have hNpos : 0 < N := by
      by_contra hn
      have hz : N = 0 := by omega
      subst N
      have hs := S.score_pos h (by omega)
      have hz : S.score h ≤ 0 := by simpa using hscore
      exact (not_le_of_gt hs) hz
    let : NeZero N := ⟨hNpos.ne'⟩
    have hc : 0 ≤ A.kernel.value 0 := by
      simpa only [PolynomialPatch.value_rank_zero] using (A.value_mem_Icc (fun _ => 0)).1
    have hmean : 0 < (𝔼 n : Fin N, f n.val) - b := by
      have hs := (S.score_pos h (by omega)).trans_le hscore
      simp only [PolynomialPatch.value_rank_zero, ← Finset.expect_mul,
        Finset.expect_sub_distrib, Fintype.expect_const] at hs
      by_contra hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hc)) hs
    refine ⟨1, 0, N, by omega, ?_, ?_, ?_⟩
    · simpa only [heq] using hN
    · intro n hn
      simpa using hn
    · simpa using (show b < 𝔼 n : Fin N, f n.val by linarith)
  | succ m ih =>
    have hhs : h ≤ s := by omega
    obtain ⟨D, hD, hhead, htail⟩ := monotone_weight_layer A.weight A.weight_mono hweight
    obtain ⟨E, rfl⟩ := Nat.exists_eq_add_of_le hD
    have hDr : D ≤ r := by omega
    have hDrR : (D : ℝ) ≤ r := by exact_mod_cast hDr
    have hscale : S.constant h * ((D : ℝ) + 1) ≤ S.cellScale h :=
      (mul_le_mul_of_nonneg_left (by linarith : (D : ℝ) + 1 ≤ r + 1)
        (S.constant_nonneg h hhs)).trans (S.scale_bound h hhs)
    have hsize : S.cellScale h ^ (S.exponent h * (D + 1) ^ (2 * h)) ≤ N := by
      apply le_trans (Nat.pow_le_pow_right (S.cell_pos h hhs)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hDr 1) _)))
      exact (S.power_bound h hhs).trans hN
    have hfreeze : (D : ℝ) * (2 * ((h : ℝ) / S.cellScale h)) < 1 / 12 :=
      (mul_le_mul_of_nonneg_right hDrR (by positivity)).trans_lt (S.freeze_error h hhs)
    have hroom : 8 * (A.kernel.lip : ℝ) * D * h ≤ S.score h * S.cellScale h := by
      apply le_trans _ (S.score_error h hhs)
      have hprod := mul_le_mul hlip hDrR (by positivity : (0 : ℝ) ≤ D)
        (A.kernel.lip.coe_nonneg.trans hlip)
      nlinarith [mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg (α := ℝ) h)]
    let model := A.lowestLayerModel hh (fun i => hhead (i.castAdd E) i.isLt)
    obtain ⟨q, a, len, F, hq, hlen, hin, hFlip, hFw, hretained⟩ :=
      (S.partition h hhs).layer_score_step A model (S.cell_pos h hhs) hscale hsize
        (S.lift_error h hhs) hfreeze f hf hb (S.score_pos h (by omega)) hroom hscore
    have hnext : S.threshold (h + 1) ≤ len := by
      exact_mod_cast (S.length_bound h hhs).trans hlen
    have hw : ∀ i, h + 1 ≤ F.weight i := by
      intro i
      rw [hFw]
      exact htail _ (by simp)
    obtain ⟨q', a', len', hq', hlen', hin', hdense⟩ := ih (h + 1) (by omega) (by omega)
      F (by omega) (by simpa only [hFlip] using hlip) hw hnext
      (fun n => f (a + q * n)) (fun n hn => hf _ (hin n hn))
      ((S.score_next h hhs).trans hretained.le)
    refine ⟨q * q', a + q * a', len', Nat.mul_pos hq hq', hlen', ?_, ?_⟩
    · intro n hn
      convert hin (a' + q' * n) (hin' n hn) using 1
      ring
    · convert hdense using 1
      congr 1
      funext n
      congr 1
      ring

theorem density_increment {s r : ℕ} {L : ℝ} (S : LayerResetScales s r L)
    {d N : ℕ} (A : PolynomialPatch Unit s d) (hrank : d ≤ r)
    (hlip : (A.kernel.lip : ℝ) ≤ L) (hN : S.threshold 1 ≤ N)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hscore : S.score 1 ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) :
    ∃ q a len : ℕ, 0 < q ∧ S.threshold (s + 1) ≤ len ∧
      (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) :=
  S.reset_from s 1 (by omega) (by omega) A hrank hlip A.weight_pos hN f hf hb hscore

end LayerResetScales
end Erdos3

end

section

namespace Erdos3

noncomputable def powerLayerResetScales {s r T p : ℕ} {K L σ : ℝ}
    (hp : 0 < p) (hK : 0 ≤ K) (hL : 0 ≤ L) (hT : 0 < T) (hσ : 0 < σ)
    (hpartition : ∀ h ≤ s, PolynomialCoordinatePartitionBound.{0} h K p)
    (hscale : K * ((r : ℝ) + 1) ≤ T)
    (hlift : (2 : ℝ) ^ (s + 1) * s < T)
    (hfreeze : 24 * (r : ℝ) * s < T)
    (hroom : 8 * L * r * s * (2 : ℝ) ^ s ≤ σ * T)
    (hlength : (2 : ℝ) ^ (2 * s + 3) ≤ σ * T) : LayerResetScales s r L := by
  let B := p * (r + 1) ^ (2 * s)
  have hB : 0 < B := Nat.mul_pos hp (pow_pos (by omega) _)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hge (h : ℕ) : (T : ℝ) ≤ layerResetCellScale s B T h := by
    exact_mod_cast layerResetCellScale_ge (h := h) hB hT
  have hcell (h : ℕ) : (0 : ℝ) < layerResetCellScale s B T h := hT0.trans_le (hge h)
  have hprod (h : ℕ) (hh : h ≤ s) (x : ℝ) (hx : (T : ℝ) ≤ x) :
      σ * T / (2 : ℝ) ^ s ≤ (σ / (2 : ℝ) ^ h) * x := by
    have hdiv : σ / (2 : ℝ) ^ s ≤ σ / (2 : ℝ) ^ h :=
      div_le_div_of_nonneg_left hσ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) hh)
    calc
      _ = (σ / (2 : ℝ) ^ s) * T := by ring
      _ ≤ _ := mul_le_mul hdiv hx hT0.le (by positivity)
  refine {
    threshold := layerResetThreshold s B T
    cellScale := layerResetCellScale s B T
    score := fun h => σ / (2 : ℝ) ^ h
    constant := fun _ => K
    exponent := fun _ => p
    score_pos := fun h _ => div_pos hσ (by positivity)
    constant_nonneg := fun _ _ => hK
    partition := hpartition
    cell_pos := fun h _ => hT.trans_le (layerResetCellScale_ge hB hT)
    scale_bound := fun h _ => hscale.trans (hge h)
    power_bound := ?_
    lift_error := ?_
    freeze_error := ?_
    score_error := ?_
    score_next := ?_
    length_bound := ?_
  }
  · intro h hh
    have he : p * (r + 1) ^ (2 * h) ≤ B :=
      Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.pow_le_pow_right (hT.trans_le (layerResetCellScale_ge hB hT)) he).trans_eq
      (layerResetCellScale_power hh)
  · intro h hh
    rw [← mul_div_assoc]
    apply (div_lt_one (hcell h)).mpr
    calc
      _ ≤ (2 : ℝ) ^ (s + 1) * s := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by omega)) (by exact_mod_cast hh)
        (by positivity) (by positivity)
      _ < T := hlift
      _ ≤ _ := hge h
  · intro h hh
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 12)).mpr
    rw [show (r : ℝ) * (2 * ((h : ℝ) / layerResetCellScale s B T h)) * 12 =
      (24 * r * h) / layerResetCellScale s B T h by ring]
    apply (div_lt_one (hcell h)).mpr
    calc
      _ ≤ 24 * (r : ℝ) * s := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
      _ < T := hfreeze
      _ ≤ _ := hge h
  · intro h hh
    calc
      _ ≤ 8 * L * r * s := mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)
      _ ≤ σ * T / (2 : ℝ) ^ s := (le_div_iff₀ (by positivity)).mpr hroom
      _ ≤ _ := hprod h hh _ (hge h)
  · intro h _
    simp only [pow_succ, div_div]
    exact le_rfl
  · intro h hh
    let A := layerResetThreshold s B T (h + 1)
    have hA : (T : ℝ) ≤ A := by exact_mod_cast layerResetThreshold_ge (h := h + 1) hB hT
    have hc : (2 : ℝ) ^ (h + 3) ≤ (σ / (2 : ℝ) ^ h) * A := by
      calc
        _ ≤ (2 : ℝ) ^ (s + 3) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ σ * T / (2 : ℝ) ^ s := by
          apply (le_div_iff₀ (by positivity)).mpr
          simpa only [← pow_add, show s + 3 + s = 2 * s + 3 by omega] using hlength
        _ ≤ _ := hprod h hh _ hA
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (h + 3))).mpr
    rw [layerResetCellScale_sq, Nat.cast_pow]
    change (A : ℝ) * 2 ^ (h + 3) ≤ (σ / 2 ^ h) * A ^ 2
    nlinarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) A)]

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialPatchDensityIncrement
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_patch_density_increment (s : ℕ) :
    ∃ (K : ℝ) (p : ℕ), 1 ≤ K ∧ 0 < p ∧
      ∀ (d N T : ℕ) (A : PolynomialPatch Unit s d), 0 < T →
        K * ((d : ℝ) + 1) ≤ T →
        (2 : ℝ) ^ (s + 1) * s < T → 24 * (d : ℝ) * s < T →
        T ^ ((2 * p) ^ s * (d + 1) ^ (2 * s * s)) ≤ N →
        ∀ f : ℕ → ℝ, (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        8 * (A.kernel.lip : ℝ) * d * s * (2 : ℝ) ^ s ≤ σ * T →
        (2 : ℝ) ^ (2 * s + 3) ≤ σ * T →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨K, p, hK, hp, hpartition⟩ := exists_uniform_coordinate_partition_bound.{0} s
  refine ⟨K, p, hK, hp, ?_⟩
  intro d N T A hT hscale hlift hfreeze hsize f hf b σ hb hσ hroom hlength hscore
  let S := powerLayerResetScales hp (by linarith : 0 ≤ K) A.kernel.lip.coe_nonneg
    hT hσ hpartition hscale hlift hfreeze hroom hlength
  have hN : S.threshold 1 ≤ N := by
    change T ^ ((2 * (p * (d + 1) ^ (2 * s))) ^ s) ≤ N
    rw [layerReset_exponent_polynomial]
    exact hsize
  have hs : S.score 1 ≤ 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ)) := by
    change σ / (2 : ℝ) ^ 1 ≤ _
    exact (div_le_self hσ.le (by norm_num)).trans hscore
  obtain ⟨q, a, len, hq, hlen, hin, hdense⟩ := S.density_increment A le_rfl le_rfl hN f hf hb hs
  change layerResetThreshold s (p * (d + 1) ^ (2 * s)) T (s + 1) ≤ len at hlen
  rw [layerResetThreshold_terminal] at hlen
  exact ⟨q, a, len, hq, hlen, hin, hdense⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PatchResetBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_patch_reset_budget (s : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (d T : ℕ) (L σ : ℝ), 0 ≤ L → 0 < σ → σ ≤ 1 →
      C * ((d : ℝ) + 1) * (L + 1) ≤ σ * T →
      0 < T ∧ K * ((d : ℝ) + 1) ≤ T ∧
      (2 : ℝ) ^ (s + 1) * s < T ∧ 24 * (d : ℝ) * s < T ∧
      8 * L * d * s * (2 : ℝ) ^ s ≤ σ * T ∧
      (2 : ℝ) ^ (2 * s + 3) ≤ σ * T := by
  let C := 2 * (K + (2 : ℝ) ^ (s + 1) * s + 24 * s +
    8 * s * (2 : ℝ) ^ s + (2 : ℝ) ^ (2 * s + 3) + 1)
  have ha : 0 ≤ (2 : ℝ) ^ (s + 1) * s := by positivity
  have hb : 0 ≤ 24 * (s : ℝ) := by positivity
  have hc : 0 ≤ 8 * (s : ℝ) * (2 : ℝ) ^ s := by positivity
  have hd : 0 ≤ (2 : ℝ) ^ (2 * s + 3) := by positivity
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  have hCK : K ≤ C := by dsimp [C]; nlinarith
  have hClift : (2 : ℝ) ^ (s + 1) * s < C := by dsimp [C]; nlinarith
  have hCfreeze : 24 * (s : ℝ) < C := by dsimp [C]; nlinarith
  have hCroom : 8 * (s : ℝ) * (2 : ℝ) ^ s ≤ C := by dsimp [C]; nlinarith
  have hClength : (2 : ℝ) ^ (2 * s + 3) ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, hC, ?_⟩
  intro d T L σ hL hσ hσ1 hbound
  let U := ((d : ℝ) + 1) * (L + 1)
  have hU : 1 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hdU : (d : ℝ) + 1 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hLdU : L * d ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hbound' : C * U ≤ σ * T := by simpa only [U, mul_assoc] using hbound
  have hCT : C * U ≤ T := hbound'.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) T])
  have hCT' : C ≤ T := (le_mul_of_one_le_right (by linarith) hU).trans hCT
  have hT : 0 < T := by exact_mod_cast (show (0 : ℝ) < T by linarith)
  refine ⟨hT, ?_, hClift.trans_le hCT', ?_, ?_, ?_⟩
  · exact (mul_le_mul hCK hdU (by positivity) (by linarith)).trans hCT
  · calc
      _ ≤ (24 * (s : ℝ)) * U := by nlinarith [mul_le_mul_of_nonneg_left hdU (by positivity : (0 : ℝ) ≤ 24 * s)]
      _ < C * U := mul_lt_mul_of_pos_right hCfreeze (by linarith)
      _ ≤ T := hCT
  · calc
      _ = (8 * (s : ℝ) * (2 : ℝ) ^ s) * (L * d) := by ring
      _ ≤ C * U := mul_le_mul hCroom hLdU (by positivity) (by linarith)
      _ ≤ σ * T := hbound'
  · exact (hClength.trans (le_mul_of_one_le_right (by linarith) hU)).trans hbound'

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PolynomialProductReset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem polynomial_patch_score_le_one {s d N : ℕ} (A : PolynomialPatch Unit s d)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) ≤ 1 := by
  by_cases hN : N = 0
  · subst N
    simp
  · let : NeZero N := ⟨hN⟩
    apply Finset.expect_le Finset.univ_nonempty
    intro n _
    have hB := A.value_mem_Icc (fun _ => (n.val : ℝ))
    have hle : f n.val - b ≤ 1 := by linarith [(hf n.val n.isLt).2, hb.1]
    exact (mul_le_mul_of_nonneg_right hle hB.1).trans (by simpa using hB.2)

theorem quantitative_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N T : ℕ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) ≤ σ * T →
        T ^ (P * (d + 1) ^ (2 * s * s)) ≤ N →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨K, p, hK, hp, hreset⟩ := polynomial_patch_density_increment s
  obtain ⟨C, hC, hbudget⟩ := exists_patch_reset_budget s hK
  refine ⟨C, (2 * p) ^ s, hC, pow_pos (by omega) _, ?_⟩
  intro d N T A f hf b σ hb hσ hscale hsize hscore
  have hσ1 := hscore.trans (polynomial_patch_score_le_one A f hf hb)
  obtain ⟨hT, hKscale, hlift, hfreeze, hroom, hlength⟩ :=
    hbudget d T A.kernel.lip σ A.kernel.lip.coe_nonneg hσ hσ1 hscale
  exact hreset d N T A hT hKscale hlift hfreeze hsize f hf b σ hb hσ hroom hlength hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem quantitative_lifted_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (D E N T : ℕ) (A : PolynomialPatch Unit s D)
        (B : WeightedParameterPatch (Unit ⊕ Fin D) (Sum.elim (fun _ => 1) A.weight) s E)
        (f : ℕ → ℝ), (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ a σ : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        C * (((D + E : ℕ) : ℝ) + 1) * ((A.kernel.lip : ℝ) + B.kernel.lip + 1) ≤ σ * T →
        T ^ (P * (D + E + 1) ^ (2 * s * s)) ≤ N →
        σ ≤ (𝔼 n : Fin N, (f n.val - a) * ∑' b : Fin D → ℤ,
          A.kernel.value ((A.form.slots (fun _ => (n.val : ℝ))).residual b) *
            B.value (Sum.elim (fun _ => (n.val : ℝ)) (fun j => (b j : ℝ)))) →
        ∃ q a₀ len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a₀ + q * n < N) ∧ a < 𝔼 n : Fin len, f (a₀ + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := quantitative_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro D E N T A B f hf a σ ha hσ hscale hsize hscore
  apply hreset (D + E) N T (A.insertLifts B) f hf a σ ha hσ
  · simpa only [PolynomialPatch.insertLifts_lip, NNReal.coe_add] using hscale
  · exact hsize
  · simpa only [PolynomialPatch.insertLifts_value] using hscore

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem quantitative_polynomial_product_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (m : ℕ) (d : Fin m → ℕ) (N T : ℕ)
        (A : ∀ i, PolynomialPatch Unit s (d i)) (f : ℕ → ℝ),
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        C * (((∑ i, d i : ℕ) : ℝ) + 1) * ((∑ i, ((A i).kernel.lip : ℝ)) + 1) ≤ σ * T →
        T ^ (P * ((∑ i, d i) + 1) ^ (2 * s * s)) ≤ N →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * ∏ i, (A i).value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ T ≤ len ∧
          (∀ n < len, a + q * n < N) ∧ b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := quantitative_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro m d N T A f hf b σ hb hσ hscale hsize hscore
  obtain ⟨B, hB, hBlip⟩ := PolynomialPatch.exists_finset_product Finset.univ d A
  have hlip : (B.kernel.lip : ℝ) = ∑ i, ((A i).kernel.lip : ℝ) := by
    rw [hBlip, NNReal.coe_sum]
  apply hreset (∑ i, d i) N T B f hf b σ hb hσ
  · simpa only [hlip] using hscale
  · exact hsize
  · simpa only [hB] using hscore

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PatchIterationBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_reset_scale_of_log_bound {Q N : ℕ} (hQ : 0 < Q)
    {B : ℝ} (hB : 1 ≤ B)
    (hsize : 2 * (Q : ℝ) * Real.log (2 * B) ≤ Real.log N) :
    1 < N ∧ ∃ T : ℕ, 0 < T ∧ B ≤ T ∧ T ^ Q ≤ N ∧
      Real.exp (Real.log N / (2 * Q)) ≤ T := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hB0 : 0 < 2 * B := by linarith
  have hlogB : 0 < Real.log (2 * B) := Real.log_pos (by linarith)
  have hlogN : 0 < Real.log N := (mul_pos (by positivity) hlogB).trans_le hsize
  have hN1 : (1 : ℝ) < N := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hlogN
  have hN0 : (0 : ℝ) < N := by linarith
  let x := Real.log N / (2 * Q)
  let Y := Real.exp x
  have hBY : 2 * B ≤ Y := by
    apply (Real.log_le_iff_le_exp hB0).mp
    exact (le_div_iff₀ (by positivity)).mpr (by nlinarith [hsize])
  have hY2 : 2 ≤ Y := by linarith
  let T := ⌈Y⌉₊
  have hYT : Y ≤ (T : ℝ) := Nat.le_ceil Y
  have hT0 : 0 < T := by exact_mod_cast (show (0 : ℝ) < T by linarith)
  have hTY : (T : ℝ) ≤ Y ^ 2 := by
    have hc : (T : ℝ) < Y + 1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith
  have hpower : (Y ^ 2) ^ Q = (N : ℝ) := by
    dsimp only [Y]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have heq : (Q : ℝ) * ((2 : ℕ) * x) = Real.log N := by
      dsimp [x]
      field_simp
    rw [heq, Real.exp_log hN0]
  have hTN : T ^ Q ≤ N := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) T) hTY Q
    rw [hpower] at hp
    exact_mod_cast hp
  exact ⟨by exact_mod_cast hN1, T, hT0, by linarith, hTN, hYT⟩

theorem log_log_length_loss {N M : ℕ} {Q : ℝ}
    (hN : 1 < N) (hQ : 0 < Q)
    (hM : Real.exp (Real.log N / Q) ≤ M) :
    1 < M ∧ Real.log (Real.log N) - Real.log Q ≤ Real.log (Real.log M) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos hN1
  have hx : 0 < Real.log N / Q := div_pos hlogN hQ
  have hM1 : (1 : ℝ) < M := (Real.one_lt_exp_iff.mpr hx).trans_le hM
  have hlogM : Real.log N / Q ≤ Real.log M :=
    (Real.le_log_iff_exp_le (by linarith)).mpr hM
  have h := Real.log_le_log hx hlogM
  rw [Real.log_div hlogN.ne' hQ.ne'] at h
  exact ⟨by exact_mod_cast hM1, h⟩

end Erdos3

end

section

namespace Erdos3

theorem log_patch_reset_cost_le {C L σ U : ℝ} (hC : 0 < C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hLip : L + 1 ≤ Real.exp U) (hscore : Real.exp (-U) ≤ σ)
    (d : ℕ) :
    Real.log (2 * C * ((d : ℝ) + 1) * (L + 1) / σ) ≤
      Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U := by
  have hLp : 0 < L + 1 := by linarith
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hlogL : Real.log (L + 1) ≤ U := (Real.log_le_iff_le_exp hLp).mpr hLip
  have hlogσ : -U ≤ Real.log σ := (Real.le_log_iff_exp_le hσ).mpr hscore
  rw [Real.log_div (by positivity) hσ.ne',
    Real.log_mul (by positivity) hLp.ne', Real.log_mul (by positivity) hd.ne']
  linarith

theorem slice_reset_log_room {Q C U : ℝ} {d N M : ℕ}
    (hQ : 1 ≤ Q) (hC : 1 ≤ C) (hU : 1 ≤ U)
    (hslice : Real.log N - U ≤ Real.log M)
    (hsize : 4 * Q * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N) :
    1 < N ∧ Real.log N / 2 ≤ Real.log M ∧
      2 * Q * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log M := by
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hlogd : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  have hlogN : 2 * U ≤ Real.log N := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ Q) (add_nonneg hlogC hlogd)]
  have hN : (1 : ℝ) < N :=
    (Real.log_pos_iff (Nat.cast_nonneg N)).mp (by linarith)
  refine ⟨by exact_mod_cast hN, by linarith, ?_⟩
  linarith

end Erdos3

end

section

namespace Erdos3

theorem patch_reset_cutoff_bound {C P U : ℝ} (hC : 1 ≤ C) (hP : 0 ≤ P)
    (hU : 1 ≤ U) (d a : ℕ) :
    4 * P * ((d : ℝ) + 1) ^ a * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤
      (4 * P * (Real.log (2 * C) + 3)) * ((d : ℝ) + 1) ^ (a + 1) * U := by
  have hd : (1 : ℝ) ≤ d + 1 := by have := Nat.cast_nonneg (α := ℝ) d; linarith
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hprod : 1 ≤ ((d : ℝ) + 1) * U := one_le_mul_of_one_le_of_one_le hd hU
  have hD : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * U := le_mul_of_one_le_right (by positivity) hU
  have hU' : U ≤ ((d : ℝ) + 1) * U := le_mul_of_one_le_left (by linarith) hd
  have hlogD : Real.log ((d : ℝ) + 1) ≤ ((d : ℝ) + 1) * U :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hC' : Real.log (2 * C) ≤ Real.log (2 * C) * (((d : ℝ) + 1) * U) :=
    le_mul_of_one_le_right hlogC hprod
  have hsum : Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U ≤
      (Real.log (2 * C) + 3) * ((d : ℝ) + 1) * U := by nlinarith
  calc
    _ ≤ (4 * P * ((d : ℝ) + 1) ^ a) * ((Real.log (2 * C) + 3) * ((d : ℝ) + 1) * U) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem patch_reset_cutoff_of_loglog {C P U R V : ℝ} {N : ℕ}
    (hC : 1 ≤ C) (hP : 0 < P) (hU : 1 ≤ U) (hN : 1 < N) (d a : ℕ)
    (hR : Real.log ((d : ℝ) + 1) ≤ R) (hV : Real.log U ≤ V)
    (hsize : Real.log (4 * P * (Real.log (2 * C) + 3)) + (a + 1 : ℕ) * R + V ≤
      Real.log (Real.log N)) :
    4 * P * ((d : ℝ) + 1) ^ a * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤
      Real.log N := by
  have hlogC : 0 ≤ Real.log (2 * C) := Real.log_nonneg (by linarith)
  have hconst : 0 < 4 * P * (Real.log (2 * C) + 3) := by positivity
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  apply (patch_reset_cutoff_bound hC hP.le hU d a).trans
  have hlog : Real.log ((4 * P * (Real.log (2 * C) + 3)) * ((d : ℝ) + 1) ^ (a + 1) * U) ≤
      Real.log (Real.log N) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_mul hconst.ne' (by positivity), Real.log_pow]
    have hr := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (a + 1))
    linarith
  exact (Real.log_le_log_iff (by positivity) hlogN).mp hlog

end Erdos3

end

section

namespace Erdos3

open Filter

theorem eventually_two_resource_costs_fit {μ γ β A B D : ℝ}
    (hμ : μ < β) (hγ : γ < β) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D) :
    ∀ᶠ p : ℝ in atTop,
      B * p ^ μ * Real.log (2 + p) + D * p ^ γ * Real.log (2 + p) ≤ A * p ^ β := by
  have hfirst := eventually_rpow_log_le hμ (by linarith : 0 < A / 2) hB
  have hsecond := eventually_rpow_log_le hγ (by linarith : 0 < A / 2) hD
  filter_upwards [hfirst, hsecond] with p hp hq
  linarith

theorem eventually_constant_add_rank_loss_paid {μ δ A B L₀ : ℝ}
    (hμ : 0 ≤ μ) (hgap : μ < δ) (hA : 0 < A) (hB : 0 ≤ B) (hL : 0 ≤ L₀) :
    ∀ᶠ p : ℝ in atTop, L₀ + B * p ^ μ * Real.log (2 + p) ≤ A * p ^ δ := by
  have hlarge := eventually_rpow_log_le hgap hA (by linarith : 0 < B + L₀ + 1)
  filter_upwards [hlarge, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (Real.exp 1)] with
    p hlarge hp he
  have hpow : 1 ≤ p ^ μ := Real.one_le_rpow hp hμ
  have hlog : 1 ≤ Real.log (2 + p) :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith)
  have hprod : 1 ≤ p ^ μ * Real.log (2 + p) := one_le_mul_of_one_le_of_one_le hpow hlog
  have hconstant := mul_le_mul_of_nonneg_left hprod hL
  nlinarith

theorem subquadratic_patch_iteration_budgets {K q A c B D L₀ : ℝ}
    (hK : 2 ≤ K) (hq : 1 ≤ q) (hq2 : q < 2) (hA : 0 < A) (hc : 0 < c)
    (hB : 0 < B) (hD : 0 < D) (hL : 0 ≤ L₀) (a : ℕ) :
    let μ := levelCoefficient K * Real.log q
    let ν := gainExponent K
    let β := 1 - (ν - μ) / 2
    ∀ᶠ p : ℝ in atTop,
      ((a + 1 : ℕ) * B * p ^ μ * Real.log (2 + p) +
        D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ≤ A * p ^ β) ∧
      (L₀ + (a : ℝ) * B * p ^ μ * Real.log (2 + p) ≤
        A * (β * c * p ^ (β + ν - 1))) := by
  dsimp only
  obtain ⟨_, _, hμ, hμν, hβ, _, hgap⟩ := subquadratic_rank_exponents hK hq hq2
  have hν4 := (gainExponent_pos_le_quarter hK).2
  have hfit := eventually_two_resource_costs_fit
    (by linarith : levelCoefficient K * Real.log q < 1 - (gainExponent K - levelCoefficient K * Real.log q) / 2)
    hβ hA (by positivity : 0 < (a + 1 : ℕ) * B) hD
  have hco : 0 < A * ((1 - (gainExponent K - levelCoefficient K * Real.log q) / 2) * c) :=
    mul_pos hA (mul_pos (by linarith) hc)
  have hpaid := eventually_constant_add_rank_loss_paid hμ hgap hco
    (by positivity : 0 ≤ (a : ℝ) * B) hL
  filter_upwards [hfit, hpaid] with p hfit hpaid
  exact ⟨hfit, by simpa only [mul_assoc] using hpaid⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.SlicedPolynomialPatchReset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem patch_reset_log_loss_eq {P : ℕ} (hP : 0 < P) (d a : ℕ) :
    Real.log (2 * (P * (d + 1) ^ a : ℕ)) =
      Real.log (2 * (P : ℝ)) + (a : ℝ) * Real.log ((d : ℝ) + 1) := by
  push_cast
  rw [show 2 * ((P : ℝ) * ((d : ℝ) + 1) ^ a) =
    (2 * P) * ((d : ℝ) + 1) ^ a by ring, Real.log_mul (by positivity) (by positivity),
    Real.log_pow]

theorem logarithmic_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N : ℕ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) →
        ∀ b σ : ℝ, b ∈ Set.Icc (0 : ℝ) 1 → 0 < σ →
        let Q := P * (d + 1) ^ (2 * s * s)
        2 * (Q : ℝ) * Real.log (2 * C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) / σ)
          ≤ Real.log N →
        σ ≤ (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.exp (Real.log N / (2 * Q)) ≤ len ∧
          Real.log (Real.log N) -
            (Real.log (2 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1)) ≤
              Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := quantitative_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N A f hf b σ hb hσ Q hsize hscore
  have hQ : 0 < Q := Nat.mul_pos hP (pow_pos (by omega) _)
  let cost := C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1)
  have hcost : 1 ≤ cost := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (by have := Nat.cast_nonneg (α := ℝ) d; linarith))
    (by have := A.kernel.lip.coe_nonneg; linarith)
  have hσ1 := hscore.trans (polynomial_patch_score_le_one A f hf hb)
  have hB : 1 ≤ cost / σ := (le_div_iff₀ hσ).mpr (by linarith)
  have hsize' : 2 * (Q : ℝ) * Real.log (2 * (cost / σ)) ≤ Real.log N := by
    convert hsize using 1
    congr 2
    dsimp [cost]
    ring
  obtain ⟨hN, T, _, hBT, hTN, hroot⟩ := exists_reset_scale_of_log_bound hQ hB hsize'
  have hscale : C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) ≤ σ * T := by
    have h := (div_le_iff₀ hσ).mp hBT
    change cost ≤ σ * T
    simpa only [mul_comm] using h
  obtain ⟨q, a, len, hq, hlen, hin, hdense⟩ := hreset d N T A f hf b σ hb hσ hscale hTN hscore
  have hroot' : Real.exp (Real.log N / (2 * Q)) ≤ len :=
    hroot.trans (by exact_mod_cast hlen)
  obtain ⟨hlen1, hloss⟩ := log_log_length_loss hN (by positivity : (0 : ℝ) < 2 * Q) hroot'
  refine ⟨q, a, len, hq, hlen1, hin, hroot', ?_, hdense⟩
  simpa only [Q, patch_reset_log_loss_eq hP] using hloss

end Erdos3

end

section

namespace Erdos3

open scoped BigOperators

theorem sliced_polynomial_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
        let Q := P * (d + 1) ^ (2 * s * s)
        4 * (Q : ℝ) * (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.exp (Real.log N / (4 * Q)) ≤ len ∧
          Real.log (Real.log N) -
            (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1)) ≤
              Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := logarithmic_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U A f hq₀ hslice hf hU hlogM hLip b hb Q hsize hscore
  have hQ : 0 < Q := Nat.mul_pos hP (pow_pos (by omega) _)
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  obtain ⟨hN, hhalf, hroom⟩ := slice_reset_log_room hQ1 hC hU hlogM hsize
  have hcost := log_patch_reset_cost_le (by linarith : 0 < C) A.kernel.lip.coe_nonneg
    (Real.exp_pos (-U)) hLip le_rfl d
  have hresetSize : 2 * (Q : ℝ) *
      Real.log (2 * C * ((d : ℝ) + 1) * ((A.kernel.lip : ℝ) + 1) / Real.exp (-U)) ≤
        Real.log M :=
    (mul_le_mul_of_nonneg_left hcost (by positivity)).trans hroom
  obtain ⟨q, a, len, hq, hlen, hin, hroot, _, hdense⟩ := hreset d M A
    (fun n => f (a₀ + q₀ * n)) (fun n hn => hf _ (hslice n hn)) b (Real.exp (-U))
    hb (Real.exp_pos (-U)) hresetSize hscore
  have hrootParent : Real.exp (Real.log N / (4 * Q)) ≤ len := by
    apply le_trans (Real.exp_le_exp.mpr ?_) hroot
    calc
      _ = (Real.log N / 2) / (2 * Q) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hhalf (by positivity)
  obtain ⟨_, hloss⟩ := log_log_length_loss hN (by positivity : (0 : ℝ) < 4 * Q) hrootParent
  have hfactor : Real.log (4 * (Q : ℝ)) =
      Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * Real.log ((d : ℝ) + 1) := by
    dsimp [Q]
    push_cast
    rw [show 4 * ((P : ℝ) * ((d : ℝ) + 1) ^ (2 * s * s)) =
      (4 * P) * ((d : ℝ) + 1) ^ (2 * s * s) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    rfl
  rw [hfactor] at hloss
  refine ⟨q₀ * q, a₀ + q₀ * a, len, Nat.mul_pos hq₀ hq, hlen, ?_, hrootParent, hloss, ?_⟩
  · intro n hn
    convert hslice (a + q * n) (hin n hn) using 1
    ring
  · convert hdense using 1
    congr 1
    funext n
    congr 1
    ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.ResourceControlledPatchReset
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem resource_controlled_patch_reset (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U R V : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        1 < N → 0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
        Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) + (2 * s * s + 1 : ℕ) * R + V ≤
          Real.log (Real.log N) →
        ∀ b : ℝ, b ∈ Set.Icc (0 : ℝ) 1 →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - b) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.log (Real.log N) - (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * R) ≤
            Real.log (Real.log len) ∧
          b < 𝔼 n : Fin len, f (a + q * n.val) := by
  obtain ⟨C, P, hC, hP, hreset⟩ := sliced_polynomial_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U R V A f hN hq₀ hslice hf hU hM hLip hR hV hsize b hb hscore
  have hcutoff := patch_reset_cutoff_of_loglog hC (by exact_mod_cast hP : (0 : ℝ) < P)
    hU hN d (2 * s * s) hR hV hsize
  have hcutoff' : 4 * (P * (d + 1) ^ (2 * s * s) : ℕ) *
      (Real.log (2 * C) + Real.log ((d : ℝ) + 1) + 2 * U) ≤ Real.log N := by
    push_cast
    simpa only [mul_assoc] using hcutoff
  obtain ⟨q, a, len, hq, hlen, hin, _, hloss, hdense⟩ :=
    hreset d N M a₀ q₀ U A f hq₀ hslice hf hU hM hLip b hb hcutoff' hscore
  refine ⟨q, a, len, hq, hlen, hin, ?_, hdense⟩
  have hR' := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α := ℝ) (2 * s * s))
  linarith

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ScoredPatchDensityStep
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem positive_patch_score_target_lt_one {s d N : ℕ} (A : PolynomialPatch Unit s d)
    (f : ℕ → ℝ) (hf : ∀ n < N, f n ≤ 1) {b : ℝ}
    (hscore : 0 < 𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) : b < 1 := by
  by_contra hb
  have hb1 : 1 ≤ b := le_of_not_gt hb
  have hnonpos : (𝔼 n : Fin N, (f n.val - b) * A.value (fun _ => (n.val : ℝ))) ≤ 0 := by
    calc
      _ ≤ 𝔼 _n : Fin N, (0 : ℝ) := by
        apply Finset.expect_le_expect
        intro n _
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hf n.val n.isLt]) (A.value_mem_Icc _).1
      _ = 0 := by simp
  exact (not_lt_of_ge hnonpos) hscore

theorem scored_patch_density_step (s : ℕ) :
    ∃ (C : ℝ) (P : ℕ), 1 ≤ C ∧ 0 < P ∧
      ∀ (d N M a₀ q₀ : ℕ) (U R V G δ : ℝ) (A : PolynomialPatch Unit s d) (f : ℕ → ℝ),
        1 < N → 0 < q₀ → (∀ n < M, a₀ + q₀ * n < N) →
        (∀ n < N, f n ∈ Set.Icc (0 : ℝ) 1) → 1 ≤ U →
        Real.log N - U ≤ Real.log M → (A.kernel.lip : ℝ) + 1 ≤ Real.exp U →
        Real.log ((d : ℝ) + 1) ≤ R → Real.log U ≤ V →
        Real.log (4 * (P : ℝ) * (Real.log (2 * C) + 3)) + (2 * s * s + 1 : ℕ) * R + V ≤
          Real.log (Real.log N) →
        let α := 𝔼 n : Fin N, f n.val
        0 < α → 0 < G → δ ≤ Real.log G → 2 ≤ densityParameter α - δ →
        Real.exp (-U) ≤ (𝔼 n : Fin M,
          (f (a₀ + q₀ * n.val) - G * α) * A.value (fun _ => (n.val : ℝ))) →
        ∃ q a len : ℕ, 0 < q ∧ 1 < len ∧ (∀ n < len, a + q * n < N) ∧
          Real.log (Real.log N) - (Real.log (4 * (P : ℝ)) + (2 * s * s : ℕ) * R) ≤
            Real.log (Real.log len) ∧
          G * α < (𝔼 n : Fin len, f (a + q * n.val)) ∧
          densityParameter (𝔼 n : Fin len, f (a + q * n.val)) ≤ densityParameter α - δ := by
  obtain ⟨C, P, hC, hP, hreset⟩ := resource_controlled_patch_reset s
  refine ⟨C, P, hC, hP, ?_⟩
  intro d N M a₀ q₀ U R V G δ A f hN hq₀ hslice hf hU hM hLip hR hV hsize α hα hG hδ hroom hscore
  have hb1 : G * α < 1 := positive_patch_score_target_lt_one A
    (fun n => f (a₀ + q₀ * n)) (fun n hn => (hf _ (hslice n hn)).2)
    ((Real.exp_pos (-U)).trans_le hscore)
  have hb : G * α ∈ Set.Icc (0 : ℝ) 1 := ⟨(mul_pos hG hα).le, hb1.le⟩
  obtain ⟨q, a, len, hq, hlen, hin, hloss, hdense⟩ :=
    hreset d N M a₀ q₀ U R V A f hN hq₀ hslice hf hU hM hLip hR hV hsize (G * α) hb hscore
  refine ⟨q, a, len, hq, hlen, hin, hloss, hdense, ?_⟩
  exact densityParameter_drop hα hG hdense.le (le_max_right _ _) hδ hroom

end Erdos3

end

end OAI
end

