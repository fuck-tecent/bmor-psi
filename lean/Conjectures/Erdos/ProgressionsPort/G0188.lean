import Conjectures.Erdos.ProgressionsPort.G0187

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Polynomial.PreparedUniformDegreeDirectMasterBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem exists_preparedUniformDegreeSampler
    {ι : Type*} [Fintype ι] (R σ : Fin m → ℝ) (lengthLogs : ι → ℝ)
    {α : Type*} [Fintype α] {O : Fin m → Type*} [∀ j, Fintype (O j)]
    {D P Pmin W Qw : ℝ} {Lmin : ℕ}
    (hdim : AllocatedComparisonDimensions (G := G) B α O D)
    (hDP : D ≤ P) (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hRi : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hLogs : ∀ i, 0 ≤ lengthLogs i)
    (hPmin : 0 ≤ Pmin) (hLmin : (Lmin : ℝ) ≤ Real.exp Pmin)
    (hW : 1 ≤ W) (hQw : 0 ≤ Qw) (hWexp : W ≤ Real.exp Qw) :
    let Lsum := ∑ i, lengthLogs i
    let Pseed := allocatedScaleLog (P + Lsum + Pmin + 1)
    ∃ S : LayerSamplerScale (G := G) B U basis R σ,
      (∀ i, Real.exp (lengthLogs i) ≤ S.value) ∧
      Lmin ≤ S.value ∧
      (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
      ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
        8 * (probabilityProfileLipschitz : ℝ) * W ≤
          (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
            ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)) := by
  intro Lsum Pseed
  let Q := P + Lsum + Pmin + 1
  let L0 := ⌈Real.exp (Lsum + Pmin)⌉₊
  let S0 := selectedLayerSamplerScale (G := G) B U basis R σ hR hσ L0
  have hP : 0 ≤ P := hdim.nonneg.trans hDP
  have hsum : 0 ≤ Lsum := Finset.sum_nonneg (fun i _ => hLogs i)
  have hQ : 0 ≤ Q := by dsimp only [Q]; linarith only [hP, hsum, hPmin]
  have hPQ : P ≤ Q := by dsimp only [Q]; linarith only [hsum, hPmin]
  have hLQ : Lsum + Pmin + 1 ≤ Q := by dsimp only [Q]; linarith only [hP]
  have hL0 : (L0 : ℝ) ≤ Real.exp Q :=
    (natCeil_le_exp_succ_of_le (add_nonneg hsum hPmin) le_rfl).trans
      (Real.exp_le_exp.mpr hLQ)
  have hS0 : (S0.value : ℝ) ≤ Real.exp Pseed := by
    apply selectedLayerSamplerScale_exp_bound B U basis R σ hR hσ L0 hQ
      (hdim.degree.trans (hDP.trans hPQ))
      (fun j => (hdim.integer_axes B j).trans (hDP.trans hPQ))
      (fun j => (hRi j).trans (Real.exp_le_exp.mpr hPQ))
      (fun j => (hσi j).trans (Real.exp_le_exp.mpr hPQ))
      (fun j => (hdim.coefficients j).trans (hDP.trans hPQ))
    · exact (hdim.profile.trans (hDP.trans hPQ)).trans
        (by linarith only [Real.add_one_le_exp Q])
    · exact hL0
  have hPSeed : P ≤ Pseed := hPQ.trans (le_allocatedScaleLog hQ)
  obtain ⟨S, hS0S, hS, hgap⟩ := exists_allocatedWitnessScale_of_bounded_source
    B U basis R σ S0 hdim (hDP.trans hPSeed) hR hσ
    (fun j => (hRi j).trans (Real.exp_le_exp.mpr hPSeed))
    (fun j => (hσi j).trans (Real.exp_le_exp.mpr hPSeed))
    hS0 hW hQw hWexp
  have hL0S : L0 ≤ S.value :=
    (selectedLayerSamplerScale_bounds B U basis R σ hR hσ L0).1.trans hS0S
  have hExpS : Real.exp (Lsum + Pmin) ≤ (S.value : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hL0S)
  refine ⟨S, ?_, ?_, hS, hgap⟩
  · intro i
    have hi : lengthLogs i ≤ Lsum :=
      Finset.single_le_sum (fun j _ => hLogs j) (Finset.mem_univ i)
    exact (Real.exp_le_exp.mpr (hi.trans (le_add_of_nonneg_right hPmin))).trans hExpS
  · exact Nat.cast_le.mp (hLmin.trans
      ((Real.exp_le_exp.mpr (le_add_of_nonneg_left hsum)).trans hExpS))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

structure PreparedUniformDegreeComparison
    {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    (s : ℕ) (D target Pk Prho Ptail pDetect : ℝ) where
  ρ : (LayerSamplerAxis I n → Prop) → ℝ≥0
  hρ : ∀ partition, 0 < ρ partition
  hρ1 : ∀ partition, ρ partition ≤ 1
  hρlog : ∀ partition, (ρ partition : ℝ)⁻¹ ≤ Real.exp Prho
  t : ℝ
  ht : 0 < t
  htone : t ≤ 1
  htinv : t⁻¹ ≤ Real.exp Ptail
  hs : AllocatedAffineCoveredComparison.{0,0,0,0,0,0,0} (G := G) B
    (fun j : Fin m => (Subtype.val :
      boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
    (Real.exp (-(pDetect + 1)))
    (Real.exp (-(target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5))) ρ t htone

theorem exists_preparedUniformDegreeComparison
    {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {pnum pDetect aDetect target Qstride : ℝ} (hm : 0 < m) (hs : s ≤ m)
    (hnum : 0 ≤ pnum)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) (hn : ∀ j, (n j : ℝ) ≤ pnum)
    (hblocks : ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin (s + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b))
    (hp : 0 ≤ pDetect) (ha : 0 ≤ aDetect) (htarget : 0 ≤ target) (hQ : 0 ≤ Qstride)
    (Cdetect nX : ℕ) :
    let D := allocatedComparisonDimension m pnum
    let gainLog := slicedDetectionGainLog s Cdetect
      (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
    let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
    let E := target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5
    let Prho := 2 * affineProfileInputEnvelope D (canonicalSublevelCutoffLip : ℝ)
      (canonicalTransitionLip : ℝ) E (pDetect + 2) + 2
    let Ptail := affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) E (pDetect + 2)
    0 ≤ Prho ∧ 0 ≤ Ptail ∧
      Nonempty (PreparedUniformDegreeComparison (G := G) B s D target Pk Prho Ptail pDetect) := by
  intro D gainLog Pk E Prho Ptail
  obtain ⟨hRho, hTail, ρ, hρ, t, ht, htone, htinv, hcomparison, _⟩ :=
    exists_primitive_early_canonical_slice_scales.{0,0} B hm hs hnum
      hvars hI hn hblocks htarget hp hp ha hQ Cdetect nX
  refine ⟨hRho, hTail, ⟨{
    ρ := ρ
    hρ := fun partition => (hρ partition).1
    hρ1 := fun partition => (hρ partition).2.1
    hρlog := fun partition => (hρ partition).2.2
    t := t
    ht := ht
    htone := htone
    htinv := htinv
    hs := ?_ }⟩⟩
  exact @hcomparison

private theorem uniformDegree_affineLength_density_fin
    (m nX : ℕ) (D P Prho Pk target p Qstride : ℝ) :
    Real.exp (allocatedAffineLengthLog m D P Prho Pk target (p + 1)
      (((m + 1 : ℕ) : ℝ) * Pk + Fintype.card (Fin nX) * Qstride)) ≤
    Real.exp (allocatedAffineLengthLog m D P Prho Pk target (p + 2)
      (((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride)) := by
  simp only [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (allocatedAffineLengthLog_prepared_density m D P Prho Pk target p _)

private theorem uniformDegree_comparison_eta (target cost : ℝ) :
    Real.exp (-(target + cost + 5)) ≤ Real.exp (-(target + 1 + cost + 4)) := by
  apply Real.exp_le_exp.mpr
  linarith only

def PreparedUniformDegreeGeometryAt
    {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (s Cdetect nX : ℕ)
    (Bstruct Pscale D target Pk Prho Qstride pDetect pRadius aDetect gainLog : ℝ) : Prop :=
    Nonempty (AllocatedEarlyNativeSourceGeometryGeneral (B := B) (U := U)
      (basis := basis) (S := S) (s := s) (nX := nX)
      Bstruct Pscale D target Pk Prho Qstride pDetect
      (Real.toNNReal (Real.exp pRadius))) ∧
    ∀ α : ℝ, Real.exp (-aDetect) ≤ α →
      let gain := (Real.exp (-((5 * pDetect + 20) *
          Fintype.card (LayerSamplerVariables G I n B) + pDetect + 2)) * (α / 2)) *
        Real.exp (-((pDetect + Cdetect) ^ Cdetect)) ^ (2 ^ (s + 1))
      Real.exp (-gainLog) ≤ gain ∧
        (scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊ (gain / 2) : ℝ) ≤
          Real.exp Pk ∧
        scalarKernelCutoff (Fin (s + 1)) G 1 ⌈Real.exp (pDetect + 1)⌉₊ (gain / 2) ≤ S.value

def PreparedUniformDegreeGeometryStatement (m : ℕ) (Cdetect : Fin (m + 1) → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum pDetect aDetect Qstride : ℝ} (nX : ℕ)
    (target : Fin (m + 1) → ℝ)
 : Prop :=
    let Aradius := Classical.choose (exists_preparedUniformEarlyRadius.{0,0,0,0} m)
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let D := allocatedComparisonDimension m pnum
    let gainLog := fun s : Fin (m + 1) => slicedDetectionGainLog s.val (Cdetect s)
      (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
    let Pk := fun s : Fin (m + 1) =>
      scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
    let E := fun s : Fin (m + 1) => target s + D * ((m * 2 ^ (m + 1) : ℕ) * Pk s) + 5
    let Prho := fun s : Fin (m + 1) => 2 * affineProfileInputEnvelope D
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2) + 2
    let Ptail := fun s : Fin (m + 1) => affineProfileToleranceEnvelope m D (D * (D + 1) + D * D + D + 1)
      (canonicalSublevelCutoffLip : ℝ) (canonicalTransitionLip : ℝ) (E s) (pDetect + 2)
    let Tmod := fun s : Fin (m + 1) => ((m + 1 : ℕ) : ℝ) * Pk s + nX * Qstride
    pRadius ∈ Set.Icc 0 ((Bstruct + Bstruct + Aradius) ^ Aradius) ∧
    (∀ j, 0 < R j ∧ R j ≤ 1 ∧ (R j)⁻¹ ≤ Real.exp pRadius) ∧ 0 ≤ D ∧
    (∀ s, 0 ≤ gainLog s ∧ 0 ≤ Pk s ∧ 0 ≤ Prho s ∧ 0 ≤ Ptail s) ∧
    ∃ t : Fin (m + 1) → ℝ,
      (∀ s, 0 < t s ∧ t s ≤ 1 ∧ (t s)⁻¹ ≤ Real.exp (Ptail s)) ∧
    ∀ {Qσ : ℝ}, 0 ≤ Qσ →
      let σ := preparedUniformDegreeTolerance t Qσ
      let Pscale := preparedUniformDegreeScaleLog (D + pRadius) Ptail Qσ
      let lengthLogs := fun s : Fin (m + 1) => allocatedAffineLengthLog m D Pscale (Prho s) (Pk s)
        (target s) (pDetect + 2) (Tmod s)
      0 < σ ∧ σ ≤ 1 ∧ (∀ s, σ ≤ t s) ∧ σ ≤ Real.exp (-Qσ) ∧
      σ⁻¹ ≤ Real.exp Pscale ∧ 0 ≤ Pscale ∧ D ≤ Pscale ∧
      (∀ s, Pk s ≤ Pscale) ∧
      ∀ (Lmin : ℕ) {W Qw Pmin : ℝ},
        1 ≤ W → 0 ≤ Qw → W ≤ Real.exp Qw →
        0 ≤ Pmin → (Lmin : ℝ) ≤ Real.exp Pmin →
      ∀ {J : Fin m → Type} [∀ j, Fintype (J j)]
        (U : ∀ j, Submodule ℝ (J j → ℝ))
        (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ),
      let Pseed := allocatedScaleLog (Pscale + ∑ s, lengthLogs s + Pmin + 1)
      ∃ S : LayerSamplerScale (G := G) B U basis R (fun _ => σ),
        Lmin ≤ S.value ∧ (S.value : ℝ) ≤ Real.exp (allocatedWitnessScaleLog Pseed Qw) ∧
        (∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
          8 * (probabilityProfileLipschitz : ℝ) * W ≤
            (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
              ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1))) ∧
        ∀ s : Fin (m + 1), PreparedUniformDegreeGeometryAt B U basis S s.val (Cdetect s) nX
          Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride pDetect pRadius aDetect (gainLog s)

theorem exists_preparedUniformDegreeGeometry (m : ℕ) (Cdetect : Fin (m + 1) → ℕ)
    {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {Bstruct pnum pDetect aDetect Qstride : ℝ} (nX : ℕ)
    (target : Fin (m + 1) → ℝ)
    (hm : 0 < m) (hB : 0 ≤ Bstruct) (hnum : pnum ∈ Set.Icc 0 Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pnum) (hn : ∀ j, (n j : ℝ) ≤ pnum)
    (hblocks : ∀ s : Fin (m + 1), ∀ b : LayerSamplerAxis I n,
      (boundedBooleanJetRows (Fin (s.val + 1)) (b.1.val + 1)).card ≤ Fintype.card (B b))
    (hp : 0 ≤ pDetect) (ha : 0 ≤ aDetect) (hQstride : 0 ≤ Qstride)
    (htarget : ∀ s, 0 ≤ target s) :
    PreparedUniformDegreeGeometryStatement (G := G) m Cdetect B
      (Bstruct := Bstruct) (pnum := pnum) (pDetect := pDetect)
      (aDetect := aDetect) (Qstride := Qstride) nX target := by
  delta PreparedUniformDegreeGeometryStatement
  intro Aradius pRadius R D gainLog Pk E Prho Ptail Tmod
  obtain ⟨hRadius, hR, hgeometry⟩ :=
    (Classical.choose_spec (exists_preparedUniformEarlyRadius.{0,0,0,0} m)).2 hB hB
  have hD : 0 ≤ D := (allocatedComparisonDimension_bounds m hnum.1).1
  have hD1 : 1 ≤ D := by
    have hd := (allocatedComparisonDimension_bounds m hnum.1).2.1
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    exact hm1.trans hd
  have hgain (s) : 0 ≤ gainLog s :=
    slicedDetectionGainLog_nonneg s.val (Cdetect s) _ hp hp ha
  have hPk (s) : 0 ≤ Pk s := by
    change 0 ≤ scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
    rw [scalarKernelLogarithmicBudget_eq]
    have := hgain s
    positivity
  have hcompare (s : Fin (m + 1)) : 0 ≤ Prho s ∧ 0 ≤ Ptail s ∧
      Nonempty (PreparedUniformDegreeComparison (G := G) B s.val D (target s)
        (Pk s) (Prho s) (Ptail s) pDetect) :=
    exists_preparedUniformDegreeComparison B hm (Nat.le_of_lt_succ s.isLt) hnum.1
      hvars hI hn (hblocks s) hp ha (htarget s) hQstride (Cdetect s) nX
  let data := fun s => Classical.choice (hcompare s).2.2
  let t := fun s => (data s).t
  have hTail (s) : 0 ≤ Ptail s := (hcompare s).2.1
  have hdimensions (s : Fin (m + 1)) : AllocatedComparisonDimensions (G := G) B
      (Fin (s.val + 1))
      (fun j : Fin m => (boundedBooleanJetRows (Fin (s.val + 1)) (j.val + 1) : Type)) D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : boundedBooleanJetRows (Fin (s.val + 1)) (j.val + 1) → Finset (Fin (s.val + 1))))
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ (Nat.le_of_lt_succ s.isLt))
      (fun _ => Subtype.val_injective) hnum.1 hvars hI hn
  refine ⟨hRadius, hR, hD, fun s => ⟨hgain s, hPk s, (hcompare s).1, hTail s⟩,
    t, fun s => ⟨(data s).ht, (data s).htone, (data s).htinv⟩, ?_⟩
  intro Qσ hQσ σ Pscale lengthLogs
  obtain ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hTailScale⟩ :=
    preparedUniformDegreeTolerance_bounds t Ptail (fun s => (data s).ht)
      (fun s => (data s).htone) hTail (fun s => (data s).htinv)
      hQσ (add_nonneg hD hRadius.1)
  have hsum : 0 ≤ ∑ s, Ptail s := Finset.sum_nonneg (fun s _ => hTail s)
  have hDscale : D ≤ Pscale := by
    change D ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hRadius.1, hsum, hQσ]
  have hRadiusScale : pRadius ≤ Pscale := by
    change pRadius ≤ D + pRadius + ∑ s, Ptail s + Qσ
    linarith only [hD, hsum, hQσ]
  have hPkScale (s) : Pk s ≤ Pscale :=
    (prepared_affineProfileToleranceEnvelope_kernel_bound hm canonicalSublevelCutoffLip
      canonicalTransitionLip hD1 (hPk s) (htarget s) hp).trans (hTailScale s)
  have hF : 0 ≤ pDetect + 2 := by linarith only [hp]
  have hTmod (s) : 0 ≤ Tmod s :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hPk s))
      (mul_nonneg (Nat.cast_nonneg _) hQstride)
  have hLengths (s) : 0 ≤ lengthLogs s :=
    (allocatedAffineLengthLog_bounds m hD hPscale (hcompare s).1 (hPk s)
      (htarget s) hF (hTmod s)).2.2.1
  refine ⟨hσ, hσone, hσt, hσexp, hσinv, hPscale, hDscale, hPkScale, ?_⟩
  intro Lmin W Qw Pmin hW hQw hWexp hPmin hLmin J _ U basis Pseed
  have hRi (j) : (R j)⁻¹ ≤ Real.exp Pscale :=
    (hR j).2.2.trans (Real.exp_le_exp.mpr hRadiusScale)
  obtain ⟨S, hlengths, hfloor, hS, hwidth⟩ :=
    exists_preparedUniformDegreeSampler B U basis R (fun _ => σ) lengthLogs
      (hdimensions ⟨0, Nat.succ_pos m⟩) hDscale (fun j => (hR j).1) (fun _ => hσ)
      hRi (fun _ => hσinv) hLengths hPmin hLmin hW hQw hWexp
  refine ⟨S, hfloor, hS, hwidth, ?_⟩
  intro s
  let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin (s.val + 1)) (j.val + 1)
  let : ∀ j : Fin m, Nonempty (rowSets j) := fun j =>
    ⟨⟨∅, (mem_boundedBooleanJetRows (j.val + 1) ∅).mpr (by simp)⟩⟩
  obtain ⟨hrone, _, hT, hsource, hradius, hbudgets⟩ :=
    hgeometry (G := G) B rowSets
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ (Nat.le_of_lt_succ s.isLt))
      (hvars.trans hnum.2) (fun j => (hI j).trans hnum.2) (fun j => (hn j).trans hnum.2)
  have hcount (j : Fin m) : (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp Pscale :=
    ((add_le_add ((hdimensions s).coefficients j) (le_refl (1 : ℝ))).trans
      (Real.add_one_le_exp D)).trans (Real.exp_le_exp.mpr hDscale)
  refine ⟨?_, ?_⟩
  · refine allocatedEarlyNativeSourceGeometryGeneral_of_fields B U basis S
      Bstruct Pscale D (target s) (Pk s) (Prho s) Qstride pDetect (Real.toNNReal (Real.exp pRadius))
      hPscale (fun j => (hR j).2.1.trans (Real.one_le_exp hPscale))
      hRi (fun _ => hσinv) hcount (hdimensions s) (hPk s) (hcompare s).1 (htarget s) ?_
      (Real.exp (-(E s))) (Real.exp_pos _).le ?_ (data s).ρ (data s).t (data s).htone
      ((data s).hs)
      (data s).hρ (data s).hρ1 (data s).hρlog (fun _ => hσt s)
      (allocatedIdealCoverSupport (G := G) B rowSets) hT hsource
      (allocatedProductIdealSiteRadius (G := G) B rowSets) hrone hradius hbudgets
      (fun j => (hR j).2.2.trans (Real.le_coe_toNNReal _))
    · exact (uniformDegree_affineLength_density_fin m nX D Pscale (Prho s) (Pk s)
        (target s) pDetect Qstride).trans (hlengths s)
    · exact uniformDegree_comparison_eta (target s) (D * ((m * 2 ^ (m + 1) : ℕ) * Pk s))
  · intro α hα gain
    have hcutoff := slicedDetection_kernel_cutoff_bound s.val (Cdetect s)
      (Fintype.card (LayerSamplerVariables G I n B)) G hp hp ha hα
    exact ⟨slicedDetectionGain_lower s.val (Cdetect s) _ hα, hcutoff,
      allocatedAffineLength_kernel_ready hm hD hPscale (hcompare s).1 (hPk s)
        (htarget s) hF (hTmod s) hcutoff (hlengths s)⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory Module Submodule
open scoped Classical BigOperators NNReal

set_option maxHeartbeats 950000 in
theorem preparedUniformDegreeGeometryAt_of_prescribedScale
    {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {Bstruct pnum pDetect aDetect Qstride Pscale target Prho Ptail : ℝ}
    (Cdetect nX : ℕ)
    (hm : 0 < m) (hs : s ≤ m)
    (hB : 0 ≤ Bstruct) (hnum : pnum ∈ Set.Icc 0 Bstruct)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ pnum)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ pnum)
    (hn : ∀ j, (n j : ℝ) ≤ pnum)
    (hp : 0 ≤ pDetect) (ha : 0 ≤ aDetect) (hQstride : 0 ≤ Qstride)
    (htarget : 0 ≤ target) (hPrho : 0 ≤ Prho)
    (hPscale : 0 ≤ Pscale)
    (hDscale : allocatedComparisonDimension m pnum ≤ Pscale)
    (hRadiusScale : allocatedCommonProductRadiusLog m Bstruct Bstruct ≤ Pscale) :
    let D := allocatedComparisonDimension m pnum
    let pRadius := allocatedCommonProductRadiusLog m Bstruct Bstruct
    let R : Fin m → ℝ := fun _ => allocatedCommonProductRadius m Bstruct Bstruct
    let gainLog := slicedDetectionGainLog s Cdetect
      (Fintype.card (LayerSamplerVariables G I n B)) pDetect pDetect aDetect
    let Pk := scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
    ∀ (comparison : PreparedUniformDegreeComparison (G := G) B s D target Pk Prho Ptail pDetect)
      {σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ),
      (∀ j, σ j ≤ comparison.t) →
      (∀ j, (σ j)⁻¹ ≤ Real.exp Pscale) →
      Real.exp (allocatedAffineLengthLog m D Pscale Prho Pk target (pDetect + 2)
        (((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride)) ≤ S.value →
      PreparedUniformDegreeGeometryAt B U basis S s Cdetect nX
        Bstruct Pscale D target Pk Prho Qstride pDetect pRadius aDetect gainLog := by
  intro D pRadius R gainLog Pk comparison σ S hσt hσinv hlength
  obtain ⟨hRadius, hR, hgeometry⟩ :=
    (Classical.choose_spec (exists_preparedUniformEarlyRadius.{0,0,0,0} m)).2 hB hB
  have hD : 0 ≤ D := (allocatedComparisonDimension_bounds m hnum.1).1
  have hgain : 0 ≤ gainLog := slicedDetectionGainLog_nonneg s Cdetect _ hp hp ha
  have hPk : 0 ≤ Pk := by
    change 0 ≤ scalarKernelLogarithmicBudget (Fin (s + 1)) G (gainLog + pDetect + 4)
    rw [scalarKernelLogarithmicBudget_eq]
    positivity
  have hTmod : 0 ≤ ((m + 1 : ℕ) : ℝ) * Pk + nX * Qstride :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hPk)
      (mul_nonneg (Nat.cast_nonneg _) hQstride)
  have hdimensions : AllocatedComparisonDimensions (G := G) B (Fin (s + 1))
      (fun j : Fin m => (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) : Type)) D :=
    allocatedComparisonDimensions_of_primitive B
      (fun j => (Subtype.val : boundedBooleanJetRows (Fin (s + 1)) (j.val + 1) → Finset (Fin (s + 1))))
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ hs)
      (fun _ => Subtype.val_injective) hnum.1 hvars hI hn
  let rowSets := fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)
  let : ∀ j : Fin m, Nonempty (rowSets j) := fun j =>
    ⟨⟨∅, (mem_boundedBooleanJetRows (j.val + 1) ∅).mpr (by simp)⟩⟩
  obtain ⟨hrone, _, hT, hsource, hradius, hbudgets⟩ :=
    hgeometry (G := G) B rowSets
      (by simpa only [Fintype.card_fin] using Nat.succ_le_succ hs)
      (hvars.trans hnum.2) (fun j => (hI j).trans hnum.2) (fun j => (hn j).trans hnum.2)
  have hRi (j) : (R j)⁻¹ ≤ Real.exp Pscale :=
    (hR j).2.2.trans (Real.exp_le_exp.mpr hRadiusScale)
  have hcount (j : Fin m) : (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) + 1 ≤ Real.exp Pscale :=
    ((add_le_add (hdimensions.coefficients j) (le_refl (1 : ℝ))).trans
      (Real.add_one_le_exp D)).trans (Real.exp_le_exp.mpr hDscale)
  refine ⟨?_, ?_⟩
  · refine allocatedEarlyNativeSourceGeometryGeneral_of_fields B U basis S
      Bstruct Pscale D target Pk Prho Qstride pDetect (Real.toNNReal (Real.exp pRadius))
      hPscale (fun j => (hR j).2.1.trans (Real.one_le_exp hPscale))
      hRi hσinv hcount hdimensions hPk hPrho htarget ?_
      (Real.exp (-(target + D * ((m * 2 ^ (m + 1) : ℕ) * Pk) + 5)))
      (Real.exp_pos _).le ?_ comparison.ρ comparison.t comparison.htone comparison.hs
      comparison.hρ comparison.hρ1 comparison.hρlog hσt
      (allocatedIdealCoverSupport (G := G) B rowSets) hT hsource
      (allocatedProductIdealSiteRadius (G := G) B rowSets) hrone hradius hbudgets
      (fun j => (hR j).2.2.trans (Real.le_coe_toNNReal _))
    · apply le_trans _ hlength
      simp only [Fintype.card_fin]
      exact Real.exp_le_exp.mpr
        (allocatedAffineLengthLog_prepared_density m D Pscale Prho Pk target pDetect _)
    · apply Real.exp_le_exp.mpr
      linarith only
  · intro α hα gain
    have hcutoff := slicedDetection_kernel_cutoff_bound s Cdetect
      (Fintype.card (LayerSamplerVariables G I n B)) G hp hp ha hα
    exact ⟨slicedDetectionGain_lower s Cdetect _ hα, hcutoff,
      allocatedAffineLength_kernel_ready hm hD hPscale hPrho hPk htarget
        (by linarith only [hp]) hTmod hcutoff hlength⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section Consumer

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (u pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog u pModel
local notation "qDetect" => allocatedModelTestLog u pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (α τ : ℝ)
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (s + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

variable [CompactSpace (CoefficientTorus (K := Fin (s + 1)) U)]
variable [MeasurableSpace (CoefficientTorus (K := Fin (s + 1)) U)]
variable [BorelSpace (CoefficientTorus (K := Fin (s + 1)) U)]
variable (μrows : Measure (CoefficientTorus (K := Fin (s + 1)) U))
variable [μrows.IsAddLeftInvariant] [IsProbabilityMeasure μrows]

variable [MeasurableSpace (SiteTorus (Finset (Fin (s + 1))) U)]
variable [BorelSpace (SiteTorus (Finset (Fin (s + 1))) U)]

structure PreparedUniformDegreeDirectScalarBounds
    (m s nX nVars : ℕ) (Cdetect : ℕ)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius u pModel pSlice : ℝ) : Prop where
  master_nonneg : 0 ≤ Pmaster
  late : Pmaster ≤ Plate
  chart_master : Pchart ≤ Pmaster
  dimension_master : D ≤ Pmaster
  radius_master : pRadius ≤ Pmaster
  scale_late : Pscale ≤ Plate
  kernel_scale : Pk ≤ Pscale
  kernel_master : Pk ∈ Set.Icc 0 Pmaster
  stride_master : Qstride ∈ Set.Icc 0 Pmaster
  detect_master : allocatedModelTestLog u pModel ∈ Set.Icc 0 Pmaster
  ambient_master : (nX : ℝ) ≤ Pmaster
  u_master : u ∈ Set.Icc 0 Pmaster
  model_master : pModel ∈ Set.Icc 0 Pmaster
  slice_model : pSlice ≤ pModel
  count_model : (nVars : ℝ) ≤ Real.exp pModel
  rho_master : Prho ∈ Set.Icc 0 Pmaster
  target_master : target ∈ Set.Icc 0 Pmaster
  gain_master : pGain ∈ Set.Icc 0 Pmaster
  coarse_master : pGain + 32 ≤ Pmaster
  coarse_lower : pGain + 32 ≤ coarseTarget
  coarse_late : coarseTarget ≤ Plate
  physical_master : Pphysical ∈ Set.Icc 0 Pmaster
  degree_physical : ((m + 1 : ℕ) : ℝ) ≤ Pphysical
  detector_physical : ((s + 2 : ℕ) : ℝ) ≤ Pphysical
  variables_physical : (nVars : ℝ) ≤ Pphysical
  ambient_physical : (nX : ℝ) ≤ Pphysical
  kernel_physical : Pk ≤ Pphysical
  stride_physical : Qstride ≤ Pphysical
  gain_log : slicedDetectionGainLog s Cdetect nVars
    (allocatedModelTestLog u pModel) (allocatedModelTestLog u pModel)
    (2 * u + 4 * pModel + 7) ≤ pGain
  precision : pGain + 32 + coefficientErrorSpatialLog Pphysical + 8 ≤ target
  xi_late : 2 * (spatialPrimitiveEnvelope Pphysical coarseTarget 0 +
    spatialTupleToleranceLog (spatialPrimitiveEnvelope Pphysical coarseTarget 0)) + 4 ≤ Plate

include hb o bW μ ν μrows hR hσ in

theorem preparedUniformDegreeDirectSource_of_geometry (hsm : s ≤ m)
    (Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget pRadius : ℝ)
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant s Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius u pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s
      (sampledSupportedSlicedDetectionConstant s Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * u + 4 * pModel + 7) pGain)
    (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hσone : ∀ j, σ j ≤ 1)
    (hSLate : (S.value : ℝ) ≤ Real.exp Plate)
    (hBa : ∀ j i, positiveModerateSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((layerTailDegree m + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hBi : ∀ j i, uniformSpectrumBlockCount j.val
      (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card
      ((j.val + 1) * (boundedBooleanJetRows (Fin (s + 1)) (j.val + 1)).card)
        ≤ Fintype.card (B ⟨j,Sum.inr i⟩))
    (hcapacity : (s + 1) * (s + 3) ≤ Fintype.card G)
    (hαlower : Real.exp (-(2 * u + 4 * pModel + 7)) ≤ α) (hαone : α ≤ 1) :
    PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  obtain ⟨⟨geometry⟩, hgainKernel⟩ := geometryAt
  intro hstride hstrideBound Cchart hCchart hCchartBound hchart Cforward hforward
    hForward hVtail hVactual _hprofile hcutoff hτfree hτfreeInv hτfreeHalf hτfreeDim
    r W ξn hξn hξle hξInvLate hW cells poly hp hmem Rrank hNlarge hrank hRankLarge V
    hcells bases Z
  have hExpMaster : Real.exp Pchart ≤ Real.exp Pmaster :=
    Real.exp_le_exp.mpr scalar.chart_master
  have hRiMaster (j) := (hRinv j).trans (Real.exp_le_exp.mpr scalar.radius_master)
  have hσLate (j) := (geometry.hσi j).trans (Real.exp_le_exp.mpr scalar.scale_late)
  have hτInvMaster : τ⁻¹ ≤ Real.exp Pmaster :=
    hτfreeInv.trans (Real.exp_le_exp.mpr scalar.physical_master.2)
  have hξone := hξle.trans (preparedModularCanonicalDetector_narrow_width_le_one (Fin nX)
    (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
    (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
      Pdetect pDetect pDetect α) Pphysical coarseTarget)
  obtain ⟨hNpos, hbases, hbox, hmass, hnormalizer, hmargin⟩ :=
    preparedModularGeneralDetector_late_positive_bounds B U basis S hb o μ ν hR hσ
      hσone Cforward Vtail hforward hVactual Cchart hCchart hchart
      (geometry.hbudgets Cchart hCchart hCchartBound).1 scalar.master_nonneg scalar.late
      geometry.hdimensions scalar.dimension_master scalar.ambient_master
      hRiMaster hσLate hSLate
      (fun j => (hForward j).trans hExpMaster) (fun j => (hVtail j).trans hExpMaster)
      poly hp hmem stride hstride
      (fun i => (hstrideBound i).trans (Real.exp_le_exp.mpr scalar.stride_master.2))
      hτfree hτInvMaster hτfreeHalf hτfreeDim hξn hξone hξInvLate
      N hrank cells hcells hNlarge hRankLarge
  let : ∀ i, NeZero (N i) := fun i => ⟨(hNpos i).ne'⟩
  have hMk := (hgainKernel α hαlower).2
  have hMkPk : (allocatedDetectedKernelCutoff s G
      (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect pDetect α : ℝ)
      ≤ Real.exp Pk := hMk.1
  have hMkP := hMkPk.trans (Real.exp_le_exp.mpr scalar.kernel_scale)
  have hKMaster : (Real.toNNReal (Real.exp pRadius) : ℝ) ≤ Real.exp Pmaster := by
    rw [Real.coe_toNNReal (Real.exp pRadius) (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr scalar.radius_master
  have consumer := preparedModularGeneralDirectDetectionFreeTrimSharedWidthInterface_of_geometry
    (B := B) (U := U) (basis := basis) (hR := hR) (hσ := hσ) (S := S) (P := Pscale)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (α := α) (τ := τ)
    (Q := Q) (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν) (μrows := μrows)
    hsm Pchart D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
    (Real.toNNReal (Real.exp pRadius)) geometry
  have completed := consumer scalar.late scalar.master_nonneg scalar.dimension_master
    scalar.kernel_master scalar.stride_master scalar.detect_master scalar.ambient_master
    hRone hRiMaster hσLate hSLate hKMaster (hcutoff.trans hExpMaster) hMkP hMkPk
    hstride hstrideBound Cchart hCchart hCchartBound hchart Cforward hforward
    (fun j => (hForward j).trans hExpMaster) (fun j => (hVtail j).trans hExpMaster) hVactual
    hBa hBi scalar.u_master scalar.model_master scalar.slice_model scalar.count_model hαlower hαone
    scalar.rho_master scalar.target_master scalar.gain_master scalar.coarse_master
    scalar.coarse_lower scalar.coarse_late scalar.physical_master scalar.degree_physical
    scalar.detector_physical scalar.variables_physical scalar.ambient_physical
    scalar.kernel_physical scalar.stride_physical scalar.gain_log scalar.precision scalar.xi_late
    hτfree hτfreeInv hξn hξle hξInvLate
  refine ⟨hNpos, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path pathLaw sides Sites e Tests _ Ldetect _ _ dims _ _ _ _
    Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hboxDetect hdense hcount hcomplexity hnorm
    budget'
  exact completed cells poly hp hmem hNlarge hrank hRankLarge hcells hbases hmass
    hnormalizer.2.2.1 Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hboxDetect hdense hcount
    hcomplexity hnorm hcapacity hMk.2

end Consumer
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

noncomputable def preparedUniformDegreeDirectMaster (m : ℕ)
    (Pchart D pRadius u pModel Qstride Pphysical : ℝ)
    (Prho target gainLog : Fin (m + 1) → ℝ) : ℝ :=
  Pchart + D + pRadius + u + pModel + allocatedModelTestLog u pModel + Qstride +
    Pphysical + ∑ s, (Prho s + target s + gainLog s + 32)

noncomputable def preparedUniformDegreeDirectCoarse (m : ℕ)
    (gainLog : Fin (m + 1) → ℝ) (requestedCoarse : ℝ) : ℝ :=
  max (∑ s, (gainLog s + 32)) requestedCoarse

noncomputable def preparedUniformDegreeDirectLate
    (Pmaster Pscale Pphysical coarseTarget extraLate : ℝ) : ℝ :=
  max Pmaster (max Pscale (max coarseTarget (max
    (2 * (spatialPrimitiveEnvelope Pphysical coarseTarget 0 +
      spatialTupleToleranceLog (spatialPrimitiveEnvelope Pphysical coarseTarget 0)) + 4)
    extraLate)))

theorem preparedUniformDegreeDirectScalarBounds_explicit
    (m : ℕ) (Cdetect : Fin (m + 1) → ℕ) (G : Type) [Fintype G]
    (nX count : ℕ) (Pchart D pRadius u pModel pSlice Qstride Pscale
      requestedCoarse extraLate : ℝ) (Prho : Fin (m + 1) → ℝ)
    (hchart : 0 ≤ Pchart) (hD : 0 ≤ D) (hradius : 0 ≤ pRadius)
    (hu : 0 ≤ u) (hmodel : 0 ≤ pModel) (hstride : 0 ≤ Qstride)
    (hrho : ∀ s, 0 ≤ Prho s) (hslice : pSlice ≤ pModel)
    (hcount : (count : ℝ) ≤ Real.exp pModel) :
    let pDetect := allocatedModelTestLog u pModel
    let gainLog := fun s : Fin (m + 1) =>
      slicedDetectionGainLog s.val (Cdetect s) count pDetect pDetect
        (2 * u + 4 * pModel + 7)
    let Pk := fun s : Fin (m + 1) =>
      scalarKernelLogarithmicBudget (Fin (s.val + 1)) G (gainLog s + pDetect + 4)
    let Pphysical : ℝ := ((m + 2 : ℕ) : ℝ) + nX + count + Qstride + ∑ s, Pk s
    let target := fun s : Fin (m + 1) =>
      gainLog s + 40 + coefficientErrorSpatialLog Pphysical
    let Pmaster := preparedUniformDegreeDirectMaster m Pchart D pRadius u pModel
      Qstride Pphysical Prho target gainLog
    let coarseTarget := preparedUniformDegreeDirectCoarse m gainLog requestedCoarse
    let Plate := preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget extraLate
    (∀ s, Pk s ≤ Pscale) →
    ∀ s : Fin (m + 1), PreparedUniformDegreeDirectScalarBounds m s.val nX count
      (Cdetect s) Pchart Pscale D (target s) (Pk s) (Prho s) Qstride Pmaster Plate
      (gainLog s) Pphysical coarseTarget pRadius u pModel pSlice := by
  intro pDetect gainLog Pk Pphysical target Pmaster coarseTarget Plate hkernelScale
  have hp : 0 ≤ pDetect := by dsimp only [pDetect, allocatedModelTestLog]; positivity
  have ha : 0 ≤ 2 * u + 4 * pModel + 7 := by positivity
  have hg (s) : 0 ≤ gainLog s :=
    slicedDetectionGainLog_nonneg s.val (Cdetect s) count hp hp ha
  have hk (s) : 0 ≤ Pk s := by
    dsimp only [Pk]
    rw [scalarKernelLogarithmicBudget_eq]
    have := hg s
    positivity
  have hkSum0 : 0 ≤ ∑ s, Pk s := Finset.sum_nonneg (fun s _ => hk s)
  have hkSum (s) : Pk s ≤ ∑ t, Pk t :=
    Finset.single_le_sum (fun t _ => hk t) (Finset.mem_univ s)
  have hphysEq : Pphysical = (m : ℝ) + 2 + nX + count + Qstride + ∑ s, Pk s := by
    simp only [Pphysical, Nat.cast_add, Nat.cast_ofNat]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnX0 : (0 : ℝ) ≤ nX := Nat.cast_nonneg nX
  have hcount0 : (0 : ℝ) ≤ count := Nat.cast_nonneg count
  have hphysical0 : 0 ≤ Pphysical := by
    linarith only [hphysEq, hm0, hnX0, hcount0, hstride, hkSum0]
  have hkernelPhysical (s) : Pk s ≤ Pphysical := by
    linarith only [hphysEq, hm0, hnX0, hcount0, hstride, hkSum s]
  have herror0 := coefficientErrorSpatialLog_nonneg hphysical0
  have ht (s) : 0 ≤ target s := by
    dsimp only [target]
    have := hg s
    positivity
  let total := ∑ s : Fin (m + 1), (Prho s + target s + gainLog s + 32)
  have hentry (s) : 0 ≤ Prho s + target s + gainLog s + 32 := by
    have := hrho s
    have := ht s
    have := hg s
    positivity
  have htotal0 : 0 ≤ total := Finset.sum_nonneg (fun s _ => hentry s)
  have htotal (s) : Prho s + target s + gainLog s + 32 ≤ total :=
    Finset.single_le_sum (fun s _ => hentry s) (Finset.mem_univ s)
  have hmasterEq : Pmaster =
      Pchart + D + pRadius + u + pModel + pDetect + Qstride + Pphysical + total := rfl
  have hmaster0 : 0 ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hu, hmodel, hp, hstride,
      hphysical0, htotal0]
  have hphysicalMaster : Pphysical ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hu, hmodel, hp, hstride, htotal0]
  have htotalMaster : total ≤ Pmaster := by
    linarith only [hmasterEq, hchart, hD, hradius, hu, hmodel, hp, hstride, hphysical0]
  have hlate : Pmaster ≤ Plate := le_max_left _ _
  have hscaleLate : Pscale ≤ Plate :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hcoarseLate : coarseTarget ≤ Plate :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hxiLate : 2 * (spatialPrimitiveEnvelope Pphysical coarseTarget 0 +
      spatialTupleToleranceLog (spatialPrimitiveEnvelope Pphysical coarseTarget 0)) + 4
      ≤ Plate :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  intro s
  have hsm : s.val ≤ m := Nat.le_of_lt_succ s.isLt
  have hsmReal : (s.val : ℝ) ≤ m := by exact_mod_cast hsm
  have hlocalMaster := (htotal s).trans htotalMaster
  have hgainEntry (t : Fin (m + 1)) : (0 : ℝ) ≤ gainLog t + 32 := by
    have := hg t
    positivity
  have hcoarseSum : gainLog s + 32 ≤ ∑ t, (gainLog t + 32) :=
    Finset.single_le_sum (fun t _ => hgainEntry t) (Finset.mem_univ s)
  refine {
    master_nonneg := hmaster0
    late := hlate
    chart_master := ?_
    dimension_master := ?_
    radius_master := ?_
    scale_late := hscaleLate
    kernel_scale := hkernelScale s
    kernel_master := ⟨hk s, (hkernelPhysical s).trans hphysicalMaster⟩
    stride_master := ⟨hstride, ?_⟩
    detect_master := ⟨hp, ?_⟩
    ambient_master := le_trans ?_ hphysicalMaster
    u_master := ⟨hu, ?_⟩
    model_master := ⟨hmodel, ?_⟩
    slice_model := hslice
    count_model := hcount
    rho_master := ⟨hrho s, ?_⟩
    target_master := ⟨ht s, ?_⟩
    gain_master := ⟨hg s, ?_⟩
    coarse_master := ?_
    coarse_lower := hcoarseSum.trans (le_max_left _ _)
    coarse_late := hcoarseLate
    physical_master := ⟨hphysical0, hphysicalMaster⟩
    degree_physical := ?_
    detector_physical := ?_
    variables_physical := ?_
    ambient_physical := ?_
    kernel_physical := hkernelPhysical s
    stride_physical := ?_
    gain_log := le_rfl
    precision := ?_
    xi_late := hxiLate }
  · linarith only [hmasterEq, hD, hradius, hu, hmodel, hp, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hradius, hu, hmodel, hp, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hu, hmodel, hp, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hradius, hu, hmodel, hp, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hradius, hu, hmodel, hstride, hphysical0, htotal0]
  · linarith only [hphysEq, hm0, hcount0, hstride, hkSum0]
  · linarith only [hmasterEq, hchart, hD, hradius, hmodel, hp, hstride, hphysical0, htotal0]
  · linarith only [hmasterEq, hchart, hD, hradius, hu, hp, hstride, hphysical0, htotal0]
  · linarith only [hlocalMaster, ht s, hg s]
  · linarith only [hlocalMaster, hrho s, hg s]
  · linarith only [hlocalMaster, hrho s, ht s]
  · linarith only [hlocalMaster, hrho s, ht s]
  · simp only [Nat.cast_add, Nat.cast_one]
    linarith only [hphysEq, hnX0, hcount0, hstride, hkSum0]
  · simp only [Nat.cast_add, Nat.cast_ofNat]
    linarith only [hphysEq, hsmReal, hnX0, hcount0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hnX0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hcount0, hstride, hkSum0]
  · linarith only [hphysEq, hm0, hnX0, hcount0, hkSum0]
  · dsimp only [target]
    linarith only

theorem preparedUniformDegreeDirectLate_extra
    (Pmaster Pscale Pphysical coarseTarget extraLate : ℝ) :
    extraLate ≤ preparedUniformDegreeDirectLate Pmaster Pscale Pphysical coarseTarget extraLate :=
  (le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))

theorem preparedUniformDegreeDirectCoarse_requested
    (m : ℕ) (gainLog : Fin (m + 1) → ℝ) (requestedCoarse : ℝ) :
    requestedCoarse ≤ preparedUniformDegreeDirectCoarse m gainLog requestedCoarse :=
  le_max_right _ _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped Classical BigOperators NNReal

attribute [local instance 2000] fullBooleanRowSetFintype

variable {m s nX : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
variable (selection : Fin (s + 1) ↪ G) (Pdetect : Polynomial ℕ)
variable {Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical
  coarseTarget pRadius u pModel pSlice α : ℝ}

local notation "pDetect" => allocatedModelTestLog u pModel
local notation "canonicalWidth" => normalizedTupleNarrowWidth (Fin nX)
  (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
  (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
    Pdetect pDetect pDetect α) Pphysical coarseTarget

theorem preparedUniformDegreeCanonicalWidth_inv
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant s Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius u pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s
      (sampledSupportedSlicedDetectionConstant s Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * u + 4 * pModel + 7) pGain)
    (hαlower : Real.exp (-(2 * u + 4 * pModel + 7)) ≤ α) :
    canonicalWidth⁻¹ ≤ Real.exp Plate := by
  have hMk := (geometryAt.2 α hαlower).2.1
  have hCoarse : 0 ≤ coarseTarget := by
    linarith only [scalar.gain_master.1, scalar.coarse_lower]
  have hwidth := preparedModularDetector_narrow_width B selection scalar.physical_master.1
    hCoarse (hMk.trans (Real.exp_le_exp.mpr scalar.kernel_physical))
    scalar.detector_physical scalar.variables_physical scalar.ambient_physical
  exact hwidth.2.trans (Real.exp_le_exp.mpr scalar.xi_late)

theorem preparedUniformDegreeSharedWidth
    (scalar : PreparedUniformDegreeDirectScalarBounds m s nX
      (Fintype.card (LayerSamplerVariables G I n B))
      (sampledSupportedSlicedDetectionConstant s Pdetect)
      Pchart Pscale D target Pk Prho Qstride Pmaster Plate pGain Pphysical coarseTarget
      pRadius u pModel pSlice)
    (geometryAt : PreparedUniformDegreeGeometryAt B U basis S s
      (sampledSupportedSlicedDetectionConstant s Pdetect) nX
      Pchart Pscale D target Pk Prho Qstride pDetect pRadius
      (2 * u + 4 * pModel + 7) pGain)
    (hαlower : Real.exp (-(2 * u + 4 * pModel + 7)) ≤ α) :
    let ξ := Real.exp (-Plate)
    0 < ξ ∧ ξ⁻¹ = Real.exp Plate ∧ ξ ≤ canonicalWidth := by
  have hinv := preparedUniformDegreeCanonicalWidth_inv B U basis S selection Pdetect
    scalar geometryAt hαlower
  have hpositive := normalizedTupleNarrowWidth_pos (Fin nX)
    (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
    (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B))
      Pdetect pDetect pDetect α) Pphysical coarseTarget
  have h := sharedWidthPreparedChoice (fun _ : Unit => canonicalWidth) Plate
    (fun _ => hpositive) (fun _ => hinv)
  exact ⟨h.1, h.2.1, h.2.2 ()⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical BigOperators NNReal

theorem exists_preparedUniformDegreeDirectMaster_budget (m A : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {P Pchart D pRadius u pModel Qstride Pphysical : ℝ}
      {Prho target gainLog : Fin (m + 1) → ℝ},
      0 ≤ P →
      Pchart ≤ (P + A) ^ A → D ≤ (P + A) ^ A → pRadius ≤ (P + A) ^ A →
      u ≤ (P + A) ^ A → pModel ≤ (P + A) ^ A →
      Qstride ≤ (P + A) ^ A → Pphysical ≤ (P + A) ^ A →
      (∀ s, Prho s ≤ (P + A) ^ A) → (∀ s, target s ≤ (P + A) ^ A) →
      (∀ s, gainLog s ≤ (P + A) ^ A) →
      preparedUniformDegreeDirectMaster m Pchart D pRadius u pModel Qstride Pphysical
        Prho target gainLog ≤ (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let b := (X + Polynomial.C A) ^ A
  let poly := 14 * b + 12 + Polynomial.C (m + 1) * (3 * b + 32)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget poly
  refine ⟨C, hC, ?_⟩
  intro P Pchart D pRadius u pModel Qstride Pphysical Prho target gainLog
    hP hchart hD hradius hu hmodel hstride hphysical hrho htarget hgain
  have hsum : (∑ s, (Prho s + target s + gainLog s + 32)) ≤
      ((m + 1 : ℕ) : ℝ) * (3 * (P + A) ^ A + 32) := by
    calc
      _ ≤ ∑ _s : Fin (m + 1), (3 * (P + A) ^ A + 32) := by
        apply Finset.sum_le_sum
        intro s _
        linarith only [hrho s, htarget s, hgain s]
      _ = _ := by simp [mul_add]
  have htotal : preparedUniformDegreeDirectMaster m Pchart D pRadius u pModel Qstride
      Pphysical Prho target gainLog ≤
      14 * (P + A) ^ A + 12 + ((m + 1 : ℕ) : ℝ) * (3 * (P + A) ^ A + 32) := by
    unfold preparedUniformDegreeDirectMaster allocatedModelTestLog
    linarith only [hchart, hD, hradius, hu, hmodel, hstride, hphysical, hsum]
  apply htotal.trans
  simpa [poly, X, b, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.SharedWidthPreparedShortForecastSourceModelAttachment
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

def SharedWidthPreparedCenteredForecastModelInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := hξle.trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let required := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) 0 (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) pSlice ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let budget := r.nativeBudget
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      u + 2 * p + max (max budget (3 * PforecastNative + 3))
        (2 * u + 4 * p + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * u + 4 * p + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ forecastCap) →
    ∀ (input : integerBox N → ℂ), (∀ v, ‖input v‖ ≤ Real.exp p) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : Fin nX → ℕ) 0 commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (v : integerBox N) => W.eval N poly v.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm pathLaw physical slices tests err ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
        err (forecast f)‖ ≤ Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ,
        Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ centeredLaw) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ centeredLaw) ≤ Real.exp (-u)

omit [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [μ.IsAddLeftInvariant] in

theorem sharedWidthPreparedCenteredForecastModelInterface_of_radius
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hMaster : 0 ≤ Pmaster) (hLate : Pmaster ≤ Plate)
    (hu : 0 ≤ u) (hp : 0 ≤ p)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hCtail : Ctail ≤ Real.exp p)
    (hForecastCap : 0 ≤ forecastCap) (hForecastCapP : forecastCap ≤ Real.exp p)
    (hSource : SharedWidthPreparedCenteredModelMarginalRadiusInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) («α» := α) (τ := τ) (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter, hweight,
      hexcess, hdetect⟩ :=
    hSource hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn hξle hξLate cells poly hpoly hmem hsize hrank hRank hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  refine ⟨hweight, ?_⟩
  intro pathLaw sides Sites e hrootSum physical
  let : Nonempty Sites := by
    have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
      cases k with
      | inl g => exact S.positive
      | inr j => exact allocatedPrincipalSides_pos B U basis S j
    let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
    exact (integerBox_nonempty sides).to_subtype
  refine ⟨hexcess, ?_⟩
  intro Tests instTests Ldetect instLie instAlg dims instTopo instAdd instSmul instT2
    Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hSlices hDense
    hnum hcomplex hcap budget tests Forecast instForecast forecast PforecastNative massLog
    hForecastNative hMassLog hModelPrecision Term instTerm coefficient centerConstant twists
    hCoeffMass hApprox hForecast input hinput
  let : ∀ i, NeZero (N i) := fun i => ⟨(hN i).ne'⟩
  have hKp : Kslice ≤ Real.exp p := Real.exp_le_exp.mpr hSliceLog
  have hCap := marginalCap_max_one_exp_bound hp hCtail
  have hα : 0 < α := (forecastAugmentedUnitThreshold_bounds hu hp
    (Real.exp_nonneg _) (zero_le_one.trans hCap.1) hKp hCap.2 hForecastCapP).1
  have hbudget : 0 ≤ budget :=
    (((Classical.choose_spec (exists_preparedModularGeneralDetector_resource_budget
      (preparedModularGeneralDetectorConstants m 0) (0 + 1))).2 hMaster hLate).1).nativeBudget.1
  have hslices := preparedCenteredForecast_slice_family_bounds B U basis S slices hDense
  have htests (z) (j) (t : Sites) : ‖tests z j t‖ ≤ 1 :=
    preparedCenteredForecast_niltest_star_eval_bound (Vdetect z j) (hcap z j)
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t))
  have hmodelDetect (signal : (Fin nX → ℤ) → ℂ)
      (hsignal : ∀ t, ‖signal t‖ ≤ 1)
      (hzero : ∀ t, t ∉ integerBox N → signal t = 0)
      (hlarge : α ≤ sampledSliceSeminorm pathLaw
        (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices tests signal) :=
    hdetect Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hSlices hDense
      hnum hcomplex hcap signal hα hsignal hzero hlarge
  have hExcessCap := (FiniteProbabilityWeights.excessMass_max_one_le
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox)
    (pathLaw.siteLaw physical) Ctail).trans hexcess
  exact exists_centered_forecast_twist_model N poly budget PforecastNative hbudget hForecastNative
    μ centeredLaw hweight physical
    (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val))
    (fun _ _ => rfl) slices tests forecast hu hp hMassLog (Real.exp_nonneg _)
    hCap.1 hForecastCap hKp hCap.2 hForecastCapP hModelPrecision
    hslices.1 hslices.2 htests hForecast hmodelDetect Term coefficient centerConstant twists
    hCoeffMass hApprox hExcessCap le_rfl input hinput

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

def SharedWidthPreparedCenteredForecastEarlyWidthModelInterface
    (g₀ Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ) : Prop :=
    SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      (τ := Real.exp (-(g₀ + (nX : ℝ) + 8)))
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget

omit [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
  [μ.IsAddLeftInvariant] in

theorem sharedWidthPreparedCenteredForecastEarlyWidthModelInterface_of_model
    (g₀ Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hModel : SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      (τ := Real.exp (-(g₀ + (nX : ℝ) + 8)))
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    SharedWidthPreparedCenteredForecastEarlyWidthModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      g₀ Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := hModel

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

variable (Good : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

def SharedWidthPreparedCenteredForecastModelExtensionInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget extraRequired : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let hξone : ξn ≤ 1 := hξle.trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let modelRequired := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    let required := max modelRequired extraRequired
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∃ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    ∃ hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    Good poly hmem V bases centeredLaw ∧
    let pathLaw := centeredFiniteMarginal μ centeredLaw hweight
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    letI : Nonempty Sites := by
      have hpos (k : LayerSamplerVariables G I n B) : 0 < sides k := by
        cases k with
        | inl g => exact S.positive
        | inr j => exact allocatedPrincipalSides_pos B U basis S j
      let : ∀ k, NeZero (sides k) := fun k => ⟨(hpos k).ne'⟩
      exact (integerBox_nonempty sides).to_subtype
    let hrootSum := fun t : Sites => allocatedParameterBox_root_bound B U basis S t
    let physical := narrowPhysicalSiteMap (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) hW hτSpatial hξone N hN
      _hmargin e hrootSum
    (FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).excessMass
      (pathLaw.siteLaw physical) Ctail ≤ 6 * positiveProjectionAccuracy E ∧
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) 0 (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) pSlice ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let budget := r.nativeBudget
    let tests := fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))
    ∀ {Forecast : Type} [Nonempty Forecast]
      (forecast : Forecast → integerBox N → ℂ)
      {PforecastNative massLog : ℝ},
      0 ≤ PforecastNative → 0 ≤ massLog →
      u + 2 * p + max (max budget (3 * PforecastNative + 3))
        (2 * u + 4 * p + massLog + 20) + 32 ≤ E →
    ∀ (Term : Forecast → Type) [∀ f, Fintype (Term f)]
      (coefficient : ∀ f, Term f → ℂ)
      (centerConstant : Forecast → ∀ j, J j → ℝ)
      (twists : ∀ f, Term f → NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
        (Real.exp (3 * PforecastNative + 3)) (Real.exp (3 * PforecastNative + 3))
        ⟨Real.exp (3 * PforecastNative + 3), Real.exp_nonneg _⟩),
      (∀ f, (∑ i, ‖coefficient f i‖) ≤ Real.exp massLog) →
      (∀ f v, ‖forecast f v - ∑ i, coefficient f i *
        (twists f i).eval N (fun j => subtractConstant (centerConstant f j) (poly j)) v.val‖ ≤
          Real.exp (-(2 * u + 4 * p + 12))) →
      (∀ f v, ‖forecast f v‖ ≤ forecastCap) →
    ∀ (input : integerBox N → ℂ), (∀ v, ‖input v‖ ≤ Real.exp p) →
    let commonBudget := max budget (3 * PforecastNative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + massLog + 20)
    ∃ (nterms : ℕ) (_ : 0 < nterms)
      (models : Fin nterms → (integerBox N → ℂ))
      (coeff : Fin nterms → ℝ) (err : integerBox N → ℂ),
      (∀ i, models i ∈ twistedNativeSampleFunctions (1 : Fin nX → ℕ) 0 commonBudget
        (fun v : integerBox N => v.val)
        (fun (W : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
          (Real.exp commonBudget) (Real.exp commonBudget)
          ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
          (v : integerBox N) => W.eval N poly v.val)) ∧
      input = (∑ i, coeff i • models i) + err ∧
      (∑ i, |coeff i|) ≤ Real.exp (Qmodel + 2) ∧
      sampledSliceSeminorm pathLaw physical slices tests err ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
        err (forecast f)‖ ≤ Real.exp (-u)) ∧
      (nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) ∧
      ∀ errLocal : CoefficientTorus (K := LayerSamplerVariables G I n B) U × Path → ℂ,
        Measurable errLocal →
        (∀ center z, ∃ j, errLocal (center, z) =
          𝔼 t ∈ slices z j, err (physical z t) * tests z j t) →
        Integrable errLocal (centeredFiniteProbabilityMeasure μ centeredLaw) ∧
          (∫ y, ‖errLocal y‖ ∂centeredFiniteProbabilityMeasure μ centeredLaw) ≤ Real.exp (-u)

def SharedWidthPreparedCenteredForecastModelExtraDataInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget extraRequired : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ {E : ℝ},
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn)
      (hξle : ξn ≤ normalizedTupleNarrowWidth (Fin nX)
        (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
        (allocatedDetectedKernelCutoff 0 G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
        Pphysical coarseTarget),
    ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    let _hξone : ξn ≤ 1 := hξle.trans (min_le_left _ _)
    let Pmarginal := r.Pproj
    let modelRequired := max r.required ((max Pmarginal E + preparedCenteredMarginalExponent m) ^
      preparedCenteredMarginalExponent m)
    let required := max modelRequired extraRequired
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∀ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (_hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let _Path := bases × rectangularWeightIndices 0 V 1
    let Zcenter := fun center => selectedJointDensityMass bases stride cells V
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
    ∀ hnormalizerCenter : ∀ center,
      |Zcenter center - 1| ≤ Real.exp (-E) ∧
      Zcenter center ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
      0 < Zcenter center ∧ (Zcenter center)⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hnormalizerCenter center).2.2.1
    Good poly hmem V bases centeredLaw

theorem sharedWidthPreparedCenteredForecastModelExtension_of_model
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extraRequired : ℝ)
    (hModel : SharedWidthPreparedCenteredForecastModelInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget)
    (hExtra : SharedWidthPreparedCenteredForecastModelExtraDataInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (Good := Good)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extraRequired) :
    SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extraRequired := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  have hsizeModel (i) : Real.exp modelRequired ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (hsize i)
  have hRankModel : Real.exp modelRequired ≤ Rrank :=
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans hRank
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter, hweight, hrest⟩ :=
    hModel hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn hξle hξLate cells poly hpoly hmem hsizeModel hrank hRankModel hCells
  have hgood := hExtra hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
    hξn hξle hξLate cells poly hpoly hmem hsize hrank hRank hCells
    hN hbases hbox hmass hnormalizer hmargin hnormalizerCenter
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  exact ⟨hweight, hgood, hrest⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
variable [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

variable (Good Extra : ∀ (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ)),
  (∀ j ex, coefficients (poly j) ex ∈ U j) →
  ∀ (width : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ)
    (bases : Finset (Fin nX → ℤ)),
    (CoefficientTorus (K := LayerSamplerVariables G I n B) U →
      FiniteProbabilityWeights (bases × rectangularWeightIndices 0 width 1)) → Prop)

theorem sharedWidthPreparedCenteredForecastModelExtension_and
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extra₁ extra₂ : ℝ)
    (hModel : SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ) (Good := Good)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget extra₁)
    (hExtra : SharedWidthPreparedCenteredForecastModelExtraDataInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (Good := Extra)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget (max extra₁ extra₂)) :
    SharedWidthPreparedCenteredForecastModelExtensionInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ) (Good := fun poly hm width bases law =>
        Good poly hm width bases law ∧ Extra poly hm width bases law)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget (max extra₁ extra₂) := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff E hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z
  have hcutoffPrevious : max modelRequired extra₁ ≤ required :=
    max_le (le_max_left _ _) ((le_max_left extra₁ extra₂).trans (le_max_right _ _))
  have hsizeModel (i) : Real.exp (max modelRequired extra₁) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr hcutoffPrevious).trans (hsize i)
  have hRankModel : Real.exp (max modelRequired extra₁) ≤ Rrank :=
    (Real.exp_le_exp.mpr hcutoffPrevious).trans hRank
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, hnormalizerCenter, hweight, hgood, hrest⟩ :=
    hModel hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
      hξn hξle hξLate cells poly hpoly hmem hsizeModel hrank hRankModel hCells
  have hextra := hExtra hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff (E := E) hτSpatial hτInv hτHalf hτDim
    hξn hξle hξLate cells poly hpoly hmem hsize hrank hRank hCells
    hN hbases hbox hmass hnormalizer hmargin hnormalizerCenter
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path Zcenter
  refine ⟨hnormalizerCenter, ?_⟩
  intro centeredLaw
  exact ⟨hweight, ⟨hgood, hextra⟩, hrest⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}
variable (prep : RankPreparationFamily X₀ J₀ m)
local notation "kernel" => EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))
local notation "blocks" => EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))
local notation "axes" => PreparedSamplerContinuous prep
local notation "transverse" => preparedSamplerTransverse prep
local notation "coords" => (fun j : Fin m => RankPreparationLayer.Coord (prep j))
variable (U : ∀ j, Submodule ℝ (coords j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (transverse j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := kernel) (I := axes) (n := transverse) (J := coords) blocks U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ kernel) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (axes j)) (transverse j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables kernel axes transverse blocks))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := axes) U b S.value
local notation "degree" => layerSamplerDegree axes transverse
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => blocks (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => blocks (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides blocks U b S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos blocks U b S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (axes j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource blocks U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource blocks U b hR hσ S
local notation "reference" => allocatedLongJetReference blocks U b S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity blocks U b hb o hR hσ S

def SharedWidthPreparedCenteredShortForecastGoodModelInterface
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (B0 gainLog gain Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) : Prop := by
  exact SharedWidthPreparedCenteredForecastModelExtensionInterface
    (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    (Good := PreparedCenteredShortForecastGoodProperty (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ
      stride gainLog gain Qgood spatialEmbedding)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    (preparedCenteredShortForecastGoodRequired m B0 Pgood)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

variable {m nX M : ℕ} {X₀ J₀ : Type}
variable (prep : RankPreparationFamily X₀ J₀ m)
local notation "kernel" => EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))
local notation "blocks" => EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))
local notation "axes" => PreparedSamplerContinuous prep
local notation "transverse" => preparedSamplerTransverse prep
local notation "coords" => (fun j : Fin m => RankPreparationLayer.Coord (prep j))
variable (U : ∀ j, Submodule ℝ (coords j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (transverse j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := kernel) (I := axes) (n := transverse) (J := coords) blocks U b R σ)
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (0 + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (0 + 1))))
variable (selection : Fin (0 + 1) ↪ kernel) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog uSource pModel
local notation "qDetect" => allocatedModelTestLog uSource pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (axes j)) (transverse j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables kernel axes transverse blocks))
variable (τ u p forecastCap : ℝ)
local notation "α" => forecastAugmentedUnitThreshold u p Kslice (max 1 Ctail) forecastCap
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := axes) U b S.value
local notation "degree" => layerSamplerDegree axes transverse
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => blocks (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => blocks (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides blocks U b S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos blocks U b S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (axes j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource blocks U b hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource blocks U b hR hσ S
local notation "reference" => allocatedLongJetReference blocks U b S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (coords j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable [CompactSpace (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U)]
variable (μ : Measure (CoefficientTorus (K := LayerSamplerVariables kernel axes transverse blocks) U))
variable [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (0 + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity blocks U b hb o hR hσ S

structure SharedWidthPreparedCenteredShortForecastGoodBounds
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ}
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (u p forecastCap : ℝ)
    (Pchart Qstride Pmaster Plate Pphysical coarseTarget : ℝ)
    (B0 Vlog gainLog gain Pwidth P₀ Pgood : ℝ) (Qgood : ℕ) (D : ℝ) : Prop where
  hcert : PreparedShortCertifiedSameScaleBadProductInterface (nX := nX) (M := M) prep U b S B0 (gainLog + 8) Vlog Qgood
  hnX : 0 < nX
  hσ1 : ∀ j, σ j ≤ 1
  hsmall : ∀ C : Fin m → ℝ, (∀ j, 0 ≤ C j) →
      (∀ j, C j ≤ Real.exp Pchart) →
      ∀ j, C j * ((Fintype.card ((PreparedSamplerContinuous prep) j) : ℝ) + 1) * R j ≤ 1/4
  hMaster : 0 ≤ Pmaster
  hLate : Pmaster ≤ Plate
  hd : AllocatedComparisonDimensions (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) (Fin (0 + 1)) (fun j : Fin m => (boundedBooleanJetRows (Fin (0 + 1)) (j.val + 1) : Type)) D
  hD : D ≤ Pmaster
  hnMaster : (nX : ℝ) ≤ Pmaster
  hRi : ∀ j, (R j)⁻¹ ≤ Real.exp Pmaster
  hσi : ∀ j, (σ j)⁻¹ ≤ Real.exp Plate
  hS : (S.value : ℝ) ≤ Real.exp Plate
  hchartB : Pchart ≤ B0
  hprojection : (preparedModularGeneralDetectorResources
      (preparedModularGeneralDetectorConstants m 0) (0 + 1) Pmaster Plate).Pproj ≤ Pwidth
  hphysical : jointPhysicalBaseLog Pwidth (gainLog + 8) Vlog ≤ B0
  hVlog : 0 ≤ Vlog
  hQexp : (Qgood : ℝ) ≤ Real.exp Vlog
  hP₀ : 0 ≤ P₀
  hnP₀ : (nX : ℝ) ≤ P₀
  hgP₀ : gainLog ≤ P₀
  hcutoffP : (P₀ + preparedCenteredShortForecastSpatialExponent m) ^
      preparedCenteredShortForecastSpatialExponent m ≤ Pgood
  hBP : B0 ≤ Pgood
  hwidthP : Pwidth ≤ Pgood
  hg : 0 ≤ gainLog
  hgP : gainLog + 8 ≤ Pgood
  hgain : Real.exp (-gainLog) ≤ gain
  hstrideWidth : Qstride ≤ Pwidth
  hτWidth : Pphysical ≤ Pwidth
  hξWidth : Plate ≤ Pwidth

theorem sharedWidthPreparedCenteredShortForecastGoodExtraData
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (B0 Vlog gainLog gain Pwidth P₀ Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
    {D : ℝ}
    (H : SharedWidthPreparedCenteredShortForecastGoodBounds (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S)
      (selection := selection) (Pdetect := Pdetect) (uSource := uSource)
      (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
      (u := u) (p := p) (forecastCap := forecastCap)
      Pchart Qstride Pmaster Plate Pphysical coarseTarget
      B0 Vlog gainLog gain Pwidth P₀ Pgood Qgood D) :
    SharedWidthPreparedCenteredForecastModelExtraDataInterface
      (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o)
      (Good := PreparedCenteredShortForecastGoodProperty (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ
        stride gainLog gain Qgood spatialEmbedding)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      (preparedCenteredShortForecastGoodRequired m B0 Pgood) := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff Eforecast hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξle hξLate hW hξone Pmarginal modelRequired required cells poly hpoly hmem Rrank
    hsize hrank hRank V hCells bases Z hN hbases hbox hmass hnormalizer hmargin
    Path Zcenter hnormalizerCenter centeredLaw
  have hsizeGood (i) : Real.exp (preparedCenteredShortForecastGoodRequired m B0 Pgood) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (le_max_right _ _)).trans (hsize i)
  have hRankGood : Real.exp (preparedCenteredShortForecastGoodRequired m B0 Pgood) ≤ Rrank :=
    (Real.exp_le_exp.mpr (le_max_right _ _)).trans hRank
  exact (exists_preparedCentered_short_forecastGoodData m).choose_spec.choose_spec.2.2.2 (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀) prep U b S B0 Vlog gainLog gain Qgood H.hcert
    bW hb o Cforward Vtail hforward hVactual hR hσ H.hσ1 C hC hchart
    (H.hsmall C hC hCbound)
    (Pchart := Pchart) (Pmaster := Pmaster) (Plate := Plate) (D := D)
    (Pwidth := Pwidth) (P₀ := P₀) (P := Pgood)
    hprofile hForward hVtail H.hchartB H.hMaster H.hLate H.hd H.hD H.hnMaster H.hRi H.hσi H.hS
    H.hprojection H.hphysical H.hVlog H.hQexp H.hP₀ H.hnP₀ H.hgP₀ H.hcutoffP H.hBP H.hwidthP H.hg H.hgP H.hgain
    μ ν poly hpoly hmem stride hstride
    (fun i => (hstrideBound i).trans (Real.exp_le_exp.mpr H.hstrideWidth))
    hτSpatial (hτInv.trans (Real.exp_le_exp.mpr H.hτWidth)) hξn hξone (hξLate.trans (Real.exp_le_exp.mpr H.hξWidth))
    N hN hsizeGood hrank hRankGood cells hCells bases hbases hmass
    hnormalizerCenter H.hnX spatialEmbedding

theorem sharedWidthPreparedCenteredShortForecastGoodModelInterface_of_model
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (B0 Vlog gainLog gain Pwidth P₀ Pgood : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
    {D : ℝ}
    (H : SharedWidthPreparedCenteredShortForecastGoodBounds (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S)
      (selection := selection) (Pdetect := Pdetect) (uSource := uSource)
      (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
      (u := u) (p := p) (forecastCap := forecastCap)
      Pchart Qstride Pmaster Plate Pphysical coarseTarget
      B0 Vlog gainLog gain Pwidth P₀ Pgood Qgood D)
    (hModel : SharedWidthPreparedCenteredForecastModelInterface
      (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    SharedWidthPreparedCenteredShortForecastGoodModelInterface (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      B0 gainLog gain Pgood Qgood spatialEmbedding := by
  apply sharedWidthPreparedCenteredForecastModelExtension_of_model
    (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (μ := μ)
    (Good := PreparedCenteredShortForecastGoodProperty (m := m) (nX := nX) (M := M) prep U b S bW hb o hR hσ μ
      stride gainLog gain Qgood spatialEmbedding)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    (preparedCenteredShortForecastGoodRequired m B0 Pgood) hModel
  exact sharedWidthPreparedCenteredShortForecastGoodExtraData (m := m) (nX := nX) (M := M)
    (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    B0 Vlog gainLog gain Pwidth P₀ Pgood Qgood spatialEmbedding
    H

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

theorem sharedWidthPreparedShortForecastSourceModelAttachment
    {m nX M : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    (U : ∀ j : Fin m, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale
      (G := EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (I := PreparedSamplerContinuous prep) (n := preparedSamplerTransverse prep)
      (J := fun j => RankPreparationLayer.Coord (prep j))
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))) U b R σ)
    (selection : Fin (0 + 1) ↪ EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
    (stride N : Fin nX → ℕ) (Pdetect : Polynomial ℕ) (uSource pModel pSlice : ℝ)
    (Vtail : Fin m → ℝ≥0) (τ u p forecastCap : ℝ)
    {Q : Fin m → Type} [∀ j, Fintype (Q j)]
    (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Basis (Q j) ℤ
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables
      (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))
      (PreparedSamplerContinuous prep) (preparedSamplerTransverse prep)
      (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) U))
    [IsProbabilityMeasure μ]
    [μ.IsAddLeftInvariant]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (baseB0 Vlog gainLog gain Pwidth : ℝ) (Qgood : ℕ)
    (spatialEmbedding : Fin 2 × Fin nX ↪ (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M))))
    {D : ℝ}
    (H : PreparedShortForecastSourceRawBounds (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S)
      (selection := selection) (Pdetect := Pdetect) (uSource := uSource)
      (pModel := pModel) (pSlice := pSlice) (Vtail := Vtail)
      (u := u) (p := p) (forecastCap := forecastCap)
      Pchart Qstride Pmaster Plate Pphysical coarseTarget
      baseB0 Vlog gainLog gain Pwidth Qgood D)
    (hLateWidth : Plate ≤ Pwidth)
    (hModel : SharedWidthPreparedCenteredForecastModelInterface
      (G := (EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)))) (I := (PreparedSamplerContinuous prep)) (n := (preparedSamplerTransverse prep)) (J := (fun j : Fin m => RankPreparationLayer.Coord (prep j)))
      (B := (EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M)))) (U := U) (basis := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    let Bcert := preparedForecastGoodCertificateBudget baseB0 Pchart Pwidth gainLog Vlog
    let Pgood := preparedForecastGoodAnalyticBudget
      (preparedCenteredShortForecastSpatialExponent m) baseB0 Pchart Pwidth gainLog Vlog
    SharedWidthPreparedCenteredShortForecastGoodModelInterface (m := m) (nX := nX) (M := M)
      (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
      (hb := hb) (o := o) (bW := bW) (μ := μ)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
      Bcert gainLog gain Pgood Qgood spatialEmbedding := by
  intro Bcert Pgood
  have Hgood := preparedShortForecastSourceRawBounds_to_good
    (m := m) (nX := nX) (M := M) prep U b S selection
    Pdetect uSource pModel pSlice Vtail u p forecastCap
    Pchart Qstride Pmaster Plate Pphysical coarseTarget
    baseB0 Vlog gainLog gain Pwidth Qgood D H
  have Hshared : SharedWidthPreparedCenteredShortForecastGoodBounds prep U b S selection
      Pdetect uSource pModel pSlice Vtail u p forecastCap
      Pchart Qstride Pmaster Plate Pphysical coarseTarget
      Bcert Vlog gainLog gain Pwidth Pchart Pgood Qgood D := {
    hcert := Hgood.hcert
    hnX := Hgood.hnX
    hσ1 := Hgood.hσ1
    hsmall := Hgood.hsmall
    hMaster := Hgood.hMaster
    hLate := Hgood.hLate
    hd := Hgood.hd
    hD := Hgood.hD
    hnMaster := Hgood.hnMaster
    hRi := Hgood.hRi
    hσi := Hgood.hσi
    hS := Hgood.hS
    hchartB := Hgood.hchartB
    hprojection := Hgood.hprojection
    hphysical := Hgood.hphysical
    hVlog := Hgood.hVlog
    hQexp := Hgood.hQexp
    hP₀ := Hgood.hP₀
    hnP₀ := Hgood.hnP₀
    hgP₀ := Hgood.hgP₀
    hcutoffP := Hgood.hcutoffP
    hBP := Hgood.hBP
    hwidthP := Hgood.hwidthP
    hg := Hgood.hg
    hgP := Hgood.hgP
    hgain := Hgood.hgain
    hstrideWidth := Hgood.hstrideWidth
    hτWidth := Hgood.hτWidth
    hξWidth := hLateWidth }
  exact sharedWidthPreparedCenteredShortForecastGoodModelInterface_of_model
    (m := m) (nX := nX) (M := M) (X₀ := X₀) (J₀ := J₀)
    (prep := prep) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (uSource := uSource) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (τ := τ) (u := u) (p := p) (forecastCap := forecastCap)
    (hb := hb) (o := o) (bW := bW) (μ := μ) (ν := ν)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget
    Bcert Vlog gainLog gain Pwidth Pchart Pgood Qgood spatialEmbedding
    (D := D) Hshared hModel

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.RelativePatchPositivePowerInduction
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

theorem integerBox_real_expect_eq_residue {X : Type*} [Fintype X] [DecidableEq X]
    (N : X → ℕ) [∀ i, NeZero (N i)] (f : (X → ℤ) → ℝ) :
    (𝔼 x ∈ integerBox N, f x) = 𝔼 u, f (residueBoxIntegerPoint N u) := by
  symm
  apply Finset.expect_bij (fun u _ => residueBoxIntegerPoint N u)
  · intro u _
    exact (mem_integerBox N _).mpr (fun i =>
      ⟨Int.natCast_nonneg _, by
        change ((u i).val : ℤ) < N i
        exact_mod_cast (u i).val_lt⟩)
  · intro u _
    rfl
  · intro u _ v _ h
    funext i
    apply ZMod.val_injective
    have hi := congrFun h i
    dsimp only [residueBoxIntegerPoint] at hi
    exact_mod_cast hi
  · intro x hx
    have hx' := (mem_integerBox N x).mp hx
    refine ⟨fun i => (x i : ZMod (N i)), Finset.mem_univ _, ?_⟩
    funext i
    dsimp only [residueBoxIntegerPoint]
    rw [ZMod.val_intCast, Int.emod_eq_of_lt (hx' i).1 (hx' i).2]

theorem relativePatchSliceScore_identity {X : Type*} [Fintype X]
    {s d : ℕ} (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ)
    (A : PolynomialPatch X s d) :
    relativePatchSliceScore (ResidueBoxSlice.identity N) f a A =
      relativePatchBoxScore N f a A := by
  unfold relativePatchSliceScore relativePatchBoxScore
  simp only [ResidueBoxSlice.identity, ResidueBoxSlice.point, zero_add, one_mul]
  apply Finset.expect_bij (fun t _ i => ((t i).val : ℤ))
  · intro t _
    exact (mem_integerBox N _).mpr (fun i =>
      ⟨Int.natCast_nonneg _, by exact_mod_cast (t i).isLt⟩)
  · intro t _
    simp only [Int.cast_natCast]
  · intro t _ u _ h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun h i
  · intro x hx
    have hx' := (mem_integerBox N x).mp hx
    refine ⟨fun i => ⟨(x i).toNat, by have := hx' i; omega⟩, Finset.mem_univ _, ?_⟩
    funext i
    exact Int.toNat_of_nonneg (hx' i).1

theorem exists_initial_relative_absolute_rule (n₀ : ℕ) [NeZero n₀]
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℕ, 2 ≤ C ∧ ∃ xi : ℝ, 0 < xi ∧
      ∀ {p a : ℝ}, 2 ≤ p → Real.exp (-p) ≤ a →
        RelativePatchAbsoluteRule (k - 2) n₀ ((p + 2) ^ (C + 1)) a ((1 + xi) * a)
          ⌊(p + 2) ^ C⌋₊ := by
  obtain ⟨C, hC, xi, hxi, habs⟩ := exists_absolute_crt_threshold_rule (J := Fin n₀) k hk
  refine ⟨C, hC, xi, hxi, ?_⟩
  intro p a hp ha N hprime hinj _hcomparable hN f hf hfree hmean
  let : ∀ i, NeZero (N i) := fun i => ⟨(hprime i).ne_zero⟩
  let : NeZero (∏ i, N i) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hprime i).ne_zero)⟩
  let x := (p + 2) ^ C
  let cost := (p + 2) ^ (C + 1)
  have hx : 0 ≤ x := pow_nonneg (by linarith) _
  have hcost : 2 * x ≤ cost := by
    dsimp only [cost]
    rw [pow_succ]
    change 2 * x ≤ x * (p + 2)
    nlinarith
  have hxcost : x ≤ cost := by linarith
  have hmem (u : ∀ i, ZMod (N i)) : residueBoxIntegerPoint N u ∈ integerBox N :=
    (mem_integerBox N _).mpr (fun i => ⟨Int.natCast_nonneg _, by
      change ((u i).val : ℤ) < N i
      exact_mod_cast (u i).val_lt⟩)
  have hf' : ∀ u, f (residueBoxIntegerPoint N u) ∈ Set.Icc (0 : ℝ) 1 := fun u => hf _ (hmem u)
  have hmean' : a ≤ 𝔼 u, f (residueBoxIntegerPoint N u) := by
    rwa [integerBox_real_expect_eq_residue] at hmean
  have hfree' : IntegerVectorAPFree
      (residueBoxIntegerPoint N '' Function.support (fun u => f (residueBoxIntegerPoint N u))) k := by
    have hfreeK : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} k := by
      simpa only [Nat.sub_add_cancel (by omega : 2 ≤ k)] using hfree
    intro z d hd
    obtain ⟨i, hi⟩ := hfreeK z d hd
    refine ⟨i, ?_⟩
    rintro ⟨u, hu, he⟩
    apply hi
    rw [← he]
    exact ⟨hmem u, hu⟩
  obtain ⟨_, d, A, hd, hLip, hscore⟩ := habs hp ha N hprime hinj
    (fun i => (Real.exp_le_exp.mpr hxcost).trans (hN i)) (fun u => f (residueBoxIntegerPoint N u))
    hf' hmean' hfree'
  refine ⟨1, by decide, ResidueBoxSlice.identity N, d, A, ?_, Nat.le_floor hd, ?_, ?_⟩
  · intro i
    change Real.exp (-cost) * (N i : ℝ) ≤ (N i : ℝ)
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by linarith)) (Nat.cast_nonneg _)).trans_eq (one_mul _)
  · have hlog : Real.log (1 + (A.kernel.lip : ℝ)) ≤ x := by
      have hh := Real.log_le_log (by positivity : (0 : ℝ) < 1 + A.kernel.lip)
        (by simpa only [add_comm] using hLip)
      rwa [Real.log_exp] at hh
    unfold relativePatchComplexity
    linarith
  · rw [relativePatchSliceScore_identity]
    unfold relativePatchBoxScore
    let : DecidableEq (Fin n₀) := Classical.decEq _
    rw [integerBox_real_expect_eq_residue]
    apply (Real.exp_le_exp.mpr (neg_le_neg hxcost)).trans
    convert hscore using 1
    congr 1
    congr 1
    exact Subsingleton.elim _ _

end Erdos3

end

section

namespace Erdos3
open VectorPolynomial
open scoped BigOperators TensorProduct Classical

namespace ResidueBoxSlice

theorem polynomial_weighted_support {X : Type} {N : X → ℕ} {q : ℕ}
    (S : ResidueBoxSlice N q) (i : X) :
    S.polynomial i ∈ weightedSupportLE (fun _ : X => 1) 1 := by
  apply (mem_weightedSupportLE_iff _ _ _).mpr
  change (S.polynomial i).weightedTotalDegree (1 : X → ℕ) ≤ 1
  rw [MvPolynomial.weightedTotalDegree_one]
  exact S.polynomial_degree i

end ResidueBoxSlice

namespace PolynomialPatch.LowestLayerModel

variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {s D E j R : ℕ} {A : PolynomialPatch X s (D + E)}

omit [Fintype X] [DecidableEq X] in
theorem normalizedOrigin_vector_degree (F : A.LowestLayerModel (j + 1)) :
    DegreeLE (fun _ : X => 1) (j + 1)
      (VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin) := by
  apply (degreeLE_iff_basis_coordinates (Pi.basisFun ℝ (Fin D)) _ _ _).mpr
  intro i
  simpa only [coordinate_ofCoordinates] using
    (mem_weightedSupportLE_iff _ _ _).mp (F.normalizedOrigin_degree i)

theorem exists_actual_prepared_slice (F : A.LowestLayerModel (j + 1))
    {p δ : ℝ} (hp : 0 ≤ p) (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p)
    (hδ : 0 < δ) (N : X → ℕ) (f : (X → ℤ) → ℝ) (a : ℝ)
    (hM : (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ) ≤ p)
    (hj : ((j + 1 : ℕ) : ℝ) ≤ p) (hX : (Fintype.card X : ℝ) ≤ p)
    (hT : (((j + 1) * D : ℕ) : ℝ) + 1 ≤ p)
    (hshare : (δ / ((((j + 1) * D : ℕ) : ℝ) *
      preparationCoordinateCap (j + 1) D ((j + 1) * D) + 1))⁻¹ ≤ Real.exp p)
    (hN : ∀ i, Real.exp ((p + 2) ^ (budgetDepthExponent 38 (j + 1) + 7)) ≤ N i) :
    let budget := (p + 2) ^ (budgetDepthExponent 38 (j + 1) + 7)
    ∃ (q : ℕ) (S : ResidueBoxSlice N q)
      (L : RankPreparationFamily X (Fin D) (j + 1))
      (ip : Fin D → MvPolynomial X ℤ) (c : Fin D → ℝ)
      (err : VectorPolynomial X ℝ (Fin D → ℝ)),
      0 < q ∧ (q : ℝ) ≤ Real.exp budget ∧
      (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ Real.exp budget * S.length i) ∧
      (∑ u, (L u).rank) ≤ (j + 1) * D ∧
      L.Sized D ((j + 1) * D) ∧ L.PreparedHeights p R ∧
      (∀ u, Fintype.card (L u).Coord ≤ preparationCoordinateCap (j + 1) D ((j + 1) * D)) ∧
      (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ)) R (L u).space (L u).poly) ∧
      (∀ i, (ip i).totalDegree ≤ j + 1) ∧ DegreeLE (fun _ => 1) (j + 1) err ∧
      VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D))
        (F.reparam S.polynomial S.polynomial_weighted_support).normalizedOrigin =
          L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err ∧
      (∀ x ∈ integerBox S.length, ∀ i, |eval (fun k => (x k : ℝ)) err i| ≤ δ) ∧
      relativePatchBoxScore N f a A ≤
        relativePatchSliceScore S f a (A.reparam S.polynomial S.polynomial_weighted_support) := by
  classical
  have hdec : decX = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst decX
  let P := VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin
  have hP : DegreeLE (fun _ : X => 1) (j + 1) P := F.normalizedOrigin_vector_degree
  let score (x : ∀ i, Fin (N i)) :=
    (f (fun i => ((x i).val : ℤ)) - a) * A.value (fun i => ((x i).val : ℝ))
  obtain ⟨q, S, L, ip, c, e, hrank, hsize, hheight, hgood, hq, hqb, hlen,
      hscore, hip, he, hid⟩ :=
    exists_prepared_polynomial_layer_exp P hP hp hR hRp hδ N score
      (by simpa using hM) hj hX (by simpa using hT) (by simpa using hshare) hN
  have hdegree u := (hheight u).1
  obtain ⟨err, herrdeg, hidentity, herr⟩ :=
    prepared_error_polynomial S P hP L hdegree ip hip c e he hid
  refine ⟨q, S, L, ip, c, err, hq, hqb, hlen, ?_, ?_, hheight, ?_, hgood,
    hip, herrdeg, ?_, ?_, ?_⟩
  · simpa using hrank
  · simpa using hsize
  · intro u
    simpa using (preparationCoordinateCap_bounds hsize le_rfl u).1
  · have hn : (F.reparam S.polynomial S.polynomial_weighted_support).normalizedOrigin =
        fun i => MvPolynomial.aeval S.polynomial (F.normalizedOrigin i) :=
      funext (F.reparam_normalizedOrigin S.polynomial S.polynomial_weighted_support)
    rw [hn]
    simpa only [P, substitute_ofCoordinates] using hidentity
  · intro x hx i
    have hx' := (mem_integerBox S.length x).mp hx
    let u : ∀ k, Fin (S.length k) := fun k => ⟨(x k).toNat, by
      have := hx' k
      omega⟩
    have hu : (fun k => ((u k).val : ℝ)) = fun k => (x k : ℝ) := by
      funext k
      dsimp [u]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hx' k).1]
    rw [← hu]
    exact herr u i
  · have hparent : relativePatchBoxScore N f a A = 𝔼 x, score x := by
      symm
      unfold relativePatchBoxScore
      apply Finset.expect_bij (fun x _ i => ((x i).val : ℤ))
      · intro x _
        exact (mem_integerBox N _).mpr (fun i =>
          ⟨Int.natCast_nonneg _, by exact_mod_cast (x i).isLt⟩)
      · intro x _
        simp only [score, Int.cast_natCast]
      · intro x _ y _ h
        funext i
        apply Fin.ext
        exact_mod_cast congrFun h i
      · intro x hx
        have hx' := (mem_integerBox N x).mp hx
        refine ⟨fun i => ⟨(x i).toNat, by have := hx' i; omega⟩, Finset.mem_univ _, ?_⟩
        funext i
        exact Int.toNat_of_nonneg (hx' i).1
    rw [hparent]
    simpa only [score, relativePatchSliceScore, PolynomialPatch.reparam_value,
      ResidueBoxSlice.polynomial_eval, Int.cast_natCast] using hscore

end PolynomialPatch.LowestLayerModel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel

open scoped BigOperators

variable {K X : Type*} [Fintype K] [Fintype X] [DecidableEq K] [DecidableEq X]

theorem unconditionedAbsoluteSample_input
    (s : ℕ) (N : X → ℕ) (P : K → ℕ) [∀ i, NeZero (P i)]
    (z : (X → ℤ) × (Option K × X → ℤ)) (f : (X → ℤ) → ℝ)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hinj : Function.Injective (fun u : ∀ i, ZMod (P i) =>
      jointIntegerPhysicalSite (residueBoxIntegerPoint P u) z))
    (hinside : ∀ u : ∀ i, ZMod (P i),
      jointIntegerPhysicalSite (residueBoxIntegerPoint P u) z ∈ integerBox N)
    {a : ℝ}
    (hmean : a ≤ 𝔼 u, f (jointIntegerPhysicalSite (residueBoxIntegerPoint P u) z)) :
    (∀ x ∈ integerBox P, f (jointIntegerPhysicalSite x z) ∈ Set.Icc (0 : ℝ) 1) ∧
      IntegerVectorAPFree
        {x | x ∈ integerBox P ∧ f (jointIntegerPhysicalSite x z) ≠ 0} (s + 2) ∧
      a ≤ 𝔼 x ∈ integerBox P, f (jointIntegerPhysicalSite x z) := by
  have hrep (x : K → ℤ) (hx : x ∈ integerBox P) :
      residueBoxIntegerPoint P (fun i => (x i : ZMod (P i))) = x := by
    funext i
    have hxi := (mem_integerBox P x).mp hx i
    dsimp only [residueBoxIntegerPoint]
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hxi.1 hxi.2]
  have hinside' (x : K → ℤ) (hx : x ∈ integerBox P) :
      jointIntegerPhysicalSite x z ∈ integerBox N := by
    simpa only [hrep x hx] using hinside (fun i => (x i : ZMod (P i)))
  have hinj' : Set.InjOn (fun x => jointIntegerPhysicalSite x z)
      (↑(integerBox P) : Set (K → ℤ)) := by
    intro x hx y hy he
    have hres : (fun i => (x i : ZMod (P i))) = (fun i => (y i : ZMod (P i))) :=
      hinj (by simpa only [hrep x hx, hrep y hy] using he)
    calc
      x = residueBoxIntegerPoint P (fun i => (x i : ZMod (P i))) := (hrep x hx).symm
      _ = residueBoxIntegerPoint P (fun i => (y i : ZMod (P i))) :=
        congrArg (residueBoxIntegerPoint P) hres
      _ = y := hrep y hy
  refine ⟨fun x hx => hf _ (hinside' x hx), ?_, ?_⟩
  · apply (joint_sample_progression_free hfree (by omega) z
      (↑(integerBox P) : Set (K → ℤ)) hinj').mono
    intro x hx
    exact ⟨hx.1, hinside' x hx.1, hx.2⟩
  · rw [integerBox_real_expect_eq_residue]
    exact hmean

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3
open VectorPolynomial
open scoped BigOperators TensorProduct

namespace PolynomialPatch.LowestLayerModel

theorem exists_uniform_prepared_slice (s errorPower : ℕ) :
    ∃ inputPower costPower : ℕ, 2 ≤ inputPower ∧ 2 ≤ costPower ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X]
        (p : ℝ), 2 ≤ p →
      ∀ (D E j R : ℕ) (A : PolynomialPatch X s (D + E))
        (F : A.LowestLayerModel (j + 1)),
        j + 1 ≤ s → (D : ℝ) ≤ p → (Fintype.card X : ℝ) ≤ p →
        1 ≤ R → (R : ℝ) ≤ Real.exp ((p + 2) ^ errorPower) →
      ∀ (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ),
        (∀ i, Real.exp ((p + 2) ^ costPower) ≤ N i) →
      ∃ (q : ℕ) (S : ResidueBoxSlice N q)
        (L : RankPreparationFamily X (Fin D) (j + 1))
        (ip : Fin D → MvPolynomial X ℤ) (c : Fin D → ℝ)
        (err : VectorPolynomial X ℝ (Fin D → ℝ)),
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 2) ^ costPower) ∧
        (∀ i, 0 < S.length i ∧
          (N i : ℝ) ≤ Real.exp ((p + 2) ^ costPower) * S.length i) ∧
        (∑ u, (L u).rank) ≤ (j + 1) * D ∧
        L.Sized D ((j + 1) * D) ∧
        L.PreparedHeights ((p + 2) ^ inputPower) R ∧
        (∀ u, Fintype.card (L u).Coord ≤
          preparationCoordinateCap (j + 1) D ((j + 1) * D)) ∧
        (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ))
          R (L u).space (L u).poly) ∧
        (∀ i, (ip i).totalDegree ≤ j + 1) ∧
        DegreeLE (fun _ => 1) (j + 1) err ∧
        VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D))
          (F.reparam S.polynomial S.polynomial_weighted_support).normalizedOrigin =
            L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err ∧
        (∀ x ∈ integerBox S.length, ∀ i,
          |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ errorPower))) ∧
        relativePatchBoxScore N f target A ≤
          relativePatchSliceScore S f target
            (A.reparam S.polynomial S.polynomial_weighted_support) := by
  obtain ⟨inputPower, costPower, hinputPower, hcostPower, hbudget⟩ :=
    exists_preparation_input_power_budget s errorPower
  refine ⟨inputPower, costPower, hinputPower, hcostPower, ?_⟩
  intro X _ _ p hp D E j R A F hj hD hX hR hRp N f target hN
  obtain ⟨hpPrep, hM, hjPrep, hXPrep, hT, hδ, hshare, hRPrep, hcost⟩ :=
    hbudget p hp (j + 1) D (Fintype.card X) R hj hD hX hRp
  have hexp := Real.exp_le_exp.mpr hcost
  obtain ⟨q, S, L, ip, c, err, hq, hqb, hlen, hrank, hsize, hheight,
      hcoord, hgood, hip, herrdeg, hid, herr, hscore⟩ :=
    F.exists_actual_prepared_slice hpPrep hR hRPrep hδ N f target
      hM hjPrep hXPrep hT hshare (fun i => hexp.trans (hN i))
  refine ⟨q, S, L, ip, c, err, hq, hqb.trans hexp, ?_, hrank, hsize,
    hheight, hcoord, hgood, hip, herrdeg, hid, herr, hscore⟩
  intro i
  exact ⟨(hlen i).1, (hlen i).2.trans
    (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))⟩

end PolynomialPatch.LowestLayerModel
end Erdos3

end

section

namespace Erdos3.BooleanCubeKernel
open scoped BigOperators

variable {K X : Type*} [Fintype K]

theorem smoothAffineSample_jointIntegerFrame
    (z : (X → ℤ) × (Option K × X → ℤ)) (u : K → ℤ) :
    smoothAffineSample u (fun i => jointIntegerFrame z i.1 i.2) =
      jointIntegerPhysicalSite u z := by
  funext i
  simp only [smoothAffineSample, jointIntegerFrame, jointIntegerPhysicalSite,
    integerPhysicalSite, Pi.add_apply]
  ring

theorem smoothAffineSample_inside_of_residue_sites
    [Fintype X] [DecidableEq K] [DecidableEq X]
    (P : K → ℕ) [∀ i, NeZero (P i)] (N : X → ℕ)
    (z : (X → ℤ) × (Option K × X → ℤ))
    (hinside : ∀ u : ∀ i, ZMod (P i),
      jointIntegerPhysicalSite (residueBoxIntegerPoint P u) z ∈ integerBox N) :
    ∀ u : integerBox P,
      smoothAffineSample u.val (fun i => jointIntegerFrame z i.1 i.2) ∈ integerBox N := by
  intro u
  rw [smoothAffineSample_jointIntegerFrame]
  have hrep : residueBoxIntegerPoint P (fun i => (u.val i : ZMod (P i))) = u.val := by
    funext i
    have hi := (mem_integerBox P u.val).mp u.property i
    dsimp only [residueBoxIntegerPoint]
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hi.1 hi.2]
  simpa only [hrep] using hinside (fun i => (u.val i : ZMod (P i)))

end Erdos3.BooleanCubeKernel

end

section

namespace Erdos3

open scoped BigOperators Classical

namespace BooleanCubeKernel

theorem exists_unconditioned_arbitrary_absolute_family
    (s n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)] (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ)
    (hN : ∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  let f₀ := fun x => if x ∈ integerBox N then f x else 0
  have hf₀ : ∀ x, f₀ x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ integerBox N
    · simpa only [f₀, ite_eq_left hx] using hf x hx
    · simp only [f₀, ite_eq_right hx, Set.mem_Icc, le_refl, zero_le_one, and_self]
  have hmean₀ : a + σ ≤ 𝔼 x ∈ integerBox N, f₀ x := by
    have he : (𝔼 x ∈ integerBox N, f₀ x) = 𝔼 x ∈ integerBox N, f x :=
      Finset.expect_congr rfl (fun x hx => ite_eq_left hx)
    rwa [he]
  obtain ⟨hW, hR, hZ, productive, hmass, hinj, hlocal, hinside⟩ :=
    exists_concrete_unconditioned_productive_family P i ha hσ hσ1 N hN f₀ hf₀ hmean₀
  refine ⟨hW, hR, hZ, productive, hmass, hinj, ?_, hinside⟩
  intro z hz
  have hlocal' : a ≤ 𝔼 u : ∀ k, ZMod (P k),
      f (jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val)) := by
    have h := hlocal z hz
    simp only [f₀, ite_eq_left (hinside z _)] at h
    linarith
  obtain ⟨hbound, hAP, hmean⟩ := unconditionedAbsoluteSample_input
    s N P (z.1.val,z.2.val) f hf hfree (hinj z hz) (hinside z) hlocal'
  exact habsolute P hprime hdistinct hcomparable hcutoff
    (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) hbound hAP hmean

theorem exists_unconditioned_arbitrary_absolute_family_of_zero_score
    (s n₀ : ℕ) {X : Type*} [Fintype X] [DecidableEq X]
    (P : Fin n₀ → ℕ) [∀ k, NeZero (P k)] (i : X)
    {p a Λ σ : ℝ} (ha : 0 ≤ a) (hσ : 0 < σ)
    (d₀ : ℕ) (habsolute : RelativePatchAbsoluteRule s n₀ p a Λ d₀)
    (hprime : ∀ k, (P k).Prime) (hdistinct : Function.Injective P)
    (hcomparable : ∀ k j, P k ≤ 2 ^ (n₀ + 1) * P j)
    (hcutoff : ∀ k, Real.exp p ≤ (P k : ℝ))
    (N : X → ℕ) (hbox : (integerBox N).Nonempty)
    (hN : ∀ j, unconditionedSpatialWidthCutoff (unconditionedResidueSiteBound P)
      (unconditionedSpatialTrimFraction (Fintype.card X) σ) (unconditionedCollisionWidth P σ) ≤ (N j : ℝ))
    (f : (X → ℤ) → ℝ) (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2))
    (A : PolynomialPatch X s 0)
    (hscore : σ ≤ relativePatchBoxScore N f a A) :
    let τ := unconditionedSpatialTrimFraction (Fintype.card X) σ
    let W := trimmedSpatialWidths (K := Fin n₀) (unconditionedResidueSiteBound P) τ N
    let R := spatialTrimMargin τ N
    ∃ (hW : ∀ z, 0 < W z) (hR : ∀ j, 2 * R j < N j)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight (fun _ : X => 1) {0} W z),
    let law := selectedJointReference (trimmedIntegerBox N R)
      (trimmedIntegerBox_nonempty N R hR) (fun _ : X => 1) {0} W hW hZ
    ∃ productive : Finset (trimmedIntegerBox N R × rectangularWeightIndices 0 W 1),
      σ / 4 ≤ law.mass productive ∧
      (∀ z ∈ productive, Function.Injective (fun u : ∀ k, ZMod (P k) =>
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val))) ∧
      (∀ z ∈ productive,
        RelativePatchSliceConclusion s P
          (fun x => f (jointIntegerPhysicalSite x (z.1.val,z.2.val))) Λ d₀ p) ∧
      ∀ z : trimmedIntegerBox N R × rectangularWeightIndices 0 W 1,
        ∀ u : ∀ k, ZMod (P k),
        jointIntegerPhysicalSite (residueBoxIntegerPoint P u) (z.1.val,z.2.val) ∈ integerBox N := by
  have hmean : a + σ ≤ 𝔼 x ∈ integerBox N, f x :=
    zero_slot_score_mean_lower_bound A N hbox f hσ hscore
  have hσ1 : σ ≤ 1 := by
    have hcap : (𝔼 x ∈ integerBox N, f x) ≤ 1 :=
      Finset.expect_le hbox (fun x hx => (hf x hx).2)
    linarith
  exact exists_unconditioned_arbitrary_absolute_family s n₀ P i ha hσ hσ1 d₀ habsolute
    hprime hdistinct hcomparable hcutoff N hN f hf hfree hmean

end BooleanCubeKernel
end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators TensorProduct Classical

theorem exists_lowest_weight_prepared_patch (s errorPower : ℕ) :
    ∃ inputPower costPower : ℕ, 2 ≤ inputPower ∧ 2 ≤ costPower ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 2 ≤ p →
      ∀ (d R : ℕ) (A : PolynomialPatch X s d), 0 < d →
        relativePatchComplexity A ≤ p → (Fintype.card X : ℝ) ≤ p →
        1 ≤ R → (R : ℝ) ≤ Real.exp ((p + 2) ^ errorPower) →
      ∀ (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ),
        (∀ i, Real.exp ((p + 2) ^ costPower) ≤ (N i : ℝ)) →
      ∃ (D j : ℕ) (hD : D ≤ d), 0 < D ∧ j + 1 ≤ s ∧
      ∃ (q : ℕ) (S : ResidueBoxSlice N q),
      let A' := (A.castRank (Nat.add_sub_of_le hD).symm).reparam
        S.polynomial S.polynomial_weighted_support
      ∃ (F : A'.LowestLayerModel (D := D) (E := d - D) (j + 1))
        (L : RankPreparationFamily X (Fin D) (j + 1))
        (ip : Fin D → MvPolynomial X ℤ) (c : Fin D → ℝ)
        (err : VectorPolynomial X ℝ (Fin D → ℝ)),
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 2) ^ costPower) ∧
        (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ Real.exp ((p + 2) ^ costPower) * S.length i) ∧
        (∀ i : Fin D, A'.weight (i.castAdd (d - D)) = j + 1) ∧
        (∀ i : Fin (d - D), j + 1 < A'.weight (i.natAdd D)) ∧
        A'.kernel.lip = A.kernel.lip ∧
        relativePatchComplexity A' = relativePatchComplexity A ∧
        relativePatchDistinctWeights A' = relativePatchDistinctWeights A ∧
        (∑ u, (L u).rank) ≤ (j + 1) * D ∧ (∑ u, (L u).rank) ≤ s * D ∧
        L.Sized D ((j + 1) * D) ∧ L.PreparedHeights ((p + 2) ^ inputPower) R ∧
        (∀ u, Fintype.card (L u).Coord ≤ preparationCoordinateCap (j + 1) D ((j + 1) * D)) ∧
        (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ))
          R (L u).space (L u).poly) ∧
        (∀ i, (ip i).totalDegree ≤ j + 1) ∧ DegreeLE (fun _ => 1) (j + 1) err ∧
        VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
          L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err ∧
        (∀ x ∈ integerBox S.length, ∀ i,
          |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ errorPower))) ∧
        relativePatchBoxScore N f target A ≤ relativePatchSliceScore S f target A' ∧
        relativePatchBoxScore N f target A ≤
          relativePatchBoxScore S.length (S.integerPullback f) target A' := by
  obtain ⟨inputPower, costPower, hinputPower, hcostPower, hprepare⟩ :=
    PolynomialPatch.LowestLayerModel.exists_uniform_prepared_slice s errorPower
  refine ⟨inputPower, costPower, hinputPower, hcostPower, ?_⟩
  intro X _ _ p hp d R A hd hA hX hR hRp N f target hN
  obtain ⟨D, m, hD, hDpos, hmpos, hms, hfirst, hrest, hmodel⟩ :=
    A.exists_lowestLayer_prefix hd
  rcases m with _ | j
  · omega
  obtain ⟨F⟩ := hmodel
  let A₀ := A.castRank (Nat.add_sub_of_le hD).symm
  have hDp : (D : ℝ) ≤ p := (Nat.cast_le.mpr hD).trans
    ((relativePatchComplexity_rank_le A).trans hA)
  obtain ⟨q, S, L, ip, c, err, hq, hqb, hlen, hrank, hsize, hheight,
      hcoord, hgood, hip, herrdeg, hid, herr, hscore⟩ :=
    hprepare X p hp D (d - D) j R A₀ F hms hDp hX hR hRp N f target hN
  let A' := A₀.reparam S.polynomial S.polynomial_weighted_support
  have hscore' : relativePatchBoxScore N f target A ≤ relativePatchSliceScore S f target A' := by
    simpa only [A₀, relativePatchBoxScore, PolynomialPatch.castRank_value] using hscore
  refine ⟨D, j, hD, hDpos, hms, q, S,
    F.reparam S.polynomial S.polynomial_weighted_support,
    L, ip, c, err, hq, hqb, hlen, hfirst, hrest, ?_, ?_, ?_, hrank,
    hrank.trans (Nat.mul_le_mul_right D hms), hsize, hheight, hcoord,
    hgood, hip, herrdeg, hid, herr, hscore', ?_⟩
  · exact PolynomialPatch.castRank_kernel_lip A _
  · change ((D + (d - D) : ℕ) : ℝ) +
      Real.log (1 + ((A.castRank (Nat.add_sub_of_le hD).symm).kernel.lip : ℝ)) =
        relativePatchComplexity A
    rw [PolynomialPatch.castRank_kernel_lip, Nat.add_sub_of_le hD]
    rfl
  · exact relativePatchDistinctWeights_castRank A _
  · rwa [relativePatchBoxScore_pullback]

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial Module
open scoped BigOperators TensorProduct Classical

theorem exists_lowest_weight_early_late_preparation
    (s requiredPower precisionPower : ℕ) :
    ∃ preparationPower costPower : ℕ,
      2 ≤ preparationPower ∧ 2 ≤ costPower ∧
      ∀ (X : Type) [Fintype X] [DecidableEq X] (p : ℝ), 2 ≤ p →
      ∀ (d : ℕ) (A : PolynomialPatch X s d), 0 < d →
        relativePatchComplexity A ≤ p → (Fintype.card X : ℝ) ≤ p →
      ∀ (N : X → ℕ) (f : (X → ℤ) → ℝ) (target : ℝ),
        (∀ i, Real.exp ((p + 2) ^ (max costPower requiredPower + 1)) ≤ (N i : ℝ)) →
      let R := preparedRoundedRank p requiredPower
      ∃ (D j : ℕ) (hD : D ≤ d), 0 < D ∧ j + 1 ≤ s ∧
      ∃ (q : ℕ) (S : ResidueBoxSlice N q),
      let A' := (A.castRank (Nat.add_sub_of_le hD).symm).reparam
        S.polynomial S.polynomial_weighted_support
      ∃ (F : A'.LowestLayerModel (D := D) (E := d - D) (j + 1))
        (L : RankPreparationFamily X (Fin D) (j + 1))
        (ip : Fin D → MvPolynomial X ℤ) (c : Fin D → ℝ)
        (err : VectorPolynomial X ℝ (Fin D → ℝ)),
        0 < q ∧ (q : ℝ) ≤ Real.exp ((p + 2) ^ costPower) ∧
        (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ Real.exp ((p + 2) ^ costPower) * S.length i) ∧
        (∀ i : Fin D, A'.weight (i.castAdd (d - D)) = j + 1) ∧
        (∀ i : Fin (d - D), j + 1 < A'.weight (i.natAdd D)) ∧
        A'.kernel.lip = A.kernel.lip ∧
        relativePatchComplexity A' = relativePatchComplexity A ∧
        relativePatchDistinctWeights A' = relativePatchDistinctWeights A ∧
        (∑ u, (L u).rank) ≤ (j + 1) * D ∧ (∑ u, (L u).rank) ≤ s * D ∧
        L.Sized D ((j + 1) * D) ∧ L.PreparedHeights ((p + 2) ^ preparationPower) R ∧
        (∀ u, Fintype.card (L u).Coord ≤ preparationCoordinateCap (j + 1) D ((j + 1) * D)) ∧
        (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ))
          R (L u).space (L u).poly) ∧
        (∀ i, (ip i).totalDegree ≤ j + 1) ∧ DegreeLE (fun _ => 1) (j + 1) err ∧
        VectorPolynomial.ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
          L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err ∧
        (∀ x ∈ integerBox S.length, ∀ i,
          |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ (max (requiredPower + 1) precisionPower)))) ∧
        (∀ x ∈ integerBox S.length, ∀ i,
          |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ precisionPower))) ∧
        relativePatchBoxScore N f target A ≤ relativePatchSliceScore S f target A' ∧
        relativePatchBoxScore N f target A ≤
          relativePatchBoxScore S.length (S.integerPullback f) target A' ∧
        (∀ i, Real.exp ((p + 2) ^ requiredPower) ≤ (S.length i : ℝ)) ∧
        (∀ i, Real.exp (-((p + 2) ^ costPower)) * (N i : ℝ) ≤ (S.length i : ℝ)) ∧
        ∃ (b : ∀ u, Module.Basis (Fin (preparedSamplerTransverse L u)) ℝ
            (euclideanSubspace (L u).space)ᗮ)
          (_o : ∀ u, OrthonormalBasis (PreparedSamplerContinuous L u) ℝ
            (euclideanSubspace (L u).space))
          (bW : ∀ u, Module.Basis (PreparedSamplerContinuous L u) ℤ
            (latticeSection (standardEuclideanLattice (L u).Coord)
              (euclideanSubspace (L u).space))),
          (∀ u, Submodule.span ℤ (Set.range (b u)) =
            projectedIntegerLattice (euclideanSubspace (L u).space)) ∧
          (∀ u z, ‖normalizedOrthogonalChart (euclideanSubspace (L u).space) (b u) z‖ ≤
            Real.exp (allocatedUniformChartLog
              (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ)) * ‖z‖) ∧
          (∀ u z, ‖(normalizedOrthogonalChart (euclideanSubspace (L u).space) (b u)).symm z‖ ≤
            Real.exp (allocatedUniformChartLog
              (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ)) * ‖z‖) ∧
          (∀ u, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (L u).space) (b u) ∧
            mixedDensityCovolumeRatio (euclideanSubspace (L u).space) (b u) ≤
              Real.exp (allocatedUniformChartLog
                (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ))) ∧
          (∀ u a, ‖(bW u a).val‖ ≤ Real.exp
            (((p + 2) ^ preparationPower +
              (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ) +
              (p + 2) ^ (requiredPower + 1) + 2) ^
                preparedIntegralBasisExponent (j + 1))) ∧
          (∀ u i, (basisAxisScale (b u) i : ℝ) ≤ Real.exp
            (((p + 2) ^ preparationPower +
              (preparationCoordinateCap (j + 1) D ((j + 1) * D) : ℝ) +
              (p + 2) ^ (requiredPower + 1) + 2) ^
                preparedIntegralBasisExponent (j + 1))) := by
  obtain ⟨preparationPower, costPower, hpreparationPower, hcostPower, hprepare⟩ :=
    exists_lowest_weight_prepared_patch s (max (requiredPower + 1) precisionPower)
  refine ⟨preparationPower, costPower, hpreparationPower, hcostPower, ?_⟩
  intro X _ _ p hp d A hd hA hX N f target hN
  let R := preparedRoundedRank p requiredPower
  have hNprep : ∀ i, Real.exp ((p + 2) ^ costPower) ≤ (N i : ℝ) := by
    intro i
    apply (Real.exp_le_exp.mpr (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2)
      ((Nat.le_max_left costPower requiredPower).trans (Nat.le_succ _)))).trans (hN i)
  obtain ⟨D, j, hD, hDpos, hjs, q, S, F, L, ip, c, err,
      hq, hqb, hlen, hfirst, hrest, hLip, hComplexity, hCount, hrank, hsRank,
      hsize, hheight, hcoord, hgood, hip, herrdeg, hid, herr, hscore, hboxScore⟩ :=
    hprepare X p hp d R A hd hA hX (preparedRoundedRank_one_le p requiredPower)
      ((preparedRoundedRank_le_exp hp requiredPower).trans (Real.exp_le_exp.mpr
        (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (Nat.le_max_left _ _))))
      N f target hNprep
  have hprecision : ∀ x ∈ integerBox S.length, ∀ i,
      |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ precisionPower)) := by
    intro x hx i
    exact (herr x hx i).trans (Real.exp_le_exp.mpr (neg_le_neg
      (pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) (Nat.le_max_right _ _))))
  have hchildren := prepared_source_side_budgets hp (le_refl ((p + 2) ^ requiredPower))
    N S.length hN (fun i => (hlen i).2)
  refine ⟨D, j, hD, hDpos, hjs, q, S, F, L, ip, c, err,
    hq, hqb, hlen, hfirst, hrest, hLip, hComplexity, hCount, hrank, hsRank,
    hsize, hheight, hcoord, hgood, hip, herrdeg, hid, herr, hprecision, hscore, hboxScore,
    hchildren.1, hchildren.2, ?_⟩
  · let M := preparationCoordinateCap (j + 1) D ((j + 1) * D)
    let pLate := (p + 2) ^ preparationPower + (M : ℝ) + (p + 2) ^ (requiredPower + 1)
    have hprep0 : 0 ≤ (p + 2) ^ preparationPower := by positivity
    have hrank0 : 0 ≤ (p + 2) ^ (requiredPower + 1) := by positivity
    have hcap0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
    apply hheight.exists_early_late_sampler_geometry L (pLate := pLate)
      hprep0 (preparedRoundedRank_one_le p requiredPower)
    · dsimp only [pLate]; linarith
    · apply (preparedRoundedRank_le_exp hp requiredPower).trans
      apply Real.exp_le_exp.mpr
      dsimp only [pLate]; linarith
    · exact hsize
    · exact le_rfl
    · dsimp only [pLate]; change (M : ℝ) ≤ _; linarith

end Erdos3

end

section

namespace Erdos3
open VectorPolynomial Module
open scoped BigOperators TensorProduct Classical

def PreparedRelativePatchPowerPassage
    (s n₀ stage : ℕ) (discount : ℝ)
    (requiredPower precisionPower preparationPower passagePower : ℕ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
    ∀ (nX : ℕ), 0 < nX → (nX : ℝ) ≤ p →
    ∀ (N : Fin nX → ℕ),
      (∀ i, Real.exp ((p + 2) ^ passagePower) ≤ (N i : ℝ)) →
    ∀ (f : (Fin nX → ℤ) → ℝ), (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
    ∀ (D E m : ℕ), 0 < D → 0 < m → m ≤ s →
    ∀ (oldPatch : PolynomialPatch (Fin nX) s (D + E))
      (F : oldPatch.LowestLayerModel m),
      (∀ i : Fin E, m < oldPatch.weight (i.natAdd D)) →
      relativePatchComplexity oldPatch ≤ p →
      relativePatchDistinctWeights oldPatch ≤ stage + 1 →
      Real.exp (-p) ≤ relativePatchBoxScore N f a oldPatch →
    ∀ (L : RankPreparationFamily (Fin nX) (Fin D) m),
      L.Sized D (m * D) →
      L.PreparedHeights ((p + 2) ^ preparationPower) (preparedRoundedRank p requiredPower) →
      (∑ j, (L j).rank) ≤ m * D →
      (∀ j, Fintype.card (L j).Coord ≤ preparationCoordinateCap m D (m * D)) →
      (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ))
        (preparedRoundedRank p requiredPower) (L j).space (L j).poly) →
    ∀ (ip : Fin D → MvPolynomial (Fin nX) ℤ) (c : Fin D → ℝ)
      (err : VectorPolynomial (Fin nX) ℝ (Fin D → ℝ)),
      (∀ i, (ip i).totalDegree ≤ m) → DegreeLE (fun _ => 1) m err →
      ofCoordinates (R := ℝ) (Pi.basisFun ℝ (Fin D)) F.normalizedOrigin =
        L.polynomial + integerCoordinates ip + (1 ⊗ₜ[ℝ] c) + err →
      (∀ x ∈ integerBox N, ∀ i,
        |eval (fun k => (x k : ℝ)) err i| ≤ Real.exp (-((p + 2) ^ precisionPower))) →
      RelativePatchSliceConclusion s N f ((1 - discount) ^ (stage + 2) * Λ)
        (d₀ + s * (D + E)) ((p + 2) ^ passagePower)

def RelativePatchFinPositivePowerRule
    (s n₀ stage : ℕ) (discount : ℝ) (power : ℕ) : Prop :=
  ∀ (p a Λ : ℝ) (d₀ : ℕ), 2 ≤ p → Real.exp (-p) ≤ a → a ≤ Λ → Λ ≤ 1 →
    RelativePatchAbsoluteRule s n₀ p a Λ d₀ →
    ∀ (nX : ℕ), 0 < nX → (nX : ℝ) ≤ p →
    ∀ (N : Fin nX → ℕ), (∀ i, Real.exp ((p + 2) ^ power) ≤ (N i : ℝ)) →
    ∀ (f : (Fin nX → ℤ) → ℝ),
      (∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1) →
      IntegerVectorAPFree {x | x ∈ integerBox N ∧ f x ≠ 0} (s + 2) →
    ∀ (d : ℕ) (A : PolynomialPatch (Fin nX) s d), 0 < d →
      relativePatchComplexity A ≤ p → relativePatchDistinctWeights A ≤ stage + 1 →
      Real.exp (-p) ≤ relativePatchBoxScore N f a A →
      RelativePatchSliceConclusion s N f ((1 - discount) ^ (stage + 2) * Λ)
        (d₀ + s * d) ((p + 2) ^ power)

theorem exists_relativePatchFinPositivePower_of_prepared
    {s n₀ stage : ℕ} {discount : ℝ}
    (hpassage : ∃ requiredPower precisionPower : ℕ,
      ∀ preparationPower : ℕ, 2 ≤ preparationPower →
        ∃ passagePower : ℕ, 2 ≤ passagePower ∧
          PreparedRelativePatchPowerPassage s n₀ stage discount
            requiredPower precisionPower preparationPower passagePower) :
    ∃ power : ℕ, 2 ≤ power ∧ RelativePatchFinPositivePowerRule s n₀ stage discount power := by
  obtain ⟨requiredPower, precisionPower, hpassage⟩ := hpassage
  obtain ⟨preparationPower, costPower, hprepPower, hcostPower, hprepare⟩ :=
    exists_lowest_weight_early_late_preparation s requiredPower precisionPower
  obtain ⟨passagePower, hpassagePower, hpass⟩ := hpassage preparationPower hprepPower
  let power := max (max costPower requiredPower + 1) (max costPower passagePower + 1)
  have hp1 : max costPower requiredPower + 1 ≤ power := Nat.le_max_left _ _
  have hp2 : max costPower passagePower + 1 ≤ power := Nat.le_max_right _ _
  refine ⟨power, by omega, ?_⟩
  intro p a Λ d₀ hp ha haΛ hΛ habsolute nX hnX hX N hN f hf hfree d A hd hA hstage hscore
  have hbase : 1 ≤ p + 2 := by linarith
  let g := relativeBoxInput N f
  have hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1 := relativeBoxInput_unitInterval N f (by simpa only [mem_integerBox] using hf)
  have hgfree : IntegerVectorAPFree {x | x ∈ integerBox N ∧ g x ≠ 0} (s + 2) := by
    simpa only [mem_integerBox] using
      relativeBoxInput_progressionFree N f (by simpa only [mem_integerBox] using hfree)
  have hgscore : Real.exp (-p) ≤ relativePatchBoxScore N g a A := by
    have heq : relativePatchBoxScore N g a A = relativePatchBoxScore N f a A := by
      apply relativePatchBoxScore_congr_input
      intro x hx
      exact relativeBoxInput_eq N f (by simpa only [mem_integerBox] using hx)
    exact hscore.trans_eq heq.symm
  have hNprep : ∀ i, Real.exp ((p + 2) ^ (max costPower requiredPower + 1)) ≤ (N i : ℝ) :=
    fun i => (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase hp1)).trans (hN i)
  obtain ⟨D, j, hD, hDpos, hjs, q, S, F, L, ip, c, err,
    hq, _hqb, hlen, _hfirst, hrest, _hLip, hcomplexity, hcount,
    hrank, _hsrank, hsize, hheight, hcoord, hgood, hip, herrdeg, hid,
    _herrStrong, herr, _hscoreSlice, hscoreBox, _hsourceSides, hfraction, _hgeometry⟩ :=
    hprepare (Fin nX) p hp d A hd hA (by simpa using hX) N g a hNprep
  have hNpass : ∀ i, Real.exp ((p + 2) ^ passagePower) ≤ (S.length i : ℝ) :=
    (prepared_source_side_budgets hp (le_refl ((p + 2) ^ passagePower)) N S.length
      (fun i => (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase hp2)).trans (hN i))
      (fun i => (hlen i).2)).1
  have hout := hpass p a Λ d₀ hp ha haΛ hΛ habsolute nX hnX hX S.length hNpass
    (S.integerPullback g) (fun x => hg (S.integerAffine x)) (S.pullback_apFree hq hgfree)
    D (d - D) (j + 1) hDpos (Nat.zero_lt_succ _) hjs _ F hrest
    (hcomplexity.le.trans hA) (hcount.le.trans hstage) (hgscore.trans hscoreBox)
    L hsize hheight hrank hcoord hgood ip c err hip herrdeg hid herr
  have hcomp := RelativePatchSliceConclusion.comp S hq
    (by positivity : 0 ≤ (p + 2) ^ costPower) hfraction hout
  have hsum : (p + 2) ^ costPower + (p + 2) ^ passagePower ≤ (p + 2) ^ power :=
    (prepared_source_cost_add_required hp (le_refl ((p + 2) ^ passagePower))).trans
      (pow_le_pow_right₀ hbase hp2)
  have hrankFinal : d₀ + s * (D + (d - D)) ≤ d₀ + s * d := by
    rw [Nat.add_sub_of_le hD]
  exact (hcomp.mono hrankFinal hsum).congr_input
    (fun x hx => relativeBoxInput_eq N f hx)

end Erdos3

end

section

namespace Erdos3

open scoped Classical

def RelativePatchFinPowerInductionRule (s n₀ stage : ℕ) (discount : ℝ)
    (power : ℕ) : Prop :=
  RelativePatchFinInductionRule s n₀ stage discount
    (fun p => (p + 2) ^ power) (fun p => (p + 2) ^ power)

theorem RelativePatchFinPowerInductionRule.to_general
    {s n₀ stage power : ℕ} {discount : ℝ}
    (h : RelativePatchFinPowerInductionRule s n₀ stage discount power) :
    RelativePatchPowerInductionRule s n₀ stage discount power :=
  RelativePatchFinInductionRule.to_general h

theorem RelativePatchPowerInductionRule.to_fin
    {s n₀ stage power : ℕ} {discount : ℝ}
    (h : RelativePatchPowerInductionRule s n₀ stage discount power) :
    RelativePatchFinPowerInductionRule s n₀ stage discount power :=
  RelativePatchInductionRule.to_fin h

theorem RelativePatchFinPowerInductionRule.mono
    {s n₀ stage power largerPower : ℕ} {discount : ℝ}
    (h : RelativePatchFinPowerInductionRule s n₀ stage discount power)
    (hpower : power ≤ largerPower) :
    RelativePatchFinPowerInductionRule s n₀ stage discount largerPower := by
  apply RelativePatchInductionRule.to_fin
  apply RelativePatchInductionRule.mono h.to_general
  · intro p hp
    exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hpower
  · intro p hp
    exact pow_le_pow_right₀ (by linarith : 1 ≤ p + 2) hpower

theorem relativePatchFinPowerInductionRule_of_zero_and_positive
    {s n₀ stage basePower positivePower : ℕ} {discount : ℝ}
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hzero : RelativePatchFinPowerInductionRule s n₀ 0 discount basePower)
    (hpositive : RelativePatchFinPositivePowerRule s n₀ stage discount positivePower) :
    RelativePatchFinPowerInductionRule s n₀ (stage + 1) discount
      (max basePower positivePower) := by
  intro p a Λ d₀ hp ha haΛ hΛ habsolute nX hnX hX N hN f hf hfree d A hA hstage hscore
  have hbase : 1 ≤ p + 2 := by linarith
  by_cases hd : d = 0
  · have hcost : (p + 2) ^ basePower ≤ (p + 2) ^ max basePower positivePower :=
      pow_le_pow_right₀ hbase (Nat.le_max_left _ _)
    have hNzero : ∀ i, Real.exp ((p + 2) ^ basePower) ≤ (N i : ℝ) :=
      fun i => (Real.exp_le_exp.mpr hcost).trans (hN i)
    have hzeroWeights : relativePatchDistinctWeights A ≤ 0 :=
      ((relativePatchDistinctWeights_eq_zero_iff A).mpr hd).le
    have hout := hzero p a Λ d₀ hp ha haΛ hΛ habsolute nX hnX hX N hNzero
      f hf hfree d A hA hzeroWeights hscore
    exact (hout.later_stage_target hdiscount
      (((Real.exp_pos (-p)).le.trans ha).trans haΛ)
      (Nat.zero_le (stage + 1))).mono le_rfl hcost
  · have hcost : (p + 2) ^ positivePower ≤ (p + 2) ^ max basePower positivePower :=
      pow_le_pow_right₀ hbase (Nat.le_max_right _ _)
    have hNpositive : ∀ i, Real.exp ((p + 2) ^ positivePower) ≤ (N i : ℝ) :=
      fun i => (Real.exp_le_exp.mpr hcost).trans (hN i)
    exact (hpositive p a Λ d₀ hp ha haΛ hΛ habsolute nX hnX hX N hNpositive
      f hf hfree d A (Nat.pos_of_ne_zero hd) hA hstage hscore).mono le_rfl hcost

theorem exists_relativePatchFinPowerInductionRule_of_positive_successors
    {s n₀ : ℕ} {discount : ℝ}
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchFinPowerInductionRule s n₀ 0 discount power)
    (hstep : ∀ stage : ℕ, stage < s → ∀ power : ℕ, 2 ≤ power →
      RelativePatchFinPowerInductionRule s n₀ stage discount power →
      ∃ nextPower : ℕ, 2 ≤ nextPower ∧
        RelativePatchFinPositivePowerRule s n₀ stage discount nextPower) :
    ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchFinPowerInductionRule s n₀ s discount power := by
  obtain ⟨basePower, hbasePower, hbase⟩ := hzero
  have hall : ∀ stage : ℕ, stage ≤ s → ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchFinPowerInductionRule s n₀ stage discount power := by
    intro stage
    induction stage with
    | zero =>
        intro _
        exact ⟨basePower, hbasePower, hbase⟩
    | succ stage ih =>
        intro hstage
        obtain ⟨power, hpower, hrule⟩ := ih (by omega)
        obtain ⟨nextPower, hnextPower, hpositive⟩ :=
          hstep stage (by omega) power hpower hrule
        exact ⟨max basePower nextPower, hbasePower.trans (Nat.le_max_left _ _),
          relativePatchFinPowerInductionRule_of_zero_and_positive hdiscount hbase hpositive⟩
  exact hall s le_rfl

theorem exists_relativePatchPowerInductionRule_of_fin_base_positive_successors
    {s n₀ : ℕ} {discount : ℝ}
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchFinPowerInductionRule s n₀ 0 discount power)
    (hstep : ∀ stage : ℕ, stage < s → ∀ power : ℕ, 2 ≤ power →
      RelativePatchPowerInductionRule s n₀ stage discount power →
      ∃ nextPower : ℕ, 2 ≤ nextPower ∧
        RelativePatchFinPositivePowerRule s n₀ stage discount nextPower) :
    ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchPowerInductionRule s n₀ s discount power := by
  obtain ⟨power, hpower, hrule⟩ :=
    exists_relativePatchFinPowerInductionRule_of_positive_successors hdiscount hzero
      (fun stage hstage power hpower hrule =>
        hstep stage hstage power hpower hrule.to_general)
  exact ⟨power, hpower, hrule.to_general⟩

theorem exists_relativePatchPowerInductionRule_of_positive_successors
    {s n₀ : ℕ} {discount : ℝ}
    (hdiscount : discount ∈ Set.Icc (0 : ℝ) 1)
    (hzero : ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchPowerInductionRule s n₀ 0 discount power)
    (hstep : ∀ stage : ℕ, stage < s → ∀ power : ℕ, 2 ≤ power →
      RelativePatchPowerInductionRule s n₀ stage discount power →
      ∃ nextPower : ℕ, 2 ≤ nextPower ∧
        RelativePatchFinPositivePowerRule s n₀ stage discount nextPower) :
    ∃ power : ℕ, 2 ≤ power ∧
      RelativePatchPowerInductionRule s n₀ s discount power := by
  obtain ⟨basePower, hbasePower, hbase⟩ := hzero
  exact exists_relativePatchPowerInductionRule_of_fin_base_positive_successors hdiscount
    ⟨basePower, hbasePower, hbase.to_fin⟩ hstep

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PreparedFullChartConditionalNativeDetectionSharedWidth
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section Consumer

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (u pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog u pModel
local notation "qDetect" => allocatedModelTestLog u pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (α τ : ℝ)
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (s + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

def PreparedModularGeneralConditionalDetectionFreeTrimSharedWidthInterface
    (Pchart Qstride Pmaster Plate _pGain Pphysical coarseTarget : ℝ) : Prop :=
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s) (s + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn),
    ξn ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
      Pphysical coarseTarget → ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp r.required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp r.required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    ∃ hcenter : ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      let Zc := selectedJointDensityMass bases stride cells V
        (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      |Zc - 1| ≤ Real.exp (-r.E) ∧ Zc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
        0 < Zc ∧ Zc⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) ((hcenter center).2.2.1)
    ∃ _hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
    let pathLaw := centeredLaw center
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    let e : Sites → LayerSamplerVariables G I n B → ℤ := Subtype.val
    ∀ {Tests : Path → Type} [∀ z, Nonempty (Tests z)]
      {Ldetect : ∀ z, Tests z → Type} [∀ z j, LieRing (Ldetect z j)] [∀ z j, LieAlgebra ℚ (Ldetect z j)]
      {dims : ∀ z, Tests z → ℕ}
      [∀ z j, TopologicalSpace (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, IsTopologicalAddGroup (ℝ ⊗[ℚ] Ldetect z j)]
      [∀ z j, ContinuousSMul ℝ (ℝ ⊗[ℚ] Ldetect z j)] [∀ z j, T2Space (ℝ ⊗[ℚ] Ldetect z j)]
      (Ddetect : ∀ z j, RationalFilteredNilmanifold (Ldetect z j) s (dims z j))
      (Vdetect : ∀ z j, (Ddetect z j).Niltest (fun _ : LayerSamplerVariables G I n B => 1))
      (slices : ∀ z, Tests z → Finset Sites)
      (cdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℤ)
      (stepdetect : ∀ z, Tests z → ℕ)
      (Hdetect : ∀ z, Tests z → LayerSamplerVariables G I n B → ℕ),
    (∀ z j, 0 < stepdetect z j) →
    (∀ z j, (slices z j).image e = commonStrideBox (cdetect z j) (stepdetect z j) (Hdetect z j)) →
    (∀ z j, IsDenseCommonStrideBox
      (Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)) pSlice ((slices z j).image e)) →
    (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect →
    (∀ z j, (Vdetect z j).ComplexityLE (Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)) →
    (∀ z j, ((Vdetect z j).normBound : ℝ) ≤ 1) →
    let budget := r.nativeBudget
    ∀ (signal : (Fin nX → ℤ) → ℂ),
    0 < α →
    (∀ t, ‖signal t‖ ≤ 1) → (∀ t, t ∉ integerBox N → signal t = 0) →
    α ≤ sampledSliceSeminorm pathLaw
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((Vdetect z j).eval
        (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))) signal →
    ∃ twistData : NormalizedPolynomialTwist (Fin nX) (Σ j, J j)
      (Real.exp budget) (Real.exp budget) ⟨Real.exp budget, Real.exp_nonneg _⟩,
      ∃ Fnative : integerBox N → ℂ,
        Nonempty (NativeSampleModel (fun _ : Fin nX => 1) s budget
          (fun t : integerBox N => t.val) Fnative) ∧
        Real.exp (-budget) ≤
          ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
            (fun t => signal t.val) (fun t => star (twistData.eval N poly t.val) * Fnative t)‖

include hR hσ hb o in

theorem preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hDirect : PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α / 2) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget) :
    PreparedModularGeneralConditionalDetectionFreeTrimSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξn_le hξLate hW cells poly hp hmem Rrank hsize hrank hRank V hCells bases Z
  have hprimitive := hDirect hstride hstrideBound C hC hCbound hchart Cforward hforward
    hForward hVtail hVactual hprofile hcutoff hτSpatial hτInv hτHalf hτDim
      hξn hξn_le hξLate
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, _⟩ :=
    hprimitive cells poly hp hmem hsize hrank hRank hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path
  have hcenter (center : CoefficientTorus (K := LayerSamplerVariables G I n B) U) :
      let Zc := selectedJointDensityMass bases stride cells V
        (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      |Zc - 1| ≤ Real.exp (-r.E) ∧ Zc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
        0 < Zc ∧ Zc⁻¹ ≤ 2 := by
    obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
    let pc := fun j => subtractConstant (c j).val (poly j)
    let hmc := fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)
    obtain ⟨_, _, _, _, hnormc, _, _⟩ := hprimitive cells pc
      (preparedModularGeneralCentered_degree U poly hp c) hmc hsize
      (preparedModularGeneralCentered_rank U poly (fun i => (N i : ℝ)) Rrank hrank c)
      hRank hCells
    have hdensity := allocatedJointBaseDensity_subtractConstant_centered
      B U basis hb o hR hσ S poly hmem center c hc
    change (fun Zc : ℝ => |Zc - 1| ≤ Real.exp (-r.E) ∧
      Zc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Zc ∧ Zc⁻¹ ≤ 2)
      (selectedJointDensityMass bases stride cells V
        (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) pc hmc)) at hnormc
    rw [hdensity] at hnormc
    exact hnormc
  refine ⟨hcenter, ?_⟩
  intro centeredLaw
  have hweight (z : Path) : Measurable (fun center => (centeredLaw center).weight z) :=
    selectedJointFiniteLaw_weight_measurable bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem)
      (allocatedCenteredJointDensity_measurable_center B U basis hb o hR hσ S poly hmem)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem) (fun center => (hcenter center).2.2.1) z
  refine ⟨hweight, ?_⟩
  intro center pathLaw sides Sites e Tests _ Ldetect _ _ dims _ _ _ _ Ddetect Vdetect slices
    cdetect stepdetect Hdetect hstep hboxDetect hdense hdimension hcomplexity hcap budget
    signal hα hsignal hzero hlarge
  have hlargeCenter : α / 2 ≤ sampledSliceSeminorm pathLaw
      (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
      (fun z j t => star ((Vdetect z j).eval
        (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))) signal :=
    (by linarith only [hα] : α / 2 ≤ α).trans hlarge
  obtain ⟨c, hc⟩ := exists_subtractive_constant_center U center
  let pc := fun j => subtractConstant (c j).val (poly j)
  let hmc := fun j => coefficients_subtractConstant_mem (U j) (c j) (poly j) (hmem j)
  obtain ⟨hNc, hbasesc, hboxc, hmassc, hnormc, hmargin, hdetector⟩ :=
    hprimitive cells pc (preparedModularGeneralCentered_degree U poly hp c) hmc hsize
      (preparedModularGeneralCentered_rank U poly (fun i => (N i : ℝ)) Rrank hrank c)
      hRank hCells
  have hlaw := allocatedOriginalPathLaw_subtractConstant_eq_centered
    B U basis hb o hR hσ S poly hmem N hN hW hτSpatial hξn stride cells hmass bases hbases
    center c hc hnormc.2.2.1 ((hcenter center).2.2.1)
  change α / 2 ≤ sampledSliceSeminorm
    (selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center)
      ((hcenter center).2.2.1))
    (fun z t => jointIntegerPhysicalSite (e t) (z.1.val, z.2.val)) slices
    (fun z j t => star ((Vdetect z j).eval
      (commonStrideIndex (cdetect z j) (stepdetect z j) (e t)))) signal at hlargeCenter
  rw [← hlaw] at hlargeCenter
  obtain ⟨twistData, Fnative, hNative, hcorrelation⟩ :=
    hdetector Ddetect Vdetect slices cdetect stepdetect Hdetect hstep hboxDetect hdense
      hdimension hcomplexity hcap signal hsignal hzero hlargeCenter
  refine ⟨twistData.shiftConstant (fun j => (c j).val), Fnative, hNative, ?_⟩
  have heval (t : integerBox N) :
      (twistData.shiftConstant (fun j => (c j).val)).eval N poly t.val =
        twistData.eval N pc t.val :=
    NormalizedPolynomialTwist.eval_shiftConstant twistData (fun j => (c j).val) N poly t.val
  simp_rw [heval]
  exact hcorrelation

end Consumer
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory Module Submodule BooleanCubeKernel
open scoped Classical BigOperators NNReal TensorProduct

section Consumer

variable {m s : ℕ} {G : Type} [Fintype G] [DecidableEq G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type)
variable [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {nX : ℕ}
local notation "rowSets" => (fun j : Fin m => boundedBooleanJetRows (Fin (s + 1)) (Fin.val j + 1))
attribute [local instance 2000] fullBooleanRowSetFintype
attribute [local instance] ScalarSiteExpansion.termFinite
local notation "selectedRows" => (fun j : Fin m => (rowSets j : Type))
local notation "rows" => (fun j => (Subtype.val : rowSets j → Finset (Fin (s + 1))))
variable (selection : Fin (s + 1) ↪ G) (stride N : Fin nX → ℕ)
variable (Pdetect : Polynomial ℕ) (u pModel pSlice : ℝ) (Vtail : Fin m → ℝ≥0)
local notation "pDetect" => allocatedModelTestLog u pModel
local notation "qDetect" => allocatedModelTestLog u pModel
local notation "Ctail" => (4 * ∏ j, earlyConstantDensityCap (Fintype.card (I j)) (n j) (R j) (Vtail j))
local notation "Kslice" => Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))
variable (α τ : ℝ)
variable {P : ℝ}

local notation "grid" => allocatedGridAxis (I := I) U basis S.value
local notation "degree" => layerSamplerDegree I n
local notation "Tuple" => PrincipalTupleIndex (fun a : {a // ¬grid a} => B (Subtype.val a)) (fun a => degree (Subtype.val a))
local notation "jetRows" => selectedRows
local notation "activeB" => (fun a : {a // ¬grid a} => B (Subtype.val a))
local notation "activeDegree" => (fun a : {a // ¬grid a} => degree (Subtype.val a))
local notation "L" => principalAxisLength (fun a => ¬grid a) (allocatedPrincipalSides B U basis S)
local notation "positiveLengths" => (fun j : Tuple => allocatedPrincipalSides_pos B U basis S
  (Sigma.mk (Subtype.val (Sigma.fst j)) (Sigma.snd j)))

variable (Q : Fin m → Type) [∀ j, Fintype (Q j)]
variable (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (Q j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "source" => allocatedCoefficientSource B U basis hR hσ S
local notation "frozenSource" => allocatedFrozenCoefficientSource B U basis hR hσ S
local notation "reference" => allocatedLongJetReference B U basis S jetRows
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
local notation "jetHaar" => Measure.pi (fun j =>
  @Measure.pi (selectedRows j) _ (fullBooleanRowSetFintype (s + 1) (Fin.val j + 1)) _
    (fun _ : selectedRows j => ν j))
local notation "density" => allocatedCoefficientDensity B U basis hb o hR hσ S

variable [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
  OrdinaryPolynomialPhase.weight s)]
variable [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
  OrdinaryPolynomialPhase.weight s)]
variable [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
  OrdinaryPolynomialPhase.weight s)]
variable [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
  OrdinaryPolynomialPhase.weight s)]

include hR hσ hb o in

theorem preparedFullChartConditionalNativeDetection_sharedWidth
    (Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget : ℝ)
    (hDirect : PreparedModularGeneralDirectDetectionFreeTrimPreparedSharedWidthInterface
      (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
      (selection := selection) (stride := stride) (N := N)
      (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
      (Vtail := Vtail) (α := α / 2) (τ := τ) (hb := hb) (o := o)
      Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget)
    (hα : 0 < α)
    (hcount : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect)
    (hbudget : OrdinaryPolynomialPhase.budget s ≤
      Pdetect.eval₂ (Nat.castRingHom ℝ) qDetect) :
    ∀ (_hstride : ∀ i, 0 < stride i) (_hstrideBound : ∀ i, (stride i : ℝ) ≤ Real.exp Qstride)
    (C : Fin m → ℝ) (_hC : ∀ j, 0 ≤ C j) (_hCbound : ∀ j, C j ≤ Real.exp Pchart)
    (_hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤ C j * ‖v‖)
    (Cforward : Fin m → ℝ≥0)
    (_hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤ Cforward j * ‖v‖)
    (_hForward : ∀ j, (Cforward j : ℝ) ≤ Real.exp Pchart)
    (_hVtail : ∀ j, (Vtail j : ℝ) ≤ Real.exp Pchart)
    (_hVactual : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ Vtail j)
    (_hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Pchart)
    (_hcutoff : (normalizedSiteCutoffBound : ℝ) ≤ Real.exp Pchart),
    ∀ (hτSpatial : 0 < τ), τ⁻¹ ≤ Real.exp Pphysical →
    τ ≤ 1 / 2 → (nX : ℝ) * τ ≤ 1 / 2 →
    let r := preparedModularGeneralDetectorResources (preparedModularGeneralDetectorConstants m s) (s + 1) Pmaster Plate
    let W := allocatedPhysicalRootBudget B U basis S (fun _ => 0)
    ∀ {ξn : ℝ} (hξn : 0 < ξn),
    ξn ≤ normalizedTupleNarrowWidth (Fin nX)
      (PrincipalTupleIndex B (layerSamplerDegree I n)) selection
      (allocatedDetectedKernelCutoff s G (Fintype.card (LayerSamplerVariables G I n B)) Pdetect pDetect qDetect (α / 2))
      Pphysical coarseTarget → ξn⁻¹ ≤ Real.exp Plate →
    let hW := allocatedPhysicalRootBudget_nonneg B U basis S (fun _ => 0)
    ∀ (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride))
      (poly : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
      (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (poly j))
      (hmem : ∀ j ex, coefficients (poly j) ex ∈ U j)
      {Rrank : ℝ},
    (∀ i, Real.exp r.required ≤ (N i : ℝ)) →
    (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
    Real.exp r.required ≤ Rrank →
    let V := narrowTrimmedSpatialWidths (G := G) (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξn N
    cells.Nonempty →
    let bases := trimmedIntegerBox N (spatialTrimMargin τ N)
    let Z := selectedJointDensityMass bases stride cells V
      (allocatedJointBaseDensity B U basis hb o hR hσ S (Fin nX) poly hmem)
    ∃ (hN : ∀ i, 0 < N i) (hbases : bases.Nonempty) (hbox : (integerBox N).Nonempty)
      (hmass : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
      (_hnormalizer : |Z - 1| ≤ Real.exp (-r.E) ∧ Z ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧ 0 < Z ∧ Z⁻¹ ≤ 2)
      (_hmargin : ∀ i, 2 * spatialTrimMargin τ N i ≤ N i),
    let Path := bases × rectangularWeightIndices 0 V 1
    ∃ hcenter : ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
      let Zc := selectedJointDensityMass bases stride cells V
        (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      |Zc - 1| ≤ Real.exp (-r.E) ∧ Zc ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
        0 < Zc ∧ Zc⁻¹ ≤ 2,
    let centeredLaw := fun center => selectedJointFiniteLaw bases hbases stride cells V
      (narrowTrimmedSpatialWidths_pos hW hτSpatial hξn N hN) hmass
      (allocatedCenteredJointDensity B U basis hb o hR hσ S poly hmem center)
      (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S poly hmem center) (hcenter center).2.2.1
    ∃ _hweight : ∀ z, Measurable (fun center => (centeredLaw center).weight z),
    ∀ center : CoefficientTorus (K := LayerSamplerVariables G I n B) U,
    let pathLaw := centeredLaw center
    let sides := Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B U basis S)
    let Sites := integerBox sides
    ∀ {η : Type},
      ∀ chosen : Path → Option η → LocalMajorSliceTest
        (OrdinaryPolynomialPhase.nilmanifold s) sides pSlice
        (OrdinaryPolynomialPhase.budget s),
      SampledSliceNativeDetection J N hbox poly pathLaw
        (fun z (x : Sites) => jointIntegerPhysicalSite x.val (z.1.val, z.2.val))
        (fun z a => (chosen z a).slice.subtypeSites)
        (fun z a (x : Sites) => (chosen z a).weight x.val) s r.nativeBudget α := by
  intro hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
    hVtail hVactual hprofile hcutoff hτSpatial hτInv hτHalf hτDim
    r W ξn hξn hξn_le hξLate hW cells poly hp hmem Rrank hsize hrank hRank V hCells bases Z
  have hconditional := preparedModularGeneralConditionalDetectionFreeTrimSharedWidth_of_direct
    (B := B) (U := U) (basis := basis) (S := S) (hR := hR) (hσ := hσ)
    (selection := selection) (stride := stride) (N := N)
    (Pdetect := Pdetect) (u := u) (pModel := pModel) (pSlice := pSlice)
    (Vtail := Vtail) (α := α) (τ := τ) (hb := hb) (o := o)
    Pchart Qstride Pmaster Plate pGain Pphysical coarseTarget hDirect
  obtain ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, htail⟩ :=
    hconditional hstride hstrideBound C hC hCbound hchart Cforward hforward hForward
      hVtail hVactual hprofile hcutoff hτSpatial hτInv hτHalf hτDim
      hξn hξn_le hξLate cells poly hp hmem hsize hrank hRank hCells
  refine ⟨hN, hbases, hbox, hmass, hnormalizer, hmargin, ?_⟩
  intro Path
  obtain ⟨hcenter, hweight, hdetect⟩ := htail
  refine ⟨hcenter, hweight, ?_⟩
  intro center pathLaw sides Sites η chosen
  have hfamily := hdetect center (fun _ _ => OrdinaryPolynomialPhase.nilmanifold s)
    (fun z a => (chosen z a).test)
    (fun z a => (chosen z a).slice.subtypeSites)
    (fun z a i => ((chosen z a).slice.start i : ℤ))
    (fun z a => (chosen z a).stride)
    (fun z a => (chosen z a).slice.length)
    (fun z a => (chosen z a).stride_pos)
    (fun z a => ((chosen z a).slice.subtypeSites_image_val).trans
      (chosen z a).slice.integerPoints_eq_commonStrideBox)
    (fun z a => (chosen z a).slice.subtypeSites_dense (chosen z a).dense)
    hcount
    (fun z a => (chosen z a).complexity.mono hbudget)
    (fun z a => (chosen z a).norm)
  intro signal hsignal hsupp hlarge
  exact hfamily signal hα hsignal hsupp hlarge

end Consumer
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalRetainedForecastModel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem

variable {A} {L M : Type} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold}
    {outputCost outputMass outputScore : ℝ}

namespace Conclusion

variable (out : P.Conclusion outputCost outputMass outputScore)

local instance : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_retained_forecast_model
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata precision C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 massLog + 20) + 32 ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcost : outputCost ≤ pSlice) (htest : 2 ≤ pTest)
    (hshort : ∀ z : out.retained, ∀ i : {i // ¬(P.chart ⟨z.val, out.subset z.property⟩).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp pSlice)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (input : integerBox N → ℂ) (hinput : ∀ v, ‖input v‖ ≤ Real.exp p) :
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : X → ℕ) 0 commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    ∃ model : CenteredForecastModel (integerBox N),
      (∀ i, model.models i ∈ native) ∧
      input = (∑ i, model.coefficient i • model.models i) + model.residual ∧
      (∑ i, |model.coefficient i|) ≤ Real.exp (Qmodel + 2) ∧
      A.law.mean (fun z => if hz : z ∈ out.retained then
        ‖(out.siteLaw ⟨z, hz⟩).complexMean
          (fun t => model.residual (A.physicalBox hξone hmargin z t))‖ else 0) ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data f).target‖ ≤ Real.exp (-u)) ∧
      (model.nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) := by
  classical
  intro commonBudget Qmodel native
  let packet := out.residualPacket hSlice hcost htest hshort
  obtain ⟨model, hmodels, heq, hcoeff, hlocal, hforecast, hterms⟩ :=
    A.exists_fixedCenter_forecast_model hξone hmargin hu hp hbudget hNative
      hSliceLog hC hCp hCap hAccuracy hPrecision hdirect hexcess
      (Tests := fun _ => Unit)
      (fun _ _ => RationalTorus.trivialNilmanifold 0)
      (fun z _ => (packet z).test)
      (fun z _ => (packet z).slice.subtypeSites)
      (fun z _ i => ((packet z).slice.start i : ℤ))
      (fun z _ => (packet z).stride)
      (fun z _ => (packet z).slice.length)
      (fun z _ => (packet z).stride_pos)
      (fun z _ => (packet z).slice.subtypeSites_image_val.trans
        (packet z).slice.integerPoints_eq_commonStrideBox)
      (fun z _ => (packet z).slice.subtypeSites_dense (packet z).dense)
      (fun z _ => (packet z).complexity) (fun z _ => (packet z).norm)
      data input hinput
  refine ⟨model, hmodels, heq, hcoeff, ?_, hforecast, hterms⟩
  exact (out.retained_residual_mean_le_sampledSliceSeminorm hSlice hcost htest hshort
    (A.physicalBox hξone hmargin) model.residual).trans hlocal

end Conclusion
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Nilpotent.AllocatedKeptCommonCurrentGradeLocalNiltest
noncomputable section
namespace OAI

section

namespace Erdos3

open Module _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators TensorProduct

theorem realPolynomialCoefficientGrid_homogeneousComponent {σ : Type*}
    {q : ℕ} {P : MvPolynomial σ ℝ} (hP : realPolynomialCoefficientGrid q P)
    (k : ℕ) : realPolynomialCoefficientGrid q (homogeneousComponent k P) := by
  classical
  obtain ⟨z, hz⟩ := hP
  refine ⟨fun α => if α.degree = k then z α else 0, funext fun α => ?_⟩
  change ((if α.degree = k then z α else 0 : ℤ) : ℝ) =
    (q : ℝ) * (homogeneousComponent k P).coeff α
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · exact congrFun hz α
  · simp

theorem homogeneousComponent_scaled_coeff_bound {σ : Type*}
    (P : MvPolynomial σ ℝ) (k : ℕ) (N : σ → ℝ)
    (hN : ∀ i, 0 < N i) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ α, |P.coeff α| ≤ M / monomialScale N α) :
    ∀ α, |(homogeneousComponent k P).coeff α| ≤ M / monomialScale N α := by
  intro α
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · exact hP α
  · simpa only [abs_zero] using div_nonneg hM (monomialScale_pos N hN α).le

namespace NilpotentLieFiltration

variable {U ι L : Type*} [Fintype U] [DecidableEq U] [Fintype ι]
  [LieRing L] [LieAlgebra ℚ L] {s n : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]
  [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
    OrdinaryPolynomialPhase.weight n)]

theorem exists_currentGrade_localMajor_niltest
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (hθW : ∀ x ∈ W, θ x = 0)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b ω hF (fun _ : U => 1) W))
    (hE : F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) E₀ =
      F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) E)
    (hR : F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) R =
      F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) R₀)
    (N : U → ℕ) (H m : ℕ) (hm : 0 < m) (M p : ℝ) (hM : 0 ≤ M)
    (hθH : ∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) H)
    (hslow : F.SymbolSlowBound b ω hF (fun _ : U => 1)
      (fun i => (N i : ℝ)) M (E₀⁻¹ * E))
    (hgrid : F.SymbolRationalGrid b ω hF (fun _ : U => 1) m (R * R₀⁻¹))
    (hp : 1 ≤ p) (hdim : (Fintype.card U : ℝ) ≤ p)
    (hMexp : (Fintype.card ι : ℝ) * H * M ≤ Real.exp p)
    (hqexp : ((H ^ Fintype.card ι * m : ℕ) : ℝ) ≤ Real.exp p)
    (f : (U → ℤ) → ℝ)
    (hN : ∀ i, Real.exp ((p + (n + 401 : ℕ)) ^ (n + 401)) ≤ (N i : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ Fintype.card ι * m ∧
      ∃ A : ResidueBoxSlice N q,
        IsDenseCommonStrideBox N ((p + (n + 401 : ℕ)) ^ (n + 401)) A.integerPoints ∧
        (𝔼 x : (∀ i, Fin (N i)), f (fun i => ((x i).val : ℤ))) ≤
          (𝔼 x ∈ A.integerPoints, f x) ∧
        ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
          T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
          (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
            (Real.fourierChar (eval (fun i => (x i : ℝ))
              (homogeneousComponent (n + 1)
                (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ
                  (E₀⁻¹ * (E * P * R) * R₀⁻¹)))) : ℂ) *
              star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  have hNpos : ∀ i, 0 < (N i : ℝ) := fun i => (Real.exp_pos _).trans_le (hN i)
  obtain ⟨q, hq, hqbound, hqgrid⟩ :=
    F.scalarSymbolPolynomial_exists_coefficient_grid b ω hF (fun _ : U => 1)
      θ hθH m hm (R * R₀⁻¹) hgrid
  let φ := F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ
    (E₀⁻¹ * (E * P * R) * R₀⁻¹)
  let slow := homogeneousComponent (n + 1)
    (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ (E₀⁻¹ * E))
  let rat := homogeneousComponent (n + 1)
    (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ (R * R₀⁻¹))
  have htop : homogeneousComponent (n + 1) (homogeneousComponent (n + 1) φ) =
      slow + rat := by
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)]
    exact F.scalarSymbolPolynomial_homogeneous_normalized_splitting b ω hF θ W hθW
      (n + 1) E P R E₀ R₀ hP hE hR
  have hcap : 0 ≤ (Fintype.card ι : ℝ) * H * M := by positivity
  have hcoeff : ∀ α, |slow.coeff α| ≤
      ((Fintype.card ι : ℝ) * H * M) / monomialScale (fun i => (N i : ℝ)) α :=
    homogeneousComponent_scaled_coeff_bound _ (n + 1) _ hNpos _ hcap
      (F.scalarSymbolPolynomial_slow_coefficients_of_height b ω hF (fun _ : U => 1)
        θ _ hNpos hM hθH (E₀⁻¹ * E) hslow)
  obtain ⟨A, hA, hscore, T, hTnorm, hTbudget, hcorr⟩ :=
    exists_localMajor_dense_slice_niltest_early N q hq
      (homogeneousComponent (n + 1) φ) slow rat
      (homogeneousComponent_isHomogeneous _ _).totalDegree_le
      (homogeneousComponent_isHomogeneous _ _).totalDegree_le htop
      (realPolynomialCoefficientGrid_homogeneousComponent hqgrid (n + 1))
      ((Fintype.card ι : ℝ) * H * M) p hcap hp hdim hMexp
      ((Nat.cast_le.mpr hqbound).trans hqexp) hcoeff f hN
  exact ⟨q, hq, hqbound, A, hA, hscore, T, hTnorm, hTbudget, hcorr⟩

theorem exists_currentGrade_localMajor_niltest_with_lower_phase
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (W : LieSubalgebra ℚ F.AssociatedGraded)
    (θ : F.AssociatedGraded →ₗ[ℚ] ℚ) (hθW : ∀ x ∈ W, θ x = 0)
    (E P R E₀ R₀ : F.RealPolynomialSymbolGroup (fun _ : U => 1))
    (hP : P.coord ∈ realificationLieSubalgebra
      (F.symbolPointwiseSubalgebra b ω hF (fun _ : U => 1) W))
    (hE : F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) E₀ =
      F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) E)
    (hR : F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) R =
      F.realSymbolGradeQuotientHom (fun _ : U => 1) (n + 1) R₀)
    (N : U → ℕ) (H m : ℕ) (hm : 0 < m) (M p : ℝ) (hM : 0 ≤ M)
    (hθH : ∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) H)
    (hslow : F.SymbolSlowBound b ω hF (fun _ : U => 1)
      (fun i => (N i : ℝ)) M (E₀⁻¹ * E))
    (hgrid : F.SymbolRationalGrid b ω hF (fun _ : U => 1) m (R * R₀⁻¹))
    (hp : 1 ≤ p) (hdim : (Fintype.card U : ℝ) ≤ p)
    (hMexp : (Fintype.card ι : ℝ) * H * M ≤ Real.exp p)
    (hqexp : ((H ^ Fintype.card ι * m : ℕ) : ℝ) ≤ Real.exp p)
    (f : (U → ℤ) → ℝ) (lower : MvPolynomial U ℝ)
    (hlower : lower.totalDegree ≤ n)
    (hN : ∀ i, Real.exp ((p + (n + 401 : ℕ)) ^ (n + 401)) ≤ (N i : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ H ^ Fintype.card ι * m ∧
      ∃ A : ResidueBoxSlice N q,
        IsDenseCommonStrideBox N ((p + (n + 401 : ℕ)) ^ (n + 401)) A.integerPoints ∧
        (𝔼 x : (∀ i, Fin (N i)), f (fun i => ((x i).val : ℤ))) ≤
          (𝔼 x ∈ A.integerPoints, f x) ∧
        ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : U => 1),
          T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
          (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
            (Real.fourierChar (eval (fun i => (x i : ℝ))
              (homogeneousComponent (n + 1)
                (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ
                  (E₀⁻¹ * (E * P * R) * R₀⁻¹)) + lower)) : ℂ) *
              star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  have hNpos : ∀ i, 0 < (N i : ℝ) := fun i => (Real.exp_pos _).trans_le (hN i)
  obtain ⟨q, hq, hqbound, hqgrid⟩ :=
    F.scalarSymbolPolynomial_exists_coefficient_grid b ω hF (fun _ : U => 1)
      θ hθH m hm (R * R₀⁻¹) hgrid
  let φ := F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ
    (E₀⁻¹ * (E * P * R) * R₀⁻¹)
  let slow := homogeneousComponent (n + 1)
    (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ (E₀⁻¹ * E))
  let rat := homogeneousComponent (n + 1)
    (F.scalarSymbolPolynomial b ω hF (fun _ : U => 1) θ (R * R₀⁻¹))
  have htop : homogeneousComponent (n + 1) (homogeneousComponent (n + 1) φ + lower) =
      slow + rat := by
    rw [map_add, homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _),
      homogeneousComponent_eq_zero _ lower (by omega), add_zero]
    exact F.scalarSymbolPolynomial_homogeneous_normalized_splitting b ω hF θ W hθW
      (n + 1) E P R E₀ R₀ hP hE hR
  have hcap : 0 ≤ (Fintype.card ι : ℝ) * H * M := by positivity
  have hcoeff : ∀ α, |slow.coeff α| ≤
      ((Fintype.card ι : ℝ) * H * M) / monomialScale (fun i => (N i : ℝ)) α :=
    homogeneousComponent_scaled_coeff_bound _ (n + 1) _ hNpos _ hcap
      (F.scalarSymbolPolynomial_slow_coefficients_of_height b ω hF (fun _ : U => 1)
        θ _ hNpos hM hθH (E₀⁻¹ * E) hslow)
  obtain ⟨A, hA, hscore, T, hTnorm, hTbudget, hcorr⟩ :=
    exists_localMajor_dense_slice_niltest_early N q hq
      (homogeneousComponent (n + 1) φ + lower) slow rat
      ((totalDegree_add _ _).trans (max_le
        (homogeneousComponent_isHomogeneous _ _).totalDegree_le (hlower.trans (Nat.le_succ n))))
      (homogeneousComponent_isHomogeneous _ _).totalDegree_le htop
      (realPolynomialCoefficientGrid_homogeneousComponent hqgrid (n + 1))
      ((Fintype.card ι : ℝ) * H * M) p hcap hp hdim hMexp
      ((Nat.cast_le.mpr hqbound).trans hqexp) hcoeff f hN
  exact ⟨q, hq, hqbound, A, hA, hscore, T, hTnorm, hTbudget, hcorr⟩

end NilpotentLieFiltration

end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

theorem exists_actual_path_current_grade_local_niltest (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {τ ι κ L : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card τ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ N : τ → ℕ, (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ {n : ℕ}
          [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)], n ≤ s →
        ∀ (U : LieSubalgebra ℚ F.AssociatedGraded)
          (vg : κ → F.PolynomialSymbol (fun _ : τ => 1)),
        Submodule.span ℚ (Set.range vg) =
          (F.symbolPointwiseSubalgebra b ω hF (fun _ : τ => 1) U).toSubmodule →
        (∀ i z, RationalHeightLE
          ((F.polynomialSymbolBasis b ω hF (fun _ : τ => 1)).repr (vg i) z) H) →
        ∀ {σ : Type*} (w : σ → ℕ) (β : σ → MvPolynomial τ ℝ),
        ∀ hβ : ∀ i, β i ∈ weightedSupportLE (fun _ : τ => 1) (w i),
        ∀ K : Set (σ → ℝ),
        (∀ u : τ → ℝ,
          (fun i => MvPolynomial.eval u
            (weightedHomogeneousComponent (fun _ : τ => 1) (w i) (β i))) ∈ K) →
        ∀ (g : (F.realification.adaptedPolynomialFiltration w).Group)
          (E R : F.RealPolynomialSymbolGroup w),
        (∀ t ∈ K, ∀ j < n + 1, F.realSymbolGradeEvaluation b ω hF w j t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF w g * R⁻¹).coord ∈ realificationLieSubalgebra U) →
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF w (fun _ : τ => 1)
          (fun i => weightedHomogeneousComponent (fun _ : τ => 1) (w i) (β i))
          (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
        ∀ (El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : τ => 1)),
        El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ : τ => 1)
          (F.weightedAdaptedRealChartHom w (fun _ : τ => 1) β hβ g) →
        Pl.coord ∈ realificationLieSubalgebra
          (F.symbolPointwiseSubalgebra b ω hF (fun _ : τ => 1) U) →
        F.SymbolSlowBound b ω hF (fun _ : τ => 1) (fun i => (N i : ℝ))
          (Real.exp ((p + 2) ^ a)) El →
        F.SymbolSlowBound b ω hF (fun _ : τ => 1) (fun i => (N i : ℝ))
          (Real.exp ((p + 2) ^ a)) (pull E) →
        F.SymbolRationalGrid b ω hF (fun _ : τ => 1) l Rl →
        F.SymbolRationalGrid b ω hF (fun _ : τ => 1) l (pull R) →
        ∀ (θ : F.AssociatedGraded →ₗ[ℚ] ℚ), (∀ x ∈ U, θ x = 0) →
        ∀ (Hθ : ℕ) (pLocal : ℝ),
        (∀ i, RationalHeightLE (θ (F.associatedGradedBasis b ω hF i)) Hθ) →
        1 ≤ pLocal → (Fintype.card τ : ℝ) ≤ pLocal →
        (Fintype.card ι : ℝ) * Hθ * Real.exp ((p + C) ^ C) ≤ Real.exp pLocal →
        ((Hθ ^ Fintype.card ι * m : ℕ) : ℝ) ≤ Real.exp pLocal →
        ∀ (score : (τ → ℤ) → ℝ) (lower : MvPolynomial τ ℝ), lower.totalDegree ≤ n →
        (∀ i, Real.exp ((pLocal + (n + 401 : ℕ)) ^ (n + 401)) ≤ (N i : ℝ)) →
        ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * m ∧
          ∃ A : ResidueBoxSlice N q,
            IsDenseCommonStrideBox N ((pLocal + (n + 401 : ℕ)) ^ (n + 401)) A.integerPoints ∧
            (𝔼 x : (∀ i, Fin (N i)), score (fun i => ((x i).val : ℤ))) ≤
              (𝔼 x ∈ A.integerPoints, score x) ∧
            ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : τ => 1),
              T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
              (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
                (Real.fourierChar (eval (fun i => (x i : ℝ))
                  (homogeneousComponent (n + 1)
                    (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1) θ
                      ((pull E)⁻¹ * F.realPolynomialSymbolHom b ω hF (fun _ : τ => 1)
                        (F.weightedAdaptedRealChartHom w (fun _ : τ => 1) β hβ g) *
                          (pull R)⁻¹)) + lower)) : ℂ) *
                  star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  obtain ⟨C, hC, hreset⟩ := exists_actual_path_current_grade_reset s a
  refine ⟨C, hC, ?_⟩
  intro τ ι κ L _ _ _ _ _ _ F b ω hF H l p hH hl hp hι hτ hκ hHp hlp hb N hN
  obtain ⟨m, hm, hmp, hlm, hresetm⟩ := hreset F b ω hF (fun _ : τ => 1)
    (fun _ => Nat.zero_lt_one) H l p hH hl hp hι hτ hκ hHp hlp hb (fun i => (N i : ℝ)) hN
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro n _ _ _ _ hn U vg hspan hvg σ w β hβ K hK g E R hx
  dsimp only
  let pull := F.realSymbolHomogeneousPullbackHom b ω hF w (fun _ : τ => 1)
    (fun i => weightedHomogeneousComponent (fun _ : τ => 1) (w i) (β i))
    (fun _i => weightedHomogeneousComponent_isWeightedHomogeneous _ _)
  intro El Pl Rl hlocal hPl hEl hE hRl hR θ hθ Hθ pLocal hθH hpLocal hdimLocal
    hMexp hqexp score lower hlower hNLocal
  obtain ⟨E', P', R', hprod, hP', hE', hR', _, _, hslowdiff, hgriddiff⟩ :=
    hresetm U vg hspan hvg w β hβ K hK g E R (n + 1) (Nat.add_le_add_right hn 1)
      hx El Pl Rl hlocal hPl hEl hE hRl hR
  have htest := F.exists_currentGrade_localMajor_niltest_with_lower_phase b ω hF U θ hθ
    E' P' R' (pull E) (pull R) hP' hE' hR' N Hθ m hm
    (Real.exp ((p + C) ^ C)) pLocal (Real.exp_nonneg _) hθH hslowdiff hgriddiff
    hpLocal hdimLocal hMexp hqexp score lower hlower hNLocal
  rw [hprod] at htest
  exact htest

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration

open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped TensorProduct BigOperators

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

set_option maxHeartbeats 950000 in
theorem exists_actual_path_buffered_localMajor_niltest (s a : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {τ ι κ L : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]
      [LieRing L] [LieAlgebra ℚ L]
      (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
      (H l : ℕ) (p : ℝ), 1 ≤ H → 0 < l → 0 ≤ p →
      (Fintype.card ι : ℝ) ≤ p → (Fintype.card τ : ℝ) ≤ p → (Fintype.card κ : ℝ) ≤ p →
      (H : ℝ) ≤ Real.exp p → (l : ℝ) ≤ Real.exp p →
      (∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H) →
      ∀ N : τ → ℕ, (∀ i, Real.exp ((p + C) ^ C) ≤ (N i : ℝ)) →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp ((p + C) ^ C) ∧ l ∣ m ∧
        ∀ {n : ℕ}
          [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)]
          [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
            OrdinaryPolynomialPhase.weight n)], n ≤ s →
        ∀ (U : LieSubalgebra ℚ F.AssociatedGraded)
          (vg : κ → F.PolynomialSymbol (fun _ : τ => 1)),
        Submodule.span ℚ (Set.range vg) =
          (F.symbolPointwiseSubalgebra b ω hF (fun _ : τ => 1) U).toSubmodule →
        (∀ i z, RationalHeightLE
          ((F.polynomialSymbolBasis b ω hF (fun _ : τ => 1)).repr (vg i) z) H) →
        ∀ {mTag : ℕ} {X η : Type} (J : Fin mTag → Type) [∀ j, Fintype (J j)]
          (eQ : Basis η ℚ (F.AssociatedGraded ⧸ U.toSubmodule)) (j : η)
          (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
          (c : Fin (Fintype.card (LowTaggedIndex J (n + 1))) → ℝ)
          (β : X ⊕ (Σ j, J j) → MvPolynomial τ ℤ),
        ∀ hβ : ∀ i, integerSampledRealChart β i ∈
          weightedSupportLE (fun _ : τ => 1) (fullTaggedVariableWeight J i),
        ∀ K : Set ((X ⊕ (Σ j, J j)) → ℝ),
        (∀ u : τ → ℝ, (fun i => MvPolynomial.eval u
          (homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))) ∈ K) →
        ∀ (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group)
          (E R : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)),
        (∀ t ∈ K, ∀ d < n + 1,
          F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) d t
            (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord ∈
              realificationLieSubalgebra U) →
        let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
          (fun _ : τ => 1)
          (fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
          (fun i => sampledTopPhase_coordinate_homogeneous
            (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
        ∀ (El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : τ => 1)),
        El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ : τ => 1)
          (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : τ => 1)
            (integerSampledRealChart β) hβ g) →
        Pl.coord ∈ realificationLieSubalgebra
          (F.symbolPointwiseSubalgebra b ω hF (fun _ : τ => 1) U) →
        F.SymbolSlowBound b ω hF (fun _ : τ => 1) (fun i => (N i : ℝ))
          (Real.exp ((p + 2) ^ a)) El →
        F.SymbolSlowBound b ω hF (fun _ : τ => 1) (fun i => (N i : ℝ))
          (Real.exp ((p + 2) ^ a)) (pull E) →
        F.SymbolRationalGrid b ω hF (fun _ : τ => 1) l Rl →
        F.SymbolRationalGrid b ω hF (fun _ : τ => 1) l (pull R) →
        ∀ (Hθ : ℕ) (pLocal : ℝ),
        (∀ i, RationalHeightLE (((eQ.coord j).comp U.toSubmodule.mkQ)
          (F.associatedGradedBasis b ω hF i)) Hθ) →
        1 ≤ pLocal → (Fintype.card τ : ℝ) ≤ pLocal →
        (Fintype.card ι : ℝ) * Hθ * Real.exp ((p + C) ^ C) ≤ Real.exp pLocal →
        ((Hθ ^ Fintype.card ι * m : ℕ) : ℝ) ≤ Real.exp pLocal →
        ∀ score : (τ → ℤ) → ℝ,
        (∀ i, Real.exp ((pLocal + (n + 401 : ℕ)) ^ (n + 401)) ≤ (N i : ℝ)) →
        (∀ u ∈ integerBox N, ∀ i,
          |MvPolynomial.eval (fun x => (integerSampledSpatial β u x : ℝ))
            (lowTaggedPolynomial J (n + 1) poly i) - c i -
              (integerSampledLowTags J (n + 1) β u i : ℝ)| ≤ 1 / 8) →
        ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * m ∧
          ∃ A : ResidueBoxSlice N q,
            IsDenseCommonStrideBox N ((pLocal + (n + 401 : ℕ)) ^ (n + 401)) A.integerPoints ∧
            (𝔼 x : (∀ i, Fin (N i)), score (fun i => ((x i).val : ℤ))) ≤
              (𝔼 x ∈ A.integerPoints, score x) ∧
            ∃ T : (OrdinaryPolynomialPhase.nilmanifold n).Niltest (fun _ : τ => 1),
              T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget n) ∧
              (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ A.integerPoints,
                majorPhasePlateauSignal J (n + 1) poly c
                  (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
                    (lowTaggedVectorRestrict J (n + 1)
                      (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
                        U.toSubmodule (n + 1)
                        (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
                  (integerSampledSpatial β x) *
                    star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))‖ := by
  obtain ⟨C, hC, htest⟩ := exists_actual_path_current_grade_local_niltest s a
  refine ⟨C, hC, ?_⟩
  intro τ ι κ L _ _ _ _ _ _ F b ω hF H l p hH hl hp hι hτ hκ hHp hlp hb N hN
  obtain ⟨m, hm, hmp, hlm, htestm⟩ := htest F b ω hF H l p
    hH hl hp hι hτ hκ hHp hlp hb N hN
  refine ⟨m, hm, hmp, hlm, ?_⟩
  intro n _ _ _ _ hn U vg hspan hvg mTag X η J _ eQ j poly c β hβ K hK g E R hx
  dsimp only
  intro El Pl Rl hlocal hPl hEl hE hRl hR Hθ pLocal hθH hpLocal hdimLocal
    hMexp hqexp score hNLocal hbuffer
  obtain ⟨lower, hlower, hphase⟩ := F.exists_bufferedSampledCurrentGrade_phase
    b ω hF J β hβ U.toSubmodule eQ j n
    (F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g) E R poly c
  have hθ : ∀ x ∈ U, ((eQ.coord j).comp U.toSubmodule.mkQ) x = 0 :=
    fun x hx => F.quotientFunctional_kills_fast U.toSubmodule (eQ.coord j) x hx
  obtain ⟨q, hq, hqbound, A, hAdense, hscore, T, hTnorm, hTcomplexity, hcorr⟩ :=
    htestm hn U vg hspan hvg (fullTaggedVariableWeight J) (integerSampledRealChart β)
      hβ K hK g E R hx El Pl Rl hlocal hPl hEl hE hRl hR
      ((eQ.coord j).comp U.toSubmodule.mkQ) hθ Hθ pLocal hθH hpLocal hdimLocal
      hMexp hqexp score lower hlower hNLocal
  refine ⟨q, hq, hqbound, A, hAdense, hscore, T, hTnorm, hTcomplexity, ?_⟩
  have hactual := F.realPolynomialSymbolHom_weightedAdaptedRealChart b ω hF
    (fullTaggedVariableWeight J) (fun _ : τ => 1) (integerSampledRealChart β) hβ g
  have hinside (u : τ → ℤ) (hu : u ∈ A.integerPoints) : u ∈ integerBox N := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hu
    apply (mem_integerBox N _).mpr
    intro i
    refine ⟨Int.natCast_nonneg _, ?_⟩
    change ((A.point t i).val : ℤ) < (N i : ℤ)
    exact_mod_cast (A.point t i).isLt
  have heq : (𝔼 x ∈ A.integerPoints,
      majorPhasePlateauSignal J (n + 1) poly c
        (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
          (lowTaggedVectorRestrict J (n + 1)
            (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
              U.toSubmodule (n + 1)
              (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
        (integerSampledSpatial β x) *
          star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))) =
      (𝔼 x ∈ A.integerPoints,
        (Real.fourierChar (eval (fun i => (x i : ℝ))
          (homogeneousComponent (n + 1)
            (F.scalarSymbolPolynomial b ω hF (fun _ : τ => 1)
              ((eQ.coord j).comp U.toSubmodule.mkQ)
              ((F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
                (fun _ : τ => 1)
                (fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
                (fun i => sampledTopPhase_coordinate_homogeneous
                  (fullTaggedVariableWeight J i) (integerSampledRealChart β i)) E)⁻¹ *
                F.realPolynomialSymbolHom b ω hF (fun _ : τ => 1)
                  (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J) (fun _ : τ => 1)
                    (integerSampledRealChart β) hβ g) *
                (F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
                  (fun _ : τ => 1)
                  (fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
                  (fun i => sampledTopPhase_coordinate_homogeneous
                    (fullTaggedVariableWeight J i) (integerSampledRealChart β i)) R)⁻¹)) + lower)) : ℂ) *
          star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))) := by
    apply Finset.expect_congr rfl
    intro x hxA
    have h := hphase x (hbuffer x (hinside x hxA))
    rw [hactual]
    exact congrArg (fun z : ℂ => z *
      star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q x))) h
  rw [heq]
  exact hcorr

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped TensorProduct BigOperators Classical

attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

noncomputable def allocatedFrozenCurrentGradeResetConstant (s a : ℕ) : ℕ :=
  Classical.choose (exists_actual_path_buffered_localMajor_niltest.{0, 0, 0, 0} s a)

theorem allocatedFrozenCurrentGradeResetConstant_ge_two (s a : ℕ) :
    2 ≤ allocatedFrozenCurrentGradeResetConstant s a := by
  unfold allocatedFrozenCurrentGradeResetConstant
  with_reducible exact
    (Classical.choose_spec (exists_actual_path_buffered_localMajor_niltest.{0, 0, 0, 0} s a)).1

variable {mTag : ℕ} {G X : Type} [Fintype G] {I Deck J : Fin mTag → Type}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin mTag → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
variable (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (Utag j)))
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
variable {Rad σ : Fin mTag → ℝ} (S : LayerSamplerScale (G := G) B Utag btag Rad σ)
variable (hRad : ∀ j, 0 < Rad j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)

set_option maxHeartbeats 950000 in
theorem exists_allocated_frozen_current_grade_local_niltest (s a : ℕ)
    (keep : LayerSamplerVariables G I n B → Prop)
    {ι κ L : Type} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H l : ℕ) (p : ℝ) (hH : 1 ≤ H) (hl : 0 < l) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hτ : (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p) (hlp : (l : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    (hN : ∀ i : {i : LayerSamplerVariables G I n B // keep i},
      Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ≤
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val : ℕ) : ℝ)) :
    ∃ reset : ℕ, 0 < reset ∧
      (reset : ℝ) ≤ Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ∧ l ∣ reset ∧
      ∀ {r : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)], r ≤ s →
      ∀ (fast : LieSubalgebra ℚ F.AssociatedGraded)
        (vg : κ → F.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast).toSubmodule →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
      ∀ {η : Type} (eQ : Basis η ℚ (F.AssociatedGraded ⧸ fast.toSubmodule)) (j : η)
        (c : ∀ j, Utag j) (origin : X → ℤ)
        (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
        (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ),
      AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag S hRad hσ poly hm c origin v sample read →
      ∀ (fixed : {i : LayerSamplerVariables G I n B // ¬keep i} → ℤ),
      (∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val) →
      (∀ j, σ j ≤ 1) →
      ∀ (Cgeo : Fin mTag → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8) →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      ∀ (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (Bstage pK M LongSide : ℝ) (blocks : ℕ),
      RationalTaggedConstraintCertificate J Set.univ K Bstage blocks →
      (∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Utag j) → t ∈ K) →
      0 ≤ pK → Bstage ≤ pK → (∀ j, (Fintype.card (J j) : ℝ) ≤ pK) →
      0 ≤ M → (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ M) →
      1 ≤ LongSide →
      (∀ i, keep i → LongSide ≤ layerSamplerBox B Utag btag S i) →
      Real.exp ((pK + 2) ^ 9) ^ 2 * M < LongSide →
      let β := allocatedFrozenIntegerFullChart B Utag btag otag poly hm c origin v sample keep fixed
      let N := fun i : {i : LayerSamplerVariables G I n B // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val
      ∀ (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group)
        (E R : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J)),
      (∀ t ∈ K, ∀ d < r + 1,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) d t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord ∈
            realificationLieSubalgebra fast) →
      let pull := F.realSymbolHomogeneousPullbackHom b ω hF (fullTaggedVariableWeight J)
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => homogeneousComponent (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
        (fun i => sampledTopPhase_coordinate_homogeneous (fullTaggedVariableWeight J i) (integerSampledRealChart β i))
      ∀ (El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (integerSampledRealChart β)
          (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm c origin v sample keep fixed) g) →
      Pl.coord ∈ realificationLieSubalgebra
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast) →
      F.SymbolSlowBound b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => (N i : ℝ)) (Real.exp ((p + 2) ^ a)) El →
      F.SymbolSlowBound b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => (N i : ℝ)) (Real.exp ((p + 2) ^ a)) (pull E) →
      F.SymbolRationalGrid b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) l Rl →
      F.SymbolRationalGrid b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) l (pull R) →
      ∀ (Hθ : ℕ) (pLocal : ℝ),
      (∀ i, RationalHeightLE (((eQ.coord j).comp fast.toSubmodule.mkQ)
        (F.associatedGradedBasis b ω hF i)) Hθ) →
      1 ≤ pLocal → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pLocal →
      (Fintype.card ι : ℝ) * Hθ *
        Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
          allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal →
      ((Hθ ^ Fintype.card ι * reset : ℕ) : ℝ) ≤ Real.exp pLocal →
      ∀ score : ({i : LayerSamplerVariables G I n B // keep i} → ℤ) → ℝ,
      (∀ i, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (N i : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * reset ∧
        ∃ A : ResidueBoxSlice N q,
          IsDenseCommonStrideBox N ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) A.integerPoints ∧
          (𝔼 u : (∀ i, Fin (N i)), score (fun i => ((u i).val : ℤ))) ≤
            (𝔼 u ∈ A.integerPoints, score u) ∧
          ∃ T : (OrdinaryPolynomialPhase.nilmanifold r).Niltest
              (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1),
            T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget r) ∧
            (9 / 10 : ℝ) ≤ ‖𝔼 u ∈ A.integerPoints,
              majorPhasePlateauSignal J (r + 1) poly
                (fun i => (c (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
                (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
                  (lowTaggedVectorRestrict J (r + 1)
                    (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
                      fast.toSubmodule (r + 1)
                      (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
                (jointIntegerPhysicalSite (finiteSplitPoint keep u fixed) (origin, v)) *
                star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q u))‖ := by
  let N := fun i : {i : LayerSamplerVariables G I n B // keep i} =>
    Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val
  obtain ⟨reset, hreset, hresetbound, hlreset, hlocal⟩ :=
    (Classical.choose_spec (exists_actual_path_buffered_localMajor_niltest.{0, 0, 0, 0} s a)).2
      (τ := {i : LayerSamplerVariables G I n B // keep i}) (κ := κ)
      F b ω hF H l p hH hl hp hι hτ hκ hHp hlp hbracket N hN
  refine ⟨reset, hreset, hresetbound, hlreset, ?_⟩
  intro r _ _ _ _ hr fast vg hspan hvg η eQ j c origin v sample read hread fixed hfixed
    hσ1 Cgeo hCgeo hchart hsmall hpoly K Bstage pK M LongSide blocks hcertificate
    hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
  dsimp only
  intro g E R hinvariant El Pl Rl hfactor hPl hEl hE hRl hR Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal
  have hβ := allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm c origin v sample keep fixed
  have hrange := hread.integerFrozenFullChart_certified_top_range B Utag btag hbtag otag S hRad hσ
    poly hm hσ1 c origin v sample read K hcertificate hretained hpK hBpK hJ
    Cgeo hCgeo hchart hM hcap keep hLong hlong hthreshold fixed
  have hbuffer := hread.integerFrozenFullChart_low_residual B Utag btag hbtag otag S hRad hσ poly hm
    hσ1 Cgeo hCgeo hchart hsmall hpoly c origin v sample read keep fixed hfixed (r + 1)
  obtain ⟨q, hq, hqbound, A, hAdense, hscore, T, hTnorm, hTcomplexity, hcorr⟩ :=
    hlocal hr fast vg hspan hvg J eQ j poly
      (fun i => (c (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
      (allocatedFrozenIntegerFullChart B Utag btag otag poly hm c origin v sample keep fixed)
      hβ K hrange g E R hinvariant El Pl Rl hfactor hPl hEl hE hRl hR
      Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal hbuffer
  refine ⟨q, hq, hqbound, A, hAdense, hscore, T, hTnorm, hTcomplexity, ?_⟩
  simpa only [allocatedFrozenIntegerFullChart_spatial] using hcorr

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped TensorProduct BigOperators Classical
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

variable {mTag : ℕ} {G X : Type} [Fintype G] [Fintype X] {I Deck J : Fin mTag → Type}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin mTag → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
variable (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (Utag j)))
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
variable {Rad σ : Fin mTag → ℝ} (S : LayerSamplerScale (G := G) B Utag btag Rad σ)
variable (hRad : ∀ j, 0 < Rad j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)

set_option maxHeartbeats 950000 in
theorem exists_allocated_controlled_frozen_current_grade_local_niltest (s a : ℕ)
    (keep : LayerSamplerVariables G I n B → Prop)
    {ι κ L : Type} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H lLocal : ℕ) (p : ℝ) (hH : 1 ≤ H) (hlLocal : 0 < lLocal) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hτ : (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    (E R : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Nambient : X → ℕ) (hNambient : ∀ i, 0 < Nambient i) {budget : ℝ}
    (hcontrol : FullChartControlledFactors F b ω hF J poly Nambient E R budget)
    (hcommon : Real.exp budget * (lLocal : ℝ) ≤ Real.exp p)
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((mTag + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ mTag) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hN : ∀ i : {i : LayerSamplerVariables G I n B // keep i},
      Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ≤
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val : ℕ) : ℝ)) :
    ∃ qCurrent : ℕ, 0 < qCurrent ∧ (qCurrent : ℝ) ≤ Real.exp budget ∧
    ∃ reset : ℕ, 0 < reset ∧
      (reset : ℝ) ≤ Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ∧ qCurrent * lLocal ∣ reset ∧
      ∀ {r : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)], r ≤ s →
      ∀ (fast : LieSubalgebra ℚ F.AssociatedGraded)
        (vg : κ → F.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast).toSubmodule →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
      ∀ {η : Type} (eQ : Basis η ℚ (F.AssociatedGraded ⧸ fast.toSubmodule)) (j : η)
        (c : ∀ j, Utag j) (origin : X → ℤ)
        (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
        (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ),
      AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag S hRad hσ poly hm c origin v sample read →
      ∀ {τ ξ : ℝ}, 0 < τ → τ ≤ 1 → ξ ≤ 1 →
      v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths
          (allocatedPhysicalRootBudget B Utag btag S (fun _ => 0)) τ ξ Nambient) 1 →
      ∀ (fixed : {i : LayerSamplerVariables G I n B // ¬keep i} → ℤ),
      (∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val) →
      (∀ j, σ j ≤ 1) →
      ∀ (Cgeo : Fin mTag → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8) →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      ∀ (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (Bstage pK M LongSide : ℝ) (blocks : ℕ),
      RationalTaggedConstraintCertificate J Set.univ K Bstage blocks →
      (∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Utag j) → t ∈ K) →
      0 ≤ pK → Bstage ≤ pK → (∀ j, (Fintype.card (J j) : ℝ) ≤ pK) →
      0 ≤ M → (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ M) →
      1 ≤ LongSide →
      (∀ i, keep i → LongSide ≤ layerSamplerBox B Utag btag S i) →
      Real.exp ((pK + 2) ^ 9) ^ 2 * M < LongSide →
      let β := allocatedFrozenIntegerFullChart B Utag btag otag poly hm c origin v sample keep fixed
      let N := fun i : {i : LayerSamplerVariables G I n B // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val
      ∀ (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group),
      (∀ t ∈ K, ∀ d < r + 1,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) d t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord ∈
            realificationLieSubalgebra fast) →
      ∀ (El Pl Rl : F.RealPolynomialSymbolGroup (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      El * Pl * Rl = F.realPolynomialSymbolHom b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (integerSampledRealChart β)
          (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm c origin v sample keep fixed) g) →
      Pl.coord ∈ realificationLieSubalgebra
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast) →
      F.SymbolSlowBound b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
        (fun i => (N i : ℝ)) (Real.exp ((p + 2) ^ a)) El →
      F.SymbolRationalGrid b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) lLocal Rl →
      ∀ (Hθ : ℕ) (pLocal : ℝ),
      (∀ i, RationalHeightLE (((eQ.coord j).comp fast.toSubmodule.mkQ)
        (F.associatedGradedBasis b ω hF i)) Hθ) →
      1 ≤ pLocal → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pLocal →
      (Fintype.card ι : ℝ) * Hθ *
        Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
          allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal →
      ((Hθ ^ Fintype.card ι * reset : ℕ) : ℝ) ≤ Real.exp pLocal →
      ∀ score : ({i : LayerSamplerVariables G I n B // keep i} → ℤ) → ℝ,
      (∀ i, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (N i : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * reset ∧
        ∃ A : ResidueBoxSlice N q,
          IsDenseCommonStrideBox N ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) A.integerPoints ∧
          (𝔼 u : (∀ i, Fin (N i)), score (fun i => ((u i).val : ℤ))) ≤
            (𝔼 u ∈ A.integerPoints, score u) ∧
          ∃ T : (OrdinaryPolynomialPhase.nilmanifold r).Niltest
              (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1),
            T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget r) ∧
            (9 / 10 : ℝ) ≤ ‖𝔼 u ∈ A.integerPoints,
              majorPhasePlateauSignal J (r + 1) poly
                (fun i => (c (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
                (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
                  (lowTaggedVectorRestrict J (r + 1)
                    (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
                      fast.toSubmodule (r + 1)
                      (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
                (jointIntegerPhysicalSite (finiteSplitPoint keep u fixed) (origin, v)) *
                star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q u))‖ := by
  obtain ⟨qCurrent, hqCurrent, hqCurrentBound, hpulls⟩ :=
    hcontrol.exists_allocated_frozen_pullbacks B Utag btag hbtag otag S hRad hσ poly hm
      F b ω hF E R Nambient hNambient hallowance
  have hl : 0 < qCurrent * lLocal := Nat.mul_pos hqCurrent hlLocal
  have hlp : ((qCurrent * lLocal : ℕ) : ℝ) ≤ Real.exp p := by
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_right hqCurrentBound (Nat.cast_nonneg lLocal)).trans hcommon
  obtain ⟨reset, hreset, hresetbound, hlreset, hlocal⟩ :=
    exists_allocated_frozen_current_grade_local_niltest B Utag btag hbtag otag S hRad hσ poly hm
      s a keep F b ω hF H (qCurrent * lLocal) p hH hl hp hι hτ hκ hHp hlp hbracket hN
  refine ⟨qCurrent, hqCurrent, hqCurrentBound, reset, hreset, hresetbound, hlreset, ?_⟩
  intro r _ _ _ _ hr fast vg hspan hvg η eQ j c origin v sample read hread
    τ ξ hτpos hτone hξ hv fixed hfixed hσ1 Cgeo hCgeo hchart hsmall hpoly
    K Bstage pK M LongSide blocks hcertificate hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
  dsimp only
  intro g hinvariant El Pl Rl hfactor hPl hEl hRl Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal
  have hsmallOne : ∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 :=
    fun j => (hsmall j).trans (by norm_num)
  have hcurrent := hpulls c origin v sample read hread keep fixed
  have hpullR := hcurrent.1 (qCurrent * lLocal) (dvd_mul_right qCurrent lLocal)
  have hpullE := hcurrent.2 hτpos hτone hξ hv hσ1 hpoly Cgeo hCgeo hchart hsmallOne
  have hlocalR := F.symbolRationalGrid_mono b ω hF
    (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
    hlLocal (dvd_mul_left lLocal qCurrent) Rl hRl
  exact hlocal hr fast vg hspan hvg eQ j c origin v sample read hread fixed hfixed
    hσ1 Cgeo hCgeo hchart hsmall hpoly K Bstage pK M LongSide blocks hcertificate
    hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
    g E R hinvariant El Pl Rl hfactor hPl hEl hpullE hlocalR hpullR
    Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped TensorProduct BigOperators Classical
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

variable {mTag : ℕ} {G X : Type} [Fintype G] [Fintype X] {I Deck J : Fin mTag → Type}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin mTag → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
variable (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (Utag j)))
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
variable {Rad σ : Fin mTag → ℝ} (S : LayerSamplerScale (G := G) B Utag btag Rad σ)
variable (hRad : ∀ j, 0 < Rad j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)

set_option maxHeartbeats 950000 in
theorem exists_allocated_common_frozen_current_grade_local_niltest (s a : ℕ)
    (keep : LayerSamplerVariables G I n B → Prop)
    {ι κ L : Type} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H lLocal : ℕ) (p : ℝ) (hH : 1 ≤ H) (hlLocal : 0 < lLocal) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hτ : (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    (E R : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Nambient : X → ℕ) (hNambient : ∀ i, 0 < Nambient i) {budget : ℝ}
    (hcontrol : FullChartControlledFactors F b ω hF J poly Nambient E R budget)
    (hcommon : Real.exp budget * (lLocal : ℝ) ≤ Real.exp p)
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((mTag + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ mTag) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hN : ∀ i : {i : LayerSamplerVariables G I n B // keep i},
      Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ≤
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val : ℕ) : ℝ)) :
    ∃ qCurrent : ℕ, 0 < qCurrent ∧ (qCurrent : ℝ) ≤ Real.exp budget ∧
    ∃ reset : ℕ, 0 < reset ∧
      (reset : ℝ) ≤ Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ∧ qCurrent * lLocal ∣ reset ∧
      ∀ {r : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)], r ≤ s →
      ∀ (fast : LieSubalgebra ℚ F.AssociatedGraded)
        (vg : κ → F.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast).toSubmodule →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
      ∀ {η : Type} (eQ : Basis η ℚ (F.AssociatedGraded ⧸ fast.toSubmodule)) (j : η)
        (c : ∀ j, Utag j) (origin : X → ℤ)
        (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
        (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ),
      AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag S hRad hσ poly hm c origin v sample read →
      ∀ {τ ξ : ℝ}, 0 < τ → τ ≤ 1 → ξ ≤ 1 →
      v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths
          (allocatedPhysicalRootBudget B Utag btag S (fun _ => 0)) τ ξ Nambient) 1 →
      ∀ (fixed : {i : LayerSamplerVariables G I n B // ¬keep i} → ℤ),
      (∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val) →
      (∀ j, σ j ≤ 1) →
      ∀ (Cgeo : Fin mTag → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8) →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      ∀ (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (Bstage pK M LongSide : ℝ) (blocks : ℕ),
      RationalTaggedConstraintCertificate J Set.univ K Bstage blocks →
      (∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Utag j) → t ∈ K) →
      0 ≤ pK → Bstage ≤ pK → (∀ j, (Fintype.card (J j) : ℝ) ≤ pK) →
      0 ≤ M → (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ M) →
      1 ≤ LongSide →
      (∀ i, keep i → LongSide ≤ layerSamplerBox B Utag btag S i) →
      Real.exp ((pK + 2) ^ 9) ^ 2 * M < LongSide →
      let N := fun i : {i : LayerSamplerVariables G I n B // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val
      ∀ (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group),
      (∀ t ∈ K, ∀ d < r + 1,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) d t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord ∈
            realificationLieSubalgebra fast) →
      F.HasCommonRefilteredOrbitFactors b ω hF
        (layerSamplerBox B Utag btag S) ((p + 2) ^ a) lLocal fast
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : LayerSamplerVariables G I n B => 1)
          (integerSampledRealChart
            (allocatedRecoveredIntegerFullChart B Utag btag otag poly hm c origin v sample))
          (allocatedRecoveredIntegerFullChart_support B Utag btag otag poly hm c origin v sample) g) →
      ∀ (Hθ : ℕ) (pLocal : ℝ),
      (∀ i, RationalHeightLE (((eQ.coord j).comp fast.toSubmodule.mkQ)
        (F.associatedGradedBasis b ω hF i)) Hθ) →
      1 ≤ pLocal → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pLocal →
      (Fintype.card ι : ℝ) * Hθ *
        Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
          allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal →
      ((Hθ ^ Fintype.card ι * reset : ℕ) : ℝ) ≤ Real.exp pLocal →
      ∀ score : ({i : LayerSamplerVariables G I n B // keep i} → ℤ) → ℝ,
      (∀ i, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (N i : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * reset ∧
        ∃ A : ResidueBoxSlice N q,
          IsDenseCommonStrideBox N ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) A.integerPoints ∧
          (𝔼 u : (∀ i, Fin (N i)), score (fun i => ((u i).val : ℤ))) ≤
            (𝔼 u ∈ A.integerPoints, score u) ∧
          ∃ T : (OrdinaryPolynomialPhase.nilmanifold r).Niltest
              (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1),
            T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget r) ∧
            (9 / 10 : ℝ) ≤ ‖𝔼 u ∈ A.integerPoints,
              majorPhasePlateauSignal J (r + 1) poly
                (fun i => (c (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
                (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
                  (lowTaggedVectorRestrict J (r + 1)
                    (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
                      fast.toSubmodule (r + 1)
                      (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
                (jointIntegerPhysicalSite (finiteSplitPoint keep u fixed) (origin, v)) *
                star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q u))‖ := by
  obtain ⟨qCurrent, hqCurrent, hqCurrentBound, reset, hreset, hresetbound, hlreset, hlocal⟩ :=
    exists_allocated_controlled_frozen_current_grade_local_niltest B Utag btag hbtag otag S hRad hσ poly hm
      s a keep F b ω hF H lLocal p hH hlLocal hp hι hτ hκ hHp hbracket
      E R Nambient hNambient hcontrol hcommon hallowance hN
  refine ⟨qCurrent, hqCurrent, hqCurrentBound, reset, hreset, hresetbound, hlreset, ?_⟩
  intro r _ _ _ _ hr fast vg hspan hvg η eQ j c origin v sample read hread
    τ ξ hτpos hτone hξ hv fixed hfixed hσ1 Cgeo hCgeo hchart hsmall hpoly
    K Bstage pK M LongSide blocks hcertificate hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
  dsimp only
  intro g hinvariant hnative Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal
  obtain ⟨El, Pl, Rl, hfactor, hPl, hEl, hRl⟩ :=
    hnative.allocatedFrozenSymbolFactors F b ω hF B Utag btag otag S poly hm
      c origin v sample keep fixed ((p + 2) ^ a) lLocal fast g
  exact hlocal hr fast vg hspan hvg eQ j c origin v sample read hread hτpos hτone hξ hv
    fixed hfixed hσ1 Cgeo hCgeo hchart hsmall hpoly K Bstage pK M LongSide blocks hcertificate
    hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
    g hinvariant El Pl Rl hfactor hPl hEl hRl
    Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal

end Erdos3.NilpotentLieFiltration

end

section

namespace Erdos3
open Module VectorPolynomial Submodule BooleanCubeKernel RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct NNReal

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U btag R σ}
    {hb : ∀ j, span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U btag S hb o hR hσ N poly hm τ ξ stride cells center)

namespace NilpotentLieFiltration

theorem exists_allocated_full_chart_major_correlation_witness_of_frozen_local_niltests
    {k t : ℕ} {L ι η : Type} [Fintype η]
    [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
      OrdinaryPolynomialPhase.weight t)]
    [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
      OrdinaryPolynomialPhase.weight t)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
      OrdinaryPolynomialPhase.weight t)]
    [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra
      OrdinaryPolynomialPhase.weight t)]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (fast : Submodule ℚ F.AssociatedGraded)
    (basis : Basis η ℝ (ℝ ⊗[ℚ] (F.AssociatedGraded ⧸ fast)))
    (Z left right : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (htk : t < k)
    (hpoly : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (c : Fin (Fintype.card (LowTaggedIndex J k)) → ℝ)
    (pSlice pTest pNative pMajor Rrank : ℝ) (C : ℕ)
    (hpNative : 2 ≤ pNative) (hη : (Fintype.card η : ℝ) ≤ pNative)
    (hNativeMajor : pNative ≤ pMajor) (hproduct : productNiltestBudget pNative ≤ pMajor)
    (hdim : ((Fintype.card X + Fintype.card (Σ j, J j) : ℕ) : ℝ) ≤ pMajor)
    (hN : ∀ i, Real.exp ((pMajor + C) ^ C) ≤ (N i : ℝ))
    (hRrank : Real.exp ((pMajor + C) ^ C) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1)
      (fun i => (N i : ℝ)) Rrank (U j) (poly j))
    (good : η → Finset A.Path)
    (keep : LayerSamplerVariables G I n B → Prop)
    (cost Bshort : ℝ) (hcost : 0 ≤ cost)
    (hBshort : 1 ≤ Bshort) (hshort : ∀ i, ¬keep i → (A.sides i : ℝ) ≤ Bshort)
    (hξ : ξ ≤ 1)
    (α : ℝ) (hmass : ∀ j, α ≤ (9 / 10 : ℝ) * A.law.mass (good j))
    (hdirect : A.NativeDetection t pSlice pTest pNative α)
    (hslice : max cost (Real.log Bshort) ≤ pSlice)
    (htest : OrdinaryPolynomialPhase.budget t ≤ pTest)
    (strideBound : η → A.Path → ℕ)
    (score : η → A.Path → ({i : LayerSamplerVariables G I n B // keep i} → ℤ) → ℝ)
    (hlocal : ∀ j z, z ∈ good j →
      ∃ fixed : {i // ¬keep i} → ℤ,
        (∀ i, 0 ≤ fixed i ∧ fixed i < A.sides i.val) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ strideBound j z ∧
      ∃ slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) q,
        IsDenseCommonStrideBox (fun i : {i // keep i} => A.sides i.val) cost slice.integerPoints ∧
        (𝔼 x : (∀ i : {i // keep i}, Fin (A.sides i.val)),
          score j z (fun i => ((x i).val : ℤ))) ≤
          (𝔼 x ∈ slice.integerPoints, score j z x) ∧
      ∃ T : (OrdinaryPolynomialPhase.nilmanifold t).Niltest (fun _ : {i // keep i} => 1),
        T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget t) ∧
        (9 / 10 : ℝ) ≤ ‖𝔼 x ∈ slice.integerPoints,
          majorPhasePlateauSignal J k poly c
            (coordinate (basis.coord j).toAddMonoidHom
              (lowTaggedVectorRestrict J k (F.realSymbolGradeQuotientPolynomial b ω hF
                (fullTaggedVariableWeight (X := X) J) fast k (left⁻¹ * Z * right⁻¹).coord)))
            (jointIntegerPhysicalSite (finiteSplitPoint keep x fixed) (z.1.val, z.2.val)) *
              star (T.eval (commonStrideIndex (fun i => (slice.start i : ℤ)) q x))‖) :
    Nonempty (FullChartMajorCorrelationWitness F b ω hF J k fast basis
      Z left right N poly U pMajor Rrank C) := by
  apply exists_allocated_full_chart_major_correlation_witness_of_frozen_local_tests
    A F b ω hF fast basis Z left right htk hpoly c pSlice pTest pNative pMajor Rrank C
    hpNative hη hNativeMajor hproduct hdim hN hRrank hrank good keep cost Bshort
    hcost hBshort hshort hξ α hmass hdirect hslice htest
  intro j z hz
  obtain ⟨fixed, hfixed, q, hq, _, slice, hdense, _, T, hnorm, hcomplex, hcorr⟩ := hlocal j z hz
  let packet : LocalMajorSliceTest (OrdinaryPolynomialPhase.nilmanifold t)
      (fun i : {i // keep i} => A.sides i.val) cost (OrdinaryPolynomialPhase.budget t) :=
    { stride := q
      stride_pos := hq
      slice := slice
      dense := hdense
      test := T
      norm := by rw [hnorm]; norm_num
      complexity := hcomplex }
  exact ⟨fixed, hfixed, packet, hcorr⟩

end NilpotentLieFiltration
end Erdos3

end

section

namespace Erdos3.NilpotentLieFiltration
open Module VectorPolynomial _root_.MvPolynomial _root_.OAI.MvPolynomial BooleanCubeKernel
open scoped TensorProduct BigOperators Classical
attribute [local irreducible] weightedAdaptedRealChartHom realPolynomialSymbolHom
  realSymbolHomogeneousPullbackHom

variable {mTag : ℕ} {G X : Type} [Fintype G] [Fintype X] {I Deck J : Fin mTag → Type}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin mTag → ℕ} (B : LayerSamplerAxis I n → Type) [∀ k, Fintype (B k)]
variable (Utag : ∀ j, Submodule ℝ (J j → ℝ))
variable (btag : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (Utag j))ᗮ)
variable (hbtag : ∀ j, Submodule.span ℤ (Set.range (btag j)) = projectedIntegerLattice (euclideanSubspace (Utag j)))
variable (otag : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (Utag j)))
variable {Rad σ : Fin mTag → ℝ} (S : LayerSamplerScale (G := G) B Utag btag Rad σ)
variable (hRad : ∀ j, 0 < Rad j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ Utag j)

set_option maxHeartbeats 950000 in
theorem exists_allocated_kept_common_current_grade_local_niltest (s a : ℕ)
    (keep : LayerSamplerVariables G I n B → Prop)
    {ι κ L : Type} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (H lLocal : ℕ) (p : ℝ) (hH : 1 ≤ H) (hlLocal : 0 < lLocal) (hp : 0 ≤ p)
    (hι : (Fintype.card ι : ℝ) ≤ p)
    (hτ : (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ p)
    (hκ : (Fintype.card κ : ℝ) ≤ p)
    (hHp : (H : ℝ) ≤ Real.exp p)
    (hbracket : ∀ i j z, RationalHeightLE (b.repr ⁅b i, b j⁆ z) H)
    (E R : F.RealPolynomialSymbolGroup (fullTaggedVariableWeight (X := X) J))
    (Nambient : X → ℕ) (hNambient : ∀ i, 0 < Nambient i) {budget : ℝ}
    (hcontrol : FullChartControlledFactors F b ω hF J poly Nambient E R budget)
    (hcommon : Real.exp budget * (lLocal : ℝ) ≤ Real.exp p)
    (hallowance :
      (((s : ℝ) + 1) * ((Fintype.card (X ⊕ (Σ j, J j)) : ℝ) + 1) ^ s *
        Real.exp budget *
        (((mTag + 1 : ℕ) : ℝ) * ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ mTag) ^ s)
        ≤ Real.exp ((p + 2) ^ a))
    (hN : ∀ i : {i : LayerSamplerVariables G I n B // keep i},
      Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ≤
      ((Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val : ℕ) : ℝ)) :
    ∃ qCurrent : ℕ, 0 < qCurrent ∧ (qCurrent : ℝ) ≤ Real.exp budget ∧
    ∃ reset : ℕ, 0 < reset ∧
      (reset : ℝ) ≤ Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
        allocatedFrozenCurrentGradeResetConstant s a) ∧ qCurrent * lLocal ∣ reset ∧
      ∀ {r : ℕ}
        [TopologicalSpace (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [IsTopologicalAddGroup (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [ContinuousSMul ℝ (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)]
        [T2Space (ℝ ⊗[ℚ] PolynomialTranslationLie.weightedSubalgebra OrdinaryPolynomialPhase.weight r)], r ≤ s →
      ∀ (fast : LieSubalgebra ℚ F.AssociatedGraded)
        (vg : κ → F.PolynomialSymbol (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)),
      Submodule.span ℚ (Set.range vg) =
        (F.symbolPointwiseSubalgebra b ω hF (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1) fast).toSubmodule →
      (∀ i z, RationalHeightLE ((F.polynomialSymbolBasis b ω hF
        (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)).repr (vg i) z) H) →
      ∀ {η : Type} (eQ : Basis η ℚ (F.AssociatedGraded ⧸ fast.toSubmodule)) (j : η)
        (c : ∀ j, Utag j) (origin : X → ℤ)
        (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
        (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
        (read : AllocatedActualCoefficientIndex G X I Deck n B → ℤ),
      AllocatedCenteredFramedRecoveredSampleAt B Utag btag hbtag otag S hRad hσ poly hm c origin v sample read →
      ∀ {τ ξ : ℝ}, 0 < τ → τ ≤ 1 → ξ ≤ 1 →
      v ∈ rectangularWeightIndices 0
        (narrowTrimmedSpatialWidths
          (allocatedPhysicalRootBudget B Utag btag S (fun _ => 0)) τ ξ Nambient) 1 →
      ∀ (fixed : {i : LayerSamplerVariables G I n B // ¬keep i} → ℤ),
      (∀ i, 0 ≤ fixed i ∧ fixed i <
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val) →
      (∀ j, σ j ≤ 1) →
      ∀ (Cgeo : Fin mTag → ℝ), (∀ j, 0 ≤ Cgeo j) →
      (∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (Utag j)) (btag j)).symm x‖ ≤ Cgeo j * ‖x‖) →
      (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ 1 / 8) →
      (∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j)) →
      ∀ (K : Set ((X ⊕ (Σ j, J j)) → ℝ)) (Bstage pK M LongSide : ℝ) (blocks : ℕ),
      RationalTaggedConstraintCertificate J Set.univ K Bstage blocks →
      (∀ t, (∀ j, (fun i => t (Sum.inr ⟨j, i⟩)) ∈ Utag j) → t ∈ K) →
      0 ≤ pK → Bstage ≤ pK → (∀ j, (Fintype.card (J j) : ℝ) ≤ pK) →
      0 ≤ M → (∀ j, Cgeo j * (((Fintype.card (I j) : ℝ) + 1) * Rad j) ≤ M) →
      1 ≤ LongSide →
      (∀ i, keep i → LongSide ≤ layerSamplerBox B Utag btag S i) →
      Real.exp ((pK + 2) ^ 9) ^ 2 * M < LongSide →
      let N := fun i : {i : LayerSamplerVariables G I n B // keep i} =>
        Sum.elim (fun _ : G => S.value) (allocatedPrincipalSides B Utag btag S) i.val
      ∀ (g : (F.realification.adaptedPolynomialFiltration (fullTaggedVariableWeight (X := X) J)).Group),
      (∀ t ∈ K, ∀ d < r + 1,
        F.realSymbolGradeEvaluation b ω hF (fullTaggedVariableWeight J) d t
          (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord ∈
            realificationLieSubalgebra fast) →
      F.HasCommonRefilteredOrbitFactors b ω hF
        (fun i : {i : LayerSamplerVariables G I n B // keep i} => (N i : ℝ))
        ((p + 2) ^ a) lLocal fast
        (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
          (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1)
          (integerSampledRealChart
            (allocatedFrozenIntegerFullChart B Utag btag otag poly hm c origin v sample keep fixed))
          (allocatedFrozenIntegerFullChart_support B Utag btag otag poly hm c origin v sample keep fixed) g) →
      ∀ (Hθ : ℕ) (pLocal : ℝ),
      (∀ i, RationalHeightLE (((eQ.coord j).comp fast.toSubmodule.mkQ)
        (F.associatedGradedBasis b ω hF i)) Hθ) →
      1 ≤ pLocal → (Fintype.card {i : LayerSamplerVariables G I n B // keep i} : ℝ) ≤ pLocal →
      (Fintype.card ι : ℝ) * Hθ *
        Real.exp ((p + allocatedFrozenCurrentGradeResetConstant s a) ^
          allocatedFrozenCurrentGradeResetConstant s a) ≤ Real.exp pLocal →
      ((Hθ ^ Fintype.card ι * reset : ℕ) : ℝ) ≤ Real.exp pLocal →
      ∀ score : ({i : LayerSamplerVariables G I n B // keep i} → ℤ) → ℝ,
      (∀ i, Real.exp ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) ≤ (N i : ℝ)) →
      ∃ q : ℕ, 0 < q ∧ q ≤ Hθ ^ Fintype.card ι * reset ∧
        ∃ A : ResidueBoxSlice N q,
          IsDenseCommonStrideBox N ((pLocal + (r + 401 : ℕ)) ^ (r + 401)) A.integerPoints ∧
          (𝔼 u : (∀ i, Fin (N i)), score (fun i => ((u i).val : ℤ))) ≤
            (𝔼 u ∈ A.integerPoints, score u) ∧
          ∃ T : (OrdinaryPolynomialPhase.nilmanifold r).Niltest
              (fun _ : {i : LayerSamplerVariables G I n B // keep i} => 1),
            T.normBound = 1 ∧ T.ComplexityLE (OrdinaryPolynomialPhase.budget r) ∧
            (9 / 10 : ℝ) ≤ ‖𝔼 u ∈ A.integerPoints,
              majorPhasePlateauSignal J (r + 1) poly
                (fun i => (c (lowTaggedIndex J (r + 1) i).1).val (lowTaggedIndex J (r + 1) i).2)
                (coordinate ((eQ.baseChange ℝ).coord j).toAddMonoidHom
                  (lowTaggedVectorRestrict J (r + 1)
                    (F.realSymbolGradeQuotientPolynomial b ω hF (fullTaggedVariableWeight J)
                      fast.toSubmodule (r + 1)
                      (E⁻¹ * F.realPolynomialSymbolHom b ω hF (fullTaggedVariableWeight J) g * R⁻¹).coord)))
                (jointIntegerPhysicalSite (finiteSplitPoint keep u fixed) (origin, v)) *
                star (T.eval (commonStrideIndex (fun i => (A.start i : ℤ)) q u))‖ := by
  obtain ⟨qCurrent, hqCurrent, hqCurrentBound, reset, hreset, hresetbound, hlreset, hlocal⟩ :=
    exists_allocated_controlled_frozen_current_grade_local_niltest B Utag btag hbtag otag S hRad hσ poly hm
      s a keep F b ω hF H lLocal p hH hlLocal hp hι hτ hκ hHp hbracket
      E R Nambient hNambient hcontrol hcommon hallowance hN
  refine ⟨qCurrent, hqCurrent, hqCurrentBound, reset, hreset, hresetbound, hlreset, ?_⟩
  intro r _ _ _ _ hr fast vg hspan hvg η eQ j c origin v sample read hread
    τ ξ hτpos hτone hξ hv fixed hfixed hσ1 Cgeo hCgeo hchart hsmall hpoly
    K Bstage pK M LongSide blocks hcertificate hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
  dsimp only
  intro g hinvariant hnative Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal
  obtain ⟨El, Pl, Rl, hfactor, hPl, hEl, hRl⟩ :=
    hnative.symbolFactors F b ω hF _ ((p + 2) ^ a) lLocal fast _
  exact hlocal hr fast vg hspan hvg eQ j c origin v sample read hread hτpos hτone hξ hv
    fixed hfixed hσ1 Cgeo hCgeo hchart hsmall hpoly K Bstage pK M LongSide blocks hcertificate
    hretained hpK hBpK hJ hM hcap hLong hlong hthreshold
    g hinvariant El Pl Rl hfactor hPl hEl hRl
    Hθ pLocal hθ hpLocal hdimLocal hMexp hqexp score hNLocal

end Erdos3.NilpotentLieFiltration

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.AllocatedNativeDetectionBudgetMonotonicity
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped TensorProduct NNReal

theorem SampledSliceNativeDetection.mono_native
    {m : ℕ} {X Ω T : Type} [Fintype X] [DecidableEq X] [Fintype Ω] [Fintype T]
    {Tests : Ω → Type} {J : Fin m → Type} [∀ j, Fintype (J j)]
    {N : X → ℕ} {hbox : (integerBox N).Nonempty}
    {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {pathLaw : FiniteProbabilityWeights Ω} {physical : Ω → T → X → ℤ}
    {slices : ∀ z, Tests z → Finset T} {weight : ∀ z, Tests z → T → ℂ}
    {degree : ℕ} {pNative pNative' α : ℝ}
    (h : SampledSliceNativeDetection J N hbox poly pathLaw physical slices weight
      degree pNative α)
    (hpNative : pNative ≤ pNative') :
    SampledSliceNativeDetection J N hbox poly pathLaw physical slices weight
      degree pNative' α := by
  intro signal hsignal hsupp hlarge
  obtain ⟨W, g, ⟨model⟩, hcorr⟩ := h signal hsignal hsupp hlarge
  have hexp := Real.exp_le_exp.mpr hpNative
  have hLip : (⟨Real.exp pNative, Real.exp_nonneg _⟩ : ℝ≥0) ≤
      ⟨Real.exp pNative', Real.exp_nonneg _⟩ := hexp
  refine ⟨W.mono hexp hexp hLip, g, ⟨model.mono hpNative⟩, ?_⟩
  change Real.exp (-pNative') ≤
    ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) hbox).correlation
      (fun u => signal u.val) (fun u => star (W.eval N poly u.val) * g u)‖
  exact (Real.exp_le_exp.mpr (neg_le_neg hpNative)).trans hcorr

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

namespace AllocatedExternalCandidateSampler

variable {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

theorem NativeDetection.mono_native
    {degree : ℕ} {pSlice pTest pNative pNative' α : ℝ}
    (h : A.NativeDetection degree pSlice pTest pNative α)
    (hpNative : pNative ≤ pNative') :
    A.NativeDetection degree pSlice pTest pNative' α := by
  intro Tests _ Ldetect _ _ dims _ _ _ _ Ddetect Vdetect slices origin step length
    hstep hshape hdense hcomplex hnorm
  exact (h Ddetect Vdetect slices origin step length hstep hshape hdense hcomplex hnorm).mono_native
    hpNative

end AllocatedExternalCandidateSampler
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateShearBufferedModel
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j e, coefficients (poly j) e ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

namespace AllocatedExternalCandidateProblem.Conclusion

variable {A} {Y M : Type} [LieRing M] [LieAlgebra ℚ M] {s d t : ℕ}
    (patch : PolynomialPatch Y s d) [Fintype (PolynomialShearIndex patch.weight)]
    {Fmark : NilpotentLieFiltration M t}
    {φ : PolynomialShearLieAlgebra patch.weight ℚ →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (f : (X → ℤ) → ℝ) (lam : ℝ)
    {cost massThreshold scoreThreshold outputCost outputMass outputScore : ℝ}
    {P : AllocatedExternalCandidateProblem (E := E) A
      (polynomialShearNilmanifold patch.weight s patch.weight_le) Fmark φ marked
      (fun _ z => (patch.shearObservable z : ℂ)) (fun x => ((f x - lam : ℝ) : ℂ))
      cost massThreshold scoreThreshold}
    (out : P.Conclusion outputCost outputMass outputScore)

local instance : Nonempty A.Site := A.site_nonempty

theorem exists_fixedCenter_shear_buffered_model
    (hξone : ξ ≤ 1) (hmargin : ∀ x, 2 * spatialTrimMargin τ N x ≤ N x)
    {u p pSlice pTest localBudget Pnative massLog capLog Edata precision C : ℝ}
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hbudget : 0 ≤ localBudget)
    (hNative : 0 ≤ Pnative)
    (hSliceLog : pSlice * Fintype.card (LayerSamplerVariables G I n B) ≤ p)
    (hC : 1 ≤ C) (hCp : C ≤ Real.exp p) (hCap : capLog ≤ p)
    (hAccuracy : 2 * u + 4 * p + 12 ≤ Edata)
    (hPrecision : u + 2 * p + max (max localBudget (3 * Pnative + 3))
      (2 * u + 4 * p + max 0 massLog + 20) + 32 ≤ precision)
    (hdirect : A.NativeDetection 0 pSlice pTest localBudget
      (forecastAugmentedUnitThreshold u p
        (Real.exp (pSlice * Fintype.card (LayerSamplerVariables G I n B))) C (Real.exp capLog)))
    (hexcess : (FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).excessMass
      (A.law.siteLaw (A.physicalBox hξone hmargin)) C ≤ 6 * positiveProjectionAccuracy precision)
    (hSlice : 0 ≤ pSlice) (hcost : outputCost ≤ pSlice) (htest : 2 ≤ pTest)
    (hshort : ∀ z : out.retained, ∀ i : {i // ¬(P.chart ⟨z.val, out.subset z.property⟩).keep i},
      (A.sides i.val : ℝ) ≤ Real.exp pSlice)
    {Forecast : Type} [Nonempty Forecast]
    (data : Forecast → ActualForecastData N poly Pnative massLog capLog Edata)
    (hf : ∀ x ∈ integerBox N, f x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hσ1 : ∀ j, σ j ≤ 1) (H : Fin m → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ H j * ‖v‖)
    (hsmall : ∀ j, H j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1 / 8)
    (hpoly : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    {tagCount : ℕ} (e : Fin tagCount ≃ Σ j, J j) :
    let χ := majorPhasePlateauKernel tagCount
    let coords := fullTaggedBufferedCoordinates e poly (fun j => (P.centerLift j).val)
    let returned := patch.ofTaggedWeightedShearOrbit e out.ambient
    let score : integerBox N → ℝ := fun v =>
      bufferedScalarScore χ (fun x : integerBox N => coords x.val)
        (fun x lifts => returned.value
          (Sum.elim (fun i => (x.val i : ℝ)) (fun i => (lifts i : ℝ))))
        (fun x : integerBox N => f x.val) lam v
    let commonBudget := max localBudget (3 * Pnative + 3)
    let Qmodel := max commonBudget (2 * u + 4 * p + max 0 massLog + 20)
    let native := twistedNativeSampleFunctions (1 : X → ℕ) 0 commonBudget
      (fun v : integerBox N => v.val)
      (fun (W : NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp commonBudget) (Real.exp commonBudget)
        ⟨Real.exp commonBudget, Real.exp_nonneg _⟩)
        (v : integerBox N) => W.eval N poly v.val)
    ∃ model : CenteredForecastModel (integerBox N),
      (∀ i, model.models i ∈ native) ∧
      (fun v => (score v : ℂ)) = (∑ i, model.coefficient i • model.models i) + model.residual ∧
      (∑ i, |model.coefficient i|) ≤ Real.exp (Qmodel + 2) ∧
      A.law.mean (fun z => if hz : z ∈ out.retained then
        ‖(out.siteLaw ⟨z, hz⟩).complexMean
          (fun t => model.residual (A.physicalBox hξone hmargin z t))‖ else 0) ≤ Real.exp (-u) ∧
      (∀ f, ‖(FiniteProbabilityWeights.uniformFinset (integerBox N) A.integerBox_nonempty).correlation
        model.residual (data f).target‖ ≤ Real.exp (-u)) ∧
      (model.nterms : ℝ) ≤ Real.exp (2 * Qmodel + 2 * u + 4 * p + 34) ∧
      ∀ z : out.retained, outputScore ≤ (out.siteLaw z).mean
        (fun site => score (A.physicalBox hξone hmargin z.val site)) := by
  classical
  intro χ coords returned score commonBudget Qmodel native
  have hinput (v : integerBox N) : ‖(score v : ℂ)‖ ≤ Real.exp p :=
    norm_bufferedWeightedPatchScore_le_exp returned χ (fun x : integerBox N => coords x.val)
      (fun x : integerBox N => fun i => (x.val i : ℝ)) (fun x : integerBox N => f x.val)
      lam hp (fun x => hf x.val x.property) hlam v
  obtain ⟨model, hmodels, heq, hcoeff, hlocal, hforecast, hterms⟩ :=
    out.exists_fixedCenter_retained_forecast_model hξone hmargin hu hp hbudget hNative
      hSliceLog hC hCp hCap hAccuracy hPrecision hdirect hexcess
      hSlice hcost htest hshort data (fun v => (score v : ℂ)) hinput
  refine ⟨model, hmodels, heq, hcoeff, hlocal, hforecast, hterms, ?_⟩
  intro z
  exact out.siteLaw_shear_buffered_score patch f lam hσ1 H hH hchart hsmall hpoly e z

end AllocatedExternalCandidateProblem.Conclusion
end Erdos3.VectorPolynomial

end

end OAI
end

