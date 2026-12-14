import Conjectures.Erdos.ProgressionsPort.G0141
import Conjectures.Erdos.ProgressionsPort.G0167

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.AllocatedExternalLocalGoodForecastPath
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance continuousSampleCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem forecastContinuous_modular_norm_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    {Domain : Type*} (density : Domain → ℝ) (H : ℝ)
    (hDensity : ∀ y, ‖density y‖ ≤ H)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
    (outPoint : Out → ZMod N)
    (y : Domain) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
      (forecastInactiveFixedOutput B U b S selected coeff x)
      (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
      (fun a _ => z a) outPoint : ℂ)‖ ≤ H * Real.exp Ig * (1 + Cdecay) := by
  intro law coeff Ig
  have hCdecay : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay :=
    allocatedCongruenceForecastRankConstant_dimension (allocatedShortAxis U b S.value) hm Dmod hDmod
  have hdecay (v : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product (allocatedShortAxis U b S.value)
      noise rdeck projection spatial kernel block hm Pr Aexp epres hPr Cmod
      (Nat.cast_nonneg _) Rbad hbad base origin (fun k => (v k.1 k.2 : ℤ)) χ
  have hvolume : 0 ≤ ∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hc := allocatedOriginalSampleInactiveCoefficients_supported B selected U b hR hσ S sample hs
  have hgrid := forecastInactive_fixed_grid_mass_exp_bound B U b S hR hσ selected hselected
    hD hPcap hpcap hPcapp hR1 hsmall coeff hc L hL hprimitiveCap hB hRinv hslots x z
  have hrational := rationalInactiveForecast_cap law (fun _ => pRat)
    (forecastInactiveFixedOutput B U b S selected coeff x)
    (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
    N hvolume hCdecay hPdecay hdecay (fun a _ => z a) outPoint
  have hrat0 := rationalInactiveForecast_nonneg law (fun _ => pRat)
    (forecastInactiveFixedOutput B U b S selected coeff x)
    (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
    N hvolume (fun a _ => z a) outPoint
  have hrat := hrational.trans
    (mul_le_mul_of_nonneg_right hgrid (add_nonneg zero_le_one hCdecay))
  have hratNorm := hrat
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs (rationalInactiveForecast
    law (fun _ => pRat) (forecastInactiveFixedOutput B U b S selected coeff x)
    (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    (fun a _ => z a) outPoint), abs_of_nonneg hrat0]
  calc
    _ ≤ H * (Real.exp Ig * (1 + Cdecay)) :=
      mul_le_mul (hDensity y) hratNorm hrat0 ((norm_nonneg _).trans (hDensity y))
    _ = _ := (mul_assoc _ _ _).symm

include hm hPr hDmod hbad

theorem forecastContinuous_modular_early_norm_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    {Domain : Type*} (density : Domain → ℝ) (H : ℝ)
    (hDensity : ∀ y, ‖density y‖ ≤ H)
    {Psm Pbad Ppres : ℝ} (hPscale : 0 ≤ Pscale)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hPres : ((∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hHcap : H ≤ Real.exp Psm)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
    (outPoint : Out → ZMod N)
    (y : Domain) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
      (forecastInactiveFixedOutput B U b S selected coeff x)
      (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
      (fun a _ => z a) outPoint : ℂ)‖ ≤ Real.exp (Psm + Pin + Pdec + 1) := by
  intro law coeff Pin Pdec
  have hactual := forecastContinuous_modular_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots density H hDensity x z outPoint y
  have hcount : (Fintype.card A : ℝ) ≤ D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected hselected)).trans
      (allocatedIntegerAxes_card_le B (fun _ => (Finset.univ : Finset (Finset Empty))) hD)
  exact hactual.trans (forecastActualCap_early_exp_bound m Dmod (Fintype.card A)
    Rbad (∏ q : Pr, q.val ^ epres q.val) hD.nonneg hpcap hPscale hcount
    hHcap hPbad hPpres hRbad hPres)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance physicalTargetCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem allocatedDensityPhysicalForecast_norm_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ)) → ℝ)
    (H : ℝ)
    (hDensity : ∀ y, ‖density y‖ ≤ H)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (physicalN : X → ℕ) (τ : ℝ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ) :
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    ‖forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
      (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    base physicalN τ o hb bW physicalPoly hphysical u‖ ≤ H * Real.exp Ig * (1 + Cdecay) := by
  intro Ig
  have hH : 0 ≤ H := (norm_nonneg (density 0)).trans (hDensity 0)
  have hdecay : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply forecastDensityPhysicalTarget_norm_le
    (Ω := Vact → ZMod N) (M := H * Real.exp Ig * (1 + Cdecay))
    (B := B) (U := U) (basis := b) (S := S) (density := density)
    (selected := selected) (sample := sample) (x := x)
    (active := fun _ => pRat)
    (Y := fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    («N» := N) (volume := ∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    (base := base) (physicalN := physicalN) (τ := τ) (o := o) (hb := hb) (bW := bW)
    («poly» := physicalPoly) (hpoly := hphysical) (u := u) (by positivity)
  intro z outPoint y
  exact forecastContinuous_modular_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots density H hDensity x z outPoint y

include hm hPr hDmod hbad

theorem allocatedDensityPhysicalForecast_early_norm_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ)) → ℝ)
    (H : ℝ)
    (hDensity : ∀ y, ‖density y‖ ≤ H)
    {Psm Pbad Ppres : ℝ} (hPscale : 0 ≤ Pscale)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hPres : ((∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hHcap : H ≤ Real.exp Psm)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (physicalN : X → ℕ) (τ : ℝ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ) :
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    ‖forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
      (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    base physicalN τ o hb bW physicalPoly hphysical u‖ ≤ Real.exp (Psm + Pin + Pdec + 1) := by
  intro Pin Pdec
  apply forecastDensityPhysicalTarget_norm_le
    (Ω := Vact → ZMod N) (M := Real.exp (Psm + Pin + Pdec + 1))
    (B := B) (U := U) (basis := b) (S := S) (density := density)
    (selected := selected) (sample := sample) (x := x)
    (active := fun _ => pRat)
    (Y := fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    («N» := N) (volume := ∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    (base := base) (physicalN := physicalN) (τ := τ) (o := o) (hb := hb) (bW := bW)
    («poly» := physicalPoly) (hpoly := hphysical) (u := u) (by positivity)
  intro z outPoint y
  exact forecastContinuous_modular_early_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots density H hDensity hPscale hPbad hPpres hRbad hPres hHcap x z outPoint y

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*} [Fintype A]

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  (allocatedShortAxis (I := I) U b S.value) noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value) base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance fixedSpatialScaledForecastCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem fixedSpatialKernel_scaled_forecast_early_norm_le
    (selected : A → Σ j : Fin m, Fin (n j))
    (hselected : Function.Injective selected)
    [∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]
    {D Pcap pcap Pscale : ℝ}
    (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)
    (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap) (hPcapp : Pcap ≤ Real.exp pcap)
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))
    (L : ℝ≥0) (hL : LipschitzWith L Real.smoothTransition)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))
    (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)
    (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)
    {Pbad Ppres : ℝ} (hPscale : 0 ≤ Pscale)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hPres : ((∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (physicalN : X → ℕ) (τ : ℝ)
    {Tsp : Type*} [Fintype Tsp]
    (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
    (hdet0 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) false).det ≠ 0)
    (hdet1 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) true).det ≠ 0)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice P Pκ : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hP : 1 ≤ P) (hδinv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    (hjac : inverseJacobian (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) true hdet1) ≤ Real.exp P)
    (hinverse : ‖(fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) false hdet0).symm.toContinuousLinearMap‖ ≤
      Real.exp P)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκcap : κ ≤ Real.exp Pκ)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (physicalPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hphysical : ∀ j v, coefficients (physicalPoly j) v ∈ U j) (u : X → ℤ) :
    let normalizedNoise := fun k : Option G × X =>
      (noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k
    let density := fixedSpatialKernelOriginalForecastDensity B U b S
      spatialEquiv Wsp Lsp normalizedNoise hdet0 hdet1 hBactive lower width sample
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    ‖(κ : ℂ) * forecastDensityPhysicalTarget B U b S density selected sample x (fun _ => pRat)
      (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    base physicalN τ o hb bW physicalPoly hphysical u‖ ≤ Real.exp (Pκ + forecastOriginalSmoothBudget m P + Pin + Pdec + 1) := by
  intro normalizedNoise density Pin Pdec
  let A₀ := fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp normalizedNoise false hdet0
  let A₁ := fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp normalizedNoise true hdet1
  let cap := fixedSpatialOriginalForecastCap B A₁ hδslice
  have hG := fixedSpatialKernelOriginalForecastDensity_bounds B U b hR hσ S
    spatialEquiv Wsp Lsp normalizedNoise hdet0 hdet1 hBactive lower width
    hδslice hwidth hlower sample hs
  have hDensity : ∀ y, ‖density y‖ ≤ (cap : ℝ) := by
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hG.1 y).1]
    exact (hG.1 y).2
  have hcap := (fixedSpatialOriginalForecast_uniform_budget B A₀ A₁
    hP hδslice hδinv hX haxes hblocks hjac hinverse).1
  have hHcap : (cap : ℝ) ≤ Real.exp (forecastOriginalSmoothBudget m P) := by
    exact (le_add_of_nonneg_right zero_le_one).trans hcap
  have htarget := allocatedDensityPhysicalForecast_early_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots density (cap : ℝ) hDensity
    hPscale hPbad hPpres hRbad hPres hHcap x physicalN τ o bW hb physicalPoly hphysical u
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ]
  calc
    _ ≤ Real.exp Pκ * Real.exp (forecastOriginalSmoothBudget m P + Pin + Pdec + 1) :=
      mul_le_mul hκcap htarget (norm_nonneg _) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

theorem actualForecastPrimeNeZero (Pr : Finset ℕ) (hPr : ∀ p ∈ Pr, p.Prime) :
    ∀ p : Pr, NeZero p.val :=
  fun p => ⟨(hPr p.val p.property).ne_zero⟩

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

structure ActualFixedSpatialForecastPath where
  base : X → ℤ
  noise : Option (LayerSamplerVariables G I n B) × X → ℤ
  sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
  hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
    (allocatedLayerWidths B U b S j)
    (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j)
  read : AllocatedActualCoefficientIndex G X I Eout n B → ℤ
  readNoise : allocatedReadNoise read = noise
  readProjection : ∀ (j : Fin m) (i : Fin (n j))
    (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
    allocatedReadProjection read ⟨j, Sum.inr i⟩ e = (sample j).2 i e
  center : ∀ j, U j
  commonTuple : G → IntegerScalarCubeBox Empty S.value
  primes : Finset ℕ
  prime : ∀ p ∈ primes, p.Prime
  exponent : ℕ → ℕ
  prescribed : ℕ → ℕ
  origin : ∀ p : primes, LayerSamplerLongVariables
    (allocatedShortAxis (I := I) U b S.value) G B → ZMod (p.val ^ exponent p.val)
  Rbad : ℕ
  hbad : letI := actualForecastPrimeNeZero primes prime
    (∏ p : primes, p.val ^ allocatedCongruenceBadDepth
      (allocatedShortAxis (I := I) U b S.value) noise (allocatedReadDeck read)
      (fun j a => allocatedReadProjection read ⟨j, a.val⟩)
      spatial kernel block primes exponent (modularForecastRankConstant m Dmod : ℝ)
      p.val) ≤ Rbad
  RbadBound : (Rbad : ℝ) ≤ Real.exp Pbad
  presBound : ((∏ p : primes, p.val ^ prescribed p.val : ℕ) : ℝ) ≤ Real.exp Ppres
  lower : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ
  width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ
  hwidth : ∀ a p, δslice ≤ width a p
  hlower : ∀ a p, 0 ≤ lower a p
  hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1
  detFalse : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp
    (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
      trimmedSpatialWidths Wsp τ physicalN k) false).det ≠ 0
  detTrue : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp
    (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
      trimmedSpatialWidths Wsp τ physicalN k) true).det ≠ 0
  hjac : inverseJacobian (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
    (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
      trimmedSpatialWidths Wsp τ physicalN k) true detTrue) ≤ Real.exp P
  hinverse : ‖(fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
    (fun k : Option G × X => (noise (Option.map Sum.inl k.1, k.2) : ℝ) /
      trimmedSpatialWidths Wsp τ physicalN k) false detFalse).symm.toContinuousLinearMap‖ ≤
    Real.exp P

namespace ActualFixedSpatialForecastPath

variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def normalizedNoise (k : Option G × X) : ℝ :=
  (path.noise (Option.map Sum.inl k.1, k.2) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k

omit [Fintype Tsp] in

theorem primeNeZero : ∀ p : path.primes, NeZero p.val :=
  actualForecastPrimeNeZero path.primes path.prime

end ActualFixedSpatialForecastPath

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial.ActualFixedSpatialForecastPath

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type}
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres P' Pbad' Ppres' : ℝ}
variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
variable (hP : P ≤ P') (hPbad : Pbad ≤ Pbad') (hPpres : Ppres ≤ Ppres')

def enlargeBudgets : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
    Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P' Pbad' Ppres' :=
  { path with
    RbadBound := path.RbadBound.trans (Real.exp_le_exp.mpr hPbad)
    presBound := path.presBound.trans (Real.exp_le_exp.mpr hPpres)
    hjac := path.hjac.trans (Real.exp_le_exp.mpr hP)
    hinverse := path.hinverse.trans (Real.exp_le_exp.mpr hP) }

@[simp] theorem enlargeBudgets_center :
    (path.enlargeBudgets hP hPbad hPpres).center = path.center := rfl

@[simp] theorem enlargeBudgets_base :
    (path.enlargeBudgets hP hPbad hPpres).base = path.base := rfl

@[simp] theorem enlargeBudgets_noise :
    (path.enlargeBudgets hP hPbad hPpres).noise = path.noise := rfl

@[simp] theorem enlargeBudgets_sample :
    (path.enlargeBudgets hP hPbad hPpres).sample = path.sample := rfl

@[simp] theorem enlargeBudgets_read :
    (path.enlargeBudgets hP hPbad hPpres).read = path.read := rfl

@[simp] theorem enlargeBudgets_commonTuple :
    (path.enlargeBudgets hP hPbad hPpres).commonTuple = path.commonTuple := rfl

@[simp] theorem enlargeBudgets_primes :
    (path.enlargeBudgets hP hPbad hPpres).primes = path.primes := rfl

@[simp] theorem enlargeBudgets_exponent :
    (path.enlargeBudgets hP hPbad hPpres).exponent = path.exponent := rfl

@[simp] theorem enlargeBudgets_prescribed :
    (path.enlargeBudgets hP hPbad hPpres).prescribed = path.prescribed := rfl

@[simp] theorem enlargeBudgets_origin :
    (path.enlargeBudgets hP hPbad hPpres).origin = path.origin := rfl

@[simp] theorem enlargeBudgets_Rbad :
    (path.enlargeBudgets hP hPbad hPpres).Rbad = path.Rbad := rfl

@[simp] theorem enlargeBudgets_lower :
    (path.enlargeBudgets hP hPbad hPpres).lower = path.lower := rfl

@[simp] theorem enlargeBudgets_width :
    (path.enlargeBudgets hP hPbad hPpres).width = path.width := rfl

@[simp] theorem enlargeBudgets_normalizedNoise :
    (path.enlargeBudgets hP hPbad hPpres).normalizedNoise = path.normalizedNoise := rfl

end Erdos3.VectorPolynomial.ActualFixedSpatialForecastPath

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {X : Type} [Fintype X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type}
variable (Dmod : ℕ) (selected : A → Σ j : Fin m, Fin (n j))
variable (τ δslice : ℝ)

structure ActualFixedSpatialForecastSetup where
  hm : 0 < m
  hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod
  hselected : Function.Injective selected
  selectedNonempty : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)
  D : ℝ
  P : ℝ
  Pcap : ℝ
  pcap : ℝ
  Pscale : ℝ
  Pbad : ℝ
  Ppres : ℝ
  Pτ : ℝ
  PK : ℝ
  PF : ℝ
  Pκ : ℝ
  κ : ℝ
  hD : AllocatedComparisonDimensions (G := G) B Empty
    (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D
  hP : 1 ≤ P
  hDP : D ≤ P
  haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D
  hdim : ((∑ j, Fintype.card (J j) : ℕ) : ℝ) ≤ D
  hX : (Fintype.card X : ℝ) ≤ P
  hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P
  hPcap : 1 ≤ Pcap
  hpcap : 0 ≤ pcap
  hPcapp : Pcap ≤ Real.exp pcap
  hPscale : 0 ≤ Pscale
  hPbad : 0 ≤ Pbad
  hPpres : 0 ≤ Ppres
  hPτ : 0 ≤ Pτ
  hPK : 0 ≤ PK
  hPF : 0 ≤ PF
  hPκ : 0 ≤ Pκ
  hκ : 0 ≤ κ
  hκcap : κ ≤ Real.exp Pκ
  hτ : 0 < τ
  hτinv : τ⁻¹ ≤ Real.exp Pτ
  hδslice : 0 < δslice
  hδsliceInv : δslice⁻¹ ≤ Real.exp P
  hR1 : ∀ a, R (selected a).1 ≤ 1
  hσ1 : ∀ a, σ (selected a).1 ≤ 1
  hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
    S.value ^ ((selected a).1.val + 1)
  L : ℝ≥0
  hL : LipschitzWith L Real.smoothTransition
  hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap
  hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
    Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)
  hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale
  hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
    (selected a).1 (selected a).2).card : ℝ) ≤ Pscale
  hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    4 ≤ Fintype.card (B a.val)
  forward : Fin m → ℝ≥0
  hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖
  hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF
  K : ℝ≥0
  hK : ∀ j, (R j)⁻¹ ≤ K
  hKBound : (K : ℝ) ≤ Real.exp PK
  radius : ℝ≥0
  hr3 : (3 : ℝ) ≤ radius
  hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
    (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ radius
  inverse : Fin m → ℝ
  hinverse : ∀ j, 0 ≤ inverse j
  hchart : ∀ j w, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖
  hbudget : ∀ j, inverse j * (((Fintype.card (I j) : ℝ) + 1) *
    (2 * (radius : ℝ) * R j)) ≤ 1 / 4
  hexhaustive : ∀ a, allocatedShortAxis (I := I) U b S.value a → ∃ i,
    (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a

namespace ActualFixedSpatialForecastSetup
variable {B U b S Dmod selected τ δslice}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)

noncomputable def logs (E : ℝ) : ActualFixedSpatialForecastLogs :=
  actualFixedSpatialForecastLogs m Dmod (Dmod + 1) s.P s.D s.pcap s.Pscale s.Pbad s.Ppres
    (E + s.Pκ) s.Pτ s.PK s.PF

theorem logs_nonneg [DecidableEq X] [Fintype A] {E : ℝ} (hE : 0 ≤ E) :
    (s.logs E).Nonnegative :=
  actualFixedSpatialForecastLogs_nonneg m Dmod (Dmod + 1) s.hP s.hD.nonneg s.hpcap
    s.hPscale s.hPbad s.hPpres (add_nonneg hE s.hPκ) s.hPτ s.hPK s.hPF

end ActualFixedSpatialForecastSetup
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def physicalPolynomial
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) :
    ∀ j, VectorPolynomial X ℝ (J j → ℝ) :=
  fun j => subtractConstant (path.center j).val (originalpoly j)

omit [Fintype Tsp] in

theorem physicalPolynomial_mem
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) :
    ∀ j d, coefficients (path.physicalPolynomial originalpoly j) d ∈ U j :=
  fun j => coefficients_subtractConstant_mem (U j) (path.center j) (originalpoly j) (hmem j)

variable {A : Type} [Fintype A]

noncomputable def target
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ)
    (u : integerBox physicalN) : ℂ := by
  letI := path.primeNeZero
  let N := ∏ p : path.primes, p.val ^ path.exponent p.val
  letI : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  let density := fixedSpatialKernelOriginalForecastDensity B U b S
    spatialEquiv Wsp Lsp path.normalizedNoise path.detFalse path.detTrue
    hBactive path.lower path.width path.sample
  let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
    path.base path.noise (allocatedReadDeck path.read)
    (fun j a => allocatedReadProjection path.read ⟨j, a.val⟩)
  let pRat := crtPolynomialInputLaw (fun p : path.primes => p.val)
    (fun p : path.primes => path.exponent p.val) (fun p : path.primes => path.prescribed p.val)
    (primePower_crt_coprime (fun p : path.primes => p.val)
      (fun p : path.primes => path.exponent p.val)
      (fun p => path.prime p.val p.property) Subtype.val_injective) path.origin
  exact (κ : ℂ) * forecastDensityPhysicalTarget B U b S density selected path.sample
    path.commonTuple (fun _ => pRat)
    (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    path.base physicalN τ o hb bW (path.physicalPolynomial originalpoly)
    (path.physicalPolynomial_mem originalpoly hmem) u.val

end ActualFixedSpatialForecastPath

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

section CenteredRead
variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X]
variable {I E : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]

theorem allocatedCenteredFramedRead_bad_depth_eq
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (primes : Finset ℕ) [∀ p : primes, NeZero p.val] (depth : ℕ → ℕ) (C : ℝ)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hf : allocatedReadNoise f = fun k => jointIntegerFrame (base, noise) k.1 k.2) (p : ℕ) :
    largestTestedBadDepth depth (allocatedActualPrimeBad inactive spatial kernel block primes C) p
      (allocatedReplaceReadNoise B noise f) =
    largestTestedBadDepth depth (allocatedActualPrimeBad inactive spatial kernel block primes C) p f := by
  have hframe : allocatedReadNoise f = integerBaseTranslation base + noise := by
    rw [hf]
    funext k
    rcases k with ⟨k,x⟩
    cases k <;> simp [jointIntegerFrame, integerBaseTranslation, baseArrayJoin]
  have hdepth (p : ℕ) : largestTestedBadDepth depth
      (allocatedActualPrimeBad inactive spatial kernel block primes C) p
        (allocatedReplaceReadNoise B noise f) =
      largestTestedBadDepth depth
        (allocatedActualPrimeBad inactive spatial kernel block primes C) p f := by
    unfold largestTestedBadDepth
    apply congrArg (fun t : Finset ℕ => t.sup id)
    apply Finset.filter_congr
    intro d _
    exact (allocatedReplaceReadNoise_primeBad B base noise f hframe
      inactive spatial kernel block primes C p d).to_iff
  exact hdepth p

theorem allocatedCenteredFramedRead_bad_product_eq
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (primes : Finset ℕ) [∀ p : primes, NeZero p.val] (depth : ℕ → ℕ) (C : ℝ)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hf : allocatedReadNoise f = fun k => jointIntegerFrame (base, noise) k.1 k.2) :
    (∏ p : primes, p.val ^ allocatedCongruenceBadDepth inactive noise
      (allocatedReadDeck (allocatedReplaceReadNoise B noise f))
      (fun j a => allocatedReadProjection (allocatedReplaceReadNoise B noise f) ⟨j,a.val⟩)
      spatial kernel block primes depth C p.val) =
    ∏ p ∈ primes, p ^ largestTestedBadDepth depth
      (allocatedActualPrimeBad inactive spatial kernel block primes C) p f := by
  have hdepth := allocatedCenteredFramedRead_bad_depth_eq B inactive spatial kernel block
    primes depth C base noise f hf
  calc
    _ = ∏ p : primes, p.val ^ largestTestedBadDepth depth
        (allocatedActualPrimeBad inactive spatial kernel block primes C) p.val f := by
      apply Finset.prod_congr rfl
      intro p _
      apply congrArg (fun d : ℕ => p.val ^ d)
      exact (allocatedActualPrimeBad_depth (B := B) (G := G) (X := X) (E := E)
        inactive spatial kernel block primes C depth p.val
        (allocatedReplaceReadNoise B noise f)).symm.trans (hdepth p.val)
    _ = _ := Finset.prod_coe_sort primes (fun p => p ^ largestTestedBadDepth depth
      (allocatedActualPrimeBad inactive spatial kernel block primes C) p f)
end CenteredRead

section Path
variable {m : ℕ} {G : Type} [Fintype G]
variable {I J Eout : Fin m → Type} [∀ j, Fintype (I j)]
variable [∀ j, Fintype (J j)] [∀ j, Fintype (Eout j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j ex, coefficients (poly j) ex ∈ U j)
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
variable [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
local notation "inactive" => allocatedShortAxis (I := I) U b S.value

noncomputable def preparedCenteredActualForecastPath
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin Lrank ↪ B ⟨j,a.val⟩)
    {Tsp : Type} [Fintype Tsp] (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp))
    (Wsp Lsp : ℝ) (physicalN : X → ℕ) (τ δslice Pdim Pdet Pbad Ppres : ℝ)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (center : ∀ j, U j)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (f : AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      center base noise sample f)
    (commonTuple : G → IntegerScalarCubeBox Empty S.value)
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime)
    (exponent prescribed : ℕ → ℕ)
    (origin : ∀ p : primes, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ exponent p.val))
    (Rbad : ℕ)
    (hgood : letI := actualForecastPrimeNeZero primes hprime
      (∏ p ∈ primes, p ^ largestTestedBadDepth exponent
        (allocatedActualPrimeBad inactive spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p f) ≤ Rbad)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ p : primes, p.val ^ prescribed p.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    {H κ0 κ1 : ℝ} (hH : H ∈ Set.Icc 0 1) (hκ0 : 0 < κ0) (hκ1 : 0 < κ1)
    (hi0 : κ0⁻¹ ≤ Real.exp Pdet) (hi1 : κ1⁻¹ ≤ Real.exp Pdet)
    (hentry : ∀ i j, |fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1,k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) false i j| ≤ H)
    (hdet0 : κ0 ≤ |(fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1,k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) false).det|)
    (hdet1 : κ1 ≤ |(fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fun k : Option G × X => (noise (Option.map Sum.inl k.1,k.2) : ℝ) /
        trimmedSpatialWidths Wsp τ physicalN k) true).det|) :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ Dmod spatial kernel block
      spatialEquiv Wsp Lsp physicalN τ δslice (Pdet + Pdim ^ 2 + Pdim) Pbad Ppres := by
  letI := actualForecastPrimeNeZero primes hprime
  let z : Option G × X → ℝ := fun k =>
    (noise (Option.map Sum.inl k.1,k.2) : ℝ) / trimmedSpatialWidths Wsp τ physicalN k
  have h0 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp z false).det ≠ 0 :=
    abs_pos.mp (hκ0.trans_le hdet0)
  have h1 : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp z true).det ≠ 0 :=
    abs_pos.mp (hκ1.trans_le hdet1)
  have hinverses :
      inverseJacobian (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp z true h1) ≤
        Real.exp (Pdet + Pdim ^ 2 + Pdim) ∧
      ‖(fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp z false h0).symm.toContinuousLinearMap‖ ≤
        Real.exp (Pdet + Pdim ^ 2 + Pdim) := by
    obtain ⟨_, _, h⟩ := preparedCenteredForecast_cramer_bounds
      spatialEquiv Wsp Lsp z hPdim hX hH hκ0 hκ1 hi0 hi1 hentry hdet0 hdet1
    exact h
  refine {
    base := base
    noise := noise
    sample := sample
    hs := fun j => (hrecovered.2.2.1 j).2
    read := allocatedReplaceReadNoise B noise f
    readNoise := rfl
    readProjection := hrecovered.2.2.2.2
    center := center
    commonTuple := commonTuple
    primes := primes
    prime := hprime
    exponent := exponent
    prescribed := prescribed
    origin := origin
    Rbad := Rbad
    hbad := ?_
    RbadBound := hRbad
    presBound := hpres
    lower := lower
    width := width
    hwidth := hwidth
    hlower := hlower
    hcontained := hcontained
    detFalse := h0
    detTrue := h1
    hjac := hinverses.1
    hinverse := hinverses.2 }
  exact (allocatedCenteredFramedRead_bad_product_eq B inactive spatial kernel block
    primes exponent (modularForecastRankConstant m Dmod : ℝ) base noise f hrecovered.1).le.trans hgood

noncomputable def preparedCenteredSupportedActualForecastPath
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (physicalN : X → ℕ) (τ ξ δslice Pdim Pdet Pbad Ppres : ℝ)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (center : ∀ j, U j)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (f : AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      center base noise sample f)
    (commonTuple : G → IntegerScalarCubeBox Empty S.value)
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime)
    (exponent prescribed : ℕ → ℕ)
    (origin : ∀ p : primes, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ exponent p.val))
    (Rbad : ℕ)
    (hgood : letI := actualForecastPrimeNeZero primes hprime
      (∏ p ∈ primes, p ^ largestTestedBadDepth exponent
        (allocatedActualPrimeBad inactive spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p f) ≤ Rbad)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hpres : ((∏ p : primes, p.val ^ prescribed p.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < physicalN x)
    (hnoise : noise ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0))
        τ ξ physicalN) 1)
    {κ : ℝ} (hκ : 0 < κ) (hκinv : κ⁻¹ ≤ Real.exp Pdet)
    (hdet : ∀ t : Fin 2, κ ≤ |Matrix.det (fun i j : X =>
      spatialMatrixNormalizedEntries e
        (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0))
          τ ξ physicalN) noise (t,j,i))|) :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value physicalN τ δslice
      (Pdim * (Pdim + 1) + Pdet + Pdim ^ 2 + Pdim) Pbad Ppres := by
  let W : ℝ := allocatedPhysicalRootBudget B U b S (fun _ => 0)
  let scale : ℝ := (S.value : ℝ) / (1 + W)
  have hW : 0 ≤ W := allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hscale : 0 < scale := div_pos hS (by positivity)
  have hinv : scale⁻¹ ≤ Real.exp (Pdim + 1) := by
    rw [show scale⁻¹ = (1 + W) / S.value by simp [scale]]
    exact (allocatedPhysicalRootBudget_zero_ratio B U b S hPdim hvars).trans
      (allocatedPrimitiveRootRatio_bounds hPdim).2.2
  have hscaled := preparedCenteredForecast_scaled_det_reciprocal
    (Fintype.card X) hscale hκ (by linarith only [hPdim]) hX hinv hκinv
  apply preparedCenteredActualForecastPath B U b S hR hσ hb o poly hm Dmod spatial kernel block
    (spatialTwoBlockEquiv e) W S.value physicalN τ δslice Pdim
    (Pdim * (Pdim + 1) + Pdet) Pbad Ppres base noise center sample f hrecovered
    commonTuple primes hprime exponent prescribed origin Rbad hgood hRbad hpres
    lower width hwidth hlower hcontained hPdim hX (H := 1)
    (κ0 := scale ^ Fintype.card X * κ) (κ1 := scale ^ Fintype.card X * κ)
    ⟨zero_le_one, le_rfl⟩ hscaled.1 hscaled.1 hscaled.2 hscaled.2
  · intro i j
    have hcard : (1 : ℝ) ≤ Fintype.card (LayerSamplerVariables G I n B) := by
      have hc : 0 < Fintype.card (LayerSamplerVariables G I n B) :=
        Fintype.card_pos_iff.mpr ⟨Sum.inl (e (0,i))⟩
      exact_mod_cast hc
    have hSle : (S.value : ℝ) ≤ W := by
      dsimp [W]
      rw [allocatedPhysicalRootBudget_zero]
      exact (one_mul (S.value : ℝ)).symm.le.trans
        (mul_le_mul_of_nonneg_right hcard hS.le)
    have hscale1 : scale ≤ 1 :=
      (div_le_one (show 0 < 1 + W by positivity)).mpr (by linarith only [hSle])
    exact preparedCenteredForecast_spatialBlock_entry_le_one e physicalN noise hnoise
      hW hτ hξ hN ⟨hscale.le,hscale1⟩ false i j
  · rw [preparedCenteredForecast_spatialBlock_abs_det e W S.value τ ξ physicalN
      noise false hscale.le]
    exact mul_le_mul_of_nonneg_left (hdet 0) (pow_nonneg hscale.le _)
  · rw [preparedCenteredForecast_spatialBlock_abs_det e W S.value τ ξ physicalN
      noise true hscale.le]
    exact mul_le_mul_of_nonneg_left (hdet 1) (pow_nonneg hscale.le _)

noncomputable def preparedCenteredGoodActualForecastPath
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (physicalN : X → ℕ) (τ ξ δslice Pdim Pdet Ppres gainLog Qstride : ℝ)
    (base : X → ℤ) (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (center : ∀ j, U j)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (f : AllocatedActualCoefficientIndex G X I Eout n B → ℤ)
    (hrecovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
      center base noise sample f)
    (commonTuple : G → IntegerScalarCubeBox Empty S.value)
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime)
    (exponent prescribed : ℕ → ℕ)
    (origin : ∀ p : primes, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ exponent p.val))
    (stride : X → ℕ)
    (hgood : letI := actualForecastPrimeNeZero primes hprime
      (∏ p ∈ primes, p ^ largestTestedBadDepth exponent
        (allocatedActualPrimeBad inactive spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p f) ≤ ((∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
      quantitativeBadPrimeRadius (gainLog + 8))))
    (hpres : ((∏ p : primes, p.val ^ prescribed p.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hcontained : ∀ a p, |lower a p| + |width a p| ≤ 1)
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hτ : 0 < τ) (hξ : 0 < ξ) (hN : ∀ x, 0 < physicalN x)
    (hnoise : noise ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0))
        τ ξ physicalN) 1)
    (hnX : 0 < Fintype.card X)
    (hgainLog : 0 ≤ gainLog) (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hκinv : (spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog))⁻¹ ≤
      Real.exp Pdet)
    (hdet : ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2 < |Matrix.det (fun i j : X =>
      spatialMatrixNormalizedEntries e
        (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0))
          τ ξ physicalN) noise (t,j,i))|) :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value physicalN τ δslice
      (Pdim * (Pdim + 1) + (Pdet + 2) + Pdim ^ 2 + Pdim)
      (2 * Fintype.card X * Qstride +
        (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11) Ppres := by
  have hκ : 0 < spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) :=
    spatialMatrixBlockThreshold_pos hnX (jointSpatialError_pos gainLog)
  have hinv : (spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2)⁻¹ ≤
      Real.exp (Pdet + 2) := by
    rw [inv_div]
    calc
      _ = (spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog))⁻¹ * 2 := by ring
      _ ≤ Real.exp Pdet * Real.exp 2 :=
        mul_le_mul hκinv (by linarith [Real.add_one_le_exp (2 : ℝ)]) (by norm_num)
          (Real.exp_nonneg _)
      _ = _ := (Real.exp_add _ _).symm
  exact preparedCenteredSupportedActualForecastPath B U b S hR hσ hb o poly hm Dmod
    spatial kernel block e physicalN τ ξ δslice Pdim (Pdet + 2)
    (2 * Fintype.card X * Qstride +
      (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11)
    Ppres base noise center sample f hrecovered commonTuple primes hprime exponent prescribed origin
    ((∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
      quantitativeBadPrimeRadius (gainLog + 8))) hgood
    (preparedCenteredForecast_badRadius_bound m stride hgainLog hstride)
    hpres lower width hwidth hlower hcontained hPdim hX hvars hτ hξ hN hnoise
    (half_pos hκ) hinv (fun t => (hdet t).le)
end Path
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type} [Fintype G] [Fintype X] [DecidableEq X]
    {I E J : Fin m → Type} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j))}
    {o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j))}
    {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
    {N : X → ℕ} {poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)}
    {hm : ∀ j ex, coefficients (poly j) ex ∈ U j}
    {τ ξ : ℝ} {stride : X → ℕ}
    {cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride)}
    {center : CoefficientTorus (K := LayerSamplerVariables G I n B) U}
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (Dmod : ℕ) {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (e : Fin 2 × X ↪ G) (Pdim gainLog Qstride : ℝ)
    (primes : Finset ℕ) (hprime : ∀ p ∈ primes, p.Prime) (depth : ℕ → ℕ)
    (hgood : letI := actualForecastPrimeNeZero primes hprime
      (∏ p ∈ primes, p ^ largestTestedBadDepth depth
        (allocatedActualPrimeBad (allocatedShortAxis (I := I) U b S.value)
          spatial kernel block primes (modularForecastRankConstant m Dmod : ℝ)) p C.read) ≤
      (∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
        quantitativeBadPrimeRadius (gainLog + 8)))
    (hPdim : 0 ≤ Pdim) (hX : (Fintype.card X : ℝ) ≤ Pdim)
    (hvars : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ Pdim)
    (hnX : 0 < Fintype.card X) (hgainLog : 0 ≤ gainLog) (hgainDim : gainLog ≤ Pdim)
    (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride)
    (hdet : ∀ t : Fin 2,
      spatialMatrixBlockThreshold (Fintype.card X) (jointSpatialError gainLog) / 2 <
        |Matrix.det (fun i j : X => spatialMatrixNormalizedEntries e A.widths C.path.2.val (t,j,i))|)

noncomputable def goodForecastPath :
    ActualFixedSpatialForecastPath (Eout := E) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value N τ 1 (preparedCenteredForecastSpatialLog Pdim)
      (2 * Fintype.card X * Qstride +
        (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11) 0 := by
  let commonTuple : G → IntegerScalarCubeBox Empty S.value :=
    fun _ _ => ⟨0, Finset.mem_Ico.mpr ⟨by omega, by exact_mod_cast S.positive⟩⟩
  have hnoise : C.path.2.val ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1 := by
    simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq]
      using C.path.2.property
  exact preparedCenteredGoodActualForecastPath B U b S hR hσ hb o poly hm
    Dmod spatial kernel block e N τ ξ 1 Pdim
    ((Pdim + preparedCenteredForecastThresholdExponent) ^ preparedCenteredForecastThresholdExponent)
    0 gainLog Qstride C.path.1.val C.path.2.val C.centerLift C.sample C.read C.recovered
    commonTuple primes hprime depth (fun _ => 0) (fun _ _ => 0) stride hgood (by simp)
    (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) hPdim hX hvars A.trim_pos A.narrow_pos A.size_pos
    hnoise hnX hgainLog hstride
    (preparedCenteredForecast_threshold_inverse hPdim hnX hX hgainLog hgainDim)
    (by simpa only [allocatedExternalCandidateWidths, allocatedExternalCandidateRootBudget_eq] using hdet)

theorem goodForecastPath_data :
    let path := C.goodForecastPath Dmod spatial kernel block e Pdim gainLog Qstride
      primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet
    path.center = C.centerLift ∧ path.base = C.path.1.val ∧ path.noise = C.path.2.val ∧
      path.sample = C.sample ∧ path.read = allocatedReplaceReadNoise B C.path.2.val C.read ∧
      path.primes = primes ∧ path.exponent = depth ∧ path.prescribed = (fun _ => 0) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {Selected : Type}
    {selected : Selected → Σ j : Fin m, Fin (n j)} {δslice : ℝ}
    (setup : ActualFixedSpatialForecastSetup (X := X) (Eout := E)
      B U b S Dmod selected τ δslice)
    (hPmodel : preparedCenteredForecastSpatialLog Pdim ≤ setup.P)
    (hPbad : 2 * Fintype.card X * Qstride +
      (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11 ≤ setup.Pbad)

noncomputable def goodForecastPathForSetup :
    ActualFixedSpatialForecastPath (Eout := E) B U b S hR hσ Dmod spatial kernel block
      (spatialTwoBlockEquiv e) (allocatedPhysicalRootBudget B U b S (fun _ => 0))
      S.value N τ 1 setup.P setup.Pbad 0 :=
  (C.goodForecastPath Dmod spatial kernel block e Pdim gainLog Qstride
    primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet).enlargeBudgets
    hPmodel hPbad le_rfl

theorem goodForecastPathForSetup_data :
    let path := C.goodForecastPathForSetup Dmod spatial kernel block e Pdim gainLog Qstride
      primes hprime depth hgood hPdim hX hvars hnX hgainLog hgainDim hstride hdet
      setup hPmodel hPbad
    path.center = C.centerLift ∧ path.base = C.path.1.val ∧ path.noise = C.path.2.val ∧
      path.sample = C.sample ∧ path.read = allocatedReplaceReadNoise B C.path.2.val C.read ∧
      path.primes = primes ∧ path.exponent = depth ∧ path.prescribed = (fun _ => 0) ∧
      path.origin = (fun _ _ => 0) ∧ path.lower = (fun _ _ => 0) ∧ path.width = (fun _ _ => 1) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialSlicedForecastSourceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type}
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)} {τ δslice : ℝ}

namespace ActualFixedSpatialForecastSetup

noncomputable def enlargeP
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)
    {P' : ℝ} (hP : s.P ≤ P') :
    ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice :=
  { s with
    P := P'
    hP := s.hP.trans hP
    hDP := s.hDP.trans hP
    hX := s.hX.trans hP
    hblocks := s.hblocks.trans hP
    hδsliceInv := s.hδsliceInv.trans (Real.exp_le_exp.mpr hP) }

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)
variable {P' : ℝ} (hP : s.P ≤ P')

@[simp] theorem enlargeP_P : (s.enlargeP hP).P = P' := rfl
@[simp] theorem enlargeP_D : (s.enlargeP hP).D = s.D := rfl
@[simp] theorem enlargeP_κ : (s.enlargeP hP).κ = s.κ := rfl
@[simp] theorem enlargeP_Pbad : (s.enlargeP hP).Pbad = s.Pbad := rfl
@[simp] theorem enlargeP_Ppres : (s.enlargeP hP).Ppres = s.Ppres := rfl

noncomputable def withSliceWidth
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)
    {δ' : ℝ} (hδ' : 0 < δ') (hδinv : δ'⁻¹ ≤ Real.exp s.P) :
    ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δ' :=
  { s with
    hδslice := hδ'
    hδsliceInv := hδinv }

variable {δ' : ℝ} (hδ' : 0 < δ') (hδinv : δ'⁻¹ ≤ Real.exp s.P)

@[simp] theorem withSliceWidth_P : (s.withSliceWidth hδ' hδinv).P = s.P := rfl
@[simp] theorem withSliceWidth_κ : (s.withSliceWidth hδ' hδinv).κ = s.κ := rfl
@[simp] theorem withSliceWidth_Pbad : (s.withSliceWidth hδ' hδinv).Pbad = s.Pbad := rfl
@[simp] theorem withSliceWidth_Ppres : (s.withSliceWidth hδ' hδinv).Ppres = s.Ppres := rfl

end ActualFixedSpatialForecastSetup

variable [DecidableEq X]
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type}
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

noncomputable def enlargeP
    (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
    {P' : ℝ} (hP : P ≤ P') :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P' Pbad Ppres :=
  { path with
    hjac := path.hjac.trans (Real.exp_le_exp.mpr hP)
    hinverse := path.hinverse.trans (Real.exp_le_exp.mpr hP) }

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
variable {P' : ℝ} (hP : P ≤ P')

@[simp] theorem enlargeP_base : (path.enlargeP hP).base = path.base := rfl
@[simp] theorem enlargeP_noise : (path.enlargeP hP).noise = path.noise := rfl
@[simp] theorem enlargeP_sample : (path.enlargeP hP).sample = path.sample := rfl
@[simp] theorem enlargeP_read : (path.enlargeP hP).read = path.read := rfl
@[simp] theorem enlargeP_center : (path.enlargeP hP).center = path.center := rfl
@[simp] theorem enlargeP_commonTuple : (path.enlargeP hP).commonTuple = path.commonTuple := rfl
@[simp] theorem enlargeP_primes : (path.enlargeP hP).primes = path.primes := rfl
@[simp] theorem enlargeP_exponent : (path.enlargeP hP).exponent = path.exponent := rfl
@[simp] theorem enlargeP_prescribed : (path.enlargeP hP).prescribed = path.prescribed := rfl
@[simp] theorem enlargeP_origin : (path.enlargeP hP).origin = path.origin := rfl
@[simp] theorem enlargeP_lower : (path.enlargeP hP).lower = path.lower := rfl
@[simp] theorem enlargeP_width : (path.enlargeP hP).width = path.width := rfl

@[simp] theorem target_enlargeP [Fintype A] [Fintype Tsp]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ) :
    (path.enlargeP hP).target selected hBactive o bW hb originalpoly hmem κ =
      path.target selected hBactive o bW hb originalpoly hmem κ := rfl

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

structure ActualFixedSpatialSlicedForecastPath where
  path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
    Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres
  step : ℕ
  step_pos : 0 < step
  kernelLength : G → ℕ
  kernelStart : G → ℤ
  kernelLength_two : ∀ g, 2 ≤ kernelLength g
  kernelInside : ∀ g (t : Fin (kernelLength g)),
    0 ≤ kernelStart g + (step : ℤ) * t.val ∧
      kernelStart g + (step : ℤ) * t.val < S.value
  principalLength : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ
  principalStep : PrincipalTupleIndex B (layerSamplerDegree I n) → ℕ
  principalStart : PrincipalTupleIndex B (layerSamplerDegree I n) → ℤ
  principalLength_pos : ∀ j, 0 < principalLength j
  principalInside : ∀ j (t : Fin (principalLength j)),
    0 ≤ principalStart j + (principalStep j : ℤ) * t.val ∧
      principalStart j + (principalStep j : ℤ) * t.val < allocatedPrincipalSides B U b S j
  principalStep_active : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
    ∀ p : B a.val × Fin (layerSamplerDegree I n a.val), principalStep ⟨a.val,p⟩ = step
  prescribed_eq : ∀ p, path.prescribed p = padicValNat p step
  origin_eq : ∀ (p : path.primes) (v : LayerSamplerLongVariables
      (allocatedShortAxis (I := I) U b S.value) G B),
    path.origin p v = ((Sum.elim kernelStart
      (fun a => principalStart ⟨a.1.val,a.2⟩) v : ℤ) : ZMod (p.val ^ path.exponent p.val))
  lower_eq : ∀ a p, path.lower a p =
    (principalStart ⟨a.val,p⟩ : ℝ) / allocatedPrincipalSides B U b S ⟨a.val,p⟩
  width_eq : ∀ a p, path.width a p =
    (principalStep ⟨a.val,p⟩ : ℝ) * (principalLength ⟨a.val,p⟩ - 1 : ℕ) /
      allocatedPrincipalSides B U b S ⟨a.val,p⟩

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

noncomputable def kernelLower (g : G) : ℝ := (slice.kernelStart g : ℝ) / S.value
noncomputable def kernelWidth (g : G) : ℝ :=
  (slice.step : ℝ) * (slice.kernelLength g - 1 : ℕ) / S.value

omit [Fintype Tsp] in
theorem kernelWidth_pos (g : G) : 0 < slice.kernelWidth g := by
  have hstep : (0 : ℝ) < slice.step := Nat.cast_pos.mpr slice.step_pos
  have hlength : (0 : ℝ) < (slice.kernelLength g - 1 : ℕ) :=
    Nat.cast_pos.mpr (by have := slice.kernelLength_two g; omega)
  exact div_pos (mul_pos hstep hlength) (Nat.cast_pos.mpr S.positive)

omit [Fintype Tsp] in
theorem kernelWidth_ne_zero (g : G) : slice.kernelWidth g ≠ 0 :=
  (slice.kernelWidth_pos g).ne'

noncomputable def principalLaw : FiniteProbabilityWeights
    (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S)) :=
  principalAffineIntervalLaw B (layerSamplerDegree I n) (allocatedPrincipalSides B U b S)
    slice.principalLength slice.principalStep slice.principalStart slice.principalInside
    slice.principalLength_pos

private theorem det_ne_zero_change_decidable {Y : Type} [Fintype Y]
    (d₀ d₁ : DecidableEq Y) (A : Matrix Y Y ℝ) :
    (letI := d₀; A.det ≠ 0) → (letI := d₁; A.det ≠ 0) := by
  cases Subsingleton.elim d₀ d₁
  exact id

noncomputable def density
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) :
    (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ)) → ℝ := by
  have h0 := det_ne_zero_change_decidable (inferInstance : DecidableEq X) (Classical.decEq X)
    (fixedSpatialKernelBlock spatialEquiv Wsp Lsp slice.path.normalizedNoise false) slice.path.detFalse
  have h1 := det_ne_zero_change_decidable (inferInstance : DecidableEq X) (Classical.decEq X)
    (fixedSpatialKernelBlock spatialEquiv Wsp Lsp slice.path.normalizedNoise true) slice.path.detTrue
  exact fixedSpatialKernelSliceOriginalForecastDensity
    (m := m) (G := G) (X := X) (T := Tsp) (I := I) (n := n) (J := J)
    B U b S spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth
    h0 h1 slice.kernelWidth_ne_zero hBactive slice.path.lower slice.path.width slice.path.sample

variable {A : Type} [Fintype A]

noncomputable def target
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ)
    (u : integerBox physicalN) : ℂ := by
  let : ∀ p : slice.path.primes, NeZero p.val := slice.path.primeNeZero
  let N := ∏ p : slice.path.primes, p.val ^ slice.path.exponent p.val
  let : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
  let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
    slice.path.base slice.path.noise (allocatedReadDeck slice.path.read)
    (fun j a => allocatedReadProjection slice.path.read ⟨j,a.val⟩)
  let pRat := crtPolynomialInputLaw (fun p : slice.path.primes => p.val)
    (fun p : slice.path.primes => slice.path.exponent p.val)
    (fun p : slice.path.primes => slice.path.prescribed p.val)
    (primePower_crt_coprime (fun p : slice.path.primes => p.val)
      (fun p : slice.path.primes => slice.path.exponent p.val)
      (fun p => slice.path.prime p.val p.property) Subtype.val_injective) slice.path.origin
  exact (κ : ℂ) * forecastLawDensityPhysicalTarget B U b S slice.principalLaw
    (slice.density hBactive) selected slice.path.sample slice.path.commonTuple (fun _ => pRat)
    (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    slice.path.base physicalN τ o hb bW (slice.path.physicalPolynomial originalpoly)
    (slice.path.physicalPolynomial_mem originalpoly hmem) u.val

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type}
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)} {τ δslice : ℝ}

variable [DecidableEq X]
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {Lrank : ℕ} {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type}
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

noncomputable def weakenSliceWidth
    (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
    {δ' : ℝ} (hδ : δ' ≤ δslice) :
    ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δ' P Pbad Ppres :=
  { path with hwidth := fun a p => hδ.trans (path.hwidth a p) }

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
variable {δ' : ℝ} (hδ : δ' ≤ δslice)

@[simp] theorem weakenSliceWidth_lower : (path.weakenSliceWidth hδ).lower = path.lower := rfl
@[simp] theorem weakenSliceWidth_width : (path.weakenSliceWidth hδ).width = path.width := rfl

@[simp] theorem target_weakenSliceWidth [Fintype A] [Fintype Tsp]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ) :
    (path.weakenSliceWidth hδ).target selected hBactive o bW hb originalpoly hmem κ =
      path.target selected hBactive o bW hb originalpoly hmem κ := rfl

end ActualFixedSpatialForecastPath

namespace ActualFixedSpatialSlicedForecastPath

noncomputable def enlargeP
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
    {P' : ℝ} (hP : P ≤ P') :
    ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P' Pbad Ppres :=
  { slice with path := slice.path.enlargeP hP }

noncomputable def weakenSliceWidth
    (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
    {δ' : ℝ} (hδ : δ' ≤ δslice) :
    ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
      Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δ' P Pbad Ppres :=
  { slice with path := slice.path.weakenSliceWidth hδ }

variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)
variable {P' δ' : ℝ} (hP : P ≤ P') (hδ : δ' ≤ δslice)

@[simp] theorem enlargeP_path : (slice.enlargeP hP).path = slice.path.enlargeP hP := rfl
@[simp] theorem weakenSliceWidth_path :
    (slice.weakenSliceWidth hδ).path = slice.path.weakenSliceWidth hδ := rfl
@[simp] theorem enlargeP_kernelLower : (slice.enlargeP hP).kernelLower = slice.kernelLower := rfl
@[simp] theorem enlargeP_kernelWidth : (slice.enlargeP hP).kernelWidth = slice.kernelWidth := rfl
@[simp] theorem weakenSliceWidth_kernelLower :
    (slice.weakenSliceWidth hδ).kernelLower = slice.kernelLower := rfl
@[simp] theorem weakenSliceWidth_kernelWidth :
    (slice.weakenSliceWidth hδ).kernelWidth = slice.kernelWidth := rfl
@[simp] theorem enlargeP_principalLaw : (slice.enlargeP hP).principalLaw = slice.principalLaw := rfl
@[simp] theorem weakenSliceWidth_principalLaw :
    (slice.weakenSliceWidth hδ).principalLaw = slice.principalLaw := rfl

@[simp] theorem density_enlargeP [Fintype Tsp]
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) :
    (slice.enlargeP hP).density hBactive = slice.density hBactive := rfl

@[simp] theorem density_weakenSliceWidth [Fintype Tsp]
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) :
    (slice.weakenSliceWidth hδ).density hBactive = slice.density hBactive := rfl

@[simp] theorem target_enlargeP [Fintype A] [Fintype Tsp]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ) :
    (slice.enlargeP hP).target selected hBactive o bW hb originalpoly hmem κ =
      slice.target selected hBactive o bW hb originalpoly hmem κ := rfl

@[simp] theorem target_weakenSliceWidth [Fintype A] [Fintype Tsp]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j) (κ : ℝ) :
    (slice.weakenSliceWidth hδ).target selected hBactive o bW hb originalpoly hmem κ =
      slice.target selected hBactive o bW hb originalpoly hmem κ := rfl

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
theorem principalSupport (j : PrincipalTupleIndex B (layerSamplerDegree I n)) :
    integerProgressionSupport (slice.principalStart j) (slice.principalStep j : ℤ)
      (slice.principalLength j) ⊆ Finset.Ico (0 : ℤ) (allocatedPrincipalSides B U b S j : ℤ) :=
  integerProgressionSupport_subset_of_fin _ _ _ _ (slice.principalInside j)

omit [Fintype Tsp] in
theorem principalLaw_eq_contained :
    slice.principalLaw =
      (principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
        slice.principalLength slice.principalLength_pos).fiberLaw
      (containedProgressionTupleMap B (layerSamplerDegree I n)
        (allocatedPrincipalSides B U b S) slice.principalLength slice.principalStep
        slice.principalStart (allocatedPrincipalSides_pos B U b S) slice.principalSupport) := by
  exact principalAffineIntervalLaw_eq_contained B (layerSamplerDegree I n)
    slice.principalLength slice.principalLength_pos (allocatedPrincipalSides B U b S)
    slice.principalStep slice.principalStart (allocatedPrincipalSides_pos B U b S)
    slice.principalInside slice.principalSupport

omit [Fintype Tsp] in
theorem kernel_bounds (g : G) :
    0 ≤ slice.kernelLower g ∧ 0 < slice.kernelWidth g ∧
      slice.kernelLower g + slice.kernelWidth g < 1 ∧ slice.kernelWidth g ≤ 1 := by
  exact affineInterval_normalized_bounds S.positive (slice.kernelLength_two g)
    slice.step_pos (slice.kernelInside g)

omit [Fintype Tsp] in

theorem kernelWidth_ge_half_density {δ : ℝ} (g : G)
    (hsize : δ * S.value ≤ (slice.kernelLength g : ℝ)) :
    δ / 2 ≤ slice.kernelWidth g := by
  have hS : (0 : ℝ) < S.value := Nat.cast_pos.mpr S.positive
  have hstep : (1 : ℝ) ≤ slice.step := by exact_mod_cast slice.step_pos
  have hlen : (2 : ℝ) ≤ slice.kernelLength g := by exact_mod_cast slice.kernelLength_two g
  have hone : 1 ≤ slice.kernelLength g := (by norm_num : 1 ≤ 2).trans (slice.kernelLength_two g)
  have hpred : ((slice.kernelLength g - 1 : ℕ) : ℝ) = (slice.kernelLength g : ℝ) - 1 := by
    rw [Nat.cast_sub hone, Nat.cast_one]
  change δ / 2 ≤ (slice.step : ℝ) * (slice.kernelLength g - 1 : ℕ) / S.value
  apply (le_div_iff₀ hS).mpr
  rw [hpred]
  have hmul := mul_le_mul_of_nonneg_right hstep (by linarith only [hlen] : 0 ≤ (slice.kernelLength g : ℝ) - 1)
  nlinarith only [hsize, hlen, hmul]

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawPhysicalAmbientHaarComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory
open scoped BigOperators Classical NNReal

theorem nativeFiniteExpansion_mean_comparison {Ω T : Type*} [Fintype T]
    (s : Finset Ω) (hs : s.Nonempty) (w H : Ω → ℂ) (f : T → Ω → ℂ)
    (c ref : T → ℂ) {δ ε M : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ x ∈ s, ‖w x‖ ≤ 1)
    (happ : ∀ x ∈ s, ‖H x - ∑ i, c i * f i x‖ ≤ δ)
    (hcomp : ∀ i, ‖(𝔼 x ∈ s, w x * f i x) - ref i‖ ≤ ε)
    (hmass : ∑ i, ‖c i‖ ≤ M) :
    ‖(𝔼 x ∈ s, w x * H x) - ∑ i, c i * ref i‖ ≤ δ + M * ε := by
  have hexpand (x : Ω) : w x * (∑ i, c i * f i x) =
      ∑ i, c i * (w x * f i x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have happmean : ‖(𝔼 x ∈ s, w x * H x) -
      (𝔼 x ∈ s, ∑ i, c i * (w x * f i x))‖ ≤ δ := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hs
    intro x hx
    rw [← hexpand, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right (hw x hx) (norm_nonneg _)).trans
      (by simpa only [one_mul] using happ x hx)
  have hsum : ‖(∑ i, c i * (𝔼 x ∈ s, w x * f i x)) -
      ∑ i, c i * ref i‖ ≤ M * ε := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, ‖c i * (𝔼 x ∈ s, w x * f i x) - c i * ref i‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_left (hcomp i) (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * ε := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hmass hε
  have hlinear : (𝔼 x ∈ s, ∑ i, c i * (w x * f i x)) =
      ∑ i, c i * (𝔼 x ∈ s, w x * f i x) := by
    rw [Finset.expect_sum_comm]
    simp only [Finset.mul_expect]
  rw [hlinear] at happmean
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add happmean hsum)

 theorem exists_nativeForecast_ambient_comparison (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {X : Type} [Fintype X] [DecidableEq X]
      {J : Fin m → Type} [∀ j, Fintype (J j)]
      (U : ∀ j, Submodule ℝ (J j → ℝ))
      (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
        (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
      [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
      (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)),
      (∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j)) →
      (∀ j α, coefficients (poly j) α ∈ U j) →
      ∀ {pw cw pv cv : ℝ} {Lw Lv : ℝ≥0}
      (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
      {T : Type} [Fintype T]
      (V : T → NormalizedPolynomialTwist X (Σ j, J j) pv cv Lv)
      (c : T → ℂ) (H : (X → ℤ) → ℂ)
      {P E Rrank δ M : ℝ}, 0 ≤ P → 0 ≤ E →
      (Fintype.card X : ℝ) ≤ P → (Fintype.card (Σ j, J j) : ℝ) ≤ P →
      ((Lw * max 1 (Real.toNNReal cv) + Lv * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ Real.exp P →
      (∀ i, ((W.cover * (V i).cover : ℕ) : ℝ) ≤ Real.exp P) →
      (∀ i, ((W.modulus * (V i).modulus : ℕ) : ℝ) ≤ Real.exp P) →
      (∑ i, ‖c i‖) ≤ M → ∀ (N : X → ℕ),
      (∀ i, Real.exp ((max P E + A) ^ A) ≤ (N i : ℝ)) →
      Real.exp ((max P E + A) ^ A) ≤ Rrank →
      (∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (N i : ℝ)) Rrank (U j) (poly j)) →
      (∀ x ∈ integerBox N, ‖H x - ∑ i, c i * (V i).eval N poly x‖ ≤ δ) →
      ‖(𝔼 x ∈ integerBox N, W.eval N poly x * H x) -
        ∑ i, c i * (𝔼 x ∈ integerBox N,
          (W.productUniform (V i)).frozenSingleSiteHaarReference U ν
            (fun a => (x a : ZMod (W.productUniform (V i)).modulus))
            (fun a => (x a : ℝ) / N a))‖ ≤ δ + M * Real.exp (-E) := by
  obtain ⟨A, hA, hcomp⟩ := exists_normalizedTwist_uniform_ambient_haar_budget m
  refine ⟨A, hA, ?_⟩
  intro X _ _ J _ U ν _ _ poly hp hm pw cw pv cv Lw Lv W T _ V c H
    P E Rrank δ M hP hE hX hdim hLip hcover hmod hmass N hlarge hRrank hrank happ
  have hN (x : X) : 0 < N x := by
    exact_mod_cast (Real.exp_pos _).trans_le (hlarge x)
  let : ∀ x, NeZero (N x) := fun x => ⟨(hN x).ne'⟩
  let F := fun i => W.productUniform (V i)
  let ref := fun i => 𝔼 x ∈ integerBox N, (F i).frozenSingleSiteHaarReference U ν
    (fun a => (x a : ZMod (F i).modulus)) (fun a => (x a : ℝ) / N a)
  have hone (i : T) : ‖(𝔼 x ∈ integerBox N, (F i).eval N poly x) - ref i‖ ≤ Real.exp (-E) := by
    exact hcomp U ν poly hp hm (F i) hP hE hX hdim hLip (hcover i) (hmod i)
      N hlarge hRrank hrank
  apply nativeFiniteExpansion_mean_comparison (integerBox N) (integerBox_nonempty N)
    (fun x => W.eval N poly x) H (fun i x => (V i).eval N poly x) c ref
    (Real.exp_pos _).le (fun x _ => W.norm_eval_le N poly x) happ _ hmass
  intro i
  simpa only [F, NormalizedPolynomialTwist.productUniform_eval] using hone i

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N

variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]

include hcompact

theorem forecastDensityPhysicalTarget_nativeHaarExpansion
    (hdensity : Measurable density)
    {T : Type*} [Fintype T] {pw cw pf cf : ℝ} {Lw Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : T → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : T → ℂ) (κ : ℂ) (δ : ℝ) (hWN : W.cover ∣ N)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j) (u : X → ℤ),
      ‖κ * forecastDensityPhysicalTarget B U basis S density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u -
          ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (u : X → ℤ) :
    ‖(∫ y, κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
        nativeSingleSiteCoverObservable U W physicalN u N y ∂haar) -
      ∑ i, c i * (W.product (F i)).frozenSingleSiteHaarReference U ν
        (fun j => (u j : ZMod (W.product (F i)).modulus))
        (fun j => (u j : ℝ) / physicalN j)‖ ≤ δ := by
  let : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit)) := hcompact
  apply nativePhysicalHaarExpansion (X := X) (m := m) (J := J) U ν W F c κ δ physicalN u N
    (Nat.pos_of_ne_zero (NeZero.ne N)) hWN
  · apply mixedCoveredJet_restrictedComplexDensity_measurable U o basis hb bW N
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
      (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    exact forecastDensityPhysicalChartSource_measurable B U basis S density selected sample x
      active Y N volume base physicalN τ hdensity u
  · intro poly hm
    exact happrox poly hm u

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} {X : Type} [Fintype G] [Fintype X] [DecidableEq X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N

variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]

noncomputable def nativeForecastAmbientExponent (m : ℕ) : ℕ :=
  Classical.choose (exists_nativeForecast_ambient_comparison m)

theorem nativeForecastAmbientExponent_ge_two (m : ℕ) :
    2 ≤ nativeForecastAmbientExponent m :=
  (Classical.choose_spec (exists_nativeForecast_ambient_comparison m)).1

include hcompact in

theorem forecastDensityPhysicalTarget_ambientHaarComparison
    (hdensity : Measurable density)
    {T : Type} [Fintype T] {pw cw pf cf : ℝ} {Lw Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : T → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : T → ℂ) (κ : ℂ) (δ : ℝ) (hWN : W.cover ∣ N)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j) (u : X → ℤ),
      ‖κ * forecastDensityPhysicalTarget B U basis S density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u -
          ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hm : ∀ j a, coefficients (poly j) a ∈ U j)
    {P E Rrank M : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hX : (Fintype.card X : ℝ) ≤ P) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ P)
    (hLip : ((Lw * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hcover : ∀ i, ((W.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp P)
    (hmod : ∀ i, ((W.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp P)
    (hmass : ∑ i, ‖c i‖ ≤ M)
    (hlarge : ∀ i, Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
    (hRrank : Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
      Rrank (U j) (poly j)) :
    ‖(𝔼 u ∈ integerBox physicalN, W.eval physicalN poly u *
        (κ * forecastDensityPhysicalTarget B U basis S density selected sample x
          active Y N volume base physicalN τ o hb bW poly hm u)) -
      (𝔼 u ∈ integerBox physicalN, ∫ y,
        κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar)‖ ≤
        2 * δ + M * Real.exp (-E) := by
  have hN (i : X) : 0 < physicalN i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  let : ∀ i, NeZero (physicalN i) := fun i => ⟨(hN i).ne'⟩
  let ref (u : X → ℤ) := ∑ i, c i *
    (W.productUniform (F i)).frozenSingleSiteHaarReference U ν
      (fun j => (u j : ZMod (W.productUniform (F i)).modulus))
      (fun j => (u j : ℝ) / physicalN j)
  have hfirst := (Classical.choose_spec (exists_nativeForecast_ambient_comparison m)).2
    U ν poly hp hm W F c
      (fun u => κ * forecastDensityPhysicalTarget B U basis S density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u)
      hP hE hX hdim hLip hcover hmod hmass physicalN hlarge hRrank hrank
      (fun u _ => happrox poly hm u)
  have hpoint (u : X → ℤ) :
      ‖(∫ y, κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar) - ref u‖ ≤ δ := by
    exact forecastDensityPhysicalTarget_nativeHaarExpansion B U basis S density selected sample x
      active Y N volume base physicalN τ o hb bW ν hdensity W F c κ δ hWN happrox u
  have hlast : ‖(𝔼 u ∈ integerBox physicalN, ref u) -
      (𝔼 u ∈ integerBox physicalN, ∫ y,
        κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar)‖ ≤ δ := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le (integerBox_nonempty physicalN)
    intro u _
    rw [norm_sub_rev]
    exact hpoint u
  have hlinear : (𝔼 u ∈ integerBox physicalN, ref u) =
      ∑ i, c i * (𝔼 u ∈ integerBox physicalN,
        (W.productUniform (F i)).frozenSingleSiteHaarReference U ν
          (fun j => (u j : ZMod (W.productUniform (F i)).modulus))
          (fun j => (u j : ℝ) / physicalN j)) := by
    unfold ref
    rw [Finset.expect_sum_comm]
    simp only [Finset.mul_expect]
  rw [← hlinear] at hfirst
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hfirst hlast).trans_eq (by ring))

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N

variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]

include hcompact

theorem forecastLawDensityPhysicalTarget_nativeHaarExpansion
    (hdensity : Measurable density)
    {T : Type*} [Fintype T] {pw cw pf cf : ℝ} {Lw Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : T → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : T → ℂ) (κ : ℂ) (δ : ℝ) (hWN : W.cover ∣ N)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j) (u : X → ℤ),
      ‖κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u -
          ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (u : X → ℤ) :
    ‖(∫ y, κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
        nativeSingleSiteCoverObservable U W physicalN u N y ∂haar) -
      ∑ i, c i * (W.product (F i)).frozenSingleSiteHaarReference U ν
        (fun j => (u j : ZMod (W.product (F i)).modulus))
        (fun j => (u j : ℝ) / physicalN j)‖ ≤ δ := by
  let : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit)) := hcompact
  apply nativePhysicalHaarExpansion (X := X) (m := m) (J := J) U ν W F c κ δ physicalN u N
    (Nat.pos_of_ne_zero (NeZero.ne N)) hWN
  · apply mixedCoveredJet_restrictedComplexDensity_measurable U o basis hb bW N
      (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
      (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    exact forecastLawDensityPhysicalChartSource_measurable B U basis S law density selected sample x
      active Y N volume base physicalN τ hdensity u
  · intro poly hm
    exact happrox poly hm u

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type*} {X : Type} [Fintype G] [Fintype X] [DecidableEq X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N

variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]

include hcompact in

theorem forecastLawDensityPhysicalTarget_ambientHaarComparison
    (hdensity : Measurable density)
    {T : Type} [Fintype T] {pw cw pf cf : ℝ} {Lw Lf : ℝ≥0}
    (W : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
    (F : T → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : T → ℂ) (κ : ℂ) (δ : ℝ) (hWN : W.cover ∣ N)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hm : ∀ j e, coefficients (poly j) e ∈ U j) (u : X → ℤ),
      ‖κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u -
          ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hm : ∀ j a, coefficients (poly j) a ∈ U j)
    {P E Rrank M : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hX : (Fintype.card X : ℝ) ≤ P) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ P)
    (hLip : ((Lw * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hcover : ∀ i, ((W.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp P)
    (hmod : ∀ i, ((W.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp P)
    (hmass : ∑ i, ‖c i‖ ≤ M)
    (hlarge : ∀ i, Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
    (hRrank : Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
      Rrank (U j) (poly j)) :
    ‖(𝔼 u ∈ integerBox physicalN, W.eval physicalN poly u *
        (κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample x
          active Y N volume base physicalN τ o hb bW poly hm u)) -
      (𝔼 u ∈ integerBox physicalN, ∫ y,
        κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar)‖ ≤
        2 * δ + M * Real.exp (-E) := by
  have hN (i : X) : 0 < physicalN i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  let : ∀ i, NeZero (physicalN i) := fun i => ⟨(hN i).ne'⟩
  let ref (u : X → ℤ) := ∑ i, c i *
    (W.productUniform (F i)).frozenSingleSiteHaarReference U ν
      (fun j => (u j : ZMod (W.productUniform (F i)).modulus))
      (fun j => (u j : ℝ) / physicalN j)
  have hfirst := (Classical.choose_spec (exists_nativeForecast_ambient_comparison m)).2
    U ν poly hp hm W F c
      (fun u => κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample x
        active Y N volume base physicalN τ o hb bW poly hm u)
      hP hE hX hdim hLip hcover hmod hmass physicalN hlarge hRrank hrank
      (fun u _ => happrox poly hm u)
  have hpoint (u : X → ℤ) :
      ‖(∫ y, κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar) - ref u‖ ≤ δ := by
    exact forecastLawDensityPhysicalTarget_nativeHaarExpansion B U basis S law density selected sample x
      active Y N volume base physicalN τ o hb bW ν hdensity W F c κ δ hWN happrox u
  have hlast : ‖(𝔼 u ∈ integerBox physicalN, ref u) -
      (𝔼 u ∈ integerBox physicalN, ∫ y,
        κ * restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U W physicalN u N y ∂haar)‖ ≤ δ := by
    rw [← Finset.expect_sub_distrib]
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le (integerBox_nonempty physicalN)
    intro u _
    rw [norm_sub_rev]
    exact hpoint u
  have hlinear : (𝔼 u ∈ integerBox physicalN, ref u) =
      ∑ i, c i * (𝔼 u ∈ integerBox physicalN,
        (W.productUniform (F i)).frozenSingleSiteHaarReference U ν
          (fun j => (u j : ZMod (W.productUniform (F i)).modulus))
          (fun j => (u j : ℝ) / physicalN j)) := by
    unfold ref
    rw [Finset.expect_sum_comm]
    simp only [Finset.mul_expect]
  rw [← hlinear] at hfirst
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add hfirst hlast).trans_eq (by ring))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedPrimitiveGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A]
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

namespace ActualFixedSpatialForecastSetup
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)

noncomputable def slicedGeometryDimension : ℝ := s.P + (layerTailDegree m + 1 : ℕ) + 1
noncomputable def slicedGeometryRadiusLog : ℝ := s.P + s.Pscale

omit [DecidableEq X] in
theorem sliced_primitive_geometry_bounds (hR : ∀ j, 0 < R j) :
    1 ≤ s.slicedGeometryDimension ∧
    (Fintype.card A : ℝ) ≤ s.slicedGeometryDimension ∧
    (∀ a, (((selected a).1.val + 1 : ℕ) : ℝ) ≤ s.slicedGeometryDimension) ∧
    ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ s.slicedGeometryDimension ∧
    (∀ a, (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) : ℝ) ≤ s.slicedGeometryDimension) ∧
    0 ≤ s.slicedGeometryRadiusLog ∧
    (∀ a, 0 < R (selected a).1) ∧
    (∀ a, R (selected a).1 ≤ Real.exp s.slicedGeometryRadiusLog) ∧
    (∀ a, (R (selected a).1)⁻¹ ≤ Real.exp s.slicedGeometryRadiusLog) ∧
    (∀ a, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1)) : ℝ) ≤ Real.exp s.slicedGeometryRadiusLog) := by
  have hP0 : 0 ≤ s.P := zero_le_one.trans s.hP
  have hPD : s.P ≤ s.slicedGeometryDimension := by
    dsimp [slicedGeometryDimension]
    have := Nat.cast_nonneg (α := ℝ) (layerTailDegree m + 1)
    linarith
  have hDg : s.D ≤ s.slicedGeometryDimension := s.hDP.trans hPD
  have hvg : 0 ≤ s.slicedGeometryRadiusLog := add_nonneg hP0 s.hPscale
  have hPvg : s.P ≤ s.slicedGeometryRadiusLog := le_add_of_nonneg_right s.hPscale
  have hScalevg : s.Pscale ≤ s.slicedGeometryRadiusLog := le_add_of_nonneg_left hP0
  have hcardA : (Fintype.card A : ℝ) ≤ s.D :=
    (Nat.cast_le.mpr (Fintype.card_le_of_injective selected s.hselected)).trans
      (allocatedIntegerAxes_card_le B (fun _ => Finset.univ : Fin m → Finset (Finset Empty)) s.hD)
  refine ⟨s.hP.trans hPD, hcardA.trans hDg, ?_, ?_, ?_, hvg,
    fun a => hR (selected a).1, ?_, ?_, ?_⟩
  · intro a
    exact (s.hD.layer_degree B (selected a).1).trans hDg
  · dsimp [slicedGeometryDimension]
    linarith
  · intro a
    have hblock : (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) : ℝ) ≤
        ∑ v : LayerSamplerAxis I n, (Fintype.card (B v) : ℝ) :=
      Finset.single_le_sum
        (f := fun v : LayerSamplerAxis I n => (Fintype.card (B v) : ℝ))
        (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ (⟨(selected a).1, Sum.inr (selected a).2⟩ : LayerSamplerAxis I n))
    exact (hblock.trans s.hblocks).trans hPD
  · intro a
    exact (s.hR1 a).trans (Real.one_le_exp_iff.mpr hvg)
  · intro a
    exact (s.hRinv a).trans (Real.exp_le_exp.mpr hScalevg)
  · intro a
    exact ((s.hD.coefficients (selected a).1).trans s.hDP).trans
      ((by linarith [Real.add_one_le_exp s.P] : s.P ≤ Real.exp s.P).trans
        (Real.exp_le_exp.mpr hPvg))

omit [DecidableEq X] [Fintype A] in
theorem sliced_ambient_coordinate_cutoff_bounds :
    let Lcoord := s.K * ∑ j, s.forward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * s.radius)) * Lcoord
    (Lcoord : ℝ) ≤ Real.exp (s.PK + s.PF + s.D) ∧
    (Lcut : ℝ) ≤ Real.exp (s.PK + s.PF + 2 * s.D + normalizedSiteCutoffBound + 1) := by
  apply forecast_ambient_coordinate_cutoff_exp_bounds s.forward s.K s.radius
    s.hD.nonneg s.hPK s.hPF s.hdim s.haxes s.hforwardBound s.hKBound
  have h3 := s.hr3
  change (1 : ℝ) ≤ (s.radius : ℝ)
  linarith

omit [DecidableEq X] [Fintype A] in
theorem sliced_spatial_coordinate_bound :
    (max ⟨8 / τ, by have := s.hτ; positivity⟩ 1 : ℝ≥0) ≤
      ⟨Real.exp (s.Pτ + 8), Real.exp_nonneg _⟩ :=
  forecast_spatial_coordinate_exp_bound s.hτ s.hPτ s.hτinv

end ActualFixedSpatialForecastSetup
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedActualForecastSetup
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open BooleanCubeKernel
open scoped Classical

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem enlargedPreparedCommonSamplerBlock_single_uniform (Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    uniformSpectrumBlockCount a.1.val 1 (a.1.val + 1) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  have hrows : 1 ≤ (boundedBooleanJetRows (Fin 1) (a.1.val + 1)).card := by
    apply Nat.succ_le_of_lt
    apply Finset.card_pos.mpr
    refine ⟨∅, ?_⟩
    simp only [mem_boundedBooleanJetRows, Finset.card_empty, Nat.zero_le]
  apply le_trans _ (enlargedPreparedCommonSamplerBlock_uniform L Jalloc 0
    (Nat.zero_le m) a)
  unfold uniformSpectrumBlockCount majorArcSpectrumExponent majorArcCoverExponent
  gcongr
  simpa only [mul_one] using Nat.mul_le_mul_left (a.1.val + 1) hrows

theorem enlargedPreparedCommonSamplerBlock_four (Jalloc : ℕ)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    4 ≤ Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a) := by
  apply le_trans _ (enlargedPreparedCommonSamplerBlock_single_uniform L Jalloc a)
  unfold uniformSpectrumBlockCount majorArcSpectrumExponent majorArcCoverExponent
    majorArcErrorExponent
  simp only [mul_one]
  omega

theorem enlargedPreparedCommonSamplerBlock_transverse_uniform (Jalloc : ℕ)
    (j : Fin m) (i : Fin (preparedSamplerTransverse L j)) :
    uniformSpectrumBlockCount j.val 1 (j.val + 1) ≤
      Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc ⟨j, Sum.inr i⟩) :=
  enlargedPreparedCommonSamplerBlock_single_uniform L Jalloc ⟨j, Sum.inr i⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators

theorem principalTupleIndex_block_sum_le_card {D : Type*} [Fintype D]
    (B : D → Type*) [∀ d, Fintype (B d)] (degree : D → ℕ)
    (hdegree : ∀ d, 1 ≤ degree d) :
    (∑ d, Fintype.card (B d)) ≤ Fintype.card (PrincipalTupleIndex B degree) := by
  simp only [PrincipalTupleIndex, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  apply Finset.sum_le_sum
  intro d _
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (Fintype.card (B d)) (hdegree d)

namespace VectorPolynomial

theorem layerSampler_block_sum_le_principal_card {m : ℕ}
    (I : Fin m → Type*) [∀ j, Fintype (I j)] (n : Fin m → ℕ)
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)] :
    (∑ a, Fintype.card (B a)) ≤
      Fintype.card (PrincipalTupleIndex B (layerSamplerDegree I n)) :=
  principalTupleIndex_block_sum_le_card B (layerSamplerDegree I n)
    (fun _ => Nat.succ_le_succ (Nat.zero_le _))

theorem enlargedPreparedCommonSampler_block_sum_le_principal_card
    {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m) (Jalloc : ℕ) :
    (∑ a, Fintype.card (EnlargedPreparedCommonSamplerBlock L Jalloc a)) ≤
      Fintype.card (PrincipalTupleIndex (EnlargedPreparedCommonSamplerBlock L Jalloc)
        (layerSamplerDegree (PreparedSamplerContinuous L) (preparedSamplerTransverse L))) :=
  layerSampler_block_sum_le_principal_card (PreparedSamplerContinuous L)
    (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
open scoped BigOperators Classical

section Generic

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

abbrev PreparedActualForecastShortIndex := AllocatedShortIntegerAxis U b S.value

def preparedActualForecastShortSelection :
    PreparedActualForecastShortIndex B U b S → Σ j : Fin m, Fin (n j) :=
  Subtype.val

theorem preparedActualForecastShortSelection_injective :
    Function.Injective (preparedActualForecastShortSelection B U b S) :=
  Subtype.val_injective

theorem preparedActualForecastShortSelection_small
    (a : PreparedActualForecastShortIndex B U b S) :
    basisAxisScale (b (preparedActualForecastShortSelection B U b S a).1)
      (preparedActualForecastShortSelection B U b S a).2 ≤
      S.value ^ ((preparedActualForecastShortSelection B U b S a).1.val + 1) :=
  a.property

theorem preparedActualForecastShortSelection_exhaustive
    (a : LayerSamplerAxis I n) (ha : allocatedShortAxis U b S.value a) :
    ∃ i : PreparedActualForecastShortIndex B U b S,
      (⟨(preparedActualForecastShortSelection B U b S i).1,
        Sum.inr (preparedActualForecastShortSelection B U b S i).2⟩ :
          LayerSamplerAxis I n) = a := by
  rcases a with ⟨j, a⟩
  cases a with
  | inl a => exact False.elim ha
  | inr a => exact ⟨⟨⟨j, a⟩, ha⟩, rfl⟩

def preparedActualForecastShortAxisEmbedding :
    PreparedActualForecastShortIndex B U b S ↪ LayerSamplerAxis I n where
  toFun a := ⟨a.val.1, Sum.inr a.val.2⟩
  inj' := by
    intro a c h
    apply (allocatedShortIntegerAxisEquiv (I := I) U b S.value).injective
    exact Subtype.ext h

theorem preparedActualForecastShortIndex_card_le_axes :
    Fintype.card (PreparedActualForecastShortIndex B U b S) ≤
      Fintype.card (LayerSamplerAxis I n) :=
  Fintype.card_le_of_injective _ (preparedActualForecastShortAxisEmbedding B U b S).injective

theorem preparedActualForecastShortIndex_card_le_sum :
    Fintype.card (PreparedActualForecastShortIndex B U b S) ≤ ∑ j : Fin m, n j :=
  allocatedShortIntegerAxis_card U b S.value

theorem preparedActualForecastShortIndex_card_le {D : ℝ}
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ D) :
    (Fintype.card (PreparedActualForecastShortIndex B U b S) : ℝ) ≤ D :=
  (Nat.cast_le.mpr (preparedActualForecastShortIndex_card_le_axes B U b S)).trans haxes

theorem preparedActualForecastShortSelection_inverse_bound {P : ℝ}
    (hR : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (a : PreparedActualForecastShortIndex B U b S) :
    (R (preparedActualForecastShortSelection B U b S a).1)⁻¹ ≤ Real.exp P :=
  hR _

end Generic

section Prepared

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m) (Jalloc : ℕ)
variable {G : Type*} [Fintype G]
variable {Jout : Fin m → Type*} [∀ j, Fintype (Jout j)]
variable (U : ∀ j, Submodule ℝ (Jout j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ
  (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale (G := G) (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)

theorem enlargedPreparedActualForecastShortSelection_nonempty
    (a : PreparedActualForecastShortIndex (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S) :
    Nonempty (EnlargedPreparedCommonSamplerBlock L Jalloc
      ⟨(preparedActualForecastShortSelection (EnlargedPreparedCommonSamplerBlock L Jalloc)
        U b S a).1,
        Sum.inr (preparedActualForecastShortSelection
          (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S a).2⟩) :=
  Fintype.card_pos_iff.mp (enlargedPreparedCommonSamplerBlock_positive L Jalloc _)

end Prepared

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical BigOperators

section Grid

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

noncomputable def preparedActualForecastGridVolume : ℝ :=
  ∏ a : PreparedActualForecastShortIndex B U b S,
    (basisAxisScale (b (preparedActualForecastShortSelection B U b S a).1)
      (preparedActualForecastShortSelection B U b S a).2 : ℝ)

theorem preparedActualForecastGridVolume_one_le :
    1 ≤ preparedActualForecastGridVolume B U b S := by
  unfold preparedActualForecastGridVolume
  apply Finset.one_le_prod₀
  intro a _
  exact_mod_cast basisAxisScale_pos
    (b (preparedActualForecastShortSelection B U b S a).1)
    (preparedActualForecastShortSelection B U b S a).2

theorem preparedActualForecastGridVolume_pos :
    0 < preparedActualForecastGridVolume B U b S :=
  lt_of_lt_of_le zero_lt_one (preparedActualForecastGridVolume_one_le B U b S)

end Grid

theorem preparedActualForecastJacobian_budget
    {m M nX : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    {G : Type*} [Fintype G]
    (B : LayerSamplerAxis (PreparedSamplerContinuous prep)
      (preparedSamplerTransverse prep) → Type*) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ
      (euclideanSubspace (U j))ᗮ)
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    {pRadius gainLog Pchart : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog) (hChart : 0 ≤ Pchart)
    (hR : ∀ j, 0 < R j) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hcovol : ∀ j, ZLattice.covolume
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))) ≤ Real.exp Pchart) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let Pκ := ((nX + m + m * M : ℕ) : ℝ) *
      (pRadius + gainLog + nX + Pchart + 11)
    let κ := forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R S.value (preparedActualForecastGridVolume B U b S) τ
    0 < κ ∧ 0 ≤ Pκ ∧ κ ≤ Real.exp Pκ :=
  preparedForecastJacobian_budget prep U b hCoord hpRadius hGain hChart hR hRinv
    hcovol S.value (preparedActualForecastGridVolume_one_le B U b S)

section EnlargedPrepared

variable {m : ℕ} {X₀ J₀ : Type}
variable (prep : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ
  (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale (G := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b R σ)

noncomputable abbrev preparedForecastGridVolume : ℝ :=
  preparedActualForecastGridVolume (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b S

theorem preparedForecastGridVolume_one_le :
    1 ≤ preparedForecastGridVolume prep Jalloc U b S :=
  preparedActualForecastGridVolume_one_le
    (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b S

theorem preparedForecastGridVolume_pos :
    0 < preparedForecastGridVolume prep Jalloc U b S :=
  preparedActualForecastGridVolume_pos
    (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b S

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]

theorem preparedForecastGridJacobian_budget {M nX : ℕ} {pRadius gainLog Pchart : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog) (hChart : 0 ≤ Pchart)
    (hR : ∀ j, 0 < R j) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hcovol : ∀ j, ZLattice.covolume
      (latticeSection (standardEuclideanLattice (RankPreparationLayer.Coord (prep j)))
        (euclideanSubspace (U j))) ≤ Real.exp Pchart) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let Pκ := ((nX + m + m * M : ℕ) : ℝ) *
      (pRadius + gainLog + nX + Pchart + 11)
    let κ := forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R S.value (preparedForecastGridVolume prep Jalloc U b S) τ
    0 < κ ∧ 0 ≤ Pκ ∧ κ ≤ Real.exp Pκ :=
  preparedActualForecastJacobian_budget prep
    (EnlargedPreparedCommonSamplerBlock prep Jalloc) U b S hCoord
    hpRadius hGain hChart hR hRinv hcovol

end EnlargedPrepared

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem preparedActualForecastGridVolume_mul_active_heights :
    preparedActualForecastGridVolume B U b S *
      (∏ a : AllocatedActiveIntegerAxis U b S.value,
        (basisAxisScale (b a.val.1) a.val.2 : ℝ)) =
      ∏ j : Fin m, ∏ i : Fin (n j), (basisAxisScale (b j) i : ℝ) := by
  let p : (Σ j : Fin m, Fin (n j)) → Prop :=
    fun a => basisAxisScale (b a.1) a.2 ≤ S.value ^ (a.1.val + 1)
  let activeEquiv : {a // ¬p a} ≃ AllocatedActiveIntegerAxis U b S.value :=
    { toFun := fun a => ⟨a.val, Nat.lt_of_not_ge a.property⟩
      invFun := fun a => ⟨a.val, Nat.not_le.mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hactive : (∏ a : {a // ¬p a}, (basisAxisScale (b a.val.1) a.val.2 : ℝ)) =
      ∏ a : AllocatedActiveIntegerAxis U b S.value,
        (basisAxisScale (b a.val.1) a.val.2 : ℝ) :=
    Fintype.prod_equiv activeEquiv _ _ (fun _ => rfl)
  have h := Fintype.prod_subtype_mul_prod_subtype p
    (fun a : Σ j : Fin m, Fin (n j) => (basisAxisScale (b a.1) a.2 : ℝ))
  rw [hactive, Fintype.prod_sigma] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped BigOperators Classical

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem preparedActualForecastGridVolume_eq_allocated_product :
    preparedActualForecastGridVolume B U b S =
      ∏ a : AllocatedShortIntegerAxis U b S.value,
        (basisAxisScale (b (allocatedShortIntegerSelection U b S.value a).1)
          (allocatedShortIntegerSelection U b S.value a).2 : ℝ) := by
  rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped Classical BigOperators

section Generic
variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable {X : Type*} [Fintype X]

theorem preparedActualForecastJacobian_eq_ratio (τ : ℝ) :
    forecastGeometricJacobian (X := X) (I := I) U b R S.value
      (preparedActualForecastGridVolume B U b S) τ =
    (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j)) *
      ((τ / 8) ^ Fintype.card X)⁻¹ *
      (∏ a : Σ j, I j, R a.1)⁻¹ *
      (∏ a : AllocatedActiveIntegerAxis U b S.value, R a.val.1)⁻¹ := by
  have hcombined : coveredJetArrayScale (O := fun _ : Fin m => Unit) U *
      preparedActualForecastGridVolume B U b S *
        (∏ a : AllocatedActiveIntegerAxis U b S.value,
          (basisAxisScale (b a.val.1) a.val.2 : ℝ)) =
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j))⁻¹ := by
    rw [mul_assoc, preparedActualForecastGridVolume_mul_active_heights]
    simp only [coveredJetArrayScale, Fintype.card_unit, pow_one,
      mixedDensityCovolumeRatio, div_eq_mul_inv, Finset.prod_mul_distrib,
      Finset.prod_inv_distrib, mul_inv_rev, inv_inv]
    ring
  have hactive : (∏ a, allocatedActiveIntegerGridScale U b R S.value a) =
      (∏ a : AllocatedActiveIntegerAxis U b S.value, R a.val.1) *
        (∏ a : AllocatedActiveIntegerAxis U b S.value,
          (basisAxisScale (b a.val.1) a.val.2 : ℝ)) := by
    simp only [allocatedActiveIntegerGridScale, Finset.prod_mul_distrib]
  have hden : coveredJetArrayScale (O := fun _ : Fin m => Unit) U *
      preparedActualForecastGridVolume B U b S * (τ / 8) ^ Fintype.card X *
        (∏ a : Σ j, I j, R a.1) * (∏ a, allocatedActiveIntegerGridScale U b R S.value a) =
      (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j))⁻¹ *
        (τ / 8) ^ Fintype.card X * (∏ a : Σ j, I j, R a.1) *
        (∏ a : AllocatedActiveIntegerAxis U b S.value, R a.val.1) := by
    rw [hactive]
    calc
      _ = (coveredJetArrayScale (O := fun _ : Fin m => Unit) U *
          preparedActualForecastGridVolume B U b S *
            (∏ a : AllocatedActiveIntegerAxis U b S.value,
              (basisAxisScale (b a.val.1) a.val.2 : ℝ))) *
          (τ / 8) ^ Fintype.card X * (∏ a : Σ j, I j, R a.1) *
          (∏ a : AllocatedActiveIntegerAxis U b S.value, R a.val.1) := by ring
      _ = _ := by rw [hcombined]
  rw [forecastGeometricJacobian, hden]
  simp only [mul_inv_rev, inv_inv]
  ring

variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]

private theorem ratioJacobian_product_le_exp {A : Type*} [Fintype A] {P : ℝ}
    (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (hb : ∀ a, f a ≤ Real.exp P) :
    (∏ a, f a) ≤ Real.exp ((Fintype.card A : ℝ) * P) := by
  calc
    _ ≤ ∏ _a : A, Real.exp P := Finset.prod_le_prod₀ (fun a _ => hf a) (fun a _ => hb a)
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Real.exp_nat_mul]

theorem preparedActualForecastJacobian_ratio_le_exp
    (hR : ∀ j, 0 < R j) {τ P : ℝ} (hτ : 0 < τ)
    (hτinv : τ⁻¹ ≤ Real.exp P) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp P) :
    forecastGeometricJacobian (X := X) (I := I) U b R S.value
      (preparedActualForecastGridVolume B U b S) τ ≤
    Real.exp ((m : ℝ) * P + (Fintype.card X : ℝ) * (P + 3) +
      (Fintype.card (Σ j, I j) : ℝ) * P +
      (Fintype.card (AllocatedActiveIntegerAxis U b S.value) : ℝ) * P) := by
  have hchart : (∏ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j)) ≤
      Real.exp ((m : ℝ) * P) := by
    simpa only [Fintype.card_fin] using ratioJacobian_product_le_exp
      (fun j => mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j))
      (fun j => (mixedDensityCovolumeRatio_pos (euclideanSubspace (U j)) (b j)).le) hratio
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      convert Real.add_one_le_exp (1 : ℝ) using 1
      norm_num
    calc
      _ = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hsp : ((τ / 8) ^ Fintype.card X)⁻¹ ≤
      Real.exp ((Fintype.card X : ℝ) * (P + 3)) := by
    rw [← inv_pow]
    have hi : (τ / 8)⁻¹ ≤ Real.exp (P + 3) := by
      calc
        _ = 8 * τ⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ Real.exp 3 * Real.exp P :=
          mul_le_mul h8 hτinv (inv_nonneg.mpr hτ.le) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (div_pos hτ (by norm_num)).le) hi _).trans_eq
      (Real.exp_nat_mul _ _).symm
  have hcontinuous : (∏ a : Σ j, I j, R a.1)⁻¹ ≤
      Real.exp ((Fintype.card (Σ j, I j) : ℝ) * P) := by
    simpa only [← Finset.prod_inv_distrib] using ratioJacobian_product_le_exp
      (fun a : Σ j, I j => (R a.1)⁻¹)
      (fun a => inv_nonneg.mpr (hR a.1).le) (fun a => hRinv a.1)
  have hactive : (∏ a : AllocatedActiveIntegerAxis U b S.value, R a.val.1)⁻¹ ≤
      Real.exp ((Fintype.card (AllocatedActiveIntegerAxis U b S.value) : ℝ) * P) := by
    simpa only [← Finset.prod_inv_distrib] using ratioJacobian_product_le_exp
      (fun a : AllocatedActiveIntegerAxis U b S.value => (R a.val.1)⁻¹)
      (fun a => inv_nonneg.mpr (hR a.val.1).le) (fun a => hRinv a.val.1)
  have hcs := mul_le_mul hchart hsp
    (inv_nonneg.mpr (pow_nonneg (div_pos hτ (by norm_num)).le _)) (Real.exp_nonneg _)
  have hcsc := mul_le_mul hcs hcontinuous
    (inv_nonneg.mpr (Finset.prod_nonneg (fun a _ => (hR a.1).le))) (by positivity)
  have hfull := mul_le_mul hcsc hactive
    (inv_nonneg.mpr (Finset.prod_nonneg (fun a _ => (hR a.val.1).le))) (by positivity)
  rw [preparedActualForecastJacobian_eq_ratio]
  simpa only [← Real.exp_add] using hfull

theorem preparedActualForecastJacobian_ratio_uniform_le_exp
    (hR : ∀ j, 0 < R j) {τ P : ℝ} (hP : 0 ≤ P) (hτ : 0 < τ)
    (hτinv : τ⁻¹ ≤ Real.exp P) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp P)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp P) :
    forecastGeometricJacobian (X := X) (I := I) U b R S.value
      (preparedActualForecastGridVolume B U b S) τ ≤
    Real.exp (((m : ℝ) + Fintype.card X + Fintype.card (Σ j, I j) +
      Fintype.card (Σ j : Fin m, Fin (n j))) * (P + 3)) := by
  apply (preparedActualForecastJacobian_ratio_le_exp B U b S hR hτ hτinv hRinv hratio).trans
  apply Real.exp_le_exp.mpr
  have hcard : (Fintype.card (AllocatedActiveIntegerAxis U b S.value) : ℝ) ≤
      Fintype.card (Σ j : Fin m, Fin (n j)) := by
    exact_mod_cast (Fintype.card_subtype_le
      (fun a : Σ j : Fin m, Fin (n j) =>
        S.value ^ (a.1.val + 1) < basisAxisScale (b a.1) a.2))
  have hmul := mul_le_mul_of_nonneg_right hcard hP
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hi0 : (0 : ℝ) ≤ Fintype.card (Σ j, I j) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ Fintype.card (Σ j : Fin m, Fin (n j)) := Nat.cast_nonneg _
  nlinarith

end Generic

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule
open scoped Classical BigOperators

theorem preparedActualForecastJacobian_ratio_budget
    {m M nX : ℕ} {X₀ J₀ : Type}
    (prep : RankPreparationFamily X₀ J₀ m)
    {G : Type*} [Fintype G]
    (B : LayerSamplerAxis (PreparedSamplerContinuous prep)
      (preparedSamplerTransverse prep) → Type*) [∀ a, Fintype (B a)]
    (U : ∀ j, Submodule ℝ (RankPreparationLayer.Coord (prep j) → ℝ))
    (b : ∀ j, Basis (Fin (preparedSamplerTransverse prep j)) ℝ (euclideanSubspace (U j))ᗮ)
    [∀ j, IsZLattice ℝ (latticeSection
      (standardEuclideanLattice (RankPreparationLayer.Coord (prep j))) (euclideanSubspace (U j)))]
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
    {pRadius gainLog Pchart : ℝ}
    (hCoord : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog) (hChart : 0 ≤ Pchart)
    (hR : ∀ j, 0 < R j) (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius)
    (hratio : ∀ j, mixedDensityCovolumeRatio
      (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart) :
    let τ := Real.exp (-(gainLog + (nX : ℝ) + 8))
    let Pκ := ((nX + m + m * M : ℕ) : ℝ) *
      (pRadius + gainLog + nX + Pchart + 11)
    0 < forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R S.value (preparedActualForecastGridVolume B U b S) τ ∧
    0 ≤ Pκ ∧
    forecastGeometricJacobian (X := Fin nX) (I := PreparedSamplerContinuous prep)
      U b R S.value (preparedActualForecastGridVolume B U b S) τ ≤ Real.exp Pκ := by
  intro τ Pκ
  let P := pRadius + gainLog + nX + Pchart + 8
  have hn : (0 : ℝ) ≤ nX := Nat.cast_nonneg _
  have hP : 0 ≤ P := by dsimp only [P]; linarith
  have hrP : pRadius ≤ P := by dsimp only [P]; linarith
  have hcP : Pchart ≤ P := by dsimp only [P]; linarith
  have htP : gainLog + nX + 8 ≤ P := by dsimp only [P]; linarith
  have hτ : 0 < τ := Real.exp_pos _
  have hτinv : τ⁻¹ ≤ Real.exp P := by
    change (Real.exp (-(gainLog + (nX : ℝ) + 8)))⁻¹ ≤ Real.exp P
    rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.mpr htP
  have hdim : Fintype.card (Σ j, PreparedSamplerContinuous prep j) +
      Fintype.card (Σ j : Fin m, Fin (preparedSamplerTransverse prep j)) ≤ m * M := by
    simp only [Fintype.card_sigma, Fintype.card_fin, ← Finset.sum_add_distrib]
    calc
      _ = ∑ j : Fin m, Fintype.card (prep j).Coord := by
        apply Finset.sum_congr rfl
        intro j _
        simpa only [PreparedSamplerContinuous, Fintype.card_fin] using preparedSampler_axis_card prep j
      _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ => hCoord j)
      _ = m * M := by simp
  have hdimR := Nat.cast_le (α := ℝ).mpr hdim
  simp only [Nat.cast_add, Nat.cast_mul] at hdimR
  have hκ := preparedActualForecastJacobian_ratio_uniform_le_exp
    (X := Fin nX) B U b S hR hP hτ hτinv
    (fun j => (hRinv j).trans (Real.exp_le_exp.mpr hrP))
    (fun j => (hratio j).trans (Real.exp_le_exp.mpr hcP))
  refine ⟨forecastGeometricJacobian_pos U b hR S.value
    (preparedActualForecastGridVolume_pos B U b S) hτ, ?_, ?_⟩
  · dsimp only [Pκ]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  · apply hκ.trans (Real.exp_le_exp.mpr ?_)
    have hmult := mul_le_mul_of_nonneg_right
      (show (m : ℝ) + Fintype.card (Fin nX) +
        Fintype.card (Σ j, PreparedSamplerContinuous prep j) +
        Fintype.card (Σ j : Fin m, Fin (preparedSamplerTransverse prep j)) ≤
        ((nX + m + m * M : ℕ) : ℝ) by
          simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul]
          linarith) (show 0 ≤ P + 3 by linarith)
    apply hmult.trans_eq
    dsimp only [Pκ, P]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem forecastRows_one_le (j : ℕ) :
    1 ≤ (boundedBooleanJetRows (Fin 1) (j + 1)).card := by
  apply Finset.one_le_card.mpr
  exact ⟨∅, by simp only [mem_boundedBooleanJetRows, Finset.card_empty, Nat.zero_le]⟩

theorem preparedActualForecast_radius_bounds
    {m : ℕ} (hm : 0 < m) {Vars : Type} [Fintype Vars]
    (T : Fin m → ℝ) (radius : ℝ≥0)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent Vars (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ)) :
    (3 : ℝ) ≤ radius ∧
      ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent Vars (j.val + 1)) : ℝ) ≤ radius := by
  have hcount (j : Fin m) :
      (1 : ℝ) ≤ Fintype.card (BoundedCoefficientExponent Vars (j.val + 1)) := by
    have : Nonempty (BoundedCoefficientExponent Vars (j.val + 1)) := ⟨⟨0, by simp⟩⟩
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr this)
  have hT0 (j : Fin m) : 0 ≤ T j :=
    (mul_nonneg (Nat.cast_nonneg _) (by positivity)).trans (hT j)
  have hTradius (j : Fin m) : T j ≤ (radius : ℝ) :=
    (le_mul_of_one_le_left (hT0 j) (by exact_mod_cast forecastRows_one_le j.val)).trans (hradius j)
  constructor
  · let j : Fin m := ⟨0, hm⟩
    have hj := (hT j).trans (hTradius j)
    have hc := hcount j
    norm_num only [j, Nat.zero_add, pow_one] at hj
    linarith
  · intro j
    have hf : (1 : ℝ) ≤ 2 * 2 ^ (j.val + 1) := by
      have := (one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) : (1 : ℝ) ≤ 2 ^ (j.val + 1))
      linarith
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hf).trans ((hT j).trans (hTradius j))

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
local notation "G" => EnlargedPreparedCommonKernel m Jalloc
local notation "I" => PreparedSamplerContinuous L
local notation "n" => preparedSamplerTransverse L
local notation "B" => EnlargedPreparedCommonSamplerBlock L Jalloc
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

noncomputable def preparedActualForecastSetup {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Pbad Ppres PF Pκ κ : ℝ}
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres) (hPF : 0 ≤ PF) (hPκ : 0 ≤ Pκ)
    (hκ : 0 ≤ κ) (hκcap : κ ≤ Real.exp Pκ)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j w, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4) :
    ActualFixedSpatialForecastSetup (X := Fin nX) (Eout := Eout)
      («G» := G) («I» := I) («n» := n) (A := PreparedActualForecastShortIndex («G» := G) B U b S)
      B U b S (nX + m * M) (preparedActualForecastShortSelection («G» := G) B U b S)
      (Real.exp (-(gainLog + (nX : ℝ) + 8))) (1 / 2) := by
  let pnum : ℝ := enlargedPreparedCommonSamplerDimension m M Jalloc
  let D : ℝ := allocatedComparisonDimension m pnum
  let P : ℝ := D + nX + 8
  obtain ⟨hvars, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions L Jalloc hCoord
  have hd : AllocatedComparisonDimensions («G» := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D :=
    allocatedComparisonDimensions_of_primitive B (fun _ => Subtype.val)
      (by simp) (fun _ => Subtype.val_injective) (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hvars) (fun j => Nat.cast_le.mpr (hI j)) (fun j => Nat.cast_le.mpr (hn j))
  have hP : 1 ≤ P := by dsimp only [P]; have := hd.nonneg; have := Nat.cast_nonneg (α := ℝ) nX; linarith
  have hDP : D ≤ P := by dsimp only [P]; have := Nat.cast_nonneg (α := ℝ) nX; linarith
  have hdimEq : (∑ j, Fintype.card (J j) : ℕ) = Fintype.card (LayerSamplerAxis I n) := by
    simp only [LayerSamplerAxis, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro j _
    simpa only [PreparedSamplerContinuous, Fintype.card_fin] using
      (allocatedAmbientDimension_eq U b o j).symm
  have hDmod : Fintype.card (Fin nX) + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ nX + m * M := by
    simp only [Fintype.card_fin]
    apply Nat.add_le_add_left
    calc
      _ = ∑ j : Fin m, Fintype.card (L j).Coord := by
        apply Finset.sum_congr rfl
        intro j _
        rw [allocatedLatticeDimension_eq U b o hb bW j]
        exact preparedSampler_axis_card L j
      _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ => hCoord j)
      _ = m * M := by simp
  have hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P := by
    have hh := Nat.cast_le (α := ℝ).mpr (enlargedPreparedCommonSampler_block_sum_le_principal_card L Jalloc)
    rw [Nat.cast_sum] at hh
    exact hh.trans (hd.tuples.trans hDP)
  have hscale : 0 ≤ D + pRadius + 1 := by linarith only [hd.nonneg, hpRadius]
  have hscaleRadius : pRadius ≤ D + pRadius + 1 := by linarith only [hd.nonneg]
  obtain ⟨hr3, hrcoeff⟩ := preparedActualForecast_radius_bounds hm T radius hT hradius
  obtain ⟨hτlog, hτ, _, _, hτinv, _⟩ := preparedEarlySpatialWidth nX hGain
  let transition := scalarSourceTransitionBound
  let Pcap := max 1 (scalarCubePrimitiveEnvelope Empty transition 1 0 1)
  have hPcap : 1 ≤ Pcap := le_max_left _ _
  refine {
    hm := hm
    hDmod := hDmod
    hselected := preparedActualForecastShortSelection_injective («G» := G) B U b S
    selectedNonempty := enlargedPreparedActualForecastShortSelection_nonempty L Jalloc U b S
    D := D, P := P, Pcap := Pcap, pcap := Pcap
    Pscale := D + pRadius + 1, Pbad := Pbad, Ppres := Ppres
    Pτ := gainLog + nX + 8, PK := pRadius, PF := PF, Pκ := Pκ, κ := κ
    hD := hd, hP := hP, hDP := hDP, haxes := hd.axes
    hdim := by rw [hdimEq]; exact hd.axes
    hX := by simp only [Fintype.card_fin]; dsimp only [P]; linarith only [hd.nonneg]
    hblocks := hblocks
    hPcap := hPcap, hpcap := zero_le_one.trans hPcap
    hPcapp := by linarith only [Real.add_one_le_exp Pcap]
    hPscale := hscale, hPbad := hPbad, hPpres := hPpres, hPτ := hτlog
    hPK := hpRadius, hPF := hPF, hPκ := hPκ, hκ := hκ, hκcap := hκcap
    hτ := hτ, hτinv := hτinv.le
    hδslice := by norm_num
    hδsliceInv := by norm_num; linarith only [Real.add_one_le_exp P, hP]
    hR1 := fun a => hRone _, hσ1 := fun a => hσone _
    hsmall := preparedActualForecastShortSelection_small («G» := G) B U b S
    L := transition, hL := scalarSourceTransitionBound_spec.2
    hprimitiveCap := le_max_right _ _
    hB := fun a => enlargedPreparedCommonSamplerBlock_transverse_uniform L Jalloc _ _
    hRinv := fun a => (hRinv _).trans (Real.exp_le_exp.mpr hscaleRadius)
    hslots := ?_
    hBactive := fun a => enlargedPreparedCommonSamplerBlock_four L Jalloc a.val
    forward := forward, hforward := hforward, hforwardBound := hforwardBound
    K := ⟨Real.exp pRadius, Real.exp_nonneg _⟩, hK := hRinv, hKBound := le_rfl
    radius := radius, hr3 := hr3, hradius := hrcoeff
    inverse := inverse, hinverse := hinverse, hchart := hchart
    hbudget := ?_
    hexhaustive := preparedActualForecastShortSelection_exhaustive («G» := G) B U b S }
  · intro a
    have hh := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ
      (layerIntegerPrincipalSlots («G» := G) B a.val.1 a.val.2))).trans (hd.coefficients a.val.1)
    exact hh.trans (by linarith only [hpRadius])
  · intro j
    have hinner : 0 ≤ inverse j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (radius : ℝ) * R j)) :=
      mul_nonneg (hinverse j) (mul_nonneg (by positivity) (mul_nonneg (by positivity) (hR j).le))
    have hrows : (0 : ℝ) ≤ (boundedBooleanJetRows (Fin 1) (j.val + 1)).card := Nat.cast_nonneg _
    have hfactor : (1 : ℝ) ≤
        ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
          (Fintype.card (Finset (Fin 1)) : ℝ) := by
      norm_num only [Fintype.card_finset, Fintype.card_fin, Nat.cast_ofNat, pow_one]
      linarith only [hrows]
    exact (le_mul_of_one_le_left hinner hfactor).trans (hsourceBudget j)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.ActualFixedSpatialSlicedDensityBounds
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped BigOperators NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {X : Type} [Fintype X] [decX : DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (Dmod : ℕ) {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G)
variable (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩)
variable {Tsp : Type} [Fintype Tsp]
variable (spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)) (Wsp Lsp : ℝ)
variable (physicalN : X → ℕ) (τ δslice P Pbad Ppres : ℝ)

namespace ActualFixedSpatialSlicedForecastPath
variable {B U b S hR hσ Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres}
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
private theorem slicedBlock_det_ne_zero (second : Bool) :
    (fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fixedSpatialKernelSliceFrame Wsp Lsp slice.path.normalizedNoise
        slice.kernelLower slice.kernelWidth) second).det ≠ 0 := by
  have hbase : (fixedSpatialKernelBlock spatialEquiv Wsp Lsp slice.path.normalizedNoise second).det ≠ 0 := by
    cases second
    · exact slice.path.detFalse
    · exact slice.path.detTrue
  let w : X → ℝ := fun i => slice.kernelWidth
    (spatialEquiv.symm (if second then Sum.inr (Sum.inl i) else Sum.inl i))
  have hmatrix : fixedSpatialKernelBlock spatialEquiv Wsp Lsp
      (fixedSpatialKernelSliceFrame Wsp Lsp slice.path.normalizedNoise
        slice.kernelLower slice.kernelWidth) second =
      fixedSpatialKernelBlock spatialEquiv Wsp Lsp slice.path.normalizedNoise second * Matrix.diagonal w := by
    ext x i
    rw [fixedSpatialKernelBlock_slice, Matrix.mul_diagonal]
  rw [hmatrix, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero hbase (Finset.prod_ne_zero_iff.mpr (fun i _ => slice.kernelWidth_ne_zero _))

noncomputable def slicedBlockEquiv (second : Bool) : (X → ℝ) ≃L[ℝ] (X → ℝ) :=
  fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
    (fixedSpatialKernelSliceFrame Wsp Lsp slice.path.normalizedNoise
      slice.kernelLower slice.kernelWidth) second (slice.slicedBlock_det_ne_zero second)

theorem density_bounds
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) (hδslice : 0 < δslice) :
    (∀ y, ‖slice.density hBactive y‖ ≤
      (fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) hδslice : ℝ)) ∧
    LipschitzWith (fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
      (slice.slicedBlockEquiv true) hδslice) (slice.density hBactive) := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  have h := fixedSpatialKernelSliceOriginalForecastDensity_bounds B U b hR hσ S
    spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth
    slice.path.detFalse slice.path.detTrue slice.kernelWidth_ne_zero hBactive
    slice.path.lower slice.path.width hδslice slice.path.hwidth slice.path.hlower
    slice.path.sample slice.path.hs
  refine ⟨?_, h.2⟩
  intro y
  change ‖fixedSpatialKernelSliceOriginalForecastDensity B U b S
    spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth
    slice.path.detFalse slice.path.detTrue slice.kernelWidth_ne_zero hBactive
    slice.path.lower slice.path.width slice.path.sample y‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (h.1 y).1]
  exact (h.1 y).2

theorem density_active_support
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val)) (hδslice : 0 < δslice)
    (y : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ)))
    (hy : slice.density hBactive y ≠ 0)
    (a : Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) :
    |y.2 a| ≤ 3 := by
  cases Subsingleton.elim decX (Classical.decEq X)
  let := Classical.decEq X
  have hnorm : ‖y.2‖ ≤ 2 := by
    by_contra! h
    exact hy (fixedSpatialKernelSliceOriginalForecastDensity_zero_of_active_norm_gt_two
      B U b hR hσ S spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth
      slice.path.detFalse slice.path.detTrue slice.kernelWidth_ne_zero hBactive
      slice.path.lower slice.path.width hδslice slice.path.hwidth slice.path.hlower
      slice.path.sample slice.path.hs slice.path.hcontained y h)
  have hcoord : |y.2 a| ≤ ‖y.2‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.2 a
  linarith

omit [Fintype Tsp] in

theorem slicedBlock_inverse_bounds {v : ℝ} (hv : 0 ≤ v)
    (hwidth : ∀ g, Real.exp (-v) ≤ slice.kernelWidth g) :
    inverseJacobian (slice.slicedBlockEquiv true) ≤
        Real.exp (P + (Fintype.card X + 1) * v) ∧
      ‖(slice.slicedBlockEquiv false).symm.toContinuousLinearMap‖ ≤
        Real.exp (P + (Fintype.card X + 1) * v) := by
  have hj := fixedSpatialKernelBlockEquiv_slice_inverseJacobian_le
    spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth true
    slice.path.detTrue (slice.slicedBlock_det_ne_zero true) (Real.exp_pos (-v)) hwidth
  have hi := fixedSpatialKernelBlockEquiv_slice_inverse_norm_le
    spatialEquiv Wsp Lsp slice.path.normalizedNoise slice.kernelLower slice.kernelWidth false
    slice.path.detFalse (slice.slicedBlock_det_ne_zero false) (Real.exp_pos (-v)) hwidth
  have hexp : (Real.exp (-v))⁻¹ = Real.exp v := by rw [Real.exp_neg, inv_inv]
  rw [hexp] at hj hi
  constructor
  · calc
      _ ≤ Real.exp v ^ Fintype.card X * inverseJacobian
          (fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp slice.path.normalizedNoise true slice.path.detTrue) := hj
      _ ≤ Real.exp v ^ Fintype.card X * Real.exp P :=
        mul_le_mul_of_nonneg_left slice.path.hjac (pow_nonneg (Real.exp_nonneg _) _)
      _ = Real.exp (P + Fintype.card X * v) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith)
  · calc
      _ ≤ Real.exp v * ‖(fixedSpatialKernelBlockEquiv spatialEquiv Wsp Lsp
          slice.path.normalizedNoise false slice.path.detFalse).symm.toContinuousLinearMap‖ := hi
      _ ≤ Real.exp v * Real.exp P := mul_le_mul_of_nonneg_left slice.path.hinverse (Real.exp_nonneg _)
      _ = Real.exp (P + v) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [show (0 : ℝ) ≤ Fintype.card X from Nat.cast_nonneg _])

theorem density_uniform_budget
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (hP : 1 ≤ P) (hδslice : 0 < δslice) (hδinv : δslice⁻¹ ≤ Real.exp P)
    (hX : (Fintype.card X : ℝ) ≤ P)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ P)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ P)
    {v : ℝ} (hv : 0 ≤ v) (hwidth : ∀ g, Real.exp (-v) ≤ slice.kernelWidth g) :
    let Ps := P + (Fintype.card X + 1) * v
    (fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) hδslice : ℝ) + 1 ≤
        Real.exp (forecastOriginalSmoothBudget m Ps) ∧
      (fixedSpatialOriginalForecastLip B (slice.slicedBlockEquiv false)
        (slice.slicedBlockEquiv true) hδslice : ℝ) ≤ Real.exp (forecastOriginalSmoothBudget m Ps) ∧
      (∀ y, ‖slice.density hBactive y‖ ≤ Real.exp (forecastOriginalSmoothBudget m Ps)) ∧
      LipschitzWith (Real.toNNReal (Real.exp (forecastOriginalSmoothBudget m Ps)))
        (slice.density hBactive) := by
  intro Ps
  have hPPs : P ≤ Ps := by
    dsimp only [Ps]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hv)
  obtain ⟨hjac, hinverse⟩ := slice.slicedBlock_inverse_bounds hv hwidth
  obtain ⟨hcap, hlip⟩ := fixedSpatialOriginalForecast_uniform_budget B
    (slice.slicedBlockEquiv false) (slice.slicedBlockEquiv true) (hP.trans hPPs) hδslice
    (hδinv.trans (Real.exp_le_exp.mpr hPPs)) (hX.trans hPPs)
    (haxes.trans hPPs) (hblocks.trans hPPs) hjac hinverse
  obtain ⟨hbound, hlipschitz⟩ := slice.density_bounds hBactive hδslice
  refine ⟨hcap, hlip, fun y => (hbound y).trans (by linarith), ?_⟩
  apply hlipschitz.weaken
  exact NNReal.coe_le_coe.mp (by simpa only [Real.coe_toNNReal _ (Real.exp_nonneg _)] using hlip)

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.FixedSpatialSliceNativeAmbientRationalComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} {X : Type} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Principal" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (lowerSlice widthSlice : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω → Sigma (AllocatedCongruenceRankOutput X Eout
    (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable {Tgeo : Type*} [Fintype Tgeo]
variable (e : G ≃ X ⊕ (X ⊕ Tgeo)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
variable (lowerG widthG : G → ℝ)
variable (hwGne : ∀ g, widthG g ≠ 0)
variable (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
  4 ≤ Fintype.card (B a.val))
local notation "density" => fixedSpatialKernelSliceOriginalForecastDensity B U basis S e rootBudget
  rootLength z lowerG widthG h0 h1 hwGne hB lowerSlice widthSlice sample
local notation "κ" => ((forecastGeometricJacobian (X := X) (I := I) U basis R S.value gridVolume τ : ℝ) : ℂ)

include hR hσ ν hcompact hlattice in
theorem fixedSpatialSliceNativeAmbientMean_comparison
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {δP : ℝ} (hδP : 0 < δP)
    (hwP : ∀ a p, δP ≤ widthSlice a p) (hlP : ∀ a p, 0 ≤ lowerSlice a p)
    (hwidthP : ∀ a p, |lowerSlice a p| + |widthSlice a p| ≤ 1)
    (hlG : ∀ g, 0 ≤ lowerG g) (hwG : ∀ g, 0 ≤ widthG g)
    (hcontainedG : ∀ g, lowerG g + widthG g ≤ 1)
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget) (hz : ∀ a, |z a| ≤ 1)
    (hτ : 0 < τ) (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : Wtest.modulus ∣ q) (hcover : Wtest.cover ∣ q) (hV : 0 < gridVolume)
    {Findex : Type} [Fintype Findex] {pf cf : ℝ} {Lf : ℝ≥0}
    (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : Findex → ℂ) (δ : ℝ)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hmem : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample xref
        active Y N gridVolume base physicalN τ o hb bW poly hmem u -
        ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hmem : ∀ j d, coefficients (poly j) d ∈ U j)
    {P E Rrank M : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hX : (Fintype.card X : ℝ) ≤ P) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ P)
    (hLip : ((Lw * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hcoverF : ∀ i, ((Wtest.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp P)
    (hmodF : ∀ i, ((Wtest.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp P)
    (hmass : ∑ i, ‖c i‖ ≤ M)
    (hlarge : ∀ i, Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
    (hRrank : Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
      Rrank (U j) (poly j)) :
    ‖(𝔼 u ∈ integerBox physicalN, Wtest.eval physicalN poly u *
        (κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample xref
          active Y N gridVolume base physicalN τ o hb bW poly hmem u)) -
      forecastJointOriginalGridMean U basis S.value hm law active
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) xref)
        Y N q hq gridVolume density
        (Wtest.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
          (fun a => (base a : ℝ) / physicalN a) τ)
        (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
        (forecastJointGridScale U basis R S.value physicalN τ)‖ ≤
      2 * δ + M * Real.exp (-E) := by
  have hdensity := (fixedSpatialKernelSliceOriginalForecastDensity_bounds B U basis hR hσ S
    e rootBudget rootLength z lowerG widthG h0 h1 hwGne hB lowerSlice widthSlice
    hδP hwP hlP sample hs).2.continuous
  have hN (i : X) : 0 < physicalN i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  have hsupport := fixedSpatialKernelSliceOriginalForecastDensity_zero_of_norm_gt_two
    B U basis hR hσ S e rootBudget rootLength z lowerG widthG h0 h1 hwGne hB
    lowerSlice widthSlice hδP hwP hlP sample hs hwidthP hW hL hsize hz hlG hwG hcontainedG
  have hhaar := forecastLawNativeHaarMean_eq_jointMean B U basis S law density sample xref
    active Y N gridVolume base physicalN τ o hb bW Wtest ν hR hσ hs hσ1
    r hr hr3 hradius C hC hchart hbudget hdensity hsupport hN hτ hmargin hbase
    q hq hm hperiod hcover hV
  have h := forecastLawDensityPhysicalTarget_ambientHaarComparison B U basis S law density selected sample xref
    active Y N gridVolume base physicalN τ o hb bW ν hdensity.measurable Wtest F c κ δ
    (dvd_trans hcover hq) happrox poly hp hmem hP hE hX hdim hLip hcoverF hmodF hmass
    hlarge hRrank hrank
  simp_rw [mul_assoc, integral_const_mul] at h
  rw [← Finset.mul_expect, hhaar] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G : Type*} {X : Type} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Principal" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (lowerSlice widthSlice : ∀ a : {a : LayerSamplerAxis I n //
  ¬allocatedShortAxis (I := I) U basis S.value a},
  B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (xref : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω → Sigma (AllocatedCongruenceRankOutput X Eout
    (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
variable [hlattice : ∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
variable [hcompact : CompactSpace (EuclideanJetLayers U (fun _ : Fin m => Unit))]
variable {Tgeo : Type*} [Fintype Tgeo]
variable (e : G ≃ X ⊕ (X ⊕ Tgeo)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
variable (lowerG widthG : G → ℝ)
variable (hwGne : ∀ g, widthG g ≠ 0)
variable (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
variable (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
  4 ≤ Fintype.card (B a.val))
local notation "density" => fixedSpatialKernelSliceOriginalForecastDensity B U basis S e rootBudget
  rootLength z lowerG widthG h0 h1 hwGne hB lowerSlice widthSlice sample
local notation "κ" => ((forecastGeometricJacobian (X := X) (I := I) U basis R S.value gridVolume τ : ℝ) : ℂ)

include hR hσ ν hcompact hlattice in
theorem fixedSpatialSliceNativeAmbientRationalMean_comparison
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {δP : ℝ} (hδP : 0 < δP)
    (hwP : ∀ a p, δP ≤ widthSlice a p) (hlP : ∀ a p, 0 ≤ lowerSlice a p)
    (hwidthP : ∀ a p, |lowerSlice a p| + |widthSlice a p| ≤ 1)
    (hlG : ∀ g, 0 ≤ lowerG g) (hwG : ∀ g, 0 ≤ widthG g)
    (hcontainedG : ∀ g, lowerG g + widthG g ≤ 1)
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget) (hz : ∀ a, |z a| ≤ 1)
    (hτ : 0 < τ) (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : Wtest.modulus ∣ q) (hcover : Wtest.cover ∣ q) (hV : 0 < gridVolume)
    {Findex : Type} [Fintype Findex] {pf cf : ℝ} {Lf : ℝ≥0}
    (F : Findex → NormalizedPolynomialTwist X (Σ j, J j) pf cf Lf)
    (c : Findex → ℂ) (δ : ℝ)
    (happrox : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hmem : ∀ j d, coefficients (poly j) d ∈ U j) (u : X → ℤ),
      ‖κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample xref
        active Y N gridVolume base physicalN τ o hb bW poly hmem u -
        ∑ i, c i * (F i).eval physicalN poly u‖ ≤ δ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (fun _ => 1) (j.val + 1) (poly j))
    (hmem : ∀ j d, coefficients (poly j) d ∈ U j)
    {P E Rrank M : ℝ} (hP : 0 ≤ P) (hE : 0 ≤ E)
    (hX : (Fintype.card X : ℝ) ≤ P) (hdim : (Fintype.card (Σ j, J j) : ℝ) ≤ P)
    (hLip : ((Lw * max 1 (Real.toNNReal cf) + Lf * max 1 (Real.toNNReal cw) : ℝ≥0) : ℝ) ≤ Real.exp P)
    (hcoverF : ∀ i, ((Wtest.cover * (F i).cover : ℕ) : ℝ) ≤ Real.exp P)
    (hmodF : ∀ i, ((Wtest.modulus * (F i).modulus : ℕ) : ℝ) ≤ Real.exp P)
    (hmass : ∑ i, ‖c i‖ ≤ M)
    (hlarge : ∀ i, Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ (physicalN i : ℝ))
    (hRrank : Real.exp ((max P E + nativeForecastAmbientExponent m) ^
      nativeForecastAmbientExponent m) ≤ Rrank)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun i => (physicalN i : ℝ))
      Rrank (U j) (poly j))
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D Pdecay δgrid : ℝ} (hD : 0 ≤ D)
    (hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-Pdecay))
    (hδgrid : 0 ≤ δgrid) (hδgrid1 : δgrid ≤ 1)
    (hmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) /
      forecastJointGridScale U basis R S.value physicalN τ j ≤ δgrid) :
    let frame := fixedSpatialKernelSliceFrame rootBudget rootLength z lowerG widthG
    let h0slice := fixedSpatialKernelBlock_slice_det_ne_zero e rootBudget rootLength z
      lowerG widthG false h0 hwGne
    let h1slice := fixedSpatialKernelBlock_slice_det_ne_zero e rootBudget rootLength z
      lowerG widthG true h1 hwGne
    let Cgrid := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame true h1slice) hδP
    let Lgrid := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame false h0slice)
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame true h1slice) hδP
    let Kgrid := Lw * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let grid := forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) xref
    let test := Wtest.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / physicalN a) τ
    ‖(𝔼 u ∈ integerBox physicalN, Wtest.eval physicalN poly u *
        (κ * forecastLawDensityPhysicalTarget B U basis S law density selected sample xref
          active Y N gridVolume base physicalN τ o hb bW poly hmem u)) -
      (∑' g, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast law active grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
          ∫ y, test g (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      (2 * δ + M * Real.exp (-E)) +
        forecastJointGridError (Fintype.card Out)
          (Fintype.card (X ⊕ AllocatedActiveIntegerAxis U basis S.value))
          (Fintype.card (Σ j, I j)) cutoff D Lgrid Cgrid Kgrid δgrid := by
  intro frame h0slice h1slice Cgrid Lgrid Kgrid grid test
  have hamb := fixedSpatialSliceNativeAmbientMean_comparison B U basis hR hσ S law
    lowerSlice widthSlice sample xref active Y N gridVolume base physicalN τ o hb bW
    Wtest ν e rootBudget rootLength z lowerG widthG hwGne h0 h1 hB
    hs hδP hwP hlP hwidthP hlG hwG hcontainedG hσ1 r hr hr3 hradius
    C hC hchart hbudget hW hL hsize hz hτ hmargin hbase q hq hm hperiod hcover hV
    F c δ happrox poly hp hmem hP hE hX hdim hLip hcoverF hmodF hmass
    hlarge hRrank hrank
  have hN (i : X) : 0 < physicalN i := by
    exact_mod_cast (Real.exp_pos _).trans_le (hlarge i)
  have hgrid := fixedSpatialSliceNativeJointGridMean_comparison B U basis hR hσ S
    hb o bW Wtest e rootBudget rootLength z h0 h1 lowerG widthG hwGne
    hlG hwG hcontainedG hB lowerSlice widthSlice hδP hwP hlP hwidthP
    hW hL hsize hz sample hs hm τ base physicalN xref law active Y N q hq hperiod hcover
    gridVolume hV.ne' (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
    (forecastJointGridScale U basis R S.value physicalN τ)
    (forecastJointGridScale_pos U basis hR S.value physicalN hN hτ)
    cutoff hcutoff hD hPdecay hdecay hδgrid hδgrid1 hmesh
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hamb hgrid)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedActualSlicedForecastSetup
noncomputable section
namespace OAI

section

namespace Erdos3

theorem modularInitialRankStrength_eq_forecast (s D : ℕ) :
    modularInitialRankStrength s D = modularForecastRankConstant s D := by
  unfold modularInitialRankStrength modularForecastRankConstant
  rw [show 2 * s = s + s by omega, pow_add]
  ring

theorem modularInitialBlockCount_forecast_threshold {s D d : ℕ}
    (hs : 0 < s) (hd : d ≤ D) :
    ⌈2 * ((modularForecastRankConstant s D : ℝ) + d + 10) /
      modularRankSmallBallExponent s⌉₊ ≤ modularInitialBlockCount s D := by
  apply (Nat.ceil_mono ?_).trans (modularInitialBlockCount_threshold hs D)
  rw [modularInitialRankStrength_eq_forecast]
  apply div_le_div_of_nonneg_right _ (modularRankSmallBallExponent_pos s).le
  have hreal : (d : ℝ) ≤ D := Nat.cast_le.mpr hd
  linarith

theorem modularInitialAllocation_forecast_parameters {s D d : ℕ}
    (hs : 0 < s) (hd : d ≤ D) :
    0 ≤ (modularForecastRankConstant s D : ℝ) ∧
      ⌈2 * ((modularForecastRankConstant s D : ℝ) + d + 10) /
        modularRankSmallBallExponent s⌉₊ ≤ modularInitialBlockCount s D ∧
      ((d + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent s (modularForecastRankConstant s D : ℝ) :=
  ⟨Nat.cast_nonneg _, modularInitialBlockCount_forecast_threshold hs hd,
    modularForecastRankConstant_dimension s D d hd⟩

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A]
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

noncomputable def actualSlicedForecastDensityBudget (v : ℝ) : ℝ :=
  Real.exp (forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * v))

noncomputable def actualSlicedForecastDecayBudget : ℝ :=
  Real.exp ((s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m)

structure ActualFixedSpatialSlicedForecastNumerics where
  T : ℕ
  hT : 0 < T
  δ : ℝ
  hδ : 0 < δ
  Hchild : ℕ
  v : ℝ
  hv : 0 ≤ v
  Ptail : ℝ
  Ctail : ℝ
  hPtail : 1 ≤ Ptail
  hprimitive : s.Pcap ≤ Ptail
  hCtail : 0 ≤ Ctail
  Cactual : ℝ
  δout : ℝ
  Q : ℝ
  Nt : ℝ
  Vt : ℝ
  Ct : ℝ
  Ht : ℝ
  Lt : ℝ≥0
  hCactual : 0 ≤ Cactual
  hδout : 0 < δout
  hQ : 0 ≤ Q
  hCt : 0 ≤ Ct
  hnumerics : ∀ q : ℕ, 0 < q → q ≤ T →
    forecastInactiveSlicedSiteNumerics (G := G) B (R := R) selected q Hchild
      δ (Ptail * T) Cactual δout Q Nt Vt Ct Ht Lt
  htailactual : ∀ a,
    let degree := (selected a).1.val + 1
    let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
      (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
    let torus := blockTorusFactor (Fintype.card Empty) degree
      (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
    let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
    let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
      (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
      (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
    max (cutoff : ℝ)
      (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail
  Pnative : ℝ
  massLog : ℝ
  capLog : ℝ
  E : ℝ
  hPnative : 0 ≤ Pnative
  hperiod : (T : ℝ) * Vt ^ Fintype.card A ≤ Real.exp Pnative
  hfactor : (actualSlicedForecastDensityBudget s v + Fintype.card A * (Lt : ℝ)) *
    max (8 / τ) 1 ≤ Real.exp Pnative
  hcoord : ((s.K * ∑ j, s.forward j * Fintype.card (J j) : ℝ≥0) : ℝ) ≤ Real.exp Pnative
  hcut : (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
    (2 * s.radius)) * (s.K * ∑ j, s.forward j * Fintype.card (J j)) : ℝ≥0) : ℝ) ≤ Real.exp Pnative
  hmass : s.κ * (2 * actualSlicedForecastDensityBudget s v *
    ((T : ℝ) ^ (Dmod + 1) * Ct ^ Fintype.card A)) ≤ Real.exp massLog
  herror : s.κ * (actualSlicedForecastDensityBudget s v *
    (Ctail ^ Fintype.card A * (actualSlicedForecastDecayBudget s / T) +
      (T : ℝ) ^ (Dmod + 1) * δout)) ≤ Real.exp (-E)
  hcap : s.κ * actualSlicedForecastDensityBudget s v * Ctail ^ Fintype.card A *
    (1 + actualSlicedForecastDecayBudget s) ≤ Real.exp capLog

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A]
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

theorem exists_actualFixedSpatialSlicedForecastNumerics
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail D p v w vchild E Pspatial Pcoord Pcut : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : s.Pcap ≤ Ptail) (hD : 1 ≤ D) (hp : 0 ≤ p)
    (hv : 0 ≤ v) (hw : 0 ≤ w) (hvc : 0 ≤ vchild) (hE : 0 ≤ E)
    (hsp : 0 ≤ Pspatial) (hco : 0 ≤ Pcoord) (hcu : 0 ≤ Pcut)
    (hcard : (Fintype.card A : ℝ) ≤ D) (hPp : Ptail ≤ Real.exp p)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hR : ∀ a, 0 < R (selected a).1)
    (hdegree : ∀ a, (((selected a).1.val + 1 : ℕ) : ℝ) ≤ D)
    (htail : ((layerTailDegree m + 1 : ℕ) : ℝ) ≤ D)
    (hb : ∀ a, (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩) : ℝ) ≤ D)
    (hRv : ∀ a, R (selected a).1 ≤ Real.exp v)
    (hRi : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp v)
    (hcoeff : ∀ a, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1)) : ℝ) ≤ Real.exp v)
    (hspatial : max (8 / τ) 1 ≤ Real.exp Pspatial)
    (hcoord : ((s.K * ∑ j, s.forward j * Fintype.card (J j) : ℝ≥0) : ℝ) ≤ Real.exp Pcoord)
    (hcut : (((Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * s.radius)) * (s.K * ∑ j, s.forward j * Fintype.card (J j)) : ℝ≥0) : ℝ) ≤ Real.exp Pcut) :
    let Psm := forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * kernelV)
    let tailLog := slicedFixedUniformSiteLog m (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0
    let Pin := D * tailLog
    let Pdec := (s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + s.Pκ + Psm) + 3
    let Esite := E + s.Pκ + Psm + 1 + ((Dmod + 1 : ℕ) : ℝ) * V
    let pAll := p + V + slicedFixedZeroGeometryLog D v w V vchild
    let Q := slicedFixedUniformSiteLog m pAll (slicedFixedUniformAccuracyLog m D pAll Esite)
    let O := siteExponentialOutputLog 1 Q
    let Pnative := (V + D * O) + (Psm + D + O + 1 + Pspatial) + Pcoord + Pcut + 1
    let Pmass := Psm + ((Dmod + 1 : ℕ) : ℝ) * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    ∃ nu : ActualFixedSpatialSlicedForecastNumerics s,
      nu.δ = δ ∧ nu.Hchild = Hchild ∧ nu.v = kernelV ∧ nu.Ptail = Ptail ∧ nu.E = E ∧
      nu.Pnative = Pnative ∧ nu.massLog = s.Pκ + Pmass ∧ nu.capLog = s.Pκ + Pcap ∧
      nu.Ctail = Real.exp tailLog ∧ (nu.T : ℝ) ≤ Real.exp V ∧
      0 ≤ nu.massLog ∧ 0 ≤ nu.capLog := by
  let _ : DecidableEq X := inferInstance
  intro Psm tailLog Pin Pdec V Esite pAll Q O Pnative Pmass Pcap
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hPs : 0 ≤ s.P := zero_le_one.trans s.hP
  have hBad := s.hPbad
  have hPres := s.hPpres
  have hsm : 0 ≤ Psm := (forecastOriginalSmoothBudget_bounds m (by positivity)).1
  have hEtotal : 0 ≤ E + s.Pκ := add_nonneg hE s.hPκ
  have htailLog : 0 ≤ tailLog := slicedFixedUniformSiteLog_nonneg m
    (add_nonneg hp (slicedFixedZeroGeometryLog_nonneg hD0 hv hw (le_refl 0) hvc)) (le_refl 0)
  have hPin : 0 ≤ Pin := mul_nonneg hD0 htailLog
  have hPdec : 0 ≤ Pdec := by dsimp [Pdec]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  obtain ⟨_, _, hEs, hpAll, hQ, hO, hN, htailBound, T, δout, hT, hTv,
      hδout, hδout1, hδoutE, _, hcapBound, hmassBound, hfactorBound, hcoordBound,
      hcutBound, herrorBound⟩ :=
    exists_forecast_sliced_early_approximation_budget m Dmod (Dmod + 1)
      hD0 hp (add_nonneg hp hV) hv hw hvc hsm hsm s.hPbad s.hPpres hEtotal hsp hco hcu
  have hPsite := forecastSlicedPrimitiveEnvelope_mul_cutoff s.L hT hPtail
    (s.hprimitiveCap.trans hprimitive) hPp hTv
  have hnum := forecastInactiveSlicedSiteNumerics_of_primitive_uniform_budgets
    B selected T Hchild δ (Ptail * T) δout D (p + V) Esite v w V vchild
    hδ hPsite.1 hδout hD (add_nonneg hp hV) hEs hv hw hV hvc hcard hPsite.2.2.1
    hδoutE hδw hTv hchild hR hdegree htail hb hRv hRi hcoeff
  have htailActual := forecastInactiveSlicedTailCap_of_primitive_uniform_budgets
    B selected Hchild δ Ptail D p v w vchild hδ hPtail hD hp hv hw hvc hcard hPp
    hδw hchild hR hdegree htail hb hRv hRi hcoeff
  have hI : (Real.exp tailLog) ^ Fintype.card A ≤ Real.exp Pin := htailBound _ hcard
  have hperiod : (T : ℝ) * (Real.exp O) ^ Fintype.card A ≤ Real.exp Pnative := by
    have hao : (Fintype.card A : ℝ) * O ≤ D * O := mul_le_mul_of_nonneg_right hcard hO
    calc
      _ ≤ Real.exp V * (Real.exp O) ^ Fintype.card A :=
        mul_le_mul_of_nonneg_right hTv (by positivity)
      _ = Real.exp (V + (Fintype.card A : ℝ) * O) := by
        rw [← Real.exp_nat_mul]
        exact (Real.exp_add V _).symm
      _ ≤ Real.exp Pnative := Real.exp_le_exp.mpr (by dsimp [Pnative]; linarith)
  let Hbudget : ℝ := actualSlicedForecastDensityBudget s kernelV
  have hHb : Hbudget = Real.exp Psm := rfl
  have hH : 0 ≤ Hbudget := by rw [hHb]; positivity
  let Lsp : ℝ≥0 := ⟨max (8 / τ) 1, le_trans zero_le_one (le_max_right _ _)⟩
  have hfac := (hfactorBound (Fintype.card A) 0 ⟨Hbudget, hH⟩ Lsp hcard
    (by simpa only [Nat.cast_zero] using Real.exp_nonneg _) (le_of_eq hHb) hspatial).2
  change (Hbudget + (Fintype.card A : ℝ) * Real.exp O) * max (8 / τ) 1 ≤ Real.exp Pnative at hfac
  have hm := hmassBound (Fintype.card A) Hbudget hcard hH (le_of_eq hHb)
  have he := herrorBound Hbudget ((Real.exp tailLog) ^ Fintype.card A) (Real.exp Pdec)
    hH (Real.exp_nonneg _) (le_of_eq hHb) hI le_rfl
  have hc := hcapBound Hbudget (Real.exp Pdec) hH (le_of_eq hHb) (Real.exp_nonneg _) le_rfl
  let nu : ActualFixedSpatialSlicedForecastNumerics s := {
    T := T, hT := hT, δ := δ, hδ := hδ, Hchild := Hchild, v := kernelV, hv := hk,
    Ptail := Ptail, Ctail := Real.exp tailLog, hPtail := hPtail, hprimitive := hprimitive,
    hCtail := Real.exp_nonneg _, Cactual := Real.exp (slicedFixedUniformSiteLog m pAll 0),
    δout := δout, Q := Q, Nt := Real.exp O, Vt := Real.exp O, Ct := Real.exp O,
    Ht := Real.exp pAll, Lt := ⟨Real.exp O, Real.exp_nonneg _⟩,
    hCactual := Real.exp_nonneg _, hδout := hδout, hQ := hQ, hCt := Real.exp_nonneg _,
    hnumerics := hnum.2.2, htailactual := htailActual,
    Pnative := Pnative, massLog := s.Pκ + Pmass, capLog := s.Pκ + Pcap, E := E,
    hPnative := hN, hperiod := hperiod,
    hfactor := hfac,
    hcoord := hcoord.trans hcoordBound, hcut := hcut.trans hcutBound,
    hmass := by
      have hm' : 2 * Hbudget * ((T : ℝ) ^ (Dmod + 1) * (Real.exp O) ^ Fintype.card A) ≤ Real.exp Pmass := by
        simpa only [Real.exp_nat_mul] using hm
      calc
        _ ≤ Real.exp s.Pκ * Real.exp Pmass :=
          mul_le_mul s.hκcap hm' (by positivity) (Real.exp_nonneg _)
        _ = _ := (Real.exp_add _ _).symm,
    herror := by
      change s.κ * (Hbudget * ((Real.exp tailLog) ^ Fintype.card A * (Real.exp Pdec / T) +
        (T : ℝ) ^ (Dmod + 1) * δout)) ≤ Real.exp (-E)
      calc
        _ ≤ Real.exp s.Pκ * Real.exp (-(E + s.Pκ)) :=
          mul_le_mul s.hκcap he (by positivity) (Real.exp_nonneg _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring,
    hcap := by
      change s.κ * Hbudget * (Real.exp tailLog) ^ Fintype.card A * (1 + Real.exp Pdec) ≤ _
      have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hH) (by positivity : 0 ≤ 1 + Real.exp Pdec)
      calc
        _ = s.κ * (Hbudget * (Real.exp tailLog) ^ Fintype.card A * (1 + Real.exp Pdec)) := by ring
        _ ≤ Real.exp s.Pκ * Real.exp Pcap :=
          mul_le_mul s.hκcap (hi.trans hc) (by positivity) (Real.exp_nonneg _)
        _ = _ := (Real.exp_add _ _).symm }
  refine ⟨nu, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hTv, ?_, ?_⟩
  · change 0 ≤ s.Pκ + Pmass
    have hκ := s.hPκ
    dsimp only [Pmass]
    positivity
  · change 0 ≤ s.Pκ + Pcap
    have hκ := s.hPκ
    dsimp only [Pcap]
    positivity

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A]
variable {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
variable {τ δslice : ℝ}

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)

theorem exists_actualFixedSpatialSlicedForecastNumerics_from_setup
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail p w vchild E : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : s.Pcap ≤ Ptail) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hvc : 0 ≤ vchild) (hE : 0 ≤ E)
    (hPp : Ptail ≤ Real.exp p)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hR : ∀ j, 0 < R j) :
    let D := s.slicedGeometryDimension
    let v := s.slicedGeometryRadiusLog
    let Pspatial := s.Pτ + 8
    let Pcoord := s.PK + s.PF + s.D
    let Pcut := s.PK + s.PF + 2 * s.D + normalizedSiteCutoffBound + 1
    let Psm := forecastOriginalSmoothBudget m (s.P + (Fintype.card X + 1) * kernelV)
    let tailLog := slicedFixedUniformSiteLog m (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0
    let Pin := D * tailLog
    let Pdec := (s.Pbad + s.Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    let V := Pin + Pdec + (E + s.Pκ + Psm) + 3
    let Esite := E + s.Pκ + Psm + 1 + ((Dmod + 1 : ℕ) : ℝ) * V
    let pAll := p + V + slicedFixedZeroGeometryLog D v w V vchild
    let Q := slicedFixedUniformSiteLog m pAll (slicedFixedUniformAccuracyLog m D pAll Esite)
    let O := siteExponentialOutputLog 1 Q
    let Pnative := (V + D * O) + (Psm + D + O + 1 + Pspatial) + Pcoord + Pcut + 1
    let Pmass := Psm + ((Dmod + 1 : ℕ) : ℝ) * V + D * O + 1
    let Pcap := Psm + Pin + Pdec + 1
    ∃ nu : ActualFixedSpatialSlicedForecastNumerics s,
      nu.δ = δ ∧ nu.Hchild = Hchild ∧ nu.v = kernelV ∧ nu.Ptail = Ptail ∧ nu.E = E ∧
      nu.Pnative = Pnative ∧ nu.massLog = s.Pκ + Pmass ∧ nu.capLog = s.Pκ + Pcap ∧
      nu.Ctail = Real.exp tailLog ∧ (nu.T : ℝ) ≤ Real.exp V ∧
      0 ≤ nu.massLog ∧ 0 ≤ nu.capLog := by
  intro D v Pspatial Pcoord Pcut
  obtain ⟨hD, hcard, hdegree, htail, hblocks, hv, hRselected, hRv, hRi, hcoeff⟩ :=
    ActualFixedSpatialForecastSetup.sliced_primitive_geometry_bounds
      (B := B) (U := U) (b := b) (S := S) (X := X) (Eout := Eout) s hR
  have hPK := s.hPK
  have hPF := s.hPF
  have hD0 := s.hD.nonneg
  have hPτ := s.hPτ
  have hsp : 0 ≤ Pspatial := by dsimp [Pspatial]; positivity
  have hco : 0 ≤ Pcoord := by dsimp [Pcoord]; positivity
  have hcu : 0 ≤ Pcut := by dsimp [Pcut]; positivity
  have hspatial : max (8 / τ) 1 ≤ Real.exp Pspatial := by
    exact_mod_cast s.sliced_spatial_coordinate_bound
  obtain ⟨hcoord, hcut⟩ := s.sliced_ambient_coordinate_cutoff_bounds
  exact exists_actualFixedSpatialSlicedForecastNumerics s δ Hchild kernelV Ptail D p v w vchild E
    Pspatial Pcoord Pcut hδ hk hPtail hprimitive hD hp hv hw hvc hE hsp hco hcu
    hcard hPp hδw hchild hRselected hdegree htail hblocks hRv hRi hcoeff hspatial hcoord hcut

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

noncomputable def actualSlicedForecastModelCapLog (m Dmod cardX : ℕ)
    (P Pscale Pbad Ppres Pκ kernelV p w vchild : ℝ) : ℝ :=
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let v := P + Pscale
  let Psm := forecastOriginalSmoothBudget m (P + (cardX + 1) * kernelV)
  let tailLog := slicedFixedUniformSiteLog m
    (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0
  let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
  Pκ + (Psm + D * tailLog + Pdec + 1)

noncomputable def actualSlicedForecastModelPeriodLog (m Dmod cardX : ℕ)
    (P Pscale Pbad Ppres Pκ kernelV p w vchild E : ℝ) : ℝ :=
  let D := P + (layerTailDegree m + 1 : ℕ) + 1
  let v := P + Pscale
  let Psm := forecastOriginalSmoothBudget m (P + (cardX + 1) * kernelV)
  let tailLog := slicedFixedUniformSiteLog m
    (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0
  let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
  D * tailLog + Pdec + (E + Pκ + Psm) + 3

theorem actualSlicedForecastModelPrecision
    {m : ℕ} {G : Type} [Fintype G]
    {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
    {J : Fin m → Type} [∀ j, Fintype (J j)]
    {U : ∀ j, Submodule ℝ (J j → ℝ)}
    {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
    {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
    {X : Type} [Fintype X] [DecidableEq X]
    {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
    {A : Type} [Fintype A]
    {Dmod : ℕ} {selected : A → Σ j : Fin m, Fin (n j)}
    {τ δslice : ℝ}
    (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
      B U b S Dmod selected τ δslice)
    (δ : ℝ) (Hchild : ℕ) (kernelV Ptail p w vchild localCap : ℝ)
    (hδ : 0 < δ) (hk : 0 ≤ kernelV) (hPtail : 1 ≤ Ptail)
    (hprimitive : s.Pcap ≤ Ptail) (hp : 0 ≤ p) (hw : 0 ≤ w)
    (hvc : 0 ≤ vchild) (hPp : Ptail ≤ Real.exp p)
    (hδw : δ⁻¹ ≤ Real.exp w) (hchild : (Hchild : ℝ) ≤ Real.exp vchild)
    (hR : ∀ j, 0 < R j) :
    let capLog := actualSlicedForecastModelCapLog m Dmod (Fintype.card X)
      s.P s.Pscale s.Pbad s.Ppres s.Pκ kernelV p w vchild
    let pForecast := max 0 (max localCap capLog)
    0 ≤ pForecast ∧ localCap ≤ pForecast ∧
      ∀ {u : ℝ}, 0 ≤ u →
        let E := 2 * u + 4 * pForecast + 12
        0 ≤ E ∧ 0 ≤ u + 2 * pForecast + 1 ∧
        ∃ q : ActualFixedSpatialSlicedForecastNumerics s,
          q.δ = δ ∧ q.Hchild = Hchild ∧ q.v = kernelV ∧ q.Ptail = Ptail ∧
          q.E = E ∧ q.capLog = capLog ∧ q.capLog ≤ pForecast ∧
          0 ≤ q.massLog ∧ 0 ≤ q.capLog ∧
          Real.exp q.capLog ≤ Real.exp pForecast ∧
          (q.T : ℝ) ≤ Real.exp (actualSlicedForecastModelPeriodLog
            m Dmod (Fintype.card X) s.P s.Pscale s.Pbad s.Ppres s.Pκ
            kernelV p w vchild E) := by
  intro capLog pForecast
  have hpf : 0 ≤ pForecast := le_max_left _ _
  have hlocal : localCap ≤ pForecast := (le_max_left _ _).trans (le_max_right _ _)
  have hcap : capLog ≤ pForecast := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨hpf, hlocal, ?_⟩
  intro u hu E
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨hE, by positivity, ?_⟩
  obtain ⟨q, hqδ, hqH, hqv, hqP, hqE, _, _, hqcap, _, hqT, hqmass, hqcap0⟩ :=
    exists_actualFixedSpatialSlicedForecastNumerics_from_setup s δ Hchild kernelV Ptail
      p w vchild E hδ hk hPtail hprimitive hp hw hvc hE hPp hδw hchild hR
  have hqcap' : q.capLog = capLog := hqcap
  have hqbound : q.capLog ≤ pForecast := hqcap'.le.trans hcap
  exact ⟨q, hqδ, hqH, hqv, hqP, hqE, hqcap', hqbound, hqmass, hqcap0,
    Real.exp_le_exp.mpr hqbound, hqT⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_actualSlicedForecastModelCapLog_budget (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ (Dmod cardX : ℕ)
      {r P Pscale Pbad Ppres Pκ kernelV p w vchild : ℝ},
      0 ≤ r → (Dmod : ℝ) ≤ r → (cardX : ℝ) ≤ r →
      P ∈ Set.Icc 0 r → Pscale ∈ Set.Icc 0 r → Pbad ∈ Set.Icc 0 r →
      Ppres ∈ Set.Icc 0 r → Pκ ∈ Set.Icc 0 r → kernelV ∈ Set.Icc 0 r →
      p ∈ Set.Icc 0 r → w ∈ Set.Icc 0 r → vchild ∈ Set.Icc 0 r →
      actualSlicedForecastModelCapLog m Dmod cardX
        P Pscale Pbad Ppres Pκ kernelV p w vchild ∈ Set.Icc 0 ((r + C) ^ C) := by
  let X : Polynomial ℕ := Polynomial.X
  let Dpoly := X + Polynomial.C (layerTailDegree m + 1) + 1
  let Spoly := Polynomial.C (10 * m + 30) * (X + (X + 1) * X + 1) ^ 2
  let Tpoly := slicedFixedUniformSitePolynomial m
    (X + slicedFixedZeroGeometryLog Dpoly (X + X) X 0 X) 0
  let Q := X + (Spoly + Dpoly * Tpoly +
    (X + X) * (X + 2) * Polynomial.C (modularRankChargeFactor m) + 1)
  obtain ⟨C, hC, hbudget⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro Dmod cardX r P Pscale Pbad Ppres Pκ kernelV p w vchild
    hr hDmod hcard hP hscale hbad hpres hκ hk hp hw hchild
  let D := P + ((layerTailDegree m + 1 : ℕ) : ℝ) + 1
  let Dr := r + ((layerTailDegree m + 1 : ℕ) : ℝ) + 1
  let v := P + Pscale
  let Psm := forecastOriginalSmoothBudget m (P + (cardX + 1) * kernelV)
  let Rsm := (10 * (m : ℝ) + 30) * (r + (r + 1) * r + 1) ^ 2
  let tail := slicedFixedUniformSiteLog m
    (p + slicedFixedZeroGeometryLog D v w 0 vchild) 0
  let Rtail := slicedFixedUniformSiteLog m
    (r + slicedFixedZeroGeometryLog Dr (r + r) r 0 r) 0
  let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
  let Rdec := (r + r) * (r + 2) * modularRankChargeFactor m
  have hD0 : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg (add_nonneg hP.1 (Nat.cast_nonneg _)) zero_le_one
  have hDr0 : 0 ≤ Dr := by dsimp only [Dr]; positivity
  have hDD : D ≤ Dr := by dsimp only [D, Dr]; linarith only [hP.2]
  have hv0 : 0 ≤ v := add_nonneg hP.1 hscale.1
  have hv : v ≤ r + r := add_le_add hP.2 hscale.2
  have hgeom0 := slicedFixedZeroGeometryLog_nonneg hD0 hv0 hw.1 (le_refl 0) hchild.1
  have htail0 : 0 ≤ tail :=
    slicedFixedUniformSiteLog_nonneg m (add_nonneg hp.1 hgeom0) (le_refl 0)
  have htail : tail ≤ Rtail :=
    slicedFixedUniformSiteLog_mono m (add_nonneg hp.1 hgeom0) (le_refl 0)
      (add_le_add hp.2 (slicedFixedZeroGeometryLog_mono hD0 hv0 hw.1
        (le_refl 0) hchild.1 hDD hv hw.2 le_rfl hchild.2)) le_rfl
  have harg0 : 0 ≤ P + (cardX + 1) * kernelV :=
    add_nonneg hP.1 (mul_nonneg (by positivity) hk.1)
  have harg : P + (cardX + 1) * kernelV ≤ r + (r + 1) * r :=
    add_le_add hP.2 (mul_le_mul (add_le_add hcard le_rfl) hk.2 hk.1 (by linarith))
  have hsm0 : 0 ≤ Psm := (forecastOriginalSmoothBudget_bounds m harg0).1
  have hsm : Psm ≤ Rsm := by
    dsimp only [Psm, Rsm, forecastOriginalSmoothBudget]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith only [harg0]) (add_le_add harg le_rfl) 2)
      (by positivity)
  have hdec0 : 0 ≤ Pdec :=
    mul_nonneg (mul_nonneg (add_nonneg hbad.1 hpres.1) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hdec : Pdec ≤ Rdec := by
    dsimp only [Pdec, Rdec]
    simp only [Nat.cast_add, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add hbad.2 hpres.2) (add_le_add hDmod le_rfl)
        (by positivity) (add_nonneg hr hr)) (Nat.cast_nonneg _)
  have hdiag : r + (Rsm + Dr * Rtail + Rdec + 1) ≤ (r + C) ^ C := by
    simpa [Q, Spoly, Dpoly, Tpoly, X, Rsm, Dr, Rtail, Rdec,
      Polynomial.eval₂_pow, slicedFixedUniformSitePolynomial_eval,
      slicedFixedZeroGeometryLog_eval₂] using hbudget r hr
  change 0 ≤ Pκ + (Psm + D * tail + Pdec + 1) ∧
    Pκ + (Psm + D * tail + Pdec + 1) ≤ (r + C) ^ C
  refine ⟨by linarith only [hκ.1, hsm0, mul_nonneg hD0 htail0, hdec0], ?_⟩
  apply le_trans _ hdiag
  exact add_le_add hκ.2 (add_le_add
    (add_le_add (add_le_add hsm (mul_le_mul hDD htail htail0 hDr0)) hdec) le_rfl)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel
open scoped BigOperators Classical NNReal

private theorem and_rec_projection {p q : Prop} {α : Sort*}
    (f : p → q → α) (h : p ∧ q) : And.rec f h = f h.1 h.2 := by
  cases h
  rfl

noncomputable def preparedSlicedForecastSpatialBudget (m M nX Jalloc : ℕ)
    (Pdim cost : ℝ) : ℝ :=
  max (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + nX + 8)
    (max (preparedCenteredForecastSpatialLog Pdim) (cost + 1))

noncomputable def preparedSlicedForecastBadLog (m nX : ℕ) (Qstride gainLog : ℝ) : ℝ :=
  2 * nX * Qstride + (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11

noncomputable def preparedSlicedForecastJacobianLog (m M nX : ℕ)
    (pRadius gainLog Pchart : ℝ) : ℝ :=
  ((nX + m + m * M : ℕ) : ℝ) * (pRadius + gainLog + nX + Pchart + 11)

noncomputable def preparedSlicedForecastCapLog (m M nX Jalloc : ℕ)
    (Pdim cost pRadius gainLog Qstride Pchart kernelV p w vchild : ℝ) : ℝ :=
  actualSlicedForecastModelCapLog m (nX + m * M) nX
    (preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost)
    (allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + pRadius + 1)
    (preparedSlicedForecastBadLog m nX Qstride gainLog) (cost + 1)
    (preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart) kernelV p w vchild

private theorem preparedSliceWidth_inverse (cost : ℝ) :
    (Real.exp (-cost) / 2)⁻¹ ≤ Real.exp (cost + 1) := by
  rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg, Real.exp_add]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
  nlinarith only [mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg cost)]

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m) (Jalloc : ℕ)
variable (U : ∀ j : Fin m, Submodule ℝ ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ}
variable (S : LayerSamplerScale («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := EnlargedPreparedCommonKernel m Jalloc)
  (EnlargedPreparedCommonSamplerBlock L Jalloc) U b R σ)
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice ((fun j : Fin m => RankPreparationLayer.Coord (L j)) j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))

variable [∀ j, IsZLattice ℝ (latticeSection
  (standardEuclideanLattice (RankPreparationLayer.Coord (L j))) (euclideanSubspace (U j)))]
noncomputable def preparedActualSlicedForecastSetup {M nX : ℕ}
    (hm : 0 < m) (hCoord : ∀ j, Fintype.card (L j).Coord ≤ M)
    {pRadius gainLog Qstride PF Pchart cost : ℝ} (Pdim : ℝ)
    (hpRadius : 0 ≤ pRadius) (hGain : 0 ≤ gainLog)
    (hQstride : 0 ≤ Qstride) (hPF : 0 ≤ PF) (hChart : 0 ≤ Pchart)
    (hcost : 0 ≤ cost)
    (hratio : ∀ j, mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ Real.exp Pchart)
    (hR : ∀ j, 0 < R j) (hRone : ∀ j, R j ≤ 1)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp pRadius) (hσone : ∀ j, σ j ≤ 1)
    (forward : Fin m → ℝ≥0)
    (hforward : ∀ j : Fin m, ∀ w : EuclideanSpace ℝ (RankPreparationLayer.Coord (L j)), ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) w‖ ≤ forward j * ‖w‖)
    (hforwardBound : ∀ j, (forward j : ℝ) ≤ Real.exp PF)
    (radius : ℝ≥0) (T : Fin m → ℝ)
    (hT : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc) (PreparedSamplerContinuous L) (preparedSamplerTransverse L) (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) : ℝ) *
      (2 * 2 ^ (j.val + 1)) ≤ T j)
    (hradius : ∀ j : Fin m, (boundedBooleanJetRows (Fin 1) (j.val + 1)).card * T j ≤ (radius : ℝ))
    (inverse : Fin m → ℝ) (hinverse : ∀ j, 0 ≤ inverse j)
    (hchart : ∀ j (w : euclideanSubspace (U j) × (Fin (preparedSamplerTransverse L j) → ℝ)), ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm w‖ ≤ inverse j * ‖w‖)
    (hsourceBudget : ∀ j : Fin m,
      ((boundedBooleanJetRows (Fin 1) (j.val + 1)).card + 1 : ℝ) *
        (Fintype.card (Finset (Fin 1)) : ℝ) *
        (inverse j * (((Fintype.card ((PreparedSamplerContinuous L) j) : ℝ) + 1) * (2 * (radius : ℝ) * R j))) ≤ 1 / 4) :
    ActualFixedSpatialForecastSetup («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) (X := Fin nX) (Eout := Eout)
      («G» := (EnlargedPreparedCommonKernel m Jalloc)) («I» := (PreparedSamplerContinuous L)) («n» := (preparedSamplerTransverse L)) (A := PreparedActualForecastShortIndex («I» := (PreparedSamplerContinuous L)) («n» := (preparedSamplerTransverse L)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := (EnlargedPreparedCommonKernel m Jalloc)) (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S)
      (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S (nX + m * M) (preparedActualForecastShortSelection («I» := (PreparedSamplerContinuous L)) («n» := (preparedSamplerTransverse L)) («J» := (fun j : Fin m => RankPreparationLayer.Coord (L j))) («G» := (EnlargedPreparedCommonKernel m Jalloc)) (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S)
      (Real.exp (-(gainLog + (nX : ℝ) + 8))) (Real.exp (-cost) / 2) := by
  let Pbad := preparedSlicedForecastBadLog m nX Qstride gainLog
  let Pκ := preparedSlicedForecastJacobianLog m M nX pRadius gainLog Pchart
  let κ := forecastGeometricJacobian (X := Fin nX) («I» := (PreparedSamplerContinuous L)) U b R S.value
    (preparedForecastGridVolume L Jalloc U b S) (Real.exp (-(gainLog + (nX : ℝ) + 8)))
  have hPbad : 0 ≤ Pbad := by dsimp only [Pbad, preparedSlicedForecastBadLog]; positivity
  obtain ⟨hκ, hPκ, hκcap⟩ := preparedActualForecastJacobian_ratio_budget (nX := nX) L
    (EnlargedPreparedCommonSamplerBlock L Jalloc) U b S
    hCoord hpRadius hGain hChart hR hRinv hratio
  let s := preparedActualForecastSetup (nX := nX) L Jalloc U b o S bW hb hm hCoord
    hpRadius hGain hPbad (show 0 ≤ cost + 1 by linarith) hPF hPκ hκ.le hκcap
    hR hRone hRinv hσone forward hforward hforwardBound radius T hT hradius
    inverse hinverse hchart hsourceBudget
  have hsP : s.P = allocatedComparisonDimension m (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) + nX + 8 := by
    simp only [s, preparedActualForecastSetup, and_rec_projection]
  have hP : s.P ≤ preparedSlicedForecastSpatialBudget m M nX Jalloc Pdim cost := by
    rw [hsP]
    exact le_max_left _ _
  let s' := s.enlargeP hP
  have hwidth : (Real.exp (-cost) / 2)⁻¹ ≤ Real.exp s'.P :=
    (preparedSliceWidth_inverse cost).trans (Real.exp_le_exp.mpr
      ((le_max_right _ _).trans (le_max_right _ _)))
  exact s'.withSliceWidth (div_pos (Real.exp_pos _) (by norm_num)) hwidth

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ActualFixedSpatialSlicedInactiveGridCap
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

local notation "deckSource" => forecastLawDensityPhysicalDeckSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

local notation "target" => forecastLawDensityPhysicalTarget B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastLawDensityPhysicalTarget_norm_le
    {M : ℝ} (hM : 0 ≤ M)
    (hsource : ∀ (z : A → ℤ) (outPoint : Out → ZMod N)
        (y : (Spatial → ℝ) × (Active → ℝ)),
      ‖(density y : ℂ) * (rationalInactiveForecast law active
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        Y N volume (fun a _ => z a) outPoint : ℂ)‖ ≤ M)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) :
    ‖target poly hpoly u‖ ≤ M := by
  have hinj := mixedCoveredJetChart_injOn U o basis hb bW N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  have hbound (z : MixedCoveredJetSource I single Eout n N) :
      ‖chartSource u z‖ ≤ M := by
    exact hsource _ _ _
  have h := restrictedComplexChartDensity_norm_le chart region hinj (chartSource u)
    hM hbound (physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)))
  simpa only [forecastLawDensityPhysicalTarget] using h

theorem forecastLawDensityPhysicalTarget_norm_le_of_decay
    {H Icap C P : ℝ} (hH : 0 ≤ H) (hIcap : 0 ≤ Icap)
    (hV : 0 ≤ volume) (hC : 0 ≤ C)
    (hDensity : ∀ y, ‖density y‖ ≤ H)
    (hgrid : ∀ z : A → ℤ,
      volume * law.fiberMean
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        (fun a _ => z a) (fun _ => 1) ≤ Icap)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun t j => (Y i t j : ZMod N)) χ‖ ≤
        C * (orderOf χ : ℝ) ^ (-P))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) :
    ‖target poly hpoly u‖ ≤ H * Icap * (1 + C) := by
  apply forecastLawDensityPhysicalTarget_norm_le B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW
    (M := H * Icap * (1 + C)) (by positivity) _ poly hpoly u
  intro z outPoint y
  let F := forecastInactiveFixedOutput B U basis S selected
    (allocatedOriginalSampleInactiveCoefficients B selected sample) x
  have hcap := rationalInactiveForecast_cap law active F Y N hV hC hP hdecay
    (fun a _ => z a) outPoint
  have hnonneg := rationalInactiveForecast_nonneg law active F Y N hV
    (fun a _ => z a) outPoint
  have hrat : rationalInactiveForecast law active F Y N volume (fun a _ => z a) outPoint ≤
      Icap * (1 + C) := hcap.trans
    (mul_le_mul_of_nonneg_right (hgrid z) (add_nonneg zero_le_one hC))
  change ‖(density y : ℂ) *
    (rationalInactiveForecast law active F Y N volume (fun a _ => z a) outPoint : ℂ)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  calc
    _ ≤ H * (Icap * (1 + C)) := mul_le_mul (hDensity y) hrat hnonneg hH
    _ = _ := (mul_assoc _ _ _).symm

theorem forecastDensityGridDecayCap_exp_bound
    {H Icap C PH PI PC : ℝ} (hIcap : 0 ≤ Icap) (hC : 0 ≤ C)
    (hH : H ≤ Real.exp PH) (hI : Icap ≤ Real.exp PI)
    (hdecay : C ≤ Real.exp PC) (hPC : 0 ≤ PC) :
    H * Icap * (1 + C) ≤ Real.exp (PH + PI + PC + 1) := by
  have hone : 1 ≤ Real.exp PC := Real.one_le_exp_iff.mpr hPC
  have hsum : 1 + C ≤ 2 * Real.exp PC := by linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    H * Icap * (1 + C) ≤ Real.exp PH * Real.exp PI * (2 * Real.exp PC) :=
      mul_le_mul (mul_le_mul hH hI hIcap (Real.exp_nonneg PH)) hsum
        (add_nonneg zero_le_one hC) (by positivity)
    _ ≤ Real.exp PH * Real.exp PI * (Real.exp 1 * Real.exp PC) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg PC)) (by positivity)
    _ = Real.exp (PH + PI + PC + 1) := by simp only [Real.exp_add]; ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}
variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}

namespace ActualFixedSpatialSlicedForecastPath

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres)

theorem target_norm_le
    (δ : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ i v, δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
        (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
       (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩)))
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : s.Pcap ≤ Ptail)
    (hstrideTail : ∀ a i v,
      (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (originalpoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j d, coefficients (originalpoly j) d ∈ U j)
    (u : integerBox physicalN) :
    let cap := (fixedSpatialOriginalForecastCap B (slice.slicedBlockEquiv true) s.hδslice : ℝ)
    let Cdecay := (((slice.path.Rbad * ∏ q : slice.path.primes,
      q.val ^ slice.path.prescribed q.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
        modularRankChargeFactor m))
    ‖slice.target selected s.hBactive o bW hb originalpoly hmem s.κ u‖ ≤
      s.κ * cap * Ctail ^ Fintype.card A * (1 + Cdecay) := by
  intro cap Cdecay
  let := slice.path.primeNeZero
  let N := ∏ q : slice.path.primes, q.val ^ slice.path.exponent q.val
  let : NeZero N := ⟨Finset.prod_ne_zero_iff.mpr
    (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩
  let inactive := allocatedShortAxis (I := I) U b S.value
  let poly := allocatedForecastPolynomial inactive slice.path.base slice.path.noise
    (allocatedReadDeck slice.path.read) (fun j a => allocatedReadProjection slice.path.read ⟨j,a.val⟩)
  let pRat := crtPolynomialInputLaw (fun q : slice.path.primes => q.val)
    (fun q : slice.path.primes => slice.path.exponent q.val)
    (fun q : slice.path.primes => slice.path.prescribed q.val)
    (primePower_crt_coprime (fun q : slice.path.primes => q.val)
      (fun q : slice.path.primes => slice.path.exponent q.val)
      (fun q => slice.path.prime q.val q.property) Subtype.val_injective) slice.path.origin
  let Out := Sigma (AllocatedCongruenceRankOutput X Eout inactive)
  let coeff := allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample
  have hgrid (a : A) : allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩ := by
    exact (s.hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
  have hc := allocatedOriginalSampleInactiveCoefficients_supported
    B selected U b hR hσ S slice.path.sample slice.path.hs
  have hmass (z : A → ℤ) :
      (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
        slice.principalLaw.fiberMean
          (forecastInactiveFixedOutput B U b S selected coeff slice.path.commonTuple)
          (fun a _ => z a) (fun _ => 1) ≤ Ctail ^ Fintype.card A := by
    rw [slice.principalLaw_eq_contained]
    exact forecastInactive_sliced_fixed_grid_mass_le B U b hR hσ S
      slice.principalLength slice.principalStep slice.principalStart slice.principalLength_pos
      slice.principalSupport selected s.hselected δ Ptail Hchild hδ hreg s.hsmall hgrid
      coeff hc s.L s.hL hPtail (s.hprimitiveCap.trans hsPtail) hstrideTail s.hB
      Ctail hCtail htailactual slice.path.commonTuple z
  have hCdecay : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤
      modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) :=
    allocatedCongruenceForecastRankConstant_dimension inactive s.hm Dmod s.hDmod
  have hdecay (v : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product inactive slice.path.noise
      (allocatedReadDeck slice.path.read) (fun j a => allocatedReadProjection slice.path.read ⟨j,a.val⟩)
      spatial kernel block s.hm slice.path.primes slice.path.exponent slice.path.prescribed
      slice.path.prime (modularForecastRankConstant m Dmod : ℝ) (Nat.cast_nonneg _)
      slice.path.Rbad slice.path.hbad slice.path.base slice.path.origin
      (fun k => (v k.1 k.2 : ℤ)) χ
  have ht := forecastLawDensityPhysicalTarget_norm_le_of_decay B U b S slice.principalLaw
    (slice.density s.hBactive) selected slice.path.sample slice.path.commonTuple (fun _ => pRat)
    (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    slice.path.base physicalN τ o hb bW (H := cap) (Icap := Ctail ^ Fintype.card A)
    (C := Cdecay) (NNReal.coe_nonneg _) (pow_nonneg hCtail _)
    (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) hCdecay
    (slice.density_bounds s.hBactive s.hδslice).1 hmass hPdecay hdecay
    (slice.path.physicalPolynomial originalpoly)
    (slice.path.physicalPolynomial_mem originalpoly hmem) u.val
  change ‖(s.κ : ℂ) * forecastLawDensityPhysicalTarget B U b S slice.principalLaw
    (slice.density s.hBactive) selected slice.path.sample slice.path.commonTuple (fun _ => pRat)
    (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
    N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
    slice.path.base physicalN τ o hb bW (slice.path.physicalPolynomial originalpoly)
    (slice.path.physicalPolynomial_mem originalpoly hmem) u.val‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg s.hκ]
  calc
    _ ≤ s.κ * (cap * Ctail ^ Fintype.card A * (1 + Cdecay)) :=
      mul_le_mul_of_nonneg_left ht s.hκ
    _ = _ := by ring

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j,a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice : ℝ}
variable {A : Type} [Fintype A] {selected : A → Σ j : Fin m, Fin (n j)}

namespace ActualFixedSpatialSlicedForecastPath

variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout)
  B U b S Dmod selected τ δslice)
variable (slice : ActualFixedSpatialSlicedForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice s.P s.Pbad s.Ppres)

omit [Fintype Tsp] in

theorem inactive_grid_mass_le
    (δ : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ i v, δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
        (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
       (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩)))
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : s.Pcap ≤ Ptail)
    (hstrideTail : ∀ a i v,
      (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    (z : A → ℤ) :
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      slice.principalLaw.fiberMean
        (forecastInactiveFixedOutput B U b S selected
          (allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample)
          slice.path.commonTuple)
        (fun a _ => z a) (fun _ => 1) ≤ Ctail ^ Fintype.card A := by
  have hgrid (a : A) : allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩ := by
    exact (s.hsmall a).trans (Nat.pow_le_pow_right S.positive
      ((layerDegree_le_tailDegree (selected a).1).trans (Nat.le_succ _)))
  have hc := allocatedOriginalSampleInactiveCoefficients_supported
    B selected U b hR hσ S slice.path.sample slice.path.hs
  rw [slice.principalLaw_eq_contained]
  exact forecastInactive_sliced_fixed_grid_mass_le B U b hR hσ S
    slice.principalLength slice.principalStep slice.principalStart slice.principalLength_pos
    slice.principalSupport selected s.hselected δ Ptail Hchild hδ hreg s.hsmall hgrid
    (allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample) hc
    s.L s.hL hPtail (s.hprimitiveCap.trans hsPtail) hstrideTail s.hB
    Ctail hCtail htailactual slice.path.commonTuple z

omit [Fintype Tsp] in

theorem inactive_grid_mass_le_exp
    (δ : ℝ) (Hchild : ℕ) (hδ : 0 < δ)
    (hreg : ∀ a, (∃ b0 v0,
      allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,b0,v0⟩ < Hchild) ∨
      ((∀ i v, δ * allocatedPrincipalSides B U b S ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ ≤
        (slice.principalLength ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ)) ∧
       (∀ i v, 0 < slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩)))
    (Ptail Ctail : ℝ) (hPtail : 1 ≤ Ptail)
    (hsPtail : s.Pcap ≤ Ptail)
    (hstrideTail : ∀ a i v,
      (slice.principalStep ⟨⟨(selected a).1,Sum.inr (selected a).2⟩,i,v⟩ : ℝ) ≤ Ptail)
    (hCtail : 0 ≤ Ctail)
    (htailactual : ∀ a,
      let degree := (selected a).1.val + 1
      let denom := inactiveDenominator (principalProfileSize (R (selected a).1)
        (Finset.card (layerIntegerPrincipalSlots (G := G) B (selected a).1 (selected a).2)))
      let torus := blockTorusFactor (Fintype.card Empty) degree
        (Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩)) 1
      let V := (torus : ℝ) * ((denom : ℝ) * 2 ^ degree) / δ ^ degree
      let cutoff := max (allocatedSlicedGridHeightCutoff (G := G) B (R := R)
        (selected a).1 (selected a).2 (Nat.ceil ((1 : ℝ) / δ)))
        (denom * 2 ^ degree * Hchild ^ degree + 2 * denom)
      max (cutoff : ℝ)
        (uniformSpectrumAbsoluteCap (selected a).1.val 1 degree Ptail V V) ≤ Ctail)
    (Pgrid : ℝ) (hPgrid : Ctail ^ Fintype.card A ≤ Real.exp Pgrid)
    (z : A → ℤ) :
    (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ)) *
      slice.principalLaw.fiberMean
        (forecastInactiveFixedOutput B U b S selected
          (allocatedOriginalSampleInactiveCoefficients B selected slice.path.sample)
          slice.path.commonTuple)
        (fun a _ => z a) (fun _ => 1) ≤ Real.exp Pgrid := by
  exact (slice.inactive_grid_mass_le s δ Hchild hδ hreg Ptail Ctail hPtail
    hsPtail hstrideTail hCtail htailactual z).trans hPgrid

end ActualFixedSpatialSlicedForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawPhysicalTargetReal
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

local notation "target" => forecastLawDensityPhysicalTarget B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

local notation "deckSource" => forecastLawDensityPhysicalDeckSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)

theorem forecastLawDensityPhysicalChartSource_real
    (z : MixedCoveredJetSource I single Eout n N) :
    ((chartSource u z).re : ℂ) = chartSource u z := by
  simp [forecastLawDensityPhysicalChartSource, forecastLawDensityPhysicalDeckSource]

theorem forecastLawDensityPhysicalTarget_real :
    ((target poly hpoly u).re : ℂ) = target poly hpoly u := by
  have hs : chartSource u = fun z => ((chartSource u z).re : ℂ) := by
    funext z
    exact (forecastLawDensityPhysicalChartSource_real B U basis S law density selected sample x
      active Y N volume base physicalN τ u z).symm
  unfold forecastLawDensityPhysicalTarget
  rw [hs, restrictedComplexChartDensity_real _ _ _
    (mixedCoveredJetChart_injOn U o basis hb bW N _
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j)))]
  simp only [Complex.ofReal_re]

theorem forecastLawDensityPhysicalTarget_star :
    star (target poly hpoly u) = target poly hpoly u := by
  have h := forecastLawDensityPhysicalTarget_real B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW poly hpoly u
  rw [← h]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem forecastLawDensityPhysicalTarget_scaled_real (κ : ℝ) :
    (((κ : ℂ) * target poly hpoly u).re : ℂ) = (κ : ℂ) * target poly hpoly u := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_mul, forecastLawDensityPhysicalTarget_real B U basis S law density selected sample x
      active Y N volume base physicalN τ o hb bW poly hpoly u]

theorem forecastLawDensityPhysicalTarget_scaled_star (κ : ℝ) :
    star ((κ : ℂ) * target poly hpoly u) = (κ : ℂ) * target poly hpoly u := by
  have h := forecastLawDensityPhysicalTarget_scaled_real B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW poly hpoly u κ
  rw [← h]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem forecastLawDensityPhysicalChartSource_nonneg
    (hd : ∀ y, 0 ≤ density y) (hV : 0 ≤ volume)
    (z : MixedCoveredJetSource I single Eout n N) :
    0 ≤ (chartSource u z).re := by
  simp only [forecastLawDensityPhysicalChartSource, forecastLawDensityPhysicalDeckSource,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonneg (hd _) (rationalInactiveForecast_nonneg _ _ _ _ N hV _ _)

theorem forecastLawDensityPhysicalTarget_nonneg
    (hd : ∀ y, 0 ≤ density y) (hV : 0 ≤ volume) :
    0 ≤ (target poly hpoly u).re := by
  let p := physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ))
  by_cases hp : p ∈ chart '' region
  · obtain ⟨z, hz, he⟩ := hp
    change 0 ≤ (restrictedComplexChartDensity chart region 1 (chartSource u) p).re
    rw [← he, restrictedComplexChartDensity_apply _ _ _ _
      (mixedCoveredJetChart_injOn U o basis hb bW N _
        (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
      Complex.ofReal_one, one_mul]
    exact forecastLawDensityPhysicalChartSource_nonneg B U basis S law density selected sample x
      active Y N volume base physicalN τ u hd hV z
  · change 0 ≤ (restrictedComplexChartDensity chart region 1 (chartSource u) p).re
    rw [restrictedComplexChartDensity_zero _ _ _ _ hp]
    exact le_rfl

theorem forecastLawDensityPhysicalTarget_scaled_nonneg
    (hd : ∀ y, 0 ≤ density y) (hV : 0 ≤ volume) {κ : ℝ} (hκ : 0 ≤ κ) :
    0 ≤ ((κ : ℂ) * target poly hpoly u).re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hκ (forecastLawDensityPhysicalTarget_nonneg B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW poly hpoly u hd hV)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedRecoveredChartMass
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {m : ℕ} {K X : Type*} [Fintype K]

theorem jointIntegerFullChart_normalized_spatial_top
    (J : Fin m → Type*) (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (N : X → ℕ) (a : X → ℤ) (v : Option K × X → ℤ)
    (tag : ∀ j, J j → MvPolynomial K ℤ) (x : X) :
    aeval (fun i => homogeneousComponent (fullTaggedVariableWeight J i)
      (integerSampledRealChart (jointIntegerFullChart J a v tag) i))
      (normalizedRealPolynomialChart (fun x => (N x : ℝ))
        (fullTaggedMajorTopCoordinates J poly) (Sum.inl x)) =
      C ((N x : ℝ)⁻¹) * homogeneousComponent 1
        (affineFramePolynomial (fun k z => (jointIntegerFrame (a, v) k z : ℝ)) x) := by
  simp only [normalizedRealPolynomialChart_inl, map_mul, aeval_C, aeval_X]
  change C ((N x : ℝ)⁻¹) * homogeneousComponent 1
    (MvPolynomial.map (Int.castRingHom ℝ)
      (affineFramePolynomial (jointIntegerFrame (a, v)) x)) = _
  rw [affineFramePolynomial_map]
  rfl

variable {G : Type*} [Fintype G] {I J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

theorem layerSamplerBox_sum_le_zero_root_budget :
    (∑ k, layerSamplerBox B U b S k) ≤
      allocatedPhysicalRootBudget B U b S (fun _ => 0) := by
  calc
    _ ≤ ∑ _k : LayerSamplerVariables G I n B, (S.value : ℝ) :=
      Finset.sum_le_sum (fun k _ => layerSamplerBox_le B U b S k)
    _ = _ := by simp [allocatedPhysicalRootBudget]

theorem allocatedRecoveredIntegerFullChart_spatial_top_mass [Fintype X]
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j)
    (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (x : X) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (aeval (fun i => homogeneousComponent (fullTaggedVariableWeight J i)
        (integerSampledRealChart
          (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) i))
        (normalizedRealPolynomialChart (fun x => (N x : ℝ))
          (fullTaggedMajorTopCoordinates J poly) (Sum.inl x)))) ≤ τ / 8 := by
  unfold allocatedRecoveredIntegerFullChart
  rw [jointIntegerFullChart_normalized_spatial_top]
  have hT : ∀ k, 0 ≤ layerSamplerBox B U b S k :=
    fun k => (by norm_num : (0 : ℝ) ≤ 1).trans (layerSamplerBox_one_le B U b S k)
  have hn : (0 : ℝ) < N x := by exact_mod_cast hN x
  have hsum := narrowSpatial_frame_slope_sum
    (allocatedPhysicalRootBudget_nonneg B U b S (fun _ => 0)) hτ hξ N hN
    (layerSamplerBox B U b S) hT (layerSamplerBox_sum_le_zero_root_budget B U b S) v hv x
  refine (spatialAffineTop_scaled_inv_mul_mass_le
    (fun k z => (jointIntegerFrame (a, v) k z : ℝ))
    (layerSamplerBox B U b S) hT x (N x) hn).trans ?_
  change (N x : ℝ)⁻¹ * (∑ k, |(v (some k, x) : ℝ)| * layerSamplerBox B U b S k) ≤ _
  calc
    _ ≤ (N x : ℝ)⁻¹ * (τ * (N x : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn.le)
    _ = τ / 8 := by field_simp

theorem allocatedFrozenIntegerFullChart_spatial_top_mass [Fintype X]
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hm : ∀ j d, coefficients (poly j) d ∈ U j)
    (c : ∀ j, U j) (a : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬ keep i} → ℤ)
    (x : X) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => layerSamplerBox B U b S i.val)
      (aeval (fun i => homogeneousComponent (fullTaggedVariableWeight J i)
        (integerSampledRealChart
          (allocatedFrozenIntegerFullChart B U b o poly hm c a v sample keep fixed) i))
        (normalizedRealPolynomialChart (fun x => (N x : ℝ))
          (fullTaggedMajorTopCoordinates J poly) (Sum.inl x)))) ≤ τ / 8 := by
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => (by norm_num : (0 : ℝ) < 1).trans_le (layerSamplerBox_one_le B U b S k)
  let P := integerSampledRealChart
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inl x)
  have hdegree : P.totalDegree ≤ 1 :=
    (mem_weightedSupportLE_one_iff _ _).mp
      (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample (Sum.inl x))
  have hbound := allocatedRecoveredIntegerFullChart_spatial_top_mass
    B U b S o poly hm c a N hN hτ hξ v hv sample x
  simp only [normalizedRealPolynomialChart_inl, map_mul, aeval_C, aeval_X] at hbound ⊢
  change realPolynomialMass (scaleMvPolynomialAxes
    (fun i : {i // keep i} => layerSamplerBox B U b S i.val)
    (C ((N x : ℝ)⁻¹) * homogeneousComponent 1
      (integerSampledRealChart (fun z => freezePolynomial keep fixed
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) (Sum.inl x)))) ≤ _
  rw [integerSampledRealChart_freeze]
  change realPolynomialMass (scaleMvPolynomialAxes
    (fun i : {i // keep i} => layerSamplerBox B U b S i.val)
    (C ((N x : ℝ)⁻¹) * homogeneousComponent 1
      (freezePolynomial keep (fun i => (fixed i : ℝ)) P))) ≤ _
  rw [freezePolynomial_top keep _ hdegree]
  have he : C ((N x : ℝ)⁻¹) * freezePolynomial keep 0 (homogeneousComponent 1 P) =
      freezePolynomial keep 0 (C ((N x : ℝ)⁻¹) * homogeneousComponent 1 P) := by
    simp only [map_mul, freezePolynomial, aeval_C]
    rfl
  rw [he]
  exact (normalizedMass_freezePolynomial_le keep (layerSamplerBox B U b S) hT 0
    (fun i => by simpa only [Pi.zero_apply, abs_zero] using (hT i.val).le) _).trans hbound

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

variable {m : ℕ} {G X : Type*} [Fintype G] {I E J : Fin m → Type*}
variable [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ k, Fintype (B k)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hm : ∀ j d, coefficients (poly j) d ∈ U j)

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_normalized_top_tag_mass
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (N : X → ℝ) (j : Fin m) (i : J j) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) z))
        (normalizedRealPolynomialChart N (fullTaggedMajorTopCoordinates J poly) (Sum.inr ⟨j, i⟩)))) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m := by
  rw [h.integerFullChart_normalized_top_tag B U b hb o S hR hσ poly hm hp c a v sample read N j i]
  exact (normalizedMass_neg_weightedHomogeneousComponent_le _ _ _ _).trans
    (allocatedLayerSupported_normalized_mass_uniform B U b o hR hσ S hσ1 C hC hchart
      hsmall j (sample j) (h.2.2.1 j).2 i)

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_normalized_top_mass
    [Fintype X]
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (i : X ⊕ (Σ j, J j)) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) z))
        (normalizedRealPolynomialChart (fun x => (N x : ℝ)) (fullTaggedMajorTopCoordinates J poly) i))) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m := by
  cases i with
  | inl x =>
    apply (allocatedRecoveredIntegerFullChart_spatial_top_mass B U b S o poly hm c a
      N hN hτ hξ v hv sample x).trans
    have hdim : (1 : ℝ) ≤ ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hone := mul_le_mul hm (one_le_pow₀ hdim (n := m)) (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    apply (show τ / 8 ≤ 1 by linarith).trans
    simpa only [one_mul] using hone
  | inr z =>
    exact h.integerFullChart_normalized_top_tag_mass B U b hb o S hR hσ poly hm hp c a v
      sample read hσ1 C hC hchart hsmall (fun x => (N x : ℝ)) z.1 z.2

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_frozen_normalized_top_mass
    [Fintype X]
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ ξ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hξ : ξ ≤ 1)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hv : v ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths
        (allocatedPhysicalRootBudget B U b S (fun _ => 0)) τ ξ N) 1)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (hσ1 : ∀ j, σ j ≤ 1) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j x, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm x‖ ≤ C j * ‖x‖)
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (i : X ⊕ (Σ j, J j)) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => layerSamplerBox B U b S i.val)
      (aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart (fun z => freezePolynomial keep fixed
          (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) z))
        (normalizedRealPolynomialChart (fun x => (N x : ℝ)) (fullTaggedMajorTopCoordinates J poly) i))) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m := by
  change realPolynomialMass (scaleMvPolynomialAxes _
    (aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)))) _)) ≤ _
  rw [aeval_frozen_integer_top (fullTaggedVariableWeight J)
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample)
    (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample)]
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S k)
  exact (normalizedMass_freezePolynomial_le keep _ hT 0
    (fun i => by simpa only [Pi.zero_apply, abs_zero] using (hT i.val).le) _).trans
    (h.integerFullChart_normalized_top_mass B U b hb o S hR hσ poly hm hp c a N hN
      hτ hτ1 hξ v hv sample read hσ1 C hC hchart hsmall i)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.ActualFixedSpatialPhysicalPolynomialRange
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {hR : ∀ j, 0 < R j} {hσ : ∀ j, 0 < σ j}
variable {X : Type} [Fintype X] [DecidableEq X]
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {Dmod : ℕ} {Lrank : ℕ}
variable {spatial : Fin Lrank ↪ G}
variable {kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G}
variable {block : ∀ j, ∀ a : AllocatedDegreeActiveAxis
  (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩}
variable {Tsp : Type} [Fintype Tsp]
variable {spatialEquiv : G ≃ X ⊕ (X ⊕ Tsp)} {Wsp Lsp : ℝ}
variable {physicalN : X → ℕ} {τ δslice P Pbad Ppres : ℝ}

namespace ActualFixedSpatialForecastPath

variable (path : ActualFixedSpatialForecastPath (Eout := Eout) B U b S hR hσ
  Dmod spatial kernel block spatialEquiv Wsp Lsp physicalN τ δslice P Pbad Ppres)

omit [Fintype Tsp] in
theorem physicalPolynomial_uncenter
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) :
    path.physicalPolynomial (fun j => subtractConstant (-(path.center j).val) (poly j)) = poly := by
  funext j
  change subtractConstant (path.center j).val
    (subtractConstant (-(path.center j).val) (poly j)) = poly j
  simpa only [neg_neg] using subtractConstant_neg_cancel (-(path.center j).val) (poly j)

omit [Fintype Tsp] in
theorem forall_physicalPolynomial_of_universal
    (Ptest : (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ)) →
      (∀ j d, coefficients (poly j) d ∈ U j) → Prop)
    (h : ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
      (hp : ∀ j d, coefficients (poly j) d ∈ U j),
      Ptest (path.physicalPolynomial poly) (path.physicalPolynomial_mem poly hp))
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j d, coefficients (poly j) d ∈ U j) : Ptest poly hp := by
  let uncentered := fun j => subtractConstant (-(path.center j).val) (poly j)
  have hu : ∀ j d, coefficients (uncentered j) d ∈ U j :=
    fun j => coefficients_subtractConstant_mem (U j) (-path.center j) (poly j) (hp j)
  have hh := h uncentered hu
  have he : path.physicalPolynomial uncentered = poly := path.physicalPolynomial_uncenter poly
  simpa only [he] using hh

end ActualFixedSpatialForecastPath
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateRefinementLabels
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

namespace AllocatedExternalLocalChart

variable {cost newCost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    (step : ℕ) (step_pos : 0 < step)
    (slice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) step)
    (dense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      newCost slice.integerPoints)

noncomputable def refineSlice : AllocatedExternalLocalChart (E := E) A newCost where
  path := C.path
  path_supported := C.path_supported
  centerLift := C.centerLift
  center_eq := C.center_eq
  sample := C.sample
  read := C.read
  recovered := C.recovered
  keep := C.keep
  fixed := C.fixed
  fixed_in_box := C.fixed_in_box
  step := step
  step_pos := step_pos
  slice := slice
  dense := dense

@[simp] theorem refineSlice_path :
    (C.refineSlice step step_pos slice dense).path = C.path := rfl

@[simp] theorem refineSlice_centerLift :
    (C.refineSlice step step_pos slice dense).centerLift = C.centerLift := rfl

@[simp] theorem refineSlice_integerChart :
    (C.refineSlice step step_pos slice dense).integerChart = C.integerChart := rfl

@[simp] theorem refineSlice_chartValues (u : C.Variables → ℤ) :
    (C.refineSlice step step_pos slice dense).chartValues u = C.chartValues u := rfl

@[simp] theorem refineSlice_parameter (u : C.Variables → ℤ) :
    (C.refineSlice step step_pos slice dense).parameter u = C.parameter u := rfl

@[simp] theorem refineSlice_physical (u : C.Variables → ℤ) :
    (C.refineSlice step step_pos slice dense).physical u = C.physical u := rfl

end AllocatedExternalLocalChart

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalLocalCandidate

variable {cost newCost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (step : ℕ) (step_pos : 0 < step)
    (slice : ResidueBoxSlice (fun i : C.Variables => A.sides i.val) step)
    (dense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      newCost slice.integerPoints)
    (inside : slice.integerPoints ⊆ C.slice.integerPoints)

noncomputable def refineSlice :
    AllocatedExternalLocalCandidate (C.refineSlice step step_pos slice dense)
      D Fmark φ marked where
  orbit := candidate.orbit
  mark_on_slice u hu := candidate.mark_on_slice u (inside hu)

@[simp] theorem refineSlice_orbit :
    (candidate.refineSlice step step_pos slice dense inside).orbit = candidate.orbit := rfl

@[simp] theorem refineSlice_value (u : C.Variables → ℤ) :
    (candidate.refineSlice step step_pos slice dense inside).value u = candidate.value u := rfl

theorem refineSlice_score :
    (candidate.refineSlice step step_pos slice dense inside).score observable weight =
      (𝔼 u ∈ slice.integerPoints, weight (C.physical u) *
        observable (C.physical u) (candidate.value u)).re := rfl

end AllocatedExternalLocalCandidate

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

structure Refinement (newCost newMass newScore : ℝ) where
  retained : Finset A.Path
  subset : retained ⊆ P.productive
  mass : newMass ≤ A.law.mass retained
  cost_le : cost ≤ newCost
  step : retained → ℕ
  step_pos : ∀ z, 0 < step z
  slice : ∀ z : retained, ResidueBoxSlice
    (fun i : (P.chart ⟨z.val, subset z.property⟩).Variables => A.sides i.val) (step z)
  dense : ∀ z, IsDenseCommonStrideBox
    (fun i : (P.chart ⟨z.val, subset z.property⟩).Variables => A.sides i.val)
      newCost (slice z).integerPoints
  inside : ∀ z, (slice z).integerPoints ⊆
    (P.chart ⟨z.val, subset z.property⟩).slice.integerPoints
  scoreLower : ∀ z, newScore ≤
    (𝔼 u ∈ (slice z).integerPoints,
      weight ((P.chart ⟨z.val, subset z.property⟩).physical u) *
      observable ((P.chart ⟨z.val, subset z.property⟩).physical u)
        ((P.candidate ⟨z.val, subset z.property⟩).value u)).re

namespace Refinement

variable {P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

noncomputable def problem :
    AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      newCost newMass newScore where
  productive := refinement.retained
  mass := refinement.mass
  chart z := (P.chart ⟨z.val, refinement.subset z.property⟩).refineSlice
    (refinement.step z) (refinement.step_pos z) (refinement.slice z) (refinement.dense z)
  chart_path z := P.chart_path ⟨z.val, refinement.subset z.property⟩
  centerLift := P.centerLift
  chart_centerLift z := P.chart_centerLift ⟨z.val, refinement.subset z.property⟩
  frozen_side z i := (P.frozen_side ⟨z.val, refinement.subset z.property⟩ i).trans
    (Real.exp_le_exp.mpr refinement.cost_le)
  candidate z := (P.candidate ⟨z.val, refinement.subset z.property⟩).refineSlice
    (refinement.step z) (refinement.step_pos z) (refinement.slice z) (refinement.dense z)
    (refinement.inside z)
  score := refinement.scoreLower

@[simp] theorem problem_productive : refinement.problem.productive = refinement.retained := rfl

@[simp] theorem problem_chart_path (z : refinement.retained) :
    (refinement.problem.chart z).path = (P.chart ⟨z.val, refinement.subset z.property⟩).path := rfl

@[simp] theorem problem_chartValues (z : refinement.retained)
    (u : (P.chart ⟨z.val, refinement.subset z.property⟩).Variables → ℤ) :
    (refinement.problem.chart z).chartValues u =
      (P.chart ⟨z.val, refinement.subset z.property⟩).chartValues u := rfl

@[simp] theorem problem_physical (z : refinement.retained)
    (u : (P.chart ⟨z.val, refinement.subset z.property⟩).Variables → ℤ) :
    (refinement.problem.chart z).physical u =
      (P.chart ⟨z.val, refinement.subset z.property⟩).physical u := rfl

theorem problem_ambientScore
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : refinement.retained)
    (points : Finset ((P.chart ⟨z.val, refinement.subset z.property⟩).Variables → ℤ)) :
    refinement.problem.ambientScore ambient z points =
      P.ambientScore ambient ⟨z.val, refinement.subset z.property⟩ points := rfl

noncomputable def conclusion {outputCost outputMass outputScore : ℝ}
    (out : refinement.problem.Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore where
  ambient := out.ambient
  marked := out.marked
  retained := out.retained
  subset := fun _ hz => refinement.subset (out.subset hz)
  mass := out.mass
  step := out.step
  step_pos := out.step_pos
  slice := out.slice
  dense := out.dense
  inside z := (out.inside z).trans
    (refinement.inside ⟨z.val, out.subset z.property⟩)
  score := out.score

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    (D : RationalFilteredNilmanifold L r d) (Fmark : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)

namespace AllocatedExternalCandidateProblem

variable {D Fmark φ marked observable weight cost massThreshold scoreThreshold}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

theorem exists_common_keep_refinement :
    ∃ (keep : LayerSamplerVariables G I n B → Prop)
      (refinement : P.Refinement cost
        (massThreshold / (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B)) scoreThreshold),
      ∀ z : refinement.problem.productive, (refinement.problem.chart z).keep = keep := by
  let code (z : A.Path) : Finset (LayerSamplerVariables G I n B) :=
    if hz : z ∈ P.productive then Finset.univ.filter (P.chart ⟨z, hz⟩).keep else ∅
  obtain ⟨chosen, hmass⟩ := A.law.exists_code_fiber_mass P.productive code
  let retained := P.productive.filter (fun z => code z = chosen)
  have hsub : retained ⊆ P.productive := Finset.filter_subset _ _
  have hmass' : massThreshold / (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B)
      ≤ A.law.mass retained := by
    have hcard : (Fintype.card (Finset (LayerSamplerVariables G I n B)) : ℝ) =
        (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B) := by
      simp only [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
    rw [hcard] at hmass
    exact (div_le_div_of_nonneg_right P.mass (by positivity)).trans hmass
  let refinement : P.Refinement cost
      (massThreshold / (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B)) scoreThreshold :=
    { retained := retained
      subset := hsub
      mass := hmass'
      cost_le := le_rfl
      step := fun z => (P.chart ⟨z.val, hsub z.property⟩).step
      step_pos := fun z => (P.chart ⟨z.val, hsub z.property⟩).step_pos
      slice := fun z => (P.chart ⟨z.val, hsub z.property⟩).slice
      dense := fun z => (P.chart ⟨z.val, hsub z.property⟩).dense
      inside := fun _ => Finset.Subset.refl _
      scoreLower := fun z => P.score ⟨z.val, hsub z.property⟩ }
  refine ⟨fun i => i ∈ chosen, refinement, ?_⟩
  intro z
  change (P.chart ⟨z.val, hsub z.property⟩).keep = _
  have hz : code z.val = chosen := (Finset.mem_filter.mp z.property).2
  have hc : Finset.univ.filter (P.chart ⟨z.val, hsub z.property⟩).keep = chosen := by
    simpa only [code, dite_eq_ite, dite_eq_left (hsub z.property)] using hz
  funext i
  apply propext
  rw [← hc]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem exists_common_keep_refinement_exp {p : ℝ}
    (hmass : 0 ≤ massThreshold)
    (hdim : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ p) :
    ∃ (keep : LayerSamplerVariables G I n B → Prop)
      (refinement : P.Refinement cost (massThreshold * Real.exp (-p)) scoreThreshold),
      ∀ z : refinement.problem.productive, (refinement.problem.chart z).keep = keep := by
  obtain ⟨keep, refinement, hkeep⟩ := P.exists_common_keep_refinement
  have hpow : (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B) ≤ Real.exp p := by
    calc
      _ ≤ (Real.exp 1) ^ Fintype.card (LayerSamplerVariables G I n B) :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
      _ = Real.exp (Fintype.card (LayerSamplerVariables G I n B)) := by
        rw [← Real.exp_nat_mul]
        simp only [mul_one]
      _ ≤ _ := Real.exp_le_exp.mpr hdim
  have hsmall : massThreshold * Real.exp (-p) ≤
      massThreshold / (2 : ℝ) ^ Fintype.card (LayerSamplerVariables G I n B) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hmass (by positivity) hpow
  let smaller : P.Refinement cost (massThreshold * Real.exp (-p)) scoreThreshold :=
    { refinement with mass := hsmall.trans refinement.mass }
  exact ⟨keep, smaller, hkeep⟩

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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
    {A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center}

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    {D : RationalFilteredNilmanifold L r d} {Fmark : NilpotentLieFiltration M t}
    {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}

namespace AllocatedExternalCandidateProblem

variable {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace Refinement
variable {P} {newCost newMass newScore : ℝ}
    (refinement : P.Refinement newCost newMass newScore)

noncomputable def restrictPaths (paths : Finset A.Path)
    (hpaths : paths ⊆ refinement.retained) {mass : ℝ} (hmass : mass ≤ A.law.mass paths) :
    P.Refinement newCost mass newScore where
  retained := paths
  subset := fun _ hz => refinement.subset (hpaths hz)
  mass := hmass
  cost_le := refinement.cost_le
  step z := refinement.step ⟨z.val, hpaths z.property⟩
  step_pos z := refinement.step_pos ⟨z.val, hpaths z.property⟩
  slice z := refinement.slice ⟨z.val, hpaths z.property⟩
  dense z := refinement.dense ⟨z.val, hpaths z.property⟩
  inside z := refinement.inside ⟨z.val, hpaths z.property⟩
  scoreLower z := refinement.scoreLower ⟨z.val, hpaths z.property⟩

theorem exists_common_label {Label : Type*} [Fintype Label] [Nonempty Label]
    (label : refinement.retained → Label) :
    ∃ chosen : Label, ∃ paths : Finset A.Path, ∃ hpaths : paths ⊆ refinement.retained,
      ∃ hmass : newMass / (Fintype.card Label : ℝ) ≤ A.law.mass paths,
        ∀ z : (refinement.restrictPaths paths hpaths hmass).retained,
          label ⟨z.val, hpaths z.property⟩ = chosen := by
  classical
  let code (z : A.Path) : Label :=
    if hz : z ∈ refinement.retained then label ⟨z, hz⟩ else Classical.choice inferInstance
  obtain ⟨chosen, hchosen⟩ := A.law.exists_code_fiber_mass refinement.retained code
  let paths := refinement.retained.filter (fun z => code z = chosen)
  have hpaths : paths ⊆ refinement.retained := Finset.filter_subset _ _
  have hmass : newMass / (Fintype.card Label : ℝ) ≤ A.law.mass paths :=
    (div_le_div_of_nonneg_right refinement.mass (Nat.cast_nonneg _)).trans hchosen
  refine ⟨chosen, paths, hpaths, hmass, ?_⟩
  intro z
  have he := (Finset.mem_filter.mp z.property).2
  simpa only [code, dite_eq_left (hpaths z.property)] using he

end Refinement
end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedExternalLocalSliceLaw
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

def retainedParameter (x : LayerSamplerVariables G I n B → ℤ) : C.Variables → ℤ :=
  fun i => x i.val

@[simp] theorem retainedParameter_parameter (u : C.Variables → ℤ) :
    C.retainedParameter (C.parameter u) = u := by
  funext i
  exact finiteSplitPoint_fixed C.keep u C.fixed i

noncomputable abbrev SlicePoint := ↥C.slice.integerPoints

noncomputable def sliceSite (u : C.SlicePoint) : A.Site :=
  C.site u.val (C.slice.integerPoints_subset_integerBox u.property)

@[simp] theorem sliceSite_val (u : C.SlicePoint) :
    (C.sliceSite u).val = C.parameter u.val := rfl

@[simp] theorem physical_sliceSite (u : C.SlicePoint) :
    A.physical C.path (C.sliceSite u) = C.physical u.val := rfl

noncomputable def localLaw : FiniteProbabilityWeights A.Site :=
  (FiniteProbabilityWeights.uniformFinset C.slice.integerPoints C.dense.nonempty).finitePushforward
    C.sliceSite

theorem localLaw_mean (f : A.Site → ℝ) :
    C.localLaw.mean f = 𝔼 u : C.SlicePoint, f (C.sliceSite u) := by
  let : Nonempty C.SlicePoint := C.dense.nonempty.to_subtype
  rw [localLaw, FiniteProbabilityWeights.mean_finitePushforward]
  exact FiniteProbabilityWeights.uniform_mean _

theorem localLaw_complexMean (f : A.Site → ℂ) :
    C.localLaw.complexMean f = 𝔼 u : C.SlicePoint, f (C.sliceSite u) := by
  let : Nonempty C.SlicePoint := C.dense.nonempty.to_subtype
  rw [localLaw, FiniteProbabilityWeights.complexMean_finitePushforward]
  exact FiniteProbabilityWeights.uniform_complexMean _

theorem localLaw_mean_parameter (f : (LayerSamplerVariables G I n B → ℤ) → ℝ) :
    C.localLaw.mean (fun site => f site.val) =
      𝔼 u ∈ C.slice.integerPoints, f (C.parameter u) := by
  rw [localLaw, FiniteProbabilityWeights.mean_finitePushforward]
  exact FiniteProbabilityWeights.uniformFinset_mean _ _ (fun u => f (C.parameter u))

theorem localLaw_complexMean_parameter (f : (LayerSamplerVariables G I n B → ℤ) → ℂ) :
    C.localLaw.complexMean (fun site => f site.val) =
      𝔼 u ∈ C.slice.integerPoints, f (C.parameter u) := by
  rw [localLaw, FiniteProbabilityWeights.complexMean_finitePushforward]
  exact FiniteProbabilityWeights.uniformFinset_complexMean _ _ (fun u => f (C.parameter u))

theorem localLaw_mean_physical (f : (X → ℤ) → ℝ) :
    C.localLaw.mean (fun site => f (A.physical C.path site)) =
      𝔼 u ∈ C.slice.integerPoints, f (C.physical u) :=
  C.localLaw_mean_parameter (fun x => f (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))

theorem localLaw_complexMean_physical (f : (X → ℤ) → ℂ) :
    C.localLaw.complexMean (fun site => f (A.physical C.path site)) =
      𝔼 u ∈ C.slice.integerPoints, f (C.physical u) :=
  C.localLaw_complexMean_parameter (fun x => f (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)))

theorem localLaw_support (site : A.Site) (hsite : 0 < C.localLaw.weight site) :
    ∃ u : C.Variables → ℤ, ∃ hu : u ∈ C.slice.integerPoints,
      site = C.site u (C.slice.integerPoints_subset_integerBox hu) ∧
      A.physical C.path site = C.physical u := by
  obtain ⟨u, hu, _⟩ :=
    (FiniteProbabilityWeights.finitePushforward_pos_iff
      (FiniteProbabilityWeights.uniformFinset C.slice.integerPoints C.dense.nonempty)
      C.sliceSite site).mp hsite
  refine ⟨u.val, u.property, hu.symm, ?_⟩
  rw [← hu]
  rfl

theorem localLaw_sliceSite_pos (u : C.SlicePoint) :
    0 < C.localLaw.weight (C.sliceSite u) := by
  apply (FiniteProbabilityWeights.finitePushforward_pos_iff
    (FiniteProbabilityWeights.uniformFinset C.slice.integerPoints C.dense.nonempty)
    C.sliceSite (C.sliceSite u)).mpr
  refine ⟨u, rfl, ?_⟩
  change 0 < (Fintype.card C.SlicePoint : ℝ)⁻¹
  let : Nonempty C.SlicePoint := C.dense.nonempty.to_subtype
  positivity

end AllocatedExternalLocalChart

namespace AllocatedExternalLocalCandidate

variable {A} {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)

noncomputable def siteValue (site : A.Site) : D.Space :=
  candidate.value (C.retainedParameter site.val)

@[simp] theorem siteValue_sliceSite (u : C.SlicePoint) :
    candidate.siteValue (C.sliceSite u) = candidate.value u.val := by
  unfold siteValue
  rw [C.sliceSite_val, C.retainedParameter_parameter]

theorem localLaw_score (observable : (X → ℤ) → D.Space → ℂ)
    (weight : (X → ℤ) → ℂ) :
    (C.localLaw.complexMean (fun site => weight (A.physical C.path site) *
      observable (A.physical C.path site) (candidate.siteValue site))).re =
      candidate.score observable weight := by
  unfold score siteValue
  have h := C.localLaw_complexMean_parameter (fun x =>
    weight (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val)) *
    observable (jointIntegerPhysicalSite x (C.path.1.val, C.path.2.val))
      (candidate.value (C.retainedParameter x)))
  simp only [C.retainedParameter_parameter] at h
  exact congrArg Complex.re h

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.ActualFixedSpatialSlicedSourceLog
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial.ActualFixedSpatialForecastSetup
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} [Fintype A] {Dmod : ℕ} {selected : A → Σ j, Fin (n j)}
variable {τ δslice : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)

omit [Fintype A] in
theorem transitionLip_le_Pcap : (s.L : ℝ) ≤ s.Pcap := by
  have h := s.hprimitiveCap
  have hpad : 0 ≤ paddedResidueDensityCap Empty 1 := by
    unfold paddedResidueDensityCap scalarCubeResidueDensityCap
    positivity
  norm_num [scalarCubePrimitiveEnvelope, scalarCubeCutoffDerivativeNumerator,
    scalarCubeGridBoundaryConstant] at h
  linarith [s.L.coe_nonneg]

omit [Fintype A] in
theorem transitionLip_le_exp : (s.L : ℝ) ≤ Real.exp s.pcap :=
  s.transitionLip_le_Pcap.trans s.hPcapp

end Erdos3.VectorPolynomial.ActualFixedSpatialForecastSetup

end

section

namespace Erdos3.VectorPolynomial.ActualFixedSpatialForecastSetup
open scoped BigOperators NNReal

variable {m : ℕ} {G : Type} [Fintype G]
variable {I : Fin m → Type} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {B : LayerSamplerAxis I n → Type} [∀ a, Fintype (B a)]
variable {J : Fin m → Type} [∀ j, Fintype (J j)]
variable {U : ∀ j, Submodule ℝ (J j → ℝ)}
variable {b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ}
variable {R σ : Fin m → ℝ} {S : LayerSamplerScale (G := G) B U b R σ}
variable {X : Type} [Fintype X] {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable {A : Type} {Dmod : ℕ} {selected : A → Σ j, Fin (n j)}
variable {τ δslice : ℝ}
variable (s : ActualFixedSpatialForecastSetup (X := X) (Eout := Eout) B U b S Dmod selected τ δslice)

noncomputable def slicedComparisonSourceLog (Ptest : ℝ) : ℝ :=
  2 + s.D * s.D + s.pcap + max 0 Ptest

theorem slicedComparisonSourceLog_bounds (Ptest : ℝ) :
    2 ≤ s.slicedComparisonSourceLog Ptest ∧
    s.D * s.D ≤ s.slicedComparisonSourceLog Ptest ∧
    (s.L : ℝ) ≤ Real.exp (s.slicedComparisonSourceLog Ptest) ∧
    Ptest ≤ s.slicedComparisonSourceLog Ptest := by
  have hD := mul_self_nonneg s.D
  have hc := s.hpcap
  have hmax : 0 ≤ max 0 Ptest := le_max_left _ _
  have htest : Ptest ≤ max 0 Ptest := le_max_right _ _
  have hpc : s.pcap ≤ s.slicedComparisonSourceLog Ptest := by
    unfold slicedComparisonSourceLog
    linarith
  refine ⟨?_, ?_, s.transitionLip_le_exp.trans (Real.exp_le_exp.mpr hpc), ?_⟩ <;>
    unfold slicedComparisonSourceLog <;> linarith

end Erdos3.VectorPolynomial.ActualFixedSpatialForecastSetup

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateStepZero
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped BigOperators Classical TensorProduct

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E J : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (J j)]
    {n : Fin m → ℕ} {B : LayerSamplerAxis I n → Type*} [∀ a, Fintype (B a)]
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

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {d : ℕ}
    (D : RationalFilteredNilmanifold L 0 d) (Fmark : NilpotentLieFiltration M 0)
    (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

namespace AllocatedExternalCandidateProblem

theorem ambientScore_one_eq (z : P.productive) :
    P.ambientScore 1 z (P.chart z).slice.integerPoints =
      (P.candidate z).score observable weight := by
  unfold ambientScore AllocatedExternalLocalCandidate.score AllocatedExternalLocalCandidate.value
  congr 2
  funext u
  congr 2
  apply congrArg QuotientGroup.mk
  exact (D.filtration.realification.externalCandidate_stepZero_group_eq_one _).trans
    (D.filtration.realification.externalCandidate_stepZero_group_eq_one _).symm

theorem conclusion_stepZero : Nonempty (P.Conclusion cost massThreshold scoreThreshold) := by
  classical
  refine ⟨{
    ambient := 1
    marked := ?_
    retained := P.productive
    subset := fun _ h => h
    mass := P.mass
    step := fun z => (P.chart z).step
    step_pos := fun z => (P.chart z).step_pos
    slice := fun z => (P.chart z).slice
    dense := fun z => (P.chart z).dense
    inside := fun _ _ h => h
    score := ?_
  }⟩
  · apply coefficients.injective
    ext α
    rw [coefficients_map]
    exact (Fmark.realification.externalCandidate_stepZero_coord_eq_zero _).trans
      (Fmark.realification.externalCandidate_stepZero_coord_eq_zero _).symm
  · intro z
    rw [P.ambientScore_one_eq]
    exact P.score z

end AllocatedExternalCandidateProblem
end Erdos3.VectorPolynomial

end

end OAI
end

