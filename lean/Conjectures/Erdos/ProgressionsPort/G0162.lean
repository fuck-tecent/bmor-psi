import Conjectures.Erdos.ProgressionsPort.G0055
import Conjectures.Erdos.ProgressionsPort.G0093
import Conjectures.Erdos.ProgressionsPort.G0160

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Lattices.ForecastOriginalSampleResidueFactor
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped Classical NNReal BigOperators

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (P : LayerSamplerAxis I n → Prop)
variable {A Y Site : Type*} [Fintype A] [Fintype Y]
variable (selected : A → Σ j : Fin m, Fin (n j)) (R : Fin m → ℝ)
variable (e : A → ScalarSiteExpansion Site) (k : ∀ a, (e a).Term) (site : Site)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (M : ℕ) (hd : ∀ a, (e a).period (k a) ∣ M)

noncomputable def forecastNormalizedResidues
    (label : ∀ j, Fin (n j) ⊕ E j → ZMod M) : ∀ a, ZMod ((e a).period (k a)) :=
  fun a => ZMod.castHom (hd a) (ZMod ((e a).period (k a)))
    (label (selected a).1 (.inl (selected a).2))

noncomputable def forecastNormalizedResidueFactor
    (ψ : AddChar (∀ j, Fin (n j) ⊕ E j → ZMod M) ℂ)
    (f : (Y → ℝ) × ((Σ _a : {a : LayerSamplerAxis I n // ¬P a}, Unit) → ℝ) → ℂ)
    (label : ∀ j, Fin (n j) ⊕ E j → ZMod M)
    (x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ)) : ℂ :=
  star (ψ label) * f (x.1, forecastNormalizedActiveCoordinates P x.2) *
    siteFamilyFactor e k site (forecastNormalizedResidues selected e k M hd label)
      (forecastNormalizedInactiveCoordinates selected R x.2)

theorem forecastNormalizedResidueFactor_bounds [NeZero M]
    (ψ : AddChar (∀ j, Fin (n j) ⊕ E j → ZMod M) ℂ)
    (f : (Y → ℝ) × ((Σ _a : {a : LayerSamplerAxis I n // ¬P a}, Unit) → ℝ) → ℂ)
    {Lf Lsite : ℝ≥0} (hf : ∀ x, ‖f x‖ ≤ 1) (hLf : LipschitzWith Lf f)
    {Tsite Dsite Csite Hsite : A → ℝ}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (hR : ∀ a, |R (selected a).1| ≤ 1)
    (label : ∀ j, Fin (n j) ⊕ E j → ZMod M) :
    (∀ x, ‖forecastNormalizedResidueFactor P selected R e k site M hd ψ f label x‖ ≤ 1) ∧
      LipschitzWith (Lf + Fintype.card A * Lsite)
        (forecastNormalizedResidueFactor P selected R e k site M hd ψ f label) := by
  let F := fun x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ) =>
    star (ψ label) * f (x.1, forecastNormalizedActiveCoordinates P x.2)
  let g := fun x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ) =>
    siteFamilyFactor e k site (forecastNormalizedResidues selected e k M hd label)
      (forecastNormalizedInactiveCoordinates selected R x.2)
  have hphase : ‖star (ψ label)‖ = 1 := by
    rw [norm_star, AddChar.norm_apply]
  have hactive : LipschitzWith 1 (fun x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ) =>
      (x.1, forecastNormalizedActiveCoordinates P x.2)) := by
    simpa only [Function.comp_def, one_mul, max_self] using
      (LipschitzWith.prod_fst (α := Y → ℝ) (β := LayerSamplerAxis I n → ℝ)).prodMk
        ((forecastNormalizedActiveCoordinates_lipschitz P).comp LipschitzWith.prod_snd)
  have hFL : LipschitzWith Lf F := by
    have hcomp : LipschitzWith Lf (fun x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ) =>
        f (x.1, forecastNormalizedActiveCoordinates P x.2)) := by
      simpa only [mul_one, Function.comp_def] using hLf.comp hactive
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (star (ψ label) * _) (star (ψ label) * _) ≤ _
    rw [dist_eq_norm, ← mul_sub, norm_mul, hphase, one_mul]
    simpa only [dist_eq_norm] using hcomp.dist_le_mul x y
  have hFb : ∀ x, ‖F x‖ ≤ 1 := by
    intro x
    change ‖star (ψ label) * _‖ ≤ 1
    rw [norm_mul, hphase, one_mul]
    exact hf _
  obtain ⟨hgb, hgL⟩ := siteFamilyFactor_bounds e he k site
    (forecastNormalizedResidues selected e k M hd label)
  have hinactive : LipschitzWith 1 (fun x : (Y → ℝ) × (LayerSamplerAxis I n → ℝ) =>
      forecastNormalizedInactiveCoordinates selected R x.2) := by
    simpa only [one_mul, Function.comp_def] using
      (forecastNormalizedInactiveCoordinates_lipschitz selected R hR).comp
        (LipschitzWith.prod_snd (α := Y → ℝ) (β := LayerSamplerAxis I n → ℝ))
  have hg : LipschitzWith (Fintype.card A * Lsite) g := by
    simpa only [mul_one, Function.comp_def] using hgL.comp hinactive
  have hgn : ∀ x, ‖g x‖ ≤ 1 := fun x => hgb _
  constructor
  · intro x
    change ‖F x * g x‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_mul (hFb x) (hgn x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := (lipschitz_mul_of_bounds
      (X := (Y → ℝ) × (LayerSamplerAxis I n → ℝ))
      F g hFL hg (Bf := 1) (Bg := 1) hFb hgn).dist_le_mul x y
    simpa only [one_mul, add_comm, F, g, forecastNormalizedResidueFactor] using hh

variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

omit [∀ j, Fintype (I j)] [Fintype Y] [∀ j, Fintype (E j)] in

theorem forecastNormalizedResidueFactor_mixed
    (ψ : AddChar (∀ j, Fin (n j) ⊕ E j → ZMod M) ℂ)
    (f : (Y → ℝ) × ((Σ _a : {a : LayerSamplerAxis I n // ¬P a}, Unit) → ℝ) → ℂ)
    (hR : ∀ j, R j ≠ 0)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ) (y : Y → ℝ) :
    forecastNormalizedResidueFactor P selected R e k site M hd ψ f
      (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M)) (fun a => (deck j a : ZMod M)))
      (y, allocatedFullMixedSiteValue (R := R) U b w) =
    star (ψ (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M)) (fun a => (deck j a : ZMod M)))) *
      f (y, forecastNormalizedActiveCoordinates P (allocatedFullMixedSiteValue (R := R) U b w)) *
      siteFamilyFactor e k site
        (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
        (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
          basisAxisScale (b (selected a).1) (selected a).2) := by
  unfold forecastNormalizedResidueFactor forecastNormalizedResidues
  simp only [Sum.elim_inl, map_intCast]
  rw [forecastNormalizedInactiveCoordinates_mixed selected R U b hR w]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

theorem forecastDensity_normalized_bounds {Y : Type*} [PseudoMetricSpace Y]
    (density : Y → ℝ) (C L : ℝ≥0) (hbound : ∀ y, |density y| ≤ (C : ℝ))
    (hLips : LipschitzWith L density) :
    let F := fun y => (density y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)
    (∀ y, ‖F y‖ ≤ 1) ∧ LipschitzWith L F ∧
      (∀ y, (density y : ℂ) = (((C : ℝ) + 1 : ℝ) : ℂ) * F y) := by
  intro F
  have hpos : (0 : ℝ) < C + 1 := by positivity
  have hden : ‖(((C : ℝ) + 1 : ℝ) : ℂ)‖ = (C : ℝ) + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hpos.le]
  refine ⟨?_, ?_, ?_⟩
  · intro y
    change ‖(density y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)‖ ≤ 1
    rw [norm_div, hden, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_one hpos).mpr ((hbound y).trans (by linarith))
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((density x : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ))
      ((density y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)) ≤ (L : ℝ) * dist x y
    rw [dist_eq_norm, ← sub_div, norm_div, ← Complex.ofReal_sub, Complex.norm_real, hden]
    have hd := hLips.dist_le_mul x y
    rw [dist_eq_norm] at hd
    exact (div_le_self (norm_nonneg _) (by linarith [C.coe_nonneg] : (1 : ℝ) ≤ C + 1)).trans hd
  · intro y
    change (density y : ℂ) = (((C : ℝ) + 1 : ℝ) : ℂ) *
      ((density y : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

variable {m : ℕ} {G X Spatial : Type*} [Fintype G] [Fintype X] [Fintype Spatial]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Output" => (Σ _a : Active, Unit)

include hR in
theorem exists_forecastDensityResidueFactor
    (density : ((Spatial → ℝ) × (Output → ℝ)) → ℝ)
    (C L : ℝ≥0) (hbound : ∀ y, |density y| ≤ (C : ℝ))
    (hLips : LipschitzWith L density)
    {A Site : Type*} [Fintype A]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    {N : ℕ} [NeZero N]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod N) ℂ)
    (M : ℕ) [NeZero M] (hM : orderOf χ ∣ M)
    (e : A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (k : ∀ a, (e a).Term) (site : Site)
    (hd : ∀ a, (e a).period (k a) ∣ M) :
    ∃ mask : AddChar (X → ZMod M) ℂ,
      ∃ F : (∀ j, Fin (n j) ⊕ Eout j → ZMod M) →
        ((Spatial → ℝ) × (LayerSamplerAxis I n → ℝ)) → ℂ,
        (∀ u, ‖mask u‖ = 1) ∧
        (∀ label y, ‖F label y‖ ≤ 1) ∧
        (∀ label, LipschitzWith (L + Fintype.card A * Lsite) (F label)) ∧
        ∀ (u : X → ℤ) (deck : ∀ j, Eout j → ℤ)
          (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (y : Spatial → ℝ),
          (density (y, forecastNormalizedActiveCoordinates short
            (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
            star (χ (fun o => (forecastCongruenceOutput (R := ℤ) short u
              (fun j => Sum.elim (w j).2 (deck j)) o : ZMod N))) *
            siteFamilyFactor e k site
              (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
              (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
                basisAxisScale (basis (selected a).1) (selected a).2) =
          (((C : ℝ) + 1 : ℝ) : ℂ) * star (mask (fun x => (u x : ZMod M))) *
            F (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M))
              (fun i => (deck j i : ZMod M)))
              (y, allocatedFullMixedSiteValue (R := R) U basis w) := by
  let normalized := fun z => (density z : ℂ) / (((C : ℝ) + 1 : ℝ) : ℂ)
  have hb := forecastDensity_normalized_bounds density C L hbound hLips
  obtain ⟨mask, coeff, hmask, hcoeff, heq, hstar⟩ :=
    exists_forecastSpatialCharacterSplit short χ M hM
  let F := forecastNormalizedResidueFactor short selected R e k site M hd coeff (normalized)
  have hRabs : ∀ a, |R (selected a).1| ≤ 1 := fun a => by
    rw [abs_of_pos (hR (selected a).1)]
    exact hR1 a
  have hF := forecastNormalizedResidueFactor_bounds short selected R e k site M hd coeff
    (normalized) hb.1 hb.2.1 he hRabs
  refine ⟨mask, F, hmask, ?_, ?_, ?_⟩
  · intro label y
    exact (hF label).1 y
  · intro label
    exact (hF label).2
  · intro u deck w y
    dsimp only [F]
    rw [forecastNormalizedResidueFactor_mixed short selected R e k site M hd U basis coeff
      (normalized) (fun j => (hR j).ne') w deck y]
    have hlabels : (fun j i => ((Sum.elim (w j).2 (deck j) i : ℤ) : ZMod M)) =
        (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M))
          (fun i => (deck j i : ZMod M))) := by
      funext j i
      cases i <;> rfl
    rw [hb.2.2, hstar, hlabels]
    ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
  [∀ a, DecidableEq (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Output" => (Σ _a : Active, Unit)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Domain" => ((Spatial → ℝ) × (Output → ℝ))
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short
local notation "hamin" => unitProfilePrincipalLowerBound_pos B

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

local notation "density" => allocatedOriginalSampleForecastDensity (X := X)
  B U basis S s root D hp hW hL hB lower width
local notation "cap" => allocatedOriginalForecastCap (X := X) B U basis S s hδ
local notation "lip" => allocatedOriginalForecastLip (X := X) B U basis S s hδ

local notation "normalized" => allocatedOriginalSampleNormalizedForecast (X := X)
  B U basis S s root D hp hW hL hB lower width hδ

include hR hσ hw hl in

theorem allocatedOriginalSampleNormalizedForecast_supported_bounds
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W) :
    (∀ y, ‖normalized sample y‖ ≤ 1) ∧ LipschitzWith lip (normalized sample) ∧
      (∀ y, (density sample y : ℂ) = (((cap : ℝ) + 1 : ℝ) : ℂ) * normalized sample y) := by
  exact allocatedFixedPathForecastDensity_normalized_bounds (X := X)
    B short R σ s root D hp hW hL (fun j => (hR j).ne') hB lower width
    hamin hδ (fun a => unitProfilePrincipalLowerBound_le B a.val) hw hl (noise sample)
    (allocatedSampleRestrictedProfileNoise_short_abs_le B U basis hR hσ S sample hs)
    zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])

include hR hσ hw hl in

theorem exists_forecastOriginalSampleResidueFactor
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + W)
    {A Site : Type*} [Fintype A]
    {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
    (selected : A → Σ j : Fin m, Fin (n j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1)
    {N : ℕ} [NeZero N]
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X Eout short) → ZMod N) ℂ)
    (M : ℕ) [NeZero M] (hM : orderOf χ ∣ M)
    (e : A → ScalarSiteExpansion Site)
    {Tsite Dsite Csite Hsite : A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ a, (e a).Bounds (Tsite a) (Dsite a) (Csite a) Lsite (Hsite a))
    (k : ∀ a, (e a).Term) (site : Site)
    (hd : ∀ a, (e a).period (k a) ∣ M) :
    ∃ mask : AddChar (X → ZMod M) ℂ,
      ∃ F : (∀ j, Fin (n j) ⊕ Eout j → ZMod M) →
        ((Spatial → ℝ) × (LayerSamplerAxis I n → ℝ)) → ℂ,
        (∀ u, ‖mask u‖ = 1) ∧
        (∀ label y, ‖F label y‖ ≤ 1) ∧
        (∀ label, LipschitzWith (lip + Fintype.card A * Lsite) (F label)) ∧
        ∀ (u : X → ℤ) (deck : ∀ j, Eout j → ℤ)
          (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (y : Spatial → ℝ),
          (density sample (y, forecastNormalizedActiveCoordinates short
            (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
            star (χ (fun o => (forecastCongruenceOutput (R := ℤ) short u
              (fun j => Sum.elim (w j).2 (deck j)) o : ZMod N))) *
            siteFamilyFactor e k site
              (fun a => ((w (selected a).1).2 (selected a).2 : ZMod ((e a).period (k a))))
              (fun a => ((w (selected a).1).2 (selected a).2 : ℝ) /
                basisAxisScale (basis (selected a).1) (selected a).2) =
          (((cap : ℝ) + 1 : ℝ) : ℂ) * star (mask (fun x => (u x : ZMod M))) *
            F (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M))
              (fun i => (deck j i : ZMod M)))
              (y, allocatedFullMixedSiteValue (R := R) U basis w) := by
  have hb := allocatedOriginalSampleNormalizedForecast_supported_bounds (X := X)
    B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl sample hs hroot
  obtain ⟨mask, coeff, hmask, hcoeff, heq, hstar⟩ :=
    exists_forecastSpatialCharacterSplit short χ M hM
  let F := forecastNormalizedResidueFactor short selected R e k site M hd coeff (normalized sample)
  have hRabs : ∀ a, |R (selected a).1| ≤ 1 := fun a => by
    rw [abs_of_pos (hR (selected a).1)]
    exact hR1 a
  have hF := forecastNormalizedResidueFactor_bounds short selected R e k site M hd coeff
    (normalized sample) hb.1 hb.2.1 he hRabs
  refine ⟨mask, F, hmask, ?_, ?_, ?_⟩
  · intro label y
    exact (hF label).1 y
  · intro label
    exact (hF label).2
  · intro u deck w y
    dsimp only [F]
    rw [forecastNormalizedResidueFactor_mixed short selected R e k site M hd U basis coeff
      (normalized sample) (fun j => (hR j).ne') w deck y]
    have hlabels : (fun j i => ((Sum.elim (w j).2 (deck j) i : ℤ) : ZMod M)) =
        (fun j => Sum.elim (fun i => ((w j).2 i : ZMod M))
          (fun i => (deck j i : ZMod M))) := by
      funext j i
      cases i <;> rfl
    rw [hb.2.2, hstar, hlabels]
    ring

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.NormalizedDeterminantCutoff
noncomputable section
namespace OAI

section

namespace Erdos3

open scoped BigOperators NNReal

theorem unitTestClip_lipschitz : LipschitzWith 1 unitTestClip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

theorem unitTestClip_eq_self {x : ℝ} (hx : |x| ≤ 1) : unitTestClip x = x := by
  rcases abs_le.mp hx with ⟨hl, hu⟩
  simp only [unitTestClip, min_eq_right hu, max_eq_right hl]

theorem unitTestClip_norm_le_one (x : ℝ) : ‖unitTestClip x‖ ≤ 1 := by
  simpa only [Real.norm_eq_abs, abs_le, Set.mem_Icc] using unitTestClip_mem x

noncomputable def clippedSelectedDeterminant {A : Type*} (n : ℕ)
    (coords : Fin n → Fin n → A) (x : A → ℝ) : ℝ :=
  Matrix.det (Matrix.of (fun i j => unitTestClip (x (coords i j))))

theorem clippedSelectedDeterminant_eq_det {A : Type*} (n : ℕ)
    (coords : Fin n → Fin n → A) (x : A → ℝ)
    (hx : ∀ i j, |x (coords i j)| ≤ 1) :
    clippedSelectedDeterminant n coords x = Matrix.det (Matrix.of (fun i j => x (coords i j))) := by
  unfold clippedSelectedDeterminant
  congr 1
  funext i j
  exact unitTestClip_eq_self (hx i j)

private theorem real_perm_sign_norm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.sign σ : ℤ) : ℝ)‖ = 1 := by
  rw [Real.norm_eq_abs, ← Int.cast_abs, Equiv.Perm.sign_abs, Int.cast_one]

theorem clippedSelectedDeterminant_lipschitz {A : Type*} [Fintype A]
    (n : ℕ) (coords : Fin n → Fin n → A) :
    LipschitzWith ((n * n.factorial : ℕ) : ℝ≥0) (clippedSelectedDeterminant n coords) := by
  classical
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hprod (σ : Equiv.Perm (Fin n)) :
      ‖(∏ i, unitTestClip (x (coords (σ i) i))) -
        ∏ i, unitTestClip (y (coords (σ i) i))‖ ≤ (n : ℝ) * dist x y := by
    calc
      _ ≤ ∑ i : Fin n, ‖unitTestClip (x (coords (σ i) i)) -
          unitTestClip (y (coords (σ i) i))‖ :=
        VectorPolynomial.norm_finset_prod_sub_prod_le_sum Finset.univ _ _
          (fun i _ => unitTestClip_norm_le_one _) (fun i _ => unitTestClip_norm_le_one _)
      _ ≤ ∑ _i : Fin n, dist x y := by
        apply Finset.sum_le_sum
        intro i hi
        rw [← dist_eq_norm]
        exact (unitTestClip_lipschitz.dist_le_mul _ _).trans (by
          simpa using dist_le_pi_dist x y (coords (σ i) i))
      _ = (n : ℝ) * dist x y := by simp
  rw [dist_eq_norm, clippedSelectedDeterminant, clippedSelectedDeterminant,
    Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n),
        ‖((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, unitTestClip (x (coords (σ i) i))) -
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * (∏ i, unitTestClip (y (coords (σ i) i)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), (n : ℝ) * dist x y := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [← mul_sub, norm_mul, real_perm_sign_norm, one_mul]
      exact hprod σ
    _ = ↑((n * n.factorial : ℕ) : ℝ≥0) * dist x y := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring

end Erdos3

end

section

namespace Erdos3
open scoped NNReal Classical

noncomputable def normalizedDeterminantCutoff {A : Type*} (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) (κ : ℝ) (x : A → ℝ) : ℝ :=
  max (scalarBadSublevelRamp κ (clippedSelectedDeterminant n (coords 0) x))
    (scalarBadSublevelRamp κ (clippedSelectedDeterminant n (coords 1) x))

theorem normalizedDeterminantCutoff_range {A : Type*} (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) (κ : ℝ) (x : A → ℝ) :
    normalizedDeterminantCutoff n coords κ x ∈ Set.Icc (0 : ℝ) 1 := by
  exact ⟨(scalarBadSublevelRamp_range κ _).1.trans (le_max_left _ _),
    max_le (scalarBadSublevelRamp_range κ _).2 (scalarBadSublevelRamp_range κ _).2⟩

theorem normalizedDeterminantCutoff_lipschitz {A : Type*} [Fintype A] (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) {κ : ℝ} (hκ : 0 < κ) :
    LipschitzWith (⟨2 / κ, by positivity⟩ * ((n * n.factorial : ℕ) : ℝ≥0))
      (normalizedDeterminantCutoff n coords κ) := by
  unfold normalizedDeterminantCutoff
  have h (b : Fin 2) := (scalarBadSublevelRamp_lipschitz hκ).comp
    (clippedSelectedDeterminant_lipschitz n (coords b))
  simpa only [max_self, Function.comp_def] using (h 0).max (h 1)

theorem normalizedDeterminantCutoff_eq_one {A : Type*} (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) {κ : ℝ} (hκ : 0 < κ)
    (x : A → ℝ) (hx : ∀ b i j, |x (coords b i j)| ≤ 1)
    (hbad : ∃ b : Fin 2, |Matrix.det (fun i j => x (coords b i j))| ≤ κ / 2) :
    normalizedDeterminantCutoff n coords κ x = 1 := by
  obtain ⟨b, hb⟩ := hbad
  have he : clippedSelectedDeterminant n (coords b) x = Matrix.det (fun i j => x (coords b i j)) := by
    unfold clippedSelectedDeterminant
    congr 1
    funext i j
    exact unitTestClip_eq_self (hx b i j)
  have hb1 : scalarBadSublevelRamp κ (clippedSelectedDeterminant n (coords b) x) = 1 :=
    scalarBadSublevelRamp_eq_one hκ (by rw [he]; exact hb)
  apply le_antisymm (normalizedDeterminantCutoff_range n coords κ x).2
  fin_cases b
  · exact hb1 ▸ le_max_left _ _
  · exact hb1 ▸ le_max_right _ _

theorem normalizedDeterminantCutoff_eq_zero {A : Type*} (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) {κ : ℝ} (hκ : 0 < κ)
    (x : A → ℝ) (hx : ∀ b i j, |x (coords b i j)| ≤ 1)
    (hgood : ∀ b : Fin 2, κ ≤ |Matrix.det (fun i j => x (coords b i j))|) :
    normalizedDeterminantCutoff n coords κ x = 0 := by
  have he (b : Fin 2) : clippedSelectedDeterminant n (coords b) x =
      Matrix.det (fun i j => x (coords b i j)) := by
    unfold clippedSelectedDeterminant
    congr 1
    funext i j
    exact unitTestClip_eq_self (hx b i j)
  have hz (b : Fin 2) : scalarBadSublevelRamp κ (clippedSelectedDeterminant n (coords b) x) = 0 :=
    scalarBadSublevelRamp_eq_zero hκ (by rw [he]; exact hgood b)
  simp only [normalizedDeterminantCutoff, hz, max_self]

theorem normalizedDeterminantCutoff_indicator_bounds {A : Type*} (n : ℕ)
    (coords : Fin 2 → Fin n → Fin n → A) {κ : ℝ} (hκ : 0 < κ)
    (x : A → ℝ) (hx : ∀ b i j, |x (coords b i j)| ≤ 1) :
    (if ∃ b : Fin 2, |Matrix.det (fun i j => x (coords b i j))| ≤ κ / 2 then (1 : ℝ) else 0) ≤
      normalizedDeterminantCutoff n coords κ x ∧
    normalizedDeterminantCutoff n coords κ x ≤
      (if ∃ b : Fin 2, |Matrix.det (fun i j => x (coords b i j))| ≤ κ then (1 : ℝ) else 0) := by
  constructor
  · split_ifs with hbad
    · exact (normalizedDeterminantCutoff_eq_one n coords hκ x hx hbad).ge
    · exact (normalizedDeterminantCutoff_range n coords κ x).1
  · split_ifs with hbad
    · exact (normalizedDeterminantCutoff_range n coords κ x).2
    · exact (normalizedDeterminantCutoff_eq_zero n coords hκ x hx
        (fun b => le_of_lt (lt_of_not_ge (fun h => hbad ⟨b,h⟩)))).le

noncomputable def spatialMatrixBlockCutoff {G P : Type*} {n : ℕ}
    (e : Fin 2 × Fin n ↪ G) (κ : ℝ) (x : Option (G ⊕ P) × Fin n → ℝ) : ℝ :=
  normalizedDeterminantCutoff n (fun b i j => spatialMatrixBlockSlot e (b,j,i)) κ x

theorem spatialMatrixBlockCutoff_range {G P : Type*} {n : ℕ}
    (e : Fin 2 × Fin n ↪ G) (κ : ℝ) (x : Option (G ⊕ P) × Fin n → ℝ) :
    spatialMatrixBlockCutoff e κ x ∈ Set.Icc (0 : ℝ) 1 := by
  exact normalizedDeterminantCutoff_range n
    (fun b i j => spatialMatrixBlockSlot (P := P) e (b,j,i)) κ x

theorem spatialMatrixBlockCutoff_lipschitz {G P : Type*} [Fintype G] [Fintype P] {n : ℕ}
    (e : Fin 2 × Fin n ↪ G) {κ : ℝ} (hκ : 0 < κ) :
    LipschitzWith (⟨2 / κ, by positivity⟩ * ((n * n.factorial : ℕ) : ℝ≥0))
      (spatialMatrixBlockCutoff (P := P) e κ) := by
  unfold spatialMatrixBlockCutoff
  exact normalizedDeterminantCutoff_lipschitz n
    (fun b i j => spatialMatrixBlockSlot (P := P) e (b,j,i)) hκ

theorem spatialMatrixBlockCutoff_indicator_bounds {G P : Type*} {n : ℕ}
    (e : Fin 2 × Fin n ↪ G) (V : Option (G ⊕ P) × Fin n → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (z : Option (G ⊕ P) × Fin n → ℤ)
    (hz : ∀ t, |(z t : ℝ) / V t| ≤ 1) :
    (if spatialMatrixBlockBad e V (κ / 2) z then (1 : ℝ) else 0) ≤
      spatialMatrixBlockCutoff e κ (fun t => (z t : ℝ) / V t) ∧
    spatialMatrixBlockCutoff e κ (fun t => (z t : ℝ) / V t) ≤
      (if spatialMatrixBlockBad e V κ z then (1 : ℝ) else 0) := by
  unfold spatialMatrixBlockBad spatialMatrixBlockCutoff spatialMatrixNormalizedEntries
  have hh := normalizedDeterminantCutoff_indicator_bounds n
    (fun b i j => spatialMatrixBlockSlot (P := P) e (b,j,i)) hκ
    (fun t => (z t : ℝ) / V t) (fun _ _ _ => hz _)
  split_ifs at hh ⊢ <;> exact hh

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.SpatialMatrixCutoffBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem nat_mul_factorial_le_exp_square (n : ℕ) :
    ((n * n.factorial : ℕ) : ℝ) ≤ Real.exp (((n : ℝ) + 1) ^ 2) := by
  have hn : (n : ℝ) ≤ Real.exp (n : ℝ) := by
    have h := Real.add_one_le_exp (n : ℝ)
    linarith
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  have hp : (n : ℝ) ^ n ≤ Real.exp ((n : ℝ) * n) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hn n
  calc
    _ = (n : ℝ) * n.factorial := by push_cast; rfl
    _ ≤ Real.exp (n : ℝ) * Real.exp ((n : ℝ) * n) :=
      mul_le_mul hn (hf.trans hp) (Nat.cast_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((n : ℝ) + (n : ℝ) * n) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem determinantCutoff_lip_le_exp (n : ℕ) {κ K : ℝ}
    (hκ : 0 < κ) (hK : κ⁻¹ ≤ Real.exp K) :
    (2 / κ) * ((n * n.factorial : ℕ) : ℝ) ≤
      Real.exp (K + ((n : ℝ) + 1) ^ 2 + 1) := by
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc
    _ = (2 * κ⁻¹) * ((n * n.factorial : ℕ) : ℝ) := by rw [div_eq_mul_inv]
    _ ≤ (Real.exp 1 * Real.exp K) * Real.exp (((n : ℝ) + 1) ^ 2) := by
      gcongr
      exact nat_mul_factorial_le_exp_square n
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

theorem spatialMatrixBlockCutoff_lip_exp_budget {n : ℕ} (hn : 0 < n)
    {η E : ℝ} (hη : 0 < η) (hE : 0 ≤ E) (hηb : η⁻¹ ≤ Real.exp E) :
    (2 / spatialMatrixBlockThreshold n η) * ((n * n.factorial : ℕ) : ℝ) ≤
      Real.exp (smoothMatrixBlockThresholdLogBudget (2 * n * n) n 2 E +
        ((n : ℝ) + 1) ^ 2 + 1) :=
  determinantCutoff_lip_le_exp n (spatialMatrixBlockThreshold_pos hn hη)
    (spatialMatrixBlockThreshold_inverse_le_exp hn hη hE hηb)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.JointExceptionalPolynomialBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem exists_spatialMatrixBlock_polynomial_budget :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {P E : ℝ} {n : ℕ}, 0 ≤ P →
      (n : ℝ) ≤ P → 0 ≤ E → E ≤ P →
      smoothMatrixBlockThresholdLogBudget (2*n*n) n 2 E + ((n : ℝ)+1)^2+1 ≤
        (P+A)^A ∧
      smoothMatrixBlockWidthLogBudget (2*n*n) n 2 E ≤ (P+A)^A := by
  let c : ℕ := ⌈(probabilityProfileLipschitz : ℝ)⌉₊
  have hc : (probabilityProfileLipschitz : ℝ) ≤ (c : ℝ) := Nat.le_ceil _
  let p : Polynomial ℕ :=
    2 * Polynomial.X ^ 3 + 2 +
      2 * Polynomial.X ^ 3 * (11 * Polynomial.X ^ 2 + 11 * Polynomial.X + 5) +
      3 * Polynomial.X ^ 2 + 2 * Polynomial.X + 10 + Polynomial.C c
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget p
  refine ⟨A, hA, ?_⟩
  intro P E n hP hn hE hEP
  have hthreshold : smoothMatrixBlockThresholdLogBudget (2*n*n) n 2 E ≤
      2*P^3+2+2*P^3*(11*P^2+11*P+5) := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hstep : smoothMatrixBlockThresholdLogBudget (2*n*n) n 2 E =
        2*(n : ℝ)^3+2+2*(n : ℝ)^3*(11*(n : ℝ)^2+10*n+E+5) := by
      unfold smoothMatrixBlockThresholdLogBudget smoothMatrixBlockConstantLogBudget
      push_cast
      ring
    rw [hstep]
    calc
      _ ≤ 2*P^3+2+2*P^3*(11*P^2+10*P+P+5) := by gcongr
      _ = _ := by ring
  have hev : Polynomial.eval₂ (Nat.castRingHom ℝ) P p =
      2*P^3+2+2*P^3*(11*P^2+11*P+5)+3*P^2+2*P+10+c := by
    simp [p, Polynomial.eval₂_pow]
  have hbudget := hbound P hP
  rw [hev] at hbudget
  constructor
  · apply le_trans _ hbudget
    have hsq : ((n : ℝ)+1)^2 ≤ (P+1)^2 := by gcongr
    nlinarith [Nat.cast_nonneg (α := ℝ) c, sq_nonneg P]
  · apply le_trans _ hbudget
    have heq : smoothMatrixBlockWidthLogBudget (2*n*n) n 2 E =
        smoothMatrixBlockThresholdLogBudget (2*n*n) n 2 E +
          3*(n : ℝ)^2+2*n+9+probabilityProfileLipschitz := by
      unfold smoothMatrixBlockWidthLogBudget smoothMatrixBlockMeshLogBudget
      push_cast
      ring
    rw [heq]
    have hsq : (n : ℝ)^2 ≤ P^2 := by gcongr
    nlinarith

end Erdos3

end

section

namespace Erdos3

theorem exists_jointExceptional_polynomial_budget :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {P₀ g₀ : ℝ} {n : ℕ}, 0 ≤ P₀ →
      (n : ℝ) ≤ P₀ → 0 ≤ g₀ → g₀ ≤ P₀ →
      smoothMatrixBlockThresholdLogBudget (2*n*n) n 2 (g₀+8) +
          ((n : ℝ)+1)^2+1 ≤ (P₀+A)^A ∧
      smoothMatrixBlockWidthLogBudget (2*n*n) n 2 (g₀+8) ≤ (P₀+A)^A := by
  obtain ⟨a, ha, hbudget⟩ := exists_spatialMatrixBlock_polynomial_budget
  refine ⟨a + 8, by omega, ?_⟩
  intro P₀ g₀ n hP hn hg hgP
  obtain ⟨hthreshold, hwidth⟩ := hbudget (P := P₀ + 8) (E := g₀ + 8)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hbase : (P₀ + 8 + a : ℝ) = P₀ + (a + 8 : ℕ) := by push_cast; ring
  have hpow : (P₀ + 8 + a : ℝ)^a ≤ (P₀ + (a + 8 : ℕ))^(a + 8) := by
    rw [hbase]
    apply pow_le_pow_right₀
    · push_cast
      linarith
    · omega
  exact ⟨hthreshold.trans hpow, hwidth.trans hpow⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.JointExceptionalGainBudget
noncomputable section
namespace OAI

section

namespace Erdos3

noncomputable def jointSpatialError (gainLog : ℝ) : ℝ :=
  Real.exp (-gainLog) / 128

private theorem jointExceptional_exp_eight : (256 : ℝ) ≤ Real.exp 8 := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h 8
  norm_num [← Real.exp_nat_mul] at hp ⊢
  exact hp

theorem jointSpatialError_pos (gainLog : ℝ) : 0 < jointSpatialError gainLog := by
  unfold jointSpatialError
  positivity

theorem jointSpatialError_inverse_le_exp (gainLog : ℝ) :
    (jointSpatialError gainLog)⁻¹ ≤ Real.exp (gainLog + 8) := by
  have he : 0 < Real.exp gainLog := Real.exp_pos _
  calc
    (jointSpatialError gainLog)⁻¹ = 128 * Real.exp gainLog := by
      simp [jointSpatialError, Real.exp_neg]
    _ ≤ Real.exp 8 * Real.exp gainLog := by
      exact mul_le_mul_of_nonneg_right (by linarith [jointExceptional_exp_eight]) he.le
    _ = Real.exp (gainLog + 8) := by rw [← Real.exp_add]; congr 1; ring

theorem jointExceptionalGainBudget {gainLog gain P : ℝ}
    (hg : 0 ≤ gainLog) (hP : gainLog + 8 ≤ P)
    (hgain : Real.exp (-gainLog) ≤ gain) :
    Real.exp (-(gainLog + 8)) + jointSpatialError gainLog / 2 +
      6 * positiveProjectionAccuracy P ≤ (gain / 4) / 4 := by
  have he : 0 < Real.exp (-gainLog) := Real.exp_pos _
  have hshift : Real.exp (-(gainLog + 8)) ≤ Real.exp (-gainLog) / 256 := by
    rw [neg_add, Real.exp_add, Real.exp_neg (8 : ℝ), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left he.le (by norm_num) jointExceptional_exp_eight
  have hprecision : positiveProjectionAccuracy P ≤ Real.exp (-gainLog) / 256 := by
    apply le_trans _ hshift
    apply Real.exp_le_exp.mpr
    change -(2 * P + 4) ≤ -(gainLog + 8)
    linarith
  unfold jointSpatialError
  linarith

theorem exists_jointSpatialError_polynomial_budget :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {P₀ gainLog : ℝ} {n : ℕ}, 0 ≤ P₀ →
      0 < n → (n : ℝ) ≤ P₀ → 0 ≤ gainLog → gainLog ≤ P₀ →
      (spatialMatrixBlockThreshold n (jointSpatialError gainLog))⁻¹ ≤
          Real.exp ((P₀ + A)^A) ∧
      (2 / spatialMatrixBlockThreshold n (jointSpatialError gainLog)) *
          ((n * n.factorial : ℕ) : ℝ) ≤ Real.exp ((P₀ + A)^A) ∧
      smoothMatrixBlockWidthLogBudget (2*n*n) n 2 (gainLog+8) ≤ (P₀+A)^A := by
  obtain ⟨A, hA, hbudget⟩ := exists_jointExceptional_polynomial_budget
  refine ⟨A, hA, ?_⟩
  intro P₀ gainLog n hP hn hnP hg hgP
  obtain ⟨hthreshold, hwidth⟩ := hbudget hP hnP hg hgP
  have hη := jointSpatialError_pos gainLog
  have hηb := jointSpatialError_inverse_le_exp gainLog
  have hE : 0 ≤ gainLog + 8 := by linarith
  have hthreshold' : smoothMatrixBlockThresholdLogBudget (2*n*n) n 2
      (gainLog+8) ≤ (P₀+A)^A := by nlinarith [sq_nonneg ((n : ℝ)+1)]
  exact ⟨(spatialMatrixBlockThreshold_inverse_le_exp hn hη hE hηb).trans
      (Real.exp_le_exp.mpr hthreshold'),
    (spatialMatrixBlockCutoff_lip_exp_budget hn hη hE hηb).trans
      (Real.exp_le_exp.mpr hthreshold), hwidth⟩

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.PreparedCenteredForecastPathLogEnvelope
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators

theorem preparedCenteredForecast_badRadius_bound
    {X : Type*} [Fintype X] (m : ℕ) (stride : X → ℕ)
    {gainLog Qstride : ℝ} (hgainLog : 0 ≤ gainLog)
    (hstride : ∀ x, (stride x : ℝ) ≤ Real.exp Qstride) :
    (((∏ x, stride x) ^ 2 * (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) *
      quantitativeBadPrimeRadius (gainLog + 8)) : ℕ) : ℝ) ≤
      Real.exp (2 * Fintype.card X * Qstride +
        (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11) := by
  let correction := smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)
  have hprod : ((∏ x, stride x : ℕ) : ℝ) ≤ Real.exp (Fintype.card X * Qstride) := by
    calc
      _ = ∏ x, (stride x : ℝ) := by simp only [Nat.cast_prod]
      _ ≤ ∏ _x : X, Real.exp Qstride :=
        Finset.prod_le_prod₀ (fun x _ => Nat.cast_nonneg (stride x)) (fun x _ => hstride x)
      _ = Real.exp (Fintype.card X * Qstride) := by
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  have hcorrection : (correction : ℝ) ≤ Real.exp correction := by
    linarith [Real.add_one_le_exp (correction : ℝ)]
  have hradius : (quantitativeBadPrimeRadius (gainLog + 8) : ℝ) ≤ Real.exp (gainLog + 11) := by
    simpa only [show gainLog + 8 + 3 = gainLog + 11 by ring] using
      (quantitativeBadPrimeRadius_bounds (show 0 ≤ gainLog + 8 by linarith)).2.1
  have hproduct := mul_le_mul
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2)
    (mul_le_mul hcorrection hradius (Nat.cast_nonneg _) (Real.exp_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (sq_nonneg (Real.exp (Fintype.card X * Qstride)))
  calc
    _ = ((∏ x, stride x : ℕ) : ℝ) ^ 2 *
        ((correction : ℝ) * (quantitativeBadPrimeRadius (gainLog + 8) : ℝ)) := by
      simp only [Nat.cast_mul, Nat.cast_pow, correction]
    _ ≤ (Real.exp (Fintype.card X * Qstride)) ^ 2 *
        (Real.exp correction * Real.exp (gainLog + 11)) := hproduct
    _ = _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [correction]
      ring

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

noncomputable def preparedCenteredForecastThresholdExponent : ℕ :=
  Classical.choose exists_jointSpatialError_polynomial_budget

theorem preparedCenteredForecastThresholdExponent_two_le :
    2 ≤ preparedCenteredForecastThresholdExponent :=
  (Classical.choose_spec exists_jointSpatialError_polynomial_budget).1

theorem preparedCenteredForecast_threshold_inverse {P g : ℝ} {n : ℕ}
    (hP : 0 ≤ P) (hn : 0 < n) (hnP : (n : ℝ) ≤ P) (hg : 0 ≤ g) (hgP : g ≤ P) :
    (spatialMatrixBlockThreshold n (jointSpatialError g))⁻¹ ≤
      Real.exp ((P + preparedCenteredForecastThresholdExponent) ^
        preparedCenteredForecastThresholdExponent) :=
  ((Classical.choose_spec exists_jointSpatialError_polynomial_budget).2 hP hn hnP hg hgP).1

theorem preparedCenteredForecast_half_threshold_inverse {P g : ℝ} {n : ℕ}
    (hP : 0 ≤ P) (hn : 0 < n) (hnP : (n : ℝ) ≤ P) (hg : 0 ≤ g) (hgP : g ≤ P) :
    (spatialMatrixBlockThreshold n (jointSpatialError g) / 2)⁻¹ ≤
      Real.exp ((P + preparedCenteredForecastThresholdExponent) ^
        preparedCenteredForecastThresholdExponent + 2) := by
  have h := preparedCenteredForecast_threshold_inverse hP hn hnP hg hgP
  have hthreshold := spatialMatrixBlockThreshold_pos hn (jointSpatialError_pos g)
  rw [inv_div, div_eq_mul_inv, Real.exp_add]
  have h2 : (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  exact (mul_le_mul h2 h (inv_nonneg.mpr hthreshold.le) (Real.exp_nonneg _)).trans_eq (mul_comm _ _)

noncomputable def preparedCenteredForecastSpatialLog (P : ℝ) : ℝ :=
  P * (P + 1) + ((P + preparedCenteredForecastThresholdExponent) ^
    preparedCenteredForecastThresholdExponent + 2) + P ^ 2 + P

theorem preparedCenteredForecastSpatialLog_nonneg {P : ℝ} (hP : 0 ≤ P) :
    0 ≤ preparedCenteredForecastSpatialLog P := by
  unfold preparedCenteredForecastSpatialLog
  positivity

theorem exists_preparedCenteredForecastSpatialLog_budget :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P : ℝ}, 0 ≤ P →
      preparedCenteredForecastSpatialLog P ≤ (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let A := preparedCenteredForecastThresholdExponent
  let Q : Polynomial ℕ := X * (X + 1) + ((X + Polynomial.C A) ^ A + 2) + X ^ 2 + X
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro P hP
  simpa [Q, X, A, preparedCenteredForecastSpatialLog, Polynomial.eval₂_pow] using hbound P hP

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

theorem exists_preparedCenteredForecastPathLog_envelope (m : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {P Qstride gainLog : ℝ} {nX : ℕ},
      0 ≤ P → (nX : ℝ) ≤ P → Qstride ∈ Set.Icc 0 P → gainLog ∈ Set.Icc 0 P →
      preparedCenteredForecastSpatialLog P +
        (2 * nX * Qstride +
          (smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) : ℝ) + gainLog + 11) ≤
        (P + C) ^ C := by
  let X : Polynomial ℕ := Polynomial.X
  let A := preparedCenteredForecastThresholdExponent
  let correction := smallPrimePowerCorrection (modularCoefficientPrimeThreshold m)
  let spatial : Polynomial ℕ :=
    X * (X + 1) + ((X + Polynomial.C A) ^ A + 2) + X ^ 2 + X
  let Q : Polynomial ℕ := spatial + (2 * X ^ 2 + Polynomial.C correction + X + 11)
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_eval_budget Q
  refine ⟨C, hC, ?_⟩
  intro P Qstride gainLog nX hP hnX hQstride hgainLog
  have hprod : 2 * (nX : ℝ) * Qstride ≤ 2 * P ^ 2 := by
    have hmul := mul_le_mul hnX hQstride.2 hQstride.1 hP
    nlinarith
  have hpolynomial : preparedCenteredForecastSpatialLog P +
      (2 * P ^ 2 + (correction : ℝ) + P + 11) ≤ (P + C) ^ C := by
    simpa [Q, spatial, X, A, preparedCenteredForecastSpatialLog, Polynomial.eval₂_pow] using hbound P hP
  change preparedCenteredForecastSpatialLog P +
    (2 * (nX : ℝ) * Qstride + (correction : ℝ) + gainLog + 11) ≤ _
  linarith [hgainLog.2]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedBadProductInputBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open BooleanCubeKernel
open scoped BigOperators Classical

theorem boundedCoefficientExponent_card_le_common_dimension
    {K : Type*} [Fintype K] (m pnum : ℕ) (hK : Fintype.card K ≤ pnum)
    {h : ℕ} (hh : h ≤ m) :
    Fintype.card (BoundedCoefficientExponent K h) ≤ (m + 1) * (pnum + 1) ^ m := by
  apply (boundedCoefficientExponent_card_le h).trans
  apply Nat.mul_le_mul (Nat.add_le_add_right hh 1)
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right hK 1) h).trans
    (Nat.pow_le_pow_right (Nat.succ_pos pnum) hh)

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem preparedBadProduct_input_counts
    (Jalloc nX : ℕ) {M : ℕ} (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    let pnum := enlargedPreparedCommonSamplerDimension m M Jalloc
    let G := EnlargedPreparedCommonKernel m Jalloc
    let I := PreparedSamplerContinuous L
    let n := preparedSamplerTransverse L
    let B := EnlargedPreparedCommonSamplerBlock L Jalloc
    let vars := LayerSamplerVariables G I n B
    m ≤ pnum ∧ M ≤ pnum ∧ Jalloc ≤ pnum ∧ Fintype.card G ≤ pnum ∧
      Fintype.card vars ≤ pnum ∧
      (∀ j, Fintype.card (I j) ≤ pnum) ∧ (∀ j, n j ≤ pnum) ∧
      (∀ j, Fintype.card (L j).Coord ≤ pnum) ∧
      (∀ j : Fin m, Fintype.card (BoundedCoefficientExponent vars (j.val + 1)) ≤
        (m + 1) * (pnum + 1) ^ m) ∧
      Fintype.card (Option vars × Fin nX) ≤ (pnum + 1) * nX := by
  intro pnum G I n B vars
  obtain ⟨hvars, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions L Jalloc hM
  have hpM := enlargedPreparedCommonSamplerDimension_ge m M Jalloc
  have halloc := enlargedPreparedCommonSamplerDimension_allocation m M Jalloc
  have hm : m ≤ pnum := by unfold pnum enlargedPreparedCommonSamplerDimension; omega
  have hG : Fintype.card G ≤ pnum := by
    simp only [G, EnlargedPreparedCommonKernel, Fintype.card_fin]
    unfold pnum enlargedPreparedCommonSamplerDimension
    omega
  refine ⟨hm, hpM, halloc, hG, hvars, hI, hn, fun j => (hM j).trans hpM, ?_, ?_⟩
  · intro j
    exact boundedCoefficientExponent_card_le_common_dimension m pnum hvars (Nat.succ_le_of_lt j.isLt)
  · simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    exact Nat.mul_le_mul_right nX (Nat.add_le_add_right hvars 1)

theorem preparedBadProduct_coefficient_card
    (Jalloc : ℕ) {M : ℕ} (hM : ∀ j, Fintype.card (L j).Coord ≤ M) (j : Fin m) :
    Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
        (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
        (EnlargedPreparedCommonSamplerBlock L Jalloc)) (j.val + 1)) ≤
      (m + 1) * (enlargedPreparedCommonSamplerDimension m M Jalloc + 1) ^ m :=
  boundedCoefficientExponent_card_le_common_dimension m _
    (enlargedPreparedCommonSampler_dimensions L Jalloc hM).1 (Nat.succ_le_of_lt j.isLt)

theorem preparedBadProduct_frame_card
    (Jalloc nX : ℕ) {M : ℕ} (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    Fintype.card (Option
      (LayerSamplerVariables (EnlargedPreparedCommonKernel m Jalloc)
        (PreparedSamplerContinuous L) (preparedSamplerTransverse L)
        (EnlargedPreparedCommonSamplerBlock L Jalloc)) × Fin nX) ≤
      (enlargedPreparedCommonSamplerDimension m M Jalloc + 1) * nX := by
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
  exact Nat.mul_le_mul_right nX
    (Nat.add_le_add_right (enlargedPreparedCommonSampler_dimensions L Jalloc hM).1 1)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankPreparedBlocks
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

def enlargedPreparedRankSpatialEmbedding (m Jalloc J : ℕ) (hJ : J ≤ Jalloc) :
    Fin J ↪ EnlargedPreparedCommonKernel m Jalloc :=
  (Fin.castLEEmb (hJ.trans (by nlinarith : Jalloc ≤ (m + 1) * Jalloc))).trans
    (Fin.natAddEmb ((m + 1) * (m + 3)))

def enlargedPreparedRankKernelEmbedding (m Jalloc J : ℕ) (hJ : J ≤ Jalloc) (j : Fin m) :
    Fin J × Fin (j.val + 1) ↪ EnlargedPreparedCommonKernel m Jalloc :=
  (finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by
    calc
      J * (j.val + 1) ≤ Jalloc * (m + 1) := Nat.mul_le_mul hJ (by omega)
      _ = (m + 1) * Jalloc := Nat.mul_comm _ _))).trans
    (Fin.natAddEmb ((m + 1) * (m + 3)))

theorem enlargedPreparedRankSpatialEmbedding_reserved (m Jalloc J : ℕ)
    (hJ : J ≤ Jalloc) (l : Fin J) :
    (m + 1) * (m + 3) ≤ (enlargedPreparedRankSpatialEmbedding m Jalloc J hJ l).val := by
  change (m + 1) * (m + 3) ≤ (m + 1) * (m + 3) + l.val
  exact Nat.le_add_right _ _

theorem enlargedPreparedRankKernelEmbedding_reserved (m Jalloc J : ℕ)
    (hJ : J ≤ Jalloc) (j : Fin m) (l : Fin J × Fin (j.val + 1)) :
    (m + 1) * (m + 3) ≤ (enlargedPreparedRankKernelEmbedding m Jalloc J hJ j l).val := by
  change (m + 1) * (m + 3) ≤ (m + 1) * (m + 3) + (finProdFinEquiv l).val
  exact Nat.le_add_right _ _

variable {X₀ J₀ : Type} {m : ℕ} (L : RankPreparationFamily X₀ J₀ m)

noncomputable def enlargedPreparedRankPrincipalEmbedding (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) :
    Fin J ↪ EnlargedPreparedCommonSamplerBlock L Jalloc a :=
  (Fin.castLEEmb hJ).trans (Fin.natAddEmb (preparedCommonBlockCount m a.1))

theorem enlargedPreparedRankPrincipalEmbedding_reserved (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (a : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L)) (l : Fin J) :
    preparedCommonBlockCount m a.1 ≤ (enlargedPreparedRankPrincipalEmbedding L Jalloc J hJ a l).val := by
  change preparedCommonBlockCount m a.1 ≤ preparedCommonBlockCount m a.1 + l.val
  exact Nat.le_add_right _ _

theorem enlargedPreparedRank_embeddings (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) :
    ∃ _spatial : Fin J ↪ EnlargedPreparedCommonKernel m Jalloc,
      ∃ _kernel : Fin J × Fin (j.val + 1) ↪ EnlargedPreparedCommonKernel m Jalloc,
        Nonempty (∀ a : AllocatedDegreeActiveAxis inactive j,
          Fin J ↪ EnlargedPreparedCommonSamplerBlock L Jalloc ⟨j, a.val⟩) :=
  ⟨enlargedPreparedRankSpatialEmbedding m Jalloc J hJ,
    enlargedPreparedRankKernelEmbedding m Jalloc J hJ j,
    ⟨fun a => enlargedPreparedRankPrincipalEmbedding L Jalloc J hJ ⟨j, a.val⟩⟩⟩

variable {E : Fin m → Type*}

noncomputable def enlargedPreparedTaggedRankBlock (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) :
    AllocatedTaggedRankOutput X₀ E inactive j → Fin J →
      Finset (LayerSamplerLongVariables inactive (EnlargedPreparedCommonKernel m Jalloc)
        (EnlargedPreparedCommonSamplerBlock L Jalloc)) :=
  allocatedTaggedRankBlock inactive j
    (enlargedPreparedRankSpatialEmbedding m Jalloc J hJ)
    (enlargedPreparedRankKernelEmbedding m Jalloc J hJ j)
    (fun a => enlargedPreparedRankPrincipalEmbedding L Jalloc J hJ ⟨j, a.val⟩)

theorem enlargedPreparedTaggedRankBlock_card (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) (o : AllocatedTaggedRankOutput X₀ E inactive j) (l : Fin J) :
    (enlargedPreparedTaggedRankBlock L Jalloc J hJ inactive j o l).card = j.val + 1 :=
  allocatedTaggedRankBlock_card _ _ _ _ _ _ _

theorem enlargedPreparedTaggedRankBlock_disjoint (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) (o : AllocatedTaggedRankOutput X₀ E inactive j) :
    Pairwise (fun l q => Disjoint (enlargedPreparedTaggedRankBlock L Jalloc J hJ inactive j o l)
      (enlargedPreparedTaggedRankBlock L Jalloc J hJ inactive j o q)) :=
  allocatedTaggedRankBlock_disjoint _ _ _ _ _ _

noncomputable def enlargedPreparedTaggedRankSelected (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) :
    AllocatedTaggedRankOutput X₀ E inactive j → Fin J →
      LayerSamplerLongVariables inactive (EnlargedPreparedCommonKernel m Jalloc)
        (EnlargedPreparedCommonSamplerBlock L Jalloc) :=
  allocatedTaggedRankSelected inactive j
    (enlargedPreparedRankSpatialEmbedding m Jalloc J hJ)
    (enlargedPreparedRankKernelEmbedding m Jalloc J hJ j)
    (fun a => enlargedPreparedRankPrincipalEmbedding L Jalloc J hJ ⟨j, a.val⟩)

theorem enlargedPreparedTaggedRankSelected_mem (Jalloc J : ℕ) (hJ : J ≤ Jalloc)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous L) (preparedSamplerTransverse L) → Prop)
    (j : Fin m) (o : AllocatedTaggedRankOutput X₀ E inactive j) (l : Fin J) :
    enlargedPreparedTaggedRankSelected L Jalloc J hJ inactive j o l ∈
      enlargedPreparedTaggedRankBlock L Jalloc J hJ inactive j o l :=
  allocatedTaggedRankSelected_mem _ _ _ _ _ _ _

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankSmoothWidthBudget
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m L : ℕ} {X : Type*} [Fintype X]
    {I : Fin m → Type*} {n : Fin m → ℕ}

theorem allocatedSmoothRankCoefficientIndex_card_le (hm : 0 < m)
    (inactive : LayerSamplerAxis I n → Prop) :
    Fintype.card (AllocatedSmoothRankCoefficientIndex X inactive L) ≤
      L * (Fintype.card X + ∑ j : Fin m, n j) := by
  have hcount (j : Fin m) : Fintype.card (AllocatedCongruenceIntegerAxis inactive j) ≤ n j := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le
      (fun i : Fin (n j) => ¬ inactive ⟨j, Sum.inr i⟩)
  change Fintype.card (Σ j : Fin m,
    (SpatialDegreeOutput X j ⊕ AllocatedCongruenceIntegerAxis inactive j) × Fin L) ≤ _
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  calc
    _ ≤ ∑ j : Fin m, (Fintype.card (SpatialDegreeOutput X j) + n j) * L :=
      Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right L (Nat.add_le_add_left (hcount j) _))
    _ = L * (Fintype.card X + ∑ j : Fin m, n j) := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib, spatialDegreeOutput_sum_card hm, Nat.mul_comm]

theorem allocatedSmooth_discrepancy_le_card
    (inactive : LayerSamplerAxis I n → Prop)
    (width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (M : ℕ) {W : ℝ} (hW : 0 < W) (hwidth : ∀ i, W ≤ width i) :
    (∑ i, 16 * (probabilityProfileLipschitz : ℝ) * M / width i) ≤
      Fintype.card (AllocatedSmoothRankCoefficientIndex X inactive L) *
        (16 * (probabilityProfileLipschitz : ℝ) * M / W) := by
  calc
    _ ≤ ∑ _i : AllocatedSmoothRankCoefficientIndex X inactive L,
        16 * (probabilityProfileLipschitz : ℝ) * M / W :=
      Finset.sum_le_sum (fun i _ => div_le_div_of_nonneg_left (by positivity) hW (hwidth i))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem allocatedSmooth_discrepancy_le_of_width_budget
    (hm : 0 < m) (inactive : LayerSamplerAxis I n → Prop)
    (width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (M D : ℕ) (hD : Fintype.card X + ∑ j : Fin m, n j ≤ D)
    {W η : ℝ} (hW : 0 < W) (hη : 0 < η)
    (hwidth : ∀ i, W ≤ width i)
    (hbudget : 16 * (probabilityProfileLipschitz : ℝ) * M * L * D / η ≤ W) :
    (∑ i, 16 * (probabilityProfileLipschitz : ℝ) * M / width i) ≤ η := by
  have hcount : Fintype.card (AllocatedSmoothRankCoefficientIndex X inactive L) ≤ L * D :=
    (allocatedSmoothRankCoefficientIndex_card_le (X := X) (L := L) hm inactive).trans
      (Nat.mul_le_mul_left L hD)
  have hcountR : (Fintype.card (AllocatedSmoothRankCoefficientIndex X inactive L) : ℝ) ≤
      (L : ℝ) * D := by exact_mod_cast hcount
  have hfrac : 0 ≤ 16 * (probabilityProfileLipschitz : ℝ) * M / W := by positivity
  have hbudget' : 16 * (probabilityProfileLipschitz : ℝ) * M * L * D ≤ η * W := by
    have h := (div_le_iff₀ hη).mp hbudget
    simpa only [mul_comm] using h
  calc
    _ ≤ Fintype.card (AllocatedSmoothRankCoefficientIndex X inactive L) *
        (16 * (probabilityProfileLipschitz : ℝ) * M / W) :=
      allocatedSmooth_discrepancy_le_card inactive width M hW hwidth
    _ ≤ ((L : ℝ) * D) * (16 * (probabilityProfileLipschitz : ℝ) * M / W) :=
      mul_le_mul_of_nonneg_right hcountR hfrac
    _ = (16 * (probabilityProfileLipschitz : ℝ) * M * L * D) / W := by ring
    _ ≤ η := (div_le_iff₀ hW).mpr hbudget'

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedEnlargedModularAllocation
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {X₀ J₀ : Type} {m : ℕ} (prep : RankPreparationFamily X₀ J₀ m)

def preparedInitialRankSpatialEmbedding (nX M : ℕ) :
    Fin (modularInitialBlockCount m (nX + m * M)) ↪
      EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)) :=
  enlargedPreparedRankSpatialEmbedding m _ _ le_rfl

def preparedInitialRankKernelEmbedding (nX M : ℕ) (j : Fin m) :
    Fin (modularInitialBlockCount m (nX + m * M)) × Fin (j.val + 1) ↪
      EnlargedPreparedCommonKernel m (modularInitialBlockCount m (nX + m * M)) :=
  enlargedPreparedRankKernelEmbedding m _ _ le_rfl j

noncomputable def preparedInitialRankPrincipalEmbedding (nX M : ℕ)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous prep)
      (preparedSamplerTransverse prep) → Prop)
    (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j) :
    Fin (modularInitialBlockCount m (nX + m * M)) ↪
      EnlargedPreparedCommonSamplerBlock prep (modularInitialBlockCount m (nX + m * M))
        ⟨j, a.val⟩ :=
  enlargedPreparedRankPrincipalEmbedding prep _ _ le_rfl ⟨j, a.val⟩

section Dimension

variable {J E : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable [∀ j, IsZLattice ℝ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous prep j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

include U o bW

theorem preparedInitialRank_layer_card (j : Fin m) :
    Fintype.card (E j) + preparedSamplerTransverse prep j = Fintype.card (prep j).Coord := by
  rw [preparedDeckBasis_card_eq (U j) (o j) (bW j)]
  exact preparedSampler_axis_card prep j

theorem preparedInitialRank_dimension_le (nX M : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) :
    Fintype.card (Fin nX) +
        ∑ j : Fin m, (Fintype.card (E j) + preparedSamplerTransverse prep j) ≤ nX + m * M := by
  simp only [Fintype.card_fin]
  apply Nat.add_le_add_left
  calc
    _ = ∑ j : Fin m, Fintype.card (prep j).Coord :=
      Finset.sum_congr rfl (fun j _ => preparedInitialRank_layer_card prep U o bW j)
    _ ≤ ∑ _j : Fin m, M := Finset.sum_le_sum (fun j _ => hM j)
    _ = m * M := by simp

theorem preparedInitialRank_output_dimension_le (nX M : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hm : 0 < m)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous prep)
      (preparedSamplerTransverse prep) → Prop) :
    (∑ j : Fin m, Fintype.card (AllocatedCongruenceRankOutput (Fin nX) E inactive j)) ≤
      nX + m * M :=
  (allocatedCongruenceRankOutput_sum_card_le hm inactive).trans
    (preparedInitialRank_dimension_le prep U o bW nX M hM)

theorem preparedInitialRank_parameters (nX M : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hm : 0 < m) :
    0 ≤ (modularInitialRankStrength m (nX + m * M) : ℝ) ∧
    (Fintype.card (Fin nX) +
      ∑ j : Fin m, (Fintype.card (E j) + preparedSamplerTransverse prep j) ≤ nX + m * M) ∧
    ⌈2 * ((modularInitialRankStrength m (nX + m * M) : ℝ) + (nX + m * M : ℕ) + 10) /
      modularRankSmallBallExponent m⌉₊ ≤ modularInitialBlockCount m (nX + m * M) :=
  ⟨Nat.cast_nonneg _, preparedInitialRank_dimension_le prep U o bW nX M hM,
    modularInitialBlockCount_threshold hm _⟩

end Dimension

theorem preparedInitialRank_smooth_card_le (nX M : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M) (hm : 0 < m)
    (inactive : LayerSamplerAxis (PreparedSamplerContinuous prep)
      (preparedSamplerTransverse prep) → Prop) :
    Fintype.card (AllocatedSmoothRankCoefficientIndex (Fin nX) inactive
      (modularInitialBlockCount m (nX + m * M))) ≤
        modularInitialBlockCount m (nX + m * M) * (nX + m * M) := by
  apply (allocatedSmoothRankCoefficientIndex_card_le hm inactive).trans
  apply Nat.mul_le_mul_left
  simp only [Fintype.card_fin]
  apply Nat.add_le_add_left
  calc
    ∑ j : Fin m, preparedSamplerTransverse prep j ≤ ∑ _j : Fin m, M := by
      apply Finset.sum_le_sum
      intro j _
      have h := preparedSampler_axis_card prep j
      have := hM j
      omega
    _ = m * M := by simp

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.CenteredFiniteSpatialModularGoodSet
noncomputable section
namespace OAI

section

namespace Erdos3

open MeasureTheory
open scoped Classical

theorem centeredFinite_spatial_modular_good_set
    {C Ω G P : Type*} [MeasurableSpace C] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] {n : ℕ}
    (μ : Measure C) [IsProbabilityMeasure μ]
    (law : C → FiniteProbabilityWeights Ω)
    (hweight : ∀ x, Measurable (fun c => (law c).weight x))
    (noise : Ω → (Option (G ⊕ P) × Fin n → ℤ))
    (V : Option (G ⊕ P) × Fin n → ℝ)
    (e : Fin 2 × Fin n ↪ G) (κ : ℝ)
    (modularBad : Set (C × Ω)) (hmeas : MeasurableSet modularBad)
    {εmod εsp : ℝ}
    (hmodmass : (centeredFiniteProbabilityMeasure μ law).real modularBad ≤ εmod)
    (hspmass : (centeredFiniteProbabilityMeasure μ law).real
      {z | spatialMatrixBlockBad e V (κ / 2) (noise z.2)} ≤ εsp)
    (charge : C × Ω → ℕ) (cutoff : ℕ)
    (hmodular : ∀ c x, 0 < (law c).weight x →
      ((c, x) ∈ modularBad ↔ cutoff < charge (c, x)))
    (recovered : C × Ω → Prop)
    (hae : ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law, recovered z) :
    let bad := modularBad ∪ {z | spatialMatrixBlockBad e V (κ / 2) (noise z.2)}
    MeasurableSet bad ∧
      (centeredFiniteProbabilityMeasure μ law).real bad ≤ εmod + εsp ∧
      ∀ᵐ z ∂centeredFiniteProbabilityMeasure μ law,
        z ∉ bad → recovered z ∧ charge z ≤ cutoff ∧
          ∀ block : Fin 2, κ / 2 < |Matrix.det (fun i j : Fin n =>
            spatialMatrixNormalizedEntries e V (noise z.2) (block, j, i))| := by
  have hspmeas : MeasurableSet
      {z : C × Ω | spatialMatrixBlockBad e V (κ / 2) (noise z.2)} :=
    (Set.toFinite {x : Ω | spatialMatrixBlockBad e V (κ / 2) (noise x)}).measurableSet.preimage
      measurable_snd
  refine ⟨hmeas.union hspmeas, ?_, ?_⟩
  · exact (measureReal_union_le _ _).trans (add_le_add hmodmass hspmass)
  · filter_upwards [centeredFiniteProbabilityMeasure_ae_positive_weight μ law hweight, hae]
      with z hz hrec
    intro hgood
    have hmod : z ∉ modularBad := fun h => hgood (Or.inl h)
    have hsp : ¬spatialMatrixBlockBad e V (κ / 2) (noise z.2) :=
      fun h => hgood (Or.inr h)
    refine ⟨hrec, le_of_not_gt (fun h => hmod ((hmodular z.1 z.2 hz).mpr h)), ?_⟩
    intro block
    exact lt_of_not_ge (fun h => hsp ⟨block, h⟩)

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedCenteredSpatialMatrixExceptional
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped BigOperators Classical

variable {B G P : Type*} [Fintype G] [Fintype P] {n : ℕ}
variable (hn : 0 < n) (e : Fin 2 × Fin n ↪ G)
variable (bases : Finset B) (hbases : bases.Nonempty)
variable (q : Fin n → ℕ) (hq : ∀ x, 0 < q x)
variable (T : Finset (ColumnResiduePattern (Option (G ⊕ P)) (Fin n) q))
variable (V : Option (G ⊕ P) × Fin n → ℝ) (hV : ∀ z, 0 < V z)
variable (hZ : 0 < ∑' z, selectedResidueSmoothWeight q T V z)
variable (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth q V z)
variable {ηprior E : ℝ} (hpriorPos : 0 < ηprior) (hE : 0 ≤ E) (hpriorExp : ηprior⁻¹ ≤ Real.exp E)
variable (hwide : ∀ i, Real.exp (smoothMatrixBlockWidthLogBudget (2 * n * n) n 2 E) ≤
  spatialMatrixIndexWidth e q V i)
variable (D : B → (Option (G ⊕ P) × Fin n → ℤ) → ℝ) (hD0 : ∀ a z, 0 ≤ D a z)
variable (hD : 0 < selectedJointDensityMass bases q T V D)
local notation "κ" => spatialMatrixBlockThreshold n ηprior
local notation "cutoff" => spatialMatrixBlockCutoff (P := P) e κ

include hn hq hscale hpriorPos hE hpriorExp hwide in

theorem spatialMatrixBlock_joint_tilted_cutoff_bound
    {ηnorm εtest : ℝ}
    (hmass : ∀ a, |selectedResidueDensityMass q T V (D a) - 1| ≤ ηnorm)
    (htest : ∀ a,
      |(∑' z, (selectedResidueSmoothPMF q T V hV hZ z).toReal *
        (cutoff (fun t => (z t : ℝ) / V t) * D a z)) -
        ∑' z, (selectedResidueSmoothPMF q T V hV hZ z).toReal *
          cutoff (fun t => (z t : ℝ) / V t)| ≤ εtest) :
    (selectedJointFiniteLaw bases hbases q T V hV hZ D hD0 hD).mean
      (fun z => if spatialMatrixBlockBad e V (κ / 2) z.2.val then (1 : ℝ) else 0) ≤
      ηprior / 2 + (ηnorm + εtest) := by
  have hκ := spatialMatrixBlockThreshold_pos hn hpriorPos
  have hprior := spatialMatrixBlock_bad_probability_of_exp_width hn e q hq T V hV hZ hscale
    hpriorPos hE hpriorExp hwide
  apply selectedJointFiniteLaw_spatial_cutoff_bound bases hbases q T V hV hZ D hD0 hD
    cutoff (spatialMatrixBlockCutoff_range e κ) (spatialMatrixBlockBad e V (κ / 2))
    (spatialMatrixBlockBad e V κ) _ hprior hmass htest
  intro z hz
  apply spatialMatrixBlockCutoff_indicator_bounds e V hκ z
  intro t
  exact (norm_le_pi_norm (fun t => (z t : ℝ) / V t) t).trans hz

include hn hq hscale hpriorPos hE hpriorExp hwide in

theorem spatialMatrixBlock_joint_tilted_cutoff_bound_complex
    {ηnorm εtest : ℝ}
    (hmass : ∀ a, |selectedResidueDensityMass q T V (D a) - 1| ≤ ηnorm)
    (htest : ∀ a,
      ‖(∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) *
        ((cutoff (fun t => (z t : ℝ) / V t) : ℂ) * (D a z : ℂ))) -
        ∑' z, ((selectedResidueSmoothPMF q T V hV hZ z).toReal : ℂ) *
          (cutoff (fun t => (z t : ℝ) / V t) : ℂ)‖ ≤ εtest) :
    (selectedJointFiniteLaw bases hbases q T V hV hZ D hD0 hD).mean
      (fun z => if spatialMatrixBlockBad e V (κ / 2) z.2.val then (1 : ℝ) else 0) ≤
      ηprior / 2 + (ηnorm + εtest) := by
  apply spatialMatrixBlock_joint_tilted_cutoff_bound hn e bases hbases q hq T V hV hZ hscale
    hpriorPos hE hpriorExp hwide D hD0 hD hmass
  intro a
  simpa only [← Complex.ofReal_mul, ← Complex.ofReal_tsum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using htest a

end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

theorem exists_allocated_centered_spatial_matrix_exceptional (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {nX : ℕ} {G : Type*} [Fintype G]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
    (hb : ∀ j, span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
    (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (_hσ1 : ∀ j, σ j ≤ 1)
    (C V : Fin m → ℝ≥0)
    (_hC : ∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) z‖ ≤ C j * ‖z‖)
    (_hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ∧
      mixedDensityCovolumeRatio (euclideanSubspace (U j)) (basis j) ≤ V j)
    (Cinv : Fin m → ℝ) (_hCinv : ∀ j, 0 ≤ Cinv j)
    (_hchart : ∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm z‖ ≤ Cinv j * ‖z‖)
    (_hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1 / 4)
    {P : ℝ} (_hP : 0 ≤ P) (_hmSize : (m : ℝ) ≤ P)
    (_hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (_hX : (nX : ℝ) ≤ P)
    (_hdim : (Fintype.card (Option (LayerSamplerVariables G I n B) × (Fin nX)) : ℝ) ≤ P)
    (_hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (_hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (_hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ P)
    (_hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (_hn : ∀ j, (n j : ℝ) ≤ P)
    (_hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (_hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P) (_hLP : (S.value : ℝ) ≤ Real.exp P)
    (_hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (_hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (p : ∀ j, VectorPolynomial (Fin nX) ℝ (J j → ℝ))
    (_hp : ∀ j, DegreeLE (1 : (Fin nX) → ℕ) (j.val + 1) (p j))
    (hm : ∀ j d, coefficients (p j) d ∈ U j)
    (stride : (Fin nX) → ℕ) (_hs : ∀ d, 0 < stride d) (_hsP : ∀ d, (stride d : ℝ) ≤ Real.exp P)
    {W τ ξ : ℝ} (_hW : 0 ≤ W) (_hWP : W ≤ Real.exp P)
    (_hτ : 0 < τ) (_hτP : τ⁻¹ ≤ Real.exp P)
    (_hξ : 0 < ξ) (_hξ1 : ξ ≤ 1) (_hξP : ξ⁻¹ ≤ Real.exp P)
    (N : (Fin nX) → ℕ) (_hsize : ∀ d, Real.exp ((P + A) ^ A) ≤ (N d : ℝ))
    {rank : ℝ} (_hrank : ∀ j, HasLayerSamplingRank (j.val + 1) (fun d => (N d : ℝ)) rank (U j) (p j))
    (_hRank : Real.exp ((P + A) ^ A) ≤ rank)
    (T : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) (Fin nX) stride)) (_hT : T.Nonempty),
    let widths := narrowTrimmedSpatialWidths (G := G)
      (J := PrincipalTupleIndex B (layerSamplerDegree I n)) W τ ξ N
    let density := allocatedCenteredJointDensity B U basis hb o hR hσ S p hm
    ∀ (bases : Finset (Fin nX → ℤ)) (hbases : bases.Nonempty)
      (hwidths : ∀ z, 0 < widths z)
      (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride T widths z)
      (htotal : ∀ center, 0 < selectedJointDensityMass bases stride T widths (density center))
      (_hnX : 0 < nX) (e : Fin 2 × Fin nX ↪ G)
      {ηprior Ewidth : ℝ}, 0 < ηprior → 0 ≤ Ewidth → ηprior⁻¹ ≤ Real.exp Ewidth →
      (∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride widths z) →
      (∀ i, Real.exp (smoothMatrixBlockWidthLogBudget (2 * nX * nX) nX 2 Ewidth) ≤
        spatialMatrixIndexWidth e stride widths i) →
      2 / spatialMatrixBlockThreshold nX ηprior * ((nX * nX.factorial : ℕ) : ℝ) ≤ Real.exp P →
      let law := fun center => selectedJointFiniteLaw bases hbases stride T widths hwidths hZ
        (density center) (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
        (htotal center)
      (centeredFiniteProbabilityMeasure μ law).real
        {z | spatialMatrixBlockBad e widths (spatialMatrixBlockThreshold nX ηprior / 2) z.2.2.val} ≤
          ηprior / 2 + 6 * positiveProjectionAccuracy P := by
  obtain ⟨A, hA, hnormalization⟩ := exists_allocated_centered_narrow_amplitude_normalization m
  refine ⟨A, hA, ?_⟩
  intro nX G _ I _ n B _ J _ U basis R σ S hb o _ _ _ _ μ _ _ ν _ _
    hR hσ hσ1 C V hC hV Cinv hCinv hchart hsmall P hP hmSize hK hX hdim
    hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP W τ ξ hW hWP hτ hτP hξ hξ1 hξP
    N hsize rank hrank hRank T hT widths density bases hbases hwidths hZ htotal hnX e
    ηprior Ewidth hpriorPos hEwidth hpriorExp hscale hwide hLipBudget law
  obtain ⟨_, _, hraw, hmass⟩ := hnormalization B U basis S hb o μ ν hR hσ hσ1 C V hC hV
    Cinv hCinv hchart hsmall hP hmSize hK (by simpa only [Fintype.card_fin] using hX)
    hdim hRP hσP hcount hI hn hJ hAP hLP hCP hVP p hp hm stride hs hsP hW hWP
    hτ hτP hξ hξ1 hξP N hsize hrank hRank T hT
  let κ := spatialMatrixBlockThreshold nX ηprior
  have hκ : 0 < κ := spatialMatrixBlockThreshold_pos hnX hpriorPos
  let amplitude := fun x : Option (LayerSamplerVariables G I n B) × Fin nX → ℝ =>
    (spatialMatrixBlockCutoff e κ x : ℂ)
  have hamp (x) : ‖amplitude x‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (spatialMatrixBlockCutoff_range e κ x).1]
    exact (spatialMatrixBlockCutoff_range e κ x).2
  have hlip := Complex.isometry_ofReal.lipschitzWith.comp (spatialMatrixBlockCutoff_lipschitz
    (P := PrincipalTupleIndex B (layerSamplerDegree I n)) e hκ)
  have hlip' : LipschitzWith (⟨2 / κ, by positivity⟩ * ((nX * nX.factorial : ℕ) : ℝ≥0))
      amplitude := by
    simpa only [one_mul, Function.comp_def] using hlip
  have hweight (z) : Measurable (fun center => (law center).weight z) :=
    allocatedCenteredJointFiniteLaw_weight_measurable B U basis hb o hR hσ S p hm
      bases hbases stride T widths hwidths hZ htotal z
  apply centeredFiniteProbabilityMeasure_noise_event_le μ law hweight
    (fun z => spatialMatrixBlockBad e widths (κ / 2) z.2.val)
  intro center
  have h := spatialMatrixBlock_joint_tilted_cutoff_bound_complex hnX e bases hbases stride hs T
    widths hwidths hZ hscale hpriorPos hEwidth hpriorExp hwide
    (density center) (allocatedCenteredJointDensity_nonneg B U basis hb o hR hσ S p hm center)
    (htotal center) (fun base => (hmass center base).1)
    (fun base => hraw center base amplitude hamp hlip'
      (by change 2 / κ * ((nX * nX.factorial : ℕ) : ℝ) ≤ Real.exp P
          exact hLipBudget))
  exact h.trans_eq (by ring)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.JointExceptionalSpatialWidthBudget
noncomputable section
namespace OAI

section

namespace Erdos3

theorem narrow_sampler_residue_width_exp {G J X : Type*} {P W τ ξ : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (N q : X → ℕ) (hq : ∀ i, 0 < q i) (hqP : ∀ i, (q i : ℝ) ≤ Real.exp P)
    (hsize : ∀ i, Real.exp (10*P+128) ≤ (N i : ℝ)) :
    ∀ z : Option (G ⊕ J) × X, Real.exp P ≤
      residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N) z := by
  have hN (i) : 0 < N i := by exact_mod_cast (Real.exp_pos _).trans_le (hsize i)
  obtain ⟨hf, hfInv, hfWidth⟩ := narrow_sampler_width_bounds (G := G) (J := J)
    hP hW hWP hτ hτP hξ hξ1 hξP N hN
  intro z
  have hproduct : Real.exp P * (q z.2 : ℝ) /
      spatialWidthFraction (2*P) (ξ*τ) ≤ (N z.2 : ℝ) := by
    calc
      _ = Real.exp P * (q z.2 : ℝ) *
          (1 / spatialWidthFraction (2*P) (ξ*τ)) := by ring
      _ ≤ Real.exp P * Real.exp P * Real.exp (spatialSamplingBudget (2*P)) := by
        gcongr
        exact hqP z.2
      _ = Real.exp (10*P+128) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply congrArg Real.exp
        unfold spatialSamplingBudget
        ring
      _ ≤ _ := hsize z.2
  apply (le_div_iff₀ (show (0 : ℝ) < q z.2 by exact_mod_cast hq z.2)).mpr
  exact ((div_le_iff₀ hf).mp hproduct).trans
    (by simpa only [mul_comm] using hfWidth z)

theorem jointExceptionalSpatialSize_polynomial {P : ℝ} (hP : 0 ≤ P) :
    10*P+128 ≤ (P+4)^4 := by
  nlinarith only [hP, pow_nonneg hP 2, pow_nonneg hP 3, pow_nonneg hP 4]

theorem jointExceptionalSpatialWidthBudget {G J X : Type*} {P W τ ξ logwide : ℝ}
    (hP : 0 ≤ P) (hW : 0 ≤ W) (hWP : W ≤ Real.exp P)
    (hτ : 0 < τ) (hτP : τ⁻¹ ≤ Real.exp P)
    (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hξP : ξ⁻¹ ≤ Real.exp P)
    (N q : X → ℕ) (hq : ∀ i, 0 < q i) (hqP : ∀ i, (q i : ℝ) ≤ Real.exp P)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hlog : logwide ≤ P)
    (hsize : ∀ i, Real.exp ((P+4)^4) ≤ (N i : ℝ))
    (e : Fin 2 × X ↪ G) :
    (∀ z : Option (G ⊕ J) × X, 8*(probabilityProfileLipschitz : ℝ) ≤
      residueProfileWidth q (narrowTrimmedSpatialWidths W τ ξ N) z) ∧
    ∀ i, Real.exp logwide ≤ spatialMatrixIndexWidth e q
      (narrowTrimmedSpatialWidths (J := J) W τ ξ N) i := by
  have hsize' (i) : Real.exp (10*P+128) ≤ (N i : ℝ) :=
    (Real.exp_le_exp.mpr (jointExceptionalSpatialSize_polynomial hP)).trans (hsize i)
  refine ⟨narrow_sampler_residue_scale hP hW hWP hτ hτP hξ hξ1 hξP
    N q hq hqP hprofile hsize', ?_⟩
  intro i
  exact (Real.exp_le_exp.mpr hlog).trans
    (narrow_sampler_residue_width_exp hP hW hWP hτ hτP hξ hξ1 hξP
      N q hq hqP hsize' (spatialMatrixBlockSlot e i))

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparedFamilyCanonicalGeometry
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily
open Module Submodule VectorPolynomial

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem PreparedHeights.exists_canonical_sampler_geometry
    {p : ℝ} {R M : ℕ} (hL : L.PreparedHeights p R)
    (hp : 0 ≤ p) (hR : 1 ≤ R)
    (hM : ∀ j, Fintype.card (L j).Coord ≤ M) :
    ∃ (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ
        (euclideanSubspace (L j).space)ᗮ)
      (_o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ
        (euclideanSubspace (L j).space))
      (_bW : ∀ j, Basis (PreparedSamplerContinuous L j) ℤ
        (latticeSection (standardEuclideanLattice (L j).Coord)
          (euclideanSubspace (L j).space))),
      (∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (L j).space)) ∧
      (∀ j z, ‖normalizedOrthogonalChart (euclideanSubspace (L j).space) (b j) z‖ ≤
        Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖) ∧
      (∀ j z, ‖(normalizedOrthogonalChart (euclideanSubspace (L j).space) (b j)).symm z‖ ≤
        Real.exp (allocatedUniformChartLog (M : ℝ)) * ‖z‖) ∧
      (∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (L j).space) (b j) ∧
        mixedDensityCovolumeRatio (euclideanSubspace (L j).space) (b j) ≤
          Real.exp (allocatedUniformChartLog (M : ℝ))) := by
  let := fun j => hL.lattice_full L hp hR j
  obtain ⟨b, hb, hf, hi, hv⟩ := hL.exists_uniform_charts L hp hR
    (fun j => Nat.cast_le.mpr (hM j))
  let o (j : Fin m) : OrthonormalBasis (PreparedSamplerContinuous L j) ℝ
      (euclideanSubspace (L j).space) :=
    (stdOrthonormalBasis ℝ (euclideanSubspace (L j).space)).reindex
      (finCongr (L j).euclidean_finrank)
  let bW (j : Fin m) : Basis (PreparedSamplerContinuous L j) ℤ
      (latticeSection (standardEuclideanLattice (L j).Coord)
        (euclideanSubspace (L j).space)) :=
    (finiteLatticeBasis (latticeSection (standardEuclideanLattice (L j).Coord)
      (euclideanSubspace (L j).space))).reindex (finCongr (L j).euclidean_finrank)
  exact ⟨b, o, bW, hb, hf, hi, hv⟩

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.FrozenPolynomialAffineRange
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped Classical

variable {I R : Type*} [CommRing R]

theorem freezePolynomial_monomial_eq_C_of_no_keep (keep : I → Prop)
    (fixed : {i // ¬keep i} → R) (d : I →₀ ℕ)
    (hd : ¬∃ i, keep i ∧ d i ≠ 0) (c : R) :
    freezePolynomial keep fixed (monomial d c) =
      C (eval (finiteSplitPoint keep (0 : {i // keep i} → R) fixed) (monomial d c)) := by
  classical
  simp only [freezePolynomial, aeval_monomial, eval_monomial,
    map_mul, map_finsuppProd, map_pow]
  congr 1
  apply Finsupp.prod_congr
  intro i hi
  have hkeep : ¬keep i := fun h => hd ⟨i, h, Finsupp.mem_support_iff.mp hi⟩
  simp [frozenCoordinate, finiteSplitPoint, hkeep]

theorem freezePolynomial_monomial_coeff_eq_zero_of_no_keep (keep : I → Prop)
    (fixed : {i // ¬keep i} → R) (d : I →₀ ℕ)
    (hd : ¬∃ i, keep i ∧ d i ≠ 0) (α : {i // keep i} →₀ ℕ) (hα : α ≠ 0) :
    (freezePolynomial keep fixed (monomial d (1 : R))).coeff α = 0 := by
  rw [freezePolynomial_monomial_eq_C_of_no_keep keep fixed d hd]
  exact coeff_C_of_ne_zero hα _

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

theorem polynomialFamily_eval_mem {J τ R : Type*} [Fintype J] [CommRing R]
    (P : J → MvPolynomial τ R) (K : Submodule R (J → R))
    (hP : ∀ α, (fun j => (P j).coeff α) ∈ K) (x : τ → R) :
    (fun j => MvPolynomial.eval x (P j)) ∈ K := by
  classical
  let S : Finset (τ →₀ ℕ) := Finset.univ.biUnion (fun j => (P j).support)
  have he (j : J) : MvPolynomial.eval x (P j) =
      ∑ α ∈ S, (α.prod fun i n => x i ^ n) * (P j).coeff α := by
    conv_lhs => rw [← (P j).support_sum_monomial_coeff, map_sum]
    simp only [eval_monomial, mul_comm]
    apply Finset.sum_subset
    · intro α hα
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩
    · intro α _ hα
      have hz : (P j).coeff α = 0 := by
        simpa only [mem_support_iff, not_not] using hα
      rw [hz, mul_zero]
  have he' : (fun j => MvPolynomial.eval x (P j)) =
      ∑ α ∈ S, (α.prod fun i n => x i ^ n) • (fun j => (P j).coeff α) := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he j
  rw [he']
  exact K.sum_mem (fun α _ => K.smul_mem _ (hP α))

theorem longChart_top_eval_mem {J Full Long : Type*} [Fintype J]
    (β : J → MvPolynomial Full ℤ) (f : Long ↪ Full) (r : ℕ)
    (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ α : Long →₀ ℕ, α.degree = r →
      (fun j => (((β j).coeff (α.mapDomain f) : ℤ) : ℝ)) ∈ K)
    (x : Long → ℝ) :
    (fun j => MvPolynomial.eval x
      (killCompl f.injective (homogeneousComponent r
        (MvPolynomial.map (Int.castRingHom ℝ) (β j))))) ∈ K := by
  apply polynomialFamily_eval_mem
  intro α
  simp only [coeff_killCompl, coeff_homogeneousComponent, Finsupp.degree_mapDomain,
    coeff_map, Int.coe_castRingHom]
  by_cases hα : α.degree = r
  · simp only [ite_eq_left hα]
    exact hcoeff α hα
  · simp only [ite_eq_right hα]
    exact K.zero_mem

theorem longChart_conditioned_top_eval_mem {J Full Long : Type*} [Fintype J]
    (β : J → MvPolynomial Full ℤ) (f : Long ↪ Full) (r : ℕ)
    (hdegree : ∀ j, (β j).totalDegree ≤ r)
    (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ α : Long →₀ ℕ, α.degree = r →
      (fun j => (((β j).coeff (α.mapDomain f) : ℤ) : ℝ)) ∈ K)
    (frozen : Full → ℝ) (x : Long → ℝ) :
    (fun j => MvPolynomial.eval x (homogeneousComponent r
      (conditionPolynomial f f.injective frozen
        (MvPolynomial.map (Int.castRingHom ℝ) (β j))))) ∈ K := by
  have htop (j : J) := homogeneousComponent_conditionPolynomial_top f f.injective
    (MvPolynomial.map (Int.castRingHom ℝ) (β j)) frozen r
    ((totalDegree_map_le _ _).trans (hdegree j))
  simp only [htop]
  exact longChart_top_eval_mem β f r K hcoeff x

theorem longChart_freezePolynomial_zero_eq_killCompl {I R : Type*} [CommRing R]
    (keep : I → Prop) :
    freezePolynomial keep (0 : {i // ¬ keep i} → R) =
      killCompl (Subtype.val_injective (p := keep)) := by
  classical
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : keep i
  · let a : {i // keep i} := ⟨i, hi⟩
    have hk := killCompl_rename_app (R := R) (Subtype.val_injective (p := keep))
      (MvPolynomial.X a)
    simp only [rename_X] at hk
    simpa only [freezePolynomial, aeval_X, frozenCoordinate, dite_eq_left hi] using hk.symm
  · have hrange : i ∉ Set.range (Subtype.val : {i // keep i} → I) := by
      rintro ⟨a, rfl⟩
      exact hi a.property
    simp only [freezePolynomial, aeval_X, frozenCoordinate, dite_eq_right hi,
      Pi.zero_apply, map_zero, killCompl, aeval_X, dite_eq_right hrange]

theorem longChart_frozen_top_eval_mem {J Full : Type*} [Fintype J]
    (β : J → MvPolynomial Full ℤ) (keep : Full → Prop)
    (fixed : {i // ¬ keep i} → ℤ) (r : ℕ)
    (hdegree : ∀ j, (β j).totalDegree ≤ r)
    (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ α : {i // keep i} →₀ ℕ, α.degree = r →
      (fun j => (((β j).coeff (α.mapDomain Subtype.val) : ℤ) : ℝ)) ∈ K)
    (x : {i // keep i} → ℝ) :
    (fun j => MvPolynomial.eval x (homogeneousComponent r
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j))))) ∈ K := by
  have htop (j : J) : homogeneousComponent r
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j))) =
      killCompl (Subtype.val_injective (p := keep))
        (homogeneousComponent r (MvPolynomial.map (Int.castRingHom ℝ) (β j))) := by
    rw [freezePolynomial_map, freezePolynomial_top keep _
      ((totalDegree_map_le _ _).trans (hdegree j)), longChart_freezePolynomial_zero_eq_killCompl]
  simp only [htop]
  exact longChart_top_eval_mem β (Function.Embedding.subtype keep) r K hcoeff x

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators

theorem polynomialFamily_freeze_coeff_mem {I J R : Type*} [Fintype J] [CommRing R]
    (P : J → MvPolynomial I R) (keep : I → Prop)
    (fixed : {i // ¬ keep i} → R) (K : Submodule R (J → R))
    (hP : ∀ d, (∃ i, keep i ∧ d i ≠ 0) → (fun j => (P j).coeff d) ∈ K)
    (α : {i // keep i} →₀ ℕ) (hα : α ≠ 0) :
    (fun j => (freezePolynomial keep fixed (P j)).coeff α) ∈ K := by
  classical
  let S : Finset (I →₀ ℕ) := Finset.univ.biUnion (fun j => (P j).support)
  let c (d : I →₀ ℕ) : R := (freezePolynomial keep fixed (monomial d 1)).coeff α
  have hm (d : I →₀ ℕ) (r : R) :
      (freezePolynomial keep fixed (monomial d r)).coeff α = c d * r := by
    have hr : monomial d r = r • monomial d (1 : R) := by
      simp only [smul_monomial, smul_eq_mul, mul_one]
    rw [hr, map_smul, coeff_smul]
    exact mul_comm r (c d)
  have he (j : J) : (freezePolynomial keep fixed (P j)).coeff α =
      ∑ d ∈ S, c d * (P j).coeff d := by
    conv_lhs => rw [← (P j).support_sum_monomial_coeff, map_sum, coeff_sum]
    simp only [hm]
    apply Finset.sum_subset
    · intro d hd
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hd⟩
    · intro d _ hd
      have hz : (P j).coeff d = 0 := by
        simpa only [mem_support_iff, not_not] using hd
      rw [hz, mul_zero]
  have he' : (fun j => (freezePolynomial keep fixed (P j)).coeff α) =
      ∑ d ∈ S, c d • (fun j => (P j).coeff d) := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he j
  rw [he']
  apply K.sum_mem
  intro d _
  by_cases hd : ∃ i, keep i ∧ d i ≠ 0
  · exact K.smul_mem _ (hP d hd)
  · have hc : c d = 0 :=
      freezePolynomial_monomial_coeff_eq_zero_of_no_keep keep fixed d hd α hα
    rw [hc, zero_smul]
    exact K.zero_mem

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem sub_projected_anchor_mem {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    (K : Submodule R V) (L : V →ₗ[R] V) (hL : ∀ v, L v ∈ K)
    {v a : V} (h : v - a ∈ K) : v - (a - L a) ∈ K := by
  have he : v - (a - L a) = (v - a) + L a := by abel
  rw [he]
  exact K.add_mem h (hL a)

theorem polynomialFamily_eval_sub_zero_mem {J I R : Type*} [Fintype J] [CommRing R]
    (P : J → MvPolynomial I R) (K : Submodule R (J → R))
    (hP : ∀ d, d ≠ 0 → (fun j => (P j).coeff d) ∈ K) (x : I → R) :
    (fun j => eval x (P j) - eval (0 : I → R) (P j)) ∈ K := by
  classical
  have h := polynomialFamily_eval_mem
    (fun j => P j - C (constantCoeff (P j))) K (fun d => ?_) x
  · simpa only [map_sub, eval_C, eval_zero] using h
  · by_cases hd : d = 0
    · subst d
      simp only [coeff_sub, coeff_C, ↓reduceIte, constantCoeff_eq, sub_self]
      exact K.zero_mem
    · simpa [coeff_C, Ne.symm hd] using hP d hd

theorem polynomialFamily_linearMap_eval_eq_zero {J I R V : Type*} [Fintype J]
    [CommRing R] [AddCommGroup V] [Module R V]
    (P : J → MvPolynomial I R) (K : Submodule R (J → R))
    (hP : ∀ d, d ≠ 0 → (fun j => (P j).coeff d) ∈ K)
    (Q : (J → R) →ₗ[R] V) (hQ : K ≤ LinearMap.ker Q) (x : I → R) :
    Q (fun j => eval x (P j)) = Q (fun j => eval (0 : I → R) (P j)) := by
  have h := hQ (polynomialFamily_eval_sub_zero_mem P K hP x)
  change Q ((fun j => eval x (P j)) - (fun j => eval (0 : I → R) (P j))) = 0 at h
  exact sub_eq_zero.mp (by simpa only [map_sub] using h)

theorem polynomialFamily_quotient_eval_eq_zero {J I R : Type*} [Fintype J] [CommRing R]
    (P : J → MvPolynomial I R) (K : Submodule R (J → R))
    (hP : ∀ d, d ≠ 0 → (fun j => (P j).coeff d) ∈ K) (x : I → R) :
    K.mkQ (fun j => eval x (P j)) = K.mkQ (fun j => eval (0 : I → R) (P j)) := by
  apply polynomialFamily_linearMap_eval_eq_zero P K hP K.mkQ
  simp only [Submodule.ker_mkQ, le_refl]

theorem frozenPolynomialFamily_coeff_mem {J Full : Type*} [Fintype J]
    (β : J → MvPolynomial Full ℤ) (keep : Full → Prop)
    (fixed : {i // ¬ keep i} → ℤ) (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ d, (∃ i, keep i ∧ d i ≠ 0) →
      (fun j => (((β j).coeff d : ℤ) : ℝ)) ∈ K)
    (α : {i // keep i} →₀ ℕ) (hα : α ≠ 0) :
    (fun j =>
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j))).coeff α) ∈ K := by
  have hreal : ∀ d, (∃ i, keep i ∧ d i ≠ 0) →
      (fun j => (MvPolynomial.map (Int.castRingHom ℝ) (β j)).coeff d) ∈ K := by
    intro d hd
    simpa only [coeff_map, Int.coe_castRingHom] using hcoeff d hd
  have h := polynomialFamily_freeze_coeff_mem
    (fun j => MvPolynomial.map (Int.castRingHom ℝ) (β j)) keep
    (fun i => (fixed i : ℝ)) K hreal α hα
  simpa only [freezePolynomial_map, Int.coe_castRingHom] using h

theorem frozenPolynomialFamily_eval_sub_zero_mem {J Full : Type*} [Fintype J]
    (β : J → MvPolynomial Full ℤ) (keep : Full → Prop)
    (fixed : {i // ¬ keep i} → ℤ) (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ d, (∃ i, keep i ∧ d i ≠ 0) →
      (fun j => (((β j).coeff d : ℤ) : ℝ)) ∈ K)
    (x : {i // keep i} → ℝ) :
    (fun j => eval x
        (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j))) -
      eval (0 : {i // keep i} → ℝ)
        (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j)))) ∈ K := by
  exact polynomialFamily_eval_sub_zero_mem _ K
    (frozenPolynomialFamily_coeff_mem β keep fixed K hcoeff) x

theorem frozenPolynomialFamily_linearMap_eval_eq_zero {J Full V : Type*} [Fintype J]
    [AddCommGroup V] [Module ℝ V]
    (β : J → MvPolynomial Full ℤ) (keep : Full → Prop)
    (fixed : {i // ¬ keep i} → ℤ) (K : Submodule ℝ (J → ℝ))
    (hcoeff : ∀ d, (∃ i, keep i ∧ d i ≠ 0) →
      (fun j => (((β j).coeff d : ℤ) : ℝ)) ∈ K)
    (Q : (J → ℝ) →ₗ[ℝ] V) (hQ : K ≤ LinearMap.ker Q)
    (x : {i // keep i} → ℝ) :
    Q (fun j => eval x
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j)))) =
    Q (fun j => eval (0 : {i // keep i} → ℝ)
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β j)))) := by
  exact polynomialFamily_linearMap_eval_eq_zero _ K
    (frozenPolynomialFamily_coeff_mem β keep fixed K hcoeff) Q hQ x

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.PreparedCommonRadiusDensityCapNested
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

private theorem exists_commonRadius_densityCap_bound (m : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p → (m : ℝ) ≤ p →
      ∀ a n : Fin m → ℕ, (∀ j, (a j : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
      ∀ V : Fin m → ℝ≥0, (∀ j, (V j : ℝ) ≤ Real.exp p) →
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp p →
      4 * ∏ j, earlyConstantDensityCap (a j) (n j)
        (allocatedCommonProductRadius m p p) (V j) ≤ Real.exp ((p + A) ^ A) := by
  let rad : Polynomial ℕ := allocatedCommonProductRadiusLog m Polynomial.X Polynomial.X
  let env : Polynomial ℕ := Polynomial.X + rad + 4
  let cap : Polynomial ℕ := 3 * env ^ 3 + 17 * env ^ 2 + 4
  obtain ⟨A, hA, hbound⟩ := exists_natPolynomial_eval_budget cap
  refine ⟨A, hA, ?_⟩
  intro p hp hm a n ha hn V hV hprofile
  let E := p + allocatedCommonProductRadiusLog m p p + 4
  obtain ⟨hrad, hR, _, hRinv, _⟩ := allocatedCommonProductRadius_bounds m hp hp
  have hpE : p ≤ E := by dsimp only [E]; linarith
  have hradE : allocatedCommonProductRadiusLog m p p ≤ E := by dsimp only [E]; linarith
  have hE : 0 ≤ E := hp.trans hpE
  have heval : env.eval₂ (Nat.castRingHom ℝ) p = E := by
    simp [env, rad, E, allocatedCommonProductRadiusLog, allocatedCommonRadiusLog,
      allocatedBufferedRadiusLog, allocatedBufferedRadiusInput, allocatedProductChartLog,
      allocatedIdealCoverPrimitiveLog, allocatedIdealCoverInputLog, allocatedSiteCoefficientLog,
      allocatedComparisonDimension, Polynomial.eval₂_pow]
  have hcap : earlyFiberCapLog E + 4 ≤ (p + A) ^ A := by
    simpa only [cap, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_ofNat, heval, earlyFiberCapLog] using hbound p hp
  have hprod := earlyFiberCap_exp_bound a n (fun _ => allocatedCommonProductRadius m p p)
    (fun j => (V j : ℝ)) hE (hm.trans hpE) (fun _ => hR)
    (fun j => (V j).coe_nonneg) (fun j => (ha j).trans hpE)
    (fun j => (hn j).trans hpE) (hprofile.trans (Real.exp_le_exp.mpr hpE))
    (fun _ => hRinv.le.trans (Real.exp_le_exp.mpr hradE))
    (fun j => (hV j).trans (Real.exp_le_exp.mpr hpE))
  calc
    4 * ∏ j, earlyConstantDensityCap (a j) (n j)
        (allocatedCommonProductRadius m p p) (V j)
      ≤ Real.exp 4 * Real.exp (earlyFiberCapLog E) :=
        mul_le_mul (by linarith [Real.add_one_le_exp (4 : ℝ)]) hprod
          (Finset.prod_nonneg (fun j _ => earlyConstantDensityCap_nonneg _ _ hR (V j).coe_nonneg))
          (Real.exp_nonneg _)
    _ = Real.exp (earlyFiberCapLog E + 4) := by rw [← Real.exp_add, add_comm]
    _ ≤ _ := Real.exp_le_exp.mpr hcap

theorem exists_commonRadius_densityCap_uniform_bound (maxLayers : ℕ) :
    ∃ A₀ : ℕ, 2 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
      ∀ m : ℕ, m ≤ maxLayers → ∀ p : ℝ, 0 ≤ p → (m : ℝ) ≤ p →
      ∀ a n : Fin m → ℕ, (∀ j, (a j : ℝ) ≤ p) → (∀ j, (n j : ℝ) ≤ p) →
      ∀ V : Fin m → ℝ≥0, (∀ j, (V j : ℝ) ≤ Real.exp p) →
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp p →
      4 * ∏ j, earlyConstantDensityCap (a j) (n j)
        (allocatedCommonProductRadius m p p) (V j) ≤ Real.exp ((p + A) ^ A) := by
  classical
  choose ex hex hb using fun j : Fin (maxLayers + 1) => exists_commonRadius_densityCap_bound j.val
  let A₀ := 2 + ∑ j, ex j
  refine ⟨A₀, by dsimp only [A₀]; omega, ?_⟩
  intro A hA m hm p hp hmp a n ha hn V hV hprofile
  let j : Fin (maxLayers + 1) := ⟨m, by omega⟩
  have hsum : ex j ≤ ∑ i, ex i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hEA : ex j ≤ A := by dsimp only [A₀] at hA; omega
  have hAtwo : (2 : ℝ) ≤ A := by exact_mod_cast (hex j).trans hEA
  have hpow : (p + ex j) ^ ex j ≤ (p + A) ^ A :=
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr hEA)) _).trans
      (pow_le_pow_right₀ (by linarith) hEA)
  exact (hb j p hp hmp a n ha hn V hV hprofile).trans (Real.exp_le_exp.mpr hpow)

theorem exists_prepared_commonRadius_densityCap_forward_bound (maxLayers : ℕ) :
    ∃ A₀ : ℕ, 2 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
      ∀ {X J : Type} {m : ℕ} (prep : RankPreparationFamily X J m),
      m ≤ maxLayers → ∀ M Jalloc : ℕ,
      (∀ j, Fintype.card (prep j).Coord ≤ M) →
      ∀ p : ℝ, 0 ≤ p → (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ p →
      ∀ V : Fin m → ℝ≥0, (∀ j, (V j : ℝ) ≤ Real.exp p) →
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp p →
      ∀ stageCountConstant : ℕ → ℕ, ∀ stage : ℕ,
      4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
        (preparedSamplerTransverse prep j) (allocatedCommonProductRadius m p p) (V j) ≤
          Real.exp (preparedFiniteForwardWork A stageCountConstant stage p) := by
  obtain ⟨A₀, hA₀, hcap⟩ := exists_commonRadius_densityCap_uniform_bound maxLayers
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA X J m prep hm M Jalloc hM p hp hnum V hV hprofile constants stage
  obtain ⟨_, hI, hn⟩ := enlargedPreparedCommonSampler_dimensions prep Jalloc hM
  have hmdim : m ≤ enlargedPreparedCommonSamplerDimension m M Jalloc := by
    unfold enlargedPreparedCommonSamplerDimension
    omega
  have h := hcap A hA m hm p hp ((Nat.cast_le.mpr hmdim).trans hnum)
    (fun j => Fintype.card (PreparedSamplerContinuous prep j)) (preparedSamplerTransverse prep)
    (fun j => (Nat.cast_le.mpr (hI j)).trans hnum)
    (fun j => (Nat.cast_le.mpr (hn j)).trans hnum) V hV hprofile
  apply h.trans (Real.exp_le_exp.mpr ?_)
  rw [preparedFiniteForwardWork_eq]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (le_preparedFiniteForwardParameter A constants stage hp) le_rfl) A

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators NNReal

theorem exists_prepared_commonRadius_densityCap_nested_bound (maxLayers : ℕ) :
    ∃ A₀ : ℕ, 2 ≤ A₀ ∧ ∀ A : ℕ, A₀ ≤ A →
      ∀ {X J : Type} {m : ℕ} (prep : RankPreparationFamily X J m),
      m ≤ maxLayers → ∀ M Jalloc : ℕ,
      (∀ j, Fintype.card (prep j).Coord ≤ M) →
      ∀ p : ℝ, 0 ≤ p → (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ p →
      ∀ V : Fin m → ℝ≥0, (∀ j, (V j : ℝ) ≤ Real.exp p) →
      (probabilityProfileLipschitz : ℝ) ≤ Real.exp p →
      ∀ constants : ℕ → ℕ, ∀ innerDepth outer inner : ℕ,
      4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
        (preparedSamplerTransverse prep j) (allocatedCommonProductRadius m p p) (V j) ≤
          Real.exp (preparedFiniteForwardWork A constants inner
            (candidateNestedForwardSeed A constants innerDepth outer p)) := by
  obtain ⟨A₀, hA₀, hcap⟩ := exists_prepared_commonRadius_densityCap_forward_bound maxLayers
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA X J m prep hm M Jalloc hM p hp hnum V hV hprofile
    constants innerDepth outer inner
  have hAtwo : 2 ≤ A := hA₀.trans hA
  have h := hcap A hA prep hm M Jalloc hM p hp hnum V hV hprofile constants 0
  apply h.trans (Real.exp_le_exp.mpr ?_)
  rw [preparedFiniteForwardWork_eq, preparedFiniteForwardParameter_zero,
    preparedFiniteForwardWork_eq]
  apply pow_le_pow_left₀ (add_nonneg hp (Nat.cast_nonneg A))
  exact add_le_add
    ((le_candidateNestedForwardSeed A constants innerDepth outer hAtwo hp).trans
      (le_preparedFiniteForwardParameter A constants inner
        (candidateNestedForwardSeed_nonneg A constants innerDepth outer hp))) le_rfl

noncomputable def preparedCommonRadiusDensityCapNestedExponent (maxLayers : ℕ) : ℕ :=
  Classical.choose (exists_prepared_commonRadius_densityCap_nested_bound maxLayers)

theorem preparedCommonRadiusDensityCapNestedExponent_two_le (maxLayers : ℕ) :
    2 ≤ preparedCommonRadiusDensityCapNestedExponent maxLayers :=
  (Classical.choose_spec (exists_prepared_commonRadius_densityCap_nested_bound maxLayers)).1

theorem prepared_commonRadius_densityCap_nested_bound (maxLayers A : ℕ)
    (hA : preparedCommonRadiusDensityCapNestedExponent maxLayers ≤ A)
    {X J : Type} {m : ℕ} (prep : RankPreparationFamily X J m)
    (hm : m ≤ maxLayers) (M Jalloc : ℕ)
    (hM : ∀ j, Fintype.card (prep j).Coord ≤ M)
    (p : ℝ) (hp : 0 ≤ p)
    (hnum : (enlargedPreparedCommonSamplerDimension m M Jalloc : ℝ) ≤ p)
    (V : Fin m → ℝ≥0) (hV : ∀ j, (V j : ℝ) ≤ Real.exp p)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp p)
    (constants : ℕ → ℕ) (innerDepth outer inner : ℕ) :
    4 * ∏ j, earlyConstantDensityCap (Fintype.card (PreparedSamplerContinuous prep j))
      (preparedSamplerTransverse prep j) (allocatedCommonProductRadius m p p) (V j) ≤
        Real.exp (preparedFiniteForwardWork A constants inner
          (candidateNestedForwardSeed A constants innerDepth outer p)) :=
  (Classical.choose_spec (exists_prepared_commonRadius_densityCap_nested_bound maxLayers)).2
    A hA prep hm M Jalloc hM p hp hnum V hV hprofile constants innerDepth outer inner

end Erdos3.VectorPolynomial

end

end OAI
end

