import Conjectures.Erdos.ProgressionsPort.G0164
import Conjectures.Erdos.ProgressionsPort.G0165

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Sampling.AllocatedFixedPathRecoveredJointGridComparison
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical
variable {X : Type*} {m : ℕ} {I E : Fin m → Type*} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ) (hm : 0 < m)
local notation "short" => allocatedShortAxis (I := I) U basis L
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Aux" => (Σ j : Fin m, E j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis L

def forecastCongruenceJointAxisEquiv : Out ≃ Aux ⊕ (X ⊕ IntAxis) where
  toFun a := match a with
    | ⟨_, .inl x⟩ => .inr (.inl x.val)
    | ⟨j, .inr (.inl e)⟩ => .inl ⟨j, e⟩
    | ⟨j, .inr (.inr i)⟩ => .inr (.inr ⟨⟨j, i.val⟩, Nat.lt_of_not_ge i.property⟩)
  invFun a := match a with
    | .inl ⟨j, e⟩ => ⟨j, .inr (.inl e)⟩
    | .inr (.inl x) => ⟨⟨0, hm⟩, .inl ⟨x, rfl⟩⟩
    | .inr (.inr a) => ⟨a.val.1, .inr (.inr ⟨a.val.2, Nat.not_le.mpr a.property⟩)⟩
  left_inv a := by
    rcases a with ⟨j, x | e | i⟩
    · rcases j with ⟨j, hj⟩
      rcases x with ⟨x, hx⟩
      change j = 0 at hx
      subst j
      rfl
    · rfl
    · rfl
  right_inv a := by
    rcases a with ⟨j, e⟩ | x | ⟨⟨j, i⟩, ha⟩ <;> rfl

theorem forecastCongruenceJointAxisEquiv_output {R : Type*}
    (u : X → R) (label : ∀ j, Fin (n j) ⊕ E j → R) :
    (fun a => forecastCongruenceOutput short u label
      ((forecastCongruenceJointAxisEquiv (E := E) U basis L hm).symm a)) =
    Sum.elim (fun a : Aux => label a.1 (.inr a.2))
      (Sum.elim u (fun a : IntAxis => label a.val.1 (.inl a.val.2))) := by
  funext a
  rcases a with ⟨j, e⟩ | x | ⟨⟨j, i⟩, ha⟩ <;> rfl

theorem forecastCongruenceJointAxisEquiv_merged_output
    (u : X → ℤ) (ks : AllocatedShortIntegerAxis U basis L → ℤ)
    (ka : IntAxis → ℤ) (deck : ∀ j, E j → ℤ) :
    (fun a => forecastCongruenceOutput short u
      (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis L ks ka ⟨j, i⟩) (deck j))
        ((forecastCongruenceJointAxisEquiv (E := E) U basis L hm).symm a)) =
      Sum.elim (fun a : Aux => deck a.1 a.2) (Sum.elim u ka) := by
  rw [forecastCongruenceJointAxisEquiv_output]
  congr 1
  funext a
  cases a with
  | inl x => rfl
  | inr a => exact forecastIntegerAxisMerge_active U basis L ks ka a

theorem forecastCongruenceJointAxisEquiv_merged_output_mod
    (q : ℕ) (u : X → ℤ) (ks : AllocatedShortIntegerAxis U basis L → ℤ)
    (ka : IntAxis → ℤ) (deck : ∀ j, E j → ℤ) :
    (fun a => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis L ks ka ⟨j, i⟩) (deck j))
        ((forecastCongruenceJointAxisEquiv (E := E) U basis L hm).symm a) : ZMod q)) =
      Sum.elim (fun a : Aux => (deck a.1 a.2 : ZMod q))
        (Sum.elim (fun x => (u x : ZMod q)) (fun a => (ka a : ZMod q))) := by
  have h := forecastCongruenceJointAxisEquiv_merged_output (I := I) U basis L hm u ks ka deck
  funext a
  have ha := congrFun h a
  rw [ha]
  rcases a with ⟨j, e⟩ | x | a <;> rfl

variable [Fintype X] [∀ j, Fintype (E j)]

include hm in
theorem forecastCongruenceJointAxis_card :
    Fintype.card Out = Fintype.card Aux +
      (Fintype.card X + Fintype.card IntAxis) := by
  simpa only [Fintype.card_sum] using
    Fintype.card_congr (forecastCongruenceJointAxisEquiv (X := X) (E := E) (I := I) U basis L hm)

include hm in
theorem forecastCongruenceJointAxis_card_le :
    Fintype.card Out ≤ Fintype.card Aux +
      (Fintype.card X + Fintype.card (Σ j : Fin m, Fin (n j))) := by
  rw [forecastCongruenceJointAxis_card U basis L hm]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Fintype.card_subtype_le _) _) _

theorem forecastCongruenceJointAxis_rationalInactiveForecast
    {P Ω Z : Type*} [Fintype P] [Fintype Ω]
    (inactive : FiniteProbabilityWeights P) (active : P → FiniteProbabilityWeights Ω)
    (gridPoint : P → Z) (Y : P → Ω → Out → ℤ)
    (N : ℕ) [NeZero N] (gridVolume : ℝ) (grid : Z)
    (u : X → ℤ) (ks : AllocatedShortIntegerAxis U basis L → ℤ)
    (ka : IntAxis → ℤ) (deck : ∀ j, E j → ℤ) :
    rationalInactiveForecast inactive active gridPoint Y N gridVolume grid
      (fun a => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis L ks ka ⟨j, i⟩)
          (deck j)) a : ZMod N)) =
    rationalInactiveForecast inactive active gridPoint
      (fun i ω a => Y i ω ((forecastCongruenceJointAxisEquiv U basis L hm).symm a))
      N gridVolume grid
      (Sum.elim (fun a : Aux => (deck a.1 a.2 : ZMod N))
        (Sum.elim (fun x => (u x : ZMod N)) (fun a => (ka a : ZMod N)))) := by
  rw [rationalInactiveForecast_axis_reindex
    (forecastCongruenceJointAxisEquiv (X := X) (E := E) (I := I) U basis L hm)]
  rw [forecastCongruenceJointAxisEquiv_merged_output_mod]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators
variable {X : Type*} [Fintype X]
variable {m : ℕ} {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ) (hm : 0 < m)
local notation "short" => allocatedShortAxis (I := I) U basis L
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Aux" => (Σ j : Fin m, E j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis L
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Domain" => (Spatial → ℝ) × (Output → ℝ)
local notation "axis" => forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis L hm
local notation "join" => forecastJointCoordinateJoin (X := X) (I := I) U basis L

theorem forecastJoint_rational_reference
    {P Ω Z : Type*} [Fintype P] [Fintype Ω]
    (inactive : FiniteProbabilityWeights P) (active : P → FiniteProbabilityWeights Ω)
    (gridPoint : P → Z) (Y : P → Ω → Out → ℤ)
    (N q : ℕ) [NeZero N] (hq : q ∣ N) (gridVolume : ℝ)
    (density : Domain → ℝ) (hdensity : Measurable density)
    (hnonneg : ∀ y, 0 ≤ density y)
    (test : Z → (Out → ZMod q) → Domain → ℂ) :
    (∑' z, 𝔼 r : (Aux ⊕ (X ⊕ IntAxis)) → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint
        (fun i ω a => Y i ω ((axis).symm a)) N gridVolume z r / gridVolume : ℝ) : ℂ) *
      ∫ p : (Cont → ℝ) × ((X ⊕ IntAxis) → ℝ),
        (density (join p.1 p.2) : ℂ) *
          test z (fun a => ZMod.castHom hq (ZMod q) (r (axis a))) (join p.1 p.2)) =
    ∑' z, 𝔼 r : Out → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z r / gridVolume : ℝ) : ℂ) *
        ∫ y, test z (fun a => ZMod.castHom hq (ZMod q) (r a)) y
          ∂realDensityMeasure volume density := by
  apply tsum_congr
  intro z
  symm
  apply Fintype.expect_equiv (outputAxisReindexAddEquiv axis (ZMod N)).toEquiv
  intro r
  rw [rationalInactiveForecast_axis_reindex axis]
  congr 1
  rw [realDensityMeasure_integral_complex volume density hdensity hnonneg]
  rw [forecastJointCoordinateJoin_integral U basis L]
  apply integral_congr_ae
  filter_upwards [] with p
  congr 2
  funext a
  exact congrArg (ZMod.castHom hq (ZMod q)) (congrArg r ((axis).symm_apply_apply a).symm)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal
variable {X : Type*} [Fintype X]
variable {m : ℕ} {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (Lsize : ℕ) (hm : 0 < m)
local notation "short" => allocatedShortAxis (I := I) U basis Lsize
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Aux" => (Σ j : Fin m, E j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis Lsize
local notation "Joint" => X ⊕ IntAxis
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Domain" => (Spatial → ℝ) × (Output → ℝ)
local notation "axis" => forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis Lsize hm
local notation "join" => forecastJointCoordinateJoin (X := X) (I := I) U basis Lsize

variable {PIndex Ω Z : Type*} [Fintype PIndex] [Fintype Ω]
variable (inactive : FiniteProbabilityWeights PIndex) (active : PIndex → FiniteProbabilityWeights Ω)
variable (gridPoint : PIndex → Z) (Y : PIndex → Ω → Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ℤ)
variable (N q : ℕ) [NeZero N] (hq : q ∣ N) (gridVolume : ℝ)
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℝ)
variable (test : Z → (Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ZMod q) →
  (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℂ)
variable (center scale : X ⊕ AllocatedActiveIntegerAxis U basis Lsize → ℝ)

noncomputable def forecastJointOriginalGridMean : ℂ :=
  𝔼 aux : Aux → ZMod N, ∫ c : Cont → ℝ,
    (∑' z, ∑' k : Joint → ℤ,
      (density (join c (fun j => ((k j : ℝ) - center j) / scale j)) : ℂ) *
      ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z
        (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axis a)) / gridVolume : ℝ) : ℂ) *
      test z (fun a => Sum.elim (zmodPiReduction hq aux)
        (fun j => (k j : ZMod q)) (axis a))
        (join c (fun j => ((k j : ℝ) - center j) / scale j))) /
      ((∏ j, scale j : ℝ) : ℂ)

theorem forecastJointOriginalGridMean_reindexed :
    let g := fun p : (Cont → ℝ) × (Joint → ℝ) => density (join p.1 p.2)
    let φ := fun z (r : (Aux ⊕ Joint) → ZMod q) (p : (Cont → ℝ) × (Joint → ℝ)) =>
      test z (fun a => r (axis a)) (join p.1 p.2)
    let Y' := fun i ω a => Y i ω ((axis).symm a)
    forecastJointOriginalGridMean U basis Lsize hm inactive active gridPoint Y N q hq
      gridVolume density test center scale =
      (𝔼 aux : Aux → ZMod N, ∫ c : Cont → ℝ,
        (∑' z, ∑' k : Joint → ℤ,
          (g (c, fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
          ((rationalInactiveForecast inactive active gridPoint Y' N gridVolume z
            (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
          φ z (Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)))
            (c, fun j => ((k j : ℝ) - center j) / scale j)) /
            ((∏ j, scale j : ℝ) : ℂ)) := by
  intro g φ Y'
  have hraw :
      rationalInactiveForecast inactive active gridPoint Y N gridVolume =
        fun z r => rationalInactiveForecast inactive active gridPoint Y' N gridVolume z
          (fun a => r ((axis).symm a)) := by
    funext z r
    exact rationalInactiveForecast_axis_reindex axis inactive active gridPoint Y N gridVolume z r
  unfold forecastJointOriginalGridMean
  simp only [hraw, g, φ, Equiv.apply_symm_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal
variable {X : Type*} [Fintype X]
variable {m : ℕ} {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (Lsize : ℕ) (hm : 0 < m)
local notation "short" => allocatedShortAxis (I := I) U basis Lsize
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Aux" => (Σ j : Fin m, E j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis Lsize
local notation "Joint" => X ⊕ IntAxis
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Domain" => (Spatial → ℝ) × (Output → ℝ)
local notation "axis" => forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis Lsize hm
local notation "join" => forecastJointCoordinateJoin (X := X) (I := I) U basis Lsize

variable {PIndex Ω Z : Type*} [Fintype PIndex] [Fintype Ω]
variable (inactive : FiniteProbabilityWeights PIndex) (active : PIndex → FiniteProbabilityWeights Ω)
variable (gridPoint : PIndex → Z) (Y : PIndex → Ω → Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ℤ)
variable (N q : ℕ) [NeZero N] (hq : q ∣ N) (gridVolume : ℝ)
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℝ)
variable (test : Z → (Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ZMod q) →
  (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℂ)
variable (center scale : X ⊕ AllocatedActiveIntegerAxis U basis Lsize → ℝ)

variable [NeZero q]

private theorem forecastJointOriginalGridMean_reindexed_comparison
    (hV : gridVolume ≠ 0) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P radius δ : ℝ} (hD : 0 ≤ D)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (C L K : ℝ≥0) (hg : LipschitzWith L density) (hg0 : ∀ y, 0 ≤ density y)
    (htest : ∀ z r, LipschitzWith K (test z r))
    (hcap : ∀ y, |density y| ≤ C) (hbound : ∀ z r y, ‖test z r y‖ ≤ 1)
    (hscale : ∀ j, 0 < scale j) (hradius : 0 ≤ radius) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) / scale j ≤ δ)
    (hsupport : ∀ y, radius < ‖y‖ → density y = 0) :
    let g := fun p : (Cont → ℝ) × (Joint → ℝ) => density (join p.1 p.2)
    let φ := fun z (r : (Aux ⊕ Joint) → ZMod q) (p : (Cont → ℝ) × (Joint → ℝ)) =>
      test z (fun a => r (axis a)) (join p.1 p.2)
    let Y' := fun i ω a => Y i ω ((axis).symm a)
    ‖(𝔼 aux : Aux → ZMod N, ∫ c : Cont → ℝ,
        (∑' z, ∑' k : Joint → ℤ,
          (g (c, fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
          ((rationalInactiveForecast inactive active gridPoint Y' N gridVolume z
            (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
          φ z (Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)))
            (c, fun j => ((k j : ℝ) - center j) / scale j)) /
            ((∏ j, scale j : ℝ) : ℂ)) -
      (∑' z, 𝔼 r : (Aux ⊕ Joint) → ZMod N,
      ((rationalInactiveForecast inactive active gridPoint Y' N gridVolume z r / gridVolume : ℝ) : ℂ) *
      ∫ p : (Cont → ℝ) × (Joint → ℝ), (g p : ℂ) * φ z (zmodPiReduction hq r) p
        ∂((volume : Measure (Cont → ℝ)).prod (volume : Measure (Joint → ℝ))))‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card Out + 1) *
        (2 * (2 * radius + 2) ^ Fintype.card Joint * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * radius + 2) ^ Fintype.card Joint * (L : ℝ) * δ)) *
          (2 * radius) ^ Fintype.card Cont +
        (2 * (D / cutoff)) * ∫ y, density y := by
  intro g φ Y'
  have hcard : Fintype.card Out = Fintype.card (Aux ⊕ Joint) := Fintype.card_congr axis
  have hg' : LipschitzWith L g := by
    simpa only [g, Function.comp_def, mul_one] using
      hg.comp (forecastJointCoordinateJoin_lipschitz (X := X) (I := I) U basis Lsize)
  have hφ' (z) (r : (Aux ⊕ Joint) → ZMod q) : LipschitzWith K (φ z r) := by
    simpa only [φ, Function.comp_def, mul_one] using
      (htest z (fun a => r (axis a))).comp
        (forecastJointCoordinateJoin_lipschitz (X := X) (I := I) U basis Lsize)
  have hs' (p : (Cont → ℝ) × (Joint → ℝ)) (hp : radius < ‖p‖) : g p = 0 := by
    apply hsupport
    change radius < ‖join p.1 p.2‖
    rw [forecastJointCoordinateJoin_norm]
    exact hp
  have hp' : ((Fintype.card (Aux ⊕ Joint) + 2 : ℕ) : ℝ) ≤ P := by rwa [← hcard]
  have hd' := fun i => finiteImageCharacteristic_axis_reindex_bound axis (active i) (Y i) N (hdecay i)
  have h := rationalInactive_joint_grid_comparison_instances inactive active gridPoint Y' hV q hq cutoff hcutoff
    hD hp' hd' g φ C L K hg' (fun p => hg0 _) hφ' (fun p => hcap _)
      (fun z r p => hbound _ _ _) center scale hscale hradius hδ hδ1 hmesh hs'
  have hmass : (∫ p : (Cont → ℝ) × (Joint → ℝ), g p
      ∂((volume : Measure (Cont → ℝ)).prod (volume : Measure (Joint → ℝ)))) =
      ∫ y, density y := (forecastJointCoordinateJoin_integral U basis Lsize density).symm
  exact h.trans_eq (by rw [hmass, ← hcard])

set_option maxHeartbeats 750000 in
theorem forecastJointOriginalGridMean_comparison
    (hV : gridVolume ≠ 0) (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P radius δ : ℝ} (hD : 0 ≤ D)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (C L K : ℝ≥0) (hg : LipschitzWith L density) (hg0 : ∀ y, 0 ≤ density y)
    (htest : ∀ z r, LipschitzWith K (test z r))
    (hcap : ∀ y, |density y| ≤ C) (hbound : ∀ z r y, ‖test z r y‖ ≤ 1)
    (hscale : ∀ j, 0 < scale j) (hradius : 0 ≤ radius) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) / scale j ≤ δ)
    (hsupport : ∀ y, radius < ‖y‖ → density y = 0) :
    ‖forecastJointOriginalGridMean U basis Lsize hm inactive active gridPoint Y N q hq
      gridVolume density test center scale -
      (∑' z, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast inactive active gridPoint Y N gridVolume z r / gridVolume : ℝ) : ℂ) *
          ∫ y, test z (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card Out + 1) *
        (2 * (2 * radius + 2) ^ Fintype.card Joint * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * ((2 * radius + 2) ^ Fintype.card Joint * (L : ℝ) * δ)) *
          (2 * radius) ^ Fintype.card Cont +
        (2 * (D / cutoff)) * ∫ y, density y := by
  let g := fun p : (Cont → ℝ) × (Joint → ℝ) => density (join p.1 p.2)
  let φ := fun z (r : (Aux ⊕ Joint) → ZMod q) (p : (Cont → ℝ) × (Joint → ℝ)) =>
    test z (fun a => r (axis a)) (join p.1 p.2)
  let Y' := fun i ω a => Y i ω ((axis).symm a)
  have h := forecastJointOriginalGridMean_reindexed_comparison U basis Lsize hm
    inactive active gridPoint Y N q hq gridVolume density test center scale hV cutoff hcutoff
    hD hP hdecay C L K hg hg0 htest hcap hbound hscale hradius hδ hδ1 hmesh hsupport
  have hmean : forecastJointOriginalGridMean U basis Lsize hm inactive active gridPoint Y N q hq
      gridVolume density test center scale =
      (𝔼 aux : Aux → ZMod N, ∫ c : Cont → ℝ,
        (∑' z, ∑' k : Joint → ℤ,
          (g (c, fun j => ((k j : ℝ) - center j) / scale j) : ℂ) *
          ((rationalInactiveForecast inactive active gridPoint Y' N gridVolume z
            (Sum.elim aux (fun j => (k j : ZMod N))) / gridVolume : ℝ) : ℂ) *
          φ z (Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)))
            (c, fun j => ((k j : ℝ) - center j) / scale j)) /
            ((∏ j, scale j : ℝ) : ℂ)) :=
    forecastJointOriginalGridMean_reindexed U basis Lsize hm inactive active gridPoint Y N q hq
      gridVolume density test center scale
  rw [hmean]
  have href := forecastJoint_rational_reference U basis Lsize hm inactive active gridPoint Y N q hq
    gridVolume density hg.continuous.measurable hg0 test
  rw [← href]
  exact h


end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory
open scoped Classical BigOperators NNReal
variable {X : Type*} [Fintype X]
variable {m : ℕ} {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (Lsize : ℕ) (hm : 0 < m)
local notation "short" => allocatedShortAxis (I := I) U basis Lsize
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Aux" => (Σ j : Fin m, E j)
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis Lsize
local notation "Joint" => X ⊕ IntAxis
local notation "Cont" => (Σ j : Fin m, I j)
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Domain" => (Spatial → ℝ) × (Output → ℝ)
local notation "axis" => forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis Lsize hm
local notation "join" => forecastJointCoordinateJoin (X := X) (I := I) U basis Lsize

variable {PIndex Ω Z : Type*} [Fintype PIndex] [Fintype Ω]
variable (inactive : FiniteProbabilityWeights PIndex) (active : PIndex → FiniteProbabilityWeights Ω)
variable (gridPoint : PIndex → Z) (Y : PIndex → Ω → Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ℤ)
variable (N q : ℕ) [NeZero N] (hq : q ∣ N) (gridVolume : ℝ)
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℝ)
variable (test : Z → (Sigma (AllocatedCongruenceRankOutput X E
  (allocatedShortAxis (I := I) U basis Lsize)) → ZMod q) →
  (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis Lsize a}, Unit) → ℝ)) → ℂ)
variable (center scale : X ⊕ AllocatedActiveIntegerAxis U basis Lsize → ℝ)

theorem forecastJointOriginalGridMean_mul_normalization
    (hV : gridVolume ≠ 0) (hscale : ∀ j, scale j ≠ 0) :
    (gridVolume : ℂ) * ((∏ j, scale j : ℝ) : ℂ) *
      forecastJointOriginalGridMean U basis Lsize hm inactive active gridPoint Y N q hq
        gridVolume density test center scale =
    𝔼 aux : Aux → ZMod N, ∫ c : Cont → ℝ,
      ∑' z, ∑' k : Joint → ℤ,
        (density (join c (fun j => ((k j : ℝ) - center j) / scale j)) : ℂ) *
        (rationalInactiveForecast inactive active gridPoint Y N gridVolume z
          (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axis a)) : ℂ) *
        test z (fun a => Sum.elim (zmodPiReduction hq aux)
          (fun j => (k j : ZMod q)) (axis a))
          (join c (fun j => ((k j : ℝ) - center j) / scale j)) := by
  have hVc : (gridVolume : ℂ) ≠ 0 := by exact_mod_cast hV
  have hTc : ((∏ j, scale j : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr (fun j _ => hscale j)
  unfold forecastJointOriginalGridMean
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro aux haux
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ (fun c => ?_)
  dsimp only
  rw [mul_assoc, mul_div_cancel₀ _ hTc]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro z
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  push_cast
  field_simp

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Joint" => X ⊕ AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)

include hR hσ in
theorem fixedSpatialNativeJointGridMean_comparison
    (e : G ≃ X ⊕ (X ⊕ T)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
    (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget)
    (hz : ∀ a, |z a| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value) (hm : 0 < m)
    (τ : ℝ) (base : X → ℤ) (box : X → ℕ)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    {Ω : Type*} [Fintype Ω]
    (active : Original → FiniteProbabilityWeights Ω)
    (Y : Original → Ω → Out → ℤ)
    (N q : ℕ) [NeZero N] [NeZero q] (hq : q ∣ N)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (gridVolume : ℝ) (hV : gridVolume ≠ 0)
    (center scale : Joint → ℝ) (hscale : ∀ j, 0 < scale j)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P δ : ℝ} (hD : 0 ≤ D)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) / scale j ≤ δ) :
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e rootBudget rootLength z
      h0 h1 hB lower width sample
    let C := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let L := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z false h0)
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let K := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let law := principalTupleWeights (α := Empty) B degree
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let grid := forecastInactiveFixedOutput B U basis S selected c xref
    let test := W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
    ‖forecastJointOriginalGridMean U basis S.value hm law active grid Y N q hq
        gridVolume density test center scale -
      (∑' g, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast law active grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
          ∫ y, test g (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card Out + 1) *
        (2 * 8 ^ Fintype.card Joint * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * (8 ^ Fintype.card Joint * (L : ℝ) * δ)) *
          6 ^ Fintype.card Cont + 2 * (D / cutoff) := by
  classical
  intro lower width density C L K law c grid test
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hSpos : (0 : ℝ) < S.value := by exact_mod_cast S.positive
  have hSreal : (2 : ℝ) ≤ S.value := by exact_mod_cast hS
  have hw : (1 / 2 : ℝ) ≤ ((S.value : ℝ) - 1) / S.value := by
    apply (le_div_iff₀ hSpos).mpr
    linarith
  have hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1 := by
    intro a p
    dsimp only [lower, width]
    rw [abs_zero, zero_add, abs_of_nonneg (le_trans (by norm_num) hw)]
    apply (div_le_one hSpos).mpr
    linarith
  have hbnd := fixedSpatialKernelOriginalForecastDensity_bounds B U basis hR hσ S
    e rootBudget rootLength z h0 h1 hB lower width hhalf
    (fun _ _ => hw) (fun _ _ => le_rfl) sample hs
  have hdata := fixedSpatialKernelOriginalForecastDensity_probability_data B U basis hR hσ S
    e rootBudget rootLength z h0 h1 hB lower width hhalf
    (fun _ _ => hw) (fun _ _ => le_rfl) sample hs
  have hsupport : ∀ y, (3 : ℝ) < ‖y‖ → density y = 0 := by
    intro y hy
    exact fixedSpatialKernelOriginalForecastDensity_zero_of_norm_gt_two B U basis hR hσ S
      e rootBudget rootLength z h0 h1 hB lower width hhalf
      (fun _ _ => hw) (fun _ _ => le_rfl) sample hs hwidth hW hL hsize hz y
      (lt_trans (by norm_num) hy)
  have htest := W.forecastShortGridTest_bounds U basis S.value hb o bW R q hm hperiod hcover
    (fun a => (base a : ℝ) / box a) τ
  have h := forecastJointOriginalGridMean_comparison U basis S.value hm law active grid Y N q hq
    gridVolume density test center scale hV cutoff hcutoff hD hP hdecay C L K
    hbnd.2 hdata.1 (fun g r => (htest g r).2)
    (fun y => by rw [abs_of_nonneg (hdata.1 y)]; exact (hbnd.1 y).2)
    (fun g r => (htest g r).1) hscale (radius := 3) (by norm_num) hδ hδ1 hmesh hsupport
  have hmass : (∫ y, density y) = 1 := hdata.2.2
  norm_num only [hmass, mul_one] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Joint" => X ⊕ AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)

include hR hσ in
theorem fixedSpatialSliceNativeJointGridMean_comparison
    (e : G ≃ X ⊕ (X ⊕ T)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
    (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
    (lowerG widthG : G → ℝ) (hwGne : ∀ g, widthG g ≠ 0)
    (hlG : ∀ g, 0 ≤ lowerG g) (hwG : ∀ g, 0 ≤ widthG g)
    (hcontainedG : ∀ g, lowerG g + widthG g ≤ 1)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (lowerP widthP : ∀ a : Active, B a.val × Fin (degree a.val) → ℝ)
    {δP : ℝ} (hδP : 0 < δP)
    (hwP : ∀ a p, δP ≤ widthP a p) (hlP : ∀ a p, 0 ≤ lowerP a p)
    (hwidthP : ∀ a p, |lowerP a p| + |widthP a p| ≤ 1)
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget)
    (hz : ∀ a, |z a| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hm : 0 < m)
    (τ : ℝ) (base : X → ℤ) (box : X → ℕ)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    {Ω : Type*} [Fintype Ω]
    (law : FiniteProbabilityWeights Original)
    (active : Original → FiniteProbabilityWeights Ω)
    (Y : Original → Ω → Out → ℤ)
    (N q : ℕ) [NeZero N] [NeZero q] (hq : q ∣ N)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (gridVolume : ℝ) (hV : gridVolume ≠ 0)
    (center scale : Joint → ℝ) (hscale : ∀ j, 0 < scale j)
    (cutoff : ℕ) (hcutoff : 0 < cutoff)
    {D P δ : ℝ} (hD : 0 ≤ D)
    (hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ P)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-P))
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hmesh : ∀ j, ((q * cutoff : ℕ) : ℝ) / scale j ≤ δ) :
    let frame := fixedSpatialKernelSliceFrame rootBudget rootLength z lowerG widthG
    let h0slice := fixedSpatialKernelBlock_slice_det_ne_zero e rootBudget rootLength z
      lowerG widthG false h0 hwGne
    let h1slice := fixedSpatialKernelBlock_slice_det_ne_zero e rootBudget rootLength z
      lowerG widthG true h1 hwGne
    let density := fixedSpatialKernelSliceOriginalForecastDensity B U basis S e rootBudget rootLength z
      lowerG widthG h0 h1 hwGne hB lowerP widthP sample
    let C := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame true h1slice) hδP
    let L := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame false h0slice)
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength frame true h1slice) hδP
    let K := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let grid := forecastInactiveFixedOutput B U basis S selected c xref
    let test := W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
    ‖forecastJointOriginalGridMean U basis S.value hm law active grid Y N q hq
        gridVolume density test center scale -
      (∑' g, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast law active grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
          ∫ y, test g (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      ((cutoff : ℝ) ^ (Fintype.card Out + 1) *
        (2 * 8 ^ Fintype.card Joint * ((L : ℝ) + C * K) * δ) +
        (D / cutoff) * (8 ^ Fintype.card Joint * (L : ℝ) * δ)) *
          6 ^ Fintype.card Cont + 2 * (D / cutoff) := by
  classical
  intro frame h0slice h1slice density C L K c grid test
  have hbnd := fixedSpatialKernelSliceOriginalForecastDensity_bounds B U basis hR hσ S
    e rootBudget rootLength z lowerG widthG h0 h1 hwGne hB lowerP widthP
    hδP hwP hlP sample hs
  have hdata := fixedSpatialKernelSliceOriginalForecastDensity_probability_data B U basis hR hσ S
    e rootBudget rootLength z lowerG widthG h0 h1 hwGne hB lowerP widthP
    hδP hwP hlP sample hs
  have hsupport : ∀ y, (3 : ℝ) < ‖y‖ → density y = 0 := by
    intro y hy
    exact fixedSpatialKernelSliceOriginalForecastDensity_zero_of_norm_gt_two B U basis hR hσ S
      e rootBudget rootLength z lowerG widthG h0 h1 hwGne hB lowerP widthP
      hδP hwP hlP sample hs hwidthP hW hL hsize hz hlG hwG hcontainedG y
      (lt_trans (by norm_num) hy)
  have htest := W.forecastShortGridTest_bounds U basis S.value hb o bW R q hm hperiod hcover
    (fun a => (base a : ℝ) / box a) τ
  have h := forecastJointOriginalGridMean_comparison U basis S.value hm law active grid Y N q hq
    gridVolume density test center scale hV cutoff hcutoff hD hP hdecay C L K
    hbnd.2 hdata.1 (fun g r => (htest g r).2)
    (fun y => by rw [abs_of_nonneg (hdata.1 y)]; exact (hbnd.1 y).2)
    (fun g r => (htest g r).1) hscale (radius := 3) (by norm_num) hδ hδ1 hmesh hsupport
  have hmass : (∫ y, density y) = 1 := hdata.2.2
  norm_num only [hmass, mul_one] at h
  exact h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Joint" => X ⊕ AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)

include hR hσ in
theorem fixedSpatialNativeJointGridMean_precision
    (e : G ≃ X ⊕ (X ⊕ T)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
    (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget)
    (hz : ∀ a, |z a| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value) (hm : 0 < m)
    (τ : ℝ) (base : X → ℤ) (box : X → ℕ)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    {Ω : Type*} [Fintype Ω]
    (active : Original → FiniteProbabilityWeights Ω)
    (Y : Original → Ω → Out → ℤ)
    (N q : ℕ) [NeZero N] [NeZero q] (hq : q ∣ N)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (gridVolume : ℝ) (hV : gridVolume ≠ 0)
    (d : ℕ) {Pbound Eerr Q Pτ PR : ℝ} (hPbound : 0 ≤ Pbound) (hEerr : 0 ≤ Eerr)
    {D decayPower : ℝ} (hD : 0 ≤ D) (hDP : D ≤ Real.exp Pbound)
    (hdecayPower : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ decayPower)
    (hdecay : ∀ i (χ : AddChar (Out → ZMod N) ℂ),
      ‖finiteImageCharacteristic (active i) (fun x j => (Y i x j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-decayPower))
    (hdOut : Fintype.card Out ≤ d) (hdJoint : Fintype.card Joint ≤ d)
    (hdCont : Fintype.card Cont ≤ d)
    (hτ : 0 < τ) (hqexp : (q : ℝ) ≤ Real.exp Q) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp PR)
    (hfloor : forecastJointGridSamplerFloor d Pbound Eerr Q PR ≤ S.value)
    (hbox : ∀ i, Real.exp (forecastJointGridAmbientLog d Pbound Eerr Q Pτ) ≤ (box i : ℝ)) :
    let C := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let L := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z false h0)
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let K := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    (C : ℝ) ≤ Real.exp Pbound → (L : ℝ) ≤ Real.exp Pbound →
    (K : ℝ) ≤ Real.exp Pbound →
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e rootBudget rootLength z
      h0 h1 hB lower width sample
    let law := principalTupleWeights (α := Empty) B degree
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let grid := forecastInactiveFixedOutput B U basis S selected c xref
    let test := W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
    ‖forecastJointOriginalGridMean U basis S.value hm law active grid Y N q hq
        gridVolume density test
        (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
        (forecastJointGridScale U basis R S.value box τ) -
      (∑' g, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast law active grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
          ∫ y, test g (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      Real.exp (-Eerr) := by
  intro C L K hcap hLip htestLip lower width density law c grid test
  have hmesh := forecastJointGridScale_mesh_of_floor U basis d hPbound hEerr hR hτ
    q S.value box hqexp hτinv hRinv hfloor hbox
  have hboxpos (i : X) : 0 < box i := Nat.cast_pos.mp ((Real.exp_pos _).trans_le (hbox i))
  have hscale := forecastJointGridScale_pos U basis hR S.value box hboxpos hτ
  have hδ := forecastJointGridMesh_bounds d hPbound hEerr
  have hcomparison := fixedSpatialNativeJointGridMean_comparison B U basis hR hσ S hb o bW W
    e rootBudget rootLength z h0 h1 hB hW hL hsize hz sample hs hS hm τ base box xref
    active Y N q hq hperiod hcover gridVolume hV
    (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
    (forecastJointGridScale U basis R S.value box τ) hscale
    (forecastJointGridCutoff Pbound Eerr) (forecastJointGridCutoff_pos hPbound hEerr)
    hD hdecayPower hdecay hδ.1.le hδ.2 hmesh
  have hbudget := (forecastJointGridErrorBudget d hPbound hEerr).2.2.2.2
    hdOut hdJoint hdCont hD L.coe_nonneg C.coe_nonneg K.coe_nonneg
    hDP hLip hcap htestLip hδ.1.le (le_refl (forecastJointGridMesh d Pbound Eerr))
  exact hcomparison.trans (by simpa only [forecastJointGridError] using hbudget)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X T : Type*} [Fintype G] [Fintype X] [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "Original" => PrincipalIntegerTuples B degree Empty (allocatedPrincipalSides B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Joint" => X ⊕ AllocatedActiveIntegerAxis U basis S.value
local notation "Cont" => (Σ j : Fin m, I j)

local notation "Long" => LayerSamplerLongVariables short G B

local instance recoveredNativeGridPrecisionModulusNeZero (Pr : Finset ℕ) (A : ℕ → ℕ)
    [∀ p : Pr, NeZero p.val] : NeZero (∏ p : Pr, p.val ^ A p.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩

include hR hσ in
theorem allocatedRecoveredNativeJointGridMean_precision
    (e : G ≃ X ⊕ (X ⊕ T)) (rootBudget rootLength : ℝ) (z : Option G × X → ℝ)
    (h0 : (fixedSpatialKernelBlock e rootBudget rootLength z false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e rootBudget rootLength z true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (hW : 0 ≤ rootBudget) (hL : 0 ≤ rootLength)
    (hsize : (Fintype.card G : ℝ) * rootLength ≤ rootBudget)
    (hz : ∀ a, |z a| ≤ 1)
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hS : 2 ≤ S.value) (hm : 0 < m)
    (τ : ℝ) (base : X → ℤ) (box : X → ℕ)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hnoise : allocatedReadNoise read = noise)
    (hinteger : ∀ j i d, allocatedReadProjection read ⟨j, Sum.inr i⟩ d = (sample j).2 i d)
    {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis short j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (Dmod : ℕ)
    (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ Dmod)
    (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val]
    (Aexp : ℕ → ℕ) (hp : ∀ p ∈ Pr, p.Prime) (Rbad : ℕ)
    (hbad : (∏ p ∈ Pr, p ^ largestTestedBadDepth Aexp
      (allocatedActualPrimeBad short spatial kernel block Pr
        (modularForecastRankConstant m Dmod : ℝ)) p read) ≤ Rbad)
    (origin : ∀ p : Pr, Long → ZMod (p.val ^ Aexp p.val))
    (q : ℕ) [NeZero q] (hq : q ∣ ∏ p : Pr, p.val ^ Aexp p.val)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (gridVolume : ℝ) (hV : gridVolume ≠ 0)
    (d : ℕ) {Pbound Eerr Q Pτ PR : ℝ} (hPbound : 0 ≤ Pbound) (hEerr : 0 ≤ Eerr)
    (hDP : (Rbad : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
        modularRankChargeFactor m) ≤ Real.exp Pbound)
    (hdOut : Fintype.card Out ≤ d) (hdJoint : Fintype.card Joint ≤ d)
    (hdCont : Fintype.card Cont ≤ d)
    (hτ : 0 < τ) (hqexp : (q : ℝ) ≤ Real.exp Q) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp PR)
    (hfloor : forecastJointGridSamplerFloor d Pbound Eerr Q PR ≤ S.value)
    (hbox : ∀ i, Real.exp (forecastJointGridAmbientLog d Pbound Eerr Q Pτ) ≤ (box i : ℝ)) :
    let N := ∏ p : Pr, p.val ^ Aexp p.val
    let poly := allocatedForecastPolynomial short base noise (allocatedReadDeck read)
      (allocatedOriginalSampleCongruenceProjection B U basis S sample)
    let pRat := crtPolynomialInputLaw (fun p : Pr => p.val) (fun p : Pr => Aexp p.val)
      (fun _ : Pr => 0)
      (primePower_crt_coprime (fun p : Pr => p.val) (fun p : Pr => Aexp p.val)
        (fun p => hp p.val p.property) Subtype.val_injective) origin
    let active := fun _ : Original => pRat
    let Y := fun v : Original => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N
    let C := fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let L := fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z false h0)
      (fixedSpatialKernelBlockEquiv e rootBudget rootLength z true h1) (δ := 1 / 2) (by norm_num)
    let K := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    (C : ℝ) ≤ Real.exp Pbound → (L : ℝ) ≤ Real.exp Pbound →
    (K : ℝ) ≤ Real.exp Pbound →
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e rootBudget rootLength z
      h0 h1 hB lower width sample
    let law := principalTupleWeights (α := Empty) B degree
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let grid := forecastInactiveFixedOutput B U basis S selected c xref
    let test := W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
    ‖forecastJointOriginalGridMean U basis S.value hm law active grid Y N q hq
        gridVolume density test
        (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
        (forecastJointGridScale U basis R S.value box τ) -
      (∑' g, 𝔼 r : Out → ZMod N,
        ((rationalInactiveForecast law active grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
          ∫ y, test g (fun a => ZMod.castHom hq (ZMod q) (r a)) y
            ∂realDensityMeasure volume density)‖ ≤
      Real.exp (-Eerr) := by
  classical
  intro N poly pRat active Y C L K hcap hLip htestLip lower width density law c grid test
  let Cmod := (modularForecastRankConstant m Dmod : ℝ)
  let D := (Rbad : ℝ) ^ (modularRankDecayExponent m Cmod * modularRankChargeFactor m)
  have hD : 0 ≤ D := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hP : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ modularRankDecayExponent m Cmod :=
    allocatedCongruenceForecastRankConstant_dimension short hm Dmod hDmod
  have hdecay (v : Original) (χ : AddChar (Out → ZMod N) ℂ) :
      ‖finiteImageCharacteristic (active v) (fun t j => (Y v t j : ZMod N)) χ‖ ≤
        D * (orderOf χ : ℝ) ^ (-modularRankDecayExponent m Cmod) :=
    allocatedRecoveredForecast_crt_decay B U basis S base noise read hnoise sample hinteger
      spatial kernel block hm Pr Aexp hp Cmod (Nat.cast_nonneg _) Rbad hbad origin
      (fun k => (v k.1 k.2 : ℤ)) χ
  exact fixedSpatialNativeJointGridMean_precision B U basis hR hσ S hb o bW W
    e rootBudget rootLength z h0 h1 hB hW hL hsize hz sample hs hS hm τ base box xref
    active Y N q hq hperiod hcover gridVolume hV d hPbound hEerr hD hDP hP hdecay
    hdOut hdJoint hdCont hτ hqexp hτinv hRinv hfloor hbox hcap hLip htestLip

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X] {T : Type*} [Fintype T]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Active" => {a : LayerSamplerAxis I n // ¬short a}
local notation "degree" => layerSamplerDegree I n
local notation "Input" => (Σ a : Active, B (Subtype.val a) × Fin (degree (Subtype.val a)))
local notation "Output" => (Σ _a : Active, Unit)
local notation "Sample" => CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
local notation "noise" => allocatedSampleRestrictedProfileNoise B U basis S short

local notation "Spatial" => ((Σ _ : X, Unit ⊕ Empty) → ℝ)
local notation "Domain" => (Spatial × (Output → ℝ))
local notation "budget" => allocatedPhysicalRootBudget B U basis S (fun _ => 0)
local notation "ShortTuple" => PrincipalAxisTuples (α := Empty)
  (allocatedShortAxis (I := I) U basis S.value) (allocatedPrincipalSides B U basis S)

local notation "sides" => allocatedPrincipalSides B U basis S
local notation "hSides" => allocatedPrincipalSides_pos B U basis S
local notation "FullInput" => PrincipalTupleIndex B degree
local notation "Original" => PrincipalIntegerTuples B degree Empty sides

variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (Pr : Finset ℕ) [∀ p : Pr, NeZero p.val] (Aexp : ℕ → ℕ)
local notation "primes" => (fun p : Pr => Subtype.val p)
local notation "exponent" => (fun p : Pr => Aexp (Subtype.val p))
local notation "N" => (∏ p : Pr, Subtype.val p ^ Aexp (Subtype.val p))
local instance fixedPathRecoveredGridCRTModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun p _ => pow_ne_zero _ (NeZero.ne p.val))⟩
local notation "Long" => LayerSamplerLongVariables short G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
local notation "Grid" => AllocatedShortIntegerAxis U basis S.value →
  ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ

local instance fixedPathRecoveredGridCoverNeZero : NeZero W.cover := ⟨W.cover_pos.ne'⟩

include hR hσ in
theorem allocatedFixedPath_recovered_native_jointGrid_comparison
    (τ ξ : ℝ) (hτ : 0 < τ) (hξ : 0 < ξ) (box : X → ℕ) (hbox : ∀ x, 0 < box x)
    (integerFrame : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (hframe : integerFrame ∈ rectangularWeightIndices 0
      (narrowTrimmedSpatialWidths (G := G) (J := FullInput) budget τ ξ box) 1)
    (e : G ≃ X ⊕ (X ⊕ T))
    (h0 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false).det ≠ 0)
    (h1 : (fixedSpatialKernelBlock e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true).det ≠ 0)
    (hB : ∀ a : Active, 4 ≤ Fintype.card (B a.val))
    (sample : Sample)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    {t : ℝ} (ht : 0 < t) (hσbound : ∀ j, |σ j| ≤ t)
    (b : ∀ a : Active, B a.val) {η : ℝ} (hη : 0 < η)
    (A : ℝ≥0) (hA : LipschitzWith A Real.smoothTransition)
    (htail : |t| * polynomialMassC2Budget (Fintype.card Input) m 1 ≤
      slicedPrincipalC2Tolerance (Fintype.card Input) (Fintype.card Active) m 1
        (unitProfilePrincipalLowerBound B) (1 / 2) A η)
    (hS : 2 ≤ S.value) (q : ℕ) [NeZero q] (hsize : q ≤ S.value)
    (hsmall : scalarCubeGridBoundaryConstant Empty * ((q : ℝ) / S.value) < 1)
    (hm : 0 < m) (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (xref : G → IntegerScalarCubeBox Empty S.value)
    (base : X → ℤ)
    (nativePoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (nativePoly j) a ∈ U j)
    (hdegree : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (nativePoly j))
    (hbase : canonicalCoefficientSample U basis hb o sample =
      affineSampleCoefficientTorus U nativePoly hmem
        (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
          integerFrame) (k, x) : ℝ)))
    (hsmallChart : ∀ a, |coefficientSamplerAmbientPoint U basis o sample a| < 1 / 2)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hread : ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n E W.cover → Prop,
      coefficientDeckChartEvent U bW basis hb o W.cover event
        (affineCoefficientCoverSample U nativePoly hmem W.cover
          (fun k x => ((integerBaseTranslation (K := LayerSamplerVariables G I n B) base +
            integerFrame) (k, x) : ℝ))) ↔
        event (allocatedReadCoefficientChartResidues (fun i => (read i : ZMod W.cover))))
    (hnoise : allocatedReadNoise read = integerFrame)
    (hinteger : ∀ j i d, allocatedReadProjection read ⟨j, Sum.inr i⟩ d = (sample j).2 i d)
    {Lrank : ℕ} (spatial : Fin Lrank ↪ G)
    (kernelRank : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis short j, Fin Lrank ↪ B ⟨j,a.val⟩)
    (Dmod : ℕ)
    (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ Dmod)
    (hp : ∀ p ∈ Pr, p.Prime) (Rbad : ℕ)
    (hbad : (∏ p ∈ Pr, p ^ largestTestedBadDepth Aexp
      (allocatedActualPrimeBad short spatial kernelRank block Pr
        (modularForecastRankConstant m Dmod : ℝ)) p read) ≤ Rbad)
    (origin : ∀ p : Pr, Long → ZMod (p.val ^ Aexp p.val))
    (hqN : q ∣ N) {gridVolume : ℝ} (hV : gridVolume ≠ 0)
    (d : ℕ) {Pbound Eerr Q Pτ PR : ℝ} (hPbound : 0 ≤ Pbound) (hEerr : 0 ≤ Eerr)
    (hDP : (Rbad : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
        modularRankChargeFactor m) ≤ Real.exp Pbound)
    (hdOut : Fintype.card Out ≤ d)
    (hdJoint : Fintype.card (X ⊕ AllocatedActiveIntegerAxis U basis S.value) ≤ d)
    (hdCont : Fintype.card (Σ j : Fin m, I j) ≤ d)
    (hqexp : (q : ℝ) ≤ Real.exp Q) (hτinv : τ⁻¹ ≤ Real.exp Pτ)
    (hRinv : ∀ j, (R j)⁻¹ ≤ Real.exp PR)
    (hfloor : forecastJointGridSamplerFloor d Pbound Eerr Q PR ≤ S.value)
    (hboxLarge : ∀ i, Real.exp (forecastJointGridAmbientLog d Pbound Eerr Q Pτ) ≤ (box i : ℝ))
    (hcap : (fixedSpatialOriginalForecastCap B
      (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ)
        (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true h1)
      (δ := 1 / 2) (by norm_num) : ℝ) ≤ Real.exp Pbound)
    (hLip : (fixedSpatialOriginalForecastLip B
      (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ)
        (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) false h0)
      (fixedSpatialKernelBlockEquiv e budget (S.value : ℝ)
        (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) true h1)
      (δ := 1 / 2) (by norm_num) : ℝ) ≤ Real.exp Pbound)
    (htestLip : ((Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R) : ℝ≥0) : ℝ) ≤
      Real.exp Pbound) :
    let c := fun a => (sample (selected a).1).2 (selected a).2
    let projection := allocatedOriginalSampleCongruenceProjection B U basis S sample
    let poly := allocatedForecastPolynomial short base integerFrame (allocatedReadDeck read) projection
    let lower := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) => (0 : ℝ)
    let width := fun (_a : Active) (_p : B _a.val × Fin (degree _a.val)) =>
      ((S.value : ℝ) - 1) / S.value
    let Kφ := Lip * max ‖τ / 8‖₊ (forecastNativeAmbientLip U basis o R)
    let K := Kφ * allocatedOriginalSampleFullSliceLip B U basis S t
    let kernel := FiniteProbabilityWeights.pi (fun _ : G => integerScalarCubeWeights Empty S.value S.positive)
    let law := principalTupleWeights (α := Empty) B degree sides hSides
    let density := fixedSpatialKernelOriginalForecastDensity B U basis S e budget
      (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame) h0 h1 hB lower width sample
    let pRat := crtPolynomialInputLaw primes exponent (fun _ : Pr => 0)
      (primePower_crt_coprime primes exponent (fun p => hp p.val p.property)
        Subtype.val_injective) origin
    let grid := forecastInactiveFixedOutput B U basis S selected c xref
    let Y := fun v : Original => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N
    let test := W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
      (fun a => (base a : ℝ) / box a) τ
    ‖kernel.complexMean (fun x => law.complexMean (fun v =>
        W.eval box nativePoly (fun a => base a + integerPhysicalSite
          (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a))) -
      forecastJointOriginalGridMean U basis S.value hm law (fun _ => pRat) grid Y N q hqN
        gridVolume density test
        (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
        (forecastJointGridScale U basis R S.value box τ)‖ ≤
      ((Fintype.card Input : ℝ) * ((q : ℝ) / S.value) +
        (2 * ((2 * scalarCubeGridBoundaryConstant Empty + K * 2) *
          ∑ _j : Input, (q : ℝ) / S.value + K * (1 / S.value)) + 2 * η)) +
      (1 + 2 * (2 * scalarCubeGridBoundaryConstant Empty + Kφ)) *
        (Fintype.card G * ((q : ℝ) / S.value)) + (Kφ : ℝ) * ξ + Real.exp (-Eerr) := by
  classical
  intro c projection poly lower width Kφ K kernel law density pRat grid Y test
  let reference : ℂ := ∑' g, 𝔼 r : Out → ZMod N,
    ((rationalInactiveForecast law (fun _ => pRat) grid Y N gridVolume g r / gridVolume : ℝ) : ℂ) *
      ∫ y, test g (fun a => ZMod.castHom hqN (ZMod q) (r a)) y
        ∂realDensityMeasure volume density
  have hsrc := allocatedFixedPath_recovered_native_rational_density_comparison
    B U basis hR hσ S primes exponent hb o bW W τ ξ hτ hξ box hbox integerFrame hframe
    e h0 h1 hB sample hs ht hσbound b hη A hA htail hS q hsize hsmall hm hperiod hcover
    xref base nativePoly hmem hdegree hbase hsmallChart read hread
    (fun p => hp p.val p.property) Subtype.val_injective
    (primePower_crt_coprime primes exponent (fun p => hp p.val p.property)
      Subtype.val_injective) origin hqN hV
  have hg := allocatedFixedPathKernelFrame_geometry B U basis S hτ hξ box hbox integerFrame hframe
  have hgrid := allocatedRecoveredNativeJointGridMean_precision B U basis hR hσ S hb o bW W
    e budget (S.value : ℝ) (allocatedFixedPathKernelFrame B U basis S τ ξ box integerFrame)
    h0 h1 hB hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 sample hs hS hm τ base box xref
    integerFrame read hnoise hinteger spatial kernelRank block Dmod hDmod Pr Aexp hp Rbad hbad
    origin q hqN hperiod hcover gridVolume hV d hPbound hEerr hDP hdOut hdJoint hdCont
    hτ hqexp hτinv hRinv hfloor hboxLarge hcap hLip htestLip
  have htriangle := norm_sub_le_norm_sub_add_norm_sub
    (kernel.complexMean (fun x => law.complexMean (fun v =>
      W.eval box nativePoly (fun a => base a + integerPhysicalSite
        (allocatedPhysicalCubeRoot B U basis S (fun _ => 0) x v) integerFrame a))))
    reference
    (forecastJointOriginalGridMean U basis S.value hm law (fun _ => pRat) grid Y N q hqN
      gridVolume density test
      (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
      (forecastJointGridScale U basis R S.value box τ))
  rw [norm_sub_rev reference] at htriangle
  exact htriangle.trans (add_le_add hsrc hgrid)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.AllocatedForecastPrimitiveCapBound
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

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (inactive : LayerSamplerAxis I n → Prop)
variable (hm : 0 < m)
variable (Pr : Finset ℕ) [∀ q : Pr, NeZero q.val]
variable (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
variable (rdeck : ∀ j : Fin m,
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → Eout j → ℤ)
variable (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
  BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (Rbad : ℕ)
variable (hbad : (∏ q : Pr, q.val ^ allocatedCongruenceBadDepth
  inactive noise rdeck projection spatial kernel block Pr Aexp
    (modularForecastRankConstant m Dmod : ℝ) q.val) ≤ Rbad)
variable (base : X → ℤ)
variable (origin : ∀ q : Pr, LayerSamplerLongVariables inactive G B → ZMod (q.val ^ Aexp q.val))

local notation "Vact" => LayerSamplerLongVariables inactive G B
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout inactive)
local notation "N" => (∏ q : Pr, (Subtype.val q) ^ Aexp (Subtype.val q))
local notation "poly" => allocatedForecastPolynomial inactive base noise rdeck projection
local notation "pRat" => crtPolynomialInputLaw (fun q : Pr => (Subtype.val q))
  (fun q : Pr => Aexp (Subtype.val q)) (fun q : Pr => epres (Subtype.val q))
  (primePower_crt_coprime (fun q : Pr => (Subtype.val q)) (fun q : Pr => Aexp (Subtype.val q))
    (fun q => hPr (Subtype.val q) (Subtype.property q)) Subtype.val_injective) origin
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)
local notation "Pdecay" => modularRankDecayExponent m Cmod
local notation "Cdecay" => (((Rbad * ∏ q : Pr, (Subtype.val q) ^ epres (Subtype.val q) : ℕ) : ℝ) ^
  (modularRankDecayExponent m Cmod * modularRankChargeFactor m))

local instance primitiveCapModularSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hgrid : ∀ a, allocatedGridAxis (I := I) U b S.value
      ⟨(selected a).1, Sum.inr (selected a).2⟩)

variable (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)

variable (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

theorem exists_allocated_modular_forecast_smooth_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {amin δslice : ℝ} (hamin : 0 < amin) (hδslice : 0 < δslice)
    (hprincipal : ∀ a : {a : LayerSamplerAxis I n // ¬inactive a},
      amin ≤ unitProfilePrincipalSize (B := B) a.val)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (ractive : ActiveProfileCoefficientIndex G B (layerSamplerDegree I n) inactive → ℝ)
    (hractive : ∀ e, |ractive e| ≤ 1)
    {κ : ℝ} (hκ : 0 < κ) (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp)
    (hminor : κ ≤ |(Matrix.of (fun i j => (dirs i (site j) : ℝ) / Lsp)).det|) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let SmoothCoord := (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬inactive a}, Unit) → ℝ))
    let density := allocatedFixedPathForecastDensity (X := X)
      B inactive R σ site root dirs hpivot hWsp hLsp hBactive lower width ractive
    let Cs := (Real.toNNReal (anisotropicSpatialDensityCap site κ) + 1) ^ Fintype.card X
    let Ks := Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip site κ) *
      (Real.toNNReal (anisotropicSpatialDensityCap site κ) + 1) ^ Fintype.card X
    let Acap := allocatedFixedPathLiftRowCap inactive hamin hδslice
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (Cl * Ks + Cs * Kl + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected c x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  have hCdecay : 0 ≤ Cdecay := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hPdecay : ((Fintype.card Out + 2 : ℕ) : ℝ) ≤ Pdecay :=
    allocatedCongruenceForecastRankConstant_dimension inactive hm Dmod hDmod
  have hdecay (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S)) (χ : AddChar (Out → ZMod N) ℂ) :=
    allocatedForecastPolynomial_crt_decay_of_bad_product inactive noise rdeck projection spatial kernel block
      hm Pr Aexp epres hPr Cmod (Nat.cast_nonneg _) Rbad hbad base origin
      (fun k => (y k.1 k.2 : ℤ)) χ
  exact exists_forecast_actual_smooth_rational_source B U b S hR hσ
    selected hselected poly N pRat T hT hD hP hp hv hPp hTv hδ hE hδE
    hsize hR1 hsmall hgrid c hc hσ1 L hL hprimitive hB hPscale hRinv hslots
    hCdecay hPdecay hdecay hPcap hpcap hPcapp hprimitiveCap
    inactive site root dirs hpivot hWsp hLsp hBactive lower width
    hamin hδslice hprincipal hwidth hlower ractive hractive hκ hroot hminor

end RationalSite

end Erdos3.VectorPolynomial

end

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

attribute [local instance] ScalarSiteExpansion.termFinite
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

local instance primitiveCapOriginalSampleSourceModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)

variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
  (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample j))

local notation "pathCoefficients" => allocatedOriginalSampleInactiveCoefficients B selected sample

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall sample hs hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hPr hDmod hbad

theorem exists_allocated_original_sample_modular_forecast_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let SmoothCoord := (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a}, Unit) → ℝ))
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U b S site root dirs hpivot hWsp hLsp hBactive lower width sample
    let Cs := (Real.toNNReal (anisotropicSpatialDensityCap site 1) + 1) ^ Fintype.card X
    let Ks := Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip site 1) *
      (Real.toNNReal (anisotropicSpatialDensityCap site 1) + 1) ^ Fintype.card X
    let Acap := allocatedFixedPathLiftRowCap (allocatedShortAxis (I := I) U b S.value) (unitProfilePrincipalLowerBound_pos B) hδslice
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (Cl * Ks + Cs * Kl + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected pathCoefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  have hc := allocatedOriginalSampleInactiveCoefficients_supported B selected U b hR hσ S sample hs
  have hgrid (a : A) := allocatedShortAxis_grid B U b S
    ⟨(selected a).1, Sum.inr (selected a).2⟩ (hsmall a)
  exact exists_allocated_modular_forecast_smooth_source
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (inactive := (allocatedShortAxis (I := I) U b S.value)) (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres)
    (hPr := hPr) (Dmod := Dmod) (hDmod := hDmod)
    (noise := noise) (rdeck := rdeck) (projection := projection)
    (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    (selected := selected) (hselected := hselected) (T := T) (hT := hT)
    (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
    (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize)
    (hR1 := hR1) (hsmall := hsmall) (hgrid := hgrid) (c := pathCoefficients) (hc := hc)
    (hσ1 := hσ1) (L := L) (hL := hL) (hprimitive := hprimitive) (hB := hB)
    (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
    (hPcap := hPcap) (hpcap := hpcap) (hPcapp := hPcapp) (hprimitiveCap := hprimitiveCap)
    (site := site) (root := root) (dirs := dirs) (hpivot := hpivot)
    (hWsp := hWsp) (hLsp := hLsp) (hBactive := hBactive) (lower := lower) (width := width)
    (hamin := unitProfilePrincipalLowerBound_pos B) (hδslice := hδslice)
    (hprincipal := fun a => unitProfilePrincipalLowerBound_le B a.val)
    (hwidth := hwidth) (hlower := hlower)
    (ractive := allocatedSampleRestrictedProfileNoise B U b S (allocatedShortAxis (I := I) U b S.value) sample)
    (hractive := allocatedSampleRestrictedProfileNoise_short_abs_le B U b hR hσ S sample hs)
    (hκ := zero_lt_one) (hroot := hroot)
    (hminor := by simp only [Matrix.det_isEmpty, abs_one, le_refl])

end RationalSite

end Erdos3.VectorPolynomial

end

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

local instance originalSampleCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem allocatedOriginalSample_modular_forecast_norm_le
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
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
    (outPoint : Out → ZMod N)
    (y : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ))) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U b S site root dirs hpivot hWsp hLsp hBactive lower width sample
    let H : ℝ := allocatedOriginalForecastCap (X := X) B U b S site hδslice + 1
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
      (forecastInactiveFixedOutput B U b S selected coeff x)
      (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
      (fun a _ => z a) outPoint : ℂ)‖ ≤ H * Real.exp Ig * (1 + Cdecay) := by
  intro law coeff density H Ig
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
  have hnoise := allocatedSampleRestrictedProfileNoise_short_abs_le B U b hR hσ S sample hs
  have hdensity := (allocatedFixedPathForecastDensity_cap_lipschitz (X := X)
    B (allocatedShortAxis U b S.value) R σ site root dirs hpivot hWsp hLsp
    (fun j => (hR j).ne') hBactive lower width (unitProfilePrincipalLowerBound_pos B) hδslice
    (fun a => unitProfilePrincipalLowerBound_le B a.val) hwidth hlower
    (allocatedSampleRestrictedProfileNoise B U b S (allocatedShortAxis U b S.value) sample)
    hnoise zero_lt_one hroot (by simp only [Matrix.det_isEmpty, abs_one, le_refl])).1 y
  have hdensity0 : 0 ≤ density y := hdensity.1
  have hdensityH : density y ≤ H :=
    hdensity.2.trans (le_add_of_nonneg_right zero_le_one)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hdensity0, abs_of_nonneg hrat0]
  calc
    _ ≤ H * (Real.exp Ig * (1 + Cdecay)) := mul_le_mul hdensityH hrat hrat0 (by dsimp [H]; positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule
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

attribute [local instance] ScalarSiteExpansion.termFinite
variable {X : Type*} [Fintype X]
variable {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
variable (hm : 0 < m)
variable (Dmod : ℕ)
variable (hDmod : Fintype.card X + ∑ j : Fin m, (Fintype.card (Eout j) + n j) ≤ Dmod)
variable {Lrank : ℕ}
variable (spatial : Fin Lrank ↪ G) (kernel : ∀ j : Fin m, Fin Lrank × Fin (j.val + 1) ↪ G)
variable (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis (allocatedShortAxis (I := I) U b S.value) j, Fin Lrank ↪ B ⟨j, a.val⟩)
variable (base : X → ℤ)
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (ambientPoly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
variable (hmem : ∀ j d, coefficients (ambientPoly j) d ∈ U j)

local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U b S.value))
local notation "Cmod" => (modularForecastRankConstant m Dmod : ℝ)

local instance physicalSourceModulusNeZero (Pr : Finset ℕ) (Aexp : ℕ → ℕ)
    [∀ q : Pr, NeZero q.val] : NeZero (∏ q : Pr, q.val ^ Aexp q.val) :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

local instance (N : ℕ) [NeZero N] (χ : AddChar (Out → ZMod N) ℂ) : NeZero (orderOf χ) :=
  ⟨(isOfFinOrder_of_finite χ).orderOf_pos.ne'⟩

section RationalSite

variable (selected : A → Σ j : Fin m, Fin (n j))

variable (hselected : Function.Injective selected)

variable [siteInst1 : ∀ a, Nonempty (B ⟨(selected a).1, Sum.inr (selected a).2⟩)]

variable (T : ℕ)

variable (hT : 0 < T)

variable {D P p v δ E : ℝ}

variable (hD : AllocatedComparisonDimensions (G := G) B Empty
      (fun _ : Fin m => ((Finset.univ : Finset (Finset Empty)) : Type)) D)

variable (hP : 1 ≤ P)

variable (hp : 0 ≤ p)

variable (hv : 0 ≤ v)

variable (hPp : P ≤ Real.exp p)

variable (hTv : (T : ℝ) ≤ Real.exp v)

variable (hδ : 0 < δ)

variable (hE : 0 ≤ E)

variable (hδE : δ⁻¹ ≤ Real.exp E)

variable (hsize : T ≤ S.value)

variable (hR1 : ∀ a, R (selected a).1 ≤ 1)

variable (hsmall : ∀ a, basisAxisScale (b (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))

variable (hσ1 : ∀ a, σ (selected a).1 ≤ 1)

variable (L : ℝ≥0)

variable (hL : LipschitzWith L Real.smoothTransition)

variable (hprimitive : scalarCubePrimitiveEnvelope Empty L 1 0 T ≤ P)

variable (hB : ∀ a, uniformSpectrumBlockCount (selected a).1.val 1 ((selected a).1.val + 1) ≤
      Fintype.card (B ⟨(selected a).1, Sum.inr (selected a).2⟩))

variable {Pscale : ℝ}

variable (hPscale : 0 ≤ Pscale)

variable (hRinv : ∀ a, (R (selected a).1)⁻¹ ≤ Real.exp Pscale)

variable (hslots : ∀ a, ((layerIntegerPrincipalSlots (G := G) B
      (selected a).1 (selected a).2).card : ℝ) ≤ Pscale)

include selected hselected siteInst1 T hT hD hP hp hv hPp hTv hδ hE hδE hsize
  hR1 hsmall hσ1 L hL hprimitive hB hPscale hRinv hslots
  hm hDmod

theorem exists_allocated_physical_modular_forecast_source
    {Pcap pcap : ℝ} (hPcap : 1 ≤ Pcap) (hpcap : 0 ≤ pcap)
    (hPcapp : Pcap ≤ Real.exp pcap)
    (hprimitiveCap : scalarCubePrimitiveEnvelope Empty L 1 0 1 ≤ Pcap)
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a}, 4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp) :
    ∃ (sample : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
      (read : (Option (LayerSamplerVariables G I n B) × X → ℤ) →
        AllocatedActualCoefficientIndex G X I Eout n B → ℤ),
      (∀ z, allocatedReadNoise (read z) = z ∧
        (allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ≠ 0 →
        (canonicalCoefficientSample U b hb o (sample z) =
          affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ∧
        (∀ j, mixedArrayInChart (euclideanSubspace (U j)) (b j) (o j) (sample z j) ∧
          mixedArraySupported (allocatedLayerCenters B U b S j)
            (allocatedLayerWidths B U b S j)
            (allocatedLayerIntegerPMFs B U b hR hσ S j) (sample z j)) ∧
        (∀ (j : Fin m) (i : Fin (n j))
          (e : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
          allocatedReadProjection (read z) ⟨j, Sum.inr i⟩ e = (sample z j).2 i e) ∧
        ∀ (q : ℕ) (hq : 0 < q), letI : NeZero q := ⟨hq.ne'⟩
          ∀ event : CoefficientChartResidues (LayerSamplerVariables G I n B) n Eout q → Prop,
            coefficientDeckChartEvent U bW b hb o q event
              (affineCoefficientCoverSample U ambientPoly hmem q (fun k x => (z (k,x) : ℝ))) ↔
            event (allocatedReadCoefficientChartResidues (fun i => (read z i : ZMod q)))) ) ∧
      ∀ (z : Option (LayerSamplerVariables G I n B) × X → ℤ),
        allocatedCoefficientDensity B U b hb o hR hσ S
          (affineSampleCoefficientTorus U ambientPoly hmem (fun k x => (z (k,x) : ℝ))) ≠ 0 →
      ∀ (Pr : Finset ℕ) (primeNZ : ∀ q : Pr, NeZero q.val), letI := primeNZ;
      ∀ (Aexp epres : ℕ → ℕ) (hPr : ∀ q ∈ Pr, q.Prime) (Rbad : ℕ),
        (∏ q ∈ Pr, q ^ largestTestedBadDepth Aexp
          (fun q a z => allocatedActualPrimeBad (allocatedShortAxis (I := I) U b S.value)
            spatial kernel block Pr Cmod q a (read z)) q z) ≤ Rbad →
      ∀ (origin : ∀ q : Pr,
          LayerSamplerLongVariables (allocatedShortAxis (I := I) U b S.value) G B →
            ZMod (q.val ^ Aexp q.val)),
    let N := ∏ q : Pr, q.val ^ Aexp q.val
    let poly := allocatedForecastPolynomial (allocatedShortAxis (I := I) U b S.value)
      base z (allocatedReadDeck (read z))
      (fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)
    let pRat := crtPolynomialInputLaw (fun q : Pr => q.val)
      (fun q : Pr => Aexp q.val) (fun q : Pr => epres q.val)
      (primePower_crt_coprime (fun q : Pr => q.val) (fun q : Pr => Aexp q.val)
        (fun q => hPr q.val q.property) Subtype.val_injective) origin
    let Cdecay := (((Rbad * ∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ^
      (modularRankDecayExponent m Cmod * modularRankChargeFactor m))
    let pathCoefficients := allocatedOriginalSampleInactiveCoefficients B selected (sample z)
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let Ch := Finset.univ.filter (fun χ : AddChar (Out → ZMod N) ℂ => orderOf χ ≤ T)
    let Pos := fun χ : Ch =>
      {r : PrincipalTupleIndex B (layerSamplerDegree I n) → Option Empty → ZMod (orderOf χ.val) //
        0 < law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r))}
    letI : ∀ χ : Ch, Fintype (Pos χ) := fun χ => by
      dsimp only [Pos]
      infer_instance
    let scale := fun a => basisAxisScale (b (selected a).1) (selected a).2
    let W := 4 * (Pscale + 8)
    let O := allocatedInactiveJointSiteLog m D p v (E + D * W) + W
    let SmoothCoord := (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬(allocatedShortAxis (I := I) U b S.value) a}, Unit) → ℝ))
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U b S site root dirs hpivot hWsp hLsp hBactive lower width (sample z)
    let Cs := (Real.toNNReal (anisotropicSpatialDensityCap site 1) + 1) ^ Fintype.card X
    let Ks := Fintype.card X * Real.toNNReal (anisotropicSpatialDensityLip site 1) *
      (Real.toNNReal (anisotropicSpatialDensityCap site 1) + 1) ^ Fintype.card X
    let Acap := allocatedFixedPathLiftRowCap (allocatedShortAxis (I := I) U b S.value) (unitProfilePrincipalLowerBound_pos B) hδslice
    let Cl := ∏ j, Acap j
    let Kl := (∏ j, (Acap j + 1)) * ∑ j, Acap j * (2 * Acap j)
    let H : ℝ := Cs * Cl + 1
    let Ig := Fintype.card A * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let weight := fun (χ : Ch) (r : Pos χ) =>
      (law.mass (Finset.univ.filter (fun y => principalResidueLabel (orderOf χ.val) y = r.val)) : ℂ) *
        forecastInactiveCharacterCoefficient poly N pRat χ.val r.val
    ∃ e : ∀ χ : Ch, Pos χ → A → ScalarSiteExpansion.{0,0} (Finset Empty),
      (∀ χ r a, (e χ r a).Bounds (Real.exp O) (Real.exp O) (Real.exp O)
        ⟨Real.exp O, Real.exp_nonneg _⟩ (Real.exp (allocatedInactiveSupportLog D))) ∧
      let Term := Σ χ : Ch, Σ r : Pos χ, ∀ a, (e χ r a).Term
      let coeff := fun t : Term => (H : ℂ) * forecastSiteMixtureCoefficient (e t.1) (weight t.1) t.2
      let factor := fun (outPoint : Out → ZMod N) (t : Term) (z : A → ℤ)
          (y : SmoothCoord × (A → ℝ)) =>
        (star (t.1.val outPoint) * ((density y.1 : ℂ) / (H : ℂ))) *
          siteFamilyFactor (e t.1 t.2.1) t.2.2 ∅
            (fun a => (z a : ZMod ((e t.1 t.2.1 a).period (t.2.2 a)))) y.2
      (∑ t : Term, ‖coeff t‖) ≤ H * ((T : ℝ) ^ (Fintype.card Out + 1) * Real.exp (Fintype.card A * O)) ∧
      (∀ outPoint t z y, ‖factor outPoint t z y‖ ≤ 1) ∧
      (∀ outPoint t z, LipschitzWith
        (Cl * Ks + Cs * Kl + Fintype.card A * ⟨Real.exp O, Real.exp_nonneg _⟩) (factor outPoint t z)) ∧
      ∀ (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
          (outPoint : Out → ZMod N) (y : SmoothCoord),
        ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
          (forecastInactiveFixedOutput B U b S selected pathCoefficients x)
          (fun y t j => integerLongPolynomialOutput poly (fun k => (y k.1 k.2 : ℤ)) N t j)
          N (∏ a, (scale a : ℝ)) (fun a _ => z a) outPoint : ℂ) -
          ∑ t : Term, coeff t * factor outPoint t z (y, fun a => (z a : ℝ) / scale a)‖ ≤
          H * (Real.exp Ig * (Cdecay / T) + (T : ℝ) ^ (Fintype.card Out + 1) * δ) := by
  obtain ⟨sample, read, hread⟩ := exists_allocatedPhysical_recovered_sample_read
    B U bW b hb o S hR hσ ambientPoly hmem
  refine ⟨sample, read, hread, ?_⟩
  intro z hz Pr primeNZ
  let _ := primeNZ
  intro Aexp epres hPr Rbad htail origin
  have hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j)
      (sample z j) := fun j => (((hread z).2 hz).2.1 j).2
  have hbad := allocatedPhysical_forecast_bad_product_le
    (allocatedShortAxis (I := I) U b S.value) spatial kernel block Pr Cmod Aexp
    read z (hread z).1 Rbad htail
  exact exists_allocated_original_sample_modular_forecast_source
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres)
    (hPr := hPr) (Dmod := Dmod) (hDmod := hDmod)
    (noise := z) (rdeck := allocatedReadDeck (read z))
    (projection := fun j a => allocatedReadProjection (read z) ⟨j, a.val⟩)
    (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    (selected := selected) (hselected := hselected) (T := T) (hT := hT)
    (hD := hD) (hP := hP) (hp := hp) (hv := hv) (hPp := hPp) (hTv := hTv)
    (hδ := hδ) (hE := hE) (hδE := hδE) (hsize := hsize)
    (hR1 := hR1) (hsmall := hsmall) (sample := sample z) (hs := hs)
    (hσ1 := hσ1) (L := L) (hL := hL) (hprimitive := hprimitive) (hB := hB)
    (hPscale := hPscale) (hRinv := hRinv) (hslots := hslots)
    (hPcap := hPcap) (hpcap := hpcap) (hPcapp := hPcapp) (hprimitiveCap := hprimitiveCap)
    (site := site) (root := root) (dirs := dirs) (hpivot := hpivot)
    (hWsp := hWsp) (hLsp := hLsp) (hBactive := hBactive) (lower := lower) (width := width)
    (hδslice := hδslice) (hwidth := hwidth) (hlower := hlower) (hroot := hroot)

end RationalSite

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

theorem forecastActualCap_early_exp_bound (m Dmod a Rbad Qpres : ℕ)
    {D pcap Pscale H Psm Pbad Ppres : ℝ}
    (hD : 0 ≤ D) (hpcap : 0 ≤ pcap) (hPscale : 0 ≤ Pscale) (ha : (a : ℝ) ≤ D)
    (hHcap : H ≤ Real.exp Psm)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad) (hQpres : (Qpres : ℝ) ≤ Real.exp Ppres) :
    let Pin := D * (VectorPolynomial.allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    H * Real.exp ((a : ℝ) *
        (VectorPolynomial.allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))) *
      (1 + ((Rbad * Qpres : ℕ) : ℝ) ^
        (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
          modularRankChargeFactor m)) ≤ Real.exp (Psm + Pin + Pdec + 1) := by
  intro Pin Pdec
  have hgridlog : 0 ≤ VectorPolynomial.allocatedInactivePointCapLog m D pcap 0 +
      4 * (Pscale + 8) := add_nonneg
    (VectorPolynomial.allocatedInactivePointCapLog_nonneg m hD hpcap (le_refl 0)) (by positivity)
  have hgrid := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hgridlog)
  have hPdec : 0 ≤ Pdec := by dsimp only [Pdec]; positivity
  have hdecay := forecastModularCharge_exp_bound m Dmod Rbad Qpres hRbad hQpres
  have hsum : 1 + ((Rbad * Qpres : ℕ) : ℝ) ^
      (modularRankDecayExponent m (modularForecastRankConstant m Dmod : ℝ) *
        modularRankChargeFactor m) ≤ 2 * Real.exp Pdec := by
    have h1 := Real.one_le_exp_iff.mpr hPdec
    change _ ≤ Real.exp Pdec at hdecay
    linarith
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc
    _ ≤ Real.exp Psm * Real.exp Pin * (2 * Real.exp Pdec) :=
      mul_le_mul (mul_le_mul hHcap hgrid (Real.exp_nonneg _) (Real.exp_nonneg _)) hsum
        (by positivity) (by positivity)
    _ ≤ Real.exp Psm * Real.exp Pin * (Real.exp 1 * Real.exp Pdec) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)) (by positivity)
    _ = _ := by simp only [Real.exp_add]; ring

end Erdos3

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

local instance earlySampleCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem allocatedOriginalSample_modular_forecast_early_norm_le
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
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp)
    {Psm Pbad Ppres : ℝ} (hPscale : 0 ≤ Pscale)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hPres : ((∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hHcap : (allocatedOriginalForecastCap (X := X) B U b S site hδslice : ℝ) + 1 ≤ Real.exp Psm)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
    (outPoint : Out → ZMod N)
    (y : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ))) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U b S site root dirs hpivot hWsp hLsp hBactive lower width sample
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
      (forecastInactiveFixedOutput B U b S selected coeff x)
      (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
      (fun a _ => z a) outPoint : ℂ)‖ ≤ Real.exp (Psm + Pin + Pdec + 1) := by
  intro law coeff density Pin Pdec
  have hactual := allocatedOriginalSample_modular_forecast_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots site root dirs hpivot hWsp hLsp
    hBactive lower width hδslice hwidth hlower hroot x z outPoint y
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

local instance primitiveSampleCapModulusNeZero : NeZero N :=
  ⟨Finset.prod_ne_zero_iff.mpr (fun q _ => pow_ne_zero _ (NeZero.ne q.val))⟩

include hm hPr hDmod hbad

theorem allocatedOriginalSample_modular_forecast_primitive_norm_le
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
    {Zsp : Type*} [Fintype Zsp] [DecidableEq Zsp]
    (site : Empty ↪ Zsp) (root : Zsp → ℤ) (dirs : Matrix Empty Zsp ℤ)
    (hpivot : (selectedSpatialPivot root dirs site).det ≠ 0)
    {Wsp Lsp : ℝ} (hWsp : 0 ≤ Wsp) (hLsp : 0 < Lsp)
    (hBactive : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      4 ≤ Fintype.card (B a.val))
    (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a},
      B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
    {δslice : ℝ} (hδslice : 0 < δslice)
    (hwidth : ∀ a p, δslice ≤ width a p) (hlower : ∀ a p, 0 ≤ lower a p)
    (hroot : ∀ j, |(root j : ℝ)| ≤ 1 + Wsp)
    {Psmooth Pbad Ppres : ℝ} (hPscale : 0 ≤ Pscale)
    (hPbad : 0 ≤ Pbad) (hPpres : 0 ≤ Ppres)
    (hRbad : (Rbad : ℝ) ≤ Real.exp Pbad)
    (hPres : ((∏ q : Pr, q.val ^ epres q.val : ℕ) : ℝ) ≤ Real.exp Ppres)
    (hPsmooth : 1 ≤ Psmooth)
    (hδinv : δslice⁻¹ ≤ Real.exp Psmooth)
    (hX : (Fintype.card X : ℝ) ≤ Psmooth)
    (hZsp : (Fintype.card Zsp : ℝ) ≤ Psmooth)
    (haxes : (Fintype.card (LayerSamplerAxis I n) : ℝ) ≤ Psmooth)
    (hblocks : (∑ a, (Fintype.card (B a) : ℝ)) ≤ Psmooth)
    (hprofile : (probabilityProfileLipschitz : ℝ) ≤ Real.exp Psmooth)
    (x : G → IntegerScalarCubeBox Empty S.value) (z : A → ℤ)
    (outPoint : Out → ZMod N)
    (y : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
      ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis U b S.value a}, Unit) → ℝ))) :
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U b S) (allocatedPrincipalSides_pos B U b S)
    let coeff := allocatedOriginalSampleInactiveCoefficients B selected sample
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U b S site root dirs hpivot hWsp hLsp hBactive lower width sample
    let Psm := forecastOriginalSmoothBudget m Psmooth
    let Pin := D * (allocatedInactivePointCapLog m D pcap 0 + 4 * (Pscale + 8))
    let Pdec := (Pbad + Ppres) * ((Dmod + 2 : ℕ) : ℝ) * modularRankChargeFactor m
    ‖(density y : ℂ) * (rationalInactiveForecast law (fun _ => pRat)
      (forecastInactiveFixedOutput B U b S selected coeff x)
      (fun v t j => integerLongPolynomialOutput poly (fun k => (v k.1 k.2 : ℤ)) N t j)
      N (∏ a, (basisAxisScale (b (selected a).1) (selected a).2 : ℝ))
      (fun a _ => z a) outPoint : ℂ)‖ ≤ Real.exp (Psm + Pin + Pdec + 1) := by
  intro law coeff density Psm Pin Pdec
  have hHcap := (allocatedOriginalForecast_common_budget (X := X)
    B U b S site hPsmooth hδslice hδinv hX hZsp haxes hblocks hprofile).1
  exact allocatedOriginalSample_modular_forecast_early_norm_le
    (B := B) (U := U) (b := b) (S := S) (hR := hR) (hσ := hσ)
    (hm := hm) (Pr := Pr) (Aexp := Aexp) (epres := epres) (hPr := hPr)
    (Dmod := Dmod) (hDmod := hDmod) (noise := noise) (rdeck := rdeck)
    (projection := projection) (spatial := spatial) (kernel := kernel) (block := block)
    (Rbad := Rbad) (hbad := hbad) (base := base) (origin := origin)
    selected hselected hD hPcap hpcap hPcapp hR1 hsmall sample hs
    L hL hprimitiveCap hB hRinv hslots site root dirs hpivot hWsp hLsp
    hBactive lower width hδslice hwidth hlower hroot hPscale hPbad hPpres
    hRbad hPres hHcap x z outPoint y

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastOriginalNativeHaarJointMean
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X : Type*} [Fintype G]
variable {I E : Fin m → Type*}
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

theorem forecastJointNativeResidue_eq_axis [Fintype X]
    [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] (L : ℕ) (hm : 0 < m) {A : Type*}
    (deck : ∀ j, E j → A) (r : X ⊕ AllocatedActiveIntegerAxis U basis L → A) :
    forecastJointNativeResidue (I := I) U basis L deck r =
      fun a => Sum.elim (fun a : Σ j, E j => deck a.1 a.2) r
        (forecastCongruenceJointAxisEquiv (I := I) U basis L hm a) := by
  funext a
  rcases a with ⟨j, x | e | i⟩ <;> rfl

variable [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]

private theorem zmodReduction_valUnit2 {N q : ℕ} [NeZero N] (hq : q ∣ N) (r : ZMod N) :
    (((r.val : ℤ) : ZMod q)) = ZMod.castHom hq (ZMod q) r := by
  rw [Int.cast_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val r]
  rw [map_natCast]

variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Short" => AllocatedShortIntegerAxis U basis S.value
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Domain" => ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit) → ℝ)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω]
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

 theorem forecastNativeJointRawIntegrand
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : τ ≠ 0)
    (v : (Σ j, I j) → ℝ) (ks : Short → ℤ)
    (k : X ⊕ IntAxis → ℤ) (deck : ForecastSingleDeckResidues E N) :
    let u : X → ℤ := fun x => k (.inl x)
    let ka : IntAxis → ℤ := fun a => k (.inr a)
    let z := forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
      (forecastIntegerAxisMerge U basis S.value ks ka) deck
    let y := forecastJointCoordinateJoin U basis S.value v
      (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
        forecastJointGridScale U basis R S.value physicalN τ j)
    let axis := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
    forecastDensityPhysicalChartSource B U basis S density selected sample x
      active Y N gridVolume base physicalN τ u z *
        nativeSingleSiteCoverObservable U W physicalN u N
          (mixedCoveredJetChart U o basis hb bW N z) =
      (density y : ℂ) *
      (rationalInactiveForecast law active
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        Y N gridVolume (fun a _ => ks a)
        (fun a => Sum.elim (fun e : Σ j, E j => deck e.1 () e.2)
          (fun j => (k j : ZMod N)) (axis a)) : ℂ) *
      W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
        (fun x => (base x : ℝ) / physicalN x) τ (fun a _ => ks a)
        (fun a => Sum.elim (zmodPiReduction hq (fun e : Σ j, E j => deck e.1 () e.2))
          (fun j => (k j : ZMod q)) (axis a)) y := by
  dsimp only
  let u : X → ℤ := fun x => k (.inl x)
  let ka : IntAxis → ℤ := fun a => k (.inr a)
  have hk : Sum.elim u ka = k := by funext a; cases a <;> rfl
  have hy : forecastJointCoordinateJoin U basis S.value v
      (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
        forecastJointGridScale U basis R S.value physicalN τ j) =
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastActiveCoordinateJoin U basis S.value v
          (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a)) := by
    rw [← hk, forecastJointGrid_normalized_join]
    rfl
  rw [hy, forecastDensityPhysicalChartSource_normalized_raw_point B U basis S density selected
    sample x active Y N gridVolume base physicalN τ hR (fun a => a.property)]
  rw [W.nativeSingleSiteCoverObservable_normalized_raw_point U basis hb o bW S.value R
    (fun j => (hR j).ne') q hm hperiod hcover base u physicalN hN hτ N
    (dvd_trans hcover hq)]
  have hres (p : ℕ) :
      (fun a => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
          (fun i => ((deck j () i).val : ℤ))) a : ZMod p)) =
      fun a => Sum.elim (fun e : Σ j, E j => (((deck e.1 () e.2).val : ℤ) : ZMod p))
        (fun j => (k j : ZMod p))
        (forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm a) := by
    rw [← forecastJointNativeResidue_integer, forecastJointNativeResidue_eq_axis U basis _ hm]
    funext a
    rcases a with ⟨j, x | e | i⟩ <;> rfl
  rw [hres, forecastJointNativeResidue_eq_axis U basis _ hm]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 2
  funext a
  rcases a with ⟨j, a | e | i⟩
  · rfl
  · change ((deck j () e).val : ZMod q) = ZMod.castHom hq (ZMod q) (deck j () e)
    simpa only [Int.cast_natCast] using zmodReduction_valUnit2 hq (deck j () e)
  · rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Short" => AllocatedShortIntegerAxis U basis S.value
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Domain" => ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit) → ℝ)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω]
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

local notation "raw" => mixedCoveredJetRawReference (I := I) (O := fun _ : Fin m => Unit) (E := E) (n := n) N
local notation "source" => forecastDensityPhysicalChartSource B U basis S density selected sample x active Y N gridVolume base physicalN τ
local notation "chart" => mixedCoveredJetChart (O := fun _ : Fin m => Unit) U o basis hb bW N

private theorem forecastNativeJointSum
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : τ ≠ 0)
    (aux : (Σ j, E j) → ZMod N) (v : (Σ j, I j) → ℝ) :
    (∑' ks : Short → ℤ, ∑' k : X ⊕ IntAxis → ℤ,
      let u := fun x => k (.inl x)
      let z := forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
        (forecastIntegerAxisMerge U basis S.value ks (fun a => k (.inr a)))
        (fun j _ e => aux ⟨j, e⟩)
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)) =
    ∑' grid : Short → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ,
    ∑' k : X ⊕ IntAxis → ℤ,
      let y := forecastJointCoordinateJoin U basis S.value v
        (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
          forecastJointGridScale U basis R S.value physicalN τ j)
      let axis := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
      (density y : ℂ) *
        (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N gridVolume grid (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axis a)) : ℂ) *
        W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
          (fun x => (base x : ℝ) / physicalN x) τ grid
          (fun a => Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)) (axis a)) y
 := by
  let f := fun (grid : Short → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) =>
    ∑' k : X ⊕ IntAxis → ℤ,
      let y := forecastJointCoordinateJoin U basis S.value v
        (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
          forecastJointGridScale U basis R S.value physicalN τ j)
      let axis := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
      (density y : ℂ) *
        (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N gridVolume grid (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axis a)) : ℂ) *
        W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
          (fun x => (base x : ℝ) / physicalN x) τ grid
          (fun a => Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)) (axis a)) y
  calc
    _ = ∑' ks : Short → ℤ, f (fun a _ => ks a) := by
      apply tsum_congr
      intro ks
      apply tsum_congr
      intro k
      exact forecastNativeJointRawIntegrand U basis B S density sample x active Y N gridVolume
        base physicalN τ hb o bW W hR q hq hm hperiod hcover hN hτ v ks k
          (fun j _ e => aux ⟨j, e⟩)
    _ = ∑' grid, f grid := forecastShortGrid_tsum f

theorem forecastNativeRawSum_eq_jointMean
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : 0 < τ) (hV : gridVolume ≠ 0)
    (hf : ∀ u ∈ integerBox physicalN,
      Integrable (fun z => source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)) raw)
    (hzero : ∀ u ∉ integerBox physicalN, ∀ z,
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z) = 0) :
    (∑ u ∈ integerBox physicalN, ∫ z,
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z) ∂raw) =
    ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) *
      ((gridVolume : ℂ) * ((∏ j, forecastJointGridScale U basis R S.value physicalN τ j : ℝ) : ℂ) *
        forecastJointOriginalGridMean U basis S.value hm law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N q hq gridVolume density
          (W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun x => (base x : ℝ) / physicalN x) τ)
          (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
          (forecastJointGridScale U basis R S.value physicalN τ)) := by
  rw [forecastRawSpatialBox_normalized_integral I E N U basis S.value X R hR _ _ hf hzero]
  congr 1
  rw [forecastSingleDeckAverage E N]
  rw [forecastJointOriginalGridMean_mul_normalization U basis S.value hm law active _ Y N q hq
    gridVolume density _ _ _ hV
    (fun j => (forecastJointGridScale_pos U basis hR S.value physicalN hN hτ j).ne')]
  apply Finset.expect_congr rfl
  intro aux haux
  apply integral_congr_ae
  refine ae_of_all _ (fun v => ?_)
  exact forecastNativeJointSum U basis B S density sample x active Y N gridVolume
    base physicalN τ hb o bW W hR q hq hm hperiod hcover hN hτ.ne' aux v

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
local notation "selected" => allocatedShortIntegerSelection U basis S.value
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

local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N
local notation "RawSource" => MixedCoveredJetSource I single Eout n N

variable [DecidableEq X]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))

theorem forecastNativeHaarMean_eq_jointMean
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density)
    (hsupport : ∀ y, 2 < ‖y‖ → density y = 0)
    (hN : ∀ i, 0 < physicalN i) (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : Wtest.modulus ∣ q) (hcover : Wtest.cover ∣ q) (hV : 0 < volume) :
    (forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ) *
      (𝔼 u ∈ integerBox physicalN,
        ∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U Wtest physicalN u N y ∂haar) =
        forecastJointOriginalGridMean U basis S.value hm law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N q hq volume density
          (Wtest.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun x => (base x : ℝ) / physicalN x) τ)
          (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
          (forecastJointGridScale U basis R S.value physicalN τ) := by
  have hbox : @integerBox X inferInstance (Classical.decEq X) physicalN = integerBox physicalN := by
    ext u
    simp only [mem_integerBox]
  have hnorm (y) (hy : density y ≠ 0) : ‖y‖ ≤ 2 :=
    le_of_not_gt (fun h => hy (hsupport y h))
  have hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3 := by
    intro y hy a
    have hc : |y.2 a| ≤ ‖y.2‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.2 a
    exact (hc.trans ((le_max_right ‖y.1‖ ‖y.2‖).trans (hnorm y hy))).trans (by norm_num)
  have hspatial : ∀ y, density y ≠ 0 → ∀ i : X, |y.1 ⟨i, .inl ()⟩| ≤ 2 := by
    intro y hy i
    have hc : |y.1 ⟨i, .inl ()⟩| ≤ ‖y.1‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.1 ⟨i, .inl ()⟩
    exact hc.trans ((le_max_left ‖y.1‖ ‖y.2‖).trans (hnorm y hy))
  have hf (u : X → ℤ) : Integrable (fun z => chartSource u z *
      nativeSingleSiteCoverObservable U Wtest physicalN u N (chart z)) raw :=
    forecastNativeRawSpatialFamily_integrable B U basis S density sample x active Y N volume
      base physicalN τ o hb bW Wtest hR hσ hs hσ1 hactive r hr hr3 hradius
      C hC hchart hbudget hdensity u
  have hzero (u : X → ℤ) (hu : u ∉ integerBox physicalN) (z : RawSource) :
      chartSource u z * nativeSingleSiteCoverObservable U Wtest physicalN u N (chart z) = 0 := by
    unfold forecastDensityPhysicalChartSource forecastDensityPhysicalDeckSource
    rw [translatedForecastDensity_zero_outside_integerBox density hspatial physicalN hN hτ
      hmargin base hbase u _ hu, Complex.ofReal_zero, zero_mul, zero_mul]
  have hhaar := forecastNativeHaarMean_eq_rawSum B U basis S density sample x active Y N volume
    base physicalN τ o Wtest hR hσ hs hσ1 hactive r hr hr3 hradius C hC hchart hbudget
    hb bW ν hdensity
    (forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ)
  have hraw := forecastNativeRawSum_eq_jointMean U basis B S density sample x active Y N volume
    base physicalN τ hb o bW Wtest hR q hq hm hperiod hcover hN hτ hV.ne'
    (fun u _ => hf u) (fun u hu z => hzero u (by simpa only [hbox] using hu) z)
  simpa only [hbox] using hhaar.trans (forecastNativeRawMean_normalization (B := B) (U := U) (basis := basis) (S := S)
    (volume := volume) (physicalN := physicalN) (τ := τ) hR hN hV hτ _ _ hraw)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.AllocatedExternalCandidateOptionJointConclusion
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

structure AllocatedExternalLocalChart (cost : ℝ) where
  path : A.Path
  path_supported : 0 < A.law.weight path
  centerLift : ∀ j, U j
  center_eq : coefficientConstantCenter U center =
    -(QuotientAddGroup.mk' (coefficientIntegerLattice U)
      (constantCoefficientArray U (fun s => centerLift s.1)))
  sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n
  read : AllocatedActualCoefficientIndex G X I E n B → ℤ
  recovered : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm
    centerLift path.1.val path.2.val sample read
  keep : LayerSamplerVariables G I n B → Prop
  fixed : {i // ¬keep i} → ℤ
  fixed_in_box : ∀ i, 0 ≤ fixed i ∧ fixed i < A.sides i.val
  step : ℕ
  step_pos : 0 < step
  slice : ResidueBoxSlice (fun i : {i // keep i} => A.sides i.val) step
  dense : IsDenseCommonStrideBox (fun i : {i // keep i} => A.sides i.val) cost slice.integerPoints

namespace AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

abbrev Variables := {i // C.keep i}

noncomputable def integerChart : X ⊕ (Σ j, J j) → MvPolynomial C.Variables ℤ :=
  allocatedFrozenIntegerFullChart B U b o poly hm C.centerLift C.path.1.val C.path.2.val
    C.sample C.keep C.fixed

noncomputable def chartValues (u : C.Variables → ℤ) : X ⊕ (Σ j, J j) → ℤ :=
  fun i => MvPolynomial.eval u (C.integerChart i)

noncomputable def parameter (u : C.Variables → ℤ) : LayerSamplerVariables G I n B → ℤ :=
  finiteSplitPoint C.keep u C.fixed

theorem parameter_mem (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val)) :
    C.parameter u ∈ integerBox A.sides :=
  allocatedFrozenParameterBox_mem B U b S C.keep C.fixed C.fixed_in_box u hu

noncomputable def physical (u : C.Variables → ℤ) : X → ℤ :=
  jointIntegerPhysicalSite (C.parameter u) (C.path.1.val, C.path.2.val)

noncomputable def site (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val)) : A.Site :=
  ⟨C.parameter u, C.parameter_mem u hu⟩

@[simp] theorem physical_eq_sampler (u : C.Variables → ℤ)
    (hu : u ∈ integerBox (fun i : C.Variables => A.sides i.val)) :
    C.physical u = A.physical C.path (C.site u hu) := rfl

theorem integerChart_support (i) :
    integerSampledRealChart C.integerChart i ∈
      weightedSupportLE (fun _ : C.Variables => 1) (fullTaggedVariableWeight J i) :=
  allocatedFrozenIntegerFullChart_support B U b o poly hm C.centerLift
    C.path.1.val C.path.2.val C.sample C.keep C.fixed i

theorem integerChart_spatial (u : C.Variables → ℤ) :
    integerSampledSpatial C.integerChart u = C.physical u :=
  allocatedFrozenIntegerFullChart_spatial B U b o poly hm C.centerLift
    C.path.1.val C.path.2.val C.sample C.keep C.fixed u

theorem chartValues_spatial (u : C.Variables → ℤ) (x : X) :
    C.chartValues u (Sum.inl x) = C.physical u x :=
  congrFun (C.integerChart_spatial u) x

theorem slice_parameter_mem (u : C.Variables → ℤ) (hu : u ∈ C.slice.integerPoints) :
    C.parameter u ∈ integerBox A.sides :=
  C.parameter_mem u (C.slice.integerPoints_subset_integerBox hu)

theorem slice_index (j : ∀ i, Fin (C.slice.length i)) :
    commonStrideIndex (fun i => (C.slice.start i : ℤ)) C.step (C.slice.integerPoint j) =
      fun i => ((j i).val : ℤ) :=
  C.slice.commonStrideIndex_integerPoint C.step_pos j

theorem path_support :
    columnResiduePattern stride C.path.2.val ∈ cells ∧
    0 < allocatedCenteredJointDensity B U b hb o hR hσ S poly hm center C.path.1.val C.path.2.val :=
  A.law_support C.path C.path_supported

end AllocatedExternalLocalChart

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (Fmark : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))

structure AllocatedExternalLocalCandidate where
  orbit : D.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1)
  mark_on_slice : ∀ u ∈ C.slice.integerPoints,
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fun _ : C.Variables => 1) u orbit) =
    Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J) (C.chartValues u) marked

namespace AllocatedExternalLocalCandidate

variable {C D Fmark φ marked}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)

noncomputable def value (u : C.Variables → ℤ) : D.Space :=
  QuotientGroup.mk (D.filtration.realification.polynomialOrbitEval
    (fun _ : C.Variables => 1) u candidate.orbit)

noncomputable def score (observable : (X → ℤ) → D.Space → ℂ)
    (weight : (X → ℤ) → ℂ) : ℝ :=
  (𝔼 u ∈ C.slice.integerPoints, weight (C.physical u) *
    observable (C.physical u) (candidate.value u)).re

theorem mark_integerPoint (j : ∀ i, Fin (C.slice.length i)) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fun _ : C.Variables => 1)
        (C.slice.integerPoint j) candidate.orbit) =
    Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
      (C.chartValues (C.slice.integerPoint j)) marked := by
  apply candidate.mark_on_slice
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

namespace Erdos3.ResidueBoxSlice

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → ℕ} {q : ℕ}

theorem length_gt_of_dense_exp_side (Q : ResidueBoxSlice N q)
    (hq : 0 < q) {densityCost : ℝ}
    (hdense : IsDenseCommonStrideBox N densityCost Q.integerPoints)
    (degree : ℕ) (i : I)
    (hside : Real.exp densityCost * ((degree + 1 : ℕ) : ℝ) ≤ (N i : ℝ)) :
    degree < Q.length i := by
  have hlength := Q.length_lower_of_dense hq hdense i
  have h := mul_le_mul_of_nonneg_left hside (Real.exp_nonneg (-densityCost))
  have hexp : Real.exp (-densityCost) * Real.exp densityCost = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc, hexp, one_mul] at h
  have hnat : degree + 1 ≤ Q.length i := by exact_mod_cast h.trans hlength
  omega

end Erdos3.ResidueBoxSlice

namespace Erdos3.VectorPolynomial
open Module Submodule BooleanCubeKernel NilpotentLieFiltration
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

variable {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

theorem slice_length_gt_of_dense_side
    {densityCost : ℝ}
    (hdense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      densityCost C.slice.integerPoints)
    (degree : ℕ)
    (hside : ∀ i : C.Variables,
      Real.exp densityCost * ((degree + 1 : ℕ) : ℝ) ≤ (A.sides i.val : ℝ))
    (i : C.Variables) : degree < C.slice.length i :=
  C.slice.length_gt_of_dense_exp_side C.step_pos hdense degree i (hside i)

theorem slice_length_gt_of_dense_cutoff
    {densityCost cutoff : ℝ}
    (hdense : IsDenseCommonStrideBox (fun i : C.Variables => A.sides i.val)
      densityCost C.slice.integerPoints)
    (degree : ℕ)
    (hcutoff : Real.exp densityCost * ((degree + 1 : ℕ) : ℝ) ≤ cutoff)
    (hside : ∀ i, C.keep i → cutoff ≤ layerSamplerBox B U b S i)
    (i : C.Variables) : degree < C.slice.length i := by
  apply C.slice_length_gt_of_dense_side hdense degree _ i
  intro a
  exact (hcutoff.trans (hside a.val a.property)).trans_eq
    (allocatedParameterBox_side_eq B U b S a.val)

end AllocatedExternalLocalChart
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
    (A : AllocatedExternalCandidateSampler B U b S hb o hR hσ N poly hm τ ξ stride cells center)

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L]
    [LieRing M] [LieAlgebra ℚ M] {r d t : ℕ}
    (D : RationalFilteredNilmanifold L r d) (Fmark : NilpotentLieFiltration M t)
    (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ)

structure AllocatedExternalCandidateProblem (cost massThreshold scoreThreshold : ℝ) where
  productive : Finset A.Path
  mass : massThreshold ≤ A.law.mass productive
  chart : ∀ _z : productive, AllocatedExternalLocalChart (E := E) A cost
  chart_path : ∀ z, (chart z).path = z.val
  centerLift : ∀ j, U j
  chart_centerLift : ∀ z, (chart z).centerLift = centerLift
  frozen_side : ∀ z (i : {i // ¬(chart z).keep i}), (A.sides i.val : ℝ) ≤ Real.exp cost
  candidate : ∀ z, AllocatedExternalLocalCandidate (chart z) D Fmark φ marked
  score : ∀ z, scoreThreshold ≤ (candidate z).score observable weight

namespace AllocatedExternalCandidateProblem
variable {A D Fmark φ marked observable weight cost massThreshold scoreThreshold}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)

noncomputable def ambientScore
    (ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ)) : ℝ :=
  (𝔼 u ∈ points, weight ((P.chart z).physical u) *
    observable ((P.chart z).physical u) (QuotientGroup.mk
      (D.filtration.realification.polynomialOrbitEval (fullTaggedVariableWeight J)
        ((P.chart z).chartValues u) ambient))).re

structure Conclusion (outputCost outputMass outputScore : ℝ) where
  ambient : D.filtration.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)
  marked : map (realLieHomToRat (realificationLieHom φ)).toLinearMap ambient.log = marked.log
  retained : Finset A.Path
  subset : retained ⊆ P.productive
  mass : outputMass ≤ A.law.mass retained
  step : ∀ _z : retained, ℕ
  step_pos : ∀ z, 0 < step z
  slice : ∀ z : retained, ResidueBoxSlice
    (fun i : (P.chart ⟨z.val, subset z.property⟩).Variables => A.sides i.val) (step z)
  dense : ∀ z, IsDenseCommonStrideBox
    (fun i : (P.chart ⟨z.val, subset z.property⟩).Variables => A.sides i.val)
      outputCost (slice z).integerPoints
  inside : ∀ z, (slice z).integerPoints ⊆
    (P.chart ⟨z.val, subset z.property⟩).slice.integerPoints
  score : ∀ z, outputScore ≤ P.ambientScore ambient
    ⟨z.val, subset z.property⟩ (slice z).integerPoints

end AllocatedExternalCandidateProblem

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

attribute [local irreducible] realChartSubstitute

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
    {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} (D : RationalFilteredNilmanifold L s d)
    (Fmark : NilpotentLieFiltration M t) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))

theorem allocatedExternalLocal_mark_of_formal
    (orbit : D.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))
    (hmark : map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) orbit.log =
      realChartSubstitute (integerSampledRealChart C.integerChart) marked.log)
    (u : C.Variables → ℤ) :
    realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
      (hM := Fmark.lowerCentralSeries_eq_bot) φ
      (D.filtration.realification.polynomialOrbitEval (fun _ : C.Variables => 1) u orbit) =
    Fmark.realification.polynomialOrbitEval (fullTaggedVariableWeight J) (C.chartValues u) marked := by
  rw [← D.filtration.realification.polynomialOrbitRealEval_integer _ orbit u,
    ← Fmark.realification.polynomialOrbitRealEval_integer _ marked (C.chartValues u)]
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom φ (eval₂ (fun i => (u i : ℝ)) orbit.log) =
    eval₂ (fun i => (C.chartValues u i : ℝ)) marked.log
  have heval := congrArg (eval₂ (fun i => (u i : ℝ))) hmark
  refine (eval₂_map (realificationLieHom φ).toLinearMap
    (fun i => (u i : ℝ)) orbit.log).symm.trans (heval.trans ?_)
  refine (eval₂_realChartSubstitute (integerSampledRealChart C.integerChart)
    (fun i => (u i : ℝ)) marked.log).trans ?_
  apply congrArg (fun z => eval₂ z marked.log)
  funext i
  exact integerSampledRealChart_eval C.integerChart u i

def AllocatedExternalLocalCandidate.ofFormalMark
    (orbit : D.filtration.realification.PolynomialOrbit (fun _ : C.Variables => 1))
    (hmark : map ((realificationLieHom φ).toLinearMap.restrictScalars ℚ) orbit.log =
      realChartSubstitute (integerSampledRealChart C.integerChart) marked.log) :
    AllocatedExternalLocalCandidate C D Fmark φ marked where
  orbit := orbit
  mark_on_slice u _ := allocatedExternalLocal_mark_of_formal C D Fmark φ marked orbit hmark u

end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.NilpotentLieFiltration

open VectorPolynomial

theorem polynomialOrbitIntegerChart_eval
    {σ τ L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (w : σ → ℕ) (v : τ → ℕ)
    (β : σ → MvPolynomial τ ℤ)
    (hβ : ∀ i, integerSampledRealChart β i ∈ weightedSupportLE v (w i))
    (g : F.realification.PolynomialOrbit w) (x : τ → ℤ) :
    F.realification.polynomialOrbitEval v x
      (F.polynomialOrbitRealChart w v (integerSampledRealChart β) hβ g) =
    F.realification.polynomialOrbitEval w (fun i => MvPolynomial.eval x (β i)) g := by
  rw [← F.realification.polynomialOrbitRealEval_integer,
    F.polynomialOrbitRealChart_realEval]
  simp only [integerSampledRealChart_eval]
  rw [F.realification.polynomialOrbitRealEval_integer]

end Erdos3.NilpotentLieFiltration

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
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

variable {A} {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)
    {Pivot : Type v} [Fintype Pivot]
    {L M : Type u} {P : Pivot → Type u}
    [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    [∀ j, LieRing (P j)] [∀ j, LieAlgebra ℚ (P j)]
    {s d : ℕ} {dp : Pivot → ℕ} (D : RationalFilteredNilmanifold L s d)
    (Fmark : NilpotentLieFiltration M s) (φ : L →ₗ⁅ℚ⁆ M)
    (marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J))

namespace AllocatedExternalLocalCandidate

variable {C D Fmark φ marked}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (partners : ∀ j, RationalFilteredNilmanifold (P j) s (dp j))
    (Q : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

noncomputable def optionJointLocalOrbits : ∀ i : Option Pivot,
    (optionFactors D partners i).filtration.realification.PolynomialOrbit
      (fun _ : C.Variables => 1)
  | none => candidate.orbit
  | some j => (partners j).filtration.polynomialOrbitRealChart
      (fullTaggedVariableWeight J) (fun _ : C.Variables => 1)
      (integerSampledRealChart C.integerChart) C.integerChart_support (Q j)

omit [Fintype Pivot] in
@[simp] theorem optionJointLocalOrbits_none :
    candidate.optionJointLocalOrbits partners Q none = candidate.orbit := rfl

omit [Fintype Pivot] in
@[simp] theorem optionJointLocalOrbits_some (j : Pivot) :
    candidate.optionJointLocalOrbits partners Q (some j) =
      (partners j).filtration.polynomialOrbitRealChart
        (fullTaggedVariableWeight J) (fun _ : C.Variables => 1)
        (integerSampledRealChart C.integerChart) C.integerChart_support (Q j) := rfl

noncomputable def optionJointMarkedOrbits : ∀ i : Option Pivot,
    (optionFiltrations Fmark (fun j => (partners j).filtration) i).realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J)
  | none => marked
  | some j => Q j

noncomputable def optionJoint :
    AllocatedExternalLocalCandidate C (optionProduct D partners)
      (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => (partners j).filtration)))
      (optionMarkedLieMap (L := P) φ)
      (piRealOrbit (optionFiltrations Fmark (fun j => (partners j).filtration))
        (optionJointMarkedOrbits (marked := marked) (partners := partners) Q)) where
  orbit := piRealOrbit (fun i => (optionFactors D partners i).filtration)
    (candidate.optionJointLocalOrbits partners Q)
  mark_on_slice := by
    intro x hx
    apply (realBCHPiEquiv
      (optionFiltrations Fmark (fun j => (partners j).filtration))).injective
    funext i
    cases i with
    | none =>
      rw [realBCHPiEquiv_optionMarkedLieMap_none D.filtration Fmark
        (fun j => (partners j).filtration) φ]
      exact (congrArg
        (realificationMap (hnil := D.filtration.lowerCentralSeries_eq_bot)
          (hM := Fmark.lowerCentralSeries_eq_bot) φ)
        (piRealOrbit_eval (fun i => (optionFactors D partners i).filtration)
          (candidate.optionJointLocalOrbits partners Q) x none)).trans
        ((candidate.mark_on_slice x hx).trans
          (piRealOrbit_eval (optionFiltrations Fmark (fun j => (partners j).filtration))
            (optionJointMarkedOrbits (marked := marked) (partners := partners) Q)
            (C.chartValues x) none).symm)
    | some j =>
      rw [realBCHPiEquiv_optionMarkedLieMap_some D.filtration Fmark
        (fun j => (partners j).filtration) φ]
      exact (piRealOrbit_eval (fun i => (optionFactors D partners i).filtration)
        (candidate.optionJointLocalOrbits partners Q) x (some j)).trans
        (((partners j).filtration.polynomialOrbitIntegerChart_eval
          (fullTaggedVariableWeight J) (fun _ : C.Variables => 1)
          C.integerChart C.integerChart_support (Q j) x).trans
          (piRealOrbit_eval (optionFiltrations Fmark (fun j => (partners j).filtration))
            (optionJointMarkedOrbits (marked := marked) (partners := partners) Q)
            (C.chartValues x) (some j)).symm)

@[simp] theorem optionJoint_orbit :
    (candidate.optionJoint partners Q).orbit =
      piRealOrbit (fun i => (optionFactors D partners i).filtration)
        (candidate.optionJointLocalOrbits partners Q) := rfl

@[simp] theorem optionJoint_value_projection (x : C.Variables → ℤ) :
    optionOriginalSpaceProjection D partners ((candidate.optionJoint partners Q).value x) =
      candidate.value x :=
  optionOriginalSpaceProjection_piRealOrbit D partners
    (candidate.optionJointLocalOrbits partners Q) x

@[simp] theorem optionJoint_score (observable : (X → ℤ) → D.Space → ℂ)
    (weight : (X → ℤ) → ℂ) :
    (candidate.optionJoint partners Q).score
      (optionOriginalObservable D partners observable) weight =
      candidate.score observable weight := by
  unfold score
  simp only [optionOriginalObservable_apply, optionJoint_value_projection]

end AllocatedExternalLocalCandidate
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

namespace AllocatedExternalLocalCandidate

variable {cost : ℝ} {C : AllocatedExternalLocalChart (E := E) A cost}
    {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d t : ℕ} {D : RationalFilteredNilmanifold L s d}
    {Fmark : NilpotentLieFiltration M t} {φ : L →ₗ⁅ℚ⁆ M}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    (candidate : AllocatedExternalLocalCandidate C D Fmark φ marked)
    (Fnew : NilpotentLieFiltration M t) (hFnew : Fnew = Fmark)

noncomputable def changeTargetFiltration :
    AllocatedExternalLocalCandidate C D Fnew φ
      (Fmark.realPolynomialOrbitChangeFiltration Fnew hFnew
        (fullTaggedVariableWeight (X := X) J) marked) where
  orbit := candidate.orbit
  mark_on_slice u hu := by
    rw [Fmark.realPolynomialOrbitChangeFiltration_eval Fnew hFnew]
    exact candidate.mark_on_slice u hu

@[simp] theorem changeTargetFiltration_orbit :
    (candidate.changeTargetFiltration Fnew hFnew).orbit = candidate.orbit := rfl

@[simp] theorem changeTargetFiltration_value (u : C.Variables → ℤ) :
    (candidate.changeTargetFiltration Fnew hFnew).value u = candidate.value u := rfl

@[simp] theorem changeTargetFiltration_score
    (observable : (X → ℤ) → D.Space → ℂ) (weight : (X → ℤ) → ℂ) :
    (candidate.changeTargetFiltration Fnew hFnew).score observable weight =
      candidate.score observable weight := rfl

end AllocatedExternalLocalCandidate
end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

noncomputable section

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

namespace AllocatedExternalCandidateProblem

variable {Pivot : Type v} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    {s d : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold LG s d}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (partners : ∀ j, RationalFilteredNilmanifold (MG j) s (dp j))
    (Q : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

def optionJoint :
    AllocatedExternalCandidateProblem (E := E) A (optionProduct D partners)
      (NilpotentLieFiltration.pi (optionFiltrations Fmark (fun j => (partners j).filtration)))
      (optionMarkedLieMap (L := MG) φ)
      (piRealOrbit (optionFiltrations Fmark (fun j => (partners j).filtration))
        (AllocatedExternalLocalCandidate.optionJointMarkedOrbits
          (marked := marked) (partners := partners) Q))
      (optionOriginalObservable D partners observable) weight cost massThreshold scoreThreshold where
  productive := P.productive
  mass := P.mass
  chart := P.chart
  chart_path := P.chart_path
  centerLift := P.centerLift
  chart_centerLift := P.chart_centerLift
  frozen_side := P.frozen_side
  candidate z := (P.candidate z).optionJoint partners Q
  score z := by
    rw [AllocatedExternalLocalCandidate.optionJoint_score]
    exact P.score z

@[simp] theorem optionJoint_productive : (P.optionJoint partners Q).productive = P.productive := rfl

@[simp] theorem optionJoint_chart (z : P.productive) :
    (P.optionJoint partners Q).chart z = P.chart z := rfl

@[simp] theorem optionJoint_candidate_orbit (z : P.productive) :
    ((P.optionJoint partners Q).candidate z).orbit =
      piRealOrbit (fun i => (optionFactors D partners i).filtration)
        ((P.candidate z).optionJointLocalOrbits partners Q) := rfl

def onPaths (paths : Finset A.Path) (hsub : paths ⊆ P.productive)
    {newMass : ℝ} (hmass : newMass ≤ A.law.mass paths) :
    AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost newMass scoreThreshold where
  productive := paths
  mass := hmass
  chart z := P.chart ⟨z.val, hsub z.property⟩
  chart_path z := P.chart_path ⟨z.val, hsub z.property⟩
  centerLift := P.centerLift
  chart_centerLift z := P.chart_centerLift ⟨z.val, hsub z.property⟩
  frozen_side z := P.frozen_side ⟨z.val, hsub z.property⟩
  candidate z := P.candidate ⟨z.val, hsub z.property⟩
  score z := P.score ⟨z.val, hsub z.property⟩

@[simp] theorem onPaths_productive (paths : Finset A.Path) (hsub : paths ⊆ P.productive)
    {newMass : ℝ} (hmass : newMass ≤ A.law.mass paths) :
    (P.onPaths paths hsub hmass).productive = paths := rfl

def conclusion_of_onPaths (paths : Finset A.Path) (hsub : paths ⊆ P.productive)
    {newMass : ℝ} (hmass : newMass ≤ A.law.mass paths)
    {outCost outMass outScore : ℝ}
    (result : (P.onPaths paths hsub hmass).Conclusion outCost outMass outScore) :
    P.Conclusion outCost outMass outScore where
  ambient := result.ambient
  marked := result.marked
  retained := result.retained
  subset := fun _ ha => hsub (result.subset ha)
  mass := result.mass
  step := result.step
  step_pos := result.step_pos
  slice := result.slice
  dense := result.dense
  inside := result.inside
  score := result.score

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

section

universe u v

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open RationalFilteredNilmanifold
open scoped BigOperators Classical TensorProduct

noncomputable section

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

namespace AllocatedExternalCandidateProblem

variable {Pivot : Type v} [Fintype Pivot]
    {LG LM : Type u} {MG : Pivot → Type u}
    [LieRing LG] [LieAlgebra ℚ LG] [LieRing LM] [LieAlgebra ℚ LM]
    [∀ j, LieRing (MG j)] [∀ j, LieAlgebra ℚ (MG j)]
    {s d : ℕ} {dp : Pivot → ℕ} {D : RationalFilteredNilmanifold LG s d}
    {Fmark : NilpotentLieFiltration LM s} {φ : LG →ₗ⁅ℚ⁆ LM}
    {marked : Fmark.realification.PolynomialOrbit (fullTaggedVariableWeight (X := X) J)}
    {observable : (X → ℤ) → D.Space → ℂ} {weight : (X → ℤ) → ℂ}
    {cost massThreshold scoreThreshold : ℝ}
    (P : AllocatedExternalCandidateProblem (E := E) A D Fmark φ marked observable weight
      cost massThreshold scoreThreshold)
    (partners : ∀ j, RationalFilteredNilmanifold (MG j) s (dp j))
    (Q : ∀ j, (partners j).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))

@[simp] theorem optionJoint_ambientScore
    (ambient : (optionProduct D partners).filtration.realification.PolynomialOrbit
      (fullTaggedVariableWeight (X := X) J))
    (z : P.productive) (points : Finset ((P.chart z).Variables → ℤ)) :
    (P.optionJoint partners Q).ambientScore ambient z points =
      P.ambientScore (optionOriginalOrbit D partners ambient) z points := by
  unfold ambientScore
  exact congrArg Complex.re (optionOriginalOrbit_score D partners ambient observable
    points (P.chart z).physical (P.chart z).chartValues (fun u => weight ((P.chart z).physical u)))

def conclusion_of_optionJoint {outputCost outputMass outputScore : ℝ}
    (result : (P.optionJoint partners Q).Conclusion outputCost outputMass outputScore) :
    P.Conclusion outputCost outputMass outputScore where
  ambient := optionOriginalOrbit D partners result.ambient
  marked := optionOriginalOrbit_mark_log D partners Fmark φ result.ambient
    (AllocatedExternalLocalCandidate.optionJointMarkedOrbits
      (marked := marked) (partners := partners) Q) result.marked
  retained := result.retained
  subset := result.subset
  mass := result.mass
  step := result.step
  step_pos := result.step_pos
  slice := result.slice
  dense := result.dense
  inside := result.inside
  score z := (result.score z).trans_eq
    (P.optionJoint_ambientScore partners Q result.ambient _ _)

@[simp] theorem conclusion_of_optionJoint_ambient {outputCost outputMass outputScore : ℝ}
    (result : (P.optionJoint partners Q).Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_optionJoint partners Q result).ambient =
      optionOriginalOrbit D partners result.ambient := rfl

@[simp] theorem conclusion_of_optionJoint_retained {outputCost outputMass outputScore : ℝ}
    (result : (P.optionJoint partners Q).Conclusion outputCost outputMass outputScore) :
    (P.conclusion_of_optionJoint partners Q result).retained = result.retained := rfl

@[simp] theorem conclusion_of_optionJoint_step {outputCost outputMass outputScore : ℝ}
    (result : (P.optionJoint partners Q).Conclusion outputCost outputMass outputScore)
    (z : result.retained) :
    (P.conclusion_of_optionJoint partners Q result).step z = result.step z := rfl

@[simp] theorem conclusion_of_optionJoint_slice {outputCost outputMass outputScore : ℝ}
    (result : (P.optionJoint partners Q).Conclusion outputCost outputMass outputScore)
    (z : result.retained) :
    (P.conclusion_of_optionJoint partners Q result).slice z = result.slice z := rfl

end AllocatedExternalCandidateProblem

end

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawNativeRawJointMean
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

noncomputable def forecastLawDensityPhysicalDeckSource (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ) : ℂ := by
  exact (density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
    forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
  (rationalInactiveForecast law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N volume (fun a _ => (w (selected a).1).2 (selected a).2)
    (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N)) : ℂ)

local notation "deckSource" => forecastLawDensityPhysicalDeckSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

noncomputable def forecastLawDensityPhysicalChartSource (u : X → ℤ)
    (z : MixedCoveredJetSource I single Eout n N) : ℂ :=
  deckSource u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ))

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

noncomputable def forecastLawDensityPhysicalTarget
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) : ℂ :=
  restrictedComplexChartDensity chart region 1 (chartSource u)
    (physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)))

local notation "target" => forecastLawDensityPhysicalTarget B U basis S law density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastLawDensityPhysicalTarget_integer_deck
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hdeck : ∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
      (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j)
    (hquarter : ∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
      (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) :
    target poly hpoly u = deckSource u w deck := by
  let z : MixedCoveredJetSource I single Eout n N :=
    (fun j => (fun i _ => (w j).1 i, fun i _ => (w j).2 i),
      fun j _ => integerResidueMap (Eout j) N (deck j))
  have hz : z ∈ region := by
    intro j _ t _
    exact ⟨hquarter j, Set.mem_univ _⟩
  have hchart : chart z = physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)) := by
    funext j t
    cases t
    rw [physicalSingleSiteValue_eq_mk]
    exact (normalizedCoveredChart_of_integer_deck (euclideanSubspace (U j))
      (bW j) (basis j) (hb j) N _ (orthonormalMixedChart (o j) (w j))
      (deck j) (hdeck j)).symm
  unfold forecastLawDensityPhysicalTarget
  rw [← hchart, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o basis hb bW N _
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
    Complex.ofReal_one, one_mul]
  have houtput : (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (fun i => (((deck j i : ZMod N).val : ℕ) : ℤ)))
        output : ZMod N)) =
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N)) := by
    funext output
    rcases output with ⟨j, a | a | a⟩
    · rfl
    · simpa only [forecastCongruenceOutput, Sum.elim_inr, Int.cast_natCast]
        using ZMod.natCast_zmod_val (deck j a : ZMod N)
    · rfl
  change deckSource u w (fun j i => ((deck j i : ZMod N).val : ℤ)) = _
  unfold forecastLawDensityPhysicalDeckSource
  rw [houtput]

theorem forecastLawDensityPhysicalDeckSource_cutoff
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (u : X → ℤ) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hnonzero : deckSource u w deck ≠ 0) :
    normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
      (allocatedFullMixedSiteValue (R := R) U basis w) = 1 := by
  unfold forecastLawDensityPhysicalDeckSource at hnonzero
  have hparts := mul_ne_zero_iff.mp hnonzero
  have hd : density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w)) ≠ 0 := by
    exact_mod_cast hparts.1
  apply forecastOriginalSource_cutoff_eq_one B U basis S hR hσ selected
    (allocatedOriginalSampleInactiveCoefficients B selected sample)
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs)
    hσ1 x law active Y N volume _ w hexhaustive r hr hradius
  · intro a ha
    exact ((hactive _ hd) ⟨⟨a, ha⟩, ()⟩).trans hr3
  · exact_mod_cast hparts.2

theorem forecastLawDensityPhysicalTarget_cutoff
    (hR : ∀ j, 0 < R j) (r : ℝ≥0) (hr : 0 < r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hsource : ∀ u w deck, deckSource u w deck ≠ 0 →
      normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
        (allocatedFullMixedSiteValue (R := R) U basis w) = 1)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (hnonzero : target poly hpoly u ≠ 0) :
    allocatedBufferedTorusCutoff (R := R) U basis o r hr
      (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 1 := by
  have hinj := mixedCoveredJetChart_injOn U o basis hb bW N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  have hmem : physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)) ∈ chart '' region := by
    by_contra hn
    exact hnonzero (restrictedComplexChartDensity_zero chart region 1 (chartSource u) hn)
  obtain ⟨z, hz, hvalue⟩ := hmem
  have hznonzero : chartSource u z ≠ 0 := by
    intro hzero
    apply hnonzero
    unfold forecastLawDensityPhysicalTarget
    rw [← hvalue, restrictedComplexChartDensity_apply chart region 1 (chartSource u) hinj hz,
      hzero, mul_zero]
  have hc := hsource u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ)) hznonzero
  have hcut := forecastBufferedPhysicalChartCutoff_eq_one U basis o r hr
    hR C hC hchart hbudget hb bW N z hz hc
  rw [hvalue, physicalSingleSiteValue_ambient] at hcut
  exact hcut

theorem forecastLawDensityPhysicalTarget_cutoff_of_active_support
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (hnonzero : target poly hpoly u ≠ 0) :
    allocatedBufferedTorusCutoff (R := R) U basis o r hr
      (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 1 := by
  apply forecastLawDensityPhysicalTarget_cutoff B U basis S law density selected sample x
    active Y N volume base physicalN τ o hb bW hR r hr C hC hchart hbudget
    (fun u w deck => forecastLawDensityPhysicalDeckSource_cutoff B U basis S law density selected sample x
      active Y N volume base physicalN τ hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius u w deck)
    poly hpoly u hnonzero

end Erdos3.VectorPolynomial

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
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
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

private theorem forecast_density_physical_atom_reassociate (d c f h : ℂ) :
    d * c * f / h = (c * (d / h)) * f := by ring

theorem forecastLawDensityPhysicalApproximation
    {Term Site : Type*} [Fintype Term]
    (χ : Term → AddChar (Out → ZMod N) ℂ)
    (e : Term → A → ScalarSiteExpansion Site) (k : ∀ t a, (e t a).Term) (site : Site)
    (coefficient : Term → ℂ) (cap : ℝ≥0) {ε : ℝ}
    (herror : ∀ (z : A → ℤ) (out : Out → ZMod N)
        (y : ((Spatial → ℝ) × (Active → ℝ))),
      ‖(density y : ℂ) * (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N volume (fun a _ => z a) out : ℂ) -
        ∑ t, coefficient t * ((star (χ t out) * ((density y : ℂ) /
          (((cap : ℝ) + 1 : ℝ) : ℂ))) *
          siteFamilyFactor (e t) (k t) site
            (fun a => (z a : ZMod ((e t a).period (k t a))))
            (fun a => (z a : ℝ) / basisAxisScale (basis (selected a).1) (selected a).2))‖ ≤ ε)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hdeck : ∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
      (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j)
    (hquarter : ∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
      (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) :
    ‖forecastLawDensityPhysicalTarget B U basis S law density selected sample x active Y N volume
        base physicalN τ o hb bW poly hpoly u -
      ∑ t, coefficient t * forecastDensityNormalizedAtom B U basis S density cap selected
        (χ t) (e t) (k t) site base physicalN τ u deck w‖ ≤ ε := by
  rw [forecastLawDensityPhysicalTarget_integer_deck B U basis S law density selected sample x active Y
    N volume base physicalN τ o hb bW poly hpoly u w deck hdeck hquarter]
  have h := herror (fun a => (w (selected a).1).2 (selected a).2)
    (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N))
    ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w))
  simpa only [forecastLawDensityPhysicalDeckSource, forecastDensityNormalizedAtom,
    forecast_density_physical_atom_reassociate] using h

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

theorem forecastLawDensityPhysicalChartSource_normalized_raw_point
    (hR : ∀ j, 0 < R j)
    (hselected : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (u : X → ℤ) (v : (Σ j, I j) → ℝ)
    (ks : AllocatedShortIntegerAxis U basis S.value → ℤ)
    (ka : AllocatedActiveIntegerAxis U basis S.value → ℤ)
    (deck : ForecastSingleDeckResidues Eout N) :
    forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
      active Y N volume base physicalN τ u
      (forecastSingleMixedRawPoint I Eout n N (fun a => R a.1 * v a)
        (forecastIntegerAxisMerge U basis S.value ks ka) deck) =
    (density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastActiveCoordinateJoin U basis S.value v
        (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a)) : ℂ) *
    (rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => ks ⟨selected a, hselected a⟩)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
          (fun i => ((deck j () i).val : ℤ))) output : ZMod N)) : ℂ) := by
  let w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun j => (fun i => R j * v ⟨j, i⟩,
      fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
  have hactive : forecastNormalizedActiveCoordinates short
      (allocatedFullMixedSiteValue (R := R) U basis w) =
      forecastActiveCoordinateJoin U basis S.value v
        (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a) := by
    rw [forecastActiveCoordinateJoin_mixed]
    congr 1
    · funext a
      change R a.1 * v a / R a.1 = v a
      exact mul_div_cancel_left₀ (v a) (hR a.1).ne'
    · funext a
      change ((forecastIntegerAxisMerge U basis S.value ks ka a.val : ℤ) : ℝ) / _ = _
      rw [forecastIntegerAxisMerge_active]
  have hgrid : (fun a (_ : (Finset.univ : Finset (Finset Empty))) =>
      forecastIntegerAxisMerge U basis S.value ks ka (selected a)) =
      (fun a (_ : (Finset.univ : Finset (Finset Empty))) => ks ⟨selected a, hselected a⟩) := by
    funext a t
    exact forecastIntegerAxisMerge_short U basis S.value ks ka ⟨selected a, hselected a⟩
  change (density (_, forecastNormalizedActiveCoordinates short
    (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) * _ = _
  rw [hactive]
  congr 2
  congr 1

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

theorem forecastLawDensityPhysicalChartSource_measurable
    (hdensity : Measurable density) (u : X → ℤ) :
    Measurable (forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
      active Y N volume base physicalN τ u) := by
  let source := MixedCoveredJetSource I single Eout n N
  let w : source → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun z j => mixedArrayRegroup _ _ _ (z.1 j) ()
  have hw : Measurable w := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply ()).comp
      ((mixedArrayRegroup _ _ _).measurable.comp
        ((measurable_pi_apply j).comp measurable_fst))
  have hcoord : Measurable (fun z : source =>
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis (w z))) :=
    (forecastNormalizedActiveCoordinates_lipschitz short).continuous.measurable.comp
      ((allocatedFullMixedSiteValue_continuous (I := I) (R := R) U basis).measurable.comp hw)
  have hreal : Measurable (fun z : source => density
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastNormalizedActiveCoordinates short
          (allocatedFullMixedSiteValue (R := R) U basis (w z)))) :=
    hdensity.comp (measurable_const.prodMk hcoord)
  let integerData : source → (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) :=
    fun z => (fun j i => (z.1 j).2 i (), fun j i => ((z.2 j () i).val : ℤ))
  have hdata : Measurable integerData := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply ()).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))
    · exact (measurable_of_finite
        (fun v : ∀ j, Unit → Eout j → ZMod N => fun j i => ((v j () i).val : ℤ))).comp
        measurable_snd
  let rational : (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) → ℝ :=
    fun v => rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => v.1 (selected a).1 (selected a).2)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (v.1 j) (v.2 j)) output : ZMod N))
  have hrational : Measurable rational := measurable_of_countable rational
  exact hreal.complex_ofReal.mul ((hrational.comp hdata).complex_ofReal)

theorem forecastLawDensityPhysicalChartSource_continuous
    (hdensity : Continuous density) (u : X → ℤ) :
    Continuous (forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
      active Y N volume base physicalN τ u) := by
  let source := MixedCoveredJetSource I single Eout n N
  let w : source → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun z j => mixedArrayRegroup _ _ _ (z.1 j) ()
  have hw : Continuous w := by
    change Continuous (fun z : source => fun j =>
      ((fun i => (z.1 j).1 i ()), (fun i => (z.1 j).2 i ())))
    dsimp only [source]
    fun_prop
  have hcoord : Continuous (fun z : source =>
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis (w z))) :=
    (forecastNormalizedActiveCoordinates_lipschitz short).continuous.comp
      ((allocatedFullMixedSiteValue_continuous (I := I) (R := R) U basis).comp hw)
  have hreal : Continuous (fun z : source => density
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastNormalizedActiveCoordinates short
          (allocatedFullMixedSiteValue (R := R) U basis (w z)))) :=
    hdensity.comp (continuous_const.prodMk hcoord)
  let integerData : source → (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) :=
    fun z => (fun j i => (z.1 j).2 i (), fun j i => ((z.2 j () i).val : ℤ))
  have hdata : Continuous integerData := by
    apply Continuous.prodMk
    · change Continuous (fun z : source => fun j i => (z.1 j).2 i ())
      dsimp only [source]
      fun_prop
    · exact (continuous_of_discreteTopology
        (f := fun v : ∀ j, Unit → Eout j → ZMod N => fun j i => ((v j () i).val : ℤ))).comp
        continuous_snd
  let rational : (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) → ℝ :=
    fun v => rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => v.1 (selected a).1 (selected a).2)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (v.1 j) (v.2 j)) output : ZMod N))
  have hrational : Continuous rational := continuous_of_discreteTopology
  exact (Complex.continuous_ofReal.comp hreal).mul
    (Complex.continuous_ofReal.comp (hrational.comp hdata))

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
variable {A : Type*} [Fintype A] (selected : A → Σ j : Fin m, Fin (n j))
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

theorem exists_forecastLawDensity_native_expansion
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hR1 : ∀ a, R (selected a).1 ≤ 1) (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (cap lip : ℝ≥0) (hbound : ∀ y, |density y| ≤ (cap : ℝ))
    (hLips : LipschitzWith lip density)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    {Term Site : Type*} [Fintype Term]
    (χ : Term → AddChar (Out → ZMod N) ℂ)
    (e : Term → A → ScalarSiteExpansion Site) (k : ∀ t a, (e t a).Term) (site : Site)
    {Tsite Dsite Csite Hsite : Term → A → ℝ} {Lsite : ℝ≥0}
    (he : ∀ t a, (e t a).Bounds (Tsite t a) (Dsite t a) (Csite t a) Lsite (Hsite t a))
    (coefficient : Term → ℂ) (mass ε : ℝ) (hmass : (∑ t, ‖coefficient t‖) ≤ mass) (hε : 0 ≤ ε)
    (herror : ∀ (z : A → ℤ) (out : Out → ZMod N) (y : (Spatial → ℝ) × (Active → ℝ)),
      ‖(density y : ℂ) * (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N volume (fun a _ => z a) out : ℂ) -
        ∑ t, coefficient t * ((star (χ t out) * ((density y : ℂ) /
          (((cap : ℝ) + 1 : ℝ) : ℂ))) *
          siteFamilyFactor (e t) (k t) site
            (fun a => (z a : ZMod ((e t a).period (k t a))))
            (fun a => (z a : ℝ) / basisAxisScale (basis (selected a).1) (selected a).2))‖ ≤ ε)
    (hτ : 0 < τ)
    (Cforward : Fin m → ℝ≥0)
    (hforward : ∀ j v, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j) v‖ ≤
      Cforward j * ‖v‖)
    (K : ℝ≥0) (hK : ∀ j, (R j)⁻¹ ≤ K)
    (bufferRadius : ℝ≥0) (hbuffer : 0 < bufferRadius) (hbuffer3 : (3 : ℝ) ≤ bufferRadius)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ bufferRadius)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      Cinv j * ‖v‖)
    (hbudget : ∀ j, Cinv j * (((Fintype.card (I j) : ℝ) + 1) *
      (2 * (bufferRadius : ℝ) * R j)) ≤ 1 / 4) :
    let Lspatial : ℝ≥0 := max ⟨8 / τ, by positivity⟩ 1
    let Lfactor := (lip + Fintype.card A * Lsite) * Lspatial
    let Lcoord := K * ∑ j, Cforward j * Fintype.card (J j)
    let Lcut := (Fintype.card (LayerSamplerAxis I n) * normalizedSiteCutoffBound /
      (2 * bufferRadius)) * Lcoord
    let period := fun t => orderOf (χ t) * commonSitePeriod (e t) (k t)
    ∀ {P : ℝ}, 0 ≤ P →
      (∀ t, (period t : ℝ) ≤ Real.exp P) →
      (Lfactor : ℝ) ≤ Real.exp P → (Lcoord : ℝ) ≤ Real.exp P →
      (Lcut : ℝ) ≤ Real.exp P →
    ∃ twists : Term → NormalizedPolynomialTwist X (Σ j, J j)
        (Real.exp (3 * P + 3)) (Real.exp (3 * P + 3))
        ⟨Real.exp (3 * P + 3), Real.exp_nonneg _⟩,
      (∀ t, (twists t).modulus = period t ∧ (twists t).cover = period t) ∧
      (∑ t, ‖(2 : ℂ) * coefficient t‖) ≤ 2 * mass ∧
      ∀ (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
        (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ),
        ‖forecastLawDensityPhysicalTarget B U basis S law density selected sample x active Y N volume
            base physicalN τ o hb bW poly hpoly u -
          ∑ t, ((2 : ℂ) * coefficient t) * (twists t).eval physicalN poly u‖ ≤ ε := by
  intro Lspatial Lfactor Lcoord Lcut period P hP hperiod hfactor hcoord hcut
  obtain ⟨twists, hmod, htransfer⟩ := exists_forecastDensityBufferedNativeExpansion
    B U basis hR S density cap lip hbound hLips selected hR1 χ e he k site
    base physicalN τ hτ o bW hb Cforward hforward K hK bufferRadius hbuffer
    Cinv hCinv hchart hbudget hP hperiod hfactor hcoord hcut
  refine ⟨twists, hmod, forecastPhysicalBufferedCoefficientMass coefficient hmass, ?_⟩
  intro poly hpoly
  apply (htransfer poly hpoly coefficient
    (forecastLawDensityPhysicalTarget B U basis S law density selected sample x active Y N volume
      base physicalN τ o hb bW poly hpoly) mass ε hmass hε ?_ ?_).2
  · intro u hu
    exact forecastLawDensityPhysicalTarget_cutoff_of_active_support
      B U basis S law density selected sample x active Y N volume base physicalN τ o hb bW
      hR hσ hs hσ1 hexhaustive hactive bufferRadius hbuffer hbuffer3 hradius
      Cinv hCinv hchart hbudget poly hpoly u hu
  · intro u w deck hdeck hquarter
    exact forecastLawDensityPhysicalApproximation B U basis S law density selected sample x
      active Y N volume base physicalN τ o hb bW χ e k site coefficient cap herror
      poly hpoly u w deck hdeck hquarter

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

private theorem zmodReduction_valUnit4 {N q : ℕ} [NeZero N] (hq : q ∣ N) (r : ZMod N) :
    (((r.val : ℤ) : ZMod q)) = ZMod.castHom hq (ZMod q) r := by
  rw [Int.cast_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val r]
  rw [map_natCast]

variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Short" => AllocatedShortIntegerAxis U basis S.value
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Domain" => ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit) → ℝ)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω]
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

 theorem forecastLawNativeJointRawIntegrand
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : τ ≠ 0)
    (v : (Σ j, I j) → ℝ) (ks : Short → ℤ)
    (k : X ⊕ IntAxis → ℤ) (deck : ForecastSingleDeckResidues E N) :
    let u : X → ℤ := fun x => k (.inl x)
    let ka : IntAxis → ℤ := fun a => k (.inr a)
    let z := forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
      (forecastIntegerAxisMerge U basis S.value ks ka) deck
    let y := forecastJointCoordinateJoin U basis S.value v
      (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
        forecastJointGridScale U basis R S.value physicalN τ j)
    let axisIndex := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
    forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
      active Y N gridVolume base physicalN τ u z *
        nativeSingleSiteCoverObservable U W physicalN u N
          (mixedCoveredJetChart U o basis hb bW N z) =
      (density y : ℂ) *
      (rationalInactiveForecast law active
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        Y N gridVolume (fun a _ => ks a)
        (fun a => Sum.elim (fun e : Σ j, E j => deck e.1 () e.2)
          (fun j => (k j : ZMod N)) (axisIndex a)) : ℂ) *
      W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
        (fun x => (base x : ℝ) / physicalN x) τ (fun a _ => ks a)
        (fun a => Sum.elim (zmodPiReduction hq (fun e : Σ j, E j => deck e.1 () e.2))
          (fun j => (k j : ZMod q)) (axisIndex a)) y := by
  dsimp only
  let u : X → ℤ := fun x => k (.inl x)
  let ka : IntAxis → ℤ := fun a => k (.inr a)
  have hk : Sum.elim u ka = k := by funext a; cases a <;> rfl
  have hy : forecastJointCoordinateJoin U basis S.value v
      (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
        forecastJointGridScale U basis R S.value physicalN τ j) =
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastActiveCoordinateJoin U basis S.value v
          (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a)) := by
    rw [← hk, forecastJointGrid_normalized_join]
    rfl
  rw [hy, forecastLawDensityPhysicalChartSource_normalized_raw_point B U basis S law density selected
    sample x active Y N gridVolume base physicalN τ hR (fun a => a.property)]
  rw [W.nativeSingleSiteCoverObservable_normalized_raw_point U basis hb o bW S.value R
    (fun j => (hR j).ne') q hm hperiod hcover base u physicalN hN hτ N
    (dvd_trans hcover hq)]
  have hres (p : ℕ) :
      (fun a => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
          (fun i => ((deck j () i).val : ℤ))) a : ZMod p)) =
      fun a => Sum.elim (fun e : Σ j, E j => (((deck e.1 () e.2).val : ℤ) : ZMod p))
        (fun j => (k j : ZMod p))
        (forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm a) := by
    rw [← forecastJointNativeResidue_integer, forecastJointNativeResidue_eq_axis U basis _ hm]
    funext a
    rcases a with ⟨j, x | e | i⟩ <;> rfl
  rw [hres, forecastJointNativeResidue_eq_axis U basis _ hm]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  congr 2
  funext a
  rcases a with ⟨j, a | e | i⟩
  · rfl
  · change ((deck j () e).val : ZMod q) = ZMod.castHom hq (ZMod q) (deck j () e)
    simpa only [Int.cast_natCast] using zmodReduction_valUnit4 hq (deck j () e)
  · rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open MeasureTheory BooleanCubeKernel
open scoped Classical BigOperators NNReal

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)

variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)
local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Short" => AllocatedShortIntegerAxis U basis S.value
local notation "IntAxis" => AllocatedActiveIntegerAxis U basis S.value
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)
local notation "Domain" => ((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit) → ℝ)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
variable (law : FiniteProbabilityWeights
  (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U basis S)))
local notation "selected" => allocatedShortIntegerSelection U basis S.value
variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω]
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X E (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (gridVolume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

local notation "raw" => mixedCoveredJetRawReference (I := I) (O := fun _ : Fin m => Unit) (E := E) (n := n) N
local notation "source" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x active Y N gridVolume base physicalN τ
local notation "chart" => mixedCoveredJetChart (O := fun _ : Fin m => Unit) U o basis hb bW N

private theorem forecastLawNativeJointSum
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : τ ≠ 0)
    (aux : (Σ j, E j) → ZMod N) (v : (Σ j, I j) → ℝ) :
    (∑' ks : Short → ℤ, ∑' k : X ⊕ IntAxis → ℤ,
      let u := fun x => k (.inl x)
      let z := forecastSingleMixedRawPoint I E n N (fun a => R a.1 * v a)
        (forecastIntegerAxisMerge U basis S.value ks (fun a => k (.inr a)))
        (fun j _ e => aux ⟨j, e⟩)
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)) =
    ∑' grid : Short → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ,
    ∑' k : X ⊕ IntAxis → ℤ,
      let y := forecastJointCoordinateJoin U basis S.value v
        (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
          forecastJointGridScale U basis R S.value physicalN τ j)
      let axisIndex := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
      (density y : ℂ) *
        (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N gridVolume grid (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axisIndex a)) : ℂ) *
        W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
          (fun x => (base x : ℝ) / physicalN x) τ grid
          (fun a => Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)) (axisIndex a)) y
 := by
  let f := fun (grid : Short → ((Finset.univ : Finset (Finset Empty)) : Type) → ℤ) =>
    ∑' k : X ⊕ IntAxis → ℤ,
      let y := forecastJointCoordinateJoin U basis S.value v
        (fun j => ((k j : ℝ) - forecastJointGridCenter U basis S.value base j) /
          forecastJointGridScale U basis R S.value physicalN τ j)
      let axisIndex := forecastCongruenceJointAxisEquiv (X := X) (I := I) (E := E) U basis S.value hm
      (density y : ℂ) *
        (rationalInactiveForecast law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N gridVolume grid (fun a => Sum.elim aux (fun j => (k j : ZMod N)) (axisIndex a)) : ℂ) *
        W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
          (fun x => (base x : ℝ) / physicalN x) τ grid
          (fun a => Sum.elim (zmodPiReduction hq aux) (fun j => (k j : ZMod q)) (axisIndex a)) y
  calc
    _ = ∑' ks : Short → ℤ, f (fun a _ => ks a) := by
      apply tsum_congr
      intro ks
      apply tsum_congr
      intro k
      exact forecastLawNativeJointRawIntegrand U basis B S law density sample x active Y N gridVolume
        base physicalN τ hb o bW W hR q hq hm hperiod hcover hN hτ v ks k
          (fun j _ e => aux ⟨j, e⟩)
    _ = ∑' grid, f grid := forecastShortGrid_tsum f

theorem forecastLawNativeRawSum_eq_jointMean
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hN : ∀ x, 0 < physicalN x) (hτ : 0 < τ) (hV : gridVolume ≠ 0)
    (hf : ∀ u ∈ integerBox physicalN,
      Integrable (fun z => source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)) raw)
    (hzero : ∀ u ∉ integerBox physicalN, ∀ z,
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z) = 0) :
    (∑ u ∈ integerBox physicalN, ∫ z,
      source u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z) ∂raw) =
    ((∏ a : Σ j, I j, R a.1 : ℝ) : ℂ) *
      ((gridVolume : ℂ) * ((∏ j, forecastJointGridScale U basis R S.value physicalN τ j : ℝ) : ℂ) *
        forecastJointOriginalGridMean U basis S.value hm law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N q hq gridVolume density
          (W.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun x => (base x : ℝ) / physicalN x) τ)
          (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
          (forecastJointGridScale U basis R S.value physicalN τ)) := by
  rw [forecastRawSpatialBox_normalized_integral I E N U basis S.value X R hR _ _ hf hzero]
  congr 1
  rw [forecastSingleDeckAverage E N]
  rw [forecastJointOriginalGridMean_mul_normalization U basis S.value hm law active _ Y N q hq
    gridVolume density _ _ _ hV
    (fun j => (forecastJointGridScale_pos U basis hR S.value physicalN hN hτ j).ne')]
  apply Finset.expect_congr rfl
  intro aux haux
  apply integral_congr_ae
  refine ae_of_all _ (fun v => ?_)
  exact forecastLawNativeJointSum U basis B S law density sample x active Y N gridVolume
    base physicalN τ hb o bW W hR q hq hm hperiod hcover hN hτ.ne' aux v

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.AllocatedMixedLiftNormalizedMass
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem scaleMvPolynomialAxes_neg {V : Type*} (T : V → ℝ) (p : MvPolynomial V ℝ) :
    scaleMvPolynomialAxes T (-p) = -scaleMvPolynomialAxes T p := by
  ext α
  simp only [scaleMvPolynomialAxes_coeff, coeff_neg, neg_mul]

theorem normalizedPolynomialMass_neg {V : Type*} (p : MvPolynomial V ℝ) :
    realPolynomialMass (-p) = realPolynomialMass p := by
  simp only [realPolynomialMass, support_neg, coeff_neg, abs_neg]

theorem normalizedAxes_homogeneousComponent_commute {V : Type*}
    (T : V → ℝ) (w : V → ℕ) (n : ℕ) (p : MvPolynomial V ℝ) :
    scaleMvPolynomialAxes T (weightedHomogeneousComponent w n p) =
      weightedHomogeneousComponent w n (scaleMvPolynomialAxes T p) := by
  classical
  ext α
  simp only [scaleMvPolynomialAxes_coeff, coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

theorem normalizedMass_homogeneousComponent_projection_le {V : Type*}
    (w : V → ℕ) (n : ℕ) (p : MvPolynomial V ℝ) :
    realPolynomialMass (weightedHomogeneousComponent w n p) ≤ realPolynomialMass p := by
  classical
  have hs : (weightedHomogeneousComponent w n p).support ⊆ p.support := by
    intro α hα
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hα
    split_ifs at hα with h
    · exact mem_support_iff.mpr hα
    · exact False.elim (hα rfl)
  rw [realPolynomialMass_eq_sum_of_support_subset _ _ hs]
  apply Finset.sum_le_sum
  intro α _
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp only [le_refl, abs_zero, abs_nonneg]

theorem normalizedMass_neg_weightedHomogeneousComponent_le {V : Type*}
    (T : V → ℝ) (w : V → ℕ) (n : ℕ) (p : MvPolynomial V ℝ) :
    realPolynomialMass (scaleMvPolynomialAxes T (-weightedHomogeneousComponent w n p)) ≤
      realPolynomialMass (scaleMvPolynomialAxes T p) := by
  rw [scaleMvPolynomialAxes_neg, normalizedPolynomialMass_neg,
    normalizedAxes_homogeneousComponent_commute]
  exact normalizedMass_homogeneousComponent_projection_le w n _

end Erdos3

end

section

namespace Erdos3
open Module Submodule

variable {D I J V : Type*} [Fintype D] [Fintype I] [Fintype J] {n : ℕ}
variable (W : Submodule ℝ (EuclideanSpace ℝ D)) (b : Basis (Fin n) ℝ Wᗮ)
variable (o : OrthonormalBasis I ℝ W)

theorem mixedLiftPolynomial_scaled_coefficients [Fintype V]
    (e : J → V →₀ ℕ) (he : Function.Injective e)
    (a : (I → J → ℝ) × (Fin n → J → ℤ))
    (T : V → ℝ) (hT : ∀ v, 0 < T v) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hc : ∀ i j, |a.1 i j| * monomialScale T (e j) ≤ R)
    (hz : ∀ i j, |(a.2 i j : ℝ) / basisAxisScale b i| * monomialScale T (e j) ≤ R)
    (α : V →₀ ℕ) (d : D) :
    |(mixedLiftPolynomial W b o e a d).coeff α| ≤
      C * (((Fintype.card I : ℝ) + 1) * R) / monomialScale T α := by
  apply mixedLiftPolynomial_coefficient_bound W b o e he a T hT (by positivity)
  intro j d
  exact mixedRealPoint_scaled_coordinate_bound W b o hC hR
    (monomialScale_pos T hT (e j)) hchart _ _ (fun i => hc i j) (fun i => hz i j) d

variable [Fintype V]

theorem mixedLiftPolynomial_scaled_mass
    (e : J → V →₀ ℕ) (he : Function.Injective e)
    (a : (I → J → ℝ) × (Fin n → J → ℤ))
    (T : V → ℝ) (hT : ∀ v, 0 < T v) {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hchart : ∀ v, ‖(normalizedOrthogonalChart W b).symm v‖ ≤ C * ‖v‖)
    (hc : ∀ i j, |a.1 i j| * monomialScale T (e j) ≤ R)
    (hz : ∀ i j, |(a.2 i j : ℝ) / basisAxisScale b i| * monomialScale T (e j) ≤ R)
    {s : ℕ} (hdegree : ∀ j, (e j).sum (fun _ k => k) ≤ s) (d : D) :
    realPolynomialMass (scaleMvPolynomialAxes T (mixedLiftPolynomial W b o e a d)) ≤
      ((s + 1 : ℕ) : ℝ) * ((Fintype.card V + 1 : ℕ) : ℝ) ^ s *
        (C * (((Fintype.card I : ℝ) + 1) * R)) := by
  apply (scaleMvPolynomialAxes_mass_le T hT _
    (fun α => mixedLiftPolynomial_scaled_coefficients W b o e he a T hT hC hR
      hchart hc hz α d)).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast polynomial_support_card_le _ (mixedLiftPolynomial_degree W b o e a hdegree d)

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)] (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U b R σ) (hσ1 : ∀ j, σ j ≤ 1)
variable (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)

include hσ1 hC hchart

theorem allocatedLayerSupported_normalized_mass (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (i : J j) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val a i)) ≤
      ((j.val + 2 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ (j.val + 1) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) := by
  have hT : ∀ v, 0 < layerSamplerBox B U b S v :=
    fun v => lt_of_lt_of_le zero_lt_one (layerSamplerBox_one_le B U b S v)
  have hs := (allocatedArraySupported_iff_rows Subtype.val (layerSamplerBox B U b S)
    (layerContinuousPrincipalSlots B j) (constantCoefficientSlot _ _) (R j) (σ j)
    (allocatedLayerIntegerPMFs B U b hR hσ S j) a).mp ha
  apply mixedLiftPolynomial_scaled_mass (euclideanSubspace (U j)) (b j) (o j)
    Subtype.val Subtype.val_injective a _ hT (hC j) (hR j).le (hchart j)
  · intro k d
    exact continuousPolynomialDensity_coefficient_le_radius Subtype.val _ hT _ _
      (layerContinuousPrincipalSlots_not_constant B j k) (hR j) (hσ j) (hσ1 j) (hs.1 k) d
  · intro k d
    exact allocatedIntegerCoefficient_le_radius
      (layerIntegerPrincipalSlots B j k) (constantCoefficientSlot _ _)
      (j.val + 1) (basisAxisScale (b j) k) S.value (layerTailDegree m) (Nat.zero_lt_succ _)
      (basisAxisScale_pos (b j) k) S.positive (layerSamplerBox B U b S) hT
      (layerSamplerBox_le B U b S) Subtype.val (fun d => d.property.trans (layerDegree_le_tailDegree j))
      (R j) (σ j) (hR j) (hσ j) (hσ1 j) (S.gap j k) (S.width j)
      (layerIntegerPrincipalSlots_not_constant B j k) rfl
      (layerSamplerSides_integer_principal B U b R S.value j k) d (hs.2 k d)
  · intro d
    exact d.property

theorem allocatedLayerSupported_normalized_top_mass (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (i : J j) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (-MvPolynomial.weightedHomogeneousComponent (fun _ => 1) (j.val + 1)
        (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val a i))) ≤
      ((j.val + 2 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ (j.val + 1) *
        (C j * (((Fintype.card (I j) : ℝ) + 1) * R j)) :=
  (normalizedMass_neg_weightedHomogeneousComponent_le _ _ _ _).trans
    (allocatedLayerSupported_normalized_mass B U b o hR hσ S hσ1 C hC hchart j a ha i)

theorem allocatedLayerSupported_normalized_mass_uniform
    (hsmall : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * R j) ≤ 1)
    (j : Fin m) (a)
    (ha : mixedArraySupported (allocatedLayerCenters B U b S j)
      (allocatedLayerWidths B U b S j) (allocatedLayerIntegerPMFs B U b hR hσ S j) a)
    (i : J j) :
    realPolynomialMass (scaleMvPolynomialAxes (layerSamplerBox B U b S)
      (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val a i)) ≤
      ((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m := by
  apply (allocatedLayerSupported_normalized_mass B U b o hR hσ S hσ1 C hC hchart j a ha i).trans
  calc
    _ ≤ ((j.val + 2 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ (j.val + 1) * 1 :=
      mul_le_mul_of_nonneg_left (hsmall j) (by positivity)
    _ ≤ ((m + 1 : ℕ) : ℝ) *
        ((Fintype.card (LayerSamplerVariables G I n B) + 1 : ℕ) : ℝ) ^ m := by
      rw [mul_one]
      apply mul_le_mul
      · exact_mod_cast (show j.val + 2 ≤ m + 1 by omega)
      · exact pow_le_pow_right₀ (by norm_cast; omega) (by omega)
      · positivity
      · positivity

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastLawOriginalNativeHaarJointMean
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
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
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

theorem forecastLawDensityPhysicalChartSource_weighted_haar_integral
    (hdensity : Measurable density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test) :
    (∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y * test y ∂haar) =
      (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z in region, chartSource u z * test (chart z) ∂raw := by
  exact mixedCoveredJet_weighted_complex_integral U o basis hb bW N ν _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (chartSource u)
    (forecastLawDensityPhysicalChartSource_measurable B U basis S law density selected sample x
      active Y N volume base physicalN τ hdensity u) test htest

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

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

theorem forecastLawDensityPhysicalChartSource_mem_quarter
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (u : X → ℤ) (z : MixedCoveredJetSource I single Eout n N)
    (hz : chartSource u z ≠ 0) : z ∈ region := by
  have hc := forecastLawDensityPhysicalDeckSource_cutoff B U basis S law density selected sample x
    active Y N volume base physicalN τ hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ)) hz
  have hn : allocatedBufferedAmbientCutoff (R := R) U basis o r hr
      (mixedJetAmbientPoint U basis o z.1) ≠ 0 := by
    unfold allocatedBufferedAmbientCutoff
    rw [allocatedFullAmbientSiteCoordinates_point, hc]
    exact one_ne_zero
  have hsmall := allocatedBufferedAmbientCutoff_support U basis o r hr hR C hC hchart hbudget
    (mixedJetAmbientPoint U basis o z.1) hn
  intro j hj t ht
  cases t
  refine ⟨?_, Set.mem_univ _⟩
  intro i
  exact hsmall ⟨j, (), i⟩

theorem forecastLawDensityPhysicalChartSource_haar_integral_unrestricted
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdensity : Measurable density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test) :
    let chart := mixedCoveredJetChart (O := single) U o basis hb bW N
    (∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y * test y
      ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z, chartSource u z * test (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N := by
  intro chart
  rw [forecastLawDensityPhysicalChartSource_weighted_haar_integral B U basis S law density selected
    sample x active Y N volume base physicalN τ o hb bW ν hdensity u test htest]
  congr 1
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have he : chartSource u z = 0 := by
    by_contra hn
    exact hz (forecastLawDensityPhysicalChartSource_mem_quarter B U basis S law density selected sample x
      active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
      C hC hchart hbudget u z hn)
  rw [he, zero_mul]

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

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

include o in
theorem forecastLawDensityPhysicalChartSource_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density) (u : X → ℤ) :
    Integrable (chartSource u)
      (mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) := by
  apply mixedCoveredJetRawReference_integrable_of_continuous_of_support U o basis N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_isCompact (J j))
    (chartSource u)
    (forecastLawDensityPhysicalChartSource_continuous B U basis S law density selected sample x
      active Y N volume base physicalN τ hdensity u)
  intro z hz
  exact forecastLawDensityPhysicalChartSource_mem_quarter B U basis S law density selected sample x
    active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    C hC hchart hbudget u z hz

theorem forecastLawDensityPhysicalChartSource_mul_test_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    (hdensity : Continuous density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test)
    {testCap : ℝ} (hbound : ∀ y, ‖test y‖ ≤ testCap) :
    Integrable (fun z => chartSource u z * test (mixedCoveredJetChart U o basis hb bW N z))
      (mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) := by
  have hsource := forecastLawDensityPhysicalChartSource_integrable B U basis S law density selected sample x
    active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius
    C hC hchart hbudget hdensity u
  have hm : Measurable (mixedCoveredJetChart (O := single) U o basis hb bW N) :=
    (coveredJetChart_continuous (O := single) U basis hb bW N).measurable.comp
      (mixedCoveredJetCoordinates_measurable (O := single) (B := Eout) (n := n) U o N)
  exact hsource.mul_bdd (htest.comp hm).aestronglyMeasurable
    (ae_of_all _ (fun z => hbound _))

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
local notation "selected" => allocatedShortIntegerSelection U basis S.value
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

local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

variable {periodCap coverCap : ℝ} {Lip : ℝ≥0}

theorem forecastLawNativeHaarMean_eq_rawSum
    (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap Lip)
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
      projectedIntegerLattice (euclideanSubspace (U j)))
    (bW : ∀ j, Module.Basis (Eout j) ℤ
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
      (euclideanSubspace (U j)))]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    (hdensity : Continuous density) (κ : ℂ) :
    let chart := mixedCoveredJetChart (O := single) U o basis hb bW N
    κ * (𝔼 u ∈ integerBox physicalN,
      ∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y *
        nativeSingleSiteCoverObservable U W physicalN u N y
        ∂Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))) =
      (κ * (coveredJetArrayScale (O := single) U : ℂ) /
        ((integerBox physicalN).card : ℂ)) *
      ∑ u ∈ integerBox physicalN,
        ∫ z, chartSource u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N := by
  intro chart
  have hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a := by
    intro a ha
    obtain ⟨i, hi⟩ := (allocatedShortIntegerAxisEquiv (I := I) U basis S.value).surjective ⟨a, ha⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hpoint (u : X → ℤ) :=
    forecastLawDensityPhysicalChartSource_haar_integral_unrestricted B U basis S law density selected
      sample x active Y N volume base physicalN τ o hR hσ hs hσ1 hexhaustive hactive
      r hr hr3 hradius C hC hchart hbudget hb bW ν hdensity.measurable u
      (nativeSingleSiteCoverObservable U W physicalN u N)
      (nativeSingleSiteCoverObservable_continuous U W physicalN u N).measurable
  rw [Finset.expect_eq_sum_div_card]
  calc
    _ = κ * ((∑ u ∈ integerBox physicalN,
        (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z, chartSource u z * nativeSingleSiteCoverObservable U W physicalN u N (chart z)
          ∂mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N) /
        ((integerBox physicalN).card : ℂ)) := by
      congr 2
      apply Finset.sum_congr rfl
      intro u hu
      exact hpoint u
    _ = _ := by rw [← Finset.mul_sum]; ring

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
local notation "selected" => allocatedShortIntegerSelection U basis S.value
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

local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N
local notation "RawSource" => MixedCoveredJetSource I single Eout n N

noncomputable def forecastLawNativeRawSpatialFamily (u : X → ℤ) (z : RawSource) : ℂ :=
  chartSource u z * nativeSingleSiteCoverObservable U Wtest physicalN u N
    (mixedCoveredJetChart U o basis hb bW N z)

omit [∀ j, Fintype (I j)] in
private theorem allShortSelection_exhaustive (T : ℕ) :
    ∀ a : LayerSamplerAxis I n, allocatedShortAxis U basis T a →
      ∃ i : AllocatedShortIntegerAxis U basis T,
      (⟨i.val.1, Sum.inr i.val.2⟩ : LayerSamplerAxis I n) = a := by
  rintro ⟨j, i | i⟩ ha
  · exact False.elim ha
  · exact ⟨⟨⟨j, i⟩, ha⟩, rfl⟩

theorem forecastLawNativeRawSpatialFamily_integrable
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density) (u : X → ℤ) :
    Integrable (forecastLawNativeRawSpatialFamily B U basis S law density sample x active Y N volume
      base physicalN τ o hb bW Wtest u) raw := by
  exact forecastLawDensityPhysicalChartSource_mul_test_integrable B U basis S law density selected
    sample x active Y N volume base physicalN τ o hR hσ hs hσ1
    (allShortSelection_exhaustive (I := I) U basis S.value) hactive r hr hr3 hradius
    C hC hchart hbudget hb bW hdensity u
    (nativeSingleSiteCoverObservable U Wtest physicalN u N)
    (nativeSingleSiteCoverObservable_continuous U Wtest physicalN u N).measurable
    (norm_nativeSingleSiteCoverObservable_le U Wtest physicalN u N)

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
local notation "selected" => allocatedShortIntegerSelection U basis S.value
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

local notation "chartSource" => forecastLawDensityPhysicalChartSource B U basis S law density selected sample x
  active Y N volume base physicalN τ

variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable {pw cw : ℝ} {Lw : ℝ≥0}
variable (Wtest : NormalizedPolynomialTwist X (Σ j, J j) pw cw Lw)
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N
local notation "RawSource" => MixedCoveredJetSource I single Eout n N

variable [DecidableEq X]
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))

theorem forecastLawNativeHaarMean_eq_jointMean
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a : AllocatedShortIntegerAxis U basis S.value, σ a.val.1 ≤ 1)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hdensity : Continuous density)
    (hsupport : ∀ y, 2 < ‖y‖ → density y = 0)
    (hN : ∀ i, 0 < physicalN i) (hτ : 0 < τ)
    (hmargin : ∀ i, 2 * spatialTrimMargin τ physicalN i ≤ physicalN i)
    (hbase : base ∈ trimmedIntegerBox physicalN (spatialTrimMargin τ physicalN))
    (q : ℕ) [NeZero q] (hq : q ∣ N) (hm : 0 < m)
    (hperiod : Wtest.modulus ∣ q) (hcover : Wtest.cover ∣ q) (hV : 0 < volume) :
    (forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ) *
      (𝔼 u ∈ integerBox physicalN,
        ∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y *
          nativeSingleSiteCoverObservable U Wtest physicalN u N y ∂haar) =
        forecastJointOriginalGridMean U basis S.value hm law active
          (forecastInactiveFixedOutput B U basis S selected
            (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
          Y N q hq volume density
          (Wtest.forecastShortGridTest U basis S.value hb o bW R q hm hperiod hcover
            (fun x => (base x : ℝ) / physicalN x) τ)
          (fun j => (forecastJointGridCenter U basis S.value base j : ℝ))
          (forecastJointGridScale U basis R S.value physicalN τ) := by
  have hbox : @integerBox X inferInstance (Classical.decEq X) physicalN = integerBox physicalN := by
    ext u
    simp only [mem_integerBox]
  have hnorm (y) (hy : density y ≠ 0) : ‖y‖ ≤ 2 :=
    le_of_not_gt (fun h => hy (hsupport y h))
  have hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3 := by
    intro y hy a
    have hc : |y.2 a| ≤ ‖y.2‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.2 a
    exact (hc.trans ((le_max_right ‖y.1‖ ‖y.2‖).trans (hnorm y hy))).trans (by norm_num)
  have hspatial : ∀ y, density y ≠ 0 → ∀ i : X, |y.1 ⟨i, .inl ()⟩| ≤ 2 := by
    intro y hy i
    have hc : |y.1 ⟨i, .inl ()⟩| ≤ ‖y.1‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm y.1 ⟨i, .inl ()⟩
    exact hc.trans ((le_max_left ‖y.1‖ ‖y.2‖).trans (hnorm y hy))
  have hf (u : X → ℤ) : Integrable (fun z => chartSource u z *
      nativeSingleSiteCoverObservable U Wtest physicalN u N (chart z)) raw :=
    forecastLawNativeRawSpatialFamily_integrable B U basis S law density sample x active Y N volume
      base physicalN τ o hb bW Wtest hR hσ hs hσ1 hactive r hr hr3 hradius
      C hC hchart hbudget hdensity u
  have hzero (u : X → ℤ) (hu : u ∉ integerBox physicalN) (z : RawSource) :
      chartSource u z * nativeSingleSiteCoverObservable U Wtest physicalN u N (chart z) = 0 := by
    unfold forecastLawDensityPhysicalChartSource forecastLawDensityPhysicalDeckSource
    rw [translatedForecastDensity_zero_outside_integerBox density hspatial physicalN hN hτ
      hmargin base hbase u _ hu, Complex.ofReal_zero, zero_mul, zero_mul]
  have hhaar := forecastLawNativeHaarMean_eq_rawSum B U basis S law density sample x active Y N volume
    base physicalN τ o Wtest hR hσ hs hσ1 hactive r hr hr3 hradius C hC hchart hbudget
    hb bW ν hdensity
    (forecastGeometricJacobian (X := X) (I := I) U basis R S.value volume τ : ℂ)
  have hraw := forecastLawNativeRawSum_eq_jointMean U basis B S law density sample x active Y N volume
    base physicalN τ hb o bW Wtest hR q hq hm hperiod hcover hN hτ hV.ne'
    (fun u _ => hf u) (fun u hu z => hzero u (by simpa only [hbox] using hu) z)
  simpa only [hbox] using hhaar.trans (forecastNativeRawMean_normalization (B := B) (U := U) (basis := basis) (S := S)
    (volume := volume) (physicalN := physicalN) (τ := τ) hR hN hV hτ _ _ hraw)

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedRecoveredNormalizedTopChart
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem aeval_frozen_integer_top {σ K : Type*}
    (w : σ → ℕ) (β : σ → MvPolynomial K ℤ)
    (hβ : ∀ z, MvPolynomial.map (Int.castRingHom ℝ) (β z) ∈
      weightedSupportLE (fun _ => 1) (w z))
    (keep : K → Prop) (fixed : {i // ¬keep i} → ℤ)
    (p : MvPolynomial σ ℝ) :
    aeval (fun z => homogeneousComponent (w z)
      (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed (β z)))) p =
      freezePolynomial keep (0 : {i // ¬keep i} → ℝ)
        (aeval (fun z => homogeneousComponent (w z)
          (MvPolynomial.map (Int.castRingHom ℝ) (β z))) p) := by
  simp_rw [freezePolynomial_map, freezePolynomial_top keep _
    ((mem_weightedSupportLE_one_iff _ _).mp (hβ _))]
  exact (MvPolynomial.comp_aeval_apply _ (freezePolynomial keep 0) p).symm

end Erdos3

end

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem normalizedRealPolynomialChart_top_inr
    {X Tags K : Type*} (weight : Tags → ℕ) (N : X → ℝ)
    (poly : Tags → MvPolynomial X ℝ)
    (hp : ∀ i, poly i ∈ weightedSupportLE (fun _ : X => 1) (weight i))
    (β : X ⊕ Tags → MvPolynomial K ℝ)
    (hβ : ∀ z, β z ∈ weightedSupportLE (fun _ : K => 1)
      (Sum.elim (fun _ : X => 1) weight z)) (i : Tags) :
    aeval (fun z => homogeneousComponent (Sum.elim (fun _ : X => 1) weight z) (β z))
        (normalizedRealPolynomialChart N (fun i => homogeneousComponent (weight i) (poly i))
          (Sum.inr i)) =
      homogeneousComponent (weight i) (β (Sum.inr i) - aeval (fun x => β (Sum.inl x)) (poly i)) := by
  rw [normalizedRealPolynomialChart_inr, map_sub, aeval_X, aeval_rename, map_sub]
  congr 1
  exact (weightedTop_aeval (fun _ : X => 1) (fun _ : K => 1)
    (fun x => β (Sum.inl x)) (fun x => hβ (Sum.inl x)) (poly i) (weight i) (hp i)).symm

end Erdos3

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

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_polynomial_remainder
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (j : Fin m) (i : J j) :
    aeval (fun x => integerSampledRealChart
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inl x))
      (coordinate (LinearMap.proj i : (J j → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly j)) -
        C ((c j).val i) =
      mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (sample j) i +
        integerSampledRealChart
          (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inr ⟨j, i⟩) := by
  apply MvPolynomial.funext
  intro x
  rw [map_sub, map_add, eval_C, mixedLiftPolynomial_eval]
  change aeval x (aeval _ _) - _ = _
  rw [comp_aeval_apply]
  simp only [aeval_eq_eval]
  rw [← coordinate_eval₂]
  have hspatial : (fun z => aeval x (integerSampledRealChart
      (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inl z))) =
      (fun z => (jointIntegerFrame (a, v) none z : ℝ) +
        ∑ k, (jointIntegerFrame (a, v) (some k) z : ℝ) * x k) := by
    funext z
    change aeval x (MvPolynomial.map (Int.castRingHom ℝ)
      (affineFramePolynomial (jointIntegerFrame (a, v)) z)) = _
    rw [affineFramePolynomial_map, affineFramePolynomial_eval]
    rfl
  have hspatial' := hspatial
  simp only [aeval_eq_eval] at hspatial'
  rw [hspatial']
  have heval := eval₂_algebraMap (S := ℝ)
    (fun z => (jointIntegerFrame (a, v) none z : ℝ) +
      ∑ k, (jointIntegerFrame (a, v) (some k) z : ℝ) * x k) (poly j)
  have heval' : eval₂ (fun z => (jointIntegerFrame (a, v) none z : ℝ) +
      ∑ k, (jointIntegerFrame (a, v) (some k) z : ℝ) * x k) (poly j) =
      eval (fun z => (jointIntegerFrame (a, v) none z : ℝ) +
      ∑ k, (jointIntegerFrame (a, v) (some k) z : ℝ) * x k) (poly j) := by
    simpa using heval
  rw [heval']
  exact h.integerFullChart_remainder B U b hb o S hR hσ poly hm hp c a v sample read x j i

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_normalized_top_tag
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (N : X → ℝ) (j : Fin m) (i : J j) :
    aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart
          (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) z))
      (normalizedRealPolynomialChart N (fullTaggedMajorTopCoordinates J poly) (Sum.inr ⟨j, i⟩)) =
      -homogeneousComponent (j.val + 1)
        (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (sample j) i) := by
  have hdegree (z : Σ j, J j) :
      coordinate (LinearMap.proj z.2 : (J z.1 → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly z.1) ∈
        weightedSupportLE (fun _ : X => 1) (z.1.val + 1) := by
    apply (mem_weightedSupportLE_iff _ _ _).mpr
    apply (scalar_weightedDegree_le_iff _ _ _).mpr
    intro α hα
    rw [coeff_coordinate, hp z.1 α hα, map_zero]
  change aeval (fun z => homogeneousComponent
    (Sum.elim (fun _ : X => 1) (fun z : Σ j, J j => z.1.val + 1) z)
    (integerSampledRealChart (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) z))
    (normalizedRealPolynomialChart N
      (fun z : Σ j, J j => homogeneousComponent (z.1.val + 1)
        (coordinate (LinearMap.proj z.2 : (J z.1 → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly z.1)))
      (Sum.inr ⟨j, i⟩)) = _
  rw [normalizedRealPolynomialChart_top_inr (fun z : Σ j, J j => z.1.val + 1) N
    (fun z => coordinate (LinearMap.proj z.2 : (J z.1 → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly z.1))
    hdegree _ (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample)]
  have heq := h.integerFullChart_polynomial_remainder B U b hb o S hR hσ poly hm
    hp c a v sample read j i
  have hres : integerSampledRealChart
      (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inr ⟨j, i⟩) -
      aeval (fun x => integerSampledRealChart
        (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample) (Sum.inl x))
        (coordinate (LinearMap.proj i : (J j → ℝ) →ₗ[ℝ] ℝ).toAddMonoidHom (poly j)) =
      -mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (sample j) i -
        C ((c j).val i) := by linear_combination -heq
  rw [hres, map_sub, map_neg]
  have hcenter : homogeneousComponent (j.val + 1)
      (C ((c j).val i) : MvPolynomial (LayerSamplerVariables G I n B) ℝ) = 0 := by
    apply homogeneousComponent_eq_zero
    simp
  rw [hcenter, sub_zero]

theorem AllocatedCenteredFramedRecoveredSampleAt.integerFullChart_frozen_normalized_top_tag
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (c : ∀ j, U j) (a : X → ℤ)
    (v : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (read : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (h : AllocatedCenteredFramedRecoveredSampleAt B U b hb o S hR hσ poly hm c a v sample read)
    (keep : LayerSamplerVariables G I n B → Prop) (fixed : {i // ¬keep i} → ℤ)
    (N : X → ℝ) (j : Fin m) (i : J j) :
    aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
        (integerSampledRealChart
          (fun z => freezePolynomial keep fixed
            (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)) z))
      (normalizedRealPolynomialChart N (fullTaggedMajorTopCoordinates J poly) (Sum.inr ⟨j, i⟩)) =
      -homogeneousComponent (j.val + 1)
        (freezePolynomial keep (fun i => (fixed i : ℝ))
          (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j) Subtype.val (sample j) i)) := by
  change aeval (fun z => homogeneousComponent (fullTaggedVariableWeight J z)
    (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed
      (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample z)))) _ = _
  rw [aeval_frozen_integer_top (fullTaggedVariableWeight J)
    (allocatedRecoveredIntegerFullChart B U b o poly hm c a v sample)
    (allocatedRecoveredIntegerFullChart_support B U b o poly hm c a v sample)]
  have htop := h.integerFullChart_normalized_top_tag B U b hb o S hR hσ poly hm
    hp c a v sample read N j i
  simp only [integerSampledRealChart] at htop
  rw [htop, map_neg]
  have hdegree : (mixedLiftPolynomial (euclideanSubspace (U j)) (b j) (o j)
      Subtype.val (sample j) i).totalDegree ≤ j.val + 1 :=
    mixedLiftPolynomial_degree (euclideanSubspace (U j)) (b j) (o j) Subtype.val
      (sample j) (fun d => d.property) i
  rw [freezePolynomial_top keep _ hdegree]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.NormalizedFrozenPolynomialMass
noncomputable section
namespace OAI

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial

theorem realPolynomialMass_freezePolynomial_le {I : Type*} (keep : I → Prop)
    (fixed : {i // ¬ keep i} → ℝ) (hfixed : ∀ i, |fixed i| ≤ 1)
    (P : MvPolynomial I ℝ) :
    realPolynomialMass (freezePolynomial keep fixed P) ≤ realPolynomialMass P := by
  have hf : ∀ i, realPolynomialMass (frozenCoordinate keep fixed i) ≤ 1 := by
    intro i
    classical
    by_cases hi : keep i
    · simp only [frozenCoordinate, dite_eq_left hi, realPolynomialMass_X, le_refl]
    · simpa only [frozenCoordinate, dite_eq_right hi, realPolynomialMass_C] using hfixed ⟨i, hi⟩
  have h := realPolynomialMass_substitution_le P (frozenCoordinate keep fixed)
    (M := 1) le_rfl hf le_rfl
  change realPolynomialMass (eval₂Hom C (frozenCoordinate keep fixed) P) ≤ _
  simpa only [one_pow, mul_one] using h

theorem scaleMvPolynomialAxes_freezePolynomial {I : Type*} (keep : I → Prop)
    (T : I → ℝ) (hT : ∀ i, T i ≠ 0) (fixed : {i // ¬ keep i} → ℝ)
    (P : MvPolynomial I ℝ) :
    scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val) (freezePolynomial keep fixed P) =
      freezePolynomial keep (fun i => fixed i / T i.val) (scaleMvPolynomialAxes T P) := by
  classical
  apply MvPolynomial.funext
  intro x
  rw [scaleMvPolynomialAxes_eval, freezePolynomial_eval,
    freezePolynomial_eval, scaleMvPolynomialAxes_eval]
  apply congrArg (fun y => MvPolynomial.eval y P)
  funext i
  by_cases hi : keep i
  · simp only [finiteSplitPoint, dite_eq_left hi]
  · simp only [finiteSplitPoint, dite_eq_right hi]
    field_simp [hT i]

theorem normalizedMass_freezePolynomial_le {I : Type*} (keep : I → Prop)
    (T : I → ℝ) (hT : ∀ i, 0 < T i) (fixed : {i // ¬ keep i} → ℝ)
    (hfixed : ∀ i, |fixed i| ≤ T i.val) (P : MvPolynomial I ℝ) :
    realPolynomialMass
      (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val) (freezePolynomial keep fixed P)) ≤
      realPolynomialMass (scaleMvPolynomialAxes T P) := by
  rw [scaleMvPolynomialAxes_freezePolynomial keep T (fun i => (hT i).ne')]
  apply realPolynomialMass_freezePolynomial_le
  intro i
  rw [abs_div, abs_of_pos (hT i.val)]
  exact (div_le_one (hT i.val)).mpr (hfixed i)

theorem normalizedMass_neg_weightedHomogeneousComponent_freeze_le {I : Type*}
    (keep : I → Prop) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    (fixed : {i // ¬ keep i} → ℝ) (hfixed : ∀ i, |fixed i| ≤ T i.val)
    (w : {i // keep i} → ℕ) (n : ℕ) (P : MvPolynomial I ℝ) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val)
      (-weightedHomogeneousComponent w n (freezePolynomial keep fixed P))) ≤
      realPolynomialMass (scaleMvPolynomialAxes T P) :=
  (normalizedMass_neg_weightedHomogeneousComponent_le _ w n _).trans
    (normalizedMass_freezePolynomial_le keep T hT fixed hfixed P)

theorem normalizedMass_neg_homogeneousComponent_freeze_int_le {I : Type*}
    (keep : I → Prop) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    (fixed : {i // ¬ keep i} → ℤ) (hfixed : ∀ i, |(fixed i : ℝ)| ≤ T i.val)
    (n : ℕ) (P : MvPolynomial I ℤ) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val)
      (-homogeneousComponent n (MvPolynomial.map (Int.castRingHom ℝ) (freezePolynomial keep fixed P)))) ≤
      realPolynomialMass (scaleMvPolynomialAxes T (MvPolynomial.map (Int.castRingHom ℝ) P)) := by
  rw [freezePolynomial_map]
  exact normalizedMass_neg_weightedHomogeneousComponent_freeze_le keep T hT
    (fun i => (fixed i : ℝ)) hfixed (fun _ => 1) n (MvPolynomial.map (Int.castRingHom ℝ) P)

theorem normalizedMass_homogeneousComponent_freeze_le_top {I : Type*}
    (keep : I → Prop) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    (fixed : {i // ¬ keep i} → ℝ) (n : ℕ) (P : MvPolynomial I ℝ)
    (hdegree : P.totalDegree ≤ n) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val)
      (homogeneousComponent n (freezePolynomial keep fixed P))) ≤
      realPolynomialMass (scaleMvPolynomialAxes T (homogeneousComponent n P)) := by
  rw [freezePolynomial_top keep fixed hdegree]
  exact normalizedMass_freezePolynomial_le keep T hT 0
    (fun i => by simpa only [Pi.zero_apply, abs_zero] using (hT i.val).le) _

theorem normalizedMass_neg_homogeneousComponent_freeze_le_top {I : Type*}
    (keep : I → Prop) (T : I → ℝ) (hT : ∀ i, 0 < T i)
    (fixed : {i // ¬ keep i} → ℝ) (n : ℕ) (P : MvPolynomial I ℝ)
    (hdegree : P.totalDegree ≤ n) :
    realPolynomialMass (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val)
      (-homogeneousComponent n (freezePolynomial keep fixed P))) ≤
      realPolynomialMass (scaleMvPolynomialAxes T (homogeneousComponent n P)) := by
  rw [scaleMvPolynomialAxes_neg, normalizedPolynomialMass_neg]
  exact normalizedMass_homogeneousComponent_freeze_le_top keep T hT fixed n P hdegree

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.AllocatedExternalLocalChartOrbitValues
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module Submodule BooleanCubeKernel NilpotentLieFiltration NilpotentLieBCHGroup
open scoped Classical TensorProduct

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
    {cost : ℝ} (C : AllocatedExternalLocalChart (E := E) A cost)

namespace AllocatedExternalLocalChart

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s)
    (g : (F.realification.adaptedPolynomialFiltration
      (fullTaggedVariableWeight (X := X) J)).Group)

theorem globalOrbit_chart_values (u : C.Variables → ℤ) :
    F.adaptedPolynomialRealValueHom (fun _ : C.Variables => 1) (fun i => (u i : ℝ))
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
        C.integerChart_support g) =
      F.realification.polynomialOrbitRealEval (fullTaggedVariableWeight J)
        (fun i => (C.chartValues u i : ℝ))
        ((F.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm g) := by
  rw [F.adaptedPolynomialRealValueHom_weightedChart]
  have heval : (fun i => MvPolynomial.eval (fun j => (u j : ℝ))
      (integerSampledRealChart C.integerChart i)) =
      (fun i => (C.chartValues u i : ℝ)) := by
    funext i
    exact integerSampledRealChart_eval C.integerChart u i
  rw [heval]
  rfl

theorem globalOrbit_chart_integer_values (u : C.Variables → ℤ) :
    F.adaptedPolynomialRealValueHom (fun _ : C.Variables => 1) (fun i => (u i : ℝ))
      (F.weightedAdaptedRealChartHom (fullTaggedVariableWeight J)
        (fun _ : C.Variables => 1) (integerSampledRealChart C.integerChart)
        C.integerChart_support g) =
      F.realification.polynomialOrbitEval (fullTaggedVariableWeight J) (C.chartValues u)
        ((F.realification.polynomialOrbitCoordinates (fullTaggedVariableWeight J)).symm g) := by
  simpa only [polynomialOrbitRealEval_integer] using C.globalOrbit_chart_values F g u

end AllocatedExternalLocalChart
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Probability.FullFrozenChartMass
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial VectorPolynomial

theorem aeval_frozen_integer_chart {σ K : Type*}
    (β : σ → MvPolynomial K ℤ)
    (keep : K → Prop) (fixed : {i // ¬keep i} → ℤ)
    (p : MvPolynomial σ ℝ) :
    aeval (integerSampledRealChart (fun z => freezePolynomial keep fixed (β z))) p =
      freezePolynomial keep (fun i => (fixed i : ℝ))
        (aeval (integerSampledRealChart β) p) := by
  have hchart : integerSampledRealChart (fun z => freezePolynomial keep fixed (β z)) =
      fun z => freezePolynomial keep (fun i => (fixed i : ℝ)) (integerSampledRealChart β z) := by
    funext z
    exact integerSampledRealChart_freeze β keep fixed z
  rw [hchart]
  exact (comp_aeval_apply (integerSampledRealChart β)
    (freezePolynomial keep (fun i => (fixed i : ℝ))) p).symm

theorem normalizedMass_aeval_frozen_integer_chart_le {σ K : Type*}
    (β : σ → MvPolynomial K ℤ)
    (keep : K → Prop) (T : K → ℝ) (hT : ∀ i, 0 < T i)
    (fixed : {i // ¬keep i} → ℤ)
    (hfixed : ∀ i, |(fixed i : ℝ)| ≤ T i.val)
    (p : MvPolynomial σ ℝ) :
    realPolynomialMass
      (scaleMvPolynomialAxes (fun i : {i // keep i} => T i.val)
        (aeval (integerSampledRealChart (fun z => freezePolynomial keep fixed (β z))) p)) ≤
      realPolynomialMass
        (scaleMvPolynomialAxes T (aeval (integerSampledRealChart β) p)) := by
  rw [aeval_frozen_integer_chart]
  exact normalizedMass_freezePolynomial_le keep T hT
    (fun i => (fixed i : ℝ)) hfixed _

end Erdos3

end

end OAI
end

