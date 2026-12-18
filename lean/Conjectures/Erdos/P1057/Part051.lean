import Conjectures.Erdos.P1057.Part050

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIShiftComplexWeight (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    (y : TypeIIShiftIndex) : ℂ :=
  (η (typeIIRecoveredE y).toNat (typeIIRecoveredN y).toNat : ℂ) *
    (α y.2.1.1 * conj (α y.2.2.1) * aH y.2.1.2 * conj (aH y.2.2.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_complex_weight_re (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    (y : TypeIIShiftIndex) :
    (typeIIShiftComplexWeight η α aH y).re = typeIIShiftWeight η α aH y := by
  exact Complex.re_ofReal_mul _ _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G] [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type) [∀ k, Fintype (A k)]
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
  (steps : List (Option (H ⊕ K)))
  (allowed : ∀ s, PhysicalSmallBigPath (ell := ell) n shared B A Δ D kbig steps s → Prop)
  (phase : ∀ s, PhysicalSmallBigPath (ell := ell) n shared B A Δ D kbig steps s → ℂ)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Multiplier
variable {S G : Type*} [Fintype S] {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  {J : ℕ} (d : PhysicalSharedLists Ps J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hP hdis in
theorem physical_big_prime_dvd_effective_multiplier (g : G) (p : ↥(P g)) (k : ℤ) :
    (p.val : ℤ) ∣ k * (physicalSharedProduct d : ℕ) ↔ (p.val : ℤ) ∣ k := by
  have hp : Prime (p.val : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hP g p.val p.property)
  have hn : ¬ (p.val : ℤ) ∣ (physicalSharedProduct d : ℕ) := by
    exact_mod_cast physical_big_prime_not_dvd_small_shared hPs hP hdis d g p
  exact hp.dvd_mul.trans (or_iff_left hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hP hdis in
theorem physical_big_prime_not_dvd_effective_multiplier (g : G) (p : ↥(P g)) (k : ℤ)
    (hk : ¬ (p.val : ℤ) ∣ k) :
    ¬ (p.val : ℤ) ∣ k * (physicalSharedProduct d : ℕ) := by
  exact fun h => hk ((physical_big_prime_dvd_effective_multiplier hPs hP hdis d g p k).mp h)
end Multiplier
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {S K V : Type*} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedEffectiveBigPathEquiv (steps : List (Option (V ⊕ K)))
    (x : ProductBoundedOrderedState (fun g => ↥(P g))
      (fun g => UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) (fun _ => J + ell) B) :
    FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) steps x ≃
    FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
      (fun key => physicalFullEdgeD (C key)) steps x :=
  fullPermutationParameterPathEquiv _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    steps x
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_path_action
    (ω : ∀ key, SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C key g)) → PhysicalAuxLabels P (C key) → ℝ)
    (μ : ∀ g, ↥(P g) → ℝ) (q : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
    (steps : List (Option (V ⊕ K)))
    (phase : ∀ x, FullPermutationMixedPath (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) steps x → ℂ)
    (f : ProductBoundedOrderedState (fun g => ↥(P g))
      (fun g => UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) (fun _ => J + ell) B → ℂ) :
    fullPermutationMixedPathAction (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) ω μ q ρ Vb steps phase f =
    fullPermutationMixedPathAction (fun g (p : ↥(P g)) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
      (fun key => physicalFullEdgeD (C key)) ω μ q ρ Vb steps
      (fun x p => phase x ((physicalMixedEffectiveBigPathEquiv hPs hP hdis C d k B steps x).symm p)) f :=
  full_permutation_parameter_path_action _ _ B _ _ _ _ _
    (fun key => funext fun c => funext fun a => funext fun g =>
      physical_mixed_delta_effective_big_step (C key) (d key) (k key) c a g)
    (fun key c a g p => physical_mixed_dilation_divisibility hPs hP hdis (C key) (d key) c a g p)
    ω μ q ρ Vb steps phase f
end Physical
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_factor_eq_mul_one (c L : ℝ) (r jStar p : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) :
    candidateRetainedFactor c L r jStar p x take =
      p * candidateRetainedFactor c L r jStar 1 x take := by
  simp only [candidateRetainedFactor, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFullPAllocationIntegrand (c L q : ℝ) (r jStar : ℕ)
    (R : ℝ) (S : Finset ℕ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) (F : ℕ → ℕ → ℂ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) : ℂ :=
  ∑ p ∈ S, (candidatePWeight c L q p : ℂ) *
    candidateSeparatedAllocationIntegrand c L r jStar R take
      (fun e n => F e (p*n)) ξ
end Bounty
end
section
open Finset Classical
namespace Bounty
section Local
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Local
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
  (initial : (g : Fin N) → Finset (P g))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
  (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
    Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Full
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateBoxRangeQWeight (c L : ℝ) (r jStar : ℕ) (E R : ℝ) (n : ℕ) : ℂ :=
  ∑ x : ∀ slot, candidateQSlotChoices c L r jStar slot,
    if orderedSlotProduct (candidateQSlotChoices c L r jStar) x=n
    then candidateBoxRangeAllocationMass c L r jStar x E R /
      (((r.factorial : ℝ)^(candidateQIndices c L).card : ℝ) : ℂ) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateBoxRangeCoefficient (c L q : ℝ) (r jStar : ℕ) (E R : ℝ) (u : ℕ) : ℂ :=
  candidateBoxRangeQWeight c L r jStar E R
    (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u) *
  (markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
    (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (u : ℤ) : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_Q_error (c L : ℝ) (r jStar : ℕ) (E R : ℝ) (n : ℕ) {err : ℝ}
    (herror : ∀ x, ‖(candidateRangeAllocationMass c L r jStar x E : ℂ) -
      candidateBoxRangeAllocationMass c L r jStar x E R‖ ≤ err) :
    ‖(candidateCompactRangeQWeight c L r jStar E n : ℂ) -
      candidateBoxRangeQWeight c L r jStar E R n‖ ≤ err*candidateQWeight c L r jStar n := by
  have hh := ordered_slot_complex_error_bound (candidateQSlotChoices c L r jStar)
    (show 0 < (r.factorial : ℝ)^(candidateQIndices c L).card by positivity) n
    (fun x => (candidateRangeAllocationMass c L r jStar x E : ℂ))
    (fun x => candidateBoxRangeAllocationMass c L r jStar x E R) herror
  simpa only [candidateCompactRangeQWeight, candidateBoxRangeQWeight, candidateQWeight,
    Complex.ofReal_sum, apply_ite, Complex.ofReal_div, Complex.ofReal_zero] using hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_coefficient_error (c L : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (r jStar : ℕ) (E R : ℝ) (u : ℕ) {err : ℝ}
    (herror : ∀ x, ‖(candidateRangeAllocationMass c L r jStar x E : ℂ) -
      candidateBoxRangeAllocationMass c L r jStar x E R‖ ≤ err) :
    ‖(candidateCompactRangeCoefficient c L q r jStar E u : ℂ) -
      candidateBoxRangeCoefficient c L q r jStar E R u‖ ≤ err*candidateCoefficient c L q r jStar u := by
  have hw := marked_divisor_weight_nonneg (candidatePIndices c L) (candidatePBand (c*L)) hq
    (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1)
    (fun _ _ => sum_nonneg (fun _ _ => by positivity)) (u : ℤ)
  unfold candidateCompactRangeCoefficient candidateBoxRangeCoefficient candidateCoefficient
  rw [Complex.ofReal_mul, ← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
    (candidate_box_Q_error c L r jStar E R _ herror) hw
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_factor_two_log_box {s t : ℝ} (hs : 0 < s)
    (ht : t ∈ Set.Icc s (2 * s)) : Real.log (t / s) ∈ Set.Icc (-1) 1 := by
  have hlo : 1 ≤ t / s := (le_div_iff₀ hs).mpr (by simpa using ht.1)
  have hhi : t / s ≤ 2 := (div_le_iff₀ hs).mpr (by nlinarith [ht.2])
  have hp : 0 < t / s := zero_lt_one.trans_le hlo
  have hlog := Real.log_le_sub_one_of_pos hp
  have hnonneg := Real.log_nonneg hlo
  constructor <;> linarith
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICrossFourierPowers (y : TypeIIShiftIndex)
    (ξ : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  typeIIPhase (2*Real.pi*ξ 0) y.2.1.1 * typeIIPhase (2*Real.pi*ξ 1) y.2.2.1 *
    typeIIPhase (2*Real.pi*ξ 2) y.1.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_fourier_powers_eq (y : TypeIIShiftIndex)
    (hm : 0 < y.2.1.1) (hm' : 0 < y.2.2.1) (hz : 0 < y.1.2)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    typeIICrossFourierPowers y ξ =
      ∏ i, ((![(y.2.1.1:ℝ),(y.2.2.1:ℝ),(y.1.2:ℝ)] : Fin 3 → ℝ) i : ℂ)^
        (((2*Real.pi*ξ i : ℝ):ℂ)*Complex.I) := by
  simp [typeIICrossFourierPowers, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Complex.ofReal_natCast,
    typeIIPhase_eq_cpow _ hm, typeIIPhase_eq_cpow _ hm', typeIIPhase_eq_cpow _ hz]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_sum_norm_sq_of_range (S : Finset ℕ) (f : ℕ → ℂ) {X A : ℝ}
    (hX : 0 ≤ X) (hpos : ∀ n ∈ S, 0 < n) (hupper : ∀ n ∈ S, (n : ℝ) ≤ X)
    (hf : ∀ n ∈ S, ‖f n‖ ≤ A) : ∑ n ∈ S, ‖f n‖ ^ 2 ≤ X * A ^ 2 := by
  have hsub : S ⊆ Icc 1 ⌊X⌋₊ := by
    intro n hn
    exact mem_Icc.mpr ⟨hpos n hn, Nat.le_floor (hupper n hn)⟩
  have hcard : S.card ≤ ⌊X⌋₊ := by simpa using card_le_card hsub
  have hcardR : (S.card : ℝ) ≤ X :=
    (by exact_mod_cast hcard : (S.card : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX)
  calc
    _ ≤ ∑ _n ∈ S, A ^ 2 := sum_le_sum (fun n hn =>
      pow_le_pow_left₀ (norm_nonneg _) (hf n hn) 2)
    _ = (S.card : ℝ) * A ^ 2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_actual_smooth_cauchy (E₀ N₀ M H : Finset ℕ)
    (aE β α aH : ℕ → ℂ) {L E V A B : ℝ}
    (hL : 0 < L) (hE : 0 < E) (hV : 0 < V)
    (he : ∀ e ∈ E₀, E / L ^ 88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ E)
    (hn : ∀ n ∈ N₀, V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * V)
    (haE : ∀ e ∈ E₀, ‖aE e‖ ≤ A) (hβ : ∀ n ∈ N₀, ‖β n‖ ≤ B) :
    let EF := Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊
    let NF := Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊
    let η := fun e n : ℕ => typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
      typeIINMajorant ((n : ℝ) / V)
    ‖∑ e ∈ E₀, ∑ n ∈ N₀, aE e * β n * typeIIInnerSum M H α aH e n‖ ^ 2 ≤
      (2 * E * V * A ^ 2 * B ^ 2) *
        (typeIIDiagonalEnergy EF NF M H η α aH + typeIIOffDiagonalEnergy EF NF M H η α aH) := by
  dsimp only
  let EF := Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊
  let NF := Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊
  let η := fun e n : ℕ => typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
    typeIINMajorant ((n : ℝ) / V)
  have hP : 0 < L ^ 88 := pow_pos hL _
  have hlow : E / (2 * L ^ 88) ≤ E / L ^ 88 :=
    div_le_div_of_nonneg_left hE.le hP (by nlinarith)
  have hEE : E₀ ⊆ EF := by
    intro e he₀
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (hlow.trans (he e he₀).1),
      Nat.le_floor ((he e he₀).2.trans (by linarith))⟩
  have hNN : N₀ ⊆ NF := by
    intro n hn₀
    exact mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith [(hn n hn₀).1]),
      Nat.le_floor (by linarith [(hn n hn₀).2])⟩
  have hEF : ∀ e ∈ EF, 0 < e := by
    intro e heF
    have hlo := (Nat.le_ceil (E / (2 * L ^ 88))).trans
      (by exact_mod_cast (mem_Icc.mp heF).1 : (⌈E / (2 * L ^ 88)⌉₊ : ℝ) ≤ e)
    have hp : (0 : ℝ) < e := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast hp
  have hη : ∀ e ∈ EF, ∀ n ∈ NF, 0 ≤ η e n := by
    intro e _ n _
    exact mul_nonneg (typeII_e_majorant_bounds _ _).1 (typeII_n_majorant_bounds _).1
  have hη₀ : ∀ e ∈ E₀, ∀ n ∈ N₀, 1 ≤ η e n := by
    intro e he₀ n hn₀
    have helo : (L ^ 88)⁻¹ ≤ (e : ℝ) / E := by
      apply (le_div_iff₀ hE).mpr
      calc
        (L ^ 88)⁻¹ * E = E / L ^ 88 := by ring
        _ ≤ e := (he e he₀).1
    have hehi : (e : ℝ) / E ≤ 1 := (div_le_one hE).mpr (he e he₀).2
    have hnlo : 1 ≤ (n : ℝ) / V := (le_div_iff₀ hV).mpr (by simpa using (hn n hn₀).1)
    have hnhi : (n : ℝ) / V ≤ 2 := (div_le_iff₀ hV).mpr (hn n hn₀).2
    have heq := typeII_e_majorant_log_scale_eq_one hL ⟨helo, hehi⟩
    change 1 ≤ typeIIEMajorant (L ^ 88) ((e : ℝ) / E) * typeIINMajorant ((n : ℝ) / V)
    rw [heq, typeII_n_majorant_eq_one ⟨hnlo, hnhi⟩]
    norm_num
  have henergy : 0 ≤ typeIIDiagonalEnergy EF NF M H η α aH +
      typeIIOffDiagonalEnergy EF NF M H η α aH := by
    rw [← typeII_energy_split EF NF M H η α aH hEF]
    exact sum_nonneg (fun e heF => sum_nonneg (fun n hnF =>
      mul_nonneg (hη e heF n hnF) (sq_nonneg _)))
  have hEA := typeII_sum_norm_sq_of_range E₀ aE hE.le
    (fun e he₀ => hEF e (hEE he₀)) (fun e he₀ => (he e he₀).2) haE
  have hNB := typeII_sum_norm_sq_of_range N₀ β (by linarith : 0 ≤ 2 * V)
    (fun n hn₀ => by have hp : (0 : ℝ) < n := hV.trans_le (hn n hn₀).1; exact_mod_cast hp)
    (fun n hn₀ => (hn n hn₀).2) hβ
  have hout : (∑ e ∈ E₀, ‖aE e‖ ^ 2) * (∑ n ∈ N₀, ‖β n‖ ^ 2) ≤
      2 * E * V * A ^ 2 * B ^ 2 := by
    calc
      _ ≤ (E * A ^ 2) * ((2 * V) * B ^ 2) :=
        mul_le_mul hEA hNB (by positivity) (by positivity)
      _ = 2 * E * V * A ^ 2 * B ^ 2 := by ring
  exact (typeII_cauchy_enlarged_majorant E₀ N₀ EF NF M H aE β α aH η
    hEE hNN hEF hη hη₀).trans (mul_le_mul_of_nonneg_right hout henergy)
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateMixedFourierVariation (c L : ℝ) (r jStar : ℕ)
    (B R T : ℝ) : ℝ :=
  (∫ ν in {ν : ℝ | ‖ν‖ ≤ T}, ‖typeIIWindowFourier (L^B) ν‖) *
    ∑ take ∈ (univ : Finset (Fin ((candidateQIndices c L).card*r) → Bool)).filter
      (fun take => ∀ i, candidateAllocationActive c L r jStar i = false → take i = false),
      ∫ ξ, ‖activeAllocationFourierWeight (candidateAllocationRadius r)
        (candidateAllocationActive c L r jStar) take ξ‖
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) R
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_mixed_fourier_variation_bound {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (r : ℕ) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (R T : ℝ),
      candidateMixedFourierVariation c L r jStar B R T ≤ L^Cf := by
  obtain ⟨C,hC,hCl1⟩ := typeII_cutoff_fourier_l1_bound (candidateAllocationRadius r)
  have h2C : 1 ≤ 2*C := by linarith
  obtain ⟨H,hH,hwin⟩ := typeII_window_fourier_polynomial_cost hB
  refine ⟨H+candidateSlotCostExponent r (2*C),
    (add_pos_of_pos_of_nonneg) hH (candidate_slot_cost_exponent_nonneg r h2C),?_⟩
  filter_upwards [hwin, eventually_candidate_slot_power_le_rpow hc h2C r,
    eventually_gt_atTop (0 : ℝ)] with L hwinL hslotL hL
  intro jStar R T
  have hw : (∫ ν in {ν : ℝ | ‖ν‖ ≤ T}, ‖typeIIWindowFourier (L^B) ν‖) ≤ L^H := by
    exact (setIntegral_le_integral (typeII_window_fourier_integrable (L^B)).norm
      (Filter.Eventually.of_forall (fun ν => norm_nonneg _))).trans hwinL
  have hs := (active_allocation_all_patterns_variation (candidateAllocationRadius r) C R
    hC hCl1 (candidateAllocationActive c L r jStar)).trans hslotL
  unfold candidateMixedFourierVariation
  calc
    _ ≤ L^H*L^candidateSlotCostExponent r (2*C) :=
      mul_le_mul hw hs
        (sum_nonneg (fun take ht => integral_nonneg (fun ξ => norm_nonneg _)))
        (rpow_nonneg hL.le _)
    _ = _ := (rpow_add hL _ _).symm
end Bounty
end
section
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_stage_history_iff (u : Fin steps.length) :
    birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
      (fullMixedCommonPathHistory n S B A Δ D steps s p history (u.val + 1)) code ↔
    birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i)) code := by
  apply birth_forest_stage_congr _ (full_mixed_common_index_stage_monotone M B steps)
  intro i hi
  exact if_pos hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_compatible_iff_history_stages
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i))
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i)) code ↔
    ∀ u : Fin steps.length, birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
      (fullMixedCommonPathHistory n S B A Δ D steps s p history (u.val + 1)) code := by
  change birthForestCompatible
    (fun i => (fullMixedCommonBirthLabel n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i)).isSome = true) _ _ ↔ _
  rw [birth_forest_compatible_iff_event_stages (fullMixedCommonIndexStage M B steps) code hcode]
  exact forall_congr' fun u => (full_mixed_common_forest_stage_history_iff n S B A Δ D steps s p history code u).symm
end History
end Bounty
end
section
open Finset Classical
namespace Bounty
variable {J K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonBirthGroup : FullMixedCommonBirthAddress M B steps → Fin N
  | .inl a => a.1
  | .inr a => a.2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonSelectedCount
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (u : Fin steps.length) (g : Fin N) : ℕ :=
  (univ.filter (fun i => fullMixedCommonIndexStage M B steps i = u.succ ∧
    fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps i) = g ∧ code i ≠ none)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_selected_count_sum
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    (∑ u, ∑ g, fullMixedCommonSelectedCount M B steps code u g) = birthForestRank code := by
  have h := forest_rank_partition code (fullMixedCommonIndexStage M B steps)
    (fun i => fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps i))
  rw [Fin.sum_univ_succ] at h
  have hz : ∀ g : Fin N,
      (univ.filter (fun i => fullMixedCommonIndexStage M B steps i = 0 ∧
        fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps i) = g ∧ code i ≠ none)).card = 0 := by
    intro g
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm := (mem_filter.mp hi).2
    exact hm.2.2 (hcode i hm.1)
  simp only [hz, sum_const_zero, zero_add] at h
  exact h
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_sparse_unit_interval_suprema (indices : Finset ℤ)
    (a b : ℕ) (c : ℕ → ℂ) (N : ℕ) {l r U : ℝ}
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2 * U)
    (hleft : ∀ j ∈ indices, l ≤ (j : ℝ))
    (hright : ∀ j ∈ indices, (j : ℝ) + 1 ≤ r) (hwidth : r - l ≤ N) :
    (∑ j ∈ indices, unitIntervalEnergySup
      (fun t => ∑ n ∈ Finset.Icc a b, c n *
        Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)) j) ≤
      (3 * (24 * Real.pi * U) * (1 + 2 * (1 + Real.log N)) +
        (indices.card : ℝ) * (216 * Real.sqrt N)) *
        ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 := by
  apply sparse_dirichlet_unit_interval_suprema indices (Finset.Icc a b) c N
    (by positivity) (by positivity) hleft hright hwidth
  intro z hz
  simpa only [mul_comm] using logarithmic_sparse_gram_kernel a b U N z hU ha hb hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_sparse_interval_energy_bound (indices : Finset ℤ)
    (a b : ℕ) (c : ℕ → ℂ) (N : ℕ) {l r U V : ℝ}
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2 * U)
    (hleft : ∀ j ∈ indices, l ≤ (j : ℝ))
    (hright : ∀ j ∈ indices, (j : ℝ) + 1 ≤ r) (hwidth : r - l ≤ N)
    (hcard : (indices.card : ℝ) * (216 * Real.sqrt N) ≤ U)
    (henergy : (∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2) ≤ V / U) :
    (∑ j ∈ indices, unitIntervalEnergySup
      (fun t => ∑ n ∈ Finset.Icc a b, c n *
        Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)) j) ≤
      (72 * Real.pi * (1 + 2 * (1 + Real.log N)) + 1) * V := by
  have hU0 : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hlog := Real.log_natCast_nonneg N
  have hc0 : 0 ≤ ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  calc
    _ ≤ (3 * (24 * Real.pi * U) * (1 + 2 * (1 + Real.log N)) +
        (indices.card : ℝ) * (216 * Real.sqrt N)) * ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 :=
      logarithmic_sparse_unit_interval_suprema indices a b c N hU ha hb hleft hright hwidth
    _ ≤ (3 * (24 * Real.pi * U) * (1 + 2 * (1 + Real.log N)) + U) *
        ∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hcard) hc0
    _ ≤ (3 * (24 * Real.pi * U) * (1 + 2 * (1 + Real.log N)) + U) * (V / U) :=
      mul_le_mul_of_nonneg_left henergy (by positivity)
    _ = _ := by field_simp; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_uniform_affine_logarithmic_phase (K : ℕ) (C ε : ℝ)
    (hK : 2 ≤ K) (hC : 1 ≤ C) (hε : 0 < ε) (hεhalf : ε ≤ 1/2) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ N : ℝ in atTop, ∀ (q c u : ℝ) (a b : ℤ),
      0 < q → u ≠ 0 → |u| ≤ N^((K : ℝ)-ε) →
      N ≤ (a : ℝ)+c/q → (b : ℝ)+1+c/q ≤ C*N →
      ‖∑ n ∈ Icc a b, Complex.exp (((u*Real.log (q*(n : ℝ)+c) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*N*(1/|u|+N^(-(ε/((K : ℝ)*(2:ℝ)^(K-1))))) := by
  obtain ⟨D,hD,hbound⟩ := exists_uniform_affine_logarithmic_phase_bound K C hK hC
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hθ : 0 < ε/(2*(K : ℝ)) := by positivity
  refine ⟨D,hD,?_⟩
  filter_upwards [eventually_gt_atTop (1 : ℝ),eventually_ge_atTop ((K : ℝ)^2),
    (tendsto_rpow_atTop hθ).eventually (eventually_ge_atTop (2 : ℝ))]
    with N hN hKN hpow
  intro q c u a b hq hu huK ha hb
  exact hbound N ε q c u a b hN hε hεhalf hKN hpow hq hu huK ha hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_long_affine_logarithmic_phase (τ C : ℝ) (hτ : 0 < τ) (hC : 1 ≤ C) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ N : ℝ in atTop,
      ∀ (x q c u : ℝ) (a b : ℤ),
      1 ≤ x → x^(τ/2) ≤ N → 0 < q → u ≠ 0 → |u| ≤ x^2 →
      N ≤ (a : ℝ)+c/q → (b : ℝ)+1+c/q ≤ C*N →
      ‖∑ n ∈ Icc a b, Complex.exp (((u*Real.log (q*(n : ℝ)+c) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*N*(1/|u|+N^(-δ)) := by
  let K := Nat.ceil (4/τ)+3
  have hK : 2 ≤ K := by dsimp [K]; omega
  have hKR : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKτ : 4/τ+1 ≤ (K : ℝ) := by
    have hc := Nat.le_ceil (4/τ)
    dsimp [K]
    push_cast
    linarith
  obtain ⟨D,hD,hbound⟩ := eventually_uniform_affine_logarithmic_phase K C (1/10)
    hK hC (by norm_num) (by norm_num)
  refine ⟨(1/10)/((K : ℝ)*(2:ℝ)^(K-1)),D,by positivity,hD,?_⟩
  filter_upwards [hbound] with N hb
  intro x q c u a b hx hxN hq hu hux ha hb'
  apply hb q c u a b hq hu _ ha hb'
  exact hux.trans (long_frequency_upper_power K x N τ (1/10) hx hτ (by norm_num) hxN hKτ)
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSelectedResidualCoefficient
    (c L q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (t u : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
    (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
      (fun g : big => u g.val) → ℂ) (κ θ : ℕ → ℂ) (n : ℕ) : ℂ :=
  selectedMarkedWeight (fun g : candidatePIndices c L => candidatePBand (c*L) g.val)
    ((candidatePIndices c L).biUnion (candidatePBand (c*L))) q
    (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) t u big b κ n *
    conj (candidateResidualPrimeCoefficient c L r jStar hr hj take hkeep
      (candidateAllocationFourierTwist c L r jStar take ξ)
      (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) n)) * θ n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_selected_residual_power_bound {c q : ℝ}
    (hc : 0 < c) (hq0 : 0 ≤ q) (hq1 : q < 1) (T : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ B : ℝ,
      ∀ (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
      (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (hkeep : take ((candidateAllocationOrder c L r).symm
        (candidateRoughSlot c L r jStar hr hj)) = false)
      (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
      (t u : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
      (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
        (fun g : big => u g.val) → ℂ) (κ θ : ℕ → ℂ),
      (∀ g, t g ≤ T) → (∀ l, ‖b l‖ ≤ L^B) →
      (∀ d, ‖κ d‖ ≤ 1) → (∀ n, ‖θ n‖ ≤ 1) → ∀ n : ℕ,
      ‖candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        t u big b κ θ n‖ ≤ L^(C+B) := by
  obtain ⟨v,V,hv,_,hpool⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨(2/(5*Real.log 2))*Real.log (markedDivisorBound q v T),
    mul_nonneg (by positivity) (Real.log_nonneg (one_le_markedDivisorBound q v T)), ?_⟩
  filter_upwards [hpool] with L hp
  rcases hp with ⟨hL,_,_,hcard,_,hdata⟩
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  intro B r jStar hr hj take hkeep ξ t u big b κ θ ht hb hκ hθ n
  have hw := selected_marked_weight_norm_le_rpow
    (fun g : candidatePIndices c L => candidatePBand (c*L) g.val)
    ((candidatePIndices c L).biUnion (candidatePBand (c*L))) hq0 hq1 hv hLpos
    (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) t u T big
    (fun g => (hdata g.val g.property).1) ht (by simpa using hcard) b hb κ hκ n
  have hr' := norm_candidate_residual_prime_coefficient_le_one
    (mul_nonneg hc.le hLpos.le) hr hj take hkeep
    (candidateAllocationFourierTwist c L r jStar take ξ) (by
      intro slot p hp
      exact (candidate_allocation_fourier_twist_norm c L r jStar take ξ slot
        (Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar slot hp))).le)
    (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) n)
  rw [candidateSelectedResidualCoefficient,norm_mul,norm_mul,Complex.norm_conj]
  calc
    _ ≤ (L^((2/(5*Real.log 2))*Real.log (markedDivisorBound q v T)+B)*1)*1 :=
      mul_le_mul (mul_le_mul hw hr' (norm_nonneg _) (Real.rpow_nonneg hLpos.le _))
        (hθ n) (norm_nonneg _) (by positivity)
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_mul_left {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ)
    (c : ℂ) (b : GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t n (fun L => c * b L) =
      c * groupMarkedAverage P t n b := by
  unfold groupMarkedAverage
  rw [← mul_sum]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem completion_marked_pair_sum_eq_average {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (q : ℝ) (V : G → ℝ) (w z : ℤ)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ) :
    (physicalCompletionMass V C ell : ℂ) ^ 2 *
      (∑ u : GroupMarkedLists P (fun g => ell + (C g).card),
      ∑ v : GroupMarkedLists P (fun g => ell + (C g).card),
        (groupMarkedVertexWeight P q (fun g => ell + (C g).card) w u : ℂ) *
        (groupMarkedVertexWeight P q (fun g => ell + (C g).card) z v : ℂ) * b u v) =
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) w : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) z : ℂ) *
      groupMarkedAverage P (fun g => ell + (C g).card) w
        (fun u => groupMarkedAverage P (fun g => ell + (C g).card) z (b u)) := by
  calc
    _ = (physicalCompletionMass V C ell : ℂ) *
        ∑ u : GroupMarkedLists P (fun g => ell + (C g).card),
          (groupMarkedVertexWeight P q (fun g => ell + (C g).card) w u : ℂ) *
          ((physicalCompletionMass V C ell : ℂ) *
            ∑ v : GroupMarkedLists P (fun g => ell + (C g).card),
              (groupMarkedVertexWeight P q (fun g => ell + (C g).card) z v : ℂ) * b u v) := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      ring
    _ = (physicalCompletionMass V C ell : ℂ) *
        ∑ u : GroupMarkedLists P (fun g => ell + (C g).card),
          (groupMarkedVertexWeight P q (fun g => ell + (C g).card) w u : ℂ) *
          ((markedDivisorWeight univ P q V (fun g => ell + (C g).card) z : ℂ) *
            groupMarkedAverage P (fun g => ell + (C g).card) z (b u)) := by
      simp only [completion_marked_vertex_sum_eq_average]
    _ = _ := by
      rw [completion_marked_vertex_sum_eq_average, group_marked_average_mul_left]
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_shared_constant_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (V : G → ℝ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (u v : GroupMarkedLists P (fun g => ell + (C g).card))
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    (hu : ∀ g i, (u g i).val ∣ w) (hv : ∀ g i, (v g i).val ∣ z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (c : ℂ) :
    ‖(∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
      if physicalRawCutGood C u v s then
        if ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z
          then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * c else 0
      else 0) - c‖ ≤
      (∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) * ‖c‖ := by
  rw [physical_cut_avoiding_mean_eq_shared_good_mean C hprime u v aux hw hz hu hv]
  exact (by
    have he := finite_constant_restriction_error
      (S := PhysicalAuxLabels P (fun g => univ \ C g))
      (fun s => physicalAuxMass V (fun g => univ \ C g) s)
      (fun s => physical_aux_mass_nonneg V _ (fun g => (hV g).le) s)
      (physical_aux_mass_sum V _ hV hMass)
      (physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z)) c
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg c)
    refine le_trans ?_ (physical_shared_draw_endpoint_bad_mass V C hV hMass aux hw hz hPmin hp)
    apply le_of_eq
    apply sum_congr rfl
    intro s _
    by_cases hs : ¬physicalSharedDrawGood C (fun g => physicalSharedForbidden C aux g w z) s
    · simp only [if_pos hs]
    · simp only [if_neg hs]
  )
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_sub {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) (a b : GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t n (fun L => a L - b L) =
      groupMarkedAverage P t n a - groupMarkedAverage P t n b := by
  unfold groupMarkedAverage
  rw [sum_sub_distrib, mul_sub]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_pair_average_norm_le {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (w z : ℤ)
    (b : GroupMarkedLists P t → GroupMarkedLists P t → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ (u : GroupMarkedListsAt P t w) (v : GroupMarkedListsAt P t z),
      ‖b u.val v.val‖ ≤ H) :
    ‖groupMarkedAverage P t w (fun u => groupMarkedAverage P t z (b u))‖ ≤ H := by
  apply group_marked_average_norm_le P t w _ hH
  intro u
  exact group_marked_average_norm_le P t z (b u.val) hH (hb u)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_rough_slot_allocation_twist_eq_one (c L : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) (n : ℕ) :
    candidateAllocationFourierTwist c L r jStar take ξ
      (candidateRoughSlot c L r jStar hr hj) n = 1 := by
  have ha : candidateAllocationActive c L r jStar ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false := by
    simp only [candidateAllocationActive,Equiv.apply_symm_apply,candidateRoughSlot,
      and_self,not_true_eq_false,decide_false]
  unfold candidateAllocationFourierTwist
  rw [active_allocation_inactive_frequency_zero _ _ _ _ _ ha hkeep]
  simp
end Bounty
end
section
open MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_local_fourier_of_mellin {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c)
    (A B : ℝ) :
    ∃ D : ℝ, A < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y H : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (N : ℕ),
      Real.exp (b*L) ≤ Y → 1 ≤ H → H ≤ Real.exp ((b/2)*L) →
      (∀ n ∈ S, Y/8 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 64*Y) →
      (∀ n ∈ S, n ≤ N) → (N:ℝ) ≤ c*Y → Real.log N ≤ c*L →
      (∑ n ∈ S, ‖a n‖^2) ≤ Y*L^B →
      (∫ t in {t : ℝ | |t| ≤ L*Y/H}, ‖localMellinPolynomial S a t‖^2) ≤ Y^2*L^(-D) →
      (∫ β in {β : ℝ | |β| ≤ 1/H}, ‖localAdditivePolynomial S a β‖^2) ≤ Y*L^(-A) := by
  obtain ⟨j,hj,htail⟩ := eventually_local_mellin_geometric_truncation hc B (A+1)
  obtain ⟨Cj,Cerr,hCj,hCerr,hwide⟩ := exists_wide_local_fourier_mellin_energy_constants hj
  refine ⟨A+1,by linarith,?_⟩
  filter_upwards [htail, eventually_local_scale_error hb hCerr.le A B,
    eventually_ge_atTop (1:ℝ), eventually_ge_atTop (4*Cj)] with L htail hscale hL hLC
  intro Y H S a N hY hH hHu hS hNS hN hlog hE hlow
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hY
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hh : 0 < H/Y := div_pos hHp hYp
  have hinv : (H/Y)⁻¹ ≤ Y := by
    rw [inv_div]
    exact div_le_self hYp.le hH
  have hSN : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N := by
    intro n hn
    have hnpos : 0 < (n:ℝ) := (by positivity : 0 < Y/8).trans_le (hS n hn).1
    exact ⟨by exact_mod_cast hnpos,hNS n hn⟩
  obtain ⟨hsmall,herror⟩ := hscale Y H (∑ n ∈ S, ‖a n‖^2) hY hH hHu hE
  have ht := htail Y (H/Y) S a N hYp hh hinv hSN hN hlog hE
  have hcut : L/(H/Y) = L*Y/H := by field_simp
  rw [hcut] at ht
  have hI : (∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
      2*Y^2*L^(-(A+1)) := by linarith
  have hcoef : 2*Cj*L^(-(A+1)) ≤ L^(-A)/2 := by
    rw [show -(A+1) = -A-1 by ring, Real.rpow_sub hLp, Real.rpow_one]
    have hp := mul_le_mul_of_nonneg_right hLC (Real.rpow_pos_of_pos hLp (-A)).le
    calc
      2*Cj*(L^(-A)/L) = (2*Cj*L^(-A))/L := by ring
      _ ≤ L^(-A)/2 := (div_le_iff₀ hLp).2 (by nlinarith)
  calc
    _ ≤ (Cj/Y)*(∫ t : ℝ, (1+|(H/Y)*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) +
        Cerr*(H/Y)^2*(∑ n ∈ S, ‖a n‖^2) := hwide S a Y H hYp hH hsmall hS
    _ ≤ (Cj/Y)*(2*Y^2*L^(-(A+1)))+Y*L^(-A)/2 := by
      exact Erdos1057Adapter.rootAddLeAdd (mul_le_mul_of_nonneg_left hI (by positivity)) herror
    _ = Y*(2*Cj*L^(-(A+1)))+Y*L^(-A)/2 := by field_simp
    _ ≤ Y*(L^(-A)/2)+Y*L^(-A)/2 := by
      exact Erdos1057Adapter.rootAddLeAdd (mul_le_mul_of_nonneg_left hcoef hYp.le) le_rfl
    _ = _ := by ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateShiftedRoughMass (c L q : ℝ) (r jStar : ℕ) (z : ℝ) : ℝ :=
  ∑ u ∈ shiftedRoughSet (arithmeticProductWindow 1 (Real.exp L)) z,
    candidateCoefficient c L q r jStar u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_shifted_rough_mass_estimate (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q b : ℝ) (r h : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ) * (r : ℝ) * c = 1 →
      0 < b → 1 ≤ h → Even h → b * (4 * (h : ℝ) + 2) < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        |candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
            candidateCoefficientWindowMass c L q r jStar *
              shiftedPrimeAvoidanceProduct (Real.exp (b * L))| ≤
          candidateCoefficientWindowMass c L q r jStar *
            shiftedPrimeAvoidanceProduct (Real.exp (b * L)) *
            (K * Real.exp (-(h : ℝ)) + L^(-16 : ℝ)) := by
  obtain ⟨K, hK, hsieve⟩ := exists_shifted_totient_rough_sieve
  refine ⟨K, hK, ?_⟩
  intro c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  let theta : ℝ := (b * (4 * (h : ℝ) + 2) + 1/2) / 2
  have htheta : theta < 1/2 := by dsimp [theta]; linarith only [hlevel]
  obtain ⟨J, hdist⟩ := exists_candidate_relative_typeI_remainder_power_bound
    hZ hc hr hq0 hq1 hcenter htheta (18 : ℝ)
  refine ⟨J, ?_⟩
  intro jStar hj
  filter_upwards [hdist jStar hj, eventually_candidate_midpoint_sieve_scale hb h hlevel,
    eventually_shifted_avoidance_absorbs_power hb (1 + 16 * primeEulerProductUpperConstant)
      (by positivity [primeEulerProductUpperConstant_pos])]
    with L hd hscale habs
  let N : ℕ := ⌊Real.exp (theta * L)⌋₊
  have hN : (N : ℝ) ≤ Real.exp (theta * L) := Nat.floor_le (Real.exp_pos _).le
  have hXA : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hsub : blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
      ((Real.exp (b * L))^(4 * (h : ℝ) + 2)) ⊆ oddSquarefreeModuli N := by
    apply odd_sieve_moduli_subset
    · intro p hp
      exact small_prime_pool_prime (mem_of_mem_erase hp)
    · intro p hp
      exact (mem_erase.mp hp).1
    · exact hscale.2.1
  have herror : (∑ d ∈ blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
        ((Real.exp (b * L))^(4 * (h : ℝ) + 2)),
        |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) d|) ≤
      candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ) := by
    calc
      _ ≤ ∑ d ∈ oddSquarefreeModuli N,
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d| :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
      _ ≤ candidateCoefficientWindowMass c L q r jStar *
          (L^(-18 : ℝ) + (16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := hd N hN
      _ = candidateCoefficientWindowMass c L q r jStar *
          ((1 + 16 * primeEulerProductUpperConstant) * L^(-18 : ℝ)) := by ring
      _ ≤ candidateCoefficientWindowMass c L q r jStar *
          (shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ)) :=
        mul_le_mul_of_nonneg_left habs hXA
      _ = _ := by ring
  have hs := hsieve (arithmeticProductWindow 1 (Real.exp L))
    (candidateCoefficient c L q r jStar) hscale.1 hh heven
    (fun u _ => candidate_coefficient_nonneg c L hq0 r jStar u)
  change |candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
      candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L))| ≤
    candidateCoefficientWindowMass c L q r jStar *
      shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) + _ at hs
  calc
    _ ≤ candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) +
        ∑ d ∈ blockSieveModuli ((primeBand 0 (Real.exp (b * L))).erase 2)
          ((Real.exp (b * L))^(4 * (h : ℝ) + 2)),
          |shiftedTotientSieveRemainder (arithmeticProductWindow 1 (Real.exp L))
            (candidateCoefficient c L q r jStar) d| := hs
    _ ≤ candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * K * Real.exp (-(h : ℝ)) +
        candidateCoefficientWindowMass c L q r jStar *
          shiftedPrimeAvoidanceProduct (Real.exp (b * L)) * L^(-16 : ℝ) :=
      (add_le_add) le_rfl herror
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
end ResiduePath
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigPrimeProbeSlots {G : Type*} {J ell : ℕ}
    (probes : G → Finset (Fin J)) (g : G) : Finset (PhysicalSlots J ell) :=
  (probes g).map (Function.Embedding.inl (β := Fin ell))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RepeatedBigPrimePatternPair {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) :=
  ↥(cleanNonemptySubsets (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes))) ×
    ↥(cleanNonemptySubsets (t.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RepeatedBigPrimePatternIndex {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) :=
  Unit ⊕ RepeatedBigPrimePatternPair (ell := ell) probes r t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_pair_valid {G : Type*} [Fintype G] [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t) :
    ab.1.val ⊆ repeatedBigFlatActive J ell ∧
      ab.2.val ⊆ repeatedBigFlatActive J ell ∧ Disjoint ab.1.val ab.2.val := by
  have hsub (u : Finset G) :
      u.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes) ⊆ repeatedBigFlatActive J ell := by
    rintro ⟨g, i⟩ hi
    rcases mem_map.mp (mem_sigma.mp hi).2 with ⟨j, _, rfl⟩
    exact repeatedBigFlatActive_mem_inl J ell g j
  have ha := ((clean_mem_nonempty_subsets _ _).mp ab.1.property).2
  have hb := ((clean_mem_nonempty_subsets _ _).mp ab.2.property).2
  refine ⟨ha.trans (hsub r), hb.trans (hsub t), ?_⟩
  apply disjoint_left.mpr
  intro i hi hj
  exact disjoint_left.mp hrt (mem_sigma.mp (ha hi)).1 (mem_sigma.mp (hb hj)).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternCut {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) :
    RepeatedBigPrimePatternIndex (ell := ell) probes r t → G → Finset (Fin J)
  | .inl _ => fun _ => ∅
  | .inr ab => repeatedBigAuxCut ab.1.val ab.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternWeight {G : Type*} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) :
    RepeatedBigPrimePatternIndex (ell := ell) probes r t → ℂ
  | .inl _ => 1
  | .inr ab => -(-1 : ℂ) ^ (ab.1.val.card + ab.2.val.card)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternKernel {G : Type*}
    [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ) :
    ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      RepeatedBigLists P J ell → RepeatedBigLists P J ell →
        PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i) → ℂ
  | .inl _ => fun _ _ _ => 1
  | .inr ab =>
      let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
      repeatedBigPrimeCoefficient P V ab.1.val ab.2.val
        (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2
        Q h (kept ab.1.val) (kept ab.2.val)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {J ell : ℕ}
  (P : G → Finset ℕ)
  (V : G → ℝ)
  (probes : G → Finset (Fin J))
  (r t : Finset G)
  (hrt : Disjoint r t)
  (Q : ℕ)
  (h : ℝ)
  (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
  (ζ Θ : ℝ)
  (source target : RepeatedBigLists P J ell)
include G sharedInstance1 sharedInstance2 J ell P V probes r t hrt Q h kept ζ Θ source target
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_raw_row  :
    (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())),
      repeatedBigPrimePatternWeight (ell := ell) probes r t (.inl ()) *
        repeatedBigUnbannedKernel V (fun _ _ => 1)
          (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) ζ
          (repeatedBigPrimePatternKernel P V probes r t hrt Q h kept (.inl ())) aux source target *
        physicalReturnPhase Θ
          (repeatedBigD (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) source aux)) =
      repeatedBigPrimeRawRow P V ζ Θ source target := by
  simp only [repeatedBigPrimePatternWeight, one_mul]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_pair_row
    (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t) :
    (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
      repeatedBigPrimePatternWeight probes r t (.inr ab) *
        repeatedBigUnbannedKernel V (fun _ _ => 1)
          (repeatedBigPrimePatternCut probes r t (.inr ab)) ζ
          (repeatedBigPrimePatternKernel P V probes r t hrt Q h kept (.inr ab)) aux source target *
        physicalReturnPhase Θ
          (repeatedBigD (repeatedBigPrimePatternCut probes r t (.inr ab)) source aux)) =
      -(-1 : ℂ) ^ (ab.1.val.card + ab.2.val.card) *
        repeatedBigPrimeComparisonRow P V ab.1.val ab.2.val Q h kept kept ζ Θ source target := by
  have hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
  rw [repeatedBigPrimeComparisonRow_eq P V ab.1.val ab.2.val hv.1 hv.2.1 hv.2.2]
  change (∑ aux, -(-1 : ℂ) ^ (ab.1.val.card + ab.2.val.card) * _ * _) =
    -(-1 : ℂ) ^ (ab.1.val.card + ab.2.val.card) * (∑ aux, _ * _)
  rw [mul_sum]
  apply sum_congr rfl
  intro aux haux
  dsimp only [repeatedBigPrimePatternCut, repeatedBigPrimePatternKernel]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_family_kernel  :
    (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
        repeatedBigPrimePatternWeight probes r t i *
          repeatedBigUnbannedKernel V (fun _ _ => 1)
            (repeatedBigPrimePatternCut probes r t i) ζ
            (repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i) aux source target *
          physicalReturnPhase Θ (repeatedBigD (repeatedBigPrimePatternCut probes r t i) source aux)) =
      repeatedBigPrimeDifferenceKernel P V probes r t Q h kept ζ Θ source target := by
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, repeated_big_prime_pattern_raw_row,
    repeated_big_prime_pattern_pair_row]
  rw [Fintype.sum_prod_type]
  simp only [repeatedBigPrimeDifferenceKernel, Pi.sub_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [sub_eq_add_neg]
  congr 1
  simp only [neg_mul, ← sum_neg_distrib]
  let As := cleanNonemptySubsets (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes))
  let Bs := cleanNonemptySubsets (t.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes))
  let F := fun a b : Finset (RepeatedBigFlatIndex G J ell) =>
    -((-1 : ℂ) ^ (a.card + b.card) *
      repeatedBigPrimeComparisonRow P V a b Q h kept kept ζ Θ source target)
  change (∑ a : As, ∑ b : Bs, F a.val b.val) = ∑ a ∈ As, ∑ b ∈ Bs, F a b
  calc
    _ = ∑ a : As, ∑ b ∈ Bs, F a.val b := by
      apply sum_congr rfl
      intro a ha
      exact sum_coe_sort Bs (F a.val)
    _ = _ := sum_coe_sort As (fun a => ∑ b ∈ Bs, F a b)
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oddMaskedPairBox (a b c d m : ℕ) (W z : ℝ) (A : Finset ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (pairSieveBaseBox a b c d m).filter (fun v =>
    (∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) ∧
    (∀ p ∈ primeBand 0 z, p ≠ 2 → ¬p ∣ m → p ∉ A → (v.1*v.2) % p ≠ 1 % p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_masked_pair_box_subset (a b c d m : ℕ) (W z : ℝ)
    (hW : 0 ≤ W) (hWz : W ≤ z) (A : Finset ℕ) :
    oddMaskedPairBox a b c d m W z A ⊆
      pairSieveAvoidance a b c d m (maskedPairPrimes m z)
        (maskedPairRoughFlag W) (maskedPairBannedFlag A) := by
  classical
  have hz := hW.trans hWz
  intro v hv
  obtain ⟨hvbase, hvrough, hvban⟩ := mem_filter.mp hv
  apply mem_filter.mpr
  refine ⟨hvbase, ?_⟩
  intro p hp hbad
  obtain ⟨hprime, hpz, hp2, hpm⟩ := (mem_masked_pair_primes hz).mp hp
  rcases hbad with ⟨hr, hzero⟩ | ⟨hb, hone⟩
  · have hpW : (p : ℝ) ≤ W := by simpa [maskedPairRoughFlag] using hr
    exact hvrough p ((mem_primeBand_iff le_rfl hW p).mpr
      ⟨hprime, Nat.cast_pos.mpr hprime.pos, hpW⟩) (Nat.dvd_of_mod_eq_zero hzero)
  · have hpA : p ∉ A := by simpa [maskedPairBannedFlag] using hb
    exact hvban p ((mem_primeBand_iff le_rfl hz p).mpr
      ⟨hprime, Nat.cast_pos.mpr hprime.pos, hpz⟩) hp2 hpm hpA hone
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_odd_masked_pair_box_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ) (a b c d m : ℕ) [NeZero m]
      (W z : ℝ) (A : Finset ℕ),
      1 ≤ L → (m : ℝ) ≤ Real.exp L →
      (∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ)) →
      a ≤ b → c ≤ d → 0 ≤ W → W ≤ z → 1 < z →
      (∀ p ∈ A, 2 ≤ p) →
      ((oddMaskedPairBox a b c d m W z A).card : ℝ) ≤
        K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
          (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
          (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
          (∏ p ∈ A, (1 - 1/(p : ℝ))⁻¹) +
        ((m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2) := by
  classical
  obtain ⟨K, hK, hb⟩ := exists_finite_pair_sieve_product_upper
  refine ⟨K*(8*Real.exp 12), by positivity, ?_⟩
  intro L a b c d m hm W z A hL hmL hmin hab hcd hW hWz hz hA
  have hprop := fun (p : ℕ) (hp : p ∈ maskedPairPrimes m z) =>
    (mem_masked_pair_primes (zero_lt_one.trans hz).le).mp hp
  have hprime : ∀ p ∈ maskedPairPrimes m z, p.Prime := fun p hp => (hprop p hp).1
  have h3 : ∀ p ∈ maskedPairPrimes m z, 3 ≤ p := by
    intro p hp
    have h2 := (hprime p hp).two_le
    have hn := (hprop p hp).2.2.1
    omega
  have h := hb a b c d m (maskedPairPrimes m z) (maskedPairRoughFlag W) (maskedPairBannedFlag A)
    hab hcd hz hprime h3 (fun p hp => (hprop p hp).2.2.2) (fun p hp => (hprop p hp).2.1)
  have hrf : (maskedPairPrimes m z).filter (fun p => maskedPairRoughFlag W p = true) =
      maskedPairRoughPrimes m W z := by ext p; simp [maskedPairRoughPrimes, maskedPairRoughFlag]
  have hbf : (maskedPairPrimes m z).filter (fun p => maskedPairBannedFlag A p = true) =
      maskedPairBannedPrimes m z A := by ext p; simp [maskedPairBannedPrimes, maskedPairBannedFlag]
  rw [hrf, hbf] at h
  have hcard : ((oddMaskedPairBox a b c d m W z A).card : ℝ) ≤
      ((pairSieveAvoidance a b c d m (maskedPairPrimes m z)
        (maskedPairRoughFlag W) (maskedPairBannedFlag A)).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card (odd_masked_pair_box_subset a b c d m W z hW hWz A))
  have hX : 0 ≤ (b : ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hY : 0 ≤ (d : ℝ)-c := sub_nonneg.mpr (Nat.cast_le.mpr hcd)
  have hc : 0 ≤ K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) := by positivity
  have he := mul_le_mul_of_nonneg_left
    (masked_pair_euler_uniform_bound hL m (NeZero.ne m) hmL hmin W z hW hWz A hA) hc
  apply (hcard.trans h).trans
  apply add_le_add _ le_rfl
  convert he using 1 <;> ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (edgePhase : ∀ k, ((g : Fin N) → Finset (P g)) →
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) →
    FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) x → ℂ)
  (hedge : ∀ k H x e,
    edgePhase k H x e =
      (if FullMixedLocalBirthAvoids (J := J) n S B A Δ D H (some (.inr k)) x e ∧
          FullMixedLocalBirthDistinct (J := J) n S B A Δ D (some (.inr k)) x e then 1 else 0) *
        edgePhase k (fun _ => ∅) x e)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hedge in
theorem full_mixed_physical_weighted_phase_factor
    (hx : FullMixedLedgerCovers n B (initial x, x)) :
    let w := finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x p
    (w : ℂ) * (
    fullMixedLedgerInducedPhase n S B A Δ D steps initial
      (finiteEventLocalPhase
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) (fullMixedLedgerPhase n S B A Δ D edgePhase) steps) x p) =
    (w : ℂ) * (
    (if ∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedPathBirthLabel n S B A Δ D steps x p a = some z → z.2 ∉ initial x z.1
      then 1 else 0) *
    (if ∀ (a b : FullMixedBirthAddress S B steps) z,
        fullMixedPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedPathBirthLabel n S B A Δ D steps x p b = some z → a = b
      then 1 else 0) *
    finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedBirthResidualPhase n S B A Δ D edgePhase) steps x p) := by
  dsimp only
  by_cases hw : finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x p = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul]
  · rw [full_mixed_physical_path_phase_factor n S B A Δ D edgePhase hedge
      ω μ q ρ V steps initial x p hx hw]
end Full
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_permutation_marks
    (before after : Fin N → Finset (Fin J))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k (none : Option (I ⊕ K)) s)
    (L R : PhysicalBoundedMarkState P J ell B)
    (hs : physicalBoundedMarkEncode before L = s)
    (ht : physicalBoundedMarkEncode after R = physicalFullLedgerEventTarget C k none s e) :
    R.1 = physicalPermuteLabels ((physicalTransitionPermutationEquiv before after).symm e.down) L.1 := by
  subst s
  have hfull := congrArg Prod.snd ht
  have hperm := physical_full_memory_transition_permute before after L.1 L.2.2
    ((physicalTransitionPermutationEquiv before after).symm e.down)
  rw [Equiv.apply_symm_apply] at hperm
  exact physical_full_state_labels_of_eq after _ _ _ _ (hfull.trans hperm.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_ghost_marks
    (cut : Fin N → Finset (Fin J)) (j : I)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k (some (.inl j)) s)
    (L R : PhysicalBoundedMarkState P J ell B)
    (hs : physicalBoundedMarkEncode cut L = s)
    (ht : physicalBoundedMarkEncode cut R = physicalFullLedgerEventTarget C k (some (.inl j)) s e) :
    R.1 = L.1 := by
  subst s
  funext g
  apply Function.Embedding.ext
  intro a
  have h := congrArg (fun t => (t.2 g).1 ((physicalFullSlotIndex (cut g)).symm a)) ht
  change R.1 g (physicalFullSlotIndex (cut g) ((physicalFullSlotIndex (cut g)).symm a)) =
    ((fullPermutationMixedEventTarget _ _ _ _ _ _ (some (.inl j))
      (physicalFullMemoryState cut L.1 L.2.2) e) g).1 ((physicalFullSlotIndex (cut g)).symm a) at h
  have hg := fullPermutationMixedEventTarget_ghost_active
    (fun g (p : ↥(P g)) => p.val) (fun j g => physicalFullSharedIndices (C j g)) B
    (fun j _ => PhysicalAuxLabels P (C j)) (fun j => physicalFullEdgeDelta (C j) (k j))
    (fun j => physicalFullEdgeD (C j)) j (physicalFullMemoryState cut L.1 L.2.2) e g
  simpa only [physicalFullMemoryState, Equiv.apply_symm_apply] using
    h.trans (congrFun hg ((physicalFullSlotIndex (cut g)).symm a))
end Physical
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_character_discrepancy (hZ : PrimitiveZeroFreeHalfPlane)
    {a S T Bsave : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  filter_upwards [eventually_prime_proxy_mellin_difference_bound ha hS hT hprecision,
    eventually_prime_logarithmic_proxy_principal_identity ha S T,
    eventually_prime_interval_mellin_power_bound hZ ha hT (Bsave+1),
    eventually_prime_logarithmic_proxy_mellin_power_bound ha hS hT (Bsave+1),
    eventually_ge_atTop (2 : ℝ)] with L hprincipal hidentity hprime hproxy hL2
  have hL : 0 < L := by linarith
  intro Y hY r hr χ hrT v hv m n hmn hYm hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  by_cases hχ : χ = 1
  · subst χ
    have heq : (∑ i ∈ Ioc m n,
        (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*(1 : DirichletCharacter ℂ r) (i : ZMod r)) =
        ∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i := by
      apply sum_congr rfl
      intro i hi
      have hiY : Real.exp (a*L) ≤ (i : ℝ) := hY.trans (hYm.trans (Nat.cast_le.mpr (mem_Ioc.mp hi).1))
      have hiid := hidentity i hiY r hrpos hrT
      calc
        _ = ((((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            (1 : DirichletCharacter ℂ r) (i : ZMod r))*harmonicMellinWeight v i := by ring
        _ = _ := by rw [hiid]
    rw [heq]
    exact hprincipal Y hY v hv m n hmn hYm hn
  · have hp := hprime Y hY r hrpos hrT χ hχ v hv m n hmn hYm hn
    have hb := hproxy Y hY r χ hχ hrT v hv m n hmn hYm hn
    have heq : (∑ i ∈ Ioc m n,
        (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r)) =
        (∑ i ∈ (Ioc m n).filter Nat.Prime, harmonicMellinWeight v i*χ (i : ZMod r))-
        ∑ i ∈ Ioc m n, (primeLogarithmicProxy L S i : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r) := by
      simp only [sum_filter, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : i.Prime <;> simp [hi]
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hp hb).trans
    have he : L^(-(Bsave+1)) = L^(-Bsave)/L := by
      rw [show -(Bsave+1) = -Bsave+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
      ring
    rw [he, ← add_div]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL.le (-Bsave))]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section ResiduePath
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0) (B : ℕ)
variable
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_selected_adjacent_edge_extension (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalMarkRawExtension
      (physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j)
        (L j.succ) F) (L j.castSucc) =
      fun s => (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (physicalSharedMarkLabels (C j) (physicalPermuteLabels (σ j) (L j.castSucc)))
          (aux j) : ℂ) *
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
          (fun _ => ρ) hV B (2 * j.val + 1)) B B
        (physicalMarkRawExtension F (L j.succ)) s := by
  apply physical_mark_raw_extension_eq_of_total_cutoff
  · intro s hs
    simp only [globalBirthJointCutRawRow, globalBirthJointRawCutoff,
      if_neg (Nat.not_le_of_gt hs), mul_zero]
  · intro s hs
    have he := physical_selected_adjacent_state_edge_block C aux k L a σ τ hstep hcompat hlist hP hdis hk β η V ρ hV B ω retention j F s hs
    simpa only [physical_full_memory_state_shared_labels] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_adjacent_visit_extension (j : Fin (n + 1))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalMarkRawExtension
      (physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
        (fun o t => if o = .inr none ∧ t.1 = L j then F t else 0)) (L j) =
      globalBirthJointCutRawRow
        (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β
          (fun _ i => 1 - retention i) V (fun _ => ρ) hV B (2 * j.val))
        B B (physicalMarkRawExtension F (L j)) := by
  apply physical_mark_raw_extension_eq_of_total_cutoff
  · intro s hs
    simp only [globalBirthJointCutRawRow, globalBirthJointRawCutoff,
      if_neg (Nat.not_le_of_gt hs)]
  · intro s hs
    have he := physical_selected_adjacent_state_visit C aux k L a σ τ hcompat hlist hP hdis hk β V ρ hV B ω retention j F s
    have hstate : (L j, s.2) = s := by rw [← hs]
    rw [hstate] at he
    exact he
end ResiduePath
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_character_discrepancy (hZ : PrimitiveZeroFreeHalfPlane)
    {a γ C S T Bsave : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+Bsave+2 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y → Y ≤ Real.exp (C*L) →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ v : ℝ, |v| ≤ L^T → ∀ m n : ℕ, m ≤ n → Y ≤ (m+1 : ℕ) → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i*χ (i : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have hC1 : 0 < C+1 := by linarith
  filter_upwards [eventually_rough_test_proxy_mellin_difference_bound ha hγ hS hT hprecision,
    eventually_rough_test_proxy_principal_identity hγ S T,
    eventually_exponential_rough_test_mellin_bound hZ hγ hC1 hT (Bsave+1),
    eventually_rough_test_logarithmic_proxy_mellin_power_bound ha hγ hS hT (Bsave+1),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2/a)]
    with L hprincipal hidentity hrough hproxy hL2 hLa
  have hL : 0 < L := by linarith
  intro Y hY hYup r hr χ hrT v hv m n hmn hYm hn
  have hrpos : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hY3 : 3 ≤ Y := by
    have hLa' := (div_le_iff₀ ha).mp hLa
    have hexp := Real.add_one_le_exp (a*L)
    nlinarith
  have hm1 : 1 ≤ (m : ℝ) := by
    push_cast at hYm
    linarith
  have hnexp : (n : ℝ) ≤ Real.exp ((C+1)*L) := by
    have htwo : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
    calc
      _ ≤ 2*Y := hn
      _ ≤ 2*Real.exp (C*L) := mul_le_mul_of_nonneg_left hYup (by norm_num)
      _ ≤ Real.exp L*Real.exp (C*L) := mul_le_mul_of_nonneg_right htwo (Real.exp_pos _).le
      _ = Real.exp ((C+1)*L) := by rw [← Real.exp_add]; congr 1; ring
  by_cases hχ : χ = 1
  · subst χ
    have heq : (∑ i ∈ Ioc m n,
        ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*(1 : DirichletCharacter ℂ r) (i : ZMod r)) =
        ∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight v i := by
      apply sum_congr rfl
      intro i hi
      have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
      have hiid := hidentity i hi0 r hrpos hrT
      calc
        _ = (((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            (1 : DirichletCharacter ℂ r) (i : ZMod r))*harmonicMellinWeight v i := by ring
        _ = _ := by rw [hiid]
    rw [heq]
    exact hprincipal Y hY v hv m n hmn hYm hn
  · have hp := hrough (m : ℝ) (n : ℝ) hm1 (Nat.cast_nonneg _) hnexp r hrpos hrT χ hχ v hv
    have hb := hproxy Y hY r χ hχ hrT v hv m n hmn hYm hn
    have heq : (∑ i ∈ Ioc m n,
        ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r)) =
        (∑ i ∈ roughBand (m : ℝ) (n : ℝ) (Real.exp (γ*L)), harmonicMellinWeight v i*χ (i : ZMod r))-
        ∑ i ∈ Ioc m n, (roughTestLogarithmicProxy γ L S i : ℂ)*
          harmonicMellinWeight v i*χ (i : ZMod r) := by
      simp only [roughBand, Nat.floor_natCast, sum_filter, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
      congr 1
      apply sum_congr rfl
      intro i _
      by_cases hi : exponentialRoughTest γ L i
      · simp only [roughTestIndicator, if_pos hi, Complex.ofReal_one, one_mul]
        unfold exponentialRoughTest at hi
        rw [if_pos hi]
      · simp only [roughTestIndicator, if_neg hi, Complex.ofReal_zero, zero_mul]
        unfold exponentialRoughTest at hi
        rw [if_neg hi]
    rw [heq]
    apply (norm_sub_le _ _).trans
    apply (add_le_add hp hb).trans
    have he : L^(-(Bsave+1)) = L^(-Bsave)/L := by
      rw [show -(Bsave+1) = -Bsave+(-1) by ring, Real.rpow_add hL, Real.rpow_neg_one]
      ring
    rw [he, ← add_div]
    apply (div_le_iff₀ hL).mpr
    nlinarith [mul_le_mul_of_nonneg_left hL2 (Real.rpow_nonneg hL.le (-Bsave))]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_extension_marks_congr {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (L : PhysicalMarkLists P J ell) (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, t.1 = L → F t = G t) :
    physicalMarkRawExtension F L = physicalMarkRawExtension G L := by
  funext u
  unfold physicalMarkRawExtension
  split_ifs
  · exact hFG _ rfl
  · rfl
section Rows
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ)
  (ρ : ℝ) (V : Fin N → ℝ) (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_visit_marks_congr (j : I)
    (L : PhysicalMarkLists P J ell) (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, t.1 = L → F t = G t) (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L then F t else 0) s =
    physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
      (fun o t => if o = .inr none ∧ t.1 = L then G t else 0) s := by
  apply congrArg (fun f => physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j)) f s)
  funext o t
  split_ifs with h
  · exact hFG t h.2
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_marks_congr (j : K)
    (aux : PhysicalAuxLabels P (C j)) (σ τ : PhysicalPermutations (Fin N) J ell)
    (R : PhysicalMarkLists P J ell) (F G : PhysicalBoundedMarkState P J ell B → ℂ)
    (hFG : ∀ t, t.1 = R → F t = G t) (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s =
      physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R G s := by
  rw [physical_selected_state_edge_block_eq, physical_selected_state_edge_block_eq,
    physical_mark_raw_extension_marks_congr R F G hFG]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_zero_of_nonadmissible (j : K)
    (aux : PhysicalAuxLabels P (C j)) (σ τ : PhysicalPermutations (Fin N) J ell)
    (L R : PhysicalMarkLists P J ell)
    (hbad : ¬ physicalListAdmissible (C j) aux (physicalPermuteLabels σ L) (physicalPermuteLabels τ R))
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) (hs : s.1 = L) :
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s = 0 := by
  rw [physical_selected_state_edge_block_eq, hs, if_neg hbad, mul_zero]
end Rows
end Bounty
end
section
open Finset Classical
namespace Bounty
section Rows
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    {M : Fin N → ℕ} (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Rows
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_rough_depth_approx_zero {S : ℝ} (hS : 0 ≤ S) :
    UniformRoughDepthApprox 0 S := by
  intro a b γ₀ gap ha hγ₀ hgap ε hε
  filter_upwards [eventually_normalized_prime_cell_error ha hS hε,
    eventually_gt_atTop (0 : ℝ)] with L hprime hL
  intro w γ hw hwb hγ hsep htop
  have hw0 : 0 < w := ha.trans_le hw
  have hγw : γ ≤ w := by linarith
  have hA : 1 ≤ exp (w*L) := one_le_exp (mul_nonneg hw0.le hL.le)
  have hcut : exp (γ*L) ≤ exp (w*L) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγw hL.le)
  have hB : exp (L^(-S))*exp (w*L) ≤ (exp (γ*L))^2 := by
    rw [← exp_add, ← exp_nat_mul]
    apply exp_le_exp.mpr
    norm_num only [Nat.cast_ofNat]
    have hh := mul_le_mul_of_nonneg_right htop hL.le
    norm_num only [Nat.cast_zero, zero_add] at hh
    have hc : (L^(-S)/L)*L = L^(-S) := div_mul_cancel₀ _ hL.ne'
    nlinarith
  have heq := rough_band_eq_prime_band_of_upper_le_cutoff_sq hA (exp_pos (γ*L)).le hB
  rw [max_eq_left hcut] at heq
  change |normalizedRoughCellCount L S (exp (w*L)) (exp (γ*L))-1/w| ≤ ε
  unfold normalizedRoughCellCount
  rw [heq]
  exact hprime w hw
end Bounty
end
section
namespace Bounty
open Finset Filter Real MeasureTheory
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_buchstab_cofactor_comparison_bound
    {n : ℕ} {S L a b γ₀ w γ η τ C K : ℝ}
    (hL : 0 < L) (ha : 0 < a)
    (hη : 0 ≤ η) (hηa : η ≤ a/4) (hτ : 0 ≤ τ) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (haw : a ≤ w) (hwb : w ≤ b) (hγ : γ₀ ≤ γ) (hγw : γ ≤ w)
    (hδ : L^(-S)/L ≤ η)
    (hrough : ∀ α x : ℝ, γ₀ ≤ α → a/3 ≤ x →
      |normalizedRoughCellCount L S (exp (x*L)) (exp (α*L))| ≤ C)
    (hkernel : ∀ α : ℝ, γ₀ ≤ α → α ≤ b → |buchstabDepthExtendedKernel n w α| ≤ K)
    (hgood : ∀ α : ℝ, γ ≤ α → α ≤ w/2-η →
      |normalizedRoughCellCount L S (exp ((w-α)*L)) (exp (α*L))-
        buchstabDepthExtendedKernel n w α| ≤ τ) :
    |(∑ p ∈ primeBand (exp (γ*L)) (sqrt (exp (L^(-S))*exp (w*L))),
        normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ)/(p : ℝ)) -
      (∑ p ∈ primeBand (exp (γ*L)) (exp (max γ (w/2)*L)),
        buchstabDepthExtendedKernel n w (log (p : ℝ)/L)/(p : ℝ))| ≤
      τ*primeBandHarmonic (exp (γ₀*L)) (exp (b*L))+
      (C+K)*primeBandHarmonic (exp ((w/2-η)*L)) (exp (((w+L^(-S)/L)/2)*L)) := by
  rw [logarithmic_cell_sqrt_exp w S hL.ne']
  let v := (w+L^(-S)/L)/2
  let t := max γ (w/2-η)
  let m := max γ (w/2)
  have hδ0 : 0 ≤ L^(-S)/L := by positivity
  have hhalfv : w/2 ≤ v := by dsimp [v]; linarith
  have hvb : v ≤ b := by dsimp [v]; linarith
  have htm : t ≤ m := max_le_max le_rfl (by linarith)
  have hγt : γ ≤ t := le_max_left _ _
  have hmb : m ≤ b := max_le (hγw.trans hwb) (by linarith)
  have htlo : w/2-η ≤ t := le_max_right _ _
  have hmass0 (u v : ℝ) : 0 ≤ primeBandHarmonic u v := by
    unfold primeBandHarmonic
    exact sum_nonneg (fun _ _ => by positivity)
  by_cases hγv : γ ≤ v
  · have hmv : m ≤ v := max_le hγv hhalfv
    have htv : t ≤ v := htm.trans hmv
    have he (x y : ℝ) (hxy : x ≤ y) : exp (x*L) ≤ exp (y*L) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hL.le)
    have hpoint (p : ℕ) (hp : p ∈ primeBand (exp (γ*L)) (exp (t*L))) :
        |normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ)-
          buchstabDepthExtendedKernel n w (log (p : ℝ)/L)| ≤ τ := by
      have hcoord := prime_log_coordinate_mem hL hp
      have hcut : log (p : ℝ)/L ≤ w/2-η := by
        by_cases hg : γ ≤ w/2-η
        · simpa only [t, max_eq_right hg] using hcoord.2
        · have hh : log (p : ℝ)/L ≤ γ := by
            simpa only [t, max_eq_left (le_of_not_ge hg)] using hcoord.2
          linarith [hcoord.1]
      have hp0 : (0 : ℝ) < p := by
        have hpp := ((mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mp hp).1
        exact Nat.cast_pos.mpr hpp.pos
      rw [exponential_cofactor_log_coordinate w hL.ne' hp0]
      have hh := hgood (log (p : ℝ)/L) hcoord.1.le hcut
      simpa only [exponential_prime_log_coordinate hL.ne' hp0] using hh
    have htail (p : ℕ) (hp : p ∈ primeBand (exp (t*L)) (exp (v*L))) :
        |normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ)| ≤ C := by
      have hcoord := prime_log_coordinate_mem hL hp
      have hp0 : (0 : ℝ) < p := by
        have hpp := ((mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mp hp).1
        exact Nat.cast_pos.mpr hpp.pos
      have hα := hγ.trans (hγt.trans hcoord.1.le)
      have hx : a/3 ≤ w-log (p : ℝ)/L := by dsimp [v] at hcoord; linarith [hcoord.2]
      rw [exponential_cofactor_log_coordinate w hL.ne' hp0]
      have hh := hrough (log (p : ℝ)/L) (w-log (p : ℝ)/L) hα hx
      simpa only [exponential_prime_log_coordinate hL.ne' hp0] using hh
    have hktail (p : ℕ) (hp : p ∈ primeBand (exp (t*L)) (exp (m*L))) :
        |buchstabDepthExtendedKernel n w (log (p : ℝ)/L)| ≤ K := by
      have hcoord := prime_log_coordinate_mem hL hp
      exact hkernel _ (hγ.trans (hγt.trans hcoord.1.le)) (hcoord.2.trans hmb)
    have hb := prime_band_reciprocal_split_error
      (fun p => normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ))
      (fun p => buchstabDepthExtendedKernel n w (log (p : ℝ)/L))
      (he _ _ hγt) (he _ _ htm) (he _ _ hmv) hpoint htail hktail
    have hmain := exponential_prime_band_harmonic_mono hL.le hγ (htm.trans hmb)
    have htail1 := exponential_prime_band_harmonic_mono hL.le htlo (le_refl v)
    have htail2 := exponential_prime_band_harmonic_mono hL.le htlo hmv
    calc
      _ ≤ τ*primeBandHarmonic (exp (γ*L)) (exp (t*L))+
          C*primeBandHarmonic (exp (t*L)) (exp (v*L))+
          K*primeBandHarmonic (exp (t*L)) (exp (m*L)) := hb
      _ ≤ τ*primeBandHarmonic (exp (γ₀*L)) (exp (b*L))+
          C*primeBandHarmonic (exp ((w/2-η)*L)) (exp (v*L))+
          K*primeBandHarmonic (exp ((w/2-η)*L)) (exp (v*L)) :=
        (add_le_add) (add_le_add (mul_le_mul_of_nonneg_left hmain hτ)
          (mul_le_mul_of_nonneg_left htail1 hC)) (mul_le_mul_of_nonneg_left htail2 hK)
      _ = _ := by dsimp [v]; ring
  · have hvγ : v ≤ γ := le_of_not_ge hγv
    have hmγ : m = γ := max_eq_left (hhalfv.trans hvγ)
    have hempty : primeBand (exp (γ*L)) (exp (v*L)) = ∅ :=
      prime_band_eq_empty_of_upper_le (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hvγ hL.le))
    change |(∑ p ∈ primeBand (exp (γ*L)) (exp (v*L)),
        normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ)/(p : ℝ)) -
      (∑ p ∈ primeBand (exp (γ*L)) (exp (m*L)),
        buchstabDepthExtendedKernel n w (log (p : ℝ)/L)/(p : ℝ))| ≤ _
    rw [hempty, hmγ, prime_band_eq_empty_of_upper_le le_rfl]
    simp only [sum_empty, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg hτ (hmass0 _ _))
      (mul_nonneg (add_nonneg hC hK) (hmass0 _ _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_logarithmic_cell_width_div_le {S η : ℝ}
    (hS : 0 ≤ S) (hη : 0 < η) :
    ∀ᶠ L : ℝ in atTop, L^(-S)/L ≤ η := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (1/η)] with L hL1 hLη
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hp : L^(-S) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hS)
  have hηL : 1 ≤ η*L := by
    have h := (div_le_iff₀ hη).mp hLη
    nlinarith
  exact (div_le_div_of_nonneg_right hp hL.le).trans ((div_le_iff₀ hL).mpr hηL)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_rough_depth_cofactor_sum_error {n : ℕ} {S : ℝ}
    (hS : 0 ≤ S) (hprev : UniformRoughDepthApprox n S)
    {a b γ₀ ε : ℝ} (ha : 0 < a) (hγ₀ : 0 < γ₀) (hγb : γ₀ < b) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w γ : ℝ,
      a ≤ w → w ≤ b → γ₀ ≤ γ → γ ≤ w →
      w+L^(-S)/L ≤ ((n : ℝ)+3)*γ →
      |(∑ p ∈ primeBand (exp (γ*L)) (sqrt (exp (L^(-S))*exp (w*L))),
          normalizedRoughCellCount L S (exp (w*L)/(p : ℝ)) (p : ℝ)/(p : ℝ)) -
        (∑ p ∈ primeBand (exp (γ*L)) (exp (max γ (w/2)*L)),
          buchstabDepthExtendedKernel n w (log (p : ℝ)/L)/(p : ℝ))| ≤ ε := by
  obtain ⟨C,hC,hrough⟩ := exists_normalized_rough_cell_bound (a := a/3) (by positivity) hγ₀
  have hc : ContinuousOn (fun p : ℝ × ℝ => buchstabDepthExtendedKernel n p.1 p.2)
      ((Set.Icc a b) ×ˢ (Set.Icc γ₀ b)) := by
    apply (buchstab_depth_extended_kernel_continuous n).mono
    intro p hp
    exact ⟨ha.trans_le hp.1.1, hγ₀.trans_le hp.2.1⟩
  obtain ⟨K₀,hK₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  let K : ℝ := |K₀|+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hkernel : ∀ w α : ℝ, a ≤ w → w ≤ b → γ₀ ≤ α → α ≤ b →
      |buchstabDepthExtendedKernel n w α| ≤ K := by
    intro w α haw hwb hα hαb
    have hh := hK₀ (w,α) ⟨⟨haw,hwb⟩,⟨hα,hαb⟩⟩
    rw [Real.norm_eq_abs] at hh
    exact hh.trans (by dsimp [K]; linarith [le_abs_self K₀])
  let M : ℝ := |log (b/γ₀)|+1
  have hM : 0 < M := by dsimp [M]; positivity
  let T : ℝ := 8/a+1
  have hT : 0 < T := by dsimp [T]; positivity
  let τ : ℝ := ε/(4*M)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let η : ℝ := min (a/4) (ε/(4*(C+K)*T))
  have hη : 0 < η := by dsimp [η]; positivity
  have hηa : η ≤ a/4 := min_le_left _ _
  have hτbudget : τ*M = ε/4 := by dsimp [τ]; field_simp
  have hηbudget : (C+K)*(T*η) ≤ ε/4 := by
    have he : η*(4*(C+K)*T) ≤ ε :=
      (le_div_iff₀ (by positivity : 0 < 4*(C+K)*T)).mp (min_le_right _ _)
    nlinarith
  have hmass := (exponential_prime_band_harmonic_tendsto hγ₀ hγb.le).eventually_lt_const
    (show log (b/γ₀) < M by dsimp [M]; linarith [le_abs_self (log (b/γ₀))])
  filter_upwards [eventually_gt_atTop (0 : ℝ), hrough S, hmass,
    uniform_rough_depth_cofactor_pointwise hprev ha hγ₀ hη hτ,
    eventually_logarithmic_cell_width_div_le hS hη,
    exponential_prime_band_short_interval_bound (a := a/4) (η := 2*η)
      (by positivity) (by positivity) hη] with L hL hr hm hg hδ hs
  intro w γ haw hwb hγ hγw htop
  have hraw : ∀ α x : ℝ, γ₀ ≤ α → a/3 ≤ x →
      |normalizedRoughCellCount L S (exp (x*L)) (exp (α*L))| ≤ C := by
    intro α x hα hx
    obtain ⟨h0,h1⟩ := hr α x hα hx
    simpa only [abs_of_nonneg h0] using h1
  have hp := normalized_buchstab_cofactor_comparison_bound hL ha hη.le hηa
    hτ.le hC.le hK.le haw hwb hγ hγw hδ hraw
    (fun α hα hαb => hkernel w α haw hwb hα hαb)
    (fun α hγα hα => hg w γ α haw hwb hγ hγα hα htop)
  have hδ0 : 0 ≤ L^(-S)/L := by positivity
  have hsmall : primeBandHarmonic (exp ((w/2-η)*L)) (exp (((w+L^(-S)/L)/2)*L)) ≤ T*η := by
    have hh := hs (w/2-η) ((w+L^(-S)/L)/2)
      (by linarith) (by linarith) (by linarith)
    convert hh using 1; dsimp [T]; field_simp; ring
  calc
    _ ≤ τ*primeBandHarmonic (exp (γ₀*L)) (exp (b*L))+
        (C+K)*primeBandHarmonic (exp ((w/2-η)*L)) (exp (((w+L^(-S)/L)/2)*L)) := hp
    _ ≤ τ*M+(C+K)*(T*η) := add_le_add
      (mul_le_mul_of_nonneg_left hm.le hτ.le)
      (mul_le_mul_of_nonneg_left hsmall (add_nonneg hC.le hK.le))
    _ ≤ ε := by linarith
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Classical Finset
namespace Bounty
section Gain
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Gain
end Bounty
end
section
open Finset Classical
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (j : J)
    (htag : steps.get u = some (.inl j))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (sk : CoupledGhostSkeleton M B s)
    (μ : ∀ g, P g → ℝ) (q ρ v : ℝ) (V η : Fin N → ℝ)
end Ghost
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (k : K)
    (htag : steps.get u = some (.inr k))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (ω : ∀ c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (ρ v : ℝ) (V η : Fin N → ℝ)
end Edge
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_step_factor
    {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (k : ℤ) (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) :
    physicalMixedBigStep C k c aux * (physicalSharedProduct d : ℕ) =
      k * (physicalMixedSharedD C d c aux : ℕ) := by
  simp only [physicalMixedBigStep, physicalMixedSharedD, Nat.cast_mul]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_initial_sum_reencode {S G : Type*} [Fintype S] [Fintype G]
    [dG : DecidableEq G] {Ps : S → Finset ℕ} {J ell B : ℕ} {P : G → Finset ℕ}
    [∀ g (p : P g), NeZero p.val]
    (initial : ∀ g, Finset (P g)) (C : G → Finset (Fin J)) (k : ℤ) (d : PhysicalSharedLists Ps J)
    (ω : PhysicalAuxLabels P C → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (Θ : PhysicalAuxLabels P C → (∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) → ℂ)
    (f : PhysicalAuxLabels P C → CleanFullMemoryState P J ell B → ℂ)
    (hf : ∀ aux, ProductMemorySymmetric (f aux))
    (x : CleanFullMemoryState P J ell B) :
    let τ := fullActivePermutation (cleanPhysicalSlotChange C)
    let y := τ x
    let Sp := fun g => physicalFullSharedIndices (ell := ell) (C g)
    let Sc := cleanFullSharedSlots (ell := ell) C
    let cp := (productActiveMemorySplit Sp B y).1
    let sp := (productActiveMemorySplit Sp B y).2
    let cc := (productActiveMemorySplit Sc B x).1
    let sc := (productActiveMemorySplit Sc B x).2
    (∑ e : FullActiveEdgeEvent (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y,
      (fullActiveEdgeEventWeight (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d)
        (fun _ => ω) μ ρ V y e : ℂ) *
      (if (∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅) ∧
          (∀ g i, (e.2 g).2.2.2 i ∉ initial g) then
        Θ e.1 (physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
          (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
            (physicalMixedEdgeDelta C k d cp e.1) (physicalMixedEdgeD C d cp e.1)
            (fun g => (Sp g)ᶜ.card) B sp e.2 g).1)) else 0) *
      f e.1 (τ.symm (fullActiveEdgeEventTarget (fun g (p : P g) => p.val) Sp B
        (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y e))) =
    ∑ e : FullActiveEdgeEvent (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d) x,
      (fullActiveEdgeEventWeight (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d)
        (fun _ => ω) μ ρ V x e : ℂ) *
      (if (∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅) ∧
          (∀ g i, (e.2 g).2.2.2 i ∉ initial g) then
        Θ e.1 (fun g => (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
          (canonicalMixedEdgeDelta C k d cc e.1) (canonicalMixedEdgeD C d cc e.1)
          (fun g => (Sc g)ᶜ.card) B sc e.2 g).1) else 0) *
      f e.1 (fullActiveEdgeEventTarget (fun g (p : P g) => p.val) Sc B
        (fun _ => PhysicalAuxLabels P C) (canonicalMixedEdgeDelta C k d) (canonicalMixedEdgeD C d) x e) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro τ y Sp Sc cp sp cc sc
  have h := physical_mixed_clean_event_sum_reencode C k d ω μ ρ V
    (fun a fresh => if ∀ g i, fresh g i ∉ initial g then Θ a fresh else 0) f hf x
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      congr 1
      congr 1
      convert (physical_clean_initial_event_gate initial C
        (physicalMixedEdgeDelta C k d cp e.1) (physicalMixedEdgeD C d cp e.1) sp e.2 (Θ e.1 (physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
          (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
            (physicalMixedEdgeDelta C k d cp e.1) (physicalMixedEdgeD C d cp e.1)
            (fun g => (Sp g)ᶜ.card) B sp e.2 g).1)))).symm using 1 <;> congr 2
  · apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      congr 1
      congr 1
      by_cases he : ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅
      · rw [if_pos he]
        have hi : (∀ g i, (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
            (canonicalMixedEdgeDelta C k d cc e.1) (canonicalMixedEdgeD C d cc e.1)
            (fun g => (Sc g)ᶜ.card) B sc e.2 g).1 i ∉ initial g) ↔
              ∀ g i, (e.2 g).2.2.2 i ∉ initial g :=
          forall_congr' fun g => unrestricted_clean_fresh_allowed (initial g)
            (fun p : P g => p.val) (canonicalMixedEdgeDelta C k d cc e.1 g)
            (canonicalMixedEdgeD C d cc e.1 g) _ B (sc g) (e.2 g) (he g)
        by_cases ha : ∀ g i, (e.2 g).2.2.2 i ∉ initial g
        · rw [if_pos (hi.mpr ha), if_pos ⟨he, ha⟩]
        · rw [if_neg (mt hi.mp ha), if_neg (not_and_of_not_right _ ha)]
      · simp only [he, false_and, ↓reduceIte]
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICharacterAverage (E N M H Z : Finset ℕ)
    (k : ℤ) [NeZero (2 * k.natAbs)] (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) : ℂ :=
  (1 / ((2 * k.natAbs).totient : ℂ)) *
    ∑ χ : DirichletCharacter ℂ (2 * k.natAbs),
      ∑ y ∈ typeIIFreeDeterminantSlice E N M H Z k,
        typeIIShiftComplexWeight η α aH y * χ (y.2.1.1 : ZMod (2 * k.natAbs)) *
          conj (χ (y.2.2.1 : ZMod (2 * k.natAbs)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICharacterSlice (E N M H Z : Finset ℕ)
    (k : ℤ) (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) : ℂ :=
  if hk : k = 0 then 0 else
    @typeIICharacterAverage E N M H Z k
      ⟨by simpa only [ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
        Int.natAbs_eq_zero] using hk⟩ η α aH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_sum_slices (E N M H : Finset ℕ)
    (K : Finset ℤ) (Z : Finset ℕ) (f : TypeIIShiftIndex → ℝ) :
    (∑ y ∈ typeIIDeterminantDomain E N M H K Z, f y) =
      ∑ k ∈ K, ∑ y ∈ typeIIDeterminantDomain E N M H {k} Z, f y := by
  classical
  simp only [typeIIDeterminantDomain, sum_filter, sum_product, sum_singleton]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_zero_determinant_slice (E N M H Z : Finset ℕ) :
    typeIIDeterminantDomain E N M H {0} Z = ∅ := by
  classical
  apply filter_eq_empty_iff.mpr
  intro y hy hc
  have hk : y.1.1 = 0 := mem_singleton.mp (mem_product.mp (mem_product.mp hy).1).1
  exact hc.2.1 hk
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRetainedAllocationSupport (c L : ℝ) (r jStar : ℕ)
    (S : Finset ℕ) (take : Fin ((candidateQIndices c L).card*r) → Bool) : Finset ℕ :=
  (S ×ˢ orderedSlotProductSupport
    (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val)).image
      (fun z => z.1*z.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRetainedAllocationIntegrand (c L q : ℝ) (r jStar : ℕ)
    (R : ℝ) (S : Finset ℕ) (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (F : ℕ → ℕ → ℂ)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ) : ℂ :=
  candidateAllocationFourierScalar c L r jStar R ξ *
    (∑ e ∈ orderedSlotProductSupport
      (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
    ∑ h ∈ candidateRetainedAllocationSupport c L r jStar S take,
      candidateTakenComplexCoefficient c L r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) e *
      candidateRetainedComplexCoefficient c L q r jStar take
        (candidateAllocationFourierTwist c L r jStar take ξ) h * F e h) *
    activeAllocationFourierWeight (candidateAllocationRadius r)
      (candidateAllocationActive c L r jStar) take ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_full_P_separated_convolution {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (S : Finset ℕ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool)
      (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ),
      (∀ p ∈ S, p ∈ Nat.factoredNumbers
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
      ∀ F : ℕ → ℕ → ℂ,
      (∑ p ∈ S, (candidatePWeight c L q p : ℂ) *
        ∑ e ∈ orderedSlotProductSupport
          (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
        ∑ n ∈ orderedSlotProductSupport
          (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
          candidateTakenComplexCoefficient c L r jStar take twist e *
            candidateRemainingComplexCoefficient c L r jStar take twist n * F e (p*n)) =
      ∑ e ∈ orderedSlotProductSupport
        (fun slot : CandidateTakenSlot c L r take => candidateQSlotChoices c L r jStar slot.val),
      ∑ h ∈ candidateRetainedAllocationSupport c L r jStar S take,
        candidateTakenComplexCoefficient c L r jStar take twist e *
          candidateRetainedComplexCoefficient c L q r jStar take twist h * F e h := by
  filter_upwards [eventually_candidate_retained_convolution hc] with L hL
  intro q r jStar S take twist hS F
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have h := hL q r jStar take twist S hS (F e)
  have hmul := congrArg
    (fun z => candidateTakenComplexCoefficient c L r jStar take twist e * z) h
  simpa only [mul_sum, candidateRetainedAllocationSupport, mul_assoc, mul_left_comm, mul_comm]
    using hmul
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_retained_allocation_integrand_eq {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (R : ℝ) (S : Finset ℕ)
      (take : Fin ((candidateQIndices c L).card*r) → Bool),
      (∀ p ∈ S, p ∈ Nat.factoredNumbers
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
      ∀ (F : ℕ → ℕ → ℂ)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ),
      candidateFullPAllocationIntegrand c L q r jStar R S take F ξ =
        candidateRetainedAllocationIntegrand c L q r jStar R S take F ξ := by
  filter_upwards [eventually_candidate_full_P_separated_convolution hc] with L hL
  intro q r jStar R S take hS F ξ
  unfold candidateFullPAllocationIntegrand candidateSeparatedAllocationIntegrand
    candidateRetainedAllocationIntegrand
  rw [← hL q r jStar S take (candidateAllocationFourierTwist c L r jStar take ξ) hS F]
  simp only [sum_mul, mul_sum]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro n hn
  ring
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_cutoff_guard_removal {y : TypeIIShiftIndex}
    (E N : Finset ℕ) (η : ℝ → ℝ → ℝ)
    (hm : 0 < y.2.1.1) (hm' : 0 < y.2.2.1) (hk : y.1.1 ≠ 0)
    (hz : y.1.2 = y.2.2.1 * y.2.1.2)
    (hcross : (y.1.2 : ℤ) + y.1.1 = (y.2.1.1 : ℤ) * y.2.2.2)
    (hc : IsCoprime (y.2.1.1 : ℤ) y.1.1)
    (hmod : Int.ModEq (2 * |y.1.1|) (y.2.1.1 : ℤ) (y.2.2.1 : ℤ))
    (hpos : ∀ e n, η e n ≠ 0 → 0 < e)
    (hmem : ∀ e n : ℕ, η e n ≠ 0 → e ∈ E ∧ n ∈ N) :
    (if 0 < typeIIRecoveredE y ∧ 0 < typeIIRecoveredN y ∧
        (typeIIRecoveredE y).toNat ∈ E ∧ (typeIIRecoveredN y).toNat ∈ N
      then η (typeIIRecoveredE y).toNat (typeIIRecoveredN y).toNat else 0) =
        η (typeIIRealE y) (typeIIRealN y) := by
  classical
  by_cases he : 0 < typeIIRealE y
  · obtain ⟨hE, hN, hEr, hNr⟩ :=
      typeII_positive_real_reconstruction hm hm' hk hz hcross hc hmod he
    by_cases hη : η (typeIIRealE y) (typeIIRealN y) = 0
    · simp [hEr, hNr, hη]
    · have hη' : η (typeIIRecoveredE y).toNat (typeIIRecoveredN y).toNat ≠ 0 := by
        rwa [hEr, hNr]
      obtain ⟨hmE, hmN⟩ := hmem _ _ hη'
      simp [hE, hN, hmE, hmN, hEr, hNr]
  · have hE : ¬ 0 < typeIIRecoveredE y := by
      intro hp
      apply he
      rw [← typeII_recovered_e_real_of_congruence hmod]
      exact_mod_cast hp
    have hη : η (typeIIRealE y) (typeIIRealN y) = 0 := by
      by_contra hne
      exact he (hpos _ _ hne)
    simp [hE, hη]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def TypeIICrossConditions (y : TypeIIShiftIndex) : Prop :=
  0 < y.2.1.1 ∧ y.1.1 ≠ 0 ∧ y.1.2 = y.2.2.1 * y.2.1.2 ∧
    (y.1.2 : ℤ) + y.1.1 = (y.2.1.1 : ℤ) * y.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIICrossSlice (M H Z : Finset ℕ) (k : ℤ) : Finset TypeIIShiftIndex := by
  classical
  exact ((({k} : Finset ℤ) ×ˢ Z) ×ˢ ((M ×ˢ H) ×ˢ (M ×ˢ H))).filter
    TypeIICrossConditions
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRealShiftWeight (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ)
    (y : TypeIIShiftIndex) : ℂ :=
  (η (typeIIRealE y) (typeIIRealN y) : ℂ) *
    (α y.2.1.1 * conj (α y.2.2.1) * aH y.2.1.2 * conj (aH y.2.2.2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_shift_pointwise {y : TypeIIShiftIndex}
    (E N : Finset ℕ) (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ)
    (hm' : 0 < y.2.2.1) {W : ℝ}
    (hrough : ∀ p ∈ y.2.1.1.primeFactors, W < (p : ℝ))
    (hsmall : |(y.1.1 : ℝ)| ≤ W)
    (hpos : ∀ e n, η e n ≠ 0 → 0 < e)
    (hmem : ∀ e n : ℕ, η e n ≠ 0 → e ∈ E ∧ n ∈ N) : by
  classical
  exact (if TypeIIShiftConditions E N y then
      typeIIShiftComplexWeight (fun e n => η e n) α aH y else 0) =
    (if TypeIICrossConditions y ∧ Nat.ModEq (2 * y.1.1.natAbs) y.2.1.1 y.2.2.1
      then typeIIRealShiftWeight η α aH y else 0) := by
  classical
  by_cases hcross : TypeIICrossConditions y
  · obtain ⟨hm, hk, hz, hcross⟩ := hcross
    by_cases hmod : Int.ModEq (2 * |y.1.1|) (y.2.1.1 : ℤ) (y.2.2.1 : ℤ)
    · have hnmod := (typeII_signed_congruence_iff (k := y.1.1) (m := y.2.1.1) (m' := y.2.2.1)).mp hmod
      have hc := typeII_rough_coprime_determinant hm hk hrough hsmall
      have hg := typeII_smooth_cutoff_guard_removal E N η hm hm' hk hz hcross hc hmod hpos hmem
      have hcc : TypeIICrossConditions y := ⟨hm, hk, hz, hcross⟩
      have hs : TypeIIShiftConditions E N y ↔
          0 < typeIIRecoveredE y ∧ 0 < typeIIRecoveredN y ∧
            (typeIIRecoveredE y).toNat ∈ E ∧ (typeIIRecoveredN y).toNat ∈ N := by
        unfold TypeIIShiftConditions
        tauto
      rw [if_pos (show TypeIICrossConditions y ∧
        Nat.ModEq (2 * y.1.1.natAbs) y.2.1.1 y.2.2.1 from ⟨hcc, hnmod⟩)]
      simp only [hs, typeIIShiftComplexWeight, typeIIRealShiftWeight]
      rw [← hg]
      split_ifs <;> simp
    · have hnmod := mt (typeII_signed_congruence_iff (k := y.1.1) (m := y.2.1.1) (m' := y.2.2.1)).mpr hmod
      simp [TypeIIShiftConditions, TypeIICrossConditions, hmod, hnmod]
  · have hc : ¬ TypeIIShiftConditions E N y := by
      intro h
      exact hcross ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    simp [hc, hcross]
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_allocation_box_error {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (A D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (E : ℝ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
          (candidateCompactRangeCoefficient c L q r jStar E u : ℂ)*
            ∑ m ∈ (2*u+1).divisors, F u m) -
        ∑ u ∈ arithmeticProductWindow 1 (exp L),
          candidateBoxRangeCoefficient c L q r jStar E L u*
            ∑ m ∈ (2*u+1).divisors, F u m‖ ≤ exp L*L^(-D) := by
  obtain ⟨B,hB,hmass⟩ := exists_candidate_divisor_test_absolute_bound hc hr hq0 hq1 A
  obtain ⟨C,hC,hL1,hdecay⟩ := active_allocation_fourier_bounds (candidateAllocationRadius r)
  obtain ⟨M,hM⟩ := exists_candidate_truncation_order hc hC r (D+B)
  obtain ⟨CM,hCM,htrunc⟩ := hdecay M
  filter_upwards [hmass, hM M le_rfl CM hCM.le, eventually_ge_atTop (1 : ℝ)]
    with L hmassL hcost hL
  intro jStar E F hF
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let N := (candidateQIndices c L).card*r
  let err : ℝ := N*CM*C^(N-1)*L^(-(M : ℝ))
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hall : 0 ≤ (2 : ℝ)^N*err := mul_nonneg (by positivity) herr
  have hsingle (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
      ‖(candidateRangeAllocationMass c L r jStar x E : ℂ) -
        candidateBoxRangeAllocationMass c L r jStar x E L‖ ≤ (2 : ℝ)^N*err := by
    apply candidate_range_box_error c L r jStar x E L herr
    intro take hkeep
    exact htrunc _ (log E) _ _ _ take hkeep L hL
  have hcost' : (2 : ℝ)^N*err ≤ L^(-(D+B)) := by
    convert hcost using 1
    dsimp [N,err]
    ring
  have hbound := norm_fiber_coefficient_error_le (arithmeticProductWindow 1 (exp L))
    (fun u => (2*u+1).divisors) (candidateCoefficient c L q r jStar)
    (fun u => (candidateCompactRangeCoefficient c L q r jStar E u : ℂ))
    (candidateBoxRangeCoefficient c L q r jStar E L) F hall
    (fun u hu => candidate_coefficient_nonneg c L hq0 r jStar u)
    (fun u hu => candidate_box_coefficient_error c L hq0 r jStar E L u hsingle)
  calc
    _ ≤ ((2 : ℝ)^N*err)*(∑ u ∈ arithmeticProductWindow 1 (exp L),
        candidateCoefficient c L q r jStar u*∑ m ∈ (2*u+1).divisors, ‖F u m‖) := hbound
    _ ≤ L^(-(D+B))*(exp L*L^B) :=
      mul_le_mul hcost' (hmassL jStar F hF)
        (sum_nonneg (fun u hu => mul_nonneg (candidate_coefficient_nonneg c L hq0 r jStar u)
          (sum_nonneg (fun _ _ => norm_nonneg _)))) (rpow_nonneg hL0.le _)
    _ = exp L*L^(-D) := by
      rw [mul_left_comm, ← rpow_add hL0]
      congr 2
      ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_box_Q_support (c L : ℝ) (r jStar : ℕ) (E R : ℝ) (n : ℕ)
    (hn : n ∉ orderedSlotProductSupport (candidateQSlotChoices c L r jStar)) :
    candidateBoxRangeQWeight c L r jStar E R n = 0 := by
  classical
  apply sum_eq_zero
  intro x hx
  apply if_neg
  intro he
  exact hn (mem_image.mpr ⟨x,mem_univ _,he⟩)
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_actual_smooth_diagonal (M H : Finset ℕ) (α aH : ℕ → ℂ)
    {L E U V A B : ℝ} (hL : 0 < L) (hE : 0 < E) (hU : 0 < U) (hV : 0 < V)
    (hMpos : ∀ m ∈ M, 0 < m) (hM : ∀ m ∈ M, (m : ℝ) ≤ 2 * U)
    (hH : ∀ h ∈ H, 0 < h) (hα : ∀ m ∈ M, ‖α m‖ ≤ A)
    (haH : ∀ h ∈ H, ‖aH h‖ ≤ B * (h.divisors.card : ℝ)) :
    let EF := Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊
    let NF := Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊
    let η := fun e n : ℕ => typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
      typeIINMajorant ((n : ℝ) / V)
    typeIIDiagonalEnergy EF NF M H η α aH ≤
      A ^ 2 * B ^ 2 * (2 * (⌊6 * U * V⌋₊ : ℝ) * (1 + Real.log ⌊6 * U * V⌋₊) ^ 15) := by
  dsimp only
  let EF := Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊
  let NF := Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊
  let η := fun e n : ℕ => typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
    typeIINMajorant ((n : ℝ) / V)
  have hEF : ∀ e ∈ EF, 0 < e := by
    intro e he
    have hlo := (Nat.le_ceil (E / (2 * L ^ 88))).trans
      (by exact_mod_cast (mem_Icc.mp he).1 : (⌈E / (2 * L ^ 88)⌉₊ : ℝ) ≤ e)
    have hp : (0 : ℝ) < e := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast hp
  have hNF : ∀ n ∈ NF, 0 < n := by
    intro n hn
    have hlo := (Nat.le_ceil (V / 2)).trans
      (by exact_mod_cast (mem_Icc.mp hn).1 : (⌈V / 2⌉₊ : ℝ) ≤ n)
    have hp : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hlo
    exact_mod_cast hp
  have hNupper : ∀ n ∈ NF, (n : ℝ) ≤ 3 * V := by
    intro n hn
    exact (by exact_mod_cast (mem_Icc.mp hn).2 : (n : ℝ) ≤ (⌊3 * V⌋₊ : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hX : ∀ m ∈ M, ∀ n ∈ NF, m * n ≤ ⌊6 * U * V⌋₊ := by
    intro m hm n hn
    apply Nat.le_floor
    push_cast
    calc
      (m : ℝ) * n ≤ (2 * U) * (3 * V) :=
        mul_le_mul (hM m hm) (hNupper n hn) (Nat.cast_nonneg _) (by positivity)
      _ = 6 * U * V := by ring
  have hη : ∀ e ∈ EF, ∀ n ∈ NF, 0 ≤ η e n ∧ η e n ≤ 1 := by
    intro e _ n _
    have he := typeII_e_majorant_bounds (L ^ 88) ((e : ℝ) / E)
    have hn := typeII_n_majorant_bounds ((n : ℝ) / V)
    refine ⟨mul_nonneg he.1 hn.1, ?_⟩
    exact (mul_le_mul he.2 hn.2 hn.1 (by norm_num)).trans_eq (by norm_num)
  have hbound := typeII_diagonal_energy_bound EF NF M H ⌊6 * U * V⌋₊ η α aH
    (C := 1) (by norm_num) hEF hH hMpos hNF hX hη hα haH
  simpa only [one_mul] using hbound
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_box_pointwise_error {c : ℝ} (hc : 0 < c) (r : ℕ) (D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ), 0 ≤ q → ∀ (jStar : ℕ) (E : ℝ) (u : ℕ),
      ‖(candidateCompactRangeCoefficient c L q r jStar E u : ℂ) -
        candidateBoxRangeCoefficient c L q r jStar E L u‖ ≤
          L^(-D)*candidateCoefficient c L q r jStar u := by
  obtain ⟨C,hC,hL1,hdecay⟩ := active_allocation_fourier_bounds (candidateAllocationRadius r)
  obtain ⟨M,hM⟩ := exists_candidate_truncation_order hc hC r D
  obtain ⟨CM,hCM,htrunc⟩ := hdecay M
  filter_upwards [hM M le_rfl CM hCM.le, eventually_ge_atTop (1 : ℝ)] with L hcost hL
  intro q hq jStar E u
  let N := (candidateQIndices c L).card*r
  let err : ℝ := N*CM*C^(N-1)*L^(-(M : ℝ))
  have herr : 0 ≤ err := by dsimp [err]; positivity
  have hsingle (x : ∀ slot, candidateQSlotChoices c L r jStar slot) :
      ‖(candidateRangeAllocationMass c L r jStar x E : ℂ) -
        candidateBoxRangeAllocationMass c L r jStar x E L‖ ≤ (2 : ℝ)^N*err := by
    apply candidate_range_box_error c L r jStar x E L herr
    intro take hkeep
    exact htrunc _ (log E) _ _ _ take hkeep L hL
  have hcost' : (2 : ℝ)^N*err ≤ L^(-D) := by
    convert hcost using 1
    dsimp [N,err]
    ring
  exact (candidate_box_coefficient_error c L hq r jStar E L u hsingle).trans
    (mul_le_mul_of_nonneg_right hcost' (candidate_coefficient_nonneg c L hq r jStar u))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_box_norm_bound {c : ℝ} (hc : 0 < c) (r : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ), 0 ≤ q → ∀ (jStar : ℕ) (E : ℝ) (u : ℕ),
      ‖candidateBoxRangeCoefficient c L q r jStar E L u‖ ≤
        2*candidateCoefficient c L q r jStar u := by
  filter_upwards [eventually_candidate_box_pointwise_error hc r 0] with L he
  intro q hq jStar E u
  have he' := he q hq jStar E u
  simp only [neg_zero, rpow_zero, one_mul] at he'
  have hb := candidate_compact_range_coefficient_bounds c L hq r jStar E u
  calc
    _ ≤ ‖(candidateCompactRangeCoefficient c L q r jStar E u : ℂ) -
          candidateBoxRangeCoefficient c L q r jStar E L u‖ +
        ‖(candidateCompactRangeCoefficient c L q r jStar E u : ℂ)‖ := by
      simpa only [add_comm] using
        norm_le_insert (candidateCompactRangeCoefficient c L q r jStar E u : ℂ)
          (candidateBoxRangeCoefficient c L q r jStar E L u)
    _ ≤ candidateCoefficient c L q r jStar u + candidateCoefficient c L q r jStar u := by
      apply add_le_add he'
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2
    _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Factor
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonForestHistoryGain (t : ℕ) (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) : ℝ :=
  if ht : t < steps.length then
    if steps.get ⟨t, ht⟩ = tag then
      if birthForestStageCondition (fullMixedCommonIndexStage M B steps) (Fin.succ ⟨t, ht⟩)
        (fullMixedCommonStepHistoryUpdate n S B A Δ D steps t tag s e history) code then 1 else 0
    else 0
  else 0
end Factor
end Bounty
end
end
