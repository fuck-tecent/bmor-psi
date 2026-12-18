import Conjectures.Erdos.P1057.Part071

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
open Finset Filter
open scoped Classical
open Filter
open Filter
open Finset Filter
open scoped Classical
open Finset Filter
open scoped Classical
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_signed_central_moment
    {scale b Kpow E B : ℝ} (hscale : 0 < scale) (hb : 0 < b)
    (hKpow : 0 ≤ Kpow) (hE : 0 ≤ E) (hB : 0 ≤ B) (J ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices scale L →
      let P := fun g : S => candidatePBand (scale * L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1 / (p : ℝ)
      ∀ [∀ p : PhysicalPrime P, NeZero p.2.val]
        (probes : S → Finset (Fin J)) (r t : Finset S),
      ∀ U W : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ W → W ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kpow : ℤ))
        (typeIIAdmissibleDeterminantBound L Kpow : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ i ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t
        (typeIISmoothDyadicScale U W (U*L^(-Kpow)) j) k).image (fun n => n.natAbs.log2),
      ∀ (I : Type) (patterns : Finset I) (cuts : I → S → Finset (Fin J))
        (bounds : I → ℝ) (ζ : I → ℝ)
        (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (cuts i) → ℂ),
      (∀ i ∈ patterns, 0 ≤ bounds i) → (∑ i ∈ patterns, bounds i) ≤ L ^ B →
      (∀ i, i ∈ patterns → ∀ x y aux, ‖K i x y aux‖ ≤ bounds i) →
      let ζt := fun e a => if e % 2 = 0 then -ζ a else ζ a
      let kt := fun e (_ : I) => if e % 2 = 0 then -k else k
      let Kt := fun e a x y aux => if e % 2 = 0 then (starRingEnd ℂ) (K a y x aux) else K a x y aux
      let D := max 1 (physicalOperatorStepBound P J ell patterns cuts (fun _ => k))
      let moment := physicalRootMoment V patterns cuts (1/2) ζt kt Kt (physicalDyadicStarts i)
        (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) D
      let model := physicalRootResidueModel V patterns cuts (1/2) ζt kt Kt
        (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1)
      ‖model‖ ≤ 2 * L ^ (-(E + 1) * (2 * Nat.ceil (L ^ (13/25 : ℝ)) : ℕ)) →
      moment.re ≤ (L ^ (-E)) ^ (2 * Nat.ceil (L ^ (13/25 : ℝ))) := by
  filter_upwards [eventually_candidate_signed_dyadic_replacement hscale hb hKpow
    (show 0 ≤ E + 1 by linarith) hB J ell, eventually_ge_atTop (3 : ℝ)] with L hreplace hL
  intro S hS P V inst probes r t U W hUlo hUhi hWlo hWhi k hk j hj i hi
    I patterns cuts bounds ζ K hbounds hsum hK ζt kt Kt D moment model hmodel
  have hL0 : 0 < L := by linarith
  have hN : 0 < 2 * Nat.ceil (L ^ (13/25 : ℝ)) :=
    Nat.mul_pos (by decide) (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL0 _))
  have hfinite := hreplace S hS probes r t U W hUlo hUhi hWlo hWhi k hk j hj i hi
    I patterns cuts bounds ζ K hbounds hsum hK
  have heq : Real.exp (-(E + 1) * (2 * Nat.ceil (L ^ (13/25 : ℝ))) * Real.log L) =
      L ^ (-(E + 1) * (2 * Nat.ceil (L ^ (13/25 : ℝ)) : ℕ)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      root_finite_error_as_power (F := E + 1) hL0 (2 * Nat.ceil (L ^ (13/25 : ℝ)))
  rw [heq] at hfinite
  exact root_central_moment_of_three_errors hL hN moment model hfinite hmodel
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_kernel_norm_le
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    ‖physicalRootPrimeKernel P V probes r t hrt Q h ξ i L R aux‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  rw [physicalRootPrimeKernel, norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
  exact repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ i _ _ aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_bound_sum_le_envelope
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (ξ : ℝ) :
    (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      repeatedBigPrimePatternBound probes r t Q ξ i) ≤
      repeatedBigFamilyEnvelope (Fintype.card G) J Q ξ := by
  apply (repeated_big_prime_pattern_bound_sum_le probes r t
    (fun g => (card_le_univ (probes g)).trans_eq (Fintype.card_fin J)) Q ξ).trans
  unfold repeatedBigFamilyEnvelope
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
  apply Nat.mul_le_mul_left
  rw [← card_union_of_disjoint hrt]
  exact card_le_univ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_root_pattern_power {scale q x : ℝ}
    (hscale : 0 < scale) (hq : 0 ≤ q) (hx : 0 ≤ x) (J ell : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ),
      S ⊆ candidatePIndices scale L → ∀ (probes : S → Finset (Fin J))
      (r t : Finset S), Disjoint r t → ∀ (Q : ℕ) (ξ : ℝ),
      (Q : ℝ) ≤ L ^ q → L ^ (-x) ≤ ξ →
      (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        repeatedBigPrimePatternBound probes r t Q ξ i) ≤ L ^ B := by
  obtain ⟨v, V, _, _, hpools⟩ := exists_candidate_P_pool_bounds hscale
  let a : ℝ := 2 / (5 * Real.log 2)
  let d : ℝ := (J : ℝ) * a * Real.log 2 + 4 * q + 2 * x
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  refine ⟨d + 1, by linarith, ?_⟩
  filter_upwards [hpools, eventually_ge_atTop (2 : ℝ)] with L hpools hL
  intro S hS probes r t hrt Q ξ hQ hξ
  have hL0 : 0 < L := by linarith
  have hcard : (Fintype.card S : ℝ) ≤ a * Real.log L := by
    simpa only [Fintype.card_coe] using
      (Nat.cast_le.mpr (card_le_card hS)).trans hpools.2.2.2.1
  calc
    _ ≤ repeatedBigFamilyEnvelope (Fintype.card S) J Q ξ :=
      repeated_big_prime_pattern_bound_sum_le_envelope probes r t hrt Q ξ
    _ ≤ 2 * L ^ d := repeated_big_family_envelope_le _ J Q (by linarith) ha hq hx hcard hQ hξ
    _ ≤ L * L ^ d := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (d + 1) := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_prime_central_moment
    {scale b Kpow q x E : ℝ} (hscale : 0 < scale) (hb : 0 < b)
    (hKpow : 0 ≤ Kpow) (hq : 0 ≤ q) (hx : 0 ≤ x) (hE : 0 ≤ E) (J ell : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices scale L →
      let P := fun g : S => candidatePBand (scale * L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1 / (p : ℝ)
      ∀ [∀ p : PhysicalPrime P, NeZero p.2.val]
        (probes : S → Finset (Fin J)) (r t : Finset S) (hrt : Disjoint r t)
        (Q : ℕ) (h ξ ζ : ℝ), (Q : ℝ) ≤ L ^ q → L ^ (-x) ≤ ξ →
      ∀ U W : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ W → W ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kpow : ℤ))
        (typeIIAdmissibleDeterminantBound L Kpow : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ i ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t
        (typeIISmoothDyadicScale U W (U*L^(-Kpow)) j) k).image (fun n => n.natAbs.log2),
      let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      let cuts := repeatedBigPrimePatternCut (ell := ell) probes r t
      let ζt := fun e (_ : RepeatedBigPrimePatternIndex (ell := ell) probes r t) =>
        if e % 2 = 0 then -ζ else ζ
      let kt := fun e (_ : RepeatedBigPrimePatternIndex (ell := ell) probes r t) =>
        if e % 2 = 0 then -k else k
      let Kt := fun e a u v aux => if e % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ a v u aux)
        else physicalRootPrimeKernel P V probes r t hrt Q h ξ a u v aux
      let D := max 1 (physicalOperatorStepBound P J ell patterns cuts (fun _ => k))
      let moment := physicalRootMoment V patterns cuts (1/2) ζt kt Kt (physicalDyadicStarts i)
        (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) D
      let model := physicalRootResidueModel V patterns cuts (1/2) ζt kt Kt
        (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1)
      ‖model‖ ≤ 2 * L ^ (-(E + 1) * (2 * Nat.ceil (L ^ (13/25 : ℝ)) : ℕ)) →
      moment.re ≤ (L ^ (-E)) ^ (2 * Nat.ceil (L ^ (13/25 : ℝ))) := by
  obtain ⟨B, hB, hbounds⟩ := exists_candidate_root_pattern_power hscale hq hx J ell
  filter_upwards [hbounds, eventually_candidate_signed_central_moment hscale hb hKpow hE hB J ell,
    eventually_gt_atTop (0 : ℝ)] with L hbounds hcentral hL
  intro S hS P V inst probes r t hrt Q h ξ ζ hQ hξ U W hUlo hUhi hWlo hWhi k hk j hj i hi
    patterns cuts ζt kt Kt D moment model hmodel
  have hξpos := (Real.rpow_pos_of_pos hL (-x)).trans_le hξ
  exact hcentral S hS probes r t U W hUlo hUhi hWlo hWhi k hk j hj i hi
    (RepeatedBigPrimePatternIndex (ell := ell) probes r t) patterns cuts
    (repeatedBigPrimePatternBound probes r t Q ξ) (fun _ => ζ)
    (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
    (fun a _ => repeated_big_prime_pattern_bound_nonneg probes r t Q ξ a)
    (hbounds S hS probes r t hrt Q ξ hQ hξ)
    (fun a _ u v aux => physical_root_prime_kernel_norm_le P V probes r t hrt Q h ξ hξpos a u v aux)
    hmodel
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateSelectedResidueBounds (c : ℝ) : Prop :=
  ∀ E z K : ℝ, 0 ≤ E → 0 ≤ z → 0 ≤ K →
    ∃ (J : ℕ) (w x q : ℝ), 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ q ∧
    ∀ᶠ L : ℝ in atTop,
      let S := candidatePIndices c L
      let P := fun g : S => candidatePBand (c * L) g.val
      let V := fun g : S => ∑ p ∈ P g, 1 / (p : ℝ)
      ∃ (probes : S → Finset (Fin J)) (r t : Finset S) (hrt : Disjoint r t) (Q : ℕ),
        (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) ∧ (Q : ℝ) ≤ L ^ q ∧
        ∀ [∀ p : PhysicalPrime P, NeZero p.2.val],
        ∀ ζ : ℝ, |ζ| ≤ L ^ z →
        ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
          (typeIIAdmissibleDeterminantBound L K : ℤ), k ≠ 0 →
        let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := 1) probes r t))
        let cuts := repeatedBigPrimePatternCut (ell := 1) probes r t
        let ζt := fun e (_ : RepeatedBigPrimePatternIndex (ell := 1) probes r t) =>
          if e % 2 = 0 then -ζ else ζ
        let kt := fun e (_ : RepeatedBigPrimePatternIndex (ell := 1) probes r t) =>
          if e % 2 = 0 then -k else k
        let Kt := fun e a u v aux => if e % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q (L ^ (-w)) (L ^ (-x)) a v u aux)
          else physicalRootPrimeKernel P V probes r t hrt Q (L ^ (-w)) (L ^ (-x)) a u v aux
        ‖physicalRootResidueModel V patterns cuts (1/2) ζt kt Kt
          (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1)‖ ≤
          2 * L ^ (-(E + 1) * (2 * Nat.ceil (L ^ (13/25 : ℝ)) : ℕ))
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_central_phase_bound (F η : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (ν : ℝ) (ζ : EuclideanSpace ℝ (Fin 3)) (u : ℝ),
      ‖ζ‖ ≤ L ^ F → ‖u‖ ≤ L ^ η →
      |-((2 * Real.pi * ν + 2 * Real.pi * ζ 2) + (-(2 * Real.pi * ν))) -
          2 * Real.pi * u| ≤ L ^ (max η F + 1) := by
  filter_upwards [eventually_original_endpoint_phase_bounds η F] with L hL
  intro ν ζ u hζ hu
  have he : -((2 * Real.pi * ν + 2 * Real.pi * ζ 2) + (-(2 * Real.pi * ν))) -
      2 * Real.pi * u = -(2 * Real.pi * u + 2 * Real.pi * ζ 2) := by ring
  rw [he, abs_neg]
  exact ((hL u ζ hu hζ).2 2).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem central_moment_precision_mono {L E F : ℝ} (hL : 1 ≤ L) (hEF : F ≤ E) (n : ℕ) :
    (L ^ (-E)) ^ n ≤ (L ^ (-F)) ^ n := by
  exact pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_le_rpow_of_exponent_le hL (neg_le_neg hEF)) n
end Bounty
open Finset Filter MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_central_moments_of_residue_bounds
    {c bWindow : ℝ} (hc : 0 < c) (hb : 0 < bWindow) (rQ : ℕ)
    (hmodel : CandidateSelectedResidueBounds c) :
    CandidateSelectedCentralMoments c bWindow rQ := by
  refine ⟨0, ?_⟩
  intro jStar _ Kdet hK D T F
  let E := max 0 D + 24
  let z := max 1 F + 1
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hz : 0 ≤ z := by dsimp [z]; linarith [le_max_left (1 : ℝ) F]
  obtain ⟨J, w, x, q, hw, hx, hq, hmodels⟩ := hmodel E z Kdet hE hz hK
  obtain ⟨v, V, _, _, hpools⟩ := exists_candidate_P_pool_bounds hc
  refine ⟨J, w, x, q, 1, hw, zero_lt_one, ?_⟩
  filter_upwards [hmodels, hpools, eventually_original_central_phase_bound F 1,
    eventually_actual_prime_central_moment hc hb hK hq hx hE J 1] with L hm hp hphase hactual
  intro hrQ hj take _ _ ν ζ _ hζ U W hUlo hUhi hWlo hWhi k hk hk0 j hjrange Z P mass
  let _ : ∀ p : PhysicalPrime P, NeZero p.2.val := fun p =>
    ⟨(((hp.2.2.2.2.2 p.1.val p.1.property).2.2 p.2.val p.2.property).1).ne_zero⟩
  obtain ⟨probes, r, t, hrt, Q, hbig, hQ, hbound⟩ := hm
  refine ⟨probes, r, t, hrt, hbig, Q, hQ, ?_⟩
  intro i hi
  filter_upwards [] with u
  intro hu
  let phase := -((2 * Real.pi * ν + 2 * Real.pi * ζ 2) + (-(2 * Real.pi * ν))) -
    2 * Real.pi * u
  have hphase' : |phase| ≤ L ^ z := hphase ν ζ u hζ hu
  have hmod := hbound phase hphase' k hk hk0
  have hmoment := hactual (candidatePIndices c L) (by intro i hi; exact hi) probes r t hrt Q
    (L ^ (-w)) (L ^ (-x)) phase hQ (le_refl _) U W hUlo hUhi hWlo hWhi k hk j hjrange i hi hmod
  have hprec : D + 1 + 23 ≤ E := by dsimp [E]; linarith [le_max_right (0 : ℝ) D]
  exact hmoment.trans (central_moment_precision_mono hp.1 hprec
    (2 * Nat.ceil (L ^ (13/25 : ℝ))))
end Bounty
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target_of_selected_residue_bounds
    (hmodel : ∀ c : ℝ, 0 < c → CandidateSelectedResidueBounds c) :
    (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  apply target_of_selected_central_moments
  intro c r hc _ _ bWindow hb
  exact candidate_selected_central_moments_of_residue_bounds hc hb r (hmodel c hc)
end Bounty.WeakZeroFree
end
section
section
section
open scoped Topology BigOperators Classical
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_conj {X : Type*} [Fintype X]
    (w : X → ℝ) (f : X → ℂ) :
    cleanActiveNorm w (fun x => (starRingEnd ℂ) (f x)) = cleanActiveNorm w f := by
  simp only [cleanActiveNorm, starRingEnd_apply, norm_star]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_conj
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigJointAverage (fun x => (starRingEnd ℂ) (f x)) =
      fun x => (starRingEnd ℂ) (physicalSmallBigJointAverage f x) := by
  funext s
  rw [physical_small_big_joint_average_eq_sum, physical_small_big_joint_average_eq_sum]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_symmetric_conj
    {G : Type*} [DecidableEq G] {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (fun x => (starRingEnd ℂ) (f x)) := by
  intro x g τ
  exact congrArg (starRingEnd ℂ) (hf x g τ)
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedSignedPrimePatternAction
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (time : ℕ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :=
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
    (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
    physicalMixedCoefficientAction (repeatedBigPrimePatternCut probes r t i) k V baseline ρ Vs q initial
      (fun a s e =>
        (if time % 2 = 0 then
          (starRingEnd ℂ) (repeatedBigPrimePatternWeight probes r t i *
            repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
              (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i)
                (physicalMixedCoefficientTarget (repeatedBigPrimePatternCut probes r t i) k a s e).2)
              (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i) s.2) a)
        else repeatedBigPrimePatternWeight probes r t i *
          repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
            (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i) s.2)
            (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i)
              (physicalMixedCoefficientTarget (repeatedBigPrimePatternCut probes r t i) k a s e).2) a) *
        φ i a s e) f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_signed_prime_pattern_action_of_odd
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (time : ℕ) (htime : time % 2 ≠ 0)
    (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedSignedPrimePatternAction V baseline ρ Vs q probes r t hrt Q h ξ time k initial φ f =
      physicalMixedPrimePatternAction V baseline ρ Vs q probes r t hrt Q h ξ k initial φ f := by
  simp only [physicalMixedSignedPrimePatternAction, if_neg htime, physicalMixedPrimePatternAction]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_signed_prime_pattern_action_of_even
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (time : ℕ) (htime : time % 2 = 0)
    (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedSignedPrimePatternAction V baseline ρ Vs q probes r t hrt Q h ξ time k initial φ f =
      let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
        (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
      ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        physicalMixedCoefficientAction (repeatedBigPrimePatternCut probes r t i) k V baseline ρ Vs q initial
          (fun a s e =>
            (starRingEnd ℂ) (repeatedBigPrimePatternWeight probes r t i *
              repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
                (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i)
                  (physicalMixedCoefficientTarget (repeatedBigPrimePatternCut probes r t i) k a s e).2)
                (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i) s.2) a) *
            φ i a s e) f := by
  simp only [physicalMixedSignedPrimePatternAction, if_pos htime]
end
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_mixed_signed_prime_pattern_projected_norm_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G] (Ps : S → Finset ℕ)
      [∀ p : PhysicalPrime Ps, NeZero p.2.val] (P : G → Finset ℕ)
      [∀ g (p : P g), NeZero p.val] (J B m : ℕ)
      (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ)
      (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t),
      (∀ g, (probes g).card ≤ m) → ∀ (Q : ℕ) (h ξ : ℝ), 0 < ξ →
      ∀ (time : ℕ) (k : ℤ) (initial : ∀ g, Finset (P g)), (∀ s, vs ≤ Vs s) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
      ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      ∀ (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
          PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ),
      (∀ i a s e, ‖φ i a s e‖ ≤ 1) →
      ∀ f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => f (s,x))) →
      let μ := fun g => tiltedPhysicalBirthLaw V g (baseline g)
      let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
      cleanActiveNorm (physicalSmallBigMeasure Vs W)
        (physicalSmallBigJointAverage (physicalMixedSignedPrimePatternAction V baseline ρ Vs q
          probes r t hrt Q h ξ time k initial φ (physicalSmallBigJointAverage f))) ≤
      repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ * A ^ Fintype.card S *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ Fintype.card G) *
          cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_mixed_coefficient_projected_norm_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ J B m V baseline ρ Vs probes r t hrt hp Q h ξ hξ time k initial hVs hMass hbaseline
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi φ hφ f hf μ W
  let C := repeatedBigPrimePatternCut (ell := ell) probes r t
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
    (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  let K := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
  let b := repeatedBigPrimePatternBound (ell := ell) probes r t Q ξ
  let Ψ := fun i a s (e : PhysicalMixedCoefficientEvent (B := B) (C i) k a s) =>
    (if time % 2 = 0 then
      (starRingEnd ℂ) (repeatedBigPrimePatternWeight probes r t i * K i
        (physicalMixedRepeatedLabels (C i) (physicalMixedCoefficientTarget (C i) k a s e).2)
        (physicalMixedRepeatedLabels (C i) s.2) a)
    else repeatedBigPrimePatternWeight probes r t i * K i
      (physicalMixedRepeatedLabels (C i) s.2)
      (physicalMixedRepeatedLabels (C i) (physicalMixedCoefficientTarget (C i) k a s e).2) a) *
      φ i a s e
  have hb : ∀ i, 0 ≤ b i := repeated_big_prime_pattern_bound_nonneg probes r t Q ξ
  have hΨ : ∀ i a s e, ‖Ψ i a s e‖ ≤ b i := by
    intro i a s e
    dsimp only [Ψ]
    split_ifs
    · rw [norm_mul, starRingEnd_apply, norm_star, norm_mul,
        repeated_big_prime_pattern_weight_norm, one_mul]
      exact (mul_le_mul_of_nonneg_right
        (repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ i _ _ a)
        (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (hφ i a s e) (hb i)).trans_eq (mul_one _))
    · rw [norm_mul, norm_mul, repeated_big_prime_pattern_weight_norm, one_mul]
      exact (mul_le_mul_of_nonneg_right
        (repeated_big_prime_pattern_kernel_norm_le P V probes r t hrt Q h ξ hξ i _ _ a)
        (norm_nonneg _)).trans
          ((mul_le_mul_of_nonneg_left (hφ i a s e) (hb i)).trans_eq (mul_one _))
  have hsum : ∑ i, b i ≤ repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ := by
    apply (repeated_big_prime_pattern_bound_sum_le (ell := ell) probes r t hp Q ξ).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    apply Nat.mul_le_mul_left
    rw [← card_union_of_disjoint hrt]
    exact card_le_univ _
  have hμ : ∀ g p, 0 ≤ μ g p := fun g p =>
    tiltedPhysicalBirthLaw_nonneg V g (baseline g) (hvmin.trans_le (hVlo g)).le
      (fun p => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hbaseline g p).1) p
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  let u := fun i => physicalSmallBigJointAverage
    (physicalMixedCoefficientAction (C i) k V baseline ρ Vs q initial (Ψ i)
      (physicalSmallBigJointAverage f))
  have heq : physicalSmallBigJointAverage (physicalMixedSignedPrimePatternAction V baseline ρ Vs q
      probes r t hrt Q h ξ time k initial φ (physicalSmallBigJointAverage f)) = ∑ i, u i :=
    physical_small_big_joint_average_sum _
  calc
    _ = cleanActiveNorm (physicalSmallBigMeasure Vs W) (∑ i, u i) := by
      congr 1
    _ ≤ ∑ i, cleanActiveNorm (physicalSmallBigMeasure Vs W) (u i) :=
      clean_active_norm_sum_le _
        (physical_small_big_measure_nonneg Vs (fun s => hvs.trans_le (hVs s)) W hW) univ u
    _ ≤ ∑ i, b i * A ^ Fintype.card S *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ Fintype.card G) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
      apply sum_le_sum
      intro i _
      exact hbound S G Ps P J B (C i) k V baseline ρ Vs initial hVs hMass hbaseline
        v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi (ell+m)
        (fun g => Nat.add_le_add_left (repeated_big_prime_pattern_cut_card_le probes r t hp i g) ell)
        (Ψ i) (b i) (hb i) (hΨ i) f hf
    _ = (∑ i, b i) * A ^ Fintype.card S *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ Fintype.card G) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by rw [sum_mul, sum_mul, sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsum (pow_nonneg (zero_le_one.trans hA) _))
        (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
end Bounty
open Finset Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  [∀ g (p : P g), NeZero p.val] {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_signed_prime_pattern_memory_symmetric
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (time : ℕ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (hφ : ∀ i a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
      (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
      (e : PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s),
      φ i a (s.1, productMemoryReindex s.2 τ)
        (physicalMixedCoefficientReindex (repeatedBigPrimePatternCut probes r t i) k a s τ e) = φ i a s e)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s,x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalMixedSignedPrimePatternAction V baseline ρ Vs q probes r t hrt Q h ξ time k initial φ f (s,x)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro s x g τ
  unfold physicalMixedSignedPrimePatternAction
  simp only [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  apply physical_mixed_coefficient_signed_memory_symmetric _ _ _ _ _ _ _ _ _ _ f hf s x g τ
  intro a y σ e
  rw [physical_mixed_target_labels_reindex, hφ i a y σ e]
  rfl
variable [DecidableEq S]
end
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
  {C D : G → Finset (Fin J)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalAuxCutTransport (h : C = D) (a : PhysicalAuxLabels P C) :
    PhysicalAuxLabels P D := h ▸ a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedEventCutTransport (h : C = D) (k : ℤ)
    {a : PhysicalAuxLabels P C}
    {s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)}
    (e : PhysicalMixedCoefficientEvent C k a s) :
    PhysicalMixedCoefficientEvent D k (physicalAuxCutTransport h a) s := by
  subst D
  exact e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedPhaseCutTransport (h : C = D) (k : ℤ)
    (φ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ) :
    ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent D k a s → ℂ := h ▸ φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] [DecidableEq G] in
theorem physical_aux_cut_transport_apply (h : C = D) (a : PhysicalAuxLabels P C)
    (g : G) (j : D g) :
    physicalAuxCutTransport h a g j = a g ⟨j.val, by rw [h]; exact j.property⟩ := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_phase_cut_transport_apply_reverse (h : C = D) (k : ℤ)
    (φ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (a : PhysicalAuxLabels P D)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent D k a s) :
    physicalMixedPhaseCutTransport h k φ a s e =
      φ (physicalAuxCutTransport h.symm a) s (physicalMixedEventCutTransport h.symm k e) := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_phase_cut_transport_kernel_residual (h : C = D)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P D → ℂ)
    (ζ θ : ℝ) (k : ℤ)
    (sourceGate targetGate : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (decoration : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ) :
    physicalMixedPhaseCutTransport h k (fun a s e =>
      K (physicalMixedRepeatedLabels C s.2)
        (physicalMixedRepeatedLabels C (physicalMixedCoefficientTarget C k a s e).2)
        (physicalAuxCutTransport h a) *
      physicalMixedFullResidualPhase C ζ θ k sourceGate targetGate a s e * decoration a s e) =
    fun a s e =>
      K (physicalMixedRepeatedLabels D s.2)
        (physicalMixedRepeatedLabels D (physicalMixedCoefficientTarget D k a s e).2) a *
      physicalMixedFullResidualPhase D ζ θ k sourceGate targetGate a s e *
        physicalMixedPhaseCutTransport h k decoration a s e := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_action_cut_transport (h : C = D) (k : ℤ)
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (φ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedCoefficientAction D k V baseline ρ Vs q initial
      (physicalMixedPhaseCutTransport h k φ) f =
    physicalMixedCoefficientAction C k V baseline ρ Vs q initial φ f := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_sum_reindex_cut
    {I K : Type} [Fintype I] [Fintype K] (index : I ≃ K)
    (cuts : K → G → Finset (Fin J)) (cuts' : I → G → Finset (Fin J))
    (hcuts : ∀ i, cuts (index i) = cuts' i) (k : K → ℤ)
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (φ : ∀ i a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent (cuts i) (k i) a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) :
    (∑ i : K, physicalMixedCoefficientAction (cuts i) (k i) V baseline ρ Vs q initial
      (φ i) f s) =
    ∑ i : I, physicalMixedCoefficientAction (cuts' i) (k (index i)) V baseline ρ Vs q initial
      (physicalMixedPhaseCutTransport (hcuts i) (k (index i)) (φ (index i))) f s := by
  rw [← index.sum_comp]
  apply sum_congr rfl
  intro i _
  exact congrFun (physical_mixed_coefficient_action_cut_transport (hcuts i) (k (index i))
    V baseline ρ Vs q initial (φ (index i)) f).symm s
end
end Bounty
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  [∀ g (p : P g), NeZero p.val] {J ell B : ℕ}
  {C D : G → Finset (Fin J)}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g (p : P g), NeZero p.val] in
theorem physical_mixed_phase_cut_transport_reindex
    (h : C = D) (k : ℤ)
    (φ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (hφ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
      (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
      (e : PhysicalMixedCoefficientEvent C k a s),
      φ a (s.1, productMemoryReindex s.2 τ) (physicalMixedCoefficientReindex C k a s τ e) =
        φ a s e)
    (a : PhysicalAuxLabels P D)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
    (e : PhysicalMixedCoefficientEvent D k a s) :
    physicalMixedPhaseCutTransport h k φ a (s.1, productMemoryReindex s.2 τ)
      (physicalMixedCoefficientReindex D k a s τ e) =
        physicalMixedPhaseCutTransport h k φ a s e := by
  subst D
  exact hφ a s τ e
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_return_phase_conj (θ : ℝ) (h : ℤ) :
    (starRingEnd ℂ) (physicalReturnPhase θ h) = physicalReturnPhase (-θ) h := by
  unfold physicalReturnPhase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, Complex.ofReal_neg]
  ring
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_action_conj
    (C : G → Finset (Fin J)) (k : ℤ)
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (Φ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) :
    (starRingEnd ℂ) (physicalMixedCoefficientAction C k V baseline ρ Vs q initial Φ f s) =
      physicalMixedCoefficientAction C k V baseline ρ Vs q initial
        (fun a y e => (starRingEnd ℂ) (Φ a y e)) (fun y => (starRingEnd ℂ) (f y)) s := by
  simp only [physicalMixedCoefficientAction, physicalSmallBigFullPhasedAction,
    physicalSmallBigPhasedAction, map_sum, map_mul, Complex.conj_ofReal,
    apply_ite, map_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_concrete_residual_conj
    (C : G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ) (Fs : ∀ g, Finset (Ps g))
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    (starRingEnd ℂ) (physicalMixedFullResidualPhase C ζ θ k
      cleanMixedSourceGate (cleanMixedTargetGate Fs) a s e) =
    physicalMixedFullResidualPhase C (-ζ) (-θ) k
      cleanMixedSourceGate (cleanMixedTargetGate Fs) a s e := by
  unfold physicalMixedFullResidualPhase
  dsimp only
  split_ifs <;> simp only [map_mul, map_zero,
    cleanMixedSourceGate_conj, cleanMixedTargetGate_conj,
    ← physical_phase_reverse, physical_return_phase_conj]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternSwapEquiv
    {G : Type} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) :
    RepeatedBigPrimePatternIndex (ell := ell) probes r t ≃
      RepeatedBigPrimePatternIndex (ell := ell) probes t r :=
  Equiv.sumCongr (Equiv.refl Unit) (Equiv.prodComm _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_cut_swap
    {G : Type} [DecidableEq G] {J ell : ℕ}
    (A B : Finset (RepeatedBigFlatIndex G J ell)) :
    repeatedBigAuxCut B A = repeatedBigAuxCut A B := by
  funext g
  simp only [repeatedBigAuxCut, union_comm B A]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_swap_cut
    {G : Type} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
    repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i) =
      repeatedBigPrimePatternCut probes r t i := by
  cases i with
  | inl u => rfl
  | inr ab => exact repeated_big_aux_cut_swap ab.1.val ab.2.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_swap_weight
    {G : Type} [DecidableEq G] {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
    repeatedBigPrimePatternWeight probes t r (repeatedBigPrimePatternSwapEquiv probes r t i) =
      repeatedBigPrimePatternWeight probes r t i := by
  cases i with
  | inl u => rfl
  | inr ab =>
    change -(-1 : ℂ) ^ (ab.2.val.card + ab.1.val.card) =
      -(-1 : ℂ) ^ (ab.1.val.card + ab.2.val.card)
    rw [Nat.add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_aux_split_swap
    {G : Type} [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hU' : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ B ∪ A)
    (hAB : Disjoint A B) (a : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    repeatedBigAuxSplitEquiv P B A hU' hAB.symm
      (physicalAuxCutTransport (repeated_big_aux_cut_swap A B).symm a) =
    ((repeatedBigAuxSplitEquiv P A B hU hAB a).2,
      (repeatedBigAuxSplitEquiv P A B hU hAB a).1) := by
  apply Prod.ext
  · funext x
    rcases x with ⟨⟨g, j | j⟩, hx⟩
    · change physicalAuxCutTransport (repeated_big_aux_cut_swap A B).symm a g
        ⟨j, (mem_repeatedBigAuxCut B A g j).mpr (mem_union_left A hx)⟩ =
        a g ⟨j, (mem_repeatedBigAuxCut A B g j).mpr (mem_union_right A hx)⟩
      rw [physical_aux_cut_transport_apply]
    · exact (hU g j (mem_union_right A hx)).elim
  · funext x
    rcases x with ⟨⟨g, j | j⟩, hx⟩
    · change physicalAuxCutTransport (repeated_big_aux_cut_swap A B).symm a g
        ⟨j, (mem_repeatedBigAuxCut B A g j).mpr (mem_union_right B hx)⟩ =
        a g ⟨j, (mem_repeatedBigAuxCut A B g j).mpr (mem_union_left B hx)⟩
      rw [physical_aux_cut_transport_apply]
    · exact (hU g j (mem_union_left B hx)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_coefficient_swap
    {G : Type} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hU' : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ B ∪ A)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (L R : RepeatedBigLists P J ell) (a : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    repeatedBigPrimeCoefficient P V B A hU' hAB.symm Q h keptB keptA L R
      (physicalAuxCutTransport (repeated_big_aux_cut_swap A B).symm a) =
    repeatedBigPrimeCoefficient P V A B hU hAB Q h keptA keptB R L a := by
  unfold repeatedBigPrimeCoefficient
  rw [repeated_big_aux_split_swap P A B hU hU' hAB a]
  exact mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_swap_kernel
    {G : Type} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : RepeatedBigLists P J ell)
    (a : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    repeatedBigPrimePatternKernel P V probes t r hrt.symm Q h kept
      (repeatedBigPrimePatternSwapEquiv probes r t i) L R
      (physicalAuxCutTransport (repeated_big_prime_pattern_swap_cut probes r t i).symm a) =
    repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i R L a := by
  cases i with
  | inl u => rfl
  | inr ab =>
    exact repeated_big_prime_coefficient_swap P V ab.1.val ab.2.val _ _ _ Q h
      (kept ab.1.val) (kept ab.2.val) L R a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_swap_weighted_kernel
    {G : Type} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : RepeatedBigLists P J ell)
    (a : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    repeatedBigPrimePatternWeight probes t r (repeatedBigPrimePatternSwapEquiv probes r t i) *
      repeatedBigPrimePatternKernel P V probes t r hrt.symm Q h kept
        (repeatedBigPrimePatternSwapEquiv probes r t i) L R
        (physicalAuxCutTransport (repeated_big_prime_pattern_swap_cut probes r t i).symm a) =
    repeatedBigPrimePatternWeight probes r t i *
      repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i R L a :=
  congrArg₂ (fun z w : ℂ => z * w)
    (repeated_big_prime_pattern_swap_weight probes r t i)
    (repeated_big_prime_pattern_swap_kernel P V probes r t hrt Q h kept i L R a)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] [DecidableEq G] in
theorem aux_cut_transport_inverse {C D : G → Finset (Fin J)}
    (h : C = D) (a : PhysicalAuxLabels P C) :
    physicalAuxCutTransport h.symm (physicalAuxCutTransport h a) = a := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coefficient_kernel_cut_transport {C D : G → Finset (Fin J)}
    (hcut : C = D) (k : ℤ)
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P D → ℂ)
    (ζ θ : ℝ) (Fs : ∀ g, Finset (Ps g))
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedCoefficientAction C k V baseline ρ Vs q initial
      (fun a y e => K (physicalMixedRepeatedLabels C y.2)
        (physicalMixedRepeatedLabels C (physicalMixedCoefficientTarget C k a y e).2)
        (physicalAuxCutTransport hcut a) *
        physicalMixedFullResidualPhase C ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a y e) f =
    physicalMixedCoefficientAction D k V baseline ρ Vs q initial
      (fun a y e => K (physicalMixedRepeatedLabels D y.2)
        (physicalMixedRepeatedLabels D (physicalMixedCoefficientTarget D k a y e).2) a *
        physicalMixedFullResidualPhase D ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a y e) f := by
  subst D
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_signed_prime_even_eq_conj_swapped
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ ζ θ : ℝ) (time : ℕ) (htime : time % 2 = 0)
    (k : ℤ) (initial : ∀ g, Finset (P g)) (Fs : ∀ g, Finset (Ps g))
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedSignedPrimePatternAction V baseline ρ Vs q probes r t hrt Q h ξ time k initial
      (fun i => physicalMixedFullResidualPhase (repeatedBigPrimePatternCut probes r t i)
        ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs)) f =
    fun s => (starRingEnd ℂ)
      (physicalMixedPrimePatternAction V baseline ρ Vs q probes t r hrt.symm Q h ξ k initial
        (fun i => physicalMixedFullResidualPhase (repeatedBigPrimePatternCut probes t r i)
          (-ζ) (-θ) k cleanMixedSourceGate (cleanMixedTargetGate Fs))
        (fun y => (starRingEnd ℂ) (f y)) s) := by
  funext s
  rw [physical_mixed_signed_prime_pattern_action_of_even V baseline ρ Vs q
    probes r t hrt Q h ξ time htime k initial]
  symm
  simp only [physicalMixedPrimePatternAction, Finset.sum_apply, map_sum]
  rw [← (repeatedBigPrimePatternSwapEquiv (ell := ell) probes r t).sum_comp]
  apply sum_congr rfl
  intro i _
  rw [physical_mixed_coefficient_action_conj]
  have hstar (z : ℂ) : (starRingEnd ℂ) ((starRingEnd ℂ) z) = z := star_star z
  simp only [map_mul, physical_mixed_concrete_residual_conj, neg_neg, hstar]
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
    (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  let hcut := repeated_big_prime_pattern_swap_cut (ell := ell) probes r t i
  let K := fun (L R : RepeatedBigLists P J ell)
      (a : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) =>
    (starRingEnd ℂ) (repeatedBigPrimePatternWeight probes r t i *
      repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i R L a)
  have hK (L R : RepeatedBigLists P J ell)
      (a : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes t r
        (repeatedBigPrimePatternSwapEquiv probes r t i))) :
      (starRingEnd ℂ) (repeatedBigPrimePatternWeight probes t r
          (repeatedBigPrimePatternSwapEquiv probes r t i)) *
        (starRingEnd ℂ) (repeatedBigPrimePatternKernel P V probes t r hrt.symm Q h kept
          (repeatedBigPrimePatternSwapEquiv probes r t i) L R a) =
      K L R (physicalAuxCutTransport hcut a) := by
    have hb := repeated_big_prime_pattern_swap_weighted_kernel P V probes r t hrt Q h kept
      i L R (physicalAuxCutTransport hcut a)
    rw [aux_cut_transport_inverse] at hb
    simpa only [K, map_mul] using congrArg (starRingEnd ℂ) hb
  trans physicalMixedCoefficientAction
    (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i))
    k V baseline ρ Vs q initial
    (fun a y e => K
      (physicalMixedRepeatedLabels
        (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i)) y.2)
      (physicalMixedRepeatedLabels
        (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i))
        (physicalMixedCoefficientTarget
          (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i))
          k a y e).2)
      (physicalAuxCutTransport hcut a) *
      physicalMixedFullResidualPhase
        (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i))
        ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a y e) f s
  · congr 1
    funext a y e
    exact congrArg (fun z : ℂ => z * physicalMixedFullResidualPhase
      (repeatedBigPrimePatternCut probes t r (repeatedBigPrimePatternSwapEquiv probes r t i))
      ζ θ k cleanMixedSourceGate (cleanMixedTargetGate Fs) a y e) (hK _ _ a)
  · simpa only [K, map_mul] using congrFun
      (coefficient_kernel_cut_transport hcut k V baseline ρ Vs q initial K ζ θ Fs f) s
end
end Bounty
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
end
section
section
namespace Bounty
section Multiplication
variable {K L X : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (update : ∀ k, L → (x : X) → E k x → L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_mul
    (a b : ∀ k, L → (x : X) → E k x → ℂ)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update (fun k l x e => a k l x e * b k l x e) ks l x p =
      deterministicLedgerPhase E target update a ks l x p *
      deterministicLedgerPhase E target update b ks l x p := by
  induction ks generalizing l x with
  | nil => simp only [deterministicLedgerPhase, mul_one]
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    simp only [deterministicLedgerPhase, ih]
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem deterministic_ledger_phase_mul_local
    (a : ∀ k, L → (x : X) → E k x → ℂ) (b : ∀ k x, E k x → ℂ)
    (ks : List K) (l : L) (x : X) (p : FiniteEventPath E target ks x) :
    deterministicLedgerPhase E target update (fun k l x e => a k l x e * b k x e) ks l x p =
      deterministicLedgerPhase E target update a ks l x p *
      finiteEventLocalPhase E target b ks x p := by
  rw [deterministic_ledger_phase_mul, deterministic_ledger_local_phase]
end Multiplication
end Bounty
end
section
open scoped Classical
namespace Bounty
section Combined
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullCombinedPhase
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullLedgerEvent C k tag (H, x)) : ℂ :=
  physicalFullLedgerEventPhase C k ω β ρ V tag (H, x) e *
    physicalFullKeyCoefficientPhase C k ζ coeff tag x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_history
    (steps : List (Option (I ⊕ K))) (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (physicalFullCombinedPhase C k ω β ρ V ζ coeff)
      steps (fullActiveInitialLedger x) x p =
    physicalFullHistoryPhase C k ω β ρ V steps x p *
      finiteEventLocalPhase
        (FullPermutationMixedEvent (fun g (p : P g) => p.val)
          (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
          (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
          (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
          (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
        (physicalFullKeyCoefficientPhase C k ζ coeff) steps x p := by
  unfold physicalFullCombinedPhase physicalFullHistoryPhase
  exact deterministic_ledger_phase_mul_local _ _ _ _ _ steps (fullActiveInitialLedger x) x p
end Combined
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveLocalPhase :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  physicalFullCombinedPhase (I := Fin (n + 2)) (B := B) Cb kb
    (fun key _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cb key) aux)
    β ρ (fun g => V (e.symm g).val) (fun _ => 0)
    (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveHistory
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) : ℂ :=
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  deterministicLedgerPhase
    (FullPermutationMixedEvent (fun g (p : P (e.symm g).val) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key)))
    (fullPermutationMixedEventTarget (fun g (p : P (e.symm g).val) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key)))
    (fullMixedLedgerUpdate (fun g (p : P (e.symm g).val) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)) B
      (fun key _ => PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key))
      (fun key => physicalFullEdgeDelta (Cb key) (kb key)) (fun key => physicalFullEdgeD (Cb key)))
    (physicalRootEffectiveLocalPhase (n := n) groups e patterns C hC k V ζ K θ β ρ)
    (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2)
    (fullActiveInitialLedger x) x path
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_remainder_history
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) :
    physicalRootEffectiveRemainder groups e patterns C hC k pl V ζ K θ β ρ x path =
      physicalRootEffectiveHistory groups e patterns C hC k V ζ K θ β ρ pl x path := by
  unfold physicalRootEffectiveRemainder physicalRootEffectiveHistory
    physicalRootEffectiveLocalPhase physicalEffectivePlanCoefficientPhase
  dsimp only
  exact (physical_full_combined_history _ _ _ _ _ _ _ _ _ x path).symm
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Combined
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullCombinedEdgePhase
    (j : K) (H : (g : Fin N) → Finset (P g)) (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullEdgeEvent (C j) (k j) x) : ℂ :=
  physicalFullGlobalEdgePhase (C j) (k j) H (ω j) (fun g p => β g p / V g) ρ V x e *
    physicalActiveCoefficient (C j) (C j) (C j) (ζ j) (coeff j)
      (fun g => (x g).1)
      (fun g => (fullActiveEdgeEventTarget (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun _ => PhysicalAuxLabels P (C j)) (physicalFullEdgeDelta (C j) (k j))
        (physicalFullEdgeD (C j)) x e g).1) e.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_phase_eq_ledger
    (tag : Option (I ⊕ K)) (H : (g : Fin N) → Finset (P g))
    (x : PhysicalFullBoundedState P J ell B) (e : PhysicalFullLedgerEvent C k tag (H,x)) :
    physicalFullCombinedPhase C k ω β ρ V ζ coeff tag H x e =
      fullMixedLedgerPhase (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
        (physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff) tag (H,x) e := by
  cases tag with
  | none => simp only [physicalFullCombinedPhase, physicalFullKeyCoefficientPhase, mul_one]; rfl
  | some tag =>
    cases tag with
    | inl j => simp only [physicalFullCombinedPhase, physicalFullKeyCoefficientPhase, mul_one]; rfl
    | inr j => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_edge_birth_factor
    (j : K) (H : (g : Fin N) → Finset (P g)) (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullEdgeEvent (C j) (k j) x) :
    physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff j H x e =
      (if FullMixedLocalBirthAvoids (J := I) (fun g (p : P g) => p.val)
          (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
          (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
          H (some (.inr j)) x e ∧
        FullMixedLocalBirthDistinct (J := I) (fun g (p : P g) => p.val)
          (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
          (fun j _ => PhysicalAuxLabels P (C j))
          (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
          (some (.inr j)) x e then 1 else 0) *
        physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff j (fun _ => ∅) x e := by
  erw [full_mixed_edge_birth_avoids_iff, full_mixed_edge_birth_distinct_iff]
  unfold physicalFullCombinedEdgePhase
  rw [physical_full_global_birth_factor (C j) (k j) H (ω j) (fun g p => β g p / V g) ρ V x e]
  rw [mul_assoc]
  split_ifs <;> rfl
end Combined
end Bounty
end
section
open scoped Classical
namespace Bounty
section Combined
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullCombinedInducedPhase (steps : List (Option (I ⊕ K))) :=
  fullMixedLedgerInducedPhase (fun g (p : P g) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    steps fullActiveInitialLedger
    (finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
      (fullMixedLedgerPhase (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
        (physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff)) steps)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_induced (steps : List (Option (I ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    deterministicLedgerPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
      (physicalFullCombinedPhase C k ω β ρ V ζ coeff)
      steps (fullActiveInitialLedger x) x p =
      physicalFullCombinedInducedPhase C k ω β ρ V ζ coeff steps x p := by
  have hphase : (fun tag (s : FullMixedLedgerState (fun g (p : P g) => p.val)
      (M := fun _ => J + ell) B) e =>
      physicalFullCombinedPhase C k ω β ρ V ζ coeff tag s.1 s.2 e) =
      fullMixedLedgerPhase (J := I) (fun g (p : P g) => p.val)
        (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
        (fun j _ => PhysicalAuxLabels P (C j))
        (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
        (physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff) := by
    funext tag s e
    exact physical_full_combined_phase_eq_ledger C k ω β ρ V ζ coeff tag s.1 s.2 e
  rw [deterministic_ledger_phase_eq_lifted, hphase]
  rfl
end Combined
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_remainder_induced
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (path : PhysicalEffectivePlannedBigPath
      (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2 x) :
    let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
        fun g => C key.2.1.val (e.symm g).val
    let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
      (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
        k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
    let steps := physicalMixedBigSteps
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
    physicalRootEffectiveRemainder groups e patterns C hC k pl V ζ K θ β ρ x path =
      physicalFullCombinedInducedPhase Cb kb
        (fun key _ aux => physicalAuxMass (fun g => V (e.symm g).val) (Cb key) aux)
        β ρ (fun g => V (e.symm g).val) (fun _ => 0)
        (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) steps x path := by
  dsimp only
  rw [physical_root_effective_remainder_history]
  unfold physicalRootEffectiveHistory physicalRootEffectiveLocalPhase
  dsimp only
  exact physical_full_combined_induced _ _ _ _ _ _ _ _ _ x path
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Combined
variable {I K Ω : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → P g → ℝ) (q : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (ζ : K → ℝ)
  (coeff : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
  (steps : List (Option (I ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_combined_forest_expansion
    (paths : Finset Ω) (x : Ω → PhysicalFullBoundedState P J ell B)
    (p : ∀ a, FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps (x a))
    (hx : ∀ a ∈ paths, FullActiveInjective (x a))
    (hcover : ∀ a ∈ paths, FullMixedLedgerCovers (fun g (p : P g) => p.val) B
      (fullActiveInitialLedger (x a), x a))
    (F : Ω → ℂ) (encode : ((g : Fin N) × P g) → ℤ) (hinj : Function.Injective encode) :
    let sizes := fun g (p : P g) => p.val
    let shared := fun j g => physicalFullSharedIndices (ell := ell) (C j g)
    let aux := fun j (_ : SharedActiveLabels (fun g => ↥(P g)) (shared j)) => PhysicalAuxLabels P (C j)
    let delta := fun j => physicalFullEdgeDelta (C j) (k j)
    let displacement := fun j => physicalFullEdgeD (C j)
    (∑ a ∈ paths, F a *
      (finiteEventPathWeight (FullPermutationMixedEvent sizes shared B aux delta displacement)
        (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
        (fullPermutationMixedEventWeight sizes shared B aux delta displacement ω
          (fun g p => β g p / V g) q ρ V) steps (x a) (p a) : ℂ) *
      physicalFullCombinedInducedPhase C k ω β ρ V ζ coeff steps (x a) (p a)) =
    ∑ code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps)),
      (-1 : ℂ) ^ birthForestRank code * birthForestPathSum paths
        (fun a => F a * fullMixedCommonResidualWeight sizes shared B aux delta displacement
          (physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff) ω
          (fun g p => β g p / V g) q ρ V steps (x a) (p a))
        (fun a => fullMixedCommonIndexedPerformed sizes shared B aux delta displacement steps (x a) (p a))
        (fun a => fullMixedCommonIndexedValue sizes shared B aux delta displacement steps encode (x a) (p a)) code := by
  dsimp only
  exact full_mixed_common_ledger_forest_expansion (fun g (p : P g) => p.val)
    (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
    (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    (physicalFullCombinedEdgePhase C k ω β ρ V ζ coeff) ω (fun g p => β g p / V g) q ρ V steps
    (physical_full_combined_edge_birth_factor C k ω β ρ V ζ coeff)
    paths x p hx hcover F encode hinj
end Combined
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveForestAction
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      (physicalMixedBigSteps ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2))))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  birthForestPathSum univ
    (fun path =>
      physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
        (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
        (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
        (physicalGroupResidueVector r) pl.1 pl.2 x path *
      f (finiteEventPathTerminal (FullPermutationMixedEvent sizes shared B aux delta displacement)
        (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x path) *
      fullMixedCommonResidualWeight sizes shared B aux delta displacement
        (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
          (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ))
        omega (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) steps x path)
    (fullMixedCommonIndexedPerformed sizes shared B aux delta displacement steps x)
    (fun path i => fullMixedCommonBirthLabel sizes shared B aux delta displacement steps x path
      (fullMixedCommonBirthOrder (fun _ : Fin M => J + ell) B steps i)) code
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_path_sum_forests
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x)
    (hcover : FullMixedLedgerCovers (fun g (p : P (e.symm g).val) => p.val) B
      (fullActiveInitialLedger x, x)) :
    physicalRootEffectivePathSum groups e patterns C hC k pl V q ζ K r θ β retention ρ f x =
      ∑ code, (-1 : ℂ) ^ birthForestRank code *
        physicalRootEffectiveForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ code f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  let F := fun path : FullPermutationMixedPath sizes shared B aux delta displacement steps x =>
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path *
    f (finiteEventPathTerminal (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x path)
  have h := physical_full_combined_forest_expansion Cb kb omega β retention ρ
    (fun g => V (e.symm g).val) (fun _ => 0)
    (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) steps
    univ (fun _ : FullPermutationMixedPath sizes shared B aux delta displacement steps x => x)
    (fun path => path) (fun _ _ => hx) (fun _ _ => hcover) F encode hinj
  dsimp only at h
  calc
    _ = ∑ path : FullPermutationMixedPath sizes shared B aux delta displacement steps x,
        F path *
          (finiteEventPathWeight (FullPermutationMixedEvent sizes shared B aux delta displacement)
            (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
            (fullPermutationMixedEventWeight sizes shared B aux delta displacement omega
              (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)) steps x path : ℂ) *
          physicalFullCombinedInducedPhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
            (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ) steps x path := by
      rw [physical_root_effective_path_action]
      unfold fullPermutationMixedPathAction finiteEventPathAction
      apply sum_congr
      · exact congrArg (fun inst : Fintype _ => @Finset.univ _ inst) (Subsingleton.elim _ _)
      · intro path _
        rw [physical_root_effective_phase_factor, physical_root_effective_remainder_induced]
        dsimp only [F]
        ring
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro code _
      apply congrArg (fun z : ℂ => (-1 : ℂ) ^ birthForestRank code * z)
      unfold physicalRootEffectiveForestAction birthForestPathSum
      apply sum_congr rfl
      intro path _
      have hc := optional_forest_encoding_iff
        (fullMixedCommonIndexedPerformed sizes shared B aux delta displacement steps x path)
        (fun i => fullMixedCommonBirthLabel sizes shared B aux delta displacement steps x path
          (fullMixedCommonBirthOrder (fun _ : Fin M => J + ell) B steps i))
        (fun _ h => h) encode hinj code
      change birthForestCompatible _ (fullMixedCommonIndexedValue sizes shared B aux delta displacement
        steps encode x path) code ↔ _ at hc
      rw [hc]
end Root
end Bounty
end
section
namespace Bounty
section Shape
variable {I K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedCommonShapeData (N : ℕ) := (n : ℕ) × (Fin n → Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonShape (steps : List (Option (I ⊕ K))) : FullMixedCommonShapeData N :=
  ⟨steps.length, fun i => fullMixedCommonCapacity M B (steps.get i)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonShapeCons (c : Fin N → ℕ) (s : FullMixedCommonShapeData N) :
    FullMixedCommonShapeData N :=
  ⟨s.1 + 1, Fin.cases c s.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_shape_cons (tag : Option (I ⊕ K)) (steps : List (Option (I ⊕ K))) :
    fullMixedCommonShape M B (tag :: steps) =
      fullMixedCommonShapeCons (fullMixedCommonCapacity M B tag) (fullMixedCommonShape M B steps) := by
  apply congrArg (Sigma.mk (steps.length + 1))
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedCommonShapeAddress (s : FullMixedCommonShapeData N) :=
  FullMixedCommonInitialAddress M ⊕ ((i : Fin s.1) × ((g : Fin N) × Fin (s.2 i g)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_address_eq_of_shape {I' K' : Type*}
    (steps : List (Option (I ⊕ K))) (steps' : List (Option (I' ⊕ K')))
    (h : fullMixedCommonShape M B steps = fullMixedCommonShape M B steps') :
    FullMixedCommonBirthAddress M B steps = FullMixedCommonBirthAddress M B steps' :=
  congrArg (FullMixedCommonShapeAddress M) h
end Shape
end Bounty
end
section
namespace Bounty
section Shape
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_common_shape
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I) ks) :
    fullMixedCommonShape M B (physicalMixedBigSteps ks L pl) =
      fullMixedCommonShape M B ks := by
  induction ks generalizing L with
  | nil =>
    apply congrArg (Sigma.mk 0)
    funext i
    exact Fin.elim0 i
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      simp only [physicalMixedBigSteps, full_mixed_common_shape_cons]
      exact congrArg (fullMixedCommonShapeCons (fun _ => 0)) (ih _ pl)
    | some tag =>
      cases tag with
      | inl j =>
        simp only [physicalMixedBigSteps, full_mixed_common_shape_cons]
        exact congrArg (fullMixedCommonShapeCons (fun _ => B)) (ih _ pl)
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        simp only [physicalMixedBigSteps, full_mixed_common_shape_cons]
        exact congrArg (fullMixedCommonShapeCons M) (ih _ pl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_common_address
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I) ks) :
    FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl) =
      FullMixedCommonBirthAddress M B ks :=
  full_mixed_common_address_eq_of_shape M B _ _
    (physical_mixed_big_common_shape M B ks L pl)
end Shape
end Bounty
end
section
namespace Bounty
section Shape
variable {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedCommonShapeLexAddress (s : FullMixedCommonShapeData N) :=
  Lex ((Lex ((g : Fin N) × Fin (M g))) ⊕
    (Lex ((i : Fin s.1) × Lex ((g : Fin N) × Fin (s.2 i g)))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedCommonShapeLexEquiv (s : FullMixedCommonShapeData N) :
    FullMixedCommonShapeLexAddress M s ≃ FullMixedCommonShapeAddress M s where
  toFun a := match ofLex a with
    | .inl b => .inl (ofLex b)
    | .inr b => .inr ⟨(ofLex b).1, ofLex (ofLex b).2⟩
  invFun a := toLex (match a with
    | .inl b => .inl (toLex b)
    | .inr b => .inr (toLex ⟨b.1, toLex b.2⟩))
  left_inv a := by cases a <;> rfl
  right_inv a := by cases a <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonShapeOrder (s : FullMixedCommonShapeData N) :
    Fin (Fintype.card (FullMixedCommonShapeAddress M s)) ≃ FullMixedCommonShapeAddress M s :=
  (Fintype.orderIsoFinOfCardEq (FullMixedCommonShapeLexAddress M s)
    (Fintype.card_congr (fullMixedCommonShapeLexEquiv M s))).toEquiv.trans
      (fullMixedCommonShapeLexEquiv M s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_order_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K))) :
    fullMixedCommonBirthOrder M B steps =
      fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) := by
  unfold fullMixedCommonBirthOrder fullMixedCommonShapeOrder
  congr 1
  apply Equiv.ext
  intro a
  cases a <;> rfl
end Shape
end Bounty
end
section
open scoped Classical
namespace Bounty
section Shape
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ)
  (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
  (pl : PhysicalMixedSmallPlan (I := I) ks)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_common_card :
    Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl)) =
      Fintype.card (FullMixedCommonBirthAddress M B ks) :=
  Fintype.card_congr (Equiv.cast (physical_mixed_big_common_address M B ks L pl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCommonForestEquiv :
    BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl))) ≃
      BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B ks)) :=
  Equiv.cast (congrArg BirthForestCode (physical_mixed_big_common_card M B ks L pl))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_rank_cast {m n : ℕ} (h : m = n) (code : BirthForestCode m) :
    birthForestRank ((Equiv.cast (congrArg BirthForestCode h)) code) = birthForestRank code := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_forest_rank
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B ks))) :
    birthForestRank ((physicalMixedCommonForestEquiv M B ks L pl).symm code) = birthForestRank code :=
  birth_forest_rank_cast (physical_mixed_big_common_card M B ks L pl).symm code
end Shape
end Bounty
end
section
open scoped Classical
namespace Bounty
section Shape
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ)
  (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
  (pl : PhysicalMixedSmallPlan (I := I) ks)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_forest_sum
    (F : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl))) → ℂ) :
    (∑ code, (-1 : ℂ) ^ birthForestRank code * F code) =
      ∑ code, (-1 : ℂ) ^ birthForestRank code *
        F ((physicalMixedCommonForestEquiv M B ks L pl).symm code) := by
  calc
    _ = ∑ code, (-1 : ℂ) ^ birthForestRank ((physicalMixedCommonForestEquiv M B ks L pl).symm code) *
        F ((physicalMixedCommonForestEquiv M B ks L pl).symm code) :=
      (Equiv.sum_comp (physicalMixedCommonForestEquiv M B ks L pl).symm
        (fun code => (-1 : ℂ) ^ birthForestRank code * F code)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro code _
      rw [physical_mixed_common_forest_rank]
end Shape
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalRootCommonForestCode :=
  BirthForestCode (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootCommonForestAction
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  physicalRootEffectiveForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ
    ((physicalMixedCommonForestEquiv (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2).symm code) f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_effective_common_forests
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (hx : FullActiveInjective x)
    (hcover : FullMixedLedgerCovers (fun g (p : P (e.symm g).val) => p.val) B
      (fullActiveInitialLedger x, x)) :
    physicalRootEffectivePathSum groups e patterns C hC k pl V q ζ K r θ β retention ρ f x =
      ∑ code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B),
        (-1 : ℂ) ^ birthForestRank code *
          physicalRootCommonForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ code f x := by
  rw [physical_root_effective_path_sum_forests groups e patterns C hC k pl V q ζ K r θ β retention ρ
    encode hinj f x hx hcover]
  exact physical_mixed_common_forest_sum (fun _ : Fin M => J + ell) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
    (fun code => physicalRootEffectiveForestAction groups e patterns C hC k pl V q ζ K r θ β retention ρ code f x)
end Root
end Bounty
end
section
namespace Bounty
section Stage
variable {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeIndexStage (s : FullMixedCommonShapeData N)
    (i : Fin (Fintype.card (FullMixedCommonShapeAddress M s))) : Fin (s.1 + 1) :=
  match fullMixedCommonShapeOrder M s i with
  | .inl _ => 0
  | .inr a => a.1.succ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_index_stage_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K))) :
    fullMixedCommonIndexStage M B steps =
      fullMixedShapeIndexStage M (fullMixedCommonShape M B steps) := by
  funext i
  unfold fullMixedCommonIndexStage fullMixedShapeIndexStage
  rw [full_mixed_common_order_shape]
  cases fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i <;> rfl
end Stage
end Bounty
end
section
open Classical
namespace Bounty
section Local
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonOwnerLabels (u : Fin steps.length)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z)
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Option Z :=
  match fullMixedCommonBirthOrder M B steps i with
  | .inl _ => none
  | .inr a => if h : a.1 = u then label
      (cast (congrArg (fun v : Fin steps.length => FullMixedCommonLocalAddress M B (steps.get v)) h) a.2)
    else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonLocalOperationMultiplier
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
    (encode : Z → ℤ) (u : Fin steps.length)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z) : ℂ :=
  birthForestOperationMultiplier code (fullMixedCommonIndexStage M B steps) θ
    (fun i => (fullMixedCommonOwnerLabels M B steps u label i).isSome = true)
    (fun i => ((fullMixedCommonOwnerLabels M B steps u label i).map encode).getD 0) u.succ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_local_multiplier_norm_le
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
    (encode : Z → ℤ) (u : Fin steps.length)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z) :
    ‖fullMixedCommonLocalOperationMultiplier M B steps code θ encode u label‖ ≤ 1 :=
  birthForestOperationMultiplier_norm_le_one _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_local_multiplier_untouched
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
    (encode : Z → ℤ) (u : Fin steps.length)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z)
    (hu : u.succ ∉ birthForestAffectedOperations code (fullMixedCommonIndexStage M B steps)) :
    fullMixedCommonLocalOperationMultiplier M B steps code θ encode u label = 1 :=
  birthForestOperationMultiplier_eq_one _ _ _ _ _ _ hu
end Local
section Original
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
end Original
end Bounty
end
section
namespace Bounty
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_owner_labels_on_path (u : Fin steps.length)
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hi : fullMixedCommonIndexStage M B steps i = u.succ) :
    let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x p u
    fullMixedCommonOwnerLabels M B steps u
      (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) e.1 e.2) i =
      fullMixedCommonBirthLabel n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i) := by
  obtain ⟨a, ha⟩ := (full_mixed_common_index_stage_succ_iff M B steps u i).mp hi
  dsimp only
  unfold fullMixedCommonOwnerLabels
  rw [ha]
  simp only [cast_eq, full_mixed_common_new_label]
  exact (full_mixed_common_path_label_occurrence n S B A Δ D steps x p u a).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_local_multiplier_on_path
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
    (encode : Sigma P → ℤ) (u : Fin steps.length) :
    let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) steps x p u
    fullMixedCommonLocalOperationMultiplier M B steps code θ encode u
      (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) e.1 e.2) =
      birthForestOperationMultiplier code (fullMixedCommonIndexStage M B steps) θ
        (fullMixedCommonIndexedPerformed n S B A Δ D steps x p)
        (fullMixedCommonIndexedValue n S B A Δ D steps encode x p) u.succ := by
  dsimp only [fullMixedCommonLocalOperationMultiplier]
  apply birth_forest_operation_multiplier_congr_on_owner
  · intro i hi
    change (_ = true) ↔ (_ = true)
    rw [full_mixed_common_owner_labels_on_path n S B A Δ D steps x p u i hi]
  · intro i hi
    rw [full_mixed_common_owner_labels_on_path n S B A Δ D steps x p u i hi]
    rfl
end Path
end Bounty
end
section
open Finset Classical
namespace Bounty
section Boundary
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Z → ℤ) (initial : FullMixedCommonInitialAddress M → Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonBoundaryMultiplier : ℂ :=
  birthForestOperationMultiplier code (fullMixedCommonIndexStage M B steps) θ
    (fun _ => True) (fun i => match fullMixedCommonBirthOrder M B steps i with
      | .inl a => encode (initial a)
      | .inr _ => 0) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_boundary_multiplier_norm_le :
    ‖fullMixedCommonBoundaryMultiplier M B steps code θ encode initial‖ ≤ 1 :=
  birthForestOperationMultiplier_norm_le_one _ _ _ _ _ _
end Boundary
section Original
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Sigma P → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_boundary_multiplier_on_path :
    fullMixedCommonBoundaryMultiplier M B steps code θ encode (fullMixedCommonInitialPrime x) =
      birthForestOperationMultiplier code (fullMixedCommonIndexStage M B steps) θ
        (fullMixedCommonIndexedPerformed n S B A Δ D steps x p)
        (fullMixedCommonIndexedValue n S B A Δ D steps encode x p) 0 := by
  apply birth_forest_operation_multiplier_congr_on_owner
  · intro i hi
    obtain ⟨a, ha⟩ := (full_mixed_common_index_stage_zero_iff M B steps i).mp hi
    change True ↔ (fullMixedCommonBirthLabel n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i)).isSome = true
    rw [ha, full_mixed_common_initial_label]
    simp only [Option.isSome_some]
  · intro i hi
    obtain ⟨a, ha⟩ := (full_mixed_common_index_stage_zero_iff M B steps i).mp hi
    change (match fullMixedCommonBirthOrder M B steps i with
      | .inl a => encode (fullMixedCommonInitialPrime x a)
      | .inr _ => 0) = _
    unfold fullMixedCommonIndexedValue
    rw [ha, full_mixed_common_initial_label]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_boundary_event_product :
    fullMixedCommonBoundaryMultiplier M B steps code θ encode (fullMixedCommonInitialPrime x) *
      (∏ u : Fin steps.length,
        let e := finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
          (fullPermutationMixedEventTarget n S B A Δ D) steps x p u
        fullMixedCommonLocalOperationMultiplier M B steps code θ encode u
          (fullMixedCommonEventBirthLabel n S B A Δ D (steps.get u) e.1 e.2)) =
      if ∀ i ∈ birthForestTouched code, fullMixedCommonIndexedPerformed n S B A Δ D steps x p i then
        ∏ i, physicalReturnPhase (birthForestLocalFrequency code θ i)
          (fullMixedCommonIndexedValue n S B A Δ D steps encode x p i) else 0 := by
  simp_rw [full_mixed_common_local_multiplier_on_path n S B A Δ D steps x p code θ encode]
  rw [full_mixed_common_boundary_multiplier_on_path n S B A Δ D steps x p code θ encode,
    ← Fin.prod_univ_succ]
  exact birthForestOperationMultiplier_product _ _ _ _ _
end Original
end Bounty
end
section
namespace Bounty
section Boundary
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeBoundaryMultiplier (s : FullMixedCommonShapeData N)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M s)))
    (θ : (Fin (Fintype.card (FullMixedCommonShapeAddress M s)) ×
      Fin (Fintype.card (FullMixedCommonShapeAddress M s))) → ℝ)
    (encode : Z → ℤ) (initial : FullMixedCommonInitialAddress M → Z) : ℂ :=
  birthForestOperationMultiplier code (fullMixedShapeIndexStage M s) θ
    (fun _ => True) (fun i => match fullMixedCommonShapeOrder M s i with
      | .inl a => encode (initial a)
      | .inr _ => 0) 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_boundary_multiplier_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K))) :
    fullMixedCommonBoundaryMultiplier (Z := Z) M B steps =
      fullMixedShapeBoundaryMultiplier M (fullMixedCommonShape M B steps) := by
  funext code θ encode initial
  unfold fullMixedCommonBoundaryMultiplier fullMixedShapeBoundaryMultiplier
  rw [full_mixed_index_stage_shape]
  congr 1
  funext i
  rw [full_mixed_common_order_shape]
  cases fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i <;> rfl
end Boundary
end Bounty
end
section
open Classical
namespace Bounty
section Local
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FullMixedShapeLocalAddress (s : FullMixedCommonShapeData N) (u : Fin s.1) :=
  (g : Fin N) × Fin (s.2 u g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeOwnerLabels (s : FullMixedCommonShapeData N) (u : Fin s.1)
    (label : FullMixedShapeLocalAddress s u → Option Z)
    (i : Fin (Fintype.card (FullMixedCommonShapeAddress M s))) : Option Z :=
  match fullMixedCommonShapeOrder M s i with
  | .inl _ => none
  | .inr a => if h : a.1 = u then
      label (cast (congrArg (FullMixedShapeLocalAddress s) h) a.2)
    else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedShapeLocalOperationMultiplier (s : FullMixedCommonShapeData N)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M s)))
    (θ : (Fin (Fintype.card (FullMixedCommonShapeAddress M s)) ×
      Fin (Fintype.card (FullMixedCommonShapeAddress M s))) → ℝ)
    (encode : Z → ℤ) (u : Fin s.1) (label : FullMixedShapeLocalAddress s u → Option Z) : ℂ :=
  birthForestOperationMultiplier code (fullMixedShapeIndexStage M s) θ
    (fun i => (fullMixedShapeOwnerLabels M s u label i).isSome = true)
    (fun i => ((fullMixedShapeOwnerLabels M s u label i).map encode).getD 0) u.succ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_owner_labels_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K))) (u : Fin steps.length)
    (label : FullMixedCommonLocalAddress M B (steps.get u) → Option Z) :
    fullMixedCommonOwnerLabels M B steps u label =
      fullMixedShapeOwnerLabels M (fullMixedCommonShape M B steps) u label := by
  funext i
  unfold fullMixedCommonOwnerLabels fullMixedShapeOwnerLabels
  rw [full_mixed_common_order_shape]
  cases fullMixedCommonShapeOrder M (fullMixedCommonShape M B steps) i with
  | inl a => rfl
  | inr a =>
    dsimp only
    split_ifs <;> first | rfl | contradiction
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_local_multiplier_shape {I K : Type*} (B : ℕ)
    (steps : List (Option (I ⊕ K))) :
    fullMixedCommonLocalOperationMultiplier (Z := Z) M B steps =
      fullMixedShapeLocalOperationMultiplier M (fullMixedCommonShape M B steps) := by
  funext code θ encode u label
  unfold fullMixedCommonLocalOperationMultiplier fullMixedShapeLocalOperationMultiplier
  rw [full_mixed_index_stage_shape, full_mixed_owner_labels_shape]
  rfl
end Local
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthFourierFrequencyCast {m n : ℕ} (h : m = n)
    (θ : (Fin n × Fin n) → ℝ) : (Fin m × Fin m) → ℝ :=
  fun ij => θ (Fin.cast h ij.1, Fin.cast h ij.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_fourier_integral_card_transport {m n : ℕ} (h : m = n)
    (F : ((Fin m × Fin m) → ℝ) → ℂ) :
    (∫ θ, F θ ∂birthFourierCubeMeasure (Fin m × Fin m)) =
      ∫ θ, F (birthFourierFrequencyCast h θ) ∂birthFourierCubeMeasure (Fin n × Fin n) := by
  cases h
  rfl
end Bounty
end
section
namespace Bounty
section Cast
variable {Z : Type*} {N : ℕ} (M : Fin N → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullMixedShapeLocalAddressCast {s t : FullMixedCommonShapeData N}
    (h : s = t) (u : Fin s.1) :
    FullMixedShapeLocalAddress s u ≃
      FullMixedShapeLocalAddress t (Fin.cast (congrArg Sigma.fst h) u) := by
  cases h
  exact Equiv.refl _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_boundary_cast {s t : FullMixedCommonShapeData N} (h : s = t)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M t)))
    (θ : (Fin (Fintype.card (FullMixedCommonShapeAddress M t)) ×
      Fin (Fintype.card (FullMixedCommonShapeAddress M t))) → ℝ)
    (encode : Z → ℤ) (initial : FullMixedCommonInitialAddress M → Z) :
    fullMixedShapeBoundaryMultiplier M s
      (cast (congrArg (fun q => BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M q))) h.symm) code)
      (birthFourierFrequencyCast (congrArg (fun q => Fintype.card (FullMixedCommonShapeAddress M q)) h) θ)
      encode initial = fullMixedShapeBoundaryMultiplier M t code θ encode initial := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_local_cast {s t : FullMixedCommonShapeData N} (h : s = t)
    (code : BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M t)))
    (θ : (Fin (Fintype.card (FullMixedCommonShapeAddress M t)) ×
      Fin (Fintype.card (FullMixedCommonShapeAddress M t))) → ℝ)
    (encode : Z → ℤ) (u : Fin s.1) (label : FullMixedShapeLocalAddress s u → Option Z) :
    fullMixedShapeLocalOperationMultiplier M s
      (cast (congrArg (fun q => BirthForestCode (Fintype.card (FullMixedCommonShapeAddress M q))) h.symm) code)
      (birthFourierFrequencyCast (congrArg (fun q => Fintype.card (FullMixedCommonShapeAddress M q)) h) θ)
      encode u label =
    fullMixedShapeLocalOperationMultiplier M t code θ encode (Fin.cast (congrArg Sigma.fst h) u)
      (fun a => label ((fullMixedShapeLocalAddressCast h u).symm a)) := by
  cases h
  rfl
end Cast
end Bounty
end
section
namespace Bounty
section Mixed
variable {Z : Type*} {S I V K : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ)
  (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
  (pl : PhysicalMixedSmallPlan (I := I) ks)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B ks)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B ks)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B ks))) → ℝ)
  (encode : Z → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCommonFrequency :
    (Fin (Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress M B (physicalMixedBigSteps ks L pl)))) → ℝ :=
  birthFourierFrequencyCast (physical_mixed_big_common_card M B ks L pl) θ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_common_boundary_multiplier
    (initial : FullMixedCommonInitialAddress M → Z) :
    fullMixedCommonBoundaryMultiplier M B (physicalMixedBigSteps ks L pl)
      ((physicalMixedCommonForestEquiv M B ks L pl).symm code)
      (physicalMixedCommonFrequency M B ks L pl θ) encode initial =
    fullMixedCommonBoundaryMultiplier M B ks code θ encode initial := by
  rw [full_mixed_boundary_multiplier_shape, full_mixed_boundary_multiplier_shape]
  exact full_mixed_shape_boundary_cast M (physical_mixed_big_common_shape M B ks L pl)
    code θ encode initial
end Mixed
end Bounty
end
section
open scoped Classical
namespace Bounty
section Projection
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedDecoratedBigEvent :=
  FullPermutationMixedEvent (J := V) n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBigEventTag :
    (tag : Option (V ⊕ K)) →
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) →
    PhysicalMixedWordEvent n shared B A Δ D tag s →
    Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))
  | none, _, _ => none
  | some (.inl j), _, _ => some (.inl j)
  | some (.inr k), s, e => some (.inr (k, e.1, s.1.2, e.2.2.1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBigEventProjection :
    (tag : Option (V ⊕ K)) →
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) →
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) →
    PhysicalMixedDecoratedBigEvent n shared B A Δ D
      (physicalMixedBigEventTag n shared B A Δ D tag s e) s.2
  | none, _, e => ULift.up e.2
  | some (.inl _), _, e => ULift.up e
  | some (.inr _), _, e => ⟨e.2.1, e.2.2.2.2⟩
variable (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
end Projection
end Bounty
end
section
namespace Bounty
section Tags
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedBigTagErase :
    Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) →
      Option (V ⊕ K)
  | none => none
  | some (.inl j) => some (.inl j)
  | some (.inr key) => some (.inr key.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_steps_erase
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I) ks) :
    (physicalMixedBigSteps ks L pl).map physicalMixedBigTagErase = ks := by
  induction ks generalizing L with
  | nil => rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      simp only [physicalMixedBigSteps, List.map_cons, physicalMixedBigTagErase, ih]
    | some tag =>
      cases tag with
      | inl j =>
        simp only [physicalMixedBigSteps, List.map_cons, physicalMixedBigTagErase]
        exact congrArg (List.cons (some (.inl j))) (ih L pl)
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        simp only [physicalMixedBigSteps, List.map_cons, physicalMixedBigTagErase, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedTagBirthAddressEquiv {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K))) :
    FullMixedCommonLocalAddress M B (physicalMixedBigTagErase tag) ≃
      FullMixedCommonLocalAddress M B tag := by
  cases tag with
  | none => exact Equiv.refl _
  | some tag => cases tag <;> exact Equiv.refl _
end Tags
section Events
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J →
    SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] in
theorem physical_mixed_big_event_tag_erase
    (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEvent n shared B A Δ D tag s) :
    physicalMixedBigTagErase (physicalMixedBigEventTag n shared B A Δ D tag s e) = tag := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
end Events
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem list_map_get_cast {α β : Type*} (f : α → β) (xs : List α) (ys : List β)
    (h : xs.map f = ys) (hlen : xs.length = ys.length) (u : Fin xs.length) :
    f (xs.get u) = ys.get (Fin.cast hlen u) := by
  subst ys
  simp only [List.get_eq_getElem, List.getElem_map]
  rfl
section Tags
variable {S I V K Z : Type} {Ps : S → Finset ℕ} {J ell N : ℕ}
  (M : Fin N → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_tag_at_position
    (ks : List (Option (V ⊕ K))) (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (I := I) ks)
    (u : Fin (physicalMixedBigSteps ks L pl).length) :
    physicalMixedBigTagErase ((physicalMixedBigSteps ks L pl).get u) =
      ks.get (Fin.cast (congrArg Sigma.fst (physical_mixed_big_common_shape M B ks L pl)) u) :=
  list_map_get_cast physicalMixedBigTagErase _ _
    (physical_mixed_big_steps_erase ks L pl)
    (congrArg Sigma.fst (physical_mixed_big_common_shape M B ks L pl)) u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_erased_birth_label_heq
    (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
    (label : FullMixedCommonLocalAddress M B tag → Option Z) :
    HEq label (fun a => label (physicalMixedTagBirthAddressEquiv M B tag a)) := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
end Tags
end Bounty
end
section
namespace Bounty
section Tagged
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Z → ℤ) (u : Fin steps.length) (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonTaggedOperationMultiplier
    (label : FullMixedCommonLocalAddress M B tag → Option Z) : ℂ :=
  fullMixedCommonLocalOperationMultiplier M B steps code θ encode u
    (fun a => label (cast (congrArg (FullMixedCommonLocalAddress M B) htag) a))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_tagged_multiplier_norm_le
    (label : FullMixedCommonLocalAddress M B tag → Option Z) :
    ‖fullMixedCommonTaggedOperationMultiplier M B steps code θ encode u tag htag label‖ ≤ 1 :=
  full_mixed_common_local_multiplier_norm_le M B steps code θ encode u _
end Tagged
section Event
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (n : (g : Fin N) → P g → ℕ) (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : Sigma P → ℤ) (u : Fin steps.length) (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
end Event
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_label_precomp_cast_heq {α β : Type} {Z : Type*} (h : α = β) (f : β → Z) :
    HEq (fun a => f (cast h a)) f := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_shape_address_symm_heq {N : ℕ} {s t : FullMixedCommonShapeData N}
    (h : s = t) (u : Fin s.1)
    (a : FullMixedShapeLocalAddress t (Fin.cast (congrArg Sigma.fst h) u)) :
    HEq ((fullMixedShapeLocalAddressCast h u).symm a) a := by
  cases h
  rfl
section Local
end Local
end Bounty
end
end
end
