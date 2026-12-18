import Conjectures.Erdos.P1057.Part051

universe u uA uE uF uG uJ uK uP uX uY v w z

section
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
theorem full_mixed_common_forest_history_gain_owner (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (steps.get u) s e history =
      if birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s e history) code then 1 else 0 := by
  unfold fullMixedCommonForestHistoryGain
  rw [dif_pos u.isLt, if_pos rfl, full_mixed_common_step_history_update_owner]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_history_factor
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    finiteEventHistoryFactor (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D)
      (fullMixedCommonStepHistoryUpdate n S B A Δ D steps)
      (fullMixedCommonForestHistoryGain n S B A Δ D steps code) 0 steps s p
      (fullMixedCommonHistorySeed n B steps s history) =
    if birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i))
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i)) code
      then 1 else 0 := by
  rw [finite_event_history_factor_eq_prod]
  trans (∏ u : Fin steps.length,
    if birthForestStageCondition (fullMixedCommonIndexStage M B steps) u.succ
      (fullMixedCommonPathHistory n S B A Δ D steps s p history (u.val + 1)) code then (1 : ℝ) else 0)
  · apply prod_congr rfl
    intro u _
    dsimp only
    rw [Nat.zero_add,
      full_mixed_common_path_history_at n S B A Δ D steps s p history u.val (Nat.le_of_lt u.isLt),
      full_mixed_common_forest_history_gain_owner,
      full_mixed_common_path_history_write]
  · rw [prod_condition_indicators]
    simp only [← full_mixed_common_forest_compatible_iff_history_stages n S B A Δ D steps s p history code hcode]
end Factor
end Bounty
end
section
namespace Bounty
section Indices
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonOldIndexEmbedding :
    Fin (Fintype.card (FullMixedBirthAddress S B steps)) ↪
      Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) where
  toFun i := (fullMixedCommonBirthOrder M B steps).symm
    (.inr (fullMixedCommonStepEmbedding S B steps (fullMixedBirthOrder S B steps i)))
  inj' := by
    intro i j h
    have he := congrArg (fullMixedCommonBirthOrder M B steps) h
    simp only [Equiv.apply_symm_apply] at he
    exact (fullMixedBirthOrder S B steps).injective
      ((fullMixedCommonStepEmbedding S B steps).injective (Sum.inr.inj he))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_old_index_address
    (i : Fin (Fintype.card (FullMixedBirthAddress S B steps))) :
    fullMixedCommonBirthOrder M B steps (fullMixedCommonOldIndexEmbedding S B steps i) =
      .inr (fullMixedCommonStepEmbedding S B steps (fullMixedBirthOrder S B steps i)) :=
  (fullMixedCommonBirthOrder M B steps).apply_symm_apply _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_old_index_stage
    (i : Fin (Fintype.card (FullMixedBirthAddress S B steps))) :
    fullMixedCommonIndexStage M B steps (fullMixedCommonOldIndexEmbedding S B steps i) =
      (fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps i)).succ := by
  unfold fullMixedCommonIndexStage
  rw [full_mixed_common_old_index_address]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_old_index_group
    (i : Fin (Fintype.card (FullMixedBirthAddress S B steps))) :
    fullMixedCommonBirthGroup M B steps
      (fullMixedCommonBirthOrder M B steps (fullMixedCommonOldIndexEmbedding S B steps i)) =
      (fullMixedBirthOrder S B steps i).2.1 := by
  rw [full_mixed_common_old_index_address]
  rfl
end Indices
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
end Path
end Bounty
end
section
open Finset Set MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_integral_logarithmic_bound (s : Finset ℕ)
    (coeff : s → ℂ) (η R : ℝ) (a b N : ℕ) (c : ℕ → ℂ) {U V : ℝ}
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2 * U)
    (hwidth : 2 * (⌈R⌉₊ : ℝ) + 2 ≤ N)
    (hcard : ((primeExceptionalIntervals s coeff η R).card : ℝ) *
      (216 * Real.sqrt N) ≤ U)
    (henergy : (∑ n ∈ Finset.Icc a b, ‖c n‖ ^ 2) ≤ V / U) :
    (∫ t in primeExceptionalTimes s coeff η R,
      ‖∑ n ∈ Finset.Icc a b, c n *
        Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤
      (72 * Real.pi * (1 + 2 * (1 + Real.log N)) + 1) * V := by
  have hsub : primeExceptionalIntervals s coeff η R ⊆
      Finset.Icc (-(⌈R⌉₊ : ℤ) - 1) (⌈R⌉₊ : ℤ) := by
    intro j hj
    exact ((mem_occupiedUnitIntervals _ _ _).mp hj).1
  apply (prime_exceptional_integral_le_unit_suprema s coeff η R _ (by fun_prop)).trans
  apply logarithmic_sparse_interval_energy_bound (primeExceptionalIntervals s coeff η R)
    a b c N (l := -(⌈R⌉₊ : ℝ) - 1) (r := (⌈R⌉₊ : ℝ) + 1) hU ha hb
  · intro j hj
    exact (prime_exceptional_window_bounds R j (hsub hj)).1
  · intro j hj
    have hh := (prime_exceptional_window_bounds R j (hsub hj)).2
    linarith
  · linarith
  · exact hcard
  · exact henergy
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_divisor_residue_logarithmic_bound (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ D N0 : ℝ, 0 < δ ∧ 0 < D ∧ 1 ≤ N0 ∧
      ∀ (Y x u : ℝ) (a b d q : ℕ) [NeZero q] (r : ZMod q),
      0 < d → Y ≤ (a : ℝ)+1 → (b : ℝ) ≤ 2*Y →
      N0 ≤ Y/((d : ℝ)*(q : ℝ)) →
      1 ≤ x → x^(τ/2) ≤ Y/((d : ℝ)*(q : ℝ)) → u ≠ 0 → |u| ≤ x^2 →
      ‖∑ n ∈ (Ioc (a/d) (b/d)).filter (fun n : ℕ => (n : ZMod q) = r),
        Complex.exp (((u*Real.log ((n : ℝ)*(d : ℝ)) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*(Y/((d : ℝ)*(q : ℝ)))*(1/|u|+(Y/((d : ℝ)*(q : ℝ)))^(-δ)) := by
  obtain ⟨δ,D,hδ,hD,hphase⟩ := eventually_long_affine_logarithmic_phase τ 3 hτ (by norm_num)
  obtain ⟨N0,hN0⟩ := eventually_atTop.mp hphase
  refine ⟨δ,D,max 1 N0,hδ,hD,le_max_left _ _,?_⟩
  intro Y x u a b d q hqInst r hd hYa hbY hN hx hxN hu hux
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqNat : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hqNat
  have hprod : 0 < (d : ℝ)*(q : ℝ) := mul_pos hdR hqR
  have hN1 : 1 ≤ Y/((d : ℝ)*(q : ℝ)) := (le_max_left _ _).trans hN
  have hscale : (d : ℝ)*(q : ℝ) ≤ Y := by
    have hh := (le_div_iff₀ hprod).mp hN1
    simpa only [one_mul] using hh
  let l : ℤ := (((a/d : ℕ) : ℤ)-(r.val : ℤ))/(q : ℤ)+1
  let v : ℤ := (((b/d : ℕ) : ℤ)-(r.val : ℤ))/(q : ℤ)
  have hgeometry := progression_real_scale (a : ℤ) (b : ℤ) (d : ℤ) (q : ℤ) (r.val : ℤ)
    (by exact_mod_cast hd) (by exact_mod_cast hqNat)
    (by simpa only [Int.cast_natCast] using hYa)
    (by simpa only [Int.cast_natCast] using hbY)
    (by simpa only [Int.cast_natCast] using hscale)
  have hoffset : (d : ℝ)*(r.val : ℝ)/((d : ℝ)*(q : ℝ)) = (r.val : ℝ)/(q : ℝ) := by
    field_simp
  have hgeom : Y/((d : ℝ)*(q : ℝ)) ≤ (l : ℝ)+(r.val : ℝ)/(q : ℝ) ∧
      (v : ℝ)+1+(r.val : ℝ)/(q : ℝ) ≤ 3*(Y/((d : ℝ)*(q : ℝ))) := by
    simpa only [l,v,Int.natCast_ediv,Int.cast_natCast] using hgeometry
  have hb := hN0 (Y/((d : ℝ)*(q : ℝ))) ((le_max_right _ _).trans hN)
    x ((d : ℝ)*(q : ℝ)) ((d : ℝ)*(r.val : ℝ)) u l v hx hxN hprod hu hux
    (by simpa only [hoffset] using hgeom.1) (by simpa only [hoffset] using hgeom.2)
  have he := natural_residue_interval_sum (a/d) (b/d) r
    (fun z : ℤ => Complex.exp (((u*Real.log ((z : ℝ)*(d : ℝ)) : ℝ) : ℂ)*Complex.I))
  simp only [Int.cast_natCast] at he
  rw [he]
  convert hb using 1
  congr 1
  apply sum_congr rfl
  intro n hn
  congr 3
  push_cast
  ring_nf
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_subtype {G : Type*} (groups : Finset G)
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ) :
    markedDivisorWeight univ (fun g : groups => P g.val) q
      (fun g => V g.val) (fun g => t g.val) n = markedDivisorWeight groups P q V t n := by
  exact prod_coe_sort groups (fun g => markedDivisorFactor q (V g) (physicalOmega P g n) (t g))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_normalized_cut_sum_eq_raw_draws {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J)) (V : G → ℝ)
    (F : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) →
      PhysicalAuxLabels P (fun g => univ \ C g) → ℂ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
          F (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R)
            (physicalSharedAux C L) else 0) =
      ∑ u : GroupMarkedLists P (fun g => ell + (C g).card),
      ∑ v : GroupMarkedLists P (fun g => ell + (C g).card),
      ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        if physicalRawCutGood C u v s then
          ((physicalAuxMass V (fun g => univ \ C g) s *
            physicalCompletionMass V C ell ^ 2 : ℝ) : ℂ) * F u v s else 0 := by
  have haux (d : PhysicalJointCutData P C ell) :
      physicalSharedAux C (physicalCutGlue C d.1 d.2.1) = fun g j => d.1 g j := by
    simpa only [physical_cut_pair_inverse_left] using physical_cut_pair_inverse_shared_aux C d
  rw [physical_joint_normalized_sum_eq_shared_draw_sum]
  simp only [physical_cut_glue_unshared, haux]
  exact physical_joint_cut_sum_eq_raw_sum P C
    (fun u v s => ((physicalAuxMass V (fun g => univ \ C g) s *
      physicalCompletionMass V C ell ^ 2 : ℝ) : ℂ) * F u v s)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_shared_pair_average_error {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (V : G → ℝ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ (u : GroupMarkedListsAt P (fun g => ell + (C g).card) (w : ℤ))
      (v : GroupMarkedListsAt P (fun g => ell + (C g).card) (z : ℤ)), ‖b u.val v.val‖ ≤ H) :
    ‖groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
        groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (fun v =>
          ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
            if physicalRawCutGood C u v s then
              if ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z
                then (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * b u v else 0
            else 0)) -
      groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ)
        (fun u => groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (b u))‖ ≤
      (∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) * H := by
  have hwL : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ w from hw))
  have hzL : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z from hz))
  have hδ : 0 ≤ ∑ g, (J - (C g).card : ℕ) *
      (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin) := by
    apply sum_nonneg
    intro g _
    have hv0 := (hV g).le
    positivity
  simp only [← group_marked_average_sub]
  apply group_marked_pair_average_norm_le P (fun g => ell + (C g).card) (w : ℤ) (z : ℤ)
    _ (mul_nonneg hδ hH)
  intro u v
  have hu : ∀ g i, (u.val g i).val ∣ w := by
    intro g i
    exact_mod_cast u.property g i
  have hv : ∀ g i, (v.val g i).val ∣ z := by
    intro g i
    exact_mod_cast v.property g i
  exact (physical_cut_shared_constant_error C hprime V hV hMass u.val v.val aux
    hw hz hu hv hPmin hp (b u.val v.val)).trans
      (mul_le_mul_of_nonneg_left (hb u v) hδ)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_error_factor_nonneg {G : Type*} [Fintype G]
    {J : ℕ} (C : G → Finset (Fin J)) (V : G → ℝ) (hV : ∀ g, 0 ≤ V g)
    {w z : ℕ} (hw : 0 < w) (hz : 0 < z) {Pmin : ℝ} (hPmin : 0 ≤ Pmin) :
    0 ≤ ∑ g, (J - (C g).card : ℕ) *
      (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin) := by
  have hwL : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ w from hw))
  have hzL : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z from hz))
  apply sum_nonneg
  intro g _
  have hv0 := hV g
  positivity
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  (P : G → Finset ℕ)
  (t : G → ℕ)
include G sharedInstance1 P t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_mul_right  (n : ℤ)
    (b : GroupMarkedLists P t → ℂ) (c : ℂ) :
    groupMarkedAverage P t n (fun L => b L * c) =
      groupMarkedAverage P t n b * c := by
  simpa only [mul_comm] using group_marked_average_mul_left P t n c b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_pair_average_separate  (w z : ℤ)
    (a b : GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t w (fun u =>
      groupMarkedAverage P t z (fun v => a u * b v)) =
      groupMarkedAverage P t w a * groupMarkedAverage P t z b := by
  simp only [group_marked_average_mul_left, group_marked_average_mul_right]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_average_star  (n : ℤ) (b : GroupMarkedLists P t → ℂ) :
    groupMarkedAverage P t n (fun L => star (b L)) = star (groupMarkedAverage P t n b) := by
  simp only [groupMarkedAverage, star_mul, star_inv₀, star_natCast, star_sum, mul_comm]
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rationalResidualGcdMultiplier (r d : ℕ)
    (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ) (n : ℕ) : ℂ :=
  if n.gcd r = d then unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d)) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_residual_gcd_multiplier_norm_le (r d : ℕ)
    (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ) (n : ℕ) :
    ‖rationalResidualGcdMultiplier r d ψ n‖ ≤ 1 := by
  unfold rationalResidualGcdMultiplier
  split_ifs
  · exact (unitAddCharDirichlet ψ).norm_le_one _
  · simp only [norm_zero, zero_le_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_residual_gcd_filtered_sum (r d : ℕ)
    (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ)
    (F : Finset ℕ) (a w : ℕ → ℂ) :
    (∑ n ∈ F.filter (fun n => n.gcd r = d),
      a n * unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d)) * w n) =
      ∑ n ∈ F, a n * rationalResidualGcdMultiplier r d ψ n * w n := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.gcd r = d
  · simp only [rationalResidualGcdMultiplier, hn, if_true]
  · simp only [rationalResidualGcdMultiplier, hn, if_false, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def rationalProductCharacter (r d : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ) :
    DirichletCharacter ℂ (q*(r/d)) :=
  χ.changeLevel (Nat.dvd_mul_right q (r/d)) *
    (unitAddCharDirichlet ψ).changeLevel (Nat.dvd_mul_left (r/d) q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_product_character_apply (r d : ℕ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (ψ : AddChar (Additive (ZMod (r/d))ˣ) ℂ) (n : ℕ) :
    rationalProductCharacter r d χ ψ (n : ZMod (q*(r/d))) =
      χ (n : ZMod q) * unitAddCharDirichlet ψ (n : ZMod (r/d)) :=
  product_level_characters_nat_apply χ (unitAddCharDirichlet ψ) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_product_modulus_power_bound {L A B : ℝ} (hL : 0 < L)
    {q r d : ℕ} (hq : (q : ℝ) ≤ L^A) (hr : (r : ℝ) ≤ L^B) :
    ((q*(r/d) : ℕ) : ℝ) ≤ L^(A+B) := by
  apply product_modulus_power_bound hL hq
  exact (Nat.cast_le.mpr (Nat.div_le_self r d)).trans hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_residual_full_multiplier
    (c L q : ℝ) (r jStar : ℕ) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hkeep : take ((candidateAllocationOrder c L r).symm
      (candidateRoughSlot c L r jStar hr hj)) = false)
    (ξ : ActiveAllocationIndex (candidateAllocationActive c L r jStar) → ℝ)
    (t u : candidatePIndices c L → ℕ) (big : Finset (candidatePIndices c L))
    (b : GroupMarkedLists (fun g : big => candidatePBand (c*L) g.val.val)
      (fun g : big => u g.val) → ℂ) (κ θ ρ : ℕ → ℂ) (n : ℕ) :
    candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
      t u big b κ (fun n => θ n*ρ n) n =
      candidateSelectedResidualCoefficient c L q r jStar hr hj take hkeep ξ
        t u big b κ θ n * ρ n := by
  unfold candidateSelectedResidualCoefficient
  ring
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMarkAtCut {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    (L : Fin (n + 1) → PhysicalMarkLists P J ell) (i : ℕ) : PhysicalMarkLists P J ell :=
  L ⟨min (i / 2) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
section
variable
  {N J ell n : ℕ}
  {P : Fin N → Finset ℕ}
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (j : Fin (n + 1))
include N J ell n P L j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_at_cut_even  :
    physicalMarkAtCut L (2 * j.val) = L j := by
  unfold physicalMarkAtCut
  congr 1
  apply Fin.ext
  have := j.isLt
  dsimp
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_at_cut_odd  :
    physicalMarkAtCut L (2 * j.val + 1) = L j := by
  unfold physicalMarkAtCut
  congr 1
  apply Fin.ext
  have := j.isLt
  dsimp
  omega
end
section Schedule
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ)
  (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedCoarseRow (i : ℕ)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    PhysicalBoundedMarkState P J ell B → ℂ :=
  if hi : i < 2 * n + 1 then
    if he : i % 2 = 0 then
      let j : Fin (n + 1) := ⟨i / 2, by omega⟩
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
        (fun o t => if o = .inr none ∧ t.1 = L j then F t else 0)
    else
      let j : Fin n := ⟨i / 2, by omega⟩
      physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j)
        (L j.succ) F
  else fun _ => 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedCoarseScalar (i : ℕ) : ℂ :=
  if hi : i < 2 * n + 1 then
    if he : i % 2 = 0 then 1
    else
      let j : Fin n := ⟨i / 2, by omega⟩
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (physicalSharedMarkLabels (C j) (physicalPermuteLabels (σ j) (L j.castSucc)))
          (aux j) : ℂ)
  else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_row_even (j : Fin (n + 1))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention (2 * j.val) F =
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
        (fun o t => if o = .inr none ∧ t.1 = L j then F t else 0) := by
  have hj := j.isLt
  have hi : 2 * j.val < 2 * n + 1 := by omega
  have he : (2 * j.val) % 2 = 0 := by omega
  have hd : (2 * j.val) / 2 = j.val := by omega
  have hjEq (h : (2 * j.val) / 2 < n + 1) : (⟨(2 * j.val) / 2, h⟩ : Fin (n + 1)) = j := Fin.ext hd
  unfold physicalSelectedCoarseRow
  rw [dif_pos hi, dif_pos he]
  simp only [hjEq]
  congr 1
  funext o t
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_row_odd (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedCoarseRow C aux k L σ τ β V ρ hV ω retention (2 * j.val + 1) F =
      physicalSelectedStateEdgeBlock C k ω β retention ρ V hV j (aux j) (σ j) (τ j)
        (L j.succ) F := by
  have hj := j.isLt
  have hi : 2 * j.val + 1 < 2 * n + 1 := by omega
  have he : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hd : (2 * j.val + 1) / 2 = j.val := by omega
  have hjEq (h : (2 * j.val + 1) / 2 < n) : (⟨(2 * j.val + 1) / 2, h⟩ : Fin n) = j := Fin.ext hd
  unfold physicalSelectedCoarseRow
  rw [dif_pos hi, dif_neg he]
  exact congrArg (fun t : Fin n =>
    physicalSelectedStateEdgeBlock C k ω β retention ρ V hV t (aux t) (σ t) (τ t)
      (L t.succ) F) (hjEq _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_scalar_even (j : Fin (n + 1)) :
    physicalSelectedCoarseScalar C aux L σ ω (2 * j.val) = 1 := by
  have hj := j.isLt
  have hi : 2 * j.val < 2 * n + 1 := by omega
  have he : (2 * j.val) % 2 = 0 := by omega
  simp only [physicalSelectedCoarseScalar, dif_pos hi, dif_pos he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_scalar_odd (j : Fin n) :
    physicalSelectedCoarseScalar C aux L σ ω (2 * j.val + 1) =
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (physicalSharedMarkLabels (C j) (physicalPermuteLabels (σ j) (L j.castSucc)))
          (aux j) : ℂ) := by
  have hj := j.isLt
  have hi : 2 * j.val + 1 < 2 * n + 1 := by omega
  have he : ¬ (2 * j.val + 1) % 2 = 0 := by omega
  have hd : (2 * j.val + 1) / 2 = j.val := by omega
  have hjEq (h : (2 * j.val + 1) / 2 < n) : (⟨(2 * j.val + 1) / 2, h⟩ : Fin n) = j := Fin.ext hd
  unfold physicalSelectedCoarseScalar
  rw [dif_pos hi, dif_neg he]
  exact congrArg (fun t : Fin n =>
    (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
      (ω t (physicalSharedMarkLabels (C t) (physicalPermuteLabels (σ t) (L t.castSucc)))
        (aux t) : ℂ)) (hjEq _)
end Schedule
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_repeated_big_prime_pattern_norm_le
    (hZ : PrimitiveZeroFreeHalfPlane) (c s z a v D ε : ℝ) (m : ℕ)
    (hc : 0 < c) (hs : 0 ≤ s) (hz : 0 ≤ z) (ha : 0 ≤ a)
    (hv : 0 < v) (hD : 0 ≤ D) (hε : 0 < ε) (hm : 0 < m) :
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {G : Type} [Fintype G] [DecidableEq G] (J ell : ℕ),
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ u : RepeatedBigLists P J ell → ℂ, u ∈ repeatedBigSymmetricSubspace →
    let slots := fun g => (probes g).map (Function.Embedding.inl (β := Fin ell))
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
      (repeatedBigSymmetrizeLinear (fun source => ∑ target,
        (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
          ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
            repeatedBigPrimePatternWeight probes r t i *
              repeatedBigUnbannedKernel V (fun _ _ => 1)
                (repeatedBigPrimePatternCut probes r t i) ζ
                (repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i)
                aux source target *
              physicalReturnPhase Θ
                (repeatedBigD (repeatedBigPrimePatternCut probes r t i) source aux)) * u target)) ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma slots).card + (t.sigma slots).card) * L ^ (-D)) *
        cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) u := by
  intro κ s' A₀ q w x
  filter_upwards [eventually_repeated_big_prime_projected_norm_le
    hZ c s z a v D ε m hc hs hz ha hv hD hε hm] with L hnorm
  intro Q h ξ G _ _ J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu slots kept
  have hb := hnorm J ell P V hdisj hP hmass hV hlog hcard hband
    probes hp r t hrt ζ Θ hζ u hu
  simpa only [repeated_big_prime_pattern_family_kernel] using hb
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigPrimePatternBound {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G) (Q : ℕ) (ξ : ℝ) :
    RepeatedBigPrimePatternIndex (ell := ell) probes r t → ℝ
  | .inl _ => 1
  | .inr _ => ((Q * Q : ℕ) / ξ) ^ 2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_bound_nonneg {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G) (Q : ℕ) (ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
    0 ≤ repeatedBigPrimePatternBound probes r t Q ξ i := by
  cases i with
  | inl u => exact zero_le_one
  | inr ab => exact sq_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_weight_norm {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) :
    ‖repeatedBigPrimePatternWeight probes r t i‖ = 1 := by
  cases i <;> simp [repeatedBigPrimePatternWeight, norm_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_kernel_norm_le {G : Type*}
    [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (source target : RepeatedBigLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
      (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    ‖repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i source target aux‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  intro kept
  cases i with
  | inl u => simp only [repeatedBigPrimePatternKernel, repeatedBigPrimePatternBound, norm_one, le_refl]
  | inr ab =>
      dsimp only [repeatedBigPrimePatternKernel, repeatedBigPrimePatternBound]
      refine repeated_big_prime_coefficient_norm_le P V ab.1.val ab.2.val _ _
        Q h _ _ hξ ?_ ?_ source target aux
      · intro d hd
        exact prime_product_retained_cell_mass _ _ h ξ hd
      · intro d hd
        exact prime_product_retained_cell_mass _ _ h ξ hd
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_odd_masked_pair_average_upper :
    ∃ K : ℝ, 0 < K ∧ ∀ (L : ℝ) (a b c d m : ℕ) [NeZero m]
      (W z q : ℝ) (P : Finset ℕ),
      1 ≤ L → (m : ℝ) ≤ Real.exp L →
      (∀ p ∈ m.primeFactors, L^2 ≤ (p : ℝ)) →
      a ≤ b → c ≤ d → 0 ≤ W → W ≤ z → 1 < z →
      0 ≤ q → q ≤ 1 → (∀ p ∈ P, 2 ≤ p) →
      (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
        ((oddMaskedPairBox a b c d m W z S).card : ℝ)) ≤
        K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
          (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 *
          (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ))) *
          (∏ p ∈ P, (1 + q/((p : ℝ)-1))) +
        ((m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2) := by
  obtain ⟨K, hK, hb⟩ := exists_odd_masked_pair_box_upper
  refine ⟨K, hK, ?_⟩
  intro L a b c d m hm W z q P hL hmL hmin hab hcd hW hWz hz hq0 hq1 hP
  let M := K * (((b : ℝ)-a)*((d : ℝ)-c)/(m : ℝ)) *
    (∏ p ∈ primeBand 0 W, (1 - 1/(p : ℝ)))^2 * (∏ p ∈ primeBand 0 z, (1 - 1/(p : ℝ)))
  let E := (m : ℝ)*(z^(10 : ℝ))^3 + (((b : ℝ)-a)+((d : ℝ)-c))*(z^(10 : ℝ))^2
  have hbound (S : Finset ℕ) (hS : S ∈ P.powerset) :
      bernoulliSubsetWeight q P S * ((oddMaskedPairBox a b c d m W z S).card : ℝ) ≤
        bernoulliSubsetWeight q P S * (M * (∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹) + E) := by
    exact mul_le_mul_of_nonneg_left
      (hb L a b c d m W z S hL hmL hmin hab hcd hW hWz hz
        (fun p hp => hP p (mem_powerset.mp hS hp)))
      (bernoulliSubsetWeight_nonneg hq0 hq1 P S)
  have hid : (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
        (M * (∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹) + E)) =
      M * (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S *
        (∏ p ∈ S, (1 - 1/(p : ℝ))⁻¹)) + E * (∑ S ∈ P.powerset, bernoulliSubsetWeight q P S) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    ring
  calc
    _ ≤ _ := sum_le_sum hbound
    _ = _ := hid
    _ = _ := by rw [bernoulli_mask_inverse_avoidance P q hP, sum_bernoulliSubsetWeight, mul_one]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_prime_shifted_divisibility {p u n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : n = 2*u+1) : p ∣ n-1 ↔ p ∣ u := by
  rw [hn, Nat.add_sub_cancel, hp.dvd_mul]
  have hnot : ¬p ∣ 2 := by
    intro h
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  simp only [hnot, false_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_unmarked_divisor_set (P : Finset ℕ)
    (hprime : ∀ p ∈ P, p.Prime) (hP2 : 2 ∉ P) (D u : ℕ) (v : ℕ × ℕ)
    (hv : v.1*v.2 = 2*u+1) :
    (P \ D.primeFactors).filter (fun p => p ∣ u) =
      (P \ D.primeFactors).filter (fun p => p ∣ v.1*v.2-1) := by
  apply filter_congr
  intro p hp
  have hpP := (mem_sdiff.mp hp).1
  exact (odd_prime_shifted_divisibility (hprime p hpP) (fun he => hP2 (he ▸ hpP)) hv).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_assignment_odd_pair_mem (P : Finset ℕ) {W z : ℝ} (hz : 0 ≤ z)
    (a b c d D u : ℕ) (v : ℕ × ℕ) (hv : v.1*v.2 = 2*u+1)
    (hrect : v.1 ∈ Ioc a b ∧ v.2 ∈ Ioc c d)
    (hrough : ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2)
    (hcond : primeAssignmentCondition P z u D) :
    v ∈ oddMaskedPairBox a b c d D W z (P \ D.primeFactors) := by
  classical
  apply mem_filter.mpr
  refine ⟨?_, hrough, ?_⟩
  · apply mem_filter.mpr
    refine ⟨?_, ?_⟩
    · simpa only [Finset.product_eq_sprod, mem_product] using hrect
    · rw [hv, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hcond.1,
        mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod]
  · intro p hp hp2 hpD hpA heq
    obtain ⟨hprime, _, hpz⟩ := (mem_primeBand_iff le_rfl hz p).mp hp
    have hpP : p ∉ P := by
      intro hpP
      exact hpA (mem_sdiff.mpr ⟨hpP, fun hpf => hpD (Nat.dvd_of_mem_primeFactors hpf)⟩)
    have hn : 1 ≤ v.1*v.2 := by omega
    have hdiv : p ∣ v.1*v.2-1 := (Nat.modEq_iff_dvd' hn).mp heq.symm
    exact hpD (hcond.2 p hprime hpz hpP ((odd_prime_shifted_divisibility hprime hp2 hv).mp hdiv))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def oddPairAssignmentPower (a b c d D : ℕ) (W z : ℝ)
    (P : Finset ℕ) (q : ℝ) (v : ℕ × ℕ) : ℝ := by
  classical
  exact if v ∈ oddMaskedPairBox a b c d D W z (P \ D.primeFactors) then
    q^(((P \ D.primeFactors).filter (fun p => p ∣ v.1*v.2-1)).card) else 0
section
variable
  (P : Finset ℕ)
  (hprime : ∀ p ∈ P, p.Prime)
  (hP2 : 2 ∉ P)
  {q N W z : ℝ}
  (hq : 0 ≤ q)
  (hN : 0 ≤ N)
  (hz : 0 ≤ z)
include P hprime hP2 q N W z hq hN hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_assignment_term_le_odd_pair
    (a b c d D u : ℕ) (v : ℕ × ℕ) (hv : v.1*v.2 = 2*u+1)
    (hrect : v.1 ∈ Ioc a b ∧ v.2 ∈ Ioc c d)
    (hrough : ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) :
    primeAssignmentTerm P q z N u D ≤
      (1/N) * oddPairAssignmentPower a b c d D W z P q v := by
  classical
  by_cases hcond : primeAssignmentCondition P z u D
  · have hmem := prime_assignment_odd_pair_mem P hz a b c d D u v hv hrect hrough hcond
    rw [primeAssignmentTerm, if_pos hcond, oddPairAssignmentPower, if_pos hmem,
      shifted_unmarked_divisor_set P hprime hP2 D u v hv]
    apply le_of_eq
    ring
  · rw [primeAssignmentTerm, if_neg hcond]
    apply mul_nonneg (by positivity)
    unfold oddPairAssignmentPower
    split_ifs <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_prime_assignment_le_odd_pair_sum
    (a b c d D : ℕ) (S : Finset (ℕ × ℕ)) (u : ℕ × ℕ → ℕ)
    (hv : ∀ v ∈ S, v.1*v.2 = 2*u v+1)
    (hrect : ∀ v ∈ S, v.1 ∈ Ioc a b ∧ v.2 ∈ Ioc c d)
    (hrough : ∀ v ∈ S, ∀ p ∈ primeBand 0 W, ¬p ∣ v.1*v.2) :
    (∑ v ∈ S, primeAssignmentTerm P q z N (u v) D) ≤
      (1/N) * ∑ v ∈ oddMaskedPairBox a b c d D W z (P \ D.primeFactors),
        q^(((P \ D.primeFactors).filter (fun p => p ∣ v.1*v.2-1)).card) := by
  classical
  have hpoint := sum_le_sum (fun v hvS =>
    prime_assignment_term_le_odd_pair P hprime hP2 hq hN hz a b c d D (u v) v
      (hv v hvS) (hrect v hvS) (hrough v hvS))
  rw [← mul_sum] at hpoint
  refine hpoint.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  unfold oddPairAssignmentPower
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hvS
    exact (mem_filter.mp hvS).2
  · intro v _ _
    positivity
end
end Bounty
end
section
open scoped Classical
open Finset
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
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (steps : List (Option (J ⊕ K)))
  (initial : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B →
    (g : Fin N) → Finset (P g))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
end Full
end Bounty
end
section
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
variable (steps : List (Option (I ⊕ K))) (C₀ : Fin N → Finset (Fin J))
  (L : PhysicalMarkLists P J ell)
end Physical
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (before after : Fin N → Finset (Fin J)) (tag : Option (I ⊕ K))
  (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
  (e : PhysicalFullLedgerEvent C k tag s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_observation_permutation
    (htag : tag = none) (L R : PhysicalBoundedMarkState P J ell B)
    (hs : physicalBoundedMarkEncode before L = s)
    (ht : physicalBoundedMarkEncode after R = physicalFullLedgerEventTarget C k tag s e) :
    ∃ σ : PhysicalPermutations (Fin N) J ell,
      physicalFullEventObservation C k before after tag s e = .inl σ ∧
      R.1 = physicalPermuteLabels σ L.1 := by
  subst tag
  exact ⟨_, rfl, physical_encoded_permutation_marks C k before after s e L R hs ht⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_observation_ghost (j : I) (htag : tag = some (.inl j)) :
    physicalFullEventObservation C k before after tag s e = .inr none := by
  subst tag
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_observation_edge (j : K) (htag : tag = some (.inr j)) :
    ∃ a : PhysicalAuxLabels P (C j),
      physicalFullEventObservation C k before after tag s e = .inr (some ⟨j, a⟩) := by
  subst tag
  exact ⟨e.1, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_encoded_ghost_mark_step (j : I) (htag : tag = some (.inl j))
    (hcut : before = after) (L R : PhysicalBoundedMarkState P J ell B)
    (hs : physicalBoundedMarkEncode before L = s)
    (ht : physicalBoundedMarkEncode after R = physicalFullLedgerEventTarget C k tag s e) :
    R.1 = L.1 := by
  subst tag
  subst after
  exact physical_encoded_ghost_marks C k before j s e L R hs ht
end Physical
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_shifted_rough_mass_density_lower (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ K : ℝ, 0 < K ∧ ∀ (c q b : ℝ) (r h : ℕ),
      0 < c → 0 < r → 0 ≤ q → q < 1 →
      (11/5 : ℝ)*(r : ℝ)*c = 1 →
      0 < b → 1 ≤ h → Even h → b*(4*(h : ℝ)+2) < 1/2 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop,
        ((shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
            (1-K*Real.exp (-(h : ℝ)))-ε) *
          candidateCoefficientWindowMass c L q r jStar / L ≤
        candidateShiftedRoughMass c L q r jStar (Real.exp (b*L)) := by
  obtain ⟨K, hK, hmass⟩ := exists_candidate_shifted_rough_mass_estimate hZ
  refine ⟨K, hK, ?_⟩
  intro c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  obtain ⟨J, hJ⟩ := hmass c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  refine ⟨J, ?_⟩
  intro jStar hj ε hε
  have hpow : Tendsto (fun L : ℝ => L^(-16 : ℝ)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 16)
  have hlim := (exponential_shifted_prime_avoidance_product_tendsto hb).mul
    (hpow.const_sub (1-K*Real.exp (-(h : ℝ))))
  simp only [sub_zero] at hlim
  have hev := hlim.eventually_const_lt (show
    (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
        (1-K*Real.exp (-(h : ℝ)))-ε <
      (shiftedSieveRatioConstant*Mertens.primeProductLimitConstant/b)*
        (1-K*Real.exp (-(h : ℝ))) by linarith)
  filter_upwards [hJ jStar hj, hev, eventually_gt_atTop (0 : ℝ)] with L hm hd hL
  have hXA : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hlower : candidateCoefficientWindowMass c L q r jStar *
      shiftedPrimeAvoidanceProduct (Real.exp (b*L)) *
        (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ)) ≤
      candidateShiftedRoughMass c L q r jStar (Real.exp (b*L)) := by
    have h := (neg_le_neg hm).trans (neg_abs_le _)
    nlinarith
  calc
    _ ≤ ((L*shiftedPrimeAvoidanceProduct (Real.exp (b*L)))*
          (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ))) *
          candidateCoefficientWindowMass c L q r jStar / L := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd.le hXA) hL.le
    _ = candidateCoefficientWindowMass c L q r jStar *
        shiftedPrimeAvoidanceProduct (Real.exp (b*L)) *
        (1-K*Real.exp (-(h : ℝ))-L^(-16 : ℝ)) := by field_simp
    _ ≤ _ := hlower
end Bounty
end
section
namespace Bounty
open Finset Filter Real
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_rough_depth_approx_succ_of_prime_error {n : ℕ} {S : ℝ}
    (hS : 0 ≤ S) (hprev : UniformRoughDepthApprox n S)
    (hprime : ∀ a ε : ℝ, 0 < a → 0 < ε →
      ∀ᶠ L : ℝ in atTop, ∀ w : ℝ, a ≤ w →
        |normalizedPrimeCellCount L S (exp (w*L))-1/w| ≤ ε) :
    UniformRoughDepthApprox (n+1) S := by
  intro a b γ₀ gap ha hγ₀ hgap ε hε
  by_cases hγb : γ₀ < b
  · have hεq : 0 < ε/4 := by positivity
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      uniform_rough_depth_cofactor_sum_error hS hprev ha hγ₀ hγb hεq,
      buchstab_depth_prime_kernel_uniform_error n ha hγ₀ hγb hεq,
      eventually_normalized_buchstab_cell_error ha hγ₀ hS 1,
      hprime a (ε/4) ha hεq,
      eventually_logarithmic_cell_width_div_le (S := 0) (by norm_num) hεq]
      with L hL hcofactor hkernel hrec hprimeL hsmall
    intro w γ haw hwb hγ hgapw htop
    have hγw : γ ≤ w := by linarith
    have htop' : w+L^(-S)/L ≤ ((n : ℝ)+3)*γ := by
      simpa only [Nat.cast_add, Nat.cast_one, show (n : ℝ)+1+2 = (n : ℝ)+3 by ring] using htop
    have hc := hcofactor w γ haw hwb hγ hγw htop'
    have hk := hkernel w γ haw hwb hγ hγw
    have hp := hprimeL w haw
    have hr := hrec γ hγ (exp (w*L))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right haw hL.le))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγw hL.le))
    have hs : L^(-(1 : ℝ)) ≤ ε/4 := by
      simpa only [neg_zero, rpow_zero, rpow_neg_one, one_div] using hsmall
    have hrhi := hr.2.trans hs
    have hcl := (abs_le.mp hc).1
    have hcu := (abs_le.mp hc).2
    have hkl := (abs_lt.mp hk).1
    have hku := (abs_lt.mp hk).2
    have hpl := (abs_le.mp hp).1
    have hpu := (abs_le.mp hp).2
    apply abs_le.mpr
    constructor <;> linarith [hr.1]
  · filter_upwards [] with L
    intro w γ haw hwb hγ hgapw htop
    exfalso
    exact hγb (by linarith)
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePrimeBandRoughMass (c L q : ℝ) (r jStar : ℕ)
    (A B z : ℝ) : ℝ := by
  classical
  exact ∑ p ∈ primeBand A B,
    ∑ u ∈ (shiftedRoughSet (arithmeticProductWindow 1 (Real.exp L)) z).filter
      (fun u => p ∣ 2*u+1), candidateCoefficient c L q r jStar u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_rough_prime_filter_eq (T : Finset ℕ) {z : ℝ} (hz : 0 ≤ z) (p : ℕ) :
    (shiftedRoughSet T z).filter (fun u => p ∣ 2*u+1) =
      T.filter (fun u => p ∣ 2*u+1 ∧
        ∀ q ∈ (primeBand 0 z).erase 2, ¬q ∣ 2*u+1) := by
  classical
  ext u
  simp only [mem_filter, mem_shifted_rough_set_iff]
  rw [two_mul_add_one_odd_prime_avoidance_iff_rough u hz]
  tauto
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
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
    [∀ c, Fintype (A k c)]
    (ω : ∀ c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (ρ v vmin : ℝ) (V η : Fin N → ℝ)
end Edge
end Bounty
end
section
open Finset Classical
namespace Bounty
section Reindex
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Reindex
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prod_pow_le_common_power {I : Type*} [Fintype I]
    (a : I → ℝ) (d : I → ℕ) (β : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hab : ∀ i, a i ≤ β) :
    (∏ i, a i ^ d i) ≤ β ^ (∑ i, d i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (s := univ) (fun i _ => pow_nonneg (ha i) _)
    (fun i _ => pow_le_pow_left₀ (ha i) (hab i) _)
section Factor
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
variable {P : Fin N → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : Fin N → ℝ) (T : ℕ) (β : ℝ)
end Factor
end Bounty
end
section
open scoped Classical
namespace Bounty
section Translation
variable {G H : Type*} [Fintype G] [Fintype H]
  {P : G → Finset ℕ} {J ell B : ℕ}
  (small : G → Prop) (e : {g : G // ¬small g} ≃ H)
  (C : G → Finset (Fin J)) (hC : ∀ g, small g → C g = ∅)
  (aux : PhysicalAuxLabels P C) (L : PhysicalMarkLists P J ell)
  {Z : H → Type*} (q : ∀ h, BoundedOrderedTuple (Z h) B) (k : ℤ)
  (r : PhysicalResidues (fun g : {g // small g} => P g.val))
end Translation
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCleanInitialAction {S G : Type*}
    [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (y : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) : ℂ :=
  let τ := fullActivePermutation (cleanPhysicalSlotChange C)
  let source := (cleanFullMemoryEquiv P J ell B (τ.symm y)).2.2.1
  let Sp := fun g => physicalFullSharedIndices (ell := ell) (C g)
  let cp := (productActiveMemorySplit Sp B y).1
  let sp := (productActiveMemorySplit Sp B y).2
  ∑ e : FullActiveEdgeEvent (fun g (p : P g) => p.val) Sp B
      (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y,
    (fullActiveEdgeEventWeight (fun g (p : P g) => p.val) Sp B
      (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d)
      (fun _ aux => physicalAuxMass V C aux) (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V y e : ℂ) *
    (if (∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅) ∧
        (∀ g i, (e.2 g).2.2.2 i ∉ initial g) then
      let fresh := physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
        (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
          (physicalMixedEdgeDelta C k d cp e.1) (physicalMixedEdgeD C d cp e.1)
          (fun g => (Sp g)ᶜ.card) B sp e.2 g).1)
      let target := repeatedBigFill C source (cleanFullFreshEquiv P C fresh)
      if repeatedBigAuxAvoids C e.1 source ∧ repeatedBigAuxAvoids C e.1 target then
        K source target e.1 * physicalPhase ζ (physicalMixedSharedD C d cp e.1) *
          physicalReturnPhase θ (physicalMixedBigStep C k cp e.1 * (physicalSharedProduct d : ℕ))
      else 0
    else 0) *
    f (fullActiveEdgeEventTarget (fun g (p : P g) => p.val) Sp B
      (fun _ => PhysicalAuxLabels P C) (physicalMixedEdgeDelta C k d) (physicalMixedEdgeD C d) y e)
      (physicalTranslateResidues rs (physicalMixedBigStep C k cp e.1 * (physicalSharedProduct d : ℕ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_total_phase {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
    (C : G → Finset (Fin J)) (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B)
    (aux : PhysicalAuxLabels P C) (ζ : ℝ)
    (hPs : ∀ s p, p ∈ Ps s → 0 < p) (hP : ∀ g p, p ∈ P g → 0 < p) :
    physicalPhase ζ (physicalMixedSharedD C d
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (fullActivePermutation (cleanPhysicalSlotChange C) x)).1 aux) =
      physicalPhase ζ (cleanFullSharedD C
        (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux) *
      physicalPhase ζ (physicalSharedProduct d) := by
  unfold physicalMixedSharedD
  rw [clean_physical_shared_D_reencode]
  have hb : 0 < cleanFullSharedD C (productActiveMemorySplit (cleanFullSharedSlots C) B x).1 aux := by
    unfold cleanFullSharedD
    exact prod_pos fun g _ => mul_pos
      (prod_pos fun j _ => hP g _ ((productActiveMemorySplit (cleanFullSharedSlots C) B x).1 g j).property)
      (prod_pos fun j _ => hP g _ (aux g j).property)
  rw [physical_phase_mul ζ (clean_hybrid_shared_product_pos d hPs) hb, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_initial_action_reencode {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
    (hPs : ∀ s p, p ∈ Ps s → 0 < p) (hP : ∀ g p, p ∈ P g → 0 < p)
    (x : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) :
    physicalMixedCleanInitialAction initial V b C ζ θ ρ k K d
      (fun y r => f ((fullActivePermutation (cleanPhysicalSlotChange C)).symm y) r)
      (fullActivePermutation (cleanPhysicalSlotChange C) x) rs =
    cleanFullMemoryInitialEventAction initial V b C ζ θ ρ k (canonicalMixedEdgeD C d) K d f x rs := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let c := (productActiveMemorySplit (cleanFullSharedSlots C) B x).1
  let source := (cleanFullMemoryEquiv P J ell B x).2.2.1
  let Θ := fun (a : PhysicalAuxLabels P C) (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) =>
    if repeatedBigAuxAvoids C a source ∧
        repeatedBigAuxAvoids C a (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) then
      K source (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) a *
        physicalPhase ζ (cleanFullSharedD C c a) * physicalReturnPhase θ (cleanFullSharedStep k C c a d) *
        physicalPhase ζ (physicalSharedProduct d) else 0
  have h := physical_mixed_clean_initial_sum_reencode initial C k d (physicalAuxMass V C)
    (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V Θ
    (fun a z => f z (physicalTranslateResidues rs (cleanFullSharedStep k C c a d)))
    (fun a => hf _) x
  dsimp only at h
  refine Eq.trans ?_ (h.trans ?_)
  · dsimp only [physicalMixedCleanInitialAction]
    apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      rw [physical_mixed_clean_step_reencode C d x e.1 k]
      congr 1
      congr 1
      dsimp only [Θ, source, c]
      have hx : (fullActivePermutation (cleanPhysicalSlotChange C)).symm
          (fullActivePermutation (cleanPhysicalSlotChange C) x) = x :=
        Equiv.symm_apply_apply _ _
      have hsrc := congrArg (fun z : CleanFullMemoryState P J ell B =>
        (cleanFullMemoryEquiv P J ell B z).2.2.1) hx
      rw [hsrc]
      split_ifs
      · rw [physical_mixed_clean_total_phase C d x e.1 ζ hPs hP]
        ring
      all_goals rfl
  · unfold cleanFullMemoryInitialEventAction
    apply sum_congr
    · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
    · intro e _
      rfl
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_determinant_character_sum (E N M H Z : Finset ℕ)
    (k : ℤ) [NeZero (2 * k.natAbs)] (η : ℝ → ℝ → ℝ) (α aH : ℕ → ℂ)
    {W : ℝ} (hW : 2 ≤ W) (hM : ∀ m ∈ M, 0 < m)
    (hrough : ∀ m ∈ M, ∀ p ∈ m.primeFactors, W < (p : ℝ))
    (hsmall : (k.natAbs : ℝ) ≤ W)
    (hpos : ∀ e n, η e n ≠ 0 → 0 < e)
    (hmem : ∀ e n : ℕ, η e n ≠ 0 → e ∈ E ∧ n ∈ N) :
    (∑ y ∈ typeIIDeterminantDomain E N M H {k} Z,
        typeIIShiftComplexWeight (fun e n => η e n) α aH y) =
      (1 / ((2 * k.natAbs).totient : ℂ)) *
        ∑ χ : DirichletCharacter ℂ (2 * k.natAbs),
          ∑ y ∈ typeIICrossSlice M H Z k,
            typeIIRealShiftWeight η α aH y * χ (y.2.1.1 : ZMod (2 * k.natAbs)) *
              conj (χ (y.2.2.1 : ZMod (2 * k.natAbs))) := by
  classical
  have hk : k ≠ 0 := by
    intro hk
    have hne := NeZero.ne (2 * k.natAbs)
    simp [hk] at hne
  have habs : (k.natAbs : ℝ) = |(k : ℝ)| := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs k)
  have hs : (∑ y ∈ typeIIDeterminantDomain E N M H {k} Z,
      typeIIShiftComplexWeight (fun e n => η e n) α aH y) =
      ∑ y ∈ (typeIICrossSlice M H Z k).filter
        (fun y => Nat.ModEq (2 * k.natAbs) y.2.1.1 y.2.2.1),
          typeIIRealShiftWeight η α aH y := by
    unfold typeIIDeterminantDomain typeIICrossSlice
    rw [filter_filter]
    simp only [sum_filter]
    apply sum_congr rfl
    intro y hy
    obtain ⟨hkz, hvw⟩ := mem_product.mp hy
    have hyk : y.1.1 = k := mem_singleton.mp (mem_product.mp hkz).1
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hp := typeII_smooth_shift_pointwise E N η α aH
      (hM _ (mem_product.mp hw).1) (hrough _ (mem_product.mp hv).1)
      (show |(y.1.1 : ℝ)| ≤ W by simpa only [hyk, ← habs] using hsmall) hpos hmem
    simpa only [hyk] using hp
  rw [hs]
  apply typeII_congruence_character_sum
  intro y hy
  have hrange := (mem_filter.mp hy).1
  have hm := (mem_product.mp (mem_product.mp (mem_product.mp hrange).2).2).1
  exact typeII_rough_coprime_twice_natAbs (hM _ hm) hk hW (hrough _ hm) hsmall
section
variable
  {L E V e n : ℝ}
  (hL : 0 < L)
  (hE : 0 < E)
  (hV : 0 < V)
  (hne : typeIIEMajorant (L ^ 88) (e / E) * typeIINMajorant (n / V) ≠ 0)
include L E V e n hL hE hV hne
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_real_support  :
    0 < e ∧ e < 2 * E ∧ n < 3 * V := by
  have he := typeII_e_majorant_normalized_support hL (left_ne_zero_of_mul hne)
  have hn := typeII_n_majorant_normalized_support (right_ne_zero_of_mul hne)
  have hlo : 0 < e / E := lt_trans (by positivity) he.1
  exact ⟨(div_pos_iff_of_pos_right hE).mp hlo,
    (div_lt_iff₀ hE).mp he.2, (div_lt_iff₀ hV).mp hn.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_real_box  :
    E / (2 * L ^ 88) < e ∧ e < 2 * E ∧ V / 2 < n ∧ n < 3 * V := by
  have he := typeII_e_majorant_normalized_support hL (left_ne_zero_of_mul hne)
  have hn := typeII_n_majorant_normalized_support (right_ne_zero_of_mul hne)
  refine ⟨?_, (div_lt_iff₀ hE).mp he.2, ?_, (div_lt_iff₀ hV).mp hn.2⟩
  · have hh := (lt_div_iff₀ hE).mp he.1
    calc
      E / (2 * L ^ 88) = ((L ^ 88)⁻¹ / 2) * E := by ring
      _ < e := hh
  · have hh := (lt_div_iff₀ hV).mp hn.1
    calc
      V / 2 = (1 / 2 : ℝ) * V := by ring
      _ < n := hh
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_integer_support {L E V : ℝ}
    (hL : 0 < L) (hE : 0 < E) (hV : 0 < V) (e n : ℕ)
    (hne : typeIIEMajorant (L ^ 88) ((e : ℝ) / E) *
      typeIINMajorant ((n : ℝ) / V) ≠ 0) :
    e ∈ Icc ⌈E / (2 * L ^ 88)⌉₊ ⌊2 * E⌋₊ ∧ n ∈ Icc ⌈V / 2⌉₊ ⌊3 * V⌋₊ := by
  have hs := typeII_majorant_real_box hL hE hV hne
  exact ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hs.1.le, Nat.le_floor hs.2.1.le⟩,
    mem_Icc.mpr ⟨Nat.ceil_le.mpr hs.2.2.1.le, Nat.le_floor hs.2.2.2.le⟩⟩
end Bounty
end
section
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_original_box_reduction {c b q : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hq0 : 0 ≤ q) (hq1 : q < 1) {r : ℕ} (hr : 6 ≤ r) :
    ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∀ A D : ℝ,
      ∀ᶠ L : ℝ in atTop, ∀ (E : ℝ) (F : ℕ → ℕ → ℂ),
        1 ≤ E → log E ≤ (1-b)*L →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
        (∀ u ∈ arithmeticProductWindow 1 (exp L), ∀ m ∈ (2*u+1).divisors,
          ¬(∀ p ∈ m.primeFactors, exp (sqrt L) ≤ (p : ℝ)) → F u m = 0) →
        ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
            (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m) -
          ∑ u ∈ arithmeticProductWindow 1 (exp L),
            candidateBoxRangeCoefficient c L q r jStar E L u*∑ m ∈ (2*u+1).divisors, F u m‖ ≤
          exp L*L^(-D) := by
  obtain ⟨J,hJ⟩ := exists_candidate_compact_divisor_test_reduction hc hb hq0 hq1 hr
  refine ⟨J,fun jStar hj A D => ?_⟩
  filter_upwards [hJ jStar hj A (D+1),
    eventually_candidate_allocation_box_error hc (show 0 < r by omega) hq0 hq1 A (D+1),
    eventually_ge_atTop (2 : ℝ)] with L hcompact hbox hL
  intro E F hE hlogE hF hsupp
  have hL0 : 0 < L := by linarith
  let middle : ℂ := ∑ u ∈ arithmeticProductWindow 1 (exp L),
    (candidateCompactRangeCoefficient c L q r jStar E u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m
  calc
    _ ≤ ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
          (candidateCoefficient c L q r jStar u : ℂ)*∑ m ∈ (2*u+1).divisors, F u m)-middle‖ +
        ‖middle-(∑ u ∈ arithmeticProductWindow 1 (exp L),
          candidateBoxRangeCoefficient c L q r jStar E L u*∑ m ∈ (2*u+1).divisors, F u m)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ middle _
    _ ≤ exp L*L^(-(D+1))+exp L*L^(-(D+1)) :=
      (add_le_add) (hcompact E F hE hlogE hF hsupp) (hbox jStar E F hF)
    _ = (2/L)*(exp L*L^(-D)) := by
      rw [show -(D+1) = -D+(-1) by ring, rpow_add hL0, rpow_neg_one]
      ring
    _ ≤ exp L*L^(-D) :=
      mul_le_of_le_one_left (by positivity) ((div_le_one hL0).mpr hL)
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_slice_sum_reindex (M H Z : Finset ℕ) (k : ℤ)
    (W : TypeIIShiftIndex → ℂ) (hM : ∀ m ∈ M, 0 < m) (hk : k ≠ 0) :
    (∑ y ∈ typeIICrossSlice M H Z k, W y) =
      ∑ z ∈ Z, ∑ m ∈ M, ∑ h' ∈ H, ∑ m' ∈ M, ∑ h ∈ H,
        if m'*h=z ∧ (z : ℤ)+k=(m : ℤ)*h' then
          W ((k,z),((m,h),(m',h'))) else 0 := by
  classical
  simp only [typeIICrossSlice, sum_filter, sum_product, sum_singleton]
  apply sum_congr rfl
  intro z hz
  apply sum_congr rfl
  intro m hm
  simp only [TypeIICrossConditions, hM m hm, true_and]
  rw [sum_comm]
  calc
    _ = ∑ m' ∈ M, ∑ h' ∈ H, ∑ h ∈ H,
        if z=m'*h ∧ (z : ℤ)+k=(m : ℤ)*h' then
          W ((k,z),((m,h),(m',h'))) else 0 := by
      apply sum_congr rfl
      intro m' hm'
      rw [sum_comm]
      apply sum_congr rfl
      intro h' hh'
      apply sum_congr rfl
      intro h hh
      by_cases hcross : z=m'*h ∧ (z : ℤ)+k=(m : ℤ)*h'
      · rw [if_pos ⟨hk, hcross⟩, if_pos hcross]
      · rw [if_neg (fun hc => hcross hc.2), if_neg hcross]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h' hh'
      apply sum_congr rfl
      intro m' hm'
      apply sum_congr rfl
      intro h hh
      simp only [eq_comm (a := z) (b := m'*h)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_slice_singleton_eq_cross_pair_coefficient
    (M H : Finset ℕ) (k : ℤ) (z w : ℕ)
    (A : ℕ → ℂ) (W : ℕ → ℝ) (B : ℕ → ℂ) (ρ ξ₁ ξ₂ ξ₃ : ℝ)
    (hM : ∀ m ∈ M, 0 < m) (hk : k ≠ 0) (hzw : (z : ℤ)+k=(w : ℤ)) :
    (∑ y ∈ typeIICrossSlice M H {z} k,
      A y.2.1.1 * conj (A y.2.2.1) * typeIISeparatedH W B ρ y.2.1.2 *
        conj (typeIISeparatedH W B ρ y.2.2.2) *
        typeIIPhase ξ₁ y.2.1.1 * typeIIPhase ξ₂ y.2.2.1 * typeIIPhase ξ₃ y.1.2) =
      typeIICrossPairCoefficient M H A W B ρ ξ₁ ξ₂ ξ₃ z w := by
  classical
  rw [typeII_cross_slice_sum_reindex M H {z} k _ hM hk, sum_singleton]
  unfold typeIICrossPairCoefficient
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro h' hh'
  apply sum_congr rfl
  intro m' hm'
  apply sum_congr rfl
  intro h hh
  have hcross : ((z : ℤ)+k=(m : ℤ)*h') ↔ m*h'=w := by
    rw [hzw]
    constructor <;> intro heq <;> exact_mod_cast heq.symm
  simp only [hcross]
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_box_finite_convolution {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (E R X : ℝ) (U₀ : Finset ℕ) (F : ℕ → ℂ),
      (∀ u ∈ U₀, 0 < u ∧ (u : ℝ) ≤ X) →
      (∑ u ∈ U₀,
        candidateBoxRangeCoefficient c L q r jStar E R u*F u) =
      ∑ p ∈ candidateSmallPSet c L (X+1), (candidatePWeight c L q p : ℂ)*
        ∑ n ∈ orderedSlotProductSupport (candidateQSlotChoices c L r jStar),
          candidateBoxRangeQWeight c L r jStar E R n*
            (if p*n ∈ U₀ then F (p*n) else 0) := by
  classical
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L hpool hL
  intro q r jStar E R X U₀ F hU₀
  let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  let S := candidateSmallPSet c L (X+1)
  let B := orderedSlotProductSupport (candidateQSlotChoices c L r jStar)
  let U := U₀
  let T := (S ×ˢ B).image (fun z => z.1*z.2)
  have hS : ∀ p ∈ S, p ∈ Nat.factoredNumbers P := fun p hp =>
    ((mem_candidateSmallPSet_iff c L _ p).mp hp).2
  have hB : ∀ n ∈ B, n ≠ 0 ∧ Disjoint n.primeFactors P := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact ⟨prod_ne_zero_iff.mpr (fun slot _ =>
      candidate_Q_slot_nonzero c L r jStar slot (x slot).property),
      candidate_Q_tuple_primeFactors_disjoint (mul_nonneg hc.le hL) hpool x⟩
  have hreindex := supported_free_complex_product_reindex P S B hS hB
    (fun p => (candidatePWeight c L q p : ℂ)) (candidateBoxRangeQWeight c L r jStar E R)
    (fun u => if u ∈ U then F u else 0)
  symm
  calc
    _ = ∑ u ∈ T, (candidatePWeight c L q (primePoolPart P u) : ℂ)*
        candidateBoxRangeQWeight c L r jStar E R (primePoolFreePart P u)*
        (if u ∈ U then F u else 0) := by
      simp_rw [mul_sum, ← mul_assoc]
      exact hreindex
    _ = ∑ u ∈ T, candidateBoxRangeCoefficient c L q r jStar E R u*
        (if u ∈ U then F u else 0) := by
      apply sum_congr rfl
      intro u hu
      obtain ⟨pn,hpn,rfl⟩ := mem_image.mp hu
      obtain ⟨hp,hn⟩ := mem_product.mp hpn
      obtain ⟨hn0,hnfree⟩ := hB pn.2 hn
      have hp0 := Nat.ne_zero_of_mem_factoredNumbers (hS pn.1 hp)
      rw [primePoolPart_mul_of_free (hS _ hp) hn0 hnfree,
        primePoolFreePart_mul_of_free (hS _ hp) hn0 hnfree]
      unfold candidateBoxRangeCoefficient
      rw [candidate_marked_weight_mul_of_free c L q hn0 hnfree pn.1,
        primePoolFreePart_mul_of_free (hS _ hp) hn0 hnfree,
        candidate_P_weight_eq_marked c L q hp0]
      ring
    _ = ∑ u ∈ T.filter (fun u => u ∈ U), candidateBoxRangeCoefficient c L q r jStar E R u*F u := by
      rw [sum_filter]
      simp only [mul_ite, mul_zero]
    _ = ∑ u ∈ U.filter (fun u => u ∈ T), candidateBoxRangeCoefficient c L q r jStar E R u*F u := by
      congr 1
      ext u
      simp only [mem_filter, and_comm]
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro u hu
      by_cases ht : u ∈ T
      · simp only [ht, if_true]
      · simp only [ht, if_false]
        have hnot : primePoolFreePart P u ∉ B := by
          intro hn
          have hurange := hU₀ u hu
          have hu0 : u ≠ 0 := (hurange.1).ne'
          have hpu : (primePoolPart P u : ℝ) ≤ (u : ℝ) := by
            exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (primePoolPart_dvd P u)
          have hp : primePoolPart P u ∈ S := by
            apply (mem_candidateSmallPSet_iff c L _ _).mpr
            exact ⟨by linarith [hurange.2],primePoolPart_mem_factoredNumbers P u⟩
          exact ht (mem_image.mpr ⟨(primePoolPart P u,primePoolFreePart P u),
            mem_product.mpr ⟨hp,hn⟩,primePoolPart_mul_primePoolFreePart P u⟩)
        have hz := candidate_box_Q_support c L r jStar E R (primePoolFreePart P u) hnot
        change 0 = candidateBoxRangeQWeight c L r jStar E R (primePoolFreePart P u) * _ * _
        rw [hz, zero_mul, zero_mul]
end Bounty
end
section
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
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ) (steps : List (Option (J ⊕ K)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonResidualWeight
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x) : ℂ :=
  (finiteEventPathWeight (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D)
    (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x p : ℂ) *
  finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D)
    (fullMixedBirthResidualPhase n S B A Δ D edgePhase) steps x p
end Full
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_diagonal_moment_cost {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ X : ℝ, 1 ≤ X → log X ≤ C*L →
      2*(⌊6*X⌋₊ : ℝ)*(1+log (⌊6*X⌋₊ : ℝ))^15 ≤ X*L^(16 : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (12*(1+C+log 6)^15 : ℝ)] with L hL hK
  intro X hX hlogX
  have hX0 : 0 < X := by linarith
  have hNpos : (0 : ℝ) < ⌊6*X⌋₊ := by
    exact_mod_cast (Nat.floor_pos.mpr (show 1 ≤ 6*X by linarith))
  have hNle : (⌊6*X⌋₊ : ℝ) ≤ 6*X := Nat.floor_le (by positivity)
  have h6 : 0 ≤ log 6 := log_nonneg (by norm_num)
  have hlog : 1+log (⌊6*X⌋₊ : ℝ) ≤ (1+C+log 6)*L := by
    have hh := log_le_log hNpos hNle
    rw [log_mul (by norm_num : (6 : ℝ) ≠ 0) hX0.ne'] at hh
    nlinarith
  calc
    _ ≤ (12*X)*((1+C+log 6)*L)^15 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hlog 15)
        (by positivity) (by positivity)
    _ = (12*(1+C+log 6)^15)*X*L^15 := by rw [mul_pow]; ring
    _ ≤ L*X*L^15 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK hX0.le) (pow_nonneg (by linarith) _)
    _ = X*L^(16 : ℝ) := by norm_num only [rpow_ofNat]; ring
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFiniteMellinIntegrand (c L q : ℝ) (r jStar : ℕ)
    (E B : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (ξ : ℝ) : ℂ :=
  finiteWindowMellinIntegrand L B (S)
    (candidateBoxRangeCoefficient c L q r jStar E L)
    (fun u => ∑ m ∈ (2*u+1).divisors, F u m) ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_finite_mellin_integrable (c L q : ℝ) (r jStar : ℕ)
    (E B : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (hS : ∀ u ∈ S, 0 < u) :
    Integrable (candidateFiniteMellinIntegrand c L q r jStar E B S F) := by
  apply finite_window_mellin_integrable
  intro u hu
  exact hS u hu
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_finite_smooth_mellin_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (R : ℝ) (hR : 1 ≤ R) (B : ℝ) (hB : 0 ≤ B) (A D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (E : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ R*exp L) →
      (∀ u ∈ S, ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      ‖(∑ u ∈ S, candidateBoxRangeCoefficient c L q r jStar E L u *
          (typeIIWindowSmooth (L^(-B)) ((u:ℝ)/exp L) : ℂ) *
          (∑ m ∈ (2*u+1).divisors, F u m)) -
        (∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L^K}, candidateFiniteMellinIntegrand c L q r jStar E B S F ξ)‖ ≤
          exp L * L^(-D) := by
  obtain ⟨C, hC, hmass⟩ := exists_candidate_finite_test_absolute_bound hc hr hq0 hq1 R hR A
  let precision := C+max D 0+1
  have hprecision : 0 ≤ precision := by dsimp [precision]; positivity
  obtain ⟨K, hK, hcut⟩ := typeII_window_mellin_power_cutoff hB hprecision
  refine ⟨K, hK, ?_⟩
  filter_upwards [hmass, hcut, eventually_candidate_box_norm_bound hc r,
    eventually_ge_atTop (2 : ℝ)] with L hmassL hcutL hnorm hL
  intro jStar E S F hS hF
  have hL0 : 0 < L := by linarith
  have hfinite := finite_window_mellin_error_le L B (S)
    (candidateBoxRangeCoefficient c L q r jStar E L)
    (fun u => ∑ m ∈ (2*u+1).divisors, F u m)
    (fun u => (typeIIWindowSmooth (L^(-B)) ((u:ℝ)/exp L) : ℂ))
    (fun u hu => (hS u hu).1)
    {ξ : ℝ | ‖ξ‖ ≤ L^K} (L^(-precision)) (by
      intro u hu
      have hup : (0 : ℝ) < u := by exact_mod_cast (hS u hu).1
      simpa only [mul_one, Complex.ofReal_natCast, Complex.ofReal_one, Complex.one_cpow,
        candidateWindowMellinKernel] using
        hcutL (u:ℝ) 1 (exp L) hup (by norm_num) (exp_pos L))
  change ‖(∑ u ∈ S, _ ) -
    (∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L^K}, candidateFiniteMellinIntegrand c L q r jStar E B S F ξ)‖ ≤ _ at hfinite
  have hweights : (∑ u ∈ S,
      ‖candidateBoxRangeCoefficient c L q r jStar E L u‖ * ‖∑ m ∈ (2*u+1).divisors, F u m‖) ≤
      2*(exp L * L^C) := by
    calc
      _ ≤ ∑ u ∈ S,
          2*(candidateCoefficient c L q r jStar u * ∑ m ∈ (2*u+1).divisors, ‖F u m‖) := by
        apply sum_le_sum
        intro u hu
        have hh := mul_le_mul (hnorm q hq0 jStar E u) (norm_sum_le (2*u+1).divisors (fun m => F u m))
          (norm_nonneg (∑ m ∈ (2*u+1).divisors, F u m)) (mul_nonneg (by norm_num) (candidate_coefficient_nonneg c L hq0 r jStar u))
        simpa only [mul_assoc] using hh
      _ = 2*(∑ u ∈ S,
          candidateCoefficient c L q r jStar u * ∑ m ∈ (2*u+1).divisors, ‖F u m‖) :=
        (mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmassL jStar S F hS hF) (by norm_num)
  apply hfinite.trans
  calc
    _ ≤ L^(-precision)*(2*(exp L*L^C)) :=
      mul_le_mul_of_nonneg_left hweights (rpow_nonneg hL0.le _)
    _ ≤ L^(-precision)*(L*(exp L*L^C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (by positivity)
    _ = exp L*(L^(-precision)*(L^(1:ℝ)*L^C)) := by rw [rpow_one]; ring
    _ = exp L*L^(-max D 0) := by
      rw [← rpow_add hL0, ← rpow_add hL0]
      congr 2
      dsimp [precision]
      ring
    _ ≤ exp L*L^(-D) := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (le_max_left _ _))) (exp_pos _).le
end Bounty
end
section
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P Z : Fin N → Type*} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (j : J)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (htag : steps.get u = some (.inl j))
    (s : ProductBoundedOrderedState P Z M B) (sk : CoupledGhostSkeleton M B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonGhostSampleEmbedding :
    CoupledGhostSampleIndex M B s sk ↪ Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) :=
  (fullMixedGhostOwnerSampleEmbedding S B j steps u htag s sk).trans
    (fullMixedCommonOldIndexEmbedding S B steps)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonGhostSampleOrder :
    Fin (Fintype.card (CoupledGhostSampleIndex M B s sk)) ≃ CoupledGhostSampleIndex M B s sk :=
  finiteEmbeddedOrder (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_sample_strictMono :
    StrictMono (fun i => fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk
      (fullMixedCommonGhostSampleOrder S B j steps u htag s sk i)) :=
  finite_embedded_order_strictMono _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_sample_owner (i : CoupledGhostSampleIndex M B s sk) :
    fullMixedCommonIndexStage M B steps (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk i) = u.succ := by
  change fullMixedCommonIndexStage M B steps (fullMixedCommonOldIndexEmbedding S B steps
    (fullMixedGhostOwnerSampleEmbedding S B j steps u htag s sk i)) = _
  rw [full_mixed_common_old_index_stage, full_mixed_ghost_owner_sample_owner]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_sample_group (i : CoupledGhostSampleIndex M B s sk) :
    fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps
      (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk i)) = i.1 := by
  change fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps
    (fullMixedCommonOldIndexEmbedding S B steps (fullMixedGhostOwnerSampleEmbedding S B j steps u htag s sk i))) = _
  rw [full_mixed_common_old_index_group, full_mixed_ghost_owner_sample_group]
end Ghost
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (k : K)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (htag : steps.get u = some (.inr k))
    (A : SharedActiveLabels P (S k) → Type*) (Δ D : ∀ c, A c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n (S k) B A Δ D s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonEdgeSampleEmbedding :
    FullActiveEdgeSampleIndex n (S k) B A Δ D s sk ↪ Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) :=
  (fullMixedEdgeOwnerSampleEmbedding n S B k steps u htag A Δ D s sk).trans
    (fullMixedCommonOldIndexEmbedding S B steps)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonEdgeSampleOrder :
    Fin (Fintype.card (FullActiveEdgeSampleIndex n (S k) B A Δ D s sk)) ≃
      FullActiveEdgeSampleIndex n (S k) B A Δ D s sk :=
  finiteEmbeddedOrder (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag A Δ D s sk)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_sample_strictMono :
    StrictMono (fun i => fullMixedCommonEdgeSampleEmbedding n S B k steps u htag A Δ D s sk
      (fullMixedCommonEdgeSampleOrder n S B k steps u htag A Δ D s sk i)) :=
  finite_embedded_order_strictMono _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_sample_owner (i : FullActiveEdgeSampleIndex n (S k) B A Δ D s sk) :
    fullMixedCommonIndexStage M B steps (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag A Δ D s sk i) = u.succ := by
  change fullMixedCommonIndexStage M B steps (fullMixedCommonOldIndexEmbedding S B steps
    (fullMixedEdgeOwnerSampleEmbedding n S B k steps u htag A Δ D s sk i)) = _
  rw [full_mixed_common_old_index_stage, full_mixed_edge_owner_sample_owner]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_sample_group (i : FullActiveEdgeSampleIndex n (S k) B A Δ D s sk) :
    fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps
      (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag A Δ D s sk i)) = i.1 := by
  change fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps
    (fullMixedCommonOldIndexEmbedding S B steps (fullMixedEdgeOwnerSampleEmbedding n S B k steps u htag A Δ D s sk i))) = _
  rw [full_mixed_common_old_index_group, full_mixed_edge_owner_sample_group]
end Edge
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
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Rows
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRetainedCutoffWeight (c L q : ℝ) (S : Finset ℕ) (h : ℕ) : ℝ :=
  if primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h ∈ S then
    markedDivisorWeight (candidatePIndices c L) (candidatePBand (c*L)) q
      (fun j => ∑ p ∈ candidatePBand (c*L) j, 1/(p : ℝ)) (fun _ => 1) (h : ℤ)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRetainedCutoffCoefficient (c L q : ℝ) (r jStar : ℕ)
    (S : Finset ℕ) (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (h : ℕ) : ℂ :=
  if primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h ∈ S then
    candidateRetainedComplexCoefficient c L q r jStar take twist h
  else 0
section
variable
  (c L q : ℝ)
  (r jStar : ℕ)
  (S : Finset ℕ)
  (take : Fin ((candidateQIndices c L).card*r) → Bool)
  (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ)
include c L q r jStar S take twist
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_cutoff_coefficient_eq_weight  (h : ℕ) :
    candidateRetainedCutoffCoefficient c L q r jStar S take twist h =
      (candidateRetainedCutoffWeight c L q S h : ℂ) *
        candidateRemainingComplexCoefficient c L r jStar take twist
          (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) h) := by
  unfold candidateRetainedCutoffCoefficient candidateRetainedCutoffWeight
    candidateRetainedComplexCoefficient
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_cutoff_coefficient_eq_zero_of_not_mem
     {h : ℕ}
    (hh : h ∉ candidateRetainedAllocationSupport c L r jStar S take) :
    candidateRetainedCutoffCoefficient c L q r jStar S take twist h = 0 := by
  classical
  let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
  by_cases hp : primePoolPart P h ∈ S
  · have hn : primePoolFreePart P h ∉ orderedSlotProductSupport
        (fun slot : CandidateRemainingSlot c L r take => candidateQSlotChoices c L r jStar slot.val) := by
      intro hn
      apply hh
      exact mem_image.mpr ⟨(primePoolPart P h, primePoolFreePart P h),
        mem_product.mpr ⟨hp, hn⟩, primePoolPart_mul_primePoolFreePart P h⟩
    have hzero : candidateRemainingComplexCoefficient c L r jStar take twist
        (primePoolFreePart P h) = 0 := by
      unfold candidateRemainingComplexCoefficient
      rw [ordered_slot_complex_weight_support _ _ hn, zero_div]
    rw [candidateRetainedCutoffCoefficient, if_pos hp, candidateRetainedComplexCoefficient,
      hzero, mul_zero]
  · exact if_neg hp
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_retained_cutoff_support {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p ∈ Nat.factoredNumbers
        ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) →
      ∀ (take : Fin ((candidateQIndices c L).card*r) → Bool)
        (twist : (candidateQIndices c L) × Fin r → ℕ → ℂ) (h : ℕ),
      candidateRetainedCutoffCoefficient c L q r jStar S take twist h =
        if h ∈ candidateRetainedAllocationSupport c L r jStar S take then
          candidateRetainedComplexCoefficient c L q r jStar take twist h else 0 := by
  classical
  filter_upwards [eventually_candidate_remaining_support_free hc] with L hfree
  intro q r jStar S hS take twist h
  by_cases hh : h ∈ candidateRetainedAllocationSupport c L r jStar S take
  · rw [if_pos hh]
    obtain ⟨⟨p,n⟩, hpn, rfl⟩ := mem_image.mp hh
    obtain ⟨hp, hn⟩ := mem_product.mp hpn
    obtain ⟨hn0, hnfree⟩ := hfree r jStar take n hn
    unfold candidateRetainedCutoffCoefficient
    rw [primePoolPart_mul_of_free (hS p hp) hn0 hnfree, if_pos hp]
  · rw [if_neg hh]
    exact candidate_retained_cutoff_coefficient_eq_zero_of_not_mem c L q r jStar S take twist hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_retained_cutoff_weight_mul_free_left (c L q : ℝ) (S : Finset ℕ)
    {m h : ℕ} (hm : m ≠ 0) (hh : h ≠ 0)
    (hfree : Disjoint m.primeFactors
      ((candidatePIndices c L).biUnion (candidatePBand (c*L)))) :
    candidateRetainedCutoffWeight c L q S (m*h) = candidateRetainedCutoffWeight c L q S h := by
  unfold candidateRetainedCutoffWeight
  rw [prime_pool_part_mul_free_left hm hh hfree]
  split_ifs
  · simpa only [Nat.mul_comm] using candidate_marked_weight_mul_of_free c L q hm hfree h
  · rfl
end Bounty
end
section
open Filter Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_exceptional_residual_energy
    {a beta c A B d C : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hB : 1 ≤ B) (hd : 0 < d) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R U : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ B) → Y ^ (3 / 5 : ℝ) ≤ U →
      ∀ (lo hi : ℕ) (w : ℕ → ℂ), U ≤ (lo : ℝ) → (hi : ℝ) ≤ 2 * U →
      (∑ n ∈ Finset.Icc lo hi, ‖w n‖ ^ 2) ≤ L ^ C / U →
      (∫ t in primeExceptionalTimes s coeff (L ^ (-A)) R,
        ‖∑ n ∈ Finset.Icc lo hi, w n *
          Complex.exp ((Real.log (n : ℝ) * t : ℝ) * Complex.I)‖ ^ 2) ≤ L ^ (C + 2) := by
  filter_upwards [eventually_prime_exceptional_sparse_absorption ha ha1 hbeta hc hA hB hd,
    eventually_sparse_logarithmic_prefactor_le_square hc,
    eventually_constant_le_rpow_of_log_lower hd zero_lt_one (by norm_num : (0 : ℝ) < 2),
    eventually_gt_atTop (0 : ℝ)] with L habs hbudget htwo hL
  intro s hs coeff Y P R U hY hlo hhi hPlo hPhi hR hRY hband hcoeff hU
    lo hi w hlow hhigh henergy
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hY2 : 2 ≤ Y := by simpa only [Real.rpow_one] using htwo Y hY0 hlo
  have hU1 : 1 ≤ U := (Real.one_le_rpow hY (by norm_num : (0 : ℝ) ≤ 3 / 5)).trans hU
  have hcard := habs s hs coeff Y P R U hY hlo hhi hPlo hPhi hR hRY hband hcoeff hU
  have hraw := prime_exceptional_integral_logarithmic_bound s coeff (L ^ (-A)) R
    lo hi (2 * ⌈R⌉₊ + 2) w hU1 hlow hhigh (by push_cast; rfl) hcard henergy
  have hpref := hbudget Y (2 * ⌈R⌉₊ + 2) hY0 (by omega)
    (prime_exceptional_time_span_le hR hRY hY2) hhi
  calc
    _ ≤ (72 * Real.pi * (1 + 2 * (1 + Real.log (2 * ⌈R⌉₊ + 2 : ℕ))) + 1) * L ^ C := hraw
    _ ≤ L ^ (2 : ℕ) * L ^ C := mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg hL.le C)
    _ = L ^ (C + 2) := by rw [← Real.rpow_two, ← Real.rpow_add hL]; congr 1; ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_divisor_character_logarithmic_bound (τ : ℝ) (hτ : 0 < τ) :
    ∃ δ D N0 : ℝ, 0 < δ ∧ 0 < D ∧ 1 ≤ N0 ∧
      ∀ (Y x u : ℝ) (a b d q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      0 < d → Y ≤ (a : ℝ)+1 → (b : ℝ) ≤ 2*Y →
      N0 ≤ Y/((d : ℝ)*(q : ℝ)) →
      1 ≤ x → x^(τ/2) ≤ Y/((d : ℝ)*(q : ℝ)) → u ≠ 0 → |u| ≤ x^2 →
      ‖∑ n ∈ (Ioc a b).filter (fun n => d ∣ n),
        χ (n : ZMod q)*Complex.exp (((u*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*(Y/(d : ℝ))*(1/|u|+(Y/((d : ℝ)*(q : ℝ)))^(-δ)) := by
  obtain ⟨δ,D,N0,hδ,hD,hN0,hres⟩ := exists_divisor_residue_logarithmic_bound τ hτ
  refine ⟨δ,D,N0,hδ,hD,hN0,?_⟩
  intro Y x u a b d q hqInst χ hd hYa hbY hN hx hxN hu hux
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hqR : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let E : ℝ := D*(Y/((d : ℝ)*(q : ℝ)))*(1/|u|+(Y/((d : ℝ)*(q : ℝ)))^(-δ))
  have hNr : 0 < Y/((d : ℝ)*(q : ℝ)) := lt_of_lt_of_le (by linarith) hN
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let F : ℕ → ℂ := fun m => Complex.exp (((u*Real.log ((m : ℝ)*(d : ℝ)) : ℝ) : ℂ)*Complex.I)
  have hc : ‖∑ m ∈ Ioc (a/d) (b/d), χ (m : ZMod q)*F m‖ ≤ (q : ℝ)*E := by
    apply character_sum_le_residue_phase_bounds _ χ F hE
    intro r hr
    exact hres Y x u a b d q r hd hYa hbY hN hx hxN hu hux
  rw [sum_interval_multiples a b d hd]
  have he : (∑ m ∈ Ioc (a/d) (b/d),
      χ ((m*d : ℕ) : ZMod q)*Complex.exp (((u*Real.log ((m*d : ℕ) : ℝ) : ℝ) : ℂ)*Complex.I)) =
      χ (d : ZMod q)*(∑ m ∈ Ioc (a/d) (b/d), χ (m : ZMod q)*F m) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m hm
    simp only [Nat.cast_mul,map_mul,F]
    ring
  rw [he,norm_mul]
  calc
    _ ≤ 1*‖∑ m ∈ Ioc (a/d) (b/d), χ (m : ZMod q)*F m‖ :=
      mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
    _ ≤ (q : ℝ)*E := by simpa only [one_mul] using hc
    _ = _ := by
      dsimp [E]
      field_simp
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_stripped_pair_sum_eq_marked_averages {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (V : G → ℝ) (q : ℝ) (w z : ℤ)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) →
      PhysicalAuxLabels P (fun g => univ \ C g) → ℂ) :
    (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
        ((physicalUnsharedVertex C L q w : ℂ) * (physicalUnsharedVertex C R q z : ℂ) *
          b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R)
            (physicalSharedAux C L)) else 0) =
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) w : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) z : ℂ) *
      groupMarkedAverage P (fun g => ell + (C g).card) w (fun u =>
        groupMarkedAverage P (fun g => ell + (C g).card) z (fun v =>
          ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
            if physicalRawCutGood C u v s then
              (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * b u v s else 0)) := by
  simp only [physical_unshared_vertex_eq_group_weight]
  rw [physical_normalized_cut_sum_eq_raw_draws P C V
    (fun u v s => (groupMarkedVertexWeight P q (fun g => ell + (C g).card) w u : ℂ) *
      (groupMarkedVertexWeight P q (fun g => ell + (C g).card) z v : ℂ) * b u v s)]
  rw [← completion_marked_pair_sum_eq_average]
  simp only [mul_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro s _
  by_cases hs : physicalRawCutGood C u v s
  · simp only [if_pos hs, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  · simp only [if_neg hs, mul_zero]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalUnsharedPrimeCoefficient
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigAuxCut A B g).card))
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) : ℂ :=
  primeProductIdealKernel (fun i : A => P i.val.1) (fun i => V i.val.1)
      Q h keptA (repeatedBigAuxSplitEquiv P A B hU hAB aux).1
      (physicalPrimeUnsharedRestriction A B A subset_union_left v) *
    primeProductIdealKernel (fun i : B => P i.val.1) (fun i => V i.val.1)
      Q h keptB (repeatedBigAuxSplitEquiv P A B hU hAB aux).2
      (physicalPrimeUnsharedRestriction A B B subset_union_right u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_coefficient_factors_unshared
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ)
    (A B : Finset (RepeatedBigFlatIndex G J ell))
    (hU : ∀ g (j : Fin ell), (⟨g, Sum.inr j⟩ : RepeatedBigFlatIndex G J ell) ∉ A ∪ B)
    (hAB : Disjoint A B) (Q : ℕ) (h : ℝ) (keptA keptB : Finset ℤ)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigAuxCut A B)) :
    repeatedBigPrimeCoefficient P V A B hU hAB Q h keptA keptB
      (fun g s => L g s) (fun g s => R g s) aux =
      physicalUnsharedPrimeCoefficient P V A B hU hAB Q h keptA keptB
        (physicalGroupUnsharedEmbedding (repeatedBigAuxCut A B) L)
        (physicalGroupUnsharedEmbedding (repeatedBigAuxCut A B) R) aux := by
  unfold physicalUnsharedPrimeCoefficient
  rw [physical_prime_unshared_restriction_embedding, physical_prime_unshared_restriction_embedding]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalUnsharedPrimePatternKernel
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ) :
    ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card) →
      GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card) →
      PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i) → ℂ
  | .inl _ => fun _ _ _ => 1
  | .inr ab =>
      let hv := repeated_big_prime_pattern_pair_valid probes r t hrt ab
      physicalUnsharedPrimeCoefficient P V ab.1.val ab.2.val
        (repeated_big_active_pair_avoids_tail hv.1 hv.2.1) hv.2.2
        Q h (kept ab.1.val) (kept ab.2.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pattern_kernel_factors_unshared
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h : ℝ)
    (kept : Finset (RepeatedBigFlatIndex G J ell) → Finset ℤ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
      (fun g s => L g s) (fun g s => R g s) aux =
      physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) L)
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) R) aux := by
  cases i with
  | inl u => rfl
  | inr ab =>
    exact physical_prime_coefficient_factors_unshared P V ab.1.val ab.2.val
      _ _ Q h (kept ab.1.val) (kept ab.2.val) L R aux
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_average_restrict {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ)
    (S : Finset G)
    (b : GroupMarkedLists (fun g : S => P g.val) (fun g : S => t g.val) → ℂ) :
    (markedDivisorWeight univ P q V t n : ℂ) *
      groupMarkedAverage P t n (fun L => b (fun g : S => L g.val)) =
    (markedDivisorWeight univ P q V t n : ℂ) *
      groupMarkedAverage (fun g : S => P g.val) (fun g : S => t g.val) n b := by
  rw [← weighted_group_marked_sum_eq_average, weighted_group_marked_sum_selected_average]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_group_marked_pair_restrict {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (w z : ℤ)
    (S : Finset G)
    (a b : GroupMarkedLists (fun g : S => P g.val) (fun g : S => t g.val) → ℂ) :
    let W := fun n => markedDivisorWeight univ P q V t n
    ((W w * W z : ℝ) : ℂ) * groupMarkedAverage P t w (fun u =>
      groupMarkedAverage P t z (fun v => a (fun g : S => u g.val) * b (fun g : S => v g.val))) =
      ((W w : ℂ) * groupMarkedAverage (fun g : S => P g.val) (fun g : S => t g.val) w a) *
      ((W z : ℂ) * groupMarkedAverage (fun g : S => P g.val) (fun g : S => t g.val) z b) := by
  dsimp only
  rw [group_marked_pair_average_separate]
  push_cast
  calc
    _ = ((markedDivisorWeight univ P q V t w : ℂ) *
        groupMarkedAverage P t w (fun u => a (fun g : S => u g.val))) *
      ((markedDivisorWeight univ P q V t z : ℂ) *
        groupMarkedAverage P t z (fun v => b (fun g : S => v g.val))) := by ring
    _ = _ := by rw [weighted_group_marked_average_restrict, weighted_group_marked_average_restrict]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_weighted_marked_source_conjugation {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ)
    (b : GroupMarkedLists P t → ℂ) (W : ℝ) (F : ℂ) :
    star ((W : ℂ) * groupMarkedAverage P t n (fun u => star (b u)) * F) =
      (W : ℂ) * groupMarkedAverage P t n b * star F := by
  rw [group_marked_average_star]
  simp [mul_comm, mul_assoc]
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
theorem rational_four_factor_full_gcd_kernel_expansion {r Q : ℕ}
    (hr : 0 < r) (hrQ : r ≤ Q) (u : ℤ)
    (M A P N : Finset ℕ)
    (hM : ∀ m ∈ M, m.Coprime r) (hA : ∀ a ∈ A, a.Coprime r)
    (hP : ∀ p ∈ P, p.Coprime r) :
    ∃ c : (d : ℕ) → AddChar (Additive (ZMod (r/d))ˣ) ℂ → ℂ,
      (∑ d ∈ r.divisors, ∑ ψ, ‖c d ψ‖) ≤ (r.divisors.card : ℝ)*Real.sqrt (Q : ℝ) ∧
      (r.divisors.card : ℝ)*Real.sqrt (Q : ℝ) ≤ (Q : ℝ)*Real.sqrt (Q : ℝ) ∧
      ∀ α δ β γ H : ℕ → ℂ,
      (∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P, ∑ n ∈ N,
        (α m*δ a*β p*γ n)*H (m*a*p*n)*
          Complex.exp (Complex.I*(2*Real.pi*((u : ℝ)/r*(m*a*p*n)) : ℝ))) =
        ∑ d ∈ r.divisors, ∑ ψ, c d ψ *
          ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P, ∑ n ∈ N,
            (α m*unitAddCharDirichlet ψ (m : ZMod (r/d)))*
            (δ a*unitAddCharDirichlet ψ (a : ZMod (r/d)))*
            (β p*unitAddCharDirichlet ψ (p : ZMod (r/d)))*
            (γ n*rationalResidualGcdMultiplier r d ψ n)*H (m*a*p*n) := by
  have hex (d : ℕ) : ∃ c : AddChar (Additive (ZMod (r/d))ˣ) ℂ → ℂ,
      (∑ ψ, ‖c ψ‖) ≤ Real.sqrt (Q : ℝ) ∧
      (d ∈ r.divisors →
        ∀ m a p n : ℕ, m.Coprime r → a.Coprime r → p.Coprime r → n.gcd r = d →
          (∑ ψ, c ψ*unitAddCharDirichlet ψ (m : ZMod (r/d))*
            unitAddCharDirichlet ψ (a : ZMod (r/d))*
            unitAddCharDirichlet ψ (p : ZMod (r/d))*
            unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d))) =
              Complex.exp (Complex.I*(2*Real.pi*((u : ℝ)/r*(m*a*p*n)) : ℝ))) := by
    by_cases hd : d ∈ r.divisors
    · obtain ⟨c, hc, he⟩ := rational_four_factor_gcd_slice_expansion hr hrQ
        (Nat.pos_of_mem_divisors hd) (Nat.dvd_of_mem_divisors hd) u
      exact ⟨c, hc, fun _ => he⟩
    · refine ⟨fun _ => 0, ?_, fun h => (hd h).elim⟩
      simp
  choose c hc using hex
  have hmass : (∑ d ∈ r.divisors, ∑ ψ, ‖c d ψ‖) ≤
      (r.divisors.card : ℝ)*Real.sqrt (Q : ℝ) := by
    calc
      _ ≤ ∑ _d ∈ r.divisors, Real.sqrt (Q : ℝ) := sum_le_sum (fun d _ => (hc d).1)
      _ = _ := by simp
  have hcard : (r.divisors.card : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast (Nat.card_divisors_le_self r).trans hrQ
  refine ⟨c, hmass, mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _), ?_⟩
  intro α δ β γ H
  calc
    _ = ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P, ∑ d ∈ r.divisors,
        ∑ n ∈ N.filter (fun n => n.gcd r = d),
          (α m*δ a*β p*γ n)*H (m*a*p*n)*
            Complex.exp (Complex.I*(2*Real.pi*((u : ℝ)/r*(m*a*p*n)) : ℝ)) := by
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro p _
      exact sum_eq_sum_residual_gcd_slices hr N _
    _ = ∑ d ∈ r.divisors, ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P,
        ∑ n ∈ N.filter (fun n => n.gcd r = d),
          (α m*δ a*β p*γ n)*H (m*a*p*n)*
            Complex.exp (Complex.I*(2*Real.pi*((u : ℝ)/r*(m*a*p*n)) : ℝ)) := by
      conv_lhs =>
        arg 2
        ext m
        arg 2
        ext a
        rw [sum_comm]
      conv_lhs =>
        arg 2
        ext m
        rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      calc
        _ = ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P,
            ∑ n ∈ N.filter (fun n => n.gcd r = d), ∑ ψ,
            c d ψ * (α m*unitAddCharDirichlet ψ (m : ZMod (r/d))) *
              (δ a*unitAddCharDirichlet ψ (a : ZMod (r/d))) *
              (β p*unitAddCharDirichlet ψ (p : ZMod (r/d))) *
              (γ n*unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d))) * H (m*a*p*n) := by
          apply sum_congr rfl
          intro m hm
          apply sum_congr rfl
          intro a ha
          apply sum_congr rfl
          intro p hp
          apply sum_congr rfl
          intro n hn
          rw [← (hc d).2 hd m a p n (hM m hm) (hA a ha) (hP p hp) (mem_filter.mp hn).2,
            mul_sum]
          apply sum_congr rfl
          intro ψ _
          ring
        _ = ∑ ψ, ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P,
            ∑ n ∈ N.filter (fun n => n.gcd r = d),
            c d ψ * (α m*unitAddCharDirichlet ψ (m : ZMod (r/d))) *
              (δ a*unitAddCharDirichlet ψ (a : ZMod (r/d))) *
              (β p*unitAddCharDirichlet ψ (p : ZMod (r/d))) *
              (γ n*unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d))) * H (m*a*p*n) := by
          conv_lhs =>
            arg 2
            ext m
            arg 2
            ext a
            arg 2
            ext p
            rw [sum_comm]
          conv_lhs =>
            arg 2
            ext m
            arg 2
            ext a
            rw [sum_comm]
          conv_lhs =>
            arg 2
            ext m
            rw [sum_comm]
          rw [sum_comm]
        _ = ∑ ψ, c d ψ *
            ∑ m ∈ M, ∑ a ∈ A, ∑ p ∈ P,
            ∑ n ∈ N.filter (fun n => n.gcd r = d),
              (α m*unitAddCharDirichlet ψ (m : ZMod (r/d))) *
              (δ a*unitAddCharDirichlet ψ (a : ZMod (r/d))) *
              (β p*unitAddCharDirichlet ψ (p : ZMod (r/d))) *
              (γ n*unitAddCharDirichlet ψ ((n/d : ℕ) : ZMod (r/d))) * H (m*a*p*n) := by
          simp only [mul_assoc, mul_sum]
        _ = _ := by
          apply sum_congr rfl
          intro ψ _
          congr 1
          apply sum_congr rfl
          intro m _
          apply sum_congr rfl
          intro a _
          apply sum_congr rfl
          intro p _
          simpa only [mul_assoc] using rational_residual_gcd_filtered_sum r d ψ N
            (fun n => (α m*unitAddCharDirichlet ψ (m : ZMod (r/d))) *
              (δ a*unitAddCharDirichlet ψ (a : ZMod (r/d))) *
              (β p*unitAddCharDirichlet ψ (p : ZMod (r/d))) * γ n)
            (fun n => H (m*a*p*n))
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
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineTag (n i : ℕ) : Option (Fin (n + 1) ⊕ Fin n) :=
  if hi : i < 4 * n + 1 then
    if h0 : i % 4 = 0 then some (.inl ⟨i / 4, by omega⟩)
    else if h2 : i % 4 = 2 then some (.inr ⟨i / 4, by omega⟩)
    else none
  else none
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineTest (i : ℕ)
    (o : PhysicalMarkObservation P ell C) (t : PhysicalBoundedMarkState P J ell B) : Prop :=
  if hi : i < 4 * n + 1 then
    if h0 : i % 4 = 0 then
      let j : Fin (n + 1) := ⟨i / 4, by omega⟩
      o = .inr none ∧ t.1 = L j
    else
      let j : Fin n := ⟨i / 4, by omega⟩
      if i % 4 = 1 then o = .inl (σ j)
      else if i % 4 = 2 then
        o = .inr (some ⟨j, aux j⟩) ∧ t.1 = physicalPermuteLabels (τ j) (L j.succ)
      else o = .inl (physicalInversePermutations (τ j))
  else False
variable (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedFineRow (i : ℕ)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    PhysicalBoundedMarkState P J ell B → ℂ :=
  physicalObservedMarkRow C k ω β retention ρ V hV (physicalSelectedFineTag n i)
    (fun o t => if physicalSelectedFineTest C aux L σ τ i o t then F t else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_row_visit (j : Fin (n + 1))
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val) F =
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inl j))
        (fun o t => if o = .inr none ∧ t.1 = L j then F t else 0) := by
  have hj := j.isLt
  have hi : 4 * j.val < 4 * n + 1 := by omega
  have h0 : (4 * j.val) % 4 = 0 := by omega
  have hd : (4 * j.val) / 4 = j.val := by omega
  have he (h : (4 * j.val) / 4 < n + 1) : (⟨(4 * j.val) / 4, h⟩ : Fin (n + 1)) = j := Fin.ext hd
  simp only [physicalSelectedFineRow, physicalSelectedFineTag, physicalSelectedFineTest,
    dif_pos hi, dif_pos h0, he]
  congr 1
  funext o t
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_row_source_permutation (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 1) F =
      physicalObservedMarkRow C k ω β retention ρ V hV none
        (fun o t => if o = .inl (σ j) then F t else 0) := by
  have hj := j.isLt
  have hi : 4 * j.val + 1 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 1) % 4 = 0 := by omega
  have h1 : (4 * j.val + 1) % 4 = 1 := by omega
  have h2 : ¬ (4 * j.val + 1) % 4 = 2 := by omega
  have hd : (4 * j.val + 1) / 4 = j.val := by omega
  have he (h : (4 * j.val + 1) / 4 < n) : (⟨(4 * j.val + 1) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineRow, physicalSelectedFineTag, physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, dif_neg h2, if_pos h1, he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_row_edge (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 2) F =
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j))
        (fun o t => if o = .inr (some ⟨j, aux j⟩) ∧
          t.1 = physicalPermuteLabels (τ j) (L j.succ) then F t else 0) := by
  have hj := j.isLt
  have hi : 4 * j.val + 2 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 2) % 4 = 0 := by omega
  have h1 : ¬ (4 * j.val + 2) % 4 = 1 := by omega
  have h2 : (4 * j.val + 2) % 4 = 2 := by omega
  have hd : (4 * j.val + 2) / 4 = j.val := by omega
  have he (h : (4 * j.val + 2) / 4 < n) : (⟨(4 * j.val + 2) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineRow, physicalSelectedFineTag, physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, dif_pos h2, if_neg h1, if_pos h2, he]
  congr 1
  funext o t
  have haux (h : (4 * j.val + 2) / 4 < n) :
      (⟨⟨(4 * j.val + 2) / 4, h⟩, aux ⟨(4 * j.val + 2) / 4, h⟩⟩ :
        Σ j : Fin n, PhysicalAuxLabels P (C j)) = ⟨j, aux j⟩ :=
    congrArg (fun j : Fin n => (⟨j, aux j⟩ : Σ j : Fin n, PhysicalAuxLabels P (C j))) (he h)
  simp only [haux]
  split_ifs <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_row_target_permutation (j : Fin n)
    (F : PhysicalBoundedMarkState P J ell B → ℂ) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention (4 * j.val + 3) F =
      physicalObservedMarkRow C k ω β retention ρ V hV none
        (fun o t => if o = .inl (physicalInversePermutations (τ j)) then F t else 0) := by
  have hj := j.isLt
  have hi : 4 * j.val + 3 < 4 * n + 1 := by omega
  have h0 : ¬ (4 * j.val + 3) % 4 = 0 := by omega
  have h1 : ¬ (4 * j.val + 3) % 4 = 1 := by omega
  have h2 : ¬ (4 * j.val + 3) % 4 = 2 := by omega
  have hd : (4 * j.val + 3) / 4 = j.val := by omega
  have he (h : (4 * j.val + 3) / 4 < n) : (⟨(4 * j.val + 3) / 4, h⟩ : Fin n) = j := Fin.ext hd
  simp only [physicalSelectedFineRow, physicalSelectedFineTag, physicalSelectedFineTest,
    dif_pos hi, dif_neg h0, dif_neg h2, if_neg h1, if_neg h2, he]
end Fine
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairShiftedPrimeSet (P : Finset ℕ) (v : ℕ × ℕ) : Finset ℕ :=
  P.filter (fun p => (v.1*v.2) % p = 1 % p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_shifted_prime_set_eq_divisors (P : Finset ℕ) (v : ℕ × ℕ)
    (hv : 1 ≤ v.1*v.2) :
    pairShiftedPrimeSet P v = P.filter (fun p => p ∣ v.1*v.2-1) := by
  apply filter_congr
  intro p _
  rw [eq_comm]
  exact Nat.modEq_iff_dvd' hv
end Bounty
end
section
open Finset
namespace Bounty
section Product
variable {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ : Fin n → PhysicalPermutations (Fin N) J ell)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_coarse_scalar_product :
    (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) =
      ∏ j : Fin n, (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (physicalSharedMarkLabels (C j) (physicalPermuteLabels (σ j) (L j.castSucc)))
          (aux j) : ℂ) := by
  rw [alternating_even_one_product _ n (fun j hj =>
    physical_selected_coarse_scalar_even C aux L σ ω ⟨j, by omega⟩)]
  rw [← Fin.prod_univ_eq_prod_range]
  apply prod_congr rfl
  intro j hj
  exact physical_selected_coarse_scalar_odd C aux L σ ω j
end Product
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_cut_subset {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) (g : G) :
    repeatedBigPrimePatternCut probes r t i g ⊆ probes g := by
  cases i with
  | inl u => exact empty_subset _
  | inr ab =>
      intro j hj
      have hm := (mem_repeatedBigAuxCut ab.1.val ab.2.val g j).mp hj
      rcases mem_union.mp hm with ha | hb
      · have hs := ((clean_mem_nonempty_subsets _ _).mp ab.1.property).2 ha
        have hp := (mem_sigma.mp hs).2
        simpa [repeatedBigPrimeProbeSlots] using hp
      · have hs := ((clean_mem_nonempty_subsets _ _).mp ab.2.property).2 hb
        have hp := (mem_sigma.mp hs).2
        simpa [repeatedBigPrimeProbeSlots] using hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_cut_card_le {G : Type*} [DecidableEq G]
    {J ell m : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    (hp : ∀ g, (probes g).card ≤ m)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) (g : G) :
    (repeatedBigPrimePatternCut probes r t i g).card ≤ m :=
  (card_le_card (repeated_big_prime_pattern_cut_subset probes r t i g)).trans (hp g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_probe_sigma_card_le {G : Type*} [DecidableEq G]
    {J ell m : ℕ} (probes : G → Finset (Fin J)) (r : Finset G)
    (hp : ∀ g, (probes g).card ≤ m) :
    (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card ≤ m * r.card := by
  rw [card_sigma]
  calc
    _ ≤ ∑ _g ∈ r, m := by
      apply sum_le_sum
      intro g hg
      simpa only [repeatedBigPrimeProbeSlots, card_map] using hp g
    _ = _ := by simp [Nat.mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_pair_card {G : Type*} [DecidableEq G]
    {J ell : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G) :
    Fintype.card (RepeatedBigPrimePatternPair (ell := ell) probes r t) =
      (2 ^ (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card - 1) *
        (2 ^ (t.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card - 1) := by
  unfold RepeatedBigPrimePatternPair
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]
  simp [cleanNonemptySubsets]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_pair_card_le {G : Type*} [DecidableEq G]
    {J ell m : ℕ} (probes : G → Finset (Fin J)) (r t : Finset G)
    (hp : ∀ g, (probes g).card ≤ m) :
    Fintype.card (RepeatedBigPrimePatternPair (ell := ell) probes r t) ≤
      2 ^ (m * (r.card + t.card)) := by
  rw [repeated_big_prime_pattern_pair_card]
  calc
    _ ≤ 2 ^ (r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card *
        2 ^ (t.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card :=
      Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = 2 ^ ((r.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card +
        (t.sigma (repeatedBigPrimeProbeSlots (ell := ell) probes)).card) := (pow_add _ _ _).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide : 1 ≤ 2)
      have hr := repeated_big_prime_probe_sigma_card_le (ell := ell) probes r hp
      have ht := repeated_big_prime_probe_sigma_card_le (ell := ell) probes t hp
      nlinarith
end Bounty
end
end
