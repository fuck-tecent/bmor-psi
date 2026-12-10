import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.BandTransform
import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.LineSlices

namespace RivatSargos2001

open Finset

/-- Remove a nonnegative weight that is monotone in the level variable.
    The bound for every upper level cut is uniform in its endpoint. -/
theorem weighted_level_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) (z : ι → ℂ) (w : ι → ℝ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ B)
    (hm : ∀ i ∈ s, ∀ j ∈ s, u i ≤ u j → w i ≤ w j)
    (hz : ∀ i ∈ s, ‖∑ j ∈ s.filter (fun j => u i ≤ u j), z j‖ ≤ C) :
    ‖∑ i ∈ s, (w i : ℂ)*z i‖ ≤ B*C := by
  classical
  induction s using Finset.strongInductionOn generalizing w B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa only [sum_empty, norm_zero] using mul_nonneg hB hC
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image u hs
    let t := s.filter (fun j => u i < u j)
    have hts : t ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun eq => by
      have hit : i ∈ t := eq.symm ▸ hi
      exact (lt_irrefl _ (mem_filter.mp hit).2)⟩
    have hmem (j : ι) (hj : j ∈ t) := (mem_filter.mp hj).1
    have hcut : s.filter (fun j => u i ≤ u j) = s :=
      filter_true_of_mem (fun j hj => hmin j hj)
    have hall : ‖∑ j ∈ s, z j‖ ≤ C := hcut ▸ hz i hi
    have hdiff : ‖∑ j ∈ t, ((w j - w i : ℝ) : ℂ)*z j‖ ≤ (B-w i)*C := by
      apply ih t hts (fun j => w j-w i) (sub_nonneg.mpr (hw i hi).2)
      · intro j hj
        exact ⟨sub_nonneg.mpr (hm i hi j (hmem j hj) (hmin j (hmem j hj))),
          sub_le_sub_right (hw j (hmem j hj)).2 _⟩
      · intro j hj k hk hjk
        exact sub_le_sub_right (hm j (hmem j hj) k (hmem k hk) hjk) _
      · intro j hj
        have he : t.filter (fun k => u j ≤ u k) = s.filter (fun k => u j ≤ u k) := by
          ext k
          simp only [t, mem_filter]
          constructor
          · rintro ⟨⟨hk,_⟩,hjk⟩; exact ⟨hk,hjk⟩
          · rintro ⟨hk,hjk⟩; exact ⟨⟨hk,(mem_filter.mp hj).2.trans_le hjk⟩,hjk⟩
        rw [he]
        exact hz j (hmem j hj)
    have hsum : (∑ j ∈ s, (w j : ℂ)*z j) =
        (w i : ℂ)*(∑ j ∈ s, z j) + ∑ j ∈ t, ((w j-w i : ℝ) : ℂ)*z j := by
      rw [mul_sum, show (∑ j ∈ t, ((w j-w i : ℝ) : ℂ)*z j) =
        ∑ j ∈ s, (if u i < u j then ((w j-w i : ℝ) : ℂ)*z j else 0) by
          simp only [t, sum_filter], ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      split_ifs with hlt
      · push_cast; ring
      · have he := le_antisymm (hm j hj i hi (le_of_not_gt hlt)) (hm i hi j hj (hmin j hj))
        rw [he, add_zero]
    rw [hsum]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i hi).1]
    linarith only [mul_le_mul_of_nonneg_left hall (hw i hi).1, hdiff]

/-- Remove the tent factor and the stationary amplitude from Section 8 using
    the same upper level cuts of the positive frequency difference for both. -/
theorem remove_dual_row_weight {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u : ι → ℝ) (z : ι → ℂ) {U W a C : ℝ}
    (hU : 0 < U) (hW : 0 < W) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ W ∧ u i ≤ 2*U)
    (hz : ∀ i ∈ s, ‖∑ j ∈ s.filter (fun j => u i ≤ u j), z j‖ ≤ C) :
    ‖∑ i ∈ s, (((max 0 (1-|u i|/W))*(u i/U)^a : ℝ) : ℂ)*z i‖ ≤
      2*(2:ℝ)^a*C := by
  let p (i : ι) := (u i/U)^a
  let q (i : ι) := (u i/W)*p i
  have hp0 (i : ι) (hi : i ∈ s) : 0 ≤ p i := Real.rpow_nonneg (div_nonneg (hu i hi).1 hU.le) _
  have hpb (i : ι) (hi : i ∈ s) : p i ≤ 2^a :=
    Real.rpow_le_rpow (div_nonneg (hu i hi).1 hU.le) ((div_le_iff₀ hU).mpr (hu i hi).2.2) ha
  have hpm (i : ι) (hi : i ∈ s) (j : ι) (_ : j ∈ s) (hij : u i ≤ u j) : p i ≤ p j :=
    Real.rpow_le_rpow (div_nonneg (hu i hi).1 hU.le) (div_le_div_of_nonneg_right hij hU.le) ha
  have hw1 (i : ι) (hi : i ∈ s) : u i/W ≤ 1 := (div_le_one hW).mpr (hu i hi).2.1
  have hp := weighted_level_sum s u z p (by positivity : 0 ≤ (2:ℝ)^a) hC
    (fun i hi => ⟨hp0 i hi,hpb i hi⟩) hpm hz
  have hq := weighted_level_sum s u z q (by positivity : 0 ≤ (2:ℝ)^a) hC
    (fun i hi => ⟨mul_nonneg (div_nonneg (hu i hi).1 hW.le) (hp0 i hi),
      (mul_le_of_le_one_left (hp0 i hi) (hw1 i hi)).trans (hpb i hi)⟩)
    (fun i hi j hj hij => mul_le_mul (div_le_div_of_nonneg_right hij hW.le)
      (hpm i hi j hj hij) (hp0 i hi) (div_nonneg (hu j hj).1 hW.le)) hz
  have he : (∑ i ∈ s, (((max 0 (1-|u i|/W))*(u i/U)^a : ℝ) : ℂ)*z i) =
      (∑ i ∈ s, (p i : ℂ)*z i) - ∑ i ∈ s, (q i : ℂ)*z i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    rw [abs_of_nonneg (hu i hi).1,max_eq_right (sub_nonneg.mpr (hw1 i hi))]
    dsimp [p,q]
    push_cast
    ring
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith only [hp,hq])

end RivatSargos2001

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_norm eK_add)

noncomputable section

def bandPairs (B : Finset ℕ) (γ : ℝ) (h k : ℕ) (P : ℝ → Prop) [DecidablePred P] :=
  (B ×ˢ B).filter (fun p => P (frequencyGap γ ((h,k),p)))

def dualExponent (γ : ℝ) := 1/(2*(1-γ))

def modeFactor (γ : ℝ) (ν : ℤ) : ℝ :=
  (γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))) * (-(ν : ℝ))^((γ-2)/(2*(1-γ)))

def modePhase (γ u ξ : ℝ) (p : ℕ × ℕ) (ν : ℤ) : ℂ :=
  eK ((((p.1:ℝ)-p.2)*ξ) + ((1-γ)*γ^(γ/(1-γ))) * u^(1/(1-γ)) * (-(ν : ℝ))^(-γ/(1-γ)))

def modePairs (s : Finset (ℕ × ℕ)) (u : (ℕ × ℕ) → ℝ) (γ a b : ℝ) (ν : ℤ) :=
  s.filter (fun p => ν ∈ stationaryModes γ (u p) a b)

def dualModes (s : Finset (ℕ × ℕ)) (u : (ℕ × ℕ) → ℝ) (γ a b : ℝ) : Finset ℤ :=
  s.biUnion (fun p => stationaryModes γ (u p) a b)

/-- Exchange the stationary frequency with the two lattice coordinates, preserving
    the true frequency support, the tent and the additive twist. -/
theorem dualGapBlock_modes (B : Finset ℕ) (a b γ ξ W : ℝ) (h k : ℕ)
    (P : ℝ → Prop) [DecidablePred P] :
    let s := bandPairs B γ h k P
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    dualGapBlock B a b γ ξ W h k P =
      eK (-(1/8)) * ∑ ν ∈ dualModes s u γ a b, (modeFactor γ ν : ℂ) *
        ∑ p ∈ modePairs s u γ a b ν,
          (((max 0 (1-|u p|/W))*(u p)^dualExponent γ : ℝ) : ℂ) *
          modePhase γ (u p) ξ p ν := by
  classical
  intro s u
  let f (p : ℕ × ℕ) (ν : ℤ) := (modeFactor γ ν : ℂ) *
    ((((max 0 (1-|u p|/W))*(u p)^dualExponent γ : ℝ) : ℂ) * modePhase γ (u p) ξ p ν)
  have hp (p : ℕ × ℕ) : bandMultiplier (u p) ξ W p.1 p.2 * dualPowerSum γ (u p) a b =
      eK (-(1/8)) * ∑ ν ∈ stationaryModes γ (u p) a b, f p ν := by
    unfold dualPowerSum
    rw [← mul_assoc, mul_comm (bandMultiplier _ _ _ _ _) (eK _), mul_assoc]
    simp only [mul_sum]
    apply sum_congr rfl
    intro ν _
    dsimp only [f, bandMultiplier, modeFactor, modePhase, dualExponent]
    rw [eK_add]
    push_cast
    ring
  have hin (p : ℕ × ℕ) (hp' : p ∈ s) :
      stationaryModes γ (u p) a b ⊆ dualModes s u γ a b := by
    intro ν hν
    exact mem_biUnion.mpr ⟨p,hp',hν⟩
  calc
    _ = ∑ p ∈ s, bandMultiplier (u p) ξ W p.1 p.2 * dualPowerSum γ (u p) a b := by
      simp only [s,bandPairs,sum_filter,sum_product,dualGapBlock,u]
    _ = eK (-(1/8)) * ∑ p ∈ s, ∑ ν ∈ stationaryModes γ (u p) a b, f p ν := by
      rw [mul_sum]
      exact sum_congr rfl (fun p _ => hp p)
    _ = eK (-(1/8)) * ∑ p ∈ s, ∑ ν ∈ dualModes s u γ a b,
        if ν ∈ stationaryModes γ (u p) a b then f p ν else 0 := by
      congr 1
      apply sum_congr rfl
      intro p hp'
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hin p hp')]
    _ = _ := by
      rw [sum_comm]
      congr 1
      apply sum_congr rfl
      intro ν _
      rw [mul_sum, modePairs, sum_filter]

/-- Bound the true stationary block using unweighted upper cuts of its planar
    strip. The cost is independent of the number of different amplitude values. -/
theorem dualGapBlock_bound_of_modes (B : Finset ℕ) {a b γ ξ W U : ℝ} (h k : ℕ)
    (P : ℝ → Prop) [DecidablePred P] (hU : 0 < U) (hW : 0 < W) (hg : γ < 1)
    (hP : ∀ v, P v → 0 ≤ v ∧ v ≤ W ∧ v ≤ 2*U) (C : ℤ → ℝ) (hC : ∀ ν, 0 ≤ C ν) :
    let s := bandPairs B γ h k P
    let u (p : ℕ × ℕ) := frequencyGap γ ((h,k),p)
    let t (ν : ℤ) := modePairs s u γ a b ν
    (∀ ν ∈ dualModes s u γ a b, ∀ p ∈ t ν,
      ‖∑ r ∈ (t ν).filter (fun r => u p ≤ u r), modePhase γ (u r) ξ r ν‖ ≤ C ν) →
      ‖dualGapBlock B a b γ ξ W h k P‖ ≤
      ∑ ν ∈ dualModes s u γ a b, |modeFactor γ ν| * (U^dualExponent γ * (2*2^dualExponent γ*C ν)) := by
  classical
  intro s u t hcut
  have hsub : 0 < 1-γ := by linarith
  have hexp : 0 ≤ dualExponent γ := by unfold dualExponent; positivity
  rw [dualGapBlock_modes, norm_mul, eK_norm, one_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro ν hν
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hu (p : ℕ × ℕ) (hp : p ∈ t ν) := hP (u p) (mem_filter.mp (mem_filter.mp hp).1).2
  have hn := remove_dual_row_weight (t ν) u (fun p => modePhase γ (u p) ξ p ν)
    hU hW hexp (hC ν) hu (hcut ν hν)
  have he : (∑ p ∈ t ν, (((max 0 (1-|u p|/W))*(u p)^dualExponent γ : ℝ) : ℂ) *
      modePhase γ (u p) ξ p ν) =
      ((U^dualExponent γ : ℝ) : ℂ) * ∑ p ∈ t ν,
        (((max 0 (1-|u p|/W))*(u p/U)^dualExponent γ : ℝ) : ℂ) * modePhase γ (u p) ξ p ν := by
    rw [mul_sum]
    apply sum_congr rfl
    intro p hp
    have hsplit : (u p/U)^dualExponent γ * U^dualExponent γ = (u p)^dualExponent γ := by
      rw [← Real.mul_rpow (div_nonneg (hu p hp).1 hU.le) hU.le, div_mul_cancel₀ _ hU.ne']
    conv_lhs => rw [← hsplit]
    push_cast
    ring
  change ‖∑ p ∈ t ν, _‖ ≤ _
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hU.le _)]
  exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hU.le _)

/-- For a fixed stationary mode its frequency-difference support is an interval.
    The strict endpoints follow from the exact floor and ceiling in the B transform. -/
theorem mode_level_interval {γ a b : ℝ} (hg : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ν : ℤ) :
    Set.OrdConnected {v : ℝ | ν ∈ stationaryModes γ v a b} := by
  have hs (t : ℝ) (ht : 0 ≤ t) {u v : ℝ} (huv : u ≤ v) :
      monomialSlope γ v t ≤ monomialSlope γ u t := by
    unfold monomialSlope
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg huv) hg)
      (Real.rpow_nonneg ht _)
  constructor
  intro x hx y hy t ht
  change ν ∈ stationaryModes γ x a b at hx
  change ν ∈ stationaryModes γ y a b at hy
  change ν ∈ stationaryModes γ t a b
  unfold stationaryModes at hx hy ⊢
  apply mem_Ioo.mpr
  exact ⟨Int.floor_lt.mpr ((hs a ha ht.1).trans_lt (Int.floor_lt.mp (mem_Ioo.mp hx).1)),
    Int.lt_ceil.mpr ((Int.lt_ceil.mp (mem_Ioo.mp hy).2).trans_le (hs b hb ht.2))⟩

/-- The unweighted cuts needed by the stationary mode bound meet each line in
    at most two intervals, including after both stationary endpoints and the
    upper level cut used to remove the amplitude. -/
theorem mode_line_sections {A B γ m d a b cut : ℝ} (ν : ℤ) (hA : 0 < A) (hB : 0 < B)
    (hg : 0 < γ) (hg' : γ < 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {D V : Set ℝ} (hD : Set.OrdConnected D) (hV : Set.OrdConnected V)
    (hpos : ∀ t ∈ D, 0 < t ∧ 0 < m*t+d) :
    ∃ S T : Set ℝ, Set.OrdConnected S ∧ Set.OrdConnected T ∧
      D ∩ (linePhase A B γ m d) ⁻¹' ((V ∩ Set.Ici cut) ∩ {v : ℝ | ν ∈ stationaryModes γ v a b}) =
        S ∪ T :=
  line_band_two_intervals hA hB hg hg' hD
    ((hV.inter (inferInstance : Set.OrdConnected (Set.Ici cut))).inter (mode_level_interval hg.le ha hb ν)) hpos

end
end RivatSargos2001
