import Conjectures.Erdos.P1057.Part044

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_transform_weighted_representation (j : ℕ) (h : ℝ)
    (g : ℝ → ℂ) (u : ℝ) :
    (typeIISmoothRho 2 u : ℂ) * localMellinTransform h g u =
      ∫ t : ℝ, Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
        localMellinAmplitude (4*j) (h*t) u * ((mellinDecayWeight j h t : ℂ) * g t) := by
  unfold localMellinTransform
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with t
  have hc := local_mellin_amplitude_weight_cancel j h t u
  rw [Complex.ofReal_mul] at hc
  linear_combination -Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) * g t * hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_rho_one_on_log_dyad {u : ℝ}
    (hu : u ∈ Set.Icc (Real.log (1/2:ℝ)) (Real.log 3)) :
    typeIISmoothRho 2 u = 1 := by
  apply typeII_smooth_rho_eq_one
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have hh : Real.log (1/2:ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  constructor <;> linarith [hu.1, hu.2]
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_initial_label_injOn (hx : FullActiveInjective x) :
    Set.InjOn
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i))
      {i | fullMixedCommonIndexStage M B steps i = 0} := by
  intro i hi j hj he
  obtain ⟨a, ha⟩ := (full_mixed_common_index_stage_zero_iff M B steps i).mp hi
  obtain ⟨b, hb⟩ := (full_mixed_common_index_stage_zero_iff M B steps j).mp hj
  dsimp only at he
  rw [ha, hb, full_mixed_common_initial_label, full_mixed_common_initial_label] at he
  have hab := full_mixed_common_initial_injective x hx (Option.some.inj he)
  apply (fullMixedCommonBirthOrder M B steps).injective
  rw [ha, hb, hab]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_compatible_initial_child_none (hx : FullActiveInjective x)
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (hcompat : birthForestCompatible
      (fun i => fullMixedCommonBirthPerformed n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i))
      (fun i => fullMixedCommonBirthLabel n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i)) code) :
    ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none := by
  apply birth_forest_no_child_in_injective_prefix code _ _ _ _
    (full_mixed_common_initial_label_injOn n S B A Δ D steps x p hx) hcompat
  intro i j hij hj
  have h := full_mixed_common_index_stage_monotone M B steps hij.le
  rw [hj] at h
  exact le_antisymm h (Fin.zero_le _)
end Full
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_unit_phase_eq (t x : ℝ) :
    realUnitPhase ((t/(2*Real.pi))*Real.log x) =
      Complex.exp (((t*Real.log x : ℝ) : ℂ)*Complex.I) := by
  unfold realUnitPhase
  congr 2
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_second_derivative_positive (t U : ℝ) {a b : ℕ}
    (ht : 0 < t) (hU : 1 ≤ U) (hab : a ≤ b)
    (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc a b, Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ ≤
      108*(Real.sqrt t+U/Real.sqrt t) := by
  let c := t/(2*Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hct : c ≤ t := div_le_self ht.le (by linarith [Real.pi_gt_three])
  have hsct := Real.sqrt_le_sqrt hct
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have heq : 2*Real.pi*c = t := by dsimp [c]; field_simp
  have ht9 : t ≤ 9*c := by
    have := mul_le_mul_of_nonneg_right (show 2*Real.pi ≤ 9 by linarith [Real.pi_lt_four]) hc.le
    nlinarith
  have hroot : Real.sqrt t ≤ 3*Real.sqrt c := by
    nlinarith [Real.sq_sqrt ht.le,Real.sq_sqrt hc.le]
  have hquot : U/Real.sqrt c ≤ 3*(U/Real.sqrt t) := by
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hsc hst).mpr
    have := mul_le_mul_of_nonneg_left hroot (show 0 ≤ U by linarith)
    nlinarith
  have h := positive_logarithmic_second_derivative c U hc hU hab ha hb
  change ‖∑ n ∈ Icc a b, realUnitPhase ((t/(2*Real.pi))*Real.log n)‖ ≤ _ at h
  simp_rw [logarithmic_unit_phase_eq] at h
  have hq0 : 0 ≤ U/Real.sqrt t := by positivity
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_logarithmic_phase_neg (S : Finset ℕ) (t : ℝ) :
    ‖∑ n ∈ S, Complex.exp ((((-t)*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ =
      ‖∑ n ∈ S, Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ := by
  have hn (n : ℕ) : ((-t)/(2*Real.pi))*Real.log n = -((t/(2*Real.pi))*Real.log n) := by ring
  simp_rw [← logarithmic_unit_phase_eq,hn]
  exact norm_sum_real_unit_phase_neg S (fun n => (t/(2*Real.pi))*Real.log n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_second_derivative_bound (t U : ℝ) {a b : ℕ}
    (ht : t ≠ 0) (hU : 1 ≤ U) (hab : a ≤ b)
    (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U) :
    ‖∑ n ∈ Icc a b, Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ ≤
      108*(Real.sqrt |t|+U/Real.sqrt |t|) := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h := logarithmic_second_derivative_positive (-t) U (by linarith) hU hab ha hb
    rw [norm_logarithmic_phase_neg] at h
    simpa only [abs_of_neg hneg] using h
  · simpa only [abs_of_pos hpos] using logarithmic_second_derivative_positive t U hpos hU hab ha hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_second_derivative_large (t U Y : ℝ) {a b : ℕ}
    (hU : 1 ≤ U) (hab : a ≤ b) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U)
    (hUt : U ≤ |t|) (htY : |t| ≤ Y) :
    ‖∑ n ∈ Icc a b, Complex.exp (((t*Real.log (n : ℝ) : ℝ) : ℂ)*Complex.I)‖ ≤
      216*Real.sqrt Y := by
  have htpos : 0 < |t| := by linarith
  have hs : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr htpos
  have hquot : U/Real.sqrt |t| ≤ Real.sqrt |t| := by
    apply (div_le_iff₀ hs).mpr
    nlinarith [Real.sq_sqrt htpos.le]
  have h := logarithmic_second_derivative_bound t U (abs_pos.mp htpos) hU hab ha hb
  have hsY := Real.sqrt_le_sqrt htY
  nlinarith
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_first_derivative_positive (a b : ℤ) (V t : ℝ)
    (ha : 0 < (a : ℝ)) (haV : (a : ℝ) ≤ V) (hbV : (b : ℝ)+1 ≤ V)
    (ht : 0 < t) (htmax : t ≤ Real.pi*(a : ℝ)) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      4*Real.pi*V/t := by
  let c := t/(2*Real.pi)
  let δ := c/V
  have hV : 0 < V := ha.trans_le haV
  have hc : 0 < c := div_pos ht (by positivity)
  have hcmax : c ≤ (a : ℝ)/2 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    nlinarith
  have hd : 0 < δ := div_pos hc hV
  have hdhalf : δ ≤ 1/2 := (div_le_iff₀ hV).mpr (by linarith)
  have hf (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) ((b : ℝ)+1)) :
      HasDerivAt (fun x => c*Real.log x) (c/x) x := by
    have hxp : 0 < x := ha.trans_le hx.1
    simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log hxp.ne').const_mul c
  have hbound (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) ((b : ℝ)+1)) :
      (0 : ℝ)+δ ≤ c/x ∧ c/x ≤ (0 : ℝ)+1-δ := by
    have hxp : 0 < x := ha.trans_le hx.1
    constructor
    · simpa only [zero_add] using div_le_div_of_nonneg_left hc.le hxp (hx.2.trans hbV)
    · have hcx : c/x ≤ 1/2 := (div_le_iff₀ hxp).mpr (by linarith [hx.1])
      linarith
  have hm : AntitoneOn (fun x : ℝ => c/x) (Set.Icc (a : ℝ) ((b : ℝ)+1)) := by
    intro x hx y hy hxy
    exact div_le_div_of_nonneg_left hc.le (ha.trans_le hx.1) hxy
  have hh := first_derivative_test (fun x => c*Real.log x) (fun x => c/x)
    a b 0 hd hdhalf hf (by simpa only [Int.cast_zero] using hbound) (Or.inr hm)
  have he (n : ℤ) : realUnitPhase (c*Real.log (n : ℝ)) =
      Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I) := by
    unfold realUnitPhase
    congr 2
    dsimp [c]
    field_simp
  simp_rw [he] at hh
  calc
    _ ≤ 2/δ := hh
    _ = 4*Real.pi*V/t := by dsimp [δ,c]; field_simp <;> ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_intervals_count_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (P Y R η : ℝ) (b : s → ℂ)
    (hP : 1 ≤ P) (hY : 1 ≤ Y) (hR : 0 ≤ R) (hRY : R ≤ Y) (hη : 0 < η)
    (hband : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p : s, ‖b p‖ ≤ 1) :
    ((primeExceptionalIntervals s b η R).card : ℝ) ≤
      512 * Y * (1 + Real.log Y) ^ 2 * (primeMomentDegree Y P).factorial *
        ((2 / P) / η ^ 2) ^ primeMomentDegree Y P := by
  let j := primeMomentDegree Y P
  have hN : 1 ≤ ⌈Y⌉₊ := by
    have : (1 : ℝ) ≤ (⌈Y⌉₊ : ℝ) := hY.trans (Nat.le_ceil Y)
    exact_mod_cast this
  have hPN : (2 * P) ^ j ≤ (⌈Y⌉₊ : ℝ) :=
    (prime_moment_degree_power_bounds hY (by linarith)).1.trans (Nat.le_ceil Y)
  have hm := prime_exceptional_intervals_moment_bound s hs P 1 b hP zero_le_one
    hband hb j ⌈Y⌉₊ hN hPN η R hη
  norm_num only [one_pow, mul_one] at hm
  have hv := prime_moment_sampling_overhead_le Y R hY hR hRY
  have hz : 0 ≤ (j.factorial : ℝ) * (2 / P) ^ j := by
    have : 0 ≤ P := zero_le_one.trans hP
    positivity
  have hm' : ((primeExceptionalIntervals s b η R).card : ℝ) * (η ^ j) ^ 2 ≤
      (3 * (1 + 2 * (1 + Real.log (⌈Y⌉₊ : ℝ))) *
        ((2 * (⌈R⌉₊ : ℝ) + 3) + 4 * (⌈Y⌉₊ : ℝ) * (1 + Real.log (⌈Y⌉₊ : ℝ)))) *
          ((j.factorial : ℝ) * (2 / P) ^ j) := by
    convert hm using 1
    ring
  have hnum := hm'.trans (mul_le_mul_of_nonneg_right hv hz)
  have hnum' : ((primeExceptionalIntervals s b η R).card : ℝ) * (η ^ j) ^ 2 ≤
      (512 * Y * (1 + Real.log Y) ^ 2 * (j.factorial : ℝ)) * (2 / P) ^ j :=
    hnum.trans_eq (by ring)
  exact prime_moment_remove_threshold j hη hnum'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_intervals_rpow_count_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (P Y R L A : ℝ) (b : s → ℂ)
    (hP : 1 ≤ P) (hY : 1 ≤ Y) (hR : 0 ≤ R) (hRY : R ≤ Y) (hL : 0 < L)
    (hband : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hb : ∀ p : s, ‖b p‖ ≤ 1) :
    ((primeExceptionalIntervals s b (L ^ (-A)) R).card : ℝ) ≤
      512 * Y * (1 + Real.log Y) ^ 2 * (primeMomentDegree Y P).factorial *
        (2 * L ^ (2 * A) / P) ^ primeMomentDegree Y P := by
  have h := prime_exceptional_intervals_count_bound s hs P Y R (L ^ (-A)) b hP hY hR hRY
    (Real.rpow_pos_of_pos hL _) hband hb
  rwa [prime_moment_rpow_threshold_ratio P A hL] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_intervals_subexponential_bound (s : Finset ℕ)
    (hs : ∀ p ∈ s, Nat.Prime p) (coeff : s → ℂ)
    {a beta c A L Y P R : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hL : Real.exp 1 ≤ L) (hY : 1 ≤ Y) (hlogY : Real.log Y ≤ c * L)
    (hPlo : Real.exp (L ^ a) / 2 ≤ P) (hPhi : P ≤ Real.exp (L ^ beta))
    (hR : 0 ≤ R) (hRY : R ≤ Y)
    (hband : ∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P)
    (hcoeff : ∀ p : s, ‖coeff p‖ ≤ 1) :
    ((primeExceptionalIntervals s coeff (L ^ (-A)) R).card : ℝ) ≤
      Real.exp (primeMomentActualExponent c A *
        (L ^ beta + L ^ (1 - a) * Real.log L)) := by
  have hL0 : 0 < L := (Real.exp_pos 1).trans_le hL
  have hL1 : 1 ≤ L := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hL
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha0
  have hE : 2 ≤ Real.exp (L ^ a) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact htwo.trans (Real.exp_le_exp.mpr hLa)
  have hP : 1 ≤ P := by linarith
  have hcount := prime_exceptional_intervals_rpow_count_bound s hs P Y R L A coeff
    hP hY hR hRY hL0 hband hcoeff
  exact prime_moment_actual_budget_le_exp ha0 ha1 hc hA hL hY hlogY hPlo hPhi hcount
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  (A B : ℤ)
  (q a N C t : ℝ)
  (hq : 0 < q)
  (hN : 0 < N)
  (hC : 1 ≤ C)
  (hlo : q*N ≤ q*(A : ℝ)+a)
  (hhi : q*((B : ℝ)+1)+a ≤ C*q*N)
include A B q a N C t hq hN hC hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_logarithmic_first_positive
    (ht : 0 < t) (htmax : t ≤ Real.pi*N) :
    ‖∑ y ∈ Icc A B, Complex.exp (((t*Real.log (q*(y : ℝ)+a) : ℝ) : ℂ)*Complex.I)‖ ≤
      4*Real.pi*C*N/t := by
  let c := t/(2*Real.pi)
  let δ := c/(C*N)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC0 : 0 < C := by linarith
  have hcmax : c ≤ N/2 := by
    dsimp [c]
    apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
    nlinarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ (mul_pos hC0 hN)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hC hN.le]
  have hscale (x : ℝ) (hx : x ∈ Set.Icc (A : ℝ) ((B : ℝ)+1)) :
      q*N ≤ q*x+a ∧ q*x+a ≤ C*q*N := by
    have h1 := mul_le_mul_of_nonneg_left hx.1 hq.le
    have h2 := mul_le_mul_of_nonneg_left hx.2 hq.le
    constructor <;> linarith
  have hf (x : ℝ) (hx : x ∈ Set.Icc (A : ℝ) ((B : ℝ)+1)) :
      HasDerivAt (fun x => c*Real.log (q*x+a)) (c*q/(q*x+a)) x := by
    have hpos : 0 < q*x+a := (mul_pos hq hN).trans_le (hscale x hx).1
    have hlin : HasDerivAt (fun x => q*x+a) q x := by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id x).const_mul q).add_const a
    have hd := (hlin.log hpos.ne').const_mul c
    have heq : c*(q/(q*x+a)) = c*q/(q*x+a) := by ring
    rw [heq] at hd
    exact hd
  have hband (x : ℝ) (hx : x ∈ Set.Icc (A : ℝ) ((B : ℝ)+1)) :
      (0 : ℝ)+δ ≤ c*q/(q*x+a) ∧ c*q/(q*x+a) ≤ (0 : ℝ)+1-δ := by
    have hpos : 0 < q*x+a := (mul_pos hq hN).trans_le (hscale x hx).1
    constructor
    · simp only [zero_add]
      apply (le_div_iff₀ hpos).mpr
      have hs := mul_le_mul_of_nonneg_left (hscale x hx).2 hδ.le
      have heq : δ*(C*q*N)=c*q := by dsimp [δ]; field_simp <;> ring
      exact hs.trans_eq heq
    · have hd : c*q/(q*x+a) ≤ 1/2 := by
        apply (div_le_iff₀ hpos).mpr
        nlinarith [(hscale x hx).1,mul_le_mul_of_nonneg_right hcmax hq.le]
      linarith
  have hm : AntitoneOn (fun x => c*q/(q*x+a)) (Set.Icc (A : ℝ) ((B : ℝ)+1)) := by
    intro x hx y hy hxy
    have hpos : 0 < q*x+a := (mul_pos hq hN).trans_le (hscale x hx).1
    exact div_le_div_of_nonneg_left (mul_nonneg hc.le hq.le) hpos
      (add_le_add (mul_le_mul_of_nonneg_left hxy hq.le) le_rfl)
  have h := first_derivative_test (fun x => c*Real.log (q*x+a))
    (fun x => c*q/(q*x+a)) A B 0 hδ hδhalf hf
    (by simpa only [Int.cast_zero] using hband) (Or.inr hm)
  have he (y : ℤ) : realUnitPhase (c*Real.log (q*(y : ℝ)+a)) =
      Complex.exp (((t*Real.log (q*(y : ℝ)+a) : ℝ) : ℂ)*Complex.I) := by
    unfold realUnitPhase
    congr 2
    dsimp [c]
    field_simp
  simp_rw [he] at h
  calc
    _ ≤ 2/δ := h
    _ = _ := by dsimp [δ,c]; field_simp <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem affine_logarithmic_first_bound
    (ht : t ≠ 0) (htmax : |t| ≤ Real.pi*N) :
    ‖∑ y ∈ Icc A B, Complex.exp (((t*Real.log (q*(y : ℝ)+a) : ℝ) : ℂ)*Complex.I)‖ ≤
      4*Real.pi*C*N/|t| := by
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have h := affine_logarithmic_first_positive A B q a N C (-t) hq hN hC hlo hhi
      (by linarith) (by simpa only [abs_of_neg hneg] using htmax)
    simp only [neg_mul] at h
    rw [norm_sum_exp_phase_neg] at h
    simpa only [abs_of_neg hneg] using h
  · exact (affine_logarithmic_first_positive A B q a N C t hq hN hC hlo hhi hpos
      (by simpa only [abs_of_pos hpos] using htmax)).trans_eq (by rw [abs_of_pos hpos])
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_mixed_div_two_pi
    (hs : List ℝ) (f : ℝ → ℝ) (x : ℝ) :
    realUnitPhase (mixedForwardDifference hs (fun y => f y / (2*Real.pi)) x) =
      Complex.exp ((mixedForwardDifference hs f x : ℂ)*Complex.I) := by
  have hf : (fun y => f y / (2*Real.pi)) = (fun y => (2*Real.pi)⁻¹ * f y) := by
    funext y; ring
  rw [hf, mixed_forward_difference_const_mul]
  unfold realUnitPhase
  congr 1
  push_cast
  field_simp
  <;> ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_primes_card {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) :
    (physicalSharedPrimes C L).card = ∑ g : G, (J - (C g).card) := by
  rw [physicalSharedPrimes, card_map]
  have he : (univ.filter (fun a : Σ _g : G, PhysicalSlots J ell =>
      a.2 ∈ physicalSharedSlots (C a.1))) = univ.sigma (fun g => physicalSharedSlots (C g)) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_sigma]
  rw [he, card_sigma]
  simp only [physical_shared_slots_card]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_overlap_count {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (q : ℝ) (w : ℤ) :
    physicalSharedOverlap C L q w =
      q ^ ((physicalSharedPrimes C L).filter (fun p => (p.2.val : ℤ) ∣ w)).card := by
  simp only [physicalSharedOverlap, prod_ite, prod_const, one_pow, mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_overlap_lower {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (w : ℤ) :
    q ^ (∑ g : G, (J - (C g).card)) ≤ physicalSharedOverlap C L q w := by
  rw [physical_shared_overlap_count, ← physical_shared_primes_card C L]
  exact pow_le_pow_of_le_one hq0 hq1 (card_filter_le _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_shared_vertex_pair_overlap_bound {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (hshared : physicalSharedCompatible C L R)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (w z : ℤ) :
    physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
        physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z) ≤
      (physicalUnsharedVertex C L q w * physicalUnsharedVertex C R q z) /
        q ^ (2 * ∑ g : G, (J - (C g).card)) := by
  have hn (T : PhysicalMarkLists P J ell) (n : ℤ) : 0 ≤ physicalVertexWeight T q n := by
    unfold physicalVertexWeight
    split_ifs
    · exact prod_nonneg (fun g _ => pow_nonneg hq0.le _)
    · exact le_rfl
  have ho : q ^ (2 * ∑ g : G, (J - (C g).card)) ≤
      physicalSharedOverlap C L q w * physicalSharedOverlap C L q z := by
    rw [two_mul, pow_add]
    exact mul_le_mul (physical_shared_overlap_lower C L hq0.le hq1 w)
      (physical_shared_overlap_lower C L hq0.le hq1 z) (pow_nonneg hq0.le _)
      ((pow_nonneg hq0.le _).trans (physical_shared_overlap_lower C L hq0.le hq1 w))
  apply (le_div_iff₀ (pow_pos hq0 _)).mpr
  calc
    _ ≤ (physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
        physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z)) *
        (physicalSharedOverlap C L q w * physicalSharedOverlap C L q z) :=
      mul_le_mul_of_nonneg_left ho (mul_nonneg (hn L _) (hn R _))
    _ = _ := physical_shared_vertex_pair_removal C L R hshared hprime hdis q w z
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def selectedMarkedWeight {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (Q : Finset ℕ) (q : ℝ) (V : G → ℝ)
    (t u : G → ℕ) (big : Finset G)
    (b : GroupMarkedLists (fun g : big => P g.val) (fun g : big => u g.val) → ℂ)
    (κ : ℕ → ℂ) (n : ℕ) : ℂ :=
  κ (primePoolPart Q n) * (markedDivisorWeight univ P q V t (n : ℤ) : ℂ) *
    groupMarkedAverage (fun g : big => P g.val) (fun g : big => u g.val) (n : ℤ) b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_marked_weight_mul_free {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (Q : Finset ℕ) (q : ℝ) (V : G → ℝ)
    (t u : G → ℕ) (big : Finset G)
    (b : GroupMarkedLists (fun g : big => P g.val) (fun g : big => u g.val) → ℂ)
    (κ : ℕ → ℂ) (hP : ∀ g, ∀ p ∈ P g, p.Prime) (hPQ : ∀ g, P g ⊆ Q)
    (a d : ℕ) (hd : d ≠ 0) (hfree : Disjoint d.primeFactors Q) :
    selectedMarkedWeight P Q q V t u big b κ (a * d) =
      selectedMarkedWeight P Q q V t u big b κ a := by
  unfold selectedMarkedWeight
  rw [primePoolPart_mul_pool_free Q a d hd hfree,
    marked_divisor_weight_mul_free univ P Q q V t (fun g _ => hP g) (fun g _ => hPQ g) a d hd hfree,
    group_marked_average_mul_free (fun g : big => P g.val) Q (fun g : big => u g.val)
      (fun g => hP g.val) (fun g => hPQ g.val) a d hd hfree b]
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_convolution_square_sum (δ α β γ : ℕ → ℂ) {D A B C : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hδ : ∀ d, ‖δ d‖ ≤ D) (hα : ∀ d, ‖α d‖ ≤ A)
    (hβ : ∀ d, ‖β d‖ ≤ B) (hγ : ∀ d, ‖γ d‖ ≤ C)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N) :
    (∑ n ∈ S, ‖endpointFourConvolution δ α β γ n‖ ^ 2) ≤
      (D * A * B * C) ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ 15) := by
  have hsub : S ⊆ Ioc 0 N := fun n hn => mem_Ioc.mpr (hS n hn)
  calc
    _ ≤ ∑ n ∈ S, (D * A * B * C) ^ 2 * (((ArithmeticFunction.zeta ^ 4) n : ℕ) : ℝ) ^ 2 := by
      apply sum_le_sum
      intro n _
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (endpoint_four_convolution_zeta_bound δ α β γ hD hA hB hC hδ hα hβ hγ n) 2
    _ = (D * A * B * C) ^ 2 * ∑ n ∈ S, (((ArithmeticFunction.zeta ^ 4) n : ℕ) : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ (D * A * B * C) ^ 2 * ∑ n ∈ Ioc 0 N, (((ArithmeticFunction.zeta ^ 4) n : ℕ) : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)) (sq_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left (zeta_four_square_summatory N) (sq_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_convolution_reciprocal_energy (δ α β γ : ℕ → ℂ) {D A B C U : ℝ}
    (hD : 0 ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hU : 0 < U)
    (hδ : ∀ d, ‖δ d‖ ≤ D) (hα : ∀ d, ‖α d‖ ≤ A)
    (hβ : ∀ d, ‖β d‖ ≤ B) (hγ : ∀ d, ‖γ d‖ ≤ C)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N)
    (hUS : ∀ n ∈ S, U ≤ (n : ℝ)) :
    (∑ n ∈ S, ‖endpointFourConvolution δ α β γ n / (n : ℂ)‖ ^ 2) ≤
      (D * A * B * C) ^ 2 * ((N : ℝ) * (1 + Real.log N) ^ 15) / U ^ 2 := by
  calc
    _ ≤ ∑ n ∈ S, ‖endpointFourConvolution δ α β γ n‖ ^ 2 / U ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [norm_div, Complex.norm_natCast, div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hU)
        (pow_le_pow_left₀ hU.le (hUS n hn) 2)
    _ = (∑ n ∈ S, ‖endpointFourConvolution δ α β γ n‖ ^ 2) / U ^ 2 := by rw [sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      (endpoint_four_convolution_square_sum δ α β γ hD hA hB hC hδ hα hβ hγ S N hS)
      (sq_nonneg U)
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem divisor_pair_dyadic_representation (S A B : Finset ℕ) (α β : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (hα : ∀ a, a ∉ A → α a = 0) (hβ : ∀ b, b ∉ B → β b = 0)
    (hS : ∀ a ∈ A, ∀ b ∈ B, a*b ∈ S) (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hsize : ∀ a ∈ A, ∀ b ∈ B, U < (a*b : ℕ) ∧ (a*b : ℕ) ≤ (2 : ℝ)^K*U) (t : ℝ) :
    (∑ a ∈ A, α a*harmonicMellinWeight t a)*(∑ b ∈ B, β b*harmonicMellinWeight t b) =
      ∑ j : Fin K, ∑ n ∈ Icc (⌊(2 : ℝ)^j.val*U⌋₊+1) ⌊(2 : ℝ)^(j.val+1)*U⌋₊,
        (if n ∈ S then (∑ d ∈ n.divisors, α d*β (n/d))/(n : ℂ) else 0)*
          Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  rw [← divisor_pair_finite_mellin S A B α β hA hB hα hβ hS]
  apply finite_mellin_dyadic_representation S _ U hU K
  intro n hn hne
  obtain ⟨a,b,ha,hb,han,hbn,he⟩ := divisor_pair_nonzero_factors α β hne
  have haA : a ∈ A := by by_contra hz; exact han (hα a hz)
  have hbB : b ∈ B := by by_contra hz; exact hbn (hβ b hz)
  simpa only [he] using hsize a haA b hbB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_triple_dyadic_representation (S A B C : Finset ℕ) (α β γ : ℕ → ℂ)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hα : ∀ a, a ∉ A → α a = 0) (hβ : ∀ b, b ∉ B → β b = 0)
    (hγ : ∀ c, c ∉ C → γ c = 0)
    (hS : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a*b*c ∈ S) (U : ℝ) (hU : 0 ≤ U) (K : ℕ)
    (hsize : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      U < (a*b*c : ℕ) ∧ (a*b*c : ℕ) ≤ (2 : ℝ)^K*U) (t : ℝ) :
    (∑ a ∈ A, α a*harmonicMellinWeight t a)*
      (∑ b ∈ B, β b*harmonicMellinWeight t b)*(∑ c ∈ C, γ c*harmonicMellinWeight t c) =
      ∑ j : Fin K, ∑ n ∈ Icc (⌊(2 : ℝ)^j.val*U⌋₊+1) ⌊(2 : ℝ)^(j.val+1)*U⌋₊,
        (if n ∈ S then endpointTripleConvolution α β γ n/(n : ℂ) else 0)*
          Complex.exp (((Real.log (n : ℝ)*t : ℝ) : ℂ)*Complex.I) := by
  rw [← endpoint_triple_finite_mellin S A B C α β γ hA hB hC hα hβ hγ hS]
  apply finite_mellin_dyadic_representation S _ U hU K
  intro n hn hne
  obtain ⟨a,b,c,ha,hb,hc,han,hbn,hcn,he⟩ := endpoint_triple_nonzero_factors α β γ hne
  have haA : a ∈ A := by by_contra hz; exact han (hα a hz)
  have hbB : b ∈ B := by by_contra hz; exact hbn (hβ b hz)
  have hcC : c ∈ C := by by_contra hz; exact hcn (hγ c hz)
  simpa only [he] using hsize a haA b hbB c hcC
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ) (k : K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def commonForestEdgeLabels
    (draw : ∀ g, EdgeDrawObservation (P g) (S k g)ᶜ.card) :
    FullMixedCommonLocalAddress M B (some (Sum.inr (α := J) k)) →
      Option ((g : Fin N) × P g) :=
  optionalBirthExtension (fullMixedCommonLocalEmbedding S B (some (.inr k)))
    (fun ⟨g, i⟩ => if h : i ∈ (draw g).2.1 then none
      else some ⟨g, (draw g).2.2 ⟨i, h⟩⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_labels_eq_observation
    (n : (g : Fin N) → P g → ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s) :
    fullMixedCommonEventBirthLabel n S B A Δ D (some (.inr k)) s e =
      commonForestEdgeLabels S B k
        (fun g => ⟨(e.2 g).1, (e.2 g).2.1, (e.2 g).2.2.2⟩) := by
  funext a
  rw [full_mixed_common_event_label_extension]
  apply congrArg (fun f => optionalBirthExtension
    (fullMixedCommonLocalEmbedding S B (some (.inr k))) f a)
  funext b
  obtain ⟨g, i⟩ := b
  simp only [fullMixedEventBirthLabel, fullMixedEventBornData]
  split_ifs <;> rfl
end Edge
section Ghost
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ) (j : J)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def commonForestGhostLabels
    (born : ∀ g, Σ b : Fin (B + 1), Fin b.val → P g) :
    FullMixedCommonLocalAddress M B (some (Sum.inl (β := K) j)) →
      Option ((g : Fin N) × P g) :=
  fun ⟨g, i⟩ => if h : i.val < (born g).1.val then
    some ⟨g, (born g).2 ⟨i.val, h⟩⟩ else none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_labels_eq_observation
    (n : (g : Fin N) → P g → ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s) :
    fullMixedCommonEventBirthLabel n S B A Δ D (some (.inl j)) s e =
      commonForestGhostLabels (M := M) B j
        (fun g => ⟨(e.down g).1, fun i => ((e.down g).2.2 i).1⟩) := by
  funext a
  have h := full_mixed_common_event_label_embed n S B A Δ D (some (.inl j)) s e a
  change fullMixedCommonEventBirthLabel n S B A Δ D (some (.inl j)) s e a = _ at h
  rw [h]
  obtain ⟨g, i⟩ := a
  simp only [fullMixedEventBirthLabel, fullMixedEventBornData, commonForestGhostLabels]
  split_ifs <;> rfl
end Ghost
end Bounty
end
section
open Filter
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalCutSharedEmbedding {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) := ∀ g, ↥(univ \ C g) ↪ ↥(P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalCutCompletion {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) (s : PhysicalCutSharedEmbedding P C) :=
  {u : GroupMarkedLists P (fun g => ell + (C g).card) //
    ∀ g, Disjoint (Set.range (s g)) (Set.range (u g))}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutShared {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) : PhysicalCutSharedEmbedding P C :=
  fun g => (physicalCutListEquiv P C ell L g).val.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutCompletionOfList {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (L : PhysicalMarkLists P J ell) :
    PhysicalCutCompletion P C ell (physicalCutShared C L) :=
  ⟨fun g => (physicalCutListEquiv P C ell L g).val.2,
    fun g => (physicalCutListEquiv P C ell L g).property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutGlue {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (s : PhysicalCutSharedEmbedding P C)
    (u : PhysicalCutCompletion P C ell s) : PhysicalMarkLists P J ell :=
  (physicalCutListEquiv P C ell).symm (fun g => ⟨(s g,u.val g),u.property g⟩)
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
include G P J ell C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_glue_split  (s : PhysicalCutSharedEmbedding P C)
    (u : PhysicalCutCompletion P C ell s) :
    physicalCutListEquiv P C ell (physicalCutGlue C s u) =
      fun g => ⟨(s g,u.val g),u.property g⟩ :=
  (physicalCutListEquiv P C ell).apply_symm_apply _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_glue_shared  (s : PhysicalCutSharedEmbedding P C)
    (u : PhysicalCutCompletion P C ell s) :
    physicalCutShared C (physicalCutGlue C s u) = s := by
  unfold physicalCutShared
  rw [physical_cut_glue_split]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_glue_unshared  (s : PhysicalCutSharedEmbedding P C)
    (u : PhysicalCutCompletion P C ell s) :
    (fun g => physicalGroupUnsharedEmbedding C (physicalCutGlue C s u) g) = u.val := by
  simp only [← physical_cut_list_unshared, physical_cut_glue_split]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_glue_of_list  (L : PhysicalMarkLists P J ell) :
    physicalCutGlue C (physicalCutShared C L) (physicalCutCompletionOfList C L) = L := by
  apply (physicalCutListEquiv P C ell).injective
  rw [physical_cut_glue_split]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_cut_shared_compatible_iff  (L R : PhysicalMarkLists P J ell) :
    physicalSharedCompatible C L R ↔ physicalCutShared C L = physicalCutShared C R := by
  constructor
  · intro h
    funext g
    apply Function.Embedding.ext
    intro j
    exact h g j.val (mem_sdiff.mp j.property).2
  · intro h g j hj
    exact congrArg (fun s : PhysicalCutSharedEmbedding P C => s g ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩) h
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_centered_candidate_parameters_large {δ : ℝ} (hδ : 0 < δ) (rMin : ℕ) :
    ∃ c : ℝ, ∃ r : ℕ, 0 < c ∧ 0 < r ∧ rMin ≤ r ∧
      (11 / 5 : ℝ) * (r : ℝ) * c = 1 ∧ (6 / 5 : ℝ) * c ≤ δ := by
  obtain ⟨r, hrlarge⟩ := exists_nat_gt (max ((rMin : ℝ) + 1) (1 / δ))
  have hrbound : (rMin : ℝ) + 1 < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hrlarge
  have hrone : (1 : ℝ) < (r : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) rMin]
  have hrmin : rMin ≤ r := by exact_mod_cast (show (rMin : ℝ) ≤ (r : ℝ) by linarith)
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr : 0 < r := by exact_mod_cast hrpos
  have hdiv : 1 / δ < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hrlarge
  have hmul : 1 < (r : ℝ) * δ := (div_lt_iff₀ hδ).mp hdiv
  let c : ℝ := 5 / (11 * (r : ℝ))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, r, hc, hr, hrmin, ?_, ?_⟩
  · dsimp [c]
    field_simp
  · have heq : (6 / 5 : ℝ) * c = 6 / (11 * (r : ℝ)) := by dsimp [c]; ring
    rw [heq]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 11 * (r : ℝ))).mpr
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_shifted_prime_mass_supply_of_half_positive_fraction
    (hfraction : ∀ (c : ℝ) (r : ℕ), 0 < c → 6 ≤ r →
      (11 / 5 : ℝ) * (r : ℝ) * c = 1 →
      ∃ J : ℕ, ∀ jStar : ℕ, J < jStar → ∃ σ : ℝ, 0 < σ ∧
        ∀ᶠ L : ℝ in atTop, σ * candidateCoefficientWindowMass c L (1/2) r jStar / L ≤
          ∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2 * u + 1).Prime),
            candidateCoefficient c L (1/2) r jStar u) :
    CandidateShiftedPrimeMassSupply := by
  intro δ hδ hδsmall
  obtain ⟨c, r, hc, hr, hrlarge, hcenter, hsmall⟩ := exists_centered_candidate_parameters_large hδ 6
  obtain ⟨C, hC, Jbase, hbase⟩ := exists_candidate_mass_fraction_polynomial_lower
    hc hr (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1) hcenter
  obtain ⟨Jfrac, hfrac⟩ := hfraction c r hc hrlarge hcenter
  let jStar := max Jbase Jfrac + 1
  have hjbase : Jbase < jStar := by dsimp [jStar]; omega
  have hjfrac : Jfrac < jStar := by dsimp [jStar]; omega
  obtain ⟨σ, hσ, hmass⟩ := hfrac jStar hjfrac
  have hpoly := hbase jStar hjbase σ hσ _ hmass
  refine ⟨c, 1/2, C, r, jStar, hc, hr, by norm_num, by norm_num, hsmall, ?_⟩
  filter_upwards [hpoly] with L hL
  refine ⟨(arithmeticProductWindow 1 (Real.exp L)).filter (fun u => (2 * u + 1).Prime),
    filter_subset _ _, ?_, hL⟩
  intro u hu
  exact (mem_filter.mp hu).2
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_split_fixed_coefficient
    {I G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
    (small : G → Prop) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (pattern : Fin n → patterns)
    (ds : PhysicalGroupSelectedData (fun g : {g // small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val))
    (db : PhysicalGroupSelectedData (fun g : {g // ¬small g} => P g.val) ell
      (fun j g => C (pattern j).val g.val))
    (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (j : Fin n)
    (Lb Rb : PhysicalMarkLists (fun g : {g // ¬small g} => P g.val) J ell)
    (ab : PhysicalAuxLabels (fun g : {g // ¬small g} => P g.val)
      (fun g => C (pattern j).val g.val)) :
    let d := (physicalGroupSelectedSplit small (fun j => C (pattern j).val)).symm (ds, db)
    physicalFixedEdgeBigCoefficient small patterns C ζ K
      (d.2.2.1 j, d.2.2.2 j, ⟨pattern j, d.1 j⟩)
      (d.2.1 j.castSucc) (d.2.1 j.succ) (pattern j).val Lb Rb ab =
    physicalCoupledBigCoefficient small (C (pattern j).val) (ζ (pattern j).val) (K (pattern j).val)
      (physicalPermuteLabels (ds.2.2.1 j) (ds.2.1 j.castSucc))
      (physicalPermuteLabels (ds.2.2.2 j) (ds.2.1 j.succ)) (ds.1 j) Lb Rb ab := by
  dsimp only
  let d := (physicalGroupSelectedSplit small (fun j => C (pattern j).val)).symm (ds, db)
  have hs := congrArg Prod.fst
    ((physicalGroupSelectedSplit small (fun j => C (pattern j).val)).apply_symm_apply (ds, db))
  have hsl (i) : (fun g : {g // small g} => d.2.1 i g.val) = ds.2.1 i :=
    congrArg (fun x => x.2.1 i) hs
  have hss : (fun g : {g // small g} => d.2.2.1 j g.val) = ds.2.2.1 j :=
    congrArg (fun x => x.2.2.1 j) hs
  have hst : (fun g : {g // small g} => d.2.2.2 j g.val) = ds.2.2.2 j :=
    congrArg (fun x => x.2.2.2 j) hs
  have hsa : (fun g : {g // small g} => d.1 j g.val) = ds.1 j :=
    congrArg (fun x => x.1 j) hs
  change physicalFixedEdgeBigCoefficient small patterns C ζ K
    (d.2.2.1 j, d.2.2.2 j, ⟨pattern j, d.1 j⟩)
    (d.2.1 j.castSucc) (d.2.1 j.succ) (pattern j).val Lb Rb ab = _
  simp only [physicalFixedEdgeBigCoefficient]
  rw [physical_permute_group_restrict, physical_permute_group_restrict,
    hss, hst, hsl, hsl, hsa]
  exact dif_pos trivial
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_marked_error_inputs {c : ℝ} (hc : 0 < c) (T : ℕ) :
    ∃ v E : ℝ, 0 < v ∧ 0 ≤ E ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
        (markedDivisorBound (1/2) v T) ^ Fintype.card S ≤ L^E ∧
        ∀ (g : S), v ≤ ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ) := by
  obtain ⟨v, A, hv, hA, hinputs⟩ := exists_candidate_shared_error_inputs hc 1
  let B := markedDivisorBound (1/2) v T
  have hB : 1 ≤ B := one_le_markedDivisorBound (1/2) v T
  refine ⟨v, A * Real.log B, hv, mul_nonneg hA (Real.log_nonneg hB), ?_⟩
  filter_upwards [hinputs, eventually_gt_atTop (0 : ℝ)] with L hinputs hL
  intro S hS
  obtain ⟨hcount, hdata⟩ := hinputs S hS
  refine ⟨?_, fun g => (hdata g).1⟩
  have hcard : ((univ : Finset S).card : ℝ) ≤ A * Real.log L := by
    simpa only [one_mul, card_univ, Fintype.card_coe] using hcount
  have hb := group_product_bound_of_log_card (univ : Finset S) (fun _ => B)
    hB hL (fun _ _ => zero_le_one.trans hB) (fun _ _ => le_rfl) hcard
  simpa only [prod_const, card_univ] using hb
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_shared_polynomial_error {c F : ℝ} (hc : 0 < c)
    (hF : 0 ≤ F) (J : ℕ) (E D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (C : S → Finset (Fin J)) (w z : ℕ) (H : ℝ),
      0 < w → 0 < z → Real.log w ≤ L^F → Real.log z ≤ L^F →
      0 ≤ H → H ≤ L^E →
      (∑ g : S, (J - (C g).card : ℕ) *
          (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) /
          ((∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ)) * Real.exp (L^(1/10 : ℝ)))) *
        (H + H / (1/2 : ℝ) ^ (2 * ∑ g : S, (J - (C g).card))) ≤ L^(-D) := by
  obtain ⟨v, A, hv, hA, hinputs⟩ := exists_candidate_shared_error_inputs hc J
  have hB : 0 ≤ 2 / Real.log 2 + (J : ℝ) := by positivity
  filter_upwards [hinputs, eventually_physical_shared_error_polynomial_decay (c := (1/10 : ℝ))
    (by norm_num) hv hA hB E F D, eventually_ge_atTop (1 : ℝ)] with L hinputs hdec hL
  intro S hS C w z H hw hz hwlog hzlog hH hHL
  obtain ⟨hcount, hdata⟩ := hinputs S hS
  have h2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hT : 0 ≤ Real.log w / Real.log 2 + Real.log z / Real.log 2 + J := by
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
    have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
    exact add_nonneg (add_nonneg (div_nonneg (Real.log_nonneg hw1) h2)
      (div_nonneg (Real.log_nonneg hz1) h2)) (Nat.cast_nonneg J)
  have hTL : Real.log w / Real.log 2 + Real.log z / Real.log 2 + J ≤
      (2 / Real.log 2 + (J : ℝ)) * L^F := by
    have hw' := div_le_div_of_nonneg_right hwlog h2
    have hz' := div_le_div_of_nonneg_right hzlog h2
    have hJ := mul_le_mul_of_nonneg_left (Real.one_le_rpow hL hF) (Nat.cast_nonneg J : (0 : ℝ) ≤ J)
    calc
      _ ≤ L^F / Real.log 2 + L^F / Real.log 2 + (J : ℝ)*L^F := by linarith
      _ = _ := by ring
  exact hdec S J C (fun g => ∑ p ∈ candidatePBand (c*L) g.val, 1/(p : ℝ))
    (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) H (Real.exp (L^(1/10 : ℝ)))
    (fun g => (hdata g).1) (by simpa only [Fintype.card_coe] using hcount)
    hT hTL hH hHL le_rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_convolution_truncate (δ α β γ : ℕ → ℂ) {N n : ℕ}
    (hn : n ≤ N) :
    endpointFourConvolution (fun d => if d ∈ Icc 1 N then δ d else 0)
      (fun a => if a ∈ Icc 1 N then α a else 0)
      (fun b => if b ∈ Icc 1 N then β b else 0)
      (fun c => if c ∈ Icc 1 N then γ c else 0) n =
      endpointFourConvolution δ α β γ n := by
  classical
  unfold endpointFourConvolution
  apply sum_congr rfl
  intro d hd
  have hdN : d ∈ Icc 1 N := mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)).trans hn⟩
  simp only [if_pos hdN]
  congr 1
  unfold endpointTripleConvolution
  apply sum_congr rfl
  intro a ha
  have hnd : n / d ≤ N := (Nat.div_le_self n d).trans hn
  have haN : a ∈ Icc 1 N := mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors ha, (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors ha)) (Nat.dvd_of_mem_divisors ha)).trans hnd⟩
  apply sum_congr rfl
  intro b hb
  have hna : n / d / a ≤ N := (Nat.div_le_self (n / d) a).trans hnd
  have hbN : b ∈ Icc 1 N := mem_Icc.mpr
    ⟨Nat.pos_of_mem_divisors hb, (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hb)) (Nat.dvd_of_mem_divisors hb)).trans hna⟩
  have hcpos : 0 < n / d / a / b := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hb)) (Nat.dvd_of_mem_divisors hb))
    (Nat.pos_of_mem_divisors hb)
  have hcN : n / d / a / b ∈ Icc 1 N := mem_Icc.mpr
    ⟨hcpos, (Nat.div_le_self (n / d / a) b).trans hna⟩
  simp only [if_pos haN, if_pos hbN, if_pos hcN]
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_tail_power_saving (A B D : ℝ) :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ (L Y h : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (N : ℕ),
      16 ≤ L → 0 < Y → 0 < h → h⁻¹ ≤ Y →
      (∀ n ∈ S, 1 ≤ n ∧ n ≤ N) →
      (N:ℝ)*(1+Real.log N) ≤ Y*L^A →
      (∑ n ∈ S, ‖a n‖^2) ≤ Y*L^B →
      (∫ t in {t : ℝ | L/h < |t|},
        (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
          Y^2*L^(-D) := by
  obtain ⟨M, hM⟩ := exists_nat_ge (max 1 A+B+D+1)
  refine ⟨M+2, by omega, ?_⟩
  intro L Y h S a N hL hY hh hhi hS hN hE
  have hL1 : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hR : L/h ≤ Y*L^(max 1 A) := by
    calc
      L/h = L*h⁻¹ := div_eq_mul_inv _ _
      _ ≤ L*Y := mul_le_mul_of_nonneg_left hhi hLp.le
      _ = Y*L^(1:ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hY.le
  have hN' : (N:ℝ)*(1+Real.log N) ≤ Y*L^(max 1 A) :=
    hN.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)) hY.le)
  have hconst : 8*(L/h)+8*(N:ℝ)*(1+Real.log N) ≤ 16*Y*L^(max 1 A) := by nlinarith
  have hprod : (8*(L/h)+8*(N:ℝ)*(1+Real.log N))*(∑ n ∈ S, ‖a n‖^2) ≤
      (16*Y*L^(max 1 A))*(Y*L^B) := by
    exact mul_le_mul hconst hE (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
  calc
    _ ≤ (8*(L/h)+8*(N:ℝ)*(1+Real.log N))*(∑ n ∈ S, ‖a n‖^2)*L^(-(M:ℝ)) :=
      local_mellin_rapid_tail S a N hS hL1 hh M
    _ ≤ (16*Y*L^(max 1 A))*(Y*L^B)*L^(-(M:ℝ)) :=
      mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hLp.le _)
    _ = 16*Y^2*L^(max 1 A+B-(M:ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hLp, Real.rpow_add hLp]
      ring
    _ ≤ L*Y^2*L^(max 1 A+B-(M:ℝ)) := by gcongr
    _ = Y^2*L^(max 1 A+B-(M:ℝ)+1) := by
      rw [Real.rpow_add hLp, Real.rpow_one]
      ring
    _ ≤ Y^2*L^(-D) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg Y)
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fourier_real_add (n : ℤ) (c β : ℝ) :
    fourier n ((c+β : ℝ) : AddCircle (1 : ℝ)) =
      fourier n (c : AddCircle (1 : ℝ))*fourier n (β : AddCircle (1 : ℝ)) := by
  simp only [fourier_coe_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fourier_eq_local_additive (S : Finset ℤ) (f : ℤ → ℂ)
    (hS : ∀ n ∈ S, 0 ≤ n) (c β : ℝ) :
    finiteFourierSum S f (c+β) =
      localAdditivePolynomial (S.image Int.natAbs)
        (fun n => f n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) β := by
  unfold finiteFourierSum localAdditivePolynomial
  rw [sum_image]
  · apply sum_congr rfl
    intro n hn
    dsimp only
    rw [Int.natAbs_of_nonneg (hS n hn), fourier_real_add]
    have he : fourier n (β : AddCircle (1 : ℝ)) =
        Complex.exp (((2*Real.pi*β*n.natAbs : ℝ) : ℂ)*Complex.I) := by
      rw [fourier_coe_apply]
      congr 1
      have hnR : (n.natAbs : ℝ) = (n : ℝ) := by
        simpa only [Int.cast_natCast] using
          congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg (hS n hn))
      rw [hnR]
      push_cast
      ring
    rw [he]
    ring
  · intro a ha b hb hab
    have he := congrArg (fun m : ℕ => (m : ℤ)) hab
    simpa only [Int.natAbs_of_nonneg (hS a ha), Int.natAbs_of_nonneg (hS b hb)] using he
end Bounty
end
section
open scoped Classical
namespace Bounty
section Keys
variable {I K J G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ) (f : I → K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_path_terminal (steps : List (Option (J ⊕ I)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) steps x) :
    finiteEventPathTerminal _ (fullPermutationMixedEventTarget n S B A Δ D)
      (steps.map (Option.map (Sum.map id f))) x
      (fullPermutationKeyPathEquiv n S B A Δ D f steps x p) =
    finiteEventPathTerminal _ (fullPermutationMixedEventTarget n (fun i => S (f i)) B
      (fun i => A (f i)) (fun i => Δ (f i)) (fun i => D (f i))) steps x p := by
  let e := finiteEventPathEquiv _ _ _ _ id
    (fullPermutationKeyEventEquiv n S B A Δ D f)
    (fun tag x e => (full_permutation_key_target n S B A Δ D f tag x e).symm) steps x p
  exact (finite_event_path_map_terminal (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (Option.map (Sum.map id f)) steps x e).symm.trans
    (finite_event_path_equiv_terminal _ _ _ _ id _ _ steps x p)
variable [Fintype G] [DecidableEq G]
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_weight
    (tag : Option (J ⊕ I))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) tag x) :
    fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V
      (tag.map (Sum.map id f)) x (fullPermutationKeyEventEquiv n S B A Δ D f tag x e) =
    fullPermutationMixedEventWeight n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) (fun i => ω (f i)) μ q ρ V tag x e := by
  cases tag with
  | none => rfl
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_path_weight (steps : List (Option (J ⊕ I)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) steps x) :
    finiteEventPathWeight _ (fullPermutationMixedEventTarget n S B A Δ D)
      (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V)
      (steps.map (Option.map (Sum.map id f))) x
      (fullPermutationKeyPathEquiv n S B A Δ D f steps x p) =
    finiteEventPathWeight _ (fullPermutationMixedEventTarget n (fun i => S (f i)) B
      (fun i => A (f i)) (fun i => Δ (f i)) (fun i => D (f i)))
      (fullPermutationMixedEventWeight n (fun i => S (f i)) B (fun i => A (f i))
        (fun i => Δ (f i)) (fun i => D (f i)) (fun i => ω (f i)) μ q ρ V) steps x p := by
  let e := finiteEventPathEquiv _ _ _ _ id
    (fullPermutationKeyEventEquiv n S B A Δ D f)
    (fun tag x e => (full_permutation_key_target n S B A Δ D f tag x e).symm) steps x p
  exact (finite_event_path_map_weight (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) (Option.map (Sum.map id f))
    (fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V) steps x e).symm.trans
    (finite_event_path_equiv_weight _ _ _ _ id _ _ _ _
      (full_permutation_key_weight n S B A Δ D f ω μ q ρ V) steps x p)
end Keys
end Bounty
end
section
namespace Bounty
section Keys
variable {I K J G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → G → ℤ) (f : I → K)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_key_local_phase
    (phase : ∀ tag x, FullPermutationMixedEvent n S B A Δ D tag x → ℂ)
    (steps : List (Option (J ⊕ I)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n (fun i => S (f i)) B (fun i => A (f i))
      (fun i => Δ (f i)) (fun i => D (f i)) steps x) :
    finiteEventLocalPhase (FullPermutationMixedEvent n S B A Δ D)
      (fullPermutationMixedEventTarget n S B A Δ D) phase
      (steps.map (Option.map (Sum.map id f))) x
      (fullPermutationKeyPathEquiv n S B A Δ D f steps x p) =
    finiteEventLocalPhase
      (FullPermutationMixedEvent n (fun i => S (f i)) B (fun i => A (f i))
        (fun i => Δ (f i)) (fun i => D (f i)))
      (fullPermutationMixedEventTarget n (fun i => S (f i)) B (fun i => A (f i))
        (fun i => Δ (f i)) (fun i => D (f i)))
      (fun tag x e => phase (tag.map (Sum.map id f)) x
        (fullPermutationKeyEventEquiv n S B A Δ D f tag x e)) steps x p := by
  have h := full_permutation_key_ledger_phase n S B A Δ D f
    (fun _ (_ : Unit) _ _ => ()) (fun tag (_ : Unit) x e => phase tag x e) steps () x p
  simpa only [deterministic_ledger_local_phase] using h
end Keys
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_minor_pairing_decay {L Y B D Ef Eg M : ℝ}
    (hL : 2 ≤ L) (hY : 0 ≤ Y) (hf0 : 0 ≤ Ef) (hg0 : 0 ≤ Eg) (hM0 : 0 ≤ M)
    (hf : Ef ≤ Y*L^B) (hg : Eg ≤ Y*L^B)
    (hM : M ≤ Y*L^(-(2*D+B+2))) :
    Real.sqrt ((L^(-(D+B+1)))^2*Ef+M)*Real.sqrt Eg ≤ Y*L^(-D) := by
  have hLp : 0 < L := by linarith
  have hpower : (L^(-(D+B+1)))^2*(Y*L^B) = Y*L^(-(2*D+B+2)) := by
    calc
      _ = Y*(L^(-(D+B+1))*L^(-(D+B+1))*L^B) := by ring
      _ = _ := by
        rw [← Real.rpow_add hLp, ← Real.rpow_add hLp]
        congr 2
        ring
  have hfirst : (L^(-(D+B+1)))^2*Ef+M ≤ 2*Y*L^(-(2*D+B+2)) := by
    have hh := mul_le_mul_of_nonneg_left hf (sq_nonneg (L^(-(D+B+1))))
    rw [hpower] at hh
    linarith
  have hproduct : ((L^(-(D+B+1)))^2*Ef+M)*Eg ≤
      2*Y^2*L^(-(2*D+2)) := by
    calc
      _ ≤ (2*Y*L^(-(2*D+B+2)))*(Y*L^B) :=
        mul_le_mul hfirst hg hg0 (by positivity)
      _ = 2*Y^2*(L^(-(2*D+B+2))*L^B) := by ring
      _ = _ := by
        rw [← Real.rpow_add hLp]
        congr 2
        ring
  have hsquare : (Y*L^(-D))^2 = Y^2*L^(-2*D) := by
    rw [mul_pow, pow_two (L^(-D)), ← Real.rpow_add hLp]
    congr 2
    ring
  have hsmall : 2*Y^2*L^(-(2*D+2)) ≤ (Y*L^(-D))^2 := by
    rw [hsquare, show -(2*D+2) = -2*D-2 by ring,
      Real.rpow_sub hLp, Real.rpow_two, ← mul_div_assoc]
    apply (div_le_iff₀ (sq_pos_of_pos hLp)).2
    have hsq : 2 ≤ L^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq
      (mul_nonneg (sq_nonneg Y) (Real.rpow_pos_of_pos hLp (-2*D)).le)]
  rw [← Real.sqrt_mul (add_nonneg (mul_nonneg (sq_nonneg _) hf0) hM0)]
  exact (Real.sqrt_le_iff).2 ⟨by positivity, hproduct.trans hsmall⟩
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_character_relative_power_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (B : ℝ) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          candidateCoefficientWindowMass c L q r jStar * L^(-B) := by
  obtain ⟨V, hV, hrest⟩ := exists_candidate_Q_rest_harmonic_upper hc r hr
  obtain ⟨K, hK, J, hlower⟩ :=
    exists_candidate_coefficient_window_mass_lower hc hr hq0 hq1 hcenter
  refine ⟨J, ?_⟩
  filter_upwards [eventually_candidate_character_cancellation hZ hc (B+2), hrest, hlower,
    eventually_candidate_one_marked_mass_ge_one hc hq0 hq1.le,
    eventually_ge_atTop ((16*V)/K), eventually_gt_atTop (0 : ℝ)] with
      L hcancel hrestL hlowerL hPone hlarge hL
  intro jStar hj f hf hfL χ hχ m hm hmL
  have hj0 : 0 < jStar := (Nat.zero_le J).trans_lt hj
  have hP : 0 ≤ candidateOneMarkedHarmonicMass c L q := zero_le_one.trans hPone
  have hQ : 0 ≤ candidateQHarmonicMass c L r jStar := by
    apply tsum_nonneg
    intro n
    exact div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n)
  have hconst : 16*V ≤ K*L := by
    simpa only [mul_comm L K] using (div_le_iff₀ hK).mp hlarge
  have hpowers : L^(-(B+2)) = L^(-B) / L^2 := by
    rw [show -(B+2) = -B - 2 by ring, Real.rpow_sub hL, Real.rpow_two]
  calc
    _ ≤ (16*Real.exp L) * L^(-(B+2)) * candidateOneMarkedHarmonicMass c L q *
        candidateQRestHarmonicMass c L r jStar hr :=
      hcancel q hq0 r jStar hr hj0 f hf hfL χ hχ m hm hmL
    _ ≤ (16*Real.exp L) * L^(-(B+2)) * candidateOneMarkedHarmonicMass c L q *
        (V * candidateQHarmonicMass c L r jStar) :=
      mul_le_mul_of_nonneg_left (hrestL jStar hj0) (by positivity)
    _ = (16*V) * (Real.exp L * candidateOneMarkedHarmonicMass c L q *
        candidateQHarmonicMass c L r jStar * L^(-(B+2))) := by ring
    _ ≤ (K*L) * (Real.exp L * candidateOneMarkedHarmonicMass c L q *
        candidateQHarmonicMass c L r jStar * L^(-(B+2))) :=
      mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = (K * (Real.exp L/L) * candidateOneMarkedHarmonicMass c L q *
        candidateQHarmonicMass c L r jStar) * L^(-B) := by
      rw [hpowers]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (hlowerL jStar hj) (Real.rpow_nonneg hL.le _)
end Bounty
end
section
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_character_exponential_cancellation
    (hZ : PrimitiveZeroFreeHalfPlane) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ), 0 ≤ q →
      ∀ (r jStar : ℕ) (hr : 0 < r), 0 < jStar →
      ∀ (f : ℕ), 0 < f → (f : ℝ) ≤ Real.exp L →
      ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
      ∀ (m : ℕ), m ≠ 0 → (m : ℝ) ≤ Real.exp L →
        ‖∑ u ∈ (arithmeticProductWindow 1 (Real.exp L)).filter (fun u => u.Coprime m),
          (candidateCoefficient c L q r jStar u : ℂ) * χ (u : ZMod f)‖ ≤
          (16*Real.exp L) * Real.exp (-(c/64)*L) * candidateOneMarkedHarmonicMass c L q *
            candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_character_coprime_convolution hc,
    eventually_candidate_Q_character_exponential_cancellation hZ hc,
    eventually_ge_atTop (0 : ℝ)] with L hconv hQ hL
  intro q hq r jStar hr hj f hf hfL χ hχ m hm hmL
  let R : ℝ := candidateQRestHarmonicMass c L r jStar hr
  let C : ℝ := (16*Real.exp L) * Real.exp (-(c/64)*L) * R
  have hR : 0 ≤ R := candidate_Q_rest_harmonic_nonneg c L r jStar hr
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have htest := hconv q r jStar f m χ (fun _ => 1)
  simp only [mul_one] at htest
  rw [htest]
  calc
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        ‖(candidatePWeight c L q a : ℂ) * χ (a : ZMod f) *
          ∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
            (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ (candidateSmallPSet c L (16*Real.exp L + 1)).filter (fun a => a.Coprime m),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum
      intro a ha
      have hWa := candidate_P_weight_nonneg c L hq a
      have ha0 : a ≠ 0 := candidate_small_P_set_nonzero (mem_filter.mp ha).1
      have hi := hQ f hf hfL χ hχ m hm hmL r jStar hr hj a ha0
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hWa]
      calc
        _ ≤ candidatePWeight c L q a *
            ‖∑ n ∈ (arithmeticProductWindow a (Real.exp L)).filter (fun n => n.Coprime m),
              (candidateQWeight c L r jStar n : ℂ) * χ (n : ZMod f)‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_of_le_one_right hWa (χ.norm_le_one _)
        _ ≤ candidatePWeight c L q a *
            (((16*Real.exp L)/(a : ℝ)) * Real.exp (-(c/64)*L) * R) :=
          mul_le_mul_of_nonneg_left hi hWa
        _ = _ := by dsimp only [C]; ring
    _ ≤ ∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        (candidatePWeight c L q a / (a : ℝ)) * C := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro a _ _
      exact mul_nonneg (div_nonneg (candidate_P_weight_nonneg c L hq a) (Nat.cast_nonneg a)) hC
    _ = (∑ a ∈ candidateSmallPSet c L (16*Real.exp L + 1),
        candidatePWeight c L q a / (a : ℝ)) * C := (sum_mul _ _ _).symm
    _ ≤ candidateOneMarkedHarmonicMass c L q * C := by
      apply mul_le_mul_of_nonneg_right _ hC
      exact candidate_full_P_harmonic_sum_le_total (mul_nonneg hc.le hL) hq
    _ = _ := by dsimp only [C, R]; ring
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_zero_factor_two_geometry {c L : ℝ} {r p n : ℕ} {P U : ℝ}
    (hc : 0 < c) (hr : 0 < r)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (hL : 0 ≤ L)
    (hp : p ∈ candidateQBand (c*L) 0)
    (hprod : p*n ∈ arithmeticProductWindow 1 (Real.exp L))
    (hpP : (p : ℝ) ≤ P) (hPp : P ≤ 2*(p : ℝ))
    (hnU : (n : ℝ) ≤ U) (hUn : U ≤ 2*(n : ℝ)) :
    Real.exp (c*L) < P ∧ Real.exp (c*L) < U ∧
      P ≤ 32*Real.exp ((1-c)*L) ∧ U ≤ 32*Real.exp ((1-c)*L) ∧
      P ≤ 32*Real.exp L ∧ U ≤ 32*Real.exp L ∧ P*U ≤ 64*Real.exp L := by
  obtain ⟨hpLo, hnLo, hnHi, hpHi, hpL, hnL, hpn⟩ :=
    candidate_Q_zero_prime_remainder_geometry hc hr hcenter hL hp hprod
  refine ⟨hpLo.trans_le hpP, hnLo.trans_le hnU, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [Real.exp_pos ((1-c)*L)]
  · linarith
  · linarith
  · linarith
  · calc
      P*U ≤ (2*(p : ℝ))*(2*(n : ℝ)) :=
        mul_le_mul hPp hUn ((Nat.cast_nonneg n).trans hnU) (by positivity)
      _ = 4*((p : ℝ)*(n : ℝ)) := by ring
      _ ≤ 64*Real.exp L := by linarith
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_observed_mark_row_intertwines
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (tag : Option (I ⊕ K)) (before after : Fin N → Finset (Fin J))
    (hencode : PhysicalMarkRowEncoding C tag before after)
    (F : PhysicalMarkObservation P ell C →
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV tag
      (fun o => F o ∘ physicalBoundedMarkEncode after) s =
    physicalFullObservedRow C k ω β retention ρ V before after tag F
      (physicalBoundedMarkEncode before s) := by
  cases tag with
  | none =>
    rw [physical_full_observed_permutation_row]
    exact physical_full_transition_phase_reindex before after s.1 s.2.2
      (fun σ x => F (.inl σ) (s.2.1, x))
  | some tag =>
    cases tag with
    | inl j =>
      change before = after at hencode
      subst after
      rw [physical_full_observed_ghost_row]
      exact physical_full_global_ghost_row C k ω β retention ρ V j before s.1 s.2.1 s.2.2
        (fun g => physicalGroupPhaseActivity s.1 g) hV (F (.inr none))
    | inr j =>
      change before = C j ∧ after = C j at hencode
      rcases hencode with ⟨rfl, rfl⟩
      refine (physical_full_all_endpoints_edge_observed_continuation (C j) (k j)
        s.1 s.2.1 s.2.2 hP hdis β ρ V (ω j)
        (fun aux => F (.inr (some ⟨j, aux⟩)))).trans ?_
      unfold physicalFullObservedRow fullMixedObservedRow
      apply sum_congr
      · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
      · intro e _
        change _ = _ * physicalFullGlobalEdgePhase (C j) (k j) s.2.1 (ω j)
          (fun g p => β g p / V g) ρ V (physicalFullMemoryState (C j) s.1 s.2.2) e * _
        rw [physical_full_global_edge_phase_encode]
        rfl
end Physical
end Bounty
end
section
namespace Bounty
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_grouped_block_bound_of_free_tuple_estimates {G : Type*} [Fintype G] [DecidableEq G]
    {I : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (P : G → Finset ℕ) (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hP : ∀ g p, p ∈ P g → 0 < p)
    (hmass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (probes tails : ∀ g, Finset (I g)) (hpt : ∀ g, Disjoint (probes g) (tails g))
    (m ell : ℕ) (hm : 0 < m) (hp : ∀ g, (probes g).card = m) (ht : ∀ g, (tails g).card = ell)
    (s t : Finset G) (hst : Disjoint s t) (active : Finset (Sigma I))
    (hactive : activeᶜ = univ.sigma tails)
    (Q : ℕ) (h : ℝ) (keptA keptB : Finset (Sigma I) → Finset ℤ) (ζ Θ : ℝ)
    (f g : (∀ g, I g → P g) → ℂ)
    (hf : ∀ a, finiteGroupSlotSymmetric a f) (hg : ∀ a, finiteGroupSlotSymmetric a g)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hfree : ∀ A ∈ cleanNonemptySubsets (s.sigma probes),
      ∀ B ∈ cleanNonemptySubsets (t.sigma probes), ∀ α : ℝ,
      ∀ (u : (∀ i : A, P i.1.1) → ℂ) (v : (∀ i : B, P i.1.1) → ℂ),
      ‖finiteTwoKernelPairingError
        (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1.1) (fun i => V i.1.1)))
        (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1.1) (fun i => V i.1.1)))
        (primeProductIdealKernel (fun i : A => P i.1.1) (fun i => V i.1.1) Q h (keptA A))
        (primeProductIdealKernel (fun i : B => P i.1.1) (fun i => V i.1.1) Q h (keptB B))
        (fun a b => Complex.exp (Complex.I *
          (ζ * Real.log (((∏ i : A, (a i).val : ℕ) : ℝ) * (∏ i : B, (b i).val : ℕ)) +
            2 * Real.pi * (α * (((∏ i : A, (a i).val : ℕ) : ℝ) *
              (∏ i : B, (b i).val : ℕ))) : ℝ))) u v‖ ≤
        ε * Real.sqrt (finiteWeightedEnergy
          (finiteProductWeight (physicalLabelLaw (P := fun i : A => P i.1.1) (fun i => V i.1.1))) u) *
        Real.sqrt (finiteWeightedEnergy
          (finiteProductWeight (physicalLabelLaw (P := fun i : B => P i.1.1) (fun i => V i.1.1))) v)) :
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f) (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (s.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h keptA keptB ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f) (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((s.sigma probes).card + (t.sigma probes).card) * ε) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  have hsubset (r : Finset G) : r.sigma probes ⊆ active := by
    intro a ha
    by_contra hn
    have ht0 : a ∈ univ.sigma tails := hactive ▸ mem_compl.mpr hn
    exact disjoint_left.mp (hpt a.1) (mem_sigma.mp ha).2 (mem_sigma.mp ht0).2
  have hdis : Disjoint (s.sigma probes) (t.sigma probes) := by
    apply disjoint_left.mpr
    intro a ha hb
    exact disjoint_left.mp hst (mem_sigma.mp ha).1 (mem_sigma.mp hb).1
  apply prime_asymmetric_grouped_block_bound P V hV hP hmass probes tails hpt
    m ell hm hp ht s t hst active Q h keptA keptB ζ Θ f g hf hg ε hε
  intro S hS T hT A hA B hB
  have hAA : A ⊆ s.sigma probes \ S := ((clean_mem_nonempty_subsets _ _).mp hA).2
  have hBB : B ⊆ t.sigma probes \ T := ((clean_mem_nonempty_subsets _ _).mp hB).2
  have hAU : A ∈ cleanNonemptySubsets (s.sigma probes) :=
    clean_nonempty_subsets_mono sdiff_subset hA
  have hBV : B ∈ cleanNonemptySubsets (t.sigma probes) :=
    clean_nonempty_subsets_mono sdiff_subset hB
  have he := prime_admissible_component_error_le (fun a : Sigma I => P a.1)
    (fun a => V a.1) (fun a => hV a.1) (fun a p hp => hP a.1 p hp) (fun a => hmass a.1)
    active (s.sigma probes) (t.sigma probes) S T A B (hsubset s) (hsubset t) hdis hAA hBB
    Q h keptA keptB ζ Θ (finiteGroupFlattenFunction f) (finiteGroupFlattenFunction g)
    ε hε (hfree A hAU B hBV)
  simp only [hactive, finiteGroupedTailTest] at he ⊢
  convert he using 1 <;> congr 1
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_observed_selected_permutation_state
    (σ : PhysicalPermutations (Fin N) J ell)
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV none
      (fun o t => if o = .inl σ then F t else 0) s =
      ((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) *
        F (physicalPermuteLabels σ s.1, s.2) := by
  simp [physicalObservedMarkRow, mul_ite]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_observed_selected_permutation
    (σ : PhysicalPermutations (Fin N) J ell)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalObservedMarkRow C k ω β retention ρ V hV none
      (fun o t => if o = .inl σ then F (physicalMarkRawReadout t) else 0) s =
      ((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) *
        F (physicalMarkRawReadout s) := by
  simp [physicalObservedMarkRow, mul_ite]
  rfl
end Physical
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def pairSieveBadEvent (rough banned : ℕ → Bool) (v : ℕ × ℕ) (p : ℕ) : Prop :=
  (rough p = true ∧ (v.1*v.2) % p = 0) ∨ (banned p = true ∧ (v.1*v.2) % p = 1 % p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveBaseBox (A B C D m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.product (Ioc A B) (Ioc C D)).filter (fun v => (v.1*v.2) % m = 1 % m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveIntersection (A B C D m : ℕ) (P : Finset ℕ)
    (rough banned : ℕ → Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (pairSieveBaseBox A B C D m).filter
    (fun v => ∀ p ∈ P, pairSieveBadEvent rough banned v p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_pair_sieve_intersection_error (A B C D m : ℕ) [NeZero m]
    (hAB : A ≤ B) (hCD : C ≤ D) (P : Finset ℕ) (rough banned : ℕ → Bool)
    (hP : ∀ p ∈ P, p.Prime) (hPm : ∀ p ∈ P, ¬p ∣ m) :
    |((pairSieveIntersection A B C D m P rough banned).card : ℝ) -
      (((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
        ∏ p ∈ P, pairSieveDensity p (rough p) (banned p)| ≤
      (m : ℝ)*((∏ p ∈ P, p : ℕ) : ℝ)^2 +
        (((B : ℝ)-A)+((D : ℝ)-C))*((∏ p ∈ P, p : ℕ) : ℝ) := by
  classical
  let d := ∏ p ∈ P, p
  let N := m*d
  let R := natPairSieveResidues m (natPairBaseResidues m) P
    (fun p => natPairBadResidues p (rough p) (banned p))
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hd : 0 < d := prod_pos (fun p hp => (hP p hp).pos)
  have hN : 0 < N := mul_pos hm hd
  have hset : (pairSieveBaseBox A B C D m).filter
        (fun v => ∀ p ∈ P, pairSieveBadEvent rough banned v p) =
      (Finset.product (Ioc A B) (Ioc C D)).filter (fun v : ℕ × ℕ => (v.1 % N, v.2 % N) ∈ R) := by
    rw [pairSieveBaseBox, filter_filter]
    apply filter_congr
    intro v _
    rw [nat_pair_sieve_residues_mod m (natPairBaseResidues m) P
      (fun p => natPairBadResidues p (rough p) (banned p)) hN v,
      nat_pair_base_mod_iff m hm]
    apply and_congr_right
    intro _
    apply forall_congr'
    intro p
    apply imp_congr_right
    intro hp
    exact (nat_pair_bad_mod_iff p (hP p hp).pos (rough p) (banned p) v.1 v.2).symm
  have hcount := interval_allowed_nat_residue_pairs_error A B C D N hN R
    (fun _ hv => nat_pair_sieve_residues_bounds m (natPairBaseResidues m) P _ hv) hAB hCD
  have hNcast : (N : ℝ) = (m : ℝ) * ∏ p ∈ P, (p : ℝ) := by simp only [N, d, Nat.cast_mul, Nat.cast_prod]
  have hdensity := actual_pair_sieve_residue_density m P rough banned hP hPm
  change (R.card : ℝ) / ((m : ℝ) * ∏ p ∈ P, (p : ℝ))^2 = _ at hdensity
  have hmean : (R.card : ℝ) * ((((B : ℝ)-A)/N) * (((D : ℝ)-C)/N)) =
      (((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
        ∏ p ∈ P, pairSieveDensity p (rough p) (banned p) := by
    calc
      _ = ((B : ℝ)-A)*((D : ℝ)-C)*((R.card : ℝ)/(N : ℝ)^2) := by ring
      _ = _ := by rw [hNcast, hdensity]; ring
  rw [hmean] at hcount
  rw [pairSieveIntersection, hset]
  apply hcount.trans
  have hR : (R.card : ℝ) ≤ (m : ℝ)*(d : ℝ)^2 := by
    exact_mod_cast actual_pair_sieve_residue_card_le m P rough banned hP hPm
  have hx : 0 ≤ (B : ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hy : 0 ≤ (D : ℝ)-C := sub_nonneg.mpr (Nat.cast_le.mpr hCD)
  simpa only [N, Nat.cast_mul] using
    pair_lattice_crude_error (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hd) hx hy hR
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mark_raw_extension_eq_of_total_cutoff
    {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    (R : PhysicalMarkLists P J ell)
    (F : PhysicalBoundedMarkState P J ell B → ℂ)
    (G : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (hzero : ∀ s, B < globalBirthJointLength s → G s = 0)
    (hreadout : ∀ s, s.1 = R → F s = G (physicalMarkRawReadout s)) :
    physicalMarkRawExtension F R = G := by
  funext s
  unfold physicalMarkRawExtension
  by_cases hs : ∀ g, (s g).2.1 ≤ B
  · rw [dif_pos hs]
    exact hreadout
      (R, (fun g => (s g).1),
        fun g => ⟨⟨(s g).2.1, Nat.lt_succ_of_le (hs g)⟩, (s g).2.2⟩) rfl
  · rw [dif_neg hs]
    symm
    apply hzero
    by_contra htotal
    apply hs
    intro g
    exact (global_birth_joint_local_length_le_total s g).trans (Nat.le_of_not_gt htotal)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  [∀ g, DecidableEq (P g)] (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerTaggedImage
    (s : FullMixedLedgerState n (M := M) B) : Finset ((g : Fin N) × P g) :=
  univ.biUnion (fullMixedLedgerGroupImage n B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLedgerPriorBirths (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) :
    Finset ((g : Fin N) × P g) :=
  univ.biUnion fun a : FullMixedBirthAddress S B steps => if a.1.val < cut then
    (fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a).toFinset else ∅
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_full_mixed_ledger_tagged (x : FullMixedLedgerState n (M := M) B)
    (z : (g : Fin N) × P g) :
    z ∈ fullMixedLedgerTaggedImage n B x ↔ z.2 ∈ x.1 z.1 := by
  rcases z with ⟨g, z⟩
  simp only [fullMixedLedgerTaggedImage, fullMixedLedgerGroupImage, mem_biUnion,
    mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨h, y, hy, hzy⟩
    cases hzy
    exact hy
  · intro hz
    exact ⟨g, z, hz, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_full_mixed_ledger_prior_births (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) (z : (g : Fin N) × P g) :
    z ∈ fullMixedLedgerPriorBirths n S B A Δ D steps x p cut ↔
      ∃ a : FullMixedBirthAddress S B steps, a.1.val < cut ∧
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z := by
  simp only [fullMixedLedgerPriorBirths, mem_biUnion, mem_univ, true_and]
  apply exists_congr
  intro a
  split_ifs <;> simp_all only [Option.mem_toFinset, Option.mem_def,
    Finset.notMem_empty, false_and, true_and, iff_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_prior_births_eq_groups (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x) (cut : ℕ) :
    fullMixedLedgerPriorBirths n S B A Δ D steps x p cut =
      univ.biUnion (fullMixedLedgerPriorGroupBirths n S B A Δ D steps x p cut) := by
  ext z
  rw [mem_full_mixed_ledger_prior_births]
  simp only [mem_biUnion, mem_univ, true_and, mem_full_mixed_prior_group_births]
  constructor
  · rintro ⟨⟨j, g, b⟩, hj, hb⟩
    exact ⟨g, j, hj, b, hb⟩
  · rintro ⟨g, j, hj, b, hb⟩
    exact ⟨⟨j, g, b⟩, hj, hb⟩
variable (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_tagged_union_before (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (hx : FullMixedLedgerCovers n B x)
    (hp : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps x p ≠ 0) (i : Fin steps.length) :
    fullMixedLedgerTaggedImage n B
      (finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p i).1 =
      fullMixedLedgerTaggedImage n B x ∪
        fullMixedLedgerPriorBirths n S B A Δ D steps x p i.val := by
  have hw := finite_event_path_occurrence_weight_ne_zero _ _ _ steps x p hp
  simp only [fullMixedLedgerTaggedImage, full_mixed_ledger_prior_births_eq_groups]
  ext z
  simp only [mem_biUnion, mem_univ, true_and, mem_union]
  have hg := fun g => full_mixed_ledger_group_union_before n S B A Δ D ω μ q ρ V
    steps x p hx hw i g
  simp_rw [hg, mem_union, exists_or]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_ledger_mem_before (steps : List (Option (J ⊕ K)))
    (x : FullMixedLedgerState n (M := M) B)
    (p : FullMixedLedgerPath n S B A Δ D steps x)
    (hx : FullMixedLedgerCovers n B x)
    (hp : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps x p ≠ 0) (i : Fin steps.length) (g : Fin N) (r : P g) :
    r ∈ (finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p i).1.1 g ↔
      r ∈ x.1 g ∨ ∃ a : FullMixedBirthAddress S B steps, a.1.val < i.val ∧
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some ⟨g, r⟩ := by
  have h := congrArg (fun H => (⟨g, r⟩ : (h : Fin N) × P h) ∈ H)
    (full_mixed_ledger_tagged_union_before n S B A Δ D ω μ q ρ V steps x p hx hp i)
  simpa only [mem_full_mixed_ledger_tagged, mem_union,
    mem_full_mixed_ledger_prior_births, eq_iff_iff] using h
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_one_le {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} {v : ℝ} (hv : 1 ≤ v)
    (s : ProductBoundedOrderedState P Z M B) : 1 ≤ productLengthLyapunov v s := by
  rw [productLengthLyapunov_eq_total]
  exact one_le_pow₀ hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem productLengthLyapunov_empty {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} (v : ℝ)
    (s : ProductBoundedOrderedState P Z M B) (hs : productTotalMemory s = 0) :
    productLengthLyapunov v s = 1 := by
  rw [productLengthLyapunov_eq_total, hs, pow_zero]
section Root
variable {J K G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : G → ℝ)
end Root
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeCellProxy (L S Y : ℝ) (n : ℕ) : ℝ :=
  if n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) then
    primeCellProxyCoefficient L S Y else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_proxy_nonneg (L S Y : ℝ) (n : ℕ) :
    0 ≤ primeCellProxy L S Y n := by
  unfold primeCellProxy primeCellProxyCoefficient
  split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_proxy_ne_zero_mem {L S Y : ℝ} {n : ℕ}
    (h : primeCellProxy L S Y n ≠ 0) :
    n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) := by
  by_contra hn
  exact h (by simp only [primeCellProxy, if_neg hn])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_proxy_avoids_small_primes {L S Y : ℝ} {n : ℕ}
    (h : primeCellProxy L S Y n ≠ 0) :
    ∀ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), ¬p ∣ n := by
  intro p hp hpn
  have hn := prime_cell_proxy_ne_zero_mem h
  have hpp : p.Prime := (mem_filter.mp hp).2
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨hpp, hpn, (roughBand_pos hn).ne'⟩
  have hlarge := (mem_filter.mp hn).2 p hpf
  have hsmall : (p : ℝ) ≤ Real.exp (Real.sqrt L) :=
    (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
      (Nat.floor_le (Real.exp_pos _).le)
  exact (not_lt_of_ge hsmall) hlarge
section
variable
  {L S Y : ℝ}
  (hR : 0 < (roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card)
include L S Y hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_proxy_count_match  :
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊, primeCellProxy L S Y n) =
      ((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) := by
  classical
  have hsubset : roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) ⊆
      Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊ := fun _ hn => (mem_filter.mp hn).1
  rw [← sum_subset hsubset (fun n _ hn => by simp only [primeCellProxy, if_neg hn])]
  trans ∑ _n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)),
    primeCellProxyCoefficient L S Y
  · exact sum_congr rfl (fun n hn => by simp only [primeCellProxy, if_pos hn])
  simp only [sum_const, nsmul_eq_mul]
  unfold primeCellProxyCoefficient
  have hcard : ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr hR).ne'
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_cell_proxy_full_cell_zero_sum  :
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊,
      ((if n.Prime then 1 else 0 : ℝ)-primeCellProxy L S Y n)) = 0 := by
  classical
  rw [sum_sub_distrib, prime_cell_proxy_count_match hR, sum_boole]
  exact sub_self _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_cell_proxy_uniform_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp (a*L) ≤ Y → ∀ n : ℕ,
        0 ≤ primeCellProxy L S Y n ∧ primeCellProxy L S Y n ≤ 1 ∧
        primeCellProxy L S Y n ≤
          C/(L*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))) := by
  obtain ⟨C, hC, hbound⟩ := exists_prime_cell_proxy_bound ha
  refine ⟨C, hC, ?_⟩
  intro S
  filter_upwards [hbound S, eventually_gt_atTop (0 : ℝ)] with L hb hL
  intro Y hY n
  have hV : 0 < ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)) :=
    finite_prime_avoidance_product_pos _ (fun _ hp => (mem_filter.mp hp).2)
  unfold primeCellProxy
  split
  · exact hb Y hY
  · exact ⟨le_rfl, zero_le_one, by positivity⟩
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryInitialEventAction {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (F : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C) →
      PhysicalAuxLabels P C → G → ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (x : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) : ℂ :=
  let source := (cleanFullMemoryEquiv P J ell B x).2.2.1
  let c := (productActiveMemorySplit (cleanFullSharedSlots C) B x).1
  let s := (productActiveMemorySplit (cleanFullSharedSlots C) B x).2
  let δ := fun c aux (_ : G) => -cleanFullSharedStep (P := P) (ell := ell) k C c aux d
  let Ψ := fun c aux (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) =>
    if repeatedBigAuxAvoids C aux source ∧
        repeatedBigAuxAvoids C aux (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) then
      K source (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) aux *
        physicalPhase ζ (cleanFullSharedD C c aux) *
        physicalReturnPhase θ (cleanFullSharedStep k C c aux d) *
        physicalPhase ζ (physicalSharedProduct d) else 0
  ∑ e : FullActiveEdgeEvent (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D x,
    (fullActiveEdgeEventWeight (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D (fun _ aux => physicalAuxMass V C aux)
      (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V x e : ℂ) *
    (if (∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅) ∧
        (∀ g i, (e.2 g).2.2.2 i ∉ F g) then
      Ψ c e.1 (fun g => (unrestrictedJointEventTarget (fun g (q : P g) => q.val)
        (δ c e.1) (D c e.1) (fun g => (cleanFullSharedSlots C g)ᶜ.card) B s e.2 g).1)
      else 0) *
    f (fullActiveEdgeEventTarget (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D x e)
      (physicalTranslateResidues rs (cleanFullSharedStep k C c e.1 d))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_initial_event_action {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (F : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C) →
      PhysicalAuxLabels P C → G → ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
 :
    cleanFullMemoryInitialEventAction F V b C ζ θ ρ k D K d f =
      cleanFullMemoryEventAction V b C ζ θ ρ k D (cleanInitialBirthKernel F C K) d f := by
  funext x rs
  let source := (cleanFullMemoryEquiv P J ell B x).2.2.1
  let c := (productActiveMemorySplit (cleanFullSharedSlots C) B x).1
  let s := (productActiveMemorySplit (cleanFullSharedSlots C) B x).2
  let δ := fun c aux (_ : G) => -cleanFullSharedStep (P := P) (ell := ell) k C c aux d
  unfold cleanFullMemoryInitialEventAction cleanFullMemoryEventAction
  apply sum_congr rfl
  intro e _
  by_cases he : ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅
  · have hi := clean_initial_birth_allowed_event_target F C (δ c e.1) (D c e.1) source s e.2 he
    by_cases hF : ∀ g i, (e.2 g).2.2.2 i ∉ F g
    · have ha := hi.mpr hF
      dsimp only [source, c, s, δ] at ha
      rw [if_pos ⟨he, hF⟩, if_pos he]
      simp only [cleanInitialBirthKernel]
      rw [if_pos ha]
    · have ha := mt hi.mp hF
      dsimp only [source, c, s, δ] at ha
      rw [if_neg (not_and_of_not_right _ hF), if_pos he]
      simp only [cleanInitialBirthKernel]
      rw [if_neg ha]
      simp only [zero_mul, mul_zero, ite_self]
  · rw [if_neg (not_and_of_not_left _ he), if_neg he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryInitialPatternEventAction {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (F : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (x : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) : ℂ :=
  ∑ i, cleanFullMemoryInitialEventAction F V b (C i) ζ θ ρ k (D i) (K i) d f x rs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_initial_pattern_event_action {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (F : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
 :
    cleanFullMemoryInitialPatternEventAction F V b C ζ θ ρ k D K d f =
      cleanFullMemoryPatternEventAction V b C ζ θ ρ k D
        (fun i => cleanInitialBirthKernel F (C i) (K i)) d f := by
  funext x rs
  unfold cleanFullMemoryInitialPatternEventAction cleanFullMemoryPatternEventAction
  apply sum_congr rfl
  intro i _
  exact congrFun (congrFun (clean_full_memory_initial_event_action F V b (C i) ζ θ ρ k
    (D i) (K i) d f) x) rs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_initial_projected_action {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (F : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    cleanFullMemoryActiveMap (cleanFullMemoryInitialPatternEventAction F V b C ζ θ ρ k D K d
      (cleanFullMemoryActiveMap f)) =
      cleanFullMemoryCutoff (cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction
        V b C ζ θ ρ k (fun i => cleanInitialBirthKernel F (C i) (K i)) d
        (cleanFullMemoryActiveMap (cleanFullMemoryCutoff f)))) := by
  rw [clean_full_memory_initial_pattern_event_action]
  exact clean_full_memory_projected_event_action V b C ζ θ ρ k D
    (fun i => cleanInitialBirthKernel F (C i) (K i)) d f hf
end Bounty
end
section
open Finset Classical
namespace Bounty
section Row
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Row
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
section Ghost
variable (j : J) (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s
        ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)))
end Ghost
section Edge
variable (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s
        ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩)))
end Edge
end Full
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exponential_rough_test_mellin_bound (hZ : PrimitiveZeroFreeHalfPlane)
    {γ C T : ℝ} (hγ : 0 < γ) (hC : 0 < C) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ, 1 ≤ U → 0 ≤ V → V ≤ Real.exp (C*L) →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ v : ℝ, |v| ≤ L^T →
        ‖∑ n ∈ roughBand U V (Real.exp (γ*L)),
          harmonicMellinWeight v n*χ (n : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  filter_upwards [eventually_prime_mellin_band_power_bound hZ hγ hC hT (Bsave+2),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (C+2)] with L hprime hL1 hLc
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro U V hU hV hVmax r hr hrT χ hχ v hv
  by_cases hV1 : 1 ≤ V
  swap
  · have hVU : V ≤ U := by linarith
    simp only [roughBand, Ioc_eq_empty_of_le (Nat.floor_le_floor hVU), filter_empty, sum_empty, norm_zero]
    positivity
  let z := Real.exp (γ*L)
  let w := fun n : ℕ => harmonicMellinWeight v n*χ (n : ZMod r)
  have hwprod : ∀ p m : ℕ, 0 < p → 0 < m → w (p*m) = w p*w m := by
    intro p m hp hm
    dsimp [w]
    rw [Nat.cast_mul, harmonic_mellin_weight_mul v (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr hm),
      Nat.cast_mul, map_mul]
    ring
  have hwnorm : ∀ m : ℕ, 0 < m → ‖w m‖ ≤ 1/(m : ℝ) := by
    intro m hm
    dsimp [w]
    rw [norm_mul, norm_harmonic_mellin_weight v (Nat.cast_pos.mpr hm)]
    exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)
  have hfirst : ‖∑ p ∈ primeBand (max U z) V, w p‖ ≤ L^(-(Bsave+2)) :=
    hprime _ V (le_max_right _ _) hV hVmax r hr hrT χ hχ v hv
  have hinner : ∀ m ∈ roughBand 1 V z,
      ‖∑ p ∈ (primeBand z (m.minFac : ℝ)).filter
        (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V), w (p*m)‖ ≤
          (1/(m : ℝ))*L^(-(Bsave+2)) := by
    intro m hm
    have hm0 := roughBand_pos hm
    have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm0
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    let P := (primeBand z (m.minFac : ℝ)).filter
      (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V)
    have hsum : (∑ p ∈ P, w (p*m)) = (∑ p ∈ P, w p)*w m := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      exact hwprod p m ((mem_filter.mp (mem_filter.mp hp).1).2.pos) hm0
    have hPbound : ‖∑ p ∈ P, w p‖ ≤ L^(-(Bsave+2)) := by
      dsimp [P]
      rw [primeBand_product_interval (Real.exp_pos _).le (Nat.cast_nonneg _) hmR (by linarith) hV]
      apply hprime _ _ (le_max_left _ _) (le_min (Nat.cast_nonneg _) (div_nonneg hV hmR.le))
        _ r hr hrT χ hχ v hv
      exact (min_le_right _ _).trans ((div_le_self hV hm1).trans hVmax)
    change ‖∑ p ∈ P, w (p*m)‖ ≤ _
    rw [hsum, norm_mul]
    have hmul := mul_le_mul hPbound (hwnorm m hm0) (norm_nonneg _) (by positivity)
    exact hmul.trans_eq (mul_comm _ _)
  have hlogV : Real.log V ≤ C*L := by
    simpa only [Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le hV1) hVmax
  have hmass : (∑ m ∈ roughBand 1 V z, 1/(m : ℝ)) ≤ 1+C*L :=
    (roughBandHarmonic_le_log hV1).trans (add_le_add le_rfl hlogV)
  have hscale : 2+C*L ≤ L^2 := by
    have hh := mul_le_mul_of_nonneg_right hLc hL.le
    nlinarith
  change ‖∑ n ∈ roughBand U V z, w n‖ ≤ _
  rw [weighted_rough_band_cofactor_identity hU hV (Real.exp_pos _).le w]
  calc
    _ ≤ ‖∑ p ∈ primeBand (max U z) V, w p‖+
        ‖∑ m ∈ roughBand 1 V z,
          ∑ p ∈ (primeBand z (m.minFac : ℝ)).filter
            (fun p : ℕ => U < (m : ℝ)*(p : ℝ) ∧ (m : ℝ)*(p : ℝ) ≤ V), w (p*m)‖ := norm_add_le _ _
    _ ≤ L^(-(Bsave+2))+∑ m ∈ roughBand 1 V z, (1/(m : ℝ))*L^(-(Bsave+2)) := by
      apply add_le_add hfirst
      exact (norm_sum_le _ _).trans (sum_le_sum hinner)
    _ = (1+∑ m ∈ roughBand 1 V z, 1/(m : ℝ))*L^(-(Bsave+2)) := by rw [← sum_mul]; ring
    _ ≤ (2+C*L)*L^(-(Bsave+2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith
    _ ≤ L^2*L^(-(Bsave+2)) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      congr 1
      norm_num
end Bounty
end
section
namespace Bounty
section Order
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
    [Fintype (FullMixedEventBirthCoordinate n S B A Δ D (steps.get u) s e)]
end Order
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s) (u : Fin steps.length)
    [Fintype (FullMixedEventBirthCoordinate n S B A Δ D (steps.get u)
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).1
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).2)]
end Path
end Bounty
end
section
namespace Bounty
section Tagged
variable {J K : Type*} {N : ℕ} {M : Fin N → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedTaggedOccurrenceEmbedding :
    FullMixedLocalBirthAddress S B tag ↪ Fin (Fintype.card (FullMixedBirthAddress S B steps)) :=
  (Equiv.cast (congrArg (FullMixedLocalBirthAddress S B) htag.symm)).toEmbedding.trans
    (fullMixedOccurrenceAddressEmbedding S B steps u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_tagged_occurrence_owner (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedBirthOwner S B steps (fullMixedBirthOrder S B steps
      (fullMixedTaggedOccurrenceEmbedding S B steps u tag htag a)) = u :=
  full_mixed_occurrence_address_owner S B steps u _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_tagged_occurrence_group (a : FullMixedLocalBirthAddress S B tag) :
    (fullMixedBirthOrder S B steps
      (fullMixedTaggedOccurrenceEmbedding S B steps u tag htag a)).2.1 = a.1 := by
  subst tag
  change (fullMixedBirthOrder S B steps ((fullMixedBirthOrder S B steps).symm ⟨u, a⟩)).2.1 = a.1
  rw [Equiv.apply_symm_apply]
end Tagged
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedTaggedOwnerEvent : FullPermutationMixedEvent n S B A Δ D (steps.get u) s :=
  cast (congrArg (fun tag => FullPermutationMixedEvent n S B A Δ D tag s) htag.symm) e
end Path
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {A G R : Type*} [Fintype A] [Fintype G] [Fintype R] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : A → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ) (π : A → ℝ) (τ : A → R ≃ R)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_path_mass_subtype_factors {G : Type*} {J : ℕ}
    (V : G → ℝ) (groups : Finset G) (C : ℕ → G → Finset (Fin J)) (ell n : ℕ) :
    physicalGroupPathMass V groups C ell n =
      physicalStateMass (fun g : {g // g ∈ groups} => V g.val) J ell *
        ∏ j ∈ range n, physicalCompletionMass (fun g : {g // g ∈ groups} => V g.val)
          (fun g => C j g.val) ell := by
  rw [physical_group_path_mass_factors]
  congr 1
  · exact prod_subtype groups (fun _ => Iff.rfl) _
  · apply prod_congr rfl
    intro j hj
    exact prod_subtype groups (fun _ => Iff.rfl) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_fixed_path_factor
    {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (small : Finset G) (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (n : ℕ) :
    (physicalGroupPathMass V small (fun j => C (a j).2.2.1.val) ell n : ℂ) *
      physicalMemoryWalkScalar V patterns C ζ K a L n =
    (physicalStateMass (fun g : {g // g ∈ small} => V g.val) J ell : ℂ) *
      physicalBareWalkScalar (fun g : {g // g ∈ small} => V g.val) patterns
        (fun i g => C i g.val) (fun _ _ => 0) (fun _ _ _ _ _ => 1)
        (fun j => physicalRestrictedEdge (fun g => g ∈ small) patterns C (a j))
        (fun j g => L j g.val) n *
      ∏ j ∈ range n, physicalMemoryLabeledScalar (fun g : {g // g ∉ small} => V g.val)
        patterns (fun i g => C i g.val) (fun _ => 0)
        (physicalFixedEdgeBigCoefficient (fun g => g ∈ small) patterns C
          (ζ (n - 1 - j)) (K (n - 1 - j)) (a j) (L j) (L (j + 1)))
        (physicalRestrictedEdge (fun g => g ∉ small) patterns C (a j))
        (fun g => L j g.val) (fun g => L (j + 1) g.val) := by
  rw [physical_group_path_mass_subtype_factors]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, physicalMemoryWalkScalar,
    physicalBareWalkScalar]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  have h := physical_partial_memory_labeled_group_factor (fun g => g ∈ small)
    V patterns C (ζ (n - 1 - j)) (K (n - 1 - j)) (a j) (L j) (L (j + 1))
  convert h using 1 <;> congr!
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def birthForestStageSupport {N L : ℕ} (owner : Fin N → Fin L) (u : Fin L)
    (performed : Fin N → Prop) (code : BirthForestCode N) : Prop :=
  ∀ i, owner i = u → ∀ p, code i = some p →
    performed (birthForestParentEmbedding i p) ∧ performed i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_stage_support_iff {N L : ℕ} {α : Type*}
    (owner : Fin N → Fin L) (u : Fin L) (performed : Fin N → Prop)
    (values : Fin N → Option α) (code : BirthForestCode N)
    (hperformed : ∀ i, performed i ↔ (values i).isSome = true) :
    birthForestStageCondition owner u values code ↔
      birthForestStageSupport owner u performed code ∧
        ∀ i, owner i = u → ∀ p, code i = some p → values i = values (birthForestParentEmbedding i p) := by
  constructor
  · intro h
    constructor
    · intro i hi p hp
      have hc := h i hi
      rw [hp] at hc
      exact ⟨(hperformed _).mpr hc.1, (hperformed _).mpr hc.2.1⟩
    · intro i hi p hp
      have hc := h i hi
      rw [hp] at hc
      exact hc.2.2.symm
  · rintro ⟨hs, he⟩ i hi
    cases hc : code i with
    | none => trivial
    | some p =>
      exact ⟨(hperformed _).mp (hs i hi p hc).1,
        (hperformed _).mp (hs i hi p hc).2, (he i hi p hc).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_stage_support_children {N L : ℕ}
    (owner : Fin N → Fin L) (u : Fin L) (performed : Fin N → Prop) (code : BirthForestCode N)
    (h : birthForestStageSupport owner u performed code) :
    ∀ i, owner i = u → code i ≠ none → performed i := by
  intro i hi hc
  cases hp : code i with
  | none => exact False.elim (hc hp)
  | some p => exact (h i hi p hp).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_stage_support_forest_iff {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (code : BirthForestCode N) (values history : Fin N → Option α)
    (localValues : Fin m → α)
    (hperformed : ∀ i, performed i ↔ (values i).isSome = true)
    (hlocal : ∀ j, values (embed j) = some (localValues j))
    (hpast : ∀ i, owner i < u → values i = history i) :
    birthForestStageCondition owner u values code ↔
      birthForestStageSupport owner u performed code ∧
        birthForestEqualValues (restrictedBirthCode embed code) localValues ∧
          birthLabelsAnchored (fun j => (restrictedBirthAnchors embed code history j).join) localValues := by
  rw [birth_forest_stage_support_iff owner u performed values code hperformed]
  apply and_congr_right
  intro hs
  apply owner_optional_forest_past_iff embed hstrict owner hmono u howner performed hcover
    code values history localValues hlocal (birth_forest_stage_support_children owner u performed code hs)
    (fun j p hp => (hs (embed j) (howner j) p hp).1) _ hpast
  intro i hi hn
  have hv := (hperformed i).mp hi
  rw [hn] at hv
  cases hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_join_selected_iff {N m : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (code : BirthForestCode N) (history : Fin N → Option α)
    (hvalid : ∀ j, restrictedBirthAnchors embed code history j ≠ some none) (j : Fin m) :
    (restrictedBirthCode embed code j ≠ none ∨
      (restrictedBirthAnchors embed code history j).join ≠ none) ↔ code (embed j) ≠ none := by
  have ha : (restrictedBirthAnchors embed code history j).join ≠ none ↔
      restrictedBirthAnchors embed code history j ≠ none := by
    cases he : restrictedBirthAnchors embed code history j with
    | none => simp only [Option.join_none, ne_eq, not_true_eq_false]
    | some a =>
      cases a with
      | none => exact False.elim (hvalid j he)
      | some a => simp
  rw [ha]
  exact restricted_birth_selected_iff embed code history j
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_normalized_prime_cell_error {a S ε : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ w : ℝ, a ≤ w →
      |normalizedPrimeCellCount L S (exp (w*L))-1/w| ≤ ε := by
  filter_upwards [eventually_ordinary_prime_logarithmic_cell_relative_error
    ha hS (mul_pos hε ha), eventually_gt_atTop (0 : ℝ)] with L hraw hL
  intro w hw
  have hw0 : 0 < w := ha.trans_le hw
  have hscale := logarithmic_cell_count_scale_pos (S := S) hL (exp_pos (w*L))
  have hmain : (((exp (L^(-S))-1)*exp (w*L))/log (exp (w*L))) /
      logarithmicCellCountScale L S (exp (w*L)) = 1/w := by
    rw [log_exp]
    have hexp : exp (L^(-S))-1 ≠ 0 :=
      (sub_pos.mpr (one_lt_exp_iff.mpr (rpow_pos_of_pos hL _))).ne'
    unfold logarithmicCellCountScale
    field_simp [hL.ne', hw0.ne', hexp]
  have hh := hraw (exp (w*L)) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw hL.le))
  calc
    _ = |((primeBand (exp (w*L)) (exp (L^(-S))*exp (w*L))).card : ℝ) -
          ((exp (L^(-S))-1)*exp (w*L))/log (exp (w*L))| /
          logarithmicCellCountScale L S (exp (w*L)) := by
      unfold normalizedPrimeCellCount
      rw [← hmain, ← sub_div, abs_div, abs_of_pos hscale]
    _ ≤ (ε*a) * ((((exp (L^(-S))-1)*exp (w*L))/log (exp (w*L))) /
          logarithmicCellCountScale L S (exp (w*L))) := by
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hh hscale.le
    _ = ε*(a/w) := by rw [hmain]; ring
    _ ≤ ε := by
      apply mul_le_of_le_one_right hε.le
      exact (div_le_one hw0).mpr hw
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigEligible
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) : Prop :=
  ∃ g, (unrestrictedResidueEligible (n g)
    (Δ (physicalSharedPrefix s.1.2) (productActiveMemorySplit shared B s.2).1 g)
    (D (physicalSharedPrefix s.1.2) (productActiveMemorySplit shared B s.2).1 g)
    (s.2 g).2.2).Nonempty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] [Fintype G] [dG : DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_small_big_promoting_event_eligible
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s)
    (he : ∃ g, (e.2.2 g).2.1.Nonempty) : physicalSmallBigEligible n shared B Δ D s := by
  obtain ⟨g, hg⟩ := he
  refine ⟨g, ?_⟩
  exact unrestricted_promoting_event_eligible (n g) _ _ (shared g)ᶜ.card B
    ((productActiveMemorySplit shared B s.2).2 g) (e.2.2 g) hg.ne_empty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_promoting_zero
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
    (Φ : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (hno : ¬ physicalSmallBigEligible n shared B Δ D s) :
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun s e => if ∃ g, (e.2.2 g).2.1.Nonempty then Φ s e else 0) F s = 0 := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  apply sum_eq_zero
  intro e _
  have he : ¬ ∃ g, (e.2.2 g).2.1.Nonempty := fun h =>
    hno (physical_small_big_promoting_event_eligible n shared B Δ D s e h)
  simp only [if_neg he, mul_zero, zero_mul]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigStoragePhase
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (_r : PhysicalResidues Ps) (e : PhysicalSmallBigFullEvent n shared B Δ D d x) : ℂ :=
  if (∀ g, (e.2 g).2.1 = ∅) ∧ (∃ g, (e.2 g).1 ≠ ∅) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigReversePhase
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (_r : PhysicalResidues Ps)
    (e : PhysicalSmallBigFullEvent n shared B (fun d c g => -Δ d c g) D d x) : ℂ :=
  ((∏ g, V g ^ (e.2 g).2.1.card / V g ^ (e.2 g).1.card : ℝ) : ℂ) *
    (if (∀ g, (e.2 g).1 = ∅) ∧ (∃ g, (e.2 g).2.1 ≠ ∅) then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigStorageAction (Vs : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J)))) :=
  physicalSmallBigAction (ell := ell) Vs q 0 aux (fun _ => 1)
    (PhysicalSmallBigFullEvent n shared B Δ D) (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V (physicalSmallBigStoragePhase n shared B Δ D))
    (fun x => kbig (productActiveMemorySplit shared B x).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigReverseAction (Vs : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J)))) :=
  physicalSmallBigAction (ell := ell) Vs q 0 aux (fun _ => 1)
    (PhysicalSmallBigFullEvent n shared B (fun d c g => -Δ d c g) D)
    (physicalSmallBigFullTarget n shared B (fun d c g => -Δ d c g) D)
    (physicalSmallBigFullCoefficient n shared B (fun d c g => -Δ d c g) D μ ρ V
      (physicalSmallBigReversePhase n shared B Δ D V))
    (fun x => -kbig (productActiveMemorySplit shared B x).1)
end
end Bounty
end
end
