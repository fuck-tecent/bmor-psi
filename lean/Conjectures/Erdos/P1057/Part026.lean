import Conjectures.Erdos.P1057.Part025

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_window_le_harmonic (c L : ℝ) (r jStar : ℕ) {p : ℕ} (hp : p ≠ 0) :
    (∑ n ∈ arithmeticProductWindow p (exp L), candidateQWeight c L r jStar n) ≤
      (16*exp L/(p : ℝ))*candidateQHarmonicMass c L r jStar := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  calc
    _ ≤ ∑ n ∈ arithmeticProductWindow p (exp L),
        (16*exp L/(p : ℝ))*(candidateQWeight c L r jStar n/(n : ℝ)) := by
      apply sum_le_sum
      intro n hn
      have hwin := (mem_arithmeticProductWindow_iff hp (exp L)).mp hn
      have hn0 : (0 : ℝ) < n := by
        have hh : 0 < (p : ℝ)*(n : ℝ) := by
          simpa only [Nat.cast_mul] using (exp_pos L).trans hwin.1
        exact (mul_pos_iff_of_pos_left hp0).mp hh
      have hnle : (n : ℝ) ≤ 16*exp L/(p : ℝ) := by
        apply (le_div_iff₀ hp0).mpr
        simpa only [Nat.cast_mul, mul_comm] using hwin.2
      calc
        _ = (n : ℝ)*(candidateQWeight c L r jStar n/(n : ℝ)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hnle
          (div_nonneg (candidate_Q_weight_nonneg c L r jStar n) hn0.le)
    _ = (16*exp L/(p : ℝ))*∑ n ∈ arithmeticProductWindow p (exp L),
        candidateQWeight c L r jStar n/(n : ℝ) := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((candidate_Q_harmonic_summable c L r jStar).sum_le_tsum _
        (fun n _ => div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n)))
      (by positivity)
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  {I G Ω : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype G]
  [sharedInstance3 : DecidableEq G]
  [sharedInstance4 : Fintype Ω]
  (group : I → G)
  (P : G → Finset ℕ)
  (hprime : ∀ g p, p ∈ P g → p.Prime)
  (hdisj : Pairwise (fun g h => Disjoint (P g) (P h)))
  (x : Ω → I → ℕ)
  (hxinj : Function.Injective x)
  (hx : ∀ a i, x a i ∈ P (group i))
include I G Ω sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 group P hprime hdisj x hxinj hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem card_labelled_prime_product_fiber
     (n : ℕ) :
    Nat.card {a : Ω // (∏ i, x a i) = n} ≤
      ∏ g, (Fintype.card {i : I // group i = g}).factorial := by
  classical
  let K (g : G) := {i : I // group i = g}
  let e (g : G) : Fin (Fintype.card (K g)) ≃ K g := (Fintype.equivFin (K g)).symm
  let y (a : Ω) (g : G) (j : Fin (Fintype.card (K g))) : ℕ := x a (e g j).val
  have hyinj : Function.Injective y := by
    intro a b hab
    apply hxinj
    funext i
    have hi := congrFun (congrFun hab (group i)) ((e (group i)).symm ⟨i, rfl⟩)
    simpa only [y, Equiv.apply_symm_apply] using hi
  have hy : ∀ a g j, y a g j ∈ P g := by
    intro a g j
    dsimp only [y]
    simpa only [(e g j).property] using hx a (e g j).val
  have hyprod (a : Ω) : (∏ g, ∏ j, y a g j) = ∏ i, x a i := by
    calc
      _ = ∏ g, ∏ i : K g, x a i.val := by
        apply prod_congr rfl
        intro g _
        exact Fintype.prod_equiv (e g) _ _ (fun _ => rfl)
      _ = _ := Fintype.prod_fiberwise group (x a)
  have h := card_prime_group_product_fiber P (fun g => Fintype.card (K g))
    hprime hdisj y hyinj hy n
  simpa only [hyprod, K] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_labelled_prime_product_fiber_sum_le
    (w : Ω → ℂ) (hw : ∀ a, ‖w a‖ ≤ 1) (n : ℕ) :
    ‖∑ a : Ω, if (∏ i, x a i) = n then w a else 0‖ ≤
      ∏ g, ((Fintype.card {i : I // group i = g}).factorial : ℝ) := by
  classical
  calc
    _ ≤ ∑ a : Ω, ‖if (∏ i, x a i) = n then w a else 0‖ := norm_sum_le _ _
    _ ≤ ∑ a : Ω, if (∏ i, x a i) = n then (1 : ℝ) else 0 := by
      apply sum_le_sum
      intro a _
      split_ifs with ha
      · exact hw a
      · simp
    _ = (Nat.card {a : Ω // (∏ i, x a i) = n} : ℝ) := by
      simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ ≤ _ := by
      exact_mod_cast card_labelled_prime_product_fiber group P hprime hdisj x hxinj hx n
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_factorial_normalization_le_rpow {c : ℝ}
    (hc : 0 < c) (r : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      (r.factorial : ℝ) ^ (candidateQIndices c L).card ≤
        L ^ ((1 / Real.log 2 + 1) * Real.log (r.factorial : ℝ)) := by
  have hfac : (1 : ℝ) ≤ r.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
  filter_upwards [eventually_candidateQIndices_geometry hc,
    eventually_gt_atTop (0 : ℝ)] with L hgeom hL
  simpa only [prod_const] using
    group_product_bound_of_log_card (candidateQIndices c L) (fun _ => (r.factorial : ℝ))
      hfac hL (fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl) hgeom.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_factorial_normalization_polynomial_bound {c : ℝ}
    (hc : 0 < c) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
      (r.factorial : ℝ) ^ (candidateQIndices c L).card ≤ L ^ C := by
  have hfac : (1 : ℝ) ≤ r.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero r)
  refine ⟨(1 / Real.log 2 + 1) * Real.log (r.factorial : ℝ), ?_,
    eventually_candidate_factorial_normalization_le_rpow hc r⟩
  exact mul_nonneg (by positivity) (Real.log_nonneg hfac)
end Bounty
end
section
open Finset MeasureTheory
open scoped FourierTransform
namespace Bounty
section
variable
  {I : Type*}
  (f : I → SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)
  (w : I → ℝ)
  (hw : ∀ p, 1 ≤ w p)
include I f w hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_seminorm_polynomial_of_fixed_support  (R : ℝ) (hR : 0 ≤ R)
    (hsupport : ∀ p, tsupport (f p) ⊆ Metric.closedBall 0 R)
    (hderiv : ∀ n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p x, ‖iteratedFDeriv ℝ n (f p) x‖ ≤ C*(w p)^d) :
    ∀ k n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, SchwartzMap.seminorm ℂ k n (f p) ≤ C*(w p)^d := by
  intro k n
  obtain ⟨d,C,hC,hbound⟩ := hderiv n
  refine ⟨d,R^k*C,mul_nonneg (pow_nonneg hR _) hC,?_⟩
  intro p
  have hwp : 0 ≤ w p := zero_le_one.trans (hw p)
  apply SchwartzMap.seminorm_le_bound ℂ k n (f p) (by positivity)
  intro x
  by_cases hz : iteratedFDeriv ℝ n (f p) x = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  · have hx : x ∈ tsupport (f p) := (support_iteratedFDeriv_subset n) hz
    have hxR : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsupport p hx
    calc
      _ ≤ R^k*(C*(w p)^d) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxR _)
        (hbound p x) (norm_nonneg _) (pow_nonneg hR _)
      _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_schwartz_seminorm_polynomial
    (hsemi : ∀ k n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, SchwartzMap.seminorm ℂ k n (f p) ≤ C*(w p)^d)
    (q : Seminorm ℂ (SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ)) (hq : Continuous q) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, q (f p) ≤ C*(w p)^d := by
  classical
  choose d C hC hbound using hsemi
  obtain ⟨s,K,hK,hqK⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) q hq
  let D := s.sup (fun kn => d kn.1 kn.2)
  let M := ∑ kn ∈ s, C kn.1 kn.2
  have hM : 0 ≤ M := sum_nonneg (fun kn _ => hC kn.1 kn.2)
  refine ⟨D,(K : ℝ)*M,mul_nonneg K.coe_nonneg hM,?_⟩
  intro p
  have hwp : 0 ≤ w p := zero_le_one.trans (hw p)
  have hs : s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) (f p) ≤ M*(w p)^D := by
    apply Seminorm.finset_sup_apply_le (by positivity)
    intro kn hkn
    have hCM : C kn.1 kn.2 ≤ M := single_le_sum (fun kn _ => hC kn.1 kn.2) hkn
    have hdD : d kn.1 kn.2 ≤ D := Finset.le_sup (f := fun kn => d kn.1 kn.2) hkn
    exact (hbound kn.1 kn.2 p).trans (mul_le_mul hCM
      (pow_le_pow_right₀ (hw p) hdD) (pow_nonneg (zero_le_one.trans (hw p)) _) hM)
  calc
    _ ≤ (K : ℝ)*s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 3)) ℂ) (f p) := hqK (f p)
    _ ≤ (K : ℝ)*(M*(w p)^D) := mul_le_mul_of_nonneg_left hs K.coe_nonneg
    _ = _ := by ring
end
end Bounty
end
section
open scoped ContDiff
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_iteratedFDeriv_slice_le {P E F : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : P × E → F} (hG : ContDiff ℝ ∞ G) (p : P) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun x => G (p, x)) x‖ ≤ ‖iteratedFDeriv ℝ n G (p, x)‖ := by
  let j : E →L[ℝ] P × E := ContinuousLinearMap.inr ℝ P E
  let H : P × E → F := fun y => G (y + (p, 0))
  have hH : ContDiff ℝ ∞ H := hG.comp (contDiff_id.add contDiff_const)
  have heq : (fun x => G (p, x)) = H ∘ j := by
    funext y
    simp [H, j]
  rw [heq, j.iteratedFDeriv_comp_right hH x (i := n) (by exact WithTop.coe_le_coe.mpr le_top)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  have hj : ‖j‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ P E
  have hprod : (∏ _i : Fin n, ‖j‖) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg j) (fun _ _ => hj)
  calc
    _ ≤ ‖iteratedFDeriv ℝ n H (j x)‖ * 1 := mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
    _ = _ := by
      simp only [mul_one, H, iteratedFDeriv_comp_add_right]
      simp [j]
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem euclidean_schwartz_norm_tail_le_moment {N : ℕ} (g : SchwartzMap (EuclideanSpace ℝ (Fin N)) ℂ) (M : ℕ)
    {R : ℝ} (hR : 0 < R) :
    (∫ x in {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖}, ‖g x‖) ≤
      (∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ M * ‖g x‖) / R ^ M := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hw := g.integrable_pow_mul volume M
  have hcomp :
      (∫ x in {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖}, R ^ M * ‖g x‖) ≤
        ∫ x in {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖}, ‖x‖ ^ M * ‖g x‖ := by
    apply setIntegral_mono_on (g.integrable.norm.const_mul (R ^ M)).integrableOn
      hw.integrableOn hs
    intro x hx
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hx.le M) (norm_nonneg _)
  rw [integral_const_mul] at hcomp
  have hwhole : (∫ x in {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖}, ‖x‖ ^ M * ‖g x‖) ≤
      ∫ x : EuclideanSpace ℝ (Fin N), ‖x‖ ^ M * ‖g x‖ := by
    exact setIntegral_le_integral hw
      (Filter.Eventually.of_forall (fun x => mul_nonneg (pow_nonneg (norm_nonneg x) M)
        (norm_nonneg (g x))))
  apply (le_div_iff₀ (pow_pos hR M)).2
  calc
    _ = R ^ M * (∫ x in {x : EuclideanSpace ℝ (Fin N) | R < ‖x‖}, ‖g x‖) := mul_comm _ _
    _ ≤ _ := hcomp.trans hwhole
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSlotCostExponent (r : ℕ) (C : ℝ) : ℝ :=
  (1 / Real.log 2 + 1) * (r : ℝ) * Real.log C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_slot_cost_exponent_nonneg (r : ℕ) {C : ℝ} (hC : 1 ≤ C) :
    0 ≤ candidateSlotCostExponent r C := by
  unfold candidateSlotCostExponent
  exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (Real.log_nonneg hC)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_slot_power_le_rpow {c C : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (r : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      C ^ ((candidateQIndices c L).card * r) ≤
        L ^ candidateSlotCostExponent r C := by
  filter_upwards [eventually_candidateQIndices_geometry hc,
    eventually_gt_atTop (0 : ℝ)] with L hgeom hL
  have hp := group_product_bound_of_log_card (candidateQIndices c L)
    (fun _ => C ^ r) (one_le_pow₀ hC) hL
    (fun _ _ => pow_nonneg (by linarith) _) (fun _ _ => le_rfl) hgeom.1
  simpa only [prod_const, ← pow_mul, Nat.mul_comm r, Real.log_pow,
    candidateSlotCostExponent, mul_assoc] using hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem all_pattern_truncation_cost_le (N : ℕ) {C D : ℝ}
    (hC : 1 ≤ C) (hD : 0 ≤ D) :
    (2 : ℝ) ^ N * N * D * C ^ (N - 1) ≤ D * (4 * C) ^ N := by
  have hN : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hp : C ^ (N - 1) ≤ C ^ N := pow_le_pow_right₀ hC (Nat.sub_le _ _)
  calc
    _ = D * ((2 : ℝ) ^ N * ((N : ℝ) * C ^ (N - 1))) := by ring
    _ ≤ D * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * C ^ N)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul hN hp (pow_nonneg hC0 _) (by positivity))
          (by positivity)) hD
    _ = _ := by rw [mul_pow, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_truncation_cost_le {c C D B : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (hD : 0 ≤ D) (r M : ℕ)
    (hM : candidateSlotCostExponent r (4 * C) + B + 1 ≤ (M : ℝ)) :
    ∀ᶠ L : ℝ in atTop,
      (2 : ℝ) ^ ((candidateQIndices c L).card * r) *
        ((candidateQIndices c L).card * r : ℕ) * D *
        C ^ ((candidateQIndices c L).card * r - 1) * L ^ (-(M : ℝ)) ≤
          L ^ (-B) := by
  have h4C : 1 ≤ 4 * C := by linarith
  filter_upwards [eventually_candidate_slot_power_le_rpow hc h4C r,
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop D] with L hp hL hDL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  calc
    _ ≤ (D * (4 * C) ^ ((candidateQIndices c L).card * r)) * L ^ (-(M : ℝ)) :=
      mul_le_mul_of_nonneg_right (all_pattern_truncation_cost_le _ hC hD)
        (Real.rpow_nonneg hL0.le _)
    _ ≤ (L * L ^ candidateSlotCostExponent r (4 * C)) * L ^ (-(M : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hDL hp (by positivity) hL0.le) (Real.rpow_nonneg hL0.le _)
    _ = L ^ (1 + candidateSlotCostExponent r (4 * C) - (M : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
    _ ≤ L ^ (-B) := Real.rpow_le_rpow_of_exponent_le hL (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_truncation_order {c C : ℝ}
    (hc : 0 < c) (hC : 1 ≤ C) (r : ℕ) (B : ℝ) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ D : ℝ, 0 ≤ D →
      ∀ᶠ L : ℝ in atTop,
        (2 : ℝ) ^ ((candidateQIndices c L).card * r) *
          ((candidateQIndices c L).card * r : ℕ) * D *
          C ^ ((candidateQIndices c L).card * r - 1) * L ^ (-(M : ℝ)) ≤
            L ^ (-B) := by
  obtain ⟨M₀, hM₀⟩ := exists_nat_ge (candidateSlotCostExponent r (4 * C) + B + 1)
  refine ⟨M₀, fun M hM D hD => eventually_candidate_truncation_cost_le hc hC hD r M ?_⟩
  exact hM₀.trans (by exact_mod_cast hM)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_boundary_perturbation_norm_le
    (T S : Finset ℕ) (μ : ℕ → ℝ) (ε G : ℕ → ℂ)
    (hμ : ∀ u, 0 ≤ μ u)
    (hsupport : ∀ u ∈ T, u ∉ S → ε u = 0)
    (hε : ∀ u ∈ T ∩ S, ‖ε u‖ ≤ 1) :
    ‖∑ u ∈ T, (μ u : ℂ) * ε u * G u‖ ≤ ∑ u ∈ S, μ u * ‖G u‖ := by
  classical
  have hrestrict : (∑ u ∈ T, (μ u : ℂ) * ε u * G u) =
      ∑ u ∈ T ∩ S, (μ u : ℂ) * ε u * G u := by
    symm
    apply sum_subset inter_subset_left
    intro u hu hnot
    have huS : u ∉ S := fun hs => hnot (mem_inter.mpr ⟨hu, hs⟩)
    rw [hsupport u hu huS, mul_zero, zero_mul]
  rw [hrestrict]
  calc
    _ ≤ ∑ u ∈ T ∩ S, ‖(μ u : ℂ) * ε u * G u‖ := norm_sum_le _ _
    _ ≤ ∑ u ∈ T ∩ S, μ u * ‖G u‖ := by
      apply sum_le_sum
      intro u hu
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ u)]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hε u hu) (hμ u)) (norm_nonneg (G u))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun u _ _ => mul_nonneg (hμ u) (norm_nonneg (G u)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sharp_smoothed_difference_eq
    (T W : Finset ℕ) (μ ψ : ℕ → ℝ) (G : ℕ → ℂ) :
    (∑ u ∈ T ∩ W, (μ u : ℂ) * G u) -
        (∑ u ∈ T, (μ u : ℂ) * (ψ u : ℂ) * G u) =
      ∑ u ∈ T, (μ u : ℂ) * (((if u ∈ W then 1 else 0 : ℝ) - ψ u : ℝ) : ℂ) * G u := by
  classical
  rw [← filter_mem_eq_inter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro u _
  by_cases hu : u ∈ W <;>
    simp only [hu, if_true, if_false, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero] <;>
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sharp_smoothed_difference_norm_le
    (T S W : Finset ℕ) (μ ψ : ℕ → ℝ) (G : ℕ → ℂ)
    (hμ : ∀ u, 0 ≤ μ u) (hψ : ∀ u ∈ T, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hmatch : ∀ u ∈ T, u ∉ S → ψ u = if u ∈ W then 1 else 0) :
    ‖(∑ u ∈ T ∩ W, (μ u : ℂ) * G u) -
        (∑ u ∈ T, (μ u : ℂ) * (ψ u : ℂ) * G u)‖ ≤
      ∑ u ∈ S, μ u * ‖G u‖ := by
  rw [finite_sharp_smoothed_difference_eq]
  apply finite_boundary_perturbation_norm_le T S μ _ G hμ
  · intro u hu hnot
    rw [hmatch u hu hnot, sub_self, Complex.ofReal_zero]
  · intro u hu
    obtain ⟨hψ0, hψ1⟩ := hψ u (mem_inter.mp hu).1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    by_cases huW : u ∈ W
    · simp only [if_pos huW]
      constructor <;> linarith
    · simp only [if_neg huW]
      constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_divisor_sharp_smoothed_difference_norm_le
    (T S W : Finset ℕ) (μ ψ : ℕ → ℝ) (F : ℕ → ℕ → ℂ)
    (hμ : ∀ u, 0 ≤ μ u) (hψ : ∀ u ∈ T, 0 ≤ ψ u ∧ ψ u ≤ 1)
    (hmatch : ∀ u ∈ T, u ∉ S → ψ u = if u ∈ W then 1 else 0) :
    ‖(∑ u ∈ T ∩ W, (μ u : ℂ) * (∑ m ∈ (2 * u + 1).divisors, F u m)) -
        (∑ u ∈ T, (μ u : ℂ) * (ψ u : ℂ) * (∑ m ∈ (2 * u + 1).divisors, F u m))‖ ≤
      ∑ u ∈ S, μ u * (∑ m ∈ (2 * u + 1).divisors, ‖F u m‖) := by
  apply (finite_sharp_smoothed_difference_norm_le T S W μ ψ
    (fun u => ∑ m ∈ (2 * u + 1).divisors, F u m) hμ hψ hmatch).trans
  apply sum_le_sum
  intro u _
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hμ u)
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def initialAndBirthLabels {I J α : Type*} (initial : I → α) (birth : J → Option α) :
    I ⊕ J → Option α := Sum.elim (fun i => some (initial i)) birth
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem initial_birth_distinctness_iff {I J α : Type*}
    (initial : I → α) (birth : J → Option α) :
    (∀ a b z, initialAndBirthLabels initial birth a = some z →
      initialAndBirthLabels initial birth b = some z → a = b) ↔
      Function.Injective initial ∧
        (∀ a b z, birth a = some z → birth b = some z → a = b) ∧
        (∀ i j, birth j ≠ some (initial i)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      exact Sum.inl.inj (h (.inl i) (.inl j) (initial i) rfl (by
        change some (initial j) = some (initial i)
        rw [hij]))
    · intro a b z ha hb
      exact Sum.inr.inj (h (.inr a) (.inr b) z ha hb)
    · intro i j hj
      have hbad := h (.inl i) (.inr j) (initial i) rfl hj
      cases hbad
  · rintro ⟨hinj, hbirth, havoid⟩ a b z ha hb
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        exact congrArg Sum.inl (hinj (Option.some.inj (ha.trans hb.symm)))
      | inr j =>
        exact False.elim (havoid i j (hb.trans ha.symm))
    | inr i =>
      cases b with
      | inl j =>
        exact False.elim (havoid j i (ha.trans hb.symm))
      | inr j =>
        exact congrArg Sum.inr (hbirth i j z ha hb)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Dilation
variable {P : Type*} (n : P → ℕ) (Δ D D' : ℤ)
  (hD : ∀ p, ((n p : ℤ) ∣ D ↔ (n p : ℤ) ∣ D'))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD in
theorem unrestricted_residue_storage_dilation_congr {t : ℕ}
    (source : Fin t → P) (stores : Finset (Fin t)) :
    unrestrictedResidueStorageAllowed n D source stores ↔
      unrestrictedResidueStorageAllowed n D' source stores := by
  simp only [unrestrictedResidueStorageAllowed, hD]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedDilationEventMap {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) :
    UnrestrictedBoundedEvent n Δ D' t B s :=
  ⟨e.1, e.2.1,
    ⟨{ toFun := fun i => ⟨(e.2.2.1 i).val, by
          have h := (mem_unrestrictedResidueEligible n Δ D s.2.2 (e.2.2.1 i).val).mp (e.2.2.1 i).property
          exact (mem_unrestrictedResidueEligible n Δ D' s.2.2 (e.2.2.1 i).val).mpr
            ⟨h.1, fun hd => h.2 ((hD _).mpr hd)⟩⟩
       inj' := by
          intro i j hij
          apply e.2.2.1.injective
          exact Subtype.ext (congrArg (fun z : ↥(unrestrictedResidueEligible n Δ D' s.2.2) => z.val) hij) },
      e.2.2.2⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedDilationEventEquiv {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    UnrestrictedBoundedEvent n Δ D t B s ≃ UnrestrictedBoundedEvent n Δ D' t B s where
  toFun := unrestrictedDilationEventMap n Δ D D' hD s
  invFun := unrestrictedDilationEventMap n Δ D' D (fun p => (hD p).symm) s
  left_inv e := by rcases e with ⟨stores, promotions, e, fresh⟩; rfl
  right_inv e := by rcases e with ⟨stores, promotions, e, fresh⟩; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_dilation_event_target {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) :
    unrestrictedBoundedEventTarget n Δ D' t B s (unrestrictedDilationEventEquiv n Δ D D' hD s e) =
      unrestrictedBoundedEventTarget n Δ D t B s e := by
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_dilation_event_weight (μ : P → ℝ) (ρ V : ℝ) {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (e : UnrestrictedBoundedEvent n Δ D t B s) :
    unrestrictedBoundedEventWeight n Δ D' μ ρ V t B s
      (unrestrictedDilationEventEquiv n Δ D D' hD s e) =
      unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e := by
  let out := unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) e.1 e.2.1 e.2.2.1
  let mass := unrestrictedEdgeEventMass s.1 s.2.2 (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V e.1 e.2.1 e.2.2.1 e.2.2.2
  change (if unrestrictedResidueStorageAllowed n D' s.1 e.1 ∧ out.1 ≤ B then mass else 0) =
    (if unrestrictedResidueStorageAllowed n D s.1 e.1 ∧ out.1 ≤ B then mass else 0)
  by_cases hd : unrestrictedResidueStorageAllowed n D s.1 e.1
  · have hd' := (unrestricted_residue_storage_dilation_congr n D D' hD s.1 e.1).mp hd
    simp only [hd, hd', true_and]
  · have hd' : ¬ unrestrictedResidueStorageAllowed n D' s.1 e.1 :=
      fun h => hd ((unrestricted_residue_storage_dilation_congr n D D' hD s.1 e.1).mpr h)
    simp only [hd, hd', false_and, ite_false]
end Dilation
end Bounty
end
section
open Finset MeasureTheory
open scoped FourierTransform
namespace Bounty
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_domain_seminorm_polynomial_of_fixed_support {I : Type*}
    (f : I → SchwartzMap E ℂ) (w : I → ℝ)
    (hw : ∀ p, 1 ≤ w p) (R : ℝ) (hR : 0 ≤ R)
    (hsupport : ∀ p, tsupport (f p) ⊆ Metric.closedBall 0 R)
    (hderiv : ∀ n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p x, ‖iteratedFDeriv ℝ n (f p) x‖ ≤ C*(w p)^d) :
    ∀ k n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, SchwartzMap.seminorm ℂ k n (f p) ≤ C*(w p)^d := by
  intro k n
  obtain ⟨d,C,hC,hbound⟩ := hderiv n
  refine ⟨d,R^k*C,mul_nonneg (pow_nonneg hR _) hC,?_⟩
  intro p
  have hwp : 0 ≤ w p := zero_le_one.trans (hw p)
  apply SchwartzMap.seminorm_le_bound ℂ k n (f p) (by positivity)
  intro x
  by_cases hz : iteratedFDeriv ℝ n (f p) x = 0
  · rw [hz, norm_zero, mul_zero]
    positivity
  · have hx : x ∈ tsupport (f p) := (support_iteratedFDeriv_subset n) hz
    have hxR : ‖x‖ ≤ R := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hsupport p hx
    calc
      _ ≤ R^k*(C*(w p)^d) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxR _)
        (hbound p x) (norm_nonneg _) (pow_nonneg hR _)
      _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem continuous_schwartz_domain_seminorm_polynomial {I : Type*}
    (f : I → SchwartzMap E ℂ) (w : I → ℝ)
    (hw : ∀ p, 1 ≤ w p)
    (hsemi : ∀ k n : ℕ, ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ p, SchwartzMap.seminorm ℂ k n (f p) ≤ C*(w p)^d)
    (q : Seminorm ℂ (SchwartzMap E ℂ)) (hq : Continuous q) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ p, q (f p) ≤ C*(w p)^d := by
  classical
  choose d C hC hbound using hsemi
  obtain ⟨s,K,hK,hqK⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ E ℂ) q hq
  let D := s.sup (fun kn => d kn.1 kn.2)
  let M := ∑ kn ∈ s, C kn.1 kn.2
  have hM : 0 ≤ M := sum_nonneg (fun kn _ => hC kn.1 kn.2)
  refine ⟨D,(K : ℝ)*M,mul_nonneg K.coe_nonneg hM,?_⟩
  intro p
  have hwp : 0 ≤ w p := zero_le_one.trans (hw p)
  have hs : s.sup (schwartzSeminormFamily ℂ E ℂ) (f p) ≤ M*(w p)^D := by
    apply Seminorm.finset_sup_apply_le (by positivity)
    intro kn hkn
    have hCM : C kn.1 kn.2 ≤ M := single_le_sum (fun kn _ => hC kn.1 kn.2) hkn
    have hdD : d kn.1 kn.2 ≤ D := Finset.le_sup (f := fun kn => d kn.1 kn.2) hkn
    exact (hbound kn.1 kn.2 p).trans (mul_le_mul hCM
      (pow_le_pow_right₀ (hw p) hdD) (pow_nonneg (zero_le_one.trans (hw p)) _) hM)
  calc
    _ ≤ (K : ℝ)*s.sup (schwartzSeminormFamily ℂ E ℂ) (f p) := hqK (f p)
    _ ≤ (K : ℝ)*(M*(w p)^D) := mul_le_mul_of_nonneg_left hs K.coe_nonneg
    _ = _ := by ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_pool_div_simple_prime {G : Type*}
    (P : G → Finset ℕ) (g : G) (hP : ∀ r ∈ P g, r.Prime)
    {n p : ℕ} (hp : p ∈ P g) (hpn : p ∣ n) (hpp : ¬ p ^ 2 ∣ n) :
    physicalDivisorPool P g ((n / p : ℕ) : ℤ) =
      (physicalDivisorPool P g (n : ℤ)).erase p := by
  classical
  have hpprime := hP p hp
  have hmul : n / p * p = n := Nat.div_mul_cancel hpn
  have hpnot : ¬ p ∣ n / p := by
    intro h
    apply hpp
    have hd := Nat.mul_dvd_mul_right h p
    simpa only [← pow_two, hmul] using hd
  ext r
  simp only [physicalDivisorPool, mem_filter, mem_erase, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hr, hrn⟩
    refine ⟨?_, hr, dvd_trans hrn (Nat.div_dvd_of_dvd hpn)⟩
    intro he
    subst r
    exact hpnot hrn
  · rintro ⟨hrp, hr, hrn⟩
    refine ⟨hr, ?_⟩
    rw [← hmul] at hrn
    rcases (hP r hr).dvd_mul.mp hrn with hq | hpdiv
    · exact hq
    · rcases (Nat.dvd_prime hpprime).mp hpdiv with hone | heq
      · exact False.elim ((hP r hr).ne_one hone)
      · exact False.elim (hrp heq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_omega_div_simple_prime {G : Type*}
    (P : G → Finset ℕ) (g : G) (hP : ∀ r ∈ P g, r.Prime)
    {n p : ℕ} (hp : p ∈ P g) (hpn : p ∣ n) (hpp : ¬ p ^ 2 ∣ n) :
    physicalOmega P g ((n / p : ℕ) : ℤ) = physicalOmega P g (n : ℤ) - 1 := by
  unfold physicalOmega
  rw [physical_divisor_pool_div_simple_prime P g hP hp hpn hpp, card_erase_of_mem]
  exact mem_filter.mpr ⟨hp, by exact_mod_cast hpn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_divisor_pool_div_other_prime {G : Type*}
    (P : G → Finset ℕ) (g : G) (hP : ∀ r ∈ P g, r.Prime)
    {n p : ℕ} (hp : p.Prime) (hpout : p ∉ P g) (hpn : p ∣ n) :
    physicalDivisorPool P g ((n / p : ℕ) : ℤ) = physicalDivisorPool P g (n : ℤ) := by
  classical
  have hmul : n / p * p = n := Nat.div_mul_cancel hpn
  ext r
  simp only [physicalDivisorPool, mem_filter, Int.natCast_dvd_natCast]
  constructor
  · rintro ⟨hr, hrn⟩
    exact ⟨hr, dvd_trans hrn (Nat.div_dvd_of_dvd hpn)⟩
  · rintro ⟨hr, hrn⟩
    refine ⟨hr, ?_⟩
    rw [← hmul] at hrn
    rcases (hP r hr).dvd_mul.mp hrn with hq | hpdiv
    · exact hq
    · rcases (Nat.dvd_prime hp).mp hpdiv with hone | heq
      · exact False.elim ((hP r hr).ne_one hone)
      · exact False.elim (hpout (heq ▸ hr))
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def optionalBirthExtension {A B Z : Type*} (e : A ↪ B)
    (label : A → Option Z) : B → Option Z :=
  Function.extend e label (fun _ => none)
section
variable
  {A B Z : Type*}
  (e : A ↪ B)
  (label : A → Option Z)
include A B Z e label
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_apply  (a : A) : optionalBirthExtension e label (e a) = label a :=
  e.injective.extend_apply label (fun _ => none) a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_none  (b : B) (hb : ¬∃ a, e a = b) :
    optionalBirthExtension e label b = none :=
  Function.extend_apply' label (fun _ => none) b hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_some_iff  (b : B) (z : Z) :
    optionalBirthExtension e label b = some z ↔ ∃ a, e a = b ∧ label a = some z := by
  constructor
  · intro h
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ⟨a, rfl, (optional_birth_extension_apply e label a).symm.trans h⟩
    · rw [optional_birth_extension_none e label b hb] at h
      cases h
  · rintro ⟨a, rfl, h⟩
    exact (optional_birth_extension_apply e label a).trans h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_distinct_iff  :
    (∀ a b z, optionalBirthExtension e label a = some z →
      optionalBirthExtension e label b = some z → a = b) ↔
    (∀ a b z, label a = some z → label b = some z → a = b) := by
  constructor
  · intro h a b z ha hb
    apply e.injective
    exact h (e a) (e b) z ((optional_birth_extension_apply e label a).trans ha)
      ((optional_birth_extension_apply e label b).trans hb)
  · intro h a b z ha hb
    obtain ⟨a', rfl, ha'⟩ := (optional_birth_extension_some_iff e label a z).mp ha
    obtain ⟨b', rfl, hb'⟩ := (optional_birth_extension_some_iff e label b z).mp hb
    exact congrArg e (h a' b' z ha' hb')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_all_iff  (Q : Z → Prop) :
    (∀ b z, optionalBirthExtension e label b = some z → Q z) ↔
      (∀ a z, label a = some z → Q z) := by
  constructor
  · intro h a z ha
    exact h (e a) z ((optional_birth_extension_apply e label a).trans ha)
  · intro h b z hb
    obtain ⟨a, _, ha⟩ := (optional_birth_extension_some_iff e label b z).mp hb
    exact h a z ha
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem optional_birth_extension_map {A B Z Y : Type*} (e : A ↪ B)
    (label : A → Option Z) (f : Z → Y) (b : B) :
    (optionalBirthExtension e label b).map f =
      optionalBirthExtension e (fun a => (label a).map f) b := by
  by_cases hb : ∃ a, e a = b
  · obtain ⟨a, rfl⟩ := hb
    rw [optional_birth_extension_apply, optional_birth_extension_apply]
  · rw [optional_birth_extension_none e label b hb,
      optional_birth_extension_none e (fun a => (label a).map f) b hb]
    rfl
end Bounty
end
section
open scoped NNReal
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_log_one_add_sub_self_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x ^ 2 := by
  have hh := Real.abs_log_sub_add_sum_range_le
    (x := -x) (by simpa only [abs_neg] using (lt_of_le_of_lt hx (by norm_num : (1 : ℝ) / 2 < 1))) 1
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, div_one,
    sub_neg_eq_add, abs_neg] at hh
  have hden : 0 < 1 - |x| := by linarith
  have hb : |x| ^ 2 / (1 - |x|) ≤ 2 * x ^ 2 := by
    apply (div_le_iff₀ hden).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * |x| by linarith)]
  have hh' : |Real.log (1 + x) - x| ≤ |x|^2 / (1-|x|) := by
    simpa only [neg_add_eq_sub] using hh
  exact hh'.trans hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem additive_log_displacement_bound {w v : ℝ} (hv : 0 < v)
    (hclose : |w - v| ≤ v / 2) :
    |(w - v) - v * Real.log (w / v)| ≤ 2 * (w - v) ^ 2 / v := by
  have hx : |(w - v) / v| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hv]
    exact (div_le_iff₀ hv).mpr (by linarith)
  have ht := abs_log_one_add_sub_self_le hx
  have harg : 1 + (w - v) / v = w / v := by field_simp; ring
  rw [harg] at ht
  calc
    _ = |v * (Real.log (w / v) - (w - v) / v)| := by
      rw [abs_sub_comm]
      congr 1
      field_simp
    _ = v * |Real.log (w / v) - (w - v) / v| := by rw [abs_mul, abs_of_pos hv]
    _ ≤ v * (2 * ((w - v) / v) ^ 2) := mul_le_mul_of_nonneg_left ht hv.le
    _ = _ := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_additive_log_displacement_bound {w v H : ℝ}
    (hv : 0 < v) (hH : 0 < H) (hclose : |w - v| ≤ v / 2) :
    |(w - v) / H - v * Real.log (w / v) / H| ≤
      2 * (w - v) ^ 2 / (v * H) := by
  rw [← sub_div, abs_div, abs_of_pos hH]
  exact (div_le_div_of_nonneg_right (additive_log_displacement_bound hv hclose) hH.le).trans_eq (by ring)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_log_displacement_dyadic_bound {w v H Y R : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (_hR : 0 ≤ R) (hv : Y / 2 ≤ v)
    (hsmall : R * H ≤ Y / 4) (hclose : |w - v| ≤ R * H) :
    |(w - v) / H - v * Real.log (w / v) / H| ≤ 4 * R ^ 2 * H / Y := by
  have hv0 : 0 < v := by linarith
  have hc : |w-v| ≤ v/2 := by linarith
  apply (normalized_additive_log_displacement_bound hv0 hH hc).trans
  apply (div_le_div_iff₀ (mul_pos hv0 hH) hY).mpr
  have hs : (w-v)^2 ≤ (R*H)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (w-v)) hclose 2
  have hmul : R^2*H^2*Y ≤ 2*R^2*H^2*v := by
    nlinarith [mul_nonneg (sq_nonneg R) (sq_nonneg H),
      mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg H)) (show 0≤2*v-Y by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hs hY.le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem lipschitz_log_kernel_comparison {K : ℝ → ℂ} {C : ℝ≥0}
    (hK : LipschitzWith C K) {w v H Y R : ℝ}
    (hY : 0 < Y) (hH : 0 < H) (hR : 0 ≤ R) (hv : Y / 2 ≤ v)
    (hsmall : R * H ≤ Y / 4) (hclose : |w - v| ≤ R * H) :
    ‖K ((w-v)/H) - K (v*Real.log (w/v)/H)‖ ≤ (C : ℝ) * (4*R^2*H/Y) := by
  exact (hK.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using
      normalized_log_displacement_dyadic_bound hY hH hR hv hsmall hclose) C.coe_nonneg)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GroupMarkedLists {G : Type*} (P : G → Finset ℕ) (t : G → ℕ) :=
  ∀ g, Fin (t g) ↪ ↥(P g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GroupMarkedListsAt {G : Type*} (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) :=
  {L : GroupMarkedLists P t // ∀ g s, ((L g s).val : ℤ) ∣ n}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def groupMarkedListsAtEquiv {G : Type*} (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) :
    GroupMarkedListsAt P t n ≃ (∀ g, Fin (t g) ↪ ↥(physicalDivisorPool P g n)) where
  toFun L g := {
    toFun := fun s => ⟨(L.val g s).val, mem_filter.mpr ⟨(L.val g s).property, L.property g s⟩⟩
    inj' := by
      intro i j h
      apply (L.val g).injective
      exact Subtype.ext (congrArg (fun p : ↥(physicalDivisorPool P g n) => p.val) h) }
  invFun L := ⟨fun g => {
    toFun := fun s => ⟨(L g s).val, (mem_filter.mp (L g s).property).1⟩
    inj' := by
      intro i j h
      apply (L g).injective
      exact Subtype.ext (congrArg (fun p : ↥(P g) => p.val) h) },
    fun g s => (mem_filter.mp (L g s).property).2⟩
  left_inv L := by
    apply Subtype.ext
    funext g
    apply Function.Embedding.ext
    intro s
    rfl
  right_inv L := by
    funext g
    apply Function.Embedding.ext
    intro s
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem group_marked_lists_at_card {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (t : G → ℕ) (n : ℤ) :
    Nat.card (GroupMarkedListsAt P t n) =
      ∏ g, (physicalOmega P g n).descFactorial (t g) := by
  classical
  rw [Nat.card_congr (groupMarkedListsAtEquiv P t n), Nat.card_eq_fintype_card,
    Fintype.card_pi]
  apply prod_congr rfl
  intro g _
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_coe, Fintype.card_fin, physicalOmega]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_divisor_weight_eq_fiber_mass {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ) (n : ℤ) :
    markedDivisorWeight univ P q V t n =
      (∏ g, q ^ (physicalOmega P g n - t g) / V g ^ t g) *
        (Nat.card (GroupMarkedListsAt P t n) : ℝ) := by
  classical
  rw [group_marked_lists_at_card, Nat.cast_prod, ← prod_mul_distrib]
  unfold markedDivisorWeight markedDivisorFactor
  apply prod_congr rfl
  intro g _
  ring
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
  [sharedInstance2 : DecidableEq G]
  {P Z : G → Type*}
include G sharedInstance1 sharedInstance2 P Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_pairing  [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {M : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (f h : ProductBoundedOrderedState P Z M B → ℂ) :
    (∑ x, (productMemoryWeight μ ν x : ℂ) * f x * fullActiveAverage h x) =
      ∑ x, (productMemoryWeight μ ν x : ℂ) * fullActiveAverage f x * h x := by
  simp only [fullActiveAverage, mul_sum, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  let inv : FullActiveSlotPermutations M ≃ FullActiveSlotPermutations M :=
    Equiv.piCongrRight (fun _ => Equiv.inv _)
  have hi := inv.sum_comp (fun τ : FullActiveSlotPermutations M =>
    ∑ x, (productMemoryWeight μ ν x : ℂ) *
      ((fullActivePermutationWeight M τ : ℂ) * f (fullActivePermutation τ x)) * h x)
  rw [← hi]
  apply sum_congr rfl
  intro τ _
  have hx := (fullActivePermutation τ).sum_comp (fun x =>
    (productMemoryWeight μ ν x : ℂ) *
      ((fullActivePermutationWeight M (inv τ) : ℂ) *
        f ((fullActivePermutation τ).symm x)) * h x)
  have he : fullActivePermutation (P := P) (Z := Z) (B := B) (inv τ) =
      (fullActivePermutation τ).symm := by
    apply Equiv.ext
    intro x
    rfl
  simp only [fullActivePermutation_weight, Equiv.symm_apply_apply] at hx
  rw [he]
  calc
    _ = ∑ x, (productMemoryWeight μ ν x : ℂ) *
        ((fullActivePermutationWeight M (inv τ) : ℂ) * f x) *
          h (fullActivePermutation τ x) := by
      apply sum_congr rfl
      intro x _
      unfold fullActivePermutationWeight
      ring
    _ = _ := hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_conj  {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ) (x) :
    fullActiveAverage (fun y => (starRingEnd ℂ) (f y)) x =
      (starRingEnd ℂ) (fullActiveAverage f x) := by
  simp only [fullActiveAverage, map_sum, map_mul, Complex.conj_ofReal]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_self_adjoint  [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {M : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (f h : ProductBoundedOrderedState P Z M B → ℂ) :
    (∑ x, (productMemoryWeight μ ν x : ℂ) * (starRingEnd ℂ) (f x) * fullActiveAverage h x) =
      ∑ x, (productMemoryWeight μ ν x : ℂ) * (starRingEnd ℂ) (fullActiveAverage f x) * h x := by
  simpa only [fullActiveAverage_conj] using
    fullActiveAverage_pairing μ ν (fun x => (starRingEnd ℂ) (f x)) h
end
end Bounty
end
section
open MeasureTheory Set Real
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_integral_norm_bound (f : ℝ → ℂ) (R C : ℝ)
    (hs : ∀ x, x ∉ Icc (-R) R → f x = 0) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, ‖f x‖) ≤ C * volume.real (Icc (-R) R) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hs x hx, norm_zero])]
  calc
    _ ≤ ‖∫ x in Icc (-R) R, ‖f x‖‖ := le_abs_self _
    _ ≤ _ := norm_setIntegral_le_of_norm_le_const (measure_Icc_lt_top)
      (fun x _ => by simpa only [norm_norm] using hb x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_fourier_deriv_formula (f : SchwartzMap ℝ ℂ) (s : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ f) s =
      (2 * (Real.pi : ℂ) * Complex.I * (s : ℂ)) * 𝓕 f s := by
  rw [SchwartzMap.fourier_coe]
  change 𝓕 (deriv f) s = _
  rw [Real.fourier_deriv f.integrable f.differentiable
    (SchwartzMap.derivCLM ℂ ℂ f).integrable]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem compact_schwartz_fourier_envelope {ι : Type*} (f : ι → SchwartzMap ℝ ℂ)
    (R C₀ C₂ : ℝ) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hs : ∀ i x, x ∉ Icc (-R) R → f i x = 0)
    (hs₂ : ∀ i x, x ∉ Icc (-R) R →
      SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (f i)) x = 0)
    (h₀ : ∀ i x, ‖f i x‖ ≤ C₀)
    (h₂ : ∀ i x, ‖SchwartzMap.derivCLM ℂ ℂ
      (SchwartzMap.derivCLM ℂ ℂ (f i)) x‖ ≤ C₂) :
    ∃ C : ℝ, 0 ≤ C ∧ Integrable (fun s : ℝ => C/(1+s^2)) ∧
      ∀ i s, ‖𝓕 (f i) s‖ ≤ C/(1+s^2) := by
  let V := volume.real (Icc (-R) R)
  refine ⟨(C₀+C₂)*V, mul_nonneg (add_nonneg hC₀ hC₂) (ENNReal.toReal_nonneg), ?_, ?_⟩
  · simpa only [div_eq_mul_inv] using integrable_inv_one_add_sq.const_mul ((C₀+C₂)*V)
  intro i s
  have hf : ‖𝓕 (f i) s‖ ≤ C₀*V := by
    apply (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans
    exact compact_integral_norm_bound (f i) R C₀ (hs i) (h₀ i)
  have hd : ‖𝓕 (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ (f i))) s‖ ≤ C₂*V := by
    apply (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans
    exact compact_integral_norm_bound _ R C₂ (hs₂ i) (h₂ i)
  rw [schwartz_fourier_deriv_formula, schwartz_fourier_deriv_formula] at hd
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos pi_pos, Complex.norm_I, mul_one] at hd
  have hp : 1 ≤ (2*Real.pi)^2 := by nlinarith [two_le_pi]
  have hn : 0 ≤ s^2*‖𝓕 (f i) s‖ := mul_nonneg (sq_nonneg _) (norm_nonneg _)
  have hd' : s^2*‖𝓕 (f i) s‖ ≤ C₂*V := by
    calc
      _ ≤ (2*Real.pi)^2*(s^2*‖𝓕 (f i) s‖) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hn
      _ = 2*Real.pi* |s| *(2*Real.pi* |s| *‖𝓕 (f i) s‖) := by rw [← sq_abs s]; ring
      _ ≤ _ := hd
  apply (le_div_iff₀ (by positivity : 0 < 1+s^2)).mpr
  nlinarith
end Bounty
end
section
open Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schwartz_scaled_polynomial_weight_bound (f : SchwartzMap ℝ ℂ)
    (j k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, a ≤ t → ∀ v : ℝ,
      (1+v^2)^((j : ℝ)/4) * |t*v|^k * ‖f (t*v)‖ ≤ C := by
  let Q : ℝ := 1+a⁻¹
  have hQ : 1 ≤ Q := by dsimp [Q]; exact le_add_of_nonneg_right (inv_nonneg.mpr ha.le)
  let B : ℝ := 2^(2*j+k) * (Finset.Iic (2*j+k,0)).sup
    (fun m : ℕ × ℕ => SchwartzMap.seminorm ℂ m.1 m.2) f
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨Q^(2*j)*B, mul_nonneg (pow_nonneg (by linarith) _) hB, ?_⟩
  intro t ht v
  have ht0 : 0 < t := ha.trans_le ht
  have hx : |v| ≤ Q*|t*v| := by
    rw [abs_mul, abs_of_pos ht0]
    have hqt : 1 ≤ Q*t := by
      have hat : a⁻¹*a ≤ a⁻¹*t := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr ha.le)
      rw [inv_mul_cancel₀ ha.ne'] at hat
      dsimp [Q]
      nlinarith
    nlinarith [abs_nonneg v]
  have hbase : 1+v^2 ≤ Q^2*(1+|t*v|)^2 := by
    have hlin : 1+|v| ≤ Q*(1+|t*v|) := by nlinarith
    have hp := pow_le_pow_left₀ (show 0 ≤ 1+|v| by positivity) hlin 2
    rw [mul_pow] at hp
    nlinarith [sq_abs v, abs_nonneg v]
  have hweight : (1+v^2)^((j : ℝ)/4) ≤ Q^(2*j)*(1+|t*v|)^(2*j) := by
    calc
      _ ≤ (1+v^2)^(j : ℝ) := rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg v])
        (by have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith)
      _ = (1+v^2)^j := rpow_natCast _ _
      _ ≤ (Q^2*(1+|t*v|)^2)^j := pow_le_pow_left₀ (by positivity) hbase _
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hdecay : (1+|t*v|)^(2*j+k)*‖f (t*v)‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
        (m := (2*j+k,0)) (k := 2*j+k) (n := 0) le_rfl le_rfl f (t*v))
  calc
    _ ≤ (Q^(2*j)*(1+|t*v|)^(2*j)) * (1+|t*v|)^k * ‖f (t*v)‖ := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one
    _ = Q^(2*j)*((1+|t*v|)^(2*j+k)*‖f (t*v)‖) := by rw [pow_add]; ring
    _ ≤ Q^(2*j)*B := mul_le_mul_of_nonneg_left hdecay (pow_nonneg (by linarith) _)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exponentialProfileArgument (v u : ℝ) : ℝ := Real.exp (-u)*v/(2*Real.pi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exponentialProfile (g f : SchwartzMap ℝ ℂ) (v u : ℝ) : ℂ :=
  g u * f (exponentialProfileArgument v u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exponentialProfileFirst (g f : SchwartzMap ℝ ℂ) (v u : ℝ) : ℂ :=
  deriv g u * f (exponentialProfileArgument v u) -
    g u * (exponentialProfileArgument v u : ℂ) * deriv f (exponentialProfileArgument v u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def exponentialProfileSecond (g f : SchwartzMap ℝ ℂ) (v u : ℝ) : ℂ :=
  deriv (deriv g) u * f (exponentialProfileArgument v u) +
    (g u - 2*deriv g u) * (exponentialProfileArgument v u : ℂ) *
      deriv f (exponentialProfileArgument v u) +
    g u * (exponentialProfileArgument v u : ℂ)^2 * deriv (deriv f) (exponentialProfileArgument v u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_profile_argument_hasDerivAt (v u : ℝ) :
    HasDerivAt (exponentialProfileArgument v) (-exponentialProfileArgument v u) u := by
  have h : HasDerivAt (fun z : ℝ => Real.exp (-z)*v/(2*Real.pi))
      (Real.exp (-u)*(-1)*v/(2*Real.pi)) u :=
    (((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)).mul_const v).div_const (2*Real.pi)
  have he : -exponentialProfileArgument v u = Real.exp (-u)*(-1)*v/(2*Real.pi) := by
    unfold exponentialProfileArgument
    ring
  rw [he]
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_profile_hasDerivAt (g f : SchwartzMap ℝ ℂ) (v u : ℝ) :
    HasDerivAt (exponentialProfile g f v) (exponentialProfileFirst g f v u) u := by
  have hx := exponential_profile_argument_hasDerivAt v u
  have hf := (f.hasDerivAt (exponentialProfileArgument v u)).scomp u hx
  have he : exponentialProfileFirst g f v u =
      deriv g u*f (exponentialProfileArgument v u) +
        g u*((-exponentialProfileArgument v u) • deriv f (exponentialProfileArgument v u)) := by
    simp only [exponentialProfileFirst,Complex.real_smul,Complex.ofReal_neg]
    ring
  rw [he]
  exact (g.hasDerivAt u).mul hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_profile_first_hasDerivAt (g f : SchwartzMap ℝ ℂ) (v u : ℝ) :
    HasDerivAt (exponentialProfileFirst g f v) (exponentialProfileSecond g f v u) u := by
  let x := exponentialProfileArgument v u
  have hx := exponential_profile_argument_hasDerivAt v u
  have hxC := hx.ofReal_comp
  have hg := g.hasDerivAt u
  have hg' : HasDerivAt (deriv g) (deriv (deriv g) u) u :=
    (SchwartzMap.derivCLM ℂ ℂ g).hasDerivAt u
  have hf := (f.hasDerivAt (exponentialProfileArgument v u)).scomp u hx
  have hf' : HasDerivAt (fun z => deriv f (exponentialProfileArgument v z))
      ((-x) • deriv (deriv f) x) u :=
    ((SchwartzMap.derivCLM ℂ ℂ f).hasDerivAt (exponentialProfileArgument v u)).scomp u hx
  have he : exponentialProfileSecond g f v u =
      (deriv (deriv g) u*f x+deriv g u*((-x) • deriv f x)) -
        ((deriv g u*(x : ℂ)+g u*((-x : ℝ) : ℂ))*deriv f x+
          (g u*(x : ℂ))*((-x) • deriv (deriv f) x)) := by
    simp only [exponentialProfileSecond,Complex.real_smul,Complex.ofReal_neg]
    dsimp only [x]
    ring
  rw [he]
  exact (hg'.mul hf).sub ((hg.mul hxC).mul hf')
end Bounty
end
section
open MeasureTheory
namespace Bounty
section
variable
  {K : ℝ → ℝ}
  {f : ℝ → ℂ}
  (hK : Continuous K)
  (hKi : Integrable K)
  (hK0 : ∀ t, 0 ≤ K t)
include K f hK hKi hK0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_kernel_square_integrable
     (hf : Continuous f)
    (hf2 : Integrable (fun t => ‖f t‖^2)) :
    Integrable (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.1‖^2)
      (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.1‖^2) := by
    fun_prop
  apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with t
    exact (hKi.comp_sub_left t).mul_const _
  · have heq : (fun t => ∫ r : ℝ, ‖K (t-r) * ‖f t‖^2‖) =
        (fun t => (∫ r : ℝ, K r) * ‖f t‖^2) := by
      funext t
      simp_rw [Real.norm_of_nonneg (mul_nonneg (hK0 _) (sq_nonneg _))]
      rw [integral_mul_const, integral_sub_left_eq_self]
    rw [heq]
    exact hf2.const_mul _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem translated_kernel_square_integral
     (hf : Continuous f)
    (hf2 : Integrable (fun t => ‖f t‖^2)) :
    (∫ p : ℝ × ℝ, K (p.1-p.2) * ‖f p.1‖^2 ∂(volume.prod volume)) =
      (∫ t : ℝ, K t) * ∫ t : ℝ, ‖f t‖^2 := by
  rw [integral_prod _ (translated_kernel_square_integrable hK hKi hK0 hf hf2)]
  simp_rw [integral_mul_const, integral_sub_left_eq_self]
  exact integral_const_mul _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem schur_quadratic_bound
     (hKe : ∀ t, K (-t) = K t) (hf : Continuous f)
    (hf2 : Integrable (fun t => ‖f t‖^2)) :
    Integrable (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.1‖ * ‖f p.2‖)
        (volume.prod volume) ∧
    (∫ p : ℝ × ℝ, K (p.1-p.2) * ‖f p.1‖ * ‖f p.2‖ ∂(volume.prod volume)) ≤
      (∫ t : ℝ, K t) * ∫ t : ℝ, ‖f t‖^2 := by
  have hleft := translated_kernel_square_integrable hK hKi hK0 hf hf2
  have hright : Integrable (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.2‖^2)
      (volume.prod volume) := by
    have heq : (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.2‖^2) =
        (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.1‖^2) ∘ Prod.swap := by
      funext p
      dsimp
      rw [← neg_sub p.1 p.2, hKe]
    rw [heq]
    exact hleft.swap
  have hmaj := (hleft.add hright).div_const 2
  have hpoint (p : ℝ × ℝ) : K (p.1-p.2) * ‖f p.1‖ * ‖f p.2‖ ≤
      (K (p.1-p.2) * ‖f p.1‖^2 + K (p.1-p.2) * ‖f p.2‖^2) / 2 := by
    nlinarith [mul_nonneg (hK0 (p.1-p.2)) (sq_nonneg (‖f p.1‖-‖f p.2‖))]
  have hcross : Integrable (fun p : ℝ × ℝ => K (p.1-p.2) * ‖f p.1‖ * ‖f p.2‖)
      (volume.prod volume) := by
    apply hmaj.mono' (by fun_prop)
    filter_upwards [] with p
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hK0 _) (norm_nonneg _)) (norm_nonneg _))]
    exact hpoint p
  refine ⟨hcross, (integral_mono hcross hmaj hpoint).trans_eq ?_⟩
  change (∫ p : ℝ × ℝ, (K (p.1-p.2) * ‖f p.1‖^2 +
      K (p.1-p.2) * ‖f p.2‖^2) / 2 ∂(volume.prod volume)) = _
  rw [integral_div, integral_add hleft hright]
  have hr : (∫ p : ℝ × ℝ, K (p.1-p.2) * ‖f p.2‖^2 ∂(volume.prod volume)) =
      ∫ p : ℝ × ℝ, K (p.1-p.2) * ‖f p.1‖^2 ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_prod_swap]
    apply integral_congr_ae
    filter_upwards [] with p
    dsimp
    rw [← neg_sub p.1 p.2, hKe]
  rw [hr, translated_kernel_square_integral hK hKi hK0 hf hf2]
  ring
end
end Bounty
end
section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_finite_norm_sq {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ s, z i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (z i * conj (z j)).re := by
  have h := congrArg Complex.re (Complex.mul_conj' (∑ i ∈ s, z i))
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum,
    ← Complex.ofReal_pow, Complex.ofReal_re] at h
  exact h.symm.trans (Finset.sum_comm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_finite_gram_energy {ι : Type*} (s : Finset ι)
    (u : ι → ℝ → ℂ) (c : ι → ℂ) (a b : ℝ)
    (hu : ∀ i ∈ s, Continuous (u i)) :
    (∫ t in a..b, ‖∑ i ∈ s, c i * u i t‖ ^ 2) =
      ∑ i ∈ s, ∑ j ∈ s,
        (c i * conj (c j) * (∫ t in a..b, u i t * conj (u j t))).re := by
  simp_rw [complex_finite_norm_sq]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      have he : (fun t => (c i * u i t * conj (c j * u j t)).re) =
          (fun t => (c i * conj (c j) * (u i t * conj (u j t))).re) := by
        funext t
        congr 1
        simp only [map_mul]
        ring
      rw [he]
      have hij : IntervalIntegrable
          (fun t => c i * conj (c j) * (u i t * conj (u j t))) volume a b :=
        (continuous_const.mul ((hu i hi).mul (hu j hj).star)).intervalIntegrable a b
      change (∫ t in a..b, RCLike.re (c i * conj (c j) * (u i t * conj (u j t)))) = _
      rw [intervalIntegral.intervalIntegral_re hij, intervalIntegral.integral_const_mul]
      rfl
    · intro j hj
      have hui := hu i hi
      have huj := hu j hj
      apply Continuous.intervalIntegrable
      fun_prop
  · intro i hi
    apply Continuous.intervalIntegrable
    apply continuous_finsetSum
    intro j hj
    have hui := hu i hi
    have huj := hu j hj
    fun_prop
end Bounty
end
section
open scoped BigOperators ComplexConjugate
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem oscillatory_interval_norm_le {a b w : ℝ} (hw : w ≠ 0) :
    ‖∫ t in a..b, Complex.exp ((w * t : ℝ) * Complex.I)‖ ≤ 2 / |w| := by
  have he : (fun t : ℝ => Complex.exp ((w * t : ℝ) * Complex.I)) =
      (fun t : ℝ => Complex.exp (((w : ℂ) * Complex.I) * t)) := by
    funext t
    congr 1
    push_cast
    ring
  rw [he, integral_exp_mul_complex (mul_ne_zero (by exact_mod_cast hw) Complex.I_ne_zero),
    norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg w)
  calc
    ‖Complex.exp (↑w * Complex.I * ↑b) - Complex.exp (↑w * Complex.I * ↑a)‖ ≤
        ‖Complex.exp (↑w * Complex.I * ↑b)‖ + ‖Complex.exp (↑w * Complex.I * ↑a)‖ :=
      norm_sub_le _ _
    _ = 2 := by
      have h (t : ℝ) : ‖Complex.exp (↑w * Complex.I * ↑t)‖ = 1 := by
        have he : (w : ℂ) * Complex.I * (t : ℂ) = ((w * t : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [he]
        exact Complex.norm_exp_ofReal_mul_I (w * t)
      rw [h, h]
      norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_gap_lower {x y N : ℝ} (hx : 0 < x) (hxy : x < y)
    (hyN : y ≤ N) : (y - x) / N ≤ Real.log y - Real.log x := by
  have hy : 0 < y := hx.trans hxy
  have h := Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne', inv_div] at h
  calc
    (y - x) / N ≤ (y - x) / y := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy.le) hy hyN
    _ = 1 - x / y := by field_simp
    _ ≤ _ := h
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_inverse_lower_distances_le (s : Finset ℕ) (n N : ℕ)
    (hn : n ≤ N) :
    (∑ m ∈ s.filter (· < n), ((n - m : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log N := by
  classical
  have hinj : Set.InjOn (fun m => n - m) (s.filter (· < n)) := by
    intro x hx y hy he
    dsimp only at he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have hsub : (s.filter (· < n)).image (fun m => n - m) ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_filter] at hm
    simp only [Finset.mem_Icc]
    omega
  calc
    _ = ∑ k ∈ (s.filter (· < n)).image (fun m => n - m), (k : ℝ)⁻¹ :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_inverse_upper_distances_le (s : Finset ℕ) (n N : ℕ)
    (hs : ∀ m ∈ s, m ≤ N) :
    (∑ m ∈ s.filter (n < ·), ((m - n : ℕ) : ℝ)⁻¹) ≤ 1 + Real.log N := by
  classical
  have hinj : Set.InjOn (fun m => m - n) (s.filter (n < ·)) := by
    intro x hx y hy he
    dsimp only at he
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    omega
  have hsub : (s.filter (n < ·)).image (fun m => m - n) ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
    have hm' := Finset.mem_filter.mp hm
    have hN := hs m hm'.1
    simp only [Finset.mem_Icc]
    omega
  calc
    _ = ∑ k ∈ (s.filter (n < ·)).image (fun m => m - n), (k : ℝ)⁻¹ :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_inverse_abs_distances_le (s : Finset ℕ) (n N : ℕ)
    (hn : n ≤ N) (hs : ∀ m ∈ s, m ≤ N) :
    (∑ m ∈ s, if m = n then 0 else |(n : ℝ) - m|⁻¹) ≤ 2 * (1 + Real.log N) := by
  have he : (∑ m ∈ s, if m = n then 0 else |(n : ℝ) - m|⁻¹) =
      (∑ m ∈ s.filter (· < n), ((n - m : ℕ) : ℝ)⁻¹) +
      (∑ m ∈ s.filter (n < ·), ((m - n : ℕ) : ℝ)⁻¹) := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rcases lt_trichotomy m n with h | rfl | h
    · have hc : (m : ℝ) ≤ n := by exact_mod_cast h.le
      simp [h, h.ne, not_lt.mpr h.le, Nat.cast_sub h.le, abs_of_nonneg (sub_nonneg.mpr hc)]
    · simp
    · have hc : (n : ℝ) ≤ m := by exact_mod_cast h.le
      simp [h, h.ne', not_lt.mpr h.le, Nat.cast_sub h.le, abs_of_nonpos (sub_nonpos.mpr hc), neg_sub]
  rw [he]
  linarith [sum_inverse_lower_distances_le s n N hn, sum_inverse_upper_distances_le s n N hs]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem signed_interval_nonzero_card (N : ℕ) :
    ((Icc (-(N:ℤ)) (N:ℤ)).filter (fun k => k ≠ 0)).card = 2*N := by
  classical
  have hfilter : (Icc (-(N:ℤ)) (N:ℤ)).filter (fun k => k ≠ 0) =
      (Icc (-(N:ℤ)) (N:ℤ)).erase 0 := by
    ext k
    simp only [mem_filter, mem_erase]
    tauto
  have hmem : (0:ℤ) ∈ Icc (-(N:ℤ)) (N:ℤ) := by simp
  rw [hfilter, card_erase_of_mem hmem, Int.card_Icc]
  omega
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_complex_sum_norm_sq {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ S, f n‖^2 = ∑ m ∈ S, ∑ n ∈ S, (f m * conj (f n)).re := by
  calc
    _ = ((∑ n ∈ S, f n) * conj (∑ n ∈ S, f n)).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    _ = _ := by
      simp only [map_sum, mul_sum, sum_mul, Complex.re_sum]
      rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_norm_square_le_card {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ S, f n‖^2 ≤ (S.card : ℝ) * ∑ n ∈ S, ‖f n‖^2 := by
  have hn := norm_sum_le S f
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun n => ‖f n‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_translate_sum_eq (S X : Finset ℤ) (f : ℤ → ℂ) (h : ℤ)
    (hsupport : ∀ n, n ∉ S → f n = 0)
    (hcover : ∀ n ∈ S, n-h ∈ X) :
    (∑ x ∈ X, f (x+h)) = ∑ n ∈ S, f n := by
  classical
  have hsub : S.image (fun n => n-h) ⊆ X := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hx
    exact hcover n hn
  have hz (x : ℤ) (hx : x ∈ X) (hxnot : x ∉ S.image (fun n => n-h)) : f (x+h) = 0 := by
    apply hsupport
    intro hxS
    apply hxnot
    apply mem_image.mpr
    exact ⟨x+h, hxS, by omega⟩
  rw [← sum_subset hsub hz, sum_image]
  · simp only [sub_add_cancel]
  · intro a ha b hb hab
    change a-h = b-h at hab
    exact sub_left_inj.mp hab
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_translate_average_identity (S H X : Finset ℤ) (f : ℤ → ℂ)
    (hsupport : ∀ n, n ∉ S → f n = 0)
    (hcover : ∀ n ∈ S, ∀ h ∈ H, n-h ∈ X) :
    (∑ x ∈ X, ∑ h ∈ H, f (x+h)) = (H.card : ℂ) * ∑ n ∈ S, f n := by
  rw [sum_comm]
  have he : (∑ h ∈ H, ∑ x ∈ X, f (x+h)) = ∑ _h ∈ H, ∑ n ∈ S, f n := by
    apply sum_congr rfl
    intro h hh
    exact finite_translate_sum_eq S X f h hsupport (fun n hn => hcover n hn h hh)
  rw [he, sum_const, nsmul_eq_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_translate_cauchy_gram (S H X : Finset ℤ) (f : ℤ → ℂ)
    (hsupport : ∀ n, n ∉ S → f n = 0)
    (hcover : ∀ n ∈ S, ∀ h ∈ H, n-h ∈ X) :
    (H.card : ℝ)^2 * ‖∑ n ∈ S, f n‖^2 ≤
      (X.card : ℝ) * ∑ h ∈ H, ∑ k ∈ H,
        (∑ x ∈ X, f (x+h) * conj (f (x+k))).re := by
  have hc := finite_sum_norm_square_le_card X (fun x => ∑ h ∈ H, f (x+h))
  rw [finite_translate_average_identity S H X f hsupport hcover,
    norm_mul, Complex.norm_natCast, mul_pow] at hc
  apply hc.trans_eq
  congr 1
  simp_rw [finite_complex_sum_norm_sq]
  rw [sum_comm]
  apply sum_congr rfl
  intro h hh
  rw [sum_comm]
  apply sum_congr rfl
  intro k hk
  simp only [Complex.re_sum]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_phase_weighted_difference (u w : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ range N, w n * (u n-u (n+1))) =
      w 0*u 0-w N*u N + ∑ n ∈ range N, (w (n+1)-w n)*u (n+1) := by
  induction N with
  | zero => simp
  | succ N hN =>
    rw [sum_range_succ, sum_range_succ, hN]
    ring
section
variable
  (u w : ℕ → ℂ)
  (N : ℕ)
  (hw : ∀ n < N, w n*(u n-u (n+1)) = u n)
include u w N hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_phase_reciprocal_identity  :
    (∑ n ∈ range N, u n) =
      w 0*u 0-w N*u N + ∑ n ∈ range N, (w (n+1)-w n)*u (n+1) := by
  rw [← sum_phase_weighted_difference]
  apply sum_congr rfl
  intro n hn
  exact (hw n (mem_range.mp hn)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_phase_reciprocal_norm_le
    (hu : ∀ n ≤ N, ‖u n‖ ≤ 1) :
    ‖∑ n ∈ range N, u n‖ ≤ ‖w 0‖+‖w N‖ + ∑ n ∈ range N, ‖w (n+1)-w n‖ := by
  rw [sum_phase_reciprocal_identity u w N hw]
  calc
    _ ≤ ‖w 0*u 0‖+‖w N*u N‖ + ∑ n ∈ range N, ‖(w (n+1)-w n)*u (n+1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ _ := by
      apply add_le_add
      · apply add_le_add
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hu 0 (Nat.zero_le N))
        · rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hu N le_rfl)
      · apply sum_le_sum
        intro n hn
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (hu (n+1) (by have := mem_range.mp hn; omega))
end
end Bounty
end
section
open Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def phaseReciprocalKernel (θ : ℝ) : ℂ :=
  ⟨1/2, cos (θ/2)/(2*sin (θ/2))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_reciprocal_kernel_re (θ : ℝ) : (phaseReciprocalKernel θ).re = 1/2 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_reciprocal_kernel_im (θ : ℝ) :
    (phaseReciprocalKernel θ).im = cos (θ/2)/(2*sin (θ/2)) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem phase_reciprocal_kernel_mul {θ : ℝ} (hθ : sin (θ/2) ≠ 0) :
    phaseReciprocalKernel θ * (1-Complex.exp ((θ : ℂ)*Complex.I)) = 1 := by
  have hc : cos θ = 2*(cos (θ/2))^2-1 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using cos_two_mul (θ/2)
  have hs : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using sin_two_mul (θ/2)
  have hunit := sin_sq_add_cos_sq (θ/2)
  have hunitc := congrArg (fun x : ℝ => x*cos (θ/2)) hunit
  apply Complex.ext
  · simp only [Complex.mul_re, phase_reciprocal_kernel_re, phase_reciprocal_kernel_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hc,hs]
    field_simp
    <;> ring
  · simp only [Complex.mul_im, phase_reciprocal_kernel_re, phase_reciprocal_kernel_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    rw [hc,hs]
    field_simp
    nlinarith only [hunitc]
end Bounty
end
section
open Real Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sine_pi_lower_on_unit_band {δ x : ℝ} (hδ : 0 < δ)
    (hδhalf : δ ≤ 1/2) (hx : δ ≤ x ∧ x ≤ 1-δ) :
    2*δ ≤ sin (Real.pi*x) := by
  have hpi : 0 < Real.pi := pi_pos
  have half_bound {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1/2) : 2*y ≤ sin (Real.pi*y) := by
    have hh := mul_le_sin (show 0 ≤ Real.pi*y by positivity)
      (show Real.pi*y ≤ Real.pi/2 by nlinarith)
    have he : 2/Real.pi*(Real.pi*y) = 2*y := by field_simp
    rwa [he] at hh
  by_cases hxhalf : x ≤ 1/2
  · exact (by linarith : 2*δ ≤ 2*x).trans (half_bound (by linarith) hxhalf)
  · have hh := half_bound (y := 1-x) (by linarith) (by linarith)
    have he : Real.pi*(1-x) = Real.pi-Real.pi*x := by ring
    rw [he, sin_pi_sub] at hh
    exact (by linarith : 2*δ ≤ 2*(1-x)).trans hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem strictAntiOn_unit_cotangent :
    StrictAntiOn (fun x : ℝ => cos (Real.pi*x)/sin (Real.pi*x)) (Ioo 0 1) := by
  intro x hx y hy hxy
  have hsx : 0 < sin (Real.pi*x) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx.1)
    (by nlinarith [mul_lt_mul_of_pos_left hx.2 pi_pos])
  have hsy : 0 < sin (Real.pi*y) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hy.1)
    (by nlinarith [mul_lt_mul_of_pos_left hy.2 pi_pos])
  apply (div_lt_div_iff₀ hsy hsx).mpr
  have hsin : 0 < sin (Real.pi*y-Real.pi*x) := sin_pos_of_pos_of_lt_pi
    (by nlinarith [mul_lt_mul_of_pos_left hxy pi_pos])
    (by nlinarith [mul_lt_mul_of_pos_left (show y-x < 1 by linarith [hx.1,hy.2]) pi_pos])
  rw [sin_sub] at hsin
  nlinarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def realUnitPhase (x : ℝ) : ℂ :=
  Complex.exp (((2*Real.pi*x : ℝ) : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_norm (x : ℝ) : ‖realUnitPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_add (x y : ℝ) :
    realUnitPhase (x+y) = realUnitPhase x*realUnitPhase y := by
  unfold realUnitPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_int (k : ℤ) : realUnitPhase (k : ℝ) = 1 := by
  unfold realUnitPhase
  have he : (((2*Real.pi*(k : ℝ) : ℝ) : ℂ)*Complex.I) =
      (k : ℂ)*(2*(Real.pi : ℂ)*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_sub_int (x : ℝ) (k : ℤ) : realUnitPhase (x-k) = realUnitPhase x := by
  rw [sub_eq_add_neg, real_unit_phase_add]
  have he : realUnitPhase (-(k : ℝ)) = 1 := by
    simpa only [Int.cast_neg] using real_unit_phase_int (-k)
  rw [he,mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_unit_phase_increment (x y : ℝ) (k : ℤ) :
    realUnitPhase y = realUnitPhase x*realUnitPhase (y-x-k) := by
  rw [real_unit_phase_sub_int,← real_unit_phase_add]
  congr 1
  ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem first_derivative_unit_increment_bounds {f f' : ℝ → ℝ} {a b c C : ℝ}
    (hf : ∀ x ∈ Set.Icc a (b+1), HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc a (b+1), c ≤ f' x ∧ f' x ≤ C)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : c ≤ f (x+1)-f x ∧ f (x+1)-f x ≤ C := by
  have hs : Set.Icc x (x+1) ⊆ Set.Icc a (b+1) := by
    intro y hy
    exact ⟨hx.1.trans hy.1, hy.2.trans (by linarith [hx.2])⟩
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope f f' (show x < x+1 by linarith)
    (fun t ht => (hf t (hs ht)).continuousAt.continuousWithinAt)
    (fun t ht => hf t (hs ⟨ht.1.le,ht.2.le⟩))
  have hbound := hb y (hs ⟨hy.1.le,hy.2.le⟩)
  rw [he] at hbound
  simpa only [add_sub_cancel_left,div_one] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hasDerivAt_unit_increment {f f' : ℝ → ℝ} {a b x : ℝ}
    (hf : ∀ t ∈ Set.Icc a (b+1), HasDerivAt f (f' t) t)
    (hx : x ∈ Set.Icc a b) :
    HasDerivAt (fun t => f (t+1)-f t) (f' (x+1)-f' x) x := by
  have h0 : x ∈ Set.Icc a (b+1) := ⟨hx.1,by linarith [hx.2]⟩
  have h1 : x+1 ∈ Set.Icc a (b+1) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  simpa only [mul_one,Function.comp_def,id_eq,Pi.sub_apply] using
    ((hf (x+1) h1).comp x ((hasDerivAt_id x).add_const 1)).fun_sub (hf x h0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem monotoneOn_unit_increment {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a (b+1), HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Set.Icc a (b+1))) :
    MonotoneOn (fun x => f (x+1)-f x) (Set.Icc a b) := by
  have hd := fun x hx => hasDerivAt_unit_increment hf (x := x) hx
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' := interior_subset hx
  rw [(hd x hx').deriv]
  exact sub_nonneg.mpr (hm ⟨hx'.1,by linarith [hx'.2]⟩
    ⟨by linarith [hx'.1],by linarith [hx'.2]⟩ (by linarith))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem antitoneOn_unit_increment {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Set.Icc a (b+1), HasDerivAt f (f' x) x)
    (hm : AntitoneOn f' (Set.Icc a (b+1))) :
    AntitoneOn (fun x => f (x+1)-f x) (Set.Icc a b) := by
  have hd := fun x hx => hasDerivAt_unit_increment hf (x := x) hx
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx' := interior_subset hx
  rw [(hd x hx').deriv]
  exact sub_nonpos.mpr (hm ⟨hx'.1,by linarith [hx'.2]⟩
    ⟨by linarith [hx'.1],by linarith [hx'.2]⟩ (by linarith))
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def discreteSlopeBand (a b : ℕ) (d : ℕ → ℝ) (x y : ℝ) : Finset ℕ :=
  (Icc a b).filter (fun n => x ≤ d n ∧ d n ≤ y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discrete_slope_band_interval {a b : ℕ} {d : ℕ → ℝ} {x y : ℝ}
    (hmono : MonotoneOn d (Set.Icc a b))
    (hne : (discreteSlopeBand a b d x y).Nonempty) :
    discreteSlopeBand a b d x y =
      Icc ((discreteSlopeBand a b d x y).min' hne)
        ((discreteSlopeBand a b d x y).max' hne) := by
  classical
  let S := discreteSlopeBand a b d x y
  have hlo := mem_filter.mp (S.min'_mem hne)
  have hhi := mem_filter.mp (S.max'_mem hne)
  ext n
  constructor
  · intro hn
    exact mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩
  · intro hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    have hnab : n ∈ Set.Icc a b :=
      ⟨(mem_Icc.mp hlo.1).1.trans hl,hr.trans (mem_Icc.mp hhi.1).2⟩
    exact mem_filter.mpr ⟨mem_Icc.mpr hnab,
      ⟨hlo.2.1.trans (hmono (mem_Icc.mp hlo.1) hnab hl),
       (hmono hnab (mem_Icc.mp hhi.1) hr).trans hhi.2.2⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_slope_card_bound (S : Finset ℕ) (d : ℕ → ℝ) {lam x y : ℝ}
    (hlam : 0 < lam) (hxy : x ≤ y)
    (hS : ∀ n ∈ S, x ≤ d n ∧ d n ≤ y)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → lam*((j : ℝ)-i) ≤ d j-d i) :
    (S.card : ℝ) ≤ (y-x)/lam+1 := by
  classical
  by_cases hne : S.Nonempty
  · let lo := S.min' hne
    let hi := S.max' hne
    have hlo : lo ∈ S := S.min'_mem hne
    have hhi : hi ∈ S := S.max'_mem hne
    have hle : lo ≤ hi := S.min'_le_max' hne
    have hcard : S.card ≤ hi+1-lo := by
      simpa only [Nat.card_Icc] using card_le_card
        (show S ⊆ Icc lo hi from fun n hn => mem_Icc.mpr ⟨S.min'_le n hn,S.le_max' n hn⟩)
    have hcardR : (S.card : ℝ) ≤ (hi : ℝ)+1-lo := by
      have hc := (Nat.cast_le (α := ℝ)).mpr hcard
      simpa only [Nat.cast_sub (show lo ≤ hi+1 by omega),Nat.cast_add,Nat.cast_one] using hc
    have hgap := hsep lo hlo hi hhi hle
    have hx := (hS lo hlo).1
    have hy := (hS hi hhi).2
    have hquot : lam*((y-x)/lam)=y-x := by field_simp
    nlinarith
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [card_empty,Nat.cast_zero]
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem discrete_slope_band_card_bound {a b : ℕ} {d : ℕ → ℝ} {lam x y : ℝ}
    (hlam : 0 < lam) (hxy : x ≤ y)
    (hsep : ∀ i ∈ Icc a b, ∀ j ∈ Icc a b, i ≤ j → lam*((j : ℝ)-i) ≤ d j-d i) :
    ((discreteSlopeBand a b d x y).card : ℝ) ≤ (y-x)/lam+1 := by
  apply separated_slope_card_bound _ d hlam hxy
  · intro n hn
    exact (mem_filter.mp hn).2
  · intro i hi j hj hij
    exact hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem floor_slope_range_card {a b : ℕ} {d : ℕ → ℝ}
    (hab : a ≤ b) (hmono : MonotoneOn d (Set.Icc a b)) :
    ((Icc ⌊d a⌋ ⌊d b⌋).card : ℝ) ≤ d b-d a+2 := by
  have hle := Int.floor_mono (hmono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab)
  have hc := Int.card_Icc_of_le ⌊d a⌋ ⌊d b⌋ (show ⌊d a⌋ ≤ ⌊d b⌋+1 by omega)
  have hcR : ((Icc ⌊d a⌋ ⌊d b⌋).card : ℝ) = (⌊d b⌋ : ℝ)+1-⌊d a⌋ := by
    exact_mod_cast hc
  rw [hcR]
  have ha := Int.lt_floor_add_one (d a)
  have hb := Int.floor_le (d b)
  linarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_secant_bounds {f f' : ℝ → ℝ} {a b c C : ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc a b, c ≤ f' x ∧ f' x ≤ C)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    c*(y-x) ≤ f y-f x ∧ f y-f x ≤ C*(y-x) := by
  have hc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ f (interior (Set.Icc a b)) :=
    fun t ht => (hf t (interior_subset ht)).differentiableAt.differentiableWithinAt
  constructor
  · apply (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hd _ x hx y hy hxy
    intro t ht
    rw [(hf t (interior_subset ht)).deriv]
    exact (hb t (interior_subset ht)).1
  · apply (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc hd _ x hx y hy hxy
    intro t ht
    rw [(hf t (interior_subset ht)).deriv]
    exact (hb t (interior_subset ht)).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem second_derivative_increment_bounds {f f' f'' : ℝ → ℝ} {a b lam B : ℝ}
    (hf : ∀ x ∈ Set.Icc a (b+1), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc a (b+1), HasDerivAt f' (f'' x) x)
    (hb : ∀ x ∈ Set.Icc a (b+1), lam ≤ f'' x ∧ f'' x ≤ B)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) :
    lam*(y-x) ≤ (f (y+1)-f y)-(f (x+1)-f x) ∧
      (f (y+1)-f y)-(f (x+1)-f x) ≤ B*(y-x) := by
  have hd (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun t => f (t+1)-f t) (f' (t+1)-f' t) t := by
    have ht0 : t ∈ Set.Icc a (b+1) := ⟨ht.1,by linarith [ht.2]⟩
    have ht1 : t+1 ∈ Set.Icc a (b+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [mul_one,Function.comp_def,id_eq,Pi.sub_apply] using
      ((hf (t+1) ht1).comp t ((hasDerivAt_id t).add_const 1)).fun_sub (hf t ht0)
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a b) :
      lam ≤ f' (t+1)-f' t ∧ f' (t+1)-f' t ≤ B := by
    have ht0 : t ∈ Set.Icc a (b+1) := ⟨ht.1,by linarith [ht.2]⟩
    have ht1 : t+1 ∈ Set.Icc a (b+1) := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    simpa only [add_sub_cancel_left,mul_one] using
      interval_secant_bounds hf' hb ht0 ht1 (show t ≤ t+1 by linarith)
  exact interval_secant_bounds hd hbound hx hy hxy
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_sum_eq_integer_interval_sum (g : ℤ → ℂ) (a b : ℕ) :
    ∑ n ∈ Icc a b, g (n : ℤ) = ∑ n ∈ Icc (a : ℤ) (b : ℤ), g n := by
  apply sum_bij (fun (n : ℕ) _ => (n : ℤ))
  · intro n hn
    obtain ⟨hl,hr⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hr⟩
  · intro n hn m hm he
    exact_mod_cast he
  · intro z hz
    obtain ⟨hl,hr⟩ := mem_Icc.mp hz
    refine ⟨z.toNat, mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩ <;> omega
  · intro n hn
    rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_nat_log_phase_le_card (a b : ℕ) (t : ℝ) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      ((Icc a b).card : ℝ) := by
  calc
    _ ≤ ∑ n ∈ Icc a b, ‖Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ := norm_sum_le _ _
    _ = _ := by simp only [Complex.norm_exp_ofReal_mul_I,sum_const,nsmul_eq_mul,mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_nat_log_phase_small (a b : ℕ) (U t : ℝ)
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hb : (b : ℝ) ≤ 2*U) (ht : |t| ≤ 1) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      4*U/(1+|t|) := by
  have hc : ((Icc a b).card : ℝ) ≤ 2*U := by
    rw [Nat.card_Icc]
    by_cases hab : a ≤ b+1
    · rw [Nat.cast_sub hab,Nat.cast_add,Nat.cast_one]
      linarith
    · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
      linarith
  calc
    _ ≤ ((Icc a b).card : ℝ) := norm_nat_log_phase_le_card a b t
    _ ≤ 2*U := hc
    _ ≤ 4*U/(1+|t|) := by
      apply (le_div_iff₀ (by positivity : 0 < 1+|t|)).mpr
      nlinarith
end Bounty
end
section
namespace Bounty
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def primeTupleProduct (P : Finset ℕ) (j : ℕ) (a : Fin j → P) : ℕ :=
  ∏ r, (a r).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_product_eq_iff_perm (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (j : ℕ) (a b : Fin j → P) :
    primeTupleProduct P j a = primeTupleProduct P j b ↔
      (List.ofFn (fun r => (a r).val)).Perm (List.ofFn (fun r => (b r).val)) := by
  constructor
  · intro hab
    apply perm_of_prod_eq_prod
    · simpa only [List.prod_ofFn, primeTupleProduct] using hab
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact Nat.prime_iff.mp (hP _ (a i).property)
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact Nat.prime_iff.mp (hP _ (b i).property)
  · intro hab
    simpa only [List.prod_ofFn, primeTupleProduct] using hab.prod_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_product_fiber_card_le_factorial (P : Finset ℕ)
    (hP : ∀ p ∈ P, Nat.Prime p) (j n : ℕ) :
    ((Finset.univ : Finset (Fin j → P)).filter
      (fun a => primeTupleProduct P j a = n)).card ≤ j.factorial := by
  classical
  let fiber := (Finset.univ : Finset (Fin j → P)).filter
    (fun a => primeTupleProduct P j a = n)
  change fiber.card ≤ j.factorial
  by_cases hf : fiber.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hf
    let L : (Fin j → P) → List ℕ := fun a => List.ofFn (fun r => (a r).val)
    have hL : Function.Injective L := by
      intro a b hab
      have hv := List.ofFn_injective hab
      funext i
      exact Subtype.ext (congrFun hv i)
    have hsub : fiber.image L ⊆ (L a₀).permutations.toFinset := by
      intro l hl
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      apply List.mem_toFinset.mpr
      apply List.mem_permutations.mpr
      apply (prime_tuple_product_eq_iff_perm P hP j a a₀).mp
      exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp ha₀).2.symm
    calc
      fiber.card = (fiber.image L).card := (Finset.card_image_of_injective fiber hL).symm
      _ ≤ (L a₀).permutations.toFinset.card := Finset.card_le_card hsub
      _ ≤ (L a₀).permutations.length := List.toFinset_card_le _
      _ = j.factorial := by simp [List.length_permutations, L]
  · have he : fiber = ∅ := Finset.not_nonempty_iff_eq_empty.mp hf
    simp [he]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_complex_sum_norm_sq_le_card {X : Type*} (s : Finset X) (a : X → ℂ) :
    ‖∑ x ∈ s, a x‖ ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, ‖a x‖ ^ 2 := by
  exact ((sq_le_sq₀ (norm_nonneg _) (sum_nonneg fun x _ => norm_nonneg (a x))).mpr
    (norm_sum_le s a)).trans (sq_sum_le_card_mul_sum_sq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fiber_sum_mul {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (a : X → ℂ) (b : Y → ℂ) :
    (∑ y ∈ univ.image f, (∑ x ∈ univ.filter (fun x => f x = y), a x) * b y) =
      ∑ x, a x * b (f x) := by
  calc
    _ = ∑ y ∈ univ.image f, ∑ x ∈ univ.filter (fun x => f x = y), a x * b (f x) := by
      apply sum_congr rfl
      intro y _
      rw [sum_mul]
      apply sum_congr rfl
      intro x hx
      rw [(mem_filter.mp hx).2]
    _ = _ := sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fiber_sum_norm_sq_le {X Y : Type*} [Fintype X] [DecidableEq Y]
    (f : X → Y) (a : X → ℂ) (M : ℕ)
    (hM : ∀ y ∈ univ.image f, (univ.filter (fun x => f x = y)).card ≤ M) :
    (∑ y ∈ univ.image f, ‖∑ x ∈ univ.filter (fun x => f x = y), a x‖ ^ 2) ≤
      (M : ℝ) * ∑ x, ‖a x‖ ^ 2 := by
  calc
    _ ≤ ∑ y ∈ univ.image f, (M : ℝ) * ∑ x ∈ univ.filter (fun x => f x = y), ‖a x‖ ^ 2 := by
      apply sum_le_sum
      intro y hy
      exact (finite_complex_sum_norm_sq_le_card _ a).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hM y hy)) (sum_nonneg fun x _ => sq_nonneg _))
    _ = _ := by
      rw [← mul_sum, sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx)]
end Bounty
end
section
open Finset Set MeasureTheory
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def occupiedUnitIntervals (indices : Finset ℤ) (E : Set ℝ) : Finset ℤ :=
  indices.filter (fun j => ∃ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), t ∈ E)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_occupiedUnitIntervals (indices : Finset ℤ) (E : Set ℝ) (j : ℤ) :
    j ∈ occupiedUnitIntervals indices E ↔
      j ∈ indices ∧ ∃ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), t ∈ E := by
  simp only [occupiedUnitIntervals, Finset.mem_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def occupiedUnitIntervalPoint (E : Set ℝ) (j : ℤ) : ℝ :=
  if h : ∃ t ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1), t ∈ E then h.choose else (j : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem occupiedUnitIntervalPoint_spec (indices : Finset ℤ) (E : Set ℝ) (j : ℤ)
    (hj : j ∈ occupiedUnitIntervals indices E) :
    occupiedUnitIntervalPoint E j ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧
      occupiedUnitIntervalPoint E j ∈ E := by
  have h := ((mem_occupiedUnitIntervals indices E j).mp hj).2
  rw [occupiedUnitIntervalPoint, dif_pos h]
  exact h.choose_spec
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unitIntervalResidue (j : ℤ) : Fin 3 :=
  ⟨(j % 3).toNat, by
    have h0 := Int.emod_nonneg j (by norm_num : (3 : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos j (by norm_num : (0 : ℤ) < 3)
    omega⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_interval_residue_separated {i j : ℤ} {x y : ℝ}
    (hx : x ∈ Set.Icc (i : ℝ) ((i : ℝ) + 1))
    (hy : y ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1))
    (hres : unitIntervalResidue i = unitIntervalResidue j) (hne : i ≠ j) :
    1 ≤ |x - y| := by
  have he := congrArg Fin.val hres
  dsimp only [unitIntervalResidue] at he
  have hi0 := Int.emod_nonneg i (by norm_num : (3 : ℤ) ≠ 0)
  have hj0 := Int.emod_nonneg j (by norm_num : (3 : ℤ) ≠ 0)
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hgap : i + 3 ≤ j := by omega
    have hgapR : (i : ℝ) + 3 ≤ (j : ℝ) := by exact_mod_cast hgap
    have habs : y - x ≤ |x - y| := by
      simpa only [abs_sub_comm] using le_abs_self (y - x)
    linarith [hx.2, hy.1]
  · have hgap : j + 3 ≤ i := by omega
    have hgapR : (j : ℝ) + 3 ≤ (i : ℝ) := by exact_mod_cast hgap
    have habs := le_abs_self (x - y)
    linarith [hy.2, hx.1]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_interval_residue_card_sum (indices : Finset ℤ) :
    (∑ r : Fin 3, (indices.filter (fun j => unitIntervalResidue j = r)).card) = indices.card := by
  exact (Finset.card_eq_sum_card_fiberwise
    (s := indices) (t := Finset.univ) (f := unitIntervalResidue)
    (fun _ _ => Finset.mem_univ _)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem occupied_unit_intervals_card_energy_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (indices : Finset ℤ) (E : Set ℝ) (F F' : ℝ → H) {a b η K Q : ℝ}
    (hab : a ≤ b) (hleft : ∀ j ∈ indices, a ≤ (j : ℝ))
    (hright : ∀ j ∈ indices, (j : ℝ) + 2 ≤ b)
    (hη : 0 < η) (hE : ∀ t ∈ E, η ≤ ‖F t‖)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    (hK : 0 < K) (henergy : (∫ t in a..b, ‖F t‖ ^ 2) ≤ Q)
    (hderiv : (∫ t in a..b, ‖F' t‖ ^ 2) ≤ K ^ 2 * Q) :
    ((occupiedUnitIntervals indices E).card : ℝ) * η ^ 2 ≤ 3 * (1 + 2 * K) * Q := by
  let occupied := occupiedUnitIntervals indices E
  let point := occupiedUnitIntervalPoint E
  have hpoint : ∀ j ∈ occupied, point j ∈ Set.Icc (j : ℝ) ((j : ℝ) + 1) ∧ point j ∈ E :=
    fun j hj => occupiedUnitIntervalPoint_spec indices E j hj
  have hclass (r : Fin 3) :
      ((occupied.filter (fun j => unitIntervalResidue j = r)).card : ℝ) * η ^ 2 ≤
        (1 + 2 * K) * Q := by
    let cls := occupied.filter (fun j => unitIntervalResidue j = r)
    have hoc : ∀ j ∈ cls, j ∈ occupied := fun j hj => (Finset.mem_filter.mp hj).1
    have hidx : ∀ j ∈ cls, j ∈ indices := fun j hj =>
      ((mem_occupiedUnitIntervals indices E j).mp (hoc j hj)).1
    have hsamp := separated_samples_norm_sq_le_energy cls point
      (δ := 1) (by norm_num) hab
      (fun j hj => (hleft j (hidx j hj)).trans (hpoint j (hoc j hj)).1.1)
      (fun j hj => by linarith [(hpoint j (hoc j hj)).1.2, hright j (hidx j hj)])
      (fun i hi j hj hij => unit_interval_residue_separated
        (hpoint i (hoc i hi)).1 (hpoint j (hoc j hj)).1
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij)
      F F' hF hF' hK henergy hderiv
    have hlow : (cls.card : ℝ) * η ^ 2 ≤ ∑ j ∈ cls, ‖F (point j)‖ ^ 2 := by
      calc
        (cls.card : ℝ) * η ^ 2 = ∑ _j ∈ cls, η ^ 2 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun j hj =>
          pow_le_pow_left₀ hη.le (hE (point j) (hpoint j (hoc j hj)).2) 2)
    exact hlow.trans (by simpa only [inv_one] using hsamp)
  have hsum := Finset.sum_le_sum (fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hclass r)
  have hcard : (∑ r : Fin 3, ((occupied.filter (fun j => unitIntervalResidue j = r)).card : ℝ)) =
      (occupied.card : ℝ) := by
    exact_mod_cast unit_interval_residue_card_sum occupied
  rw [← Finset.sum_mul, hcard] at hsum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
    mul_assoc] using hsum
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeMomentDegree (Y P : ℝ) : ℕ :=
  ⌊Real.log Y / Real.log (2 * P)⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_degree_log_bounds {Y P : ℝ} (hY : 1 ≤ Y) (hP : 1 < 2 * P) :
    (primeMomentDegree Y P : ℝ) * Real.log (2 * P) ≤ Real.log Y ∧
      Real.log Y < (primeMomentDegree Y P + 1 : ℝ) * Real.log (2 * P) := by
  have hd : 0 < Real.log (2 * P) := Real.log_pos hP
  have hn : 0 ≤ Real.log Y / Real.log (2 * P) :=
    div_nonneg (Real.log_nonneg hY) hd.le
  exact ⟨(le_div_iff₀ hd).mp (Nat.floor_le hn),
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_degree_power_bounds {Y P : ℝ} (hY : 1 ≤ Y) (hP : 1 < 2 * P) :
    (2 * P) ^ primeMomentDegree Y P ≤ Y ∧
      Y < (2 * P) ^ (primeMomentDegree Y P + 1) := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hp : 0 < 2 * P := zero_lt_one.trans hP
  obtain ⟨hlo, hhi⟩ := prime_moment_degree_log_bounds hY hP
  constructor
  · apply (Real.log_le_log_iff (pow_pos hp _) hy).mp
    simpa only [Real.log_pow] using hlo
  · apply (Real.log_lt_log_iff hy (pow_pos hp _)).mp
    simpa only [Real.log_pow, Nat.cast_add, Nat.cast_one] using hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_degree_le {Y P L a c : ℝ}
    (hL : 0 < L) (hY : 1 ≤ Y)
    (hlogY : Real.log Y ≤ c * L) (hP : Real.exp (L ^ a) / 2 ≤ P) :
    (primeMomentDegree Y P : ℝ) ≤ c * L ^ (1 - a) := by
  have hLa : 0 < L ^ a := Real.rpow_pos_of_pos hL a
  have hP2 : Real.exp (L ^ a) ≤ 2 * P := by linarith
  have hP1 : 1 < 2 * P := (Real.one_lt_exp_iff.mpr hLa).trans_le hP2
  have hlogP : L ^ a ≤ Real.log (2 * P) :=
    (Real.le_log_iff_exp_le (zero_lt_one.trans hP1)).mpr hP2
  have hj := (prime_moment_degree_log_bounds hY hP1).1
  have hprod : (primeMomentDegree Y P : ℝ) * L ^ a ≤ c * L :=
    (mul_le_mul_of_nonneg_left hlogP (Nat.cast_nonneg _)).trans (hj.trans hlogY)
  calc
    (primeMomentDegree Y P : ℝ) ≤ c * L / L ^ a := (le_div_iff₀ hLa).mpr hprod
    _ = c * L ^ (1 - a) := by rw [Real.rpow_sub hL, Real.rpow_one]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_factorial_le (j : ℕ) :
    (j.factorial : ℝ) ≤ (max 1 (j : ℝ)) ^ j := by
  have h : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_scalar_budget {Y P B T : ℝ}
    (hY : 1 ≤ Y) (hP : 1 < 2 * P) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    B * Y * (primeMomentDegree Y P).factorial * (T / P) ^ primeMomentDegree Y P ≤
      B * (2 * P) * (2 * T * max 1 (primeMomentDegree Y P : ℝ)) ^
        primeMomentDegree Y P := by
  let j := primeMomentDegree Y P
  have hp : 0 < P := by linarith
  have hy := (prime_moment_degree_power_bounds hY hP).2.le
  have hj := prime_moment_factorial_le j
  calc
    B * Y * (j.factorial : ℝ) * (T / P) ^ j ≤
        B * (2 * P) ^ (j + 1) * (max 1 (j : ℝ)) ^ j * (T / P) ^ j := by
      gcongr
    _ = B * (2 * P) * (2 * T * max 1 (j : ℝ)) ^ j := by
      have he : (2 * P) * max 1 (j : ℝ) * (T / P) = 2 * T * max 1 (j : ℝ) := by
        field_simp
      calc
        _ = B * (2 * P) * ((2 * P) * max 1 (j : ℝ) * (T / P)) ^ j := by
          simp only [mul_pow, pow_succ]
          ring
        _ = _ := by rw [he]
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_moment_sampling_overhead_le (Y R : ℝ) (hY : 1 ≤ Y)
    (hR : 0 ≤ R) (hRY : R ≤ Y) :
    3 * (1 + 2 * (1 + Real.log (⌈Y⌉₊ : ℝ))) *
      ((2 * (⌈R⌉₊ : ℝ) + 3) +
        4 * (⌈Y⌉₊ : ℝ) * (1 + Real.log (⌈Y⌉₊ : ℝ))) ≤
      512 * Y * (1 + Real.log Y) ^ 2 := by
  have hYpos : 0 < Y := by linarith
  have hNY : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have hNpos : (0 : ℝ) < (⌈Y⌉₊ : ℝ) := hYpos.trans_le hNY
  have hN : (⌈Y⌉₊ : ℝ) ≤ 2 * Y := by
    have := Nat.ceil_lt_add_one hYpos.le
    linarith
  have hRc : (⌈R⌉₊ : ℝ) ≤ Y + 1 := by
    have := Nat.ceil_lt_add_one hR
    linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlogN : 0 ≤ Real.log (⌈Y⌉₊ : ℝ) := Real.log_nonneg (hY.trans hNY)
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlog : Real.log (⌈Y⌉₊ : ℝ) ≤ 1 + Real.log Y := by
    have hh := Real.log_le_log hNpos hN
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hYpos)] at hh
    linarith
  let L := 1 + Real.log Y
  let Z := 1 + Real.log (⌈Y⌉₊ : ℝ)
  have hL : 1 ≤ L := by dsimp only [L]; linarith
  have hZ0 : 0 ≤ Z := by dsimp only [Z]; linarith
  have hZ : Z ≤ 2 * L := by dsimp only [Z, L]; linarith
  have hsamp : 3 * (1 + 2 * Z) ≤ 18 * L := by linarith
  have hYL : Y ≤ Y * L := by nlinarith
  have hNZ : (⌈Y⌉₊ : ℝ) * Z ≤ (2 * Y) * (2 * L) :=
    mul_le_mul hN hZ hZ0 (by positivity)
  have hmoment : (2 * (⌈R⌉₊ : ℝ) + 3) + 4 * (⌈Y⌉₊ : ℝ) * Z ≤
      23 * Y * L := by nlinarith
  change 3 * (1 + 2 * Z) * ((2 * (⌈R⌉₊ : ℝ) + 3) + 4 * (⌈Y⌉₊ : ℝ) * Z) ≤
    512 * Y * L ^ 2
  calc
    _ ≤ (18 * L) * (23 * Y * L) :=
      mul_le_mul hsamp hmoment (by positivity) (by positivity)
    _ = 414 * Y * L ^ 2 := by ring
    _ ≤ 512 * Y * L ^ 2 := by nlinarith [sq_nonneg L]
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_moment_exp_le_rpow {a beta K d ε : ℝ}
    (ha : 0 < a) (hbeta : beta < 1) (hK : 0 ≤ K) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 0 < Y → d * L ≤ Real.log Y →
      Real.exp (K * (L ^ beta + L ^ (1 - a) * Real.log L)) ≤ Y ^ ε := by
  have hbudget : 0 < ε * d / 2 := by positivity
  filter_upwards [
    eventually_mul_rpow_log_add_le_rpow (a := beta) (b := 1)
      zero_lt_one hbeta hbudget K 0,
    eventually_mul_rpow_log_add_le_rpow (a := 1 - a) (b := 1)
      zero_lt_one (by linarith : 1 - a < 1) hbudget K 0,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (0 : ℝ)] with L hfirst hsecond hlogL hL
  intro Y hY hscale
  simp only [add_zero, Real.rpow_one] at hfirst hsecond
  have hfirst' : K * L ^ beta ≤ K * L ^ beta * Real.log L :=
    le_mul_of_one_le_right (mul_nonneg hK (Real.rpow_nonneg hL.le beta)) hlogL
  have hexponent : K * (L ^ beta + L ^ (1 - a) * Real.log L) ≤ ε * (d * L) := by
    nlinarith only [hfirst'.trans hfirst, hsecond]
  calc
    _ ≤ Real.exp (ε * Real.log Y) := Real.exp_le_exp.mpr
      (hexponent.trans (mul_le_mul_of_nonneg_left hscale hε.le))
    _ = Y ^ ε := by rw [Real.rpow_def_of_pos hY]; congr 1; ring
end Bounty
end
section
open scoped BigOperators
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_floor_injective {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ d i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |d i - d j|) :
    Set.InjOn (fun i => Nat.floor (d i)) s := by
  intro i hi j hj he
  dsimp only at he
  by_contra hij
  have h := hsep i hi j hj hij
  have hi0 := Nat.floor_le (h0 i hi)
  have hj0 := Nat.floor_le (h0 j hj)
  have hi1 := Nat.lt_floor_add_one (d i)
  have hj1 := Nat.lt_floor_add_one (d j)
  rw [he] at hi0 hi1
  have habs : |d i - d j| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem separated_positive_reciprocal_sum {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (N : ℕ) (h1 : ∀ i ∈ s, 1 ≤ d i) (hN : ∀ i ∈ s, d i ≤ N)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |d i - d j|) :
    (∑ i ∈ s, (1 + d i)⁻¹) ≤ 1 + Real.log N := by
  classical
  have hinj := separated_floor_injective s d (fun i hi => le_trans (by norm_num) (h1 i hi)) hsep
  have hsub : s.image (fun i => Nat.floor (d i)) ⊆ Finset.Icc 1 N := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_floor_iff (d i)).mpr (h1 i hi), Nat.floor_le_of_le (hN i hi)⟩
  calc
    _ ≤ ∑ i ∈ s, ((Nat.floor (d i) : ℕ) : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hfloor : (1 : ℝ) ≤ Nat.floor (d i) := by exact_mod_cast (Nat.one_le_floor_iff (d i)).mpr (h1 i hi)
      exact inv_anti₀ (lt_of_lt_of_le (by norm_num) hfloor)
        (le_trans (Nat.floor_le (le_trans (by norm_num) (h1 i hi))) (by linarith))
    _ = ∑ k ∈ s.image (fun i => Nat.floor (d i)), (k : ℝ)⁻¹ := by rw [Finset.sum_image hinj]
    _ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = (harmonic N : ℝ) := by
      simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    _ ≤ _ := harmonic_le_one_add_log N
end Bounty
end
section
open scoped BigOperators ComplexConjugate InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_gram_energy_le {I X : Type*} [Fintype I] [Fintype X]
    (K : I → X → ℂ) (c : X → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i, (∑ j, ‖∑ n, K i n * conj (K j n)‖) ≤ B) :
    (∑ i, ‖∑ n, K i n * c n‖ ^ 2) ≤ B * ∑ n, ‖c n‖ ^ 2 := by
  let u : I → EuclideanSpace ℂ X := fun i =>
    finiteMeasureVector (fun _ => 1) (fun n => conj (K i n))
  have h := finite_gram_row_analysis_sq u hB (fun i => by
    simpa only [u, finite_measure_vector_inner _ (fun _ => zero_le_one),
      Complex.ofReal_one, one_mul, starRingEnd_self_apply] using hrow i)
    (finiteMeasureVector (fun _ => 1) c)
  simpa only [u, finite_measure_vector_inner _ (fun _ => zero_le_one),
    finite_measure_vector_norm_sq _ (fun _ => zero_le_one), Complex.ofReal_one,
    one_mul, starRingEnd_self_apply] using h
end Bounty
end
section
open Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unitIntervalEnergySup (f : ℝ → ℂ) (j : ℤ) : ℝ :=
  sSup ((fun t => ‖f t‖ ^ 2) '' Icc (j : ℝ) ((j : ℝ) + 1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_unit_interval_energy_max (f : ℝ → ℂ) (hf : Continuous f) (j : ℤ) :
    ∃ t ∈ Icc (j : ℝ) ((j : ℝ) + 1), unitIntervalEnergySup f j = ‖f t‖ ^ 2 := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by linarith : (j : ℝ) ≤ (j : ℝ) + 1)) (hf.norm.pow 2).continuousOn
  refine ⟨t, ht, ?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨mem_image_of_mem _ ht, ?_⟩
  rintro y ⟨v, hv, rfl⟩
  exact hmax hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_interval_energy_sup_nonneg (f : ℝ → ℂ) (hf : Continuous f) (j : ℤ) :
    0 ≤ unitIntervalEnergySup f j := by
  obtain ⟨t, _, ht⟩ := exists_unit_interval_energy_max f hf j
  rw [ht]
  positivity
end Bounty
end
section
open Set
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def mixedForwardDifference : List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], f, x => f x
  | h :: hs, f, x => mixedForwardDifference hs f (x+h) - mixedForwardDifference hs f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_forward_difference_const_mul
    (hs : List ℝ) (f : ℝ → ℝ) (a x : ℝ) :
    mixedForwardDifference hs (fun y => a * f y) x = a * mixedForwardDifference hs f x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih => simp only [mixedForwardDifference, ih]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_forward_difference_hasDerivAt
    (hs : List ℝ) (f g : ℝ → ℝ) (c : ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h)
    (hfg : ∀ x, c < x → HasDerivAt f (g x) x)
    (x : ℝ) (hx : c < x) :
    HasDerivAt (mixedForwardDifference hs f) (mixedForwardDifference hs g x) x := by
  induction hs generalizing x with
  | nil => exact hfg x hx
  | cons h hs ih =>
    have hh : 0 ≤ h := hhs h (by simp)
    have htail : ∀ a ∈ hs, 0 ≤ a := fun a ha => hhs a (by simp [ha])
    have hp := (ih htail (x+h) (by linarith)).comp x ((hasDerivAt_id x).add_const h)
    simpa only [mixedForwardDifference, one_mul, mul_one, Function.comp_def, id_eq, Pi.sub_apply, Pi.sub_def] using hp.sub (ih htail x hx)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mixed_forward_difference_mean_value
    (hs : List ℝ) (F : ℕ → ℝ → ℝ) (c : ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h)
    (hF : ∀ k x, c < x → HasDerivAt (F k) (F (k+1) x) x)
    (k : ℕ) (x : ℝ) (hx : c < x) :
    ∃ y ∈ Icc x (x+hs.sum),
      mixedForwardDifference hs (F k) x = hs.prod * F (k+hs.length) y := by
  induction hs generalizing k x with
  | nil => exact ⟨x, by simp, by simp [mixedForwardDifference]⟩
  | cons h hs ih =>
    have hh : 0 ≤ h := hhs h (by simp)
    have htail : ∀ a ∈ hs, 0 ≤ a := fun a ha => hhs a (by simp [ha])
    have hsum : 0 ≤ hs.sum := List.sum_nonneg htail
    by_cases hzero : h = 0
    · subst h
      exact ⟨x, by simpa using hsum, by simp [mixedForwardDifference]⟩
    have hhpos : 0 < h := lt_of_le_of_ne hh (Ne.symm hzero)
    have hder : ∀ y, c < y →
        HasDerivAt (mixedForwardDifference hs (F k))
          (mixedForwardDifference hs (F (k+1)) y) y :=
      fun y hy => mixed_forward_difference_hasDerivAt hs (F k) (F (k+1)) c
        htail (hF k) y hy
    obtain ⟨y, hy, hyeq⟩ := exists_hasDerivAt_eq_slope
      (mixedForwardDifference hs (F k)) (mixedForwardDifference hs (F (k+1)))
      (show x < x+h by linarith)
      (fun y hy => (hder y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy => hder y (by linarith [hy.1]))
    obtain ⟨z, hz, hzeq⟩ := ih htail (k+1) y (by linarith [hy.1])
    refine ⟨z, ?_, ?_⟩
    · simp only [List.sum_cons, mem_Icc]
      constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]
    · have heq : mixedForwardDifference (h::hs) (F k) x =
          h * mixedForwardDifference hs (F (k+1)) y := by
        dsimp only [mixedForwardDifference]
        have hd : x+h-x = h := by ring
        rw [hd] at hyeq
        exact (eq_div_iff hzero).mp hyeq |>.symm.trans (mul_comm _ _)
      rw [heq, hzeq]
      simp only [List.prod_cons, List.length_cons]
      have hk : k+1+hs.length = k+(hs.length+1) := by omega
      rw [hk]
      ring
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def vanDerCorputScalarBound (H B : ℝ) : ℕ → ℝ
  | 0 => B
  | m+1 => Real.sqrt (2/H+4*vanDerCorputScalarBound H B m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem van_der_corput_scalar_bound_nonneg (H B : ℝ) (hB : 0 ≤ B) (m : ℕ) :
    0 ≤ vanDerCorputScalarBound H B m := by
  cases m with
  | zero => exact hB
  | succ m => exact Real.sqrt_nonneg _
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedSquareRoot : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => Real.sqrt (repeatedSquareRoot n x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_square_root_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ repeatedSquareRoot n x := by
  cases n with
  | zero => exact hx
  | succ n => exact Real.sqrt_nonneg _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_square_root_le_one (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    repeatedSquareRoot n x ≤ 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact Real.sqrt_le_one.mpr ih
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem le_repeated_square_root (n : ℕ) {x : ℝ} (hx : x ≤ 1) :
    x ≤ repeatedSquareRoot n x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (Real.le_sqrt_self_iff.mpr (repeated_square_root_le_one n hx))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_square_root_eq_rpow (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    repeatedSquareRoot n x = x^((2:ℝ)^n)⁻¹ := by
  induction n with
  | zero => simp [repeatedSquareRoot]
  | succ n ih =>
    change Real.sqrt (repeatedSquareRoot n x) = _
    rw [ih,Real.sqrt_eq_rpow,← Real.rpow_mul hx]
    congr 1
    rw [pow_succ]
    field_simp
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_derivative_order_interval (K : ℕ) (v ε : ℝ)
    (hε : 0 < ε) (hεhalf : ε ≤ 1/2) (hv : 1 ≤ v) (hvK : v ≤ K-ε) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ K ∧ (k : ℝ)-2+ε ≤ v ∧ v ≤ (k : ℝ)-ε := by
  refine ⟨Nat.ceil (v+ε), ?_, ?_, ?_, ?_⟩
  · have h : 1+1 ≤ Nat.ceil (v+ε) := Nat.add_one_le_ceil_iff.mpr (by norm_num; linarith)
    exact h
  · apply Nat.ceil_le.mpr
    linarith
  · have h := Nat.ceil_lt_add_one (show 0 ≤ v+ε by linarith)
    linarith
  · have h := Nat.le_ceil (v+ε)
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_derivative_order_power_band (K : ℕ) (N u ε : ℝ)
    (hN : 1 < N) (hε : 0 < ε) (hεhalf : ε ≤ 1/2)
    (hu : N ≤ u) (huK : u ≤ N^((K : ℝ)-ε)) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ K ∧ N^((k : ℝ)-2+ε) ≤ u ∧ u ≤ N^((k : ℝ)-ε) := by
  have hup : 0 < u := lt_of_lt_of_le (by linarith) hu
  have hv : 1 ≤ Real.logb N u := (Real.le_logb_iff_rpow_le hN hup).mpr (by simpa using hu)
  have hvK : Real.logb N u ≤ (K : ℝ)-ε := (Real.logb_le_iff_le_rpow hN hup).mpr huK
  obtain ⟨k,hk2,hkK,hlo,hhi⟩ := exists_derivative_order_interval K (Real.logb N u) ε hε hεhalf hv hvK
  exact ⟨k,hk2,hkK,(Real.le_logb_iff_rpow_le hN hup).mp hlo,
    (Real.logb_le_iff_le_rpow hN hup).mp hhi⟩
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem derivative_decay_exponent_eq (ε : ℝ) (k : ℕ) (hk : 2 ≤ k) :
    (ε/(2*(k : ℝ)))/(2:ℝ)^(k-2) = ε/((k : ℝ)*(2:ℝ)^(k-1)) := by
  have he : k-1 = k-2+1 := by omega
  rw [he,pow_succ,div_div]
  congr 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem derivative_decay_exponent_antitone {ε : ℝ} (hε : 0 ≤ ε) {k K : ℕ}
    (hk : 2 ≤ k) (hkK : k ≤ K) :
    ε/((K : ℝ)*(2:ℝ)^(K-1)) ≤ ε/((k : ℝ)*(2:ℝ)^(k-1)) := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  apply div_le_div_of_nonneg_left hε (mul_pos hkR (by positivity))
  apply mul_le_mul
  · exact_mod_cast hkK
  · exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right hkK 1)
  · positivity
  · positivity
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteMarkedVertex {T : Type*} [Fintype T]
    (marked : Finset T) (hit : T → Prop) (q : ℝ) : ℝ :=
  ∏ p, if p ∈ marked then (if hit p then 1 else 0) else if hit p then q else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_marked_vertex_factor {T : Type*} [Fintype T]
    (marked : Finset T) (hit : T → Prop) (q : ℝ) :
    finiteMarkedVertex marked hit q =
      (∏ p ∈ marked, if hit p then (1 : ℝ) else 0) *
        q ^ ((univ \ marked).filter hit).card := by
  classical
  rw [← unmarked_damping_product]
  have hi : (∏ p ∈ marked, if hit p then (1 : ℝ) else 0) =
      ∏ p, if p ∈ marked then (if hit p then (1 : ℝ) else 0) else 1 := by
    simpa only [filter_mem_eq_inter, univ_inter] using
      (prod_filter (s := (univ : Finset T)) (fun p => p ∈ marked)
        (fun p => if hit p then (1 : ℝ) else 0))
  rw [hi, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hm : p ∈ marked <;> by_cases hh : hit p <;>
    simp [hm, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_shared_vertex_removal {T : Type*} [Fintype T]
    (marked shared : Finset T) (hit fullHit : T → Prop) (q : ℝ)
    (hsub : shared ⊆ marked) (hfull : ∀ p, fullHit p ↔ p ∈ shared ∨ hit p) :
    finiteMarkedVertex marked fullHit q *
        (∏ p ∈ shared, if hit p then q else 1) =
      finiteMarkedVertex (marked \ shared) hit q := by
  classical
  have hs : (∏ p ∈ shared, if hit p then q else 1) =
      ∏ p, if p ∈ shared then (if hit p then q else 1) else 1 := by
    simpa only [filter_mem_eq_inter, univ_inter] using
      (prod_filter (s := (univ : Finset T)) (fun p => p ∈ shared)
        (fun p => if hit p then q else 1))
  rw [hs, finiteMarkedVertex, finiteMarkedVertex, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p _
  by_cases hs : p ∈ shared
  · have hm := hsub hs
    have hf := (hfull p).mpr (Or.inl hs)
    by_cases hh : hit p <;> simp [hs, hm, hf, hh]
  · have hf : fullHit p ↔ hit p := by simpa only [hs, false_or] using hfull p
    by_cases hm : p ∈ marked <;> by_cases hh : hit p <;> simp [hs, hm, hf, hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_vertex_weight_as_finite {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (L : PhysicalMarkLists P J ell) (q : ℝ) (n : ℤ) :
    physicalVertexWeight L q n =
      finiteMarkedVertex (physicalMarkedPrimes L)
        (fun p : PhysicalPrime P => (p.2.val : ℤ) ∣ n) q := by
  rw [physical_vertex_weight_factor, finite_marked_vertex_factor]
  congr 1
  · apply prod_congr rfl
    intro p _
    split_ifs <;> rfl
  · congr 2
    ext p
    simp only [mem_filter, mem_sdiff]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_forbidden_mass_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (T : Finset P) (a₀ : ℝ) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if ∃ a, aux a ∈ T then 1 else 0)) ≤
        (Fintype.card A : ℝ) * T.card * a₀ := by
  have he (aux : A → P) : (∃ a, aux a ∈ T) ↔ ∃ a, ∃ p : T, aux a = p.val := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, ⟨aux a, ha⟩, rfl⟩
    · rintro ⟨a, p, hp⟩
      exact ⟨a, hp ▸ p.property⟩
  simp_rw [he]
  simpa only [Fintype.card_coe] using
    clean_auxiliary_hits_mass_le (A := A) μ hμ0 hμ (fun p : T => p.val) a₀ hatom
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_two_coordinate_mass {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ : ∑ p, μ p = 1) (a b : A) (hab : a ≠ b) (f g : P → ℝ) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux * f (aux a) * g (aux b)) =
      (∑ p, μ p * f p) * ∑ p, μ p * g p := by
  let factors (i : A) (p : P) := μ p * (if i = a then f p else if i = b then g p else 1)
  have hp (aux : A → P) :
      cleanAuxiliaryWeight μ aux * f (aux a) * g (aux b) = ∏ i, factors i (aux i) := by
    simp only [factors, prod_mul_distrib, cleanAuxiliaryWeight]
    rw [mul_assoc]
    congr 1
    rw [prod_eq_mul_of_mem a b (mem_univ _) (mem_univ _) hab]
    · simp only [ite_true, if_neg (Ne.symm hab)]
    · rintro i _ ⟨hia, hib⟩
      simp [hia, hib]
  simp_rw [hp]
  rw [← Fintype.prod_sum factors, prod_eq_mul_of_mem a b (mem_univ _) (mem_univ _) hab]
  · simp [factors, Ne.symm hab]
  · rintro i _ ⟨hia, hib⟩
    simpa only [factors, if_neg hia, if_neg hib, mul_one] using hμ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_pair_collision_mass_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (a b : A) (hab : a ≠ b) (a₀ : ℝ) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if aux a = aux b then 1 else 0)) ≤ a₀ := by
  have he (aux : A → P) : (if aux a = aux b then (1 : ℝ) else 0) =
      ∑ p, (if aux a = p then (1 : ℝ) else 0) * (if aux b = p then 1 else 0) := by
    simp [eq_comm]
  simp_rw [he, mul_sum, ← mul_assoc]
  rw [sum_comm]
  calc
    _ = ∑ p, μ p * μ p := by
      apply sum_congr rfl
      intro p _
      rw [clean_auxiliary_two_coordinate_mass μ hμ a b hab
        (fun z => if z = p then 1 else 0) (fun z => if z = p then 1 else 0)]
      simp
    _ ≤ ∑ p, μ p * a₀ :=
      sum_le_sum (fun p _ => mul_le_mul_of_nonneg_left (hatom p) (hμ0 p))
    _ = a₀ := by rw [← sum_mul, hμ, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_repeated_mass_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if ¬Function.Injective aux then 1 else 0)) ≤
        (Fintype.card A : ℝ)^2 * a₀ := by
  have he (aux : A → P) : ¬Function.Injective aux ↔
      ∃ z : A × A, z.1 ≠ z.2 ∧ aux z.1 = aux z.2 := by
    constructor
    · intro h
      by_contra hn
      apply h
      intro a b hab
      by_contra hne
      exact hn ⟨⟨a, b⟩, hne, hab⟩
    · rintro ⟨⟨a, b⟩, hne, he⟩ hi
      exact hne (hi he)
  have hu := clean_weighted_exists_le_sum (Ω := A → P) (J := A × A)
    (fun aux => cleanAuxiliaryWeight μ aux)
    (fun aux => prod_nonneg (fun i _ => hμ0 (aux i)))
    (fun z aux => z.1 ≠ z.2 ∧ aux z.1 = aux z.2)
  calc
    _ ≤ ∑ z : A × A, ∑ aux : A → P, cleanAuxiliaryWeight μ aux *
        (if z.1 ≠ z.2 ∧ aux z.1 = aux z.2 then 1 else 0) := by
      convert hu using 1
      · apply sum_congr rfl
        intro aux _
        congr 1
        by_cases hi : ¬Function.Injective aux
        · rw [if_pos hi, if_pos ((he aux).mp hi)]
        · rw [if_neg hi, if_neg (fun h => hi ((he aux).mpr h))]
      · apply sum_congr rfl
        intro z _
        apply sum_congr rfl
        intro aux _
        congr 1
        split_ifs <;> rfl
    _ ≤ ∑ _z : A × A, a₀ := by
      apply sum_le_sum
      intro z _
      by_cases hz : z.1 = z.2
      · simpa only [hz, ne_eq, not_true_eq_false, false_and, if_false, mul_zero, sum_const_zero] using ha₀
      · have heq : (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
            (if z.1 ≠ z.2 ∧ aux z.1 = aux z.2 then 1 else 0)) =
          ∑ aux : A → P, cleanAuxiliaryWeight μ aux *
            (if aux z.1 = aux z.2 then 1 else 0) := by
          apply sum_congr rfl
          intro aux _
          by_cases he : aux z.1 = aux z.2 <;> simp [hz, he]
        rw [heq]
        exact clean_auxiliary_pair_collision_mass_le μ hμ0 hμ z.1 z.2 hz a₀ hatom
    _ = _ := by simp [Fintype.card_prod, pow_two, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_auxiliary_forbidden_or_repeated_mass_le {A P : Type*}
    [Fintype A] [DecidableEq A] [Fintype P]
    (μ : P → ℝ) (hμ0 : ∀ p, 0 ≤ μ p) (hμ : ∑ p, μ p = 1)
    (T : Finset P) (a₀ : ℝ) (ha₀ : 0 ≤ a₀) (hatom : ∀ p, μ p ≤ a₀) :
    (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
      (if (∃ a, aux a ∈ T) ∨ ¬Function.Injective aux then 1 else 0)) ≤
        (Fintype.card A : ℝ) * (T.card + Fintype.card A) * a₀ := by
  calc
    _ ≤ (∑ aux : A → P, cleanAuxiliaryWeight μ aux *
        (if ∃ a, aux a ∈ T then 1 else 0)) +
      ∑ aux : A → P, cleanAuxiliaryWeight μ aux *
        (if ¬Function.Injective aux then 1 else 0) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro aux _
      have hn : 0 ≤ cleanAuxiliaryWeight μ aux := prod_nonneg (fun i _ => hμ0 (aux i))
      by_cases hh : ∃ a, aux a ∈ T <;> by_cases hi : Function.Injective aux <;>
        simp [hh, hi, hn]
    _ ≤ (Fintype.card A : ℝ) * T.card * a₀ + (Fintype.card A : ℝ)^2 * a₀ :=
      (add_le_add) (clean_auxiliary_forbidden_mass_le μ hμ0 hμ T a₀ hatom)
        (clean_auxiliary_repeated_mass_le μ hμ0 hμ a₀ ha₀ hatom)
    _ = _ := by ring
end Bounty
end
end
