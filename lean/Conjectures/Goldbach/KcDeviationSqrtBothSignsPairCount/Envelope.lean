import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.FourthMoment

/-!
Integration of rational-arc envelopes (adapted from the verified modules
`KcDeviationNearPointGrh.ArcEnvelope` and `KcDeviationNearPointGrh.MomentCombine`), with a
moment splitting that uses an arbitrary lower moment on the minor arcs.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

namespace Env


theorem one_sided {K T : ℝ} (hK : 0 < K) (hT : 0 ≤ T) :
    (∫ x in (0 : ℝ)..T, 1/(1+K*x)^2) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have hne (x : ℝ) (hx : x ∈ Set.Icc 0 T) : 1+K*x ≠ 0 := by
    have hp := mul_nonneg hK.le hx.1
    linarith
  have hder (x : ℝ) (hx : x ∈ Set.uIcc 0 T) :
      HasDerivAt (fun u : ℝ => u/(1+K*u)) (f x) x := by
    rw [Set.uIcc_of_le hT] at hx
    have hid : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id x
    have hb : HasDerivAt (fun u : ℝ => 1+K*u) K x := by
      simpa using ((hid.const_mul K).const_add (1 : ℝ))
    refine (hid.div hb (hne x hx)).congr_deriv ?_
    dsimp [f]
    ring
  have hint : IntervalIntegrable f volume 0 T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hT
    exact continuousOn_const.div ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.pow 2)
      (fun x hx => pow_ne_zero 2 (hne x hx))
  change (∫ x in (0 : ℝ)..T, f x) ≤ 1/K
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
  simp only [mul_zero, add_zero, zero_div, sub_zero]
  have hp : 0 < 1+K*T := by linarith [mul_nonneg hK.le hT]
  exact (div_le_div_iff₀ hp hK).mpr (by nlinarith)

noncomputable def kernel (K c x : ℝ) : ℝ := 1 / (1 + K * |x - c|)^2

theorem kernel_nonneg (K c x : ℝ) : 0 ≤ kernel K c x := by
  unfold kernel
  positivity

theorem continuous_kernel {K : ℝ} (hK : 0 ≤ K) (c : ℝ) : Continuous (kernel K c) := by
  unfold kernel
  refine continuous_const.div
    ((continuous_const.add (continuous_const.mul ((continuous_id.sub continuous_const).abs))).pow 2) ?_
  intro x
  have ht : 0 ≤ K * |x-c| := mul_nonneg hK (abs_nonneg _)
  change (1 + K * |x-c|)^2 ≠ 0
  exact pow_ne_zero 2 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ht))

private theorem left_kernel_le {K c l : ℝ} (hK : 0 < K) (hl : l ≤ c) :
    (∫ x in l..c, kernel K c x) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have h : (∫ x in l..c, kernel K c x) = ∫ x in l..c, f (c-x) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hl]
    intro x hx
    have hx' : x ≤ c := hx.2
    simp only [kernel, f, abs_of_nonpos (sub_nonpos.mpr hx'), neg_sub]
  rw [h, intervalIntegral.integral_comp_sub_left, sub_self]
  exact one_sided hK (sub_nonneg.mpr hl)

private theorem right_kernel_le {K c u : ℝ} (hK : 0 < K) (hu : c ≤ u) :
    (∫ x in c..u, kernel K c x) ≤ 1/K := by
  let f : ℝ → ℝ := fun x => 1/(1+K*x)^2
  have h : (∫ x in c..u, kernel K c x) = ∫ x in c..u, f (x-c) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hu]
    intro x hx
    have hx' : c ≤ x := hx.1
    simp only [kernel, f, abs_of_nonneg (sub_nonneg.mpr hx')]
  rw [h, intervalIntegral.integral_comp_sub_right, sub_self]
  exact one_sided hK (sub_nonneg.mpr hu)

theorem interval_kernel_le {K c l u : ℝ} (hK : 0 < K) (hlu : l ≤ u) :
    (∫ x in l..u, kernel K c x) ≤ 2/K := by
  let l' := min l c
  let u' := max u c
  have hf := continuous_kernel hK.le c
  have hi₁ : IntervalIntegrable (kernel K c) volume l' c := hf.intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (kernel K c) volume c u' := hf.intervalIntegrable _ _
  calc
    _ ≤ ∫ x in l'..u', kernel K c x :=
      intervalIntegral.integral_mono_interval (min_le_left _ _) hlu (le_max_left _ _)
        (Filter.Eventually.of_forall (kernel_nonneg K c)) (hi₁.trans hi₂)
    _ = (∫ x in l'..c, kernel K c x) + ∫ x in c..u', kernel K c x :=
      (intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂).symm
    _ ≤ 1/K + 1/K := add_le_add (left_kernel_le hK (min_le_right _ _)) (right_kernel_le hK (le_max_right _ _))
    _ = 2/K := by ring

theorem clipped_arc_le {Y radius : ℝ} {d q a : ℕ} (hY : 0 < Y) (hq : 0 < q)
    (ha : a ≤ q) (hr : 0 ≤ radius) :
    let c := (a : ℝ) / (q : ℝ)
    (∫ x in max 0 (c-radius)..min 1 (c+radius), kernel (Y^d) c x) ≤ 2 / Y^d := by
  intro c
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hc₀ : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hq'.le
  have hc₁ : c ≤ 1 := (div_le_one hq').2 (by exact_mod_cast ha)
  have hl : max 0 (c-radius) ≤ c := max_le hc₀ (by linarith)
  have hu : c ≤ min 1 (c+radius) := le_min hc₁ (by linarith)
  exact interval_kernel_le (pow_pos hY _) (hl.trans hu)

noncomputable def denominatorMass : ℝ := ∑' q : ℕ, (q : ℝ)^(-2 : ℝ)

theorem denominatorMass_nonneg : 0 ≤ denominatorMass :=
  tsum_nonneg (fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem denominator_sum_le (p : ℝ) (hp : 3 ≤ p) (Q : ℕ) :
    (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1-p)) ≤ denominatorMass := by
  have hsum : Summable (fun q : ℕ => (q : ℝ)^(-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine (Finset.sum_le_sum ?_).trans
    (hsum.sum_le_tsum _ (fun q _ => Real.rpow_nonneg (Nat.cast_nonneg _) _))
  intro q hq
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
  exact Real.rpow_le_rpow_of_exponent_le hqR (by linarith)

theorem reciprocal_denominator_series (p : ℝ) (hp : 3 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ℕ,
      (∑ q ∈ Finset.Icc 1 Q, (q : ℝ) ^ (1-p)) ≤ C :=
  ⟨denominatorMass, denominatorMass_nonneg, denominator_sum_le p hp⟩

theorem finite_arc_mass_le {ι : Type*} {K p : ℝ} (hK : 0 < K) (hp : 3 ≤ p)
    (Q : ℕ) (A : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (A q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ A q, l q a ≤ u q a) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q,
      (q : ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x) ≤
      4 * denominatorMass / K := by
  have hinner (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) :
      (∑ a ∈ A q, (q:ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x) ≤
        (4/K)*(q:ℝ)^(1-p) := by
    have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqpos : (0:ℝ) < q := by linarith
    have hcard' : ((A q).card:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast hcard q hq
    have hle : ((A q).card:ℝ) ≤ 2*(q:ℝ) := by linarith
    have hn : 0 ≤ (q:ℝ)^(-p) := Real.rpow_nonneg hqpos.le _
    calc
      _ ≤ ∑ _a ∈ A q, (q:ℝ)^(-p)*(2/K) :=
        Finset.sum_le_sum (fun a ha => mul_le_mul_of_nonneg_left (interval_kernel_le hK (hlen q hq a ha)) hn)
      _ = ((A q).card:ℝ) * ((q:ℝ)^(-p)*(2/K)) := by simp
      _ ≤ (2*(q:ℝ))*((q:ℝ)^(-p)*(2/K)) :=
        mul_le_mul_of_nonneg_right hle (mul_nonneg hn (by positivity))
      _ = (4/K)*(q:ℝ)^(1-p) := by
        rw [show (1-p:ℝ)=1+(-p) by ring, Real.rpow_add hqpos, Real.rpow_one]
        ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, (4/K)*(q:ℝ)^(1-p) := Finset.sum_le_sum hinner
    _ = (4/K) * ∑ q ∈ Finset.Icc 1 Q, (q:ℝ)^(1-p) := (Finset.mul_sum ..).symm
    _ ≤ (4/K)*denominatorMass :=
      mul_le_mul_of_nonneg_left (denominator_sum_le p hp Q) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
theorem measurable_arc_cover_le {ι : Type*} {K p D : ℝ} (hK : 0 < K) (hp : 3 ≤ p)
    (hD : 0 ≤ D) (Q : ℕ) (A : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (A q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ A q, l q a ≤ u q a)
    {U : Set ℝ} {f : ℝ → ℝ} (hU : MeasurableSet U) (hf : IntegrableOn f U)
    (hcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ A q, x ∈ Set.Icc (l q a) (u q a) ∧
      f x ≤ D * (q:ℝ)^(-p) * kernel K (c q a) x) :
    (∫ x in U, f x) ≤ D * (4 * denominatorMass / K) := by
  classical
  let w := fun q : ℕ => D * (q:ℝ)^(-p)
  let g := fun (q : ℕ) (a : ι) =>
    (Set.Icc (l q a) (u q a)).indicator (fun x => w q * kernel K (c q a) x)
  let G := fun x => ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q, g q a x
  have hg₀ (q : ℕ) (a : ι) (x : ℝ) : 0 ≤ g q a x := by
    by_cases hx : x ∈ Set.Icc (l q a) (u q a)
    · dsimp only [g]
      rw [Set.indicator_of_mem hx]
      exact mul_nonneg (mul_nonneg hD (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (kernel_nonneg _ _ _)
    · dsimp only [g]
      rw [Set.indicator_of_notMem hx]
  have hg (q : ℕ) (a : ι) : Integrable (g q a) := by
    have hc : Continuous (fun x => w q * kernel K (c q a) x) :=
      continuous_const.mul (continuous_kernel hK.le _)
    exact (hc.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  have hG : Integrable G :=
    integrable_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))
  have hdom : U.indicator f ≤ G := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨q,hq,a,ha,hxa,hf'⟩ := hcover x hx
      rw [Set.indicator_of_mem hx]
      have ha₁ : g q a x ≤ ∑ b ∈ A q, g q b x :=
        Finset.single_le_sum (fun b _ => hg₀ q b x) ha
      have hq₁ : (∑ b ∈ A q, g q b x) ≤ G x :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg (fun b _ => hg₀ k b x)) hq
      have h := ha₁.trans hq₁
      dsimp only [g] at h
      rw [Set.indicator_of_mem hxa] at h
      exact hf'.trans h
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg (fun q _ => Finset.sum_nonneg (fun a _ => hg₀ q a x))
  calc
    _ = ∫ x, U.indicator f x := (MeasureTheory.integral_indicator hU).symm
    _ ≤ ∫ x, G x := MeasureTheory.integral_mono (hf.integrable_indicator hU) hG hdom
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q, ∫ x, g q a x := by
      dsimp only [G]
      rw [MeasureTheory.integral_finsetSum _ (fun q _ => integrable_finsetSum _ (fun a _ => hg q a))]
      exact Finset.sum_congr rfl (fun q _ => MeasureTheory.integral_finsetSum _ (fun a _ => hg q a))
    _ = D * ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ A q,
        (q:ℝ)^(-p) * ∫ x in l q a..u q a, kernel K (c q a) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      dsimp only [g]
      rw [MeasureTheory.integral_indicator measurableSet_Icc,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hlen q hq a ha),
        intervalIntegral.integral_const_mul]
      dsimp [w]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finite_arc_mass_le hK hp Q A c l u hcard hlen) hD


theorem major_remainder_power_budget {Y d eta width m : ℝ}
    (hY : 1 ≤ Y) (hs : width ≤ m*eta) :
    Y ^ (width-d) * (Y ^ (1-eta)) ^ m ≤ Y ^ (m-d) := by
  have hYn : 0 ≤ Y := (zero_le_one : (0 : ℝ) ≤ 1).trans hY
  rw [← Real.rpow_mul hYn, ← Real.rpow_add (lt_of_lt_of_le zero_lt_one hY)]
  apply Real.rpow_le_rpow_of_exponent_le hY
  nlinarith only [hs]


private theorem residual_le {x a r : ℝ} (m : ℕ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hr : 0 ≤ r) (h : x ≤ a+r) :
    max (x ^ m - (2*r)^m) 0 ≤ (2*a)^m := by
  apply max_le _ (by positivity)
  by_cases har : a ≤ r
  · have hle : x ≤ 2*r := by linarith
    have H := pow_le_pow_left₀ hx hle m
    linarith [show 0 ≤ (2*a)^m by positivity]
  · have hle : x ≤ 2*a := by linarith [le_of_not_ge har]
    have H := pow_le_pow_left₀ hx hle m
    linarith [show 0 ≤ (2*r)^m by positivity]

private theorem envelope_pow {d m q : ℕ} {Y A κ c x : ℝ}
    (hY : 0 ≤ Y) (hA : 0 ≤ A) (hm : 2 ≤ m) :
    (2 * (A * Y * (q : ℝ)^(-κ) / (1 + Y^d * |x-c|)))^m ≤
      (2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ))) *
        kernel (Y^d) c x := by
  let u : ℝ := 1 + Y^d * |x-c|
  have hu : 1 ≤ u := by
    dsimp [u]
    have h : 0 ≤ Y^d * |x-c| := by positivity
    linarith
  have hp : u^2 ≤ u^m := pow_le_pow_right₀ hu hm
  have hj : 0 < u^2 := pow_pos (zero_lt_one.trans_le hu) _
  have hw : 0 ≤ (2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ))) := by positivity
  have hEq : (2 * (A * Y * (q : ℝ)^(-κ) / u))^m =
      ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^m := by
    calc
      _ = ((2 * A * Y) * (q : ℝ)^(-κ) / u)^m := by congr 1; ring
      _ = ((2 * A * Y)^m * ((q : ℝ)^(-κ))^m) / u^m := by rw [div_pow, mul_pow]
      _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_nonneg q), neg_mul]
  have h : ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^m ≤
      ((2 * A * Y)^m * (q : ℝ)^(-(κ * (m : ℝ)))) / u^2 :=
    div_le_div_of_nonneg_left hw hj hp
  rw [← hEq] at h
  unfold kernel
  change (2 * (A * Y * (q : ℝ)^(-κ) / u))^m ≤ _ * (1 / u^2)
  rwa [mul_one_div]

private theorem integral_const01 (a : ℝ) :
    (∫ _x in Set.Icc (0 : ℝ) 1, a) = a := by
  rw [MeasureTheory.setIntegral_const]
  norm_num [Measure.real, Real.volume_Icc, smul_eq_mul]

private theorem constant_moment {T : ℝ → ℂ} (hT : Continuous T)
    {m : ℕ} {B : ℝ} (hB : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖T x‖ ≤ B) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m) ≤ B^m := by
  have hf : IntegrableOn (fun x => ‖T x‖^m) (Set.Icc (0 : ℝ) 1) :=
    (hT.norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
  have hc : IntegrableOn (fun _ : ℝ => B^m) (Set.Icc (0 : ℝ) 1) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have H := setIntegral_mono_on hf hc measurableSet_Icc
    (fun x hx => pow_le_pow_left₀ (norm_nonneg _) (hB x hx) m)
  rwa [integral_const01] at H

private theorem remainder_budget {d m : ℕ} {Y E η : ℝ}
    (hY : 1 ≤ Y) (hmd : d ≤ m) (hE : 0 ≤ E) (hηm : (d : ℝ) ≤ η * (m : ℝ)) :
    (2 * E * Y ^ (1-η))^m ≤ (2 * E)^m * Y^(m-d) := by
  have H := major_remainder_power_budget
    (d := (d : ℝ)) (m := (m : ℝ)) (width := (d : ℝ)) (eta := η) hY
    (by simpa only [mul_comm] using hηm)
  rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_natCast, ← Nat.cast_sub hmd, Real.rpow_natCast] at H
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left H (by positivity)

theorem moment_split {ι : Type*}
    {d m m₀ : ℕ} (hm2 : 2 ≤ m) (hmd : d ≤ m) (hm0 : m₀ ≤ m)
    {Y A E κ η B₁ : ℝ} (hY : 1 ≤ Y) (hA : 0 ≤ A) (hE : 0 ≤ E) (hB₁ : 0 ≤ B₁)
    (hκm : 3 ≤ κ * (m : ℝ)) (hηm : (d : ℝ) ≤ η * (m : ℝ))
    (Q : ℕ) (S : ℕ → Finset ι) (c l u : ℕ → ι → ℝ)
    (hcard : ∀ q ∈ Finset.Icc 1 Q, (S q).card ≤ q+1)
    (hlen : ∀ q ∈ Finset.Icc 1 Q, ∀ a ∈ S q, l q a ≤ u q a)
    {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ Set.Icc (0 : ℝ) 1)
    {T : ℝ → ℂ} (hT : Continuous T)
    (hcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ S q,
      x ∈ Set.Icc (l q a) (u q a) ∧
      ‖T x‖ ≤ A*Y*(q : ℝ)^(-κ)/(1+Y^d*|x-c q a|)+E*Y^(1-η))
    (hminor : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ∉ U → ‖T x‖ ≤ B₁) :
    (∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m) ≤
      ((2*A)^m * (4*denominatorMass) + (2*E)^m) * Y^(m-d) +
        B₁^(m-m₀) * ∫ x in Set.Icc (0 : ℝ) 1, ‖T x‖^m₀ := by
  let F : ℝ → ℝ := fun x => ‖T x‖^m
  let L : ℝ := (2*E*Y^(1-η))^m
  let g : ℝ → ℝ := fun x => max (F x - L) 0
  let D : ℝ := (2*A*Y)^m
  let I : Set ℝ := Set.Icc 0 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hYn := (zero_le_one : (0 : ℝ) ≤ 1).trans hY
  have hYp := (zero_lt_one : (0 : ℝ) < 1).trans_le hY
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : Continuous F := hT.norm.pow _
  have hg : Continuous g := (hF.sub continuous_const).max continuous_const
  have hFI : IntegrableOn F I := hF.continuousOn.integrableOn_compact isCompact_Icc
  have hgI : IntegrableOn g I := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hgi : Integrable (U.indicator g) := (hgI.mono_set hUI).integrable_indicator hU
  have hgiI : IntegrableOn (U.indicator g) I := hgi.integrableOn
  have hLi : IntegrableOn (fun _ : ℝ => L) I :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hm0i : IntegrableOn (fun x => B₁^(m-m₀) * ‖T x‖^m₀) I :=
    (continuous_const.mul (hT.norm.pow _)).continuousOn.integrableOn_compact isCompact_Icc
  have hgcover : ∀ x ∈ U, ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ S q, x ∈ Set.Icc (l q a) (u q a) ∧
      g x ≤ D * (q : ℝ)^(-(κ*(m : ℝ))) * kernel (Y^d) (c q a) x := by
    intro x hx
    obtain ⟨q,hq,a,ha,hxa,hmain⟩ := hcover x hx
    refine ⟨q,hq,a,ha,hxa,?_⟩
    have Hz := residual_le m (norm_nonneg (T x))
      (show 0 ≤ A*Y*(q : ℝ)^(-κ)/(1+Y^d*|x-c q a|) by positivity)
      (show 0 ≤ E*Y^(1-η) by positivity) hmain
    have Henv := envelope_pow (d := d) (m := m) (q := q) (κ := κ) (c := c q a) (x := x)
      hYn hA hm2
    dsimp only [g, F, L, D]
    rw [mul_assoc 2 E]
    exact Hz.trans Henv
  have hcoverInt := measurable_arc_cover_le (pow_pos hYp d) hκm hD
    Q S c l u hcard hlen hU (hgI.mono_set hUI) hgcover
  have hgIJ : (∫ x in I, U.indicator g x) = ∫ x in U, g x := by
    rw [← MeasureTheory.integral_indicator hI]
    have hrepr : I.indicator (U.indicator g) = U.indicator g := by
      ext x
      by_cases hx : x ∈ U
      · have hxI : x ∈ I := hUI hx
        rw [Set.indicator_of_mem hxI]
      · by_cases hxI : x ∈ I <;> simp [Set.indicator_of_notMem hx, hxI]
    rw [hrepr, MeasureTheory.integral_indicator hU]
  have hL0 : 0 ≤ L := by dsimp [L]; positivity
  have hdom : ∀ x ∈ I, F x ≤ (U.indicator g x + L) + B₁^(m-m₀) * ‖T x‖^m₀ := by
    intro x hx
    have hT0 : 0 ≤ B₁^(m-m₀) * ‖T x‖^m₀ := by positivity
    by_cases hu : x ∈ U
    · rw [Set.indicator_of_mem hu]
      have hh : F x-L ≤ g x := le_max_left _ _
      linarith
    · rw [Set.indicator_of_notMem hu, zero_add]
      have hm := hminor x hx hu
      have hsplit : F x = ‖T x‖^(m-m₀) * ‖T x‖^m₀ := by
        dsimp only [F]
        rw [← pow_add, Nat.sub_add_cancel hm0]
      have hpow : ‖T x‖^(m-m₀) ≤ B₁^(m-m₀) := pow_le_pow_left₀ (norm_nonneg _) hm _
      have h2 : ‖T x‖^(m-m₀) * ‖T x‖^m₀ ≤ B₁^(m-m₀) * ‖T x‖^m₀ :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      linarith
  have H := setIntegral_mono_on hFI ((hgiI.add hLi).add hm0i) hI hdom
  have h1 : Integrable (fun x => U.indicator g x + L) (volume.restrict I) := hgiI.add hLi
  simp only [Pi.add_apply] at H
  rw [MeasureTheory.integral_add h1 hm0i, MeasureTheory.integral_add hgiI hLi, hgIJ,
    integral_const01, MeasureTheory.integral_const_mul] at H
  have hYpow : Y^m = Y^(m-d) * Y^d := by rw [← pow_add, Nat.sub_add_cancel hmd]
  have hmain :
      D * (4*denominatorMass / Y^d) =
        (2*A)^m * (4*denominatorMass) * Y^(m-d) := by
    dsimp [D]
    rw [mul_pow, hYpow]
    field_simp [pow_ne_zero d hYp.ne']
    <;> ring
  rw [hmain] at hcoverInt
  have hL : L ≤ (2*E)^m * Y^(m-d) := remainder_budget hY hmd hE hηm
  have hfin : (∫ x in U, g x) + L ≤ ((2*A)^m * (4*denominatorMass) + (2*E)^m) * Y^(m-d) := by
    nlinarith [hcoverInt, hL]
  linarith

theorem interval01_eq (f : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]

end Env

end KcSqrtPair
