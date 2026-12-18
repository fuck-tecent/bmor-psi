import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityFourierProduct
import Mathlib.Analysis.Complex.AbsMax
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedComplexZeroDensity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFourierUnitProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem densityFourier_primeCRTFunction_unit (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hc : ps.Pairwise Nat.Coprime)
    (f : ∀ p : ℕ, ZMod p → ℂ) (v : (ZMod ps.prod)ˣ) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    ∃ a : ∀ p : ℕ, (ZMod p)ˣ, ∀ n : ℤ,
      densityFourier (primeCRTFunction ps hp hc f) ((v : ZMod ps.prod) * (n : ZMod ps.prod)) =
        (ps.map fun p => primeDensityFourier f p ((a p : ZMod p) * (n : ZMod p))).prod := by
  classical
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  obtain ⟨b, hb⟩ := densityFourier_primeCRTFunction ps hp hc f
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective (v : ZMod ps.prod)
  let c : ∀ p : ℕ, (ZMod p)ˣ := fun p => if h : p ∈ ps then
    Units.map (ZMod.castHom (List.dvd_prod h) (ZMod p)).toMonoidHom v else 1
  have hcv (p : ℕ) (h : p ∈ ps) : (c p : ZMod p) = (j : ZMod p) := by
    simp only [c, dite_eq_left h, Units.coe_map]
    change (ZMod.castHom (List.dvd_prod h) (ZMod p)) (v : ZMod ps.prod) = _
    rw [← hj, map_intCast]
  refine ⟨fun p => b p * c p, ?_⟩
  intro n
  rw [← hj, ← Int.cast_mul, hb]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p h
  rw [Units.val_mul, hcv p h, Int.cast_mul, mul_assoc]

theorem densityFourier_centered_unit_product (ps : List ℕ)
    (hp : ∀ p ∈ ps, p.Prime) (hc : ps.Pairwise Nat.Coprime)
    (S : ∀ p : ℕ, Finset (ZMod p)) (v : (ZMod ps.prod)ˣ) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    ∃ a : ∀ p : ℕ, (ZMod p)ˣ, ∀ n : ℤ,
      densityFourier (densityCRTList ps hp hc S).value ((v : ZMod ps.prod) * (n : ZMod ps.prod)) =
        (ps.map fun p => primeDensityFourier (fun p x => (centeredDensity (S p) x : ℂ)) p
          ((a p : ZMod p) * (n : ZMod p))).prod := by
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  rw [densityCRTList_value_eq_primeCRTFunction]
  exact densityFourier_primeCRTFunction_unit ps hp hc _ v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteZeroQuotientDisk.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem finiteZeroPolynomial_norm_le (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (_hr : 0 ≤ r) (hS : ∀ w ∈ S, ‖z - w‖ ≤ r) :
    ‖finiteZeroPolynomial f S z‖ ≤ r ^ (∑ w ∈ S, analyticOrderNatAt f w) := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
    (fun w hw => pow_le_pow_left₀ (norm_nonneg _) (hS w hw) _)

theorem finiteZeroPolynomial_norm_ge (f : ℂ → ℂ) (S : Finset ℂ)
    (z : ℂ) (r : ℝ) (hr : 0 ≤ r) (hS : ∀ w ∈ S, r ≤ ‖z - w‖) :
    r ^ (∑ w ∈ S, analyticOrderNatAt f w) ≤ ‖finiteZeroPolynomial f S z‖ := by
  simp only [finiteZeroPolynomial, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => pow_nonneg hr _)
    (fun w hw => pow_le_pow_left₀ hr (hS w hw) _)


theorem finite_zero_quotient_disk_bound (f g : ℂ → ℂ) (S : Finset ℂ)
    (R M : ℝ) (hR : 0 < R) (_hM : 0 ≤ M)
    (hS : ∀ w ∈ S, ‖w‖ ≤ 2 * R)
    (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, f s = finiteZeroPolynomial f S s * g s)
    (hf : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖f z‖ ≤ M) :
    ∀ z ∈ closedBall (0 : ℂ) (3 * R),
      ‖g z‖ ≤ M / R ^ (∑ w ∈ S, analyticOrderNatAt f w) := by
  let N := ∑ w ∈ S, analyticOrderNatAt f w
  have hb : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖g z‖ ≤ M / R ^ N := by
    intro z hz
    have hnorm : ‖z‖ = 3 * R := by simpa using hz
    have hp : R ^ N ≤ ‖finiteZeroPolynomial f S z‖ := by
      apply finiteZeroPolynomial_norm_ge f S z R hR.le
      intro w hw
      have ht := norm_add_le (z - w) w
      rw [sub_add_cancel] at ht
      linarith [hS w hw]
    have hfm := hf z hz
    rw [he, norm_mul] at hfm
    apply (le_div_iff₀ (pow_pos hR N)).mpr
    simpa only [mul_comm] using (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans hfm
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) (3 * R))
    isBounded_ball (f := g)
  · exact DiffContOnCl.mk_ball (fun w _ => (hg w).differentiableAt.differentiableWithinAt)
      (fun w _ => (hg w).continuousAt.continuousWithinAt)
  · rw [frontier_ball (0 : ℂ) (by positivity : 3 * R ≠ 0)]
    exact hb
  · rwa [closure_ball (0 : ℂ) (by positivity : 3 * R ≠ 0)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteZeroQuotientNormalized.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set
open scoped BigOperators

theorem finite_zero_quotient_normalized_log (f g : ℂ → ℂ) (S : Finset ℂ)
    (R M : ℝ) (hR : 0 < R) (hM : 0 < M) (hf0 : f 0 ≠ 0)
    (hS : ∀ w ∈ S, ‖w‖ ≤ 2 * R)
    (hg : ∀ s, AnalyticAt ℂ g s)
    (he : ∀ s, f s = finiteZeroPolynomial f S s * g s)
    (hf : ∀ z ∈ sphere (0 : ℂ) (3 * R), ‖f z‖ ≤ M)
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (2 * R)) (hgz : g z ≠ 0) :
    Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ Real.log M +
      (∑ w ∈ S, (analyticOrderNatAt f w : ℝ)) * Real.log 2 - Real.log ‖f 0‖ := by
  let N := ∑ w ∈ S, analyticOrderNatAt f w
  have hgne : g 0 ≠ 0 := by
    intro h
    exact hf0 (by rw [he, h, mul_zero])
  have hgn : 0 < ‖g 0‖ := norm_pos_iff.mpr hgne
  have hfn : 0 < ‖f 0‖ := norm_pos_iff.mpr hf0
  have hp : ‖finiteZeroPolynomial f S 0‖ ≤ (2 * R) ^ N := by
    apply finiteZeroPolynomial_norm_le f S 0 (2 * R) (by positivity)
    intro w hw
    simpa only [zero_sub, norm_neg] using hS w hw
  have hb : ‖f 0‖ ≤ (2 * R) ^ N * ‖g 0‖ := by
    rw [he 0, norm_mul]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hu := finite_zero_quotient_disk_bound f g S R M hR hM.le hS hg he hf z
    (closedBall_subset_closedBall (by linarith) hz)
  have hm : ‖g z‖ * ‖f 0‖ ≤ M * 2 ^ N * ‖g 0‖ := by
    calc
      _ ≤ (M / R ^ N) * ((2 * R) ^ N * ‖g 0‖) :=
        mul_le_mul hu hb hfn.le (div_nonneg hM.le (pow_nonneg hR.le _))
      _ = _ := by
        rw [mul_pow]
        field_simp [hR.ne']
  have hratio : ‖g z‖ / ‖g 0‖ ≤ (M * 2 ^ N) / ‖f 0‖ :=
    (div_le_div_iff₀ hgn hfn).mpr hm
  have hzn : 0 < ‖g z‖ := norm_pos_iff.mpr hgz
  rw [← Real.log_div hzn.ne' hgn.ne']
  apply (Real.log_le_log (div_pos hzn hgn) hratio).trans_eq
  rw [Real.log_div (by positivity) hfn.ne', Real.log_mul hM.ne' (by positivity), Real.log_pow]
  simp only [N, Nat.cast_sum]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteInverseSquareDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

theorem finite_exp_three_halves_sum {ι : Type*} (S : Finset ι)
    (y : ι → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => y i ≤ t)).card : ℝ) ≤ B * Real.exp ((3 / 2) * t)) :
    (∑ i ∈ S, Real.exp (-2 * y i)) ≤ B ^ (4 / 3 : ℝ) *
      ∑ j ∈ Finset.range S.card, ((j + 1 : ℕ) : ℝ) ^ (-4 / 3 : ℝ) := by
  revert hy hc
  refine Finset.strongInductionOn S ?_
  intro S ih hy hc
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image y hn
    have hf : S.filter (fun j => y j ≤ y i) = S := Finset.filter_eq_self.mpr hmax
    have hcard := hc (y i) (hy i hi)
    rw [hf] at hcard
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hn
    have hm := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg (-((3 / 2) * y i)))
    have he : Real.exp ((3 / 2) * y i) * Real.exp (-((3 / 2) * y i)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_assoc, he, mul_one] at hm
    have hd : Real.exp (-((3 / 2) * y i)) ≤ B / S.card := by
      apply (le_div_iff₀ hn0).mpr
      simpa only [mul_comm] using hm
    have hpoint : Real.exp (-2 * y i) ≤ B ^ (4 / 3 : ℝ) * (S.card : ℝ) ^ (-4 / 3 : ℝ) := by
      have hh := Real.rpow_le_rpow (Real.exp_nonneg _) hd (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [← Real.exp_mul, Real.div_rpow hB hn0.le, div_eq_mul_inv] at hh
      convert hh using 1
      · congr 1; ring
      · rw [show (-4 / 3 : ℝ) = -(4 / 3) by ring, Real.rpow_neg hn0.le]
        rfl
    have hrest := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hy j (Finset.mem_of_mem_erase hj))
      (fun t ht => (show (((S.erase i).filter (fun j => y j ≤ t)).card : ℝ) ≤
        (S.filter (fun j => y j ≤ t)).card from by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
          (hc t ht))
    have hsize : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    rw [← Finset.sum_erase_add S (fun i => Real.exp (-2 * y i)) hi]
    rw [← hsize, Finset.sum_range_succ, mul_add]
    exact add_le_add hrest (by simpa only [hsize] using hpoint)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty, Finset.card_empty, Finset.range_zero, mul_zero, le_refl]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeInnerSecondBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

theorem deriv_logDeriv_norm_le_inner_disk (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ R / 4) :
    ‖deriv (logDeriv g) w‖ ≤ 64 * A / R ^ 2 := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g R hR hg hne
  have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 R) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self hR)) (heF z hz)]
    exact hlog z hz
  have hquarter : 0 < R / 4 := by positivity
  have hsmall (z : ℂ) (hz : z ∈ closedBall w (R / 4)) : ‖z‖ ≤ R / 2 := by
    have hz' : ‖z - w‖ ≤ R / 4 := mem_closedBall_iff_norm.mp hz
    have ht := norm_add_le (z - w) w
    rw [sub_add_cancel] at ht
    linarith
  have hin (z : ℂ) (hz : z ∈ closedBall w (R / 4)) : z ∈ ball 0 R := by
    simpa only [mem_ball, dist_zero_right] using (hsmall z hz).trans_lt (by linarith : R / 2 < R)
  have hdc : DiffContOnCl ℂ F (ball w (R / 4)) := by
    refine ⟨fun z hz => (hF z (hin z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt, ?_⟩
    rw [closure_ball w hquarter.ne']
    exact fun z hz => (hF z (hin z hz)).continuousAt.continuousWithinAt
  have hb : ∀ z ∈ sphere w (R / 4), ‖F z‖ ≤ 2 * A := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    have hn := hsmall z hz'
    have hh := Complex.borelCaratheodory_zero hA hd hreal hR (hin z hz') hF0
    apply hh.trans
    have hden : 0 < R - ‖z‖ := by linarith
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hwball : w ∈ ball (0 : ℂ) R := by
    simpa only [mem_ball, dist_zero_right] using hw.trans_lt (by linarith : R / 4 < R)
  have he : deriv F =ᶠ[𝓝 w] logDeriv g := by
    filter_upwards [isOpen_ball.mem_nhds hwball] with z hz
    exact (hF z hz).deriv
  have he' : iteratedDeriv 2 F w = deriv (logDeriv g) w := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using he.deriv_eq
  have hh := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hquarter hdc hb
  rw [he'] at hh
  convert hh using 1
  norm_num
  field_simp
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeDiskOscillation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set

theorem logDeriv_disk_oscillation (g : ℂ → ℂ) (R A : ℝ)
    (hR : 0 < R) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 R)) (hne : ∀ z ∈ ball 0 R, g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 R, Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (x y : ℂ) (hx : ‖x‖ ≤ R / 4) (hy : ‖y‖ ≤ R / 4) :
    ‖logDeriv g y - logDeriv g x‖ ≤ (64 * A / R ^ 2) * ‖y - x‖ := by
  have hin (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 4)) : z ∈ ball 0 R := by
    have hz' : ‖z‖ ≤ R / 4 := by simpa using hz
    simpa only [mem_ball, dist_zero_right] using hz'.trans_lt (by linarith : R / 4 < R)
  have hd (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) (R / 4)) :
      DifferentiableAt ℂ (logDeriv g) z :=
    ((hg z (hin z hz)).deriv.div (hg z (hin z hz)) (hne z (hin z hz))).differentiableAt
  apply (convex_closedBall (0 : ℂ) (R / 4)).norm_image_sub_le_of_norm_deriv_le hd
  · intro z hz
    exact deriv_logDeriv_norm_le_inner_disk g R A hR hA hg hne hlog z (by simpa using hz)
  · simpa using hx
  · simpa using hy

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/VonMangoldtPole.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexOrder
open Complex LSeries

theorem exists_vonMangoldt_pole_error :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 1 < s → s ≤ 2 →
      ‖LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) -
        (1 / (s - 1) : ℝ)‖ ≤ C := by
  let F := ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (0 : ZMod 1)
  have hcont : ContinuousOn (fun s : ℝ => F (s : ℂ)) (Set.Icc 1 2) := by
    apply ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (0 : ZMod 1) |>.comp
      Complex.continuous_ofReal.continuousOn
    intro s hs
    exact hs.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨|M| + 1, by positivity, ?_⟩
  intro s hs hs2
  have hunit : IsUnit (0 : ZMod 1) := by
    rw [Subsingleton.elim (0 : ZMod 1) 1]
    exact isUnit_one
  have heq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux hunit
    (show (s : ℂ) ∈ {z : ℂ | 1 < z.re} by exact hs)
  rw [residue_one_eq_vonMangoldt] at heq
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at heq
  have he : LSeries (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (s : ℂ) -
      (1 / (s - 1) : ℝ) = F (s : ℂ) := by
    change F (s : ℂ) = _ at heq
    rw [heq]
    push_cast
    ring
  rw [he]
  have hb := hM s ⟨hs.le, hs2⟩
  linarith [le_abs_self M]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmallDiskLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set

theorem logDeriv_norm_le_small_disk (g : ℂ → ℂ) (A : ℝ) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 (3 / 2)))
    (hne : ∀ z ∈ ball 0 (3 / 2), g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 (3 / 2), Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖logDeriv g w‖ ≤ 48 * A := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g (3 / 2)
    (by norm_num) hg hne
  have hd : DifferentiableOn ℂ F (ball 0 (3 / 2)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 (3 / 2)) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self (by norm_num))) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (1 / 8)) : ‖v‖ ≤ 9 / 8 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ 1 / 8 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (1 / 8)) : v ∈ ball 0 (3 / 2) := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (1 / 8)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (1 / 8), ‖F v‖ ≤ 6 * A := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < 3 / 2 - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal (by norm_num)
      (hvball v hvC) hF0
    apply hh.trans
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 8) hdc hbound
  have hwball : w ∈ ball 0 (3 / 2) := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1
  ring

theorem logDeriv_norm_le_five_quarters_disk (g : ℂ → ℂ) (A : ℝ) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 (3 / 2)))
    (hne : ∀ z ∈ ball 0 (3 / 2), g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 (3 / 2), Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ 5 / 4) : ‖logDeriv g w‖ ≤ 352 * A := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g (3 / 2)
    (by norm_num) hg hne
  have hd : DifferentiableOn ℂ F (ball 0 (3 / 2)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 (3 / 2)) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self (by norm_num))) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (1 / 16)) : ‖v‖ ≤ 21 / 16 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ 1 / 16 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (1 / 16)) : v ∈ ball 0 (3 / 2) := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (1 / 16)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (1 / 16), ‖F v‖ ≤ 22 * A := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < 3 / 2 - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal (by norm_num)
      (hvball v hvC) hF0
    apply hh.trans
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 16) hdc hbound
  have hwball : w ∈ ball 0 (3 / 2) := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ZeroFreeNumerics.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem real_zero_near_mass (δ a y : ℝ) (hδ : 0 < δ) (ha : δ ≤ a)
    (ha' : a ≤ (21 / 20) * δ) (hy : |y| ≤ δ / 2) :
    7 / 10 ≤ δ * realZeroKernel a y := by
  have ha0 : 0 < a := hδ.trans_le ha
  have hden : 0 < a ^ 2 + y ^ 2 := by positivity
  have hasq : a ^ 2 ≤ ((21 / 20) * δ) ^ 2 := by nlinarith
  have hysq : y ^ 2 ≤ (δ / 2) ^ 2 := by
    nlinarith [sq_abs y, abs_nonneg y]
  have had : δ ^ 2 ≤ δ * a := by nlinarith
  unfold realZeroKernel
  rw [← mul_div_assoc, le_div_iff₀ hden]
  nlinarith [sq_pos_of_pos hδ]

theorem real_zero_double_height_mass (δ t : ℝ) (hδ : 0 < δ) (ht : δ / 2 ≤ |t|) :
    δ * realZeroKernel δ (2 * t) ≤ 1 / 2 := by
  have hden : 0 < δ ^ 2 + (2 * t) ^ 2 := by positivity
  have htsq : δ ^ 2 / 4 ≤ t ^ 2 := by nlinarith [sq_abs t]
  unfold realZeroKernel
  rw [← mul_div_assoc, div_le_iff₀ hden]
  nlinarith

theorem real_zero_shifted_mass (δ a : ℝ) (hδ : 0 < δ) (ha : δ ≤ a)
    (ha' : a ≤ (21 / 20) * δ) : 18 / 5 < δ * (4 / a) := by
  have ha0 : 0 < a := hδ.trans_le ha
  rw [← mul_div_assoc, lt_div_iff₀ ha0]
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszMellinKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

noncomputable def rieszPrimeTest (u : ℝ) : ℂ := (max (1 - u) 0 : ℝ)

noncomputable def rieszMellinKernel (s : ℂ) : ℂ := 1 / (s * (s + 1))

theorem rieszPrimeTest_continuous : Continuous rieszPrimeTest := by
  unfold rieszPrimeTest
  fun_prop

theorem rieszPrimeTest_hasMellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin rieszPrimeTest s (rieszMellinKernel s) := by
  let f : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => 1)
  let g : ℝ → ℂ := indicator (Ioc 0 1) (fun u => (u : ℂ) ^ (1 : ℂ))
  have hf : HasMellin f s (1 / s) := hasMellin_one_Ioc hs
  have hg : HasMellin g s (1 / (s + 1)) :=
    hasMellin_cpow_Ioc 1 (by simpa using (show 0 < s.re + 1 by linarith))
  have hsub := hasMellin_sub hf.1 hg.1
  rw [hf.2, hg.2] at hsub
  have heq : EqOn (fun u => f u - g u) rieszPrimeTest (Ioi 0) := by
    intro u hu
    change 0 < u at hu
    by_cases hle : u ≤ 1
    · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, hle⟩
      simp [f, g, hm, rieszPrimeTest,
        max_eq_left (sub_nonneg.mpr hle), Complex.ofReal_sub]
    · have hn : u ∉ Ioc (0 : ℝ) 1 := fun h => hle h.2
      simp [f, g, indicator_of_notMem hn, rieszPrimeTest,
        max_eq_right (by linarith : 1 - u ≤ 0)]
  refine ⟨hsub.1.congr_fun (fun u hu =>
    congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu)) measurableSet_Ioi, ?_⟩
  have hi : mellin rieszPrimeTest s = mellin (fun u => f u - g u) s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (heq hu).symm
  rw [hi, hsub.2]
  have hsn : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hh
    linarith
  dsimp [rieszMellinKernel]
  field_simp
  ring

theorem rieszMellinKernel_line_bound (σ t : ℝ) (hσ : 1 ≤ σ) :
    ‖rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * (1 + |t|) ^ (-(2 : ℝ)) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hsre : s.re = σ := by simp [s]
  have hsim : s.im = t := by simp [s]
  have h1 : 1 ≤ ‖s‖ := by linarith [Complex.re_le_norm s]
  have h2 : 1 ≤ ‖s + 1‖ := by
    have hh := Complex.re_le_norm (s + 1)
    simp only [Complex.add_re, Complex.one_re, hsre] at hh
    linarith
  have ht1 : |t| ≤ ‖s‖ := by simpa only [hsim] using Complex.abs_im_le_norm s
  have ht2 : |t| ≤ ‖s + 1‖ := by simpa [hsim] using Complex.abs_im_le_norm (s + 1)
  have ha : 0 < 1 + |t| := by positivity
  have hp : (1 + |t|) ^ 2 ≤ 4 * (‖s‖ * ‖s + 1‖) := by
    have hh := mul_le_mul (show 1 + |t| ≤ 2 * ‖s‖ by linarith)
      (show 1 + |t| ≤ 2 * ‖s + 1‖ by linarith) (by positivity) (by positivity)
    nlinarith
  change ‖1 / (s * (s + 1))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
    Real.rpow_two]
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖) (sq_pos_of_pos ha)).mpr
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszMellinInversion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

theorem rieszMellinKernel_verticalIntegrable (σ : ℝ) (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable rieszMellinKernel σ := by
  have hmajor : Integrable (fun t : ℝ => 4 * (1 + ‖t‖) ^ (-(2 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2)).const_mul 4
  have hc : Continuous (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    let z : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * I
    have hz : Continuous z :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hz1 : Continuous (fun t : ℝ => z t + (1 : ℂ)) := hz.add continuous_const
    have hre (t : ℝ) : (z t).re = σ := by simp [z, Complex.mul_re]
    have hn0 (t : ℝ) : z t ≠ 0 := by
      intro h
      have h' := hre t
      rw [h, Complex.zero_re] at h'
      linarith
    have hn1 (t : ℝ) : z t + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hre] at h'
      linarith
    have hnum : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    have hden : Continuous (fun t : ℝ => z t * (z t + 1)) := hz.mul hz1
    change Continuous (fun t : ℝ => (1 : ℂ) / (z t * (z t + 1)))
    exact hnum.div₀ hden (fun t => mul_ne_zero (hn0 t) (hn1 t))
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using rieszMellinKernel_line_bound σ t hσ

theorem rieszPrimeTest_mellin_inversion (σ x : ℝ) (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ rieszMellinKernel x = rieszPrimeTest x := by
  have hσp : 0 < σ := by linarith
  have hF : Complex.VerticalIntegrable (mellin rieszPrimeTest) σ := by
    have hfun : (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => rieszMellinKernel ((σ : ℂ) + (t : ℂ) * I)) := by
      funext t
      exact (rieszPrimeTest_hasMellin _ (by simpa using hσp)).2
    change Integrable (fun t : ℝ => mellin rieszPrimeTest ((σ : ℂ) + (t : ℂ) * I))
    rw [hfun]
    exact rieszMellinKernel_verticalIntegrable σ hσ
  have hi := mellinInv_mellin_eq σ rieszPrimeTest hx
    (rieszPrimeTest_hasMellin (σ : ℂ) hσp).1 hF rieszPrimeTest_continuous.continuousAt
  rw [← hi]
  unfold mellinInv
  apply congrArg (fun y : ℂ => (1 / (2 * Real.pi) : ℝ) • y)
  apply integral_congr_ae
  filter_upwards with t
  rw [(rieszPrimeTest_hasMellin ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσp)).2]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

noncomputable def densityDetectorWeight (x : ℝ) : ℂ :=
  (max (1 - x) 0 : ℝ) ^ 2 / 2

noncomputable def densityDetectorKernel (s : ℂ) : ℂ :=
  1 / (s * (s + 1) * (s + 2))

 theorem densityDetectorWeight_continuous : Continuous densityDetectorWeight := by
  unfold densityDetectorWeight
  fun_prop

 theorem densityDetectorWeight_nonneg (x : ℝ) : 0 ≤ (densityDetectorWeight x).re := by
  simp only [densityDetectorWeight, div_ofNat_re, pow_two, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero]
  positivity

 theorem densityDetectorWeight_zero (x : ℝ) (hx : 1 ≤ x) : densityDetectorWeight x = 0 := by
  simp [densityDetectorWeight, max_eq_right (by linarith : 1 - x ≤ 0)]

 theorem densityDetectorWeight_eq (x : ℝ) (hx : x ≤ 1) :
    densityDetectorWeight x = ((1 - x) ^ 2 / 2 : ℝ) := by
  simp only [densityDetectorWeight, max_eq_left (by linarith : 0 ≤ 1 - x),
    ofReal_div, ofReal_pow, ofReal_ofNat]

 theorem densityDetectorWeight_at_one_div (Y : ℝ) (hY : 4 ≤ Y) :
    1 / 4 ≤ (densityDetectorWeight (1 / Y)).re := by
  have hYp : 0 < Y := by linarith
  rw [densityDetectorWeight_eq _ (by exact (div_le_one hYp).mpr (by linarith))]
  simp only [ofReal_re]
  have hy : 0 ≤ 1 / Y := by positivity
  have hy4 : 1 / Y ≤ (1 / 4 : ℝ) := (div_le_div_iff₀ hYp (by norm_num)).mpr (by linarith)
  nlinarith

end Ostmann

namespace Ostmann

open Complex MeasureTheory Set

 theorem densityDetectorWeight_hasMellin (s : ℂ) (hs : 0 < s.re) :
    HasMellin densityDetectorWeight s (densityDetectorKernel s) := by
  let f0 : ℝ → ℂ := indicator (Ioc 0 1) (fun _ => 1)
  let f1 : ℝ → ℂ := indicator (Ioc 0 1) (fun u => (u : ℂ) ^ (1 : ℂ))
  let f2 : ℝ → ℂ := indicator (Ioc 0 1) (fun u => (u : ℂ) ^ (2 : ℂ))
  have h0 : HasMellin f0 s (1 / s) := hasMellin_one_Ioc hs
  have h1 : HasMellin f1 s (1 / (s + 1)) := hasMellin_cpow_Ioc 1 (by simp; linarith)
  have h2 : HasMellin f2 s (1 / (s + 2)) := hasMellin_cpow_Ioc 2 (by simp; linarith)
  have h21 := hasMellin_const_smul h1.1 (2 : ℂ)
  have hsub := hasMellin_sub h0.1 h21.1
  have hadd := hasMellin_add hsub.1 h2.1
  have hhalf := hasMellin_const_smul hadd.1 (1 / 2 : ℂ)
  rw [hadd.2, hsub.2, h21.2, h0.2, h1.2, h2.2] at hhalf
  let f : ℝ → ℂ := fun u => (1 / 2 : ℂ) • ((f0 u - (2 : ℂ) • f1 u) + f2 u)
  have he : EqOn f densityDetectorWeight (Ioi 0) := by
    intro u hu
    change 0 < u at hu
    by_cases hle : u ≤ 1
    · have hm : u ∈ Ioc (0 : ℝ) 1 := ⟨hu, hle⟩
      simp only [f, f0, f1, f2, indicator_of_mem hm, cpow_one, cpow_ofNat, smul_eq_mul,
        densityDetectorWeight, max_eq_left (sub_nonneg.mpr hle)]
      push_cast
      ring
    · have hn : u ∉ Ioc (0 : ℝ) 1 := fun h => hle h.2
      simp [f, f0, f1, f2, hn, densityDetectorWeight, max_eq_right (by linarith : 1 - u ≤ 0)]
  refine ⟨hhalf.1.congr_fun (fun u hu => congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a)
    (he hu)) measurableSet_Ioi, ?_⟩
  have hi : mellin densityDetectorWeight s = mellin f s := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    exact congrArg (fun a : ℂ => (u : ℂ) ^ (s - 1) • a) (he hu).symm
  rw [hi, hhalf.2]
  have hsn : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  have hs2 : s + 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
    linarith
  unfold densityDetectorKernel
  simp only [smul_eq_mul]
  field_simp
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

 theorem densityDetectorKernel_line_bound (σ t : ℝ) (hσ : 1 ≤ σ) :
    ‖densityDetectorKernel ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      8 * (1 + |t|) ^ (-(3 : ℝ)) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hr : s.re = σ := by simp [s]
  have hi : s.im = t := by simp [s]
  have h0 : 1 + |t| ≤ 2 * ‖s‖ := by
    have ha := Complex.re_le_norm s
    have hb := Complex.abs_im_le_norm s
    rw [hr] at ha
    rw [hi] at hb
    linarith
  have h1 : 1 + |t| ≤ 2 * ‖s + 1‖ := by
    have ha := Complex.re_le_norm (s + 1)
    have hb := Complex.abs_im_le_norm (s + 1)
    simp only [add_re, one_re, hr, add_im, one_im, add_zero, hi] at ha hb
    linarith
  have h2 : 1 + |t| ≤ 2 * ‖s + 2‖ := by
    have ha := Complex.re_le_norm (s + 2)
    have hb := Complex.abs_im_le_norm (s + 2)
    norm_num [hr, hi] at ha hb
    linarith
  have hp : (1 + |t|) ^ 3 ≤ 8 * (‖s‖ * ‖s + 1‖ * ‖s + 2‖) := by
    have h01 := mul_le_mul h0 h1 (by positivity) (by positivity)
    have h012 := mul_le_mul h01 h2 (by positivity) (by positivity)
    nlinarith
  have hn0 : 0 < ‖s‖ := by linarith [abs_nonneg t]
  have hn1 : 0 < ‖s + 1‖ := by linarith [abs_nonneg t]
  have hn2 : 0 < ‖s + 2‖ := by linarith [abs_nonneg t]
  change ‖1 / (s * (s + 1) * (s + 2))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, norm_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
    Real.rpow_ofNat, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖s‖ * ‖s + 1‖ * ‖s + 2‖)
    (by positivity : 0 < (1 + |t|) ^ 3)).mpr
  nlinarith

 theorem densityDetectorKernel_verticalIntegrable (σ : ℝ) (hσ : 1 ≤ σ) :
    Complex.VerticalIntegrable densityDetectorKernel σ := by
  have hmajor : Integrable (fun t : ℝ => 8 * (1 + ‖t‖) ^ (-(3 : ℝ))) :=
    (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3)).const_mul 8
  have hc : Continuous (fun t : ℝ => densityDetectorKernel ((σ : ℂ) + (t : ℂ) * I)) := by
    let z : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * I
    have hz : Continuous z :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    have hz1 : Continuous (fun t : ℝ => z t + (1 : ℂ)) := hz.add continuous_const
    have hre (t : ℝ) : (z t).re = σ := by simp [z, Complex.mul_re]
    have hn0 (t : ℝ) : z t ≠ 0 := by
      intro h
      have h' := hre t
      rw [h, Complex.zero_re] at h'
      linarith
    have hn1 (t : ℝ) : z t + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re, hre] at h'
      linarith
    have hnum : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    have hz2 : Continuous (fun t : ℝ => z t + (2 : ℂ)) := hz.add continuous_const
    have hn2 (t : ℝ) : z t + 2 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num [Complex.add_re, hre] at h'
      linarith
    have hden : Continuous (fun t : ℝ => z t * (z t + 1) * (z t + 2)) :=
      (hz.mul hz1).mul hz2
    change Continuous (fun t : ℝ => (1 : ℂ) / (z t * (z t + 1) * (z t + 2)))
    exact hnum.div₀ hden (fun t => mul_ne_zero (mul_ne_zero (hn0 t) (hn1 t)) (hn2 t))
  apply hmajor.mono' hc.aestronglyMeasurable
  filter_upwards with t
  simpa only [Real.norm_eq_abs] using densityDetectorKernel_line_bound σ t hσ

 theorem densityDetectorWeight_mellin_inversion (σ x : ℝ) (hσ : 1 ≤ σ) (hx : 0 < x) :
    mellinInv σ densityDetectorKernel x = densityDetectorWeight x := by
  have hσp : 0 < σ := by linarith
  have hF : Complex.VerticalIntegrable (mellin densityDetectorWeight) σ := by
    have he : (fun t : ℝ => mellin densityDetectorWeight ((σ : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ => densityDetectorKernel ((σ : ℂ) + (t : ℂ) * I)) := by
      funext t
      exact (densityDetectorWeight_hasMellin _ (by simpa using hσp)).2
    change Integrable (fun t : ℝ => mellin densityDetectorWeight ((σ : ℂ) + (t : ℂ) * I))
    rw [he]
    exact densityDetectorKernel_verticalIntegrable σ hσ
  have hi := mellinInv_mellin_eq σ densityDetectorWeight hx
    (densityDetectorWeight_hasMellin (σ : ℂ) hσp).1 hF densityDetectorWeight_continuous.continuousAt
  rw [← hi]
  unfold mellinInv
  apply congrArg (fun y : ℂ => (1 / (2 * Real.pi) : ℝ) • y)
  apply integral_congr_ae
  filter_upwards with t
  rw [(densityDetectorWeight_hasMellin ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσp)).2]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorKernelLeft.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem densityDetectorKernel_left_bound (δ u : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ‖densityDetectorKernel ((-δ : ℂ) + (u : ℂ) * I)‖ ≤
      (16 / δ) * (1 + |u|) ^ (-(3 : ℝ)) := by
  let w : ℂ := (-δ : ℂ) + (u : ℂ) * I
  have hr : w.re = -δ := by simp [w]
  have hi : w.im = u := by simp [w]
  have h0 : δ * (1 + |u|) ≤ 2 * ‖w‖ := by
    have ha := Complex.abs_re_le_norm w
    have hb := Complex.abs_im_le_norm w
    rw [hr, abs_neg, abs_of_pos hδ] at ha
    rw [hi] at hb
    nlinarith [abs_nonneg u]
  have h1 : 1 + |u| ≤ 4 * ‖w + 1‖ := by
    have ha := Complex.re_le_norm (w + 1)
    have hb := Complex.abs_im_le_norm (w + 1)
    simp only [add_re, one_re, hr, add_im, one_im, add_zero, hi] at ha hb
    linarith
  have h2 : 1 + |u| ≤ 2 * ‖w + 2‖ := by
    have ha := Complex.re_le_norm (w + 2)
    have hb := Complex.abs_im_le_norm (w + 2)
    norm_num [hr, hi] at ha hb
    linarith
  have hp : δ * (1 + |u|) ^ 3 ≤ 16 * (‖w‖ * ‖w + 1‖ * ‖w + 2‖) := by
    have h01 := mul_le_mul h0 h1 (by positivity) (by positivity)
    have h012 := mul_le_mul h01 h2 (by positivity) (by positivity)
    nlinarith
  have hn0 : 0 < ‖w‖ := by nlinarith [abs_nonneg u]
  have hn1 : 0 < ‖w + 1‖ := by linarith [abs_nonneg u]
  have hn2 : 0 < ‖w + 2‖ := by linarith [abs_nonneg u]
  change ‖1 / (w * (w + 1) * (w + 2))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, norm_mul, Real.rpow_neg (by positivity : 0 ≤ 1 + |u|),
    Real.rpow_ofNat]
  rw [show (16 / δ) * ((1 + |u|) ^ 3)⁻¹ = 16 / (δ * (1 + |u|) ^ 3) by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖w‖ * ‖w + 1‖ * ‖w + 2‖)
    (by positivity : 0 < δ * (1 + |u|) ^ 3)).mpr
  nlinarith

 theorem densityDetectorKernel_high_bound (x u : ℝ) (hu : 0 < |u|) :
    ‖densityDetectorKernel ((x : ℂ) + (u : ℂ) * I)‖ ≤ (|u| ^ 3)⁻¹ := by
  let w : ℂ := (x : ℂ) + (u : ℂ) * I
  have h0 : |u| ≤ ‖w‖ := by simpa [w] using Complex.abs_im_le_norm w
  have h1 : |u| ≤ ‖w + 1‖ := by simpa [w] using Complex.abs_im_le_norm (w + 1)
  have h2 : |u| ≤ ‖w + 2‖ := by simpa [w] using Complex.abs_im_le_norm (w + 2)
  have hp : |u| ^ 3 ≤ ‖w‖ * ‖w + 1‖ * ‖w + 2‖ := by
    have h01 := mul_le_mul h0 h1 hu.le (norm_nonneg _)
    have h012 := mul_le_mul h01 h2 hu.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    nlinarith
  change ‖1 / (w * (w + 1) * (w + 2))‖ ≤ _
  rw [norm_div, norm_one, norm_mul, norm_mul, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hu 3) hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogNormDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

 theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hne : f x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (f' / f x).re x := by
  have hn : ‖f x‖ ≠ 0 := norm_ne_zero_iff.mpr hne
  have hd := (hf.norm_sq.log (pow_ne_zero 2 hn)).div_const 2
  have he : (2 * inner ℝ (f x) f' / ‖f x‖ ^ 2) / 2 = (f' / f x).re := by
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, Complex.div_re,
      ← Complex.normSq_eq_norm_sq]
    change 2 * (f' * (starRingEnd ℂ) (f x)).re / Complex.normSq (f x) / 2 = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [he] at hd
  convert hd using 1
  ext t
  rw [Real.log_pow]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ComplexLowZeroBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def lowZeroIndices (Z : ∀ χ, ComplexZeroEnumeration χ)
    (F : Finset PrimitiveComplexCharacter) (T : ℝ) : Finset (Σ _χ : PrimitiveComplexCharacter, ℕ) :=
  F.sigma fun χ => ((Z χ).heightIndices T).filter (fun i => 1 / 2 ≤ ((Z χ).zeros i).re)

theorem complex_zero_density_exponential
    (Z : ∀ χ, ComplexZeroEnumeration χ) {C : ℝ} (hC : 0 ≤ C)
    (hdensity : ∀ (Q : ℕ), 1 ≤ Q → ∀ (T σ : ℝ), 2 ≤ T →
      1 / 2 ≤ σ → σ ≤ 1 → ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ((Z χ).count σ T : ℝ)) ≤
        C * ((Q : ℝ) ^ 2 * T) ^ (3 * (1 - σ) / (2 - σ)) *
          (Real.log ((Q : ℝ) * T)) ^ 13)
    (Q : ℕ) (hQ : 1 ≤ Q) (T y : ℝ) (hT : 2 ≤ T) (hy : 0 ≤ y) (hy' : y ≤ 1 / 2)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q) :
    (∑ χ ∈ F, ((Z χ).count (1 - y) T : ℝ)) ≤
      (C * (Real.log ((Q : ℝ) * T)) ^ 13) *
        Real.exp ((3 * Real.log ((Q : ℝ) ^ 2 * T)) * y) := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hbase : 1 ≤ (Q : ℝ) ^ 2 * T := by nlinarith
  have hlog : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  have hexp : 3 * (1 - (1 - y)) / (2 - (1 - y)) ≤ 3 * y := by
    calc
      _ = 3 * y / (1 + y) := by congr 1 <;> ring
      _ ≤ 3 * y := div_le_self (by positivity) (by linarith)
  have hp := Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hd := hdensity Q hQ T (1 - y) hT (by linarith) (by linarith) F hF
  apply hd.trans
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hC)
    (pow_nonneg hlog 13)
  have he : ((Q : ℝ) ^ 2 * T) ^ (3 * y) =
      Real.exp ((3 * Real.log ((Q : ℝ) ^ 2 * T)) * y) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < (Q : ℝ) ^ 2 * T)]
    congr 1
    ring
  rw [he] at hm
  convert hm using 1
  ring

theorem lowZeroIndices_count_bound
    (Z : ∀ χ, ComplexZeroEnumeration χ) (F : Finset PrimitiveComplexCharacter)
    (T A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      (∑ χ ∈ F, ((Z χ).count (1 - y) T : ℝ)) ≤ B * Real.exp (A * y)) :
    ∀ t : ℝ, 0 ≤ t →
      (((lowZeroIndices Z F T).filter
        (fun z => 1 - ((Z z.1).zeros z.2).re ≤ t)).card : ℝ) ≤ B * Real.exp (A * t) := by
  intro t ht
  let y := min t (1 / 2 : ℝ)
  have hy : 0 ≤ y := le_min ht (by norm_num)
  have hy' : y ≤ 1 / 2 := min_le_right _ _
  have hsub : (lowZeroIndices Z F T).filter
      (fun z => 1 - ((Z z.1).zeros z.2).re ≤ t) ⊆
      F.sigma (fun χ => ((Z χ).heightIndices T).filter
        (fun i => 1 - y ≤ ((Z χ).zeros i).re)) := by
    intro z hz
    obtain ⟨hz, hgap⟩ := Finset.mem_filter.mp hz
    obtain ⟨hχ, hi⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hi, hre⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_sigma.mpr
    refine ⟨hχ, Finset.mem_filter.mpr ⟨hi, ?_⟩⟩
    have hh : 1 - ((Z z.1).zeros z.2).re ≤ y := le_min hgap (by linarith)
    linarith
  calc
    _ ≤ ((F.sigma (fun χ => ((Z χ).heightIndices T).filter
        (fun i => 1 - y ≤ ((Z χ).zeros i).re))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = ∑ χ ∈ F, ((Z χ).count (1 - y) T : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      rfl
    _ ≤ B * Real.exp (A * y) := hd y hy hy'
    _ ≤ B * Real.exp (A * t) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) hA)) hB

theorem low_zero_laplace_bound
    (Z : ∀ χ, ComplexZeroEnumeration χ) (F : Finset PrimitiveComplexCharacter)
    (T A B M u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 4 * A ≤ M) (hu : 0 ≤ u)
    (hgap : ∀ χ ∈ F, ∀ i ∈ (Z χ).heightIndices T, u ≤ 1 - ((Z χ).zeros i).re)
    (hd : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 2 →
      (∑ χ ∈ F, ((Z χ).count (1 - y) T : ℝ)) ≤ B * Real.exp (A * y)) :
    (∑ χ ∈ F, ∑ i ∈ ((Z χ).heightIndices T).filter
      (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
        Real.exp (-M * (1 - ((Z χ).zeros i).re))) ≤
      2 * B ^ 2 * Real.exp (-(M * u) / 2) := by
  have hh := finite_laplace_density_bound (lowZeroIndices Z F T)
    (fun z => 1 - ((Z z.1).zeros z.2).re) A B M u hA hB hM hu
    (fun z hz => hgap z.1 (Finset.mem_sigma.mp hz).1 z.2
      (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).1)
    (lowZeroIndices_count_bound Z F T A B hA hB hd)
  simpa only [lowZeroIndices, Finset.sum_sigma] using hh

end Ostmann

end OAI

end
