import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TailLogImbalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelLineBound
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityHybridIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators SchwartzMap FourierTransform Classical

 theorem density_finite_localized_integrable (S : Finset ℕ)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) :
    Integrable (fun x : ℝ => ‖∑ n ∈ S, a n * W ((x - Real.log n) / h)‖ ^ 2) := by
  have hi := density_localized_square_integrable W h hh
    (fun n : S => a n) (fun n : S => Real.log n)
  have he (x : ℝ) : (∑ n : S, a n * W ((x - Real.log n) / h)) =
      ∑ n ∈ S, a n * W ((x - Real.log n) / h) :=
    Finset.sum_coe_sort S (fun n : ℕ => a n * W ((x - Real.log n) / h))
  simpa only [he] using hi

 theorem density_window_energy_integral (S : Finset ℕ)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) :
    (∫ x : ℝ, ∑ n ∈ S, ‖a n * W ((x - Real.log n) / h)‖ ^ 2) =
      h * (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  rw [integral_finsetSum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    simp only [norm_mul, mul_pow, integral_const_mul, density_shifted_window_square W h hh]
    ring
  · intro n _
    simpa only [norm_mul, mul_pow] using
      (density_shifted_window_integrable W h hh (Real.log n)).const_mul (‖a n‖ ^ 2)

 theorem density_integrated_localized_sieve (N Q : ℕ) (hQ : 1 ≤ Q)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ)
    (F : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hF : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) :
    (∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        (2 * N * h + (Q : ℝ) ^ 2 + 2) * h *
          (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hi : Integrable (fun x : ℝ => (2 * N * h + (Q : ℝ) ^ 2 + 2) *
      ∑ n ∈ Finset.Icc 1 N, ‖a n * W ((x - Real.log n) / h)‖ ^ 2) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro n _
    simpa only [norm_mul, mul_pow] using
      (density_shifted_window_integrable W h hh (Real.log n)).const_mul (‖a n‖ ^ 2)
  have hm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))) hi
    (Filter.Eventually.of_forall (fun x => localized_multiplicative_sieve N Q hQ x h hh W hW a F hF))
  rw [integral_const_mul, density_window_energy_integral _ W h hh] at hm
  simpa only [mul_assoc] using hm

 theorem density_hybrid_window (N Q : ℕ) (hQ : 1 ≤ Q)
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hwindow : h * T ≤ 1) (hW : ∀ y, 1 ≤ |y| → W y = 0)
    (hWlower : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖) (a : ℕ → ℂ)
    (F : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hF : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) :
    h ^ 2 * c ^ 2 * (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
      ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t))‖ ^ 2) ≤
      (2 * N * h + (Q : ℝ) ^ 2 + 2) * h *
        (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hint (q : ℕ) (χ : DirichletCharacter ℂ q) :
      Integrable (fun x : ℝ => ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * W ((x - Real.log n) / h)‖ ^ 2) :=
    density_finite_localized_integrable _ W h hh _
  have hpoint (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    density_height_window_bound W c h T hc hh hwindow hWlower
      (fun n : Finset.Icc 1 N => a n * χ (n.val : ZMod q))
      (fun n : Finset.Icc 1 N => Real.log n)
  have he1 (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (∑ n : Finset.Icc 1 N, a n * χ (n.val : ZMod q) *
        realAdditivePhase (-(Real.log n * t))) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) *
        realAdditivePhase (-(Real.log n * t)) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t)))
  have he2 (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
      (∑ n : Finset.Icc 1 N, a n * χ (n.val : ZMod q) *
        W ((x - Real.log n) / h)) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * W ((x - Real.log n) / h) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * W ((x - Real.log n) / h))
  simp only [he1, he2] at hpoint
  have hs := Finset.sum_le_sum (s := Finset.Icc 1 Q) (fun q _ =>
    Finset.sum_le_sum (s := F q) (fun χ _ => hpoint q χ))
  simp only [← Finset.mul_sum] at hs
  have he : (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
      ∫ x : ℝ, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * W ((x - Real.log n) / h)‖ ^ 2) =
      ∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ‖∑ n ∈ Finset.Icc 1 N,
          a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2 := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q _
      rw [integral_finsetSum _ (fun χ _ => by
        simpa only [mul_right_comm] using hint q χ)]
      apply Finset.sum_congr rfl
      intro χ _
      simp only [mul_right_comm]
    · intro q _
      apply integrable_finsetSum
      intro χ _
      simpa only [mul_right_comm] using hint q χ
  rw [he] at hs
  exact hs.trans (density_integrated_localized_sieve N Q hQ W h hh hW a F hF)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityHybridSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators SchwartzMap FourierTransform Classical

 theorem hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t))‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨c, W, hc, hW, _, hWlower⟩ := exists_density_localizer
  let K : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨3 * (K + 1) / c ^ 2, by positivity, ?_⟩
  intro N Q hQ T hT a F hF
  have hTpos : 0 < T := by linarith
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hh : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hb := density_hybrid_window N Q hQ W c T⁻¹ T hc hh
    (by rw [inv_mul_cancel₀ hTpos.ne']) hW hWlower a F hF
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hd : 0 < T⁻¹ ^ 2 * c ^ 2 := mul_pos (pow_pos hh 2) hc2
  have hb' := (le_div_iff₀' hd).mpr hb
  have hid : ((2 * (N : ℝ) * T⁻¹ + (Q : ℝ) ^ 2 + 2) * T⁻¹ * K * E) /
      (T⁻¹ ^ 2 * c ^ 2) =
        (K / c ^ 2) * (2 * N + ((Q : ℝ) ^ 2 + 2) * T) * E := by
    field_simp
    ring
  change _ ≤ ((2 * (N : ℝ) * T⁻¹ + (Q : ℝ) ^ 2 + 2) * T⁻¹ * K * E) /
    (T⁻¹ ^ 2 * c ^ 2) at hb'
  rw [hid] at hb'
  apply hb'.trans
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hsize : 2 * (N : ℝ) + ((Q : ℝ) ^ 2 + 2) * T ≤
      3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg (by linarith : 0 ≤ (Q : ℝ) ^ 2 - 1) hTpos.le]
  have hbase : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2 * T := by positivity
  have hfirst := mul_le_mul_of_nonneg_left hsize (div_nonneg hK hc2.le)
  have hsecond := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith : K ≤ K + 1) hc2.le)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbase)
  have hbound : (K / c ^ 2) * (2 * (N : ℝ) + ((Q : ℝ) ^ 2 + 2) * T) ≤
      (3 * (K + 1) / c ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
    calc
      _ ≤ (K / c ^ 2) * (3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) := hfirst
      _ ≤ ((K + 1) / c ^ 2) * (3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) := hsecond
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right hbound hE

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySobolevPoint.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped ComplexConjugate

 theorem density_energy_derivative_bound {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    ‖deriv (fun t => ‖f t‖ ^ 2) x‖ ≤ ‖f x‖ ^ 2 + ‖f'‖ ^ 2 := by
  rw [hf.norm_sq.deriv]
  have hi := norm_inner_le_norm (𝕜 := ℝ) (f x) f'
  have hnorm : ‖(2 : ℝ) * inner ℝ (f x) f'‖ ≤ 2 * (‖f x‖ * ‖f'‖) := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left hi (by norm_num)
  exact hnorm.trans (by nlinarith [sq_nonneg (‖f x‖ - ‖f'‖)])

 theorem density_energy_oscillation (f g : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (a b t u : ℝ) (ht : t ∈ Icc a b) (hu : u ∈ Icc a b) :
    ‖f t‖ ^ 2 ≤ ‖f u‖ ^ 2 + ∫ x in a..b, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hcE : Continuous (fun x => ‖f x‖ ^ 2) := hcont.norm.pow 2
  have hcB : Continuous (fun x => ‖f x‖ ^ 2 + ‖g x‖ ^ 2) :=
    (hcont.norm.pow 2).add (hg.norm.pow 2)
  have hdE : Differentiable ℝ (fun x => ‖f x‖ ^ 2) := fun x => (hf x).norm_sq.differentiableAt
  have hbound : ∀ᵐ x : ℝ, ‖deriv (fun t => ‖f t‖ ^ 2) x‖ ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2 :=
    Filter.Eventually.of_forall (fun x => density_energy_derivative_bound (hf x))
  have hab : a ≤ b := ht.1.trans ht.2
  have hbnon : ∀ᵐ x : ℝ, 0 ≤ ‖f x‖ ^ 2 + ‖g x‖ ^ 2 :=
    Filter.Eventually.of_forall (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hstep (v w : ℝ) (hv : v ∈ Icc a b) (hw : w ∈ Icc a b) (hvw : v ≤ w) :
      ‖‖f w‖ ^ 2 - ‖f v‖ ^ 2‖ ≤ ∫ x in a..b, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
    have h := norm_sub_le_integral_of_norm_deriv_le_of_le hvw hcE.continuousOn
      hdE.differentiableOn (hbound.mono (fun _ hx _ => hx)) (hcB.intervalIntegrable v w)
    have hm := intervalIntegral.integral_mono_interval hv.1 hvw hw.2 (ae_restrict_of_ae hbnon)
      (hcB.intervalIntegrable a b)
    exact h.trans hm
  have hdiff : ‖‖f t‖ ^ 2 - ‖f u‖ ^ 2‖ ≤
      ∫ x in a..b, (‖f x‖ ^ 2 + ‖g x‖ ^ 2) := by
    rcases le_total u t with h | h
    · exact hstep u t hu ht h
    · simpa only [norm_sub_rev] using hstep t u ht hu h
  have hl := (le_abs_self (‖f t‖ ^ 2 - ‖f u‖ ^ 2)).trans
    (by simpa only [Real.norm_eq_abs] using hdiff)
  linarith

 theorem density_unit_interval_sample (f g : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ 2 * (∫ x in t - 1 / 2..t + 1 / 2, ‖f x‖ ^ 2) +
      ∫ x in t - 1 / 2..t + 1 / 2, ‖g x‖ ^ 2 := by
  let lo : ℝ := t - 1 / 2
  let hi : ℝ := t + 1 / 2
  let F : ℝ → ℝ := fun x => ‖f x‖ ^ 2
  let G : ℝ → ℝ := fun x => ‖g x‖ ^ 2
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hab : lo ≤ hi := by dsimp [lo, hi]; linarith
  have hlen : hi - lo = 1 := by dsimp [lo, hi]; ring
  have hF : IntervalIntegrable F volume lo hi := (hcont.norm.pow 2).intervalIntegrable _ _
  have hG : IntervalIntegrable G volume lo hi := (hg.norm.pow 2).intervalIntegrable _ _
  let energy : ℝ := ∫ x in lo..hi, (F x + G x)
  have hconst (c : ℝ) : (∫ _ in lo..hi, c) = c := by
    rw [intervalIntegral.integral_const, hlen, one_smul]
  have hpoint : ∀ u ∈ Icc lo hi, F t ≤ F u + energy := by
    intro u hu
    exact density_energy_oscillation f g hf hg lo hi t u
      ⟨by dsimp [lo]; linarith, by dsimp [hi]; linarith⟩ hu
  have hmain := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := F t)) (hF.add (intervalIntegrable_const (c := energy))) hpoint
  rw [hconst, intervalIntegral.integral_add hF (intervalIntegrable_const (c := energy)), hconst] at hmain
  have henergy : energy = (∫ x in lo..hi, F x) + ∫ x in lo..hi, G x :=
    intervalIntegral.integral_add hF hG
  rw [henergy, ← add_assoc, ← two_mul] at hmain
  exact hmain

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySeparatedSampling.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem density_disjoint_sample_windows {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|) :
    Set.Pairwise (↑S) (fun i j => Disjoint (Ioc (t i - 1 / 2) (t i + 1 / 2))
      (Ioc (t j - 1 / 2) (t j + 1 / 2))) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hh := hsep i hi j hj hij
  have hn : |t i - t j| < 1 := abs_lt.mpr ⟨by linarith [hx.2, hy.1], by linarith [hy.2, hx.1]⟩
  linarith

 theorem density_sample_window_integrals {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (T : ℝ) (hT : ∀ i ∈ S, |t i| ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|)
    (F : ℝ → ℝ) (hF : Continuous F) (hFnon : ∀ x, 0 ≤ F x) :
    (∑ i ∈ S, ∫ x in t i - 1 / 2..t i + 1 / 2, F x) ≤
      ∫ x in Icc (-T - 1) (T + 1), F x := by
  have he : (∑ i ∈ S, ∫ x in t i - 1 / 2..t i + 1 / 2, F x) =
      ∫ x in ⋃ i ∈ S, Ioc (t i - 1 / 2) (t i + 1 / 2), F x := by
    have horder (i : ι) : t i - 1 / 2 ≤ t i + 1 / 2 := by linarith
    simp_rw [intervalIntegral.integral_of_le (horder _)]
    exact (integral_biUnion_finset S (fun _ _ => measurableSet_Ioc)
      (density_disjoint_sample_windows S t hsep)
      (fun i _ => hF.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).symm
  rw [he]
  apply setIntegral_mono_set hF.integrableOn_Icc (Filter.Eventually.of_forall hFnon)
  apply Filter.Eventually.of_forall
  intro x hx
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp hx
  have ht := abs_le.mp (hT i hi)
  exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩

 theorem density_separated_samples {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (T : ℝ) (hT : ∀ i ∈ S, |t i| ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|)
    (f g : ℝ → ℂ) (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) :
    (∑ i ∈ S, ‖f (t i)‖ ^ 2) ≤
      2 * (∫ x in Icc (-T - 1) (T + 1), ‖f x‖ ^ 2) +
        ∫ x in Icc (-T - 1) (T + 1), ‖g x‖ ^ 2 := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hs := Finset.sum_le_sum (s := S) (fun i _ => density_unit_interval_sample f g hf hg (t i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  apply hs.trans
  exact add_le_add
    (mul_le_mul_of_nonneg_left (density_sample_window_integrals S t T hT hsep
      (fun x => ‖f x‖ ^ 2) (hfc.norm.pow 2) (fun _ => sq_nonneg _)) (by norm_num))
    (density_sample_window_integrals S t T hT hsep
      (fun x => ‖g x‖ ^ 2) (hg.norm.pow 2) (fun _ => sq_nonneg _))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPolynomialDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def densityDerivativeCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (-2 * (Real.pi : ℂ) * Complex.I * (Real.log n : ℂ)) * a n

 theorem density_log_phase_derivative (l t : ℝ) :
    HasDerivAt (fun x : ℝ => realAdditivePhase (-(l * x)))
      ((-2 * (Real.pi : ℂ) * Complex.I * (l : ℂ)) * realAdditivePhase (-(l * t))) t := by
  let k : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (l : ℂ)
  have he (x : ℝ) : realAdditivePhase (-(l * x)) = Complex.exp (k * (x : ℂ)) := by
    unfold realAdditivePhase
    congr 1
    dsimp [k]
    push_cast
    ring
  have hd := (((hasDerivAt_id t).ofReal_comp).const_mul k).cexp
  simp only [id_eq, Complex.ofReal_one, mul_one] at hd
  convert hd using 1
  · funext x
    exact he x
  · rw [he]
    change k * Complex.exp (k * (t : ℂ)) = Complex.exp (k * (t : ℂ)) * k
    ring

 theorem density_polynomial_hasDerivAt (S : Finset ℕ) (a : ℕ → ℂ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ n ∈ S, a n * realAdditivePhase (-(Real.log n * x)))
      (∑ n ∈ S, densityDerivativeCoeff a n * realAdditivePhase (-(Real.log n * t))) t := by
  convert HasDerivAt.fun_sum (u := S) (fun n _ =>
    (density_log_phase_derivative (Real.log n) t).const_mul (a n)) using 1
  apply Finset.sum_congr rfl
  intro n _
  unfold densityDerivativeCoeff
  ring

 theorem density_polynomial_continuous (S : Finset ℕ) (a : ℕ → ℂ) :
    Continuous (fun t : ℝ => ∑ n ∈ S, a n * realAdditivePhase (-(Real.log n * t))) :=
  continuous_iff_continuousAt.mpr (fun t => (density_polynomial_hasDerivAt S a t).continuousAt)

 theorem density_derivative_coefficient_bound (N : ℕ) (a : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityDerivativeCoeff a n‖ ^ 2) ≤
      64 * (Real.log (N + 1 : ℕ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hlogN : Real.log n ≤ Real.log (N + 1 : ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ N + 1))
  have hcoef : ‖-2 * (Real.pi : ℂ) * Complex.I * (Real.log n : ℂ)‖ ≤
      8 * Real.log (N + 1 : ℕ) := by
    simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos Real.pi_pos,
      abs_of_nonneg hlog]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  rw [densityDerivativeCoeff, norm_mul, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith [norm_nonneg (-2 * (Real.pi : ℂ) * Complex.I * (Real.log n : ℂ))]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDiscreteHybrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem discrete_hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      ∀ (ι : Type) (R : (q : ℕ) → DirichletCharacter ℂ q → Finset ι)
        (t : (q : ℕ) → DirichletCharacter ℂ q → ι → ℝ),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, ∀ i ∈ R q χ, |t q χ i| ≤ T) →
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, ∀ i ∈ R q χ, ∀ j ∈ R q χ,
        i ≠ j → 1 ≤ |t q χ i - t q χ j|) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q, ∑ i ∈ R q χ,
        ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) *
          realAdditivePhase (-(Real.log n * t q χ i))‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
          (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hmean⟩ := hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT a F hF ι R t ht hsep
  have hT1 : 1 ≤ T + 1 := by linarith
  have hder (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :
      densityDerivativeCoeff (fun m => a m * χ (m : ZMod q)) n =
        densityDerivativeCoeff a n * χ (n : ZMod q) := by
    unfold densityDerivativeCoeff
    ring
  have hpoint (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (χ : DirichletCharacter ℂ q) (hχ : χ ∈ F q) :
      (∑ i ∈ R q χ, ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) *
        realAdditivePhase (-(Real.log n * t q χ i))‖ ^ 2) ≤
      2 * (∫ u in Icc (-(T + 1)) (T + 1), ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * u))‖ ^ 2) +
        ∫ u in Icc (-(T + 1)) (T + 1), ‖∑ n ∈ Finset.Icc 1 N,
          densityDerivativeCoeff a n * χ (n : ZMod q) *
            realAdditivePhase (-(Real.log n * u))‖ ^ 2 := by
    have hp := density_separated_samples (R q χ) (t q χ) T (ht q hq χ hχ) (hsep q hq χ hχ)
      (fun u => ∑ n ∈ Finset.Icc 1 N, (a n * χ (n : ZMod q)) *
        realAdditivePhase (-(Real.log n * u)))
      (fun u => ∑ n ∈ Finset.Icc 1 N,
        densityDerivativeCoeff (fun m => a m * χ (m : ZMod q)) n *
          realAdditivePhase (-(Real.log n * u)))
      (density_polynomial_hasDerivAt _ _) (density_polynomial_continuous _ _)
    simpa only [hder, show -T - 1 = -(T + 1) by ring] using hp
  have hs := Finset.sum_le_sum (s := Finset.Icc 1 Q) (fun q hq =>
    Finset.sum_le_sum (s := F q) (fun χ hχ => hpoint q hq χ hχ))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have ha := hmean N Q hQ (T + 1) hT1 a F hF
  have hd := hmean N Q hQ (T + 1) hT1 (densityDerivativeCoeff a) F hF
  have hB : 0 ≤ C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) := by positivity
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (density_derivative_coefficient_bound N a) hB)
  have hb := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) hd'
  apply hs.trans
  convert hb using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityVerticalPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def densityVerticalPoint (σ t : ℝ) : ℂ :=
  (σ : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * t

noncomputable def densityVerticalCoeff (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) : ℂ :=
  a n / (n : ℂ) ^ (σ : ℂ)

 theorem density_vertical_term (a : ℂ) (σ t : ℝ) (n : ℕ) (hn : 0 < n) :
    a / (n : ℂ) ^ densityVerticalPoint σ t =
      (a / (n : ℂ) ^ (σ : ℂ)) * realAdditivePhase (-(Real.log n * t)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (show (0 : ℝ) ≤ n by positivity)).symm
  have he : ((n : ℂ) ^ (2 * (Real.pi : ℂ) * Complex.I * t))⁻¹ =
      realAdditivePhase (-(Real.log n * t)) := by
    rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_neg, hlog]
    unfold realAdditivePhase
    congr 1
    push_cast
    ring
  rw [densityVerticalPoint, Complex.cpow_add _ _ hnC, div_mul_eq_div_mul_one_div,
    one_div, he]

 theorem density_vertical_polynomial (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (a : ℕ → ℂ) (σ t : ℝ) :
    (∑ n ∈ S, a n / (n : ℂ) ^ densityVerticalPoint σ t) =
      ∑ n ∈ S, densityVerticalCoeff a σ n * realAdditivePhase (-(Real.log n * t)) := by
  exact Finset.sum_congr rfl (fun n hn => density_vertical_term _ σ t n (hS n hn))

 theorem densityVerticalCoeff_norm (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) (hn : 0 < n) :
    ‖densityVerticalCoeff a σ n‖ = ‖a n‖ / (n : ℝ) ^ σ := by
  rw [densityVerticalCoeff, norm_div]
  congr 1
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  rfl

 theorem densityVerticalCoeff_half_square (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) :
    ‖densityVerticalCoeff a (1 / 2) n‖ ^ 2 = ‖a n‖ ^ 2 / n := by
  have hden : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [densityVerticalCoeff_norm a _ n hn, div_pow, hden]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityMollifierMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem densityMollifier_vertical {q : ℕ} (X : ℕ) (χ : DirichletCharacter ℂ q) (σ t : ℝ) :
    densityMollifier X χ (densityVerticalPoint σ t) =
      ∑ n ∈ Finset.Icc 1 X,
        densityVerticalCoeff (fun n => (ArithmeticFunction.moebius n : ℂ)) σ n *
          χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t)) := by
  unfold densityMollifier
  apply Finset.sum_congr rfl
  intro n hn
  rw [density_vertical_term _ σ t n (Finset.mem_Icc.mp hn).1]
  unfold densityVerticalCoeff
  ring

 theorem density_mobius_half_energy (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 X,
      ‖densityVerticalCoeff (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 / 2) n‖ ^ 2) ≤
        1 + Real.log X := by
  have hsum : (∑ n ∈ Finset.Icc 1 X,
      ‖densityVerticalCoeff (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 / 2) n‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹ := by
    apply Finset.sum_le_sum
    intro n hn
    rw [densityVerticalCoeff_half_square _ n (Finset.mem_Icc.mp hn).1]
    have hm : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    have hsq : ‖(ArithmeticFunction.moebius n : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (ArithmeticFunction.moebius n : ℂ)]
    simpa only [one_div] using div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n)
  apply hsum.trans
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    using harmonic_le_one_add_log X

 theorem critical_mollifier_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ∫ t in Icc (-T) T, ‖densityMollifier X χ (densityVerticalPoint (1 / 2) t)‖ ^ 2) ≤
          C * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X) := by
  obtain ⟨C, hC, hmean⟩ := hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro X Q hQ T hT F hF
  have h := hmean X Q hQ T hT
    (densityVerticalCoeff (fun n => (ArithmeticFunction.moebius n : ℂ)) (1 / 2)) F hF
  simp only [← densityMollifier_vertical] at h
  exact h.trans (mul_le_mul_of_nonneg_left (density_mobius_half_energy X) (by positivity))

 theorem density_divisor_half_energy (N : ℕ) (a : ℕ → ℂ)
    (ha : ∀ n ∈ Finset.Icc 1 N, ‖a n‖ ≤ n.divisors.card) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a (1 / 2) n‖ ^ 2) ≤
      (1 + Real.log N) ^ 4 := by
  apply (Finset.sum_le_sum (fun n hn => ?_)).trans (density_divisor_square_harmonic N)
  rw [densityVerticalCoeff_half_square _ n (Finset.mem_Icc.mp hn).1]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (Nat.cast_nonneg n)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityShiftedDivisorEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem densityVerticalCoeff_square (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) (hn : 0 < n) :
    ‖densityVerticalCoeff a σ n‖ ^ 2 = ‖a n‖ ^ 2 / (n : ℝ) ^ (2 * σ) := by
  rw [densityVerticalCoeff_norm a σ n hn, div_pow]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ n)]
  congr 1
  norm_num
  ring

 theorem density_divisor_shifted_head (N : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    (∑ n ∈ Finset.Icc 1 N,
      ‖densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c) n‖ ^ 2) ≤
        (1 + Real.log N) ^ 4 := by
  apply (Finset.sum_le_sum (fun n hn => ?_)).trans (density_divisor_square_harmonic N)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [densityVerticalCoeff_square _ _ n (Finset.mem_Icc.mp hn).1]
  simp only [Complex.norm_natCast]
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  calc
    (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (n : ℝ) ^ (2 * (1 / 2 + c)) :=
      Real.rpow_le_rpow_of_exponent_le hnR (by linarith)

 theorem density_divisor_shifted_tail (S : Finset ℕ) (M N : ℕ) (hM : 1 ≤ M)
    (hS : S ⊆ Finset.Icc M N) :
    (∑ n ∈ S,
      ‖densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + (1 : ℝ)) n‖ ^ 2) ≤
        (N : ℝ) * (1 + Real.log N) ^ 3 / (M : ℝ) ^ 3 := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc
    _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / (M : ℝ) ^ 3 := by
      apply Finset.sum_le_sum
      intro n hn
      have hMn := (Finset.mem_Icc.mp (hS hn)).1
      have hnpos : 0 < n := lt_of_lt_of_le (by omega : 0 < M) hMn
      rw [densityVerticalCoeff_square _ _ n hnpos]
      norm_num only [Complex.norm_natCast, show (2 : ℝ) * (1 / 2 + 1) = 3 by norm_num,
        Real.rpow_natCast]
      have hp : (M : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
        pow_le_pow_left₀ hMp.le (by exact_mod_cast hMn) 3
      convert div_le_div_of_nonneg_left (sq_nonneg (n.divisors.card : ℝ)) (pow_pos hMp 3) hp using 1
      simp only [Real.rpow_ofNat]
    _ = (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2) / (M : ℝ) ^ 3 := by rw [Finset.sum_div]
    _ ≤ (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2) / (M : ℝ) ^ 3 := by
      apply div_le_div_of_nonneg_right _ (pow_nonneg hMp.le 3)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Icc.mp (hS hn)).1,
          (Finset.mem_Icc.mp (hS hn)).2⟩
      · intro n _ _
        positivity
    _ ≤ _ := div_le_div_of_nonneg_right (density_divisor_square_sum N) (pow_nonneg hMp.le 3)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDivisorBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_divisor_block_energy (S : Finset ℕ) (M N : ℕ) (hM : 1 ≤ M)
    (hS : S ⊆ Finset.Icc M N) (a : ℕ → ℂ)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ n.divisors.card) (σ : ℝ) (hσ : 0 ≤ σ) :
    (∑ n ∈ S, ‖densityVerticalCoeff a σ n‖ ^ 2) ≤
      (N : ℝ) * (1 + Real.log N) ^ 3 / (M : ℝ) ^ (2 * σ) := by
  have hMp : (0 : ℝ) < M := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hM)
  calc
    _ ≤ ∑ n ∈ S, (n.divisors.card : ℝ) ^ 2 / (M : ℝ) ^ (2 * σ) := by
      apply Finset.sum_le_sum
      intro n hn
      have hMn := (Finset.mem_Icc.mp (hS hn)).1
      have hnp : 0 < n := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one hM) hMn
      rw [densityVerticalCoeff_square a σ n hnp]
      apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha n hn) 2) (by positivity)).trans
      exact div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos hMp _)
        (Real.rpow_le_rpow hMp.le (by exact_mod_cast hMn) (by positivity))
    _ = (∑ n ∈ S, (n.divisors.card : ℝ) ^ 2) / (M : ℝ) ^ (2 * σ) := by rw [Finset.sum_div]
    _ ≤ (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ 2) / (M : ℝ) ^ (2 * σ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Icc.mp (hS hn)).1, (Finset.mem_Icc.mp (hS hn)).2⟩
      · intro n _ _
        positivity
    _ ≤ _ := div_le_div_of_nonneg_right (density_divisor_square_sum N) (by positivity)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityShiftedHybrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Interval Classical

 theorem density_interval_translate_le (f : ℝ → ℝ) (hf : Continuous f)
    (hf0 : ∀ t, 0 ≤ f t) (T u : ℝ) (hT : 0 ≤ T) :
    (∫ t in Icc (-T) T, f (t + u)) ≤
      ∫ t in Icc (-(T + |u|)) (T + |u|), f t := by
  have he : (∫ t in Icc (-T) T, f (t + u)) =
      ∫ t in Icc (-T + u) (T + u), f t := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_of_le (by linarith : -T + u ≤ T + u),
      ← integral_Icc_eq_integral_Ioc]
  rw [he]
  apply setIntegral_mono_set hf.integrableOn_Icc (Filter.Eventually.of_forall hf0)
  apply Filter.Eventually.of_forall
  intro t ht
  exact ⟨by linarith [ht.1, neg_le_abs u], by linarith [ht.2, le_abs_self u]⟩

 theorem shifted_hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T u : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * (t + u)))‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + |u|)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T u hT a F hF
  apply le_trans _ (hb N Q hQ (T + |u|) (by linarith [abs_nonneg u]) a F hF)
  apply Finset.sum_le_sum
  intro q hq
  apply Finset.sum_le_sum
  intro χ hχ
  let f : ℝ → ℝ := fun t => ‖∑ n ∈ Finset.Icc 1 N,
    a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t))‖ ^ 2
  have hc : Continuous f := by
    dsimp [f, realAdditivePhase]
    fun_prop
  exact density_interval_translate_le f hc (fun t => sq_nonneg _) T u (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityGaussianHybrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem densityHalfGaussian_first_moment :
    Integrable (fun u : ℝ => densityHalfGaussian u * |u|) := by
  have h := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).norm
  convert h using 1
  funext u
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  unfold densityHalfGaussian
  rw [mul_comm]
  congr 1
  congr 1
  ring

 theorem gaussian_hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      (∫ u : ℝ, densityHalfGaussian u *
        (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
          ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * (t + u)))‖ ^ 2)) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := shifted_hybrid_multiplicative_large_sieve
  let G0 := ∫ u : ℝ, densityHalfGaussian u
  let G1 := ∫ u : ℝ, densityHalfGaussian u * |u|
  have hG0 : 0 < G0 := densityHalfGaussian_integral_pos
  have hG1 : 0 ≤ G1 := integral_nonneg (fun u => mul_nonneg (densityHalfGaussian_pos u).le (abs_nonneg u))
  refine ⟨C * (G0 + G1), by positivity, ?_⟩
  intro N Q hQ T hT a F hF
  let E := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  let A := (N : ℝ) + (Q : ℝ) ^ 2 * T
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let H : ℝ → ℝ := fun u => ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
    ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
      a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * (t + u)))‖ ^ 2
  have hmaj : Integrable (fun u => densityHalfGaussian u * (C * (A + (Q : ℝ) ^ 2 * |u|) * E)) := by
    have he : (fun u => densityHalfGaussian u * (C * (A + (Q : ℝ) ^ 2 * |u|) * E)) =
        (fun u => (C * E * A) * densityHalfGaussian u +
          (C * E * (Q : ℝ) ^ 2) * (densityHalfGaussian u * |u|)) := by
      funext u
      ring
    rw [he]
    exact (densityHalfGaussian_integrable.const_mul _).add (densityHalfGaussian_first_moment.const_mul _)
  have hmean : (∫ u, densityHalfGaussian u * H u) ≤
      ∫ u, densityHalfGaussian u * (C * (A + (Q : ℝ) ^ 2 * |u|) * E) := by
    apply integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun u => mul_nonneg (densityHalfGaussian_pos u).le
        (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          integral_nonneg (fun _ => sq_nonneg _)))))) hmaj
    apply Filter.Eventually.of_forall
    intro u
    have h := hb N Q hQ T u hT a F hF
    have he : (N : ℝ) + (Q : ℝ) ^ 2 * (T + |u|) = A + (Q : ℝ) ^ 2 * |u| := by dsimp [A]; ring
    rw [he] at h
    exact mul_le_mul_of_nonneg_left h (densityHalfGaussian_pos u).le
  have heval : (∫ u, densityHalfGaussian u * (C * (A + (Q : ℝ) ^ 2 * |u|) * E)) =
      C * E * (A * G0 + (Q : ℝ) ^ 2 * G1) := by
    have he : (fun u => densityHalfGaussian u * (C * (A + (Q : ℝ) ^ 2 * |u|) * E)) =
        (fun u => (C * E * A) * densityHalfGaussian u +
          (C * E * (Q : ℝ) ^ 2) * (densityHalfGaussian u * |u|)) := by
      funext u
      ring
    rw [he, integral_add (densityHalfGaussian_integrable.const_mul _)
      (densityHalfGaussian_first_moment.const_mul _), integral_const_mul, integral_const_mul]
    dsimp [G0, G1]
    ring
  change (∫ u, densityHalfGaussian u * H u) ≤ _
  apply hmean.trans
  rw [heval]
  have hQA : (Q : ℝ) ^ 2 ≤ A := by dsimp [A]; nlinarith [Nat.cast_nonneg (α := ℝ) N, sq_nonneg (Q : ℝ)]
  have hg := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQA hG1) (mul_nonneg hC.le hE)
  change _ ≤ C * (G0 + G1) * A * E
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityGaussianFubini.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable def densityCharacterPolynomial {q : ℕ} (S : Finset ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ S, a n * χ (n : ZMod q) * realAdditivePhase (-(Real.log n * t))

 theorem densityCharacterPolynomial_continuous {q : ℕ} (S : Finset ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) : Continuous (densityCharacterPolynomial S a χ) := by
  unfold densityCharacterPolynomial realAdditivePhase
  fun_prop

 theorem densityCharacterPolynomial_norm {q : ℕ} [NeZero q] (S : Finset ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    ‖densityCharacterPolynomial S a χ t‖ ≤ ∑ n ∈ S, ‖a n‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, norm_mul, norm_realAdditivePhase, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

 theorem density_gaussian_character_integrable {q : ℕ} [NeZero q] (S : Finset ℕ)
    (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (T : ℝ) :
    Integrable (fun z : ℝ × ℝ => densityHalfGaussian z.2 *
      ‖densityCharacterPolynomial S a χ (z.1 + z.2)‖ ^ 2)
      ((volume.restrict (Icc (-T) T)).prod volume) := by
  let μ := volume.restrict (Icc (-T) T)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hbase : Integrable (fun z : ℝ × ℝ => densityHalfGaussian z.2) (μ.prod volume) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ) (μ := μ)).mul_prod densityHalfGaussian_integrable
  have hc : Continuous (fun z : ℝ × ℝ => densityHalfGaussian z.2 *
      ‖densityCharacterPolynomial S a χ (z.1 + z.2)‖ ^ 2) := by
    exact (densityHalfGaussian_continuous.comp continuous_snd).mul
      (((densityCharacterPolynomial_continuous S a χ).comp (continuous_fst.add continuous_snd)).norm.pow 2)
  apply (hbase.const_mul ((∑ n ∈ S, ‖a n‖) ^ 2)).mono' hc.aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityHalfGaussian_pos z.2).le (sq_nonneg _))]
  have h := pow_le_pow_left₀ (norm_nonneg _) (densityCharacterPolynomial_norm S a χ (z.1 + z.2)) 2
  nlinarith [densityHalfGaussian_pos z.2]

 theorem density_gaussian_character_fubini {q : ℕ} [NeZero q] (S : Finset ℕ)
    (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (T : ℝ) :
    (∫ t in Icc (-T) T, ∫ u : ℝ, densityHalfGaussian u *
      ‖densityCharacterPolynomial S a χ (t + u)‖ ^ 2) =
      ∫ u : ℝ, densityHalfGaussian u * ∫ t in Icc (-T) T,
        ‖densityCharacterPolynomial S a χ (t + u)‖ ^ 2 := by
  rw [integral_integral_swap (density_gaussian_character_integrable S a χ T)]
  apply integral_congr_ae
  filter_upwards with u
  rw [integral_const_mul]

 theorem gaussian_hybrid_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : (q : ℕ) → Finset (DirichletCharacter ℂ q),
      (∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ F q, χ.IsPrimitive) →
      (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ∫ t in Icc (-T) T, ∫ u : ℝ, densityHalfGaussian u *
          ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ (t + u)‖ ^ 2) ≤
            C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := gaussian_hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT a F hF
  have hi (q : ℕ) (hq : q ∈ Finset.Icc 1 Q) (χ : DirichletCharacter ℂ q) :
      Integrable (fun u : ℝ => densityHalfGaussian u * ∫ t in Icc (-T) T,
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ (t + u)‖ ^ 2) := by
    let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
    have h := (density_gaussian_character_integrable (Finset.Icc 1 N) a χ T).integral_prod_right
    simpa only [integral_const_mul] using h
  calc
    _ = ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q,
        ∫ u : ℝ, densityHalfGaussian u * ∫ t in Icc (-T) T,
          ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ (t + u)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro q hq
      let : NeZero q := ⟨by have := (Finset.mem_Icc.mp hq).1; omega⟩
      apply Finset.sum_congr rfl
      intro χ _
      exact density_gaussian_character_fubini (Finset.Icc 1 N) a χ T
    _ = ∫ u : ℝ, densityHalfGaussian u *
        (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ F q, ∫ t in Icc (-T) T,
          ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ (t + u)‖ ^ 2) := by
      symm
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ (fun q hq => integrable_finsetSum _ (fun χ _ => hi q hq χ))]
      apply Finset.sum_congr rfl
      intro q hq
      exact integral_finsetSum _ (fun χ _ => hi q hq χ)
    _ ≤ _ := by simpa only [densityCharacterPolynomial] using hb N Q hQ T hT a F hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCharacterFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

noncomputable def densityCharacterFamily (F : Finset PrimitiveComplexCharacter) (q : ℕ) :
    Finset (DirichletCharacter ℂ q) :=
  ((F.filter fun χ => χ.modulus = q).attach).image fun χ =>
    χ.val.atModulus q (Finset.mem_filter.mp χ.property).2

 theorem densityCharacterFamily_injective (F : Finset PrimitiveComplexCharacter) (q : ℕ) :
    Function.Injective (fun χ : {χ // χ ∈ F.filter (fun χ => χ.modulus = q)} =>
      χ.val.atModulus q (Finset.mem_filter.mp χ.property).2) := by
  intro χ ψ he
  apply Subtype.ext
  have hχ := (Finset.mem_filter.mp χ.property).2
  have hψ := (Finset.mem_filter.mp ψ.property).2
  obtain ⟨⟨m, hm, c, hc, hn⟩, hmem⟩ := χ
  obtain ⟨⟨n, hp, d, hd, hd'⟩, hmem'⟩ := ψ
  dsimp at hχ hψ
  subst m
  subst n
  dsimp [PrimitiveComplexCharacter.atModulus] at he
  cases he
  rfl

 theorem densityCharacterFamily_primitive (F : Finset PrimitiveComplexCharacter) (q : ℕ)
    (χ : DirichletCharacter ℂ q) (hχ : χ ∈ densityCharacterFamily F q) : χ.IsPrimitive := by
  obtain ⟨ψ, _, rfl⟩ := Finset.mem_image.mp hχ
  have hψ := (Finset.mem_filter.mp ψ.property).2
  obtain ⟨⟨n, hp, d, hd, hn⟩, hmem⟩ := ψ
  dsimp at hψ
  subst n
  exact hd

 theorem densityCharacterFamily_sum (F : Finset PrimitiveComplexCharacter) (Q : ℕ)
    (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (f : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    (∑ χ ∈ F, f χ.modulus χ.character) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ densityCharacterFamily F q, f q χ := by
  have hm : ∀ χ ∈ F, χ.modulus ∈ Finset.Icc 1 Q := fun χ hχ =>
    Finset.mem_Icc.mpr ⟨χ.positive, hF χ hχ⟩
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro q _
  rw [densityCharacterFamily, Finset.sum_image]
  · rw [← Finset.sum_attach (F.filter fun χ => χ.modulus = q)]
    apply Finset.sum_congr rfl
    intro χ _
    have hχ := (Finset.mem_filter.mp χ.property).2
    obtain ⟨⟨n, hp, d, hd, hn⟩, hmem⟩ := χ
    dsimp at hχ
    subst n
    rfl
  · exact fun χ _ ψ _ he => densityCharacterFamily_injective F q he

 theorem gaussian_hybrid_primitive_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T, ∫ u : ℝ, densityHalfGaussian u *
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ.character (t + u)‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := gaussian_hybrid_mean
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT a F hF
  rw [densityCharacterFamily_sum F Q hF (fun q χ => ∫ t in Icc (-T) T,
    ∫ u : ℝ, densityHalfGaussian u *
      ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ (t + u)‖ ^ 2)]
  exact hb N Q hQ T hT a (densityCharacterFamily F)
    (fun q _ χ hχ => densityCharacterFamily_primitive F q χ hχ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityGaussianSubset.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem density_sum_truncate {A : Type*} [AddCommMonoid A]
    (S U : Finset ℕ) (hS : S ⊆ U) (f : ℕ → A) :
    (∑ n ∈ U, if n ∈ S then f n else 0) = ∑ n ∈ S, f n := by
  rw [← Finset.sum_subset hS (fun n _ hn => by simp [hn])]
  exact Finset.sum_congr rfl (fun n hn => by simp [hn])

 theorem gaussian_hybrid_primitive_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N → ∀ a : ℕ → ℂ,
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T, ∫ u : ℝ, densityHalfGaussian u *
        ‖densityCharacterPolynomial S a χ.character (t + u)‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ S, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := gaussian_hybrid_primitive_mean
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT S hS a F hF
  let b : ℕ → ℂ := fun n => if n ∈ S then a n else 0
  have hp (χ : PrimitiveComplexCharacter) (t : ℝ) :
      densityCharacterPolynomial (Finset.Icc 1 N) b χ.character t =
        densityCharacterPolynomial S a χ.character t := by
    unfold densityCharacterPolynomial
    convert density_sum_truncate S (Finset.Icc 1 N) hS
      (fun n => a n * χ.character (n : ZMod χ.modulus) * realAdditivePhase (-(Real.log n * t))) using 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ S <;> simp [b, hn]
  have he : (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) = ∑ n ∈ S, ‖a n‖ ^ 2 := by
    convert density_sum_truncate S (Finset.Icc 1 N) hS (fun n => ‖a n‖ ^ 2) using 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ S <;> simp [b, hn]
  simpa only [hp, he] using hb N Q hQ T hT b F hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareTerms.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

noncomputable def densitySquareCoefficient (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  χ.character (n : ZMod χ.modulus) * (n.divisors.card : ℂ)

 theorem densitySquareCoefficient_summable (χ : PrimitiveComplexCharacter) :
    LSeriesSummable (densitySquareCoefficient χ) (3 / 2 : ℂ) := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have h := (χ.character.LSeriesSummable_of_one_lt_re (s := (3 / 2 : ℂ)) (by norm_num)).convolution
    (χ.character.LSeriesSummable_of_one_lt_re (s := (3 / 2 : ℂ)) (by norm_num))
  rw [density_character_self_convolution] at h
  exact h

noncomputable def densitySquareSeriesTerm (χ : PrimitiveComplexCharacter) (s : ℂ)
    (n : ℕ) (u : ℝ) : ℂ :=
  densitySquareKernel χ s (1 + u * I) *
    LSeries.term (densitySquareCoefficient χ) (s + (1 + u * I)) n

 theorem densitySquareSeriesTerm_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (n : ℕ) (u : ℝ) :
    ‖densitySquareSeriesTerm χ s n u‖ ≤
      ((Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|s.im| + 2))) *
        ‖LSeries.term (densitySquareCoefficient χ) (3 / 2 : ℂ) n‖) *
          Real.exp (-(u ^ 2) / 2) := by
  have he : ‖LSeries.term (densitySquareCoefficient χ) (s + (1 + (u : ℂ) * I)) n‖ =
      ‖LSeries.term (densitySquareCoefficient χ) (3 / 2 : ℂ) n‖ := by
    simp only [LSeries.norm_term_eq]
    norm_num [hs]
  rw [densitySquareSeriesTerm, norm_mul, he]
  have h := mul_le_mul_of_nonneg_right (densitySquareKernel_line_bound χ s hs u)
    (norm_nonneg (LSeries.term (densitySquareCoefficient χ) (3 / 2 : ℂ) n))
  convert h using 1
  ring

 theorem densitySquareSeriesTerm_continuous (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (n : ℕ) : Continuous (densitySquareSeriesTerm χ s n) := by
  apply (densitySquareKernel_line_continuous χ s hs).mul
  by_cases hn : n = 0
  · subst n
    simp only [LSeries.term_zero]
    exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hp : Continuous (fun u : ℝ => (n : ℂ) ^ (s + (1 + u * I))) :=
      (differentiable_id.const_cpow (Or.inl hnC)).continuous.comp (by fun_prop)
    exact continuous_const.div hp (fun u => Complex.cpow_ne_zero_iff.mpr (Or.inl hnC))

 theorem densitySquareSeriesTerm_integrable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (n : ℕ) : Integrable (densitySquareSeriesTerm χ s n) := by
  have hg : Integrable (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    funext u
    congr 1
    ring
  apply (hg.const_mul ((Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|s.im| + 2))) *
        ‖LSeries.term (densitySquareCoefficient χ) (3 / 2 : ℂ) n‖)).mono'
    (densitySquareSeriesTerm_continuous χ s hs n).aestronglyMeasurable
  filter_upwards with u
  exact densitySquareSeriesTerm_bound χ s hs n u

end Ostmann

end OAI

end
