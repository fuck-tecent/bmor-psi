import Mathlib.Logic.Equiv.Fin.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AnchorMatchingCount
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FinitePriorComparison
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PrimeLogDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeProductParameterBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ComplexLowZeroBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.ThetaMainTerm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.PublishedProgressionInputs

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/IntegerProgressionPartition.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def integerProgressionPartition (Q K : ℕ) : Fin (K * Q) ≃ Σ _ : Fin Q, Fin K :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin K) (Fin Q)).trans
    (Equiv.sigmaEquivProd (Fin Q) (Fin K)).symm)

theorem integerProgressionPartition_value (Q K a : ℕ) (r : Fin Q) (j : Fin K) :
    a + ((integerProgressionPartition Q K).symm ⟨r, j⟩).val = (a + r.val) + Q * j.val := by
  change a + (r.val + Q * j.val) = _
  omega


theorem integerProgressionPartition_padding (N Q : ℕ) (hQ : 0 < Q) :
    N < (N / Q + 1) * Q ∧ (N / Q + 1) * Q ≤ N + Q := by
  have hmod := Nat.mod_lt N hQ
  have he : N / Q * Q + N % Q = N := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N Q
  rw [Nat.add_mul, one_mul]
  omega


theorem integerProgressionPartition_sum {M : Type*} [AddCommMonoid M]
    (Q K : ℕ) (f : Fin (K * Q) → M) :
    (∑ x, f x) = ∑ r : Fin Q, ∑ j : Fin K,
      f ((integerProgressionPartition Q K).symm ⟨r, j⟩) := by
  rw [← (integerProgressionPartition Q K).symm.sum_comp f, Fintype.sum_sigma]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PageFactors.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def pageMultiplier {A : Type*} (χ : A → ℝ) (β t : ℝ) (a : A) : ℝ :=
  1 - χ a * Real.exp ((β - 1) * t)

theorem pageMultiplier_bounds {A : Type*} (χ : A → ℝ) (β t : ℝ)
    (hχ : ∀ a, |χ a| ≤ 1) (hβ : β ≤ 1) (ht : 0 ≤ t) (a : A) :
    0 ≤ pageMultiplier χ β t a ∧ pageMultiplier χ β t a ≤ 2 := by
  have he0 := (Real.exp_pos ((β - 1) * t)).le
  have he1 : Real.exp ((β - 1) * t) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have hχa := abs_le.mp (hχ a)
  have hprod := mul_le_mul_of_nonneg_right hχa.2 he0
  have hprod' := mul_le_mul_of_nonneg_right hχa.1 he0
  dsimp [pageMultiplier]
  constructor <;> nlinarith

theorem pageMultiplier_zero {A : Type*} (β t : ℝ) (a : A) :
    pageMultiplier (fun _ : A => 0) β t a = 1 := by simp [pageMultiplier]


theorem page_prior_mass_le_two {A : Type*} [Fintype A]
    (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a ≤ 1)
    (χ : A → ℝ) (β t : ℝ) (hχ : ∀ a, |χ a| ≤ 1) (hβ : β ≤ 1) (ht : 0 ≤ t) :
    (∀ a, 0 ≤ μ a * pageMultiplier χ β t a) ∧
      (∑ a, μ a * pageMultiplier χ β t a) ≤ 2 := by
  constructor
  · intro a
    exact mul_nonneg (hμ a) (pageMultiplier_bounds χ β t hχ hβ ht a).1
  · calc
      _ ≤ ∑ a, μ a * 2 := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (pageMultiplier_bounds χ β t hχ hβ ht a).2 (hμ a)
      _ = (∑ a, μ a) * 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 := by linarith


theorem uniform_equiv_product_average {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (f : B → ℂ) (g : C → ℂ) :
    (Fintype.card A : ℂ)⁻¹ * (∑ a, f (e a).1 * g (e a).2) =
      ((Fintype.card B : ℂ)⁻¹ * ∑ b, f b) *
        ((Fintype.card C : ℂ)⁻¹ * ∑ c, g c) := by
  rw [e.sum_comp (fun z => f z.1 * g z.2), Fintype.card_congr e,
    Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring


theorem retained_page_average {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C]
    (e : A ≃ B × C) (χ : B → ℝ) (β t : ℝ) (f : B → ℂ) (g : C → ℂ) :
    (Fintype.card A : ℂ)⁻¹ *
        (∑ a, (pageMultiplier χ β t (e a).1 : ℂ) * f (e a).1 * g (e a).2) =
      ((Fintype.card B : ℂ)⁻¹ * ∑ b, (pageMultiplier χ β t b : ℂ) * f b) *
        ((Fintype.card C : ℂ)⁻¹ * ∑ c, g c) :=
  uniform_equiv_product_average e (fun b => (pageMultiplier χ β t b : ℂ) * f b) g


noncomputable def crtSplitUnitEquiv (q r : ℕ) (h : q.Coprime r) :
    (ZMod (q * r))ˣ ≃ (ZMod q)ˣ × (ZMod r)ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans
    MulEquiv.prodUnits).toEquiv

theorem crt_retained_page_average (q r : ℕ) [NeZero q] [NeZero r]
    [NeZero (q * r)] (h : q.Coprime r)
    (χ : (ZMod q)ˣ → ℝ) (β t : ℝ) (f : (ZMod q)ˣ → ℂ) (g : (ZMod r)ˣ → ℂ) :
    (Fintype.card (ZMod (q * r))ˣ : ℂ)⁻¹ *
      (∑ a, (pageMultiplier χ β t (crtSplitUnitEquiv q r h a).1 : ℂ) *
        f (crtSplitUnitEquiv q r h a).1 * g (crtSplitUnitEquiv q r h a).2) =
      ((Fintype.card (ZMod q)ˣ : ℂ)⁻¹ * ∑ b, (pageMultiplier χ β t b : ℂ) * f b) *
        ((Fintype.card (ZMod r)ˣ : ℂ)⁻¹ * ∑ c, g c) :=
  retained_page_average (crtSplitUnitEquiv q r h) χ β t f g

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimeLogDensityBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

theorem continuousOn_primeLogDensity (φ χ β : ℝ) {s t : ℝ} (hs : 0 < s) :
    ContinuousOn (primeLogDensity φ χ β) (Set.Icc s t) := by
  intro y hy
  have hy0 : y ≠ 0 := ne_of_gt (hs.trans_le hy.1)
  have hn : ContinuousAt (fun y : ℝ =>
      (1 - χ * Real.exp ((β - 1) * y)) / y) y :=
    (continuousAt_const.sub ((Real.continuous_exp.continuousAt.comp
      (continuousAt_const.mul continuousAt_id)).const_mul χ)).div continuousAt_id hy0
  apply ((hn.div_const φ).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [] with x
  dsimp [primeLogDensity]
  ring

theorem primeLogDensity_bounds (φ χ β : ℝ) (hφ : 0 ≤ φ)
    (hχ : |χ| ≤ 1) (hβ : β ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ primeLogDensity φ χ β t ∧ primeLogDensity φ χ β t ≤ 2 / (φ * t) := by
  have h := pageMultiplier_bounds (fun _ : Unit => χ) β t (fun _ => hχ) hβ ht ()
  dsimp [pageMultiplier] at h
  exact ⟨div_nonneg h.1 (mul_nonneg hφ ht),
    div_le_div_of_nonneg_right h.2 (mul_nonneg hφ ht)⟩


theorem primeLogDensity_correction_le (φ χ β d : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hd : 0 ≤ d) (hβ : β ≤ 1 - d)
    {s y : ℝ} (hs : 1 ≤ s) (hsy : s ≤ y) :
    |primeLogDensity φ χ β y - primeLogDensity φ 0 1 y| ≤
      Real.exp (-d * s) := by
  have hy : (1 : ℝ) ≤ y := hs.trans hsy
  have hden : (1 : ℝ) ≤ φ * y := by nlinarith
  have hden0 : 0 < φ * y := lt_of_lt_of_le zero_lt_one hden
  have hid : primeLogDensity φ χ β y - primeLogDensity φ 0 1 y =
      -(χ * Real.exp ((β - 1) * y)) / (φ * y) := by
    dsimp [primeLogDensity]
    ring
  rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hden0]
  have hexp : Real.exp ((β - 1) * y) ≤ Real.exp (-d * s) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc
    _ ≤ Real.exp ((β - 1) * y) / (φ * y) :=
      div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_right hχ (Real.exp_pos _).le) hden0.le
    _ ≤ Real.exp (-d * s) / (φ * y) := div_le_div_of_nonneg_right hexp hden0.le
    _ ≤ Real.exp (-d * s) := (div_le_self (Real.exp_pos _).le hden)

theorem primeLogDensity_integral_correction_le (φ χ β d : ℝ) (hφ : 1 ≤ φ)
    (hχ : |χ| ≤ 1) (hd : 0 ≤ d) (hβ : β ≤ 1 - d)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1) :
    |(∫ y in Set.Ioc s t, primeLogDensity φ χ β y) -
      (∫ y in Set.Ioc s t, primeLogDensity φ 0 1 y)| ≤ Real.exp (-d * s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hI (χ β : ℝ) : IntegrableOn (primeLogDensity φ χ β) (Set.Ioc s t) :=
    (continuousOn_primeLogDensity φ χ β hs0).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  rw [← integral_sub (hI χ β) (hI 0 1)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := Real.exp (-d * s))
    (f := fun y => primeLogDensity φ χ β y - primeLogDensity φ 0 1 y)
    (fun y hy => by
      rw [Real.norm_eq_abs]
      exact primeLogDensity_correction_le φ χ β d hφ hχ hd hβ hs
        (((Set.uIoc_of_le hst) ▸ hy).1.le))
  rw [intervalIntegral.integral_of_le hst, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hst)] at hi
  exact hi.trans (by nlinarith [Real.exp_pos (-d * s)])

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/UniformPrimeProgressions.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

theorem PublishedProgressionInput.uniform_log_interval (P : PublishedProgressionInput)
    {q Q a : ℕ} (hQ : 2 ≤ Q) (hq : 1 ≤ q) (hqQ : q ≤ Q) (ha : a.Coprime q)
    {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (hshort : t ≤ s + 1) :
    |reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) -
      ∫ y in Set.Ioc s t, primeLogDensity (Nat.totient q)
        (pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
        (pageBeta (pageAtModulus q (selectedPageZero P Q))) y| ≤
      18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt s) +
        Real.exp (-P.kappa * s / Real.log (4 * (Q : ℝ))) := by
  have hlocal := P.local_log_interval q a hq ha hs hst hshort
  rcases localZero_selected_alternative P hQ hq hqQ with heq | ⟨e, he, hfar, hn⟩
  · rw [heq] at hlocal
    exact hlocal.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hφ : (1 : ℝ) ≤ Nat.totient q := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < q)
    have hlog : 0 < Real.log (4 * (Q : ℝ)) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
      linarith
    have hcorr := primeLogDensity_integral_correction_le (Nat.totient q)
      (pageCoefficient (some e) a) e.beta (P.kappa / Real.log (4 * (Q : ℝ)))
      hφ (pageCoefficient_abs_le_one _ _) (div_nonneg P.kappa_pos.le hlog.le)
      hfar.le hs hst hshort
    rw [he] at hlocal
    rw [hn]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (reciprocalPrimeInterval q a (Real.exp s) (Real.exp t))
      (∫ y in Set.Ioc s t, primeLogDensity (Nat.totient q)
        (pageCoefficient (some e) a) e.beta y)
      (∫ y in Set.Ioc s t, primeLogDensity (Nat.totient q) 0 1 y)
    simp only [Real.norm_eq_abs] at htri
    have hbound := htri.trans (add_le_add hlocal hcorr)
    have hexp : Real.exp (-(P.kappa / Real.log (4 * (Q : ℝ))) * s) =
        Real.exp (-P.kappa * s / Real.log (4 * (Q : ℝ))) := by
      congr 1
      ring
    rw [hexp] at hbound
    exact hbound

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ProgressionErrorRates.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem constant_mul_double_exp_le (K c b d : ℝ) (hK : 0 ≤ K)
    (hc : 0 < c) (hb : 0 < b) (hdb : d < b) :
    ∀ᶠ L : ℝ in atTop, K * Real.exp (-c * Real.exp (b * L)) ≤
      Real.exp (-Real.exp (d * L)) := by
  filter_upwards [arithmetic_error_absorption 0 b d K c 0 hb hb hdb hc,
    eventually_ge_atTop (0 : ℝ)] with L hL hL0
  apply le_trans _ hL
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hKe : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  apply hKe.trans
  apply Real.exp_le_exp.mpr
  simp only [pow_zero, mul_one, zero_mul, Real.exp_zero]
  nlinarith

theorem sqrt_ge_log_scale {a L s : ℝ} (hs : Real.exp (a * L) ≤ s) :
    Real.exp ((a / 2) * L) ≤ Real.sqrt s := by
  have h := Real.sqrt_le_sqrt hs
  rw [← Real.exp_half] at h
  exact (congrArg Real.exp (by ring : (a / 2) * L = a * L / 2)).trans_le h

theorem page_gap_ge_log_scale (κ a μ L H s : ℝ) (hκ : 0 ≤ κ)
    (hH0 : 0 < H) (hH : H ≤ 2 * Real.exp (μ * L)) (hs : Real.exp (a * L) ≤ s) :
    (κ / 2) * Real.exp ((a - μ) * L) ≤ κ * s / H := by
  apply (le_div_iff₀ hH0).mpr
  calc
    _ ≤ ((κ / 2) * Real.exp ((a - μ) * L)) * (2 * Real.exp (μ * L)) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    _ = κ * Real.exp (a * L) := by
      have he : Real.exp ((a - μ) * L) * Real.exp (μ * L) = Real.exp (a * L) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        _ = κ * (Real.exp ((a - μ) * L) * Real.exp (μ * L)) := by ring
        _ = _ := by rw [he]
    _ ≤ κ * s := mul_le_mul_of_nonneg_left hs hκ


theorem PublishedProgressionInput.log_interval_rate (P : PublishedProgressionInput)
    (a₀ μ δ : ℝ) (ha : 0 < a₀) (hδa : δ < a₀ / 2) (hδμ : δ < a₀ - μ)
    (haμ : 0 < a₀ - μ) :
    ∀ᶠ L : ℝ in atTop, ∀ (q Q a : ℕ), 2 ≤ Q → 1 ≤ q → q ≤ Q → a.Coprime q →
      Real.log (4 * (Q : ℝ)) ≤ 2 * Real.exp (μ * L) →
      ∀ s t : ℝ, 1 ≤ s → Real.exp (a₀ * L) ≤ s → s ≤ t → t ≤ s + 1 →
      |reciprocalPrimeInterval q a (Real.exp s) (Real.exp t) -
        ∫ y in Set.Ioc s t, primeLogDensity (Nat.totient q)
          (pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
          (pageBeta (pageAtModulus q (selectedPageZero P Q))) y| ≤
        2 * Real.exp (-Real.exp (δ * L)) := by
  filter_upwards [constant_mul_double_exp_le (18 * P.errorConstant) P.decay (a₀ / 2) δ
      (mul_nonneg (by norm_num) P.errorConstant_nonneg) P.decay_pos (by positivity) hδa,
    constant_mul_double_exp_le 1 (P.kappa / 2) (a₀ - μ) δ (by norm_num)
      (div_pos P.kappa_pos (by norm_num)) haμ hδμ] with L htheta hpage
  intro q Q a hQ hq hqQ ha hH s t hs hscale hst hshort
  have hlog : 0 < Real.log (4 * (Q : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have ht' : 18 * P.errorConstant * Real.exp (-P.decay * Real.sqrt s) ≤
      Real.exp (-Real.exp (δ * L)) := by
    apply le_trans _ htheta
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) P.errorConstant_nonneg)
    apply Real.exp_le_exp.mpr
    nlinarith [sqrt_ge_log_scale hscale, P.decay_pos]
  have hp' : Real.exp (-P.kappa * s / Real.log (4 * (Q : ℝ))) ≤
      Real.exp (-Real.exp (δ * L)) := by
    apply le_trans _ (by simpa only [one_mul] using hpage)
    apply Real.exp_le_exp.mpr
    have hg := page_gap_ge_log_scale P.kappa a₀ μ L (Real.log (4 * (Q : ℝ))) s
      P.kappa_pos.le hlog hH hscale
    simpa only [neg_mul, neg_div] using neg_le_neg hg
  exact (P.uniform_log_interval hQ hq hqQ ha hs hst hshort).trans (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDefectSelection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem reciprocal_gap_forces_thirds (a b p : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hsum : a + b = p) (hgap : p * (1 / a + 1 / b - 4 / p) ≤ 1 / 4) :
    p / 3 ≤ a ∧ a ≤ 2 * p / 3 := by
  have hp : 0 < p := by linarith
  have hab : 0 < a * b := mul_pos ha hb
  have hid : p * (1 / a + 1 / b - 4 / p) = (a - b) ^ 2 / (a * b) := by
    field_simp
    rw [← hsum]
    ring
  have hsq : (a - b) ^ 2 ≤ (1 / 4 : ℝ) * (a * b) := by
    apply (div_le_iff₀ hab).mp
    rwa [← hid]
  constructor
  · by_contra! h
    have hba : 0 ≤ b - 2 * a := by linarith
    have hab' : 0 ≤ 2 * b - a := by linarith
    nlinarith [mul_nonneg hba hab']
  · by_contra! h
    have hab' : 0 ≤ a - 2 * b := by linarith
    have hba : 0 ≤ 2 * a - b := by linarith
    nlinarith [mul_nonneg hab' hba]

theorem small_defect_balances_supports (p : ℕ) (S T : Finset ℕ) (μ ν : ℕ → ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : S.card + T.card = p)
    (hsmall : (p : ℝ) * collisionDefect p S T μ ν ≤ 1 / 4) :
    (p : ℝ) / 3 ≤ S.card ∧ (S.card : ℝ) ≤ 2 * p / 3 := by
  apply reciprocal_gap_forces_thirds (S.card : ℝ) T.card p
    (by exact_mod_cast hS.card_pos) (by exact_mod_cast hT.card_pos) (by exact_mod_cast hcard)
  have henergy : 0 ≤ (∑ r ∈ S, (μ r - 1 / (S.card : ℝ)) ^ 2) +
      ∑ r ∈ T, (ν r - 1 / (T.card : ℝ)) ^ 2 := by positivity
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) henergy
  unfold collisionDefect at hsmall
  nlinarith only [hsmall, hm]

theorem small_defect_controls_test_errors (p : ℕ) (S T : Finset ℕ) (μ ν f g : ℕ → ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : S.card + T.card ≤ p)
    (hf : ∀ r ∈ S, |f r| ≤ 1) (hg : ∀ r ∈ T, |g r| ≤ 1)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : (p : ℝ) * collisionDefect p S T μ ν ≤ δ ^ 2 / 64) :
    |residueTestError S μ f| ≤ δ / 8 ∧ |residueTestError T ν g| ≤ δ / 8 := by
  have hh := (collisionDefect_controls_tests p S T μ ν f g hS hT hcard hf hg).trans hsmall
  have hs := sq_nonneg (residueTestError S μ f)
  have ht := sq_nonneg (residueTestError T ν g)
  constructor
  · rw [abs_le]
    constructor <;> nlinarith
  · rw [abs_le]
    constructor <;> nlinarith

theorem weighted_cost_exception_bound (P : Finset ℕ) (w cost : ℕ → ℝ) (δ : ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hcost : ∀ p ∈ P, 0 ≤ cost p) :
    δ * (∑ p ∈ P.filter (fun p => δ < cost p), w p) ≤ ∑ p ∈ P, w p * cost p := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p ∈ P.filter (fun p => δ < cost p), w p * cost p := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := Finset.mem_filter.mp hp
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hp'.2.le (hw p hp'.1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun p hp _ => mul_nonneg (hw p hp) (hcost p hp))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/OneZeroBoundaryCut.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem exists_two_point_cut (δ β : ℝ) (hδ : 0 < δ) :
    ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧ δ / 2 ≤ |a - β| := by
  by_cases hβ : β ≤ 1 - 3 * δ / 2
  · refine ⟨1 - δ, by linarith, le_rfl, ?_⟩
    exact (show δ / 2 ≤ 1 - δ - β by linarith).trans (le_abs_self _)
  · refine ⟨1 - 2 * δ, le_rfl, by linarith, ?_⟩
    exact (show δ / 2 ≤ -(1 - 2 * δ - β) by linarith).trans (neg_le_abs _)

theorem one_zero_boundary_cut (Z : ℕ → ℂ) (δ T : ℝ)
    (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hT : 2 ≤ T)
    (hreal : ∀ i, |(Z i).im| ≤ T + 2 → 1 - 4 * δ ≤ (Z i).re → (Z i).im = 0)
    (hunique : ∀ i j, |(Z i).im| ≤ T + 2 → |(Z j).im| ≤ T + 2 →
      1 - 4 * δ ≤ (Z i).re → 1 - 4 * δ ≤ (Z j).re → i = j) :
    ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧
      ∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨ (a ≤ s.re ∧ s.re ≤ 2 ∧ |s.im| = T)) →
      ∀ i : ℕ, δ / 2 ≤ ‖s - Z i‖ := by
  classical
  have hcut : ∃ a : ℝ, 1 - 2 * δ ≤ a ∧ a ≤ 1 - δ ∧
      ∀ i, |(Z i).im| ≤ T + 2 → 1 - 4 * δ ≤ (Z i).re → δ / 2 ≤ |a - (Z i).re| := by
    by_cases hex : ∃ i, |(Z i).im| ≤ T + 2 ∧ 1 - 4 * δ ≤ (Z i).re
    · obtain ⟨i, hi, hni⟩ := hex
      obtain ⟨a, ha, ha', hagap⟩ := exists_two_point_cut δ (Z i).re hδ
      refine ⟨a, ha, ha', ?_⟩
      intro j hj hnj
      have he := hunique j i hj hi hnj hni
      simpa only [he] using hagap
    · refine ⟨1 - δ, by linarith, le_rfl, ?_⟩
      intro i hi hni
      exact (hex ⟨i, hi, hni⟩).elim
  obtain ⟨a, ha, ha', hasep⟩ := hcut
  refine ⟨a, ha, ha', ?_⟩
  intro s hs i
  have hsa : a ≤ s.re := by rcases hs with h | h <;> linarith [h.1]
  have hst : |s.im| ≤ T := by
    rcases hs with h | h
    · exact h.2
    · exact h.2.2.le
  by_cases hi : |(Z i).im| ≤ T + 2
  · by_cases hni : 1 - 4 * δ ≤ (Z i).re
    · rcases hs with hs | hs
      · have hg := hasep i hi hni
        have hn := Complex.abs_re_le_norm (s - Z i)
        simp only [Complex.sub_re, hs.1] at hn
        exact hg.trans hn
      · have him := hreal i hi hni
        have hn := Complex.abs_im_le_norm (s - Z i)
        rw [Complex.sub_im, him, sub_zero, hs.2.2] at hn
        linarith
    · have hn := Complex.re_le_norm (s - Z i)
      simp only [Complex.sub_re] at hn
      linarith
  · have htall := abs_add_le (s.im - (Z i).im) (-s.im)
    rw [show s.im - (Z i).im + -s.im = -(Z i).im by ring, abs_neg, abs_neg] at htall
    have hn := Complex.abs_im_le_norm (s - Z i)
    simp only [Complex.sub_im] at hn
    linarith [lt_of_not_ge hi]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RetainedLowZeroEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem retained_low_zero_estimate (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ Q : ℕ, 101 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ F : Finset PrimitiveComplexCharacter,
        (∀ χ ∈ F, χ.modulus ≤ Q) →
        (∀ χ ∈ F, some χ ≠ exception) →
        ∀ M : ℝ, 12 * Real.log ((Q : ℝ) ^ 2 * T) ≤ M →
        (∑ χ ∈ F, ∑ i ∈ ((Z χ).heightIndices T).filter
          (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
            Real.exp (-M * (1 - ((Z χ).zeros i).re))) ≤
          2 * (C * (Real.log ((Q : ℝ) * T)) ^ 13) ^ 2 *
            Real.exp (-(M * (c / Real.log (2 * (Q : ℝ) * T))) / 2) := by
  obtain ⟨C, hC, hD⟩ := hD
  obtain ⟨c, hc, hR⟩ := hR
  refine ⟨C, c, hC, hc, ?_⟩
  intro Q hQ T hT
  obtain ⟨exception, hexc⟩ := hR Q hQ T hT
  refine ⟨exception, ?_⟩
  intro F hF hFE M hM
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hbase : 1 ≤ (Q : ℝ) ^ 2 * T := by nlinarith
  have hlog : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  have hden : 0 < Real.log (2 * (Q : ℝ) * T) := Real.log_pos (by nlinarith)
  apply low_zero_laplace_bound Z F T
    (3 * Real.log ((Q : ℝ) ^ 2 * T))
    (C * (Real.log ((Q : ℝ) * T)) ^ 13) M
    (c / Real.log (2 * (Q : ℝ) * T))
  · exact mul_nonneg (by norm_num) (Real.log_nonneg hbase)
  · exact mul_nonneg hC.le (pow_nonneg hlog _)
  · linarith
  · exact (div_pos hc hden).le
  · intro χ hχ i hi
    exact hexc χ (hF χ hχ) (hFE χ hχ) i
      (((Z χ).mem_heightIndices T i).mp hi)
  · intro y hy hy'
    exact complex_zero_density_exponential Z hC.le hD Q (by omega) T y hT hy hy' F hF

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LowZeroDecayRate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter

theorem eventual_low_zero_error (C c a D : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℝ, 0 ≤ q → q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      2 * (C * (6 * q) ^ 13) ^ 2 *
        Real.exp (-(Real.exp L * (c / (Real.log 2 + 6 * q))) / 2) ≤
          Real.exp (-D * L) := by
  let b := 2 + 6 * a
  let E := max (D + 25) 1
  have hb : 0 < b := by dsimp [b]; linarith
  have hE : 0 < E := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_right _ _)
  have hpoly := ((isLittleO_pow_exp_pos_mul_atTop 26
    (show (0 : ℝ) < 8 / 5 by norm_num)).const_mul_left (2 * C ^ 2 * (6 * a) ^ 26)).bound
    (show (0 : ℝ) < 1 by norm_num)
  have hfast := ((isLittleO_pow_exp_pos_mul_atTop 2
    (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_left (2 * b * E)).bound hc
  filter_upwards [hpoly, hfast, eventually_ge_atTop (1 : ℝ)] with L hpoly hfast hL
  intro q hq hqa
  have hLp : 0 < L := by linarith
  have hpoly' : 2 * C ^ 2 * (6 * a) ^ 26 * L ^ 26 ≤ Real.exp ((8 / 5 : ℝ) * L) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ (2 * C ^ 2 * (6 * a) ^ 26) * L ^ 26),
      abs_of_pos (Real.exp_pos _), one_mul] using hpoly
  have hfast' : 2 * b * E * L ^ 2 ≤ c * Real.exp ((1 / 10 : ℝ) * L) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * b * E * L ^ 2),
      abs_of_pos (Real.exp_pos _)] using hfast
  have hden0 : 0 < Real.log 2 + 6 * q := by
    have hh : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    linarith
  have hden : Real.log 2 + 6 * q ≤ b * L * Real.exp ((9 / 10 : ℝ) * L) := by
    have he : 1 ≤ Real.exp ((9 / 10 : ℝ) * L) := Real.one_le_exp (by positivity)
    have hprod : 1 ≤ L * Real.exp ((9 / 10 : ℝ) * L) :=
      hL.trans (le_mul_of_one_le_right hLp.le he)
    have hl : Real.log (2 : ℝ) ≤ 2 := Real.log_le_self (by norm_num)
    dsimp [b]
    nlinarith
  have hexp : Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((9 / 10 : ℝ) * L) =
      Real.exp L := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hgap : E * L ≤ (Real.exp L * (c / (Real.log 2 + 6 * q))) / 2 := by
    have hm := mul_le_mul_of_nonneg_right hfast' (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    rw [mul_assoc c, hexp] at hm
    have hd := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2 * E * L)
    have hf : (E * L) * (2 * (Real.log 2 + 6 * q)) ≤ Real.exp L * c := by
      nlinarith [hm, hd]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hden0).mpr
    convert hf using 1
    ring
  have hcoefficient : 2 * (C * (6 * q) ^ 13) ^ 2 ≤ Real.exp (25 * L) := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 6 * q)
      (show 6 * q ≤ 6 * (a * L * Real.exp ((9 / 10 : ℝ) * L)) by linarith [hqa]) 26
    have hm := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * C ^ 2)
    have hpowexp : Real.exp ((9 / 10 : ℝ) * L) ^ 26 =
        Real.exp ((117 / 5 : ℝ) * L) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hbnd : 2 * (C * (6 * q) ^ 13) ^ 2 ≤
        (2 * C ^ 2 * (6 * a) ^ 26 * L ^ 26) * Real.exp ((117 / 5 : ℝ) * L) := by
      convert hm using 1 <;> simp only [mul_pow, hpowexp] <;> ring
    calc
      _ ≤ _ := hbnd
      _ ≤ Real.exp ((8 / 5 : ℝ) * L) * Real.exp ((117 / 5 : ℝ) * L) :=
        mul_le_mul_of_nonneg_right hpoly' (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ ≤ Real.exp (25 * L) * Real.exp (-E * L) := mul_le_mul hcoefficient
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp ((25 - E) * L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_right (le_max_left (D + 25) 1) hLp.le
      dsimp [E]
      linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RetainedLowZeroDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

theorem retained_low_zero_decay (Z : ∀ χ, ComplexZeroEnumeration χ)
    (hD : PublishedComplexZeroDensity Z) (hR : PublishedComplexZeroRegion Z)
    (a D : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, ∀ Q : ℕ, 101 ≤ Q →
      Real.log Q ≤ a * L * Real.exp ((9 / 10 : ℝ) * L) →
      ∃ exception : Option PrimitiveComplexCharacter,
      ∀ F : Finset PrimitiveComplexCharacter,
        (∀ χ ∈ F, χ.modulus ≤ Q) → (∀ χ ∈ F, some χ ≠ exception) →
        (∑ χ ∈ F, ∑ i ∈ ((Z χ).heightIndices ((Q : ℝ) ^ 5)).filter
          (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
            Real.exp (-Real.exp L * (1 - ((Z χ).zeros i).re))) ≤ Real.exp (-D * L) := by
  obtain ⟨C, c, _, hc, hzero⟩ := retained_low_zero_estimate Z hD hR
  have hsmall := ((isLittleO_pow_exp_pos_mul_atTop 1
    (show (0 : ℝ) < 1 / 10 by norm_num)).const_mul_left (84 * a)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventual_low_zero_error C c a D hc ha, hsmall,
    eventually_ge_atTop (1 : ℝ)] with L herr hsmall hL
  intro Q hQ hQL
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hQp : (0 : ℝ) < Q := by linarith
  have hT : (2 : ℝ) ≤ (Q : ℝ) ^ 5 := by
    calc
      2 ≤ (Q : ℝ) := by exact_mod_cast (show 2 ≤ Q by omega)
      _ ≤ (Q : ℝ) * (Q : ℝ) ^ 4 :=
        le_mul_of_one_le_right hQp.le (one_le_pow₀ hQr)
      _ = _ := by ring
  have hlogQT : Real.log ((Q : ℝ) * (Q : ℝ) ^ 5) = 6 * Real.log Q := by
    rw [Real.log_mul hQp.ne' (pow_ne_zero _ hQp.ne'), Real.log_pow]
    ring
  have hlogQ2T : Real.log ((Q : ℝ) ^ 2 * (Q : ℝ) ^ 5) = 7 * Real.log Q := by
    rw [Real.log_mul (pow_ne_zero _ hQp.ne') (pow_ne_zero _ hQp.ne'), Real.log_pow,
      Real.log_pow]
    ring
  have hlog2QT : Real.log (2 * (Q : ℝ) * (Q : ℝ) ^ 5) =
      Real.log 2 + 6 * Real.log Q := by
    rw [Real.log_mul (mul_ne_zero (by norm_num) hQp.ne') (pow_ne_zero _ hQp.ne'),
      Real.log_mul (by norm_num) hQp.ne', Real.log_pow]
    ring
  have hg : 84 * a * L ≤ Real.exp ((1 / 10 : ℝ) * L) := by
    simpa only [pow_one, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 84 * a * L),
      abs_of_pos (Real.exp_pos _), one_mul] using hsmall
  have hM : 12 * Real.log ((Q : ℝ) ^ 2 * (Q : ℝ) ^ 5) ≤ Real.exp L := by
    rw [hlogQ2T]
    have hm := mul_le_mul_of_nonneg_right hg (Real.exp_nonneg ((9 / 10 : ℝ) * L))
    have he : Real.exp ((1 / 10 : ℝ) * L) * Real.exp ((9 / 10 : ℝ) * L) =
        Real.exp L := by rw [← Real.exp_add]; congr 1; ring
    rw [he] at hm
    linarith
  obtain ⟨exception, he⟩ := hzero Q hQ ((Q : ℝ) ^ 5) hT
  refine ⟨exception, ?_⟩
  intro F hF hFE
  have hh := he F hF hFE (Real.exp L) hM
  rw [hlogQT, hlog2QT] at hh
  exact hh.trans (herr (Real.log Q) (Real.log_nonneg hQr) hQL)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/LogDerivativeContourDisk.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Metric Set
open scoped Topology

theorem logDeriv_norm_le_contour_disk (g : ℂ → ℂ) (A : ℝ) (hA : 0 < A)
    (hg : AnalyticOnNhd ℂ g (ball 0 (21 / 8)))
    (hne : ∀ z ∈ ball 0 (21 / 8), g z ≠ 0)
    (hlog : ∀ z ∈ ball 0 (21 / 8), Real.log ‖g z‖ - Real.log ‖g 0‖ ≤ A)
    (w : ℂ) (hw : ‖w‖ ≤ 5 / 2) : ‖logDeriv g w‖ ≤ 1312 * A := by
  obtain ⟨F, hF0, hF, heF⟩ := exists_normalized_log_on_ball g (21 / 8)
    (by norm_num) hg hne
  have hd : DifferentiableOn ℂ F (ball 0 (21 / 8)) := fun z hz =>
    (hF z hz).differentiableAt.differentiableWithinAt
  have hreal : MapsTo F (ball 0 (21 / 8)) {z : ℂ | z.re ≤ A} := by
    intro z hz
    change (F z).re ≤ A
    rw [normalized_log_re g F z (hne 0 (mem_ball_self (by norm_num))) (heF z hz)]
    exact hlog z hz
  have hv (v : ℂ) (hv : v ∈ closedBall w (1 / 16)) : ‖v‖ ≤ 41 / 16 := by
    have hh := norm_le_norm_sub_add v w
    have hdist : ‖v - w‖ ≤ 1 / 16 := by simpa only [mem_closedBall, dist_eq_norm] using hv
    linarith
  have hvball (v : ℂ) (h : v ∈ closedBall w (1 / 16)) : v ∈ ball 0 (21 / 8) := by
    rw [mem_ball, dist_zero_right]
    linarith [hv v h]
  have hdc : DiffContOnCl ℂ F (ball w (1 / 16)) := by
    apply DiffContOnCl.mk_ball
    · intro v hv'
      exact (hF v (hvball v (ball_subset_closedBall hv'))).differentiableAt.differentiableWithinAt
    · exact fun v hv' => (hF v (hvball v hv')).continuousAt.continuousWithinAt
  have hbound : ∀ v ∈ sphere w (1 / 16), ‖F v‖ ≤ 82 * A := by
    intro v hv'
    have hvC := sphere_subset_closedBall hv'
    have hnv := hv v hvC
    have hden : 0 < 21 / 8 - ‖v‖ := by linarith
    have hh := Complex.borelCaratheodory_zero hA hd hreal (by norm_num)
      (hvball v hvC) hF0
    apply hh.trans
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0 : ℝ) < 1 / 16) hdc hbound
  have hwball : w ∈ ball 0 (21 / 8) := by rw [mem_ball, dist_zero_right]; linarith
  rw [(hF w hwball).deriv] at hh
  convert hh using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszUnsmoothing.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def finiteRieszSum (S : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ S, w n * max (x - n) 0

theorem positivePart_step_lower (x y h : ℝ) (hh : 0 ≤ h) :
    (if y ≤ x then h else 0) ≤ max (x + h - y) 0 - max (x - y) 0 := by
  split_ifs with hy
  · rw [max_eq_left (by linarith : 0 ≤ x + h - y), max_eq_left (sub_nonneg.mpr hy)]
    linarith
  · have hm : max (x - y) 0 ≤ max (x + h - y) 0 := max_le_max_right 0 (by linarith)
    linarith

theorem positivePart_step_upper (x y h : ℝ) (hh : 0 ≤ h) :
    max (x + h - y) 0 - max (x - y) 0 ≤ (if y ≤ x + h then h else 0) := by
  split_ifs with hy
  · by_cases hxy : y ≤ x
    · rw [max_eq_left (by linarith : 0 ≤ x + h - y), max_eq_left (sub_nonneg.mpr hxy)]
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hy), max_eq_right (by linarith : x - y ≤ 0)]
      linarith
  · rw [max_eq_right (by linarith : x + h - y ≤ 0), max_eq_right (by linarith : x - y ≤ 0)]
    norm_num

theorem finiteRieszSum_step (S : Finset ℕ) (w : ℕ → ℝ) (x h : ℝ)
    (hh : 0 ≤ h) (hw : ∀ n ∈ S, 0 ≤ w n) :
    h * (∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x), w n) ≤
        finiteRieszSum S w (x + h) - finiteRieszSum S w x ∧
      finiteRieszSum S w (x + h) - finiteRieszSum S w x ≤
        h * (∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x + h), w n) := by
  have hdiff : finiteRieszSum S w (x + h) - finiteRieszSum S w x =
      ∑ n ∈ S, w n * (max (x + h - n) 0 - max (x - n) 0) := by
    simp only [finiteRieszSum, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff]
  constructor
  · have hb := Finset.sum_le_sum (s := S) (fun n hn =>
      mul_le_mul_of_nonneg_left (positivePart_step_lower x n h hh) (hw n hn))
    simpa only [mul_ite, mul_zero, Finset.sum_filter, Finset.mul_sum, mul_comm] using hb
  · have hb := Finset.sum_le_sum (s := S) (fun n hn =>
      mul_le_mul_of_nonneg_left (positivePart_step_upper x n h hh) (hw n hn))
    simpa only [mul_ite, mul_zero, Finset.sum_filter, Finset.mul_sum, mul_comm] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszPositiveRecovery.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem finiteRieszSum_recover (S : Finset ℕ) (w : ℕ → ℝ) (x h m D : ℝ)
    (hh : 0 < h) (hw : ∀ n ∈ S, 0 ≤ w n)
    (hplus : finiteRieszSum S w (x + h) - finiteRieszSum S w x ≤ h * m + D)
    (hminus : h * m - D ≤ finiteRieszSum S w x - finiteRieszSum S w (x - h)) :
    |(∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x), w n) - m| ≤ D / h := by
  have hupper := (finiteRieszSum_step S w x h hh.le hw).1
  have hlower := (finiteRieszSum_step S w (x - h) h hh.le hw).2
  rw [sub_add_cancel] at hlower
  have habs : |h * ((∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x), w n) - m)| ≤ D := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hh] at habs
  exact (le_div_iff₀ hh).mpr (by nlinarith)

theorem finiteRieszSum_quadratic_recovery (S : Finset ℕ) (w : ℕ → ℝ) (x h E : ℝ)
    (hh : 0 < h) (hw : ∀ n ∈ S, 0 ≤ w n)
    (hzero : |finiteRieszSum S w x - x ^ 2 / 2| ≤ E)
    (hplus : |finiteRieszSum S w (x + h) - (x + h) ^ 2 / 2| ≤ E)
    (hminus : |finiteRieszSum S w (x - h) - (x - h) ^ 2 / 2| ≤ E) :
    |(∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x), w n) - x| ≤ h / 2 + 2 * E / h := by
  have hb := finiteRieszSum_recover S w x h x (h ^ 2 / 2 + 2 * E) hh hw
    (by have ha := (abs_le.mp hplus).2; have hc := (abs_le.mp hzero).1; nlinarith)
    (by have ha := (abs_le.mp hminus).2; have hc := (abs_le.mp hzero).1; nlinarith)
  convert hb using 1
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszSmoothRecovery.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Set
open scoped BigOperators

theorem smooth_main_remainder_pair (F f f' : ℝ → ℝ) (x h : ℝ) (hh : 0 < h)
    (hF : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt F (f t) t)
    (hf : ∀ t ∈ Icc (x - h) (x + h), HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Icc (x - h) (x + h), |f' t| ≤ 2) :
    |F (x + h) - F x - h * f x| ≤ 2 * h ^ 2 ∧
      |F x - F (x - h) - h * f x| ≤ 2 * h ^ 2 := by
  let K := Icc (x - h) (x + h)
  have hx : x ∈ K := ⟨by linarith, by linarith⟩
  have hp : x + h ∈ K := ⟨by linarith, le_rfl⟩
  have hm : x - h ∈ K := ⟨le_rfl, by linarith⟩
  have hlocal (t : ℝ) (ht : t ∈ K) : ‖f t - f x‖ ≤ 2 * h := by
    have hl := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y hy => (hf y hy).hasDerivWithinAt)
      (fun y hy => by simpa only [Real.norm_eq_abs] using hb y hy)
      (convex_Icc (x - h) (x + h)) hx ht
    have ha : |t - x| ≤ h := abs_le.mpr ⟨by have := ht.1; linarith, by have := ht.2; linarith⟩
    simpa only [Real.norm_eq_abs] using hl.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  let G : ℝ → ℝ := fun t => F t - f x * t
  have hg (t : ℝ) (ht : t ∈ K) : HasDerivAt G (f t - f x) t := by
    have hh := (hF t ht).sub ((hasDerivAt_id t).const_mul (f x))
    change HasDerivAt (fun y => F y - f x * y) (f t - f x * 1) t at hh
    simpa only [mul_one] using hh
  have hplus := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hg t ht).hasDerivWithinAt) hlocal (convex_Icc (x - h) (x + h)) hx hp
  have hminus := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hg t ht).hasDerivWithinAt) hlocal (convex_Icc (x - h) (x + h)) hm hx
  have hep : G (x + h) - G x = F (x + h) - F x - h * f x := by dsimp [G]; ring
  have hem : G x - G (x - h) = F x - F (x - h) - h * f x := by dsimp [G]; ring
  rw [hep, Real.norm_eq_abs, show x + h - x = h by ring, Real.norm_eq_abs,
    abs_of_pos hh] at hplus
  rw [hem, Real.norm_eq_abs, show x - (x - h) = h by ring, Real.norm_eq_abs,
    abs_of_pos hh] at hminus
  exact ⟨by nlinarith, by nlinarith⟩

theorem finiteRieszSum_smooth_recovery (S : Finset ℕ) (w : ℕ → ℝ)
    (F : ℝ → ℝ) (x h m E : ℝ) (hh : 0 < h) (hw : ∀ n ∈ S, 0 ≤ w n)
    (hzero : |finiteRieszSum S w x - F x| ≤ E)
    (hplus : |finiteRieszSum S w (x + h) - F (x + h)| ≤ E)
    (hminus : |finiteRieszSum S w (x - h) - F (x - h)| ≤ E)
    (hFplus : |F (x + h) - F x - h * m| ≤ 2 * h ^ 2)
    (hFminus : |F x - F (x - h) - h * m| ≤ 2 * h ^ 2) :
    |(∑ n ∈ S.filter (fun n : ℕ => (n : ℝ) ≤ x), w n) - m| ≤ 2 * h + 2 * E / h := by
  have hb := finiteRieszSum_recover S w x h m (2 * h ^ 2 + 2 * E) hh hw
    (by have ha := (abs_le.mp hplus).2; have hc := (abs_le.mp hzero).1
        have hf := (abs_le.mp hFplus).2; linarith)
    (by have ha := (abs_le.mp hminus).2; have hc := (abs_le.mp hzero).1
        have hf := (abs_le.mp hFminus).1; linarith)
  convert hb using 1
  field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/IntegratedThetaMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def integratedThetaMain (φ χ β x : ℝ) : ℝ :=
  (x ^ 2 / 2 - χ * x ^ (β + 1) / (β * (β + 1))) / φ

theorem hasDerivAt_integratedThetaMain (φ χ β : ℝ) (hβ : 0 < β)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (integratedThetaMain φ χ β) (thetaMainTerm φ χ β x) x := by
  have h := (((hasDerivAt_id x).pow 2).div_const 2).sub
    (((Real.hasDerivAt_rpow_const (p := β + 1) (.inl hx.ne')).const_mul χ).div_const (β * (β + 1)))
  have h := h.div_const φ
  norm_num only [Nat.reduceSub, pow_one, mul_one, id_eq] at h
  change HasDerivAt (integratedThetaMain φ χ β)
    ((2 * x / 2 - χ * ((β + 1) * x ^ (β + 1 - 1)) / (β * (β + 1))) / φ) x at h
  have he : (2 * x / 2 - χ * ((β + 1) * x ^ (β + 1 - 1)) / (β * (β + 1))) / φ =
      thetaMainTerm φ χ β x := by
    rw [show β + 1 - 1 = β by ring]
    unfold thetaMainTerm
    congr 1
    field_simp
  exact he ▸ h

theorem thetaMainDensity_abs_le_two (φ χ β x : ℝ)
    (hφ : 1 ≤ φ) (hχ : |χ| ≤ 1) (hβ : β ≤ 1) (hx : 1 ≤ x) :
    |thetaMainDensity φ χ β x| ≤ 2 := by
  have hφp : 0 < φ := by linarith
  have hp : 0 ≤ x ^ (β - 1) := Real.rpow_nonneg (by linarith) _
  have hpow : x ^ (β - 1) ≤ 1 := by
    have hh := Real.rpow_le_rpow_of_exponent_le hx (show β - 1 ≤ 0 by linarith)
    simpa using hh
  have hmul : |χ * x ^ (β - 1)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hp]
    exact (mul_le_mul hχ hpow hp zero_le_one).trans_eq (one_mul 1)
  have hnum : |1 - χ * x ^ (β - 1)| ≤ 2 := by
    have hh := abs_sub (1 : ℝ) (χ * x ^ (β - 1))
    norm_num only [abs_one] at hh
    linarith
  rw [thetaMainDensity, abs_div, abs_of_pos hφp]
  apply (div_le_iff₀ hφp).mpr
  linarith

theorem integratedThetaMain_remainder_pair (φ χ β x h : ℝ)
    (hφ : 1 ≤ φ) (hχ : |χ| ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hh : 0 < h) (hx : 1 ≤ x - h) :
    |integratedThetaMain φ χ β (x + h) - integratedThetaMain φ χ β x -
        h * thetaMainTerm φ χ β x| ≤ 2 * h ^ 2 ∧
      |integratedThetaMain φ χ β x - integratedThetaMain φ χ β (x - h) -
        h * thetaMainTerm φ χ β x| ≤ 2 * h ^ 2 := by
  apply smooth_main_remainder_pair (integratedThetaMain φ χ β) (thetaMainTerm φ χ β)
    (thetaMainDensity φ χ β) x h hh
  · intro t ht
    exact hasDerivAt_integratedThetaMain φ χ β hβ (by have := ht.1; linarith)
  · intro t ht
    exact hasDerivAt_thetaMainTerm φ χ β hβ.ne' (by have := ht.1; linarith)
  · intro t ht
    exact thetaMainDensity_abs_le_two φ χ β t hφ hχ hβ1 (hx.trans ht.1)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ProgressionConstantRestriction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


noncomputable def PublishedProgressionInput.restrictKappa (P : PublishedProgressionInput)
    (κ : ℝ) (hκ : 0 < κ) (hκP : κ ≤ P.kappa) : PublishedProgressionInput where
  kappa := κ
  decay := P.decay
  errorConstant := P.errorConstant
  kappa_pos := hκ
  decay_pos := P.decay_pos
  errorConstant_nonneg := P.errorConstant_nonneg
  localZero := P.localZero
  divides := P.divides
  complete := by
    intro q hq e he hβ
    apply P.complete q hq e he
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hl : 0 < Real.log (4 * (q : ℝ)) := Real.log_pos (by linarith)
    have hh := div_le_div_of_nonneg_right hκP hl.le
    linarith
  unique := by
    intro Q hQ e f he hf hβ hγ
    apply P.unique Q hQ e f he hf
    all_goals
      have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
      have hl : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
      have hh := div_le_div_of_nonneg_right hκP hl.le
      linarith
  theta := P.theta

end Ostmann

end OAI

end
