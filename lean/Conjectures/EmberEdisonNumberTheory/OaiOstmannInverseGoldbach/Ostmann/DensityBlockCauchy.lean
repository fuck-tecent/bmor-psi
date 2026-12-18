import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothPrincipalPartialSummation
import Mathlib.NumberTheory.Chebyshev
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RieszFiniteSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothActualZeroSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ProgressionConstantRestriction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityLocalizedPolynomial
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelLineBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TotientSqrtBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.ThetaMainTerm
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterContourLogGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterNearZeroUnique

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothPrincipalPNTBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter MeasureTheory
open scoped BigOperators Interval

theorem smoothPrincipalError_rough_bound (D X : ℝ) (hD : 0 ≤ D) (hX : 0 < X)
    (hd : ∀ t : ℝ, |deriv primeMeanTest t| ≤ D) :
    smoothPrincipalError X ≤ D * (Real.log 4 + 5) * X := by
  rw [smoothPrincipalError_integral X hX]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := X) (C := D * (Real.log 4 + 5))
    (f := fun t : ℝ => deriv primeMeanTest (t / X) / X * (Chebyshev.psi t - t))
    (fun t ht => ?_)
  · simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hX] using hi
  rw [Set.uIoc_of_le hX.le] at ht
  have ht0 : 0 ≤ t := ht.1.le
  have hpsi : |Chebyshev.psi t - t| ≤ (Real.log 4 + 5) * t := by
    have hh := abs_sub_le (Chebyshev.psi t) 0 t
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (Chebyshev.psi_nonneg t),
      abs_of_nonneg ht0] at hh
    linarith [Chebyshev.psi_le_const_mul_self ht0]
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hX]
  calc
    _ ≤ D / X * ((Real.log 4 + 5) * t) :=
      mul_le_mul (div_le_div_of_nonneg_right (hd _) hX.le) hpsi (abs_nonneg _)
        (div_nonneg hD hX.le)
    _ ≤ D / X * ((Real.log 4 + 5) * X) := by
      gcongr
      exact ht.2
    _ = _ := by field_simp

theorem smoothPrincipalError_of_psi_bound (C c D x0 X : ℝ)
    (hC : 0 ≤ C) (hc : 0 < c) (hD : 0 ≤ D)
    (hd : ∀ t : ℝ, |deriv primeMeanTest t| ≤ D)
    (hpsi : ∀ t : ℝ, x0 ≤ t →
      |Chebyshev.psi t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)))
    (hX : 4 ≤ X) (hx0 : 2 * x0 ≤ X) :
    smoothPrincipalError X ≤ C * D * X *
      Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
  have hX0 : 0 < X := by linarith
  rw [smoothPrincipalError_integral X hX0]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := X)
    (C := C * D * Real.exp (-(c / 2) * Real.sqrt (Real.log X)))
    (f := fun t : ℝ => deriv primeMeanTest (t / X) / X * (Chebyshev.psi t - t))
    (fun t ht => ?_)
  · have hh : |X - 0| = X := by simpa using abs_of_pos hX0
    rw [hh, Real.norm_eq_abs] at hi
    calc
      _ ≤ C * D * Real.exp (-(c / 2) * Real.sqrt (Real.log X)) * X := hi
      _ = _ := by ring
  rw [Set.uIoc_of_le hX0.le] at ht
  by_cases hsmall : t < X / 2
  · have hz : deriv primeMeanTest (t / X) = 0 := by
      apply primeMeanTest_deriv_zero_outside
      intro hmem
      have hh := (le_div_iff₀ hX0).mp hmem.1
      linarith
    rw [hz, zero_div, zero_mul, norm_zero]
    positivity
  have ht0 : 0 < t := ht.1
  have htlo : X / 2 ≤ t := le_of_not_gt hsmall
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hloglarge : 2 * Real.log 2 ≤ Real.log X := by
    rw [← hlog4]
    exact Real.log_le_log (by norm_num) hX
  have hlogt : Real.log X - Real.log 2 ≤ Real.log t := by
    have h := Real.log_le_log (show 0 < X / 2 by positivity) htlo
    rwa [Real.log_div hX0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
  have hsqrt : Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log t) := by
    calc
      _ = Real.sqrt (Real.log X / 4) := by rw [Real.sqrt_div hlogX]; norm_num
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  have hexp : Real.exp (-c * Real.sqrt (Real.log t)) ≤
      Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have herr : |Chebyshev.psi t - t| ≤
      C * X * Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
    calc
      _ ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) :=
        hpsi t (by linarith)
      _ ≤ _ := by gcongr; exact ht.2
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hX0]
  calc
    _ ≤ D / X * (C * X * Real.exp (-(c / 2) * Real.sqrt (Real.log X))) :=
      mul_le_mul (div_le_div_of_nonneg_right (hd _) hX0.le) herr (abs_nonneg _)
        (div_nonneg hD hX0.le)
    _ = _ := by field_simp

theorem publishedSmoothPrincipalPNT_of_chebyshev
    (hPNT : ∃ c > 0,
      (Chebyshev.psi - id) =O[atTop]
        (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) :
    PublishedSmoothPrincipalPNT := by
  obtain ⟨c, hc, hp⟩ := hPNT
  obtain ⟨C, hC, hbound⟩ := hp.exists_pos
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hbound.bound
  obtain ⟨D, hD, hd⟩ := primeMeanTest_deriv_bound
  let x1 := max x0 2
  have hpsi : ∀ t : ℝ, x1 ≤ t →
      |Chebyshev.psi t - t| ≤ C * t * Real.exp (-c * Real.sqrt (Real.log t)) := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans (by dsimp only [x1]; positivity) ht
    have hh := hx0 t ((le_max_left _ _).trans ht)
    simpa only [Pi.sub_apply, id_eq, Real.norm_eq_abs, Real.sqrt_eq_rpow,
      abs_of_nonneg (mul_nonneg ht0 (Real.exp_nonneg _)), mul_assoc] using hh
  let T : ℝ := max 4 (2 * x1)
  let K0 : ℝ := D * (Real.log 4 + 5)
  let K : ℝ := max (C * D)
    (K0 * Real.exp ((c / 2) * Real.sqrt (Real.log T))) + 1
  have hK0 : 0 ≤ K0 := by dsimp only [K0]; positivity
  have hK : 0 < K := by
    dsimp only [K]
    have hh : 0 ≤ C * D := mul_nonneg hC.le hD.le
    linarith [le_max_left (C * D) (K0 * Real.exp ((c / 2) * Real.sqrt (Real.log T)))]
  refine ⟨K, c / 2, hK, by linarith, ?_⟩
  intro X hX
  have hX0 : 0 < X := by linarith
  by_cases hTX : T ≤ X
  · have hh := smoothPrincipalError_of_psi_bound C c D x1 X hC.le hc hD.le hd hpsi
      ((le_max_left _ _).trans hTX) ((le_max_right _ _).trans hTX)
    refine hh.trans ?_
    have hCK : C * D ≤ K := by
      dsimp only [K]
      have hm := le_max_left (C * D) (K0 * Real.exp ((c / 2) * Real.sqrt (Real.log T)))
      linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hX0.le)
      (Real.exp_nonneg _)
  · have hXT : X ≤ T := le_of_not_ge hTX
    have hsqrt : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log T) :=
      Real.sqrt_le_sqrt (Real.log_le_log hX0 hXT)
    have hscale : K0 * Real.exp ((c / 2) * Real.sqrt (Real.log X)) ≤ K := by
      calc
        _ ≤ K0 * Real.exp ((c / 2) * Real.sqrt (Real.log T)) := by gcongr
        _ ≤ _ := by
          dsimp only [K]
          have hm := le_max_right (C * D) (K0 * Real.exp ((c / 2) * Real.sqrt (Real.log T)))
          linarith
    have hsmall : K0 ≤ K * Real.exp (-(c / 2) * Real.sqrt (Real.log X)) := by
      have hh := mul_le_mul_of_nonneg_right hscale
        (Real.exp_nonneg (-(c / 2) * Real.sqrt (Real.log X)))
      have he : (c / 2) * Real.sqrt (Real.log X) +
          -(c / 2) * Real.sqrt (Real.log X) = 0 := by ring
      simpa only [mul_assoc, ← Real.exp_add, he, Real.exp_zero, mul_one] using hh
    calc
      _ ≤ K0 * X := smoothPrincipalError_rough_bound D X hD.le hX0 hd
      _ ≤ (K * Real.exp (-(c / 2) * Real.sqrt (Real.log X))) * X :=
        mul_le_mul_of_nonneg_right hsmall hX0.le
      _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszFinite.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem principalRieszMean_finite (N : ℕ) (X : ℝ) (hX : 0 < X) (hXN : X ≤ N) :
    (X : ℂ) * principalRieszMean X =
      (finiteRieszSum (Finset.range (N + 1)) ArithmeticFunction.vonMangoldt X : ℝ) := by
  have hsupport (n : ℕ) (hn : n ∉ Finset.range (N + 1)) :
      principalMangoldtCoefficient n * rieszPrimeTest (n / X) = 0 := by
    have hNn : N < n := by simpa using hn
    have hxn : X < n := hXN.trans_lt (by exact_mod_cast hNn)
    rw [rieszPrimeTest_scale X n hX, max_eq_right (by linarith : X - (n : ℝ) ≤ 0)]
    simp
  rw [principalRieszMean, tsum_eq_sum hsupport, Finset.mul_sum]
  unfold finiteRieszSum
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  rw [rieszPrimeTest_scale X n hX]
  dsimp [principalMangoldtCoefficient]
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX.ne']

theorem principalRieszMean_finite_error (N : ℕ) (X : ℝ) (hX : 0 < X) (hXN : X ≤ N) :
    |finiteRieszSum (Finset.range (N + 1)) ArithmeticFunction.vonMangoldt X - X ^ 2 / 2| =
      X * ‖principalRieszMean X - (X / 2 : ℝ)‖ := by
  have hf := principalRieszMean_finite N X hX hXN
  have he : ((finiteRieszSum (Finset.range (N + 1)) ArithmeticFunction.vonMangoldt X -
      X ^ 2 / 2 : ℝ) : ℂ) = (X : ℂ) * (principalRieszMean X - (X / 2 : ℝ)) := by
    rw [mul_sub, hf]
    push_cast
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]

theorem principal_finite_count_eq_psi (N : ℕ) (X : ℝ) (hX : 0 ≤ X) (hXN : X ≤ N) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => (n : ℝ) ≤ X),
      ArithmeticFunction.vonMangoldt n) = Chebyshev.psi X := by
  rw [Chebyshev.psi_eq_sum_Icc]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · intro hn
    exact ⟨Nat.zero_le _, (Nat.le_floor_iff hX).mpr hn.2⟩
  · intro hn
    have hnx := (Nat.le_floor_iff hX).mp hn.2
    have hnN : n ≤ N := by exact_mod_cast (hnx.trans hXN)
    exact ⟨by omega, hnx⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResidueRieszFinite.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def residueMangoldtWeight (q a n : ℕ) : ℝ :=
  if (n : ZMod q) = (a : ZMod q) then ArithmeticFunction.vonMangoldt n else 0

noncomputable def residuePsi (q a : ℕ) (X : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊X⌋₊, residueMangoldtWeight q a n

theorem residueMangoldtWeight_nonneg (q a n : ℕ) : 0 ≤ residueMangoldtWeight q a n := by
  unfold residueMangoldtWeight
  split_ifs <;> positivity

@[simp] theorem residueMangoldtWeight_zero (q a : ℕ) : residueMangoldtWeight q a 0 = 0 := by
  simp [residueMangoldtWeight]

theorem rieszResidueMean_eq_tsum (q a : ℕ) (X : ℝ) (hX : 0 < X) :
    rieszResidueMean q (a : ZMod q) X =
      ∑' n : ℕ, (residueMangoldtWeight q a n : ℂ) * rieszPrimeTest (n / X) := by
  have hs (n : ℕ) (hn : n ∉ Finset.Ioc 0 ⌊X⌋₊) :
      (residueMangoldtWeight q a n : ℂ) * rieszPrimeTest (n / X) = 0 := by
    by_cases hn0 : n = 0
    · subst n; simp
    · have hlarge : X < n := Nat.lt_of_floor_lt (by simp only [Finset.mem_Ioc] at hn; omega)
      have hdiv : 1 < (n : ℝ) / X := (one_lt_div hX).mpr hlarge
      simp only [rieszPrimeTest, max_eq_right (by linarith : 1 - (n : ℝ) / X ≤ 0),
        Complex.ofReal_zero, mul_zero]
  rw [tsum_eq_sum hs]
  unfold rieszResidueMean rieszTwistMean
  apply Finset.sum_congr rfl
  intro n _
  by_cases hn : (n : ZMod q) = (a : ZMod q)
  · simp only [residueMangoldtWeight, hn, ite_true, mul_one]
  · simp only [residueMangoldtWeight, hn, ite_false, mul_zero, Complex.ofReal_zero, zero_mul]

theorem rieszResidueMean_finite (q a N : ℕ) (X : ℝ) (hX : 0 < X) (hXN : X ≤ N) :
    (X : ℂ) * rieszResidueMean q (a : ZMod q) X =
      (finiteRieszSum (Finset.range (N + 1)) (residueMangoldtWeight q a) X : ℝ) := by
  have hs (n : ℕ) (hn : n ∉ Finset.range (N + 1)) :
      (residueMangoldtWeight q a n : ℂ) * rieszPrimeTest (n / X) = 0 := by
    have hNn : N < n := by simpa using hn
    have hxn : X < n := hXN.trans_lt (by exact_mod_cast hNn)
    rw [rieszPrimeTest_scale X n hX, max_eq_right (by linarith : X - (n : ℝ) ≤ 0)]
    simp
  rw [rieszResidueMean_eq_tsum q a X hX, tsum_eq_sum hs, Finset.mul_sum]
  unfold finiteRieszSum
  push_cast
  apply Finset.sum_congr rfl
  intro n _
  rw [rieszPrimeTest_scale X n hX]
  push_cast
  field_simp [show (X : ℂ) ≠ 0 by exact_mod_cast hX.ne']

theorem rieszContourWeight_real (X β : ℝ) (hX : 0 < X) :
    rieszContourWeight X (β : ℂ) = (X ^ β / (β * (β + 1)) : ℝ) := by
  rw [rieszContourWeight, ← Complex.ofReal_cpow hX.le]
  unfold rieszMellinKernel
  push_cast
  ring

theorem riesz_residue_main_scale (φ χ β X : ℝ) (hX : 0 < X) :
    (X : ℂ) * ((φ : ℂ)⁻¹ * ((X / 2 : ℝ) - (χ : ℂ) * rieszContourWeight X (β : ℂ))) =
      (integratedThetaMain φ χ β X : ℝ) := by
  rw [rieszContourWeight_real X β hX]
  unfold integratedThetaMain
  rw [Real.rpow_add hX, Real.rpow_one]
  push_cast
  ring

theorem residueRieszMean_finite_error (q a N : ℕ) (X : ℝ) (hX : 0 < X) (hXN : X ≤ N) :
    |finiteRieszSum (Finset.range (N + 1)) (residueMangoldtWeight q a) X -
        integratedThetaMain q.totient (pageCoefficient (actualLocalZero q) a)
          (pageBeta (actualLocalZero q)) X| =
      X * ‖rieszResidueMean q (a : ZMod q) X - (q.totient : ℂ)⁻¹ *
        ((X / 2 : ℝ) - (pageCoefficient (actualLocalZero q) a : ℂ) *
          rieszContourWeight X (pageBeta (actualLocalZero q) : ℂ))‖ := by
  have he : ((finiteRieszSum (Finset.range (N + 1)) (residueMangoldtWeight q a) X -
      integratedThetaMain q.totient (pageCoefficient (actualLocalZero q) a)
        (pageBeta (actualLocalZero q)) X : ℝ) : ℂ) =
      (X : ℂ) * (rieszResidueMean q (a : ZMod q) X - (q.totient : ℂ)⁻¹ *
        ((X / 2 : ℝ) - (pageCoefficient (actualLocalZero q) a : ℂ) *
          rieszContourWeight X (pageBeta (actualLocalZero q) : ℂ))) := by
    have hs := riesz_residue_main_scale (q.totient : ℝ)
      (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X hX
    simp only [Complex.ofReal_natCast] at hs
    rw [mul_sub, rieszResidueMean_finite q a N X hX hXN, hs, Complex.ofReal_sub]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]

theorem residue_finite_count (q a N : ℕ) (X : ℝ) (hX : 0 ≤ X) (hXN : X ≤ N) :
    (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => (n : ℝ) ≤ X), residueMangoldtWeight q a n) =
      residuePsi q a X := by
  unfold residuePsi
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  constructor
  · intro hn
    exact ⟨Nat.zero_le _, (Nat.le_floor_iff hX).mpr hn.2⟩
  · intro hn
    have hnx := (Nat.le_floor_iff hX).mp hn.2
    have hnN : n ≤ N := by exact_mod_cast (hnx.trans hXN)
    exact ⟨by omega, hnx⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResidueCountingBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem residue_index_card_bound (q a N : ℕ) (_hq : 0 < q) :
    ((Finset.Icc 0 N).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q))).card ≤ N / q + 1 := by
  classical
  let S := (Finset.Icc 0 N).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q))
  have hinj : Set.InjOn (fun n : ℕ => n / q) S := by
    intro n hn m hm hnm
    have hnmod : n % q = a % q := by
      exact (ZMod.natCast_eq_natCast_iff n a q).mp (Finset.mem_filter.mp hn).2
    have hmmod : m % q = a % q := by
      exact (ZMod.natCast_eq_natCast_iff m a q).mp (Finset.mem_filter.mp hm).2
    have he := Nat.div_add_mod n q
    have he' := Nat.div_add_mod m q
    change n / q = m / q at hnm
    rw [hnm, hnmod] at he
    rw [hmmod] at he'
    omega
  have hsub : S.image (fun n => n / q) ⊆ Finset.range (N / q + 1) := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
    apply Finset.mem_range.mpr
    have hnN := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hnN)
  calc
    _ = (S.image (fun n => n / q)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / q + 1)).card := Finset.card_le_card hsub
    _ = _ := Finset.card_range _

theorem residuePsi_nonneg (q a : ℕ) (X : ℝ) : 0 ≤ residuePsi q a X :=
  Finset.sum_nonneg (fun n _ => residueMangoldtWeight_nonneg q a n)

theorem residuePsi_counting_bound (q a : ℕ) (X : ℝ) (hq : 0 < q) (hX : 1 ≤ X) :
    residuePsi q a X ≤ (X / q + 1) * Real.log X := by
  classical
  let S := (Finset.Icc 0 ⌊X⌋₊).filter (fun n : ℕ => (n : ZMod q) = (a : ZMod q))
  have he : residuePsi q a X = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    simp only [residuePsi, residueMangoldtWeight, S, Finset.sum_filter]
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX
  have hb (n : ℕ) (hn : n ∈ S) : ArithmeticFunction.vonMangoldt n ≤ Real.log X := by
    by_cases hn0 : n = 0
    · subst n; simpa using hlog
    have hnX : (n : ℝ) ≤ X := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mp
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnX)
  have hcard : (S.card : ℝ) ≤ X / q + 1 := by
    have hc : (S.card : ℝ) ≤ (⌊X⌋₊ / q : ℕ) + 1 := by
      exact_mod_cast residue_index_card_bound q a ⌊X⌋₊ hq
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hquot : ((⌊X⌋₊ / q : ℕ) : ℝ) ≤ X / q := by
      apply (le_div_iff₀ hqR).mpr
      have hh : (((⌊X⌋₊ / q) * q : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊X⌋₊ q
      simp only [Nat.cast_mul] at hh
      exact hh.trans (Nat.floor_le (by linarith))
    linarith
  rw [he]
  calc
    _ ≤ ∑ _n ∈ S, Real.log X := Finset.sum_le_sum hb
    _ = (S.card : ℝ) * Real.log X := by simp
    _ ≤ (X / q + 1) * Real.log X := mul_le_mul_of_nonneg_right hcard hlog

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothContourLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory
open scoped Topology BigOperators Interval

theorem smooth_contour_limit (e : ∀ χ, ℕ ≃ CharacterZeroCopy χ)
    (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 2 ≤ X) :
    I * (∫ y : ℝ, rightContourIntegrand χ X y) -
      I * (∫ y : ℝ, leftContourIntegrand χ X y) =
    -(2 * (Real.pi : ℂ) * I) *
      ((∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i) +
        smoothTrivialZeroTerm χ) := by
  obtain ⟨t, htpos, htlim, hzero, htop, hbot⟩ := smooth_horizontal_integrals_tendsto χ X hX
  have htneg : Tendsto (fun n => -t n) atTop atBot := tendsto_neg_atTop_atBot.comp htlim
  have hr := intervalIntegral_tendsto_integral
    (rightContourIntegrand_integrable χ X (by linarith)) htneg htlim
  have hl := intervalIntegral_tendsto_integral
    (leftContourIntegrand_integrable χ X (by linarith)) htneg htlim
  let f : ℂ → ℂ := fun z => (-deriv χ.L z / χ.L z) * smoothContourWeight X z
  have hbd : Tendsto (fun n => rectangleBoundaryIntegral f (-(1 / 2)) 2 (-t n) (t n))
      atTop (𝓝 (I * (∫ y : ℝ, rightContourIntegrand χ X y) -
        I * (∫ y : ℝ, leftContourIntegrand χ X y))) := by
    have hh := ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
    simpa [rectangleBoundaryIntegral, f, smoothHorizontalIntegral,
      rightContourIntegrand, leftContourIntegrand, primeMellinLine, primeVerticalWeight,
      leftContourLine, smoothContourWeight] using hh
  have hs := (smoothActualZeroSum_tendsto e χ X hX).comp htlim
  have hres : Tendsto (fun n => -(2 * (Real.pi : ℂ) * I) *
      ((∑ z ∈ criticalZerosUpTo χ (t n), (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z) +
        smoothTrivialZeroTerm χ)) atTop
      (𝓝 (-(2 * (Real.pi : ℂ) * I) *
        ((∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i) +
          smoothTrivialZeroTerm χ))) :=
    tendsto_const_nhds.mul (hs.add_const (smoothTrivialZeroTerm χ))
  apply tendsto_nhds_unique hbd
  apply hres.congr
  intro n
  exact (smoothContour_truncated χ X (by linarith) (t n) (htpos n) (hzero n)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothExplicitIdentity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators


theorem smooth_explicit_identity (e : ∀ χ, ℕ ≃ CharacterZeroCopy χ)
    (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 2 ≤ X) :
    smoothMangoldtMean χ.modulus χ.character X +
      (∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i) +
      smoothTrivialZeroTerm χ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ y : ℝ, leftContourIntegrand χ X y := by
  let R := ∫ y : ℝ, rightContourIntegrand χ X y
  let L := ∫ y : ℝ, leftContourIntegrand χ X y
  let S := ∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i
  let c : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hcont := smooth_contour_limit e χ X hX
  change I * R - I * L = -(2 * (Real.pi : ℂ) * I) * (S + smoothTrivialZeroTerm χ) at hcont
  have hrel : R - L = -(2 * (Real.pi : ℂ)) * (S + smoothTrivialZeroTerm χ) := by
    apply mul_left_cancel₀ (show (I : ℂ) ≠ 0 by simp)
    calc
      I * (R - L) = I * R - I * L := mul_sub _ _ _
      _ = _ := hcont
      _ = _ := by ring
  have hc : c * (2 * (Real.pi : ℂ)) = 1 := by
    dsimp [c]
    push_cast
    field_simp
  have hmean : smoothMangoldtMean χ.modulus χ.character X = c * R :=
    smoothMangoldtMean_eq_vertical_logDerivative χ X (by linarith)
  have hsum : R + (2 * (Real.pi : ℂ)) * (S + smoothTrivialZeroTerm χ) = L := by
    linear_combination hrel
  change smoothMangoldtMean χ.modulus χ.character X + S + smoothTrivialZeroTerm χ = c * L
  rw [hmean, ← hsum, mul_add, ← mul_assoc, hc, one_mul]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothActualExplicitFormula.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

theorem actual_smooth_explicit_formula (e : ∀ χ, ℕ ≃ CharacterZeroCopy χ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (χ : PrimitiveComplexCharacter) (X : ℝ), 2 ≤ X →
      ‖smoothMangoldtMean χ.modulus χ.character X +
        (∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i) +
          smoothTrivialZeroTerm χ‖ ≤ E / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ)) := by
  obtain ⟨E, hE, hbound⟩ := leftContour_integral_bound
  refine ⟨E, hE, ?_⟩
  intro χ X hX
  rw [smooth_explicit_identity e χ X hX, norm_mul]
  have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (div_le_one (by positivity)).mpr
    linarith [Real.pi_gt_three]
  exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (hbound χ X (by linarith))

noncomputable def actualSmoothExplicitFormula (e : ∀ χ, ℕ ≃ CharacterZeroCopy χ) :
    PublishedSmoothExplicitFormula (fun χ => characterZeroEnumeration χ (e χ)) := by
  let E := Classical.choose (actual_smooth_explicit_formula e)
  have hE := (Classical.choose_spec (actual_smooth_explicit_formula e)).1
  have hformula := (Classical.choose_spec (actual_smooth_explicit_formula e)).2
  exact smoothExplicitFormula_of_multiplicity
    (fun χ => characterZeroEnumeration_respectsMultiplicity χ (e χ)) E hE hformula

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CanonicalThetaSize.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem canonical_page_beta_inverse_bound : ∃ B : ℝ, 0 < B ∧
    ∀ q : ℕ, (pageBeta (actualLocalZero q))⁻¹ ≤ B := by
  obtain ⟨C, hC, hbound⟩ := canonical_riesz_kernel_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro q
  let β := pageBeta (actualLocalZero q)
  have hβ : 0 < β := pageBeta_pos _
  have hβ1 : β ≤ 1 := pageBeta_le_one _
  have he : pageRieszKernelNorm q = 1 / (β * (β + 1)) := by
    change ‖(1 : ℂ) / ((β : ℂ) * ((β : ℂ) + 1))‖ = _
    rw [show (β : ℂ) + 1 = ((β + 1 : ℝ) : ℂ) by push_cast; rfl,
      norm_div, norm_one, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hβ, abs_of_pos (by linarith : 0 < β + 1)]
  have hb := hbound q
  rw [he] at hb
  have hid : β⁻¹ = (β + 1) * (1 / (β * (β + 1))) := by field_simp
  change β⁻¹ ≤ _
  rw [hid]
  have hh := mul_le_mul_of_nonneg_left hb (show 0 ≤ β + 1 by linarith)
  nlinarith

theorem thetaMainTerm_size (φ χ β X B : ℝ) (hφ : 0 < φ) (hχ : |χ| ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hX : 1 ≤ X) (_hB : 0 ≤ B) (hinv : β⁻¹ ≤ B) :
    |thetaMainTerm φ χ β X| ≤ (1 + B) * X / φ := by
  have hXp : 0 ≤ X := by linarith
  have hp : 0 ≤ X ^ β := Real.rpow_nonneg hXp _
  have hpow : X ^ β ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX hβ1
  have hc : |χ * X ^ β / β| ≤ X * B := by
    rw [abs_div, abs_mul, abs_of_nonneg hp, abs_of_pos hβ, div_eq_mul_inv]
    have h1 : |χ| * X ^ β ≤ X := (mul_le_mul_of_nonneg_right hχ hp).trans (by simpa using hpow)
    exact mul_le_mul h1 hinv (inv_nonneg.mpr hβ.le) hXp
  rw [thetaMainTerm, abs_div, abs_of_pos hφ]
  apply div_le_div_of_nonneg_right _ hφ.le
  have hh := abs_sub X (χ * X ^ β / β)
  rw [abs_of_nonneg hXp] at hh
  nlinarith

theorem canonical_theta_sqrt_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (q a : ℕ) (X : ℝ), 0 < q → 1 ≤ X →
      |thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
        (pageBeta (actualLocalZero q)) X| ≤ C * X / Real.sqrt q := by
  obtain ⟨B, hB, hβ⟩ := canonical_page_beta_inverse_bound
  obtain ⟨D, hD, hφ⟩ := reciprocal_totient_sqrt_bound
  refine ⟨(1 + B) * D, by positivity, ?_⟩
  intro q a X hq hX
  have hφp : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht := thetaMainTerm_size (q.totient : ℝ) (pageCoefficient (actualLocalZero q) a)
    (pageBeta (actualLocalZero q)) X B hφp (pageCoefficient_abs_le_one _ _)
    (pageBeta_pos _) (pageBeta_le_one _) hX hB.le (hβ q)
  have hh := mul_le_mul_of_nonneg_left (hφ q hq) (show 0 ≤ (1 + B) * X by positivity)
  calc
    _ ≤ (1 + B) * X / q.totient := ht
    _ ≤ (1 + B) * X * (D / Real.sqrt q) := by simpa only [div_eq_mul_inv, mul_one, one_mul] using hh
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResiduePsiLargeModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem residuePsi_large_modulus_bound_log : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ y : ℝ in atTop, ∀ q : ℕ, 0 < q → Real.exp (y / 2) ≤ (q : ℝ) →
      ∀ a : ℕ,
        |residuePsi q a (Real.exp (y ^ 2)) - thetaMainTerm q.totient
          (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q))
            (Real.exp (y ^ 2))| ≤
          C * Real.exp (y ^ 2) * Real.exp (-(1 / 4 : ℝ) * y) := by
  obtain ⟨D, hD, hmain⟩ := canonical_theta_sqrt_bound
  refine ⟨D + 2, by positivity, ?_⟩
  filter_upwards [riesz_polynomial_absorption 1 (1 / 4) (by norm_num),
    eventually_ge_atTop (1 : ℝ)] with y hp hy
  intro q hq hqy a
  let X := Real.exp (y ^ 2)
  have hX : 1 ≤ X := Real.one_le_exp (sq_nonneg y)
  have hXp : 0 < X := Real.exp_pos _
  have hpoly : y ^ 2 ≤ Real.exp (y / 4) := by
    rw [show (1 / 4 : ℝ) * y = y / 4 by ring] at hp
    linarith
  have hquot : y ^ 2 / q ≤ Real.exp (-y / 4) := by
    calc
      _ ≤ Real.exp (y / 4) / Real.exp (y / 2) :=
        div_le_div₀ (Real.exp_nonneg _) hpoly (Real.exp_pos _) hqy
      _ = _ := by rw [← Real.exp_sub]; congr 1; ring
  have hpoly' : y ^ 2 ≤ X * Real.exp (-y / 4) := by
    calc
      _ ≤ Real.exp (y / 4) := hpoly
      _ ≤ Real.exp (y ^ 2 - y / 4) := Real.exp_le_exp.mpr (by nlinarith)
      _ = _ := by
        dsimp [X]
        rw [Real.exp_sub, show -y / 4 = -(y / 4) by ring, Real.exp_neg]
        rfl
  have hcount := residuePsi_counting_bound q a X hq hX
  have hlog : Real.log X = y ^ 2 := Real.log_exp _
  rw [hlog] at hcount
  have hcount' : residuePsi q a X ≤ 2 * X * Real.exp (-y / 4) := by
    have hm := mul_le_mul_of_nonneg_left hquot hXp.le
    have hid : (X / (q : ℝ) + 1) * y ^ 2 = X * (y ^ 2 / q) + y ^ 2 := by ring
    rw [hid] at hcount
    linarith
  have hsqrt : Real.exp (y / 4) ≤ Real.sqrt q := by
    have hh := Real.sqrt_le_sqrt hqy
    rw [← Real.exp_half] at hh
    convert hh using 1; congr 1; ring
  have hm := hmain q a X hq hX
  have hmain' : |thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
      (pageBeta (actualLocalZero q)) X| ≤ D * X * Real.exp (-y / 4) := by
    calc
      _ ≤ D * X / Real.sqrt q := hm
      _ ≤ D * X / Real.exp (y / 4) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hsqrt
      _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  have htri := abs_sub (residuePsi q a X)
    (thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
      (pageBeta (actualLocalZero q)) X)
  rw [abs_of_nonneg (residuePsi_nonneg q a X)] at htri
  have he : -(1 / 4 : ℝ) * y = -y / 4 := by ring
  rw [he]
  change |residuePsi q a X - thetaMainTerm q.totient
    (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤ _
  nlinarith

theorem residuePsi_large_modulus_bound : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q →
      Real.exp (Real.sqrt (Real.log X) / 2) ≤ (q : ℝ) → ∀ a : ℕ,
        |residuePsi q a X - thetaMainTerm q.totient
          (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤
          C * X * Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log X)) := by
  obtain ⟨C, hC, hbound⟩ := residuePsi_large_modulus_bound_log
  refine ⟨C, hC, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [ht.eventually hbound, eventually_ge_atTop (1 : ℝ)] with X hX hX1
  have he : Real.exp ((Real.sqrt (Real.log X)) ^ 2) = X := by
    rw [Real.sq_sqrt (Real.log_nonneg hX1), Real.exp_log (by linarith)]
  dsimp only [Function.comp_apply] at hX
  simpa only [he] using hX

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrincipalRieszNearby.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem sqrt_log_nearby_lower (X Y : ℝ) (hX : 4 ≤ X) (hY : X / 2 ≤ Y) :
    Real.sqrt (Real.log X) / 2 ≤ Real.sqrt (Real.log Y) := by
  have hXp : 0 < X := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYp : 0 < Y := by linarith
  have hsq : X ≤ Y ^ 2 := by nlinarith
  have hl := Real.log_le_log hXp hsq
  rw [Real.log_pow] at hl
  norm_num only [Nat.cast_ofNat] at hl
  nlinarith [Real.sq_sqrt (Real.log_nonneg (show 1 ≤ X by linarith)),
    Real.sq_sqrt (Real.log_nonneg hY1), Real.sqrt_nonneg (Real.log X),
    Real.sqrt_nonneg (Real.log Y)]

theorem principalRiesz_nearby_error (N : ℕ) (d X Y : ℝ) (hd : 0 < d)
    (hX : 4 ≤ X) (hY : X / 2 ≤ Y) (hY2 : Y ≤ 2 * X) (hYN : Y ≤ N)
    (herr : ‖principalRieszMean Y - (Y / 2 : ℝ)‖ ≤
      3 * Y * Real.exp (-d * Real.sqrt (Real.log Y))) :
    |finiteRieszSum (Finset.range (N + 1)) ArithmeticFunction.vonMangoldt Y - Y ^ 2 / 2| ≤
      12 * X ^ 2 * Real.exp (-(d / 2) * Real.sqrt (Real.log X)) := by
  have hYp : 0 < Y := by linarith
  have hroot := sqrt_log_nearby_lower X Y hX hY
  have hexp : Real.exp (-d * Real.sqrt (Real.log Y)) ≤
      Real.exp (-(d / 2) * Real.sqrt (Real.log X)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  rw [principalRieszMean_finite_error N Y hYp hYN]
  calc
    _ ≤ Y * (3 * Y * Real.exp (-d * Real.sqrt (Real.log Y))) :=
      mul_le_mul_of_nonneg_left herr hYp.le
    _ = 3 * Y ^ 2 * Real.exp (-d * Real.sqrt (Real.log Y)) := by ring
    _ ≤ 12 * X ^ 2 * Real.exp (-(d / 2) * Real.sqrt (Real.log X)) := by
      apply mul_le_mul _ hexp (Real.exp_nonneg _) (by positivity)
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResiduePsiSmallModulus.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem residuePsi_small_modulus_bound : ∃ c : ℝ, 0 < c ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X) / 2) →
      ∀ a : ℕ, a.Coprime q →
        |residuePsi q a X - thetaMainTerm q.totient
          (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤
            35 * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, hdecay⟩ := canonical_riesz_residue_decay
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hdecay
  refine ⟨d / 4, by positivity, ?_⟩
  have ht := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (max 4 (2 * X0)),
    ht.eventually (eventually_ge_atTop ((4 / d) * Real.log 2))] with X hXL hscale
  intro q hq hqX a ha
  let : NeZero q := ⟨by omega⟩
  have hX : 4 ≤ X := (le_max_left _ _).trans hXL
  have hXX0 : 2 * X0 ≤ X := (le_max_right _ _).trans hXL
  have hXp : 0 < X := by linarith
  dsimp only [Function.comp_apply] at hscale
  let y := Real.sqrt (Real.log X)
  let h := X * Real.exp (-(d / 4) * y)
  let E := 16 * X ^ 2 * Real.exp (-(d / 2) * y)
  let N := ⌈2 * X⌉₊
  let w := residueMangoldtWeight q a
  let F := integratedThetaMain q.totient (pageCoefficient (actualLocalZero q) a)
    (pageBeta (actualLocalZero q))
  let m := thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
    (pageBeta (actualLocalZero q)) X
  have hN : 2 * X ≤ (N : ℝ) := Nat.le_ceil _
  have hh : 0 < h := by dsimp [h]; positivity
  have hlog : Real.log 2 ≤ (d / 4) * y := by
    have hm := mul_le_mul_of_nonneg_left hscale (show 0 ≤ d / 4 by positivity)
    have he : (d / 4) * ((4 / d) * Real.log 2) = Real.log 2 := by field_simp
    rw [he] at hm
    exact hm
  have hexphalf : Real.exp (-(d / 4) * y) ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hhalf : h ≤ X / 2 := by
    have hm := mul_le_mul_of_nonneg_left hexphalf hXp.le
    dsimp [h]
    linarith
  have herr (Y : ℝ) (hlo : X / 2 ≤ Y) (hhi : Y ≤ 2 * X) :
      |finiteRieszSum (Finset.range (N + 1)) w Y - F Y| ≤ E := by
    have hYp : 0 < Y := by linarith
    have hroot := sqrt_log_nearby_lower X Y hX hlo
    have hqY : (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log Y)) :=
      hqX.trans (Real.exp_le_exp.mpr hroot)
    have hraw := hX0 Y (by linarith) q hq hqY a ha
    have he : Real.exp (-d * Real.sqrt (Real.log Y)) ≤
        Real.exp (-(d / 2) * y) := Real.exp_le_exp.mpr (by dsimp [y]; nlinarith)
    change |finiteRieszSum (Finset.range (N + 1)) (residueMangoldtWeight q a) Y -
      integratedThetaMain q.totient (pageCoefficient (actualLocalZero q) a)
        (pageBeta (actualLocalZero q)) Y| ≤ E
    rw [residueRieszMean_finite_error q a N Y hYp (hhi.trans hN)]
    calc
      _ ≤ Y * (4 * Y * Real.exp (-d * Real.sqrt (Real.log Y))) :=
        mul_le_mul_of_nonneg_left hraw hYp.le
      _ = 4 * Y ^ 2 * Real.exp (-d * Real.sqrt (Real.log Y)) := by ring
      _ ≤ 16 * X ^ 2 * Real.exp (-(d / 2) * y) := by
        apply mul_le_mul _ he (Real.exp_nonneg _) (by positivity)
        nlinarith
  have hφ : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hmain := integratedThetaMain_remainder_pair (q.totient : ℝ)
    (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X h
    hφ (pageCoefficient_abs_le_one _ _) (pageBeta_pos _) (pageBeta_le_one _) hh (by linarith)
  have hrec := finiteRieszSum_smooth_recovery (Finset.range (N + 1)) w F X h m E hh
    (fun n _ => residueMangoldtWeight_nonneg q a n)
    (herr X (by linarith) (by linarith))
    (herr (X + h) (by linarith) (by linarith))
    (herr (X - h) (by linarith) (by linarith)) hmain.1 hmain.2
  change |(∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => (n : ℝ) ≤ X),
    residueMangoldtWeight q a n) - m| ≤ _ at hrec
  rw [residue_finite_count q a N X hXp.le (by linarith)] at hrec
  have hexp2 : Real.exp (-(d / 2) * y) = (Real.exp (-(d / 4) * y)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hE : E = 16 * h ^ 2 := by
    dsimp [E, h]
    rw [hexp2]
    ring
  have hratio : 2 * E / h = 32 * h := by
    rw [hE]
    field_simp
    ring
  have hfinal : |residuePsi q a X - m| ≤ 35 * h := by
    rw [hratio] at hrec
    linarith
  simpa only [m, h, y, mul_assoc] using hfinal

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResiduePsiEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem residuePsi_eventual_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → ∀ a : ℕ, a.Coprime q →
      |residuePsi q a X - thetaMainTerm q.totient
        (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤
          C * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, hsmall⟩ := residuePsi_small_modulus_bound
  obtain ⟨D, hD, hlarge⟩ := residuePsi_large_modulus_bound
  let c := min d (1 / 4)
  refine ⟨c, 35 + D, lt_min hd (by norm_num), by positivity, ?_⟩
  filter_upwards [hsmall, hlarge, eventually_ge_atTop (1 : ℝ)] with X hs hl hX
  intro q hq a ha
  have hc : 0 ≤ Real.sqrt (Real.log X) := Real.sqrt_nonneg _
  have hexp1 : Real.exp (-d * Real.sqrt (Real.log X)) ≤
      Real.exp (-c * Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [min_le_left d (1 / 4)])
  have hexp2 : Real.exp (-(1 / 4 : ℝ) * Real.sqrt (Real.log X)) ≤
      Real.exp (-c * Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [min_le_right d (1 / 4)])
  by_cases hqX : (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X) / 2)
  · exact (hs q hq hqX a ha).trans (by
      have hm := mul_le_mul_of_nonneg_left hexp1 (show 0 ≤ 35 * X by positivity)
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ X))
          (Real.exp_nonneg _)))
  · exact (hl q (by omega) (le_of_not_ge hqX) a).trans (by
      have hm := mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ D * X by positivity)
      exact hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith : 0 ≤ X))
          (Real.exp_nonneg _)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ProgressionWithoutPage.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

structure PublishedProgressionEstimate where
  kappa : ℝ
  decay : ℝ
  errorConstant : ℝ
  kappa_pos : 0 < kappa
  decay_pos : 0 < decay
  errorConstant_nonneg : 0 ≤ errorConstant
  localZero : ℕ → Option PrimitiveRealZero
  divides : ∀ q e, localZero q = some e → e.modulus ∣ q
  complete : ∀ q, 1 ≤ q → ∀ e : PrimitiveRealZero, e.modulus ∣ q →
    1 - kappa / Real.log (4 * (q : ℝ)) ≤ e.beta → localZero q = some e
  theta : ∀ q, 1 ≤ q → ∀ a, a.Coprime q → ∀ x : ℝ, 2 ≤ x →
    |primeProgressionTheta q a x -
      thetaMainTerm (Nat.totient q) (pageCoefficient (localZero q) a)
        (pageBeta (localZero q)) x| ≤
      errorConstant * x * Real.exp (-decay * Real.sqrt (Real.log x))

noncomputable def PublishedProgressionEstimate.toPublished
    (P : PublishedProgressionEstimate) : PublishedProgressionInput := by
  let κ := Classical.choose exists_actual_page_uniqueness
  have hκ := (Classical.choose_spec exists_actual_page_uniqueness).1
  have hpage := (Classical.choose_spec exists_actual_page_uniqueness).2
  exact {
    kappa := min P.kappa κ
    decay := P.decay
    errorConstant := P.errorConstant
    kappa_pos := lt_min P.kappa_pos hκ
    decay_pos := P.decay_pos
    errorConstant_nonneg := P.errorConstant_nonneg
    localZero := P.localZero
    divides := P.divides
    complete := by
      intro q hq e he hβ
      apply P.complete q hq e he
      have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hl : 0 < Real.log (4 * (q : ℝ)) := Real.log_pos (by linarith)
      have hh := div_le_div_of_nonneg_right (min_le_left P.kappa κ) hl.le
      linarith
    unique := by
      intro Q hQ e f he hf hβ hγ
      apply hpage Q hQ e f he hf
      all_goals
        have hQ' : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
        have hl : 0 < Real.log (4 * (Q : ℝ)) := Real.log_pos (by linarith)
        have hh := div_le_div_of_nonneg_right (min_le_right P.kappa κ) hl.le
        linarith
    theta := P.theta }

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ResiduePrimePowerRemoval.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem residue_mangoldt_prime_difference (q a n : ℕ) :
    |residueMangoldtWeight q a n - primeProgressionLog q a n| ≤
      if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 := by
  have he : ((n : ZMod q) = (a : ZMod q)) ↔ Nat.ModEq q n a := by
    rw [ZMod.natCast_eq_natCast_iff]
  by_cases hp : n.Prime
  · rw [residueMangoldtWeight, primeProgressionLog, ArithmeticFunction.vonMangoldt_apply_prime hp]
    by_cases hn : Nat.ModEq q n a
    · simp [hp, hn, he.mpr hn]
    · simp [hp, hn, mt he.mp hn]
  · rw [residueMangoldtWeight, primeProgressionLog]
    simp only [hp, false_and, ↓reduceIte, sub_zero, not_false_eq_true]
    split_ifs <;> simp [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      ArithmeticFunction.vonMangoldt_nonneg]

theorem residuePsi_prime_error (q a : ℕ) (X : ℝ) (hX : 1 ≤ X) :
    |residuePsi q a X - primeProgressionTheta q a X| ≤
      2 * Real.sqrt X * Real.log X := by
  have hzero : (if ¬Nat.Prime 0 then ArithmeticFunction.vonMangoldt 0 else 0) = (0 : ℝ) := by simp
  calc
    _ = |∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
      (residueMangoldtWeight q a n - primeProgressionLog q a n)| := by
        rw [Finset.sum_sub_distrib]; rfl
    _ ≤ ∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
      |residueMangoldtWeight q a n - primeProgressionLog q a n| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 0 ⌊X⌋₊,
      if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0 :=
        Finset.sum_le_sum (fun n _ => residue_mangoldt_prime_difference q a n)
    _ = ∑ n ∈ (Finset.Ioc 0 ⌊X⌋₊).filter (fun n => ¬n.Prime),
      ArithmeticFunction.vonMangoldt n := by
        rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _), hzero, zero_add,
          Finset.sum_filter]
    _ = Chebyshev.psi X - Chebyshev.theta X := nonprime_mangoldt_sum X
    _ ≤ _ := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hX)

theorem primeProgressionLog_bounds (q a n : ℕ) :
    0 ≤ primeProgressionLog q a n ∧
      primeProgressionLog q a n ≤ residueMangoldtWeight q a n := by
  by_cases hp : n.Prime ∧ Nat.ModEq q n a
  · have he : (n : ZMod q) = (a : ZMod q) :=
      (ZMod.natCast_eq_natCast_iff n a q).mpr hp.2
    rw [primeProgressionLog, ite_eq_left hp, residueMangoldtWeight, ite_eq_left he,
      ArithmeticFunction.vonMangoldt_apply_prime hp.1]
    exact ⟨Real.log_nonneg (by exact_mod_cast hp.1.one_le), le_rfl⟩
  · rw [primeProgressionLog, ite_eq_right hp]
    exact ⟨le_rfl, residueMangoldtWeight_nonneg q a n⟩

theorem primeProgressionTheta_bounds (q a : ℕ) (X : ℝ) :
    0 ≤ primeProgressionTheta q a X ∧ primeProgressionTheta q a X ≤ residuePsi q a X := by
  constructor
  · exact Finset.sum_nonneg (fun n _ => (primeProgressionLog_bounds q a n).1)
  · exact Finset.sum_le_sum (fun n _ => (primeProgressionLog_bounds q a n).2)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ActualThetaEstimate.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem actual_theta_eventual_bound : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → ∀ a : ℕ, a.Coprime q →
      |primeProgressionTheta q a X - thetaMainTerm q.totient
        (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤
          C * X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := residuePsi_eventual_bound
  refine ⟨c, C + 1, hc, by positivity, ?_⟩
  filter_upwards [hbound, primitive_riesz_error_decay c hc,
    eventually_ge_atTop (1 : ℝ)] with X hmain herr hX
  intro q hq a ha
  have hp := residuePsi_prime_error q a X hX
  have he := herr 0 (by simpa using (Real.exp_nonneg (Real.sqrt (Real.log X))))
  norm_num only [Nat.cast_zero, mul_zero, zero_mul, zero_add] at he
  have hs : 0 ≤ Real.sqrt X * Real.log X :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hX)
  have htri := abs_sub_le (primeProgressionTheta q a X) (residuePsi q a X)
    (thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
      (pageBeta (actualLocalZero q)) X)
  rw [abs_sub_comm (primeProgressionTheta q a X) (residuePsi q a X)] at htri
  have hm := hmain q hq a ha
  nlinarith

theorem actual_theta_bounded_range : ∃ D : ℝ, 0 < D ∧
    ∀ (q a : ℕ) (X L : ℝ), 1 ≤ q → 1 ≤ X → X ≤ L →
      |primeProgressionTheta q a X - thetaMainTerm q.totient
        (pageCoefficient (actualLocalZero q) a) (pageBeta (actualLocalZero q)) X| ≤
          (2 * Real.log L + D) * X := by
  obtain ⟨D, hD, hmain⟩ := canonical_theta_sqrt_bound
  refine ⟨D, hD, ?_⟩
  intro q a X L hq hX hXL
  have hXp : 0 ≤ X := by linarith
  have hqp : 0 < q := by omega
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hroot : 1 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by simpa using hqR)
  have hm := (hmain q a X hqp hX).trans
    (div_le_self (show 0 ≤ D * X by positivity) hroot)
  have hcount := residuePsi_counting_bound q a X hqp hX
  have hlog : Real.log X ≤ Real.log L := Real.log_le_log (by linarith) hXL
  have hdiv : X / q ≤ X := div_le_self hXp hqR
  have hb : residuePsi q a X ≤ 2 * X * Real.log L := by
    calc
      _ ≤ (X / q + 1) * Real.log X := hcount
      _ ≤ (2 * X) * Real.log L := mul_le_mul (by linarith) hlog
        (Real.log_nonneg hX) (by positivity)
  have hp := primeProgressionTheta_bounds q a X
  have ht := abs_sub (primeProgressionTheta q a X)
    (thetaMainTerm q.totient (pageCoefficient (actualLocalZero q) a)
      (pageBeta (actualLocalZero q)) X)
  rw [abs_of_nonneg hp.1] at ht
  nlinarith


theorem actualProgressionTheta : ActualProgressionTheta := by
  obtain ⟨c, C, hc, hC, hbound⟩ := actual_theta_eventual_bound
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp hbound
  obtain ⟨D, hD, hsmall⟩ := actual_theta_bounded_range
  let L := max 2 X0
  let K := 2 * Real.log L + D
  let B := C + K * Real.exp (c * Real.sqrt (Real.log L))
  have hL : 2 ≤ L := le_max_left _ _
  have hK : 0 ≤ K := by
    have hl : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    dsimp [K]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨c, B, hc, hB, ?_⟩
  intro q hq a ha X hX
  have hXp : 0 ≤ X := by linarith
  by_cases hlarge : X0 ≤ X
  · exact (hX0 X hlarge q hq a ha).trans (by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hXp
      exact le_add_of_nonneg_right (mul_nonneg hK (Real.exp_nonneg _)))
  · have hXL : X ≤ L := (le_of_not_ge hlarge).trans (le_max_right _ _)
    have hsmall' := hsmall q a X L hq (by linarith) hXL
    have hy : Real.sqrt (Real.log X) ≤ Real.sqrt (Real.log L) :=
      Real.sqrt_le_sqrt (Real.log_le_log (by linarith) hXL)
    have he : 1 ≤ Real.exp (c * Real.sqrt (Real.log L)) *
        Real.exp (-c * Real.sqrt (Real.log X)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith
    have hrate : K ≤ B * Real.exp (-c * Real.sqrt (Real.log X)) := by
      calc
        K = K * 1 := (mul_one _).symm
        _ ≤ K * (Real.exp (c * Real.sqrt (Real.log L)) *
            Real.exp (-c * Real.sqrt (Real.log X))) := mul_le_mul_of_nonneg_left he hK
        _ = (K * Real.exp (c * Real.sqrt (Real.log L))) *
            Real.exp (-c * Real.sqrt (Real.log X)) := (mul_assoc _ _ _).symm
        _ ≤ B * Real.exp (-c * Real.sqrt (Real.log X)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          dsimp [B]
          linarith
    exact hsmall'.trans (by
      have hh := mul_le_mul_of_nonneg_right hrate hXp
      simpa only [K, mul_right_comm] using hh)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityBlockCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem density_weighted_sum_norm_sq {ι : Type*} (S : Finset ι)
    (f : ι → ℂ) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) :
    ‖∑ i ∈ S, f i‖ ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, ‖f i‖ ^ 2 / w i := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i hi => (hw i hi).le) (fun i hi => div_nonneg (sq_nonneg _) (hw i hi).le)
  intro i hi
  rw [mul_div_cancel₀ _ (hw i hi).ne']

 theorem density_weighted_block_mean {α ι : Type*} (F : Finset α) (S : Finset ι)
    (f : α → ι → ℝ → ℂ) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i) (T : ℝ)
    (hf : ∀ χ ∈ F, ∀ i ∈ S, ContinuousOn (f χ i) (Icc (-T) T)) :
    (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖∑ i ∈ S, f χ i t‖ ^ 2) ≤
      (∑ i ∈ S, w i) * ∑ i ∈ S,
        (∑ χ ∈ F, ∫ t in Icc (-T) T, ‖f χ i t‖ ^ 2) / w i := by
  have hi (χ : α) (hχ : χ ∈ F) (i : ι) (hi : i ∈ S) :
      Integrable (fun t => ‖f χ i t‖ ^ 2 / w i) (volume.restrict (Icc (-T) T)) :=
    (((hf χ hχ i hi).norm.pow 2).div_const _).integrableOn_Icc
  calc
    _ ≤ ∑ χ ∈ F, ∫ t in Icc (-T) T,
        (∑ i ∈ S, w i) * ∑ i ∈ S, ‖f χ i t‖ ^ 2 / w i := by
      apply Finset.sum_le_sum
      intro χ hχ
      apply integral_mono
      · exact ((continuousOn_finsetSum S (fun i hi => hf χ hχ i hi)).norm.pow 2).integrableOn_Icc
      · exact (integrable_finsetSum S (fun i hi' => hi χ hχ i hi')).const_mul _
      · intro t
        exact density_weighted_sum_norm_sq S (fun i => f χ i t) w hw
    _ = _ := by
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ χ ∈ F, ∑ i ∈ S, ∫ t in Icc (-T) T, ‖f χ i t‖ ^ 2 / w i := by
          apply Finset.sum_congr rfl
          intro χ hχ
          exact integral_finsetSum S (fun i hi' => hi χ hχ i hi')
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [integral_div, Finset.sum_div]

end Ostmann

end OAI

end
