import Mathlib
import Conjectures.Goldbach.GrhProgressionError

namespace EhSharpBound
open Finset Filter GoldbachProgression GoldbachSmoothing
open scoped Classical

-- Unsmoothing as in GoldbachProgression.progressionBound_of_smoothedTwistedBound.
lemma integer_bound (h : Goldbach.GRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X : ℕ),
      2 ≤ X → ‖twistedVonMangoldt χ X - principalMainTerm χ X‖ ≤
        C * Real.sqrt X * Real.log (2 * (q:ℝ) * (X:ℝ)) ^ 2 := by
  have hSmoothed := Goldbach.uniform_smoothed_dirichlet_estimate h
  obtain ⟨D, hD, hEstimate⟩ := hSmoothed
  refine ⟨D + 2, by linarith, ?_⟩
  intro q _ χ X hX
  let h := Real.sqrt (X : ℝ)
  let L := Real.log (2 * (q : ℝ) * (X : ℝ))
  let A : ℂ := ∑' n, twistedCoefficient χ n * cutoff (X : ℝ) h n
  let M : ℂ := Goldbach.principalFlag χ * kernel (X : ℝ) h 1
  let S : ℂ := twistedVonMangoldt χ X
  let P : ℂ := principalMainTerm χ X
  have hXR : 2 ≤ (X : ℝ) := by exact_mod_cast hX
  have hqR : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have hh : 0 < h := Real.sqrt_pos.2 (by linarith)
  have hArg : 2 * (X : ℝ) ≤ 2 * (q : ℝ) * (X : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hL : 1 ≤ L := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num)
      ((by linarith : (4 : ℝ) ≤ 2 * (X : ℝ)).trans hArg))
  have hLsq : L ≤ L ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL) (sub_nonneg.mpr hL)]
  have hXS : ‖S - A‖ ≤ h * L ^ 2 := by
    calc
      ‖S - A‖ = ‖A - S‖ := norm_sub_rev _ _
      _ ≤ h * Real.log (2 * (X : ℝ)) := norm_twisted_smoothing_error χ X hX
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by linarith) hArg).trans hLsq) hh.le
  have hAM : ‖A - M‖ ≤ D * h * L ^ 2 := hEstimate q χ X hX
  have hP : P = Goldbach.principalFlag χ * (X : ℂ) := by
    by_cases hχ : χ = 1 <;> simp [P, principalMainTerm, Goldbach.principalFlag, hχ]
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hKernel : kernel (X : ℝ) h 1 - (X : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    simp only [kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hHalf : 0 ≤ h / 2 := div_nonneg hh.le (by norm_num)
  have hMP : ‖M - P‖ ≤ h * L ^ 2 := by
    change ‖Goldbach.principalFlag χ * kernel (X : ℝ) h 1 - P‖ ≤ _
    rw [hP, ← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hHalf]
    calc
      _ ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hFlag hHalf
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L ^ 2 := mul_le_mul_of_nonneg_left (hL.trans hLsq) hh.le
  change ‖S - P‖ ≤ (D + 2) * h * L ^ 2
  calc
    ‖S - P‖ ≤ ‖S - A‖ + ‖A - P‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖S - A‖ + (‖A - M‖ + ‖M - P‖) :=
      (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ h * L ^ 2 + (D * h * L ^ 2 + h * L ^ 2) :=
      (add_le_add hXS (add_le_add hAM hMP))
    _ = _ := by ring

open DirichletCharacter

-- Remove the Euler factors at the imprimitive level before reflecting the zero.
lemma line (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → LFunction χ s ≠ 0) : Goldbach.GRH := by
  intro N _ χ s hs ht hz
  have ne : s ≠ 1 := fun e => by simp [e] at ht
  refine le_antisymm (le_of_not_gt fun hu => h N χ s hu (Or.inr ne) hz) ?_
  by_contra! hu
  let ψ := χ.primitiveCharacter
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have he : ∏ p ∈ N.primeFactors, (1 - ψ p * (p:ℂ) ^ (-s)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
    have hh : ‖ψ p * (p:ℂ) ^ (-s)‖ < 1 := by
      rw [norm_mul,Complex.norm_natCast_cpow_of_pos (by omega),Complex.neg_re]
      exact (mul_le_of_le_one_left (by positivity) (ψ.norm_le_one _)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1) (by linarith))
    intro e
    rw [← sub_eq_zero.mp e,norm_one] at hh
    exact lt_irrefl _ hh
  have hψ : LFunction ψ s = 0 := by
    have hχ : changeLevel χ.conductor_dvd_level ψ = χ := χ.changeLevel_primitiveCharacter
    have eq := LFunction_changeLevel χ.conductor_dvd_level ψ (Or.inr ne)
    rw [hχ,hz] at eq
    exact (mul_eq_zero.mp eq.symm).resolve_right he
  have hγ : ψ.gammaFactor s ≠ 0 := by
    rcases ψ.even_or_odd with h'|h' <;> rw [h'.gammaFactor_def]
    · exact Complex.Gammaℝ_ne_zero_of_re_pos hs
    · apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re,Complex.one_re]
      linarith
  have h0 : s ≠ 0 := fun e => by simp [e] at hs
  rw [LFunction_eq_completed_div_gammaFactor ψ s (Or.inl h0)] at hψ
  have hc := (div_eq_zero_iff.mp hψ).resolve_right hγ
  have hp : IsPrimitive ψ⁻¹ := ψ.conductor_inv.trans χ.primitiveCharacter_isPrimitive
  apply h χ.conductor ψ⁻¹ (1-s) (by rw [Complex.sub_re,Complex.one_re]; linarith)
    (Or.inr (by simpa using h0))
  rw [LFunction_eq_completed_div_gammaFactor _ _ (Or.inl (sub_ne_zero.mpr ne.symm)),
    hp.completedLFunction_one_sub, inv_inv, hc, mul_zero, zero_div]

lemma sharp_sum (q X : ℕ) (χ : DirichletCharacter ℂ q) :
    (∑ n ∈ Ioc 0 X, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) =
      twistedVonMangoldt χ X := by
  have hr : range (X+1) = insert 0 (Ioc 0 X) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  rw [twistedVonMangoldt,hr,sum_insert (by simp),show ArithmeticFunction.vonMangoldt 0 = 0 by simp,Complex.ofReal_zero,mul_zero,zero_add]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma change_main (x : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hx : 0 ≤ x) :
    ‖principalMainTerm χ ⌊x⌋₊ - (if χ = 1 then (x:ℂ) else 0)‖ ≤ 1 := by
  by_cases hχ : χ = 1
  · simp only [principalMainTerm,hχ,ite_true]
    rw [← Complex.ofReal_natCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (Nat.floor_le hx))]
    linarith [Nat.lt_floor_add_one x]
  · simp [principalMainTerm,hχ]

lemma log_bound (x : ℝ) (q X : ℕ) [NeZero q] (hq : (q:ℝ) ≤ x)
    (hX : 2 ≤ X) (hx : (X:ℝ) ≤ x) :
    Real.log (2 * (q:ℝ) * (X:ℝ)) ^ 2 ≤ (3 * Real.log x) ^ 2 := by
  have hX' : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < x := by linarith
  have hlow : (1:ℝ) ≤ 2 * (q:ℝ) * (X:ℝ) := by
    apply one_le_mul_of_one_le_of_one_le <;> linarith
  refine pow_le_pow_left₀ (Real.log_nonneg hlow) ?_ 2
  have ht : 2 * (q:ℝ) * (X:ℝ) ≤ x ^ 3 := by
    rw [show x ^ 3 = x * x * x by ring]
    exact mul_le_mul (mul_le_mul (by linarith) hq (by positivity) hp.le) hx
      (by positivity) (by positivity)
  have h := Real.log_le_log (by linarith) ht
  rw [Real.log_pow] at h
  norm_num at h
  exact h

end EhSharpBound

theorem Conjectures.EhMomentFrontier.EhR4G0 : (by
  classical
  exact (∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (q : ℕ) [NeZero q], (q : ℝ) ≤ x →
        ∀ χ : DirichletCharacter ℂ q,
          ‖(∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) -
            (if χ = 1 then (x : ℂ) else 0)‖ ≤
            C * Real.sqrt x * Real.log x ^ 2) := by
  classical
  intro h
  obtain ⟨C,hC,hU⟩ := EhSharpBound.integer_bound (EhSharpBound.line h)
  refine ⟨9*C+1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2:ℝ), Filter.eventually_ge_atTop (Real.exp 1)]
    with x hx hexp
  intro q _ hq χ
  have hp : 0 < x := by linarith
  have hX : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hp.le).mpr (by norm_num; exact hx)
  have hle := Nat.floor_le hp.le
  have hlog : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hexp
  have hlarge : 1 ≤ Real.sqrt x * Real.log x ^ 2 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith)) (one_le_pow₀ hlog)
  rw [EhSharpBound.sharp_sum q ⌊x⌋₊ χ]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (GoldbachProgression.principalMainTerm χ ⌊x⌋₊) _).trans ?_
  refine (add_le_add (hU q χ _ hX) (EhSharpBound.change_main x q χ hp.le)).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) hC.le
  have h2 := EhSharpBound.log_bound x q _ hq hX hle
  refine (add_le_add (mul_le_mul h1 h2 (by positivity) (by positivity)) hlarge).trans ?_
  exact le_of_eq (by ring)
