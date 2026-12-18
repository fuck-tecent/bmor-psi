import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PivotLossBudget
import Mathlib.Analysis.InnerProductSpace.PiL2
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSetDivisorSum
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Finset.Basic
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HarmonicInitialStatistic
import Mathlib.Analysis.MeanInequalitiesPow
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimeSubsetProducts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Data.Finset.Sort

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/OrientedAutocorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem additiveAutocorrelation_const_mul {p : ℕ} [NeZero p]
    (c : ℂ) (f : ZMod p → ℂ) (d : ZMod p) :
    additiveAutocorrelation (fun x => c * f x) d =
      (‖c‖ ^ 2 : ℝ) * additiveAutocorrelation f d := by
  simp only [additiveAutocorrelation, map_mul]
  calc
    _ = (c * conj c) * ((p : ℂ)⁻¹ * ∑ x : ZMod p, f x * conj (f (x - d))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [Complex.mul_conj']; push_cast; ring

theorem additiveAutocorrelation_unit_mul {p : ℕ} [Fact p.Prime]
    (f : ZMod p → ℂ) (u : (ZMod p)ˣ) (d : ZMod p) :
    additiveAutocorrelation (fun x => f ((u : ZMod p) * x)) d =
      additiveAutocorrelation f ((u : ZMod p) * d) := by
  unfold additiveAutocorrelation
  congr 1
  calc
    _ = ∑ x : ZMod p, f ((u : ZMod p) * x) *
        conj (f ((u : ZMod p) * x - (u : ZMod p) * d)) := by
      simp only [mul_sub]
    _ = _ := (Equiv.mulLeft₀ (u : ZMod p) (Units.ne_zero u)).bijective.sum_comp
      (fun x => f x * conj (f (x - (u : ZMod p) * d)))

theorem characterTwist_unit_mul {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ) (x : ZMod p) :
    characterTwist (fun y => g ((u : ZMod p) * y)) χ x =
      χ u * characterTwist g χ ((u : ZMod p) * x) := by
  have hc : χ u * conj (χ u) = 1 := by
    rw [Complex.mul_conj', norm_mulChar_unit χ u]
    norm_num
  simp only [characterTwist, map_mul]
  calc
    _ = (χ u * conj (χ u)) * (g ((u : ZMod p) * x) * conj (χ x)) := by rw [hc, one_mul]
    _ = _ := by ring

theorem pairAutocorrelation_unit_mul {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (χ : MulChar (ZMod p) ℂ) (u : (ZMod p)ˣ) (d : ZMod p) :
    pairAutocorrelation (fun y => g ((u : ZMod p) * y)) χ d =
      pairAutocorrelation g χ ((u : ZMod p) * d) := by
  have hfun : characterTwist (fun y => g ((u : ZMod p) * y)) χ =
      (fun x => χ u * characterTwist g χ ((u : ZMod p) * x)) :=
    funext (characterTwist_unit_mul g χ u)
  unfold pairAutocorrelation
  rw [hfun, additiveAutocorrelation_const_mul, norm_mulChar_unit χ u]
  simp only [one_pow, Complex.ofReal_one, one_mul, additiveAutocorrelation_unit_mul]

theorem uniform_mellin_bound_scaled {p : ℕ} [Fact p.Prime]
    (g : ZMod p → ℂ) (hg : g 0 = 0)
    (henergy : (∑ x : ZMod p, ‖g x‖ ^ 2) ≤ (p : ℝ))
    (ε : ℝ) (hε : MixedFourierBound g ε)
    (u : (ZMod p)ˣ) (η : MulChar (ZMod p) ℂ) (a : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ,
      ‖additiveFourier (fun d => pairAutocorrelation g χ ((u : ZMod p) * d) * χ d * η d) a‖ ^ 2) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) * (ε ^ 4 + Real.sqrt (3 / (p : ℝ))) := by
  have hzero : g ((u : ZMod p) * 0) = 0 := by simpa only [mul_zero] using hg
  have hen : (∑ x : ZMod p, ‖g ((u : ZMod p) * x)‖ ^ 2) ≤ (p : ℝ) := by
    rw [unit_mul_energy]
    exact henergy
  simpa only [pairAutocorrelation_unit_mul] using
    uniform_mellin_bound_of_fourier_bound (fun x => g ((u : ZMod p) * x)) hzero hen ε
      (hε.unit_mul u) η a

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteMatrixDuality.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Matrix
open scoped BigOperators

 theorem finite_complex_cauchy_schwarz {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i, ‖u i‖ ^ 2) * ∑ i, ‖v i‖ ^ 2 := by
  let U : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm u
  let V : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm v
  have hi : inner ℂ U V = star u ⬝ᵥ v := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    exact dotProduct_comm _ _
  have hh := pow_le_pow_left₀ (norm_nonneg (inner ℂ U V)) (norm_inner_le_norm U V) 2
  rw [hi, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hh
  exact hh

 theorem finite_matrix_duality {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : Matrix ι κ ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hdual : ∀ b : ι → ℂ, (∑ j, ‖(Fᴴ *ᵥ b) j‖ ^ 2) ≤ K * ∑ i, ‖b i‖ ^ 2)
    (c : κ → ℂ) :
    (∑ i, ‖(F *ᵥ c) i‖ ^ 2) ≤ K * ∑ j, ‖c j‖ ^ 2 := by
  let b := F *ᵥ c
  have hE : 0 ≤ ∑ i, ‖b i‖ ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hC : 0 ≤ ∑ j, ‖c j‖ ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
  by_cases hzero : (∑ i, ‖b i‖ ^ 2) = 0
  · change (∑ i, ‖b i‖ ^ 2) ≤ _
    rw [hzero]
    exact mul_nonneg hK hC
  have hEpos : 0 < ∑ i, ‖b i‖ ^ 2 := lt_of_le_of_ne hE (Ne.symm hzero)
  have hid : star (Fᴴ *ᵥ b) ⬝ᵥ c = star b ⬝ᵥ b := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hcauchy := finite_complex_cauchy_schwarz (Fᴴ *ᵥ b) c
  rw [hid, complex_self_quadratic, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hE] at hcauchy
  have hmul := mul_le_mul_of_nonneg_right (hdual b) hC
  change (∑ i, ‖b i‖ ^ 2) ≤ _
  have hh : (∑ i, ‖b i‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) ≤
      (K * ∑ j, ‖c j‖ ^ 2) * (∑ i, ‖b i‖ ^ 2) := by nlinarith
  exact (mul_le_mul_iff_left₀ hEpos).mp hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/DivisorReciprocalMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem sum_reciprocal_sqrt_divisors (Q : Finset ℕ) :
    (∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹) =
      ∏ p ∈ Q, (1 + (Real.sqrt (p : ℝ))⁻¹) := by
  rw [Finset.prod_one_add]
  apply Finset.sum_congr rfl
  intro V _
  have he : (V.toList.prod : ℝ) = ∏ p ∈ V, (p : ℝ) := by simp
  rw [he, Real.sqrt_prod V (fun p _ => Nat.cast_nonneg p), Finset.prod_inv_distrib]

theorem reciprocal_sqrt_divisor_mass_le (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, 1000000 ≤ p) :
    (∑ V ∈ Q.powerset, (Real.sqrt (V.toList.prod : ℝ))⁻¹) ≤
      Real.exp ((Q.card : ℝ) / 1000) := by
  rw [sum_reciprocal_sqrt_divisors]
  calc
    _ ≤ ∏ _p ∈ Q, Real.exp (1 / 1000 : ℝ) := by
      apply Finset.prod_le_prod₀
      · intro p _; positivity
      · intro p hp
        have hs : (1000 : ℝ) ≤ Real.sqrt (p : ℝ) := by
          apply Real.le_sqrt_of_sq_le
          exact_mod_cast hQ p hp
        have hi : (Real.sqrt (p : ℝ))⁻¹ ≤ (1 / 1000 : ℝ) := by
          simpa only [one_div] using (inv_anti₀ (by norm_num : (0 : ℝ) < 1000) hs)
        have he := Real.add_one_le_exp (1 / 1000 : ℝ)
        linarith
    _ = _ := by rw [Finset.prod_const, ← Real.exp_nat_mul]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/MertensPrimeBands.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

def MertensEstimate (C : ℝ) : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → |(∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / p) - Real.log Q| ≤ C

theorem MertensEstimate.lower {C : ℝ} (h : MertensEstimate C) : MertensLowerBound C := by
  intro Q hQ
  have hh := (abs_le.mp (h Q hQ)).1
  linarith

theorem MertensEstimate.upper {C : ℝ} (h : MertensEstimate C) (Q : ℕ) (hQ : 1 ≤ Q) :
    (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / p) ≤ Real.log Q + C := by
  have hh := (abs_le.mp (h Q hQ)).2
  linarith

noncomputable def logPrimeBand (T : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊Real.exp (2 * T)⌋₊ \ Nat.primesLE ⌊Real.exp T⌋₊

theorem floor_exp_log_bounds (T : ℝ) (hT : 1 ≤ T) :
    1 ≤ ⌊Real.exp T⌋₊ ∧ T - Real.log 2 ≤ Real.log (⌊Real.exp T⌋₊ : ℝ) ∧
      Real.log (⌊Real.exp T⌋₊ : ℝ) ≤ T := by
  have he : 2 ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
  have hfloor : (1 : ℕ) ≤ ⌊Real.exp T⌋₊ :=
    (Nat.one_le_floor_iff _).mpr (by linarith)
  have hfp : (0 : ℝ) < ⌊Real.exp T⌋₊ := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) hfloor)
  have hhalf : Real.exp T / 2 ≤ (⌊Real.exp T⌋₊ : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp T)
    linarith
  have hlo := Real.log_le_log (show 0 < Real.exp T / 2 by positivity) hhalf
  rw [Real.log_div (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hlo
  have hhi := Real.log_le_log hfp (Nat.floor_le (Real.exp_nonneg T))
  rw [Real.log_exp] at hhi
  exact ⟨hfloor, hlo, hhi⟩

theorem logPrimeBand_mem {T : ℝ} {p : ℕ} (hp : p ∈ logPrimeBand T) :
    p.Prime ∧ T < Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ 2 * T := by
  obtain ⟨hhi, hlo⟩ := Finset.mem_sdiff.mp hp
  have hprime := Nat.prime_of_mem_primesLE hhi
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
  have hlo' : ⌊Real.exp T⌋₊ < p := by
    by_contra hn
    exact hlo (Nat.mem_primesLE.mpr ⟨Nat.le_of_not_gt hn, hprime⟩)
  have hloR : Real.exp T < (p : ℝ) := (Nat.floor_lt (Real.exp_nonneg _)).mp hlo'
  have hhiR : (p : ℝ) ≤ Real.exp (2 * T) :=
    (by exact_mod_cast Nat.le_of_mem_primesLE hhi : (p : ℝ) ≤ ⌊Real.exp (2 * T)⌋₊).trans
      (Nat.floor_le (Real.exp_nonneg _))
  exact ⟨hprime, (Real.lt_log_iff_exp_lt hp0).mpr hloR,
    (Real.log_le_iff_le_exp hp0).mpr hhiR⟩

theorem logPrimeBand_weight_bounds (T C : ℝ) (hT : 1 ≤ T) (hM : MertensEstimate C) :
    T - Real.log 2 - 2 * C ≤ (∑ p ∈ logPrimeBand T, Real.log (p : ℝ) / p) ∧
      (∑ p ∈ logPrimeBand T, Real.log (p : ℝ) / p) ≤ T + Real.log 2 + 2 * C := by
  have hT0 : 0 ≤ T := by linarith
  have hlo := floor_exp_log_bounds T hT
  have hhi := floor_exp_log_bounds (2 * T) (by linarith)
  have hsub : Nat.primesLE ⌊Real.exp T⌋₊ ⊆ Nat.primesLE ⌊Real.exp (2 * T)⌋₊ := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans
      (Nat.floor_mono (Real.exp_le_exp.mpr (by linarith))), Nat.prime_of_mem_primesLE hp⟩
  rw [logPrimeBand, Finset.sum_sdiff_eq_sub hsub]
  constructor
  · have h1 := hM.lower _ hhi.1
    have h2 := hM.upper _ hlo.1
    linarith [hhi.2.1, hlo.2.2]
  · have h1 := hM.upper _ hhi.1
    have h2 := hM.lower _ hlo.1
    linarith [hhi.2.2, hlo.2.1]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/PrimeReciprocalLogBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

noncomputable def primeReciprocalLogSum (Q : ℕ) : ℝ :=
  ∑ p ∈ Nat.primesLE Q, 1 / ((p : ℝ) * Real.log p)

noncomputable def primeReciprocalLogConstant (C : ℝ) : ℝ :=
  primeReciprocalLogSum ⌊Real.exp 1⌋₊ + 2 * (1 + Real.log 2 + 2 * max C 0)

theorem primeReciprocalLogBand_le {C : ℝ} (hM : MertensEstimate C)
    (T : ℝ) (hT : 1 ≤ T) :
    (∑ p ∈ logPrimeBand T, 1 / ((p : ℝ) * Real.log p)) ≤
      (1 + Real.log 2 + 2 * max C 0) / T := by
  have hT0 : 0 < T := by linarith
  have hpoint (p) (hp : p ∈ logPrimeBand T) :
      1 / ((p : ℝ) * Real.log p) ≤ (Real.log p / p) / T ^ 2 := by
    obtain ⟨hprime, hlo, _⟩ := logPrimeBand_mem hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hl0 : 0 < Real.log (p : ℝ) := hT0.trans hlo
    calc
      _ = (Real.log p / p) / (Real.log p) ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (div_nonneg hl0.le hp0.le)
        (sq_pos_of_pos hT0) ((sq_le_sq₀ hT0.le hl0.le).mpr hlo.le)
  have hweight := (logPrimeBand_weight_bounds T C hT hM).2
  have hD : 0 ≤ Real.log 2 + 2 * max C 0 := by
    positivity
  calc
    _ ≤ ∑ p ∈ logPrimeBand T, (Real.log p / p) / T ^ 2 :=
      Finset.sum_le_sum hpoint
    _ = (∑ p ∈ logPrimeBand T, Real.log p / p) / T ^ 2 := (Finset.sum_div ..).symm
    _ ≤ (T + Real.log 2 + 2 * max C 0) / T ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      linarith [le_max_left C 0]
    _ ≤ _ := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hT0) hT0).mpr
      have hh := mul_le_mul_of_nonneg_left hT hD
      nlinarith

theorem primeReciprocalLogSum_mono : Monotone primeReciprocalLogSum := by
  intro Q R hQR
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans hQR,
      Nat.prime_of_mem_primesLE hp⟩
  · intro p _ _
    exact one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))

theorem primeReciprocalLogSum_power_budget {C : ℝ} (hM : MertensEstimate C) (N : ℕ) :
    primeReciprocalLogSum ⌊Real.exp ((2 : ℝ) ^ N)⌋₊ ≤
      primeReciprocalLogSum ⌊Real.exp 1⌋₊ +
        (1 + Real.log 2 + 2 * max C 0) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hT : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
    have hnest : Nat.primesLE ⌊Real.exp ((2 : ℝ) ^ N)⌋₊ ⊆
        Nat.primesLE ⌊Real.exp (2 * (2 : ℝ) ^ N)⌋₊ := by
      intro p hp
      refine Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans ?_, Nat.prime_of_mem_primesLE hp⟩
      apply Nat.floor_mono
      apply Real.exp_le_exp.mpr
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) N]
    have hb := primeReciprocalLogBand_le hM ((2 : ℝ) ^ N) hT
    rw [logPrimeBand, Finset.sum_sdiff_eq_sub hnest] at hb
    change primeReciprocalLogSum ⌊Real.exp (2 * (2 : ℝ) ^ N)⌋₊ -
      primeReciprocalLogSum ⌊Real.exp ((2 : ℝ) ^ N)⌋₊ ≤ _ at hb
    have he : (1 + Real.log 2 + 2 * max C 0) / (2 : ℝ) ^ N =
        (1 + Real.log 2 + 2 * max C 0) * (1 / 2 : ℝ) ^ N := by
      rw [one_div_pow, div_eq_mul_inv, one_div]
    rw [he] at hb
    rw [Finset.sum_range_succ, pow_succ]
    rw [mul_comm ((2 : ℝ) ^ N) 2]
    nlinarith

theorem primeReciprocalLogSum_uniform {C : ℝ} (hM : MertensEstimate C) (Q : ℕ) :
    primeReciprocalLogSum Q ≤ primeReciprocalLogConstant C := by
  have hQ : Q ≤ ⌊Real.exp ((2 : ℝ) ^ Q)⌋₊ := by
    apply Nat.le_floor
    have hn : Q ≤ 2 ^ Q := (Nat.lt_two_pow_self (n := Q)).le
    have hr : (Q : ℝ) ≤ (2 : ℝ) ^ Q := by exact_mod_cast hn
    linarith [Real.add_one_le_exp ((2 : ℝ) ^ Q)]
  have hgeom : (∑ j ∈ Finset.range Q, (1 / 2 : ℝ) ^ j) ≤ 2 := by
    have hh := geom_sum_mul_neg (1 / 2 : ℝ) Q
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) Q]
  have hA : 0 ≤ 1 + Real.log 2 + 2 * max C 0 := by positivity
  exact (primeReciprocalLogSum_mono hQ).trans
    ((primeReciprocalLogSum_power_budget hM Q).trans (by
      unfold primeReciprocalLogConstant
      nlinarith))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteLayercake.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical


theorem finite_level_sum_norm_bound {A : Type*} (S : Finset A)
    (r : A → ℝ) (c : A → ℂ) (M δ : ℝ)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hr : ∀ a ∈ S, 0 ≤ r a ∧ r a ≤ M)
    (hlevel : ∀ t : ℝ, 0 < t → ‖∑ a ∈ S, if t ≤ r a then c a else 0‖ ≤ δ) :
    ‖∑ a ∈ S, (r a : ℂ) * c a‖ ≤ M * δ := by
  revert r M
  refine Finset.strongInductionOn S ?_
  intro S ih r M hM hr hlevel
  by_cases hS : S.Nonempty
  · obtain ⟨a, ha, hmin⟩ := S.exists_min_image r hS
    let m := r a
    have hm : 0 ≤ m := (hr a ha).1
    have hmM : m ≤ M := (hr a ha).2
    have herase : S.erase a ⊂ S := Finset.erase_ssubset ha
    have hr' : ∀ x ∈ S.erase a, 0 ≤ r x - m ∧ r x - m ≤ M - m := by
      intro x hx
      have hxS := Finset.mem_of_mem_erase hx
      exact ⟨sub_nonneg.mpr (hmin x hxS), sub_le_sub_right (hr x hxS).2 m⟩
    have hlevel' (t : ℝ) (ht : 0 < t) :
        ‖∑ x ∈ S.erase a, if t ≤ r x - m then c x else 0‖ ≤ δ := by
      have he : (∑ x ∈ S.erase a, if t ≤ r x - m then c x else 0) =
          ∑ x ∈ S, if t + m ≤ r x then c x else 0 := by
        rw [Finset.sum_erase_eq_sub ha]
        have heq (x : A) : (t ≤ r x - m) = (t + m ≤ r x) := propext (le_sub_iff_add_le)
        simp only [heq]
        have hno : ¬t + m ≤ r a := by dsimp [m]; linarith
        simp only [hno, ite_false, sub_zero]
      rw [he]
      exact hlevel (t + m) (add_pos_of_pos_of_nonneg ht hm)
    have hrest := ih (S.erase a) herase (fun x => r x - m) (M - m)
      (sub_nonneg.mpr hmM) hr' hlevel'
    have hfirst : ‖(m : ℂ) * ∑ x ∈ S, c x‖ ≤ m * δ := by
      by_cases hm0 : m = 0
      · simp only [hm0, Complex.ofReal_zero, zero_mul, norm_zero, le_refl]
      · have hmp : 0 < m := lt_of_le_of_ne hm (Ne.symm hm0)
        have he : (∑ x ∈ S, if m ≤ r x then c x else 0) = ∑ x ∈ S, c x := by
          apply Finset.sum_congr rfl
          intro x hx
          exact ite_eq_left (hmin x hx)
        have hh := hlevel m hmp
        rw [he] at hh
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm]
        exact mul_le_mul_of_nonneg_left hh hm
    have he : (∑ x ∈ S, (r x : ℂ) * c x) =
        (m : ℂ) * (∑ x ∈ S, c x) + ∑ x ∈ S.erase a, ((r x - m : ℝ) : ℂ) * c x := by
      rw [Finset.sum_erase_eq_sub ha]
      simp only [show r a - m = 0 from sub_self _, Complex.ofReal_zero, zero_mul, sub_zero,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      ring
    rw [he]
    calc
      _ ≤ ‖(m : ℂ) * ∑ x ∈ S, c x‖ + ‖∑ x ∈ S.erase a, ((r x - m : ℝ) : ℂ) * c x‖ := norm_add_le _ _
      _ ≤ m * δ + (M - m) * δ := add_le_add hfirst hrest
      _ = M * δ := by ring
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simpa only [Finset.sum_empty, norm_zero] using mul_nonneg hM hδ


theorem finite_product_ratio_norm_bound {A : Type*} (S : Finset A)
    (H : A → ℝ) (c : A → ℂ) (X δ : ℝ) (hX : 0 < X) (hδ : 0 ≤ δ)
    (hH : ∀ a ∈ S, X ≤ H a)
    (hcut : ∀ R : ℝ, ‖∑ a ∈ S, if H a ≤ R then c a else 0‖ ≤ δ) :
    ‖∑ a ∈ S, ((X / H a : ℝ) : ℂ) * c a‖ ≤ δ := by
  have hp (a) (ha : a ∈ S) : 0 < H a := hX.trans_le (hH a ha)
  have hr : ∀ a ∈ S, 0 ≤ X / H a ∧ X / H a ≤ 1 := by
    intro a ha
    exact ⟨div_nonneg hX.le (hp a ha).le, (div_le_one (hp a ha)).mpr (hH a ha)⟩
  have hl (t : ℝ) (ht : 0 < t) :
      ‖∑ a ∈ S, if t ≤ X / H a then c a else 0‖ ≤ δ := by
    have he : (∑ a ∈ S, if t ≤ X / H a then c a else 0) =
        ∑ a ∈ S, if H a ≤ X / t then c a else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      have hh : (t ≤ X / H a) = (H a ≤ X / t) := by
        apply propext
        rw [le_div_iff₀ (hp a ha), le_div_iff₀ ht, mul_comm t]
      simp only [hh]
    rw [he]
    exact hcut (X / t)
  simpa only [one_mul] using finite_level_sum_norm_bound S (fun a => X / H a) c 1 δ
    (by norm_num) hδ hr hl


theorem finite_product_ratio_norm_bound_on_support {A : Type*} (S : Finset A)
    (H : A → ℝ) (c : A → ℂ) (X δ : ℝ) (hX : 0 < X) (hδ : 0 ≤ δ)
    (hsupport : ∀ a ∈ S, c a ≠ 0 → X ≤ H a)
    (hcut : ∀ R : ℝ, ‖∑ a ∈ S, if H a ≤ R then c a else 0‖ ≤ δ) :
    ‖∑ a ∈ S, ((X / H a : ℝ) : ℂ) * c a‖ ≤ δ := by
  let S' := S.filter (fun a => X ≤ H a)
  have hz (a) (ha : a ∈ S) (hbad : ¬X ≤ H a) : c a = 0 := by
    by_contra hn
    exact hbad (hsupport a ha hn)
  have he (f : A → ℂ) : (∑ a ∈ S', f a * c a) = ∑ a ∈ S, f a * c a := by
    rw [show S' = S.filter (fun a => X ≤ H a) from rfl, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : X ≤ H a
    · simp only [hh, ite_true]
    · simp only [hh, ite_false, hz a ha hh, mul_zero]
  have hc (R : ℝ) : ‖∑ a ∈ S', if H a ≤ R then c a else 0‖ ≤ δ := by
    have he' : (∑ a ∈ S', if H a ≤ R then c a else 0) =
        ∑ a ∈ S, if H a ≤ R then c a else 0 := by
      simpa only [ite_mul, one_mul, zero_mul] using he (fun a => if H a ≤ R then 1 else 0)
    rw [he']
    exact hcut R
  rw [← he (fun a => ((X / H a : ℝ) : ℂ))]
  exact finite_product_ratio_norm_bound S' H c X δ hX hδ
    (fun _ ha => (Finset.mem_filter.mp ha).2) hc

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteMomentMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem finite_mean_le_of_moment {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    (B : ℝ) (m : ℕ) (hB : 0 ≤ B) (hm : 0 < m) (hf : ∀ i ∈ S, 0 ≤ f i)
    (h : (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ m) ≤ B ^ m) :
    (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i) ≤ B := by
  by_cases hS : S.Nonempty
  · have hcard : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hS
    have hw : (∑ _i ∈ S, (S.card : ℝ)⁻¹) = 1 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hcard.ne'
    have hj := Real.pow_arith_mean_le_arith_mean_pow S (fun _ => (S.card : ℝ)⁻¹) f
      (fun _ _ => inv_nonneg.mpr hcard.le) hw hf m
    simp only [← Finset.mul_sum] at hj
    exact (pow_le_pow_iff_left₀
      (mul_nonneg (inv_nonneg.mpr hcard.le) (Finset.sum_nonneg hf)) hB hm.ne').mp (hj.trans h)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simpa only [he, Finset.card_empty, Nat.cast_zero, inv_zero, Finset.sum_empty,
      mul_zero] using hB

theorem prime_product_mean_le_of_moment (P : Finset ℕ) (k m : ℕ)
    (f : ℕ → ℂ) (B : ℝ) (hP : ∀ p ∈ P, p.Prime) (hB : 0 ≤ B) (hm : 0 < m)
    (h : (P.card.choose k : ℝ)⁻¹ * (∑ n ∈ primeSubsetProducts P k, ‖f n‖ ^ m) ≤ B ^ m) :
    (P.card.choose k : ℝ)⁻¹ * (∑ n ∈ primeSubsetProducts P k, ‖f n‖) ≤ B := by
  rw [← primeSubsetProducts_card P k hP] at h ⊢
  exact finite_mean_le_of_moment _ _ B m hB hm (fun _ _ => norm_nonneg _) h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteWitnessProbability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem finite_second_mean_le_of_even_moment {ι : Type*} (S : Finset ι)
    (f : ι → ℝ) (B : ℝ) (l : ℕ) (hl : 0 < l)
    (hm : (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ (2 * l)) ≤ B ^ (2 * l)) :
    (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2) ≤ B ^ 2 := by
  apply finite_mean_le_of_moment S (fun i => f i ^ 2) (B ^ 2) l (sq_nonneg B) hl
    (fun i _ => sq_nonneg (f i))
  simpa only [pow_mul] using hm

theorem finite_event_second_moment {ι : Type*} (S E : Finset ι) (hES : E ⊆ S)
    (f : ι → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hfirst : A ≤ (S.card : ℝ)⁻¹ * (∑ i ∈ E, f i))
    (hsecond : (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2) ≤ B ^ 2) :
    A ^ 2 ≤ ((S.card : ℝ)⁻¹ * E.card) * B ^ 2 := by
  have hμ : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hcs : (∑ i ∈ E, f i) ^ 2 ≤ (E.card : ℝ) * (∑ i ∈ E, f i ^ 2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq E (fun _ => (1 : ℝ)) f)
  have hsums : (∑ i ∈ E, f i ^ 2) ≤ ∑ i ∈ S, f i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hES (fun i _ _ => sq_nonneg (f i))
  calc
    A ^ 2 ≤ ((S.card : ℝ)⁻¹ * (∑ i ∈ E, f i)) ^ 2 := pow_le_pow_left₀ hA hfirst 2
    _ = ((S.card : ℝ)⁻¹) ^ 2 * (∑ i ∈ E, f i) ^ 2 := mul_pow _ _ _
    _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((E.card : ℝ) * (∑ i ∈ E, f i ^ 2)) := by gcongr
    _ ≤ ((S.card : ℝ)⁻¹) ^ 2 * ((E.card : ℝ) * (∑ i ∈ S, f i ^ 2)) := by gcongr
    _ = ((S.card : ℝ)⁻¹ * E.card) * ((S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsecond (by positivity)

theorem finite_witness_probability {ι : Type*} (S E : Finset ι) (hES : E ⊆ S)
    (f : ι → ℝ) (K : ℝ) (hK : 1000 ≤ K)
    (hfirst : Real.exp ((3 / 200 : ℝ) * K) / 2 ≤
      (S.card : ℝ)⁻¹ * (∑ i ∈ E, f i))
    (hsecond : (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2) ≤
      (2 * Real.exp ((103 / 1000 : ℝ) * K)) ^ 2) :
    Real.exp (-K / 5) ≤ (S.card : ℝ)⁻¹ * E.card := by
  have hh := finite_event_second_moment S E hES f
    (Real.exp ((3 / 200 : ℝ) * K) / 2) (2 * Real.exp ((103 / 1000 : ℝ) * K))
    (by positivity) hfirst hsecond
  have hr : Real.exp ((3 / 100 : ℝ) * K) / 16 ≤
      ((S.card : ℝ)⁻¹ * E.card) * Real.exp ((103 / 500 : ℝ) * K) := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hh
    norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 by norm_num] at hh
    have h₁ : 2 * ((3 / 200 : ℝ) * K) = (3 / 100 : ℝ) * K := by ring
    have h₂ : 2 * ((103 / 1000 : ℝ) * K) = (103 / 500 : ℝ) * K := by ring
    rw [h₁, h₂] at hh
    nlinarith only [hh]
  have hbound : Real.exp ((-22 / 125 : ℝ) * K) / 16 ≤ (S.card : ℝ)⁻¹ * E.card := by
    have hd := (div_le_iff₀ (Real.exp_pos ((103 / 500 : ℝ) * K))).mpr hr
    have heq : (Real.exp ((3 / 100 : ℝ) * K) / 16) / Real.exp ((103 / 500 : ℝ) * K) =
        Real.exp ((-22 / 125 : ℝ) * K) / 16 := by
      rw [div_right_comm, ← Real.exp_sub]
      congr 2
      ring
    simpa only [heq] using hd
  have h16 : (16 : ℝ) ≤ Real.exp ((3 / 125 : ℝ) * K) := by
    have ht := Real.add_one_le_exp ((3 / 125 : ℝ) * K)
    linarith
  apply le_trans _ hbound
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  calc
    Real.exp (-K / 5) * 16 ≤ Real.exp (-K / 5) * Real.exp ((3 / 125 : ℝ) * K) := by gcongr
    _ = Real.exp ((-22 / 125 : ℝ) * K) := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteMomentPerturbation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem finite_mean_pointwise_le_add {ι : Type*} (S : Finset ι)
    (f g : ι → ℝ) (δ B : ℝ) (hδ : 0 ≤ δ)
    (hfg : ∀ i ∈ S, f i ≤ g i + δ)
    (hg : (S.card : ℝ)⁻¹ * (∑ i ∈ S, g i) ≤ B) :
    (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i) ≤ B + δ := by
  by_cases hS : S.Nonempty
  · have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hfg)
      (inv_nonneg.mpr (Nat.cast_nonneg S.card) : 0 ≤ (S.card : ℝ)⁻¹)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add] at hh
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul] at hh
    linarith
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [hzero, Finset.sum_empty, mul_zero] at hg ⊢
    linarith

theorem finite_second_moment_pointwise_le_add {ι : Type*} (S : Finset ι)
    (f g : ι → ℝ) (δ B : ℝ) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ i ∈ S, 0 ≤ g i)
    (hfg : ∀ i ∈ S, f i ≤ g i + δ)
    (hsecond : (S.card : ℝ)⁻¹ * (∑ i ∈ S, g i ^ 2) ≤ B ^ 2) :
    (S.card : ℝ)⁻¹ * (∑ i ∈ S, f i ^ 2) ≤ (B + δ) ^ 2 := by
  by_cases hS : S.Nonempty
  · have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hS).ne'
    have hmean := finite_mean_le_of_moment S g B 2 hB (by decide) hg hsecond
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
      pow_le_pow_left₀ (hf i hi) (hfg i hi) 2))
      (inv_nonneg.mpr (Nat.cast_nonneg S.card) : 0 ≤ (S.card : ℝ)⁻¹)
    have hexpand : (∑ i ∈ S, (g i + δ) ^ 2) =
        (∑ i ∈ S, g i ^ 2) + 2 * δ * (∑ i ∈ S, g i) + (S.card : ℝ) * δ ^ 2 := by
      simp_rw [show ∀ x : ℝ, (x + δ) ^ 2 = x ^ 2 + 2 * δ * x + δ ^ 2 by intro x; ring]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, mul_add, mul_add] at hs
    have hcard : (S.card : ℝ)⁻¹ * ((S.card : ℝ) * δ ^ 2) = δ ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hcard] at hs
    have hcross : (S.card : ℝ)⁻¹ * (2 * δ * (∑ i ∈ S, g i)) ≤ 2 * δ * B := by
      nlinarith [mul_le_mul_of_nonneg_left hmean (show 0 ≤ (2 : ℝ) * δ by positivity)]
    nlinarith
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    simp only [he, Finset.sum_empty, mul_zero]
    positivity

theorem finite_restricted_mean_pointwise_le_add {ι : Type*} (S E : Finset ι)
    (hES : E ⊆ S) (f g : ι → ℝ) (δ B : ℝ) (hδ : 0 ≤ δ)
    (hg : ∀ i ∈ S, 0 ≤ g i) (hfg : ∀ i ∈ E, f i ≤ g i + δ)
    (hmean : (S.card : ℝ)⁻¹ * (∑ i ∈ S, g i) ≤ B) :
    (S.card : ℝ)⁻¹ * (∑ i ∈ E, f i) ≤ B + δ := by
  have hs : (∑ i ∈ E, f i) ≤ ∑ i ∈ S, (g i + δ) :=
    (Finset.sum_le_sum hfg).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hES (fun i hi _ => add_nonneg (hg i hi) hδ))
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (Nat.cast_nonneg _))).trans
    (finite_mean_pointwise_le_add S (fun i => g i + δ) g δ B hδ (fun _ _ => le_rfl) hmean)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/FiniteMaximumTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem finite_inner_sum_mean_le {α β ι : Type*} [DecidableEq β]
    (A : Finset α) (D : α → Finset β) (f : α → β → ℝ) (g : α → ι → ℝ)
    (C δ B : ℝ) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hf : ∀ a ∈ A, ∀ b ∈ D a, 0 ≤ f a b)
    (hg : ∀ a ∈ A, ∀ i, 0 ≤ g a i)
    (hcard : ∀ a ∈ A, ((D a).card : ℝ) ≤ C)
    (hcover : ∀ a ∈ A, ∀ b ∈ D a, ∃ i, f a b ≤ g a i + δ)
    (hmean : ∀ pick : α → ι,
      (A.card : ℝ)⁻¹ * (∑ a ∈ A, g a (pick a)) ≤ B) :
    (A.card : ℝ)⁻¹ * (∑ a ∈ A, ∑ b ∈ D a, f a b) ≤ C * (B + δ) := by
  classical
  by_cases hex : ∃ a ∈ A, (D a).Nonempty
  · obtain ⟨a₀, ha₀, b₀, hb₀⟩ := hex
    obtain ⟨i₀, _⟩ := hcover a₀ ha₀ b₀ hb₀
    have hpick (a : α) : ∃ i, a ∈ A →
        (∑ b ∈ D a, f a b) ≤ C * (g a i + δ) := by
      by_cases ha : a ∈ A
      · by_cases hd : (D a).Nonempty
        · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (D a) (f a) hd
          obtain ⟨i, hi⟩ := hcover a ha b hb
          refine ⟨i, fun _ => ?_⟩
          calc
            (∑ d ∈ D a, f a d) ≤ (D a).card * f a b := by
              simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul (D a) (f a) (f a b) hmax
            _ ≤ C * f a b := mul_le_mul_of_nonneg_right (hcard a ha) (hf a ha b hb)
            _ ≤ C * (g a i + δ) := mul_le_mul_of_nonneg_left hi hC
        · refine ⟨i₀, fun _ => ?_⟩
          rw [Finset.not_nonempty_iff_eq_empty.mp hd, Finset.sum_empty]
          exact mul_nonneg hC (add_nonneg (hg a ha i₀) hδ)
      · exact ⟨i₀, fun h => (ha h).elim⟩
    choose pick hp using hpick
    have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha => hp a ha))
      (inv_nonneg.mpr (Nat.cast_nonneg A.card) : 0 ≤ (A.card : ℝ)⁻¹)
    rw [← Finset.mul_sum] at hs
    have he := finite_mean_pointwise_le_add A (fun a => g a (pick a) + δ)
      (fun a => g a (pick a)) δ B hδ (fun _ _ => le_rfl) (hmean pick)
    nlinarith [mul_le_mul_of_nonneg_left he hC]
  · have hempty (a : α) (ha : a ∈ A) : D a = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      exact fun h => hex ⟨a, ha, h⟩
    have hz : (∑ a ∈ A, ∑ b ∈ D a, f a b) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rw [hempty a ha, Finset.sum_empty]
    rw [hz, mul_zero]
    exact mul_nonneg hC (add_nonneg hB hδ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CosecantKernel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def cosecantKernel (x y : ℝ) : ℝ := (Real.sin (Real.pi * (x - y)))⁻¹
noncomputable def cotangentKernel (x y : ℝ) : ℝ :=
  Real.cos (Real.pi * (x - y)) / Real.sin (Real.pi * (x - y))

@[simp] theorem cosecantKernel_self (x : ℝ) : cosecantKernel x x = 0 := by
  simp [cosecantKernel]

@[simp] theorem cotangentKernel_self (x : ℝ) : cotangentKernel x x = 0 := by
  simp [cotangentKernel]

theorem cosecantKernel_skew (x y : ℝ) : cosecantKernel x y = -cosecantKernel y x := by
  have he : Real.pi * (x - y) = -(Real.pi * (y - x)) := by ring
  simp [cosecantKernel, he]

theorem cotangentKernel_skew (x y : ℝ) : cotangentKernel x y = -cotangentKernel y x := by
  have he : Real.pi * (x - y) = -(Real.pi * (y - x)) := by ring
  simp [cotangentKernel, he, div_neg]

theorem cosecantKernel_triple (x y z : ℝ)
    (hxy : Real.sin (Real.pi * (x - y)) ≠ 0)
    (hxz : Real.sin (Real.pi * (x - z)) ≠ 0)
    (hyz : Real.sin (Real.pi * (y - z)) ≠ 0) :
    cosecantKernel x y * cosecantKernel x z =
      cosecantKernel y z * (cotangentKernel x y - cotangentKernel x z) := by
  have he : Real.pi * (y - z) = Real.pi * (x - z) - Real.pi * (x - y) := by ring
  have hs := Real.sin_sub (Real.pi * (x - z)) (Real.pi * (x - y))
  rw [← he] at hs
  unfold cosecantKernel cotangentKernel
  field_simp
  nlinarith

theorem cos_quartic_upper {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hd (t : ℝ) : deriv f t = Real.sin t - t + t ^ 3 / 6 := by
    dsimp [f]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    rw [hd]
    have ht0 : 0 ≤ t := (Set.mem_Ici.mp (interior_subset ht))
    have hs := Real.sin_ge_sub_cube ht0
    linarith
  have hh := hm (show 0 ∈ Set.Ici (0 : ℝ) by simp) hx hx
  simpa [f] using hh

theorem sine_cosecant_majorant {x : ℝ} (hx : 0 < x) (hxp : x ≤ Real.pi / 2) :
    1 / (Real.sin x) ^ 2 + 2 * |Real.cos x / (Real.sin x) ^ 2| ≤ 3 / x ^ 2 := by
  have hx2 : x < 2 := by linarith [Real.pi_lt_four]
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hxp⟩
  have hxSq : x ^ 2 ≤ 4 := by nlinarith
  have hcube := mul_le_mul_of_nonneg_right hxSq hx.le
  have hl : 0 ≤ x - x ^ 3 / 6 := by nlinarith
  have hsin := Real.sin_ge_sub_cube hx.le
  have hsq := mul_self_le_mul_self hl hsin
  have hcos := mul_le_mul_of_nonneg_left (cos_quartic_upper hx.le) (sq_nonneg x)
  have hpoly : (1 + 2 * Real.cos x) * x ^ 2 ≤ 3 * (Real.sin x) ^ 2 := by nlinarith
  rw [abs_of_nonneg (div_nonneg hc (sq_nonneg _))]
  have he : 1 / (Real.sin x) ^ 2 + 2 * (Real.cos x / (Real.sin x) ^ 2) =
      (1 + 2 * Real.cos x) / (Real.sin x) ^ 2 := by ring
  rw [he]
  exact (div_le_div_iff₀ (sq_pos_of_pos hs) (sq_pos_of_pos hx)).mpr hpoly

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CosecantDistanceBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def cosecantRowWeight (t : ℝ) : ℝ :=
  1 / Real.sin (Real.pi * t) ^ 2 +
    2 * |Real.cos (Real.pi * t) / Real.sin (Real.pi * t) ^ 2|

 theorem cosecantRowWeight_eq (x y : ℝ) :
    cosecantKernel x y ^ 2 + 2 * |cosecantKernel x y * cotangentKernel x y| =
      cosecantRowWeight (x - y) := by
  unfold cosecantKernel cotangentKernel cosecantRowWeight
  congr 1
  · ring
  · congr 2
    ring

 theorem cosecantRowWeight_shift (t : ℝ) (m : ℤ) :
    cosecantRowWeight (t - m) = cosecantRowWeight t := by
  have he : Real.pi * (t - m) = Real.pi * t - (m : ℝ) * Real.pi := by ring
  have hs : |Real.sin (Real.pi * (t - m))| = |Real.sin (Real.pi * t)| := by
    rw [he, Real.sin_sub_int_mul_pi, abs_mul]
    simp
  have hc : |Real.cos (Real.pi * (t - m))| = |Real.cos (Real.pi * t)| := by
    rw [he, Real.cos_sub_int_mul_pi, abs_mul]
    simp
  have hs2 := congrArg (fun x : ℝ => x ^ 2) hs
  simp only [sq_abs] at hs2
  unfold cosecantRowWeight
  rw [hs2, abs_div, abs_div, hc]

 theorem cosecantRowWeight_abs (t : ℝ) : cosecantRowWeight |t| = cosecantRowWeight t := by
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht)]
    simp [cosecantRowWeight, Real.sin_neg, Real.cos_neg]

 theorem cosecantRowWeight_bound (t d : ℝ) (m : ℤ)
    (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (he : |t - m| = d) :
    cosecantRowWeight t ≤ 3 / (Real.pi ^ 2 * d ^ 2) := by
  rw [← cosecantRowWeight_shift t m, ← cosecantRowWeight_abs, he]
  have hp : 0 < Real.pi * d := mul_pos Real.pi_pos hd
  have hh : Real.pi * d ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hb := sine_cosecant_majorant hp hh
  simpa only [cosecantRowWeight, mul_pow] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SeparatedInverseSquares.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem ordered_separated_lower {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    ∀ i, δ * (i.val + 1) ≤ x i := by
  have hi : ∀ k : ℕ, ∀ hk : k < n, δ * ((k : ℝ) + 1) ≤ x ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro hk; simpa using hfirst ⟨0, hk⟩
    | succ k ih =>
      intro hk
      have hp := ih (by omega)
      have hg := hgap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (by simp)
      push_cast
      linarith
  intro i
  exact hi i.val i.isLt

 theorem finite_positive_inverse_squares (n : ℕ) :
    (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  have he : (∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2) =
      ∑ j ∈ Finset.range (n + 1), 1 / (j : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2) n,
      Finset.sum_range_succ']
    simp
  rw [he, ← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum _ (fun j _ => by positivity)

 theorem ordered_separated_inverse_squares {n : ℕ} (x : Fin n → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hfirst : ∀ i, δ ≤ x i)
    (hgap : ∀ i j, i < j → δ ≤ x j - x i) :
    (∑ i, 1 / (x i) ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have hx := ordered_separated_lower x δ hfirst hgap
  have hb (i : Fin n) : 1 / (x i) ^ 2 ≤
      (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := by
    have hi : 0 < (i.val : ℝ) + 1 := by positivity
    have hxi : 0 < x i := lt_of_lt_of_le hδ (hfirst i)
    have hs : (δ * ((i.val : ℝ) + 1)) ^ 2 ≤ (x i) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hx i) 2
    calc
      _ ≤ 1 / (δ * ((i.val : ℝ) + 1)) ^ 2 := one_div_le_one_div_of_le (by positivity) hs
      _ = _ := by simp only [mul_pow, one_div, mul_inv]
  calc
    _ ≤ ∑ i : Fin n, (δ ^ 2)⁻¹ * (1 / ((i.val : ℝ) + 1) ^ 2) := Finset.sum_le_sum (fun i _ => hb i)
    _ = (δ ^ 2)⁻¹ * ∑ i : Fin n, 1 / ((i.val : ℝ) + 1) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (δ ^ 2)⁻¹ * (Real.pi ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (finite_positive_inverse_squares n) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/SeparatedSetSquares.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem positive_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  classical
  let e := S.orderEmbOfFin rfl
  have he (i : Fin S.card) : e i ∈ S := S.orderEmbOfFin_mem rfl i
  have hg (i j : Fin S.card) (hij : i < j) : δ ≤ e j - e i := by
    have hij' : e i < e j := e.strictMono hij
    have hh := hsep (e j) (he j) (e i) (he i) (ne_of_gt hij')
    rwa [abs_of_pos (sub_pos.mpr hij')] at hh
  have hh := ordered_separated_inverse_squares (fun i => e i) δ hδ
    (fun i => hfirst _ (he i)) hg
  have hs : (∑ x ∈ S, 1 / x ^ 2) = ∑ i : Fin S.card, 1 / (e i) ^ 2 := by
    conv_lhs => rw [← S.image_orderEmbOfFin_univ rfl]
    rw [Finset.sum_image]
    exact fun i _ j _ hij => e.injective hij
  rwa [hs]

 theorem separated_set_inverse_squares (S : Finset ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hfirst : ∀ x ∈ S, δ ≤ |x|)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) :
    (∑ x ∈ S, 1 / x ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  let P := S.filter (fun x => 0 < x)
  let N := S.filter (fun x => ¬0 < x)
  let R := N.image (fun x => -x)
  have hP := positive_set_inverse_squares P δ hδ
    (fun x hx => by
      have h := Finset.mem_filter.mp hx
      simpa only [abs_of_pos h.2] using hfirst x h.1)
    (fun x hx y hy hxy => hsep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy)
  have hRfirst (x : ℝ) (hx : x ∈ R) : δ ≤ x := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := Finset.mem_filter.mp hy
    simpa only [abs_of_nonpos (le_of_not_gt hy'.2)] using hfirst y hy'.1
  have hRsep (x : ℝ) (hx : x ∈ R) (y : ℝ) (hy : y ∈ R) (hxy : x ≠ y) : δ ≤ |x - y| := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    have hh := hsep a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
      (fun hab => hxy (congrArg Neg.neg hab))
    simpa only [neg_sub_neg, abs_sub_comm] using hh
  have hR := positive_set_inverse_squares R δ hδ hRfirst hRsep
  have hsum : (∑ x ∈ P, 1 / x ^ 2) + (∑ x ∈ N, 1 / x ^ 2) = ∑ x ∈ S, 1 / x ^ 2 :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have he : (∑ x ∈ R, 1 / x ^ 2) = ∑ x ∈ N, 1 / x ^ 2 := by
    rw [Finset.sum_image]
    · simp
    · exact fun _ _ _ _ hab => neg_injective hab
  rw [he] at hR
  rw [← hsum]
  have hid : Real.pi ^ 2 / (3 * δ ^ 2) = 2 * (Real.pi ^ 2 / (6 * δ ^ 2)) := by ring
  rw [hid]
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CircleSeparatedPoints.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def centeredCircleRemainder (t : ℝ) : ℝ := t - (⌊t + 1 / 2⌋ : ℤ)

def CircleSeparated {ι : Type*} (x : ι → ℝ) (δ : ℝ) : Prop :=
  ∀ s t, s ≠ t → ∀ m : ℤ, δ ≤ |x s - x t - m|

 theorem centeredCircleRemainder_bounds (t : ℝ) :
    -(1 / 2) ≤ centeredCircleRemainder t ∧ centeredCircleRemainder t < 1 / 2 := by
  have hl := Int.floor_le (t + 1 / 2)
  have hu := Int.lt_floor_add_one (t + 1 / 2)
  dsimp [centeredCircleRemainder]
  constructor <;> linarith

 theorem circleSeparated_sine_ne_zero {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hx : CircleSeparated x δ) {s t : ι} (hst : s ≠ t) :
    Real.sin (Real.pi * (x s - x t)) ≠ 0 := by
  intro hz
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hz
  have he : x s - x t - (m : ℝ) = 0 := by nlinarith [Real.pi_pos]
  have hh := hx s t hst m
  rw [he, abs_zero] at hh
  linarith

 theorem circleSeparated_remainders {ι : Type*} (x : ι → ℝ) (δ : ℝ)
    (hx : CircleSeparated x δ) (center s t : ι) (hst : s ≠ t) :
    δ ≤ |centeredCircleRemainder (x s - x center) -
      centeredCircleRemainder (x t - x center)| := by
  have hh := hx s t hst (⌊x s - x center + 1 / 2⌋ - ⌊x t - x center + 1 / 2⌋)
  push_cast at hh
  convert hh using 1; congr 1; dsimp [centeredCircleRemainder]; ring

 theorem circleSeparated_inverse_square_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ) (center : ι) :
    (∑ s ∈ Finset.univ.erase center,
      1 / centeredCircleRemainder (x s - x center) ^ 2) ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  classical
  let F := Finset.univ.erase center
  let r := fun s => centeredCircleRemainder (x s - x center)
  let S := F.image r
  have hfirst (s : ι) (hs : s ∈ F) : δ ≤ |r s| :=
    hx s center (Finset.mem_erase.mp hs).1 ⌊x s - x center + 1 / 2⌋
  have hinj : Set.InjOn r F := by
    intro s hs t ht he
    by_contra hst
    have hb := circleSeparated_remainders x δ hx center s t hst
    change δ ≤ |r s - r t| at hb
    rw [he, sub_self, abs_zero] at hb
    linarith
  have hb := separated_set_inverse_squares S δ hδ (by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    exact hfirst s hs) (by
    intro y hy z hz hyz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    exact circleSeparated_remainders x δ hx center s t (fun hst => hyz (congrArg r hst)))
  have he : (∑ y ∈ S, 1 / y ^ 2) = ∑ s ∈ F, 1 / (r s) ^ 2 := by
    exact Finset.sum_image hinj
  rwa [he] at hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Preliminaries/CosecantRowSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem cosecant_row_sum_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (δ : ℝ) (hδ : 0 < δ) (hx : CircleSeparated x δ) (center : ι) :
    (∑ s, cosecantKernel (x s) (x center) ^ 2) +
        2 * ∑ s, |cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s)| ≤
      1 / δ ^ 2 := by
  classical
  let F := Finset.univ.erase center
  let r := fun s => centeredCircleRemainder (x s - x center)
  have he (s : ι) : cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s) =
      cosecantKernel (x s) (x center) * cotangentKernel (x s) (x center) := by
    rw [cosecantKernel_skew (x center) (x s), cotangentKernel_skew (x center) (x s)]
    ring
  have hsum : (∑ s, cosecantKernel (x s) (x center) ^ 2) +
      2 * ∑ s, |cosecantKernel (x center) (x s) * cotangentKernel (x center) (x s)| =
        ∑ s ∈ F, cosecantRowWeight (x s - x center) := by
    simp_rw [he]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [cosecantRowWeight_eq]
    apply (Finset.sum_erase_add _ _ (Finset.mem_univ center)).symm.trans ?_
    simp [cosecantRowWeight, F]
  have hb (s : ι) (hs : s ∈ F) :
      cosecantRowWeight (x s - x center) ≤ 3 / (Real.pi ^ 2 * (r s) ^ 2) := by
    have hd := hx s center (Finset.mem_erase.mp hs).1 ⌊x s - x center + 1 / 2⌋
    change δ ≤ |r s| at hd
    have hhalf : |r s| ≤ 1 / 2 := abs_le.mpr
      ⟨(centeredCircleRemainder_bounds _).1, (centeredCircleRemainder_bounds _).2.le⟩
    have hh := cosecantRowWeight_bound (x s - x center) |r s|
      ⌊x s - x center + 1 / 2⌋ (lt_of_lt_of_le hδ hd) hhalf rfl
    simpa only [sq_abs] using hh
  rw [hsum]
  calc
    _ ≤ ∑ s ∈ F, 3 / (Real.pi ^ 2 * (r s) ^ 2) := Finset.sum_le_sum hb
    _ = (3 / Real.pi ^ 2) * ∑ s ∈ F, 1 / (r s) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
      mul_le_mul_of_nonneg_left (circleSeparated_inverse_square_row x δ hδ hx center) (by positivity)
    _ = _ := by field_simp

end Ostmann

end OAI

end
