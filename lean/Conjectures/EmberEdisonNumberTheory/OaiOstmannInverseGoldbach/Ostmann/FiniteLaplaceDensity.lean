import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CRTFourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.RootContradiction
import Mathlib.Data.Nat.GCD.BigOperators
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseCoverageContradiction
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterZeroReflection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannDirichletZeroCount.Ostmann.ZeroDensity.CharacterFullZeroCount
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFourier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def centeredDensity {q : ℕ} (S : Finset (ZMod q)) (x : ZMod q) : ℝ :=
  (if x ∈ S then 1 else 0) - (S.card : ℝ) / q

noncomputable def densityFourier {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) : ℂ :=
  (Real.sqrt (q : ℝ) : ℂ) * additiveFourier f a

theorem centeredDensity_abs_le {q : ℕ} [NeZero q] (S : Finset (ZMod q)) (x : ZMod q) :
    |centeredDensity S x| ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (S.card : ℝ) ≤ q := by
    exact_mod_cast (show S.card ≤ q by simpa using Finset.card_le_card (Finset.subset_univ S))
  have hσ : (S.card : ℝ) / q ≤ 1 := (div_le_one hq).mpr hcard
  have hσ0 : 0 ≤ (S.card : ℝ) / q := by positivity
  unfold centeredDensity
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem centeredDensity_sum {q : ℕ} [NeZero q] (S : Finset (ZMod q)) :
    ∑ x : ZMod q, centeredDensity S x = 0 := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  unfold centeredDensity
  rw [Finset.sum_sub_distrib]
  have hsum : (∑ x : ZMod q, if x ∈ S then (1 : ℝ) else 0) = S.card := by simp
  rw [hsum]
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp
  ring

theorem densityFourier_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, ‖densityFourier f a‖ ^ 2) = ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  simp only [densityFourier, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
  rw [← Finset.mul_sum, additiveFourier_parseval, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]

theorem densityFourier_energy_le {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) : (∑ a : ZMod q, ‖densityFourier f a‖ ^ 2) ≤ q := by
  rw [densityFourier_energy]
  calc
    _ ≤ ∑ _x : ZMod q, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hf x) 2)
    _ = _ := by simp

theorem densityFourier_centered_zero {q : ℕ} [NeZero q] (S : Finset (ZMod q)) :
    densityFourier (fun x => (centeredDensity S x : ℂ)) 0 = 0 := by
  simp only [densityFourier, additiveFourier_apply, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one]
  have hsum : (∑ x : ZMod q, (centeredDensity S x : ℂ)) = 0 := by
    rw [← Complex.ofReal_sum, centeredDensity_sum, Complex.ofReal_zero]
  rw [hsum, mul_zero, mul_zero]

theorem densityFourier_centered_energy {q : ℕ} [NeZero q] (S : Finset (ZMod q)) :
    (∑ a : ZMod q, ‖densityFourier (fun x => (centeredDensity S x : ℂ)) a‖ ^ 2) ≤ q := by
  apply densityFourier_energy_le
  intro x
  simpa only [Complex.norm_real, Real.norm_eq_abs] using centeredDensity_abs_le S x


theorem densityFourier_crt {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ) (u : ZMod (m * n)) :
    densityFourier (fun x => f ((ZMod.chineseRemainder h) x).1 *
      g ((ZMod.chineseRemainder h) x).2) u =
      densityFourier f ((n : ZMod m)⁻¹ * ((ZMod.chineseRemainder h) u).1) *
      densityFourier g ((m : ZMod n)⁻¹ * ((ZMod.chineseRemainder h) u).2) := by
  simp only [densityFourier, additiveFourier_crt h f g u, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg m), Complex.ofReal_mul]
  ring


theorem densityFourier_crt_nonunit {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (f : ZMod m → ℂ) (g : ZMod n → ℂ)
    (hf : ∀ x, ¬IsUnit x → densityFourier f x = 0)
    (hg : ∀ x, ¬IsUnit x → densityFourier g x = 0)
    (u : ZMod (m * n)) (hu : ¬IsUnit u) :
    densityFourier (fun x => f ((ZMod.chineseRemainder h) x).1 *
      g ((ZMod.chineseRemainder h) x).2) u = 0 := by
  rw [densityFourier_crt]
  by_cases h₁ : IsUnit ((n : ZMod m)⁻¹ * ((ZMod.chineseRemainder h) u).1)
  · have h₂ : ¬IsUnit ((m : ZMod n)⁻¹ * ((ZMod.chineseRemainder h) u).2) := by
      intro h₂
      have ha := isUnit_of_mul_isUnit_right h₁
      have hb := isUnit_of_mul_isUnit_right h₂
      obtain ⟨a, ha⟩ := ha.exists_right_inv
      obtain ⟨b, hb⟩ := hb.exists_right_inv
      have he : IsUnit ((ZMod.chineseRemainder h) u) :=
        IsUnit.of_mul_eq_one (a, b) (Prod.ext ha hb)
      have hh := he.map (ZMod.chineseRemainder h).symm.toMonoidHom
      change IsUnit ((ZMod.chineseRemainder h).symm ((ZMod.chineseRemainder h) u)) at hh
      exact hu (by simpa only [RingEquiv.symm_apply_apply] using hh)
    rw [hg _ h₂, mul_zero]
  · rw [hf _ h₁, zero_mul]

theorem densityFourier_centered_prime_nonunit {p : ℕ} [Fact p.Prime]
    (S : Finset (ZMod p)) (x : ZMod p) (hx : ¬IsUnit x) :
    densityFourier (fun y => (centeredDensity S y : ℂ)) x = 0 := by
  have hx0 : x = 0 := by simpa only [isUnit_iff_ne_zero, not_not] using hx
  rw [hx0, densityFourier_centered_zero]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCRTProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

structure DensityCRTData (q : ℕ) [NeZero q] where
  value : ZMod q → ℂ
  norm_le_one : ∀ x, ‖value x‖ ≤ 1
  fourier_nonunit : ∀ x, ¬IsUnit x → densityFourier value x = 0

namespace DensityCRTData

noncomputable def one : DensityCRTData 1 where
  value := fun _ => 1
  norm_le_one := by intro x; simp
  fourier_nonunit := by
    intro x hx
    exact (hx (by have h : x = 1 := Subsingleton.elim _ _; rw [h]; exact isUnit_one)).elim

noncomputable def prime (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) : DensityCRTData p where
  value := fun x => (centeredDensity S x : ℂ)
  norm_le_one := by
    intro x
    simpa only [Complex.norm_real, Real.norm_eq_abs] using centeredDensity_abs_le S x
  fourier_nonunit := densityFourier_centered_prime_nonunit S

noncomputable def mul {m n : ℕ} [NeZero m] [NeZero n]
    (h : m.Coprime n) (A : DensityCRTData m) (B : DensityCRTData n) : DensityCRTData (m * n) where
  value := fun x => A.value ((ZMod.chineseRemainder h) x).1 * B.value ((ZMod.chineseRemainder h) x).2
  norm_le_one := by
    intro x
    rw [norm_mul]
    exact (mul_le_mul (A.norm_le_one _) (B.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  fourier_nonunit := densityFourier_crt_nonunit h A.value B.value A.fourier_nonunit B.fourier_nonunit

end DensityCRTData

theorem prime_list_prod_pos (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.prod_cons]
    exact Nat.mul_pos (hp p (List.mem_cons_self)).pos (ih (fun q hq => hp q (List.mem_cons_of_mem p hq)))


noncomputable def densityCRTList (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (S : ∀ p : ℕ, Finset (ZMod p)) :
    @DensityCRTData ps.prod ⟨(prime_list_prod_pos ps hp).ne'⟩ := by
  cases ps with
  | nil => exact DensityCRTData.one
  | cons p ps =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp').ne'⟩
    change DensityCRTData (p * ps.prod)
    exact DensityCRTData.mul (m := p) (n := ps.prod) (Nat.coprime_list_prod_right_iff.mpr hcp.1)
      (DensityCRTData.prime p (S p)) (densityCRTList ps hp' hcp.2 S)

theorem densityCRTList_intCast (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (S : ∀ p : ℕ, Finset (ZMod p)) (n : ℤ) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    (densityCRTList ps hp hc S).value (n : ZMod ps.prod) =
      (ps.map fun p => (centeredDensity (S p) (n : ZMod p) : ℂ)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp' : ∀ q ∈ ps, q.Prime := fun q hq => hp q (List.mem_cons_of_mem p hq)
    have hcp := List.pairwise_cons.mp hc
    let : Fact p.Prime := ⟨hp p List.mem_cons_self⟩
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp').ne'⟩
    change (centeredDensity (S p)
      ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) (n : ZMod (p * ps.prod))).1 : ℂ) *
      (densityCRTList ps hp' hcp.2 S).value
        ((ZMod.chineseRemainder (Nat.coprime_list_prod_right_iff.mpr hcp.1)) (n : ZMod (p * ps.prod))).2 = _
    rw [map_intCast]
    change (centeredDensity (S p) (n : ZMod p) : ℂ) *
      (densityCRTList ps hp' hcp.2 S).value (n : ZMod ps.prod) = _
    rw [ih hp' hcp.2]
    rfl


theorem densityCRTList_energy (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (S : ∀ p : ℕ, Finset (ZMod p)) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    (∑ a : ZMod ps.prod, ‖densityFourier (densityCRTList ps hp hc S).value a‖ ^ 2) ≤ ps.prod := by
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  exact densityFourier_energy_le _ (densityCRTList ps hp hc S).norm_le_one


theorem densityCRT_small_quadratic_sum (ps : List ℕ) (hp : ∀ p ∈ ps, p.Prime)
    (hc : ps.Pairwise Nat.Coprime) (S : ∀ p : ℕ, Finset (ZMod p))
    (W : ℕ) (a : ZMod ps.prod) (weight : ℕ → ℂ) (B C N : ℝ)
    (hB : 0 ≤ B) (hN : 0 < N) (hq : (ps.prod : ℝ) ≤ N)
    (hW : (W : ℝ) ≤ C * N) (hw : ∀ w ∈ Finset.Ioc 0 W, ‖weight w‖ ≤ B) :
    let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
    ‖(N : ℂ)⁻¹ * ∑ w ∈ Finset.Ioc 0 W,
      densityFourier (densityCRTList ps hp hc S).value (a * (w : ZMod ps.prod) ^ 2) * weight w‖ ≤
      B * (C + 1) * Real.sqrt ((2 : ℝ) ^ (ps.prod.primeFactors.card + 1)) := by
  let : NeZero ps.prod := ⟨(prime_list_prod_pos ps hp).ne'⟩
  exact small_kernel_quadratic_sum_bound ps.prod W
    (densityFourier (densityCRTList ps hp hc S).value)
    (densityCRTList ps hp hc S).fourier_nonunit (densityCRTList_energy ps hp hc S)
    a weight B C N hB hN hq hW hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFourierBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem additiveFourier_twice {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) :
    additiveFourier (additiveFourier f) a = (q : ℂ)⁻¹ * f (-a) := by
  rw [additiveFourier_apply]
  congr 1
  have hi := additiveFourier_inversion f (-a)
  simpa only [mul_neg] using hi.symm

theorem densityFourier_coefficient_le {q : ℕ} [NeZero q] (f : ZMod q → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (a : ZMod q) :
    ‖additiveFourier (densityFourier f) a‖ ≤ (Real.sqrt (q : ℝ))⁻¹ := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hs : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq
  have hs2 := Real.sq_sqrt hq.le
  change ‖additiveFourier (fun x => (Real.sqrt (q : ℝ) : ℂ) * additiveFourier f x) a‖ ≤ _
  rw [additiveFourier_const_mul, additiveFourier_twice, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  calc
    _ ≤ Real.sqrt (q : ℝ) * ((q : ℝ)⁻¹ * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf (-a)) (by positivity)) hs.le
    _ = _ := by field_simp; nlinarith

theorem densityFourier_unit_coefficient_le {q : ℕ} [NeZero q]
    (f : ZMod q → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (a : (ZMod q)ˣ) (u : ZMod q) :
    ‖additiveFourier (fun x => densityFourier f ((a : ZMod q) * x)) u‖ ≤ (Real.sqrt (q : ℝ))⁻¹ := by
  rw [additiveFourier_unit_mul]
  exact densityFourier_coefficient_le f hf _

theorem additiveFourier_cross_le_one {q : ℕ} [NeZero q]
    (f g : ZMod q → ℂ) (hf : (∑ x, ‖f x‖ ^ 2) ≤ q)
    (hg : (∑ x, ‖g x‖ ^ 2) ≤ q) (u : ZMod q) :
    ‖additiveFourier (fun x => f x * conj (g x)) u‖ ≤ 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS : 0 ≤ ∑ x : ZMod q, ‖f x‖ * ‖g x‖ := Finset.sum_nonneg (fun _ _ => by positivity)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod q))
    (fun x => ‖f x‖) (fun x => ‖g x‖)
  have he : (∑ x : ZMod q, ‖f x‖ * ‖g x‖) ≤ q := by
    have hb := mul_le_mul hf hg (by positivity : 0 ≤ ∑ x : ZMod q, ‖g x‖ ^ 2) hq.le
    nlinarith
  rw [additiveFourier_apply, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (q : ℝ)⁻¹ * ∑ x : ZMod q, ‖f x‖ * ‖g x‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hq.le)
      apply (norm_sum_le _ _).trans_eq
      apply Finset.sum_congr rfl
      intro x hx
      simp only [norm_mul, Complex.norm_conj]
      have hn : ‖ZMod.stdAddChar (-(x * u))‖ = 1 := by simp [ZMod.stdAddChar_apply]
      rw [hn, mul_one]
    _ ≤ (q : ℝ)⁻¹ * q := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hq.le)
    _ = 1 := inv_mul_cancel₀ hq.ne'

theorem additiveFourier_conj {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) :
    additiveFourier (fun x => conj (f x)) a = conj (additiveFourier f (-a)) := by
  simp only [additiveFourier_apply, map_mul, map_sum, map_inv₀, map_natCast,
    stdAddChar_conj, mul_neg, neg_neg]

theorem unit_dilation_energy {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a : (ZMod q)ˣ) :
    (∑ x : ZMod q, ‖f ((a : ZMod q) * x)‖ ^ 2) = ∑ x : ZMod q, ‖f x‖ ^ 2 :=
  (Units.mulLeft a).bijective.sum_comp (fun x : ZMod q => ‖f x‖ ^ 2)

theorem densityFourier_unit_cross_le_one {q : ℕ} [NeZero q]
    (f g : ZMod q → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (a b : (ZMod q)ˣ) (u : ZMod q) :
    ‖additiveFourier (fun x => densityFourier f ((a : ZMod q) * x) *
      conj (densityFourier g ((b : ZMod q) * x))) u‖ ≤ 1 := by
  apply additiveFourier_cross_le_one
  · rw [unit_dilation_energy]
    exact densityFourier_energy_le f hf
  · rw [unit_dilation_energy]
    exact densityFourier_energy_le g hg

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ReciprocalProgressionVariation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem discreteVariation_nonneg (f : ℕ → ℂ) (N : ℕ) : 0 ≤ discreteVariation f N := by
  exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))

theorem discreteVariation_congr {f g : ℕ → ℂ} {N : ℕ}
    (h : ∀ j ≤ N - 1, f j = g j) : discreteVariation f N = discreteVariation g N := by
  unfold discreteVariation
  rw [h (N - 1) le_rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [h j (by omega), h (j + 1) (by omega)]

theorem discreteVariation_ofReal_antitone (u : ℕ → ℝ) (N : ℕ)
    (hu : ∀ j, 0 ≤ u j) (hanti : Antitone u) :
    discreteVariation (fun j => (u j : ℂ)) N = u 0 := by
  have hs (j : ℕ) : ‖(u (j + 1) : ℂ) - (u j : ℂ)‖ = u j - u (j + 1) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hanti (by omega)))]
    ring
  unfold discreteVariation
  simp only [Complex.norm_real, Real.norm_of_nonneg (hu _), hs]
  rw [Finset.sum_range_sub']
  ring

theorem reciprocal_progression_antitone (b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d) :
    Antitone (fun j : ℕ => (b + d * j)⁻¹) := by
  intro i j hij
  have hi : 0 < b + d * i := lt_of_lt_of_le hb (le_add_of_nonneg_right (mul_nonneg hd (Nat.cast_nonneg _)))
  have hijR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  have hj : b + d * i ≤ b + d * j :=
    (add_le_add) le_rfl (mul_le_mul_of_nonneg_left hijR hd)
  exact inv_anti₀ hi hj

theorem reciprocal_progression_variation (b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d) (N : ℕ) :
    discreteVariation (fun j => Complex.ofReal ((b + d * (j : ℝ))⁻¹)) N = b⁻¹ := by
  simpa using discreteVariation_ofReal_antitone (fun j => (b + d * j)⁻¹) N
    (fun j => inv_nonneg.mpr (by positivity)) (reciprocal_progression_antitone b d hb hd)

theorem reciprocal_progression_norm (b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d) (j : ℕ) :
    ‖Complex.ofReal ((b + d * (j : ℝ))⁻¹)‖ ≤ b⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  simpa using reciprocal_progression_antitone b d hb hd (Nat.zero_le j)


theorem reciprocal_progression_product_variation (b d : ℝ) (hb : 0 < b) (hd : 0 ≤ d)
    (f : ℕ → ℂ) (N : ℕ) (B V : ℝ) (hBV : B ≤ V)
    (hf : ∀ j, ‖f j‖ ≤ B) (hv : discreteVariation f N ≤ V) :
    discreteVariation (fun j => Complex.ofReal ((b + d * (j : ℝ))⁻¹) * f j) N ≤ 2 * b⁻¹ * V := by
  have hB : 0 ≤ B := (norm_nonneg (f 0)).trans (hf 0)
  have ht := discreteVariation_mul (fun j => Complex.ofReal ((b + d * (j : ℝ))⁻¹)) f b⁻¹ B N hB
    (reciprocal_progression_norm b d hb hd) hf
  rw [reciprocal_progression_variation b d hb hd] at ht
  apply ht.trans
  nlinarith [mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hb.le),
    mul_le_mul_of_nonneg_right hBV (inv_nonneg.mpr hb.le)]

theorem discreteVariation_const_mul (c : ℂ) (f : ℕ → ℂ) (N : ℕ) :
    discreteVariation (fun j => c * f j) N = ‖c‖ * discreteVariation f N := by
  simp only [discreteVariation, ← mul_sub, norm_mul, Finset.mul_sum, mul_add]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PrimeSumInputs.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann

open scoped BigOperators


def MertensLowerBound (C : ℝ) : Prop :=
  ∀ Q : ℕ, 1 ≤ Q → Real.log (Q : ℝ) - C ≤
    ∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ) / (p : ℝ)

theorem prime_log_weight_le (Q : ℕ) :
    (∑ p ∈ Nat.primesLE Q, Real.log (p : ℝ)) ≤ Real.log 4 * Q := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Q)


theorem EventuallyPrimeSumset.tail_collision_stability_of_mertens
    {A B : Set ℕ} (h : EventuallyPrimeSumset A B) (hA : A.Infinite) (hB : B.Infinite)
    {C : ℝ} (hM : MertensLowerBound C) :
    ∃ N, ∀ (A₀ B₀ : Finset ℕ) (μ ν : ℕ → ℝ) (X Q : ℕ) (m : ℝ),
      1 ≤ X → 1 ≤ Q →
      (∀ a ∈ A₀, a ∈ A ∧ N + Q < a ∧ a ≤ X) →
      (∀ b ∈ B₀, b ∈ B ∧ N + Q < b ∧ b ≤ X) →
      (∀ a ∈ A₀, 0 ≤ μ a) → (∀ b ∈ B₀, 0 ≤ ν b) →
      (∑ a ∈ A₀, μ a) = 1 → (∑ b ∈ B₀, ν b) = 1 →
      (∀ a ∈ A₀, μ a ≤ m) → (∀ b ∈ B₀, ν b ≤ m) → 0 ≤ m →
      0 ≤ (∑ p ∈ Nat.primesLE Q,
        Real.log (p : ℝ) * tailCollisionDefect A N p A₀ B₀ μ ν) ∧
      (∑ p ∈ Nat.primesLE Q,
        Real.log (p : ℝ) * tailCollisionDefect A N p A₀ B₀ μ ν) ≤
        2 * Real.log (X : ℝ) - 4 * Real.log (Q : ℝ) + 4 * C +
          2 * m * Real.log 4 * Q := by
  obtain ⟨N, hN⟩ := h.tail_collision_stability hA hB
  refine ⟨N, ?_⟩
  intro A₀ B₀ μ ν X Q m hX hQ hAtail hBtail hμ hν hmassμ hmassν hatomμ hatomν hm
  exact hN (Nat.primesLE Q) A₀ B₀ μ ν X Q m (Real.log 4) C hX
    (fun p hp => ⟨Nat.prime_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩)
    hAtail hBtail hμ hν hmassμ hmassν hatomμ hatomν hm
    (prime_log_weight_le Q) (hM Q hQ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaStripBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

theorem gamma_norm_le_real (z : ℂ) (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp [Complex.norm_exp]

theorem gamma_positive_strip_bound (a b : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖Complex.Gamma z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc a b) := by
    intro x hx
    apply (Real.differentiableAt_Gamma (fun n => ?_)).continuousAt.continuousWithinAt
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [hx.1]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hza hzb
  calc
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := gamma_norm_le_real z (lt_of_lt_of_le ha hza)
    _ ≤ ‖Real.Gamma z.re‖ := le_abs_self _
    _ ≤ C := hC z.re ⟨hza, hzb⟩
    _ ≤ max C 1 := le_max_left _ _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaInverseBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem complex_sin_norm_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, norm_ofNat]
  have hp : ‖exp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using le_abs_self z.im
  have hm : ‖exp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [norm_exp]
    apply Real.exp_le_exp.mpr
    simpa using neg_le_abs z.im
  calc
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 :=
      div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hp hm)) (by norm_num)
    _ = _ := by ring

theorem gamma_inv_reflection (z : ℂ) (hz' : z.re < 1) :
    (Complex.Gamma z)⁻¹ = Complex.Gamma (1 - z) * sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
  have hne : Complex.Gamma (1 - z) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  calc
    _ = Complex.Gamma (1 - z) * (Complex.Gamma z * Complex.Gamma (1 - z))⁻¹ := by
      simp [mul_inv_rev, hne]
    _ = _ := by
      rw [Complex.Gamma_mul_Gamma_one_sub]
      simp only [inv_div]
      ring

theorem gamma_inv_norm_bound (C : ℝ) (hC : 0 ≤ C) (z : ℂ)
    (hz' : z.re < 1) (hΓ : ‖Complex.Gamma (1 - z)‖ ≤ C) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ (C / Real.pi) * Real.exp (Real.pi * |z.im|) := by
  rw [gamma_inv_reflection z hz', norm_div, norm_mul,
    Complex.norm_of_nonneg Real.pi_pos.le]
  have hs : ‖sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * |z.im|) := by
    convert complex_sin_norm_le_exp ((Real.pi : ℂ) * z) using 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  calc
    _ ≤ C * Real.exp (Real.pi * |z.im|) / Real.pi := by
      gcongr
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaLogDerivativeBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Metric Set

theorem gamma_logDeriv_strip_bound : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ,
    (1 / 4 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖logDeriv Complex.Gamma z‖ ≤ B * (1 + |z.im|) := by
  obtain ⟨C, hC, hbound⟩ := gamma_positive_strip_bound (1 / 8) (7 / 8) (by norm_num)
  let K : ℝ := 2 * |Real.log C| + |Real.log Real.pi| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨32 * (K + Real.pi), by positivity, ?_⟩
  intro z hz hz'
  let g : ℂ → ℂ := fun w => Complex.Gamma (z + w)
  have hre (w : ℂ) (hw : w ∈ ball 0 (1 / 8 : ℝ)) :
      (1 / 8 : ℝ) ≤ (z + w).re ∧ (z + w).re ≤ 7 / 8 := by
    have hn : ‖w‖ < 1 / 8 := by simpa using hw
    have ha := abs_re_le_norm w
    have hl := neg_le_abs w.re
    have hu := le_abs_self w.re
    simp only [add_re]
    constructor <;> linarith
  have hgpos (w : ℂ) (hw : w ∈ ball 0 (1 / 8 : ℝ)) : 0 < (z + w).re := by
    linarith [(hre w hw).1]
  have hgd (w : ℂ) (hw : w ∈ ball 0 (1 / 8 : ℝ)) : DifferentiableAt ℂ Complex.Gamma (z + w) := by
    apply Complex.differentiableAt_Gamma
    intro n he
    have hh := congrArg Complex.re he
    simp at hh
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hp := hgpos w hw
    simp only [add_re] at hp
    linarith
  have hg : AnalyticOnNhd ℂ g (ball 0 (1 / 8 : ℝ)) := by
    intro w hw
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_ball.eventually_mem hw] with u hu
    exact (hgd u hu).comp u (differentiableAt_id.const_add z)
  have hne (w : ℂ) (hw : w ∈ ball 0 (1 / 8 : ℝ)) : g w ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (hgpos w hw)
  have hgz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hi : ‖(Complex.Gamma z)⁻¹‖ ≤ (C / Real.pi) * Real.exp (Real.pi * |z.im|) :=
    gamma_inv_norm_bound C hC.le z (by linarith)
      (hbound (1 - z) (by simp; linarith) (by simp; linarith))
  have hlogInv : -Real.log ‖Complex.Gamma z‖ ≤
      Real.log C - Real.log Real.pi + Real.pi * |z.im| := by
    calc
      _ = Real.log ‖(Complex.Gamma z)⁻¹‖ := by rw [norm_inv, Real.log_inv]
      _ ≤ Real.log ((C / Real.pi) * Real.exp (Real.pi * |z.im|)) :=
        Real.log_le_log (norm_pos_iff.mpr (inv_ne_zero hgz)) hi
      _ = _ := by rw [Real.log_mul (div_ne_zero hC.ne' Real.pi_ne_zero) (Real.exp_ne_zero _),
                      Real.log_div hC.ne' Real.pi_ne_zero, Real.log_exp]
  have hlog (w : ℂ) (hw : w ∈ ball 0 (1 / 8 : ℝ)) :
      Real.log ‖g w‖ - Real.log ‖g 0‖ ≤ K + Real.pi * |z.im| := by
    have hu : Real.log ‖g w‖ ≤ Real.log C :=
      Real.log_le_log (norm_pos_iff.mpr (hne w hw)) (hbound (z + w) (hre w hw).1 (hre w hw).2)
    simp only [g, add_zero] at *
    dsimp only [K]
    linarith [le_abs_self (Real.log C), neg_le_abs (Real.log Real.pi)]
  have hestimate := logDeriv_norm_le_of_disk g (1 / 8) (K + Real.pi * |z.im|)
    (by norm_num) (by positivity) hg hne hlog
  have hdg : HasDerivAt g (deriv Complex.Gamma z) 0 := by
    convert! (hgd 0 (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 8))).hasDerivAt.comp 0
      ((hasDerivAt_id (0 : ℂ)).const_add z) using 1
    simp
  have he : logDeriv g 0 = logDeriv Complex.Gamma z := by
    simp only [logDeriv_apply, hdg.deriv, g, add_zero]
  rw [he] at hestimate
  calc
    _ ≤ 32 * (K + Real.pi * |z.im|) := by convert hestimate using 1; ring
    _ ≤ 32 * (K + Real.pi) * (1 + |z.im|) := by
      nlinarith [abs_nonneg z.im, Real.pi_pos]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaContourBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gamma_not_pole_of_re (z : ℂ) (hz : -1 < z.re) (hne : z.re ≠ 0) :
    ∀ n : ℕ, z ≠ -(n : ℂ) := by
  intro n he
  have hh := congrArg Complex.re he
  cases n with
  | zero => simp at hh; exact hne hh
  | succ n =>
    simp at hh
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

theorem norm_inv_le_four_of_quarter_re (z : ℂ) (hz : |z.re| = 1 / 4) :
    ‖z⁻¹‖ ≤ 4 := by
  rw [norm_inv]
  have hn : (1 / 4 : ℝ) ≤ ‖z‖ := hz ▸ abs_re_le_norm z
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hn
  simpa only [one_div, inv_div, inv_one, mul_one, inv_inv] using hi

theorem gamma_logDeriv_contour_bound : ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ,
    (z.re = -(1 / 4 : ℝ) ∨ z.re = 1 / 4 ∨ z.re = 3 / 4 ∨ z.re = 5 / 4) →
      ‖logDeriv Complex.Gamma z‖ ≤ B * (1 + |z.im|) := by
  obtain ⟨B, hB, hbound⟩ := gamma_logDeriv_strip_bound
  refine ⟨B + 4, by linarith, ?_⟩
  intro z hz
  rcases hz with hz | hz | hz | hz
  · have hp := gamma_not_pole_of_re z (by linarith) (by rw [hz]; norm_num)
    have hrec := Complex.digamma_apply_add_one z hp
    have hb := hbound (z + 1) (by simp; linarith) (by simp; linarith)
    have hi := norm_inv_le_four_of_quarter_re z (by rw [hz]; norm_num)
    have he : logDeriv Complex.Gamma z = logDeriv Complex.Gamma (z + 1) - z⁻¹ := by
      simp only [← Complex.digamma_def]
      rw [hrec]
      ring
    rw [he]
    have hh := (norm_sub_le (logDeriv Complex.Gamma (z + 1)) z⁻¹).trans (add_le_add hb hi)
    simp only [add_im, one_im, add_zero] at hh
    nlinarith [abs_nonneg z.im]
  · have hb := hbound z (by linarith) (by linarith)
    nlinarith [abs_nonneg z.im]
  · have hb := hbound z (by linarith) (by linarith)
    nlinarith [abs_nonneg z.im]
  · have hp := gamma_not_pole_of_re (z - 1) (by simp; linarith) (by simp; linarith)
    have hrec := Complex.digamma_apply_add_one (z - 1) hp
    have hb := hbound (z - 1) (by simp; linarith) (by simp; linarith)
    have hi := norm_inv_le_four_of_quarter_re (z - 1) (by simp; rw [hz]; norm_num)
    have he : logDeriv Complex.Gamma z = logDeriv Complex.Gamma (z - 1) + (z - 1)⁻¹ := by
      simpa only [sub_add_cancel, Complex.digamma_def] using hrec
    rw [he]
    have hh := (norm_add_le (logDeriv Complex.Gamma (z - 1)) (z - 1)⁻¹).trans (add_le_add hb hi)
    simp only [sub_im, one_im, sub_zero] at hh
    nlinarith [abs_nonneg z.im]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaRealLogDerivative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_logDeriv (s : ℂ) (hs : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    logDeriv Complex.Gammaℝ s = (Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let p : ℂ → ℂ := fun u => (Real.pi : ℂ) ^ (-u / 2)
  have hpne : p s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi)
  have hp := (((hasDerivAt_id s).neg).div_const 2).const_cpow (.inl hpi)
  have hplog : logDeriv p s = -(Complex.log (Real.pi : ℂ)) / 2 := by
    rw [logDeriv_apply, show deriv p s = p s * Complex.log (Real.pi : ℂ) * (-1 / 2) from hp.deriv]
    field_simp [hpne]
  have hgamma := ((hasDerivAt_id s).div_const 2).logDeriv_Gamma hs
  simp only [id_eq] at hgamma
  have hgd : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s (differentiableAt_id.div_const 2)
  have he : Complex.Gammaℝ = fun u => p u * Complex.Gamma (u / 2) := rfl
  rw [he, logDeriv_fun_mul (f := p) (g := fun u => Complex.Gamma (u / 2)) s hpne
    (Complex.Gamma_ne_zero hs) hp.differentiableAt hgd, hplog, hgamma]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaRealContourBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_differentiableAt (s : ℂ) (hs : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    DifferentiableAt ℂ Complex.Gammaℝ s := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  exact (((differentiableAt_id.neg).div_const 2).const_cpow (.inl hpi)).mul
    ((Complex.differentiableAt_Gamma _ hs).comp s (differentiableAt_id.div_const 2))

theorem gammaReal_contour_regular (s : ℂ)
    (hs : s.re = -(1 / 2 : ℝ) ∨ s.re = 1 / 2 ∨ s.re = 3 / 2 ∨ s.re = 5 / 2) :
    ∀ n : ℕ, s / 2 ≠ -(n : ℂ) := by
  apply gamma_not_pole_of_re
  · simp only [div_ofNat_re]
    rcases hs with h | h | h | h <;> linarith
  · simp only [div_ofNat_re]
    rcases hs with h | h | h | h <;> rw [h] <;> norm_num

theorem gammaReal_contour_logDeriv_bound : ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ,
    (s.re = -(1 / 2 : ℝ) ∨ s.re = 1 / 2 ∨ s.re = 3 / 2 ∨ s.re = 5 / 2) →
      ‖logDeriv Complex.Gammaℝ s‖ ≤ B * (1 + |s.im|) := by
  obtain ⟨B, hB, hbound⟩ := gamma_logDeriv_contour_bound
  refine ⟨B + |Real.log Real.pi| + 1, by positivity, ?_⟩
  intro s hs
  have hhalf : (s / 2).re = -(1 / 4 : ℝ) ∨ (s / 2).re = 1 / 4 ∨
      (s / 2).re = 3 / 4 ∨ (s / 2).re = 5 / 4 := by
    simp only [div_ofNat_re]
    rcases hs with h | h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; left; linarith
    · right; right; right; linarith
  have hb := hbound (s / 2) hhalf
  change ‖Complex.digamma (s / 2)‖ ≤ _ at hb
  have him : |(s / 2).im| = |s.im| / 2 := by simp [abs_div]
  have hnorm : ‖Complex.log (Real.pi : ℂ)‖ = |Real.log Real.pi| := by
    rw [← Complex.ofReal_log Real.pi_pos.le, Complex.norm_real, Real.norm_eq_abs]
  rw [gammaReal_logDeriv s (gammaReal_contour_regular s hs), norm_div, norm_ofNat]
  have hh := (norm_sub_le (Complex.digamma (s / 2)) (Complex.log (Real.pi : ℂ))).trans
    (add_le_add hb (le_refl ‖Complex.log (Real.pi : ℂ)‖))
  rw [him, hnorm] at hh
  change ‖Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)‖ / 2 ≤ _
  nlinarith [abs_nonneg s.im, abs_nonneg (Real.log Real.pi)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GammaGrowthStrip.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem gammaReal_inverse_eq (s : ℂ) :
    (Complex.Gammaℝ s)⁻¹ = (Real.pi : ℂ) ^ (s / 2) * (Complex.Gamma (s / 2))⁻¹ := by
  rw [Complex.Gammaℝ_def, mul_inv]
  congr 1
  rw [← Complex.cpow_neg]
  congr 1
  ring

theorem gammaReal_growth_bounds : ∃ C : ℝ, 0 < C ∧
    (∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 11 / 4 → ‖Complex.Gammaℝ s‖ ≤ C) ∧
    (∀ s : ℂ, -(3 / 4 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖(Complex.Gammaℝ s)⁻¹‖ ≤ C * Real.exp (Real.pi * |s.im|)) := by
  obtain ⟨C, hC, hΓ⟩ := gamma_positive_strip_bound (1 / 4) (11 / 8) (by norm_num)
  refine ⟨C, hC, ?_, ?_⟩
  · intro s hs hs'
    have hg := hΓ (s / 2) (by simp; linarith) (by simp; linarith)
    have hp : ‖(Real.pi : ℂ) ^ (-s / 2)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi)
      simp
      linarith
    rw [Complex.Gammaℝ_def, norm_mul]
    exact (mul_le_mul hp hg (norm_nonneg _) (by norm_num)).trans_eq (one_mul C)
  · intro s hs hs'
    have hg := hΓ (1 - s / 2) (by simp; linarith) (by simp; linarith)
    have hi := gamma_inv_norm_bound C hC.le (s / 2) (by simp; linarith) hg
    have hp : ‖(Real.pi : ℂ) ^ (s / 2)‖ ≤ Real.pi := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
      calc
        _ ≤ Real.pi ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three] : (1 : ℝ) ≤ Real.pi) (by simp; linarith)
        _ = _ := Real.rpow_one _
    have him : |(s / 2).im| ≤ |s.im| := by
      simp only [div_ofNat_im, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_nonneg s.im]
    rw [gammaReal_inverse_eq, norm_mul]
    calc
      _ ≤ Real.pi * ((C / Real.pi) * Real.exp (Real.pi * |(s / 2).im|)) :=
        mul_le_mul hp hi (norm_nonneg _) Real.pi_pos.le
      _ = C * Real.exp (Real.pi * |(s / 2).im|) := by field_simp
      _ ≤ C * Real.exp (Real.pi * |s.im|) := by gcongr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterTrivialZero.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology Classical

theorem gammaReal_inverse_factor (s : ℂ) :
    (Complex.Gammaℝ s)⁻¹ = s * ((2 * (Real.pi : ℂ))⁻¹ * (Complex.Gammaℝ (s + 2))⁻¹) := by
  by_cases hs : s = 0
  · subst s
    simp [Complex.Gammaℝ_def, Complex.Gamma_zero]
  rw [Complex.Gammaℝ_add_two hs]
  simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, hs,
    Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

theorem gammaReal_inverse_order_zero :
    analyticOrderAt (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) 0 = 1 := by
  let H : ℂ → ℂ := fun s => (2 * (Real.pi : ℂ))⁻¹ * (Complex.Gammaℝ (s + 2))⁻¹
  have hH : AnalyticAt ℂ H 0 :=
    ((Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 2)).const_mul _).analyticAt 0
  have hHne : H 0 ≠ 0 := by
    dsimp only [H]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
      (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)))
  have he : (fun s : ℂ => (Complex.Gammaℝ s)⁻¹) = (fun s => s) * H := by
    funext s
    exact gammaReal_inverse_factor s
  rw [he]
  change analyticOrderAt (id * H) 0 = 1
  rw [analyticOrderAt_mul analyticAt_id hH, hH.analyticOrderAt_eq_zero.mpr hHne, add_zero]
  simp

theorem PrimitiveComplexCharacter.completed_order_zero (χ : PrimitiveComplexCharacter) :
    analyticOrderAt χ.completed 0 = 0 := by
  rw [show (0 : ℂ) = 1 - 1 by ring, χ.completed_order_reflection]
  rw [← χ.inverse.L_order_eq_completed 1 (by norm_num)]
  apply (χ.inverse.L_analytic 1).analyticOrderAt_eq_zero.mpr
  let : NeZero χ.inverse.modulus := ⟨χ.inverse.positive.ne'⟩
  exact DirichletCharacter.LFunction_apply_one_ne_zero χ.inverse.nontrivial

theorem PrimitiveComplexCharacter.L_order_at_zero (χ : PrimitiveComplexCharacter) :
    analyticOrderAt χ.L 0 = if χ.character.Even then 1 else 0 := by
  classical
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hq : χ.modulus ≠ 1 := fun h => χ.nontrivial (DirichletCharacter.level_one' χ.character h)
  have he : χ.L = χ.completed * χ.gammaInverse := by
    funext s
    exact (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ.character s (.inr hq)).trans
      (div_eq_mul_inv _ _)
  rw [he, analyticOrderAt_mul (χ.completed_analytic 0) (χ.gammaInverse_analytic 0),
    χ.completed_order_zero, zero_add]
  by_cases hχ : χ.character.Even
  · simp only [hχ, ↓reduceIte]
    change analyticOrderAt (fun s => (DirichletCharacter.gammaFactor χ.character s)⁻¹) 0 = 1
    simp_rw [hχ.gammaFactor_def]
    exact gammaReal_inverse_order_zero
  · simp only [hχ, ↓reduceIte]
    apply (χ.gammaInverse_analytic 0).analyticOrderAt_eq_zero.mpr
    simp [PrimitiveComplexCharacter.gammaInverse, DirichletCharacter.gammaFactor, hχ,
      Complex.Gammaℝ_one]

theorem PrimitiveComplexCharacter.L_multiplicity_at_zero (χ : PrimitiveComplexCharacter) :
    analyticOrderNatAt χ.L 0 = if χ.character (-1) = 1 then 1 else 0 := by
  classical
  unfold analyticOrderNatAt
  rw [χ.L_order_at_zero]
  split_ifs <;> simp_all [DirichletCharacter.Even]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterZeroSet.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Metric Set MeromorphicOn
open scoped BigOperators Classical

theorem characterZeroOrder_eq_nat (χ : PrimitiveComplexCharacter) (z : ℂ) :
    characterZeroOrder χ z = (analyticOrderNatAt χ.L z : ℤ) := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (χ.L_order_ne_top z)
  rw [characterZeroOrder, AnalyticOnNhd.divisor_apply
    (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ z)]
  simp [analyticOrderNatAt, ← hn]

theorem characterZeroOrder_pos_iff (χ : PrimitiveComplexCharacter) (z : ℂ) :
    0 < characterZeroOrder χ z ↔ χ.L z = 0 := by
  rw [characterZeroOrder_eq_nat, Int.natCast_pos]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (χ.L_order_ne_top z)
  have hnat : analyticOrderNatAt χ.L z = n := by simp [analyticOrderNatAt, ← hn]
  rw [hnat]
  have hf := (χ.L_analytic z).analyticOrderAt_ne_zero
  have hnzero : n ≠ 0 ↔ χ.L z = 0 := by simpa only [← hn, Nat.cast_ne_zero] using hf
  exact Nat.pos_iff_ne_zero.trans hnzero

def complexCharacterZeros (χ : PrimitiveComplexCharacter) : Set ℂ :=
  {z | 0 < z.re ∧ z.re < 1 ∧ χ.L z = 0}

theorem PrimitiveComplexCharacter.strip_zeros_finite (χ : PrimitiveComplexCharacter) (T : ℝ) :
    {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T}.Finite := by
  by_cases hT : 0 ≤ T
  · let K := closedBall (0 : ℂ) (T + 1)
    have ha : AnalyticOnNhd ℂ χ.L K := fun z _ => χ.L_analytic z
    apply ((divisor χ.L K).finiteSupport (isCompact_closedBall _ _)).subset
    intro z hz
    obtain ⟨⟨hr, hr', hzero⟩, hi⟩ := hz
    have hzK : z ∈ K := by
      rw [mem_closedBall, dist_zero_right]
      have hn := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hr] at hn
      linarith
    have hdiv : divisor χ.L K z = characterZeroOrder χ z := by
      rw [ha.divisor_apply hzK, characterZeroOrder,
        AnalyticOnNhd.divisor_apply
          (show AnalyticOnNhd ℂ χ.L univ from fun z _ => χ.L_analytic z) (mem_univ z)]
    change divisor χ.L K z ≠ 0
    rw [hdiv]
    exact ne_of_gt ((characterZeroOrder_pos_iff χ z).mpr hzero)
  · have he : {z : ℂ | z ∈ complexCharacterZeros χ ∧ |z.im| ≤ T} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hT ((abs_nonneg z.im).trans hz.2)
    rw [he]
    exact finite_empty

theorem PrimitiveComplexCharacter.zeros_countable (χ : PrimitiveComplexCharacter) :
    (complexCharacterZeros χ).Countable := by
  apply (Set.countable_iUnion (fun n : ℕ => (χ.strip_zeros_finite (n : ℝ)).countable)).mono
  intro z hz
  obtain ⟨n, hn⟩ := exists_nat_ge |z.im|
  exact Set.mem_iUnion.mpr ⟨n, hz, hn⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterContourZeros.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

theorem PrimitiveComplexCharacter.L_ne_zero_one_le_re (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : 1 ≤ z.re) : χ.L z ≠ 0 := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ.character (.inl χ.nontrivial) hz

theorem PrimitiveComplexCharacter.completed_ne_zero_left (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : z.re ≤ 0) : χ.completed z ≠ 0 := by
  apply (χ.completed_analytic z).analyticOrderAt_eq_zero.mp
  have hpos : 0 < (1 - z).re := by simp; linarith
  have hge : 1 ≤ (1 - z).re := by simp; linarith
  calc
    analyticOrderAt χ.completed z = analyticOrderAt χ.inverse.completed (1 - z) := by
      simpa using χ.completed_order_reflection (1 - z)
    _ = analyticOrderAt χ.inverse.L (1 - z) := (χ.inverse.L_order_eq_completed _ hpos).symm
    _ = 0 := (χ.inverse.L_analytic _).analyticOrderAt_eq_zero.mpr
      (χ.inverse.L_ne_zero_one_le_re _ hge)

theorem PrimitiveComplexCharacter.L_ne_zero_left_ne_origin (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : -(1 / 2 : ℝ) ≤ z.re) (hz' : z.re ≤ 0) (hne : z ≠ 0) : χ.L z ≠ 0 := by
  rw [χ.L_eq_completed_mul z hne]
  apply mul_ne_zero (χ.completed_ne_zero_left z hz')
  classical
  unfold PrimitiveComplexCharacter.gammaInverse DirichletCharacter.gammaFactor
  split_ifs
  · rw [gammaReal_inverse_factor]
    apply mul_ne_zero hne
    apply mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)))
    apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [add_re]
    norm_num
    linarith
  · apply inv_ne_zero
    apply Complex.Gammaℝ_ne_zero_of_re_pos
    simp only [add_re, one_re]
    linarith

theorem PrimitiveComplexCharacter.contour_zero_location (χ : PrimitiveComplexCharacter)
    (z : ℂ) (hz : -(1 / 2 : ℝ) ≤ z.re) (hzero : χ.L z = 0) :
    z = 0 ∨ z ∈ complexCharacterZeros χ := by
  by_cases hne : z = 0
  · exact .inl hne
  right
  have hpos : 0 < z.re := by
    by_contra hh
    exact χ.L_ne_zero_left_ne_origin z hz (not_lt.mp hh) hne hzero
  have hlt : z.re < 1 := by
    by_contra hh
    exact χ.L_ne_zero_one_le_re z (not_lt.mp hh) hzero
  exact ⟨hpos, hlt, hzero⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/FiniteLaplaceDensity.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem finite_exp_density_square_sum {ι : Type*} (S : Finset ι)
    (y : ι → ℝ) (A B : ℝ) (hB : 0 ≤ B)
    (hy : ∀ i ∈ S, 0 ≤ y i)
    (hc : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => y i ≤ t)).card : ℝ) ≤ B * Real.exp (A * t)) :
    (∑ i ∈ S, Real.exp (-(2 * A) * y i)) ≤
      B ^ 2 * ∑ j ∈ Finset.range S.card, ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2 := by
  revert hy hc
  refine Finset.strongInductionOn S ?_
  intro S ih hy hc
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hmax⟩ := S.exists_max_image y hn
    have hf : S.filter (fun j => y j ≤ y i) = S := by
      apply Finset.filter_eq_self.mpr
      exact hmax
    have hcard := hc (y i) (hy i hi)
    rw [hf] at hcard
    have hn0 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hn
    have hm := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg (-(A * y i)))
    have he : Real.exp (A * y i) * Real.exp (-(A * y i)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [mul_assoc, he, mul_one] at hm
    have hpoint : Real.exp (-(2 * A) * y i) ≤ B ^ 2 * (S.card : ℝ)⁻¹ ^ 2 := by
      have hd : Real.exp (-(A * y i)) ≤ B / S.card := by
        apply (le_div_iff₀ hn0).mpr
        simpa only [mul_comm] using hm
      have hs := (sq_le_sq₀ (Real.exp_nonneg _) (div_nonneg hB hn0.le)).mpr hd
      convert hs using 1
      · rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      · rw [div_pow, div_eq_mul_inv, inv_pow]
    have hrest := ih (S.erase i) (Finset.erase_ssubset hi)
      (fun j hj => hy j (Finset.mem_of_mem_erase hj))
      (fun t ht => (show (((S.erase i).filter (fun j => y j ≤ t)).card : ℝ) ≤
        (S.filter (fun j => y j ≤ t)).card from by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))).trans
          (hc t ht))
    have hsize : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
    rw [← Finset.sum_erase_add S (fun i => Real.exp (-(2 * A) * y i)) hi]
    rw [← hsize, Finset.sum_range_succ, mul_add]
    exact add_le_add hrest (by simpa only [hsize] using hpoint)
  · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simp only [he, Finset.sum_empty, Finset.card_empty, Finset.range_zero, mul_zero, le_refl]

theorem finite_reciprocal_square_sum_le_two (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2) ≤ 2 := by
  have he : (∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2) =
      ∑ j ∈ Finset.Ioo 0 (N + 1), ((j : ℝ) ^ 2)⁻¹ := by
    have hset : Finset.Ioo 0 (N + 1) = Finset.Ico 1 (N + 1) := by
      ext j
      simp only [Finset.mem_Ioo, Finset.mem_Ico]
      omega
    rw [hset, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, inv_pow, Nat.add_comm]
  rw [he]
  simpa only [Nat.cast_zero, zero_add, div_one] using
    (sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1))


theorem finite_laplace_density_bound {ι : Type*} (S : Finset ι)
    (y : ι → ℝ) (A B M u : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : 4 * A ≤ M) (hu : 0 ≤ u) (hy : ∀ i ∈ S, u ≤ y i)
    (hc : ∀ t : ℝ, 0 ≤ t →
      ((S.filter (fun i => y i ≤ t)).card : ℝ) ≤ B * Real.exp (A * t)) :
    (∑ i ∈ S, Real.exp (-M * y i)) ≤
      2 * B ^ 2 * Real.exp (-(M * u) / 2) := by
  have hy0 (i) (hi : i ∈ S) : 0 ≤ y i := hu.trans (hy i hi)
  have hM0 : 0 ≤ M := by linarith
  calc
    _ ≤ ∑ i ∈ S, Real.exp (-(M * u) / 2) * Real.exp (-(2 * A) * y i) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_nonneg (sub_nonneg.mpr (hy i hi)) hM0
      have h2 := mul_nonneg (by linarith : 0 ≤ M - 4 * A) (hy0 i hi)
      nlinarith
    _ = Real.exp (-(M * u) / 2) * ∑ i ∈ S, Real.exp (-(2 * A) * y i) :=
      (Finset.mul_sum ..).symm
    _ ≤ Real.exp (-(M * u) / 2) * (B ^ 2 *
        ∑ j ∈ Finset.range S.card, ((j + 1 : ℕ) : ℝ)⁻¹ ^ 2) :=
      mul_le_mul_of_nonneg_left (finite_exp_density_square_sum S y A B hB hy0 hc)
        (Real.exp_nonneg _)
    _ ≤ Real.exp (-(M * u) / 2) * (B ^ 2 * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (finite_reciprocal_square_sum_le_two S.card) (sq_nonneg B)) (Real.exp_nonneg _)
    _ = _ := by ring

end Ostmann

end OAI

end
