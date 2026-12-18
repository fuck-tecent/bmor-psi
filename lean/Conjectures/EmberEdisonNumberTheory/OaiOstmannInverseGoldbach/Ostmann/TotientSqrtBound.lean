import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingPatternBulkKernel
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LeafFrequencyBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseMellinCoefficients
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteSeparatedHeight
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorPowerBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/BulkHaarDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators


theorem bulk_prime_density_haar {J : Type*} [Fintype J]
    (P : PublishedProgressionInput) (Q M : ℕ) [NeZero M]
    (y : J → ℝ) (C : (J → (ZMod M)ˣ) → ℂ) :
    (∑ z, C z * ∏ j, (selectedPrimeLogDensity P Q M (z j).val.val (y j) : ℂ)) =
      ((Fintype.card (J → (ZMod M)ˣ) : ℂ)⁻¹ *
        ∑ z, C z * ∏ j, pageGiantWeight P Q M (z j).val.val (y j)) *
          ∏ j, (y j : ℂ)⁻¹ := by
  have hc : (Fintype.card (J → (ZMod M)ˣ) : ℂ) =
      (Nat.totient M : ℂ) ^ Fintype.card J := by
    simp only [Fintype.card_fun, ZMod.card_units_eq_totient, Nat.cast_pow]
  simp_rw [selectedPrimeLogDensity_page]
  simp only [hc, div_eq_mul_inv, mul_inv_rev, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← inv_pow]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring


theorem bulk_prime_density_crt {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) [NeZero r] (p : I → ℕ) [∀ i, NeZero (p i)]
    [NeZero (∏ i, bulkResidueModuli r p i)]
    (hc : Pairwise (fun i j => (bulkResidueModuli r p i).Coprime (bulkResidueModuli r p j)))
    (P : PublishedProgressionInput) (Q : ℕ)
    (hpage : pageAtModulus (∏ i, bulkResidueModuli r p i) (selectedPageZero P Q) =
      pageAtModulus r (selectedPageZero P Q))
    (y : J → ℝ) (F : (J → (ZMod r)ˣ) → ℂ) (G : ∀ i, (J → (ZMod (p i))ˣ) → ℂ) :
    (∑ z, (F (bulkResidueEquiv r p hc z).1 * ∏ i, G i ((bulkResidueEquiv r p hc z).2 i)) *
      ∏ j, (selectedPrimeLogDensity P Q (∏ i, bulkResidueModuli r p i) (z j).val.val (y j) : ℂ)) =
      (((Fintype.card (J → (ZMod r)ˣ) : ℂ)⁻¹ *
        ∑ a, F a * ∏ j, pageGiantWeight P Q r (a j).val.val (y j)) *
        ∏ i, ((Fintype.card (J → (ZMod (p i))ˣ) : ℂ)⁻¹ * ∑ b, G i b)) *
        ∏ j, (y j : ℂ)⁻¹ := by
  rw [bulk_prime_density_haar]
  congr 1
  have h := bulk_residue_page_average r p hc P Q hpage y F G
  convert h using 1
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/BulkProgressionCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped Classical BigOperators

noncomputable def bulkProgressionCutoff (L : ℝ) : ℕ :=
  ⌊Real.exp (Real.exp ((12 / 10000 : ℝ) * L))⌋₊

theorem modulus_le_exp_bulk_endpoint {M : ℕ} {L u : ℝ}
    (hM : M ≤ bulkProgressionCutoff L) (hL : 0 ≤ L)
    (hu : Real.exp ((39 / 10000 : ℝ) * L) ≤ u) :
    (M : ℝ) ≤ Real.exp u := by
  apply (Nat.cast_le.mpr hM).trans
  apply (Nat.floor_le (Real.exp_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  exact (Real.exp_le_exp.mpr (by linarith)).trans hu

theorem bulkProgressionCutoff_bounds (L : ℝ) (hL : 2000 ≤ L) :
    2 ≤ bulkProgressionCutoff L ∧
      Real.log (4 * (bulkProgressionCutoff L : ℝ)) ≤
        2 * Real.exp ((12 / 10000 : ℝ) * L) := by
  have hx : (2 : ℝ) ≤ Real.exp ((12 / 10000 : ℝ) * L) := by
    have hh : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    exact hh.trans (Real.exp_le_exp.mpr (by linarith))
  have hbig : (3 : ℝ) ≤ Real.exp ((12 / 10000 : ℝ) * L) :=
    (by linarith [Real.add_one_le_exp 2] : (3 : ℝ) ≤ Real.exp 2).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hQ : 2 ≤ bulkProgressionCutoff L := by
    apply Nat.le_floor
    exact hx.trans (by linarith [Real.add_one_le_exp (Real.exp ((12 / 10000 : ℝ) * L))])
  refine ⟨hQ, ?_⟩
  have hpos : (0 : ℝ) < bulkProgressionCutoff L := by exact_mod_cast (by omega : 0 < bulkProgressionCutoff L)
  have hf : (bulkProgressionCutoff L : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) :=
    Nat.floor_le (Real.exp_nonneg _)
  have hh := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 4) hpos)
    (mul_le_mul_of_nonneg_left hf (by norm_num : (0 : ℝ) ≤ 4))
  rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hh
  have hlog : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  linarith

theorem bulkResidueModulus_exp_bound (m r : ℕ) (p : Fin m → ℕ) (F V : ℝ)
    (hr : (r : ℝ) ≤ Real.exp (F * m)) (hp : ∀ i, (p i : ℝ) ≤ Real.exp V) :
    ((∏ i, bulkResidueModuli r p i : ℕ) : ℝ) ≤ Real.exp (F * m + (m : ℝ) * V) := by
  have hprod : (∏ i : Fin m, (p i : ℝ)) ≤ Real.exp ((m : ℝ) * V) := by
    calc
      _ ≤ ∏ _i : Fin m, Real.exp V := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => hp i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  have he : ((∏ i, bulkResidueModuli r p i : ℕ) : ℝ) = (r : ℝ) * ∏ i, (p i : ℝ) := by
    rw [Fintype.prod_sum_type]
    simp only [bulkResidueModuli, Fintype.prod_unique, Nat.cast_mul, Nat.cast_prod]
  rw [he, Real.exp_add]
  exact mul_le_mul hr hprod (Finset.prod_nonneg fun i _ => Nat.cast_nonneg _) (Real.exp_nonneg _)

theorem bulkResidueModulus_progression_range (F K : ℝ) (hF : 0 ≤ F) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (m r : ℕ) (p : Fin m → ℕ),
      (m : ℝ) ≤ K * L → (r : ℝ) ≤ Real.exp (F * m) →
      (∀ i, (p i : ℝ) ≤ Real.exp (Real.exp ((1 / 1000 : ℝ) * L))) →
      (∏ i, bulkResidueModuli r p i) ≤ bulkProgressionCutoff L := by
  filter_upwards [arithmetic_exponent_absorption (1 / 1000) (12 / 10000) 0 ((F + 1) * K) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (0 : ℝ)] with L hrate hL
  intro m r p hm hr hp
  apply Nat.le_floor
  apply (bulkResidueModulus_exp_bound m r p F _ hr hp).trans
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left hm hF
  have h₂ := mul_le_mul_of_nonneg_right hm (Real.exp_nonneg ((1 / 1000 : ℝ) * L))
  have h₃ : 0 ≤ K * L := mul_nonneg hK hL
  have h₄ : 0 ≤ F * K * L := mul_nonneg (mul_nonneg hF hK) hL
  simp only [pow_one, zero_mul, Real.exp_zero, one_mul] at hrate
  have h₅ := mul_nonneg h₄ (Real.exp_nonneg ((1 / 1000 : ℝ) * L))
  nlinarith

theorem bulkResidueModulus_unit_card {M Q : ℕ} [NeZero M] (hMQ : M ≤ Q)
    {L : ℝ} (hQ : (Q : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L))) :
    (Fintype.card (ZMod M)ˣ : ℝ) ≤ Real.exp (Real.exp ((12 / 10000 : ℝ) * L)) := by
  have hc : Fintype.card (ZMod M)ˣ ≤ M := by
    simpa only [ZMod.card] using Fintype.card_le_of_injective
      (fun u : (ZMod M)ˣ => (u : ZMod M)) Units.val_injective
  exact (Nat.cast_le.mpr (hc.trans hMQ)).trans hQ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SparsePrincipalCoefficients.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators ComplexConjugate

theorem sparse_mellin_principal {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (t : ℝ) :
    mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x) 1 =
      (((p : ℝ) - 1)⁻¹ * (-t * E.card / p) : ℝ) := by
  have hc : (Fintype.card (ZMod p)ˣ : ℂ) = (p : ℂ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  simp only [mellinCoefficient, MulChar.one_apply_coe, map_one, mul_one]
  rw [sum_units_eq_sum_nonzero, sparseAdditiveKernel_sum_nonzero E hE, hc]
  push_cast
  ring

theorem sparse_square_mellin_principal {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (hsym : ∀ b, -b ∈ E ↔ b ∈ E) (t : ℝ) :
    mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ 2) 1 =
      (((p : ℝ) - 1)⁻¹ * (t ^ 2 * ((E.card : ℝ) / p - ((E.card : ℝ) / p) ^ 2)) : ℝ) := by
  have hc : (Fintype.card (ZMod p)ˣ : ℂ) = (p : ℂ) - 1 := by
    rw [ZMod.card_units, Nat.cast_sub (Fact.out : p.Prime).one_lt.le, Nat.cast_one]
  simp only [mellinCoefficient, MulChar.one_apply_coe, map_one, mul_one]
  rw [sum_units_eq_sum_nonzero (fun x : ZMod p => sparseAdditiveKernel E t x ^ 2)]
  simp_rw [pow_two]
  rw [sparseAdditiveKernel_square_sum_nonzero E hsym, hc]
  push_cast
  ring

theorem sparse_principal_coefficients_le {p : ℕ} [Fact p.Prime]
    (E : Finset (ZMod p)) (hE : 0 ∉ E) (hsym : ∀ b, -b ∈ E ↔ b ∈ E)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) (j : ℕ) (hj : j = 1 ∨ j = 2) :
    ‖mellinCoefficient (fun x : (ZMod p)ˣ => sparseAdditiveKernel E t x ^ j) 1‖ ≤
      2 / p := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hc : (E.card : ℝ) ≤ p := by
    have hh := Finset.card_le_card (Finset.subset_univ E)
    have hh' : E.card ≤ p := by simpa only [Finset.card_univ, ZMod.card] using hh
    exact_mod_cast hh'
  have he0 : 0 ≤ (E.card : ℝ) / p := by positivity
  have he1 : (E.card : ℝ) / p ≤ 1 := (div_le_one hp0).mpr hc
  have hi : ((p : ℝ) - 1)⁻¹ ≤ 2 / p := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hp1 hp0).mpr
    linarith
  apply le_trans _ hi
  rcases hj with rfl | rfl
  · simp only [pow_one, sparse_mellin_principal E hE t, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hp1), abs_div, abs_neg,
      abs_of_nonneg ht, abs_of_nonneg (show (0 : ℝ) ≤ E.card from Nat.cast_nonneg _), abs_of_pos hp0]
    have hh : t * E.card / p ≤ 1 := by
      calc
        _ = t * ((E.card : ℝ) / p) := by ring
        _ ≤ 1 * 1 := mul_le_mul ht1 he1 he0 (by norm_num)
        _ = 1 := by ring
    exact mul_le_of_le_one_right (inv_nonneg.mpr hp1.le) hh
  · rw [sparse_square_mellin_principal E hsym t, Complex.norm_real, Real.norm_eq_abs]
    have hn : 0 ≤ (E.card : ℝ) / p - ((E.card : ℝ) / p) ^ 2 := by nlinarith
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp1.le) (mul_nonneg (sq_nonneg _) hn))]
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    have hh : t ^ 2 * ((E.card : ℝ) / p - ((E.card : ℝ) / p) ^ 2) ≤ 1 := by
      nlinarith [mul_le_mul ht2 (show (E.card : ℝ) / p - ((E.card : ℝ) / p) ^ 2 ≤ 1 by nlinarith)
        hn (by norm_num : (0 : ℝ) ≤ 1)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hp1.le) hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/TotientSqrtBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem reciprocal_totient_sqrt_bound : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    1 / (q.totient : ℝ) ≤ C / Real.sqrt q := by
  obtain ⟨D, hD, hdiv⟩ := exists_divisors_power_bound 2
  refine ⟨Real.sqrt D, Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < D by omega)), ?_⟩
  intro q hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hτ : (q : ℝ) ≤ q.divisors.card * (q.totient : ℝ) := by
    exact_mod_cast le_divisors_card_mul_totient q hq.ne'
  have hdiv' : (q.divisors.card : ℝ) ^ 2 ≤ D * (q : ℝ) := by exact_mod_cast hdiv q hq.ne'
  have hq2 : (q : ℝ) ^ 2 ≤ (D : ℝ) * q * (q.totient : ℝ) ^ 2 := by
    have hs : (q : ℝ) ^ 2 ≤ (q.divisors.card * (q.totient : ℝ)) ^ 2 := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hdiv' (sq_nonneg (q.totient : ℝ))
    nlinarith
  have hqD : (q : ℝ) ≤ (D : ℝ) * (q.totient : ℝ) ^ 2 := by nlinarith
  have hs := Real.sqrt_le_sqrt hqD
  rw [Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq_eq_abs,
    abs_of_pos hφ] at hs
  exact (div_le_div_iff₀ hφ (Real.sqrt_pos.mpr hqpos)).mpr (by simpa using hs)

end Ostmann

end OAI

end
