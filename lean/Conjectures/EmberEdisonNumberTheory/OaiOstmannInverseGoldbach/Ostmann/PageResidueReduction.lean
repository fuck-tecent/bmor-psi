import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.TruncatedBilinearCube
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.BulkProductDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExternalResidueReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.LogDerivativeDiskBound

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/GiantHaarDensity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def pageGiantWeight (P : PublishedProgressionInput) (Q q a : ℕ) (x : ℝ) : ℂ :=
  (pageMultiplier (fun a => pageCoefficient (pageAtModulus q (selectedPageZero P Q)) a)
    (pageBeta (pageAtModulus q (selectedPageZero P Q))) x a : ℝ)

noncomputable def correctedPrimePairAverage (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (c : ℕ → ℕ → ℂ) (x y : ℝ) : ℂ :=
  (Fintype.card ((ZMod q)ˣ × (ZMod q)ˣ) : ℂ)⁻¹ *
    ∑ z : (ZMod q)ˣ × (ZMod q)ˣ,
      c (z.1 : ZMod q).val (z.2 : ZMod q).val *
        pageGiantWeight P Q q (z.1 : ZMod q).val x * pageGiantWeight P Q q (z.2 : ZMod q).val y

noncomputable def correctedMixedPairAverage (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (c : ℕ → ℕ → ℂ) (y : ℝ) : ℂ :=
  (Fintype.card (ZMod q × (ZMod q)ˣ) : ℂ)⁻¹ *
    ∑ z : ZMod q × (ZMod q)ˣ,
      c z.1.val (z.2 : ZMod q).val * pageGiantWeight P Q q (z.2 : ZMod q).val y

theorem selectedPrimeLogDensity_page (P : PublishedProgressionInput) (Q q a : ℕ) (x : ℝ) :
    (selectedPrimeLogDensity P Q q a x : ℂ) =
      pageGiantWeight P Q q a x / ((Nat.totient q : ℂ) * (x : ℂ)) := by
  simp only [selectedPrimeLogDensity, primeLogDensity, pageGiantWeight, pageMultiplier,
    Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_natCast]

theorem prime_pair_density_haar (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (c : ℕ → ℕ → ℂ) (x y : ℝ) :
    (∑ a ∈ reducedResidues q, ∑ b ∈ reducedResidues q,
      c a b * (selectedPrimeLogDensity P Q q a x : ℂ) * (selectedPrimeLogDensity P Q q b y : ℂ)) =
      correctedPrimePairAverage P Q q c x y / ((x : ℂ) * (y : ℂ)) := by
  simp_rw [sum_reducedResidues_eq_units, selectedPrimeLogDensity_page]
  simp only [correctedPrimePairAverage, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.cast_mul, Fintype.sum_prod_type, div_eq_mul_inv, mul_inv_rev, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem mixed_pair_density_haar (P : PublishedProgressionInput) (Q q : ℕ) [NeZero q]
    (c : ℕ → ℕ → ℂ) (J x y : ℝ) :
    (∑ a ∈ Finset.range q, ∑ b ∈ reducedResidues q,
      c a b * (integerLogDensity q J x : ℂ) * (selectedPrimeLogDensity P Q q b y : ℂ)) =
      (Real.exp (x - J) : ℂ) * correctedMixedPairAverage P Q q c y / (y : ℂ) := by
  simp_rw [sum_range_eq_zmod, sum_reducedResidues_eq_units, selectedPrimeLogDensity_page]
  simp only [correctedMixedPairAverage, Fintype.card_prod, ZMod.card, ZMod.card_units_eq_totient,
    Nat.cast_mul, Fintype.sum_prod_type, integerLogDensity, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_mul_inv, mul_inv_rev, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/PageResidueReduction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

theorem nat_modEq_castHom_val {m n : ℕ} [NeZero m] [NeZero n]
    (h : m ∣ n) (a : ZMod n) :
    Nat.ModEq m a.val ((ZMod.castHom h (ZMod m)) a).val := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_zmod_val]
  have hh := map_natCast (ZMod.castHom h (ZMod m)) a.val
  rw [ZMod.natCast_zmod_val] at hh
  exact hh.symm

theorem pageGiantWeight_castHom (P : PublishedProgressionInput) (Q : ℕ)
    {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (hpage : pageAtModulus n (selectedPageZero P Q) = pageAtModulus m (selectedPageZero P Q))
    (a : ZMod n) (x : ℝ) :
    pageGiantWeight P Q n a.val x =
      pageGiantWeight P Q m ((ZMod.castHom h (ZMod m)) a).val x := by
  have he := pageCoefficient_eq_of_modEq (selectedPageZero P Q) (nat_modEq_castHom_val h a)
  simp only [pageGiantWeight, hpage, pageMultiplier, he]

theorem uniform_external_page_reduction (P : PublishedProgressionInput) (Q : ℕ)
    {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (hpage : pageAtModulus n (selectedPageZero P Q) = pageAtModulus m (selectedPageZero P Q))
    (F : ZMod m × (ZMod m)ˣ → ℂ) (y : ℝ) :
    (Fintype.card (ZMod n × (ZMod n)ˣ) : ℂ)⁻¹ *
      (∑ z, F (externalResidueReduction h z) * pageGiantWeight P Q n (z.2 : ZMod n).val y) =
    (Fintype.card (ZMod m × (ZMod m)ˣ) : ℂ)⁻¹ *
      ∑ z, F z * pageGiantWeight P Q m (z.2 : ZMod m).val y := by
  have he (z : ZMod n × (ZMod n)ˣ) := pageGiantWeight_castHom P Q h hpage (z.2 : ZMod n) y
  simp_rw [he]
  exact uniform_external_residue_reduction h (fun z => F z * pageGiantWeight P Q m (z.2 : ZMod m).val y)

theorem uniform_prime_pair_page_reduction (P : PublishedProgressionInput) (Q : ℕ)
    {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (hpage : pageAtModulus n (selectedPageZero P Q) = pageAtModulus m (selectedPageZero P Q))
    (F : (ZMod m)ˣ × (ZMod m)ˣ → ℂ) (x y : ℝ) :
    (Fintype.card ((ZMod n)ˣ × (ZMod n)ˣ) : ℂ)⁻¹ *
      (∑ z, F (primePairResidueReduction h z) * pageGiantWeight P Q n (z.1 : ZMod n).val x *
        pageGiantWeight P Q n (z.2 : ZMod n).val y) =
    (Fintype.card ((ZMod m)ˣ × (ZMod m)ˣ) : ℂ)⁻¹ *
      ∑ z, F z * pageGiantWeight P Q m (z.1 : ZMod m).val x * pageGiantWeight P Q m (z.2 : ZMod m).val y := by
  simp_rw [pageGiantWeight_castHom P Q h hpage]
  exact uniform_prime_pair_residue_reduction h (fun z =>
    F z * pageGiantWeight P Q m (z.1 : ZMod m).val x * pageGiantWeight P Q m (z.2 : ZMod m).val y)

end Ostmann

end OAI

end
