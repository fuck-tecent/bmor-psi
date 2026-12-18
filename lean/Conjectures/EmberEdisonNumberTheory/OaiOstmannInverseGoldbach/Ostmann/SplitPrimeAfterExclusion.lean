import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PopulatedKernelSelection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLogBlockMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExceptionalKernelFamilyBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Exp
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OriginalAmplifiedMoment

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PageKernelExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical

noncomputable def pageKernelExclusion (P : PublishedProgressionInput) (Q : ℕ) (R : ℝ) : Finset ℤ :=
  match selectedPageZero P Q with
  | none => ∅
  | some e => if R < (e.modulus : ℝ) then largeConductorKernelCandidates e.modulus else ∅


theorem page_kernel_retention (P : PublishedProgressionInput) (Q : ℕ) (R : ℝ)
    (d : ℤ) (χ : PrimitiveRealCharacter) (N : ℕ) (hN : 0 < N)
    (hNq : N ∣ χ.modulus) (hqN : χ.modulus ≤ 8 * N)
    (hdN : d.natAbs = N ∨ d.natAbs = 2 * N) (hqd : χ.modulus ≤ 4 * d.natAbs)
    (hout : d ∉ pageKernelExclusion P Q R)
    (e : PrimitiveRealZero) (he : selectedPageZero P Q = some e)
    (hsame : samePrimitiveRealCharacter e χ) : (e.modulus : ℝ) ≤ R := by
  by_contra hnot
  have hlarge : R < (e.modulus : ℝ) := lt_of_not_ge hnot
  have hmem : d ∈ largeConductorKernelCandidates e.modulus := by
    rw [hsame.1]
    exact mem_largeConductorKernelCandidates d χ.modulus N hN χ.positive hNq hqN hdN hqd
  have heq : pageKernelExclusion P Q R = largeConductorKernelCandidates e.modulus := by
    simp only [pageKernelExclusion, he, ite_eq_left hlarge]
  exact hout (heq ▸ hmem)


theorem page_kernel_exclusion_count (P : PublishedProgressionInput) (Q : ℕ) (R E : ℝ)
    (S T : Finset ℤ) (f g : ℤ → ℤ) (hE : 0 ≤ E)
    (hcount : ∀ q : ℕ, R < (q : ℝ) →
      (((S.product T).filter fun z => f z.1 * g z.2 ∈ largeConductorKernelCandidates q).card : ℝ) ≤ E) :
    (((S.product T).filter fun z => f z.1 * g z.2 ∈ pageKernelExclusion P Q R).card : ℝ) ≤ E := by
  cases he : selectedPageZero P Q with
  | none => simpa only [pageKernelExclusion, he, Finset.notMem_empty, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero] using hE
  | some e =>
    by_cases hlarge : R < (e.modulus : ℝ)
    · simpa only [pageKernelExclusion, he, ite_eq_left hlarge] using hcount e.modulus hlarge
    · simpa only [pageKernelExclusion, he, ite_eq_right hlarge, Finset.notMem_empty,
        Finset.filter_false, Finset.card_empty, Nat.cast_zero] using hE

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PageKernelPopulation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem exists_page_kernel_population_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : PublishedProgressionInput) (Q₀ : ℕ) (R : ℝ)
      (S T : Finset ℤ) (f g : ℤ → ℤ) (r s : ℤ → ℕ) (m : ℕ) (h : ℤ) (X : ℝ),
      0 < R → 0 < m → 0 ≤ X →
      (∀ x ∈ S, f x ≠ 0) → (∀ y ∈ T, g y ≠ 0) →
      h.natAbs.Coprime m →
      (∀ x ∈ S, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ y ∈ T, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ X) →
      (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ X) →
      (∀ x ∈ S, ∀ y ∈ T, (f x).natAbs.Coprime (g y).natAbs) →
      (((S.product T).filter fun z => f z.1 * g z.2 ∈ pageKernelExclusion P Q₀ R).card : ℝ) ≤
        C * (X / Real.sqrt R + 2 * Real.sqrt (X * m) + m) := by
  obtain ⟨C, hC, hbound⟩ := exists_exceptional_kernel_family_bound
  refine ⟨C, hC, ?_⟩
  intro P Q₀ R S T f g r s m h X hR hm hX hf hg hred hr hs hspanS hspanT hcross
  apply page_kernel_exclusion_count P Q₀ R _ S T f g (by positivity)
  intro q hq
  have hqpos : 0 < q := by
    have hh : (0 : ℝ) < q := hR.trans hq
    exact_mod_cast hh
  have hb := hbound S T f g r s m q h X hm hqpos hX hf hg hred hr hs hspanS hspanT hcross
  have hquot : X / Real.sqrt (q : ℝ) ≤ X / Real.sqrt R :=
    div_le_div_of_nonneg_left hX (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hq.le)
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/PagePopulationDecay.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics


theorem exists_page_population_error_cutoff :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L η : ℝ, L₀ ≤ L → η ≤ 1 / 1000 →
      ∀ m : ℕ, (m : ℝ) ≤ Real.exp (η * L) →
        Real.exp L / Real.sqrt (L ^ (100 : ℕ)) +
            2 * Real.sqrt (Real.exp L * m) + m ≤
          4 * (Real.exp L / L ^ (40 : ℕ)) := by
  have hpoly := (isLittleO_pow_exp_pos_mul_atTop 40
    (by norm_num : (0 : ℝ) < 1 / 4)).bound (by norm_num : (0 : ℝ) < 1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hpoly
  refine ⟨max 1 M, le_max_left _ _, ?_⟩
  intro L η hL hη m hm
  have hL1 : 1 ≤ L := (le_max_left 1 M).trans hL
  have hL0 : 0 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hM' := hM L ((le_max_right 1 M).trans hL)
  have hpower : L ^ (40 : ℕ) ≤ Real.exp ((1 / 4 : ℝ) * L) := by
    apply (le_abs_self (L ^ (40 : ℕ))).trans
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul] using hM'
  have hmain : Real.exp ((3 / 4 : ℝ) * L) ≤ Real.exp L / L ^ (40 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hLp 40)).mpr
    have h := mul_le_mul_of_nonneg_left hpower
      (Real.exp_pos ((3 / 4 : ℝ) * L)).le
    rw [← Real.exp_add] at h
    have hsum : (3 / 4 : ℝ) * L + (1 / 4 : ℝ) * L = L := by ring
    rwa [hsum] at h
  have hmhalf : (m : ℝ) ≤ Real.exp ((1 / 2 : ℝ) * L) := by
    apply hm.trans
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmthree : (m : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * L) := by
    apply hm.trans
    apply Real.exp_le_exp.mpr
    nlinarith
  have hsqrt : Real.sqrt (Real.exp L * m) ≤ Real.exp ((3 / 4 : ℝ) * L) := by
    have hmul := mul_le_mul_of_nonneg_left hmhalf (Real.exp_pos L).le
    have h := Real.sqrt_le_sqrt hmul
    have heq : Real.exp L * Real.exp ((1 / 2 : ℝ) * L) =
        (Real.exp ((3 / 4 : ℝ) * L)) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1
      ring
    rw [heq, Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h
  have hsqrt100 : Real.sqrt (L ^ (100 : ℕ)) = L ^ (50 : ℕ) := by
    rw [show L ^ (100 : ℕ) = (L ^ (50 : ℕ)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hleading : Real.exp L / Real.sqrt (L ^ (100 : ℕ)) ≤
      Real.exp L / L ^ (40 : ℕ) := by
    rw [hsqrt100]
    exact div_le_div_of_nonneg_left (Real.exp_pos L).le (pow_pos hLp 40)
      (pow_le_pow_right₀ hL1 (by omega : 40 ≤ 50))
  have hsqrt' := hsqrt.trans hmain
  have hm' := hmthree.trans hmain
  linarith


set_option maxRecDepth 4096 in
theorem exists_page_population_decay :
    ∃ C L₀ : ℝ, 0 < C ∧ 1 ≤ L₀ ∧
      ∀ (P : PublishedProgressionInput) (Q₀ : ℕ) (L η : ℝ),
      L₀ ≤ L → η ≤ 1 / 1000 →
      ∀ (S T : Finset ℤ) (f g : ℤ → ℤ) (r s : ℤ → ℕ) (m : ℕ) (h : ℤ),
      0 < m → (m : ℝ) ≤ Real.exp (η * L) →
      (∀ x ∈ S, f x ≠ 0) → (∀ y ∈ T, g y ≠ 0) →
      h.natAbs.Coprime m →
      (∀ x ∈ S, f x * (r x : ℤ) ^ 2 = (m : ℤ) * x - h) →
      (∀ y ∈ T, g y * (s y : ℤ) ^ 2 = (m : ℤ) * y - h) →
      (∀ x ∈ S, ∀ y ∈ S, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      (∀ x ∈ T, ∀ y ∈ T, |((x - y : ℤ) : ℝ)| ≤ Real.exp L) →
      (∀ x ∈ S, ∀ y ∈ T, (f x).natAbs.Coprime (g y).natAbs) →
      (((S.product T).filter fun z =>
        f z.1 * g z.2 ∈ pageKernelExclusion P Q₀ (L ^ (100 : ℕ))).card : ℝ) ≤
        C * (Real.exp L / L ^ (40 : ℕ)) := by
  obtain ⟨C, hC, hbound⟩ := exists_page_kernel_population_bound
  obtain ⟨L₀, hL₀, hcut⟩ := exists_page_population_error_cutoff
  refine ⟨4 * C, L₀, by positivity, hL₀, ?_⟩
  intro P Q₀ L η hL hη S T f g r s m h hm hmupper hf hg hred hr hs hspanS hspanT hcross
  have hLp : 0 < L := lt_of_lt_of_le (by linarith : (0 : ℝ) < L₀) hL
  let R : ℝ := L ^ (100 : ℕ)
  have hR : 0 < R := pow_pos (a := L) hLp 100
  change (((S.product T).filter fun z =>
    f z.1 * g z.2 ∈ pageKernelExclusion P Q₀ R).card : ℝ) ≤
      4 * C * (Real.exp L / L ^ (40 : ℕ))
  have hb := hbound P Q₀ R S T f g r s m h (Real.exp L)
    hR hm (Real.exp_pos L).le hf hg hred hr hs hspanS hspanT hcross
  calc
    _ ≤ C * (Real.exp L / Real.sqrt R +
        2 * Real.sqrt (Real.exp L * m) + m) := hb
    _ ≤ C * (4 * (Real.exp L / L ^ (40 : ℕ))) :=
      mul_le_mul_of_nonneg_left (hcut L η hL hη m hmupper) hC.le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SplitMassNumerics.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem exp_neg_twelve_fifths_le : Real.exp (-(12 / 5 : ℝ)) ≤ 1 / 11 := by
  have he : (11 : ℝ) ≤ Real.exp (12 / 5) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 5) 10)
    norm_num [Finset.sum_range_succ]
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  linarith


theorem split_prime_tail_factor_bound (Q : ℕ) (L : ℝ) (hQ : 0 < Q) (hL : 0 < L)
    (hlog : (12 / 25 : ℝ) * L ≤ Real.log (Q : ℝ)) :
    (Q : ℝ) ^ (-(10 / L) / 2) ≤ 1 / 11 := by
  have hneg : -(5 / L) ≤ (0 : ℝ) := neg_nonpos.mpr (div_nonneg (by norm_num) hL.le)
  have hm := mul_le_mul_of_nonpos_right hlog hneg
  have hid : ((12 / 25 : ℝ) * L) * -(5 / L) = -(12 / 5 : ℝ) := by
    field_simp
    ring
  rw [hid] at hm
  rw [Real.rpow_def_of_pos (by exact_mod_cast hQ)]
  have he : Real.log (Q : ℝ) * (-(10 / L) / 2) ≤ -(12 / 5 : ℝ) := by
    convert hm using 1
    ring
  exact (Real.exp_le_exp.mpr he).trans exp_neg_twelve_fifths_le

theorem split_mass_numeric_margin (L C B E t : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hCsmall : C ≤ L / 10000) (hBsmall : B ≤ L / 10000)
    (hEsmall : E ≤ L / 10000) (ht : t ≤ 1 / 11) :
    (3 / 100 : ℝ) * L ≤ (L / 10 - C - B) / 2 - t * (L / 5 + C) - E := by
  have hfactor : 0 ≤ L / 5 + C := by positivity
  have hprod := mul_le_mul_of_nonneg_right ht hfactor
  nlinarith

theorem split_prime_mass_of_small_errors (d : ℤ) (D Q Y : ℕ)
    (L C B : ℝ) (hL : 0 < L) (hQ : 0 < Q) (hC : 0 ≤ C)
    (hCsmall : C ≤ L / 10000) (hBsmall : B ≤ L / 10000)
    (hEsmall : (Y : ℝ) + Real.log D / Y ≤ L / 10000)
    (hlog : (12 / 25 : ℝ) * L ≤ Real.log (Q : ℝ))
    (hmass : (1 / ((1 + 10 / L) - 1) - C - B) / 2 -
      (Q : ℝ) ^ (-((1 + 10 / L) - 1) / 2) * (2 / ((1 + 10 / L) - 1) + C) -
      (Y + Real.log D / Y) ≤
      ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
        Real.log p / (p : ℝ)) :
    (3 / 100 : ℝ) * L ≤
      ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
        Real.log p / (p : ℝ) := by
  have hfrac : 1 / ((1 + 10 / L) - 1) = L / 10 := by
    field_simp
    ring
  have hfrac2 : 2 / ((1 + 10 / L) - 1) = L / 5 := by
    field_simp
    ring
  rw [hfrac, hfrac2, add_sub_cancel_left] at hmass
  exact (split_mass_numeric_margin L C B _ _ hL.le hC hCsmall hBsmall hEsmall
    (split_prime_tail_factor_bound Q L hQ hL hlog)).trans hmass

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/SplitPrimeAfterExclusion.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def splitPrimeMassLower (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (A K C ε : ℝ) (Q₀ Q D Y : ℕ) (R s : ℝ) : ℝ :=
  (1 / (s - 1) - C -
    (2 * zeroComparisonConstant P * Real.log (4 * (Q₀ : ℝ)) +
      K * R ^ ε + H.errorConstant + A + 2)) / 2 -
    (Q : ℝ) ^ (-(s - 1) / 2) * (2 / (s - 1) + C) - (Y + Real.log D / Y)


theorem split_prime_mass_after_exclusion (P : PublishedProgressionInput)
    (H : PublishedRealZeroInput P) (hSiegel : PublishedSiegelBound)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A K C : ℝ, 0 < A ∧ 0 < K ∧ 0 < C ∧
      ∀ (d : ℤ) (Q₀ Q D Y : ℕ) (R s : ℝ),
        Squarefree d.natAbs → 2 < d.natAbs →
        2 ≤ Q₀ → 4 * d.natAbs ≤ Q₀ → 0 < Q → 0 < D → 0 < Y →
        d.natAbs ∣ D → 0 ≤ R →
        2 * (A + H.errorConstant) ≤ Real.log (4 * (Q₀ : ℝ)) →
        1 < s → s ≤ 2 → s ≤ 1 + 1 / Real.log (4 * (Q₀ : ℝ)) →
        d ∉ pageKernelExclusion P Q₀ R →
        splitPrimeMassLower P H A K C ε Q₀ Q D Y R s ≤
          ∑ p ∈ (Nat.primesLE Q).filter (fun p => ¬p ∣ D ∧ jacobiSym d p = 1),
            Real.log p / (p : ℝ) := by
  obtain ⟨A, K, C, hA, hK, hC, hmass⟩ := retained_split_prime_mass P H hSiegel ε hε
  refine ⟨A, K, C, hA, hK, hC, ?_⟩
  intro d Q₀ Q D Y R s hsf hd hQ₀ hdQ₀ hQ hD hY hdD hR hsize hs hs2 hss hout
  obtain ⟨χ, N, hN, hNq, hqN, hdN, hqd, _, hbound⟩ := hmass d hsf hd
  apply hbound Q₀ Q D Y R s hQ₀ hdQ₀ hQ hD hY hdD hR hsize hs hs2 hss
  exact page_kernel_retention P Q₀ R d χ N (by omega) hNq hqN hdN hqd hout

end Ostmann

end OAI

end
