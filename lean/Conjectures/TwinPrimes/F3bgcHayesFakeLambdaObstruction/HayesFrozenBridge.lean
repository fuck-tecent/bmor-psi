import Conjectures.Goldbach.FqMonicThreeIrreducibles.TraceCorePart1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

namespace HayesFrozen

noncomputable def vonM3 (F : Polynomial (ZMod 3)) : ℝ :=
  if ¬F.Monic ∨ F.natDegree = 0 then 0 else
    let fac := (normalizedFactors F).toFinset
    if fac.card = 1 then ((∑ p ∈ fac, p.natDegree : ℕ) : ℝ) else 0

theorem primePower_of_singleton {F : Polynomial (ZMod 3)} (hm : F.Monic)
    (hc : (normalizedFactors F).toFinset.card = 1) :
    FqMonicThree.TracePolynomial.IsMonicPrimePower (ZMod 3) F := by
  classical
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
  have hmem : p ∈ normalizedFactors F := by
    apply Multiset.mem_toFinset.mp
    rw [hp]
    simp
  obtain ⟨hi, hpm, _⟩ := (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp hmem
  have heq : normalizedFactors F = Multiset.replicate (normalizedFactors F).card p := by
    apply Multiset.eq_replicate_card.mpr
    intro q hq
    have hq' := Multiset.mem_toFinset.mpr hq
    rw [hp] at hq'
    exact Finset.mem_singleton.mp hq'
  refine ⟨p, hpm, hi, (normalizedFactors F).card, ?_, ?_⟩
  · exact Multiset.card_pos_iff_exists_mem.mpr ⟨p, hmem⟩
  · have hprod := (prod_normalizedFactors_eq hm.ne_zero).trans hm.normalize_eq_self
    rw [heq, Multiset.prod_replicate] at hprod
    exact hprod.symm

theorem vonM3_eq_polyMangoldt {F : Polynomial (ZMod 3)} (hm : F.Monic) :
    vonM3 F = (FqMonicThree.TracePolynomial.polyMangoldt (ZMod 3) F : ℝ) := by
  classical
  by_cases hpp : FqMonicThree.TracePolynomial.IsMonicPrimePower (ZMod 3) F
  · obtain ⟨p, hpm, hi, e, he, rfl⟩ := hpp
    have hdeg : (p ^ e).natDegree ≠ 0 := by
      rw [natDegree_pow]
      exact Nat.mul_ne_zero (ne_of_gt he) (ne_of_gt hi.natDegree_pos)
    rw [FqMonicThree.TracePolynomial.polyMangoldt_eq_of_pow hpm hi he]
    have hfac : (normalizedFactors (p ^ e)).toFinset = {p} := by
      rw [hi.normalizedFactors_pow, hpm.normalize_eq_self]
      ext q
      simp [he.ne']
    unfold vonM3
    rw [if_neg (not_or.mpr ⟨not_not.mpr hm, hdeg⟩)]
    dsimp only
    rw [hfac]
    simp only [Finset.card_singleton, ite_true, Finset.sum_singleton]
  · have hc : (normalizedFactors F).toFinset.card ≠ 1 :=
      fun hc => hpp (primePower_of_singleton hm hc)
    have hz : FqMonicThree.TracePolynomial.polyMangoldt (ZMod 3) F = 0 := by
      by_contra hz
      exact hpp ((FqMonicThree.TracePolynomial.polyMangoldt_ne_zero_iff (K := ZMod 3) F).mp hz)
    unfold vonM3
    split_ifs with h
    · simp only [hz, Nat.cast_zero]
    · dsimp only
      rw [if_neg hc, hz]
      simp only [Nat.cast_zero]

theorem shifted_zero (n : ℕ) (F : Polynomial (ZMod 3)) :
    (if F.coeff (n - 1) = 0 then 3 * vonM3 F else 0) *
      (if (F + X ^ (n - 1)).coeff (n - 1) = 0 then
        3 * vonM3 (F + X ^ (n - 1)) else 0) = 0 := by
  by_cases h : F.coeff (n - 1) = 0
  · simp [h]
  · simp [h]

theorem reflected_zero (n : ℕ) (hn : 4 ≤ n) (F : Polynomial (ZMod 3)) :
    (if F.coeff (n - 1) = 0 then 3 * vonM3 F else 0) *
      (if (2 * X ^ n + X ^ (n - 1) - F).coeff (n - 1) = 0 then
        3 * vonM3 (2 * X ^ n + X ^ (n - 1) - F) else 0) = 0 := by
  have hne : n - 1 ≠ n := by omega
  by_cases h : F.coeff (n - 1) = 0
  · simp [coeff_sub, coeff_add, h, coeff_mul_X_pow, hne]
  · simp [h]

end HayesFrozen
