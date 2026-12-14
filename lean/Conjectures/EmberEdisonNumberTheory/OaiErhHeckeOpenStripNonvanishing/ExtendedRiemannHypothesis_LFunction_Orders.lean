import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeContinuation.HeckeTransport
import Conjectures.EmberEdisonNumberTheory.OaiErhArtinContinuation.LFunction.Nonvanishing
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithCFT
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing.Transcendence_Arith_Artin_AnalyticLead

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/Orders.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Arith NumberField Artin CFT
open scoped Classical

variable {K : IntermediateField ℚ ℂ} [NumberField K]

section Hecke

 
private theorem cyclic_character (χ : GalChar K) :
    ((1 : GalChar χ.H).toArtin.ind χ.le_H).character =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.character := by
  simp only [Char.toArtin_character]
  refine character_ind_sum χ.le_H (fun j : Fin (orderOf χ) => χ ^ (j.val + 1)) 1 ?_ ?_ ?_
  · intro j
    apply CFT.Char.ext
    intro g
    have hg : inclusion_GK χ.le_H g ∈ χ.ker := by
      rw [← χ.GKrel_H]
      exact g.property
    change (χ ^ (j.val + 1)) (inclusion_GK χ.le_H g) = 1
    rw [Char.pow_apply, χ.mem_ker.mp hg, one_pow]
  · intro j k hjk
    change χ ^ (j.val + 1) = χ ^ (k.val + 1) at hjk
    rw [pow_succ, pow_succ] at hjk
    exact Fin.ext (pow_injOn_Iio_orderOf j.isLt k.isLt (mul_right_cancel hjk))
  · exact (Fintype.card_fin _).trans χ.finrank_H.symm

variable [ComplexTheory]

 
private theorem cyclic_order (χ : GalChar K) (S : Finset (FinPlace K)) (s : ℂ) :
    (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s =
      ∑ j : Fin (orderOf χ), (χ ^ (j.val + 1)).toArtin.ordL S s := by
  rw [← ordL_ind]
  exact (isAdditive_ordL S s).of_sum Finset.univ
    (fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin)
    (cyclic_character χ)

variable [Thesis.LTheory.{0}] [Reciprocity]

private theorem ordL_nonneg (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    0 ≤ χ.toArtin.ordL S s := by
  rw [← WithTop.coe_nonneg, ← ordL_eq, Euler.complex_char _ χ.match_hecke]
  exact (χ.hecke.L_analyticAt S (fun _ => hs)).meromorphicOrderAt_nonneg

 
private theorem ordL_le (χ : GalChar K) (S : Finset (FinPlace K)) {s : ℂ} (hs : s ≠ 1) :
    χ.toArtin.ordL S s ≤
      (1 : GalChar χ.H).toArtin.ordL (overPlaces (inc χ.le_H) S) s := by
  rw [cyclic_order]
  simpa using Finset.single_le_sum
    (f := fun j : Fin (orderOf χ) => (χ ^ (j.val + 1)).toArtin.ordL S s)
    (fun _ _ => ordL_nonneg _ S hs) (Finset.mem_univ ⟨0, χ.orderOf_pos⟩)

 
theorem heckeNonvanishing_of_trivial [Existence]
    (h : ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (s : ℂ),
      0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → (1 : Hecke F).L ∅ s ≠ 0) :
    HeckeNonvanishing := by
  intro K inst ψ S s hlo hhi hoff
  have hs : s ≠ 1 := by rintro rfl; exact lt_irrefl _ hhi
  obtain ⟨χ, hm⟩ := Existence.exists_match ψ
  rw [← Euler.complex_char _ hm, complexL_val_ne_iff]
  apply le_antisymm ((ordL_le χ S hs).trans _) (ordL_nonneg χ S hs)
  refine le_of_eq ?_
  rw [← complexL_val_ne_iff, Euler.complex_char _ Match.one, Hecke.L_excision]
  refine mul_ne_zero (h _ _ hlo hhi hoff) ?_
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => Hecke.eulerDen_ne_zero _ _ hlo.ne'

end Hecke

 
theorem artinNonvanishing_of_hecke [Thesis.LTheory.{0}] [Reciprocity] [ComplexTheory]
    (h : HeckeNonvanishing) : ArtinNonvanishing := by
  intro K inst ρ S s hlo hhi hoff
  rw [complexL_val_ne_iff]
  apply (isAdditive_ordL S s).twoOfThree.brauer
  intro F inst' e χ
  rw [ordL_ind, ← complexL_val_ne_iff, Euler.complex_char _ χ.match_hecke]
  exact h _ _ _ _ hlo hhi hoff

end OAI.NumberTheory.ExtendedRiemannHypothesis
