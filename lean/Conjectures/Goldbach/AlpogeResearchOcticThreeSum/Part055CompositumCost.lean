import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part008UniformBound
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part061NegligibleFieldCost
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part084Factorization
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part046NFLaws

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.ABC.DiscriminantBound
section

/-!
# Bounding the discriminant with a basis of small house

A rational basis of algebraic integers with all conjugates bounded by
`exp A` gives a bound for the field discriminant via the trace pairing.
The change of basis argument follows Mathlib's
`Algebra.discr_eq_discr_of_toMatrix_coeff_isIntegral`.
-/

noncomputable section

namespace OAI.NumberTheory.ABC

open NumberField OAI.NumberTheory.Transcendence.Arith Module Real

variable {K : Type*} [Field K] [NumberField K]

private def gram (x y : Fin (finrank ℚ K) → K) : Matrix (Fin (finrank ℚ K)) (Fin (finrank ℚ K)) ℚ :=
  Matrix.of fun i j => Algebra.trace ℚ K (x i * y j)

private lemma gram_self_det (x : Fin (finrank ℚ K) → K) :
    (gram x x).det = Algebra.discr ℚ x := rfl

private lemma trace_le {x : K} {A : ℝ} (h : ∀ v : InfinitePlace K, v x ≤ exp A) :
    ‖Algebra.trace ℚ K x‖ ≤ exp (log (finrank ℚ K) + A) := by
  rw [← norm_algebraMap' ℂ, trace_eq_sum_embeddings, exp_add,
    exp_log (by exact_mod_cast Module.finrank_pos)]
  refine (norm_sum_le ..).trans ?_
  exact (Finset.sum_le_sum (fun σ _ => h (InfinitePlace.mk σ.toRingHom))).trans_eq (by
    simp [AlgHom.card])

private lemma gram_det_bound {x y : Fin (finrank ℚ K) → K}
    (hx : ∀ i, IsIntegral ℤ (x i)) (hy : ∀ i, IsIntegral ℤ (y i))
    {A : ℝ} (ha : ∀ i (v : InfinitePlace K), v (x i) ≤ exp A)
    {B : Fin (finrank ℚ K) → ℝ} (hb : ∀ i (v : InfinitePlace K), v (y i) ≤ exp (B i)) :
    ∃ d : ℤ, (d : ℚ) = (gram x y).det ∧
      |(d : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + A) + ∑ i, B i) := by
  have hi : IsIntegral ℤ (gram x y).det :=
    IsIntegral.det (fun i j => Algebra.isIntegral_trace ((hx i).mul (hy j)))
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  refine ⟨d, hd, ?_⟩
  obtain ⟨w⟩ : Nonempty (InfinitePlace ℚ) := inferInstance
  have aw (r : ℚ) : Gauge.abv (Place.inf w) r = ‖r‖ := by
    rw [Gauge.abv_place]
    change w r = _
    simpa only [Rat.cast_id] using w.map_ratCast r
  have g := Gauge.abv_det_le (Gauge.isSeminorm_abv (Place.inf w)) (gram x y)
    (fun _ => log (finrank ℚ K) + A) B (by
      intro i j
      rw [aw, add_assoc]
      refine trace_le (fun v => ?_)
      rw [map_mul, exp_add]
      exact mul_le_mul (ha i v) (hb j v) (v.val.nonneg _) (exp_pos _).le)
  rw [aw, ← hd, Gauge.arch_eq (by rfl), Fintype.card_fin, Finset.sum_const] at g
  convert g using 1
  · simp [Int.norm_eq_abs]
  · simp
    ring_nf

/-- Absolute discriminant of an integral lattice basis (not necessarily of
the full lattice) dominates that of the field. -/
private lemma abs_field_discr_le (b : Basis (Fin (finrank ℚ K)) ℚ K)
    (h : ∀ i, IsIntegral ℤ (b i)) :
    |(discr K : ℚ)| ≤ |Algebra.discr ℚ b| := by
  classical
  let e := b.indexEquiv (integralBasis K)
  let c := b.reindex e
  let P := (integralBasis K).toMatrix c
  have key : Algebra.discr ℚ b = P.det ^ 2 * discr K := by
    calc
      _ = Algebra.discr ℚ c := by rw [show c = b.reindex e from rfl, Basis.coe_reindex,
        Algebra.discr_reindex]
      _ = _ := by
        rw [coe_discr, ← Algebra.discr_of_matrix_vecMul]
        unfold P
        rw [Basis.toMatrix_map_vecMul]
  have hi : IsIntegral ℤ P.det := by
    apply IsIntegral.det
    intro i j
    let x : 𝓞 K := ⟨c j, by unfold c; rw [Basis.reindex_apply]; exact h _⟩
    unfold P
    rw [Basis.toMatrix_apply]
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K x) i)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  change (d : ℚ) = _ at hd
  rw [← hd] at key
  have nd : d ≠ 0 := fun h => Algebra.discr_not_zero_of_basis ℚ b (by simp [key, h])
  rw [key, abs_mul, abs_pow]
  exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀
    (by exact_mod_cast Int.one_le_abs nd))

variable (b : Basis (Fin (finrank ℚ K)) ℚ K) (h : ∀ i, IsIntegral ℤ (b i)) {A : ℝ}
  (ha : ∀ i (v : InfinitePlace K), v (b i) ≤ exp A)
include h ha

private lemma determinant :
    ∃ D : ℤ, (D : ℚ) = Algebra.discr ℚ b ∧
      |(D : ℝ)| ≤ exp ((finrank ℚ K) * (2 * log (finrank ℚ K) + 2 * A)) := by
  obtain ⟨D, hD, g⟩ := gram_det_bound h h ha (B := fun _ => A) ha
  refine ⟨D, hD.trans (gram_self_det b), ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at g
  convert g using 2
  ring

lemma logRootDiscriminant_le_of_basis : logRootDiscriminant K ≤ 2 * log (finrank ℚ K) + 2 * A := by
  obtain ⟨D, hD, g⟩ := determinant b h ha
  rw [logRootDiscriminant, div_le_iff₀' (by exact_mod_cast Module.finrank_pos),
    log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast discr_ne_zero K))]
  have hd := abs_field_discr_le b h
  rw [← hD] at hd
  exact le_trans (by exact_mod_cast hd) g

end OAI.NumberTheory.ABC

end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Sufficiency.CompositumCost
section

/-!
# Cost upon adjoining a fixed number field

For Theorem C. In place of Main's comparison of generator costs under
compositum we need a comparison for the headline field cost itself:
`bound_sup_cost` lets us adjoin a fixed field if we first ask for `u / 2` in
place of `u`. Indeed, short integral bases (here meaning bases over ℚ)
give a short integral spanning family for the compositum, bounding its
root discriminant up to polynomial dependence on absolute degree. The
log of that extra factor is affordable by varying u. No linear disjointness
is assumed.

We use the short basis theorem `SpanCost.small_basis` of the provided
Transcendence library (and a similar short-basis extraction pattern), and
`ABC.logRootDiscriminant_le_of_basis` of the ABC library, both for unbounded
degree. Compare Mathlib's proof of `IntermediateField.finiteDimensional_sup`
for the product-map trick and range computation.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Four

open NumberField Module Real OAI.NumberTheory.Transcendence.Exponential.RR.K

private lemma bound_of_small_spanning {L : Type} [Field L] [NumberField L]
    {S : Set L} {A : ℝ} (hs : Submodule.span ℚ S = ⊤)
    (h : ∀ x ∈ S, IsIntegral ℤ x ∧ ∀ w : InfinitePlace L, w x ≤ exp A) :
    normalizedLogDiscriminant L ≤ 2 * log (finrank ℚ L) + 2 * A := by
  let b := Basis.ofSpan hs.ge
  let c := b.reindex (b.indexEquiv (finBasis ℚ L))
  have hc i : c i ∈ S := by
    rw [show c i = _ from b.reindex_apply _ i]
    exact Basis.ofSpan_subset hs.ge (Set.mem_range_self _)
  exact OAI.NumberTheory.ABC.logRootDiscriminant_le_of_basis c (fun i => (h _ (hc i)).1) (fun i => (h _ (hc i)).2)

private lemma exp_scale (L : Type) [Field L] [NumberField L] :
    exp (log 64 + normalizedLogDiscriminant L) = 64 * rootDiscr L := by
  have hl : normalizedLogDiscriminant L = log (rootDiscr L) := by
    rw [SpanCost.log_rootDiscr, normalizedLogDiscriminant, log_abs]
  rw [hl, exp_add, exp_log (by norm_num),
    exp_log (zero_lt_one.trans_le (SpanCost.root_one_le L))]

variable {Ω : Type} [Field Ω] [CharZero Ω] (E k : IntermediateField ℚ Ω)

open scoped TensorProduct
open Algebra.TensorProduct IntermediateField

/-
The `productMap` range calculation in `basic_bound` is adapted from
`IntermediateField.finiteDimensional_sup` in Mathlib.FieldTheory.IntermediateField.Adjoin.Basic.
Copyright (c) 2020 Thomas Browning, Patrick Lutz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Patrick Lutz
-/
private lemma basic_bound [NumberField E] [NumberField k] [NumberField ↥(E ⊔ k)] :
    normalizedLogDiscriminant ↥(E ⊔ k) ≤
      2 * log (finrank ℚ ↥(E ⊔ k)) +
      2 * ((log 64 + normalizedLogDiscriminant E) + (log 64 + normalizedLogDiscriminant k)) := by
  obtain ⟨b, hb⟩ := SpanCost.small_basis E
  obtain ⟨c, hc⟩ := SpanCost.small_basis k
  let f := productMap E.val k.val
  have hf : f.range = (E ⊔ k).toSubalgebra := by
    rw [productMap_range, range_val, range_val, sup_toSubalgebra_of_left]
  let g : E ⊗[ℚ] k →ₐ[ℚ] ↥(E ⊔ k) :=
    f.codRestrict _ (fun x => hf ▸ Set.mem_range_self x)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨y, hy⟩ : x.val ∈ f.range := hf.symm ▸ x.property
    exact ⟨y, Subtype.ext hy⟩
  have hS : Submodule.span ℚ (g.toLinearMap '' Set.range (b.tensorProduct c)) = ⊤ := by
    rw [← Submodule.map_span, Basis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact hg
  let iE := inclusion (show E ≤ E ⊔ k from le_sup_left)
  let ik := inclusion (show k ≤ E ⊔ k from le_sup_right)
  apply bound_of_small_spanning hS
  rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
  rw [Basis.tensorProduct_apply, show g.toLinearMap (b i ⊗ₜ[ℚ] c j) =
    iE (b i) * ik (c j) from Subtype.ext (productMap_apply_tmul ..)]
  constructor
  · exact ((hb i).1.map iE).mul ((hc j).1.map ik)
  intro w
  have hi : w (iE (b i)) ≤ exp (log 64 + normalizedLogDiscriminant E) := by
    rw [exp_scale]
    exact (hb i).2 (w.comap iE.toRingHom)
  have hj : w (ik (c j)) ≤ exp (log 64 + normalizedLogDiscriminant k) := by
    rw [exp_scale]
    exact (hc j).2 (w.comap ik.toRingHom)
  rw [map_mul, exp_add]
  exact mul_le_mul hi hj (w.val.nonneg _) (exp_pos _).le

private lemma scalar {d c δ v : ℝ} (hd : 1 ≤ d) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hv : 0 < v) :
    1 + 2 * (log d + δ + c) ≤
      (1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + δ)) := by
  have he : d ^ v ≤ d ^ v * (1 + δ) := le_mul_of_one_le_right (by positivity) (by linarith)
  have hk := (one_le_rpow hd hv.le).trans he
  have ha : log d ≤ v⁻¹ * (d ^ v * (1 + δ)) := by
    apply (log_le_rpow_div (by positivity) hv).trans
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left he (by positivity)
  have hb : δ ≤ d ^ v * (1 + δ) :=
    (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (one_le_rpow hd hv.le))
  have hc' : c ≤ c * (d ^ v * (1 + δ)) := le_mul_of_one_le_right hc hk
  linear_combination hk + 2 * ha + 2 * hb + 2 * hc'

/-- For fixed `k`, `cost (u / 2) (E ⊔ k)` is bounded by a constant times `cost u E`. -/
theorem bound_sup_cost [NumberField k] {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, ∀ (E : IntermediateField ℚ Ω) [NumberField E] [NumberField ↥(E ⊔ k)],
      cost (u / 2) ↥(E ⊔ k) ≤ C * cost u E := by
  let v := u / 2
  let n : ℝ := finrank ℚ k
  let c := log n + normalizedLogDiscriminant k + 2 * log 64
  have hv : 0 < v := half_pos hu
  have hn : 1 ≤ n := by unfold n; exact_mod_cast finrank_pos
  have hk : 0 ≤ normalizedLogDiscriminant k := OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨n ^ v * (1 + 2 * (v⁻¹ + 1 + c)), ?_⟩
  intro E _ _
  let d : ℝ := finrank ℚ E
  let D : ℝ := finrank ℚ ↥(E ⊔ k)
  have hd : 1 ≤ d := by unfold d; exact_mod_cast finrank_pos
  have hD : 0 < D := by unfold D; exact_mod_cast finrank_pos
  have hr : D ≤ d * n := by unfold D d n; exact_mod_cast E.finrank_sup_le k
  have hl : log D ≤ log d + log n := by
    rw [← log_mul (by positivity) (by positivity)]
    exact log_le_log hD hr
  have h : normalizedLogDiscriminant ↥(E ⊔ k) ≤ 2 * (log d + normalizedLogDiscriminant E + c) := by
    unfold c
    linear_combination basic_bound E k + 2 * hl
  have hs := (add_le_add_right h 1).trans (scalar hd hc (OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _) hv)
  calc
    cost (u / 2) ↥(E ⊔ k)
        ≤ (d * n) ^ v * ((1 + 2 * (v⁻¹ + 1 + c)) * (d ^ v * (1 + normalizedLogDiscriminant E))) :=
          mul_le_mul (rpow_le_rpow hD.le hr hv.le) hs
            (add_nonneg zero_le_one (OAI.NumberTheory.ABC.logRootDiscriminant_nonneg _)) (by positivity)
    _ = _ := by
      rw [mul_rpow (by positivity) (by positivity), cost,
        show (finrank ℚ E : ℝ) = d from rfl, show u = v + v by unfold v; ring,
        rpow_add (by positivity)]
      ring

end OAI.NumberTheory.Vojta.Unbounded.Four

end
