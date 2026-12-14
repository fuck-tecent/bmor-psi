import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveRadicalInvariance.Unbounded_RadicalProperties
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Unbounded_LocalRadical
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical.Unbounded_ProjectiveRadical
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Basic
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part032Budget
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Geometry_ArithmeticJacobian_Ramification

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open Filter Function OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith
variable {ι E : Type} [Field E] [NumberField E]

section
lemma tupleHeight_eq [Finite ι] (a : ι → E) : tupleHeight a = projectiveHeight a :=
  (projectiveHeight_eq (Set.finite_range a)).symm

lemma tupleHeight_nonneg [Finite ι] (a : ι → E) : 0 ≤ tupleHeight a := by
  rw [tupleHeight_eq]
  exact projectiveHeight_nonneg _

lemma tupleHeight_map {L : Type} [Field L] [NumberField L] [Finite ι]
    (j : E →+* L) (a : ι → E) : tupleHeight (fun i => j (a i)) = tupleHeight a := by
  rw [tupleHeight_eq, tupleHeight_eq, projectiveHeight_map]

lemma localRad_nonneg (a : ι → E) (v : Place E) : 0 ≤ localRad a v := by
  unfold localRad
  split
  · exact le_rfl
  · exact step_nonneg _

lemma localRad_le (a : ι → E) (v : Place E) : localRad a v ≤ step v := by
  unfold localRad
  split
  · exact step_nonneg _
  · exact le_rfl

lemma localRad_inf (a : ι → E) (v : NumberField.InfinitePlace E) :
    localRad a (.inf v) = 0 := by
  unfold localRad
  split <;> rfl

lemma localRad_eq_zero {a : ι → E} {v : Place E} (h : ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = 0 := ite_eq_left h

lemma localRad_eq_step {a : ι → E} {v : Place E} (h : ¬ ∀ i j, v.abv (a i) = v.abv (a j)) :
    localRad a v = step v := ite_eq_right h

lemma localRad_fin [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    HasFiniteSupport (localRad a) := by
  have h : ∀ᶠ v : Place E in cofinite, ∀ i, v.abv (a i) = 1 :=
    eventually_all.mpr fun i => Place.eventually_one (ha i)
  exact eventually_cofinite.mp <| h.mono fun _ hv =>
    localRad_eq_zero fun i j => (hv i).trans (hv j).symm

end

private lemma abv_eq_iff (v : FinPlace E) (x y : E) :
    (Place.fin v).abv x = (Place.fin v).abv y ↔ v.valuation E x = v.valuation E y := by
  rw [Place.abv_fin, le_antisymm_iff, v.abv_le_iff, v.abv_le_iff, ← le_antisymm_iff]

section
lemma finite_radical_places [Finite ι] {a : ι → E} (ha : ∀ i, a i ≠ 0) :
    {v : FinPlace E | ¬ ∀ i j, v.valuation E (a i) = v.valuation E (a j)}.Finite := by
  have hi : Injective (Place.fin : FinPlace E → Place E) := fun _ _ h => Place.fin.inj h
  refine ((localRad_fin ha).preimage hi.injOn).subset ?_
  intro v h
  change localRad a (.fin v) ≠ 0
  rw [localRad_eq_step (fun h' => h fun i j => (abv_eq_iff v _ _).mp (h' i j))]
  exact (step_fin_pos v).ne'

lemma radical_eq_mean (a : ι → E) : radical a = Gauge.mean (localRad a) := by
  let f (v : Place E) := v.weight * localRad a v
  change _ = ∑ᶠ v, f v
  symm
  calc
    ∑ᶠ v, f v = ∑ᶠ v ∈ Set.range Place.fin, f v := by
      rw [finsum_mem_def]
      refine finsum_congr fun v => ?_
      cases v with
      | fin w => rw [Set.indicator_of_mem (Set.mem_range_self _)]
      | inf w => simp [Set.indicator, f, localRad_inf]
    _ = ∑ᶠ w, f (.fin w) := finsum_mem_range (fun _ _ h => Place.fin.inj h)
    _ = radical a := by
      unfold radical
      refine finsum_congr fun w => ?_
      dsimp only [f]
      split
      · rename_i h
        rw [localRad_eq_zero (fun i j => (abv_eq_iff w _ _).mpr (h i j)), mul_zero]
      · rename_i h
        rw [localRad_eq_step (fun hh => h fun i j => (abv_eq_iff w _ _).mp (hh i j))]
        exact weight_mul_step w

lemma radical_nonneg (a : ι → E) : 0 ≤ radical a := by
  rw [radical_eq_mean, Gauge.mean_place]
  exact finsum_nonneg fun v => mul_nonneg v.weight_pos.le (localRad_nonneg a v)

lemma localRad_smul (a : ι → E) {t : E} (ht : t ≠ 0) (v : Place E) :
    localRad (t • a) v = localRad a v := by
  classical
  unfold localRad
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' (v.abv.pos ht).ne']

end
end OAI.NumberTheory.Vojta.Unbounded
