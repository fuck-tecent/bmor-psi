import Conjectures.Goldbach.Ogp14SecondUnion14.Tail
import Conjectures.Erdos.Ea14DegreeOneCount

open Finset FiniteLevel NumberField Module Filter
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma rational_count (bound : ℕ) : ((EAOne.one ℚ bound).card : ℝ) ≤ (primesTo bound).card := by
  rw [← EAOne.sum_one]
  have eq : ((primesTo bound).card : ℝ) = ∑ val ∈ Icc 2 bound, if val.Prime then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]; rfl
  rw [eq]
  apply sum_le_sum
  intro val _
  split
  · simpa using (EAOne.bucket_le ℚ val).2
  · rename_i notPrime
    have empty : EAOne.bucket ℚ val = ∅ := by
      apply eq_empty_of_forall_notMem
      intro ideal mem
      obtain ⟨hi,eq⟩ := mem_filter.mp mem
      exact notPrime (eq ▸ (EAOne.mem_one.mp hi).2.2.2)
    simp [EAOne.a,empty]

theorem field_upper : ∃ cost : ℝ, 0 < cost ∧ ∀ (field : Type) [Field field] [NumberField field]
    (bound : ℕ), 3 ≤ bound → ((EAOne.one field bound).card : ℝ) ≤ (primesTo bound).card +
      cost * Real.sqrt bound * (Real.log |(discr field : ℝ)| +
        ((finrank ℚ field : ℝ) + 1) * Real.log (2 * bound)) := by
  obtain ⟨cost,hc,estimate⟩ := Conjectures.Erdos.Ea14DegreeOneCount
  refine ⟨cost,hc,?_⟩
  intro field _ _ bound large
  have main (ext : Type) [Field ext] [NumberField ext] :
      |((EAOne.one ext bound).card : ℝ) - ∫ arg in (2 : ℝ)..bound, (Real.log arg)⁻¹| ≤
        cost * Real.sqrt bound * (Real.log |(discr ext : ℝ)| +
          (finrank ℚ ext : ℝ) * Real.log (2 * bound)) := by
    simpa only [Nat.floor_natCast,EAOne.one,EAOne.pool] using estimate ext bound (by exact_mod_cast large)
  have rat := (abs_le.mp (main ℚ)).1
  rw [discr_rat, finrank_self, Int.cast_one, abs_one, Real.log_one, Nat.cast_one, one_mul, zero_add] at rat
  linarith [(abs_le.mp (main field)).2,rational_count bound]

def losses (pts : Points) (param : ℤ) (idx bound : ℕ) :=
  (primesTo bound).filter fun prime => pass (W := model) (packet pts param) idx prime ∧
    ¬ pass (W := model) (packet pts param) (idx+1) prime

lemma losses_empty (pts : Points) (param : ℤ) {idx : ℕ} (notPrime : ¬ (idx+1).Prime) (bound : ℕ) :
    losses pts param idx bound = ∅ := by
  apply eq_empty_of_forall_notMem
  intro prime mem
  obtain ⟨_,⟨hq,disc,points,red,tests⟩,fail⟩ := mem_filter.mp mem
  apply fail
  exact ⟨hq,disc,points,red, fun ell hell le => tests ell hell
    (by have ne : ell ≠ idx + 1 := fun eq => notPrime (eq ▸ hell); omega)⟩

def multiplicity (idx : ℕ) : ℝ := (idx : ℝ) * (idx+1)

def FieldWitness (pts : Points) (param : ℤ) : Prop :=
  ∃ coeff : ℝ, 0 < coeff ∧ ∀ᶠ idx : ℕ in atTop, (idx+1).Prime →
    ∃ (field : Type) (_ : Field field) (_ : NumberField field), ∀ bound : ℕ, idx+1 ≤ bound →
      Real.log |(discr field : ℝ)| + ((finrank ℚ field : ℝ) + 1) * Real.log (2 * bound) ≤
        coeff * multiplicity idx * (idx+1) * Real.log (2 * bound) ∧
      multiplicity idx * (losses pts param idx bound).card ≤
        ((EAOne.one field bound).card : ℝ) + coeff * multiplicity idx

def errorScale (bound : ℕ) := Real.sqrt bound * Real.log (2 * bound)

lemma errorScale_ge {bound : ℕ} (large : 3 ≤ bound) : 1 ≤ errorScale bound := by
  have hi : (3 : ℝ) ≤ bound := by exact_mod_cast large
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith))
    ((Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9]))

lemma layer_estimate {pts : Points} {param : ℤ} (witness : FieldWitness pts param) :
    ∃ cost : ℝ, 0 < cost ∧ ∀ᶠ idx : ℕ in atTop, ∀ bound : ℕ, idx + 1 ≤ bound →
      ((losses pts param idx bound).card : ℝ) ≤
        (primesTo bound).card / multiplicity idx + cost * (idx+1) * errorScale bound := by
  obtain ⟨coeff,hc,hw⟩ := witness
  obtain ⟨absCost,ha,upper⟩ := field_upper
  refine ⟨absCost * coeff + coeff, by positivity, ?_⟩
  filter_upwards [hw,eventually_ge_atTop 2] with idx hfield hi
  intro bound hb
  have large : 3 ≤ bound := by omega
  have pos : 0 < multiplicity idx := by unfold multiplicity; positivity
  have aux : 1 ≤ ((idx : ℝ) + 1) * errorScale bound :=
    one_le_mul_of_one_le_of_one_le (by simp) (errorScale_ge large)
  by_cases prime : (idx+1).Prime
  · obtain ⟨field,instField,instNum,hd⟩ := hfield prime
    obtain ⟨disc,main⟩ := hd bound hb
    have extra := (upper field bound large).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left disc (by positivity)) _)
    apply (mul_le_mul_iff_right₀ pos).mp
    rw [mul_add, mul_div_cancel₀ _ pos.ne']
    have pay := mul_le_mul_of_nonneg_left aux (mul_pos hc pos).le
    unfold errorScale at *
    linarith only [extra,main,pay]
  · rw [losses_empty pts param prime,card_empty,Nat.cast_zero]
    have : 0 ≤ errorScale bound := zero_le_one.trans (errorScale_ge large)
    positivity

lemma reciprocal_sum {small large : ℕ} (hs : 0 < small) (le : small ≤ large) (val : ℝ) :
    ∑ idx ∈ Ico small large, val / multiplicity idx = val / small - val / large := by
  have eq (idx : ℕ) (h : idx ∈ Ico small large) : val / multiplicity idx =
      (-val / ((idx+1 : ℕ) : ℝ)) - (-val / (idx : ℝ)) := by
    have pos := hs.trans_le (mem_Ico.mp h).1
    unfold multiplicity
    push_cast
    field_simp
    ring
  rw [sum_congr rfl eq, sum_Ico_sub (fun idx => -val / (idx : ℝ)) le]
  ring

def dropSet (pts : Points) (param : ℤ) (small large bound : ℕ) :=
  (primesTo bound).filter fun prime => pass (W := model) (packet pts param) small prime ∧
    ¬ pass (W := model) (packet pts param) large prime

lemma drop_subset (pts : Points) (param : ℤ) (small large bound : ℕ) :
    dropSet pts param small large bound ⊆ (Ico small large).biUnion (fun idx => losses pts param idx bound) := by
  intro prime mem
  obtain ⟨hprime,first,last⟩ := mem_filter.mp mem
  have existsBad : ∃ idx, ¬ pass (W := model) (packet pts param) idx prime := ⟨large,last⟩
  let stop := Nat.find existsBad
  have notPass := Nat.find_spec existsBad
  have gt : small < stop := lt_of_not_ge fun le => notPass (nested _ _ _ le prime first)
  have le : stop ≤ large := Nat.find_min' existsBad last
  have passBefore : pass (W := model) (packet pts param) (stop-1) prime := by
    exact not_not.mp (Nat.find_min existsBad (show stop - 1 < stop by omega))
  refine mem_biUnion.mpr ⟨stop-1,mem_Ico.mpr (by omega),mem_filter.mpr ⟨hprime,passBefore,?_⟩⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ stop)]
  exact notPass

theorem drop_estimate {pts : Points} {param : ℤ} (witness : FieldWitness pts param) :
    ∃ cost : ℝ, 0 < cost ∧ ∀ᶠ small : ℕ in atTop, ∀ large bound : ℕ, small ≤ large → large ≤ bound →
      ((dropSet pts param small large bound).card : ℝ) ≤
        (primesTo bound).card / (small : ℝ) + cost * (large : ℝ)^2 * errorScale bound := by
  obtain ⟨cost,hc,main⟩ := layer_estimate witness
  obtain ⟨start,hh⟩ := eventually_atTop.mp main
  refine ⟨cost,hc,?_⟩
  filter_upwards [eventually_ge_atTop 3, eventually_ge_atTop start] with small hs hstart
  intro large bound le hb
  have pos : 0 ≤ errorScale bound := zero_le_one.trans (errorScale_ge (by omega))
  refine le_trans (Nat.cast_le.mpr ((card_le_card (drop_subset _ _ _ _ _)).trans card_biUnion_le)) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ idx ∈ Ico small large,
        ((primesTo bound).card / multiplicity idx + cost * large * errorScale bound) := by
      apply sum_le_sum
      intro idx hi
      obtain ⟨low,high⟩ := mem_Ico.mp hi
      refine (hh idx (by omega) bound (by omega)).trans ?_
      gcongr
      exact_mod_cast high
    _ ≤ _ := by
      rw [sum_add_distrib, reciprocal_sum (by omega) le, sum_const, nsmul_eq_mul, Nat.card_Ico]
      apply add_le_add (sub_le_self _ (by positivity))
      calc
        _ ≤ (large : ℝ) * (cost * large * errorScale bound) := by gcongr; exact Nat.sub_le _ _
        _ = _ := by ring

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
