import Conjectures.Goldbach.Ogp14SecondUnion14.Borel

open OAI.NumberTheory.Transcendence Arith.Prime.PIT NumberField Module Finset FiniteLevel Filter
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def AffineLayers (pts : Points) (param : ℤ) : Prop :=
  ∃ cnt : ℕ, ∀ᶠ idx : ℕ in atTop, ∀ [Fact (idx+1).Prime],
    ∃ (excluded : Finset ℕ) (quot : GQ →* Aff (idx+1)),
      ShortList excluded (idx+1) cnt ∧ CleanQuotient quot excluded ∧
      ∀ prime : Nat.Primes, prime.val ∉ excluded →
        pass (W := model) (packet pts param) idx prime.val →
        ¬ pass (W := model) (packet pts param) (idx+1) prime.val →
        (quot (Cyclic.F prime)).val ∈ ArtinTwo.special (idx+1) 1

lemma charge_primes (field : Type) [Field field] [NumberField field]
    {pts : Points} {param : ℤ} {idx bound : ℕ} (excluded : Finset ℕ)
    (lower : ∀ prime ∈ losses pts param idx bound, prime ∉ excluded →
      multiplicity idx ≤ EAOne.a field prime) :
    multiplicity idx * (losses pts param idx bound).card ≤
      ((EAOne.one field bound).card : ℝ) + (excluded.card : ℝ) * multiplicity idx := by
  let usable := losses pts param idx bound \ excluded
  have nonneg : 0 ≤ multiplicity idx := by unfold multiplicity; positivity
  have card : (losses pts param idx bound).card ≤ usable.card + excluded.card := by
    refine le_trans (card_le_card (show losses pts param idx bound ⊆ usable ∪ excluded from ?_))
      (card_union_le _ _)
    intro prime mem
    by_cases exc : prime ∈ excluded
    · exact mem_union_right _ exc
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem,exc⟩)
  have sub : usable ⊆ primesTo bound := fun _ mem => (mem_filter.mp (mem_sdiff.mp mem).1).1
  rw [mul_comm,← orbit_mass]
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) nonneg) ?_
  rw [Nat.cast_add,add_mul]
  apply add_le_add_left
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (fun prime mem => lower prime (mem_sdiff.mp mem).1 (mem_sdiff.mp mem).2)) ?_
  exact sum_le_sum_of_subset_of_nonneg sub fun prime _ _ => (EAOne.bucket_le field prime).1

lemma charge_dimension (idx : ℕ) [Fact (idx+1).Prime] :
    (borel (idx+1)).index ≤ (idx+1)^4 ∧
    ((borel (idx+1)).index : ℝ) ≤ 2 * multiplicity idx * (idx+1) ∧
    (1 : ℝ) ≤ multiplicity idx * (idx+1) := by
  have hi := (Fact.out : (idx+1).Prime).two_le
  have real : (1 : ℝ) ≤ idx := by exact_mod_cast (by omega : 1 ≤ idx)
  rw [borel_index]
  refine ⟨le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ?_,?_,?_⟩
  · rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · rw [Nat.cast_mul,Nat.cast_sub (by nlinarith : 1 ≤ (idx+1)^2)]
    push_cast
    unfold multiplicity
    rw [mul_assoc 2,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · unfold multiplicity
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le real (by linarith))
      (by linarith)

theorem witness_of_layers {pts : Points} {param : ℤ} (layers : AffineLayers pts param) :
    FieldWitness pts param := by
  obtain ⟨cnt,hc⟩ := layers
  refine ⟨10 * cnt + 3,by positivity,?_⟩
  filter_upwards [hc] with idx layer
  intro hp
  let _ : Fact (idx+1).Prime := ⟨hp⟩
  obtain ⟨excluded,quot,few,good,bad⟩ := layer
  obtain ⟨field,_,_,degree,supp,measure⟩ := fixed_field good (borel (idx+1))
  refine ⟨field,inferInstance,inferInstance,fun bound hb => ⟨?_,?_⟩⟩
  · obtain ⟨dim,le,one⟩ := charge_dimension idx
    rw [← degree] at dim le
    have major := log_discriminant field (by omega : 1 ≤ idx+1) dim
      ((card_le_card supp).trans few.1) (fun prime mem => few.2 prime (supp mem))
    have real : (idx : ℝ)+1 ≤ bound := by exact_mod_cast hb
    have logle := Real.log_le_log (show (0 : ℝ) < ↑(idx+1 : ℕ) by positivity)
      (show (↑(idx+1 : ℕ) : ℝ) ≤ 2 * bound by push_cast; linarith)
    have nonneg : 0 ≤ Real.log (2 * (bound : ℝ)) := Real.log_nonneg (by linarith)
    refine add_le_add_left (major.trans (mul_le_mul_of_nonneg_left logle (by positivity))) _ |>.trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ nonneg
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) cnt),le,one]
  · refine le_trans (charge_primes field excluded ?_) (add_le_add_right ?_ _)
    · intro prime mem out
      obtain ⟨inSet,test,fail⟩ := mem_filter.mp mem
      let pos : Nat.Primes := ⟨prime,(mem_filter.mp inSet).2⟩
      have mass := bad_mass (bad pos out test fail)
      rw [Nat.add_sub_cancel] at mass
      have eq := measure pos out
      rw [mul_comm] at eq
      have nz : (0 : ℝ) < Nat.card (borel (idx+1)) := by exact_mod_cast Nat.card_pos
      apply le_of_mul_le_mul_right _ nz
      change _ ≤ EAOne.a field pos.val * _
      rw [← eq]
      unfold multiplicity
      exact_mod_cast mass
    · have cn : (excluded.card : ℝ) ≤ cnt := by exact_mod_cast few.1
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) cnt])
        (by unfold multiplicity; positivity)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
