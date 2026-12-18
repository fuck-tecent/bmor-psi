import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.ElementWeights

/-! At most one marked prime can divide an irreducible on the outer
scale. We check the sign for every single marked digit, in both classes. -/
open Finset
open scoped Classical
noncomputable section
namespace Disc35
open Grid Weights UniqueFactorizationMonoid

private theorem split_F {g : Prop} {w v : ℝ} {hp : 0 < v}
    (h : 0 < (splitData g w v hp).F) : g := by
  by_contra hn
  simp [splitData,hn] at h

theorem positive_F_irreducible {X : ℕ} {a : R} (h : 0 < (data_of_element X a).F) :
    Irreducible a := by
  unfold data_of_element at h
  split at h
  · exact split_F h
  · exact False.elim (lt_irrefl (0:ℝ) h)

theorem positive_F_rough {X : ℕ} {a : R} (h : 0 < (data_of_element X a).F) :
    Rough X (prin a) := by
  by_contra hn
  rw [data_of_element,ite_eq_right hn] at h
  exact lt_irrefl _ h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem singleton_check :
    part true (fun _ => 0) = Cert.unit ∧ part false (fun _ => 0) = 0 ∧
    (List.range 22).all (fun i =>
      let c := fun j => [i+1].count j
      decide (part false c ≤ part true c)) = true := by decide +kernel

theorem no_mark_value {c : ℕ → ℕ} (h : ∀ i, 1 ≤ i → i ≤ 22 → c i = 0) :
    value c = 1 := by
  rw [value,part_congr true h,part_congr false h,singleton_check.1,singleton_check.2.1]
  norm_num [Cert.unit]

theorem good_singleton_sign {c : ℕ → ℕ} (k : ℕ)
    (h : ∀ i, 1 ≤ i → i ≤ 22 → c i = [k].count i) : 0 ≤ value c := by
  by_cases hk : 1 ≤ k ∧ k ≤ 22
  · have he := of_decide_eq_true (List.all_eq_true.mp singleton_check.2.2 (k-1)
      (List.mem_range.mpr (by omega)))
    rw [Nat.sub_add_cancel hk.1] at he
    rw [value,part_congr true h,part_congr false h]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr he)) (by positivity)
  rw [no_mark_value (fun i h1 h2 => by
    rw [h i h1 h2]; simp [show k ≠ i by omega])]
  exact zero_le_one

theorem unmarked_of_large {X : ℕ} {p : Idl} (hp : 25 < coord X p) : 22 < label X p := by
  have hh : 11 ≤ binOf (coord X p) := by
    by_contra! h
    exact hp.not_ge (((binOf_eq (show binOf (coord X p) < 14 by omega)).mp rfl).2.trans
      (by exact_mod_cast (bin_bounds _).2.2 h))
  unfold label digit
  omega

theorem factors_single {p : Idl} (hp : Prime p) : normalizedFactors p = {p} := by
  simpa using normalizedFactors_prod_of_prime (m:={p}) (by simp [hp])

theorem prime_value {X : ℕ} {p : Idl} (hp : Prime p) (hl : 25 < coord X p) :
    value (countsOf X p) = 1 := by
  apply no_mark_value
  intro i _ hi
  have hh := unmarked_of_large hl
  simp [countsOf,factors_single hp,show i ≠ label X p by omega]

theorem pair_value {X : ℕ} {p q : Idl} (hp : Prime p) (hq : Prime q)
    (hl : 25 < coord X q) : 0 ≤ value (countsOf X (p*q)) := by
  apply good_singleton_sign (label X p)
  intro i _ hi
  have hh := unmarked_of_large hl
  rw [countsOf,normalizedFactors_mul hp.ne_zero hq.ne_zero,factors_single hp,factors_single hq,
    Multiset.map_add,Multiset.map_singleton,Multiset.map_singleton,Multiset.count_add]
  have he : Multiset.count i ({label X q} : Multiset ℕ) = 0 :=
    Multiset.count_eq_zero.mpr (by simp; omega)
  rw [he,add_zero]
  exact Multiset.coe_count i [label X p]

theorem good_sign {X : ℕ} {a : R} (ha : Irreducible a) (h : 50 < coord X (prin a)) :
    0 ≤ value (countsOf X (prin a)) := by
  rcases (irreducible_iff _).mp ha with hp|⟨p,q,hp,hq,_,_,he⟩
  · rw [prime_value hp (by linarith)]; exact zero_le_one
  rw [he] at h ⊢
  rw [coord_mul X hp.ne_zero hq.ne_zero] at h
  by_cases hl : 25 < coord X q
  · exact pair_value hp hq hl
  rw [mul_comm]
  exact pair_value hq hp (by linarith)

private theorem split_good {g : Prop} (hg : g) {w v : ℝ} (hw : 0 ≤ w) (hp : 0 < v) :
    (splitData g w v hp).F = w ∧ (splitData g w v hp).P = 0 ∧
    (splitData g w v hp).N = 0 ∧ (splitData g w v hp).J = 0 := by
  simp [splitData,hg,max_eq_left hw,max_eq_right (neg_nonpos.mpr hw)]

theorem good_channels {X : ℕ} {a : R} (ha : Irreducible a) (h : 50 < coord X (prin a)) :
    (data_of_element X a).F = (data_of_element X a).W ∧
    (data_of_element X a).P = 0 ∧ (data_of_element X a).N = 0 ∧
    (data_of_element X a).J = 0 := by
  have hw := good_sign ha h
  unfold data_of_element
  split
  · rw [vector_W]
    exact split_good ha hw _
  simp [Signed.Data.W,Weights.zero]

end Disc35
end
