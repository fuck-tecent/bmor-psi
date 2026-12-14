import Conjectures.Goldbach.Ogp14FirstUnion13
import Conjectures.Goldbach.Ogp14FirstUnion17.SeCore

open Finset Filter
open scoped Classical Topology
noncomputable section
namespace FirstUnion.Seventeen

private lemma passes_subfamily (P : Fin 6 → E.Point) (T U : Finset ℤ) (hu : U ⊆ T)
    (hne : U.Nonempty) (S : Finset ℕ) (p : ℕ) :
    U ⊆ (T.filter fun t => Small.passes P {t} S p) ↔ Small.passes P U S p := by
  rw [Small.passes_iff P U hne]
  constructor
  · intro h t ht
    exact (Small.passes_iff P {t} (singleton_nonempty t) S p).mp
      (mem_filter.mp (h ht)).2 t (mem_singleton_self t)
  · intro h t ht
    refine mem_filter.mpr ⟨hu ht, (Small.passes_iff P {t} (singleton_nonempty t) S p).mpr ?_⟩
    intro u htu
    exact mem_singleton.mp htu ▸ h t ht

private lemma weighted_indicator (P : Fin 6 → E.Point) (T : Finset ℤ)
    (S : Finset ℕ) (p : ℕ) :
    (if 13 ≤ (T.filter fun t => Small.passes P {t} S p).card then w p else 0) =
    ∑ U ∈ T.powerset, (coeff U : ℝ) * (if Small.passes P U S p then w p else 0) := by
  let R := T.filter fun t => Small.passes P {t} S p
  have hsub : R ⊆ T := filter_subset _ _
  calc
    _ = (prize R : ℝ) * w p := by
      unfold prize R
      split <;> simp
    _ = _ := by
      rw [← coeff_sum, sub_indicator hsub coeff, Rat.cast_sum, sum_mul]
      refine sum_congr rfl fun U hU => ?_
      rcases U.eq_empty_or_nonempty with rfl | hn
      · simp [coeff_empty]
      have he : U ⊆ R ↔ Small.passes P U S p :=
        passes_subfamily P T U (mem_powerset.mp hU) hn S p
      by_cases hh : U ⊆ R
      · rw [ite_eq_left hh, ite_eq_left (he.mp hh)]
      · rw [ite_eq_right hh, ite_eq_right (mt he.mpr hh), Rat.cast_zero, zero_mul, mul_zero]

private lemma mass_expansion (P : Fin 6 → E.Point) (T : Finset ℤ)
    (S : Finset ℕ) (H : ℝ) (X : ℕ) :
    mass H X (fun p => 13 ≤ (T.filter fun t => Small.passes P {t} S p).card) =
      ∑ U ∈ T.powerset, (coeff U : ℝ) * mass H X (Small.passes P U S) := by
  simp only [mass, sum_filter, mul_sum]
  rw [sum_comm (s := T.powerset)]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : 13 ≤ (T.filter fun t => Small.passes P {t} S p).card
  · simpa only [ite_eq_left h] using weighted_indicator P T S p
  · simpa only [ite_eq_right h] using weighted_indicator P T S p

lemma value_limit (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (S : Finset ℕ) (hS : S ⊆ primes 3001)
    (H : ℝ) (hH : 0 < H) :
    Tendsto (fun X => mass H X (fun p => 13 ≤ (T.filter fun t => Small.passes P {t} S p).card))
      atTop (𝓝 ((value S T : ℝ) * H)) := by
  simp only [mass_expansion, value, Rat.cast_sum, sum_mul]
  refine tendsto_finsetSum _ fun U _ => ?_
  rw [Rat.cast_mul, mul_assoc]
  rcases U.eq_empty_or_nonempty with rfl | hn
  · simp only [coeff_empty, Rat.cast_zero, zero_mul]
    exact tendsto_const_nhds
  exact (Small.affine_density P hP hi hs U hn S (fun l hl => (mem_filter.mp (hS hl)).2)
    (.inl hS) H hH).const_mul _

lemma value_nonneg (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (S : Finset ℕ) (hS : S ⊆ primes 3001) :
    0 ≤ value S T := by
  have ht := value_limit P hP hi hs T S hS 1 zero_lt_one
  rw [mul_one] at ht
  have hn (X : ℕ) (f : ℕ → Prop) : 0 ≤ mass 1 X f :=
    sum_nonneg fun _ hp => wpos (mem_filter.mp hp).1
  have hv : 0 ≤ (value S T : ℝ) := ge_of_tendsto ht (Eventually.of_forall fun X => hn X _)
  exact_mod_cast hv

private lemma true_limit :
    Tendsto (fun X => mass 1 X (fun _ => True)) atTop (𝓝 1) := by
  have hr : Tendsto (FiniteLevel.ratio (fun _ => True)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with X hX
    have hx : 0 < (FiniteLevel.primesTo X).card :=
      card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hX⟩,Nat.prime_two⟩⟩
    have hx' : ((FiniteLevel.primesTo X).card : ℝ) ≠ 0 := by positivity
    simp [FiniteLevel.ratio, div_self hx']
  simpa only [mul_one] using Small.window_limit _ hr 1 zero_lt_one

/-- A prime outside the desired event contributes at most twelve singletons. -/
private lemma singletons_bound (P : Fin 6 → E.Point) (T : Finset ℤ)
    (S : Finset ℕ) (X : ℕ) :
    (∑ t ∈ T, mass 1 X (Small.passes P {t} S)) ≤
      12 * mass 1 X (fun _ => True) + ((T.card : ℝ) - 12) *
        mass 1 X (fun p => 13 ≤ (T.filter fun t => Small.passes P {t} S p).card) := by
  simp only [mass, sum_filter, mul_sum, ← sum_add_distrib, ite_true]
  rw [sum_comm (s := T)]
  refine sum_le_sum fun p hp => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  split
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (wpos hp)).trans_eq ?_
    ring
  · rename_i h
    rw [mul_zero, add_zero]
    have hle : (T.filter fun t => Small.passes P {t} S p).card ≤ 12 := by omega
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (wpos hp)

private lemma product_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) (S : Finset ℕ) (hS : S ⊆ primes 3001) :
    T.card * (∏ s ∈ S, Artin188.q s 1) ≤ 12 + ((T.card : ℚ) - 12) * value S T := by
  have hl : Tendsto (fun X => ∑ t ∈ T, mass 1 X (Small.passes P {t} S))
      atTop (𝓝 (∑ _ ∈ T, ((∏ s ∈ S, Artin188.q s 1 : ℚ) : ℝ))) := by
    refine tendsto_finsetSum _ fun t _ => ?_
    simpa only [residueCount, image_singleton, card_singleton, mul_one] using
      Small.affine_density P hP hi hs {t} (singleton_nonempty _) S
        (fun l hl => (mem_filter.mp (hS hl)).2) (.inl hS) 1 zero_lt_one
  have hr := (true_limit.const_mul 12).add
    ((value_limit P hP hi hs T S hS 1 zero_lt_one).const_mul ((T.card:ℝ) - 12))
  have h := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall (singletons_bound P T S))
  rw [sum_const, nsmul_eq_mul, mul_one, mul_one] at h
  exact_mod_cast h

private lemma from_product {n : ℕ} {a v : ℚ} (hv : 0 ≤ v)
    (ha : (967 : ℚ)/1000 ≤ a) (he : n * a ≤ 12 + ((n:ℚ) - 12) * v) :
    Artin190.base n ≤ v := by
  unfold Artin190.base
  split
  · exact hv
  · rename_i hn
    refine max_le hv ?_
    have hn' : 12 < (n : ℚ) := by exact_mod_cast (show 12 < n by omega)
    rw [sub_le_comm, le_div_iff₀ (sub_pos.mpr hn')]
    have h := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℚ) n)
    linarith only [h, he]

lemma base_bound (P : Fin 6 → E.Point) (hP : coords P) (hi : Independent P)
    (hs : Saturated P) (T : Finset ℤ) :
    Artin190.base T.card ≤ value ((Icc 8 3001).filter Nat.Prime) T := by
  have he : (Icc 8 3001).filter Nat.Prime ⊆ primes 3001 :=
    filter_subset_filter _ (Icc_subset_Icc (by decide) le_rfl)
  exact from_product (value_nonneg P hP hi hs T _ he) tail_one
    (product_bound P hP hi hs T _ he)

end FirstUnion.Seventeen
end
