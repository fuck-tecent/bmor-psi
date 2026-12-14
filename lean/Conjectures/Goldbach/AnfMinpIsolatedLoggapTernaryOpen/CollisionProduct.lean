import Mathlib

namespace Goldbach.IsolatedLoggap

open Finset
open scoped BigOperators


noncomputable def collisionError (primes : Finset ℕ) (A : ℝ) (difference : ℤ) : ℝ :=
  (∏ p ∈ primes, (1 + if (p : ℤ) ∣ difference then A / (p : ℝ) else 0)) - 1



theorem collisionError_eq_sum_prime_subsets (primes : Finset ℕ) (A : ℝ) (difference : ℤ) :
    collisionError primes A difference =
      ∑ s ∈ ((primes.filter (fun p : ℕ => (p : ℤ) ∣ difference)).powerset.erase ∅),
        A ^ s.card / (∏ p ∈ s, (p : ℝ)) := by
  classical
  let selected := primes.filter (fun p : ℕ => (p : ℤ) ∣ difference)
  have hfilter :
      (∏ p ∈ selected, (1 + A / (p : ℝ))) =
        ∏ p ∈ primes, (1 + if (p : ℤ) ∣ difference then A / (p : ℝ) else 0) := by
    rw [show selected = primes.filter (fun p : ℕ => (p : ℤ) ∣ difference) from rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    split_ifs <;> simp
  have hexpand : (∏ p ∈ selected, (1 + A / (p : ℝ))) =
      ∑ s ∈ selected.powerset, A ^ s.card / (∏ p ∈ s, (p : ℝ)) := by
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_div_distrib, Finset.prod_const]
  rw [collisionError, ← hfilter, hexpand]
  have h := Finset.sum_erase_add selected.powerset
    (fun s : Finset ℕ => A ^ s.card / (∏ p ∈ s, (p : ℝ)))
    (Finset.mem_powerset.mpr (Finset.empty_subset selected))
  simp only [Finset.card_empty, pow_zero, Finset.prod_empty, div_one] at h
  change _ = ∑ s ∈ selected.powerset.erase ∅, _
  linarith

private lemma exp_le_one_add_twice {x : ℝ} (hx : 0 ≤ x) (hsmall : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  refine (Real.exp_bound_div_one_sub_of_interval hx (by linarith)).trans ?_
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).2
  nlinarith [mul_nonneg hx (show 0 ≤ 1 - 2 * x by linarith)]


private lemma prod_row_sums_le_average {ι κ : Type*} (rows : Finset ι)
    (columns : Finset κ) (hcolumns : columns.Nonempty) (w : ι → κ → ℝ)
    (hw : ∀ i ∈ rows, ∀ j ∈ columns, 0 ≤ w i j)
    (hsmall : ∀ i ∈ rows, ∀ j ∈ columns, (columns.card : ℝ) * w i j ≤ 1 / 2) :
    (∏ i ∈ rows, (1 + ∑ j ∈ columns, w i j)) ≤
      (∑ j ∈ columns, ∏ i ∈ rows, (1 + 2 * (columns.card : ℝ) * w i j)) /
        (columns.card : ℝ) := by
  let n : ℝ := columns.card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hcolumns)
  have hweight : ∑ _j ∈ columns, n⁻¹ = 1 := by
    simp [n, nsmul_eq_mul, hn.ne']
  have hmean :
      (∑ j ∈ columns, n⁻¹ • (n * ∑ i ∈ rows, w i j)) = ∑ i ∈ rows, ∑ j ∈ columns, w i j := by
    simp only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    exact Finset.sum_comm
  have hjensen := convexOn_exp.map_sum_le
    (t := columns) (w := fun _ => n⁻¹) (p := fun j => n * ∑ i ∈ rows, w i j)
    (fun _ _ => inv_nonneg.mpr hn.le) hweight (fun _ _ => Set.mem_univ _)
  rw [hmean] at hjensen
  calc
    _ ≤ ∏ i ∈ rows, Real.exp (∑ j ∈ columns, w i j) := by
      apply Finset.prod_le_prod₀
      · exact fun i hi => add_nonneg zero_le_one (Finset.sum_nonneg (hw i hi))
      · intro i _
        simpa only [add_comm] using Real.add_one_le_exp (∑ j ∈ columns, w i j)
    _ = Real.exp (∑ i ∈ rows, ∑ j ∈ columns, w i j) := (Real.exp_sum _ _).symm
    _ ≤ ∑ j ∈ columns, n⁻¹ • Real.exp (n * ∑ i ∈ rows, w i j) := hjensen
    _ ≤ ∑ j ∈ columns, n⁻¹ * ∏ i ∈ rows, (1 + 2 * n * w i j) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [smul_eq_mul, Finset.mul_sum, Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      apply Finset.prod_le_prod₀ (fun i _ => Real.exp_nonneg _)
      intro i hi
      simpa only [mul_assoc] using
        exp_le_one_add_twice (mul_nonneg hn.le (hw i hi j hj)) (hsmall i hi j hj)
    _ = _ := by rw [← Finset.mul_sum, div_eq_inv_mul]


private lemma card_le_card_image_add_collisions {α β : Type*} [DecidableEq α]
    [DecidableEq β] (s : Finset α) (f : α → β) :
    s.card ≤ (s.image f).card + (s.offDiag.filter (fun v => f v.1 = f v.2)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    let old := s.offDiag.filter (fun v => f v.1 = f v.2)
    let new := (insert a s).offDiag.filter (fun v => f v.1 = f v.2)
    have hsub : old ⊆ new :=
      Finset.filter_subset_filter _ (Finset.offDiag_mono (Finset.subset_insert _ _))
    rw [card_insert_of_notMem ha, image_insert]
    change s.card + 1 ≤ (insert (f a) (s.image f)).card + new.card
    by_cases hf : f a ∈ s.image f
    · obtain ⟨b, hb, hba⟩ := mem_image.mp hf
      have hmem : (a, b) ∈ new := by
        have hab : a ≠ b := by
          intro h
          exact ha (h.symm ▸ hb)
        exact mem_filter.mpr
          ⟨mem_offDiag.mpr ⟨mem_insert_self _ _, mem_insert_of_mem hb, hab⟩,
            hba.symm⟩
      have hnot : (a, b) ∉ old := fun h => ha (mem_offDiag.mp (mem_filter.mp h).1).1
      have hlt : old.card < new.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hnot (h ▸ hmem)⟩)
      rw [insert_eq_of_mem hf]
      change s.card ≤ (s.image f).card + old.card at ih
      omega
    · rw [card_insert_of_notMem hf]
      have hle := card_le_card hsub
      change s.card ≤ (s.image f).card + old.card at ih
      omega




theorem sieve_product_collision_bounds (primes : Finset ℕ) {U V : Finset ℤ}
    (hUV : U ⊆ V) (hV : V.offDiag.Nonempty)
    (hlarge : ∀ p ∈ primes, 4 * V.offDiag.card ≤ p) :
    let baseline := ∏ p ∈ primes, (1 - (U.card : ℝ) / (p : ℝ))
    let surviving := ∏ p ∈ primes,
      (1 - ((U.image (fun u : ℤ => (u : ZMod p))).card : ℝ) / (p : ℝ))
    baseline ≤ surviving ∧ surviving ≤ baseline *
      (1 + (∑ v ∈ V.offDiag, collisionError primes (4 * (V.offDiag.card : ℝ)) (v.2 - v.1)) /
        (V.offDiag.card : ℝ)) := by
  classical
  dsimp only
  let n : ℝ := V.offDiag.card
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hV)
  let w (p : ℕ) (v : ℤ × ℤ) : ℝ := if (p : ℤ) ∣ v.2 - v.1 then 2 / (p : ℝ) else 0
  have hlargeReal (p : ℕ) (hp : p ∈ primes) : 4 * n ≤ (p : ℝ) := by
    dsimp only [n]
    exact_mod_cast hlarge p hp
  have hp (p : ℕ) (hp : p ∈ primes) : 0 < (p : ℝ) := by
    linarith [hlargeReal p hp]
  have hcardV : V.card ≤ V.offDiag.card := by
    obtain ⟨v, hv⟩ := hV
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hv
    have htwo : 2 ≤ V.card := Finset.one_lt_card.mpr ⟨v.1, ha, v.2, hb, hab⟩
    have hmul := Nat.mul_le_mul_right V.card htwo
    rw [Finset.offDiag_card]
    omega
  have hk (p : ℕ) (hp : p ∈ primes) : 2 * (U.card : ℝ) ≤ (p : ℝ) := by
    have hcard : U.card ≤ V.card := Finset.card_le_card hUV
    exact_mod_cast (show 2 * U.card ≤ p by linarith [hlarge p hp])
  have hbase (p : ℕ) (hmem : p ∈ primes) : 0 ≤ 1 - (U.card : ℝ) / (p : ℝ) := by
    apply sub_nonneg.mpr ((div_le_iff₀ (hp p hmem)).2 _)
    linarith [hk p hmem, (Nat.cast_nonneg U.card : 0 ≤ (U.card : ℝ))]
  constructor
  · apply Finset.prod_le_prod₀ hbase
    intro p hmem
    have hcard : ((U.image (fun u : ℤ => (u : ZMod p))).card : ℝ) ≤ U.card := by
      exact_mod_cast Finset.card_image_le
    linarith [div_le_div_of_nonneg_right hcard (hp p hmem).le]
  have local_upper (p : ℕ) (hmem : p ∈ primes) :
      1 - ((U.image (fun u : ℤ => (u : ZMod p))).card : ℝ) / (p : ℝ) ≤
        (1 - (U.card : ℝ) / (p : ℝ)) * (1 + ∑ v ∈ V.offDiag, w p v) := by
    let f := fun u : ℤ => (u : ZMod p)
    let hits := V.offDiag.filter (fun v => (p : ℤ) ∣ v.2 - v.1)
    have hsub : U.offDiag.filter (fun v => f v.1 = f v.2) ⊆ hits := by
      intro v hv
      obtain ⟨hv, he⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨offDiag_mono hUV hv,
        (ZMod.intCast_eq_intCast_iff_dvd_sub v.1 v.2 p).mp he⟩
    have hcount : (U.card : ℝ) ≤ (U.image f).card + (hits.card : ℝ) := by
      exact_mod_cast (card_le_card_image_add_collisions U f).trans
        (Nat.add_le_add_left (card_le_card hsub) _)
    have hdiff : 0 < (p : ℝ) - U.card := by linarith [hp p hmem, hk p hmem]
    have hsum : (∑ v ∈ V.offDiag, w p v) = (hits.card : ℝ) * (2 / (p : ℝ)) := by
      simp only [w, ← Finset.sum_filter, hits, Finset.sum_const, nsmul_eq_mul]
    have hcorrection :
        ((U.card : ℝ) - (U.image f).card) / ((p : ℝ) - U.card) ≤
          (hits.card : ℝ) * (2 / (p : ℝ)) := by
      apply (div_le_iff₀ hdiff).2
      have hfactor : 1 ≤ (2 / (p : ℝ)) * ((p : ℝ) - U.card) := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (hp p hmem)).2
        linarith [hk p hmem]
      nlinarith only [hcount, mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg hits.card : 0 ≤ (hits.card : ℝ))]
    calc
      _ = (1 - (U.card : ℝ) / (p : ℝ)) *
          (1 + ((U.card : ℝ) - (U.image f).card) / ((p : ℝ) - U.card)) := by
        field_simp [(hp p hmem).ne', hdiff.ne']
        ring
      _ ≤ _ := by
        rw [hsum]
        exact mul_le_mul_of_nonneg_left (by linarith [hcorrection]) (hbase p hmem)
  have hw (p : ℕ) (hmem : p ∈ primes) (v : ℤ × ℤ) : 0 ≤ w p v := by
    unfold w
    split_ifs
    · exact div_nonneg (by norm_num) (hp p hmem).le
    · rfl
  have hsmall (p : ℕ) (hmem : p ∈ primes) (v : ℤ × ℤ) : n * w p v ≤ 1 / 2 := by
    unfold w
    split_ifs
    · rw [← mul_div_assoc]
      apply (div_le_iff₀ (hp p hmem)).2
      linarith [hlargeReal p hmem]
    · simp
  have haverage :
      (∑ v ∈ V.offDiag, ∏ p ∈ primes, (1 + 2 * n * w p v)) / n =
        1 + (∑ v ∈ V.offDiag, collisionError primes (4 * n) (v.2 - v.1)) / n := by
    have hrow (v : ℤ × ℤ) :
        (∏ p ∈ primes, (1 + 2 * n * w p v)) =
          1 + collisionError primes (4 * n) (v.2 - v.1) := by
      unfold collisionError
      rw [add_sub_cancel]
      apply Finset.prod_congr rfl
      intro p _
      unfold w
      split_ifs <;> ring
    simp only [hrow, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    change (n + _) / n = 1 + _ / n
    rw [add_div, div_self hn.ne']
  calc
    _ ≤ ∏ p ∈ primes, (1 - (U.card : ℝ) / (p : ℝ)) *
        (1 + ∑ v ∈ V.offDiag, w p v) := by
      apply Finset.prod_le_prod₀ _ local_upper
      intro p hmem
      have hcard : ((U.image (fun u : ℤ => (u : ZMod p))).card : ℝ) ≤ U.card := by
        exact_mod_cast Finset.card_image_le
      linarith [hbase p hmem, div_le_div_of_nonneg_right hcard (hp p hmem).le]
    _ = _ * (∏ p ∈ primes, (1 + ∑ v ∈ V.offDiag, w p v)) := Finset.prod_mul_distrib
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg hbase)
      rw [← haverage]
      exact prod_row_sums_le_average primes V.offDiag hV w
        (fun p hp v _ => hw p hp v) (fun p hp v _ => hsmall p hp v)

end Goldbach.IsolatedLoggap
