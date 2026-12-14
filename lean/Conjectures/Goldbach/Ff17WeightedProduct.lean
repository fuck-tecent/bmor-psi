import Mathlib
open Polynomial Finset
open scoped Classical

private theorem degreeBudget (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2))
    (hi : ∀ p ∈ P, Irreducible p) (hn : H ≠ 0) :
    (∑ p ∈ P with p ∣ H, p.natDegree) ≤ H.natDegree := by
  classical
  have mon : ∀ p ∈ P, p.Monic := by
    intro p hp
    exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) _ (leadingCoeff_ne_zero.mpr (hi p hp).ne_zero)
  rw [← natDegree_prod _ (fun p => p) (fun p hp => (hi p (mem_filter.mp hp).1).ne_zero)]
  apply natDegree_le_of_dvd _ hn
  refine Finset.prod_dvd_of_coprime ?_ (fun p hp => (mem_filter.mp hp).2)
  intro p hp q hq hne
  have a := (mem_filter.mp hp).1
  have b := (mem_filter.mp hq).1
  exact ((hi p a).isCoprime_or_dvd q).resolve_right fun h =>
    hne (eq_of_monic_of_associated (mon p a) (mon q b)
      (((hi p a).dvd_irreducible_iff_associated (hi q b)).mp h))

private theorem geoBudget (P : Finset (Polynomial (ZMod 2))) :
    (∑ p ∈ P, (3/8 : ℝ)^p.natDegree) ≤ 8 := by
  classical
  let S := P.image natDegree
  rw [← sum_fiberwise_of_maps_to (s := P) (t := S) (g := natDegree)
    (fun p hp => mem_image_of_mem _ hp)]
  calc
    _ ≤ ∑ d ∈ S, 2 * (3/4 : ℝ)^d := by
      apply sum_le_sum
      intro d hd
      let T := P.filter (fun p => p.natDegree = d)
      have hc : T.card ≤ 2^(d+1) := by
        have h := card_le_card_of_injOn (s := T) (t := univ)
          (fun p (i : Fin (d+1)) => p.coeff i) (fun _ _ => mem_univ _) (by
            intro p hp q hq h
            apply (ext_iff_natDegree_le (n := d) (mem_filter.mp hp).2.le (mem_filter.mp hq).2.le).mpr
            intro i hi
            exact congrFun h ⟨i, by omega⟩)
        simpa [Fintype.card_fun, ZMod.card] using h
      calc
        _ = ∑ _p ∈ T, (3/8 : ℝ)^d := sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
        _ = (T.card : ℝ) * (3/8 : ℝ)^d := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ)^(d+1) * (3/8 : ℝ)^d := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
        _ = _ := by rw [pow_succ, mul_right_comm, ← mul_pow]; ring_nf
    _ ≤ 8 := by
      rw [← mul_sum]
      have h := (summable_geometric_of_lt_one (r := (3/4 : ℝ)) (by norm_num) (by norm_num)).sum_le_tsum S (by intros; positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      linarith

set_option maxHeartbeats 800000 in
private theorem costBound (d : ℕ) (hd : 0 < d) (b : Prop) [Decidable b] :
    Real.sqrt ((2 : ℝ)^d) * |if b then 1/((2 : ℝ)^d-1) else -1/((2 : ℝ)^d-1)^2| ≤
      131072 * (3/8 : ℝ)^d + (if b then (d : ℝ)/32 else 0) := by
  have h2 : (2 : ℝ) ≤ 2^d := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd
  have hv : 0 < (2 : ℝ)^d - 1 := by linarith
  have hs : Real.sqrt ((2 : ℝ)^d) ≤ (3/2 : ℝ)^d := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  by_cases hb : b
  · rw [ite_eq_left hb, ite_eq_left hb, abs_of_pos (by positivity), ← mul_div_assoc, mul_one]
    apply le_trans (b := 2 * (3/4 : ℝ)^d)
    · apply (div_le_iff₀ hv).mpr
      calc
        _ ≤ (3/2 : ℝ)^d := hs
        _ = 2 * (3/4 : ℝ)^d * (2^d / 2) := by
          rw [show (3/2 : ℝ) = 3/4 * 2 by norm_num, mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    by_cases hl : 16 ≤ d
    · have h := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num) hl
      have hd' : (16 : ℝ) ≤ d := by exact_mod_cast hl
      linarith [show 0 ≤ (3/8 : ℝ)^d by positivity]
    · have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show d ≤ 16 by omega)
      rw [show (3/4 : ℝ) = 2 * (3/8) by norm_num, mul_pow, ← mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  · rw [ite_eq_right hb, ite_eq_right hb, add_zero, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < ((2 : ℝ)^d-1)^2), ← mul_div_assoc, mul_one]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (3/2 : ℝ)^d := hs
      _ = 4 * (3/8 : ℝ)^d * (2^d / 2)^2 := by
        rw [show (3/2 : ℝ) = 3/8 * 2^2 by norm_num, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)

theorem Conjectures.Goldbach.Ff17WeightedProduct : (by
  classical
  exact
    let w := fun (H p : Polynomial (ZMod 2)) =>
      let v := (2 : ℝ)^p.natDegree - 1
      if p ∣ H then 1/v else -1/v^2
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P : Finset (Polynomial (ZMod 2))) (H : Polynomial (ZMod 2)),
      (∀ p ∈ P, Irreducible p) → H ≠ 0 → H.natDegree ≤ n →
      (∏ p ∈ P, (1 + Real.sqrt ((2 : ℝ)^p.natDegree) * |w H p|)) ≤ (2 : ℝ)^(n/8)) := by
  classical
  refine ⟨100000000, ?_⟩
  intro n hn P H hi hH hdeg
  let f := fun p : Polynomial (ZMod 2) =>
    131072 * (3/8 : ℝ)^p.natDegree + (if p ∣ H then (p.natDegree : ℝ)/32 else 0)
  apply le_trans (b := ∏ p ∈ P, Real.exp (f p))
  · apply Finset.prod_le_prod₀
    · intros
      positivity
    intro p hp
    rw [add_comm]
    exact (add_le_add_left (costBound _ (hi p hp).natDegree_pos (p ∣ H)) 1).trans (Real.add_one_le_exp _)
  rw [← Real.exp_sum]
  have hb : (∑ p ∈ P, f p) ≤ 131072 * 8 + (n : ℝ)/32 := by
    unfold f
    rw [sum_add_distrib, ← mul_sum, ← sum_filter, ← sum_div]
    apply add_le_add (mul_le_mul_of_nonneg_left (geoBudget P) (by norm_num))
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast (degreeBudget P H hi hH).trans hdeg
  calc
    _ ≤ Real.exp (↑(n/8 : ℕ) * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      have h : (n : ℝ) ≤ 8 * ↑(n/8 : ℕ) + 7 := by exact_mod_cast (show n ≤ 8*(n/8)+7 by omega)
      have hh : (100000000 : ℝ) ≤ n := by exact_mod_cast hn
      have hl := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (n/8))
      linarith
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
