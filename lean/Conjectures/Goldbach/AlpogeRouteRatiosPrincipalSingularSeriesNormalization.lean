import Mathlib

namespace PrincipalEulerNormalization
open Finset

noncomputable def A (c : ℝ) (n : ℕ) : ℝ :=
  if Odd n ∧ Squarefree n then ∏ p ∈ n.primeFactors, c / ((p : ℝ)-2) else 0

noncomputable def W (c : ℝ) (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then c / ((p : ℝ)-2) / p else 0

lemma odd_prime (n p : ℕ) (ho : Odd n) (hm : p ∈ n.primeFactors) : p.Prime ∧ 2 < p := by
  have hp := Nat.prime_of_mem_primeFactors hm
  have hd := Nat.dvd_of_mem_primeFactors hm
  refine ⟨hp, ?_⟩
  have h2 := hp.two_le
  by_contra! h
  obtain rfl : p = 2 := by omega
  obtain ⟨k,hk⟩ := hd
  obtain ⟨t,ht⟩ := ho
  omega

lemma A_nonneg {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 ≤ A c n := by
  unfold A
  split_ifs with h
  · apply prod_nonneg
    intro p hp
    have h2 : (2:ℝ) < p := by exact_mod_cast (odd_prime n p h.1 hp).2
    exact div_nonneg hc (by linarith)
  · rfl

lemma W_nonneg {c : ℝ} (hc : 0 ≤ c) (p : ℕ) : 0 ≤ W c p := by
  unfold W
  split_ifs with h
  · have hp : (2:ℝ) < p := by exact_mod_cast h.2
    exact div_nonneg (div_nonneg hc (by linarith)) (Nat.cast_nonneg _)
  · rfl

lemma W_range {c : ℝ} (hc : c ≤ 2) (n : ℕ) :
    ∑ p ∈ range (2*n+3), W c p ≤ 1 - 1/(2*(n:ℝ)+1) := by
  induction n with
  | zero => norm_num [W, sum_range_succ]
  | succ n ih =>
    have he : ¬ (2*n+4).Prime := by
      intro hp
      obtain ⟨v,hv⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hodd : W c (2*n+3) ≤ 1/(2*(n:ℝ)+1) - 1/(2*(n:ℝ)+3) := by
      unfold W
      split_ifs
      · push_cast
        have h : (0:ℝ) < 2*n+1 := by positivity
        have h' : (0:ℝ) < 2*n+3 := by positivity
        rw [show (2*(n:ℝ)+3)-2 = 2*n+1 by ring]
        field_simp
        linarith
      · have h : (0:ℝ) < 2*n+1 := by positivity
        have h' : (0:ℝ) < 2*n+3 := by positivity
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h (by linarith))
    rw [show 2*(n+1)+3 = (2*n+3)+1+1 by omega, sum_range_succ, sum_range_succ]
    simp only [show W c (2*n+3+1) = 0 by simp [W, he], add_zero]
    push_cast
    rw [show 2*((n:ℝ)+1)+1 = 2*n+3 by ring]
    linarith only [ih,hodd]

lemma W_bounds {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 2) :
    Summable (W c) ∧ ∑' p, W c p ≤ 1 := by
  have hb n : ∑ p ∈ range n, W c p ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ range (2*n+3), W c p :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun p _ _ => W_nonneg hc p)
      _ ≤ 1 - 1/(2*(n:ℝ)+1) := W_range hc2 n
      _ ≤ 1 := sub_le_self _ (by positivity)
  exact ⟨summable_of_sum_range_le (W_nonneg hc) hb, Real.tsum_le_of_sum_range_le (W_nonneg hc) hb⟩

lemma product_series {c : ℝ} (hc : 0 < c) (hc2 : c ≤ 2) :
    HasSum (fun n : ℕ => A c n / n) (∏' p, (1+W c p)) := by
  classical
  have hw := (W_bounds hc.le hc2).1
  have hnorm : Summable (fun p => ‖W c p‖) := by simpa only [Real.norm_eq_abs, abs_of_nonneg (W_nonneg hc.le _)] using hw
  have hf := summable_finsetProd_of_summable_norm hnorm
  rw [tprod_one_add hf]
  let G : Set ℕ := {n | Odd n ∧ Squarefree n}
  let i : G → Finset ℕ := fun n => n.val.primeFactors
  have hi : Function.Injective i := by
    intro x y h
    apply Subtype.ext
    exact (Nat.prod_primeFactors_of_squarefree x.property.2).symm.trans
      ((congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) h).trans (Nat.prod_primeFactors_of_squarefree y.property.2))
  have hz (s : Finset ℕ) (hs : s ∉ Set.range i) : ∏ p ∈ s, W c p = 0 := by
    by_contra h
    have hp (p) (hmem : p ∈ s) : p.Prime ∧ 2 < p := by
      by_contra hn
      exact h (prod_eq_zero hmem (by simp [W, hn]))
    let d := ∏ p ∈ s, p
    have hd : d.primeFactors = s := Nat.primeFactors_prod (fun p h => (hp p h).1)
    have hsq := Nat.squarefree_prod_primeFactors d
    rw [hd] at hsq
    have ho : Odd d := by
      dsimp [d]
      exact Finset.prod_induction _ _ (fun _ _ => Odd.mul) odd_one (fun p h => (hp p h).1.odd_of_ne_two (by have := (hp p h).2; omega))
    exact hs ⟨⟨d,ho,hsq⟩,hd⟩
  have hs := (hi.hasSum_iff hz).mpr hf.hasSum
  apply (hasSum_subtype_iff_of_support_subset (s := G) (by
    intro n hn
    by_contra h
    exact hn (by simp [A, show ¬(Odd n ∧ Squarefree n) from h]))).mp
  convert hs using 1
  funext n
  change A c n.val / n.val = ∏ p ∈ n.val.primeFactors, W c p
  rw [A, ite_eq_left (show Odd n.val ∧ Squarefree n.val from n.property)]
  conv_lhs => rhs; rw [← Nat.prod_primeFactors_of_squarefree n.property.2, Nat.cast_prod]
  rw [← prod_div_distrib]
  exact prod_congr rfl (fun p h => by simp [W, odd_prime n.val p n.property.1 h])

lemma cancellation :
    (∏' p : ℕ, if p.Prime ∧ 2 < p then 1-1/((p:ℝ)-1)^2 else 1) *
      (∑' n : ℕ, A 1 n / n) = 1 := by
  have hs := product_series (by norm_num : (0:ℝ)<1) (by norm_num)
  have hm := Real.multipliable_one_add_of_summable (W_bounds (by norm_num : (0:ℝ)≤1) (by norm_num)).1
  have hn : ∏' p : ℕ, (1 + W 1 p) ≠ 0 := by
    apply ne_of_gt (lt_of_lt_of_le zero_lt_one _)
    apply ge_of_tendsto hm.hasProd
    exact Filter.Eventually.of_forall (fun s => Finset.one_le_prod₀ (fun p _ => le_add_of_nonneg_right (W_nonneg zero_le_one p)))
  have he (p : ℕ) : (if p.Prime ∧ 2<p then (1:ℝ)-1/((p:ℝ)-1)^2 else 1) = (1+W 1 p)⁻¹ := by
    unfold W
    split_ifs with h
    · have hp : (2:ℝ)<p := by exact_mod_cast h.2
      have h0 : (p:ℝ) ≠ 0 := by linarith
      have h1 : (p:ℝ)-1 ≠ 0 := by linarith
      have h2 : (p:ℝ)-2 ≠ 0 := by linarith
      have h3 : (p:ℝ)*((p:ℝ)-2)+1 ≠ 0 := by nlinarith [sq_pos_of_ne_zero h1]
      field_simp
      ring_nf at *
    · norm_num
  simp_rw [he]
  rw [hm.tprod_inv₀ hn, hs.tsum_eq, inv_mul_cancel₀ hn]

end PrincipalEulerNormalization


theorem Conjectures.Goldbach.AlpogeRouteRatiosPrincipalSingularSeriesNormalization : (by
  classical
  exact
    let a : ℕ → ℝ := fun n =>
      if Odd n ∧ Squarefree n then
        ∏ p ∈ n.primeFactors, (1 : ℝ)/((p : ℝ)-2)
      else 0
    let C₀ : ℝ := ∏' p : ℕ,
      if Nat.Prime p ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    Summable (fun n : ℕ => a n/(n : ℝ)) ∧ C₀*(∑' n : ℕ, a n/(n : ℝ)) = 1) := by
  exact ⟨(PrincipalEulerNormalization.product_series (by norm_num : (0:ℝ)<1) (by norm_num)).summable, PrincipalEulerNormalization.cancellation⟩
