import Mathlib

open Finset ArithmeticFunction in
private theorem richert_many {m : ℕ} {y : ℝ} (hy : 1 < y) (hm : 0 < m)
    (hmy : (m : ℝ) ≤ y ^ 2) (hc : 3 ≤ cardFactors m) :
    1 ≤ ∑ q ∈ m.primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y),
      (m.factorization q : ℝ) * (1 - Real.log q / Real.log y) := by
  have hl := Real.log_pos hy
  have hy0 : 0 < y := lt_trans zero_lt_one hy
  have hlog : Real.log m / Real.log y ≤ 2 := by
    apply (div_le_iff₀ hl).2
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by exact_mod_cast hm) hmy
  have hcnt : (3 : ℝ) ≤ ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) := by
    rw [← Nat.cast_sum]
    rw [cardFactors_eq_sum_factorization] at hc
    change 3 ≤ ∑ q ∈ m.primeFactors, m.factorization q at hc
    exact_mod_cast hc
  have heq : (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log q) =
      Real.log m := (Real.log_nat_eq_sum_factorization m).symm
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonpos (filter_subset _ _) ?_)
  · simp only [mul_sub, mul_one, ← mul_div_assoc, sum_sub_distrib, ← Finset.sum_div, heq]
    linarith only [hcnt, hlog]
  · intro q hq hnot
    have hle : y ≤ (q : ℝ) := le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hq, h⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr ((one_le_div hl).mpr (Real.log_le_log hy0 hle)))

open Finset in
private theorem richert_count {a b q : ℕ} (hq : 0 < q) {S : Finset ℕ}
    (hs : S ⊆ Ioc a b) :
    (S.filter (fun m => q ∣ m ∧ (m / q).Prime)).card ≤
      ((Ioc (a / q) (b / q)).filter Nat.Prime).card := by
  refine card_le_card_of_injOn (fun m => m / q) ?_ ?_
  · intro m hm
    obtain ⟨hms, hd, hp⟩ := mem_filter.mp hm
    obtain ⟨ha, hb⟩ := mem_Ioc.mp (hs hms)
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hp⟩
    · rw [Nat.div_lt_iff_lt_mul hq, Nat.div_mul_cancel hd]
      exact ha
    · rw [Nat.le_div_iff_mul_le hq, Nat.div_mul_cancel hd]
      exact hb
  · intro m hm k hk he
    have hd := (mem_filter.mp hm).2.1
    have hd' := (mem_filter.mp hk).2.1
    exact (Nat.div_mul_cancel hd).symm.trans
      ((congrArg (fun t : ℕ => t * q) he).trans (Nat.div_mul_cancel hd'))

open ArithmeticFunction in
private theorem richert_omega {m : ℕ} (hm : 1 < m) (h : ¬ m.Prime)
    (hr : ¬ (m / m.minFac).Prime) : 3 ≤ cardFactors m := by
  have hp := Nat.minFac_prime hm.ne'
  have ht := hp.one_lt.trans_le (Nat.minFac_le_div (zero_lt_one.trans hm) h)
  have hc := cardFactors_pos_iff_one_lt.mpr ht
  have hn := mt cardFactors_eq_one_iff_prime.mp hr
  calc
    3 ≤ cardFactors (m / m.minFac) + cardFactors m.minFac := by
      rw [cardFactors_apply_prime hp]
      omega
    _ = cardFactors (m / m.minFac * m.minFac) :=
      (cardFactors_mul (zero_lt_one.trans ht).ne' hp.ne_zero).symm
    _ = cardFactors m := by rw [Nat.div_mul_cancel (Nat.minFac_dvd m)]

theorem Conjectures.Legendre.RichertPrimeRemainderTransfer : (by
  classical
  exact
    let W (n : ℕ) : ℝ :=
      let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
      ∑ m ∈ (Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter (fun m => n ≤ m.minFac ^ 4),
        (1 - ∑ q ∈ (Nat.primeFactors m).filter (fun (q : ℕ) => (q : ℝ) < y),
          (Nat.factorization m q : ℝ) * (1 - Real.log q / Real.log y))
    let C (n : ℕ) : ℝ :=
      let y := Real.sqrt ((n ^ 2 + 2 * n : ℕ) : ℝ)
      ∑ q ∈ (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4),
        (Real.log q / Real.log y) *
          (((Finset.Ioc (n ^ 2 / q) ((n ^ 2 + 2 * n) / q)).filter Nat.Prime).card : ℝ)
    ∀ n : ℕ, 3 ≤ n →
      W n ≤ (((Finset.Ioc (n^2) (n^2+2*n)).filter Nat.Prime).card : ℝ) + C n) := by
  classical
  intro W C n hn
  let b := n ^ 2 + 2 * n
  let y := Real.sqrt (b : ℝ)
  let I := Finset.Ioc (n ^ 2) b
  let S := I.filter (fun m => n ≤ m.minFac ^ 4)
  let Q := (Finset.Icc 2 n).filter (fun q => q.Prime ∧ n ≤ q ^ 4)
  let L := fun q : ℕ => Real.log q / Real.log y
  let D := fun m : ℕ => m.primeFactors.filter (fun (q : ℕ) => (q : ℝ) < y)
  let F := fun m q : ℕ => (m.factorization q : ℝ) * (1 - L q)
  let T := fun m q : ℕ => if q ∣ m ∧ (m / q).Prime then L q else 0
  have hs : S ⊆ Finset.Ioc (n ^ 2) b := Finset.filter_subset _ _
  have hny : (n : ℝ) < y := by
    apply (Real.lt_sqrt (Nat.cast_nonneg n)).mpr
    exact_mod_cast (show n ^ 2 < b by unfold b; omega)
  have hn1 : 1 < n := by omega
  have hy : 1 < y := lt_trans (by exact_mod_cast hn1) hny
  have hl := Real.log_pos hy
  have hL : ∀ q ∈ Q, 0 ≤ L q := by
    intro q hq
    exact div_nonneg (Finset.mem_filter.mp hq).2.1.log_pos.le hl.le
  have hF (m : ℕ) : ∀ q ∈ D m, 0 ≤ F m q := by
    intro q hq
    obtain ⟨hq', hlt⟩ := Finset.mem_filter.mp hq
    have hp : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_mem_primeFactors hq'
    exact mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr ((div_le_one hl).mpr (Real.log_le_log hp hlt.le)))
  have hT (m : ℕ) : ∀ q ∈ Q, 0 ≤ T m q := by
    intro q hq
    unfold T
    split
    · exact hL q hq
    · exact le_rfl
  change (∑ m ∈ S, (1 - ∑ q ∈ D m, F m q)) ≤
    ((I.filter Nat.Prime).card : ℝ) +
      ∑ q ∈ Q, L q * (((Finset.Ioc (n ^ 2 / q) (b / q)).filter Nat.Prime).card : ℝ)
  calc
    _ ≤ ∑ m ∈ S, ((if m.Prime then (1 : ℝ) else 0) + ∑ q ∈ Q, T m q) := by
      refine Finset.sum_le_sum fun m hm => ?_
      obtain ⟨ha, hb⟩ := Finset.mem_Ioc.mp (hs hm)
      have hm1 : 1 < m := (Nat.one_lt_pow two_ne_zero hn1).trans ha
      have hm0 := zero_lt_one.trans hm1
      have ht := Finset.sum_nonneg (hT m)
      by_cases h : m.Prime
      · simp only [h, ite_true]
        exact (sub_le_self _ (Finset.sum_nonneg (hF m))).trans (le_add_of_nonneg_right ht)
      simp only [h, ite_false, zero_add]
      by_cases hr : (m / m.minFac).Prime
      · have hp := Nat.minFac_prime hm1.ne'
        have hpn : m.minFac ≤ n := by
          have hsq := (Nat.minFac_sq_le_self hm0 h).trans hb
          unfold b at hsq
          apply le_of_not_gt
          intro hgt
          have hsq' : (n + 1) ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left hgt 2
          linarith only [hsq, hsq']
        have hq : m.minFac ∈ Q := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hpn⟩, hp, (Finset.mem_filter.mp hm).2⟩
        have hd := Nat.minFac_dvd m
        have hd' : m.minFac ∈ D m := Finset.mem_filter.mpr
          ⟨hp.mem_primeFactors hd hm0.ne', lt_of_le_of_lt (by exact_mod_cast hpn) hny⟩
        have h₁ : 1 - L m.minFac ≤ F m m.minFac := by
          have hp0 : 0 < (m.minFac : ℝ) := by exact_mod_cast hp.pos
          have hlt := (Finset.mem_filter.mp hd').2
          have hf : 1 ≤ m.factorization m.minFac := hp.factorization_pos_of_dvd hm0.ne' hd
          exact le_mul_of_one_le_left
            (sub_nonneg.mpr ((div_le_one hl).mpr (Real.log_le_log hp0 hlt.le)))
            (by exact_mod_cast hf)
        have h₂ := h₁.trans (Finset.single_le_sum (hF m) hd')
        have h₃ := Finset.single_le_sum (hT m) hq
        have he : T m m.minFac = L m.minFac := by simp [T, hd, hr]
        rw [he] at h₃
        linarith only [h₂, h₃]
      · have hmy : (m : ℝ) ≤ y ^ 2 := by
          rw [show y ^ 2 = (b : ℝ) from Real.sq_sqrt (Nat.cast_nonneg b)]
          exact_mod_cast hb
        exact (sub_nonpos.mpr (richert_many hy hm0 hmy (richert_omega hm1 h hr))).trans ht
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter Nat.Prime hs))
      · rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun q hq => ?_
        have hp := (Finset.mem_filter.mp hq).2.1
        unfold T
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (richert_count hp.pos hs)) (hL q hq)
