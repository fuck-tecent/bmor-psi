import Mathlib

private def dyadicN (k j : ℕ) : ℕ := 6 * (25 * (j + 1)) ^ k
private def dyadicD (k : ℕ) : ℕ := 5 * Nat.factorial k * 288 ^ k

private def dyadicTable : ℕ → List (ℕ × ℕ × Bool)
  | 0 => [(0, 956, true), (957, 959, false)]
  | 1 => [(0, 906, true), (907, 959, false)]
  | 2 => [(0, 865, true), (866, 959, false)]
  | 3 => [(0, 829, true), (830, 959, false)]
  | 4 => [(0, 797, true), (798, 959, false)]
  | 5 => [(0, 769, true), (770, 959, false)]
  | 6 => [(37, 744, true), (745, 959, false)]
  | 7 => [(85, 720, true), (721, 959, false)]
  | 8 => [(133, 699, true), (700, 959, false)]
  | 9 => [(181, 680, true), (681, 959, false)]
  | 10 => [(229, 663, true), (664, 959, false)]
  | 11 => [(277, 647, true), (648, 959, false)]
  | 12 => [(325, 632, true), (633, 959, false)]
  | 13 => [(373, 619, true), (620, 959, false)]
  | 14 => [(421, 606, true), (607, 840, false), (841, 959, false)]
  | 15 => [(469, 595, true), (596, 724, false), (725, 959, false)]
  | 16 => [(517, 585, true), (586, 641, false), (642, 785, false), (786, 959, false)]
  | 17 => [(565, 575, true), (576, 578, false), (579, 583, false), (584, 593, false), (594, 614, false), (615, 660, false), (661, 771, false), (772, 959, false)]
  | 18 => [(613, 614, false), (615, 618, false), (619, 626, false), (627, 643, false), (644, 679, false), (680, 762, false), (763, 959, false)]
  | 19 => [(661, 673, false), (674, 701, false), (702, 763, false), (764, 922, false), (923, 959, false)]
  | 20 => [(709, 733, false), (734, 788, false), (789, 924, false), (925, 959, false)]
  | 21 => [(757, 794, false), (795, 881, false), (882, 959, false)]
  | 22 => [(805, 855, false), (856, 959, false)]
  | 23 => [(853, 916, false), (917, 959, false)]
  | 24 => [(901, 959, false)]
  | 25 => [(949, 959, false)]
  | _ => []

private def checkRow (k cur : ℕ) : List (ℕ × ℕ × Bool) → Bool
  | [] => 960 ≤ cur
  | (lo, hi, isL) :: rest =>
      decide (lo ≤ cur) && decide (lo ≤ hi) &&
      (if isL then
        decide ((1 <<< (hi + 1)) * dyadicN k hi ^ 8 ≤ (1 <<< 960) * dyadicD k ^ 8)
      else
        decide (dyadicN k hi ^ 12 ≤ dyadicD k ^ 12 * (1 <<< lo))) &&
      checkRow k (hi + 1) rest

private def checkAll : Bool :=
  (List.range 26).all fun k => checkRow k (48 * k - 251) (dyadicTable k)

private theorem checkAll_true : checkAll = true := by decide

private theorem dyadicN_mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : dyadicN k a ≤ dyadicN k b := by
  unfold dyadicN
  exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (Nat.mul_le_mul_left 25 (Nat.add_le_add_right h 1)) k)

private theorem checkRow_sound (k cur j : ℕ) (rows : List (ℕ × ℕ × Bool))
    (hcheck : checkRow k cur rows = true) (hlo : cur ≤ j) (hhi : j ≤ 959) :
    2 ^ (j + 1) * dyadicN k j ^ 8 ≤ 2 ^ 960 * dyadicD k ^ 8 ∨
      dyadicN k j ^ 12 ≤ dyadicD k ^ 12 * 2 ^ j := by
  induction rows generalizing cur with
  | nil =>
      simp only [checkRow, decide_eq_true_eq] at hcheck
      omega
  | cons hd tl ih =>
      rcases hd with ⟨lo, hi, isL⟩
      simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hcheck
      rcases hcheck with ⟨⟨⟨hlocur, _⟩, hbound⟩, hrest⟩
      by_cases hj : j ≤ hi
      · cases isL
        · right
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hbound
          have h1 : dyadicN k j ^ 12 ≤ dyadicN k hi ^ 12 :=
            Nat.pow_le_pow_left (dyadicN_mono k hj) 12
          have h2 : dyadicD k ^ 12 * 2 ^ lo ≤ dyadicD k ^ 12 * 2 ^ j :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_trans hlocur hlo))
          exact le_trans h1 (le_trans hbound h2)
        · left
          simp only [↓reduceIte, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hbound
          have h1 : 2 ^ (j + 1) ≤ 2 ^ (hi + 1) :=
            Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right hj 1)
          have h2 : dyadicN k j ^ 8 ≤ dyadicN k hi ^ 8 :=
            Nat.pow_le_pow_left (dyadicN_mono k hj) 8
          exact le_trans (Nat.mul_le_mul h1 h2) hbound
      · exact ih (hi + 1) hrest (by omega)

private theorem dyadic_cert (k j : ℕ) (hk : k ≤ 25) (hkj : 48 * k ≤ j + 251) (hj : j ≤ 959) :
    2 ^ (j + 1) * dyadicN k j ^ 8 ≤ 2 ^ 960 * dyadicD k ^ 8 ∨
      dyadicN k j ^ 12 ≤ dyadicD k ^ 12 * 2 ^ j := by
  have hall := checkAll_true
  unfold checkAll at hall
  rw [List.all_eq_true] at hall
  have hrow := hall k (List.mem_range.mpr (by omega))
  exact checkRow_sound k (48 * k - 251) j (dyadicTable k) hrow (by omega) hj

private def primesBelow (P : ℕ) : Finset ℕ := (Finset.range P).filter Nat.Prime

private theorem prime_prod_pow_bound (P R : ℕ) (hR : 0 < R) :
    (∏ p ∈ primesBelow P, p) * P ^ R.primeFactors.card ≤ R * P ^ (primesBelow P).card := by
  set S := primesBelow P
  set A := R.primeFactors.filter (· < P)
  set B := R.primeFactors.filter (fun p => ¬ p < P)
  have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hAB_union : A ∪ B = R.primeFactors := Finset.filter_union_filter_not_eq (· < P) R.primeFactors
  have hcard : A.card + B.card = R.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]
  have hAS : A ⊆ S := by
    intro p hp
    simp only [A, Finset.mem_filter, Nat.mem_primeFactors] at hp
    simp only [S, primesBelow, Finset.mem_filter, Finset.mem_range]
    exact ⟨hp.2, hp.1.1⟩
  have hS_prod : ∏ p ∈ S, p ≤ (∏ p ∈ A, p) * P ^ (S \ A).card := by
    rw [← Finset.prod_sdiff hAS, mul_comm]
    refine Nat.mul_le_mul_left _ ?_
    calc ∏ p ∈ S \ A, p ≤ ∏ _p ∈ S \ A, P := by
          refine Finset.prod_le_prod (fun p hp => ?_)
          have hpS := Finset.sdiff_subset hp
          simp only [S, primesBelow, Finset.mem_filter, Finset.mem_range] at hpS
          exact le_of_lt hpS.1
      _ = P ^ (S \ A).card := by rw [Finset.prod_const]
  have hB_prod : P ^ B.card ≤ ∏ p ∈ B, p := by
    calc P ^ B.card = ∏ _p ∈ B, P := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ B, p := by
          refine Finset.prod_le_prod (fun p hp => ?_)
          simp only [B, Finset.mem_filter] at hp
          omega
  have hR_prod : (∏ p ∈ A, p) * (∏ p ∈ B, p) ≤ R := by
    rw [← Finset.prod_union hAB_disj, hAB_union]
    exact Nat.le_of_dvd hR (Nat.prod_primeFactors_dvd R)
  have hcardS : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS
  calc (∏ p ∈ S, p) * P ^ R.primeFactors.card
      = (∏ p ∈ S, p) * P ^ B.card * P ^ A.card := by
          rw [← hcard, pow_add, mul_assoc, mul_comm (P ^ A.card) (P ^ B.card), ← mul_assoc]
    _ ≤ ((∏ p ∈ A, p) * P ^ (S \ A).card) * (∏ p ∈ B, p) * P ^ A.card := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hS_prod hB_prod)
    _ = ((∏ p ∈ A, p) * (∏ p ∈ B, p)) * P ^ ((S \ A).card + A.card) := by
          rw [pow_add]; ring
    _ ≤ R * P ^ S.card := by
          rw [hcardS]; exact Nat.mul_le_mul_right _ hR_prod

private theorem prod64_check : 1 <<< 613 ≤ (∏ p ∈ primesBelow 64, p) ^ 8 := by decide
private theorem card64_check : (primesBelow 64).card = 18 := by decide
private theorem prod81_check :
    216 ^ 4 * 81 ^ (3 * (primesBelow 81).card) ≤
      125 ^ 4 * (∏ p ∈ primesBelow 81, p) ^ 3 * (1 <<< 120) := by decide

private theorem pow_div_fact_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x := by
  have h1 : x ^ k / (Nat.factorial k : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), x ^ i / (Nat.factorial i : ℝ) := by
    exact Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact le_trans h1 (Real.sum_le_exp_of_nonneg hx (k + 1))

theorem Conjectures.Erdos.BealBakerRatio : ((let B := fun R : ℕ => let k := R.primeFactors.card; (6/5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ))^k / (Nat.factorial k : ℝ); ∀ H R : ℕ, 0 < R → 2^120 ≤ H → (H : ℝ) < B R → H^3 < R^5)) := by
  dsimp only
  intro H R hR hH hHB
  by_contra hnot
  have hHR : R ^ 5 ≤ H ^ 3 := le_of_not_gt hnot
  set k := R.primeFactors.card
  have hR_ge2 : 2 ≤ R := by
    by_contra hR1
    have hEq : R = 1 := by omega
    subst hEq
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by
      have : (2 : ℕ) ≤ H := le_trans (by decide : 2 ≤ 2 ^ 120) hH
      exact_mod_cast this
    simp only [k, Nat.cast_one, Real.log_one, Nat.primeFactors_one, Finset.card_empty, pow_zero,
      Nat.factorial_zero, mul_one, div_one] at hHB
    linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (R : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ R))
  have hHpos : (0 : ℝ) < (H : ℝ) := by
    have : 0 < H := lt_of_lt_of_le (by positivity) hH
    exact_mod_cast this
  by_cases hRbig : 2 ^ 120 ≤ R
  · have hstep := pow_div_fact_le_exp (div_nonneg hlog_nonneg (by norm_num : (0 : ℝ) ≤ 3)) k
    have hexp3 : (Real.exp (Real.log (R : ℝ) / 3)) ^ 3 = (R : ℝ) := by
      rw [← Real.exp_nat_mul]
      push_cast
      have harg : (3 : ℝ) * (Real.log (R : ℝ) / 3) = Real.log (R : ℝ) := by ring
      rw [harg, Real.exp_log hRpos]
    have hpow3 : ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 ≤ (27 : ℝ) ^ k * (R : ℝ) := by
      have hnonneg : 0 ≤ (Real.log (R : ℝ) / 3) ^ k / (Nat.factorial k : ℝ) := by positivity
      have hc : ((Real.log (R : ℝ) / 3) ^ k / (Nat.factorial k : ℝ)) ^ 3 ≤
          (Real.exp (Real.log (R : ℝ) / 3)) ^ 3 :=
        pow_le_pow_left₀ hnonneg hstep 3
      rw [hexp3] at hc
      have hrewrite : ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 =
          (27 : ℝ) ^ k * ((Real.log (R : ℝ) / 3) ^ k / (Nat.factorial k : ℝ)) ^ 3 := by
        have h27 : (27 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 3 := by
          rw [← pow_mul, mul_comm k 3, pow_mul]; norm_num
        rw [h27, ← mul_pow]
        congr 1
        rw [div_pow]
        field_simp
      rw [hrewrite]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    have hB3 : ((6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 ≤
        (216 / 125 : ℝ) * (27 : ℝ) ^ k * (R : ℝ) ^ 4 := by
      have hrew : (6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ) =
          (6 / 5 : ℝ) * (R : ℝ) * ((Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by ring
      rw [hrew, mul_pow, mul_pow]
      have h65 : ((6 / 5 : ℝ) ^ 3) = 216 / 125 := by norm_num
      rw [h65]
      have hmul := mul_le_mul_of_nonneg_left hpow3 (by positivity : (0 : ℝ) ≤ (216 / 125 : ℝ) * (R : ℝ) ^ 3)
      linarith
    have hnat_bound : 216 * 27 ^ k ≤ 125 * R := by
      have h81 := prime_prod_pow_bound 81 R hR
      have h81_3 : (∏ p ∈ primesBelow 81, p) ^ 3 * 27 ^ (4 * k) ≤
          R ^ 3 * 81 ^ (3 * (primesBelow 81).card) := by
        have h27_81 : 27 ^ (4 * k) = (81 ^ k) ^ 3 := by
          have : (27 : ℕ) ^ 4 = 81 ^ 3 := by decide
          calc 27 ^ (4 * k) = (27 ^ 4) ^ k := by rw [pow_mul]
            _ = (81 ^ 3) ^ k := by rw [this]
            _ = 81 ^ (k * 3) := by rw [← pow_mul, mul_comm]
            _ = (81 ^ k) ^ 3 := by rw [pow_mul]
        rw [h27_81, ← mul_pow, mul_comm 3 (primesBelow 81).card, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left h81 3
      have hc := prod81_check
      rw [Nat.shiftLeft_eq, one_mul] at hc
      have hprod_pos : 0 < (∏ p ∈ primesBelow 81, p) ^ 3 := by
        refine pow_pos (Finset.prod_pos fun p hp => ?_) 3
        simp only [primesBelow, Finset.mem_filter] at hp
        exact hp.2.pos
      have h4 : (∏ p ∈ primesBelow 81, p) ^ 3 * (216 * 27 ^ k) ^ 4 ≤
          (∏ p ∈ primesBelow 81, p) ^ 3 * (125 * R) ^ 4 := by
        calc (∏ p ∈ primesBelow 81, p) ^ 3 * (216 * 27 ^ k) ^ 4
            = 216 ^ 4 * ((∏ p ∈ primesBelow 81, p) ^ 3 * 27 ^ (4 * k)) := by
                rw [mul_pow, ← pow_mul, mul_comm k 4]; ring
          _ ≤ 216 ^ 4 * (R ^ 3 * 81 ^ (3 * (primesBelow 81).card)) :=
                Nat.mul_le_mul_left _ h81_3
          _ = (216 ^ 4 * 81 ^ (3 * (primesBelow 81).card)) * R ^ 3 := by ring
          _ ≤ (125 ^ 4 * (∏ p ∈ primesBelow 81, p) ^ 3 * 2 ^ 120) * R ^ 3 :=
                Nat.mul_le_mul_right _ hc
          _ ≤ (125 ^ 4 * (∏ p ∈ primesBelow 81, p) ^ 3 * R) * R ^ 3 :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hRbig)
          _ = (∏ p ∈ primesBelow 81, p) ^ 3 * (125 * R) ^ 4 := by
                rw [mul_pow]; ring
      have h4' : (216 * 27 ^ k) ^ 4 ≤ (125 * R) ^ 4 := Nat.le_of_mul_le_mul_left h4 hprod_pos
      exact le_of_pow_le_pow_left₀ (by omega : 4 ≠ 0) (Nat.zero_le _) h4'
    have hreal_bound : (216 / 125 : ℝ) * (27 : ℝ) ^ k ≤ (R : ℝ) := by
      have hcast : (216 : ℝ) * (27 : ℝ) ^ k ≤ (125 : ℝ) * (R : ℝ) := by exact_mod_cast hnat_bound
      linarith
    have hB3_le : ((6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 ≤
        (R : ℝ) ^ 5 := by
      calc ((6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3
          ≤ (216 / 125 : ℝ) * (27 : ℝ) ^ k * (R : ℝ) ^ 4 := hB3
        _ ≤ (R : ℝ) * (R : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hreal_bound (by positivity)
        _ = (R : ℝ) ^ 5 := by ring
    have hH3_lt : (H : ℝ) ^ 3 < ((6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ)) ^ 3 :=
      pow_lt_pow_left₀ hHB (le_of_lt hHpos) (by omega)
    have hHR_real : (R : ℝ) ^ 5 ≤ (H : ℝ) ^ 3 := by exact_mod_cast hHR
    linarith
  · have hRlt : R < 2 ^ 120 := lt_of_not_ge hRbig
    have hR8lt : R ^ 8 < 2 ^ 960 := by
      calc R ^ 8 < (2 ^ 120) ^ 8 := Nat.pow_lt_pow_left hRlt (by omega)
        _ = 2 ^ 960 := by rw [← pow_mul]
    set j := Nat.log 2 (R ^ 8)
    have hR8_ne : R ^ 8 ≠ 0 := by positivity
    have hj_le : 2 ^ j ≤ R ^ 8 := Nat.pow_log_le_self 2 hR8_ne
    have hj_lt : R ^ 8 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by omega) (R ^ 8)
    have hj_959 : j ≤ 959 := by
      by_contra hgt
      have hge : 960 ≤ j := by omega
      have : 2 ^ 960 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hge
      omega
    have hkj : 48 * k ≤ j + 251 := by
      have h64 := prime_prod_pow_bound 64 R hR
      rw [card64_check] at h64
      have h64_8 : (∏ p ∈ primesBelow 64, p) ^ 8 * 2 ^ (48 * k) ≤ R ^ 8 * 2 ^ 864 := by
        have h1 : (64 ^ k) ^ 8 = 2 ^ (48 * k) := by
          have : (64 : ℕ) = 2 ^ 6 := by decide
          rw [this, ← pow_mul, ← pow_mul]; congr 1; ring
        have h2 : (64 ^ 18) ^ 8 = 2 ^ 864 := by
          have : (64 : ℕ) = 2 ^ 6 := by decide
          rw [this, ← pow_mul, ← pow_mul]
        rw [← h1, ← h2, ← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left h64 8
      have hp64 := prod64_check
      rw [Nat.shiftLeft_eq, one_mul] at hp64
      have hpow_lt : 2 ^ (613 + 48 * k) < 2 ^ (j + 1 + 864) := by
        calc 2 ^ (613 + 48 * k) = 2 ^ 613 * 2 ^ (48 * k) := by rw [pow_add]
          _ ≤ (∏ p ∈ primesBelow 64, p) ^ 8 * 2 ^ (48 * k) := Nat.mul_le_mul_right _ hp64
          _ ≤ R ^ 8 * 2 ^ 864 := h64_8
          _ < 2 ^ (j + 1) * 2 ^ 864 := Nat.mul_lt_mul_of_pos_right hj_lt (by positivity)
          _ = 2 ^ (j + 1 + 864) := by rw [← pow_add]
      have hlt : 613 + 48 * k < j + 1 + 864 :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hpow_lt
      omega
    have hk25 : k ≤ 25 := by omega
    have hcert := dyadic_cert k j hk25 hkj hj_959
    have hlog_le : Real.log (R : ℝ) ≤ (25 * (j + 1 : ℕ) : ℝ) / 288 := by
      have hR8_real : (R : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast le_of_lt hj_lt
      have hlog8 : Real.log ((R : ℝ) ^ 8) ≤ Real.log ((2 : ℝ) ^ (j + 1)) :=
        Real.log_le_log (by positivity) hR8_real
      rw [Real.log_pow, Real.log_pow] at hlog8
      have hlog2 : Real.log 2 ≤ 25 / 36 := by linarith [Real.log_two_lt_d9]
      have hj1_nonneg : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hlog2 hj1_nonneg
      push_cast at hlog8 hmul ⊢
      linarith
    have hDpos : (0 : ℝ) < (dyadicD k : ℝ) := by
      unfold dyadicD; positivity
    have hB_le : (6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
        (R : ℝ) * (dyadicN k j : ℝ) / (dyadicD k : ℝ) := by
      have hpow_le : (Real.log (R : ℝ)) ^ k ≤ ((25 * (j + 1 : ℕ) : ℝ) / 288) ^ k :=
        pow_le_pow_left₀ hlog_nonneg hlog_le k
      have hstep1 : (6 / 5 : ℝ) * (R : ℝ) * (Real.log (R : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
          (6 / 5 : ℝ) * (R : ℝ) * ((25 * (j + 1 : ℕ) : ℝ) / 288) ^ k / (Nat.factorial k : ℝ) := by
        gcongr
      refine le_trans hstep1 (le_of_eq ?_)
      unfold dyadicN dyadicD
      rw [div_pow]
      push_cast
      field_simp
    have hH_lt_ND : (H : ℝ) * (dyadicD k : ℝ) < (R : ℝ) * (dyadicN k j : ℝ) := by
      have hlt : (H : ℝ) < (R : ℝ) * (dyadicN k j : ℝ) / (dyadicD k : ℝ) := lt_of_lt_of_le hHB hB_le
      exact (lt_div_iff₀ hDpos).mp hlt
    rcases hcert with hL | hRcert
    · have hH8 : ((H : ℝ) * (dyadicD k : ℝ)) ^ 8 < ((R : ℝ) * (dyadicN k j : ℝ)) ^ 8 :=
        pow_lt_pow_left₀ hH_lt_ND (by positivity) (by omega)
      have hR8_r : (R : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast le_of_lt hj_lt
      have hL_r : (2 : ℝ) ^ (j + 1) * (dyadicN k j : ℝ) ^ 8 ≤ (2 : ℝ) ^ 960 * (dyadicD k : ℝ) ^ 8 := by
        exact_mod_cast hL
      have hH2 : (2 : ℝ) ^ 960 ≤ (H : ℝ) ^ 8 := by
        have : 2 ^ 960 ≤ H ^ 8 := by
          calc 2 ^ 960 = (2 ^ 120) ^ 8 := by rw [← pow_mul]
            _ ≤ H ^ 8 := Nat.pow_le_pow_left hH 8
        exact_mod_cast this
      rw [mul_pow, mul_pow] at hH8
      have h1 : (R : ℝ) ^ 8 * (dyadicN k j : ℝ) ^ 8 ≤ (2 : ℝ) ^ (j + 1) * (dyadicN k j : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right hR8_r (by positivity)
      have h2 : (2 : ℝ) ^ 960 * (dyadicD k : ℝ) ^ 8 ≤ (H : ℝ) ^ 8 * (dyadicD k : ℝ) ^ 8 :=
        mul_le_mul_of_nonneg_right hH2 (by positivity)
      linarith
    · have hH12 : ((H : ℝ) * (dyadicD k : ℝ)) ^ 12 < ((R : ℝ) * (dyadicN k j : ℝ)) ^ 12 :=
        pow_lt_pow_left₀ hH_lt_ND (by positivity) (by omega)
      have hRcert_r : (dyadicN k j : ℝ) ^ 12 ≤ (dyadicD k : ℝ) ^ 12 * (2 : ℝ) ^ j := by
        exact_mod_cast hRcert
      have hj_r : (2 : ℝ) ^ j ≤ (R : ℝ) ^ 8 := by exact_mod_cast hj_le
      have hHR4 : (R : ℝ) ^ 20 ≤ (H : ℝ) ^ 12 := by
        have : R ^ 20 ≤ H ^ 12 := by
          calc R ^ 20 = (R ^ 5) ^ 4 := by rw [← pow_mul]
            _ ≤ (H ^ 3) ^ 4 := Nat.pow_le_pow_left hHR 4
            _ = H ^ 12 := by rw [← pow_mul]
        exact_mod_cast this
      rw [mul_pow, mul_pow] at hH12
      have h1 : (R : ℝ) ^ 12 * (dyadicN k j : ℝ) ^ 12 ≤
          (R : ℝ) ^ 12 * ((dyadicD k : ℝ) ^ 12 * (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left hRcert_r (by positivity)
      have h2 : (R : ℝ) ^ 12 * ((dyadicD k : ℝ) ^ 12 * (2 : ℝ) ^ j) ≤
          (R : ℝ) ^ 12 * ((dyadicD k : ℝ) ^ 12 * (R : ℝ) ^ 8) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj_r (by positivity)) (by positivity)
      have h3 : (R : ℝ) ^ 12 * ((dyadicD k : ℝ) ^ 12 * (R : ℝ) ^ 8) =
          (R : ℝ) ^ 20 * (dyadicD k : ℝ) ^ 12 := by ring
      have h4 : (R : ℝ) ^ 20 * (dyadicD k : ℝ) ^ 12 ≤ (H : ℝ) ^ 12 * (dyadicD k : ℝ) ^ 12 :=
        mul_le_mul_of_nonneg_right hHR4 (by positivity)
      linarith
