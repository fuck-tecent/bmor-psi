import Conjectures.Goldbach.AnfMinpAkenoBoundedErrorGapTheorem.TwistedQuadBase

open Finset BigOperators TZPS MaynardExpCluster

namespace AkenoGap

/-! ### `zMarg` upper bound and `Q2Div` bound -/

private lemma Ymarg_nonneg_tw {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (a : Fin K → ℕ) : 0 ≤ Ymarg R W m y a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (Nat.cast_nonneg _)

private lemma Ymarg_mul_le_tw {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    (a c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) (hcm : c m = 1) :
    Ymarg R W m y (fun i => a i * c i) ≤ Ymarg R W m y a := by
  unfold Ymarg
  refine Finset.sum_le_sum fun rm _ => div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heq : Function.update (fun i => a i * c i) m rm = fun i => (Function.update a m rm i) * c i := by
    funext i
    by_cases him : i = m
    · subst him; simp [hcm]
    · simp [him]
  rw [heq]; exact hy_dec (Function.update a m rm) c hc

set_option maxHeartbeats 800000 in
/-- Upper bound `|zMarg R W m y a| ≤ 2 * Ymarg R W m y a` for `D ≥ 100 * (K^2 + 1)`. -/
private lemma abs_zMarg_le_two_Ymarg {K R D : ℕ} (hR : 1 ≤ R) (hD10 : 10 ≤ D)
    (hDK : 100 * (K * K + 1) ≤ D) (m : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (TZPS.primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {a : Fin K → ℕ} (ha_box : a ∈ TupleBox K R (TZPS.primorial D)) (ham : a m = 1) :
    |zMarg R (TZPS.primorial D) m y a| ≤ 2 * Ymarg R (TZPS.primorial D) m y a := by
  set W := TZPS.primorial D
  have hD4 : 4 ≤ D := by omega
  have ha_sqbox := (mem_filter.mp ha_box).1
  have ha' := mem_SqfTupleBox_iff.mp ha_sqbox
  have hexact : zMarg R W m y a =
      (∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) *
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
          (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ)) := by
    unfold zMarg
    have hstep1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          lambdaOfY K R W y d / (∏ i : Fin K, ((d i).totient : ℝ))) =
        ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ))) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_sq := (mem_filter.mp (mem_filter.mp hd).1).1
      unfold lambdaOfY; simp only [hd_sq, ↓reduceIte]
      have hfilt_eq : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ))) =
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
        symm
        refine Finset.sum_subset (fun r hr => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩) fun r hr hnr => ?_
        rw [hy_supp r (fun htb => hnr (mem_filter.mpr ⟨htb, (mem_filter.mp hr).2⟩)), zero_div]
      rw [hfilt_eq, mul_div_right_comm, ← Finset.prod_div_distrib, Finset.mul_sum]
    rw [hstep1]
    have hswap : (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
        ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
          (y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
              ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ) := by
      have h1 : ∀ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
          (∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
              (y r / (∏ i : Fin K, ((r i).totient : ℝ)))) =
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
            if ∀ i : Fin K, d i ∣ r i then
              (∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) *
                (y r / (∏ i : Fin K, ((r i).totient : ℝ)))
            else 0 := by
        intro d hd; have had := (mem_filter.mp hd).2.2
        rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [mem_filter]
        exact ⟨fun ⟨hr, hdr⟩ => ⟨⟨hr, fun i _ => (had i).trans (hdr i)⟩, hdr⟩, fun ⟨⟨hr, _⟩, hdr⟩ => ⟨hr, hdr⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
      ext d; simp only [mem_filter]
      exact ⟨fun ⟨⟨hd, hdm, h1⟩, h2⟩ => ⟨hd, hdm, fun i => ⟨h1 i, h2 i⟩⟩,
             fun ⟨hd, hdm, h12⟩ => ⟨⟨hd, hdm, fun i => (h12 i).1⟩, fun i => (h12 i).2⟩⟩
    rw [hswap]
    have hinner : ∀ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
        (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
          ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) =
        ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1 := by
      intro r hr
      have hr_tb := (mem_filter.mp hr).1
      have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp hr_tb).1
      have har : ∀ i : Fin K, a i ∣ r i := fun i => by
        by_cases him : i = m
        · subst him; rw [ham]; exact one_dvd _
        · exact (mem_filter.mp hr).2 i him
      have hset : (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i) =
          Fintype.piFinset (fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) := by
        ext d; simp only [mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, hdm, hdiv⟩ i
          by_cases him : i = m
          · subst him; simp [hdm]
          · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, mem_filter, Nat.mem_divisors]
            exact ⟨⟨(hdiv i).2, (hr' i).2.2.1.ne_zero⟩, (hdiv i).1⟩
        · intro h
          have hdm : d m = 1 := by have hm := h m; simp at hm; exact hm
          have hdiv : ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i := fun i => by
            have hi := h i
            by_cases him : i = m
            · subst him; simp at hi; rw [hi, ham]; exact ⟨dvd_refl 1, one_dvd _⟩
            · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, mem_filter, Nat.mem_divisors] at hi
              exact ⟨hi.2, hi.1.1⟩
          have hd_sq : d ∈ SqfTupleBox K R W := by
            rw [mem_SqfTupleBox_iff]; intro i
            exact ⟨Nat.pos_of_dvd_of_pos (hdiv i).2 (hr' i).1, (Nat.le_of_dvd (hr' i).1 (hdiv i).2).trans (hr' i).2.1,
              squarefree_of_dvd (hr' i).2.2.1 (hdiv i).2, (hr' i).2.2.2.coprime_dvd_left (hdiv i).2⟩
          have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i := Finset.prod_dvd_prod_of_dvd d r fun i _ => (hdiv i).2
          have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
          exact ⟨mem_filter.mpr ⟨hd_sq, squarefree_of_dvd (mem_filter.mp hr_tb).2.1 hprod_dvd,
            (Nat.le_of_dvd hr_pos hprod_dvd).trans (mem_filter.mp hr_tb).2.2⟩, hdm, hdiv⟩
      rw [hset, ← Finset.prod_univ_sum
        (t := fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1})
        (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases him : i = m
      · subst him; simp
      · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
        exact sum_divisors_moebius_mul_div_totient (hr' i).2.2.1 (har i)
    rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hr).1).1
    have har : ∀ i : Fin K, a i ∣ r i := fun i => by
      by_cases him : i = m
      · subst him; rw [ham]; exact one_dvd _
      · exact (mem_filter.mp hr).2 i him
    have hfactor : ∀ i : Fin K,
        ((ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
            (if i ≠ m then ((r i).totient : ℝ) else 1)) =
        ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) *
          (if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) := by
      intro i
      by_cases him : i = m
      · subst him; simp [ham, totient2_one]
      · have hcop := coprime_div_of_squarefree (hr' i).2.2.1 (har i)
        have hmul := Nat.mul_div_cancel' (har i)
        have hmu_r : (ArithmeticFunction.moebius (r i) : ℝ) =
            (ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast moebius_mul_coprime hcop
        have htot_r : ((r i).totient : ℝ) = ((a i).totient : ℝ) * (((r i / a i).totient : ℝ)) := by
          conv_lhs => rw [← hmul]
          exact_mod_cast Nat.totient_mul hcop
        have hmu_sq : (ArithmeticFunction.moebius (a i) : ℝ) ^ 2 = 1 := moebius_sq_of_squarefree (ha' i).2.2.1
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]; rw [hmu_r, htot_r]
        have h1 : (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ) *
            ((ArithmeticFunction.moebius (a i) : ℝ) * (ArithmeticFunction.moebius (r i / a i) : ℝ) * (a i : ℝ) /
              (((a i).totient : ℝ) * ((r i / a i).totient : ℝ)) / (((a i).totient : ℝ) * ((r i / a i).totient : ℝ))) =
            ((ArithmeticFunction.moebius (a i) : ℝ) ^ 2) *
              (((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) *
                ((ArithmeticFunction.moebius (r i / a i) : ℝ) / ((r i / a i).totient : ℝ) ^ 2)) := by ring
        rw [h1, hmu_sq, one_mul]
    have hphi_split : (∏ i : Fin K, ((r i).totient : ℝ)) =
        ((r m).totient : ℝ) * ∏ i : Fin K, if i ≠ m then ((r i).totient : ℝ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => ((r i).totient : ℝ)) (mem_univ m)]
      congr 1; rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ (fun _ _ => rfl); ext i; simp [Finset.mem_erase]
    have hre1 : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
        (∏ i : Fin K, ((ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
            (if i ≠ m then ((r i).totient : ℝ) else 1))) * (y r / ((r m).totient : ℝ)) := by
      conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
      rw [hphi_split]; ring
    rw [hre1, Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib]; ring
  rw [hexact, abs_mul]
  have hpref_nn : 0 ≤ ∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hpref_hi : (∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) ≤ 1 :=
    prod_le_one_nonneg (fun _ _ => by positivity) (fun i _ => (mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).2)
  rw [abs_of_nonneg hpref_nn]
  have hsum_le : |∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
        (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))| ≤ 2 * Ymarg R W m y a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set CBox := Fintype.piFinset (fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
    let enc : (Fin K → ℕ) → (Fin K → ℕ) × ℕ := fun r => (fun i => if i ≠ m then r i / a i else 1, r m)
    have hmaps : ((TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i)).image enc ⊆
        CBox ×ˢ CoordSqf R W := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      obtain ⟨hr_tb, har⟩ := mem_filter.mp hr
      have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp hr_tb).1
      refine mem_product.mpr ⟨?_, (Fintype.mem_piFinset.mp (mem_filter.mp hr_tb).1) m⟩
      rw [Fintype.mem_piFinset]; intro i; dsimp only [enc]
      by_cases him : i = m
      · subst him; simp
      · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, mem_CoordSqf_iff]
        have hdvd_q : r i / a i ∣ r i := ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (har i him)) (ha' i).1,
          (Nat.div_le_self _ _).trans (hr' i).2.1,
          squarefree_of_dvd (hr' i).2.2.1 hdvd_q, (hr' i).2.2.2.coprime_dvd_left hdvd_q⟩
    have hinj : Set.InjOn enc (((TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i)) : Set (Fin K → ℕ)) := by
      intro r1 hr1 r2 hr2 heq
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      have har1 := (mem_filter.mp (Finset.mem_coe.mp hr1)).2
      have har2 := (mem_filter.mp (Finset.mem_coe.mp hr2)).2
      funext i; by_cases him : i = m
      · subst him; exact h2
      · have hi := congrFun h1 i; dsimp only [enc] at hi
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at hi
        rw [← Nat.mul_div_cancel' (har1 i him), ← Nat.mul_div_cancel' (har2 i him), hi]
    have hpt : ∀ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
        |(∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))| ≤
        (∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2) *
          (y (Function.update a m (enc r).2) / (((enc r).2).totient : ℝ)) := by
      intro r hr
      have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hr).1).1
      have har := (mem_filter.mp hr).2
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r), abs_of_nonneg (Nat.cast_nonneg _)]
      have hprod_le : (∏ i : Fin K, |if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1|) ≤
          ∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2 := by
        refine prod_le_prod_nonneg (fun _ _ => abs_nonneg _) (fun i _ => ?_)
        dsimp only [enc]; by_cases him : i = m
        · subst him; simp
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [abs_div, abs_of_nonneg (sq_nonneg (((r i / a i).totient : ℝ)))]
          have hsq_q := squarefree_of_dvd (hr' i).2.2.1 ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
          have hmu1 : |(ArithmeticFunction.moebius (r i / a i) : ℝ)| = 1 := by
            have hsq := moebius_sq_of_squarefree hsq_q
            nlinarith only [sq_abs (ArithmeticFunction.moebius (r i / a i) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (r i / a i) : ℝ)]
          rw [hmu1]
      have hy_le : y r ≤ y (Function.update a m (r m)) := by
        have hmul : r = fun i => (Function.update a m (r m) i) * ((enc r).1 i) := by
          funext i; dsimp only [enc]; by_cases him : i = m
          · subst him; simp
          · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, Function.update_of_ne]
            exact (Nat.mul_div_cancel' (har i him)).symm
        conv_lhs => rw [hmul]
        refine hy_dec (Function.update a m (r m)) (enc r).1 fun i => ?_
        dsimp only [enc]; by_cases him : i = m
        · subst him; simp
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          exact Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (har i him)) (ha' i).1
      exact mul_le_mul hprod_le (div_le_div_of_nonneg_right hy_le (Nat.cast_nonneg _))
        (div_nonneg (hy_nn r) (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => by positivity)
    refine (Finset.sum_le_sum hpt).trans ?_
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hmaps
      (f := fun x : (Fin K → ℕ) × ℕ => (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) *
        (y (Function.update a m x.2) / ((x.2).totient : ℝ)))
      (fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (div_nonneg (hy_nn _) (Nat.cast_nonneg _)))
    rw [Finset.sum_image hinj] at h2
    refine h2.trans ?_
    have hfac : (∑ x ∈ CBox ×ˢ CoordSqf R W, (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) *
          (y (Function.update a m x.2) / ((x.2).totient : ℝ))) =
        (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) * Ymarg R W m y a := by
      unfold Ymarg; rw [Finset.sum_product]; dsimp only; rw [← Finset.sum_mul_sum]
      congr 1; dsimp only [CBox]
      exact (Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
        (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)).symm
    rw [hfac]
    have hC_le : (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤ 2 := by
      have h1 : (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
          ∏ _i : Fin K, Real.exp (2 / (D : ℝ)) := by
        refine prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun i _ => ?_)
        by_cases him : i = m
        · simp only [him, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_singleton, Nat.totient_one,
            Nat.cast_one, one_pow, div_one]; exact Real.one_le_exp (by positivity)
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          exact sum_inv_totient_sq_le D R hD4
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h1
      have harg : (K : ℝ) * (2 / (D : ℝ)) ≤ 1 / 25 := by
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        have hKK : K ≤ K * K := Nat.le_mul_self K
        have hnat : 50 * K ≤ D := by omega
        have hnatR : (50 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
        rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      exact h1.trans ((Real.exp_le_exp.mpr harg).trans exp_one_div_25_le_two)
    exact mul_le_mul_of_nonneg_right hC_le (Ymarg_nonneg_tw m y hy_nn a)
  have hcomb := mul_le_mul hpref_hi hsum_le (abs_nonneg _) zero_le_one
  linarith

set_option maxHeartbeats 800000 in
/-- Sharp upper bound for the twisted prime-weighted quadratic form `Q2Div` with `y = yMaynard`. -/
lemma abs_Q2Div_le {K R D : ℕ} {B τ : ℝ}
    (hK : 1 ≤ K) (hR2 : 2 ≤ R) (hD10 : 10 ≤ D) (hDK : 100 * (K * K + 1) ≤ D)
    (hB : 0 ≤ B)
    (m : Fin K) (a b : Fin K → ℕ) (ham : a m = 1) (hbm : b m = 1)
    (hab_sq : Squarefree (∏ i : Fin K, Nat.lcm (a i) (b i)))
    (hab_cop : ∀ i : Fin K, Nat.Coprime (Nat.lcm (a i) (b i)) (TZPS.primorial D)) :
    let W := TZPS.primorial D
    let S_ab := (∏ i : Fin K, Nat.lcm (a i) (b i)).primeFactors
    |Q2Div K R W m (lambdaOfY K R W (yMaynard W B τ R)) a b| ≤
      16 * (∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - 2)) * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by
  intro W S_ab
  set y := yMaynard W B τ R (K := K)
  set lam := lambdaOfY K R W y
  have hI_nn : 0 ≤ mI1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hJ_nn : 0 ≤ mJ1 W B τ R := Finset.sum_nonneg fun _ _ => div_nonneg (mwt_nonneg hB hR2) (Nat.cast_nonneg _)
  have hS_gtD : ∀ p ∈ S_ab, D < p := fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
    by_contra hle
    exact hpp.not_dvd_one ((hab_cop i).gcd_eq_one ▸ Nat.dvd_gcd hi ((prime_dvd_primorial_iff hpp).mpr (by omega)))
  have hS_prod_nn : 0 ≤ ∏ p ∈ S_ab, (3 : ℝ) / ((p : ℝ) - 2) := Finset.prod_nonneg fun p hp => by
    have hp10 : (10 : ℝ) < (p : ℝ) := by exact_mod_cast (show 10 < p by have := hS_gtD p hp; omega)
    have : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  by_cases hleR : ∀ i : Fin K, a i ≤ R ∧ b i ≤ R
  · set P := (Finset.Ioc D R).filter Nat.Prime
    have ha_pos : ∀ i : Fin K, 1 ≤ a i := fun i => by
      have hlcm_ne : Nat.lcm (a i) (b i) ≠ 0 :=
        (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))).ne_zero
      exact Nat.pos_of_ne_zero fun h0 => hlcm_ne (by simp [h0])
    have hb_pos : ∀ i : Fin K, 1 ≤ b i := fun i => by
      have hlcm_ne : Nat.lcm (a i) (b i) ≠ 0 :=
        (squarefree_of_dvd hab_sq (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i))).ne_zero
      exact Nat.pos_of_ne_zero fun h0 => hlcm_ne (by simp [h0])
    have hab_pf : S_ab ⊆ P := fun p hp => by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hpd
      have hle : p ≤ R := by
        rcases (prime_dvd_lcm_two_iff_tw hpp).mp hi with ha | hb
        · exact (Nat.le_of_dvd (ha_pos i) ha).trans (hleR i).1
        · exact (Nat.le_of_dvd (hb_pos i) hb).trans (hleR i).2
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hS_gtD p hp, hle⟩, hpp⟩
    have hodd_coord : ∀ x ∈ CoordSqf R W, ∀ p ∈ x.primeFactors, 3 ≤ p := fun x hx p hp => by
      have hx' := mem_CoordSqf_iff.mp hx
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp_gt : D < p := by
        by_contra hle
        exact hpp.not_dvd_one (hx'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
          ((prime_dvd_primorial_iff hpp).mpr (by omega)))
      omega
    have hy_supp : ∀ r, r ∉ TupleBox K R W → y r = 0 := fun _ hr => yMaynard_supp hr
    have hy_nn : ∀ r, 0 ≤ y r := fun r => yMaynard_nonneg hB hR2 r
    have hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r := fun r c hc => yMaynard_dec hB hR2 r c hc
    have h1_mem : 1 ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, by omega, squarefree_one, Nat.coprime_one_left W⟩
    set GBox := Fintype.piFinset (fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
    set SBox := Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1})
    set Tup2 := (GBox ×ˢ SBox).filter (fun gs => Squarefree ((∏ i : Fin K, gs.1 i) * ∏ q : Fin K × Fin K, gs.2 q))
    let tup2A : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => gs.1 i * ∏ j : Fin K, gs.2 (i, j)
    let tup2B : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => gs.1 j * ∏ i : Fin K, gs.2 (i, j)
    let tup2A' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => Nat.lcm (a i) (tup2A gs i)
    let tup2B' : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => Nat.lcm (b j) (tup2B gs j)
    -- Step 1: expand `Q2Div` over `Tup2`
    have hQ2_exp : Q2Div K R W m lam a b =
        ∑ gs ∈ Tup2,
          if tup2A' gs ∈ TupleBox K R W ∧ tup2B' gs ∈ TupleBox K R W then
            (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
              (zMarg R W m y (tup2A' gs) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * (totient2 (tup2A' gs i) : ℝ))) *
              (zMarg R W m y (tup2B' gs) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * (totient2 (tup2B' gs j) : ℝ)))
          else 0 := by
      have hstep1 : ∀ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
          ∀ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          (if (∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
          else 0) =
          (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
            ∑ gs ∈ Tup2,
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0 := by
        intro d hd e he
        have hd_tb := (mem_filter.mp hd).1; have hdm := (mem_filter.mp hd).2
        have he_tb := (mem_filter.mp he).1; have hem := (mem_filter.mp he).2
        have hd_sq := (mem_filter.mp hd_tb).1; have he_sq := (mem_filter.mp he_tb).1
        have hd' := mem_SqfTupleBox_iff.mp hd_sq; have he' := mem_SqfTupleBox_iff.mp he_sq
        have hsum_inner : (∑ gs ∈ Tup2,
              if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
            if ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i then
              (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) *
                (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0)
            else 0 := by
          by_cases hab_de : ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i
          · rw [if_pos hab_de]
            have hiff_ab : ∀ gs ∈ Tup2,
                ((∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j)) ↔
                (∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2) := by
              intro gs hgs
              have h1 : ((∀ i, tup2A' gs i ∣ d i) ∧ (∀ j, tup2B' gs j ∣ e j)) ↔
                  ((∀ i, tup2A gs i ∣ d i) ∧ (∀ j, tup2B gs j ∣ e j)) :=
                ⟨fun ⟨hA, hB⟩ => ⟨fun i => (Nat.dvd_lcm_right _ _).trans (hA i), fun j => (Nat.dvd_lcm_right _ _).trans (hB j)⟩,
                 fun ⟨hA, hB⟩ => ⟨fun i => Nat.lcm_dvd (hab_de i).1 (hA i), fun j => Nat.lcm_dvd (hab_de j).2 (hB j)⟩⟩
              rw [h1]; exact tup2_div_iff_helper (mem_filter.mp hgs).2
            have hsub_eq : (∑ gs ∈ Tup2,
                  if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                    (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                  else 0) =
                ∑ gs ∈ GBox ×ˢ SBox,
                  (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) *
                  (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
              have hpt_in : ∀ gs ∈ Tup2,
                  (if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                    (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                  else 0) =
                  (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) *
                  (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
                intro gs hgs; split_ifs with hc
                · obtain ⟨hg, hs⟩ := (hiff_ab gs hgs).mp hc
                  congr 1
                  · exact Finset.prod_congr rfl fun i _ => by simp [hg i]
                  · exact Finset.prod_congr rfl fun p _ => by simp [hs p]
                · have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                    fun h => hc ((hiff_ab gs hgs).mpr h)
                  by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
                  · obtain ⟨p0, hp0⟩ := not_forall.mp (fun hs => hnc ⟨hg, hs⟩)
                    rw [Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
                  · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                    rw [Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
              rw [Finset.sum_congr rfl hpt_in]
              refine Finset.sum_subset (Finset.filter_subset _ _) fun gs hgs hnot => ?_
              have hhs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → gs.2 p = 1 := fun p heq => by
                have hp := Fintype.mem_piFinset.mp (mem_product.mp hgs).2 p
                have hnotc : ¬ (p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m) := fun h => h.1 heq
                simp only [hnotc, ↓reduceIte, mem_singleton] at hp; exact hp
              have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                fun ⟨hg, hs⟩ => hnot (mem_filter.mpr ⟨hgs, squarefree_prod_Tup2_helper hd_tb he_tb hhs_diag hg hs⟩)
              by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
              · obtain ⟨p0, hp0⟩ := not_forall.mp (fun hs => hnc ⟨hg, hs⟩)
                rw [Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte]), mul_zero]
              · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                rw [Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte]), zero_mul]
            rw [hsub_eq, Finset.sum_product]
            simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
            have hG : (∑ g ∈ GBox, ∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then (totient2 (g i) : ℝ) else 0) =
                ∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ) := by
              dsimp only [GBox]
              rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
                (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (totient2 x : ℝ) else 0)]
              refine Finset.prod_congr rfl fun i _ => ?_
              by_cases him : i = m
              · subst him; simp [hdm, hem, totient2_one]
              · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, ← Finset.sum_filter]
                have hfeq : (CoordSqf R W).filter (fun x => x ∣ d i ∧ x ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
                  ext x; simp only [mem_filter, mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
                  constructor
                  · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
                  · rintro ⟨⟨h1, h2⟩, _⟩
                    exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' i).1, (Nat.le_of_dvd (hd' i).1 h1).trans (hd' i).2.1,
                      squarefree_of_dvd (hd' i).2.2.1 h1, (hd' i).2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
                rw [hfeq]
                have hgsq : Squarefree (Nat.gcd (d i) (e i)) := squarefree_of_dvd (hd' i).2.2.1 (Nat.gcd_dvd_left (d i) (e i))
                have hodd_g : ∀ p ∈ (Nat.gcd (d i) (e i)).primeFactors, 3 ≤ p := fun p hp =>
                  hodd_coord (d i) ((Fintype.mem_piFinset.mp hd_sq) i) p
                    (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (hd' i).2.2.1.ne_zero hp)
                exact_mod_cast sum_divisors_totient2 hgsq hodd_g
            have hS : (∑ s ∈ SBox, ∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
                if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0 := by
              dsimp only [SBox]
              rw [← Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1})
                (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
              have hpt : ∀ p : Fin K × Fin K,
                  (∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
                    if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0) =
                  if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1 := fun p => by
                by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
                · have hset1 : (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}) = CoordSqf R W := if_pos hc
                  rw [hset1, if_pos hc, ← Finset.sum_filter]
                  exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp hd_sq) p.1) ((Fintype.mem_piFinset.mp he_sq) p.2)
                · simp [hc]
              rw [Finset.prod_congr rfl fun p _ => hpt p]
              by_cases hcop : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
              · rw [if_pos hcop]
                exact Finset.prod_eq_one fun p _ => by by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m <;> simp [hc, hcop]
              · rw [if_neg hcop]
                push Not at hcop; obtain ⟨u, v, hne, hnc⟩ := hcop
                have hum : u ≠ m := fun h => hnc (by subst h; rw [hdm]; exact Nat.coprime_one_left _)
                have hvm : v ≠ m := fun h => hnc (by subst h; rw [hem]; exact Nat.coprime_one_right _)
                exact Finset.prod_eq_zero (mem_univ (u, v)) (by simp [hne, hum, hvm, hnc])
            rw [hG, hS]
          · rw [if_neg hab_de]
            refine Finset.sum_eq_zero fun gs _ => ?_
            have hneg : ¬ ((∀ i, tup2A' gs i ∣ d i) ∧ (∀ j, tup2B' gs j ∣ e j)) := fun ⟨hA, hB⟩ =>
              hab_de fun i => ⟨(Nat.dvd_lcm_left _ _).trans (hA i), (Nat.dvd_lcm_left _ _).trans (hB i)⟩
            simp [hneg]
        rw [hsum_inner]
        by_cases h1 : ∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i
        · by_cases h2 : ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v)
          · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
            have hlcm_tot : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) *
                (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) =
                (∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ)) := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun i _ => by exact_mod_cast totient_lcm_mul_gcd (hd' i).2.2.1 (he' i).2.2.1
            have hd0 : (∏ i : Fin K, ((d i).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (hd' i).1).ne'
            have he0 : (∏ i : Fin K, ((e i).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (he' i).1).ne'
            have hl0 : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
              exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero))).ne'
            field_simp [hd0, he0, hl0]
            calc lam d * lam e * (∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ))
                = lam d * lam e * ((∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ))) := by ring
              _ = lam d * lam e * ((∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ))) := by rw [hlcm_tot]
              _ = lam d * lam e * (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) := by ring
          · simp [h1, h2]
        · simp [h1]
      unfold Q2Div
      rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hstep1 d hd e he]
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      have hcomm : (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
            ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), ∑ gs ∈ Tup2,
              (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
                if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                  (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                else 0) =
          ∑ gs ∈ Tup2, ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
            ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
              (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
                if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                  (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                else 0 := by
        calc _ = ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1), ∑ gs ∈ Tup2,
                ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm
      rw [hcomm]
      refine Finset.sum_congr rfl fun gs hgs => ?_
      have hfactor_gs : (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
            ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
              (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
                if (∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j) then
                  (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
                else 0) =
          (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
            (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A' gs i ∣ d i), lam d / (∏ i : Fin K, ((d i).totient : ℝ))) *
            (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B' gs j ∣ e j), lam e / (∏ j : Fin K, ((e j).totient : ℝ))) := by
        have hflt_d : (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A' gs i ∣ d i) =
            ((TupleBox K R W).filter (fun d => d m = 1)).filter (fun d => ∀ i : Fin K, tup2A' gs i ∣ d i) := by ext d; simp [and_assoc]
        have hflt_e : (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B' gs j ∣ e j) =
            ((TupleBox K R W).filter (fun e => e m = 1)).filter (fun e => ∀ j : Fin K, tup2B' gs j ∣ e j) := by ext e; simp [and_assoc]
        rw [hflt_d, hflt_e, Finset.sum_filter (s := (TupleBox K R W).filter (fun d => d m = 1)),
            Finset.sum_filter (s := (TupleBox K R W).filter (fun e => e m = 1)), Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases heB : ∀ j : Fin K, tup2B' gs j ∣ e j
        · rw [if_pos heB, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by by_cases hdA : ∀ i : Fin K, tup2A' gs i ∣ d i <;> simp [hdA, heB] <;> ring
        · rw [if_neg heB, mul_zero]
          refine Finset.sum_eq_zero fun d _ => ?_
          have hneg : ¬ ((∀ i : Fin K, tup2A' gs i ∣ d i) ∧ (∀ j : Fin K, tup2B' gs j ∣ e j)) := fun h => heB h.2
          rw [if_neg hneg, mul_zero]
      rw [hfactor_gs]
      split_ifs with hAB
      · unfold zMarg
        have hA_sq := (mem_filter.mp hAB.1).1; have hB_sq := (mem_filter.mp hAB.2).1
        have hA' := mem_SqfTupleBox_iff.mp hA_sq; have hB' := mem_SqfTupleBox_iff.mp hB_sq
        have hdenA : (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * (totient2 (tup2A' gs i) : ℝ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero ?_ ?_
          · have hsq := moebius_sq_of_squarefree (hA' i).2.2.1; intro h0; rw [h0] at hsq; norm_num at hsq
          · exact_mod_cast (totient2_pos (hodd_coord _ ((Fintype.mem_piFinset.mp hA_sq) i))).ne'
        have hdenB : (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * (totient2 (tup2B' gs j) : ℝ)) ≠ 0 := by
          refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero ?_ ?_
          · have hsq := moebius_sq_of_squarefree (hB' j).2.2.1; intro h0; rw [h0] at hsq; norm_num at hsq
          · exact_mod_cast (totient2_pos (hodd_coord _ ((Fintype.mem_piFinset.mp hB_sq) j))).ne'
        rw [mul_div_cancel_left₀ _ hdenA, mul_div_cancel_left₀ _ hdenB]
      · have hemp : ∀ f : Fin K → ℕ, f ∉ TupleBox K R W →
            (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, f i ∣ d i) = ∅ := fun f hnf => by
          rw [Finset.filter_eq_empty_iff]; intro d hd ⟨_, hdiv⟩
          apply hnf; have hdtb := mem_filter.mp hd; have hd' := mem_SqfTupleBox_iff.mp hdtb.1
          have hsqf : f ∈ SqfTupleBox K R W := by
            rw [mem_SqfTupleBox_iff]; intro i
            exact ⟨Nat.pos_of_dvd_of_pos (hdiv i) (hd' i).1, (Nat.le_of_dvd (hd' i).1 (hdiv i)).trans (hd' i).2.1,
              squarefree_of_dvd (hd' i).2.2.1 (hdiv i), (hd' i).2.2.2.coprime_dvd_left (hdiv i)⟩
          have hpd : (∏ i : Fin K, f i) ∣ ∏ i : Fin K, d i := Finset.prod_dvd_prod_of_dvd f d fun i _ => hdiv i
          exact mem_filter.mpr ⟨hsqf, squarefree_of_dvd hdtb.2.1 hpd, (Nat.le_of_dvd (Finset.prod_pos fun i _ => (hd' i).1) hpd).trans hdtb.2.2⟩
        by_cases hA : tup2A' gs ∈ TupleBox K R W
        · have hB : tup2B' gs ∉ TupleBox K R W := fun h => hAB ⟨hA, h⟩
          rw [hemp _ hB, Finset.sum_empty, mul_zero]
        · rw [hemp _ hA, Finset.sum_empty, mul_zero, zero_mul]
    rw [hQ2_exp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let bad2 : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → Finset ℕ := fun gs => P.filter (fun p => ∃ q : Fin K × Fin K, p ∣ gs.2 q)
    let uOf : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => ∏ p ∈ (gs.1 i).primeFactors \ (S_ab ∪ bad2 gs), p
    have hG_sub : GBox ⊆ SqfTupleBox K R W := fun g hg => by
      rw [mem_SqfTupleBox_iff]; intro i
      have hi := Fintype.mem_piFinset.mp hg i
      split_ifs at hi; exact mem_CoordSqf_iff.mp hi; rw [mem_singleton.mp hi]; exact mem_CoordSqf_iff.mp h1_mem
    have hG_dvd : ∀ g ∈ GBox, ∀ u : Fin K → ℕ, (∀ i : Fin K, u i ∣ g i) → u ∈ GBox := fun g hg u hu => by
      rw [Fintype.mem_piFinset]; intro i
      have hi := Fintype.mem_piFinset.mp hg i
      by_cases him : i = m
      · subst him; simp only [ne_eq, not_true_eq_false, ↓reduceIte, mem_singleton] at hi ⊢
        exact Nat.dvd_one.mp (hi ▸ hu i)
      · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at hi ⊢
        have hi' := mem_CoordSqf_iff.mp hi
        exact mem_CoordSqf_iff.mpr ⟨Nat.pos_of_dvd_of_pos (hu i) hi'.1, (Nat.le_of_dvd hi'.1 (hu i)).trans hi'.2.1,
          squarefree_of_dvd hi'.2.2.1 (hu i), hi'.2.2.2.coprime_dvd_left (hu i)⟩
    have hS_sub : SBox ⊆ Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 then CoordSqf R W else {1}) := fun s hs => by
      rw [Fintype.mem_piFinset]; intro p
      have hp := Fintype.mem_piFinset.mp hs p
      split_ifs at hp with h1
      · simp [h1.1, hp]
      · rw [mem_singleton.mp hp]; split_ifs; exact h1_mem; exact mem_singleton_self 1
    have hpt_abs : ∀ gs ∈ Tup2,
        |if tup2A' gs ∈ TupleBox K R W ∧ tup2B' gs ∈ TupleBox K R W then
          (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
            (zMarg R W m y (tup2A' gs) / (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * (totient2 (tup2A' gs i) : ℝ))) *
            (zMarg R W m y (tup2B' gs) / (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * (totient2 (tup2B' gs j) : ℝ)))
        else 0| ≤
        ((∏ i : Fin K, psiC 2 (gs.1 i)) /
          ((∏ i : Fin K, psiC 2 (tup2A' gs i)) * (∏ j : Fin K, psiC 2 (tup2B' gs j)))) *
        (4 * (Ymarg R W m y (uOf gs)) ^ 2) := by
      intro gs hgs
      have hgs_m := mem_product.mp (mem_filter.mp hgs).1
      have hg' := mem_SqfTupleBox_iff.mp (hG_sub hgs_m.1)
      have hgm : gs.1 m = 1 := by have hm := Fintype.mem_piFinset.mp hgs_m.1 m; simp at hm; exact hm
      have hsm_row : ∀ j : Fin K, gs.2 (m, j) = 1 := fun j => by
        have hm := Fintype.mem_piFinset.mp hgs_m.2 (m, j); simp at hm; exact hm
      have hsm_col : ∀ i : Fin K, gs.2 (i, m) = 1 := fun i => by
        have hm := Fintype.mem_piFinset.mp hgs_m.2 (i, m); simp at hm; exact hm
      have hAm : tup2A' gs m = 1 := by
        dsimp only [tup2A', tup2A]; rw [ham, hgm, Finset.prod_eq_one fun j _ => hsm_row j]; simp
      have hBm : tup2B' gs m = 1 := by
        dsimp only [tup2B', tup2B]; rw [hbm, hgm, Finset.prod_eq_one fun i _ => hsm_col i]; simp
      have hodd_g : ∀ i, ∀ p ∈ (gs.1 i).primeFactors, 3 ≤ p := fun i => hodd_coord _ ((Fintype.mem_piFinset.mp (hG_sub hgs_m.1)) i)
      split_ifs with hAB
      · have hA_sq := (mem_filter.mp hAB.1).1; have hB_sq := (mem_filter.mp hAB.2).1
        have hA' := mem_SqfTupleBox_iff.mp hA_sq; have hB' := mem_SqfTupleBox_iff.mp hB_sq
        have habs_mu : ∀ n : ℕ, Squarefree n → |(ArithmeticFunction.moebius n : ℝ)| = 1 := fun n hn => by
          have hsq := moebius_sq_of_squarefree hn
          nlinarith only [sq_abs (ArithmeticFunction.moebius n : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius n : ℝ)]
        have hmu_s : (∏ p : Fin K × Fin K, |(ArithmeticFunction.moebius (gs.2 p) : ℝ)|) = 1 :=
          Finset.prod_eq_one fun p _ => habs_mu _ (by
            have hp := Fintype.mem_piFinset.mp hgs_m.2 p
            split_ifs at hp; exact (mem_CoordSqf_iff.mp hp).2.2.1; rw [mem_singleton.mp hp]; exact squarefree_one)
        have hmu_A : (∏ i : Fin K, |(ArithmeticFunction.moebius (tup2A' gs i) : ℝ) * (totient2 (tup2A' gs i) : ℝ)|) =
            ∏ i : Fin K, psiC 2 (tup2A' gs i) := Finset.prod_congr rfl fun i _ => by
          rw [abs_mul, habs_mu _ (hA' i).2.2.1, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
              psiC_eq_totient2 (hodd_coord _ ((Fintype.mem_piFinset.mp hA_sq) i))]
        have hmu_B : (∏ j : Fin K, |(ArithmeticFunction.moebius (tup2B' gs j) : ℝ) * (totient2 (tup2B' gs j) : ℝ)|) =
            ∏ j : Fin K, psiC 2 (tup2B' gs j) := Finset.prod_congr rfl fun j _ => by
          rw [abs_mul, habs_mu _ (hB' j).2.2.1, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
              psiC_eq_totient2 (hodd_coord _ ((Fintype.mem_piFinset.mp hB_sq) j))]
        have hpsi_g : (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) = ∏ i : Fin K, psiC 2 (gs.1 i) :=
          Finset.prod_congr rfl fun i _ => (psiC_eq_totient2 (hodd_g i)).symm
        rw [abs_mul, abs_mul, abs_mul, abs_div, abs_div,
            abs_of_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _),
            Finset.abs_prod, Finset.abs_prod, Finset.abs_prod,
            hmu_s, mul_one, hmu_A, hmu_B, hpsi_g]
        have hzA := abs_zMarg_le_two_Ymarg (by omega) hD10 hDK m y hy_supp hy_nn hy_dec hAB.1 hAm
        have hzB := abs_zMarg_le_two_Ymarg (by omega) hD10 hDK m y hy_supp hy_nn hy_dec hAB.2 hBm
        have hu_dvd_g : ∀ i : Fin K, uOf gs i ∣ gs.1 i := fun i => by
          dsimp only [uOf]
          have h := Finset.prod_dvd_prod_of_subset ((gs.1 i).primeFactors \ (S_ab ∪ bad2 gs)) (gs.1 i).primeFactors (fun p => p) Finset.sdiff_subset
          rwa [Nat.prod_primeFactors_of_squarefree (hg' i).2.2.1] at h
        have hu_pos : ∀ i : Fin K, 1 ≤ uOf gs i := fun i => Nat.pos_of_dvd_of_pos (hu_dvd_g i) (hg' i).1
        have hum : uOf gs m = 1 := Nat.dvd_one.mp (hgm ▸ hu_dvd_g m)
        have hYA : Ymarg R W m y (tup2A' gs) ≤ Ymarg R W m y (uOf gs) := by
          have hdvd : ∀ i : Fin K, uOf gs i ∣ tup2A' gs i := fun i =>
            ((hu_dvd_g i).trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)
          have hmul : tup2A' gs = fun i => uOf gs i * (tup2A' gs i / uOf gs i) := by
            funext i; exact (Nat.mul_div_cancel' (hdvd i)).symm
          rw [hmul]
          exact Ymarg_mul_le_tw m y hy_dec (uOf gs) (fun i => tup2A' gs i / uOf gs i)
            (fun i => Nat.div_pos (Nat.le_of_dvd (hA' i).1 (hdvd i)) (hu_pos i)) (by simp [hAm, hum])
        have hYB : Ymarg R W m y (tup2B' gs) ≤ Ymarg R W m y (uOf gs) := by
          have hdvd : ∀ j : Fin K, uOf gs j ∣ tup2B' gs j := fun j =>
            ((hu_dvd_g j).trans (dvd_mul_right _ _)).trans (Nat.dvd_lcm_right _ _)
          have hmul : tup2B' gs = fun j => uOf gs j * (tup2B' gs j / uOf gs j) := by
            funext j; exact (Nat.mul_div_cancel' (hdvd j)).symm
          rw [hmul]
          exact Ymarg_mul_le_tw m y hy_dec (uOf gs) (fun j => tup2B' gs j / uOf gs j)
            (fun j => Nat.div_pos (Nat.le_of_dvd (hB' j).1 (hdvd j)) (hu_pos j)) (by simp [hBm, hum])
        have hzAB : |zMarg R W m y (tup2A' gs)| * |zMarg R W m y (tup2B' gs)| ≤ 4 * (Ymarg R W m y (uOf gs)) ^ 2 := by
          have h1 := hzA.trans (mul_le_mul_of_nonneg_left hYA (by norm_num))
          have h2 := hzB.trans (mul_le_mul_of_nonneg_left hYB (by norm_num))
          have hmul := mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg (by norm_num) (Ymarg_nonneg_tw m y hy_nn _))
          linarith [hmul, show (2 * Ymarg R W m y (uOf gs)) * (2 * Ymarg R W m y (uOf gs)) = 4 * (Ymarg R W m y (uOf gs)) ^ 2 by ring]
        have hre : (∏ i : Fin K, psiC 2 (gs.1 i)) * (|zMarg R W m y (tup2A' gs)| / (∏ i : Fin K, psiC 2 (tup2A' gs i))) *
              (|zMarg R W m y (tup2B' gs)| / (∏ j : Fin K, psiC 2 (tup2B' gs j))) =
            ((∏ i : Fin K, psiC 2 (gs.1 i)) /
              ((∏ i : Fin K, psiC 2 (tup2A' gs i)) * (∏ j : Fin K, psiC 2 (tup2B' gs j)))) *
            (|zMarg R W m y (tup2A' gs)| * |zMarg R W m y (tup2B' gs)|) := by ring
        rw [hre]
        have hrat_nn : 0 ≤ (∏ i : Fin K, psiC 2 (gs.1 i)) /
            ((∏ i : Fin K, psiC 2 (tup2A' gs i)) * (∏ j : Fin K, psiC 2 (tup2B' gs j))) := by
          exact div_nonneg (Finset.prod_nonneg fun i _ => (psiC_pos le_rfl (hodd_g i)).le)
            (mul_nonneg (Finset.prod_nonneg fun i _ => (psiC_pos le_rfl (hodd_coord _ ((Fintype.mem_piFinset.mp hA_sq) i))).le)
              (Finset.prod_nonneg fun j _ => (psiC_pos le_rfl (hodd_coord _ ((Fintype.mem_piFinset.mp hB_sq) j))).le))
        exact mul_le_mul_of_nonneg_left hzAB hrat_nn
      · rw [abs_zero]
        have hodd_A : ∀ i, ∀ p ∈ (tup2A' gs i).primeFactors, 3 ≤ p := fun i p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := (prime_dvd_lcm_two_iff_tw hpp).mp (Nat.dvd_of_mem_primeFactors hp)
          rcases hpd with ha | hm
          · have hmem : p ∈ S_ab := Nat.mem_primeFactors.mpr ⟨hpp, (ha.trans (Nat.dvd_lcm_left _ _)).trans
              (Finset.dvd_prod_of_mem (fun j => Nat.lcm (a j) (b j)) (mem_univ i)), hab_sq.ne_zero⟩
            have := hS_gtD p hmem; omega
          · rcases hpp.dvd_mul.mp hm with hg1 | hs1
            · exact hodd_g i p (Nat.mem_primeFactors.mpr ⟨hpp, hg1, (hg' i).2.2.1.ne_zero⟩)
            · obtain ⟨j, _, hj⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
              have hsj := Fintype.mem_piFinset.mp hgs_m.2 (i, j)
              split_ifs at hsj
              · exact hodd_coord _ hsj p (Nat.mem_primeFactors.mpr ⟨hpp, hj, (mem_CoordSqf_iff.mp hsj).2.2.1.ne_zero⟩)
              · rw [mem_singleton.mp hsj] at hj; exact absurd hj hpp.not_dvd_one
        have hodd_B : ∀ j, ∀ p ∈ (tup2B' gs j).primeFactors, 3 ≤ p := fun j p hp => by
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := (prime_dvd_lcm_two_iff_tw hpp).mp (Nat.dvd_of_mem_primeFactors hp)
          rcases hpd with hb | hm
          · have hmem : p ∈ S_ab := Nat.mem_primeFactors.mpr ⟨hpp, (hb.trans (Nat.dvd_lcm_right _ _)).trans
              (Finset.dvd_prod_of_mem (fun l => Nat.lcm (a l) (b l)) (mem_univ j)), hab_sq.ne_zero⟩
            have := hS_gtD p hmem; omega
          · rcases hpp.dvd_mul.mp hm with hg1 | hs1
            · exact hodd_g j p (Nat.mem_primeFactors.mpr ⟨hpp, hg1, (hg' j).2.2.1.ne_zero⟩)
            · obtain ⟨i, _, hi⟩ := (TZPS.prime_dvd_finset_prod_iff hpp _ _).mp hs1
              have hsi := Fintype.mem_piFinset.mp hgs_m.2 (i, j)
              split_ifs at hsi
              · exact hodd_coord _ hsi p (Nat.mem_primeFactors.mpr ⟨hpp, hi, (mem_CoordSqf_iff.mp hsi).2.2.1.ne_zero⟩)
              · rw [mem_singleton.mp hsi] at hi; exact absurd hi hpp.not_dvd_one
        refine mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => (psiC_pos le_rfl (hodd_g i)).le)
          (mul_nonneg (Finset.prod_nonneg fun i _ => (psiC_pos le_rfl (hodd_A i)).le)
            (Finset.prod_nonneg fun j _ => (psiC_pos le_rfl (hodd_B j)).le))) (mul_nonneg (by norm_num) (sq_nonneg _))
    refine (Finset.sum_le_sum hpt_abs).trans ?_
    have hratio := tup2_ratio_sum_le hK hD10 hDK (c := 2) (by norm_num) le_rfl
      GBox hG_sub hG_dvd SBox hS_sub a b hab_sq hab_pf ha_pos hb_pos
      (fun u => 4 * (Ymarg R W m y u) ^ 2) (fun _ => mul_nonneg (by norm_num) (sq_nonneg _))
    refine hratio.trans ?_
    -- Bound `∑_{u ∈ GBox_sqf} 4 * Ymarg(u)^2 / ∏ φ_2(u i) ≤ 8 * J^2 * I^(K - 1)`
    have hYmarg_bd : ∀ u ∈ GBox, Ymarg R W m y u ≤ (∏ i ∈ Finset.univ.erase m, mwt W B τ R (u i)) * mJ1 W B τ R := by
      intro u _
      unfold Ymarg
      have h1 : ∀ rm ∈ CoordSqf R W,
          y (Function.update u m rm) / (rm.totient : ℝ) ≤
            (∏ i ∈ Finset.univ.erase m, mwt W B τ R (u i)) * (mwt W B τ R rm / (rm.totient : ℝ)) := fun rm _ => by
        have hyle : y (Function.update u m rm) ≤ ∏ i : Fin K, mwt W B τ R (Function.update u m rm i) := by
          unfold y yMaynard; split_ifs; exact le_rfl
          exact Finset.prod_nonneg fun _ _ => mwt_nonneg hB hR2
        have hprod_eq : (∏ i : Fin K, mwt W B τ R (Function.update u m rm i)) =
            mwt W B τ R rm * ∏ i ∈ Finset.univ.erase m, mwt W B τ R (u i) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ m)]
          simp only [Function.update_self]
          congr 1; exact Finset.prod_congr rfl fun i hi => by simp [Function.update_of_ne (mem_erase.mp hi).1]
        rw [hprod_eq] at hyle
        have hdiv := div_le_div_of_nonneg_right hyle (Nat.cast_nonneg rm.totient)
        exact hdiv.trans_eq (by ring)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.mul_sum]
      have hmJ1_eq : (∑ rm ∈ CoordSqf R W, mwt W B τ R rm / (rm.totient : ℝ)) = mJ1 W B τ R := by
        unfold mJ1
        refine Finset.sum_subset (Finset.filter_subset _ _) fun d hd hnd => ?_
        have h0 : mwt W B τ R d = 0 := mwt_of_neg fun hc => hnd (mem_CoordSqf_iff.mpr ⟨hc.1, (mem_Icc.mp hd).2, hc.2.2.1, hc.2.2.2⟩)
        rw [h0, zero_div]
      rw [hmJ1_eq]
    have hdiag_sum : (∑ u ∈ GBox.filter (fun u => Squarefree (∏ i : Fin K, u i)),
          (4 * (Ymarg R W m y u) ^ 2) / (∏ i : Fin K, psiC 2 (u i))) ≤
        8 * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) := by
      have hsub_sum : (∑ u ∈ GBox.filter (fun u => Squarefree (∏ i : Fin K, u i)),
            (4 * (Ymarg R W m y u) ^ 2) / (∏ i : Fin K, psiC 2 (u i))) ≤
          ∑ u ∈ GBox, (4 * (mJ1 W B τ R) ^ 2) *
            ∏ i : Fin K, if i ≠ m then (mwt W B τ R (u i)) ^ 2 / (totient2 (u i) : ℝ) else 1 := by
        have hle1 : (∑ u ∈ GBox.filter (fun u => Squarefree (∏ i : Fin K, u i)),
              (4 * (Ymarg R W m y u) ^ 2) / (∏ i : Fin K, psiC 2 (u i))) ≤
            ∑ u ∈ GBox, (4 * (Ymarg R W m y u) ^ 2) / (∏ i : Fin K, psiC 2 (u i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun u hu _ => by
            refine div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.prod_nonneg fun i _ => ?_)
            exact (psiC_pos le_rfl (hodd_coord _ ((Fintype.mem_piFinset.mp (hG_sub hu)) i))).le
        refine hle1.trans (Finset.sum_le_sum fun u hu => ?_)
        have hum : u m = 1 := by have hm := Fintype.mem_piFinset.mp hu m; simp at hm; exact hm
        have hYsq : (Ymarg R W m y u) ^ 2 ≤ (mJ1 W B τ R) ^ 2 * ∏ i ∈ Finset.univ.erase m, (mwt W B τ R (u i)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Ymarg_nonneg_tw m y hy_nn u) (hYmarg_bd u hu) 2
          rw [mul_pow, ← Finset.prod_pow] at h1; linarith
        have hden : (∏ i : Fin K, psiC 2 (u i)) = ∏ i ∈ Finset.univ.erase m, (totient2 (u i) : ℝ) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ m), hum]
          have hp1 : psiC 2 1 = 1 := by simp [psiC]
          rw [hp1, one_mul]
          exact Finset.prod_congr rfl fun i _ => psiC_eq_totient2 (hodd_coord _ ((Fintype.mem_piFinset.mp (hG_sub hu)) i))
        have hden_pos : 0 < ∏ i ∈ Finset.univ.erase m, (totient2 (u i) : ℝ) :=
          Finset.prod_pos fun i _ => by exact_mod_cast totient2_pos (hodd_coord _ ((Fintype.mem_piFinset.mp (hG_sub hu)) i))
        rw [hden]
        have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYsq (by norm_num : (0 : ℝ) ≤ 4)) hden_pos.le
        refine hdiv.trans_eq ?_
        rw [← mul_assoc, mul_div_assoc, ← Finset.prod_div_distrib]
        congr 1; rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ m)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, one_mul]
        exact Finset.prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
      refine hsub_sum.trans ?_
      rw [← Finset.mul_sum]
      dsimp only [GBox]
      rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
        (f := fun (i : Fin K) (x : ℕ) => if i ≠ m then (mwt W B τ R x) ^ 2 / (totient2 x : ℝ) else 1)]
      have hprod_le : (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}),
            if i ≠ m then (mwt W B τ R x) ^ 2 / (totient2 x : ℝ) else 1) ≤
          (Real.exp (4 / (D : ℝ)) * mI1 W B τ R) ^ (K - 1) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (mem_univ m)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_singleton, one_mul]
        have hle1 : (∏ i ∈ Finset.univ.erase m, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}),
              if i ≠ m then (mwt W B τ R x) ^ 2 / (totient2 x : ℝ) else 1) ≤
            ∏ _i ∈ Finset.univ.erase m, (Real.exp (4 / (D : ℝ)) * mI1 W B τ R) := by
          refine prod_le_prod_nonneg (fun i hi => Finset.sum_nonneg fun x _ => ?_) (fun i hi => ?_)
          · simp only [(mem_erase.mp hi).1, ne_eq, not_false_eq_true, ↓reduceIte]
            exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
          · simp only [(mem_erase.mp hi).1, ne_eq, not_false_eq_true, ↓reduceIte]
            exact sum_mwt_sq_div_totient2_le hD10 hR2 hB
        refine hle1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ m), Finset.card_univ, Fintype.card_fin]
      have hexp_le : (Real.exp (4 / (D : ℝ)) * mI1 W B τ R) ^ (K - 1) ≤ 2 * (mI1 W B τ R) ^ (K - 1) := by
        rw [mul_pow, ← Real.exp_nat_mul]
        have harg : ((K - 1 : ℕ) : ℝ) * (4 / (D : ℝ)) ≤ 1 / 25 := by
          have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
          have hKK : K ≤ K * K := Nat.le_mul_self K
          have hnat : 100 * (K - 1) ≤ D := by omega
          have hnatR : (100 : ℝ) * ((K - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
          rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.mpr harg).trans exp_one_div_25_le_two) (pow_nonneg hI_nn _)
      have hcomb := mul_le_mul_of_nonneg_left (hprod_le.trans hexp_le) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (mJ1 W B τ R)))
      linarith only [hcomb, show 4 * (mJ1 W B τ R) ^ 2 * (2 * (mI1 W B τ R) ^ (K - 1)) =
        8 * (mJ1 W B τ R) ^ 2 * (mI1 W B τ R) ^ (K - 1) by ring]
    have hcomb := mul_le_mul_of_nonneg_left hdiag_sum (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS_prod_nn)
    exact hcomb.trans_eq (by ring)
  · have hQ0 : Q2Div K R W m lam a b = 0 := by
      unfold Q2Div
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun e he => ?_
      have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hd).1).1
      have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp he).1).1
      have hneg : ¬ ((∀ i : Fin K, a i ∣ d i ∧ b i ∣ e i) ∧ (∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v))) := by
        rintro ⟨hab_d, _⟩; apply hleR; intro i
        exact ⟨(Nat.le_of_dvd (hd' i).1 (hab_d i).1).trans (hd' i).2.1,
               (Nat.le_of_dvd (he' i).1 (hab_d i).2).trans (he' i).2.1⟩
      simp [hneg]
    rw [hQ0, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hS_prod_nn) (sq_nonneg _)) (pow_nonneg hI_nn _)

end AkenoGap

