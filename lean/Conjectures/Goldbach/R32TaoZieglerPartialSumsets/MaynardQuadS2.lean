import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MaynardQuadS1

open Finset BigOperators

namespace TZPS

/-!
Lower bound for the prime-weighted Maynard quadratic form `S2^(m)` under `GrhProgHyp`.
Uses `sum_divisors_moebius_mul_div_totient`, `sum_divisors_totient2`,
`mul_totient2_div_sq_bounds`, `sum_inv_totient_sq_gt1_le`, and `sum_inv_totient2_sq_gt1_le`.
-/

/-- 1D marginal sum `Y^(m)(y)(a) = ∑_{r_m} y(a[m ↦ r_m]) / φ(r_m)`. -/
noncomputable def Ymarg {K : ℕ} (R W : ℕ) (m : Fin K) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  ∑ rm ∈ CoordSqf R W, y (Function.update a m rm) / (rm.totient : ℝ)

/-- Diagonal target for `S2^(m)`: `∑_{u ∈ TupleBox, u m = 1} Y^(m)(u)^2 / ∏_{i} φ(u i)`. -/
noncomputable def D2_diag {K : ℕ} (R W : ℕ) (m : Fin K) (y : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ u ∈ (TupleBox K R W).filter (fun u => u m = 1),
    (Ymarg R W m y u) ^ 2 / (∏ i : Fin K, ((u i).totient : ℝ))

/-- Exact `z^(m)(a)` transform for `S2^(m)` diagonalization. -/
noncomputable def zMarg {K : ℕ} (R W : ℕ) (m : Fin K) (y : (Fin K → ℕ) → ℝ) (a : Fin K → ℕ) : ℝ :=
  (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
    ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i),
      lambdaOfY K R W y d / (∏ i : Fin K, ((d i).totient : ℝ))

/-- `S2^(m)` quadratic form over `TupleBox K R W` with `d m = e m = 1`. -/
noncomputable def Q2 {K : ℕ} (R W : ℕ) (m : Fin K) (lam : (Fin K → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
    ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
      if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
        lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
      else 0

lemma totient2_le_totient {a : ℕ} (ha : Squarefree a) : totient2 a ≤ a.totient := by
  rw [totient_eq_prod_primeFactors ha ha.ne_zero]
  unfold totient2
  exact Finset.prod_le_prod fun p _ => by omega

private lemma Ymarg_nonneg {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ) (hy_nn : ∀ r, 0 ≤ y r)
    (a : Fin K → ℕ) : 0 ≤ Ymarg R W m y a :=
  Finset.sum_nonneg fun _ _ => div_nonneg (hy_nn _) (Nat.cast_nonneg _)

private lemma Ymarg_mul_le {K R W : ℕ} (m : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    (a c : Fin K → ℕ) (hc : ∀ i, 1 ≤ c i) (hcm : c m = 1) :
    Ymarg R W m y (fun i => a i * c i) ≤ Ymarg R W m y a := by
  unfold Ymarg
  refine Finset.sum_le_sum fun rm _ => ?_
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heq : Function.update (fun i => a i * c i) m rm = fun i => (Function.update a m rm i) * c i := by
    funext i
    by_cases him : i = m
    · subst him; simp [hcm]
    · simp [him]
  rw [heq]
  exact hy_dec (Function.update a m rm) c hc

/-- Exact identity and sharp bounds `(98/100) Y^(m)(a) ≤ z^(m)(a) ≤ (101/100) Y^(m)(a)`. -/
private lemma zMarg_bounds {K R D : ℕ} (hR : 1 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (m : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {a : Fin K → ℕ} (ha_box : a ∈ TupleBox K R (primorial D)) (ham : a m = 1) :
    (98 / 100 : ℝ) * Ymarg R (primorial D) m y a ≤ zMarg R (primorial D) m y a ∧
    zMarg R (primorial D) m y a ≤ (101 / 100 : ℝ) * Ymarg R (primorial D) m y a := by
  set W := primorial D
  have hD4 : 4 ≤ D := by have : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_two_pow; omega
  have ha_sqbox := (mem_filter.mp ha_box).1
  have ha' := mem_SqfTupleBox_iff.mp ha_sqbox
  -- Step 1: Expand `zMarg` by substituting `lambdaOfY`, swapping `d` and `r`, and applying `sum_divisors_moebius_mul_div_totient`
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
      have hd_tb := (mem_filter.mp hd).1
      have hd_sq := (mem_filter.mp hd_tb).1
      unfold lambdaOfY
      simp only [hd_sq, ↓reduceIte]
      have hfilt_eq : (∑ r ∈ (SqfTupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ))) =
          ∑ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, d i ∣ r i),
            y r / (∏ i : Fin K, ((r i).totient : ℝ)) := by
        symm
        refine Finset.sum_subset (fun r hr => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩) fun r hr hnr => ?_
        have hnot : r ∉ TupleBox K R W := fun htb => hnr (mem_filter.mpr ⟨htb, (mem_filter.mp hr).2⟩)
        rw [hy_supp r hnot, zero_div]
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
        intro d hd
        have had := (mem_filter.mp hd).2.2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext r; simp only [mem_filter]
        constructor
        · rintro ⟨hr, hdr⟩; exact ⟨⟨hr, fun i _ => (had i).trans (hdr i)⟩, hdr⟩
        · rintro ⟨⟨hr, _⟩, hdr⟩; exact ⟨hr, hdr⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr ?_ (fun _ _ => mul_comm _ _)
      ext d; simp only [mem_filter]
      constructor
      · rintro ⟨⟨hd, hdm, h1⟩, h2⟩; exact ⟨hd, hdm, fun i => ⟨h1 i, h2 i⟩⟩
      · rintro ⟨hd, hdm, h12⟩; exact ⟨⟨hd, hdm, fun i => (h12 i).1⟩, fun i => (h12 i).2⟩
    rw [hswap]
    have hinner : ∀ r ∈ (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i),
        (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i),
          ∏ i : Fin K, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ) / ((d i).totient : ℝ)) =
        ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1 := by
      intro r hr
      have hr_tb := (mem_filter.mp hr).1
      have hr_sq := (mem_filter.mp hr_tb).1
      have hr' := mem_SqfTupleBox_iff.mp hr_sq
      have har : ∀ i : Fin K, a i ∣ r i := fun i => by
        by_cases him : i = m
        · subst him; rw [ham]; exact one_dvd _
        · exact (mem_filter.mp hr).2 i him
      have hset : (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i) =
          Fintype.piFinset (fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) := by
        ext d
        simp only [mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, hdm, hdiv⟩ i
          by_cases him : i = m
          · subst him; simp [hdm]
          · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
                (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
            rw [h1, mem_filter, Nat.mem_divisors]
            exact ⟨⟨(hdiv i).2, (hr' i).2.2.1.ne_zero⟩, (hdiv i).1⟩
        · intro h
          have hdm : d m = 1 := by have hm := h m; simp at hm; exact hm
          have hdiv : ∀ i : Fin K, a i ∣ d i ∧ d i ∣ r i := fun i => by
            have hi := h i
            by_cases him : i = m
            · subst him; simp at hi; rw [hi, ham]; exact ⟨dvd_refl 1, one_dvd _⟩
            · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
                  (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
              rw [h1, mem_filter, Nat.mem_divisors] at hi
              exact ⟨hi.2, hi.1.1⟩
          have hd_sq : d ∈ SqfTupleBox K R W := by
            rw [mem_SqfTupleBox_iff]; intro i
            exact ⟨Nat.pos_of_dvd_of_pos (hdiv i).2 (hr' i).1,
              (Nat.le_of_dvd (hr' i).1 (hdiv i).2).trans (hr' i).2.1,
              squarefree_of_dvd (hr' i).2.2.1 (hdiv i).2, (hr' i).2.2.2.coprime_dvd_left (hdiv i).2⟩
          have hprod_dvd : (∏ i : Fin K, d i) ∣ ∏ i : Fin K, r i :=
            Finset.prod_dvd_prod_of_dvd d r fun i _ => (hdiv i).2
          have hr_pos : 0 < ∏ i : Fin K, r i := Finset.prod_pos fun i _ => (hr' i).1
          exact ⟨mem_filter.mpr ⟨hd_sq, squarefree_of_dvd (mem_filter.mp hr_tb).2.1 hprod_dvd,
            (Nat.le_of_dvd hr_pos hprod_dvd).trans (mem_filter.mp hr_tb).2.2⟩, hdm, hdiv⟩
      rw [hset, ← Finset.prod_univ_sum
        (t := fun i : Fin K => if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1})
        (f := fun (_ : Fin K) (x : ℕ) => (ArithmeticFunction.moebius x : ℝ) * (x : ℝ) / (x.totient : ℝ))]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases him : i = m
      · subst him; simp
      · have h1 : (if i ≠ m then (r i).divisors.filter (fun x => a i ∣ x) else {1}) =
            (r i).divisors.filter (fun x => a i ∣ x) := by simp [him]
        have h2 : (if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
            (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) := by simp [him]
        rw [h1, h2]
        exact sum_divisors_moebius_mul_div_totient (hr' i).2.2.1 (har i)
    rw [Finset.sum_congr rfl fun r hr => by rw [hinner r hr], Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hr).1).1
    have har : ∀ i : Fin K, a i ∣ r i := fun i => by
      by_cases him : i = m
      · subst him; rw [ham]; exact one_dvd _
      · exact (mem_filter.mp hr).2 i him
    -- Factor `r i = a i * (r i / a i)` for each `i ≠ m`, and `a m = 1`
    have hprod_eq : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
          ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
            ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
        (∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) *
          ((∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ))) := by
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
          simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [hmu_r, htot_r]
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
        congr 1
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext i; simp [Finset.mem_erase]
      have hre1 : (∏ i : Fin K, (ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
            ((y r / (∏ i : Fin K, ((r i).totient : ℝ))) *
              ∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) =
          (∏ i : Fin K, ((ArithmeticFunction.moebius (a i) : ℝ) * (totient2 (a i) : ℝ)) *
            ((if i ≠ m then (ArithmeticFunction.moebius (r i) : ℝ) * (a i : ℝ) / ((r i).totient : ℝ) else 1) /
              (if i ≠ m then ((r i).totient : ℝ) else 1))) * (y r / ((r m).totient : ℝ)) := by
        conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_div_distrib]
        rw [hphi_split]; ring
      rw [hre1, Finset.prod_congr rfl fun i _ => hfactor i, Finset.prod_mul_distrib]; ring
    exact hprod_eq
  rw [hexact]
  -- Step 2: Bound the prefactor `∏_i (a_i * totient2(a_i) / φ(a_i)^2) ∈ [99/100, 1]`
  have hpref_lo : (99 / 100 : ℝ) ≤ ∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) := by
    have hpt : ∀ i : Fin K, 1 - 2 / (D : ℝ) ≤ (a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2 := fun i =>
      (mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).1
    have hle1 : (1 - 2 / (D : ℝ)) ^ K ≤ ∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2) := by
      have hpow : (1 - 2 / (D : ℝ)) ^ K = ∏ _i : Fin K, (1 - 2 / (D : ℝ)) := by simp
      rw [hpow]
      refine prod_le_prod_nonneg (fun _ _ => ?_) (fun i _ => hpt i)
      have hD4R : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
      have : 2 / (D : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      linarith
    have h2K : (1 - 2 / (D : ℝ)) ^ K ≥ 1 - (K : ℝ) * (2 / (D : ℝ)) := by
      have h1 := prod_one_sub_ge_one_sub_sum (Finset.univ : Finset (Fin K)) (fun _ => 2 / (D : ℝ))
        (fun _ _ => by positivity) (fun _ _ => by
          have hD4R : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD4
          rw [div_le_one (by linarith)]; linarith)
      simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      exact h1
    have hKD : (K : ℝ) * (2 / (D : ℝ)) ≤ 1 / 100 := by
      have h2pow : K ≤ 2 ^ (4 * K * K) := by
        have h1 : K < 2 ^ K := Nat.lt_two_pow_self
        have h2 : K ≤ 4 * K * K := by have := Nat.le_mul_self K; nlinarith
        exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
      have hDR : (400 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 400 h2pow).trans hD
      have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
      rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
    linarith
  have hpref_hi : (∏ i : Fin K, ((a i : ℝ) * (totient2 (a i) : ℝ) / ((a i).totient : ℝ) ^ 2)) ≤ 1 :=
    prod_le_one_nonneg (fun _ _ => by positivity) (fun i _ => (mul_totient2_div_sq_bounds (ha' i).2.2.1 hD4 (ha' i).2.2.2).2)
  -- Step 3: Split the inner sum into `∀ i ≠ m, r i = a i` (`= Ymarg`) vs `∃ i ≠ m, r i ≠ a i` (`|err| ≤ (1/100) Ymarg`)
  set S_r := (TupleBox K R W).filter (fun r => ∀ i : Fin K, i ≠ m → a i ∣ r i)
  have hdiag : (∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i),
        (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))) = Ymarg R W m y a := by
    unfold Ymarg
    have hcongr : (∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i),
          (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ))) =
        ∑ r ∈ S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i), y r / ((r m).totient : ℝ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have heq := (mem_filter.mp hr).2
      have h1 : (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases him : i = m
        · simp [him]
        · rw [heq i him, Nat.div_self (ha' i).1]; simp [him]
      rw [h1, one_mul]
    rw [hcongr]
    have hbij : S_r.filter (fun r => ∀ i : Fin K, i ≠ m → r i = a i) =
        ((CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TupleBox K R W)).image (Function.update a m) := by
      ext r; simp only [S_r, mem_filter, mem_image]
      constructor
      · rintro ⟨⟨hr_tb, _⟩, heq⟩
        have hrm : r m ∈ CoordSqf R W := (Fintype.mem_piFinset.mp (mem_filter.mp hr_tb).1) m
        have hupd : Function.update a m (r m) = r := by
          funext i
          by_cases him : i = m
          · subst him; simp
          · simp [him, heq i him]
        exact ⟨r m, ⟨hrm, hupd.symm ▸ hr_tb⟩, hupd⟩
      · rintro ⟨rm, ⟨_, hupd_tb⟩, rfl⟩
        exact ⟨⟨hupd_tb, fun i him => by simp [him]⟩, fun i him => by simp [him]⟩
    have hinj : Set.InjOn (Function.update a m)
        (((CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TupleBox K R W)) : Set ℕ) := by
      intro x _ y _ heq
      have := congrFun heq m; simpa using this
    rw [hbij, Finset.sum_image hinj]
    have hpt : ∀ rm ∈ (CoordSqf R W).filter (fun rm => Function.update a m rm ∈ TupleBox K R W),
        y (Function.update a m rm) / (((Function.update a m rm) m).totient : ℝ) =
        y (Function.update a m rm) / (rm.totient : ℝ) := fun rm _ => by simp
    rw [Finset.sum_congr rfl hpt]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun rm hrm hnr => ?_
    have hnot : Function.update a m rm ∉ TupleBox K R W := fun h => hnr (mem_filter.mpr ⟨hrm, h⟩)
    rw [hy_supp _ hnot, zero_div]
  have hoff : |∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
        (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))| ≤ (1 / 100 : ℝ) * Ymarg R W m y a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    -- Embed each `r` via `(c, rm)` where `c i = if i ≠ m then r i / a i else 1` and `rm = r m`
    set CBox := Fintype.piFinset (fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
    let oneC : Fin K → ℕ := fun _ => 1
    let enc : (Fin K → ℕ) → (Fin K → ℕ) × ℕ := fun r => (fun i => if i ≠ m then r i / a i else 1, r m)
    have hmaps : (S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i)).image enc ⊆
        (CBox.erase oneC) ×ˢ CoordSqf R W := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hx
      obtain ⟨hrS, hneq⟩ := mem_filter.mp hr
      obtain ⟨hr_tb, har⟩ := mem_filter.mp hrS
      have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp hr_tb).1
      refine mem_product.mpr ⟨mem_erase.mpr ⟨?_, ?_⟩, (Fintype.mem_piFinset.mp (mem_filter.mp hr_tb).1) m⟩
      · intro heq1
        apply hneq; intro i him
        have h1 := congrFun heq1 i
        dsimp only [enc, oneC] at h1
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at h1
        have hmul := Nat.mul_div_cancel' (har i him)
        rw [h1, mul_one] at hmul; exact hmul.symm
      · rw [Fintype.mem_piFinset]; intro i
        dsimp only [enc]
        by_cases him : i = m
        · subst him; simp
        · have h1 : (if i ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [him]
          rw [h1]
          simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, mem_CoordSqf_iff]
          have hdvd_q : r i / a i ∣ r i := ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (har i him)) (ha' i).1,
            (Nat.div_le_self _ _).trans (hr' i).2.1,
            squarefree_of_dvd (hr' i).2.2.1 hdvd_q, (hr' i).2.2.2.coprime_dvd_left hdvd_q⟩
    have hinj : Set.InjOn enc ((S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i)) : Set (Fin K → ℕ)) := by
      intro r1 hr1 r2 hr2 heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have har1 := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hr1)).1).2
      have har2 := (mem_filter.mp (mem_filter.mp (Finset.mem_coe.mp hr2)).1).2
      funext i
      by_cases him : i = m
      · subst him; exact h2
      · have hi := congrFun h1 i
        dsimp only [enc] at hi
        simp only [him, ne_eq, not_false_eq_true, ↓reduceIte] at hi
        rw [← Nat.mul_div_cancel' (har1 i him), ← Nat.mul_div_cancel' (har2 i him), hi]
    have hpt : ∀ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
        |(∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
          (y r / ((r m).totient : ℝ))| ≤
        (∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2) *
          (y (Function.update a m (enc r).2) / (((enc r).2).totient : ℝ)) := by
      intro r hr
      have hrS := (mem_filter.mp hr).1
      have hr' := mem_SqfTupleBox_iff.mp (mem_filter.mp (mem_filter.mp hrS).1).1
      have har := (mem_filter.mp hrS).2
      rw [abs_mul, Finset.abs_prod, abs_div, abs_of_nonneg (hy_nn r), abs_of_nonneg (Nat.cast_nonneg _)]
      have hprod_le : (∏ i : Fin K, |if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1|) ≤
          ∏ i : Fin K, (1 : ℝ) / (((enc r).1 i).totient : ℝ) ^ 2 := by
        refine prod_le_prod_nonneg (fun _ _ => abs_nonneg _) (fun i _ => ?_)
        dsimp only [enc]
        by_cases him : i = m
        · subst him; simp
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          rw [abs_div, abs_of_nonneg (sq_nonneg (((r i / a i).totient : ℝ)))]
          have hdvd_q : r i / a i ∣ r i := ⟨a i, by rw [mul_comm, Nat.mul_div_cancel' (har i him)]⟩
          have hsq_q := squarefree_of_dvd (hr' i).2.2.1 hdvd_q
          have hmu1 : |(ArithmeticFunction.moebius (r i / a i) : ℝ)| = 1 := by
            have hsq := moebius_sq_of_squarefree hsq_q
            nlinarith only [sq_abs (ArithmeticFunction.moebius (r i / a i) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (r i / a i) : ℝ)]
          rw [hmu1]
      have hy_le : y r ≤ y (Function.update a m (r m)) := by
        have hmul : r = fun i => (Function.update a m (r m) i) * ((enc r).1 i) := by
          funext i
          dsimp only [enc]
          by_cases him : i = m
          · subst him; simp
          · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte, Function.update_of_ne]
            exact (Nat.mul_div_cancel' (har i him)).symm
        conv_lhs => rw [hmul]
        refine hy_dec (Function.update a m (r m)) (enc r).1 fun i => ?_
        dsimp only [enc]
        by_cases him : i = m
        · subst him; simp
        · simp only [him, ne_eq, not_false_eq_true, ↓reduceIte]
          exact Nat.div_pos (Nat.le_of_dvd (by have := (hr' i).1; omega) (har i him)) (ha' i).1
      exact mul_le_mul hprod_le (div_le_div_of_nonneg_right hy_le (Nat.cast_nonneg _))
        (div_nonneg (hy_nn r) (Nat.cast_nonneg _)) (Finset.prod_nonneg fun _ _ => by positivity)
    have hsum1 : (∑ r ∈ S_r.filter (fun r => ¬ ∀ i : Fin K, i ≠ m → r i = a i),
          |(∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
            (y r / ((r m).totient : ℝ))|) ≤
        (∑ c ∈ CBox.erase oneC, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) * Ymarg R W m y a := by
      refine (Finset.sum_le_sum hpt).trans ?_
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hmaps
        (f := fun x : (Fin K → ℕ) × ℕ => (∏ i : Fin K, (1 : ℝ) / ((x.1 i).totient : ℝ) ^ 2) *
          (y (Function.update a m x.2) / ((x.2).totient : ℝ)))
        (fun _ _ _ => mul_nonneg (Finset.prod_nonneg fun _ _ => by positivity) (div_nonneg (hy_nn _) (Nat.cast_nonneg _)))
      rw [Finset.sum_image hinj] at h2
      refine h2.trans_eq ?_
      unfold Ymarg
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
    -- Bound `∑_{c ∈ CBox.erase oneC} ∏_i 1/φ(c_i)^2 ≤ (exp (2/D))^K - 1 ≤ 1/100`
    have hC_sum : (∑ c ∈ CBox.erase oneC, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) ≤ 1 / 100 := by
      have hone_in : oneC ∈ CBox := by
        rw [Fintype.mem_piFinset]; intro i; dsimp only [oneC]
        by_cases him : i = m
        · simp [him]
        · have h1 : (if i ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [him]
          rw [h1, mem_CoordSqf_iff]; exact ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
      have htot_sum : (∑ c ∈ CBox.erase oneC, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) =
          (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) - 1 := by
        have hadd := Finset.add_sum_erase CBox (fun c => ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) hone_in
        have h1 : (∏ i : Fin K, (1 : ℝ) / ((oneC i).totient : ℝ) ^ 2) = 1 := by simp [oneC]
        rw [h1] at hadd
        have hpi : (∑ c ∈ CBox, ∏ i : Fin K, (1 : ℝ) / ((c i).totient : ℝ) ^ 2) =
            ∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2 := by
          dsimp only [CBox]
          rw [Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
            (f := fun (_ : Fin K) (x : ℕ) => (1 : ℝ) / (x.totient : ℝ) ^ 2)]
        linarith
      rw [htot_sum]
      have hprod_le : (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
          Real.exp ((K : ℝ) * (2 / (D : ℝ))) := by
        have h1 : (∏ i : Fin K, ∑ x ∈ (if i ≠ m then CoordSqf R W else {1}), (1 : ℝ) / (x.totient : ℝ) ^ 2) ≤
            ∏ _i : Fin K, Real.exp (2 / (D : ℝ)) := by
          refine prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun i _ => ?_)
          by_cases him : i = m
          · simp only [him, ne_eq, not_true_eq_false, ↓reduceIte, Finset.sum_singleton, Nat.totient_one,
              Nat.cast_one, one_pow, div_one]
            exact Real.one_le_exp (by positivity)
          · have h2 : (if i ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [him]
            rw [h2]; exact sum_inv_totient_sq_le D R hD4
        refine h1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
      have hKD : (K : ℝ) * (2 / (D : ℝ)) ≤ 1 / 200 := by
        have h2pow : K ≤ 2 ^ (4 * K * K) := by
          have h1 : K < 2 ^ K := Nat.lt_two_pow_self
          have h2 : K ≤ 4 * K * K := by have := Nat.le_mul_self K; nlinarith
          exact h1.le.trans (Nat.pow_le_pow_right (by norm_num) h2)
        have hDR : (400 : ℝ) * (K : ℝ) ≤ (D : ℝ) := by exact_mod_cast (Nat.mul_le_mul_left 400 h2pow).trans hD
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      have hexp200 : Real.exp (1 / 200 : ℝ) - 1 ≤ 1 / 100 := by
        have h1 := Real.add_one_le_exp (-(1 / 200 : ℝ))
        have heinv : (199 / 200 : ℝ) ≤ (Real.exp (1 / 200 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 200 : ℝ)).le
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / 200 : ℝ)).ne'] at hm
        linarith
      exact (sub_le_sub_right (hprod_le.trans (Real.exp_le_exp.mpr hKD)) 1).trans hexp200
    exact hsum1.trans (mul_le_mul_of_nonneg_right hC_sum (Ymarg_nonneg m y hy_nn a))
  have hsplit := Finset.sum_filter_add_sum_filter_not S_r (fun r => ∀ i : Fin K, i ≠ m → r i = a i)
    (fun r => (∏ i : Fin K, if i ≠ m then (ArithmeticFunction.moebius (r i / a i) : ℝ) / (((r i / a i).totient : ℝ) ^ 2) else 1) *
      (y r / ((r m).totient : ℝ)))
  rw [← hsplit, hdiag]
  rw [abs_le] at hoff
  have hY_nn := Ymarg_nonneg (R := R) (W := W) m y hy_nn a
  constructor <;> nlinarith only [hpref_lo, hpref_hi, hoff.1, hoff.2, hY_nn]

/-- Lower bound `Q2 ≥ (85 / 100) * D2_diag` via `totient2` diagonalization. -/
lemma Q2_lower_bound {K R D : ℕ} (hR : 1 ≤ R) (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (m : Fin K) (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r) :
    (85 / 100 : ℝ) * D2_diag R (primorial D) m y ≤ Q2 R (primorial D) m (lambdaOfY K R (primorial D) y) := by
  set W := primorial D
  set lam := lambdaOfY K R W y
  have hD10 : 10 ≤ D := by have : 1 ≤ 2 ^ (4 * K * K) := Nat.one_le_two_pow; omega
  have hodd_coord : ∀ a ∈ CoordSqf R W, ∀ p ∈ a.primeFactors, 3 ≤ p := by
    intro a ha p hp
    have ha' := mem_CoordSqf_iff.mp ha
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp_gt : D < p := by
      by_contra hle
      exact hpp.not_dvd_one (ha'.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp)
        ((prime_dvd_primorial_iff hpp).mpr (by omega)))
    omega
  -- Define `Tup2Box`: pairs `(g, s)` with `g m = 1`, `s p = 1` unless `p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m`,
  -- and `Squarefree ((∏ i, g i) * ∏ p, s p)`
  set GBox := Fintype.piFinset (fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
  set SBox := Fintype.piFinset (fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1})
  set Tup2 := (GBox ×ˢ SBox).filter (fun gs => Squarefree ((∏ i : Fin K, gs.1 i) * ∏ p : Fin K × Fin K, gs.2 p))
  let tup2A : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs i => gs.1 i * ∏ j : Fin K, gs.2 (i, j)
  let tup2B : (Fin K → ℕ) × (Fin K × Fin K → ℕ) → (Fin K → ℕ) := fun gs j => gs.1 j * ∏ i : Fin K, gs.2 (i, j)
  have h1_mem : 1 ∈ CoordSqf R W := mem_CoordSqf_iff.mpr ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
  -- Step 1: Expand `Q2` into sum over `gs ∈ Tup2`
  have hQ2_exp : Q2 R W m lam =
      ∑ gs ∈ Tup2,
        (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
          (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A gs i ∣ d i),
            lam d / (∏ i : Fin K, ((d i).totient : ℝ))) *
          (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B gs j ∣ e j),
            lam e / (∏ j : Fin K, ((e j).totient : ℝ))) := by
    have hstep1 : ∀ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
        ∀ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
        (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))
        else 0) =
        (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
          ∑ gs ∈ Tup2,
            if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
              (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
            else 0 := by
      intro d hd e he
      have hd_tb := (mem_filter.mp hd).1
      have hdm := (mem_filter.mp hd).2
      have he_tb := (mem_filter.mp he).1
      have hem := (mem_filter.mp he).2
      have hd_sq := (mem_filter.mp hd_tb).1
      have he_sq := (mem_filter.mp he_tb).1
      have hd' := mem_SqfTupleBox_iff.mp hd_sq
      have he' := mem_SqfTupleBox_iff.mp he_sq
      have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd_tb).2.1
      have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he_tb).2.1
      -- First show any `(g, s) ∈ GBox ×ˢ SBox` dividing `(d, e)` is automatically in `Tup2`
      have hsq_auto : ∀ gs ∈ GBox ×ˢ SBox,
          ((∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) →
          gs ∈ Tup2 := by
        intro gs hgs ⟨hg_d, hs_d⟩
        refine mem_filter.mpr ⟨hgs, ?_⟩
        have hgs_m := mem_product.mp hgs
        have hg_sq : ∀ i : Fin K, Squarefree (gs.1 i) := fun i => squarefree_of_dvd (hd' i).2.2.1 (hg_d i).1
        have hs_sq : ∀ p : Fin K × Fin K, Squarefree (gs.2 p) := fun p => squarefree_of_dvd (hd' p.1).2.2.1 (hs_d p).1
        have hs_diag : ∀ p : Fin K × Fin K, p.1 = p.2 → gs.2 p = 1 := fun p heq => by
          have hp := Fintype.mem_piFinset.mp hgs_m.2 p
          have hnot : ¬ (p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m) := fun h => h.1 heq
          simp only [hnot, ↓reduceIte, mem_singleton] at hp; exact hp
        have hg_pair : ∀ i j : Fin K, i ≠ j → Nat.Coprime (gs.1 i) (gs.1 j) := fun i j hne =>
          (hd_pair i j hne).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hg_d j).1
        have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
          by_cases h1 : p.1 = q.1
          · have h2 : p.2 ≠ q.2 := fun h2 => hne (Prod.ext h1 h2)
            exact (he_pair p.2 q.2 h2).coprime_dvd_left (hs_d p).2 |>.coprime_dvd_right (hs_d q).2
          · exact (hd_pair p.1 q.1 h1).coprime_dvd_left (hs_d p).1 |>.coprime_dvd_right (hs_d q).1
        have hgs_cop : ∀ (i : Fin K) (p : Fin K × Fin K), Nat.Coprime (gs.1 i) (gs.2 p) := fun i p => by
          by_cases h1 : p.1 = p.2
          · rw [hs_diag p h1]; exact Nat.coprime_one_right _
          · by_cases hi1 : i = p.1
            · have hi2 : i ≠ p.2 := fun h => h1 (hi1.symm.trans h)
              exact (he_pair i p.2 hi2).coprime_dvd_left (hg_d i).2 |>.coprime_dvd_right (hs_d p).2
            · exact (hd_pair i p.1 hi1).coprime_dvd_left (hg_d i).1 |>.coprime_dvd_right (hs_d p).1
        have hsq_g : Squarefree (∏ i : Fin K, gs.1 i) := squarefree_prod_of_pairwise_coprime hg_sq hg_pair
        have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := by
          have hgen : ∀ U : Finset (Fin K × Fin K), Squarefree (∏ p ∈ U, gs.2 p) := by
            intro U; induction U using Finset.induction_on with
            | empty => simp
            | insert a U ha ih =>
              rw [Finset.prod_insert ha, Nat.squarefree_mul_iff]
              exact ⟨Nat.Coprime.prod_right fun q hq => hs_pair a q (fun heq => ha (heq ▸ hq)), hs_sq a, ih⟩
          exact hgen Finset.univ
        rw [Nat.squarefree_mul_iff]
        exact ⟨Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_right fun p _ => hgs_cop i p, hsq_g, hsq_s⟩
      -- For `gs ∈ Tup2`, `tup2A gs i ∣ d i ∧ tup2B gs j ∣ e j` iff `g ∣ d, e ∧ s ∣ d, e`
      have hdiv_iff : ∀ gs ∈ Tup2, ((∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j)) ↔
          (∀ i : Fin K, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p : Fin K × Fin K, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2) := by
        intro gs hgs
        have hsq_all := (mem_filter.mp hgs).2
        constructor
        · rintro ⟨hA, hB⟩
          refine ⟨fun i => ⟨(dvd_mul_right _ _).trans (hA i), (dvd_mul_right _ _).trans (hB i)⟩,
            fun p => ⟨((Finset.dvd_prod_of_mem (fun j => gs.2 (p.1, j)) (mem_univ p.2)).trans (dvd_mul_left _ _)).trans (hA p.1),
              ((Finset.dvd_prod_of_mem (fun i => gs.2 (i, p.2)) (mem_univ p.1)).trans (dvd_mul_left _ _)).trans (hB p.2)⟩⟩
        · rintro ⟨hg, hs⟩
          -- Pairwise coprimality of factors inside `tup2A gs i` and `tup2B gs j` comes from `hsq_all`
          have hcop_gs : Nat.Coprime (∏ i : Fin K, gs.1 i) (∏ p : Fin K × Fin K, gs.2 p) :=
            (Nat.squarefree_mul_iff.mp hsq_all).1
          have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := (Nat.squarefree_mul_iff.mp hsq_all).2.2
          have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
            have hdvd : gs.2 p * gs.2 q ∣ ∏ x : Fin K × Fin K, gs.2 x := by
              have h := Finset.prod_dvd_prod_of_subset ({p, q} : Finset (Fin K × Fin K)) Finset.univ gs.2 (Finset.subset_univ _)
              rwa [Finset.prod_pair hne] at h
            exact (Nat.squarefree_mul_iff.mp (squarefree_of_dvd hsq_s hdvd)).1
          have hprod_dvd : ∀ (U : Finset (Fin K)) (f : Fin K → ℕ) (n : ℕ),
              (∀ x ∈ U, ∀ y ∈ U, x ≠ y → Nat.Coprime (f x) (f y)) → (∀ x ∈ U, f x ∣ n) → (∏ x ∈ U, f x) ∣ n := by
            intro U f n hpc hfd
            classical
            induction U using Finset.induction_on with
            | empty => simp
            | insert a U ha ih =>
              rw [Finset.prod_insert ha]
              exact (Nat.Coprime.prod_right fun y hy => hpc a (mem_insert_self a U) y (mem_insert_of_mem hy)
                (fun heq => ha (heq ▸ hy))).mul_dvd_of_dvd_of_dvd (hfd a (mem_insert_self a U))
                (ih (fun x hx y hy hne => hpc x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hne)
                  (fun x hx => hfd x (mem_insert_of_mem hx)))
          refine ⟨fun i => ?_, fun j => ?_⟩
          · dsimp only [tup2A]
            have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
              Nat.Coprime.prod_right fun j _ =>
                (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
                  (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
            refine hcop_i.mul_dvd_of_dvd_of_dvd (hg i).1 ?_
            refine hprod_dvd Finset.univ (fun j => gs.2 (i, j)) (d i) ?_ ?_
            · intro j1 _ j2 _ hne; exact hs_pair (i, j1) (i, j2) (fun h => hne (congrArg Prod.snd h))
            · intro j _; exact (hs (i, j)).1
          · dsimp only [tup2B]
            have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
              Nat.Coprime.prod_right fun i _ =>
                (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
                  (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
            refine hcop_j.mul_dvd_of_dvd_of_dvd (hg j).2 ?_
            refine hprod_dvd Finset.univ (fun i => gs.2 (i, j)) (e j) ?_ ?_
            · intro i1 _ i2 _ hne; exact hs_pair (i1, j) (i2, j) (fun h => hne (congrArg Prod.fst h))
            · intro i _; exact (hs (i, j)).2
      -- Rewrite sum over `Tup2` as sum over `GBox ×ˢ SBox`
      have hto_prod : (∑ gs ∈ Tup2,
            if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
              (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
            else 0) =
          (∑ g ∈ GBox, ∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then (totient2 (g i) : ℝ) else 0) *
          (∑ s ∈ SBox, ∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) := by
        have hsub_eq : (∑ gs ∈ Tup2,
              if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
            ∑ gs ∈ GBox ×ˢ SBox,
              (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) *
              (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
          have hpt_in : ∀ gs ∈ Tup2,
              (if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
              (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) *
              (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) := by
            intro gs hgs
            split_ifs with hc
            · obtain ⟨hg, hs⟩ := (hdiv_iff gs hgs).mp hc
              congr 1
              · exact Finset.prod_congr rfl fun i _ => by simp [hg i]
              · exact Finset.prod_congr rfl fun p _ => by simp [hs p]
            · have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
                fun h => hc ((hdiv_iff gs hgs).mpr h)
              by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
              · have hns : ¬ ∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 := fun hs => hnc ⟨hg, hs⟩
                obtain ⟨p0, hp0⟩ := not_forall.mp hns
                have h0 : (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
                rw [h0, mul_zero]
              · obtain ⟨i0, hi0⟩ := not_forall.mp hg
                have h0 : (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) = 0 :=
                  Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte])
                rw [h0, zero_mul]
          rw [Finset.sum_congr rfl hpt_in]
          refine Finset.sum_subset (Finset.filter_subset _ _) fun gs hgs hnot => ?_
          have hnc : ¬ ((∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i) ∧ (∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2)) :=
            fun h => hnot (hsq_auto gs hgs h)
          by_cases hg : ∀ i, gs.1 i ∣ d i ∧ gs.1 i ∣ e i
          · have hns : ¬ ∀ p, gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 := fun hs => hnc ⟨hg, hs⟩
            obtain ⟨p0, hp0⟩ := not_forall.mp hns
            have h0 : (∏ p : Fin K × Fin K, if gs.2 p ∣ d p.1 ∧ gs.2 p ∣ e p.2 then (ArithmeticFunction.moebius (gs.2 p) : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (mem_univ p0) (by simp only [hp0, ↓reduceIte])
            rw [h0, mul_zero]
          · obtain ⟨i0, hi0⟩ := not_forall.mp hg
            have h0 : (∏ i : Fin K, if gs.1 i ∣ d i ∧ gs.1 i ∣ e i then (totient2 (gs.1 i) : ℝ) else 0) = 0 :=
              Finset.prod_eq_zero (mem_univ i0) (by simp only [hi0, ↓reduceIte])
            rw [h0, zero_mul]
        rw [hsub_eq, Finset.sum_product]
        simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul]
      rw [hto_prod]
      have hG : (∑ g ∈ GBox, ∏ i : Fin K, if g i ∣ d i ∧ g i ∣ e i then (totient2 (g i) : ℝ) else 0) =
          ∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ) := by
        rw [← Finset.prod_univ_sum (t := fun i : Fin K => if i ≠ m then CoordSqf R W else {1})
          (f := fun (i : Fin K) (x : ℕ) => if x ∣ d i ∧ x ∣ e i then (totient2 x : ℝ) else 0)]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases him : i = m
        · subst him; simp [hdm, hem, totient2_one]
        · have h1 : (if i ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [him]
          rw [h1, ← Finset.sum_filter]
          have hfeq : (CoordSqf R W).filter (fun x => x ∣ d i ∧ x ∣ e i) = (Nat.gcd (d i) (e i)).divisors := by
            ext x; simp only [mem_filter, mem_CoordSqf_iff, Nat.mem_divisors, Nat.dvd_gcd_iff]
            constructor
            · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, (Nat.gcd_pos_of_pos_left (e i) (hd' i).1).ne'⟩
            · rintro ⟨⟨h1, h2⟩, _⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (hd' i).1, (Nat.le_of_dvd (hd' i).1 h1).trans (hd' i).2.1,
                squarefree_of_dvd (hd' i).2.2.1 h1, (hd' i).2.2.2.coprime_dvd_left h1⟩, h1, h2⟩
          rw [hfeq]
          have hgsq : Squarefree (Nat.gcd (d i) (e i)) := squarefree_of_dvd (hd' i).2.2.1 (Nat.gcd_dvd_left _ _)
          have hodd_g : ∀ p ∈ (Nat.gcd (d i) (e i)).primeFactors, 3 ≤ p := fun p hp =>
            hodd_coord (d i) ((Fintype.mem_piFinset.mp hd_sq) i) p
              (Nat.primeFactors_mono (Nat.gcd_dvd_left _ _) (hd' i).2.2.1.ne_zero hp)
          exact_mod_cast sum_divisors_totient2 hgsq hodd_g
      have hS : (∑ s ∈ SBox, ∏ p : Fin K × Fin K, if s p ∣ d p.1 ∧ s p ∣ e p.2 then (ArithmeticFunction.moebius (s p) : ℝ) else 0) =
          if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then 1 else 0 := by
        rw [← Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1})
          (f := fun (p : Fin K × Fin K) (x : ℕ) => if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0)]
        have hpt : ∀ p : Fin K × Fin K,
            (∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
              if x ∣ d p.1 ∧ x ∣ e p.2 then (ArithmeticFunction.moebius x : ℝ) else 0) =
            if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1 := by
          intro p
          by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
          · have h1 : (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [hc]
            have h2 : (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then (if Nat.Coprime (d p.1) (e p.2) then (1 : ℝ) else 0) else 1) =
                if Nat.Coprime (d p.1) (e p.2) then 1 else 0 := by simp [hc]
            rw [h1, h2, ← Finset.sum_filter]
            exact sum_moebius_common_divisors_CoordSqf ((Fintype.mem_piFinset.mp hd_sq) p.1) ((Fintype.mem_piFinset.mp he_sq) p.2)
          · simp [hc]
        rw [Finset.prod_congr rfl fun p _ => hpt p]
        split_ifs with hcop
        · refine Finset.prod_eq_one fun p _ => ?_
          by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
          · simp [hc, hcop p.1 p.2 hc.1]
          · simp [hc]
        · push Not at hcop
          obtain ⟨u, v, hne, hnc⟩ := hcop
          have hum : u ≠ m := fun h => hnc (by subst h; rw [hdm]; exact Nat.coprime_one_left _)
          have hvm : v ≠ m := fun h => hnc (by subst h; rw [hem]; exact Nat.coprime_one_right _)
          refine Finset.prod_eq_zero (mem_univ (u, v)) ?_
          have hc : (u, v).1 ≠ (u, v).2 ∧ (u, v).1 ≠ m ∧ (u, v).2 ≠ m := ⟨hne, hum, hvm⟩
          have hnc' : ¬ Nat.Coprime (d u) (e v) := hnc
          simp [hc, hnc']
      rw [hG, hS]
      split_ifs with hcop
      · rw [mul_one]
        have hlcm_tot : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) *
            (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ)) =
            (∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          exact_mod_cast totient_lcm_mul_gcd (hd' i).2.2.1 (he' i).2.2.1
        have hd0 : (∏ i : Fin K, ((d i).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (hd' i).1).ne'
        have he0 : (∏ i : Fin K, ((e i).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (Nat.totient_pos.mpr (he' i).1).ne'
        have hl0 : (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
          exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero))).ne'
        field_simp [hd0, he0, hl0]
        have hre : lam d * lam e * ((∏ i : Fin K, ((d i).totient : ℝ)) * (∏ i : Fin K, ((e i).totient : ℝ))) =
            lam d * lam e * ((∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) * (∏ i : Fin K, ((Nat.gcd (d i) (e i)).totient : ℝ))) := by
          rw [hlcm_tot]
        linarith only [hre]
      · simp
    unfold Q2
    rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hstep1 d hd e he]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm : (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
            ∑ gs ∈ Tup2, (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
              if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0) =
        ∑ gs ∈ Tup2, ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
            (lam d / (∏ i : Fin K, ((d i).totient : ℝ))) * (lam e / (∏ j : Fin K, ((e j).totient : ℝ))) *
              if (∀ i : Fin K, tup2A gs i ∣ d i) ∧ (∀ j : Fin K, tup2B gs j ∣ e j) then
                (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ))
              else 0 := by
      calc
        _ = ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1), ∑ gs ∈ Tup2, ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm]
    refine Finset.sum_congr rfl fun gs _ => ?_
    have hflt_d : (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A gs i ∣ d i) =
        ((TupleBox K R W).filter (fun d => d m = 1)).filter (fun d => ∀ i : Fin K, tup2A gs i ∣ d i) := by
      ext d; simp [and_assoc]
    have hflt_e : (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B gs j ∣ e j) =
        ((TupleBox K R W).filter (fun e => e m = 1)).filter (fun e => ∀ j : Fin K, tup2B gs j ∣ e j) := by
      ext e; simp [and_assoc]
    rw [hflt_d, hflt_e,
        Finset.sum_filter (s := (TupleBox K R W).filter (fun d => d m = 1)),
        Finset.sum_filter (s := (TupleBox K R W).filter (fun e => e m = 1))]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases heB : ∀ j : Fin K, tup2B gs j ∣ e j
    · simp only [heB, implies_true, ↓reduceIte, and_true, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> ring
    · simp only [heB, ↓reduceIte, and_false, mul_zero, Finset.sum_const_zero]
  rw [hQ2_exp]
  -- Step 2: Express every nonzero `gs ∈ Tup2` term using `zMarg (tup2A gs)` and `zMarg (tup2B gs)`
  have hterm_z : ∀ gs ∈ Tup2,
      (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) *
        (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A gs i ∣ d i),
          lam d / (∏ i : Fin K, ((d i).totient : ℝ))) *
        (∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B gs j ∣ e j),
          lam e / (∏ j : Fin K, ((e j).totient : ℝ))) =
      if tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W then
        ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
          ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
          (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))
      else 0 := by
    intro gs hgs
    have hgs_m := mem_product.mp (mem_filter.mp hgs).1
    have hsq_all := (mem_filter.mp hgs).2
    have hcop_gs : Nat.Coprime (∏ i : Fin K, gs.1 i) (∏ p : Fin K × Fin K, gs.2 p) :=
      (Nat.squarefree_mul_iff.mp hsq_all).1
    have hsq_g : Squarefree (∏ i : Fin K, gs.1 i) := (Nat.squarefree_mul_iff.mp hsq_all).2.1
    have hsq_s : Squarefree (∏ p : Fin K × Fin K, gs.2 p) := (Nat.squarefree_mul_iff.mp hsq_all).2.2
    have hs_pair : ∀ p q : Fin K × Fin K, p ≠ q → Nat.Coprime (gs.2 p) (gs.2 q) := fun p q hne => by
      have hdvd : gs.2 p * gs.2 q ∣ ∏ x : Fin K × Fin K, gs.2 x := by
        have h := Finset.prod_dvd_prod_of_subset ({p, q} : Finset (Fin K × Fin K)) Finset.univ gs.2 (Finset.subset_univ _)
        rwa [Finset.prod_pair hne] at h
      exact (Nat.squarefree_mul_iff.mp (squarefree_of_dvd hsq_s hdvd)).1
    have hg_coord : ∀ i : Fin K, gs.1 i ∈ CoordSqf R W := fun i => by
      have hi := Fintype.mem_piFinset.mp hgs_m.1 i
      split_ifs at hi with h
      · exact hi
      · rw [mem_singleton.mp hi]; exact h1_mem
    have hs_coord : ∀ p : Fin K × Fin K, gs.2 p ∈ CoordSqf R W := fun p => by
      have hp := Fintype.mem_piFinset.mp hgs_m.2 p
      split_ifs at hp with h
      · exact hp
      · rw [mem_singleton.mp hp]; exact h1_mem
    have hprod_tot2_row : ∀ i : Fin K, totient2 (tup2A gs i) = totient2 (gs.1 i) * ∏ j : Fin K, totient2 (gs.2 (i, j)) := fun i => by
      dsimp only [tup2A]
      have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
        Nat.Coprime.prod_right fun j _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
            (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
      have hne1 : gs.1 i ≠ 0 := (mem_CoordSqf_iff.mp (hg_coord i)).2.2.1.ne_zero
      have hne2 : (∏ j : Fin K, gs.2 (i, j)) ≠ 0 := (Finset.prod_pos fun j _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne'
      rw [totient2_mul_coprime hcop_i hne1 hne2]
      congr 1
      have hgen : ∀ U : Finset (Fin K), totient2 (∏ j ∈ U, gs.2 (i, j)) = ∏ j ∈ U, totient2 (gs.2 (i, j)) := by
        intro U; induction U using Finset.induction_on with
        | empty => simp [totient2_one]
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
              totient2_mul_coprime (Nat.Coprime.prod_right fun j hj => hs_pair (i, a) (i, j) (fun h => ha (by have h' : a = j := congrArg Prod.snd h; rw [h']; exact hj)))
                (mem_CoordSqf_iff.mp (hs_coord (i, a))).2.2.1.ne_zero
                (Finset.prod_pos fun j _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne', ih]
      exact hgen Finset.univ
    have hprod_tot2_col : ∀ j : Fin K, totient2 (tup2B gs j) = totient2 (gs.1 j) * ∏ i : Fin K, totient2 (gs.2 (i, j)) := fun j => by
      dsimp only [tup2B]
      have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
        Nat.Coprime.prod_right fun i _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
            (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
      have hne1 : gs.1 j ≠ 0 := (mem_CoordSqf_iff.mp (hg_coord j)).2.2.1.ne_zero
      have hne2 : (∏ i : Fin K, gs.2 (i, j)) ≠ 0 := (Finset.prod_pos fun i _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne'
      rw [totient2_mul_coprime hcop_j hne1 hne2]
      congr 1
      have hgen : ∀ U : Finset (Fin K), totient2 (∏ i ∈ U, gs.2 (i, j)) = ∏ i ∈ U, totient2 (gs.2 (i, j)) := by
        intro U; induction U using Finset.induction_on with
        | empty => simp [totient2_one]
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha,
              totient2_mul_coprime (Nat.Coprime.prod_right fun i hi => hs_pair (a, j) (i, j) (fun h => ha (by have h' : a = i := congrArg Prod.fst h; rw [h']; exact hi)))
                (mem_CoordSqf_iff.mp (hs_coord (a, j))).2.2.1.ne_zero
                (Finset.prod_pos fun i _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1).ne', ih]
      exact hgen Finset.univ
    have hprod_mu_row : ∀ i : Fin K, (ArithmeticFunction.moebius (tup2A gs i) : ℝ) =
        (ArithmeticFunction.moebius (gs.1 i) : ℝ) * ∏ j : Fin K, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := fun i => by
      dsimp only [tup2A]
      have hcop_i : Nat.Coprime (gs.1 i) (∏ j : Fin K, gs.2 (i, j)) :=
        Nat.Coprime.prod_right fun j _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ i))).coprime_dvd_right
            (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
      have h1 : (ArithmeticFunction.moebius (gs.1 i * ∏ j : Fin K, gs.2 (i, j)) : ℝ) =
          (ArithmeticFunction.moebius (gs.1 i) : ℝ) * (ArithmeticFunction.moebius (∏ j : Fin K, gs.2 (i, j)) : ℝ) := by
        exact_mod_cast moebius_mul_coprime hcop_i
      rw [h1]; congr 1
      have hgen : ∀ U : Finset (Fin K), (ArithmeticFunction.moebius (∏ j ∈ U, gs.2 (i, j)) : ℝ) =
          ∏ j ∈ U, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := by
        intro U; induction U using Finset.induction_on with
        | empty => simp
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
          exact_mod_cast moebius_mul_coprime (Nat.Coprime.prod_right fun j hj => hs_pair (i, a) (i, j) (fun h => ha (by have h' : a = j := congrArg Prod.snd h; rw [h']; exact hj)))
      exact hgen Finset.univ
    have hprod_mu_col : ∀ j : Fin K, (ArithmeticFunction.moebius (tup2B gs j) : ℝ) =
        (ArithmeticFunction.moebius (gs.1 j) : ℝ) * ∏ i : Fin K, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := fun j => by
      dsimp only [tup2B]
      have hcop_j : Nat.Coprime (gs.1 j) (∏ i : Fin K, gs.2 (i, j)) :=
        Nat.Coprime.prod_right fun i _ =>
          (hcop_gs.coprime_dvd_left (Finset.dvd_prod_of_mem gs.1 (mem_univ j))).coprime_dvd_right
            (Finset.dvd_prod_of_mem gs.2 (mem_univ (i, j)))
      have h1 : (ArithmeticFunction.moebius (gs.1 j * ∏ i : Fin K, gs.2 (i, j)) : ℝ) =
          (ArithmeticFunction.moebius (gs.1 j) : ℝ) * (ArithmeticFunction.moebius (∏ i : Fin K, gs.2 (i, j)) : ℝ) := by
        exact_mod_cast moebius_mul_coprime hcop_j
      rw [h1]; congr 1
      have hgen : ∀ U : Finset (Fin K), (ArithmeticFunction.moebius (∏ i ∈ U, gs.2 (i, j)) : ℝ) =
          ∏ i ∈ U, (ArithmeticFunction.moebius (gs.2 (i, j)) : ℝ) := by
        intro U; induction U using Finset.induction_on with
        | empty => simp
        | insert a U ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
          exact_mod_cast moebius_mul_coprime (Nat.Coprime.prod_right fun i hi => hs_pair (a, j) (i, j) (fun h => ha (by have h' : a = i := congrArg Prod.fst h; rw [h']; exact hi)))
      exact hgen Finset.univ
    split_ifs with hAB
    · unfold zMarg
      have hprod_s_eq : ∀ f : (Fin K × Fin K) → ℝ, (∏ i : Fin K, ∏ j : Fin K, f (i, j)) = ∏ p : Fin K × Fin K, f p := fun f => by
        rw [← Finset.prod_product', Finset.univ_product_univ]
      have hprod_s_eq2 : ∀ f : (Fin K × Fin K) → ℝ, (∏ j : Fin K, ∏ i : Fin K, f (i, j)) = ∏ p : Fin K × Fin K, f p := fun f => by
        rw [Finset.prod_comm, ← Finset.prod_product', Finset.univ_product_univ]
      have hA_tot : (∏ i : Fin K, (totient2 (tup2A gs i) : ℝ)) =
          (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * ∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) := by
        have h1 : ∀ i : Fin K, (totient2 (tup2A gs i) : ℝ) =
            (totient2 (gs.1 i) : ℝ) * ∏ j : Fin K, (totient2 (gs.2 (i, j)) : ℝ) := fun i => by
          rw [hprod_tot2_row i]; push_cast; rfl
        rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib,
            hprod_s_eq (fun p => (totient2 (gs.2 p) : ℝ))]
      have hB_tot : (∏ j : Fin K, (totient2 (tup2B gs j) : ℝ)) =
          (∏ j : Fin K, (totient2 (gs.1 j) : ℝ)) * ∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) := by
        have h1 : ∀ j : Fin K, (totient2 (tup2B gs j) : ℝ) =
            (totient2 (gs.1 j) : ℝ) * ∏ i : Fin K, (totient2 (gs.2 (i, j)) : ℝ) := fun j => by
          rw [hprod_tot2_col j]; push_cast; rfl
        rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib,
            hprod_s_eq2 (fun p => (totient2 (gs.2 p) : ℝ))]
      have hA_mu : (∏ i : Fin K, (ArithmeticFunction.moebius (tup2A gs i) : ℝ)) =
          (∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)) * ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ) := by
        rw [Finset.prod_congr rfl fun i _ => hprod_mu_row i, Finset.prod_mul_distrib,
            hprod_s_eq (fun p => (ArithmeticFunction.moebius (gs.2 p) : ℝ))]
      have hB_mu : (∏ j : Fin K, (ArithmeticFunction.moebius (tup2B gs j) : ℝ)) =
          (∏ j : Fin K, (ArithmeticFunction.moebius (gs.1 j) : ℝ)) * ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ) := by
        rw [Finset.prod_congr rfl fun j _ => hprod_mu_col j, Finset.prod_mul_distrib,
            hprod_s_eq2 (fun p => (ArithmeticFunction.moebius (gs.2 p) : ℝ))]
      have hmu_g_sq : (∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ => moebius_sq_of_squarefree (mem_CoordSqf_iff.mp (hg_coord i)).2.2.1
      have hmu_s_sq : (∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) ^ 2 = 1 := by
        rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun p _ => moebius_sq_of_squarefree (mem_CoordSqf_iff.mp (hs_coord p)).2.2.1
      have htot_g_ne : (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (totient2_pos (hodd_coord _ (hg_coord i))).ne'
      have htot_s_ne : (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun p _ => by exact_mod_cast (totient2_pos (hodd_coord _ (hs_coord p))).ne'
      have hsq_tot_s : (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2) = (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ)) ^ 2 := by
        rw [Finset.prod_pow]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA_tot, hB_tot, hA_mu, hB_mu, hsq_tot_s]
      field_simp [htot_g_ne, htot_s_ne]
      set Sd := ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A gs i ∣ d i),
          lam d / (∏ i : Fin K, ((d i).totient : ℝ))
      set Se := ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B gs j ∣ e j),
          lam e / (∏ j : Fin K, ((e j).totient : ℝ))
      set Ms := ∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)
      set Mg := ∏ i : Fin K, (ArithmeticFunction.moebius (gs.1 i) : ℝ)
      calc
        Ms * Sd * Se = Ms * 1 * 1 * Sd * Se := by ring
        _ = Ms * Ms ^ 2 * Mg ^ 2 * Sd * Se := by rw [hmu_s_sq, hmu_g_sq]
        _ = Ms ^ 3 * Mg ^ 2 * Sd * Se := by ring
    · -- Either `tup2A gs ∉ TupleBox` or `tup2B gs ∉ TupleBox`, so one inner filter is empty!
      have hemp_A : tup2A gs ∉ TupleBox K R W →
          (TupleBox K R W).filter (fun d => d m = 1 ∧ ∀ i : Fin K, tup2A gs i ∣ d i) = ∅ := by
        intro hnot
        rw [Finset.filter_eq_empty_iff]; intro d hd ⟨_, hdiv⟩
        apply hnot
        have hd_tb := mem_filter.mp hd
        have hd' := mem_SqfTupleBox_iff.mp hd_tb.1
        have hsqA : tup2A gs ∈ SqfTupleBox K R W := by
          rw [mem_SqfTupleBox_iff]; intro i
          exact ⟨Nat.pos_of_dvd_of_pos (hdiv i) (hd' i).1,
            (Nat.le_of_dvd (hd' i).1 (hdiv i)).trans (hd' i).2.1,
            squarefree_of_dvd (hd' i).2.2.1 (hdiv i), (hd' i).2.2.2.coprime_dvd_left (hdiv i)⟩
        have hprod_dvd : (∏ i : Fin K, tup2A gs i) ∣ ∏ i : Fin K, d i :=
          Finset.prod_dvd_prod_of_dvd (tup2A gs) d fun i _ => hdiv i
        have hd_pos : 0 < ∏ i : Fin K, d i := Finset.prod_pos fun i _ => (hd' i).1
        exact mem_filter.mpr ⟨hsqA, squarefree_of_dvd hd_tb.2.1 hprod_dvd, (Nat.le_of_dvd hd_pos hprod_dvd).trans hd_tb.2.2⟩
      have hemp_B : tup2B gs ∉ TupleBox K R W →
          (TupleBox K R W).filter (fun e => e m = 1 ∧ ∀ j : Fin K, tup2B gs j ∣ e j) = ∅ := by
        intro hnot
        rw [Finset.filter_eq_empty_iff]; intro e he ⟨_, hdiv⟩
        apply hnot
        have he_tb := mem_filter.mp he
        have he' := mem_SqfTupleBox_iff.mp he_tb.1
        have hsqB : tup2B gs ∈ SqfTupleBox K R W := by
          rw [mem_SqfTupleBox_iff]; intro j
          exact ⟨Nat.pos_of_dvd_of_pos (hdiv j) (he' j).1,
            (Nat.le_of_dvd (he' j).1 (hdiv j)).trans (he' j).2.1,
            squarefree_of_dvd (he' j).2.2.1 (hdiv j), (he' j).2.2.2.coprime_dvd_left (hdiv j)⟩
        have hprod_dvd : (∏ j : Fin K, tup2B gs j) ∣ ∏ j : Fin K, e j :=
          Finset.prod_dvd_prod_of_dvd (tup2B gs) e fun j _ => hdiv j
        have he_pos : 0 < ∏ j : Fin K, e j := Finset.prod_pos fun j _ => (he' j).1
        exact mem_filter.mpr ⟨hsqB, squarefree_of_dvd he_tb.2.1 hprod_dvd, (Nat.le_of_dvd he_pos hprod_dvd).trans he_tb.2.2⟩
      by_cases hA : tup2A gs ∈ TupleBox K R W
      · have hB : tup2B gs ∉ TupleBox K R W := fun hb => hAB ⟨hA, hb⟩
        rw [hemp_B hB, Finset.sum_empty, mul_zero]
      · rw [hemp_A hA, Finset.sum_empty, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hterm_z]
  -- Step 3: Split `Tup2` into `s = 1` (diagonal) vs `s ≠ 1` (off-diagonal)
  let oneS : Fin K × Fin K → ℕ := fun _ => 1
  set D2_t2 : ℝ := ∑ g ∈ (TupleBox K R W).filter (fun g => g m = 1),
      (Ymarg R W m y g) ^ 2 / (∏ i : Fin K, (totient2 (g i) : ℝ))
  have hD2_ge : D2_diag R W m y ≤ D2_t2 := by
    unfold D2_diag
    refine Finset.sum_le_sum fun g hg => ?_
    have hg_sq := (mem_filter.mp (mem_filter.mp hg).1).1
    have hg' := mem_SqfTupleBox_iff.mp hg_sq
    refine div_le_div_of_nonneg_left (sq_nonneg _) (Finset.prod_pos fun i _ => by exact_mod_cast totient2_pos (hodd_coord _ ((Fintype.mem_piFinset.mp hg_sq) i))) ?_
    refine prod_le_prod_nonneg (fun _ _ => Nat.cast_nonneg _) (fun i _ => ?_)
    exact_mod_cast totient2_le_totient (hg' i).2.2.1
  have hdiag_lo : (98 / 100 : ℝ) ^ 2 * D2_t2 ≤
      ∑ gs ∈ Tup2.filter (fun gs => gs.2 = oneS),
        if tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W then
          ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
            ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
            (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))
        else 0 := by
    have hbij : (Tup2.filter (fun gs => gs.2 = oneS)).filter (fun gs => tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W) =
        ((TupleBox K R W).filter (fun g => g m = 1)).image (fun g => (g, oneS)) := by
      ext ⟨g, s⟩; simp only [Tup2, mem_filter, mem_image, mem_product, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨⟨hgG, hsS⟩, _⟩, rfl⟩, hA, _⟩
        have hAeq : tup2A (g, oneS) = g := by funext i; dsimp only [tup2A, oneS]; simp
        have hgm : g m = 1 := by have hm := Fintype.mem_piFinset.mp hgG m; simp at hm; exact hm
        exact ⟨g, ⟨hAeq ▸ hA, hgm⟩, rfl, rfl⟩
      · rintro ⟨g, ⟨hg_tb, hgm⟩, rfl, rfl⟩
        have hg_sq := (mem_filter.mp hg_tb).1
        have hAeq : tup2A (g, oneS) = g := by funext i; dsimp only [tup2A, oneS]; simp
        have hBeq : tup2B (g, oneS) = g := by funext j; dsimp only [tup2B, oneS]; simp
        have hgG : g ∈ GBox := by
          rw [Fintype.mem_piFinset]; intro i
          by_cases him : i = m
          · subst him; simp [hgm]
          · have h1 : (if i ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [him]
            rw [h1]; exact (Fintype.mem_piFinset.mp hg_sq) i
        have hsS : oneS ∈ SBox := by
          rw [Fintype.mem_piFinset]; intro p; dsimp only [oneS]
          split_ifs
          · exact h1_mem
          · exact mem_singleton_self 1
        refine ⟨⟨⟨⟨hgG, hsS⟩, ?_⟩, rfl⟩, hAeq.symm ▸ hg_tb, hBeq.symm ▸ hg_tb⟩
        simpa [oneS] using (mem_filter.mp hg_tb).2.1
    rw [← Finset.sum_filter, hbij, Finset.sum_image (fun x _ y _ h => congrArg Prod.fst h), Finset.mul_sum]
    refine Finset.sum_le_sum fun g hg => ?_
    have hAeq : tup2A (g, oneS) = g := by funext i; dsimp only [tup2A, oneS]; simp
    have hBeq : tup2B (g, oneS) = g := by funext j; dsimp only [tup2B, oneS]; simp
    rw [hAeq, hBeq]
    simp only [oneS, ArithmeticFunction.moebius_apply_one, Int.cast_one, Finset.prod_const_one,
      totient2_one, Nat.cast_one, one_pow, mul_one]
    have hz := (zMarg_bounds hR hD m y hy_supp hy_nn hy_dec (mem_filter.mp hg).1 (mem_filter.mp hg).2).1
    have hY_nn := Ymarg_nonneg (R := R) (W := W) m y hy_nn g
    have hsq_z : ((98 / 100 : ℝ) * Ymarg R W m y g) ^ 2 ≤ zMarg R W m y g * zMarg R W m y g := by
      rw [sq]; exact mul_le_mul hz hz (by positivity) (by linarith)
    have hdiv := div_le_div_of_nonneg_right hsq_z
      (Finset.prod_nonneg (s := Finset.univ) (f := fun i : Fin K => (totient2 (g i) : ℝ)) fun _ _ => Nat.cast_nonneg _)
    have hre1 : (98 / 100 : ℝ) ^ 2 * (Ymarg R W m y g ^ 2 / ∏ i : Fin K, (totient2 (g i) : ℝ)) =
        ((98 / 100 : ℝ) * Ymarg R W m y g) ^ 2 / ∏ i : Fin K, (totient2 (g i) : ℝ) := by ring
    have hre2 : 1 / (∏ i : Fin K, (totient2 (g i) : ℝ)) * (zMarg R W m y g * zMarg R W m y g) =
        (zMarg R W m y g * zMarg R W m y g) / ∏ i : Fin K, (totient2 (g i) : ℝ) := by ring
    linarith only [hdiv, hre1, hre2]
  have hoff_hi : |∑ gs ∈ Tup2.filter (fun gs => ¬ gs.2 = oneS),
        if tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W then
          ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
            ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
            (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))
        else 0| ≤ (101 / 100 : ℝ) ^ 2 * (1 / 100 : ℝ) * D2_t2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsub_prod : (Tup2.filter (fun gs => ¬ gs.2 = oneS)).filter (fun gs => tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W) ⊆
        ((TupleBox K R W).filter (fun g => g m = 1)) ×ˢ (SBox.erase oneS) := by
      intro gs hgs
      obtain ⟨hgs1, hA, _⟩ := mem_filter.mp hgs
      obtain ⟨hgsT, hneS⟩ := mem_filter.mp hgs1
      obtain ⟨hgsP, _⟩ := mem_filter.mp hgsT
      obtain ⟨hgG, hsS⟩ := mem_product.mp hgsP
      have hgm : gs.1 m = 1 := by have hm := Fintype.mem_piFinset.mp hgG m; simp at hm; exact hm
      have hg_tb : gs.1 ∈ TupleBox K R W := by
        have hA_tb := mem_filter.mp hA
        have hA' := mem_SqfTupleBox_iff.mp hA_tb.1
        have hdiv : ∀ i : Fin K, gs.1 i ∣ tup2A gs i := fun i => dvd_mul_right _ _
        have hg_sq : gs.1 ∈ SqfTupleBox K R W := by
          rw [mem_SqfTupleBox_iff]; intro i
          exact ⟨Nat.pos_of_dvd_of_pos (hdiv i) (hA' i).1, (Nat.le_of_dvd (hA' i).1 (hdiv i)).trans (hA' i).2.1,
            squarefree_of_dvd (hA' i).2.2.1 (hdiv i), (hA' i).2.2.2.coprime_dvd_left (hdiv i)⟩
        have hprod_dvd : (∏ i : Fin K, gs.1 i) ∣ ∏ i : Fin K, tup2A gs i :=
          Finset.prod_dvd_prod_of_dvd gs.1 (tup2A gs) fun i _ => hdiv i
        have hA_pos : 0 < ∏ i : Fin K, tup2A gs i := Finset.prod_pos fun i _ => (hA' i).1
        exact mem_filter.mpr ⟨hg_sq, squarefree_of_dvd hA_tb.2.1 hprod_dvd, (Nat.le_of_dvd hA_pos hprod_dvd).trans hA_tb.2.2⟩
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hg_tb, hgm⟩, mem_erase.mpr ⟨hneS, hsS⟩⟩
    have hpt : ∀ gs ∈ (Tup2.filter (fun gs => ¬ gs.2 = oneS)).filter (fun gs => tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W),
        |((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
          ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
          (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))| ≤
        (101 / 100 : ℝ) ^ 2 * ((Ymarg R W m y gs.1) ^ 2 / (∏ i : Fin K, (totient2 (gs.1 i) : ℝ))) *
          (∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (gs.2 p) : ℝ) ^ 2) := by
      intro gs hgs
      obtain ⟨hgs1, hA, hB⟩ := mem_filter.mp hgs
      obtain ⟨hgsT, _⟩ := mem_filter.mp hgs1
      obtain ⟨hgG, hsS⟩ := mem_product.mp (mem_filter.mp hgsT).1
      have hgm : gs.1 m = 1 := by have hm := Fintype.mem_piFinset.mp hgG m; simp at hm; exact hm
      have hsm1 : ∀ j : Fin K, gs.2 (m, j) = 1 := fun j => by
        have hp := Fintype.mem_piFinset.mp hsS (m, j); simp at hp; exact hp
      have hsm2 : ∀ i : Fin K, gs.2 (i, m) = 1 := fun i => by
        have hp := Fintype.mem_piFinset.mp hsS (i, m); simp at hp; exact hp
      have hAm : tup2A gs m = 1 := by dsimp only [tup2A]; simp [hgm, hsm1]
      have hBm : tup2B gs m = 1 := by dsimp only [tup2B]; simp [hgm, hsm2]
      have hzA := zMarg_bounds hR hD m y hy_supp hy_nn hy_dec hA hAm
      have hzB := zMarg_bounds hR hD m y hy_supp hy_nn hy_dec hB hBm
      have hs_coord : ∀ p : Fin K × Fin K, gs.2 p ∈ CoordSqf R W := fun p => by
        have hp := Fintype.mem_piFinset.mp hsS p
        split_ifs at hp with h
        · exact hp
        · rw [mem_singleton.mp hp]; exact h1_mem
      have hYA_le : Ymarg R W m y (tup2A gs) ≤ Ymarg R W m y gs.1 := by
        exact Ymarg_mul_le m y hy_dec gs.1 (fun i => ∏ j : Fin K, gs.2 (i, j))
          (fun i => Nat.succ_le_of_lt (Finset.prod_pos fun j _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1)) (by simp [hsm1])
      have hYB_le : Ymarg R W m y (tup2B gs) ≤ Ymarg R W m y gs.1 := by
        exact Ymarg_mul_le m y hy_dec gs.1 (fun j => ∏ i : Fin K, gs.2 (i, j))
          (fun j => Nat.succ_le_of_lt (Finset.prod_pos fun i _ => (mem_CoordSqf_iff.mp (hs_coord (i, j))).1)) (by simp [hsm2])
      have hzA_nn : 0 ≤ zMarg R W m y (tup2A gs) := (mul_nonneg (by norm_num) (Ymarg_nonneg m y hy_nn _)).trans hzA.1
      have hzB_nn : 0 ≤ zMarg R W m y (tup2B gs) := (mul_nonneg (by norm_num) (Ymarg_nonneg m y hy_nn _)).trans hzB.1
      have hmu_abs : |∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)| = 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_eq_one fun p _ => ?_
        have hsq := moebius_sq_of_squarefree (mem_CoordSqf_iff.mp (hs_coord p)).2.2.1
        nlinarith only [sq_abs (ArithmeticFunction.moebius (gs.2 p) : ℝ), hsq, abs_nonneg (ArithmeticFunction.moebius (gs.2 p) : ℝ)]
      have hden_nn : 0 ≤ (∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2) :=
        mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
      rw [abs_mul, abs_div, hmu_abs, abs_of_nonneg hden_nn, abs_of_nonneg (mul_nonneg hzA_nn hzB_nn)]
      have hzprod : zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs) ≤ ((101 / 100 : ℝ) * Ymarg R W m y gs.1) ^ 2 := by
        rw [sq]
        exact mul_le_mul (hzA.2.trans (mul_le_mul_of_nonneg_left hYA_le (by norm_num)))
          (hzB.2.trans (mul_le_mul_of_nonneg_left hYB_le (by norm_num))) hzB_nn (by have := Ymarg_nonneg (R := R) (W := W) m y hy_nn gs.1; positivity)
      have hhm := mul_le_mul_of_nonneg_left hzprod (div_nonneg zero_le_one hden_nn)
      have hre : 1 / ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2)) *
            ((101 / 100 : ℝ) * Ymarg R W m y gs.1) ^ 2 =
          (101 / 100 : ℝ) ^ 2 * ((Ymarg R W m y gs.1) ^ 2 / (∏ i : Fin K, (totient2 (gs.1 i) : ℝ))) *
            (∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (gs.2 p) : ℝ) ^ 2) := by
        simp only [one_div, Finset.prod_inv_distrib]; ring
      exact hhm.trans_eq hre
    have hflt_abs : (∑ gs ∈ Tup2.filter (fun gs => ¬ gs.2 = oneS),
          |if tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W then
            ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
              ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
              (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))
          else 0|) =
        ∑ gs ∈ (Tup2.filter (fun gs => ¬ gs.2 = oneS)).filter (fun gs => tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W),
          |((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
            ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
            (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))| := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun gs _ => ?_
      split_ifs <;> simp only [abs_zero]
    rw [hflt_abs]
    have hsum1 := (Finset.sum_le_sum hpt).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_prod fun _ _ _ =>
        mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)))
          (Finset.prod_nonneg fun _ _ => by positivity))
    rw [Finset.sum_product] at hsum1
    have hfact : (∑ g ∈ (TupleBox K R W).filter (fun g => g m = 1), ∑ s ∈ SBox.erase oneS,
          (101 / 100 : ℝ) ^ 2 * ((Ymarg R W m y g) ^ 2 / (∏ i : Fin K, (totient2 (g i) : ℝ))) *
            (∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2)) =
        (101 / 100 : ℝ) ^ 2 * (∑ s ∈ SBox.erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2) * D2_t2 := by
      have h1 : ∀ g ∈ (TupleBox K R W).filter (fun g => g m = 1),
          (∑ s ∈ SBox.erase oneS,
            (101 / 100 : ℝ) ^ 2 * ((Ymarg R W m y g) ^ 2 / (∏ i : Fin K, (totient2 (g i) : ℝ))) *
              (∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2)) =
          ((101 / 100 : ℝ) ^ 2 * (∑ s ∈ SBox.erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2)) *
            ((Ymarg R W m y g) ^ 2 / (∏ i : Fin K, (totient2 (g i) : ℝ))) := fun g _ => by
        rw [← Finset.mul_sum]; ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
    rw [hfact] at hsum1
    -- Bound `∑_{s ∈ SBox.erase oneS} ∏_p 1/totient2(s p)^2 ≤ (1 + 8/D)^(K*K) - 1 ≤ 1/100`
    have hS_tail : (∑ s ∈ SBox.erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2) ≤ 1 / 100 := by
      have hone_in : oneS ∈ SBox := by
        rw [Fintype.mem_piFinset]; intro p; dsimp only [oneS]
        split_ifs
        · exact h1_mem
        · exact mem_singleton_self 1
      have hrew : (∑ s ∈ SBox.erase oneS, ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2) =
          (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
            (1 : ℝ) / (totient2 x : ℝ) ^ 2) - 1 := by
        have hadd := Finset.add_sum_erase SBox (fun s => ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2) hone_in
        have h1 : (∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (oneS p) : ℝ) ^ 2) = 1 := by simp [oneS, totient2_one]
        rw [h1] at hadd
        have hpi : (∑ s ∈ SBox, ∏ p : Fin K × Fin K, (1 : ℝ) / (totient2 (s p) : ℝ) ^ 2) =
            ∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
              (1 : ℝ) / (totient2 x : ℝ) ^ 2 := by
          dsimp only [SBox]
          rw [Finset.prod_univ_sum (t := fun p : Fin K × Fin K => if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1})
            (f := fun (_ : Fin K × Fin K) (x : ℕ) => (1 : ℝ) / (totient2 x : ℝ) ^ 2)]
        linarith
      rw [hrew]
      have hcoord_le : (∑ x ∈ CoordSqf R W, (1 : ℝ) / (totient2 x : ℝ) ^ 2) ≤ Real.exp (8 / (D : ℝ)) := by
        have hsplit_c : CoordSqf R W = insert 1 ((Finset.Icc 2 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)) := by
          ext x; simp only [mem_CoordSqf_iff, mem_insert, mem_filter, mem_Icc]
          constructor
          · rintro ⟨h1, h2, hsq, hcop⟩
            rcases eq_or_lt_of_le h1 with rfl | hgt
            · left; rfl
            · right; exact ⟨⟨by omega, h2⟩, hsq, hcop⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hsq, hcop⟩)
            · exact ⟨le_rfl, hR, squarefree_one, Nat.coprime_one_left W⟩
            · exact ⟨by omega, h2, hsq, hcop⟩
        rw [hsplit_c, Finset.sum_insert (by simp only [mem_filter, mem_Icc]; omega)]
        simp only [totient2_one, Nat.cast_one, one_pow, div_one]
        have ht := sum_inv_totient2_sq_gt1_le (R := R) hD10
        linarith [Real.add_one_le_exp (8 / (D : ℝ))]
      have hprod_le : (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
            (1 : ℝ) / (totient2 x : ℝ) ^ 2) ≤ Real.exp (((K * K : ℕ) : ℝ) * (8 / (D : ℝ))) := by
        have h1 : (∏ p : Fin K × Fin K, ∑ x ∈ (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}),
              (1 : ℝ) / (totient2 x : ℝ) ^ 2) ≤ ∏ _p : Fin K × Fin K, Real.exp (8 / (D : ℝ)) := by
          refine prod_le_prod_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (fun p _ => ?_)
          by_cases hc : p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m
          · have h2 : (if p.1 ≠ p.2 ∧ p.1 ≠ m ∧ p.2 ≠ m then CoordSqf R W else {1}) = CoordSqf R W := by simp [hc]
            rw [h2]; exact hcoord_le
          · simp only [hc, ↓reduceIte, Finset.sum_singleton, totient2_one, Nat.cast_one, one_pow, div_one]
            exact Real.one_le_exp (by positivity)
        refine h1.trans_eq ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ← Real.exp_nat_mul]
      have hK2D : ((K * K : ℕ) : ℝ) * (8 / (D : ℝ)) ≤ 1 / 200 := by
        have h2pow : 4 * (K * K) ≤ 2 ^ (4 * K * K) := by
          have : 4 * (K * K) = 4 * K * K := by ring
          rw [this]; exact (Nat.lt_two_pow_self).le
        have hDR : (1600 : ℝ) * ((K * K : ℕ) : ℝ) ≤ (D : ℝ) := by
          have h1 : 1600 * (K * K) = 400 * (4 * (K * K)) := by ring
          exact_mod_cast (h1 ▸ Nat.mul_le_mul_left 400 h2pow).trans hD
        have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        rw [mul_div_assoc', div_le_div_iff₀ hD_pos (by norm_num)]; linarith
      have hexp200 : Real.exp (1 / 200 : ℝ) - 1 ≤ 1 / 100 := by
        have h1 := Real.add_one_le_exp (-(1 / 200 : ℝ))
        have heinv : (199 / 200 : ℝ) ≤ (Real.exp (1 / 200 : ℝ))⁻¹ := by rw [← Real.exp_neg]; linarith
        have hm := mul_le_mul_of_nonneg_left heinv (Real.exp_pos (1 / 200 : ℝ)).le
        rw [mul_inv_cancel₀ (Real.exp_pos (1 / 200 : ℝ)).ne'] at hm
        linarith
      exact (sub_le_sub_right (hprod_le.trans (Real.exp_le_exp.mpr hK2D)) 1).trans hexp200
    have hD2_nn : 0 ≤ D2_t2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
    exact hsum1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS_tail (by positivity)) hD2_nn)
  have hsplit := Finset.sum_filter_add_sum_filter_not Tup2 (fun gs => gs.2 = oneS)
    (fun gs => if tup2A gs ∈ TupleBox K R W ∧ tup2B gs ∈ TupleBox K R W then
      ((∏ p : Fin K × Fin K, (ArithmeticFunction.moebius (gs.2 p) : ℝ)) /
        ((∏ i : Fin K, (totient2 (gs.1 i) : ℝ)) * (∏ p : Fin K × Fin K, (totient2 (gs.2 p) : ℝ) ^ 2))) *
        (zMarg R W m y (tup2A gs) * zMarg R W m y (tup2B gs))
    else 0)
  rw [← hsplit]
  rw [abs_le] at hoff_hi
  have hD2_nn : 0 ≤ D2_t2 := Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  nlinarith only [hdiag_lo, hoff_hi.1, hD2_ge, hD2_nn]

/-- GRH approximation for the `Λ(n + h m)`-weighted square sum in `S2^(m)`. -/
private lemma S2_grh_approx {K R D X v0 : ℕ} {h : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hX3 : 3 ≤ X) (hhX : ∀ i : Fin K, h i ≤ X)
    (m : Fin K) (hv0_cop : Nat.Coprime (v0 + h m) (primorial D))
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (lam : (Fin K → ℕ) → ℝ)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ d ∈ TupleBox K R (primorial D), |lam d| ≤ B) :
    |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % primorial D = v0 % primorial D),
        ArithmeticFunction.vonMangoldt (n + h m) *
          (∑ d ∈ (TupleBox K R (primorial D)).filter (fun d => d m = 1),
            if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2) -
      ((X : ℝ) / ((primorial D).totient : ℝ)) * Q2 R (primorial D) m lam| ≤
      ((TupleBox K R (primorial D)).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (primorial D : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
  set W := primorial D
  have hW_pos : 1 ≤ W := primorial_pos D
  let wm : ℕ → ℝ := fun n =>
    (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2
  have hexp : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
        ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          lam d * lam e *
            ∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
              ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m) := by
    have hpt : ∀ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n =
        ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
            if ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i then
              lam d * lam e * ArithmeticFunction.vonMangoldt (n + h m)
            else 0 := fun n _ => by
      dsimp only [wm]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hiff : ((∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i :=
        ⟨fun ⟨h1, h2⟩ i => Nat.lcm_dvd (h1 i) (h2 i),
         fun h => ⟨fun i => (Nat.dvd_lcm_left _ _).trans (h i), fun i => (Nat.dvd_lcm_right _ _).trans (h i)⟩⟩
      by_cases hd : ∀ i, d i ∣ n + h i
      · by_cases he : ∀ i, e i ∣ n + h i
        · have hl := hiff.mp ⟨hd, he⟩; simp [hd, he, hl]; ring
        · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun h => he (hiff.mpr h).2
          simp [hd, he, hnl]
      · have hnl : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun h => hd (hiff.mpr h).1
        simp [hd, hnl]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
    ext n; simp only [mem_filter]; tauto
  change |(∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n) -
      ((X : ℝ) / (W.totient : ℝ)) * Q2 R W m lam| ≤ _
  rw [hexp]; unfold Q2
  have hQ2_mul : ((X : ℝ) / (W.totient : ℝ)) *
        (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
          ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
            if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) =
      ∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
        ∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          ((X : ℝ) / (W.totient : ℝ)) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
            lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hQ2_mul, ← Finset.sum_sub_distrib]; simp_rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
      ∀ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
      |lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m)) -
        (X : ℝ) / (W.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
          lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0)| ≤
      B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) := by
    intro d hd e he
    have hd_tb := (mem_filter.mp hd).1
    have hdm := (mem_filter.mp hd).2
    have he_tb := (mem_filter.mp he).1
    have hem := (mem_filter.mp he).2
    have hd' := mem_SqfTupleBox_iff.mp (mem_filter.mp hd_tb).1
    have he' := mem_SqfTupleBox_iff.mp (mem_filter.mp he_tb).1
    have hlam_bd : |lam d * lam e| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul (hB d hd_tb) (hB e he_tb) (abs_nonneg _) hB_nn
    split_ifs with hcop
    · have hd_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp hd_tb).2.1
      have he_pair := pairwise_coprime_of_squarefree_prod (mem_filter.mp he_tb).2.1
      have hL_pos : ∀ i : Fin K, 1 ≤ Nat.lcm (d i) (e i) := fun i =>
        Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hd' i).2.2.1.ne_zero (he' i).2.2.1.ne_zero)
      have hL_copW : ∀ i : Fin K, Nat.Coprime (Nat.lcm (d i) (e i)) W := fun i =>
        ((hd' i).2.2.2.mul_left (he' i).2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      have hL_pair : ∀ u v : Fin K, u ≠ v → Nat.Coprime (Nat.lcm (d u) (e u)) (Nat.lcm (d v) (e v)) := fun u v hne =>
        (((hd_pair u v hne).mul_right (hcop u v hne)).mul_left
          ((hcop v u hne.symm).symm.mul_right (he_pair u v hne))).coprime_dvd_left
          (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
          |>.coprime_dvd_right (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      obtain ⟨a, ha_lt, ha⟩ := crt_shifted_system hW_pos v0 h (fun i => Nat.lcm (d i) (e i)) hL_pos hL_copW hL_pair
      set Q := W * ∏ i : Fin K, Nat.lcm (d i) (e i)
      have hQ_pos : 1 ≤ Q := Nat.mul_pos hW_pos (Finset.prod_pos fun i _ => hL_pos i)
      have ha_props := (ha a).mpr (Nat.mod_eq_of_lt ha_lt)
      have hLm : Nat.lcm (d m) (e m) = 1 := by rw [hdm, hem]; simp
      have ha_cop : Nat.Coprime (a + h m) Q :=
        coprime_shift_of_crt hinj hbd m hLm hv0_cop hL_copW ha_props.1 ha_props.2
      have hfeq : (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧ ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) =
          (Finset.Icc X (2 * X)).filter (fun n => n % Q = a) := by
        ext n; simp only [mem_filter, ha n]
      rw [hfeq]
      have hgrh_Q := sum_vonMangoldt_Icc_mod_approx hC_grh hgrh hQ_pos ha_lt ha_cop hX3 (hhX m)
      have hQ_tot : (Q.totient : ℝ) = (W.totient : ℝ) * ∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ) := by
        have hcop_W : Nat.Coprime W (∏ i : Fin K, Nat.lcm (d i) (e i)) :=
          Nat.Coprime.prod_right fun i _ => (hL_copW i).symm
        have htot_prod : ∀ U : Finset (Fin K), (∏ i ∈ U, Nat.lcm (d i) (e i)).totient =
            ∏ i ∈ U, (Nat.lcm (d i) (e i)).totient := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | insert i U hi ih =>
            rw [Finset.prod_insert hi, Finset.prod_insert hi,
                Nat.totient_mul (Nat.Coprime.prod_right fun j hj => hL_pair i j (fun h => hi (h ▸ hj))), ih]
        dsimp only [Q]
        rw [Nat.totient_mul hcop_W, htot_prod Finset.univ]; push_cast; rfl
      have hQ_le : Q ≤ W * R ^ 2 := by
        dsimp only [Q]
        refine Nat.mul_le_mul_left W ?_
        have h1 : (∏ i : Fin K, Nat.lcm (d i) (e i)) ≤ ∏ i : Fin K, (d i * e i) :=
          Finset.prod_le_prod fun i _ => Nat.le_of_dvd (Nat.mul_pos (hd' i).1 (he' i).1)
            (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
        rw [Finset.prod_mul_distrib] at h1
        rw [sq]
        exact h1.trans (Nat.mul_le_mul (mem_filter.mp hd_tb).2.2 (mem_filter.mp he_tb).2.2)
      have hlog_Q : Real.log (6 * (Q : ℝ) * (X : ℝ)) ≤ Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have hQR : (Q : ℝ) ≤ (W : ℝ) * (R : ℝ) ^ 2 := by exact_mod_cast hQ_le
        have hX_nn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        nlinarith
      have hlog_Q_nn : 0 ≤ Real.log (6 * (Q : ℝ) * (X : ℝ)) := by
        have h1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
        have h2 : (3 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX3
        exact Real.log_nonneg (by nlinarith)
      have herr_le : 1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (Q : ℝ) * (X : ℝ))) ^ 2 ≤
          1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 := by
        have hsq := pow_le_pow_left₀ hlog_Q_nn hlog_Q 2
        have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C_grh * Real.sqrt (3 * (X : ℝ)))
        linarith
      have hre : lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h m)) -
          (X : ℝ) / (W.totient : ℝ) * (lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ))) =
          (lam d * lam e) * ((∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % Q = a), ArithmeticFunction.vonMangoldt (n + h m)) -
            (X : ℝ) / (Q.totient : ℝ)) := by
        rw [hQ_tot]; ring
      rw [hre, abs_mul]
      exact mul_le_mul hlam_bd (hgrh_Q.trans herr_le) (abs_nonneg _) (sq_nonneg B)
    · rw [mul_zero, sub_zero]
      have hemp : (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
          ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro n _ ⟨_, hnd⟩
        apply hcop; intro u v hne
        exact coprime_of_dvd_shifted hinj hbd hne ((Nat.dvd_lcm_left _ _).trans (hnd u))
          ((Nat.dvd_lcm_right _ _).trans (hnd v)) (hd' u).2.2.2
      rw [hemp, Finset.sum_empty, mul_zero, abs_zero]
      positivity
  have hsum1 : (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1),
        |∑ e ∈ (TupleBox K R W).filter (fun e => e m = 1),
          (lam d * lam e * (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W ∧
              ∀ i : Fin K, Nat.lcm (d i) (e i) ∣ n + h i), ArithmeticFunction.vonMangoldt (n + h m)) -
            (X : ℝ) / (W.totient : ℝ) * (if ∀ u v : Fin K, u ≠ v → Nat.Coprime (d u) (e v) then
              lam d * lam e / (∏ i : Fin K, ((Nat.lcm (d i) (e i)).totient : ℝ)) else 0))|) ≤
      (((TupleBox K R W).filter (fun d => d m = 1)).card : ℝ) ^ 2 *
        (B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2)) := by
    have hstep := Finset.sum_le_sum fun d hd => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun e he => hterm d hd e he)
    refine hstep.trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul]; ring
  refine hsum1.trans ?_
  have hcle : (((TupleBox K R W).filter (fun d => d m = 1)).card : ℝ) ≤ ((TupleBox K R W).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hcsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcle 2
  have hm := mul_le_mul_of_nonneg_right hcsq
    (by positivity : 0 ≤ B ^ 2 * (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2))
  linarith only [hm]

/-- Complete `S2^(m)` lower bound under `GrhProgHyp`. -/
lemma S2_lower_bound {K R D X v0 : ℕ} {h : Fin K → ℕ}
    (hinj : Function.Injective h) (hbd : ∀ i : Fin K, h i ≤ D)
    (hR : 1 ≤ R) (hRX : R < X) (hX3 : 3 ≤ X) (hhX : ∀ i : Fin K, h i ≤ X)
    (hD : 400 * 2 ^ (4 * K * K) ≤ D)
    (m : Fin K) (hv0_cop : Nat.Coprime (v0 + h m) (primorial D))
    {C_grh : ℝ} (hC_grh : 0 < C_grh)
    (hgrh : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C_grh * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (y : (Fin K → ℕ) → ℝ)
    (hy_supp : ∀ r, r ∉ TupleBox K R (primorial D) → y r = 0)
    (hy_nn : ∀ r, 0 ≤ y r)
    (hy_dec : ∀ r c : Fin K → ℕ, (∀ i, 1 ≤ c i) → y (fun i => r i * c i) ≤ y r)
    {B : ℝ} (hB_nn : 0 ≤ B) (hB : ∀ d ∈ TupleBox K R (primorial D), |lambdaOfY K R (primorial D) y d| ≤ B) :
    (85 / 100 : ℝ) * ((X : ℝ) / ((primorial D).totient : ℝ)) * D2_diag R (primorial D) m y -
      ((TupleBox K R (primorial D)).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (primorial D : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % primorial D = v0 % primorial D)).filter
            (fun n => (n + h m).Prime),
          (∑ d ∈ SqfTupleBox K R (primorial D),
            if ∀ i : Fin K, d i ∣ n + h i then lambdaOfY K R (primorial D) y d else 0) ^ 2 := by
  set W := primorial D
  set lam := lambdaOfY K R W y
  let wm : ℕ → ℝ := fun n =>
    (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2
  have hwm_nn : ∀ n, 0 ≤ wm n := fun _ => sq_nonneg _
  have hwm_bd : ∀ n, wm n ≤ ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 := fun n => by
    dsimp only [wm]
    have h1 : |∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0| ≤
        ((TupleBox K R W).card : ℝ) * B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ (TupleBox K R W).filter (fun d => d m = 1), B := by
          refine Finset.sum_le_sum fun d hd => ?_
          split_ifs
          · exact hB d (mem_filter.mp hd).1
          · simp [hB_nn]
        _ = (((TupleBox K R W).filter (fun d => d m = 1)).card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((TupleBox K R W).card : ℝ) * B :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) hB_nn
    have hsq : (∑ d ∈ (TupleBox K R W).filter (fun d => d m = 1), if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2 ≤
        (((TupleBox K R W).card : ℝ) * B) ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn)])
    rw [mul_pow] at hsq
    exact hsq
  have hprime_eq : ∀ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h m).Prime),
      (∑ d ∈ SqfTupleBox K R W, if ∀ i : Fin K, d i ∣ n + h i then lam d else 0) ^ 2 = wm n := by
    intro n hn
    have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
    have hnp : (n + h m).Prime := (mem_filter.mp hn).2
    dsimp only [wm]
    congr 1
    symm
    refine Finset.sum_subset (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).1) fun d hd hnd => ?_
    by_cases htb : d ∈ TupleBox K R W
    · have hdm_ne : d m ≠ 1 := fun h1 => hnd (mem_filter.mpr ⟨htb, h1⟩)
      have hdm_le : d m ≤ R := (mem_SqfTupleBox_iff.mp hd m).2.1
      have hnot_dvd : ¬ (d m ∣ n + h m) := fun hdvd => by
        rcases (Nat.dvd_prime hnp).mp hdvd with h1 | h2
        · exact hdm_ne h1
        · omega
      have hnot_all : ¬ ∀ i : Fin K, d i ∣ n + h i := fun hall => hnot_dvd (hall m)
      simp [hnot_all]
    · have h0 : lam d = 0 := lambdaOfY_eq_zero_of_not_TupleBox y hy_supp htb
      simp [h0]
  have hlog_ge : (∑ n ∈ (Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W),
        ArithmeticFunction.vonMangoldt (n + h m) * wm n) -
      ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) ≤
      Real.log (3 * (X : ℝ)) *
        ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h m).Prime), wm n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W))
      (fun n => (n + h m).Prime) (fun n => ArithmeticFunction.vonMangoldt (n + h m) * wm n)
    rw [← hsplit]
    have hprime_le : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h m).Prime),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
        Real.log (3 * (X : ℝ)) *
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => (n + h m).Prime), wm n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hnI := mem_Icc.mp (mem_filter.mp (mem_filter.mp hn).1).1
      have h1 := ArithmeticFunction.vonMangoldt_le_log (n := n + h m)
      have h2 : Real.log ((n + h m : ℕ) : ℝ) ≤ Real.log (3 * (X : ℝ)) :=
        Real.log_le_log (by exact_mod_cast (show 0 < n + h m by omega)) (by exact_mod_cast (show n + h m ≤ 3 * X by have := hhX m; omega))
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (hwm_nn n)
    have hnonprime_le : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => ¬ (n + h m).Prime),
          ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
        ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 * (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by
      have h1 : (∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => ¬ (n + h m).Prime),
            ArithmeticFunction.vonMangoldt (n + h m) * wm n) ≤
          ∑ n ∈ ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => ¬ (n + h m).Prime),
            ArithmeticFunction.vonMangoldt (n + h m) * (((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2) :=
        Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (hwm_bd n) ArithmeticFunction.vonMangoldt_nonneg
      rw [← Finset.sum_mul] at h1
      have hsub : ((Finset.Icc X (2 * X)).filter (fun n => n % W = v0 % W)).filter (fun n => ¬ (n + h m).Prime) ⊆
          (Finset.Icc X (2 * X)).filter (fun n => ¬ (n + h m).Prime) := fun n hn =>
        mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n => ArithmeticFunction.vonMangoldt (n + h m)) fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have h3 := sum_vonMangoldt_nonprime_le hX3 (hhX m)
      have h4 := h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity))
      linarith only [h4]
    linarith only [hprime_le, hnonprime_le]
  have hgrh_approx := S2_grh_approx hinj hbd hX3 hhX m hv0_cop hC_grh hgrh lam hB_nn hB
  have hQ2 := Q2_lower_bound hR hD m y hy_supp hy_nn hy_dec
  have hmul_Q2 := mul_le_mul_of_nonneg_left hQ2 (by positivity : 0 ≤ (X : ℝ) / (W.totient : ℝ))
  rw [Finset.sum_congr rfl hprime_eq]
  rw [abs_le] at hgrh_approx
  have hre1 : (X : ℝ) / (W.totient : ℝ) * ((85 / 100 : ℝ) * D2_diag R W m y) =
      (85 / 100 : ℝ) * ((X : ℝ) / (W.totient : ℝ)) * D2_diag R W m y := by ring
  have hre2 : ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2 +
          4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) =
      ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (1 + 2 * C_grh * Real.sqrt (3 * (X : ℝ)) * (Real.log (6 * (W : ℝ) * (R : ℝ) ^ 2 * (X : ℝ))) ^ 2) +
      ((TupleBox K R W).card : ℝ) ^ 2 * B ^ 2 *
        (4 * Real.sqrt (3 * (X : ℝ)) * (Real.log (3 * (X : ℝ))) ^ 2) := by ring
  linarith only [hlog_ge, hgrh_approx.1, hmul_Q2, hre1, hre2]

end TZPS
