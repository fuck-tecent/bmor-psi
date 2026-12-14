import Mathlib

open Finset Filter

private theorem spmCount (J p : ℕ) :
    (J : ℝ) * (1 / (p : ℝ)) - 1 ≤
        (∑ u ∈ Icc 1 J, if p ∣ u then (1 : ℝ) else 0) ∧
    (∑ u ∈ Icc 1 J, if p ∣ u then (1 : ℝ) else 0) ≤ (J : ℝ) * (1 / (p : ℝ)) := by
  have he : Icc 1 J = Ioc 0 J := by
    ext u
    simp only [mem_Icc, mem_Ioc, Nat.lt_iff_add_one_le, zero_add]
  rw [he, sum_boole, Nat.Ioc_filter_dvd_card_eq_div, ← Nat.floor_div_eq_div (K := ℝ),
    ← mul_div_assoc, mul_one]
  exact ⟨by linarith only [Nat.lt_floor_add_one ((J : ℝ) / p)], Nat.floor_le (by positivity)⟩

private theorem spmPair (J p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    (∑ u ∈ Icc 1 J, (if p ∣ u then (1 : ℝ) else 0) * (if q ∣ u then 1 else 0)) ≤
      (J : ℝ) * (1 / (p : ℝ)) * (1 / (q : ℝ)) +
        (if p = q then (J : ℝ) * (1 / (p : ℝ)) else 0) := by
  by_cases h : p = q
  · subst q
    rw [if_pos rfl]
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_ (spmCount J p).2)
    refine sum_le_sum fun u _ => ?_
    by_cases hd : p ∣ u <;> simp [hd]
  · rw [if_neg h, add_zero]
    calc
      _ ≤ ∑ u ∈ Icc 1 J, if p * q ∣ u then (1 : ℝ) else 0 := by
        refine sum_le_sum fun u _ => ?_
        by_cases hpu : p ∣ u
        · by_cases hqu : q ∣ u
          · simp [hpu, hqu, Nat.Prime.dvd_mul_of_dvd_ne h hp hq hpu hqu]
          · simp only [if_neg hqu, mul_zero]
            split <;> norm_num
        · simp only [if_neg hpu, zero_mul]
          split <;> norm_num
      _ ≤ (J : ℝ) * (1 / ((p * q : ℕ) : ℝ)) := (spmCount J (p * q)).2
      _ = _ := by simp only [Nat.cast_mul, one_div, mul_inv, mul_assoc]

private theorem spmSecond (J : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (w : ℕ → ℝ) (hw : ∀ u, w u = ∑ p ∈ P, if p ∣ u then (1 : ℝ) else 0) :
    (∑ u ∈ Icc 1 J, w u ^ 2) ≤
      (J : ℝ) * ((∑ p ∈ P, 1 / (p : ℝ)) ^ 2 + ∑ p ∈ P, 1 / (p : ℝ)) := by
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ u ∈ Icc 1 J,
        (if p ∣ u then (1 : ℝ) else 0) * (if q ∣ u then 1 else 0) := by
      simp_rw [hw, sq, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      simp_rw [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ p ∈ P, ((J : ℝ) * (1 / (p : ℝ)) * (∑ q ∈ P, 1 / (q : ℝ)) +
        (J : ℝ) * (1 / (p : ℝ))) := by
      refine sum_le_sum fun p hp => ?_
      refine (sum_le_sum (s := P) fun q hq => spmPair J p q (hP p hp) (hP q hq)).trans ?_
      rw [sum_add_distrib, ← mul_sum]
      simp [sum_ite_eq, hp]
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum]
      ring

private theorem spmFinite (J : ℕ) (P : Finset ℕ) (hJ : 0 < J) (hc : P.card ≤ J)
    (hP : ∀ p ∈ P, Nat.Prime p) (w : ℕ → ℝ)
    (hw : ∀ u, w u = ∑ p ∈ P, if p ∣ u then (1 : ℝ) else 0)
    (μ : ℝ) (hμ : μ = (∑ u ∈ Icc 1 J, w u) / (J : ℝ)) :
    |μ - (∑ p ∈ P, 1 / (p : ℝ))| ≤ 1 ∧
    (∑ u ∈ Icc 1 J, (w u - μ) ^ 2) / (J : ℝ) ≤ 3 * ∑ p ∈ P, 1 / (p : ℝ) := by
  let H := ∑ p ∈ P, 1 / (p : ℝ)
  have hJ' : 0 < (J : ℝ) := by exact_mod_cast hJ
  have ht : (∑ u ∈ Icc 1 J, w u) = μ * J := by
    rw [hμ, div_mul_cancel₀ _ hJ'.ne']
  have ht' : (∑ p ∈ P, ∑ u ∈ Icc 1 J, if p ∣ u then (1 : ℝ) else 0) = μ * J := by
    rw [sum_comm]
    simpa only [hw] using ht
  have hlo : H - 1 ≤ μ := by
    have hh := sum_le_sum (s := P) fun p _ => (spmCount J p).1
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, ht'] at hh
    apply le_of_mul_le_mul_right _ hJ'
    dsimp only [H]
    linarith only [hh, (show (P.card : ℝ) ≤ J by exact_mod_cast hc)]
  have hhi : μ ≤ H := by
    have hh := sum_le_sum (s := P) fun p _ => (spmCount J p).2
    rw [ht', ← mul_sum] at hh
    apply le_of_mul_le_mul_right _ hJ'
    dsimp only [H]
    linarith only [hh]
  change |μ - H| ≤ 1 ∧ _ ≤ 3 * H
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  have hH : 0 ≤ H := sum_nonneg fun p _ => by positivity
  have hsq : H ^ 2 + H - μ ^ 2 ≤ 3 * H := by
    linarith only [sq_nonneg (H - μ), mul_le_mul_of_nonneg_left hlo hH]
  have hv : (∑ u ∈ Icc 1 J, (w u - μ) ^ 2) =
      (∑ u ∈ Icc 1 J, w u ^ 2) - (J : ℝ) * μ ^ 2 := by
    simp_rw [sub_sq]
    rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, ht, sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  rw [hv, div_le_iff₀ hJ']
  have hs : (∑ u ∈ Icc 1 J, w u ^ 2) ≤ (J : ℝ) * (H ^ 2 + H) :=
    spmSecond J P hP w hw
  linarith only [hs, mul_le_mul_of_nonneg_left hsq hJ'.le]

theorem Conjectures.Goldbach.GranvilleSmallPrimeDivisorMoments : (by
  classical
  exact (∃ M C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ (Finset.Icc 2 ⌊x⌋₊).filter Nat.Prime, 1 / (p : ℝ)) -
      Real.log (Real.log x) - M| ≤ C / Real.log x) →
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ N : ℝ in Filter.atTop,
        let J := ⌊B * N⌋₊
        let w := fun u : ℕ => (((Nat.primesLE ⌊N ^ (1 / 4 : ℝ)⌋₊).filter
          (fun p => p ∣ u)).card : ℝ)
        let μ := (∑ u ∈ Finset.Icc 1 J, w u) / (J : ℝ)
        0 < J ∧ |μ - Real.log (Real.log N)| ≤ C ∧
        (∑ u ∈ Finset.Icc 1 J, (w u - μ) ^ 2) / (J : ℝ) ≤ C * Real.log (Real.log N)) := by
  classical
  rintro ⟨M, A, hA, hM⟩ B hB
  let D := A + |Real.log (1 / 4 : ℝ) + M|
  have hD : 0 ≤ D := add_nonneg hA (abs_nonneg _)
  refine ⟨3 * (D + 1), by positivity, ?_⟩
  have ht := tendsto_rpow_atTop (show 0 < (1 / 4 : ℝ) by norm_num)
  have hu := tendsto_rpow_atTop (show 0 < (3 / 4 : ℝ) by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), ht.eventually (eventually_ge_atTop 2),
    hu.eventually (eventually_ge_atTop (1 / B)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
      with N hN hx huN hl hll
  let x := N ^ (1 / 4 : ℝ)
  let P := Nat.primesLE ⌊x⌋₊
  let J := ⌊B * N⌋₊
  let w := fun u : ℕ => ((P.filter (fun p => p ∣ u)).card : ℝ)
  let μ := (∑ u ∈ Icc 1 J, w u) / (J : ℝ)
  let H := ∑ p ∈ P, 1 / (p : ℝ)
  let L := Real.log (Real.log N)
  change 2 ≤ x at hx
  change 1 / B ≤ N ^ (3 / 4 : ℝ) at huN
  change 1 ≤ Real.log x at hl
  change 1 ≤ L at hll
  change 0 < J ∧ |μ - L| ≤ 3 * (D + 1) ∧
    (∑ u ∈ Icc 1 J, (w u - μ) ^ 2) / (J : ℝ) ≤ 3 * (D + 1) * L
  have hN' : 0 < N := by linarith only [hN]
  have hxB : x ≤ B * N := by
    have hb := (div_le_iff₀ hB).mp huN
    calc
      x ≤ x * (N ^ (3 / 4 : ℝ) * B) := le_mul_of_one_le_right (by linarith only [hx]) hb
      _ = B * N := by
        dsimp only [x]
        rw [← mul_assoc, ← Real.rpow_add hN', show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num,
          Real.rpow_one, mul_comm]
  have hJ : 0 < J := by
    change 1 ≤ ⌊B * N⌋₊
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact le_trans (by linarith only [hx]) hxB
  have hc : P.card ≤ J := by
    have hbound : P.card ≤ ⌊x⌋₊ := by
      dsimp only [P]
      rw [Nat.primesLE_eq_filter_Icc_one]
      exact (card_filter_le _ _).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact hbound.trans (Nat.floor_mono hxB)
  obtain ⟨hm, hv⟩ := spmFinite J P hJ hc (fun _ hp => Nat.prime_of_mem_primesLE hp)
    w (fun u => by simp only [w, sum_boole]) μ rfl
  change |μ - H| ≤ 1 at hm
  have he : Real.log (Real.log x) = Real.log (1 / 4 : ℝ) + L := by
    dsimp only [x, L]
    rw [Real.log_rpow hN', Real.log_mul (by norm_num : (1 / 4 : ℝ) ≠ 0) (Real.log_pos hN).ne']
  have hd := (hM x hx).trans (div_le_self hA hl)
  rw [← Nat.primesLE_eq_filter_Icc_two, he] at hd
  change |H - (Real.log (1 / 4 : ℝ) + L) - M| ≤ A at hd
  have hHL : |H - L| ≤ D := by
    calc
      _ = |(H - (Real.log (1 / 4 : ℝ) + L) - M) + (Real.log (1 / 4 : ℝ) + M)| := by
        congr 1
        ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hd le_rfl)
  refine ⟨hJ, ?_, hv.trans ?_⟩
  · rw [← sub_add_sub_cancel μ H L]
    exact (abs_add_le _ _).trans ((add_le_add hm hHL).trans (by linarith only [hD]))
  · change 3 * H ≤ 3 * (D + 1) * L
    linarith only [(abs_le.mp hHL).2, mul_le_mul_of_nonneg_left hll hD]
