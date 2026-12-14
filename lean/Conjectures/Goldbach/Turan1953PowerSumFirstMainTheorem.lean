import Mathlib

private lemma turan_difference_bound (n : ℕ) (u : ℕ → ℂ) (D : ℕ → ℕ → ℂ)
    (M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) (ht' : t ≤ 1)
    (hu : ∀ r, ‖u r‖ ≤ 1)
    (hstep : ∀ r k, D r (k + 1) = u r * D r k + D (r + 1) k)
    (hzero : ∀ k, D n k = 0) (hstart : ∀ k < n, ‖D 0 k‖ ≤ M) (N : ℕ) :
    ‖D 0 N‖ ≤ (2 / t) ^ n * M * (1 + t) ^ N := by
  have initial (r k : ℕ) (h : r + k < n) : ‖D r k‖ ≤ 2 ^ r * M := by
    induction r generalizing k with
    | zero => simpa using hstart k (by omega)
    | succ r ih =>
      have hd : D (r + 1) k = D r (k + 1) - u r * D r k := by
        rw [hstep]
        ring
      calc
        ‖D (r + 1) k‖ ≤ ‖D r (k + 1)‖ + ‖u r‖ * ‖D r k‖ := by
          rw [hd, ← norm_mul]
          exact norm_sub_le _ _
        _ ≤ 2 ^ r * M + 1 * (2 ^ r * M) := by
          gcongr
          · exact ih _ (by omega)
          · exact hu r
          · exact ih _ (by omega)
        _ = _ := by rw [pow_succ]; ring
  let K := (2 / t) ^ n * M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hratio : 1 ≤ 2 / t := (le_div_iff₀ ht).2 (by linarith)
  have bound (k r : ℕ) (hr : r ≤ n) :
      ‖D r k‖ ≤ K * t ^ r * (1 + t) ^ k := by
    induction k generalizing r with
    | zero =>
      rw [pow_zero, mul_one]
      rcases lt_or_eq_of_le hr with hr' | rfl
      · calc
          ‖D r 0‖ ≤ 2 ^ r * M := initial r 0 (by omega)
          _ = ((2 / t) ^ r * M) * t ^ r := by
            have he : (2 / t) * t = 2 := by field_simp
            rw [show (2 / t) ^ r * M * t ^ r = ((2 / t) * t) ^ r * M by
              rw [mul_pow]; ring, he]
          _ ≤ K * t ^ r := by
            dsimp [K]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hratio hr) hM) (by positivity)
      · rw [hzero, norm_zero]
        positivity
    | succ k ih =>
      rcases lt_or_eq_of_le hr with hr' | rfl
      · calc
          ‖D r (k + 1)‖ ≤ ‖u r‖ * ‖D r k‖ + ‖D (r + 1) k‖ := by
            rw [hstep, ← norm_mul]
            exact norm_add_le _ _
          _ ≤ 1 * (K * t ^ r * (1 + t) ^ k) + K * t ^ (r + 1) * (1 + t) ^ k := by
            gcongr
            · exact hu r
            · exact ih _ hr
            · exact ih _ (by omega)
          _ = _ := by rw [pow_succ t, pow_succ (1 + t) k]; ring
      · rw [hzero, norm_zero]
        positivity
  simpa [K] using bound N 0 (Nat.zero_le n)

theorem Conjectures.Goldbach.Turan1953PowerSumFirstMainTheorem : (letI := Classical.propDecidable;
∀ (n m : ℕ), 1 ≤ n →
  ∀ (b z : Fin n → ℂ), (∀ j : Fin n, (1 : ℝ) ≤ ‖z j‖) →
    ∃ ν : ℕ, m + 1 ≤ ν ∧ ν ≤ m + n ∧
      (((n : ℝ) / (2 * Real.exp 1 * ((m + n : ℕ) : ℝ))) ^ n) *
        ‖Finset.sum Finset.univ b‖ ≤
        ‖Finset.sum Finset.univ (fun j : Fin n => b j * (z j) ^ ν)‖) := by

  classical
  intro n m hn b z hz
  let N := m + n
  let S (k : ℕ) : ℂ := ∑ j, b j * z j ^ k
  have hI : (Finset.Icc (m + 1) N).Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨by dsimp [N]; omega, le_rfl⟩⟩
  obtain ⟨ν, hν, hmax⟩ := (Finset.Icc (m + 1) N).exists_max_image (fun k => ‖S k‖) hI
  obtain ⟨hν₁, hν₂⟩ := Finset.mem_Icc.mp hν
  refine ⟨ν, hν₁, hν₂, ?_⟩
  let w (j : Fin n) := (z j)⁻¹
  let u (r : ℕ) : ℂ := if h : r < n then w ⟨r, h⟩ else 0
  have hu (r : ℕ) : ‖u r‖ ≤ 1 := by
    dsimp [u]
    split
    · simpa [w, norm_inv] using inv_le_one_of_one_le₀ (hz _)
    · simp
  let D (r k : ℕ) := ∑ j : Fin n,
    b j * z j ^ N * w j ^ k * ∏ i ∈ Finset.range r, (w j - u i)
  have hstep (r k : ℕ) : D r (k + 1) = u r * D r k + D (r + 1) k := by
    dsimp only [D]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.prod_range_succ, pow_succ]
    ring
  have hzero (k : ℕ) : D n k = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hj : (∏ i ∈ Finset.range n, (w j - u i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp [u, j.isLt])
    rw [hj, mul_zero]
  have hreverse (k : ℕ) (hk : k ≤ N) : D 0 k = S (N - k) := by
    dsimp only [D, S]
    apply Finset.sum_congr rfl
    intro j _
    have nz : z j ≠ 0 := by
      intro h
      have hnorm : (1 : ℝ) ≤ ‖(0 : ℂ)‖ := by simpa [h] using hz j
      norm_num at hnorm
    have hpow : z j ^ N = z j ^ (N - k) * z j ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    simp only [Finset.range_zero, Finset.prod_empty, mul_one, w, inv_pow]
    rw [hpow]
    field_simp
  have hstart (k : ℕ) (hk : k < n) : ‖D 0 k‖ ≤ ‖S ν‖ := by
    rw [hreverse k (by dsimp [N]; omega)]
    apply hmax
    apply Finset.mem_Icc.mpr
    dsimp [N]
    omega
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hN : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
  let t := (n : ℝ) / N
  have ht : 0 < t := div_pos hnR hN
  have ht' : t ≤ 1 := by
    apply (div_le_one hN).2
    exact_mod_cast (show n ≤ N by dsimp [N]; omega)
  have hbound := turan_difference_bound n u D ‖S ν‖ t (norm_nonneg _) ht ht' hu hstep hzero hstart N
  rw [hreverse N le_rfl, Nat.sub_self] at hbound
  have hS : S 0 = ∑ j, b j := by simp [S]
  rw [hS] at hbound
  have hexp : (1 + t) ^ N ≤ (Real.exp 1) ^ n := by
    calc
      (1 + t) ^ N ≤ (Real.exp t) ^ N :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp t]) _
      _ = (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1
        dsimp [t]
        field_simp
  let c := (n : ℝ) / (2 * Real.exp 1 * N)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hc_cancel : c * (2 / t) * Real.exp 1 = 1 := by
    dsimp [c, t]
    field_simp [ne_of_gt hnR, ne_of_gt hN, ne_of_gt (Real.exp_pos 1)]
  change c ^ n * ‖∑ j, b j‖ ≤ ‖S ν‖
  calc
    c ^ n * ‖∑ j, b j‖ ≤ c ^ n * ((2 / t) ^ n * ‖S ν‖ * (1 + t) ^ N) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ c ^ n * ((2 / t) ^ n * ‖S ν‖ * Real.exp 1 ^ n) := by gcongr
    _ = (c * (2 / t) * Real.exp 1) ^ n * ‖S ν‖ := by rw [mul_pow, mul_pow]; ring
    _ = ‖S ν‖ := by rw [hc_cancel, one_pow, one_mul]
