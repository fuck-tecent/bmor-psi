import Mathlib

theorem Conjectures.Goldbach.SynthB52BurgessVinogradovLinnikCharacterGate : (letI := Classical.propDecidable;
∀ (r N : ℕ), 1 ≤ r → 0 < N → ∀ (p q eps : ℝ) (f : Fin N → ℝ),
  (2 : ℝ) ^ (32 : ℕ) ≤ p → 16 ≤ q → 0 < eps → eps ≤ 1 / 2 →
  (((r : ℝ) - 1) / (4 * (r : ℝ) ^ (2 : ℕ)) ≤ 1 / 16) ∧
  (1 / (4 * Real.sqrt (Real.exp 1)) < 5 / 32) ∧
  ((8 : ℝ) < p ^ ((1 : ℝ) / 4) / p ^ (1 / (4 * Real.sqrt (Real.exp 1)))) ∧
  (q ^ ((5 : ℝ) / 2) ≤ q ^ (5 : ℝ) / q ^ (2 + eps)) ∧
  ((Finset.univ.sum (fun i : Fin N => |f i|)) ^ (4 : ℕ) ≤
    (N : ℝ) ^ (3 : ℕ) * Finset.univ.sum (fun i : Fin N => (f i) ^ (4 : ℕ)))) := by
  intro r N hr hN p q eps f hp hq heps heps2
  have hs1 : (8 : ℝ) / 5 < Real.sqrt (Real.exp 1) := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 8 / 5)]
    have h : (64 : ℝ) / 25 < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    nlinarith
  have hpos : (0 : ℝ) < Real.sqrt (Real.exp 1) :=
    lt_trans (by norm_num : (0 : ℝ) < 8 / 5) hs1
  have h2 : 1 / (4 * Real.sqrt (Real.exp 1)) < 5 / 32 := by
    have hs : (0 : ℝ) < Real.sqrt (Real.exp 1) := hpos
    field_simp
    nlinarith [hs1]
  have he : (1 : ℝ) < p := by
    have hbig : (1 : ℝ) < (2 : ℝ) ^ (32 : ℕ) := by norm_num
    linarith
  have hppos : (0 : ℝ) < p := lt_trans (by norm_num : (0 : ℝ) < 1) he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (r : ℝ) ^ (2 : ℕ))]
    nlinarith [sq_nonneg ((r : ℝ) - 2)]
  · exact h2
  · have hbase : ((2 : ℝ) ^ (32 : ℕ) : ℝ) ^ ((3 : ℝ) / 32) = 8 := by
      rw [← Real.rpow_natCast (x := (2 : ℝ)) (n := 32)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h3 : (8 : ℝ) ≤ p ^ ((3 : ℝ) / 32) :=
      hbase ▸ Real.rpow_le_rpow (by positivity) hp (by norm_num : (0 : ℝ) ≤ 3 / 32)
    have hmono : p ^ ((3 : ℝ) / 32) <
        p ^ ((1 : ℝ) / 4) / p ^ (1 / (4 * Real.sqrt (Real.exp 1))) := by
      rw [← Real.rpow_sub hppos]
      exact Real.rpow_lt_rpow_of_exponent_lt he (by linarith)
    linarith
  · have hq1 : (1 : ℝ) ≤ q := by linarith
    have hqpos : (0 : ℝ) < q := by linarith
    rw [← Real.rpow_sub hqpos]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  · have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    set S1 : ℝ := Finset.univ.sum (fun i : Fin N => |f i|) with hS1def
    set S2 : ℝ := Finset.univ.sum (fun i : Fin N => (f i) ^ (2 : ℕ)) with hS2def
    set S4 : ℝ := Finset.univ.sum (fun i : Fin N => (f i) ^ (4 : ℕ)) with hS4def
    have h1 : S1 ^ 2 ≤ (N : ℝ) * S2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun i : Fin N => |f i|)
      simpa [hS1def, hS2def, sq_abs] using hcs
    have h2 : S2 ^ 2 ≤ (N : ℝ) * S4 := by
      have hpow : ∀ x : ℝ, (x ^ (2 : ℕ)) ^ (2 : ℕ) = x ^ (4 : ℕ) := by
        intro x
        ring
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin N)) (fun _ => (1 : ℝ)) (fun i : Fin N => (f i) ^ (2 : ℕ))
      simpa [hS2def, hS4def, hpow] using hcs
    have hS1nn : (0 : ℝ) ≤ S1 ^ 2 := by positivity
    have hstep1 : (S1 ^ 2) ^ 2 ≤ (N : ℝ) ^ 2 * S2 ^ 2 := by
      have h := pow_le_pow_left₀ hS1nn h1 2
      calc (S1 ^ 2) ^ 2 ≤ ((N : ℝ) * S2) ^ 2 := h
        _ = (N : ℝ) ^ 2 * S2 ^ 2 := by ring
    have hstep2 : (N : ℝ) ^ 2 * S2 ^ 2 ≤ (N : ℝ) ^ 3 * S4 := by
      calc (N : ℝ) ^ 2 * S2 ^ 2 ≤ (N : ℝ) ^ 2 * ((N : ℝ) * S4) := by
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (N : ℝ) ^ 3 * S4 := by ring
    calc S1 ^ 4 = (S1 ^ 2) ^ 2 := by ring
      _ ≤ (N : ℝ) ^ 2 * S2 ^ 2 := hstep1
      _ ≤ (N : ℝ) ^ 3 * S4 := hstep2
