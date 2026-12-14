import Mathlib

theorem Conjectures.PrimeCertificateComplexity.ExpectedChainRecurrence : (by
  classical
  exact
    ∀ (u α C : ℝ), 0 < u → 0 ≤ α → 0 < C →
    ∃ K H : ℝ, 0 < K ∧ 0 < H ∧ ∀ G : ℕ → ℝ,
     (∀ j < 10, G j ≤ C) →
     ((∀ s, 10 ≤ s → ∃ j < s, G s ≤ C*(s : ℝ)^(u+α)+G j) →
       ∀ b : ℕ, G b ≤ K*((b : ℝ)+1)^(u+α+1)) ∧
     ((∀ s, 10 ≤ s → ∃ j : ℕ, 5*j ≤ 4*s+5 ∧ G s ≤ C*(s : ℝ)^(u+α)+G j) →
       ∀ b : ℕ, G b ≤ H*((b : ℝ)+1)^(u+α))) := by
  intro u α C hu hα hC
  let r := u + α
  have hr : 0 < r := add_pos_of_pos_of_nonneg hu hα
  let q : ℝ := 10 / 11
  have hrone : 0 ≤ r + 1 := add_nonneg hr.le zero_le_one
  have hq : 0 ≤ q := by norm_num [q]
  have hq_lt : q < 1 := by norm_num [q]
  have hq_pow : q ^ r < 1 := Real.rpow_lt_one hq hq_lt hr
  have hden : 0 < 1 - q ^ r := sub_pos.mpr hq_pow
  let H := C / (1 - q ^ r)
  have hH : 0 < H := div_pos hC hden
  have hbalance : C + H * q ^ r = H := by
    have heq : H * (1 - q ^ r) = C := (div_mul_cancel₀ C hden.ne')
    linarith only [heq]
  have hCH : C ≤ H := by
    have hterm : 0 ≤ H * q ^ r := mul_nonneg hH.le (Real.rpow_nonneg hq _)
    linarith only [hterm, hbalance]
  refine ⟨C, H, hC, hH, ?_⟩
  intro G hbase
  constructor
  · intro hstep b
    change G b ≤ C * ((b : ℝ) + 1) ^ (r + 1)
    induction b using Nat.strong_induction_on with
    | ind s ih =>
      by_cases hs : s < 10
      · have hpower : 1 ≤ ((s : ℝ) + 1) ^ (r + 1) :=
          Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg s)) hrone
        calc
          G s ≤ C := hbase s hs
          _ = C * 1 := (mul_one C).symm
          _ ≤ C * ((s : ℝ) + 1) ^ (r + 1) :=
            mul_le_mul_of_nonneg_left hpower hC.le
      · obtain ⟨j, hj, hstepj⟩ := hstep s (by omega)
        have hjs : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (show j + 1 ≤ s by omega)
        have hsr : (s : ℝ) ≤ (s : ℝ) + 1 := by linarith
        have hsnonneg : 0 ≤ (s : ℝ) := by positivity
        have hsone : 0 < (s : ℝ) + 1 := by positivity
        have hmon₁ : ((j : ℝ) + 1) ^ (r + 1) ≤ (s : ℝ) ^ (r + 1) :=
          Real.rpow_le_rpow (by positivity) hjs hrone
        have hmon₂ : (s : ℝ) ^ r ≤ ((s : ℝ) + 1) ^ r :=
          Real.rpow_le_rpow hsnonneg hsr hr.le
        have hspos : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
        calc
          G s ≤ C * (s : ℝ) ^ r + G j := hstepj
          _ ≤ C * (s : ℝ) ^ r + C * (s : ℝ) ^ (r + 1) := by
            exact add_le_add le_rfl ((ih j hj).trans (mul_le_mul_of_nonneg_left hmon₁ hC.le))
          _ = (C * ((s : ℝ) + 1)) * (s : ℝ) ^ r := by
            rw [Real.rpow_add_one hspos.ne']
            ring
          _ ≤ (C * ((s : ℝ) + 1)) * ((s : ℝ) + 1) ^ r :=
            mul_le_mul_of_nonneg_left hmon₂ (by positivity)
          _ = C * ((s : ℝ) + 1) ^ (r + 1) := by
            rw [Real.rpow_add_one hsone.ne']
            ring
  · intro hstep b
    change G b ≤ H * ((b : ℝ) + 1) ^ r
    induction b using Nat.strong_induction_on with
    | ind s ih =>
      by_cases hs : s < 10
      · have hpower : 1 ≤ ((s : ℝ) + 1) ^ r :=
          Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg s)) hr.le
        calc
          G s ≤ C := hbase s hs
          _ ≤ H := hCH
          _ = H * 1 := (mul_one H).symm
          _ ≤ H * ((s : ℝ) + 1) ^ r := mul_le_mul_of_nonneg_left hpower hH.le
      · obtain ⟨j, hj, hstepj⟩ := hstep s (by omega)
        have hjlt : j < s := by omega
        have hratio : (11 : ℝ) * ((j : ℝ) + 1) ≤ 10 * ((s : ℝ) + 1) := by
          exact_mod_cast (show 11 * (j + 1) ≤ 10 * (s + 1) by omega)
        have hjs : (j : ℝ) + 1 ≤ q * ((s : ℝ) + 1) := by
          dsimp [q]
          linarith only [hratio]
        have hsone : 0 ≤ (s : ℝ) + 1 := by positivity
        have hmon₁ : ((j : ℝ) + 1) ^ r ≤ (q * ((s : ℝ) + 1)) ^ r :=
          Real.rpow_le_rpow (by positivity) hjs hr.le
        have hmon₂ : (s : ℝ) ^ r ≤ ((s : ℝ) + 1) ^ r :=
          Real.rpow_le_rpow (by positivity) (by linarith) hr.le
        calc
          G s ≤ C * (s : ℝ) ^ r + G j := hstepj
          _ ≤ C * ((s : ℝ) + 1) ^ r + H * (q * ((s : ℝ) + 1)) ^ r := by
            exact add_le_add (mul_le_mul_of_nonneg_left hmon₂ hC.le)
                ((ih j hjlt).trans (mul_le_mul_of_nonneg_left hmon₁ hH.le))
          _ = (C + H * q ^ r) * ((s : ℝ) + 1) ^ r := by
            rw [Real.mul_rpow hq hsone]
            ring
          _ = H * ((s : ℝ) + 1) ^ r := by rw [hbalance]
