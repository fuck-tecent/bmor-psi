import Mathlib

theorem Conjectures.TwinPrimes.FqtPoleDecoupling : (∀ (k : ℕ) (α c : Fin k → ℂ) (M C R : ℝ),
  Function.Injective α → (∀ i, α i ≠ 0) → 0 ≤ C → 0 < R →
  (∑ i, ‖c i‖) ≤ M →
  (∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ C * R ^ s) →
  (∀ i, c i ≠ 0 → ‖α i‖ ≤ R) ∧
  (∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ M * R ^ s) ∧
  ‖∑ i, c i * α i‖ ≤ M * R) := by
  intro k α c M C R hinj hα0 hC hR hM hbd
  have hnorm_le : ∀ i : Fin k, c i ≠ 0 → ‖α i‖ ≤ R := by
    intro i₀ hci₀
    let S : Finset (Fin k) := Finset.univ.erase i₀
    let P : Polynomial ℂ := ∏ j ∈ S, (Polynomial.X - Polynomial.C (α j))
    have hPeval_ne : P.eval (α i₀) ≠ 0 := by
      change Polynomial.evalRingHom (α i₀) P ≠ 0
      simp only [P, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
      rw [Finset.prod_ne_zero_iff]
      intro j hj
      rw [Finset.mem_erase] at hj
      exact sub_ne_zero.mpr (fun h => hj.1 (hinj h).symm)
    have hPeval_zero : ∀ j : Fin k, j ≠ i₀ → P.eval (α j) = 0 := by
      intro j hj
      change Polynomial.evalRingHom (α j) P = 0
      simp only [P, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩) (sub_self _)
    let D := P.natDegree + 1
    let K : ℝ := ∑ r ∈ Finset.range D, ‖P.coeff r‖ * C * R ^ r
    have hkey : ∀ s : ℕ, 1 ≤ s → ‖c i₀ * P.eval (α i₀)‖ * ‖α i₀‖ ^ s ≤ K * R ^ s := by
      intro s hs
      have hcomb :
          c i₀ * P.eval (α i₀) * α i₀ ^ s =
            ∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r)) := by
        calc
          c i₀ * P.eval (α i₀) * α i₀ ^ s
              = ∑ j : Fin k, c j * P.eval (α j) * α j ^ s := by
                rw [Finset.sum_eq_single i₀]
                · intro j _ hj
                  rw [hPeval_zero j hj, mul_zero, zero_mul]
                · intro hi; exact absurd (Finset.mem_univ i₀) hi
          _ = ∑ j : Fin k, c j * (∑ r ∈ Finset.range D, P.coeff r * α j ^ r) * α j ^ s := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Polynomial.eval_eq_sum_range]
          _ = ∑ j : Fin k, ∑ r ∈ Finset.range D, P.coeff r * (c j * α j ^ (s + r)) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [Finset.mul_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [pow_add]; ring
          _ = ∑ r ∈ Finset.range D, ∑ j : Fin k, P.coeff r * (c j * α j ^ (s + r)) :=
                Finset.sum_comm
          _ = ∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r)) := by
                refine Finset.sum_congr rfl (fun r _ => ?_)
                rw [Finset.mul_sum]
      calc
        ‖c i₀ * P.eval (α i₀)‖ * ‖α i₀‖ ^ s
            = ‖c i₀ * P.eval (α i₀) * α i₀ ^ s‖ := by simp only [norm_mul, norm_pow]
        _ = ‖∑ r ∈ Finset.range D, P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r))‖ := by rw [hcomb]
        _ ≤ ∑ r ∈ Finset.range D, ‖P.coeff r * (∑ j : Fin k, c j * α j ^ (s + r))‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.range D, (‖P.coeff r‖ * C * R ^ r) * R ^ s := by
              refine Finset.sum_le_sum (fun r _ => ?_)
              rw [norm_mul]
              have h1 := hbd (s + r) (by omega)
              calc
                ‖P.coeff r‖ * ‖∑ j : Fin k, c j * α j ^ (s + r)‖
                    ≤ ‖P.coeff r‖ * (C * R ^ (s + r)) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
                _ = (‖P.coeff r‖ * C * R ^ r) * R ^ s := by rw [pow_add]; ring
        _ = K * R ^ s := by rw [← Finset.sum_mul]
    by_contra hgt
    push Not at hgt
    have hcoeff_pos : 0 < ‖c i₀ * P.eval (α i₀)‖ := norm_pos_iff.mpr (mul_ne_zero hci₀ hPeval_ne)
    have hratio : 1 < ‖α i₀‖ / R := (one_lt_div hR).mpr hgt
    obtain ⟨s, hs⟩ :=
      ((tendsto_pow_atTop_atTop_of_one_lt hratio).eventually
        (Filter.eventually_gt_atTop (K / ‖c i₀ * P.eval (α i₀)‖))).exists
    have hs1 : 1 ≤ s + 1 := Nat.succ_le_succ (Nat.zero_le s)
    have hpow_gt : K / ‖c i₀ * P.eval (α i₀)‖ < (‖α i₀‖ / R) ^ (s + 1) := by
      calc
        K / ‖c i₀ * P.eval (α i₀)‖ < (‖α i₀‖ / R) ^ s := hs
        _ ≤ (‖α i₀‖ / R) ^ (s + 1) := by
            rw [pow_succ]
            exact le_mul_of_one_le_right (pow_nonneg (by positivity) s) hratio.le
    have hpow_le : (‖α i₀‖ / R) ^ (s + 1) ≤ K / ‖c i₀ * P.eval (α i₀)‖ := by
      rw [div_pow, div_le_div_iff₀ (pow_pos hR (s + 1)) hcoeff_pos]
      have h1 := hkey (s + 1) hs1
      linarith
    linarith
  have hpart2 : ∀ s : ℕ, 1 ≤ s → ‖∑ i, c i * α i ^ s‖ ≤ M * R ^ s := by
    intro s _
    calc
      ‖∑ i, c i * α i ^ s‖ ≤ ∑ i, ‖c i * α i ^ s‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖c i‖ * R ^ s := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            by_cases hci : c i = 0
            · simp [hci]
            · rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le i hci) s) (norm_nonneg _)
      _ = (∑ i, ‖c i‖) * R ^ s := (Finset.sum_mul _ _ _).symm
      _ ≤ M * R ^ s := mul_le_mul_of_nonneg_right hM (pow_nonneg hR.le s)
  refine ⟨hnorm_le, hpart2, ?_⟩
  simpa using hpart2 1 le_rfl
