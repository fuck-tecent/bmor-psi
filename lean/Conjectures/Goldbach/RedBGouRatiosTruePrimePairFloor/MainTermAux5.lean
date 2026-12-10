import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MainTermAux4

/-!
Helpers for the MAIN TERM family, part 5: odd `q` (reduction to `2q`), the Ramanujan-sum
expansion, and the Dirichlet series `D_q(z) = Σ_h K_q(h) (h/q)^(-z)` (paper (2.11)).
-/

namespace GouB2

open Filter

theorem mt_T_dvd_mul (q d m : ℕ) (hd : d ∣ q) : mtT q (d * m) = mtT q m := by
  unfold mtT
  refine tprod_congr (fun p => ?_)
  unfold mtTfam
  by_cases h : Nat.Prime p ∧ ¬ p ∣ q
  · rw [if_pos h, if_pos h]
    have hiff : p ∣ d * m ↔ p ∣ m :=
      (Nat.Prime.dvd_mul h.1).trans (or_iff_right (fun h' => h.2 (h'.trans hd)))
    simp only [hiff]
  · rw [if_neg h, if_neg h]

theorem mt_T_odd_split (q : ℕ) (hodd : ¬ 2 ∣ q) (m : ℕ) (hm : m ≠ 0) :
    mtT q m = (if 2 ∣ m then (2 : ℝ) else 0) * mtT (2 * q) m := by
  have h2q := mt_T_even (2 * q) (dvd_mul_right 2 q) m hm
  have hT2 : HasProd (mtTfam (2 * q) m) (mtT (2 * q) m) := h2q.multipliable.hasProd
  have hd : HasProd (fun p : ℕ => if p = 2 then (if 2 ∣ m then (2 : ℝ) else 0) else 1)
      (if 2 ∣ m then (2 : ℝ) else 0) := hasProd_ite_eq 2 _
  have h := hT2.mul hd
  have hfam : (fun p => mtTfam (2 * q) m p *
      (if p = 2 then (if 2 ∣ m then (2 : ℝ) else 0) else 1)) = mtTfam q m := by
    funext p
    by_cases h2 : p = 2
    · subst h2
      have hc1 : ¬ (Nat.Prime 2 ∧ ¬ 2 ∣ 2 * q) := fun h => h.2 (dvd_mul_right 2 q)
      have hc2 : Nat.Prime 2 ∧ ¬ 2 ∣ q := ⟨Nat.prime_two, hodd⟩
      simp only [mtTfam, if_neg hc1, if_pos hc2, one_mul, if_true]
      split_ifs <;> norm_num
    · rw [if_neg h2, mul_one]
      by_cases hp : Nat.Prime p
      · have hiff : p ∣ 2 * q ↔ p ∣ q := by
          refine (Nat.Prime.dvd_mul hp).trans (or_iff_right (fun h' => h2 ?_))
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
        simp only [mtTfam, hiff]
      · simp [mtTfam, hp]
  rw [hfam] at h
  rw [show mtT q m = ∏' p, mtTfam q m p from rfl, h.tprod_eq]
  ring

theorem mt_Gq_odd (q : ℕ) (hodd : ¬ 2 ∣ q) {z : ℂ} (hz : 1 ≤ z.re) :
    Gq q z = Fp 2 z * Gq (2 * q) z := by
  have h := (mt_Gq_hasProd (2 * q) hz).mul
    (hasProd_ite_eq 2 (Fp 2 z) : HasProd (fun p : ℕ => if p = 2 then Fp 2 z else 1) (Fp 2 z))
  have hfam : (fun p : ℕ => (if Nat.Prime p ∧ ¬ p ∣ 2 * q then Fp p z else 1) *
      (if p = 2 then Fp 2 z else 1)) = fun p : ℕ => if Nat.Prime p ∧ ¬ p ∣ q then Fp p z else 1 := by
    funext p
    by_cases h2 : p = 2
    · subst h2
      have hc1 : ¬ (Nat.Prime 2 ∧ ¬ 2 ∣ 2 * q) := fun h => h.2 (dvd_mul_right 2 q)
      have hc2 : Nat.Prime 2 ∧ ¬ 2 ∣ q := ⟨Nat.prime_two, hodd⟩
      rw [if_neg hc1, if_pos hc2, if_pos rfl, one_mul]
    · rw [if_neg h2, mul_one]
      by_cases hp : Nat.Prime p
      · have hiff : p ∣ 2 * q ↔ p ∣ q := by
          refine (Nat.Prime.dvd_mul hp).trans (or_iff_right (fun h' => h2 ?_))
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h'
        simp only [hiff]
      · simp [hp]
  rw [hfam] at h
  rw [(mt_Gq_hasProd q hz).unique h]
  ring

theorem mt_Fp_two (z : ℂ) : Fp 2 z = 2 * (2 : ℂ) ^ (-z) := by
  unfold Fp
  have h2 : ((2 : ℕ) : ℂ) = 2 := by norm_num
  rw [h2, show -1 - z = (-1 : ℂ) + (-z) by ring, Complex.cpow_add _ _ (by norm_num),
    Complex.cpow_neg_one]
  field_simp
  ring

/-- All `q ≥ 1`: `Σ_m T_q(m) m^(-z) = ζ(z) Gq(z)`, absolutely, for `Re z > 1`. -/
theorem mt_T_series (q : ℕ) (hq : 0 < q) {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun m : ℕ => ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) (riemannZeta z * Gq q z) ∧
      Summable (fun m : ℕ => ‖((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)‖) := by
  by_cases he : 2 ∣ q
  · exact mt_T_series_even q hq he hz
  obtain ⟨hS2, hN2⟩ := mt_T_series_even (2 * q) (by omega) (dvd_mul_right 2 q) hz
  have hcomp : (fun k : ℕ => ((mtT q (2 * k) : ℝ) : ℂ) * (((2 * k : ℕ)) : ℂ) ^ (-z)) =
      fun k => (2 * (2 : ℂ) ^ (-z)) * (((mtT (2 * q) k : ℝ) : ℂ) * (k : ℂ) ^ (-z)) := by
    funext k
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      have hz0 : (0 : ℂ) ^ (-z) = 0 := by simpa using mt_zero_cpow_neg hz
      simp [hz0]
    · rw [mt_T_odd_split q he (2 * k) (by omega), if_pos (dvd_mul_right 2 k),
        mt_T_dvd_mul (2 * q) 2 k (dvd_mul_right 2 q), Nat.cast_mul,
        Complex.natCast_mul_natCast_cpow]
      push_cast
      ring
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by
    simp only at h
    omega
  have hoff : ∀ m : ℕ, m ∉ Set.range (fun k : ℕ => 2 * k) →
      ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z) = 0 := by
    intro m hm
    have hnd : ¬ 2 ∣ m := fun ⟨k, hk⟩ => hm ⟨k, hk.symm⟩
    have hm0 : m ≠ 0 := fun h => hnd (h ▸ dvd_zero 2)
    rw [mt_T_odd_split q he m hm0, if_neg hnd]
    simp
  refine ⟨?_, ?_⟩
  · have key : HasSum ((fun m : ℕ => ((mtT q m : ℝ) : ℂ) * (m : ℂ) ^ (-z)) ∘ (fun k : ℕ => 2 * k))
        (riemannZeta z * Gq q z) := by
      show HasSum (fun k : ℕ => ((mtT q (2 * k) : ℝ) : ℂ) * (((2 * k : ℕ)) : ℂ) ^ (-z)) _
      rw [hcomp, mt_Gq_odd q he hz.le, mt_Fp_two]
      convert hS2.mul_left (2 * (2 : ℂ) ^ (-z)) using 1
      ring
    exact (hinj.hasSum_iff hoff).mp key
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (hN2.mul_left 2)
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      rw [mt_zero_cpow_neg hz, mul_zero, norm_zero]
      positivity
    · rw [mt_T_odd_split q he m hm.ne', norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_mul]
      have hE : ‖(if 2 ∣ m then (2 : ℝ) else 0)‖ ≤ 2 := by
        split_ifs <;> norm_num
      have h1 := norm_nonneg (mtT (2 * q) m)
      have h2 := norm_nonneg ((m : ℂ) ^ (-z))
      calc ‖(if 2 ∣ m then (2 : ℝ) else 0)‖ * ‖mtT (2 * q) m‖ * ‖(m : ℂ) ^ (-z)‖
          ≤ 2 * ‖mtT (2 * q) m‖ * ‖(m : ℂ) ^ (-z)‖ := by
            apply mul_le_mul_of_nonneg_right _ h2
            exact mul_le_mul_of_nonneg_right hE h1
        _ = 2 * (‖mtT (2 * q) m‖ * ‖(m : ℂ) ^ (-z)‖) := by ring

end GouB2
