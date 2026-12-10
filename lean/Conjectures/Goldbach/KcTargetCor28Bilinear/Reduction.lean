import Mathlib
import Conjectures.Goldbach.KcTargetCor28Bilinear.Perron
import Conjectures.Goldbach.KcTargetLem23CharacterSumsV2
import Conjectures.Goldbach.KcTargetLem25SmallCharacters

namespace KcCor28

open Complex

/-- `1/|log(y/α)| ≤ 2α+1` for integer `y ≥ 1` and half-integer `α`. -/
theorem inv_abs_log_le {y : ℕ} {u : ℕ} (hy : 1 ≤ y) (hu : 1 ≤ u) :
    1 / |Real.log ((y : ℝ) / ((u : ℝ) - 1 / 2))| ≤ 2 * (u : ℝ) := by
  have hα : (0 : ℝ) < (u : ℝ) - 1 / 2 := by
    have : (1 : ℝ) ≤ u := by exact_mod_cast hu
    linarith
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rcases le_or_gt u y with h | h
  · have hyu : (u : ℝ) ≤ y := by exact_mod_cast h
    have hpos : 0 < (y : ℝ) / ((u : ℝ) - 1 / 2) := div_pos hy' hα
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div] at hl
    have hk : 1 / (2 * (u : ℝ)) ≤ 1 - ((u : ℝ) - 1 / 2) / y := by
      rw [div_le_iff₀ (by positivity)]
      have : ((u : ℝ) - 1 / 2) / y ≤ ((u : ℝ) - 1 / 2) / u :=
        div_le_div_of_nonneg_left hα.le (by linarith) hyu
      have h2 : ((u : ℝ) - 1 / 2) / u = 1 - 1 / (2 * u) := by field_simp
      have h3 : (1 - ((u : ℝ) - 1 / 2) / y) * (2 * u) ≥ (1 / (2 * u)) * (2 * u) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
      have h4 : (1 / (2 * (u : ℝ))) * (2 * u) = 1 := by field_simp
      linarith
    have hlpos : 0 < Real.log ((y : ℝ) / ((u : ℝ) - 1 / 2)) := by
      have : 0 < 1 / (2 * (u : ℝ)) := by positivity
      linarith
    rw [abs_of_pos hlpos, div_le_iff₀ hlpos]
    have : 1 ≤ 2 * (u : ℝ) * (1 / (2 * u)) := by field_simp; rfl
    nlinarith
  · have hyu : (y : ℝ) + 1 ≤ u := by exact_mod_cast h
    have hpos : 0 < ((u : ℝ) - 1 / 2) / y := div_pos hα hy'
    have hl := Real.one_sub_inv_le_log_of_pos hpos
    rw [inv_div] at hl
    have heq : Real.log ((y : ℝ) / ((u : ℝ) - 1 / 2)) = - Real.log (((u : ℝ) - 1 / 2) / y) := by
      rw [← Real.log_inv, inv_div]
    have hk : 1 / (2 * (u : ℝ)) ≤ 1 - y / ((u : ℝ) - 1 / 2) := by
      rw [le_sub_iff_add_le, div_add_div _ _ (by positivity) hα.ne', div_le_one (by positivity)]
      nlinarith
    have hlpos : 0 < Real.log (((u : ℝ) - 1 / 2) / y) := by
      have : 0 < 1 / (2 * (u : ℝ)) := by positivity
      linarith
    rw [heq, abs_neg, abs_of_pos hlpos, div_le_iff₀ hlpos]
    have : 1 ≤ 2 * (u : ℝ) * (1 / (2 * u)) := by field_simp; rfl
    nlinarith

theorem cont_cpow_nat (y : ℕ) (hy : 1 ≤ y) : Continuous (fun t : ℝ => (y : ℂ) ^ (I * (t : ℂ))) := by
  apply Continuous.const_cpow (by fun_prop)
  left; exact_mod_cast (show y ≠ 0 by omega)

theorem natCast_half_ne {y u : ℕ} : ((y : ℝ)) ≠ (u : ℝ) - 1 / 2 := by
  intro h
  have h2 : (2 * y + 1 : ℝ) = 2 * u := by linarith
  have h3 : (2 * y + 1 : ℕ) = 2 * u := by exact_mod_cast h2
  omega

/-- R2: Perron applied to a finite block. -/
theorem block_perron (s r : Finset ℕ) (f : ℕ → ℕ → ℂ) (u v : ℕ) (hu : 1 ≤ u) (huv : u ≤ v)
    (T : ℝ) (hT : 1 ≤ T) (B D : ℝ)
    (hs : ∀ m ∈ s, 1 ≤ m) (hr : ∀ n ∈ r, 1 ≤ n)
    (hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ B)
    (hD : ∀ m ∈ s, ∀ n ∈ r, ‖f m n‖ ≤ D) :
    ‖∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0)‖ ≤
      (Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2) * B +
        s.card * r.card * D * (4 * v + 6) / T := by
  set α : ℝ := (u : ℝ) - 1 / 2 with hαdef
  set β : ℝ := ((v + 1 : ℕ) : ℝ) - 1 / 2 with hβdef
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hα : 0 < α := by rw [hαdef]; linarith
  have hαβ : α ≤ β := by
    rw [hαdef, hβdef]; push_cast
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hT0 : 0 < T := by linarith
  set K := perronKernel α β with hK
  have hKc : Continuous K := continuous_perronKernel hα hαβ
  let Iy : ℕ → ℂ := fun y => ∫ t in (-T)..T, K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ))
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hS 0 (by simp; linarith))
  -- pointwise Perron
  have hpt : ∀ m ∈ s, ∀ n ∈ r,
      ‖Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)‖ ≤ (4 * v + 6) / T := by
    intro m hm n hn
    have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
    have hy : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast hmn
    have hyα : ((m * n : ℕ) : ℝ) ≠ α := natCast_half_ne
    have hyβ : ((m * n : ℕ) : ℝ) ≠ β := natCast_half_ne
    have hP := perron_truncated_indicator hα hαβ hy hyα hyβ hT0
    have hiff : (α < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) < β) ↔ (u ≤ m * n ∧ m * n ≤ v) := by
      rw [hαdef, hβdef]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hc
          have : ((m * n : ℕ) : ℝ) + 1 ≤ u := by exact_mod_cast (show m * n + 1 ≤ u by omega)
          linarith
        · by_contra hc
          have : ((v + 1 : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast (show v + 1 ≤ m * n by omega)
          linarith
      · rintro ⟨h1, h2⟩
        have e1 : (u : ℝ) ≤ ((m * n : ℕ) : ℝ) := by exact_mod_cast h1
        have e2 : ((m * n : ℕ) : ℝ) + 1 ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (show m * n + 1 ≤ v + 1 by omega)
        constructor <;> linarith
    have hind : (if α < ((m * n : ℕ) : ℝ) ∧ ((m * n : ℕ) : ℝ) < β then (1 : ℂ) else 0) =
        (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0) := by
      simp only [hiff]
    rw [hind] at hP
    have b1 := inv_abs_log_le hmn hu
    have b2 := inv_abs_log_le hmn (show 1 ≤ v + 1 by omega)
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have t1 : 1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) ≤ 2 * u / T := by
      rw [show 1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / α)|) =
        (1 / |Real.log (((m * n : ℕ) : ℝ) / α)|) / (Real.pi * T) by field_simp]
      rw [div_le_div_iff₀ (by positivity) hT0]
      have : 1 / |Real.log (((m * n : ℕ) : ℝ) / α)| * T ≤ 2 * u * T := by
        apply mul_le_mul_of_nonneg_right b1 hT0.le
      nlinarith [show (0:ℝ) ≤ 2 * u * T by positivity]
    have t2 : 1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|) ≤ 2 * ((v + 1 : ℕ) : ℝ) / T := by
      rw [show 1 / (Real.pi * T * |Real.log (((m * n : ℕ) : ℝ) / β)|) =
        (1 / |Real.log (((m * n : ℕ) : ℝ) / β)|) / (Real.pi * T) by field_simp]
      rw [div_le_div_iff₀ (by positivity) hT0]
      have : 1 / |Real.log (((m * n : ℕ) : ℝ) / β)| * T ≤ 2 * ((v + 1 : ℕ) : ℝ) * T := by
        apply mul_le_mul_of_nonneg_right b2 hT0.le
      nlinarith [show (0:ℝ) ≤ 2 * ((v + 1 : ℕ) : ℝ) * T by positivity]
    have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
    have : 2 * (u : ℝ) / T + 2 * ((v + 1 : ℕ) : ℝ) / T ≤ (4 * v + 6) / T := by
      rw [← add_div]; apply div_le_div_of_nonneg_right _ hT0.le; push_cast; linarith
    exact le_trans hP (by linarith)
  -- interchange
  have hint : ∀ y : ℕ, 1 ≤ y → IntervalIntegrable (fun t : ℝ => K t * ((y : ℝ) : ℂ) ^ (I * (t : ℂ)))
      MeasureTheory.volume (-T) T := by
    intro y hy
    apply Continuous.intervalIntegrable
    have := cont_cpow_nat y hy
    simp only [Complex.ofReal_natCast]
    exact hKc.mul this
  have hswap : ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) =
      ∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) := by
    have e : ∀ t : ℝ, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ))) =
        ∑ m ∈ s, ∑ n ∈ r, f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ))) := by
      intro t
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _
      rw [Complex.ofReal_natCast, ← Complex.natCast_mul_natCast_cpow, Nat.cast_mul]; ring
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl; intro m hm
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl; intro n hn
        rw [intervalIntegral.integral_const_mul]
      · intro n hn
        have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
        exact (hint _ hmn).const_mul _
    · intro m hm
      have := IntervalIntegrable.sum (μ := MeasureTheory.volume) (a := -T) (b := T) r
        (f := fun n t => f m n * (K t * (((m * n : ℕ) : ℝ) : ℂ) ^ (I * (t : ℂ)))) ?_
      · convert this using 1; ext t; simp [Finset.sum_apply]
      intro n hn
      have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by have := hs m hm; omega) (by have := hr n hn; omega))
      exact (hint _ hmn).const_mul _
  have hmain : ‖∫ t in (-T)..T, K t * ∑ m ∈ s, ∑ n ∈ r, f m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤
      (Real.log (β / α) + 2 * Real.log T + 2) * B := by
    have hKint := integral_norm_perronKernel_le hα hαβ hT
    calc _ ≤ ∫ t in (-T)..T, ‖K t‖ * B := by
          apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
          · refine Filter.Eventually.of_forall (fun t ht => ?_)
            have hta : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hS t hta) (norm_nonneg _)
          · exact (hKc.norm.mul continuous_const).intervalIntegrable _ _
      _ = (∫ t in (-T)..T, ‖K t‖) * B := by rw [intervalIntegral.integral_mul_const]
      _ ≤ _ := mul_le_mul_of_nonneg_right hKint hB0
  -- error
  have hdecomp : ∑ m ∈ s, ∑ n ∈ r, (if u ≤ m * n ∧ m * n ≤ v then f m n else 0) =
      ∑ m ∈ s, ∑ n ∈ r, f m n * Iy (m * n) -
        ∑ m ∈ s, ∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro n _
    split_ifs <;> ring
  have herr : ‖∑ m ∈ s, ∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ ≤
      s.card * r.card * D * (4 * v + 6) / T := by
    have hD0 : ∀ m ∈ s, ∀ n ∈ r, ‖f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ ≤
        D * ((4 * v + 6) / T) := by
      intro m hm n hn
      rw [norm_mul]
      exact mul_le_mul (hD m hm n hn) (hpt m hm n hn) (norm_nonneg _) (le_trans (norm_nonneg _) (hD m hm n hn))
    calc _ ≤ ∑ m ∈ s, ‖∑ n ∈ r, f m n * (Iy (m * n) - (if u ≤ m * n ∧ m * n ≤ v then (1 : ℂ) else 0))‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ s, ∑ n ∈ r, D * ((4 * v + 6) / T) := by
          apply Finset.sum_le_sum; intro m hm
          exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum (fun n hn => hD0 m hm n hn))
      _ = _ := by simp [Finset.sum_const]; ring
  rw [hdecomp, hswap]
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add hmain herr

/-- R1: cutting an `Ioc` into `K` consecutive pieces of length at most `h`. -/
theorem sum_Ioc_cut {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b h K : ℕ) (hab : a ≤ b)
    (hK : b ≤ a + K * h) :
    ∑ m ∈ Finset.Ioc a b, f m =
      ∑ i ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m := by
  have key : ∀ j : ℕ, ∑ i ∈ Finset.range j,
      ∑ m ∈ Finset.Ioc (min b (a + i * h)) (min b (a + (i + 1) * h)), f m =
        ∑ m ∈ Finset.Ioc a (min b (a + j * h)), f m := by
    intro j
    induction j with
    | zero => rw [Finset.sum_range_zero, Nat.zero_mul, Nat.add_zero, min_eq_right hab, Finset.Ioc_self, Finset.sum_empty]
    | succ j ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : a ≤ min b (a + j * h) := le_min hab (Nat.le_add_right _ _)
      have h2 : min b (a + j * h) ≤ min b (a + (j + 1) * h) :=
        min_le_min_left _ (by nlinarith)
      exact Finset.sum_Ioc_consecutive f h1 h2
  rw [key K, min_eq_left hK]

theorem lam_nonneg_mono (lam : ℕ → ℝ) (k : ℕ) (h1 : 0 ≤ lam 1)
    (h7 : ∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j ∧ lam j ≤ lam k := by
  have up : ∀ j : ℕ, 1 ≤ j → j ≤ k → 0 ≤ lam j ∧ lam 1 ≤ lam j := by
    intro j hj hjk
    induction j, hj using Nat.le_induction with
    | base => exact ⟨h1, le_rfl⟩
    | succ j hj ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have := h7 j hj (by omega)
      constructor <;> linarith
  have down : ∀ d : ℕ, ∀ j : ℕ, 1 ≤ j → j + d = k → lam j ≤ lam k := by
    intro d
    induction d with
    | zero => intro j _ h; simp at h; rw [h]
    | succ d ih =>
      intro j hj h
      have := h7 j hj (by omega)
      have h0 := (up j hj (by omega)).1
      have := ih (j + 1) (by omega) (by omega)
      linarith
  intro j hj hjk
  obtain ⟨a, b⟩ := up j hj hjk
  exact ⟨a, b, down (k - j) j hj (by omega)⟩

theorem rough_iff {z : ℝ} {m : ℕ} (hm : 2 ≤ m) :
    (m = 1 ∨ z < (m.minFac : ℝ)) ↔ ∀ p ∈ m.primeFactors, z < (p : ℝ) := by
  constructor
  · rintro (h | h)
    · omega
    · intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hd := Nat.dvd_of_mem_primeFactors hp
      have : m.minFac ≤ p := Nat.minFac_le_of_dvd hp'.two_le hd
      have : (m.minFac : ℝ) ≤ p := by exact_mod_cast this
      linarith
  · intro h
    right
    apply h
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩

theorem norm_inv_V_le (k N : ℕ) (hN : 1 ≤ N) (P : Fin k → Finset ℕ)
    (hP : ∀ i, ∀ ℓ ∈ P i, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (N : ℝ) ^ 2) :
    ‖(1 / (((∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)) : ℝ) : ℂ))‖ ≤ (N : ℝ) ^ (2 * k) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hE : ∃ i, P i = ∅
  · obtain ⟨i, hi⟩ := hE
    have : (∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; simp)
    rw [this]; simp
  · push Not at hE
    have hfac : ∀ i, 1 / (N : ℝ) ^ 2 ≤ ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) := by
      intro i
      obtain ⟨ℓ, hℓ⟩ := hE i
      obtain ⟨h1, h2⟩ := hP i ℓ hℓ
      have hl : (0 : ℝ) < ℓ := by exact_mod_cast h1
      calc 1 / (N : ℝ) ^ 2 ≤ 1 / (ℓ : ℝ) := one_div_le_one_div_of_le hl h2
        _ ≤ _ := Finset.single_le_sum (f := fun ℓ : ℕ => (1 : ℝ) / (ℓ : ℝ))
            (fun j _ => by positivity) hℓ
    have hprod : (1 / (N : ℝ) ^ 2) ^ k ≤ ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) := by
      calc (1 / (N : ℝ) ^ 2) ^ k = ∏ _i : Fin k, (1 / (N : ℝ) ^ 2) := by simp
        _ ≤ _ := by
          apply Finset.prod_le_prod₀
          · intro i _; positivity
          · intro i _; exact hfac i
    have hpos : 0 < (1 / (N : ℝ) ^ 2) ^ k := by positivity
    have hVpos : 0 < ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ) := lt_of_lt_of_le hpos hprod
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    calc 1 / (∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ)) ≤ 1 / (1 / (N : ℝ) ^ 2) ^ k :=
          one_div_le_one_div_of_le hpos hprod
      _ = (N : ℝ) ^ (2 * k) := by rw [one_div_pow, one_div_one_div, pow_mul]

theorem norm_cpow_It {m : ℕ} (hm : 0 < m) (t : ℝ) : ‖(m : ℂ) ^ (I * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm]
  simp

theorem norm_nu_cop_le (p q : Prop) [Decidable p] [Decidable q] (m : ℕ) :
    ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) * (if q then (1 : ℂ) else 0)‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖(if p then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)‖ ≤ 1 := by
    split_ifs
    · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp
  have h2 : ‖(if q then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem cpow_It_exp (p : ℕ) (hp : 0 < p) (t : ℝ) :
    Complex.exp ((Real.log (p : ℝ) : ℂ) * (t : ℂ) * Complex.I) = (p : ℂ) ^ (I * (t : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hp.ne')]
  congr 1
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
  ring

/-- Theorem 2.6, verbatim the frozen statement of L-goldbach-kc-target-thm26-bilinear-v2. -/
def Thm26Stmt : Prop :=
  (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    ∀ (C A : ℝ), 0 < C → 0 < A →
      ∃ A₀ A₁ : ℝ, 0 < A₀ ∧ 0 < A₁ ∧ ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
        ∃ B₀ : ℝ, 2 ≤ B₀ ∧
          ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 →
            ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
    let L := Real.log (N : ℝ);
    let z := Real.exp (L ^ ζ);
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
    let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
    let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
    let G := fun (c : ℕ → ℂ) (u : ℕ) => (1 / (V : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ u), c (u / a);
      ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
        η * (N : ℝ) ≤ (M₁ : ℝ) * (M₂ : ℝ) → (M₁ : ℝ) * (M₂ : ℝ) ≤ (N : ℝ) →
        ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ → ∀ c₂ d₂ : ℕ, M₂ ≤ c₂ → d₂ ≤ 2 * M₂ →
          (∀ m ∈ Finset.Ioc a b, ∀ n ∈ Finset.Ioc c₂ d₂, m * n ≤ (1 - η) * N) →
          ∀ α β : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β n‖ ≤ L ^ C) →
            (∀ m, ¬ (a < m ∧ m ≤ b ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) →
            (∀ n, ¬ (c₂ < n ∧ n ≤ d₂ ∧ Nat.Coprime n N) → β n = 0) →
            (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t : ℝ, |t| ≤ L ^ A₁ →
              ∀ u v : ℕ, M₁ ≤ u → v ≤ 2 * M₁ →
                ‖∑ m ∈ Finset.Ioc u v, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ (M₁ : ℝ) * L ^ (-A₁)) →
            (∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
              ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P₀ : ℝ, Real.exp (lam 1) / 2 ≤ P₀ → P₀ ≤ Real.exp (2 * lam 1) →
                ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
                  ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
                    P₀ * L ^ (-A₁)) →
            ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
              ‖∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc c₂ d₂, α m * β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-A)

/-- Corollary 2.8, verbatim the frozen statement of L-goldbach-kc-target-cor28-bilinear. -/
def Cor28Stmt : Prop :=
  (∃ β₀ : ℝ, β₀ < 1 ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∀ (θ₂ ζ ι ϱ : ℝ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ → ζ < 1 → 0 < ι → θ₂ + ι < ϱ → ϱ < 1 - θ₂ →
    ∀ (C A : ℝ), 0 < C → 0 < A →
      ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∃ B₀ : ℝ, 2 ≤ B₀ ∧
        ∀ (δ η : ℝ), 0 < δ → δ ≤ 1 / 2 → 0 < η → η ≤ 1 / 2 → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let L := Real.log (N : ℝ);
    let z := Real.exp (L ^ ζ);
    ∀ lam : ℕ → ℝ, B₀ * Real.log L ≤ lam 1 → lam k ≤ L ^ θ₂ → (∀ i : ℕ, 1 ≤ i → i < k → 7 * lam i ≤ lam (i + 1)) →
    let P := fun i : Fin k => (Finset.Icc 1 N).filter (fun ℓ : ℕ => Nat.Prime ℓ ∧ ¬ (ℓ ∣ N) ∧
      Real.exp (lam ((i : ℕ) + 1)) < (ℓ : ℝ) ∧ (ℓ : ℝ) ≤ Real.exp (2 * lam ((i : ℕ) + 1)));
    let inA := fun a : ℕ => Squarefree a ∧ a.primeFactors.card = k ∧
      ∀ i : Fin k, ((a.primeFactors.filter (fun ℓ => ℓ ∈ P i)).card = 1);
    let V := ∏ i : Fin k, ∑ ℓ ∈ P i, (1 : ℝ) / (ℓ : ℝ);
    let G := fun (c : ℕ → ℂ) (u : ℕ) => (1 / (V : ℂ)) *
      ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ u), c (u / a);
      ∀ M₁ M₂ : ℕ, (N : ℝ) ^ δ ≤ (M₁ : ℝ) → (N : ℝ) ^ δ ≤ (M₂ : ℝ) →
        ∀ a b : ℕ, M₁ ≤ a → b ≤ 2 * M₁ →
          ∀ u v : ℕ, η * (N : ℝ) ≤ (u : ℝ) → (v : ℝ) ≤ (1 - η) * (N : ℝ) →
            ∀ β : ℕ → ℂ, (∀ n, ‖β n‖ ≤ L ^ C) →
              (∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0) →
              ∀ c : ℕ → ℂ, (∀ u, ‖c u‖ ≤ 1) →
                ‖∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
                    (if Nat.Coprime m N then (1 : ℂ) else 0) *
                    ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
                      β n * G c (N - m * n)‖ ≤ C₀ * (N : ℝ) * L ^ (-A)

/-- Condition (d) for the twisted rough Moebius coefficients, from Lemma 2.5. -/
theorem block_cond_d (N a' b' : ℕ) (z L δ A₀ A₁ t Cr : ℝ)
    (h25 : ∀ M₁ : ℝ, (N : ℝ) ^ δ ≤ M₁ → M₁ ≤ (N : ℝ) →
      ∀ u₁ v₁ : ℕ, M₁ < (u₁ : ℝ) → (v₁ : ℝ) ≤ 2 * M₁ → u₁ ≤ v₁ →
        ∀ v σ : ℝ, |v| ≤ (N : ℝ) ^ Cr → 0 ≤ σ → σ ≤ 1 →
          ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ L ^ A₀ → ∀ [NeZero q] (ξ : DirichletCharacter ℂ q),
            ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ u w : ℕ, u ≤ w → M₁ < (u : ℝ) → (w : ℝ) ≤ 2 * M₁ →
              ‖∑ m ∈ (Finset.Icc u w).filter (fun m : ℕ => u₁ ≤ m ∧ m ≤ v₁ ∧ Nat.Coprime m N ∧
                  ∀ p ∈ m.primeFactors, z < (p : ℝ)),
                ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (ξ (m : ZMod q)) *
                  ((m : ℂ) ^ (((-σ : ℝ) : ℂ) + ((v + t : ℝ) : ℂ) * Complex.I))‖ ≤ M₁ * L ^ (-A₁))
    (hL0 : 0 < L) (hδa' : (N : ℝ) ^ δ ≤ a') (ha'N : (a' : ℝ) ≤ N) (hb'2 : b' ≤ 2 * a') (ha1 : 1 ≤ a')
    (ht : |t| ≤ (N : ℝ) ^ Cr) :
    ∀ α : ℕ → ℂ, (α = fun m => if a' < m ∧ m ≤ b' then
        ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) →
        ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤
              (a' : ℝ) * L ^ (-A₁) := by
  intro α hαdef q _ ξ hq t' ht' u₂ v₂ hu₂ hv₂
  have hpos : 0 ≤ (a' : ℝ) * L ^ (-A₁) := mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _)
  rcases le_or_gt v₂ u₂ with hvu | hvu
  · rw [Finset.Ioc_eq_empty_of_le hvu, Finset.sum_empty, norm_zero]; exact hpos
  rcases le_or_gt b' a' with hba | hba
  · rw [Finset.sum_eq_zero, norm_zero]
    · exact hpos
    intro m _
    rw [hαdef]
    simp only
    rw [if_neg (by omega), zero_mul, zero_mul]
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have ha'r : (a' : ℝ) < ((a' + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hb'r : ((b' : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hb'2
  have hu₂r : (a' : ℝ) < ((u₂ + 1 : ℕ) : ℝ) := by
    have : (a' : ℝ) ≤ u₂ := by exact_mod_cast hu₂
    push_cast; linarith
  have hv₂r : ((v₂ : ℕ) : ℝ) ≤ 2 * (a' : ℝ) := by exact_mod_cast hv₂
  have key := h25 (a' : ℝ) hδa' ha'N (a' + 1) b' ha'r hb'r (by omega) t 0 ht le_rfl zero_le_one
    q hq1 hq ξ t' ht' (u₂ + 1) v₂ (by omega) hu₂r hv₂r
  refine le_of_eq_of_le (congrArg norm ?_) key
  rw [Finset.Icc_add_one_left_eq_Ioc, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_Ioc] at hm
  have hm2 : 2 ≤ m := by omega
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hexp : (((-0 : ℝ) : ℂ) + ((t + t' : ℝ) : ℂ) * Complex.I) = Complex.I * (t : ℂ) + Complex.I * (t' : ℂ) := by
    push_cast; ring
  rw [hαdef]
  simp only
  by_cases h1 : a' < m ∧ m ≤ b'
  · rw [if_pos h1]
    by_cases h2 : (m = 1 ∨ z < (m.minFac : ℝ))
    · by_cases h3 : Nat.Coprime m N
      · have hP : a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ) :=
          ⟨by omega, h1.2, h3, (rough_iff hm2).mp h2⟩
        rw [if_pos h2, if_pos h3, if_pos hP, hexp, Complex.cpow_add _ _ hm0]
        ring
      · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
          fun h => h3 h.2.2.1
        rw [if_neg h3, if_neg hP]
        ring
    · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
        fun h => h2 ((rough_iff hm2).mpr h.2.2.2)
      rw [if_neg h2, if_neg hP]
      ring
  · have hP : ¬ (a' + 1 ≤ m ∧ m ≤ b' ∧ Nat.Coprime m N ∧ ∀ p ∈ m.primeFactors, z < (p : ℝ)) :=
      fun h => h1 ⟨by omega, h.2.1⟩
    rw [if_neg h1, if_neg hP]
    ring

/-- Theorem 2.6 applied to one block, with `G` an abstract function. -/
theorem thm26_block (N M₂ a' b' c' d' : ℕ) (z L C B t : ℝ) (A₀ A₁ : ℝ)
    (β : ℕ → ℂ) (G : (ℕ → ℂ) → ℕ → ℂ) (c : ℕ → ℂ)
    (hLC : 1 ≤ L ^ C) (hβ : ∀ n, ‖β n‖ ≤ L ^ C)
    (hβs : ∀ n, ¬ (M₂ < n ∧ n ≤ 2 * M₂ ∧ Nat.Coprime n N) → β n = 0)
    (hc1 : M₂ ≤ c') (hd1 : d' ≤ 2 * M₂)
    (hd : ∀ α : ℕ → ℂ, (α = fun m => if a' < m ∧ m ≤ b' then
        ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
          (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0) →
        ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤ (a' : ℝ) * L ^ (-A₁))
    (hT26 : ∀ α β' : ℕ → ℂ, (∀ m, ‖α m‖ ≤ L ^ C) → (∀ n, ‖β' n‖ ≤ L ^ C) →
        (∀ m, ¬ (a' < m ∧ m ≤ b' ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0) →
        (∀ n, ¬ (c' < n ∧ n ≤ d' ∧ Nat.Coprime n N) → β' n = 0) →
        (∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), (q : ℝ) ≤ L ^ A₀ → ∀ t' : ℝ, |t'| ≤ L ^ A₁ →
          ∀ u₂ v₂ : ℕ, a' ≤ u₂ → v₂ ≤ 2 * a' →
            ‖∑ m ∈ Finset.Ioc u₂ v₂, α m * ξ (m : ZMod q) * ((m : ℂ) ^ (Complex.I * (t' : ℂ)))‖ ≤ (a' : ℝ) * L ^ (-A₁)) →
        ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d', α m * β' n * G c (N - m * n)‖ ≤ B) :
    ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d',
      ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) *
        ((m : ℂ) ^ (Complex.I * (t : ℂ)) * (n : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤ B := by
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℂ, α = fun m => if a' < m ∧ m ≤ b' then
      ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (m : ℂ) ^ (Complex.I * (t : ℂ)) else 0 := ⟨_, rfl⟩
  obtain ⟨β', hβ'def⟩ : ∃ β' : ℕ → ℂ,
      β' = fun n => if c' < n ∧ n ≤ d' then β n * (n : ℂ) ^ (Complex.I * (t : ℂ)) else 0 := ⟨_, rfl⟩
  have hLC0 : (0 : ℝ) ≤ L ^ C := le_trans zero_le_one hLC
  have hαb : ∀ m, ‖α m‖ ≤ L ^ C := by
    intro m
    rw [hαdef]
    simp only
    by_cases hm : a' < m ∧ m ≤ b'
    · rw [if_pos hm, norm_mul, norm_cpow_It (by omega) t, mul_one]
      exact le_trans (norm_nu_cop_le (m = 1 ∨ z < (m.minFac : ℝ)) (Nat.Coprime m N) m) hLC
    · rw [if_neg hm, norm_zero]; exact hLC0
  have hβb : ∀ n, ‖β' n‖ ≤ L ^ C := by
    intro n
    rw [hβ'def]
    simp only
    by_cases hn : c' < n ∧ n ≤ d'
    · rw [if_pos hn, norm_mul, norm_cpow_It (by omega) t, mul_one]; exact hβ n
    · rw [if_neg hn, norm_zero]; exact hLC0
  have hαs : ∀ m, ¬ (a' < m ∧ m ≤ b' ∧ (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m N) → α m = 0 := by
    intro m hm
    rw [hαdef]
    simp only
    by_cases h1 : a' < m ∧ m ≤ b'
    · rw [if_pos h1]
      by_cases h2 : (m = 1 ∨ z < (m.minFac : ℝ))
      · rw [if_pos h2, if_neg (fun h3 => hm ⟨h1.1, h1.2, h2, h3⟩), mul_zero, zero_mul]
      · rw [if_neg h2, zero_mul, zero_mul]
    · rw [if_neg h1]
  have hβs' : ∀ n, ¬ (c' < n ∧ n ≤ d' ∧ Nat.Coprime n N) → β' n = 0 := by
    intro n hn
    rw [hβ'def]
    simp only
    by_cases h1 : c' < n ∧ n ≤ d'
    · rw [if_pos h1]
      have : β n = 0 := hβs n (fun h => hn ⟨h1.1, h1.2, h.2.2⟩)
      rw [this, zero_mul]
    · rw [if_neg h1]
  refine le_of_eq_of_le (congrArg norm ?_) (hT26 α β' hαb hβb hαs hβs' (hd α hαdef))
  apply Finset.sum_congr rfl; intro m hm; apply Finset.sum_congr rfl; intro n hn
  rw [Finset.mem_Ioc] at hm hn
  rw [hαdef, hβ'def]
  simp only
  rw [if_pos hm, if_pos hn]
  ring

set_option maxHeartbeats 1000000 in
theorem cor28_of_thm26 (h : Thm26Stmt) : Cor28Stmt := by
  intro hyp θ₂ ζ ι ϱ hθ0 hθ hθζ hζ hι hϱ1 hϱ2 C A hC hA
  obtain ⟨β₀, hβ₀, hZ⟩ := hyp
  obtain ⟨A₀, A₁, hA₀, hA₁, k₀, hk₀, hk26⟩ :=
    h ⟨β₀, hβ₀, hZ⟩ θ₂ ζ ι ϱ hθ0 hθ hθζ hζ hι hϱ1 hϱ2 C (A + 1) hC (by linarith)
  refine ⟨k₀, hk₀, fun k hk => ?_⟩
  obtain ⟨B₀, hB₀, hB⟩ := hk26 k hk
  refine ⟨max B₀ ((A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6))), le_trans hB₀ (le_max_left _ _), ?_⟩
  intro δ η hδ hδ2 hη hη2
  obtain ⟨C₀, hC₀, N₁, hN₁⟩ := hB δ (η ^ 2 / 2) hδ hδ2 (by positivity) (by nlinarith)
  obtain ⟨N₂, h23⟩ := Conjectures.Goldbach.KcTargetLem23CharacterSumsV2 β₀ hβ₀ hZ A₀ A₁ θ₂ hA₀ hA₁ hθ0 hθ
  obtain ⟨N₃, h25⟩ := Conjectures.Goldbach.KcTargetLem25SmallCharacters β₀ hβ₀ hZ δ (2 * k + 5) A₀ A₁ ζ
    hδ (by positivity) hA₀ hA₁ (by linarith) hζ
  have hev : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ N ∧ 1 ≤ Real.log (N : ℝ) ∧ 16 / η ≤ (N : ℝ) ^ δ ∧
      Real.log (N : ℝ) ^ (C + A) ≤ (1 / 10) * (N : ℝ) ^ (1 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 3, KcLem25.ev_log_ge 1, KcLem25.ev_rpow_ge δ (16 / η) hδ,
      KcLem25.ev_logpow_le (C + A) 1 (1 / 10) one_pos (by norm_num)] with N h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp hev
  set K : ℕ := Nat.ceil (16 / η) with hKdef
  have hK16 : 16 / η ≤ (K : ℝ) := Nat.le_ceil _
  have hKpos : 0 < K := by
    have : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK16
    exact_mod_cast this
  refine ⟨(K : ℝ) ^ 2 * ((4 * k + 14) * C₀ + 1), by positivity, max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro N hN L z lam hlam1 hlamk hlam7 P inA V G M₁ M₂ hM₁ hM₂ a b haM hbM u v hu hv β hβ hβs c hc
  obtain ⟨e1, e2, e3, e4⟩ := hN₄ N (le_trans (le_max_right N₃ N₄) (le_trans (le_max_right _ _) hN))
  set F : ℕ → ℕ → ℂ := fun m n =>
    ((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n)) with hF
  set g : ℕ → ℕ → ℂ := fun m n => if u ≤ m * n ∧ m * n ≤ v then F m n else 0 with hg
  have hS1 : (∑ m ∈ Finset.Ioc a b, (if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
      (if Nat.Coprime m N then (1 : ℂ) else 0) *
      ∑ n ∈ (Finset.Ioc M₂ (2 * M₂)).filter (fun n => Nat.Coprime n N ∧ u ≤ m * n ∧ m * n ≤ v),
        β n * G c (N - m * n)) = ∑ m ∈ Finset.Ioc a b, ∑ n ∈ Finset.Ioc M₂ (2 * M₂), g m n := by
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hcop : Nat.Coprime n N
    · by_cases hin : u ≤ m * n ∧ m * n ≤ v
      · rw [if_pos ⟨hcop, hin⟩]
        simp only [hg, hF, if_pos hin]
      · rw [if_neg (fun h => hin h.2)]
        simp only [hg, if_neg hin]
    · have h0 : β n = 0 := hβs n (fun h => hcop h.2.2)
      rw [if_neg (fun h => hcop h.1)]
      simp only [hg, hF, h0, zero_mul, mul_zero, ite_self]
  have hL1 : 1 ≤ L := e2
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL1
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hlam1' : max B₀ ((A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6))) * Real.log L ≤ lam 1 := hlam1
  have hlam1pos : 0 ≤ lam 1 :=
    le_trans (mul_nonneg (le_trans (by norm_num) (le_trans hB₀ (le_max_left _ _))) hlogL) hlam1'
  have hk1 : 1 ≤ k := le_trans hk₀ hk
  have hmono := lam_nonneg_mono lam k hlam1pos hlam7
  have hPhyp : ∀ (κ : ℕ), 1 ≤ κ → (κ : ℝ) ≤ L ^ A₀ → ∀ [NeZero (N * κ)] (χ : DirichletCharacter ℂ (N * κ)), χ ≠ 1 →
      ∀ t : ℝ, |t| ≤ L ^ A₁ → ∀ P₀ : ℝ, Real.exp (lam 1) / 2 ≤ P₀ → P₀ ≤ Real.exp (2 * lam 1) →
        ∀ u v : ℕ, P₀ ≤ (u : ℝ) → (v : ℝ) < 2 * P₀ →
          ‖∑ p ∈ (Finset.Icc u v).filter Nat.Prime, χ (p : ZMod (N * κ)) * ((p : ℂ) ^ (Complex.I * (t : ℂ)))‖ ≤
            P₀ * L ^ (-A₁) := by
    intro κ hκ hκ' _ χ hχ t ht P₀ hP1 hP2 u' v' hu' hv'
    have hP0 : 0 ≤ P₀ := le_trans (by positivity) hP1
    rcases lt_or_ge v' u' with hvu | huv
    · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty, norm_zero]
      positivity
    have hlamA : (A₁ + 4) / (1 - max ((1 + β₀) / 2) (5 / 6)) * Real.log L ≤ lam 1 :=
      le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogL) hlam1'
    have := h23 N (le_trans (le_max_right N₁ N₂) (le_trans (le_max_left _ _) hN)) e1 (lam 1) hlamA
      (le_trans (hmono k hk1 le_rfl).2.1 hlamk) κ hκ hκ' χ hχ t ht P₀ hP1 hP2 u' v' huv hu' hv'
    refine le_of_eq_of_le ?_ this
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : 0 < p := (Finset.mem_filter.mp hp).2.pos
    rw [cpow_It_exp p hp' t]
  have hB0 : 0 ≤ ((4 * k + 14) * C₀ + 1) * (N : ℝ) * L ^ (-A) := by
    have : 0 ≤ L := le_trans zero_le_one e2
    positivity
  set h₁ : ℕ := (b - a) / K + 1 with hh₁
  set h₂ : ℕ := M₂ / K + 1 with hh₂
  have hblock : ∀ a' b' c' d' : ℕ, M₁ ≤ a' → b' ≤ 2 * M₁ → b' ≤ a' + h₁ → M₂ ≤ c' → d' ≤ 2 * M₂ →
      d' ≤ c' + h₂ → ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d', g m n‖ ≤
        ((4 * k + 14) * C₀ + 1) * (N : ℝ) * L ^ (-A) := by
    intro a' b' c' d' ha1 hb1 hb2 hc1 hd1 hd2
    by_cases hgood : ∃ m ∈ Finset.Ioc a' b', ∃ n ∈ Finset.Ioc c' d', u ≤ m * n ∧ m * n ≤ v
    swap
    · push Not at hgood
      rw [Finset.sum_eq_zero, norm_zero]
      · exact hB0
      intro m hm
      apply Finset.sum_eq_zero
      intro n hn
      simp only [hg]
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact absurd h2 (not_le.mpr (hgood m hm n hn h1))
    obtain ⟨m₀, hm₀, n₀, hn₀, hu₀, hv₀⟩ := hgood
    rw [Finset.mem_Ioc] at hm₀ hn₀
    have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast e1
    have hNpos : (0 : ℝ) < N := by linarith
    have hM₁r : 16 / η ≤ (M₁ : ℝ) := le_trans e3 hM₁
    have hM₂r : 16 / η ≤ (M₂ : ℝ) := le_trans e3 hM₂
    have e16 : η * (16 / η) = 16 := by field_simp
    have hηM₁ : 16 ≤ η * M₁ := by linarith only [mul_le_mul_of_nonneg_left hM₁r hη.le, e16]
    have hηM₂ : 16 ≤ η * M₂ := by linarith only [mul_le_mul_of_nonneg_left hM₂r hη.le, e16]
    have hM₁1 : 1 ≤ M₁ := by
      have : (1 : ℝ) ≤ M₁ := by nlinarith only [hηM₁, hη2, hη, (Nat.cast_nonneg M₁ : (0:ℝ) ≤ M₁)]
      exact_mod_cast this
    have hM₂1 : 1 ≤ M₂ := by
      have : (1 : ℝ) ≤ M₂ := by nlinarith only [hηM₂, hη2, hη, (Nat.cast_nonneg M₂ : (0:ℝ) ≤ M₂)]
      exact_mod_cast this
    have ha'r : (M₁ : ℝ) ≤ a' := by exact_mod_cast ha1
    have hc'r : (M₂ : ℝ) ≤ c' := by exact_mod_cast hc1
    have hKdiv : ∀ x : ℝ, 0 ≤ x → x / K ≤ η * x / 16 := by
      intro x hx
      calc x / K ≤ x / (16 / η) := div_le_div_of_nonneg_left hx (by positivity) hK16
        _ = η * x / 16 := by field_simp
    have hh₁r : (h₁ : ℝ) ≤ η * a' / 8 := by
      have hba : b - a ≤ M₁ := by omega
      have h1 : (((b - a) / K : ℕ) : ℝ) ≤ η * M₁ / 16 :=
        le_trans Nat.cast_div_le (le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hba) (by positivity))
          (hKdiv _ (by positivity)))
      have : (h₁ : ℝ) = (((b - a) / K : ℕ) : ℝ) + 1 := by rw [hh₁]; push_cast; ring
      rw [this]; nlinarith only [h1, hηM₁, ha'r, hη]
    have hh₂r : (h₂ : ℝ) ≤ η * c' / 8 := by
      have h1 : ((M₂ / K : ℕ) : ℝ) ≤ η * M₂ / 16 := le_trans Nat.cast_div_le (hKdiv _ (by positivity))
      have : (h₂ : ℝ) = ((M₂ / K : ℕ) : ℝ) + 1 := by rw [hh₂]; push_cast; ring
      rw [this]; nlinarith only [h1, hηM₂, hc'r, hη]
    have hb'r : (b' : ℝ) ≤ a' * (1 + η / 8) := by
      have : (b' : ℝ) ≤ a' + h₁ := by exact_mod_cast hb2
      linarith only [this, hh₁r]
    have hd'r : (d' : ℝ) ≤ c' * (1 + η / 8) := by
      have : (d' : ℝ) ≤ c' + h₂ := by exact_mod_cast hd2
      linarith only [this, hh₂r]
    have hb'2 : b' ≤ 2 * a' := by omega
    have hd'2 : d' ≤ 2 * c' := by omega
    have hac_lt : a' * c' < v := lt_of_lt_of_le (Nat.mul_lt_mul'' hm₀.1 hn₀.1) hv₀
    have hvN : (v : ℝ) ≤ (1 - η) * N := hv
    have hacN : (a' : ℝ) * c' ≤ N := by
      have : ((a' * c' : ℕ) : ℝ) ≤ v := by exact_mod_cast hac_lt.le
      push_cast at this; linarith only [this, hvN, hη, hNpos, mul_nonneg hη.le hNpos.le]
    have ha'0 : (0 : ℝ) ≤ a' := by positivity
    have hc'0 : (0 : ℝ) ≤ c' := by positivity
    have hsq : (1 + η / 8) ^ 2 ≤ 2 := by nlinarith only [hη, hη2]
    have hm₀n₀ : (u : ℝ) ≤ (b' : ℝ) * d' := by
      have : (u : ℝ) ≤ ((m₀ * n₀ : ℕ) : ℝ) := by exact_mod_cast hu₀
      have h1 : (m₀ : ℝ) ≤ b' := by exact_mod_cast hm₀.2
      have h2 : (n₀ : ℝ) ≤ d' := by exact_mod_cast hn₀.2
      push_cast at this
      have h3 : (m₀ : ℝ) * n₀ ≤ b' * d' := mul_le_mul h1 h2 (by positivity) (by positivity)
      linarith only [this, h3]
    have hbd : (b' : ℝ) * d' ≤ a' * c' * (1 + η / 8) ^ 2 := by
      calc (b' : ℝ) * d' ≤ (a' * (1 + η / 8)) * (c' * (1 + η / 8)) :=
            mul_le_mul hb'r hd'r (by positivity) (by positivity)
        _ = a' * c' * (1 + η / 8) ^ 2 := by ring
    have hηac : η ^ 2 / 2 * N ≤ (a' : ℝ) * c' := by
      have h1 : η * N ≤ (a' : ℝ) * c' * (1 + η / 8) ^ 2 := le_trans hu (le_trans hm₀n₀ hbd)
      have h2 : (a' : ℝ) * c' * (1 + η / 8) ^ 2 ≤ (a' : ℝ) * c' * 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h3 : η * N / 2 * η ≤ η * N / 2 * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hη2]) (by positivity)
      have h4 : η ^ 2 / 2 * N = η * N / 2 * η := by ring
      linarith only [h1, h2, h3, h4]
    have hacv : (a' : ℝ) * c' ≤ (1 - η) * N := by
      have : ((a' * c' : ℕ) : ℝ) ≤ v := by exact_mod_cast hac_lt.le
      push_cast at this; linarith
    have hmnall : ∀ m ∈ Finset.Ioc a' b', ∀ n ∈ Finset.Ioc c' d', (m : ℝ) * n ≤ (1 - η ^ 2 / 2) * N := by
      intro m hm n hn
      rw [Finset.mem_Ioc] at hm hn
      have h1 : (m : ℝ) ≤ b' := by exact_mod_cast hm.2
      have h2 : (n : ℝ) ≤ d' := by exact_mod_cast hn.2
      have h3 : (m : ℝ) * n ≤ b' * d' := mul_le_mul h1 h2 (by positivity) (by positivity)
      have h4 : (1 - η) * (1 + η / 8) ^ 2 ≤ 1 - η ^ 2 / 2 := by nlinarith only [hη, hη2]
      have h5 : (a' : ℝ) * c' * (1 + η / 8) ^ 2 ≤ (1 - η) * N * (1 + η / 8) ^ 2 :=
        mul_le_mul_of_nonneg_right hacv (by positivity)
      have h6 : (1 - η) * N * (1 + η / 8) ^ 2 ≤ (1 - η ^ 2 / 2) * N := by nlinarith only [h4, hNpos]
      linarith only [h3, hbd, h5, h6]
    have ha'N : (a' : ℝ) ≤ N := by
      have : (1 : ℝ) ≤ c' := le_trans (by exact_mod_cast hM₂1) hc'r
      nlinarith only [this, hacN, ha'0]
    have hc'N : (c' : ℝ) ≤ N := by
      have : (1 : ℝ) ≤ a' := le_trans (by exact_mod_cast hM₁1) ha'r
      nlinarith only [this, hacN, hc'0]
    have hδa' : (N : ℝ) ^ δ ≤ a' := le_trans hM₁ ha'r
    have hδc' : (N : ℝ) ^ δ ≤ c' := le_trans hM₂ hc'r
    have hu1 : 1 ≤ u := by
      have : (0 : ℝ) < u := lt_of_lt_of_le (by positivity) hu
      exact_mod_cast this
    have huv : u ≤ v := le_trans hu₀ hv₀
    have hLC : 1 ≤ L ^ C := Real.one_le_rpow hL1 hC.le
    set T : ℝ := (N : ℝ) ^ (2 * k + 5) with hTdef
    have hT1 : 1 ≤ T := one_le_pow₀ (by linarith)
    have hs : ∀ m ∈ Finset.Ioc a' b', 1 ≤ m := fun m hm => by rw [Finset.mem_Ioc] at hm; omega
    have hr : ∀ n ∈ Finset.Ioc c' d', 1 ≤ n := fun n hn => by rw [Finset.mem_Ioc] at hn; omega
    have hD : ∀ m ∈ Finset.Ioc a' b', ∀ n ∈ Finset.Ioc c' d', ‖F m n‖ ≤ L ^ C * (N : ℝ) ^ (2 * k + 1) := by
      have hLC0' : 0 ≤ L ^ C := by positivity
      intro m hm n hn
      have hPb : ∀ i, ∀ ℓ ∈ P i, 1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (N : ℝ) ^ 2 := by
        intro i ℓ hℓ
        have hℓ' := (Finset.mem_filter.mp hℓ).1
        rw [Finset.mem_Icc] at hℓ'
        refine ⟨hℓ'.1, ?_⟩
        have : (ℓ : ℝ) ≤ N := by exact_mod_cast hℓ'.2
        nlinarith only [this, hN3]
      have hV := norm_inv_V_le k N (by omega) P hPb
      have hG : ‖G c (N - m * n)‖ ≤ (N : ℝ) ^ (2 * k) * N := by
        show ‖(1 / (V : ℂ)) * ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ (N - m * n)),
          c ((N - m * n) / a)‖ ≤ _
        rw [norm_mul]
        have hsum : ‖∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ (N - m * n)),
            c ((N - m * n) / a)‖ ≤ N := by
          refine le_trans (norm_sum_le _ _) ?_
          calc _ ≤ ∑ a ∈ (Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ (N - m * n)), (1 : ℝ) :=
                Finset.sum_le_sum (fun a _ => hc _)
            _ = ((Finset.Icc 1 N).filter (fun a => inA a ∧ a ∣ (N - m * n))).card := by simp
            _ ≤ ((Finset.Icc 1 N).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
            _ = N := by simp
        exact mul_le_mul hV hsum (norm_nonneg _) (by positivity)
      have hν := norm_nu_cop_le (m = 1 ∨ z < (m.minFac : ℝ)) (Nat.Coprime m N) m
      show ‖((if m = 1 ∨ z < (m.minFac : ℝ) then ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0) *
        (if Nat.Coprime m N then (1 : ℂ) else 0)) * (β n * G c (N - m * n))‖ ≤ _
      rw [norm_mul, norm_mul (β n)]
      calc _ ≤ 1 * (L ^ C * ((N : ℝ) ^ (2 * k) * N)) :=
            mul_le_mul hν (mul_le_mul (hβ n) hG (norm_nonneg _) hLC0') (by positivity) zero_le_one
        _ = L ^ C * (N : ℝ) ^ (2 * k + 1) := by ring
    have hS : ∀ t : ℝ, |t| ≤ T → ‖∑ m ∈ Finset.Ioc a' b', ∑ n ∈ Finset.Ioc c' d',
        F m n * ((m : ℂ) ^ (I * (t : ℂ)) * (n : ℂ) ^ (I * (t : ℂ)))‖ ≤ C₀ * N * L ^ (-(A + 1)) := by
      intro t ht
      haveI : NeZero N := ⟨by omega⟩
      have hTr : |t| ≤ (N : ℝ) ^ ((2 : ℝ) * k + 5) := by
        refine le_trans ht (le_of_eq ?_)
        rw [hTdef, show (2 : ℝ) * k + 5 = ((2 * k + 5 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact thm26_block N M₂ a' b' c' d' z L C _ t A₀ A₁ β G c hLC hβ hβs hc1 hd1
        (block_cond_d N a' b' z L δ A₀ A₁ t ((2 : ℝ) * k + 5)
          (h25 N (le_trans (le_max_left N₃ N₄) (le_trans (le_max_right _ _) hN)) e1)
          hL0 hδa' ha'N hb'2 (le_trans hM₁1 ha1) hTr)
        (fun α β' h1 h2 h3 h4 h5 => hN₁ N (le_trans (le_max_left N₁ N₂) (le_trans (le_max_left _ _) hN)) lam
          (le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hlogL) hlam1') hlamk hlam7
          a' c' hδa' hδc' hηac hacN a' b' le_rfl hb'2 c' d' le_rfl hd'2 hmnall α β' h1 h2 h3 h4 h5 hPhyp c hc)
    have hBP := block_perron (Finset.Ioc a' b') (Finset.Ioc c' d') F u v hu1 huv T hT1
      (C₀ * N * L ^ (-(A + 1))) (L ^ C * (N : ℝ) ^ (2 * k + 1)) hs hr hS hD
    refine le_trans (le_of_eq_of_le rfl hBP) ?_
    have hLdef : L = Real.log (N : ℝ) := rfl
    have hvN' : (v : ℝ) ≤ N := by linarith only [hvN, mul_nonneg hη.le hNpos.le]
    have hu1r : (1 : ℝ) ≤ u := by exact_mod_cast hu1
    have hlg : Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) ≤ 2 * L := by
      have hden : (1 / 2 : ℝ) ≤ (u : ℝ) - 1 / 2 := by linarith only [hu1r]
      have hnum : (0 : ℝ) < ((v + 1 : ℕ) : ℝ) - 1 / 2 := by
        push_cast; linarith only [(Nat.cast_nonneg v : (0:ℝ) ≤ v)]
      have hr1 : (((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2) ≤ (((v + 1 : ℕ) : ℝ) - 1 / 2) / (1 / 2) :=
        div_le_div_of_nonneg_left hnum.le (by norm_num) hden
      have hr2 : (((v + 1 : ℕ) : ℝ) - 1 / 2) / (1 / 2) ≤ (N : ℝ) ^ 2 := by
        push_cast
        nlinarith only [hvN', hN3]
      rw [hLdef, show (2:ℝ) * Real.log N = Real.log ((N:ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (div_pos hnum (by linarith only [hden])) (le_trans hr1 hr2)
    have hlT : Real.log T = (2 * k + 5 : ℕ) * L := by rw [hTdef, Real.log_pow]
    have hfac : Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2 ≤
        (4 * k + 14) * L := by
      rw [hlT]; push_cast at hlg ⊢
      have e : (4 * (k:ℝ) + 14) * L = 2 * ((2 * k + 5) * L) + 2 * L + 2 * L := by ring
      linarith only [hlg, hL1, e]
    have hLA : L * L ^ (-(A + 1)) = L ^ (-A) := by
      rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub_one hL0.ne']
      field_simp
    have hLA0 : 0 < L ^ (-A) := Real.rpow_pos_of_pos hL0 _
    have hB1 : 0 ≤ C₀ * N * L ^ (-(A + 1)) := by positivity
    have term1 : (Real.log ((((v + 1 : ℕ) : ℝ) - 1 / 2) / ((u : ℝ) - 1 / 2)) + 2 * Real.log T + 2) *
        (C₀ * N * L ^ (-(A + 1))) ≤ (4 * k + 14) * C₀ * N * L ^ (-A) := by
      calc _ ≤ ((4 * k + 14) * L) * (C₀ * N * L ^ (-(A + 1))) := mul_le_mul_of_nonneg_right hfac hB1
        _ = (4 * k + 14) * C₀ * N * (L * L ^ (-(A + 1))) := by ring
        _ = _ := by rw [hLA]
    have hcard1 : ((Finset.Ioc a' b').card : ℝ) ≤ N := by
      rw [Nat.card_Ioc]
      have : b' - a' ≤ a' := by omega
      have : ((b' - a' : ℕ) : ℝ) ≤ a' := by exact_mod_cast this
      linarith only [this, ha'N]
    have hcard2 : ((Finset.Ioc c' d').card : ℝ) ≤ N := by
      rw [Nat.card_Ioc]
      have : d' - c' ≤ c' := by omega
      have : ((d' - c' : ℕ) : ℝ) ≤ c' := by exact_mod_cast this
      linarith only [this, hc'N]
    have hLC0 : 0 ≤ L ^ C := by positivity
    have hNk : 0 < (N : ℝ) ^ (2 * k + 4) := by positivity
    have term2 : ((Finset.Ioc a' b').card : ℝ) * ((Finset.Ioc c' d').card : ℝ) *
        (L ^ C * (N : ℝ) ^ (2 * k + 1)) * (4 * v + 6) / T ≤ (N : ℝ) * L ^ (-A) := by
      have hnum : ((Finset.Ioc a' b').card : ℝ) * ((Finset.Ioc c' d').card : ℝ) *
          (L ^ C * (N : ℝ) ^ (2 * k + 1)) * (4 * v + 6) ≤ (N : ℝ) * N * (L ^ C * (N : ℝ) ^ (2 * k + 1)) * (10 * N) := by
        have h10 : (4 * (v : ℝ) + 6) ≤ 10 * N := by linarith only [hvN', hN3]
        have hc1 : (0 : ℝ) ≤ (Finset.Ioc a' b').card := by positivity
        have hc2 : (0 : ℝ) ≤ (Finset.Ioc c' d').card := by positivity
        have hD0 : 0 ≤ L ^ C * (N : ℝ) ^ (2 * k + 1) := by positivity
        apply mul_le_mul _ h10 (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_right _ hD0
        exact mul_le_mul hcard1 hcard2 hc2 hNpos.le
      have hTe : T = (N : ℝ) ^ (2 * k + 4) * N := by rw [hTdef]; ring
      have hnum2 : (N : ℝ) * N * (L ^ C * (N : ℝ) ^ (2 * k + 1)) * (10 * N) = (10 * L ^ C) * (N : ℝ) ^ (2 * k + 4) := by ring
      have he4 : L ^ C * L ^ A ≤ (1 / 10) * N := by
        rw [← Real.rpow_add hL0]; have := e4; rw [Real.rpow_one] at this; exact this
      have hLAinv : L ^ (-A) = (L ^ A)⁻¹ := Real.rpow_neg hL0.le A
      have hLApos : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
      rw [div_le_iff₀ (by positivity), hTe, hLAinv]
      calc _ ≤ (10 * L ^ C) * (N : ℝ) ^ (2 * k + 4) := by rw [← hnum2]; exact hnum
        _ ≤ N * (L ^ A)⁻¹ * ((N : ℝ) ^ (2 * k + 4) * N) := by
          rw [show N * (L ^ A)⁻¹ * ((N : ℝ) ^ (2 * k + 4) * N) = ((N : ℝ) * N / L ^ A) * (N : ℝ) ^ (2 * k + 4) by
            field_simp]
          apply mul_le_mul_of_nonneg_right _ hNk.le
          rw [le_div_iff₀ hLApos]
          nlinarith only [he4, hN3, hLC0, hLApos]
    calc _ ≤ (4 * k + 14) * C₀ * N * L ^ (-A) + (N : ℝ) * L ^ (-A) := add_le_add term1 term2
      _ = _ := by ring
  rw [hS1]
  rcases lt_or_ge b a with hba | hab
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  have hcut1 : b ≤ a + K * h₁ := by
    have := Nat.lt_mul_div_succ (b - a) hKpos
    rw [hh₁]; omega
  have hcut2 : 2 * M₂ ≤ M₂ + K * h₂ := by
    have := Nat.lt_mul_div_succ M₂ hKpos
    rw [hh₂]; omega
  rw [sum_Ioc_cut _ a b h₁ K hab hcut1]
  have hinner : ∀ m, ∑ n ∈ Finset.Ioc M₂ (2 * M₂), g m n = ∑ j ∈ Finset.range K,
      ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun m => sum_Ioc_cut (g m) M₂ (2 * M₂) h₂ K (by omega) hcut2
  simp_rw [hinner]
  have hswap : ∀ i ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n =
      ∑ j ∈ Finset.range K, ∑ m ∈ Finset.Ioc (min b (a + i * h₁)) (min b (a + (i + 1) * h₁)),
      ∑ n ∈ Finset.Ioc (min (2 * M₂) (M₂ + j * h₂)) (min (2 * M₂) (M₂ + (j + 1) * h₂)), g m n :=
    fun i _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap]
  have hpiece : ∀ (lo hi h i : ℕ), lo ≤ hi → lo ≤ min hi (lo + i * h) ∧ min hi (lo + (i + 1) * h) ≤ hi ∧
      min hi (lo + (i + 1) * h) ≤ min hi (lo + i * h) + h := by
    intro lo hi h i hlh
    refine ⟨le_min hlh (Nat.le_add_right _ _), min_le_left _ _, ?_⟩
    rcases le_total hi (lo + i * h) with h1 | h1
    · rw [min_eq_left h1]; omega
    · rw [min_eq_right h1]
      have : min hi (lo + (i + 1) * h) ≤ lo + (i + 1) * h := min_le_right _ _
      have e : lo + (i + 1) * h = lo + i * h + h := by ring
      omega
  calc _ ≤ ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, ((4 * k + 14) * C₀ + 1) * (N : ℝ) * L ^ (-A) := by
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
        obtain ⟨p1, p2, p3⟩ := hpiece a b h₁ i hab
        obtain ⟨q1, q2, q3⟩ := hpiece M₂ (2 * M₂) h₂ j (by omega)
        exact hblock _ _ _ _ (le_trans haM p1) (le_trans p2 hbM) p3 q1 q2 q3
    _ = (K : ℝ) ^ 2 * ((4 * k + 14) * C₀ + 1) * (N : ℝ) * L ^ (-A) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := le_of_eq (by ring)

end KcCor28
