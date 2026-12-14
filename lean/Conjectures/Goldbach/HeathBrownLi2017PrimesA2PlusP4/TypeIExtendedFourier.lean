import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.TypeIExtended

open scoped BigOperators

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

/-!
# Extended Type I Assembly for Box Primes

This module assembles the dyadic reciprocity L2 bound `halfRoot_expSum_l2_bound` from
`TypeIExtended.lean` with the 3-fold discrete box convolution `boxConv3` to prove
`boxPrimeCount_typeI_extended`: summed Type I error over `oddSqfModuli D` for all
`D <= floor(X^(56/100))` is at most `X^(74/100)` for all sufficiently large `X`.
-/

section ElementaryDivisorSums

/-- Elementary harmonic sum bound `sum_{n=1}^M 1/n <= log M + 1`. -/
lemma sum_inv_Icc_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    (∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)) ≤ Real.log (M : ℝ) + 1 := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    have hm1 : 1 ≤ m := by omega
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hih := ih hm1
    have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsub : Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) =
          -Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        rw [Real.log_div hm_pos.ne' hm1_pos.ne']; ring
      rw [hsub]
      have hle := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      have h1 : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Elementary bound `sum_{h=1}^M tau(h) / h <= (log M + 1)^2`. -/
lemma sum_tau_div_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ h ∈ Finset.Icc 1 M, ((Nat.divisors h).card : ℝ) / (h : ℝ)) ≤
      (Real.log (M : ℝ) + 1) ^ 2 := by
  have h1 : (∑ h ∈ Finset.Icc 1 M, ((Nat.divisors h).card : ℝ) / (h : ℝ)) =
      ∑ h ∈ Finset.Icc 1 M, ∑ a ∈ Nat.divisors h, (1 : ℝ) / (h : ℝ) := by
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.sum_const, nsmul_eq_mul]; ring
  rw [h1]
  have h2 : (∑ h ∈ Finset.Icc 1 M, ∑ _a ∈ Nat.divisors h, (1 : ℝ) / (h : ℝ)) =
      ∑ p ∈ (Finset.Icc 1 M).sigma (fun h => Nat.divisors h), (1 : ℝ) / (p.1 : ℝ) := by
    rw [Finset.sum_sigma]
  rw [h2]
  have hsq : (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 =
      ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    push_cast; ring
  have hle_prod : (∑ p ∈ (Finset.Icc 1 M).sigma (fun h => Nat.divisors h), (1 : ℝ) / (p.1 : ℝ)) ≤
      ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) := by
    let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hmaps : ∀ p ∈ (Finset.Icc 1 M).sigma (fun h => Nat.divisors h),
        f p ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := by
      intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hh, ha⟩
      rw [Finset.mem_Icc] at hh
      rcases Nat.mem_divisors.mp ha with ⟨hdvd, _⟩
      have ha1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have haM : p.2 ≤ M := (Nat.le_of_dvd (by omega) hdvd).trans hh.2
      have hb1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hbM : p.1 / p.2 ≤ M := (Nat.div_le_self p.1 p.2).trans hh.2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, haM⟩, Finset.mem_Icc.mpr ⟨hb1, hbM⟩⟩
    have hinj : Set.InjOn f (((Finset.Icc 1 M).sigma (fun h => Nat.divisors h) : Finset _) : Set _) := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, ha₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, ha₂⟩
      have hd₁ : p₁.2 ∣ p₁.1 := (Nat.mem_divisors.mp ha₁).1
      have hd₂ : p₂.2 ∣ p₂.1 := (Nat.mem_divisors.mp ha₂).1
      have hfst : p₁.2 = p₂.2 := congrArg Prod.fst heq
      have hsnd : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Prod.snd heq
      have h1eq : p₁.1 = p₂.1 := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hsnd, hfst]
      cases p₁; cases p₂; simp only at hfst h1eq; subst hfst; subst h1eq; rfl
    calc (∑ p ∈ (Finset.Icc 1 M).sigma (fun h => Nat.divisors h), (1 : ℝ) / (p.1 : ℝ))
        = ∑ p ∈ (Finset.Icc 1 M).sigma (fun h => Nat.divisors h),
            (1 : ℝ) / (((f p).1 * (f p).2 : ℕ) : ℝ) := by
          apply Finset.sum_congr rfl; intro p hp
          have hdvd : p.2 ∣ p.1 := (Nat.mem_divisors.mp (Finset.mem_sigma.mp hp).2).1
          dsimp only [f]; rw [Nat.mul_div_cancel' hdvd]
      _ = ∑ ab ∈ ((Finset.Icc 1 M).sigma (fun h => Nat.divisors h)).image f,
            (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) :=
          (Finset.sum_image (f := fun ab : ℕ × ℕ => (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ ab ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, (1 : ℝ) / ((ab.1 * ab.2 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ => by positivity)
  have hlog := sum_inv_Icc_le_log_add_one hM
  have hsum_nn : 0 ≤ ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  calc _ ≤ (∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ)) ^ 2 := by rw [hsq]; exact hle_prod
    _ ≤ (Real.log (M : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hsum_nn hlog 2

/-- Elementary bound `sum_{h=1}^M tau(h) <= M * (log M + 1)`. -/
lemma sum_tau_le {M : ℕ} (hM : 1 ≤ M) :
    (∑ h ∈ Finset.Icc 1 M, ((Nat.divisors h).card : ℝ)) ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) := by
  have h1 : (∑ h ∈ Finset.Icc 1 M, ((Nat.divisors h).card : ℝ)) =
      ∑ h ∈ Finset.Icc 1 M, ∑ _a ∈ Nat.divisors h, (1 : ℝ) := by
    apply Finset.sum_congr rfl; intro h _; simp
  rw [h1]
  have h2 : (∑ h ∈ Finset.Icc 1 M, ∑ _a ∈ Nat.divisors h, (1 : ℝ)) =
      ∑ a ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun h => a ∣ h)).card : ℝ) := by
    have hsw : (∑ h ∈ Finset.Icc 1 M, ∑ _a ∈ Nat.divisors h, (1 : ℝ)) =
        ∑ h ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 M, if a ∣ h then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl; intro h hh
      rw [Finset.mem_Icc] at hh
      rw [← Finset.sum_filter]
      congr 1; ext a
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hdvd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (by omega), (Nat.le_of_dvd (by omega) hdvd).trans hh.2⟩, hdvd⟩
      · rintro ⟨_, hdvd⟩; exact ⟨hdvd, by omega⟩
    rw [hsw, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_filter]; simp
  rw [h2]
  have hcard : ∀ a ∈ Finset.Icc 1 M,
      (((Finset.Icc 1 M).filter (fun h => a ∣ h)).card : ℝ) ≤ (M : ℝ) / (a : ℝ) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have hsub : ((Finset.Icc 1 M).filter (fun h => a ∣ h)).image (fun h => h / a) ⊆
        Finset.Icc 1 (M / a) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨h, hh, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hh.2) (by omega), Nat.div_le_div_right hh.1.2⟩
    have hinj : Set.InjOn (fun h => h / a) (((Finset.Icc 1 M).filter (fun h => a ∣ h) : Finset _) : Set _) := by
      intro h₁ hh₁ h₂ hh₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hh₁ hh₂
      dsimp only at heq
      rw [← Nat.mul_div_cancel' hh₁.2, ← Nat.mul_div_cancel' hh₂.2, heq]
    have hcn : ((Finset.Icc 1 M).filter (fun h => a ∣ h)).card ≤ M / a := by
      calc _ = (((Finset.Icc 1 M).filter (fun h => a ∣ h)).image (fun h => h / a)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (M / a)).card := Finset.card_le_card hsub
        _ = M / a := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
    have hmul : ((M / a : ℕ) : ℝ) * (a : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self M a
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
    calc (((Finset.Icc 1 M).filter (fun h => a ∣ h)).card : ℝ) ≤ ((M / a : ℕ) : ℝ) := by exact_mod_cast hcn
      _ ≤ (M : ℝ) / (a : ℝ) := (le_div_iff₀ ha_pos).mpr hmul
  calc (∑ a ∈ Finset.Icc 1 M, (((Finset.Icc 1 M).filter (fun h => a ∣ h)).card : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) / (a : ℝ) := Finset.sum_le_sum hcard
    _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 : ℝ) / (a : ℝ) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _; ring
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (sum_inv_Icc_le_log_add_one hM) (Nat.cast_nonneg M)

/-- Elementary telescoping tail bound `sum_{h = H+1}^M 1/h^2 <= 1/H`. -/
lemma fourier_sum_inv_sq_tail_le {H M : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 2)) ≤ 1 / (H : ℝ) := by
  by_cases hHM : M ≤ H
  · have hemp : Finset.Icc (H + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  push_neg at hHM
  have hterm : ∀ h ∈ Finset.Icc (H + 1) M,
      (1 : ℝ) / ((h : ℝ) ^ 2) ≤ (1 : ℝ) / ((h - 1 : ℕ) : ℝ) - (1 : ℝ) / (h : ℝ) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    have hh1 : 1 ≤ h - 1 := by omega
    have ha : (0 : ℝ) < ((h - 1 : ℕ) : ℝ) := by exact_mod_cast hh1
    have hb : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hdiff : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      have : h - 1 + 1 = h := by omega
      have hcast : ((h - 1 : ℕ) : ℝ) + 1 = (h : ℝ) := by exact_mod_cast this
      linarith
    rw [hdiff]
    rw [div_sub_div _ _ (by linarith) hb.ne']
    have hnum : 1 * (h : ℝ) - ((h : ℝ) - 1) * 1 = 1 := by ring
    rw [hnum]
    exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have htele : ∀ n : ℕ, H ≤ n →
      (∑ h ∈ Finset.Icc (H + 1) n, ((1 : ℝ) / ((h - 1 : ℕ) : ℝ) - (1 : ℝ) / (h : ℝ))) =
        1 / (H : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    induction n with
    | zero => omega
    | succ k ih =>
      by_cases hk : k < H
      · have hkH : k + 1 = H := by omega
        rw [hkH, Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
      have hkH : H ≤ k := by omega
      have hIcc : Finset.Icc (H + 1) (k + 1) = insert (k + 1) (Finset.Icc (H + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc (H + 1) k := by simp
      rw [hIcc, Finset.sum_insert hnot, ih hkH]
      simp only [Nat.add_sub_cancel]; ring
  calc (∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 2))
      ≤ ∑ h ∈ Finset.Icc (H + 1) M, ((1 : ℝ) / ((h - 1 : ℕ) : ℝ) - (1 : ℝ) / (h : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 1 / (H : ℝ) - 1 / (M : ℝ) := htele M (le_of_lt hHM)
    _ ≤ 1 / (H : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]

/-- Elementary tail bound `sum_{h = H+1}^M 1/h^3 <= 1/H^2`. -/
lemma sum_inv_cube_tail_le {H M : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 3)) ≤ 1 / ((H : ℝ) ^ 2) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  calc (∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 3))
      ≤ ∑ h ∈ Finset.Icc (H + 1) M, (1 / (H : ℝ)) * ((1 : ℝ) / ((h : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum; intro h hh
        rw [Finset.mem_Icc] at hh
        have hh_ge : (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast (by omega : H ≤ h)
        have hh_pos : (0 : ℝ) < (h : ℝ) := lt_of_lt_of_le hH_pos hh_ge
        have h1 : (1 : ℝ) / ((h : ℝ) ^ 3) = (1 / (h : ℝ)) * ((1 : ℝ) / ((h : ℝ) ^ 2)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) hH_pos hh_ge) (by positivity)
    _ = (1 / (H : ℝ)) * ∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / (H : ℝ)) * (1 / (H : ℝ)) :=
          mul_le_mul_of_nonneg_left (fourier_sum_inv_sq_tail_le hH) (by positivity)
    _ = 1 / ((H : ℝ) ^ 2) := by ring

/-- Weighted `sqrt(tau(h))` tail bound: `sum_{h=H+1}^M sqrt(tau(h)) / h^(3/2) <= (log M + 1) / sqrt H`. -/
lemma sum_sqrt_tau_div_h32_tail_le {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M) :
    (∑ h ∈ Finset.Icc (H + 1) M, Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) ≤
      (Real.log (M : ℝ) + 1) / Real.sqrt (H : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (H + 1) M)
    (fun h => (1 : ℝ) / (h : ℝ))
    (fun h => Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))
  have hrew : (∑ h ∈ Finset.Icc (H + 1) M,
      ((1 : ℝ) / (h : ℝ)) * (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))) =
      ∑ h ∈ Finset.Icc (H + 1) M, Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)) := by
    apply Finset.sum_congr rfl; intro h _; ring
  rw [hrew] at hcs
  have hs1 : (∑ h ∈ Finset.Icc (H + 1) M, ((1 : ℝ) / (h : ℝ)) ^ 2) ≤ 1 / (H : ℝ) := by
    have heq : (∑ h ∈ Finset.Icc (H + 1) M, ((1 : ℝ) / (h : ℝ)) ^ 2) =
        ∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl; intro h _; ring
    rw [heq]; exact fourier_sum_inv_sq_tail_le hH
  have hs2 : (∑ h ∈ Finset.Icc (H + 1) M, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) ≤
      (Real.log (M : ℝ) + 1) ^ 2 := by
    have heq : (∑ h ∈ Finset.Icc (H + 1) M, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) =
        ∑ h ∈ Finset.Icc (H + 1) M, ((Nat.divisors h).card : ℝ) / (h : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
      (fun _ _ _ => by positivity)).trans (sum_tau_div_le hM)
  have hsq_le : (∑ h ∈ Finset.Icc (H + 1) M,
      Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) ^ 2 ≤
      ((Real.log (M : ℝ) + 1) / Real.sqrt (H : ℝ)) ^ 2 := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hrhs : (1 / (H : ℝ)) * (Real.log (M : ℝ) + 1) ^ 2 =
        ((Real.log (M : ℝ) + 1) / Real.sqrt (H : ℝ)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hH_pos.le]; ring
    rw [← hrhs]
    exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hlog_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ)); linarith
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc (H + 1) M,
      Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [sq_nonneg ((∑ h ∈ Finset.Icc (H + 1) M,
      Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) -
      (Real.log (M : ℝ) + 1) / Real.sqrt (H : ℝ)),
    show (0 : ℝ) ≤ (Real.log (M : ℝ) + 1) / Real.sqrt (H : ℝ) by positivity]

/-- Weighted `sqrt(tau(h))` tail bound: `sum_{h=H+1}^M sqrt(tau(h)) / h^2 <= (log M + 1) / H`. -/
lemma sum_sqrt_tau_div_h2_tail_le {H M : ℕ} (hH : 1 ≤ H) (hM : 1 ≤ M) :
    (∑ h ∈ Finset.Icc (H + 1) M, Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) ^ 2)) ≤
      (Real.log (M : ℝ) + 1) / (H : ℝ) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc (H + 1) M)
    (fun h => (1 : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ)))
    (fun h => Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))
  have hrew : (∑ h ∈ Finset.Icc (H + 1) M,
      ((1 : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) *
      (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))) =
      ∑ h ∈ Finset.Icc (H + 1) M, Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) ^ 2) := by
    apply Finset.sum_congr rfl; intro h hh
    rw [Finset.mem_Icc] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hsq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) := Real.mul_self_sqrt hh_pos.le
    calc ((1 : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) *
          (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))
        = Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) * (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ))) := by ring
      _ = Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) ^ 2) := by rw [hsq]; ring
  rw [hrew] at hcs
  have hs1 : (∑ h ∈ Finset.Icc (H + 1) M, ((1 : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) ^ 2) ≤ 1 / ((H : ℝ) ^ 2) := by
    have heq : (∑ h ∈ Finset.Icc (H + 1) M, ((1 : ℝ) / ((h : ℝ) * Real.sqrt (h : ℝ))) ^ 2) =
        ∑ h ∈ Finset.Icc (H + 1) M, (1 : ℝ) / ((h : ℝ) ^ 3) := by
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
    rw [heq]; exact sum_inv_cube_tail_le hH
  have hs2 : (∑ h ∈ Finset.Icc (H + 1) M, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) ≤
      (Real.log (M : ℝ) + 1) ^ 2 := by
    have heq : (∑ h ∈ Finset.Icc (H + 1) M, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) =
        ∑ h ∈ Finset.Icc (H + 1) M, ((Nat.divisors h).card : ℝ) / (h : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
      (fun _ _ _ => by positivity)).trans (sum_tau_div_le hM)
  have hsq_le : (∑ h ∈ Finset.Icc (H + 1) M,
      Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) ^ 2)) ^ 2 ≤
      ((Real.log (M : ℝ) + 1) / (H : ℝ)) ^ 2 := by
    have hrhs : (1 / ((H : ℝ) ^ 2)) * (Real.log (M : ℝ) + 1) ^ 2 =
        ((Real.log (M : ℝ) + 1) / (H : ℝ)) ^ 2 := by ring
    rw [← hrhs]
    exact hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
  have hlog_nn : 0 ≤ Real.log (M : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hM : (1 : ℝ) ≤ (M : ℝ)); linarith
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc (H + 1) M,
      Real.sqrt ((Nat.divisors h).card : ℝ) / ((h : ℝ) ^ 2) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith [show (0 : ℝ) ≤ (Real.log (M : ℝ) + 1) / (H : ℝ) by positivity]

/-- Low-frequency bound `sum_{h=1}^H sqrt(tau(h)) / h <= (log H + 1)^2`. -/
lemma sum_sqrt_tau_div_h_le {H : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) / (h : ℝ)) ≤
      (Real.log (H : ℝ) + 1) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 H)
    (fun h => (1 : ℝ) / Real.sqrt (h : ℝ))
    (fun h => Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))
  have hrew : (∑ h ∈ Finset.Icc 1 H,
      ((1 : ℝ) / Real.sqrt (h : ℝ)) * (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))) =
      ∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) / (h : ℝ) := by
    apply Finset.sum_congr rfl; intro h hh
    rw [Finset.mem_Icc] at hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh.1
    have hsq : Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ) = (h : ℝ) := Real.mul_self_sqrt hh_pos.le
    calc ((1 : ℝ) / Real.sqrt (h : ℝ)) * (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ))
        = Real.sqrt ((Nat.divisors h).card : ℝ) / (Real.sqrt (h : ℝ) * Real.sqrt (h : ℝ)) := by ring
      _ = Real.sqrt ((Nat.divisors h).card : ℝ) / (h : ℝ) := by rw [hsq]
  rw [hrew] at hcs
  have hs1 : (∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / Real.sqrt (h : ℝ)) ^ 2) ≤ Real.log (H : ℝ) + 1 := by
    have heq : (∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / Real.sqrt (h : ℝ)) ^ 2) =
        ∑ h ∈ Finset.Icc 1 H, (1 : ℝ) / (h : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]; exact sum_inv_Icc_le_log_add_one hH
  have hs2 : (∑ h ∈ Finset.Icc 1 H, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) ≤
      (Real.log (H : ℝ) + 1) ^ 2 := by
    have heq : (∑ h ∈ Finset.Icc 1 H, (Real.sqrt ((Nat.divisors h).card : ℝ) / Real.sqrt (h : ℝ)) ^ 2) =
        ∑ h ∈ Finset.Icc 1 H, ((Nat.divisors h).card : ℝ) / (h : ℝ) := by
      apply Finset.sum_congr rfl; intro h _
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [heq]; exact sum_tau_div_le hH
  have hlog_ge1 : 1 ≤ Real.log (H : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ)); linarith
  have hsq_le : (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) / (h : ℝ)) ^ 2 ≤
      ((Real.log (H : ℝ) + 1) ^ 2) ^ 2 := by
    have hpow : (Real.log (H : ℝ) + 1) * (Real.log (H : ℝ) + 1) ^ 2 ≤ ((Real.log (H : ℝ) + 1) ^ 2) ^ 2 := by
      nlinarith
    exact (hcs.trans (mul_le_mul hs1 hs2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by linarith))).trans hpow
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) / (h : ℝ) :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  nlinarith

/-- Low-frequency bound `sum_{h=1}^H sqrt(tau(h)) <= H * (log H + 1)`. -/
lemma sum_sqrt_tau_le {H : ℕ} (hH : 1 ≤ H) :
    (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ)) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 H)
    (fun _ => (1 : ℝ)) (fun h => Real.sqrt ((Nat.divisors h).card : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc,
    Nat.add_sub_cancel] at hcs
  have hs2 : (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) ^ 2) ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) := by
    have heq : (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) ^ 2) =
        ∑ h ∈ Finset.Icc 1 H, ((Nat.divisors h).card : ℝ) := by
      apply Finset.sum_congr rfl; intro h _; exact Real.sq_sqrt (Nat.cast_nonneg _)
    rw [heq]; exact sum_tau_le hH
  have hlog_ge1 : 1 ≤ Real.log (H : ℝ) + 1 := by
    have := Real.log_nonneg (by exact_mod_cast hH : (1 : ℝ) ≤ (H : ℝ)); linarith
  have hsq_le : (∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ)) ^ 2 ≤
      ((H : ℝ) * (Real.log (H : ℝ) + 1)) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg H))
    have h2 : (H : ℝ) * ((H : ℝ) * (Real.log (H : ℝ) + 1)) ≤ ((H : ℝ) * (Real.log (H : ℝ) + 1)) ^ 2 := by
      nlinarith [sq_nonneg (H : ℝ)]
    exact h1.trans h2
  have hsum_nn : 0 ≤ ∑ h ∈ Finset.Icc 1 H, Real.sqrt ((Nat.divisors h).card : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have hrhs_nn : 0 ≤ (H : ℝ) * (Real.log (H : ℝ) + 1) := mul_nonneg (Nat.cast_nonneg H) (by linarith)
  nlinarith

end ElementaryDivisorSums

section SmoothCongruenceFourier

/-- Cardinality of `negOneSqRoots d` equals `rho d`. -/
lemma card_negOneSqRoots_eq_rho (d : ℕ) : (negOneSqRoots d).card = rho d := by
  by_cases hd0 : d = 0
  · subst hd0; simp [negOneSqRoots, rho_zero]
  have : NeZero d := ⟨hd0⟩
  rw [rho_eq_card]
  refine Finset.card_bij (fun (ν : ℕ) _ => (ν : ZMod d)) ?_ ?_ ?_
  · intro ν hν
    rcases mem_negOneSqRoots_iff.mp hν with ⟨_, hdvd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : (((ν : ℤ) ^ 2 + 1 : ℤ) : ZMod d) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mpr hdvd
    push_cast at h1; exact h1
  · intro ν₁ hν₁ ν₂ hν₂ heq
    have hlt₁ : ν₁ < d := (mem_negOneSqRoots_iff.mp hν₁).1
    have hlt₂ : ν₂ < d := (mem_negOneSqRoots_iff.mp hν₂).1
    have h1 := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at h1
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
    rw [mem_negOneSqRoots_iff]
    refine ⟨u.val_lt, ?_⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]; exact hu

/-- For odd `d >= 1` and `Coprime p d`, `countEvenCong (p^2) d K` splits disjointly over
    `ν ∈ negOneSqRoots d` into counts of `k ∈ [1, K]` with `d | k - halfRoot d ν * p^2`. -/
lemma countEvenCong_sq_eq_sum_halfRoot {p d K : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (hcop : Nat.Coprime p d) :
    countEvenCong (p ^ 2) d K =
      ∑ ν ∈ negOneSqRoots d,
        ((Finset.Icc 1 K).filter (fun (k : ℕ) =>
          (d : ℤ) ∣ (k : ℤ) - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ))).card := by
  unfold countEvenCong
  rw [← Finset.card_biUnion]
  · congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, mem_negOneSqRoots_iff]
    constructor
    · rintro ⟨hk, hdvd⟩
      have hcop2 : Nat.Coprime (p ^ 2) d := hcop.pow_left 2
      have hcopZ : IsCoprime ((p ^ 2 : ℕ) : ℤ) (d : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact hcop2
      rcases hcopZ with ⟨u, v, huv⟩
      -- `u * p^2 ≡ 1 (mod d)`, so `ν := (2 * k * u) mod d` satisfies `2*k ≡ ν * p^2 (mod d)`
      set νz : ℤ := (2 * (k : ℤ) * u) % (d : ℤ)
      have hd_posZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
      have hνz_nn : 0 ≤ νz := Int.emod_nonneg _ hd_posZ.ne'
      have hνz_lt : νz < (d : ℤ) := Int.emod_lt_of_pos _ hd_posZ
      set ν : ℕ := νz.toNat
      have hν_cast : (ν : ℤ) = νz := Int.toNat_of_nonneg hνz_nn
      have hν_lt : ν < d := by omega
      have hcong_2k : (d : ℤ) ∣ 2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        have h1 : (d : ℤ) ∣ 2 * (k : ℤ) * u - (ν : ℤ) := by
          rw [hν_cast]
          exact ⟨(2 * (k : ℤ) * u) / (d : ℤ), by linarith [Int.mul_ediv_add_emod (2 * (k : ℤ) * u) (d : ℤ)]⟩
        have h2 : (d : ℤ) ∣ (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ) := dvd_mul_of_dvd_left h1 _
        have h3 : (2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) -
            (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ) = (d : ℤ) * (2 * (k : ℤ) * v) := by
          have : u * ((p ^ 2 : ℕ) : ℤ) = 1 - (d : ℤ) * v := by linarith
          calc (2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) -
                (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ)
              = 2 * (k : ℤ) * (1 - u * ((p ^ 2 : ℕ) : ℤ)) := by ring
            _ = (d : ℤ) * (2 * (k : ℤ) * v) := by rw [this]; ring
        have h4 : (d : ℤ) ∣ (2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) -
            (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ) := ⟨2 * (k : ℤ) * v, h3⟩
        have heq : 2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) =
            ((2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) -
              (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ)) +
            (2 * (k : ℤ) * u - (ν : ℤ)) * ((p ^ 2 : ℕ) : ℤ) := by ring
        rw [heq]; exact dvd_add h4 h2
      have hdvdZ : (d : ℤ) ∣ (2 * (k : ℤ)) ^ 2 + (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by exact_mod_cast hdvd
      have hν_root : (d : ℤ) ∣ (ν : ℤ) ^ 2 + 1 := by
        have hsq : (d : ℤ) ∣ ((ν : ℤ) ^ 2 + 1) * (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by
          have heq : ((ν : ℤ) ^ 2 + 1) * (((p ^ 2 : ℕ) : ℤ)) ^ 2 =
              ((2 * (k : ℤ)) ^ 2 + (((p ^ 2 : ℕ) : ℤ)) ^ 2) -
              (2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) * (2 * (k : ℤ) + (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) := by ring
          rw [heq]; exact dvd_sub hdvdZ (dvd_mul_of_dvd_left hcong_2k _)
        have hcop_sq : IsCoprime (d : ℤ) ((((p ^ 2 : ℕ) : ℤ)) ^ 2) := (IsCoprime.symm ⟨u, v, huv⟩).pow_right
        exact hcop_sq.dvd_of_dvd_mul_right hsq
      have hhalf : (d : ℤ) ∣ (k : ℤ) - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        have h := (dvd_two_mul_sub_iff_halfRoot (ν := ν) hodd (k : ℤ) p).mp
        push_cast at h ⊢; exact h hcong_2k
      exact ⟨ν, ⟨hν_lt, hν_root⟩, hk, hhalf⟩
    · rintro ⟨ν, ⟨_, hν_root⟩, hk, hhalf⟩
      refine ⟨hk, ?_⟩
      have hcong_2k : (d : ℤ) ∣ 2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) := by
        have h := (dvd_two_mul_sub_iff_halfRoot (ν := ν) hodd (k : ℤ) p).mpr
        push_cast at h ⊢; exact h hhalf
      have hdvdZ : (d : ℤ) ∣ (2 * (k : ℤ)) ^ 2 + (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by
        have heq : (2 * (k : ℤ)) ^ 2 + (((p ^ 2 : ℕ) : ℤ)) ^ 2 =
            (2 * (k : ℤ) - (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) * (2 * (k : ℤ) + (ν : ℤ) * ((p ^ 2 : ℕ) : ℤ)) +
            ((ν : ℤ) ^ 2 + 1) * (((p ^ 2 : ℕ) : ℤ)) ^ 2 := by ring
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_left hcong_2k _) (dvd_mul_of_dvd_left hν_root _)
      exact_mod_cast hdvdZ
  · intro ν₁ hν₁ ν₂ hν₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter] at hk₁ hk₂
    have h1 := (dvd_two_mul_sub_iff_halfRoot (ν := ν₁) hodd (k : ℤ) p).mpr (by push_cast; exact hk₁.2)
    have h2 := (dvd_two_mul_sub_iff_halfRoot (ν := ν₂) hodd (k : ℤ) p).mpr (by push_cast; exact hk₂.2)
    have hdiff : (d : ℤ) ∣ ((ν₁ : ℤ) - (ν₂ : ℤ)) * ((p : ℤ) ^ 2) := by
      have heq : ((ν₁ : ℤ) - (ν₂ : ℤ)) * ((p : ℤ) ^ 2) =
          (2 * (k : ℤ) - (ν₂ : ℤ) * (p : ℤ) ^ 2) - (2 * (k : ℤ) - (ν₁ : ℤ) * (p : ℤ) ^ 2) := by ring
      rw [heq]; exact dvd_sub h2 h1
    have hcopZ : IsCoprime (d : ℤ) ((p : ℤ) ^ 2) := by
      have : IsCoprime (d : ℤ) (p : ℤ) := by
        rw [Int.isCoprime_iff_gcd_eq_one]; exact hcop.symm
      exact this.pow_right
    have hdvd_nu : (d : ℤ) ∣ (ν₁ : ℤ) - (ν₂ : ℤ) := hcopZ.dvd_of_dvd_mul_right hdiff
    have hlt₁ : ν₁ < d := (mem_negOneSqRoots_iff.mp hν₁).1
    have hlt₂ : ν₂ < d := (mem_negOneSqRoots_iff.mp hν₂).1
    rcases hdvd_nu with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hqne
      have habs : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
      have hge : (d : ℤ) ≤ |(ν₁ : ℤ) - (ν₂ : ℤ)| := by
        rw [hq, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]; nlinarith
      have hlt : |(ν₁ : ℤ) - (ν₂ : ℤ)| < (d : ℤ) := by rw [abs_lt]; constructor <;> omega
      linarith
    rw [hq0, mul_zero] at hq
    exact hne (by omega)

/-- Indicator of squares of `boxPrimes X` on `ℕ` (valued in `ℂ`). -/
noncomputable def boxPrimeSqInd (X n : ℕ) : ℂ := by
  letI := Classical.propDecidable
  exact if ∃ p ∈ boxPrimes X, p ^ 2 = n then 1 else 0

lemma sum_norm_sq_boxPrimeSqInd (X : ℕ) :
    (∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2), ‖boxPrimeSqInd X n‖ ^ 2) = ((boxPrimes X).card : ℝ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
      ‖boxPrimeSqInd X n‖ ^ 2 = if ∃ p ∈ boxPrimes X, p ^ 2 = n then (1 : ℝ) else 0 := by
    intro n _
    unfold boxPrimeSqInd
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have heq : (Finset.Icc 1 ((boxP2 X) ^ 2)).filter (fun n => ∃ p ∈ boxPrimes X, p ^ 2 = n) =
      (boxPrimes X).image (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨_, p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := mem_boxPrimes_iff.mp hp
      have hp_pos : 1 ≤ p := hp'.2.one_le
      have hp_le : p ≤ boxP2 X := (Finset.mem_Icc.mp hp'.1).2
      exact ⟨⟨by nlinarith, Nat.pow_le_pow_left hp_le 2⟩, p, hp, rfl⟩
  rw [heq]
  apply Finset.card_image_of_injOn
  intro p₁ _ p₂ _ h
  dsimp only at h
  nlinarith

lemma sum_boxPrimeSqInd_eExp_eq (X : ℕ) (θ : ℝ) :
    (∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2), boxPrimeSqInd X n * eExp ((n : ℝ) * θ)) =
      ∑ p ∈ boxPrimes X, eExp (((p ^ 2 : ℕ) : ℝ) * θ) := by
  classical
  have h1 : ∀ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
      boxPrimeSqInd X n * eExp ((n : ℝ) * θ) =
        if ∃ p ∈ boxPrimes X, p ^ 2 = n then eExp ((n : ℝ) * θ) else 0 := by
    intro n _; unfold boxPrimeSqInd; split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have heq : (Finset.Icc 1 ((boxP2 X) ^ 2)).filter (fun n => ∃ p ∈ boxPrimes X, p ^ 2 = n) =
      (boxPrimes X).image (fun p => p ^ 2) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨_, p, hp, rfl⟩; exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := mem_boxPrimes_iff.mp hp
      exact ⟨⟨by nlinarith [hp'.2.one_le], Nat.pow_le_pow_left (Finset.mem_Icc.mp hp'.1).2 2⟩, p, hp, rfl⟩
  rw [heq]
  exact Finset.sum_image (f := fun n : ℕ => eExp ((n : ℝ) * θ))
    (fun p₁ _ p₂ _ h => by nlinarith)

/-- Smoothed congruence count over a set `S` of primes with 3-fold box weight `boxConv3 A B L`. -/
noncomputable def smoothedCongSum (d : ℕ) (A B : ℤ) (L : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ p ∈ S, ∑ ν ∈ negOneSqRoots d,
    ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
      if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then boxConv3 A B L k else 0

/-- Upper and lower sandwich of the coprime `boxPrimes X` congruence sum by `smoothedCongSum`. -/
lemma sum_countEvenCong_coprime_sandwich {X d L : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (hL : 1 ≤ L) (h2L : 2 * L ≤ boxK X) :
    let S := (boxPrimes X).filter (fun p => ¬ p ∣ d)
    smoothedCongSum d 1 ((boxK X : ℤ) - 2 * (L : ℤ)) L S ≤
      (∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) ∧
    (∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) ≤
      smoothedCongSum d (1 - 2 * (L : ℤ)) (boxK X : ℤ) L S := by
  intro S
  have hrew : (∑ p ∈ S, (countEvenCong (p ^ 2) d (boxK X) : ℝ)) =
      ∑ p ∈ S, ∑ ν ∈ negOneSqRoots d,
        ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl; intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hp_pr := (mem_boxPrimes_iff.mp hp'.1).2
    have hcop : Nat.Coprime p d := hp_pr.coprime_iff_not_dvd.mpr hp'.2
    rw [countEvenCong_sq_eq_sum_halfRoot hd hodd hcop, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro ν _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    refine Finset.card_bij (fun (k : ℕ) _ => (k : ℤ)) ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by exact_mod_cast hk.1.1, by exact_mod_cast hk.1.2⟩, hk.2⟩
    · intro a _ b _ h; exact_mod_cast h
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨k.toNat, ?_, Int.toNat_of_nonneg (by omega)⟩
      have hkc : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg (by omega)
      rw [hkc]; exact ⟨⟨by omega, by omega⟩, hk.2⟩
  rw [hrew]
  constructor
  · unfold smoothedCongSum
    apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro ν _
    have hsub : Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)) ⊆
        Finset.Icc (1 : ℤ) (boxK X : ℤ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    calc (∑ k ∈ Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then
            boxConv3 1 ((boxK X : ℤ) - 2 * (L : ℤ)) L k else 0)
        ≤ ∑ k ∈ Finset.Icc ((1 : ℤ) + 2) (((boxK X : ℤ) - 2 * (L : ℤ)) + 2 * (L : ℤ)),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 := by
          apply Finset.sum_le_sum; intro k _
          split_ifs
          · exact boxConv3_le_one _ _ _ _
          · exact le_rfl
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
  · unfold smoothedCongSum
    apply Finset.sum_le_sum; intro p _
    apply Finset.sum_le_sum; intro ν _
    have hsub : Finset.Icc (1 : ℤ) (boxK X : ℤ) ⊆
        Finset.Icc ((1 - 2 * (L : ℤ)) + 2) ((boxK X : ℤ) + 2 * (L : ℤ)) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    calc (∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then (1 : ℝ) else 0)
        = ∑ k ∈ Finset.Icc (1 : ℤ) (boxK X : ℤ),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then
              boxConv3 (1 - 2 * (L : ℤ)) (boxK X : ℤ) L k else 0 := by
          apply Finset.sum_congr rfl; intro k hk
          rw [Finset.mem_Icc] at hk
          rw [boxConv3_eq_one_of_mem hL hk.1 hk.2]
      _ ≤ ∑ k ∈ Finset.Icc ((1 - 2 * (L : ℤ)) + 2) ((boxK X : ℤ) + 2 * (L : ℤ)),
            if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then
              boxConv3 (1 - 2 * (L : ℤ)) (boxK X : ℤ) L k else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun k _ _ => by split_ifs; exact boxConv3_nonneg _ _ _ _; exact le_rfl)

/-- Distance to nearest integer of `h / d` for `1 <= h < d` is `min(h, d - h) / d`. -/
lemma distInt_div_ge_min {h d : ℕ} (hh1 : 1 ≤ h) (hhd : h < d) :
    ((min h (d - h) : ℕ) : ℝ) / (d : ℝ) ≤ distInt ((h : ℝ) / (d : ℝ)) := by
  unfold distInt
  set m : ℤ := round ((h : ℝ) / (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h1 : (0 : ℝ) < (h : ℝ) / (d : ℝ) := by positivity
  have h2 : (h : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by exact_mod_cast hhd)
  by_cases hm0 : m ≤ 0
  · have hm_le : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    have hge : (h : ℝ) / (d : ℝ) ≤ |(h : ℝ) / (d : ℝ) - (m : ℝ)| := by
      rw [abs_of_nonneg (by linarith)]; linarith
    have hmin : ((min h (d - h) : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.min_le_left h (d - h)
    exact (div_le_div_of_nonneg_right hmin hd_pos.le).trans hge
  · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hge : 1 - (h : ℝ) / (d : ℝ) ≤ |(h : ℝ) / (d : ℝ) - (m : ℝ)| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    have hsub : 1 - (h : ℝ) / (d : ℝ) = ((d - h : ℕ) : ℝ) / (d : ℝ) := by
      have hcast : ((d - h : ℕ) : ℝ) = (d : ℝ) - (h : ℝ) := Nat.cast_sub (le_of_lt hhd)
      rw [hcast]; field_simp
    rw [hsub] at hge
    have hmin : ((min h (d - h) : ℕ) : ℝ) ≤ ((d - h : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right h (d - h)
    exact (div_le_div_of_nonneg_right hmin hd_pos.le).trans hge

/-- Fourier bound for `smoothedCongSum d A B L S` (for `S = (boxPrimes X).filter (fun p => ¬ p ∣ d)`):
    separates the `h = 0` main term from the `1 <= r <= d / 2` frequencies. -/
lemma abs_smoothedCongSum_sub_main_le {X d L : ℕ} {A B : ℤ}
    (hd : 1 ≤ d) (hodd : Odd d) (hAB : A ≤ B) (hL : 1 ≤ L) :
    let S := (boxPrimes X).filter (fun p => ¬ p ∣ d)
    |smoothedCongSum d A B L S - ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ)| ≤
      ∑ r ∈ Finset.Icc 1 (d / 2),
        ((1 : ℝ) / ((r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 *
          ((∑ ν ∈ negOneSqRoots d,
              ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
            (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) := by
  intro S
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  -- Express `smoothedCongSum` as complex Fourier sum over `h ∈ range d`
  have hfour : (smoothedCongSum d A B L S : ℂ) =
      ((1 : ℂ) / (d : ℂ)) * ∑ h ∈ Finset.range d,
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
        (∑ ν ∈ negOneSqRoots d,
          ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
    unfold smoothedCongSum
    simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    have hstep1 : (∑ p ∈ S, ∑ ν ∈ negOneSqRoots d,
        ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          if (d : ℤ) ∣ k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) then (boxConv3 A B L k : ℂ) else 0) =
        ((1 : ℂ) / (d : ℂ)) * ∑ p ∈ S, ∑ ν ∈ negOneSqRoots d,
          ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) *
              ∑ h ∈ Finset.range d,
                eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ν _
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _
      rw [sum_eExp_div_eq_ite hd]
      split_ifs
      · have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
        field_simp
      · simp
    rw [hstep1]; congr 1
    -- Swap sums so `h ∈ Finset.range d` is outermost
    have hswap : ∀ p ∈ S, ∀ ν ∈ negOneSqRoots d,
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) *
            ∑ h ∈ Finset.range d,
              eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ))) =
        ∑ h ∈ Finset.range d,
          (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
          eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
      intro p _ ν _
      trans (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)), ∑ h ∈ Finset.range d,
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ))) *
            eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))
      · apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
        rw [mul_assoc, ← eExp_add]; congr 2; push_cast; ring
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro h _
        rw [Finset.sum_mul]
    calc (∑ p ∈ S, ∑ ν ∈ negOneSqRoots d,
          ∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) *
              ∑ h ∈ Finset.range d,
                eExp (((h : ℝ) * ((k - (halfRoot d ν : ℤ) * ((p ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)) / (d : ℝ)))
        = ∑ p ∈ S, ∑ ν ∈ negOneSqRoots d, ∑ h ∈ Finset.range d,
            (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
              (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
            eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
          apply Finset.sum_congr rfl; intro p hp
          apply Finset.sum_congr rfl; intro ν hν
          exact hswap p hp ν hν
      _ = ∑ h ∈ Finset.range d,
            (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
              (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
            (∑ ν ∈ negOneSqRoots d, ∑ p ∈ S,
              eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
          rw [Finset.sum_comm]
          have h1 : ∀ ν ∈ negOneSqRoots d,
              (∑ p ∈ S, ∑ h ∈ Finset.range d,
                (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
                  (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
                eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
              ∑ h ∈ Finset.range d,
                (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
                  (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
                ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
            intro ν _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro h _
            rw [← Finset.mul_sum]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          apply Finset.sum_congr rfl; intro h _
          rw [← Finset.mul_sum]
  -- Separate `h = 0` from `h ∈ Icc 1 (d - 1)`
  have hrange : Finset.range d = insert 0 (Finset.Icc 1 (d - 1)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (d - 1) := by simp
  have hmain0 : ((1 : ℂ) / (d : ℂ)) *
      ((∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((0 : ℝ) / (d : ℝ)))) *
       (∑ ν ∈ negOneSqRoots d,
          ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((0 : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))) =
      (((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ) : ℂ) := by
    have hW0 : (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
        (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((0 : ℝ) / (d : ℝ)))) =
        ((B - A + 1 : ℤ) : ℂ) := by
      simp only [zero_div]
      rw [sum_boxConv3_mul_eExp hAB hL 0]
      simp only [mul_zero, eExp_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc1 : ((Finset.Icc A B).card : ℂ) = ((B - A + 1 : ℤ) : ℂ) := by
        rw [Int.card_Icc]
        have h1 : ((B + 1 - A).toNat : ℤ) = B - A + 1 := by
          rw [Int.toNat_of_nonneg (by omega)]; omega
        exact_mod_cast h1
      have hc2 : ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℂ) = (L : ℂ) := by
        have : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
        rw [this]
      rw [hc1, hc2]
      have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
      field_simp
    have hS0 : (∑ ν ∈ negOneSqRoots d,
        ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((0 : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
        (rho d : ℂ) * (S.card : ℂ) := by
      simp only [zero_mul, zero_div, mul_zero, neg_zero, eExp_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_negOneSqRoots_eq_rho]
    rw [hW0, hS0]; push_cast; ring
  have hdiff_eq : ((smoothedCongSum d A B L S -
        ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ) : ℝ) : ℂ) =
      ((1 : ℂ) / (d : ℂ)) * ∑ h ∈ Finset.Icc 1 (d - 1),
        (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
        (∑ ν ∈ negOneSqRoots d,
          ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
    push_cast
    rw [hfour, hrange, Finset.sum_insert h0_not, mul_add]
    simp only [Nat.cast_zero]
    rw [hmain0]
    push_cast; ring
  -- Bound the norm of the difference
  have hnorm_diff : |smoothedCongSum d A B L S -
      ((rho d : ℝ) / (d : ℝ)) * ((B - A + 1 : ℤ) : ℝ) * (S.card : ℝ)| ≤
      (1 / (d : ℝ)) * ∑ h ∈ Finset.Icc 1 (d - 1),
        ‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
          (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ *
        (∑ ν ∈ negOneSqRoots d,
          ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_eq, norm_mul]
    have hinv : ‖(1 : ℂ) / (d : ℂ)‖ = 1 / (d : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [hinv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc ‖∑ h ∈ Finset.Icc 1 (d - 1),
          (∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
          (∑ ν ∈ negOneSqRoots d,
            ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))‖
        ≤ ∑ h ∈ Finset.Icc 1 (d - 1),
            ‖(∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
                (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))) *
             (∑ ν ∈ negOneSqRoots d,
                ∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))))‖ :=
          norm_sum_le _ _
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro h _
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
  -- Bound each `h ∈ Icc 1 (d - 1)` in terms of `r = min h (d - h)`
  have hterm_h : ∀ h ∈ Finset.Icc 1 (d - 1),
      (1 / (d : ℝ)) *
        (‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
            (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ *
         (∑ ν ∈ negOneSqRoots d,
            ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖)) ≤
      let r := min h (d - h)
      ((1 : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 *
        ((∑ ν ∈ negOneSqRoots d,
            ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
          (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    set r : ℕ := min h (d - h)
    have hr1 : 1 ≤ r := by dsimp only [r]; omega
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
    have hdist_ge : (r : ℝ) / (d : ℝ) ≤ distInt ((h : ℝ) / (d : ℝ)) :=
      distInt_div_ge_min hh.1 (by omega)
    have hdist_pos : 0 < distInt ((h : ℝ) / (d : ℝ)) := lt_of_lt_of_le (by positivity) hdist_ge
    have hinv_le : 1 / (2 * distInt ((h : ℝ) / (d : ℝ))) ≤ (d : ℝ) / (2 * (r : ℝ)) := by
      have h1 : 1 / (2 * distInt ((h : ℝ) / (d : ℝ))) ≤ 1 / (2 * ((r : ℝ) / (d : ℝ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h2 : 1 / (2 * ((r : ℝ) / (d : ℝ))) = (d : ℝ) / (2 * (r : ℝ)) := by field_simp
      linarith
    have hW_le : ‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
        (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
        (1 / ((L : ℝ) ^ 2)) * ((d : ℝ) / (2 * (r : ℝ))) *
          (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
      rw [sum_boxConv3_mul_eExp hAB hL ((h : ℝ) / (d : ℝ)), norm_mul, norm_mul, norm_pow,
        norm_div, norm_one, norm_pow, Complex.norm_natCast]
      have h1 : ‖∑ m ∈ Finset.Icc A B, eExp ((m : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤ (d : ℝ) / (2 * (r : ℝ)) :=
        (norm_sum_eExp_Icc_int_le_inv_dist A B hdist_pos).trans hinv_le
      have h2 : ‖∑ j ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((j : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ≤
          min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ))) := by
        have hm := norm_sum_eExp_Icc_int_le_min (1 : ℤ) (L : ℤ) hdist_pos
        have hc : ((Finset.Icc (1 : ℤ) (L : ℤ)).card : ℝ) = (L : ℝ) := by
          have : (Finset.Icc (1 : ℤ) (L : ℤ)).card = L := by rw [Int.card_Icc]; omega
          exact_mod_cast this
        rw [hc] at hm
        exact hm.trans (min_le_min le_rfl hinv_le)
      have h2sq : ‖∑ j ∈ Finset.Icc (1 : ℤ) (L : ℤ), eExp ((j : ℝ) * ((h : ℝ) / (d : ℝ)))‖ ^ 2 ≤
          (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      have hprod := mul_le_mul h1 h2sq (sq_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 1 / (L : ℝ) ^ 2)
      linarith
    -- Relate `S`-sum at `h` to `boxPrimes X`-sum at `r` plus `p | d` correction
    have hS_le : ∀ ν ∈ negOneSqRoots d,
        ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ ≤
        ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
          boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ +
          (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ) := by
      intro ν _
      have hsplit : (∑ p ∈ boxPrimes X,
          eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
          (∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) +
          (∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
            eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
        dsimp only [S]
        rw [add_comm]
        exact (Finset.sum_filter_add_sum_filter_not (boxPrimes X) (fun p => p ∣ d) _).symm
      have hsub_eq : (∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
          (∑ p ∈ boxPrimes X, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) -
          (∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
            eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) := by
        rw [hsplit]; ring
      have htri : ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ ≤
          ‖∑ p ∈ boxPrimes X, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ +
          (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ) := by
        rw [hsub_eq]
        refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
        calc ‖∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
              eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖
            ≤ ∑ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
                ‖eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ :=
              norm_sum_le _ _
          _ = (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ) := by
              have h1 : ∀ p ∈ (boxPrimes X).filter (fun p => p ∣ d),
                  ‖eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ = 1 :=
                fun p _ => eExp_norm _
              rw [Finset.sum_congr rfl h1]; simp
      -- Show norm at `-h` equals norm at `+r`
      have hnorm_hr :
          ‖∑ p ∈ boxPrimes X, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖ =
          ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
            boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ := by
        rw [sum_boxPrimeSqInd_eExp_eq]
        by_cases hle : h ≤ d - h
        · have hr_eq : r = h := Nat.min_eq_left hle
          rw [hr_eq]
          have hconj : (∑ p ∈ boxPrimes X,
              eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))) =
              starRingEnd ℂ (∑ p ∈ boxPrimes X,
                eExp (((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))) := by
            rw [map_sum]
            apply Finset.sum_congr rfl; intro p _
            unfold eExp
            rw [← Complex.exp_conj]
            congr 1
            simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
            push_cast; ring
          rw [hconj, Complex.norm_conj]
        · have hr_eq : r = d - h := Nat.min_eq_right (by omega)
          rw [hr_eq]
          congr 1; apply Finset.sum_congr rfl; intro p _
          have harg : -(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))) =
              (((p ^ 2 : ℕ) : ℝ) * (((d - h : ℕ) : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))) +
              ((-(p ^ 2 * halfRoot d ν : ℕ) : ℤ) : ℝ) := by
            have hcast : ((d - h : ℕ) : ℝ) = (d : ℝ) - (h : ℝ) := Nat.cast_sub (by omega)
            rw [hcast]; push_cast; field_simp; ring
          rw [harg, eExp_add_int]
      linarith
    have hsum_S : (∑ ν ∈ negOneSqRoots d,
        ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖) ≤
        (∑ ν ∈ negOneSqRoots d,
          ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
            boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
        (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ) := by
      calc _ ≤ ∑ ν ∈ negOneSqRoots d,
            (‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
              boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖ +
            (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ)) := Finset.sum_le_sum hS_le
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_negOneSqRoots_eq_rho]
    have hcoef_eq : (1 / (d : ℝ)) * ((1 / ((L : ℝ) ^ 2)) * ((d : ℝ) / (2 * (r : ℝ))) *
          (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2) =
        ((1 : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2 := by
      field_simp
    calc (1 / (d : ℝ)) *
          (‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
              (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / (d : ℝ)))‖ *
           (∑ ν ∈ negOneSqRoots d,
              ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ))))‖))
        ≤ (1 / (d : ℝ)) *
            (((1 / ((L : ℝ) ^ 2)) * ((d : ℝ) / (2 * (r : ℝ))) *
              (min (L : ℝ) ((d : ℝ) / (2 * (r : ℝ)))) ^ 2) *
             ((∑ ν ∈ negOneSqRoots d,
                ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
                  boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot d ν : ℝ) / (d : ℝ)))‖) +
              (rho d : ℝ) * (((boxPrimes X).filter (fun p => p ∣ d)).card : ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hW_le hsum_S (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by rw [← mul_assoc, hcoef_eq]
  -- Pair `h` and `d - h` since `d` is odd: `Icc 1 (d - 1) = Icc 1 (d/2) ∪ Icc (d/2 + 1) (d - 1)`
  rcases hodd with ⟨m, rfl⟩
  have hhalf_eq : (2 * m + 1) / 2 = m := by omega
  have hsplit_Icc : Finset.Icc 1 (2 * m + 1 - 1) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun r => (2 * m + 1) - r) := by
    ext h
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro hh
      by_cases hle : h ≤ m
      · exact Or.inl ⟨hh.1, hle⟩
      · exact Or.inr ⟨(2 * m + 1) - h, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint (Finset.Icc 1 m) ((Finset.Icc 1 m).image (fun r => (2 * m + 1) - r)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩
    rw [Finset.mem_Icc] at h1 hr; omega
  have hinj_rev : Set.InjOn (fun r : ℕ => (2 * m + 1) - r) (Finset.Icc 1 m : Set ℕ) := by
    intro a ha b hb heq
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at heq; omega
  let F : ℕ → ℝ := fun r =>
    ((1 : ℝ) / (2 * (r : ℝ) * (L : ℝ) ^ 2)) * (min (L : ℝ) (((2 * m + 1 : ℕ) : ℝ) / (2 * (r : ℝ)))) ^ 2 *
      ((∑ ν ∈ negOneSqRoots (2 * m + 1),
          ‖∑ n ∈ Finset.Icc 1 ((boxP2 X) ^ 2),
            boxPrimeSqInd X n * eExp ((n : ℝ) * ((r : ℝ) * (halfRoot (2 * m + 1) ν : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))‖) +
        (rho (2 * m + 1) : ℝ) * (((boxPrimes X).filter (fun p => p ∣ 2 * m + 1)).card : ℝ))
  have hsum_le : (1 / ((2 * m + 1 : ℕ) : ℝ)) * ∑ h ∈ Finset.Icc 1 (2 * m + 1 - 1),
      ‖∑ k ∈ Finset.Icc (A + 2) (B + 2 * (L : ℤ)),
        (boxConv3 A B L k : ℂ) * eExp ((k : ℝ) * ((h : ℝ) / ((2 * m + 1 : ℕ) : ℝ)))‖ *
      (∑ ν ∈ negOneSqRoots (2 * m + 1),
        ‖∑ p ∈ S, eExp (-(((p ^ 2 : ℕ) : ℝ) * ((h : ℝ) * (halfRoot (2 * m + 1) ν : ℝ) / ((2 * m + 1 : ℕ) : ℝ))))‖) ≤
      ∑ h ∈ Finset.Icc 1 (2 * m + 1 - 1), F (min h (2 * m + 1 - h)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_h
  have hpair : (∑ h ∈ Finset.Icc 1 (2 * m + 1 - 1), F (min h (2 * m + 1 - h))) =
      ∑ r ∈ Finset.Icc 1 m, 2 * F r := by
    rw [hsplit_Icc, Finset.sum_union hdisj, Finset.sum_image hinj_rev]
    have h1 : (∑ r ∈ Finset.Icc 1 m, F (min r (2 * m + 1 - r))) = ∑ r ∈ Finset.Icc 1 m, F r := by
      apply Finset.sum_congr rfl; intro r hr
      rw [Finset.mem_Icc] at hr; rw [Nat.min_eq_left (by omega)]
    have h2 : (∑ r ∈ Finset.Icc 1 m, F (min (2 * m + 1 - r) (2 * m + 1 - (2 * m + 1 - r)))) =
        ∑ r ∈ Finset.Icc 1 m, F r := by
      apply Finset.sum_congr rfl; intro r hr
      rw [Finset.mem_Icc] at hr
      have hsub : 2 * m + 1 - (2 * m + 1 - r) = r := by omega
      rw [hsub, Nat.min_eq_right (by omega)]
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hhalf_eq]
  calc _ ≤ ∑ r ∈ Finset.Icc 1 m, 2 * F r := (hnorm_diff.trans hsum_le).trans (le_of_eq hpair)
    _ = _ := by
        apply Finset.sum_congr rfl; intro r _
        dsimp only [F]; ring

end SmoothCongruenceFourier

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
