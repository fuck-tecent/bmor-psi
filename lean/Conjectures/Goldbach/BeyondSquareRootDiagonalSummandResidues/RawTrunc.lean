import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.RawDefs

namespace GBDiag

noncomputable section
open Finset GreenTao Filter

private lemma theta_nonneg (n : ℕ) : 0 ≤ theta n := by
  unfold theta
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

private lemma theta_le_log {n N : ℕ} (hn : n ≤ N) (hN : 1 ≤ N) :
    theta n ≤ Real.log (N : ℝ) := by
  unfold theta
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hn)
  · exact Real.log_nonneg (by exact_mod_cast hN)

private lemma truncTheta_nonneg (m n : ℕ) : 0 ≤ truncTheta m n := by
  unfold truncTheta
  split_ifs
  · exact theta_nonneg n
  · exact le_rfl

private lemma truncTheta_le_theta (m n : ℕ) : truncTheta m n ≤ theta n := by
  unfold truncTheta
  split_ifs
  · exact le_rfl
  · exact theta_nonneg n

private lemma abs_sub_le_of_nonneg_le {a b B : ℝ}
    (ha0 : 0 ≤ a) (haB : a ≤ B) (hb0 : 0 ≤ b) (hbB : b ≤ B) :
    |a - b| ≤ B := by
  rw [abs_le]
  constructor <;> linarith

private def badSet (m n : ℕ) : Finset ℕ :=
  range (m + 1) ∪ (range (m + 1)).image (fun k => n - k) ∪ {n / 2}

private lemma card_badSet_le (m n : ℕ) : (badSet m n).card ≤ 2 * m + 3 := by
  unfold badSet
  have h1 : (range (m + 1) ∪ (range (m + 1)).image (fun k => n - k) ∪ {n / 2}).card ≤
      (range (m + 1) ∪ (range (m + 1)).image (fun k => n - k)).card + ({n / 2} : Finset ℕ).card :=
    card_union_le _ _
  have h2 : (range (m + 1) ∪ (range (m + 1)).image (fun k => n - k)).card ≤
      (range (m + 1)).card + ((range (m + 1)).image (fun k => n - k)).card :=
    card_union_le _ _
  have h3 : ((range (m + 1)).image (fun k => n - k)).card ≤ (range (m + 1)).card :=
    card_image_le
  simp only [card_range, card_singleton] at h1 h2 h3
  omega

private lemma mem_badSet_of_le {m n p : ℕ} (hp : p ≤ m) : p ∈ badSet m n := by
  simp only [badSet, mem_union, mem_range]
  left
  left
  omega

private lemma mem_badSet_of_sub_le {m n p : ℕ} (hpn : p ≤ n) (h : n - p ≤ m) :
    p ∈ badSet m n := by
  simp only [badSet, mem_union, mem_image, mem_range]
  left
  right
  exact ⟨n - p, by omega, by omega⟩

private lemma mem_badSet_of_eq_sub {m n p : ℕ} (hpn : p ≤ n) (h : p = n - p) :
    p ∈ badSet m n := by
  simp only [badSet, mem_union, mem_singleton]
  right
  omega

private lemma abs_sum_sub_sum_le {m n : ℕ} {f g : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hfg : ∀ p ∈ range (n + 1), p ∉ badSet m n → f p = g p)
    (hbnd : ∀ p ∈ range (n + 1), |f p - g p| ≤ B) :
    |∑ p ∈ range (n + 1), f p - ∑ p ∈ range (n + 1), g p| ≤ (2 * (m : ℝ) + 3) * B := by
  rw [← sum_sub_distrib]
  calc
    |∑ p ∈ range (n + 1), (f p - g p)|
        ≤ ∑ p ∈ range (n + 1), |f p - g p| := abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ (range (n + 1)).filter (fun p => p ∈ badSet m n), |f p - g p| := by
      symm
      refine sum_subset (filter_subset _ _) fun p hp hnot => ?_
      have hnot' : p ∉ badSet m n := fun hmem => hnot (mem_filter.mpr ⟨hp, hmem⟩)
      simp [hfg p hp hnot']
    _ ≤ ∑ _p ∈ (range (n + 1)).filter (fun p => p ∈ badSet m n), B :=
      sum_le_sum fun p hp => hbnd p (mem_filter.mp hp).1
    _ = (((range (n + 1)).filter (fun p => p ∈ badSet m n)).card : ℝ) * B := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ ((badSet m n).card : ℝ) * B := by
      gcongr
      exact fun p hp => (mem_filter.mp hp).2
    _ ≤ (2 * (m : ℝ) + 3) * B := by
      gcongr
      exact_mod_cast card_badSet_le m n

private lemma abs_rawErr_sub_cutErr_le {m r n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 2 * X m) :
    |rawErr r n - cutErr m r n| ≤
      ((r : ℝ) + 1) * (2 * (m : ℝ) + 3) * Real.log (2 * (X m : ℝ)) ^ 2 := by
  have h1X : 1 ≤ 2 * X m := by
    have hX : 1 ≤ X m := by
      unfold X
      exact Nat.one_le_pow 5 m hm
    omega
  set L : ℝ := Real.log (2 * (X m : ℝ))
  have hL_eq : Real.log ((2 * X m : ℕ) : ℝ) = L := by
    simp [L]
  have hL0 : 0 ≤ L := by
    rw [← hL_eq]
    exact Real.log_nonneg (by exact_mod_cast h1X)
  have htheta_prod : ∀ p ∈ range (n + 1), 0 ≤ theta p * theta (n - p) ∧
      theta p * theta (n - p) ≤ L ^ 2 := by
    intro p hp
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
    have hp1 : theta p ≤ L := by
      rw [← hL_eq]
      exact theta_le_log (hpn.trans hn) h1X
    have hp2 : theta (n - p) ≤ L := by
      rw [← hL_eq]
      exact theta_le_log ((Nat.sub_le n p).trans hn) h1X
    refine ⟨mul_nonneg (theta_nonneg p) (theta_nonneg (n - p)), ?_⟩
    rw [sq]
    exact mul_le_mul hp1 hp2 (theta_nonneg (n - p)) hL0
  have htrunc_prod : ∀ p ∈ range (n + 1), 0 ≤ truncTheta m p * truncTheta m (n - p) ∧
      truncTheta m p * truncTheta m (n - p) ≤ L ^ 2 := by
    intro p hp
    have htp := htheta_prod p hp
    refine ⟨mul_nonneg (truncTheta_nonneg m p) (truncTheta_nonneg m (n - p)), ?_⟩
    exact (mul_le_mul (truncTheta_le_theta m p) (truncTheta_le_theta m (n - p))
      (truncTheta_nonneg m (n - p)) (theta_nonneg p)).trans htp.2
  have hnot_bad : ∀ p ∈ range (n + 1), p ∉ badSet m n →
      m < p ∧ m < n - p ∧ p ≠ n - p := by
    intro p hp hnot
    have hpn : p ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hp)
    refine ⟨?_, ?_, ?_⟩
    · by_contra hle
      exact hnot (mem_badSet_of_le (by omega))
    · by_contra hle
      exact hnot (mem_badSet_of_sub_le hpn (by omega))
    · intro heq
      exact hnot (mem_badSet_of_eq_sub hpn heq)
  let f₁ : ℕ → ℝ := fun p =>
    if p ≠ n - p ∧ p % r = (n - p) % r then theta p * theta (n - p) else 0
  let g₁ : ℕ → ℝ := fun p =>
    if p % r = (n - p) % r then truncTheta m p * truncTheta m (n - p) else 0
  let f₂ : ℕ → ℝ := fun p => theta p * theta (n - p)
  let g₂ : ℕ → ℝ := fun p => truncTheta m p * truncTheta m (n - p)
  have hA : |∑ p ∈ range (n + 1), f₁ p - ∑ p ∈ range (n + 1), g₁ p| ≤
      (2 * (m : ℝ) + 3) * L ^ 2 := by
    refine abs_sum_sub_sum_le (sq_nonneg L) ?_ ?_
    · intro p hp hnot
      obtain ⟨hmp, hmnp, hne⟩ := hnot_bad p hp hnot
      simp [f₁, g₁, truncTheta, hmp, hmnp, hne]
    · intro p hp
      have h1 := htheta_prod p hp
      have h2 := htrunc_prod p hp
      refine abs_sub_le_of_nonneg_le ?_ ?_ ?_ ?_
      · dsimp [f₁]; split_ifs <;> [exact h1.1; exact le_rfl]
      · dsimp [f₁]; split_ifs <;> [exact h1.2; exact sq_nonneg L]
      · dsimp [g₁]; split_ifs <;> [exact h2.1; exact le_rfl]
      · dsimp [g₁]; split_ifs <;> [exact h2.2; exact sq_nonneg L]
  have hB : |∑ p ∈ range (n + 1), f₂ p - ∑ p ∈ range (n + 1), g₂ p| ≤
      (2 * (m : ℝ) + 3) * L ^ 2 := by
    refine abs_sum_sub_sum_le (sq_nonneg L) ?_ ?_
    · intro p hp hnot
      obtain ⟨hmp, hmnp, _⟩ := hnot_bad p hp hnot
      simp only [f₂, g₂, truncTheta, hmp, hmnp, ite_true]
    · intro p hp
      have h1 := htheta_prod p hp
      have h2 := htrunc_prod p hp
      exact abs_sub_le_of_nonneg_le h1.1 h1.2 h2.1 h2.2
  have hrew : rawErr r n - cutErr m r n =
      (r : ℝ) * (∑ p ∈ range (n + 1), f₁ p - ∑ p ∈ range (n + 1), g₁ p) -
        (∑ p ∈ range (n + 1), f₂ p - ∑ p ∈ range (n + 1), g₂ p) := by
    simp only [rawErr, cutErr, sum_filter, f₁, g₁, f₂, g₂]
    ring
  rw [hrew]
  calc
    |(r : ℝ) * (∑ p ∈ range (n + 1), f₁ p - ∑ p ∈ range (n + 1), g₁ p) -
        (∑ p ∈ range (n + 1), f₂ p - ∑ p ∈ range (n + 1), g₂ p)|
        ≤ |(r : ℝ) * (∑ p ∈ range (n + 1), f₁ p - ∑ p ∈ range (n + 1), g₁ p)| +
            |∑ p ∈ range (n + 1), f₂ p - ∑ p ∈ range (n + 1), g₂ p| := abs_sub _ _
    _ = (r : ℝ) * |∑ p ∈ range (n + 1), f₁ p - ∑ p ∈ range (n + 1), g₁ p| +
          |∑ p ∈ range (n + 1), f₂ p - ∑ p ∈ range (n + 1), g₂ p| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
    _ ≤ (r : ℝ) * ((2 * (m : ℝ) + 3) * L ^ 2) + (2 * (m : ℝ) + 3) * L ^ 2 := by
      gcongr
    _ = ((r : ℝ) + 1) * (2 * (m : ℝ) + 3) * L ^ 2 := by ring

private lemma log_two_mul_X_pow_four_le {m : ℕ} (hm : 2 ≤ m) :
    Real.log (2 * (X m : ℝ)) ^ 4 ≤ (24 : ℝ) ^ 4 * (m : ℝ) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  set y : ℝ := Real.sqrt (Real.sqrt (m : ℝ))
  have hy : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hm0)
  have hy4 : y ^ 4 = (m : ℝ) := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (m : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (m : ℝ) := Real.sq_sqrt hm0.le
  have h2X_pos : 0 < 2 * (X m : ℝ) := by
    simp only [X, Nat.cast_pow]
    positivity
  have h2X_le : 2 * (X m : ℝ) ≤ y ^ 24 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    calc
      2 * (X m : ℝ) = 2 * (m : ℝ) ^ 5 := by simp [X]
      _ ≤ (m : ℝ) * (m : ℝ) ^ 5 := by gcongr
      _ = (m : ℝ) ^ 6 := by ring
      _ = (y ^ 4) ^ 6 := by rw [hy4]
      _ = y ^ 24 := by ring
  have hlog_le : Real.log (2 * (X m : ℝ)) ≤ 24 * y := by
    have h1 : Real.log (2 * (X m : ℝ)) ≤ Real.log (y ^ 24) :=
      Real.log_le_log h2X_pos h2X_le
    rw [Real.log_pow] at h1
    push_cast at h1
    have h2 : Real.log y ≤ y := by
      linarith [Real.log_le_sub_one_of_pos hy]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 * (X m : ℝ)) := by
    apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    have hX : (1 : ℝ) ≤ (X m : ℝ) := by
      simp only [X, Nat.cast_pow]
      exact one_le_pow₀ h1
    linarith
  calc
    Real.log (2 * (X m : ℝ)) ^ 4 ≤ (24 * y) ^ 4 := by gcongr
    _ = (24 : ℝ) ^ 4 * y ^ 4 := by ring
    _ = (24 : ℝ) ^ 4 * (m : ℝ) := by rw [hy4]

private lemma sq_le_two_sq_add_two_sub_sq (a b : ℝ) :
    a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
  nlinarith [sq_nonneg (a - 2 * b)]

private lemma rawErr_sub_cutErr_sq_le {m r n : ℕ} {ε : ℝ}
    (hm2 : 2 ≤ m) (hr_le : r ≤ 2 * R m) (hn2 : n ≤ 2 * X m)
    (hmε : 450 * (24 : ℝ) ^ 4 ≤ ε * (m : ℝ)) :
    2 * (rawErr r n - cutErr m r n) ^ 2 ≤ ε * (X m : ℝ) ^ 2 := by
  have hm1 : 1 ≤ m := by omega
  have hr1 : (r : ℝ) + 1 ≤ 3 * (m : ℝ) ^ 3 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hm1)
    have hrR : (r : ℝ) ≤ 2 * (m : ℝ) ^ 3 := by
      simpa [R] using (show (r : ℝ) ≤ (2 * R m : ℕ) by exact_mod_cast hr_le)
    linarith
  have hm3 : 2 * (m : ℝ) + 3 ≤ 5 * (m : ℝ) := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    linarith
  have hlog4 : Real.log (2 * (X m : ℝ)) ^ 4 ≤ (24 : ℝ) ^ 4 * (m : ℝ) :=
    log_two_mul_X_pow_four_le hm2
  have hdiff := abs_rawErr_sub_cutErr_le (r := r) hm1 hn2
  have h1 : (rawErr r n - cutErr m r n) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 3) ^ 2 * Real.log (2 * (X m : ℝ)) ^ 4 := by
    have h0 : (rawErr r n - cutErr m r n) ^ 2 ≤
        (((r : ℝ) + 1) * (2 * (m : ℝ) + 3) * Real.log (2 * (X m : ℝ)) ^ 2) ^ 2 := by
      rw [← sq_abs (rawErr r n - cutErr m r n)]
      gcongr
    calc
      (rawErr r n - cutErr m r n) ^ 2
          ≤ (((r : ℝ) + 1) * (2 * (m : ℝ) + 3) * Real.log (2 * (X m : ℝ)) ^ 2) ^ 2 := h0
      _ = ((r : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 3) ^ 2 * Real.log (2 * (X m : ℝ)) ^ 4 := by ring
  set K : ℝ := (24 : ℝ) ^ 4
  calc
    2 * (rawErr r n - cutErr m r n) ^ 2
        ≤ 2 * (((r : ℝ) + 1) ^ 2 * (2 * (m : ℝ) + 3) ^ 2 * Real.log (2 * (X m : ℝ)) ^ 4) :=
      mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ ≤ 2 * ((3 * (m : ℝ) ^ 3) ^ 2 * (5 * (m : ℝ)) ^ 2 * (K * (m : ℝ))) := by
      gcongr
    _ = (450 * K) * (m : ℝ) ^ 9 := by ring
    _ ≤ (ε * (m : ℝ)) * (m : ℝ) ^ 9 := by gcongr
    _ = ε * (X m : ℝ) ^ 2 := by simp only [X, Nat.cast_pow]; ring

private lemma sum_rawErr_sq_le {m r : ℕ} {ε : ℝ}
    (hsq : ∀ n ∈ Ioc (X m) (2 * X m),
      2 * (rawErr r n - cutErr m r n) ^ 2 ≤ ε * (X m : ℝ) ^ 2) :
    (∑ n ∈ (Ioc (X m) (2 * X m)).filter (fun n => Even n ∧ ¬ r ∣ n), rawErr r n ^ 2) ≤
      2 * (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) + ε * (X m : ℝ) ^ 3 := by
  calc
    (∑ n ∈ (Ioc (X m) (2 * X m)).filter (fun n => Even n ∧ ¬ r ∣ n), rawErr r n ^ 2)
        ≤ ∑ n ∈ Ioc (X m) (2 * X m), rawErr r n ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ ≤ ∑ n ∈ Ioc (X m) (2 * X m),
          (2 * cutErr m r n ^ 2 + 2 * (rawErr r n - cutErr m r n) ^ 2) :=
      sum_le_sum fun n _ => sq_le_two_sq_add_two_sub_sq (rawErr r n) (cutErr m r n)
    _ = 2 * (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) +
          ∑ n ∈ Ioc (X m) (2 * X m), 2 * (rawErr r n - cutErr m r n) ^ 2 := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ 2 * (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) +
          ∑ _n ∈ Ioc (X m) (2 * X m), ε * (X m : ℝ) ^ 2 := add_le_add le_rfl (sum_le_sum hsq)
    _ = 2 * (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) + ε * (X m : ℝ) ^ 3 := by
      rw [sum_const, Nat.card_Ioc, show 2 * X m - X m = X m by omega, nsmul_eq_mul]
      congr 1
      ring

theorem raw_trunc (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ r ∈ primeMods m,
      (∑ n ∈ (Ioc (X m) (2 * X m)).filter (fun n => Even n ∧ ¬ r ∣ n), rawErr r n ^ 2) ≤
        2 * (∑ n ∈ Ioc (X m) (2 * X m), cutErr m r n ^ 2) + ε * (X m : ℝ) ^ 3 := by
  set C : ℝ := 450 * (24 : ℝ) ^ 4
  refine eventually_atTop.mpr ⟨max 2 (Nat.ceil (C / ε)), fun m hm r hr => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmε : C ≤ ε * (m : ℝ) := by
    have hceil : C / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm)
    simpa [mul_comm] using (div_le_iff₀ he).mp hceil
  have hr_le : r ≤ 2 * R m := (mem_Ioc.mp (mem_filter.mp hr).1).2
  exact sum_rawErr_sq_le fun n hn =>
    rawErr_sub_cutErr_sq_le hm2 hr_le (mem_Ioc.mp hn).2 hmε

end
end GBDiag
