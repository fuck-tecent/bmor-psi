import Mathlib

lemma d03aWindowSummable (φ : ℝ → ℝ) (Y : ℝ) (hY : 2 ≤ Y)
    (hφ : ∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) (A : ℕ → ℝ) :
    Summable (fun n : ℕ => φ (Real.log ((n+1 : ℕ) : ℝ) / Real.log Y) * A n) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Y^2)
  apply summable_of_ne_finset_zero (s := Finset.range N)
  intro n hn
  have hnN : N ≤ n := Nat.le_of_not_gt (by simpa using hn)
  have hYn : Y^2 < ((n+1 : ℕ) : ℝ) := by
    exact hN.trans_le (by exact_mod_cast Nat.le_add_right_of_le hnN)
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlog := Real.log_lt_log (by positivity : 0 < Y^2) hYn
  rw [Real.log_pow] at hlog
  have hr : 2 < Real.log ((n+1 : ℕ) : ℝ) / Real.log Y :=
    (lt_div_iff₀ hlY).mpr (by simpa using hlog)
  rw [hφ _ (Or.inr hr), zero_mul]

lemma d03aLBound (Y : ℝ) (hY : 2 ≤ Y) :
    ((⌊Real.logb 2 (8 * Y^4)⌋₊ + 1 : ℕ) : ℝ) ≤ 12 * Real.log Y := by
  have hy : 0 < Y := by linarith
  have h2 : (2/3 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hp : 0 < Real.log 2 := by linarith
  have he : Real.logb 2 (8 * Y^4) = 3 + 4 * Real.log Y / Real.log 2 := by
    rw [Real.logb, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      convert Real.log_pow (2 : ℝ) 3 using 1; norm_num
    rw [h8]
    field_simp
    ring
  have hlogYnon : 0 ≤ Real.log Y := hp.le.trans hlY
  have hnon : 0 ≤ Real.logb 2 (8 * Y^4) := by rw [he]; positivity
  have hf : ((⌊Real.logb 2 (8 * Y^4)⌋₊ : ℕ) : ℝ) ≤ 3 + 4 * Real.log Y / Real.log 2 :=
    (Nat.floor_le hnon).trans_eq he
  have hd : 4 * Real.log Y / Real.log 2 ≤ 6 * Real.log Y := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  push_cast
  linarith

lemma d03aAveraging (w : ℕ → ℝ) (L : ℕ) (F I : ℕ → ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hS : ∀ A : ℕ → ℝ, Summable (fun n => w n * A n))
    (hF : ∀ m, m ≤ L → (∑' n, w n * F m n) ≤ B * (2 : ℝ)^m * (m+1))
    (hI : ∀ m, m < L → (∑' n, w n * I m n) ≤ B * (m+1)) :
    (∑' n, w n * ((∑ m ∈ Finset.range (L+1), F m n / (2 : ℝ)^m) +
      ∑ m ∈ Finset.range L, I m n)) ≤ 2 * B * (L+1)^2 := by
  have hpoint (n : ℕ) :
      w n * ((∑ m ∈ Finset.range (L+1), F m n / (2 : ℝ)^m) +
        ∑ m ∈ Finset.range L, I m n) =
      (∑ m ∈ Finset.range (L+1), w n * F m n / (2 : ℝ)^m) +
        ∑ m ∈ Finset.range L, w n * I m n := by
    simp only [mul_add, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    ring
  simp_rw [hpoint]
  have hsF : ∀ m ∈ Finset.range (L+1), Summable (fun n => w n * F m n / (2 : ℝ)^m) :=
    fun m _ => (hS (F m)).div_const _
  have hsI : ∀ m ∈ Finset.range L, Summable (fun n => w n * I m n) :=
    fun m _ => hS (I m)
  have hsf : Summable (fun n => ∑ m ∈ Finset.range (L+1), w n * F m n / (2 : ℝ)^m) := by
    convert hS (fun n => ∑ m ∈ Finset.range (L+1), F m n / (2 : ℝ)^m) using 1
    ext n
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  have hsi : Summable (fun n => ∑ m ∈ Finset.range L, w n * I m n) := by
    simpa only [Finset.mul_sum] using hS (fun n => ∑ m ∈ Finset.range L, I m n)
  rw [hsf.tsum_add hsi, Summable.tsum_finsetSum hsF, Summable.tsum_finsetSum hsI]
  have hleft : (∑ m ∈ Finset.range (L+1), ∑' n, w n * F m n / (2 : ℝ)^m) ≤
      (L+1) * (B * (L+1)) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range (L+1), B * (L+1) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [tsum_div_const]
        have hmL : m ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
        calc
          _ ≤ (B * (2 : ℝ)^m * (m+1)) / (2 : ℝ)^m :=
            div_le_div_of_nonneg_right (hF m hmL) (by positivity)
          _ = B * (m+1) := by field_simp
          _ ≤ B * (L+1) := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.add_le_add_right hmL 1) hB
      _ = _ := by simp
  have hright : (∑ m ∈ Finset.range L, ∑' n, w n * I m n) ≤
      L * (B * (L+1)) := by
    calc
      _ ≤ ∑ _m ∈ Finset.range L, B * (L+1) := by
        apply Finset.sum_le_sum
        intro m hm
        have hmL := Finset.mem_range.mp hm
        exact (hI m hmL).trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast Nat.add_le_add_right hmL.le 1) hB)
      _ = _ := by simp
  nlinarith [mul_nonneg hB (sq_nonneg (L+1 : ℝ))]


theorem Conjectures.TriangleLogSaving.D03a : (∀ (φ : ℝ → ℝ) (F : ℝ → ℝ → ℝ) (Y c C0 : ℝ),
  2 ≤ Y → 0 < c → c ≤ 2 → 0 ≤ C0 →
  (∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1) →
  (∀ x : ℝ, x < 1 ∨ 2 < x → φ x = 0) →
  (∀ x t : ℝ, 0 ≤ F x t) →
  let L : ℕ := ⌊Real.logb 2 (8 * Y ^ 4)⌋₊
  let Iblock : ℝ → ℕ → ℝ := fun x m =>
    ∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F x t / t ^ 2
  (∀ x : ℝ, ∀ m : ℕ, m < L → 0 ≤ Iblock x m) →
  (∀ m : ℕ, m ≤ L →
    (∑' n : ℕ,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        F (c * ((n + 1 : ℕ) : ℝ)) ((2 : ℝ) ^ m) / ((n + 1 : ℕ) : ℝ))
      ≤ C0 * ((2 : ℝ) ^ m * ((m + 1 : ℕ) : ℝ)) * Real.log Y) →
  (∀ m : ℕ, m < L →
    (∑' n : ℕ,
      φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
        Iblock (c * ((n + 1 : ℕ) : ℝ)) m / ((n + 1 : ℕ) : ℝ))
      ≤ C0 * ((m + 1 : ℕ) : ℝ) * Real.log Y) →
  let S : ℝ → ℝ := fun x =>
    (∑ m ∈ Finset.range (L + 1), F x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m) +
    (∑ m ∈ Finset.range L, Iblock x m)
  (∑' n : ℕ,
    φ (Real.log ((n + 1 : ℕ) : ℝ) / Real.log Y) *
      S (c * ((n + 1 : ℕ) : ℝ)) /
      (((n + 1 : ℕ) : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ)) ^ 2))
    ≤ 400 * C0 * Real.log Y) := by
  intro φ F Y c C0 hY hc hc2 hC0 hφ hsupp hF L Iblock hI hE hB S
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  let w : ℕ → ℝ := fun n => φ (Real.log ((n+1 : ℕ) : ℝ) / Real.log Y) / ((n+1 : ℕ) : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := div_nonneg (hφ _).1 (by positivity)
  have hsum (A : ℕ → ℝ) : Summable (fun n => w n * A n) := by
    convert d03aWindowSummable φ Y hY hsupp (fun n => A n / ((n+1 : ℕ) : ℝ)) using 1
    ext n
    dsimp only [w]
    ring
  have hSn (n : ℕ) : 0 ≤ S (c * ((n+1 : ℕ) : ℝ)) := by
    dsimp only [S]
    apply add_nonneg
    · apply Finset.sum_nonneg
      intro m _
      exact div_nonneg (hF _ _) (by positivity)
    · apply Finset.sum_nonneg
      intro m hm
      exact hI _ m (Finset.mem_range.mp hm)
  have hpoint (n : ℕ) : w n * S (c * ((n+1 : ℕ) : ℝ)) /
      (Real.log ((n+1 : ℕ) : ℝ))^2 ≤
      w n * S (c * ((n+1 : ℕ) : ℝ)) / (Real.log Y)^2 := by
    by_cases hz : φ (Real.log ((n+1 : ℕ) : ℝ) / Real.log Y) = 0
    · have hw0 : w n = 0 := by dsimp only [w]; rw [hz]; simp
      rw [hw0]
      simp
    · have hr : 1 ≤ Real.log ((n+1 : ℕ) : ℝ) / Real.log Y := by
        by_contra hh
        exact hz (hsupp _ (Or.inl (lt_of_not_ge hh)))
      have hlog : Real.log Y ≤ Real.log ((n+1 : ℕ) : ℝ) := by
        simpa using (le_div_iff₀ hlY).mp hr
      apply div_le_div_of_nonneg_left (mul_nonneg (hw n) (hSn n)) (by positivity)
      nlinarith
  have hcompare := Summable.tsum_le_tsum hpoint
    (by simpa only [mul_div_assoc] using hsum (fun n => S (c * ((n+1 : ℕ) : ℝ)) /
      (Real.log ((n+1 : ℕ) : ℝ))^2))
    (by simpa only [mul_div_assoc] using hsum (fun n => S (c * ((n+1 : ℕ) : ℝ)) /
      (Real.log Y)^2))
  rw [tsum_div_const] at hcompare
  have haverage : (∑' n, w n * S (c * ((n+1 : ℕ) : ℝ))) ≤
      2 * (C0 * Real.log Y) * (L+1 : ℝ)^2 := by
    apply d03aAveraging w L
      (fun m n => F (c * ((n+1 : ℕ) : ℝ)) ((2 : ℝ)^m))
      (fun m n => Iblock (c * ((n+1 : ℕ) : ℝ)) m) (C0 * Real.log Y)
      (by positivity) hsum
    · intro m hm
      convert hE m hm using 1
      · congr 1
        ext n
        dsimp only [w]
        ring
      · push_cast
        ring
    · intro m hm
      convert hB m hm using 1
      · congr 1
        ext n
        dsimp only [w]
        ring
      · push_cast
        ring
  have hL : (L+1 : ℝ) ≤ 12 * Real.log Y := by
    simpa only [Nat.cast_add, Nat.cast_one] using d03aLBound Y hY
  have hLs : (L+1 : ℝ)^2 ≤ 144 * (Real.log Y)^2 := by nlinarith
  have hbound : 2 * (C0 * Real.log Y) * (L+1 : ℝ)^2 / (Real.log Y)^2 ≤
      400 * C0 * Real.log Y := by
    calc
      _ ≤ (2 * (C0 * Real.log Y) * (144 * (Real.log Y)^2)) / (Real.log Y)^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLs (by positivity)) (by positivity)
      _ = 288 * C0 * Real.log Y := by field_simp; ring
      _ ≤ _ := by nlinarith [mul_nonneg hC0 hlY.le]
  calc
    _ = ∑' n, w n * S (c * ((n+1 : ℕ) : ℝ)) / (Real.log ((n+1 : ℕ) : ℝ))^2 := by
      congr 1
      ext n
      dsimp only [w]
      ring
    _ ≤ (∑' n, w n * S (c * ((n+1 : ℕ) : ℝ))) / (Real.log Y)^2 := hcompare
    _ ≤ 2 * (C0 * Real.log Y) * (L+1 : ℝ)^2 / (Real.log Y)^2 :=
      div_le_div_of_nonneg_right haverage (by positivity)
    _ ≤ _ := hbound
