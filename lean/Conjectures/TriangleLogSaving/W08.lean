import Mathlib

namespace Conjectures.TriangleLogSaving.W08Aux

lemma two_le_log_of_ge_sixteen {N : ℕ} (hN : 16 ≤ N) : (2 : ℝ) ≤ Real.log (N : ℝ) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have h16 : (2 : ℝ) ≤ Real.log (16 : ℝ) := by
    have hpow : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [hpow, Real.log_pow]
    push_cast
    linarith
  have hle : Real.log (16 : ℝ) ≤ Real.log (N : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hN
  linarith

lemma folded_sum_M (f : ℕ → ℝ) (n : ℕ) :
    (∑ x ∈ Finset.Ico 1 n, f x * f (n - x)) =
    ∑ x ∈ Finset.Icc 1 (n / 2), (if x + x = n then (1 : ℝ) else 2) * f x * f (n - x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hsplit : Finset.Ico 1 n = Finset.Icc 1 (n / 2) ∪ Finset.Ico (n / 2 + 1) n := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (n / 2)) (Finset.Ico (n / 2 + 1) n) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hsecond :
      (∑ x ∈ Finset.Ico (n / 2 + 1) n, f x * f (n - x)) =
      ∑ x ∈ Finset.Icc 1 (n / 2), (if x + x = n then (0 : ℝ) else 1) * f x * f (n - x) := by
    have hfilter_eq :
        (∑ x ∈ Finset.Icc 1 (n / 2), (if x + x = n then (0 : ℝ) else 1) * f x * f (n - x)) =
        ∑ x ∈ (Finset.Icc 1 (n / 2)).filter (fun x => x + x ≠ n), f x * f (n - x) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x + x = n <;> simp [hx]
    rw [hfilter_eq]
    apply Finset.sum_nbij (fun y => n - y)
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro y1 hy1 y2 hy2 h
      simp only [Finset.mem_coe, Finset.mem_Ico] at hy1 hy2
      dsimp only at h
      omega
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx
      refine ⟨n - x, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · intro y hy
      simp only [Finset.mem_Ico] at hy
      have hsub : n - (n - y) = y := by omega
      rw [hsub, mul_comm]
  rw [hsecond, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x + x = n
  · simp [hx]
  · simp [hx]; ring

lemma abs_D_le {N h y : ℕ} (hN : 16 ≤ N) (hy : y < 2 * N) :
    |∑ a ∈ Finset.Ioc (y - h) y, (ArithmeticFunction.vonMangoldt a - (1 : ℝ))| ≤
      2 * (h : ℝ) * Real.log (N : ℝ) := by
  set L : ℝ := Real.log (N : ℝ)
  have hL2 : 2 ≤ L := two_le_log_of_ge_sixteen hN
  calc
    |∑ a ∈ Finset.Ioc (y - h) y, (ArithmeticFunction.vonMangoldt a - (1 : ℝ))|
      ≤ ∑ a ∈ Finset.Ioc (y - h) y, |ArithmeticFunction.vonMangoldt a - (1 : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ Finset.Ioc (y - h) y, (2 * L) := by
        apply Finset.sum_le_sum
        intro a ha
        simp only [Finset.mem_Ioc] at ha
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
        have ha_lt : (a : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
          have h1 : a ≤ 2 * N := by omega
          have h2 : 2 * N ≤ N * N := by nlinarith
          have h3 : a ≤ N ^ 2 := by nlinarith
          exact_mod_cast h3
        have hΛ_nonneg : 0 ≤ ArithmeticFunction.vonMangoldt a :=
          ArithmeticFunction.vonMangoldt_nonneg
        have hΛ_le : ArithmeticFunction.vonMangoldt a ≤ 2 * L := by
          calc
            ArithmeticFunction.vonMangoldt a ≤ Real.log (a : ℝ) :=
              ArithmeticFunction.vonMangoldt_le_log
            _ ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) := Real.log_le_log ha_pos ha_lt
            _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
        rw [abs_le]
        constructor <;> linarith
    _ = ((Finset.Ioc (y - h) y).card : ℝ) * (2 * L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (h : ℝ) * (2 * L) := by
        have hcard : (Finset.Ioc (y - h) y).card ≤ h := by
          rw [Nat.card_Ioc]
          omega
        gcongr
    _ = 2 * (h : ℝ) * L := by ring

lemma sq_sum_split (S : Finset ℕ) (g : ℕ → ℝ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ x ∈ S, g x) ^ 2 =
    (∑ x ∈ S, (g x) ^ 2) +
    2 * (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ P x y then g x * g y else 0) +
    2 * (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ¬ P x y then g x * g y else 0) := by
  have hsq : (∑ x ∈ S, g x) ^ 2 = ∑ x ∈ S, ∑ y ∈ S, g x * g y := by
    rw [sq, Finset.sum_mul_sum]
  have htri :
      (∑ x ∈ S, ∑ y ∈ S, g x * g y) =
      (∑ x ∈ S, (g x) ^ 2) +
      (∑ x ∈ S, ∑ y ∈ S, if x < y then g x * g y else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if y < x then g x * g y else 0) := by
    have hdiag : (∑ x ∈ S, (g x) ^ 2) = ∑ x ∈ S, ∑ y ∈ S, if x = y then g x * g y else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.sum_ite_eq, sq]
      simp [hx]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have h1 : ¬ x = y := ne_of_lt hlt
      have h2 : ¬ y < x := not_lt.mpr (le_of_lt hlt)
      simp [hlt, h1, h2]
    · simp
    · have h1 : ¬ x = y := ne_of_gt hgt
      have h2 : ¬ x < y := not_lt.mpr (le_of_lt hgt)
      simp [hgt, h1, h2]
  have hsym :
      (∑ x ∈ S, ∑ y ∈ S, if y < x then g x * g y else 0) =
      (∑ x ∈ S, ∑ y ∈ S, if x < y then g x * g y else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : x < y <;> simp [h, mul_comm]
  have hPsplit :
      (∑ x ∈ S, ∑ y ∈ S, if x < y then g x * g y else 0) =
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ P x y then g x * g y else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ¬ P x y then g x * g y else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h1 : x < y <;> by_cases h2 : P x y <;> simp [h1, h2]
  rw [hsq, htri, hsym, hPsplit]
  ring

lemma short_pairs_bound (S : Finset ℕ) (g : ℕ → ℝ) (R : ℝ) (hR : 0 ≤ R) :
    2 * (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then g x * g y else 0) ≤
    2 * R * ∑ x ∈ S, (g x) ^ 2 := by
  have h1 :
      2 * (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then g x * g y else 0) ≤
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then (g x) ^ 2 else 0) +
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then (g y) ^ 2 else 0) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro y _
    by_cases h : x < y ∧ ((y - x : ℕ) : ℝ) < R
    · simp only [h, and_self, ↓reduceIte]
      nlinarith [sq_nonneg (g x - g y)]
    · simp [h]
  have hpart1 :
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then (g x) ^ 2 else 0) ≤
      R * ∑ x ∈ S, (g x) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        ((S.filter fun y => x < y ∧ ((y - x : ℕ) : ℝ) < R).card : ℝ) ≤ R := by
      have hcard_nat :
          (S.filter fun y => x < y ∧ ((y - x : ℕ) : ℝ) < R).card ≤ ⌊R⌋₊ := by
        have hsub :
            (S.filter fun y => x < y ∧ ((y - x : ℕ) : ℝ) < R).card ≤
              (Finset.Icc 1 ⌊R⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun y => y - x)
          · intro y hy
            simp only [Finset.mem_coe, Finset.mem_filter] at hy
            simp only [Finset.mem_coe, Finset.mem_Icc]
            refine ⟨by omega, ?_⟩
            exact Nat.le_floor (le_of_lt hy.2.2)
          · intro y1 hy1 y2 hy2 h
            simp only [Finset.mem_coe, Finset.mem_filter] at hy1 hy2
            dsimp only at h
            omega
        simpa [Nat.card_Icc] using hsub
      calc
        ((S.filter fun y => x < y ∧ ((y - x : ℕ) : ℝ) < R).card : ℝ)
          ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ R := Nat.floor_le hR
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hpart2 :
      (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ ((y - x : ℕ) : ℝ) < R then (g y) ^ 2 else 0) ≤
      R * ∑ y ∈ S, (g y) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard :
        ((S.filter fun x => x < y ∧ ((y - x : ℕ) : ℝ) < R).card : ℝ) ≤ R := by
      have hcard_nat :
          (S.filter fun x => x < y ∧ ((y - x : ℕ) : ℝ) < R).card ≤ ⌊R⌋₊ := by
        have hsub :
            (S.filter fun x => x < y ∧ ((y - x : ℕ) : ℝ) < R).card ≤
              (Finset.Icc 1 ⌊R⌋₊).card := by
          apply Finset.card_le_card_of_injOn (fun x => y - x)
          · intro x hx
            simp only [Finset.mem_coe, Finset.mem_filter] at hx
            simp only [Finset.mem_coe, Finset.mem_Icc]
            refine ⟨by omega, ?_⟩
            exact Nat.le_floor (le_of_lt hx.2.2)
          · intro x1 hx1 x2 hx2 h
            simp only [Finset.mem_coe, Finset.mem_filter] at hx1 hx2
            dsimp only at h
            omega
        simpa [Nat.card_Icc] using hsub
      calc
        ((S.filter fun x => x < y ∧ ((y - x : ℕ) : ℝ) < R).card : ℝ)
          ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hcard_nat
        _ ≤ R := Nat.floor_le hR
    exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  linarith

lemma long_pairs_eq_sum_band {N : ℕ} (S : Finset ℕ) (hS : ∀ y ∈ S, y < N)
    (g : ℕ → ℝ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (∑ x ∈ S, ∑ y ∈ S, if x < y ∧ P x y then g x * g y else 0) =
    ∑ j ∈ Finset.range N,
      ∑ x ∈ S, ∑ y ∈ S,
        if x < y ∧ (2 : ℕ) ^ j ≤ y - x ∧ y - x < 2 * 2 ^ j ∧ P x y then g x * g y else 0 := by
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : x < y ∧ P x y
  · have hpos : 0 < y - x := by omega
    have hltN : y - x < N := by
      have hyN := hS y hy
      omega
    set j0 := Nat.log 2 (y - x)
    have hj0_mem : j0 ∈ Finset.range N := by
      rw [Finset.mem_range]
      have h1 : j0 < 2 ^ j0 := Nat.lt_two_pow_self
      have h2 : 2 ^ j0 ≤ y - x := Nat.pow_log_le_self 2 (by omega)
      omega
    have hj0_lo : (2 : ℕ) ^ j0 ≤ y - x := Nat.pow_log_le_self 2 (by omega)
    have hj0_hi : y - x < 2 * 2 ^ j0 := by
      have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (y - x)
      simpa [pow_succ, mul_comm] using h
    rw [Finset.sum_eq_single j0]
    · simp [hxy.1, hxy.2, hj0_lo, hj0_hi]
    · intro j _ hne
      have hnot : ¬ ((2 : ℕ) ^ j ≤ y - x ∧ y - x < 2 * 2 ^ j) := by
        rintro ⟨hlo, hhi⟩
        apply hne
        have h1 : j ≤ j0 := Nat.le_log_of_pow_le (by norm_num) hlo
        have h2 : y - x < 2 ^ (j + 1) := by simpa [pow_succ, mul_comm] using hhi
        have h3 : j0 < j + 1 := Nat.log_lt_of_lt_pow (by omega) h2
        omega
      split_ifs with hc
      · exfalso; exact hnot ⟨hc.2.1, hc.2.2.1⟩
      · rfl
    · intro hnot
      exact False.elim (hnot hj0_mem)
  · simp only [hxy, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with hc
    · exfalso; exact hxy ⟨hc.1, hc.2.2.2⟩
    · rfl

lemma sum_two_pow_I_le {N : ℕ} (hN : 16 ≤ N) :
    let L := Real.log (N : ℝ)
    let I := (Finset.range N).filter fun i =>
      4 * 2 ^ i ≤ N ∧ L ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i * L ^ 2 ≤ (N : ℝ)
    (∑ i ∈ I, (2 : ℝ) ^ i) * L ^ 2 ≤ 2 * (N : ℝ) := by
  intro L I
  have hL2 : 2 ≤ L := two_le_log_of_ge_sixteen hN
  by_cases hI : I.Nonempty
  · set m := I.max' hI
    have hm_mem : m ∈ I := Finset.max'_mem I hI
    have hm_bound : (2 : ℝ) ^ m * L ^ 2 ≤ (N : ℝ) := (Finset.mem_filter.mp hm_mem).2.2.2
    have hsub : I ⊆ Finset.range (m + 1) := by
      intro i hi
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' I i hi)
    have hsum_le : (∑ i ∈ I, (2 : ℝ) ^ i) ≤ 2 * (2 : ℝ) ^ m := by
      calc
        ∑ i ∈ I, (2 : ℝ) ^ i
          ≤ ∑ i ∈ Finset.range (m + 1), (2 : ℝ) ^ i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hsub
            intro _ _ _; positivity
        _ = (2 : ℝ) ^ (m + 1) - 1 := by
            have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (m + 1)
            linarith
        _ ≤ 2 * (2 : ℝ) ^ m := by
            rw [pow_succ]
            linarith
    have hL2_nonneg : 0 ≤ L ^ 2 := sq_nonneg L
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hI]
    simp

lemma card_I_le {N : ℕ} (hN : 16 ≤ N) :
    let L := Real.log (N : ℝ)
    let I := (Finset.range N).filter fun i =>
      4 * 2 ^ i ≤ N ∧ L ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i * L ^ 2 ≤ (N : ℝ)
    (I.card : ℝ) ≤ 3 * L := by
  intro L I
  have hL2 : 2 ≤ L := two_le_log_of_ge_sixteen hN
  have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [one_div, Real.log_inv]
    linarith
  have hsub : I ⊆ Finset.range (⌊2 * L⌋₊ + 1) := by
    intro i hi
    rw [Finset.mem_range]
    have hi_le : 2 ^ i ≤ N := by
      have h := (Finset.mem_filter.mp hi).2.1
      omega
    have hlog_le : (i : ℝ) * Real.log 2 ≤ L := by
      have h1 : Real.log ((2 : ℝ) ^ i) ≤ Real.log (N : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast hi_le
      simpa [Real.log_pow] using h1
    have hi_real : (i : ℝ) ≤ 2 * L := by
      have hi_nonneg : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
      nlinarith
    exact Nat.lt_succ_of_le (Nat.le_floor hi_real)
  have hcard : I.card ≤ ⌊2 * L⌋₊ + 1 := by
    calc
      I.card ≤ (Finset.range (⌊2 * L⌋₊ + 1)).card := Finset.card_le_card hsub
      _ = ⌊2 * L⌋₊ + 1 := Finset.card_range _
  have hfloor : (⌊2 * L⌋₊ : ℝ) ≤ 2 * L := Nat.floor_le (by linarith)
  have hcard_real : (I.card : ℝ) ≤ (⌊2 * L⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

lemma markov_card_le {J : Finset ℕ} {f : ℕ → ℝ} {u : ℝ} (hu : 0 < u) :
    ((J.filter fun d => u < |f d|).card : ℝ) * u ^ 2 ≤ ∑ d ∈ J, (f d) ^ 2 := by
  calc
    ((J.filter fun d => u < |f d|).card : ℝ) * u ^ 2
      = ∑ _d ∈ J.filter fun d => u < |f d|, u ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ J.filter fun d => u < |f d|, (f d) ^ 2 := by
        apply Finset.sum_le_sum
        intro d hd
        have hlt : u < |f d| := (Finset.mem_filter.mp hd).2
        have hsq : u ^ 2 ≤ |f d| ^ 2 := by nlinarith [abs_nonneg (f d)]
        simpa [sq_abs] using hsq
    _ ≤ ∑ d ∈ J, (f d) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro _ _ _; exact sq_nonneg _

end Conjectures.TriangleLogSaving.W08Aux

open Conjectures.TriangleLogSaving.W08Aux in
theorem Conjectures.TriangleLogSaving.W08 : ((
  RiemannHypothesis →
  let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
  let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  (∀ h : ℕ, 1 ≤ h → h ≤ N →
   (∑ x ∈ Finset.Ico 1 N, (D h x)^2) ≤ C*h*N*(Real.log (2*(N:ℝ)/h))^2) ∧
  (∀ h d : ℕ, 4*h ≤ N → 1 ≤ d → d ≤ h →
   |M h (N+d) + M h (N-d) - 2*M h N| ≤ C*d*N*(Real.log N)^2)
) →
(
  RiemannHypothesis →
  let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  let L := Real.log N
  let I := (Finset.range N).filter fun i =>
    4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
  let box := fun n : ℕ => Finset.Icc 1 (n/2)
  let F := fun h n x : ℕ => (if x+x = n then (1:ℝ) else 2) * D h x * D h (n-x)
  let band := fun h n j : ℕ =>
   ∑ x ∈ box n, ∑ y ∈ box n,
    if x < y ∧ (2:ℕ)^j ≤ y-x ∧ y-x < 2*2^j ∧
       (N:ℝ) ≤ h*L^3*((y-x:ℕ):ℝ) then F h n x * F h n y else 0
  (∑ i ∈ I, let h := 2^i
            (∑ j ∈ Finset.range N,
             |∑ d ∈ Finset.Icc 1 h, (band h (N+d) j + band h (N-d) j)|)
               / ((h:ℝ)^3 * (N:ℝ)^2)) ≤ C*L^2
) →
(
  RiemannHypothesis →
  let z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  let D := fun h x : ℕ => ∑ a ∈ Finset.Ioc (x-h) x, z a
  let M := fun h n : ℕ => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n-x)
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 16 ≤ N →
  let L := Real.log N
  let I := (Finset.range N).filter fun i =>
    4*2^i ≤ N ∧ L ≤ (2:ℝ)^i ∧ (2:ℝ)^i*L^2 ≤ N
  let A := fun h n : ℕ => M h n / ((h:ℝ)*N)
  ∀ u : ℝ, L ≤ u →
   (∑ i ∈ I, let h := 2^i
             let J := Finset.Icc 1 h
             (((J.filter fun d => u < |A h (N+d)|).card:ℝ) +
              ((J.filter fun d => u < |A h (N-d)|).card:ℝ)) / (h:ℝ))
     ≤ C*L^2/u^2
)) := by
  intro hH1 hH2 hRH
  obtain ⟨C₁, hC₁, h1⟩ := hH1 hRH
  obtain ⟨C₂, hC₂, h2⟩ := hH2 hRH
  refine ⟨2048 * C₁ + 2 * C₂, by positivity, ?_⟩
  intro N hN
  dsimp only
  set z : ℕ → ℝ := fun a => ArithmeticFunction.vonMangoldt a - 1
  set D : ℕ → ℕ → ℝ := fun h x => ∑ a ∈ Finset.Ioc (x - h) x, z a
  set M : ℕ → ℕ → ℝ := fun h n => ∑ x ∈ Finset.Ico 1 n, D h x * D h (n - x)
  set L : ℝ := Real.log (N : ℝ)
  set I : Finset ℕ := (Finset.range N).filter fun i =>
    4 * 2 ^ i ≤ N ∧ L ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ i * L ^ 2 ≤ (N : ℝ)
  set A : ℕ → ℕ → ℝ := fun h n => M h n / ((h : ℝ) * (N : ℝ))
  set box : ℕ → Finset ℕ := fun n => Finset.Icc 1 (n / 2)
  set F : ℕ → ℕ → ℕ → ℝ := fun h n x => (if x + x = n then (1 : ℝ) else 2) * D h x * D h (n - x)
  set band : ℕ → ℕ → ℕ → ℝ := fun h n j =>
    ∑ x ∈ box n, ∑ y ∈ box n,
      if x < y ∧ (2 : ℕ) ^ j ≤ y - x ∧ y - x < 2 * 2 ^ j ∧
        (N : ℝ) ≤ (h : ℝ) * L ^ 3 * ((y - x : ℕ) : ℝ) then F h n x * F h n y else 0
  have hL2 : 2 ≤ L := two_le_log_of_ge_sixteen hN
  have hLpos : 0 < L := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hband_budget :
      (∑ i ∈ I, let h := 2 ^ i
        (∑ j ∈ Finset.range N,
          |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)|) /
        ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) ≤ C₂ * L ^ 2 := h2 N hN
  have hDsq_2N : ∀ h : ℕ, 1 ≤ h → h ≤ N → L ≤ (h : ℝ) →
      (∑ x ∈ Finset.Ico 1 (2 * N), (D h x) ^ 2) ≤ 8 * C₁ * (h : ℝ) * (N : ℝ) * L ^ 2 := by
    intro h hh1 hhN hhL
    have hraw := (h1 (2 * N) (by omega)).1 h hh1 (by omega)
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have harg_ge : (1 : ℝ) ≤ 2 * ((2 * N : ℕ) : ℝ) / (h : ℝ) := by
      rw [le_div_iff₀ hhpos]
      push_cast
      have : (h : ℝ) ≤ (N : ℝ) := by exact_mod_cast hhN
      linarith
    have harg_le : 2 * ((2 * N : ℕ) : ℝ) / (h : ℝ) ≤ (N : ℝ) ^ (2 : ℕ) := by
      rw [div_le_iff₀ hhpos]
      push_cast
      have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hlog_nonneg : 0 ≤ Real.log (2 * ((2 * N : ℕ) : ℝ) / (h : ℝ)) :=
      Real.log_nonneg harg_ge
    have hlog_le : Real.log (2 * ((2 * N : ℕ) : ℝ) / (h : ℝ)) ≤ 2 * L := by
      calc
        Real.log (2 * ((2 * N : ℕ) : ℝ) / (h : ℝ))
          ≤ Real.log ((N : ℝ) ^ (2 : ℕ)) := Real.log_le_log (by linarith) harg_le
        _ = 2 * L := by rw [Real.log_pow]; push_cast; rfl
    have hlog_sq : (Real.log (2 * ((2 * N : ℕ) : ℝ) / (h : ℝ))) ^ 2 ≤ 4 * L ^ 2 := by
      nlinarith
    calc
      ∑ x ∈ Finset.Ico 1 (2 * N), (D h x) ^ 2
        ≤ C₁ * (h : ℝ) * ((2 * N : ℕ) : ℝ) * (Real.log (2 * ((2 * N : ℕ) : ℝ) / (h : ℝ))) ^ 2 :=
          hraw
      _ ≤ C₁ * (h : ℝ) * ((2 * N : ℕ) : ℝ) * (4 * L ^ 2) := by
          gcongr
      _ = 8 * C₁ * (h : ℝ) * (N : ℝ) * L ^ 2 := by
          push_cast; ring
  have hMsq_bound : ∀ i ∈ I, ∀ n : ℕ, n < 2 * N →
      let h := 2 ^ i
      (M h n) ^ 2 ≤
        128 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4 +
        256 * C₁ * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 * L +
        2 * ∑ j ∈ Finset.range N, band h n j := by
    intro i hi n hn
    dsimp only
    set h := 2 ^ i
    have hi_props := (Finset.mem_filter.mp hi).2
    have h4h : 4 * h ≤ N := hi_props.1
    have hh1 : 1 ≤ h := Nat.one_le_pow i 2 (by norm_num)
    have hhN : h ≤ N := by omega
    have hhL : L ≤ (h : ℝ) := by simpa [h] using hi_props.2.1
    have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    have hFsq_sum : ∑ x ∈ box n, (F h n x) ^ 2 ≤ 128 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4 := by
      calc
        ∑ x ∈ box n, (F h n x) ^ 2
          ≤ ∑ x ∈ box n, (16 * (h : ℝ) ^ 2 * L ^ 2) * (D h x) ^ 2 := by
            apply Finset.sum_le_sum
            intro x hx
            have hcoeff : |(if x + x = n then (1 : ℝ) else 2)| ≤ 2 := by
              split_ifs <;> norm_num
            have hDnx : |D h (n - x)| ≤ 2 * (h : ℝ) * L := abs_D_le hN (by omega)
            have hFabs : |F h n x| ≤ 4 * (h : ℝ) * L * |D h x| := by
              calc
                |F h n x| = |(if x + x = n then (1 : ℝ) else 2)| * |D h x| * |D h (n - x)| := by
                  simp only [F, abs_mul]
                _ ≤ 2 * |D h x| * (2 * (h : ℝ) * L) := by
                  gcongr
                _ = 4 * (h : ℝ) * L * |D h x| := by ring
            have hsq : (F h n x) ^ 2 ≤ (4 * (h : ℝ) * L * |D h x|) ^ 2 := by
              rw [← sq_abs (F h n x)]
              nlinarith [abs_nonneg (F h n x)]
            calc
              (F h n x) ^ 2 ≤ (4 * (h : ℝ) * L * |D h x|) ^ 2 := hsq
              _ = 16 * (h : ℝ) ^ 2 * L ^ 2 * |D h x| ^ 2 := by ring
              _ = 16 * (h : ℝ) ^ 2 * L ^ 2 * (D h x) ^ 2 := by rw [sq_abs]
        _ = 16 * (h : ℝ) ^ 2 * L ^ 2 * ∑ x ∈ box n, (D h x) ^ 2 := by
            rw [← Finset.mul_sum]
        _ ≤ 16 * (h : ℝ) ^ 2 * L ^ 2 * ∑ x ∈ Finset.Ico 1 (2 * N), (D h x) ^ 2 := by
            gcongr
            intro x hx
            simp only [box, Finset.mem_Icc] at hx
            simp only [Finset.mem_Ico]
            omega
        _ ≤ 16 * (h : ℝ) ^ 2 * L ^ 2 * (8 * C₁ * (h : ℝ) * (N : ℝ) * L ^ 2) := by
            gcongr
            exact hDsq_2N h hh1 hhN hhL
        _ = 128 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4 := by ring
    have hMfold : M h n = ∑ x ∈ box n, F h n x := folded_sum_M (D h) n
    set R : ℝ := (N : ℝ) / ((h : ℝ) * L ^ 3)
    have hRnonneg : 0 ≤ R := by positivity
    have hsplit := sq_sum_split (box n) (F h n) (fun x y => ((y - x : ℕ) : ℝ) < R)
    have hshort := short_pairs_bound (box n) (F h n) R hRnonneg
    have hlong :
        (∑ x ∈ box n, ∑ y ∈ box n,
          if x < y ∧ ¬ ((y - x : ℕ) : ℝ) < R then F h n x * F h n y else 0) =
        ∑ j ∈ Finset.range N, band h n j := by
      have hbox_lt : ∀ y ∈ box n, y < N := by
        intro y hy
        simp only [box, Finset.mem_Icc] at hy
        omega
      rw [long_pairs_eq_sum_band (box n) hbox_lt (F h n) (fun x y => ¬ ((y - x : ℕ) : ℝ) < R)]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      have hiff : (¬ ((y - x : ℕ) : ℝ) < R) ↔ (N : ℝ) ≤ (h : ℝ) * L ^ 3 * ((y - x : ℕ) : ℝ) := by
        rw [not_lt, show R = (N : ℝ) / ((h : ℝ) * L ^ 3) from rfl, div_le_iff₀ (by positivity)]
        constructor <;> intro h' <;> linarith
      simp only [hiff]
    have hshort_val :
        2 * R * ∑ x ∈ box n, (F h n x) ^ 2 ≤ 256 * C₁ * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 * L := by
      calc
        2 * R * ∑ x ∈ box n, (F h n x) ^ 2
          ≤ 2 * R * (128 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4) := by
            gcongr
        _ = 256 * C₁ * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 * L := by
            simp only [R]
            field_simp [ne_of_gt hhpos, ne_of_gt hLpos]
            ring
    rw [hMfold, hsplit, hlong]
    linarith
  have hL2_moment :
      (∑ i ∈ I, let h := 2 ^ i
        (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
        ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) ≤ (2048 * C₁ + 2 * C₂) * L ^ 2 := by
    have hstep :
        (∑ i ∈ I, let h := 2 ^ i
          (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
          ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) ≤
        (∑ i ∈ I, 256 * C₁ * ((2 : ℝ) ^ i / (N : ℝ)) * L ^ 4) +
        (∑ _i ∈ I, 512 * C₁ * L) +
        2 * (∑ i ∈ I, let h := 2 ^ i
          (∑ j ∈ Finset.range N,
            |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)|) /
          ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i hi
      dsimp only
      set h := 2 ^ i
      have hi_props := (Finset.mem_filter.mp hi).2
      have h4h : 4 * h ≤ N := hi_props.1
      have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
      have hdenom_pos : (0 : ℝ) < (h : ℝ) ^ 3 * (N : ℝ) ^ 2 := by positivity
      have hinner :
          (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) ≤
          256 * C₁ * (h : ℝ) ^ 4 * (N : ℝ) * L ^ 4 +
          512 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) ^ 2 * L +
          2 * ∑ j ∈ Finset.range N,
            |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)| := by
        have hsum_d :
            (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) ≤
            ∑ d ∈ Finset.Icc 1 h,
              ((256 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4 +
                512 * C₁ * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 * L) +
               2 * ∑ j ∈ Finset.range N, (band h (N + d) j + band h (N - d) j)) := by
          apply Finset.sum_le_sum
          intro d hd
          simp only [Finset.mem_Icc] at hd
          have hp := hMsq_bound i hi (N + d) (by omega)
          have hm := hMsq_bound i hi (N - d) (by omega)
          dsimp only at hp hm
          rw [Finset.sum_add_distrib]
          linarith
        have hrhs :
            (∑ d ∈ Finset.Icc 1 h,
              ((256 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) * L ^ 4 +
                512 * C₁ * (h : ℝ) ^ 2 * (N : ℝ) ^ 2 * L) +
               2 * ∑ j ∈ Finset.range N, (band h (N + d) j + band h (N - d) j))) =
            256 * C₁ * (h : ℝ) ^ 4 * (N : ℝ) * L ^ 4 +
            512 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) ^ 2 * L +
            2 * ∑ j ∈ Finset.range N,
              ∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_comm]
          ring
        have habs :
            (∑ j ∈ Finset.range N, ∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)) ≤
            ∑ j ∈ Finset.range N,
              |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)| := by
          apply Finset.sum_le_sum
          intro j _
          exact le_abs_self _
        linarith
      have hdiv :
          (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
            ((h : ℝ) ^ 3 * (N : ℝ) ^ 2) ≤
          (256 * C₁ * (h : ℝ) ^ 4 * (N : ℝ) * L ^ 4 +
            512 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) ^ 2 * L +
            2 * ∑ j ∈ Finset.range N,
              |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)|) /
            ((h : ℝ) ^ 3 * (N : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hinner (le_of_lt hdenom_pos)
      have hcast : ((h : ℕ) : ℝ) = (2 : ℝ) ^ i := by simp [h]
      have halg :
          (256 * C₁ * (h : ℝ) ^ 4 * (N : ℝ) * L ^ 4 +
            512 * C₁ * (h : ℝ) ^ 3 * (N : ℝ) ^ 2 * L +
            2 * ∑ j ∈ Finset.range N,
              |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)|) /
            ((h : ℝ) ^ 3 * (N : ℝ) ^ 2) =
          256 * C₁ * ((2 : ℝ) ^ i / (N : ℝ)) * L ^ 4 +
          512 * C₁ * L +
          2 * ((∑ j ∈ Finset.range N,
            |∑ d ∈ Finset.Icc 1 h, (band h (N + d) j + band h (N - d) j)|) /
            ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) := by
        rw [← hcast]
        field_simp [ne_of_gt hhpos, ne_of_gt hNpos]
      linarith
    have hterm1 : (∑ i ∈ I, 256 * C₁ * ((2 : ℝ) ^ i / (N : ℝ)) * L ^ 4) ≤ 512 * C₁ * L ^ 2 := by
      have hpull :
          (∑ i ∈ I, 256 * C₁ * ((2 : ℝ) ^ i / (N : ℝ)) * L ^ 4) =
          (256 * C₁ * L ^ 2 / (N : ℝ)) * ((∑ i ∈ I, (2 : ℝ) ^ i) * L ^ 2) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hpull]
      have hgeom : (∑ i ∈ I, (2 : ℝ) ^ i) * L ^ 2 ≤ 2 * (N : ℝ) := sum_two_pow_I_le hN
      calc
        (256 * C₁ * L ^ 2 / (N : ℝ)) * ((∑ i ∈ I, (2 : ℝ) ^ i) * L ^ 2)
          ≤ (256 * C₁ * L ^ 2 / (N : ℝ)) * (2 * (N : ℝ)) := by
            gcongr
        _ = 512 * C₁ * L ^ 2 := by
            field_simp [ne_of_gt hNpos]
            ring
    have hterm2 : (∑ _i ∈ I, 512 * C₁ * L) ≤ 1536 * C₁ * L ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (I.card : ℝ) ≤ 3 * L := card_I_le hN
      calc
        (I.card : ℝ) * (512 * C₁ * L)
          ≤ (3 * L) * (512 * C₁ * L) := by
            gcongr
        _ = 1536 * C₁ * L ^ 2 := by ring
    linarith
  intro u hu
  have hupos : 0 < u := by linarith
  have hmarkov :
      (∑ i ∈ I, let h := 2 ^ i
        let J := Finset.Icc 1 h
        (((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
          ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) / (h : ℝ)) ≤
      (∑ i ∈ I, let h := 2 ^ i
        (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
        ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) / u ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    set h := 2 ^ i
    set J := Finset.Icc 1 h
    have hhpos : (0 : ℝ) < (h : ℝ) := by positivity
    have h1 := markov_card_le (J := J) (f := fun d => A h (N + d)) hupos
    have h2 := markov_card_le (J := J) (f := fun d => A h (N - d)) hupos
    have hsumA :
        (∑ d ∈ J, (A h (N + d)) ^ 2) + (∑ d ∈ J, (A h (N - d)) ^ 2) =
        (∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) / ((h : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro d _
      simp only [A]
      field_simp [ne_of_gt hhpos, ne_of_gt hNpos]
    have hcomb :
        (((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
          ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) * u ^ 2 ≤
        (∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) / ((h : ℝ) ^ 2 * (N : ℝ) ^ 2) := by
      linarith
    have hdiv1 :
        (((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
          ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) / (h : ℝ) ≤
        ((∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) / ((h : ℝ) ^ 2 * (N : ℝ) ^ 2)) /
          ((h : ℝ) * u ^ 2) := by
      rw [div_le_div_iff₀ hhpos (by positivity)]
      calc
        (((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
            ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) * ((h : ℝ) * u ^ 2)
          = ((((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
              ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) * u ^ 2) * (h : ℝ) := by ring
        _ ≤ ((∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
              ((h : ℝ) ^ 2 * (N : ℝ) ^ 2)) * (h : ℝ) := by
            gcongr
    have halg :
        ((∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) / ((h : ℝ) ^ 2 * (N : ℝ) ^ 2)) /
          ((h : ℝ) * u ^ 2) =
        ((∑ d ∈ J, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) / ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) /
          u ^ 2 := by
      field_simp [ne_of_gt hhpos, ne_of_gt hNpos, ne_of_gt hupos]
    linarith
  calc
    (∑ i ∈ I, let h := 2 ^ i
      let J := Finset.Icc 1 h
      (((J.filter fun d => u < |A h (N + d)|).card : ℝ) +
        ((J.filter fun d => u < |A h (N - d)|).card : ℝ)) / (h : ℝ))
      ≤ (∑ i ∈ I, let h := 2 ^ i
          (∑ d ∈ Finset.Icc 1 h, ((M h (N + d)) ^ 2 + (M h (N - d)) ^ 2)) /
          ((h : ℝ) ^ 3 * (N : ℝ) ^ 2)) / u ^ 2 := hmarkov
    _ ≤ ((2048 * C₁ + 2 * C₂) * L ^ 2) / u ^ 2 := by
        exact div_le_div_of_nonneg_right hL2_moment (sq_nonneg u)
    _ = (2048 * C₁ + 2 * C₂) * L ^ 2 / u ^ 2 := by ring
