import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.LargeXBox

/-!
Large X half of the fourth conjunct of the frozen target, assuming the sharp additive large
sieve. Dyadic decomposition of `m` and `n`, the box bound `box_bound`, the elementary size
estimate `box_size` (valid for `X ≥ 1`), and `log M ≤ C M^ε`.
-/

open Finset

namespace DISoft

/-- Size of one box, for `X ≥ 1`. -/
lemma box_size (X : ℝ) (hX : 1 ≤ X) (M N P Q : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hPM : P ≤ M)
    (hQN : Q ≤ N) (L : ℝ) (hL : L = 2 * Real.pi * Real.sqrt ((P * Q : ℕ) : ℝ) / X) :
    1 / max 1 L * Real.sqrt (((Nat.floor (8 * L) : ℕ) : ℝ) ^ 2 + ((2 * P : ℕ) : ℝ)) *
      Real.sqrt (((Nat.floor (8 * L) : ℕ) : ℝ) ^ 2 + ((2 * Q : ℕ) : ℝ)) ≤
      600 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) *
        Real.sqrt ((1 + X) ^ 2 + (N : ℝ))) := by
  have hX0 : 0 < X := by linarith
  have hPQ : (0 : ℝ) < ((P * Q : ℕ) : ℝ) := by
    have : 1 ≤ P * Q := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  set r0 : ℝ := Real.sqrt ((P * Q : ℕ) : ℝ) with hr0
  have hr0pos : 0 < r0 := Real.sqrt_pos.mpr hPQ
  have hr0sq : r0 ^ 2 = (P : ℝ) * (Q : ℝ) := by
    rw [hr0, Real.sq_sqrt hPQ.le]; push_cast; ring
  have hLpos : 0 < L := by rw [hL]; positivity
  have hLX : L * X = 2 * Real.pi * r0 := by rw [hL]; field_simp
  have hL2 : L ^ 2 * X ^ 2 = 4 * Real.pi ^ 2 * ((P : ℝ) * (Q : ℝ)) := by
    have h : (L * X) ^ 2 = (2 * Real.pi * r0) ^ 2 := by rw [hLX]
    linear_combination h + 4 * Real.pi ^ 2 * hr0sq
  set m : ℝ := max 1 L with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmL : L ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  set C2 : ℝ := ((Nat.floor (8 * L) : ℕ) : ℝ) with hC2
  have hC2nn : 0 ≤ C2 := Nat.cast_nonneg _
  have hC2le : C2 ≤ 8 * L := Nat.floor_le (by positivity)
  have hC2sq : C2 ^ 2 ≤ 64 * L ^ 2 := by
    have h := pow_le_pow_left₀ hC2nn hC2le 2
    have e : (8 * L) ^ 2 = 64 * L ^ 2 := by ring
    linarith
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hPMr : (P : ℝ) ≤ M := by exact_mod_cast hPM
  have hQNr : (Q : ℝ) ≤ N := by exact_mod_cast hQN
  set A : ℝ := C2 ^ 2 + ((2 * P : ℕ) : ℝ) with hA
  set B : ℝ := C2 ^ 2 + ((2 * Q : ℕ) : ℝ) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have hAle : A ≤ 64 * L ^ 2 + 2 * P := by rw [hA]; push_cast; linarith
  have hBle : B ≤ 64 * L ^ 2 + 2 * Q := by rw [hB]; push_cast; linarith
  have hpi1 : 1 ≤ Real.pi ^ 2 := by
    have h := pow_le_pow_left₀ zero_le_one (le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)) 2
    simpa using h
  have hpi10 : Real.pi ^ 2 ≤ 10 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le (le_of_lt Real.pi_lt_d2) 2
    have e : ((3.15 : ℝ)) ^ 2 ≤ 10 := by norm_num
    linarith
  -- step 1
  have s1 : A * B ≤ (64 * L ^ 2 + 2 * P) * (64 * L ^ 2 + 2 * Q) :=
    mul_le_mul hAle hBle hB0 (by positivity)
  have f1 : L ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hLpos.le hmL 2
  have f2 : L ^ 2 * L ^ 2 ≤ m ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right f1 (sq_nonneg L)
  have f3 : L ^ 2 * ((P : ℝ) + Q) ≤ m ^ 2 * ((P : ℝ) + Q) :=
    mul_le_mul_of_nonneg_right f1 (by positivity)
  have hPQ0 : (0 : ℝ) ≤ (P : ℝ) * Q := by positivity
  have f4a : 4 * ((P : ℝ) * Q) ≤ 4 * Real.pi ^ 2 * ((P : ℝ) * Q) := by
    have := mul_le_mul_of_nonneg_right hpi1 hPQ0
    linarith
  have f4b : L ^ 2 * X ^ 2 ≤ m ^ 2 * X ^ 2 := mul_le_mul_of_nonneg_right f1 (sq_nonneg X)
  set V : ℝ := 4096 * L ^ 2 + 128 * ((P : ℝ) + Q) + X ^ 2 with hV
  have f4 : 4 * ((P : ℝ) * Q) ≤ m ^ 2 * X ^ 2 := by linarith
  have s2 : A * B ≤ m ^ 2 * V := by
    have ex1 : (64 * L ^ 2 + 2 * P) * (64 * L ^ 2 + 2 * Q) =
        4096 * (L ^ 2 * L ^ 2) + 128 * (L ^ 2 * ((P : ℝ) + Q)) + 4 * ((P : ℝ) * Q) := by ring
    have ex2 : m ^ 2 * V = 4096 * (m ^ 2 * L ^ 2) + 128 * (m ^ 2 * ((P : ℝ) + Q)) +
        m ^ 2 * X ^ 2 := by rw [hV]; ring
    linarith
  -- step 2
  have hPQMN : (P : ℝ) * Q ≤ (M : ℝ) * N := mul_le_mul hPMr hQNr (by positivity) (by positivity)
  have s3 : X ^ 2 * V ≤ 163840 * ((X ^ 2 + M) * (X ^ 2 + N)) := by
    have e1 : X ^ 2 * (4096 * L ^ 2) ≤ 163840 * ((M : ℝ) * N) := by
      have : X ^ 2 * (4096 * L ^ 2) = 4096 * (4 * Real.pi ^ 2 * ((P : ℝ) * Q)) := by
        rw [← hL2]; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right hpi10 hPQ0
      linarith
    have e2 : X ^ 2 * (128 * ((P : ℝ) + Q)) ≤ 128 * (X ^ 2 * ((M : ℝ) + N)) := by
      have := mul_le_mul_of_nonneg_left (by linarith : (P : ℝ) + Q ≤ M + N) (sq_nonneg X)
      linarith
    have hMN0 : (0 : ℝ) ≤ (M : ℝ) * N := by positivity
    have hX2 : (0 : ℝ) ≤ X ^ 2 * ((M : ℝ) + N) := by positivity
    have hX4 : (0 : ℝ) ≤ X ^ 2 * X ^ 2 := by positivity
    have ex1 : X ^ 2 * V = X ^ 2 * (4096 * L ^ 2) + X ^ 2 * (128 * ((P : ℝ) + Q)) +
        X ^ 2 * X ^ 2 := by rw [hV]; ring
    have ex2 : (X ^ 2 + M) * (X ^ 2 + N) = X ^ 2 * X ^ 2 + X ^ 2 * ((M : ℝ) + N) +
        (M : ℝ) * N := by ring
    linarith
  have s4 : (X ^ 2 + M) * (X ^ 2 + N) ≤ ((1 + X) ^ 2 + M) * ((1 + X) ^ 2 + N) := by
    have : X ^ 2 ≤ (1 + X) ^ 2 := by
      have e : (1 + X) ^ 2 = 1 + 2 * X + X ^ 2 := by ring
      linarith
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have s5 : 1 + X ≤ 2 * X ^ 2 := by
    have h1 := mul_le_mul hX hX zero_le_one hX0.le
    have h2 := mul_le_mul_of_nonneg_left hX hX0.le
    have e : X ^ 2 = X * X := sq X
    linarith
  set F : ℝ := (1 + X) ^ 2 + (M : ℝ) with hF
  set G : ℝ := (1 + X) ^ 2 + (N : ℝ) with hG
  have hF0 : 0 ≤ F := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hkey : A * B * (1 + X) ≤ 360000 * F * G * m ^ 2 := by
    have k1 : A * B * (1 + X) ≤ m ^ 2 * V * (1 + X) :=
      mul_le_mul_of_nonneg_right s2 (by linarith)
    have k2 : m ^ 2 * V * (1 + X) ≤ m ^ 2 * V * (2 * X ^ 2) :=
      mul_le_mul_of_nonneg_left s5 (by positivity)
    have k3 : m ^ 2 * V * (2 * X ^ 2) = 2 * m ^ 2 * (X ^ 2 * V) := by ring
    have k4 : X ^ 2 * V ≤ 163840 * (F * G) := by
      have := mul_le_mul_of_nonneg_left s4 (by norm_num : (0 : ℝ) ≤ 163840)
      linarith
    have k5 : 2 * m ^ 2 * (X ^ 2 * V) ≤ 2 * m ^ 2 * (163840 * (F * G)) :=
      mul_le_mul_of_nonneg_left k4 (by positivity)
    have hFG : 0 ≤ F * G * m ^ 2 := by positivity
    have ex1 : 2 * m ^ 2 * (163840 * (F * G)) = 327680 * (F * G * m ^ 2) := by ring
    have ex2 : 360000 * F * G * m ^ 2 = 360000 * (F * G * m ^ 2) := by ring
    linarith
  -- square roots
  have hrp : ((1 + X) ^ (-(1 : ℝ) / 2)) ^ 2 = (1 + X)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num [Real.rpow_neg_one]
  have hlhs0 : 0 ≤ 1 / m * Real.sqrt A * Real.sqrt B := by positivity
  have hrhs0 : 0 ≤ 600 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt F * Real.sqrt G) := by
    have : 0 ≤ (1 + X) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    positivity
  have hsq : (1 / m * Real.sqrt A * Real.sqrt B) ^ 2 ≤
      (600 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt F * Real.sqrt G)) ^ 2 := by
    have l1 : (1 / m * Real.sqrt A * Real.sqrt B) ^ 2 = A * B / m ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      field_simp
    have l2 : (600 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt F * Real.sqrt G)) ^ 2 =
        360000 * F * G / (1 + X) := by
      rw [mul_pow, mul_pow, mul_pow, hrp, Real.sq_sqrt hF0, Real.sq_sqrt hG0]
      field_simp
      ring
    rw [l1, l2, div_le_div_iff₀ (by positivity) (by linarith)]
    linarith
  calc 1 / m * Real.sqrt A * Real.sqrt B = Real.sqrt ((1 / m * Real.sqrt A * Real.sqrt B) ^ 2) :=
        (Real.sqrt_sq hlhs0).symm
    _ ≤ Real.sqrt ((600 * ((1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt F * Real.sqrt G)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq hrhs0

theorem main_bound_large_X (hLS : LargeSieveStmt) : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ), 1 ≤ X → 1 ≤ M → 1 ≤ N → ContDiff ℝ 4 φ → Function.support φ ⊆ Set.Icc (X / 2) (2 * X) → (∀ j : ℕ, j ≤ 4 → ∀ x : ℝ, |iteratedDeriv j φ x| ≤ X ^ (-(j : ℤ))) → let Cmax : ℕ := Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) + 1; let kl : ℕ → ℕ → ℕ → ℂ := fun m n c => ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c), Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))); ‖∑ c ∈ Finset.Icc 1 Cmax, ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N, a m * b n * kl m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)‖ ≤ C * (1 + |Real.log X|) * (1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) * Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) * (((M * N : ℕ) : ℝ) ^ ε) * Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) * Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) := by
  intro ε hε
  obtain ⟨K0, hK0, hbox⟩ := box_bound hLS
  set Ce : ℝ := 2 / ε + 1 with hCe
  have hCe0 : 0 < Ce := by have : 0 < 2 / ε := div_pos two_pos hε; linarith
  refine ⟨(K0 + 1) * 600 * Ce ^ 2, mul_pos (mul_pos (by linarith) (by norm_num))
    (pow_pos hCe0 2), ?_⟩
  intro X φ M N a b hX hM hN hφ hsupp hder Cmax kl
  show ‖Kf X φ Cmax M N a b‖ ≤ _
  have hX0 : 0 < X := by linarith
  set ak : ℕ → ℕ → ℂ := fun k m => if 1 ≤ m ∧ m ≤ M ∧ Nat.log 2 m = k then a m else 0
    with hak
  set bl : ℕ → ℕ → ℂ := fun l n => if 1 ≤ n ∧ n ≤ N ∧ Nat.log 2 n = l then b n else 0
    with hbl
  -- decomposition identity
  have hdecA : ∀ m ∈ Finset.Icc 1 M, a m = ∑ k ∈ Finset.range (Nat.log 2 M + 1), ak k m := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 m)]
    · rw [hak]
      exact (ite_eq_left_iff.mpr (fun h' => absurd ⟨hm.1, hm.2, rfl⟩ h')).symm
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hm.2))
    · intro k _ hk
      rw [hak]
      exact ite_eq_right_iff.mpr (fun h' => absurd h'.2.2.symm hk)
  have hdecB : ∀ n ∈ Finset.Icc 1 N, b n = ∑ l ∈ Finset.range (Nat.log 2 N + 1), bl l n := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.sum_eq_single_of_mem (Nat.log 2 n)]
    · rw [hbl]
      exact (ite_eq_left_iff.mpr (fun h' => absurd ⟨hn.1, hn.2, rfl⟩ h')).symm
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn.2))
    · intro l _ hl
      rw [hbl]
      exact ite_eq_right_iff.mpr (fun h' => absurd h'.2.2.symm hl)
  rw [Kf_congr X φ Cmax M N a _ b _ hdecA hdecB, Kf_sum_left]
  simp_rw [Kf_sum_right]
  -- properties of the pieces
  have hakz : ∀ k m, ak k m ≠ 0 → 1 ≤ m ∧ m ≤ M ∧ Nat.log 2 m = k := by
    intro k m h
    by_contra hc
    exact h (by rw [hak]; exact ite_eq_right_iff.mpr (fun h' => absurd h' hc))
  have hblz : ∀ l n, bl l n ≠ 0 → 1 ≤ n ∧ n ≤ N ∧ Nat.log 2 n = l := by
    intro l n h
    by_contra hc
    exact h (by rw [hbl]; exact ite_eq_right_iff.mpr (fun h' => absurd h' hc))
  have hlow : ∀ k m, 1 ≤ m → Nat.log 2 m = k → 2 ^ k ≤ m := by
    intro k m hm hk
    rw [← hk]
    exact Nat.pow_log_le_self 2 (by omega)
  have hup : ∀ k m, Nat.log 2 m = k → m ≤ 2 * 2 ^ k := by
    intro k m hk
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    rw [hk, Nat.pow_succ] at this
    omega
  have hnormA : ∀ k, ∑ m ∈ Finset.Icc 1 (2 * 2 ^ k), ‖ak k m‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2 := by
    intro k
    rw [sum_Icc_eq_of_support (fun m => ‖ak k m‖ ^ 2) (2 * 2 ^ k) M (fun m _ hne => by
      have h0 : ak k m ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨_, h2, h3⟩ := hakz k m h0
      exact ⟨hup k m h3, h2⟩)]
    refine Finset.sum_le_sum (fun m _ => ?_)
    rw [hak]
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  have hnormB : ∀ l, ∑ n ∈ Finset.Icc 1 (2 * 2 ^ l), ‖bl l n‖ ^ 2 ≤
      ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2 := by
    intro l
    rw [sum_Icc_eq_of_support (fun n => ‖bl l n‖ ^ 2) (2 * 2 ^ l) N (fun n _ hne => by
      have h0 : bl l n ≠ 0 := fun h => hne (by simp [h])
      obtain ⟨_, h2, h3⟩ := hblz l n h0
      exact ⟨hup l n h3, h2⟩)]
    refine Finset.sum_le_sum (fun n _ => ?_)
    rw [hbl]
    dsimp only
    split_ifs
    · exact le_rfl
    · simp
  set Bx : ℝ := (1 + X) ^ (-(1 : ℝ) / 2) * Real.sqrt ((1 + X) ^ 2 + (M : ℝ)) *
    Real.sqrt ((1 + X) ^ 2 + (N : ℝ)) with hBx
  set Na : ℝ := Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2) with hNa
  set Nb : ℝ := Real.sqrt (∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2) with hNb
  have hBx0 : 0 ≤ Bx := by
    have : 0 ≤ (1 + X) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by linarith) _
    positivity
  have hpiece : ∀ k ∈ Finset.range (Nat.log 2 M + 1), ∀ l ∈ Finset.range (Nat.log 2 N + 1),
      ‖Kf X φ Cmax M N (ak k) (bl l)‖ ≤ K0 * (600 * Bx) * Na * Nb := by
    intro k hk l hl
    have hkM : 2 ^ k ≤ M := by
      have h1 : k ≤ Nat.log 2 M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by omega))
    have hlN : 2 ^ l ≤ N := by
      have h1 : l ≤ Nat.log 2 N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 2 (by omega))
    rw [Kf_restrict X φ Cmax M N (2 * 2 ^ k) (2 * 2 ^ l) (ak k) (bl l)
      (fun m _ h => by obtain ⟨_, h2, h3⟩ := hakz k m h; exact ⟨h2, hup k m h3⟩)
      (fun n _ h => by obtain ⟨_, h2, h3⟩ := hblz l n h; exact ⟨h2, hup l n h3⟩)]
    have hb1 := hbox X φ Cmax (2 ^ k) (2 ^ l) (ak k) (bl l)
      (2 * Real.pi * Real.sqrt ((2 ^ k * 2 ^ l : ℕ) : ℝ) / X) rfl hX0 hφ hsupp hder
      (Nat.one_le_two_pow) (Nat.one_le_two_pow)
      (fun m h => by obtain ⟨h1, _, h3⟩ := hakz k m h; exact hlow k m h1 h3)
      (fun n h => by obtain ⟨h1, _, h3⟩ := hblz l n h; exact hlow l n h1 h3)
    have hs := box_size X hX M N (2 ^ k) (2 ^ l) Nat.one_le_two_pow Nat.one_le_two_pow hkM hlN
      (2 * Real.pi * Real.sqrt ((2 ^ k * 2 ^ l : ℕ) : ℝ) / X) rfl
    refine hb1.trans ?_
    have hA1 := Real.sqrt_le_sqrt (hnormA k)
    have hB1 := Real.sqrt_le_sqrt (hnormB l)
    have hW0 : 0 ≤ 1 / max 1 (2 * Real.pi * Real.sqrt ((2 ^ k * 2 ^ l : ℕ) : ℝ) / X) :=
      div_nonneg zero_le_one (le_trans zero_le_one (le_max_left _ _))
    gcongr
  calc ‖∑ k ∈ Finset.range (Nat.log 2 M + 1), ∑ l ∈ Finset.range (Nat.log 2 N + 1),
        Kf X φ Cmax M N (ak k) (bl l)‖
      ≤ ∑ k ∈ Finset.range (Nat.log 2 M + 1), ‖∑ l ∈ Finset.range (Nat.log 2 N + 1),
        Kf X φ Cmax M N (ak k) (bl l)‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (Nat.log 2 M + 1), ∑ l ∈ Finset.range (Nat.log 2 N + 1),
        ‖Kf X φ Cmax M N (ak k) (bl l)‖ := Finset.sum_le_sum (fun k _ => norm_sum_le _ _)
    _ ≤ ∑ k ∈ Finset.range (Nat.log 2 M + 1), ∑ l ∈ Finset.range (Nat.log 2 N + 1),
        K0 * (600 * Bx) * Na * Nb :=
        Finset.sum_le_sum (fun k hk => Finset.sum_le_sum (fun l hl => hpiece k hk l hl))
    _ = (((Nat.log 2 M : ℕ) : ℝ) + 1) * (((Nat.log 2 N : ℕ) : ℝ) + 1) *
        (K0 * 600 * (Bx * Na * Nb)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range,
          nsmul_eq_mul, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ (Ce ^ 2 * ((M * N : ℕ) : ℝ) ^ ε) *
        ((K0 + 1) * 600 * (1 + |Real.log X|) * (Bx * Na * Nb)) := by
        have hlM := natlog_bound ε hε M hM
        have hlN := natlog_bound ε hε N hN
        have hKK : (((Nat.log 2 M : ℕ) : ℝ) + 1) * (((Nat.log 2 N : ℕ) : ℝ) + 1) ≤
            Ce ^ 2 * ((M * N : ℕ) : ℝ) ^ ε := by
          rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
          calc _ ≤ (Ce * (M : ℝ) ^ ε) * (Ce * (N : ℝ) ^ ε) :=
                mul_le_mul hlM hlN (by positivity) (by positivity)
            _ = _ := by ring
        have hZ : 0 ≤ Bx * Na * Nb := by positivity
        have hlog := abs_nonneg (Real.log X)
        have h2 : K0 * 600 * (Bx * Na * Nb) ≤
            (K0 + 1) * 600 * (1 + |Real.log X|) * (Bx * Na * Nb) := by
          have h3 : 0 ≤ (K0 + 1) * 600 * |Real.log X| * (Bx * Na * Nb) := by
            have : 0 ≤ (K0 + 1) * 600 := by linarith
            positivity
          nlinarith
        exact mul_le_mul hKK h2 (by positivity) (by positivity)
    _ = _ := by ring

end DISoft
