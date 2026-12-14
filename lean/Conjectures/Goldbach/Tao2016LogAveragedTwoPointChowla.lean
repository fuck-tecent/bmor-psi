import Mathlib
import Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla.Assembly

/-!
# Tao (2016): Logarithmically Averaged Two-Point Chowla Conjecture

Formalizes Terence Tao's (2016, Forum Math. Pi, Theorem 1.1) theorem:
for any integers `a₁, a₂ ≥ 1` and `b₁, b₂ ≥ 0` with `a₁ * b₂ ≠ a₂ * b₁`,
`∑_{1 ≤ n ≤ ⌊x⌋} λ(a₁ n + b₁) λ(a₂ n + b₂) / n = o(log x)` as `x → ∞`.

Proved by reducing `(a₁ n + b₁, a₂ n + b₂)` to the AP-restricted shift correlation
`(m, m + h)` on `m ≡ c (mod q)` with `q = a₁ * a₂`, `c = a₂ * b₁`, `h = |a₁ b₂ - a₂ b₁|`,
and invoking `Tao2016Chowla.tao2016_chowla_ap`.
-/

open Tao2016Chowla Mr2016

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    -- Prove the stronger telescoping bound ∑_{1 ≤ n ≤ m} 1/n^2 ≤ 2 - 1/m for m ≥ 1
    suffices hstrong : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Icc 1 m, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) by
      have h1 := hstrong (k + 1) (by omega)
      have hpos : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
    intro m hm
    induction m with
    | zero => omega
    | succ r ihr =>
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · norm_num
      have hstep := ihr hrpos
      have hIcc_r : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_r, Finset.sum_insert (by simp)]
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
      have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
      have hterm : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
            1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp [hr_pos.ne', hr1_pos.ne']; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : (r : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r + 1)
        nlinarith only [hle, hr1_pos]
      linarith only [hstep, hterm]

private lemma tao2016_ordered (a₁ a₂ b₁ b₂ : ℕ)
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hlt : a₂ * b₁ < a₁ * b₂)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
            ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) /
           (n : ℝ))| ≤
          ε * Real.log x := by
  let q : ℕ := a₁ * a₂
  let c : ℕ := a₂ * b₁
  let h : ℕ := a₁ * b₂ - a₂ * b₁
  have hq : 1 ≤ q := Nat.mul_pos ha₁ ha₂
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hqr_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  obtain ⟨M₀, hM₀_3, hAP⟩ := tao2016_chowla_ap q c h hq hh (ε / (2 * (q : ℝ))) (by positivity)
  let Kconst : ℝ := (ε / 2) * (Real.log ((q + c : ℕ) : ℝ) + 1) +
      (q : ℝ) * ((q + c : ℕ) : ℝ) + 2 * (c : ℝ)
  have hKconst_nn : 0 ≤ Kconst := by
    dsimp [Kconst]
    have hlog_nn : 0 ≤ Real.log ((q + c : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q + c))
    positivity
  let X₀ : ℝ := max 3 (max ((M₀ : ℝ) + 1) (Real.exp (2 * Kconst / ε) + 1))
  refine ⟨X₀, le_max_left _ _, ?_⟩
  intro x hx
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxM0 : (M₀ : ℝ) + 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxexp : Real.exp (2 * Kconst / ε) + 1 ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  set N : ℕ := ⌊x⌋₊
  have hN_ge_M0 : M₀ ≤ N := by
    have h1 : (M₀ : ℝ) < (N : ℝ) + 1 := by
      have := Nat.lt_floor_add_one x
      linarith
    have h2 : M₀ < N + 1 := by exact_mod_cast h1
    omega
  have hN1 : 1 ≤ N := by omega
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlam_a12_sq : (lamR a₁ * lamR a₂) * (lamR a₁ * lamR a₂) = 1 := by
    have h1 : lamR a₁ * lamR a₁ = 1 := by
      rw [lamR_eq_neg_one_pow (by omega), ← sq, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have h2 : lamR a₂ * lamR a₂ = 1 := by
      rw [lamR_eq_neg_one_pow (by omega), ← sq, ← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      (lamR a₁ * lamR a₂) * (lamR a₁ * lamR a₂) = (lamR a₁ * lamR a₁) * (lamR a₂ * lamR a₂) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  have habs_a12 : |lamR a₁ * lamR a₂| = 1 := by
    have hsq : |lamR a₁ * lamR a₂| ^ 2 = 1 := by
      rw [sq_abs, sq]; exact hlam_a12_sq
    nlinarith [abs_nonneg (lamR a₁ * lamR a₂)]
  -- Step 1: Rewrite summand via λ(q n + c) λ(q n + c + h)
  have hrew1 :
      |∑ n ∈ Finset.Icc 1 N,
        ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
          ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) / (n : ℝ))| =
      |∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ)| := by
    have hsum_eq :
        ∑ n ∈ Finset.Icc 1 N,
          ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
            ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) / (n : ℝ)) =
        (lamR a₁ * lamR a₂) *
          ∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hm1 : a₁ * n + b₁ ≠ 0 := by nlinarith
      have hm2 : a₂ * n + b₂ ≠ 0 := by nlinarith
      rw [← lamR_eq_neg_one_pow hm1, ← lamR_eq_neg_one_pow hm2]
      have hqnc : q * n + c = a₂ * (a₁ * n + b₁) := by dsimp [q, c]; ring
      have hqnch : q * n + c + h = a₁ * (a₂ * n + b₂) := by
        dsimp [q, c, h]
        have hsub : a₂ * b₁ + (a₁ * b₂ - a₂ * b₁) = a₁ * b₂ := Nat.add_sub_cancel' hlt.le
        linarith
      rw [hqnch, hqnc, lamR_mul, lamR_mul]
      have hmul : (lamR a₁ * lamR a₂) * (lamR a₂ * lamR (a₁ * n + b₁) * (lamR a₁ * lamR (a₂ * n + b₂))) =
          ((lamR a₁ * lamR a₂) * (lamR a₁ * lamR a₂)) * (lamR (a₁ * n + b₁) * lamR (a₂ * n + b₂)) := by
        ring
      rw [mul_div_assoc', hmul, hlam_a12_sq, one_mul]
    rw [hsum_eq, abs_mul, habs_a12, one_mul]
  rw [hrew1]
  -- Step 2: Replace 1 / n by q / (q * n + c) with error ≤ 2 * c
  have hstep2 :
      |∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ) -
        (q : ℝ) * ∑ n ∈ Finset.Icc 1 N,
          lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ)| ≤ 2 * (c : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ n ∈ Finset.Icc 1 N,
          (lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ) -
            (q : ℝ) * (lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ)))|
        ≤ ∑ n ∈ Finset.Icc 1 N,
            |lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ) -
              (q : ℝ) * (lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, (c : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          have hqnc_pos : (0 : ℝ) < ((q * n + c : ℕ) : ℝ) := by
            have : 1 ≤ q * n + c := by nlinarith
            exact_mod_cast (by omega : 0 < q * n + c)
          have hfac :
              lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ) -
                (q : ℝ) * (lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ)) =
              (lamR (q * n + c) * lamR (q * n + c + h)) *
                ((c : ℝ) / ((n : ℝ) * ((q * n + c : ℕ) : ℝ))) := by
            push_cast
            field_simp [hn_pos.ne', hqnc_pos.ne']
            ring
          rw [hfac, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (c : ℝ) / ((n : ℝ) * ((q * n + c : ℕ) : ℝ)))]
          have hlam_le : |lamR (q * n + c) * lamR (q * n + c + h)| ≤ 1 := by
            rw [abs_mul]
            have h1 := abs_lamR_le_one (q * n + c)
            have h2 := abs_lamR_le_one (q * n + c + h)
            calc
              |lamR (q * n + c)| * |lamR (q * n + c + h)| ≤ 1 * 1 := by gcongr
              _ = 1 := one_mul 1
          have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((q * n + c : ℕ) : ℝ) := by
            have h1 : (n : ℝ) ≤ ((q * n + c : ℕ) : ℝ) := by
              have : n ≤ q * n + c := by nlinarith
              exact_mod_cast this
            nlinarith only [hn_pos, h1]
          calc
            |lamR (q * n + c) * lamR (q * n + c + h)| *
                ((c : ℝ) / ((n : ℝ) * ((q * n + c : ℕ) : ℝ)))
              ≤ 1 * ((c : ℝ) / ((n : ℝ) * ((q * n + c : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_right hlam_le (by positivity)
            _ = (c : ℝ) / ((n : ℝ) * ((q * n + c : ℕ) : ℝ)) := one_mul _
            _ ≤ (c : ℝ) / ((n : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by positivity) hden
            _ = (c : ℝ) * ((1 : ℝ) / ((n : ℝ) ^ 2)) := by ring
      _ = (c : ℝ) * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ (c : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two N) (Nat.cast_nonneg c)
      _ = 2 * (c : ℝ) := by ring
  -- Step 3: Bijection n ↦ q * n + c relates sum over n ∈ [1, N] to sum over m ∈ [1, q*N + c]
  have hstep3 :
      |∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ) -
        ∑ m ∈ Finset.Icc 1 (q * N + c), apCorr q c h m / (m : ℝ)| ≤ ((q + c : ℕ) : ℝ) := by
    have hbij :
        ∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc (q + c) (q * N + c), apCorr q c h m / (m : ℝ) := by
      have hfilt :
          ∑ m ∈ Finset.Icc (q + c) (q * N + c), apCorr q c h m / (m : ℝ) =
            ∑ m ∈ (Finset.Icc (q + c) (q * N + c)).filter (fun m => m % q = c % q),
              lamR m * lamR (m + h) / (m : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun m _ => ?_
        unfold apCorr
        split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_nbij (fun n => q * n + c) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, by nlinarith⟩, ?_⟩
        rw [Nat.mul_add_mod]
      · intro n1 _ n2 _ heq; dsimp only at heq
        have : q * n1 = q * n2 := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) this
      · intro m hm
        rcases Finset.mem_filter.mp hm with ⟨hI, hmod⟩
        rcases Finset.mem_Icc.mp hI with ⟨hlo, hhi⟩
        have hdvd : q ∣ (m - c) := by
          have h1 : m = q * (m / q) + m % q := (Nat.div_add_mod m q).symm
          have h2 : c = q * (c / q) + c % q := (Nat.div_add_mod c q).symm
          have hdiv : c / q ≤ m / q := Nat.div_le_div_right (by omega)
          refine ⟨m / q - c / q, ?_⟩
          rw [Nat.mul_sub_left_distrib]
          omega
        rcases hdvd with ⟨n, hn⟩
        refine ⟨n, Finset.mem_Icc.mpr ⟨?_, ?_⟩, by dsimp only; omega⟩
        · by_contra h0
          have : n = 0 := by omega
          subst this; simp at hn; omega
        · have : q * n ≤ q * N := by omega
          exact Nat.le_of_mul_le_mul_left this (by omega : 0 < q)
      · intro n _; rfl
    rw [hbij]
    have hsplit :
        Finset.Icc 1 (q * N + c) = Finset.Icc 1 (q + c - 1) ∪ Finset.Icc (q + c) (q * N + c) := by
      have hlo : q + c ≤ q * N + c := by nlinarith
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q + c - 1)) (Finset.Icc (q + c) (q * N + c)) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj, sub_add_cancel_right, abs_neg]
    calc
      |∑ m ∈ Finset.Icc 1 (q + c - 1), apCorr q c h m / (m : ℝ)|
        ≤ ∑ m ∈ Finset.Icc 1 (q + c - 1), |apCorr q c h m / (m : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.Icc 1 (q + c - 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
          have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hmge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          rw [abs_div, abs_of_pos hmpos, div_le_one hmpos]
          exact (abs_apCorr_le_one q c h m).trans hmge1
      _ = ((Finset.Icc 1 (q + c - 1)).card : ℝ) := by simp
      _ ≤ ((q + c : ℕ) : ℝ) := by
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : q + c - 1 + 1 - 1 ≤ q + c)
  -- Step 4: Apply tao2016_chowla_ap to M = q * N + c
  have hM_ge : M₀ ≤ q * N + c := by nlinarith
  have hM1 : 1 ≤ q * N + c := by omega
  have hAP_bound := hAP (q * N + c) hM_ge
  have hlogH_le : logH (q * N + c) ≤ Real.log x + Real.log ((q + c : ℕ) : ℝ) + 1 := by
    have h1 := logH_le_log_add_one hM1
    have h2 : ((q * N + c : ℕ) : ℝ) ≤ ((q + c : ℕ) : ℝ) * x := by
      have hle1 : ((q * N + c : ℕ) : ℝ) ≤ (q : ℝ) * x + (c : ℝ) * x := by
        push_cast
        nlinarith only [hNx, hx3, hqr_pos, show (0 : ℝ) ≤ (c : ℝ) by positivity]
      have hle2 : (q : ℝ) * x + (c : ℝ) * x = ((q + c : ℕ) : ℝ) * x := by push_cast; ring
      linarith
    have h3 : Real.log ((q * N + c : ℕ) : ℝ) ≤ Real.log ((q + c : ℕ) : ℝ) + Real.log x := by
      rw [← Real.log_mul (by exact_mod_cast (by omega : q + c ≠ 0)) (by linarith)]
      exact Real.log_le_log (by exact_mod_cast hM1) h2
    linarith
  have hK_le : Kconst ≤ (ε / 2) * Real.log x := by
    have h1 : Real.exp (2 * Kconst / ε) ≤ x := by linarith
    have h2 : 2 * Kconst / ε ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε / 2)
    have h4 : ε / 2 * (2 * Kconst / ε) = Kconst := by field_simp [hε.ne']
    linarith only [h3, h4]
  -- Combine Steps 2, 3, 4
  have htri1 := abs_sub_abs_le_abs_sub
    (∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / (n : ℝ))
    ((q : ℝ) * ∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ))
  have htri2 := abs_sub_abs_le_abs_sub
    (∑ n ∈ Finset.Icc 1 N, lamR (q * n + c) * lamR (q * n + c + h) / ((q * n + c : ℕ) : ℝ))
    (∑ m ∈ Finset.Icc 1 (q * N + c), apCorr q c h m / (m : ℝ))
  rw [abs_mul, abs_of_pos hqr_pos] at htri1
  have hmul_q2 := mul_le_mul_of_nonneg_left (le_trans htri2 hstep3) hqr_pos.le
  have hmul_qAP := mul_le_mul_of_nonneg_left hAP_bound hqr_pos.le
  have hq_cancel : (q : ℝ) * (ε / (2 * (q : ℝ)) * logH (q * N + c)) = (ε / 2) * logH (q * N + c) := by
    field_simp [hqr_pos.ne']
  have hlogH_mul := mul_le_mul_of_nonneg_left hlogH_le (by positivity : 0 ≤ ε / 2)
  dsimp [Kconst] at hK_le
  linarith only [htri1, hstep2, hmul_q2, hmul_qAP, hq_cancel, hlogH_mul, hK_le]

private theorem tao2016_main :
    ∀ (a₁ a₂ b₁ b₂ : ℕ),
      1 ≤ a₁ → 1 ≤ a₂ → a₁ * b₂ ≠ a₂ * b₁ →
      ∀ ε : ℝ, 0 < ε →
        ∃ X₀ : ℝ, 3 ≤ X₀ ∧
          ∀ x : ℝ, X₀ ≤ x →
            |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
              ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
                ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) /
               (n : ℝ))| ≤
              ε * Real.log x := by
  intro a₁ a₂ b₁ b₂ ha₁ ha₂ hne ε hε
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨X₀, hX₀, hbound⟩ := tao2016_ordered a₂ a₁ b₂ b₁ ha₂ ha₁ hlt ε hε
    refine ⟨X₀, hX₀, fun x hx => ?_⟩
    have hcomm :
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
              ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) / (n : ℝ)) =
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
            ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length) *
              ((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length)) / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hcomm]
    exact hbound x hx
  · exact tao2016_ordered a₁ a₂ b₁ b₂ ha₁ ha₂ hgt ε hε

theorem Conjectures.Goldbach.Tao2016LogAveragedTwoPointChowla : (letI := Classical.propDecidable;
∀ (a₁ a₂ b₁ b₂ : ℕ),
  1 ≤ a₁ → 1 ≤ a₂ → a₁ * b₂ ≠ a₂ * b₁ →
  ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x →
        |∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((((-1 : ℝ) ^ (Nat.primeFactorsList (a₁ * n + b₁)).length) *
            ((-1 : ℝ) ^ (Nat.primeFactorsList (a₂ * n + b₂)).length)) /
           (n : ℝ))| ≤
          ε * Real.log x) :=
  tao2016_main
