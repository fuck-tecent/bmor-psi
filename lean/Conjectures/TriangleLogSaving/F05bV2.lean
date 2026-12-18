import Mathlib
import Conjectures.TriangleLogSaving.SV3

open Conjectures.TriangleLogSaving.SV3Aux
open scoped FourierTransform SchwartzMap ContDiff

namespace F05bV2


noncomputable def W (a n : ℕ) : ℝ := ∑ q ∈ Finset.Ioc 0 n, (svV a q - svM a)

lemma W_zero (a : ℕ) : W a 0 = 0 := by
  unfold W
  rw [Finset.Ioc_self, Finset.sum_empty]

lemma W_diff (a x H : ℕ) :
    W a (x + H) - W a x = (∑ q ∈ Finset.Ioc x (x + H), svV a q) - (H : ℝ) * svM a := by
  unfold W
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le x) (Nat.le_add_right x H)]
  rw [add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc,
    nsmul_eq_mul, Nat.add_sub_cancel_left]

lemma var_base (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a X H : ℕ, 0 < a → 2 ≤ X → 1 ≤ H → H ≤ X →
      ∑ x ∈ Finset.Ico X (2 * X), (W a (x + H) - W a x) ^ 2 ≤
        C * (X : ℝ) * (H : ℝ) ^ ((1 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2 := by
  have hRH' : LixiangAnalyticNumberTheory.RiemannZeta.RiemannHypothesisProp :=
    LixiangAnalyticNumberTheory.RiemannZeta.riemannHypothesisProp_iff_mathlib.mpr hRH
  obtain ⟨C_sm, hCsm, H_sm⟩ := sv_small_h_variance
  obtain ⟨C_lg1, hClg1, H_lg1⟩ := sv_large_h_variance hRH' hδ
  have hDelta1 : ∀ {Y h : ℝ}, 1 ≤ h → h ≤ Y →
      (∫ u in Set.Icc Y (2 * Y), svDelta u h ^ 2) / Y ≤
        max C_sm C_lg1 * h ^ ((1 / 2 : ℝ) + δ) := by
    intro Y h hh1 hhY
    by_cases hle : h ≤ Y ^ (1 / 6 : ℝ)
    · have h1 := H_sm (hh1.trans hhY) hh1 hle
      have hpow : Real.sqrt h ≤ h ^ ((1 / 2 : ℝ) + δ) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
      exact h1.trans (mul_le_mul (le_max_left _ _) hpow (Real.sqrt_nonneg _)
        (lt_of_lt_of_le hCsm (le_max_left _ _)).le)
    · exact (H_lg1 hh1 hhY (not_le.mp hle).le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  obtain ⟨C₁, hC₁, H₁⟩ :=
    sv_minkowski_reduction hδ (lt_of_lt_of_le hCsm (le_max_left _ _)) hDelta1
  refine ⟨C₁, hC₁, ?_⟩
  intro a X H ha hX hH hHX
  have h := H₁ a X H ha hX hH hHX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  unfold svVar at h
  rw [div_le_iff₀ hXpos] at h
  have e : ∀ x ∈ Finset.Ico X (2 * X), (W a (x + H) - W a x) ^ 2 =
      ((∑ q ∈ Finset.Ioc x (x + H), svV a q) - (H : ℝ) * svM a) ^ 2 :=
    fun x _ => by rw [W_diff]
  rw [Finset.sum_congr rfl e]
  calc _ ≤ _ := h
    _ = _ := by ring

lemma m_bound : ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, 0 < a → |svM a| ≤ c * svP (1 / 4) a := by
  obtain ⟨C, hC, H⟩ := svC_summable_bound (s := 1 / 4) (by norm_num)
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨hs, hb⟩ := H a ha
  have hle : ∀ d : ℕ, ‖svC a d / (d : ℝ)‖ ≤ |svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [svC]
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ (d : ℝ)), div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
  have hsn : Summable (fun d : ℕ => ‖svC a d / (d : ℝ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hs
  have h1 : |∑' d : ℕ, svC a d / (d : ℝ)| ≤ ∑' d : ℕ, |svC a d| * (d : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.norm_eq_abs]
    exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hle hs)
  have hpi : 6 / Real.pi ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.pi_gt_three]
  unfold svM
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 6 / Real.pi ^ 2)]
  calc 6 / Real.pi ^ 2 * |∑' d : ℕ, svC a d / (d : ℝ)|
      ≤ 1 * |∑' d : ℕ, svC a d / (d : ℝ)| :=
        mul_le_mul_of_nonneg_right hpi (abs_nonneg _)
    _ = |∑' d : ℕ, svC a d / (d : ℝ)| := one_mul _
    _ ≤ _ := h1.trans hb

lemma svV_nonneg (a q : ℕ) : 0 ≤ svV a q := by
  unfold svV
  split_ifs <;> positivity

lemma svV_le (a q : ℕ) : svV a q ≤ (q : ℝ) ^ 2 := by
  unfold svV
  split_ifs with h
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · have h1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
      have h2 : (q : ℝ) / (Nat.totient q) ≤ q := div_le_self (Nat.cast_nonneg q) h1
      exact pow_le_pow_left₀ (by positivity) h2 2
  · positivity

lemma W_abs_le (a n : ℕ) : |W a n| ≤ n * ((n : ℝ) ^ 2 + |svM a|) := by
  unfold W
  calc |∑ q ∈ Finset.Ioc 0 n, (svV a q - svM a)|
      ≤ ∑ q ∈ Finset.Ioc 0 n, |svV a q - svM a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Finset.Ioc 0 n, ((n : ℝ) ^ 2 + |svM a|) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hqn : (q : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Ioc.mp hq).2
        have h1 := svV_le a q
        have h2 := svV_nonneg a q
        have h3 : (q : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg q) hqn 2
        calc |svV a q - svM a| ≤ |svV a q| + |svM a| := abs_sub _ _
          _ ≤ _ := by rw [abs_of_nonneg h2]; linarith
    _ = _ := by rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

lemma two_rpow_ge {α : ℝ} (hα : 3 / 2 ≤ α) : (2.8 : ℝ) ≤ (2 : ℝ) ^ α := by
  have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ (2 : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h3 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma two_rpow_le {α : ℝ} (hα : α ≤ 2) : (2 : ℝ) ^ α ≤ 4 := by
  have h1 : (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  have h2 : (2 : ℝ) ^ (2 : ℝ) = 4 := by
    rw [Real.rpow_two]; norm_num
  linarith

lemma block_bound (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℕ, 0 < a → ∀ i : ℕ,
      ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), W a n ^ 2 ≤
        B * ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2 := by
  obtain ⟨C, hC, HC⟩ := var_base hRH hδ
  obtain ⟨c, hc, Hc⟩ := m_bound
  refine ⟨2 * (27 + 3 * c) ^ 2 + 120 * C, by positivity, ?_⟩
  intro a ha
  set P := svP (1 / 4) a with hP
  have hP1 : 1 ≤ P := svP_ge_one (by norm_num) a
  have hm : |svM a| ≤ c * P := Hc a ha
  have hsmall : ∀ n : ℕ, n ≤ 3 → W a n ^ 2 ≤ (27 + 3 * c) ^ 2 * P ^ 2 := by
    intro n hn
    have h1 := W_abs_le a n
    have hn3 : (n : ℝ) ≤ 3 := by exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : |W a n| ≤ (27 + 3 * c) * P := by
      calc |W a n| ≤ n * ((n : ℝ) ^ 2 + |svM a|) := h1
        _ ≤ 3 * ((3 : ℝ) ^ 2 + c * P) := by
            apply mul_le_mul hn3 _ (by positivity) (by norm_num)
            have : (n : ℝ) ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ hn0 hn3 2
            linarith
        _ ≤ (27 + 3 * c) * P := by nlinarith
    calc W a n ^ 2 = |W a n| ^ 2 := (sq_abs _).symm
      _ ≤ ((27 + 3 * c) * P) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = _ := by ring
  intro i
  induction i with
  | zero =>
    have h0 : Finset.Ico (2 ^ 0) (2 ^ (0 + 1)) = {1} := by decide
    rw [h0, Finset.sum_singleton, pow_zero, Real.one_rpow]
    have := hsmall 1 (by norm_num)
    nlinarith [sq_nonneg P, sq_nonneg (27 + 3 * c), mul_nonneg hC.le (sq_nonneg P)]
  | succ i ih =>
    have h2α : (2.8 : ℝ) ≤ (2 : ℝ) ^ ((3 / 2 : ℝ) + δ) := two_rpow_ge (by linarith)
    have hsplit : ((2 : ℝ) ^ (i + 1)) ^ ((3 / 2 : ℝ) + δ) =
        (2 : ℝ) ^ ((3 / 2 : ℝ) + δ) * ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) := by
      rw [pow_succ, mul_comm, Real.mul_rpow (by norm_num) (by positivity)]
    have hEpos : 0 ≤ ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) * P ^ 2 := by positivity
    have hE1 : 1 ≤ ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) :=
      Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h0 : Finset.Ico (2 ^ (0 + 1)) (2 ^ (0 + 1 + 1)) = {2, 3} := by decide
      rw [h0, Finset.sum_pair (by norm_num)]
      have a2 := hsmall 2 (by norm_num)
      have a3 := hsmall 3 (by norm_num)
      rw [hsplit, pow_zero, Real.one_rpow, mul_one]
      have hBP : 0 ≤ (2 * (27 + 3 * c) ^ 2 + 120 * C) * P ^ 2 := by positivity
      have hCP : 0 ≤ C * P ^ 2 := by positivity
      nlinarith
    · obtain ⟨X, hX⟩ : ∃ X : ℕ, X = 2 ^ i := ⟨_, rfl⟩
      have hX2 : 2 ≤ X := by
        rw [hX]
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
      have hXr : ((X : ℕ) : ℝ) = (2 : ℝ) ^ i := by rw [hX]; push_cast; rfl
      have hXpos : (0 : ℝ) < (X : ℝ) := by rw [hXr]; positivity
      set E := ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) * P ^ 2 with hE
      have hXE : (X : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2 = E := by
        rw [hE, ← hXr, show (3 / 2 : ℝ) + δ = 1 + (1 / 2 + δ) by ring, Real.rpow_add hXpos 1 (1 / 2 + δ),
          Real.rpow_one]
      have hA : ∑ n ∈ Finset.Ico X (2 * X), W a n ^ 2 ≤
          (2 * (27 + 3 * c) ^ 2 + 120 * C) * E := by
        have := ih
        rw [show 2 ^ (i + 1) = 2 * X by rw [hX, pow_succ, mul_comm], ← hX] at this
        calc _ ≤ _ := this
          _ = _ := by rw [hE]; ring
      have hV1 : ∑ x ∈ Finset.Ico X (2 * X), (W a (x + X) - W a x) ^ 2 ≤ C * E := by
        have := HC a X X ha hX2 (by omega) le_rfl
        calc _ ≤ _ := this
          _ = C * ((X : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2) := by ring
          _ = _ := by rw [hXE]
      have hV2 : ∑ x ∈ Finset.Ico (2 * X) (3 * X), (W a (x + X) - W a x) ^ 2 ≤ 2 * C * E := by
        have h4 := HC a (2 * X) X ha (by omega) (by omega) (by omega)
        have hsub : Finset.Ico (2 * X) (3 * X) ⊆ Finset.Ico (2 * X) (2 * (2 * X)) :=
          Finset.Ico_subset_Ico le_rfl (by omega)
        calc _ ≤ ∑ x ∈ Finset.Ico (2 * X) (2 * (2 * X)), (W a (x + X) - W a x) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
          _ ≤ _ := h4
          _ = 2 * C * ((X : ℝ) * (X : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2) := by push_cast; ring
          _ = _ := by rw [hXE]
      have key : ∀ u v : ℝ, v ^ 2 ≤ 7 / 6 * u ^ 2 + 7 * (v - u) ^ 2 := by
        intro u v
        nlinarith [sq_nonneg (u - 6 * (v - u))]
      have hS1 : ∑ n ∈ Finset.Ico (2 * X) (3 * X), W a n ^ 2 ≤
          7 / 6 * ∑ n ∈ Finset.Ico X (2 * X), W a n ^ 2 +
          7 * ∑ x ∈ Finset.Ico X (2 * X), (W a (x + X) - W a x) ^ 2 := by
        have := Finset.sum_Ico_add' (fun n => W a n ^ 2) X (2 * X) X
        rw [show X + X = 2 * X by ring, show 2 * X + X = 3 * X by ring] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun x _ => key _ _)
      have hS2 : ∑ n ∈ Finset.Ico (3 * X) (4 * X), W a n ^ 2 ≤
          7 / 6 * ∑ n ∈ Finset.Ico (2 * X) (3 * X), W a n ^ 2 +
          7 * ∑ x ∈ Finset.Ico (2 * X) (3 * X), (W a (x + X) - W a x) ^ 2 := by
        have := Finset.sum_Ico_add' (fun n => W a n ^ 2) (2 * X) (3 * X) X
        rw [show 2 * X + X = 3 * X by ring, show 3 * X + X = 4 * X by ring] at this
        rw [← this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun x _ => key _ _)
      have hsum : ∑ n ∈ Finset.Ico (2 ^ (i + 1)) (2 ^ (i + 1 + 1)), W a n ^ 2 =
          ∑ n ∈ Finset.Ico (2 * X) (3 * X), W a n ^ 2 +
          ∑ n ∈ Finset.Ico (3 * X) (4 * X), W a n ^ 2 := by
        rw [Finset.sum_Ico_consecutive _ (by omega) (by omega)]
        congr 2
        · rw [hX, pow_succ, mul_comm]
        · rw [hX, pow_succ, pow_succ]; ring
      rw [hsum, hsplit, mul_assoc, mul_assoc]
      have hBE : 0 ≤ (2 * (27 + 3 * c) ^ 2 + 120 * C) * E := by positivity
      have hCE : 0 ≤ C * E := by positivity
      have h5 : (2.8 : ℝ) * ((2 * (27 + 3 * c) ^ 2 + 120 * C) * E) ≤
          (2 * (27 + 3 * c) ^ 2 + 120 * C) *
            ((2 : ℝ) ^ ((3 / 2 : ℝ) + δ) * (((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) * P ^ 2)) := by
        rw [← hE]
        nlinarith
      have h6 : 0 ≤ (27 + 3 * c) ^ 2 * E := by positivity
      nlinarith

lemma dy_range (f : ℕ → ℝ) (K α : ℝ) (hK : 0 ≤ K) (hα : 1 ≤ α) (hf0 : f 0 = 0)
    (hblock : ∀ i : ℕ, ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n ≤ K * ((2 : ℝ) ^ i) ^ α)
    (I : ℕ) : ∑ n ∈ Finset.range (2 ^ I), f n ≤ K * ((2 : ℝ) ^ I) ^ α := by
  induction I with
  | zero =>
    rw [pow_zero, Finset.sum_range_one, hf0]
    positivity
  | succ I ih =>
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ I))]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ α := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
    have hsplit : ((2 : ℝ) ^ (I + 1)) ^ α = (2 : ℝ) ^ α * ((2 : ℝ) ^ I) ^ α := by
      rw [pow_succ, mul_comm, Real.mul_rpow (by norm_num) (by positivity)]
    have h3 := hblock I
    have hE : 0 ≤ K * ((2 : ℝ) ^ I) ^ α := by positivity
    rw [hsplit]
    nlinarith

lemma dy_gen (f : ℕ → ℝ) (K α : ℝ) (hK : 0 ≤ K) (hα : 1 ≤ α) (hα2 : α ≤ 2) (hf0 : f 0 = 0)
    (hf : ∀ n, 0 ≤ f n)
    (hblock : ∀ i : ℕ, ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n ≤ K * ((2 : ℝ) ^ i) ^ α)
    (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ Finset.range N, f n ≤ 4 * K * (N : ℝ) ^ α := by
  have h1 : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2 : 2 ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have h3 := dy_range f K α hK hα hf0 hblock (Nat.log 2 N + 1)
  have h4 : ((2 : ℝ) ^ (Nat.log 2 N + 1)) ≤ 2 * (N : ℝ) := by
    have : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h2
    push_cast at this
    rw [pow_succ]; linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h5 : ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ α ≤ 4 * (N : ℝ) ^ α := by
    calc ((2 : ℝ) ^ (Nat.log 2 N + 1)) ^ α ≤ (2 * (N : ℝ)) ^ α :=
          Real.rpow_le_rpow (by positivity) h4 (by linarith)
      _ = (2 : ℝ) ^ α * (N : ℝ) ^ α := Real.mul_rpow (by norm_num) hNpos.le
      _ ≤ 4 * (N : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (two_rpow_le hα2) (by positivity)
  calc ∑ n ∈ Finset.range N, f n ≤ ∑ n ∈ Finset.range (2 ^ (Nat.log 2 N + 1)), f n :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.mpr h1.le) (fun n _ _ => hf n)
    _ ≤ _ := h3
    _ ≤ K * (4 * (N : ℝ) ^ α) := mul_le_mul_of_nonneg_left h5 hK
    _ = _ := by ring

lemma dy_decomp (g : ℕ → ℝ) (I₀ k : ℕ) :
    ∑ n ∈ Finset.Ico (2 ^ I₀) (2 ^ (I₀ + k)), g n =
      ∑ i ∈ Finset.Ico I₀ (I₀ + k), ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), g n := by
  induction k with
  | zero => rw [add_zero, Finset.Ico_self, Finset.Ico_self, Finset.sum_empty, Finset.sum_empty]
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right I₀ k), ← ih,
      Finset.sum_Ico_consecutive _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right I₀ k))
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))]

lemma dy_tail (f : ℕ → ℝ) (K α : ℝ) (hK : 0 ≤ K) (hα : 1 ≤ α) (hα2 : α ≤ 2)
    (hf : ∀ n, 0 ≤ f n)
    (hblock : ∀ i : ℕ, ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n ≤ K * ((2 : ℝ) ^ i) ^ α)
    (X M : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ico X M, f n / (n : ℝ) ^ 3 ≤ 16 * K * (X : ℝ) ^ α / (X : ℝ) ^ 3 := by
  set I₀ := Nat.log 2 X with hI₀
  have h1 : X < 2 ^ (I₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have h2 : 2 ^ I₀ ≤ X := Nat.pow_log_le_self 2 (by omega)
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  set r : ℝ := (2 : ℝ) ^ α / 8 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    have := two_rpow_le hα2
    rw [hr]; linarith
  have hblk : ∀ i : ℕ, ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n / (n : ℝ) ^ 3 ≤ K * r ^ i := by
    intro i
    have hpos : (0 : ℝ) < ((2 : ℝ) ^ i) ^ 3 := by positivity
    calc ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n / (n : ℝ) ^ 3
        ≤ ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n / ((2 : ℝ) ^ i) ^ 3 := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          have hn1 : ((2 ^ i : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          push_cast at hn1
          exact div_le_div_of_nonneg_left (hf n) hpos (pow_le_pow_left₀ (by positivity) hn1 3)
      _ = (∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n) / ((2 : ℝ) ^ i) ^ 3 :=
          (Finset.sum_div _ _ _).symm
      _ ≤ K * ((2 : ℝ) ^ i) ^ α / ((2 : ℝ) ^ i) ^ 3 :=
          div_le_div_of_nonneg_right (hblock i) hpos.le
      _ = K * r ^ i := by
          have e1 : ((2 : ℝ) ^ i) ^ α = ((2 : ℝ) ^ α) ^ i := by
            rw [← Real.rpow_natCast 2 i, ← Real.rpow_mul (by norm_num), mul_comm,
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
          have e2 : ((2 : ℝ) ^ i) ^ 3 = (8 : ℝ) ^ i := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [e1, e2, hr, div_pow, mul_div_assoc]
  have hgeo : ∀ k : ℕ, ∑ i ∈ Finset.Ico I₀ (I₀ + k), K * r ^ i ≤ 2 * K * r ^ I₀ := by
    intro k
    rw [← Finset.mul_sum]
    have h3 := geom_sum_Ico_le_of_lt_one (m := I₀) (n := I₀ + k) hr0 (by linarith : r < 1)
    have h4 : r ^ I₀ / (1 - r) ≤ 2 * r ^ I₀ := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ r ^ I₀ := by positivity
      nlinarith
    calc K * ∑ i ∈ Finset.Ico I₀ (I₀ + k), r ^ i ≤ K * (2 * r ^ I₀) :=
          mul_le_mul_of_nonneg_left (h3.trans h4) hK
      _ = _ := by ring
  have hM : M ≤ 2 ^ (I₀ + M) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left M I₀))
  have hfinal : K * r ^ I₀ ≤ 8 * K * (X : ℝ) ^ α / (X : ℝ) ^ 3 := by
    have e1 : K * r ^ I₀ = K * ((2 : ℝ) ^ I₀) ^ α / ((2 : ℝ) ^ I₀) ^ 3 := by
      have e1 : ((2 : ℝ) ^ I₀) ^ α = ((2 : ℝ) ^ α) ^ I₀ := by
        rw [← Real.rpow_natCast 2 I₀, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have e2 : ((2 : ℝ) ^ I₀) ^ 3 = (8 : ℝ) ^ I₀ := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e1, e2, hr, div_pow, mul_div_assoc]
    have hY1 : ((2 : ℝ) ^ I₀) ≤ (X : ℝ) := by
      have : ((2 ^ I₀ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2
      push_cast at this; exact this
    have hY2 : (X : ℝ) ≤ 2 * (2 : ℝ) ^ I₀ := by
      have : (X : ℝ) ≤ ((2 ^ (I₀ + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at this; rw [pow_succ] at this; linarith
    have hYpos : (0 : ℝ) < (2 : ℝ) ^ I₀ := by positivity
    have h5 : ((2 : ℝ) ^ I₀) ^ α ≤ (X : ℝ) ^ α := Real.rpow_le_rpow hYpos.le hY1 (by linarith)
    have h6 : (X : ℝ) ^ 3 ≤ 8 * ((2 : ℝ) ^ I₀) ^ 3 := by
      calc (X : ℝ) ^ 3 ≤ (2 * (2 : ℝ) ^ I₀) ^ 3 := pow_le_pow_left₀ hXpos.le hY2 3
        _ = _ := by ring
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
    have hXα : 0 ≤ (X : ℝ) ^ α := by positivity
    calc K * ((2 : ℝ) ^ I₀) ^ α * (X : ℝ) ^ 3
        ≤ K * (X : ℝ) ^ α * (8 * ((2 : ℝ) ^ I₀) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 hK) h6 (by positivity) (by positivity)
      _ = _ := by ring
  calc ∑ n ∈ Finset.Ico X M, f n / (n : ℝ) ^ 3
      ≤ ∑ n ∈ Finset.Ico (2 ^ I₀) (2 ^ (I₀ + M)), f n / (n : ℝ) ^ 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico h2 hM)
          (fun n _ _ => div_nonneg (hf n) (by positivity))
    _ = ∑ i ∈ Finset.Ico I₀ (I₀ + M), ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), f n / (n : ℝ) ^ 3 :=
        dy_decomp _ I₀ M
    _ ≤ ∑ i ∈ Finset.Ico I₀ (I₀ + M), K * r ^ i := Finset.sum_le_sum (fun i _ => hblk i)
    _ ≤ 2 * K * r ^ I₀ := hgeo M
    _ ≤ 2 * (8 * K * (X : ℝ) ^ α / (X : ℝ) ^ 3) := by linarith
    _ = _ := by ring

lemma arith (hRH : RiemannHypothesis) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℕ, 0 < a →
      (∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.range N, W a n ^ 2 ≤
        K * (N : ℝ) ^ ((3 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2) ∧
      (∀ X M : ℕ, 1 ≤ X → ∑ n ∈ Finset.Ico X M, W a n ^ 2 / (n : ℝ) ^ 3 ≤
        K * (X : ℝ) ^ ((3 / 2 : ℝ) + δ) / (X : ℝ) ^ 3 * svP (1 / 4) a ^ 2) ∧
      (∀ Y j : ℕ, 2 ≤ Y → 1 ≤ j → j ≤ Y →
        ∑ y ∈ Finset.Ico Y (16 * Y), (W a (y + j) - W a y) ^ 2 ≤
          K * (Y : ℝ) * (j : ℝ) ^ ((1 / 2 : ℝ) + δ) * svP (1 / 4) a ^ 2) := by
  obtain ⟨B, hB, HB⟩ := block_bound hRH hδ
  obtain ⟨C, hC, HC⟩ := var_base hRH hδ
  refine ⟨16 * B + 15 * C, by positivity, fun a ha => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = svP (1 / 4) a := ⟨_, rfl⟩
  rw [← hP]
  have hblock : ∀ i : ℕ, ∑ n ∈ Finset.Ico (2 ^ i) (2 ^ (i + 1)), (fun n => W a n ^ 2) n ≤
      (B * P ^ 2) * ((2 : ℝ) ^ i) ^ ((3 / 2 : ℝ) + δ) := by
    intro i
    have := HB a ha i
    rw [← hP] at this
    calc _ ≤ _ := this
      _ = _ := by ring
  have hBP : 0 ≤ B * P ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · intro N hN
    have h1 := dy_gen (fun n => W a n ^ 2) (B * P ^ 2) ((3 / 2 : ℝ) + δ) hBP (by linarith)
      (by linarith) (by simp only [W_zero]; norm_num) (fun n => sq_nonneg _) hblock N hN
    have h2 : 0 ≤ (N : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = 4 * B * ((N : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2) := by ring
      _ ≤ (16 * B + 15 * C) * ((N : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) h2
      _ = _ := by ring
  · intro X M hX
    have h1 := dy_tail (fun n => W a n ^ 2) (B * P ^ 2) ((3 / 2 : ℝ) + δ) hBP (by linarith)
      (by linarith) (fun n => sq_nonneg _) hblock X M hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
    have h2 : 0 ≤ (X : ℝ) ^ ((3 / 2 : ℝ) + δ) / (X : ℝ) ^ 3 * P ^ 2 := by positivity
    calc _ ≤ _ := h1
      _ = 16 * B * ((X : ℝ) ^ ((3 / 2 : ℝ) + δ) / (X : ℝ) ^ 3 * P ^ 2) := by ring
      _ ≤ (16 * B + 15 * C) * ((X : ℝ) ^ ((3 / 2 : ℝ) + δ) / (X : ℝ) ^ 3 * P ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) h2
      _ = _ := by ring
  · intro Y j hY hj hjY
    have h1 := HC a Y j ha hY hj hjY
    have h2 := HC a (2 * Y) j ha (by omega) hj (by omega)
    have h3 := HC a (4 * Y) j ha (by omega) hj (by omega)
    have h4 := HC a (8 * Y) j ha (by omega) hj (by omega)
    rw [show 2 * (2 * Y) = 4 * Y by ring] at h2
    rw [show 2 * (4 * Y) = 8 * Y by ring] at h3
    rw [show 2 * (8 * Y) = 16 * Y by ring] at h4
    rw [← hP] at h1 h2 h3 h4
    push_cast at h2 h3 h4
    rw [← Finset.sum_Ico_consecutive _ (show Y ≤ 2 * Y by omega) (show 2 * Y ≤ 16 * Y by omega),
      ← Finset.sum_Ico_consecutive _ (show 2 * Y ≤ 4 * Y by omega) (show 4 * Y ≤ 16 * Y by omega),
      ← Finset.sum_Ico_consecutive _ (show 4 * Y ≤ 8 * Y by omega) (show 8 * Y ≤ 16 * Y by omega)]
    have h5 : 0 ≤ (Y : ℝ) * (j : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2 := by positivity
    have h6 : 0 ≤ B * ((Y : ℝ) * (j : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2) := by positivity
    nlinarith

lemma P_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℕ, 0 < a → svP (1 / 4) a ≤ c * (a : ℝ) ^ δ := by
  obtain ⟨C, hC, H⟩ := sv_rad_to_P hδ
  refine ⟨C, hC, fun a ha => H a a ha ha ?_⟩
  have hrad : svRad a ≤ (a : ℝ) := by
    unfold svRad
    have h1 : (∏ p ∈ a.primeFactors, p) ≤ a :=
      Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
    have h2 : ((∏ p ∈ a.primeFactors, p : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
    rw [Nat.cast_prod] at h2
    exact h2
  refine hrad.trans ?_
  rcases Nat.lt_or_ge a 2 with h | h
  · have ha1 : a = 1 := by omega
    rw [ha1, Nat.cast_one]
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by norm_num)) _)
  · have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast h
    have hlog1 : 1 ≤ Real.log (2 * (a : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      linarith
    have h3 : Real.log (2 * (a : ℝ)) ≤ Real.log (2 * (a : ℝ)) ^ (4 / 3 : ℝ) := by
      calc Real.log (2 * (a : ℝ)) = Real.log (2 * (a : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog1 (by norm_num)
    calc (a : ℝ) ≤ 2 * (a : ℝ) := by linarith
      _ = Real.exp (Real.log (2 * (a : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr h3

lemma mean_tendsto (hRH : RiemannHypothesis) (a : ℕ) (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ => (∑ q ∈ Finset.Icc 1 n, svV a q) / (n : ℝ)) Filter.atTop
      (nhds (svM a)) := by
  obtain ⟨K, hK, HK⟩ := arith hRH (δ := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨h1, -, -⟩ := HK a ha
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = svP (1 / 4) a := ⟨_, rfl⟩
  rw [← hP] at h1
  have hsq : ∀ n : ℕ, 1 ≤ n → (W a n / (n : ℝ)) ^ 2 ≤
      (4 * K * P ^ 2) * ((n : ℝ) ^ (-(1 / 4 : ℝ))) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 := h1 (n + 1) (by omega)
    have h3 : W a n ^ 2 ≤ ∑ m ∈ Finset.range (n + 1), W a m ^ 2 :=
      Finset.single_le_sum (f := fun m => W a m ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.self_mem_range_succ n)
    have h4 : ((n + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) ≤ 4 * (n : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) := by
      have h5 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
        push_cast
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      calc ((n + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) ≤ (2 * (n : ℝ)) ^ ((3 / 2 : ℝ) + 1 / 4) :=
            Real.rpow_le_rpow (by positivity) h5 (by norm_num)
        _ = (2 : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) * (n : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) :=
            Real.mul_rpow (by norm_num) hnpos.le
        _ ≤ 4 * (n : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) :=
            mul_le_mul_of_nonneg_right (two_rpow_le (by norm_num)) (by positivity)
    have h6 : (n : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) = (n : ℝ) ^ (-(1 / 4 : ℝ)) * (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hnpos]
      norm_num
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h7 : 0 ≤ K * P ^ 2 := by positivity
    calc W a n ^ 2 ≤ K * ((n + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) * P ^ 2 := h3.trans h2
      _ = (K * P ^ 2) * ((n + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4) := by ring
      _ ≤ (K * P ^ 2) * (4 * (n : ℝ) ^ ((3 / 2 : ℝ) + 1 / 4)) :=
          mul_le_mul_of_nonneg_left h4 h7
      _ = _ := by rw [h6]; ring
  have hlim0 : Filter.Tendsto (fun n : ℕ => (4 * K * P ^ 2) * ((n : ℝ) ^ (-(1 / 4 : ℝ))))
      Filter.atTop (nhds 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_natCast_atTop_atTop).const_mul (4 * K * P ^ 2)
    rw [mul_zero] at this
    exact this
  have hsq0 : Filter.Tendsto (fun n : ℕ => (W a n / (n : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => sq_nonneg _) ?_ hlim0
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn using hsq n hn
  have habs : Filter.Tendsto (fun n : ℕ => W a n / (n : ℝ)) Filter.atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at this
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply]
    exact Real.sqrt_sq_eq_abs _
  have hfin := habs.add_const (svM a)
  rw [zero_add] at hfin
  refine hfin.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : W a n = (∑ q ∈ Finset.Icc 1 n, svV a q) - (n : ℝ) * svM a := by
    have := W_diff a 0 n
    rw [W_zero, sub_zero, zero_add] at this
    rw [this]
    rfl
  rw [hW]
  field_simp
  ring


lemma kernel_bounds (Φ : ℝ → ℝ) (hΦ : ∀ n : ℕ, ContDiff ℝ n Φ)
    (hsupp : ∀ u : ℝ, u ∉ Set.Icc (1 : ℝ) 2 → Φ u = 0) :
    ∃ C : ℝ, 0 < C ∧
      Continuous (fun t : ℝ => ∫ u : ℝ, (Φ u : ℂ) *
        Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ))) ∧
      (∀ t : ℝ, ‖∫ u : ℝ, (Φ u : ℂ) *
        Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ))‖ ≤ C / (1 + |t|) ^ 4) ∧
      (∀ t t' : ℝ, |t' - t| ≤ 1 →
        ‖(∫ u : ℝ, (Φ u : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * u * t' : ℝ) : ℂ))) -
          ∫ u : ℝ, (Φ u : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ))‖ ≤
          C * |t' - t| / (1 + |t|) ^ 3) := by
  have hcs : HasCompactSupport (fun u : ℝ => (Φ u : ℂ)) := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
    intro u hu
    by_contra h
    exact hu (by simp only [hsupp u h, Complex.ofReal_zero])
  have hsm : ContDiff ℝ ∞ (fun u : ℝ => (Φ u : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_infty.mpr hΦ)
  obtain ⟨F, hFdef⟩ : ∃ F : 𝓢(ℝ, ℂ), F = 𝓕 (hcs.toSchwartzMap hsm) := ⟨_, rfl⟩
  have hF : ∀ t : ℝ, F t = ∫ u : ℝ, (Φ u : ℂ) *
      Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ)) := by
    intro t
    rw [hFdef, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show _ • (Φ u : ℂ) = (Φ u : ℂ) * Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ))
    rw [smul_eq_mul, mul_comm, mul_comm Complex.I]
  have hFfun : (fun t : ℝ => ∫ u : ℝ, (Φ u : ℂ) *
      Complex.exp (Complex.I * ((-2 * Real.pi * u * t : ℝ) : ℂ))) = fun t => F t :=
    funext fun t => (hF t).symm
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = 2 ^ 4 *
      ((Finset.Iic ((4, 1) : ℕ × ℕ)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) F := ⟨_, rfl⟩
  have h0 : ∀ t : ℝ, (1 + |t|) ^ 4 * ‖F t‖ ≤ S := by
    intro t
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 1)) (k := 4) (n := 0)
      le_rfl (by norm_num) F t
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    rw [hSdef]; exact this
  have h1 : ∀ t : ℝ, (1 + |t|) ^ 3 * ‖deriv F t‖ ≤ S := by
    intro t
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (4, 1)) (k := 3) (n := 1)
      (by norm_num) le_rfl F t
    rw [norm_iteratedFDeriv_one, Real.norm_eq_abs, ← norm_deriv_eq_norm_fderiv] at this
    rw [hSdef]; exact this
  have hS0 : 0 ≤ S := le_trans (by positivity) (h0 0)
  have hdiff : ∀ t : ℝ, DifferentiableAt ℝ F t := fun t => F.differentiableAt
  refine ⟨8 * S + 1, by linarith, ?_, ?_, ?_⟩
  · rw [hFfun]; exact F.continuous
  · intro t
    rw [← hF t, le_div_iff₀ (by positivity)]
    have := h0 t
    have h2 : 0 ≤ (1 + |t|) ^ 4 * ‖F t‖ := by positivity
    linarith [mul_comm ((1 + |t|) ^ 4) ‖F t‖]
  · intro t t' htt
    rw [← hF t, ← hF t']
    have hb : ∀ v ∈ Set.uIcc t t', ‖deriv F v‖ ≤ (8 * S + 1) / (1 + |t|) ^ 3 := by
      intro v hv
      have hv1 : |v - t| ≤ 1 := (Set.abs_sub_left_of_mem_uIcc hv).trans htt
      have hv2 : 1 + |t| ≤ 2 * (1 + |v|) := by
        have : |t| ≤ |v| + |v - t| := by
          have := abs_sub_abs_le_abs_sub t v
          rw [abs_sub_comm t v] at this
          linarith
        linarith [abs_nonneg v]
      have hv3 : (1 + |t|) ^ 3 ≤ 8 * (1 + |v|) ^ 3 := by
        calc (1 + |t|) ^ 3 ≤ (2 * (1 + |v|)) ^ 3 := pow_le_pow_left₀ (by positivity) hv2 3
          _ = _ := by ring
      rw [le_div_iff₀ (by positivity)]
      have h4 := h1 v
      have h5 : 0 ≤ ‖deriv F v‖ := norm_nonneg _
      calc ‖deriv F v‖ * (1 + |t|) ^ 3 ≤ ‖deriv F v‖ * (8 * (1 + |v|) ^ 3) :=
            mul_le_mul_of_nonneg_left hv3 h5
        _ = 8 * ((1 + |v|) ^ 3 * ‖deriv F v‖) := by ring
        _ ≤ 8 * S + 1 := by linarith
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => F t) (s := Set.uIcc t t')
      (fun v _ => hdiff v) hb (convex_uIcc t t') Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs] at this
    calc ‖F t' - F t‖ ≤ (8 * S + 1) / (1 + |t|) ^ 3 * |t' - t| := this
      _ = _ := by ring


lemma tele_sq (s : ℝ) (hs : 0 < s) (R : ℕ) :
    ∑ j ∈ Finset.Icc 1 R, s / (1 + (j : ℝ) * s) ^ 2 ≤ 1 - 1 / (1 + (R : ℝ) * s) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 1 + (R : ℝ) * s := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 + ((R + 1 : ℕ) : ℝ) * s := ⟨_, rfl⟩
    have hAB : B = A + s := by rw [hA, hB]; push_cast; ring
    have h1 : 0 < A := by rw [hA]; positivity
    have h2 : 0 < B := by rw [hB]; positivity
    have key : s / B ^ 2 ≤ 1 / A - 1 / B := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ s * B * (B - A) := by
        rw [hAB]; ring_nf; positivity
      rw [hAB]; rw [hAB] at this
      nlinarith
    rw [← hA] at ih
    rw [← hB]
    linarith

lemma inv_sq_sum (X M : ℕ) (hX : 1 ≤ X) :
    ∑ n ∈ Finset.Ico X M, 1 / (n : ℝ) ^ 2 ≤ 2 / (X : ℝ) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
  rcases le_or_gt X M with h | h
  · have : ∑ n ∈ Finset.Ico X M, 1 / (n : ℝ) ^ 2 ≤ 2 / (X : ℝ) - 2 / (M : ℝ) := by
      induction M, h using Nat.le_induction with
      | base => simp
      | succ M hM ih =>
        rw [Finset.sum_Ico_succ_top hM]
        have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
        have key : 1 / (M : ℝ) ^ 2 ≤ 2 / (M : ℝ) - 2 / ((M + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ hMpos.ne' (by positivity), div_le_div_iff₀ (by positivity)
            (by positivity)]
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
          nlinarith [sq_nonneg (M : ℝ), mul_pos hMpos hMpos]
        linarith
    have h2 : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    positivity

lemma near_reindex (G : ℕ → ℝ) (y R : ℕ) (hR : R ≤ y) :
    ∑ n ∈ Finset.Ico (y - R) (y + R + 1), G n =
      G y + ∑ j ∈ Finset.Icc 1 R, (G (y + j) + G (y - j)) := by
  induction R with
  | zero => simp
  | succ R ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_eq_sum_Ico_succ_bot (by omega),
      show y - (R + 1) + 1 = y - R by omega, show y + (R + 1) = y + R + 1 by ring, ih',
      Finset.sum_Icc_succ_top (by omega)]
    ring_nf

lemma tele_c (g : ℕ → ℂ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (g n - g (n + 1)) = g a - g b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih => rw [Finset.sum_Ico_succ_top hb, ih]; ring

lemma cs_weighted {ι : Type*} (s : Finset ι) (ρ d : ι → ℝ) (hρ : ∀ i ∈ s, 0 ≤ ρ i) :
    (∑ i ∈ s, ρ i * |d i|) ^ 2 ≤ (∑ i ∈ s, ρ i) * ∑ i ∈ s, ρ i * d i ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hρ
    (fun i hi => mul_nonneg (hρ i hi) (sq_nonneg _))
  intro i _
  rw [mul_pow, sq_abs]
  exact le_of_eq (by ring)

lemma abel (Wf : ℕ → ℝ) (hW0 : Wf 0 = 0) (g : ℕ → ℂ) (M : ℕ) :
    ∑ n ∈ Finset.range M, ((Wf (n + 1) - Wf n : ℝ) : ℂ) * g (n + 1) =
      (Wf M : ℂ) * g (M + 1) + ∑ n ∈ Finset.range (M + 1), (Wf n : ℂ) * (g n - g (n + 1)) := by
  induction M with
  | zero => simp [hW0]
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 1)]
    push_cast
    ring

lemma pointwise (Wf : ℕ → ℝ) (g : ℕ → ℂ) (y R M : ℕ) (hR : R ≤ y) (hM : y + R + 1 ≤ M)
    (ρ : ℕ → ℝ) (hρ : ∀ j, 0 ≤ ρ j)
    (hnp : ∀ j ∈ Finset.Icc 1 R, ‖g (y + j) - g (y + j + 1)‖ ≤ ρ j)
    (hnm : ∀ j ∈ Finset.Icc 1 R, ‖g (y - j) - g (y - j + 1)‖ ≤ ρ j)
    (η : ℝ) (hη : 0 ≤ η) (hlo : ∀ n, n < y - R → ‖g n - g (n + 1)‖ ≤ η)
    (τ σ : ℝ) (_hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hhi : ∀ n, y + R + 1 ≤ n → ‖g n - g (n + 1)‖ ≤ τ / (n : ℝ) ^ 3)
    (hhi2 : ∀ n, y + R + 1 ≤ n → ‖g n - g (n + 1)‖ ≤ σ / (n : ℝ) ^ 2)
    (γ : ℝ) (hmid : ‖g (y - R) - g (y + R + 1)‖ ≤ γ) :
    ‖∑ n ∈ Finset.range M, (Wf n : ℂ) * (g n - g (n + 1))‖ ^ 2 ≤
      4 * (2 * (∑ j ∈ Finset.Icc 1 R, ρ j) *
            (∑ j ∈ Finset.Icc 1 R, ρ j * ((Wf (y + j) - Wf y) ^ 2 + (Wf (y - j) - Wf y) ^ 2))
        + Wf y ^ 2 * γ ^ 2
        + (y : ℝ) * η * (η * ∑ n ∈ Finset.range y, Wf n ^ 2)
        + (2 * σ / ((y + R + 1 : ℕ) : ℝ)) *
            (τ * ∑ n ∈ Finset.Ico (y + R + 1) M, Wf n ^ 2 / (n : ℝ) ^ 3)) := by
  have hsplit : ∑ n ∈ Finset.range M, (Wf n : ℂ) * (g n - g (n + 1)) =
      ∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1)) +
      (∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)) +
        (Wf y : ℂ) * (g (y - R) - g (y + R + 1))) +
      ∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1)) := by
    have e1 : ∑ n ∈ Finset.Ico (y - R) (y + R + 1), (Wf n : ℂ) * (g n - g (n + 1)) =
        ∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)) +
        (Wf y : ℂ) * (g (y - R) - g (y + R + 1)) := by
      rw [← tele_c g (y - R) (y + R + 1) (by omega), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast; ring
    rw [← Finset.sum_range_add_sum_Ico _ (show y - R ≤ M by omega),
      ← Finset.sum_Ico_consecutive _ (show y - R ≤ y + R + 1 by omega) hM, e1]
    ring
  -- piece 1 : near
  have hu1 : ‖∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1))‖ ^ 2 ≤
      2 * (∑ j ∈ Finset.Icc 1 R, ρ j) *
        (∑ j ∈ Finset.Icc 1 R, ρ j * ((Wf (y + j) - Wf y) ^ 2 + (Wf (y - j) - Wf y) ^ 2)) := by
    have h1 : ‖∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1))‖ ≤
        ∑ n ∈ Finset.Ico (y - R) (y + R + 1), |Wf n - Wf y| * ‖(g n - g (n + 1))‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun n _ => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [near_reindex (fun n => |Wf n - Wf y| * ‖(g n - g (n + 1))‖) y R hR] at h1
    simp only [sub_self, abs_zero, zero_mul, zero_add] at h1
    have h2 : ∑ j ∈ Finset.Icc 1 R, (|Wf (y + j) - Wf y| * ‖(g (y + j) - g (y + j + 1))‖ +
        |Wf (y - j) - Wf y| * ‖(g (y - j) - g (y - j + 1))‖) ≤
        ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y + j) - Wf y| +
        ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y - j) - Wf y| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun j hj => ?_)
      have a1 := mul_le_mul_of_nonneg_left (hnp j hj) (abs_nonneg (Wf (y + j) - Wf y))
      have a2 := mul_le_mul_of_nonneg_left (hnm j hj) (abs_nonneg (Wf (y - j) - Wf y))
      linarith
    have h3 := cs_weighted (Finset.Icc 1 R) ρ (fun j => Wf (y + j) - Wf y) (fun j _ => hρ j)
    have h4 := cs_weighted (Finset.Icc 1 R) ρ (fun j => Wf (y - j) - Wf y) (fun j _ => hρ j)
    have h5 : 0 ≤ ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y + j) - Wf y| :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hρ j) (abs_nonneg _))
    have h6 : 0 ≤ ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y - j) - Wf y| :=
      Finset.sum_nonneg (fun j _ => mul_nonneg (hρ j) (abs_nonneg _))
    have h7 : ‖∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1))‖ ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y + j) - Wf y| +
        ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y - j) - Wf y|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (h1.trans h2) 2
    have h8 : ∑ j ∈ Finset.Icc 1 R, ρ j * ((Wf (y + j) - Wf y) ^ 2 + (Wf (y - j) - Wf y) ^ 2) =
        ∑ j ∈ Finset.Icc 1 R, ρ j * (Wf (y + j) - Wf y) ^ 2 +
        ∑ j ∈ Finset.Icc 1 R, ρ j * (Wf (y - j) - Wf y) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [h8]
    nlinarith [sq_nonneg (∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y + j) - Wf y| -
        ∑ j ∈ Finset.Icc 1 R, ρ j * |Wf (y - j) - Wf y|)]
  -- piece 2 : mid
  have hu2 : ‖(Wf y : ℂ) * (g (y - R) - g (y + R + 1))‖ ^ 2 ≤ Wf y ^ 2 * γ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hmid 2) (sq_nonneg _)
  -- piece 3 : low far
  have hu3 : ‖∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1))‖ ^ 2 ≤
      (y : ℝ) * η * (η * ∑ n ∈ Finset.range y, Wf n ^ 2) := by
    have h1 : ‖∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1))‖ ≤
        ∑ n ∈ Finset.range (y - R), η * |Wf n| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n hn => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hlo n (Finset.mem_range.mp hn)) (abs_nonneg _)
    have h2 := cs_weighted (Finset.range (y - R)) (fun _ => η) Wf (fun _ _ => hη)
    have h3 : ∑ _n ∈ Finset.range (y - R), η ≤ (y : ℝ) * η := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le y R) hη
    have h4 : ∑ n ∈ Finset.range (y - R), η * Wf n ^ 2 ≤ η * ∑ n ∈ Finset.range y, Wf n ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (Nat.sub_le y R)) (fun _ _ _ => sq_nonneg _)) hη
    calc _ ≤ (∑ n ∈ Finset.range (y - R), η * |Wf n|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul h3 h4 (Finset.sum_nonneg (fun _ _ => mul_nonneg hη (sq_nonneg _)))
          (by positivity)
  -- piece 4 : high far
  have hu4 : ‖∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1))‖ ^ 2 ≤
      (2 * σ / ((y + R + 1 : ℕ) : ℝ)) *
        (τ * ∑ n ∈ Finset.Ico (y + R + 1) M, Wf n ^ 2 / (n : ℝ) ^ 3) := by
    have h1 : ‖∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1))‖ ≤
        ∑ n ∈ Finset.Ico (y + R + 1) M, ‖(g n - g (n + 1))‖ * |Wf n| := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun n _ => ?_)))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    have h2 := cs_weighted (Finset.Ico (y + R + 1) M) (fun n => ‖(g n - g (n + 1))‖) Wf
      (fun _ _ => norm_nonneg _)
    have h3 : ∑ n ∈ Finset.Ico (y + R + 1) M, ‖(g n - g (n + 1))‖ ≤ 2 * σ / ((y + R + 1 : ℕ) : ℝ) := by
      calc ∑ n ∈ Finset.Ico (y + R + 1) M, ‖(g n - g (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico (y + R + 1) M, σ * (1 / (n : ℝ) ^ 2) := by
            refine Finset.sum_le_sum (fun n hn => ?_)
            rw [mul_one_div]
            exact hhi2 n (Finset.mem_Ico.mp hn).1
        _ = σ * ∑ n ∈ Finset.Ico (y + R + 1) M, 1 / (n : ℝ) ^ 2 := by rw [Finset.mul_sum]
        _ ≤ σ * (2 / ((y + R + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (inv_sq_sum _ _ (by omega)) hσ
        _ = _ := by ring
    have h4 : ∑ n ∈ Finset.Ico (y + R + 1) M, ‖(g n - g (n + 1))‖ * Wf n ^ 2 ≤
        τ * ∑ n ∈ Finset.Ico (y + R + 1) M, Wf n ^ 2 / (n : ℝ) ^ 3 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun n hn => ?_)
      have := mul_le_mul_of_nonneg_right (hhi n (Finset.mem_Ico.mp hn).1) (sq_nonneg (Wf n))
      calc _ ≤ _ := this
        _ = _ := by ring
    calc _ ≤ (∑ n ∈ Finset.Ico (y + R + 1) M, ‖(g n - g (n + 1))‖ * |Wf n|) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
      _ ≤ _ := mul_le_mul h3 h4
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)))
          (by positivity)
  rw [hsplit]
  have n1 := norm_add_le (∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1)) +
      (∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)) +
        (Wf y : ℂ) * (g (y - R) - g (y + R + 1))))
      (∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1)))
  have n2 := norm_add_le (∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1)))
      (∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)) +
        (Wf y : ℂ) * (g (y - R) - g (y + R + 1)))
  have n3 := norm_add_le (∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)))
      ((Wf y : ℂ) * (g (y - R) - g (y + R + 1)))
  set u1 := ‖∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1))‖
  set u2 := ‖(Wf y : ℂ) * (g (y - R) - g (y + R + 1))‖
  set u3 := ‖∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1))‖
  set u4 := ‖∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1))‖
  have hu1' : 0 ≤ u1 := norm_nonneg _
  have hu2' : 0 ≤ u2 := norm_nonneg _
  have hu3' : 0 ≤ u3 := norm_nonneg _
  have hu4' : 0 ≤ u4 := norm_nonneg _
  have hall : ‖∑ n ∈ Finset.range (y - R), (Wf n : ℂ) * (g n - g (n + 1)) +
      (∑ n ∈ Finset.Ico (y - R) (y + R + 1), ((Wf n - Wf y : ℝ) : ℂ) * (g n - g (n + 1)) +
        (Wf y : ℂ) * (g (y - R) - g (y + R + 1))) +
      ∑ n ∈ Finset.Ico (y + R + 1) M, (Wf n : ℂ) * (g n - g (n + 1))‖ ≤ u1 + u2 + u3 + u4 := by linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hall 2
  nlinarith [sq_nonneg (u1 - u2), sq_nonneg (u1 - u3), sq_nonneg (u1 - u4), sq_nonneg (u2 - u3),
    sq_nonneg (u2 - u4), sq_nonneg (u3 - u4)]


lemma term1 (Wf : ℕ → ℝ) (KP β s Ck : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1) (hs : 0 < s)
    (hCk : 0 ≤ Ck) (hKP : 0 ≤ KP) (R y₀ y₁ : ℕ) (h4 : 4 * R ≤ y₀)
    (h16 : y₁ < 16 * R)
    (hV : ∀ j : ℕ, 1 ≤ j → j ≤ R → ∑ y ∈ Finset.Ico R (16 * R), (Wf (y + j) - Wf y) ^ 2 ≤
      KP * (R : ℝ) * (j : ℝ) ^ β) :
    ∑ y ∈ Finset.Icc y₀ y₁, ∑ j ∈ Finset.Icc 1 R, (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
        ((Wf (y + j) - Wf y) ^ 2 + (Wf (y - j) - Wf y) ^ 2) ≤
      16 * Ck * KP * (R : ℝ) * (1 / s) ^ β := by
  rw [Finset.sum_comm]
  have hH : 0 < 1 / s := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 R, ∑ y ∈ Finset.Icc y₀ y₁, (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
        ((Wf (y + j) - Wf y) ^ 2 + (Wf (y - j) - Wf y) ^ 2) ≤
      (16 * Ck * KP * (R : ℝ) * (1 / s) ^ β) * (s / (1 + (j : ℝ) * s) ^ 2) := by
    intro j hj
    obtain ⟨hj1, hjR⟩ := Finset.mem_Icc.mp hj
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    have hB : 0 < 1 + (j : ℝ) * s := by positivity
    have hsub : Finset.Icc y₀ y₁ ⊆ Finset.Ico R (16 * R) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      rw [Finset.mem_Ico]
      omega
    have hplus : ∑ y ∈ Finset.Icc y₀ y₁, (Wf (y + j) - Wf y) ^ 2 ≤ KP * (R : ℝ) * (j : ℝ) ^ β :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
        (hV j hj1 hjR)
    have hminus : ∑ y ∈ Finset.Icc y₀ y₁, (Wf (y - j) - Wf y) ^ 2 ≤
        KP * (R : ℝ) * (j : ℝ) ^ β := by
      have hinj : Set.InjOn (fun y : ℕ => y - j) (Finset.Icc y₀ y₁ : Set ℕ) := by
        intro u hu v hv huv
        rw [Finset.mem_coe, Finset.mem_Icc] at hu hv
        simp only at huv
        omega
      have e1 : ∑ y ∈ Finset.Icc y₀ y₁, (Wf (y - j) - Wf y) ^ 2 =
          ∑ y' ∈ (Finset.Icc y₀ y₁).image (fun y : ℕ => y - j), (Wf (y' + j) - Wf y') ^ 2 := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun y hy => ?_)
        rw [Finset.mem_Icc] at hy
        rw [show y - j + j = y by omega]
        ring
      have hsub2 : (Finset.Icc y₀ y₁).image (fun y : ℕ => y - j) ⊆ Finset.Ico R (16 * R) := by
        intro y' hy'
        rw [Finset.mem_image] at hy'
        obtain ⟨y, hy, rfl⟩ := hy'
        rw [Finset.mem_Icc] at hy
        rw [Finset.mem_Ico]
        omega
      rw [e1]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => sq_nonneg _)).trans
        (hV j hj1 hjR)
    have hjβ : (j : ℝ) ^ β ≤ (1 / s) ^ β * (1 + (j : ℝ) * s) := by
      have h1 : (j : ℝ) ≤ (1 / s) * (1 + (j : ℝ) * s) := by
        have : (1 / s) * (1 + (j : ℝ) * s) = 1 / s + j := by field_simp
        rw [this]; linarith
      calc (j : ℝ) ^ β ≤ ((1 / s) * (1 + (j : ℝ) * s)) ^ β :=
            Real.rpow_le_rpow hjpos.le h1 hβ.le
        _ = (1 / s) ^ β * (1 + (j : ℝ) * s) ^ β := Real.mul_rpow hH.le hB.le
        _ ≤ (1 / s) ^ β * (1 + (j : ℝ) * s) ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by nlinarith) hβ1) (by positivity)
        _ = _ := by rw [Real.rpow_one]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hc0 : 0 ≤ 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 := by positivity
    calc 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 *
          (∑ y ∈ Finset.Icc y₀ y₁, (Wf (y + j) - Wf y) ^ 2 +
            ∑ y ∈ Finset.Icc y₀ y₁, (Wf (y - j) - Wf y) ^ 2)
        ≤ 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 * (2 * (KP * (R : ℝ) * (j : ℝ) ^ β)) :=
          mul_le_mul_of_nonneg_left (by linarith) hc0
      _ ≤ 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 *
            (2 * (KP * (R : ℝ) * ((1 / s) ^ β * (1 + (j : ℝ) * s)))) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          have : 0 ≤ KP * (R : ℝ) := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hjβ this]
      _ = _ := by field_simp; ring
  calc _ ≤ ∑ j ∈ Finset.Icc 1 R,
        (16 * Ck * KP * (R : ℝ) * (1 / s) ^ β) * (s / (1 + (j : ℝ) * s) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (16 * Ck * KP * (R : ℝ) * (1 / s) ^ β) *
        ∑ j ∈ Finset.Icc 1 R, s / (1 + (j : ℝ) * s) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (16 * Ck * KP * (R : ℝ) * (1 / s) ^ β) * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := tele_sq s hs R
        have h2 : (0 : ℝ) ≤ 1 / (1 + (R : ℝ) * s) := by positivity
        linarith
    _ = _ := mul_one _

lemma int_le_sum (F : ℕ → ℝ) (hF : ∀ y, 0 ≤ F y) (h : ℝ → ℝ) (A B : ℝ) (hA : 0 ≤ A)
    (hmeas : MeasureTheory.AEStronglyMeasurable h (MeasureTheory.volume.restrict (Set.Icc A B)))
    (h0 : ∀ x ∈ Set.Icc A B, 0 ≤ h x) (hle : ∀ x ∈ Set.Icc A B, h x ≤ F ⌊x⌋₊) :
    MeasureTheory.IntegrableOn h (Set.Icc A B) ∧
      ∫ x in Set.Icc A B, h x ≤ ∑ y ∈ Finset.Icc ⌊A⌋₊ ⌊B⌋₊, F y := by
  set G : ℝ → ℝ := fun x => ∑ y ∈ Finset.Icc ⌊A⌋₊ ⌊B⌋₊,
    (Set.Ico (y : ℝ) ((y : ℝ) + 1)).indicator (fun _ => F y) x with hG
  have hGint : MeasureTheory.Integrable G := by
    refine MeasureTheory.integrable_finsetSum _ (fun y _ => ?_)
    refine (MeasureTheory.integrableOn_const ?_).integrable_indicator measurableSet_Ico
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hG0 : ∀ x, 0 ≤ G x := fun x =>
    Finset.sum_nonneg (fun (y : ℕ) _ => Set.indicator_nonneg (fun _ _ => hF y) x)
  have hGle : ∀ x ∈ Set.Icc A B, h x ≤ G x := by
    intro x hx
    have hx0 : 0 ≤ x := hA.trans hx.1
    refine (hle x hx).trans ?_
    have hmem : ⌊x⌋₊ ∈ Finset.Icc ⌊A⌋₊ ⌊B⌋₊ :=
      Finset.mem_Icc.mpr ⟨Nat.floor_le_floor hx.1, Nat.floor_le_floor hx.2⟩
    have hterm : F ⌊x⌋₊ = (Set.Ico ((⌊x⌋₊ : ℕ) : ℝ) (((⌊x⌋₊ : ℕ) : ℝ) + 1)).indicator
        (fun _ => F ⌊x⌋₊) x := by
      rw [Set.indicator_of_mem]
      exact ⟨Nat.floor_le hx0, Nat.lt_floor_add_one x⟩
    rw [hterm]
    exact Finset.single_le_sum (f := fun y : ℕ => (Set.Ico (y : ℝ) ((y : ℝ) + 1)).indicator
      (fun _ => F y) x) (fun y _ => Set.indicator_nonneg (fun _ _ => hF y) x) hmem
  have hGI : ∫ x, G x = ∑ y ∈ Finset.Icc ⌊A⌋₊ ⌊B⌋₊, F y := by
    rw [hG, MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const]
      simp
    · intro y _
      refine (MeasureTheory.integrableOn_const ?_).integrable_indicator measurableSet_Ico
      rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  have hint : MeasureTheory.IntegrableOn h (Set.Icc A B) := by
    refine MeasureTheory.Integrable.mono' hGint.integrableOn hmeas ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall (fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x hx)]
    exact hGle x hx
  refine ⟨hint, ?_⟩
  calc ∫ x in Set.Icc A B, h x ≤ ∫ x in Set.Icc A B, G x :=
        MeasureTheory.setIntegral_mono_on hint hGint.integrableOn measurableSet_Icc hGle
    _ ≤ ∫ x, G x :=
        MeasureTheory.setIntegral_le_integral hGint (Filter.Eventually.of_forall hG0)
    _ = _ := hGI
lemma k_far (k : ℝ → ℂ) (Ck : ℝ) (hCk : 0 ≤ Ck) (hk1 : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4)
    (s x q : ℝ) (hs : 0 < s) (hq : 0 < q) :
    ‖k ((q - x) * s)‖ ≤ Ck * (1 + |x| * s) ^ 4 / s ^ 4 * (1 / q ^ 4) := by
  have h1 := hk1 ((q - x) * s)
  have hu : 0 ≤ |(q - x) * s| := abs_nonneg _
  have hv : 0 ≤ |x| * s := by positivity
  have hqs : q * s ≤ |(q - x) * s| + |x| * s := by
    have h2 : q * s = (q - x) * s + x * s := by ring
    have h3 : |x * s| = |x| * s := by rw [abs_mul, abs_of_pos hs]
    calc q * s ≤ |q * s| := le_abs_self _
      _ = |(q - x) * s + x * s| := by rw [h2]
      _ ≤ |(q - x) * s| + |x * s| := abs_add_le _ _
      _ = _ := by rw [h3]
  have hprod : q * s ≤ (1 + |(q - x) * s|) * (1 + |x| * s) := by nlinarith
  have hqs0 : 0 < q * s := by positivity
  refine h1.trans ?_
  rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (q * s) ^ 4 ≤ ((1 + |(q - x) * s|) * (1 + |x| * s)) ^ 4 :=
    pow_le_pow_left₀ hqs0.le hprod 4
  calc Ck * (s ^ 4 * q ^ 4) = Ck * (q * s) ^ 4 := by ring
    _ ≤ Ck * ((1 + |(q - x) * s|) * (1 + |x| * s)) ^ 4 := mul_le_mul_of_nonneg_left h4 hCk
    _ = _ := by ring

lemma w_abs_le (a n : ℕ) :
    |svV a (n + 1) - svM a| ≤ (1 + |svM a|) * ((n : ℝ) + 1) ^ 2 := by
  have h1 := svV_le a (n + 1)
  have h2 := svV_nonneg a (n + 1)
  push_cast at h1
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  calc |svV a (n + 1) - svM a| ≤ |svV a (n + 1)| + |svM a| := abs_sub _ _
    _ ≤ ((n : ℝ) + 1) ^ 2 + |svM a| := by rw [abs_of_nonneg h2]; linarith
    _ ≤ _ := by nlinarith [abs_nonneg (svM a)]

lemma f_summable (a : ℕ) (k : ℝ → ℂ) (Ck : ℝ) (hCk : 0 ≤ Ck)
    (hk1 : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4) (s x : ℝ) (hs : 0 < s) :
    Summable (fun n : ℕ =>
      ‖((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)‖) := by
  have hb : ∀ n : ℕ, ‖((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)‖ ≤
      ((1 + |svM a|) * (Ck * (1 + |x| * s) ^ 4 / s ^ 4)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    have hq : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1 := k_far k Ck hCk hk1 s x _ hs hq
    have h2 := w_abs_le a n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hD : 0 ≤ Ck * (1 + |x| * s) ^ 4 / s ^ 4 := by positivity
    calc |svV a (n + 1) - svM a| * ‖k ((((n + 1 : ℕ) : ℝ) - x) * s)‖
        ≤ ((1 + |svM a|) * ((n : ℝ) + 1) ^ 2) *
          (Ck * (1 + |x| * s) ^ 4 / s ^ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (Summable.mul_left _ ?_)
  exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)

lemma bdry (a : ℕ) (k : ℝ → ℂ) (Ck : ℝ) (hCk : 0 ≤ Ck)
    (hk1 : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4) (s x : ℝ) (hs : 0 < s) :
    Filter.Tendsto (fun M : ℕ => (W a M : ℂ) * k ((((M + 1 : ℕ) : ℝ) - x) * s))
      Filter.atTop (nhds 0) := by
  have hb : ∀ M : ℕ, ‖(W a M : ℂ) * k ((((M + 1 : ℕ) : ℝ) - x) * s)‖ ≤
      ((1 + |svM a|) * (Ck * (1 + |x| * s) ^ 4 / s ^ 4)) * (1 / ((M : ℝ) + 1)) := by
    intro M
    have hq : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have h1 := k_far k Ck hCk hk1 s x _ hs hq
    have h2 := W_abs_le a M
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    have h3 : |W a M| ≤ (1 + |svM a|) * ((M : ℝ) + 1) ^ 3 := by
      refine h2.trans ?_
      have hm := abs_nonneg (svM a)
      have e : (1 + |svM a|) * ((M : ℝ) + 1) ^ 3 - M * ((M : ℝ) ^ 2 + |svM a|) =
          (3 * (M : ℝ) ^ 2 + 3 * M + 1) + |svM a| * ((M : ℝ) ^ 3 + 3 * (M : ℝ) ^ 2 + 2 * M + 1) := by
        ring
      have : 0 ≤ (3 * (M : ℝ) ^ 2 + 3 * M + 1) +
          |svM a| * ((M : ℝ) ^ 3 + 3 * (M : ℝ) ^ 2 + 2 * M + 1) := by positivity
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |W a M| * ‖k ((((M + 1 : ℕ) : ℝ) - x) * s)‖
        ≤ ((1 + |svM a|) * ((M : ℝ) + 1) ^ 3) *
          (Ck * (1 + |x| * s) ^ 4 / s ^ 4 * (1 / ((M + 1 : ℕ) : ℝ) ^ 4)) :=
          mul_le_mul h3 h1 (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; field_simp
  have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    ((1 + |svM a|) * (Ck * (1 + |x| * s) ^ 4 / s ^ 4))
  rw [mul_zero] at hlim
  exact squeeze_zero_norm hb hlim

noncomputable def Fb (a : ℕ) (K P α Ck s Q : ℝ) (y : ℕ) : ℝ :=
  4 * (2 * (8 * Ck) * (∑ j ∈ Finset.Icc 1 ⌊Q / 4⌋₊, (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
        ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2))
    + W a y ^ 2 * (11 * Ck / (Q * s)) ^ 2
    + (y : ℝ) * (64 * Ck * s / (Q * s) ^ 3) *
        ((64 * Ck * s / (Q * s) ^ 3) * ∑ n ∈ Finset.range y, W a n ^ 2)
    + (2 * (1024 * Ck / s) / ((y + ⌊Q / 4⌋₊ + 1 : ℕ) : ℝ)) *
        ((32768 * Ck / s ^ 2) * (K * ((y + ⌊Q / 4⌋₊ + 1 : ℕ) : ℝ) ^ α /
          ((y + ⌊Q / 4⌋₊ + 1 : ℕ) : ℝ) ^ 3 * P ^ 2)))

lemma core_pt (a : ℕ) (K P α : ℝ)
    (hA2 : ∀ X M : ℕ, 1 ≤ X → ∑ n ∈ Finset.Ico X M, W a n ^ 2 / (n : ℝ) ^ 3 ≤
      K * (X : ℝ) ^ α / (X : ℝ) ^ 3 * P ^ 2)
    (k : ℝ → ℂ) (Ck : ℝ) (hCk : 0 < Ck) (hk1 : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4)
    (hk2 : ∀ t t' : ℝ, |t' - t| ≤ 1 → ‖k t' - k t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3)
    (s Q x : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hQ : 16 ≤ Q) (hx1 : Q ≤ x) (hx2 : x ≤ 2 * Q) :
    ‖∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)‖ ^ 2 ≤
      Fb a K P α Ck s Q ⌊x⌋₊ := by
  obtain ⟨y, hy⟩ : ∃ y : ℕ, y = ⌊x⌋₊ := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊Q / 4⌋₊ := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by linarith
  have hyx : (y : ℝ) ≤ x := by rw [hy]; exact Nat.floor_le hx0
  have hxy : x < (y : ℝ) + 1 := by rw [hy]; exact Nat.lt_floor_add_one x
  have hRQ : (R : ℝ) ≤ Q / 4 := by rw [hRdef]; exact Nat.floor_le (by linarith)
  have hQR : Q / 4 < (R : ℝ) + 1 := by rw [hRdef]; exact Nat.lt_floor_add_one _
  have hRy : R ≤ y := by rw [hy]; exact Nat.le_floor (by linarith)
  have hRy' : (R : ℝ) ≤ y := by exact_mod_cast hRy
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℂ, g = fun n : ℕ => k (((n : ℝ) - x) * s) := ⟨_, rfl⟩
  have hgn : ∀ n : ℕ, g n = k (((n : ℝ) - x) * s) := fun n => by rw [hg]
  have hsum := f_summable a k Ck hCk.le hk1 s x hs
  have htend := (hsum.of_norm).hasSum.tendsto_sum_nat
  have habel : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s) =
      (W a M : ℂ) * k ((((M + 1 : ℕ) : ℝ) - x) * s) +
        ∑ n ∈ Finset.range (M + 1), (W a n : ℂ) * (g n - g (n + 1)) := by
    intro M
    have := abel (W a) (W_zero a) g M
    rw [hgn (M + 1)] at this
    rw [← this]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    have hW : W a (n + 1) - W a n = svV a (n + 1) - svM a := by
      unfold W; rw [Finset.sum_Ioc_succ_top (Nat.zero_le n)]; ring
    rw [hW, hgn (n + 1)]
  have htend2 : Filter.Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.range (M + 1), (W a n : ℂ) * (g n - g (n + 1))) Filter.atTop
      (nhds (∑' n : ℕ, ((svV a (n + 1) - svM a : ℝ) : ℂ) *
        k ((((n + 1 : ℕ) : ℝ) - x) * s))) := by
    have h := htend.sub (bdry a k Ck hCk.le hk1 s x hs)
    rw [sub_zero] at h
    refine h.congr (fun M => ?_)
    rw [habel M]; ring
  have hnorm := ((continuous_norm.tendsto _).comp htend2).pow 2
  refine le_of_tendsto hnorm ?_
  filter_upwards [Filter.eventually_ge_atTop (y + R)] with M hM
  simp only [Function.comp_apply]
  have hkd : ∀ n : ℕ, ‖g n - g (n + 1)‖ ≤ Ck * s / (1 + |((n : ℝ) - x) * s|) ^ 3 := by
    intro n
    have e : (((n + 1 : ℕ) : ℝ) - x) * s - ((n : ℝ) - x) * s = s := by push_cast; ring
    have h := hk2 (((n : ℝ) - x) * s) ((((n + 1 : ℕ) : ℝ) - x) * s) (by
      rw [e, abs_of_pos hs]; exact hs1)
    rw [e, abs_of_pos hs] at h
    rw [norm_sub_rev, hgn, hgn]
    exact h
  have hcmp : ∀ (n : ℕ) (b : ℝ), 0 < b → b ≤ (1 + |((n : ℝ) - x) * s|) ^ 3 →
      ‖g n - g (n + 1)‖ ≤ Ck * s / b :=
    fun n b hb hle => (hkd n).trans (div_le_div_of_nonneg_left (by positivity) hb hle)
  have habs : ∀ n : ℕ, |((n : ℝ) - x) * s| = |(n : ℝ) - x| * s := fun n => by
    rw [abs_mul, abs_of_pos hs]
  have hnp : ∀ j ∈ Finset.Icc 1 R, ‖g (y + j) - g (y + j + 1)‖ ≤
      8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hd : (j : ℝ) - 1 ≤ |((y + j : ℕ) : ℝ) - x| := by
      push_cast; exact le_trans (by linarith) (le_abs_self _)
    have hlow : (1 + (j : ℝ) * s) / 2 ≤ 1 + |((y + j : ℕ) : ℝ) - x| * s := by
      nlinarith [mul_le_mul_of_nonneg_right hd hs.le, mul_le_mul_of_nonneg_right hj1 hs.le]
    have := hcmp (y + j) (((1 + (j : ℝ) * s) / 2) ^ 3) (by positivity)
      (by rw [habs]; exact pow_le_pow_left₀ (by positivity) hlow 3)
    calc _ ≤ _ := this
      _ = _ := by field_simp; ring
  have hnm : ∀ j ∈ Finset.Icc 1 R, ‖g (y - j) - g (y - j + 1)‖ ≤
      8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 := by
    intro j hj
    have hjR : j ≤ R := (Finset.mem_Icc.mp hj).2
    have hd : (j : ℝ) ≤ |((y - j : ℕ) : ℝ) - x| := by
      rw [Nat.cast_sub (hjR.trans hRy), abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self _)
    have hlow : 1 + (j : ℝ) * s ≤ 1 + |((y - j : ℕ) : ℝ) - x| * s := by
      nlinarith [mul_le_mul_of_nonneg_right hd hs.le]
    have := hcmp (y - j) ((1 + (j : ℝ) * s) ^ 3) (by positivity)
      (by rw [habs]; exact pow_le_pow_left₀ (by positivity) hlow 3)
    refine this.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    nlinarith [mul_pos hCk hs]
  have hlo : ∀ n : ℕ, n < y - R → ‖g n - g (n + 1)‖ ≤ 64 * Ck * s / (Q * s) ^ 3 := by
    intro n hn
    have hn' : (n : ℝ) + 1 + R ≤ y := by exact_mod_cast (by omega : n + 1 + R ≤ y)
    have hd : Q / 4 ≤ |(n : ℝ) - x| := by
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    have hlow : Q * s / 4 ≤ 1 + |(n : ℝ) - x| * s := by
      nlinarith [mul_le_mul_of_nonneg_right hd hs.le]
    have := hcmp n ((Q * s / 4) ^ 3) (by positivity)
      (by rw [habs]; exact pow_le_pow_left₀ (by positivity) hlow 3)
    calc _ ≤ _ := this
      _ = _ := by field_simp; ring
  have hhid : ∀ n : ℕ, y + R + 1 ≤ n → (n : ℝ) * s / 32 ≤ 1 + |(n : ℝ) - x| * s := by
    intro n hn
    have hn' : (y : ℝ) + R + 1 ≤ n := by exact_mod_cast hn
    have hd : (n : ℝ) / 32 ≤ |(n : ℝ) - x| := by
      refine le_trans ?_ (le_abs_self _)
      rcases le_or_gt (n : ℝ) (4 * Q) with h | h
      · linarith
      · linarith
    nlinarith [mul_le_mul_of_nonneg_right hd hs.le]
  have hhi : ∀ n : ℕ, y + R + 1 ≤ n → ‖g n - g (n + 1)‖ ≤ (32768 * Ck / s ^ 2) / (n : ℝ) ^ 3 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have := hcmp n (((n : ℝ) * s / 32) ^ 3) (by positivity)
      (by rw [habs]; exact pow_le_pow_left₀ (by positivity) (hhid n hn) 3)
    calc _ ≤ _ := this
      _ = _ := by field_simp; ring
  have hhi2 : ∀ n : ℕ, y + R + 1 ≤ n → ‖g n - g (n + 1)‖ ≤ (1024 * Ck / s) / (n : ℝ) ^ 2 := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h1 : (1 : ℝ) ≤ 1 + |(n : ℝ) - x| * s := by
      have : 0 ≤ |(n : ℝ) - x| * s := by positivity
      linarith
    have := hcmp n (((n : ℝ) * s / 32) ^ 2) (by positivity)
      (by rw [habs]; exact (pow_le_pow_left₀ (by positivity) (hhid n hn) 2).trans
            (pow_le_pow_right₀ h1 (by norm_num)))
    calc _ ≤ _ := this
      _ = _ := by field_simp; ring
  have hR3 : 3 * Q / 16 ≤ (R : ℝ) := by linarith
  have hgb : ∀ n : ℕ, (R : ℝ) ≤ |(n : ℝ) - x| → ‖g n‖ ≤ (16 / 3) * (Ck / (Q * s)) := by
    intro n hn
    rw [hgn]
    refine (hk1 _).trans ?_
    have h1 : 3 * Q * s / 16 ≤ 1 + |((n : ℝ) - x) * s| := by
      rw [habs]; nlinarith [mul_le_mul_of_nonneg_right hn hs.le, mul_le_mul_of_nonneg_right hR3 hs.le]
    have h2 : (1 : ℝ) ≤ 1 + |((n : ℝ) - x) * s| := by
      have := abs_nonneg (((n : ℝ) - x) * s); linarith
    have h3 : 1 + |((n : ℝ) - x) * s| ≤ (1 + |((n : ℝ) - x) * s|) ^ 4 :=
      le_self_pow₀ h2 (by norm_num)
    calc Ck / (1 + |((n : ℝ) - x) * s|) ^ 4 ≤ Ck / (3 * Q * s / 16) :=
          div_le_div_of_nonneg_left hCk.le (by positivity) (h1.trans h3)
      _ = _ := by field_simp
  have hmid : ‖g (y - R) - g (y + R + 1)‖ ≤ 11 * Ck / (Q * s) := by
    have h1 := hgb (y - R) (by
      rw [Nat.cast_sub hRy, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _))
    have h2 := hgb (y + R + 1) (by
      push_cast; exact le_trans (by linarith) (le_abs_self _))
    have h3 : 0 ≤ Ck / (Q * s) := by positivity
    calc ‖g (y - R) - g (y + R + 1)‖ ≤ ‖g (y - R)‖ + ‖g (y + R + 1)‖ := norm_sub_le _ _
      _ ≤ (16 / 3) * (Ck / (Q * s)) + (16 / 3) * (Ck / (Q * s)) := add_le_add h1 h2
      _ ≤ 11 * (Ck / (Q * s)) := by linarith
      _ = _ := by ring
  have hp := pointwise (W a) g y R (M + 1) hRy (by omega)
    (fun j : ℕ => 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) (fun j => by positivity) hnp hnm
    (64 * Ck * s / (Q * s) ^ 3) (by positivity) hlo (32768 * Ck / s ^ 2) (1024 * Ck / s)
    (by positivity) (by positivity) hhi hhi2 (11 * Ck / (Q * s)) hmid
  refine hp.trans ?_
  rw [← hy]
  unfold Fb
  rw [← hRdef]
  have hρsum : ∑ j ∈ Finset.Icc 1 R, 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 ≤ 8 * Ck := by
    calc ∑ j ∈ Finset.Icc 1 R, 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3
        ≤ ∑ j ∈ Finset.Icc 1 R, 8 * Ck * (s / (1 + (j : ℝ) * s) ^ 2) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have hB : (1 : ℝ) ≤ 1 + (j : ℝ) * s := by
            have : 0 ≤ (j : ℝ) * s := by positivity
            linarith
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ hB (by norm_num))
      _ = 8 * Ck * ∑ j ∈ Finset.Icc 1 R, s / (1 + (j : ℝ) * s) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 8 * Ck * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := tele_sq s hs R
          have h2 : (0 : ℝ) ≤ 1 / (1 + (R : ℝ) * s) := by positivity
          linarith
      _ = _ := mul_one _
  have hT : 0 ≤ ∑ j ∈ Finset.Icc 1 R, 8 * Ck * s / (1 + (j : ℝ) * s) ^ 3 *
      ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have t1 := mul_le_mul_of_nonneg_right hρsum hT
  have t4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hA2 (y + R + 1) (M + 1) (by omega))
      (by positivity : (0 : ℝ) ≤ 32768 * Ck / s ^ 2))
    (by positivity : (0 : ℝ) ≤ 2 * (1024 * Ck / s) / ((y + R + 1 : ℕ) : ℝ))
  linarith

lemma rpow_key (Q s δ : ℝ) (hQ : 0 < Q) (hs : 0 < s) (hL : 1 ≤ Q * s) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) :
    Q ^ ((3 / 2 : ℝ) + δ) ≤ (Q * s) ^ 2 * (Q * (1 / s) ^ ((1 / 2 : ℝ) + δ)) := by
  have e1 : Q ^ ((3 / 2 : ℝ) + δ) = Q * Q ^ ((1 / 2 : ℝ) + δ) := by
    rw [show (3 / 2 : ℝ) + δ = 1 + (1 / 2 + δ) by ring, Real.rpow_add hQ 1 (1 / 2 + δ),
      Real.rpow_one]
  have e2 : Q ^ ((1 / 2 : ℝ) + δ) = (Q * s) ^ ((1 / 2 : ℝ) + δ) * (1 / s) ^ ((1 / 2 : ℝ) + δ) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  have e3 : (Q * s) ^ ((1 / 2 : ℝ) + δ) ≤ (Q * s) ^ 2 := by
    calc (Q * s) ^ ((1 / 2 : ℝ) + δ) ≤ (Q * s) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hL (by linarith)
      _ = _ := Real.rpow_two _
  rw [e1, e2]
  have h : 0 ≤ Q * (1 / s) ^ ((1 / 2 : ℝ) + δ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right e3 h]

lemma sumF (a : ℕ) (K P δ Ck s Q δ₀ : ℝ) (hK : 0 < K) (hP : 1 ≤ P) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hCk : 0 < Ck) (hs : 0 < s) (hQ : 16 ≤ Q)
    (hL : 1 ≤ Q * s) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ < 1)
    (hA1 : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.range N, W a n ^ 2 ≤
      K * (N : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2)
    (hA3 : ∀ Y j : ℕ, 2 ≤ Y → 1 ≤ j → j ≤ Y →
      ∑ y ∈ Finset.Ico Y (16 * Y), (W a (y + j) - W a y) ^ 2 ≤
        K * (Y : ℝ) * (j : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2) :
    ∑ y ∈ Finset.Icc ⌊Q⌋₊ ⌊(1 + δ₀) * Q⌋₊, Fb a K P ((3 / 2 : ℝ) + δ) Ck s Q y ≤
      5000000000 * Ck ^ 2 * K * P ^ 2 * Q * (1 / s) ^ ((1 / 2 : ℝ) + δ) := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ, R = ⌊Q / 4⌋₊ := ⟨_, rfl⟩
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℕ, y₀ = ⌊Q⌋₊ := ⟨_, rfl⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y₁ : ℕ, y₁ = ⌊(1 + δ₀) * Q⌋₊ := ⟨_, rfl⟩
  have hQ0 : 0 < Q := by linarith
  have hRQ : (R : ℝ) ≤ Q / 4 := by rw [hRdef]; exact Nat.floor_le (by linarith)
  have hQR : Q / 4 < (R : ℝ) + 1 := by rw [hRdef]; exact Nat.lt_floor_add_one _
  have hy₀1 : (y₀ : ℝ) ≤ Q := by rw [hy₀]; exact Nat.floor_le hQ0.le
  have hy₀2 : Q < (y₀ : ℝ) + 1 := by rw [hy₀]; exact Nat.lt_floor_add_one _
  have hy₁1 : (y₁ : ℝ) ≤ 2 * Q := by
    rw [hy₁]; exact (Nat.floor_le (by positivity)).trans (by nlinarith)
  have h4R : 4 * R ≤ y₀ := by
    rw [hy₀]; apply Nat.le_floor; push_cast; linarith
  have hR4 : 4 ≤ R := by
    rw [hRdef]; apply Nat.le_floor; push_cast; linarith
  have hR4' : (4 : ℝ) ≤ R := by exact_mod_cast hR4
  have h16 : y₁ < 16 * R := by
    have : (y₁ : ℝ) < ((16 * R : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hy01 : y₀ ≤ y₁ := by
    rw [hy₀, hy₁]; exact Nat.floor_le_floor (by nlinarith)
  rw [← hy₀, ← hy₁]
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = Q ^ ((3 / 2 : ℝ) + δ) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, V = Q * (1 / s) ^ ((1 / 2 : ℝ) + δ) := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Q * s := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLdef]; exact hL
  have hL0 : 0 < L := by linarith
  have hZV : Z ≤ L ^ 2 * V := by rw [hZ, hV, hLdef]; exact rpow_key Q s δ hQ0 hs hL hδ hδ2
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hZm : ∀ m : ℕ, 2 ≤ m → Z / L ^ m ≤ V := by
    intro m hm
    rw [div_le_iff₀ (by positivity)]
    have : L ^ 2 ≤ L ^ m := pow_le_pow_right₀ hL1 hm
    nlinarith [mul_le_mul_of_nonneg_right this hV0]
  have hpow : ∀ n : ℕ, (n : ℝ) ≤ 3 * Q → (n : ℝ) ^ ((3 / 2 : ℝ) + δ) ≤ 9 * Z := by
    intro n hn
    have h3 : (3 : ℝ) ^ ((3 / 2 : ℝ) + δ) ≤ 9 := by
      calc (3 : ℝ) ^ ((3 / 2 : ℝ) + δ) ≤ (3 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 9 := by rw [Real.rpow_two]; norm_num
    calc (n : ℝ) ^ ((3 / 2 : ℝ) + δ) ≤ (3 * Q) ^ ((3 / 2 : ℝ) + δ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg n) hn (by positivity)
      _ = (3 : ℝ) ^ ((3 / 2 : ℝ) + δ) * Q ^ ((3 / 2 : ℝ) + δ) :=
          Real.mul_rpow (by norm_num) hQ0.le
      _ ≤ 9 * Z := by rw [hZ]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hKP : 0 ≤ K * P ^ 2 := by positivity
  have hG : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 3 * Q →
      ∑ m ∈ Finset.range n, W a m ^ 2 ≤ 9 * K * Z * P ^ 2 := by
    intro n hn1 hn
    calc _ ≤ K * (n : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2 := hA1 n hn1
      _ = (K * P ^ 2) * (n : ℝ) ^ ((3 / 2 : ℝ) + δ) := by ring
      _ ≤ (K * P ^ 2) * (9 * Z) := mul_le_mul_of_nonneg_left (hpow n hn) hKP
      _ = _ := by ring
  have hcard : ((Finset.Icc y₀ y₁).card : ℝ) ≤ 2 * Q := by
    rw [Nat.card_Icc, Nat.cast_sub (by omega)]
    push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = Ck ^ 2 * K * P ^ 2 := ⟨_, rfl⟩
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hsplit : ∑ y ∈ Finset.Icc y₀ y₁, Fb a K P ((3 / 2 : ℝ) + δ) Ck s Q y =
      4 * (2 * (8 * Ck) * (∑ y ∈ Finset.Icc y₀ y₁, ∑ j ∈ Finset.Icc 1 R,
          (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
          ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2))
        + ∑ y ∈ Finset.Icc y₀ y₁, W a y ^ 2 * (11 * Ck / (Q * s)) ^ 2
        + ∑ y ∈ Finset.Icc y₀ y₁, (y : ℝ) * (64 * Ck * s / (Q * s) ^ 3) *
            ((64 * Ck * s / (Q * s) ^ 3) * ∑ n ∈ Finset.range y, W a n ^ 2)
        + ∑ y ∈ Finset.Icc y₀ y₁, (2 * (1024 * Ck / s) / ((y + R + 1 : ℕ) : ℝ)) *
            ((32768 * Ck / s ^ 2) * (K * ((y + R + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + δ) /
              ((y + R + 1 : ℕ) : ℝ) ^ 3 * P ^ 2))) := by
    simp only [Fb]
    rw [← hRdef, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have B1 : ∑ y ∈ Finset.Icc y₀ y₁, ∑ j ∈ Finset.Icc 1 R,
      (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
      ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2) ≤ 4 * Ck * K * P ^ 2 * V := by
    have h := term1 (W a) (K * P ^ 2) ((1 / 2 : ℝ) + δ) s Ck (by linarith) (by linarith) hs hCk.le
      hKP R y₀ y₁ h4R h16 (fun j hj1 hjR => by
        have := hA3 R j (by omega) hj1 hjR
        calc _ ≤ _ := this
          _ = _ := by ring)
    refine h.trans ?_
    have h2 : 0 ≤ 16 * Ck * (K * P ^ 2) * (1 / s) ^ ((1 / 2 : ℝ) + δ) := by positivity
    calc 16 * Ck * (K * P ^ 2) * (R : ℝ) * (1 / s) ^ ((1 / 2 : ℝ) + δ)
        = (16 * Ck * (K * P ^ 2) * (1 / s) ^ ((1 / 2 : ℝ) + δ)) * (R : ℝ) := by ring
      _ ≤ (16 * Ck * (K * P ^ 2) * (1 / s) ^ ((1 / 2 : ℝ) + δ)) * (Q / 4) :=
          mul_le_mul_of_nonneg_left hRQ h2
      _ = _ := by rw [hV]; ring
  have B2 : ∑ y ∈ Finset.Icc y₀ y₁, W a y ^ 2 * (11 * Ck / (Q * s)) ^ 2 ≤ 1089 * U * V := by
    rw [← Finset.sum_mul]
    have h1 : ∑ y ∈ Finset.Icc y₀ y₁, W a y ^ 2 ≤ 9 * K * Z * P ^ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans
        (hG (y₁ + 1) (by omega) (by push_cast; linarith))
      intro y hy
      rw [Finset.mem_Icc] at hy
      rw [Finset.mem_range]; omega
    have h2 : (11 * Ck / (Q * s)) ^ 2 = 121 * Ck ^ 2 / L ^ 2 := by
      rw [hLdef]; rw [div_pow]; ring
    rw [h2]
    have h3 := hZm 2 le_rfl
    calc (∑ y ∈ Finset.Icc y₀ y₁, W a y ^ 2) * (121 * Ck ^ 2 / L ^ 2)
        ≤ (9 * K * Z * P ^ 2) * (121 * Ck ^ 2 / L ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1089 * U * (Z / L ^ 2) := by rw [hU]; ring
      _ ≤ 1089 * U * V := mul_le_mul_of_nonneg_left h3 (by positivity)
  have B3 : ∑ y ∈ Finset.Icc y₀ y₁, (y : ℝ) * (64 * Ck * s / (Q * s) ^ 3) *
      ((64 * Ck * s / (Q * s) ^ 3) * ∑ n ∈ Finset.range y, W a n ^ 2) ≤ 147456 * U * V := by
    have hη0 : 0 ≤ 64 * Ck * s / (Q * s) ^ 3 := by positivity
    have hterm : ∀ y ∈ Finset.Icc y₀ y₁, (y : ℝ) * (64 * Ck * s / (Q * s) ^ 3) *
        ((64 * Ck * s / (Q * s) ^ 3) * ∑ n ∈ Finset.range y, W a n ^ 2) ≤
        (2 * Q) * (64 * Ck * s / (Q * s) ^ 3) *
          ((64 * Ck * s / (Q * s) ^ 3) * (9 * K * Z * P ^ 2)) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hyr : (y : ℝ) ≤ 2 * Q := le_trans (by exact_mod_cast hy.2) hy₁1
      have h1 := hG y (by omega) (by linarith)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hyr hη0)
        (mul_le_mul_of_nonneg_left h1 hη0)
        (mul_nonneg hη0 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))) (by positivity)
    have hc0 : 0 ≤ (2 * Q) * (64 * Ck * s / (Q * s) ^ 3) *
          ((64 * Ck * s / (Q * s) ^ 3) * (9 * K * Z * P ^ 2)) := by positivity
    have h3 := hZm 4 (by norm_num)
    calc _ ≤ (Finset.Icc y₀ y₁).card • ((2 * Q) * (64 * Ck * s / (Q * s) ^ 3) *
          ((64 * Ck * s / (Q * s) ^ 3) * (9 * K * Z * P ^ 2))) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((Finset.Icc y₀ y₁).card : ℝ) * ((2 * Q) * (64 * Ck * s / (Q * s) ^ 3) *
          ((64 * Ck * s / (Q * s) ^ 3) * (9 * K * Z * P ^ 2))) := nsmul_eq_mul _ _
      _ ≤ (2 * Q) * ((2 * Q) * (64 * Ck * s / (Q * s) ^ 3) *
          ((64 * Ck * s / (Q * s) ^ 3) * (9 * K * Z * P ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard hc0
      _ = 147456 * U * (Z / L ^ 4) := by rw [hU, hLdef]; field_simp; ring
      _ ≤ 147456 * U * V := mul_le_mul_of_nonneg_left h3 (by positivity)
  have B4 : ∑ y ∈ Finset.Icc y₀ y₁, (2 * (1024 * Ck / s) / ((y + R + 1 : ℕ) : ℝ)) *
      ((32768 * Ck / s ^ 2) * (K * ((y + R + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + δ) /
        ((y + R + 1 : ℕ) : ℝ) ^ 3 * P ^ 2)) ≤ 1207959552 * U * V := by
    have hterm : ∀ y ∈ Finset.Icc y₀ y₁, (2 * (1024 * Ck / s) / ((y + R + 1 : ℕ) : ℝ)) *
        ((32768 * Ck / s ^ 2) * (K * ((y + R + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + δ) /
          ((y + R + 1 : ℕ) : ℝ) ^ 3 * P ^ 2)) ≤
        (2 * (1024 * Ck / s) / Q) * ((32768 * Ck / s ^ 2) * (K * (9 * Z) / Q ^ 3 * P ^ 2)) := by
      intro y hy
      rw [Finset.mem_Icc] at hy
      have hy0r : (y₀ : ℝ) ≤ y := by exact_mod_cast hy.1
      have hy1r : (y : ℝ) ≤ y₁ := by exact_mod_cast hy.2
      have hX1 : Q ≤ ((y + R + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hX2 : ((y + R + 1 : ℕ) : ℝ) ≤ 3 * Q := by push_cast; linarith
      have hXpos : (0 : ℝ) < ((y + R + 1 : ℕ) : ℝ) := by linarith
      have h1 := hpow (y + R + 1) hX2
      have h2 : K * ((y + R + 1 : ℕ) : ℝ) ^ ((3 / 2 : ℝ) + δ) / ((y + R + 1 : ℕ) : ℝ) ^ 3 ≤
          K * (9 * Z) / Q ^ 3 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hK.le) (by positivity)
          (pow_le_pow_left₀ hQ0.le hX1 3)
      exact mul_le_mul
        (div_le_div_of_nonneg_left (by positivity) hQ0 hX1)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (sq_nonneg P)) (by positivity))
        (by positivity) (by positivity)
    have hc0 : 0 ≤ (2 * (1024 * Ck / s) / Q) *
        ((32768 * Ck / s ^ 2) * (K * (9 * Z) / Q ^ 3 * P ^ 2)) := by positivity
    have h3 := hZm 3 (by norm_num)
    calc _ ≤ (Finset.Icc y₀ y₁).card • ((2 * (1024 * Ck / s) / Q) *
          ((32768 * Ck / s ^ 2) * (K * (9 * Z) / Q ^ 3 * P ^ 2))) :=
          Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((Finset.Icc y₀ y₁).card : ℝ) * ((2 * (1024 * Ck / s) / Q) *
          ((32768 * Ck / s ^ 2) * (K * (9 * Z) / Q ^ 3 * P ^ 2))) := nsmul_eq_mul _ _
      _ ≤ (2 * Q) * ((2 * (1024 * Ck / s) / Q) *
          ((32768 * Ck / s ^ 2) * (K * (9 * Z) / Q ^ 3 * P ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard hc0
      _ = 1207959552 * U * (Z / L ^ 3) := by rw [hU, hLdef]; field_simp; ring
      _ ≤ 1207959552 * U * V := mul_le_mul_of_nonneg_left h3 (by positivity)
  rw [hsplit]
  have hUV : 0 ≤ U * V := mul_nonneg hU0 hV0
  have e : 5000000000 * Ck ^ 2 * K * P ^ 2 * Q * (1 / s) ^ ((1 / 2 : ℝ) + δ) =
      5000000000 * (U * V) := by rw [hU, hV]; ring
  have B1' : 2 * (8 * Ck) * (∑ y ∈ Finset.Icc y₀ y₁, ∑ j ∈ Finset.Icc 1 R,
      (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
      ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2)) ≤ 64 * (U * V) := by
    calc _ ≤ 2 * (8 * Ck) * (4 * Ck * K * P ^ 2 * V) :=
          mul_le_mul_of_nonneg_left B1 (by positivity)
      _ = _ := by rw [hU]; ring
  rw [e]
  linarith

lemma Fb_nonneg (a : ℕ) (K P α Ck s Q : ℝ) (hK : 0 ≤ K) (hCk : 0 ≤ Ck) (hs : 0 < s)
    (hQ : 0 < Q) (y : ℕ) : 0 ≤ Fb a K P α Ck s Q y := by
  unfold Fb
  have h1 : 0 ≤ ∑ j ∈ Finset.Icc 1 ⌊Q / 4⌋₊, (8 * Ck * s / (1 + (j : ℝ) * s) ^ 3) *
        ((W a (y + j) - W a y) ^ 2 + (W a (y - j) - W a y) ^ 2) :=
    Finset.sum_nonneg (fun j _ => by positivity)
  have h2 : 0 ≤ ∑ n ∈ Finset.range y, W a n ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  positivity

lemma core (a : ℕ) (K P δ Ck : ℝ) (hK : 0 < K) (hP : 1 ≤ P) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hCk : 0 < Ck)
    (hA1 : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.range N, W a n ^ 2 ≤
      K * (N : ℝ) ^ ((3 / 2 : ℝ) + δ) * P ^ 2)
    (hA2 : ∀ X M : ℕ, 1 ≤ X → ∑ n ∈ Finset.Ico X M, W a n ^ 2 / (n : ℝ) ^ 3 ≤
      K * (X : ℝ) ^ ((3 / 2 : ℝ) + δ) / (X : ℝ) ^ 3 * P ^ 2)
    (hA3 : ∀ Y j : ℕ, 2 ≤ Y → 1 ≤ j → j ≤ Y →
      ∑ y ∈ Finset.Ico Y (16 * Y), (W a (y + j) - W a y) ^ 2 ≤
        K * (Y : ℝ) * (j : ℝ) ^ ((1 / 2 : ℝ) + δ) * P ^ 2)
    (k : ℝ → ℂ) (hkc : Continuous k) (hk1 : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4)
    (hk2 : ∀ t t' : ℝ, |t' - t| ≤ 1 → ‖k t' - k t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3)
    (s Q δ₀ : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hQ : 16 ≤ Q) (hL : 1 ≤ Q * s) (hδ₀ : 0 < δ₀)
    (hδ₁ : δ₀ < 1) (f : ℝ → ℕ → ℂ)
    (hf : ∀ (x : ℝ) (n : ℕ), f x n =
      ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)) :
    (∀ x : ℝ, Summable (fun n : ℕ => ‖f x n‖)) ∧
    MeasureTheory.IntegrableOn (fun x : ℝ => ‖∑' n : ℕ, f x n‖ ^ 2) (Set.Icc Q ((1 + δ₀) * Q)) ∧
    ∫ x in Set.Icc Q ((1 + δ₀) * Q), ‖∑' n : ℕ, f x n‖ ^ 2 ≤
      5000000000 * Ck ^ 2 * K * P ^ 2 * Q * (1 / s) ^ ((1 / 2 : ℝ) + δ) := by
  have hfe : f = fun (x : ℝ) (n : ℕ) =>
      ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s) :=
    funext fun x => funext fun n => hf x n
  subst hfe
  have hQ0 : 0 < Q := by linarith
  have hsum : ∀ x : ℝ, Summable (fun n : ℕ =>
      ‖((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)‖) :=
    fun x => f_summable a k Ck hCk.le hk1 s x hs
  have hmeasT : Measurable (fun x : ℝ => ∑' n : ℕ,
      ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun (M : ℕ) (x : ℝ) => ∑ n ∈ Finset.range M,
        ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s))
      (fun M => ?_) ?_
    · exact (continuous_finsetSum _ (fun n _ => continuous_const.mul
        (hkc.comp ((continuous_const.sub continuous_id).mul continuous_const)))).measurable
    · rw [tendsto_pi_nhds]
      intro x
      exact ((hsum x).of_norm).hasSum.tendsto_sum_nat
  have hmeasH : Measurable (fun x : ℝ => ‖∑' n : ℕ,
      ((svV a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s)‖ ^ 2) :=
    (hmeasT.norm).pow_const 2
  have hI := int_le_sum (Fb a K P ((3 / 2 : ℝ) + δ) Ck s Q)
    (Fb_nonneg a K P _ Ck s Q hK.le hCk.le hs hQ0) _ Q ((1 + δ₀) * Q) hQ0.le
    hmeasH.aestronglyMeasurable (fun x _ => sq_nonneg _)
    (fun x hx => core_pt a K P _ hA2 k Ck hCk hk1 hk2 s Q x hs hs1 hQ hx.1
      (hx.2.trans (by nlinarith)))
  exact ⟨hsum, hI.1, hI.2.trans
    (sumF a K P δ Ck s Q δ₀ hK hP hδ hδ2 hCk hs hQ hL hδ₀ hδ₁ hA1 hA3)⟩

end F05bV2

open F05bV2 in
theorem Conjectures.TriangleLogSaving.F05bV2 : (RiemannHypothesis →
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
let v : ℕ → ℕ → ℝ := fun a q =>
 if 0 < q ∧ Squarefree q ∧ Nat.Coprime q a then ((q:ℝ)/(Nat.totient q:ℝ))^2 else 0
∃ m : ℕ → ℝ, (∀ a : ℕ, 1 ≤ a →
 Filter.Tendsto (fun n : ℕ => (∑ q ∈ Finset.Icc 1 n, v a q)/(n:ℝ)) Filter.atTop (nhds (m a))) ∧
∀ Φ : ℝ → ℝ, (∀ n : ℕ, ContDiff ℝ n Φ) →
 (∀ u : ℝ, u ∉ Set.Icc (1:ℝ) 2 → Φ u = 0) → (∃ u, Φ u ≠ 0) →
 let k : ℝ → ℂ := fun t => ∫ u : ℝ, (Φ u:ℂ)*e (-2*Real.pi*u*t)
 ∀ ε δ ξ : ℝ, 0 < ε → ε < 1/2 → 0 < δ → δ < 1 → 0 < ξ →
 ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (N a : ℕ) (θ : ℝ),
 N₀ ≤ N → 1 ≤ a → 0 < θ → (N:ℝ)^ε ≤ Real.pi*(N:ℝ)*θ →
 let z := θ*Real.sqrt N
 z ≤ 1 →
 let Q := (a:ℝ)/θ
 let s := z^2/(a:ℝ)
 let J := Set.Icc Q ((1+δ)*Q)
 let f : ℝ → ℕ → ℂ := fun x n =>
   ((v a (n+1)-m a:ℝ):ℂ)*k ((((n+1:ℕ):ℝ)-x)*s)
 let H : ℝ → ℝ := fun x => ‖∑' n : ℕ, f x n‖^2
 (∀ x ∈ J, Summable (fun n => ‖f x n‖)) ∧ MeasureTheory.IntegrableOn H J ∧
 (∫ x in J, H x)/(δ*Q) ≤ C*s^(-(1/2:ℝ)-ξ)) := by
  intro hRH e v
  have hv : ∀ a q : ℕ, v a q = svV a q := by
    intro a q
    simp only [v, svV]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · simp only [hq, true_and]
  refine ⟨svM, ?_, ?_⟩
  · intro a ha
    refine (mean_tendsto hRH a ha).congr (fun n => ?_)
    simp only [hv]
  · intro Φ hΦ hsupp _ k ε δ₀ ξ hε _ hδ₀ hδ₁ hξ
    obtain ⟨Ck, hCk, hkc, hk1, hk2⟩ := kernel_bounds Φ hΦ hsupp
    have hkc' : Continuous k := hkc
    have hk1' : ∀ t : ℝ, ‖k t‖ ≤ Ck / (1 + |t|) ^ 4 := hk1
    have hk2' : ∀ t t' : ℝ, |t' - t| ≤ 1 → ‖k t' - k t‖ ≤ Ck * |t' - t| / (1 + |t|) ^ 3 := hk2
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = min (ξ / 2) (1 / 2) := ⟨_, rfl⟩
    have hδ : 0 < δ := by rw [hδdef]; exact lt_min (by positivity) (by norm_num)
    have hδ2 : δ ≤ 1 / 2 := by rw [hδdef]; exact min_le_right _ _
    have hδξ : δ ≤ ξ / 2 := by rw [hδdef]; exact min_le_left _ _
    obtain ⟨K, hK, HK⟩ := arith hRH hδ hδ2
    obtain ⟨cP, hcP, HP⟩ := P_bound (δ := ξ / 4) (by positivity)
    refine ⟨5000000000 * Ck ^ 2 * K * cP ^ 2 / δ₀, by positivity,
      ⌈(51 : ℝ) ^ (1 / ε)⌉₊ + 2, by omega, ?_⟩
    intro N a θ hN ha hθ hNθ z hz Q s J f H
    have hNr : (51 : ℝ) ^ (1 / ε) ≤ (N : ℝ) := by
      have h1 : (51 : ℝ) ^ (1 / ε) ≤ (⌈(51 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ((⌈(51 : ℝ) ^ (1 / ε)⌉₊ + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast at h2
      linarith
    have hN51 : (51 : ℝ) ≤ (N : ℝ) ^ ε := by
      have h1 : ((51 : ℝ) ^ (1 / ε)) ^ ε = 51 := by
        rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      rw [← h1]
      exact Real.rpow_le_rpow (by positivity) hNr hε.le
    have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hNr
    have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    have hsq : Real.sqrt N ^ 2 = N := Real.sq_sqrt hNpos.le
    have hz0 : 0 < z := mul_pos hθ hsqrt
    have hz2 : z ^ 2 ≤ 1 := pow_le_one₀ hz0.le hz
    have hs0 : 0 < s := div_pos (pow_pos hz0 2) hapos
    have hs1 : s ≤ 1 := by
      rw [show s = z ^ 2 / (a : ℝ) from rfl, div_le_one hapos]
      linarith
    have hQ0 : 0 < Q := div_pos hapos hθ
    have hQs : Q * s = θ * N := by
      rw [show Q = (a : ℝ) / θ from rfl, show s = z ^ 2 / (a : ℝ) from rfl,
        show z = θ * Real.sqrt N from rfl, mul_pow, hsq]
      field_simp
    have hL16 : 16 ≤ Q * s := by
      rw [hQs]
      have hpi := Real.pi_lt_d2
      have hθN : 0 < θ * N := mul_pos hθ hNpos
      nlinarith [Real.pi_pos]
    have hQ16 : 16 ≤ Q := by nlinarith
    have has : (a : ℝ) ≤ 1 / s := by
      rw [show s = z ^ 2 / (a : ℝ) from rfl, one_div_div, le_div_iff₀ (pow_pos hz0 2)]
      nlinarith
    obtain ⟨hA1, hA2, hA3⟩ := HK a ha
    have hP1 : 1 ≤ svP (1 / 4) a := svP_ge_one (by norm_num) a
    have hcore := core a K (svP (1 / 4) a) δ Ck hK hP1 hδ hδ2 hCk hA1 hA2 hA3 k hkc' hk1' hk2'
      s Q δ₀ hs0 hs1 hQ16 (by linarith) hδ₀ hδ₁ f (fun x n => by
        show ((v a (n + 1) - svM a : ℝ) : ℂ) * k ((((n + 1 : ℕ) : ℝ) - x) * s) = _
        rw [hv])
    refine ⟨fun x _ => hcore.1 x, hcore.2.1, ?_⟩
    have hint : ∫ x in J, H x ≤ 5000000000 * Ck ^ 2 * K * svP (1 / 4) a ^ 2 * Q *
        (1 / s) ^ ((1 / 2 : ℝ) + δ) := hcore.2.2
    have hH1 : 1 ≤ 1 / s := by rw [le_div_iff₀ hs0]; linarith
    have hPa : svP (1 / 4) a ^ 2 ≤ cP ^ 2 * (1 / s) ^ (ξ / 2) := by
      have h1 := HP a ha
      have h2 : (a : ℝ) ^ (ξ / 4) ≤ (1 / s) ^ (ξ / 4) :=
        Real.rpow_le_rpow hapos.le has (by positivity)
      have h3 : svP (1 / 4) a ≤ cP * (1 / s) ^ (ξ / 4) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 hcP.le)
      have h4 : ((1 / s) ^ (ξ / 4)) ^ 2 = (1 / s) ^ (ξ / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; push_cast; ring
      calc svP (1 / 4) a ^ 2 ≤ (cP * (1 / s) ^ (ξ / 4)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) h3 2
        _ = _ := by rw [mul_pow, h4]
    have hpw : (1 / s) ^ (ξ / 2) * (1 / s) ^ ((1 / 2 : ℝ) + δ) ≤ s ^ (-(1 / 2 : ℝ) - ξ) := by
      rw [← Real.rpow_add (by positivity)]
      have h1 : (1 / s) ^ (ξ / 2 + ((1 / 2 : ℝ) + δ)) ≤ (1 / s) ^ ((1 / 2 : ℝ) + ξ) :=
        Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
      have h2 : (1 / s) ^ ((1 / 2 : ℝ) + ξ) = s ^ (-(1 / 2 : ℝ) - ξ) := by
        rw [one_div, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le]
        congr 1; ring
      rw [← h2]; exact h1
    have hδQ : 0 < δ₀ * Q := mul_pos hδ₀ hQ0
    rw [div_le_iff₀ hδQ]
    have hX0 : 0 ≤ 5000000000 * Ck ^ 2 * K * Q := by positivity
    have hY0 : 0 ≤ (1 / s) ^ ((1 / 2 : ℝ) + δ) := by positivity
    calc ∫ x in J, H x ≤ 5000000000 * Ck ^ 2 * K * svP (1 / 4) a ^ 2 * Q *
          (1 / s) ^ ((1 / 2 : ℝ) + δ) := hint
      _ = (5000000000 * Ck ^ 2 * K * Q) * (svP (1 / 4) a ^ 2 * (1 / s) ^ ((1 / 2 : ℝ) + δ)) := by
          ring
      _ ≤ (5000000000 * Ck ^ 2 * K * Q) *
          ((cP ^ 2 * (1 / s) ^ (ξ / 2)) * (1 / s) ^ ((1 / 2 : ℝ) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPa hY0) hX0
      _ = (5000000000 * Ck ^ 2 * K * Q * cP ^ 2) *
          ((1 / s) ^ (ξ / 2) * (1 / s) ^ ((1 / 2 : ℝ) + δ)) := by ring
      _ ≤ (5000000000 * Ck ^ 2 * K * Q * cP ^ 2) * s ^ (-(1 / 2 : ℝ) - ξ) :=
          mul_le_mul_of_nonneg_left hpw (by positivity)
      _ = _ := by field_simp

