import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

private lemma geom_sum_mul_sub_one (ω : ℂ) :
    ∀ n : ℕ, (∑ t ∈ Finset.range n, ω ^ t) * (ω - 1) = ω ^ n - 1
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, zero_mul, pow_zero, sub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one ω n, pow_succ]
    ring

private lemma abel_sum_identity (a : ℕ → ℝ) (b : ℕ → ℂ) :
    ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), ((a j : ℝ) : ℂ) * b j)
      = ((a n : ℝ) : ℂ) * (∑ j ∈ Finset.range (n + 1), b j) +
        ∑ k ∈ Finset.range n,
          (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j))
  | 0 => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]
  | n + 1 => by
    have hlhs : (∑ j ∈ Finset.range (n + 1 + 1), ((a j : ℝ) : ℂ) * b j) =
        (∑ j ∈ Finset.range (n + 1), ((a j : ℝ) : ℂ) * b j) + ((a (n + 1) : ℝ) : ℂ) * b (n + 1) :=
      Finset.sum_range_succ _ (n + 1)
    have hrhs1 : (∑ j ∈ Finset.range (n + 1 + 1), b j) =
        (∑ j ∈ Finset.range (n + 1), b j) + b (n + 1) :=
      Finset.sum_range_succ b (n + 1)
    have hrhs2 :
        (∑ k ∈ Finset.range (n + 1),
          (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j)))
        = (∑ k ∈ Finset.range n,
            (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j))) +
          (((a n - a (n + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (n + 1), b j)) :=
      Finset.sum_range_succ _ n
    rw [hlhs, abel_sum_identity a b n, hrhs1, hrhs2]
    push_cast
    ring

private lemma sum_shift_telescope (a : ℕ → ℝ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, (a k - a (k + 1))) = a 0 - a n
  | 0 => by simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_shift_telescope a n]
    ring

private lemma norm_abel_antitone (n : ℕ) (a : ℕ → ℝ) (b : ℕ → ℂ) (B : ℝ)
    (_hB : 0 ≤ B)
    (ha_nn : ∀ k ≤ n, 0 ≤ a k)
    (ha_anti : ∀ k < n, a (k + 1) ≤ a k)
    (hS : ∀ k ≤ n, ‖∑ j ∈ Finset.range (k + 1), b j‖ ≤ B) :
    ‖∑ j ∈ Finset.range (n + 1), ((a j : ℝ) : ℂ) * b j‖ ≤ a 0 * B := by
  rw [abel_sum_identity a b n]
  have h1 : ‖((a n : ℝ) : ℂ) * (∑ j ∈ Finset.range (n + 1), b j)‖ ≤ a n * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ha_nn n le_rfl)]
    exact mul_le_mul_of_nonneg_left (hS n le_rfl) (ha_nn n le_rfl)
  have h2 : ‖∑ k ∈ Finset.range n,
        (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j))‖ ≤
      (a 0 - a n) * B := by
    calc
      ‖∑ k ∈ Finset.range n,
          (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j))‖
          ≤ ∑ k ∈ Finset.range n,
              ‖(((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, (a k - a (k + 1)) * B := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkn : k < n := Finset.mem_range.1 hk
            have hdiff_nn : 0 ≤ a k - a (k + 1) := sub_nonneg.2 (ha_anti k hkn)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
            exact mul_le_mul_of_nonneg_left (hS k (le_of_lt hkn)) hdiff_nn
      _ = (∑ k ∈ Finset.range n, (a k - a (k + 1))) * B := (Finset.sum_mul _ _ _).symm
      _ = (a 0 - a n) * B := by rw [sum_shift_telescope]
  have htri := norm_add_le
    (((a n : ℝ) : ℂ) * (∑ j ∈ Finset.range (n + 1), b j))
    (∑ k ∈ Finset.range n, (((a k - a (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.range (k + 1), b j)))
  linarith

private lemma norm_exp_I_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I θ

private lemma norm_exp_I_sub_one (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hre : (Complex.exp (Complex.I * (θ : ℂ)) - 1).re = Real.cos θ - 1 := by
    rw [Complex.sub_re, Complex.exp_re, Complex.one_re]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, Real.exp_zero]
  have him : (Complex.exp (Complex.I * (θ : ℂ)) - 1).im = Real.sin θ := by
    rw [Complex.sub_im, Complex.exp_im, Complex.one_im]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_im, zero_mul, one_mul, mul_zero, sub_zero, zero_add, Real.exp_zero, sub_zero]
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have hcos_sin : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    have hdouble : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hcs := Real.cos_sq_add_sin_sq (θ / 2)
      nlinarith
    rw [mul_pow, sq_abs]
    nlinarith
  have hl : 0 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ := norm_nonneg _
  have hr : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith

private lemma norm_geom_sum_exp_le {L y D : ℝ} (hL : 0 < L) (hD : 0 < D)
    (hdist : ∀ k : ℤ, D ≤ |y - (k : ℝ) * L|) (s : ℝ) (hs : s = 1 ∨ s = -1) (r : ℕ) :
    ‖∑ j ∈ Finset.range r, (Complex.exp (Complex.I * ((s * (2 * Real.pi * y / L) : ℝ) : ℂ))) ^ j‖
      ≤ L / (2 * D) := by
  set θ : ℝ := s * (2 * Real.pi * y / L)
  set ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hω_norm : ‖ω‖ = 1 := norm_exp_I_ofReal θ
  let k : ℤ := ⌊y / L + 1 / 2⌋
  let δ : ℝ := y / L - (k : ℝ)
  have hδ_ge : -(1 / 2 : ℝ) ≤ δ := by
    have hle := Int.floor_le (y / L + 1 / 2)
    dsimp only [δ, k]
    linarith
  have hδ_le : δ ≤ 1 / 2 := by
    have hlt := Int.lt_floor_add_one (y / L + 1 / 2)
    dsimp only [δ, k]
    linarith
  have hδ_abs_le : |δ| ≤ 1 / 2 := abs_le.2 ⟨hδ_ge, hδ_le⟩
  have hδ_abs_ge : D / L ≤ |δ| := by
    have h1 := hdist k
    have hEq : y - (k : ℝ) * L = δ * L := by
      dsimp only [δ]
      field_simp [ne_of_gt hL]
    rw [hEq, abs_mul, abs_of_pos hL] at h1
    exact (div_le_iff₀ hL).2 h1
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin (Real.pi * |δ|) := by
    have hθ2 : θ / 2 = s * (Real.pi * δ + (k : ℝ) * Real.pi) := by
      dsimp only [θ, δ]
      field_simp [ne_of_gt hL]
      ring
    rw [hθ2]
    have hs_abs : |Real.sin (s * (Real.pi * δ + (k : ℝ) * Real.pi))| =
        |Real.sin (Real.pi * δ + (k : ℝ) * Real.pi)| := by
      rcases hs with rfl | rfl
      · simp only [one_mul]
      · rw [neg_one_mul, Real.sin_neg, abs_neg]
    rw [hs_abs, Real.sin_add_int_mul_pi, abs_mul]
    have hsign : |((-1 : ℝ) ^ k)| = 1 := by
      rw [abs_zpow, abs_neg, abs_one, one_zpow]
    rw [hsign, one_mul]
    have harg_nn : 0 ≤ Real.pi * |δ| := mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg δ)
    have harg_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_nn : 0 ≤ Real.sin (Real.pi * |δ|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg_nn (by linarith [Real.pi_pos])
    rcases le_total 0 δ with hδ0 | hδ0
    · rw [abs_of_nonneg hδ0, abs_of_nonneg (by rwa [abs_of_nonneg hδ0] at hsin_nn)]
    · rw [abs_of_nonpos hδ0, mul_neg, Real.sin_neg] at hsin_nn ⊢
      exact abs_of_nonpos (by linarith)
  have hsin_ge : 2 * D / L ≤ |Real.sin (θ / 2)| := by
    rw [hsin_eq]
    have harg_nn : 0 ≤ Real.pi * |δ| := mul_nonneg (le_of_lt Real.pi_pos) (abs_nonneg δ)
    have harg_le : Real.pi * |δ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hmul := Real.mul_le_sin harg_nn harg_le
    have hsimp : 2 / Real.pi * (Real.pi * |δ|) = 2 * |δ| := by
      field_simp [ne_of_gt Real.pi_pos]
    rw [hsimp] at hmul
    have h2eq : 2 * D / L = 2 * (D / L) := by ring
    linarith
  have hdenom : 4 * D / L ≤ ‖ω - 1‖ := by
    rw [norm_exp_I_sub_one θ]
    have h4eq : 4 * D / L = 2 * (2 * D / L) := by ring
    linarith
  have hdenom_pos : 0 < ‖ω - 1‖ := by
    have hpos : 0 < 4 * D / L := div_pos (by linarith) hL
    linarith
  have hmul_eq := geom_sum_mul_sub_one ω r
  have hnorm_mul : ‖∑ j ∈ Finset.range r, ω ^ j‖ * ‖ω - 1‖ ≤ 2 := by
    rw [← norm_mul, hmul_eq]
    have htri := norm_sub_le (ω ^ r) 1
    rw [norm_pow, hω_norm, one_pow, norm_one] at htri
    linarith
  have h1 : ‖∑ j ∈ Finset.range r, ω ^ j‖ * (4 * D / L) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left hdenom (norm_nonneg _)) hnorm_mul
  have hpos_coeff : 0 < 4 * D / L := div_pos (by linarith) hL
  have h2 : ‖∑ j ∈ Finset.range r, ω ^ j‖ ≤ 2 / (4 * D / L) := (le_div_iff₀ hpos_coeff).2 h1
  have h3 : 2 / (4 * D / L) = L / (2 * D) := by field_simp [ne_of_gt hL, ne_of_gt hD]; ring
  linarith

theorem Conjectures.TriangleLogSaving.K041 : ((∃ N0 : ℝ, 20 ≤ N0 ∧ ∀ N : ℝ, N0 ≤ N →
    let L : ℝ := Real.log (N / 2)
    let M : ℕ := ⌊L * (Real.sqrt (N / 2) / L) / (2 * Real.pi)⌋₊ + 1
    let γ : ℕ → ℝ := fun i => 2 * Real.pi * ((i : ℝ) + 1 / 8) / L
    (∑ i ∈ (Finset.range M).filter (fun i => 10 ≤ γ i ∧ γ i ≤ Real.sqrt (N / 2) / L),
      Real.log (γ i / (2 * Real.pi)) / L)
      ≤ (2 / 5 : ℝ) * Real.sqrt (N / 2)) ∧
  (∀ (M : ℕ) (L y D W : ℝ) (w : Fin M → ℝ),
    0 < L → 0 < D → 0 ≤ W →
    (∀ k : ℤ, D ≤ |y - (k : ℝ) * L|) →
    (∀ j : Fin M, 0 ≤ w j ∧ w j ≤ W) →
    (Monotone w ∨ Antitone w) →
    ‖∑ j : Fin M, ((w j : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * ((j.1 : ℝ) + 1 / 8) * y / L : ℝ) : ℂ))‖
      ≤ W * L / D)) := by
  constructor
  · refine ⟨2 * Real.exp 1 + 200, by linarith [Real.exp_pos 1], ?_⟩
    intro N hN
    set L : ℝ := Real.log (N / 2)
    set M : ℕ := ⌊L * (Real.sqrt (N / 2) / L) / (2 * Real.pi)⌋₊ + 1
    set γ : ℕ → ℝ := fun i => 2 * Real.pi * ((i : ℝ) + 1 / 8) / L
    have hN2 : (100 : ℝ) ≤ N / 2 := by linarith [Real.exp_pos 1]
    have hN2_pos : 0 < N / 2 := by linarith
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have hexp1 : Real.exp 1 ≤ N / 2 := by linarith
      have h1 := Real.log_le_log (Real.exp_pos 1) hexp1
      rwa [Real.log_exp] at h1
    have hsqrt_ge10 : (10 : ℝ) ≤ Real.sqrt (N / 2) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hN2_pos)]
      linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    set S : Finset ℕ := (Finset.range M).filter (fun i => 10 ≤ γ i ∧ γ i ≤ Real.sqrt (N / 2) / L)
    have hterm : ∀ i ∈ S, Real.log (γ i / (2 * Real.pi)) / L ≤ 1 / 2 := by
      intro i hi
      have hγ_bounds := (Finset.mem_filter.1 hi).2
      have hγ_pos : 0 < γ i / (2 * Real.pi) := div_pos (by linarith) (by linarith)
      have hγ_le : γ i / (2 * Real.pi) ≤ Real.sqrt (N / 2) := by
        have h1 : γ i / (2 * Real.pi) ≤ (Real.sqrt (N / 2) / L) / (2 * Real.pi) :=
          div_le_div_of_nonneg_right hγ_bounds.2 (by linarith)
        have h2 : (Real.sqrt (N / 2) / L) / (2 * Real.pi) ≤ Real.sqrt (N / 2) := by
          rw [div_div, div_le_iff₀ (by positivity)]
          have h2piL : (1 : ℝ) ≤ L * (2 * Real.pi) := by nlinarith
          nlinarith
        linarith
      have hlog_le : Real.log (γ i / (2 * Real.pi)) ≤ L / 2 := by
        calc
          Real.log (γ i / (2 * Real.pi)) ≤ Real.log (Real.sqrt (N / 2)) :=
            Real.log_le_log hγ_pos hγ_le
          _ = L / 2 := by rw [Real.log_sqrt (le_of_lt hN2_pos)]
      rw [div_le_iff₀ hL_pos]
      linarith
    have hsum_le : (∑ i ∈ S, Real.log (γ i / (2 * Real.pi)) / L) ≤ (M : ℝ) / 2 := by
      have h1 : (∑ i ∈ S, Real.log (γ i / (2 * Real.pi)) / L) ≤ ∑ _i ∈ S, (1 / 2 : ℝ) :=
        Finset.sum_le_sum hterm
      have hcard : S.card ≤ M := le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
      have hcardR : (S.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hcard
      simp only [Finset.sum_const, nsmul_eq_mul] at h1
      linarith
    have hM_le : (M : ℝ) ≤ Real.sqrt (N / 2) / (2 * Real.pi) + 1 := by
      have hcancel : L * (Real.sqrt (N / 2) / L) = Real.sqrt (N / 2) :=
        mul_div_cancel₀ _ (ne_of_gt hL_pos)
      have hnn : 0 ≤ Real.sqrt (N / 2) / (2 * Real.pi) := div_nonneg (by linarith) (by linarith)
      have hfl : (⌊L * (Real.sqrt (N / 2) / L) / (2 * Real.pi)⌋₊ : ℝ) ≤
          Real.sqrt (N / 2) / (2 * Real.pi) := by
        rw [hcancel]
        exact Nat.floor_le hnn
      dsimp only [M]
      push_cast
      linarith
    have hdiv6 : Real.sqrt (N / 2) / (2 * Real.pi) ≤ Real.sqrt (N / 2) / 6 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  · intro M L y D W w hL hD hW hdist hw hmono
    cases M with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      exact div_nonneg (mul_nonneg hW (le_of_lt hL)) (le_of_lt hD)
    | succ m =>
      set c : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (1 / 8 : ℝ) * y / L : ℝ) : ℂ))
      set θ : ℝ := 2 * Real.pi * y / L
      set ω : ℂ := Complex.exp (Complex.I * (θ : ℂ))
      have hfactor :
          (∑ j : Fin (m + 1), ((w j : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi * ((j.1 : ℝ) + 1 / 8) * y / L : ℝ) : ℂ)))
          = c * ∑ j : Fin (m + 1), ((w j : ℝ) : ℂ) * ω ^ j.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp : Complex.exp (Complex.I * ((2 * Real.pi * ((j.1 : ℝ) + 1 / 8) * y / L : ℝ) : ℂ)) =
            c * ω ^ j.1 := by
          dsimp only [c, ω]
          rw [← Complex.exp_nat_mul, ← Complex.exp_add]
          congr 1
          dsimp only [θ]
          push_cast
          ring
        rw [hexp]
        ring
      rw [hfactor, norm_mul, norm_exp_I_ofReal, one_mul]
      have hhalf : W * (L / (2 * D)) ≤ W * L / D := by
        have h1 : W * (L / (2 * D)) = (W * L / D) / 2 := by field_simp [ne_of_gt hD]
        have hnn : 0 ≤ W * L / D := div_nonneg (mul_nonneg hW (le_of_lt hL)) (le_of_lt hD)
        linarith
      rcases hmono with hinc | hdec
      · let a : ℕ → ℝ := fun k => if hk : k ≤ m then w ⟨m - k, by omega⟩ else 0
        let ωinv : ℂ := Complex.exp (Complex.I * (((-1 : ℝ) * (2 * Real.pi * y / L) : ℝ) : ℂ))
        have hrev :
            (∑ j : Fin (m + 1), ((w j : ℝ) : ℂ) * ω ^ j.1)
            = ω ^ m * ∑ k ∈ Finset.range (m + 1), ((a k : ℝ) : ℂ) * ωinv ^ k := by
          rw [Finset.mul_sum]
          have hfin_range :
              (∑ j : Fin (m + 1), ((w j : ℝ) : ℂ) * ω ^ j.1)
              = ∑ j ∈ Finset.range (m + 1),
                  (if hj : j < m + 1 then ((w ⟨j, hj⟩ : ℝ) : ℂ) * ω ^ j else 0) := by
            rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ =>
              if hj : j < m + 1 then ((w ⟨j, hj⟩ : ℝ) : ℂ) * ω ^ j else 0) (m + 1)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [j.2, ↓reduceDIte]
          rw [hfin_range,
            ← Finset.sum_range_reflect (fun k : ℕ => ω ^ m * (((a k : ℝ) : ℂ) * ωinv ^ k)) (m + 1)]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m + 1 := Finset.mem_range.1 hj
          have hsub_le : m + 1 - 1 - j ≤ m := by omega
          have hsub_eq : m - (m + 1 - 1 - j) = j := by omega
          simp only [hjm, ↓reduceDIte]
          dsimp only [a]
          simp only [hsub_le, ↓reduceDIte]
          have hfin_eq : (⟨m - (m + 1 - 1 - j), by omega⟩ : Fin (m + 1)) = ⟨j, hjm⟩ :=
            Fin.ext hsub_eq
          rw [hfin_eq]
          have hpow : ω ^ m * ωinv ^ (m + 1 - 1 - j) = ω ^ j := by
            dsimp only [ω, ωinv, θ]
            rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
            congr 1
            have h1 : m + 1 - 1 - j = m - j := by omega
            rw [h1, Nat.cast_sub (by omega : j ≤ m)]
            push_cast
            ring
          calc
            ((w ⟨j, hjm⟩ : ℝ) : ℂ) * ω ^ j = ((w ⟨j, hjm⟩ : ℝ) : ℂ) * (ω ^ m * ωinv ^ (m + 1 - 1 - j)) := by
              rw [hpow]
            _ = ω ^ m * (((w ⟨j, hjm⟩ : ℝ) : ℂ) * ωinv ^ (m + 1 - 1 - j)) := by ring
        rw [hrev, norm_mul, norm_pow, norm_exp_I_ofReal, one_pow, one_mul]
        have habel := norm_abel_antitone m a (fun k => ωinv ^ k) (L / (2 * D))
          (div_nonneg (le_of_lt hL) (by linarith))
          (fun k hk => by dsimp only [a]; simp only [hk, ↓reduceDIte]; exact (hw _).1)
          (fun k hk => by
            dsimp only [a]
            have hk1 : k + 1 ≤ m := by omega
            have hk0 : k ≤ m := by omega
            simp only [hk1, hk0, ↓reduceDIte]
            exact hinc (Fin.mk_le_mk.2 (by omega)))
          (fun k _ => norm_geom_sum_exp_le hL hD hdist (-1) (Or.inr rfl) (k + 1))
        have ha0 : a 0 ≤ W := by
          dsimp only [a]
          simp only [Nat.zero_le, ↓reduceDIte]
          exact (hw _).2
        have hle1 : a 0 * (L / (2 * D)) ≤ W * (L / (2 * D)) :=
          mul_le_mul_of_nonneg_right ha0 (div_nonneg (le_of_lt hL) (by linarith))
        linarith
      · let a : ℕ → ℝ := fun k => if hk : k ≤ m then w ⟨k, by omega⟩ else 0
        have hsum_eq :
            (∑ j : Fin (m + 1), ((w j : ℝ) : ℂ) * ω ^ j.1)
            = ∑ k ∈ Finset.range (m + 1), ((a k : ℝ) : ℂ) * ω ^ k := by
          rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ((a k : ℝ) : ℂ) * ω ^ k) (m + 1)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hle : j.1 ≤ m := by omega
          simp only [a, hle, ↓reduceDIte]
        rw [hsum_eq]
        have hω1 : ω = Complex.exp (Complex.I * (((1 : ℝ) * (2 * Real.pi * y / L) : ℝ) : ℂ)) := by
          dsimp only [ω, θ]
          simp only [one_mul]
        have habel := norm_abel_antitone m a (fun k => ω ^ k) (L / (2 * D))
          (div_nonneg (le_of_lt hL) (by linarith))
          (fun k hk => by dsimp only [a]; simp only [hk, ↓reduceDIte]; exact (hw _).1)
          (fun k hk => by
            dsimp only [a]
            have hk1 : k + 1 ≤ m := by omega
            have hk0 : k ≤ m := by omega
            simp only [hk1, hk0, ↓reduceDIte]
            exact hdec (Fin.mk_le_mk.2 (by omega)))
          (fun k _ => by
            rw [hω1]
            exact norm_geom_sum_exp_le hL hD hdist 1 (Or.inl rfl) (k + 1))
        have ha0 : a 0 ≤ W := by
          dsimp only [a]
          simp only [Nat.zero_le, ↓reduceDIte]
          exact (hw _).2
        have hle1 : a 0 * (L / (2 * D)) ≤ W * (L / (2 * D)) :=
          mul_le_mul_of_nonneg_right ha0 (div_nonneg (le_of_lt hL) (by linarith))
        linarith
